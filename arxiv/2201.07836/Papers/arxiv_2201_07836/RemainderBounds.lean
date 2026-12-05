module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Log-convexity and the
   overpartition function", arXiv:2201.07836, https://arxiv.org/abs/2201.07836, DOI:
   https://doi.org/10.1007/s11139-022-00578-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07836.CircleMethod
public import Papers.arxiv_2201_07836.Defs
public import Papers.arxiv_2201_07836.FiniteChecks
public import Papers.arxiv_2201_07836.MainTermBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Remainder Bounds, Main Theorem, Corollaries, and Source Discrepancy Witnesses

This module completes the formalization of Gargi Mukherjee, *Log-convexity and the overpartition
function* (`arXiv:2201.07836`), under standard Lean axioms. Combining the circle-method
relative error bounds (`CircleMethod`), main-term second-difference estimates (`MainTermBounds`),
and certified finite-range computations (`FiniteChecks`), it establishes Lemma 2.3, Lemmas 2.5--2.6,
Theorem 1.1, Corollaries 1.2--1.5, the $r = 2$ case of Problem 3.1, and formal counterexamples for
the proof-step discrepancies documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2201_07836.fwdDiff_two_log_mainTerm_bounds`,
  `Papers.arxiv_2201_07836.overpartitionErrorRatio_abs_lt_exp_div_twelve`,
  `Papers.arxiv_2201_07836.overpartitionErrorRatio_abs_lt_thirteen_mul_exp_div_four`,
  `Papers.arxiv_2201_07836.fwdDiff_two_logError_div_abs_lt`,
  `Papers.arxiv_2201_07836.fwdDiff_two_logError_div_abs_lt_sixty_five`: Lemma 2.2 on
  `overpartitionLowerBoundG1`/`overpartitionUpperBoundG2`, Lemma 2.3, and the sharper circle-method
  second-difference remainder bound.
- `Papers.arxiv_2201_07836.fwdDiff_two_log_overpartitionRoot_lt`,
  `Papers.arxiv_2201_07836.fwdDiff_two_log_overpartitionRoot_gt_of_pos`,
  `Papers.arxiv_2201_07836.fwdDiff_two_log_overpartitionRoot_bounds`,
  `Papers.arxiv_2201_07836.fwdDiff_two_log_overpartitionRoot_zero_bounds`: Lemmas 2.5--2.6 and
  Theorem 1.1.
- `Papers.arxiv_2201_07836.strictLogConvexAt_overpartitionRoot_of_asymptoticThreshold_le`,
  `Papers.arxiv_2201_07836.logConvexAt_overpartitionRoot_of_asymptoticThreshold_le`,
  `Papers.arxiv_2201_07836.strictLogConvexAt_overpartitionRoot_one`,
  `Papers.arxiv_2201_07836.logConvexAt_overpartitionRoot_one`,
  `Papers.arxiv_2201_07836.strictLogConvexAt_overpartitionRoot_zero`,
  `Papers.arxiv_2201_07836.logConvexAt_overpartitionRoot_zero`: Corollaries 1.2 and 1.3.
- `Papers.arxiv_2201_07836.overpartitionRoot_zero_upper_bound`,
  `Papers.arxiv_2201_07836.overpartitionRoot_zero_ratio_bound`,
  `Papers.arxiv_2201_07836.tendsto_rpow_fwdDiff_two_log_overpartitionRoot`,
  `Papers.arxiv_2201_07836.hasHigherOrderDiffAsymptotic_two`: Corollaries 1.4 and 1.5, and the
  $r = 2$ case of Problem 3.1.
- `Papers.arxiv_2201_07836.errata_k1_remainder_exceeds_engel_bound_at_434`,
  `Papers.arxiv_2201_07836.errata_lower_bound_inner_eq_one_at_6561`: compiling counterexamples
  for the proof-step discrepancies documented in `README.md#formalization-notes`.

## Source correspondence

Source file: `main.tex`:

- Section 1, lines 171--216:
  - Theorem 1.1:
    `fwdDiff_two_log_overpartitionRoot_bounds`, `fwdDiff_two_log_overpartitionRoot_zero_bounds`.
  - Corollary 1.2:
    `strictLogConvexAt_overpartitionRoot_of_asymptoticThreshold_le`,
    `logConvexAt_overpartitionRoot_of_asymptoticThreshold_le`,
    `logConvexAt_overpartitionRoot_shift`.
  - Corollary 1.3: `strictLogConvexAt_overpartitionRoot_one`,
    `logConvexAt_overpartitionRoot_one`, `strictLogConvexAt_overpartitionRoot_zero`,
    `logConvexAt_overpartitionRoot_zero`.
  - Corollary 1.4: `overpartitionRoot_zero_upper_bound`,
    `overpartitionRoot_zero_ratio_bound`.
  - Corollary 1.5:
    `tendsto_rpow_fwdDiff_two_log_overpartitionRoot`,
    `tendsto_rpow_fwdDiff_two_log_overpartitionRoot_pred`.
- Section 2, lines 266--592:
  - Lemma 2.2: `fwdDiff_two_log_mainTerm_bounds`.
  - Lemma 2.3:
    `overpartitionErrorRatio_abs_lt_exp_div_twelve`, `fwdDiff_two_logError_div_abs_lt`.
  - Lemma 2.5: `fwdDiff_two_log_overpartitionRoot_lt`.
  - Lemma 2.6: `fwdDiff_two_log_overpartitionRoot_gt_of_pos`.
- Section 3, Problem 3.1, lines 595--601: `hasHigherOrderDiffAsymptotic_two`.

## Formalization Notes

See `README.md#formalization-notes` for full details on:
1. Omitted $k = 3$ term when setting $N = 3$ in Section 2 (counterexample at $n = 434$:
   `errata_k1_remainder_exceeds_engel_bound_at_434`).
2. Non-strict boundary value $1$ at $n = N(\alpha) = 6561$ for $\alpha = (27\pi - 44)/20$ in the
   proofs of Corollary 1.2 and Lemma 2.6 (`errata_lower_bound_inner_eq_one_at_6561`).
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2201_07836

/-! ### 1. Bridging Main-Term Definitions and Relative Error Bounds -/

private lemma mainTermLogDiv_eq_log_overpartitionMainTerm_div (k : ℕ) :
    mainTermLogDiv k = Real.log (overpartitionMainTerm k) / (k : ℝ) := by
  rw [mainTermLogDiv_apply, overpartitionMainTerm_def, overpartitionConst_def, overpartitionMu_def]

/-- For all $n \ge 2$, the second forward difference of $\frac{\log \overline{T}(k)}{k}$ at $n - 1$
satisfies
$\overline{G}_1(n) < \Delta^2 \frac{\log \overline{T}(n - 1)}{n - 1} < \overline{G}_2(n)$. -/
theorem fwdDiff_two_log_mainTerm_bounds {n : ℕ} (hn : 2 ≤ n) :
    overpartitionLowerBoundG1 n <
        ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (overpartitionMainTerm k) / (k : ℝ))) (n - 1) ∧
      ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (overpartitionMainTerm k) / (k : ℝ))) (n - 1) <
        overpartitionUpperBoundG2 n := by
  have h1 := mainTerm_log_fwdDiff_two_bounds hn
  have heq :
      ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (overpartitionMainTerm k) / (k : ℝ))) (n - 1) =
        ((fwdDiff 1)^[2] mainTermLogDiv) (n - 1) := by
    rw [fwdDiff_two_pred (by omega : 1 ≤ n), fwdDiff_two_pred (by omega : 1 ≤ n),
      mainTermLogDiv_eq_log_overpartitionMainTerm_div (n + 1),
      mainTermLogDiv_eq_log_overpartitionMainTerm_div (n - 1),
      mainTermLogDiv_eq_log_overpartitionMainTerm_div n]
  rw [heq, overpartitionLowerBoundG1_def, overpartitionUpperBoundG2_def,
    overpartitionMu_def, overpartitionMu_def]
  exact h1

/-- Circle-method relative error bound in terms of `overpartitionErrorRatio` for $n \ge 25$:
$|\overline{e}(n)| < 13 e^{-\overline{\mu}(n)/4}$. -/
theorem overpartitionErrorRatio_abs_lt_thirteen_mul_exp_div_four_of_ge_twenty_five
    {n : ℕ} (hn : 25 ≤ n) :
    |overpartitionErrorRatio n| < 13 * Real.exp (-overpartitionMu n / 4) := by
  rw [overpartitionErrorRatio_eq_div_sub_one (by omega),
    overpartitionMainTerm_eq_div_eight (by omega), overpartitionMu_def]
  simpa only [neg_div] using
    overpartition_relError_lt_thirteen_mul_exp_div_four_of_ge_twenty_five hn

/-- Circle-method relative error bound in terms of `overpartitionErrorRatio` for $n \ge 37$:
$|\overline{e}(n)| < 13 e^{-\overline{\mu}(n)/4}$. -/
theorem overpartitionErrorRatio_abs_lt_thirteen_mul_exp_div_four {n : ℕ} (hn : 37 ≤ n) :
    |overpartitionErrorRatio n| < 13 * Real.exp (-overpartitionMu n / 4) :=
  overpartitionErrorRatio_abs_lt_thirteen_mul_exp_div_four_of_ge_twenty_five (by omega)

/-- Circle-method relative error bound in terms of `overpartitionErrorRatio` for $n \ge 25$:
$|\overline{e}(n)| < e^{-\overline{\mu}(n)/12}$. -/
theorem overpartitionErrorRatio_abs_lt_exp_div_twelve_of_ge_twenty_five
    {n : ℕ} (hn : 25 ≤ n) :
    |overpartitionErrorRatio n| < Real.exp (-overpartitionMu n / 12) := by
  rw [overpartitionErrorRatio_eq_div_sub_one (by omega),
    overpartitionMainTerm_eq_div_eight (by omega), overpartitionMu_def]
  simpa only [neg_div] using overpartition_relError_lt_exp_div_twelve_of_ge_twenty_five hn

/-- Circle-method relative error bound in terms of `overpartitionErrorRatio` for $n \ge 37$:
$|\overline{e}(n)| < e^{-\overline{\mu}(n)/12}$. -/
theorem overpartitionErrorRatio_abs_lt_exp_div_twelve {n : ℕ} (hn : 37 ≤ n) :
    |overpartitionErrorRatio n| < Real.exp (-overpartitionMu n / 12) :=
  overpartitionErrorRatio_abs_lt_exp_div_twelve_of_ge_twenty_five (by omega)

private lemma abs_log_one_add_le_div {x : ℝ} (hx : |x| < 1) :
    |Real.log (1 + x)| ≤ |x| / (1 - |x|) := by
  have hx1 : 0 < 1 - |x| := sub_pos.mpr hx
  have h1x : 0 < 1 + x := by linarith [(abs_lt.mp hx).1]
  rcases le_or_gt 0 x with hx_nn | hx_neg
  · have hlog_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg hlog_nn, abs_of_nonneg hx_nn]
    have hx_sub : 0 < 1 - x := by
      have := (abs_lt.mp hx).2
      linarith
    have hdiv : x ≤ x / (1 - x) := by
      rw [le_div_iff₀ hx_sub]
      nlinarith
    exact (Real.log_le_sub_one_of_pos h1x).trans_eq (by ring) |>.trans hdiv
  · have hlog_neg : Real.log (1 + x) < 0 := Real.log_neg h1x (by linarith)
    rw [abs_of_neg hlog_neg, abs_of_neg hx_neg, neg_le]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
    rw [Real.log_inv] at hinv
    have heq : (1 + x)⁻¹ - 1 = (-x) / (1 - (-x)) := by
      field_simp [h1x.ne']; ring
    rw [heq] at hinv
    linarith

private lemma exp_mu_div_four_gt_sixty_five {k : ℕ} (hk : 37 ≤ k) :
    (65 : ℝ) < Real.exp (overpartitionMu k / 4) := by
  have hk37 : (37 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : (6 : ℝ) ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have harg : (471 / 100 : ℝ) ≤ overpartitionMu k / 4 := by
    rw [overpartitionMu_def]; nlinarith
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 471 / 100) 6
  have hnum : (65 : ℝ) < ∑ i ∈ Finset.range 6, (471 / 100 : ℝ) ^ i / i.factorial := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, pow_zero]
    norm_num
  exact lt_of_lt_of_le (lt_of_lt_of_le hnum hsum) (Real.exp_le_exp.mpr harg)

/-- For all $k \ge 37$, $|\overline{e}(k)| < 1/5$. -/
theorem overpartitionErrorRatio_abs_lt_fifth {k : ℕ} (hk : 37 ≤ k) :
    |overpartitionErrorRatio k| < 1 / 5 := by
  have h13 := overpartitionErrorRatio_abs_lt_thirteen_mul_exp_div_four hk
  have hexp := exp_mu_div_four_gt_sixty_five hk
  have hpos := Real.exp_pos (overpartitionMu k / 4)
  have hdiv : 13 * Real.exp (-overpartitionMu k / 4) < 1 / 5 := by
    rw [show -overpartitionMu k / 4 = -(overpartitionMu k / 4) by ring, Real.exp_neg,
      mul_inv_lt_iff₀ hpos]
    linarith
  exact lt_trans h13 hdiv

private lemma exp_neg_mu_div_anti {c : ℝ} (hc : 0 ≤ c) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.exp (-overpartitionMu b / c) / (b : ℝ) ≤ Real.exp (-overpartitionMu a / c) / (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hab_real : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hmu : overpartitionMu a ≤ overpartitionMu b := by
    rw [overpartitionMu_def, overpartitionMu_def]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab_real) Real.pi_pos.le
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [div_zero, Real.exp_zero]
    exact one_div_le_one_div_of_le ha_pos hab_real
  · refine div_le_div₀ (Real.exp_nonneg _) ?_ ha_pos hab_real
    rw [Real.exp_le_exp, div_le_div_iff_of_pos_right hc_pos]
    linarith

private lemma fwdDiff_two_logError_div_abs_le_sum {n : ℕ} (hn : 2 ≤ n) :
    |((fwdDiff 1)^[2] (fun k : ℕ ↦ overpartitionLogError k / (k : ℝ))) (n - 1)| ≤
      |overpartitionLogError (n + 1)| / ((n : ℝ) + 1) +
        2 * (|overpartitionLogError n| / (n : ℝ)) +
        |overpartitionLogError (n - 1)| / ((n : ℝ) - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [fwdDiff_two_pred hn1, Nat.cast_add_one, Nat.cast_sub hn1, Nat.cast_one]
  have h1 : |overpartitionLogError (n + 1) / ((n : ℝ) + 1) +
      overpartitionLogError (n - 1) / ((n : ℝ) - 1) -
      2 * (overpartitionLogError n / (n : ℝ))| ≤
      |overpartitionLogError (n + 1) / ((n : ℝ) + 1)| +
        |overpartitionLogError (n - 1) / ((n : ℝ) - 1)| +
        |2 * (overpartitionLogError n / (n : ℝ))| := by
    calc |overpartitionLogError (n + 1) / ((n : ℝ) + 1) +
          overpartitionLogError (n - 1) / ((n : ℝ) - 1) -
          2 * (overpartitionLogError n / (n : ℝ))|
        ≤ |overpartitionLogError (n + 1) / ((n : ℝ) + 1) +
            overpartitionLogError (n - 1) / ((n : ℝ) - 1)| +
            |2 * (overpartitionLogError n / (n : ℝ))| := abs_sub _ _
      _ ≤ |overpartitionLogError (n + 1) / ((n : ℝ) + 1)| +
            |overpartitionLogError (n - 1) / ((n : ℝ) - 1)| +
            |2 * (overpartitionLogError n / (n : ℝ))| := add_le_add_left (abs_add_le _ _) _
  rw [abs_div, abs_div, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
    abs_of_pos hsub_pos, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ)),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  linarith

private lemma abs_logError_lt_five_fourths_of_ge_37 {k : ℕ} (hk : 37 ≤ k) :
    |overpartitionLogError k| ≤ (5 / 4 : ℝ) * |overpartitionErrorRatio k| := by
  have he : |overpartitionErrorRatio k| < 1 / 5 := overpartitionErrorRatio_abs_lt_fifth hk
  have hle := abs_log_one_add_le_div (lt_trans he (by norm_num))
  rw [← overpartitionLogError_def] at hle
  have h1 : (4 / 5 : ℝ) ≤ 1 - |overpartitionErrorRatio k| := by linarith
  have hdiv : |overpartitionErrorRatio k| / (1 - |overpartitionErrorRatio k|) ≤
      |overpartitionErrorRatio k| / (4 / 5) :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h1
  linarith [hle, hdiv, show |overpartitionErrorRatio k| / (4 / 5 : ℝ) =
    (5 / 4 : ℝ) * |overpartitionErrorRatio k| by ring]

/-! ### 2. Circle-Method Second-Difference Remainder Bounds -/

/-- For all $n \ge 38$, the second forward difference of $\overline{E}(k)/k$ at $n - 1$ satisfies
$\bigl|\Delta^2 \frac{\overline{E}(n - 1)}{n - 1}\bigr| <
\frac{5}{n - 1} e^{-\overline{\mu}(n - 1)/12}$. -/
theorem fwdDiff_two_logError_div_abs_lt {n : ℕ} (hn : 38 ≤ n) :
    |((fwdDiff 1)^[2] (fun k : ℕ ↦ overpartitionLogError k / (k : ℝ))) (n - 1)| <
      5 / ((n : ℝ) - 1) * Real.exp (-overpartitionMu ((n : ℝ) - 1) / 12) := by
  have hpoint : ∀ k : ℕ, 37 ≤ k →
      |overpartitionLogError k| < (5 / 4 : ℝ) * Real.exp (-overpartitionMu k / 12) := fun k hk ↦ by
    have h1 := abs_logError_lt_five_fourths_of_ge_37 hk
    have h2 := overpartitionErrorRatio_abs_lt_exp_div_twelve hk
    linarith
  have htri := fwdDiff_two_logError_div_abs_le_sum (by omega : 2 ≤ n)
  have hnext : |overpartitionLogError (n + 1)| / ((n : ℝ) + 1) <
      (5 / 4 : ℝ) * (Real.exp (-overpartitionMu ((n : ℝ) + 1) / 12) / ((n : ℝ) + 1)) := by
    have h := div_lt_div_of_pos_right (hpoint (n + 1) (by omega))
      (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    push_cast at h
    exact h.trans_eq (by ring)
  have hcur : |overpartitionLogError n| / (n : ℝ) <
      (5 / 4 : ℝ) * (Real.exp (-overpartitionMu n / 12) / (n : ℝ)) := by
    have h := div_lt_div_of_pos_right (hpoint n (by omega)) (by positivity : (0 : ℝ) < (n : ℝ))
    exact h.trans_eq (by ring)
  have hprev : |overpartitionLogError (n - 1)| / ((n : ℝ) - 1) <
      (5 / 4 : ℝ) * (Real.exp (-overpartitionMu ((n : ℝ) - 1) / 12) / ((n : ℝ) - 1)) := by
    have hnp : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (38 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h := div_lt_div_of_pos_right (hpoint (n - 1) (by omega)) hnp
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
    exact h.trans_eq (by ring)
  have ha1 := exp_neg_mu_div_anti (by norm_num : (0 : ℝ) ≤ 12) (by omega : 1 ≤ n - 1)
    (by omega : n - 1 ≤ n + 1)
  have ha2 := exp_neg_mu_div_anti (by norm_num : (0 : ℝ) ≤ 12) (by omega : 1 ≤ n - 1)
    (by omega : n - 1 ≤ n)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hcast1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by rw [Nat.cast_add_one]
  rw [hcast] at ha1 ha2
  rw [hcast1] at ha1
  linarith [show 5 / ((n : ℝ) - 1) * Real.exp (-overpartitionMu ((n : ℝ) - 1) / 12) =
    4 * ((5 / 4 : ℝ) * (Real.exp (-overpartitionMu ((n : ℝ) - 1) / 12) / ((n : ℝ) - 1))) by ring]

/-- Sharper circle-method second-difference remainder bound for $n \ge 38$:
$\bigl|\Delta^2 \frac{\overline{E}(n - 1)}{n - 1}\bigr| <
\frac{65}{n - 1} e^{-\overline{\mu}(n - 1)/4}$. -/
theorem fwdDiff_two_logError_div_abs_lt_sixty_five {n : ℕ} (hn : 38 ≤ n) :
    |((fwdDiff 1)^[2] (fun k : ℕ ↦ overpartitionLogError k / (k : ℝ))) (n - 1)| <
      65 / ((n : ℝ) - 1) * Real.exp (-overpartitionMu ((n : ℝ) - 1) / 4) := by
  have hpoint : ∀ k : ℕ, 37 ≤ k →
      |overpartitionLogError k| < (65 / 4 : ℝ) * Real.exp (-overpartitionMu k / 4) := fun k hk ↦ by
    have h1 := abs_logError_lt_five_fourths_of_ge_37 hk
    have h2 := overpartitionErrorRatio_abs_lt_thirteen_mul_exp_div_four hk
    linarith
  have htri := fwdDiff_two_logError_div_abs_le_sum (by omega : 2 ≤ n)
  have hnext : |overpartitionLogError (n + 1)| / ((n : ℝ) + 1) <
      (65 / 4 : ℝ) * (Real.exp (-overpartitionMu ((n : ℝ) + 1) / 4) / ((n : ℝ) + 1)) := by
    have h := div_lt_div_of_pos_right (hpoint (n + 1) (by omega))
      (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    push_cast at h
    exact h.trans_eq (by ring)
  have hcur : |overpartitionLogError n| / (n : ℝ) <
      (65 / 4 : ℝ) * (Real.exp (-overpartitionMu n / 4) / (n : ℝ)) := by
    have h := div_lt_div_of_pos_right (hpoint n (by omega)) (by positivity : (0 : ℝ) < (n : ℝ))
    exact h.trans_eq (by ring)
  have hprev : |overpartitionLogError (n - 1)| / ((n : ℝ) - 1) <
      (65 / 4 : ℝ) * (Real.exp (-overpartitionMu ((n : ℝ) - 1) / 4) / ((n : ℝ) - 1)) := by
    have hnp : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (38 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h := div_lt_div_of_pos_right (hpoint (n - 1) (by omega)) hnp
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
    exact h.trans_eq (by ring)
  have ha1 := exp_neg_mu_div_anti (by norm_num : (0 : ℝ) ≤ 4) (by omega : 1 ≤ n - 1)
    (by omega : n - 1 ≤ n + 1)
  have ha2 := exp_neg_mu_div_anti (by norm_num : (0 : ℝ) ≤ 4) (by omega : 1 ≤ n - 1)
    (by omega : n - 1 ≤ n)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hcast1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by rw [Nat.cast_add_one]
  rw [hcast] at ha1 ha2
  rw [hcast1] at ha1
  linarith [show 65 / ((n : ℝ) - 1) * Real.exp (-overpartitionMu ((n : ℝ) - 1) / 4) =
    4 * ((65 / 4 : ℝ) * (Real.exp (-overpartitionMu ((n : ℝ) - 1) / 4) / ((n : ℝ) - 1))) by ring]

/-! ### 3. Two-Sided Asymptotic Bounds on $\Delta^2 \log r_\alpha(n - 1)$ -/

/-- Upper bound on the second forward difference of $\log r_\alpha$: for all $\alpha \ge 0$ and
$n \ge 4021$, $\Delta^2 \log r_\alpha(n - 1) < \log\bigl(1 + \frac{3\pi}{4 n^{5/2}}\bigr)$. -/
theorem fwdDiff_two_log_overpartitionRoot_lt {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 4021 ≤ n) :
    ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) (n - 1) <
      Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) := by
  have hdecomp := fwdDiff_two_log_overpartitionRoot_pred (α := α) (by omega : 2 ≤ n)
  have hmain := (fwdDiff_two_log_mainTerm_bounds (by omega : 2 ≤ n)).2
  have herr := (abs_lt.mp (fwdDiff_two_logError_div_abs_lt (by omega : 38 ≤ n))).2
  have hshift := (neg_mul_fwdDiff_two_log_div_le_bounds hα (by omega : 7 ≤ n)).2
  have halpha_le := lem5_alpha_term_nonpos hα (by omega : 4 ≤ n)
  have hexp_lt := lem5_exp_term_lt hn
  have hrat_lt := lem5_main_rational_bound (by omega : 93 ≤ n)
  have hxpos : 0 < 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) := by positivity
  have hquad := log_one_add_gt_sub_sq_div_two hxpos
  have hsq_eq : (3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) ^ 2 / 2 =
      9 * Real.pi ^ 2 / (32 * (n : ℝ) ^ (5 : ℕ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hr5 : ((n : ℝ) ^ ((5 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast]; norm_num
    rw [div_pow, mul_pow, mul_pow, hr5]; ring
  rw [hsq_eq] at hquad
  rw [overpartitionUpperBoundG2_def, overpartitionMu_def] at hmain
  rw [overpartitionMu_def] at herr
  have h549 : 4 / ((n : ℝ) - 1) ^ (3 : ℕ) + 5 / ((n : ℝ) - 1) ^ (3 : ℕ) =
      9 / ((n : ℝ) - 1) ^ (3 : ℕ) := by ring
  linarith [show -(Real.pi * Real.sqrt ((n : ℝ) - 1) / 12) =
    -(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 12 by ring]

/-- Lower bound on the second forward difference of $\log r_\alpha$ for positive shift parameters:
for all $\alpha > 0$ and $n \ge N(\alpha)$,
$\log\bigl(1 + \frac{3\pi}{4 n^{5/2}} - \frac{11 + 5\alpha}{n^{11/4}}\bigr) <
\Delta^2 \log r_\alpha(n - 1)$. -/
theorem fwdDiff_two_log_overpartitionRoot_gt_of_pos {α : ℝ} (hα : 0 < α) {n : ℕ}
    (hn : asymptoticThreshold α ≤ n) :
    Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) -
        (11 + 5 * α) / (n : ℝ) ^ ((11 : ℝ) / 4)) <
      ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) (n - 1) := by
  have hn5505 : 5505 ≤ n := le_trans (five_five_zero_five_le_asymptoticThreshold hα) hn
  have hn4522 : 4522 ≤ n := by omega
  have hth_eq := asymptoticThreshold_of_pos hα
  have hn1 : ⌊3490 / α⌋₊ + 2 ≤ n := by
    rw [hth_eq] at hn; exact le_trans (le_max_left _ _) hn
  have hn3 : ⌈((4 * (11 + 5 * α)) / (3 * Real.pi)) ^ (4 : ℕ)⌉₊ ≤ n := by
    rw [hth_eq] at hn; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hdecomp := fwdDiff_two_log_overpartitionRoot_pred (α := α) (by omega : 2 ≤ n)
  have hmain := (fwdDiff_two_log_mainTerm_bounds (by omega : 2 ≤ n)).1
  have herr := (abs_lt.mp (fwdDiff_two_logError_div_abs_lt (by omega : 38 ≤ n))).1
  have hshift := (neg_mul_fwdDiff_two_log_div_bounds hα (by omega : 7 ≤ n)).1
  have hexp_alpha := (lem6_exp_alpha_term_pos hα hn1 hn4522).1
  have hexp_alpha2 := (lem6_exp_alpha_term_pos hα hn1 hn4522).2
  have hlog_mu := lem6_log_mu_lt_log (by omega : 11 ≤ n)
  have hlog_q := lem6_log_lt_rpow_quarter hn5505
  have hx1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (5505 : ℝ) ≤ n := by exact_mod_cast hn5505
    linarith
  have hden_pos : (0 : ℝ) < ((n : ℝ) - 1) ^ (3 : ℕ) := pow_pos hx1_pos 3
  have hrp_eq : ((n : ℝ) - 1) ^ ((11 : ℝ) / 4) =
      ((n : ℝ) - 1) ^ (3 : ℕ) / ((n : ℝ) - 1) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast ((n : ℝ) - 1) 3, ← Real.rpow_sub hx1_pos]; norm_num
  have hlog_bd1 : (5 * Real.log (Real.pi * Real.sqrt ((n : ℝ) - 1)) +
      2 * α * Real.log ((n : ℝ) - 1)) / ((n : ℝ) - 1) ^ (3 : ℕ) <
      (5 + 2 * α) / ((n : ℝ) - 1) ^ ((11 : ℝ) / 4) := by
    have hnum : 5 * Real.log (Real.pi * Real.sqrt ((n : ℝ) - 1)) +
        2 * α * Real.log ((n : ℝ) - 1) < (5 + 2 * α) * ((n : ℝ) - 1) ^ ((1 : ℝ) / 4) := by
      nlinarith
    have hd := div_lt_div_of_pos_right hnum hden_pos
    rwa [show (5 + 2 * α) * ((n : ℝ) - 1) ^ ((1 : ℝ) / 4) / ((n : ℝ) - 1) ^ (3 : ℕ) =
        (5 + 2 * α) / ((n : ℝ) - 1) ^ ((11 : ℝ) / 4) by
      rw [hrp_eq]; field_simp [(Real.rpow_pos_of_pos hx1_pos _).ne']] at hd
  have hlow := lem6_log_lower_lt_shift hα hn5505 hn3
  rw [overpartitionLowerBoundG1_def, overpartitionMu_def] at hmain
  rw [overpartitionMu_def] at herr
  have herr_neg : -(5 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 12)) <
      ((fwdDiff 1)^[2] (fun k : ℕ ↦ overpartitionLogError k / (k : ℝ))) (n - 1) := by
    linarith [show -(Real.pi * Real.sqrt ((n : ℝ) - 1) / 12) =
      -(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 12 by ring]
  have herr_neg' : -5 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 12) =
      -(5 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 12)) := by ring
  have halg : 5 * Real.log (Real.pi * Real.sqrt ((n : ℝ) - 1)) / ((n : ℝ) - 1) ^ (3 : ℕ) +
      2 * α * Real.log ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ (3 : ℕ) =
      (5 * Real.log (Real.pi * Real.sqrt ((n : ℝ) - 1)) +
      2 * α * Real.log ((n : ℝ) - 1)) / ((n : ℝ) - 1) ^ (3 : ℕ) := by ring
  have hcombine :
      3 * Real.pi / (4 * ((n : ℝ) + 1) ^ ((5 : ℝ) / 2)) -
          (5 + 2 * α) / ((n : ℝ) - 1) ^ ((11 : ℝ) / 4) <
        ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) (n - 1) := by
    rw [hdecomp]
    have hshift' : -2 * α * Real.log ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ (3 : ℕ) +
        3 * α / ((n : ℝ) - 1) ^ (3 : ℕ) <
        -(α * ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (n - 1)) := by
      linarith [show -(α * ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (n - 1)) =
        -α * ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (n - 1) by ring]
    have hs1 : -5 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 12) +
        3 * α / ((n : ℝ) - 1) ^ (3 : ℕ) <
        ((fwdDiff 1)^[2] (fun k : ℕ ↦ overpartitionLogError k / (k : ℝ))) (n - 1) +
          3 * α / ((n : ℝ) - 1) ^ (3 : ℕ) := by linarith
    have hs2 : 0 < ((fwdDiff 1)^[2] (fun k : ℕ ↦ overpartitionLogError k / (k : ℝ))) (n - 1) +
        3 * α / ((n : ℝ) - 1) ^ (3 : ℕ) := lt_trans (lt_trans hexp_alpha hexp_alpha2) hs1
    linarith [show -2 * α * Real.log ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ (3 : ℕ) =
      -(2 * α * Real.log ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ (3 : ℕ)) by ring]
  exact hlow.trans hcombine

/-- Lower bound on the second forward difference of $\log r_0$: for all $n \ge 4522$,
$\log\bigl(1 + \frac{3\pi}{4 n^{5/2}} - \frac{11}{n^{11/4}}\bigr) <
\Delta^2 \log r_0(n - 1)$. -/
theorem fwdDiff_two_log_overpartitionRoot_zero_gt {n : ℕ} (hn : 4522 ≤ n) :
    Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) - 11 / (n : ℝ) ^ ((11 : ℝ) / 4)) <
      ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 0 k))) (n - 1) := by
  have hdecomp := fwdDiff_two_log_overpartitionRoot_pred (α := 0) (by omega : 2 ≤ n)
  have hmain := (fwdDiff_two_log_mainTerm_bounds (by omega : 2 ≤ n)).1
  have herr := (abs_lt.mp (fwdDiff_two_logError_div_abs_lt (by omega : 38 ≤ n))).1
  have hexp := lem6_exp_term_lt_four_five_two_two hn
  obtain ⟨hpos, hlow⟩ := thm_alpha_zero_lower_bound (by omega : 476 ≤ n)
  have hlog := log_one_add_lt hpos
  rw [overpartitionLowerBoundG1_def, overpartitionMu_def] at hmain
  rw [overpartitionMu_def] at herr
  rw [zero_mul, sub_zero] at hdecomp
  rw [show 1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) - 11 / (n : ℝ) ^ ((11 : ℝ) / 4) =
    1 + (3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) - 11 / (n : ℝ) ^ ((11 : ℝ) / 4)) by ring]
  linarith [show -(Real.pi * Real.sqrt ((n : ℝ) - 1) / 12) =
    -(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 12 by ring,
    show -5 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 12) =
      -(5 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 12)) by ring]

/-- Two-sided asymptotic bounds on $\Delta^2 \log r_\alpha(n - 1)$: for all $\alpha \ge 0$ and
$n \ge N(\alpha)$,
$\log\bigl(1 + \frac{3\pi}{4 n^{5/2}} - \frac{11 + 5\alpha}{n^{11/4}}\bigr) <
\Delta^2 \log r_\alpha(n - 1) < \log\bigl(1 + \frac{3\pi}{4 n^{5/2}}\bigr)$. -/
theorem fwdDiff_two_log_overpartitionRoot_bounds {α : ℝ} (hα : 0 ≤ α) {n : ℕ}
    (hn : asymptoticThreshold α ≤ n) :
    Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) -
        (11 + 5 * α) / (n : ℝ) ^ ((11 : ℝ) / 4)) <
      ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) (n - 1) ∧
    ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) (n - 1) <
      Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) := by
  have hn4522 : 4522 ≤ n := le_trans (le_asymptoticThreshold_four_five_two_two α) hn
  refine ⟨?_, fwdDiff_two_log_overpartitionRoot_lt hα (by omega)⟩
  rcases hα.eq_or_lt with rfl | hpos
  · simpa only [mul_zero, add_zero] using fwdDiff_two_log_overpartitionRoot_zero_gt hn4522
  · exact fwdDiff_two_log_overpartitionRoot_gt_of_pos hpos hn

/-- Two-sided asymptotic bounds on $\Delta^2 \log r_0(n - 1)$ for all $n \ge 4522$. -/
theorem fwdDiff_two_log_overpartitionRoot_zero_bounds {n : ℕ} (hn : 4522 ≤ n) :
    Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) - 11 / (n : ℝ) ^ ((11 : ℝ) / 4)) <
      ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 0 k))) (n - 1) ∧
    ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 0 k))) (n - 1) <
      Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) :=
  ⟨fwdDiff_two_log_overpartitionRoot_zero_gt hn,
    fwdDiff_two_log_overpartitionRoot_lt le_rfl (by omega)⟩

/-! ### 4. Log-Convexity, Ratio Bounds, and Second-Difference Asymptotics -/

/-- For all $\alpha \ge 0$ and $n \ge N(\alpha)$, the shifted root sequence $r_\alpha$ is strictly
log-convex at $n$. -/
theorem strictLogConvexAt_overpartitionRoot_of_asymptoticThreshold_le {α : ℝ} (hα : 0 ≤ α)
    {n : ℕ} (hn : asymptoticThreshold α ≤ n) :
    IsStrictLogConvexAt (overpartitionRoot α) n := by
  have hn4522 : 4522 ≤ n := le_trans (le_asymptoticThreshold_four_five_two_two α) hn
  refine (fwdDiff_two_log_overpartitionRoot_pred_pos_iff (by omega : 2 ≤ n)).mp ?_
  have hlo := (fwdDiff_two_log_overpartitionRoot_bounds hα hn).1
  have hnonneg : 0 ≤ 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) -
      (11 + 5 * α) / (n : ℝ) ^ ((11 : ℝ) / 4) := by
    rcases hα.eq_or_lt with rfl | hpos
    · simpa using (thm_alpha_zero_lower_bound (by omega : 476 ≤ n)).1.le
    · have hth := asymptoticThreshold_of_pos hpos
      have hn3 : ⌈((4 * (11 + 5 * α)) / (3 * Real.pi)) ^ (4 : ℕ)⌉₊ ≤ n := by
        rw [hth] at hn; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
      exact (lem6_shift_bound hpos (le_trans (five_five_zero_five_le_asymptoticThreshold hpos) hn)
        hn3).1
  have hlog0 : 0 ≤ Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) -
      (11 + 5 * α) / (n : ℝ) ^ ((11 : ℝ) / 4)) := by
    rw [show 1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) -
        (11 + 5 * α) / (n : ℝ) ^ ((11 : ℝ) / 4) =
      1 + (3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) -
        (11 + 5 * α) / (n : ℝ) ^ ((11 : ℝ) / 4)) by ring]
    exact Real.log_nonneg (by linarith)
  linarith

/-- For all $\alpha \ge 0$ and $n \ge N(\alpha)$, the shifted root sequence $r_\alpha$ is
log-convex at $n$. -/
theorem logConvexAt_overpartitionRoot_of_asymptoticThreshold_le {α : ℝ} (hα : 0 ≤ α)
    {n : ℕ} (hn : asymptoticThreshold α ≤ n) :
    IsLogConvexAt (overpartitionRoot α) n :=
  (strictLogConvexAt_overpartitionRoot_of_asymptoticThreshold_le hα hn).isLogConvexAt

/-- For all $\alpha \ge 0$, the shifted tail sequence $\{r_\alpha(k + N(\alpha))\}_{k \ge 0}$ is
log-convex at every $k \ge 1$. -/
theorem logConvexAt_overpartitionRoot_shift {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) :
    IsLogConvexAt (fun m ↦ overpartitionRoot α (m + asymptoticThreshold α)) k := by
  have h := logConvexAt_overpartitionRoot_of_asymptoticThreshold_le hα
    (n := k + asymptoticThreshold α) (by omega)
  rw [isLogConvexAt_iff] at h ⊢
  refine ⟨hk, ?_⟩
  have h1 : k - 1 + asymptoticThreshold α = k + asymptoticThreshold α - 1 := by omega
  have h2 : k + 1 + asymptoticThreshold α = k + asymptoticThreshold α + 1 := by omega
  simpa only [h1, h2] using h.2

private theorem tail_strictLogConvexAt_overpartitionRoot_one {n : ℕ} (hn : 281 ≤ n) :
    IsStrictLogConvexAt (overpartitionRoot 1) n := by
  refine (fwdDiff_two_log_overpartitionRoot_pred_pos_iff (by omega : 2 ≤ n)).mp ?_
  have hdecomp := fwdDiff_two_log_overpartitionRoot_pred (α := 1) (by omega : 2 ≤ n)
  have hmain := (fwdDiff_two_log_mainTerm_bounds (by omega : 2 ≤ n)).1
  have herr := (abs_lt.mp (fwdDiff_two_logError_div_abs_lt_sixty_five (by omega : 38 ≤ n))).1
  have hshift := (neg_mul_fwdDiff_two_log_div_bounds (by norm_num : (0 : ℝ) < 1)
    (by omega : 7 ≤ n)).1
  have htail := cor2_alpha_one_tail hn
  rw [overpartitionLowerBoundG1_def, overpartitionMu_def] at hmain
  rw [overpartitionMu_def] at herr
  rw [one_mul] at hdecomp
  have herr' : -(65 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 4)) <
      ((fwdDiff 1)^[2] (fun k : ℕ ↦ overpartitionLogError k / (k : ℝ))) (n - 1) := by
    linarith [show -(Real.pi * Real.sqrt ((n : ℝ) - 1) / 4) =
      -(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 4 by ring]
  have hshift' : -2 * Real.log ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ (3 : ℕ) +
      3 / ((n : ℝ) - 1) ^ (3 : ℕ) <
      -((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (n - 1) := by
    have hrew : -2 * (1 : ℝ) * Real.log ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ (3 : ℕ) +
        3 * (1 : ℝ) / ((n : ℝ) - 1) ^ (3 : ℕ) =
        -2 * Real.log ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ (3 : ℕ) + 3 / ((n : ℝ) - 1) ^ (3 : ℕ) := by
      ring
    have hrew2 : -1 * ((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (n - 1) =
        -((fwdDiff 1)^[2] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ))) (n - 1) := by ring
    linarith [hrew, hrew2]
  have hsub_ring : 3 * Real.pi / (4 * ((n : ℝ) + 1) ^ ((5 : ℝ) / 2)) -
      5 * Real.log (Real.pi * Real.sqrt ((n : ℝ) - 1)) / ((n : ℝ) - 1) ^ (3 : ℕ) -
      2 * Real.log ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ (3 : ℕ) + 3 / ((n : ℝ) - 1) ^ (3 : ℕ) -
      65 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 4) =
      (3 * Real.pi / (4 * ((n : ℝ) + 1) ^ ((5 : ℝ) / 2)) -
        5 * Real.log (Real.pi * Real.sqrt ((n : ℝ) - 1)) / ((n : ℝ) - 1) ^ (3 : ℕ)) +
      (-(65 / ((n : ℝ) - 1) * Real.exp (-(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 4))) +
      (-2 * Real.log ((n : ℝ) - 1) / ((n : ℝ) - 1) ^ (3 : ℕ) + 3 / ((n : ℝ) - 1) ^ (3 : ℕ)) := by
    ring
  linarith [hsub_ring]

/-- The sequence $\{\sqrt[n]{\overline{p}(n)/n}\}_{n \ge 19}$ is strictly log-convex at every
$n \ge 19$. -/
theorem strictLogConvexAt_overpartitionRoot_one {n : ℕ} (hn : 19 ≤ n) :
    IsStrictLogConvexAt (overpartitionRoot 1) n := by
  by_cases h280 : n ≤ 280
  · exact finite_strictLogConvexAt_overpartitionRoot_one hn h280
  · exact tail_strictLogConvexAt_overpartitionRoot_one (by omega)

/-- The sequence $\{\sqrt[n]{\overline{p}(n)/n}\}_{n \ge 19}$ is log-convex at every
$n \ge 19$. -/
theorem logConvexAt_overpartitionRoot_one {n : ℕ} (hn : 19 ≤ n) :
    IsLogConvexAt (overpartitionRoot 1) n :=
  (strictLogConvexAt_overpartitionRoot_one hn).isLogConvexAt

private theorem tail_strictLogConvexAt_overpartitionRoot_zero {n : ℕ} (hn : 255 ≤ n) :
    IsStrictLogConvexAt (overpartitionRoot 0) n := by
  refine (fwdDiff_two_log_overpartitionRoot_pred_pos_iff (by omega : 2 ≤ n)).mp ?_
  have hdecomp := fwdDiff_two_log_overpartitionRoot_pred (α := 0) (by omega : 2 ≤ n)
  have hmain := (fwdDiff_two_log_mainTerm_bounds (by omega : 2 ≤ n)).1
  have herr := (abs_lt.mp (fwdDiff_two_logError_div_abs_lt_sixty_five (by omega : 38 ≤ n))).1
  have htail := cor2_alpha_zero_tail hn
  rw [overpartitionLowerBoundG1_def, overpartitionMu_def] at hmain
  rw [overpartitionMu_def] at herr
  rw [zero_mul, sub_zero] at hdecomp
  linarith [show -(Real.pi * Real.sqrt ((n : ℝ) - 1) / 4) =
    -(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 4 by ring]

/-- The sequence $\{\sqrt[n]{\overline{p}(n)}\}_{n \ge 4}$ is strictly log-convex at every
$n \ge 4$. -/
theorem strictLogConvexAt_overpartitionRoot_zero {n : ℕ} (hn : 4 ≤ n) :
    IsStrictLogConvexAt (overpartitionRoot 0) n := by
  by_cases h254 : n ≤ 254
  · exact finite_strictLogConvexAt_overpartitionRoot_zero hn h254
  · exact tail_strictLogConvexAt_overpartitionRoot_zero (by omega)

/-- The sequence $\{\sqrt[n]{\overline{p}(n)}\}_{n \ge 4}$ is log-convex at every $n \ge 4$. -/
theorem logConvexAt_overpartitionRoot_zero {n : ℕ} (hn : 4 ≤ n) :
    IsLogConvexAt (overpartitionRoot 0) n :=
  (strictLogConvexAt_overpartitionRoot_zero hn).isLogConvexAt

/-- Logarithmic upper bound for $r_0$: for all $n \ge 2$,
$\Delta^2 \log r_0(n - 1) < \log\bigl(1 + \frac{3\pi}{4 n^{5/2}}\bigr)$. -/
theorem overpartitionRoot_zero_upper_bound {n : ℕ} (hn : 2 ≤ n) :
    ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 0 k))) (n - 1) <
      Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) := by
  by_cases h304 : n ≤ 304
  · exact finite_cor3_upper_bound hn h304
  · have hn305 : 305 ≤ n := by omega
    have hdecomp := fwdDiff_two_log_overpartitionRoot_pred (α := 0) hn
    have hmain := (fwdDiff_two_log_mainTerm_bounds hn).2
    have herr := (abs_lt.mp (fwdDiff_two_logError_div_abs_lt_sixty_five (by omega : 38 ≤ n))).2
    have htail := cor3_tail hn305
    rw [overpartitionUpperBoundG2_def, overpartitionMu_def] at hmain
    rw [overpartitionMu_def] at herr
    rw [zero_mul, sub_zero] at hdecomp
    linarith [show -(Real.pi * Real.sqrt ((n : ℝ) - 1) / 4) =
      -(Real.pi * Real.sqrt ((n : ℝ) - 1)) / 4 by ring]

/-- Ratio inequality for consecutive root overpartition values: for all $n \ge 2$,
$\frac{r_0(n - 1)}{r_0(n)} < \frac{r_0(n)}{r_0(n + 1)} \bigl(1 + \frac{3\pi}{4 n^{5/2}}\bigr)$. -/
theorem overpartitionRoot_zero_ratio_bound {n : ℕ} (hn : 2 ≤ n) :
    overpartitionRoot 0 (n - 1) / overpartitionRoot 0 n <
      (overpartitionRoot 0 n / overpartitionRoot 0 (n + 1)) *
        (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) := by
  have hlog := overpartitionRoot_zero_upper_bound hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrhs_pos : 0 < 1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) := by positivity
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [exp_fwdDiff_two_log_overpartitionRoot_pred hn, Real.exp_log hrhs_pos] at hexp
  have hr_cur : 0 < overpartitionRoot 0 n := overpartitionRoot_pos (by omega)
  have hr_next : 0 < overpartitionRoot 0 (n + 1) := overpartitionRoot_pos (by omega)
  rw [div_lt_iff₀ (pow_pos hr_cur 2)] at hexp
  rw [div_lt_iff₀ hr_cur]
  have hrew : overpartitionRoot 0 n / overpartitionRoot 0 (n + 1) *
      (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) * overpartitionRoot 0 n =
      ((1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) * overpartitionRoot 0 n ^ 2) /
        overpartitionRoot 0 (n + 1) := by
    field_simp [hr_next.ne']
  rw [hrew, lt_div_iff₀ hr_next]
  linarith

private lemma tendsto_nat_add_one_rpow_div_rpow (p : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ p) atTop (nhds 1) := by
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (nhds 1) := by
    have h : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := fun n ↦ by
      field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
    simp_rw [h]
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcomp := (Real.continuousAt_rpow_const (1 : ℝ) p (Or.inl one_ne_zero)).tendsto.comp hratio
  rw [Real.one_rpow] at hcomp
  exact hcomp

private lemma tendsto_rpow_fwdDiff_two_log_overpartitionRoot_pred_of_nonneg {α : ℝ}
    (hα : 0 ≤ α) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ ((5 : ℝ) / 2) *
          ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) (n - 1))
      atTop (nhds (3 * Real.pi / 4)) := by
  let L : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ ((5 : ℝ) / 2) *
      Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) -
        (11 + 5 * α) / (n : ℝ) ^ ((11 : ℝ) / 4))
  let U : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ ((5 : ℝ) / 2) *
      Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)))
  let A : ℕ → ℝ := fun n ↦
    3 * Real.pi / 4 - (11 + 5 * α) / (n : ℝ) ^ ((1 : ℝ) / 4)
  have hA_tend : Tendsto A atTop (nhds (3 * Real.pi / 4)) := by
    have hq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 4)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop |>.congr fun n ↦ by
        simp only [Function.comp_apply, neg_div]
    have hdiv : Tendsto (fun n : ℕ ↦ (11 + 5 * α) / (n : ℝ) ^ ((1 : ℝ) / 4)) atTop (nhds 0) := by
      have hconst := hq.const_mul (11 + 5 * α)
      simp only [mul_zero] at hconst
      refine hconst.congr fun n ↦ ?_
      rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (Nat.cast_nonneg n),
        div_eq_mul_inv]
      ring
    simpa only [sub_zero] using (tendsto_const_nhds (x := 3 * Real.pi / 4)).sub hdiv
  have hB_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(5 : ℝ) / 2)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp
      tendsto_natCast_atTop_atTop |>.congr fun n ↦ by
      simp only [Function.comp_apply, neg_div]
  have hlog_deriv : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)
    simpa using h
  have hU_tend : Tendsto U atTop (nhds (3 * Real.pi / 4)) := by
    let g : ℝ → ℝ := fun x ↦ if x = 0 then 1 else Real.log (1 + x) / x
    have hg_cont : Tendsto g (𝓝[≠] 0) (nhds 1) := by
      have hsl := hlog_deriv.tendsto_slope_zero
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := hx
      dsimp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)]
      simp only [zero_add, add_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
      rw [Real.log_one, sub_zero]
    have hx_tend : Tendsto (fun n : ℕ ↦ 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)))
        atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hmul := hB_tend.const_mul (3 * Real.pi / 4)
        simp only [mul_zero] at hmul
        refine hmul.congr' (Eventually.of_forall fun n ↦ ?_)
        rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
        ring
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        exact ne_of_gt (by positivity)
    have hg_lim := (hg_cont.comp hx_tend).const_mul (3 * Real.pi / 4)
    rw [mul_one] at hg_lim
    refine hg_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrp_ne : (n : ℝ) ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hx_ne : 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) ≠ 0 := by positivity
    dsimp only [Function.comp_apply, g, U]
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx_ne)]
    field_simp [hrp_ne, Real.pi_ne_zero]
  have hL_tend : Tendsto L atTop (nhds (3 * Real.pi / 4)) := by
    have hL_lo : ∀ᶠ n : ℕ in atTop, A n - (A n) ^ 2 / ((n : ℝ) ^ ((5 : ℝ) / 2)) ≤ L n := by
      filter_upwards [eventually_ge_atTop (asymptoticThreshold α)] with n hn
      have hn4522 : 4522 ≤ n := le_trans (le_asymptoticThreshold_four_five_two_two α) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hrp_pos : 0 < (n : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
      have hrp_11 : (n : ℝ) ^ ((11 : ℝ) / 4) =
          (n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hA_nn : 0 ≤ A n := by
        rcases hα.eq_or_lt with rfl | hpos
        · have h1 := (thm_alpha_zero_lower_bound (by omega : 476 ≤ n)).1
          dsimp only [A]
          have hd : 3 * Real.pi / 4 - (11 + 5 * 0) / (n : ℝ) ^ ((1 : ℝ) / 4) =
              (n : ℝ) ^ ((5 : ℝ) / 2) *
                (3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) - 11 / (n : ℝ) ^ ((11 : ℝ) / 4)) := by
            rw [hrp_11]; field_simp [hrp_pos.ne', (Real.rpow_pos_of_pos hn_pos _).ne']; ring
          rw [hd]; exact mul_nonneg hrp_pos.le h1.le
        · have hth := asymptoticThreshold_of_pos hpos
          have hn3 : ⌈((4 * (11 + 5 * α)) / (3 * Real.pi)) ^ (4 : ℕ)⌉₊ ≤ n := by
            rw [hth] at hn; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
          have h1 := (lem6_shift_bound hpos
            (le_trans (five_five_zero_five_le_asymptoticThreshold hpos) hn) hn3).1
          dsimp only [A]
          have hd : 3 * Real.pi / 4 - (11 + 5 * α) / (n : ℝ) ^ ((1 : ℝ) / 4) =
              (n : ℝ) ^ ((5 : ℝ) / 2) * (3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) -
                (11 + 5 * α) / (n : ℝ) ^ ((11 : ℝ) / 4)) := by
            rw [hrp_11]; field_simp [hrp_pos.ne', (Real.rpow_pos_of_pos hn_pos _).ne']
          rw [hd]; exact mul_nonneg hrp_pos.le h1
      set y : ℝ := A n / (n : ℝ) ^ ((5 : ℝ) / 2)
      have hy_nn : 0 ≤ y := div_nonneg hA_nn hrp_pos.le
      have hlog_y : y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
        rcases hy_nn.eq_or_lt with hy0 | hy_pos
        · simp [← hy0]
        · exact (log_one_add_gt_sub_sq_div_two hy_pos).le
      have harg_eq : 1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) -
          (11 + 5 * α) / (n : ℝ) ^ ((11 : ℝ) / 4) = 1 + y := by
        dsimp only [y, A]; rw [hrp_11]
        field_simp [hrp_pos.ne', (Real.rpow_pos_of_pos hn_pos _).ne']; ring
      have hmul_le := mul_le_mul_of_nonneg_left hlog_y hrp_pos.le
      have hlhs_eq : (n : ℝ) ^ ((5 : ℝ) / 2) * (y - y ^ 2 / 2) =
          A n - (A n) ^ 2 / (2 * (n : ℝ) ^ ((5 : ℝ) / 2)) := by
        dsimp only [y]; field_simp [hrp_pos.ne']
      have hrhs_eq : (n : ℝ) ^ ((5 : ℝ) / 2) * Real.log (1 + y) = L n := by
        dsimp only [L]; rw [harg_eq]
      rw [hlhs_eq, hrhs_eq] at hmul_le
      have h2_le : (A n) ^ 2 / (2 * (n : ℝ) ^ ((5 : ℝ) / 2)) ≤
          (A n) ^ 2 / (n : ℝ) ^ ((5 : ℝ) / 2) := by
        rw [div_le_div_iff₀ (by positivity) hrp_pos]
        nlinarith [sq_nonneg (A n)]
      linarith
    have hL_hi : ∀ᶠ n : ℕ in atTop, L n ≤ A n := by
      filter_upwards [eventually_ge_atTop (asymptoticThreshold α)] with n hn
      have hn4522 : 4522 ≤ n := le_trans (le_asymptoticThreshold_four_five_two_two α) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hrp_pos : 0 < (n : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
      have hrp_11 : (n : ℝ) ^ ((11 : ℝ) / 4) =
          (n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hA_nn : 0 ≤ A n := by
        rcases hα.eq_or_lt with rfl | hpos
        · have h1 := (thm_alpha_zero_lower_bound (by omega : 476 ≤ n)).1
          dsimp only [A]
          have hd : 3 * Real.pi / 4 - (11 + 5 * 0) / (n : ℝ) ^ ((1 : ℝ) / 4) =
              (n : ℝ) ^ ((5 : ℝ) / 2) *
                (3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) - 11 / (n : ℝ) ^ ((11 : ℝ) / 4)) := by
            rw [hrp_11]; field_simp [hrp_pos.ne', (Real.rpow_pos_of_pos hn_pos _).ne']; ring
          rw [hd]; exact mul_nonneg hrp_pos.le h1.le
        · have hth := asymptoticThreshold_of_pos hpos
          have hn3 : ⌈((4 * (11 + 5 * α)) / (3 * Real.pi)) ^ (4 : ℕ)⌉₊ ≤ n := by
            rw [hth] at hn; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
          have h1 := (lem6_shift_bound hpos
            (le_trans (five_five_zero_five_le_asymptoticThreshold hpos) hn) hn3).1
          dsimp only [A]
          have hd : 3 * Real.pi / 4 - (11 + 5 * α) / (n : ℝ) ^ ((1 : ℝ) / 4) =
              (n : ℝ) ^ ((5 : ℝ) / 2) * (3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) -
                (11 + 5 * α) / (n : ℝ) ^ ((11 : ℝ) / 4)) := by
            rw [hrp_11]; field_simp [hrp_pos.ne', (Real.rpow_pos_of_pos hn_pos _).ne']
          rw [hd]; exact mul_nonneg hrp_pos.le h1
      set y : ℝ := A n / (n : ℝ) ^ ((5 : ℝ) / 2)
      have hy_nn : 0 ≤ y := div_nonneg hA_nn hrp_pos.le
      have harg_eq : 1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) -
          (11 + 5 * α) / (n : ℝ) ^ ((11 : ℝ) / 4) = 1 + y := by
        dsimp only [y, A]; rw [hrp_11]
        field_simp [hrp_pos.ne', (Real.rpow_pos_of_pos hn_pos _).ne']; ring
      have hlog_y : Real.log (1 + y) ≤ y := Real.log_le_sub_one_of_pos (by linarith) |>.trans_eq
        (by ring)
      have hmul_le := mul_le_mul_of_nonneg_left hlog_y hrp_pos.le
      have hlhs_eq : (n : ℝ) ^ ((5 : ℝ) / 2) * Real.log (1 + y) = L n := by
        dsimp only [L]; rw [harg_eq]
      have hrhs_eq : (n : ℝ) ^ ((5 : ℝ) / 2) * y = A n := by
        dsimp only [y]; field_simp [hrp_pos.ne']
      rwa [hlhs_eq, hrhs_eq] at hmul_le
    have hL_lo_tend : Tendsto (fun n : ℕ ↦ A n - (A n) ^ 2 / (n : ℝ) ^ ((5 : ℝ) / 2))
        atTop (nhds (3 * Real.pi / 4)) := by
      have hB' : Tendsto (fun n : ℕ ↦ (A n) ^ 2 / (n : ℝ) ^ ((5 : ℝ) / 2)) atTop (nhds 0) := by
        have hmul := (hA_tend.pow 2).mul hB_tend
        rw [mul_zero] at hmul
        refine hmul.congr fun n ↦ ?_
        rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg n),
          div_eq_mul_inv]
        ring
      simpa only [sub_zero] using hA_tend.sub hB'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lo_tend hA_tend hL_lo hL_hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tend hU_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop (asymptoticThreshold α)] with n hn
    have h1 := (fwdDiff_two_log_overpartitionRoot_bounds hα hn).1
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    exact mul_le_mul_of_nonneg_left h1.le hn_pos
  · filter_upwards [eventually_ge_atTop (asymptoticThreshold α)] with n hn
    have h2 := (fwdDiff_two_log_overpartitionRoot_bounds hα hn).2
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    exact mul_le_mul_of_nonneg_left h2.le hn_pos

private lemma fwdDiff_two_log_overpartitionRoot_affine (α : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) m =
      (1 - α) * ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 0 k))) m +
        α * ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 1 k))) m := by
  repeat rw [fwdDiff_two_nat]
  repeat rw [log_overpartitionRoot (by omega)]
  ring

/-- Shifted asymptotic growth of $\Delta^2 \log r_\alpha$: for every $\alpha \in \mathbb{R}$,
$\lim_{n \to \infty} n^{5/2} \Delta^2 \log r_\alpha(n - 1) = \frac{3\pi}{4}$. -/
theorem tendsto_rpow_fwdDiff_two_log_overpartitionRoot_pred (α : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ ((5 : ℝ) / 2) *
          ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) (n - 1))
      atTop (nhds (3 * Real.pi / 4)) := by
  have h0 := tendsto_rpow_fwdDiff_two_log_overpartitionRoot_pred_of_nonneg (le_refl (0 : ℝ))
  have h1 := tendsto_rpow_fwdDiff_two_log_overpartitionRoot_pred_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 1)
  have hcomb := (h0.const_mul (1 - α)).add (h1.const_mul α)
  rw [show (1 - α) * (3 * Real.pi / 4) + α * (3 * Real.pi / 4) = 3 * Real.pi / 4 by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [fwdDiff_two_log_overpartitionRoot_affine α (by omega : 1 ≤ n - 1)]
  ring

/-- Asymptotic growth of $\Delta^2 \log r_\alpha$: for every $\alpha \in \mathbb{R}$,
$\lim_{n \to \infty} n^{5/2} \Delta^2 \log r_\alpha(n) = \frac{3\pi}{4}$. -/
theorem tendsto_rpow_fwdDiff_two_log_overpartitionRoot (α : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ ((5 : ℝ) / 2) *
          ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) n)
      atTop (nhds (3 * Real.pi / 4)) := by
  have hshift := (tendsto_add_atTop_iff_nat 1
    (f := fun n : ℕ ↦ (n : ℝ) ^ ((5 : ℝ) / 2) *
      ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) (n - 1))).mpr
    (tendsto_rpow_fwdDiff_two_log_overpartitionRoot_pred α)
  have hrat := tendsto_nat_add_one_rpow_div_rpow ((5 : ℝ) / 2)
  have hmul := hrat.mul hshift
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiv : ((n : ℝ) / ((n : ℝ) + 1)) ^ ((5 : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) =
      (n : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [Nat.cast_add_one, Real.div_rpow hn_pos.le hnp1_pos.le]
    field_simp [(Real.rpow_pos_of_pos hnp1_pos _).ne']
  rw [Nat.add_sub_cancel]
  calc ((n : ℝ) / ((n : ℝ) + 1)) ^ ((5 : ℝ) / 2) *
        (((n + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) *
          ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) n)
      = (((n : ℝ) / ((n : ℝ) + 1)) ^ ((5 : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2)) *
          ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot α k))) n := by ring
    _ = _ := by rw [hdiv]

/-- For every $\alpha \in \mathbb{R}$, `HasHigherOrderDiffAsymptotic α 2` holds unconditionally
with scaling exponent $\beta = 5/2$ and asymptotic constant $c = 3\pi/4$. -/
theorem hasHigherOrderDiffAsymptotic_two (α : ℝ) :
    HasHigherOrderDiffAsymptotic α 2 := by
  rw [hasHigherOrderDiffAsymptotic_iff_exists_tendsto]
  refine ⟨3 * Real.pi / 4, by positivity, (5 : ℝ) / 2, ?_⟩
  simpa only [show (-1 : ℝ) ^ (2 : ℕ) = 1 by norm_num, one_mul] using
    tendsto_rpow_fwdDiff_two_log_overpartitionRoot α

/-! ### 5. Counterexamples for Truncation and Boundary Discrepancies -/

private lemma pi_gt_d24 : (3141592653589793238462643 / 10 ^ 24 : ℝ) < Real.pi := by
  pi_lower_bound [
    47768254910043/33777256972339, 56301546975791/30470177655496,
    73305782368100/37370963774029, 648621354059500/325879877712969,
    2-618351470307/256674548888236, 2-721990112995/1198597163727924,
    2-200975955704/1334534292874627, 2-159379483301/4233250357072407,
    2-231946999927/24642755502688626, 2-45542145984/19354133637322855,
    2-41753390420/70976065066208783, 2-7688167541/52276076656578092,
    2-5880302417/159933630712435340, 2-2837362011/308684536842917090,
    2-2236989182/973473200098595675, 2-405824691/706412822643779185,
    2-231874085/1614478670317398851, 2-148862303/4145957285492570712,
    2-76178799/8486609177702037857, 2-33203338/14795914700675957853,
    2-16131039/28752949727794684645, 2-8089051/57673675390297963156,
    2-5302593/151226653118574016426, 2-411512/46944264798848785315,
    2-1386665/632749168406224996836, 2-308087/562332771207951780421,
    2-282094/2059557212879945523365, 2-144091/4208010923466422226162,
    2-44804/5233795904393461937733, 2-17182/8028486852003255331311,
    2-3643/6808934373611421061123, 2-8387/62702753325807288979115,
    2-4744/141868063325446418940949, 2-1762/210768573001211290196821,
    2-1817/869390458894894243558283, 2-72/137801019351529742512247,
    2-455/3483303544719224046837241, 2-89/2725397938285810463019885,
    2-73/8941755033477041069683200, 2-39/19108408016745457628364089,
    2-19/37236897673657814865530015]

private lemma exp_ge_of_taylor_cert {N : ℕ} {x b : ℝ} (hx : 0 ≤ x)
    (hb : b ≤ ∑ k ∈ Finset.range N, x ^ k / k.factorial) :
    b ≤ Real.exp x :=
  hb.trans (Real.sum_le_exp_of_nonneg hx N)

private lemma exp_01_ge_cert :
    (55258545903782381240585391 / 50000000000000000000000000 : ℝ) ≤
      Real.exp ((1 / 10 : ℝ)) := by
  refine exp_ge_of_taylor_cert (N := 16) (by norm_num) ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_mul, pow_zero]
  norm_num

private lemma exp_654_ge_cert : (25284776345778872012093782151 : ℝ) ≤ Real.exp (654 / 10) := by
  have h1 : (55258545903782381240585391 / 50000000000000000000000000 : ℝ) ≤
      Real.exp (1 / 10) := exp_01_ge_cert
  have hsq : ∀ {a b x : ℝ}, 0 ≤ a → a ≤ Real.exp x → b ≤ a ^ 2 → b ≤ Real.exp (2 * x) :=
    fun ha hx hba ↦ hba.trans ((pow_le_pow_left₀ ha hx 2).trans_eq (by
      rw [← Real.exp_nat_mul]; simp))
  have hmul : ∀ {a b c x y : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ Real.exp x → b ≤ Real.exp y →
      c ≤ a * b → c ≤ Real.exp (x + y) := fun ha hb hx hy hc ↦
    hc.trans ((mul_le_mul hx hy hb (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm)
  have h2 := hsq (by norm_num) h1
    (by norm_num : (61070137908008491696053599 / 50000000000000000000000000 : ℝ) ≤ _)
  have h4 := hsq (by norm_num) h2
    (by norm_num : (149182469764127031782485291 / 100000000000000000000000000 : ℝ) ≤ _)
  have h8 := hsq (by norm_num) h4
    (by norm_num : (11127704642462338022897687 / 5000000000000000000000000 : ℝ) ≤ _)
  have h16 := hsq (by norm_num) h8
    (by norm_num : (495303242439511480365428577 / 100000000000000000000000000 : ℝ) ≤ _)
  have h32 := hsq (by norm_num) h16
    (by norm_num : (245325301971093486435602579 / 10000000000000000000000000 : ℝ) ≤ _)
  have h64 := hsq (by norm_num) h32
    (by norm_num : (60184503787208205660929799 / 100000000000000000000000 : ℝ) ≤ _)
  have h128 := hsq (by norm_num) h64
    (by norm_num : (905543624028119712536613 / 2500000000000000000 : ℝ) ≤ _)
  have h256 := hsq (by norm_num) h128
    (by norm_num : (656007404014384503034621 / 5000000000000 : ℝ) ≤ _)
  have h512 := hsq (by norm_num) h256
    (by norm_num : (172138285648676758794940241 / 10000 : ℝ) ≤ _)
  have ha := hmul (by norm_num) (by norm_num) h512 h128 (by
    norm_num : (6235149080811616882909208968 : ℝ) ≤ _)
  have hb := hmul (by norm_num) (by norm_num) ha h8 (by
    norm_num : (13876579474598441762793829694 : ℝ) ≤ _)
  have hc := hmul (by norm_num) (by norm_num) hb h4 (by
    norm_num : (20701423978987878109449624014 : ℝ) ≤ _)
  have hd := hmul (by norm_num) (by norm_num) hc h2 (by
    norm_num : (25284776345778872012093782151 : ℝ) ≤ _)
  refine hd.trans_eq ?_
  congr 1; norm_num

private lemma exp_mu_434_ge_cert :
    (26521481051196545578576893523 : ℝ) ≤ Real.exp (overpartitionMu 434) := by
  have hsq : (20832666655999658653012721 / 10 ^ 24 : ℝ) < Real.sqrt 434 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20832666655999658653012721 / 10 ^ 24)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpi := pi_gt_d24
  have hmu_lo : (3141592653589793238462643 / 10 ^ 24 : ℝ) *
      (20832666655999658653012721 / 10 ^ 24) < overpartitionMu 434 := by
    rw [overpartitionMu_def]
    exact mul_lt_mul' hpi.le hsq (by positivity) (by positivity)
  set c₁ : ℝ := 47 / 1000
  set c₂ : ℝ := 752 / 10 ^ 6
  set c₃ : ℝ := 521 / 10 ^ 9
  set c₄ : ℝ := (3141592653589793238462643 / 10 ^ 24 : ℝ) *
      (20832666655999658653012721 / 10 ^ 24) - (654 / 10 + c₁ + c₂ + c₃)
  have hc₄_lo : (17357192766739881 / 10 ^ 26 : ℝ) ≤ c₄ := by
    dsimp only [c₁, c₂, c₃, c₄]; norm_num
  have hec1 : (26203050226991390954618761 / 25000000000000000000000000 : ℝ) ≤ Real.exp c₁ := by
    refine exp_ge_of_taylor_cert (N := 13) (by dsimp only [c₁]; norm_num) ?_
    dsimp only [c₁]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, pow_zero]
    norm_num
  have hec2 : (50037614141144491405994121 / 50000000000000000000000000 : ℝ) ≤ Real.exp c₂ := by
    refine exp_ge_of_taylor_cert (N := 7) (by dsimp only [c₂]; norm_num) ?_
    dsimp only [c₂]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, pow_zero]
    norm_num
  have hec3 : (25000013025003393013089253 / 25000000000000000000000000 : ℝ) ≤ Real.exp c₃ := by
    refine exp_ge_of_taylor_cert (N := 4) (by dsimp only [c₃]; norm_num) ?_
    dsimp only [c₃]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, pow_zero]
    norm_num
  have hec4 : (100000000017357192768246241 / 100000000000000000000000000 : ℝ) ≤ Real.exp c₄ := by
    have he_lo := exp_ge_of_taylor_cert (N := 3)
      (by norm_num : (0 : ℝ) ≤ 17357192766739881 / 10 ^ 26)
      (by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          Nat.cast_one, Nat.cast_mul, pow_zero]
        norm_num : (100000000017357192768246241 / 100000000000000000000000000 : ℝ) ≤ _)
    exact he_lo.trans (Real.exp_le_exp.mpr hc₄_lo)
  have hmul : ∀ {a b c x y : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ Real.exp x → b ≤ Real.exp y →
      c ≤ a * b → c ≤ Real.exp (x + y) := fun ha hb hx hy hc ↦
    hc.trans ((mul_le_mul hx hy hb (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm)
  have hp1 := hmul (by norm_num) (by norm_num) exp_654_ge_cert hec1
    (by norm_num : (26501530582667504999251305456 : ℝ) ≤ _)
  have hp2 := hmul (by norm_num) (by norm_num) hp1 hec2
    (by norm_num : (26521467228905135221332222816 : ℝ) ≤ _)
  have hp3 := hmul (by norm_num) (by norm_num) hp2 hec3
    (by norm_num : (26521481046593160988325827914 : ℝ) ≤ _)
  have hp4 := hmul (by norm_num) (by norm_num) hp3 hec4
    (by norm_num : (26521481051196545578576893523 : ℝ) ≤ _)
  refine hp4.trans (Real.exp_le_exp.mpr ?_)
  have heq : 654 / 10 + c₁ + c₂ + c₃ + c₄ =
      (3141592653589793238462643 / 10 ^ 24 : ℝ) * (20832666655999658653012721 / 10 ^ 24) := by
    dsimp only [c₄]; ring
  linarith

/-- At $n = 434$, the $k = 1$ Rademacher--Zuckerman truncation remainder
$\bigl|\overline{p}(434) - \overline{T}(434) - \frac{1}{8 \cdot 434}
\bigl(1 + \frac{1}{\overline{\mu}(434)}\bigr) e^{-\overline{\mu}(434)}\bigr|$ strictly exceeds the
$N = 3$ error bound $\frac{9\sqrt{3}}{2 \cdot 434 \, \overline{\mu}(434)} e^{\overline{\mu}(434)/3}$
because the $k = 3$ odd-modulus term is omitted. -/
theorem errata_k1_remainder_exceeds_engel_bound_at_434 :
    9 * Real.sqrt 3 / (2 * (434 : ℝ) * overpartitionMu 434) * Real.exp (overpartitionMu 434 / 3) <
      |(Nat.Partition.overpartitionCount 434 : ℝ) - overpartitionMainTerm 434 -
        (1 / (8 * (434 : ℝ))) * (1 + 1 / overpartitionMu 434) *
          Real.exp (-overpartitionMu 434)| := by
  have hp434 : (Nat.Partition.overpartitionCount 434 : ℝ) = 7521961319721761451429856 := by
    rw [overpartitionCount_four_three_four]; norm_num
  have hpi_lo : (3141592653589793238462643 / 10 ^ 24 : ℝ) < Real.pi := pi_gt_d24
  have hpi_hi : Real.pi < 3141593 / 10 ^ 6 := by linarith [Real.pi_lt_d6]
  have hs434_lo : (20832666655999658653012721 / 10 ^ 24 : ℝ) < Real.sqrt 434 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20832666655999658653012721 / 10 ^ 24)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs434_hi : Real.sqrt 434 < 208327 / 10 ^ 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 208327 / 10 ^ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmu_lo : (654477525211735719276673988127 / 10 ^ 28 : ℝ) < overpartitionMu 434 := by
    have hmul : (3141592653589793238462643 / 10 ^ 24 : ℝ) *
        (20832666655999658653012721 / 10 ^ 24) < overpartitionMu 434 := by
      rw [overpartitionMu_def]
      exact mul_lt_mul' hpi_lo.le hs434_lo (by positivity) (by positivity)
    linarith
  have hmu_hi : overpartitionMu 434 < 6544792 / 10 ^ 5 := by
    have hmul : overpartitionMu 434 < (3141593 / 10 ^ 6 : ℝ) * (208327 / 10 ^ 4) := by
      rw [overpartitionMu_def]
      exact mul_lt_mul'' hpi_hi hs434_hi Real.pi_pos.le (Real.sqrt_nonneg _)
    linarith
  have hT_lo : (7521961319721761452249498 : ℝ) < overpartitionMainTerm 434 := by
    rw [overpartitionMainTerm_eq_div_eight (by decide : 1 ≤ 434)]
    have h1_mu : (644477525211735719276673988127 / 654477525211735719276673988127 : ℝ) ≤
        1 - 1 / overpartitionMu 434 := by
      have hdiv : 1 / overpartitionMu 434 ≤
          1 / (654477525211735719276673988127 / 10 ^ 28 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) hmu_lo.le
      linarith
    have hexp := exp_mu_434_ge_cert
    have hmul := mul_le_mul h1_mu hexp (by norm_num) (by linarith)
    have hm2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 1 / (8 * (434 : ℝ)))
    linarith [hm2]
  have hT_neg_lt : (1 / (8 * (434 : ℝ))) * (1 + 1 / overpartitionMu 434) *
      Real.exp (-overpartitionMu 434) < 1 := by
    have h1 : 1 + 1 / overpartitionMu 434 < 2 := by
      have : 1 / overpartitionMu 434 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have h2 : Real.exp (-overpartitionMu 434) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-overpartitionMu 434)]
  have hrem_gt : (819641 : ℝ) <
      |(Nat.Partition.overpartitionCount 434 : ℝ) - overpartitionMainTerm 434 -
        (1 / (8 * (434 : ℝ))) * (1 + 1 / overpartitionMu 434) *
          Real.exp (-overpartitionMu 434)| := by
    rw [hp434]
    have hneg : (7521961319721761451429856 : ℝ) - overpartitionMainTerm 434 -
        (1 / (8 * (434 : ℝ))) * (1 + 1 / overpartitionMu 434) *
          Real.exp (-overpartitionMu 434) < -819641 := by
      have hT_neg_pos : 0 < (1 / (8 * (434 : ℝ))) * (1 + 1 / overpartitionMu 434) *
          Real.exp (-overpartitionMu 434) := by positivity
      linarith
    rw [abs_of_neg (by linarith)]; linarith
  have hexp3_lt : Real.exp (overpartitionMu 434 / 3) <
      (27182819 / 10 ^ 7 : ℝ) ^ (22 : ℕ) /
        (1 + (184 / 1000 : ℝ) + (184 / 1000 : ℝ) ^ 2 / 2 + (184 / 1000 : ℝ) ^ 3 / 6 +
          (184 / 1000 : ℝ) ^ 4 / 24 + (184 / 1000 : ℝ) ^ 5 / 120) := by
    have he1 : Real.exp 1 < 27182819 / 10 ^ 7 := by linarith [Real.exp_one_lt_d9]
    have hem : Real.exp (22 : ℝ) < (27182819 / 10 ^ 7 : ℝ) ^ (22 : ℕ) := by
      rw [show (22 : ℝ) = ((22 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have ht : (1 + (184 / 1000 : ℝ) + (184 / 1000 : ℝ) ^ 2 / 2 +
        (184 / 1000 : ℝ) ^ 3 / 6 + (184 / 1000 : ℝ) ^ 4 / 24 +
        (184 / 1000 : ℝ) ^ 5 / 120) ≤ Real.exp (184 / 1000) := by
      refine (le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 184 / 1000) 6))
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, Nat.cast_mul, pow_zero]
      norm_num
    have hsplit : Real.exp (overpartitionMu 434 / 3) * Real.exp (184 / 1000) ≤ Real.exp 22 := by
      rw [← Real.exp_add, Real.exp_le_exp]; linarith
    have ht_pos : 0 < (1 + (184 / 1000 : ℝ) + (184 / 1000 : ℝ) ^ 2 / 2 +
        (184 / 1000 : ℝ) ^ 3 / 6 + (184 / 1000 : ℝ) ^ 4 / 24 +
        (184 / 1000 : ℝ) ^ 5 / 120) := by norm_num
    rw [lt_div_iff₀ ht_pos]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)) (hsplit.trans_lt hem)
  have hs3_hi : Real.sqrt 3 < 17321 / 10 ^ 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17321 / 10 ^ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hbd_lt : 9 * Real.sqrt 3 / (2 * (434 : ℝ) * overpartitionMu 434) *
      Real.exp (overpartitionMu 434 / 3) < 819641 := by
    have hmu_pos : 0 < overpartitionMu 434 := by linarith
    have hfrac : 9 * Real.sqrt 3 / (2 * (434 : ℝ) * overpartitionMu 434) <
        9 * (17321 / 10 ^ 4) / (2 * 434 * (65447 / 10 ^ 3)) := by
      have hnum : 9 * Real.sqrt 3 < 9 * (17321 / 10 ^ 4) := by linarith
      have hden : (2 : ℝ) * 434 * (65447 / 10 ^ 3) < 2 * (434 : ℝ) * overpartitionMu 434 := by
        nlinarith
      calc 9 * Real.sqrt 3 / (2 * (434 : ℝ) * overpartitionMu 434)
          < 9 * (17321 / 10 ^ 4) / (2 * (434 : ℝ) * overpartitionMu 434) :=
            div_lt_div_of_pos_right hnum (by positivity)
        _ < 9 * (17321 / 10 ^ 4) / (2 * 434 * (65447 / 10 ^ 3)) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) hden
    have h1 := mul_lt_mul' hfrac.le hexp3_lt (Real.exp_nonneg _)
      (by norm_num : (0 : ℝ) < 9 * (17321 / 10 ^ 4) / (2 * 434 * (65447 / 10 ^ 3)))
    exact lt_of_lt_of_le h1 (by norm_num)
  exact hbd_lt.trans hrem_gt

/-- For $\alpha = \frac{27\pi - 44}{20} > 0$, the threshold satisfies $N(\alpha) = 6561$ and the
inner lower-bound expression $1 + \frac{3\pi}{4 n^{5/2}} - \frac{11 + 5\alpha}{n^{11/4}}$ at
$n = 6561$ equals $1$ rather than exceeding $1$ strictly. -/
theorem errata_lower_bound_inner_eq_one_at_6561 :
    let α : ℝ := (27 * Real.pi - 44) / 20
    0 < α ∧ asymptoticThreshold α = 6561 ∧
      1 + 3 * Real.pi / (4 * (6561 : ℝ) ^ ((5 : ℝ) / 2)) -
        (11 + 5 * α) / (6561 : ℝ) ^ ((11 : ℝ) / 4) = 1 := by
  intro α
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have h3490 : ⌊3490 / α⌋₊ + 2 ≤ 6561 := by
    have hlt : 3490 / α < 2000 := by
      rw [div_lt_iff₀ hα_pos]; dsimp only [α]; linarith
    have hf : ⌊3490 / α⌋₊ < 2000 := Nat.floor_lt' (by omega) |>.mpr hlt
    omega
  have hceil : ⌈((4 * (11 + 5 * α)) / (3 * Real.pi)) ^ (4 : ℕ)⌉₊ = 6561 := by
    have heq : (4 * (11 + 5 * α)) / (3 * Real.pi) = 9 := by
      dsimp only [α]; field_simp [Real.pi_ne_zero]; ring
    rw [heq]; norm_num
  have hth : asymptoticThreshold α = 6561 := by
    rw [asymptoticThreshold_of_pos hα_pos, hceil]
    omega
  have h6561_52 : (6561 : ℝ) ^ ((5 : ℝ) / 2) = (9 : ℝ) ^ (10 : ℕ) := by
    calc (6561 : ℝ) ^ ((5 : ℝ) / 2)
        = ((9 : ℝ) ^ ((4 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2) := by
          rw [Real.rpow_natCast]; norm_num
      _ = (9 : ℝ) ^ (((4 : ℕ) : ℝ) * ((5 : ℝ) / 2)) := by rw [← Real.rpow_mul (by norm_num)]
      _ = (9 : ℝ) ^ ((10 : ℕ) : ℝ) := by norm_num
      _ = (9 : ℝ) ^ (10 : ℕ) := by rw [Real.rpow_natCast]
  have h6561_114 : (6561 : ℝ) ^ ((11 : ℝ) / 4) = (9 : ℝ) ^ (11 : ℕ) := by
    calc (6561 : ℝ) ^ ((11 : ℝ) / 4)
        = ((9 : ℝ) ^ ((4 : ℕ) : ℝ)) ^ ((11 : ℝ) / 4) := by
          rw [Real.rpow_natCast]; norm_num
      _ = (9 : ℝ) ^ (((4 : ℕ) : ℝ) * ((11 : ℝ) / 4)) := by rw [← Real.rpow_mul (by norm_num)]
      _ = (9 : ℝ) ^ ((11 : ℕ) : ℝ) := by norm_num
      _ = (9 : ℝ) ^ (11 : ℕ) := by rw [Real.rpow_natCast]
  refine ⟨hα_pos, hth, ?_⟩
  rw [h6561_52, h6561_114]
  dsimp only [α]
  field_simp [Real.pi_ne_zero]
  ring

end Papers.arxiv_2201_07836
