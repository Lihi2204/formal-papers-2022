module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhao Gu, Hao Zhang, "Identifying
   Correlation in Stream of Samples", arXiv:2211.10137, https://arxiv.org/abs/2211.10137.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Foundations.Data.Finset.Median
public import Papers.arxiv_2211_10137.Defs
public import Papers.arxiv_2211_10137.TruncatedCauchy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.2 (Part 2): Lemma 2 ($\ell_1$ Sketching Bound) and Algorithm 2

This module formalizes Lemma 2 and Algorithm 2 ( /
) from Section 2.2 of Zhenhao Gu and Hao Zhang,
*"Identifying Correlation in Stream of Samples"* (`arXiv:2211.10137`).

## Main definitions

* `Papers.arxiv_2211_10137.SketchL1State`, `Papers.arxiv_2211_10137.sketchL1Alg`:
  one-pass streaming implementation of Algorithm 2.

## Main results

* `Papers.arxiv_2211_10137.truncatedCauchy_l1_ratio_prob_gt`,
  `Papers.arxiv_2211_10137.truncatedCauchy_l1_ratio_prob_ge`: repaired Lemma 2 for all $n \ge 2$.
* `Papers.arxiv_2211_10137.not_truncatedCauchy_l1_ratio_prob_le`,
  `Papers.arxiv_2211_10137.not_truncatedCauchy_l1_ratio_prob_le_diffMatrix`: disproofs of
  the literal `≤ 9/10` inequality in `main.tex:224`.
* `Papers.arxiv_2211_10137.run_sketchL1Alg`: exact stream invariant for Algorithm 2.
-/

public section

open Cslib Cslib.Streaming Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2211_10137

/-! ### Repaired Lemma 2 -/

section CauchyL1Lemma

/-- Lower-tail bound for a convex combination of inner products with standard Cauchy vectors:
$\Pr[\sum_j |X \cdot v^j| < \frac{1}{100} \sum_j \|v^j\|_1] \le \frac{2}{25 \pi}$. -/
private theorem cauchyVecMeasure_l1_lower_tail_le {n : ℕ} {J : Type*} [Fintype J]
    (v : J → Fin n → ℝ) (hS : 0 < ∑ j : J, ∑ i : Fin n, |v j i|) :
    (cauchyVecMeasure n).real
        {x : Fin n → ℝ | ∑ j : J, |∑ i : Fin n, x i * v j i| <
          (1 / 100 : ℝ) * ∑ j : J, ∑ i : Fin n, |v j i|} ≤
      2 / (25 * Real.pi) := by
  set S : ℝ := ∑ j : J, ∑ i : Fin n, |v j i|
  set norm1 : J → ℝ := fun j ↦ ∑ i : Fin n, |v j i|
  let W : (Fin n → ℝ) → ℝ := fun x ↦
    ∑ j : J, (norm1 j / S) * if |∑ i : Fin n, x i * v j i| < (1 / 50 : ℝ) * norm1 j then 1 else 0
  have hW_nonneg : ∀ x, 0 ≤ W x := fun x ↦
    sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) hS.le)
      (by split_ifs <;> norm_num)
  have hW_meas : ∀ j : J,
      Measurable (fun x : Fin n → ℝ ↦
        (norm1 j / S) *
          if |∑ i : Fin n, x i * v j i| < (1 / 50 : ℝ) * norm1 j then (1 : ℝ) else 0) :=
    fun j ↦ measurable_const.mul (Measurable.ite
      (measurableSet_lt (continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).mul measurable_const)) measurable_const)
      measurable_const measurable_const)
  have hW_int : Integrable W (cauchyVecMeasure n) := by
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    refine Integrable.mono' (integrable_const (norm1 j / S)) (hW_meas j).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hnn : 0 ≤ norm1 j / S := div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) hS.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (by split_ifs <;> norm_num))]
    split_ifs <;> nlinarith
  have hsub : {x : Fin n → ℝ | ∑ j : J, |∑ i : Fin n, x i * v j i| < (1 / 100 : ℝ) * S} ⊆
      {x : Fin n → ℝ | (1 / 2 : ℝ) ≤ W x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    by_contra hlt
    push Not at hlt
    have hsum_good : (1 / 50 : ℝ) * S * (1 - W x) ≤ ∑ j : J, |∑ i : Fin n, x i * v j i| := by
      have h1W : 1 - W x = ∑ j : J, (norm1 j / S) *
          if |∑ i : Fin n, x i * v j i| < (1 / 50 : ℝ) * norm1 j then (0 : ℝ) else 1 := by
        have hsum1 : ∑ j : J, norm1 j / S = 1 := by
          rw [← sum_div]; exact div_self hS.ne'
        calc 1 - W x = (∑ j : J, norm1 j / S) - W x := by rw [hsum1]
          _ = ∑ j : J, (norm1 j / S -
                (norm1 j / S) *
                  if |∑ i : Fin n, x i * v j i| < (1 / 50 : ℝ) * norm1 j then (1 : ℝ) else 0) := by
              simp only [W, sum_sub_distrib]
          _ = ∑ j : J, (norm1 j / S) *
                if |∑ i : Fin n, x i * v j i| < (1 / 50 : ℝ) * norm1 j then (0 : ℝ) else 1 := by
              refine sum_congr rfl fun j _ ↦ ?_
              split_ifs <;> ring
      rw [h1W, mul_sum]
      refine sum_le_sum fun j _ ↦ ?_
      split_ifs with hltj
      · simp only [mul_zero, abs_nonneg]
      · push Not at hltj
        have hcancel : (1 / 50 : ℝ) * S * (norm1 j / S * 1) = (1 / 50 : ℝ) * norm1 j := by
          field_simp [hS.ne']
        linarith
    nlinarith
  have hmarkov : (cauchyVecMeasure n).real {x | (1 / 2 : ℝ) ≤ W x} ≤
      2 * ∫ x, W x ∂cauchyVecMeasure n := by
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hW_nonneg) hW_int (1 / 2)
    have hr : (1 / 2 : ℝ) * (cauchyVecMeasure n).real {x | (1 / 2 : ℝ) ≤ W x} ≤
        ∫ x, W x ∂cauchyVecMeasure n := by
      simpa only [measureReal_def] using h
    linarith
  have hmono : (cauchyVecMeasure n).real
      {x : Fin n → ℝ | ∑ j : J, |∑ i : Fin n, x i * v j i| < (1 / 100 : ℝ) * S} ≤
      (cauchyVecMeasure n).real {x | (1 / 2 : ℝ) ≤ W x} :=
    measureReal_mono hsub
  have hint_W : ∫ x, W x ∂cauchyVecMeasure n ≤ 1 / (25 * Real.pi) := by
    have hEachInt : ∀ j : J,
        Integrable (fun x : Fin n → ℝ ↦
          (norm1 j / S) * if |∑ i : Fin n, x i * v j i| < (1 / 50 : ℝ) * norm1 j then (1 : ℝ)
            else 0) (cauchyVecMeasure n) := by
      intro j
      refine Integrable.mono' (integrable_const (norm1 j / S)) (hW_meas j).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      have hnn : 0 ≤ norm1 j / S := div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) hS.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (by split_ifs <;> norm_num))]
      split_ifs <;> nlinarith
    rw [integral_finsetSum Finset.univ fun j _ ↦ hEachInt j]
    have hterm : ∀ j : J,
        ∫ x, (norm1 j / S) *
          (if |∑ i : Fin n, x i * v j i| < (1 / 50 : ℝ) * norm1 j then (1 : ℝ) else 0)
            ∂cauchyVecMeasure n ≤ (norm1 j / S) * (1 / (25 * Real.pi)) := by
      intro j
      rw [integral_const_mul]
      have hnn : 0 ≤ norm1 j / S := div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) hS.le
      rcases eq_or_lt_of_le (sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (v j i)) with
        h0 | hpos
      · have h0' : norm1 j = 0 := h0.symm
        simp [h0']
      · refine mul_le_mul_of_nonneg_left ?_ hnn
        set E := {x : Fin n → ℝ | |∑ i : Fin n, x i * v j i| < (1 / 50 : ℝ) * norm1 j}
        have hEmeas : MeasurableSet E :=
          measurableSet_lt (continuous_abs.measurable.comp
            (Finset.measurable_sum Finset.univ fun i _ ↦
              (measurable_pi_apply i).mul measurable_const)) measurable_const
        have hind : (fun x : Fin n → ℝ ↦
            if |∑ i : Fin n, x i * v j i| < (1 / 50 : ℝ) * norm1 j then (1 : ℝ) else 0) =
            E.indicator 1 := by
          ext x
          simp only [Set.indicator, E, Set.mem_ofPred_eq, Pi.one_apply]
        rw [hind, integral_indicator_one hEmeas]
        have hpos' : 0 < norm1 j := hpos
        have hlaw := hasLaw_sum_mul_cauchyMeasure (fun i ↦ v j i / norm1 j)
        have hscale : ∑ i : Fin n, |v j i / norm1 j| = 1 := by
          simp_rw [abs_div, abs_of_pos hpos', ← sum_div]
          exact div_self hpos'.ne'
        have hlaw1 : HasLaw (fun x : Fin n → ℝ ↦ ∑ i : Fin n, (v j i / norm1 j) * x i)
            (cauchyMeasure 0 1) (cauchyVecMeasure n) := by
          rw [hscale, Real.toNNReal_one] at hlaw
          exact hlaw
        have hEeq : E = (fun x : Fin n → ℝ ↦ ∑ i : Fin n, (v j i / norm1 j) * x i) ⁻¹'
            {z : ℝ | |z| < 1 / 50} := by
          ext x
          simp only [E, Set.mem_ofPred_eq, Set.mem_preimage]
          have hlin : ∑ i : Fin n, (v j i / norm1 j) * x i =
              (∑ i : Fin n, x i * v j i) / norm1 j := by
            rw [sum_div]
            refine sum_congr rfl fun i _ ↦ by ring
          rw [hlin, abs_div, abs_of_pos hpos', div_lt_iff₀ hpos']
        rw [hEeq, measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw1.aemeasurable
          (measurableSet_lt continuous_abs.measurable measurable_const), hlaw1.map_eq,
          ← measureReal_def]
        have hle := cauchyMeasure_real_abs_lt_le (a := 1 / 50) (by norm_num)
        have hrew : 2 * (1 / 50 : ℝ) / Real.pi = 1 / (25 * Real.pi) := by ring
        linarith only [hle, hrew]
    calc ∑ j : J, ∫ x, (norm1 j / S) *
            (if |∑ i : Fin n, x i * v j i| < (1 / 50 : ℝ) * norm1 j then (1 : ℝ) else 0)
              ∂cauchyVecMeasure n
        ≤ ∑ j : J, (norm1 j / S) * (1 / (25 * Real.pi)) := sum_le_sum fun j _ ↦ hterm j
      _ = (∑ j : J, norm1 j / S) * (1 / (25 * Real.pi)) := (sum_mul _ _ _).symm
      _ = 1 / (25 * Real.pi) := by
          rw [← sum_div, div_self hS.ne', one_mul]
  exact (hmono.trans hmarkov).trans
    (by linarith [show 2 * (1 / (25 * Real.pi)) = 2 / (25 * Real.pi) by ring])

/-- Helper: elementary numerical lower bound `23 / 21 < Real.log 3`. -/
private theorem log_three_gt : (23 : ℝ) / 21 < Real.log 3 := by
  have hexp : Real.exp (23 / 21 : ℝ) < 3 := by
    have hpow : (Real.exp (23 / 21 : ℝ)) ^ 21 = (Real.exp 1) ^ 23 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; norm_num
    have h1 : (Real.exp 1) ^ 23 < (3 : ℝ) ^ 21 := by
      have hlt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h2 : (Real.exp 1) ^ 23 < (2.7182818286 : ℝ) ^ 23 :=
        pow_lt_pow_left₀ hlt (Real.exp_pos 1).le (by norm_num)
      linarith [show (2.7182818286 : ℝ) ^ 23 < (3 : ℝ) ^ 21 by norm_num]
    rw [← hpow] at h1
    by_contra hge
    push Not at hge
    have hle : (3 : ℝ) ^ 21 ≤ (Real.exp (23 / 21 : ℝ)) ^ 21 :=
      pow_le_pow_left₀ (by norm_num) hge 21
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

/-- Helper: elementary numerical upper bound `Real.log 325 < 29 / 5`. -/
private theorem log_325_lt : Real.log 325 < 29 / 5 := by
  have hexp : (325 : ℝ) < Real.exp (29 / 5 : ℝ) := by
    have hpow : (Real.exp (29 / 5 : ℝ)) ^ 5 = (Real.exp 1) ^ 29 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; norm_num
    have h1 : (325 : ℝ) ^ 5 < (Real.exp 1) ^ 29 := by
      have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h2 : (2.7182818283 : ℝ) ^ 29 < (Real.exp 1) ^ 29 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith [show (325 : ℝ) ^ 5 < (2.7182818283 : ℝ) ^ 29 by norm_num]
    rw [← hpow] at h1
    by_contra hle
    push Not at hle
    have hge : (Real.exp (29 / 5 : ℝ)) ^ 5 ≤ (325 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hle 5
    linarith
  have hlog := Real.log_lt_log (by norm_num) hexp
  rwa [Real.log_exp] at hlog

/-- Maximum entropy bound on `Fin n`: for any probability weights `w : Fin n → ℝ`,
`∑ i, w i * Real.log (1 / w i) ≤ Real.log n`. -/
private theorem sum_mul_log_inv_le_log_card {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∑ i, w i * Real.log (1 / w i) ≤ Real.log n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hstep : ∀ i : Fin n, w i * Real.log (1 / w i) - w i * Real.log n ≤ 1 / (n : ℝ) - w i := by
    intro i
    rcases eq_or_lt_of_le (hw0 i) with h0 | hpos
    · rw [← h0]; simp
    · have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hn_pos hpos))
      have hrew : Real.log (1 / ((n : ℝ) * w i)) = Real.log (1 / w i) - Real.log n := by
        rw [Real.log_div one_ne_zero (mul_pos hn_pos hpos).ne', Real.log_one, zero_sub,
          Real.log_mul hn_pos.ne' hpos.ne', Real.log_div one_ne_zero hpos.ne', Real.log_one,
          zero_sub]
        ring
      rw [hrew] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hcancel : w i * (1 / ((n : ℝ) * w i) - 1) = 1 / (n : ℝ) - w i := by
        field_simp [hpos.ne', hn_pos.ne']
      linarith
  have hsum := sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep i
  rw [sum_sub_distrib, ← sum_mul, hw1, one_mul, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, hw1] at hsum
  have hcancel : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
  linarith

/-- Marginal probability of a coordinate event under `cauchyVecMeasure n`. -/
private theorem cauchyVecMeasure_eval_real {n : ℕ} (k : Fin n) {S : Set ℝ} (hS : MeasurableSet S) :
    (cauchyVecMeasure n).real {x : Fin n → ℝ | x k ∈ S} = (cauchyMeasure 0 1).real S := by
  have hmp := measurePreserving_eval_cauchyVecMeasure n k
  have hset : {x : Fin n → ℝ | x k ∈ S} = Function.eval k ⁻¹' S := rfl
  rw [hset, measureReal_def, measureReal_def, hmp.measure_preimage hS.nullMeasurableSet]

/-- Pure numerical bound for the 9-event covering in the `n = 2` upper-tail estimate. -/
private theorem upper_tail_two_numeric {t : ℝ} (ht_gt : (13.8629 : ℝ) < t) (ht_lt : t < 14) :
    2 / (Real.pi * (t - 3 / 2)) +
      2 / Real.pi ^ 2 * ((1 / (3 / 2 : ℝ) - 1 / 3) / (t - 3)) +
      2 / Real.pi ^ 2 * ((1 / (3 : ℝ) - 1 / 5) / (t - 5)) +
      2 / Real.pi ^ 2 * ((1 / (5 : ℝ) - 1 / (t / 2)) / (t - t / 2)) +
      1 / (Real.pi ^ 2 * (t / 2) ^ 2) < 0.066 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2 : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith only [hpi]
  have h2pi2 : 2 / Real.pi ^ 2 < 0.2027 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hpi_pos)]
    linarith only [hpi2]
  have hn12 : 2 / (Real.pi * (t - 3 / 2)) < 0.0516 := by
    rw [div_lt_iff₀ (mul_pos hpi_pos (by linarith only [ht_gt]))]
    nlinarith only [hpi, ht_gt]
  have hn36 : 2 / Real.pi ^ 2 * ((1 / (3 / 2 : ℝ) - 1 / 3) / (t - 3)) < 0.0063 := by
    have hdiff : (1 / (3 / 2 : ℝ) - 1 / 3) = 1 / 3 := by norm_num
    rw [hdiff]
    have h1 : (1 / 3 : ℝ) / (t - 3) < 0.0308 := by
      rw [div_lt_iff₀ (by linarith only [ht_gt])]
      linarith only [ht_gt]
    have hnn : 0 ≤ (1 / 3 : ℝ) / (t - 3) := div_nonneg (by norm_num) (by linarith only [ht_gt])
    nlinarith only [h1, h2pi2, hnn]
  have hn47 : 2 / Real.pi ^ 2 * ((1 / (3 : ℝ) - 1 / 5) / (t - 5)) < 0.0031 := by
    have hdiff : (1 / (3 : ℝ) - 1 / 5) = 2 / 15 := by norm_num
    rw [hdiff]
    have h1 : (2 / 15 : ℝ) / (t - 5) < 0.0151 := by
      rw [div_lt_iff₀ (by linarith only [ht_gt])]
      linarith only [ht_gt]
    have hnn : 0 ≤ (2 / 15 : ℝ) / (t - 5) := div_nonneg (by norm_num) (by linarith only [ht_gt])
    nlinarith only [h1, h2pi2, hnn]
  have hn58 : 2 / Real.pi ^ 2 * ((1 / (5 : ℝ) - 1 / (t / 2)) / (t - t / 2)) < 0.0020 := by
    have hinv_gt : (1 : ℝ) / 7 < 1 / (t / 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith only [ht_gt])]
      linarith only [ht_lt]
    have h1 : (1 / (5 : ℝ) - 1 / (t / 2)) / (t - t / 2) < 0.0095 := by
      rw [div_lt_iff₀ (by linarith only [ht_gt])]
      linarith only [ht_gt, hinv_gt]
    have hinv_le : 1 / (t / 2) ≤ 1 / (5 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [ht_gt])
    have hnn : 0 ≤ (1 / (5 : ℝ) - 1 / (t / 2)) / (t - t / 2) :=
      div_nonneg (by linarith only [hinv_le]) (by linarith only [ht_gt])
    nlinarith only [h1, h2pi2, hnn]
  have hn9 : 1 / (Real.pi ^ 2 * (t / 2) ^ 2) < 0.0022 := by
    have ht2_pos : 0 < t / 2 := by linarith only [ht_gt]
    rw [div_lt_iff₀ (mul_pos (sq_pos_of_pos hpi_pos) (sq_pos_of_pos ht2_pos))]
    have ht2sq : (48.04 : ℝ) < (t / 2) ^ 2 := by nlinarith only [ht_gt]
    nlinarith only [hpi2, ht2sq]
  linarith only [hn12, hn36, hn47, hn58, hn9]

/-- Two-variable upper-tail bound for `n = 2` weighted standard Cauchy variables:
for `w₀, w₁ ≥ 0` with `w₀ + w₁ = 1`, `Pr[w₀ |X₀| + w₁ |X₁| > 20 ln 2] < 0.066`. -/
private theorem cauchyVecMeasure_upper_tail_two {w : Fin 2 → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (cauchyVecMeasure 2).real {x : Fin 2 → ℝ | 20 * Real.log 2 < ∑ i, w i * |x i|} < 0.066 := by
  set t : ℝ := 20 * Real.log 2 with ht_def
  have ht_gt : (13.8629 : ℝ) < t := by
    have := Real.log_two_gt_d9
    linarith
  have ht_lt : t < 14 := by
    have := Real.log_two_lt_d9
    linarith
  have ht_pos : 0 < t := by linarith only [ht_gt]
  have hsumw : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw1
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsum_eq : ∀ x : Fin 2 → ℝ, ∑ i, w i * |x i| = w 0 * |x 0| + w 1 * |x 1| :=
    fun x ↦ Fin.sum_univ_two _
  simp_rw [hsum_eq]
  have hpair_prod : ∀ (S₀ S₁ : Set ℝ), MeasurableSet S₀ → MeasurableSet S₁ →
      (cauchyVecMeasure 2).real {x : Fin 2 → ℝ | x 0 ∈ S₀ ∧ x 1 ∈ S₁} =
        (cauchyMeasure 0 1).real S₀ * (cauchyMeasure 0 1).real S₁ := by
    intro S₀ S₁ hS₀ hS₁
    have hind : IndepFun (fun x : Fin 2 → ℝ ↦ x 0) (fun x : Fin 2 → ℝ ↦ x 1)
        (cauchyVecMeasure 2) :=
      (iIndepFun_pi (μ := fun _ : Fin 2 ↦ cauchyMeasure 0 1)
        fun _ ↦ aemeasurable_id).indepFun (by decide : (0 : Fin 2) ≠ 1)
    have hEq : {x : Fin 2 → ℝ | x 0 ∈ S₀ ∧ x 1 ∈ S₁} =
        (fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' S₀ ∩ (fun x : Fin 2 → ℝ ↦ x 1) ⁻¹' S₁ := rfl
    rw [hEq, measureReal_def, hind.measure_inter_preimage_eq_mul _ _ hS₀ hS₁,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    change (cauchyVecMeasure 2).real {x : Fin 2 → ℝ | x 0 ∈ S₀} *
        (cauchyVecMeasure 2).real {x : Fin 2 → ℝ | x 1 ∈ S₁} = _
    rw [cauchyVecMeasure_eval_real 0 hS₀, cauchyVecMeasure_eval_real 1 hS₁]
  -- Handle degenerate weights `w 0 = 0` or `w 1 = 0`.
  by_cases hw0z : w 0 = 0
  · have hw1_one : w 1 = 1 := by linarith
    have hset : {x : Fin 2 → ℝ | t < w 0 * |x 0| + w 1 * |x 1|} =
        {x : Fin 2 → ℝ | x 1 ∈ {z : ℝ | t < |z|}} := by
      ext x; simp [hw0z, hw1_one]
    rw [hset, cauchyVecMeasure_eval_real 1
      (measurableSet_lt measurable_const continuous_abs.measurable)]
    have hle := cauchyMeasure_real_abs_gt_le ht_pos
    have hnum : 2 / (Real.pi * t) < 0.066 := by
      rw [div_lt_iff₀ (mul_pos hpi_pos ht_pos)]
      nlinarith only [hpi, ht_gt]
    linarith only [hle, hnum]
  · by_cases hw1z : w 1 = 0
    · have hw0_one : w 0 = 1 := by linarith
      have hset : {x : Fin 2 → ℝ | t < w 0 * |x 0| + w 1 * |x 1|} =
          {x : Fin 2 → ℝ | x 0 ∈ {z : ℝ | t < |z|}} := by
        ext x; simp [hw0_one, hw1z]
      rw [hset, cauchyVecMeasure_eval_real 0
        (measurableSet_lt measurable_const continuous_abs.measurable)]
      have hle := cauchyMeasure_real_abs_gt_le ht_pos
      have hnum : 2 / (Real.pi * t) < 0.066 := by
        rw [div_lt_iff₀ (mul_pos hpi_pos ht_pos)]
        nlinarith only [hpi, ht_gt]
      linarith only [hle, hnum]
    · have hw0_pos : 0 < w 0 := lt_of_le_of_ne (hw0 0) (Ne.symm hw0z)
      have hw1_pos : 0 < w 1 := lt_of_le_of_ne (hw0 1) (Ne.symm hw1z)
      have h4prod : 4 * w 0 * w 1 ≤ 1 := by nlinarith only [hsumw, sq_nonneg (w 0 - w 1)]
      -- Helper bounds for each of the 9 covering sets.
      have hgt_bound : ∀ (k : Fin 2) (c : ℝ), 0 < w k → 0 < c →
          (cauchyVecMeasure 2).real {x : Fin 2 → ℝ | c < w k * |x k|} ≤
            2 * w k / (Real.pi * c) := by
        intro k c hwk hc
        have hset : {x : Fin 2 → ℝ | c < w k * |x k|} =
            {x : Fin 2 → ℝ | x k ∈ {z : ℝ | c / w k < |z|}} := by
          ext x; simp [div_lt_iff₀ hwk, mul_comm]
        rw [hset, cauchyVecMeasure_eval_real k
          (measurableSet_lt measurable_const continuous_abs.measurable)]
        refine (cauchyMeasure_real_abs_gt_le (div_pos hc hwk)).trans_eq ?_
        field_simp [hpi_pos.ne', hc.ne', hwk.ne']
      have hrect_bound : ∀ (a b c : ℝ), 0 < a → a ≤ b → 0 < c →
          (cauchyVecMeasure 2).real
              {x : Fin 2 → ℝ | (a < w 0 * |x 0| ∧ w 0 * |x 0| ≤ b) ∧ c < w 1 * |x 1|} +
            (cauchyVecMeasure 2).real
              {x : Fin 2 → ℝ | (a < w 1 * |x 1| ∧ w 1 * |x 1| ≤ b) ∧ c < w 0 * |x 0|} ≤
            2 / Real.pi ^ 2 * ((1 / a - 1 / b) / c) := by
        intro a b c ha hab hc
        have h1 :
            {x : Fin 2 → ℝ | (a < w 0 * |x 0| ∧ w 0 * |x 0| ≤ b) ∧ c < w 1 * |x 1|} =
            {x : Fin 2 → ℝ | x 0 ∈ {z : ℝ | a / w 0 < |z| ∧ |z| ≤ b / w 0} ∧
              x 1 ∈ {z : ℝ | c / w 1 < |z|}} := by
          ext x; simp [div_lt_iff₀ hw0_pos, le_div_iff₀ hw0_pos, div_lt_iff₀ hw1_pos, mul_comm]
        have h2 :
            {x : Fin 2 → ℝ | (a < w 1 * |x 1| ∧ w 1 * |x 1| ≤ b) ∧ c < w 0 * |x 0|} =
            {x : Fin 2 → ℝ | x 0 ∈ {z : ℝ | c / w 0 < |z|} ∧
              x 1 ∈ {z : ℝ | a / w 1 < |z| ∧ |z| ≤ b / w 1}} := by
          ext x; simp [div_lt_iff₀ hw0_pos, le_div_iff₀ hw1_pos, div_lt_iff₀ hw1_pos, mul_comm,
            and_comm]
        have hmI : ∀ d e : ℝ, MeasurableSet {z : ℝ | d < |z| ∧ |z| ≤ e} := fun d e ↦
          (measurableSet_lt measurable_const continuous_abs.measurable).inter
            (measurableSet_le continuous_abs.measurable measurable_const)
        have hmG : ∀ d : ℝ, MeasurableSet {z : ℝ | d < |z|} := fun d ↦
          measurableSet_lt measurable_const continuous_abs.measurable
        rw [h1, h2, hpair_prod _ _ (hmI _ _) (hmG _), hpair_prod _ _ (hmG _) (hmI _ _)]
        have hp1 := cauchyMeasure_real_abs_Ioc_le (div_pos ha hw0_pos)
          (div_le_div_of_nonneg_right hab hw0_pos.le)
        have hp2 := cauchyMeasure_real_abs_gt_le (div_pos hc hw1_pos)
        have hp3 := cauchyMeasure_real_abs_gt_le (div_pos hc hw0_pos)
        have hp4 := cauchyMeasure_real_abs_Ioc_le (div_pos ha hw1_pos)
          (div_le_div_of_nonneg_right hab hw1_pos.le)
        have hsub_nn : 0 ≤ 1 / a - 1 / b := by
          have : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hab
          linarith only [this]
        have hsub_w0 : 0 ≤ 2 / Real.pi * (1 / (a / w 0) - 1 / (b / w 0)) := by
          have : 1 / (b / w 0) ≤ 1 / (a / w 0) :=
            one_div_le_one_div_of_le (div_pos ha hw0_pos)
              (div_le_div_of_nonneg_right hab hw0_pos.le)
          exact mul_nonneg (by positivity) (by linarith only [this])
        have hprod1 :
            (cauchyMeasure 0 1).real {z | a / w 0 < |z| ∧ |z| ≤ b / w 0} *
              (cauchyMeasure 0 1).real {z | c / w 1 < |z|} ≤
            (4 * w 0 * w 1) / Real.pi ^ 2 * ((1 / a - 1 / b) / c) := by
          calc _ ≤ (2 / Real.pi * (1 / (a / w 0) - 1 / (b / w 0))) *
                  (2 / (Real.pi * (c / w 1))) :=
                mul_le_mul hp1 hp2 measureReal_nonneg hsub_w0
            _ = (4 * w 0 * w 1) / Real.pi ^ 2 * ((1 / a - 1 / b) / c) := by
                field_simp [hpi_pos.ne', ha.ne', (ha.trans_le hab).ne', hc.ne',
                  hw0_pos.ne', hw1_pos.ne']
                ring
        have hprod2 :
            (cauchyMeasure 0 1).real {z | c / w 0 < |z|} *
              (cauchyMeasure 0 1).real {z | a / w 1 < |z| ∧ |z| ≤ b / w 1} ≤
            (4 * w 0 * w 1) / Real.pi ^ 2 * ((1 / a - 1 / b) / c) := by
          calc _ ≤ (2 / (Real.pi * (c / w 0))) *
                  (2 / Real.pi * (1 / (a / w 1) - 1 / (b / w 1))) :=
                mul_le_mul hp3 hp4 measureReal_nonneg (by positivity)
            _ = (4 * w 0 * w 1) / Real.pi ^ 2 * ((1 / a - 1 / b) / c) := by
                field_simp [hpi_pos.ne', ha.ne', (ha.trans_le hab).ne', hc.ne',
                  hw0_pos.ne', hw1_pos.ne']
                ring
        have hcap : (4 * w 0 * w 1) / Real.pi ^ 2 * ((1 / a - 1 / b) / c) ≤
            1 / Real.pi ^ 2 * ((1 / a - 1 / b) / c) := by gcongr
        have h2eq : 1 / Real.pi ^ 2 * ((1 / a - 1 / b) / c) +
            1 / Real.pi ^ 2 * ((1 / a - 1 / b) / c) =
            2 / Real.pi ^ 2 * ((1 / a - 1 / b) / c) := by ring
        linarith only [hprod1, hprod2, hcap, h2eq]
      have hcorner :
          (cauchyVecMeasure 2).real {x : Fin 2 → ℝ | t / 2 < w 0 * |x 0| ∧ t / 2 < w 1 * |x 1|} ≤
            1 / (Real.pi ^ 2 * (t / 2) ^ 2) := by
        have ht2_pos : 0 < t / 2 := by linarith only [ht_pos]
        have hset : {x : Fin 2 → ℝ | t / 2 < w 0 * |x 0| ∧ t / 2 < w 1 * |x 1|} =
            {x : Fin 2 → ℝ | x 0 ∈ {z : ℝ | (t / 2) / w 0 < |z|} ∧
              x 1 ∈ {z : ℝ | (t / 2) / w 1 < |z|}} := by
          ext x; simp [div_lt_iff₀ hw0_pos, div_lt_iff₀ hw1_pos, mul_comm]
        rw [hset, hpair_prod _ _
          (measurableSet_lt measurable_const continuous_abs.measurable)
          (measurableSet_lt measurable_const continuous_abs.measurable)]
        have hp1 := cauchyMeasure_real_abs_gt_le (div_pos ht2_pos hw0_pos)
        have hp2 := cauchyMeasure_real_abs_gt_le (div_pos ht2_pos hw1_pos)
        calc _ ≤ (2 / (Real.pi * ((t / 2) / w 0))) * (2 / (Real.pi * ((t / 2) / w 1))) := by gcongr
          _ = (4 * w 0 * w 1) / (Real.pi ^ 2 * (t / 2) ^ 2) := by
              field_simp [hpi_pos.ne', ht2_pos.ne', hw0_pos.ne', hw1_pos.ne']
              ring
          _ ≤ 1 / (Real.pi ^ 2 * (t / 2) ^ 2) := by gcongr
      -- Cover `{w₀ |x₀| + w₁ |x₁| > t}` by the 9 events with cutpoints `3/2, 3, 5, t/2`.
      let E1 := {x : Fin 2 → ℝ | t - 3 / 2 < w 0 * |x 0|}
      let E2 := {x : Fin 2 → ℝ | t - 3 / 2 < w 1 * |x 1|}
      let E3 := {x : Fin 2 → ℝ | (3 / 2 < w 0 * |x 0| ∧ w 0 * |x 0| ≤ 3) ∧ t - 3 < w 1 * |x 1|}
      let E4 := {x : Fin 2 → ℝ | (3 < w 0 * |x 0| ∧ w 0 * |x 0| ≤ 5) ∧ t - 5 < w 1 * |x 1|}
      let E5 := {x : Fin 2 → ℝ | (5 < w 0 * |x 0| ∧ w 0 * |x 0| ≤ t / 2) ∧ t - t / 2 < w 1 * |x 1|}
      let E6 := {x : Fin 2 → ℝ | (3 / 2 < w 1 * |x 1| ∧ w 1 * |x 1| ≤ 3) ∧ t - 3 < w 0 * |x 0|}
      let E7 := {x : Fin 2 → ℝ | (3 < w 1 * |x 1| ∧ w 1 * |x 1| ≤ 5) ∧ t - 5 < w 0 * |x 0|}
      let E8 := {x : Fin 2 → ℝ | (5 < w 1 * |x 1| ∧ w 1 * |x 1| ≤ t / 2) ∧ t - t / 2 < w 0 * |x 0|}
      let E9 := {x : Fin 2 → ℝ | t / 2 < w 0 * |x 0| ∧ t / 2 < w 1 * |x 1|}
      have hcov : {x : Fin 2 → ℝ | t < w 0 * |x 0| + w 1 * |x 1|} ⊆
          E1 ∪ E2 ∪ E3 ∪ E6 ∪ E4 ∪ E7 ∪ E5 ∪ E8 ∪ E9 := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        by_cases hu0 : w 0 * |x 0| ≤ 3 / 2
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (by change t - 3 / 2 < w 1 * |x 1|; linarith only [hx, hu0]))))))))
        · by_cases hu1 : w 0 * |x 0| ≤ 3
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              ⟨⟨not_le.mp hu0, hu1⟩, by linarith only [hx, hu1]⟩))))))
          · by_cases hu2 : w 0 * |x 0| ≤ 5
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                ⟨⟨not_le.mp hu1, hu2⟩, by linarith only [hx, hu2]⟩))))
            · by_cases hu3 : w 0 * |x 0| ≤ t / 2
              · exact Or.inl (Or.inl (Or.inr
                  ⟨⟨not_le.mp hu2, hu3⟩, by linarith only [hx, hu3]⟩))
              · by_cases hv0 : w 1 * |x 1| ≤ 3 / 2
                · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
                    (by change t - 3 / 2 < w 0 * |x 0|; linarith only [hx, hv0]))))))))
                · by_cases hv1 : w 1 * |x 1| ≤ 3
                  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                      ⟨⟨not_le.mp hv0, hv1⟩, by linarith only [hx, hv1]⟩)))))
                  · by_cases hv2 : w 1 * |x 1| ≤ 5
                    · exact Or.inl (Or.inl (Or.inl (Or.inr
                        ⟨⟨not_le.mp hv1, hv2⟩, by linarith only [hx, hv2]⟩)))
                    · by_cases hv3 : w 1 * |x 1| ≤ t / 2
                      · exact Or.inl (Or.inr
                          ⟨⟨not_le.mp hv2, hv3⟩, by linarith only [hx, hv3]⟩)
                      · exact Or.inr ⟨not_le.mp hu3, not_le.mp hv3⟩
      have hub : (cauchyVecMeasure 2).real {x : Fin 2 → ℝ | t < w 0 * |x 0| + w 1 * |x 1|} ≤
          (cauchyVecMeasure 2).real E1 + (cauchyVecMeasure 2).real E2 +
          ((cauchyVecMeasure 2).real E3 + (cauchyVecMeasure 2).real E6) +
          ((cauchyVecMeasure 2).real E4 + (cauchyVecMeasure 2).real E7) +
          ((cauchyVecMeasure 2).real E5 + (cauchyVecMeasure 2).real E8) +
          (cauchyVecMeasure 2).real E9 := by
        have h1 := measureReal_mono (μ := cauchyVecMeasure 2) hcov
        have h2 := measureReal_union_le (μ := cauchyVecMeasure 2)
          (E1 ∪ E2 ∪ E3 ∪ E6 ∪ E4 ∪ E7 ∪ E5 ∪ E8) E9
        have h3 := measureReal_union_le (μ := cauchyVecMeasure 2)
          (E1 ∪ E2 ∪ E3 ∪ E6 ∪ E4 ∪ E7 ∪ E5) E8
        have h4 := measureReal_union_le (μ := cauchyVecMeasure 2)
          (E1 ∪ E2 ∪ E3 ∪ E6 ∪ E4 ∪ E7) E5
        have h5 := measureReal_union_le (μ := cauchyVecMeasure 2)
          (E1 ∪ E2 ∪ E3 ∪ E6 ∪ E4) E7
        have h6 := measureReal_union_le (μ := cauchyVecMeasure 2)
          (E1 ∪ E2 ∪ E3 ∪ E6) E4
        have h7 := measureReal_union_le (μ := cauchyVecMeasure 2)
          (E1 ∪ E2 ∪ E3) E6
        have h8 := measureReal_union_le (μ := cauchyVecMeasure 2)
          (E1 ∪ E2) E3
        have h9 := measureReal_union_le (μ := cauchyVecMeasure 2) E1 E2
        linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9]
      have h12 : (cauchyVecMeasure 2).real E1 + (cauchyVecMeasure 2).real E2 ≤
          2 / (Real.pi * (t - 3 / 2)) := by
        have he1 := hgt_bound 0 (t - 3 / 2) hw0_pos (by linarith only [ht_gt])
        have he2 := hgt_bound 1 (t - 3 / 2) hw1_pos (by linarith only [ht_gt])
        calc (cauchyVecMeasure 2).real E1 + (cauchyVecMeasure 2).real E2
            ≤ 2 * w 0 / (Real.pi * (t - 3 / 2)) + 2 * w 1 / (Real.pi * (t - 3 / 2)) :=
              add_le_add he1 he2
          _ = 2 * (w 0 + w 1) / (Real.pi * (t - 3 / 2)) := by ring
          _ = 2 / (Real.pi * (t - 3 / 2)) := by rw [hsumw, mul_one]
      have h36 := hrect_bound (3 / 2) 3 (t - 3) (by norm_num) (by norm_num)
        (by linarith only [ht_gt])
      have h47 := hrect_bound 3 5 (t - 5) (by norm_num) (by norm_num)
        (by linarith only [ht_gt])
      have h58 := hrect_bound 5 (t / 2) (t - t / 2) (by norm_num)
        (by linarith only [ht_gt]) (by linarith only [ht_gt])
      have hnum := upper_tail_two_numeric ht_gt ht_lt
      linarith only [hub, h12, h36, h47, h58, hcorner, hnum]

/-- General upper-tail bound for `n ≥ 3` weighted standard Cauchy variables via truncation +
Chebyshev's inequality on independent truncated summands:
`Pr[∑ i, w i * |X i| > 20 ln n] < 0.067`. -/
private theorem cauchyVecMeasure_upper_tail_ge_three {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (cauchyVecMeasure n).real {x : Fin n → ℝ | 20 * Real.log n < ∑ i, w i * |x i|} < 0.067 := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog3 : (23 : ℝ) / 21 < Real.log n :=
    log_three_gt.trans_le (Real.log_le_log (by norm_num) hn3)
  set xlog : ℝ := Real.log n with hxlog_def
  set t : ℝ := 20 * xlog with ht_def
  set L : ℝ := 18 * xlog with hL_def
  have hxlog_pos : 0 < xlog := by linarith
  have hL_pos : 0 < L := by linarith
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  -- Define truncated independent summands `U i z = if w i * |z| ≤ L then w i * |z| else 0`.
  let U : Fin n → ℝ → ℝ := fun i z ↦ if w i * |z| ≤ L then w i * |z| else 0
  let μU : Fin n → ℝ := fun i ↦ ∫ z, U i z ∂cauchyMeasure 0 1
  have hU_meas : ∀ i : Fin n, Measurable (U i) := fun i ↦
    Measurable.ite
      (measurableSet_le (measurable_const.mul continuous_abs.measurable) measurable_const)
      (measurable_const.mul continuous_abs.measurable) measurable_const
  have hU_bdd : ∀ i z, |U i z| ≤ L := fun i z ↦ by
    dsimp [U]
    split_ifs with h
    · rw [abs_of_nonneg (mul_nonneg (hw0 i) (abs_nonneg z))]; exact h
    · rw [abs_zero]; exact hL_pos.le
  have hU_int : ∀ i : Fin n, Integrable (U i) (cauchyMeasure 0 1) := fun i ↦
    (integrable_const L).mono' (hU_meas i).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hU_bdd i z)
  -- Union-bound event `E_big = {∃ i, L < w i * |x i|}`.
  let E_big : Set (Fin n → ℝ) := ⋃ i : Fin n, {x : Fin n → ℝ | L < w i * |x i|}
  let E_sum : Set (Fin n → ℝ) := {x : Fin n → ℝ | t < ∑ i : Fin n, U i (x i)}
  have hcov : {x : Fin n → ℝ | t < ∑ i, w i * |x i|} ⊆ E_big ∪ E_sum := by
    intro x hx
    by_cases hbig : x ∈ E_big
    · exact Or.inl hbig
    · right
      simp only [E_big, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hbig
      simp only [E_sum, Set.mem_ofPred_eq, U]
      have heq : ∑ i : Fin n, (if w i * |x i| ≤ L then w i * |x i| else 0) =
          ∑ i : Fin n, w i * |x i| :=
        sum_congr rfl fun i _ ↦ ite_eq_left (hbig i)
      rw [heq]
      exact hx
  -- Part 1: bound `P(E_big) ≤ 2 / (π * L)`.
  have hEbig : (cauchyVecMeasure n).real E_big ≤ 2 / (Real.pi * L) := by
    have h1 : (cauchyVecMeasure n).real E_big ≤
        ∑ i : Fin n, (cauchyVecMeasure n).real {x : Fin n → ℝ | L < w i * |x i|} := by
      have h := measureReal_biUnion_finset_le (μ := cauchyVecMeasure n)
        (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ {x : Fin n → ℝ | L < w i * |x i|})
      simpa [E_big] using h
    refine h1.trans ?_
    have heach : ∀ i : Fin n,
        (cauchyVecMeasure n).real {x : Fin n → ℝ | L < w i * |x i|} ≤
          2 * w i / (Real.pi * L) := by
      intro i
      rcases eq_or_lt_of_le (hw0 i) with h0 | hpos
      · have hemp : {x : Fin n → ℝ | L < w i * |x i|} = ∅ := by
          ext x; simp [← h0, not_lt_of_ge hL_pos.le]
        rw [hemp, measureReal_empty]
        positivity
      · have hset : {x : Fin n → ℝ | L < w i * |x i|} =
            {x : Fin n → ℝ | x i ∈ {z : ℝ | L / w i < |z|}} := by
          ext x; simp [div_lt_iff₀ hpos, mul_comm]
        rw [hset, cauchyVecMeasure_eval_real i
          (measurableSet_lt measurable_const continuous_abs.measurable)]
        refine (cauchyMeasure_real_abs_gt_le (div_pos hL_pos hpos)).trans_eq ?_
        field_simp [hpi_pos.ne', hL_pos.ne', hpos.ne']
    calc ∑ i : Fin n, (cauchyVecMeasure n).real {x : Fin n → ℝ | L < w i * |x i|}
        ≤ ∑ i : Fin n, 2 * w i / (Real.pi * L) := sum_le_sum fun i _ ↦ heach i
      _ = 2 * (∑ i : Fin n, w i) / (Real.pi * L) := by
          rw [← sum_div, ← mul_sum]
      _ = 2 / (Real.pi * L) := by rw [hw1, mul_one]
  -- Part 2: bound mean `∑ μU i` and variance `∫ (∑ (U i - μU i))²`.
  have hmean_each : ∀ i : Fin n,
      μU i ≤ (w i * Real.log (1 + L ^ 2) + 2 * (w i * Real.log (1 / w i))) / Real.pi := by
    intro i
    rcases eq_or_lt_of_le (hw0 i) with h0 | hpos
    · have hzero : U i = fun _ ↦ 0 := by ext z; simp [U, ← h0]
      simp [μU, hzero, ← h0]
    · have hUeq : U i = fun z ↦ w i * (if |z| ≤ L / w i then |z| else 0) := by
        ext z
        by_cases hz : w i * |z| ≤ L
        · have hz' : |z| ≤ L / w i := (le_div_iff₀ hpos).mpr (by linarith)
          simp [U, hz, hz']
        · have hz' : ¬(|z| ≤ L / w i) := fun h ↦ hz (by linarith [(le_div_iff₀ hpos).mp h])
          simp [U, hz, hz']
      have hwi1 : w i ≤ 1 := by
        rw [← hw1]
        exact single_le_sum (fun j _ ↦ hw0 j) (mem_univ i)
      dsimp only [μU]
      rw [hUeq, integral_const_mul, integral_indicator_abs_cauchy (div_nonneg hL_pos.le hpos.le)]
      have harg : (L / w i) ^ 2 + 1 ≤ (1 + L ^ 2) * (1 / w i) ^ 2 := by
        have h1 : (L / w i) ^ 2 + 1 = (L ^ 2 + w i ^ 2) / w i ^ 2 := by
          field_simp [hpos.ne']
        have h2 : (1 + L ^ 2) * (1 / w i) ^ 2 = (1 + L ^ 2) / w i ^ 2 := by
          field_simp [hpos.ne']
        rw [h1, h2]
        exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have hlog_le : Real.log ((L / w i) ^ 2 + 1) ≤
          Real.log (1 + L ^ 2) + 2 * Real.log (1 / w i) := by
        calc Real.log ((L / w i) ^ 2 + 1)
            ≤ Real.log ((1 + L ^ 2) * (1 / w i) ^ 2) :=
              Real.log_le_log (by positivity) harg
          _ = Real.log (1 + L ^ 2) + 2 * Real.log (1 / w i) := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
              ring
      calc w i * (Real.log ((L / w i) ^ 2 + 1) / Real.pi)
          ≤ w i * ((Real.log (1 + L ^ 2) + 2 * Real.log (1 / w i)) / Real.pi) := by gcongr
        _ = (w i * Real.log (1 + L ^ 2) + 2 * (w i * Real.log (1 / w i))) / Real.pi := by ring
  set μTot : ℝ := ∑ i : Fin n, μU i
  have hμTot_le : μTot ≤ (4 * xlog + 19 / 5) / Real.pi := by
    have hsum1 : μTot ≤ (Real.log (1 + L ^ 2) + 2 * xlog) / Real.pi := by
      calc μTot
          ≤ ∑ i : Fin n,
              (w i * Real.log (1 + L ^ 2) + 2 * (w i * Real.log (1 / w i))) / Real.pi :=
            sum_le_sum fun i _ ↦ hmean_each i
        _ = ((∑ i, w i) * Real.log (1 + L ^ 2) + 2 * ∑ i, w i * Real.log (1 / w i)) / Real.pi := by
            rw [← sum_div, sum_add_distrib, ← sum_mul, ← mul_sum]
        _ ≤ (Real.log (1 + L ^ 2) + 2 * xlog) / Real.pi := by
            rw [hw1, one_mul]
            gcongr
            exact sum_mul_log_inv_le_log_card (by omega) hw0 hw1
    have h1L : 1 + L ^ 2 ≤ 325 * xlog ^ 2 := by
      have hx1 : 1 ≤ xlog ^ 2 := by nlinarith
      have : L ^ 2 = 324 * xlog ^ 2 := by rw [hL_def]; ring
      linarith
    have hlog1L : Real.log (1 + L ^ 2) ≤ 2 * xlog + 19 / 5 := by
      have h1 : Real.log (1 + L ^ 2) ≤ Real.log (325 * xlog ^ 2) :=
        Real.log_le_log (by positivity) h1L
      have h2 : Real.log (325 * xlog ^ 2) = Real.log 325 + 2 * Real.log xlog := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        ring
      have h3 : Real.log xlog ≤ xlog - 1 := Real.log_le_sub_one_of_pos hxlog_pos
      have h4 := log_325_lt
      linarith
    calc μTot ≤ (Real.log (1 + L ^ 2) + 2 * xlog) / Real.pi := hsum1
      _ ≤ (4 * xlog + 19 / 5) / Real.pi :=
          div_le_div_of_nonneg_right (by linarith only [hlog1L]) hpi_pos.le
  have hgap : (17.6 : ℝ) * xlog ≤ t - μTot := by
    have h1 : 4 * xlog + 19 / 5 ≤ 7.47 * xlog := by linarith
    have h2 : (4 * xlog + 19 / 5) / Real.pi ≤ 2.4 * xlog := by
      rw [div_le_iff₀ hpi_pos]
      nlinarith
    linarith
  have hgap_pos : 0 < t - μTot := by linarith
  -- Bound the variance `∫ (∑ (U i (x i) - μU i))² ∂P ≤ 2 * L / π`.
  have hvar_each : ∀ i : Fin n,
      ∫ z, (U i z - μU i) ^ 2 ∂cauchyMeasure 0 1 ≤ 2 * w i * L / Real.pi := by
    intro i
    have hU2_int : Integrable (fun z ↦ U i z ^ 2) (cauchyMeasure 0 1) :=
      (integrable_const (L ^ 2)).mono' ((hU_meas i).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hb := hU_bdd i z
          have hsq : U i z ^ 2 = |U i z| ^ 2 := (sq_abs _).symm
          nlinarith [abs_nonneg (U i z)])
    have hvar_le_sq : ∫ z, (U i z - μU i) ^ 2 ∂cauchyMeasure 0 1 ≤
        ∫ z, U i z ^ 2 ∂cauchyMeasure 0 1 := by
      have hexp : (fun z ↦ (U i z - μU i) ^ 2) =
          fun z ↦ U i z ^ 2 - 2 * μU i * U i z + μU i ^ 2 := by ext z; ring
      rw [hexp,
        integral_add (f := fun z ↦ U i z ^ 2 - 2 * μU i * U i z) (g := fun _ ↦ μU i ^ 2)
          (hU2_int.sub ((hU_int i).const_mul _)) (integrable_const _),
        integral_sub hU2_int ((hU_int i).const_mul _), integral_const_mul, integral_const]
      simp only [probReal_univ, one_smul]
      nlinarith [sq_nonneg (μU i)]
    refine hvar_le_sq.trans ?_
    rcases eq_or_lt_of_le (hw0 i) with h0 | hpos
    · have hzero : (fun z ↦ U i z ^ 2) = fun _ ↦ 0 := by ext z; simp [U, ← h0]
      rw [hzero, integral_zero, ← h0]; simp
    · have hU2eq : (fun z ↦ U i z ^ 2) =
          fun z ↦ w i ^ 2 * (if |z| ≤ L / w i then z ^ 2 else 0) := by
        ext z
        by_cases hz : w i * |z| ≤ L
        · have hz' : |z| ≤ L / w i := (le_div_iff₀ hpos).mpr (by linarith)
          simp only [U, hz, hz', ↓reduceIte, mul_pow, sq_abs]
        · have hz' : ¬(|z| ≤ L / w i) := fun h ↦ hz (by linarith [(le_div_iff₀ hpos).mp h])
          simp only [U, hz, hz', ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
      rw [hU2eq, integral_const_mul]
      calc w i ^ 2 * ∫ z, (if |z| ≤ L / w i then z ^ 2 else 0) ∂cauchyMeasure 0 1
          ≤ w i ^ 2 * (2 * (L / w i) / Real.pi) :=
            mul_le_mul_of_nonneg_left
              (integral_indicator_sq_cauchy_le (div_nonneg hL_pos.le hpos.le))
              (sq_nonneg _)
        _ = 2 * w i * L / Real.pi := by field_simp [hpos.ne', hpi_pos.ne']
  have hvar_sum :
      ∫ x : Fin n → ℝ, (∑ i : Fin n, (U i (x i) - μU i)) ^ 2 ∂cauchyVecMeasure n ≤
        2 * L / Real.pi := by
    let V : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ U i (x i) - μU i
    have hV_bdd : ∀ i x, |V i x| ≤ 2 * L := fun i x ↦ by
      have hμ_le : |μU i| ≤ L := by
        calc |μU i| ≤ ∫ z, |U i z| ∂cauchyMeasure 0 1 := abs_integral_le_integral_abs
          _ ≤ ∫ _z, L ∂cauchyMeasure 0 1 :=
              integral_mono (hU_int i).abs (integrable_const L) fun z ↦ hU_bdd i z
          _ = L := by simp
      calc |U i (x i) - μU i| ≤ |U i (x i)| + |μU i| := abs_sub _ _
        _ ≤ L + L := add_le_add (hU_bdd i (x i)) hμ_le
        _ = 2 * L := by ring
    have hV_meas : ∀ i, Measurable (V i) := fun i ↦
      ((hU_meas i).comp (measurable_pi_apply i)).sub measurable_const
    have hV_prod_int : ∀ i j, Integrable (fun x ↦ V i x * V j x) (cauchyVecMeasure n) := fun i j ↦
      (integrable_const ((2 * L) ^ 2)).mono' ((hV_meas i).mul (hV_meas j)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hi := hV_bdd i x
          have hj := hV_bdd j x
          nlinarith [abs_nonneg (V i x), abs_nonneg (V j x)])
    have hsq : ∀ x : Fin n → ℝ,
        (∑ i : Fin n, (U i (x i) - μU i)) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, V i x * V j x :=
      fun x ↦ by rw [sq, Fintype.sum_mul_sum]
    simp_rw [hsq]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hV_prod_int i j]
    have hinner : ∀ i : Fin n,
        ∫ x, (∑ j : Fin n, V i x * V j x) ∂cauchyVecMeasure n =
          ∫ z, (U i z - μU i) ^ 2 ∂cauchyMeasure 0 1 := by
      intro i
      rw [integral_finsetSum Finset.univ fun j _ ↦ hV_prod_int i j]
      rw [Finset.sum_eq_single i]
      · have hmp := measurePreserving_eval_cauchyVecMeasure n i
        calc ∫ x, V i x * V i x ∂cauchyVecMeasure n
            = ∫ x, (U i (x i) - μU i) ^ 2 ∂cauchyVecMeasure n := by
                simp only [V, sq]
          _ = ∫ z, (U i z - μU i) ^ 2 ∂(cauchyVecMeasure n).map (Function.eval i) :=
                (integral_map (μ := cauchyVecMeasure n) (φ := Function.eval i)
                  (f := fun z : ℝ ↦ (U i z - μU i) ^ 2) (measurable_pi_apply i).aemeasurable
                  (((hU_meas i).sub measurable_const).pow_const 2).aestronglyMeasurable).symm
          _ = ∫ z, (U i z - μU i) ^ 2 ∂cauchyMeasure 0 1 := by
                rw [hmp.map_eq]
      · intro j _ hji
        have hind : IndepFun (V i) (V j) (cauchyVecMeasure n) := by
          have hcoord : iIndepFun (fun (k : Fin n) (x : Fin n → ℝ) ↦ x k) (cauchyVecMeasure n) :=
            iIndepFun_pi fun _ ↦ aemeasurable_id
          exact (hcoord.indepFun hji.symm).comp ((hU_meas i).sub measurable_const)
            ((hU_meas j).sub measurable_const)
        have hmul_int :
            ∫ x, V i x * V j x ∂cauchyVecMeasure n =
              (∫ x, V i x ∂cauchyVecMeasure n) * ∫ x, V j x ∂cauchyVecMeasure n := by
          simpa only [Pi.mul_apply] using
            hind.integral_mul_eq_mul_integral (hV_meas i).aestronglyMeasurable
              (hV_meas j).aestronglyMeasurable
        rw [hmul_int]
        have hmean0 : ∫ x, V i x ∂cauchyVecMeasure n = 0 := by
          have hmp := measurePreserving_eval_cauchyVecMeasure n i
          have hcomp : ∫ x, V i x ∂cauchyVecMeasure n =
              ∫ z, (U i z - μU i) ∂cauchyMeasure 0 1 := by
            calc ∫ x, V i x ∂cauchyVecMeasure n
                = ∫ z, (U i z - μU i) ∂(cauchyVecMeasure n).map (Function.eval i) :=
                    (integral_map (μ := cauchyVecMeasure n) (φ := Function.eval i)
                      (f := fun z : ℝ ↦ U i z - μU i) (measurable_pi_apply i).aemeasurable
                      ((hU_meas i).sub measurable_const).aestronglyMeasurable).symm
              _ = ∫ z, (U i z - μU i) ∂cauchyMeasure 0 1 := by
                    rw [hmp.map_eq]
          rw [hcomp, integral_sub (hU_int i) (integrable_const _), integral_const]
          simp [μU]
        rw [hmean0, zero_mul]
      · intro h'; exact absurd (Finset.mem_univ i) h'
    simp_rw [hinner]
    calc ∑ i : Fin n, ∫ z, (U i z - μU i) ^ 2 ∂cauchyMeasure 0 1
        ≤ ∑ i : Fin n, 2 * w i * L / Real.pi := sum_le_sum fun i _ ↦ hvar_each i
      _ = 2 * (∑ i : Fin n, w i) * L / Real.pi := by
          rw [← sum_div, ← sum_mul, ← mul_sum]
      _ = 2 * L / Real.pi := by rw [hw1, mul_one]
  -- Apply Chebyshev's inequality to `E_sum`.
  have hEsum : (cauchyVecMeasure n).real E_sum ≤ (2 * L / Real.pi) / (t - μTot) ^ 2 := by
    have hsub : E_sum ⊆
        {x : Fin n → ℝ | (t - μTot) ^ 2 ≤ (∑ i : Fin n, (U i (x i) - μU i)) ^ 2} := by
      intro x hx
      simp only [E_sum, Set.mem_ofPred_eq] at hx ⊢
      have hdiff : t - μTot < ∑ i : Fin n, (U i (x i) - μU i) := by
        rw [sum_sub_distrib]; exact sub_lt_sub_right hx μTot
      exact pow_le_pow_left₀ hgap_pos.le hdiff.le 2
    have hsq_int : Integrable (fun x : Fin n → ℝ ↦ (∑ i : Fin n, (U i (x i) - μU i)) ^ 2)
        (cauchyVecMeasure n) := by
      have hmeas : Measurable (fun x : Fin n → ℝ ↦ (∑ i : Fin n, (U i (x i) - μU i)) ^ 2) :=
        (Finset.measurable_sum Finset.univ fun i _ ↦
          ((hU_meas i).comp (measurable_pi_apply i)).sub measurable_const).pow_const 2
      refine (integrable_const (((n : ℝ) * (2 * L)) ^ 2)).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have habs : |∑ i : Fin n, (U i (x i) - μU i)| ≤ (n : ℝ) * (2 * L) := by
        have hμ_le : ∀ i, |μU i| ≤ L := fun i ↦ by
          calc |μU i| ≤ ∫ z, |U i z| ∂cauchyMeasure 0 1 := abs_integral_le_integral_abs
            _ ≤ ∫ _z, L ∂cauchyMeasure 0 1 :=
                integral_mono (hU_int i).abs (integrable_const L) fun z ↦ hU_bdd i z
            _ = L := by simp
        calc |∑ i : Fin n, (U i (x i) - μU i)|
            ≤ ∑ i : Fin n, |U i (x i) - μU i| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, (2 * L) := sum_le_sum fun i _ ↦ by
              calc |U i (x i) - μU i| ≤ |U i (x i)| + |μU i| := abs_sub _ _
                _ ≤ L + L := add_le_add (hU_bdd i (x i)) (hμ_le i)
                _ = 2 * L := by ring
          _ = (n : ℝ) * (2 * L) := by simp
      have hsq_le := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at hsq_le
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ sq_nonneg _) hsq_int ((t - μTot) ^ 2)
    have hmark' : (t - μTot) ^ 2 *
        (cauchyVecMeasure n).real
          {x : Fin n → ℝ | (t - μTot) ^ 2 ≤ (∑ i : Fin n, (U i (x i) - μU i)) ^ 2} ≤
        ∫ x, (∑ i : Fin n, (U i (x i) - μU i)) ^ 2 ∂cauchyVecMeasure n := by
      simpa only [measureReal_def] using hmark
    have hmono := measureReal_mono (μ := cauchyVecMeasure n) hsub
    rw [le_div_iff₀ (sq_pos_of_pos hgap_pos)]
    calc (cauchyVecMeasure n).real E_sum * (t - μTot) ^ 2
        = (t - μTot) ^ 2 * (cauchyVecMeasure n).real E_sum := mul_comm _ _
      _ ≤ (t - μTot) ^ 2 *
            (cauchyVecMeasure n).real
              {x : Fin n → ℝ | (t - μTot) ^ 2 ≤ (∑ i : Fin n, (U i (x i) - μU i)) ^ 2} :=
          mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
      _ ≤ 2 * L / Real.pi := hmark'.trans hvar_sum
  -- Combine `E_big` and `E_sum` numerically.
  have hp1 : 2 / (Real.pi * L) < 0.0324 := by
    rw [div_lt_iff₀ (mul_pos hpi_pos hL_pos)]
    have : (18 : ℝ) * (23 / 21) < L := by rw [hL_def]; linarith
    nlinarith
  have hp2 : (2 * L / Real.pi) / (t - μTot) ^ 2 < 0.0340 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hgap_pos), div_lt_iff₀ hpi_pos]
    have hsq_gap : (17.6 * xlog) ^ 2 ≤ (t - μTot) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap 2
    have h1 : 2 * L = 36 * xlog := by rw [hL_def]; ring
    have h2 : (36 : ℝ) < 0.0340 * (17.6 ^ 2 * (23 / 21)) * 3.1415 := by norm_num
    have h3 : 36 * xlog < 0.0340 * (17.6 * xlog) ^ 2 * Real.pi := by nlinarith
    nlinarith
  have htot := (measureReal_mono (μ := cauchyVecMeasure n) hcov).trans
    (measureReal_union_le E_big E_sum)
  linarith

/-- **Repaired Lemma 2 (, strict form)**:
For all $n \ge 2$, $T = 100 n$, any finite family of vectors $v^j \in \mathbb{R}^n$ with
$\sum_j \|v^j\|_1 > 0$, and $y \in \mathbb{R}^n$ with i.i.d. $T$-truncated Cauchy entries,
$$\Pr\left[\frac{1}{100} \le \frac{\sum_j |y \cdot v^j|}{\sum_j \|v^j\|_1} \le 20 \ln n\right]
  > \frac{9}{10}.$$ -/
theorem truncatedCauchy_l1_ratio_prob_gt {n : ℕ} (hn : 2 ≤ n) {J : Type*} [Fintype J]
    (v : J → Fin n → ℝ) (hS : 0 < ∑ j : J, ∑ i : Fin n, |v j i|) :
    (9 / 10 : ℝ) < (truncatedCauchyVecMeasure n (100 * (n : ℝ))).real
      {y : Fin n → ℝ |
        1 / 100 ≤ (∑ j : J, |∑ i : Fin n, y i * v j i|) / (∑ j : J, ∑ i : Fin n, |v j i|) ∧
        (∑ j : J, |∑ i : Fin n, y i * v j i|) / (∑ j : J, ∑ i : Fin n, |v j i|) ≤
          20 * Real.log n} := by
  set T : ℝ := 100 * (n : ℝ)
  set S : ℝ := ∑ j : J, ∑ i : Fin n, |v j i|
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hT_pos : 0 < T := by positivity
  set f : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ truncatedCauchyMap T (x i)
  have hf_meas : Measurable f :=
    Measurable.of_eval fun i ↦ (measurable_truncatedCauchyMap T).comp (measurable_pi_apply i)
  set Good : Set (Fin n → ℝ) :=
    {y : Fin n → ℝ |
      1 / 100 ≤ (∑ j : J, |∑ i : Fin n, y i * v j i|) / S ∧
      (∑ j : J, |∑ i : Fin n, y i * v j i|) / S ≤ 20 * Real.log n}
  have hGood_meas : MeasurableSet Good := by
    have hnum : Measurable (fun y : Fin n → ℝ ↦ (∑ j : J, |∑ i : Fin n, y i * v j i|) / S) :=
      (Finset.measurable_sum Finset.univ fun j _ ↦
        continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_pi_apply i).mul measurable_const)).div_const S
    exact (measurableSet_le measurable_const hnum).inter (measurableSet_le hnum measurable_const)
  rw [truncatedCauchyVecMeasure_eq_map, measureReal_def, Measure.map_apply hf_meas hGood_meas,
    ← measureReal_def]
  have hpre_meas : MeasurableSet (f ⁻¹' Good) := hGood_meas.preimage hf_meas
  have hcompl : (cauchyVecMeasure n).real (f ⁻¹' Good) =
      1 - (cauchyVecMeasure n).real (f ⁻¹' Good)ᶜ := by
    rw [probReal_compl_eq_one_sub hpre_meas]; ring
  rw [hcompl]
  suffices hbad : (cauchyVecMeasure n).real (f ⁻¹' Good)ᶜ < 1 / 10 by linarith
  -- Decompose `(f ⁻¹' Good)ᶜ` into truncation, lower-tail, and upper-tail events.
  let w : Fin n → ℝ := fun i ↦ (∑ j : J, |v j i|) / S
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) hS.le
  have hw1 : ∑ i : Fin n, w i = 1 := by
    simp only [w, ← sum_div]
    rw [sum_comm]
    exact div_self hS.ne'
  let E_trunc : Set (Fin n → ℝ) := ⋃ i : Fin n, {x : Fin n → ℝ | T ≤ |x i|}
  let E_low : Set (Fin n → ℝ) :=
    {x : Fin n → ℝ | ∑ j : J, |∑ i : Fin n, x i * v j i| < (1 / 100 : ℝ) * S}
  let E_high : Set (Fin n → ℝ) :=
    {x : Fin n → ℝ | 20 * Real.log n < ∑ i : Fin n, w i * |x i|}
  have hsub : (f ⁻¹' Good)ᶜ ⊆ E_trunc ∪ E_low ∪ E_high := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_preimage, Good, Set.mem_ofPred_eq, not_and_or,
      not_le] at hx
    rcases hx with hlo | hhi
    · by_cases htr : x ∈ E_trunc
      · exact Or.inl (Or.inl htr)
      · left; right
        simp only [E_trunc, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at htr
        have hfx : f x = x := by
          ext i; exact truncatedCauchyMap_eq_self_of_abs_lt (htr i)
        rw [hfx, div_lt_iff₀ hS] at hlo
        exact hlo
    · right
      rw [lt_div_iff₀ hS] at hhi
      have htri : ∑ j : J, |∑ i : Fin n, f x i * v j i| ≤
          (∑ i : Fin n, w i * |x i|) * S := by
        calc ∑ j : J, |∑ i : Fin n, f x i * v j i|
            ≤ ∑ j : J, ∑ i : Fin n, |f x i * v j i| :=
              sum_le_sum fun j _ ↦ abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : J, ∑ i : Fin n, |x i| * |v j i| :=
              sum_le_sum fun j _ ↦ sum_le_sum fun i _ ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (abs_truncatedCauchyMap_le_abs hT_pos.le _)
                  (abs_nonneg _)
          _ = ∑ i : Fin n, (∑ j : J, |v j i|) * |x i| := by
              rw [sum_comm]
              refine sum_congr rfl fun i _ ↦ by
                rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = (∑ i : Fin n, w i * |x i|) * S := by
              rw [sum_mul]
              refine sum_congr rfl fun i _ ↦ by
                simp only [w]
                field_simp [hS.ne']
      have hlt : 20 * Real.log n * S < (∑ i : Fin n, w i * |x i|) * S := lt_of_lt_of_le hhi htri
      exact (mul_lt_mul_iff_left₀ hS).mp hlt
  have htrunc : (cauchyVecMeasure n).real E_trunc ≤ 2 / (100 * Real.pi) := by
    have h1 : (cauchyVecMeasure n).real E_trunc ≤
        ∑ i : Fin n, (cauchyVecMeasure n).real {x : Fin n → ℝ | T ≤ |x i|} := by
      simpa [E_trunc] using measureReal_biUnion_finset_le (μ := cauchyVecMeasure n)
        (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ {x : Fin n → ℝ | T ≤ |x i|})
    refine h1.trans ?_
    have heach : ∀ i : Fin n,
        (cauchyVecMeasure n).real {x : Fin n → ℝ | T ≤ |x i|} ≤ 2 / (Real.pi * T) := fun i ↦ by
      rw [show {x : Fin n → ℝ | T ≤ |x i|} = {x : Fin n → ℝ | x i ∈ {z : ℝ | T ≤ |z|}} from rfl,
        cauchyVecMeasure_eval_real i (measurableSet_le measurable_const continuous_abs.measurable)]
      exact cauchyMeasure_real_abs_ge_le hT_pos
    calc ∑ i : Fin n, (cauchyVecMeasure n).real {x : Fin n → ℝ | T ≤ |x i|}
        ≤ ∑ _i : Fin n, (2 / (Real.pi * T)) := sum_le_sum fun i _ ↦ heach i
      _ = (n : ℝ) * (2 / (Real.pi * (100 * (n : ℝ)))) := by simp [T]
      _ = 2 / (100 * Real.pi) := by field_simp [hn_pos.ne', Real.pi_ne_zero]
  have hlow : (cauchyVecMeasure n).real E_low ≤ 2 / (25 * Real.pi) :=
    cauchyVecMeasure_l1_lower_tail_le v hS
  have hhigh : (cauchyVecMeasure n).real E_high < 0.067 := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · exact (cauchyVecMeasure_upper_tail_two hw0 hw1).trans (by norm_num)
    · exact cauchyVecMeasure_upper_tail_ge_three (by omega) hw0 hw1
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have htr_low : 2 / (100 * Real.pi) + 2 / (25 * Real.pi) < 0.032 := by
    have hsum : 2 / (100 * Real.pi) + 2 / (25 * Real.pi) = 1 / (10 * Real.pi) := by ring
    rw [hsum, div_lt_iff₀ (by positivity)]
    linarith only [hpi]
  have hm1 := measureReal_mono (μ := cauchyVecMeasure n) hsub
  have hm2 := measureReal_union_le (μ := cauchyVecMeasure n) (E_trunc ∪ E_low) E_high
  have hm3 := measureReal_union_le (μ := cauchyVecMeasure n) E_trunc E_low
  linarith only [hm1, hm2, hm3, htrunc, hlow, hhigh, htr_low]

/-- **Repaired Lemma 2**:
For all $n \ge 2$, $T = 100 n$, any finite family of vectors $v^j \in \mathbb{R}^n$ with
$\sum_j \|v^j\|_1 > 0$, and $y \in \mathbb{R}^n$ with i.i.d. $T$-truncated Cauchy entries,
$$\Pr\left[\frac{1}{100} \le \frac{\sum_j |y \cdot v^j|}{\sum_j \|v^j\|_1} \le 20 \ln n\right]
  \ge \frac{9}{10}.$$ -/
theorem truncatedCauchy_l1_ratio_prob_ge {n : ℕ} (hn : 2 ≤ n) {J : Type*} [Fintype J]
    (v : J → Fin n → ℝ) (hS : 0 < ∑ j : J, ∑ i : Fin n, |v j i|) :
    (9 / 10 : ℝ) ≤ (truncatedCauchyVecMeasure n (100 * (n : ℝ))).real
      {y : Fin n → ℝ |
        1 / 100 ≤ (∑ j : J, |∑ i : Fin n, y i * v j i|) / (∑ j : J, ∑ i : Fin n, |v j i|) ∧
        (∑ j : J, |∑ i : Fin n, y i * v j i|) / (∑ j : J, ∑ i : Fin n, |v j i|) ≤
          20 * Real.log n} :=
  (truncatedCauchy_l1_ratio_prob_gt hn v hS).le

/-- **Disproof of the literal `≤ 9 / 10` inequality in Lemma 2 (,
`main.tex:224`)**: for $n = 2$ and $v^1 = e_0$, the probability strictly exceeds $9 / 10$. -/
theorem not_truncatedCauchy_l1_ratio_prob_le :
    let v : Fin 1 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 0
    ¬ ((truncatedCauchyVecMeasure 2 (100 * (2 : ℝ))).real
      {y : Fin 2 → ℝ |
        1 / 100 ≤ (∑ j : Fin 1, |∑ i : Fin 2, y i * v j i|) /
            (∑ j : Fin 1, ∑ i : Fin 2, |v j i|) ∧
        (∑ j : Fin 1, |∑ i : Fin 2, y i * v j i|) /
            (∑ j : Fin 1, ∑ i : Fin 2, |v j i|) ≤
          20 * Real.log 2} ≤ 9 / 10) := by
  intro v
  have hS : 0 < ∑ j : Fin 1, ∑ i : Fin 2, |v j i| := by
    simp [v, Fin.sum_univ_two]
  exact not_le_of_gt (truncatedCauchy_l1_ratio_prob_gt (n := 2) le_rfl v hS)

/-- **Disproof of the literal `≤ 9 / 10` inequality in Lemma 2 on a
genuine $2 \times 2$ correlation difference matrix**: there exists a valid joint distribution `s`
on `Fin 2 × Fin 2` whose difference matrix $\Delta = s - r$ violates `≤ 9 / 10`. -/
theorem not_truncatedCauchy_l1_ratio_prob_le_diffMatrix :
    ∃ s : Fin 2 → Fin 2 → ℝ, IsJointDist s ∧
      0 < ∑ j : Fin 2, ∑ i : Fin 2, |diffMatrix s i j| ∧
      ¬ ((truncatedCauchyVecMeasure 2 (100 * (2 : ℝ))).real
        {y : Fin 2 → ℝ |
          1 / 100 ≤ (∑ j : Fin 2, |∑ i : Fin 2, y i * diffMatrix s i j|) /
              (∑ j : Fin 2, ∑ i : Fin 2, |diffMatrix s i j|) ∧
          (∑ j : Fin 2, |∑ i : Fin 2, y i * diffMatrix s i j|) /
              (∑ j : Fin 2, ∑ i : Fin 2, |diffMatrix s i j|) ≤ 20 * Real.log 2} ≤ 9 / 10) := by
  let s : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 / 2 else 0
  have hs : IsJointDist s := by
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [s]
    · simp only [Fin.sum_univ_two]; norm_num [s]
  have hS : 0 < ∑ j : Fin 2, ∑ i : Fin 2, |diffMatrix s i j| := by
    simp only [diffMatrix_eq_sub_marginals, Fin.sum_univ_two, s]
    norm_num
  refine ⟨s, hs, hS, not_le_of_gt ?_⟩
  exact truncatedCauchy_l1_ratio_prob_gt (n := 2) le_rfl (fun j i ↦ diffMatrix s i j) hS

end CauchyL1Lemma

/-! ### Streaming Algorithm 2 -/

section SketchL1Algorithm

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Memory state of Algorithm 2: stream length `N` together with the
running accumulators `t₁ k r`, `t₂ k r`, and `t₃ k` across `K` outer and `s` inner trials. -/
abbrev SketchL1State (K s : ℕ) : Type :=
  ℕ × (Fin K → Fin s → ℝ) × (Fin K → Fin s → ℝ) × (Fin K → ℝ)

/-- Algorithm 2 ( / ): one-pass streaming implementation of the
Indyk–McGregor $\ell_1$ sketching algorithm with `K` outer and `s` inner trials using Cauchy
vectors `x k r` and $T$-truncated Cauchy vectors `y k`. -/
@[expose] noncomputable def sketchL1Alg {K s : ℕ}
    (x : Fin K → Fin s → α → ℝ) (y : Fin K → β → ℝ) :
    Algorithm (SketchL1State K s) (α × β) ℝ where
  init := (0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0)
  update q p :=
    (q.1 + 1,
      fun k r ↦ q.2.1 k r + x k r p.1 * y k p.2,
      fun k r ↦ q.2.2.1 k r + x k r p.1,
      fun k ↦ q.2.2.2 k + y k p.2)
  output q :=
    median fun k ↦
      median fun r ↦
        |q.2.1 k r / (q.1 : ℝ) - q.2.2.1 k r * q.2.2.2 k / (q.1 : ℝ) ^ 2|

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
private theorem stateFrom_sketchL1Alg {K s : ℕ}
    (x : Fin K → Fin s → α → ℝ) (y : Fin K → β → ℝ)
    (q : SketchL1State K s) (stream : List (α × β)) :
    (sketchL1Alg x y).stateFrom q stream =
      (q.1 + stream.length,
        fun k r ↦ q.2.1 k r + (stream.map fun p ↦ x k r p.1 * y k p.2).sum,
        fun k r ↦ q.2.2.1 k r + (stream.map fun p ↦ x k r p.1).sum,
        fun k ↦ q.2.2.2 k + (stream.map fun p ↦ y k p.2).sum) := by
  induction stream generalizing q with
  | nil =>
    simp only [Algorithm.stateFrom_nil, List.length_nil, add_zero, List.map_nil, List.sum_nil]
  | cons p tl ih =>
    rw [Algorithm.stateFrom_cons, ih]
    simp only [sketchL1Alg, List.length_cons, List.map_cons, List.sum_cons]
    refine Prod.ext (by ring) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · ext k r; ring
    · ext k r; ring
    · ext k; ring

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem state_sketchL1Alg {K s : ℕ}
    (x : Fin K → Fin s → α → ℝ) (y : Fin K → β → ℝ) (stream : List (α × β)) :
    (sketchL1Alg x y).state stream =
      (stream.length,
        fun k r ↦ (stream.map fun p ↦ x k r p.1 * y k p.2).sum,
        fun k r ↦ (stream.map fun p ↦ x k r p.1).sum,
        fun k ↦ (stream.map fun p ↦ y k p.2).sum) := by
  rw [Algorithm.state, stateFrom_sketchL1Alg]
  simp [sketchL1Alg]

/-- **Algorithm 2 stream invariant**: on every stream `stream`, the one-pass
streaming algorithm `sketchL1Alg x y` computes the median-of-medians of
$|\sum_{i,j} x_{k,r,i} y_{k,j} \hat{\Delta}_{i,j}|$. -/
theorem run_sketchL1Alg {K s : ℕ}
    (x : Fin K → Fin s → α → ℝ) (y : Fin K → β → ℝ) (stream : List (α × β)) :
    (sketchL1Alg x y).run stream =
      median fun k ↦ median fun r ↦ |∑ i, ∑ j, x k r i * y k j * empDiff stream i j| := by
  rw [Algorithm.run, state_sketchL1Alg]
  simp only [sketchL1Alg]
  congr 1; ext k; congr 1; ext r; congr 1
  exact empDiff_bilinear_stream_eq (x k r) (y k) stream

end SketchL1Algorithm

end Papers.arxiv_2211_10137
