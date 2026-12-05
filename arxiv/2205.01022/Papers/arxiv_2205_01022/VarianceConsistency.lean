module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Zhang, Jingyi Shi, "Asymptotic
   Normality for Plug-in Estimators of Generalized Shannon's Entropy", arXiv:2205.01022 (v1),
   https://arxiv.org/abs/2205.01022, DOI: https://doi.org/10.3390/e24050683. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01022.Empirical
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import Papers.arxiv_2205_01022.LinearizationBounds
import Papers.arxiv_2205_01022.AsymptoticNormality
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Variance Estimator Consistency (Lemma 4) and Studentized Corollaries 1–2

This module proves weak consistency of both the repaired plug-in variance estimator
`pluginGseVar` and the paper's literal plug-in variance estimator `paperPluginGseVar`, together
with the studentized asymptotic normality corollaries (`cor_gse_plugin_general`,
`cor_gse_plugin_repaired`, and `cor_gse_plugin_finite_repaired`) for `arXiv:2205.01022v1`,
unconditionally under standard Lean axioms.
-/

namespace Papers.arxiv_2205_01022

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

public section

/-! ### Part 2: Consistency of Variance Estimators (Lemma 4) & Corollaries 1–2 -/

/-- Derivative bound for `h_{d, r}(t) = t ^ d * (log t) ^ r` (`d ≥ 2`, `r ∈ {0, 1, 2}`) on `[0, 1]`:
`|h_{d, r}(y) - h_{d, r}(x)| ≤ C * √(x + y) * |y - x|`. -/
private lemma abs_pow_log_pow_sub_le {d r : ℕ} (hd : 2 ≤ d) (hr : r ≤ 2) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |y ^ d * (Real.log y) ^ r - x ^ d * (Real.log x) ^ r| ≤
      (16 * (d : ℝ) + 4) * √(x + y) * |y - x| := by
  let h : ℝ → ℝ := fun t ↦ t ^ d * (Real.log t) ^ r
  let h' : ℝ → ℝ := fun t ↦
    (d : ℝ) * t ^ (d - 1) * (Real.log t) ^ r +
      (r : ℝ) * t ^ (d - 1) * (Real.log t) ^ (r - 1)
  have hh_cont : Continuous h := by
    have hsplit : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hsplit with rfl | rfl | rfl
    · simpa [h] using continuous_pow d
    · simpa [h] using continuous_pow_mul_log (by omega)
    · have heq : h = fun t : ℝ ↦ t ^ (d - 2) * (t * Real.log t) ^ 2 := by
        ext t; dsimp [h]
        have hd2 : d = (d - 2) + 2 := by omega
        conv_lhs => rw [hd2, pow_add]
        ring
      rw [heq]
      exact (continuous_pow (d - 2)).mul (Real.continuous_mul_log.pow 2)
  have hh_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ d) ((d : ℝ) * t ^ (d - 1)) t := hasDerivAt_pow d t
    have hsplit : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hsplit with rfl | rfl | rfl
    · simpa [h, h'] using h1
    · simpa [h, h'] using hasDerivAt_pow_mul_log (k := d) (by omega) ht0
    · have hlog : HasDerivAt (fun s : ℝ ↦ Real.log s) t⁻¹ t := Real.hasDerivAt_log ht0
      have h2 : HasDerivAt (fun s : ℝ ↦ (Real.log s) ^ 2)
          (2 * Real.log t * t⁻¹) t := by
        convert hlog.pow 2 using 1
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      have hmul : HasDerivAt (fun s : ℝ ↦ s ^ d * (Real.log s) ^ 2)
          ((d : ℝ) * t ^ (d - 1) * (Real.log t) ^ 2 + t ^ d * (2 * Real.log t * t⁻¹)) t :=
        h1.mul h2
      have hpow : t ^ d * t⁻¹ = t ^ (d - 1) := by
        cases d with
        | zero => omega
        | succ j =>
          simp only [Nat.add_sub_cancel, pow_succ]
          rw [mul_assoc (t ^ j), mul_inv_cancel₀ ht0, mul_one]
      have hval : (d : ℝ) * t ^ (d - 1) * (Real.log t) ^ 2 +
          t ^ d * (2 * Real.log t * t⁻¹) = h' t := by
        dsimp [h']
        rw [pow_one]
        calc (d : ℝ) * t ^ (d - 1) * (Real.log t) ^ 2 + t ^ d * (2 * Real.log t * t⁻¹)
            = (d : ℝ) * t ^ (d - 1) * (Real.log t) ^ 2 + 2 * (t ^ d * t⁻¹) * Real.log t := by
                ring
          _ = (d : ℝ) * t ^ (d - 1) * (Real.log t) ^ 2 + 2 * t ^ (d - 1) * Real.log t := by
                rw [hpow]
      simpa only [h, hval] using hmul
  have hh'_bound : ∀ c ∈ Set.Ioo (0 : ℝ) 1, |h' c| ≤ (16 * (d : ℝ) + 4) * √c := fun c hc ↦ by
    have hc0 : 0 < c := hc.1
    have hc1 : c ≤ 1 := hc.2.le
    have hpow1 : c ^ (d - 1) ≤ c := by
      calc c ^ (d - 1) ≤ c ^ 1 := pow_le_pow_of_le_one hc0.le hc1 (by omega)
        _ = c := pow_one c
    have hc_sqrt : c ≤ √c := by
      calc c = √c * √c := (Real.mul_self_sqrt hc0.le).symm
        _ ≤ √c * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hc1) (Real.sqrt_nonneg _)
        _ = √c := mul_one _
    have hlog1 : c * (-Real.log c) ≤ 2 * √c := by
      have h := negMulLog_le_two_mul_sqrt hc0.le hc1
      rw [Real.negMulLog, neg_mul, ← mul_neg] at h
      exact h
    have hlog2 : c * (Real.log c) ^ 2 ≤ 16 * √c := by
      simpa [sq_abs] using mul_sq_abs_log_le_sixteen_mul_sqrt hc0.le hc1
    have hlog_neg : Real.log c ≤ 0 := Real.log_nonpos hc0.le hc1
    have hsplit : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hsplit with rfl | rfl | rfl
    · dsimp [h']; simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d), abs_of_nonneg (pow_nonneg hc0.le _)]
      nlinarith [hpow1, hc_sqrt, Real.sqrt_nonneg c, Nat.cast_nonneg (α := ℝ) d]
    · dsimp [h']; simp only [pow_one, Nat.cast_one, one_mul, pow_zero, mul_one]
      calc |(d : ℝ) * c ^ (d - 1) * Real.log c + c ^ (d - 1)|
          ≤ |(d : ℝ) * c ^ (d - 1) * Real.log c| + |c ^ (d - 1)| := abs_add_le _ _
        _ = (d : ℝ) * (c ^ (d - 1) * (-Real.log c)) + c ^ (d - 1) := by
            rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d),
              abs_of_nonneg (pow_nonneg hc0.le _), abs_of_nonpos hlog_neg]
        _ ≤ (d : ℝ) * (c * (-Real.log c)) + c := by
            gcongr; exact neg_nonneg.mpr hlog_neg
        _ ≤ (d : ℝ) * (2 * √c) + √c := by gcongr
        _ ≤ (16 * (d : ℝ) + 4) * √c := by
            nlinarith [Real.sqrt_nonneg c, Nat.cast_nonneg (α := ℝ) d]
    · dsimp [h']; simp only [pow_one]
      calc |(d : ℝ) * c ^ (d - 1) * (Real.log c) ^ 2 + 2 * c ^ (d - 1) * Real.log c|
          ≤ |(d : ℝ) * c ^ (d - 1) * (Real.log c) ^ 2| + |2 * c ^ (d - 1) * Real.log c| :=
            abs_add_le _ _
        _ = (d : ℝ) * (c ^ (d - 1) * (Real.log c) ^ 2) + 2 * (c ^ (d - 1) * (-Real.log c)) := by
            rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d),
              abs_of_nonneg (pow_nonneg hc0.le _), abs_of_nonneg (sq_nonneg _),
              mul_assoc 2, abs_mul, abs_mul, abs_of_nonneg zero_le_two,
              abs_of_nonneg (pow_nonneg hc0.le _), abs_of_nonpos hlog_neg]
        _ ≤ (d : ℝ) * (c * (Real.log c) ^ 2) + 2 * (c * (-Real.log c)) := by
            gcongr; exact neg_nonneg.mpr hlog_neg
        _ ≤ (d : ℝ) * (16 * √c) + 2 * (2 * √c) := by gcongr
        _ = (16 * (d : ℝ) + 4) * √c := by ring
  have hstep : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 →
      |h b - h a| ≤ (16 * (d : ℝ) + 4) * √(a + b) * (b - a) := by
    intro a b ha hab hb
    obtain ⟨c, hc, hch⟩ := exists_hasDerivAt_eq_slope h h' hab hh_cont.continuousOn
      fun t ht ↦ hh_deriv t ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hdiff : h b - h a = h' c * (b - a) := by rw [hch, div_mul_cancel₀ _ hba]
    have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha hc.1, lt_of_lt_of_le hc.2 hb⟩
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    calc |h' c| * (b - a)
        ≤ ((16 * (d : ℝ) + 4) * √c) * (b - a) :=
          mul_le_mul_of_nonneg_right (hh'_bound c hc_mem) (sub_pos.mpr hab).le
      _ ≤ ((16 * (d : ℝ) + 4) * √(a + b)) * (b - a) := by
          gcongr; linarith [hc.2]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_of_pos (sub_pos.mpr hxy)]
    exact hstep hx0 hxy hy1
  · simp
  · rw [abs_sub_comm, abs_sub_comm y x, abs_of_pos (sub_pos.mpr hyx), add_comm x y]
    exact hstep hy0 hyx hx1

/-- Summability of `p_k ^ d * (log p_k) ^ r` for `d ≥ 2`, `r ≤ 2`. -/
private lemma summable_prob_pow_log_pow {α : Type*} (p : PMF α) {d r : ℕ}
    (hd : 2 ≤ d) (hr : r ≤ 2) :
    Summable (fun k ↦ (prob p k) ^ d * (Real.log (prob p k)) ^ r) := by
  refine Summable.of_norm_bounded ((summable_prob p).mul_left (16 * (d : ℝ) + 4)) fun k ↦ ?_
  have h := abs_pow_log_pow_sub_le hd hr le_rfl zero_le_one (prob_nonneg p k) (prob_le_one p k)
  simp only [zero_pow (show d ≠ 0 by omega), zero_mul, sub_zero, zero_add,
    abs_of_nonneg (prob_nonneg p k)] at h
  rw [Real.norm_eq_abs]
  calc |(prob p k) ^ d * (Real.log (prob p k)) ^ r|
      ≤ (16 * (d : ℝ) + 4) * √(prob p k) * prob p k := h
    _ ≤ (16 * (d : ℝ) + 4) * 1 * prob p k := by
        gcongr
        · exact prob_nonneg p k
        · exact Real.sqrt_le_one.mpr (prob_le_one p k)
    _ = (16 * (d : ℝ) + 4) * prob p k := by ring

/-- Unified consistency in probability for `∑' k, p̂_k ^ d * (log p̂_k) ^ r` (`d ≥ 2`, `r ≤ 2`). -/
private lemma tendsto_inProb_tsum_pow_log_pow {α Ω : Type*}
    [Countable α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (p : PMF α) {Z : ℕ → Ω → α}
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P)
    {d r : ℕ} (hd : 2 ≤ d) (hr : r ≤ 2) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |(∑' k, (empProb Z n ω k) ^ d * (Real.log (empProb Z n ω k)) ^ r) -
        ∑' k, (prob p k) ^ d * (Real.log (prob p k)) ^ r|}) atTop (𝓝 0) := by
  intro ε hε
  set C : ℝ := 16 * (d : ℝ) + 4
  have hC_pos : 0 < C := by positivity
  set δ : ℝ := ε / (2 * C)
  have hδ_pos : 0 < δ := by positivity
  have hbound : ∀ n, 0 < n → ∀ ω,
      |(∑' k, (empProb Z n ω k) ^ d * (Real.log (empProb Z n ω k)) ^ r) -
        ∑' k, (prob p k) ^ d * (Real.log (prob p k)) ^ r| ≤
      (C / (2 * δ)) * (∑' k, (empProb Z n ω k - prob p k) ^ 2) + ε / 2 := fun n hn ω ↦ by
    have h1 : Summable (fun k ↦ (empProb Z n ω k) ^ d * (Real.log (empProb Z n ω k)) ^ r) :=
      summable_of_ne_finset_zero (s := empSupport Z n ω) fun k hk ↦ by
        rw [empProb_eq_zero_of_notMem Z n ω hk, zero_pow (by omega), zero_mul]
    have h2 : Summable (fun k ↦ (prob p k) ^ d * (Real.log (prob p k)) ^ r) :=
      summable_prob_pow_log_pow p hd hr
    have hemp : Summable (fun k ↦ empProb Z n ω k) :=
      summable_of_ne_finset_zero (s := empSupport Z n ω) fun k hk ↦
        empProb_eq_zero_of_notMem Z n ω hk
    have hdom1 : Summable (fun k ↦ (C * δ / 2) * (prob p k + empProb Z n ω k)) :=
      ((summable_prob p).add hemp).mul_left _
    have hdom2 : Summable (fun k ↦ (C / (2 * δ)) * (empProb Z n ω k - prob p k) ^ 2) :=
      (summable_empProb_sub_sq p Z hn ω).mul_left _
    have hpt : ∀ k, |(empProb Z n ω k) ^ d * (Real.log (empProb Z n ω k)) ^ r -
        (prob p k) ^ d * (Real.log (prob p k)) ^ r| ≤
        (C * δ / 2) * (prob p k + empProb Z n ω k) +
          (C / (2 * δ)) * (empProb Z n ω k - prob p k) ^ 2 := fun k ↦ by
      have hlip := abs_pow_log_pow_sub_le hd hr (prob_nonneg p k) (prob_le_one p k)
        (empProb_nonneg Z n ω k) (empProb_le_one Z n ω k)
      have hsum_nn : 0 ≤ prob p k + empProb Z n ω k :=
        add_nonneg (prob_nonneg p k) (empProb_nonneg Z n ω k)
      have hamgm : √(prob p k + empProb Z n ω k) * |empProb Z n ω k - prob p k| ≤
          (δ / 2) * (prob p k + empProb Z n ω k) +
            (1 / (2 * δ)) * (empProb Z n ω k - prob p k) ^ 2 := by
        have hsq := sq_nonneg (δ * √(prob p k + empProb Z n ω k) - |empProb Z n ω k - prob p k|)
        have hsqrt2 : (√(prob p k + empProb Z n ω k)) ^ 2 = prob p k + empProb Z n ω k :=
          Real.sq_sqrt hsum_nn
        have h1 : 2 * δ * (√(prob p k + empProb Z n ω k) * |empProb Z n ω k - prob p k|) ≤
            δ ^ 2 * (prob p k + empProb Z n ω k) + (empProb Z n ω k - prob p k) ^ 2 := by
          nlinarith [hsq, hsqrt2, sq_abs (empProb Z n ω k - prob p k)]
        calc √(prob p k + empProb Z n ω k) * |empProb Z n ω k - prob p k|
            ≤ (δ ^ 2 * (prob p k + empProb Z n ω k) + (empProb Z n ω k - prob p k) ^ 2) /
                (2 * δ) := (le_div_iff₀' (by positivity)).mpr h1
          _ = (δ / 2) * (prob p k + empProb Z n ω k) +
                (1 / (2 * δ)) * (empProb Z n ω k - prob p k) ^ 2 := by
              field_simp [hδ_pos.ne']
      calc |(empProb Z n ω k) ^ d * (Real.log (empProb Z n ω k)) ^ r -
              (prob p k) ^ d * (Real.log (prob p k)) ^ r|
          ≤ C * (√(prob p k + empProb Z n ω k) * |empProb Z n ω k - prob p k|) := by
            simpa [C, mul_assoc] using hlip
        _ ≤ C * ((δ / 2) * (prob p k + empProb Z n ω k) +
              (1 / (2 * δ)) * (empProb Z n ω k - prob p k) ^ 2) :=
            mul_le_mul_of_nonneg_left hamgm hC_pos.le
        _ = (C * δ / 2) * (prob p k + empProb Z n ω k) +
              (C / (2 * δ)) * (empProb Z n ω k - prob p k) ^ 2 := by ring
    have hnorm : Summable (fun k ↦ |(empProb Z n ω k) ^ d * (Real.log (empProb Z n ω k)) ^ r -
        (prob p k) ^ d * (Real.log (prob p k)) ^ r|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt (hdom1.add hdom2)
    have hnorm' : Summable (fun k ↦ ‖(empProb Z n ω k) ^ d * (Real.log (empProb Z n ω k)) ^ r -
        (prob p k) ^ d * (Real.log (prob p k)) ^ r‖) := by
      simpa only [Real.norm_eq_abs] using hnorm
    rw [← h1.tsum_sub h2]
    calc |∑' k, ((empProb Z n ω k) ^ d * (Real.log (empProb Z n ω k)) ^ r -
            (prob p k) ^ d * (Real.log (prob p k)) ^ r)|
        ≤ ∑' k, |(empProb Z n ω k) ^ d * (Real.log (empProb Z n ω k)) ^ r -
            (prob p k) ^ d * (Real.log (prob p k)) ^ r| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm'
      _ ≤ ∑' k, ((C * δ / 2) * (prob p k + empProb Z n ω k) +
            (C / (2 * δ)) * (empProb Z n ω k - prob p k) ^ 2) :=
          hnorm.tsum_le_tsum hpt (hdom1.add hdom2)
      _ = (C * δ / 2) * (1 + 1) +
            (C / (2 * δ)) * ∑' k, (empProb Z n ω k - prob p k) ^ 2 := by
          rw [hdom1.tsum_add hdom2, tsum_mul_left, tsum_mul_left,
            (summable_prob p).tsum_add hemp, tsum_prob p, tsum_empProb Z hn ω]
      _ = (C / (2 * δ)) * (∑' k, (empProb Z n ω k - prob p k) ^ 2) + ε / 2 := by
          dsimp [δ]; field_simp [hC_pos.ne']; ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ (C / (δ * ε)) / (n : ℝ)) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hsub : {ω | ε ≤ |(∑' k, (empProb Z n ω k) ^ d * (Real.log (empProb Z n ω k)) ^ r) -
        ∑' k, (prob p k) ^ d * (Real.log (prob p k)) ^ r|} ⊆
      {ω | ε / 2 ≤ (C / (2 * δ)) * ∑' k, (empProb Z n ω k - prob p k) ^ 2} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith [hbound n hn ω]
  have hint : Integrable (fun ω ↦ (C / (2 * δ)) * ∑' k, (empProb Z n ω k - prob p k) ^ 2) P :=
    (integrable_tsum_sq_empProb_sub p (fun i ↦ (hlaw i).aemeasurable) hn).const_mul _
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω ↦ mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _))
    hint (ε / 2)
  rw [integral_const_mul] at hmk
  have hQ := integral_tsum_sq_empProb_sub_le hindep hlaw hn
  have hle1 : (ε / 2) * P.real {ω | ε ≤
      |(∑' k, (empProb Z n ω k) ^ d * (Real.log (empProb Z n ω k)) ^ r) -
        ∑' k, (prob p k) ^ d * (Real.log (prob p k)) ^ r|} ≤
      (C / (2 * δ)) * (1 / (n : ℝ)) :=
    calc _ ≤ (ε / 2) * P.real {ω | ε / 2 ≤
              (C / (2 * δ)) * ∑' k, (empProb Z n ω k - prob p k) ^ 2} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) (half_pos hε).le
      _ ≤ (C / (2 * δ)) * ∫ ω, ∑' k, (empProb Z n ω k - prob p k) ^ 2 ∂P := hmk
      _ ≤ (C / (2 * δ)) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hQ (by positivity)
  calc P.real _ ≤ ((C / (2 * δ)) * (1 / (n : ℝ))) / (ε / 2) := (le_div_iff₀' (half_pos hε)).mpr hle1
    _ = C / (δ * ε) / (n : ℝ) := by ring

/-- Continuous mapping in probability for a finite tuple of real sequences. -/
private lemma tendsto_inProb_comp_continuousAt {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → ℕ → Ω → ℝ} {c : ι → ℝ}
    {φ : (ι → ℝ) → ℝ} (hφ : ContinuousAt φ c)
    (hX : ∀ j, ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |X j n ω - c j|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |φ (fun j ↦ X j n ω) - φ c|}) atTop (𝓝 0) := by
  have := Fintype.ofFinite ι
  intro ε hε
  rw [Metric.continuousAt_iff] at hφ
  obtain ⟨δ, hδ, hφδ⟩ := hφ ε hε
  have hsum : Tendsto (fun n ↦ ∑ j : ι, P.real {ω | δ ≤ |X j n ω - c j|}) atTop (𝓝 0) := by
    classical
    suffices ∀ s : Finset ι,
        Tendsto (fun n ↦ ∑ j ∈ s, P.real {ω | δ ≤ |X j n ω - c j|}) atTop (𝓝 0) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hX a δ hδ).add ih
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  have hsub : {ω | ε ≤ |φ (fun j ↦ X j n ω) - φ c|} ⊆
      ⋃ j ∈ (Finset.univ : Finset ι), {ω | δ ≤ |X j n ω - c j|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and] at hω ⊢
    by_contra hall
    push Not at hall
    have hdist : dist (fun j ↦ X j n ω) c < δ := by
      rw [dist_pi_lt_iff hδ]
      intro j
      simpa only [Real.dist_eq] using hall j
    have hlt := hφδ hdist
    rw [Real.dist_eq] at hlt
    linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)

/-- Algebraic expansion of `gseVar` into `∑' k, p_k ^ d * (log p_k) ^ r`. -/
private lemma gseVar_expand {α : Type*} (p : PMF α) {m : ℕ} (hm : 2 ≤ m) :
    let S := collisionSum p m
    let c := gse p m - Real.log S
    gseVar p m = ((m : ℝ) ^ 2 / S ^ 2) *
      ((m : ℝ) ^ 2 * (∑' k, (prob p k) ^ (2 * m - 1) * (Real.log (prob p k)) ^ 2) +
        2 * (m : ℝ) * c * (∑' k, (prob p k) ^ (2 * m - 1) * Real.log (prob p k)) +
        c ^ 2 * (∑' k, (prob p k) ^ (2 * m - 1))) := by
  intro S c
  have hm1 : 1 ≤ m := by omega
  have hS : 0 < S := collisionSum_pos p hm1
  have h0 := summable_prob_pow_log_pow p (d := 2 * m - 1) (r := 0) (by omega) (by omega)
  have h1 := summable_prob_pow_log_pow p (d := 2 * m - 1) (r := 1) (by omega) (by omega)
  have h2 := summable_prob_pow_log_pow p (d := 2 * m - 1) (r := 2) (by omega) (by omega)
  simp only [pow_zero, mul_one, pow_one] at h0 h1
  have hterm : ∀ k, ((m : ℝ) ^ 2 / prob p k) *
      (cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m) ^ 2 =
      ((m : ℝ) ^ 2 / S ^ 2) *
        ((m : ℝ) ^ 2 * ((prob p k) ^ (2 * m - 1) * (Real.log (prob p k)) ^ 2) +
          2 * (m : ℝ) * c * ((prob p k) ^ (2 * m - 1) * Real.log (prob p k)) +
          c ^ 2 * (prob p k) ^ (2 * m - 1)) := fun k ↦ by
    rcases eq_or_lt_of_le (prob_nonneg p k) with hk0 | hkpos
    · simp [← hk0, show 2 * m - 1 ≠ 0 by omega]
    · have hpow : (prob p k) ^ (2 * m - 1) * prob p k = ((prob p k) ^ m) ^ 2 := by
        rw [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega, pow_mul']
      have hlog : Real.log (cdotcProb p m k) + gse p m = (m : ℝ) * Real.log (prob p k) + c := by
        rw [cdotcProb_def, Real.log_div (pow_pos hkpos m).ne' hS.ne', Real.log_pow]
        dsimp [c]; ring
      rw [show cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m =
        cdotcProb p m k * (Real.log (cdotcProb p m k) + gse p m) by ring, hlog, cdotcProb_def,
        show collisionSum p m = S from rfl]
      field_simp [hkpos.ne', hS.ne']
      rw [← hpow]
      ring
  rw [gseVar_def]
  simp_rw [hterm]
  rw [tsum_mul_left, ((h2.mul_left _).add (h1.mul_left _)).tsum_add (h0.mul_left _),
    (h2.mul_left _).tsum_add (h1.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left]

private lemma pluginGseVar_expand {α Ω : Type*} [DecidableEq α]
    (Z : ℕ → Ω → α) {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (ω : Ω) :
    let S := empCollisionSum Z m n ω
    let c := pluginGse Z m n ω - Real.log S
    pluginGseVar Z m n ω = ((m : ℝ) ^ 2 / S ^ 2) *
      ((m : ℝ) ^ 2 *
          (∑' k, (empProb Z n ω k) ^ (2 * m - 1) * (Real.log (empProb Z n ω k)) ^ 2) +
        2 * (m : ℝ) * c *
          (∑' k, (empProb Z n ω k) ^ (2 * m - 1) * Real.log (empProb Z n ω k)) +
        c ^ 2 * (∑' k, (empProb Z n ω k) ^ (2 * m - 1))) := by
  intro S c
  have hS : 0 < S := empCollisionSum_pos Z (by omega) hn ω
  have hfin : ∀ (f : ℝ → ℝ), f 0 = 0 → Summable (fun k ↦ f (empProb Z n ω k)) := fun f hf0 ↦
    summable_of_ne_finset_zero (s := empSupport Z n ω) fun k hk ↦ by
      rw [empProb_eq_zero_of_notMem Z n ω hk, hf0]
  have h0 := hfin (fun x ↦ x ^ (2 * m - 1)) (zero_pow (by omega))
  have h1 := hfin (fun x ↦ x ^ (2 * m - 1) * Real.log x) (by rw [zero_pow (by omega), zero_mul])
  have h2 := hfin (fun x ↦ x ^ (2 * m - 1) * (Real.log x) ^ 2)
    (by rw [zero_pow (by omega), zero_mul])
  have hterm : ∀ k, ((m : ℝ) ^ 2 / empProb Z n ω k) *
      (empCdotcProb Z m n ω k * Real.log (empCdotcProb Z m n ω k) +
        empCdotcProb Z m n ω k * pluginGse Z m n ω) ^ 2 =
      ((m : ℝ) ^ 2 / S ^ 2) *
        ((m : ℝ) ^ 2 * ((empProb Z n ω k) ^ (2 * m - 1) * (Real.log (empProb Z n ω k)) ^ 2) +
          2 * (m : ℝ) * c * ((empProb Z n ω k) ^ (2 * m - 1) * Real.log (empProb Z n ω k)) +
          c ^ 2 * (empProb Z n ω k) ^ (2 * m - 1)) := fun k ↦ by
    rcases eq_or_lt_of_le (empProb_nonneg Z n ω k) with hk0 | hkpos
    · simp [← hk0, show 2 * m - 1 ≠ 0 by omega]
    · have hpow : (empProb Z n ω k) ^ (2 * m - 1) * empProb Z n ω k =
          ((empProb Z n ω k) ^ m) ^ 2 := by
        rw [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega, pow_mul']
      have hlog : Real.log (empCdotcProb Z m n ω k) + pluginGse Z m n ω =
          (m : ℝ) * Real.log (empProb Z n ω k) + c := by
        rw [empCdotcProb_def, Real.log_div (pow_pos hkpos m).ne' hS.ne', Real.log_pow]
        dsimp [c]; ring
      rw [show empCdotcProb Z m n ω k * Real.log (empCdotcProb Z m n ω k) +
        empCdotcProb Z m n ω k * pluginGse Z m n ω =
        empCdotcProb Z m n ω k * (Real.log (empCdotcProb Z m n ω k) + pluginGse Z m n ω) by ring,
        hlog, empCdotcProb_def, show empCollisionSum Z m n ω = S from rfl]
      field_simp [hkpos.ne', hS.ne']
      rw [← hpow]
      ring
  rw [pluginGseVar_def]
  simp_rw [hterm]
  rw [tsum_mul_left, ((h2.mul_left _).add (h1.mul_left _)).tsum_add (h0.mul_left _),
    (h2.mul_left _).tsum_add (h1.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left]

private lemma paperGseVar_expand {α : Type*} (p : PMF α) {m : ℕ} (hm : 2 ≤ m) :
    let S := collisionSum p m
    let c := gse p m - Real.log S
    paperGseVar p m = ((m : ℝ) ^ 4 / S ^ 2) *
      ((m : ℝ) ^ 2 * (∑' k, (prob p k) ^ (2 * m - 2) * (Real.log (prob p k)) ^ 2) +
        2 * (m : ℝ) * c * (∑' k, (prob p k) ^ (2 * m - 2) * Real.log (prob p k)) +
        c ^ 2 * (∑' k, (prob p k) ^ (2 * m - 2))) := by
  intro S c
  have hS : 0 < S := collisionSum_pos p (by omega)
  have h0 := summable_prob_pow_log_pow p (d := 2 * m - 2) (r := 0) (by omega) (by omega)
  have h1 := summable_prob_pow_log_pow p (d := 2 * m - 2) (r := 1) (by omega) (by omega)
  have h2 := summable_prob_pow_log_pow p (d := 2 * m - 2) (r := 2) (by omega) (by omega)
  simp only [pow_zero, mul_one, pow_one] at h0 h1
  have hterm : ∀ k, (((m : ℝ) ^ 2 / prob p k) *
      (cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m)) ^ 2 =
      ((m : ℝ) ^ 4 / S ^ 2) *
        ((m : ℝ) ^ 2 * ((prob p k) ^ (2 * m - 2) * (Real.log (prob p k)) ^ 2) +
          2 * (m : ℝ) * c * ((prob p k) ^ (2 * m - 2) * Real.log (prob p k)) +
          c ^ 2 * (prob p k) ^ (2 * m - 2)) := fun k ↦ by
    rcases eq_or_lt_of_le (prob_nonneg p k) with hk0 | hkpos
    · simp [← hk0, show 2 * m - 2 ≠ 0 by omega]
    · have hpow : (prob p k) ^ (2 * m - 2) * (prob p k) ^ 2 = ((prob p k) ^ m) ^ 2 := by
        rw [← pow_add, show 2 * m - 2 + 2 = 2 * m by omega, pow_mul']
      have hlog : Real.log (cdotcProb p m k) + gse p m = (m : ℝ) * Real.log (prob p k) + c := by
        rw [cdotcProb_def, Real.log_div (pow_pos hkpos m).ne' hS.ne', Real.log_pow]
        dsimp [c]; ring
      rw [show cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m =
        cdotcProb p m k * (Real.log (cdotcProb p m k) + gse p m) by ring, hlog, cdotcProb_def,
        show collisionSum p m = S from rfl]
      field_simp [hkpos.ne', hS.ne']
      rw [← hpow]
      ring
  rw [paperGseVar_def]
  simp_rw [hterm]
  rw [tsum_mul_left, ((h2.mul_left _).add (h1.mul_left _)).tsum_add (h0.mul_left _),
    (h2.mul_left _).tsum_add (h1.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left]

private lemma paperPluginGseVar_expand {α Ω : Type*} [DecidableEq α]
    (Z : ℕ → Ω → α) {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (ω : Ω) :
    let S := empCollisionSum Z m n ω
    let c := pluginGse Z m n ω - Real.log S
    paperPluginGseVar Z m n ω = ((m : ℝ) ^ 4 / S ^ 2) *
      ((m : ℝ) ^ 2 *
          (∑' k, (empProb Z n ω k) ^ (2 * m - 2) * (Real.log (empProb Z n ω k)) ^ 2) +
        2 * (m : ℝ) * c *
          (∑' k, (empProb Z n ω k) ^ (2 * m - 2) * Real.log (empProb Z n ω k)) +
        c ^ 2 * (∑' k, (empProb Z n ω k) ^ (2 * m - 2))) := by
  intro S c
  have hS : 0 < S := empCollisionSum_pos Z (by omega) hn ω
  have hfin : ∀ (f : ℝ → ℝ), f 0 = 0 → Summable (fun k ↦ f (empProb Z n ω k)) := fun f hf0 ↦
    summable_of_ne_finset_zero (s := empSupport Z n ω) fun k hk ↦ by
      rw [empProb_eq_zero_of_notMem Z n ω hk, hf0]
  have h0 := hfin (fun x ↦ x ^ (2 * m - 2)) (zero_pow (by omega))
  have h1 := hfin (fun x ↦ x ^ (2 * m - 2) * Real.log x) (by rw [zero_pow (by omega), zero_mul])
  have h2 := hfin (fun x ↦ x ^ (2 * m - 2) * (Real.log x) ^ 2)
    (by rw [zero_pow (by omega), zero_mul])
  have hterm : ∀ k, (((m : ℝ) ^ 2 / empProb Z n ω k) *
      (empCdotcProb Z m n ω k * Real.log (empCdotcProb Z m n ω k) +
        empCdotcProb Z m n ω k * pluginGse Z m n ω)) ^ 2 =
      ((m : ℝ) ^ 4 / S ^ 2) *
        ((m : ℝ) ^ 2 * ((empProb Z n ω k) ^ (2 * m - 2) * (Real.log (empProb Z n ω k)) ^ 2) +
          2 * (m : ℝ) * c * ((empProb Z n ω k) ^ (2 * m - 2) * Real.log (empProb Z n ω k)) +
          c ^ 2 * (empProb Z n ω k) ^ (2 * m - 2)) := fun k ↦ by
    rcases eq_or_lt_of_le (empProb_nonneg Z n ω k) with hk0 | hkpos
    · simp [← hk0, show 2 * m - 2 ≠ 0 by omega]
    · have hpow : (empProb Z n ω k) ^ (2 * m - 2) * (empProb Z n ω k) ^ 2 =
          ((empProb Z n ω k) ^ m) ^ 2 := by
        rw [← pow_add, show 2 * m - 2 + 2 = 2 * m by omega, pow_mul']
      have hlog : Real.log (empCdotcProb Z m n ω k) + pluginGse Z m n ω =
          (m : ℝ) * Real.log (empProb Z n ω k) + c := by
        rw [empCdotcProb_def, Real.log_div (pow_pos hkpos m).ne' hS.ne', Real.log_pow]
        dsimp [c]; ring
      rw [show empCdotcProb Z m n ω k * Real.log (empCdotcProb Z m n ω k) +
        empCdotcProb Z m n ω k * pluginGse Z m n ω =
        empCdotcProb Z m n ω k * (Real.log (empCdotcProb Z m n ω k) + pluginGse Z m n ω) by ring,
        hlog, empCdotcProb_def, show empCollisionSum Z m n ω = S from rfl]
      field_simp [hkpos.ne', hS.ne']
      rw [← hpow]
      ring
  rw [paperPluginGseVar_def]
  simp_rw [hterm]
  rw [tsum_mul_left, ((h2.mul_left _).add (h1.mul_left _)).tsum_add (h0.mul_left _),
    (h2.mul_left _).tsum_add (h1.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left]

/-- **Lemma 4 (repaired)**: weak consistency of the repaired plug-in variance estimator
`pluginGseVar Z m n →ᵖ gseVar p m` for any discrete distribution `p` and `m ≥ 2`. -/
theorem lemma_sigmahat_repaired {α Ω : Type*}
    [Countable α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (p : PMF α) {m : ℕ} (hm : 2 ≤ m) {Z : ℕ → Ω → α}
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |pluginGseVar Z m n ω - gseVar p m|})
      atTop (𝓝 0) := by
  let X : Fin 5 → ℕ → Ω → ℝ := fun j n ω ↦
    match j with
    | 0 => empCollisionSum Z m n ω
    | 1 => ∑' k, (empProb Z n ω k) ^ m * Real.log (empProb Z n ω k)
    | 2 => ∑' k, (empProb Z n ω k) ^ (2 * m - 1)
    | 3 => ∑' k, (empProb Z n ω k) ^ (2 * m - 1) * Real.log (empProb Z n ω k)
    | 4 => ∑' k, (empProb Z n ω k) ^ (2 * m - 1) * (Real.log (empProb Z n ω k)) ^ 2
  let c : Fin 5 → ℝ := fun j ↦
    match j with
    | 0 => collisionSum p m
    | 1 => ∑' k, (prob p k) ^ m * Real.log (prob p k)
    | 2 => ∑' k, (prob p k) ^ (2 * m - 1)
    | 3 => ∑' k, (prob p k) ^ (2 * m - 1) * Real.log (prob p k)
    | 4 => ∑' k, (prob p k) ^ (2 * m - 1) * (Real.log (prob p k)) ^ 2
  let φ : (Fin 5 → ℝ) → ℝ := fun v ↦
    let c0 := -((m : ℝ) / v 0) * v 1
    ((m : ℝ) ^ 2 / (v 0) ^ 2) * ((m : ℝ) ^ 2 * v 4 + 2 * (m : ℝ) * c0 * v 3 + c0 ^ 2 * v 2)
  have hS_ne : c 0 ≠ 0 := (collisionSum_pos p (by omega)).ne'
  have hφ_cont : ContinuousAt φ c := by
    have hv : ∀ i : Fin 5, ContinuousAt (fun v : Fin 5 → ℝ ↦ v i) c :=
      fun i ↦ (continuous_apply i).continuousAt
    have hc0 : ContinuousAt (fun v : Fin 5 → ℝ ↦ -((m : ℝ) / v 0) * v 1) c :=
      ((continuousAt_const.div (hv 0) hS_ne).neg).mul (hv 1)
    have hpre : ContinuousAt (fun v : Fin 5 → ℝ ↦ (m : ℝ) ^ 2 / (v 0) ^ 2) c :=
      continuousAt_const.div ((hv 0).pow 2) (pow_ne_zero 2 hS_ne)
    exact hpre.mul (((continuousAt_const.mul (hv 4)).add
      (((continuousAt_const.mul hc0).mul (hv 3)))).add ((hc0.pow 2).mul (hv 2)))
  have hX_conv : ∀ j : Fin 5, ∀ ε > 0,
      Tendsto (fun n ↦ P.real {ω | ε ≤ |X j n ω - c j|}) atTop (𝓝 0) := fun j ↦ by
    fin_cases j
    · simpa [X, c, empCollisionSum_def, collisionSum_def] using
        tendsto_inProb_tsum_pow_log_pow p hindep hlaw (d := m) (r := 0) hm (by omega)
    · simpa [X, c] using
        tendsto_inProb_tsum_pow_log_pow p hindep hlaw (d := m) (r := 1) hm (by omega)
    · simpa [X, c] using
        tendsto_inProb_tsum_pow_log_pow p hindep hlaw (d := 2 * m - 1) (r := 0)
          (by omega) (by omega)
    · simpa [X, c] using
        tendsto_inProb_tsum_pow_log_pow p hindep hlaw (d := 2 * m - 1) (r := 1)
          (by omega) (by omega)
    · simpa [X, c] using
        tendsto_inProb_tsum_pow_log_pow p hindep hlaw (d := 2 * m - 1) (r := 2)
          (by omega) (by omega)
  have hφc : φ c = gseVar p m := by
    rw [gseVar_expand p hm, gse_eq_log_collisionSum_sub p hm]
    dsimp [φ, c]; ring
  intro ε hε
  refine (tendsto_inProb_comp_continuousAt hφ_cont hX_conv ε hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1; ext ω
  have hφX : φ (fun j ↦ X j n ω) = pluginGseVar Z m n ω := by
    rw [pluginGseVar_expand Z hm hn ω, pluginGse_eq_log_sub Z (by omega) hn ω]
    dsimp [φ, X]; ring
  simp only [Set.mem_ofPred_eq]
  rw [hφX, hφc]

/-- Weak consistency of the paper's literal plug-in variance estimator:
`paperPluginGseVar Z m n →ᵖ paperGseVar p m` for any discrete distribution `p` and `m ≥ 2`. -/
theorem paperPluginGseVar_tendsto_inProb {α Ω : Type*}
    [Countable α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (p : PMF α) {m : ℕ} (hm : 2 ≤ m) {Z : ℕ → Ω → α}
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |paperPluginGseVar Z m n ω - paperGseVar p m|})
      atTop (𝓝 0) := by
  let X : Fin 5 → ℕ → Ω → ℝ := fun j n ω ↦
    match j with
    | 0 => empCollisionSum Z m n ω
    | 1 => ∑' k, (empProb Z n ω k) ^ m * Real.log (empProb Z n ω k)
    | 2 => ∑' k, (empProb Z n ω k) ^ (2 * m - 2)
    | 3 => ∑' k, (empProb Z n ω k) ^ (2 * m - 2) * Real.log (empProb Z n ω k)
    | 4 => ∑' k, (empProb Z n ω k) ^ (2 * m - 2) * (Real.log (empProb Z n ω k)) ^ 2
  let c : Fin 5 → ℝ := fun j ↦
    match j with
    | 0 => collisionSum p m
    | 1 => ∑' k, (prob p k) ^ m * Real.log (prob p k)
    | 2 => ∑' k, (prob p k) ^ (2 * m - 2)
    | 3 => ∑' k, (prob p k) ^ (2 * m - 2) * Real.log (prob p k)
    | 4 => ∑' k, (prob p k) ^ (2 * m - 2) * (Real.log (prob p k)) ^ 2
  let φ : (Fin 5 → ℝ) → ℝ := fun v ↦
    let c0 := -((m : ℝ) / v 0) * v 1
    ((m : ℝ) ^ 4 / (v 0) ^ 2) * ((m : ℝ) ^ 2 * v 4 + 2 * (m : ℝ) * c0 * v 3 + c0 ^ 2 * v 2)
  have hS_ne : c 0 ≠ 0 := (collisionSum_pos p (by omega)).ne'
  have hφ_cont : ContinuousAt φ c := by
    have hv : ∀ i : Fin 5, ContinuousAt (fun v : Fin 5 → ℝ ↦ v i) c :=
      fun i ↦ (continuous_apply i).continuousAt
    have hc0 : ContinuousAt (fun v : Fin 5 → ℝ ↦ -((m : ℝ) / v 0) * v 1) c :=
      ((continuousAt_const.div (hv 0) hS_ne).neg).mul (hv 1)
    have hpre : ContinuousAt (fun v : Fin 5 → ℝ ↦ (m : ℝ) ^ 4 / (v 0) ^ 2) c :=
      continuousAt_const.div ((hv 0).pow 2) (pow_ne_zero 2 hS_ne)
    exact hpre.mul (((continuousAt_const.mul (hv 4)).add
      (((continuousAt_const.mul hc0).mul (hv 3)))).add ((hc0.pow 2).mul (hv 2)))
  have hX_conv : ∀ j : Fin 5, ∀ ε > 0,
      Tendsto (fun n ↦ P.real {ω | ε ≤ |X j n ω - c j|}) atTop (𝓝 0) := fun j ↦ by
    fin_cases j
    · simpa [X, c, empCollisionSum_def, collisionSum_def] using
        tendsto_inProb_tsum_pow_log_pow p hindep hlaw (d := m) (r := 0) hm (by omega)
    · simpa [X, c] using
        tendsto_inProb_tsum_pow_log_pow p hindep hlaw (d := m) (r := 1) hm (by omega)
    · simpa [X, c] using
        tendsto_inProb_tsum_pow_log_pow p hindep hlaw (d := 2 * m - 2) (r := 0)
          (by omega) (by omega)
    · simpa [X, c] using
        tendsto_inProb_tsum_pow_log_pow p hindep hlaw (d := 2 * m - 2) (r := 1)
          (by omega) (by omega)
    · simpa [X, c] using
        tendsto_inProb_tsum_pow_log_pow p hindep hlaw (d := 2 * m - 2) (r := 2)
          (by omega) (by omega)
  have hφc : φ c = paperGseVar p m := by
    rw [paperGseVar_expand p hm, gse_eq_log_collisionSum_sub p hm]
    dsimp [φ, c]; ring
  intro ε hε
  refine (tendsto_inProb_comp_continuousAt hφ_cont hX_conv ε hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1; ext ω
  have hφX : φ (fun j ↦ X j n ω) = paperPluginGseVar Z m n ω := by
    rw [paperPluginGseVar_expand Z hm hn ω, pluginGse_eq_log_sub Z (by omega) hn ω]
    dsimp [φ, X]; ring
  simp only [Set.mem_ofPred_eq]
  rw [hφX, hφc]

/-- Continuous mapping in probability for `Real.sqrt`: if `V n →ᵖ v`, then `√(V n) →ᵖ √v`. -/
lemma tendsto_inProb_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ} {v : ℝ}
    (hV : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |V n ω - v|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |√(V n ω) - √v|}) atTop (𝓝 0) := fun ε hε ↦ by
  have hcont : ContinuousAt (fun x : Fin 1 → ℝ ↦ √(x 0)) (fun _ ↦ v) :=
    (Real.continuous_sqrt.comp (continuous_apply 0)).continuousAt
  simpa using tendsto_inProb_comp_continuousAt (X := fun _ ↦ V) (c := fun _ ↦ v) hcont
    (fun _ ↦ hV) ε hε

/-- **Studentized asymptotic normality (general countable alphabet, repaired)**: whenever
`0 < gseVar p m` and `m ≥ 2`, `√n * ((Ĥ_m - H_m) / √(σ̂_m²)) →ᵈ N(0, 1)`. -/
theorem cor_gse_plugin_general {α Ω Ω' : Type*}
    [Countable α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (p : PMF α) {m : ℕ} (hm : 2 ≤ m) (hpos : 0 < gseVar p m) {Z : ℕ → Ω → α} {W : Ω' → ℝ}
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P)
    (hW : HasLaw W (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * ((pluginGse Z m n ω - gse p m) / √(pluginGseVar Z m n ω)))
      atTop W (fun _ ↦ P) P' := by
  set c : ℝ := √(gseVar p m)
  have hc : 0 < c := Real.sqrt_pos.mpr hpos
  have hcsq : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) = (gseVar p m).toNNReal := by
    ext; simp [c, Real.sq_sqrt hpos.le, Real.coe_toNNReal _ hpos.le]
  let μ : Measure ℝ := gaussianReal 0 (gseVar p m).toNNReal
  have hZ_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩) μ := by
    rw [hcsq]; exact ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := thm_gse_plugin_general p hm hindep hlaw
    (W := (id : ℝ → ℝ)) (P' := μ) ⟨aemeasurable_id, Measure.map_id⟩
  have hstd := ProbabilityTheory.tendstoInDistribution_div_gaussianReal_std hc hclt hZ_law hW
    (fun n ↦ Real.continuous_sqrt.measurable.comp_aemeasurable
      (aemeasurable_pluginGseVar (fun i ↦ (hlaw i).aemeasurable) m n))
    (tendsto_inProb_sqrt (lemma_sigmahat_repaired p hm hindep hlaw))
  simpa only [Function.comp_apply, mul_div_assoc] using hstd

/-- **Corollary 1 (`cor-GSEplug-in`, `asymptoticGSE.tex:221-230`, repaired variance)**:
on a countably infinite alphabet `ℕ`, for any `p : PMF ℕ` with infinite support and `m ≥ 2`,
`√n * ((Ĥ_m - H_m) / √(σ̂_m²)) →ᵈ N(0, 1)`. -/
theorem cor_gse_plugin_repaired {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (p : PMF ℕ) (hinf : p.support.Infinite) {m : ℕ} (hm : 2 ≤ m) {Z : ℕ → Ω → ℕ} {W : Ω' → ℝ}
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P)
    (hW : HasLaw W (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * ((pluginGse Z m n ω - gse p m) / √(pluginGseVar Z m n ω)))
      atTop W (fun _ ↦ P) P' :=
  cor_gse_plugin_general p hm (gseVar_pos_of_infinite_support p hm hinf) hindep hlaw hW

/-- **Corollary 2 (`cor-GSEplug-in-finite`, `asymptoticGSE.tex:232-242`, repaired)**:
on a finite alphabet `Fin K`, for any `p : PMF (Fin K)` that is non-uniform on its support and
any `m ≥ 2`, `√n * ((Ĥ_m - H_m) / √(σ̂_m²)) →ᵈ N(0, 1)`. -/
theorem cor_gse_plugin_finite_repaired {K : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (p : PMF (Fin K)) (hnonunif : ∃ j k, 0 < prob p j ∧ 0 < prob p k ∧ prob p j ≠ prob p k)
    {m : ℕ} (hm : 2 ≤ m) {Z : ℕ → Ω → Fin K} {W : Ω' → ℝ}
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P)
    (hW : HasLaw W (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * ((pluginGse Z m n ω - gse p m) / √(pluginGseVar Z m n ω)))
      atTop W (fun _ ↦ P) P' :=
  cor_gse_plugin_general p hm ((gseVar_pos_iff p hm).mpr hnonunif) hindep hlaw hW

end

end Papers.arxiv_2205_01022
