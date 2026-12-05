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
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Variance

/-!
# Direct Linearization and Asymptotic Normality for Plug-in GSE (Theorem 1, Repaired)

This module proves the main asymptotic normality theorem for the plug-in estimator of Generalized
Shannon's Entropy (`arXiv:2205.01022v1`) unconditionally under standard Lean axioms:

- `thm_gse_plugin_general` and `thm_gse_plugin_repaired` establish
  `√n * (Ĥ_m - H_m) →ᵈ N(0, gseVar p m)` for any discrete distribution `p` on a countable
  alphabet and any collision order `m ≥ 2`, with no moment or tail assumptions.
-/

namespace Papers.arxiv_2205_01022

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

public section

/-! ### Part 1: Direct Linearization and Theorem 1 (Repaired) -/

/-- Exact linearization identity for the GSE influence function. -/
private lemma gseInfluence_linear_comb {α : Type*} (p : PMF α) {m : ℕ} (hm : 2 ≤ m) (k : α) :
    ((1 + Real.log (collisionSum p m) - gse p m) / collisionSum p m) *
        ((m : ℝ) * (prob p k) ^ (m - 1)) -
      ((m : ℝ) / collisionSum p m) *
        ((m : ℝ) * (prob p k) ^ (m - 1) * Real.log (prob p k) + (prob p k) ^ (m - 1)) =
      gseInfluence p m k := by
  have hm1 : 1 ≤ m := by omega
  have hS : 0 < collisionSum p m := collisionSum_pos p hm1
  rw [gseInfluence_eq p hm k]
  rcases eq_or_lt_of_le (prob_nonneg p k) with hk0 | hkpos
  · simp [← hk0, show m - 1 ≠ 0 by omega]
  · have hlog : Real.log (cdotcProb p m k) =
        (m : ℝ) * Real.log (prob p k) - Real.log (collisionSum p m) := by
      rw [cdotcProb_def, Real.log_div (pow_pos hkpos m).ne' hS.ne', Real.log_pow]
    rw [hlog]
    field_simp [hS.ne']
    ring

/-- Taylor bound for `Real.log (sHat / s) - (sHat - s) / s`. -/
private lemma abs_log_div_sub_le {s sHat : ℝ} (hs : 0 < s) (hsHat : 0 < sHat) :
    |Real.log (sHat / s) - (sHat - s) / s| ≤ (sHat - s) ^ 2 / (s * sHat) := by
  set u : ℝ := sHat / s
  have hu : 0 < u := div_pos hsHat hs
  have h1 : 1 - u⁻¹ ≤ Real.log u := one_sub_inv_le_log hu
  have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
  have hsub : u - 1 = (sHat - s) / s := by dsimp [u]; field_simp [hs.ne']
  have hrem : (u - 1) - (1 - u⁻¹) = (sHat - s) ^ 2 / (s * sHat) := by
    dsimp [u]; field_simp [hs.ne', hsHat.ne']
  rw [← hsub, abs_of_nonpos (by linarith)]
  linarith

/-- Remainder of `√n * ((pluginGse - gse) - L_n)` vanishes in probability. -/
private lemma tendsto_inProb_sqrt_mul_pluginGse_sub_lin {α Ω : Type*}
    [Countable α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (p : PMF α) {m : ℕ} (hm : 2 ≤ m) {Z : ℕ → Ω → α}
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |√(n : ℝ) * (pluginGse Z m n ω - gse p m) -
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, gseInfluence p m (Z i ω)|}) atTop (𝓝 0) := by
  have hm1 : 1 ≤ m := by omega
  set S : ℝ := collisionSum p m
  have hS_pos : 0 < S := collisionSum_pos p hm1
  set G : ℝ := ∑' k, (prob p k) ^ m * Real.log (prob p k)
  let a : α → ℝ := fun k ↦ (m : ℝ) * (prob p k) ^ (m - 1)
  let b : α → ℝ := fun k ↦
    (m : ℝ) * (prob p k) ^ (m - 1) * Real.log (prob p k) + (prob p k) ^ (m - 1)
  have ha_bdd : ∀ k, |a k| ≤ (m : ℝ) := fun k ↦ by
    dsimp [a]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (pow_nonneg (prob_nonneg p k) _)]
    calc (m : ℝ) * (prob p k) ^ (m - 1) ≤ (m : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (prob_nonneg p k) (prob_le_one p k))
            (Nat.cast_nonneg m)
      _ = m := mul_one _
  have hb_bdd : ∀ k, |b k| ≤ 2 * (m : ℝ) + 1 := fun k ↦ by
    dsimp [b]
    have hx0 := prob_nonneg p k
    have hx1 := prob_le_one p k
    have hpow1 : (prob p k) ^ (m - 1) ≤ prob p k := by
      calc (prob p k) ^ (m - 1) ≤ (prob p k) ^ 1 := pow_le_pow_of_le_one hx0 hx1 (by omega)
        _ = prob p k := pow_one _
    have hlog : (prob p k) ^ (m - 1) * |Real.log (prob p k)| ≤ 2 := by
      rcases eq_or_lt_of_le hx0 with hk0 | hkpos
      · simp [← hk0, show m - 1 ≠ 0 by omega]
      · rw [abs_of_nonpos (Real.log_nonpos hkpos.le hx1)]
        have h1 := negMulLog_le_two_mul_sqrt hkpos.le hx1
        rw [Real.negMulLog, neg_mul, ← mul_neg] at h1
        calc (prob p k) ^ (m - 1) * (-Real.log (prob p k))
            ≤ prob p k * (-Real.log (prob p k)) :=
              mul_le_mul_of_nonneg_right hpow1 (neg_nonneg.mpr (Real.log_nonpos hkpos.le hx1))
          _ ≤ 2 * √(prob p k) := h1
          _ ≤ 2 * 1 := by gcongr; exact Real.sqrt_le_one.mpr hx1
          _ = 2 := mul_one 2
    calc |(m : ℝ) * (prob p k) ^ (m - 1) * Real.log (prob p k) + (prob p k) ^ (m - 1)|
        ≤ |(m : ℝ) * (prob p k) ^ (m - 1) * Real.log (prob p k)| + |(prob p k) ^ (m - 1)| :=
          abs_add_le _ _
      _ = (m : ℝ) * ((prob p k) ^ (m - 1) * |Real.log (prob p k)|) + (prob p k) ^ (m - 1) := by
          rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
            abs_of_nonneg (pow_nonneg hx0 _)]
      _ ≤ (m : ℝ) * 2 + 1 := add_le_add
          (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)) (hpow1.trans hx1)
      _ = 2 * (m : ℝ) + 1 := by ring
  let ΔS : ℕ → Ω → ℝ := fun n ω ↦ empCollisionSum Z m n ω - S
  let ΔG : ℕ → Ω → ℝ := fun n ω ↦
    (∑' k, (empProb Z n ω k) ^ m * Real.log (empProb Z n ω k)) - G
  let ΔS_lin : ℕ → Ω → ℝ := fun n ω ↦
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (a (Z i ω) - ∑' k, prob p k * a k)
  let ΔG_lin : ℕ → Ω → ℝ := fun n ω ↦
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (b (Z i ω) - ∑' k, prob p k * b k)
  let R_S : ℕ → Ω → ℝ := fun n ω ↦ ΔS n ω - ΔS_lin n ω
  let R_G : ℕ → Ω → ℝ := fun n ω ↦ ΔG n ω - ΔG_lin n ω
  -- Express ΔS_lin and ΔG_lin as tsums over k
  have hlin_tsum : ∀ (f : α → ℝ) (B : ℝ), (∀ k, |f k| ≤ B) → ∀ (n : ℕ), 0 < n → ∀ ω,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f (Z i ω) - ∑' k, prob p k * f k) =
        ∑' k, f k * (empProb Z n ω k - prob p k) := fun f B hf n hn ω ↦ by
    have hsum1 : Summable (fun k ↦ f k * empProb Z n ω k) :=
      summable_of_ne_finset_zero (s := empSupport Z n ω) fun k hk ↦ by
        rw [empProb_eq_zero_of_notMem Z n ω hk, mul_zero]
    have hsum2 : Summable (fun k ↦ f k * prob p k) :=
      Summable.of_norm_bounded ((summable_prob p).mul_left B) fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prob_nonneg p k)]
        exact mul_le_mul_of_nonneg_right (hf k) (prob_nonneg p k)
    have hsum_eq : ∑' k, f k * (empProb Z n ω k - prob p k) =
        (∑' k, f k * empProb Z n ω k) - ∑' k, f k * prob p k := by
      simp_rw [mul_sub]
      exact hsum1.tsum_sub hsum2
    rw [hsum_eq, tsum_mul_empProb]
    have hcomm : ∑' k, f k * prob p k = ∑' k, prob p k * f k := by congr 1; ext k; ring
    rw [hcomm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ (Nat.cast_ne_zero (R := ℝ).mpr hn.ne')]
  -- Bounds on |R_S| and |R_G|
  have hRS_bound : ∀ n, 0 < n → ∀ ω,
      |R_S n ω| ≤ (m : ℝ) ^ 2 * ∑' k, (empProb Z n ω k - prob p k) ^ 2 := fun n hn ω ↦ by
    have h1 : Summable (fun k ↦ (empProb Z n ω k) ^ m) :=
      summable_of_ne_finset_zero (s := empSupport Z n ω) fun k hk ↦ by
        rw [empProb_eq_zero_of_notMem Z n ω hk, zero_pow (by omega)]
    have h2 : Summable (fun k ↦ (prob p k) ^ m) := summable_prob_pow p hm1
    have h3 : Summable (fun k ↦ a k * (empProb Z n ω k - prob p k)) := by
      have hemp : Summable (fun k ↦ empProb Z n ω k) :=
        summable_of_ne_finset_zero (s := empSupport Z n ω) fun k hk ↦
          empProb_eq_zero_of_notMem Z n ω hk
      refine Summable.of_norm_bounded ((hemp.add (summable_prob p)).mul_left (m : ℝ)) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hdiff : |empProb Z n ω k - prob p k| ≤ empProb Z n ω k + prob p k := by
        calc |empProb Z n ω k - prob p k|
            ≤ |empProb Z n ω k| + |prob p k| := abs_sub _ _
          _ = empProb Z n ω k + prob p k := by
              rw [abs_of_nonneg (empProb_nonneg Z n ω k), abs_of_nonneg (prob_nonneg p k)]
      exact mul_le_mul (ha_bdd k) hdiff (abs_nonneg _) (Nat.cast_nonneg m)
    have hRS_eq : R_S n ω = ∑' k,
        ((empProb Z n ω k) ^ m - (prob p k) ^ m - a k * (empProb Z n ω k - prob p k)) := by
      dsimp [R_S, ΔS, ΔS_lin, S]
      rw [empCollisionSum_def, collisionSum_def, hlin_tsum a (m : ℝ) ha_bdd n hn ω,
        ← h1.tsum_sub h2, ← (h1.sub h2).tsum_sub h3]
    have hdom : Summable (fun k ↦ (m : ℝ) ^ 2 * (empProb Z n ω k - prob p k) ^ 2) :=
      (summable_empProb_sub_sq p Z hn ω).mul_left ((m : ℝ) ^ 2)
    have hpt : ∀ k, |(empProb Z n ω k) ^ m - (prob p k) ^ m -
        a k * (empProb Z n ω k - prob p k)| ≤
        (m : ℝ) ^ 2 * (empProb Z n ω k - prob p k) ^ 2 := fun k ↦
      abs_pow_sub_linear_le hm1 (prob_nonneg p k) (prob_le_one p k)
        (empProb_nonneg Z n ω k) (empProb_le_one Z n ω k)
    have hnorm : Summable (fun k ↦
        |(empProb Z n ω k) ^ m - (prob p k) ^ m - a k * (empProb Z n ω k - prob p k)|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt hdom
    have hnorm' : Summable (fun k ↦
        ‖(empProb Z n ω k) ^ m - (prob p k) ^ m - a k * (empProb Z n ω k - prob p k)‖) := by
      simpa only [Real.norm_eq_abs] using hnorm
    rw [hRS_eq]
    calc |∑' k, ((empProb Z n ω k) ^ m - (prob p k) ^ m - a k * (empProb Z n ω k - prob p k))|
        ≤ ∑' k, |(empProb Z n ω k) ^ m - (prob p k) ^ m - a k * (empProb Z n ω k - prob p k)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm'
      _ ≤ ∑' k, (m : ℝ) ^ 2 * (empProb Z n ω k - prob p k) ^ 2 := hnorm.tsum_le_tsum hpt hdom
      _ = (m : ℝ) ^ 2 * ∑' k, (empProb Z n ω k - prob p k) ^ 2 := tsum_mul_left
  have hRG_bound : ∀ n, 0 < n → ∀ ω,
      |R_G n ω| ≤ (2 * (m : ℝ) ^ 2 + Real.log (n : ℝ)) *
          (∑' k, (empProb Z n ω k - prob p k) ^ 2) +
        (m : ℝ) * ((1 + Real.log (n : ℝ)) / (n : ℝ)) := fun n hn ω ↦ by
    have h1 : Summable (fun k ↦ (empProb Z n ω k) ^ m * Real.log (empProb Z n ω k)) :=
      summable_of_ne_finset_zero (s := empSupport Z n ω) fun k hk ↦ by
        rw [empProb_eq_zero_of_notMem Z n ω hk, zero_pow (by omega), zero_mul]
    have h2 : Summable (fun k ↦ (prob p k) ^ m * Real.log (prob p k)) :=
      summable_prob_pow_mul_log p hm
    have h3 : Summable (fun k ↦ b k * (empProb Z n ω k - prob p k)) := by
      have hemp : Summable (fun k ↦ empProb Z n ω k) :=
        summable_of_ne_finset_zero (s := empSupport Z n ω) fun k hk ↦
          empProb_eq_zero_of_notMem Z n ω hk
      refine Summable.of_norm_bounded
        ((hemp.add (summable_prob p)).mul_left (2 * (m : ℝ) + 1)) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hdiff : |empProb Z n ω k - prob p k| ≤ empProb Z n ω k + prob p k := by
        calc |empProb Z n ω k - prob p k|
            ≤ |empProb Z n ω k| + |prob p k| := abs_sub _ _
          _ = empProb Z n ω k + prob p k := by
              rw [abs_of_nonneg (empProb_nonneg Z n ω k), abs_of_nonneg (prob_nonneg p k)]
      exact mul_le_mul (hb_bdd k) hdiff (abs_nonneg _) (by positivity)
    have hRG_eq : R_G n ω = ∑' k,
        ((empProb Z n ω k) ^ m * Real.log (empProb Z n ω k) -
          (prob p k) ^ m * Real.log (prob p k) - b k * (empProb Z n ω k - prob p k)) := by
      dsimp [R_G, ΔG, ΔG_lin, G]
      rw [hlin_tsum b (2 * (m : ℝ) + 1) hb_bdd n hn ω, ← h1.tsum_sub h2,
        ← (h1.sub h2).tsum_sub h3]
    have hdom1 : Summable (fun k ↦
        (2 * (m : ℝ) ^ 2 + Real.log (n : ℝ)) * (empProb Z n ω k - prob p k) ^ 2) :=
      (summable_empProb_sub_sq p Z hn ω).mul_left _
    have hdom2 : Summable (fun k ↦
        (m : ℝ) * ((1 + Real.log (n : ℝ)) / (n : ℝ)) * prob p k) :=
      (summable_prob p).mul_left _
    have hpt := abs_pow_log_rem_empProb_le p Z hm hn ω
    have hnorm : Summable (fun k ↦
        |(empProb Z n ω k) ^ m * Real.log (empProb Z n ω k) -
          (prob p k) ^ m * Real.log (prob p k) - b k * (empProb Z n ω k - prob p k)|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt (hdom1.add hdom2)
    have hnorm' : Summable (fun k ↦
        ‖(empProb Z n ω k) ^ m * Real.log (empProb Z n ω k) -
          (prob p k) ^ m * Real.log (prob p k) - b k * (empProb Z n ω k - prob p k)‖) := by
      simpa only [Real.norm_eq_abs] using hnorm
    rw [hRG_eq]
    calc |∑' k, ((empProb Z n ω k) ^ m * Real.log (empProb Z n ω k) -
            (prob p k) ^ m * Real.log (prob p k) - b k * (empProb Z n ω k - prob p k))|
        ≤ ∑' k, |(empProb Z n ω k) ^ m * Real.log (empProb Z n ω k) -
            (prob p k) ^ m * Real.log (prob p k) - b k * (empProb Z n ω k - prob p k)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm'
      _ ≤ ∑' k, ((2 * (m : ℝ) ^ 2 + Real.log (n : ℝ)) * (empProb Z n ω k - prob p k) ^ 2 +
            (m : ℝ) * ((1 + Real.log (n : ℝ)) / (n : ℝ)) * prob p k) :=
          hnorm.tsum_le_tsum hpt (hdom1.add hdom2)
      _ = (2 * (m : ℝ) ^ 2 + Real.log (n : ℝ)) * (∑' k, (empProb Z n ω k - prob p k) ^ 2) +
            (m : ℝ) * ((1 + Real.log (n : ℝ)) / (n : ℝ)) := by
          rw [hdom1.tsum_add hdom2, tsum_mul_left, tsum_mul_left, tsum_prob p, mul_one]
  -- Convergence in probability of √n * R_S, √n * R_G, R_S, R_G, ΔS_lin, ΔG_lin
  have hsqrt_RS : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |√(n : ℝ) * R_S n ω|})
      atTop (𝓝 0) := by
    refine tendsto_inProb_of_le_tsum_sq hindep hlaw
      (a := fun n ↦ √(n : ℝ) * (m : ℝ) ^ 2) (b := fun _ ↦ 0)
      (fun n _ ↦ by positivity) ?_ tendsto_const_nhds fun n hn ω ↦ by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), add_zero, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hRS_bound n hn ω) (Real.sqrt_nonneg _)
    have hcongr : (fun n : ℕ ↦ √(n : ℝ) * (m : ℝ) ^ 2 / (n : ℝ)) =ᶠ[atTop]
        fun n : ℕ ↦ (m : ℝ) ^ 2 / √(n : ℝ) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hs0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp [hs0, hn0]
      rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (tendsto_const_div_sqrt ((m : ℝ) ^ 2)).congr' hcongr.symm
  have hsqrt_RG : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |√(n : ℝ) * R_G n ω|})
      atTop (𝓝 0) := by
    refine tendsto_inProb_of_le_tsum_sq hindep hlaw
      (a := fun n ↦ √(n : ℝ) * (2 * (m : ℝ) ^ 2 + Real.log (n : ℝ)))
      (b := fun n ↦ √(n : ℝ) * ((m : ℝ) * ((1 + Real.log (n : ℝ)) / (n : ℝ))))
      (fun n hn ↦ by
        have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
        positivity) ?_ ?_ fun n hn ω ↦ by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc √(n : ℝ) * |R_G n ω|
            ≤ √(n : ℝ) * ((2 * (m : ℝ) ^ 2 + Real.log (n : ℝ)) *
                (∑' k, (empProb Z n ω k - prob p k) ^ 2) +
                (m : ℝ) * ((1 + Real.log (n : ℝ)) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left (hRG_bound n hn ω) (Real.sqrt_nonneg _)
          _ = _ := by ring
    · have hcongr : (fun n : ℕ ↦ √(n : ℝ) * (2 * (m : ℝ) ^ 2 + Real.log (n : ℝ)) / (n : ℝ))
          =ᶠ[atTop] fun n : ℕ ↦ 2 * (m : ℝ) ^ 2 / √(n : ℝ) + Real.log (n : ℝ) / √(n : ℝ) := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hs0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
        have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        field_simp [hs0, hn0]
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      have hlim : Tendsto (fun n : ℕ ↦ 2 * (m : ℝ) ^ 2 / √(n : ℝ) + Real.log (n : ℝ) / √(n : ℝ))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_div_sqrt (2 * (m : ℝ) ^ 2)).add tendsto_log_div_sqrt
      exact hlim.congr' hcongr.symm
    · have hcongr : (fun n : ℕ ↦ √(n : ℝ) * ((m : ℝ) * ((1 + Real.log (n : ℝ)) / (n : ℝ))))
          =ᶠ[atTop] fun n : ℕ ↦ (m : ℝ) / √(n : ℝ) + (m : ℝ) * (Real.log (n : ℝ) / √(n : ℝ)) := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hs0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
        have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        field_simp [hs0, hn0]
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      have hlim : Tendsto (fun n : ℕ ↦ (m : ℝ) / √(n : ℝ) + (m : ℝ) * (Real.log (n : ℝ) / √(n : ℝ)))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_div_sqrt (m : ℝ)).add (tendsto_log_div_sqrt.const_mul (m : ℝ))
      exact hlim.congr' hcongr.symm
  -- Helper: L2-bounded linear averages give both |X_n| → 0 and √n * X_n^2 → 0 in probability
  have hlin_sq_inProb : ∀ (f : α → ℝ) (B : ℝ), 0 ≤ B → (∀ k, |f k| ≤ B) →
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
        |√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          (f (Z i ω) - ∑' k, prob p k * f k)) ^ 2|}) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          (f (Z i ω) - ∑' k, prob p k * f k)|}) atTop (𝓝 0)) := by
    intro f B hB hf
    let Y : ℕ → Ω → ℝ := fun n ω ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f (Z i ω) - ∑' k, prob p k * f k)
    have hY_int : ∀ n, Integrable (fun ω ↦ (Y n ω) ^ 2) P := fun n ↦ by
      have hmeas : AEMeasurable (Y n) P :=
        aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun i _ ↦
          ((measurable_of_countable f).comp_aemeasurable (hlaw i).aemeasurable).sub
            aemeasurable_const)
      refine Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable
        ((2 * B) ^ 2) (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hμ : |∑' k, prob p k * f k| ≤ B := by
        have hs : Summable (fun k ↦ |prob p k * f k|) :=
          Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
            (fun k ↦ by rw [abs_mul, abs_of_nonneg (prob_nonneg p k)]
                        exact mul_le_mul_of_nonneg_left (hf k) (prob_nonneg p k))
            ((summable_prob p).mul_right B)
        have hs' : Summable (fun k ↦ ‖prob p k * f k‖) := by
          simpa only [Real.norm_eq_abs] using hs
        calc |∑' k, prob p k * f k| ≤ ∑' k, |prob p k * f k| := by
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs'
          _ ≤ ∑' k, prob p k * B := hs.tsum_le_tsum (fun k ↦ by
              rw [abs_mul, abs_of_nonneg (prob_nonneg p k)]
              exact mul_le_mul_of_nonneg_left (hf k) (prob_nonneg p k))
              ((summable_prob p).mul_right B)
          _ = B := by rw [tsum_mul_right, tsum_prob p, one_mul]
      have hY_le : |Y n ω| ≤ 2 * B := by
        dsimp [Y]
        rcases eq_or_ne n 0 with rfl | hn
        · simp only [CharP.cast_eq_zero, inv_zero, zero_mul, abs_zero]; linarith
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
          calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n, (f (Z i ω) - ∑' k, prob p k * f k)|
              ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |f (Z i ω) - ∑' k, prob p k * f k| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
            _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, (2 * B) := by
                gcongr with i _
                calc |f (Z i ω) - ∑' k, prob p k * f k|
                    ≤ |f (Z i ω)| + |∑' k, prob p k * f k| := abs_sub _ _
                  _ ≤ B + B := add_le_add (hf _) hμ
                  _ = 2 * B := by ring
            _ = 2 * B := by simp [inv_mul_cancel_left₀ hn_pos.ne']
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hY_le 2
    constructor
    · intro ε hε
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        (tendsto_const_div_sqrt ((2 * B) ^ 2 / ε))
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all P fun ω ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg (Y n ω)))
        ((hY_int n).const_mul (√(n : ℝ))) ε
      rw [integral_const_mul] at hmk
      have heq_set : {ω | ε ≤ |√(n : ℝ) * (Y n ω) ^ 2|} =
          {ω | ε ≤ √(n : ℝ) * (Y n ω) ^ 2} := by
        ext ω
        simp only [Set.mem_ofPred_eq,
          abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg (Y n ω)))]
      rw [heq_set]
      have hbd := integral_sq_avg_bounded hindep hlaw hf hn
      have hs0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      calc P.real {ω | ε ≤ √(n : ℝ) * (Y n ω) ^ 2}
          ≤ (√(n : ℝ) * ∫ ω, (Y n ω) ^ 2 ∂P) / ε := (le_div_iff₀' hε).mpr hmk
        _ ≤ (√(n : ℝ) * ((2 * B) ^ 2 / (n : ℝ))) / ε := by gcongr
        _ = (2 * B) ^ 2 / ε / √(n : ℝ) := by
            field_simp [hs0, hε.ne', hn0]
            rw [Real.sq_sqrt (Nat.cast_nonneg n)]
            ring
    · intro ε hε
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        (by
          have h : Tendsto (fun n : ℕ ↦ (2 * B) ^ 2 / ε ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          exact h)
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hsub : {ω | ε ≤ |Y n ω|} ⊆ {ω | ε ^ 2 ≤ (Y n ω) ^ 2} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        simpa [sq_abs] using pow_le_pow_left₀ hε.le hω 2
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all P fun ω ↦ sq_nonneg (Y n ω)) (hY_int n) (ε ^ 2)
      have hbd := integral_sq_avg_bounded hindep hlaw hf hn
      calc P.real {ω | ε ≤ |Y n ω|}
          ≤ P.real {ω | ε ^ 2 ≤ (Y n ω) ^ 2} := measureReal_mono hsub
        _ ≤ (∫ ω, (Y n ω) ^ 2 ∂P) / ε ^ 2 := (le_div_iff₀' (sq_pos_of_pos hε)).mpr hmk
        _ ≤ ((2 * B) ^ 2 / (n : ℝ)) / ε ^ 2 := by gcongr
        _ = (2 * B) ^ 2 / ε ^ 2 / (n : ℝ) := by ring
  have ⟨hsqrt_ΔSlin_sq, hΔSlin_0⟩ := hlin_sq_inProb a (m : ℝ) (Nat.cast_nonneg m) ha_bdd
  have ⟨hsqrt_ΔGlin_sq, _⟩ := hlin_sq_inProb b (2 * (m : ℝ) + 1) (by positivity) hb_bdd
  -- From √n * R → 0 in prob, also R → 0 in prob, hence √n * R^2 → 0 in prob
  have hR_of_sqrt : ∀ (R : ℕ → Ω → ℝ),
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |√(n : ℝ) * R n ω|}) atTop (𝓝 0)) →
      ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |R n ω|}) atTop (𝓝 0) := fun R hR ε hε ↦ by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hR ε hε)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hω ⊢
    have h1 : (1 : ℝ) ≤ √(n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    nlinarith [abs_nonneg (R n ω)]
  have hRS_0 := hR_of_sqrt R_S hsqrt_RS
  have hRG_0 := hR_of_sqrt R_G hsqrt_RG
  have hsqrt_RS_sq : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |√(n : ℝ) * (R_S n ω) ^ 2|})
      atTop (𝓝 0) := fun ε hε ↦ by
    simp_rw [show ∀ (n : ℕ) ω, √(n : ℝ) * (R_S n ω) ^ 2 = (√(n : ℝ) * R_S n ω) * R_S n ω from
      fun _ _ ↦ by ring]
    exact tendsto_inProb_mul hsqrt_RS hRS_0 ε hε
  have hsqrt_RG_sq : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |√(n : ℝ) * (R_G n ω) ^ 2|})
      atTop (𝓝 0) := fun ε hε ↦ by
    simp_rw [show ∀ (n : ℕ) ω, √(n : ℝ) * (R_G n ω) ^ 2 = (√(n : ℝ) * R_G n ω) * R_G n ω from
      fun _ _ ↦ by ring]
    exact tendsto_inProb_mul hsqrt_RG hRG_0 ε hε
  -- ΔS → 0 in prob, so P(empCollisionSum < S / 2) → 0
  have hΔS_0 : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |ΔS n ω|}) atTop (𝓝 0) :=
    fun ε hε ↦ by
      simp_rw [show ∀ n ω, ΔS n ω = ΔS_lin n ω + R_S n ω from fun _ _ ↦ by dsimp [R_S]; ring]
      exact tendsto_inProb_add hΔSlin_0 hRS_0 ε hε
  have hE_compl : Tendsto (fun n : ℕ ↦ P.real ({ω | S / 2 ≤ empCollisionSum Z m n ω}ᶜ))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
      (hΔS_0 (S / 2) (half_pos hS_pos))
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    simp only [Set.mem_ofPred_eq, ΔS]
    rw [abs_of_neg (by linarith)]; linarith
  -- √n * ΔS^2 → 0 and √n * ΔG^2 → 0 in prob
  have hsqrt_ΔS_sq : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |√(n : ℝ) * (ΔS n ω) ^ 2|})
      atTop (𝓝 0) := by
    refine tendsto_inProb_of_le_on_event (E := fun _ ↦ Set.univ)
      (by simp) (tendsto_inProb_add (tendsto_inProb_const_mul 2 hsqrt_ΔSlin_sq)
        (tendsto_inProb_const_mul 2 hsqrt_RS_sq)) (Eventually.of_forall fun n ω _ ↦ ?_)
    have hsplit : ΔS n ω = ΔS_lin n ω + R_S n ω := by dsimp [R_S]; ring
    have h1 : (ΔS n ω) ^ 2 ≤ 2 * (ΔS_lin n ω) ^ 2 + 2 * (R_S n ω) ^ 2 := by
      rw [hsplit]; nlinarith [sq_nonneg (ΔS_lin n ω - R_S n ω)]
    have h2 : 0 ≤ 2 * (√(n : ℝ) * (ΔS_lin n ω) ^ 2) + 2 * (√(n : ℝ) * (R_S n ω) ^ 2) := by
      positivity
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)), abs_of_nonneg h2]
    have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (n : ℝ))
    linarith
  have hsqrt_ΔG_sq : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |√(n : ℝ) * (ΔG n ω) ^ 2|})
      atTop (𝓝 0) := by
    refine tendsto_inProb_of_le_on_event (E := fun _ ↦ Set.univ)
      (by simp) (tendsto_inProb_add (tendsto_inProb_const_mul 2 hsqrt_ΔGlin_sq)
        (tendsto_inProb_const_mul 2 hsqrt_RG_sq)) (Eventually.of_forall fun n ω _ ↦ ?_)
    have hsplit : ΔG n ω = ΔG_lin n ω + R_G n ω := by dsimp [R_G]; ring
    have h1 : (ΔG n ω) ^ 2 ≤ 2 * (ΔG_lin n ω) ^ 2 + 2 * (R_G n ω) ^ 2 := by
      rw [hsplit]; nlinarith [sq_nonneg (ΔG_lin n ω - R_G n ω)]
    have h2 : 0 ≤ 2 * (√(n : ℝ) * (ΔG_lin n ω) ^ 2) + 2 * (√(n : ℝ) * (R_G n ω) ^ 2) := by
      positivity
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)), abs_of_nonneg h2]
    have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (n : ℝ))
    linarith
  -- Pointwise bound on the good event {S / 2 ≤ empCollisionSum} for n ≥ 1
  set c1 : ℝ := 2 / S ^ 2 + 2 * (m : ℝ) * |G| / S ^ 3 + (m : ℝ) / S ^ 2
  set c2 : ℝ := (m : ℝ) / S ^ 2
  set c3 : ℝ := |(1 + Real.log S - gse p m) / S|
  set c4 : ℝ := (m : ℝ) / S
  let U : ℕ → Ω → ℝ := fun n ω ↦
    c1 * |√(n : ℝ) * (ΔS n ω) ^ 2| + c2 * |√(n : ℝ) * (ΔG n ω) ^ 2| +
      c3 * |√(n : ℝ) * R_S n ω| + c4 * |√(n : ℝ) * R_G n ω|
  have hU_0 : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |U n ω|}) atTop (𝓝 0) := by
    have habs : ∀ (X : ℕ → Ω → ℝ),
        (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |X n ω|}) atTop (𝓝 0)) →
        (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ abs |X n ω|}) atTop (𝓝 0)) :=
      fun X hX ε hε ↦ by simpa [abs_abs] using hX ε hε
    exact tendsto_inProb_add
      (tendsto_inProb_add
        (tendsto_inProb_add (tendsto_inProb_const_mul c1 (habs _ hsqrt_ΔS_sq))
          (tendsto_inProb_const_mul c2 (habs _ hsqrt_ΔG_sq)))
        (tendsto_inProb_const_mul c3 (habs _ hsqrt_RS)))
      (tendsto_inProb_const_mul c4 (habs _ hsqrt_RG))
  refine tendsto_inProb_of_le_on_event hE_compl hU_0 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn ω hω
  set sHat : ℝ := empCollisionSum Z m n ω
  set gHat : ℝ := ∑' k, (empProb Z n ω k) ^ m * Real.log (empProb Z n ω k)
  have hsHat_pos : 0 < sHat := lt_of_lt_of_le (half_pos hS_pos) hω
  have hplugin : pluginGse Z m n ω = Real.log sHat - (m : ℝ) / sHat * gHat :=
    pluginGse_eq_log_sub Z hm1 hn ω
  have hpop : gse p m = Real.log S - (m : ℝ) / S * G := gse_eq_log_collisionSum_sub p hm
  -- Relate the influence sum to ΔS_lin and ΔG_lin
  have hlin_comb : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, gseInfluence p m (Z i ω) =
      ((1 + Real.log S - gse p m) / S) * ΔS_lin n ω - ((m : ℝ) / S) * ΔG_lin n ω := by
    have hcoeff : ∀ k, ((1 + Real.log S - gse p m) / S) * a k - ((m : ℝ) / S) * b k =
        gseInfluence p m k := fun k ↦ gseInfluence_linear_comb p hm k
    have hsum_a : Summable (fun k ↦ prob p k * a k) :=
      Summable.of_norm_bounded ((summable_prob p).mul_right (m : ℝ)) fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prob_nonneg p k)]
        exact mul_le_mul_of_nonneg_left (ha_bdd k) (prob_nonneg p k)
    have hsum_b : Summable (fun k ↦ prob p k * b k) :=
      Summable.of_norm_bounded ((summable_prob p).mul_right (2 * (m : ℝ) + 1)) fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prob_nonneg p k)]
        exact mul_le_mul_of_nonneg_left (hb_bdd k) (prob_nonneg p k)
    have hmean0 : ((1 + Real.log S - gse p m) / S) * (∑' k, prob p k * a k) -
        ((m : ℝ) / S) * (∑' k, prob p k * b k) = 0 := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hsum_a.mul_left _).tsum_sub (hsum_b.mul_left _)]
      have hterm : (fun k ↦ ((1 + Real.log S - gse p m) / S) * (prob p k * a k) -
          ((m : ℝ) / S) * (prob p k * b k)) = fun k ↦ prob p k * gseInfluence p m k := by
        ext k; rw [← hcoeff k]; ring
      rw [hterm, tsum_prob_mul_gseInfluence p hm]
    dsimp [ΔS_lin, ΔG_lin]
    rw [← mul_assoc, ← mul_assoc, mul_comm ((1 + Real.log S - gse p m) / S) (n : ℝ)⁻¹,
      mul_comm ((m : ℝ) / S) (n : ℝ)⁻¹, mul_assoc, mul_assoc, ← mul_sub]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hcoeff (Z i ω)]
    linear_combination hmean0
  have hsqrt_inv : (√(n : ℝ))⁻¹ = √(n : ℝ) * (n : ℝ)⁻¹ := by
    have hs0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    field_simp [hs0, hn0]
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hdiff_id : pluginGse Z m n ω - gse p m -
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, gseInfluence p m (Z i ω) =
      (Real.log (sHat / S) - ΔS n ω / S) -
        (m : ℝ) * ((G * (ΔS n ω) ^ 2 - S * ΔS n ω * ΔG n ω) / (S ^ 2 * sHat)) +
        ((1 + Real.log S - gse p m) / S) * R_S n ω - ((m : ℝ) / S) * R_G n ω := by
    rw [hlin_comb, hplugin, hpop]
    have hlogdiv : Real.log sHat - Real.log S = Real.log (sHat / S) :=
      (Real.log_div hsHat_pos.ne' hS_pos.ne').symm
    have hG_rel : (1 + Real.log S - (Real.log S - (m : ℝ) / S * G)) / S =
        1 / S + (m : ℝ) * G / S ^ 2 := by field_simp [hS_pos.ne']; ring
    have hRS_eq : ΔS_lin n ω = ΔS n ω - R_S n ω := by dsimp [R_S]; ring
    have hRG_eq : ΔG_lin n ω = ΔG n ω - R_G n ω := by dsimp [R_G]; ring
    rw [hG_rel, hRS_eq, hRG_eq]
    have halg : -(m : ℝ) / sHat * gHat - (-(m : ℝ) / S * G) -
        ((m : ℝ) * G / S ^ 2 * ΔS n ω - (m : ℝ) / S * ΔG n ω) =
        -(m : ℝ) * ((G * (ΔS n ω) ^ 2 - S * ΔS n ω * ΔG n ω) / (S ^ 2 * sHat)) := by
      have h1 : gHat - G = ΔG n ω := rfl
      have h2 : sHat - S = ΔS n ω := rfl
      rw [← h1, ← h2]
      field_simp [hS_pos.ne', hsHat_pos.ne']
      ring
    linear_combination hlogdiv + halg
  have hterm1 : |Real.log (sHat / S) - ΔS n ω / S| ≤ (2 / S ^ 2) * (ΔS n ω) ^ 2 := by
    calc |Real.log (sHat / S) - ΔS n ω / S|
        ≤ (ΔS n ω) ^ 2 / (S * sHat) := abs_log_div_sub_le hS_pos hsHat_pos
      _ ≤ (ΔS n ω) ^ 2 / (S * (S / 2)) := by gcongr
      _ = (2 / S ^ 2) * (ΔS n ω) ^ 2 := by field_simp [hS_pos.ne']
  have hterm2 : |(m : ℝ) * ((G * (ΔS n ω) ^ 2 - S * ΔS n ω * ΔG n ω) / (S ^ 2 * sHat))| ≤
      (2 * (m : ℝ) * |G| / S ^ 3 + (m : ℝ) / S ^ 2) * (ΔS n ω) ^ 2 +
        ((m : ℝ) / S ^ 2) * (ΔG n ω) ^ 2 := by
    have hamgm : |ΔS n ω| * |ΔG n ω| ≤ ((ΔS n ω) ^ 2 + (ΔG n ω) ^ 2) / 2 := by
      nlinarith [sq_nonneg (|ΔS n ω| - |ΔG n ω|), sq_abs (ΔS n ω), sq_abs (ΔG n ω)]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_div,
      abs_of_pos (mul_pos (sq_pos_of_pos hS_pos) hsHat_pos)]
    have hnum : |G * (ΔS n ω) ^ 2 - S * ΔS n ω * ΔG n ω| ≤
        |G| * (ΔS n ω) ^ 2 + S * (((ΔS n ω) ^ 2 + (ΔG n ω) ^ 2) / 2) := by
      calc |G * (ΔS n ω) ^ 2 - S * ΔS n ω * ΔG n ω|
          ≤ |G * (ΔS n ω) ^ 2| + |S * ΔS n ω * ΔG n ω| := abs_sub _ _
        _ = |G| * (ΔS n ω) ^ 2 + S * (|ΔS n ω| * |ΔG n ω|) := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (ΔS n ω)), mul_assoc, abs_mul,
              abs_of_pos hS_pos, abs_mul]
        _ ≤ |G| * (ΔS n ω) ^ 2 + S * (((ΔS n ω) ^ 2 + (ΔG n ω) ^ 2) / 2) := by gcongr
    calc (m : ℝ) * (|G * (ΔS n ω) ^ 2 - S * ΔS n ω * ΔG n ω| / (S ^ 2 * sHat))
        ≤ (m : ℝ) * ((|G| * (ΔS n ω) ^ 2 + S * (((ΔS n ω) ^ 2 + (ΔG n ω) ^ 2) / 2)) /
            (S ^ 2 * (S / 2))) := by gcongr
      _ = (2 * (m : ℝ) * |G| / S ^ 3 + (m : ℝ) / S ^ 2) * (ΔS n ω) ^ 2 +
            ((m : ℝ) / S ^ 2) * (ΔG n ω) ^ 2 := by
          field_simp [hS_pos.ne']; ring
  have hU_nonneg : 0 ≤ U n ω := by dsimp [U]; positivity
  rw [abs_of_nonneg hU_nonneg, hsqrt_inv, mul_assoc, ← mul_sub, hdiff_id, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have htri : |Real.log (sHat / S) - ΔS n ω / S -
      (m : ℝ) * ((G * (ΔS n ω) ^ 2 - S * ΔS n ω * ΔG n ω) / (S ^ 2 * sHat)) +
      ((1 + Real.log S - gse p m) / S) * R_S n ω - ((m : ℝ) / S) * R_G n ω| ≤
      c1 * (ΔS n ω) ^ 2 + c2 * (ΔG n ω) ^ 2 + c3 * |R_S n ω| + c4 * |R_G n ω| := by
    have h1 := abs_sub (Real.log (sHat / S) - ΔS n ω / S -
        (m : ℝ) * ((G * (ΔS n ω) ^ 2 - S * ΔS n ω * ΔG n ω) / (S ^ 2 * sHat)) +
        ((1 + Real.log S - gse p m) / S) * R_S n ω) (((m : ℝ) / S) * R_G n ω)
    have h2 := abs_add_le (Real.log (sHat / S) - ΔS n ω / S -
        (m : ℝ) * ((G * (ΔS n ω) ^ 2 - S * ΔS n ω * ΔG n ω) / (S ^ 2 * sHat)))
        (((1 + Real.log S - gse p m) / S) * R_S n ω)
    have h3 := abs_sub (Real.log (sHat / S) - ΔS n ω / S)
        ((m : ℝ) * ((G * (ΔS n ω) ^ 2 - S * ΔS n ω * ΔG n ω) / (S ^ 2 * sHat)))
    have h4 : |((1 + Real.log S - gse p m) / S) * R_S n ω| = c3 * |R_S n ω| := abs_mul _ _
    have h5 : |((m : ℝ) / S) * R_G n ω| = c4 * |R_G n ω| := by
      rw [abs_mul, abs_of_pos (div_pos (by positivity) hS_pos)]
    dsimp only [c1, c2]
    linarith [hterm1, hterm2, h1, h2, h3, h4, h5]
  calc √(n : ℝ) * |Real.log (sHat / S) - ΔS n ω / S -
        (m : ℝ) * ((G * (ΔS n ω) ^ 2 - S * ΔS n ω * ΔG n ω) / (S ^ 2 * sHat)) +
        ((1 + Real.log S - gse p m) / S) * R_S n ω - ((m : ℝ) / S) * R_G n ω|
      ≤ √(n : ℝ) * (c1 * (ΔS n ω) ^ 2 + c2 * (ΔG n ω) ^ 2 + c3 * |R_S n ω| + c4 * |R_G n ω|) :=
        mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
    _ = U n ω := by
        dsimp [U]
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (sq_nonneg (ΔS n ω)), abs_of_nonneg (sq_nonneg (ΔG n ω))]
        ring

/-- **Theorem 1 (general countable alphabet, repaired variance)**: for any discrete distribution `p`
on a countable alphabet `α`, any collision order `m ≥ 2`, and any i.i.d. sample `Z` drawn from `p`,
the scaled plug-in GSE `√n * (Ĥ_m - H_m)` converges in distribution to `N(0, gseVar p m)` without
any moment or tail assumptions. -/
theorem thm_gse_plugin_general {α Ω Ω' : Type*}
    [Countable α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (p : PMF α) {m : ℕ} (hm : 2 ≤ m) {Z : ℕ → Ω → α} {W : Ω' → ℝ}
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P)
    (hW : HasLaw W (gaussianReal 0 (gseVar p m).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (pluginGse Z m n ω - gse p m))
      atTop W (fun _ ↦ P) P' := by
  let X : ℕ → Ω → ℝ := fun i ω ↦ gseInfluence p m (Z i ω)
  obtain ⟨C, _, hC⟩ := gseInfluence_bounded p hm
  have hX_meas : ∀ i, AEMeasurable (X i) P := fun i ↦
    (measurable_of_countable (gseInfluence p m)).comp_aemeasurable (hlaw i).aemeasurable
  have hX0_memLp : MemLp (X 0) 2 P :=
    MemLp.of_bound (hX_meas 0).aestronglyMeasurable C
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hC (Z 0 ω))
  have hX_indep : iIndepFun X P :=
    hindep.comp (fun _ ↦ gseInfluence p m) (fun _ ↦ measurable_of_countable _)
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ({ aemeasurable_fst := (hlaw i).aemeasurable
       aemeasurable_snd := (hlaw 0).aemeasurable
       map_eq := (hlaw i).map_eq.trans (hlaw 0).map_eq.symm } :
      IdentDistrib (Z i) (Z 0) P P).comp (measurable_of_countable (gseInfluence p m))
  have hX0_mean : ∫ ω, X 0 ω ∂P = 0 := by
    rw [integral_comp_hasLaw_pmf (hlaw 0) hC, tsum_prob_mul_gseInfluence p hm]
  have hX0_var : Var[X 0; P] = gseVar p m := by
    rw [variance_eq_integral (hX_meas 0), hX0_mean]
    simp only [sub_zero]
    rw [integral_comp_hasLaw_pmf (hlaw 0) (f := fun k ↦ (gseInfluence p m k) ^ 2)
      (B := C ^ 2) (fun k ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hC k) 2),
      gseVar_eq_tsum_influence_sq]
  have hW' : HasLaw W (gaussianReal 0 Var[X 0; P].toNNReal) P' := hX0_var ▸ hW
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
    hW' hX0_memLp hX_indep hX_ident
  have hclt' : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, X i ω) atTop W (fun _ ↦ P) P' := by
    simpa only [hX0_mean, mul_zero, sub_zero] using hclt
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hclt'
    (fun n ↦ aemeasurable_const.mul
      ((aemeasurable_pluginGse (fun i ↦ (hlaw i).aemeasurable) m n).sub aemeasurable_const))
    fun ε hε ↦ ?_
  simpa only [Real.dist_eq] using tendsto_inProb_sqrt_mul_pluginGse_sub_lin p hm hindep hlaw ε hε

/-- **Theorem 1 (`thm-GSEplug-in`, `asymptoticGSE.tex:210-219`, repaired variance)**:
on a countably infinite alphabet `ℕ`, for any `p : PMF ℕ` and `m ≥ 2`,
`√n * (Ĥ_m - H_m) →ᵈ N(0, gseVar p m)`. -/
theorem thm_gse_plugin_repaired {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (p : PMF ℕ) {m : ℕ} (hm : 2 ≤ m) {Z : ℕ → Ω → ℕ} {W : Ω' → ℝ}
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P)
    (hW : HasLaw W (gaussianReal 0 (gseVar p m).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (pluginGse Z m n ω - gse p m))
      atTop W (fun _ ↦ P) P' :=
  thm_gse_plugin_general p hm hindep hlaw hW

end

end Papers.arxiv_2205_01022
