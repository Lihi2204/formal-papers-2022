/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Xu, Shanli Ye, Zhihui Zhou, "A
   Derivative-Hilbert operator Acting on Dirichlet spaces", arXiv:2207.08368,
   https://arxiv.org/abs/2207.08368. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import PaperLib.Analysis.Complex.WeightedHardy.Basic

import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Parseval Isometric Bridge Between $H^2(\beta)$ and $A^2(\mathbb{D})$

Constructs the canonical linear isometric equivalence between `Complex.WeightedHardySpace β`
(for any disc weight `β` satisfying `∀ n : ℕ, β n = ((n : ℝ) + 1)⁻¹`, in particular
`DirichletSpace 2`) and the Bergman space `Complex.DiskBergmanSpace 2`, directly from
`PaperLib.Analysis.Complex.DiskSpace.Bergman` and
`PaperLib.Analysis.Complex.WeightedHardy.Basic`.

## Main declarations

* `Papers.arxiv_2207_08368.parseval_diskBergmanSpace_two`: Parseval's identity in
  $A^2(\mathbb{D})$.
* `Papers.arxiv_2207_08368.memLp_of_weightedBergman`: $L^2(\mathbb{D}, \mathrm{d}A)$ membership
  for elements of `Complex.WeightedHardySpace β` when `β n = (n + 1)⁻¹`.
* `Papers.arxiv_2207_08368.weightedBergmanEquiv`: canonical complex-linear isometric equivalence
  `Complex.WeightedHardySpace β ≃ₗᵢ[ℂ] Complex.DiskBergmanSpace 2`.
* `Papers.arxiv_2207_08368.weightedBergmanEquiv_apply_fun`,
  `Papers.arxiv_2207_08368.weightedBergmanEquiv_symm_apply_fun`,
  `Papers.arxiv_2207_08368.coeff_weightedBergmanEquiv_symm`,
  `Papers.arxiv_2207_08368.taylorCoeffCLM_weightedBergmanEquiv`: pointwise evaluation and
  Taylor-coefficient compatibility lemmas.

## Source correspondence

In `main.tex` (`arXiv:2207.08368`):
- Section 1 (`main.tex:50-56`): identification $\mathcal{D}_2 = A^2(\mathbb{D})$ of the
  $\alpha = 2$ Dirichlet space with the classical Bergman space.

## References

* Y. Xu, S. Ye, and Z. Zhou, *A Derivative-Hilbert operator Acting on Dirichlet spaces*,
  arXiv:2207.08368.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2207_08368

local instance instFactOneLeTwo : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩

private lemma summable_norm_taylorCoeff_mul_pow_of_differentiableOn {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ * r ^ n := by
  set ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hrρ : r / ρ < 1 := (div_lt_one hρ0).mpr (by dsimp [ρ]; linarith)
  have hdiff : DiffContOnCl ℂ F (ball (0 : ℂ) ρ) :=
    ⟨hF.mono (ball_subset_ball hρ1.le),
      hF.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ1))⟩
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hF.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hρ1)))
  refine ((summable_geometric_of_lt_one (div_nonneg hr0 hρ0.le) hrρ).mul_left
    (max M 0)).of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)) fun n ↦ ?_
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ0 hdiff
    (C := max M 0) fun w hw ↦ (hM w hw).trans (le_max_left _ _)
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc
    ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ * r ^ n
        = (‖iteratedDeriv n F 0‖ * (n.factorial : ℝ)⁻¹) * r ^ n := by
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
    _ ≤ ((n.factorial * max M 0 / ρ ^ n) * (n.factorial : ℝ)⁻¹) * r ^ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr hfac.le)) (pow_nonneg hr0 n)
    _ = max M 0 * (r / ρ) ^ n := by
          simp only [ρ, div_pow]
          field_simp [hfac.ne', (by linarith : r + 1 ≠ 0)]

private lemma setIntegral_ball_norm_sq_eq_hasSum_of_differentiableOn {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦
      ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2))
      (∫ z in ball (0 : ℂ) r, ‖F z‖ ^ 2 ∂Complex.diskAreaMeasure) := by
  let c : ℕ → ℂ := fun n ↦ iteratedDeriv n F 0 / (n.factorial : ℂ)
  have hsum : Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n) :=
    summable_norm_taylorCoeff_mul_pow_of_differentiableOn hF hr0 hr1
  let B : ℝ := ∑' n : ℕ, ‖c n‖ * r ^ n
  let S : ℕ → ℂ → ℂ := fun N z ↦ ∑ n ∈ Finset.range N, c n * z ^ n
  have hS_bound : ∀ N : ℕ, ∀ z ∈ ball (0 : ℂ) r, ‖S N z‖ ≤ B := fun N z hz ↦ by
    have hzr : ‖z‖ ≤ r := (mem_ball_zero_iff.mp hz).le
    calc
      ‖S N z‖ ≤ ∑ n ∈ Finset.range N, ‖c n * z ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, ‖c n‖ * r ^ n := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzr n)
              (norm_nonneg _)
      _ ≤ B := hsum.sum_le_tsum _ fun _ _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)
  let μr : Measure ℂ := Complex.diskAreaMeasure.restrict (ball (0 : ℂ) r)
  have hdct : Tendsto (fun N : ℕ ↦ ∫ z, star (S N z) * S N z ∂μr) atTop
      (𝓝 (∫ z, star (F z) * F z ∂μr)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B ^ 2)
      (fun N ↦ (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun z : ℂ ↦
        star (S N z) * S N z))) (integrable_const (B ^ 2)) (fun N ↦ ?_) ?_
    · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
      rw [norm_mul, norm_star, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hS_bound N z hz) 2
    · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
      have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
      have hhas : HasSum (fun n : ℕ ↦ c n * z ^ n) (F z) :=
        (Complex.hasSum_taylorSeries_on_ball hF hz1).congr_fun fun n ↦ by
          simp only [c, sub_zero, smul_eq_mul, div_eq_inv_mul]; ring
      exact hhas.tendsto_sum_nat.star.mul hhas.tendsto_sum_nat
  have hsum_eval : ∀ N : ℕ, ∫ z, star (S N z) * S N z ∂μr =
      ∑ n ∈ Finset.range N,
        ((‖c n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2) : ℝ) : ℂ) := fun N ↦ by
    have hint_mon : ∀ m n : ℕ,
        Integrable (fun z : ℂ ↦ (star (c m) * c n) * (star (z ^ m) * z ^ n)) μr := fun m n ↦ by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        (‖star (c m) * c n‖ * r ^ (m + n))
        (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_)
      have hzr : ‖z‖ ≤ r := (mem_ball_zero_iff.mp hz).le
      calc
        ‖(star (c m) * c n) * (star (z ^ m) * z ^ n)‖
            = ‖star (c m) * c n‖ * (‖z‖ ^ m * ‖z‖ ^ n) := by
              rw [norm_mul]; congr 1; rw [norm_mul, norm_star, norm_pow, norm_pow]
        _ ≤ ‖star (c m) * c n‖ * r ^ (m + n) := by
            rw [pow_add]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzr m)
                (pow_le_pow_left₀ (norm_nonneg _) hzr n) (pow_nonneg (norm_nonneg _) _)
                (pow_nonneg hr0 _)) (norm_nonneg _)
    have hexpand : (fun z : ℂ ↦ star (S N z) * S N z) =
        fun z ↦ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (star (c m) * c n) * (star (z ^ m) * z ^ n) := funext fun z ↦ by
      dsimp only [S]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [star_mul]
      ring
    rw [hexpand, integral_finsetSum _ fun m _ ↦
      integrable_finsetSum _ fun n _ ↦ hint_mon m n]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [integral_finsetSum _ fun n _ ↦ hint_mon m n]
    have hdiag : ∀ n ∈ Finset.range N,
        ∫ z, (star (c m) * c n) * (star (z ^ m) * z ^ n) ∂μr =
          if m = n then ((‖c n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2) : ℝ) : ℂ) else 0 := by
      intro n _
      rw [integral_const_mul]
      change (star (c m) * c n) *
        ∫ z in ball (0 : ℂ) r, star (z ^ m) * z ^ n ∂Complex.diskAreaMeasure = _
      rw [Complex.setIntegral_star_pow_mul_pow_diskAreaMeasure hr0 hr1.le m n]
      split_ifs with hmn
      · subst hmn
        have hcc : star (c m) * c m = ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
        rw [hcc]
        push_cast
        ring
      · simp
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq]
    simp [hm]
  have hre : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2)) atTop
      (𝓝 (∫ z in ball (0 : ℂ) r, ‖F z‖ ^ 2 ∂Complex.diskAreaMeasure)) := by
    have hlim := Complex.continuous_re.tendsto _ |>.comp hdct
    have hL : (fun N : ℕ ↦ (∫ z, star (S N z) * S N z ∂μr).re) =
        fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2) := by
      funext N
      rw [hsum_eval N, Complex.re_sum]
      exact Finset.sum_congr rfl fun n _ ↦ Complex.ofReal_re _
    have hR : (∫ z, star (F z) * F z ∂μr).re =
        ∫ z in ball (0 : ℂ) r, ‖F z‖ ^ 2 ∂Complex.diskAreaMeasure := by
      have hfun : (fun z : ℂ ↦ star (F z) * F z) = fun z : ℂ ↦ ((‖F z‖ ^ 2 : ℝ) : ℂ) := by
        funext z
        rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      rw [hfun, integral_complex_ofReal, Complex.ofReal_re]
    simpa only [Function.comp_def, hL, hR] using hlim
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity) _).mpr hre

private lemma rk_mem_and_tendsto :
    (∀ k : ℕ, 0 ≤ 1 - 1 / ((k : ℝ) + 2) ∧ 1 - 1 / ((k : ℝ) + 2) < 1) ∧
      Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_le : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hdiv_pos : 0 < 1 / ((k : ℝ) + 2) := div_pos zero_lt_one (by linarith)
    exact ⟨by linarith, by linarith⟩
  · have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

/-- **Parseval's identity in $A^2(\mathbb{D})$**: the weighted squared norms of the Taylor
coefficients of `f : Complex.DiskBergmanSpace 2` sum to `‖f‖ ^ 2`. -/
theorem parseval_diskBergmanSpace_two (f : Complex.DiskBergmanSpace 2) :
    HasSum (fun n : ℕ ↦ ‖Complex.DiskBergmanSpace.taylorCoeffCLM 2 n f‖ ^ 2 * ((n : ℝ) + 1)⁻¹)
      (‖f‖ ^ 2) := by
  let a : ℕ → ℂ := fun n ↦ Complex.DiskBergmanSpace.taylorCoeffCLM 2 n f
  have hf_int : Integrable (fun z ↦ ‖f z‖ ^ 2) Complex.diskAreaMeasure := by
    simpa only [Real.rpow_two] using f.integrable_norm_rpow
  have hnorm_eq : ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure := by
    simpa only [Real.rpow_two] using f.norm_rpow_eq_integral
  have hr_eq : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      HasSum (fun n : ℕ ↦ ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2))
        (∫ z in ball (0 : ℂ) r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure) := fun {r} hr0 hr1 ↦ by
    have hraw := setIntegral_ball_norm_sq_eq_hasSum_of_differentiableOn f.differentiableOn hr0 hr1
    refine hraw.congr_fun fun n ↦ ?_
    have hc : iteratedDeriv n f 0 / (n.factorial : ℂ) = a n := by
      simp only [a, Complex.DiskBergmanSpace.taylorCoeffCLM_apply]
      ring
    rw [hc]
  have hfin_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ ≤ ‖f‖ ^ 2 := by
    intro N
    refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (by
      simpa using ((by fun_prop : Continuous fun r : ℝ ↦
        ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2)).tendsto
          1).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hsum_r := hr_eq hr0.le hr1
    calc
      ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2)
          ≤ ∫ z in ball (0 : ℂ) r, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure :=
            hsum_r.summable.sum_le_tsum _ (fun _ _ ↦ by positivity) |>.trans_eq hsum_r.tsum_eq
      _ ≤ ∫ z, ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure :=
          setIntegral_le_integral hf_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ = ‖f‖ ^ 2 := hnorm_eq.symm
  have hsumm : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹) :=
    summable_of_sum_range_le (fun n ↦ by positivity) hfin_le
  have hle : ∑' n : ℕ, ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ ≤ ‖f‖ ^ 2 :=
    hsumm.tsum_le_of_sum_range_le hfin_le
  let rk : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hrk_mem := rk_mem_and_tendsto.1
  have hrk_lim := rk_mem_and_tendsto.2
  have hge_k : ∀ k : ℕ,
      ∫ z in ball (0 : ℂ) (rk k), ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure ≤
        ∑' n : ℕ, ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ := fun k ↦ by
    have hsum_k := hr_eq (hrk_mem k).1 (hrk_mem k).2
    rw [← hsum_k.tsum_eq]
    refine hsum_k.summable.tsum_le_tsum (fun n ↦ ?_) hsumm
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (hrk_mem k).1 (hrk_mem k).2.le)
  have hlim_ball :
      Tendsto (fun k : ℕ ↦ ∫ z in ball (0 : ℂ) (rk k), ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure)
        atTop (𝓝 (‖f‖ ^ 2)) := by
    have hcongr : ∀ k : ℕ, ∫ z in ball (0 : ℂ) (rk k), ‖f z‖ ^ 2 ∂Complex.diskAreaMeasure =
        ∫ z, (ball (0 : ℂ) (rk k)).indicator (fun w ↦ ‖f w‖ ^ 2) z ∂Complex.diskAreaMeasure :=
      fun k ↦ (integral_indicator measurableSet_ball).symm
    simp_rw [hcongr, hnorm_eq]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖f z‖ ^ 2)
      (fun k ↦ (hf_int.aestronglyMeasurable.indicator measurableSet_ball)) hf_int
      (fun k ↦ Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ ball (0 : ℂ) (rk k)
        · simp [hz]
        · simp [hz]) ?_
    filter_upwards [Complex.ae_norm_lt_one_diskAreaMeasure] with z hz
    have hev : ∀ᶠ k in atTop, ‖z‖ < rk k := (tendsto_order.mp hrk_lim).1 ‖z‖ hz
    refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
    exact (indicator_of_mem (mem_ball_zero_iff.mpr hk) (fun w ↦ ‖f w‖ ^ 2)).symm
  have hge : ‖f‖ ^ 2 ≤ ∑' n : ℕ, ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ :=
    le_of_tendsto hlim_ball (Eventually.of_forall hge_k)
  have heq : ∑' n : ℕ, ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ = ‖f‖ ^ 2 := le_antisymm hle hge
  rw [← heq]
  exact hsumm.hasSum

/-- Every function `g : Complex.WeightedHardySpace β` with Bergman weight `β n = (n + 1)⁻¹`
belongs to `L^2(ℂ, Complex.diskAreaMeasure)`. -/
theorem memLp_of_weightedBergman {β : ℕ → ℝ} [Complex.IsDiscWeight β]
    (hβ : ∀ n : ℕ, β n = ((n : ℝ) + 1)⁻¹) (g : Complex.WeightedHardySpace β) :
    MemLp g (ENNReal.ofReal 2) Complex.diskAreaMeasure := by
  have haesm : AEStronglyMeasurable g Complex.diskAreaMeasure :=
    Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn g.continuousOn
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top haesm,
    ENNReal.toReal_ofReal (by norm_num)]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  let rk : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hrk_mem := rk_mem_and_tendsto.1
  have hrk_lim := rk_mem_and_tendsto.2
  let F : ℕ → ℂ → ℝ≥0∞ := fun k z ↦
    (ball (0 : ℂ) (rk k)).indicator (fun w ↦ ‖g w‖ₑ ^ (2 : ℝ)) z
  have hF_meas : ∀ k : ℕ, AEMeasurable (F k) Complex.diskAreaMeasure := fun k ↦
    ((haesm.eNorm.pow_const (2 : ℝ)).indicator measurableSet_ball)
  have hF_lim : ∀ᵐ z ∂Complex.diskAreaMeasure, ‖g z‖ₑ ^ (2 : ℝ) ≤ liminf (fun k ↦ F k z) atTop := by
    filter_upwards [Complex.ae_norm_lt_one_diskAreaMeasure] with z hz
    have hev : ∀ᶠ k in atTop, ‖z‖ < rk k := (tendsto_order.mp hrk_lim).1 ‖z‖ hz
    have htend : Tendsto (fun k ↦ F k z) atTop (𝓝 (‖g z‖ₑ ^ (2 : ℝ))) :=
      tendsto_const_nhds.congr' (hev.mono fun k hk ↦
        (indicator_of_mem (mem_ball_zero_iff.mpr hk) (fun w ↦ ‖g w‖ₑ ^ (2 : ℝ))).symm)
    exact htend.liminf_eq.ge
  have hF_le : ∀ k : ℕ,
      ∫⁻ z, F k z ∂Complex.diskAreaMeasure ≤ ENNReal.ofReal (‖g‖ ^ 2) := fun k ↦ by
    have hsum_k := setIntegral_ball_norm_sq_eq_hasSum_of_differentiableOn
      g.differentiableOn (hrk_mem k).1 (hrk_mem k).2
    have hle_real : ∫ z in ball (0 : ℂ) (rk k), ‖g z‖ ^ 2 ∂Complex.diskAreaMeasure ≤ ‖g‖ ^ 2 := by
      rw [← hsum_k.tsum_eq, g.norm_sq_eq_tsum]
      refine hsum_k.summable.tsum_le_tsum (fun n ↦ ?_) g.summable_norm_sq_mul
      rw [← g.coeff_eq_iteratedDeriv n]
      calc
        ‖g.coeff n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * rk k ^ (2 * n + 2)
            ≤ ‖g.coeff n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ :=
              mul_le_of_le_one_right (by positivity)
                (pow_le_one₀ (hrk_mem k).1 (hrk_mem k).2.le)
        _ = ‖g.coeff n‖ ^ 2 * β n := by rw [hβ n]
    have hint_k :
        IntegrableOn (fun z : ℂ ↦ ‖g z‖ ^ 2) (ball (0 : ℂ) (rk k)) Complex.diskAreaMeasure := by
      have hsub : closedBall (0 : ℂ) (rk k) ⊆ ball (0 : ℂ) 1 :=
        closedBall_subset_ball (hrk_mem k).2
      obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : ℂ) (rk k)).exists_bound_of_continuousOn
        (g.continuousOn.mono hsub)
      refine Integrable.of_bound
        ((g.continuousOn.mono (ball_subset_ball (hrk_mem k).2.le)).norm.pow 2
          |>.aestronglyMeasurable isOpen_ball.measurableSet) (Mg ^ 2) ?_
      refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hMg z (ball_subset_closedBall hz)) 2
    have hlint_eq : ∫⁻ z, F k z ∂Complex.diskAreaMeasure =
        ENNReal.ofReal (∫ z in ball (0 : ℂ) (rk k), ‖g z‖ ^ 2 ∂Complex.diskAreaMeasure) := by
      rw [← integral_indicator measurableSet_ball,
        ofReal_integral_eq_lintegral_ofReal (hint_k.integrable_indicator measurableSet_ball)
          (Eventually.of_forall (indicator_nonneg fun _ _ ↦ sq_nonneg _))]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ ball (0 : ℂ) (rk k)
      · simp only [F, indicator_of_mem hz, ← ofReal_norm]
        norm_cast
        rw [ENNReal.ofReal_pow (norm_nonneg _)]
      · simp [F, indicator_of_notMem hz]
    rw [hlint_eq]
    exact ENNReal.ofReal_le_ofReal hle_real
  calc
    ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂Complex.diskAreaMeasure
        ≤ ∫⁻ z, liminf (fun k ↦ F k z) atTop ∂Complex.diskAreaMeasure := lintegral_mono_ae hF_lim
    _ ≤ liminf (fun k ↦ ∫⁻ z, F k z ∂Complex.diskAreaMeasure) atTop := lintegral_liminf_le' hF_meas
    _ ≤ ENNReal.ofReal (‖g‖ ^ 2) :=
        liminf_le_of_frequently_le' (Eventually.of_forall hF_le).frequently
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma bergmanCoeff_eq_iteratedDeriv (f : Complex.DiskBergmanSpace 2) (n : ℕ) :
    iteratedDeriv n f 0 / (n.factorial : ℂ) =
      Complex.DiskBergmanSpace.taylorCoeffCLM 2 n f := by
  simp only [Complex.DiskBergmanSpace.taylorCoeffCLM_apply]
  ring

private lemma norm_ofHolomorphicOn_bergman {β : ℕ → ℝ} [Complex.IsDiscWeight β]
    (hβ : ∀ n : ℕ, β n = ((n : ℝ) + 1)⁻¹) (f : Complex.DiskBergmanSpace 2)
    (hsum : Summable (fun n : ℕ ↦ ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * β n)) :
    ‖Complex.WeightedHardySpace.ofHolomorphicOn (β := β) f f.differentiableOn hsum‖ =
      ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Complex.WeightedHardySpace.norm_sq_eq_tsum]
  conv_rhs => rw [← (parseval_diskBergmanSpace_two f).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.WeightedHardySpace.coeff_ofHolomorphicOn, bergmanCoeff_eq_iteratedDeriv, hβ n]

/-- Canonical complex-linear isometric equivalence between `Complex.WeightedHardySpace β`
(when `∀ n : ℕ, β n = ((n : ℝ) + 1)⁻¹`) and `Complex.DiskBergmanSpace 2`, preserving pointwise
function values on `ℂ` and Taylor coefficients at `0`. -/
def weightedBergmanEquiv {β : ℕ → ℝ} [Complex.IsDiscWeight β]
    (hβ : ∀ n : ℕ, β n = ((n : ℝ) + 1)⁻¹) :
    Complex.WeightedHardySpace β ≃ₗᵢ[ℂ] Complex.DiskBergmanSpace 2 where
  toFun g :=
    Complex.DiskBergmanSpace.mkOfDifferentiableOn 2 g g.differentiableOn
      (memLp_of_weightedBergman hβ g)
  invFun f :=
    Complex.WeightedHardySpace.ofHolomorphicOn f f.differentiableOn
      ((parseval_diskBergmanSpace_two f).summable.congr fun n ↦ by
        rw [bergmanCoeff_eq_iteratedDeriv, hβ n])
  left_inv g := Complex.WeightedHardySpace.ext fun z hz ↦ by
    rw [Complex.WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz,
      Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 _ _ _ hz]
  right_inv f := Complex.DiskBergmanSpace.ext fun z hz ↦ by
    rw [Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 _ _ _ hz,
      Complex.WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz]
  map_add' g₁ g₂ := Complex.DiskBergmanSpace.ext fun z hz ↦ by
    rw [Complex.DiskBergmanSpace.add_apply,
      Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 _ _ _ hz,
      Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 _ _ _ hz,
      Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 _ _ _ hz,
      Complex.WeightedHardySpace.add_apply]
  map_smul' c g := Complex.DiskBergmanSpace.ext fun z hz ↦ by
    rw [RingHom.id_apply, Complex.DiskBergmanSpace.smul_apply,
      Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 _ _ _ hz,
      Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 _ _ _ hz,
      Complex.WeightedHardySpace.smul_apply]
  norm_map' g := by
    let F : Complex.DiskBergmanSpace 2 :=
      Complex.DiskBergmanSpace.mkOfDifferentiableOn 2 g g.differentiableOn
        (memLp_of_weightedBergman hβ g)
    have hsumF : Summable (fun n : ℕ ↦ ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ ^ 2 * β n) :=
      (parseval_diskBergmanSpace_two F).summable.congr fun n ↦ by
        rw [bergmanCoeff_eq_iteratedDeriv, hβ n]
    have hFg :
        Complex.WeightedHardySpace.ofHolomorphicOn (β := β) F F.differentiableOn hsumF = g :=
      Complex.WeightedHardySpace.ext fun z hz ↦ by
        rw [Complex.WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz,
          Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 _ _ _ hz]
    change ‖F‖ = ‖g‖
    exact (norm_ofHolomorphicOn_bergman hβ F hsumF).symm.trans (congrArg norm hFg)

/-- `weightedBergmanEquiv` preserves pointwise function values on `ℂ`. -/
@[simp]
theorem weightedBergmanEquiv_apply_fun {β : ℕ → ℝ} [Complex.IsDiscWeight β]
    (hβ : ∀ n : ℕ, β n = ((n : ℝ) + 1)⁻¹) (f : Complex.WeightedHardySpace β) (z : ℂ) :
    weightedBergmanEquiv hβ f z = f z := by
  change (Complex.DiskBergmanSpace.mkOfDifferentiableOn 2 (f : ℂ → ℂ) f.differentiableOn
    (memLp_of_weightedBergman hβ f)) z = f z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 _ _ _ hz]
  · rw [Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_notMem 2 _ _ _ hz,
      f.eq_zero_of_notMem hz]

/-- `(weightedBergmanEquiv hβ).symm` preserves pointwise function values on `ℂ`. -/
@[simp]
theorem weightedBergmanEquiv_symm_apply_fun {β : ℕ → ℝ} [Complex.IsDiscWeight β]
    (hβ : ∀ n : ℕ, β n = ((n : ℝ) + 1)⁻¹) (f : Complex.DiskBergmanSpace 2) (z : ℂ) :
    (weightedBergmanEquiv hβ).symm f z = f z := by
  change (Complex.WeightedHardySpace.ofHolomorphicOn (β := β)
    (f : ℂ → ℂ) f.differentiableOn _) z = f z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact Complex.WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz
  · rw [Complex.WeightedHardySpace.ofHolomorphicOn_apply_of_notMem _ _ _ hz,
      f.apply_of_notMem hz]

/-- `(weightedBergmanEquiv hβ).symm` identifies Taylor coefficients with `taylorCoeffCLM`. -/
@[simp]
theorem coeff_weightedBergmanEquiv_symm {β : ℕ → ℝ} [Complex.IsDiscWeight β]
    (hβ : ∀ n : ℕ, β n = ((n : ℝ) + 1)⁻¹) (f : Complex.DiskBergmanSpace 2) (n : ℕ) :
    ((weightedBergmanEquiv hβ).symm f).coeff n =
      Complex.DiskBergmanSpace.taylorCoeffCLM 2 n f := by
  change (Complex.WeightedHardySpace.ofHolomorphicOn (β := β)
    (f : ℂ → ℂ) f.differentiableOn _).coeff n = Complex.DiskBergmanSpace.taylorCoeffCLM 2 n f
  rw [Complex.WeightedHardySpace.coeff_ofHolomorphicOn, bergmanCoeff_eq_iteratedDeriv]

/-- `weightedBergmanEquiv hβ` preserves Taylor coefficients at `0`. -/
theorem taylorCoeffCLM_weightedBergmanEquiv {β : ℕ → ℝ} [Complex.IsDiscWeight β]
    (hβ : ∀ n : ℕ, β n = ((n : ℝ) + 1)⁻¹) (f : Complex.WeightedHardySpace β) (n : ℕ) :
    Complex.DiskBergmanSpace.taylorCoeffCLM 2 n (weightedBergmanEquiv hβ f) = f.coeff n := by
  have h := coeff_weightedBergmanEquiv_symm hβ (weightedBergmanEquiv hβ f) n
  rw [(weightedBergmanEquiv hβ).symm_apply_apply f] at h
  exact h.symm

end Papers.arxiv_2207_08368
