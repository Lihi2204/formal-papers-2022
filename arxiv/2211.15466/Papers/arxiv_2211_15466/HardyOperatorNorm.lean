module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Hutter, Thomas Allard, Helmut
   Bölcskei, "Metric entropy of causal, discrete-time LTI systems", arXiv:2211.15466,
   https://arxiv.org/abs/2211.15466. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15466.HardyZTransform

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Hardy Multiplication Operators and $\ell^2$ Operator Norm Equivalence

This module formalizes Theorems B.2 and B.3 of Clemens Hutter, Thomas Allard, and Helmut Bölcskei,
*Metric entropy of causal, discrete-time LTI systems* (`arXiv:2211.15466`).

## Main declarations

* `Papers.«arxiv-2211.15466».hardyTwoNorm_mul_le`,
  `Papers.«arxiv-2211.15466».IsInHardyInfty.mul_isInHardyTwo`: boundedness of multiplication by
  $K \in \mathcal{H}^\infty$ on $\mathcal{H}^2$.
* `Papers.«arxiv-2211.15466».hardyInftyNorm_eq_sSup_hardyTwo_ratio`: Theorem B.2, identifying
  $\|K\|_{\mathcal{H}^\infty}$ with the $\mathcal{H}^2$ multiplication operator norm.
* `Papers.«arxiv-2211.15466».hardyInftyNorm_sub_eq_sSup_lpTwo_unit`,
  `Papers.«arxiv-2211.15466».hardyInftyNorm_sub_eq_sSup_real_lpTwo_unit`: Theorem B.3, identifying
  $\|K - K'\|_{\mathcal{H}^\infty}$ with the $\ell^2$ operator norm of $(k - k') * \cdot$.

## Source correspondence

* `main.tex` (`arXiv:2211.15466`):
  - `\label{thm:opNorm_eq_infty}`: `hardyInftyNorm_eq_sSup_hardyTwo_ratio`.
  - `\label{thm:norm_equivalence}`: `hardyInftyNorm_sub_eq_sSup_lpTwo_unit`,
    `hardyInftyNorm_sub_eq_sSup_real_lpTwo_unit`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_15466

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section HardySpaces

/-! ### Multiplication Operators on $\mathcal{H}^2$ and Operator Norm Identity
(`\label{thm:opNorm_eq_infty}`) -/

lemma hardyTwoNorm_mul_le {K X : ℂ → ℂ} (hK : IsInHardyInfty K) (hX : IsInHardyTwo X) :
    hardyTwoNorm (K * X) ≤ hardyInftyNorm K * hardyTwoNorm X := by
  have hM0 : 0 ≤ hardyInftyNorm K := hardyInftyNorm_nonneg K
  have hsq : hardyTwoNormSq (K * X) ≤ (hardyInftyNorm K) ^ 2 * hardyTwoNormSq X := by
    refine csSup_le ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩
    rcases hX with ⟨⟨x, hx, heqX⟩, hX_bdd⟩
    have hball : ∀ θ : ℝ, ((r : ℂ) * Complex.exp (Complex.I * θ)) ∈ Metric.ball (0 : ℂ) 1 := by
      intro θ
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    have hX_cont' : Continuous (fun θ : ℝ ↦ X ((r : ℂ) * Complex.exp (Complex.I * θ))) :=
      ((continuousOn_zTransform hx).congr heqX).comp_continuous
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))) hball
    have hK_cont : Continuous (fun θ : ℝ ↦ K ((r : ℂ) * Complex.exp (Complex.I * θ))) :=
      hK.continuousOn_ball.comp_continuous
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))) hball
    have hKX_cont : Continuous (fun θ : ℝ ↦
        ‖(K * X) ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) :=
      (hK_cont.mul hX_cont').norm.pow 2
    have hX_norm_cont : Continuous (fun θ : ℝ ↦
        (hardyInftyNorm K) ^ 2 * ‖X ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) :=
      continuous_const.mul (hX_cont'.norm.pow 2)
    have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖(K * X) ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (hardyInftyNorm K) ^ 2 * ‖X ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (hKX_cont.intervalIntegrable 0 (2 * Real.pi))
        (hX_norm_cont.intervalIntegrable 0 (2 * Real.pi)) fun θ _ ↦ ?_
      simp only [Pi.mul_apply, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_hardyInftyNorm hK (hball θ)) 2)
        (sq_nonneg _)
    calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖(K * X) ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2
        ≤ (2 * Real.pi)⁻¹ * ((hardyInftyNorm K) ^ 2 *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖X ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) := by
          rw [← intervalIntegral.integral_const_mul ((hardyInftyNorm K) ^ 2)]
          exact mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (hardyInftyNorm K) ^ 2 * ((2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖X ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) := by
          ring
      _ ≤ (hardyInftyNorm K) ^ 2 * hardyTwoNormSq X :=
          mul_le_mul_of_nonneg_left (le_csSup hX_bdd ⟨r, ⟨hr0, hr1⟩, rfl⟩) (sq_nonneg _)
  rw [hardyTwoNorm_def, hardyTwoNorm_def]
  calc Real.sqrt (hardyTwoNormSq (K * X))
      ≤ Real.sqrt ((hardyInftyNorm K) ^ 2 * hardyTwoNormSq X) := Real.sqrt_le_sqrt hsq
    _ = hardyInftyNorm K * Real.sqrt (hardyTwoNormSq X) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM0]

lemma IsInHardyInfty.mul_isInHardyTwo {K X : ℂ → ℂ} (hK : IsInHardyInfty K)
    (hX : IsInHardyTwo X) :
    IsInHardyTwo (K * X) := by
  rcases hK with ⟨⟨k, hk, heqK⟩, hK_bdd⟩
  rcases hX with ⟨⟨x, hx, heqX⟩, hX_bdd⟩
  have hKX_eq : EqOn (K * X) (zTransform (causalConv k x)) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    simp only [Pi.mul_apply, heqK hz, heqX hz, zTransform_causalConv hk hx hz]
  have h_r_le : ∀ r : ℝ, 0 < r → r < 1 →
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖(K * X) ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 ≤
        (hardyInftyNorm K) ^ 2 * hardyTwoNormSq X := by
    intro r hr0 hr1
    have hball : ∀ θ : ℝ, ((r : ℂ) * Complex.exp (Complex.I * θ)) ∈ Metric.ball (0 : ℂ) 1 := by
      intro θ
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    have hX_cont' : Continuous (fun θ : ℝ ↦ X ((r : ℂ) * Complex.exp (Complex.I * θ))) :=
      ((continuousOn_zTransform hx).congr heqX).comp_continuous
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))) hball
    have hK_cont : Continuous (fun θ : ℝ ↦ K ((r : ℂ) * Complex.exp (Complex.I * θ))) :=
      (IsInHardyInfty.continuousOn_ball ⟨⟨k, hk, heqK⟩, hK_bdd⟩).comp_continuous
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))) hball
    have hKX_cont : Continuous (fun θ : ℝ ↦
        ‖(K * X) ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) :=
      (hK_cont.mul hX_cont').norm.pow 2
    have hX_norm_cont : Continuous (fun θ : ℝ ↦
        (hardyInftyNorm K) ^ 2 * ‖X ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) :=
      continuous_const.mul (hX_cont'.norm.pow 2)
    calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖(K * X) ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2
        ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (hardyInftyNorm K) ^ 2 * ‖X ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (hKX_cont.intervalIntegrable 0 (2 * Real.pi))
            (hX_norm_cont.intervalIntegrable 0 (2 * Real.pi)) fun θ _ ↦ ?_)
            (by positivity)
          simp only [Pi.mul_apply, norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _)
              (norm_apply_le_hardyInftyNorm ⟨⟨k, hk, heqK⟩, hK_bdd⟩ (hball θ)) 2)
            (sq_nonneg _)
      _ = (hardyInftyNorm K) ^ 2 * ((2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖X ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) := by
          rw [intervalIntegral.integral_const_mul ((hardyInftyNorm K) ^ 2)]; ring
      _ ≤ (hardyInftyNorm K) ^ 2 * hardyTwoNormSq X :=
          mul_le_mul_of_nonneg_left (le_csSup hX_bdd ⟨r, ⟨hr0, hr1⟩, rfl⟩) (sq_nonneg _)
  have hBdd : BddAbove ((fun r : ℝ ↦ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖(K * X) ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) '' Set.Ioo (0 : ℝ) 1) := by
    refine ⟨(hardyInftyNorm K) ^ 2 * hardyTwoNormSq X, ?_⟩
    rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩
    exact h_r_le r hr0 hr1
  have hk2 : Memℓp k 2 := by
    refine (isInHardyTwo_zTransform_iff_memℓp hk).mp
      ⟨⟨k, hk, fun _ _ ↦ rfl⟩, ⟨(hardyInftyNorm K) ^ 2, ?_⟩⟩
    rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩
    dsimp only
    have hball : ∀ θ : ℝ, ((r : ℂ) * Complex.exp (Complex.I * θ)) ∈ Metric.ball (0 : ℂ) 1 := by
      intro θ
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖zTransform k ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2
        ≤ (2 * Real.pi)⁻¹ * ∫ _θ in (0 : ℝ)..(2 * Real.pi), (hardyInftyNorm K) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcont : Continuous (fun θ : ℝ ↦
              ‖zTransform k ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) :=
            ((continuousOn_zTransform hk).comp_continuous
              (continuous_const.mul (Complex.continuous_exp.comp
                (continuous_const.mul Complex.continuous_ofReal))) hball).norm.pow 2
          refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (hcont.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const fun θ _ ↦ ?_
          rw [← heqK (hball θ)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_apply_le_hardyInftyNorm ⟨⟨k, hk, heqK⟩, hK_bdd⟩ (hball θ)) 2
      _ = (hardyInftyNorm K) ^ 2 := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi]
  have hx2 : Memℓp x 2 :=
    (isInHardyTwo_zTransform_iff_memℓp hx).mp
      ⟨⟨x, hx, fun _ _ ↦ rfl⟩, ⟨hardyTwoNormSq X, ?_⟩⟩
  · have hk_sum2 : Summable (fun τ : ℕ ↦ ‖k τ‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hk2.summable (by norm_num)
    have hx_sum2 : Summable (fun τ : ℕ ↦ ‖x τ‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hx2.summable (by norm_num)
    have hconv_inf : Memℓp (causalConv k x) ⊤ := by
      refine memℓp_infty ⟨Real.sqrt ((∑' τ : ℕ, ‖k τ‖ ^ 2) * (∑' τ : ℕ, ‖x τ‖ ^ 2)), ?_⟩
      rintro _ ⟨t, rfl⟩
      rw [Real.le_sqrt (norm_nonneg _) (by positivity), causalConv_def]
      calc ‖∑ τ ∈ Finset.range (t + 1), k τ * x (t - τ)‖ ^ 2
          ≤ (∑ τ ∈ Finset.range (t + 1), ‖k τ‖ * ‖x (t - τ)‖) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            simpa only [norm_mul] using norm_sum_le (Finset.range (t + 1)) fun τ ↦ k τ * x (t - τ)
        _ ≤ (∑ τ ∈ Finset.range (t + 1), ‖k τ‖ ^ 2) *
              (∑ τ ∈ Finset.range (t + 1), ‖x (t - τ)‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (t + 1))
              (fun τ ↦ ‖k τ‖) (fun τ ↦ ‖x (t - τ)‖)
        _ ≤ (∑' τ : ℕ, ‖k τ‖ ^ 2) * (∑' τ : ℕ, ‖x τ‖ ^ 2) := by
            refine mul_le_mul (hk_sum2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) ?_
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
            have hsub : (∑ τ ∈ Finset.range (t + 1), ‖x (t - τ)‖ ^ 2) =
                ∑ s ∈ Finset.range (t + 1), ‖x s‖ ^ 2 := by
              refine Finset.sum_bij (fun τ _ ↦ t - τ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
              · intro τ hτ; rw [Finset.mem_range] at hτ ⊢; omega
              · intro τ₁ hτ₁ τ₂ hτ₂ h; rw [Finset.mem_range] at hτ₁ hτ₂; omega
              · intro s hs; rw [Finset.mem_range] at hs
                exact ⟨t - s, Finset.mem_range.mpr (by omega), by omega⟩
            rw [hsub]
            exact hx_sum2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    have hconv_mem2 : Memℓp (causalConv k x) 2 := by
      refine memℓp_gen' (C := (hardyInftyNorm K) ^ 2 * hardyTwoNormSq X) fun s ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
      have hfin_le : ∀ r : ℝ, 0 < r → r < 1 →
          ∑ t ∈ Finset.range N, ‖causalConv k x t‖ ^ 2 * r ^ (2 * t) ≤
            (hardyInftyNorm K) ^ 2 * hardyTwoNormSq X := by
        intro r hr0 hr1
        have hball : ∀ θ : ℝ, ((r : ℂ) * Complex.exp (Complex.I * θ)) ∈ Metric.ball (0 : ℂ) 1 := by
          intro θ
          rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hr1
        have hsum_sq : Summable (fun t : ℕ ↦ ‖causalConv k x t‖ ^ 2 * r ^ (2 * t)) := by
          obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hconv_inf
          have hr2 : r ^ 2 < 1 := by nlinarith
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_)
            ((summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_left (C ^ 2))
          rw [pow_mul]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC ⟨t, rfl⟩) 2)
            le_rfl (pow_nonneg (sq_nonneg r) t) (sq_nonneg C)
        calc ∑ t ∈ Finset.range N, ‖causalConv k x t‖ ^ 2 * r ^ (2 * t)
            ≤ ∑' t : ℕ, ‖causalConv k x t‖ ^ 2 * r ^ (2 * t) :=
              hsum_sq.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
          _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ‖zTransform (causalConv k x) ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 :=
              (circle_parseval_zTransform hconv_inf hr0 hr1).symm
          _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ‖(K * X) ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 := by
              congr 1
              refine intervalIntegral.integral_congr fun θ _ ↦ ?_
              rw [hKX_eq (hball θ)]
          _ ≤ (hardyInftyNorm K) ^ 2 * hardyTwoNormSq X :=
              h_r_le r hr0 hr1
      have htendsto : Tendsto (fun r : ℝ ↦
          ∑ t ∈ Finset.range N, ‖causalConv k x t‖ ^ 2 * r ^ (2 * t))
          (𝓝[<] 1) (𝓝 (∑ t ∈ Finset.range N, ‖causalConv k x t‖ ^ 2)) := by
        have hcont : Continuous (fun r : ℝ ↦
            ∑ t ∈ Finset.range N, ‖causalConv k x t‖ ^ 2 * r ^ (2 * t)) := by fun_prop
        simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
          ∑ t ∈ Finset.range N, ‖causalConv k x t‖ ^ 2 * r ^ (2 * t) ≤
            (hardyInftyNorm K) ^ 2 * hardyTwoNormSq X := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        exact hfin_le r hr.1 hr.2
      exact (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ sq_nonneg _).trans
        (le_of_tendsto htendsto hev)
    exact ⟨⟨causalConv k x, hconv_mem2.of_exponent_ge le_top, hKX_eq⟩, hBdd⟩
  · rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩
    dsimp only
    have hc : ∀ θ : ℝ, zTransform x ((r : ℂ) * Complex.exp (Complex.I * θ)) =
        X ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
      intro θ
      refine (heqX ?_).symm
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    simp only [hc]
    exact le_csSup hX_bdd ⟨r, ⟨hr0, hr1⟩, rfl⟩

/-- **Theorem B.2** (`\label{thm:opNorm_eq_infty}`): for every $K \in \mathcal{H}^\infty$,
$$\|K\|_{\mathcal{H}^\infty} = \sup_{X \in \mathcal{H}^2,\, X \neq 0}
\frac{\|K X\|_{\mathcal{H}^2}}{\|X\|_{\mathcal{H}^2}}.$$ -/
theorem hardyInftyNorm_eq_sSup_hardyTwo_ratio {K : ℂ → ℂ} (hK : IsInHardyInfty K) :
    hardyInftyNorm K = sSup ((fun X : ℂ → ℂ ↦ hardyTwoNorm (K * X) / hardyTwoNorm X) ''
      { X | IsInHardyTwo X ∧ hardyTwoNorm X ≠ 0 }) := by
  have hX0_in : IsInHardyTwo (zTransform deltaZero) :=
    (isInHardyTwo_zTransform_iff_memℓp (memℓp_deltaZero ⊤)).mpr (memℓp_deltaZero 2)
  have hX0_norm : hardyTwoNorm (zTransform deltaZero) = 1 := by
    have h1 : (zTransform deltaZero : ℂ → ℂ) =
        zTransform (⟨deltaZero, memℓp_deltaZero 2⟩ : lp (fun _ : ℕ ↦ ℂ) 2) := rfl
    rw [h1, hardyTwoNorm_zTransform_eq_norm_lp]
    have hsq : ‖(⟨deltaZero, memℓp_deltaZero 2⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2 = 1 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
        (⟨deltaZero, memℓp_deltaZero 2⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      rw [h, tsum_eq_single 0]
      · simp [deltaZero_apply]
      · intro t ht; simp [deltaZero_apply, ht]
    nlinarith [norm_nonneg (⟨deltaZero, memℓp_deltaZero 2⟩ : lp (fun _ : ℕ ↦ ℂ) 2)]
  have hnonempty : ((fun X : ℂ → ℂ ↦ hardyTwoNorm (K * X) / hardyTwoNorm X) ''
      { X | IsInHardyTwo X ∧ hardyTwoNorm X ≠ 0 }).Nonempty :=
    ⟨hardyTwoNorm (K * zTransform deltaZero) / hardyTwoNorm (zTransform deltaZero),
      ⟨zTransform deltaZero, ⟨hX0_in, by simp [hX0_norm]⟩, rfl⟩⟩
  set M : ℝ := sSup ((fun X : ℂ → ℂ ↦ hardyTwoNorm (K * X) / hardyTwoNorm X) ''
    { X | IsInHardyTwo X ∧ hardyTwoNorm X ≠ 0 })
  have hM_le : M ≤ hardyInftyNorm K := by
    refine csSup_le hnonempty ?_
    rintro _ ⟨X, ⟨hX, hXne⟩, rfl⟩
    rw [div_le_iff₀ (lt_of_le_of_ne (hardyTwoNorm_nonneg X) hXne.symm)]
    exact hardyTwoNorm_mul_le hK hX
  have hM0 : 0 ≤ M := by
    refine (div_nonneg (hardyTwoNorm_nonneg (K * zTransform deltaZero))
      (hardyTwoNorm_nonneg (zTransform deltaZero))).trans (le_csSup ?_ ?_)
    · exact ⟨hardyInftyNorm K, by
        rintro _ ⟨X, ⟨hX, hXne⟩, rfl⟩
        rw [div_le_iff₀ (lt_of_le_of_ne (hardyTwoNorm_nonneg X) hXne.symm)]
        exact hardyTwoNorm_mul_le hK hX⟩
    · exact ⟨zTransform deltaZero, ⟨hX0_in, by simp [hX0_norm]⟩, rfl⟩
  have hK_le : hardyInftyNorm K ≤ M := by
    by_contra! hlt
    have hball_ne : ((fun z ↦ ‖K z‖) '' Metric.ball (0 : ℂ) 1).Nonempty :=
      ⟨‖K 0‖, ⟨0, mem_ball_self zero_lt_one, rfl⟩⟩
    obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hz₀_gt⟩ := exists_lt_of_lt_csSup hball_ne hlt
    have hexists_pos : ∃ r' ∈ Set.Ioo (0 : ℝ) 1, ∃ θ₀ : ℝ,
        M < ‖K ((r' : ℂ) * Complex.exp (Complex.I * θ₀))‖ := by
      by_cases hz0 : z₀ = 0
      · subst hz0
        obtain ⟨δ₀, hδ₀, hcont0⟩ := Metric.continuousWithinAt_iff.mp
          (hK.continuousOn_ball 0 hz₀) ((‖K 0‖ - M) / 2) (by linarith)
        set r' : ℝ := min (1 / 2) (δ₀ / 2)
        have hr'0 : 0 < r' := lt_min (by norm_num) (by positivity)
        have hr'1 : r' < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hball' : (r' : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr'0.le]; exact hr'1
        have hdist' : dist (r' : ℂ) 0 < δ₀ := by
          rw [dist_zero_right, norm_real, Real.norm_of_nonneg hr'0.le]
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hclose := hcont0 hball' hdist'
        rw [dist_eq_norm] at hclose
        refine ⟨r', ⟨hr'0, hr'1⟩, 0, ?_⟩
        simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
        have : ‖K 0‖ - ‖K (r' : ℂ)‖ ≤ ‖K (r' : ℂ) - K 0‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le _ _
        linarith
      · have hr'0 : 0 < ‖z₀‖ := norm_pos_iff.mpr hz0
        rw [mem_ball_zero_iff] at hz₀
        refine ⟨‖z₀‖, ⟨hr'0, hz₀⟩, Complex.arg z₀, ?_⟩
        have hpolar : ((‖z₀‖ : ℂ) * Complex.exp (Complex.I * Complex.arg z₀)) = z₀ := by
          rw [mul_comm Complex.I]
          exact Complex.norm_mul_exp_arg_mul_I z₀
        rw [hpolar]
        exact hz₀_gt
    obtain ⟨r', ⟨hr'0, hr'1⟩, θ₀, hgt⟩ := hexists_pos
    set ε : ℝ := (‖K ((r' : ℂ) * Complex.exp (Complex.I * θ₀))‖ - M) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hθ_cont : Continuous (fun θ : ℝ ↦ ‖K ((r' : ℂ) * Complex.exp (Complex.I * θ))‖) :=
      (hK.continuousOn_ball.comp_continuous
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))) fun θ ↦ by
          simp only [Pi.mul_apply, Function.comp_apply]
          rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr'0.le,
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hr'1).norm
    obtain ⟨δ, hδ, hθ_close⟩ := Metric.continuousAt_iff.mp hθ_cont.continuousAt ε hε
    set δ' : ℝ := min (δ / 2) (Real.pi / 2)
    have hδ'0 : 0 < δ' := lt_min (by positivity) (by positivity)
    -- Choose an interval inside `[0, 2π]` of length `δ'` where `‖K(r' e^{iθ})‖ ≥ M + ε`
    have hexists_int : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 2 * Real.pi ∧
        ∀ θ ∈ Set.Icc a b, M + ε ≤ ‖K ((r' : ℂ) * Complex.exp (Complex.I * θ))‖ := by
      -- Shift `θ₀` into `[0, 2π)` via `k = ⌊θ₀ / (2π)⌋`
      let k : ℤ := ⌊θ₀ / (2 * Real.pi)⌋
      set φ₀ : ℝ := θ₀ - (k : ℝ) * (2 * Real.pi)
      have hφ₀_ge : 0 ≤ φ₀ := by
        have h1 : (k : ℝ) * (2 * Real.pi) ≤ θ₀ :=
          (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le _)
        dsimp [φ₀]; linarith
      have hφ₀_lt : φ₀ < 2 * Real.pi := by
        have h1 : θ₀ < ((k : ℝ) + 1) * (2 * Real.pi) :=
          (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one _)
        dsimp [φ₀]; linarith
      have hper : ∀ θ : ℝ,
          K ((r' : ℂ) * Complex.exp (Complex.I * ((θ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ))) =
          K ((r' : ℂ) * Complex.exp (Complex.I * θ)) := by
        intro θ
        congr 2
        have harg : Complex.I * ((θ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
            Complex.I * (θ : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      by_cases hright : φ₀ + δ' ≤ 2 * Real.pi
      · refine ⟨φ₀, φ₀ + δ', hφ₀_ge, by linarith, hright, fun θ hθ ↦ ?_⟩
        have h1 : dist (θ + (k : ℝ) * (2 * Real.pi)) θ₀ < δ := by
          rw [Real.dist_eq]
          have : θ + (k : ℝ) * (2 * Real.pi) - θ₀ = θ - φ₀ := by dsimp [φ₀]; ring
          rw [this, abs_of_nonneg (by linarith [hθ.1])]
          have hδ'_le : δ' ≤ δ / 2 := min_le_left _ _
          linarith [hθ.2]
        have h2 := hθ_close h1
        rw [Real.dist_eq, hper θ, abs_sub_comm] at h2
        have : ‖K ((r' : ℂ) * Complex.exp (Complex.I * θ₀))‖ -
            ‖K ((r' : ℂ) * Complex.exp (Complex.I * θ))‖ < ε :=
          lt_of_le_of_lt (le_abs_self _) h2
        dsimp [ε] at *; linarith
      · push Not at hright
        have hleft : 0 ≤ φ₀ - δ' := by
          have : δ' ≤ Real.pi / 2 := min_le_right _ _
          linarith [Real.pi_pos]
        refine ⟨φ₀ - δ', φ₀, hleft, by linarith, hφ₀_lt.le, fun θ hθ ↦ ?_⟩
        have h1 : dist (θ + (k : ℝ) * (2 * Real.pi)) θ₀ < δ := by
          rw [Real.dist_eq]
          have : θ + (k : ℝ) * (2 * Real.pi) - θ₀ = θ - φ₀ := by dsimp [φ₀]; ring
          rw [this, abs_of_nonpos (by linarith [hθ.2])]
          have hδ'_le : δ' ≤ δ / 2 := min_le_left _ _
          linarith [hθ.1]
        have h2 := hθ_close h1
        rw [Real.dist_eq, hper θ, abs_sub_comm] at h2
        have : ‖K ((r' : ℂ) * Complex.exp (Complex.I * θ₀))‖ -
            ‖K ((r' : ℂ) * Complex.exp (Complex.I * θ))‖ < ε :=
          lt_of_le_of_lt (le_abs_self _) h2
        dsimp [ε] at *; linarith
    obtain ⟨a, b, ha0, hab, hb2pi, hlow⟩ := hexists_int
    -- Inductively bound `hardyTwoNorm (K ^ n * zTransform deltaZero) ≤ M ^ n`
    have hpow_in : ∀ n : ℕ, IsInHardyTwo (K ^ n * zTransform deltaZero) ∧
        hardyTwoNorm (K ^ n * zTransform deltaZero) ≤ M ^ n := by
      intro n
      induction n with
      | zero =>
        simp only [pow_zero, one_mul]
        exact ⟨hX0_in, by rw [hX0_norm]⟩
      | succ n ih =>
        have hmul_eq : K ^ (n + 1) * zTransform deltaZero = K * (K ^ n * zTransform deltaZero) := by
          ext z; simp [pow_succ']
        rw [hmul_eq]
        refine ⟨hK.mul_isInHardyTwo ih.1, ?_⟩
        by_cases hzero : hardyTwoNorm (K ^ n * zTransform deltaZero) = 0
        · have hle0 := (hardyTwoNorm_mul_le hK ih.1).trans
            (by rw [hzero, mul_zero])
          exact hle0.trans (pow_nonneg hM0 _)
        · have hratio : hardyTwoNorm (K * (K ^ n * zTransform deltaZero)) /
              hardyTwoNorm (K ^ n * zTransform deltaZero) ≤ M := by
            refine le_csSup ?_ ⟨K ^ n * zTransform deltaZero, ⟨ih.1, hzero⟩, rfl⟩
            exact ⟨hardyInftyNorm K, by
              rintro _ ⟨X, ⟨hX, hXne⟩, rfl⟩
              rw [div_le_iff₀ (lt_of_le_of_ne (hardyTwoNorm_nonneg X) hXne.symm)]
              exact hardyTwoNorm_mul_le hK hX⟩
          rw [div_le_iff₀ (lt_of_le_of_ne (hardyTwoNorm_nonneg _) (Ne.symm hzero))] at hratio
          calc hardyTwoNorm (K * (K ^ n * zTransform deltaZero))
              ≤ M * hardyTwoNorm (K ^ n * zTransform deltaZero) := hratio
            _ ≤ M * M ^ n := mul_le_mul_of_nonneg_left ih.2 hM0
            _ = M ^ (n + 1) := (pow_succ' M n).symm
    -- Now compare `(b - a) / (2π) * (M + ε) ^ (2n) ≤ M ^ (2n)` for large `n`
    have hgrowth : ∀ n : ℕ, ((b - a) / (2 * Real.pi)) * (M + ε) ^ (2 * n) ≤ M ^ (2 * n) := by
      intro n
      have hKn_cont : Continuous (fun θ : ℝ ↦
          ‖(K ^ n * zTransform deltaZero) ((r' : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) := by
        have hK_c : Continuous (fun θ : ℝ ↦ K ((r' : ℂ) * Complex.exp (Complex.I * θ))) :=
          hK.continuousOn_ball.comp_continuous
            (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))) fun θ ↦ by
              rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr'0.le,
                mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hr'1
        dsimp only [Pi.mul_apply, Pi.pow_apply]
        simp only [zTransform_deltaZero, mul_one]
        exact (hK_c.pow n).norm.pow 2
      have h1 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖(K ^ n * zTransform deltaZero) ((r' : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 ≤
          M ^ (2 * n) := by
        calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖(K ^ n * zTransform deltaZero) ((r' : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2
            ≤ hardyTwoNormSq (K ^ n * zTransform deltaZero) :=
              le_csSup (hpow_in n).1.2 ⟨r', ⟨hr'0, hr'1⟩, rfl⟩
          _ = (hardyTwoNorm (K ^ n * zTransform deltaZero)) ^ 2 :=
              (Real.sq_sqrt (hardyTwoNormSq_nonneg _)).symm
          _ ≤ (M ^ n) ^ 2 := pow_le_pow_left₀ (hardyTwoNorm_nonneg _) (hpow_in n).2 2
          _ = M ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]
      have h2 : ∫ θ in a..b, (M + ε) ^ (2 * n) ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖(K ^ n * zTransform deltaZero) ((r' : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 := by
        calc ∫ θ in a..b, (M + ε) ^ (2 * n)
            ≤ ∫ θ in a..b,
                ‖(K ^ n * zTransform deltaZero) ((r' : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 := by
              refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
                (hKn_cont.intervalIntegrable a b) fun θ hθ ↦ ?_
              simp only [Pi.mul_apply, Pi.pow_apply, zTransform_deltaZero, mul_one, norm_pow,
                ← pow_mul, mul_comm n 2]
              exact pow_le_pow_left₀ (by positivity) (hlow θ hθ) (2 * n)
          _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ‖(K ^ n * zTransform deltaZero) ((r' : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 := by
              exact intervalIntegral.integral_mono_interval ha0 hab.le hb2pi
                (ae_of_all _ fun _ ↦ sq_nonneg _) (hKn_cont.intervalIntegrable 0 (2 * Real.pi))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      calc ((b - a) / (2 * Real.pi)) * (M + ε) ^ (2 * n)
          = (2 * Real.pi)⁻¹ * ((b - a) * (M + ε) ^ (2 * n)) := by ring
        _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖(K ^ n * zTransform deltaZero) ((r' : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ M ^ (2 * n) := h1
    by_cases hM_eq0 : M = 0
    · have h1 := hgrowth 1
      rw [hM_eq0, zero_add, zero_pow (by norm_num)] at h1
      have : 0 < ((b - a) / (2 * Real.pi)) * ε ^ (2 * 1) := by
        have : 0 < b - a := sub_pos.mpr hab
        positivity
      linarith
    · have hM_pos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM_eq0)
      have hratio_gt : 1 < ((M + ε) / M) ^ 2 := by
        have h1 : 1 < (M + ε) / M := by rw [one_lt_div hM_pos]; linarith
        nlinarith
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((2 * Real.pi) / (b - a)) hratio_gt
      have h1 := hgrowth n
      have hM2n_pos : 0 < M ^ (2 * n) := pow_pos hM_pos (2 * n)
      have h2 : ((b - a) / (2 * Real.pi)) * (((M + ε) / M) ^ 2) ^ n ≤ 1 := by
        rw [← pow_mul, div_pow, ← mul_div_assoc, div_le_one hM2n_pos]
        exact h1
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      have h3 : 1 < ((b - a) / (2 * Real.pi)) * (((M + ε) / M) ^ 2) ^ n := by
        rw [div_mul_eq_mul_div, one_lt_div Real.two_pi_pos]
        have := (div_lt_iff₀ hba_pos).mp hn
        linarith
      linarith
  exact le_antisymm hK_le hM_le

/-! ### Operator Norm Equivalence (`\label{thm:norm_equivalence}`) -/

lemma IsInHardyInfty.congr_ball {K L : ℂ → ℂ} (hK : IsInHardyInfty K)
    (heq : EqOn K L (Metric.ball (0 : ℂ) 1)) :
    IsInHardyInfty L := by
  obtain ⟨⟨k, hk, heqk⟩, M, hM⟩ := hK
  refine ⟨⟨k, hk, fun z hz ↦ (heq hz).symm.trans (heqk hz)⟩, ⟨M, ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  dsimp only
  rw [← heq hz]
  exact hM ⟨z, hz, rfl⟩

lemma IsInHardyTwo.congr_ball {X Y : ℂ → ℂ} (hX : IsInHardyTwo X)
    (heq : EqOn X Y (Metric.ball (0 : ℂ) 1)) :
    IsInHardyTwo Y := by
  obtain ⟨⟨x, hx, heqx⟩, hBdd⟩ := hX
  refine ⟨⟨x, hx, fun z hz ↦ (heq hz).symm.trans (heqx hz)⟩, ?_⟩
  have hset : ((fun r : ℝ ↦ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Y ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) ''
      Set.Ioo (0 : ℝ) 1) =
      ((fun r : ℝ ↦ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖X ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) ''
      Set.Ioo (0 : ℝ) 1) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioo]
    refine exists_congr fun r ↦ and_congr_right fun ⟨hr0, hr1⟩ ↦ ?_
    have hc : ∀ θ : ℝ, Y ((r : ℂ) * Complex.exp (Complex.I * θ)) =
        X ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
      intro θ
      refine (heq ?_).symm
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    simp only [hc]
  rwa [hset]

/-- Convolution with an $\mathcal{H}^\infty$ impulse response maps $\ell^2$ into $\ell^2$. -/
theorem memℓp_causalConv_two {k x : ℕ → ℂ} (hk : Memℓp k ⊤)
    (hK : IsInHardyInfty (zTransform k)) (hx : Memℓp x 2) :
    Memℓp (causalConv k x) 2 := by
  have hx_inf : Memℓp x ⊤ := hx.of_exponent_ge le_top
  have hmul : IsInHardyTwo (zTransform k * zTransform x) :=
    hK.mul_isInHardyTwo ((isInHardyTwo_zTransform_iff_memℓp hx_inf).mpr hx)
  obtain ⟨⟨y, hy_inf, heqy⟩, hmul_bdd⟩ := hmul
  have heq_conv : EqOn (zTransform (causalConv k x)) (zTransform y) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    rw [zTransform_causalConv hk hx_inf hz, ← heqy hz, Pi.mul_apply]
  have hy2 : Memℓp y 2 :=
    (isInHardyTwo_zTransform_iff_memℓp hy_inf).mp
      (IsInHardyTwo.congr_ball ⟨⟨y, hy_inf, heqy⟩, hmul_bdd⟩ heqy)
  have hk2 : Memℓp k 2 := by
    refine (isInHardyTwo_zTransform_iff_memℓp hk).mp
      ⟨hK.1, ⟨(hardyInftyNorm (zTransform k)) ^ 2, ?_⟩⟩
    rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩
    dsimp only
    have hball : ∀ θ : ℝ, ((r : ℂ) * Complex.exp (Complex.I * θ)) ∈ Metric.ball (0 : ℂ) 1 := by
      intro θ
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖zTransform k ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2
        ≤ (2 * Real.pi)⁻¹ * ∫ _θ in (0 : ℝ)..(2 * Real.pi),
            (hardyInftyNorm (zTransform k)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcont : Continuous (fun θ : ℝ ↦
              ‖zTransform k ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) :=
            ((continuousOn_zTransform hk).comp_continuous
              (continuous_const.mul (Complex.continuous_exp.comp
                (continuous_const.mul Complex.continuous_ofReal))) fun θ ↦ by
                  simp only [Pi.mul_apply, Function.comp_apply]
                  exact hball θ).norm.pow 2
          refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (hcont.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const fun θ _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_hardyInftyNorm hK (hball θ)) 2
      _ = (hardyInftyNorm (zTransform k)) ^ 2 := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi]
  have hk_sum2 : Summable (fun τ : ℕ ↦ ‖k τ‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hk2.summable (by norm_num)
  have hx_sum2 : Summable (fun τ : ℕ ↦ ‖x τ‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hx.summable (by norm_num)
  have hconv_inf : Memℓp (causalConv k x) ⊤ := by
    refine memℓp_infty ⟨Real.sqrt ((∑' τ : ℕ, ‖k τ‖ ^ 2) * (∑' τ : ℕ, ‖x τ‖ ^ 2)), ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [Real.le_sqrt (norm_nonneg _) (by positivity), causalConv_def]
    calc ‖∑ τ ∈ Finset.range (t + 1), k τ * x (t - τ)‖ ^ 2
        ≤ (∑ τ ∈ Finset.range (t + 1), ‖k τ‖ * ‖x (t - τ)‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          simpa only [norm_mul] using norm_sum_le (Finset.range (t + 1)) fun τ ↦ k τ * x (t - τ)
      _ ≤ (∑ τ ∈ Finset.range (t + 1), ‖k τ‖ ^ 2) *
            (∑ τ ∈ Finset.range (t + 1), ‖x (t - τ)‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (t + 1))
            (fun τ ↦ ‖k τ‖) (fun τ ↦ ‖x (t - τ)‖)
      _ ≤ (∑' τ : ℕ, ‖k τ‖ ^ 2) * (∑' τ : ℕ, ‖x τ‖ ^ 2) := by
          refine mul_le_mul (hk_sum2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) ?_
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
          have hsub : (∑ τ ∈ Finset.range (t + 1), ‖x (t - τ)‖ ^ 2) =
              ∑ s ∈ Finset.range (t + 1), ‖x s‖ ^ 2 := by
            refine Finset.sum_bij (fun τ _ ↦ t - τ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro τ hτ
              rw [Finset.mem_range] at hτ ⊢
              omega
            · intro τ₁ hτ₁ τ₂ hτ₂ h
              rw [Finset.mem_range] at hτ₁ hτ₂
              omega
            · intro s hs
              rw [Finset.mem_range] at hs
              exact ⟨t - s, Finset.mem_range.mpr (by omega), by omega⟩
          rw [hsub]
          exact hx_sum2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hcoeff : causalConv k x = y :=
    eq_of_zTransform_eqOn_ball hconv_inf hy_inf heq_conv
  rwa [hcoeff]

/-- Package a square-summable complex sequence as an element of $\ell^2(\mathbb{N}; \mathbb{C})$. -/
def toLpC (f : ℕ → ℂ) (hf : Memℓp f 2) : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨f, hf⟩

@[simp, grind =]
lemma toLpC_apply (f : ℕ → ℂ) (hf : Memℓp f 2) (t : ℕ) :
    toLpC f hf t = f t :=
  rfl

/-- Package a square-summable real sequence as an element of $\ell^2(\mathbb{N}; \mathbb{R})$. -/
def toLpR (f : ℕ → ℝ) (hf : Memℓp f 2) : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨f, hf⟩

@[simp, grind =]
lemma toLpR_apply (f : ℕ → ℝ) (hf : Memℓp f 2) (t : ℕ) :
    toLpR f hf t = f t :=
  rfl

private lemma norm_toLpC_sq (f : ℕ → ℂ) (hf : Memℓp f 2) :
    ‖toLpC f hf‖ ^ 2 = ∑' t : ℕ, ‖f t‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (toLpC f hf)
  simpa [toLpC, ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma norm_toLpR_sq (f : ℕ → ℝ) (hf : Memℓp f 2) :
    ‖toLpR f hf‖ ^ 2 = ∑' t : ℕ, (f t) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (toLpR f hf)
  simpa [toLpR, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

private lemma memℓp_real_to_complex {f : ℕ → ℝ} (hf : Memℓp f 2) :
    Memℓp (fun t ↦ (f t : ℂ)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa [ENNReal.toReal_ofNat] using hf.summable (by norm_num)

/-- Real causal convolution with an $\mathcal{H}^\infty$ impulse response maps $\ell^2(\mathbb{R})$
into $\ell^2(\mathbb{R})$. -/
theorem memℓp_causalConvReal_two {k x : ℕ → ℝ} (hk : Memℓp k ⊤)
    (hK : IsInHardyInfty (zTransform fun t ↦ (k t : ℂ))) (hx : Memℓp x 2) :
    Memℓp (causalConvReal k x) 2 := by
  have hkC : Memℓp (fun t ↦ (k t : ℂ)) ⊤ := by
    obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hk
    refine memℓp_infty ⟨C, ?_⟩
    rintro _ ⟨t, rfl⟩
    simpa using hC ⟨t, rfl⟩
  have hconvC := memℓp_causalConv_two hkC hK (memℓp_real_to_complex hx)
  rw [memℓp_gen_iff (by norm_num)] at hconvC ⊢
  simpa [ENNReal.toReal_ofNat, ← ofReal_causalConvReal, Complex.norm_real, Real.norm_eq_abs]
    using hconvC

/-- **Theorem B.3** (`\label{thm:norm_equivalence}`, complex $\ell^2$ form): for causal systems
with impulse responses $k, k' \in \ell_\infty$ and transfer functions
$K, K' \in \mathcal{H}^\infty$,
$$\|K - K'\|_{\mathcal{H}^\infty} =
  \sup_{\|x\|_{\ell^2(\mathbb{C})} = 1} \|(k - k') * x\|_{\ell^2(\mathbb{C})}.$$ -/
theorem hardyInftyNorm_sub_eq_sSup_lpTwo_unit {k k' : ℕ → ℂ} (hk : Memℓp k ⊤) (hk' : Memℓp k' ⊤)
    (hK : IsInHardyInfty (zTransform k)) (hK' : IsInHardyInfty (zTransform k')) :
    hardyInftyNorm (zTransform k - zTransform k') =
      sSup ((fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦
        ‖toLpC (causalConv (k - k') x)
          (memℓp_causalConv_two (hk.sub hk')
            ((hK.sub hK').congr_ball fun z hz ↦ by
              simp [Pi.sub_apply, zTransform_sub hk hk' hz]) x.2)‖) ''
        { x | ‖x‖ = 1 }) := by
  have hdiff_in : IsInHardyInfty (zTransform k - zTransform k') := hK.sub hK'
  have hdiff_z : IsInHardyInfty (zTransform (k - k')) :=
    hdiff_in.congr_ball fun z hz ↦ by simp [Pi.sub_apply, zTransform_sub hk hk' hz]
  rw [hardyInftyNorm_eq_sSup_hardyTwo_ratio hdiff_in]
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · refine ⟨_, ⟨zTransform deltaZero, ⟨(isInHardyTwo_zTransform_iff_memℓp
        (memℓp_deltaZero ⊤)).mpr (memℓp_deltaZero 2), ?_⟩, rfl⟩⟩
      have h1 : (zTransform deltaZero : ℂ → ℂ) =
          zTransform (toLpC deltaZero (memℓp_deltaZero 2)) := by
        congr 1
      rw [h1, hardyTwoNorm_zTransform_eq_norm_lp]
      intro h0
      have hval := lp.norm_apply_le_norm (by norm_num)
        (toLpC deltaZero (memℓp_deltaZero 2)) 0
      have h00 : (toLpC deltaZero (memℓp_deltaZero 2) : ℕ → ℂ) 0 = 1 := rfl
      rw [h0, h00, norm_one] at hval
      linarith
    · rintro _ ⟨X, ⟨hX, hXne⟩, rfl⟩
      obtain ⟨⟨x, hx_inf, heqX⟩, hX_bdd⟩ := hX
      have hx2 : Memℓp x 2 :=
        (isInHardyTwo_zTransform_iff_memℓp hx_inf).mp
          (IsInHardyTwo.congr_ball ⟨⟨x, hx_inf, heqX⟩, hX_bdd⟩ heqX)
      let xl : lp (fun _ : ℕ ↦ ℂ) 2 := toLpC x hx2
      have hXnorm : hardyTwoNorm X = ‖xl‖ := by
        rw [hardyTwoNorm_congr_ball heqX]
        exact hardyTwoNorm_zTransform_eq_norm_lp xl
      have hx_ne : ‖xl‖ ≠ 0 := by rwa [← hXnorm]
      have hx_pos : 0 < ‖xl‖ := lt_of_le_of_ne (norm_nonneg _) hx_ne.symm
      let u : lp (fun _ : ℕ ↦ ℂ) 2 := (‖xl‖⁻¹ : ℂ) • xl
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
          inv_mul_cancel₀ hx_ne]
      let yl : lp (fun _ : ℕ ↦ ℂ) 2 :=
        toLpC (causalConv (k - k') xl) (memℓp_causalConv_two (hk.sub hk') hdiff_z hx2)
      let ul : lp (fun _ : ℕ ↦ ℂ) 2 :=
        toLpC (causalConv (k - k') u) (memℓp_causalConv_two (hk.sub hk') hdiff_z u.2)
      have hul_eq : ul = (‖xl‖⁻¹ : ℂ) • yl := by
        ext t
        have hu_fn : (u : ℕ → ℂ) = (‖xl‖⁻¹ : ℂ) • (xl : ℕ → ℂ) := by
          ext s; simp [u]
        change causalConv (k - k') u t = ((‖xl‖⁻¹ : ℂ) • yl) t
        rw [hu_fn, causalConv_smul_right, lp.coeFn_smul]
        rfl
      have hnum : hardyTwoNorm ((zTransform k - zTransform k') * X) = ‖yl‖ := by
        have hcongr : EqOn ((zTransform k - zTransform k') * X) (zTransform yl)
            (Metric.ball (0 : ℂ) 1) := by
          intro z hz
          have hy_coe : (yl : ℕ → ℂ) = causalConv (k - k') xl := rfl
          have hx_coe : (xl : ℕ → ℂ) = x := rfl
          rw [Pi.mul_apply, Pi.sub_apply, heqX hz, ← zTransform_sub hk hk' hz,
            ← zTransform_causalConv (hk.sub hk') hx_inf hz, hy_coe, hx_coe]
        rw [hardyTwoNorm_congr_ball hcongr]
        exact hardyTwoNorm_zTransform_eq_norm_lp yl
      have hratio_eq :
          hardyTwoNorm ((zTransform k - zTransform k') * X) / hardyTwoNorm X = ‖ul‖ := by
        rw [hnum, hXnorm, hul_eq, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hx_pos.le, div_eq_inv_mul]
      dsimp only
      rw [hratio_eq]
      refine le_csSup ⟨hardyInftyNorm (zTransform k - zTransform k'), ?_⟩ ⟨u, hu_norm, rfl⟩
      rintro _ ⟨v, hv1, rfl⟩
      have hv_in : IsInHardyTwo (zTransform v) :=
        (isInHardyTwo_zTransform_iff_memℓp (v.2.of_exponent_ge le_top)).mpr v.2
      have hv_conv : EqOn ((zTransform k - zTransform k') * zTransform v)
          (zTransform (causalConv (k - k') v)) (Metric.ball (0 : ℂ) 1) := by
        intro z hz
        simp only [Pi.mul_apply, Pi.sub_apply, zTransform_sub hk hk' hz,
          zTransform_causalConv (hk.sub hk') (v.2.of_exponent_ge le_top) hz]
      calc ‖toLpC (causalConv (k - k') v) (memℓp_causalConv_two (hk.sub hk') hdiff_z v.2)‖
          = hardyTwoNorm (zTransform (causalConv (k - k') v)) :=
            (hardyTwoNorm_zTransform_eq_norm_lp _).symm
        _ = hardyTwoNorm ((zTransform k - zTransform k') * zTransform v) :=
            (hardyTwoNorm_congr_ball hv_conv).symm
        _ ≤ hardyInftyNorm (zTransform k - zTransform k') * hardyTwoNorm (zTransform v) :=
            hardyTwoNorm_mul_le hdiff_in hv_in
        _ = hardyInftyNorm (zTransform k - zTransform k') := by
            rw [hardyTwoNorm_zTransform_eq_norm_lp v, hv1, mul_one]
  · refine csSup_le ?_ ?_
    · refine ⟨_, ⟨toLpC deltaZero (memℓp_deltaZero 2), ?_, rfl⟩⟩
      have hsq : ‖toLpC deltaZero (memℓp_deltaZero 2)‖ ^ 2 = 1 := by
        rw [norm_toLpC_sq, tsum_eq_single 0]
        · simp [deltaZero_apply]
        · intro t ht; simp [deltaZero_apply, ht]
      have hx0_nn : 0 ≤ ‖toLpC deltaZero (memℓp_deltaZero 2)‖ := norm_nonneg _
      generalize hx0_def : ‖toLpC deltaZero (memℓp_deltaZero 2)‖ = x0 at hsq hx0_nn
      rw [Set.mem_ofPred_eq, hx0_def]
      have hx0_mul : (x0 - 1) * (x0 + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hx0_mul with h1 | h2 <;> linarith
    · rintro _ ⟨v, hv1, rfl⟩
      have hv_in : IsInHardyTwo (zTransform v) :=
        (isInHardyTwo_zTransform_iff_memℓp (v.2.of_exponent_ge le_top)).mpr v.2
      have hv_norm : hardyTwoNorm (zTransform v) = 1 := by
        rw [hardyTwoNorm_zTransform_eq_norm_lp v, hv1]
      have hv_conv : EqOn ((zTransform k - zTransform k') * zTransform v)
          (zTransform (causalConv (k - k') v)) (Metric.ball (0 : ℂ) 1) := by
        intro z hz
        simp only [Pi.mul_apply, Pi.sub_apply, zTransform_sub hk hk' hz,
          zTransform_causalConv (hk.sub hk') (v.2.of_exponent_ge le_top) hz]
      have hrew : ‖toLpC (causalConv (k - k') v)
          (memℓp_causalConv_two (hk.sub hk') hdiff_z v.2)‖ =
          hardyTwoNorm ((zTransform k - zTransform k') * zTransform v) /
            hardyTwoNorm (zTransform v) := by
        simp only [hv_norm, div_one, ← hardyTwoNorm_zTransform_eq_norm_lp, toLpC]
        exact hardyTwoNorm_congr_ball hv_conv.symm
      dsimp only
      rw [hrew]
      refine le_csSup ?_ ⟨zTransform v, ⟨hv_in, by simp [hv_norm]⟩, rfl⟩
      exact ⟨hardyInftyNorm (zTransform k - zTransform k'), by
        rintro _ ⟨X, ⟨hX, hXne⟩, rfl⟩
        rw [div_le_iff₀ (lt_of_le_of_ne (hardyTwoNorm_nonneg X) hXne.symm)]
        exact hardyTwoNorm_mul_le hdiff_in hX⟩

/-- **Theorem B.3** (`\label{thm:norm_equivalence}`, real $\ell^2$ form): for real-valued causal
impulse responses $k, k' \in \ell_\infty(\mathbb{N}; \mathbb{R})$ with transfer functions
$K, K' \in \mathcal{H}^\infty$,
$$\|K - K'\|_{\mathcal{H}^\infty} =
  \sup_{\|x\|_{\ell^2(\mathbb{R})} = 1} \|(k - k') * x\|_{\ell^2(\mathbb{R})}.$$ -/
theorem hardyInftyNorm_sub_eq_sSup_real_lpTwo_unit {k k' : ℕ → ℝ} (hk : Memℓp k ⊤)
    (hk' : Memℓp k' ⊤)
    (hK : IsInHardyInfty (zTransform fun t ↦ (k t : ℂ)))
    (hK' : IsInHardyInfty (zTransform fun t ↦ (k' t : ℂ))) :
    hardyInftyNorm (zTransform (fun t ↦ (k t : ℂ)) -
        zTransform (fun t ↦ (k' t : ℂ))) =
      sSup ((fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        ‖toLpR (causalConvReal (k - k') x)
          (memℓp_causalConvReal_two (hk.sub hk')
            ((hK.sub hK').congr_ball fun z hz ↦ by
              rw [Pi.sub_apply, ← zTransform_sub
                (by obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hk
                    refine memℓp_infty ⟨C, ?_⟩
                    rintro _ ⟨t, rfl⟩
                    dsimp only
                    rw [Complex.norm_real, Real.norm_eq_abs]
                    exact hC ⟨t, rfl⟩)
                (by obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hk'
                    refine memℓp_infty ⟨C, ?_⟩
                    rintro _ ⟨t, rfl⟩
                    dsimp only
                    rw [Complex.norm_real, Real.norm_eq_abs]
                    exact hC ⟨t, rfl⟩) hz]
              congr 1; ext t; simp [Pi.sub_apply, Complex.ofReal_sub])
            x.2)‖) '' { x | ‖x‖ = 1 }) := by
  have hkC : Memℓp (fun t ↦ (k t : ℂ)) ⊤ := by
    obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hk
    refine memℓp_infty ⟨C, ?_⟩
    rintro _ ⟨t, rfl⟩
    simpa using hC ⟨t, rfl⟩
  have hk'C : Memℓp (fun t ↦ (k' t : ℂ)) ⊤ := by
    obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hk'
    refine memℓp_infty ⟨C, ?_⟩
    rintro _ ⟨t, rfl⟩
    simpa using hC ⟨t, rfl⟩
  have hdiff_z : IsInHardyInfty (zTransform fun t ↦ ((k - k') t : ℂ)) :=
    (hK.sub hK').congr_ball fun z hz ↦ by
      rw [Pi.sub_apply, ← zTransform_sub hkC hk'C hz]
      congr 1; ext t; simp [Pi.sub_apply, Complex.ofReal_sub]
  have hdiff_z' : IsInHardyInfty (zTransform ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ)))) :=
    hdiff_z.congr_ball fun z _ ↦ by
      congr 1; ext t; simp [Pi.sub_apply, Complex.ofReal_sub]
  rw [hardyInftyNorm_sub_eq_sSup_lpTwo_unit hkC hk'C hK hK']
  set S_C := (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦
    ‖toLpC (causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) x)
      (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' x.2)‖) '' { x | ‖x‖ = 1 }
  set S_R := (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
    ‖toLpR (causalConvReal (k - k') x)
      (memℓp_causalConvReal_two (hk.sub hk') hdiff_z x.2)‖) '' { x | ‖x‖ = 1 }
  have hS_R_ne : S_R.Nonempty := by
    have he0_mem : Memℓp (fun t : ℕ ↦ if t = 0 then (1 : ℝ) else 0) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      refine summable_of_ne_finset_zero (s := {0}) fun t ht ↦ ?_
      simp only [Finset.mem_singleton] at ht
      simp [ht]
    let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := toLpR _ he0_mem
    have he0_norm : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [norm_toLpR_sq, tsum_eq_single 0]
        · simp
        · intro t ht; simp [ht]
      nlinarith [norm_nonneg e0]
    exact ⟨_, ⟨e0, he0_norm, rfl⟩⟩
  have hS_C_bdd : BddAbove S_C := by
    refine ⟨hardyInftyNorm (zTransform (fun t ↦ (k t : ℂ)) - zTransform (fun t ↦ (k' t : ℂ))), ?_⟩
    rintro _ ⟨x, hx1, rfl⟩
    have hx_in : IsInHardyTwo (zTransform x) :=
      (isInHardyTwo_zTransform_iff_memℓp (x.2.of_exponent_ge le_top)).mpr x.2
    have hcongr : EqOn ((zTransform (fun t ↦ (k t : ℂ)) - zTransform (fun t ↦ (k' t : ℂ))) *
        zTransform x) (zTransform (causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) x))
        (Metric.ball (0 : ℂ) 1) := by
      intro z hz
      simp only [Pi.mul_apply, Pi.sub_apply, zTransform_sub hkC hk'C hz,
        zTransform_causalConv (hkC.sub hk'C) (x.2.of_exponent_ge le_top) hz]
    calc ‖toLpC (causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) x)
            (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' x.2)‖
        = hardyTwoNorm (zTransform (causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) x)) :=
          (hardyTwoNorm_zTransform_eq_norm_lp _).symm
      _ = hardyTwoNorm ((zTransform (fun t ↦ (k t : ℂ)) - zTransform (fun t ↦ (k' t : ℂ))) *
            zTransform x) := (hardyTwoNorm_congr_ball hcongr).symm
      _ ≤ hardyInftyNorm (zTransform (fun t ↦ (k t : ℂ)) - zTransform (fun t ↦ (k' t : ℂ))) *
            hardyTwoNorm (zTransform x) := hardyTwoNorm_mul_le (hK.sub hK') hx_in
      _ = hardyInftyNorm (zTransform (fun t ↦ (k t : ℂ)) - zTransform (fun t ↦ (k' t : ℂ))) := by
          rw [hardyTwoNorm_zTransform_eq_norm_lp x, hx1, mul_one]
  have hS_R_bdd : BddAbove S_R := by
    refine ⟨sSup S_C, ?_⟩
    rintro _ ⟨u, hu1, rfl⟩
    let uC : lp (fun _ : ℕ ↦ ℂ) 2 := toLpC (fun t ↦ (u t : ℂ)) (memℓp_real_to_complex u.2)
    have huC1 : ‖uC‖ = 1 := by
      have hsq : ‖uC‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [norm_toLpC_sq]
        have hu_sq : ‖u‖ ^ 2 = ∑' t : ℕ, (u t) ^ 2 := by
          have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
          simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
        rw [hu_sq]
        refine tsum_congr fun t ↦ ?_
        simp [sq]
      rw [hu1] at hsq
      nlinarith [norm_nonneg uC]
    have hnorm_eq : ‖toLpR (causalConvReal (k - k') u)
        (memℓp_causalConvReal_two (hk.sub hk') hdiff_z u.2)‖ =
        ‖toLpC (causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) uC)
          (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' uC.2)‖ := by
      have hsq : ‖toLpR (causalConvReal (k - k') u)
          (memℓp_causalConvReal_two (hk.sub hk') hdiff_z u.2)‖ ^ 2 =
          ‖toLpC (causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) uC)
            (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' uC.2)‖ ^ 2 := by
        rw [norm_toLpR_sq, norm_toLpC_sq]
        refine tsum_congr fun t ↦ ?_
        have hconv_eq : ((causalConvReal (k - k') u t : ℝ) : ℂ) =
            causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) uC t := by
          rw [ofReal_causalConvReal]
          congr 1; ext s; simp [Pi.sub_apply, Complex.ofReal_sub]
        calc (causalConvReal (k - k') u t) ^ 2
            = ‖((causalConvReal (k - k') u t : ℝ) : ℂ)‖ ^ 2 := by
              rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          _ = ‖causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) uC t‖ ^ 2 := by
              rw [hconv_eq]
      nlinarith [norm_nonneg (toLpR (causalConvReal (k - k') u)
          (memℓp_causalConvReal_two (hk.sub hk') hdiff_z u.2)),
        norm_nonneg (toLpC (causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) uC)
          (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' uC.2))]
    dsimp only
    rw [hnorm_eq]
    exact le_csSup hS_C_bdd ⟨uC, huC1, rfl⟩
  have hSr_nn : 0 ≤ sSup S_R := by
    obtain ⟨y, hy⟩ := hS_R_ne
    obtain ⟨u, _, rfl⟩ := hy
    exact (norm_nonneg _).trans (le_csSup hS_R_bdd ⟨u, ‹_›, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine csSup_le (by
      obtain ⟨y, hy⟩ := hS_R_ne
      obtain ⟨x, hx1, rfl⟩ := hy
      let xC : lp (fun _ : ℕ ↦ ℂ) 2 := toLpC (fun t ↦ (x t : ℂ)) (memℓp_real_to_complex x.2)
      have hxC1 : ‖xC‖ = 1 := by
        have hsq : ‖xC‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_toLpC_sq]
          have hx_sq : ‖x‖ ^ 2 = ∑' t : ℕ, (x t) ^ 2 := by
            have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
            simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
          rw [hx_sq]
          refine tsum_congr fun t ↦ ?_
          simp [sq]
        rw [hx1] at hsq
        nlinarith [norm_nonneg xC]
      exact ⟨_, ⟨xC, hxC1, rfl⟩⟩) ?_
    rintro _ ⟨x, hx1, rfl⟩
    have hre_mem : Memℓp (fun t ↦ (x t).re) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_)
        (by simpa [ENNReal.toReal_ofNat] using x.2.summable (by norm_num))
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_nonneg (x t).im]
    have him_mem : Memℓp (fun t ↦ (x t).im) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_)
        (by simpa [ENNReal.toReal_ofNat] using x.2.summable (by norm_num))
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_nonneg (x t).re]
    let xr : lp (fun _ : ℕ ↦ ℝ) 2 := toLpR (fun t ↦ (x t).re) hre_mem
    let xi : lp (fun _ : ℕ ↦ ℝ) 2 := toLpR (fun t ↦ (x t).im) him_mem
    have hsum_norm_sq : ‖xr‖ ^ 2 + ‖xi‖ ^ 2 = 1 := by
      have hsum_re : Summable (fun t : ℕ ↦ (x t).re ^ 2) := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          hre_mem.summable (by norm_num)
      have hsum_im : Summable (fun t : ℕ ↦ (x t).im ^ 2) := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          him_mem.summable (by norm_num)
      have h1 : ‖xr‖ ^ 2 + ‖xi‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_toLpR_sq, norm_toLpR_sq]
        have hx_sq : ‖x‖ ^ 2 = ∑' t : ℕ, ‖x t‖ ^ 2 := by
          have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h
        rw [hx_sq, ← hsum_re.tsum_add hsum_im]
        refine tsum_congr fun t ↦ ?_
        simp only [sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      rw [hx1] at h1
      simpa using h1
    have hreal_bound : ∀ u : lp (fun _ : ℕ ↦ ℝ) 2,
        ‖toLpR (causalConvReal (k - k') u)
          (memℓp_causalConvReal_two (hk.sub hk') hdiff_z u.2)‖ ≤ sSup S_R * ‖u‖ := by
      intro u
      by_cases hu0 : ‖u‖ = 0
      · have hu_zero : ∀ s : ℕ, u s = 0 := by
          intro s
          have hle := lp.norm_apply_le_norm (by norm_num) u s
          rw [hu0, norm_le_zero_iff] at hle
          exact hle
        have hconv0 : toLpR (causalConvReal (k - k') u)
            (memℓp_causalConvReal_two (hk.sub hk') hdiff_z u.2) = 0 := by
          ext t
          simp [toLpR, causalConvReal_def, hu_zero]
        rw [hconv0, norm_zero, hu0, mul_zero]
      · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
        let un : lp (fun _ : ℕ ↦ ℝ) 2 := (‖u‖⁻¹ : ℝ) • u
        have hun1 : ‖un‖ = 1 := by
          dsimp [un]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu0]
        have hconv_scale : toLpR (causalConvReal (k - k') un)
            (memℓp_causalConvReal_two (hk.sub hk') hdiff_z un.2) =
            (‖u‖⁻¹ : ℝ) • toLpR (causalConvReal (k - k') u)
              (memℓp_causalConvReal_two (hk.sub hk') hdiff_z u.2) := by
          ext t
          change causalConvReal (k - k') un t =
            ((‖u‖⁻¹ : ℝ) • toLpR (causalConvReal (k - k') u)
              (memℓp_causalConvReal_two (hk.sub hk') hdiff_z u.2)) t
          simp only [causalConvReal_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, un, toLpR,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ by ring
        have hmem := le_csSup hS_R_bdd ⟨un, hun1, rfl⟩
        dsimp only at hmem
        rw [hconv_scale, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos] at hmem
        rw [mul_comm]
        exact (inv_mul_le_iff₀ hu_pos).mp hmem
    have hsq_split : ‖toLpC (causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) x)
        (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' x.2)‖ ^ 2 ≤ (sSup S_R) ^ 2 := by
      have hconv_split : ∀ t : ℕ, causalConv ((fun s ↦ (k s : ℂ)) - (fun s ↦ (k' s : ℂ))) x t =
          (causalConvReal (k - k') xr t : ℂ) + Complex.I * (causalConvReal (k - k') xi t : ℂ) := by
        intro t
        simp only [causalConv_def, causalConvReal_def, Pi.sub_apply, ofReal_sum, ofReal_mul,
          ofReal_sub]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        have hx_decomp : x (t - τ) = ((x (t - τ)).re : ℂ) + ((x (t - τ)).im : ℂ) * Complex.I :=
          (Complex.re_add_im _).symm
        calc ((k τ : ℂ) - (k' τ : ℂ)) * x (t - τ)
            = ((k τ : ℂ) - (k' τ : ℂ)) *
                (((x (t - τ)).re : ℂ) + ((x (t - τ)).im : ℂ) * Complex.I) := by
              conv_lhs => rw [hx_decomp]
          _ = ((k τ : ℂ) - (k' τ : ℂ)) * ((x (t - τ)).re : ℂ) +
                Complex.I * (((k τ : ℂ) - (k' τ : ℂ)) * ((x (t - τ)).im : ℂ)) := by ring
      have hnorm_sq_eq : ‖toLpC (causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) x)
          (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' x.2)‖ ^ 2 =
          ‖toLpR (causalConvReal (k - k') xr)
            (memℓp_causalConvReal_two (hk.sub hk') hdiff_z xr.2)‖ ^ 2 +
          ‖toLpR (causalConvReal (k - k') xi)
            (memℓp_causalConvReal_two (hk.sub hk') hdiff_z xi.2)‖ ^ 2 := by
        rw [norm_toLpC_sq, norm_toLpR_sq, norm_toLpR_sq]
        have hs1 : Summable (fun t : ℕ ↦ (causalConvReal (k - k') xr t) ^ 2) := by
          have h := memℓp_causalConvReal_two (hk.sub hk') hdiff_z xr.2
          rw [memℓp_gen_iff (by norm_num)] at h
          simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
        have hs2 : Summable (fun t : ℕ ↦ (causalConvReal (k - k') xi t) ^ 2) := by
          have h := memℓp_causalConvReal_two (hk.sub hk') hdiff_z xi.2
          rw [memℓp_gen_iff (by norm_num)] at h
          simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
        rw [← hs1.tsum_add hs2]
        refine tsum_congr fun t ↦ ?_
        rw [hconv_split t, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      calc ‖toLpC (causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) x)
              (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' x.2)‖ ^ 2
          = _ := hnorm_sq_eq
        _ ≤ (sSup S_R * ‖xr‖) ^ 2 + (sSup S_R * ‖xi‖) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hreal_bound xr) 2)
              (pow_le_pow_left₀ (norm_nonneg _) (hreal_bound xi) 2)
        _ = (sSup S_R) ^ 2 * (‖xr‖ ^ 2 + ‖xi‖ ^ 2) := by ring
        _ = (sSup S_R) ^ 2 := by rw [hsum_norm_sq, mul_one]
    nlinarith [norm_nonneg (toLpC (causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) x)
      (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' x.2))]
  · refine csSup_le hS_R_ne ?_
    rintro _ ⟨u, hu1, rfl⟩
    let uC : lp (fun _ : ℕ ↦ ℂ) 2 := toLpC (fun t ↦ (u t : ℂ)) (memℓp_real_to_complex u.2)
    have huC1 : ‖uC‖ = 1 := by
      have hsq : ‖uC‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [norm_toLpC_sq]
        have hu_sq : ‖u‖ ^ 2 = ∑' t : ℕ, (u t) ^ 2 := by
          have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
          simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
        rw [hu_sq]
        refine tsum_congr fun t ↦ ?_
        simp [sq]
      rw [hu1] at hsq
      nlinarith [norm_nonneg uC]
    have hnorm_eq : ‖toLpR (causalConvReal (k - k') u)
        (memℓp_causalConvReal_two (hk.sub hk') hdiff_z u.2)‖ =
        ‖toLpC (causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) uC)
          (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' uC.2)‖ := by
      have hsq : ‖toLpR (causalConvReal (k - k') u)
          (memℓp_causalConvReal_two (hk.sub hk') hdiff_z u.2)‖ ^ 2 =
          ‖toLpC (causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) uC)
            (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' uC.2)‖ ^ 2 := by
        rw [norm_toLpR_sq, norm_toLpC_sq]
        refine tsum_congr fun t ↦ ?_
        have hconv_eq : ((causalConvReal (k - k') u t : ℝ) : ℂ) =
            causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) uC t := by
          rw [ofReal_causalConvReal]
          congr 1; ext s; simp [Pi.sub_apply, Complex.ofReal_sub]
        calc (causalConvReal (k - k') u t) ^ 2
            = ‖((causalConvReal (k - k') u t : ℝ) : ℂ)‖ ^ 2 := by
              rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          _ = ‖causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) uC t‖ ^ 2 := by
              rw [hconv_eq]
      nlinarith [norm_nonneg (toLpR (causalConvReal (k - k') u)
          (memℓp_causalConvReal_two (hk.sub hk') hdiff_z u.2)),
        norm_nonneg (toLpC (causalConv ((fun t ↦ (k t : ℂ)) - (fun t ↦ (k' t : ℂ))) uC)
          (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' uC.2))]
    dsimp only
    rw [hnorm_eq]
    exact le_csSup hS_C_bdd ⟨uC, huC1, rfl⟩

end HardySpaces

end Papers.arxiv_2211_15466
