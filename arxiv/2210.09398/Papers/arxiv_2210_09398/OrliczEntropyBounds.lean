module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Yang, Xinqiao Liu, Haoyu Wei,
   "Concentration inequalities of MLE and robust MLE", arXiv:2210.09398,
   https://arxiv.org/abs/2210.09398. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09398.EntropyBounds

import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Orlicz Norm Comparisons and Sub-Exponential / Sub-Gaussian Entropy Bounds

Formalizes the Orlicz-norm comparison lemmas and the sub-exponential and sub-Gaussian log-moment
entropy bounds from Yang, Liu, and Wei (`arXiv:2210.09398`, supporting Proposition 1
`\label{cor:fxcon}` at lines 145–148 and Section 3 lines 321–344):

1. **Orlicz norm comparisons and scaling**: scalar scaling for `HasFiniteTheta1Norm` and
   `HasFiniteTheta2Norm`, and the dominating inequalities
   $\|Y\|_{\theta_1} \le \|Y\|_{\psi_1}$ and $\|Y\|_{\theta_2} \le \|Y\|_{\psi_2}$.
2. **Sub-exponential integrability and entropy bound**: exponential and quadratic-tilted
   integrability for $|s|\,\|Y\|_{\theta_1} < 1$, the series bound on
   $\mathrm{E}[Y^2 e^{sY}]$ (`\label{eq:sbEMGF}`), and the centered entropy estimate
   $S(Y) \le \|Y\|_{\theta_1}^2 / (1 - \|Y\|_{\theta_1})^2$ for $\|Y\|_{\theta_1} < 1$
   (`\label{eq:sy}`).
3. **Sub-Gaussian MGF and entropy bounds**: all-temperature MGF bound
   $\mathrm{E}[e^{tY}] \le \exp(t^2 \|Y\|_{\theta_2}^2)$ (supporting Proposition 1,
   `\label{cor:fxcon}`), centered sub-Gaussian classification under `HasFiniteTheta2Norm`, and
   $S(\gamma Y) \le 4 \gamma^2 \|Y\|_{\theta_2}^2$ (via `\label{eq:entropyin}`).

## Main declarations

* `Papers.«arxiv-2210.09398».hasFiniteTheta1Norm_const_mul`,
  `Papers.«arxiv-2210.09398».hasFiniteTheta2Norm_const_mul`: scalar scaling of finite Orlicz-norm
  predicates.
* `Papers.«arxiv-2210.09398».orliczTheta1Norm_le_orliczPsiNorm_one`,
  `Papers.«arxiv-2210.09398».orliczTheta2Norm_le_orliczPsiNorm_two`: comparison between
  $\theta_p$-norms and $\psi_p$-Orlicz norms for $p \in \{1, 2\}$.
* `Papers.«arxiv-2210.09398».integrable_sq_mul_exp_of_theta1Norm_lt_one`,
  `Papers.«arxiv-2210.09398».integrable_mul_exp_of_theta1Norm_lt_one`,
  `Papers.«arxiv-2210.09398».integral_sq_mul_exp_le_of_theta1`,
  `Papers.«arxiv-2210.09398».logMomentEntropy_le_of_orliczTheta1Norm_lt_one`: sub-exponential
  exponential-moment integrability, second-moment tilted MGF bound, and entropy bound.
* `Papers.«arxiv-2210.09398».integral_exp_mul_le_exp_sq_theta2Norm`,
  `Papers.«arxiv-2210.09398».isSubGaussianMGF_of_hasFiniteTheta2Norm`,
  `Papers.«arxiv-2210.09398».logMomentEntropy_const_mul_le_four_mul_sq_theta2Norm`: sub-Gaussian
  MGF bound via odd-moment AM-GM regrouping and scaled entropy bound.

## Source correspondence

* `main.tex` Proposition 1 (`\label{cor:fxcon}`, lines 145–148;
  sub-Gaussian MGF/entropy prerequisites) and Section 3 lines 321–344 (`\label{eq:sbEMGF}`,
  `\label{eq:sy}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Topology

namespace Papers.arxiv_2210_09398

/-! ### 1. Orlicz Norm Comparisons and Scaling -/

section OrliczNormComparisons

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Scalar multiplication preserves finiteness of the $\theta_1$-Orlicz norm. -/
theorem hasFiniteTheta1Norm_const_mul {μ : Measure Ω} {X : Ω → ℝ}
    (hX : HasFiniteTheta1Norm X μ) (c : ℝ) :
    HasFiniteTheta1Norm (fun ω ↦ c * X ω) μ := by
  rw [hasFiniteTheta1Norm_iff] at hX ⊢
  refine ⟨fun k ↦ ?_, ⟨|c| * orliczTheta1Norm X μ, ?_⟩⟩
  · have hcongr : (fun ω ↦ |c * X ω| ^ (k + 1)) = fun ω ↦ |c| ^ (k + 1) * |X ω| ^ (k + 1) :=
      funext fun ω ↦ by rw [abs_mul, mul_pow]
    rw [hcongr]
    exact (hX.1 k).const_mul _
  · rintro _ ⟨k, rfl⟩
    rw [theta1Term_def]
    have hint : ∫ ω, |c * X ω| ^ (k + 1) ∂μ = |c| ^ (k + 1) * ∫ ω, |X ω| ^ (k + 1) ∂μ := by
      simp_rw [abs_mul, mul_pow, integral_const_mul]
    have hmom := integral_abs_pow_succ_le_theta1 (hasFiniteTheta1Norm_iff X μ |>.mpr hX) k
    have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
    have hle : (∫ ω, |c * X ω| ^ (k + 1) ∂μ) / ((k + 1).factorial : ℝ) ≤
        (|c| * orliczTheta1Norm X μ) ^ (k + 1) := by
      rw [hint, mul_pow, div_le_iff₀ hfac_pos]
      calc |c| ^ (k + 1) * ∫ ω, |X ω| ^ (k + 1) ∂μ
          ≤ |c| ^ (k + 1) * (((k + 1).factorial : ℝ) * orliczTheta1Norm X μ ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hmom (pow_nonneg (abs_nonneg c) _)
        _ = |c| ^ (k + 1) * orliczTheta1Norm X μ ^ (k + 1) * ((k + 1).factorial : ℝ) := by ring
    have hnonneg : 0 ≤ (∫ ω, |c * X ω| ^ (k + 1) ∂μ) / ((k + 1).factorial : ℝ) :=
      div_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)
    have hcr : 0 ≤ |c| * orliczTheta1Norm X μ :=
      mul_nonneg (abs_nonneg c) (orliczTheta1Norm_nonneg X μ)
    have hrpow := Real.rpow_le_rpow hnonneg hle (by positivity : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ))
    refine hrpow.trans_eq ?_
    rw [← Real.rpow_natCast (|c| * orliczTheta1Norm X μ), ← Real.rpow_mul hcr]
    have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [mul_one_div_cancel hkpos, Real.rpow_one]

/-- Scalar multiplication preserves finiteness of the $\theta_2$-Orlicz norm. -/
theorem hasFiniteTheta2Norm_const_mul {μ : Measure Ω} {X : Ω → ℝ}
    (hX : HasFiniteTheta2Norm X μ) (c : ℝ) :
    HasFiniteTheta2Norm (fun ω ↦ c * X ω) μ := by
  rw [hasFiniteTheta2Norm_iff] at hX ⊢
  refine ⟨fun k ↦ ?_, ⟨|c| * orliczTheta2Norm X μ, ?_⟩⟩
  · have hcongr : (fun ω ↦ (c * X ω) ^ (2 * (k + 1))) =
        fun ω ↦ |c| ^ (2 * (k + 1)) * X ω ^ (2 * (k + 1)) := funext fun ω ↦ by
      rw [mul_pow, ← abs_pow c (2 * (k + 1)),
        abs_of_nonneg (Even.pow_nonneg (even_two_mul (k + 1)) c)]
    rw [hcongr]
    exact (hX.1 k).const_mul _
  · rintro _ ⟨k, rfl⟩
    rw [theta2Term_eq_factorial]
    have hint : ∫ ω, (c * X ω) ^ (2 * (k + 1)) ∂μ =
        |c| ^ (2 * (k + 1)) * ∫ ω, X ω ^ (2 * (k + 1)) ∂μ := by
      have hcongr : (fun ω ↦ (c * X ω) ^ (2 * (k + 1))) =
          fun ω ↦ |c| ^ (2 * (k + 1)) * X ω ^ (2 * (k + 1)) := funext fun ω ↦ by
        rw [mul_pow, ← abs_pow c (2 * (k + 1)),
          abs_of_nonneg (Even.pow_nonneg (even_two_mul (k + 1)) c)]
      rw [hcongr, integral_const_mul]
    have hmom := integral_pow_two_mul_succ_le_theta2 (hasFiniteTheta2Norm_iff X μ |>.mpr hX) k
    have hcoeff_nn : (0 : ℝ) ≤ 2 ^ (k + 1) * ((k + 1).factorial : ℝ) /
        ((2 * (k + 1)).factorial : ℝ) := by positivity
    have hfac_ne : ((2 * (k + 1)).factorial : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    have hpow_ne : (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hle : (2 ^ (k + 1) * ((k + 1).factorial : ℝ) / ((2 * (k + 1)).factorial : ℝ)) *
        ∫ ω, (c * X ω) ^ (2 * (k + 1)) ∂μ ≤ (|c| * orliczTheta2Norm X μ) ^ (2 * (k + 1)) := by
      rw [hint, mul_pow]
      calc (2 ^ (k + 1) * ((k + 1).factorial : ℝ) / ((2 * (k + 1)).factorial : ℝ)) *
            (|c| ^ (2 * (k + 1)) * ∫ ω, X ω ^ (2 * (k + 1)) ∂μ)
          ≤ (2 ^ (k + 1) * ((k + 1).factorial : ℝ) / ((2 * (k + 1)).factorial : ℝ)) *
              (|c| ^ (2 * (k + 1)) *
                ((((2 * (k + 1)).factorial : ℝ) / (2 ^ (k + 1) * ((k + 1).factorial : ℝ))) *
                  orliczTheta2Norm X μ ^ (2 * (k + 1)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hmom (pow_nonneg (abs_nonneg c) _)) hcoeff_nn
        _ = |c| ^ (2 * (k + 1)) * orliczTheta2Norm X μ ^ (2 * (k + 1)) := by
            field_simp [hfac_ne, hpow_ne]
    have hnonneg : 0 ≤ (2 ^ (k + 1) * ((k + 1).factorial : ℝ) /
        ((2 * (k + 1)).factorial : ℝ)) * ∫ ω, (c * X ω) ^ (2 * (k + 1)) ∂μ :=
      mul_nonneg hcoeff_nn (integral_nonneg fun _ ↦ Even.pow_nonneg (even_two_mul _) _)
    have hcr : 0 ≤ |c| * orliczTheta2Norm X μ :=
      mul_nonneg (abs_nonneg c) (orliczTheta2Norm_nonneg X μ)
    have hrpow := Real.rpow_le_rpow hnonneg hle
      (by positivity : (0 : ℝ) ≤ 1 / ((2 * (k + 1) : ℕ) : ℝ))
    refine hrpow.trans_eq ?_
    rw [← Real.rpow_natCast (|c| * orliczTheta2Norm X μ), ← Real.rpow_mul hcr]
    have hkpos : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_one_div_cancel hkpos, Real.rpow_one]

private lemma pow_succ_div_factorial_le_exp_sub_one {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp x - 1 := by
  have hsum := Real.sum_le_exp_of_nonneg hx (m + 2)
  have h0_mem : (0 : ℕ) ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
  have hm_mem : (m + 1) ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
  have hne : (0 : ℕ) ≠ m + 1 := (Nat.succ_ne_zero m).symm
  have hsub_set : ({0, m + 1} : Finset ℕ) ⊆ Finset.range (m + 2) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact h0_mem
    · exact hm_mem
  have hsub : x ^ 0 / ((0 : ℕ).factorial : ℝ) + x ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
      ∑ i ∈ Finset.range (m + 2), x ^ i / (i.factorial : ℝ) := by
    calc x ^ 0 / ((0 : ℕ).factorial : ℝ) + x ^ (m + 1) / ((m + 1).factorial : ℝ)
        = ∑ i ∈ ({0, m + 1} : Finset ℕ), x ^ i / (i.factorial : ℝ) := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑ i ∈ Finset.range (m + 2), x ^ i / (i.factorial : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_set
            (fun i _ _ ↦ div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _))
  have h0_val : x ^ 0 / ((0 : ℕ).factorial : ℝ) = 1 := by norm_num
  linarith

private lemma factorial_succ_le_doubleFactorial_two_mul_add_one (m : ℕ) :
    (m + 1).factorial ≤ (2 * m + 1)‼ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [Nat.factorial_succ (m + 1), h1, Nat.doubleFactorial_add_two]
    exact Nat.mul_le_mul (by omega) ih

/-- The Buldygin–Kozachenko $\theta_1$-Orlicz norm is bounded above by the $\psi_1$-Orlicz norm
whenever $\|Y\|_{\psi_1, \mu}^{\mathrm{ext}} < \infty$. -/
theorem orliczTheta1Norm_le_orliczPsiNorm_one {μ : Measure Ω}
    {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y μ)
    (hfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) Y μ ≠ ∞) :
    HasFiniteTheta1Norm Y μ ∧ orliczTheta1Norm Y μ ≤ orliczPsiNorm 1 Y μ := by
  have hY1 : IsYoungFunction (expPowerYoung 1) := isYoungFunction_expPowerYoung le_rfl
  set c := orliczPsiNorm 1 Y μ
  have hc_nn : 0 ≤ c := orliczPsiNorm_nonneg 1 Y μ
  have hbound : ∀ c' : ℝ, c < c' →
      (∀ m : ℕ, Integrable (fun ω ↦ |Y ω| ^ (m + 1)) μ) ∧ ∀ m : ℕ, theta1Term Y μ m ≤ c' := by
    intro c' hc'
    have hc'_pos : 0 < c' := hc_nn.trans_lt hc'
    set c_nn : ℝ≥0 := Real.toNNReal c'
    have hc_coe : (c_nn : ℝ) = c' := Real.coe_toNNReal c' hc'_pos.le
    have hc_nn_pos : 0 < c_nn := Real.toNNReal_pos.mpr hc'_pos
    have hE_le : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) Y μ ≤ (c_nn : ℝ≥0∞) := by
      have hE_eq : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) Y μ = ENNReal.ofReal c := by
        dsimp only [c]
        rw [orliczPsiNorm_def, ENNReal.ofReal_toReal hfin]
      rw [hE_eq, ← ENNReal.ofReal_coe_nnreal, hc_coe]
      exact ENNReal.ofReal_le_ofReal hc'.le
    have hlint1 : ∫⁻ ω, expPowerYoung 1 (‖Y ω‖₊ / c_nn) ∂μ ≤ 1 :=
      (MeasureTheory.eLuxemburgNorm_le_coe_iff hY1 hY hc_nn_pos).mp hE_le
    have hlint_pow : ∀ m : ℕ,
        ∫⁻ ω, ENNReal.ofReal (|Y ω| ^ (m + 1) / (((m + 1).factorial : ℝ) * c' ^ (m + 1))) ∂μ ≤
          1 := by
      intro m
      simp_rw [expPowerYoung_apply] at hlint1
      refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_).trans hlint1
      have harg : (|Y ω| / c') ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
          Real.exp (|Y ω| / c') - 1 :=
        pow_succ_div_factorial_le_exp_sub_one (div_nonneg (abs_nonneg _) hc'_pos.le) m
      have hLHS : |Y ω| ^ (m + 1) / (((m + 1).factorial : ℝ) * c' ^ (m + 1)) =
          (|Y ω| / c') ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        rw [div_pow, div_div, mul_comm (c' ^ (m + 1))]
      have hRHS_eq : Real.exp (|Y ω| / c') - 1 = Real.exp (((‖Y ω‖₊ / c_nn : ℝ≥0) : ℝ) ^ (1 : ℝ)) -
          1 := by
        rw [NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hc_coe, Real.rpow_one]
      rw [hLHS, ← hRHS_eq]
      exact harg
    have hint_all : ∀ m : ℕ, Integrable (fun ω ↦ |Y ω| ^ (m + 1)) μ := by
      intro m
      have hm_meas : AEStronglyMeasurable
          (fun ω ↦ |Y ω| ^ (m + 1) / (((m + 1).factorial : ℝ) * c' ^ (m + 1))) μ :=
        ((continuous_abs.pow (m + 1)).div_const _).comp_aestronglyMeasurable hY
      have hm_nn : 0 ≤ᵐ[μ] fun ω ↦ |Y ω| ^ (m + 1) / (((m + 1).factorial : ℝ) * c' ^ (m + 1)) :=
        .of_forall fun ω ↦ div_nonneg (pow_nonneg (abs_nonneg _) _) (by positivity)
      have hint_scaled := (lintegral_ofReal_ne_top_iff_integrable hm_meas hm_nn).mp
        ((hlint_pow m).trans_lt ENNReal.one_lt_top).ne
      have hcongr : (fun ω ↦ |Y ω| ^ (m + 1)) =
          fun ω ↦ (((m + 1).factorial : ℝ) * c' ^ (m + 1)) *
            (|Y ω| ^ (m + 1) / (((m + 1).factorial : ℝ) * c' ^ (m + 1))) := funext fun ω ↦ by
        have hne : (((m + 1).factorial : ℝ) * c' ^ (m + 1)) ≠ 0 := by positivity
        field_simp [hne]
      rw [hcongr]
      exact hint_scaled.const_mul _
    refine ⟨hint_all, fun m ↦ ?_⟩
    have hm_int : Integrable
        (fun ω ↦ |Y ω| ^ (m + 1) / (((m + 1).factorial : ℝ) * c' ^ (m + 1))) μ :=
      (hint_all m).div_const _
    have hm_nn : 0 ≤ᵐ[μ] fun ω ↦ |Y ω| ^ (m + 1) / (((m + 1).factorial : ℝ) * c' ^ (m + 1)) :=
      .of_forall fun ω ↦ div_nonneg (pow_nonneg (abs_nonneg _) _) (by positivity)
    have hofReal_le : ENNReal.ofReal
        (∫ ω, |Y ω| ^ (m + 1) / (((m + 1).factorial : ℝ) * c' ^ (m + 1)) ∂μ) ≤
          ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hm_int hm_nn, ENNReal.ofReal_one]
      exact hlint_pow m
    have hint_le : ∫ ω, |Y ω| ^ (m + 1) / (((m + 1).factorial : ℝ) * c' ^ (m + 1)) ∂μ ≤ 1 :=
      ENNReal.ofReal_le_ofReal_iff zero_le_one |>.mp hofReal_le
    rw [integral_div] at hint_le
    have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))
    have hden_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) * c' ^ (m + 1) := by positivity
    have hdiv_le : (∫ ω, |Y ω| ^ (m + 1) ∂μ) / ((m + 1).factorial : ℝ) ≤ c' ^ (m + 1) := by
      rw [div_le_iff₀ hden_pos, one_mul] at hint_le
      rw [div_le_iff₀ hfac_pos]
      linarith
    have hnn_div : 0 ≤ (∫ ω, |Y ω| ^ (m + 1) ∂μ) / ((m + 1).factorial : ℝ) :=
      div_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)
    rw [theta1Term_def]
    have hrpow := Real.rpow_le_rpow hnn_div hdiv_le
      (by positivity : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ))
    refine hrpow.trans_eq ?_
    rw [← Real.rpow_natCast c', ← Real.rpow_mul hc'_pos.le]
    have hkpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [mul_one_div_cancel hkpos, Real.rpow_one]
  obtain ⟨hint_all, hle_succ⟩ := hbound (c + 1) (lt_add_one c)
  have hfin_theta1 : HasFiniteTheta1Norm Y μ := by
    rw [hasFiniteTheta1Norm_iff]
    exact ⟨hint_all, ⟨c + 1, by rintro _ ⟨m, rfl⟩; exact hle_succ m⟩⟩
  refine ⟨hfin_theta1, le_of_forall_gt_imp_ge_of_dense fun c' hc' ↦ ?_⟩
  rw [orliczTheta1Norm_def]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨m, rfl⟩; exact (hbound c' hc').2 m)

/-- The Buldygin–Kozachenko $\theta_2$-Orlicz norm is bounded above by the $\psi_2$-Orlicz norm
whenever $\|Y\|_{\psi_2, \mu}^{\mathrm{ext}} < \infty$. -/
theorem orliczTheta2Norm_le_orliczPsiNorm_two {μ : Measure Ω}
    {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y μ)
    (hfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) Y μ ≠ ∞) :
    HasFiniteTheta2Norm Y μ ∧ orliczTheta2Norm Y μ ≤ orliczPsiNorm 2 Y μ := by
  have hY2 : IsYoungFunction (expPowerYoung 2) := isYoungFunction_expPowerYoung (by norm_num)
  set c := orliczPsiNorm 2 Y μ
  have hc_nn : 0 ≤ c := orliczPsiNorm_nonneg 2 Y μ
  have hbound : ∀ c' : ℝ, c < c' →
      (∀ m : ℕ, Integrable (fun ω ↦ Y ω ^ (2 * (m + 1))) μ) ∧ ∀ m : ℕ, theta2Term Y μ m ≤ c' := by
    intro c' hc'
    have hc'_pos : 0 < c' := hc_nn.trans_lt hc'
    set c_nn : ℝ≥0 := Real.toNNReal c'
    have hc_coe : (c_nn : ℝ) = c' := Real.coe_toNNReal c' hc'_pos.le
    have hc_nn_pos : 0 < c_nn := Real.toNNReal_pos.mpr hc'_pos
    have hE_le : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) Y μ ≤ (c_nn : ℝ≥0∞) := by
      have hE_eq : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) Y μ = ENNReal.ofReal c := by
        dsimp only [c]
        rw [orliczPsiNorm_def, ENNReal.ofReal_toReal hfin]
      rw [hE_eq, ← ENNReal.ofReal_coe_nnreal, hc_coe]
      exact ENNReal.ofReal_le_ofReal hc'.le
    have hlint1 : ∫⁻ ω, expPowerYoung 2 (‖Y ω‖₊ / c_nn) ∂μ ≤ 1 :=
      (MeasureTheory.eLuxemburgNorm_le_coe_iff hY2 hY hc_nn_pos).mp hE_le
    have hlint_pow : ∀ m : ℕ,
        ∫⁻ ω, ENNReal.ofReal
            (Y ω ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * c' ^ (2 * (m + 1)))) ∂μ ≤ 1 := by
      intro m
      simp_rw [expPowerYoung_apply] at hlint1
      refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_).trans hlint1
      have harg : ((|Y ω| / c') ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
          Real.exp ((|Y ω| / c') ^ 2) - 1 :=
        pow_succ_div_factorial_le_exp_sub_one (sq_nonneg _) m
      have hLHS : Y ω ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * c' ^ (2 * (m + 1))) =
          ((|Y ω| / c') ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        rw [pow_mul, ← sq_abs (Y ω), div_pow, div_pow, ← pow_mul]
        ring
      have hRHS_eq : Real.exp ((|Y ω| / c') ^ 2) - 1 =
          Real.exp (((‖Y ω‖₊ / c_nn : ℝ≥0) : ℝ) ^ (2 : ℝ)) - 1 := by
        rw [NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hc_coe, Real.rpow_two]
      rw [hLHS, ← hRHS_eq]
      exact harg
    have hint_all : ∀ m : ℕ, Integrable (fun ω ↦ Y ω ^ (2 * (m + 1))) μ := by
      intro m
      have hm_meas : AEStronglyMeasurable
          (fun ω ↦ Y ω ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * c' ^ (2 * (m + 1)))) μ :=
        ((continuous_pow (2 * (m + 1))).div_const _).comp_aestronglyMeasurable hY
      have hm_nn : 0 ≤ᵐ[μ] fun ω ↦
          Y ω ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * c' ^ (2 * (m + 1))) :=
        .of_forall fun ω ↦ div_nonneg (Even.pow_nonneg (even_two_mul _) _) (by positivity)
      have hint_scaled := (lintegral_ofReal_ne_top_iff_integrable hm_meas hm_nn).mp
        ((hlint_pow m).trans_lt ENNReal.one_lt_top).ne
      have hcongr : (fun ω ↦ Y ω ^ (2 * (m + 1))) =
          fun ω ↦ (((m + 1).factorial : ℝ) * c' ^ (2 * (m + 1))) *
            (Y ω ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * c' ^ (2 * (m + 1)))) :=
        funext fun ω ↦ by
          have hne : (((m + 1).factorial : ℝ) * c' ^ (2 * (m + 1))) ≠ 0 := by positivity
          field_simp [hne]
      rw [hcongr]
      exact hint_scaled.const_mul _
    refine ⟨hint_all, fun m ↦ ?_⟩
    have hm_int : Integrable
        (fun ω ↦ Y ω ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * c' ^ (2 * (m + 1)))) μ :=
      (hint_all m).div_const _
    have hm_nn : 0 ≤ᵐ[μ] fun ω ↦
        Y ω ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * c' ^ (2 * (m + 1))) :=
      .of_forall fun ω ↦ div_nonneg (Even.pow_nonneg (even_two_mul _) _) (by positivity)
    have hofReal_le : ENNReal.ofReal
        (∫ ω, Y ω ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * c' ^ (2 * (m + 1))) ∂μ) ≤
          ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hm_int hm_nn, ENNReal.ofReal_one]
      exact hlint_pow m
    have hint_le :
        ∫ ω, Y ω ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * c' ^ (2 * (m + 1))) ∂μ ≤ 1 :=
      ENNReal.ofReal_le_ofReal_iff zero_le_one |>.mp hofReal_le
    rw [integral_div] at hint_le
    have hden_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) * c' ^ (2 * (m + 1)) := by positivity
    rw [div_le_iff₀ hden_pos, one_mul] at hint_le
    have hfac_df : ((m + 1).factorial : ℝ) ≤ (((2 * (m + 1) - 1)‼ : ℕ) : ℝ) := by
      have hnat : (m + 1).factorial ≤ (2 * (m + 1) - 1)‼ := by
        simpa [Nat.mul_add, Nat.add_sub_cancel] using
          factorial_succ_le_doubleFactorial_two_mul_add_one m
      exact_mod_cast hnat
    have hdf_pos : (0 : ℝ) < (((2 * (m + 1) - 1)‼ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
    have hdiv_le : (∫ ω, Y ω ^ (2 * (m + 1)) ∂μ) / (((2 * (m + 1) - 1)‼ : ℕ) : ℝ) ≤
        c' ^ (2 * (m + 1)) := by
      rw [div_le_iff₀ hdf_pos]
      calc ∫ ω, Y ω ^ (2 * (m + 1)) ∂μ
          ≤ ((m + 1).factorial : ℝ) * c' ^ (2 * (m + 1)) := hint_le
        _ ≤ (((2 * (m + 1) - 1)‼ : ℕ) : ℝ) * c' ^ (2 * (m + 1)) :=
            mul_le_mul_of_nonneg_right hfac_df (pow_nonneg hc'_pos.le _)
        _ = c' ^ (2 * (m + 1)) * (((2 * (m + 1) - 1)‼ : ℕ) : ℝ) := mul_comm _ _
    have hnn_div : 0 ≤ (∫ ω, Y ω ^ (2 * (m + 1)) ∂μ) / (((2 * (m + 1) - 1)‼ : ℕ) : ℝ) :=
      div_nonneg (integral_nonneg fun _ ↦ Even.pow_nonneg (even_two_mul _) _) (Nat.cast_nonneg _)
    rw [theta2Term_def]
    have hrpow := Real.rpow_le_rpow hnn_div hdiv_le
      (by positivity : (0 : ℝ) ≤ 1 / ((2 * (m + 1) : ℕ) : ℝ))
    refine hrpow.trans_eq ?_
    rw [← Real.rpow_natCast c', ← Real.rpow_mul hc'_pos.le]
    have hkpos : ((2 * (m + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_one_div_cancel hkpos, Real.rpow_one]
  obtain ⟨hint_all, hle_succ⟩ := hbound (c + 1) (lt_add_one c)
  have hfin_theta2 : HasFiniteTheta2Norm Y μ := by
    rw [hasFiniteTheta2Norm_iff]
    exact ⟨hint_all, ⟨c + 1, by rintro _ ⟨m, rfl⟩; exact hle_succ m⟩⟩
  refine ⟨hfin_theta2, le_of_forall_gt_imp_ge_of_dense fun c' hc' ↦ ?_⟩
  rw [orliczTheta2Norm_def]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨m, rfl⟩; exact (hbound c' hc').2 m)

end OrliczNormComparisons

/-! ### 2. Sub-Exponential Integrability and Entropy Bound -/

section SubExponentialEntropy

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma summable_succ_mul_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ (k + 1 : ℝ) * q ^ k) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h0 := summable_geometric_of_lt_one hq0 hq1
  simpa [pow_one, add_mul, one_mul] using h1.add h0

private lemma summable_succ_two_mul_succ_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ ((k + 2 : ℝ) * (k + 1 : ℝ)) * q ^ k) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).mul_left (3 : ℝ)
  have h0 := (summable_geometric_of_lt_one hq0 hq1).mul_left (2 : ℝ)
  have hsum : (fun k : ℕ ↦ ((k + 2 : ℝ) * (k + 1 : ℝ)) * q ^ k) =
      fun k : ℕ ↦ ((k : ℝ) ^ 2 * q ^ k + 3 * ((k : ℝ) ^ 1 * q ^ k)) + 2 * q ^ k :=
    funext fun k ↦ by ring
  rw [hsum]
  exact (h2.add h1).add h0

private lemma tsum_succ_mul_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℕ, (k + 1 : ℝ) * q ^ k = 1 / (1 - q) ^ 2 := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have h0 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).tsum_eq
  have h1 := tsum_geometric_of_lt_one hq0 hq1
  have hadd : ∑' k : ℕ, (k + 1 : ℝ) * q ^ k =
      (∑' k : ℕ, (k : ℝ) * q ^ k) + ∑' k : ℕ, q ^ k := by
    have heq : (fun k : ℕ ↦ (k + 1 : ℝ) * q ^ k) = fun k : ℕ ↦ (k : ℝ) * q ^ k + q ^ k :=
      funext fun k ↦ by ring
    rw [heq]
    have hpow1 : Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    exact hpow1.tsum_add (summable_geometric_of_lt_one hq0 hq1)
  rw [hadd, h0, h1]
  have hqne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  field_simp [hqne]
  ring

private lemma tsum_succ_two_mul_succ_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℕ, ((k + 2 : ℝ) * (k + 1 : ℝ)) * q ^ k = 2 / (1 - q) ^ 3 := by
  have hS2 := summable_succ_two_mul_succ_geometric hq0 hq1
  have hS1 := summable_succ_mul_geometric hq0 hq1
  have hshift : Summable (fun k : ℕ ↦ ((k + 2 : ℝ) * (k + 1 : ℝ)) * q ^ (k + 1)) := by
    have heq : (fun k : ℕ ↦ ((k + 2 : ℝ) * (k + 1 : ℝ)) * q ^ (k + 1)) =
        fun k : ℕ ↦ q * (((k + 2 : ℝ) * (k + 1 : ℝ)) * q ^ k) := funext fun k ↦ by ring
    rw [heq]
    exact hS2.mul_left q
  have hsub : (1 - q) * ∑' k : ℕ, ((k + 2 : ℝ) * (k + 1 : ℝ)) * q ^ k =
      (∑' k : ℕ, ((k + 2 : ℝ) * (k + 1 : ℝ)) * q ^ k) -
        ∑' k : ℕ, ((k + 2 : ℝ) * (k + 1 : ℝ)) * q ^ (k + 1) := by
    rw [sub_mul, one_mul, ← tsum_mul_left]
    congr 2
    ext k
    ring
  have hsplit : ∑' k : ℕ, ((k + 2 : ℝ) * (k + 1 : ℝ)) * q ^ k =
      2 + ∑' k : ℕ, ((k + 3 : ℝ) * (k + 2 : ℝ)) * q ^ (k + 1) := by
    rw [hS2.tsum_eq_zero_add]
    norm_num
    congr 1
    ext k
    ring
  have hS2_shift : Summable (fun k : ℕ ↦ ((k + 3 : ℝ) * (k + 2 : ℝ)) * q ^ (k + 1)) :=
    ((summable_nat_add_iff 1).mpr hS2).congr fun k ↦ by push_cast; ring
  have hdiff : (∑' k : ℕ, ((k + 3 : ℝ) * (k + 2 : ℝ)) * q ^ (k + 1)) -
      ∑' k : ℕ, ((k + 2 : ℝ) * (k + 1 : ℝ)) * q ^ (k + 1) =
      ∑' k : ℕ, 2 * ((k + 2 : ℝ) * q ^ (k + 1)) := by
    rw [← hS2_shift.tsum_sub hshift]
    congr 1
    ext k
    ring
  have hS1_shift : ∑' k : ℕ, ((k + 2 : ℝ) * q ^ (k + 1)) =
      (∑' k : ℕ, (k + 1 : ℝ) * q ^ k) - 1 := by
    rw [hS1.tsum_eq_zero_add]
    norm_num
    congr 1
    ext k
    ring
  have hsub' : (1 - q) * ∑' k : ℕ, ((k + 2 : ℝ) * (k + 1 : ℝ)) * q ^ k =
      2 + 2 * (1 / (1 - q) ^ 2 - 1) := by
    rw [hsub, hsplit, add_sub_assoc, hdiff, tsum_mul_left, hS1_shift,
      tsum_succ_mul_geometric hq0 hq1]
  have hqne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  rw [eq_div_iff (pow_ne_zero 3 hqne)]
  calc (∑' k : ℕ, ((k + 2 : ℝ) * (k + 1 : ℝ)) * q ^ k) * (1 - q) ^ 3
      = ((1 - q) * ∑' k : ℕ, ((k + 2 : ℝ) * (k + 1 : ℝ)) * q ^ k) * (1 - q) ^ 2 := by ring
    _ = (2 + 2 * (1 / (1 - q) ^ 2 - 1)) * (1 - q) ^ 2 := by rw [hsub']
    _ = 2 := by field_simp [hqne]; ring

private lemma integrable_sq_mul_exp_abs_le_of_theta1 {μ : Measure Ω}
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ) (hY1 : HasFiniteTheta1Norm Y μ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu_lt : u * orliczTheta1Norm Y μ < 1) :
    Integrable (fun ω ↦ Y ω ^ 2 * Real.exp (u * |Y ω|)) μ ∧
      ∫ ω, Y ω ^ 2 * Real.exp (u * |Y ω|) ∂μ ≤
        orliczTheta1Norm Y μ ^ 2 *
          ∑' k : ℕ, ((k + 2 : ℝ) * (k + 1 : ℝ)) * (orliczTheta1Norm Y μ * u) ^ k := by
  set r := orliczTheta1Norm Y μ
  have hr_nn : 0 ≤ r := orliczTheta1Norm_nonneg Y μ
  have hru_nn : 0 ≤ r * u := mul_nonneg hr_nn hu0
  have hru_lt : r * u < 1 := by rwa [mul_comm]
  have hsum_coeff := summable_succ_two_mul_succ_geometric hru_nn hru_lt
  have hsum_a : Summable (fun k : ℕ ↦ r ^ 2 * (((k + 2 : ℝ) * (k + 1 : ℝ)) * (r * u) ^ k)) :=
    hsum_coeff.mul_left (r ^ 2)
  let g : ℕ → Ω → ℝ := fun k ω ↦ (u ^ k / (k.factorial : ℝ)) * |Y ω| ^ (k + 2)
  have hg_nn : ∀ k ω, 0 ≤ g k ω := fun k ω ↦
    mul_nonneg (div_nonneg (pow_nonneg hu0 k) (Nat.cast_nonneg _)) (pow_nonneg (abs_nonneg _) _)
  have hg_meas : ∀ k, AEStronglyMeasurable (g k) μ := fun k ↦
    ((continuous_abs.pow (k + 2)).const_mul _).comp_aestronglyMeasurable hY_meas
  have hexp_series : ∀ ω, Real.exp (u * |Y ω|) =
      ∑' k : ℕ, (u * |Y ω|) ^ k / (k.factorial : ℝ) := fun ω ↦ by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hpt_eq : ∀ ω, ENNReal.ofReal (Y ω ^ 2 * Real.exp (u * |Y ω|)) =
      ∑' k : ℕ, ENNReal.ofReal (g k ω) := by
    intro ω
    have hsum_ω : Summable (fun k : ℕ ↦ g k ω) := by
      have heq : (fun k : ℕ ↦ g k ω) =
          fun k ↦ Y ω ^ 2 * ((u * |Y ω|) ^ k / (k.factorial : ℝ)) := funext fun k ↦ by
        dsimp only [g]
        rw [mul_pow, pow_add, sq_abs]
        ring
      rw [heq]
      exact (Real.summable_pow_div_factorial (u * |Y ω|)).mul_left _
    have hval : Y ω ^ 2 * Real.exp (u * |Y ω|) = ∑' k : ℕ, g k ω := by
      rw [hexp_series ω, ← tsum_mul_left]
      congr 1
      ext k
      dsimp only [g]
      rw [mul_pow, pow_add, sq_abs]
      ring
    rw [hval, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nn k ω) hsum_ω]
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2 * Real.exp (u * |Y ω|)) ∂μ =
      ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (g k ω) ∂μ := by
    simp_rw [hpt_eq]
    exact lintegral_tsum fun k ↦ (ENNReal.measurable_ofReal.comp_aemeasurable
      (hg_meas k).aemeasurable)
  have hterm_le : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal (g k ω) ∂μ ≤
      ENNReal.ofReal (r ^ 2 * (((k + 2 : ℝ) * (k + 1 : ℝ)) * (r * u) ^ k)) := by
    intro k
    have hg_int : Integrable (g k) μ := by
      rw [hasFiniteTheta1Norm_iff] at hY1
      exact (hY1.1 (k + 1)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall fun ω ↦ hg_nn k ω)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmom := integral_abs_pow_succ_le_theta1 hY1 (k + 1)
    rw [integral_const_mul]
    have hfac_eq : (((k + 2).factorial : ℝ)) =
        ((k + 2 : ℝ) * (k + 1 : ℝ)) * (k.factorial : ℝ) := by
      have hnat : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
        rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]
        ring
      exact_mod_cast hnat
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
    calc (u ^ k / (k.factorial : ℝ)) * ∫ ω, |Y ω| ^ (k + 2) ∂μ
        ≤ (u ^ k / (k.factorial : ℝ)) * (((k + 2).factorial : ℝ) * r ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left hmom (div_nonneg (pow_nonneg hu0 k) (Nat.cast_nonneg _))
      _ = r ^ 2 * (((k + 2 : ℝ) * (k + 1 : ℝ)) * (r * u) ^ k) := by
          rw [hfac_eq, mul_pow, pow_add]
          field_simp [hfac_ne]
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2 * Real.exp (u * |Y ω|)) ∂μ ≤
      ENNReal.ofReal (∑' k : ℕ, r ^ 2 * (((k + 2 : ℝ) * (k + 1 : ℝ)) * (r * u) ^ k)) := by
    rw [hlint_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_a]
    exact tsum_le_tsum hterm_le
  have hmeas_sq : AEStronglyMeasurable (fun ω ↦ Y ω ^ 2 * Real.exp (u * |Y ω|)) μ :=
    ((continuous_pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_abs))).comp_aestronglyMeasurable hY_meas
  have hnn_sq : 0 ≤ᵐ[μ] fun ω ↦ Y ω ^ 2 * Real.exp (u * |Y ω|) :=
    .of_forall fun ω ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hint_sq : Integrable (fun ω ↦ Y ω ^ 2 * Real.exp (u * |Y ω|)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas_sq hnn_sq).mp
      (hlint_le.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hint_sq, ?_⟩
  have hofReal_int : ENNReal.ofReal (∫ ω, Y ω ^ 2 * Real.exp (u * |Y ω|) ∂μ) ≤
      ENNReal.ofReal (∑' k : ℕ, r ^ 2 * (((k + 2 : ℝ) * (k + 1 : ℝ)) * (r * u) ^ k)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq hnn_sq]
    exact hlint_le
  have hint_le : ∫ ω, Y ω ^ 2 * Real.exp (u * |Y ω|) ∂μ ≤
      ∑' k : ℕ, r ^ 2 * (((k + 2 : ℝ) * (k + 1 : ℝ)) * (r * u) ^ k) :=
    (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun k ↦ by positivity)).mp hofReal_int
  exact hint_le.trans_eq tsum_mul_left

/-- Sub-exponential integrability: if $|s| \|Y\|_{\theta_1} < 1$, both $\exp(sY)$ and
$Y^2 \exp(sY)$ are integrable. -/
theorem integrable_sq_mul_exp_of_theta1Norm_lt_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ) (hY1 : HasFiniteTheta1Norm Y μ)
    {s : ℝ} (hs : |s| * orliczTheta1Norm Y μ < 1) :
    Integrable (fun ω ↦ Real.exp (s * Y ω)) μ ∧
      Integrable (fun ω ↦ Y ω ^ 2 * Real.exp (s * Y ω)) μ := by
  have hsq_abs := (integrable_sq_mul_exp_abs_le_of_theta1 hY_meas hY1 (abs_nonneg s) hs).1
  have hsq_meas : AEStronglyMeasurable (fun ω ↦ Y ω ^ 2 * Real.exp (s * Y ω)) μ :=
    ((continuous_pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).comp_aestronglyMeasurable hY_meas
  have hsq : Integrable (fun ω ↦ Y ω ^ 2 * Real.exp (s * Y ω)) μ := by
    refine hsq_abs.mono' hsq_meas (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    exact le_trans (le_abs_self (s * Y ω)) (by rw [abs_mul])
  have hexp_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (s * Y ω)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hY_meas.const_mul s)
  have hexp : Integrable (fun ω ↦ Real.exp (s * Y ω)) μ := by
    refine ((integrable_const (Real.exp |s|)).add hsq_abs).mono' hexp_meas (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hle_abs : Real.exp (s * Y ω) ≤ Real.exp (|s| * |Y ω|) :=
      Real.exp_le_exp.mpr (le_trans (le_abs_self _) (by rw [abs_mul]))
    rcases le_total |Y ω| 1 with hYle | hYge
    · refine le_add_of_le_of_nonneg (hle_abs.trans (Real.exp_le_exp.mpr ?_)) ?_
      · exact mul_le_of_le_one_right (abs_nonneg s) hYle
      · exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    · have h1_le_sq : 1 ≤ Y ω ^ 2 := by
        rw [← sq_abs]
        exact one_le_pow₀ hYge
      refine le_add_of_nonneg_of_le (Real.exp_pos _).le (hle_abs.trans ?_)
      calc Real.exp (|s| * |Y ω|) = 1 * Real.exp (|s| * |Y ω|) := (one_mul _).symm
        _ ≤ Y ω ^ 2 * Real.exp (|s| * |Y ω|) :=
          mul_le_mul_of_nonneg_right h1_le_sq (Real.exp_pos _).le
  exact ⟨hexp, hsq⟩

/-- Sub-exponential integrability of $Y \exp(sY)$ whenever $|s| \|Y\|_{\theta_1} < 1$. -/
theorem integrable_mul_exp_of_theta1Norm_lt_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ) (hY1 : HasFiniteTheta1Norm Y μ)
    {s : ℝ} (hs : |s| * orliczTheta1Norm Y μ < 1) :
    Integrable (fun ω ↦ Y ω * Real.exp (s * Y ω)) μ := by
  obtain ⟨hExp, hSq⟩ := integrable_sq_mul_exp_of_theta1Norm_lt_one hY_meas hY1 hs
  refine (hExp.add hSq).mono'
    (hY_meas.mul (Real.continuous_exp.comp_aestronglyMeasurable (hY_meas.const_mul s)))
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have habs : |Y ω| ≤ 1 + Y ω ^ 2 := by nlinarith [sq_abs (Y ω), sq_nonneg (|Y ω| - 1)]
  calc |Y ω| * Real.exp (s * Y ω)
      ≤ (1 + Y ω ^ 2) * Real.exp (s * Y ω) :=
        mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
    _ = Real.exp (s * Y ω) + Y ω ^ 2 * Real.exp (s * Y ω) := by ring

/-- Sub-exponential second-moment tilted expectation bound (`arXiv:2210.09398` Section 3,
eq. `\label{eq:sbEMGF}`): for $s \ge 0$ with $s \|Y\|_{\theta_1} < 1$,
$\mathrm{E}[Y^2 e^{sY}] \le \|Y\|_{\theta_1}^2 \sum_{k=0}^\infty (k+2)(k+1)(\|Y\|_{\theta_1} s)^k$.
-/
theorem integral_sq_mul_exp_le_of_theta1 {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ) (hY1 : HasFiniteTheta1Norm Y μ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs_lt : s * orliczTheta1Norm Y μ < 1) :
    ∫ ω, Y ω ^ 2 * Real.exp (s * Y ω) ∂μ ≤
      orliczTheta1Norm Y μ ^ 2 *
        ∑' k : ℕ, ((k + 2 : ℝ) * (k + 1 : ℝ)) * (orliczTheta1Norm Y μ * s) ^ k := by
  have hsq_abs := integrable_sq_mul_exp_abs_le_of_theta1 hY_meas hY1 hs0 hs_lt
  have hs_abs : |s| * orliczTheta1Norm Y μ < 1 := by rwa [abs_of_nonneg hs0]
  have hsq := (integrable_sq_mul_exp_of_theta1Norm_lt_one hY_meas hY1 hs_abs).2
  refine (integral_mono hsq hsq_abs.1 fun ω ↦ ?_).trans hsq_abs.2
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (le_abs_self (Y ω)) hs0

private lemma continuousOn_integral_pow_mul_exp_Icc {μ : Measure Ω} {Y : Ω → ℝ} (p : ℕ)
    (hInt0 : Integrable (fun ω ↦ Y ω ^ p) μ)
    (hInt1 : Integrable (fun ω ↦ Y ω ^ p * Real.exp (1 * Y ω)) μ)
    (hMeas : ∀ s ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (fun ω ↦ Y ω ^ p * Real.exp (s * Y ω)) μ) :
    ContinuousOn (fun s ↦ ∫ ω, Y ω ^ p * Real.exp (s * Y ω) ∂μ) (Icc (0 : ℝ) 1) := by
  intro s₀ hs₀
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ ‖Y ω ^ p‖ + ‖Y ω ^ p * Real.exp (1 * Y ω)‖)
    (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hMeas s hs)
    (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ .of_forall fun ω ↦ ?_)
    (hInt0.norm.add hInt1.norm)
    (.of_forall fun ω ↦ ((continuous_const.mul (continuous_exp.comp
      (continuous_id.mul continuous_const))).tendsto s₀).mono_left nhdsWithin_le_nhds)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rcases le_total (Y ω) 0 with hy | hy
  · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.1 hy))
  · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 hy)) (abs_nonneg _)

private lemma continuousOn_integral_Icc_right {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t ↦ ∫ s in t..1, g s) (Icc (0 : ℝ) 1) := by
  have hg_int : IntegrableOn g (uIcc (0 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hg.integrableOn_Icc
  have hprim : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) (Icc (0 : ℝ) 1) :=
    (intervalIntegral.continuousOn_primitive_interval hg_int).mono
      (Set.uIcc_of_le (zero_le_one (α := ℝ)) ▸ Subset.rfl)
  refine ContinuousOn.congr
    ((continuousOn_const (c := ∫ s in (0 : ℝ)..1, g s)).sub hprim) fun t ht ↦ ?_
  have h0t : IntervalIntegrable g volume 0 t :=
    (hg.mono (Set.uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
  have ht1 : IntervalIntegrable g volume t 1 :=
    (hg.mono (Set.uIcc_of_le ht.2 ▸ Icc_subset_Icc_left ht.1)).intervalIntegrable
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h0t ht1)

private lemma double_integral_two_sq_div_one_sub_cube {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ t in (0 : ℝ)..1, ∫ s in t..1, 2 * r ^ 2 / (1 - r * s) ^ 3 = r ^ 2 / (1 - r) ^ 2 := by
  have hden_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - r * s := fun s hs ↦ by
    have hrs : r * s ≤ r := mul_le_of_le_one_right hr0 hs.2
    linarith
  have hinner_cont : ContinuousOn (fun s ↦ 2 * r ^ 2 / (1 - r * s) ^ 3) (Icc (0 : ℝ) 1) :=
    continuousOn_const.div
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 3)
      fun s hs ↦ pow_ne_zero 3 (hden_pos s hs).ne'
  have hinner_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ r / (1 - r * x) ^ 2) (2 * r ^ 2 / (1 - r * s) ^ 3) s := by
    intro s hs
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - r * x) (-r) s :=
      (((hasDerivAt_id s).const_mul r).const_sub 1).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - r * x) ^ 2) (2 * (1 - r * s) ^ 1 * (-r)) s :=
      hd1.pow 2
    have hne2 : (1 - r * s) ^ 2 ≠ 0 := pow_ne_zero 2 (hden_pos s hs).ne'
    have hd3 := (hasDerivAt_const s r).div hd2 hne2
    refine hd3.congr_deriv ?_
    have hne : 1 - r * s ≠ 0 := (hden_pos s hs).ne'
    field_simp [hne]
    ring
  have hinner_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      ∫ s in t..1, 2 * r ^ 2 / (1 - r * s) ^ 3 = r / (1 - r) ^ 2 - r / (1 - r * t) ^ 2 := by
    intro t ht
    have hsub : uIcc t 1 ⊆ Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le ht.2]
      exact Icc_subset_Icc_left ht.1
    have hint : IntervalIntegrable (fun s ↦ 2 * r ^ 2 / (1 - r * s) ^ 3) volume t 1 :=
      (hinner_cont.mono hsub).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hinner_deriv s (hsub hs)) hint
    simpa [mul_one] using hftc
  have houter_congr :
      (∫ t in (0 : ℝ)..1, ∫ s in t..1, 2 * r ^ 2 / (1 - r * s) ^ 3) =
        ∫ t in (0 : ℝ)..1, (r / (1 - r) ^ 2 - r / (1 - r * t) ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hinner_eq t ht
  rw [houter_congr]
  have houter_cont : ContinuousOn (fun t ↦ r / (1 - r) ^ 2 - r / (1 - r * t) ^ 2) (Icc (0 : ℝ) 1) :=
    continuousOn_const.sub (continuousOn_const.div
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
      fun t ht ↦ pow_ne_zero 2 (hden_pos t ht).ne')
  have houter_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ r / (1 - r) ^ 2 * x - 1 / (1 - r * x))
        (r / (1 - r) ^ 2 - r / (1 - r * t) ^ 2) t := by
    intro t ht
    have hd_lin : HasDerivAt (fun x : ℝ ↦ r / (1 - r) ^ 2 * x) (r / (1 - r) ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (r / (1 - r) ^ 2)
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - r * x) (-r) t :=
      (((hasDerivAt_id t).const_mul r).const_sub 1).congr_deriv (by ring)
    have hd_inv := (hasDerivAt_const t (1 : ℝ)).div hd1 (hden_pos t ht).ne'
    refine (hd_lin.sub hd_inv).congr_deriv ?_
    have hne : 1 - r * t ≠ 0 := (hden_pos t ht).ne'
    field_simp [hne]
    ring
  have hint_outer :
      IntervalIntegrable (fun t ↦ r / (1 - r) ^ 2 - r / (1 - r * t) ^ 2) volume 0 1 :=
    (houter_cont.mono (Set.uIcc_of_le (zero_le_one (α := ℝ)) ▸ Subset.rfl)).intervalIntegrable
  have hftc_outer := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ houter_deriv t (Set.uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)) hint_outer
  rw [hftc_outer]
  have hrne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  field_simp [hrne]
  ring

/-- Sub-exponential log-moment entropy bound (`arXiv:2210.09398` Section 3, Step 1 of Corollary 1,
L321 and `\label{eq:sy}`): if $\mathrm{E}[Y] = 0$ and $\|Y\|_{\theta_1} < 1$, then
$S(Y) \le \|Y\|_{\theta_1}^2 / (1 - \|Y\|_{\theta_1})^2$. -/
theorem logMomentEntropy_le_of_orliczTheta1Norm_lt_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ) (hY1 : HasFiniteTheta1Norm Y μ)
    (hmean : ∫ ω, Y ω ∂μ = 0) (hlt : orliczTheta1Norm Y μ < 1) :
    logMomentEntropy Y μ ≤ orliczTheta1Norm Y μ ^ 2 / (1 - orliczTheta1Norm Y μ) ^ 2 := by
  set r := orliczTheta1Norm Y μ
  have hr0 : 0 ≤ r := orliczTheta1Norm_nonneg Y μ
  have hInt : ∀ s ∈ Icc (0 : ℝ) 1,
      Integrable (fun ω ↦ Real.exp (s * Y ω)) μ ∧
        Integrable (fun ω ↦ Y ω ^ 2 * Real.exp (s * Y ω)) μ := fun s hs ↦
    integrable_sq_mul_exp_of_theta1Norm_lt_one hY_meas hY1 (by
      rw [abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left hr0 hs.2).trans_lt hlt)
  have hY_int : Integrable Y μ := by
    rw [hasFiniteTheta1Norm_iff] at hY1
    exact (hY1.1 0).mono' hY_meas (.of_forall fun ω ↦ by simp)
  have hfluct := logMomentEntropy_eq_double_integral_tiltedVariance hY_meas hInt
  let V : ℝ → ℝ := fun s ↦ tiltedExpectation (fun ω ↦ s * Y ω)
    (fun ω ↦ (Y ω - tiltedExpectation (fun ω ↦ s * Y ω) Y μ) ^ 2) μ
  have hZ_cont : ContinuousOn (fun s ↦ ∫ ω, Real.exp (s * Y ω) ∂μ) (Icc (0 : ℝ) 1) := by
    have hcongr : (fun s ↦ ∫ ω, Real.exp (s * Y ω) ∂μ) =
        fun s ↦ ∫ ω, Y ω ^ 0 * Real.exp (s * Y ω) ∂μ := funext fun s ↦ by simp
    rw [hcongr]
    exact continuousOn_integral_pow_mul_exp_Icc 0 (integrable_const 1)
      (by simpa using (hInt 1 ⟨zero_le_one, le_rfl⟩).1)
      (fun s hs ↦ by simpa using (hInt s hs).1.aestronglyMeasurable)
  have hZ'_cont : ContinuousOn (fun s ↦ ∫ ω, Y ω * Real.exp (s * Y ω) ∂μ) (Icc (0 : ℝ) 1) := by
    have hcongr : (fun s ↦ ∫ ω, Y ω * Real.exp (s * Y ω) ∂μ) =
        fun s ↦ ∫ ω, Y ω ^ 1 * Real.exp (s * Y ω) ∂μ := funext fun s ↦ by simp
    have h1_int : Integrable (fun ω ↦ Y ω ^ 1 * Real.exp (1 * Y ω)) μ := by
      have h1 := integrable_mul_exp_of_theta1Norm_lt_one hY_meas hY1 (s := 1)
        (by simpa using hlt)
      simpa using h1
    rw [hcongr]
    exact continuousOn_integral_pow_mul_exp_Icc 1 (by simpa using hY_int) h1_int
      (fun s hs ↦ by
        simpa using (integrable_mul_exp_of_theta1Norm_lt_one hY_meas hY1 (by
          rw [abs_of_nonneg hs.1]
          exact (mul_le_of_le_one_left hr0 hs.2).trans_lt hlt)).aestronglyMeasurable)
  have hZ''_cont : ContinuousOn (fun s ↦ ∫ ω, Y ω ^ 2 * Real.exp (s * Y ω) ∂μ) (Icc (0 : ℝ) 1) :=
    continuousOn_integral_pow_mul_exp_Icc 2
      (by rw [hasFiniteTheta1Norm_iff] at hY1
          exact (hY1.1 1).congr (.of_forall fun ω ↦ by simp [sq_abs]))
      (hInt 1 ⟨zero_le_one, le_rfl⟩).2
      (fun s hs ↦ (hInt s hs).2.aestronglyMeasurable)
  have hV_eq : EqOn V (fun s ↦
      (∫ ω, Y ω ^ 2 * Real.exp (s * Y ω) ∂μ) / (∫ ω, Real.exp (s * Y ω) ∂μ) -
        ((∫ ω, Y ω * Real.exp (s * Y ω) ∂μ) / (∫ ω, Real.exp (s * Y ω) ∂μ)) ^ 2)
      (Icc (0 : ℝ) 1) := by
    intro s hs
    have hExp := (hInt s hs).1
    have hY2Exp := (hInt s hs).2
    have hYExp : Integrable (fun ω ↦ Y ω * Real.exp (s * Y ω)) μ :=
      integrable_mul_exp_of_theta1Norm_lt_one hY_meas hY1 (by
        rw [abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left hr0 hs.2).trans_lt hlt)
    set Z := ∫ ω, Real.exp (s * Y ω) ∂μ
    set Z' := ∫ ω, Y ω * Real.exp (s * Y ω) ∂μ
    set Z'' := ∫ ω, Y ω ^ 2 * Real.exp (s * Y ω) ∂μ
    set ms := tiltedExpectation (fun ω ↦ s * Y ω) Y μ
    have hZ : 0 < Z := integral_exp_pos hExp
    have hexpand : (fun ω ↦ (Y ω - ms) ^ 2 * Real.exp (s * Y ω)) =
        fun ω ↦ (Y ω ^ 2 * Real.exp (s * Y ω) - (2 * ms) * (Y ω * Real.exp (s * Y ω))) +
          ms ^ 2 * Real.exp (s * Y ω) := funext fun ω ↦ by ring
    have hint_num : ∫ ω, (Y ω - ms) ^ 2 * Real.exp (s * Y ω) ∂μ =
        (Z'' - (2 * ms) * Z') + ms ^ 2 * Z := by
      rw [hexpand,
        integral_add
          (f := fun ω ↦ Y ω ^ 2 * Real.exp (s * Y ω) - (2 * ms) * (Y ω * Real.exp (s * Y ω)))
          (g := fun ω ↦ ms ^ 2 * Real.exp (s * Y ω)) (hY2Exp.sub (hYExp.const_mul _))
          (hExp.const_mul _),
        integral_sub (f := fun ω ↦ Y ω ^ 2 * Real.exp (s * Y ω))
          (g := fun ω ↦ (2 * ms) * (Y ω * Real.exp (s * Y ω))) hY2Exp (hYExp.const_mul _),
        integral_const_mul, integral_const_mul]
    have hms_eq : ms = Z' / Z := tiltedExpectation_def _ _ _
    have hZne : Z ≠ 0 := hZ.ne'
    dsimp only [V]
    rw [tiltedExpectation_def, hint_num, hms_eq]
    change ((Z'' - (2 * (Z' / Z)) * Z') + (Z' / Z) ^ 2 * Z) / Z = Z'' / Z - (Z' / Z) ^ 2
    field_simp [hZne]
    ring
  have hV_cont : ContinuousOn V (Icc (0 : ℝ) 1) := by
    refine ContinuousOn.congr ?_ hV_eq
    have hZne : ∀ s ∈ Icc (0 : ℝ) 1, (∫ ω, Real.exp (s * Y ω) ∂μ) ≠ 0 :=
      fun s hs ↦ (integral_exp_pos (hInt s hs).1).ne'
    exact (hZ''_cont.div hZ_cont hZne).sub ((hZ'_cont.div hZ_cont hZne).pow 2)
  have hden_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - r * s := fun s hs ↦ by
    have hrs : r * s ≤ r := mul_le_of_le_one_right hr0 hs.2
    linarith
  have hB_cont : ContinuousOn (fun s ↦ 2 * r ^ 2 / (1 - r * s) ^ 3) (Icc (0 : ℝ) 1) :=
    continuousOn_const.div
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 3)
      fun s hs ↦ pow_ne_zero 3 (hden_pos s hs).ne'
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, V s ≤ 2 * r ^ 2 / (1 - r * s) ^ 3 := by
    intro s hs
    have h1 := tiltedVariance_le_integral_sq_exp hY_int hmean s (hInt s hs).1 (hInt s hs).2
    have hs_lt : s * r < 1 := (mul_le_of_le_one_left hr0 hs.2).trans_lt hlt
    have h2 := integral_sq_mul_exp_le_of_theta1 hY_meas hY1 hs.1 hs_lt
    have hrs_nn : 0 ≤ r * s := mul_nonneg hr0 hs.1
    have hrs_lt : r * s < 1 := by rwa [mul_comm]
    rw [tsum_succ_two_mul_succ_geometric hrs_nn hrs_lt] at h2
    have h2' : r ^ 2 * (2 / (1 - r * s) ^ 3) = 2 * r ^ 2 / (1 - r * s) ^ 3 := by ring
    exact h1.trans (h2.trans_eq h2')
  have hinner_le : ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ s in t..1, V s) ≤ ∫ s in t..1, 2 * r ^ 2 / (1 - r * s) ^ 3 := by
    intro t ht
    have hsub : uIcc t 1 ⊆ Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le ht.2]
      exact Icc_subset_Icc_left ht.1
    refine intervalIntegral.integral_mono_on ht.2
      ((hV_cont.mono hsub).intervalIntegrable)
      ((hB_cont.mono hsub).intervalIntegrable) ?_
    intro s hs
    exact hpt s ⟨ht.1.trans hs.1, hs.2⟩
  have houter_V_int : IntervalIntegrable (fun t ↦ ∫ s in t..1, V s) volume 0 1 :=
    ((continuousOn_integral_Icc_right hV_cont).mono
      (Set.uIcc_of_le (zero_le_one (α := ℝ)) ▸ Subset.rfl)).intervalIntegrable
  have houter_B_int :
      IntervalIntegrable (fun t ↦ ∫ s in t..1, 2 * r ^ 2 / (1 - r * s) ^ 3) volume 0 1 :=
    ((continuousOn_integral_Icc_right hB_cont).mono
      (Set.uIcc_of_le (zero_le_one (α := ℝ)) ▸ Subset.rfl)).intervalIntegrable
  rw [hfluct]
  exact (intervalIntegral.integral_mono_on zero_le_one houter_V_int houter_B_int hinner_le).trans_eq
    (double_integral_two_sq_div_one_sub_cube hr0 hlt)

end SubExponentialEntropy

/-! ### 3. Sub-Gaussian MGF and Entropy Bounds -/

section SubGaussianEntropy

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma abs_pow_two_mul_add_one_le (a : ℝ) (k : ℕ) :
    |a| ^ (2 * k + 1) ≤ (1 / 2 : ℝ) * (a ^ (2 * k) + a ^ (2 * (k + 1))) := by
  have hmul : |a| ^ (2 * k + 1) = |a| ^ k * |a| ^ (k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hsq1 : (|a| ^ k) ^ 2 = a ^ (2 * k) := by
    rw [← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]
  have hsq2 : (|a| ^ (k + 1)) ^ 2 = a ^ (2 * (k + 1)) := by
    rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, sq_abs, ← pow_mul]
  have ham : 2 * (|a| ^ k * |a| ^ (k + 1)) ≤ (|a| ^ k) ^ 2 + (|a| ^ (k + 1)) ^ 2 := by
    linarith [two_mul_le_add_sq (|a| ^ k) (|a| ^ (k + 1))]
  rw [hmul]
  linarith

private lemma add_two_le_two_pow {j : ℕ} (hj : 2 ≤ j) : (j : ℝ) + 2 ≤ 2 ^ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hj with h2 | hgt
    · have : j = 1 := by omega
      subst this
      norm_num
    · have hj2 : 2 ≤ j := by omega
      have ih' := ih hj2
      have hpos : (1 : ℝ) ≤ (j : ℝ) + 2 := by
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      calc ((j + 1 : ℕ) : ℝ) + 2 = ((j : ℝ) + 2) + 1 := by push_cast; ring
        _ ≤ ((j : ℝ) + 2) + ((j : ℝ) + 2) := add_le_add_right hpos _
        _ = 2 * ((j : ℝ) + 2) := by ring
        _ ≤ 2 * 2 ^ j := mul_le_mul_of_nonneg_left ih' zero_le_two
        _ = 2 ^ (j + 1) := (pow_succ' 2 j).symm

private lemma coeff_odd_regroup_le {j : ℕ} (hj : 2 ≤ j) :
    1 / ((2 * j).factorial : ℝ) + 1 / (2 * ((2 * j - 1).factorial : ℝ)) +
        1 / (2 * ((2 * j + 1).factorial : ℝ)) ≤
      2 ^ j / ((2 * j).factorial : ℝ) := by
  have hD_pos : (0 : ℝ) < ((2 * j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hD_ne : ((2 * j).factorial : ℝ) ≠ 0 := hD_pos.ne'
  have hpred : (2 * j).factorial = (2 * j) * (2 * j - 1).factorial :=
    (Nat.mul_factorial_pred (by omega : 2 * j ≠ 0)).symm
  have hsucc : (2 * j + 1).factorial = (2 * j + 1) * (2 * j).factorial :=
    Nat.factorial_succ (2 * j)
  have hpred_r : (((2 * j).factorial : ℝ)) = 2 * (j : ℝ) * ((2 * j - 1).factorial : ℝ) := by
    exact_mod_cast hpred
  have hsucc_r : (((2 * j + 1).factorial : ℝ)) = (2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ) := by
    exact_mod_cast hsucc
  have hterm1 : 1 / (2 * ((2 * j - 1).factorial : ℝ)) = (j : ℝ) / ((2 * j).factorial : ℝ) := by
    have hne : ((2 * j - 1).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    rw [hpred_r]
    field_simp [hne]
  have hterm2 : 1 / (2 * ((2 * j + 1).factorial : ℝ)) ≤ 1 / ((2 * j).factorial : ℝ) := by
    rw [hsucc_r]
    refine one_div_le_one_div_of_le hD_pos ?_
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  have hsum : 1 / ((2 * j).factorial : ℝ) + 1 / (2 * ((2 * j - 1).factorial : ℝ)) +
      1 / (2 * ((2 * j + 1).factorial : ℝ)) ≤ ((j : ℝ) + 2) / ((2 * j).factorial : ℝ) := by
    rw [hterm1]
    calc 1 / ((2 * j).factorial : ℝ) + (j : ℝ) / ((2 * j).factorial : ℝ) +
          1 / (2 * ((2 * j + 1).factorial : ℝ))
        ≤ 1 / ((2 * j).factorial : ℝ) + (j : ℝ) / ((2 * j).factorial : ℝ) +
            1 / ((2 * j).factorial : ℝ) := by linarith
      _ = ((j : ℝ) + 2) / ((2 * j).factorial : ℝ) := by ring
  exact hsum.trans (div_le_div_of_nonneg_right (add_two_le_two_pow hj) hD_pos.le)

private lemma tsum_regroup_even_odd {u v : ℕ → ℝ} {M c0 : ℝ} (_hc0 : 0 ≤ c0) (hM : 1 ≤ M)
    (hv_nn : ∀ k, 0 ≤ v k)
    (hv_sum : Summable (fun k : ℕ ↦ (2 ^ k / ((2 * k).factorial : ℝ)) * v k))
    (hu_even_sum : Summable (fun k : ℕ ↦ u (2 * k)))
    (hu_odd_sum : Summable (fun k : ℕ ↦ u (2 * k + 1)))
    (hu0 : u 0 ≤ v 0)
    (hu_even : ∀ k : ℕ, u (2 * (k + 1)) ≤ v (k + 1) / ((2 * (k + 1)).factorial : ℝ))
    (hu1 : u 1 ≤ (c0 / 2) * (v 0 + v 1))
    (hu_odd : ∀ k : ℕ,
      u (2 * (k + 1) + 1) ≤ (v (k + 1) + v (k + 2)) / (2 * ((2 * (k + 1) + 1).factorial : ℝ)))
    (h0 : 1 + c0 / 2 ≤ M) (h1 : 1 / 2 + c0 / 2 + 1 / 12 ≤ M) :
    ∑' n : ℕ, u n ≤ M * ∑' k : ℕ, (2 ^ k / ((2 * k).factorial : ℝ)) * v k := by
  let e : ℕ → ℝ := fun k ↦ v k / ((2 * k).factorial : ℝ)
  let p1 : ℕ → ℝ := fun k ↦
    if k = 0 then (c0 / 2) * v 0 else v k / (2 * ((2 * k + 1).factorial : ℝ))
  let p2 : ℕ → ℝ := fun k ↦
    if k = 0 then (c0 / 2) * v 1 else v (k + 1) / (2 * ((2 * k + 1).factorial : ℝ))
  have he_sum : Summable e := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg (hv_nn k) (Nat.cast_nonneg _)) (fun k ↦ ?_) hv_sum
    have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    calc e k = (1 / ((2 * k).factorial : ℝ)) * v k := by dsimp only [e]; ring
      _ ≤ (2 ^ k / ((2 * k).factorial : ℝ)) * v k :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)) (hv_nn k)
  have hp1_sum : Summable p1 := by
    rw [← summable_nat_add_iff 1]
    have hv_shift : Summable (fun k : ℕ ↦ (2 ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) *
        v (k + 1)) := (summable_nat_add_iff 1).mpr hv_sum
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hv_shift
    · dsimp only [p1]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact div_nonneg (hv_nn _) (by positivity)
    · dsimp only [p1]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hfac_le : ((2 * (k + 1)).factorial : ℝ) ≤ 2 * ((2 * (k + 1) + 1).factorial : ℝ) := by
        have h1 : (2 * (k + 1)).factorial ≤ (2 * (k + 1) + 1).factorial :=
          Nat.factorial_le (by omega)
        have h1r : ((2 * (k + 1)).factorial : ℝ) ≤ ((2 * (k + 1) + 1).factorial : ℝ) := by
          exact_mod_cast h1
        linarith [Nat.cast_nonneg (α := ℝ) ((2 * (k + 1) + 1).factorial)]
      have hpos : (0 : ℝ) < ((2 * (k + 1)).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hpow : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
      calc v (k + 1) / (2 * ((2 * (k + 1) + 1).factorial : ℝ))
          ≤ v (k + 1) / ((2 * (k + 1)).factorial : ℝ) :=
            div_le_div_of_nonneg_left (hv_nn _) hpos hfac_le
        _ ≤ (2 ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) * v (k + 1) := by
            rw [div_mul_eq_mul_div, mul_comm (2 ^ (k + 1))]
            exact div_le_div_of_nonneg_right
              (le_mul_of_one_le_right (hv_nn _) hpow) hpos.le
  have hp2_sum : Summable p2 := by
    rw [← summable_nat_add_iff 1]
    have hv_shift : Summable (fun k : ℕ ↦ (2 ^ (k + 2) / ((2 * (k + 2)).factorial : ℝ)) *
        v (k + 2)) := (summable_nat_add_iff 2).mpr hv_sum
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hv_shift
    · dsimp only [p2]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact div_nonneg (hv_nn _) (by positivity)
    · dsimp only [p2]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hfac_eq : (2 * (k + 2)).factorial = (2 * (k + 2)) * (2 * (k + 1) + 1).factorial := by
        have h1 : 2 * (k + 2) = (2 * (k + 1) + 1) + 1 := by omega
        rw [h1, Nat.factorial_succ]
      have hfac_r : ((2 * (k + 2)).factorial : ℝ) =
          2 * ((k + 2 : ℕ) : ℝ) * ((2 * (k + 1) + 1).factorial : ℝ) := by
        exact_mod_cast hfac_eq
      have hpow : ((k + 2 : ℕ) : ℝ) ≤ 2 ^ (k + 2) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := k + 2)).le
      have hpos : (0 : ℝ) < ((2 * (k + 2)).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hterm : 1 / (2 * ((2 * (k + 1) + 1).factorial : ℝ)) =
          ((k + 2 : ℕ) : ℝ) / ((2 * (k + 2)).factorial : ℝ) := by
        have hne : ((2 * (k + 1) + 1).factorial : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
        rw [hfac_r]
        field_simp [hne]
      calc v (k + 2) / (2 * ((2 * (k + 1) + 1).factorial : ℝ))
          = (1 / (2 * ((2 * (k + 1) + 1).factorial : ℝ))) * v (k + 2) := by ring
        _ = (((k + 2 : ℕ) : ℝ) / ((2 * (k + 2)).factorial : ℝ)) * v (k + 2) := by rw [hterm]
        _ ≤ (2 ^ (k + 2) / ((2 * (k + 2)).factorial : ℝ)) * v (k + 2) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hpow hpos.le) (hv_nn _)
  have hu_le_e : ∀ k : ℕ, u (2 * k) ≤ e k := by
    intro k
    rcases k with _ | k
    · simpa [e] using hu0
    · exact hu_even k
  have hu_le_p : ∀ k : ℕ, u (2 * k + 1) ≤ p1 k + p2 k := by
    intro k
    rcases k with _ | k
    · dsimp only [p1, p2]
      simpa [add_mul, mul_add] using hu1.trans_eq (by ring)
    · dsimp only [p1, p2]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact (hu_odd k).trans_eq (by ring)
  have htsum_eq : ∑' n : ℕ, u n = (∑' k : ℕ, u (2 * k)) + ∑' k : ℕ, u (2 * k + 1) :=
    (tsum_even_add_odd hu_even_sum hu_odd_sum).symm
  have htsum_even : ∑' k : ℕ, u (2 * k) ≤ ∑' k : ℕ, e k :=
    hu_even_sum.tsum_le_tsum hu_le_e he_sum
  have htsum_odd : ∑' k : ℕ, u (2 * k + 1) ≤ (∑' k : ℕ, p1 k) + ∑' k : ℕ, p2 k :=
    (hu_odd_sum.tsum_le_tsum hu_le_p (hp1_sum.add hp2_sum)).trans_eq (hp1_sum.tsum_add hp2_sum)
  have he_split : ∑' k : ℕ, e k = v 0 + (v 1 / 2 + ∑' k : ℕ, e (k + 2)) := by
    rw [he_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr he_sum).tsum_eq_zero_add]
    have he0 : e 0 = v 0 := by simp [e]
    have he1 : e 1 = v 1 / 2 := by dsimp only [e]; norm_num
    rw [he0, he1]
  have hp1_split : ∑' k : ℕ, p1 k =
      (c0 / 2) * v 0 + (v 1 / 12 + ∑' k : ℕ, p1 (k + 2)) := by
    rw [hp1_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hp1_sum).tsum_eq_zero_add]
    have hp10 : p1 0 = (c0 / 2) * v 0 := by simp [p1]
    have hp11 : p1 1 = v 1 / 12 := by dsimp only [p1]; norm_num
    rw [hp10, hp11]
  have hp2_split : ∑' k : ℕ, p2 k = (c0 / 2) * v 1 + ∑' k : ℕ, p2 (k + 1) := by
    rw [hp2_sum.tsum_eq_zero_add]
    have hp20 : p2 0 = (c0 / 2) * v 1 := by simp [p2]
    rw [hp20]
  have hR_sum : Summable (fun k : ℕ ↦ M * ((2 ^ (k + 2) / ((2 * (k + 2)).factorial : ℝ)) *
      v (k + 2))) := ((summable_nat_add_iff 2).mpr hv_sum).mul_left M
  have he2_sum : Summable (fun k : ℕ ↦ e (k + 2)) := (summable_nat_add_iff 2).mpr he_sum
  have hp12_sum : Summable (fun k : ℕ ↦ p1 (k + 2)) := (summable_nat_add_iff 2).mpr hp1_sum
  have hp21_sum : Summable (fun k : ℕ ↦ p2 (k + 1)) := (summable_nat_add_iff 1).mpr hp2_sum
  have htail_le : (∑' k : ℕ, e (k + 2)) + (∑' k : ℕ, p1 (k + 2)) + ∑' k : ℕ, p2 (k + 1) ≤
      ∑' k : ℕ, M * ((2 ^ (k + 2) / ((2 * (k + 2)).factorial : ℝ)) * v (k + 2)) := by
    rw [← he2_sum.tsum_add hp12_sum, ← (he2_sum.add hp12_sum).tsum_add hp21_sum]
    refine (he2_sum.add hp12_sum |>.add hp21_sum).tsum_le_tsum (fun k ↦ ?_) hR_sum
    have hcoeff := coeff_odd_regroup_le (j := k + 2) (by omega)
    have hp1_eq : p1 (k + 2) = v (k + 2) / (2 * ((2 * (k + 2) + 1).factorial : ℝ)) := by
      dsimp only [p1]; simp
    have hp2_eq : p2 (k + 1) = v (k + 2) / (2 * ((2 * (k + 2) - 1).factorial : ℝ)) := by
      dsimp only [p2]
      have hsub : 2 * (k + 2) - 1 = 2 * (k + 1) + 1 := by omega
      simp [hsub]
    have hcombine : e (k + 2) + p1 (k + 2) + p2 (k + 1) =
        (1 / ((2 * (k + 2)).factorial : ℝ) + 1 / (2 * ((2 * (k + 2) - 1).factorial : ℝ)) +
          1 / (2 * ((2 * (k + 2) + 1).factorial : ℝ))) * v (k + 2) := by
      dsimp only [e]
      rw [hp1_eq, hp2_eq]
      ring
    rw [hcombine]
    have hstep : (1 / ((2 * (k + 2)).factorial : ℝ) + 1 / (2 * ((2 * (k + 2) - 1).factorial : ℝ)) +
          1 / (2 * ((2 * (k + 2) + 1).factorial : ℝ))) * v (k + 2) ≤
        (2 ^ (k + 2) / ((2 * (k + 2)).factorial : ℝ)) * v (k + 2) :=
      mul_le_mul_of_nonneg_right hcoeff (hv_nn _)
    exact hstep.trans (le_mul_of_one_le_left (mul_nonneg (by positivity) (hv_nn _)) hM)
  have hRHS_split : M * ∑' k : ℕ, (2 ^ k / ((2 * k).factorial : ℝ)) * v k =
      M * v 0 + M * v 1 +
        ∑' k : ℕ, M * ((2 ^ (k + 2) / ((2 * (k + 2)).factorial : ℝ)) * v (k + 2)) := by
    rw [hv_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hv_sum).tsum_eq_zero_add,
      mul_add, mul_add, tsum_mul_left]
    have hk0 : (2 ^ 0 / ((2 * 0).factorial : ℝ)) * v 0 = v 0 := by norm_num
    have hk1 : (2 ^ 1 / ((2 * 1).factorial : ℝ)) * v 1 = v 1 := by norm_num
    rw [hk0, hk1]
    ring
  have hv0_le : (1 + c0 / 2) * v 0 ≤ M * v 0 := mul_le_mul_of_nonneg_right h0 (hv_nn 0)
  have hv1_le : (1 / 2 + c0 / 2 + 1 / 12) * v 1 ≤ M * v 1 := mul_le_mul_of_nonneg_right h1 (hv_nn 1)
  linarith [htsum_eq, htsum_even, htsum_odd, he_split, hp1_split, hp2_split, htail_le, hRHS_split,
    hv0_le, hv1_le]

private lemma integrable_pow_of_hasFiniteTheta2Norm {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ) (hY2 : HasFiniteTheta2Norm Y μ) (t : ℝ)
    (n : ℕ) :
    Integrable (fun ω ↦ |t * Y ω| ^ n) μ := by
  have heven : ∀ k : ℕ, Integrable (fun ω ↦ (t * Y ω) ^ (2 * k)) μ := by
    intro k
    rcases k with _ | k
    · simp
    · rw [hasFiniteTheta2Norm_iff] at hY2
      have hcongr : (fun ω ↦ (t * Y ω) ^ (2 * (k + 1))) =
          fun ω ↦ t ^ (2 * (k + 1)) * Y ω ^ (2 * (k + 1)) := funext fun ω ↦ by rw [mul_pow]
      rw [hcongr]
      exact (hY2.1 k).const_mul _
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · refine (heven k).congr (.of_forall fun ω ↦ ?_)
    exact ((even_two_mul k).pow_abs (t * Y ω)).symm
  · refine (((heven k).add (heven (k + 1))).const_mul (1 / 2 : ℝ)).mono'
      (((continuous_abs.comp (continuous_const.mul continuous_id)).pow
        (2 * k + 1)).comp_aestronglyMeasurable hY_meas) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact abs_pow_two_mul_add_one_le (t * Y ω) k

private lemma summable_two_pow_div_factorial_mul_even_pow (a : ℝ) :
    Summable (fun k : ℕ ↦ (2 ^ k / ((2 * k).factorial : ℝ)) * a ^ (2 * k)) := by
  have h2a : Summable (fun k : ℕ ↦ (2 * a) ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (2 * a)).comp_injective fun i j hij ↦ by omega
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity)
    (Even.pow_nonneg (even_two_mul k) a)) (fun k ↦ ?_) h2a
  have hpow : (2 : ℝ) ^ k ≤ 2 ^ (2 * k) :=
    pow_le_pow_right₀ (by norm_num) (by omega : k ≤ 2 * k)
  calc (2 ^ k / ((2 * k).factorial : ℝ)) * a ^ (2 * k)
      ≤ (2 ^ (2 * k) / ((2 * k).factorial : ℝ)) * a ^ (2 * k) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _))
          (Even.pow_nonneg (even_two_mul k) a)
    _ = (2 * a) ^ (2 * k) / ((2 * k).factorial : ℝ) := by rw [mul_pow]; ring

private lemma exp_abs_le_tsum_two_mul_even (a : ℝ) :
    Real.exp |a| ≤ 2 * ∑' k : ℕ, (2 ^ k / ((2 * k).factorial : ℝ)) * a ^ (2 * k) := by
  have hsum_all : Summable (fun n : ℕ ↦ |a| ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial |a|
  have hsum_even : Summable (fun k : ℕ ↦ |a| ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
    hsum_all.comp_injective fun i j hij ↦ by omega
  have hsum_odd : Summable (fun k : ℕ ↦ |a| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) :=
    hsum_all.comp_injective fun i j hij ↦ by omega
  have hexp : Real.exp |a| = ∑' n : ℕ, |a| ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp]
  refine tsum_regroup_even_odd (c0 := 1) (M := 2) zero_le_one (by norm_num)
    (fun k ↦ Even.pow_nonneg (even_two_mul k) a)
    (summable_two_pow_div_factorial_mul_even_pow a) hsum_even hsum_odd ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num)
  · simp
  · intro k
    rw [(even_two_mul (k + 1)).pow_abs a]
  · have h1 := abs_pow_two_mul_add_one_le a 0
    simpa using h1
  · intro k
    have hfac_pos : (0 : ℝ) < ((2 * (k + 1) + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hle := div_le_div_of_nonneg_right (abs_pow_two_mul_add_one_le a (k + 1)) hfac_pos.le
    exact hle.trans_eq (by ring)

private lemma two_pow_div_factorial_mul_integral_even_pow_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY2 : HasFiniteTheta2Norm Y μ) (t : ℝ) (k : ℕ) :
    (2 ^ k / ((2 * k).factorial : ℝ)) * ∫ ω, (t * Y ω) ^ (2 * k) ∂μ ≤
      (t ^ 2 * orliczTheta2Norm Y μ ^ 2) ^ k / (k.factorial : ℝ) := by
  set r := orliczTheta2Norm Y μ
  rcases k with _ | k
  · simp
  · have hmom := integral_pow_two_mul_succ_le_theta2 hY2 k
    have hint_eq : ∫ ω, (t * Y ω) ^ (2 * (k + 1)) ∂μ =
        t ^ (2 * (k + 1)) * ∫ ω, Y ω ^ (2 * (k + 1)) ∂μ := by
      have hcongr : (fun ω ↦ (t * Y ω) ^ (2 * (k + 1))) =
          fun ω ↦ t ^ (2 * (k + 1)) * Y ω ^ (2 * (k + 1)) := funext fun ω ↦ by rw [mul_pow]
      rw [hcongr, integral_const_mul]
    have hfac_ne : ((2 * (k + 1)).factorial : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    have hpow_ne : (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    calc (2 ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) * ∫ ω, (t * Y ω) ^ (2 * (k + 1)) ∂μ
        = (2 ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) *
            (t ^ (2 * (k + 1)) * ∫ ω, Y ω ^ (2 * (k + 1)) ∂μ) := by rw [hint_eq]
      _ ≤ (2 ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) *
            (t ^ (2 * (k + 1)) *
              ((((2 * (k + 1)).factorial : ℝ) / (2 ^ (k + 1) * ((k + 1).factorial : ℝ))) *
                r ^ (2 * (k + 1)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmom (Even.pow_nonneg (even_two_mul _) t))
            (by positivity)
      _ = (t ^ 2 * r ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (k + 1)]
          field_simp [hfac_ne, hpow_ne]

private lemma lintegral_exp_abs_le_of_theta2 {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ) (hY2 : HasFiniteTheta2Norm Y μ) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp |t * Y ω|) ∂μ ≤
      ENNReal.ofReal (2 * Real.exp (t ^ 2 * orliczTheta2Norm Y μ ^ 2)) := by
  set r := orliczTheta2Norm Y μ
  have hsum_target : Summable (fun k : ℕ ↦ (t ^ 2 * r ^ 2) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (t ^ 2 * r ^ 2)
  let g : ℕ → Ω → ℝ := fun k ω ↦ 2 * (2 ^ k / ((2 * k).factorial : ℝ)) * (t * Y ω) ^ (2 * k)
  have hg_nn : ∀ k ω, 0 ≤ g k ω := fun k ω ↦
    mul_nonneg (by positivity) (Even.pow_nonneg (even_two_mul k) _)
  have hg_meas : ∀ k, AEStronglyMeasurable (g k) μ := fun k ↦
    ((continuous_const.mul continuous_id).pow (2 * k) |>.const_mul _).comp_aestronglyMeasurable
      hY_meas
  have hpt_le : ∀ ω, ENNReal.ofReal (Real.exp |t * Y ω|) ≤
      ∑' k : ℕ, ENNReal.ofReal (g k ω) := by
    intro ω
    have hg_sum_ω : Summable (fun k : ℕ ↦ g k ω) :=
      ((summable_two_pow_div_factorial_mul_even_pow (t * Y ω)).mul_left 2).congr
        fun k ↦ by dsimp only [g]; ring
    have hle_ω : Real.exp |t * Y ω| ≤ ∑' k : ℕ, g k ω := by
      refine (exp_abs_le_tsum_two_mul_even (t * Y ω)).trans_eq ?_
      rw [← tsum_mul_left]
      congr 1
      ext k
      dsimp only [g]
      ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nn k ω) hg_sum_ω]
    exact ENNReal.ofReal_le_ofReal hle_ω
  have hlint_sum : ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal (g k ω) ∂μ =
      ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (g k ω) ∂μ :=
    lintegral_tsum fun k ↦ ENNReal.measurable_ofReal.comp_aemeasurable (hg_meas k).aemeasurable
  have hterm_le : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal (g k ω) ∂μ ≤
      ENNReal.ofReal (2 * ((t ^ 2 * r ^ 2) ^ k / (k.factorial : ℝ))) := by
    intro k
    have hg_int : Integrable (g k) μ := by
      have hpow_int : Integrable (fun ω ↦ (t * Y ω) ^ (2 * k)) μ :=
        (integrable_pow_of_hasFiniteTheta2Norm hY_meas hY2 t (2 * k)).congr
          (.of_forall fun ω ↦ (even_two_mul k).pow_abs (t * Y ω))
      exact hpow_int.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall fun ω ↦ hg_nn k ω)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [g]
    rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (two_pow_div_factorial_mul_integral_even_pow_le hY2 t k) zero_le_two
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp |t * Y ω|) ∂μ
      ≤ ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal (g k ω) ∂μ := lintegral_mono hpt_le
    _ = ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (g k ω) ∂μ := hlint_sum
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * ((t ^ 2 * r ^ 2) ^ k / (k.factorial : ℝ))) :=
        tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (∑' k : ℕ, 2 * ((t ^ 2 * r ^ 2) ^ k / (k.factorial : ℝ))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (hsum_target.mul_left 2)).symm
    _ = ENNReal.ofReal (2 * Real.exp (t ^ 2 * r ^ 2)) := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma lintegral_tsum_enorm_pow_div_factorial_ne_top {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (hY2 : HasFiniteTheta2Norm Y μ) (t : ℝ) :
    ∑' n : ℕ, ∫⁻ ω, ‖(t * Y ω) ^ n / (n.factorial : ℝ)‖ₑ ∂μ ≠ ∞ := by
  have hlint_exp_abs := lintegral_exp_abs_le_of_theta2 hY_meas hY2 t
  have heq_norm : ∀ n : ℕ, (∫⁻ ω, ‖(t * Y ω) ^ n / (n.factorial : ℝ)‖ₑ ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (|t * Y ω| ^ n / (n.factorial : ℝ)) ∂μ := by
    intro n
    have hfac_abs : |(n.factorial : ℝ)| = (n.factorial : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_pow, hfac_abs]
  have hpow_meas : ∀ n : ℕ,
      AEMeasurable (fun ω ↦ ENNReal.ofReal (|t * Y ω| ^ n / (n.factorial : ℝ))) μ := fun n ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((continuous_abs.comp (continuous_const.mul continuous_id)).pow n).div_const
        _).comp_aestronglyMeasurable hY_meas).aemeasurable
  simp_rw [heq_norm]
  rw [← lintegral_tsum hpow_meas]
  have hpt_exp : ∀ ω, (∑' n : ℕ, ENNReal.ofReal (|t * Y ω| ^ n / (n.factorial : ℝ))) =
      ENNReal.ofReal (Real.exp |t * Y ω|) := fun ω ↦ by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ div_nonneg (pow_nonneg (abs_nonneg _) n) (Nat.cast_nonneg _))
      (Real.summable_pow_div_factorial |t * Y ω|),
      Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp_rw [hpt_exp]
  exact (hlint_exp_abs.trans_lt ENNReal.ofReal_lt_top).ne

private lemma summable_integral_pow_div_factorial_of_theta2 {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (hY2 : HasFiniteTheta2Norm Y μ) (t : ℝ) :
    Summable (fun n : ℕ ↦ ∫ ω, (t * Y ω) ^ n / (n.factorial : ℝ) ∂μ) := by
  have hsum_enorm := lintegral_tsum_enorm_pow_div_factorial_ne_top hY_meas hY2 t
  have hnorm_le : ∀ n : ℕ,
      ENNReal.ofReal ‖∫ ω, (t * Y ω) ^ n / (n.factorial : ℝ) ∂μ‖ ≤
        ∫⁻ ω, ‖(t * Y ω) ^ n / (n.factorial : ℝ)‖ₑ ∂μ := fun n ↦ by
    rw [Real.norm_eq_abs, ← Real.eNorm_eq_ofReal_abs]
    exact eNorm_integral_le_lintegral_eNorm _
  let g_norm : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal ‖∫ ω, (t * Y ω) ^ n / (n.factorial : ℝ) ∂μ‖
  have hsum_nn : ∑' n : ℕ, (g_norm n : ℝ≥0∞) ≠ ∞ := by
    have hle : ∀ n : ℕ, (g_norm n : ℝ≥0∞) ≤
        ∫⁻ ω, ‖(t * Y ω) ^ n / (n.factorial : ℝ)‖ₑ ∂μ := fun n ↦ by
      dsimp only [g_norm]
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (norm_nonneg _)]
      exact hnorm_le n
    exact ne_top_of_le_ne_top hsum_enorm (tsum_le_tsum hle)
  have hsum_g : Summable g_norm := ENNReal.tsum_coe_ne_top_iff_summable.mp hsum_nn
  have hsum_norm : Summable (fun n : ℕ ↦ ‖∫ ω, (t * Y ω) ^ n / (n.factorial : ℝ) ∂μ‖) := by
    simpa [g_norm, Real.coe_toNNReal _ (norm_nonneg _)] using NNReal.summable_coe.mpr hsum_g
  exact hsum_norm.of_norm

private lemma integral_odd_pow_div_factorial_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ) (hY2 : HasFiniteTheta2Norm Y μ)
    (t : ℝ) (k : ℕ) :
    ∫ ω, (t * Y ω) ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ) ∂μ ≤
      ((∫ ω, (t * Y ω) ^ (2 * (k + 1)) ∂μ) + ∫ ω, (t * Y ω) ^ (2 * (k + 2)) ∂μ) /
        (2 * ((2 * (k + 1) + 1).factorial : ℝ)) := by
  let m := 2 * (k + 1) + 1
  have hm_meas : AEStronglyMeasurable (fun ω ↦ (t * Y ω) ^ m / (m.factorial : ℝ)) μ :=
    (((continuous_const.mul continuous_id).pow m).div_const _).comp_aestronglyMeasurable
      hY_meas
  have hterm_int : Integrable (fun ω ↦ (t * Y ω) ^ m / (m.factorial : ℝ)) μ := by
    have hfac_abs : |(m.factorial : ℝ)| = (m.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    refine ((integrable_pow_of_hasFiniteTheta2Norm hY_meas hY2 t m).div_const
      (m.factorial : ℝ)).mono' hm_meas (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_pow, hfac_abs]
  have hint1 : Integrable (fun ω ↦ (t * Y ω) ^ (2 * (k + 1))) μ :=
    (integrable_pow_of_hasFiniteTheta2Norm hY_meas hY2 t (2 * (k + 1))).congr
      (.of_forall fun ω ↦ (even_two_mul (k + 1)).pow_abs (t * Y ω))
  have hint2 : Integrable (fun ω ↦ (t * Y ω) ^ (2 * (k + 2))) μ :=
    (integrable_pow_of_hasFiniteTheta2Norm hY_meas hY2 t (2 * (k + 2))).congr
      (.of_forall fun ω ↦ (even_two_mul (k + 2)).pow_abs (t * Y ω))
  have hint_sum : Integrable
      (fun ω ↦ (t * Y ω) ^ (2 * (k + 1)) + (t * Y ω) ^ (2 * (k + 2))) μ := hint1.add hint2
  have hpt_odd : ∀ ω, (t * Y ω) ^ m / (m.factorial : ℝ) ≤
      (1 / (2 * (m.factorial : ℝ))) *
        ((t * Y ω) ^ (2 * (k + 1)) + (t * Y ω) ^ (2 * (k + 2))) := fun ω ↦ by
    have h1 := le_abs_self ((t * Y ω) ^ m)
    rw [abs_pow] at h1
    have h2 := h1.trans (abs_pow_two_mul_add_one_le (t * Y ω) (k + 1))
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hdiv := div_le_div_of_nonneg_right h2 hfac_pos.le
    exact hdiv.trans_eq (by ring)
  have hmono := integral_mono hterm_int (hint_sum.const_mul _) hpt_odd
  have hadd := integral_add hint1 hint2
  rw [integral_const_mul, hadd] at hmono
  exact hmono.trans_eq (by ring)

/-- Sub-Gaussian MGF bound for centered random variables with finite $\theta_2$-Orlicz norm
(`arXiv:2210.09398` Proposition 1 `\label{cor:fxcon}` prerequisite): for every $t \in \mathbb{R}$,
$\exp(tY)$ is integrable and $\mathrm{E}[e^{tY}] \le \exp(t^2 \|Y\|_{\theta_2}^2)$. -/
theorem integral_exp_mul_le_exp_sq_theta2Norm {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ) (hY2 : HasFiniteTheta2Norm Y μ)
    (hmean : ∫ ω, Y ω ∂μ = 0) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * Y ω)) μ ∧
      ∫ ω, Real.exp (t * Y ω) ∂μ ≤ Real.exp (t ^ 2 * orliczTheta2Norm Y μ ^ 2) := by
  set r := orliczTheta2Norm Y μ
  have hv_mom : ∀ k : ℕ, (2 ^ k / ((2 * k).factorial : ℝ)) * ∫ ω, (t * Y ω) ^ (2 * k) ∂μ ≤
      (t ^ 2 * r ^ 2) ^ k / (k.factorial : ℝ) :=
    two_pow_div_factorial_mul_integral_even_pow_le hY2 t
  have hsum_target : Summable (fun k : ℕ ↦ (t ^ 2 * r ^ 2) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (t ^ 2 * r ^ 2)
  have hv_sum : Summable
      (fun k : ℕ ↦ (2 ^ k / ((2 * k).factorial : ℝ)) * ∫ ω, (t * Y ω) ^ (2 * k) ∂μ) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity)
      (integral_nonneg fun ω ↦ Even.pow_nonneg (even_two_mul k) (t * Y ω))) hv_mom hsum_target
  have hlint_exp_abs := lintegral_exp_abs_le_of_theta2 hY_meas hY2 t
  have hint_abs : Integrable (fun ω ↦ Real.exp |t * Y ω|) μ := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp |t * Y ω|) μ :=
      (Real.continuous_exp.comp
        (continuous_abs.comp (continuous_const.mul continuous_id))).comp_aestronglyMeasurable
        hY_meas
    exact (lintegral_ofReal_ne_top_iff_integrable hmeas
      (.of_forall fun ω ↦ (Real.exp_pos _).le)).mp
      (hlint_exp_abs.trans_lt ENNReal.ofReal_lt_top).ne
  have hint_exp : Integrable (fun ω ↦ Real.exp (t * Y ω)) μ :=
    hint_abs.mono' (Real.continuous_exp.comp_aestronglyMeasurable (hY_meas.const_mul t))
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (le_abs_self _))
  refine ⟨hint_exp, ?_⟩
  have hsum_enorm := lintegral_tsum_enorm_pow_div_factorial_ne_top hY_meas hY2 t
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (fun ω ↦ (t * Y ω) ^ n / (n.factorial : ℝ)) μ :=
    fun n ↦
      (((continuous_const.mul continuous_id).pow n).div_const _).comp_aestronglyMeasurable
        hY_meas
  have hint_series : ∫ ω, Real.exp (t * Y ω) ∂μ =
      ∑' n : ℕ, ∫ ω, (t * Y ω) ^ n / (n.factorial : ℝ) ∂μ := by
    have hpt : (fun ω ↦ Real.exp (t * Y ω)) =
        fun ω ↦ ∑' n : ℕ, (t * Y ω) ^ n / (n.factorial : ℝ) := funext fun ω ↦ by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hpt]
    exact integral_tsum hf_meas hsum_enorm
  have hsum_int := summable_integral_pow_div_factorial_of_theta2 hY_meas hY2 t
  have hsum_even :
      Summable (fun k : ℕ ↦ ∫ ω, (t * Y ω) ^ (2 * k) / ((2 * k).factorial : ℝ) ∂μ) :=
    hsum_int.comp_injective fun i j hij ↦ by omega
  have hsum_odd :
      Summable (fun k : ℕ ↦ ∫ ω, (t * Y ω) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) ∂μ) :=
    hsum_int.comp_injective fun i j hij ↦ by omega
  have hu0 : ∫ ω, (t * Y ω) ^ 0 / ((0 : ℕ).factorial : ℝ) ∂μ ≤
      ∫ ω, (t * Y ω) ^ (2 * 0) ∂μ := by simp [probReal_univ]
  have hu1 : ∫ ω, (t * Y ω) ^ 1 / ((1 : ℕ).factorial : ℝ) ∂μ ≤ (0 / 2 : ℝ) *
      ((∫ ω, (t * Y ω) ^ (2 * 0) ∂μ) + ∫ ω, (t * Y ω) ^ (2 * 1) ∂μ) := by
    have h1 : ∫ ω, (t * Y ω) ^ 1 / ((1 : ℕ).factorial : ℝ) ∂μ = 0 := by
      have hf1 : (fun ω ↦ (t * Y ω) ^ 1 / ((1 : ℕ).factorial : ℝ)) = fun ω ↦ t * Y ω :=
        funext fun ω ↦ by simp
      rw [hf1, integral_const_mul, hmean, mul_zero]
    rw [h1]
    norm_num
  have hu_even : ∀ k : ℕ, ∫ ω, (t * Y ω) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) ∂μ ≤
      (∫ ω, (t * Y ω) ^ (2 * (k + 1)) ∂μ) / ((2 * (k + 1)).factorial : ℝ) := fun k ↦ by
    rw [integral_div]
  rw [hint_series]
  have hreg := tsum_regroup_even_odd
    (u := fun n ↦ ∫ ω, (t * Y ω) ^ n / (n.factorial : ℝ) ∂μ)
    (v := fun k ↦ ∫ ω, (t * Y ω) ^ (2 * k) ∂μ)
    (c0 := 0) (M := 1) le_rfl le_rfl
    (fun k ↦ integral_nonneg fun ω ↦ Even.pow_nonneg (even_two_mul k) (t * Y ω))
    hv_sum hsum_even hsum_odd hu0 hu_even hu1 (integral_odd_pow_div_factorial_le hY_meas hY2 t)
    (by norm_num) (by norm_num)
  rw [one_mul] at hreg
  refine hreg.trans ?_
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact hv_sum.tsum_le_tsum hv_mom hsum_target

/-- Centered sub-Gaussian classification under finite $\theta_2$-Orlicz norm
(`arXiv:2210.09398` Section 3): $Y \sim \mathrm{subG}(2 \|Y\|_{\theta_2}^2)$. -/
theorem isSubGaussianMGF_of_hasFiniteTheta2Norm {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ) (hY2 : HasFiniteTheta2Norm Y μ)
    (hmean : ∫ ω, Y ω ∂μ = 0) :
    IsSubGaussianMGF Y (2 * orliczTheta2Norm Y μ ^ 2) μ := by
  rw [isSubGaussianMGF_iff]
  refine ⟨by positivity, hmean, ⟨fun t ↦ (integral_exp_mul_le_exp_sq_theta2Norm hY_meas hY2
    hmean t).1, fun t ↦ ?_⟩⟩
  have hbound := (integral_exp_mul_le_exp_sq_theta2Norm hY_meas hY2 hmean t).2
  refine hbound.trans_eq ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  congr 1
  ring

/-- Scaled sub-Gaussian log-moment entropy bound (`arXiv:2210.09398` Proposition 1
`\label{cor:fxcon}` prerequisite via `\label{eq:entropyin}`): if $\mathrm{E}[Y] = 0$ and
$\|Y\|_{\theta_2} < \infty$, then $S(\gamma Y) \le 4 \gamma^2 \|Y\|_{\theta_2}^2$ for all
$\gamma \in \mathbb{R}$. -/
theorem logMomentEntropy_const_mul_le_four_mul_sq_theta2Norm {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y μ)
    (hY2 : HasFiniteTheta2Norm Y μ) (hmean : ∫ ω, Y ω ∂μ = 0) (γ : ℝ) :
    logMomentEntropy (fun ω ↦ γ * Y ω) μ ≤ 4 * γ ^ 2 * orliczTheta2Norm Y μ ^ 2 := by
  have hY_int : Integrable Y μ := by
    have hpow1 : Integrable (fun ω ↦ |Y ω|) μ :=
      (integrable_pow_of_hasFiniteTheta2Norm hY_meas hY2 1 1).congr
        (.of_forall fun ω ↦ by simp)
    exact hpow1.mono' hY_meas (.of_forall fun ω ↦ by simp)
  have hγY_int : Integrable (fun ω ↦ γ * Y ω) μ := hY_int.const_mul γ
  have hγ_mean : ∫ ω, γ * Y ω ∂μ = 0 := by rw [integral_const_mul, hmean, mul_zero]
  have h2γ := integral_exp_mul_le_exp_sq_theta2Norm hY_meas hY2 hmean (2 * γ)
  have hExp2 : Integrable (fun ω ↦ Real.exp (2 * (γ * Y ω))) μ :=
    h2γ.1.congr (.of_forall fun ω ↦ by dsimp only; rw [mul_assoc])
  have hS_le := logMomentEntropy_le_log_mgf_two_mul hγY_int hγ_mean hExp2
  have hpos : 0 < ∫ ω, Real.exp (2 * (γ * Y ω)) ∂μ := integral_exp_pos hExp2
  have hint_eq : ∫ ω, Real.exp (2 * (γ * Y ω)) ∂μ = ∫ ω, Real.exp ((2 * γ) * Y ω) ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [mul_assoc])
  refine hS_le.trans ?_
  rw [hint_eq]
  have hlog_le := Real.log_le_log (by rwa [← hint_eq]) h2γ.2
  refine hlog_le.trans_eq ?_
  rw [Real.log_exp]
  ring

end SubGaussianEntropy

end Papers.arxiv_2210_09398
