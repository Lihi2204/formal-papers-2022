module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Jurečková, Jan Kalina, Jan Večeř,
   "Estimation of Expected Shortfall under Various Experimental Conditions", arXiv:2212.12419
   (v1), https://arxiv.org/abs/2212.12419. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_12419.GaussianApproximation
public import PaperLib.Probability.Distributions.Unimodal.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Tail Bounds, Expected Shortfall Maximizers, and Table 1 (Section 4.1)

This module completes Section 4.1 (`\label{sec:num1}`, `main.tex` lines 306–353) of Jurečková,
Kalina, and Večeř (`arXiv:2212.12419v1`):

* **Quantile tail integrability and Expected Shortfall bounds** (equations (4.10) `\label{35}`
  and (4.13) `\label{6}`):
  - `integrableOn_genInvCdf_approxCdf_gaussianReal_zero` and
    `integrableOn_genInvCdf_upperCdfEnvelope_gaussianReal_zero`.
  - `cvar_upperCdfEnvelope_le_approxCdf_gaussianReal_zero`: lower bound via the upper CDF envelope.
  - `bddAbove_cvar_approxCdfFamily_gaussianReal_zero` and
    `cvar_approxCdf_gaussianReal_zero_le_sSup`: unconditional upper bound without external
    `BddAbove` assumptions.
* **Exact `(Δ, K)` maximizer for high confidence levels and Table 1 correspondence**:
  - `cdf_gaussianReal_zero_one_sqrt_three_lt`,
    `approxCdf_gaussianReal_zero_one_le_of_le_neg_sqrt_three`, and
    `approxCdf_gaussianReal_zero_one_ge_of_ge_sqrt_three`.
  - `cvar_approxCdf_gaussianReal_zero_one_le_of_mem_Ico` and
    `sSup_cvar_approxCdfFamily_gaussianReal_zero_one_eq`.
  - `genInvCdf_approxCdf_gaussianReal_zero_one_one_sub`, `leftTail_cvar_eq_cvar_one_sub`, and
    `sSup_leftTail_cvar_approxCdfFamily_gaussianReal_zero_one_one_twentyfifth`
    (Table 1, `α = 0.04`).
* **Standing-hypothesis non-vacuity and family validity witnesses**:
  - `approxDensityFamily_stdNormal_members_valid` and `stdNormal_satisfies_section4_hypotheses`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open PaperLib.ProbabilityTheory (IsSymmUnimodalPDF)
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2212_12419

section Section4_1

/-! ### Tail bounds, quantile integrability, equation (4.10), and unconditional (4.13) -/

private lemma survival_gaussianReal_zero_le {v : ℝ≥0} (hv : 0 < v) {z : ℝ} (hz : 0 < z) :
    1 - cdf (gaussianReal 0 v) z ≤ ((v : ℝ) / z) * gaussianPDFReal 0 v z := by
  have hsurv : 1 - cdf (gaussianReal 0 v) z = ∫ t in Set.Ioi z, gaussianPDFReal 0 v t := by
    rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 hv.ne' z,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv.ne', sub_zero, zero_sub,
      neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  have hint_f : Integrable (fun t : ℝ ↦ t * gaussianPDFReal 0 v t) := by
    simpa using integrable_pow_mul_gaussianPDFReal_zero hv 1
  have hint_z : ∫ t in Set.Ioi z, t * gaussianPDFReal 0 v t = (v : ℝ) * gaussianPDFReal 0 v z := by
    have ht1 : Tendsto (fun b : ℝ ↦ ∫ t in z..b, t * gaussianPDFReal 0 v t) atTop
        (𝓝 (∫ t in Set.Ioi z, t * gaussianPDFReal 0 v t)) :=
      intervalIntegral_tendsto_integral_Ioi z hint_f.integrableOn tendsto_id
    have hderiv : ∀ t : ℝ, HasDerivAt (fun x ↦ -(v : ℝ) * gaussianPDFReal 0 v x)
        (t * gaussianPDFReal 0 v t) t := fun t ↦
      ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v t).const_mul (-(v : ℝ))).congr_deriv
        (by field_simp [hv.ne']; ring)
    have heq : (fun b : ℝ ↦ ∫ t in z..b, t * gaussianPDFReal 0 v t) =
        fun b ↦ (v : ℝ) * gaussianPDFReal 0 v z - (v : ℝ) * gaussianPDFReal 0 v b := funext fun b ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        hint_f.intervalIntegrable).trans (by ring)
    have h0 : Tendsto (fun b : ℝ ↦ gaussianPDFReal 0 v b) atTop (𝓝 0) := by
      simpa only [pow_zero, one_mul] using
        (tendsto_pow_mul_gaussianPDFReal_zero_cocompact hv 0).mono_left atTop_le_cocompact
    have ht2 : Tendsto (fun b : ℝ ↦ ∫ t in z..b, t * gaussianPDFReal 0 v t) atTop
        (𝓝 ((v : ℝ) * gaussianPDFReal 0 v z)) := by
      rw [heq]; simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (h0.const_mul (v : ℝ))
    exact tendsto_nhds_unique ht1 ht2
  rw [hsurv]
  calc ∫ t in Set.Ioi z, gaussianPDFReal 0 v t
    _ ≤ ∫ t in Set.Ioi z, (1 / z) * (t * gaussianPDFReal 0 v t) := by
      refine setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
        (hint_f.integrableOn.const_mul (1 / z)) measurableSet_Ioi fun t ht ↦ ?_
      have hpdf_nn := gaussianPDFReal_nonneg 0 v t
      calc gaussianPDFReal 0 v t = 1 * gaussianPDFReal 0 v t := (one_mul _).symm
        _ ≤ (t / z) * gaussianPDFReal 0 v t :=
          mul_le_mul_of_nonneg_right ((one_le_div hz).mpr (mem_Ioi.mp ht).le) hpdf_nn
        _ = (1 / z) * (t * gaussianPDFReal 0 v t) := by ring
    _ = (1 / z) * ∫ t in Set.Ioi z, t * gaussianPDFReal 0 v t := integral_const_mul _ _
    _ = ((v : ℝ) / z) * gaussianPDFReal 0 v z := by rw [hint_z]; ring

private lemma exists_uniform_tail_bound_approxCdf {v : ℝ≥0} (hv : 0 < v)
    {Δ K : ℝ} (hΔ0 : 0 ≤ Δ) (hK0 : 0 ≤ K) :
    ∃ A : ℝ, 0 < A ∧ ∀ δ ∈ Set.Icc (0 : ℝ) Δ, ∀ κ ∈ Set.Icc (0 : ℝ) K, ∀ z : ℝ, 1 ≤ z →
      1 - approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ z ≤ A / z ^ 2 := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  set C₀ : ℝ := (Real.sqrt (2 * π * (v : ℝ)))⁻¹
  have hpdf_k : ∀ k : ℕ, ∀ z : ℝ, 1 ≤ z → z ^ k * gaussianPDFReal 0 v z ≤
      C₀ * (↑(Nat.factorial (k + 1)) * (2 * (v : ℝ)) ^ (k + 1)) / z ^ 2 := fun k z hz ↦ by
    set t : ℝ := z ^ 2 / (2 * (v : ℝ))
    have ht_pos : 0 < t := by positivity
    have hpow := Real.pow_div_factorial_le_exp _ ht_pos.le (k + 1)
    have hfac : (0 : ℝ) < Nat.factorial (k + 1) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [div_le_iff₀ hfac] at hpow
    have h1 : t ^ (k + 1) * Real.exp (-t) ≤ Nat.factorial (k + 1) := calc
      t ^ (k + 1) * Real.exp (-t) ≤ (Real.exp t * Nat.factorial (k + 1)) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Nat.factorial (k + 1) := by
        rw [mul_comm (Real.exp t), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          mul_one]
    have hmul : z ^ (2 * (k + 1)) * Real.exp (-t) ≤
        (Nat.factorial (k + 1) : ℝ) * (2 * (v : ℝ)) ^ (k + 1) := by
      rw [show z ^ (2 * (k + 1)) = (2 * (v : ℝ)) ^ (k + 1) * t ^ (k + 1) from by
        dsimp [t]; rw [div_pow, pow_mul]; field_simp [hv_pos.ne']]
      calc ((2 * (v : ℝ)) ^ (k + 1) * t ^ (k + 1)) * Real.exp (-t) =
            (2 * (v : ℝ)) ^ (k + 1) * (t ^ (k + 1) * Real.exp (-t)) := by ring
        _ ≤ (2 * (v : ℝ)) ^ (k + 1) * Nat.factorial (k + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Nat.factorial (k + 1) : ℝ) * (2 * (v : ℝ)) ^ (k + 1) := by ring
    have hexp_inv : z ^ k * Real.exp (-t) ≤
        (Nat.factorial (k + 1) : ℝ) * (2 * (v : ℝ)) ^ (k + 1) / z ^ 2 := calc
      z ^ k * Real.exp (-t) ≤ z ^ (2 * k) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (by omega)) (Real.exp_pos _).le
      _ = (z ^ (2 * (k + 1)) * Real.exp (-t)) / z ^ 2 := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; field_simp [(by positivity : z ≠ 0)]
      _ ≤ (Nat.factorial (k + 1) : ℝ) * (2 * (v : ℝ)) ^ (k + 1) / z ^ 2 :=
        div_le_div_of_nonneg_right hmul (sq_nonneg z)
    rw [ProbabilityTheory.gaussianPDFReal_def]; dsimp only; rw [sub_zero, neg_div]
    calc z ^ k * (C₀ * Real.exp (-t)) = C₀ * (z ^ k * Real.exp (-t)) := by ring
      _ ≤ C₀ * (↑(Nat.factorial (k + 1)) * (2 * (v : ℝ)) ^ (k + 1) / z ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ = C₀ * (↑(Nat.factorial (k + 1)) * (2 * (v : ℝ)) ^ (k + 1)) / z ^ 2 := by ring
  set B₀ : ℝ := C₀ * (↑(Nat.factorial 1) * (2 * (v : ℝ)) ^ 1)
  set B₁ : ℝ := C₀ * (↑(Nat.factorial 2) * (2 * (v : ℝ)) ^ 2)
  set B₃ : ℝ := C₀ * (↑(Nat.factorial 4) * (2 * (v : ℝ)) ^ 4)
  set A : ℝ := (v : ℝ) * B₀ + (Δ / (2 * (v : ℝ))) * B₁ +
    K * (Δ ^ 2 / (24 * (v : ℝ) ^ 3)) * (3 * (v : ℝ) * B₁ + B₃)
  refine ⟨A, by positivity, fun δ hδ κ hκ z hz ↦ ?_⟩
  have hδ0' : 0 ≤ δ := hδ.1
  have hκ0' : 0 ≤ κ := hκ.1
  have hpdf_0 : gaussianPDFReal 0 v z ≤ B₀ / z ^ 2 := by simpa [B₀] using hpdf_k 0 z hz
  have hpdf_1 : z * gaussianPDFReal 0 v z ≤ B₁ / z ^ 2 := by simpa [B₁] using hpdf_k 1 z hz
  have hpdf_3 : z ^ 3 * gaussianPDFReal 0 v z ≤ B₃ / z ^ 2 := hpdf_k 3 z hz
  have h_inv_z : 1 - cdf (gaussianReal 0 v) z ≤ ((v : ℝ) * B₀) / z ^ 2 := calc
    1 - cdf (gaussianReal 0 v) z ≤ ((v : ℝ) / z) * gaussianPDFReal 0 v z :=
      survival_gaussianReal_zero_le hv (by linarith)
    _ ≤ (v : ℝ) * gaussianPDFReal 0 v z :=
      mul_le_mul_of_nonneg_right (div_le_self hv_pos.le hz) (gaussianPDFReal_nonneg 0 v z)
    _ ≤ (v : ℝ) * (B₀ / z ^ 2) := mul_le_mul_of_nonneg_left hpdf_0 hv_pos.le
    _ = ((v : ℝ) * B₀) / z ^ 2 := by ring
  rw [approxCdf_gaussianReal_zero]
  have hpdf_nn := gaussianPDFReal_nonneg 0 v z
  have hterm1 : -(δ / 2 * ((-z / (v : ℝ)) * gaussianPDFReal 0 v z)) ≤
      (Δ / (2 * (v : ℝ))) * (B₁ / z ^ 2) := by
    rw [show -(δ / 2 * ((-z / (v : ℝ)) * gaussianPDFReal 0 v z)) =
        (δ / (2 * (v : ℝ))) * (z * gaussianPDFReal 0 v z) by ring]
    exact mul_le_mul (div_le_div_of_nonneg_right hδ.2 (by positivity)) hpdf_1
      (by positivity) (by positivity)
  have hterm3 : -(κ * (δ ^ 2 / 24) *
      (((3 * z * (v : ℝ) - z ^ 3) / (v : ℝ) ^ 3) * gaussianPDFReal 0 v z)) ≤
      K * (Δ ^ 2 / (24 * (v : ℝ) ^ 3)) * ((3 * (v : ℝ) * B₁ + B₃) / z ^ 2) := by
    have hκδ : κ * (δ ^ 2 / (24 * (v : ℝ) ^ 3)) ≤ K * (Δ ^ 2 / (24 * (v : ℝ) ^ 3)) :=
      mul_le_mul hκ.2 (div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ0' hδ.2 2) (by positivity))
        (by positivity) hK0
    have hpoly_le : (z ^ 3 - 3 * z * (v : ℝ)) * gaussianPDFReal 0 v z ≤
        (3 * (v : ℝ) * B₁ + B₃) / z ^ 2 := calc
      (z ^ 3 - 3 * z * (v : ℝ)) * gaussianPDFReal 0 v z ≤
          (z ^ 3 + 3 * (v : ℝ) * z) * gaussianPDFReal 0 v z :=
        mul_le_mul_of_nonneg_right (by linarith [mul_pos hv_pos (by linarith : 0 < z)]) hpdf_nn
      _ = 3 * (v : ℝ) * (z * gaussianPDFReal 0 v z) + z ^ 3 * gaussianPDFReal 0 v z := by ring
      _ ≤ 3 * (v : ℝ) * (B₁ / z ^ 2) + B₃ / z ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hpdf_1 (by positivity)) hpdf_3
      _ = (3 * (v : ℝ) * B₁ + B₃) / z ^ 2 := by ring
    rw [show -(κ * (δ ^ 2 / 24) *
        (((3 * z * (v : ℝ) - z ^ 3) / (v : ℝ) ^ 3) * gaussianPDFReal 0 v z)) =
        (κ * (δ ^ 2 / (24 * (v : ℝ) ^ 3))) * ((z ^ 3 - 3 * z * (v : ℝ)) * gaussianPDFReal 0 v z)
      by ring]
    by_cases hneg : 0 ≤ (z ^ 3 - 3 * z * (v : ℝ)) * gaussianPDFReal 0 v z
    · exact mul_le_mul hκδ hpoly_le hneg (by positivity)
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (le_of_not_ge hneg)).trans (by positivity)
  calc _ = (1 - cdf (gaussianReal 0 v) z) + (-(δ / 2 * ((-z / (v : ℝ)) * gaussianPDFReal 0 v z))) +
          (-(κ * (δ ^ 2 / 24) *
            (((3 * z * (v : ℝ) - z ^ 3) / (v : ℝ) ^ 3) * gaussianPDFReal 0 v z))) := by ring
    _ ≤ ((v : ℝ) * B₀) / z ^ 2 + (Δ / (2 * (v : ℝ))) * (B₁ / z ^ 2) +
          K * (Δ ^ 2 / (24 * (v : ℝ) ^ 3)) * ((3 * (v : ℝ) * B₁ + B₃) / z ^ 2) :=
        add_le_add (add_le_add h_inv_z hterm1) hterm3
    _ = A / z ^ 2 := by dsimp [A]; ring

private lemma integrableOn_Ioo_inv_sqrt_one_sub {α : ℝ} (hα : α ≤ 1) :
    IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (-1 / 2 : ℝ)) (Set.Ioo α 1) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hα]
  have hr : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) volume (1 - 1) (1 - α) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  convert (hr.comp_sub_left 1).symm using 2 <;> ring

private lemma integrableOn_genInvCdf_of_isCdf_of_tail_le {F : ℝ → ℝ} (hF : IsCdf F)
    {A : ℝ} (hA : 0 < A) (htail : ∀ z : ℝ, 1 ≤ z → 1 - F z ≤ A / z ^ 2)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (genInvCdf F) (Set.Ioo α 1) ∧
    (∀ u ∈ Set.Ioo α 1, genInvCdf F u ≤ max 1 (√A * (1 - u) ^ (-1 / 2 : ℝ))) := by
  have hub : ∀ u ∈ Set.Ioo α 1, genInvCdf F u ≤ max 1 (√A * (1 - u) ^ (-1 / 2 : ℝ)) := fun u hu ↦ by
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    set z : ℝ := max 1 (√A * (1 - u) ^ (-1 / 2 : ℝ))
    have hz_ge : √A / √(1 - u) ≤ z := by
      refine le_trans ?_ (le_max_right _ _)
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg h1u.le, ← Real.sqrt_eq_rpow,
        ← div_eq_mul_inv]
    have hz_sq : A / (1 - u) ≤ z ^ 2 := by
      have hsq : (√A / √(1 - u)) ^ 2 = A / (1 - u) := by
        rw [div_pow, Real.sq_sqrt hA.le, Real.sq_sqrt h1u.le]
      exact hsq ▸ pow_le_pow_left₀ (by positivity) hz_ge 2
    have hAz : A / z ^ 2 ≤ 1 - u := by
      rw [div_le_iff₀ (by positivity : 0 < z ^ 2)]
      have := mul_le_mul_of_nonneg_left hz_sq h1u.le
      rw [mul_div_cancel₀ A h1u.ne'] at this; linarith
    exact hF.genInvCdf_le_of_le (hα.1.trans hu.1) (by linarith [htail z (le_max_left _ _)])
  have hmeas : AEStronglyMeasurable (genInvCdf F) (volume.restrict (Set.Ioo α 1)) := by
    have h1 : Measurable hF.toStieltjesFunction.measure.quantile :=
      Measure.measurable_quantile hF.toStieltjesFunction.measure
    exact (show Measurable (genInvCdf F) from by simpa only [funext hF.quantile_measure] using h1
      ).aestronglyMeasurable.restrict
  have hdom : IntegrableOn (fun u : ℝ ↦ |genInvCdf F α| + 1 + √A * (1 - u) ^ (-1 / 2 : ℝ))
      (Set.Ioo α 1) := (integrableOn_const (hs := measure_Ioo_lt_top.ne)).add
    ((integrableOn_Ioo_inv_sqrt_one_sub hα.2.le).const_mul (√A))
  refine ⟨hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_), hub⟩
  have hnn : 0 ≤ √A * (1 - u) ^ (-1 / 2 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
  have hlb := hF.genInvCdf_mono hα.1 hu.1.le hu.2
  have hub_u := hub u hu
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨by linarith [neg_abs_le (genInvCdf F α)], ?_⟩
  calc genInvCdf F u ≤ max 1 (√A * (1 - u) ^ (-1 / 2 : ℝ)) := hub_u
    _ ≤ 1 + √A * (1 - u) ^ (-1 / 2 : ℝ) := max_le (by linarith) (by linarith)
    _ ≤ |genInvCdf F α| + 1 + √A * (1 - u) ^ (-1 / 2 : ℝ) := by
      linarith [abs_nonneg (genInvCdf F α)]

/-- Integrability of the upper tail quantile function `genInvCdf (approxCdf ... δ κ)` on
`Set.Ioo α 1` for every `α ∈ (0, 1)`. -/
theorem integrableOn_genInvCdf_approxCdf_gaussianReal_zero {v : ℝ≥0} (hv : 0 < v)
    {δ κ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2 * (v : ℝ)) (hκ0 : 0 ≤ κ) (hκδ : κ * δ ≤ 2 * (v : ℝ))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (genInvCdf (approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ))
      (Set.Ioo α 1) := by
  obtain ⟨A, hA, htail⟩ := exists_uniform_tail_bound_approxCdf hv hδ0 hκ0
  exact (integrableOn_genInvCdf_of_isCdf_of_tail_le
    (isCdf_approxCdf_gaussianReal_zero hv hδ0 hδ hκ0 hκδ) hA
    (htail δ ⟨hδ0, le_rfl⟩ κ ⟨hκ0, le_rfl⟩) hα).1

/-- Integrability of the upper tail quantile function of `upperCdfEnvelope (approxCdfFamily ...)`
on `Set.Ioo α 1` for every `α ∈ (0, 1)`. -/
theorem integrableOn_genInvCdf_upperCdfEnvelope_gaussianReal_zero {v : ℝ≥0} (hv : 0 < v)
    {Δ K : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < 2 * (v : ℝ)) (hK : 1 ≤ K) (hKΔ : K * Δ ≤ 2 * (v : ℝ))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (genInvCdf (upperCdfEnvelope
      (approxCdfFamily (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) Δ K)))
      (Set.Ioo α 1) := by
  set 𝓗 := approxCdfFamily (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) Δ K
  have hW := isCdf_upperCdfEnvelope_approxCdfFamily_gaussianReal_zero hv hΔ0 hΔ hK hKΔ
  obtain ⟨A, hA, htail⟩ := exists_uniform_tail_bound_approxCdf hv hΔ0 (zero_le_one.trans hK)
  have hF₀_mem : (cdf (gaussianReal 0 v) : ℝ → ℝ) ∈ 𝓗 := mem_approxCdfFamily_iff.mpr
    ⟨0, ⟨le_rfl, hΔ0⟩, 1, ⟨le_rfl, hK⟩, (funext (approxCdf_zero_left _ _ 1)).symm⟩
  have hbdd : ∀ x : ℝ, BddAbove ((fun G : ℝ → ℝ ↦ G x) '' 𝓗) := fun x ↦ ⟨1, by
    rintro _ ⟨G, hG, rfl⟩
    rw [mem_approxCdfFamily_iff] at hG; rcases hG with ⟨δ, hδ, κ, hκ, rfl⟩
    exact (isCdf_approxCdf_gaussianReal_zero hv hδ.1 (hδ.2.trans_lt hΔ) (zero_le_one.trans hκ.1)
      ((mul_le_mul hκ.2 hδ.2 hδ.1 (zero_le_one.trans hK)).trans hKΔ)).le_one x⟩
  refine (integrableOn_genInvCdf_of_isCdf_of_tail_le hW hA (fun z hz ↦ ?_) hα).1
  have h1 := htail 0 ⟨le_rfl, hΔ0⟩ 1 ⟨zero_le_one, hK⟩ z hz
  rw [approxCdf_zero_left] at h1
  linarith [le_upperCdfEnvelope hF₀_mem (hbdd z)]

/-- **Equation (4.10) on `approxCdfFamily`**: for every `F ∈ approxCdfFamily ...`,
`CVaR_α(upperCdfEnvelope) ≤ CVaR_α(F)`. -/
theorem cvar_upperCdfEnvelope_le_approxCdf_gaussianReal_zero {v : ℝ≥0} (hv : 0 < v)
    {Δ K : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < 2 * (v : ℝ)) (hK : 1 ≤ K) (hKΔ : K * Δ ≤ 2 * (v : ℝ))
    {F : ℝ → ℝ} (hF : F ∈ approxCdfFamily (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) Δ K)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - α)⁻¹ * (∫ u in Set.Ioo α 1, genInvCdf (upperCdfEnvelope
        (approxCdfFamily (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) Δ K)) u) ≤
      (1 - α)⁻¹ * ∫ u in Set.Ioo α 1, genInvCdf F u := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hF_mem := hF
  rw [mem_approxCdfFamily_iff] at hF_mem; rcases hF_mem with ⟨δ, hδ, κ, hκ, rfl⟩
  have hF_cdf := isCdf_approxCdf_gaussianReal_zero hv hδ.1 (hδ.2.trans_lt hΔ)
    (zero_le_one.trans hκ.1) ((mul_le_mul hκ.2 hδ.2 hδ.1 hK0).trans hKΔ)
  have hbdd : ∀ x : ℝ, BddAbove ((fun G : ℝ → ℝ ↦ G x) ''
      approxCdfFamily (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) Δ K) := fun x ↦ ⟨1, by
    rintro _ ⟨G, hG, rfl⟩
    rw [mem_approxCdfFamily_iff] at hG; rcases hG with ⟨δ', hδ', κ', hκ', rfl⟩
    exact (isCdf_approxCdf_gaussianReal_zero hv hδ'.1 (hδ'.2.trans_lt hΔ)
      (zero_le_one.trans hκ'.1) ((mul_le_mul hκ'.2 hδ'.2 hδ'.1 hK0).trans hKΔ)).le_one x⟩
  exact cvar_le_of_cdf_le hF_cdf
    (isCdf_upperCdfEnvelope_approxCdfFamily_gaussianReal_zero hv hΔ0 hΔ hK hKΔ)
    (fun x ↦ le_upperCdfEnvelope hF (hbdd x)) hα
    (integrableOn_genInvCdf_upperCdfEnvelope_gaussianReal_zero hv hΔ0 hΔ hK hKΔ hα)
    (integrableOn_genInvCdf_approxCdf_gaussianReal_zero hv hδ.1 (hδ.2.trans_lt hΔ)
      (zero_le_one.trans hκ.1) ((mul_le_mul hκ.2 hδ.2 hδ.1 hK0).trans hKΔ) hα)

/-- Unconditional upper boundedness (`BddAbove`) of the `CVaR_α` values over
`approxCdfFamily (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) Δ K`. -/
theorem bddAbove_cvar_approxCdfFamily_gaussianReal_zero {v : ℝ≥0} (hv : 0 < v)
    {Δ K : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < 2 * (v : ℝ)) (hK : 1 ≤ K) (hKΔ : K * Δ ≤ 2 * (v : ℝ))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    BddAbove ((fun F : ℝ → ℝ ↦ (1 - α)⁻¹ * ∫ u in Set.Ioo α 1, genInvCdf F u) ''
      approxCdfFamily (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) Δ K) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨A, hA, htail⟩ := exists_uniform_tail_bound_approxCdf hv hΔ0 hK0
  have hint_dom : IntegrableOn (fun u : ℝ ↦ 1 + √A * (1 - u) ^ (-1 / 2 : ℝ)) (Set.Ioo α 1) :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).add
      ((integrableOn_Ioo_inv_sqrt_one_sub hα.2.le).const_mul (√A))
  refine ⟨(1 - α)⁻¹ * ∫ u in Set.Ioo α 1, (1 + √A * (1 - u) ^ (-1 / 2 : ℝ)), ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  rw [mem_approxCdfFamily_iff] at hF; rcases hF with ⟨δ, hδ, κ, hκ, rfl⟩
  have hF_cdf := isCdf_approxCdf_gaussianReal_zero hv hδ.1 (hδ.2.trans_lt hΔ)
    (zero_le_one.trans hκ.1) ((mul_le_mul hκ.2 hδ.2 hδ.1 hK0).trans hKΔ)
  obtain ⟨hintF, hub⟩ := integrableOn_genInvCdf_of_isCdf_of_tail_le hF_cdf hA
    (htail δ hδ κ ⟨zero_le_one.trans hκ.1, hκ.2⟩) hα
  refine mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hintF hint_dom measurableSet_Ioo fun u hu ↦ ?_)
    (inv_nonneg.mpr (sub_nonneg.mpr hα.2.le))
  have hnn : 0 ≤ √A * (1 - u) ^ (-1 / 2 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
  exact (hub u hu).trans (max_le (by linarith) (by linarith))

/-- **Equation (4.13)**: unconditional CVaR upper bound over `approxCdfFamily`
(requiring no external `BddAbove` hypothesis). -/
theorem cvar_approxCdf_gaussianReal_zero_le_sSup {v : ℝ≥0} (hv : 0 < v)
    {Δ K : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < 2 * (v : ℝ)) (hK : 1 ≤ K) (hKΔ : K * Δ ≤ 2 * (v : ℝ))
    {δ κ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) Δ) (hκ : κ ∈ Set.Icc (1 : ℝ) K)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - α)⁻¹ * ∫ u in Set.Ioo α 1,
        genInvCdf (approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ) u ≤
      sSup ((fun F : ℝ → ℝ ↦ (1 - α)⁻¹ * ∫ u in Set.Ioo α 1, genInvCdf F u) ''
        approxCdfFamily (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) Δ K) :=
  le_csSup (bddAbove_cvar_approxCdfFamily_gaussianReal_zero hv hΔ0 hΔ hK hKΔ hα)
    ⟨_, mem_approxCdfFamily_iff.mpr ⟨δ, hδ, κ, hκ, rfl⟩, rfl⟩

/-! ### Exact `(Δ, K)` maximizer for high confidence levels and Table 1 correspondence -/

private noncomputable def altExpSum (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (-u) ^ j / (j.factorial : ℝ)

private lemma hasDerivAt_altExpSum :
    ∀ k : ℕ, ∀ u : ℝ, HasDerivAt (altExpSum (k + 1)) (-altExpSum k u) u
  | 0, u => by
    have heq : altExpSum 1 = fun _ ↦ (1 : ℝ) := funext fun t ↦ by simp [altExpSum]
    rw [heq]; simpa [altExpSum] using hasDerivAt_const u (1 : ℝ)
  | k + 1, u => by
    have heq : altExpSum (k + 2) = fun t : ℝ ↦
        altExpSum (k + 1) t + ((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * t ^ (k + 1) := by
      ext t; rw [altExpSum, Finset.sum_range_succ]; congr 1
      rw [neg_eq_neg_one_mul, mul_pow]; ring
    have hterm : HasDerivAt
        (fun t : ℝ ↦ ((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * t ^ (k + 1))
        (-((-u) ^ k / (k.factorial : ℝ))) u := by
      have hd := (hasDerivAt_pow (k + 1) u).const_mul
        ((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))
      simp only [Nat.add_sub_cancel] at hd
      refine hd.congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ,
        neg_eq_neg_one_mul, mul_pow]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1, hfac]; ring
    rw [heq]; refine ((hasDerivAt_altExpSum k u).add hterm).congr_deriv ?_
    simp only [altExpSum, Finset.sum_range_succ]; ring

private lemma nonneg_of_hasDerivAt_Ici {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt g (g' t) t) (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g' t) :
    ∀ u : ℝ, 0 ≤ u → 0 ≤ g u := fun u hu ↦ by
  have hm : MonotoneOn g (Set.Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn
    (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t ht ↦ hnn t (interior_subset ht))
  linarith [hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hu hu]

private lemma altExpSum_bounds :
    ∀ n : ℕ, (Even n → ∀ u : ℝ, 0 ≤ u → altExpSum n u ≤ Real.exp (-u)) ∧
      (Odd n → ∀ u : ℝ, 0 ≤ u → Real.exp (-u) ≤ altExpSum n u)
  | 0 => ⟨fun _ u _ ↦ by simp [altExpSum, (Real.exp_pos _).le], fun h ↦ absurd h (by decide)⟩
  | n + 1 => by
    have h0 : altExpSum (n + 1) 0 = 1 := by rw [altExpSum, Finset.sum_range_succ']; simp
    refine ⟨fun heven u hu ↦ ?_, fun hodd u hu ↦ ?_⟩
    · have h : 0 ≤ Real.exp (-u) - altExpSum (n + 1) u := nonneg_of_hasDerivAt_Ici
        (g := fun t ↦ Real.exp (-t) - altExpSum (n + 1) t) (by simp [h0])
        (fun t ↦ (((hasDerivAt_neg t).exp).sub (hasDerivAt_altExpSum n t)).congr_deriv (by ring))
        (fun t ht ↦ sub_nonneg.mpr
          ((altExpSum_bounds n).2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)) t ht))
        u hu
      linarith
    · have h : 0 ≤ altExpSum (n + 1) u - Real.exp (-u) := nonneg_of_hasDerivAt_Ici
        (g := fun t ↦ altExpSum (n + 1) t - Real.exp (-t)) (by simp [h0])
        (fun t ↦ ((hasDerivAt_altExpSum n t).sub ((hasDerivAt_neg t).exp)).congr_deriv (by ring))
        (fun t ht ↦ sub_nonneg.mpr
          ((altExpSum_bounds n).1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)) t ht))
        u hu
      linarith

private lemma continuous_altExpSum (k : ℕ) :
    Continuous (fun t : ℝ ↦ altExpSum k (t ^ 2)) := by
  induction k with
  | zero => simpa [altExpSum] using continuous_const
  | succ k ih =>
    have heq : (fun t : ℝ ↦ altExpSum (k + 1) (t ^ 2)) =
        fun t ↦ altExpSum k (t ^ 2) + (-(t ^ 2)) ^ k / (k.factorial : ℝ) := by
      ext t; simp [altExpSum, Finset.sum_range_succ]
    rw [heq]; exact ih.add (((continuous_pow 2).neg.pow k).div_const _)

private lemma integral_altExpSum_sq (b : ℝ) : ∀ k : ℕ,
    ∫ t in (0 : ℝ)..b, altExpSum k (t ^ 2) =
      ∑ j ∈ Finset.range k,
        ((-1 : ℝ) ^ j / (j.factorial : ℝ)) * (b ^ (2 * j + 1) / (2 * j + 1))
  | 0 => by simp [altExpSum]
  | k + 1 => by
    have heq : (fun t : ℝ ↦ altExpSum (k + 1) (t ^ 2)) = fun t ↦
        altExpSum k (t ^ 2) + ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * t ^ (2 * k) := by
      ext t; change ∑ j ∈ Finset.range (k + 1), (-(t ^ 2)) ^ j / ↑j.factorial = _
      rw [Finset.sum_range_succ]
      change altExpSum k (t ^ 2) + (-(t ^ 2)) ^ k / ↑k.factorial = _
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]; ring
    rw [heq, intervalIntegral.integral_add ((continuous_altExpSum k).intervalIntegrable 0 b)
      (((continuous_pow (2 * k)).const_mul _).intervalIntegrable 0 b),
      integral_altExpSum_sq b k, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero (2 * k)), sub_zero, Finset.sum_range_succ]
    push_cast; ring

/-- Numerical bound for the standard normal CDF at `√3`: `cdf (gaussianReal 0 1) (√3) < 24 / 25`. -/
theorem cdf_gaussianReal_zero_one_sqrt_three_lt :
    (cdf (gaussianReal 0 1) (√3) : ℝ) < 24 / 25 := by
  have hsqrt_le : √3 / √2 ≤ 49 / 40 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) ?_
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hint_exp : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume 0 (49 / 40) :=
    (Real.continuous_exp.comp
      (continuous_neg.comp (continuous_pow 2))).continuousOn.intervalIntegrable
  have hmono_int : ∫ t in (0 : ℝ)..(√3 / √2), Real.exp (-t ^ 2) ≤
      ∫ t in (0 : ℝ)..(49 / 40), Real.exp (-t ^ 2) :=
    intervalIntegral.integral_mono_interval le_rfl (by positivity) hsqrt_le
      (ae_of_all _ fun t ↦ (Real.exp_pos _).le) hint_exp
  have hmono_alt : ∫ t in (0 : ℝ)..(49 / 40), Real.exp (-t ^ 2) ≤
      ∫ t in (0 : ℝ)..(49 / 40), altExpSum 7 (t ^ 2) :=
    intervalIntegral.integral_mono_on (by norm_num) hint_exp
      ((continuous_altExpSum 7).intervalIntegrable 0 (49 / 40))
      fun t _ ↦ (altExpSum_bounds 7).2 (by decide) (t ^ 2) (sq_nonneg t)
  have halt_val : ∫ t in (0 : ℝ)..(49 / 40), altExpSum 7 (t ^ 2) ≤ 813 / 1000 := by
    rw [integral_altExpSum_sq]; norm_num [Finset.sum_range_succ]
  have hpi : (813 / 460 : ℝ) < √π :=
    Real.lt_sqrt_of_sq_lt ((by norm_num : (813 / 460 : ℝ) ^ 2 < 3.1415).trans Real.pi_gt_d4)
  have herf : TauCeti.Real.erf (√3 / √2) < 23 / 25 := by
    rw [TauCeti.Real.erf_def]
    calc (2 / √π) * ∫ t in (0 : ℝ)..(√3 / √2), Real.exp (-t ^ 2) ≤ (2 / √π) * (813 / 1000) :=
          mul_le_mul_of_nonneg_left (hmono_int.trans (hmono_alt.trans halt_val)) (by positivity)
      _ < (2 / (813 / 460)) * (813 / 1000) :=
          mul_lt_mul_of_pos_right (div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi)
            (by norm_num)
      _ = 23 / 25 := by norm_num
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one]; linarith

/-- Pointwise dominance on `(-∞, -√3]`: `approxCdf ... δ κ z ≤ approxCdf ... Δ K z` for all
`0 ≤ δ ≤ Δ`, `0 ≤ κ ≤ K`, and `z ≤ -√3`. -/
theorem approxCdf_gaussianReal_zero_one_le_of_le_neg_sqrt_three
    {δ κ Δ K : ℝ} (hδ0 : 0 ≤ δ) (hδΔ : δ ≤ Δ) (hκ0 : 0 ≤ κ) (hκK : κ ≤ K)
    {z : ℝ} (hz : z ≤ -√3) :
    approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) δ κ z ≤
      approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ K z := by
  have hz' : √3 ≤ -z := by linarith
  have hge : approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ K (-z) ≤
      approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) δ κ (-z) := by
    rw [approxCdf_gaussianReal_zero_one, approxCdf_gaussianReal_zero_one]
    have hψ := gaussianPDFReal_nonneg 0 1 (-z)
    have h0 : 0 ≤ -z := (Real.sqrt_nonneg 3).trans hz'
    have hsq : 3 ≤ (-z) ^ 2 := by
      simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using
        pow_le_pow_left₀ (Real.sqrt_nonneg 3) hz' 2
    have hκδ : κ * (δ ^ 2 / 24) ≤ K * (Δ ^ 2 / 24) :=
      mul_le_mul hκK (div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ0 hδΔ 2) (by norm_num))
        (by positivity) (hκ0.trans hκK)
    have h1 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hδΔ (by norm_num : (0 : ℝ) ≤ 2)) (mul_nonneg h0 hψ)
    have h2 := mul_le_mul_of_nonneg_right hκδ
      (mul_nonneg (by nlinarith : 0 ≤ (-z) ^ 3 - 3 * (-z)) hψ)
    linarith
  rw [approxCdf_gaussianReal_zero_neg one_pos, approxCdf_gaussianReal_zero_neg one_pos] at hge
  linarith

/-- Pointwise dominance on `[√3, ∞)`: `approxCdf ... Δ K z ≤ approxCdf ... δ κ z` for all
`0 ≤ δ ≤ Δ`, `0 ≤ κ ≤ K`, and `√3 ≤ z`. -/
theorem approxCdf_gaussianReal_zero_one_ge_of_ge_sqrt_three
    {δ κ Δ K : ℝ} (hδ0 : 0 ≤ δ) (hδΔ : δ ≤ Δ) (hκ0 : 0 ≤ κ) (hκK : κ ≤ K)
    {z : ℝ} (hz : √3 ≤ z) :
    approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ K z ≤
      approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) δ κ z := by
  have hle := approxCdf_gaussianReal_zero_one_le_of_le_neg_sqrt_three hδ0 hδΔ hκ0 hκK
    (z := -z) (by linarith)
  rw [approxCdf_gaussianReal_zero_neg one_pos, approxCdf_gaussianReal_zero_neg one_pos] at hle
  linarith

/-- **Exact `(Δ, K)` maximizer for `CVaR_α` at high confidence levels**: whenever `0 ≤ Δ < 2`,
`1 ≤ K`, `K * Δ ≤ 2`, and `α ∈ [24 / 25, 1)`, the parameter pair `(Δ, K)` maximizes
`(1 - α)⁻¹ ∫_α^1 F_{δ,κ}^{-1}(u) du` over all `0 ≤ δ ≤ Δ` and `0 ≤ κ ≤ K`. -/
theorem cvar_approxCdf_gaussianReal_zero_one_le_of_mem_Ico
    {Δ K δ κ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < 2) (hK : 1 ≤ K) (hKΔ : K * Δ ≤ 2)
    (hδ0 : 0 ≤ δ) (hδΔ : δ ≤ Δ) (hκ0 : 0 ≤ κ) (hκK : κ ≤ K)
    {α : ℝ} (hα : α ∈ Set.Ico (24 / 25 : ℝ) 1) :
    (1 - α)⁻¹ * ∫ u in Set.Ioo α 1,
        genInvCdf (approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) δ κ) u ≤
      (1 - α)⁻¹ * ∫ u in Set.Ioo α 1,
        genInvCdf (approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ K) u := by
  have hα01 : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 24 / 25).trans_le hα.1, hα.2⟩
  have hδ2 : δ < 2 := hδΔ.trans_lt hΔ
  have hκδ2 : κ * δ ≤ 2 := (mul_le_mul hκK hδΔ hδ0 (zero_le_one.trans hK)).trans hKΔ
  have hFδκ := isCdf_approxCdf_gaussianReal_zero one_pos hδ0 (by simpa using hδ2)
    hκ0 (by simpa using hκδ2)
  have hFΔK := isCdf_approxCdf_gaussianReal_zero one_pos hΔ0 (by simpa using hΔ)
    (zero_le_one.trans hK) (by simpa using hKΔ)
  have hsqrt3_lt :
      approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ K (√3) < 24 / 25 := by
    rw [approxCdf_gaussianReal_zero_one]
    have hpoly : -(√3 : ℝ) ^ 3 + 3 * √3 = 0 := by
      have h3 : (√3 : ℝ) ^ 3 = 3 * √3 := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt (by norm_num)]
      linarith
    have hneg : (Δ / 2) * (-√3 * gaussianPDFReal 0 1 (√3)) ≤ 0 := by
      rw [show (Δ / 2) * (-√3 * gaussianPDFReal 0 1 (√3)) =
        -((Δ / 2) * (√3 * gaussianPDFReal 0 1 (√3))) by ring]
      exact neg_nonpos.mpr (mul_nonneg (div_nonneg hΔ0 (by norm_num))
        (mul_nonneg (Real.sqrt_nonneg 3) (gaussianPDFReal_nonneg 0 1 (√3))))
    rw [hpoly, zero_mul, mul_zero, add_zero]; linarith [cdf_gaussianReal_zero_one_sqrt_three_lt]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (integrableOn_genInvCdf_approxCdf_gaussianReal_zero one_pos hδ0 (by simpa using hδ2)
      hκ0 (by simpa using hκδ2) hα01)
    (integrableOn_genInvCdf_approxCdf_gaussianReal_zero one_pos hΔ0 (by simpa using hΔ)
      (zero_le_one.trans hK) (by simpa using hKΔ) hα01)
    measurableSet_Ioo fun u hu ↦ ?_) (inv_nonneg.mpr (sub_nonneg.mpr hα.2.le))
  have hu_ge : √3 ≤ genInvCdf (approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ K) u := by
    by_contra hlt; push Not at hlt
    have hmono := hFΔK.monotone hlt.le
    have hle := hFΔK.le_apply_genInvCdf hu.2
    linarith [hα.1, hu.1, hsqrt3_lt]
  exact hFδκ.genInvCdf_le_of_le (hα01.1.trans hu.1) ((hFΔK.le_apply_genInvCdf hu.2).trans
    (approxCdf_gaussianReal_zero_one_ge_of_ge_sqrt_three hδ0 hδΔ hκ0 hκK hu_ge))

/-- Exact closed form of the supremum in equation (4.13) for `N(0, 1)` when
`α ∈ [24 / 25, 1)`: the supremum over `approxCdfFamily` is attained at `(Δ, K)`. -/
theorem sSup_cvar_approxCdfFamily_gaussianReal_zero_one_eq
    {Δ K : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < 2) (hK : 1 ≤ K) (hKΔ : K * Δ ≤ 2)
    {α : ℝ} (hα : α ∈ Set.Ico (24 / 25 : ℝ) 1) :
    sSup ((fun F : ℝ → ℝ ↦ (1 - α)⁻¹ * ∫ u in Set.Ioo α 1, genInvCdf F u) ''
        approxCdfFamily (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ K) =
      (1 - α)⁻¹ * ∫ u in Set.Ioo α 1,
        genInvCdf (approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ K) u := by
  have hα01 : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 24 / 25).trans_le hα.1, hα.2⟩
  have hmem : (1 - α)⁻¹ * ∫ u in Set.Ioo α 1,
      genInvCdf (approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ K) u ∈
      (fun F : ℝ → ℝ ↦ (1 - α)⁻¹ * ∫ u in Set.Ioo α 1, genInvCdf F u) ''
        approxCdfFamily (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ K :=
    ⟨_, mem_approxCdfFamily_iff.mpr ⟨Δ, ⟨hΔ0, le_rfl⟩, K, ⟨hK, le_rfl⟩, rfl⟩, rfl⟩
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_)
    (le_csSup (bddAbove_cvar_approxCdfFamily_gaussianReal_zero one_pos hΔ0 (by simpa using hΔ) hK
      (by simpa using hKΔ) hα01) hmem)
  rintro _ ⟨F, hF, rfl⟩; rw [mem_approxCdfFamily_iff] at hF
  rcases hF with ⟨δ, hδ, κ, hκ, rfl⟩
  exact cvar_approxCdf_gaussianReal_zero_one_le_of_mem_Ico hΔ0 hΔ hK hKΔ hδ.1 hδ.2
    (zero_le_one.trans hκ.1) hκ.2 hα

/-- Symmetry of the generalized inverse CDF of `approxCdf (cdf (gaussianReal 0 1))`:
`F_{δ,κ}^{-1}(1 - u) = -F_{δ,κ}^{-1}(u)` for every `u ∈ (0, 1)`. -/
theorem genInvCdf_approxCdf_gaussianReal_zero_one_one_sub
    {δ κ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2) (hκ0 : 0 ≤ κ) (hκδ : κ * δ ≤ 2)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    genInvCdf (approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) δ κ) (1 - u) =
      -genInvCdf (approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) δ κ) u := by
  have hF_cdf := isCdf_approxCdf_gaussianReal_zero one_pos hδ0 (by simpa using hδ)
    hκ0 (by simpa using hκδ)
  have hF_cont := continuous_approxCdf_gaussianReal_zero one_pos δ κ
  have hF_strict := strictMono_approxCdf_gaussianReal_zero one_pos hδ0 (by simpa using hδ)
    hκ0 (by simpa using hκδ)
  apply hF_strict.injective
  rw [hF_cdf.apply_genInvCdf hF_cont (sub_pos.mpr hu.2) (sub_lt_self 1 hu.1),
    approxCdf_gaussianReal_zero_neg one_pos, hF_cdf.apply_genInvCdf hF_cont hu.1 hu.2]

/-- **Left-tail / upper-tail Table 1 correspondence**: for any symmetric `N(0, 1)` fourth-order
approximated CDF `F_{δ,κ}`, the left-tail expected shortfall `α⁻¹ ∫_0^α (-F_{δ,κ}^{-1}(t)) dt`
equals the upper-tail expected shortfall `(1 - (1 - α))⁻¹ ∫_{1-α}^1 F_{δ,κ}^{-1}(u) du`. -/
theorem leftTail_cvar_eq_cvar_one_sub
    {δ κ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2) (hκ0 : 0 ≤ κ) (hκδ : κ * δ ≤ 2)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α⁻¹ * ∫ t in Set.Ioo (0 : ℝ) α,
        (-genInvCdf (approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) δ κ) t) =
      (1 - (1 - α))⁻¹ * ∫ u in Set.Ioo (1 - α) 1,
        genInvCdf (approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) δ κ) u := by
  set F := approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) δ κ
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have heq_int : ∫ t in Set.Ioo (0 : ℝ) α, (-genInvCdf F t) =
      ∫ u in Set.Ioo (1 - α) 1, genInvCdf F u := by
    calc ∫ t in Set.Ioo (0 : ℝ) α, (-genInvCdf F t) =
          ∫ t in Set.Ioc (0 : ℝ) α, (-genInvCdf F t) := setIntegral_congr_set Ioo_ae_eq_Ioc
      _ = ∫ t in (0 : ℝ)..α, (-genInvCdf F t) := (intervalIntegral.integral_of_le hα.1.le).symm
      _ = ∫ u in (1 - α)..1, (-genInvCdf F (1 - u)) := by
          have := intervalIntegral.integral_comp_sub_left (fun t ↦ -genInvCdf F t) 1 (a := 1 - α)
            (b := 1)
          simp only [sub_self, sub_sub_cancel] at this; exact this.symm
      _ = ∫ u in Set.Ioc (1 - α) 1, (-genInvCdf F (1 - u)) :=
          intervalIntegral.integral_of_le (by linarith [hα.1])
      _ = ∫ u in Set.Ioo (1 - α) 1, (-genInvCdf F (1 - u)) :=
          (setIntegral_congr_set Ioo_ae_eq_Ioc).symm
      _ = ∫ u in Set.Ioo (1 - α) 1, genInvCdf F u :=
          setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
            rw [genInvCdf_approxCdf_gaussianReal_zero_one_one_sub hδ0 hδ hκ0 hκδ
              ⟨h1α.1.trans hu.1, hu.2⟩, neg_neg]
  rw [heq_int, show 1 - (1 - α) = α by ring]

/-- **Table 1 (`α = 0.04 = 1 / 25`) maximizer corollary**: at `α = 1 / 25`, `(Δ, K)` maximizes
the left-tail expected shortfall `α⁻¹ ∫_0^α (-F_{δ,κ}^{-1}(t)) dt` over `approxCdfFamily`. -/
theorem sSup_leftTail_cvar_approxCdfFamily_gaussianReal_zero_one_one_twentyfifth
    {Δ K : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < 2) (hK : 1 ≤ K) (hKΔ : K * Δ ≤ 2) :
    sSup ((fun F : ℝ → ℝ ↦
        (1 / 25 : ℝ)⁻¹ * ∫ t in Set.Ioo (0 : ℝ) (1 / 25), (-genInvCdf F t)) ''
        approxCdfFamily (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ K) =
      (1 / 25 : ℝ)⁻¹ * ∫ t in Set.Ioo (0 : ℝ) (1 / 25),
        (-genInvCdf (approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ K) t) := by
  have hα : (1 / 25 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1α : (24 / 25 : ℝ) ∈ Set.Ico (24 / 25 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have himg : (fun F : ℝ → ℝ ↦
      (1 / 25 : ℝ)⁻¹ * ∫ t in Set.Ioo (0 : ℝ) (1 / 25), (-genInvCdf F t)) ''
      approxCdfFamily (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ K =
      (fun F : ℝ → ℝ ↦ (1 - (24 / 25 : ℝ))⁻¹ * ∫ u in Set.Ioo (24 / 25 : ℝ) 1, genInvCdf F u) ''
        approxCdfFamily (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ K := by
    ext r; constructor <;> rintro ⟨F, hF, rfl⟩ <;> refine ⟨F, hF, ?_⟩ <;>
      · rw [mem_approxCdfFamily_iff] at hF; rcases hF with ⟨δ, hδ, κ, hκ, rfl⟩
        have hlt := leftTail_cvar_eq_cvar_one_sub hδ.1 (hδ.2.trans_lt hΔ) (zero_le_one.trans hκ.1)
          ((mul_le_mul hκ.2 hδ.2 hδ.1 (zero_le_one.trans hK)).trans hKΔ) hα
        simp only [show (1 : ℝ) - 1 / 25 = 24 / 25 by norm_num] at hlt
        first | exact hlt.symm | exact hlt
  rw [himg, sSup_cvar_approxCdfFamily_gaussianReal_zero_one_eq hΔ0 hΔ hK hKΔ h1α]
  simpa only [show (1 : ℝ) - 1 / 25 = 24 / 25 by norm_num] using
    (leftTail_cvar_eq_cvar_one_sub hΔ0 hΔ (zero_le_one.trans hK) hKΔ hα).symm

/-- **Table 1 monotonicity in `(Δ, K)` (upper tail `α ∈ [24 / 25, 1)`)**: whenever
`(Δ₁, K₁) ≤ (Δ₂, K₂)` within the valid domain (`0 ≤ Δ₁`, `Δ₂ < 2`, `1 ≤ K₁`, `K₂ * Δ₂ ≤ 2`),
the supremum upper-tail Expected Shortfall over `approxCdfFamily` is monotone nondecreasing in
`(Δ, K)`. -/
theorem sSup_cvar_approxCdfFamily_gaussianReal_zero_one_mono
    {Δ₁ Δ₂ K₁ K₂ : ℝ} (hΔ₁0 : 0 ≤ Δ₁) (hΔ₁₂ : Δ₁ ≤ Δ₂) (hΔ₂ : Δ₂ < 2)
    (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hK₂Δ₂ : K₂ * Δ₂ ≤ 2)
    {α : ℝ} (hα : α ∈ Set.Ico (24 / 25 : ℝ) 1) :
    sSup ((fun F : ℝ → ℝ ↦ (1 - α)⁻¹ * ∫ u in Set.Ioo α 1, genInvCdf F u) ''
        approxCdfFamily (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ₁ K₁) ≤
      sSup ((fun F : ℝ → ℝ ↦ (1 - α)⁻¹ * ∫ u in Set.Ioo α 1, genInvCdf F u) ''
        approxCdfFamily (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ₂ K₂) := by
  have hΔ₂0 : 0 ≤ Δ₂ := hΔ₁0.trans hΔ₁₂
  have hK₂ : 1 ≤ K₂ := hK₁.trans hK₁₂
  have hΔ₁ : Δ₁ < 2 := hΔ₁₂.trans_lt hΔ₂
  have hK₁Δ₁ : K₁ * Δ₁ ≤ 2 :=
    (mul_le_mul hK₁₂ hΔ₁₂ hΔ₁0 (zero_le_one.trans hK₂)).trans hK₂Δ₂
  rw [sSup_cvar_approxCdfFamily_gaussianReal_zero_one_eq hΔ₁0 hΔ₁ hK₁ hK₁Δ₁ hα,
    sSup_cvar_approxCdfFamily_gaussianReal_zero_one_eq hΔ₂0 hΔ₂ hK₂ hK₂Δ₂ hα]
  exact cvar_approxCdf_gaussianReal_zero_one_le_of_mem_Ico hΔ₂0 hΔ₂ hK₂ hK₂Δ₂
    hΔ₁0 hΔ₁₂ (zero_le_one.trans hK₁) hK₁₂ hα

/-- **Table 1 monotonicity in `(Δ, K)` (left tail `α = 1 / 25`)**: the supremum left-tail Expected
Shortfall at `α = 0.04` over `approxCdfFamily` is monotone nondecreasing in `(Δ, K)`. -/
theorem sSup_leftTail_cvar_approxCdfFamily_gaussianReal_zero_one_mono
    {Δ₁ Δ₂ K₁ K₂ : ℝ} (hΔ₁0 : 0 ≤ Δ₁) (hΔ₁₂ : Δ₁ ≤ Δ₂) (hΔ₂ : Δ₂ < 2)
    (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hK₂Δ₂ : K₂ * Δ₂ ≤ 2) :
    sSup ((fun F : ℝ → ℝ ↦
        (1 / 25 : ℝ)⁻¹ * ∫ t in Set.Ioo (0 : ℝ) (1 / 25), (-genInvCdf F t)) ''
        approxCdfFamily (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ₁ K₁) ≤
      sSup ((fun F : ℝ → ℝ ↦
        (1 / 25 : ℝ)⁻¹ * ∫ t in Set.Ioo (0 : ℝ) (1 / 25), (-genInvCdf F t)) ''
        approxCdfFamily (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) Δ₂ K₂) := by
  have hΔ₂0 : 0 ≤ Δ₂ := hΔ₁0.trans hΔ₁₂
  have hK₂ : 1 ≤ K₂ := hK₁.trans hK₁₂
  have hΔ₁ : Δ₁ < 2 := hΔ₁₂.trans_lt hΔ₂
  have hK₁Δ₁ : K₁ * Δ₁ ≤ 2 :=
    (mul_le_mul hK₁₂ hΔ₁₂ hΔ₁0 (zero_le_one.trans hK₂)).trans hK₂Δ₂
  have hα : (1 / 25 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1α : (24 / 25 : ℝ) ∈ Set.Ico (24 / 25 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  rw [sSup_leftTail_cvar_approxCdfFamily_gaussianReal_zero_one_one_twentyfifth hΔ₁0 hΔ₁ hK₁ hK₁Δ₁,
    sSup_leftTail_cvar_approxCdfFamily_gaussianReal_zero_one_one_twentyfifth hΔ₂0 hΔ₂ hK₂ hK₂Δ₂]
  have h1 := leftTail_cvar_eq_cvar_one_sub hΔ₁0 hΔ₁ (zero_le_one.trans hK₁) hK₁Δ₁ hα
  have h2 := leftTail_cvar_eq_cvar_one_sub hΔ₂0 hΔ₂ (zero_le_one.trans hK₂) hK₂Δ₂ hα
  simp only [show (1 : ℝ) - 1 / 25 = 24 / 25 by norm_num] at h1 h2
  rw [h1, h2]
  exact cvar_approxCdf_gaussianReal_zero_one_le_of_mem_Ico hΔ₂0 hΔ₂ hK₂ hK₂Δ₂
    hΔ₁0 hΔ₁₂ (zero_le_one.trans hK₁) hK₁₂ h1α

/-- Family validity witness: every parameter pair `(δ, κ)` (`0 ≤ δ < 2`, `0 ≤ κ`, `κ * δ ≤ 2`)
gives a positive symmetric integrable unit-mass density `approxDensity (gaussianPDFReal 0 1) δ κ`
whose primitive `approxCdf` is a strictly increasing `IsCdf`. -/
theorem approxDensityFamily_stdNormal_members_valid {δ κ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2)
    (hκ0 : 0 ≤ κ) (hκδ : κ * δ ≤ 2) :
    let f := approxDensity (gaussianPDFReal 0 1) δ κ
    let F := approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) δ κ
    (∀ z, 0 < f z) ∧ (∀ z, f (-z) = f z) ∧ Integrable f ∧ (∫ z, f z = 1) ∧
      IsCdf F ∧ StrictMono F :=
  ⟨approxDensity_gaussianPDFReal_zero_pos one_pos hδ0 (by simpa using hδ) hκ0 (by simpa using hκδ),
    approxDensity_neg_of_even (TauCeti.Probability.gaussianPDFReal_zero_neg 1) δ κ,
    integrable_approxDensity_gaussianPDFReal_zero one_pos δ κ,
    integral_approxDensity_gaussianPDFReal_zero one_pos δ κ,
    isCdf_approxCdf_gaussianReal_zero one_pos hδ0 (by simpa using hδ) hκ0 (by simpa using hκδ),
    strictMono_approxCdf_gaussianReal_zero one_pos hδ0 (by simpa using hδ) hκ0 (by simpa using hκδ)⟩

/-- Standing-hypothesis non-vacuity witness for Section 4 (`main.tex` lines 222, 227–228, 265–268):
`(gaussianReal 0 1, gaussianPDFReal 0 1)` jointly satisfies every standing assumption of Lemma 4.1
and Section 4 (`HasDerivAt`, `ContDiff ℝ 4`, integrable derivatives 1–4, `LogConcave`,
`IsSymmUnimodalPDF`, `IsNegInvariant`, moments `0, 1, 0, E[V⁴] = 3` (`1 ≤ E[V⁴] < ∞`), `IsCdf`,
`StrictMono`). -/
theorem stdNormal_satisfies_section4_hypotheses :
    let μ := gaussianReal 0 1
    let f := gaussianPDFReal 0 1
    let F : ℝ → ℝ := cdf μ
    (∀ x, HasDerivAt F (f x) x) ∧ ContDiff ℝ 4 f ∧
      Integrable (deriv f) ∧ Integrable (iteratedDeriv 2 f) ∧
      Integrable (iteratedDeriv 3 f) ∧ Integrable (iteratedDeriv 4 f) ∧
      TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)) ∧ IsSymmUnimodalPDF f ∧
      μ.IsNegInvariant ∧ Integrable (fun v : ℝ ↦ v ^ 4) μ ∧
      (∫ v : ℝ, v ∂μ = 0) ∧ (∫ v : ℝ, v ^ 2 ∂μ = 1) ∧ (∫ v : ℝ, v ^ 3 ∂μ = 0) ∧
      (∫ v : ℝ, v ^ 4 ∂μ = 3) ∧ (1 ≤ ∫ v : ℝ, v ^ 4 ∂μ) ∧ IsCdf F ∧ StrictMono F := by
  dsimp only
  set μ := gaussianReal 0 1; set f := gaussianPDFReal 0 1
  have hi0 := integrable_pow_mul_gaussianPDFReal_zero one_pos 0
  have hi1 := integrable_pow_mul_gaussianPDFReal_zero one_pos 1
  have hi2 := integrable_pow_mul_gaussianPDFReal_zero one_pos 2
  have hi3 := integrable_pow_mul_gaussianPDFReal_zero one_pos 3
  have hi4 := integrable_pow_mul_gaussianPDFReal_zero one_pos 4
  have hint1 : Integrable (deriv f) :=
    (hi1.neg).congr (ae_of_all _ fun z ↦ by dsimp [f]; rw [deriv_gaussianPDFReal_zero_one]; ring)
  have hint2 : Integrable (iteratedDeriv 2 f) := (hi2.sub hi0).congr (ae_of_all _ fun z ↦ by
    dsimp [f]; rw [iteratedDeriv_two_gaussianPDFReal_zero_one, pow_zero, one_mul]; ring)
  have hint3 : Integrable (iteratedDeriv 3 f) :=
    (hi3.neg.add (hi1.const_mul 3)).congr (ae_of_all _ fun z ↦ by
      dsimp [f]; rw [iteratedDeriv_three_gaussianPDFReal_zero_one, pow_one]; ring)
  have hint4 : Integrable (iteratedDeriv 4 f) :=
    ((hi4.sub (hi2.const_mul 6)).add (hi0.const_mul 3)).congr (ae_of_all _ fun z ↦ by
      dsimp [f]; rw [iteratedDeriv_four_gaussianPDFReal_zero_one, pow_zero, one_mul]; ring)
  have hlc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)) := by
    have hmul := (TauCeti.logConcave_const (ENNReal.ofReal (Real.sqrt (2 * π))⁻¹)).mul
      (TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (G := ℝ) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have heq :
        ((fun _ ↦ ENNReal.ofReal (Real.sqrt (2 * π))⁻¹) *
          fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))) =
          fun x ↦ ENNReal.ofReal (f x) := by
      ext z; dsimp only [Pi.mul_apply, f]
      rw [ProbabilityTheory.gaussianPDFReal_def]; dsimp only
      rw [sub_zero, neg_div, ← ENNReal.ofReal_mul (by positivity)]
      simp only [NNReal.coe_one, mul_one, Real.norm_eq_abs, sq_abs, neg_mul, div_eq_inv_mul]
    exact heq ▸ hmul
  have hunim : IsSymmUnimodalPDF f := isSymmUnimodalPDF_of_logConcave_of_even hlc
    (gaussianPDFReal_nonneg 0 1) (integrable_gaussianPDFReal 0 1)
    (integral_gaussianPDFReal_eq_one 0 one_ne_zero) (TauCeti.Probability.gaussianPDFReal_zero_neg 1)
  have hneg_inv : μ.IsNegInvariant := ⟨by
    change μ.map Neg.neg = μ
    rw [show (Neg.neg : ℝ → ℝ) = -id from funext fun _ ↦ rfl]
    simpa only [neg_zero] using (gaussianReal_neg (μ := 0) (v := 1) (P := μ) (X := id)
      ⟨aemeasurable_id, Measure.map_id⟩).map_eq⟩
  have hV4 : Integrable (fun v : ℝ ↦ v ^ 4) μ := by
    refine ((memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow
      (by decide)).congr (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [id_eq, Real.norm_eq_abs, show |v| ^ 4 = (|v| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hV2 : ∫ v : ℝ, v ^ 2 ∂μ = 1 := by
    have hvar := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    have h1 : ∫ x : ℝ, (id ^ 2) x ∂μ = ∫ v : ℝ, v ^ 2 ∂μ := rfl
    have h2 : ∫ x : ℝ, id x ∂μ = 0 := integral_id_gaussianReal
    rw [variance_id_gaussianReal, h1, h2] at hvar
    norm_num at hvar; linarith
  have hV4_eq : ∫ v : ℝ, v ^ 4 ∂μ = 3 := by
    simpa [sub_zero, NNReal.coe_one] using
      TauCeti.Probability.integral_sub_pow_four_gaussianReal (0 : ℝ) 1
  exact ⟨TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero,
    TauCeti.Probability.contDiff_gaussianPDFReal 0 1, hint1, hint2, hint3, hint4, hlc, hunim,
    hneg_inv, hV4, integral_id_gaussianReal, hV2,
    by simpa using integral_pow_odd_eq_zero_of_isNegInvariant μ 1, hV4_eq, by linarith,
    isCdf_cdf μ, TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero⟩

end Section4_1

end Papers.arxiv_2212_12419
