module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Xi Geng, "On the lack
   of Gaussian tail for rough line integrals along fractional Brownian paths", arXiv:2206.12161,
   https://arxiv.org/abs/2206.12161, DOI: https://doi.org/10.1007/s00440-023-01242-4. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2206_12161.Weierstrass

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Composition Lower Bound and Dyadic Tail `L²` Orthogonality for the Weierstrass Path

This module continues `Papers.arxiv_2206_12161.Weierstrass`, proving the remaining deterministic
ingredients leading to Lemma `lem:JGrowth` of Boedihardjo–Geng (arXiv:2206.12161):

* `second_order_taylor_lower_bound`: local bi-Lipschitz lower bound from second-order Taylor
  expansion (Lemma `lem:SecondTaylor`).
* `composition_lower_bound`: composition non-degeneracy lower bound on `φ(ρ μ h_α(v + k))`
  (Lemma `lem:CompositionLemma`, with the proof's corrected `ρ * μ` scaling factor).
* `weierstrassHighTail_l2_eq_tsum`: exact Parseval orthogonality identity
  `∫_{v_k - ε}^{v_k + ε} (g_α^M(v) - g_α^M(v - u))^2 dv = 4 ε ∑_{n ≥ M} 2^(-2nα) sin^2(2^(n-1) π u)`
  for `ε = 2^(-M)` (`\label{eq:TriInt}`).
* `weierstrassHighTail_l2_lower_bound`: quantitative `L²` lower bound
  `∫_{v_k - ε}^{v_k + ε} (g_α^M(v) - g_α^M(v - u))^2 dv ≥ 4^α ε u^(2α)` for `u ∈ (0, ε)`
  (`\label{eq:TriEst}`).

## Main declarations

* `second_order_taylor_lower_bound`
* `composition_lower_bound`
* `weierstrassHighTail_l2_eq_tsum`
* `weierstrassHighTail_l2_lower_bound`

## Source correspondence

Corresponds to `main.tex`:
* `\label{lem:SecondTaylor}`: `second_order_taylor_lower_bound`.
* `\label{lem:CompositionLemma}`, `\label{eq:rho}`: `composition_lower_bound`.
* Section 3.2.4 unlabelled lemma (`\label{eq:TriEst}`, `\label{eq:TriInt}`, lines 994–1001):
  `weierstrassHighTail_l2_eq_tsum`, `weierstrassHighTail_l2_lower_bound`.

## Formalization notes

See `Papers/arxiv-2206.12161/README.md` (`## Formalization Notes`) for the missing `ρ * μ` factor
on the right-hand side of the displayed statement of Lemma `\label{lem:CompositionLemma}`
(present in its proof on line 874).
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2206_12161

private lemma two_rpow_pos' (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x :=
  Real.rpow_pos_of_pos two_pos x

private lemma two_rpow_lt_one_of_neg' {x : ℝ} (hx : x < 0) : (2 : ℝ) ^ x < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hx

/-! ### Second-order Taylor lower bound and composition lemma -/

section TaylorAndComposition

/-- **Lemma (`lem:SecondTaylor`)**: if `φ : ℝ → ℝ` is `C²` on `ℝ` with `|φ''(v)| ≤ M₂`
everywhere, then for all `x, y₁, y₂ : ℝ` satisfying
`|y₁ - x| ≤ |φ'(x)| / (4 * (M₂ + 1))` and `|y₂ - x| ≤ |φ'(x)| / (4 * (M₂ + 1))`, one has
`|φ(y₁) - φ(y₂)| ≥ (1 / 4) * |φ'(x)| * |y₁ - y₂|`. -/
theorem second_order_taylor_lower_bound {φ : ℝ → ℝ} {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hφ : ContDiff ℝ 2 φ) (hbound : ∀ v : ℝ, |deriv (deriv φ) v| ≤ M₂)
    {x y₁ y₂ : ℝ}
    (hy₁ : |y₁ - x| ≤ |deriv φ x| / (4 * (M₂ + 1)))
    (hy₂ : |y₂ - x| ≤ |deriv φ x| / (4 * (M₂ + 1))) :
    (1 / 4 : ℝ) * |deriv φ x| * |y₁ - y₂| ≤ |φ y₁ - φ y₂| := by
  by_cases hdx : deriv φ x = 0
  · simp [hdx]
  have hM2_pos : 0 < M₂ + 1 := by linarith
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ_c1 : ContDiff ℝ 1 (deriv φ) := by
    have hfd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
    have hderiv_eq : deriv φ = fun v ↦ fderiv ℝ φ v 1 := funext fun _ ↦ rfl
    rw [hderiv_eq]
    exact hfd.clm_apply contDiff_const
  have hd2 : Differentiable ℝ (deriv φ) := hφ_c1.differentiable (by norm_num)
  have hlip_deriv : ∀ a b : ℝ, |deriv φ a - deriv φ b| ≤ M₂ * |a - b| := fun a b ↦ by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (fun v _ ↦ hd2.differentiableAt) (fun v _ ↦ by simpa [Real.norm_eq_abs] using hbound v)
      convex_univ (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using h
  rcases eq_or_ne y₁ y₂ with rfl | hne
  · simp
  have hmvt : ∃ c : ℝ, |c - x| ≤ |deriv φ x| / (4 * (M₂ + 1)) ∧
      φ y₁ - φ y₂ = deriv φ c * (y₁ - y₂) := by
    wlog hlt : y₂ < y₁ generalizing y₁ y₂
    · have hlt' : y₁ < y₂ := lt_of_le_of_ne (not_lt.mp hlt) hne
      obtain ⟨c, hc, heq⟩ := this hy₂ hy₁ hne.symm hlt'
      exact ⟨c, hc, by linarith⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope φ hlt
      (hd1.continuous.continuousOn) (fun v _ ↦ hd1.differentiableAt.differentiableWithinAt)
    have hc_dist : |c - x| ≤ |deriv φ x| / (4 * (M₂ + 1)) := by
      rw [abs_le] at hy₁ hy₂ ⊢
      constructor <;> linarith [hc_mem.1, hc_mem.2]
    exact ⟨c, hc_dist, by field_simp [sub_ne_zero.mpr hlt.ne'] at hc_eq; linarith⟩
  obtain ⟨c, hc_dist, heq⟩ := hmvt
  rw [heq, abs_mul]
  have hdc_lower : (1 / 4 : ℝ) * |deriv φ x| ≤ |deriv φ c| := by
    have hdiff := hlip_deriv c x
    have hrev := abs_sub_abs_le_abs_sub (deriv φ x) (deriv φ c)
    rw [abs_sub_comm] at hrev
    have hM2_le : M₂ * (|deriv φ x| / (4 * (M₂ + 1))) ≤ (1 / 4 : ℝ) * |deriv φ x| := by
      have hdiv : M₂ / (M₂ + 1) ≤ 1 := (div_le_one hM2_pos).mpr (by linarith)
      have hrew : M₂ * (|deriv φ x| / (4 * (M₂ + 1))) =
          (M₂ / (M₂ + 1)) * ((1 / 4 : ℝ) * |deriv φ x|) := by
        field_simp [hM2_pos.ne']
      rw [hrew]
      calc (M₂ / (M₂ + 1)) * ((1 / 4 : ℝ) * |deriv φ x|)
          ≤ 1 * ((1 / 4 : ℝ) * |deriv φ x|) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = (1 / 4 : ℝ) * |deriv φ x| := one_mul _
    have h1 : M₂ * |c - x| ≤ (1 / 4 : ℝ) * |deriv φ x| :=
      (mul_le_mul_of_nonneg_left hc_dist hM₂).trans hM2_le
    linarith [abs_nonneg (deriv φ x)]
  exact mul_le_mul_of_nonneg_right hdc_lower (abs_nonneg _)

/-- **Lemma (`lem:CompositionLemma`, corrected factor `ρ * μ`)**:
Suppose `φ : ℝ → ℝ` is `C²` with `|φ''(v)| ≤ M₂`, and `r > 0`, `η > 0` satisfy
`∀ x : ℝ, ∃ y ∈ [x, x + r], η ≤ |φ'(y)|`.
Set `ρ := 2^α * r / weierstrassOscInf α`. For any `ε > 0` satisfying
`weierstrassLowLipConst α * ε + weierstrassHighHolderConst α * ε^α < η / (4 * (M₂ + 1) * ρ)`,
and every `k : ℕ`, `μ ∈ (2^(-α), 1]`, there exists `v_k ∈ [0, 1]` such that for all
`u ∈ (0, ε / 2)` and `v ∈ (v_k - ε / 2, v_k + ε / 2)`,
`|φ(ρ μ h_α(v + k)) - φ(ρ μ h_α(v + k - u))| ≥ (η / 4) * |ρ μ h_α(v + k) - ρ μ h_α(v + k - u)|`.
-/
theorem composition_lower_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {φ : ℝ → ℝ} {M₂ r η ε : ℝ} (hM₂ : 0 ≤ M₂) (hφ : ContDiff ℝ 2 φ)
    (hbound : ∀ v : ℝ, |deriv (deriv φ) v| ≤ M₂)
    (hr : 0 < r) (hη : 0 < η)
    (hnondeg : ∀ x : ℝ, ∃ y ∈ Icc x (x + r), η ≤ |deriv φ y|)
    (hε0 : 0 < ε)
    (hε : weierstrassLowLipConst α * ε + weierstrassHighHolderConst α * ε ^ α <
      η / (4 * (M₂ + 1) * ((2 : ℝ) ^ α * r / weierstrassOscInf α)))
    (k : ℕ) {μ : ℝ} (hμ0 : (2 : ℝ) ^ (-α) < μ) (hμ1 : μ ≤ 1) :
    let ρ : ℝ := (2 : ℝ) ^ α * r / weierstrassOscInf α
    ∃ v_k ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo 0 (ε / 2), ∀ v ∈ Ioo (v_k - ε / 2) (v_k + ε / 2),
      (η / 4) * |ρ * μ * weierstrassPath α (v + k) - ρ * μ * weierstrassPath α (v + k - u)| ≤
        |φ (ρ * μ * weierstrassPath α (v + k)) -
          φ (ρ * μ * weierstrassPath α (v + k - u))| := by
  intro ρ
  have hosc_pos : 0 < weierstrassOscInf α := weierstrassPath_oscillation_pos hα0 hα1
  have hρ_pos : 0 < ρ := div_pos (mul_pos (two_rpow_pos' α) hr) hosc_pos
  have hμ_pos : 0 < μ := lt_trans (two_rpow_pos' _) hμ0
  obtain ⟨v1, hv1, v2, hv2, hosc_le⟩ := exists_weierstrassPath_osc_ge hα0 hα1 k
  have hspan : r ≤ ρ * μ * |weierstrassPath α (v1 + k) - weierstrassPath α (v2 + k)| := by
    have h2a_μ : (1 : ℝ) ≤ (2 : ℝ) ^ α * μ := by
      have h1 : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
        rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
      have h2 := mul_le_mul_of_nonneg_left hμ0.le (two_rpow_pos' α).le
      linarith
    have hρμ : r / weierstrassOscInf α ≤ ρ * μ := by
      dsimp only [ρ]
      calc r / weierstrassOscInf α
          = 1 * (r / weierstrassOscInf α) := (one_mul _).symm
        _ ≤ ((2 : ℝ) ^ α * μ) * (r / weierstrassOscInf α) :=
            mul_le_mul_of_nonneg_right h2a_μ (div_nonneg hr.le hosc_pos.le)
        _ = (2 : ℝ) ^ α * r / weierstrassOscInf α * μ := by ring
    calc r = (r / weierstrassOscInf α) * weierstrassOscInf α := by
            field_simp [hosc_pos.ne']
      _ ≤ (ρ * μ) * |weierstrassPath α (v1 + k) - weierstrassPath α (v2 + k)| :=
            mul_le_mul hρμ hosc_le hosc_pos.le (by positivity)
  set F : ℝ → ℝ := fun t ↦ ρ * μ * weierstrassPath α (t + k)
  have hF_cont : Continuous F :=
    continuous_const.mul
      ((continuous_weierstrassPath hα0 hα1).comp (continuous_id.add continuous_const))
  set x₀ : ℝ := min (F v1) (F v2)
  obtain ⟨y, hy_mem, hy_deriv⟩ := hnondeg x₀
  have hmax_ge : x₀ + r ≤ max (F v1) (F v2) := by
    have habs : |F v1 - F v2| = max (F v1) (F v2) - min (F v1) (F v2) := by
      rcases le_total (F v1) (F v2) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    have hFspan : r ≤ |F v1 - F v2| := by
      dsimp only [F]
      rw [← mul_sub, abs_mul, abs_of_pos (mul_pos hρ_pos hμ_pos)]
      exact hspan
    dsimp only [x₀]
    linarith
  have hy_in_uIcc : y ∈ uIcc (F v1) (F v2) := by
    rw [Set.uIcc]
    exact ⟨hy_mem.1, hy_mem.2.trans hmax_ge⟩
  have hivt : y ∈ F '' uIcc v1 v2 :=
    intermediate_value_uIcc hF_cont.continuousOn hy_in_uIcc
  obtain ⟨v_k, hv_k_uIcc, hv_k_eq⟩ := hivt
  have hv_k_mem : v_k ∈ Icc (0 : ℝ) 1 := by
    rw [Set.uIcc] at hv_k_uIcc
    exact ⟨(le_min hv1.1 hv2.1).trans hv_k_uIcc.1, hv_k_uIcc.2.trans (max_le hv1.2 hv2.2)⟩
  refine ⟨v_k, hv_k_mem, fun u hu v hv ↦ ?_⟩
  have hF_dist : ∀ t : ℝ, |t - v_k| ≤ ε →
      |F t - F v_k| ≤ |deriv φ (F v_k)| / (4 * (M₂ + 1)) := by
    intro t ht
    have hinc := weierstrassPath_increment_bound hα0 hα1 (v_k + k) (t + k)
    rw [show t + (k : ℝ) - (v_k + (k : ℝ)) = t - v_k by ring] at hinc
    have h1 : weierstrassLowLipConst α * |t - v_k| +
        weierstrassHighHolderConst α * |t - v_k| ^ α ≤
        weierstrassLowLipConst α * ε + weierstrassHighHolderConst α * ε ^ α :=
      add_le_add
        (mul_le_mul_of_nonneg_left ht (weierstrassLowLipConst_pos hα1).le)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ht hα0.le)
          (weierstrassHighHolderConst_pos hα0 hα1).le)
    have hF_eq :
        |F t - F v_k| = ρ * μ * |weierstrassPath α (t + k) - weierstrassPath α (v_k + k)| := by
      dsimp only [F]
      rw [← mul_sub, abs_mul, abs_of_pos (mul_pos hρ_pos hμ_pos)]
    have hρμ_le : ρ * μ ≤ ρ := mul_le_of_le_one_right hρ_pos.le hμ1
    have hM2_pos : 0 < M₂ + 1 := by linarith
    have hderiv_ge : η ≤ |deriv φ (F v_k)| := by rwa [hv_k_eq]
    calc |F t - F v_k|
        = ρ * μ * |weierstrassPath α (t + k) - weierstrassPath α (v_k + k)| := hF_eq
      _ ≤ ρ * (weierstrassLowLipConst α * ε + weierstrassHighHolderConst α * ε ^ α) :=
            mul_le_mul hρμ_le (hinc.trans h1) (abs_nonneg _) hρ_pos.le
      _ ≤ ρ * (η / (4 * (M₂ + 1) * ρ)) :=
            mul_le_mul_of_nonneg_left hε.le hρ_pos.le
      _ = η / (4 * (M₂ + 1)) := by field_simp [hρ_pos.ne', hM2_pos.ne']
      _ ≤ |deriv φ (F v_k)| / (4 * (M₂ + 1)) :=
            div_le_div_of_nonneg_right hderiv_ge (by positivity)
  have hv_dist : |v - v_k| ≤ ε := by
    rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hε0]
  have hvu_dist : |(v - u) - v_k| ≤ ε := by
    rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hu.1, hu.2]
  have htaylor := second_order_taylor_lower_bound hM₂ hφ hbound
    (hF_dist v hv_dist) (hF_dist (v - u) hvu_dist)
  have hderiv_ge : η ≤ |deriv φ (F v_k)| := by rwa [hv_k_eq]
  have hstep :
      (η / 4) * |F v - F (v - u)| ≤ (1 / 4 : ℝ) * |deriv φ (F v_k)| * |F v - F (v - u)| := by
    have : η / 4 ≤ (1 / 4 : ℝ) * |deriv φ (F v_k)| := by linarith
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have hvu_eq : v - u + (k : ℝ) = v + (k : ℝ) - u := by ring
  simpa only [F, hvu_eq] using hstep.trans htaylor

end TaylorAndComposition

/-! ### `L²`-orthogonality and lower bound for the dyadic tail `g_α^M` -/

section TailL2Estimate

private lemma intervalIntegral_cos_dyadic_eq_zero {a b : ℝ} {K : ℤ} (hK : K ≠ 0)
    (hba : ∃ m : ℤ, (K : ℝ) * Real.pi * (b - a) = (m : ℝ) * (2 * Real.pi)) (c : ℝ) :
    ∫ v in a..b, Real.cos ((K : ℝ) * Real.pi * v + c) = 0 := by
  have hK_ne : (K : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hK) Real.pi_pos.ne'
  have hderiv : ∀ v ∈ uIcc a b,
      HasDerivAt (fun x ↦ Real.sin ((K : ℝ) * Real.pi * x + c) / ((K : ℝ) * Real.pi))
        (Real.cos ((K : ℝ) * Real.pi * v + c)) v := by
    intro v _
    have h1 : HasDerivAt (fun x ↦ (K : ℝ) * Real.pi * x + c) ((K : ℝ) * Real.pi) v := by
      simpa using ((hasDerivAt_id v).const_mul ((K : ℝ) * Real.pi)).add_const c
    have h2 : HasDerivAt (fun x ↦ Real.sin ((K : ℝ) * Real.pi * x + c))
        (Real.cos ((K : ℝ) * Real.pi * v + c) * ((K : ℝ) * Real.pi)) v :=
      (Real.hasDerivAt_sin _).comp v h1
    have h3 := h2.div_const ((K : ℝ) * Real.pi)
    rw [mul_div_cancel_right₀ _ hK_ne] at h3
    exact h3
  have hint : IntervalIntegrable (fun v ↦ Real.cos ((K : ℝ) * Real.pi * v + c)) volume a b :=
    (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  obtain ⟨m, hm⟩ := hba
  have hsin_eq : Real.sin ((K : ℝ) * Real.pi * b + c) = Real.sin ((K : ℝ) * Real.pi * a + c) := by
    have heq : (K : ℝ) * Real.pi * b + c =
        ((K : ℝ) * Real.pi * a + c) + (m : ℝ) * (2 * Real.pi) := by
      linarith
    rw [heq, Real.sin_add_int_mul_two_pi]
  rw [hsin_eq, sub_self]

private lemma cos_mul_cos_eq (x y : ℝ) :
    Real.cos x * Real.cos y = (Real.cos (x + y) + Real.cos (x - y)) / 2 := by
  rw [Real.cos_add, Real.cos_sub]; ring

/-- **Exact `L²`-orthogonality identity (`\label{eq:TriInt}`)**: for `α > 0`, `M : ℕ`, `v_k : ℝ`,
`ε = 2^(-M)`, and any `u : ℝ`,
`∫_{v_k - ε}^{v_k + ε} (g_α^M(v) - g_α^M(v - u))^2 dv` equals
`4 ε ∑_{k=0}^∞ 2^(-2(M+k)α) sin^2(2^(M+k-1) π u)`. -/
theorem weierstrassHighTail_l2_eq_tsum {α : ℝ} (hα0 : 0 < α) (M : ℕ) (v_k u : ℝ) :
    let ε : ℝ := (2 : ℝ) ^ (-(M : ℝ))
    ∫ v in (v_k - ε)..(v_k + ε),
      (weierstrassHighTail α M v - weierstrassHighTail α M (v - u)) ^ 2 =
    4 * ε * ∑' k : ℕ, (2 : ℝ) ^ (-2 * (((M + k : ℕ) : ℝ) * α)) *
      (Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)) ^ 2 := by
  intro ε
  set a : ℝ := v_k - ε
  set b : ℝ := v_k + ε
  have hba : b - a = 2 * ε := by dsimp only [a, b]; ring
  let term : ℕ → ℝ → ℝ := fun k v ↦
    2 * (2 : ℝ) ^ (-(((M + k : ℕ) : ℝ) * α)) *
      Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u) *
      Real.cos ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u / 2))
  have hdiff_eq : ∀ v : ℝ,
      weierstrassHighTail α M v - weierstrassHighTail α M (v - u) = ∑' k : ℕ, term k v := by
    intro v
    rw [weierstrassHighTail_def, weierstrassHighTail_def,
      ← (summable_weierstrassHighTail hα0 M v).tsum_sub
        (summable_weierstrassHighTail hα0 M (v - u))]
    refine tsum_congr fun k ↦ ?_
    dsimp only [term]
    rw [← mul_sub, Real.sin_sub_sin]
    have hhalf : ∀ x : ℝ, ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * x) / 2 =
        (2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * x := fun x ↦ by
      rw [Real.rpow_sub two_pos, Real.rpow_one]; ring
    have h1 : ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * v -
        (2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u)) / 2 =
        (2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u := by
      have : (2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * v -
          (2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u) =
          (2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * u := by ring
      rw [this, hhalf]
    have h2 : ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * v +
        (2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u)) / 2 =
        (2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u / 2) := by
      ring
    rw [h1, h2]; ring
  let c : ℕ → ℝ := fun k ↦ 2 * (2 : ℝ) ^ (-(((M + k : ℕ) : ℝ) * α))
  have hc_sum : Summable c := by
    have hr_nn : 0 ≤ (2 : ℝ) ^ (-α) := (two_rpow_pos' _).le
    have hr_lt : (2 : ℝ) ^ (-α) < 1 := two_rpow_lt_one_of_neg' (by linarith)
    have hgeom : Summable fun k : ℕ ↦ (2 * (2 : ℝ) ^ (-((M : ℝ) * α))) * ((2 : ℝ) ^ (-α)) ^ k :=
      (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
    refine hgeom.congr fun k ↦ ?_
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_assoc, ← Real.rpow_add two_pos]
    congr 2; push_cast; ring
  have hterm_le : ∀ k v, |term k v| ≤ c k := fun k v ↦ by
    dsimp only [term, c]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (two_rpow_pos' _)]
    have hcs : |Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)| *
        |Real.cos ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u / 2))| ≤ 1 := by
      simpa using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one
    calc 2 * (2 : ℝ) ^ (-(((M + k : ℕ) : ℝ) * α)) *
          |Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)| *
          |Real.cos ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u / 2))|
        = 2 * (2 : ℝ) ^ (-(((M + k : ℕ) : ℝ) * α)) *
            (|Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)| *
              |Real.cos ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u / 2))|) := by ring
      _ ≤ 2 * (2 : ℝ) ^ (-(((M + k : ℕ) : ℝ) * α)) * 1 :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 2 * (2 : ℝ) ^ (-(((M + k : ℕ) : ℝ) * α)) := mul_one _
  have hcont_term : ∀ k, Continuous (term k) := fun k ↦ by
    dsimp only [term]
    exact continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have hortho : ∀ j k : ℕ, j ≠ k →
      ∫ v in a..b,
        Real.cos ((2 : ℝ) ^ (((M + j : ℕ) : ℝ)) * Real.pi * (v - u / 2)) *
        Real.cos ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u / 2)) = 0 := by
    intro j k hjk
    have hprod : ∀ v : ℝ,
        Real.cos ((2 : ℝ) ^ (((M + j : ℕ) : ℝ)) * Real.pi * (v - u / 2)) *
        Real.cos ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u / 2)) =
        (1 / 2 : ℝ) *
          Real.cos ((((2 ^ (M + j) + 2 ^ (M + k) : ℤ) : ℝ) * Real.pi * v) +
            (-(((2 ^ (M + j) + 2 ^ (M + k) : ℤ) : ℝ) * Real.pi * (u / 2)))) +
        (1 / 2 : ℝ) *
          Real.cos ((((2 ^ (M + j) - 2 ^ (M + k) : ℤ) : ℝ) * Real.pi * v) +
            (-(((2 ^ (M + j) - 2 ^ (M + k) : ℤ) : ℝ) * Real.pi * (u / 2)))) := by
      intro v
      rw [cos_mul_cos_eq]
      have h1 : (2 : ℝ) ^ (((M + j : ℕ) : ℝ)) * Real.pi * (v - u / 2) +
          (2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u / 2) =
          (((2 ^ (M + j) + 2 ^ (M + k) : ℤ) : ℝ) * Real.pi * v) +
            (-(((2 ^ (M + j) + 2 ^ (M + k) : ℤ) : ℝ) * Real.pi * (u / 2))) := by
        rw [Real.rpow_natCast, Real.rpow_natCast]; push_cast; ring
      have h2 : (2 : ℝ) ^ (((M + j : ℕ) : ℝ)) * Real.pi * (v - u / 2) -
          (2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u / 2) =
          (((2 ^ (M + j) - 2 ^ (M + k) : ℤ) : ℝ) * Real.pi * v) +
            (-(((2 ^ (M + j) - 2 ^ (M + k) : ℤ) : ℝ) * Real.pi * (u / 2))) := by
        rw [Real.rpow_natCast, Real.rpow_natCast]; push_cast; ring
      rw [h1, h2]; ring
    simp_rw [hprod]
    have hint1 : IntervalIntegrable (fun v ↦ (1 / 2 : ℝ) *
        Real.cos ((((2 ^ (M + j) + 2 ^ (M + k) : ℤ) : ℝ) * Real.pi * v) +
          (-(((2 ^ (M + j) + 2 ^ (M + k) : ℤ) : ℝ) * Real.pi * (u / 2))))) volume a b :=
      (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable a b
    have hint2 : IntervalIntegrable (fun v ↦ (1 / 2 : ℝ) *
        Real.cos ((((2 ^ (M + j) - 2 ^ (M + k) : ℤ) : ℝ) * Real.pi * v) +
          (-(((2 ^ (M + j) - 2 ^ (M + k) : ℤ) : ℝ) * Real.pi * (u / 2))))) volume a b :=
      (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable a b
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hK1_ne : (2 ^ (M + j) + 2 ^ (M + k) : ℤ) ≠ 0 := by positivity
    have hK2_ne : (2 ^ (M + j) - 2 ^ (M + k) : ℤ) ≠ 0 := by
      intro h0
      have heq : (2 : ℤ) ^ (M + j) = (2 : ℤ) ^ (M + k) := sub_eq_zero.mp h0
      have hnat : (2 : ℕ) ^ (M + j) = (2 : ℕ) ^ (M + k) := by exact_mod_cast heq
      have hpow_inj : M + j = M + k := Nat.pow_right_injective (by norm_num) hnat
      exact hjk (by omega)
    have h2M_inv : (2 : ℝ) ^ M * ε = 1 := by
      dsimp only [ε]
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
    have hm1 : ∃ m : ℤ, ((2 ^ (M + j) + 2 ^ (M + k) : ℤ) : ℝ) * Real.pi * (b - a) =
        (m : ℝ) * (2 * Real.pi) := by
      refine ⟨(2 ^ j + 2 ^ k : ℤ), ?_⟩
      rw [hba]; push_cast
      rw [pow_add, pow_add]
      calc ((2 : ℝ) ^ M * (2 : ℝ) ^ j + (2 : ℝ) ^ M * (2 : ℝ) ^ k) * Real.pi * (2 * ε)
          = ((2 : ℝ) ^ j + (2 : ℝ) ^ k) * ((2 : ℝ) ^ M * ε) * (2 * Real.pi) := by ring
        _ = ((2 : ℝ) ^ j + (2 : ℝ) ^ k) * (2 * Real.pi) := by rw [h2M_inv, mul_one]
    have hm2 : ∃ m : ℤ, ((2 ^ (M + j) - 2 ^ (M + k) : ℤ) : ℝ) * Real.pi * (b - a) =
        (m : ℝ) * (2 * Real.pi) := by
      refine ⟨(2 ^ j - 2 ^ k : ℤ), ?_⟩
      rw [hba]; push_cast
      rw [pow_add, pow_add]
      calc ((2 : ℝ) ^ M * (2 : ℝ) ^ j - (2 : ℝ) ^ M * (2 : ℝ) ^ k) * Real.pi * (2 * ε)
          = ((2 : ℝ) ^ j - (2 : ℝ) ^ k) * ((2 : ℝ) ^ M * ε) * (2 * Real.pi) := by ring
        _ = ((2 : ℝ) ^ j - (2 : ℝ) ^ k) * (2 * Real.pi) := by rw [h2M_inv, mul_one]
    rw [intervalIntegral_cos_dyadic_eq_zero hK1_ne hm1,
      intervalIntegral_cos_dyadic_eq_zero hK2_ne hm2]
    ring
  have hdiag : ∀ k : ℕ,
      ∫ v in a..b,
        (Real.cos ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u / 2))) ^ 2 = ε := by
    intro k
    have hcos2 : ∀ v : ℝ,
        (Real.cos ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u / 2))) ^ 2 =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) *
          Real.cos ((((2 ^ (M + k + 1) : ℤ) : ℝ) * Real.pi * v) +
            (-(((2 ^ (M + k + 1) : ℤ) : ℝ) * Real.pi * (u / 2)))) := by
      intro v
      have h := Real.cos_sq ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u / 2))
      have harg : 2 * ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u / 2)) =
          (((2 ^ (M + k + 1) : ℤ) : ℝ) * Real.pi * v) +
            (-(((2 ^ (M + k + 1) : ℤ) : ℝ) * Real.pi * (u / 2))) := by
        rw [Real.rpow_natCast, Int.cast_pow, Int.cast_ofNat, pow_succ]
        ring
      rw [h, harg]; ring
    simp_rw [hcos2]
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume a b :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun v ↦ (1 / 2 : ℝ) *
        Real.cos ((((2 ^ (M + k + 1) : ℤ) : ℝ) * Real.pi * v) +
          (-(((2 ^ (M + k + 1) : ℤ) : ℝ) * Real.pi * (u / 2))))) volume a b :=
      (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable a b
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul]
    have hK_ne : (2 ^ (M + k + 1) : ℤ) ≠ 0 := by positivity
    have h2M_inv : (2 : ℝ) ^ M * ε = 1 := by
      dsimp only [ε]
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
    have hm : ∃ m : ℤ, ((2 ^ (M + k + 1) : ℤ) : ℝ) * Real.pi * (b - a) =
        (m : ℝ) * (2 * Real.pi) := by
      refine ⟨(2 ^ (k + 1) : ℤ), ?_⟩
      rw [hba]; push_cast
      rw [show M + k + 1 = M + (k + 1) by omega, pow_add]
      calc (2 : ℝ) ^ M * (2 : ℝ) ^ (k + 1) * Real.pi * (2 * ε)
          = (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ M * ε) * (2 * Real.pi) := by ring
        _ = (2 : ℝ) ^ (k + 1) * (2 * Real.pi) := by rw [h2M_inv, mul_one]
    rw [intervalIntegral_cos_dyadic_eq_zero hK_ne hm, mul_zero, add_zero, smul_eq_mul, hba]
    ring
  have hfin_int : ∀ N : ℕ,
      ∫ v in a..b, (∑ k ∈ Finset.range N, term k v) ^ 2 =
        4 * ε * ∑ k ∈ Finset.range N,
          (2 : ℝ) ^ (-2 * (((M + k : ℕ) : ℝ) * α)) *
            (Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)) ^ 2 := by
    intro N
    have hsq : ∀ v : ℝ, (∑ k ∈ Finset.range N, term k v) ^ 2 =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, term j v * term k v := fun v ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    simp_rw [hsq]
    have hcont_inner : ∀ j : ℕ, Continuous fun v ↦ ∑ k ∈ Finset.range N, term j v * term k v := by
      intro j
      clear hsq
      induction N with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
      | succ n ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add ((hcont_term j).mul (hcont_term n))
    rw [intervalIntegral.integral_finsetSum
      (f := fun j v ↦ ∑ k ∈ Finset.range N, term j v * term k v)
      (fun j _ ↦ (hcont_inner j).intervalIntegrable a b)]
    have hinner : ∀ j ∈ Finset.range N,
        ∫ v in a..b, (∑ k ∈ Finset.range N, term j v * term k v) =
          4 * ε * ((2 : ℝ) ^ (-2 * (((M + j : ℕ) : ℝ) * α)) *
            (Real.sin ((2 : ℝ) ^ (((M + j : ℕ) : ℝ) - 1) * Real.pi * u)) ^ 2) := by
      intro j hj
      rw [intervalIntegral.integral_finsetSum (f := fun k v ↦ term j v * term k v)
        (fun k _ ↦ ((hcont_term j).mul (hcont_term k)).intervalIntegrable a b)]
      rw [Finset.sum_eq_single j]
      · dsimp only [term]
        have hfact : ∀ v : ℝ,
            (2 * (2 : ℝ) ^ (-(((M + j : ℕ) : ℝ) * α)) *
                Real.sin ((2 : ℝ) ^ (((M + j : ℕ) : ℝ) - 1) * Real.pi * u) *
                Real.cos ((2 : ℝ) ^ (((M + j : ℕ) : ℝ)) * Real.pi * (v - u / 2))) *
              (2 * (2 : ℝ) ^ (-(((M + j : ℕ) : ℝ) * α)) *
                Real.sin ((2 : ℝ) ^ (((M + j : ℕ) : ℝ) - 1) * Real.pi * u) *
                Real.cos ((2 : ℝ) ^ (((M + j : ℕ) : ℝ)) * Real.pi * (v - u / 2))) =
            (4 * ((2 : ℝ) ^ (-2 * (((M + j : ℕ) : ℝ) * α)) *
                (Real.sin ((2 : ℝ) ^ (((M + j : ℕ) : ℝ) - 1) * Real.pi * u)) ^ 2)) *
              (Real.cos ((2 : ℝ) ^ (((M + j : ℕ) : ℝ)) * Real.pi * (v - u / 2))) ^ 2 := by
          intro v
          have h2pow : (2 : ℝ) ^ (-(((M + j : ℕ) : ℝ) * α)) *
              (2 : ℝ) ^ (-(((M + j : ℕ) : ℝ) * α)) =
              (2 : ℝ) ^ (-2 * (((M + j : ℕ) : ℝ) * α)) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
          calc _ = 4 * ((2 : ℝ) ^ (-(((M + j : ℕ) : ℝ) * α)) *
                      (2 : ℝ) ^ (-(((M + j : ℕ) : ℝ) * α))) *
                    (Real.sin ((2 : ℝ) ^ (((M + j : ℕ) : ℝ) - 1) * Real.pi * u)) ^ 2 *
                    (Real.cos ((2 : ℝ) ^ (((M + j : ℕ) : ℝ)) * Real.pi * (v - u / 2))) ^ 2 := by
                  ring
            _ = _ := by rw [h2pow]; ring
        simp_rw [hfact]
        rw [intervalIntegral.integral_const_mul, hdiag j]
        ring
      · intro k _ hkj
        dsimp only [term]
        have hfact : ∀ v : ℝ,
            (2 * (2 : ℝ) ^ (-(((M + j : ℕ) : ℝ) * α)) *
                Real.sin ((2 : ℝ) ^ (((M + j : ℕ) : ℝ) - 1) * Real.pi * u) *
                Real.cos ((2 : ℝ) ^ (((M + j : ℕ) : ℝ)) * Real.pi * (v - u / 2))) *
              (2 * (2 : ℝ) ^ (-(((M + k : ℕ) : ℝ) * α)) *
                Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u) *
                Real.cos ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u / 2))) =
            (4 * (2 : ℝ) ^ (-(((M + j : ℕ) : ℝ) * α)) * (2 : ℝ) ^ (-(((M + k : ℕ) : ℝ) * α)) *
                Real.sin ((2 : ℝ) ^ (((M + j : ℕ) : ℝ) - 1) * Real.pi * u) *
                Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)) *
              (Real.cos ((2 : ℝ) ^ (((M + j : ℕ) : ℝ)) * Real.pi * (v - u / 2)) *
                Real.cos ((2 : ℝ) ^ (((M + k : ℕ) : ℝ)) * Real.pi * (v - u / 2))) := fun v ↦ by
          ring
        simp_rw [hfact]
        rw [intervalIntegral.integral_const_mul, hortho j k hkj.symm, mul_zero]
      · intro hj_not; exact absurd hj hj_not
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hlim_lhs : Tendsto
      (fun N : ℕ ↦ ∫ v in a..b, (∑ k ∈ Finset.range N, term k v) ^ 2)
      atTop
      (𝓝 (∫ v in a..b, (∑' k : ℕ, term k v) ^ 2)) := by
    set B : ℝ := (∑' k : ℕ, c k) ^ 2
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun N ↦ ?_
      have hcont_sum : Continuous fun v ↦ (∑ k ∈ Finset.range N, term k v) ^ 2 := by
        have h1 : Continuous fun v ↦ ∑ k ∈ Finset.range N, term k v := by
          clear hfin_int hdiag hortho hdiff_eq
          induction N with
          | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
          | succ n ih =>
              simp_rw [Finset.sum_range_succ]
              exact ih.add (hcont_term n)
        exact h1.pow 2
      exact hcont_sum.aestronglyMeasurable
    · refine Eventually.of_forall fun N ↦ ae_of_all _ fun v _ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hle : |∑ k ∈ Finset.range N, term k v| ≤ ∑' k : ℕ, c k := by
        calc |∑ k ∈ Finset.range N, term k v|
            ≤ ∑ k ∈ Finset.range N, |term k v| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range N, c k := Finset.sum_le_sum fun k _ ↦ hterm_le k v
          _ ≤ ∑' k : ℕ, c k := hc_sum.sum_le_tsum (Finset.range N) fun k _ ↦ by
                dsimp only [c]; positivity
      have hsq_le : (∑ k ∈ Finset.range N, term k v) ^ 2 ≤ (∑' k : ℕ, c k) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      exact hsq_le
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun v _ ↦ ?_
      have hsum_v : Summable fun k : ℕ ↦ term k v :=
        Summable.of_norm_bounded hc_sum fun k ↦ by simpa [Real.norm_eq_abs] using hterm_le k v
      exact (hsum_v.hasSum.tendsto_sum_nat).pow 2
  have hsum_rhs : Summable fun k : ℕ ↦
      (2 : ℝ) ^ (-2 * (((M + k : ℕ) : ℝ) * α)) *
        (Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)) ^ 2 := by
    have hr_nn : 0 ≤ (2 : ℝ) ^ (-2 * α) := (two_rpow_pos' _).le
    have hr_lt : (2 : ℝ) ^ (-2 * α) < 1 := two_rpow_lt_one_of_neg' (by linarith)
    have hgeom : Summable fun k : ℕ ↦
        (2 : ℝ) ^ (-2 * ((M : ℝ) * α)) * ((2 : ℝ) ^ (-2 * α)) ^ k :=
      (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
    have hsin2 : (Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)) ^ 2 ≤ 1 := by
      simpa using Real.sin_sq_le_one ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)
    calc (2 : ℝ) ^ (-2 * (((M + k : ℕ) : ℝ) * α)) *
          (Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)) ^ 2
        ≤ (2 : ℝ) ^ (-2 * (((M + k : ℕ) : ℝ) * α)) * 1 :=
            mul_le_mul_of_nonneg_left hsin2 (two_rpow_pos' _).le
      _ = (2 : ℝ) ^ (-2 * ((M : ℝ) * α)) * ((2 : ℝ) ^ (-2 * α)) ^ k := by
            rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
            congr 1; push_cast; ring
  have hlim_rhs : Tendsto
      (fun N : ℕ ↦ 4 * ε * ∑ k ∈ Finset.range N,
        (2 : ℝ) ^ (-2 * (((M + k : ℕ) : ℝ) * α)) *
          (Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)) ^ 2)
      atTop
      (𝓝 (4 * ε * ∑' k : ℕ, (2 : ℝ) ^ (-2 * (((M + k : ℕ) : ℝ) * α)) *
        (Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)) ^ 2)) :=
    (hsum_rhs.hasSum.tendsto_sum_nat).const_mul (4 * ε)
  simp_rw [hfin_int] at hlim_lhs
  simp_rw [hdiff_eq]
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- **Unlabelled Lemma (`\label{eq:TriEst}`, lines 994–1001)**: for `α ∈ (0, 1)`, `M : ℕ`,
`ε = 2^(-M)`, any `v_k : ℝ`, and any `u ∈ (0, ε)`,
`4^α * ε * u^(2α) ≤ ∫_{v_k - ε}^{v_k + ε} (g_α^M(v) - g_α^M(v - u))^2 dv`. -/
theorem weierstrassHighTail_l2_lower_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (M : ℕ) (v_k : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < (2 : ℝ) ^ (-(M : ℝ))) :
    let ε : ℝ := (2 : ℝ) ^ (-(M : ℝ))
    (4 : ℝ) ^ α * ε * u ^ (2 * α) ≤
      ∫ v in (v_k - ε)..(v_k + ε),
        (weierstrassHighTail α M v - weierstrassHighTail α M (v - u)) ^ 2 := by
  intro ε
  rw [weierstrassHighTail_l2_eq_tsum hα0 M v_k u]
  have hlog_gt : (M : ℝ) < -Real.logb 2 u := by
    have hlt : Real.logb 2 u < -(M : ℝ) := by
      have h2 := Real.logb_lt_logb one_lt_two hu0 hu1
      rwa [Real.logb_rpow two_pos (by norm_num)] at h2
    linarith
  set K : ℕ := ⌊-Real.logb 2 u⌋₊
  have hM_le_K : M ≤ K := Nat.le_floor hlog_gt.le
  have hK_le : (K : ℝ) ≤ -Real.logb 2 u := Nat.floor_le (by linarith)
  have hK_gt : -Real.logb 2 u < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu_lt : u ≤ (2 : ℝ) ^ (-(K : ℝ)) := by
    have hle : Real.logb 2 u ≤ -(K : ℝ) := by linarith
    calc u = (2 : ℝ) ^ (Real.logb 2 u) := (Real.rpow_logb two_pos (by norm_num) hu0).symm
      _ ≤ (2 : ℝ) ^ (-(K : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two hle
  have hu_ge : (2 : ℝ) ^ (-((K : ℝ) + 1)) ≤ u := by
    have hle : -((K : ℝ) + 1) ≤ Real.logb 2 u := by linarith
    calc (2 : ℝ) ^ (-((K : ℝ) + 1))
        ≤ (2 : ℝ) ^ (Real.logb 2 u) := Real.rpow_le_rpow_of_exponent_le one_le_two hle
      _ = u := Real.rpow_logb two_pos (by norm_num) hu0
  have hsum_rhs : Summable fun k : ℕ ↦
      (2 : ℝ) ^ (-2 * (((M + k : ℕ) : ℝ) * α)) *
        (Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)) ^ 2 := by
    have hr_nn : 0 ≤ (2 : ℝ) ^ (-2 * α) := (two_rpow_pos' _).le
    have hr_lt : (2 : ℝ) ^ (-2 * α) < 1 := two_rpow_lt_one_of_neg' (by linarith)
    have hgeom : Summable fun k : ℕ ↦
        (2 : ℝ) ^ (-2 * ((M : ℝ) * α)) * ((2 : ℝ) ^ (-2 * α)) ^ k :=
      (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
    have hsin2 : (Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)) ^ 2 ≤ 1 := by
      simpa using Real.sin_sq_le_one ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)
    calc (2 : ℝ) ^ (-2 * (((M + k : ℕ) : ℝ) * α)) *
          (Real.sin ((2 : ℝ) ^ (((M + k : ℕ) : ℝ) - 1) * Real.pi * u)) ^ 2
        ≤ (2 : ℝ) ^ (-2 * (((M + k : ℕ) : ℝ) * α)) * 1 :=
            mul_le_mul_of_nonneg_left hsin2 (two_rpow_pos' _).le
      _ = (2 : ℝ) ^ (-2 * ((M : ℝ) * α)) * ((2 : ℝ) ^ (-2 * α)) ^ k := by
            rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
            congr 1; push_cast; ring
  have hsingle := hsum_rhs.le_tsum (K - M) (fun k _ ↦ by positivity)
  rw [Nat.add_sub_cancel' hM_le_K] at hsingle
  have harg_le : (2 : ℝ) ^ ((K : ℝ) - 1) * Real.pi * u ≤ Real.pi / 2 := by
    have h1 : (2 : ℝ) ^ ((K : ℝ) - 1) * u ≤ (2 : ℝ) ^ (-1 : ℝ) := by
      calc (2 : ℝ) ^ ((K : ℝ) - 1) * u
          ≤ (2 : ℝ) ^ ((K : ℝ) - 1) * (2 : ℝ) ^ (-(K : ℝ)) :=
              mul_le_mul_of_nonneg_left hu_lt (two_rpow_pos' _).le
        _ = (2 : ℝ) ^ (-1 : ℝ) := by rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [Real.rpow_neg_one] at h1
    nlinarith [Real.pi_pos]
  have hjordan := Real.mul_le_sin (by positivity : 0 ≤ (2 : ℝ) ^ ((K : ℝ) - 1) * Real.pi * u)
    harg_le
  have hjordan' : (2 : ℝ) ^ (K : ℝ) * u ≤
      Real.sin ((2 : ℝ) ^ ((K : ℝ) - 1) * Real.pi * u) := by
    have hsimp :
        2 / Real.pi * ((2 : ℝ) ^ ((K : ℝ) - 1) * Real.pi * u) = (2 : ℝ) ^ (K : ℝ) * u := by
      rw [Real.rpow_sub two_pos, Real.rpow_one]
      field_simp [Real.pi_pos.ne']
    rwa [hsimp] at hjordan
  have hsq_sin : ((2 : ℝ) ^ (K : ℝ) * u) ^ 2 ≤
      (Real.sin ((2 : ℝ) ^ ((K : ℝ) - 1) * Real.pi * u)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hjordan' 2
  have hterm_lower : (4 : ℝ) ^ (α - 1) * u ^ (2 * α) ≤
      (2 : ℝ) ^ (-2 * ((K : ℝ) * α)) *
        (Real.sin ((2 : ℝ) ^ ((K : ℝ) - 1) * Real.pi * u)) ^ 2 := by
    have h2K_ge : (2 : ℝ) ^ (-1 : ℝ) * u⁻¹ ≤ (2 : ℝ) ^ (K : ℝ) := by
      have hinv := mul_le_mul_of_nonneg_left hu_ge (two_rpow_pos' ((K : ℝ))).le
      rw [← Real.rpow_add two_pos, show (K : ℝ) + -((K : ℝ) + 1) = -1 by ring] at hinv
      rw [mul_inv_le_iff₀ hu0]
      exact hinv
    have hpow_ge : ((2 : ℝ) ^ (-1 : ℝ) * u⁻¹) ^ (2 * (1 - α)) ≤
        ((2 : ℝ) ^ (K : ℝ)) ^ (2 * (1 - α)) :=
      Real.rpow_le_rpow (by positivity) h2K_ge (by linarith)
    have hlhs_eq : ((2 : ℝ) ^ (-1 : ℝ) * u⁻¹) ^ (2 * (1 - α)) * u ^ (2 : ℝ) =
        (4 : ℝ) ^ (α - 1) * u ^ (2 * α) := by
      rw [Real.mul_rpow (two_rpow_pos' _).le (inv_nonneg.mpr hu0.le),
        ← Real.rpow_mul two_pos.le, Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le,
        mul_assoc, ← Real.rpow_add hu0]
      have h4 : (4 : ℝ) ^ (α - 1) = (2 : ℝ) ^ (-1 * (2 * (1 - α))) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
        congr 1; ring
      rw [h4]
      congr 2; ring
    have hrhs_eq : ((2 : ℝ) ^ (K : ℝ)) ^ (2 * (1 - α)) * u ^ (2 : ℝ) =
        (2 : ℝ) ^ (-2 * ((K : ℝ) * α)) * ((2 : ℝ) ^ (K : ℝ) * u) ^ 2 := by
      rw [← Real.rpow_mul two_pos.le, Real.rpow_two, mul_pow, ← mul_assoc]
      have h2eq : (2 : ℝ) ^ (-2 * ((K : ℝ) * α)) * ((2 : ℝ) ^ (K : ℝ)) ^ 2 =
          (2 : ℝ) ^ ((K : ℝ) * (2 * (1 - α))) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (K : ℝ)) 2, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      rw [← mul_assoc ((2 : ℝ) ^ (-2 * ((K : ℝ) * α))), h2eq]
      congr 2; ring
    calc (4 : ℝ) ^ (α - 1) * u ^ (2 * α)
        = ((2 : ℝ) ^ (-1 : ℝ) * u⁻¹) ^ (2 * (1 - α)) * u ^ (2 : ℝ) := hlhs_eq.symm
      _ ≤ ((2 : ℝ) ^ (K : ℝ)) ^ (2 * (1 - α)) * u ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_nonneg hu0.le _)
      _ = (2 : ℝ) ^ (-2 * ((K : ℝ) * α)) * ((2 : ℝ) ^ (K : ℝ) * u) ^ 2 := hrhs_eq
      _ ≤ (2 : ℝ) ^ (-2 * ((K : ℝ) * α)) *
            (Real.sin ((2 : ℝ) ^ ((K : ℝ) - 1) * Real.pi * u)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_sin (two_rpow_pos' _).le
  have h4eq : 4 * ε * ((4 : ℝ) ^ (α - 1) * u ^ (2 * α)) = (4 : ℝ) ^ α * ε * u ^ (2 * α) := by
    have h4 : (4 : ℝ) * (4 : ℝ) ^ (α - 1) = (4 : ℝ) ^ α := by
      have h1 : (4 : ℝ) ^ (1 : ℝ) * (4 : ℝ) ^ (α - 1) = (4 : ℝ) ^ α := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]; congr 1; ring
      simpa using h1
    calc 4 * ε * ((4 : ℝ) ^ (α - 1) * u ^ (2 * α))
        = (4 * (4 : ℝ) ^ (α - 1)) * ε * u ^ (2 * α) := by ring
      _ = (4 : ℝ) ^ α * ε * u ^ (2 * α) := by rw [h4]
  rw [← h4eq]
  exact mul_le_mul_of_nonneg_left (hterm_lower.trans hsingle) (by positivity)

end TailL2Estimate

end Papers.arxiv_2206_12161
