module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuijiang Tang, "Several improved adaptive
   mapped weighted essentially non-oscillatory scheme for hyperbolic conservation law",
   arXiv:2209.13087, https://arxiv.org/abs/2209.13087. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno5
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2209_13087.MappedFramework
public import Papers.arxiv_2209_13087.WenoJS
public import Papers.arxiv_2209_13087.WenoJSAsymptotics
public import Papers.arxiv_2209_13087.WenoJSCritical
public import Papers.arxiv_2209_13087.ClassicalMapped
public import Papers.arxiv_2209_13087.AdaptiveAIM
public import Papers.arxiv_2209_13087.AdaptivePM
public import Papers.arxiv_2209_13087.AdaptiveRM
public import Papers.arxiv_2209_13087.Errata

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Fifth-Order WENO Convergence, Adaptive Scaling, and Errata Bridges

Connects the WENO-JS critical-point and regular-point weight asymptotics (`WenoJSAsymptotics` and
`WenoJSCritical`) with every classical and adaptive mapped WENO5 scheme (`ClassicalMapped`,
`AdaptiveAIM`, `AdaptivePM`, `AdaptiveRM`) from `arXiv:2209.13087`, including dynamic
smoothness-ratio scaling `sAPMRM` and `sAIM`, and bridges `Errata` disproofs directly to `gAPMS`,
`gARMS`, and `gARMA`.

## Main declarations

* `Papers.arxiv_2209_13087.weno5JSBeta_shifted_crit_isBigO`,
  `weno5JSBeta_shifted_noncrit_isBigO`, `wenoJSWeight_shifted_crit_isBigO`,
  `wenoJSWeight_smooth_isBigO`: `O(h)` weight convergence at both `x` and `x - h` for regular and
  nondegenerate critical points.
* `Papers.arxiv_2209_13087.wenoM_fifth_order_wenoJS`, ...,
  `wenoARMA_fifth_order_wenoJS`: fifth-order `O(h^5)` accuracy directly on WENO-JS base weights.
* `Papers.arxiv_2209_13087.sAPMRM_smooth_tendsto`, `sAPMRM_shifted_smooth_tendsto`,
  `aimLambda_smooth_tendsto`, `aimLambda_shifted_smooth_tendsto`, `sAIM_smooth_tendsto`,
  `sAIM_shifted_smooth_tendsto`, `gAIMPhi_sAIM_eq_id_of_min_zero`, `gAIM_sAIM_eq_id_of_min_zero`,
  `gAPM_sAPMRM_eq_gPM_of_min_zero`, `wenoAIMPhi_adaptive_fifth_order`,
  `wenoAIM_adaptive_fifth_order`, `wenoAIMS_adaptive_fifth_order`,
  `wenoAIMA_adaptive_fifth_order`, `wenoAPM_adaptive_fifth_order`,
  `wenoAPMS_adaptive_fifth_order`, `wenoAPMA_adaptive_fifth_order`,
  `wenoARM_adaptive_fifth_order`, `wenoARMS_adaptive_fifth_order`,
  `wenoARMA_adaptive_fifth_order`: smooth-limit, discontinuity degeneration, and adaptive
  fifth-order accuracy with dynamic `s(h)`.
* `Papers.arxiv_2209_13087.gAIMS_abs_sub_le_of_le`, `gAIMA_abs_sub_le_gAIM`,
  `gAPM_abs_sub_le_gPM`, `gARM_abs_sub_le_gRM`, `gAPMA_abs_sub_le_gAPMS`,
  `gARMA_abs_sub_le_gARMS`: central-range closeness comparisons.
* `Papers.arxiv_2209_13087.errata_gAPMS_chi1000_not_monotoneOn'`,
  `errata_gARMS_chi1000_not_monotoneOn'`, `errata_gARMS_second_deriv_zero_nonzero'`,
  `errata_gARMA_second_deriv_zero_nonzero'`, `errata_gAPMA_left_further_than_gAPMS`,
  `errata_gARMA_left_further_than_gARMS`.

## Source correspondence

Integrates Sections 2.1–2.6 and 3.1–3.3 of `template.tex`
(`arXiv:2209.13087`).

## Formalization Notes

See `README.md#formalization-notes` and `Errata.lean`.
-/

public section

open Filter Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2209_13087

/-! ### 1. Shifted Critical-Point Asymptotics and Unified Smooth Weight Rate -/

section ShiftedCritical

private theorem pow_isBigO_pow_le {m n : ℕ} (hmn : m ≤ n) :
    (fun h : ℝ ↦ h ^ n) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ m) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  have hlt : |h| < 1 := by simpa [Real.dist_eq] using hh
  simp only [Real.norm_eq_abs, one_mul, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg h) hlt.le hmn

private theorem shift_crit_taylor3 {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 3 f x)
    (hcrit : deriv f x = 0) (c : ℝ) :
    (fun h : ℝ ↦ f (x + c * h) - (f x + c ^ 2 * (iteratedDeriv 2 f x / 2) * h ^ 2))
      =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) := by
  refine (NumericalAnalysis.taylor_shift_isBigO hf c).congr_left fun h ↦ ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, hcrit, Nat.factorial]
  norm_num; ring

private theorem sq_crit_approx5 {a p : ℝ → ℝ}
    (hp : p =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 2))
    (hd : (fun h : ℝ ↦ a h - p h) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3)) :
    (fun h : ℝ ↦ a h ^ 2 - p h ^ 2) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 5) := by
  have ha : a =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) :=
    ((hd.trans (pow_isBigO_pow_le (by decide))).add hp).congr_left fun h ↦ by ring
  have hmul : (fun h : ℝ ↦ (a h - p h) * (a h + p h)) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 5) :=
    (hd.mul (ha.add hp)).trans
      ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 5) (𝓝 0)).congr_left fun h ↦ by ring)
  exact hmul.congr_left fun h ↦ by ring

private theorem shifted_d2_crit_sq {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 3 f x)
    (hcrit : deriv f x = 0) {s₀ s₁ s₂ : ℝ} (hsum : s₀ ^ 2 - 2 * s₁ ^ 2 + s₂ ^ 2 = 2) :
    (fun h : ℝ ↦ (f (x + s₀ * h) - 2 * f (x + s₁ * h) + f (x + s₂ * h)) ^ 2 -
        iteratedDeriv 2 f x ^ 2 * h ^ 4) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 5) := by
  have h0 := shift_crit_taylor3 hf hcrit s₀
  have h1 := shift_crit_taylor3 hf hcrit s₁
  have h2 := shift_crit_taylor3 hf hcrit s₂
  set p := fun h : ℝ ↦ iteratedDeriv 2 f x * h ^ 2
  have hp : p =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) :=
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).const_mul_left (iteratedDeriv 2 f x)
  have hd : (fun h : ℝ ↦ (f (x + s₀ * h) - 2 * f (x + s₁ * h) + f (x + s₂ * h)) - p h)
      =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) := by
    refine ((h0.add (h1.const_mul_left (-2 : ℝ))).add h2).congr_left fun h ↦ ?_
    have e2 : (s₀ ^ 2 - 2 * s₁ ^ 2 + s₂ ^ 2) * (iteratedDeriv 2 f x / 2) * h ^ 2 =
        iteratedDeriv 2 f x * h ^ 2 := by rw [hsum]; ring
    simp only [p]; linarith [e2]
  exact (sq_crit_approx5 hp hd).congr_left fun h ↦ by simp only [p]; ring

private theorem shifted_d1_crit_sq {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 3 f x)
    (hcrit : deriv f x = 0) {a₀ a₁ a₂ s₀ s₁ s₂ : ℝ} (ha : a₀ + a₁ + a₂ = 0)
    (hsq : a₀ * s₀ ^ 2 + a₁ * s₁ ^ 2 + a₂ * s₂ ^ 2 = -4) :
    (fun h : ℝ ↦ (a₀ * f (x + s₀ * h) + a₁ * f (x + s₁ * h) + a₂ * f (x + s₂ * h)) ^ 2 -
        4 * iteratedDeriv 2 f x ^ 2 * h ^ 4) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 5) := by
  have h0 := shift_crit_taylor3 hf hcrit s₀
  have h1 := shift_crit_taylor3 hf hcrit s₁
  have h2 := shift_crit_taylor3 hf hcrit s₂
  set p := fun h : ℝ ↦ -2 * iteratedDeriv 2 f x * h ^ 2
  have hp : p =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) :=
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).const_mul_left (-2 * iteratedDeriv 2 f x)
  have hd : (fun h : ℝ ↦ (a₀ * f (x + s₀ * h) + a₁ * f (x + s₁ * h) + a₂ * f (x + s₂ * h)) - p h)
      =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) := by
    refine (((h0.const_mul_left a₀).add (h1.const_mul_left a₁)).add
      (h2.const_mul_left a₂)).congr_left fun h ↦ ?_
    have e0 : (a₀ + a₁ + a₂) * f x = 0 := by rw [ha]; ring
    have e2 : (a₀ * s₀ ^ 2 + a₁ * s₁ ^ 2 + a₂ * s₂ ^ 2) * (iteratedDeriv 2 f x / 2) * h ^ 2 =
        -2 * iteratedDeriv 2 f x * h ^ 2 := by rw [hsq]; ring
    simp only [p]; linarith [e0, e2]
  exact (sq_crit_approx5 hp hd).congr_left fun h ↦ by simp only [p]; ring

/-- At a critical point `f'(x) = 0`, the shifted Jiang–Shu smoothness indicator at `x - h`
satisfies `β_k(x - h) = (25/12) * f''(x)^2 * h^4 + O(h^5)` for every `k : Fin 3`. -/
theorem weno5JSBeta_shifted_crit_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hcrit : deriv f x = 0) (k : Fin 3) :
    (fun h : ℝ ↦
        NumericalAnalysis.weno5JSBeta k (NumericalAnalysis.weno5Stencil f (x - h) h) -
          (25 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 * h ^ 4) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 5) := by
  have hf3 : ContDiffAt ℝ 3 f x := hf.of_le (by norm_cast)
  fin_cases k
  · have h2 := shifted_d2_crit_sq hf3 hcrit (s₀ := -3) (s₁ := -2) (s₂ := -1) (by norm_num)
    have h1 := shifted_d1_crit_sq hf3 hcrit (a₀ := 1) (a₁ := -4) (a₂ := 3)
      (s₀ := -3) (s₁ := -2) (s₂ := -1) (by norm_num) (by norm_num)
    refine ((h2.const_mul_left (13 / 12 : ℝ)).add (h1.const_mul_left (1 / 4 : ℝ))).congr_left
      fun h ↦ ?_
    simp only [Fin.zero_eta, NumericalAnalysis.weno5JSBeta_zero,
      NumericalAnalysis.weno5Stencil_zero, NumericalAnalysis.weno5Stencil_one,
      NumericalAnalysis.weno5Stencil_two,
      show x + (-3 : ℝ) * h = x - h - 2 * h by ring,
      show x + (-2 : ℝ) * h = x - h - h by ring,
      show x + (-1 : ℝ) * h = x - h by ring]; ring
  · have h2 := shifted_d2_crit_sq hf3 hcrit (s₀ := -2) (s₁ := -1) (s₂ := 0) (by norm_num)
    have h1 := shifted_d1_crit_sq hf3 hcrit (a₀ := -1) (a₁ := 0) (a₂ := 1)
      (s₀ := -2) (s₁ := -1) (s₂ := 0) (by norm_num) (by norm_num)
    refine ((h2.const_mul_left (13 / 12 : ℝ)).add (h1.const_mul_left (1 / 4 : ℝ))).congr_left
      fun h ↦ ?_
    simp only [Fin.mk_one, NumericalAnalysis.weno5JSBeta_one, NumericalAnalysis.weno5Stencil_one,
      NumericalAnalysis.weno5Stencil_two, NumericalAnalysis.weno5Stencil_three,
      show x + (-2 : ℝ) * h = x - h - h by ring,
      show x + (-1 : ℝ) * h = x - h by ring,
      show x + (0 : ℝ) * h = x - h + h by ring]; ring
  · have h2 := shifted_d2_crit_sq hf3 hcrit (s₀ := -1) (s₁ := 0) (s₂ := 1) (by norm_num)
    have h1 := shifted_d1_crit_sq hf3 hcrit (a₀ := -3) (a₁ := 4) (a₂ := -1)
      (s₀ := -1) (s₁ := 0) (s₂ := 1) (by norm_num) (by norm_num)
    refine ((h2.const_mul_left (13 / 12 : ℝ)).add (h1.const_mul_left (1 / 4 : ℝ))).congr_left
      fun h ↦ ?_
    simp only [Fin.reduceFinMk, NumericalAnalysis.weno5JSBeta_two,
      NumericalAnalysis.weno5Stencil_two, NumericalAnalysis.weno5Stencil_three,
      NumericalAnalysis.weno5Stencil_four,
      show x + (-1 : ℝ) * h = x - h by ring,
      show x + (0 : ℝ) * h = x - h + h by ring,
      show x + (1 : ℝ) * h = x - h + 2 * h by ring]; ring

private theorem shift_taylor2 {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    (fun h : ℝ ↦ f (x + c * h) - (f x + c * deriv f x * h)) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 2) := by
  refine (NumericalAnalysis.taylor_shift_isBigO hf c).congr_left fun h ↦ ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]
  norm_num; ring

private theorem shifted_d2_noncrit_sq {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x)
    {s₀ s₁ s₂ : ℝ} (hsum : s₀ - 2 * s₁ + s₂ = 0) :
    (fun h : ℝ ↦ (f (x + s₀ * h) - 2 * f (x + s₁ * h) + f (x + s₂ * h)) ^ 2)
      =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) := by
  have h0 := shift_taylor2 hf s₀
  have h1 := shift_taylor2 hf s₁
  have h2 := shift_taylor2 hf s₂
  have hd : (fun h : ℝ ↦ f (x + s₀ * h) - 2 * f (x + s₁ * h) + f (x + s₂ * h))
      =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 2) := by
    refine ((h0.add (h1.const_mul_left (-2 : ℝ))).add h2).congr_left fun h ↦ ?_
    have e1 : (s₀ - 2 * s₁ + s₂) * deriv f x * h = 0 := by rw [hsum, zero_mul, zero_mul]
    linarith [e1]
  have h4 : (fun h : ℝ ↦ (f (x + s₀ * h) - 2 * f (x + s₁ * h) + f (x + s₂ * h)) ^ 2)
      =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 4) :=
    (hd.mul hd).congr (fun h ↦ by ring) (fun h ↦ by ring)
  exact h4.trans (pow_isBigO_pow_le (by decide))

private theorem shifted_d1_noncrit_sq {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x)
    {a₀ a₁ a₂ s₀ s₁ s₂ : ℝ} (ha : a₀ + a₁ + a₂ = 0)
    (hlin : a₀ * s₀ + a₁ * s₁ + a₂ * s₂ = 2) :
    (fun h : ℝ ↦ (a₀ * f (x + s₀ * h) + a₁ * f (x + s₁ * h) + a₂ * f (x + s₂ * h)) ^ 2 -
        4 * deriv f x ^ 2 * h ^ 2) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) := by
  have h0 := shift_taylor2 hf s₀
  have h1 := shift_taylor2 hf s₁
  have h2 := shift_taylor2 hf s₂
  set p := fun h : ℝ ↦ 2 * deriv f x * h
  have hp : p =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h) :=
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).const_mul_left (2 * deriv f x)
  have hd : (fun h : ℝ ↦ (a₀ * f (x + s₀ * h) + a₁ * f (x + s₁ * h) + a₂ * f (x + s₂ * h)) - p h)
      =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 2) := by
    refine (((h0.const_mul_left a₀).add (h1.const_mul_left a₁)).add
      (h2.const_mul_left a₂)).congr_left fun h ↦ ?_
    have e0 : (a₀ + a₁ + a₂) * f x = 0 := by rw [ha, zero_mul]
    have e1 : (a₀ * s₀ + a₁ * s₁ + a₂ * s₂) * deriv f x * h = 2 * deriv f x * h := by rw [hlin]
    simp only [p]; linarith [e0, e1]
  have h21 : (fun h : ℝ ↦ h ^ 2) =O[𝓝 (0 : ℝ)] (fun h ↦ h) := by
    simpa only [pow_one] using pow_isBigO_pow_le (m := 1) (n := 2) (by decide)
  have haO : (fun h : ℝ ↦ a₀ * f (x + s₀ * h) + a₁ * f (x + s₁ * h) + a₂ * f (x + s₂ * h))
      =O[𝓝 (0 : ℝ)] (fun h ↦ h) :=
    ((hd.trans h21).add hp).congr_left fun h ↦ by ring
  have hmul : (fun h : ℝ ↦
        (a₀ * f (x + s₀ * h) + a₁ * f (x + s₁ * h) + a₂ * f (x + s₂ * h) - p h) *
        (a₀ * f (x + s₀ * h) + a₁ * f (x + s₁ * h) + a₂ * f (x + s₂ * h) + p h))
      =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) :=
    (hd.mul (haO.add hp)).trans
      ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).congr_left fun h ↦ by ring)
  exact hmul.congr_left fun h ↦ by simp only [p]; ring

/-- Away from critical points, the shifted Jiang–Shu smoothness indicator at `x - h` satisfies
`β_k(x - h) = f'(x)^2 * h^2 + O(h^3)` for every `k : Fin 3`. -/
theorem weno5JSBeta_shifted_noncrit_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (k : Fin 3) :
    (fun h : ℝ ↦
        NumericalAnalysis.weno5JSBeta k (NumericalAnalysis.weno5Stencil f (x - h) h) -
          deriv f x ^ 2 * h ^ 2) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) := by
  have hf2 : ContDiffAt ℝ 2 f x := hf.of_le (by norm_cast)
  fin_cases k
  · have h2 := shifted_d2_noncrit_sq hf2 (s₀ := -3) (s₁ := -2) (s₂ := -1) (by norm_num)
    have h1 := shifted_d1_noncrit_sq hf2 (a₀ := 1) (a₁ := -4) (a₂ := 3)
      (s₀ := -3) (s₁ := -2) (s₂ := -1) (by norm_num) (by norm_num)
    refine ((h2.const_mul_left (13 / 12 : ℝ)).add (h1.const_mul_left (1 / 4 : ℝ))).congr_left
      fun h ↦ ?_
    simp only [Fin.zero_eta, NumericalAnalysis.weno5JSBeta_zero,
      NumericalAnalysis.weno5Stencil_zero, NumericalAnalysis.weno5Stencil_one,
      NumericalAnalysis.weno5Stencil_two,
      show x + (-3 : ℝ) * h = x - h - 2 * h by ring,
      show x + (-2 : ℝ) * h = x - h - h by ring,
      show x + (-1 : ℝ) * h = x - h by ring]; ring
  · have h2 := shifted_d2_noncrit_sq hf2 (s₀ := -2) (s₁ := -1) (s₂ := 0) (by norm_num)
    have h1 := shifted_d1_noncrit_sq hf2 (a₀ := -1) (a₁ := 0) (a₂ := 1)
      (s₀ := -2) (s₁ := -1) (s₂ := 0) (by norm_num) (by norm_num)
    refine ((h2.const_mul_left (13 / 12 : ℝ)).add (h1.const_mul_left (1 / 4 : ℝ))).congr_left
      fun h ↦ ?_
    simp only [Fin.mk_one, NumericalAnalysis.weno5JSBeta_one, NumericalAnalysis.weno5Stencil_one,
      NumericalAnalysis.weno5Stencil_two, NumericalAnalysis.weno5Stencil_three,
      show x + (-2 : ℝ) * h = x - h - h by ring,
      show x + (-1 : ℝ) * h = x - h by ring,
      show x + (0 : ℝ) * h = x - h + h by ring]; ring
  · have h2 := shifted_d2_noncrit_sq hf2 (s₀ := -1) (s₁ := 0) (s₂ := 1) (by norm_num)
    have h1 := shifted_d1_noncrit_sq hf2 (a₀ := -3) (a₁ := 4) (a₂ := -1)
      (s₀ := -1) (s₁ := 0) (s₂ := 1) (by norm_num) (by norm_num)
    refine ((h2.const_mul_left (13 / 12 : ℝ)).add (h1.const_mul_left (1 / 4 : ℝ))).congr_left
      fun h ↦ ?_
    simp only [Fin.reduceFinMk, NumericalAnalysis.weno5JSBeta_two,
      NumericalAnalysis.weno5Stencil_two, NumericalAnalysis.weno5Stencil_three,
      NumericalAnalysis.weno5Stencil_four,
      show x + (-1 : ℝ) * h = x - h by ring,
      show x + (0 : ℝ) * h = x - h + h by ring,
      show x + (1 : ℝ) * h = x - h + 2 * h by ring]; ring

/-- Shifted WENO-JS weights at `x - h` also satisfy `ω_k^{JS} - d_k = O(h)` at a nondegenerate
critical point `f'(x) = 0`, `f''(x) ≠ 0` when `ε(h) = O(h^5)`. -/
theorem wenoJSWeight_shifted_crit_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hcrit : deriv f x = 0) (hf'' : iteratedDeriv 2 f x ≠ 0)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    ∀ k : Fin 3,
      (fun h : ℝ ↦ wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f (x - h) h) k -
        NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h) := by
  have hc : 0 < (25 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero hf'')
  have h := (powerWeight_sub_linear_of_expansion (m := 4) (q := 1) hc le_rfl hε
    (fun k ↦ (weno5JSBeta_shifted_crit_isBigO hf hcrit k).mono nhdsWithin_le_nhds)).2
  simpa only [wenoJSWeight_def, pow_one] using h

/-- Unified `O(h)` weight convergence at both `x` and `x - h` for `C^6` functions satisfying
`f'(x) ≠ 0 ∨ f''(x) ≠ 0` when `ε(h) = O(h^5)`. -/
theorem wenoJSWeight_smooth_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (∀ k : Fin 3,
      (fun h : ℝ ↦ wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f x h) k -
        NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h)) ∧
    (∀ k : Fin 3,
      (fun h : ℝ ↦ wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f (x - h) h) k -
        NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h)) := by
  by_cases hf' : deriv f x = 0
  · have hf'' : iteratedDeriv 2 f x ≠ 0 := hsmooth.resolve_left (not_not.mpr hf')
    exact ⟨(wenoJSWeight_crit_isBigO hf hf' hf'' hε).2,
      wenoJSWeight_shifted_crit_isBigO hf hf' hf'' hε⟩
  · have h21 : (fun h : ℝ ↦ h ^ 2) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h) := by
      simpa only [pow_one] using (pow_isBigO_pow_le (m := 1) (n := 2) (by decide)).mono
        (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ : Set ℝ)))
    have h4 : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 4) :=
      hε.trans ((pow_isBigO_pow_le (m := 4) (n := 5) (by decide)).mono nhdsWithin_le_nhds)
    have hpos := (wenoJSWeight_noncrit_isBigO hf hf' h4).2
    have hdiff := wenoJSWeight_noncrit_diff_isBigO hf hf' hε
    have h31 : (fun h : ℝ ↦ h ^ 3) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h) := by
      simpa only [pow_one] using (pow_isBigO_pow_le (m := 1) (n := 3) (by decide)).mono
        (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ : Set ℝ)))
    refine ⟨fun k ↦ (hpos k).trans h21, fun k ↦ ?_⟩
    exact (((hpos k).trans h21).sub ((hdiff k).trans h31)).congr_left fun h ↦ by ring

end ShiftedCritical

/-! ### 2. End-to-End Fifth-Order Accuracy on `wenoJSWeight` -/

section EndToEndWenoJS

open NumericalAnalysis

/-- End-to-end fifth-order `WENO-M` convergence on `wenoJSWeight` at any regular or
nondegenerate critical point of a `C^6` function (`ε(h) = O(h^5)`). -/
theorem wenoM_fifth_order_wenoJS {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gM (weno5LinearWeight k))
            (wenoJSWeight (ε h) (weno5Stencil f x h))) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gM (weno5LinearWeight k))
            (wenoJSWeight (ε h) (weno5Stencil f (x - h) h))) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  let hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  wenoM_fifth_order hf hw.1 hw.2

/-- End-to-end fifth-order `WENO-PM` convergence (`2 ≤ n`) on `wenoJSWeight`. -/
theorem wenoPM_fifth_order_wenoJS {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gPM (weno5LinearWeight k) n)
            (wenoJSWeight (ε h) (weno5Stencil f x h))) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gPM (weno5LinearWeight k) n)
            (wenoJSWeight (ε h) (weno5Stencil f (x - h) h))) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  let hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  wenoPM_fifth_order hf hn hw.1 hw.2

/-- End-to-end fifth-order `WENO-IM` convergence (`0 < A`, `2 ≤ n`) on `wenoJSWeight`. -/
theorem wenoIM_fifth_order_wenoJS {f : ℝ → ℝ} {x A : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hA : 0 < A) {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gIM (weno5LinearWeight k) A n)
            (wenoJSWeight (ε h) (weno5Stencil f x h))) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gIM (weno5LinearWeight k) A n)
            (wenoJSWeight (ε h) (weno5Stencil f (x - h) h))) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  let hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  wenoIM_fifth_order hf hA hn hw.1 hw.2

/-- End-to-end fifth-order `WENO-RM` convergence (`2 ≤ n`, nonzero denominators) on
`wenoJSWeight`. -/
theorem wenoRM_fifth_order_wenoJS {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) {m n τ : ℕ} (hn : 2 ≤ n)
    (hP : ∀ k : Fin 3, rmDenomPoly (weno5LinearWeight k) m n τ (weno5LinearWeight k) ≠ 0)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gRM (weno5LinearWeight k) m n τ)
            (wenoJSWeight (ε h) (weno5Stencil f x h))) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gRM (weno5LinearWeight k) m n τ)
            (wenoJSWeight (ε h) (weno5Stencil f (x - h) h))) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  let hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  wenoRM_fifth_order hf hn hP hw.1 hw.2

/-- End-to-end fifth-order `WENO-RM260` convergence on `wenoJSWeight`. -/
theorem wenoRM260_fifth_order_wenoJS {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gRM (weno5LinearWeight k) 2 6 0)
            (wenoJSWeight (ε h) (weno5Stencil f x h))) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gRM (weno5LinearWeight k) 2 6 0)
            (wenoJSWeight (ε h) (weno5Stencil f (x - h) h))) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  let hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  wenoRM260_fifth_order hf hw.1 hw.2

/-- End-to-end fifth-order `WENO-AIM` convergence on `wenoJSWeight`. -/
theorem wenoAIM_fifth_order_wenoJS {f : ℝ → ℝ} {x s : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hs : 0 < s) {n m : ℕ}
    (hn : Even n) (hn2 : 2 ≤ n) {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAIM (weno5LinearWeight k) s n m)
            (wenoJSWeight (ε h) (weno5Stencil f x h))) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAIM (weno5LinearWeight k) s n m)
            (wenoJSWeight (ε h) (weno5Stencil f (x - h) h))) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  let hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  wenoAIM_fifth_order hf hs hn hn2 hw.1 hw.2

/-- End-to-end fifth-order generalized `WENO-AIMφ` convergence on `wenoJSWeight`. -/
theorem wenoAIMPhi_fifth_order_wenoJS {f : ℝ → ℝ} {x sPos sNeg : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) {n : ℕ}
    {φPos φNeg : Fin 3 → ℝ → ℝ} (hnEven : Even n) (hn2 : 2 ≤ n)
    (hsPos : 0 < sPos) (hsNeg : 0 < sNeg)
    (hφPos : ∀ k : Fin 3, IsGenWidthOperator (φPos k))
    (hφNeg : ∀ k : Fin 3, IsGenWidthOperator (φNeg k))
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAIMPhi (weno5LinearWeight k) sPos n (φPos k))
            (wenoJSWeight (ε h) (weno5Stencil f x h))) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAIMPhi (weno5LinearWeight k) sNeg n (φNeg k))
            (wenoJSWeight (ε h) (weno5Stencil f (x - h) h))) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  let hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  wenoAIMPhi_fifth_order hf hnEven hn2 hsPos hsNeg hφPos hφNeg hw.1 hw.2

/-- End-to-end fifth-order `WENO-AIMS` convergence on `wenoJSWeight` for all `0 ≤ χ`. -/
theorem wenoAIMS_fifth_order_wenoJS {f : ℝ → ℝ} {x χ sPos sNeg : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hχ0 : 0 ≤ χ)
    {n : ℕ} (hn : n ∈ ({4, 6} : Set ℕ)) (hsPos : 0 < sPos) (hsNeg : 0 < sNeg)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAIMPhi (weno5LinearWeight k) sPos n (phiSymm χ 2))
            (wenoJSWeight (ε h) (weno5Stencil f x h))) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAIMPhi (weno5LinearWeight k) sNeg n (phiSymm χ 2))
            (wenoJSWeight (ε h) (weno5Stencil f (x - h) h))) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  let hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  wenoAIMS_fifth_order hf hχ0 hn hsPos hsNeg hw.1 hw.2

/-- End-to-end fifth-order `WENO-AIMA` convergence on `wenoJSWeight`. -/
theorem wenoAIMA_fifth_order_wenoJS {f : ℝ → ℝ} {x χ sPos sNeg : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hχ : -1 < χ) {κ n : ℕ}
    (hκ : 2 ≤ κ) (hnEven : Even n) (hn2 : 2 ≤ n) (hsPos : 0 < sPos) (hsNeg : 0 < sNeg)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAIMPhi (weno5LinearWeight k) sPos n (phiAsymm χ κ))
            (wenoJSWeight (ε h) (weno5Stencil f x h))) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAIMPhi (weno5LinearWeight k) sNeg n (phiAsymm χ κ))
            (wenoJSWeight (ε h) (weno5Stencil f (x - h) h))) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  let hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  wenoAIMA_fifth_order hf hχ hκ hnEven hn2 hsPos hsNeg hw.1 hw.2

/-- End-to-end fifth-order `WENO-APMS` convergence on `wenoJSWeight`. -/
theorem wenoAPMS_fifth_order_wenoJS {f : ℝ → ℝ} {x χ sPos sNeg : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hχ0 : 0 ≤ χ) {n : ℕ}
    (hnEven : Even n) (hn2 : 2 ≤ n) (hsPos : 0 ≤ sPos) (hsNeg : 0 ≤ sNeg)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAPMS (weno5LinearWeight k) sPos n χ)
            (wenoJSWeight (ε h) (weno5Stencil f x h))) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAPMS (weno5LinearWeight k) sNeg n χ)
            (wenoJSWeight (ε h) (weno5Stencil f (x - h) h))) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  let hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  wenoAPMS_fifth_order hf hχ0 hnEven hn2 hsPos hsNeg hw.1 hw.2

/-- End-to-end fifth-order `WENO-APMA` convergence on `wenoJSWeight`. -/
theorem wenoAPMA_fifth_order_wenoJS {f : ℝ → ℝ} {x χ sPos sNeg : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hχ : -1 < χ) {n : ℕ}
    (hnEven : Even n) (hn2 : 2 ≤ n) (hsPos : 0 ≤ sPos) (hsNeg : 0 ≤ sNeg)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAPMA (weno5LinearWeight k) sPos n χ)
            (wenoJSWeight (ε h) (weno5Stencil f x h))) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAPMA (weno5LinearWeight k) sNeg n χ)
            (wenoJSWeight (ε h) (weno5Stencil f (x - h) h))) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  let hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  wenoAPMA_fifth_order hf hχ hnEven hn2 hsPos hsNeg hw.1 hw.2

/-- End-to-end fifth-order `WENO-ARMS` convergence on `wenoJSWeight`. -/
theorem wenoARMS_fifth_order_wenoJS {f : ℝ → ℝ} {x χ sPos sNeg : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hχ0 : 0 ≤ χ)
    (hsPos : 0 ≤ sPos) (hsNeg : 0 ≤ sNeg)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gARMS (weno5LinearWeight k) sPos χ)
            (wenoJSWeight (ε h) (weno5Stencil f x h))) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gARMS (weno5LinearWeight k) sNeg χ)
            (wenoJSWeight (ε h) (weno5Stencil f (x - h) h))) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  let hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  wenoARMS_fifth_order hf hχ0 hsPos hsNeg hw.1 hw.2

/-- End-to-end fifth-order `WENO-ARMA` convergence on `wenoJSWeight`. -/
theorem wenoARMA_fifth_order_wenoJS {f : ℝ → ℝ} {x χ sPos sNeg : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hχ : -1 < χ)
    (hsPos : 0 ≤ sPos) (hsNeg : 0 ≤ sNeg)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gARMA (weno5LinearWeight k) sPos χ)
            (wenoJSWeight (ε h) (weno5Stencil f x h))) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gARMA (weno5LinearWeight k) sNeg χ)
            (wenoJSWeight (ε h) (weno5Stencil f (x - h) h))) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  let hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  wenoARMA_fifth_order hf hχ hsPos hsNeg hw.1 hw.2

end EndToEndWenoJS

/-! ### 3. Dynamic Adaptive Scaling (`sAPMRM`, `aimLambda`) and Fifth-Order Convergence -/

section AdaptiveDynamic

open NumericalAnalysis

/-- Smooth-region convergence of `sAPMRM` on `weno5JSBeta` at `x`: for any `C^6` function with
`f'(x) ≠ 0 ∨ f''(x) ≠ 0` and `εm(h) = O(h^5)`, `sAPMRM c d (β(x)) (εm h) → c * d` along
`𝓝[≠] 0`. -/
theorem sAPMRM_smooth_tendsto {f : ℝ → ℝ} {x c d : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) {εm : ℝ → ℝ}
    (hεm : εm =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    Tendsto (fun h : ℝ ↦ sAPMRM c d (fun k ↦ weno5JSBeta k (weno5Stencil f x h)) (εm h))
      (𝓝[≠] (0 : ℝ)) (𝓝 (c * d)) := by
  by_cases hf' : deriv f x = 0
  · have hf'' : iteratedDeriv 2 f x ≠ 0 := hsmooth.resolve_left (not_not.mpr hf')
    exact sAPMRM_tendsto_of_expansion (m := 4) (mul_pos (by norm_num) (sq_pos_of_ne_zero hf''))
      (fun k ↦ (weno5JSBeta_crit_isBigO hf hf' k).mono nhdsWithin_le_nhds) hεm
  · have h43 : (fun h : ℝ ↦ h ^ 4) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) :=
      (pow_isBigO_pow_le (m := 3) (n := 4) (by decide)).mono nhdsWithin_le_nhds
    have h53 : (fun h : ℝ ↦ h ^ 5) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) :=
      (pow_isBigO_pow_le (m := 3) (n := 5) (by decide)).mono nhdsWithin_le_nhds
    exact sAPMRM_tendsto_of_expansion (m := 2) (sq_pos_of_ne_zero hf')
      (fun k ↦ ((weno5JSBeta_noncrit_isBigO hf k).mono nhdsWithin_le_nhds).trans h43)
      (hεm.trans h53)

/-- Shifted smooth-region convergence of `sAPMRM` on `weno5JSBeta` at `x - h`: for any `C^6`
function with `f'(x) ≠ 0 ∨ f''(x) ≠ 0` and `εm(h) = O(h^5)`,
`sAPMRM c d (β(x - h)) (εm h) → c * d` along `𝓝[≠] 0`. -/
theorem sAPMRM_shifted_smooth_tendsto {f : ℝ → ℝ} {x c d : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) {εm : ℝ → ℝ}
    (hεm : εm =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    Tendsto (fun h : ℝ ↦
        sAPMRM c d (fun k ↦ weno5JSBeta k (weno5Stencil f (x - h) h)) (εm h))
      (𝓝[≠] (0 : ℝ)) (𝓝 (c * d)) := by
  by_cases hf' : deriv f x = 0
  · have hf'' : iteratedDeriv 2 f x ≠ 0 := hsmooth.resolve_left (not_not.mpr hf')
    exact sAPMRM_tendsto_of_expansion (m := 4)
      (mul_pos (by norm_num) (sq_pos_of_ne_zero hf''))
      (fun k ↦ (weno5JSBeta_shifted_crit_isBigO hf hf' k).mono nhdsWithin_le_nhds) hεm
  · have h53 : (fun h : ℝ ↦ h ^ 5) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) :=
      (pow_isBigO_pow_le (m := 3) (n := 5) (by decide)).mono nhdsWithin_le_nhds
    exact sAPMRM_tendsto_of_expansion (m := 2) (sq_pos_of_ne_zero hf')
      (fun k ↦ (weno5JSBeta_shifted_noncrit_isBigO hf k).mono nhdsWithin_le_nhds)
      (hεm.trans h53)

/-- Smooth-region limit `aimLambda (β(x)) (εm h) → 1` along `𝓝[≠] 0` when
`f'(x) ≠ 0 ∨ f''(x) ≠ 0` and `εm(h) = O(h^5)`. -/
theorem aimLambda_smooth_tendsto {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) {εm : ℝ → ℝ}
    (hεm : εm =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    Tendsto (fun h : ℝ ↦ aimLambda (fun k ↦ weno5JSBeta k (weno5Stencil f x h)) (εm h))
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have ht := sAPMRM_smooth_tendsto (c := 1) (d := 1) hf hsmooth hεm
  simp only [one_mul] at ht
  refine ht.congr fun h ↦ ?_
  rw [sAPMRM_eq_mul_aimLambda, one_mul, one_mul]

/-- Shifted smooth-region limit `aimLambda (β(x - h)) (εm h) → 1` along `𝓝[≠] 0` when
`f'(x) ≠ 0 ∨ f''(x) ≠ 0` and `εm(h) = O(h^5)`. -/
theorem aimLambda_shifted_smooth_tendsto {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) {εm : ℝ → ℝ}
    (hεm : εm =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    Tendsto (fun h : ℝ ↦ aimLambda (fun k ↦ weno5JSBeta k (weno5Stencil f (x - h) h)) (εm h))
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have ht := sAPMRM_shifted_smooth_tendsto (c := 1) (d := 1) hf hsmooth hεm
  simp only [one_mul] at ht
  refine ht.congr fun h ↦ ?_
  rw [sAPMRM_eq_mul_aimLambda, one_mul, one_mul]

/-- Smooth-region convergence `sAIM c d (β(x)) (εm h) → c * d⁻¹` along `𝓝[≠] 0`. -/
theorem sAIM_smooth_tendsto {f : ℝ → ℝ} {x c d : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) {εm : ℝ → ℝ}
    (hεm : εm =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    Tendsto (fun h : ℝ ↦ sAIM c d (fun k ↦ weno5JSBeta k (weno5Stencil f x h)) (εm h))
      (𝓝[≠] (0 : ℝ)) (𝓝 (c * d⁻¹)) := by
  simpa [sAIM_def, mul_one] using
    (aimLambda_smooth_tendsto hf hsmooth hεm).const_mul (c * d⁻¹)

/-- Shifted smooth-region convergence `sAIM c d (β(x - h)) (εm h) → c * d⁻¹` along
`𝓝[≠] 0`. -/
theorem sAIM_shifted_smooth_tendsto {f : ℝ → ℝ} {x c d : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) {εm : ℝ → ℝ}
    (hεm : εm =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    Tendsto (fun h : ℝ ↦ sAIM c d (fun k ↦ weno5JSBeta k (weno5Stencil f (x - h) h)) (εm h))
      (𝓝[≠] (0 : ℝ)) (𝓝 (c * d⁻¹)) := by
  simpa [sAIM_def, mul_one] using
    (aimLambda_shifted_smooth_tendsto hf hsmooth hεm).const_mul (c * d⁻¹)

/-- Discontinuity degeneration of `WENO-AIMφ`: when `∀ j, 0 ≤ β j` and `∃ k, β k = 0`,
`gAIMPhi` with `s = sAIM c d β εm` degenerates to the identity mapping (i.e. `WENO-JS`). -/
theorem gAIMPhi_sAIM_eq_id_of_min_zero (c d : ℝ) (n : ℕ) {β : Fin 3 → ℝ} (εm : ℝ)
    (φ : ℝ → ℝ) (ω : ℝ) (hβ : ∀ j : Fin 3, 0 ≤ β j) (hz : ∃ k : Fin 3, β k = 0) :
    gAIMPhi d (sAIM c d β εm) n φ ω = ω := by
  have hs0 : sAIM c d β εm = 0 := by
    have hzero := sAPMRM_eq_zero_of_min_zero 1 1 εm hβ hz
    rw [sAPMRM_eq_mul_aimLambda, one_mul, one_mul] at hzero
    rw [sAIM_def, hzero, mul_zero]
  rw [hs0, gAIMPhi_apply, zero_mul, add_zero]
  by_cases hωd : ω = d
  · subst hωd; simp
  · rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero n (sub_ne_zero.mpr hωd))]
    ring

/-- Discontinuity degeneration of `WENO-AIM`: when `∀ j, 0 ≤ β j` and `∃ k, β k = 0`,
`gAIM` with `s = sAIM c d β εm` degenerates to the identity mapping. -/
theorem gAIM_sAIM_eq_id_of_min_zero (c d : ℝ) (n m : ℕ) {β : Fin 3 → ℝ} (εm : ℝ)
    (ω : ℝ) (hβ : ∀ j : Fin 3, 0 ≤ β j) (hz : ∃ k : Fin 3, β k = 0) :
    gAIM d (sAIM c d β εm) n m ω = ω := by
  have heq : gAIM d (sAIM c d β εm) n m ω =
      gAIMPhi d (sAIM c d β εm) n (fun t ↦ (t * (1 - t)) ^ m) ω := by
    rw [gAIM_def, gAIMPhi_apply]
  rw [heq]
  exact gAIMPhi_sAIM_eq_id_of_min_zero c d n εm (fun t ↦ (t * (1 - t)) ^ m) ω hβ hz

/-- Discontinuity degeneration of `WENO-APM`: when `∀ j, 0 ≤ β j` and `∃ k, β k = 0`,
`gAPM` with `s = sAPMRM c d β εm` collapses to `gPM`. -/
theorem gAPM_sAPMRM_eq_gPM_of_min_zero (c d : ℝ) (n : ℕ) {β : Fin 3 → ℝ} (εm : ℝ)
    (φ : ℝ → ℝ) (ω : ℝ) (hβ : ∀ j : Fin 3, 0 ≤ β j) (hz : ∃ k : Fin 3, β k = 0) :
    gAPM d (sAPMRM c d β εm) n φ ω = gPM d n ω := by
  rw [sAPMRM_eq_zero_of_min_zero c d εm hβ hz, gAPM_zero_s]

private theorem dynamicMappedWeno5_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ} {gPos gNeg : ℝ → Fin 3 → ℝ → ℝ}
    (hgPos : ∀ k : Fin 3,
      (fun h : ℝ ↦ gPos h k (ωPos h k) - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h ^ 3))
    (hgNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ gNeg h k (ωNeg h k) - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h ^ 3)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (gPos h) (ωPos h)) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (gNeg h) (ωNeg h)) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hd_sum : ∑ k : Fin 3, weno5LinearWeight k = 1 := sum_weno5LinearWeight_eq_one
  have h3_0 : Tendsto (fun h : ℝ ↦ h ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : 3 ≠ 0)] using
      ((continuous_pow 3).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hmw : ∀ {ω : ℝ → Fin 3 → ℝ} {g : ℝ → Fin 3 → ℝ → ℝ},
      (∀ k : Fin 3, (fun h : ℝ ↦ g h k (ω h k) - weno5LinearWeight k) =O[𝓝[≠] 0]
        (fun h ↦ h ^ 3)) →
      (∀ᶠ h in 𝓝[≠] 0, ∑ k : Fin 3, mappedWeights (g h) (ω h) k = 1) ∧
        ∀ k : Fin 3, (fun h : ℝ ↦ mappedWeights (g h) (ω h) k - weno5LinearWeight k)
          =O[𝓝[≠] 0] (fun h ↦ h ^ 3) := by
    intro ω g hg
    have hsum_tend : Tendsto (fun h : ℝ ↦ ∑ j : Fin 3, g h j (ω h j)) (𝓝[≠] 0) (𝓝 1) := by
      have hj : ∀ j : Fin 3,
          Tendsto (fun h : ℝ ↦ g h j (ω h j)) (𝓝[≠] 0) (𝓝 (weno5LinearWeight j)) := fun j ↦ by
        simpa using ((hg j).trans_tendsto h3_0).add_const (weno5LinearWeight j)
      have h3 := ((hj 0).add (hj 1)).add (hj 2)
      have hd3 : weno5LinearWeight 0 + weno5LinearWeight 1 + weno5LinearWeight 2 = 1 := by
        simpa [Fin.sum_univ_three] using hd_sum
      rw [hd3] at h3
      simpa [Fin.sum_univ_three] using h3
    have hhalf : ∀ᶠ h in 𝓝[≠] 0, (1 / 2 : ℝ) < ∑ j : Fin 3, g h j (ω h j) :=
      hsum_tend (Ioi_mem_nhds (by norm_num))
    refine ⟨hhalf.mono fun h hh ↦ sum_mappedWeights_eq_one (by linarith), fun k ↦ ?_⟩
    have hnum : (fun h : ℝ ↦ (g h k (ω h k) - weno5LinearWeight k) -
        weno5LinearWeight k * ∑ j : Fin 3, (g h j (ω h j) - weno5LinearWeight j))
        =O[𝓝[≠] 0] (fun h ↦ h ^ 3) :=
      (hg k).sub ((((hg 0).add (hg 1)).add (hg 2)).congr_left
        (fun h ↦ (Fin.sum_univ_three (fun j ↦ g h j (ω h j) - weno5LinearWeight j)).symm)
        |>.const_mul_left (weno5LinearWeight k))
    rw [Asymptotics.isBigO_iff] at hnum ⊢
    obtain ⟨C, hC⟩ := hnum
    refine ⟨2 * C, ?_⟩
    filter_upwards [hC, hhalf] with h hnh hsh
    have hs_ne : ∑ j : Fin 3, g h j (ω h j) ≠ 0 := by linarith
    have heq : mappedWeights (g h) (ω h) k - weno5LinearWeight k =
        ((g h k (ω h k) - weno5LinearWeight k) -
          weno5LinearWeight k * ∑ j : Fin 3, (g h j (ω h j) - weno5LinearWeight j)) /
          ∑ j : Fin 3, g h j (ω h j) := by
      rw [mappedWeights_def, Finset.sum_sub_distrib, hd_sum]
      field_simp [hs_ne]; ring
    rw [heq, Real.norm_eq_abs, abs_div,
      abs_of_pos (show (0 : ℝ) < ∑ j : Fin 3, g h j (ω h j) by linarith)]
    simp only [Real.norm_eq_abs] at hnh ⊢
    calc |g h k (ω h k) - weno5LinearWeight k -
            weno5LinearWeight k * ∑ j : Fin 3, (g h j (ω h j) - weno5LinearWeight j)| /
          ∑ j : Fin 3, g h j (ω h j)
        ≤ |g h k (ω h k) - weno5LinearWeight k -
            weno5LinearWeight k * ∑ j : Fin 3, (g h j (ω h j) - weno5LinearWeight j)| /
            (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
      _ ≤ 2 * (C * |h ^ 3|) := by linarith
      _ = 2 * C * |h ^ 3| := by ring
  have hP := hmw hgPos
  have hN := hmw hgNeg
  exact weno5_sufficient_cond_cube hf hP.1 hN.1 hP.2 hN.2

private theorem uniform_rational_isBigO {d : ℝ} {n : ℕ} {D : ℝ → ℝ → ℝ} {ω : ℝ → ℝ}
    (hn : 2 ≤ n)
    (hω : (fun h : ℝ ↦ ω h - d) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h))
    (hlow : ∃ m > 0, ∀ᶠ h in 𝓝[≠] (0 : ℝ), m ≤ |D h (ω h)|) :
    (fun h : ℝ ↦ rationalMapping d n (D h) (ω h) - d) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
  obtain ⟨m, hm, hD⟩ := hlow
  have hpow : (fun h : ℝ ↦ (ω h - d) ^ (n + 1)) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ (n + 1)) :=
    hω.pow (n + 1)
  have h3 : (fun h : ℝ ↦ h ^ (n + 1)) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) :=
    (pow_isBigO_pow_le (by omega)).mono nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hpow.trans h3)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C / m, ?_⟩
  filter_upwards [hC, hD] with h hc hd
  rw [rationalMapping_def, add_sub_cancel_left, Real.norm_eq_abs, abs_div]
  simp only [Real.norm_eq_abs] at hc ⊢
  calc |(ω h - d) ^ (n + 1)| / |D h (ω h)|
      ≤ (C * |h ^ 3|) / |D h (ω h)| := div_le_div_of_nonneg_right hc (abs_nonneg _)
    _ ≤ (C * |h ^ 3|) / m := div_le_div_of_nonneg_left ((abs_nonneg _).trans hc) hm hd
    _ = C / m * |h ^ 3| := by ring

private theorem aimPhi_dynamic_isBigO {d L : ℝ} {n : ℕ} (hnEven : Even n) (hn2 : 2 ≤ n)
    (hL : 0 < L) {s ω φ : ℝ → ℝ} (hs : Tendsto s (𝓝[≠] (0 : ℝ)) (𝓝 L))
    (hφc : ContinuousAt φ d) (hφd : 0 < φ d)
    (hω : (fun h : ℝ ↦ ω h - d) =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h)) :
    (fun h : ℝ ↦ rationalMapping d n (fun t ↦ (t - d) ^ n + s h * φ t) (ω h) - d)
      =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 3) := by
  have h1_tend : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hω_t : Tendsto ω (𝓝[≠] (0 : ℝ)) (𝓝 d) := by
    simpa using (hω.trans_tendsto h1_tend).add_const d
  have hprod : Tendsto (fun h : ℝ ↦ s h * φ (ω h)) (𝓝[≠] (0 : ℝ)) (𝓝 (L * φ d)) :=
    hs.mul (hφc.tendsto.comp hω_t)
  have hm : 0 < L * φ d / 2 := half_pos (mul_pos hL hφd)
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), L * φ d / 2 ≤ s h * φ (ω h) :=
    hprod (le_mem_nhds (by linarith))
  refine uniform_rational_isBigO hn2 hω ⟨L * φ d / 2, hm, ?_⟩
  filter_upwards [hev] with h hh
  have hpow : 0 ≤ (ω h - d) ^ n := hnEven.pow_nonneg _
  have hpos : L * φ d / 2 ≤ (ω h - d) ^ n + s h * φ (ω h) := by linarith
  rwa [abs_of_pos (lt_of_lt_of_le hm hpos)]

/-- Dynamic-scaling fifth-order accuracy of generalized `WENO-AIMφ` with adaptive `sAIM`. -/
theorem wenoAIMPhi_adaptive_fifth_order {f : ℝ → ℝ} {x c : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hc : 0 < c) {n : ℕ}
    (hnEven : Even n) (hn2 : 2 ≤ n) {φPos φNeg : Fin 3 → ℝ → ℝ}
    (hφPos : ∀ k : Fin 3, IsGenWidthOperator (φPos k))
    (hφNeg : ∀ k : Fin 3, IsGenWidthOperator (φNeg k))
    {ε εm : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5))
    (hεm : εm =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAIMPhi (weno5LinearWeight k)
              (sAIM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f x h)) (εm h))
              n (φPos k)) (wenoJSWeight (ε h) (weno5Stencil f x h))) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAIMPhi (weno5LinearWeight k)
              (sAIM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f (x - h) h))
                (εm h)) n (φNeg k))
              (wenoJSWeight (ε h) (weno5Stencil f (x - h) h))) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  have hbound : ∀ (ω : ℝ → Fin 3 → ℝ) (st : ℝ → Fin 5 → ℝ) (φ : Fin 3 → ℝ → ℝ),
      (∀ k : Fin 3, (fun h : ℝ ↦ ω h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) →
      (∀ k : Fin 3,
        Tendsto (fun h ↦ sAIM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (st h)) (εm h))
          (𝓝[≠] 0) (𝓝 (c * (weno5LinearWeight k)⁻¹))) →
      (∀ k : Fin 3, IsGenWidthOperator (φ k)) →
      ∀ k : Fin 3, (fun h : ℝ ↦ gAIMPhi (weno5LinearWeight k)
          (sAIM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (st h)) (εm h))
          n (φ k) (ω h k) - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h ^ 3) := by
    intro ω st φ hω hs hφ k
    have hd : weno5LinearWeight k ∈ Ioo (0 : ℝ) 1 := by fin_cases k <;> norm_num
    have hL : 0 < c * (weno5LinearWeight k)⁻¹ := mul_pos hc (inv_pos.mpr hd.1)
    have hgk := hφ k
    rw [IsGenWidthOperator_def] at hgk
    have hφc : ContinuousAt (φ k) (weno5LinearWeight k) :=
      hgk.1.continuousAt (Icc_mem_nhds hd.1 hd.2)
    have hφd : 0 < φ k (weno5LinearWeight k) := hgk.2.1 _ hd
    simp_rw [gAIMPhi_def]
    exact aimPhi_dynamic_isBigO hnEven hn2 hL (hs k) hφc hφd (hω k)
  exact dynamicMappedWeno5_fifth_order hf
    (hbound _ (fun h ↦ weno5Stencil f x h) φPos hw.1
      (fun _ ↦ sAIM_smooth_tendsto hf hsmooth hεm) hφPos)
    (hbound _ (fun h ↦ weno5Stencil f (x - h) h) φNeg hw.2
      (fun _ ↦ sAIM_shifted_smooth_tendsto hf hsmooth hεm) hφNeg)

/-- Dynamic-scaling fifth-order accuracy of `WENO-AIM` with adaptive `sAIM`. -/
theorem wenoAIM_adaptive_fifth_order {f : ℝ → ℝ} {x c : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hc : 0 < c) {n m : ℕ}
    (hnEven : Even n) (hn2 : 2 ≤ n)
    {ε εm : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5))
    (hεm : εm =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAIM (weno5LinearWeight k)
              (sAIM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f x h)) (εm h))
              n m) (wenoJSWeight (ε h) (weno5Stencil f x h))) (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAIM (weno5LinearWeight k)
              (sAIM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f (x - h) h))
                (εm h)) n m)
              (wenoJSWeight (ε h) (weno5Stencil f (x - h) h))) (weno5Stencil f (x - h) h)) / h -
          deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  have hbound : ∀ (ω : ℝ → Fin 3 → ℝ) (st : ℝ → Fin 5 → ℝ),
      (∀ k : Fin 3, (fun h : ℝ ↦ ω h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) →
      (∀ k : Fin 3,
        Tendsto (fun h ↦ sAIM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (st h)) (εm h))
          (𝓝[≠] 0) (𝓝 (c * (weno5LinearWeight k)⁻¹))) →
      ∀ k : Fin 3, (fun h : ℝ ↦ gAIM (weno5LinearWeight k)
          (sAIM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (st h)) (εm h))
          n m (ω h k) - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h ^ 3) := by
    intro ω st hω hs k
    have hd : weno5LinearWeight k ∈ Ioo (0 : ℝ) 1 := by fin_cases k <;> norm_num
    have hL : 0 < c * (weno5LinearWeight k)⁻¹ := mul_pos hc (inv_pos.mpr hd.1)
    have hφd : 0 < (weno5LinearWeight k * (1 - weno5LinearWeight k)) ^ m :=
      pow_pos (mul_pos hd.1 (sub_pos.mpr hd.2)) m
    have hφc : ContinuousAt (fun t : ℝ ↦ (t * (1 - t)) ^ m) (weno5LinearWeight k) :=
      ((continuous_id.mul (continuous_const.sub continuous_id)).pow m).continuousAt
    exact (aimPhi_dynamic_isBigO hnEven hn2 hL (hs k) hφc hφd (hω k)).congr_left
      fun h ↦ by rw [gAIM_def, rationalMapping_def]
  exact dynamicMappedWeno5_fifth_order hf
    (hbound _ (fun h ↦ weno5Stencil f x h) hw.1
      (fun _ ↦ sAIM_smooth_tendsto hf hsmooth hεm))
    (hbound _ (fun h ↦ weno5Stencil f (x - h) h) hw.2
      (fun _ ↦ sAIM_shifted_smooth_tendsto hf hsmooth hεm))

/-- Dynamic-scaling fifth-order accuracy of `WENO-AIMS` with adaptive `sAIM` (`κ = 2`). -/
theorem wenoAIMS_adaptive_fifth_order {f : ℝ → ℝ} {x c χ : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hc : 0 < c) (hχ0 : 0 ≤ χ)
    {n : ℕ} (hnEven : Even n) (hn2 : 2 ≤ n)
    {ε εm : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5))
    (hεm : εm =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAIMPhi (weno5LinearWeight k)
              (sAIM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f x h)) (εm h))
              n (phiSymm χ 2)) (wenoJSWeight (ε h) (weno5Stencil f x h)))
            (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAIMPhi (weno5LinearWeight k)
              (sAIM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f (x - h) h))
                (εm h)) n (phiSymm χ 2))
              (wenoJSWeight (ε h) (weno5Stencil f (x - h) h)))
            (weno5Stencil f (x - h) h)) / h - deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  let hgen := phiSymm_isGenWidthOperator hχ0 (κ := 2) le_rfl
  wenoAIMPhi_adaptive_fifth_order hf hsmooth hc hnEven hn2 (fun _ ↦ hgen) (fun _ ↦ hgen)
    hε hεm

/-- Dynamic-scaling fifth-order accuracy of `WENO-AIMA` with adaptive `sAIM`. -/
theorem wenoAIMA_adaptive_fifth_order {f : ℝ → ℝ} {x c χ : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hc : 0 < c) (hχ : -1 < χ)
    {κ n : ℕ} (hκ : 2 ≤ κ) (hnEven : Even n) (hn2 : 2 ≤ n)
    {ε εm : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5))
    (hεm : εm =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAIMPhi (weno5LinearWeight k)
              (sAIM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f x h)) (εm h))
              n (phiAsymm χ κ)) (wenoJSWeight (ε h) (weno5Stencil f x h)))
            (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAIMPhi (weno5LinearWeight k)
              (sAIM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f (x - h) h))
                (εm h)) n (phiAsymm χ κ))
              (wenoJSWeight (ε h) (weno5Stencil f (x - h) h)))
            (weno5Stencil f (x - h) h)) / h - deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  let hgen := phiAsymm_isGenWidthOperator hχ hκ
  wenoAIMPhi_adaptive_fifth_order hf hsmooth hc hnEven hn2 (fun _ ↦ hgen) (fun _ ↦ hgen)
    hε hεm

private lemma phiAsymm_two_nonneg {χ : ℝ} (hχ : -1 < χ) :
    ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ phiAsymm χ 2 ω := fun ω hω ↦ by
  rw [phiAsymm_def]
  have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2
  have h1χ : 0 ≤ 1 + χ := by linarith
  have hω0 : 0 ≤ ω := hω.1
  have h1 : 0 ≤ 1 + χ * ω := by
    rw [show 1 + χ * ω = (1 - ω) + (1 + χ) * ω by ring]; positivity
  exact mul_nonneg h1 (sq_nonneg _)

private theorem pmDenom_uniform_lower {n : ℕ} (hnEven : Even n) (k : Fin 3) :
    ∃ δ > 0, ∃ m > 0, ∀ ω : ℝ, |ω - weno5LinearWeight k| < δ →
      m ≤ pmDenom (weno5LinearWeight k) n ω := by
  have hd : weno5LinearWeight k ∈ Ioo (0 : ℝ) 1 := by fin_cases k <;> norm_num
  let d := weno5LinearWeight k
  let m : ℝ := min (d ^ n / (n + 2 : ℝ)) ((1 - d) ^ n / (n + 2 : ℝ))
  have hd0 : 0 < d := hd.1
  have hd1 : 0 < 1 - d := sub_pos.mpr hd.2
  have hm : 0 < m := lt_min (div_pos (pow_pos hd0 n) (by positivity))
    (div_pos (pow_pos hd1 n) (by positivity))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Icc_mem_nhds hd.1 hd.2)
  refine ⟨δ, hδ, m, hm, fun ω hω ↦ ?_⟩
  change m ≤ pmDenom d n ω
  have hω_icc : ω ∈ Icc (0 : ℝ) 1 := hsub (by simpa [Real.dist_eq] using hω)
  by_cases hle : ω ≤ d
  · rw [pmDenom_def, pmC1_def, pmC2_def]
    simp only [hle, ↓reduceIte, hnEven.neg_one_pow, one_mul]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hmul : (n + 1 : ℝ) / d ^ (n + 1) * (ω + d / (n + 1 : ℝ)) =
        ((n + 1 : ℝ) * ω + d) / d ^ (n + 1) := by field_simp [hn1]
    rw [hmul, inv_div]
    have hdp : 0 < (n + 1 : ℝ) * ω + d := by positivity [hd0, hω_icc.1]
    have hdl : (n + 1 : ℝ) * ω + d ≤ (n + 2 : ℝ) * d := by nlinarith
    refine (min_le_left _ _).trans ?_
    rw [show d ^ n / (n + 2 : ℝ) = d ^ (n + 1) / ((n + 2 : ℝ) * d) by
      rw [pow_succ]; field_simp [hd0.ne']]
    exact div_le_div_of_nonneg_left (by positivity [hd0]) hdp hdl
  · have hlt : d < ω := not_le.mp hle
    rw [pmDenom_def, pmC1_def, pmC2_def]
    simp only [not_le.mpr hlt, ↓reduceIte]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hmul : -((n + 1 : ℝ) / (1 - d) ^ (n + 1)) * (ω + (d - (n + 2 : ℝ)) / (n + 1 : ℝ)) =
        ((n + 1 : ℝ) * (1 - ω) + (1 - d)) / (1 - d) ^ (n + 1) := by field_simp [hn1]; ring
    rw [hmul, inv_div]
    have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω_icc.2
    have hdp : 0 < (n + 1 : ℝ) * (1 - ω) + (1 - d) := by positivity
    have hdl : (n + 1 : ℝ) * (1 - ω) + (1 - d) ≤ (n + 2 : ℝ) * (1 - d) := by nlinarith
    refine (min_le_right _ _).trans ?_
    rw [show (1 - d) ^ n / (n + 2 : ℝ) = (1 - d) ^ (n + 1) / ((n + 2 : ℝ) * (1 - d)) by
      rw [pow_succ]; field_simp [hd1.ne']]
    exact div_le_div_of_nonneg_left (by positivity) hdp hdl

/-- Dynamic-scaling fifth-order accuracy of `WENO-APM` (`gAPM` with `s = sAPMRM c d_k β εm`)
for any `0 ≤ c`, `0 ≤ εm`, even `2 ≤ n`, and nonnegative local operators `φPos, φNeg`. -/
theorem wenoAPM_adaptive_fifth_order {f : ℝ → ℝ} {x c : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hc : 0 ≤ c) {n : ℕ}
    (hnEven : Even n) (hn2 : 2 ≤ n) {φPos φNeg : Fin 3 → ℝ → ℝ}
    (hφPos : ∀ k : Fin 3, ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ φPos k ω)
    (hφNeg : ∀ k : Fin 3, ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ φNeg k ω)
    {ε εm : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5))
    (hεm : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 0 ≤ εm h) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAPM (weno5LinearWeight k)
              (sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f x h))
                (εm h)) n (φPos k)) (wenoJSWeight (ε h) (weno5Stencil f x h)))
            (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAPM (weno5LinearWeight k)
              (sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f (x - h) h))
                (εm h)) n (φNeg k))
              (wenoJSWeight (ε h) (weno5Stencil f (x - h) h)))
            (weno5Stencil f (x - h) h)) / h - deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  have hs_nn : ∀ (st : ℝ → Fin 5 → ℝ) (k : Fin 3), ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      0 ≤ sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (st h)) (εm h) :=
    fun st k ↦ hεm.mono fun h h0 ↦ sAPMRM_nonneg hc (weno5LinearWeight_pos k).le
      (fun j ↦ weno5JSBeta_nonneg j (st h)) h0
  have h1_tend : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hbound : ∀ (ω : ℝ → Fin 3 → ℝ) (st : ℝ → Fin 5 → ℝ) (φ : Fin 3 → ℝ → ℝ),
      (∀ k : Fin 3, (fun h : ℝ ↦ ω h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) →
      (∀ k : Fin 3, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ φ k v) →
      ∀ k : Fin 3, (fun h : ℝ ↦ gAPM (weno5LinearWeight k)
          (sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (st h)) (εm h))
          n (φ k) (ω h k) - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h ^ 3) := by
    intro ω st φ hω hφ k
    obtain ⟨δ, hδ, m, hm, hlow⟩ := pmDenom_uniform_lower hnEven k
    have hd : weno5LinearWeight k ∈ Ioo (0 : ℝ) 1 := by fin_cases k <;> norm_num
    obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.mp (Icc_mem_nhds hd.1 hd.2)
    have hω_t : Tendsto (fun h ↦ ω h k) (𝓝[≠] 0) (𝓝 (weno5LinearWeight k)) := by
      simpa using ((hω k).trans_tendsto h1_tend).add_const (weno5LinearWeight k)
    have hev1 : ∀ᶠ h in 𝓝[≠] 0, |ω h k - weno5LinearWeight k| < δ :=
      hω_t (by simpa [Real.dist_eq] using Metric.ball_mem_nhds (weno5LinearWeight k) hδ)
    have hev2 : ∀ᶠ h in 𝓝[≠] 0, ω h k ∈ Icc (0 : ℝ) 1 :=
      hω_t (mem_of_superset (Metric.ball_mem_nhds (weno5LinearWeight k) hδ') fun v hv ↦ hsub hv)
    simp_rw [gAPM_def]
    refine uniform_rational_isBigO hn2 (hω k) ⟨m, hm, ?_⟩
    filter_upwards [hev1, hev2, hs_nn st k] with h h1 h2 hs0
    have hpos : m ≤ pmDenom (weno5LinearWeight k) n (ω h k) +
        sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (st h)) (εm h) * φ k (ω h k) := by
      have := mul_nonneg hs0 (hφ k (ω h k) h2)
      linarith [hlow (ω h k) h1]
    rw [abs_of_pos (lt_of_lt_of_le hm hpos)]
    exact hpos
  exact dynamicMappedWeno5_fifth_order hf
    (hbound _ (fun h ↦ weno5Stencil f x h) φPos hw.1 hφPos)
    (hbound _ (fun h ↦ weno5Stencil f (x - h) h) φNeg hw.2 hφNeg)

/-- Dynamic-scaling fifth-order accuracy of `WENO-APMS` with adaptive `sAPMRM`. -/
theorem wenoAPMS_adaptive_fifth_order {f : ℝ → ℝ} {x c χ : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hc : 0 ≤ c) (hχ0 : 0 ≤ χ)
    {n : ℕ} (hnEven : Even n) (hn2 : 2 ≤ n)
    {ε εm : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5))
    (hεm : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 0 ≤ εm h) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAPMS (weno5LinearWeight k)
              (sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f x h))
                (εm h)) n χ) (wenoJSWeight (ε h) (weno5Stencil f x h)))
            (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAPMS (weno5LinearWeight k)
              (sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f (x - h) h))
                (εm h)) n χ)
              (wenoJSWeight (ε h) (weno5Stencil f (x - h) h)))
            (weno5Stencil f (x - h) h)) / h - deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  simp only [show ∀ d s χ, gAPMS d s n χ = gAPM d s n (phiSymm χ 2) from
    fun _ _ _ ↦ funext (gAPMS_def _ _ n _)]
  exact wenoAPM_adaptive_fifth_order hf hsmooth hc hnEven hn2
    (fun _ ω _ ↦ by rw [phiSymm_def]; positivity)
    (fun _ ω _ ↦ by rw [phiSymm_def]; positivity) hε hεm

/-- Dynamic-scaling fifth-order accuracy of `WENO-APMA` with adaptive `sAPMRM`. -/
theorem wenoAPMA_adaptive_fifth_order {f : ℝ → ℝ} {x c χ : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hc : 0 ≤ c) (hχ : -1 < χ)
    {n : ℕ} (hnEven : Even n) (hn2 : 2 ≤ n)
    {ε εm : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5))
    (hεm : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 0 ≤ εm h) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAPMA (weno5LinearWeight k)
              (sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f x h))
                (εm h)) n χ) (wenoJSWeight (ε h) (weno5Stencil f x h)))
            (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAPMA (weno5LinearWeight k)
              (sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f (x - h) h))
                (εm h)) n χ)
              (wenoJSWeight (ε h) (weno5Stencil f (x - h) h)))
            (weno5Stencil f (x - h) h)) / h - deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  simp only [show ∀ d s χ, gAPMA d s n χ = gAPM d s n (phiAsymm χ 2) from
    fun _ _ _ ↦ funext (gAPMA_def _ _ n _)]
  exact wenoAPM_adaptive_fifth_order hf hsmooth hc hnEven hn2
    (fun _ ↦ phiAsymm_two_nonneg hχ) (fun _ ↦ phiAsymm_two_nonneg hχ) hε hεm

/-- Dynamic-scaling fifth-order accuracy of `WENO-ARM` with adaptive `sAPMRM`
(`m = 2`, `n = 6`, `τ = 0`). -/
theorem wenoARM_adaptive_fifth_order {f : ℝ → ℝ} {x c : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hc : 0 ≤ c)
    {φPos φNeg : Fin 3 → ℝ → ℝ}
    (hφPos : ∀ k : Fin 3, ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ φPos k ω)
    (hφNeg : ∀ k : Fin 3, ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ φNeg k ω)
    {ε εm : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5))
    (hεm : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 0 ≤ εm h) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gARM (weno5LinearWeight k) 2 6 0
              (sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f x h))
                (εm h)) (φPos k)) (wenoJSWeight (ε h) (weno5Stencil f x h)))
            (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gARM (weno5LinearWeight k) 2 6 0
              (sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f (x - h) h))
                (εm h)) (φNeg k))
              (wenoJSWeight (ε h) (weno5Stencil f (x - h) h)))
            (weno5Stencil f (x - h) h)) / h - deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hw := wenoJSWeight_smooth_isBigO hf hsmooth hε
  have hs_nn : ∀ (st : ℝ → Fin 5 → ℝ) (k : Fin 3), ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      0 ≤ sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (st h)) (εm h) :=
    fun st k ↦ hεm.mono fun h h0 ↦ sAPMRM_nonneg hc (weno5LinearWeight_pos k).le
      (fun j ↦ weno5JSBeta_nonneg j (st h)) h0
  have h1_tend : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hbound : ∀ (ω : ℝ → Fin 3 → ℝ) (st : ℝ → Fin 5 → ℝ) (φ : Fin 3 → ℝ → ℝ),
      (∀ k : Fin 3, (fun h : ℝ ↦ ω h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) →
      (∀ k : Fin 3, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ φ k v) →
      ∀ k : Fin 3, (fun h : ℝ ↦ gARM (weno5LinearWeight k) 2 6 0
          (sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (st h)) (εm h))
          (φ k) (ω h k) - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h ^ 3) := by
    intro ω st φ hω hφ k
    have hd : weno5LinearWeight k ∈ Ioo (0 : ℝ) 1 := by fin_cases k <;> norm_num
    have hm : 0 < rmDenomPoly (weno5LinearWeight k) 2 6 0 (weno5LinearWeight k) / 2 :=
      half_pos (rm260_denom_pos k (Ioo_subset_Icc_self hd))
    have hcont : ContinuousAt (rmDenomPoly (weno5LinearWeight k) 2 6 0) (weno5LinearWeight k) := by
      rw [show rmDenomPoly (weno5LinearWeight k) 2 6 0 = fun t ↦
          ∑ i ∈ Finset.range (2 + 0 + 2), rmCoeff (weno5LinearWeight k) 2 6 0 i * t ^ i from
        funext (rmDenomPoly_def (weno5LinearWeight k) 2 6 0)]
      fun_prop
    have hω_t : Tendsto (fun h ↦ ω h k) (𝓝[≠] 0) (𝓝 (weno5LinearWeight k)) := by
      simpa using ((hω k).trans_tendsto h1_tend).add_const (weno5LinearWeight k)
    have hev1 : ∀ᶠ h in 𝓝[≠] 0,
        rmDenomPoly (weno5LinearWeight k) 2 6 0 (weno5LinearWeight k) / 2 ≤
          rmDenomPoly (weno5LinearWeight k) 2 6 0 (ω h k) :=
      (hcont.tendsto.comp hω_t) (le_mem_nhds (by linarith))
    obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.mp (Icc_mem_nhds hd.1 hd.2)
    have hev2 : ∀ᶠ h in 𝓝[≠] 0, ω h k ∈ Icc (0 : ℝ) 1 :=
      hω_t (mem_of_superset (Metric.ball_mem_nhds (weno5LinearWeight k) hδ') fun v hv ↦ hsub hv)
    simp_rw [gARM_def]
    refine uniform_rational_isBigO (n := 6) (by decide) (hω k)
      ⟨rmDenomPoly (weno5LinearWeight k) 2 6 0 (weno5LinearWeight k) / 2, hm, ?_⟩
    filter_upwards [hev1, hev2, hs_nn st k] with h h1 h2 hs0
    have hpos : rmDenomPoly (weno5LinearWeight k) 2 6 0 (weno5LinearWeight k) / 2 ≤
        rmDenomPoly (weno5LinearWeight k) 2 6 0 (ω h k) +
          sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (st h)) (εm h) *
            φ k (ω h k) := by
      have := mul_nonneg hs0 (hφ k (ω h k) h2)
      linarith
    rw [abs_of_pos (lt_of_lt_of_le hm hpos)]
    exact hpos
  exact dynamicMappedWeno5_fifth_order hf
    (hbound _ (fun h ↦ weno5Stencil f x h) φPos hw.1 hφPos)
    (hbound _ (fun h ↦ weno5Stencil f (x - h) h) φNeg hw.2 hφNeg)

/-- Dynamic-scaling fifth-order accuracy of `WENO-ARMS` with adaptive `sAPMRM`
(`m = 2`, `n = 6`, `τ = 0`, `κ = 2`). -/
theorem wenoARMS_adaptive_fifth_order {f : ℝ → ℝ} {x c χ : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hc : 0 ≤ c) (hχ0 : 0 ≤ χ)
    {ε εm : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5))
    (hεm : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 0 ≤ εm h) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gARMS (weno5LinearWeight k)
              (sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f x h))
                (εm h)) χ) (wenoJSWeight (ε h) (weno5Stencil f x h)))
            (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gARMS (weno5LinearWeight k)
              (sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f (x - h) h))
                (εm h)) χ)
              (wenoJSWeight (ε h) (weno5Stencil f (x - h) h)))
            (weno5Stencil f (x - h) h)) / h - deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  simp only [show ∀ d s χ, gARMS d s χ = gARM d 2 6 0 s (phiSymm χ 2) from
    fun _ _ _ ↦ funext (gARMS_def _ _ _)]
  exact wenoARM_adaptive_fifth_order hf hsmooth hc
    (fun _ ω _ ↦ by rw [phiSymm_def]; positivity)
    (fun _ ω _ ↦ by rw [phiSymm_def]; positivity) hε hεm

/-- Dynamic-scaling fifth-order accuracy of `WENO-ARMA` with adaptive `sAPMRM`
(`m = 2`, `n = 6`, `τ = 0`, `κ = 2`). -/
theorem wenoARMA_adaptive_fifth_order {f : ℝ → ℝ} {x c χ : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hsmooth : deriv f x ≠ 0 ∨ iteratedDeriv 2 f x ≠ 0) (hc : 0 ≤ c) (hχ : -1 < χ)
    {ε εm : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5))
    (hεm : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 0 ≤ εm h) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gARMA (weno5LinearWeight k)
              (sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f x h))
                (εm h)) χ) (wenoJSWeight (ε h) (weno5Stencil f x h)))
            (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gARMA (weno5LinearWeight k)
              (sAPMRM c (weno5LinearWeight k) (fun j ↦ weno5JSBeta j (weno5Stencil f (x - h) h))
                (εm h)) χ)
              (wenoJSWeight (ε h) (weno5Stencil f (x - h) h)))
            (weno5Stencil f (x - h) h)) / h - deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  simp only [show ∀ d s χ, gARMA d s χ = gARM d 2 6 0 s (phiAsymm χ 2) from
    fun _ _ _ ↦ funext (gARMA_def _ _ _)]
  exact wenoARM_adaptive_fifth_order hf hsmooth hc
    (fun _ ↦ phiAsymm_two_nonneg hχ) (fun _ ↦ phiAsymm_two_nonneg hχ) hε hεm

end AdaptiveDynamic

/-! ### 4. Central-Range Closeness Comparisons -/

section CentralRange

private theorem rationalMapping_abs_sub_le_of_denom_le {d ω : ℝ} {n : ℕ} {D₁ D₂ : ℝ → ℝ}
    (hD1 : 0 < D₁ ω) (hD12 : D₁ ω ≤ D₂ ω) :
    |rationalMapping d n D₂ ω - d| ≤ |rationalMapping d n D₁ ω - d| := by
  have hD2 : 0 < D₂ ω := lt_of_lt_of_le hD1 hD12
  rw [rationalMapping_def, rationalMapping_def, add_sub_cancel_left, add_sub_cancel_left,
    abs_div, abs_div, abs_of_pos hD1, abs_of_pos hD2]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hD1 hD12

/-- For `WENO-AIMS`, increasing `χ` (`0 ≤ χ₁ ≤ χ₂`) with `0 < s` brings `gAIMPhi` closer to `d`
everywhere on `[0, 1]`, widening its central range `{ω | |g(ω) - d| < ε}`. -/
theorem gAIMS_abs_sub_le_of_le {d s χ₁ χ₂ ω : ℝ} {n κ : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hs : 0 < s) (hn : Even n) (hχ1 : 0 ≤ χ₁) (hχ12 : χ₁ ≤ χ₂) (hω : ω ∈ Icc (0 : ℝ) 1) :
    |gAIMPhi d s n (phiSymm χ₂ κ) ω - d| ≤ |gAIMPhi d s n (phiSymm χ₁ κ) ω - d| := by
  rw [gAIMPhi_def, gAIMPhi_def]
  have hD1 : 0 < (ω - d) ^ n + s * phiSymm χ₁ κ ω := by
    rcases eq_or_ne ω d with rfl | hne
    · have h1 : 0 ≤ (ω - ω) ^ n := hn.pow_nonneg _
      have h2 : 0 < s * phiSymm χ₁ κ ω := mul_pos hs (phiSymm_pos_Ioo hχ1 κ hd)
      linarith
    · have h1 : 0 < (ω - d) ^ n := hn.pow_pos (sub_ne_zero.mpr hne)
      have h2 : 0 ≤ s * phiSymm χ₁ κ ω := by
        rw [phiSymm_def]; positivity [hω.1, sub_nonneg.mpr hω.2]
      linarith
  refine rationalMapping_abs_sub_le_of_denom_le hD1 ?_
  have hle : phiSymm χ₁ κ ω ≤ phiSymm χ₂ κ ω := by
    rw [phiSymm_def, phiSymm_def]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (mul_nonneg hω.1 (sub_nonneg.mpr hω.2)) κ)
    nlinarith [sq_nonneg (ω - 1 / 2)]
  linarith [mul_le_mul_of_nonneg_left hle hs.le]

/-- For `0 ≤ χ`, `WENO-AIMA` is closer to `d` than `WENO-AIM` everywhere on `[0, 1]`. -/
theorem gAIMA_abs_sub_le_gAIM {d s χ ω : ℝ} {n κ : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hs : 0 < s) (hn : Even n) (hχ : 0 ≤ χ) (hω : ω ∈ Icc (0 : ℝ) 1) :
    |gAIMPhi d s n (phiAsymm χ κ) ω - d| ≤ |gAIM d s n κ ω - d| := by
  have hg2 : gAIM d s n κ ω =
      rationalMapping d n (fun t ↦ (t - d) ^ n + s * (t * (1 - t)) ^ κ) ω := by
    rw [gAIM_def, rationalMapping_def]
  rw [gAIMPhi_def, hg2]
  have hD1 : 0 < (ω - d) ^ n + s * (ω * (1 - ω)) ^ κ := by
    rcases eq_or_ne ω d with rfl | hne
    · have h1 : 0 ≤ (ω - ω) ^ n := hn.pow_nonneg _
      have h2 : 0 < s * (ω * (1 - ω)) ^ κ :=
        mul_pos hs (pow_pos (mul_pos hd.1 (sub_pos.mpr hd.2)) κ)
      linarith
    · have h1 : 0 < (ω - d) ^ n := hn.pow_pos (sub_ne_zero.mpr hne)
      have h2 : 0 ≤ s * (ω * (1 - ω)) ^ κ :=
        mul_nonneg hs.le (pow_nonneg (mul_nonneg hω.1 (sub_nonneg.mpr hω.2)) κ)
      linarith
  refine rationalMapping_abs_sub_le_of_denom_le hD1 ?_
  rw [phiAsymm_def]
  have hfac : 0 ≤ (ω * (1 - ω)) ^ κ := pow_nonneg (mul_nonneg hω.1 (sub_nonneg.mpr hω.2)) κ
  have h1 : (ω * (1 - ω)) ^ κ ≤ (1 + χ * ω) * (ω * (1 - ω)) ^ κ :=
    le_mul_of_one_le_left hfac (by nlinarith [hω.1, hχ])
  linarith [mul_le_mul_of_nonneg_left h1 hs.le]

/-- Generalized `WENO-APM` (`0 ≤ s`, `0 ≤ φ`) is at least as close to `d` as `WENO-PM` everywhere
on `[0, 1]`. -/
theorem gAPM_abs_sub_le_gPM {d s ω : ℝ} {n : ℕ} {φ : ℝ → ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hn : Even n) (hs : 0 ≤ s) (hφ : 0 ≤ φ ω) (hω : ω ∈ Icc (0 : ℝ) 1) :
    |gAPM d s n φ ω - d| ≤ |gPM d n ω - d| := by
  have heq : gPM d n ω = rationalMapping d n (pmDenom d n) ω := by
    rw [gPM_def, rationalMapping_def, pmDenom_def, div_inv_eq_mul]; ring
  rw [gAPM_def, heq]
  have hpm : 0 < pmDenom d n ω := by
    have h0 := gAPM_denom_pos hd hn le_rfl hφ hω
    simpa only [zero_mul, add_zero] using h0
  exact rationalMapping_abs_sub_le_of_denom_le hpm (by linarith [mul_nonneg hs hφ])

/-- Generalized `WENO-ARM` (`0 ≤ s`, `0 ≤ φ`) is at least as close to `d` as `WENO-RM` whenever
the `rmDenomPoly` denominator is positive. -/
theorem gARM_abs_sub_le_gRM {d s ω : ℝ} {m n τ : ℕ} {φ : ℝ → ℝ}
    (hP : 0 < rmDenomPoly d m n τ ω) (hs : 0 ≤ s) (hφ : 0 ≤ φ ω) :
    |gARM d m n τ s φ ω - d| ≤ |gRM d m n τ ω - d| := by
  have heq : gRM d m n τ ω = rationalMapping d n (rmDenomPoly d m n τ) ω := by
    rw [gRM_def, rationalMapping_def]
  rw [gARM_def, heq]
  exact rationalMapping_abs_sub_le_of_denom_le hP (by linarith [mul_nonneg hs hφ])

private lemma phiSymm_le_phiAsymm_two {χ ω : ℝ} (hχ : 0 ≤ χ)
    (hquad : ω ^ 2 - 2 * ω + 1 / 4 ≤ 0) :
    phiSymm χ 2 ω ≤ phiAsymm χ 2 ω := by
  rw [phiSymm_def, phiAsymm_def]
  have hsq : 0 ≤ (ω * (1 - ω)) ^ 2 := sq_nonneg _
  have hdiff : (1 + χ * ω) - (1 + χ * (ω - 1 / 2) ^ 2) =
      χ * (-(ω ^ 2 - 2 * ω + 1 / 4)) := by ring
  have h1 : 1 + χ * (ω - 1 / 2) ^ 2 ≤ 1 + χ * ω := by
    have : 0 ≤ χ * (-(ω ^ 2 - 2 * ω + 1 / 4)) := mul_nonneg hχ (by linarith)
    linarith
  exact mul_le_mul_of_nonneg_right h1 hsq

/-- When `ω^2 - 2ω + 1/4 ≤ 0` (i.e. `ω ∈ [1 - √3/2, 1]`, which contains `[3/10, 1]`),
`WENO-APMA` (`gAPMA`) is at least as close to `d` as `WENO-APMS` (`gAPMS`) for `d ∈ (0, 1)`,
even `n`, `0 ≤ s`, and `0 ≤ χ`. -/
theorem gAPMA_abs_sub_le_gAPMS {d s χ ω : ℝ} {n : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hn : Even n) (hs : 0 ≤ s) (hχ : 0 ≤ χ) (hω : ω ∈ Icc (0 : ℝ) 1)
    (hquad : ω ^ 2 - 2 * ω + 1 / 4 ≤ 0) :
    |gAPMA d s n χ ω - d| ≤ |gAPMS d s n χ ω - d| := by
  rw [gAPMA_def, gAPMS_def, gAPM_def, gAPM_def]
  have hpm : 0 < pmDenom d n ω := by
    have h0 := gAPM_denom_pos (φ := fun _ ↦ 0) hd hn le_rfl (le_refl (0 : ℝ)) hω
    simpa only [zero_mul, add_zero] using h0
  have hphi0 : 0 ≤ phiSymm χ 2 ω := by rw [phiSymm_def]; positivity
  have hD1 : 0 < pmDenom d n ω + s * phiSymm χ 2 ω :=
    add_pos_of_pos_of_nonneg hpm (mul_nonneg hs hphi0)
  have hD12 : pmDenom d n ω + s * phiSymm χ 2 ω ≤ pmDenom d n ω + s * phiAsymm χ 2 ω := by
    linarith [mul_le_mul_of_nonneg_left (phiSymm_le_phiAsymm_two hχ hquad) hs]
  exact rationalMapping_abs_sub_le_of_denom_le hD1 hD12

/-- When `ω^2 - 2ω + 1/4 ≤ 0` and `0 < rmDenomPoly d 2 6 0 ω`, `WENO-ARMA` (`gARMA`) is at
least as close to `d` as `WENO-ARMS` (`gARMS`) for `0 ≤ s` and `0 ≤ χ`. -/
theorem gARMA_abs_sub_le_gARMS {d s χ ω : ℝ} (hP : 0 < rmDenomPoly d 2 6 0 ω)
    (hs : 0 ≤ s) (hχ : 0 ≤ χ) (hquad : ω ^ 2 - 2 * ω + 1 / 4 ≤ 0) :
    |gARMA d s χ ω - d| ≤ |gARMS d s χ ω - d| := by
  rw [gARMA_def, gARMS_def, gARM_def, gARM_def]
  have hphi0 : 0 ≤ phiSymm χ 2 ω := by rw [phiSymm_def]; positivity
  have hD1 : 0 < rmDenomPoly d 2 6 0 ω + s * phiSymm χ 2 ω :=
    add_pos_of_pos_of_nonneg hP (mul_nonneg hs hphi0)
  have hD12 : rmDenomPoly d 2 6 0 ω + s * phiSymm χ 2 ω ≤
      rmDenomPoly d 2 6 0 ω + s * phiAsymm χ 2 ω := by
    linarith [mul_le_mul_of_nonneg_left (phiSymm_le_phiAsymm_two hχ hquad) hs]
  exact rationalMapping_abs_sub_le_of_denom_le hD1 hD12

end CentralRange

/-! ### 5. Direct Bridges to `gAPMS`, `gARMS`, and `gARMA` Errata Disproofs -/

section ErrataBridges

/-- `gAPMS (1/10) 1 6 1000` is not monotone on `[0, 1]`. -/
theorem errata_gAPMS_chi1000_not_monotoneOn' :
    ¬ MonotoneOn (gAPMS (1 / 10) 1 6 1000) (Icc 0 1) := by
  have heq : gAPMS (1 / 10) 1 6 1000 = rationalMapping (1 / 10) 6
      (fun t ↦ (pmC1 (1 / 10) 6 t * (t + pmC2 (1 / 10) 6 t))⁻¹ + 1 * phiSymm 1000 2 t) := by
    ext ω; simp_rw [gAPMS_def, gAPM_def, pmDenom_def]
  rw [heq]
  exact errata_gAPMS_chi1000_not_monotoneOn

/-- `gARMS (1/10) 1 1000` is not monotone on `[0, 1]`. -/
theorem errata_gARMS_chi1000_not_monotoneOn' :
    ¬ MonotoneOn (gARMS (1 / 10) 1 1000) (Icc 0 1) := by
  have heq : gARMS (1 / 10) 1 1000 = rationalMapping (1 / 10) 6
      (fun t ↦ rmDenomPoly (1 / 10) 2 6 0 t + 1 * phiSymm 1000 2 t) := by
    ext ω; rw [gARMS_def, gARM_def]
  rw [heq]
  exact errata_gARMS_chi1000_not_monotoneOn

/-- Second derivative of `gARMS d s χ` at `0` equals `s * (χ + 4) / (2 * d^5) ≠ 0` for
`d ∈ (0, 1)`, `0 < s`, `0 ≤ χ`. -/
theorem errata_gARMS_second_deriv_zero_nonzero' {d s χ : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hs : 0 < s) (hχ : 0 ≤ χ) :
    iteratedDeriv 2 (gARMS d s χ) 0 = s * (χ + 4) / (2 * d ^ 5) ∧
      iteratedDeriv 2 (gARMS d s χ) 0 ≠ 0 := by
  have heq : gARMS d s χ = rationalMapping d 6
      (fun t ↦ rmDenomPoly d 2 6 0 t + s * phiSymm χ 2 t) := by
    ext ω; rw [gARMS_def, gARM_def]
  rw [heq]
  exact errata_gARMS_second_deriv_zero_nonzero hd hs hχ

/-- Second derivative of `gARMA d s χ` at `0` equals `2 * s / d^5 ≠ 0` for `d ∈ (0, 1)`,
`0 < s`, and any `χ : ℝ`. -/
theorem errata_gARMA_second_deriv_zero_nonzero' {d s χ : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hs : 0 < s) :
    iteratedDeriv 2 (gARMA d s χ) 0 = 2 * s / d ^ 5 ∧
      iteratedDeriv 2 (gARMA d s χ) 0 ≠ 0 := by
  have heq : gARMA d s χ = rationalMapping d 6
      (fun t ↦ rmDenomPoly d 2 6 0 t + s * phiAsymm χ 2 t) := by
    ext ω; rw [gARMA_def, gARM_def]
  rw [heq]
  exact errata_gARMA_second_deriv_zero_nonzero hd hs

/-- Left-tail sharpness refuting an unrestricted "`g_APMA` is closer to `d` than `g_APMS`" claim
from Section 3.2: at `d = 3/10, n = 6, s = 10, χ = 1, ω = 1/10` (`ω < 1 - √3/2`), `gAPMS` is
strictly closer to `d` than `gAPMA`. -/
theorem errata_gAPMA_left_further_than_gAPMS :
    |gAPMS (3 / 10) 10 6 1 (1 / 10) - 3 / 10| < |gAPMA (3 / 10) 10 6 1 (1 / 10) - 3 / 10| := by
  simp only [gAPMS_def, gAPMA_def, gAPM_apply, pmDenom_def, pmC1_def, pmC2_def,
    phiSymm_apply, phiAsymm_apply]
  norm_num

/-- Left-tail sharpness refuting the Figure 10 / Section 3.3 closeness comparison on `[0, 1]`:
at `d = 3/10, m = 2, n = 6, τ = 0, s = 10, χ = 1, ω = 1/10`, `gARMS` is strictly closer to `d`
than `gARMA`. -/
theorem errata_gARMA_left_further_than_gARMS :
    |gARMS (3 / 10) 10 1 (1 / 10) - 3 / 10| < |gARMA (3 / 10) 10 1 (1 / 10) - 3 / 10| := by
  simp only [gARMS_def, gARMA_def, gARM_apply, rmDenomPoly_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, rmCoeff_def, phiSymm_apply, phiAsymm_apply]
  norm_num [Nat.choose]

end ErrataBridges

end Papers.arxiv_2209_13087
