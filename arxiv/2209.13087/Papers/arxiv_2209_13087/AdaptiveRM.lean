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
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Papers.arxiv_2209_13087.AdaptiveAIM
public import Papers.arxiv_2209_13087.AdaptivePM
public import Papers.arxiv_2209_13087.ClassicalMapped
public import Papers.arxiv_2209_13087.MappedFramework

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive WENO-RM Schemes (`WENO-ARM`, `WENO-ARMS`, `WENO-ARMA`) and TVD-RK3

Formalizes Section 3.3 and the third-order TVD Runge–Kutta time-marching scheme from Section 4
of Shuijiang Tang, "Several improved adaptive mapped weighted essentially non-oscillatory scheme
for hyperbolic conservation law" (`arXiv:2209.13087`), covering the generalized adaptive rational
polynomial mapping `gARM`, the `WENO-ARMS` and `WENO-ARMA` schemes (`m = 2, n = 6, τ = 0, κ = 2`)
with strict monotonicity and fifth-order critical-point convergence, and the convex/TVD stability
bound for the three-stage third-order Runge–Kutta method via
`PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`.

## Main declarations

* `Papers.arxiv_2209_13087.gARM`, `gARM_zero_s`, `gARM_denom_pos`, `gARM_zero`, `gARM_target`,
  `gARM_one`, `hasDerivAt_gARM_zero`, `hasDerivAt_gARM_one`, `gARM_monotoneOn`,
  `gARM_strictMonoOn`, `iteratedDeriv_gARM_target`, `gARM_sub_isBigO`, `wenoARM_fifth_order`,
  `gARM_sAPMRM_eq_gRM_of_min_zero`, `gARM_tendsto_target_of_s_tendsto`.
* `Papers.arxiv_2209_13087.gARMS`, `gARMA`, `gARMS_strictMonoOn`, `gARMS_monotoneOn`,
  `gARMA_strictMonoOn`, `gARMA_monotoneOn`, `wenoARMS_fifth_order`, `wenoARMA_fifth_order`.
* `Papers.arxiv_2209_13087.tvdRK3Step`, `tvdRK3Step_def`, `tvdRK3Step_eq_stages`,
  `tvdRK3Step_eq_forwardEuler`, `tvdRK3Step_convex_bound`, `tvdRK3Step_norm_le`.

## Source correspondence

Formalizes Section 3.3 ("The adaptive WENO-RM scheme",
`template.tex:506-513`) and Section 4 (TVD-RK3 time marching,
`template.tex:773-781`) of `arXiv:2209.13087`.

## Formalization Notes

See `README.md#formalization-notes` for paper-level errata (for `WENO-ARMS`, strict
monotonicity holds on `[0, 1]` in the verified regime `0 ≤ χ ≤ 100` inherited from `phiSymm` at
`n = 6`, whereas `WENO-ARMA` is unconditionally strictly monotone on `[0, 1]` for all `-1 < χ`).
-/

public section

open Filter Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2209_13087

/-! ### 1. Generalized Adaptive `WENO-ARM` Mapping Function -/

section AdaptiveRMMapping

/-- Generalized adaptive WENO-RM mapping function
`g_ARM(ω; m, n, τ, s, φ) = d + (ω - d)^(n + 1) / (rmDenomPoly d m n τ ω + s * φ ω)`. -/
noncomputable def gARM (d : ℝ) (m n τ : ℕ) (s : ℝ) (φ : ℝ → ℝ) (ω : ℝ) : ℝ :=
  rationalMapping d n (fun t ↦ rmDenomPoly d m n τ t + s * φ t) ω

theorem gARM_def (d : ℝ) (m n τ : ℕ) (s : ℝ) (φ : ℝ → ℝ) (ω : ℝ) :
    gARM d m n τ s φ ω = rationalMapping d n (fun t ↦ rmDenomPoly d m n τ t + s * φ t) ω := by
  rfl

@[simp, grind =] theorem gARM_apply (d : ℝ) (m n τ : ℕ) (s : ℝ) (φ : ℝ → ℝ) (ω : ℝ) :
    gARM d m n τ s φ ω = d + (ω - d) ^ (n + 1) / (rmDenomPoly d m n τ ω + s * φ ω) := by
  rw [gARM_def, rationalMapping_def]

/-- Degeneration to classical `gRM` at `s = 0` identically on `ℝ`. -/
theorem gARM_zero_s (d : ℝ) (m n τ : ℕ) (φ : ℝ → ℝ) (ω : ℝ) :
    gARM d m n τ 0 φ ω = gRM d m n τ ω := by
  rw [gARM_apply, gRM_def, zero_mul, add_zero]

private lemma rmDenomPoly_zero (d : ℝ) (m n τ : ℕ) :
    rmDenomPoly d m n τ 0 = (-d) ^ n := by
  rw [rmDenomPoly_def, Finset.sum_range_succ']
  have hsum : ∑ i ∈ Finset.range (m + τ + 1), rmCoeff d m n τ (i + 1) * (0 : ℝ) ^ (i + 1) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp
  rw [hsum, zero_add, pow_zero, mul_one, rmCoeff_def, ite_eq_left_iff.mpr (by omega)]
  simp

private lemma rmDenomPoly_one {d : ℝ} {m n τ : ℕ} (hτ : τ ≤ 1) :
    rmDenomPoly d m n τ 1 = (1 - d) ^ n := by
  have hle : τ = 0 ∨ τ = 1 := by omega
  rcases hle with rfl | rfl
  · rw [rmDenomPoly_def, Nat.add_zero, show m + 2 = (m + 1) + 1 by omega, Finset.sum_range_succ]
    have hlow : ∀ k ∈ Finset.range (m + 1), rmCoeff d m n 0 k * (1 : ℝ) ^ k =
        (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k) := fun k hk ↦ by
      rw [rmCoeff_def, ite_eq_left_iff.mpr (by have := Finset.mem_range.mp hk; omega),
        one_pow, mul_one]
    rw [Finset.sum_congr rfl hlow, rmCoeff_def, ite_eq_right_iff.mpr (by omega), one_pow, mul_one]
    simp
  · rw [rmDenomPoly_def, show m + 1 + 2 = (m + 1) + 2 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hlow : ∀ k ∈ Finset.range (m + 1), rmCoeff d m n 1 k * (1 : ℝ) ^ k =
        (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k) := fun k hk ↦ by
      rw [rmCoeff_def, ite_eq_left_iff.mpr (by have := Finset.mem_range.mp hk; omega),
        one_pow, mul_one]
    rw [Finset.sum_congr rfl hlow]
    have hm1 : rmCoeff d m n 1 (m + 1) * (1 : ℝ) ^ (m + 1) =
        (m + 2 : ℝ) * ((1 - d) ^ n - ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)) +
          (∑ k ∈ Finset.range (m + 1), (k : ℝ) * (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)) -
          (n + 1 : ℝ) * (1 - d) ^ (n - 1) := by
      rw [rmCoeff_def, ite_eq_right_iff.mpr (by omega), one_pow, mul_one]; simp
    have hm2 : rmCoeff d m n 1 (m + 2) * (1 : ℝ) ^ (m + 2) =
        (n + 1 : ℝ) * (1 - d) ^ (n - 1) -
          (∑ k ∈ Finset.range (m + 1), (k : ℝ) * (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)) -
          (m + 1 : ℝ) * ((1 - d) ^ n - ∑ k ∈ Finset.range (m + 1),
            (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)) := by
      rw [rmCoeff_def, ite_eq_right_iff.mpr (by omega), one_pow, mul_one]
      have hs : m + 2 - m = 2 := by omega
      simp [hs]
    rw [hm1, hm2]; ring

private lemma rmDenomPoly_continuous (d : ℝ) (m n τ : ℕ) :
    Continuous (rmDenomPoly d m n τ) := by
  rw [show rmDenomPoly d m n τ =
      fun t ↦ ∑ i ∈ Finset.range (m + τ + 2), rmCoeff d m n τ i * t ^ i from
    funext (rmDenomPoly_def d m n τ)]
  fun_prop

private lemma rmDenomPoly_contDiffAt (d ω : ℝ) (m n k τ : ℕ) :
    ContDiffAt ℝ k (rmDenomPoly d m n τ) ω := by
  rw [show rmDenomPoly d m n τ =
      fun t ↦ ∑ i ∈ Finset.range (m + τ + 2), rmCoeff d m n τ i * t ^ i from
    funext (rmDenomPoly_def d m n τ)]
  fun_prop

private lemma hasDerivAt_rmDenomPoly (d : ℝ) (m n τ : ℕ) (ω : ℝ) :
    HasDerivAt (rmDenomPoly d m n τ)
      (∑ i ∈ Finset.range (m + τ + 2), rmCoeff d m n τ i * ((i : ℝ) * ω ^ (i - 1))) ω := by
  rw [show rmDenomPoly d m n τ =
      fun t ↦ ∑ i ∈ Finset.range (m + τ + 2), rmCoeff d m n τ i * t ^ i from
    funext (rmDenomPoly_def d m n τ)]
  exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pow i ω).const_mul _

/-- Strict positivity of the `gARM` denominator whenever `rmDenomPoly > 0`, `0 ≤ s`, and
`0 ≤ φ ω`. -/
theorem gARM_denom_pos {d s ω : ℝ} {m n τ : ℕ} {φ : ℝ → ℝ}
    (hP : 0 < rmDenomPoly d m n τ ω) (hs : 0 ≤ s) (hφ : 0 ≤ φ ω) :
    0 < rmDenomPoly d m n τ ω + s * φ ω :=
  add_pos_of_pos_of_nonneg hP (mul_nonneg hs hφ)

/-- `gARM` maps `0` to `0` when `d ∈ (0, 1)` and `φ 0 = 0`. -/
theorem gARM_zero {d s : ℝ} {m n τ : ℕ} {φ : ℝ → ℝ}
    (hd : d ∈ Ioo (0 : ℝ) 1) (hφ0 : φ 0 = 0) :
    gARM d m n τ s φ 0 = 0 := by
  rw [gARM_apply, rmDenomPoly_zero, hφ0, mul_zero, add_zero, zero_sub, pow_succ]
  have hd0 : (-d) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr hd.1.ne')
  field_simp [hd0]; ring

/-- `gARM` fixes the target ideal weight `d`. -/
theorem gARM_target (d : ℝ) (m n τ : ℕ) (s : ℝ) (φ : ℝ → ℝ) :
    gARM d m n τ s φ d = d := by
  rw [gARM_def, rationalMapping_at_target]

/-- `gARM` maps `1` to `1` when `d ∈ (0, 1)`, `τ ≤ 1`, and `φ 1 = 0`. -/
theorem gARM_one {d s : ℝ} {m n τ : ℕ} {φ : ℝ → ℝ}
    (hd : d ∈ Ioo (0 : ℝ) 1) (hτ : τ ≤ 1) (hφ1 : φ 1 = 0) :
    gARM d m n τ s φ 1 = 1 := by
  rw [gARM_apply, rmDenomPoly_one hτ, hφ1, mul_zero, add_zero, pow_succ]
  have hd1 : (1 - d) ^ n ≠ 0 := (pow_pos (sub_pos.mpr hd.2) n).ne'
  field_simp [hd1]; ring

/-- The derivative of `gARM d m n τ s φ` at `0` vanishes when `1 ≤ m ≤ n`, `d ∈ (0, 1)`,
`φ 0 = 0`, and `HasDerivAt φ 0 0`. -/
theorem hasDerivAt_gARM_zero {d s : ℝ} {m n τ : ℕ} {φ : ℝ → ℝ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hd : d ∈ Ioo (0 : ℝ) 1)
    (hφ0 : φ 0 = 0) (hd0 : HasDerivAt φ 0 0) :
    HasDerivAt (gARM d m n τ s φ) 0 0 := by
  have hP0 : rmDenomPoly d m n τ 0 = (-d) ^ n := rmDenomPoly_zero d m n τ
  have hP'0 : HasDerivAt (rmDenomPoly d m n τ) ((n + 1 : ℝ) * (-d) ^ (n - 1)) 0 := by
    convert hasDerivAt_rmDenomPoly d m n τ 0 using 1
    rw [Finset.sum_eq_single 1]
    · rw [Nat.sub_self, pow_zero, Nat.cast_one, mul_one, mul_one, rmCoeff_def,
        ite_eq_left_iff.mpr (by omega), Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    · intro i _ hi
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · simp [zero_pow (by omega : i - 1 ≠ 0)]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hD : HasDerivAt (fun t ↦ rmDenomPoly d m n τ t + s * φ t)
      ((n + 1 : ℝ) * (-d) ^ (n - 1) + s * 0) 0 := hP'0.fun_add (hd0.const_mul s)
  have hD0 : rmDenomPoly d m n τ 0 + s * φ 0 ≠ 0 := by
    rw [hP0, hφ0, mul_zero, add_zero]
    exact pow_ne_zero n (neg_ne_zero.mpr hd.1.ne')
  have hrat := hasDerivAt_rationalMapping (d := d) (n := n) hD hD0
  have hnpow : (-d) ^ (n - 1) * (-d) = (-d) ^ n := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [hk, Nat.add_sub_cancel, pow_succ]
  have hzero : (0 - d) ^ n * ((n + 1 : ℝ) * (rmDenomPoly d m n τ 0 + s * φ 0) -
      ((n + 1 : ℝ) * (-d) ^ (n - 1) + s * 0) * (0 - d)) /
      (rmDenomPoly d m n τ 0 + s * φ 0) ^ 2 = 0 := by
    rw [hP0, hφ0, zero_sub, mul_zero, add_zero, add_zero, mul_assoc, hnpow, sub_self,
      mul_zero, zero_div]
  rw [hzero] at hrat
  exact hrat.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ω ↦ (gARM_def d m n τ s φ ω).symm)

/-- The derivative of `gARM d m n τ s φ` at `1` vanishes when `τ = 1`, `1 ≤ n`, `d ∈ (0, 1)`,
`φ 1 = 0`, and `HasDerivAt φ 0 1`. -/
theorem hasDerivAt_gARM_one {d s : ℝ} {m n τ : ℕ} {φ : ℝ → ℝ}
    (hτ : τ = 1) (hn : 1 ≤ n) (hd : d ∈ Ioo (0 : ℝ) 1)
    (hφ1 : φ 1 = 0) (hd1 : HasDerivAt φ 0 1) :
    HasDerivAt (gARM d m n τ s φ) 0 1 := by
  subst hτ
  have hP1 : rmDenomPoly d m n 1 1 = (1 - d) ^ n := rmDenomPoly_one (le_refl 1)
  have hP'1 : HasDerivAt (rmDenomPoly d m n 1) ((n + 1 : ℝ) * (1 - d) ^ (n - 1)) 1 := by
    convert hasDerivAt_rmDenomPoly d m n 1 1 using 1
    rw [show m + 1 + 2 = (m + 1) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlow : ∀ k ∈ Finset.range (m + 1), rmCoeff d m n 1 k * ((k : ℝ) * (1 : ℝ) ^ (k - 1)) =
        (k : ℝ) * (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k) := fun k hk ↦ by
      rw [rmCoeff_def, ite_eq_left_iff.mpr (by have := Finset.mem_range.mp hk; omega),
        one_pow, mul_one]; ring
    rw [Finset.sum_congr rfl hlow]
    have hm1 : rmCoeff d m n 1 (m + 1) * (((m + 1 : ℕ) : ℝ) * (1 : ℝ) ^ ((m + 1) - 1)) =
        (m + 1 : ℝ) * ((m + 2 : ℝ) * ((1 - d) ^ n - ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)) +
          (∑ k ∈ Finset.range (m + 1), (k : ℝ) * (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)) -
          (n + 1 : ℝ) * (1 - d) ^ (n - 1)) := by
      rw [rmCoeff_def, ite_eq_right_iff.mpr (by omega), one_pow, mul_one, Nat.add_sub_cancel_left]
      push_cast; ring
    have hm2 : rmCoeff d m n 1 (m + 2) * (((m + 2 : ℕ) : ℝ) * (1 : ℝ) ^ ((m + 2) - 1)) =
        (m + 2 : ℝ) * ((n + 1 : ℝ) * (1 - d) ^ (n - 1) -
          (∑ k ∈ Finset.range (m + 1), (k : ℝ) * (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)) -
          (m + 1 : ℝ) * ((1 - d) ^ n - ∑ k ∈ Finset.range (m + 1),
            (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k))) := by
      rw [rmCoeff_def, ite_eq_right_iff.mpr (by omega), one_pow, mul_one,
        show m + 2 - m = 2 by omega]
      push_cast; ring
    rw [hm1, hm2]; ring
  have hD : HasDerivAt (fun t ↦ rmDenomPoly d m n 1 t + s * φ t)
      ((n + 1 : ℝ) * (1 - d) ^ (n - 1) + s * 0) 1 := hP'1.fun_add (hd1.const_mul s)
  have hD1 : rmDenomPoly d m n 1 1 + s * φ 1 ≠ 0 := by
    rw [hP1, hφ1, mul_zero, add_zero]
    exact (pow_pos (sub_pos.mpr hd.2) n).ne'
  have hrat := hasDerivAt_rationalMapping (d := d) (n := n) hD hD1
  have hnpow : (1 - d) ^ (n - 1) * (1 - d) = (1 - d) ^ n := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hn
    rw [hk, Nat.add_sub_cancel, pow_succ]
  have hzero : (1 - d) ^ n * ((n + 1 : ℝ) * (rmDenomPoly d m n 1 1 + s * φ 1) -
      ((n + 1 : ℝ) * (1 - d) ^ (n - 1) + s * 0) * (1 - d)) /
      (rmDenomPoly d m n 1 1 + s * φ 1) ^ 2 = 0 := by
    rw [hP1, hφ1, mul_zero, add_zero, add_zero, mul_assoc, hnpow, sub_self, mul_zero, zero_div]
  rw [hzero] at hrat
  exact hrat.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ω ↦ (gARM_def d m n 1 s φ ω).symm)

/-- Monotonicity of `gARM d m n τ s φ` on `[0, 1]` under even `n`, positivity and monotonicity
derivative condition for `rmDenomPoly`, `0 ≤ s`, nonnegative continuous `φ` on `[0, 1]`, and the
AIM differential condition on `φ`. -/
theorem gARM_monotoneOn {d s : ℝ} {m n τ : ℕ} {φ φ' : ℝ → ℝ} (hn : Even n)
    (hPpos : ∀ ω ∈ Icc (0 : ℝ) 1, 0 < rmDenomPoly d m n τ ω)
    (hPcond : ∀ ω ∈ Icc (0 : ℝ) 1,
      0 ≤ (n + 1 : ℝ) * rmDenomPoly d m n τ ω - deriv (rmDenomPoly d m n τ) ω * (ω - d))
    (hs : 0 ≤ s) (hφc : ContinuousOn φ (Icc 0 1)) (hφnn : ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ φ ω)
    (hcond : SatisfiesAIMDiffCond φ φ' n d) :
    MonotoneOn (gARM d m n τ s φ) (Icc 0 1) := by
  rw [SatisfiesAIMDiffCond_def] at hcond
  have hc : ContinuousOn (fun t ↦ rmDenomPoly d m n τ t + s * φ t) (Icc 0 1) :=
    (rmDenomPoly_continuous d m n τ).continuousOn.add ((continuousOn_const (c := s)).mul hφc)
  refine rationalMapping_monotoneOn hc (fun ω hω ↦ gARM_denom_pos (hPpos ω hω) hs (hφnn ω hω)) ?_
  intro ω hω
  obtain ⟨hφd, hφcnd⟩ := hcond ω (Ioo_subset_Icc_self hω)
  have hPd := hasDerivAt_rmDenomPoly d m n τ ω
  rw [← hPd.deriv] at hPd
  refine ⟨deriv (rmDenomPoly d m n τ) ω + s * φ' ω, hPd.fun_add (hφd.const_mul s), ?_⟩
  rw [show (n + 1 : ℝ) * (rmDenomPoly d m n τ ω + s * φ ω) -
      (deriv (rmDenomPoly d m n τ) ω + s * φ' ω) * (ω - d) =
      ((n + 1 : ℝ) * rmDenomPoly d m n τ ω - deriv (rmDenomPoly d m n τ) ω * (ω - d)) +
        s * ((n + 1 : ℝ) * φ ω - φ' ω * (ω - d)) by ring]
  exact mul_nonneg (hn.pow_nonneg _)
    (add_nonneg (hPcond ω (Ioo_subset_Icc_self hω)) (mul_nonneg hs hφcnd))

/-- Strict monotonicity of `gARM d m n τ s φ` on `[0, 1]` when `(n + 1) P - P' (ω - d) > 0` on
`(0, 1) \ {d}` and `φ` satisfies the nonnegative AIM differential condition. -/
theorem gARM_strictMonoOn {d s : ℝ} {m n τ : ℕ} {φ φ' : ℝ → ℝ} (hn : Even n)
    (hPpos : ∀ ω ∈ Icc (0 : ℝ) 1, 0 < rmDenomPoly d m n τ ω)
    (hPcond : ∀ ω ∈ Ioo (0 : ℝ) 1, ω ≠ d →
      0 < (n + 1 : ℝ) * rmDenomPoly d m n τ ω - deriv (rmDenomPoly d m n τ) ω * (ω - d))
    (hs : 0 ≤ s) (hφc : ContinuousOn φ (Icc 0 1)) (hφnn : ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ φ ω)
    (hcond : SatisfiesAIMDiffCond φ φ' n d) :
    StrictMonoOn (gARM d m n τ s φ) (Icc 0 1) := by
  rw [SatisfiesAIMDiffCond_def] at hcond
  have hc : ContinuousOn (fun t ↦ rmDenomPoly d m n τ t + s * φ t) (Icc 0 1) :=
    (rmDenomPoly_continuous d m n τ).continuousOn.add ((continuousOn_const (c := s)).mul hφc)
  refine rationalMapping_strictMonoOn hc
    (fun ω hω ↦ gARM_denom_pos (hPpos ω hω) hs (hφnn ω hω)) ?_
  intro ω hω hne
  obtain ⟨hφd, hφcnd⟩ := hcond ω (Ioo_subset_Icc_self hω)
  have hPd := hasDerivAt_rmDenomPoly d m n τ ω
  rw [← hPd.deriv] at hPd
  refine ⟨deriv (rmDenomPoly d m n τ) ω + s * φ' ω, hPd.fun_add (hφd.const_mul s), ?_⟩
  rw [show (n + 1 : ℝ) * (rmDenomPoly d m n τ ω + s * φ ω) -
      (deriv (rmDenomPoly d m n τ) ω + s * φ' ω) * (ω - d) =
      ((n + 1 : ℝ) * rmDenomPoly d m n τ ω - deriv (rmDenomPoly d m n τ) ω * (ω - d)) +
        s * ((n + 1 : ℝ) * φ ω - φ' ω * (ω - d)) by ring]
  exact mul_pos (hn.pow_pos (sub_ne_zero.mpr hne))
    (add_pos_of_nonneg_of_pos (mul_nonneg hs hφcnd) (hPcond ω hω hne) |> fun h ↦ by linarith)

/-- Vanishing of higher derivatives `1 ≤ j ≤ n` of `gARM d m n τ s φ` at `d` when the
denominator at `d` is nonzero and `φ` is `C^n` at `d`. -/
theorem iteratedDeriv_gARM_target {d s : ℝ} {m n τ j : ℕ} {φ : ℝ → ℝ}
    (hD : rmDenomPoly d m n τ d + s * φ d ≠ 0) (hcd : ContDiffAt ℝ n φ d)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    iteratedDeriv j (gARM d m n τ s φ) d = 0 := by
  have hDcd : ContDiffAt ℝ n (fun t ↦ rmDenomPoly d m n τ t + s * φ t) d :=
    (rmDenomPoly_contDiffAt d d m n n τ).add (contDiffAt_const.mul hcd)
  exact iteratedDeriv_rationalMapping_eq_zero hDcd hD hj1 hjn

/-- Local `(ω - d)^(n + 1)` asymptotic bound for `gARM d m n τ s φ` around `d` when `φ` is
continuous at `d` and the denominator at `d` is nonzero. -/
theorem gARM_sub_isBigO {d s : ℝ} {m n τ : ℕ} {φ : ℝ → ℝ}
    (hD : rmDenomPoly d m n τ d + s * φ d ≠ 0) (hφc : ContinuousAt φ d) :
    (fun ω : ℝ ↦ gARM d m n τ s φ ω - d) =O[𝓝 d] (fun ω : ℝ ↦ (ω - d) ^ (n + 1)) :=
  rationalMapping_sub_isBigO ((rmDenomPoly_continuous d m n τ).continuousAt.add
    (continuousAt_const.mul hφc)) hD

/-- Fifth-order critical-point accuracy of generalized `WENO-ARM` for `2 ≤ n` when each local
operator is continuous at `weno5LinearWeight k` and the denominator at `weno5LinearWeight k` is
nonzero. -/
theorem wenoARM_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {m n τ : ℕ} (hn : 2 ≤ n) {sPos sNeg : ℝ} {φPos φNeg : Fin 3 → ℝ → ℝ}
    (hDPos : ∀ k : Fin 3,
      rmDenomPoly (NumericalAnalysis.weno5LinearWeight k) m n τ
        (NumericalAnalysis.weno5LinearWeight k) +
      sPos * φPos k (NumericalAnalysis.weno5LinearWeight k) ≠ 0)
    (hDNeg : ∀ k : Fin 3,
      rmDenomPoly (NumericalAnalysis.weno5LinearWeight k) m n τ
        (NumericalAnalysis.weno5LinearWeight k) +
      sNeg * φNeg k (NumericalAnalysis.weno5LinearWeight k) ≠ 0)
    (hφPos : ∀ k : Fin 3, ContinuousAt (φPos k) (NumericalAnalysis.weno5LinearWeight k))
    (hφNeg : ∀ k : Fin 3, ContinuousAt (φNeg k) (NumericalAnalysis.weno5LinearWeight k))
    {ωPos ωNeg : ℝ → Fin 3 → ℝ}
    (hωPos : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωPos h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) :
    (fun h : ℝ ↦
        (NumericalAnalysis.weno5Recon
              (mappedWeights (fun k ↦ gARM (NumericalAnalysis.weno5LinearWeight k) m n τ sPos
                (φPos k)) (ωPos h))
              (NumericalAnalysis.weno5Stencil f x h) -
            NumericalAnalysis.weno5Recon
              (mappedWeights (fun k ↦ gARM (NumericalAnalysis.weno5LinearWeight k) m n τ sNeg
                (φNeg k)) (ωNeg h))
              (NumericalAnalysis.weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  mappedWeno5_fifth_order_of_order_one hf hn hωPos hωNeg
    (fun k ↦ gARM_sub_isBigO (hDPos k) (hφPos k))
    (fun k ↦ gARM_sub_isBigO (hDNeg k) (hφNeg k))

/-- Discontinuity degeneration via `sAPMRM`: when all smoothness indicators are nonnegative and
at least one substencil indicator vanishes, `gARM` with `s = sAPMRM c d β εm` equals `gRM`. -/
theorem gARM_sAPMRM_eq_gRM_of_min_zero (c d : ℝ) (m n τ : ℕ) {β : Fin 3 → ℝ} (εm : ℝ)
    (φ : ℝ → ℝ) (ω : ℝ) (hβ : ∀ j : Fin 3, 0 ≤ β j) (hz : ∃ k : Fin 3, β k = 0) :
    gARM d m n τ (sAPMRM c d β εm) φ ω = gRM d m n τ ω := by
  rw [sAPMRM_eq_zero_of_min_zero c d εm hβ hz, gARM_zero_s]

/-- Asymptotic target convergence as `s → ∞`: for any `ω` with `0 < φ ω`,
`gARM d m n τ s φ ω → d` as `s → ∞`. -/
theorem gARM_tendsto_target_of_s_tendsto (d : ℝ) (m n τ : ℕ) {φ : ℝ → ℝ} {ω : ℝ}
    (hφ : 0 < φ ω) :
    Tendsto (fun s : ℝ ↦ gARM d m n τ s φ ω) atTop (𝓝 d) := by
  have hden : Tendsto (fun s : ℝ ↦ rmDenomPoly d m n τ ω + s * φ ω) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_const hφ)
  have hlim :
      Tendsto (fun s : ℝ ↦ d + (ω - d) ^ (n + 1) * (rmDenomPoly d m n τ ω + s * φ ω)⁻¹)
        atTop (𝓝 (d + (ω - d) ^ (n + 1) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden))
  simp only [mul_zero, add_zero, ← div_eq_mul_inv] at hlim
  exact hlim.congr (fun s ↦ (gARM_apply d m n τ s φ ω).symm)

end AdaptiveRMMapping

/-! ### 2. `WENO-ARMS`, `WENO-ARMA`, and Fifth-Order Convergence (`m = 2, n = 6, τ = 0, κ = 2`) -/

section ARMSSpecializations

open NumericalAnalysis

/-- Symmetric adaptive WENO-RM mapping function `g_ARMS` (`m = 2, n = 6, τ = 0, κ = 2`). -/
noncomputable def gARMS (d s χ ω : ℝ) : ℝ :=
  gARM d 2 6 0 s (phiSymm χ 2) ω

theorem gARMS_def (d s χ ω : ℝ) :
    gARMS d s χ ω = gARM d 2 6 0 s (phiSymm χ 2) ω := by rfl

/-- Asymmetric adaptive WENO-RM mapping function `g_ARMA` (`m = 2, n = 6, τ = 0, κ = 2`). -/
noncomputable def gARMA (d s χ ω : ℝ) : ℝ :=
  gARM d 2 6 0 s (phiAsymm χ 2) ω

theorem gARMA_def (d s χ ω : ℝ) :
    gARMA d s χ ω = gARM d 2 6 0 s (phiAsymm χ 2) ω := by rfl

private lemma rm260_poly_expand (d ω : ℝ) :
    rmDenomPoly d 2 6 0 ω =
      d ^ 6 - 7 * d ^ 5 * ω + 21 * d ^ 4 * ω ^ 2 +
        ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)) * ω ^ 3 := by
  rw [rmDenomPoly_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [rmCoeff_def, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
    Nat.le_refl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.choose]; ring

private lemma rm260_deriv_poly_expand (d ω : ℝ) :
    (6 + 1 : ℝ) * rmDenomPoly d 2 6 0 ω - deriv (rmDenomPoly d 2 6 0) ω * (ω - d) =
      ω ^ 2 * ((105 * d ^ 4 + 3 * d * ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4))) +
        4 * ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)) * ω) := by
  have hfn : rmDenomPoly d 2 6 0 = fun t : ℝ ↦
      d ^ 6 - 7 * d ^ 5 * t + 21 * d ^ 4 * t ^ 2 +
        ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)) * t ^ 3 := funext (rm260_poly_expand d)
  have hd : HasDerivAt (rmDenomPoly d 2 6 0)
      (-7 * d ^ 5 + 42 * d ^ 4 * ω +
        3 * ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)) * ω ^ 2) ω := by
    have h1 : HasDerivAt (fun t : ℝ ↦ d ^ 6 - 7 * d ^ 5 * t + 21 * d ^ 4 * t ^ 2)
        (-(7 * d ^ 5 * 1) + 21 * d ^ 4 * (2 * ω)) ω :=
      (((hasDerivAt_id ω).const_mul (7 * d ^ 5)).const_sub (d ^ 6)).add
        (by simpa using (hasDerivAt_pow 2 ω).const_mul (21 * d ^ 4))
    have h2 : HasDerivAt (fun t : ℝ ↦ ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)) * t ^ 3)
        (((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)) * (3 * ω ^ 2)) ω := by
      simpa using (hasDerivAt_pow 3 ω).const_mul ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4))
    have hid_fn : (fun t : ℝ ↦ d ^ 6 - 7 * d ^ 5 * t + 21 * d ^ 4 * t ^ 2) +
        (fun t : ℝ ↦ ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)) * t ^ 3) =
        rmDenomPoly d 2 6 0 := by ext t; rw [hfn]; simp [Pi.add_apply]
    convert (hid_fn ▸ h1.add h2) using 1; ring
  rw [hd.deriv, rm260_poly_expand]; ring

private lemma rm260_deriv_cond_pos (k : Fin 3) {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) :
    0 < (6 + 1 : ℝ) * rmDenomPoly (weno5LinearWeight k) 2 6 0 ω -
      deriv (rmDenomPoly (weno5LinearWeight k) 2 6 0) ω * (ω - weno5LinearWeight k) := by
  rw [rm260_deriv_poly_expand]
  refine mul_pos (sq_pos_of_pos hω.1) ?_
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> decide
  rcases hk with rfl | rfl | rfl
  · rw [weno5LinearWeight_zero]; norm_num; linarith [hω.1, hω.2]
  · rw [weno5LinearWeight_one]; norm_num; linarith [hω.1, hω.2]
  · rw [weno5LinearWeight_two]; norm_num; linarith [hω.1, hω.2]

private lemma weno5LinearWeight_mem_set (k : Fin 3) :
    weno5LinearWeight k ∈ ({1 / 10, 3 / 5, 3 / 10} : Set ℝ) := by
  fin_cases k <;> simp

private lemma weno5LinearWeight_mem_Ioo (k : Fin 3) : weno5LinearWeight k ∈ Ioo (0 : ℝ) 1 := by
  fin_cases k <;> norm_num

private lemma phiSymm_nonneg_Icc {χ : ℝ} (hχ0 : 0 ≤ χ) :
    ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ phiSymm χ 2 ω := fun ω _ ↦ by rw [phiSymm_def]; positivity

private lemma phiAsymm_nonneg_Icc {χ : ℝ} (hχ : -1 < χ) :
    ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ phiAsymm χ 2 ω := fun ω hω ↦ by
  rw [phiAsymm_def]
  have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2
  have h1χ : 0 ≤ 1 + χ := by linarith
  have hω0 : 0 ≤ ω := hω.1
  have h1 : 0 ≤ 1 + χ * ω := by rw [show 1 + χ * ω = (1 - ω) + (1 + χ) * ω by ring]; positivity
  exact mul_nonneg h1 (sq_nonneg _)

/-- Strict monotonicity of `gARMS` on `[0, 1]` for `0 ≤ χ ≤ 100`, `0 ≤ s`, and each ideal WENO5
linear weight. -/
theorem gARMS_strictMonoOn {χ s : ℝ} (hχ0 : 0 ≤ χ) (hχ100 : χ ≤ 100) (hs : 0 ≤ s) (k : Fin 3) :
    StrictMonoOn (gARMS (weno5LinearWeight k) s χ) (Icc 0 1) := by
  have hcont : ContinuousOn (phiSymm χ 2) (Icc 0 1) := by
    rw [show phiSymm χ 2 = fun ω ↦ (1 + χ * (ω - 1 / 2) ^ 2) * (ω * (1 - ω)) ^ 2 from
      funext (phiSymm_def χ 2)]; fun_prop
  rw [show gARMS (weno5LinearWeight k) s χ = gARM (weno5LinearWeight k) 2 6 0 s (phiSymm χ 2)
    from funext (gARMS_def (weno5LinearWeight k) s χ)]
  exact gARM_strictMonoOn (by decide) (fun _ hω ↦ rm260_denom_pos k hω)
    (fun _ hω _ ↦ rm260_deriv_cond_pos k hω) hs hcont (phiSymm_nonneg_Icc hχ0)
    (phiSymm_satisfiesAIMDiffCond hχ0 hχ100 (by simp) (weno5LinearWeight_mem_set k))

/-- Monotonicity of `gARMS` on `[0, 1]` for `0 ≤ χ ≤ 100`, `0 ≤ s`, and each ideal WENO5 linear
weight. -/
theorem gARMS_monotoneOn {χ s : ℝ} (hχ0 : 0 ≤ χ) (hχ100 : χ ≤ 100) (hs : 0 ≤ s) (k : Fin 3) :
    MonotoneOn (gARMS (weno5LinearWeight k) s χ) (Icc 0 1) :=
  (gARMS_strictMonoOn hχ0 hχ100 hs k).monotoneOn

/-- Strict monotonicity of `gARMA` on `[0, 1]` for all `-1 < χ`, `0 ≤ s`, and each ideal WENO5
linear weight. -/
theorem gARMA_strictMonoOn {χ s : ℝ} (hχ : -1 < χ) (hs : 0 ≤ s) (k : Fin 3) :
    StrictMonoOn (gARMA (weno5LinearWeight k) s χ) (Icc 0 1) := by
  have hcont : ContinuousOn (phiAsymm χ 2) (Icc 0 1) := by
    rw [show phiAsymm χ 2 = fun ω ↦ (1 + χ * ω) * (ω * (1 - ω)) ^ 2 from
      funext (phiAsymm_def χ 2)]; fun_prop
  rw [show gARMA (weno5LinearWeight k) s χ = gARM (weno5LinearWeight k) 2 6 0 s (phiAsymm χ 2)
    from funext (gARMA_def (weno5LinearWeight k) s χ)]
  exact gARM_strictMonoOn (by decide) (fun _ hω ↦ rm260_denom_pos k hω)
    (fun _ hω _ ↦ rm260_deriv_cond_pos k hω) hs hcont (phiAsymm_nonneg_Icc hχ)
    (phiAsymm_satisfiesAIMDiffCond_kappa_two hχ (by omega) (weno5LinearWeight_mem_Ioo k))

/-- Monotonicity of `gARMA` on `[0, 1]` for all `-1 < χ`, `0 ≤ s`, and each ideal WENO5 linear
weight. -/
theorem gARMA_monotoneOn {χ s : ℝ} (hχ : -1 < χ) (hs : 0 ≤ s) (k : Fin 3) :
    MonotoneOn (gARMA (weno5LinearWeight k) s χ) (Icc 0 1) :=
  (gARMA_strictMonoOn hχ hs k).monotoneOn

/-- Fifth-order critical-point accuracy of `WENO-ARMS` for `0 ≤ χ` and `0 ≤ sPos, sNeg`. -/
theorem wenoARMS_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ} {χ sPos sNeg : ℝ}
    (hχ0 : 0 ≤ χ) (hsPos : 0 ≤ sPos) (hsNeg : 0 ≤ sNeg)
    (hωPos : ∀ k : Fin 3, (fun h : ℝ ↦ ωPos h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gARMS (weno5LinearWeight k) sPos χ) (ωPos h))
            (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gARMS (weno5LinearWeight k) sNeg χ) (ωNeg h))
            (weno5Stencil f (x - h) h)) / h - deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hD : ∀ {s : ℝ}, 0 ≤ s → ∀ k : Fin 3,
      rmDenomPoly (weno5LinearWeight k) 2 6 0 (weno5LinearWeight k) +
        s * phiSymm χ 2 (weno5LinearWeight k) ≠ 0 := fun hs k ↦ by
    have hk := Ioo_subset_Icc_self (weno5LinearWeight_mem_Ioo k)
    exact (gARM_denom_pos (rm260_denom_pos k hk) hs (phiSymm_nonneg_Icc hχ0 _ hk)).ne'
  have hcont : ∀ k : Fin 3, ContinuousAt (phiSymm χ 2) (weno5LinearWeight k) := fun _ ↦ by
    rw [show phiSymm χ 2 = fun ω ↦ (1 + χ * (ω - 1 / 2) ^ 2) * (ω * (1 - ω)) ^ 2 from
      funext (phiSymm_def χ 2)]; fun_prop
  exact wenoARM_fifth_order hf (by omega) (hD hsPos) (hD hsNeg) hcont hcont hωPos hωNeg

/-- Fifth-order critical-point accuracy of `WENO-ARMA` for `-1 < χ` and `0 ≤ sPos, sNeg`. -/
theorem wenoARMA_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ} {χ sPos sNeg : ℝ}
    (hχ : -1 < χ) (hsPos : 0 ≤ sPos) (hsNeg : 0 ≤ sNeg)
    (hωPos : ∀ k : Fin 3, (fun h : ℝ ↦ ωPos h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gARMA (weno5LinearWeight k) sPos χ) (ωPos h))
            (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gARMA (weno5LinearWeight k) sNeg χ) (ωNeg h))
            (weno5Stencil f (x - h) h)) / h - deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hD : ∀ {s : ℝ}, 0 ≤ s → ∀ k : Fin 3,
      rmDenomPoly (weno5LinearWeight k) 2 6 0 (weno5LinearWeight k) +
        s * phiAsymm χ 2 (weno5LinearWeight k) ≠ 0 := fun hs k ↦ by
    have hk := Ioo_subset_Icc_self (weno5LinearWeight_mem_Ioo k)
    exact (gARM_denom_pos (rm260_denom_pos k hk) hs (phiAsymm_nonneg_Icc hχ _ hk)).ne'
  have hcont : ∀ k : Fin 3, ContinuousAt (phiAsymm χ 2) (weno5LinearWeight k) := fun _ ↦ by
    rw [show phiAsymm χ 2 = fun ω ↦ (1 + χ * ω) * (ω * (1 - ω)) ^ 2 from
      funext (phiAsymm_def χ 2)]; fun_prop
  exact wenoARM_fifth_order hf (by omega) (hD hsPos) (hD hsNeg) hcont hcont hωPos hωNeg

end ARMSSpecializations

/-! ### 3. Third-Order TVD Runge–Kutta Time Marching -/

section TVDRK3

/-- Three-stage third-order strong-stability-preserving (TVD) Runge–Kutta step (Eq. (47)),
instantiating `shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta` from
`PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta` at stage `3`. -/
noncomputable def tvdRK3Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (L : E → E) (u : E) : E :=
  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 3

theorem tvdRK3Step_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (L : E → E) (u : E) :
    tvdRK3Step dt L u = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 3 := by rfl

/-- Explicit three-stage Eq. (47) formula for `tvdRK3Step`:
`u^(1) = u + dt • L u`, `u^(2) = (3/4) • u + (1/4) • (u^(1) + dt • L u^(1))`,
`u^(3) = (1/3) • u + (2/3) • (u^(2) + dt • L u^(2))`. -/
theorem tvdRK3Step_eq_stages {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (L : E → E) (u : E) :
    tvdRK3Step dt L u =
      let u1 := u + dt • L u
      let u2 := (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • (u1 + dt • L u1)
      (1 / 3 : ℝ) • u + (2 / 3 : ℝ) • (u2 + dt • L u2) := by
  dsimp only
  have hs1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 1 = u + dt • L u := by
    have h := (ButcherTableau.isStageSolution_iff_forall.mp
      (shuOsherRK3Tableau_isStageSolution L dt u) 1).symm
    rw [Fin.sum_univ_three] at h
    simpa [shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
      shuOsherRK3Tableau_matrix_of_le (show (1 : Fin 3) ≤ 2 by decide)] using h
  have hs2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 2 =
      (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • ((u + dt • L u) + dt • L (u + dt • L u)) := by
    have h := (ButcherTableau.isStageSolution_iff_forall.mp
      (shuOsherRK3Tableau_isStageSolution L dt u) 2).symm
    rw [Fin.sum_univ_three] at h
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)), zero_smul, add_zero,
      shuOsherStages_zero, hs1] at h
    rw [h]; module
  rw [tvdRK3Step_def, shuOsherStages_three_eq_stageOut, ButcherTableau.stageOut_apply,
    Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two, shuOsherStages_zero, hs1, hs2]
  module

/-- Forward-Euler convex-combination representation of `tvdRK3Step` in terms of
`forwardEulerStep`. -/
theorem tvdRK3Step_eq_forwardEuler {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (L : E → E) (u : E) :
    let u1 := forwardEulerStep L dt u
    let u2 := (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • forwardEulerStep L dt u1
    tvdRK3Step dt L u = (1 / 3 : ℝ) • u + (2 / 3 : ℝ) • forwardEulerStep L dt u2 := by
  dsimp only
  simp only [forwardEulerStep_apply, tvdRK3Step_eq_stages]

private lemma tvdRK3Step_neg_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (L : E → E) (u : E) :
    tvdRK3Step (-dt) (fun v ↦ -L v) u = tvdRK3Step dt L u := by
  simp only [tvdRK3Step_eq_stages, neg_smul, smul_neg, neg_neg]

private lemma tvdRK3Step_convex_bound_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : E → ℝ} (hN : ConvexOn ℝ Set.univ N)
    {dt : ℝ} (hdt : 0 ≤ dt) {L : E → E} (hEuler : ∀ v : E, N (forwardEulerStep L dt v) ≤ N v)
    (u : E) : N (tvdRK3Step dt L u) ≤ N u := by
  have hFE : ∀ τ ∈ Set.Icc 0 dt, ∀ v : E, N (forwardEulerStep L τ v) ≤ N v := by
    intro τ hτ v
    rcases hdt.eq_or_lt with rfl | hdt_pos
    · have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      simp [hτ0, forwardEulerStep_apply]
    · have hθ0 : 0 ≤ τ / dt := div_nonneg hτ.1 hdt_pos.le
      have hθ1 : 0 ≤ 1 - τ / dt := sub_nonneg.mpr ((div_le_one hdt_pos).mpr hτ.2)
      have hlin : forwardEulerStep L τ v =
          (1 - τ / dt) • v + (τ / dt) • forwardEulerStep L dt v := by
        rw [forwardEulerStep_apply, forwardEulerStep_apply, smul_add, smul_smul,
          div_mul_cancel₀ _ hdt_pos.ne']
        module
      rw [hlin]
      have hconv := hN.2 (Set.mem_univ v) (Set.mem_univ (forwardEulerStep L dt v))
        hθ1 hθ0 (sub_add_cancel 1 (τ / dt))
      simp only [smul_eq_mul] at hconv
      nlinarith [hEuler v]
  rw [tvdRK3Step_def]
  exact (shuOsherRK3_strong_stability u hN hFE hdt le_rfl).2

/-- Strong stability preservation (TVD property) for any convex functional `N` on `E` under a
forward Euler CFL condition `∀ v, N (forwardEulerStep L dt v) ≤ N v`, derived from
`shuOsherRK3_strong_stability`. -/
theorem tvdRK3Step_convex_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : E → ℝ} (hN : ConvexOn ℝ Set.univ N)
    {dt : ℝ} {L : E → E} (hEuler : ∀ v : E, N (forwardEulerStep L dt v) ≤ N v) (u : E) :
    N (tvdRK3Step dt L u) ≤ N u := by
  rcases le_or_gt 0 dt with hdt | hdt
  · exact tvdRK3Step_convex_bound_nonneg hN hdt hEuler u
  · rw [← tvdRK3Step_neg_neg]
    refine tvdRK3Step_convex_bound_nonneg hN (neg_nonneg.mpr hdt.le) (fun v ↦ ?_) u
    simpa [forwardEulerStep_apply] using hEuler v

/-- Norm stability of the third-order TVD Runge–Kutta step under a forward Euler CFL condition
`∀ v, ‖forwardEulerStep L dt v‖ ≤ ‖v‖` in any real seminormed space. -/
theorem tvdRK3Step_norm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {dt : ℝ} {L : E → E} (hEuler : ∀ v : E, ‖forwardEulerStep L dt v‖ ≤ ‖v‖) (u : E) :
    ‖tvdRK3Step dt L u‖ ≤ ‖u‖ :=
  tvdRK3Step_convex_bound convexOn_univ_norm hEuler u

end TVDRK3

end Papers.arxiv_2209_13087
