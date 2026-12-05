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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2209_13087.MappedFramework
public import Papers.arxiv_2209_13087.ClassicalMapped
public import Papers.arxiv_2209_13087.AdaptiveAIM

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Source Discrepancies and Counterexamples (`arXiv:2209.13087`)

Standard-Lean-axiom (`propext`, `Classical.choice`, `Quot.sound`) disproofs and sharpness
witnesses for verified mathematical discrepancies in
`template.tex` (`arXiv:2209.13087`):

1. **Eq. (8) (`template.tex:161–166`)**: `errata_eq8_noncrit_refuted` and
   `errata_eq8_crit_refuted` refute the missing `(Δx)^2` factor in the non-critical branch and
   the missing square on `f''(x_j)` in the critical branch.
2. **Eq. (16) and Eq. (18) (`template.tex:221, 254–256`)**: `errata_eq18_distinct_exponents`
   shows the literal `m ≠ n` expression violates endpoint preservation, and
   `errata_eq18_deriv_endpoints_nonzero` shows `g'_{IM}(0) > 1` and `g'_{IM}(1) > 1` for all
   valid parameters.
3. **Eq. (20)–(23) (`template.tex:266–291`)**: `errata_eq20_rm_denom_neg` and
   `errata_eq20_rm_not_monotoneOn` show the WENO-RM denominator can change sign and fail
   monotonicity when `m ≤ n` and `τ = 1` (even `m = 2, n = 4, τ = 1, d = 1/10`).
4. **Eq. (27) (`template.tex:330–337`)**: `errata_eq27_odd_not_monotoneOn` refutes monotonicity
   under `n ≥ m - 1` when `n` is odd (`n = 3, m = 2, s = 100, d = 3/5`),
   `errata_eq27_deriv_zero_nonzero` proves `g'_{AIM}(0) = 1 ≠ 0` for all `2 ≤ n, m`, and
   `errata_eq27_m1_deriv_zero_sharp` shows `m = 1` violates `g'_{AIM}(0) = 1`.
5. **Eq. (34), `WENO-AIMS`, and Remark 2 (`template.tex:383, 395–397, 435–442`)**:
   `errata_eq34_phiSymm_chi1000_n4_fails`, `errata_eq34_phiSymm_chi100_n2_fails`,
   `errata_gAIMS_chi1000_n4_not_monotoneOn`, and `errata_gAIMS_chi100_n2_not_monotoneOn` refute
   the unconditional monotonicity claims for large `χ` or `n = 2`, while
   `errata_remark2_minAsymmOp_sharp` shows the strict `2 < κ` condition in Remark 2 is not needed.
6. **Sections 3.2–3.3 (`template.tex:473–513`)**: `errata_gAPMS_chi1000_not_monotoneOn` and
   `errata_gARMS_chi1000_not_monotoneOn` refute monotonicity at `χ = 1000`,
   `errata_gARMS_second_deriv_zero_nonzero` and `errata_gARMA_second_deriv_zero_nonzero` refute
   `g''_{ARM}(0) = 0` for `m = 2`, and `sAPMRM_lt_limit` proves `c * d * λ < c * d` for `h > 0`.

## Source correspondence

Corresponds to the source discrepancies documented in `README.md#formalization-notes` for
`template.tex` (`161–513`).

## Formalization Notes

This file formalizes the verified source discrepancy disproofs under standard Lean axioms.
-/

public section

open Filter Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2209_13087

/-! ### 1. Smoothness Indicator Asymptotic Branches -/

section Eq8Errata

/-- For `f(y) = y` at `x = 0`, `f'(0) = 1`, and the zeroth Jiang–Shu smoothness indicator equals
`h^2` for every step size `h`, so `β₀ / f'(0)^2` converges to `0` rather than `1` along `𝓝[≠] 0`
and `β₀ - f'(0)^2` is not `o(1)`. -/
theorem errata_eq8_noncrit_refuted :
    deriv (fun y : ℝ ↦ y) 0 = 1 ∧
      (∀ h : ℝ, NumericalAnalysis.weno5JSBeta 0
        (NumericalAnalysis.weno5Stencil (fun y : ℝ ↦ y) 0 h) = h ^ 2) ∧
      Tendsto (fun h : ℝ ↦ NumericalAnalysis.weno5JSBeta 0
        (NumericalAnalysis.weno5Stencil (fun y : ℝ ↦ y) 0 h) /
          deriv (fun y : ℝ ↦ y) 0 ^ 2) (𝓝[≠] 0) (𝓝 0) ∧
      ¬ Tendsto (fun h : ℝ ↦ NumericalAnalysis.weno5JSBeta 0
        (NumericalAnalysis.weno5Stencil (fun y : ℝ ↦ y) 0 h) /
          deriv (fun y : ℝ ↦ y) 0 ^ 2) (𝓝[≠] 0) (𝓝 1) ∧
      ¬ ((fun h : ℝ ↦ NumericalAnalysis.weno5JSBeta 0
        (NumericalAnalysis.weno5Stencil (fun y : ℝ ↦ y) 0 h) -
          deriv (fun y : ℝ ↦ y) 0 ^ 2 * 1) =o[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ))) := by
  have hd : deriv (fun y : ℝ ↦ y) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
  have hbeta : ∀ h : ℝ, NumericalAnalysis.weno5JSBeta 0
      (NumericalAnalysis.weno5Stencil (fun y : ℝ ↦ y) 0 h) = h ^ 2 := fun h ↦ by
    rw [NumericalAnalysis.weno5JSBeta_zero, NumericalAnalysis.weno5Stencil_zero,
      NumericalAnalysis.weno5Stencil_one, NumericalAnalysis.weno5Stencil_two]
    ring
  have ht0 : Tendsto (fun h : ℝ ↦ NumericalAnalysis.weno5JSBeta 0
      (NumericalAnalysis.weno5Stencil (fun y : ℝ ↦ y) 0 h) /
        deriv (fun y : ℝ ↦ y) 0 ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hpow : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine hpow.congr fun h ↦ ?_
    rw [hbeta h, hd]
    norm_num
  refine ⟨hd, hbeta, ht0, ?_, ?_⟩
  · intro ht1
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht0 ht1
    norm_num at h01
  · intro ho
    rw [Asymptotics.isLittleO_one_iff] at ho
    have hlim : Tendsto (fun h : ℝ ↦ h ^ 2 - 1) (𝓝[≠] 0) (𝓝 (-1)) := by
      have hc : Continuous (fun h : ℝ ↦ h ^ 2 - 1) := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have ho' : Tendsto (fun h : ℝ ↦ h ^ 2 - 1) (𝓝[≠] 0) (𝓝 0) := by
      refine ho.congr fun h ↦ ?_
      rw [hbeta h, hd]
      norm_num
    have h10 : (-1 : ℝ) = 0 := tendsto_nhds_unique hlim ho'
    norm_num at h10

/-- For `f(y) = 2 y^2` at `x = 0`, `f'(0) = 0` and `f''(0) = 4`, while the central Jiang–Shu
smoothness indicator equals `(13/12) * 16 * h^4` rather than `(13/12) * f''(0) * h^4`, so their
ratio equals `4` for all `h ≠ 0` and cannot converge to `1`. -/
theorem errata_eq8_crit_refuted :
    deriv (fun y : ℝ ↦ 2 * y ^ 2) 0 = 0 ∧
      iteratedDeriv 2 (fun y : ℝ ↦ 2 * y ^ 2) 0 = 4 ∧
      (∀ h : ℝ, NumericalAnalysis.weno5JSBeta 1
        (NumericalAnalysis.weno5Stencil (fun y : ℝ ↦ 2 * y ^ 2) 0 h) =
          (13 / 12 : ℝ) * 16 * h ^ 4) ∧
      (∀ h : ℝ, (13 / 12 : ℝ) * iteratedDeriv 2 (fun y : ℝ ↦ 2 * y ^ 2) 0 * h ^ 4 =
          (13 / 3 : ℝ) * h ^ 4) ∧
      (∀ h : ℝ, h ≠ 0 →
        NumericalAnalysis.weno5JSBeta 1
          (NumericalAnalysis.weno5Stencil (fun y : ℝ ↦ 2 * y ^ 2) 0 h) /
            ((13 / 12 : ℝ) * iteratedDeriv 2 (fun y : ℝ ↦ 2 * y ^ 2) 0 * h ^ 4) = 4) ∧
      ¬ Tendsto (fun h : ℝ ↦ NumericalAnalysis.weno5JSBeta 1
        (NumericalAnalysis.weno5Stencil (fun y : ℝ ↦ 2 * y ^ 2) 0 h) /
          ((13 / 12 : ℝ) * iteratedDeriv 2 (fun y : ℝ ↦ 2 * y ^ 2) 0 * h ^ 4))
        (𝓝[≠] 0) (𝓝 1) := by
  have hd0 : deriv (fun y : ℝ ↦ 2 * y ^ 2) 0 = 0 := by
    simp [(((hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 : ℝ)).deriv)]
  have hd2 : iteratedDeriv 2 (fun y : ℝ ↦ 2 * y ^ 2) 0 = 4 := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  have hbeta : ∀ h : ℝ, NumericalAnalysis.weno5JSBeta 1
      (NumericalAnalysis.weno5Stencil (fun y : ℝ ↦ 2 * y ^ 2) 0 h) =
        (13 / 12 : ℝ) * 16 * h ^ 4 := fun h ↦ by
    rw [NumericalAnalysis.weno5JSBeta_one, NumericalAnalysis.weno5Stencil_one,
      NumericalAnalysis.weno5Stencil_two, NumericalAnalysis.weno5Stencil_three]
    ring
  have hden : ∀ h : ℝ, (13 / 12 : ℝ) * iteratedDeriv 2 (fun y : ℝ ↦ 2 * y ^ 2) 0 * h ^ 4 =
      (13 / 3 : ℝ) * h ^ 4 := fun h ↦ by
    rw [hd2]
    ring
  have hratio : ∀ h : ℝ, h ≠ 0 → NumericalAnalysis.weno5JSBeta 1
      (NumericalAnalysis.weno5Stencil (fun y : ℝ ↦ 2 * y ^ 2) 0 h) /
        ((13 / 12 : ℝ) * iteratedDeriv 2 (fun y : ℝ ↦ 2 * y ^ 2) 0 * h ^ 4) = 4 := fun h hh ↦ by
    rw [hbeta h, hden h]
    field_simp [hh]
    norm_num
  refine ⟨hd0, hd2, hbeta, hden, hratio, ?_⟩
  intro ht1
  have ht4 : Tendsto (fun h : ℝ ↦ NumericalAnalysis.weno5JSBeta 1
      (NumericalAnalysis.weno5Stencil (fun y : ℝ ↦ 2 * y ^ 2) 0 h) /
        ((13 / 12 : ℝ) * iteratedDeriv 2 (fun y : ℝ ↦ 2 * y ^ 2) 0 * h ^ 4))
      (𝓝[≠] 0) (𝓝 4) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hratio h hh).symm
  have h41 : (4 : ℝ) = 1 := tendsto_nhds_unique ht4 ht1
  norm_num at h41

end Eq8Errata

/-! ### 2. WENO-IM Two-Exponent Typo and Endpoint Derivatives -/

section WenoIMErrata

/-- With distinct positive even exponents `n = 4` and `m = 2`, the raw two-exponent WENO-IM
formula fails both endpoint conditions `g(0) = 0` and `g(1) = 1` at `d = 1/10, A = 1/10`. -/
theorem errata_eq18_distinct_exponents :
    gIMRaw (1 / 10) (1 / 10) 4 2 0 = 99 / 1000 ∧
      gIMRaw (1 / 10) (1 / 10) 4 2 0 ≠ 0 ∧
      gIMRaw (1 / 10) (1 / 10) 4 2 1 = 829 / 1000 ∧
      gIMRaw (1 / 10) (1 / 10) 4 2 1 ≠ 1 := by
  simp only [gIMRaw_def]
  norm_num

/-- For all valid parameters `d ∈ (0, 1)`, `0 < A`, and positive even `n ≥ 2`, the WENO-IM
mapping `gIM d A n` has endpoint derivatives strictly greater than `1`, hence nonzero at both
`0` and `1`. -/
theorem errata_eq18_deriv_endpoints_nonzero {d A : ℝ} {n : ℕ}
    (hd : d ∈ Ioo (0 : ℝ) 1) (hA : 0 < A) (hnEven : Even n) (hn2 : 2 ≤ n) :
    1 < deriv (gIM d A n) 0 ∧ deriv (gIM d A n) 0 ≠ 0 ∧
      1 < deriv (gIM d A n) 1 ∧ deriv (gIM d A n) 1 ≠ 0 := by
  have h0 : deriv (gIM d A n) 0 = 1 + 1 / (A * d ^ (n - 1)) :=
    (hasDerivAt_gIM_zero hd hA hnEven hn2).deriv
  have h1 : deriv (gIM d A n) 1 = 1 + 1 / (A * (1 - d) ^ (n - 1)) :=
    (hasDerivAt_gIM_one hd hA hn2).deriv
  have hp0 : 0 < 1 / (A * d ^ (n - 1)) :=
    div_pos one_pos (mul_pos hA (pow_pos hd.1 _))
  have hp1 : 0 < 1 / (A * (1 - d) ^ (n - 1)) :=
    div_pos one_pos (mul_pos hA (pow_pos (sub_pos.mpr hd.2) _))
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end WenoIMErrata

/-! ### 3. WENO-RM Denominator Sign Change and Monotonicity Failure -/

section WenoRMErrata

/-- For `d = 1/10, m = 2, n = 4, τ = 1` (satisfying `m ≤ n`), the WENO-RM denominator polynomial
is strictly negative at `ω = 4/100`. -/
theorem errata_eq20_rm_denom_neg :
    rmDenomPoly (1 / 10) 2 4 1 (4 / 100) = -9891 / 781250000 ∧
      rmDenomPoly (1 / 10) 2 4 1 (4 / 100) < 0 := by
  simp only [rmDenomPoly_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, rmCoeff_def]
  norm_num [Nat.choose]

/-- For `d = 1/10, m = 2, n = 4, τ = 1`, `gRM` is not monotone on `[0, 1]`, as
`gRM (1/10) 2 4 1 (4/100) > gRM (1/10) 2 4 1 (1/10) = 1/10`. -/
theorem errata_eq20_rm_not_monotoneOn :
    ¬ MonotoneOn (gRM (1 / 10) 2 4 1) (Icc 0 1) := by
  intro hmono
  have hle := hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num : (4 / 100 : ℝ) ≤ 1 / 10)
  rw [gRM_target, gRM_def, errata_eq20_rm_denom_neg.1] at hle
  norm_num at hle

end WenoRMErrata

/-! ### 4. WENO-AIM Odd-Exponent Non-Monotonicity and Endpoint Derivative Claims -/

section WenoAIMErrata

/-- For odd `n = 3` and `m = 2` (satisfying `n ≥ m - 1`), `gAIM (3/5) 100 3 2` fails monotonicity
on `[0, 1]`, taking a negative value at `ω = 1/100` while vanishing at `0`. -/
theorem errata_eq27_odd_not_monotoneOn :
    ¬ MonotoneOn (gAIM (3 / 5) 100 3 2) (Icc 0 1) := by
  intro hmono
  have hle := hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 100)
  rw [gAIM_def, gAIM_def] at hle
  norm_num at hle

/-- For all `d ∈ (0, 1)`, `s : ℝ`, `2 ≤ n`, and `2 ≤ m`, the first derivative of `gAIM` at `0`
equals `1`, hence never vanishes. -/
theorem errata_eq27_deriv_zero_nonzero {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (s : ℝ)
    {n m : ℕ} (hn2 : 2 ≤ n) (hm2 : 2 ≤ m) :
    deriv (gAIM d s n m) 0 = 1 ∧ deriv (gAIM d s n m) 0 ≠ 0 := by
  have h1 : deriv (gAIM d s n m) 0 = 1 := (hasDerivAt_gAIM_zero hd hn2 hm2).deriv
  exact ⟨h1, by rw [h1]; exact one_ne_zero⟩

/-- When `m = 1`, `deriv (gAIM (1/10) 1 4 1) 0 = 1001 ≠ 1`, confirming `1 < m` is sharp for
unit endpoint derivatives. -/
theorem errata_eq27_m1_deriv_zero_sharp :
    deriv (gAIM (1 / 10) 1 4 1) 0 = 1001 ∧ deriv (gAIM (1 / 10) 1 4 1) 0 ≠ 1 := by
  let D : ℝ → ℝ := fun t ↦ (t - 1 / 10) ^ 4 + 1 * (t * (1 - t)) ^ 1
  have hg_eq : gAIM (1 / 10) 1 4 1 = rationalMapping (1 / 10) 4 D := by
    ext t
    rw [gAIM_def, rationalMapping_def]
  have hD : HasDerivAt D (4 * (0 - 1 / 10 : ℝ) ^ 3 + 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - 1 / 10) ^ 4) (4 * (0 - 1 / 10 : ℝ) ^ 3 * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).sub_const (1 / 10)).fun_pow 4
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 * (t * (1 - t)) ^ 1) (1 * (1 * (1 - 0) + 0 * (-1))) 0 := by
      have hq : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 * (1 - 0) + 0 * (-1)) 0 :=
        (hasDerivAt_id (0 : ℝ)).fun_mul ((hasDerivAt_id (0 : ℝ)).const_sub 1)
      simpa using hq.const_mul (1 : ℝ)
    convert h1.fun_add h2 using 1
    norm_num
  have hD0 : D 0 ≠ 0 := by norm_num [D]
  have hrat := hasDerivAt_rationalMapping (d := 1 / 10) (n := 4) hD hD0
  rw [hg_eq, hrat.deriv]
  norm_num [D]

end WenoAIMErrata

/-! ### 5. Differential Condition and Monotonicity Failures for `WENO-AIMS`, and Remark 2 -/

section WenoAIMSErrata

/-- The symmetric operator `phiSymm 1000 2` fails the generalized AIM differential condition for
`n = 4` and `d = 1/10` at `ω = 51/100`. -/
theorem errata_eq34_phiSymm_chi1000_n4_fails :
    ¬ SatisfiesAIMDiffCond (phiSymm 1000 2) (phiSymmDeriv 1000 2) 4 (1 / 10) := by
  intro hcond
  rw [SatisfiesAIMDiffCond_def] at hcond
  have h := (hcond (51 / 100) ⟨by norm_num, by norm_num⟩).2
  rw [phiSymm_def, phiSymmDeriv_def] at h
  norm_num at h

/-- The symmetric operator `phiSymm 100 2` fails the generalized AIM differential condition for
`n = 2` and `d = 1/10` at `ω = 11/20`. -/
theorem errata_eq34_phiSymm_chi100_n2_fails :
    ¬ SatisfiesAIMDiffCond (phiSymm 100 2) (phiSymmDeriv 100 2) 2 (1 / 10) := by
  intro hcond
  rw [SatisfiesAIMDiffCond_def] at hcond
  have h := (hcond (11 / 20) ⟨by norm_num, by norm_num⟩).2
  rw [phiSymm_def, phiSymmDeriv_def] at h
  norm_num at h

/-- `gAIMPhi (1/10) 10000 4 (phiSymm 1000 2)` fails monotonicity on `[0, 1]` between `1/2` and
`11/20`. -/
theorem errata_gAIMS_chi1000_n4_not_monotoneOn :
    ¬ MonotoneOn (gAIMPhi (1 / 10) 10000 4 (phiSymm 1000 2)) (Icc 0 1) := by
  intro hmono
  have hle := hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num : (1 / 2 : ℝ) ≤ 11 / 20)
  rw [gAIMPhi_apply, gAIMPhi_apply, phiSymm_apply, phiSymm_apply] at hle
  norm_num at hle

/-- `gAIMPhi (1/10) 10000 2 (phiSymm 100 2)` fails monotonicity on `[0, 1]` between `109/200` and
`113/200`. -/
theorem errata_gAIMS_chi100_n2_not_monotoneOn :
    ¬ MonotoneOn (gAIMPhi (1 / 10) 10000 2 (phiSymm 100 2)) (Icc 0 1) := by
  intro hmono
  have hle := hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num : (109 / 200 : ℝ) ≤ 113 / 200)
  rw [gAIMPhi_apply, gAIMPhi_apply, phiSymm_apply, phiSymm_apply] at hle
  norm_num at hle

/-- The asymmetric minimum operator `minAsymmOp 2 3` is already a generalized width operator even
though `κ = 2` fails `2 < κ`. -/
theorem errata_remark2_minAsymmOp_sharp :
    IsGenWidthOperator (minAsymmOp 2 3) ∧ ¬ ((2 : ℕ) < 2) :=
  ⟨minAsymmOp_isGenWidthOperator le_rfl (by omega), Nat.lt_irrefl 2⟩

end WenoAIMSErrata

/-! ### 6. Adaptive WENO-PM and WENO-RM Discrepancies -/

section AdaptivePMRMErrata

/-- For `d = 1/10, n = 6, s = 1, χ = 1000`, the adaptive PM mapping with `phiSymm 1000 2` fails
monotonicity on `[0, 1]` between `113/200` and `23/40`. -/
theorem errata_gAPMS_chi1000_not_monotoneOn :
    ¬ MonotoneOn
      (rationalMapping (1 / 10) 6
        (fun t ↦ (pmC1 (1 / 10) 6 t * (t + pmC2 (1 / 10) 6 t))⁻¹ + 1 * phiSymm 1000 2 t))
      (Icc 0 1) := by
  intro hmono
  have hle := hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num : (113 / 200 : ℝ) ≤ 23 / 40)
  simp only [rationalMapping_def, pmC1_def, pmC2_def, phiSymm_apply] at hle
  norm_num at hle

/-- For `d = 1/10, m = 2, n = 6, τ = 0, s = 1, χ = 1000`, the adaptive RM mapping with
`phiSymm 1000 2` fails monotonicity on `[0, 1]` between `113/200` and `23/40`. -/
theorem errata_gARMS_chi1000_not_monotoneOn :
    ¬ MonotoneOn
      (rationalMapping (1 / 10) 6
        (fun t ↦ rmDenomPoly (1 / 10) 2 6 0 t + 1 * phiSymm 1000 2 t))
      (Icc 0 1) := by
  intro hmono
  have hle := hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num : (113 / 200 : ℝ) ≤ 23 / 40)
  simp only [rationalMapping_def, rmDenomPoly_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, rmCoeff_def, phiSymm_apply] at hle
  norm_num [Nat.choose] at hle

private theorem rm260_poly_formula (d ω : ℝ) :
    rmDenomPoly d 2 6 0 ω =
      d ^ 6 - 7 * d ^ 5 * ω + 21 * d ^ 4 * ω ^ 2 +
        ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)) * ω ^ 3 := by
  simp only [rmDenomPoly_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, rmCoeff_def]
  norm_num [Nat.choose]
  ring

private theorem iteratedDeriv_two_monomial_zero (k : ℝ) {m : ℕ} (hm : 3 ≤ m) :
    iteratedDeriv 2 (fun t : ℝ ↦ k * t ^ m) 0 = 0 := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow, zero_pow (by omega), mul_zero, mul_zero]

private theorem iteratedDeriv_two_pow2_zero (k : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ k * t ^ 2) 0 = 2 * k := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  norm_num [Nat.descFactorial]
  ring

private theorem iteratedDeriv_two_poly2_7 (c₂ c₃ c₄ c₅ c₆ c₇ : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦
      c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6 + c₇ * t ^ 7) 0 =
      2 * c₂ := by
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  rw [iteratedDeriv_two_pow2_zero, iteratedDeriv_two_monomial_zero _ (by decide),
    iteratedDeriv_two_monomial_zero _ (by decide), iteratedDeriv_two_monomial_zero _ (by decide),
    iteratedDeriv_two_monomial_zero _ (by decide), iteratedDeriv_two_monomial_zero _ (by decide)]
  ring

private theorem arm260_iteratedDeriv_two_zero {d s c : ℝ} (hd : d ≠ 0) {φ : ℝ → ℝ}
    (hcd : ContDiffAt ℝ 2 φ 0) (hφ0 : φ 0 = 0) (hφ1 : deriv φ 0 = 0)
    (hφ2 : iteratedDeriv 2 φ 0 = c) :
    iteratedDeriv 2 (rationalMapping d 6 (fun t ↦ rmDenomPoly d 2 6 0 t + s * φ t)) 0 =
      s * c / d ^ 5 := by
  let P : ℝ → ℝ := rmDenomPoly d 2 6 0
  let D : ℝ → ℝ := fun t ↦ P t + s * φ t
  let N : ℝ → ℝ := fun t ↦ d * D t + (t - d) ^ 7
  let a3 : ℝ := (1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)
  let R : ℝ → ℝ := fun t ↦
    0 * t ^ 2 + (d * a3 + 35 * d ^ 4) * t ^ 3 + (-35 * d ^ 3) * t ^ 4 +
      (21 * d ^ 2) * t ^ 5 + (-7 * d) * t ^ 6 + 1 * t ^ 7
  have hP_cd : ContDiffAt ℝ 2 P 0 := by
    have hfn : P = fun t ↦ d ^ 6 - 7 * d ^ 5 * t + 21 * d ^ 4 * t ^ 2 + a3 * t ^ 3 :=
      funext (rm260_poly_formula d)
    rw [hfn]
    fun_prop
  have hD_cd : ContDiffAt ℝ 2 D 0 := hP_cd.add (contDiffAt_const.mul hcd)
  have hD0 : D 0 = d ^ 6 := by
    simp only [D, P, rm260_poly_formula, hφ0]
    ring
  have hD0_ne : D 0 ≠ 0 := by rw [hD0]; exact pow_ne_zero 6 hd
  have hEq : rationalMapping d 6 D =ᶠ[𝓝 0] fun t ↦ N t * (D t)⁻¹ := by
    filter_upwards [hD_cd.continuousAt.eventually_ne hD0_ne] with t ht
    rw [rationalMapping_def]
    dsimp only [N]
    field_simp [ht]
  rw [Filter.EventuallyEq.iteratedDeriv_eq 2 hEq]
  have hR_eq : (fun t : ℝ ↦ d * P t + (t - d) ^ 7) = R := by
    ext t
    simp only [P, rm260_poly_formula, R, a3]
    ring
  have hN_eq : N = fun t ↦ R t + (d * s) * φ t := by
    ext t
    have hR_eval := congrFun hR_eq t
    dsimp only [N, D]
    rw [show d * (P t + s * φ t) + (t - d) ^ 7 = (d * P t + (t - d) ^ 7) + (d * s) * φ t by
      ring, hR_eval]
  have hN_cd : ContDiffAt ℝ 2 N 0 := (contDiffAt_const.mul hD_cd).add
    ((contDiffAt_id.sub contDiffAt_const).pow 7)
  have hR_cd : ContDiffAt ℝ 2 R 0 := by
    dsimp only [R]
    fun_prop
  have hds_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ (d * s) * φ t) 0 := contDiffAt_const.mul hcd
  have hN0 : N 0 = 0 := by
    simp only [N, D, P, rm260_poly_formula, hφ0]
    ring
  have hN1 : deriv N 0 = 0 := by
    have hpow : ∀ (k : ℝ) (m : ℕ), 2 ≤ m → HasDerivAt (fun t : ℝ ↦ k * t ^ m) 0 0 := by
      intro k m hm
      convert (hasDerivAt_pow m (0 : ℝ)).const_mul k using 1
      simp [zero_pow (by omega : m - 1 ≠ 0)]
    have hR1 : HasDerivAt R 0 0 := by
      dsimp only [R]
      convert ((((hpow 0 2 (by decide)).fun_add
        (hpow (d * a3 + 35 * d ^ 4) 3 (by decide))).fun_add
        (hpow (-35 * d ^ 3) 4 (by decide))).fun_add
        (hpow (21 * d ^ 2) 5 (by decide))).fun_add
        (hpow (-7 * d) 6 (by decide)) |>.fun_add (hpow 1 7 (by decide)) using 1
      ring
    have hds1 : HasDerivAt (fun t : ℝ ↦ (d * s) * φ t) 0 0 := by
      have hdiff : DifferentiableAt ℝ φ 0 := hcd.differentiableAt (by norm_num)
      convert hdiff.hasDerivAt.const_mul (d * s) using 1
      rw [hφ1, mul_zero]
    rw [hN_eq]
    convert (hR1.fun_add hds1).deriv using 1
    ring
  have hR2 : iteratedDeriv 2 R 0 = 0 := by
    dsimp only [R]
    rw [iteratedDeriv_two_poly2_7]
    ring
  have hN2 : iteratedDeriv 2 N 0 = d * s * c := by
    rw [hN_eq, iteratedDeriv_fun_add hR_cd hds_cd, hR2, zero_add,
      iteratedDeriv_const_mul_field, hφ2]
  rw [show (fun t ↦ N t * (D t)⁻¹) = N * D⁻¹ from rfl]
  rw [iteratedDeriv_mul hN_cd (hD_cd.inv hD0_ne)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul]
  rw [hN0, hN1, hN2]
  simp only [Pi.inv_apply, mul_zero, zero_mul, zero_add]
  rw [hD0]
  field_simp [hd]

/-- For `d ∈ (0, 1)`, `0 < s`, and `0 ≤ χ`, the second derivative at `0` of the adaptive
`WENO-ARMS` mapping (`m = 2, n = 6, τ = 0, κ = 2`) equals `s * (χ + 4) / (2 * d^5) ≠ 0`,
refuting `g''_{ARM}(0) = 0`. -/
theorem errata_gARMS_second_deriv_zero_nonzero {d s χ : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hs : 0 < s) (hχ : 0 ≤ χ) :
    iteratedDeriv 2
        (rationalMapping d 6 (fun t ↦ rmDenomPoly d 2 6 0 t + s * phiSymm χ 2 t)) 0 =
      s * (χ + 4) / (2 * d ^ 5) ∧
    iteratedDeriv 2
        (rationalMapping d 6 (fun t ↦ rmDenomPoly d 2 6 0 t + s * phiSymm χ 2 t)) 0 ≠ 0 := by
  have hphi_eq : phiSymm χ 2 = fun t : ℝ ↦
      (1 + χ / 4) * t ^ 2 + (-2 - 3 * χ / 2) * t ^ 3 + (1 + 13 * χ / 4) * t ^ 4 +
        (-3 * χ) * t ^ 5 + χ * t ^ 6 + 0 * t ^ 7 := by
    ext t
    simp only [phiSymm_apply]
    ring
  have hcd : ContDiffAt ℝ 2 (phiSymm χ 2) 0 := by
    rw [hphi_eq]
    fun_prop
  have hφ0 : phiSymm χ 2 0 = 0 := by simp [phiSymm_apply]
  have hφ1 : deriv (phiSymm χ 2) 0 = 0 := (phiSymm_boundary_deriv χ le_rfl).1.deriv
  have hφ2 : iteratedDeriv 2 (phiSymm χ 2) 0 = (χ + 4) / 2 := by
    rw [hphi_eq, iteratedDeriv_two_poly2_7]
    ring
  have heq := arm260_iteratedDeriv_two_zero (s := s) hd.1.ne' hcd hφ0 hφ1 hφ2
  have heq' : iteratedDeriv 2
      (rationalMapping d 6 (fun t ↦ rmDenomPoly d 2 6 0 t + s * phiSymm χ 2 t)) 0 =
      s * (χ + 4) / (2 * d ^ 5) := by
    rw [heq]
    ring
  have hpos : 0 < s * (χ + 4) / (2 * d ^ 5) := by
    have hd0 : 0 < d := hd.1
    positivity
  exact ⟨heq', by rw [heq']; exact hpos.ne'⟩

/-- For `d ∈ (0, 1)`, `0 < s`, and any `χ : ℝ`, the second derivative at `0` of the adaptive
`WENO-ARMA` mapping (`m = 2, n = 6, τ = 0, κ = 2`) equals `2 * s / d^5 ≠ 0`, refuting
`g''_{ARM}(0) = 0`. -/
theorem errata_gARMA_second_deriv_zero_nonzero {d s χ : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hs : 0 < s) :
    iteratedDeriv 2
        (rationalMapping d 6 (fun t ↦ rmDenomPoly d 2 6 0 t + s * phiAsymm χ 2 t)) 0 =
      2 * s / d ^ 5 ∧
    iteratedDeriv 2
        (rationalMapping d 6 (fun t ↦ rmDenomPoly d 2 6 0 t + s * phiAsymm χ 2 t)) 0 ≠ 0 := by
  have hphi_eq : phiAsymm χ 2 = fun t : ℝ ↦
      (1 : ℝ) * t ^ 2 + (χ - 2) * t ^ 3 + (1 - 2 * χ) * t ^ 4 + χ * t ^ 5 +
        0 * t ^ 6 + 0 * t ^ 7 := by
    ext t
    simp only [phiAsymm_apply]
    ring
  have hcd : ContDiffAt ℝ 2 (phiAsymm χ 2) 0 := by
    rw [hphi_eq]
    fun_prop
  have hφ0 : phiAsymm χ 2 0 = 0 := by simp [phiAsymm_apply]
  have hφ1 : deriv (phiAsymm χ 2) 0 = 0 := (phiAsymm_boundary_deriv χ le_rfl).1.deriv
  have hφ2 : iteratedDeriv 2 (phiAsymm χ 2) 0 = 2 := by
    rw [hphi_eq, iteratedDeriv_two_poly2_7]
    ring
  have heq := arm260_iteratedDeriv_two_zero (s := s) hd.1.ne' hcd hφ0 hφ1 hφ2
  have heq' : iteratedDeriv 2
      (rationalMapping d 6 (fun t ↦ rmDenomPoly d 2 6 0 t + s * phiAsymm χ 2 t)) 0 =
      2 * s / d ^ 5 := by
    rw [heq]
    ring
  have hpos : 0 < 2 * s / d ^ 5 := by
    have hd0 : 0 < d := hd.1
    positivity
  exact ⟨heq', by rw [heq']; exact hpos.ne'⟩

/-- For any positive `c`, `d`, `h`, and nonnegative smoothness indicators `β`, the adaptive
scaling parameter `c * d * aimLambda β (h ^ 5)` is strictly less than `c * d`. -/
theorem sAPMRM_lt_limit {c d h : ℝ} {β : Fin 3 → ℝ} (hc : 0 < c) (hd : 0 < d)
    (hβ : ∀ k : Fin 3, 0 ≤ β k) (hh : 0 < h) :
    c * d * aimLambda β (h ^ 5) < c * d := by
  rw [aimLambda_def]
  have hmin_le : min (β 0) (min (β 1) (β 2)) ≤ max (β 0) (max (β 1) (β 2)) :=
    (min_le_left _ _).trans (le_max_left _ _)
  have hmax_nn : 0 ≤ max (β 0) (max (β 1) (β 2)) := le_max_of_le_left (hβ 0)
  have hh5 : 0 < h ^ 5 := pow_pos hh 5
  have hlt : min (β 0) (min (β 1) (β 2)) / (max (β 0) (max (β 1) (β 2)) + h ^ 5) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  have hcd : 0 < c * d := mul_pos hc hd
  nlinarith

end AdaptivePMRMErrata

end Papers.arxiv_2209_13087
