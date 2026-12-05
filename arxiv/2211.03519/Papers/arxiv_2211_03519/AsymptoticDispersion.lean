module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu Paşa, "Unbounded eigenfunctions in the
   stability problem for a three-layer flow in porous media", arXiv:2211.03519,
   https://arxiv.org/abs/2211.03519. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2211_03519.StabilityProblem

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

/-!
# Asymptotic Dispersion Analysis and Growth-Rate Branches

This module formalizes the high-wavenumber ($k \to \infty$) asymptotic theory of the three-layer
Hele-Shaw algebraic stability system from Section 3 of Gelu Paşa, *Unbounded eigenfunctions in the
stability problem for a three-layer flow in porous media* (`arXiv:2211.03519v1`), in Lean with
standard axioms.

As $k \to \infty$, the cubic surface-tension terms in $E_a(k)$ and $E_b(k)$ dominate so that
$E_b(k) / E_a(k) \to T_b / T_a$. Solving the dispersion equation
$e^{2 k (a - b)} c(k) h(k) - g(k) d(k) = 0$ as a quadratic in $1 / \sigma(k)$ yields two explicit
real growth-rate branches `dispersionBranch1` and `dispersionBranch2` satisfying $d(k) \to 0$
($\sigma_1(k) \sim E_a(k) / (\mu_L + \mu)$) and $g(k) \to 0$
($\sigma_2(k) \sim E_b(k) / (\mu_R + \mu)$), while clarifying the exact surface-tension
non-resonance and branch-continuity hypotheses required in Section 3.

## Main declarations

- `tendsto_edgeTermB_div_edgeTermA`, `tendsto_edgeTermA_div_edgeTermB`: asymptotic surface-tension
  limits $E_b(k) / E_a(k) \to T_b / T_a$ and $E_a(k) / E_b(k) \to T_a / T_b$ as $k \to \infty$.
- `tendsto_coeffC_of_tendsto_coeffD`, `tendsto_coeffG_of_tendsto_coeffD`,
  `tendsto_coeffH_of_tendsto_coeffD`, `remark2_limits_ne_zero_of_tendsto_coeffD`: exact asymptotic
  limits of $(c(k), g(k), h(k))$ when $d(k) \to 0$ and sharp surface-tension non-vanishing criteria
  $T_b / T_a \ne (\mu_R \pm \mu) / (\mu_L + \mu)$.
- `tendsto_coeffH_of_tendsto_coeffG`, `tendsto_coeffD_of_tendsto_coeffG`,
  `tendsto_coeffC_of_tendsto_coeffG`, `remark2_limits_ne_zero_of_tendsto_coeffG`: symmetric limits
  when $g(k) \to 0$, proving unconditional negativity of the limits of $h(k)$ and $c(k)$ under
  $0 \le \mu_L < \mu < \mu_R$ and $T_a, T_b > 0$ together with the sharp criterion
  $T_a / T_b \ne (\mu_L + \mu) / (\mu_R + \mu)$ for $\lim_{k \to \infty} d(k) \ne 0$.
- `branchThreshold`, `dispersionBranch1`, `dispersionBranch2`: high-wavenumber negativity threshold
  and explicit real quadratic growth-rate branches solving `dispersionLHS = 0`, with continuity on
  `[branchThreshold + 1, ∞)`, $d(k) \to 0$ / $g(k) \to 0$ limits, and unit asymptotic ratios
  `tendsto_dispersionBranch1_ratio` and `tendsto_dispersionBranch2_ratio`.
- `eventually_abs_edgeTermA_div_le`, `eventually_coeffs_bounded`,
  `tendsto_exp_mul_coeffC_mul_coeffH`, `tendsto_coeffD_mul_coeffG`: unconditional high-wavenumber
  boundedness of $(c(k), d(k), g(k), h(k))$ and vanishing product $d(k) g(k) \to 0$.
- `tendsto_coeffD_and_coeffG_of_ratio_eq`, `tendsto_coeffD_or_coeffG_of_continuousOn`:
  unconditional simultaneous convergence when $(\mu_L + \mu) / T_a = (\mu_R + \mu) / T_b$, and
  sharp repaired disjunction $d(k) \to 0 \lor g(k) \to 0$ for branches continuous on $[K, \infty)$.
- `remark2_coeffG_zero_counterexample`, `remark2_coeffH_zero_counterexample`,
  `remark2_coeffD_zero_counterexample`, `alternatingGrowthRate`,
  `alternatingGrowthRate_counterexample`: explicit standing-assumption-compliant counterexamples.

## Source correspondence

- Asymptotic coefficient limits in Section 3, Remark 2:
  `tendsto_edgeTermA_div_of_tendsto_coeffD`, `tendsto_coeffC_of_tendsto_coeffD`,
  `tendsto_coeffG_of_tendsto_coeffD`, `tendsto_coeffH_of_tendsto_coeffD`,
  `remark2_limits_ne_zero_of_tendsto_coeffD`, `tendsto_edgeTermB_div_of_tendsto_coeffG`,
  `tendsto_coeffH_of_tendsto_coeffG`, `tendsto_coeffD_of_tendsto_coeffG`,
  `tendsto_coeffC_of_tendsto_coeffG`, and `remark2_limits_ne_zero_of_tendsto_coeffG`.
- High-wavenumber boundedness of $c(k), d(k), g(k), h(k)$ and product limit $d(k) g(k) \to 0$ in
  Section 3, Proposition 1:
  `tendsto_edgeTermB_div_edgeTermA`, `eventually_abs_edgeTermA_div_le`,
  `eventually_coeffs_bounded`, `tendsto_exp_mul_coeffC_mul_coeffH`, `tendsto_coeffD_mul_coeffG`,
  `tendsto_coeffD_and_coeffG_of_ratio_eq`, and `tendsto_coeffD_or_coeffG_of_continuousOn`.
- Asymptotic growth-rate branches in Section 3, Remark 3:
  `dispersionBranch1`, `dispersionBranch2`, `tendsto_coeffD_dispersionBranch1`,
  `tendsto_coeffG_dispersionBranch2`, `tendsto_dispersionBranch1_ratio`, and
  `tendsto_dispersionBranch2_ratio`.

## Formalization Notes

1. **Surface-tension resonance locus in Section 3, Remark 2 ( and )**:
   In `arXiv:2211.03519v1`, Remark 2 computes the limit formulas
   $\lim_{k \to \infty} g(k) = \mu_R + \mu - (T_b / T_a)(\mu_L + \mu)$,
   $\lim_{k \to \infty} h(k) = \mu_R - \mu - (T_b / T_a)(\mu_L + \mu)$, and
   $\lim_{k \to \infty} c(k) = -2\mu$ under $d(k) \to 0$, but asserts unconditionally in
   – that all three limits are nonzero. Under the standing assumptions
   $T_a, T_b > 0$ and $0 < \mu_L < \mu < \mu_R$, $\lim_{k \to \infty} g(k) = 0$ when
   $T_b / T_a = (\mu_R + \mu) / (\mu_L + \mu)$ (`remark2_coeffG_zero_counterexample`),
   $\lim_{k \to \infty} h(k) = 0$ when $T_b / T_a = (\mu_R - \mu) / (\mu_L + \mu)$
   (`remark2_coeffH_zero_counterexample`), and under $g(k) \to 0$
   $\lim_{k \to \infty} d(k) = 0$ when $T_a / T_b = (\mu_L + \mu) / (\mu_R + \mu)$
   (`remark2_coeffD_zero_counterexample`), whereas $\lim_{k \to \infty} c(k) < 0$ and
   $\lim_{k \to \infty} h(k) = -2\mu < 0$ are unconditionally nonzero under .
2. **Branch-continuity hypothesis in Section 3, Proposition 1**:
   In `arXiv:2211.03519v1`, Proposition 1 proves that $c(k), h(k)$ remain bounded and hence
   $d(k) g(k) \to 0$, then concludes directly that either $d(k) \to 0$ or $g(k) \to 0$. Because
    is pointwise in $k$, when $(\mu_L + \mu) / T_a \ne (\mu_R + \mu) / T_b$ a function
   $\sigma(k)$ can switch between the two quadratic dispersion branches across integer wavenumbers
   so that `dispersionLHS = 0` and $\sigma(k) \ne 0$ for all $k > 0$ while neither $d(k) \to 0$ nor
   $g(k) \to 0$ (`alternatingGrowthRate_counterexample`). Continuity of $\sigma$ on $[K, \infty)$
   prevents branch switching and restores $d(k) \to 0 \lor g(k) \to 0$
   (`tendsto_coeffD_or_coeffG_of_continuousOn`).
-/

public section

namespace Papers.arxiv_2211_03519

/-! ### 1. Continuity, Pointwise Congruence, and Asymptotic Wavenumber Ratios -/

/-- Global continuity of the upstream interface wavenumber function $E_a(k)$. -/
theorem continuous_edgeTermA (μL μ U Ta : ℝ) : Continuous (edgeTermA μL μ U Ta) := by
  rw [funext (edgeTermA_def μL μ U Ta)]; fun_prop

/-- Global continuity of the downstream interface wavenumber function $E_b(k)$. -/
theorem continuous_edgeTermB (μ μR U Tb : ℝ) : Continuous (edgeTermB μ μR U Tb) := by
  rw [funext (edgeTermB_def μ μR U Tb)]; fun_prop

/-- Pointwise congruence for `coeffC` when two growth-rate functions agree at wavenumber $k$. -/
theorem coeffC_congr_apply {μL μ U Ta : ℝ} {σ₁ σ₂ : ℝ → ℝ} {k : ℝ} (h : σ₁ k = σ₂ k) :
    coeffC μL μ U Ta σ₁ k = coeffC μL μ U Ta σ₂ k := by
  rw [coeffC_def, coeffC_def, h]

/-- Pointwise congruence for `coeffD` when two growth-rate functions agree at wavenumber $k$. -/
theorem coeffD_congr_apply {μL μ U Ta : ℝ} {σ₁ σ₂ : ℝ → ℝ} {k : ℝ} (h : σ₁ k = σ₂ k) :
    coeffD μL μ U Ta σ₁ k = coeffD μL μ U Ta σ₂ k := by
  rw [coeffD_def, coeffD_def, h]

/-- Pointwise congruence for `coeffG` when two growth-rate functions agree at wavenumber $k$. -/
theorem coeffG_congr_apply {μ μR U Tb : ℝ} {σ₁ σ₂ : ℝ → ℝ} {k : ℝ} (h : σ₁ k = σ₂ k) :
    coeffG μ μR U Tb σ₁ k = coeffG μ μR U Tb σ₂ k := by
  rw [coeffG_def, coeffG_def, h]

/-- Pointwise congruence for `coeffH` when two growth-rate functions agree at wavenumber $k$. -/
theorem coeffH_congr_apply {μ μR U Tb : ℝ} {σ₁ σ₂ : ℝ → ℝ} {k : ℝ} (h : σ₁ k = σ₂ k) :
    coeffH μ μR U Tb σ₁ k = coeffH μ μR U Tb σ₂ k := by
  rw [coeffH_def, coeffH_def, h]

/-- Pointwise congruence for `dispersionLHS` when two growth-rate functions agree at $k$. -/
theorem dispersionLHS_congr_apply {μL μ μR U a b Ta Tb : ℝ} {σ₁ σ₂ : ℝ → ℝ} {k : ℝ}
    (h : σ₁ k = σ₂ k) :
    dispersionLHS μL μ μR U a b Ta Tb σ₁ k = dispersionLHS μL μ μR U a b Ta Tb σ₂ k := by
  rw [dispersionLHS_def, dispersionLHS_def, coeffC_congr_apply h, coeffD_congr_apply h,
    coeffG_congr_apply h, coeffH_congr_apply h]

private lemma edgeTermB_eq_edgeTermA_mirror (μ μR U Tb k : ℝ) :
    edgeTermB μ μR U Tb k = edgeTermA (2 * μ - μR) μ U Tb k := by
  rw [edgeTermB_def, edgeTermA_def]; ring

private lemma tendsto_inv_sq_atTop_zero :
    Filter.Tendsto (fun k : ℝ ↦ (k ^ 2)⁻¹) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun k : ℝ ↦ k⁻¹ * k⁻¹) Filter.atTop (nhds (0 * 0)) :=
    tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero
  rw [mul_zero] at h
  exact h.congr fun k ↦ by rw [sq, mul_inv]

private lemma edgeTermA_factor_cube {μL μ U Ta k : ℝ} (hk : k ≠ 0) :
    edgeTermA μL μ U Ta k = -(k ^ 3 / μ) * (Ta - (μ - μL) * U * (k ^ 2)⁻¹) := by
  rw [edgeTermA_def]
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hpow : k ^ 3 * (k ^ 2)⁻¹ = k := by field_simp [hk, hk2]
  calc
    ((μ - μL) * U * k - Ta * k ^ 3) / μ =
        ((μ - μL) * U * (k ^ 3 * (k ^ 2)⁻¹) - Ta * k ^ 3) / μ := by rw [hpow]
    _ = -(k ^ 3 / μ) * (Ta - (μ - μL) * U * (k ^ 2)⁻¹) := by ring

/-- When $\mu \ne 0$ and $T_a \ne 0$, the upstream wavenumber function $E_a(k)$ is eventually
nonzero as $k \to \infty$. -/
theorem eventually_edgeTermA_ne_zero {μL μ U Ta : ℝ} (hμ : μ ≠ 0) (hTa : Ta ≠ 0) :
    ∀ᶠ k in Filter.atTop, edgeTermA μL μ U Ta k ≠ 0 := by
  have hlim : Filter.Tendsto (fun k : ℝ ↦ Ta - (μ - μL) * U * (k ^ 2)⁻¹)
      Filter.atTop (nhds Ta) := by
    simpa using (tendsto_const_nhds (x := Ta)).sub
      ((tendsto_const_nhds (x := (μ - μL) * U)).mul tendsto_inv_sq_atTop_zero)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hlim.eventually_ne hTa] with k hk hfac
  rw [edgeTermA_factor_cube hk.ne']
  exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero (pow_ne_zero 3 hk.ne') hμ)) hfac

/-- When $\mu \ne 0$ and $T_b \ne 0$, the downstream wavenumber function $E_b(k)$ is eventually
nonzero as $k \to \infty$. -/
theorem eventually_edgeTermB_ne_zero {μ μR U Tb : ℝ} (hμ : μ ≠ 0) (hTb : Tb ≠ 0) :
    ∀ᶠ k in Filter.atTop, edgeTermB μ μR U Tb k ≠ 0 := by
  filter_upwards [eventually_edgeTermA_ne_zero (μL := 2 * μ - μR) (U := U) hμ hTb] with k hk
  rwa [edgeTermB_eq_edgeTermA_mirror]

/-- Asymptotic surface-tension dominance for the interface wavenumber ratio: for $\mu \ne 0$ and
$T_a \ne 0$, $E_b(k) / E_a(k) \to T_b / T_a$ as $k \to \infty$. -/
theorem tendsto_edgeTermB_div_edgeTermA {μL μ μR U Ta Tb : ℝ} (hμ : μ ≠ 0) (hTa : Ta ≠ 0) :
    Filter.Tendsto (fun k ↦ edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k)
      Filter.atTop (nhds (Tb / Ta)) := by
  have hnum : Filter.Tendsto (fun k : ℝ ↦ Tb - (μR - μ) * U * (k ^ 2)⁻¹)
      Filter.atTop (nhds Tb) := by
    simpa using (tendsto_const_nhds (x := Tb)).sub
      ((tendsto_const_nhds (x := (μR - μ) * U)).mul tendsto_inv_sq_atTop_zero)
  have hden : Filter.Tendsto (fun k : ℝ ↦ Ta - (μ - μL) * U * (k ^ 2)⁻¹)
      Filter.atTop (nhds Ta) := by
    simpa using (tendsto_const_nhds (x := Ta)).sub
      ((tendsto_const_nhds (x := (μ - μL) * U)).mul tendsto_inv_sq_atTop_zero)
  refine (hnum.div hden hTa).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with k hk
  rw [edgeTermB_eq_edgeTermA_mirror, edgeTermA_factor_cube hk.ne', edgeTermA_factor_cube hk.ne']
  have hc : -(k ^ 3 / μ) ≠ 0 := neg_ne_zero.2 (div_ne_zero (pow_ne_zero 3 hk.ne') hμ)
  have hsub : μ - (2 * μ - μR) = μR - μ := by ring
  rw [hsub]
  exact (mul_div_mul_left _ _ hc).symm

/-- Reciprocal asymptotic surface-tension ratio: for $\mu \ne 0$ and $T_b \ne 0$,
$E_a(k) / E_b(k) \to T_a / T_b$ as $k \to \infty$. -/
theorem tendsto_edgeTermA_div_edgeTermB {μL μ μR U Ta Tb : ℝ} (hμ : μ ≠ 0) (hTb : Tb ≠ 0) :
    Filter.Tendsto (fun k ↦ edgeTermA μL μ U Ta k / edgeTermB μ μR U Tb k)
      Filter.atTop (nhds (Ta / Tb)) := by
  refine (tendsto_edgeTermB_div_edgeTermA (μL := 2 * μ - μR) (μ := μ) (μR := 2 * μ - μL)
    (U := U) (Ta := Tb) (Tb := Ta) hμ hTb).congr fun k ↦ ?_
  rw [edgeTermB_eq_edgeTermA_mirror μ (2 * μ - μL) U Ta k,
    ← edgeTermB_eq_edgeTermA_mirror μ μR U Tb k]
  have hsub : 2 * μ - (2 * μ - μL) = μL := by ring
  rw [hsub]

/-! ### 2. Asymptotic Coefficient Limits and Surface-Tension Non-Vanishing (Section 3, Remark 2) -/

/-- When $d(k) \to 0$ as $k \to \infty$, $E_a(k) / \sigma(k) \to \mu_L + \mu$. -/
theorem tendsto_edgeTermA_div_of_tendsto_coeffD {μL μ U Ta : ℝ} {σ : ℝ → ℝ}
    (hD : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ edgeTermA μL μ U Ta k / σ k) Filter.atTop (nhds (μL + μ)) := by
  have hsub := (tendsto_const_nhds (x := μL + μ)).sub hD
  rw [sub_zero] at hsub
  exact hsub.congr fun k ↦ by rw [coeffD_def]; ring

/-- When $d(k) \to 0$ as $k \to \infty$, $c(k) \to -2 \mu$. -/
theorem tendsto_coeffC_of_tendsto_coeffD {μL μ U Ta : ℝ} {σ : ℝ → ℝ}
    (hD : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (coeffC μL μ U Ta σ) Filter.atTop (nhds (-2 * μ)) := by
  have hsub := hD.sub (tendsto_const_nhds (x := 2 * μ))
  have h0 : (0 : ℝ) - 2 * μ = -2 * μ := by ring
  rw [h0] at hsub
  exact hsub.congr fun k ↦ (coeffC_eq_coeffD_sub μL μ U Ta σ k).symm

/-- When $d(k) \to 0$ with $\mu \ne 0$ and $T_a \ne 0$,
$E_b(k) / \sigma(k) \to (T_b / T_a) (\mu_L + \mu)$. -/
theorem tendsto_edgeTermB_div_of_tendsto_coeffD {μL μ μR U Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hμ : μ ≠ 0) (hTa : Ta ≠ 0)
    (hD : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ edgeTermB μ μR U Tb k / σ k)
      Filter.atTop (nhds (Tb / Ta * (μL + μ))) := by
  refine ((tendsto_edgeTermB_div_edgeTermA (μL := μL) (μR := μR) (U := U) (Tb := Tb) hμ hTa).mul
    (tendsto_edgeTermA_div_of_tendsto_coeffD hD)).congr' ?_
  filter_upwards [eventually_edgeTermA_ne_zero (μL := μL) (U := U) hμ hTa] with k hEa
  exact div_mul_div_cancel₀ hEa

/-- When $d(k) \to 0$ with $\mu \ne 0$ and $T_a \ne 0$,
$g(k) \to \mu_R + \mu - (T_b / T_a) (\mu_L + \mu)$. -/
theorem tendsto_coeffG_of_tendsto_coeffD {μL μ μR U Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hμ : μ ≠ 0) (hTa : Ta ≠ 0)
    (hD : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (coeffG μ μR U Tb σ)
      Filter.atTop (nhds (μR + μ - Tb / Ta * (μL + μ))) :=
  ((tendsto_const_nhds (x := μR + μ)).sub
    (tendsto_edgeTermB_div_of_tendsto_coeffD (μR := μR) (Tb := Tb) hμ hTa hD)).congr
    fun k ↦ (coeffG_def μ μR U Tb σ k).symm

/-- When $d(k) \to 0$ with $\mu \ne 0$ and $T_a \ne 0$,
$h(k) \to \mu_R - \mu - (T_b / T_a) (\mu_L + \mu)$. -/
theorem tendsto_coeffH_of_tendsto_coeffD {μL μ μR U Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hμ : μ ≠ 0) (hTa : Ta ≠ 0)
    (hD : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (coeffH μ μR U Tb σ)
      Filter.atTop (nhds (μR - μ - Tb / Ta * (μL + μ))) :=
  ((tendsto_const_nhds (x := μR - μ)).sub
    (tendsto_edgeTermB_div_of_tendsto_coeffD (μR := μR) (Tb := Tb) hμ hTa hD)).congr
    fun k ↦ (coeffH_def μ μR U Tb σ k).symm

/-- When $d(k) \to 0$ with $\mu \ne 0$, $\mu_L + \mu \ne 0$, $T_a \ne 0$, and non-resonant
surface-tension ratio $T_b / T_a \ne (\mu_R - \mu) / (\mu_L + \mu)$, the amplitude ratio
$-g(k) / h(k)$ converges to a finite real limit as $k \to \infty$. -/
theorem tendsto_neg_coeffG_div_coeffH_of_tendsto_coeffD {μL μ μR U Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hμ : μ ≠ 0) (hμLμ : μL + μ ≠ 0) (hTa : Ta ≠ 0)
    (hH_ne : Tb / Ta ≠ (μR - μ) / (μL + μ))
    (hD : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ -coeffG μ μR U Tb σ k / coeffH μ μR U Tb σ k) Filter.atTop
      (nhds (-(μR + μ - Tb / Ta * (μL + μ)) / (μR - μ - Tb / Ta * (μL + μ)))) := by
  have hlimH_ne : μR - μ - Tb / Ta * (μL + μ) ≠ 0 := fun h0 ↦
    hH_ne ((eq_div_iff hμLμ).2 (by linarith))
  exact (tendsto_coeffG_of_tendsto_coeffD hμ hTa hD).neg.div
    (tendsto_coeffH_of_tendsto_coeffD hμ hTa hD) hlimH_ne

private lemma sub_mul_ne_zero_iff_ne_div {x r m : ℝ} (hm : m ≠ 0) :
    x - r * m ≠ 0 ↔ r ≠ x / m := by
  rw [ne_eq, ne_eq, eq_div_iff hm]
  exact not_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Sharp characterization of when all three asymptotic limits of $(c(k), g(k), h(k))$ under
$d(k) \to 0$ are nonzero: for $\mu > 0$, $\mu_L + \mu > 0$, and $T_a > 0$, the limits
$-2 \mu$, $\mu_R + \mu - (T_b / T_a) (\mu_L + \mu)$, and
$\mu_R - \mu - (T_b / T_a) (\mu_L + \mu)$ are all nonzero if and only if
$T_b / T_a \ne (\mu_R + \mu) / (\mu_L + \mu)$ and
$T_b / T_a \ne (\mu_R - \mu) / (\mu_L + \mu)$. -/
theorem remark2_limits_ne_zero_of_tendsto_coeffD {μL μ μR U Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hμ : 0 < μ) (hμLμ : 0 < μL + μ) (hTa : 0 < Ta)
    (hD : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (coeffC μL μ U Ta σ) Filter.atTop (nhds (-2 * μ)) ∧
      Filter.Tendsto (coeffG μ μR U Tb σ) Filter.atTop (nhds (μR + μ - Tb / Ta * (μL + μ))) ∧
      Filter.Tendsto (coeffH μ μR U Tb σ) Filter.atTop (nhds (μR - μ - Tb / Ta * (μL + μ))) ∧
      ((-2 * μ ≠ 0 ∧ μR + μ - Tb / Ta * (μL + μ) ≠ 0 ∧ μR - μ - Tb / Ta * (μL + μ) ≠ 0) ↔
        (Tb / Ta ≠ (μR + μ) / (μL + μ) ∧ Tb / Ta ≠ (μR - μ) / (μL + μ))) := by
  refine ⟨tendsto_coeffC_of_tendsto_coeffD hD,
    tendsto_coeffG_of_tendsto_coeffD hμ.ne' hTa.ne' hD,
    tendsto_coeffH_of_tendsto_coeffD hμ.ne' hTa.ne' hD, ?_⟩
  have h2μ : -2 * μ ≠ 0 := by linarith
  rw [sub_mul_ne_zero_iff_ne_div hμLμ.ne', sub_mul_ne_zero_iff_ne_div hμLμ.ne']
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2μ, h1, h2⟩⟩

/-- When $g(k) \to 0$ as $k \to \infty$, $E_b(k) / \sigma(k) \to \mu_R + \mu$. -/
theorem tendsto_edgeTermB_div_of_tendsto_coeffG {μ μR U Tb : ℝ} {σ : ℝ → ℝ}
    (hG : Filter.Tendsto (coeffG μ μR U Tb σ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ edgeTermB μ μR U Tb k / σ k) Filter.atTop (nhds (μR + μ)) := by
  have hsub := (tendsto_const_nhds (x := μR + μ)).sub hG
  rw [sub_zero] at hsub
  exact hsub.congr fun k ↦ by rw [coeffG_def]; ring

/-- When $g(k) \to 0$ as $k \to \infty$, $h(k) \to -2 \mu$. -/
theorem tendsto_coeffH_of_tendsto_coeffG {μ μR U Tb : ℝ} {σ : ℝ → ℝ}
    (hG : Filter.Tendsto (coeffG μ μR U Tb σ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (coeffH μ μR U Tb σ) Filter.atTop (nhds (-2 * μ)) := by
  have hsub := hG.sub (tendsto_const_nhds (x := 2 * μ))
  have h0 : (0 : ℝ) - 2 * μ = -2 * μ := by ring
  rw [h0] at hsub
  exact hsub.congr fun k ↦ (coeffH_eq_coeffG_sub μ μR U Tb σ k).symm

/-- When $g(k) \to 0$ with $\mu \ne 0$ and $T_b \ne 0$,
$E_a(k) / \sigma(k) \to (T_a / T_b) (\mu_R + \mu)$. -/
theorem tendsto_edgeTermA_div_of_tendsto_coeffG {μL μ μR U Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hμ : μ ≠ 0) (hTb : Tb ≠ 0)
    (hG : Filter.Tendsto (coeffG μ μR U Tb σ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ edgeTermA μL μ U Ta k / σ k)
      Filter.atTop (nhds (Ta / Tb * (μR + μ))) := by
  refine ((tendsto_edgeTermA_div_edgeTermB (μL := μL) (μR := μR) (U := U) (Ta := Ta) hμ hTb).mul
    (tendsto_edgeTermB_div_of_tendsto_coeffG hG)).congr' ?_
  filter_upwards [eventually_edgeTermB_ne_zero (μR := μR) (U := U) hμ hTb] with k hEb
  exact div_mul_div_cancel₀ hEb

/-- When $g(k) \to 0$ with $\mu \ne 0$ and $T_b \ne 0$,
$d(k) \to \mu_L + \mu - (T_a / T_b) (\mu_R + \mu)$. -/
theorem tendsto_coeffD_of_tendsto_coeffG {μL μ μR U Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hμ : μ ≠ 0) (hTb : Tb ≠ 0)
    (hG : Filter.Tendsto (coeffG μ μR U Tb σ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (coeffD μL μ U Ta σ)
      Filter.atTop (nhds (μL + μ - Ta / Tb * (μR + μ))) :=
  ((tendsto_const_nhds (x := μL + μ)).sub
    (tendsto_edgeTermA_div_of_tendsto_coeffG (μL := μL) (Ta := Ta) hμ hTb hG)).congr
    fun k ↦ (coeffD_def μL μ U Ta σ k).symm

/-- When $g(k) \to 0$ with $\mu \ne 0$ and $T_b \ne 0$,
$c(k) \to \mu_L - \mu - (T_a / T_b) (\mu_R + \mu)$. -/
theorem tendsto_coeffC_of_tendsto_coeffG {μL μ μR U Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hμ : μ ≠ 0) (hTb : Tb ≠ 0)
    (hG : Filter.Tendsto (coeffG μ μR U Tb σ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (coeffC μL μ U Ta σ)
      Filter.atTop (nhds (μL - μ - Ta / Tb * (μR + μ))) :=
  ((tendsto_const_nhds (x := μL - μ)).sub
    (tendsto_edgeTermA_div_of_tendsto_coeffG (μL := μL) (Ta := Ta) hμ hTb hG)).congr
    fun k ↦ (coeffC_def μL μ U Ta σ k).symm

/-- Symmetric asymptotic limit characterization when $g(k) \to 0$: under $0 \le \mu_L < \mu < \mu_R$
and $T_a, T_b > 0$, the limits $-2 \mu$ of $h(k)$ and $\mu_L - \mu - (T_a / T_b) (\mu_R + \mu)$ of
$c(k)$ are both strictly negative (hence unconditionally nonzero), while the limit
$\mu_L + \mu - (T_a / T_b) (\mu_R + \mu)$ of $d(k)$ is nonzero if and only if
$T_a / T_b \ne (\mu_L + \mu) / (\mu_R + \mu)$. -/
theorem remark2_limits_ne_zero_of_tendsto_coeffG {μL μ μR U Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hμL0 : 0 ≤ μL) (hμLμ : μL < μ) (hμμR : μ < μR) (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hG : Filter.Tendsto (coeffG μ μR U Tb σ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (coeffH μ μR U Tb σ) Filter.atTop (nhds (-2 * μ)) ∧
      Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds (μL + μ - Ta / Tb * (μR + μ))) ∧
      Filter.Tendsto (coeffC μL μ U Ta σ) Filter.atTop (nhds (μL - μ - Ta / Tb * (μR + μ))) ∧
      -2 * μ < 0 ∧
      μL - μ - Ta / Tb * (μR + μ) < 0 ∧
      (μL + μ - Ta / Tb * (μR + μ) ≠ 0 ↔ Ta / Tb ≠ (μL + μ) / (μR + μ)) := by
  have hμ_pos : 0 < μ := lt_of_le_of_lt hμL0 hμLμ
  have hμRμ_pos : 0 < μR + μ := by linarith
  have hprod_pos : 0 < Ta / Tb * (μR + μ) := mul_pos (div_pos hTa hTb) hμRμ_pos
  refine ⟨tendsto_coeffH_of_tendsto_coeffG hG,
    tendsto_coeffD_of_tendsto_coeffG hμ_pos.ne' hTb.ne' hG,
    tendsto_coeffC_of_tendsto_coeffG hμ_pos.ne' hTb.ne' hG,
    by linarith, by linarith, sub_mul_ne_zero_iff_ne_div hμRμ_pos.ne'⟩

/-! ### 3. Explicit Quadratic Dispersion Branches and Remark 3 -/

/-- Wavenumber threshold above which $k > 1$ and both capillary wavenumber functions $E_a(k)$ and
$E_b(k)$ are strictly negative. -/
noncomputable def branchThreshold (μL μ μR U Ta Tb : ℝ) : ℝ :=
  max 1 (max (Real.sqrt (max 0 ((μ - μL) * U / Ta))) (Real.sqrt (max 0 ((μR - μ) * U / Tb))))

/-- Definitional unfolding of `branchThreshold`. -/
theorem branchThreshold_def (μL μ μR U Ta Tb : ℝ) :
    branchThreshold μL μ μR U Ta Tb =
      max 1 (max (Real.sqrt (max 0 ((μ - μL) * U / Ta)))
        (Real.sqrt (max 0 ((μR - μ) * U / Tb)))) := by
  rfl

/-- Lower bound `1 ≤ branchThreshold`. -/
theorem one_le_branchThreshold (μL μ μR U Ta Tb : ℝ) :
    1 ≤ branchThreshold μL μ μR U Ta Tb :=
  le_max_left _ _

private lemma cubic_div_lt_zero_of_sqrt_lt {μ c T k : ℝ}
    (hμ : 0 < μ) (hT : 0 < T) (hk0 : 0 < k) (hk : Real.sqrt (max 0 (c / T)) < k) :
    (c * k - T * k ^ 3) / μ < 0 := by
  have hsq_lt : max 0 (c / T) < k ^ 2 := by
    have h1 := mul_self_lt_mul_self (Real.sqrt_nonneg _) hk
    rwa [← sq, ← sq, Real.sq_sqrt (le_max_left 0 _)] at h1
  have hc : c < k ^ 2 * T := (div_lt_iff₀ hT).1 (lt_of_le_of_lt (le_max_right 0 _) hsq_lt)
  have hnum : c * k - T * k ^ 3 < 0 := by
    have hmul := mul_lt_mul_of_pos_right hc hk0
    linarith
  exact div_neg_of_neg_of_pos hnum hμ

/-- For $\mu > 0$, $T_a > 0$, $T_b > 0$, and every wavenumber $k$ above `branchThreshold`, both
$E_a(k) < 0$ and $E_b(k) < 0$ hold simultaneously. -/
theorem edgeTerms_lt_zero_of_gt_branchThreshold {μL μ μR U Ta Tb k : ℝ}
    (hμ : 0 < μ) (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hk : branchThreshold μL μ μR U Ta Tb < k) :
    edgeTermA μL μ U Ta k < 0 ∧ edgeTermB μ μR U Tb k < 0 := by
  have hk0 : 0 < k := lt_trans zero_lt_one
    (lt_of_le_of_lt (one_le_branchThreshold μL μ μR U Ta Tb) hk)
  have hmax := lt_of_le_of_lt (le_max_right _ _) hk
  refine ⟨?_, ?_⟩
  · rw [edgeTermA_def]
    exact cubic_div_lt_zero_of_sqrt_lt hμ hTa hk0 (lt_of_le_of_lt (le_max_left _ _) hmax)
  · rw [edgeTermB_def]
    exact cubic_div_lt_zero_of_sqrt_lt hμ hTb hk0 (lt_of_le_of_lt (le_max_right _ _) hmax)

private noncomputable def quadA2 (μL μ μR U a b Ta Tb k : ℝ) : ℝ :=
  (1 - Real.exp (2 * k * (a - b))) * edgeTermA μL μ U Ta k * edgeTermB μ μR U Tb k

private noncomputable def quadB1 (μL μ μR U a b Ta Tb k : ℝ) : ℝ :=
  ((μL + μ) * edgeTermB μ μR U Tb k + (μR + μ) * edgeTermA μL μ U Ta k) -
    Real.exp (2 * k * (a - b)) *
      ((μL - μ) * edgeTermB μ μR U Tb k + (μR - μ) * edgeTermA μL μ U Ta k)

private noncomputable def quadC0 (μL μ μR a b k : ℝ) : ℝ :=
  (μL + μ) * (μR + μ) - Real.exp (2 * k * (a - b)) * (μL - μ) * (μR - μ)

private noncomputable def quadDisc (μL μ μR U a b Ta Tb k : ℝ) : ℝ :=
  quadB1 μL μ μR U a b Ta Tb k ^ 2 -
    4 * quadA2 μL μ μR U a b Ta Tb k * quadC0 μL μ μR a b k

private noncomputable def branchRecipSign (sgn μL μ μR U a b Ta Tb k : ℝ) : ℝ :=
  if quadA2 μL μ μR U a b Ta Tb k = 0 then
    quadC0 μL μ μR a b k / quadB1 μL μ μR U a b Ta Tb k
  else
    (quadB1 μL μ μR U a b Ta Tb k + sgn * Real.sqrt (quadDisc μL μ μR U a b Ta Tb k)) /
      (2 * quadA2 μL μ μR U a b Ta Tb k)

private noncomputable def signBranch1 (μL μ μR Ta Tb : ℝ) : ℝ :=
  if (μL + μ) * (Tb / Ta) ≤ μR + μ then 1 else -1

private noncomputable def signBranch2 (μL μ μR Ta Tb : ℝ) : ℝ :=
  if (μL + μ) * (Tb / Ta) ≤ μR + μ then -1 else 1

/-- First explicit growth-rate branch $\sigma_1(k)$ solving the three-layer dispersion relation and
satisfying $d(k) \to 0$ ($\sigma_1(k) \sim E_a(k) / (\mu_L + \mu)$) as $k \to \infty$. -/
noncomputable def dispersionBranch1 (μL μ μR U a b Ta Tb k : ℝ) : ℝ :=
  1 / branchRecipSign (signBranch1 μL μ μR Ta Tb) μL μ μR U a b Ta Tb k

/-- Second explicit growth-rate branch $\sigma_2(k)$ solving the three-layer dispersion relation and
satisfying $g(k) \to 0$ ($\sigma_2(k) \sim E_b(k) / (\mu_R + \mu)$) as $k \to \infty$. -/
noncomputable def dispersionBranch2 (μL μ μR U a b Ta Tb k : ℝ) : ℝ :=
  1 / branchRecipSign (signBranch2 μL μ μR Ta Tb) μL μ μR U a b Ta Tb k

private lemma signBranch1_sq (μL μ μR Ta Tb : ℝ) : signBranch1 μL μ μR Ta Tb ^ 2 = 1 := by
  simp only [signBranch1]; split_ifs <;> norm_num

private lemma signBranch2_sq (μL μ μR Ta Tb : ℝ) : signBranch2 μL μ μR Ta Tb ^ 2 = 1 := by
  simp only [signBranch2]; split_ifs <;> norm_num

private lemma quadC0_pos {μL μ μR : ℝ} (hμL : 0 < μL) (hμLμ : μL < μ) (hμμR : μ < μR)
    (a b k : ℝ) : 0 < quadC0 μL μ μR a b k := by
  simp only [quadC0]
  have hexp : 0 < Real.exp (2 * k * (a - b)) := Real.exp_pos _
  have h1 : 0 < (μL + μ) * (μR + μ) := mul_pos (by linarith) (by linarith)
  have h2 : (μL - μ) * (μR - μ) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  nlinarith

private lemma quadDisc_nonneg {μL μ μR U a b Ta Tb k : ℝ}
    (hμL : 0 < μL) (hμLμ : μL < μ) (hμμR : μ < μR) (hab : a < b) (hk : 0 < k) :
    0 ≤ quadDisc μL μ μR U a b Ta Tb k := by
  have hα_pos : 0 < Real.exp (2 * k * (a - b)) := Real.exp_pos _
  have h1α : 0 < 1 - Real.exp (2 * k * (a - b)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith))
  rcases le_total 0 (edgeTermA μL μ U Ta k * edgeTermB μ μR U Tb k) with hprod | hprod
  · have hid : quadDisc μL μ μR U a b Ta Tb k =
        (((μR + μ - Real.exp (2 * k * (a - b)) * (μR - μ)) * edgeTermA μL μ U Ta k -
          (μL + μ - Real.exp (2 * k * (a - b)) * (μL - μ)) * edgeTermB μ μR U Tb k) ^ 2) +
        16 * μ ^ 2 * Real.exp (2 * k * (a - b)) *
          (edgeTermA μL μ U Ta k * edgeTermB μ μR U Tb k) := by
      simp only [quadDisc, quadA2, quadB1, quadC0]; ring
    rw [hid]; positivity
  · have hC0 : 0 < quadC0 μL μ μR a b k := quadC0_pos hμL hμLμ hμμR a b k
    have hA2_nonpos : quadA2 μL μ μR U a b Ta Tb k ≤ 0 := by
      have hmul := mul_nonpos_of_nonneg_of_nonpos h1α.le hprod
      simp only [quadA2]; linarith
    simp only [quadDisc]; nlinarith [sq_nonneg (quadB1 μL μ μR U a b Ta Tb k)]

private lemma quad_eq_zero_of_quadA2_ne_zero {sgn μL μ μR U a b Ta Tb k : ℝ}
    (hsgn : sgn ^ 2 = 1) (hμL : 0 < μL) (hμLμ : μL < μ) (hμμR : μ < μR)
    (hab : a < b) (hk : 0 < k) (hA2 : quadA2 μL μ μR U a b Ta Tb k ≠ 0) :
    -quadA2 μL μ μR U a b Ta Tb k * branchRecipSign sgn μL μ μR U a b Ta Tb k ^ 2 +
      quadB1 μL μ μR U a b Ta Tb k * branchRecipSign sgn μL μ μR U a b Ta Tb k -
      quadC0 μL μ μR a b k = 0 := by
  have hΔ : 0 ≤ quadDisc μL μ μR U a b Ta Tb k := quadDisc_nonneg hμL hμLμ hμμR hab hk
  have hsq : (sgn * Real.sqrt (quadDisc μL μ μR U a b Ta Tb k)) ^ 2 =
      quadDisc μL μ μR U a b Ta Tb k := by
    rw [mul_pow, hsgn, one_mul, Real.sq_sqrt hΔ]
  rw [branchRecipSign]
  split_ifs with h0
  · exact absurd h0 hA2
  · set A := quadA2 μL μ μR U a b Ta Tb k
    set B := quadB1 μL μ μR U a b Ta Tb k
    set C := quadC0 μL μ μR a b k
    set S := sgn * Real.sqrt (quadDisc μL μ μR U a b Ta Tb k)
    have hS2 : S ^ 2 = B ^ 2 - 4 * A * C := hsq
    field_simp [hA2]
    linear_combination -hS2

private lemma ne_zero_and_dispersionLHS_eq_zero_of_quad_eq_zero
    {μL μ μR U a b Ta Tb k : ℝ} {σ : ℝ → ℝ} {X : ℝ}
    (hσk : σ k = 1 / X) (hC0 : 0 < quadC0 μL μ μR a b k)
    (hquad : -quadA2 μL μ μR U a b Ta Tb k * X ^ 2 +
      quadB1 μL μ μR U a b Ta Tb k * X - quadC0 μL μ μR a b k = 0) :
    σ k ≠ 0 ∧ dispersionLHS μL μ μR U a b Ta Tb σ k = 0 := by
  have hX_ne : X ≠ 0 := fun h0 ↦ by rw [h0] at hquad; linarith
  rw [hσk]
  refine ⟨one_div_ne_zero hX_ne, ?_⟩
  rw [dispersionLHS_def, coeffC_def, coeffD_def, coeffG_def, coeffH_def, hσk]
  simp only [one_div, div_inv_eq_mul]
  simp only [quadA2, quadB1, quadC0] at hquad
  linear_combination hquad

private lemma branchRecipSign_lt_zero_and_quad_of_gt {sgn μL μ μR U a b Ta Tb k : ℝ}
    (hsgn : sgn ^ 2 = 1) (hμL : 0 < μL) (hμLμ : μL < μ) (hμμR : μ < μR)
    (hab : a < b) (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hk : branchThreshold μL μ μR U Ta Tb < k) :
    0 < quadA2 μL μ μR U a b Ta Tb k ∧
      branchRecipSign sgn μL μ μR U a b Ta Tb k < 0 ∧
      -quadA2 μL μ μR U a b Ta Tb k * branchRecipSign sgn μL μ μR U a b Ta Tb k ^ 2 +
        quadB1 μL μ μR U a b Ta Tb k * branchRecipSign sgn μL μ μR U a b Ta Tb k -
        quadC0 μL μ μR a b k = 0 := by
  have hμ : 0 < μ := lt_trans hμL hμLμ
  have hk0 : 0 < k := lt_trans zero_lt_one
    (lt_of_le_of_lt (one_le_branchThreshold μL μ μR U Ta Tb) hk)
  obtain ⟨hEa, hEb⟩ := edgeTerms_lt_zero_of_gt_branchThreshold hμ hTa hTb hk
  have hα_pos : 0 < Real.exp (2 * k * (a - b)) := Real.exp_pos _
  have hα_lt : Real.exp (2 * k * (a - b)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hA2_pos : 0 < quadA2 μL μ μR U a b Ta Tb k := by
    simp only [quadA2]
    have hprod := mul_pos_of_neg_of_neg hEa hEb
    have h1α := sub_pos.2 hα_lt
    nlinarith
  have hB1_neg : quadB1 μL μ μR U a b Ta Tb k < 0 := by
    have hc1 : 0 < μL + μ - Real.exp (2 * k * (a - b)) * (μL - μ) := by nlinarith
    have hc2 : 0 < μR + μ - Real.exp (2 * k * (a - b)) * (μR - μ) := by nlinarith
    have hid : quadB1 μL μ μR U a b Ta Tb k =
        (μL + μ - Real.exp (2 * k * (a - b)) * (μL - μ)) * edgeTermB μ μR U Tb k +
          (μR + μ - Real.exp (2 * k * (a - b)) * (μR - μ)) * edgeTermA μL μ U Ta k := by
      simp only [quadB1]; ring
    rw [hid]; nlinarith
  have hC0_pos : 0 < quadC0 μL μ μR a b k := quadC0_pos hμL hμLμ hμμR a b k
  have hΔ_nonneg : 0 ≤ quadDisc μL μ μR U a b Ta Tb k := quadDisc_nonneg hμL hμLμ hμμR hab hk0
  have hΔ_lt : quadDisc μL μ μR U a b Ta Tb k < quadB1 μL μ μR U a b Ta Tb k ^ 2 := by
    simp only [quadDisc]; nlinarith
  refine ⟨hA2_pos, ?_, quad_eq_zero_of_quadA2_ne_zero hsgn hμL hμLμ hμμR hab hk0 hA2_pos.ne'⟩
  rw [branchRecipSign]
  split_ifs with h0
  · exact absurd h0 hA2_pos.ne'
  · have hsq : (sgn * Real.sqrt (quadDisc μL μ μR U a b Ta Tb k)) ^ 2 <
        (-quadB1 μL μ μR U a b Ta Tb k) ^ 2 := by
      rw [mul_pow, hsgn, one_mul, Real.sq_sqrt hΔ_nonneg, neg_sq]; exact hΔ_lt
    have habs := sq_lt_sq.1 hsq
    rw [abs_of_pos (neg_pos.2 hB1_neg)] at habs
    have hnum_neg : quadB1 μL μ μR U a b Ta Tb k +
        sgn * Real.sqrt (quadDisc μL μ μR U a b Ta Tb k) < 0 := by
      linarith [le_abs_self (sgn * Real.sqrt (quadDisc μL μ μR U a b Ta Tb k))]
    exact div_neg_of_neg_of_pos hnum_neg (by linarith)

/-- Above `branchThreshold`, `dispersionBranch1` is strictly negative. -/
theorem dispersionBranch1_lt_zero_of_gt {μL μ μR U a b Ta Tb k : ℝ}
    (hμL : 0 < μL) (hμLμ : μL < μ) (hμμR : μ < μR)
    (hab : a < b) (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hk : branchThreshold μL μ μR U Ta Tb < k) :
    dispersionBranch1 μL μ μR U a b Ta Tb k < 0 :=
  one_div_neg.2 (branchRecipSign_lt_zero_and_quad_of_gt
    (signBranch1_sq μL μ μR Ta Tb) hμL hμLμ hμμR hab hTa hTb hk).2.1

/-- Above `branchThreshold`, `dispersionBranch2` is strictly negative. -/
theorem dispersionBranch2_lt_zero_of_gt {μL μ μR U a b Ta Tb k : ℝ}
    (hμL : 0 < μL) (hμLμ : μL < μ) (hμμR : μ < μR)
    (hab : a < b) (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hk : branchThreshold μL μ μR U Ta Tb < k) :
    dispersionBranch2 μL μ μR U a b Ta Tb k < 0 :=
  one_div_neg.2 (branchRecipSign_lt_zero_and_quad_of_gt
    (signBranch2_sq μL μ μR Ta Tb) hμL hμLμ hμμR hab hTa hTb hk).2.1

/-- For any $0 < \mu_L < \mu < \mu_R$, $a < b$, $T_a, T_b > 0$, and $k$ above `branchThreshold`,
`dispersionBranch1` is nonzero and satisfies `dispersionLHS = 0`. -/
theorem dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_gt {μL μ μR U a b Ta Tb k : ℝ}
    (hμL : 0 < μL) (hμLμ : μL < μ) (hμμR : μ < μR)
    (hab : a < b) (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hk : branchThreshold μL μ μR U Ta Tb < k) :
    dispersionBranch1 μL μ μR U a b Ta Tb k ≠ 0 ∧
      dispersionLHS μL μ μR U a b Ta Tb (dispersionBranch1 μL μ μR U a b Ta Tb) k = 0 :=
  ne_zero_and_dispersionLHS_eq_zero_of_quad_eq_zero rfl (quadC0_pos hμL hμLμ hμμR a b k)
    (branchRecipSign_lt_zero_and_quad_of_gt
      (signBranch1_sq μL μ μR Ta Tb) hμL hμLμ hμμR hab hTa hTb hk).2.2

/-- For any $0 < \mu_L < \mu < \mu_R$, $a < b$, $T_a, T_b > 0$, and $k$ above `branchThreshold`,
`dispersionBranch2` is nonzero and satisfies `dispersionLHS = 0`. -/
theorem dispersionBranch2_ne_zero_and_dispersionLHS_eq_zero_of_gt {μL μ μR U a b Ta Tb k : ℝ}
    (hμL : 0 < μL) (hμLμ : μL < μ) (hμμR : μ < μR)
    (hab : a < b) (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hk : branchThreshold μL μ μR U Ta Tb < k) :
    dispersionBranch2 μL μ μR U a b Ta Tb k ≠ 0 ∧
      dispersionLHS μL μ μR U a b Ta Tb (dispersionBranch2 μL μ μR U a b Ta Tb) k = 0 :=
  ne_zero_and_dispersionLHS_eq_zero_of_quad_eq_zero rfl (quadC0_pos hμL hμLμ hμμR a b k)
    (branchRecipSign_lt_zero_and_quad_of_gt
      (signBranch2_sq μL μ μR Ta Tb) hμL hμLμ hμμR hab hTa hTb hk).2.2

private lemma branchRecipSign_quad_eq_zero_of_pos {sgn μL μ μR U a b Ta Tb k : ℝ}
    (hsgn : sgn ^ 2 = 1) (hμL : 0 < μL) (hμLμ : μL < μ) (hμμR : μ < μR)
    (hab : a < b) (hnondeg : (μ - μL) * U * Tb ≠ (μR - μ) * U * Ta) (hk : 0 < k) :
    -quadA2 μL μ μR U a b Ta Tb k * branchRecipSign sgn μL μ μR U a b Ta Tb k ^ 2 +
      quadB1 μL μ μR U a b Ta Tb k * branchRecipSign sgn μL μ μR U a b Ta Tb k -
      quadC0 μL μ μR a b k = 0 := by
  by_cases hA2 : quadA2 μL μ μR U a b Ta Tb k = 0
  · have hμ : 0 < μ := lt_trans hμL hμLμ
    have hα_pos : 0 < Real.exp (2 * k * (a - b)) := Real.exp_pos _
    have hα_lt : Real.exp (2 * k * (a - b)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    have h1α : 0 < 1 - Real.exp (2 * k * (a - b)) := sub_pos.2 hα_lt
    have hEaEb : edgeTermA μL μ U Ta k * edgeTermB μ μR U Tb k = 0 := by
      have hmul : (1 - Real.exp (2 * k * (a - b))) *
          (edgeTermA μL μ U Ta k * edgeTermB μ μR U Tb k) = 0 := by
        simp only [quadA2] at hA2; linear_combination hA2
      exact (mul_eq_zero.1 hmul).resolve_left h1α.ne'
    have hnot_both : ¬ (edgeTermA μL μ U Ta k = 0 ∧ edgeTermB μ μR U Tb k = 0) := by
      rintro ⟨hEa0, hEb0⟩
      have hmA := mul_edgeTermA μL U Ta k hμ.ne'
      have hmB := mul_edgeTermB μR U Tb k hμ.ne'
      rw [hEa0, mul_zero] at hmA; rw [hEb0, mul_zero] at hmB
      have hcomb : k * ((μ - μL) * U * Tb - (μR - μ) * U * Ta) = 0 := by
        linear_combination -Tb * hmA + Ta * hmB
      exact hnondeg (sub_eq_zero.1 ((mul_eq_zero.1 hcomb).resolve_left hk.ne'))
    have hB1_ne : quadB1 μL μ μR U a b Ta Tb k ≠ 0 := by
      rcases mul_eq_zero.1 hEaEb with hEa0 | hEb0
      · have hEb_ne : edgeTermB μ μR U Tb k ≠ 0 := fun hEb0 ↦ hnot_both ⟨hEa0, hEb0⟩
        have hB1_eq : quadB1 μL μ μR U a b Ta Tb k =
            (μL + μ - Real.exp (2 * k * (a - b)) * (μL - μ)) * edgeTermB μ μR U Tb k := by
          simp only [quadB1, hEa0]; ring
        rw [hB1_eq]; exact mul_ne_zero (by nlinarith) hEb_ne
      · have hEa_ne : edgeTermA μL μ U Ta k ≠ 0 := fun hEa0 ↦ hnot_both ⟨hEa0, hEb0⟩
        have hB1_eq : quadB1 μL μ μR U a b Ta Tb k =
            (μR + μ - Real.exp (2 * k * (a - b)) * (μR - μ)) * edgeTermA μL μ U Ta k := by
          simp only [quadB1, hEb0]; ring
        rw [hB1_eq]; exact mul_ne_zero (by nlinarith) hEa_ne
    rw [branchRecipSign]
    split_ifs
    rw [hA2]
    field_simp [hB1_ne]
    ring
  · exact quad_eq_zero_of_quadA2_ne_zero hsgn hμL hμLμ hμμR hab hk hA2

/-- Under the non-coincident zero condition $(\mu - \mu_L) U T_b \ne (\mu_R - \mu) U T_a$,
`dispersionBranch1` is nonzero and satisfies `dispersionLHS = 0` at every wavenumber $k > 0$. -/
theorem dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_pos {μL μ μR U a b Ta Tb k : ℝ}
    (hμL : 0 < μL) (hμLμ : μL < μ) (hμμR : μ < μR) (hab : a < b)
    (hnondeg : (μ - μL) * U * Tb ≠ (μR - μ) * U * Ta) (hk : 0 < k) :
    dispersionBranch1 μL μ μR U a b Ta Tb k ≠ 0 ∧
      dispersionLHS μL μ μR U a b Ta Tb (dispersionBranch1 μL μ μR U a b Ta Tb) k = 0 :=
  ne_zero_and_dispersionLHS_eq_zero_of_quad_eq_zero rfl (quadC0_pos hμL hμLμ hμμR a b k)
    (branchRecipSign_quad_eq_zero_of_pos (signBranch1_sq μL μ μR Ta Tb)
      hμL hμLμ hμμR hab hnondeg hk)

/-- Under the non-coincident zero condition $(\mu - \mu_L) U T_b \ne (\mu_R - \mu) U T_a$,
`dispersionBranch2` is nonzero and satisfies `dispersionLHS = 0` at every wavenumber $k > 0$. -/
theorem dispersionBranch2_ne_zero_and_dispersionLHS_eq_zero_of_pos {μL μ μR U a b Ta Tb k : ℝ}
    (hμL : 0 < μL) (hμLμ : μL < μ) (hμμR : μ < μR) (hab : a < b)
    (hnondeg : (μ - μL) * U * Tb ≠ (μR - μ) * U * Ta) (hk : 0 < k) :
    dispersionBranch2 μL μ μR U a b Ta Tb k ≠ 0 ∧
      dispersionLHS μL μ μR U a b Ta Tb (dispersionBranch2 μL μ μR U a b Ta Tb) k = 0 :=
  ne_zero_and_dispersionLHS_eq_zero_of_quad_eq_zero rfl (quadC0_pos hμL hμLμ hμμR a b k)
    (branchRecipSign_quad_eq_zero_of_pos (signBranch2_sq μL μ μR Ta Tb)
      hμL hμLμ hμμR hab hnondeg hk)

private lemma continuousOn_inv_branchRecipSign {sgn μL μ μR U a b Ta Tb : ℝ}
    (hsgn : sgn ^ 2 = 1) (hμL : 0 < μL) (hμLμ : μL < μ) (hμμR : μ < μR)
    (hab : a < b) (hTa : 0 < Ta) (hTb : 0 < Tb) :
    ContinuousOn (fun k ↦ 1 / branchRecipSign sgn μL μ μR U a b Ta Tb k)
      (Set.Ici (branchThreshold μL μ μR U Ta Tb + 1)) := by
  have hcEa : Continuous (edgeTermA μL μ U Ta) := continuous_edgeTermA μL μ U Ta
  have hcEb : Continuous (edgeTermB μ μR U Tb) := continuous_edgeTermB μ μR U Tb
  have hcA2 : Continuous (fun k ↦ quadA2 μL μ μR U a b Ta Tb k) := by dsimp [quadA2]; fun_prop
  have hcB1 : Continuous (fun k ↦ quadB1 μL μ μR U a b Ta Tb k) := by dsimp [quadB1]; fun_prop
  have hcC0 : Continuous (fun k ↦ quadC0 μL μ μR a b k) := by dsimp [quadC0]; fun_prop
  have hcDisc : Continuous (fun k ↦ quadDisc μL μ μR U a b Ta Tb k) := by
    dsimp [quadDisc]; fun_prop
  have hcNum : Continuous (fun k ↦ quadB1 μL μ μR U a b Ta Tb k +
      sgn * Real.sqrt (quadDisc μL μ μR U a b Ta Tb k)) := by fun_prop
  have hcDen : Continuous (fun k ↦ 2 * quadA2 μL μ μR U a b Ta Tb k) := by fun_prop
  have hsmooth : ContinuousOn
      (fun k ↦ (quadB1 μL μ μR U a b Ta Tb k +
        sgn * Real.sqrt (quadDisc μL μ μR U a b Ta Tb k)) /
        (2 * quadA2 μL μ μR U a b Ta Tb k))
      (Set.Ici (branchThreshold μL μ μR U Ta Tb + 1)) := by
    refine hcNum.continuousOn.div hcDen.continuousOn fun k hk ↦ ?_
    have hgt : branchThreshold μL μ μR U Ta Tb < k := by simp only [Set.mem_Ici] at hk; linarith
    have hA2 := (branchRecipSign_lt_zero_and_quad_of_gt hsgn hμL hμLμ hμμR hab hTa hTb hgt).1
    linarith
  have hRecip : ContinuousOn (branchRecipSign sgn μL μ μR U a b Ta Tb)
      (Set.Ici (branchThreshold μL μ μR U Ta Tb + 1)) := by
    refine hsmooth.congr fun k hk ↦ ?_
    have hgt : branchThreshold μL μ μR U Ta Tb < k := by simp only [Set.mem_Ici] at hk; linarith
    have hA2 := (branchRecipSign_lt_zero_and_quad_of_gt hsgn hμL hμLμ hμμR hab hTa hTb hgt).1
    rw [branchRecipSign]
    split_ifs with h0
    · exact absurd h0 hA2.ne'
    · rfl
  refine continuousOn_const.div hRecip fun k hk ↦ ?_
  have hgt : branchThreshold μL μ μR U Ta Tb < k := by simp only [Set.mem_Ici] at hk; linarith
  exact (branchRecipSign_lt_zero_and_quad_of_gt hsgn hμL hμLμ hμμR hab hTa hTb hgt).2.1.ne

/-- Continuity of `dispersionBranch1` on `[branchThreshold + 1, ∞)`. -/
theorem continuousOn_dispersionBranch1 {μL μ μR U a b Ta Tb : ℝ}
    (hμL : 0 < μL) (hμLμ : μL < μ) (hμμR : μ < μR)
    (hab : a < b) (hTa : 0 < Ta) (hTb : 0 < Tb) :
    ContinuousOn (dispersionBranch1 μL μ μR U a b Ta Tb)
      (Set.Ici (branchThreshold μL μ μR U Ta Tb + 1)) :=
  continuousOn_inv_branchRecipSign (signBranch1_sq μL μ μR Ta Tb) hμL hμLμ hμμR hab hTa hTb

/-- Continuity of `dispersionBranch2` on `[branchThreshold + 1, ∞)`. -/
theorem continuousOn_dispersionBranch2 {μL μ μR U a b Ta Tb : ℝ}
    (hμL : 0 < μL) (hμLμ : μL < μ) (hμμR : μ < μR)
    (hab : a < b) (hTa : 0 < Ta) (hTb : 0 < Tb) :
    ContinuousOn (dispersionBranch2 μL μ μR U a b Ta Tb)
      (Set.Ici (branchThreshold μL μ μR U Ta Tb + 1)) :=
  continuousOn_inv_branchRecipSign (signBranch2_sq μL μ μR Ta Tb) hμL hμLμ hμμR hab hTa hTb

private lemma tendsto_exp_two_sub_zero {a b : ℝ} (hab : a < b) :
    Filter.Tendsto (fun k : ℝ ↦ Real.exp (2 * k * (a - b))) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun k : ℝ ↦ (2 * (a - b)) * k) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
  refine (Real.tendsto_exp_atBot.comp hlin).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]; ring_nf

private lemma tendsto_edgeTermA_mul_branchRecipSign {μL μ μR a b Ta Tb : ℝ} (U sgn : ℝ)
    (hμ : 0 < μ) (hab : a < b) (hTa : 0 < Ta) (hTb : 0 < Tb) :
    Filter.Tendsto (fun k ↦ edgeTermA μL μ U Ta k * branchRecipSign sgn μL μ μR U a b Ta Tb k)
      Filter.atTop
      (nhds (((μL + μ) * (Tb / Ta) + (μR + μ) -
        sgn * |(μL + μ) * (Tb / Ta) - (μR + μ)|) / (2 * (Tb / Ta)))) := by
  have hr0_pos : 0 < Tb / Ta := div_pos hTb hTa
  have hα := tendsto_exp_two_sub_zero hab
  have hr := tendsto_edgeTermB_div_edgeTermA (μL := μL) (μR := μR) (U := U) (Tb := Tb)
    hμ.ne' hTa.ne'
  let β : ℝ → ℝ := fun k ↦
    (μL + μ - Real.exp (2 * k * (a - b)) * (μL - μ)) *
      (edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k) +
    (μR + μ - Real.exp (2 * k * (a - b)) * (μR - μ))
  let δ : ℝ → ℝ := fun k ↦
    β k ^ 2 - 4 * (1 - Real.exp (2 * k * (a - b))) *
      (edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k) * quadC0 μL μ μR a b k
  have hβ_lim : Filter.Tendsto β Filter.atTop (nhds ((μL + μ) * (Tb / Ta) + (μR + μ))) := by
    have h1 : Filter.Tendsto (fun k ↦ μL + μ - Real.exp (2 * k * (a - b)) * (μL - μ))
        Filter.atTop (nhds (μL + μ)) := by
      simpa using (tendsto_const_nhds (x := μL + μ)).sub
        (hα.mul (tendsto_const_nhds (x := μL - μ)))
    have h2 : Filter.Tendsto (fun k ↦ μR + μ - Real.exp (2 * k * (a - b)) * (μR - μ))
        Filter.atTop (nhds (μR + μ)) := by
      simpa using (tendsto_const_nhds (x := μR + μ)).sub
        (hα.mul (tendsto_const_nhds (x := μR - μ)))
    exact (h1.mul hr).add h2
  have hC0_lim : Filter.Tendsto (fun k ↦ quadC0 μL μ μR a b k) Filter.atTop
      (nhds ((μL + μ) * (μR + μ))) := by
    have h0 : Filter.Tendsto (fun k ↦ Real.exp (2 * k * (a - b)) * (μL - μ) * (μR - μ))
        Filter.atTop (nhds 0) := by
      simpa using (hα.mul (tendsto_const_nhds (x := μL - μ))).mul
        (tendsto_const_nhds (x := μR - μ))
    have hsub := (tendsto_const_nhds (x := (μL + μ) * (μR + μ))).sub h0
    rw [sub_zero] at hsub
    exact hsub.congr fun _ ↦ rfl
  have h1α : Filter.Tendsto (fun k ↦ 1 - Real.exp (2 * k * (a - b))) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hα
  have hδ_lim : Filter.Tendsto δ Filter.atTop
      (nhds (((μL + μ) * (Tb / Ta) - (μR + μ)) ^ 2)) := by
    have hraw := (hβ_lim.pow 2).sub
      ((((tendsto_const_nhds (x := (4 : ℝ))).mul h1α).mul hr).mul hC0_lim)
    have hid : ((μL + μ) * (Tb / Ta) + (μR + μ)) ^ 2 -
        4 * 1 * (Tb / Ta) * ((μL + μ) * (μR + μ)) =
        ((μL + μ) * (Tb / Ta) - (μR + μ)) ^ 2 := by ring
    rwa [hid] at hraw
  have hsqrt_lim : Filter.Tendsto (fun k ↦ Real.sqrt (δ k)) Filter.atTop
      (nhds |(μL + μ) * (Tb / Ta) - (μR + μ)|) := by
    have hcomp := (Real.continuous_sqrt.tendsto (((μL + μ) * (Tb / Ta) - (μR + μ)) ^ 2)).comp hδ_lim
    rw [Real.sqrt_sq_eq_abs] at hcomp
    exact hcomp.congr fun _ ↦ rfl
  have hden_lim : Filter.Tendsto
      (fun k ↦ 2 * (1 - Real.exp (2 * k * (a - b))) *
        (edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k))
      Filter.atTop (nhds (2 * (Tb / Ta))) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul h1α).mul hr
  have hquot := (hβ_lim.sub ((tendsto_const_nhds (x := sgn)).mul hsqrt_lim)).div
    hden_lim (by positivity)
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (branchThreshold μL μ μR U Ta Tb)] with k hk
  obtain ⟨hEa, hEb⟩ := edgeTerms_lt_zero_of_gt_branchThreshold hμ hTa hTb hk
  have hk0 : 0 < k := lt_trans zero_lt_one
    (lt_of_le_of_lt (one_le_branchThreshold μL μ μR U Ta Tb) hk)
  have hα_lt : Real.exp (2 * k * (a - b)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hA2_pos : 0 < quadA2 μL μ μR U a b Ta Tb k := by
    simp only [quadA2]
    have hprod := mul_pos_of_neg_of_neg hEa hEb
    have h1α_pos := sub_pos.2 hα_lt
    nlinarith
  rw [branchRecipSign]
  split_ifs with h0
  · exact absurd h0 hA2_pos.ne'
  · let s := -edgeTermA μL μ U Ta k
    have hs_pos : 0 < s := neg_pos.2 hEa
    have hB1_eq : quadB1 μL μ μR U a b Ta Tb k = -s * β k := by
      dsimp only [quadB1, β, s]; field_simp [hEa.ne]; ring
    have hA2_eq : quadA2 μL μ μR U a b Ta Tb k =
        (1 - Real.exp (2 * k * (a - b))) *
          (edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k) * s ^ 2 := by
      dsimp only [quadA2, s]; field_simp [hEa.ne]
    have hDisc_eq : quadDisc μL μ μR U a b Ta Tb k = s ^ 2 * δ k := by
      simp only [quadDisc, δ, hB1_eq, hA2_eq]; ring
    have hsqrt_eq : Real.sqrt (quadDisc μL μ μR U a b Ta Tb k) = s * Real.sqrt (δ k) := by
      rw [hDisc_eq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
    have hr_ne := div_ne_zero hEb.ne hEa.ne
    have h1α_ne := (sub_pos.2 hα_lt).ne'
    simp only [Pi.div_apply]
    rw [hB1_eq, hsqrt_eq, hA2_eq]
    dsimp only [s]
    field_simp [h1α_ne, hr_ne, hEa.ne]
    ring

/-- Along `dispersionBranch1`, $d(k) \to 0$ as $k \to \infty$. -/
theorem tendsto_coeffD_dispersionBranch1 {μL μ μR U a b Ta Tb : ℝ}
    (hμ : 0 < μ) (hab : a < b) (hTa : 0 < Ta) (hTb : 0 < Tb) :
    Filter.Tendsto (coeffD μL μ U Ta (dispersionBranch1 μL μ μR U a b Ta Tb))
      Filter.atTop (nhds 0) := by
  have hlim := tendsto_edgeTermA_mul_branchRecipSign (μL := μL) (μR := μR) U
    (signBranch1 μL μ μR Ta Tb) hμ hab hTa hTb
  have hr0_ne : Tb / Ta ≠ 0 := div_ne_zero hTb.ne' hTa.ne'
  have hval : ((μL + μ) * (Tb / Ta) + (μR + μ) -
      signBranch1 μL μ μR Ta Tb * |(μL + μ) * (Tb / Ta) - (μR + μ)|) / (2 * (Tb / Ta)) =
      μL + μ := by
    simp only [signBranch1]
    split_ifs with hle
    · rw [abs_of_nonpos (by linarith)]; field_simp [hr0_ne]; ring
    · rw [abs_of_pos (by linarith)]; field_simp [hr0_ne]; ring
  rw [hval] at hlim
  have hsub := (tendsto_const_nhds (x := μL + μ)).sub hlim
  rw [sub_self] at hsub
  exact hsub.congr fun k ↦ by rw [coeffD_def, dispersionBranch1, one_div, div_inv_eq_mul]

/-- Along `dispersionBranch2`, $g(k) \to 0$ as $k \to \infty$. -/
theorem tendsto_coeffG_dispersionBranch2 {μL μ μR U a b Ta Tb : ℝ}
    (hμ : 0 < μ) (hab : a < b) (hTa : 0 < Ta) (hTb : 0 < Tb) :
    Filter.Tendsto (coeffG μ μR U Tb (dispersionBranch2 μL μ μR U a b Ta Tb))
      Filter.atTop (nhds 0) := by
  have hlim := tendsto_edgeTermA_mul_branchRecipSign (μL := μL) (μR := μR) U
    (signBranch2 μL μ μR Ta Tb) hμ hab hTa hTb
  have hr0_ne : Tb / Ta ≠ 0 := div_ne_zero hTb.ne' hTa.ne'
  have hval : ((μL + μ) * (Tb / Ta) + (μR + μ) -
      signBranch2 μL μ μR Ta Tb * |(μL + μ) * (Tb / Ta) - (μR + μ)|) / (2 * (Tb / Ta)) =
      (μR + μ) / (Tb / Ta) := by
    simp only [signBranch2]
    split_ifs with hle
    · rw [abs_of_nonpos (by linarith)]; field_simp [hr0_ne]; ring
    · rw [abs_of_pos (by linarith)]; field_simp [hr0_ne]; ring
  rw [hval] at hlim
  have hr := tendsto_edgeTermB_div_edgeTermA (μL := μL) (μR := μR) (U := U) (Tb := Tb)
    hμ.ne' hTa.ne'
  have hprod := hr.mul hlim
  rw [mul_div_cancel₀ _ hr0_ne] at hprod
  have hsub := (tendsto_const_nhds (x := μR + μ)).sub hprod
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_edgeTermA_ne_zero (μL := μL) (U := U) hμ.ne' hTa.ne'] with k hEa
  rw [coeffG_def, dispersionBranch2, one_div, div_inv_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hEa]

/-- Asymptotic growth-rate equivalence $\sigma_1(k) / (E_a(k) / (\mu_L + \mu)) \to 1$ as
$k \to \infty$ for `dispersionBranch1`. -/
theorem tendsto_dispersionBranch1_ratio {μL μ μR U a b Ta Tb : ℝ}
    (hμ : 0 < μ) (hμLμ : μL + μ ≠ 0) (hab : a < b) (hTa : 0 < Ta) (hTb : 0 < Tb) :
    Filter.Tendsto
      (fun k ↦ dispersionBranch1 μL μ μR U a b Ta Tb k / (edgeTermA μL μ U Ta k / (μL + μ)))
      Filter.atTop (nhds 1) := by
  have hEa_div := tendsto_edgeTermA_div_of_tendsto_coeffD
    (tendsto_coeffD_dispersionBranch1 (μL := μL) (μR := μR) (U := U) hμ hab hTa hTb)
  have hdiv := (tendsto_const_nhds (x := μL + μ)).div hEa_div hμLμ
  rw [div_self hμLμ] at hdiv
  exact hdiv.congr fun k ↦ by
    simp only [Pi.div_apply]
    rw [div_div_eq_mul_div, div_div_eq_mul_div, mul_comm]

/-- Asymptotic growth-rate equivalence $\sigma_2(k) / (E_b(k) / (\mu_R + \mu)) \to 1$ as
$k \to \infty$ for `dispersionBranch2`. -/
theorem tendsto_dispersionBranch2_ratio {μL μ μR U a b Ta Tb : ℝ}
    (hμ : 0 < μ) (hμRμ : μR + μ ≠ 0) (hab : a < b) (hTa : 0 < Ta) (hTb : 0 < Tb) :
    Filter.Tendsto
      (fun k ↦ dispersionBranch2 μL μ μR U a b Ta Tb k / (edgeTermB μ μR U Tb k / (μR + μ)))
      Filter.atTop (nhds 1) := by
  have hEb_div := tendsto_edgeTermB_div_of_tendsto_coeffG
    (tendsto_coeffG_dispersionBranch2 (μL := μL) (μR := μR) (U := U) hμ hab hTa hTb)
  have hdiv := (tendsto_const_nhds (x := μR + μ)).div hEb_div hμRμ
  rw [div_self hμRμ] at hdiv
  exact hdiv.congr fun k ↦ by
    simp only [Pi.div_apply]
    rw [div_div_eq_mul_div, div_div_eq_mul_div, mul_comm]

/-! ### 4. High-Wavenumber Boundedness and Repaired Asymptotic Disjunction (Proposition 1) -/

/-- Unconditional high-wavenumber boundedness of $E_a(k) / \sigma(k)$: for any $a < b$, $\mu \ne 0$,
$T_a > 0$, $T_b > 0$, and any function $\sigma$ eventually satisfying `dispersionLHS = 0`, the
ratio $|E_a(k) / \sigma(k)|$ is eventually bounded as $k \to \infty$. -/
theorem eventually_abs_edgeTermA_div_le {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hab : a < b) (hμ : μ ≠ 0) (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hdisp : ∀ᶠ k in Filter.atTop, dispersionLHS μL μ μR U a b Ta Tb σ k = 0) :
    ∃ M > 0, ∀ᶠ k in Filter.atTop, |edgeTermA μL μ U Ta k / σ k| ≤ M := by
  have hr0_pos : 0 < Tb / Ta := div_pos hTb hTa
  set r0 : ℝ := Tb / Ta
  let M : ℝ := max 1 (max (2 * |μL + μ|)
    (max (4 * |μR + μ| / r0) (max (2 * |μL - μ|) (|μR - μ| / r0))))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M, hM_pos, ?_⟩
  have hα_lt : ∀ᶠ k in Filter.atTop, Real.exp (2 * k * (a - b)) < 1 / 64 :=
    (tendsto_exp_two_sub_zero hab).eventually (Iio_mem_nhds (by norm_num))
  have hr_lim := tendsto_edgeTermB_div_edgeTermA (μL := μL) (μR := μR) (U := U) (Tb := Tb)
    hμ hTa.ne'
  have hr_mem : ∀ᶠ k in Filter.atTop,
      edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k ∈ Set.Ioo (r0 / 2) (2 * r0) :=
    hr_lim.eventually (Ioo_mem_nhds (half_lt_self hr0_pos) (by linarith))
  filter_upwards [eventually_edgeTermA_ne_zero (μL := μL) (U := U) hμ hTa.ne',
    hα_lt, hr_mem, hdisp] with k hEa hα hr hdk
  by_contra! hgt
  set I := edgeTermA μL μ U Ta k / σ k
  set r := edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k
  set α := Real.exp (2 * k * (a - b))
  have hα_pos : 0 < α := Real.exp_pos _
  have hr_pos : 0 < r := lt_trans (half_pos hr0_pos) hr.1
  have hEb_div : edgeTermB μ μR U Tb k / σ k = r * I := (div_mul_div_cancel₀ hEa).symm
  have hid : (I - (μL + μ)) * (r * I - (μR + μ)) =
      α * (I - (μL - μ)) * (r * I - (μR - μ)) := by
    rw [dispersionLHS_def, coeffC_def, coeffD_def, coeffG_def, coeffH_def, hEb_div] at hdk
    linear_combination -hdk
  have hM_sub := lt_of_le_of_lt (le_max_right _ _) hgt
  have hd0 : 2 * |μL + μ| < |I| := lt_of_le_of_lt (le_max_left _ _) hM_sub
  have hM_sub2 := lt_of_le_of_lt (le_max_right _ _) hM_sub
  have hg0 : 4 * |μR + μ| < |I| * r0 :=
    (div_lt_iff₀ hr0_pos).1 (lt_of_le_of_lt (le_max_left _ _) hM_sub2)
  have hM_sub3 := lt_of_le_of_lt (le_max_right _ _) hM_sub2
  have hc0 : 2 * |μL - μ| < |I| := lt_of_le_of_lt (le_max_left _ _) hM_sub3
  have hh0 : |μR - μ| < |I| * r0 :=
    (div_lt_iff₀ hr0_pos).1 (lt_of_le_of_lt (le_max_right _ _) hM_sub3)
  have hI_pos : 0 < |I| := lt_trans hM_pos hgt
  have hlow1 : |I| / 2 ≤ |I - (μL + μ)| := by linarith [abs_sub_abs_le_abs_sub I (μL + μ)]
  have hlow2 : r0 / 4 * |I| ≤ |r * I - (μR + μ)| := by
    have h := abs_sub_abs_le_abs_sub (r * I) (μR + μ)
    rw [abs_mul, abs_of_pos hr_pos] at h
    linarith [mul_le_mul_of_nonneg_right hr.1.le hI_pos.le]
  have hLHS : r0 / 8 * |I| ^ 2 ≤ |(I - (μL + μ)) * (r * I - (μR + μ))| := by
    rw [abs_mul]
    have hmul := mul_le_mul hlow1 hlow2 (by positivity) (by positivity)
    nlinarith
  have hup1 : |I - (μL - μ)| ≤ 3 / 2 * |I| := by linarith [abs_sub I (μL - μ)]
  have hup2 : |r * I - (μR - μ)| ≤ 3 * r0 * |I| := by
    have h := abs_sub (r * I) (μR - μ)
    rw [abs_mul, abs_of_pos hr_pos] at h
    linarith [mul_le_mul_of_nonneg_right hr.2.le hI_pos.le]
  have hRHS : |α * (I - (μL - μ)) * (r * I - (μR - μ))| ≤ 9 / 128 * r0 * |I| ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hα_pos]
    have hmul12 := mul_le_mul hup1 hup2 (abs_nonneg _) (by positivity)
    have hmulα := mul_le_mul hα.le hmul12 (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 64)
    nlinarith
  rw [hid] at hLHS
  have hrI2_pos : 0 < r0 * |I| ^ 2 := by positivity
  linarith

/-- Unconditional eventual boundedness of all four stability coefficients $c(k), d(k), g(k), h(k)$
for any function $\sigma$ eventually solving `dispersionLHS = 0`. -/
theorem eventually_coeffs_bounded {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hab : a < b) (hμ : μ ≠ 0) (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hdisp : ∀ᶠ k in Filter.atTop, dispersionLHS μL μ μR U a b Ta Tb σ k = 0) :
    ∃ C > 0, ∀ᶠ k in Filter.atTop,
      |coeffC μL μ U Ta σ k| ≤ C ∧ |coeffD μL μ U Ta σ k| ≤ C ∧
        |coeffG μ μR U Tb σ k| ≤ C ∧ |coeffH μ μR U Tb σ k| ≤ C := by
  obtain ⟨M, hM_pos, hM⟩ := eventually_abs_edgeTermA_div_le hab hμ hTa hTb hdisp
  have hr0_pos : 0 < Tb / Ta := div_pos hTb hTa
  have hr_lim := tendsto_edgeTermB_div_edgeTermA (μL := μL) (μR := μR) (U := U) (Tb := Tb)
    hμ hTa.ne'
  have hr_ub : ∀ᶠ k in Filter.atTop,
      |edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k| ≤ 2 * (Tb / Ta) := by
    filter_upwards [hr_lim.eventually (Ioo_mem_nhds (by linarith : (0 : ℝ) < Tb / Ta)
      (by linarith : Tb / Ta < 2 * (Tb / Ta)))] with k hk
    exact abs_le.2 ⟨by linarith, hk.2.le⟩
  let C : ℝ := 1 + |μL - μ| + |μL + μ| + |μR + μ| + |μR - μ| + (1 + 2 * (Tb / Ta)) * M
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_edgeTermA_ne_zero (μL := μL) (U := U) hμ hTa.ne', hM, hr_ub]
    with k hEa hI hr
  have hEb_div : edgeTermB μ μR U Tb k / σ k =
      (edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k) * (edgeTermA μL μ U Ta k / σ k) :=
    (div_mul_div_cancel₀ hEa).symm
  have hJ : |edgeTermB μ μR U Tb k / σ k| ≤ 2 * (Tb / Ta) * M := by
    rw [hEb_div, abs_mul]
    exact mul_le_mul hr hI (abs_nonneg _) (by positivity)
  have hnonneg := mul_nonneg hr0_pos.le hM_pos.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeffC_def]; linarith [abs_sub (μL - μ) (edgeTermA μL μ U Ta k / σ k),
      abs_nonneg (μL + μ), abs_nonneg (μR + μ), abs_nonneg (μR - μ)]
  · rw [coeffD_def]; linarith [abs_sub (μL + μ) (edgeTermA μL μ U Ta k / σ k),
      abs_nonneg (μL - μ), abs_nonneg (μR + μ), abs_nonneg (μR - μ)]
  · rw [coeffG_def]; linarith [abs_sub (μR + μ) (edgeTermB μ μR U Tb k / σ k),
      abs_nonneg (μL - μ), abs_nonneg (μL + μ), abs_nonneg (μR - μ), hM_pos]
  · rw [coeffH_def]; linarith [abs_sub (μR - μ) (edgeTermB μ μR U Tb k / σ k),
      abs_nonneg (μL - μ), abs_nonneg (μL + μ), abs_nonneg (μR + μ), hM_pos]

/-- Exponential damping of $e^{2 k (a - b)} c(k) h(k) \to 0$ as $k \to \infty$ for any function
$\sigma$ eventually solving `dispersionLHS = 0`. -/
theorem tendsto_exp_mul_coeffC_mul_coeffH {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hab : a < b) (hμ : μ ≠ 0) (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hdisp : ∀ᶠ k in Filter.atTop, dispersionLHS μL μ μR U a b Ta Tb σ k = 0) :
    Filter.Tendsto
      (fun k ↦ Real.exp (2 * k * (a - b)) * coeffC μL μ U Ta σ k * coeffH μ μR U Tb σ k)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC_pos, hC⟩ := eventually_coeffs_bounded hab hμ hTa hTb hdisp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Filter.Tendsto (fun k ↦ Real.exp (2 * k * (a - b)) * C ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_exp_two_sub_zero hab).mul (tendsto_const_nhds (x := C ^ 2))
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [hC] with k ⟨hc, _, _, hh⟩
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by simpa [sq] using mul_le_mul hc hh (abs_nonneg _) hC_pos.le) (Real.exp_pos _).le

/-- Unconditional product limit $d(k) g(k) \to 0$ as $k \to \infty$ for any function $\sigma$
eventually solving `dispersionLHS = 0`. -/
theorem tendsto_coeffD_mul_coeffG {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hab : a < b) (hμ : μ ≠ 0) (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hdisp : ∀ᶠ k in Filter.atTop, dispersionLHS μL μ μR U a b Ta Tb σ k = 0) :
    Filter.Tendsto (fun k ↦ coeffD μL μ U Ta σ k * coeffG μ μR U Tb σ k)
      Filter.atTop (nhds 0) := by
  refine (tendsto_exp_mul_coeffC_mul_coeffH hab hμ hTa hTb hdisp).congr' ?_
  filter_upwards [hdisp] with k hk
  rw [dispersionLHS_def] at hk
  linarith

/-- In the degenerate surface-tension resonance case $(\mu_L + \mu) / T_a = (\mu_R + \mu) / T_b$,
every function $\sigma$ eventually solving `dispersionLHS = 0` satisfies both $d(k) \to 0$ and
$g(k) \to 0$ simultaneously, without any continuity hypothesis on $\sigma$. -/
theorem tendsto_coeffD_and_coeffG_of_ratio_eq {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ}
    (hab : a < b) (hμ : μ ≠ 0) (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hdisp : ∀ᶠ k in Filter.atTop, dispersionLHS μL μ μR U a b Ta Tb σ k = 0)
    (hratio : (μL + μ) / Ta = (μR + μ) / Tb) :
    Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (coeffG μ μR U Tb σ) Filter.atTop (nhds 0) := by
  have hg0_eq : μR + μ = Tb / Ta * (μL + μ) := by
    rw [div_eq_div_iff hTa.ne' hTb.ne'] at hratio
    field_simp [hTa.ne']; linarith
  obtain ⟨C, _, hC⟩ := eventually_coeffs_bounded hab hμ hTa hTb hdisp
  have hr_lim := tendsto_edgeTermB_div_edgeTermA (μL := μL) (μR := μR) (U := U) (Tb := Tb)
    hμ hTa.ne'
  have herr : Filter.Tendsto
      (fun k ↦ (Tb / Ta - edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k) *
        (μL + μ) * coeffD μL μ U Ta σ k)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 := (tendsto_const_nhds (x := Tb / Ta)).sub hr_lim
    rw [sub_self] at h0
    have hdiff : Filter.Tendsto
        (fun k ↦ |Tb / Ta - edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k| * (|μL + μ| * C))
        Filter.atTop (nhds 0) := by
      simpa using h0.abs.mul (tendsto_const_nhds (x := |μL + μ| * C))
    refine squeeze_zero_norm' ?_ hdiff
    filter_upwards [hC] with k ⟨_, hd, _, _⟩
    simp only [Real.norm_eq_abs, abs_mul, abs_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) (abs_nonneg _)
  have hrd2 : Filter.Tendsto
      (fun k ↦ (edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k) * coeffD μL μ U Ta σ k ^ 2)
      Filter.atTop (nhds 0) := by
    have hsub := (tendsto_coeffD_mul_coeffG hab hμ hTa hTb hdisp).sub herr
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_edgeTermA_ne_zero (μL := μL) (U := U) hμ hTa.ne'] with k hEa
    have hEb_div : edgeTermB μ μR U Tb k / σ k =
        (edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k) * (edgeTermA μL μ U Ta k / σ k) :=
      (div_mul_div_cancel₀ hEa).symm
    rw [coeffG_def, coeffD_def, hg0_eq, hEb_div]
    ring
  have hr0_ne : Tb / Ta ≠ 0 := div_ne_zero hTb.ne' hTa.ne'
  have hd2 : Filter.Tendsto (fun k ↦ coeffD μL μ U Ta σ k ^ 2) Filter.atTop (nhds 0) := by
    have hdiv := hrd2.div hr_lim hr0_ne
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hr_lim.eventually_ne hr0_ne] with k hr_ne
    exact mul_div_cancel_left₀ _ hr_ne
  have hd : Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hd2
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ by simp [Function.comp_apply, Real.sqrt_sq_eq_abs]
  have hg := tendsto_coeffG_of_tendsto_coeffD (μR := μR) (Tb := Tb) hμ hTa.ne' hd
  rw [hg0_eq, sub_self] at hg
  exact ⟨hd, hg⟩

/-- Repaired asymptotic disjunction for continuous growth-rate branches: if $a < b$, $\mu > 0$,
$T_a > 0$, $T_b > 0$, $\sigma(k)$ is eventually nonzero and eventually satisfies
`dispersionLHS = 0`, and $\sigma$ is continuous on a half-line $[K, \infty)$, then either
$d(k) \to 0$ or $g(k) \to 0$ as $k \to \infty$. -/
theorem tendsto_coeffD_or_coeffG_of_continuousOn {μL μ μR U a b Ta Tb K : ℝ} {σ : ℝ → ℝ}
    (hab : a < b) (hμ : 0 < μ) (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hσ : ∀ᶠ k in Filter.atTop, σ k ≠ 0)
    (hdisp : ∀ᶠ k in Filter.atTop, dispersionLHS μL μ μR U a b Ta Tb σ k = 0)
    (hcont : ContinuousOn σ (Set.Ici K)) :
    Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0) ∨
      Filter.Tendsto (coeffG μ μR U Tb σ) Filter.atTop (nhds 0) := by
  by_cases hratio : (μL + μ) / Ta = (μR + μ) / Tb
  · exact Or.inl (tendsto_coeffD_and_coeffG_of_ratio_eq hab hμ.ne' hTa hTb hdisp hratio).1
  · have hr0_pos : 0 < Tb / Ta := div_pos hTb hTa
    set r0 : ℝ := Tb / Ta
    set Δ : ℝ := |(μR + μ) - r0 * (μL + μ)|
    have hΔ_pos : 0 < Δ := by
      refine abs_pos.2 fun h0 ↦ hratio ?_
      rw [div_eq_div_iff hTa.ne' hTb.ne']
      have h1 : μR + μ = Tb / Ta * (μL + μ) := sub_eq_zero.1 h0
      field_simp [hTa.ne'] at h1; linarith
    set η : ℝ := min (Δ / 5) (Δ / (10 * r0))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hη1 : η ≤ Δ / 5 := min_le_left _ _
    have hη2 : 2 * r0 * η ≤ Δ / 5 := by
      have hmul := mul_le_mul_of_nonneg_left (min_le_right (Δ / 5) (Δ / (10 * r0)))
        (by positivity : (0 : ℝ) ≤ 2 * r0)
      have hsimp : 2 * r0 * (Δ / (10 * r0)) = Δ / 5 := by field_simp [hr0_pos.ne']; ring
      rwa [hsimp] at hmul
    have hr_lim := tendsto_edgeTermB_div_edgeTermA (μL := μL) (μR := μR) (U := U) (Tb := Tb)
      hμ.ne' hTa.ne'
    have hsep_lim : Filter.Tendsto
        (fun k ↦ |(μR + μ) -
          (edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k) * (μL + μ)|)
        Filter.atTop (nhds Δ) :=
      ((tendsto_const_nhds (x := μR + μ)).sub
        (hr_lim.mul (tendsto_const_nhds (x := μL + μ)))).abs
    have hprod_abs : Filter.Tendsto
        (fun k ↦ |coeffD μL μ U Ta σ k * coeffG μ μR U Tb σ k|) Filter.atTop (nhds 0) := by
      simpa using (tendsto_coeffD_mul_coeffG hab hμ.ne' hTa hTb hdisp).abs
    have hev : ∀ᶠ k in Filter.atTop,
        K ≤ k ∧ σ k ≠ 0 ∧ edgeTermA μL μ U Ta k ≠ 0 ∧
          0 < edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k ∧
          edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k < 2 * r0 ∧
          Δ / 2 < |(μR + μ) -
            (edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k) * (μL + μ)| ∧
          |coeffD μL μ U Ta σ k * coeffG μ μR U Tb σ k| < η ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop K, hσ,
        eventually_edgeTermA_ne_zero (μL := μL) (U := U) hμ.ne' hTa.ne',
        hr_lim.eventually (Ioo_mem_nhds hr0_pos (by linarith : r0 < 2 * r0)),
        hsep_lim.eventually (Ioi_mem_nhds (half_lt_self hΔ_pos)),
        hprod_abs.eventually (Iio_mem_nhds (sq_pos_of_pos hη_pos))]
        with k hk1 hk2 hk3 hk4 hk5 hk6
      exact ⟨hk1, hk2, hk3, hk4.1, hk4.2, hk5, hk6⟩
    obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.1 hev
    have hnot_both_le : ∀ k ≥ K₂,
        ¬ (|coeffD μL μ U Ta σ k| ≤ η ∧ |coeffG μ μR U Tb σ k| ≤ η) := by
      rintro k hk ⟨hd_le, hg_le⟩
      obtain ⟨_, _, hEa, hr_pos, hr_lt, hsep, _⟩ := hK₂ k hk
      have hEb_div : edgeTermB μ μR U Tb k / σ k =
          (edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k) * (edgeTermA μL μ U Ta k / σ k) :=
        (div_mul_div_cancel₀ hEa).symm
      have hid : (μR + μ) - (edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k) * (μL + μ) =
          coeffG μ μR U Tb σ k -
            (edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k) * coeffD μL μ U Ta σ k := by
        rw [coeffG_def, coeffD_def, hEb_div]; ring
      rw [hid] at hsep
      have htri := abs_sub (coeffG μ μR U Tb σ k)
        ((edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k) * coeffD μL μ U Ta σ k)
      rw [abs_mul, abs_of_pos hr_pos] at htri
      have hmul := mul_le_mul hr_lt.le hd_le (abs_nonneg _) (by positivity)
      linarith
    have hnot_both_ge : ∀ k ≥ K₂,
        ¬ (η ≤ |coeffD μL μ U Ta σ k| ∧ η ≤ |coeffG μ μR U Tb σ k|) := by
      rintro k hk ⟨hd_ge, hg_ge⟩
      obtain ⟨_, _, _, _, _, _, hprod_lt⟩ := hK₂ k hk
      rw [abs_mul] at hprod_lt
      have hmul : η ^ 2 ≤ |coeffD μL μ U Ta σ k| * |coeffG μ μR U Tb σ k| := by
        simpa [sq] using mul_le_mul hd_ge hg_ge hη_pos.le (abs_nonneg _)
      linarith
    have hd_ne_η : ∀ k ≥ K₂, |coeffD μL μ U Ta σ k| ≠ η := by
      intro k hk heq
      by_cases hg : |coeffG μ μR U Tb σ k| ≤ η
      · exact hnot_both_le k hk ⟨heq.le, hg⟩
      · exact hnot_both_ge k hk ⟨heq.ge, le_of_not_ge hg⟩
    have hf_cont : ContinuousOn (fun k ↦ |coeffD μL μ U Ta σ k|) (Set.Ici K₂) := by
      have hσ_K₂ : ContinuousOn σ (Set.Ici K₂) :=
        hcont.mono (Set.Ici_subset_Ici.2 (hK₂ K₂ le_rfl).1)
      have hfun : ContinuousOn (fun k ↦ μL + μ - edgeTermA μL μ U Ta k / σ k) (Set.Ici K₂) :=
        continuousOn_const.sub ((continuous_edgeTermA μL μ U Ta).continuousOn.div hσ_K₂
          fun k hk ↦ (hK₂ k hk).2.1)
      exact continuous_abs.comp_continuousOn (hfun.congr fun k _ ↦ coeffD_def μL μ U Ta σ k)
    have hupper : Filter.Tendsto
        (fun k ↦ |coeffD μL μ U Ta σ k * coeffG μ μR U Tb σ k| / η) Filter.atTop (nhds 0) := by
      simpa using hprod_abs.div_const η
    rcases lt_or_gt_of_ne (hd_ne_η K₂ le_rfl) with hlt | hgt
    · left
      have hall_lt : ∀ k ≥ K₂, |coeffD μL μ U Ta σ k| < η := by
        intro k hk
        by_contra hnot
        have hgt_k := lt_of_le_of_ne (not_lt.1 hnot) (hd_ne_η k hk).symm
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hk
          (hf_cont.mono Set.Icc_subset_Ici_self) ⟨hlt.le, hgt_k.le⟩
        exact hd_ne_η c hc.1 hfc
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_ hupper
      filter_upwards [Filter.eventually_ge_atTop K₂] with k hk
      have hg_gt : η < |coeffG μ μR U Tb σ k| := by
        by_contra hle; exact hnot_both_le k hk ⟨(hall_lt k hk).le, not_lt.1 hle⟩
      simp only [Real.norm_eq_abs, abs_abs, abs_mul]
      rw [le_div_iff₀ hη_pos]
      exact mul_le_mul_of_nonneg_left hg_gt.le (abs_nonneg _)
    · right
      have hall_gt : ∀ k ≥ K₂, η < |coeffD μL μ U Ta σ k| := by
        intro k hk
        by_contra hnot
        have hlt_k := lt_of_le_of_ne (not_lt.1 hnot) (hd_ne_η k hk)
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hk
          (hf_cont.mono Set.Icc_subset_Ici_self) ⟨hlt_k.le, hgt.le⟩
        exact hd_ne_η c hc.1 hfc
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_ hupper
      filter_upwards [Filter.eventually_ge_atTop K₂] with k hk
      simp only [Real.norm_eq_abs, abs_abs, abs_mul]
      rw [le_div_iff₀ hη_pos, mul_comm |coeffG μ μR U Tb σ k| η]
      exact mul_le_mul_of_nonneg_right (hall_gt k hk).le (abs_nonneg _)

/-- Global-positivity wrapper for `tendsto_coeffD_or_coeffG_of_continuousOn` when $\sigma(k) \ne 0$
and `dispersionLHS = 0` hold for every wavenumber $k > 0$. -/
theorem tendsto_coeffD_or_coeffG_of_forall_pos {μL μ μR U a b Ta Tb K : ℝ} {σ : ℝ → ℝ}
    (hab : a < b) (hμ : 0 < μ) (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hdisp : ∀ k > 0, σ k ≠ 0 ∧ dispersionLHS μL μ μR U a b Ta Tb σ k = 0)
    (hcont : ContinuousOn σ (Set.Ici K)) :
    Filter.Tendsto (coeffD μL μ U Ta σ) Filter.atTop (nhds 0) ∨
      Filter.Tendsto (coeffG μ μR U Tb σ) Filter.atTop (nhds 0) := by
  have hev_σ : ∀ᶠ k in Filter.atTop, σ k ≠ 0 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with k hk using (hdisp k hk).1
  have hev_d : ∀ᶠ k in Filter.atTop, dispersionLHS μL μ μR U a b Ta Tb σ k = 0 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with k hk using (hdisp k hk).2
  exact tendsto_coeffD_or_coeffG_of_continuousOn hab hμ hTa hTb hev_σ hev_d hcont

/-! ### 5. Standing-Assumption-Compliant Counterexamples for Section 3 Discrepancies -/

/-- Standing-assumption-compliant counterexample showing that under $d(k) \to 0$, the limit of
$g(k)$ can vanish: on $(\mu_L, \mu, \mu_R, U, a, b, T_a, T_b) = (1, 2, 3, 1, -2, -1, 3, 5)$,
`dispersionBranch1` satisfies $\sigma(k) \ne 0$ and `dispersionLHS = 0` for all $k > 0$, is
continuous on `[branchThreshold + 1, ∞)`, and satisfies both $d(k) \to 0$ and $g(k) \to 0$. -/
theorem remark2_coeffG_zero_counterexample :
    let σ := dispersionBranch1 1 2 3 1 (-2) (-1) 3 5
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 3 ∧ (-2 : ℝ) < -1 ∧ (-1 : ℝ) ≤ 0 ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 ∧ (0 : ℝ) < 5) ∧
    (∀ k > 0, σ k ≠ 0 ∧ dispersionLHS 1 2 3 1 (-2) (-1) 3 5 σ k = 0) ∧
    ContinuousOn σ (Set.Ici (branchThreshold 1 2 3 1 3 5 + 1)) ∧
    Filter.Tendsto (coeffD 1 2 1 3 σ) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (coeffG 2 3 1 5 σ) Filter.atTop (nhds 0) := by
  intro σ
  have hD : Filter.Tendsto (coeffD 1 2 1 3 σ) Filter.atTop (nhds 0) :=
    tendsto_coeffD_dispersionBranch1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hG_raw := tendsto_coeffG_of_tendsto_coeffD (μR := 3) (Tb := 5)
    (by norm_num) (by norm_num) hD
  have h0 : (3 : ℝ) + 2 - 5 / 3 * (1 + 2) = 0 := by norm_num
  rw [h0] at hG_raw
  refine ⟨by norm_num, fun _ hk ↦ dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk,
    continuousOn_dispersionBranch1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), hD, hG_raw⟩

/-- Standing-assumption-compliant counterexample showing that under $d(k) \to 0$, the limit of
$h(k)$ can vanish: on $(\mu_L, \mu, \mu_R, U, a, b, T_a, T_b) = (1, 2, 3, 1, -2, -1, 3, 1)$,
`dispersionBranch1` satisfies $\sigma(k) \ne 0$ and `dispersionLHS = 0` for all $k > 0$, is
continuous on `[branchThreshold + 1, ∞)`, and satisfies both $d(k) \to 0$ and $h(k) \to 0$. -/
theorem remark2_coeffH_zero_counterexample :
    let σ := dispersionBranch1 1 2 3 1 (-2) (-1) 3 1
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 3 ∧ (-2 : ℝ) < -1 ∧ (-1 : ℝ) ≤ 0 ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 ∧ (0 : ℝ) < 1) ∧
    (∀ k > 0, σ k ≠ 0 ∧ dispersionLHS 1 2 3 1 (-2) (-1) 3 1 σ k = 0) ∧
    ContinuousOn σ (Set.Ici (branchThreshold 1 2 3 1 3 1 + 1)) ∧
    Filter.Tendsto (coeffD 1 2 1 3 σ) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (coeffH 2 3 1 1 σ) Filter.atTop (nhds 0) := by
  intro σ
  have hD : Filter.Tendsto (coeffD 1 2 1 3 σ) Filter.atTop (nhds 0) :=
    tendsto_coeffD_dispersionBranch1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hH_raw := tendsto_coeffH_of_tendsto_coeffD (μR := 3) (Tb := 1)
    (by norm_num) (by norm_num) hD
  have h0 : (3 : ℝ) - 2 - 1 / 3 * (1 + 2) = 0 := by norm_num
  rw [h0] at hH_raw
  refine ⟨by norm_num, fun _ hk ↦ dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk,
    continuousOn_dispersionBranch1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), hD, hH_raw⟩

/-- Standing-assumption-compliant counterexample showing that under $g(k) \to 0$, the limit of
$d(k)$ can vanish: on $(\mu_L, \mu, \mu_R, U, a, b, T_a, T_b) = (1, 2, 3, 1, -2, -1, 3, 5)$,
`dispersionBranch2` satisfies $\sigma(k) \ne 0$ and `dispersionLHS = 0` for all $k > 0$, is
continuous on `[branchThreshold + 1, ∞)`, and satisfies both $g(k) \to 0$ and $d(k) \to 0$. -/
theorem remark2_coeffD_zero_counterexample :
    let σ := dispersionBranch2 1 2 3 1 (-2) (-1) 3 5
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 3 ∧ (-2 : ℝ) < -1 ∧ (-1 : ℝ) ≤ 0 ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 ∧ (0 : ℝ) < 5) ∧
    (∀ k > 0, σ k ≠ 0 ∧ dispersionLHS 1 2 3 1 (-2) (-1) 3 5 σ k = 0) ∧
    ContinuousOn σ (Set.Ici (branchThreshold 1 2 3 1 3 5 + 1)) ∧
    Filter.Tendsto (coeffG 2 3 1 5 σ) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (coeffD 1 2 1 3 σ) Filter.atTop (nhds 0) := by
  intro σ
  have hG : Filter.Tendsto (coeffG 2 3 1 5 σ) Filter.atTop (nhds 0) :=
    tendsto_coeffG_dispersionBranch2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD_raw := tendsto_coeffD_of_tendsto_coeffG (μL := 1) (Ta := 3)
    (by norm_num) (by norm_num) hG
  have h0 : (1 : ℝ) + 2 - 3 / 5 * (3 + 2) = 0 := by norm_num
  rw [h0] at hD_raw
  refine ⟨by norm_num, fun _ hk ↦ dispersionBranch2_ne_zero_and_dispersionLHS_eq_zero_of_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk,
    continuousOn_dispersionBranch2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), hG, hD_raw⟩

/-- Piecewise growth-rate function on $(\mu_L, \mu, \mu_R, U, a, b, T_a, T_b) =
(1, 2, 3, 1, -2, -1, 1, 2)$ that switches between `dispersionBranch1` on even integer intervals
and `dispersionBranch2` on odd integer intervals. -/
noncomputable def alternatingGrowthRate (k : ℝ) : ℝ :=
  if Even ⌊k⌋₊ then
    dispersionBranch1 1 2 3 1 (-2) (-1) 1 2 k
  else
    dispersionBranch2 1 2 3 1 (-2) (-1) 1 2 k

/-- Definitional unfolding of `alternatingGrowthRate`. -/
theorem alternatingGrowthRate_def (k : ℝ) :
    alternatingGrowthRate k =
      if Even ⌊k⌋₊ then
        dispersionBranch1 1 2 3 1 (-2) (-1) 1 2 k
      else
        dispersionBranch2 1 2 3 1 (-2) (-1) 1 2 k := by
  rfl

/-- Standing-assumption-compliant counterexample showing that without a branch-continuity
hypothesis on $\sigma$, the dispersion equation `dispersionLHS = 0` for all $k > 0$ does not
imply $d(k) \to 0$ or $g(k) \to 0$: on $(1, 2, 3, 1, -2, -1, 1, 2)$, `alternatingGrowthRate`
is everywhere nonzero on $(0, \infty)$ and satisfies `dispersionLHS = 0` for all $k > 0$, yet
neither $d(k) \to 0$ nor $g(k) \to 0$ as $k \to \infty$. -/
theorem alternatingGrowthRate_counterexample :
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 3 ∧ (-2 : ℝ) < -1 ∧ (-1 : ℝ) ≤ 0 ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2) ∧
    (∀ k > 0, alternatingGrowthRate k ≠ 0 ∧
      dispersionLHS 1 2 3 1 (-2) (-1) 1 2 alternatingGrowthRate k = 0) ∧
    ¬ Filter.Tendsto (coeffD 1 2 1 1 alternatingGrowthRate) Filter.atTop (nhds 0) ∧
    ¬ Filter.Tendsto (coeffG 2 3 1 2 alternatingGrowthRate) Filter.atTop (nhds 0) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro k hk
    have hval : alternatingGrowthRate k =
        if Even ⌊k⌋₊ then dispersionBranch1 1 2 3 1 (-2) (-1) 1 2 k
        else dispersionBranch2 1 2 3 1 (-2) (-1) 1 2 k := rfl
    split_ifs at hval with he
    · obtain ⟨hne, hdisp⟩ := dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_pos
        (μL := 1) (μ := 2) (μR := 3) (U := 1) (a := -2) (b := -1) (Ta := 1) (Tb := 2) (k := k)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
      rw [dispersionLHS_congr_apply hval]
      exact ⟨hval ▸ hne, hdisp⟩
    · obtain ⟨hne, hdisp⟩ := dispersionBranch2_ne_zero_and_dispersionLHS_eq_zero_of_pos
        (μL := 1) (μ := 2) (μR := 3) (U := 1) (a := -2) (b := -1) (Ta := 1) (Tb := 2) (k := k)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk
      rw [dispersionLHS_congr_apply hval]
      exact ⟨hval ▸ hne, hdisp⟩
  · intro hD_zero
    let u : ℕ → ℝ := fun n ↦ ((2 * n + 1 : ℕ) : ℝ)
    have hu_top : Filter.Tendsto u Filter.atTop Filter.atTop := by
      have hnat : Filter.Tendsto (fun n : ℕ ↦ 2 * n + 1) Filter.atTop Filter.atTop :=
        (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega)) fun b ↦ ⟨b, by omega⟩
      exact tendsto_natCast_atTop_atTop.comp hnat
    have hsub0 : Filter.Tendsto (fun n ↦ coeffD 1 2 1 1 alternatingGrowthRate (u n))
        Filter.atTop (nhds 0) := (hD_zero.comp hu_top).congr fun _ ↦ rfl
    have hG2 : Filter.Tendsto (coeffG 2 3 1 2 (dispersionBranch2 1 2 3 1 (-2) (-1) 1 2))
        Filter.atTop (nhds 0) :=
      tendsto_coeffG_dispersionBranch2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hD2 := tendsto_coeffD_of_tendsto_coeffG (μL := 1) (Ta := 1)
      (by norm_num) (by norm_num) hG2
    have hhalf : (1 : ℝ) + 2 - 1 / 2 * (3 + 2) = 1 / 2 := by norm_num
    rw [hhalf] at hD2
    have hsub_half : Filter.Tendsto (fun n ↦ coeffD 1 2 1 1 alternatingGrowthRate (u n))
        Filter.atTop (nhds (1 / 2)) := by
      refine (hD2.comp hu_top).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      have hodd : ¬ Even ⌊u n⌋₊ := by
        simp only [u, Nat.floor_natCast]
        exact Nat.not_even_bit1 n
      have hval : alternatingGrowthRate (u n) = dispersionBranch2 1 2 3 1 (-2) (-1) 1 2 (u n) := by
        simp [alternatingGrowthRate, hodd]
      exact (coeffD_congr_apply hval).symm
    have heq : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique hsub0 hsub_half
    norm_num at heq
  · intro hG_zero
    let v : ℕ → ℝ := fun n ↦ ((2 * n : ℕ) : ℝ)
    have hv_top : Filter.Tendsto v Filter.atTop Filter.atTop := by
      have hnat : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
        (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega)) fun b ↦ ⟨b, by omega⟩
      exact tendsto_natCast_atTop_atTop.comp hnat
    have hsub0 : Filter.Tendsto (fun n ↦ coeffG 2 3 1 2 alternatingGrowthRate (v n))
        Filter.atTop (nhds 0) := (hG_zero.comp hv_top).congr fun _ ↦ rfl
    have hD1 : Filter.Tendsto (coeffD 1 2 1 1 (dispersionBranch1 1 2 3 1 (-2) (-1) 1 2))
        Filter.atTop (nhds 0) :=
      tendsto_coeffD_dispersionBranch1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hG1 := tendsto_coeffG_of_tendsto_coeffD (μR := 3) (Tb := 2)
      (by norm_num) (by norm_num) hD1
    have hneg1 : (3 : ℝ) + 2 - 2 / 1 * (1 + 2) = -1 := by norm_num
    rw [hneg1] at hG1
    have hsub_neg1 : Filter.Tendsto (fun n ↦ coeffG 2 3 1 2 alternatingGrowthRate (v n))
        Filter.atTop (nhds (-1)) := by
      refine (hG1.comp hv_top).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      have heven : Even ⌊v n⌋₊ := by
        simp only [v, Nat.floor_natCast]
        exact even_two_mul n
      have hval : alternatingGrowthRate (v n) = dispersionBranch1 1 2 3 1 (-2) (-1) 1 2 (v n) := by
        simp [alternatingGrowthRate, heven]
      exact (coeffG_congr_apply hval).symm
    have heq : (0 : ℝ) = -1 := tendsto_nhds_unique hsub0 hsub_neg1
    norm_num at heq

end Papers.arxiv_2211_03519
