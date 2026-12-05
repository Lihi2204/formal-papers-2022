module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debajyoti Choudhuri, "A quick sneak-peek at the $s$-fractional Laplacian operator",
arXiv:2205.04084, https://arxiv.org/abs/2205.04084. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2205_04084.AllenCahnAsymptotics

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2205_04084.HalfPlaneBranchCut
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Compact-Support Far-Field Decay, Derivative Linearization, and Non-Schwartz Obstructions

Formalization of the far-field decay of `(-Δ)^s u` for compactly supported `C^2` functions,
derivative linearization of the fractional Allen–Cahn equation `(-Δ)^s u + W'(u) = 0`, and
non-compactness, non-Schwartz, and non-exponential-decay obstructions from Section 3
(`\label{asyp_res1}`, lines 150–168) of Debajyoti Choudhuri, *A quick sneak-peek at the
$s$-fractional Laplacian operator* (`arXiv:2205.04084`), together with formal witnesses for the
analyticity slip (lines 157, 168) and the near-origin `|x|^{2-2s}` claim (line 163).

## Main declarations

* `Papers.arxiv_2205_04084.tendsto_abs_rpow_mul_fracLaplacian1D_of_hasCompactSupport_atTop`,
  `Papers.arxiv_2205_04084.tendsto_abs_rpow_mul_fracLaplacian1D_of_hasCompactSupport_atBot`,
  `Papers.arxiv_2205_04084.tendsto_abs_rpow_two_mul_fracLaplacian1D_of_hasCompactSupport_atTop`:
  exact `|x| ^ (1 + 2 * s)` far-field limit `-fracLaplacianConst1D s * ∫ y, u y` at `±∞` for
  compactly supported `C^2` functions (`0 < s < 1`), and vanishing of the `|x| ^ (2 * s)`
  rescaling.
* `Papers.arxiv_2205_04084.eq_zero_of_analyticOnNhd_of_hasCompactSupport`,
  `Papers.arxiv_2205_04084.exists_smooth_compactSupport_pos_fracLaplacian1D_zero`: vanishing of
  globally real-analytic compactly supported functions on `ℝ`, and strict positivity of
  `fracLaplacian1D s u 0` for a smooth compactly supported bump refuting `|fracLaplacian1D s u x| ≤
  C * |x| ^ (2 - 2 * s)` near `0`.
* `Papers.arxiv_2205_04084.hasDerivAt_fracLaplacian1D`,
  `Papers.arxiv_2205_04084.allen_cahn_deriv_linearization`: differentiation under the
  singular integral for bounded `C^3` functions with bounded derivative and exact linearization
  `fracLaplacian1D s (deriv u) x + deriv (deriv W) (u x) * deriv u x = 0`.
* `Papers.arxiv_2205_04084.not_hasCompactSupport_of_allen_cahn`,
  `Papers.arxiv_2205_04084.not_hasCompactSupport_sub_heaviside_of_allen_cahn`,
  `Papers.arxiv_2205_04084.not_exists_schwartzMap_eventuallyEq_one_sub_of_allen_cahn`,
  `Papers.arxiv_2205_04084.not_exists_schwartzMap_sub_heaviside_of_allen_cahn`,
  `Papers.arxiv_2205_04084.tendsto_exp_mul_one_sub_atTop_of_allen_cahn`: non-compactness of `u`
  and `u - heavisideStep`, non-Schwartz obstruction on `atTop` for `1 - u` and
  `u - heavisideStep`, and super-exponential ratio blow-up `exp (c * x) * (1 - u x) → +∞`.

## Source correspondence

* `notes_on_fractional_Laplacian.tex`:
  - Section 3, lines 157–163:
    `Papers.arxiv_2205_04084.tendsto_abs_rpow_mul_fracLaplacian1D_of_hasCompactSupport_atTop`,
    `Papers.arxiv_2205_04084.tendsto_abs_rpow_mul_fracLaplacian1D_of_hasCompactSupport_atBot`,
    `Papers.arxiv_2205_04084.tendsto_abs_rpow_two_mul_fracLaplacian1D_of_hasCompactSupport_atTop`,
    `Papers.arxiv_2205_04084.eq_zero_of_analyticOnNhd_of_hasCompactSupport`,
    `Papers.arxiv_2205_04084.exists_smooth_compactSupport_pos_fracLaplacian1D_zero`.
  - Section 3, `\eqref{allen-cahn-type1}`–`\eqref{allen-cahn-type2}` (lines 164–167):
    `Papers.arxiv_2205_04084.hasDerivAt_fracLaplacian1D`,
    `Papers.arxiv_2205_04084.allen_cahn_deriv_linearization`.
  - Section 3, line 168:
    `Papers.arxiv_2205_04084.not_hasCompactSupport_of_allen_cahn`,
    `Papers.arxiv_2205_04084.not_hasCompactSupport_sub_heaviside_of_allen_cahn`,
    `Papers.arxiv_2205_04084.not_exists_schwartzMap_eventuallyEq_one_sub_of_allen_cahn`,
    `Papers.arxiv_2205_04084.not_exists_schwartzMap_sub_heaviside_of_allen_cahn`,
    `Papers.arxiv_2205_04084.tendsto_exp_mul_one_sub_atTop_of_allen_cahn`.

## Formalization Notes

* Lines 157 and 168 assume `u` is a *"compactly supported smooth, analytic function in ℝ"*,
  which forces `u = 0` globally (`eq_zero_of_analyticOnNhd_of_hasCompactSupport`), and line 157
  states that `(-Δ)^s u` is of order `1 / |x| ^ (2 * s)`, whereas line 163 states the true
  far-field order `1 / |x| ^ (1 + 2 * s)` for `0 < s < 1` (`C^2` compactly supported `u`).
* Line 163 states that for `x` near the origin and `s < 1`, `(-Δ)^s u(x) ~ |x| ^ (2 - 2 * s)`;
  while the inner-ball integral `abs_integral_ball_secondDiff_le` scales as `r ^ (2 - 2 * s)`,
  `(-Δ)^s u(0)` itself can be strictly positive (refuted by
  `exists_smooth_compactSupport_pos_fracLaplacian1D_zero`).
* Displays `\eqref{allen-cahn-type1}` and `\eqref{allen-cahn-type2}` (lines 165–167) write
  `(-Δ)^s w = W''(1) w` and `(-Δ)^s w = W''(0) w`, matching the sign convention of
  `\eqref{allen-cahn-type}` (`(-Δ)^s v = W'(v)`) rather than the double-well equation
  `(-Δ)^s u + W'(u) = 0`, whose derivative linearization is
  `(-Δ)^s (u') + W''(u) u' = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_04084

open Filter MeasureTheory Metric Set FractionalEvolution
open scoped ContDiff Real Topology SchwartzMap

section CompactSupportDecay

private lemma exists_radius_tsupport_subset_ball {u : ℝ → ℝ} (hu_supp : HasCompactSupport u) :
    ∃ R : ℝ, 0 < R ∧ ∀ y : ℝ, R ≤ |y| → u y = 0 := by
  obtain ⟨r, hr⟩ := hu_supp.isCompact.isBounded.subset_ball 0
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y hy ↦ ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have hy_ball := hr hmem
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy_ball
  exact (le_max_left r 1 |>.trans hy).not_gt hy_ball

private lemma exists_bound_of_continuous_of_hasCompactSupport {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_supp : HasCompactSupport u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |u y| ≤ M := by
  obtain ⟨R, hR, hzero⟩ := exists_radius_tsupport_subset_ball hu_supp
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) hu_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun y ↦ ?_⟩
  by_cases hy : y ∈ Icc (-R) R
  · exact (Real.norm_eq_abs _ ▸ hM y hy).trans (le_max_left _ _)
  · have hge : R ≤ |y| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · exact h2.le.trans (le_abs_self y)
    rw [hzero y hge, abs_zero]
    exact le_max_right _ _

/-- Far-field decay at `+∞` of `(-Δ)^s u` for compactly supported `C^2` functions (`0 < s < 1`):
`|x| ^ (1 + 2 * s) * fracLaplacian1D s u x → -fracLaplacianConst1D s * ∫ y, u y`. -/
theorem tendsto_abs_rpow_mul_fracLaplacian1D_of_hasCompactSupport_atTop
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_supp : HasCompactSupport u)
    (hu_diff : ∀ x, ContDiffAt ℝ 2 u x) :
    Tendsto (fun x : ℝ ↦ |x| ^ (1 + 2 * s) * fracLaplacian1D s u x) atTop
      (𝓝 (-fracLaplacianConst1D s * ∫ y : ℝ, u y)) := by
  obtain ⟨R, hR, hzero⟩ := exists_radius_tsupport_subset_ball hu_supp
  obtain ⟨M, hM_nn, hu_bdd⟩ := exists_bound_of_continuous_of_hasCompactSupport hu_cont hu_supp
  have heq : ∀ᶠ x : ℝ in atTop,
      |x| ^ (1 + 2 * s) * fracLaplacian1D s u x =
        -fracLaplacianConst1D s * ∫ y in Icc (-R) R, u y * (x / |x - y|) ^ (1 + 2 * s) := by
    filter_upwards [eventually_ge_atTop (2 * R)] with x hx
    have hx_pos : 0 < x := by linarith
    have hr : 0 < x - R := by linarith
    have hsplit := fracLaplacian1D_eq_inner_add_outer hs₀ hs₁ hr
      hu_cont.aestronglyMeasurable hu_bdd (hu_diff x)
    have hux : u x = 0 := hzero x (by rw [abs_of_pos hx_pos]; linarith)
    have hinner :
        ∫ h in Metric.ball (0 : ℝ) (x - R),
          (2 * u x - u (x + h) - u (x - h)) / |h| ^ (1 + 2 * s) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun h hh ↦ ?_
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hh
      have h1 : u (x + h) = 0 := hzero (x + h) (by
        rw [abs_of_pos (by linarith : 0 < x + h)]; linarith)
      have h2 : u (x - h) = 0 := hzero (x - h) (by
        rw [abs_of_pos (by linarith : 0 < x - h)]; linarith)
      rw [hux, h1, h2]
      ring
    have hsub : Icc (-R) R ⊆ (Metric.ball x (x - R))ᶜ := fun y hy ↦ by
      rw [Set.mem_compl_iff, Metric.mem_ball, Real.dist_eq, not_lt]
      rw [abs_of_neg (by linarith [hy.2] : y - x < 0)]
      linarith [hy.2]
    have hcompl_zero : ∀ y ∈ (Metric.ball x (x - R))ᶜ \ Icc (-R) R,
        (u x - u y) / |x - y| ^ (1 + 2 * s) = 0 := fun y hy ↦ by
      have hy_out : R ≤ |y| := by
        have hnot := hy.2
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · exact h2.le.trans (le_abs_self y)
      rw [hux, hzero y hy_out]
      ring
    have houter :
        (∫ y in (Metric.ball x (x - R))ᶜ, (u x - u y) / |x - y| ^ (1 + 2 * s)) =
          -(∫ y in Icc (-R) R, u y / |x - y| ^ (1 + 2 * s)) := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          isOpen_ball.isClosed_compl.measurableSet hsub hcompl_zero, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      rw [hux]
      ring
    rw [hsplit, hinner, mul_zero, zero_add, houter, abs_of_pos hx_pos]
    have hpull :
        x ^ (1 + 2 * s) * ∫ y in Icc (-R) R, u y / |x - y| ^ (1 + 2 * s) =
          ∫ y in Icc (-R) R, u y * (x / |x - y|) ^ (1 + 2 * s) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      rw [Real.div_rpow hx_pos.le (abs_nonneg _)]
      ring
    calc x ^ (1 + 2 * s) * (fracLaplacianConst1D s *
            -(∫ y in Icc (-R) R, u y / |x - y| ^ (1 + 2 * s)))
        = -fracLaplacianConst1D s *
            (x ^ (1 + 2 * s) * ∫ y in Icc (-R) R, u y / |x - y| ^ (1 + 2 * s)) := by ring
      _ = -fracLaplacianConst1D s *
            ∫ y in Icc (-R) R, u y * (x / |x - y|) ^ (1 + 2 * s) := by rw [hpull]
  have hlim_int :
      Tendsto (fun x : ℝ ↦ ∫ y in Icc (-R) R, u y * (x / |x - y|) ^ (1 + 2 * s))
        atTop (𝓝 (∫ y in Icc (-R) R, u y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M * 2 ^ (1 + 2 * s))
      (Eventually.of_forall fun x ↦ ?_) ?_
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
    · have hm_den : Measurable (fun y : ℝ ↦ (x / |x - y|) ^ (1 + 2 * s)) :=
        (measurable_const.div
          (continuous_abs.comp (continuous_const.sub continuous_id)).measurable).pow_const _
      exact (hu_cont.measurable.mul hm_den).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (2 * R)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hx_pos : 0 < x := by linarith
      have hxy_pos : 0 < x - y := by linarith [hy.2]
      have hxy_ge : x / 2 ≤ |x - y| := by
        rw [abs_of_pos hxy_pos]
        linarith [hy.2]
      have hrat_le : x / |x - y| ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hpow_le : (x / |x - y|) ^ (1 + 2 * s) ≤ 2 ^ (1 + 2 * s) :=
        Real.rpow_le_rpow (div_nonneg hx_pos.le (abs_nonneg _)) hrat_le (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg
        (div_nonneg hx_pos.le (abs_nonneg _)) _)]
      exact mul_le_mul (hu_bdd y) hpow_le
        (Real.rpow_nonneg (div_nonneg hx_pos.le (abs_nonneg _)) _) hM_nn
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
      have hrat : Tendsto (fun x : ℝ ↦ x / |x - y|) atTop (𝓝 1) := by
        have h1 : Tendsto (fun x : ℝ ↦ (1 - y / x)⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).inv₀
            (by norm_num)
        rw [sub_zero, inv_one] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (max |y| 0)] with x hx
        have hx_pos : 0 < x := lt_of_le_of_lt (le_max_right _ _) hx
        have hxy_pos : 0 < x - y := by
          linarith [(abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hx)).2]
        rw [abs_of_pos hxy_pos]
        field_simp [hx_pos.ne', hxy_pos.ne']
      have hpow : Tendsto (fun x : ℝ ↦ (x / |x - y|) ^ (1 + 2 * s)) atTop
          (𝓝 ((1 : ℝ) ^ (1 + 2 * s))) :=
        hrat.rpow tendsto_const_nhds (Or.inl one_ne_zero)
      rw [Real.one_rpow] at hpow
      simpa using tendsto_const_nhds.mul hpow
  have hint_eq : ∫ y in Icc (-R) R, u y = ∫ y : ℝ, u y := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    apply hzero y
    rcases hy with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · exact h2.le.trans (le_abs_self y)
  rw [hint_eq] at hlim_int
  exact (hlim_int.const_mul (-fracLaplacianConst1D s)).congr' (heq.mono fun _ h ↦ h.symm)

/-- Far-field decay at `-∞` of `(-Δ)^s u` for compactly supported `C^2` functions (`0 < s < 1`):
`|x| ^ (1 + 2 * s) * fracLaplacian1D s u x → -fracLaplacianConst1D s * ∫ y, u y`. -/
theorem tendsto_abs_rpow_mul_fracLaplacian1D_of_hasCompactSupport_atBot
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_supp : HasCompactSupport u)
    (hu_diff : ∀ x, ContDiffAt ℝ 2 u x) :
    Tendsto (fun x : ℝ ↦ |x| ^ (1 + 2 * s) * fracLaplacian1D s u x) atBot
      (𝓝 (-fracLaplacianConst1D s * ∫ y : ℝ, u y)) := by
  let v : ℝ → ℝ := fun y ↦ u (-y)
  have hv_cont : Continuous v := hu_cont.comp continuous_neg
  have hv_supp : HasCompactSupport v := hu_supp.comp_homeomorph (Homeomorph.neg ℝ)
  have hv_diff : ∀ x, ContDiffAt ℝ 2 v x := fun x ↦
    (hu_diff (-x)).comp x contDiffAt_id.neg
  have htop := tendsto_abs_rpow_mul_fracLaplacian1D_of_hasCompactSupport_atTop hs₀ hs₁
    hv_cont hv_supp hv_diff
  have hint_v : ∫ y : ℝ, v y = ∫ y : ℝ, u y := integral_neg_eq_self u volume
  rw [hint_v] at htop
  have hcomp := htop.comp tendsto_neg_atBot_atTop
  refine hcomp.congr fun x ↦ ?_
  have hfl : fracLaplacian1D s v (-x) = fracLaplacian1D s u x := by
    rw [fracLaplacian1D_def, fracLaplacian1D_def]
    congr 1
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only [v]
    rw [neg_neg, show -(-x + h) = x - h by ring, show -(-x - h) = x + h by ring]
    ring
  dsimp only [Function.comp_apply]
  rw [abs_neg, hfl]

/-- Vanishing of the `|x| ^ (2 * s)` rescaling at `+∞` for compactly supported `C^2` functions
(`0 < s < 1`), reconciling the `|x|^{-2s}` and `|x|^{-(1 + 2s)}` decay rates. -/
theorem tendsto_abs_rpow_two_mul_fracLaplacian1D_of_hasCompactSupport_atTop
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_supp : HasCompactSupport u)
    (hu_diff : ∀ x, ContDiffAt ℝ 2 u x) :
    Tendsto (fun x : ℝ ↦ |x| ^ (2 * s) * fracLaplacian1D s u x) atTop (𝓝 0) := by
  have h1 := tendsto_abs_rpow_mul_fracLaplacian1D_of_hasCompactSupport_atTop hs₀ hs₁
    hu_cont hu_supp hu_diff
  have hinv : Tendsto (fun x : ℝ ↦ |x|⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop
  have hmul : Tendsto (fun x : ℝ ↦ |x|⁻¹ * (|x| ^ (1 + 2 * s) * fracLaplacian1D s u x))
      atTop (𝓝 (0 * (-fracLaplacianConst1D s * ∫ y : ℝ, u y))) :=
    hinv.mul h1
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have habs_pos : 0 < |x| := by rw [abs_of_pos (by linarith)]; linarith
  rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add habs_pos,
    show (-1 : ℝ) + (1 + 2 * s) = 2 * s by ring]

/-- A real-analytic function on `ℝ` with compact support vanishes identically (lines 157, 168). -/
theorem eq_zero_of_analyticOnNhd_of_hasCompactSupport {u : ℝ → ℝ}
    (hu_an : AnalyticOnNhd ℝ u univ) (hu_supp : HasCompactSupport u) : u = 0 := by
  obtain ⟨R, _, hzero⟩ := exists_radius_tsupport_subset_ball hu_supp
  ext x
  refine hu_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ (R + 1))
    ?_ (mem_univ x)
  filter_upwards [Ioi_mem_nhds (by linarith : R < R + 1)] with y hy
  exact hzero y (by rw [abs_of_pos (by linarith [mem_Ioi.mp hy])]; linarith [mem_Ioi.mp hy])

/-- Refutation of line 163's near-origin asymptotic `(-Δ)^s u(x) ~ |x|^{2 - 2s}`: there exists a
smooth compactly supported bump `u : ℝ → ℝ` (`0 ≤ u ≤ 1`, `u 0 = 1`) such that for every
`0 < s < 1`, `0 < fracLaplacian1D s u 0` (so `|fracLaplacian1D s u x| ≤ C * |x|^{2 - 2s}` fails
on every neighborhood of `0`, even though `abs_integral_ball_secondDiff_le` bounds the inner ball
by `O(r^{2 - 2s})`). -/
theorem exists_smooth_compactSupport_pos_fracLaplacian1D_zero :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      ∀ s : ℝ, 0 < s → s < 1 → 0 < fracLaplacian1D s u 0 ∧
        ¬ ∃ C : ℝ, ∀ᶠ x in 𝓝 0, |fracLaplacian1D s u x| ≤ C * |x| ^ (2 - 2 * s) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun s hs₀ hs₁ ↦ ?_⟩
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have hb_bdd : ∀ y : ℝ, |b y| ≤ 1 := fun y ↦ by rw [abs_of_nonneg b.nonneg]; exact b.le_one
  have hb_cd : ContDiffAt ℝ 2 (b : ℝ → ℝ) 0 := (b.contDiff (n := 2)).contDiffAt
  let F : ℝ → ℝ := fun h ↦ (2 * b 0 - b (0 + h) - b (0 - h)) / |h| ^ (1 + 2 * s)
  have hF_int : Integrable F := integrable_fracLaplacian1D_integrand hs₀ hs₁
    (b.contDiff (n := 0)).continuous.aestronglyMeasurable hb_bdd
    (exists_second_diff_bound_of_contDiffAt_real hb_cd)
  have hF_nn : ∀ h : ℝ, 0 ≤ F h := fun h ↦
    div_nonneg (by linarith [hb0, b.le_one (x := 0 + h), b.le_one (x := 0 - h)])
      (Real.rpow_nonneg (abs_nonneg h) _)
  have hF_Ici : ∫ h in Ici (2 : ℝ), F h = 2 * (2 ^ (-2 * s) / (2 * s)) := by
    have hcongr : ∫ h in Ici (2 : ℝ), F h =
        ∫ h in Ici (2 : ℝ), (2 : ℝ) * (h - 0) ^ (-(1 + 2 * s)) := by
      refine setIntegral_congr_fun measurableSet_Ici fun h hh ↦ ?_
      have hh2 : (2 : ℝ) ≤ h := mem_Ici.mp hh
      have hh_pos : 0 < h := by linarith
      have hb_pos : b (0 + h) = 0 := b.zero_of_le_dist (by
        simpa [Real.dist_eq, abs_of_pos hh_pos] using hh2)
      have hb_neg : b (0 - h) = 0 := b.zero_of_le_dist (by
        simpa [Real.dist_eq, abs_of_pos hh_pos] using hh2)
      dsimp only [F]
      rw [hb0, hb_pos, hb_neg, mul_one, sub_zero, sub_zero, abs_of_pos hh_pos, sub_zero,
        div_eq_mul_inv, ← Real.rpow_neg hh_pos.le]
    rw [hcongr, integral_const_mul, integral_Ici_sub_rpow hs₀ zero_lt_two, sub_zero]
  have hle_tot : ∫ h in Ici (2 : ℝ), F h ≤ ∫ h : ℝ, F h :=
    setIntegral_le_integral hF_int (ae_of_all volume hF_nn)
  have hpos_int : 0 < ∫ h : ℝ, F h := by
    have hpos_Ici : 0 < ∫ h in Ici (2 : ℝ), F h := by
      rw [hF_Ici]
      have h2p : 0 < (2 : ℝ) ^ (-2 * s) := Real.rpow_pos_of_pos zero_lt_two _
      positivity
    exact hpos_Ici.trans_le hle_tot
  have hc_pos : 0 < fracLaplacianConst1D s := fracLaplacianConst1D_pos hs₀ hs₁
  have hpos : 0 < fracLaplacian1D s b 0 := by
    rw [fracLaplacian1D_def]
    exact mul_pos (by positivity) hpos_int
  refine ⟨hpos, ?_⟩
  rintro ⟨C, hC⟩
  have h0 := hC.self_of_nhds
  have hne : (2 - 2 * s : ℝ) ≠ 0 := by linarith
  rw [abs_zero, Real.zero_rpow hne, mul_zero] at h0
  linarith [le_abs_self (fracLaplacian1D s b 0)]

end CompactSupportDecay

section DerivativeLinearization

/-- Differentiation under the singular integral of `fracLaplacian1D s` for bounded `C^3`
functions with bounded first derivative (`0 < s < 1`). -/
theorem hasDerivAt_fracLaplacian1D {s M₀ M₁ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {u : ℝ → ℝ} (hu_cd : ContDiff ℝ 3 u)
    (hu_bdd : ∀ y, |u y| ≤ M₀) (hu'_bdd : ∀ y, |deriv u y| ≤ M₁) (x₀ : ℝ) :
    HasDerivAt (fracLaplacian1D s u) (fracLaplacian1D s (deriv u) x₀) x₀ := by
  have hu_diff : Differentiable ℝ u := hu_cd.differentiable (by norm_num)
  have hu3 : ContDiff ℝ ((2 : ℕ) + 1) u := hu_cd
  have hu'_cd : ContDiff ℝ 2 (deriv u) := (contDiff_succ_iff_deriv.mp hu3).2.2
  have hu'_diff : Differentiable ℝ (deriv u) := hu'_cd.differentiable (by norm_num)
  have hu2 : ContDiff ℝ ((1 : ℕ) + 1) (deriv u) := hu'_cd
  have hu''_cd : ContDiff ℝ 1 (deriv (deriv u)) := (contDiff_succ_iff_deriv.mp hu2).2.2
  have hu''_diff : Differentiable ℝ (deriv (deriv u)) := hu''_cd.differentiable (by norm_num)
  have hu1 : ContDiff ℝ ((0 : ℕ) + 1) (deriv (deriv u)) := hu''_cd
  have hu'''_cont : Continuous (deriv (deriv (deriv u))) :=
    contDiff_zero.mp (contDiff_succ_iff_deriv.mp hu1).2.2
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (x₀ - 2) (x₀ + 2)) hu'''_cont.continuousOn
  set K₃ : ℝ := max K 0
  have hK₃_nn : 0 ≤ K₃ := le_max_right _ _
  have hK₃_bdd : ∀ z ∈ Icc (x₀ - 2) (x₀ + 2), |deriv (deriv (deriv u)) z| ≤ K₃ := fun z hz ↦
    (Real.norm_eq_abs _ ▸ hK z hz).trans (le_max_left _ _)
  have hM₁ : 0 ≤ M₁ := (abs_nonneg (deriv u 0)).trans (hu'_bdd 0)
  let F : ℝ → ℝ → ℝ := fun x h ↦ (2 * u x - u (x + h) - u (x - h)) / |h| ^ (1 + 2 * s)
  let F' : ℝ → ℝ → ℝ := fun x h ↦
    (2 * deriv u x - deriv u (x + h) - deriv u (x - h)) / |h| ^ (1 + 2 * s)
  let bound : ℝ → ℝ := fun h ↦
    if |h| < 1 then 2 * K₃ * |h| ^ (1 - 2 * s) else 4 * M₁ * |h| ^ (-(1 + 2 * s))
  have hbound_meas : Measurable bound := by
    refine Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) ?_ ?_
    · exact measurable_const.mul (continuous_abs.measurable.pow_const _)
    · exact measurable_const.mul (continuous_abs.measurable.pow_const _)
  have hnear : IntegrableOn bound (Metric.ball (0 : ℝ) 1) volume := by
    have hdom : IntegrableOn (fun h : ℝ ↦ (2 * K₃) * ‖h‖ ^ (1 - 2 * s))
        (Metric.ball (0 : ℝ) 1) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (E := ℝ) (mu := volume)
        (by rw [Module.finrank_self ℝ, Nat.cast_one]; linarith)).const_mul _
    refine hdom.congr_fun (fun h hh ↦ ?_) isOpen_ball.measurableSet
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    dsimp only [bound]
    rw [Real.norm_eq_abs]
    split_ifs
    rfl
  have hfar : IntegrableOn bound (Metric.ball (0 : ℝ) 1)ᶜ volume := by
    have hcb : IntegrableOn (fun h : ℝ ↦ ‖h‖ ^ (-(1 + 2 * s)))
        (Metric.closedBall (0 : ℝ) (1 / 2))ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := ℝ) (mu := volume)
        (s := -(1 + 2 * s)) (R := 1 / 2) (by norm_num)).mpr
        (by rw [Module.finrank_self ℝ, Nat.cast_one]; linarith)
    have hsub : (Metric.ball (0 : ℝ) 1)ᶜ ⊆ (Metric.closedBall (0 : ℝ) (1 / 2))ᶜ := by
      intro h hh
      simp only [Set.mem_compl_iff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
        not_lt, not_le] at hh ⊢
      linarith
    have hdom : IntegrableOn (fun h : ℝ ↦ (4 * M₁) * ‖h‖ ^ (-(1 + 2 * s)))
        (Metric.ball (0 : ℝ) 1)ᶜ volume :=
      (hcb.mono_set hsub).const_mul _
    refine hdom.congr_fun (fun h hh ↦ ?_) isOpen_ball.isClosed_compl.measurableSet
    rw [Set.mem_compl_iff, Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    dsimp only [bound]
    rw [Real.norm_eq_abs]
    split_ifs
    rfl
  have hbound_int : Integrable bound volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) 1)]
    exact hnear.union hfar
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x ↦ by
      have hm1 : Measurable (fun h : ℝ ↦ 2 * u x - u (x + h) - u (x - h)) :=
        Continuous.sub
          (continuous_const.sub (hu_cd.continuous.comp (continuous_const.add continuous_id)))
          (hu_cd.continuous.comp (continuous_const.sub continuous_id)) |>.measurable
      have hm2 : Measurable (fun h : ℝ ↦ (|h| ^ (1 + 2 * s))⁻¹) :=
        (continuous_abs.measurable.pow_const _).inv
      exact (hm1.mul hm2).aestronglyMeasurable.congr (.of_forall fun h ↦ (div_eq_mul_inv _ _).symm)
  have hF_int : Integrable (F x₀) volume :=
    integrable_fracLaplacian1D_integrand hs₀ hs₁ hu_cd.continuous.aestronglyMeasurable hu_bdd
      (exists_second_diff_bound_of_contDiffAt_real (hu_cd.of_le (by norm_num)).contDiffAt)
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume := by
    have hm1 : Measurable (fun h : ℝ ↦ 2 * deriv u x₀ - deriv u (x₀ + h) - deriv u (x₀ - h)) :=
      Continuous.sub
        (continuous_const.sub (hu'_cd.continuous.comp (continuous_const.add continuous_id)))
        (hu'_cd.continuous.comp (continuous_const.sub continuous_id)) |>.measurable
    have hm2 : Measurable (fun h : ℝ ↦ (|h| ^ (1 + 2 * s))⁻¹) :=
      (continuous_abs.measurable.pow_const _).inv
    exact (hm1.mul hm2).aestronglyMeasurable.congr (.of_forall fun h ↦ (div_eq_mul_inv _ _).symm)
  have h_bound : ∀ᵐ h ∂volume, ∀ x ∈ Metric.closedBall x₀ 1, ‖F' x h‖ ≤ bound h := by
    refine .of_forall fun h x hx ↦ ?_
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    have hx_abs := abs_le.mp hx
    have hx_le : x₀ - 1 ≤ x ∧ x ≤ x₀ + 1 := ⟨by linarith [hx_abs.1], by linarith [hx_abs.2]⟩
    dsimp only [bound]
    split_ifs with hh
    · by_cases h0 : h = 0
      · subst h0
        simp only [F', add_zero, sub_zero, abs_zero, Real.zero_rpow (by linarith : 1 + 2 * s ≠ 0),
          div_zero, norm_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
      · have habs_pos : 0 < |h| := abs_pos.mpr h0
        have hsec := second_diff_le_of_bdd_deriv hK₃_nn
          (fun z _ ↦ (hu'_diff z).hasDerivAt) (fun z _ ↦ (hu''_diff z).hasDerivAt)
          hK₃_bdd (x := x) (h := h) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        dsimp only [F']
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg habs_pos.le _),
          show 2 * deriv u x - deriv u (x + h) - deriv u (x - h) =
            -(deriv u (x + h) + deriv u (x - h) - 2 * deriv u x) by ring, abs_neg]
        calc |deriv u (x + h) + deriv u (x - h) - 2 * deriv u x| / |h| ^ (1 + 2 * s)
            ≤ (2 * K₃ * h ^ 2) / |h| ^ (1 + 2 * s) :=
              div_le_div_of_nonneg_right hsec (Real.rpow_nonneg habs_pos.le _)
          _ = 2 * K₃ * (|h| ^ (2 : ℝ) / |h| ^ (1 + 2 * s)) := by rw [Real.rpow_two, sq_abs]; ring
          _ = 2 * K₃ * |h| ^ (1 - 2 * s) := by rw [← Real.rpow_sub habs_pos]; congr 2; ring
    · have habs_ge : 1 ≤ |h| := not_lt.mp hh
      have habs_pos : 0 < |h| := lt_of_lt_of_le zero_lt_one habs_ge
      have hnum : |2 * deriv u x - deriv u (x + h) - deriv u (x - h)| ≤ 4 * M₁ := by
        have h1 := abs_sub (2 * deriv u x - deriv u (x + h)) (deriv u (x - h))
        have h2 := abs_sub (2 * deriv u x) (deriv u (x + h))
        have h3 : |2 * deriv u x| = 2 * |deriv u x| := by
          rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        linarith [hu'_bdd x, hu'_bdd (x + h), hu'_bdd (x - h)]
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg habs_pos.le _),
        div_eq_mul_inv, ← Real.rpow_neg habs_pos.le]
      exact mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg habs_pos.le _)
  have h_diff : ∀ᵐ h ∂volume, ∀ x ∈ Metric.closedBall x₀ 1, HasDerivAt (F · h) (F' x h) x := by
    have hnz : ∀ᵐ h : ℝ ∂volume, h ≠ 0 := by rw [ae_iff]; simp
    refine hnz.mono fun h _ x _ ↦ ?_
    have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * u y) (2 * deriv u x) x :=
      (hu_diff x).hasDerivAt.const_mul 2
    have hd2 : HasDerivAt (fun y : ℝ ↦ u (y + h)) (deriv u (x + h)) x := by
      simpa [Function.comp_def] using
        (hu_diff (x + h)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const h)
    have hd3 : HasDerivAt (fun y : ℝ ↦ u (y - h)) (deriv u (x - h)) x := by
      simpa [Function.comp_def] using
        (hu_diff (x - h)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const h)
    exact ((hd1.sub hd2).sub hd3).div_const (|h| ^ (1 + 2 * s))
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds x₀ zero_lt_one) hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  have hscaled := hint_deriv.const_mul (fracLaplacianConst1D s / 2)
  have hscaled' : HasDerivAt (fun y : ℝ ↦ (fracLaplacianConst1D s / 2) * ∫ h, F y h)
      (fracLaplacian1D s (deriv u) x₀) x₀ := by
    rw [fracLaplacian1D_def]
    exact hscaled
  rw [funext (fracLaplacian1D_def s u)]
  exact hscaled'

/-- Derivative linearization of the fractional Allen–Cahn equation `(-Δ)^s u + W'(u) = 0`:
for bounded `C^3` solutions with bounded derivative (`0 < s < 1`) and `W ∈ C^2`,
`(-Δ)^s (u') + W''(u) u' = 0` everywhere on `ℝ`. -/
theorem allen_cahn_deriv_linearization {s M₀ M₁ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {W u : ℝ → ℝ} (hW : ContDiff ℝ 2 W) (hu_cd : ContDiff ℝ 3 u)
    (hu_bdd : ∀ y, |u y| ≤ M₀) (hu'_bdd : ∀ y, |deriv u y| ≤ M₁)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0) (x : ℝ) :
    fracLaplacian1D s (deriv u) x + deriv (deriv W) (u x) * deriv u x = 0 := by
  have h1 := hasDerivAt_fracLaplacian1D hs₀ hs₁ hu_cd hu_bdd hu'_bdd x
  have hW2 : ContDiff ℝ ((1 : ℕ) + 1) W := hW
  have hW'_diff : Differentiable ℝ (deriv W) :=
    (contDiff_succ_iff_deriv.mp hW2).2.2.differentiable (by norm_num)
  have hu_diff : Differentiable ℝ u := hu_cd.differentiable (by norm_num)
  have h2 : HasDerivAt (fun y ↦ deriv W (u y)) (deriv (deriv W) (u x) * deriv u x) x :=
    (hW'_diff (u x)).hasDerivAt.comp x (hu_diff x).hasDerivAt
  have hsum := h1.add h2
  have hzero : HasDerivAt (fun y ↦ fracLaplacian1D s u y + deriv W (u y)) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (.of_forall hu_eq)
  exact hsum.unique hzero

end DerivativeLinearization

section NonCompactNonSchwartzObstructions

private lemma not_tendsto_rpow_mul_one_sub_zero_of_allen_cahn
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {W u : ℝ → ℝ} (hW : ContDiff ℝ 3 W)
    (hW0 : deriv W 0 = 0) (hW0'' : 0 < deriv (deriv W) 0)
    (hW1 : deriv W 1 = 0) (hW1'' : 0 < deriv (deriv W) 1)
    (hu_range : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hu_diff : ∀ x, ContDiffAt ℝ 2 u x)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) (hu_top : Tendsto u atTop (𝓝 1))
    (hlim0 : Tendsto (fun x : ℝ ↦ x ^ (2 * s) * (1 - u x)) atTop (𝓝 0)) : False := by
  have htail := tendsto_rpow_mul_one_sub_atTop hs₀ hs₁ hW hW0 hW0'' hW1 hW1''
    hu_range hu_diff hu_eq hu_bot hu_top
  have hzero := tendsto_nhds_unique htail hlim0
  have hc_pos := fracLaplacianConst1D_pos hs₀ hs₁
  have hpos : 0 < fracLaplacianConst1D s / (2 * s * deriv (deriv W) 1) := by positivity
  linarith

/-- No solution `u` of the fractional Allen–Cahn equation with `u(x) → 1` as `x → +∞` can have
compact support. -/
theorem not_hasCompactSupport_of_allen_cahn {u : ℝ → ℝ}
    (hu_top : Tendsto u atTop (𝓝 1)) : ¬ HasCompactSupport u := by
  intro hu_supp
  obtain ⟨R, _, hzero⟩ := exists_radius_tsupport_subset_ball hu_supp
  have hbot0 : Tendsto u atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R] with x hx
    exact (hzero x (hx.trans (le_abs_self x))).symm
  have h10 := tendsto_nhds_unique hu_top hbot0
  norm_num at h10

/-- The Heaviside defect `x ↦ u x - heavisideStep x` of a fractional Allen–Cahn kink (`0 < s < 1`)
cannot have compact support. -/
theorem not_hasCompactSupport_sub_heaviside_of_allen_cahn
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {W u : ℝ → ℝ} (hW : ContDiff ℝ 3 W)
    (hW0 : deriv W 0 = 0) (hW0'' : 0 < deriv (deriv W) 0)
    (hW1 : deriv W 1 = 0) (hW1'' : 0 < deriv (deriv W) 1)
    (hu_range : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hu_diff : ∀ x, ContDiffAt ℝ 2 u x)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) (hu_top : Tendsto u atTop (𝓝 1)) :
    ¬ HasCompactSupport (fun x ↦ u x - heavisideStep x) := by
  intro hsupp
  obtain ⟨R, _, hzero⟩ := exists_radius_tsupport_subset_ball hsupp
  have hlim0 : Tendsto (fun x : ℝ ↦ x ^ (2 * s) * (1 - u x)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max R 0)] with x hx
    have hsub : u x - heavisideStep x = 0 :=
      hzero x ((le_max_left R 0 |>.trans hx).trans (le_abs_self x))
    rw [heavisideStep_of_nonneg (le_max_right R 0 |>.trans hx)] at hsub
    have hu1 : 1 - u x = 0 := by linarith
    simp [hu1]
  exact not_tendsto_rpow_mul_one_sub_zero_of_allen_cahn hs₀ hs₁ hW hW0 hW0'' hW1 hW1''
    hu_range hu_diff hu_eq hu_bot hu_top hlim0

/-- The right-tail defect `x ↦ 1 - u x` of a fractional Allen–Cahn kink (`0 < s < 1`) cannot agree
eventually at `+∞` with any Schwartz function `f : 𝓢(ℝ, ℝ)`. -/
theorem not_exists_schwartzMap_eventuallyEq_one_sub_of_allen_cahn
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {W u : ℝ → ℝ} (hW : ContDiff ℝ 3 W)
    (hW0 : deriv W 0 = 0) (hW0'' : 0 < deriv (deriv W) 0)
    (hW1 : deriv W 1 = 0) (hW1'' : 0 < deriv (deriv W) 1)
    (hu_range : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hu_diff : ∀ x, ContDiffAt ℝ 2 u x)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) (hu_top : Tendsto u atTop (𝓝 1)) :
    ¬ ∃ f : 𝓢(ℝ, ℝ), (fun x ↦ 1 - u x) =ᶠ[atTop] f := by
  rintro ⟨f, hf⟩
  obtain ⟨C, _, hC⟩ := f.decay 3 0
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hC
  have hlim_f : Tendsto (fun x : ℝ ↦ x ^ (2 * s) * f x) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun x : ℝ ↦ C * x⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul C
    refine squeeze_zero_norm' ?_ ht0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hpow : x ^ (2 * s) ≤ x ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    calc x ^ (2 * s) * |f x| ≤ x ^ (2 : ℝ) * |f x| := mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
      _ = x⁻¹ * (|x| ^ 3 * |f x|) := by
          rw [Real.rpow_two, abs_of_pos hx_pos]
          field_simp [hx_pos.ne']
      _ ≤ x⁻¹ * C := mul_le_mul_of_nonneg_left (hC x) (inv_nonneg.mpr hx_pos.le)
      _ = C * x⁻¹ := mul_comm _ _
  have hlim0 : Tendsto (fun x : ℝ ↦ x ^ (2 * s) * (1 - u x)) atTop (𝓝 0) :=
    hlim_f.congr' (hf.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  exact not_tendsto_rpow_mul_one_sub_zero_of_allen_cahn hs₀ hs₁ hW hW0 hW0'' hW1 hW1''
    hu_range hu_diff hu_eq hu_bot hu_top hlim0

/-- The Heaviside defect `x ↦ u x - heavisideStep x` of a fractional Allen–Cahn kink (`0 < s < 1`)
cannot agree eventually at `+∞` with any Schwartz function `f : 𝓢(ℝ, ℝ)`. -/
theorem not_exists_schwartzMap_sub_heaviside_of_allen_cahn
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {W u : ℝ → ℝ} (hW : ContDiff ℝ 3 W)
    (hW0 : deriv W 0 = 0) (hW0'' : 0 < deriv (deriv W) 0)
    (hW1 : deriv W 1 = 0) (hW1'' : 0 < deriv (deriv W) 1)
    (hu_range : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hu_diff : ∀ x, ContDiffAt ℝ 2 u x)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) (hu_top : Tendsto u atTop (𝓝 1)) :
    ¬ ∃ f : 𝓢(ℝ, ℝ), (fun x ↦ u x - heavisideStep x) =ᶠ[atTop] f := by
  rintro ⟨f, hf⟩
  refine not_exists_schwartzMap_eventuallyEq_one_sub_of_allen_cahn hs₀ hs₁ hW
    hW0 hW0'' hW1 hW1'' hu_range hu_diff hu_eq hu_bot hu_top ⟨-f, ?_⟩
  filter_upwards [hf, eventually_ge_atTop (0 : ℝ)] with x hx h0
  rw [neg_apply, ← hx, heavisideStep_of_nonneg h0]
  ring

/-- Non-exponential decay at `+∞`: for every `c > 0`, `exp (c * x) * (1 - u x) → +∞` as
`x → +∞` for any fractional Allen–Cahn kink (`0 < s < 1`). -/
theorem tendsto_exp_mul_one_sub_atTop_of_allen_cahn
    {s c : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hc : 0 < c) {W u : ℝ → ℝ}
    (hW : ContDiff ℝ 3 W)
    (hW0 : deriv W 0 = 0) (hW0'' : 0 < deriv (deriv W) 0)
    (hW1 : deriv W 1 = 0) (hW1'' : 0 < deriv (deriv W) 1)
    (hu_range : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hu_diff : ∀ x, ContDiffAt ℝ 2 u x)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) (hu_top : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ Real.exp (c * x) * (1 - u x)) atTop atTop := by
  have htail := tendsto_rpow_mul_one_sub_atTop hs₀ hs₁ hW hW0 hW0'' hW1 hW1''
    hu_range hu_diff hu_eq hu_bot hu_top
  have hc_pos := fracLaplacianConst1D_pos hs₀ hs₁
  have hκ_pos : 0 < fracLaplacianConst1D s / (2 * s * deriv (deriv W) 1) := by positivity
  have hprod := Filter.Tendsto.atTop_mul_pos hκ_pos
    (tendsto_exp_mul_div_rpow_atTop (2 * s) c hc) htail
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpow_ne : x ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  field_simp [hpow_ne]

end NonCompactNonSchwartzObstructions

end Papers.arxiv_2205_04084
