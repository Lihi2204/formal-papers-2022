/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.HolderSpaces
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Boundary-Distance Integrals, Hardy–Littlewood Gradient-to-Hölder Bounds, and Embeddings

This module proves three quantitative analytical ingredients on the unit ball $B$ and closed unit
ball $\overline{B}$ in $\mathbb{R}^N$:

1. **Weighted vertical integral estimate**: for $\kappa > 0$ and $x = (x', x_N) \in B$,
   $|x_N| \int_0^{|x_N|} (1 - |x'|^2 - t^2)^{-(1+\kappa)}\,dt \le (2^\kappa / \kappa)
   (1 - |x|^2)^{-\kappa}$.
2. **Gradient-growth to Hölder regularity (Hardy–Littlewood / Alimov)**: if $v \in C^1(B)$
   satisfies $\|\nabla v(x)\| \le M (1 - \|x\|^2)^{-1+\alpha}$ on $B$ ($\alpha \in (0, 1)$), then
   $v$ is $\alpha$-Hölder on $B$ with constant $(2/\alpha + 4) M$, extends via `closedBallExt` to
   $C^\alpha(\overline{B})$, and satisfies $[v]_{\alpha,\overline{B}} \le (2/\alpha + 4) M$ when
   $v \in C(\overline{B})$.
3. **Continuous embedding of real-order Hölder spaces**: for $0 \le s_1 \le s_2$,
   $C^{s_2}(\overline{B}) \hookrightarrow C^{s_1}(\overline{B})$ with norm bound
   $|u|_{s_1,\overline{B}} \le C(N, s_1, s_2)\, |u|_{s_2,\overline{B}}$.

## Main declarations

* `Papers.arxiv_2212_00413.weighted_lastCoord_integral_le`,
  `Papers.arxiv_2212_00413.weighted_lastCoord_integral_div_le`,
  `Papers.arxiv_2212_00413.exists_weighted_lastCoord_integral_le`.
* `Papers.arxiv_2212_00413.holderOnWith_ball_of_fderiv_growth`,
  `Papers.arxiv_2212_00413.memCkHolderClosedBall_closedBallExt_of_fderiv_growth`,
  `Papers.arxiv_2212_00413.holderSeminorm_closedBall_le_of_fderiv_growth`,
  `Papers.arxiv_2212_00413.exists_holderSeminorm_closedBall_le_of_fderiv_growth`.
* `Papers.arxiv_2212_00413.memCkHolderClosedBall_mono`,
  `Papers.arxiv_2212_00413.exists_ckHolderNorm_le_of_le`,
  `Papers.arxiv_2212_00413.memRealHolderClosedBall_mono`,
  `Papers.arxiv_2212_00413.exists_realHolderNorm_le_of_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Section 3
 (lines 953–976) and
(lines 981–1035), plus closed-ball Hölder embeddings used across Sections 3 and 4.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter Metric Set Topology
open scoped ContDiff Interval NNReal

variable {N : ℕ}

/-! ### Elementary Real-Power Helpers -/

private theorem rpow_le_rpow_of_nonpos {u w p : ℝ} (hu : 0 < u) (huw : u ≤ w) (hp : p ≤ 0) :
    w ^ p ≤ u ^ p := by
  have hw : 0 < w := hu.trans_le huw
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos hu (-p))
    (Real.rpow_le_rpow hu.le huw (neg_nonneg.mpr hp))
  rwa [← Real.rpow_neg hw.le, neg_neg, ← Real.rpow_neg hu.le, neg_neg] at hinv

private theorem self_le_rpow_of_le_one {u α : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hα1 : α ≤ 1) :
    u ≤ u ^ α := by
  have hpow : u ^ (1 - α) ≤ 1 :=
    (Real.rpow_le_rpow hu0.le hu1 (sub_nonneg.mpr hα1)).trans_eq (Real.one_rpow _)
  calc u = u ^ (α + (1 - α)) := by rw [add_sub_cancel, Real.rpow_one]
    _ = u ^ α * u ^ (1 - α) := Real.rpow_add hu0 α (1 - α)
    _ ≤ u ^ α * 1 := mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos hu0 α).le
    _ = u ^ α := mul_one _

private theorem rpow_add_le_add_rpow {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) : (a + b) ^ α ≤ a ^ α + b ^ α := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hα0.ne']
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [Real.zero_rpow hα0.ne']
    · have hab : 0 < a + b := add_pos ha_pos hb_pos
      have h1 : a / (a + b) ≤ a ^ α / (a + b) ^ α :=
        (self_le_rpow_of_le_one (div_pos ha_pos hab) (div_le_one_of_le₀ (by linarith) hab.le)
          hα1).trans_eq (Real.div_rpow ha hab.le α)
      have h2 : b / (a + b) ≤ b ^ α / (a + b) ^ α :=
        (self_le_rpow_of_le_one (div_pos hb_pos hab) (div_le_one_of_le₀ (by linarith) hab.le)
          hα1).trans_eq (Real.div_rpow hb hab.le α)
      refine (one_le_div (Real.rpow_pos_of_pos hab α)).mp ?_
      rw [← div_self hab.ne', add_div a b, add_div (a ^ α)]
      exact add_le_add h1 h2

/-! ### Weighted Vertical Integral Estimate -/

/-- **Explicit weighted vertical integral bound**: for $N \ge 1$, $\kappa > 0$, and $x \in B$,
$|x_N| \int_0^{|x_N|} (1 - \|x'\|^2 - t^2)^{-(1+\kappa)}\,dt
\le (2^\kappa / \kappa) / (1 - \|x\|^2)^\kappa$. -/
theorem weighted_lastCoord_integral_le (hN : 1 ≤ N) {κ : ℝ} (hκ : 0 < κ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    |lastCoord hN x| *
        (∫ t in (0 : ℝ)..|lastCoord hN x|,
          (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-(1 + κ))) ≤
      (2 ^ κ / κ) / (1 - ‖x‖ ^ 2) ^ κ := by
  have hx_sq : ‖x‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg x)).mpr (mem_ball_zero_iff.mp hx)
  have h1mx : 0 < 1 - ‖x‖ ^ 2 := sub_pos.mpr hx_sq
  set b : ℝ := |lastCoord hN x|
  have hb0 : 0 ≤ b := abs_nonneg _
  have hsplit : 1 - ‖x‖ ^ 2 = 1 - ‖equatorialProj x‖ ^ 2 - b ^ 2 := by
    rw [norm_sq_eq_equatorialProj_add_lastCoord hN x, ← sq_abs (lastCoord hN x)]; ring
  have hA2_pos : 0 < 1 - ‖equatorialProj x‖ ^ 2 := by nlinarith [h1mx, hsplit, sq_nonneg b]
  set A : ℝ := Real.sqrt (1 - ‖equatorialProj x‖ ^ 2)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr hA2_pos
  have hA_sq : A ^ 2 = 1 - ‖equatorialProj x‖ ^ 2 := Real.sq_sqrt hA2_pos.le
  have hb_lt_A : b < A := (sq_lt_sq₀ hb0 hA_pos.le).mp (by linarith [h1mx, hsplit, hA_sq])
  have hAb_pos : 0 < A - b := sub_pos.mpr hb_lt_A
  have hpt_pos : ∀ t ∈ Set.Icc (0 : ℝ) b, 0 < A - t ∧ 0 < 1 - ‖equatorialProj x‖ ^ 2 - t ^ 2 :=
    fun t ht ↦ by
      have hAt : 0 < A - t := by linarith [ht.2, hb_lt_A]
      exact ⟨hAt, by rw [← hA_sq]; nlinarith [ht.1, hA_pos, hAt]⟩
  have hpt_le : ∀ t ∈ Set.Icc (0 : ℝ) b, (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-(1 + κ)) ≤
      A ^ (-(1 + κ)) * (A - t) ^ (-(1 + κ)) := fun t ht ↦ by
    have hAt : 0 < A - t := (hpt_pos t ht).1
    have hprod_le : A * (A - t) ≤ 1 - ‖equatorialProj x‖ ^ 2 - t ^ 2 := by
      rw [← hA_sq]; nlinarith [ht.1, hAt]
    exact (rpow_le_rpow_of_nonpos (mul_pos hA_pos hAt) hprod_le (by linarith)).trans_eq
      (Real.mul_rpow hA_pos.le hAt.le)
  have hcont_lhs : ContinuousOn
      (fun t : ℝ ↦ (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-(1 + κ))) (Set.Icc 0 b) :=
    (continuousOn_const.sub (continuous_id.pow 2).continuousOn).rpow_const
      fun t ht ↦ Or.inl (hpt_pos t ht).2.ne'
  have hcont_rhs : ContinuousOn (fun t : ℝ ↦ (A - t) ^ (-(1 + κ))) (Set.Icc 0 b) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦ Or.inl (hpt_pos t ht).1.ne'
  have hint_mono : ∫ t in (0 : ℝ)..b, (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-(1 + κ)) ≤
      A ^ (-(1 + κ)) * ∫ t in (0 : ℝ)..b, (A - t) ^ (-(1 + κ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hb0 (hcont_lhs.intervalIntegrable_of_Icc hb0)
      ((continuousOn_const.mul hcont_rhs).intervalIntegrable_of_Icc hb0) hpt_le
  have hftc : ∫ t in (0 : ℝ)..b, (A - t) ^ (-(1 + κ)) = ((A - b) ^ (-κ) - A ^ (-κ)) / κ := by
    let F : ℝ → ℝ := fun t ↦ (A - t) ^ (-κ) / κ
    have hF_cont : ContinuousOn F (Set.Icc 0 b) :=
      ((continuousOn_const.sub continuousOn_id).rpow_const
        fun t ht ↦ Or.inl (hpt_pos t ht).1.ne').div_const κ
    have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) b, HasDerivAt F ((A - t) ^ (-(1 + κ))) t := fun t ht ↦ by
      have hAt : 0 < A - t := (hpt_pos t ⟨ht.1.le, ht.2.le⟩).1
      have hlin : HasDerivAt (fun s : ℝ ↦ A - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub A
      have hrp := ((Real.hasDerivAt_rpow_const (x := A - t) (p := -κ)
        (Or.inl hAt.ne')).comp_of_eq t hlin rfl).div_const κ
      have heq : -κ * (A - t) ^ (-κ - 1) * -1 / κ = (A - t) ^ (-(1 + κ)) := by
        rw [show -κ - 1 = -(1 + κ) by ring]; field_simp [hκ.ne']
      rwa [heq] at hrp
    simpa [F, sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb0 hF_cont
      hF_deriv (hcont_rhs.intervalIntegrable_of_Icc hb0)
  have hint_le : ∫ t in (0 : ℝ)..b, (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-(1 + κ)) ≤
      A ^ (-(1 + κ)) * ((A - b) ^ (-κ) / κ) := by
    refine hint_mono.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hA_pos.le _))
    rw [hftc]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hA_pos.le _)) hκ.le
  have hA_alg : A * (A ^ (-(1 + κ)) * ((A - b) ^ (-κ) / κ)) = (A * (A - b)) ^ (-κ) / κ := by
    have hA1 : A * A ^ (-(1 + κ)) = A ^ (-κ) := by
      calc A * A ^ (-(1 + κ)) = A ^ (1 : ℝ) * A ^ (-(1 + κ)) := by rw [Real.rpow_one]
        _ = A ^ (1 + -(1 + κ)) := (Real.rpow_add hA_pos _ _).symm
        _ = A ^ (-κ) := by congr 1; ring
    rw [show A * (A ^ (-(1 + κ)) * ((A - b) ^ (-κ) / κ)) =
      (A * A ^ (-(1 + κ))) * (A - b) ^ (-κ) / κ by ring, hA1, ← Real.mul_rpow hA_pos.le hAb_pos.le]
  have hrpow_bound : (A * (A - b)) ^ (-κ) / κ ≤ (2 ^ κ / κ) / (1 - ‖x‖ ^ 2) ^ κ := by
    have half_le : (1 - ‖x‖ ^ 2) / 2 ≤ A * (A - b) := by nlinarith [hsplit, hA_sq, hb_lt_A, hAb_pos]
    have h1 := rpow_le_rpow_of_nonpos (half_pos h1mx) half_le (neg_nonpos.mpr hκ.le)
    refine (div_le_div_of_nonneg_right h1 hκ.le).trans_eq ?_
    rw [Real.rpow_neg (by positivity), Real.div_rpow h1mx.le zero_le_two, inv_div, div_right_comm]
  calc b * ∫ t in (0 : ℝ)..b, (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-(1 + κ))
      ≤ b * (A ^ (-(1 + κ)) * ((A - b) ^ (-κ) / κ)) := mul_le_mul_of_nonneg_left hint_le hb0
    _ ≤ A * (A ^ (-(1 + κ)) * ((A - b) ^ (-κ) / κ)) :=
        mul_le_mul_of_nonneg_right hb_lt_A.le (by positivity)
    _ = (A * (A - b)) ^ (-κ) / κ := hA_alg
    _ ≤ (2 ^ κ / κ) / (1 - ‖x‖ ^ 2) ^ κ := hrpow_bound

/-- Quotient-integrand form of `weighted_lastCoord_integral_le` matching
$1 / (1 - \|x'\|^2 - t^2)^{1+\kappa}$. -/
theorem weighted_lastCoord_integral_div_le (hN : 1 ≤ N) {κ : ℝ} (hκ : 0 < κ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    |lastCoord hN x| *
        (∫ t in (0 : ℝ)..|lastCoord hN x|,
          1 / (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (1 + κ)) ≤
      (2 ^ κ / κ) / (1 - ‖x‖ ^ 2) ^ κ := by
  have heq : ∫ t in (0 : ℝ)..|lastCoord hN x|, 1 / (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (1 + κ) =
      ∫ t in (0 : ℝ)..|lastCoord hN x|, (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-(1 + κ)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (abs_nonneg _)] at ht
    have hx_sq : ‖x‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg x)).mpr (mem_ball_zero_iff.mp hx)
    have ht_sq : t ^ 2 ≤ lastCoord hN x ^ 2 := by
      rw [← sq_abs (lastCoord hN x)]; exact pow_le_pow_left₀ ht.1 ht.2 2
    have hpos : 0 < 1 - ‖equatorialProj x‖ ^ 2 - t ^ 2 := by
      linarith [norm_sq_eq_equatorialProj_add_lastCoord hN x]
    rw [one_div, ← Real.rpow_neg hpos.le]
  rw [heq]; exact weighted_lastCoord_integral_le hN hκ hx

/-- **Weighted vertical integral estimate**: for every $\kappa > 0$, there exists $C > 0$ such that
for all $x \in B$, $|x_N| \int_0^{|x_N|} (1 - \|x'\|^2 - t^2)^{-(1+\kappa)}\,dt
\le C / (1 - \|x\|^2)^\kappa$. -/
theorem exists_weighted_lastCoord_integral_le (hN : 1 ≤ N) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C > 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      |lastCoord hN x| *
          (∫ t in (0 : ℝ)..|lastCoord hN x|,
            (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-(1 + κ))) ≤
        C / (1 - ‖x‖ ^ 2) ^ κ :=
  ⟨2 ^ κ / κ, by positivity, fun _ hx ↦ weighted_lastCoord_integral_le hN hκ hx⟩

/-! ### Gradient-Growth to Hölder Continuity (Hardy–Littlewood / Alimov) -/

private theorem abs_sub_radial_le_of_fderiv_growth {α M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hM : 0 ≤ M) {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (hgrad : ∀ x ∈ Metric.ball 0 1, ‖fderiv ℝ v x‖ ≤ M * (1 - ‖x‖ ^ 2) ^ (-1 + α))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : |v x - v (r • x)| ≤ (M / α) * (1 - r) ^ α := by
  have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hseg_ball : ∀ t ∈ Set.Icc r 1, t • x ∈ Metric.ball 0 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr0.trans ht.1)]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hx_lt
  have hpos_lin : ∀ t ∈ Set.Icc r 1, 0 < 1 - t * ‖x‖ := fun t ht ↦ by
    linarith [mul_le_of_le_one_left (norm_nonneg x) ht.2]
  let φ : ℝ → ℝ := fun t ↦ v (t • x)
  have hφ_deriv : ∀ t ∈ Set.Icc r 1, HasDerivAt φ (fderiv ℝ v (t • x) x) t := fun t ht ↦
    ((hv.differentiableOn one_ne_zero _ (hseg_ball t ht)).differentiableAt
      (isOpen_ball.mem_nhds (hseg_ball t ht))).hasFDerivAt.comp_hasDerivAt t
      (by simpa [one_smul] using (hasDerivAt_id t).smul_const x)
  have hφ_cont : ContinuousOn φ (Set.Icc r 1) :=
    hv.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hseg_ball
  have hdφ_cont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ v (t • x) x) (Set.Icc r 1) :=
    ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_continuousOn
      (hv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).comp
      (continuous_id.smul continuous_const).continuousOn hseg_ball
  have hftc_v : ∫ t in r..1, fderiv ℝ v (t • x) x = v x - v (r • x) := by
    simpa [φ, one_smul] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr1 hφ_cont
      (fun t ht ↦ hφ_deriv t ⟨ht.1.le, ht.2.le⟩) (hdφ_cont.intervalIntegrable_of_Icc hr1)
  have hpt_bound : ∀ t ∈ Set.Icc r 1,
      ‖fderiv ℝ v (t • x) x‖ ≤ M * ‖x‖ * (1 - t * ‖x‖) ^ (-1 + α) := fun t ht ↦ by
    have ht0 : 0 ≤ t := hr0.trans ht.1
    have hsq_le : 1 - t * ‖x‖ ≤ 1 - ‖t • x‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
      nlinarith [hpos_lin t ht, mul_nonneg ht0 (norm_nonneg x)]
    have hrpow_le : (1 - ‖t • x‖ ^ 2) ^ (-1 + α) ≤ (1 - t * ‖x‖) ^ (-1 + α) :=
      rpow_le_rpow_of_nonpos (hpos_lin t ht) hsq_le (by linarith)
    calc ‖fderiv ℝ v (t • x) x‖ ≤ ‖fderiv ℝ v (t • x)‖ * ‖x‖ := (fderiv ℝ v (t • x)).le_opNorm x
      _ ≤ (M * (1 - ‖t • x‖ ^ 2) ^ (-1 + α)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (hgrad _ (hseg_ball t ht)) (norm_nonneg x)
      _ ≤ (M * (1 - t * ‖x‖) ^ (-1 + α)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hM) (norm_nonneg x)
      _ = M * ‖x‖ * (1 - t * ‖x‖) ^ (-1 + α) := by ring
  let H : ℝ → ℝ := fun t ↦ -(M / α) * (1 - t * ‖x‖) ^ α
  have hbase_cont : ContinuousOn (fun t : ℝ ↦ 1 - t * ‖x‖) (Set.Icc r 1) :=
    continuousOn_const.sub (continuous_id.mul continuous_const).continuousOn
  have hH_cont : ContinuousOn H (Set.Icc r 1) :=
    continuousOn_const.mul (hbase_cont.rpow_const fun t ht ↦ Or.inl (hpos_lin t ht).ne')
  have hmaj_cont : ContinuousOn (fun t : ℝ ↦ M * ‖x‖ * (1 - t * ‖x‖) ^ (-1 + α)) (Set.Icc r 1) :=
    continuousOn_const.mul (hbase_cont.rpow_const fun t ht ↦ Or.inl (hpos_lin t ht).ne')
  have hH_deriv : ∀ t ∈ Set.Ioo r 1,
      HasDerivAt H (M * ‖x‖ * (1 - t * ‖x‖) ^ (-1 + α)) t := fun t ht ↦ by
    have hpos_t := hpos_lin t ⟨ht.1.le, ht.2.le⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s * ‖x‖) (-‖x‖) t := by
      simpa using ((hasDerivAt_id t).mul_const ‖x‖).const_sub 1
    have hrp := ((Real.hasDerivAt_rpow_const (x := 1 - t * ‖x‖) (p := α)
      (Or.inl hpos_t.ne')).comp_of_eq t hlin rfl).const_mul (-(M / α))
    have heq : -(M / α) * (α * (1 - t * ‖x‖) ^ (α - 1) * -‖x‖) =
        M * ‖x‖ * (1 - t * ‖x‖) ^ (-1 + α) := by
      rw [show α - 1 = -1 + α by ring]; field_simp [hα0.ne']
    rwa [heq] at hrp
  have hftc_H : ∫ t in r..1, M * ‖x‖ * (1 - t * ‖x‖) ^ (-1 + α) =
      (M / α) * ((1 - r * ‖x‖) ^ α - (1 - ‖x‖) ^ α) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr1 hH_cont hH_deriv
      (hmaj_cont.intervalIntegrable_of_Icc hr1)]
    simp only [H, one_mul]; ring
  have hint_norm : |v x - v (r • x)| ≤ (M / α) * ((1 - r * ‖x‖) ^ α - (1 - ‖x‖) ^ α) := by
    rw [← Real.norm_eq_abs, ← hftc_v, ← hftc_H]
    exact intervalIntegral.norm_integral_le_of_norm_le hr1
      (Filter.Eventually.of_forall fun t ht ↦ hpt_bound t ⟨ht.1.le, ht.2⟩)
      (hmaj_cont.intervalIntegrable_of_Icc hr1)
  have hconc : (1 - r * ‖x‖) ^ α - (1 - ‖x‖) ^ α ≤ (1 - r) ^ α := by
    have hsub := rpow_add_le_add_rpow (sub_pos.mpr hx_lt).le
      (mul_nonneg (sub_nonneg.mpr hr1) (norm_nonneg x)) hα0 hα1.le
    rw [show (1 - ‖x‖) + (1 - r) * ‖x‖ = 1 - r * ‖x‖ by ring] at hsub
    have hmul : ((1 - r) * ‖x‖) ^ α ≤ (1 - r) ^ α :=
      Real.rpow_le_rpow (mul_nonneg (sub_nonneg.mpr hr1) (norm_nonneg x))
        (mul_le_of_le_one_right (sub_nonneg.mpr hr1) hx_lt.le) hα0.le
    linarith
  exact hint_norm.trans (mul_le_mul_of_nonneg_left hconc (div_nonneg hM hα0.le))

/-- **Open-ball Hardy–Littlewood gradient-to-Hölder bound**: if $v \in C^1(B)$ satisfies
$\|\nabla v(x)\| \le M (1 - \|x\|^2)^{-1+\alpha}$ on $B$ ($0 < \alpha < 1$, $M \ge 0$), then $v$ is
$\alpha$-Hölder on $B$ with constant $(2/\alpha + 4) M$. -/
theorem holderOnWith_ball_of_fderiv_growth {α M : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (hgrad : ∀ x ∈ Metric.ball 0 1, ‖fderiv ℝ v x‖ ≤ M * (1 - ‖x‖ ^ 2) ^ (-1 + α)) :
    HolderOnWith ⟨(2 / α + 4) * M, by positivity⟩ ⟨α, hα0.le⟩ v (Metric.ball 0 1) := by
  have hC : 0 ≤ (2 / α + 4) * M := by positivity
  rw [← show ((2 / α + 4) * M).toNNReal = ⟨(2 / α + 4) * M, hC⟩ from
    NNReal.coe_injective (Real.coe_toNNReal _ hC)]
  refine holderOnWith_of_forall_abs_sub_le hC fun x hx y hy ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp only [sub_self, abs_zero]; positivity
  · set d : ℝ := dist x y
    have hd_pos : 0 < d := dist_pos.mpr hxy
    have hd_lt2 : d < 2 := by
      rw [show d = ‖x - y‖ from dist_eq_norm x y]
      linarith [norm_sub_le x y, mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hy]
    set r : ℝ := 1 - d / 4 with hr_def
    have hr0 : 0 ≤ r := by linarith [hr_def]
    have hr1 : r < 1 := by linarith [hr_def]
    have h1mr_le : (1 - r) ^ α ≤ d ^ α :=
      Real.rpow_le_rpow (by linarith) (by linarith [hr_def]) hα0.le
    have hrad_x : |v x - v (r • x)| ≤ (M / α) * d ^ α :=
      (abs_sub_radial_le_of_fderiv_growth hα0 hα1 hM hv hgrad hx hr0 hr1.le).trans
        (mul_le_mul_of_nonneg_left h1mr_le (div_nonneg hM hα0.le))
    have hrad_y : |v y - v (r • y)| ≤ (M / α) * d ^ α :=
      (abs_sub_radial_le_of_fderiv_growth hα0 hα1 hM hv hgrad hy hr0 hr1.le).trans
        (mul_le_mul_of_nonneg_left h1mr_le (div_nonneg hM hα0.le))
    have hcb_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) r ⊆ Metric.ball 0 1 :=
      closedBall_subset_ball hr1
    have hsmul_mem : ∀ {w : EuclideanSpace ℝ (Fin N)}, w ∈ Metric.ball 0 1 →
        r • w ∈ Metric.closedBall 0 r := fun hw ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0]
      exact mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hw).le
    have hseg_grad : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) r,
        ‖fderiv ℝ v z‖ ≤ 4 * M * d ^ (-1 + α) := fun z hz ↦ by
      have hd4_le : d / 4 ≤ 1 - ‖z‖ ^ 2 :=
        by nlinarith [mem_closedBall_zero_iff.mp hz, hr_def, norm_nonneg z, hd_lt2]
      have hrp1 : (1 - ‖z‖ ^ 2) ^ (-1 + α) ≤ (d / 4) ^ (-1 + α) :=
        rpow_le_rpow_of_nonpos (by positivity) hd4_le (by linarith)
      have hrp2 : (d / 4) ^ (-1 + α) ≤ 4 * d ^ (-1 + α) := by
        rw [show -1 + α = -(1 - α) by ring, Real.rpow_neg (by positivity),
          Real.div_rpow hd_pos.le (by norm_num), inv_div, div_eq_mul_inv,
          ← Real.rpow_neg hd_pos.le]
        have h4 : (4 : ℝ) ^ (1 - α) ≤ 4 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 4)
        exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hd_pos.le _)
      calc ‖fderiv ℝ v z‖ ≤ M * (1 - ‖z‖ ^ 2) ^ (-1 + α) := hgrad z (hcb_sub hz)
        _ ≤ M * (4 * d ^ (-1 + α)) := mul_le_mul_of_nonneg_left (hrp1.trans hrp2) hM
        _ = 4 * M * d ^ (-1 + α) := by ring
    have hseg_diff : |v (r • x) - v (r • y)| ≤ 4 * M * d ^ α := by
      have hmvt := (convex_closedBall (0 : EuclideanSpace ℝ (Fin N)) r
        ).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz ↦ ((hv.differentiableOn one_ne_zero z (hcb_sub hz)).differentiableAt
          (isOpen_ball.mem_nhds (hcb_sub hz))).hasFDerivAt.hasFDerivWithinAt)
        hseg_grad (hsmul_mem hy) (hsmul_mem hx)
      have hdist' : ‖r • x - r • y‖ ≤ d := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr0, ← dist_eq_norm]
        exact mul_le_of_le_one_left hd_pos.le hr1.le
      have hd_alg : 4 * M * d ^ (-1 + α) * d = 4 * M * d ^ α := by
        calc 4 * M * d ^ (-1 + α) * d = 4 * M * (d ^ (-1 + α) * d ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = 4 * M * d ^ ((-1 + α) + 1) := by rw [← Real.rpow_add hd_pos]
          _ = 4 * M * d ^ α := by congr 2; ring
      rw [← Real.norm_eq_abs]
      exact hmvt.trans ((mul_le_mul_of_nonneg_left hdist' (by positivity)).trans_eq hd_alg)
    have htri : |v x - v y| ≤ |v x - v (r • x)| + |v (r • x) - v (r • y)| + |v y - v (r • y)| := by
      rw [abs_sub_comm (v y) (v (r • y)),
        show v x - v y = (v x - v (r • x)) + (v (r • x) - v (r • y)) + (v (r • y) - v y) by ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    calc |v x - v y| ≤ (M / α) * d ^ α + 4 * M * d ^ α + (M / α) * d ^ α :=
          htri.trans (add_le_add (add_le_add hrad_x hseg_diff) hrad_y)
      _ = (2 / α + 4) * M * d ^ α := by ring

/-- **Boundary extension of an interior function with controlled gradient blow-up**: if
$v \in C^1(B)$ satisfies $|v| \le B_0$ and $\|\nabla v(x)\| \le M (1 - \|x\|^2)^{-1+\alpha}$ on $B$
($0 < \alpha < 1$), then `closedBallExt v` lies in $C^\alpha(\overline{B})$ with
$|\mathrm{closedBallExt}\,v|_{\alpha,\overline{B}} \le B_0 + (2/\alpha + 4) M$. -/
theorem memCkHolderClosedBall_closedBallExt_of_fderiv_growth {α M B₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (hbd : ∀ x ∈ Metric.ball 0 1, |v x| ≤ B₀)
    (hgrad : ∀ x ∈ Metric.ball 0 1, ‖fderiv ℝ v x‖ ≤ M * (1 - ‖x‖ ^ 2) ^ (-1 + α)) :
    MemCkHolderClosedBall 1 0 α (closedBallExt v) ∧
      holderNormOn α (Metric.closedBall 0 1) (closedBallExt v) ≤ B₀ + (2 / α + 4) * M := by
  have hHb := holderOnWith_ball_of_fderiv_growth hα0 hα1 hM hv hgrad
  obtain ⟨_, hHcl, hsup_eq, _⟩ := holderOnWith_closedBallExt_of_ball (α := ⟨α, hα0.le⟩) hα0 hHb
  refine ⟨(memCkHolderClosedBall_zero_iff hα0 hα1).mpr ⟨_, hHcl⟩, ?_⟩
  rw [holderNormOn_def, hsup_eq]
  exact add_le_add (supNormOn_le_of_forall hB₀ hbd) (holderSeminormOn_le_of_holderOnWith hHcl)

/-- **Closed-ball Hölder seminorm bound from interior gradient blow-up** (explicit constant): if
$v \in C^1(B) \cap C(\overline{B})$ satisfies $\|\nabla v(x)\| \le M (1 - \|x\|^2)^{-1+\alpha}$ on
$B$ ($0 < \alpha < 1$, $M \ge 0$), then $v \in C^\alpha(\overline{B})$ and
$[v]_{\alpha,\overline{B}} \le (2/\alpha + 4) M$. -/
theorem holderSeminorm_closedBall_le_of_fderiv_growth {α M : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cd : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (hv_cont : ContinuousOn v (Metric.closedBall 0 1))
    (hgrad : ∀ x ∈ Metric.ball 0 1, ‖fderiv ℝ v x‖ ≤ M * (1 - ‖x‖ ^ 2) ^ (-1 + α)) :
    MemCkHolderClosedBall 1 0 α v ∧
      holderSeminormOn α (Metric.closedBall 0 1) v ≤ (2 / α + 4) * M := by
  have hHb := holderOnWith_ball_of_fderiv_growth hα0 hα1 hM hv_cd hgrad
  obtain ⟨_, hHcl, _, _⟩ := holderOnWith_closedBallExt_of_ball (α := ⟨α, hα0.le⟩) hα0 hHb
  have hv_H : HolderOnWith ⟨(2 / α + 4) * M, by positivity⟩ ⟨α, hα0.le⟩ v
      (Metric.closedBall 0 1) := fun x hx y hy ↦ by
    rw [← closedBallExt_eq_self_of_continuousOn hv_cont hx,
      ← closedBallExt_eq_self_of_continuousOn hv_cont hy]
    exact hHcl x hx y hy
  exact ⟨(memCkHolderClosedBall_zero_iff hα0 hα1).mpr ⟨_, hv_H⟩,
    holderSeminormOn_le_of_holderOnWith hv_H⟩

/-- **Closed-ball Hölder seminorm estimate from interior gradient blow-up**: for any
$\alpha \in (0, 1)$, there exists $C > 0$ depending only on $\alpha$ (independent of $N$, $M$, and
$v$) such that for every $M \ge 0$ and $v \in C^1(B) \cap C(\overline{B})$ satisfying
$\|\nabla v(x)\| \le M (1 - \|x\|^2)^{-1+\alpha}$ on $B$, one has $v \in C^\alpha(\overline{B})$ and
$[v]_{\alpha,\overline{B}} \le C M$. -/
theorem exists_holderSeminorm_closedBall_le_of_fderiv_growth {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {N : ℕ} {M : ℝ}, 0 ≤ M → ∀ {v : EuclideanSpace ℝ (Fin N) → ℝ},
      ContDiffOn ℝ 1 v (Metric.ball 0 1) →
      ContinuousOn v (Metric.closedBall 0 1) →
      (∀ x ∈ Metric.ball 0 1, ‖fderiv ℝ v x‖ ≤ M * (1 - ‖x‖ ^ 2) ^ (-1 + α)) →
      MemCkHolderClosedBall 1 0 α v ∧
        holderSeminormOn α (Metric.closedBall 0 1) v ≤ C * M :=
  ⟨2 / α + 4, by positivity, fun hM _ hv_cd hv_cont hgrad ↦
    holderSeminorm_closedBall_le_of_fderiv_growth hα0 hα1 hM hv_cd hv_cont hgrad⟩

/-- Specialization of `exists_holderSeminorm_closedBall_le_of_fderiv_growth` to $M > 0$. -/
theorem exists_holderSeminorm_closedBall_le_of_fderiv_growth_pos {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {N : ℕ} {M : ℝ}, 0 < M → ∀ {v : EuclideanSpace ℝ (Fin N) → ℝ},
      ContDiffOn ℝ 1 v (Metric.ball 0 1) →
      ContinuousOn v (Metric.closedBall 0 1) →
      (∀ x ∈ Metric.ball 0 1, ‖fderiv ℝ v x‖ ≤ M * (1 - ‖x‖ ^ 2) ^ (-1 + α)) →
      MemCkHolderClosedBall 1 0 α v ∧
        holderSeminormOn α (Metric.closedBall 0 1) v ≤ C * M :=
  ⟨2 / α + 4, by positivity, fun hM _ hv_cd hv_cont hgrad ↦
    holderSeminorm_closedBall_le_of_fderiv_growth hα0 hα1 hM.le hv_cd hv_cont hgrad⟩

/-! ### Monotonicity and Continuous Embeddings of Closed-Ball Hölder Spaces -/

private theorem rpow_dist_closedBall_le {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ12 : β₁ ≤ β₂)
    {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.closedBall 0 1) (hy : y ∈ Metric.closedBall 0 1) :
    dist x y ^ β₂ ≤ 2 ^ (β₂ - β₁) * dist x y ^ β₁ := by
  by_cases hxy : x = y
  · subst hxy; simp [Real.zero_rpow hβ₁.ne', Real.zero_rpow (hβ₁.trans_le hβ12).ne']
  · have hd_pos : 0 < dist x y := dist_pos.mpr hxy
    have hd_le2 : dist x y ≤ 2 := by
      rw [dist_eq_norm]
      linarith [norm_sub_le x y, mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy]
    calc dist x y ^ β₂ = dist x y ^ ((β₂ - β₁) + β₁) := by congr 1; ring
      _ = dist x y ^ (β₂ - β₁) * dist x y ^ β₁ := Real.rpow_add hd_pos _ _
      _ ≤ 2 ^ (β₂ - β₁) * dist x y ^ β₁ :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow dist_nonneg hd_le2 (sub_nonneg.mpr hβ12))
            (Real.rpow_nonneg dist_nonneg _)

/-- Lowering the Hölder exponent on $\overline{B}$ ($0 < \beta_1 \le \beta_2$) multiplies the
Hölder seminorm by at most $2^{\beta_2 - \beta_1}$. -/
theorem holderSeminormOn_mono_closedBall {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ12 : β₁ ≤ β₂)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hH : ∃ K : ℝ≥0, HolderOnWith K ⟨β₂, (hβ₁.trans_le hβ12).le⟩ f (Metric.closedBall 0 1)) :
    (∃ K₁ : ℝ≥0, HolderOnWith K₁ ⟨β₁, hβ₁.le⟩ f (Metric.closedBall 0 1)) ∧
      holderSeminormOn β₁ (Metric.closedBall 0 1) f ≤
        2 ^ (β₂ - β₁) * holderSeminormOn β₂ (Metric.closedBall 0 1) f := by
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ12
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  set M₂ : ℝ := holderSeminormOn β₂ S f
  have hM₂_nn : 0 ≤ M₂ := holderSeminormOn_nonneg β₂ S f
  have hC_nn : 0 ≤ 2 ^ (β₂ - β₁) * M₂ := mul_nonneg (by positivity) hM₂_nn
  have hH₁ : HolderOnWith (2 ^ (β₂ - β₁) * M₂).toNNReal ⟨β₁, hβ₁.le⟩ f S :=
    holderOnWith_of_forall_abs_sub_le hC_nn fun x hx y hy ↦ by
      calc |f x - f y| ≤ M₂ * dist x y ^ β₂ :=
            abs_sub_le_holderSeminormOn (α := ⟨β₂, hβ₂.le⟩) hβ₂ hH hx hy
        _ ≤ M₂ * (2 ^ (β₂ - β₁) * dist x y ^ β₁) :=
            mul_le_mul_of_nonneg_left (rpow_dist_closedBall_le hβ₁ hβ12 hx hy) hM₂_nn
        _ = (2 ^ (β₂ - β₁) * M₂) * dist x y ^ β₁ := by ring
  exact ⟨⟨_, hH₁⟩, (holderSeminormOn_le_of_holderOnWith hH₁).trans_eq (Real.coe_toNNReal _ hC_nn)⟩

/-- Monotonicity of $C^{k+\alpha}(\overline{B})$ in the fractional exponent
$0 \le \alpha_1 \le \alpha_2 < 1$ at fixed integer order $k$. -/
theorem memCkHolderClosedBall_mono_alpha (k : ℕ) {α₁ α₂ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα12 : α₁ ≤ α₂) (hα₂1 : α₂ < 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : MemCkHolderClosedBall 1 k α₂ u) :
    MemCkHolderClosedBall 1 k α₁ u ∧
      ckHolderNorm 1 k α₁ u ≤ 2 ^ (α₂ - α₁) * ckHolderNorm 1 k α₂ u := by
  obtain ⟨_, _, hcd, hH₂⟩ := (memCkHolderClosedBall_def 1 k α₂ u).mp hu
  have hpow_ge : (1 : ℝ) ≤ 2 ^ (α₂ - α₁) := Real.one_le_rpow one_le_two (sub_nonneg.mpr hα12)
  refine ⟨(memCkHolderClosedBall_def 1 k α₁ u).mpr ⟨hα₁0, hα12.trans_lt hα₂1, hcd,
    fun hα₁_pos γ hγ ↦
      (holderSeminormOn_mono_closedBall hα₁_pos hα12 (hH₂ (hα₁_pos.trans_le hα12) γ hγ)).1⟩, ?_⟩
  rw [ckHolderNorm_def, ckHolderNorm_def]
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  set U := ∑ γ ∈ multiIndicesLe N k, supNormOn S (multiDerivWithin γ u S)
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ supNormOn_nonneg _ _
  by_cases hα₁_pos : 0 < α₁
  · have hα₂_pos : 0 < α₂ := hα₁_pos.trans_le hα12
    simp only [hα₁_pos, hα₂_pos, ↓reduceIte]
    have hsemi : ∑ γ ∈ multiIndicesEq N k, holderSeminormOn α₁ S (multiDerivWithin γ u S) ≤
        2 ^ (α₂ - α₁) *
          ∑ γ ∈ multiIndicesEq N k, holderSeminormOn α₂ S (multiDerivWithin γ u S) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun γ hγ ↦
        (holderSeminormOn_mono_closedBall hα₁_pos hα12 (hH₂ hα₂_pos γ hγ)).2
    linarith [le_mul_of_one_le_left hU_nn hpow_ge]
  · simp only [hα₁_pos, ↓reduceIte, add_zero]
    have hrest_nn : 0 ≤ (if 0 < α₂ then
        ∑ γ ∈ multiIndicesEq N k, holderSeminormOn α₂ S (multiDerivWithin γ u S) else 0) := by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ ↦ holderSeminormOn_nonneg _ _ _
      · exact le_rfl
    nlinarith [hpow_ge, hU_nn, hrest_nn]

/-- Embedding $C^{k_2+\alpha_2}(\overline{B}) \hookrightarrow C^{k_1+\alpha_1}(\overline{B})$ when
$k_1 + 1 \le k_2$: the $\alpha_1$-Hölder seminorms of $k_1$-th derivatives are controlled by the
uniform norms of $(k_1+1)$-st derivatives via convexity of $\overline{B}$. -/
theorem memCkHolderClosedBall_of_succ_le {k₁ k₂ : ℕ} (hk : k₁ + 1 ≤ k₂)
    {α₁ α₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ < 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : MemCkHolderClosedBall 1 k₂ α₂ u) :
    MemCkHolderClosedBall 1 k₁ α₁ u ∧
      ckHolderNorm 1 k₁ α₁ u ≤
        (1 + (multiIndicesEq N k₁).card * 2 ^ (1 - α₁) * (N : ℝ)) * ckHolderNorm 1 k₂ α₂ u := by
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  obtain ⟨_, _, hcd₂, _⟩ := (memCkHolderClosedBall_def 1 k₂ α₂ u).mp hu
  have hcd_succ : ContDiffOn ℝ (k₁ + 1 : ℕ) u S := hcd₂.of_le (by exact_mod_cast hk)
  have hcd₁ : ContDiffOn ℝ k₁ u S := hcd_succ.of_le (by exact_mod_cast Nat.le_succ k₁)
  set U₁ : ℝ := ∑ γ ∈ multiIndicesLe N (k₁ + 1), supNormOn S (multiDerivWithin γ u S)
  have hU₁_nn : 0 ≤ U₁ := Finset.sum_nonneg fun _ _ ↦ supNormOn_nonneg _ _
  have hU₁_le_norm : U₁ ≤ ckHolderNorm 1 k₂ α₂ u := by
    rw [ckHolderNorm_def]
    have hsub : multiIndicesLe N (k₁ + 1) ⊆ multiIndicesLe N k₂ := fun γ hγ ↦
      mem_multiIndicesLe.mpr ((mem_multiIndicesLe.mp hγ).trans hk)
    have hsum_le : U₁ ≤ ∑ γ ∈ multiIndicesLe N k₂, supNormOn S (multiDerivWithin γ u S) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ supNormOn_nonneg _ _
    have hsemi_nn : 0 ≤ (if 0 < α₂ then
        ∑ γ ∈ multiIndicesEq N k₂, holderSeminormOn α₂ S (multiDerivWithin γ u S) else 0) := by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ ↦ holderSeminormOn_nonneg _ _ _
      · exact le_rfl
    linarith
  have hlip_γ : ∀ γ ∈ multiIndicesEq N k₁, ∀ x ∈ S, ∀ y ∈ S,
      |multiDerivWithin γ u S x - multiDerivWithin γ u S y| ≤ ((N : ℝ) * U₁) * dist x y := by
    intro γ hγ x hx y hy
    have hord : multiOrder γ = k₁ := mem_multiIndicesEq.mp hγ
    have hcd_iter : ContDiffOn ℝ 1 (iteratedFDerivWithin ℝ (multiOrder γ) u S) S := fun z hz ↦
      (hcd_succ z hz).iteratedFDerivWithin_right (uniqueDiffOn_closedBall one_pos)
        (i := multiOrder γ) (m := 1) (by exact_mod_cast (by omega : 1 + multiOrder γ ≤ k₁ + 1)) hz
    have hg_cd : ContDiffOn ℝ 1 (multiDerivWithin γ u S) S :=
      ((ContinuousMultilinearMap.apply ℝ _ ℝ (multiIndexTuple γ)).contDiff.comp_contDiffOn
        hcd_iter).congr fun _ _ ↦ by rw [multiDerivWithin_def]; rfl
    have hgrad_le : ∀ z ∈ S, ‖fderivWithin ℝ (multiDerivWithin γ u S) S z‖ ≤ (N : ℝ) * U₁ :=
      fun z hz ↦ (norm_clm_le_sum_abs_single _).trans (by
        have hterm : ∀ i : Fin N,
            |fderivWithin ℝ (multiDerivWithin γ u S) S z (EuclideanSpace.single i 1)| ≤ U₁ := by
          intro i
          rw [← multiDerivWithin_closedBall_add_single γ i one_pos (by rw [hord]; exact hcd_succ)
            hz]
          have hord_i : multiOrder (γ + Pi.single i 1) ≤ k₁ + 1 := by
            rw [multiOrder_add, multiOrder_single, hord]
          have hbdd_i := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1)
            (continuousOn_multiDerivWithin (γ + Pi.single i 1) hord_i one_pos hcd_succ)
          exact (abs_le_supNormOn hbdd_i hz).trans
            (Finset.single_le_sum (f := fun γ' ↦ supNormOn S (multiDerivWithin γ' u S))
              (fun _ _ ↦ supNormOn_nonneg _ _) (mem_multiIndicesLe.mpr hord_i))
        simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ _ U₁ fun i _ ↦ hterm i)
    have hmvt := (convex_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
      ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hg_cd.differentiableOn one_ne_zero z hz).hasFDerivWithinAt) hgrad_le hy hx
    rwa [Real.norm_eq_abs, ← dist_eq_norm] at hmvt
  have hholder_γ : ∀ hα₁_pos : 0 < α₁, ∀ γ ∈ multiIndicesEq N k₁,
      HolderOnWith (2 ^ (1 - α₁) * (N : ℝ) * U₁).toNNReal ⟨α₁, hα₁_pos.le⟩
        (multiDerivWithin γ u S) S := fun hα₁_pos γ hγ ↦
    holderOnWith_of_forall_abs_sub_le (by positivity) fun x hx y hy ↦ by
      have hd_pow : dist x y ≤ 2 ^ (1 - α₁) * dist x y ^ α₁ := by
        simpa [Real.rpow_one] using rpow_dist_closedBall_le hα₁_pos hα₁1.le hx hy
      calc |multiDerivWithin γ u S x - multiDerivWithin γ u S y|
          ≤ ((N : ℝ) * U₁) * dist x y := hlip_γ γ hγ x hx y hy
        _ ≤ ((N : ℝ) * U₁) * (2 ^ (1 - α₁) * dist x y ^ α₁) :=
            mul_le_mul_of_nonneg_left hd_pow (by positivity)
        _ = (2 ^ (1 - α₁) * (N : ℝ) * U₁) * dist x y ^ α₁ := by ring
  refine ⟨(memCkHolderClosedBall_def 1 k₁ α₁ u).mpr
    ⟨hα₁0, hα₁1, hcd₁, fun hα₁_pos γ hγ ↦ ⟨_, hholder_γ hα₁_pos γ hγ⟩⟩, ?_⟩
  rw [ckHolderNorm_def]
  have hsup_le : ∑ γ ∈ multiIndicesLe N k₁, supNormOn S (multiDerivWithin γ u S) ≤ U₁ :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun γ hγ ↦ mem_multiIndicesLe.mpr ((mem_multiIndicesLe.mp hγ).trans (Nat.le_succ k₁)))
      fun _ _ _ ↦ supNormOn_nonneg _ _
  have hsemi_le : (if 0 < α₁ then
      ∑ γ ∈ multiIndicesEq N k₁, holderSeminormOn α₁ S (multiDerivWithin γ u S)
      else 0) ≤ (multiIndicesEq N k₁).card * 2 ^ (1 - α₁) * (N : ℝ) * U₁ := by
    split_ifs with hα₁_pos
    · have hpt_semi : ∀ γ ∈ multiIndicesEq N k₁,
          holderSeminormOn α₁ S (multiDerivWithin γ u S) ≤ 2 ^ (1 - α₁) * (N : ℝ) * U₁ :=
        fun γ hγ ↦ (holderSeminormOn_le_of_holderOnWith (hholder_γ hα₁_pos γ hγ)).trans_eq
          (Real.coe_toNNReal _ (by positivity))
      simpa [nsmul_eq_mul, mul_assoc] using Finset.sum_le_card_nsmul _ _ _ hpt_semi
    · positivity
  have hfac_nn : 0 ≤ 1 + (multiIndicesEq N k₁).card * 2 ^ (1 - α₁) * (N : ℝ) := by positivity
  calc (∑ γ ∈ multiIndicesLe N k₁, supNormOn S (multiDerivWithin γ u S)) +
        (if 0 < α₁ then ∑ γ ∈ multiIndicesEq N k₁, holderSeminormOn α₁ S (multiDerivWithin γ u S)
          else 0)
      ≤ (1 + (multiIndicesEq N k₁).card * 2 ^ (1 - α₁) * (N : ℝ)) * U₁ := by
        linarith [add_le_add hsup_le hsemi_le]
    _ ≤ (1 + (multiIndicesEq N k₁).card * 2 ^ (1 - α₁) * (N : ℝ)) * ckHolderNorm 1 k₂ α₂ u :=
        mul_le_mul_of_nonneg_left hU₁_le_norm hfac_nn

private theorem nat_le_of_cast_add_le {k₁ k₂ : ℕ} {α₁ α₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₂1 : α₂ < 1)
    (hle : (k₁ : ℝ) + α₁ ≤ (k₂ : ℝ) + α₂) : k₁ ≤ k₂ := by
  by_contra! hlt
  linarith [show (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) by exact_mod_cast hlt]

/-- Monotonicity of $C^{k+\alpha}(\overline{B})$ whenever $k_1 + \alpha_1 \le k_2 + \alpha_2$ with
$\alpha_1 \in [0, 1)$. -/
theorem memCkHolderClosedBall_mono {k₁ k₂ : ℕ} {α₁ α₂ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ < 1) (hle : (k₁ : ℝ) + α₁ ≤ (k₂ : ℝ) + α₂)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : MemCkHolderClosedBall 1 k₂ α₂ u) :
    MemCkHolderClosedBall 1 k₁ α₁ u := by
  obtain ⟨_, hα₂1, _, _⟩ := (memCkHolderClosedBall_def 1 k₂ α₂ u).mp hu
  rcases eq_or_lt_of_le (nat_le_of_cast_add_le hα₁0 hα₂1 hle) with rfl | hk_lt
  · exact (memCkHolderClosedBall_mono_alpha k₁ hα₁0 (by linarith) hα₂1 hu).1
  · exact (memCkHolderClosedBall_of_succ_le hk_lt hα₁0 hα₁1 hu).1

/-- Quantitative continuous embedding $C^{k_2+\alpha_2}(\overline{B}) \hookrightarrow
C^{k_1+\alpha_1}(\overline{B})$ for $k_1 + \alpha_1 \le k_2 + \alpha_2$. -/
theorem exists_ckHolderNorm_le_of_le {k₁ k₂ : ℕ} {α₁ α₂ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ < 1) (hα₂1 : α₂ < 1)
    (hle : (k₁ : ℝ) + α₁ ≤ (k₂ : ℝ) + α₂) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin N) → ℝ,
      MemCkHolderClosedBall 1 k₂ α₂ u →
        MemCkHolderClosedBall 1 k₁ α₁ u ∧
          ckHolderNorm 1 k₁ α₁ u ≤ C * ckHolderNorm 1 k₂ α₂ u := by
  rcases eq_or_lt_of_le (nat_le_of_cast_add_le hα₁0 hα₂1 hle) with rfl | hk_lt
  · exact ⟨2 ^ (α₂ - α₁), by positivity, fun u hu ↦
      memCkHolderClosedBall_mono_alpha k₁ hα₁0 (by linarith) hα₂1 hu⟩
  · exact ⟨1 + (multiIndicesEq N k₁).card * 2 ^ (1 - α₁) * (N : ℝ), by positivity, fun u hu ↦
      memCkHolderClosedBall_of_succ_le hk_lt hα₁0 hα₁1 hu⟩

/-- **Real-order Hölder space monotonicity**: if $0 \le s_1 \le s_2$ and
$u \in C^{s_2}(\overline{B})$, then $u \in C^{s_1}(\overline{B})$. -/
theorem memRealHolderClosedBall_mono {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs12 : s₁ ≤ s₂)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : MemRealHolderClosedBall 1 s₂ u) :
    MemRealHolderClosedBall 1 s₁ u := by
  obtain ⟨_, hu_ck⟩ := (memRealHolderClosedBall_def 1 s₂ u).mp hu
  rw [memRealHolderClosedBall_def]
  exact ⟨hs₁, memCkHolderClosedBall_mono
    (sub_nonneg.mpr (Nat.floor_le hs₁)) (by linarith [Nat.lt_floor_add_one s₁])
    (by linarith) hu_ck⟩

/-- **Quantitative continuous embedding of real-order Hölder spaces**: for $0 \le s_1 \le s_2$,
there exists $C > 0$ depending only on $N$, $s_1$, and $s_2$ such that every
$u \in C^{s_2}(\overline{B})$ belongs to $C^{s_1}(\overline{B})$ and satisfies
$|u|_{s_1,\overline{B}} \le C\, |u|_{s_2,\overline{B}}$. -/
theorem exists_realHolderNorm_le_of_le {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs12 : s₁ ≤ s₂) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin N) → ℝ,
      MemRealHolderClosedBall 1 s₂ u →
        MemRealHolderClosedBall 1 s₁ u ∧
          realHolderNorm 1 s₁ u ≤ C * realHolderNorm 1 s₂ u := by
  obtain ⟨C, hC_pos, hC⟩ := exists_ckHolderNorm_le_of_le (N := N)
    (k₁ := ⌊s₁⌋₊) (k₂ := ⌊s₂⌋₊) (α₁ := s₁ - ⌊s₁⌋₊) (α₂ := s₂ - ⌊s₂⌋₊)
    (sub_nonneg.mpr (Nat.floor_le hs₁)) (by linarith [Nat.lt_floor_add_one s₁])
    (by linarith [Nat.lt_floor_add_one s₂]) (by linarith)
  refine ⟨C, hC_pos, fun u hu ↦ ?_⟩
  obtain ⟨_, hu_ck⟩ := (memRealHolderClosedBall_def 1 s₂ u).mp hu
  obtain ⟨hmem₁, hnorm₁⟩ := hC u hu_ck
  rw [memRealHolderClosedBall_def, realHolderNorm_def, realHolderNorm_def]
  exact ⟨⟨hs₁, hmem₁⟩, hnorm₁⟩

end Papers.arxiv_2212_00413
