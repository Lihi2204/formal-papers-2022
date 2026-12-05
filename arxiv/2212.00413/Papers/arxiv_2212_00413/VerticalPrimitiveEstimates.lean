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

public import Papers.arxiv_2212_00413.AlimovRepresentation
public import Papers.arxiv_2212_00413.PoissonDirichletGrowth
public import Papers.arxiv_2212_00413.WeightedHolderBounds
public import Papers.arxiv_2212_00413.HolderBanachSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vertical Primitive $C^{1+\alpha}$ and Weighted Equatorial Hessian Estimates

This module establishes the $C^{1+\alpha}(\overline{B})$ regularity and a priori norm bounds for
the vertical primitive $W(x) = \int_0^{x_N} w(x', t)\,dt$ of a unit-ball Laplace–Dirichlet
solution $w$ with boundary data $\varphi \in C^{1+\alpha}(\overline{B})$ ($N \ge 2$,
$\alpha \in (0, 1)$), together with the weighted equatorial Hessian bound
$|x_N D^2_{x'} W|_{\alpha,\overline{B}} \le C\,|\varphi|_{1+\alpha,\overline{B}}$.

## Main declarations

* `Papers.arxiv_2212_00413.exists_ckHolderNorm_one_verticalPrimitive_le`:
  $W \in C^{1+\alpha}(\overline{B})$ and $|W|_{1+\alpha,\overline{B}} \le C\,
  |\varphi|_{1+\alpha,\overline{B}}$.
* `Papers.arxiv_2212_00413.exists_weightedEqHessHolderNorm_verticalPrimitive_le`:
  $x_N \partial^2_{x_i x_j} W \in C^\alpha(\overline{B})$ and
  $|x_N D^2_{x'} W|_{\alpha,\overline{B}} \le C\,|\varphi|_{1+\alpha,\overline{B}}$.
* `Papers.arxiv_2212_00413.exists_verticalPrimitive_apriori_estimate`: combined a priori bound
  $|W|_{1+\alpha,\overline{B}} + |\partial_{x_N} W|_{1+\alpha,\overline{B}} +
  |x_N D^2_{x'} W|_{\alpha,\overline{B}} \le C\,|\varphi|_{1+\alpha,\overline{B}}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Section 3,
equations  and –
(lines 1136–1139, 1199–1306) in the proof of Theorem 3.1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

variable {N : ℕ}
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Elementary Integral and Derivative Helpers on $B$ -/

private theorem rpow_le_rpow_of_nonpos_vp {u w p : ℝ} (hu : 0 < u) (huw : u ≤ w) (hp : p ≤ 0) :
    w ^ p ≤ u ^ p := by
  have hw : 0 < w := hu.trans_le huw
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos hu (-p))
    (Real.rpow_le_rpow hu.le huw (neg_nonneg.mpr hp))
  rwa [← Real.rpow_neg hw.le, neg_neg, ← Real.rpow_neg hu.le, neg_neg] at hinv

private theorem abs_integral_zero_le_abs_of_even_bound {a : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 a)
    (hg : IntervalIntegrable g volume 0 |a|)
    (hge : ∀ t, g (-t) = g t)
    (hbd : ∀ t ∈ Set.uIcc 0 a, |f t| ≤ g t) :
    |∫ t in (0 : ℝ)..a, f t| ≤ ∫ t in (0 : ℝ)..|a|, g t := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha] at hg ⊢
    refine (intervalIntegral.abs_integral_le_integral_abs ha).trans ?_
    exact intervalIntegral.integral_mono_on ha hf.abs hg fun t ht ↦
      hbd t (by rwa [Set.uIcc_of_le ha])
  · rw [abs_of_nonpos ha] at hg ⊢
    rw [intervalIntegral.integral_symm, abs_neg]
    have hfa : IntervalIntegrable f volume a 0 := hf.symm
    have hga : IntervalIntegrable g volume a 0 := by
      have h1 := hg.comp_sub_left (0 : ℝ)
      have h2 : IntervalIntegrable g volume 0 a := by
        simpa [zero_sub, hge, neg_zero, neg_neg] using h1
      exact h2.symm
    refine (intervalIntegral.abs_integral_le_integral_abs ha).trans ?_
    have hle : (∫ t in a..(0 : ℝ), |f t|) ≤ ∫ t in a..(0 : ℝ), g t :=
      intervalIntegral.integral_mono_on ha hfa.abs hga fun t ht ↦
        hbd t (by rwa [Set.uIcc_of_ge ha])
    refine hle.trans_eq ?_
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -a) g
    simpa [hge, neg_zero, neg_neg] using hcomp.symm

private theorem integral_one_sub_sq_rpow_le (hN : 1 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : Euc N} (hx : x ∈ Metric.ball 0 1) :
    (∫ t in (0 : ℝ)..|lastCoord hN x|, (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-1 + α)) ≤
      (1 - ‖x‖ ^ 2) ^ (-1 + α) := by
  have hx_sq : ‖x‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg x)).mpr (mem_ball_zero_iff.mp hx)
  have h1mx : 0 < 1 - ‖x‖ ^ 2 := sub_pos.mpr hx_sq
  set b : ℝ := |lastCoord hN x|
  have hb0 : 0 ≤ b := abs_nonneg _
  have hb1 : b ≤ 1 := ((abs_lastCoord_le_norm hN x).trans (mem_ball_zero_iff.mp hx).le)
  have hsplit : 1 - ‖x‖ ^ 2 = 1 - ‖equatorialProj x‖ ^ 2 - b ^ 2 := by
    rw [norm_sq_eq_equatorialProj_add_lastCoord hN x, ← sq_abs (lastCoord hN x)]; ring
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) b,
      (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-1 + α) ≤ (1 - ‖x‖ ^ 2) ^ (-1 + α) := fun t ht ↦ by
    have htsq : t ^ 2 ≤ b ^ 2 := by nlinarith [ht.1, ht.2]
    exact rpow_le_rpow_of_nonpos_vp h1mx (by linarith [hsplit, htsq]) (by linarith)
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-1 + α))
      (Set.Icc 0 b) :=
    (continuousOn_const.sub (continuous_id.pow 2).continuousOn).rpow_const fun t ht ↦ by
      left
      have htsq : t ^ 2 ≤ b ^ 2 := by nlinarith [ht.1, ht.2]
      have hpos : 0 < 1 - ‖equatorialProj x‖ ^ 2 - t ^ 2 := by linarith [h1mx, hsplit, htsq]
      exact hpos.ne'
  calc (∫ t in (0 : ℝ)..b, (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-1 + α))
      ≤ ∫ _t in (0 : ℝ)..b, (1 - ‖x‖ ^ 2) ^ (-1 + α) :=
        intervalIntegral.integral_mono_on hb0 (hcont.intervalIntegrable_of_Icc hb0)
          intervalIntegrable_const hpt
    _ = b * (1 - ‖x‖ ^ 2) ^ (-1 + α) := by simp
    _ ≤ 1 * (1 - ‖x‖ ^ 2) ^ (-1 + α) :=
        mul_le_mul_of_nonneg_right hb1 (Real.rpow_pos_of_pos h1mx _).le
    _ = (1 - ‖x‖ ^ 2) ^ (-1 + α) := one_mul _

private theorem mul_integral_one_sub_sq_rpow_le (hN : 1 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : Euc N} (hx : x ∈ Metric.ball 0 1) :
    |lastCoord hN x| *
        (∫ t in (0 : ℝ)..|lastCoord hN x|, (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-1 + α)) ≤
      1 / α := by
  set b : ℝ := |lastCoord hN x|
  have hb0 : 0 ≤ b := abs_nonneg _
  rcases eq_or_lt_of_le hb0 with hb_eq | hb_pos
  · rw [← hb_eq, zero_mul]; positivity
  have hx_sq : ‖x‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg x)).mpr (mem_ball_zero_iff.mp hx)
  have h1mx : 0 < 1 - ‖x‖ ^ 2 := sub_pos.mpr hx_sq
  have hb1 : b ≤ 1 := (abs_lastCoord_le_norm hN x).trans (mem_ball_zero_iff.mp hx).le
  have hsplit : 1 - ‖x‖ ^ 2 = 1 - ‖equatorialProj x‖ ^ 2 - b ^ 2 := by
    rw [norm_sq_eq_equatorialProj_add_lastCoord hN x, ← sq_abs (lastCoord hN x)]; ring
  have hcont_lhs : ContinuousOn (fun t : ℝ ↦ (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-1 + α))
      (Set.Icc 0 b) :=
    (continuousOn_const.sub (continuous_id.pow 2).continuousOn).rpow_const fun t ht ↦ by
      left
      have htsq : t ^ 2 ≤ b ^ 2 := by nlinarith [ht.1, ht.2]
      have hpos : 0 < 1 - ‖equatorialProj x‖ ^ 2 - t ^ 2 := by linarith [h1mx, hsplit, htsq]
      exact hpos.ne'
  have hint_sub : IntervalIntegrable (fun t : ℝ ↦ (b - t) ^ (-1 + α)) volume 0 b := by
    have hr := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := b) (r := -1 + α)
      (by linarith)
    exact (by simpa [sub_self, sub_zero] using hr.comp_sub_left b :
      IntervalIntegrable (fun t : ℝ ↦ (b - t) ^ (-1 + α)) volume b 0).symm
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ b ^ (-1 + α) * (b - t) ^ (-1 + α)) volume 0 b :=
    hint_sub.const_mul _
  have hae : (fun t : ℝ ↦ (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-1 + α)) ≤ᵐ[
      volume.restrict (Set.Icc 0 b)] fun t : ℝ ↦ b ^ (-1 + α) * (b - t) ^ (-1 + α) := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have hne : ∀ᵐ t ∂volume, t ≠ b := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t htb ht
    have hlt : t < b := lt_of_le_of_ne ht.2 htb
    have hbt : 0 < b - t := sub_pos.mpr hlt
    have hprod : b * (b - t) ≤ 1 - ‖equatorialProj x‖ ^ 2 - t ^ 2 := by
      nlinarith [ht.1, hlt, h1mx, hsplit]
    exact (rpow_le_rpow_of_nonpos_vp (mul_pos hb_pos hbt) hprod (by linarith)).trans_eq
      (Real.mul_rpow hb_pos.le hbt.le)
  have hmono : (∫ t in (0 : ℝ)..b, (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-1 + α)) ≤
      ∫ t in (0 : ℝ)..b, b ^ (-1 + α) * (b - t) ^ (-1 + α) :=
    intervalIntegral.integral_mono_ae_restrict hb0 (hcont_lhs.intervalIntegrable_of_Icc hb0)
      hint_rhs hae
  have heval : (∫ t in (0 : ℝ)..b, (b - t) ^ (-1 + α)) = b ^ α / α := by
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-1 + α)) b, sub_self, sub_zero,
      integral_rpow (Or.inl (by linarith)), show (-1 + α) + 1 = α by ring,
      Real.zero_rpow hα0.ne', sub_zero]
  have hb_pow : b ^ (2 * α) ≤ 1 :=
    (Real.rpow_le_rpow hb0 hb1 (by positivity)).trans_eq (Real.one_rpow _)
  calc b * (∫ t in (0 : ℝ)..b, (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-1 + α))
      ≤ b * (∫ t in (0 : ℝ)..b, b ^ (-1 + α) * (b - t) ^ (-1 + α)) :=
        mul_le_mul_of_nonneg_left hmono hb0
    _ = b * (b ^ (-1 + α) * (b ^ α / α)) := by
        rw [intervalIntegral.integral_const_mul, heval]
    _ = (b ^ (1 : ℝ) * b ^ (-1 + α) * b ^ α) / α := by rw [Real.rpow_one]; ring
    _ = b ^ (2 * α) / α := by
        rw [← Real.rpow_add hb_pos, ← Real.rpow_add hb_pos]; congr 2; ring
    _ ≤ 1 / α := div_le_div_of_nonneg_right hb_pow hα0.le

private theorem hasDerivAt_verticalPrimitive_eLast_ball (hN : 1 ≤ N) {g : Euc N → ℝ}
    (hg : ContinuousOn g (Metric.ball 0 1)) {x : Euc N} (hx : x ∈ Metric.ball 0 1) :
    HasDerivAt (fun s : ℝ ↦ verticalPrimitive hN g (x + s • eLast hN)) (g x) 0 := by
  let γ : ℝ → Euc N := equatorialJoin (equatorialProj x)
  have hγ_cont : Continuous γ :=
    continuous_equatorialJoin.comp (continuous_const.prodMk continuous_id)
  let U : Set ℝ := γ ⁻¹' Metric.ball 0 1
  have hU_open : IsOpen U := isOpen_ball.preimage hγ_cont
  have ha_mem : lastCoord hN x ∈ U := by
    change equatorialJoin (equatorialProj x) (lastCoord hN x) ∈ Metric.ball 0 1
    rwa [equatorialJoin_equatorialProj_lastCoord]
  have hg_contU : ContinuousOn (g ∘ γ) U := hg.comp hγ_cont.continuousOn fun _ ht ↦ ht
  have hg_int : IntervalIntegrable (g ∘ γ) volume 0 (lastCoord hN x) :=
    (hg_contU.mono fun _ ht ↦ equatorialJoin_equatorialProj_mem_ball hN hx ht).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (g ∘ γ) (𝓝 (lastCoord hN x)) volume :=
    ⟨U, hU_open.mem_nhds ha_mem, hg_contU.aestronglyMeasurable hU_open.measurableSet⟩
  have hftc := (intervalIntegral.integral_hasStrictDerivAt_right hg_int hmeas
    (hg_contU.continuousAt (hU_open.mem_nhds ha_mem))).hasDerivAt
  have hgx : (g ∘ γ) (lastCoord hN x) = g x := by
    dsimp only [γ, Function.comp_apply]; rw [equatorialJoin_equatorialProj_lastCoord]
  rw [hgx] at hftc
  have hshift : HasDerivAt (fun s : ℝ ↦ lastCoord hN x + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (lastCoord hN x)
  have hcomp := hftc.comp_of_eq 0 hshift (add_zero _).symm
  have hfun : (fun s : ℝ ↦ verticalPrimitive hN g (x + s • eLast hN)) =
      (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, (g ∘ γ) t) ∘ (fun s : ℝ ↦ lastCoord hN x + s) := by
    funext s
    rw [Function.comp_apply, verticalPrimitive_apply]
    have hp : equatorialProj (x + s • eLast hN) = equatorialProj x := by
      rw [← equatorialProjCLM_apply, map_add, map_smul, equatorialProjCLM_apply,
        equatorialProjCLM_apply, equatorialProj_eLast, smul_zero, add_zero]
    have hl : lastCoord hN (x + s • eLast hN) = lastCoord hN x + s := by
      rw [← lastCoordCLM_apply, map_add, map_smul, lastCoordCLM_apply, lastCoordCLM_apply,
        lastCoord_eLast, smul_eq_mul, mul_one]
    rw [hp, hl]; rfl
  rw [hfun]; simpa using hcomp

private theorem fderiv_multiDeriv_verticalPrimitive_eLast (hN : 1 ≤ N) {β : Fin N → ℕ}
    (hβ : β (lastIdx hN) = 0) {w : Euc N → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Metric.ball 0 1))
    {x : Euc N} (hx : x ∈ Metric.ball 0 1) :
    fderiv ℝ (multiDeriv β (verticalPrimitive hN w)) x (eLast hN) = multiDeriv β w x := by
  have hW_sm : ContDiffOn ℝ (⊤ : ℕ∞) (verticalPrimitive hN w) (Metric.ball 0 1) :=
    contDiffOn_ball_verticalPrimitive_of_contDiffOn_top hN hw
  have hmdW_cd : ContDiffOn ℝ 1 (multiDeriv β (verticalPrimitive hN w)) (Metric.ball 0 1) := by
    have hiter : ContDiffOn ℝ 1 (iteratedFDeriv ℝ (multiOrder β) (verticalPrimitive hN w))
        (Metric.ball 0 1) := fun z hz ↦
      ((hW_sm.contDiffAt (isOpen_ball.mem_nhds hz)).iteratedFDeriv_right
        (i := multiOrder β) (m := 1) (by simp)).contDiffWithinAt
    exact ((ContinuousMultilinearMap.apply ℝ _ ℝ
      (multiIndexTuple β)).contDiff.comp_contDiffOn hiter).congr
      fun z _ ↦ multiDeriv_def β _ z
  have hmdw_cont : ContinuousOn (multiDeriv β w) (Metric.ball 0 1) := by
    have hiter : ContinuousOn (iteratedFDeriv ℝ (multiOrder β) w) (Metric.ball 0 1) :=
      (hw.continuousOn_iteratedFDerivWithin (by simp) isOpen_ball.uniqueDiffOn).congr
        fun z hz ↦ (iteratedFDerivWithin_of_isOpen _ isOpen_ball hz).symm
    exact ((ContinuousMultilinearMap.apply ℝ _ ℝ
      (multiIndexTuple β)).continuous.comp_continuousOn hiter).congr
      fun z _ ↦ multiDeriv_def β w z
  have hev : multiDeriv β (verticalPrimitive hN w) =ᶠ[𝓝 x]
      verticalPrimitive hN (multiDeriv β w) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun z hz ↦ by
      rw [verticalPrimitive_apply]
      exact multiDeriv_verticalPrimitive hN hβ (hw.of_le (by simp)) hz
  have hdiff : DifferentiableAt ℝ (verticalPrimitive hN (multiDeriv β w)) x :=
    ((hmdW_cd.differentiableOn one_ne_zero x hx).differentiableAt
      (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq hev.symm
  rw [hev.fderiv_eq, ← deriv_add_smul_eLast_eq_fderiv hN hdiff,
    (hasDerivAt_verticalPrimitive_eLast_ball hN hmdw_cont hx).deriv]

private theorem multiDeriv_verticalPrimitive_le_of_growth (hN : 1 ≤ N) {β : Fin N → ℕ}
    (hβ : β (lastIdx hN) = 0) {w : Euc N → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Metric.ball 0 1))
    {M s : ℝ}
    (hbd : ∀ z ∈ Metric.ball 0 1, |multiDeriv β w z| ≤ M * (1 - ‖z‖ ^ 2) ^ s)
    {x : Euc N} (hx : x ∈ Metric.ball 0 1) :
    |multiDeriv β (verticalPrimitive hN w) x| ≤
      M * ∫ t in (0 : ℝ)..|lastCoord hN x|, (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ s := by
  have hx_sq : ‖x‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg x)).mpr (mem_ball_zero_iff.mp hx)
  have h1mx : 0 < 1 - ‖x‖ ^ 2 := sub_pos.mpr hx_sq
  have hsplit : 1 - ‖x‖ ^ 2 = 1 - ‖equatorialProj x‖ ^ 2 - |lastCoord hN x| ^ 2 := by
    rw [norm_sq_eq_equatorialProj_add_lastCoord hN x, ← sq_abs (lastCoord hN x)]; ring
  have hmd_cont : ContinuousOn (multiDeriv β w) (Metric.ball 0 1) := by
    have hiter : ContinuousOn (iteratedFDeriv ℝ (multiOrder β) w) (Metric.ball 0 1) :=
      (hw.continuousOn_iteratedFDerivWithin (by simp) isOpen_ball.uniqueDiffOn).congr
        fun z hz ↦ (iteratedFDerivWithin_of_isOpen _ isOpen_ball hz).symm
    exact ((ContinuousMultilinearMap.apply ℝ _ ℝ
      (multiIndexTuple β)).continuous.comp_continuousOn hiter).congr
      fun z _ ↦ multiDeriv_def β w z
  have hf_int : IntervalIntegrable
      (fun t : ℝ ↦ multiDeriv β w (equatorialJoin (equatorialProj x) t))
      volume 0 (lastCoord hN x) :=
    (hmd_cont.comp (continuous_equatorialJoin.comp
      (continuous_const.prodMk continuous_id)).continuousOn fun _ ht ↦
      equatorialJoin_equatorialProj_mem_ball hN hx ht).intervalIntegrable
  have hg_cont : ContinuousOn (fun t : ℝ ↦ M * (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ s)
      (Set.Icc 0 |lastCoord hN x|) :=
    continuousOn_const.mul ((continuousOn_const.sub (continuous_id.pow 2).continuousOn).rpow_const
      fun t ht ↦ by
        left
        have htsq : t ^ 2 ≤ |lastCoord hN x| ^ 2 := by nlinarith [ht.1, ht.2]
        have hpos : 0 < 1 - ‖equatorialProj x‖ ^ 2 - t ^ 2 := by
          linarith [h1mx, hsplit, htsq]
        exact hpos.ne')
  rw [multiDeriv_verticalPrimitive hN hβ (hw.of_le (by simp)) hx,
    ← intervalIntegral.integral_const_mul]
  refine abs_integral_zero_le_abs_of_even_bound hf_int
    (hg_cont.intervalIntegrable_of_Icc (abs_nonneg _)) (fun t ↦ by simp) fun t ht ↦ ?_
  have hzt := equatorialJoin_equatorialProj_mem_ball hN hx ht
  have hnorm_z : ‖equatorialJoin (equatorialProj x) t‖ ^ 2 = ‖equatorialProj x‖ ^ 2 + t ^ 2 :=
    norm_sq_equatorialJoin hN _ _
  have h := hbd _ hzt
  rw [hnorm_z, show 1 - (‖equatorialProj x‖ ^ 2 + t ^ 2) = 1 - ‖equatorialProj x‖ ^ 2 - t ^ 2 by
    ring] at h
  exact h

private theorem split_fin_sum_last (hN : 1 ≤ N) (f : Fin N → ℝ) :
    (∑ k : Fin N, f k) = (∑ r : Fin (N - 1), f ⟨r.1, by omega⟩) + f (lastIdx hN) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (lastIdx hN)), add_comm]
  congr 1
  symm
  refine Finset.sum_bij (fun r _ ↦ (⟨r.1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro r _
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    have hv : r.1 = (lastIdx hN).1 := congrArg Fin.val h
    rw [lastIdx_val] at hv
    omega
  · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro k hk
    have hne := (Finset.mem_erase.mp hk).1
    have hlt : k.1 < N - 1 := by
      have : k.1 ≠ N - 1 := fun h ↦ hne (Fin.ext (by rw [lastIdx_val]; exact h))
      omega
    exact ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

/-! ### Part 1: $C^{1+\alpha}(\overline{B})$ Estimate for $W$ -/

private theorem exists_holderNorm_first_eq_deriv_verticalPrimitive_le (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (i : Fin (N - 1)) :
    ∃ C > 0, ∀ {φ w : Euc N → ℝ},
      MemCkHolderClosedBall 1 1 α φ → IsBallDirichletSolution φ w →
        MemCkHolderClosedBall 1 0 α
          (closedBallExt
            (multiDeriv (Pi.single ⟨i.1, by omega⟩ 1) (verticalPrimitive (by omega) w))) ∧
        holderNormOn α (Metric.closedBall 0 1)
          (closedBallExt
            (multiDeriv (Pi.single ⟨i.1, by omega⟩ 1) (verticalPrimitive (by omega) w))) ≤
            C * ckHolderNorm 1 1 α φ := by
  have hN1 : 1 ≤ N := by omega
  let idx : Fin N := ⟨i.1, by omega⟩
  have hidx_ne : idx ≠ lastIdx hN1 := fun h ↦ by
    have := congrArg Fin.val h; rw [lastIdx_val] at this; dsimp [idx] at this; omega
  let β : Fin N → ℕ := Pi.single idx 1
  have hβN : β (lastIdx hN1) = 0 := by simp [β, hidx_ne.symm]
  obtain ⟨Cw, hCw_pos, hCw⟩ := exists_ckHolderNorm_one_ballDirichlet_le hN hα0 hα1
  have hd2_ex : ∀ r : Fin (N - 1), ∃ C > 0, ∀ {φ w : Euc N → ℝ},
      MemCkHolderClosedBall 1 1 α φ → IsBallDirichletSolution φ w →
        ∀ z ∈ Metric.ball 0 1,
          |multiDeriv (β + Pi.single ⟨r.1, by omega⟩ 1) w z| ≤
            C * ckHolderNorm 1 1 α φ * (1 - ‖z‖ ^ 2) ^ (-1 + α) := fun r ↦ by
    have hord2 : multiOrder (β + Pi.single (⟨r.1, by omega⟩ : Fin N) 1) = 2 := by
      simp [β, multiOrder_add, multiOrder_single]
    obtain ⟨Cr, hCr_pos, hCr⟩ := exists_multiDeriv_ballDirichlet_le hN 1 hα0.le
      (β + Pi.single ⟨r.1, by omega⟩ 1) (by rw [hord2]; push_cast; linarith)
    refine ⟨Cr, hCr_pos, fun hφ hw z hz ↦ ?_⟩
    have h := hCr hφ hw z hz
    have hexp : -(multiOrder (β + Pi.single (⟨r.1, by omega⟩ : Fin N) 1) : ℝ) + (1 : ℕ) + α =
        -1 + α := by rw [hord2]; push_cast; ring
    rwa [hexp] at h
  let C_d2 : Fin (N - 1) → ℝ := fun r ↦ (hd2_ex r).choose
  have hC_d2_pos : ∀ r, 0 < C_d2 r := fun r ↦ (hd2_ex r).choose_spec.1
  set M_c : ℝ := (∑ r : Fin (N - 1), C_d2 r) + Cw
  have hM_c_pos : 0 < M_c := by
    have hs : 0 ≤ ∑ r : Fin (N - 1), C_d2 r := Finset.sum_nonneg fun r _ ↦ (hC_d2_pos r).le
    linarith
  set C_tot : ℝ := Cw + (2 / α + 4) * M_c
  refine ⟨C_tot, by positivity, fun {φ w} hφ hw ↦ ?_⟩
  obtain ⟨hw_mem, hw_norm⟩ := hCw hφ hw
  obtain ⟨_, _, hw_cd1, _⟩ := (memCkHolderClosedBall_def 1 1 α w).mp hw_mem
  have hw_sm : ContDiffOn ℝ (⊤ : ℕ∞) w (Metric.ball 0 1) :=
    contDiffOn_ball_of_isBallDirichletSolution hN1 hw
  have hW_sm : ContDiffOn ℝ (⊤ : ℕ∞) (verticalPrimitive hN1 w) (Metric.ball 0 1) :=
    contDiffOn_ball_verticalPrimitive_of_contDiffOn_top hN1 hw_sm
  let g : Euc N → ℝ := multiDeriv β (verticalPrimitive hN1 w)
  have hg_cd : ContDiffOn ℝ 1 g (Metric.ball 0 1) := by
    have hiter : ContDiffOn ℝ 1 (iteratedFDeriv ℝ (multiOrder β) (verticalPrimitive hN1 w))
        (Metric.ball 0 1) := fun z hz ↦
      ((hW_sm.contDiffAt (isOpen_ball.mem_nhds hz)).iteratedFDeriv_right
        (i := multiOrder β) (m := 1) (by simp)).contDiffWithinAt
    exact ((ContinuousMultilinearMap.apply ℝ _ ℝ
      (multiIndexTuple β)).contDiff.comp_contDiffOn hiter).congr fun z _ ↦ multiDeriv_def β _ z
  have hφ_nn : 0 ≤ ckHolderNorm 1 1 α φ := ckHolderNorm_nonneg 1 1 α φ
  -- Bound $|\partial_{x_i} w(z)| \le C_w |\varphi|_{1+\alpha}$ on $B$
  have hdw_bd : ∀ z ∈ Metric.ball 0 1, |multiDeriv β w z| ≤ Cw * ckHolderNorm 1 1 α φ :=
    fun z hz ↦ by
      have hcont := continuousOn_multiDerivWithin β (by simp [β, multiOrder_single]) one_pos hw_cd1
      have hbdd := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1) hcont
      have hsup_le : supNormOn (Metric.closedBall 0 1)
          (multiDerivWithin β w (Metric.closedBall 0 1)) ≤ ckHolderNorm 1 1 α w := by
        rw [ckHolderNorm_one_order_of_pos 1 hα0 w]
        have h1 : supNormOn (Metric.closedBall 0 1) (multiDerivWithin β w (Metric.closedBall 0 1)) ≤
            holderNormOn α (Metric.closedBall 0 1)
              (multiDerivWithin β w (Metric.closedBall 0 1)) := by
          rw [holderNormOn_def]; exact le_add_of_nonneg_right (holderSeminormOn_nonneg _ _ _)
        have h2 : holderNormOn α (Metric.closedBall 0 1)
            (multiDerivWithin β w (Metric.closedBall 0 1)) ≤
            ∑ k : Fin N, holderNormOn α (Metric.closedBall 0 1)
              (multiDerivWithin (Pi.single k 1) w (Metric.closedBall 0 1)) :=
          Finset.single_le_sum (f := fun k : Fin N ↦ holderNormOn α (Metric.closedBall 0 1)
            (multiDerivWithin (Pi.single k 1) w (Metric.closedBall 0 1)))
            (fun _ _ ↦ holderNormOn_nonneg _ _ _) (Finset.mem_univ idx)
        exact (h1.trans h2).trans (le_add_of_nonneg_left (supNormOn_nonneg _ _))
      rw [← multiDerivWithin_closedBall_eq_multiDeriv β w hz]
      exact (abs_le_supNormOn hbdd (ball_subset_closedBall hz)).trans (hsup_le.trans hw_norm)
  -- Pointwise bound $|g(x)| \le C_w |\varphi|_{1+\alpha}$ on $B$
  have hg_bd : ∀ x ∈ Metric.ball 0 1, |g x| ≤ Cw * ckHolderNorm 1 1 α φ := fun x hx ↦ by
    dsimp only [g]
    rw [multiDeriv_verticalPrimitive hN1 hβN (hw_sm.of_le (by simp)) hx]
    have hcont_line : ContinuousOn
        (fun t : ℝ ↦ multiDeriv β w (equatorialJoin (equatorialProj x) t))
        (Set.uIcc 0 (lastCoord hN1 x)) := by
      have hmd_c : ContinuousOn (multiDeriv β w) (Metric.ball 0 1) := by
        have hiter : ContinuousOn (iteratedFDeriv ℝ (multiOrder β) w) (Metric.ball 0 1) :=
          (hw_sm.continuousOn_iteratedFDerivWithin (by simp) isOpen_ball.uniqueDiffOn).congr
            fun z hz ↦ (iteratedFDerivWithin_of_isOpen _ isOpen_ball hz).symm
        exact ((ContinuousMultilinearMap.apply ℝ _ ℝ
          (multiIndexTuple β)).continuous.comp_continuousOn hiter).congr
          fun z _ ↦ multiDeriv_def β w z
      exact hmd_c.comp (continuous_equatorialJoin.comp
        (continuous_const.prodMk continuous_id)).continuousOn fun _ ht ↦
        equatorialJoin_equatorialProj_mem_ball hN1 hx ht
    have hle := abs_integral_zero_le_abs_of_even_bound hcont_line.intervalIntegrable
      intervalIntegrable_const (fun _ ↦ rfl) fun t ht ↦
        hdw_bd _ (equatorialJoin_equatorialProj_mem_ball hN1 hx ht)
    have hb1 : |lastCoord hN1 x| ≤ 1 :=
      (abs_lastCoord_le_norm hN1 x).trans (mem_ball_zero_iff.mp hx).le
    calc |∫ t in (0 : ℝ)..lastCoord hN1 x, multiDeriv β w (equatorialJoin (equatorialProj x) t)|
        ≤ ∫ _t in (0 : ℝ)..|lastCoord hN1 x|, Cw * ckHolderNorm 1 1 α φ := hle
      _ = |lastCoord hN1 x| * (Cw * ckHolderNorm 1 1 α φ) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ 1 * (Cw * ckHolderNorm 1 1 α φ) :=
          mul_le_mul_of_nonneg_right hb1 (mul_nonneg hCw_pos.le hφ_nn)
      _ = Cw * ckHolderNorm 1 1 α φ := one_mul _
  -- Gradient bound $\|\nabla g(x)\| \le M_c |\varphi|_{1+\alpha} (1 - \|x\|^2)^{-1+\alpha}$ on $B$
  have hg_grad : ∀ x ∈ Metric.ball 0 1,
      ‖fderiv ℝ g x‖ ≤ M_c * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := fun x hx ↦ by
    have hx_sq : ‖x‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg x)).mpr (mem_ball_zero_iff.mp hx)
    have h1mx : 0 < 1 - ‖x‖ ^ 2 := sub_pos.mpr hx_sq
    have h1le : (1 : ℝ) ≤ (1 - ‖x‖ ^ 2) ^ (-1 + α) := by
      have h := rpow_le_rpow_of_nonpos_vp h1mx (show 1 - ‖x‖ ^ 2 ≤ 1 by nlinarith [sq_nonneg ‖x‖])
        (p := -1 + α) (by linarith)
      simpa using h
    refine (norm_clm_le_sum_abs_single (fderiv ℝ g x)).trans ?_
    rw [split_fin_sum_last hN1]
    have hW_at : ContDiffAt ℝ (multiOrder β + 1) (verticalPrimitive hN1 w) x :=
      (hW_sm.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds hx)
    have hterm_r : ∀ r : Fin (N - 1),
        |fderiv ℝ g x (EuclideanSpace.single ⟨r.1, by omega⟩ 1)| ≤
          C_d2 r * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := fun r ↦ by
      let rN : Fin N := ⟨r.1, by omega⟩
      have hr_ne : rN ≠ lastIdx hN1 := fun h ↦ by
        have := congrArg Fin.val h; rw [lastIdx_val] at this; dsimp [rN] at this; omega
      have hβrN : (β + (Pi.single rN 1 : Fin N → ℕ)) (lastIdx hN1) = 0 := by
        simp [Pi.add_apply, hβN, hr_ne.symm]
      rw [show fderiv ℝ g x (EuclideanSpace.single rN 1) =
          multiDeriv (β + Pi.single rN 1) (verticalPrimitive hN1 w) x from
          (multiDeriv_add_single β rN hW_at).symm]
      have h1 := multiDeriv_verticalPrimitive_le_of_growth hN1 hβrN hw_sm
        ((hd2_ex r).choose_spec.2 hφ hw) hx
      exact h1.trans (mul_le_mul_of_nonneg_left (integral_one_sub_sq_rpow_le hN1 hα0 hα1 hx)
        (mul_nonneg (hC_d2_pos r).le hφ_nn))
    have hterm_last : |fderiv ℝ g x (EuclideanSpace.single (lastIdx hN1) 1)| ≤
        Cw * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := by
      rw [← eLast_def, fderiv_multiDeriv_verticalPrimitive_eLast hN1 hβN hw_sm hx]
      calc |multiDeriv β w x|
          ≤ Cw * ckHolderNorm 1 1 α φ := hdw_bd x hx
        _ = Cw * ckHolderNorm 1 1 α φ * 1 := (mul_one _).symm
        _ ≤ Cw * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) :=
            mul_le_mul_of_nonneg_left h1le (mul_nonneg hCw_pos.le hφ_nn)
    have hsum_r : (∑ r : Fin (N - 1), |fderiv ℝ g x (EuclideanSpace.single ⟨r.1, by omega⟩ 1)|) ≤
        (∑ r : Fin (N - 1), C_d2 r) * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ hterm_r r
    calc (∑ r : Fin (N - 1), |fderiv ℝ g x (EuclideanSpace.single ⟨r.1, by omega⟩ 1)|) +
            |fderiv ℝ g x (EuclideanSpace.single (lastIdx hN1) 1)|
        ≤ (∑ r : Fin (N - 1), C_d2 r) * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) +
            Cw * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) :=
          add_le_add hsum_r hterm_last
      _ = M_c * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := by dsimp only [M_c]; ring
  obtain ⟨hmem, hbd⟩ := memCkHolderClosedBall_closedBallExt_of_fderiv_growth hα0 hα1
    (mul_nonneg hM_c_pos.le hφ_nn) (mul_nonneg hCw_pos.le hφ_nn) hg_cd hg_bd hg_grad
  exact ⟨hmem, hbd.trans_eq (by dsimp only [C_tot]; ring)⟩

private theorem multiIndexReconstruct_eq_sum_vp {m : ℕ} (c : (Fin N → ℕ) → ℝ) :
    multiIndexReconstruct (N := N) (m := m) c =
      ∑ f : Fin m → Fin N, c (coordHist f) •
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (1 : ℝ)).compContinuousLinearMap
          (fun r ↦ PiLp.proj 2 (fun _ : Fin N ↦ ℝ) (f r)) := by
  ext v
  simp [multiIndexReconstruct_apply, mul_comm]

/-- **$C^{1+\alpha}(\overline{B})$ regularity and a priori norm bound for the vertical primitive
$W$**: for $N \ge 2$ and $\alpha \in (0, 1)$, there exists $C > 0$ depending only on $N$ and
$\alpha$ such that for every $\varphi \in C^{1+\alpha}(\overline{B})$ and $w$ solving
`IsBallDirichletSolution φ w`, we have $W \in C^{1+\alpha}(\overline{B})$ and
$|W|_{1+\alpha,\overline{B}} \le C\,|\varphi|_{1+\alpha,\overline{B}}$. -/
theorem exists_ckHolderNorm_one_verticalPrimitive_le (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {φ w : EuclideanSpace ℝ (Fin N) → ℝ},
      MemCkHolderClosedBall 1 1 α φ → IsBallDirichletSolution φ w →
        MemCkHolderClosedBall 1 1 α (verticalPrimitive (by omega) w) ∧
          ckHolderNorm 1 1 α (verticalPrimitive (by omega) w) ≤ C * ckHolderNorm 1 1 α φ := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨Cw, hCw_pos, hCw⟩ := exists_ckHolderNorm_one_ballDirichlet_le hN hα0 hα1
  obtain ⟨Cemb, hCemb_pos, hemb⟩ := exists_ckHolderNorm_le_of_le (N := N)
    (k₁ := 0) (k₂ := 1) (α₁ := α) (α₂ := α) hα0.le hα1 hα1 (by push_cast; linarith)
  have heq_ex := fun i : Fin (N - 1) ↦
    exists_holderNorm_first_eq_deriv_verticalPrimitive_le hN hα0 hα1 i
  let C_i : Fin (N - 1) → ℝ := fun i ↦ (heq_ex i).choose
  have hC_i_pos : ∀ i, 0 < C_i i := fun i ↦ (heq_ex i).choose_spec.1
  set C_tot : ℝ := Cw + Cemb * Cw + ∑ i : Fin (N - 1), C_i i
  have hC_tot_pos : 0 < C_tot := by
    have hs : 0 ≤ ∑ i : Fin (N - 1), C_i i := Finset.sum_nonneg fun i _ ↦ (hC_i_pos i).le
    have h1 : 0 < Cw + Cemb * Cw := by positivity
    linarith
  refine ⟨C_tot, hC_tot_pos, fun {φ w} hφ hw ↦ ?_⟩
  let S : Set (Euc N) := Metric.closedBall 0 1
  let W : Euc N → ℝ := verticalPrimitive hN1 w
  obtain ⟨hw_mem, hw_norm⟩ := hCw hφ hw
  obtain ⟨hw0_mem, hw0_le⟩ := hemb w hw_mem
  rw [ckHolderNorm_zero_order_of_pos 1 hα0] at hw0_le
  have hw_cont : ContinuousOn w S := ((isBallDirichletSolution_def φ w).mp hw).1
  have hW_cont : ContinuousOn W S := continuousOn_verticalPrimitive hN1 hw_cont
  have hw_sm : ContDiffOn ℝ (⊤ : ℕ∞) w (Metric.ball 0 1) :=
    contDiffOn_ball_of_isBallDirichletSolution hN1 hw
  have hW_sm : ContDiffOn ℝ (⊤ : ℕ∞) W (Metric.ball 0 1) :=
    contDiffOn_ball_verticalPrimitive_of_contDiffOn_top hN1 hw_sm
  have hlast_ball : ∀ x ∈ Metric.ball 0 1, multiDeriv (Pi.single (lastIdx hN1) 1) W x = w x :=
    fun x hx ↦ by
      have hdiff : DifferentiableAt ℝ W x :=
        ((hW_sm.of_le (by simp)).differentiableOn one_ne_zero x hx).differentiableAt
          (isOpen_ball.mem_nhds hx)
      rw [multiDeriv_single, ← eLast_def, ← deriv_add_smul_eLast_eq_fderiv hN1 hdiff,
        (hasDerivAt_verticalPrimitive_eLast hN1 hw_cont hx).deriv]
  have hlast_ext : Set.EqOn (closedBallExt (multiDeriv (Pi.single (lastIdx hN1) 1) W)) w S :=
    eqOn_closedBallExt_of_continuousOn hw_cont fun x hx ↦ (hlast_ball x hx).symm
  have hlast_mem : MemCkHolderClosedBall 1 0 α
      (closedBallExt (multiDeriv (Pi.single (lastIdx hN1) 1) W)) :=
    (memCkHolderClosedBall_congr hlast_ext.symm).mp hw0_mem
  have hderiv_mem : ∀ γ ∈ multiIndicesLe N 1,
      ContinuousOn (closedBallExt (multiDeriv γ W)) S := fun γ hγ ↦ by
    have hord : multiOrder γ ≤ 1 := mem_multiIndicesLe.mp hγ
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hord with h0 | h1
    · have hγ0 : γ = 0 := Finset.mem_singleton.mp
        (multiIndicesEq_zero N ▸ mem_multiIndicesEq.mpr h0)
      subst hγ0
      have heq0 : Set.EqOn (closedBallExt (multiDeriv 0 W)) W S :=
        eqOn_closedBallExt_of_continuousOn hW_cont fun x _ ↦ (multiDeriv_zero W x).symm
      exact hW_cont.congr heq0
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp
        (multiIndicesEq_one_eq_image N ▸ mem_multiIndicesEq.mpr h1)
      by_cases hlt : k.1 < N - 1
      · have hmk := ((heq_ex ⟨k.1, hlt⟩).choose_spec.2 hφ hw).1
        exact ((memCkHolderClosedBall_def 1 0 α _).mp hmk).2.2.1.continuousOn
      · have hk : k = lastIdx hN1 := Fin.ext (by rw [lastIdx_val]; omega)
        subst hk
        exact hw_cont.congr hlast_ext
  let J : Euc N → FormalMultilinearSeries ℝ (Euc N) ℝ := fun x m ↦
    multiIndexReconstruct (m := m) (fun γ ↦ closedBallExt (multiDeriv γ W) x)
  have hJ_c : ∀ m ≤ 1, ContinuousOn (fun x ↦ J x m) S := fun m hm ↦ by
    rw [funext fun x ↦ multiIndexReconstruct_eq_sum_vp _]
    exact continuousOn_finsetSum Finset.univ fun f _ ↦
      (hderiv_mem (coordHist f)
        (mem_multiIndicesLe.mpr ((multiOrder_coordHist f).le.trans hm))).smul
        continuousOn_const
  have hJ_eq : ∀ m ≤ 1, Set.EqOn (fun x ↦ J x m) (iteratedFDeriv ℝ m W) (Metric.ball 0 1) :=
    fun m _ x hx ↦ by
      rw [iteratedFDeriv_eq_multiIndexReconstruct
        ((hW_sm.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp))]
      ext v; simp only [J, multiIndexReconstruct_apply]
      exact Finset.sum_congr rfl fun f _ ↦ by rw [closedBallExt_of_mem_ball _ hx]
  have hW_cd1 : ContDiffOn ℝ 1 W S :=
    (hasFTaylorSeriesUpToOn_closedBall_of_contDiffOn zero_lt_one (hW_sm.of_le (by simp))
      hW_cont hJ_c hJ_eq).contDiffOn
  have heq_md : ∀ k : Fin N,
      Set.EqOn (closedBallExt (multiDeriv (Pi.single k 1) W))
        (multiDerivWithin (Pi.single k 1) W S) S := fun k ↦
    eqOn_closedBallExt_of_continuousOn
      (continuousOn_multiDerivWithin (Pi.single k 1) (by rw [multiOrder_single]) one_pos hW_cd1)
      fun x hx ↦ multiDerivWithin_closedBall_eq_multiDeriv _ W hx
  have hW_mem : MemCkHolderClosedBall 1 1 α W := by
    rw [memCkHolderClosedBall_def]
    refine ⟨hα0.le, hα1, hW_cd1, fun _ γ hγ ↦ ?_⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (multiIndicesEq_one_eq_image N ▸ hγ)
    have hmk : MemCkHolderClosedBall 1 0 α (closedBallExt (multiDeriv (Pi.single k 1) W)) := by
      by_cases hlt : k.1 < N - 1
      · exact ((heq_ex ⟨k.1, hlt⟩).choose_spec.2 hφ hw).1
      · have hk : k = lastIdx hN1 := Fin.ext (by rw [lastIdx_val]; omega)
        subst hk; exact hlast_mem
    exact (memCkHolderClosedBall_zero_iff hα0 hα1).mp
      ((memCkHolderClosedBall_congr (heq_md k)).mp hmk)
  refine ⟨hW_mem, ?_⟩
  rw [ckHolderNorm_one_order_of_pos 1 hα0 W, split_fin_sum_last hN1]
  have hsup_W : supNormOn S W ≤ Cw * ckHolderNorm 1 1 α φ := by
    have hw_bdd := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1) hw_cont
    have hw_sup : supNormOn S w ≤ ckHolderNorm 1 1 α w := by
      rw [ckHolderNorm_one_order_of_pos 1 hα0 w]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ holderNormOn_nonneg _ _ _)
    refine (supNormOn_le_of_forall (supNormOn_nonneg S w) fun x hx ↦ ?_).trans
      (hw_sup.trans hw_norm)
    dsimp only [W]; rw [verticalPrimitive_def]
    have hcont_line : ContinuousOn (fun t : ℝ ↦ w (equatorialJoin (equatorialProj x) t))
        (Set.uIcc 0 (lastCoord hN1 x)) :=
      hw_cont.comp (continuous_equatorialJoin.comp
        (continuous_const.prodMk continuous_id)).continuousOn fun _ ht ↦
        equatorialJoin_equatorialProj_mem_closedBall hN1 hx ht
    have hle := abs_integral_zero_le_abs_of_even_bound hcont_line.intervalIntegrable
      intervalIntegrable_const (fun _ ↦ rfl) fun t ht ↦
        abs_le_supNormOn hw_bdd (equatorialJoin_equatorialProj_mem_closedBall hN1 hx ht)
    have hb1 : |lastCoord hN1 x| ≤ 1 :=
      (abs_lastCoord_le_norm hN1 x).trans (mem_closedBall_zero_iff.mp hx)
    calc |∫ t in (0 : ℝ)..lastCoord hN1 x, w (equatorialJoin (equatorialProj x) t)|
        ≤ ∫ _t in (0 : ℝ)..|lastCoord hN1 x|, supNormOn S w := hle
      _ = |lastCoord hN1 x| * supNormOn S w := by simp
      _ ≤ 1 * supNormOn S w := mul_le_mul_of_nonneg_right hb1 (supNormOn_nonneg S w)
      _ = supNormOn S w := one_mul _
  have hlast_bd : holderNormOn α S (multiDerivWithin (Pi.single (lastIdx hN1) 1) W S) ≤
      Cemb * Cw * ckHolderNorm 1 1 α φ := by
    rw [holderNormOn_congr (heq_md (lastIdx hN1)).symm, holderNormOn_congr hlast_ext]
    exact hw0_le.trans ((mul_le_mul_of_nonneg_left hw_norm hCemb_pos.le).trans_eq (by ring))
  have hsum_bd : (∑ i : Fin (N - 1),
      holderNormOn α S (multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) W S)) ≤
      (∑ i : Fin (N - 1), C_i i) * ckHolderNorm 1 1 α φ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [holderNormOn_congr (heq_md ⟨i.1, by omega⟩).symm]
    exact ((heq_ex i).choose_spec.2 hφ hw).2
  calc supNormOn S W +
        ((∑ i : Fin (N - 1),
            holderNormOn α S (multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) W S)) +
          holderNormOn α S (multiDerivWithin (Pi.single (lastIdx hN1) 1) W S))
      ≤ Cw * ckHolderNorm 1 1 α φ +
          ((∑ i : Fin (N - 1), C_i i) * ckHolderNorm 1 1 α φ +
            Cemb * Cw * ckHolderNorm 1 1 α φ) :=
        add_le_add hsup_W (add_le_add hsum_bd hlast_bd)
    _ = C_tot * ckHolderNorm 1 1 α φ := by dsimp only [C_tot]; ring

/-! ### Part 2: Weighted Equatorial Hessian Estimate for $W$ -/

private theorem exists_weightedEqHessExt_verticalPrimitive_le (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (i j : Fin (N - 1)) :
    ∃ C > 0, ∀ {φ w : Euc N → ℝ},
      MemCkHolderClosedBall 1 1 α φ → IsBallDirichletSolution φ w →
        MemCkHolderClosedBall 1 0 α
          (weightedEqHessExt (by omega) (verticalPrimitive (by omega) w) i j) ∧
        holderNormOn α (Metric.closedBall 0 1)
          (weightedEqHessExt (by omega) (verticalPrimitive (by omega) w) i j) ≤
            C * ckHolderNorm 1 1 α φ := by
  have hN1 : 1 ≤ N := by omega
  let iN : Fin N := ⟨i.1, by omega⟩
  let jN : Fin N := ⟨j.1, by omega⟩
  let γ : Fin N → ℕ := Pi.single iN 1 + Pi.single jN 1
  have hi_ne : iN ≠ lastIdx hN1 := fun h ↦ by
    have := congrArg Fin.val h; rw [lastIdx_val] at this; dsimp [iN] at this; omega
  have hj_ne : jN ≠ lastIdx hN1 := fun h ↦ by
    have := congrArg Fin.val h; rw [lastIdx_val] at this; dsimp [jN] at this; omega
  have hγ_ord : multiOrder γ = 2 := by simp [γ, multiOrder_add, multiOrder_single]
  have hγN : γ (lastIdx hN1) = 0 := by simp [γ, Pi.add_apply, hi_ne.symm, hj_ne.symm]
  obtain ⟨C2, hC2_pos, hC2⟩ := exists_multiDeriv_ballDirichlet_le hN 1 hα0.le γ
    (by rw [hγ_ord]; push_cast; linarith)
  have hd3_ex : ∀ r : Fin (N - 1), ∃ C > 0, ∀ {φ w : Euc N → ℝ},
      MemCkHolderClosedBall 1 1 α φ → IsBallDirichletSolution φ w →
        ∀ z ∈ Metric.ball 0 1,
          |multiDeriv (γ + Pi.single ⟨r.1, by omega⟩ 1) w z| ≤
            C * ckHolderNorm 1 1 α φ * (1 - ‖z‖ ^ 2) ^ (-(1 + (1 - α))) := fun r ↦ by
    have hord3 : multiOrder (γ + Pi.single (⟨r.1, by omega⟩ : Fin N) 1) = 3 := by
      rw [multiOrder_add, hγ_ord, multiOrder_single]
    obtain ⟨Cr, hCr_pos, hCr⟩ := exists_multiDeriv_ballDirichlet_le hN 1 hα0.le
      (γ + Pi.single ⟨r.1, by omega⟩ 1) (by rw [hord3]; push_cast; linarith)
    refine ⟨Cr, hCr_pos, fun hφ hw z hz ↦ ?_⟩
    have h := hCr hφ hw z hz
    have hexp : -(multiOrder (γ + Pi.single (⟨r.1, by omega⟩ : Fin N) 1) : ℝ) + (1 : ℕ) + α =
        -(1 + (1 - α)) := by rw [hord3]; push_cast; ring
    rwa [hexp] at h
  let C_d3 : Fin (N - 1) → ℝ := fun r ↦ (hd3_ex r).choose
  have hC_d3_pos : ∀ r, 0 < C_d3 r := fun r ↦ (hd3_ex r).choose_spec.1
  set K_int : ℝ := (2 : ℝ) ^ (1 - α) / (1 - α)
  have hK_int_pos : 0 < K_int := div_pos (Real.rpow_pos_of_pos two_pos _) (sub_pos.mpr hα1)
  set B₀_c : ℝ := C2 / α
  set M_c : ℝ := (∑ r : Fin (N - 1), C_d3 r) * K_int + 2 * C2
  have hB₀_c_pos : 0 < B₀_c := div_pos hC2_pos hα0
  have hM_c_pos : 0 < M_c := by
    have hs : 0 ≤ (∑ r : Fin (N - 1), C_d3 r) * K_int :=
      mul_nonneg (Finset.sum_nonneg fun r _ ↦ (hC_d3_pos r).le) hK_int_pos.le
    linarith
  set C_tot : ℝ := B₀_c + (2 / α + 4) * M_c
  refine ⟨C_tot, by positivity, fun {φ w} hφ hw ↦ ?_⟩
  let W : Euc N → ℝ := verticalPrimitive hN1 w
  have hw_sm : ContDiffOn ℝ (⊤ : ℕ∞) w (Metric.ball 0 1) :=
    contDiffOn_ball_of_isBallDirichletSolution hN1 hw
  have hW_sm : ContDiffOn ℝ (⊤ : ℕ∞) W (Metric.ball 0 1) :=
    contDiffOn_ball_verticalPrimitive_of_contDiffOn_top hN1 hw_sm
  have hmdW_cd : ContDiffOn ℝ 1 (multiDeriv γ W) (Metric.ball 0 1) := by
    have hiter : ContDiffOn ℝ 1 (iteratedFDeriv ℝ (multiOrder γ) W) (Metric.ball 0 1) :=
      fun z hz ↦ ((hW_sm.contDiffAt (isOpen_ball.mem_nhds hz)).iteratedFDeriv_right
        (i := multiOrder γ) (m := 1) (by simp)).contDiffWithinAt
    exact ((ContinuousMultilinearMap.apply ℝ _ ℝ
      (multiIndexTuple γ)).contDiff.comp_contDiffOn hiter).congr fun z _ ↦ multiDeriv_def γ W z
  let g : Euc N → ℝ := fun x ↦ lastCoord hN1 x * multiDeriv γ W x
  have hg_cd : ContDiffOn ℝ 1 g (Metric.ball 0 1) :=
    (((lastCoordCLM hN1).contDiff.contDiffOn.of_le le_top).mul hmdW_cd).congr fun z _ ↦ by
      change lastCoord hN1 z * multiDeriv γ W z = lastCoordCLM hN1 z * multiDeriv γ W z
      rw [lastCoordCLM_apply]
  have hφ_nn : 0 ≤ ckHolderNorm 1 1 α φ := ckHolderNorm_nonneg 1 1 α φ
  have hC2_bd : ∀ z ∈ Metric.ball 0 1,
      |multiDeriv γ w z| ≤ C2 * ckHolderNorm 1 1 α φ * (1 - ‖z‖ ^ 2) ^ (-1 + α) := fun z hz ↦ by
    have h := hC2 hφ hw z hz
    have hexp : -(multiOrder γ : ℝ) + (1 : ℕ) + α = -1 + α := by rw [hγ_ord]; push_cast; ring
    rwa [hexp] at h
  -- Pointwise bound $|g(x)| \le (C_2 / \alpha) |\varphi|_{1+\alpha}$ on $B$
  have hg_bd : ∀ x ∈ Metric.ball 0 1, |g x| ≤ B₀_c * ckHolderNorm 1 1 α φ := fun x hx ↦ by
    dsimp only [g]; rw [abs_mul]
    have h1 := multiDeriv_verticalPrimitive_le_of_growth hN1 hγN hw_sm hC2_bd hx
    calc |lastCoord hN1 x| * |multiDeriv γ W x|
        ≤ |lastCoord hN1 x| * (C2 * ckHolderNorm 1 1 α φ *
            ∫ t in (0 : ℝ)..|lastCoord hN1 x|,
              (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-1 + α)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = C2 * ckHolderNorm 1 1 α φ * (|lastCoord hN1 x| *
            ∫ t in (0 : ℝ)..|lastCoord hN1 x|,
              (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-1 + α)) := by ring
      _ ≤ C2 * ckHolderNorm 1 1 α φ * (1 / α) :=
          mul_le_mul_of_nonneg_left (mul_integral_one_sub_sq_rpow_le hN1 hα0 hα1 hx)
            (mul_nonneg hC2_pos.le hφ_nn)
      _ = B₀_c * ckHolderNorm 1 1 α φ := by dsimp only [B₀_c]; ring
  -- Gradient bound $\|\nabla g(x)\| \le M_c |\varphi|_{1+\alpha} (1 - \|x\|^2)^{-1+\alpha}$ on $B$
  have hg_grad : ∀ x ∈ Metric.ball 0 1,
      ‖fderiv ℝ g x‖ ≤ M_c * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := fun x hx ↦ by
    have hx_sq : ‖x‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg x)).mpr (mem_ball_zero_iff.mp hx)
    have h1mx : 0 < 1 - ‖x‖ ^ 2 := sub_pos.mpr hx_sq
    have hmdW_diff : DifferentiableAt ℝ (multiDeriv γ W) x :=
      (hmdW_cd.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_ball.mem_nhds hx)
    have hfd_eq : fderiv ℝ g x =
        lastCoord hN1 x • fderiv ℝ (multiDeriv γ W) x + multiDeriv γ W x • lastCoordCLM hN1 := by
      have h1 : HasFDerivAt (fun z ↦ lastCoordCLM hN1 z) (lastCoordCLM hN1) x :=
        (lastCoordCLM hN1).hasFDerivAt
      have hmul := (h1.mul hmdW_diff.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by
          change g z = lastCoordCLM hN1 z * multiDeriv γ W z
          simp only [g, lastCoordCLM_apply])
      simpa only [lastCoordCLM_apply] using hmul.fderiv
    refine (norm_clm_le_sum_abs_single (fderiv ℝ g x)).trans ?_
    rw [split_fin_sum_last hN1]
    have hW_at : ContDiffAt ℝ (multiOrder γ + 1) W x :=
      (hW_sm.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds hx)
    have hterm_r : ∀ r : Fin (N - 1),
        |fderiv ℝ g x (EuclideanSpace.single ⟨r.1, by omega⟩ 1)| ≤
          C_d3 r * K_int * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := fun r ↦ by
      let rN : Fin N := ⟨r.1, by omega⟩
      have hr_ne : rN ≠ lastIdx hN1 := fun h ↦ by
        have := congrArg Fin.val h; rw [lastIdx_val] at this; dsimp [rN] at this; omega
      have hγrN : (γ + (Pi.single rN 1 : Fin N → ℕ)) (lastIdx hN1) = 0 := by
        simp [Pi.add_apply, hγN, hr_ne.symm]
      change |fderiv ℝ g x (EuclideanSpace.single rN 1)| ≤ _
      rw [hfd_eq, add_apply, smul_apply, smul_apply, lastCoordCLM_apply,
        lastCoord_single_ne hN1 hr_ne, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        ← multiDeriv_add_single γ rN hW_at, abs_mul]
      have h1 := multiDeriv_verticalPrimitive_le_of_growth hN1 hγrN hw_sm
        ((hd3_ex r).choose_spec.2 hφ hw) hx
      have h2 := weighted_lastCoord_integral_le hN1 (κ := 1 - α) (sub_pos.mpr hα1) hx
      have hdiv_eq : K_int / (1 - ‖x‖ ^ 2) ^ (1 - α) = K_int * (1 - ‖x‖ ^ 2) ^ (-1 + α) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg h1mx.le, show -(1 - α) = -1 + α by ring]
      rw [hdiv_eq] at h2
      calc |lastCoord hN1 x| * |multiDeriv (γ + Pi.single rN 1) W x|
          ≤ |lastCoord hN1 x| * (C_d3 r * ckHolderNorm 1 1 α φ *
              ∫ t in (0 : ℝ)..|lastCoord hN1 x|,
                (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-(1 + (1 - α)))) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = C_d3 r * ckHolderNorm 1 1 α φ * (|lastCoord hN1 x| *
              ∫ t in (0 : ℝ)..|lastCoord hN1 x|,
                (1 - ‖equatorialProj x‖ ^ 2 - t ^ 2) ^ (-(1 + (1 - α)))) := by ring
        _ ≤ C_d3 r * ckHolderNorm 1 1 α φ * (K_int * (1 - ‖x‖ ^ 2) ^ (-1 + α)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (hC_d3_pos r).le hφ_nn)
        _ = C_d3 r * K_int * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := by ring
    have hterm_last : |fderiv ℝ g x (EuclideanSpace.single (lastIdx hN1) 1)| ≤
        2 * C2 * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := by
      rw [hfd_eq, add_apply, smul_apply, smul_apply, ← eLast_def, lastCoordCLM_apply,
        lastCoord_eLast, smul_eq_mul, smul_eq_mul, mul_one,
        fderiv_multiDeriv_verticalPrimitive_eLast hN1 hγN hw_sm hx]
      have hb1 : |lastCoord hN1 x| ≤ 1 :=
        (abs_lastCoord_le_norm hN1 x).trans (mem_ball_zero_iff.mp hx).le
      have hterm1 : |lastCoord hN1 x * multiDeriv γ w x| ≤
          C2 * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := by
        rw [abs_mul]
        calc |lastCoord hN1 x| * |multiDeriv γ w x|
            ≤ 1 * (C2 * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α)) :=
              mul_le_mul hb1 (hC2_bd x hx) (abs_nonneg _) zero_le_one
          _ = C2 * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := one_mul _
      have hterm2 : |multiDeriv γ W x| ≤
          C2 * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) :=
        (multiDeriv_verticalPrimitive_le_of_growth hN1 hγN hw_sm hC2_bd hx).trans
          (mul_le_mul_of_nonneg_left (integral_one_sub_sq_rpow_le hN1 hα0 hα1 hx)
            (mul_nonneg hC2_pos.le hφ_nn))
      calc |lastCoord hN1 x * multiDeriv γ w x + multiDeriv γ W x|
          ≤ |lastCoord hN1 x * multiDeriv γ w x| + |multiDeriv γ W x| := abs_add_le _ _
        _ ≤ C2 * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) +
              C2 * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := add_le_add hterm1 hterm2
        _ = 2 * C2 * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := by ring
    have hsum_r : (∑ r : Fin (N - 1), |fderiv ℝ g x (EuclideanSpace.single ⟨r.1, by omega⟩ 1)|) ≤
        (∑ r : Fin (N - 1), C_d3 r) * K_int * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ hterm_r r
    calc (∑ r : Fin (N - 1), |fderiv ℝ g x (EuclideanSpace.single ⟨r.1, by omega⟩ 1)|) +
            |fderiv ℝ g x (EuclideanSpace.single (lastIdx hN1) 1)|
        ≤ (∑ r : Fin (N - 1), C_d3 r) * K_int * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) +
            2 * C2 * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) :=
          add_le_add hsum_r hterm_last
      _ = M_c * ckHolderNorm 1 1 α φ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := by dsimp only [M_c]; ring
  obtain ⟨hmem, hbd⟩ := memCkHolderClosedBall_closedBallExt_of_fderiv_growth hα0 hα1
    (mul_nonneg hM_c_pos.le hφ_nn) (mul_nonneg hB₀_c_pos.le hφ_nn) hg_cd hg_bd hg_grad
  rw [weightedEqHessExt_def]
  exact ⟨hmem, hbd.trans_eq (by dsimp only [C_tot]; ring)⟩

/-- **Weighted equatorial Hessian bound for the vertical primitive $W$** (eq. (3.6),
): for $N \ge 2$ and $\alpha \in (0, 1)$, there exists $C > 0$ depending
only on $N$ and $\alpha$ such that for all $\varphi \in C^{1+\alpha}(\overline{B})$ and $w$
solving `IsBallDirichletSolution φ w`, each `weightedEqHessExt _ W i j` lies in
$C^\alpha(\overline{B})$ and $|x_N D^2_{x'} W|_{\alpha,\overline{B}} \le C\,
|\varphi|_{1+\alpha,\overline{B}}$. -/
theorem exists_weightedEqHessHolderNorm_verticalPrimitive_le (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {φ w : EuclideanSpace ℝ (Fin N) → ℝ},
      MemCkHolderClosedBall 1 1 α φ → IsBallDirichletSolution φ w →
        (∀ i j : Fin (N - 1),
          MemCkHolderClosedBall 1 0 α
            (weightedEqHessExt (by omega) (verticalPrimitive (by omega) w) i j)) ∧
        weightedEqHessHolderNorm (by omega) α (verticalPrimitive (by omega) w) ≤
          C * ckHolderNorm 1 1 α φ := by
  have hN1 : 1 ≤ N := by omega
  have hhess_ex := fun i j : Fin (N - 1) ↦
    exists_weightedEqHessExt_verticalPrimitive_le hN hα0 hα1 i j
  let C_h : Fin (N - 1) → Fin (N - 1) → ℝ := fun i j ↦ (hhess_ex i j).choose
  have hC_h_pos : ∀ i j, 0 < C_h i j := fun i j ↦ (hhess_ex i j).choose_spec.1
  set C_tot : ℝ := (∑ i : Fin (N - 1), ∑ j : Fin (N - 1), C_h i j) + 1
  have hC_tot_pos : 0 < C_tot := by
    have hs : 0 ≤ ∑ i : Fin (N - 1), ∑ j : Fin (N - 1), C_h i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hC_h_pos i j).le
    linarith
  refine ⟨C_tot, hC_tot_pos, fun {φ w} hφ hw ↦ ?_⟩
  have hall := fun i j : Fin (N - 1) ↦ (hhess_ex i j).choose_spec.2 hφ hw
  refine ⟨fun i j ↦ (hall i j).1, ?_⟩
  rw [weightedEqHessHolderNorm_def]
  have hsum : (∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
      holderNormOn α (Metric.closedBall 0 1)
        (weightedEqHessExt hN1 (verticalPrimitive hN1 w) i j)) ≤
      (∑ i : Fin (N - 1), ∑ j : Fin (N - 1), C_h i j) * ckHolderNorm 1 1 α φ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ (hall i j).2
  exact hsum.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith)
    (ckHolderNorm_nonneg 1 1 α φ))

/-- **Combined $W$ a priori estimate** (eq. (3.2), ): for $N \ge 2$ and
$\alpha \in (0, 1)$, there exists $C > 0$ depending only on $N$ and $\alpha$ such that whenever
$\varphi \in C^{1+\alpha}(\overline{B})$ and $w$ solves `IsBallDirichletSolution φ w`, the vertical
primitive $W = \mathrm{verticalPrimitive}\,w$ satisfies $W \in C^{1+\alpha}(\overline{B})$,
$\partial_{x_N} W \in C^{1+\alpha}(\overline{B})$, $x_N D^2_{x'} W \in C^\alpha(\overline{B})$,
and $|W|_{1+\alpha,\overline{B}} + |\partial_{x_N} W|_{1+\alpha,\overline{B}} +
|x_N D^2_{x'} W|_{\alpha,\overline{B}} \le C\,|\varphi|_{1+\alpha,\overline{B}}$. -/
theorem exists_verticalPrimitive_apriori_estimate (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {φ w : EuclideanSpace ℝ (Fin N) → ℝ},
      MemCkHolderClosedBall 1 1 α φ → IsBallDirichletSolution φ w →
        MemCkHolderClosedBall 1 1 α (verticalPrimitive (by omega) w) ∧
        MemCkHolderClosedBall 1 1 α
          (partialLastClosedBall (by omega) (verticalPrimitive (by omega) w)) ∧
        (∀ i j : Fin (N - 1),
          MemCkHolderClosedBall 1 0 α
            (weightedEqHessExt (by omega) (verticalPrimitive (by omega) w) i j)) ∧
        ckHolderNorm 1 1 α (verticalPrimitive (by omega) w) +
          ckHolderNorm 1 1 α (partialLastClosedBall (by omega) (verticalPrimitive (by omega) w)) +
          weightedEqHessHolderNorm (by omega) α (verticalPrimitive (by omega) w) ≤
            C * ckHolderNorm 1 1 α φ := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨C1, hC1_pos, hC1⟩ := exists_ckHolderNorm_one_verticalPrimitive_le hN hα0 hα1
  obtain ⟨Cw, hCw_pos, hCw⟩ := exists_ckHolderNorm_one_ballDirichlet_le hN hα0 hα1
  obtain ⟨C2, hC2_pos, hC2⟩ := exists_weightedEqHessHolderNorm_verticalPrimitive_le hN hα0 hα1
  refine ⟨C1 + Cw + C2, by positivity, fun {φ w} hφ hw ↦ ?_⟩
  obtain ⟨hW_mem, hW_bd⟩ := hC1 hφ hw
  obtain ⟨hw_mem, hw_bd⟩ := hCw hφ hw
  obtain ⟨hH_mem, hH_bd⟩ := hC2 hφ hw
  have hpw := (memC1LastClosedBall_verticalPrimitive hN1
    ((isBallDirichletSolution_def φ w).mp hw).1).2
  refine ⟨hW_mem, (memCkHolderClosedBall_congr hpw.symm).mp hw_mem, hH_mem, ?_⟩
  rw [ckHolderNorm_congr hpw]
  linarith

end Papers.arxiv_2212_00413
