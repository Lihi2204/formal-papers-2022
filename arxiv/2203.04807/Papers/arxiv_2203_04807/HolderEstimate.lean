module

/-
Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Formation of
  singularities for a family of 1D quasilinear wave equations", arXiv:2203.04807 (v1),
  https://arxiv.org/abs/2203.04807. Public domain dedication under CC0 1.0
  (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
  https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
  Lean 4; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2203_04807.Basic
public import Papers.arxiv_2203_04807.LpEstimate

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2203_04807.LpIdentity
import Papers.arxiv_2203_04807.Bootstrap
import Papers.arxiv_2203_04807.Blowup

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Space-Time Hölder Continuity and Blow-Up Limit (Section 4.1 & Theorem 1.2)

This module formalizes Section 4.1 and Theorem 1.2 of Yuusuke Sugiyama,
*"Formation of singularities for a family of 1D quasilinear wave equations"* (`arXiv:2203.04807`):

* `integral_abs_rpow_sum_time_le`: integration of the difference conservation identity
  (eq. (4.1)) over $[t_1, t_2] \times (-\infty, x]$ to obtain the uniform
  time-integrated $L^{2/\lambda}$ bound (eq. (4.2)).
* `holderConst`, `spacetime_holder_on_Icc`, `main_holder_and_limit_theorem`: formalization of
  **Theorem 1.2**, proving space-time Hölder continuity of the blow-up solution from Theorem 1.1
  with exponent $1 - \lambda/2$ on $[0, T^*) \times \mathbb{R}$ (eq. (1.8)), unconditional existence
  of the blow-up limit $u^*(x) = \lim_{t \to T^{*-}} u(t, x)$, and spatial Hölder continuity of
  $u^*(x)$ (eq. (1.9)).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Interval

namespace Papers.arxiv_2203_04807

/-! ### 1. Time-integrated $L^{2/\lambda}$ flux bound (eq. (4.2)) -/

section TimeIntegratedLp

private lemma dxt_eq_fderiv2 {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    dxt f t x = fderiv ℝ (fderiv ℝ (uncurry f)) (t, x) (0, 1) (1, 0) := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (uncurry f)) (t, x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ p in 𝓝 (t, x), ContDiffAt ℝ 2 (uncurry f) p := hf.eventually (by norm_num)
  have hA : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry f) p ((1 : ℝ), (0 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (uncurry f)) (t, x))) (t, x) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt).comp (t, x)
      hfd_diff.hasFDerivAt
  have h2 : HasDerivAt (fun y ↦ dt f t y)
      (fderiv ℝ (fderiv ℝ (uncurry f)) (t, x) (0, 1) (1, 0)) x := by
    refine (hA.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun y : ℝ ↦ (t, y)) x := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds hev] with y hy
    have hy' : ContDiffAt ℝ 2 (uncurry f) (t, y) := hy
    rw [dt_apply]
    exact ((hy'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
  rw [dxt_apply, dx_apply, h2.deriv]

private lemma dxx_eq_fderiv2 {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    dxx f t x = fderiv ℝ (fderiv ℝ (uncurry f)) (t, x) (0, 1) (0, 1) := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (uncurry f)) (t, x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ p in 𝓝 (t, x), ContDiffAt ℝ 2 (uncurry f) p := hf.eventually (by norm_num)
  have hA : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry f) p ((0 : ℝ), (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (uncurry f)) (t, x))) (t, x) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt).comp (t, x)
      hfd_diff.hasFDerivAt
  have h2 : HasDerivAt (fun y ↦ dx f t y)
      (fderiv ℝ (fderiv ℝ (uncurry f)) (t, x) (0, 1) (0, 1)) x := by
    refine (hA.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun y : ℝ ↦ (t, y)) x := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds hev] with y hy
    have hy' : ContDiffAt ℝ 2 (uncurry f) (t, y) := hy
    rw [dx_apply]
    exact ((hy'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))).deriv
  rw [dxx_apply, dx_apply, h2.deriv]

private lemma continuousOn_dxt_holder {f : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    ContinuousOn (uncurry (dxt f)) (I ×ˢ univ) := by
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (uncurry f)) p (0, 1) (1, 0)) (I ×ˢ univ) := by
    intro p hp
    have h2 : ContDiffAt ℝ 2 (uncurry f) p := hf p.1 hp.1 p.2
    have hfd2 : ContinuousAt (fderiv ℝ (fderiv ℝ (uncurry f))) p :=
      ((h2.fderiv_right (m := 1) (by norm_num)).fderiv_right
        (m := 0) (by norm_num)).continuousAt
    have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (uncurry f)) q (0, 1)) p :=
      hfd2.clm_apply continuousAt_const
    have h_eval : ContinuousAt
        (fun q : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (uncurry f)) q (0, 1) (1, 0)) p :=
      h1.clm_apply continuousAt_const
    exact h_eval.continuousWithinAt
  exact hcont.congr fun p hp ↦ dxt_eq_fderiv2 (hf p.1 hp.1 p.2)

private lemma continuousOn_dxx_holder {f : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    ContinuousOn (uncurry (dxx f)) (I ×ˢ univ) := by
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (uncurry f)) p (0, 1) (0, 1)) (I ×ˢ univ) := by
    intro p hp
    have h2 : ContDiffAt ℝ 2 (uncurry f) p := hf p.1 hp.1 p.2
    have hfd2 : ContinuousAt (fderiv ℝ (fderiv ℝ (uncurry f))) p :=
      ((h2.fderiv_right (m := 1) (by norm_num)).fderiv_right
        (m := 0) (by norm_num)).continuousAt
    have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (uncurry f)) q (0, 1)) p :=
      hfd2.clm_apply continuousAt_const
    have h_eval : ContinuousAt
        (fun q : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (uncurry f)) q (0, 1) (0, 1)) p :=
      h1.clm_apply continuousAt_const
    exact h_eval.continuousWithinAt
  exact hcont.congr fun p hp ↦ dxx_eq_fderiv2 (hf p.1 hp.1 p.2)

private lemma continuousOn_dx_riemannR_of_sol {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hsol : IsClassicalWaveSol c lam I u) :
    ContinuousOn (uncurry (dx (riemannR c u))) (I ×ˢ univ) := by
  have hdxt := continuousOn_dxt_holder hsol.contDiffAt_u
  have hdxx := continuousOn_dxx_holder hsol.contDiffAt_u
  have hdxu := continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u
  have hc' := continuousOn_deriv_c_comp hsol
  have hc := hsol.continuousOn_c_comp
  refine ((hdxt.add ((hc'.mul hdxu).mul hdxu)).add (hc.mul hdxx)).congr fun p hp ↦ ?_
  have hu := hsol.contDiffAt_u p.1 hp.1 p.2
  have hcc := hsol.contDiffAt_c p.1 hp.1 p.2
  have h1 := hasDerivAt_dxt_of_contDiffAt hu
  have h2 :
      HasDerivAt (fun y ↦ c (u p.1 y) * dx u p.1 y)
        (deriv c (u p.1 p.2) * dx u p.1 p.2 * dx u p.1 p.2 + c (u p.1 p.2) * dxx u p.1 p.2)
        p.2 :=
    ((hcc.differentiableAt (by norm_num)).hasDerivAt.comp p.2
      (hasDerivAt_dx_of_contDiffAt (hu.of_le (by norm_num)))).mul
      (hasDerivAt_dxx_of_contDiffAt hu)
  dsimp only [uncurry, Pi.add_apply, Pi.mul_apply]
  rw [dx_apply]
  simp only [riemannR_apply]
  convert (h1.add h2).deriv using 1
  ring

private lemma continuousOn_dx_riemannS_of_sol {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hsol : IsClassicalWaveSol c lam I u) :
    ContinuousOn (uncurry (dx (riemannS c u))) (I ×ˢ univ) := by
  have hdxt := continuousOn_dxt_holder hsol.contDiffAt_u
  have hdxx := continuousOn_dxx_holder hsol.contDiffAt_u
  have hdxu := continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u
  have hc' := continuousOn_deriv_c_comp hsol
  have hc := hsol.continuousOn_c_comp
  refine ((hdxt.sub ((hc'.mul hdxu).mul hdxu)).sub (hc.mul hdxx)).congr fun p hp ↦ ?_
  have hu := hsol.contDiffAt_u p.1 hp.1 p.2
  have hcc := hsol.contDiffAt_c p.1 hp.1 p.2
  have h1 := hasDerivAt_dxt_of_contDiffAt hu
  have h2 :
      HasDerivAt (fun y ↦ c (u p.1 y) * dx u p.1 y)
        (deriv c (u p.1 p.2) * dx u p.1 p.2 * dx u p.1 p.2 + c (u p.1 p.2) * dxx u p.1 p.2)
        p.2 :=
    ((hcc.differentiableAt (by norm_num)).hasDerivAt.comp p.2
      (hasDerivAt_dx_of_contDiffAt (hu.of_le (by norm_num)))).mul
      (hasDerivAt_dxx_of_contDiffAt hu)
  dsimp only [uncurry, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  rw [dx_apply]
  simp only [riemannS_apply]
  convert (h1.sub h2).deriv using 1
  ring

private lemma dx_flux_sum_eq {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {p t x : ℝ} (hp : 2 ≤ p) (hsol : IsClassicalWaveSol c lam I u)
    (ht : t ∈ I) :
    dx (fun s y ↦ c (u s y) * (|riemannS c u s y| ^ p + |riemannR c u s y| ^ p)) t x =
      deriv c (u t x) * dx u t x * (|riemannS c u t x| ^ p + |riemannR c u t x| ^ p) +
        c (u t x) * (p * |riemannS c u t x| ^ (p - 2) * riemannS c u t x * dx (riemannS c u) t x +
          p * |riemannR c u t x| ^ (p - 2) * riemannR c u t x * dx (riemannR c u) t x) := by
  have hu := hsol.contDiffAt_u t ht x
  have hcc := hsol.contDiffAt_c t ht x
  have hc_x : HasDerivAt (fun y ↦ c (u t y)) (deriv c (u t x) * dx u t x) x :=
    (hcc.differentiableAt (by norm_num)).hasDerivAt.comp x
      (hasDerivAt_dx_of_contDiffAt (hu.of_le (by norm_num)))
  have hS_x : HasDerivAt (fun y ↦ |riemannS c u t y| ^ p)
      (p * |riemannS c u t x| ^ (p - 2) * riemannS c u t x * dx (riemannS c u) t x) x :=
    hasDerivAt_comp_abs_rpow hp (hasDerivAt_dx_of_contDiffAt (contDiffAt_riemannS hu hcc))
  have hR_x : HasDerivAt (fun y ↦ |riemannR c u t y| ^ p)
      (p * |riemannR c u t x| ^ (p - 2) * riemannR c u t x * dx (riemannR c u) t x) x :=
    hasDerivAt_comp_abs_rpow hp (hasDerivAt_dx_of_contDiffAt (contDiffAt_riemannR hu hcc))
  have hmul := hc_x.mul (hS_x.add hR_x)
  change HasDerivAt (fun y ↦ c (u t y) * (|riemannS c u t y| ^ p + |riemannR c u t y| ^ p)) _ x
    at hmul
  rw [dx_apply]
  exact hmul.deriv

private lemma hasDerivAt_flux_sum_space {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {p t x : ℝ} (hp : 2 ≤ p) (hsol : IsClassicalWaveSol c lam I u)
    (ht : t ∈ I) :
    HasDerivAt (fun y ↦ c (u t y) * (|riemannS c u t y| ^ p + |riemannR c u t y| ^ p))
      (dx (fun s y ↦ c (u s y) * (|riemannS c u s y| ^ p + |riemannR c u s y| ^ p)) t x) x := by
  have hu := hsol.contDiffAt_u t ht x
  have hcc := hsol.contDiffAt_c t ht x
  have hc_x : HasDerivAt (fun y ↦ c (u t y)) (deriv c (u t x) * dx u t x) x :=
    (hcc.differentiableAt (by norm_num)).hasDerivAt.comp x
      (hasDerivAt_dx_of_contDiffAt (hu.of_le (by norm_num)))
  have hS_x : HasDerivAt (fun y ↦ |riemannS c u t y| ^ p)
      (p * |riemannS c u t x| ^ (p - 2) * riemannS c u t x * dx (riemannS c u) t x) x :=
    hasDerivAt_comp_abs_rpow hp (hasDerivAt_dx_of_contDiffAt (contDiffAt_riemannS hu hcc))
  have hR_x : HasDerivAt (fun y ↦ |riemannR c u t y| ^ p)
      (p * |riemannR c u t x| ^ (p - 2) * riemannR c u t x * dx (riemannR c u) t x) x :=
    hasDerivAt_comp_abs_rpow hp (hasDerivAt_dx_of_contDiffAt (contDiffAt_riemannR hu hcc))
  have hmul := hc_x.mul (hS_x.add hR_x)
  change HasDerivAt (fun y ↦ c (u t y) * (|riemannS c u t y| ^ p + |riemannR c u t y| ^ p)) _ x
    at hmul
  rwa [dx_flux_sum_eq hp hsol ht]

private def holderRhs (c : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  (1 / 2 - lam / 4) * (deriv c (u s y) / c (u s y)) *
    riemannR c u s y * riemannS c u s y * (riemannS c u s y - riemannR c u s y) *
    (|riemannR c u s y| ^ (2 / lam - 2) + |riemannS c u s y| ^ (2 / lam - 2))

private lemma rhs_pointwise_le {lam c₀ c₁ M_R d R S : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hd : |d| ≤ 4 * c₁ / c₀) (hR : |R| ≤ M_R) :
    (1 / 2 - lam / 4) * d * R * S * (S - R) *
        (|R| ^ (2 / lam - 2) + |S| ^ (2 / lam - 2)) ≤
      (8 * c₁ / c₀) * M_R * (|R| ^ (2 / lam) + |S| ^ (2 / lam)) := by
  have hp : 2 ≤ 2 / lam := two_le_two_div hlam0 hlam1
  have h1 := le_abs_self ((1 / 2 - lam / 4) * d * R * S * (S - R) *
    (|R| ^ (2 / lam - 2) + |S| ^ (2 / lam - 2)))
  have h2 :
      |(1 / 2 - lam / 4) * d * R * S * (S - R) *
        (|R| ^ (2 / lam - 2) + |S| ^ (2 / lam - 2))| =
      |1 / 2 - lam / 4| * |d| *
        |R * S * (S - R) * (|R| ^ (2 / lam - 2) + |S| ^ (2 / lam - 2))| := by
    simp only [abs_mul, mul_assoc]
  have hlam_abs : |1 / 2 - lam / 4| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hpt := (abs_mul_mul_sub_abs_rpow_add_le R S hp).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by positivity))
      (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)))
  have hprod :
      |1 / 2 - lam / 4| * |d| *
        |R * S * (S - R) * (|R| ^ (2 / lam - 2) + |S| ^ (2 / lam - 2))| ≤
      (1 / 2) * (4 * c₁ / c₀) * (4 * M_R * (|R| ^ (2 / lam) + |S| ^ (2 / lam))) := by
    gcongr
  have hring : (1 / 2) * (4 * c₁ / c₀) * (4 * M_R * (|R| ^ (2 / lam) + |S| ^ (2 / lam))) =
      (8 * c₁ / c₀) * M_R * (|R| ^ (2 / lam) + |S| ^ (2 / lam)) := by
    ring
  linarith

private lemma holderRhs_pointwise_le {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {lam c₀ c₁ M_R s y : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hd : |deriv c (u s y) / c (u s y)| ≤ 4 * c₁ / c₀)
    (hR : |riemannR c u s y| ≤ M_R) :
    holderRhs c lam u s y ≤
      (8 * c₁ / c₀) * M_R *
        (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) :=
  rhs_pointwise_le hlam0 hlam1 hc₀ hc₁ hd hR

private lemma energy_sub_integral_le {c : ℝ → ℝ} {lam T' C₂_E s x₀ x : ℝ} {u : ℝ → ℝ → ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hT' : 0 < T')
    (hsol : IsClassicalWaveSol c lam (Icc 0 T') u)
    (hsupp : ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Icc 0 T', ∀ z : ℝ, M ≤ |z| → u r z = 0)
    (hE_bdd : ∀ r ∈ Icc 0 T', riemannLpEnergy c u (2 / lam) r ≤ C₂_E)
    (hs : s ∈ Icc 0 T') (hx₀_le : x₀ ≤ x) :
    (∫ y in x₀..x, (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam))) ≤ C₂_E := by
  have hp : 2 ≤ 2 / lam := two_le_two_div hlam0 hlam1
  have hp0 : 0 < 2 / lam := by linarith
  obtain ⟨M₀, hM₀pos, hM₀⟩ := hsupp
  let B_s : ℝ := max (|x₀| + 1) (max (|x| + 1) (M₀ + 1))
  have hBs_pos : 0 < B_s := by
    have h1 := le_max_right (|x| + 1) (M₀ + 1)
    have h2 := le_max_right (|x₀| + 1) (max (|x| + 1) (M₀ + 1))
    linarith
  have hM_le_Bs : ∀ r ∈ Icc 0 T', ∀ z : ℝ, B_s ≤ |z| → u r z = 0 := fun r hr z hz ↦ by
    have h1 := le_max_right (|x| + 1) (M₀ + 1)
    have h2 := le_max_right (|x₀| + 1) (max (|x| + 1) (M₀ + 1))
    exact hM₀ r hr z (by linarith)
  have hx₀_ge : -B_s ≤ x₀ :=
    (abs_le.mp (by linarith [le_max_left (|x₀| + 1) (max (|x| + 1) (M₀ + 1))])).1
  have hx_abs : |x| ≤ B_s := by
    have h1 := le_max_left (|x| + 1) (M₀ + 1)
    have h2 := le_max_right (|x₀| + 1) (max (|x| + 1) (M₀ + 1))
    linarith
  have hx_le_Bs : x ≤ B_s := (abs_le.mp hx_abs).2
  have hE_eq := riemannLpEnergy_eq_intervalIntegral hp0 hT' hBs_pos hsol hM_le_Bs hs
  have hRS_cont : ContinuousOn
      (fun y ↦ |riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam))
      (Icc (-B_s) B_s) :=
    (((continuousOn_riemannR_of_sol hsol).comp
      ((continuousOn_const (c := s)).prodMk continuousOn_id)
      fun y _ ↦ ⟨hs, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).add
      (((continuousOn_riemannS_of_sol hsol).comp
        ((continuousOn_const (c := s)).prodMk continuousOn_id)
        fun y _ ↦ ⟨hs, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le)
  have h1 :
      (∫ y in x₀..x, (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam))) ≤
        ∫ y in (-B_s)..B_s,
          (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) :=
    intervalIntegral.integral_mono_interval hx₀_ge hx₀_le hx_le_Bs
      (ae_of_all _ fun y ↦
        add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
      (hRS_cont.intervalIntegrable_of_Icc (by linarith))
  rw [← hE_eq] at h1
  exact h1.trans (hE_bdd s hs)

private lemma holderRhs_inner_integral_le {c : ℝ → ℝ} {lam T' c₀ c₁ M_R C₂_E s x₀ x : ℝ}
    {u : ℝ → ℝ → ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hT' : 0 < T')
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hMR : 0 ≤ M_R)
    (hsol : IsClassicalWaveSol c lam (Icc 0 T') u)
    (hsupp : ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Icc 0 T', ∀ z : ℝ, M ≤ |z| → u r z = 0)
    (hc_bdd : ∀ r ∈ Icc 0 T', ∀ z : ℝ,
      (1 / 2) * c₀ ≤ c (u r z) ∧ |deriv c (u r z) / c (u r z)| ≤ 4 * c₁ / c₀)
    (hR_bdd : ∀ r ∈ Icc 0 T', ∀ z : ℝ, |riemannR c u r z| ≤ M_R)
    (hE_bdd : ∀ r ∈ Icc 0 T', riemannLpEnergy c u (2 / lam) r ≤ C₂_E)
    (hs' : s ∈ Icc 0 T') (hx₀_le : x₀ ≤ x)
    (hrhs_y_cont : ContinuousOn (fun y ↦ holderRhs c lam u s y) (Icc x₀ x)) :
    (∫ y in x₀..x, holderRhs c lam u s y) ≤ (8 * c₁ / c₀) * M_R * C₂_E := by
  have hp : 2 ≤ 2 / lam := two_le_two_div hlam0 hlam1
  have hp0 : 0 < 2 / lam := by linarith
  have hdom_cont : ContinuousOn
      (fun y ↦
        (8 * c₁ / c₀) * M_R *
          (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)))
      (Icc x₀ x) :=
    continuousOn_const.mul
      ((((continuousOn_riemannR_of_sol hsol).comp
        ((continuousOn_const (c := s)).prodMk continuousOn_id)
        fun y _ ↦ ⟨hs', mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).add
        (((continuousOn_riemannS_of_sol hsol).comp
          ((continuousOn_const (c := s)).prodMk continuousOn_id)
          fun y _ ↦ ⟨hs', mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le))
  have hmono_y :
      (∫ y in x₀..x, holderRhs c lam u s y) ≤
        ∫ y in x₀..x,
          (8 * c₁ / c₀) * M_R *
            (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) :=
    intervalIntegral.integral_mono_on hx₀_le
      (hrhs_y_cont.intervalIntegrable_of_Icc hx₀_le)
      (hdom_cont.intervalIntegrable_of_Icc hx₀_le)
      (fun y _ ↦ holderRhs_pointwise_le hlam0 hlam1 hc₀ hc₁
        (hc_bdd s hs' y).2 (hR_bdd s hs' y))
  calc (∫ y in x₀..x, holderRhs c lam u s y)
      ≤ ∫ y in x₀..x,
          (8 * c₁ / c₀) * M_R *
            (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) := hmono_y
    _ = (8 * c₁ / c₀) * M_R *
          ∫ y in x₀..x, (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (8 * c₁ / c₀) * M_R * C₂_E :=
        mul_le_mul_of_nonneg_left
          (energy_sub_integral_le hlam0 hlam1 hT' hsol hsupp hE_bdd hs' hx₀_le)
          (by positivity)

private lemma double_integral_le_of_inner_le {g : ℝ → ℝ → ℝ} {t₁ t₂ T_b x₀ x B : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂_Tb : t₂ ≤ T_b) (hx₀_le : x₀ ≤ x) (hB : 0 ≤ B)
    (hg_sw : ContinuousOn (uncurry fun y s ↦ g s y) (Icc x₀ x ×ˢ Icc t₁ t₂))
    (hinner : ∀ s ∈ Icc t₁ t₂, (∫ y in x₀..x, g s y) ≤ B) :
    (∫ s in t₁..t₂, ∫ y in x₀..x, g s y) ≤ T_b * B := by
  have hg_s_cont : ContinuousOn (fun s ↦ ∫ y in x₀..x, g s y) (Icc t₁ t₂) :=
    intervalIntegral.continuousOn_integral_of_continuousOn hg_sw
      continuousOn_const continuousOn_const
      (fun _ _ ↦ left_mem_Icc.mpr hx₀_le) (fun _ _ ↦ right_mem_Icc.mpr hx₀_le)
  calc (∫ s in t₁..t₂, ∫ y in x₀..x, g s y)
      ≤ ∫ _ in t₁..t₂, B :=
        intervalIntegral.integral_mono_on ht₁₂
          (hg_s_cont.intervalIntegrable_of_Icc ht₁₂) intervalIntegrable_const hinner
    _ = (t₂ - t₁) * B := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ T_b * B :=
        mul_le_mul_of_nonneg_right (by linarith [ht₁, ht₂_Tb]) hB

/-- **Time-integrated $L^{2/\lambda}$ estimate (eq. (4.2))**: integrating the
difference conservation identity (eq. (4.1)) over `[t₁, t₂] × (-∞, x]` yields
$$\int_{t_1}^{t_2} \left(|R(s, x)|^{2/\lambda} + |S(s, x)|^{2/\lambda}\right)\,ds \le
  \frac{4}{c_0 \lambda}\left(2 + \frac{8 c_1}{c_0} M_R T_b\right) C_{2,E}$$
uniformly in `0 ≤ t₁ ≤ t₂ ≤ T'` and `x ∈ ℝ`, where `|R| ≤ M_R`. -/
theorem integral_abs_rpow_sum_time_le {c : ℝ → ℝ} {lam T' T_b c₀ c₁ M_R C₂_E t₁ t₂ x : ℝ}
    {u : ℝ → ℝ → ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hT' : 0 < T') (hT'_le : T' ≤ T_b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hMR : 0 ≤ M_R) (hC2 : 0 ≤ C₂_E)
    (hsol : IsClassicalWaveSol c lam (Icc 0 T') u)
    (hsupp : ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc 0 T', ∀ z : ℝ, M ≤ |z| → u s z = 0)
    (hc_bdd : ∀ s ∈ Icc 0 T', ∀ z : ℝ,
      (1 / 2) * c₀ ≤ c (u s z) ∧ |deriv c (u s z) / c (u s z)| ≤ 4 * c₁ / c₀)
    (hR_bdd : ∀ s ∈ Icc 0 T', ∀ z : ℝ, |riemannR c u s z| ≤ M_R)
    (hE_bdd : ∀ s ∈ Icc 0 T', riemannLpEnergy c u (2 / lam) s ≤ C₂_E)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T') :
    (∫ s in t₁..t₂, (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam))) ≤
      (4 / (c₀ * lam)) * (2 + (8 * c₁ / c₀) * M_R * T_b) * C₂_E := by
  have hp : 2 ≤ 2 / lam := two_le_two_div hlam0 hlam1
  have hp0 : 0 < 2 / lam := by linarith
  have hpne : (2 / lam) ≠ 0 := hp0.ne'
  have hsub_t : Icc t₁ t₂ ⊆ Icc 0 T' := fun s hs ↦ ⟨ht₁.trans hs.1, hs.2.trans ht₂⟩
  obtain ⟨M₀, hM₀pos, hM₀⟩ := hsupp
  let M : ℝ := M₀ + 1
  have hMpos : 0 < M := by linarith
  have hM : ∀ s ∈ Icc 0 T', ∀ z : ℝ, M ≤ |z| → u s z = 0 := fun s hs z hz ↦
    hM₀ s hs z (by linarith)
  let x₀ : ℝ := min (-M) x
  have hx₀_le : x₀ ≤ x := min_le_right _ _
  have hx₀_abs : M ≤ |x₀| := by
    have : x₀ ≤ -M := min_le_left _ _
    exact le_abs.mpr (Or.inr (by linarith))
  have hvan_x₀ : ∀ s ∈ Icc 0 T', riemannR c u s x₀ = 0 ∧ riemannS c u s x₀ = 0 := fun s hs ↦
    riemann_vanish_of_abs_ge hsol hM hT' hs hx₀_abs
  let g_diff : ℝ → ℝ → ℝ := fun s y ↦
    |riemannS c u s y| ^ (2 / lam) - |riemannR c u s y| ^ (2 / lam)
  let flux_sum : ℝ → ℝ → ℝ := fun s y ↦
    c (u s y) * (|riemannS c u s y| ^ (2 / lam) + |riemannR c u s y| ^ (2 / lam))
  let rhs : ℝ → ℝ → ℝ := holderRhs c lam u
  have hswap : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1)) := continuous_snd.prodMk continuous_fst
  have hmaps : MapsTo (fun q : ℝ × ℝ ↦ (q.2, q.1)) (Icc x₀ x ×ˢ Icc t₁ t₂) (Icc 0 T' ×ˢ univ) :=
    fun q hq ↦ ⟨hsub_t hq.2, mem_univ _⟩
  have hR_sw : ContinuousOn (fun q : ℝ × ℝ ↦ riemannR c u q.2 q.1) (Icc x₀ x ×ˢ Icc t₁ t₂) :=
    (continuousOn_riemannR_of_sol hsol).comp hswap.continuousOn hmaps
  have hS_sw : ContinuousOn (fun q : ℝ × ℝ ↦ riemannS c u q.2 q.1) (Icc x₀ x ×ˢ Icc t₁ t₂) :=
    (continuousOn_riemannS_of_sol hsol).comp hswap.continuousOn hmaps
  have hc_sw : ContinuousOn (fun q : ℝ × ℝ ↦ c (u q.2 q.1)) (Icc x₀ x ×ˢ Icc t₁ t₂) :=
    hsol.continuousOn_c_comp.comp hswap.continuousOn hmaps
  have hc'_sw : ContinuousOn (fun q : ℝ × ℝ ↦ deriv c (u q.2 q.1)) (Icc x₀ x ×ˢ Icc t₁ t₂) :=
    (continuousOn_deriv_c_comp hsol).comp hswap.continuousOn hmaps
  have hdxu_sw : ContinuousOn (fun q : ℝ × ℝ ↦ dx u q.2 q.1) (Icc x₀ x ×ˢ Icc t₁ t₂) :=
    (continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u).comp hswap.continuousOn hmaps
  have hdxR_sw : ContinuousOn (fun q : ℝ × ℝ ↦ dx (riemannR c u) q.2 q.1)
      (Icc x₀ x ×ˢ Icc t₁ t₂) :=
    (continuousOn_dx_riemannR_of_sol hsol).comp hswap.continuousOn hmaps
  have hdxS_sw : ContinuousOn (fun q : ℝ × ℝ ↦ dx (riemannS c u) q.2 q.1)
      (Icc x₀ x ×ˢ Icc t₁ t₂) :=
    (continuousOn_dx_riemannS_of_sol hsol).comp hswap.continuousOn hmaps
  have hq_nn : 0 ≤ 2 / lam - 2 := by linarith
  have hrhs_sw : ContinuousOn (uncurry fun y s ↦ rhs s y) (Icc x₀ x ×ˢ Icc t₁ t₂) :=
    (((((continuousOn_const.mul (hc'_sw.div hc_sw
        fun q hq ↦ by linarith [(hc_bdd q.2 (hsub_t hq.2) q.1).1])).mul
      hR_sw).mul hS_sw).mul (hS_sw.sub hR_sw)).mul
      ((hR_sw.norm.rpow_const fun _ _ ↦ Or.inr hq_nn).add
        (hS_sw.norm.rpow_const fun _ _ ↦ Or.inr hq_nn)))
  have hdx_flux_sw : ContinuousOn (uncurry fun y s ↦ dx flux_sum s y)
      (Icc x₀ x ×ˢ Icc t₁ t₂) := by
    have hcont_expr :
        ContinuousOn (fun q : ℝ × ℝ ↦
          deriv c (u q.2 q.1) * dx u q.2 q.1 *
              (|riemannS c u q.2 q.1| ^ (2 / lam) + |riemannR c u q.2 q.1| ^ (2 / lam)) +
            c (u q.2 q.1) *
              ((2 / lam) * |riemannS c u q.2 q.1| ^ (2 / lam - 2) * riemannS c u q.2 q.1 *
                  dx (riemannS c u) q.2 q.1 +
                (2 / lam) * |riemannR c u q.2 q.1| ^ (2 / lam - 2) * riemannR c u q.2 q.1 *
                  dx (riemannR c u) q.2 q.1)) (Icc x₀ x ×ˢ Icc t₁ t₂) :=
      ((hc'_sw.mul hdxu_sw).mul
        ((hS_sw.norm.rpow_const fun _ _ ↦ Or.inr hp0.le).add
          (hR_sw.norm.rpow_const fun _ _ ↦ Or.inr hp0.le))).add
        (hc_sw.mul
          ((((continuousOn_const.mul (hS_sw.norm.rpow_const fun _ _ ↦ Or.inr hq_nn)).mul
            hS_sw).mul hdxS_sw).add
            (((continuousOn_const.mul (hR_sw.norm.rpow_const fun _ _ ↦ Or.inr hq_nn)).mul
              hR_sw).mul hdxR_sw)))
    refine hcont_expr.congr fun q hq ↦ ?_
    dsimp only [uncurry, flux_sum]
    exact dx_flux_sum_eq hp hsol (hsub_t hq.2) (x := q.1)
  have hpde : ∀ s ∈ Icc 0 T', ∀ y : ℝ, dt g_diff s y = (2 / lam) * rhs s y - dx flux_sum s y := by
    intro s hs y
    have hcons := flux_diff_conservation hlam0 hlam1 hsol hs
      (by linarith [(hc_bdd s hs y).1]) (x := y)
    change (1 / (2 / lam)) * (dt g_diff s y + dx flux_sum s y) = rhs s y at hcons
    have hmul := congrArg (fun z ↦ (2 / lam) * z) hcons
    have hcancel : (2 / lam) * ((1 / (2 / lam)) * (dt g_diff s y + dx flux_sum s y)) =
        dt g_diff s y + dx flux_sum s y := by field_simp [hpne]
    linarith
  have hg_sw : ContinuousOn (uncurry fun y s ↦ g_diff s y) (Icc x₀ x ×ˢ Icc t₁ t₂) :=
    (hS_sw.norm.rpow_const fun _ _ ↦ Or.inr hp0.le).sub
      (hR_sw.norm.rpow_const fun _ _ ↦ Or.inr hp0.le)
  have hdt_g_sw : ContinuousOn (uncurry fun y s ↦ dt g_diff s y) (Icc x₀ x ×ˢ Icc t₁ t₂) := by
    refine (((continuousOn_const (c := (2 / lam : ℝ))).mul hrhs_sw).sub hdx_flux_sw).congr
      fun q hq ↦ ?_
    dsimp only [uncurry, Pi.sub_apply, Pi.mul_apply]
    exact hpde q.2 (hsub_t hq.2) q.1
  let F : ℝ → ℝ := fun s ↦ ∫ y in x₀..x, g_diff s y
  have hF_cont : ContinuousOn F (Icc t₁ t₂) :=
    intervalIntegral.continuousOn_integral_of_continuousOn hg_sw
      continuousOn_const continuousOn_const
      (fun _ _ ↦ left_mem_Icc.mpr hx₀_le) (fun _ _ ↦ right_mem_Icc.mpr hx₀_le)
  have hF_deriv : ∀ s ∈ Ioo t₁ t₂, HasDerivAt F (∫ y in x₀..x, dt g_diff s y) s := by
    intro s hs
    have hs_cc := Ioo_subset_Icc_self hs
    have hleib := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn
      hg_sw hdt_g_sw (fun y _ r hr ↦ by
        have hu := hsol.contDiffAt_u r (hsub_t hr) y
        have hcc := hsol.contDiffAt_c r (hsub_t hr) y
        have h1 := hasDerivAt_comp_abs_rpow hp
          (hasDerivAt_dt_of_contDiffAt (contDiffAt_riemannS hu hcc))
        have h2 := hasDerivAt_comp_abs_rpow hp
          (hasDerivAt_dt_of_contDiffAt (contDiffAt_riemannR hu hcc))
        have hsub := h1.sub h2
        change HasDerivAt (fun τ ↦ g_diff τ y) _ r at hsub
        have hdt_eq : dt g_diff r y =
            (2 / lam) * |riemannS c u r y| ^ (2 / lam - 2) * riemannS c u r y *
                dt (riemannS c u) r y -
              (2 / lam) * |riemannR c u r y| ^ (2 / lam - 2) * riemannR c u r y *
                dt (riemannR c u) r y := by
          rw [dt_apply, hsub.deriv]
        rw [hdt_eq]
        exact hsub.hasDerivWithinAt) hs_cc
      (Eventually.of_forall fun _ ↦ left_mem_Icc.mpr hx₀_le)
      (Eventually.of_forall fun _ ↦ right_mem_Icc.mpr hx₀_le)
      (hasDerivWithinAt_const s (Icc t₁ t₂) x₀) (hasDerivWithinAt_const s (Icc t₁ t₂) x)
    have hd : HasDerivWithinAt F (∫ y in x₀..x, dt g_diff s y) (Icc t₁ t₂) s := by
      simpa only [mul_zero, sub_zero, zero_add] using hleib
    exact hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hF_deriv_eq : ∀ s ∈ Icc t₁ t₂,
      (∫ y in x₀..x, dt g_diff s y) =
        (2 / lam) * (∫ y in x₀..x, rhs s y) - flux_sum s x := by
    intro s hs
    have hs' := hsub_t hs
    have hrhs_int : IntervalIntegrable (fun y ↦ rhs s y) volume x₀ x :=
      (hrhs_sw.comp (continuousOn_id.prodMk (continuousOn_const (c := s)))
        fun y hy ↦ ⟨hy, hs⟩).intervalIntegrable_of_Icc hx₀_le
    have hdx_int : IntervalIntegrable (fun y ↦ dx flux_sum s y) volume x₀ x :=
      (hdx_flux_sw.comp (continuousOn_id.prodMk (continuousOn_const (c := s)))
        fun y hy ↦ ⟨hy, hs⟩).intervalIntegrable_of_Icc hx₀_le
    have hflux_cont : ContinuousOn (fun y ↦ flux_sum s y) (Icc x₀ x) :=
      (hc_sw.comp (continuousOn_id.prodMk (continuousOn_const (c := s)))
        fun y hy ↦ ⟨hy, hs⟩).mul
        (((hS_sw.comp (continuousOn_id.prodMk (continuousOn_const (c := s)))
          fun y hy ↦ ⟨hy, hs⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).add
          ((hR_sw.comp (continuousOn_id.prodMk (continuousOn_const (c := s)))
            fun y hy ↦ ⟨hy, hs⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le))
    have hftc_y := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₀_le hflux_cont
      (fun y _ ↦ hasDerivAt_flux_sum_space hp hsol hs' (x := y)) hdx_int
    have hflux_x₀ : flux_sum s x₀ = 0 := by
      change c (u s x₀) * (|riemannS c u s x₀| ^ (2 / lam) + |riemannR c u s x₀| ^ (2 / lam)) = 0
      rw [(hvan_x₀ s hs').1, (hvan_x₀ s hs').2, abs_zero, Real.zero_rpow hpne, add_zero, mul_zero]
    rw [hflux_x₀, sub_zero] at hftc_y
    calc (∫ y in x₀..x, dt g_diff s y)
        = ∫ y in x₀..x, ((2 / lam) * rhs s y - dx flux_sum s y) :=
          intervalIntegral.integral_congr fun y _ ↦ hpde s hs' y
      _ = (∫ y in x₀..x, (2 / lam) * rhs s y) - (∫ y in x₀..x, dx flux_sum s y) :=
          intervalIntegral.integral_sub (hrhs_int.const_mul _) hdx_int
      _ = (2 / lam) * (∫ y in x₀..x, rhs s y) - flux_sum s x := by
          rw [intervalIntegral.integral_const_mul, hftc_y]
  have hrhs_s_cont : ContinuousOn (fun s ↦ ∫ y in x₀..x, rhs s y) (Icc t₁ t₂) :=
    intervalIntegral.continuousOn_integral_of_continuousOn hrhs_sw
      continuousOn_const continuousOn_const
      (fun _ _ ↦ left_mem_Icc.mpr hx₀_le) (fun _ _ ↦ right_mem_Icc.mpr hx₀_le)
  have hflux_s_cont : ContinuousOn (fun s ↦ flux_sum s x) (Icc t₁ t₂) :=
    (hc_sw.comp ((continuousOn_const (c := x)).prodMk continuousOn_id)
      fun s hs ↦ ⟨right_mem_Icc.mpr hx₀_le, hs⟩).mul
      (((hS_sw.comp ((continuousOn_const (c := x)).prodMk continuousOn_id)
        fun s hs ↦ ⟨right_mem_Icc.mpr hx₀_le, hs⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).add
        ((hR_sw.comp ((continuousOn_const (c := x)).prodMk continuousOn_id)
          fun s hs ↦ ⟨right_mem_Icc.mpr hx₀_le, hs⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le))
  have hF'_cont : ContinuousOn (fun s ↦ ∫ y in x₀..x, dt g_diff s y) (Icc t₁ t₂) := by
    refine (((continuousOn_const (c := (2 / lam : ℝ))).mul hrhs_s_cont).sub hflux_s_cont).congr
      fun s hs ↦ ?_
    dsimp only [Pi.sub_apply, Pi.mul_apply]
    exact hF_deriv_eq s hs
  have hftc_s := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂ hF_cont hF_deriv
    (hF'_cont.intervalIntegrable_of_Icc ht₁₂)
  have hsplit_s :
      (∫ s in t₁..t₂, ∫ y in x₀..x, dt g_diff s y) =
        (2 / lam) * (∫ s in t₁..t₂, ∫ y in x₀..x, rhs s y) - (∫ s in t₁..t₂, flux_sum s x) := by
    calc (∫ s in t₁..t₂, ∫ y in x₀..x, dt g_diff s y)
        = ∫ s in t₁..t₂, ((2 / lam) * (∫ y in x₀..x, rhs s y) - flux_sum s x) :=
          intervalIntegral.integral_congr fun s hs ↦ hF_deriv_eq s (by rwa [uIcc_of_le ht₁₂] at hs)
      _ = (∫ s in t₁..t₂, (2 / lam) * (∫ y in x₀..x, rhs s y)) - (∫ s in t₁..t₂, flux_sum s x) :=
          intervalIntegral.integral_sub
            ((hrhs_s_cont.intervalIntegrable_of_Icc ht₁₂).const_mul _)
            (hflux_s_cont.intervalIntegrable_of_Icc ht₁₂)
      _ = (2 / lam) * (∫ s in t₁..t₂, ∫ y in x₀..x, rhs s y) - (∫ s in t₁..t₂, flux_sum s x) := by
          rw [intervalIntegral.integral_const_mul]
  have hflux_ident :
      (∫ s in t₁..t₂, flux_sum s x) =
        F t₁ - F t₂ + (2 / lam) * (∫ s in t₁..t₂, ∫ y in x₀..x, rhs s y) := by
    linarith
  have hF_abs (s : ℝ) (hs : s ∈ Icc 0 T') : |F s| ≤ C₂_E := by
    have hg_cont : ContinuousOn (fun y ↦ |g_diff s y|) (Icc x₀ x) :=
      ((((continuousOn_riemannS_of_sol hsol).comp
        ((continuousOn_const (c := s)).prodMk continuousOn_id)
        fun y _ ↦ ⟨hs, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).sub
        (((continuousOn_riemannR_of_sol hsol).comp
          ((continuousOn_const (c := s)).prodMk continuousOn_id)
          fun y _ ↦ ⟨hs, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le)).abs
    have hRS_cont : ContinuousOn
        (fun y ↦ |riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) (Icc x₀ x) :=
      (((continuousOn_riemannR_of_sol hsol).comp
        ((continuousOn_const (c := s)).prodMk continuousOn_id)
        fun y _ ↦ ⟨hs, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).add
        (((continuousOn_riemannS_of_sol hsol).comp
          ((continuousOn_const (c := s)).prodMk continuousOn_id)
          fun y _ ↦ ⟨hs, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le)
    calc |F s| ≤ ∫ y in x₀..x, |g_diff s y| :=
          intervalIntegral.abs_integral_le_integral_abs hx₀_le
      _ ≤ ∫ y in x₀..x, (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) :=
          intervalIntegral.integral_mono_on hx₀_le
            (hg_cont.intervalIntegrable_of_Icc hx₀_le) (hRS_cont.intervalIntegrable_of_Icc hx₀_le)
            fun y _ ↦ by
              calc |(|riemannS c u s y| ^ (2 / lam)) - (|riemannR c u s y| ^ (2 / lam))|
                  ≤ |(|riemannS c u s y| ^ (2 / lam))| + |(|riemannR c u s y| ^ (2 / lam))| :=
                    abs_sub _ _
                _ = |riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam) := by
                    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
                      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), add_comm]
      _ ≤ C₂_E :=
          energy_sub_integral_le hlam0 hlam1 hT' hsol ⟨M₀, hM₀pos, hM₀⟩ hE_bdd hs hx₀_le
  have hF_diff : F t₁ - F t₂ ≤ 2 * C₂_E := by
    have h1 := le_abs_self (F t₁ - F t₂)
    have h2 : |F t₁ - F t₂| ≤ |F t₁| + |F t₂| := abs_sub _ _
    linarith [hF_abs t₁ (hsub_t (left_mem_Icc.mpr ht₁₂)),
      hF_abs t₂ (hsub_t (right_mem_Icc.mpr ht₁₂))]
  have hrhs_inner (s : ℝ) (hs : s ∈ Icc t₁ t₂) :
      (∫ y in x₀..x, rhs s y) ≤ (8 * c₁ / c₀) * M_R * C₂_E := by
    have hs_cont : ContinuousOn (fun y ↦ holderRhs c lam u s y) (Icc x₀ x) :=
      (hrhs_sw.comp (continuousOn_id.prodMk (continuousOn_const (c := s)))
        fun y hy ↦ ⟨hy, hs⟩).congr fun _ _ ↦ rfl
    exact holderRhs_inner_integral_le hlam0 hlam1 hT' hc₀ hc₁ hMR
      hsol ⟨M₀, hM₀pos, hM₀⟩ hc_bdd hR_bdd hE_bdd (hsub_t hs) hx₀_le hs_cont
  have hrhs_bound :
      (∫ s in t₁..t₂, ∫ y in x₀..x, rhs s y) ≤ (8 * c₁ / c₀) * M_R * T_b * C₂_E := by
    have hB_nn : 0 ≤ (8 * c₁ / c₀) * M_R * C₂_E :=
      mul_nonneg (mul_nonneg (div_nonneg (by linarith [hc₁]) hc₀.le) hMR) hC2
    calc (∫ s in t₁..t₂, ∫ y in x₀..x, rhs s y)
        ≤ T_b * ((8 * c₁ / c₀) * M_R * C₂_E) :=
          double_integral_le_of_inner_le (g := rhs) ht₁ ht₁₂ (ht₂.trans hT'_le) hx₀_le hB_nn
            hrhs_sw hrhs_inner
      _ = (8 * c₁ / c₀) * M_R * T_b * C₂_E := by ring
  have hflux_le :
      (∫ s in t₁..t₂, flux_sum s x) ≤ (2 / lam) * (2 + (8 * c₁ / c₀) * M_R * T_b) * C₂_E := by
    have h2_le : 2 * C₂_E ≤ (2 / lam) * (2 * C₂_E) := by
      have : 1 * (2 * C₂_E) ≤ (2 / lam) * (2 * C₂_E) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hmul_rhs :
        (2 / lam) * (∫ s in t₁..t₂, ∫ y in x₀..x, rhs s y) ≤
          (2 / lam) * ((8 * c₁ / c₀) * M_R * T_b * C₂_E) :=
      mul_le_mul_of_nonneg_left hrhs_bound hp0.le
    calc (∫ s in t₁..t₂, flux_sum s x)
        = F t₁ - F t₂ + (2 / lam) * (∫ s in t₁..t₂, ∫ y in x₀..x, rhs s y) := hflux_ident
      _ ≤ 2 * C₂_E + (2 / lam) * ((8 * c₁ / c₀) * M_R * T_b * C₂_E) := by linarith
      _ ≤ (2 / lam) * (2 * C₂_E) + (2 / lam) * ((8 * c₁ / c₀) * M_R * T_b * C₂_E) := by linarith
      _ = (2 / lam) * (2 + (8 * c₁ / c₀) * M_R * T_b) * C₂_E := by ring
  have hRS_s_cont : ContinuousOn
      (fun s ↦ |riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam)) (Icc t₁ t₂) :=
    ((hR_sw.comp ((continuousOn_const (c := x)).prodMk continuousOn_id)
      fun s hs ↦ ⟨right_mem_Icc.mpr hx₀_le, hs⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).add
      ((hS_sw.comp ((continuousOn_const (c := x)).prodMk continuousOn_id)
        fun s hs ↦ ⟨right_mem_Icc.mpr hx₀_le, hs⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le)
  have hlow :
      ((1 / 2) * c₀) *
          (∫ s in t₁..t₂, (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam))) ≤
        ∫ s in t₁..t₂, flux_sum s x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht₁₂
      ((hRS_s_cont.intervalIntegrable_of_Icc ht₁₂).const_mul _)
      (hflux_s_cont.intervalIntegrable_of_Icc ht₁₂) fun s hs ↦ ?_
    dsimp [flux_sum]
    have hnn : 0 ≤ |riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam) :=
      add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
    calc ((1 / 2) * c₀) * (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam))
        ≤ c (u s x) * (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam)) :=
          mul_le_mul_of_nonneg_right (hc_bdd s (hsub_t hs) x).1 hnn
      _ = c (u s x) * (|riemannS c u s x| ^ (2 / lam) + |riemannR c u s x| ^ (2 / lam)) := by
          ring
  have hdiv := (le_div_iff₀' (show 0 < (1 / 2) * c₀ by positivity)).mpr (hlow.trans hflux_le)
  calc (∫ s in t₁..t₂, (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam)))
      ≤ ((2 / lam) * (2 + (8 * c₁ / c₀) * M_R * T_b) * C₂_E) / ((1 / 2) * c₀) := hdiv
    _ = (4 / (c₀ * lam)) * (2 + (8 * c₁ / c₀) * M_R * T_b) * C₂_E := by
        field_simp [hc₀.ne', hlam0.ne']; ring

end TimeIntegratedLp

/-! ### 2. Space-time Hölder continuity and blow-up limit (Theorem 1.2) -/

section HolderEstimate

/-- Explicit uniform space-time Hölder constant `C` for exponent `1 - λ / 2` in Theorem 1.2
(eqs. (1.8)–(1.9)). -/
def holderConst (c₀ c₁ lam T_b M_R C₂_E : ℝ) : ℝ :=
  max (((4 / (c₀ * lam)) * (2 + (8 * c₁ / c₀) * M_R * T_b) * C₂_E) ^ (lam / 2))
    ((2 / c₀) * C₂_E ^ (lam / 2)) + 1

lemma holderConst_pos {c₀ c₁ lam T_b M_R C₂_E : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam0 : 0 < lam)
    (hTb : 0 ≤ T_b) (hMR : 0 ≤ M_R) (hC2 : 0 ≤ C₂_E) :
    0 < holderConst c₀ c₁ lam T_b M_R C₂_E := by
  dsimp [holderConst]
  have h1 : 0 ≤ ((4 / (c₀ * lam)) * (2 + (8 * c₁ / c₀) * M_R * T_b) * C₂_E) ^ (lam / 2) :=
    Real.rpow_nonneg (by positivity) _
  linarith [le_max_left (((4 / (c₀ * lam)) * (2 + (8 * c₁ / c₀) * M_R * T_b) * C₂_E) ^ (lam / 2))
    ((2 / c₀) * C₂_E ^ (lam / 2))]

private lemma abs_dt_rpow_le_rpow_sum {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {p t x : ℝ} (hp0 : 0 < p) :
    |dt u t x| ^ p ≤ |riemannR c u t x| ^ p + |riemannS c u t x| ^ p := by
  have hdt : |dt u t x| ≤ max |riemannR c u t x| |riemannS c u t x| := by
    calc |dt u t x| ≤ (|riemannR c u t x| + |riemannS c u t x|) / 2 := abs_dt_le_riemann c u t x
      _ ≤ max |riemannR c u t x| |riemannS c u t x| := by
          linarith [le_max_left |riemannR c u t x| |riemannS c u t x|,
            le_max_right |riemannR c u t x| |riemannS c u t x|]
  rcases le_total |riemannR c u t x| |riemannS c u t x| with hRS | hSR
  · rw [max_eq_right hRS] at hdt
    calc |dt u t x| ^ p ≤ |riemannS c u t x| ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) hdt hp0.le
      _ ≤ |riemannR c u t x| ^ p + |riemannS c u t x| ^ p :=
          le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
  · rw [max_eq_left hSR] at hdt
    calc |dt u t x| ^ p ≤ |riemannR c u t x| ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) hdt hp0.le
      _ ≤ |riemannR c u t x| ^ p + |riemannS c u t x| ^ p :=
          le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)

private lemma abs_dx_rpow_le_rpow_sum {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {c₀ p t x : ℝ}
    (hc₀ : 0 < c₀) (hp0 : 0 < p) (hc_lo : (1 / 2) * c₀ ≤ c (u t x)) :
    |dx u t x| ^ p ≤ (2 / c₀) ^ p * (|riemannR c u t x| ^ p + |riemannS c u t x| ^ p) := by
  have hcpos : 0 < c (u t x) := by linarith
  have hdx : |dx u t x| ≤ (2 / c₀) * max |riemannR c u t x| |riemannS c u t x| := by
    have h1 : |dx u t x| ≤ (|riemannR c u t x| + |riemannS c u t x|) / (2 * c (u t x)) :=
      abs_dx_le_riemann hcpos
    have h2 : (|riemannR c u t x| + |riemannS c u t x|) / (2 * c (u t x)) ≤
        (|riemannR c u t x| + |riemannS c u t x|) / c₀ :=
      div_le_div_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) hc₀ (by linarith)
    calc |dx u t x| ≤ (|riemannR c u t x| + |riemannS c u t x|) / c₀ := h1.trans h2
      _ = (2 / c₀) * ((|riemannR c u t x| + |riemannS c u t x|) / 2) := by ring
      _ ≤ (2 / c₀) * max |riemannR c u t x| |riemannS c u t x| := by
          gcongr
          linarith [le_max_left |riemannR c u t x| |riemannS c u t x|,
            le_max_right |riemannR c u t x| |riemannS c u t x|]
  calc |dx u t x| ^ p
      ≤ ((2 / c₀) * max |riemannR c u t x| |riemannS c u t x|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) hdx hp0.le
    _ = (2 / c₀) ^ p * (max |riemannR c u t x| |riemannS c u t x|) ^ p :=
        Real.mul_rpow (by positivity) (le_trans (abs_nonneg _) (le_max_left _ _))
    _ ≤ (2 / c₀) ^ p * (|riemannR c u t x| ^ p + |riemannS c u t x| ^ p) := by
        gcongr
        rcases le_total |riemannR c u t x| |riemannS c u t x| with hRS | hSR
        · rw [max_eq_right hRS]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
        · rw [max_eq_left hSR]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)

/-- **Space-time Hölder continuity on `[0, T'] × ℝ` (Section 4.1, eq. (1.8))**:
for `0 < λ ≤ 1`, `|u(t, x) - u(s, y)| ≤ C (|t - s|^{1 - λ/2} + |x - y|^{1 - λ/2})` uniformly
on `Icc 0 T' × ℝ`. -/
theorem spacetime_holder_on_Icc {c : ℝ → ℝ} {lam T' T_b c₀ c₁ M_R C₂_E : ℝ}
    {u : ℝ → ℝ → ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hT' : 0 < T') (hT'_le : T' ≤ T_b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hMR : 0 ≤ M_R) (hC2 : 0 ≤ C₂_E)
    (hsol : IsClassicalWaveSol c lam (Icc 0 T') u)
    (hsupp : ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc 0 T', ∀ z : ℝ, M ≤ |z| → u s z = 0)
    (hc_bdd : ∀ s ∈ Icc 0 T', ∀ z : ℝ,
      (1 / 2) * c₀ ≤ c (u s z) ∧ |deriv c (u s z) / c (u s z)| ≤ 4 * c₁ / c₀)
    (hR_bdd : ∀ s ∈ Icc 0 T', ∀ z : ℝ, |riemannR c u s z| ≤ M_R)
    (hE_bdd : ∀ s ∈ Icc 0 T', riemannLpEnergy c u (2 / lam) s ≤ C₂_E)
    {t s : ℝ} (ht : t ∈ Icc 0 T') (hs : s ∈ Icc 0 T') (x y : ℝ) :
    |u t x - u s y| ≤
      holderConst c₀ c₁ lam T_b M_R C₂_E *
        (|t - s| ^ (1 - lam / 2) + |x - y| ^ (1 - lam / 2)) := by
  have hp : 2 ≤ 2 / lam := two_le_two_div hlam0 hlam1
  have hp0 : 0 < 2 / lam := by linarith
  have hq : 1 ≤ 2 / lam := by linarith
  have hinv_p : 1 / (2 / lam) = lam / 2 := by field_simp [hlam0.ne']
  have hexp_eq : 1 - 1 / (2 / lam) = 1 - lam / 2 := by rw [hinv_p]
  set C : ℝ := holderConst c₀ c₁ lam T_b M_R C₂_E
  have hC_pos : 0 < C := holderConst_pos hc₀ hc₁ hlam0 (hT'.le.trans hT'_le) hMR hC2
  -- 1. Temporal Hölder bound `|u t x - u s x| ≤ C * |t - s|^{1 - λ/2}`.
  have h_time_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T') (z : ℝ) :
      |u b z - u a z| ≤ C * (b - a) ^ (1 - lam / 2) := by
    have hsub : Icc a b ⊆ Icc 0 T' := fun r hr ↦ ⟨ha.trans hr.1, hr.2.trans hb⟩
    have hu_cont : ContinuousOn (fun r ↦ u r z) (Icc a b) :=
      (continuousOn_uncurry_of_contDiffAt hsol.contDiffAt_u).comp
        (continuousOn_id.prodMk (continuousOn_const (c := z)))
        fun r hr ↦ ⟨hsub hr, mem_univ _⟩
    have hdt_cont : ContinuousOn (fun r ↦ dt u r z) (Icc a b) :=
      (continuousOn_uncurry_dt_of_contDiffAt hsol.contDiffAt_u).comp
        (continuousOn_id.prodMk (continuousOn_const (c := z)))
        fun r hr ↦ ⟨hsub hr, mem_univ _⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hu_cont
      (fun r hr ↦ hasDerivAt_dt_of_contDiffAt
        ((hsol.contDiffAt_u r (hsub (Ioo_subset_Icc_self hr)) z).of_le (by norm_num)))
      (hdt_cont.intervalIntegrable_of_Icc hab)
    have hhol := intervalIntegral_abs_le_rpow hab hq hdt_cont
    rw [hexp_eq, hinv_p] at hhol
    have hdt_pow_cont : ContinuousOn (fun r ↦ |dt u r z| ^ (2 / lam)) (Icc a b) :=
      hdt_cont.norm.rpow_const fun _ _ ↦ Or.inr hp0.le
    have hRS_cont : ContinuousOn
        (fun r ↦ |riemannR c u r z| ^ (2 / lam) + |riemannS c u r z| ^ (2 / lam)) (Icc a b) :=
      (((continuousOn_riemannR_of_sol hsol).comp
        (continuousOn_id.prodMk (continuousOn_const (c := z)))
        fun r hr ↦ ⟨hsub hr, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).add
        (((continuousOn_riemannS_of_sol hsol).comp
          (continuousOn_id.prodMk (continuousOn_const (c := z)))
          fun r hr ↦ ⟨hsub hr, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le)
    have hint_le :
        (∫ r in a..b, |dt u r z| ^ (2 / lam)) ≤
          (4 / (c₀ * lam)) * (2 + (8 * c₁ / c₀) * M_R * T_b) * C₂_E :=
      (intervalIntegral.integral_mono_on hab
        (hdt_pow_cont.intervalIntegrable_of_Icc hab)
        (hRS_cont.intervalIntegrable_of_Icc hab)
        fun r _ ↦ abs_dt_rpow_le_rpow_sum hp0).trans
        (integral_abs_rpow_sum_time_le hlam0 hlam1 hT' hT'_le hc₀ hc₁ hMR hC2 hsol hsupp
          hc_bdd hR_bdd hE_bdd ha hab hb)
    have hint_nn : 0 ≤ ∫ r in a..b, |dt u r z| ^ (2 / lam) := by
      rw [intervalIntegral.integral_of_le hab]
      exact integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hrpow_le :
        (∫ r in a..b, |dt u r z| ^ (2 / lam)) ^ (lam / 2) ≤ C := by
      calc (∫ r in a..b, |dt u r z| ^ (2 / lam)) ^ (lam / 2)
          ≤ ((4 / (c₀ * lam)) * (2 + (8 * c₁ / c₀) * M_R * T_b) * C₂_E) ^ (lam / 2) :=
            Real.rpow_le_rpow hint_nn hint_le (by positivity)
        _ ≤ C := by
            dsimp [C, holderConst]
            have h1 := le_max_left
              (((4 / (c₀ * lam)) * (2 + (8 * c₁ / c₀) * M_R * T_b) * C₂_E) ^ (lam / 2))
              ((2 / c₀) * C₂_E ^ (lam / 2))
            linarith
    calc |u b z - u a z|
        = |∫ r in a..b, dt u r z| := by rw [hftc]
      _ ≤ ∫ r in a..b, |dt u r z| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ (b - a) ^ (1 - lam / 2) * (∫ r in a..b, |dt u r z| ^ (2 / lam)) ^ (lam / 2) := hhol
      _ ≤ (b - a) ^ (1 - lam / 2) * C :=
          mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (by linarith) _)
      _ = C * (b - a) ^ (1 - lam / 2) := by ring
  have h_time : |u t x - u s x| ≤ C * |t - s| ^ (1 - lam / 2) := by
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact h_time_le hs.1 hst ht.2 x
    · rw [abs_sub_comm (u t x), abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact h_time_le ht.1 hts hs.2 x
  -- 2. Spatial Hölder bound `|u s x - u s y| ≤ C * |x - y|^{1 - λ/2}`.
  have h_space_le {a b : ℝ} (hab : a ≤ b) :
      |u s b - u s a| ≤ C * (b - a) ^ (1 - lam / 2) := by
    have hu_cont : ContinuousOn (fun z ↦ u s z) (Icc a b) :=
      (continuousOn_uncurry_of_contDiffAt hsol.contDiffAt_u).comp
        ((continuousOn_const (c := s)).prodMk continuousOn_id)
        fun z _ ↦ ⟨hs, mem_univ _⟩
    have hdx_cont : ContinuousOn (fun z ↦ dx u s z) (Icc a b) :=
      (continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u).comp
        ((continuousOn_const (c := s)).prodMk continuousOn_id)
        fun z _ ↦ ⟨hs, mem_univ _⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hu_cont
      (fun z _ ↦ hasDerivAt_dx_of_contDiffAt ((hsol.contDiffAt_u s hs z).of_le (by norm_num)))
      (hdx_cont.intervalIntegrable_of_Icc hab)
    have hhol := intervalIntegral_abs_le_rpow hab hq hdx_cont
    rw [hexp_eq, hinv_p] at hhol
    have hdx_pow_cont : ContinuousOn (fun z ↦ |dx u s z| ^ (2 / lam)) (Icc a b) :=
      hdx_cont.norm.rpow_const fun _ _ ↦ Or.inr hp0.le
    have hRS_cont : ContinuousOn
        (fun z ↦ (2 / c₀) ^ (2 / lam) *
          (|riemannR c u s z| ^ (2 / lam) + |riemannS c u s z| ^ (2 / lam))) (Icc a b) :=
      continuousOn_const.mul
        ((((continuousOn_riemannR_of_sol hsol).comp
          ((continuousOn_const (c := s)).prodMk continuousOn_id)
          fun z _ ↦ ⟨hs, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).add
          (((continuousOn_riemannS_of_sol hsol).comp
            ((continuousOn_const (c := s)).prodMk continuousOn_id)
            fun z _ ↦ ⟨hs, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le))
    have hint_le :
        (∫ z in a..b, |dx u s z| ^ (2 / lam)) ≤ (2 / c₀) ^ (2 / lam) * C₂_E := by
      calc (∫ z in a..b, |dx u s z| ^ (2 / lam))
          ≤ ∫ z in a..b, (2 / c₀) ^ (2 / lam) *
              (|riemannR c u s z| ^ (2 / lam) + |riemannS c u s z| ^ (2 / lam)) :=
            intervalIntegral.integral_mono_on hab
              (hdx_pow_cont.intervalIntegrable_of_Icc hab)
              (hRS_cont.intervalIntegrable_of_Icc hab)
              fun z _ ↦ abs_dx_rpow_le_rpow_sum hc₀ hp0 (hc_bdd s hs z).1
        _ = (2 / c₀) ^ (2 / lam) *
              ∫ z in a..b, (|riemannR c u s z| ^ (2 / lam) + |riemannS c u s z| ^ (2 / lam)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (2 / c₀) ^ (2 / lam) * C₂_E :=
            mul_le_mul_of_nonneg_left
              (energy_sub_integral_le hlam0 hlam1 hT' hsol hsupp hE_bdd hs hab) (by positivity)
    have hint_nn : 0 ≤ ∫ z in a..b, |dx u s z| ^ (2 / lam) := by
      rw [intervalIntegral.integral_of_le hab]
      exact integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hrpow_le : (∫ z in a..b, |dx u s z| ^ (2 / lam)) ^ (lam / 2) ≤ C := by
      calc (∫ z in a..b, |dx u s z| ^ (2 / lam)) ^ (lam / 2)
          ≤ ((2 / c₀) ^ (2 / lam) * C₂_E) ^ (lam / 2) :=
            Real.rpow_le_rpow hint_nn hint_le (by positivity)
        _ = ((2 / c₀) ^ (2 / lam)) ^ (lam / 2) * C₂_E ^ (lam / 2) :=
            Real.mul_rpow (by positivity) hC2
        _ = (2 / c₀) * C₂_E ^ (lam / 2) := by
            rw [← Real.rpow_mul (by positivity)]
            have : (2 / lam) * (lam / 2) = 1 := by field_simp [hlam0.ne']
            rw [this, Real.rpow_one]
        _ ≤ C := by
            dsimp [C, holderConst]
            linarith [le_max_right
              (((4 / (c₀ * lam)) * (2 + (8 * c₁ / c₀) * M_R * T_b) * C₂_E) ^ (lam / 2))
              ((2 / c₀) * C₂_E ^ (lam / 2))]
    calc |u s b - u s a|
        = |∫ z in a..b, dx u s z| := by rw [hftc]
      _ ≤ ∫ z in a..b, |dx u s z| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ (b - a) ^ (1 - lam / 2) * (∫ z in a..b, |dx u s z| ^ (2 / lam)) ^ (lam / 2) := hhol
      _ ≤ (b - a) ^ (1 - lam / 2) * C :=
          mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (by linarith) _)
      _ = C * (b - a) ^ (1 - lam / 2) := by ring
  have h_space : |u s x - u s y| ≤ C * |x - y| ^ (1 - lam / 2) := by
    rcases le_total y x with hyx | hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h_space_le hyx
    · rw [abs_sub_comm (u s x), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h_space_le hxy
  calc |u t x - u s y|
      = |(u t x - u s x) + (u s x - u s y)| := by ring_nf
    _ ≤ |u t x - u s x| + |u s x - u s y| := abs_add_le _ _
    _ ≤ C * |t - s| ^ (1 - lam / 2) + C * |x - y| ^ (1 - lam / 2) := add_le_add h_time h_space
    _ = C * (|t - s| ^ (1 - lam / 2) + |x - y| ^ (1 - lam / 2)) := by ring

/-- **Theorem 1.2 (eqs. (1.8)–(1.9))**: for `0 < λ ≤ 1`, `C^2` wave speed `c` with
`c(0) = c_0 > 0` and `c'(0) = c_1 > 0`, and scaled initial data `(φ, ε)` (`φ ∈ C^2_c(ℝ)`,
`φ'(0) < 0`) with small `0 < ε ≤ ε₀`, the blow-up solution `u` from Theorem 1.1 (`0 < T^* ≤ T_b`)
satisfies unconditionally:
1. Space-time Hölder continuity with exponent `1 - λ/2` on `[0, T^*) × ℝ` (eq. (1.8));
2. Existence of the blow-up limit `u^*(x) = lim_{t → T^{*-}} u(t, x)` for every `x ∈ ℝ`;
3. Spatial Hölder continuity `|u^*(x) - u^*(y)| ≤ C |x - y|^{1 - λ/2}` for all `x, y ∈ ℝ`
   (eq. (1.9)). -/
theorem main_holder_and_limit_theorem {c φ : ℝ → ℝ} {c₀ c₁ lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hc : ContDiffAt ℝ 2 c 0) (hc0 : c 0 = c₀) (hc'0 : deriv c 0 = c₁)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) (hdφ₀ : deriv φ 0 < 0) :
    ∃ ε₀ T_b C : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < T_b ∧ 0 < C ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∃ u : ℝ → ℝ → ℝ,
          HasScaledInitData c φ ε u ∧
          0 < lifespan c u ∧
          lifespan c u ≤ ENNReal.ofReal T_b ∧
          (∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < lifespan c u →
            IsClassicalWaveSol c lam (Icc 0 T') u ∧
            ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u t x = 0) ∧
          (∀ t s : ℝ, 0 ≤ t → ENNReal.ofReal t < lifespan c u →
            0 ≤ s → ENNReal.ofReal s < lifespan c u → ∀ x y : ℝ,
              |u t x - u s y| ≤ C * (|t - s| ^ (1 - lam / 2) + |x - y| ^ (1 - lam / 2))) ∧
          (∃ uStar : ℝ → ℝ,
            (∀ x : ℝ, Tendsto (fun t ↦ u t x) (𝓝[<] (lifespan c u).toReal) (𝓝 (uStar x))) ∧
            (∀ x y : ℝ, |uStar x - uStar y| ≤ C * |x - y| ^ (1 - lam / 2))) ∧
          (∀ {v : ℝ → ℝ → ℝ},
            HasScaledInitData c φ ε v →
            (∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < lifespan c v →
              IsClassicalWaveSol c lam (Icc 0 T') v ∧
              ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → v t x = 0) →
            lifespan c v ≤ lifespan c u ∧
            ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < lifespan c v →
              ∀ t ∈ Icc 0 T', ∀ x : ℝ, v t x = u t x) := by
  obtain ⟨δ_c, _, I_φ, ε₀, T_b, M_R, _, _,
    _, _, hI, hε₀, hε₀1, hTb, hMR_pos, _, _, _, _, _, _, hMR_eq, h_setup⟩ :=
    constructedWaveSol_blowup_setup hlam0 hlam1 hc hc0 hc'0 hc₀ hc₁ hφ hφ_supp hdφ₀
  have hMR_nn : 0 ≤ M_R := hMR_pos.le
  let C₂_E : ℝ := bootstrapC2 c₀ lam * I_φ
  have hC2_nn : 0 ≤ C₂_E := mul_nonneg (bootstrapC2_pos hc₀).le hI
  let C : ℝ := holderConst c₀ c₁ lam T_b M_R C₂_E
  have hC_pos : 0 < C := holderConst_pos hc₀ hc₁ hlam0 hTb.le hMR_nn hC2_nn
  refine ⟨ε₀, T_b, C, hε₀, hε₀1, hTb, hC_pos, fun {ε} hε hε_le ↦ ?_⟩
  have hε1 : ε ≤ 1 := hε_le.trans hε₀1
  obtain ⟨hinit, _, hlife_pos, hlife, hloc, _, hpt, henergy, _, _, huniq⟩ := h_setup hε hε_le
  set u := constructedWaveSol c lam φ ε δ_c
  obtain ⟨hlife_lt_top, hTstar_le_Tb⟩ := lifespan_lt_top_of_le hTb.le hlife
  set T_star : ℝ := (lifespan c u).toReal
  have hTstar_pos : 0 < T_star := ENNReal.toReal_pos hlife_pos.ne' hlife_lt_top.ne
  have hmem_life : ∀ t : ℝ, 0 ≤ t → t < T_star → ENNReal.ofReal t < lifespan c u := by
    intro t _ ht_lt
    rw [← ENNReal.ofReal_toReal hlife_lt_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hTstar_pos).mpr ht_lt
  have h_hol : ∀ t s : ℝ, 0 ≤ t → ENNReal.ofReal t < lifespan c u →
      0 ≤ s → ENNReal.ofReal s < lifespan c u → ∀ x y : ℝ,
        |u t x - u s y| ≤ C * (|t - s| ^ (1 - lam / 2) + |x - y| ^ (1 - lam / 2)) := by
    intro t s ht ht_lt hs hs_lt x y
    have ht_star : t < T_star := by
      have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hlife_lt_top.ne).mpr ht_lt
      rwa [ENNReal.toReal_ofReal ht] at h
    have hs_star : s < T_star := by
      have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hlife_lt_top.ne).mpr hs_lt
      rwa [ENNReal.toReal_ofReal hs] at h
    let T' : ℝ := (max t s + T_star) / 2
    have hT' : 0 < T' := by
      have : 0 ≤ max t s := le_trans ht (le_max_left _ _)
      dsimp [T']; linarith [max_lt ht_star hs_star]
    have hT'_lt_s : T' < T_star := by dsimp [T']; linarith [max_lt ht_star hs_star]
    have hT'_lt : ENNReal.ofReal T' < lifespan c u := hmem_life T' hT'.le hT'_lt_s
    have hT'_le : T' ≤ T_b := hT'_lt_s.le.trans hTstar_le_Tb
    obtain ⟨hsol, hsupp⟩ := hloc T' hT' hT'_lt
    have h_to_life : ∀ r ∈ Icc 0 T', ENNReal.ofReal r < lifespan c u := fun r hr ↦
      hmem_life r hr.1 (hr.2.trans_lt hT'_lt_s)
    refine spacetime_holder_on_Icc hlam0 hlam1 hT' hT'_le hc₀ hc₁ hMR_nn hC2_nn hsol hsupp
      (fun r hr z ↦ by
        obtain ⟨_, _, hc_lo, hc_hi, hc'_lo, hc'_hi⟩ := hpt r hr.1 (h_to_life r hr) z
        refine ⟨hc_lo, ?_⟩
        rw [abs_div, abs_of_nonneg (by linarith [hc'_lo]), abs_of_pos (by linarith [hc_lo])]
        rw [div_le_div_iff₀ (by linarith [hc_lo]) hc₀]
        nlinarith)
      (fun r hr z ↦ by
        obtain ⟨_, hR_b, _, _, _, _⟩ := hpt r hr.1 (h_to_life r hr) z
        calc |riemannR c u r z| ≤ M_R * ε ^ lam := hR_b
          _ ≤ M_R * (1 : ℝ) ^ lam :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hε1 hlam0.le) hMR_nn
          _ = M_R := by rw [Real.one_rpow, mul_one])
      (fun r hr ↦ by
        have hE_b := (henergy r hr.1 (h_to_life r hr)).1
        calc riemannLpEnergy c u (2 / lam) r
            ≤ bootstrapC2 c₀ lam * I_φ * ε := hE_b
          _ ≤ bootstrapC2 c₀ lam * I_φ * 1 := mul_le_mul_of_nonneg_left hε1 hC2_nn
          _ = C₂_E := by dsimp [C₂_E]; ring)
      ⟨ht, (le_max_left t s).trans (by dsimp [T']; linarith [max_lt ht_star hs_star])⟩
      ⟨hs, (le_max_right t s).trans (by dsimp [T']; linarith [max_lt ht_star hs_star])⟩
      x y
  have hα_pos : 0 < 1 - lam / 2 := by linarith
  have h_cauchy : ∀ x : ℝ, Cauchy (Filter.map (fun t ↦ u t x) (𝓝[<] T_star)) := by
    intro x
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun δ hδ ↦ ?_⟩
    let η : ℝ := min (T_star / 2) ((δ / (2 * C)) ^ (1 / (1 - lam / 2)))
    have hη_pos : 0 < η := lt_min (half_pos hTstar_pos) (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨(fun t ↦ u t x) '' Ioo (T_star - η) T_star,
      Filter.image_mem_map (Ioo_mem_nhdsLT (by linarith)), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have ha_nn : 0 ≤ a := by
      have : η ≤ T_star / 2 := min_le_left _ _
      linarith [ha.1]
    have hb_nn : 0 ≤ b := by
      have : η ≤ T_star / 2 := min_le_left _ _
      linarith [hb.1]
    have hab_abs : |a - b| ≤ η := by
      rw [abs_sub_le_iff]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have hrpow_le : |a - b| ^ (1 - lam / 2) ≤ δ / (2 * C) := by
      calc |a - b| ^ (1 - lam / 2)
          ≤ η ^ (1 - lam / 2) := Real.rpow_le_rpow (abs_nonneg _) hab_abs hα_pos.le
        _ ≤ ((δ / (2 * C)) ^ (1 / (1 - lam / 2))) ^ (1 - lam / 2) :=
            Real.rpow_le_rpow hη_pos.le (min_le_right _ _) hα_pos.le
        _ = δ / (2 * C) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have hhol_ab := h_hol a b ha_nn (hmem_life a ha_nn ha.2) hb_nn (hmem_life b hb_nn hb.2) x x
    rw [sub_self, abs_zero, Real.zero_rpow hα_pos.ne', add_zero] at hhol_ab
    rw [Real.dist_eq]
    calc |u a x - u b x|
        ≤ C * |a - b| ^ (1 - lam / 2) := hhol_ab
      _ ≤ C * (δ / (2 * C)) := mul_le_mul_of_nonneg_left hrpow_le hC_pos.le
      _ = δ / 2 := by field_simp [hC_pos.ne']
      _ < δ := half_lt_self hδ
  choose uStar huStar using fun x : ℝ ↦ CompleteSpace.complete (h_cauchy x)
  have huStar' : ∀ x : ℝ, Tendsto (fun t ↦ u t x) (𝓝[<] T_star) (𝓝 (uStar x)) := huStar
  refine ⟨u, hinit, hlife_pos, hlife, hloc, h_hol, ⟨uStar, huStar', fun x y ↦ ?_⟩, huniq⟩
  have hdiff_tend :
      Tendsto (fun t ↦ |u t x - u t y|) (𝓝[<] T_star) (𝓝 |uStar x - uStar y|) := by
    simpa only [Real.norm_eq_abs] using ((huStar' x).sub (huStar' y)).norm
  refine le_of_tendsto hdiff_tend ?_
  filter_upwards [Ioo_mem_nhdsLT hTstar_pos] with t ht
  have h1 := h_hol t t ht.1.le (hmem_life t ht.1.le ht.2) ht.1.le (hmem_life t ht.1.le ht.2) x y
  rwa [sub_self, abs_zero, Real.zero_rpow hα_pos.ne', zero_add] at h1

end HolderEstimate

/-- Non-compactly-supported decaying traveling-wave witness for Lemma 2.2:
`u(t, x) = exp(-(x - t)^2)` with `c ≡ 1` satisfies `riemannLpEnergy_le_exp` with strictly
positive energy. -/
example :
    let c : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-(x - t) ^ 2)
    0 < riemannLpEnergy c u (2 / 1) 1 ∧
      riemannLpEnergy c u (2 / 1) 1 ≤ riemannLpEnergy c u (2 / 1) 0 * Real.exp 0 := by
  intro c u
  have hdt : ∀ s y : ℝ, dt u s y = 2 * (y - s) * Real.exp (-(y - s) ^ 2) := fun s y ↦ by
    have h1 : HasDerivAt (fun r ↦ -((y - r) ^ 2)) (2 * (y - s)) s := by
      have hsub : HasDerivAt (fun r ↦ y - r) (-1) s := by simpa using (hasDerivAt_id s).const_sub y
      convert (hsub.pow 2).neg using 1; ring
    simpa [dt_apply, mul_comm] using h1.exp.deriv
  have hdx : ∀ s y : ℝ, dx u s y = -2 * (y - s) * Real.exp (-(y - s) ^ 2) := fun s y ↦ by
    have h1 : HasDerivAt (fun z ↦ -((z - s) ^ 2)) (-2 * (y - s)) y := by
      have hsub : HasDerivAt (fun z ↦ z - s) 1 y := by simpa using (hasDerivAt_id y).sub_const s
      convert (hsub.pow 2).neg using 1; ring
    simpa [dx_apply, mul_comm] using h1.exp.deriv
  have hR : ∀ s y : ℝ, riemannR c u s y = 0 := fun s y ↦ by
    rw [riemannR_apply, hdt, hdx]; dsimp [c]; ring
  have hS : ∀ s y : ℝ, riemannS c u s y = 4 * (y - s) * Real.exp (-(y - s) ^ 2) := fun s y ↦ by
    rw [riemannS_apply, hdt, hdx]; dsimp [c]; ring
  have hsol : IsClassicalWaveSol c 1 (Ico 0 2) u :=
    { contDiffAt_u := fun _ _ _ ↦ (by fun_prop : ContDiff ℝ 2 (uncurry u)).contDiffAt
      contDiffAt_c := fun _ _ _ ↦ contDiffAt_const
      pde := fun s _ y ↦ by
        have hdtt : dtt u s y = (4 * (y - s) ^ 2 - 2) * Real.exp (-(y - s) ^ 2) := by
          have hfn : dt u = fun r y ↦ 2 * (y - r) * Real.exp (-(y - r) ^ 2) := by
            ext r z; exact hdt r z
          rw [dtt_apply, hfn, dt_apply]
          have h1 : HasDerivAt (fun r ↦ 2 * (y - r)) (-2) s := by
            simpa using ((hasDerivAt_id s).const_sub y).const_mul 2
          have h2exp : HasDerivAt (fun r ↦ -((y - r) ^ 2)) (2 * (y - s)) s := by
            have hsub : HasDerivAt (fun r ↦ y - r) (-1) s := by
              simpa using (hasDerivAt_id s).const_sub y
            convert (hsub.pow 2).neg using 1; ring
          have h2 : HasDerivAt (fun r ↦ Real.exp (-(y - r) ^ 2))
              (2 * (y - s) * Real.exp (-(y - s) ^ 2)) s := by
            convert h2exp.exp using 1; ring
          convert (h1.mul h2).deriv using 1; ring
        have hdxx : dxx u s y = (4 * (y - s) ^ 2 - 2) * Real.exp (-(y - s) ^ 2) := by
          have hfn : dx u = fun r z ↦ -2 * (z - r) * Real.exp (-(z - r) ^ 2) := by
            ext r z; exact hdx r z
          rw [dxx_apply, hfn, dx_apply]
          have h1 : HasDerivAt (fun z ↦ -2 * (z - s)) (-2) y := by
            simpa using ((hasDerivAt_id y).sub_const s).const_mul (-2)
          have h2exp : HasDerivAt (fun z ↦ -((z - s) ^ 2)) (-2 * (y - s)) y := by
            have hsub : HasDerivAt (fun z ↦ z - s) 1 y := by
              simpa using (hasDerivAt_id y).sub_const s
            convert (hsub.pow 2).neg using 1; ring
          have h2 : HasDerivAt (fun z ↦ Real.exp (-(z - s) ^ 2))
              (-2 * (y - s) * Real.exp (-(y - s) ^ 2)) y := by
            convert h2exp.exp using 1; ring
          convert (h1.mul h2).deriv using 1; ring
        have hc0 : deriv c (u s y) = 0 := deriv_const _ _
        rw [hdtt, hdxx, hc0]; dsimp [c]; ring }
  have hpt_bd : ∀ y : ℝ, |4 * y * Real.exp (-(y ^ 2))| ^ (2 / (1 : ℝ)) ≤ 16 * (1 + y ^ 2)⁻¹ := by
    intro y
    have h1 : y ^ 2 + 1 ≤ Real.exp (y ^ 2) := Real.add_one_le_exp _
    have h2 : (y ^ 2 + 1) ^ 2 ≤ Real.exp (2 * y ^ 2) := by
      calc (y ^ 2 + 1) ^ 2 ≤ (Real.exp (y ^ 2)) ^ 2 := by gcongr
        _ = Real.exp (2 * y ^ 2) := by rw [← Real.exp_nat_mul]; ring_nf
    have h3 : Real.exp (-(2 * y ^ 2)) ≤ ((y ^ 2 + 1) ^ 2)⁻¹ := by
      rw [Real.exp_neg]; exact (inv_anti₀ (by positivity) h2)
    have h4 :
        |4 * y * Real.exp (-(y ^ 2))| ^ (2 / (1 : ℝ)) = 16 * y ^ 2 * Real.exp (-(2 * y ^ 2)) := by
      norm_num; rw [mul_pow, mul_pow, sq_abs, ← Real.exp_nat_mul]; ring_nf
    rw [h4]
    calc 16 * y ^ 2 * Real.exp (-(2 * y ^ 2))
        ≤ 16 * y ^ 2 * ((y ^ 2 + 1) ^ 2)⁻¹ := by gcongr
      _ ≤ 16 * (y ^ 2 + 1) * ((y ^ 2 + 1) ^ 2)⁻¹ := by gcongr; linarith
      _ = 16 * (1 + y ^ 2)⁻¹ := by field_simp [show (1 + y ^ 2) ≠ 0 by positivity]; ring
  have hinit_int : Integrable (fun x : ℝ ↦
      |riemannR c u 0 x| ^ (2 / (1 : ℝ)) + |riemannS c u 0 x| ^ (2 / (1 : ℝ))) volume := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦
        |riemannR c u 0 x| ^ (2 / (1 : ℝ)) + |riemannS c u 0 x| ^ (2 / (1 : ℝ))) volume := by
      have : (fun x : ℝ ↦
          |riemannR c u 0 x| ^ (2 / (1 : ℝ)) + |riemannS c u 0 x| ^ (2 / (1 : ℝ))) =
          fun x ↦ |4 * x * Real.exp (-(x ^ 2))| ^ (2 / (1 : ℝ)) := by
        ext x; rw [hR, hS]; simp
      rw [this]; exact (by fun_prop : Continuous fun x : ℝ ↦
        |4 * x * Real.exp (-(x ^ 2))| ^ (2 / (1 : ℝ))).aestronglyMeasurable
    refine (integrable_inv_one_add_sq.const_mul 16).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), hR, hS, sub_zero, abs_zero]
    simpa using hpt_bd x
  have hflux : ∀ ε > 0, ∃ M₀ : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, M₀ ≤ |x| →
      |c (u s x) * (|riemannR c u s x| ^ (2 / (1 : ℝ)) - |riemannS c u s x| ^ (2 / (1 : ℝ)))| ≤
        ε :=
    fun ε hε ↦ ⟨max 2 (16 / ε + 1), fun s hs x hx ↦ by
      have htri : |x| - |s| ≤ |x - s| := abs_sub_abs_le_abs_sub x s
      rw [abs_of_nonneg hs.1] at htri
      have hmx1 : 2 ≤ |x| := (le_max_left _ _).trans hx
      have hmx2 : 16 / ε + 1 ≤ |x| := (le_max_right _ _).trans hx
      have hge1 : 1 ≤ |x - s| := by linarith [hs.2]
      have hge_eps : 16 / ε ≤ |x - s| := by linarith [hs.2]
      rw [hR, hS]; dsimp [c]
      simp only [one_mul, abs_zero]
      have hzero : (0 : ℝ) ^ (2 / (1 : ℝ)) = 0 := by norm_num
      rw [hzero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have hbd := hpt_bd (x - s)
      have hnonneg : 0 ≤ |4 * (x - s) * Real.exp (-((x - s) ^ 2))| ^ (2 / (1 : ℝ)) := by positivity
      calc |4 * (x - s) * Real.exp (-((x - s) ^ 2))| ^ (2 / (1 : ℝ))
          ≤ 16 * (1 + (x - s) ^ 2)⁻¹ := hbd
        _ ≤ 16 * |x - s|⁻¹ := by gcongr; nlinarith [sq_abs (x - s)]
        _ ≤ ε := by
            rw [mul_inv_le_iff₀ (by positivity)]
            simpa [mul_comm] using (div_le_iff₀ hε).mp hge_eps⟩
  have hle := riemannLpEnergy_le_exp zero_lt_one le_rfl hsol ⟨zero_le_one, by norm_num⟩
    le_rfl le_rfl (fun _ _ _ ↦ zero_lt_one)
    (fun s _ x ↦ by rw [hR, abs_zero])
    (fun s _ x ↦ by rw [deriv_const, zero_div, abs_zero]) hinit_int hflux
  have hint1 : Integrable (fun x : ℝ ↦
      |riemannR c u 1 x| ^ (2 / (1 : ℝ)) + |riemannS c u 1 x| ^ (2 / (1 : ℝ))) volume :=
    integrable_rpow_sum_of_vanishing_flux zero_lt_one le_rfl hsol ⟨zero_le_one, by norm_num⟩
      le_rfl le_rfl (fun _ _ _ ↦ zero_lt_one)
      (fun s _ x ↦ by rw [hR, abs_zero])
      (fun s _ x ↦ by rw [deriv_const, zero_div, abs_zero]) hinit_int hflux
  have hpos : 0 < riemannLpEnergy c u (2 / 1) 1 := by
    have hcont : Continuous (fun x : ℝ ↦
        |riemannR c u 1 x| ^ (2 / (1 : ℝ)) + |riemannS c u 1 x| ^ (2 / (1 : ℝ))) := by
      have : (fun x : ℝ ↦ |riemannR c u 1 x| ^ (2 / (1 : ℝ)) + |riemannS c u 1 x| ^ (2 / (1 : ℝ))) =
          fun x ↦ (4 * (x - 1) * Real.exp (-((x - 1) ^ 2))) ^ 2 := by
        ext x; rw [hR, hS]; norm_num; rw [mul_pow, mul_pow, sq_abs]; ring
      rw [this]; fun_prop
    have hsub : (∫ x in (2 : ℝ)..3,
        (|riemannR c u 1 x| ^ (2 / (1 : ℝ)) + |riemannS c u 1 x| ^ (2 / (1 : ℝ)))) ≤
        riemannLpEnergy c u (2 / (1 : ℝ)) 1 :=
      intervalIntegral_rpow_sum_le_riemannLpEnergy (by norm_num) hint1
    have hsub_pos : 0 < ∫ x in (2 : ℝ)..3,
        (|riemannR c u 1 x| ^ (2 / (1 : ℝ)) + |riemannS c u 1 x| ^ (2 / (1 : ℝ))) :=
      intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
        (fun x _ ↦ by positivity) ⟨2, ⟨by norm_num, by norm_num⟩, by
          rw [hR, hS]; norm_num; positivity⟩
    exact lt_of_lt_of_le hsub_pos hsub
  refine ⟨hpos, ?_⟩
  simpa using hle

end Papers.arxiv_2203_04807
