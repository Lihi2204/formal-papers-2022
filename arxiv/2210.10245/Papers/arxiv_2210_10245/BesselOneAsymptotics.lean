/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Wang, "A potential system with
   infinitely many critical periods", arXiv:2210.10245v2, https://arxiv.org/abs/2210.10245v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Large-Argument Hankel Asymptotic for $J_1(\xi)$

Self-contained proof of the leading large-argument asymptotic of $J_1(\xi)$ needed in Section 3
of `main.tex` (`arXiv:2210.10245v2`, line 284):
$$
J_1(\xi) - \sqrt{\frac{2}{\pi \xi}} \cos\!\left(\xi - \frac{3\pi}{4}\right) = O(\xi^{-3/2})
\qquad (\xi \to +\infty).
$$
The proof starts from Poisson's integral representation (`Real.besselJ_eq_poisson_integral` for
$\nu = 1$ from `PaperLib.Analysis.SpecialFunctions.Bessel`), deforms the contour on
$[-a, a] \times [0, R]$ via Cauchy's rectangle theorem as $a \to 1^-$ and $R \to \infty$, extracts
Watson's integral representation for $J_1(\xi)$, and bounds the $(1 + i u / (2\xi))^{1/2} - 1$
remainder via the mean-value inequality.

## Main declarations

* `Papers.arxiv_2210_10245.besselJ_one_sub_hankel_lead_isBigO`:
  $J_1(\xi) - \sqrt{2 / (\pi \xi)} \cos(\xi - 3\pi / 4) = O(\xi^{-3/2})$ as $\xi \to +\infty$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped ComplexConjugate Interval Topology

namespace Papers.arxiv_2210_10245

private lemma integrableOn_exp_neg_mul_rpow {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ s) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := s + 1) (by linarith)
  refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp [add_sub_cancel_right]

private lemma integrableOn_exp_neg_mul_rpow_scaled {x s : ℝ} (hx : 0 < x) (hs : -1 < s) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(x * y)) * y ^ s) (Ioi 0) := by
  have hbase := integrableOn_exp_neg_mul_rpow hs
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (f := fun u : ℝ ↦ Real.exp (-u) * u ^ s) 0 hx).mpr (by simpa using hbase)
  refine IntegrableOn.congr_fun (hcomp.const_mul (x ^ (-s)))
    (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow hx.le hy.le, mul_left_comm (x ^ (-s)), ← mul_assoc (x ^ (-s)),
    ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma re_one_sub_sq (z : ℂ) : (1 - z ^ 2).re = 1 - z.re ^ 2 + z.im ^ 2 := by
  rw [sub_re, one_re, sq, mul_re]; ring

private lemma re_one_sub_sq_ofReal (t : ℝ) : (1 - (t : ℂ) ^ 2).re = 1 - t ^ 2 := by
  rw [re_one_sub_sq]; simp

private lemma re_one_sub_sq_add_mul_I (a b : ℝ) :
    (1 - ((a : ℂ) + (b : ℂ) * I) ^ 2).re = 1 - a ^ 2 + b ^ 2 := by
  rw [re_one_sub_sq]; simp

private lemma one_add_I_mul_mem_slitPlane (y : ℝ) : 1 + I * (y : ℂ) ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by simp))

private lemma one_add_I_mul_ne_zero (y : ℝ) : 1 + I * (y : ℂ) ≠ 0 :=
  slitPlane_ne_zero (one_add_I_mul_mem_slitPlane y)

private lemma norm_cpow_half (w : ℂ) : ‖w ^ (1 / 2 : ℂ)‖ = ‖w‖ ^ (1 / 2 : ℝ) := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [norm_cpow_of_ne_zero hw]; simp

private def watsonF (x : ℝ) (z : ℂ) : ℂ :=
  exp (I * (x : ℂ) * z) * (1 - z ^ 2) ^ (1 / 2 : ℂ)

private lemma differentiableOn_watsonF (x : ℝ) :
    DifferentiableOn ℂ (watsonF x) {z : ℂ | 0 < (1 - z ^ 2).re} := by
  intro z hz
  have hd1 : HasDerivAt (fun w : ℂ ↦ exp (I * (x : ℂ) * w))
      (exp (I * (x : ℂ) * z) * (I * (x : ℂ))) z := by
    simpa using ((hasDerivAt_id z).const_mul (I * (x : ℂ))).cexp
  have hd2 : HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2) ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * (1 - z ^ 2) ^ ((1 / 2 : ℂ) - 1) * (-(2 * z))) z := by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z)) z :=
      ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_pow 2 z)).congr_deriv (by ring)
    exact hsub.cpow_const (mem_slitPlane_iff.mpr (Or.inl hz))
  exact (hd1.mul hd2).differentiableAt.differentiableWithinAt

private lemma watson_rect_limit_a {x R : ℝ} (hx : 0 < x) (hR : 0 < R) :
    (∫ t in (-1 : ℝ)..1, watsonF x (t : ℂ)) =
      (∫ t in (-1 : ℝ)..1, watsonF x ((t : ℂ) + (R : ℂ) * I)) -
        I * (∫ y in (0 : ℝ)..R, watsonF x (1 + (y : ℂ) * I)) +
        I * (∫ y in (0 : ℝ)..R, watsonF x (-1 + (y : ℂ) * I)) := by
  let a : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have ha_bounds : ∀ n : ℕ, 1 / 2 ≤ a n ∧ a n < 1 := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [n.cast_nonneg (α := ℝ)]
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn
    have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have ha_tend : Tendsto a atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [a] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hrect : ∀ n : ℕ, (∫ t in (-a n)..(a n), watsonF x (t : ℂ)) =
      (∫ t in (-a n)..(a n), watsonF x ((t : ℂ) + (R : ℂ) * I)) -
        I * (∫ y in (0 : ℝ)..R, watsonF x ((a n : ℂ) + (y : ℂ) * I)) +
        I * (∫ y in (0 : ℝ)..R, watsonF x (-(a n : ℂ) + (y : ℂ) * I)) := fun n ↦ by
    have hsub : [[-a n, a n]] ×ℂ [[(0 : ℝ), R]] ⊆ {z : ℂ | 0 < (1 - z ^ 2).re} := by
      intro z hz
      have hre : z.re ∈ Icc (-a n) (a n) := by
        simpa [uIcc_of_le (show -a n ≤ a n by linarith [(ha_bounds n).1])] using hz.1
      rw [mem_ofPred_eq, re_one_sub_sq]
      have hsq : z.re ^ 2 ≤ (a n) ^ 2 := by nlinarith [hre.1, hre.2, (ha_bounds n).1]
      nlinarith [(ha_bounds n).1, (ha_bounds n).2, sq_nonneg z.im]
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (watsonF x)
      ((-a n : ℝ) : ℂ) ((a n : ℂ) + (R : ℂ) * I)
      ((differentiableOn_watsonF x).mono (by simpa using hsub))
    simp only [ofReal_re, ofReal_im, neg_re, neg_im, add_re, add_im, mul_re, mul_im, I_re, I_im,
      mul_zero, zero_mul, mul_one, add_zero, sub_zero, zero_add, neg_zero, ofReal_zero,
      smul_eq_mul, ofReal_neg] at hc
    linear_combination hc
  have hbot : Tendsto (fun n : ℕ ↦ ∫ t in (-a n)..(a n), watsonF x (t : ℂ)) atTop
      (𝓝 (∫ t in (-1 : ℝ)..1, watsonF x (t : ℂ))) := by
    have hrewrite : ∀ n : ℕ, (∫ t in (-a n)..(a n), watsonF x (t : ℂ)) =
        ∫ t in Ioc (-1 : ℝ) 1,
          (Ioc (-a n) (a n)).indicator (fun s : ℝ ↦ watsonF x (s : ℂ)) t := fun n ↦ by
      rw [intervalIntegral.integral_of_le (by linarith [(ha_bounds n).1]),
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Ioc_subset_Ioc (by linarith [(ha_bounds n).2]) (ha_bounds n).2.le)]
    rw [intervalIntegral.integral_of_le (by norm_num)]
    simp_rw [hrewrite]
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      (fun n ↦ ?_) (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n ↦ ?_) ?_
    · have hcont_sub : ContinuousOn (fun s : ℝ ↦ watsonF x (s : ℂ)) (Ioo (-a n) (a n)) :=
        (differentiableOn_watsonF x).continuousOn.comp continuous_ofReal.continuousOn
          fun t ht ↦ by
            rw [mem_ofPred_eq, re_one_sub_sq_ofReal]
            nlinarith [ht.1, ht.2, (ha_bounds n).2]
      have hae : AEStronglyMeasurable (fun s : ℝ ↦ watsonF x (s : ℂ))
          (volume.restrict (Ioc (-a n) (a n))) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact hcont_sub.aestronglyMeasurable measurableSet_Ioo
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Ioc_subset_Ioc (by linarith [(ha_bounds n).2]) (ha_bounds n).2.le)]
      exact hae
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      by_cases hmem : t ∈ Ioc (-a n) (a n)
      · rw [indicator_of_mem hmem]
        have hpos : 0 ≤ 1 - t ^ 2 := by nlinarith [hmem.1, hmem.2, (ha_bounds n).2]
        have hle1 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
        dsimp only [watsonF]
        rw [norm_mul, Complex.norm_exp, show (I * (x : ℂ) * (t : ℂ)).re = 0 by simp, Real.exp_zero,
          one_mul, norm_cpow_half,
          show (1 : ℂ) - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
          norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
        exact Real.rpow_le_one hpos hle1 (by norm_num)
      · rw [indicator_of_notMem hmem, norm_zero]
        exact zero_le_one
    · have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne1] with t ht ht1
      have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hev : ∀ᶠ n in atTop, t ∈ Ioc (-a n) (a n) := by
        filter_upwards [ha_tend.eventually (Ioi_mem_nhds ht_lt),
          ha_tend.eventually (Ioi_mem_nhds (by linarith [ht.1] : -t < 1))] with n h1 h2
        exact ⟨by linarith, h1.le⟩
      exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (indicator_of_mem hn _).symm)
  have htop : Tendsto (fun n : ℕ ↦ ∫ t in (-a n)..(a n), watsonF x ((t : ℂ) + (R : ℂ) * I)) atTop
      (𝓝 (∫ t in (-1 : ℝ)..1, watsonF x ((t : ℂ) + (R : ℂ) * I))) := by
    let g : ℝ → ℂ := fun t ↦ watsonF x ((t : ℂ) + (R : ℂ) * I)
    have hcont : ContinuousOn g (Icc (-1) 1) :=
      (differentiableOn_watsonF x).continuousOn.comp
        (continuous_ofReal.add continuous_const).continuousOn fun t ht ↦ by
          rw [mem_ofPred_eq, re_one_sub_sq_add_mul_I]; nlinarith [ht.1, ht.2, sq_pos_of_pos hR]
    have hcont_int : ContinuousOn (fun u : ℝ ↦ ∫ t in (-u)..u, g t) (Icc 0 1) := by
      have h1 : ContinuousOn (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, g t) (Icc 0 1) :=
        (intervalIntegral.continuousOn_primitive_interval (a := 0) (b := 1)
          ((hcont.mono (by rw [uIcc_of_le zero_le_one]; exact Icc_subset_Icc (by norm_num) le_rfl)
            ).integrableOn_uIcc (μ := volume))).mono (by rw [uIcc_of_le zero_le_one])
      have h2 : ContinuousOn (fun u : ℝ ↦ ∫ t in (0 : ℝ)..(-u), g t) (Icc 0 1) := by
        have h2' := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := -1)
          ((hcont.mono (by
            rw [uIcc_of_ge (by norm_num : (-1 : ℝ) ≤ 0)]
            exact Icc_subset_Icc le_rfl (by norm_num))).integrableOn_uIcc (μ := volume))
        exact h2'.comp continuous_neg.continuousOn fun u hu ↦ by
          rw [uIcc_of_ge (by norm_num : (-1 : ℝ) ≤ 0)]
          exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      refine (h1.sub h2).congr fun u hu ↦ ?_
      have hi1 : IntervalIntegrable g volume (-u) 0 :=
        (hcont.mono (by
          rw [uIcc_of_le (by linarith [hu.1])]
          exact Icc_subset_Icc (by linarith [hu.2]) (by norm_num))).intervalIntegrable
      have hi2 : IntervalIntegrable g volume 0 u :=
        (hcont.mono (by
          rw [uIcc_of_le hu.1]; exact Icc_subset_Icc (by norm_num) hu.2)).intervalIntegrable
      dsimp only [Pi.sub_apply]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_symm 0 (-u)]; ring
    have hcomp := (hcont_int.continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tend
        (Eventually.of_forall fun n ↦ ⟨by linarith [(ha_bounds n).1], (ha_bounds n).2.le⟩))
    exact hcomp.congr fun _ ↦ rfl
  have hvert : ∀ s : ℝ, |s| = 1 → Tendsto (fun n : ℕ ↦ ∫ y in (0 : ℝ)..R,
      watsonF x ((s * a n : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y in (0 : ℝ)..R, watsonF x ((s : ℂ) + (y : ℂ) * I))) := fun s hs ↦ by
    simp_rw [intervalIntegral.integral_of_le hR.le]
    let B : ℝ := (2 + R ^ 2) ^ (1 / 2 : ℝ)
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ B)
      (fun n ↦ ?_) (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n ↦ ?_) ?_
    · have hcont_v : ContinuousOn (fun y : ℝ ↦ watsonF x ((s * a n : ℂ) + (y : ℂ) * I))
          (Ioo 0 R) :=
        (differentiableOn_watsonF x).continuousOn.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
          fun y hy ↦ by
            have hsq : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
            rw [mem_ofPred_eq, ← ofReal_mul, re_one_sub_sq_add_mul_I]
            nlinarith [(ha_bounds n).1, (ha_bounds n).2, sq_pos_of_pos hy.1, hsq,
              show (s * a n) ^ 2 = s ^ 2 * a n ^ 2 by ring]
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hcont_v.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      dsimp only [watsonF, B]
      have hsq : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
      have hre_exp : (I * (x : ℂ) * ((s * a n : ℂ) + (y : ℂ) * I)).re = -(x * y) := by simp
      rw [norm_mul, Complex.norm_exp, norm_cpow_half, hre_exp]
      have hexp : Real.exp (-(x * y)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hx, hy.1])
      have hhi : ‖1 - ((s * a n : ℂ) + (y : ℂ) * I) ^ 2‖ ≤ 2 + R ^ 2 := by
        calc ‖1 - ((s * a n : ℂ) + (y : ℂ) * I) ^ 2‖
            ≤ ‖(1 : ℂ)‖ + ‖((s * a n : ℂ) + (y : ℂ) * I) ^ 2‖ := norm_sub_le _ _
          _ = 1 + (a n ^ 2 + y ^ 2) := by
              rw [norm_one, norm_pow, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
              nlinarith [hsq]
          _ ≤ 2 + R ^ 2 := by nlinarith [(ha_bounds n).1, (ha_bounds n).2, hy.1, hy.2]
      calc Real.exp (-(x * y)) * ‖1 - ((s * a n : ℂ) + (y : ℂ) * I) ^ 2‖ ^ (1 / 2 : ℝ)
          ≤ 1 * (2 + R ^ 2) ^ (1 / 2 : ℝ) :=
            mul_le_mul hexp (Real.rpow_le_rpow (norm_nonneg _) hhi (by norm_num))
              (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one
        _ = (2 + R ^ 2) ^ (1 / 2 : ℝ) := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hsq : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
      have hcont_z : ContinuousAt (watsonF x) ((s : ℂ) + (y : ℂ) * I) :=
        ((differentiableOn_watsonF x).continuousOn.continuousAt
          ((isOpen_lt continuous_const (continuous_re.comp
            (continuous_const.sub (continuous_pow 2)))).mem_nhds (by
              change 0 < (1 - ((s : ℂ) + (y : ℂ) * I) ^ 2).re
              rw [re_one_sub_sq]; simp; nlinarith [sq_pos_of_pos hy.1, hsq])))
      exact hcont_z.tendsto.comp (by
        simpa using ((continuous_const.mul continuous_ofReal).tendsto 1 |>.comp ha_tend).add
          (tendsto_const_nhds (x := (y : ℂ) * I)))
  have hv1 := hvert 1 (by simp)
  have hvm1 := hvert (-1) (by simp)
  simp only [one_mul, neg_mul, ofReal_one, ofReal_neg] at hv1 hvm1
  have hrhs := (htop.sub (hv1.const_mul I)).add (hvm1.const_mul I)
  exact tendsto_nhds_unique hbot (hrhs.congr fun n ↦ (hrect n).symm)

private lemma integrableOn_watsonF_vert {x : ℝ} (hx : 0 < x) (s : ℝ) (hs : |s| = 1) :
    IntegrableOn (fun y : ℝ ↦ watsonF x ((s : ℂ) + (y : ℂ) * I)) (Ioi 0) := by
  have hsq : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  have hcont : ContinuousOn (fun y : ℝ ↦ watsonF x ((s : ℂ) + (y : ℂ) * I)) (Ioi 0) :=
    (differentiableOn_watsonF x).continuousOn.comp
      (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn fun y hy ↦ by
        rw [mem_ofPred_eq, re_one_sub_sq_add_mul_I]; nlinarith [sq_pos_of_pos hy.out, hsq]
  have hdom : IntegrableOn (fun y : ℝ ↦ Real.exp (-(x * y)) * 1 + Real.exp (-(x * y)) * y)
      (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow_scaled hx (s := 0) (by norm_num)).congr_fun
      (fun y _ ↦ by simp) measurableSet_Ioi |>.add
      ((integrableOn_exp_neg_mul_rpow_scaled hx (s := 1) (by norm_num)).congr_fun
        (fun y _ ↦ by simp) measurableSet_Ioi)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  have hre_exp : (I * (x : ℂ) * ((s : ℂ) + (y : ℂ) * I)).re = -(x * y) := by simp
  have hnorm : ‖1 - ((s : ℂ) + (y : ℂ) * I) ^ 2‖ ≤ (1 + y) ^ 2 := by
    have h1 : 1 - ((s : ℂ) + (y : ℂ) * I) ^ 2 = ((y ^ 2 : ℝ) : ℂ) - 2 * (s : ℂ) * (y : ℂ) * I := by
      have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
      push_cast; rw [add_sq, mul_pow, I_sq, hsC]; ring
    calc ‖1 - ((s : ℂ) + (y : ℂ) * I) ^ 2‖
        = ‖((y ^ 2 : ℝ) : ℂ) - 2 * (s : ℂ) * (y : ℂ) * I‖ := by rw [h1]
      _ ≤ ‖((y ^ 2 : ℝ) : ℂ)‖ + ‖2 * (s : ℂ) * (y : ℂ) * I‖ := norm_sub_le _ _
      _ = y ^ 2 + 2 * y := by
          rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y),
            norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs, hs,
            mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hy, norm_I, mul_one]
      _ ≤ (1 + y) ^ 2 := by nlinarith
  have hcpow : ‖1 - ((s : ℂ) + (y : ℂ) * I) ^ 2‖ ^ (1 / 2 : ℝ) ≤ 1 + y := by
    calc ‖1 - ((s : ℂ) + (y : ℂ) * I) ^ 2‖ ^ (1 / 2 : ℝ)
        ≤ ((1 + y) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num)
      _ = 1 + y := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
  dsimp only [watsonF]
  rw [norm_mul, Complex.norm_exp, norm_cpow_half, hre_exp]
  calc Real.exp (-(x * y)) * ‖1 - ((s : ℂ) + (y : ℂ) * I) ^ 2‖ ^ (1 / 2 : ℝ)
      ≤ Real.exp (-(x * y)) * (1 + y) := mul_le_mul_of_nonneg_left hcpow (Real.exp_pos _).le
    _ = Real.exp (-(x * y)) * 1 + Real.exp (-(x * y)) * y := by ring

private lemma watson_contour_identity {x : ℝ} (hx : 0 < x) :
    (∫ t in (-1 : ℝ)..1, watsonF x (t : ℂ)) =
      -I * (∫ y in Ioi (0 : ℝ), watsonF x (1 + (y : ℂ) * I)) +
        I * (∫ y in Ioi (0 : ℝ), watsonF x (-1 + (y : ℂ) * I)) := by
  have htop : Tendsto (fun R : ℝ ↦ ∫ t in (-1 : ℝ)..1, watsonF x ((t : ℂ) + (R : ℂ) * I))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdecay : Tendsto (fun R : ℝ ↦ (2 * Real.sqrt 3 / x) *
        ((x * R) ^ 1 * Real.exp (-(x * R)))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ u ^ 1 * Real.exp (-u)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa using (h0.comp (tendsto_id.const_mul_atTop hx)).const_mul (2 * Real.sqrt 3 / x)
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R (hR : 1 ≤ R)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hbound : ∀ t ∈ uIoc (-1 : ℝ) 1,
        ‖watsonF x ((t : ℂ) + (R : ℂ) * I)‖ ≤ Real.exp (-(x * R)) * (Real.sqrt 3 * R) := by
      intro t ht
      rw [uIoc_of_le (by norm_num)] at ht
      have hhi : ‖1 - ((t : ℂ) + (R : ℂ) * I) ^ 2‖ ≤ 3 * R ^ 2 := by
        calc ‖1 - ((t : ℂ) + (R : ℂ) * I) ^ 2‖
            ≤ ‖(1 : ℂ)‖ + ‖((t : ℂ) + (R : ℂ) * I) ^ 2‖ := norm_sub_le _ _
          _ = 1 + (t ^ 2 + R ^ 2) := by
              rw [norm_one, norm_pow, Complex.sq_norm, Complex.normSq_add_mul_I]
          _ ≤ 3 * R ^ 2 := by nlinarith [ht.1, ht.2]
      have hre_exp : (I * (x : ℂ) * ((t : ℂ) + (R : ℂ) * I)).re = -(x * R) := by simp
      dsimp only [watsonF]
      rw [norm_mul, Complex.norm_exp, norm_cpow_half, hre_exp]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc ‖1 - ((t : ℂ) + (R : ℂ) * I) ^ 2‖ ^ (1 / 2 : ℝ)
          ≤ (3 * R ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) hhi (by norm_num)
        _ = Real.sqrt 3 * R := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [show |1 - (-1 : ℝ)| = 2 by norm_num] at hint_le
    refine hint_le.trans_eq ?_
    rw [pow_one]; field_simp [hx.ne']
  have hv1 := intervalIntegral_tendsto_integral_Ioi 0
    (by simpa using integrableOn_watsonF_vert hx 1 (by simp)) tendsto_id
  have hvm1 := intervalIntegral_tendsto_integral_Ioi 0
    (by simpa using integrableOn_watsonF_vert hx (-1) (by simp)) tendsto_id
  have hrhs : Tendsto (fun R : ℝ ↦ (∫ t in (-1 : ℝ)..1, watsonF x ((t : ℂ) + (R : ℂ) * I)) -
      I * (∫ y in (0 : ℝ)..R, watsonF x (1 + (y : ℂ) * I)) +
      I * (∫ y in (0 : ℝ)..R, watsonF x (-1 + (y : ℂ) * I))) atTop
      (𝓝 (-I * (∫ y in Ioi (0 : ℝ), watsonF x (1 + (y : ℂ) * I)) +
        I * (∫ y in Ioi (0 : ℝ), watsonF x (-1 + (y : ℂ) * I)))) := by
    simpa [neg_mul] using (htop.sub (hv1.const_mul I)).add (hvm1.const_mul I)
  exact tendsto_nhds_unique tendsto_const_nhds
    (hrhs.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦ (watson_rect_limit_a hx hR).symm))

private lemma cpow_neg_I_mul_one_add_I_mul {y : ℝ} (hy : 0 < y) :
    (1 - (1 + (y : ℂ) * I) ^ 2) ^ (1 / 2 : ℂ) =
      ((2 * y : ℝ) : ℂ) ^ (1 / 2 : ℂ) * exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) *
        (1 + I * ((y / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) := by
  have hw2 : 1 + I * ((y / 2 : ℝ) : ℂ) ≠ 0 := one_add_I_mul_ne_zero (y / 2)
  have hfac : 1 - (1 + (y : ℂ) * I) ^ 2 =
      ((2 * y : ℝ) : ℂ) * ((-I) * (1 + I * ((y / 2 : ℝ) : ℂ))) := by
    push_cast; ring
  have harg1 : arg (-I) = -(Real.pi / 2) := arg_neg_I
  have harg2_nonneg : 0 ≤ arg (1 + I * ((y / 2 : ℝ) : ℂ)) :=
    arg_nonneg_iff.mpr (by simpa using (half_pos hy).le)
  have harg2_lt : arg (1 + I * ((y / 2 : ℝ) : ℂ)) < Real.pi / 2 :=
    arg_lt_pi_div_two_iff.mpr (Or.inl (by simp))
  have hmul_cpow : ((-I) * (1 + I * ((y / 2 : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
      (-I) ^ (1 / 2 : ℂ) * (1 + I * ((y / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) := by
    have h1 : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
    have hlo : -Real.pi < arg (-I) + arg (1 + I * ((y / 2 : ℝ) : ℂ)) := by
      rw [harg1]; linarith [Real.pi_pos, harg2_nonneg]
    have hhi : arg (-I) + arg (1 + I * ((y / 2 : ℝ) : ℂ)) ≤ Real.pi := by
      rw [harg1]; linarith [Real.pi_pos, harg2_lt]
    have hlog := log_mul h1 hw2 ⟨hlo, hhi⟩
    rw [cpow_def_of_ne_zero (mul_ne_zero h1 hw2), hlog, add_mul, exp_add,
      cpow_def_of_ne_zero h1, cpow_def_of_ne_zero hw2]
  have hnegI : (-I) ^ (1 / 2 : ℂ) = exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) := by
    have h1 : (-I : ℂ) = exp (-(I * ((Real.pi / 2 : ℝ) : ℂ))) := by
      rw [exp_neg, show I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℂ) * I) by push_cast; ring,
        exp_pi_div_two_mul_I, inv_I]
    have him : (-(I * ((Real.pi / 2 : ℝ) : ℂ))).im = -(Real.pi / 2) := by simp
    conv_lhs => rw [h1, cpow_def_of_ne_zero (exp_ne_zero _),
      log_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos])]
    congr 1; push_cast; ring
  have hmul2 : ((2 * y : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      ((-I) * (1 + I * ((y / 2 : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
      (((2 * y : ℝ) : ℂ) * ((-I) * (1 + I * ((y / 2 : ℝ) : ℂ)))) ^ (1 / 2 : ℂ) := by
    have hr : (0 : ℝ) < 2 * y := by positivity
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'),
      cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw2),
      cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hr.ne')
        (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw2)),
      ← exp_add, ← add_mul, ← ofReal_log hr.le,
      ← log_mul_ofReal (2 * y) hr _ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw2),
      ofReal_mul, ofReal_ofNat]
    congr 1; rw [mul_comm (-I * (1 + I * ((y / 2 : ℝ) : ℂ)))]
  rw [hfac, ← hmul2, hmul_cpow, hnegI, ← mul_assoc]

private def hankelAmpOne (x : ℝ) : ℂ :=
  (2 / Real.sqrt Real.pi : ℂ) *
    ∫ u in Ioi (0 : ℝ), (Real.exp (-u) * Real.sqrt u : ℂ) *
      (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ)

private lemma besselJ_one_eq_watson {x : ℝ} (hx : 0 < x) :
    Real.besselJ 1 x = Real.sqrt (2 / (Real.pi * x)) *
      (exp (I * ((x - 3 * Real.pi / 4 : ℝ) : ℂ)) * hankelAmpOne x).re := by
  have hpois := Real.besselJ_eq_poisson_integral (ν := 1) (x := x) (by norm_num) hx
  have hG32 : Real.Gamma (1 + 1 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hcont := watson_contour_identity hx
  have hconj : ∀ y : ℝ, 0 < y →
      watsonF x (-1 + (y : ℂ) * I) = conj (watsonF x (1 + (y : ℂ) * I)) := fun y hy ↦ by
    dsimp only [watsonF]
    rw [map_mul, ← exp_conj,
      show conj (I * (x : ℂ) * (1 + (y : ℂ) * I)) = I * (x : ℂ) * (-1 + (y : ℂ) * I) by
        simp; ring]
    congr 1
    have hre : 0 < (1 - (1 + (y : ℂ) * I) ^ 2).re := by
      have h1 : (1 - (((1 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2).re = 1 - 1 ^ 2 + y ^ 2 :=
        re_one_sub_sq_add_mul_I 1 y
      rw [ofReal_one] at h1; rw [h1]; nlinarith [sq_pos_of_pos hy]
    have harg : arg (1 - (1 + (y : ℂ) * I) ^ 2) ≠ Real.pi :=
      (arg_lt_pi_div_two_iff.mpr (Or.inl hre)).trans (by linarith [Real.pi_pos]) |>.ne
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      show 1 - (-1 + (y : ℂ) * I) ^ 2 = conj (1 - (1 + (y : ℂ) * I) ^ 2) by simp [sq]; ring,
      conj_cpow _ _ harg, conj_ofReal]
  have hconj_int : ∫ y in Ioi (0 : ℝ), watsonF x (-1 + (y : ℂ) * I) =
      conj (∫ y in Ioi (0 : ℝ), watsonF x (1 + (y : ℂ) * I)) := by
    rw [← integral_conj]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hconj y hy
  have hre_rhs : (-I * (∫ y in Ioi (0 : ℝ), watsonF x (1 + (y : ℂ) * I)) +
      I * (∫ y in Ioi (0 : ℝ), watsonF x (-1 + (y : ℂ) * I))).re =
      2 * (-I * (∫ y in Ioi (0 : ℝ), watsonF x (1 + (y : ℂ) * I))).re := by
    rw [hconj_int, show I * conj (∫ y in Ioi (0 : ℝ), watsonF x (1 + (y : ℂ) * I)) =
      conj (-I * (∫ y in Ioi (0 : ℝ), watsonF x (1 + (y : ℂ) * I))) by simp]
    simp; ring
  have hre_lhs : (∫ t in (-1 : ℝ)..1, watsonF x (t : ℂ)).re =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((1 : ℝ) - 1 / 2) * Real.cos (x * t) := by
    have hint : IntervalIntegrable (fun t : ℝ ↦ watsonF x (t : ℂ)) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      have hae : AEStronglyMeasurable (fun t : ℝ ↦ watsonF x (t : ℂ))
          (volume.restrict (Ioc (-1) 1)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact ((differentiableOn_watsonF x).continuousOn.comp continuous_ofReal.continuousOn
          fun t ht ↦ by rw [mem_ofPred_eq, re_one_sub_sq_ofReal]; nlinarith [ht.1, ht.2]
          ).aestronglyMeasurable measurableSet_Ioo
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
        IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc (-1) 1)).mono' hae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hpos : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      dsimp only [watsonF]
      rw [norm_mul, Complex.norm_exp, show (I * (x : ℂ) * (t : ℂ)).re = 0 by simp, Real.exp_zero,
        one_mul, norm_cpow_half,
        show (1 : ℂ) - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
        norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
      exact Real.rpow_le_one hpos (by nlinarith [sq_nonneg t]) (by norm_num)
    have hre_comm : (∫ t in (-1 : ℝ)..1, watsonF x (t : ℂ)).re =
        ∫ t in (-1 : ℝ)..1, (watsonF x (t : ℂ)).re := by
      simpa using (reCLM.intervalIntegral_comp_comm hint).symm
    rw [hre_comm]
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne1] with t ht1 ht
    rw [uIoc_of_le (by norm_num)] at ht
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, lt_of_le_of_ne ht.2 ht1]
    dsimp only [watsonF]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      show (1 : ℂ) - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow hpos.le, show I * (x : ℂ) * (t : ℂ) = ((x * t : ℝ) : ℂ) * I by push_cast; ring,
      mul_re, exp_ofReal_mul_I_re, ofReal_re, ofReal_im, mul_zero, sub_zero, mul_comm]
    norm_num
  have hnegI_int : -I * (∫ y in Ioi (0 : ℝ), watsonF x (1 + (y : ℂ) * I)) =
      ((Real.sqrt 2 * x ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2) : ℝ) : ℂ) *
        (exp (I * ((x - 3 * Real.pi / 4 : ℝ) : ℂ)) * hankelAmpOne x) := by
    rw [← integral_const_mul, hankelAmpOne]
    have hsimp : ∀ y : ℝ, 0 < y → -I * watsonF x (1 + (y : ℂ) * I) =
        exp (I * ((x - 3 * Real.pi / 4 : ℝ) : ℂ)) * (Real.sqrt 2 : ℂ) *
          ((Real.exp (-(x * y)) : ℂ) * ((y : ℂ) ^ (1 / 2 : ℂ)) *
            (1 + I * ((y / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) := fun y hy ↦ by
      dsimp only [watsonF]
      rw [cpow_neg_I_mul_one_add_I_mul hy, ofReal_mul,
        mul_cpow_ofReal_nonneg two_pos.le hy.le]
      have h2s : ((2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow two_pos.le,
          Real.sqrt_eq_rpow]
      have hnegI : (-I : ℂ) = exp (-(I * ((Real.pi / 2 : ℝ) : ℂ))) := by
        rw [exp_neg, show I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℂ) * I) by push_cast; ring,
          exp_pi_div_two_mul_I, inv_I]
      have hexp : -I * exp (I * (x : ℂ) * (1 + (y : ℂ) * I)) *
          exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) =
          exp (I * ((x - 3 * Real.pi / 4 : ℝ) : ℂ)) * (Real.exp (-(x * y)) : ℂ) := by
        rw [hnegI, ← exp_add, ← exp_add, ofReal_exp, ← exp_add]; congr 1
        push_cast; linear_combination (x : ℂ) * (y : ℂ) * I_sq
      rw [h2s]
      linear_combination (Real.sqrt 2 : ℂ) * (y : ℂ) ^ (1 / 2 : ℂ) *
        (1 + I * ((y / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) * hexp
    rw [setIntegral_congr_fun measurableSet_Ioi hsimp, integral_const_mul]
    have hchg : ∫ y in Ioi (0 : ℝ), (Real.exp (-(x * y)) : ℂ) * ((y : ℂ) ^ (1 / 2 : ℂ)) *
        (1 + I * ((y / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((x ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          ∫ u in Ioi (0 : ℝ), (Real.exp (-u) * Real.sqrt u : ℂ) *
            (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ) := by
      have hscale := integral_comp_mul_left_Ioi (fun u : ℝ ↦
        (Real.exp (-u) * Real.sqrt u : ℂ) *
          (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ)) 0 hx
      rw [mul_zero, Complex.real_smul] at hscale
      have hsub : ∀ y : ℝ, 0 < y →
          (Real.exp (-(x * y)) : ℂ) * ((y : ℂ) ^ (1 / 2 : ℂ)) *
              (1 + I * ((y / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
            ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((Real.exp (-(x * y)) * Real.sqrt (x * y) : ℂ) *
              (1 + I * ((x * y : ℝ) : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ)) := fun y hy ↦ by
        have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
        have hsq_xy : (Real.sqrt (x * y) : ℂ) =
            ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((y : ℂ) ^ (1 / 2 : ℂ)) := by
          rw [Real.sqrt_mul hx.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ofReal_mul,
            show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow hy.le]
        have hxpow : (x ^ (-(1 / 2 : ℝ)) : ℝ) * x ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
        have hxpowC : ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1 := by
          exact_mod_cast hxpow
        rw [show I * ((x * y : ℝ) : ℂ) / (2 * (x : ℂ)) = I * ((y / 2 : ℝ) : ℂ) by
          push_cast; field_simp [hxC], hsq_xy]
        linear_combination (Real.exp (-(x * y)) : ℂ) * (y : ℂ) ^ (1 / 2 : ℂ) *
          (1 + I * ((y / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) * hxpowC.symm
      rw [setIntegral_congr_fun measurableSet_Ioi hsub, integral_const_mul, hscale, ← mul_assoc]
      congr 1
      rw [← ofReal_mul, show x ^ (-(1 / 2 : ℝ)) * x⁻¹ = x ^ (-(3 / 2 : ℝ)) by
        rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]; congr 1; ring]
    rw [hchg]
    have hsqpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    push_cast
    field_simp [hsqpi]
  rw [hpois, hG32, ← hre_lhs, hcont, hre_rhs, hnegI_int, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero]
  have hpref : (x / 2) ^ (1 : ℝ) / (Real.sqrt Real.pi * (Real.sqrt Real.pi / 2)) *
      (2 * (Real.sqrt 2 * x ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2))) =
      Real.sqrt (2 / (Real.pi * x)) := by
    have hx_comb : x * x ^ (-(3 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx, show (1 : ℝ) + -(3 / 2) = -(1 / 2) by ring,
        Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
    have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    rw [Real.rpow_one, Real.sqrt_div two_pos.le, Real.sqrt_mul Real.pi_pos.le]
    calc x / 2 / (Real.sqrt Real.pi * (Real.sqrt Real.pi / 2)) *
          (2 * (Real.sqrt 2 * x ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2)))
        = Real.sqrt 2 * (x * x ^ (-(3 / 2 : ℝ))) *
            (Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by ring
      _ = Real.sqrt 2 * (Real.sqrt x)⁻¹ * (Real.sqrt Real.pi)⁻¹ := by
          rw [hx_comb]; field_simp [hsqpi]
      _ = Real.sqrt 2 / (Real.sqrt Real.pi * Real.sqrt x) := by field_simp [hsqpi, hsqx]
  linear_combination (exp (I * ((x - 3 * Real.pi / 4 : ℝ) : ℂ)) * hankelAmpOne x).re * hpref

private lemma norm_one_add_I_mul_cpow_half_sub_one_le {y : ℝ} (hy : 0 ≤ y) :
    ‖(1 + I * (y : ℂ)) ^ (1 / 2 : ℂ) - 1‖ ≤ y / 2 := by
  let f : ℝ → ℂ := fun t ↦ (1 + I * (t : ℂ)) ^ (1 / 2 : ℂ)
  have hf0 : f 0 = 1 := by simp [f]
  have hd : ∀ t : ℝ, HasDerivAt f
      ((1 / 2 : ℂ) * I * (1 + I * (t : ℂ)) ^ (-(1 / 2 : ℂ))) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + I * (s : ℂ)) I t :=
      ((hasDerivAt_const t (1 : ℂ)).add ((ofRealCLM.hasDerivAt (x := t)).const_mul I)
        ).congr_deriv (by simp)
    have hcp := ((hasDerivAt_id (1 + I * (t : ℂ))).cpow_const (c := (1 / 2 : ℂ))
      (one_add_I_mul_mem_slitPlane t)).comp t hlin
    refine hcp.congr_deriv ?_
    rw [id_eq]
    ring_nf
  have hbd : ∀ t ∈ Ico (0 : ℝ) y,
      ‖(1 / 2 : ℂ) * I * (1 + I * (t : ℂ)) ^ (-(1 / 2 : ℂ))‖ ≤ 1 / 2 := by
    intro t _
    have h1 : 1 ≤ ‖1 + I * (t : ℂ)‖ := by
      simpa using abs_re_le_norm (1 + I * (t : ℂ))
    have hne : 1 + I * (t : ℂ) ≠ 0 := one_add_I_mul_ne_zero t
    rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_I, mul_one,
      norm_cpow_of_ne_zero hne]
    have him : (-(1 / 2 : ℂ)).im = 0 := by simp
    have hre : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by simp
    rw [him, mul_zero, Real.exp_zero, div_one, hre]
    have hpow : ‖1 + I * (t : ℂ)‖ ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    linarith
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := f)
    (fun t _ ↦ (hd t).hasDerivWithinAt) hbd y ⟨hy, le_rfl⟩
  rw [hf0, sub_zero, mul_comm] at hmvt
  simpa [f, div_eq_mul_inv] using hmvt

private lemma norm_hankelAmpOne_sub_one_le {x : ℝ} (hx : 0 < x) :
    ‖hankelAmpOne x - 1‖ ≤ (3 / 8 : ℝ) * x⁻¹ := by
  have hint_base : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) * Real.sqrt u : ℂ)) (Ioi 0) := by
    have hR : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * Real.sqrt u) (Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow (s := 1 / 2) (by norm_num)).congr_fun
        (fun u _ ↦ by rw [Real.sqrt_eq_rpow]) measurableSet_Ioi
    simpa [ofReal_mul] using hR.ofReal (𝕜 := ℂ)
  have hval_base : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.sqrt u = Real.sqrt Real.pi / 2 := by
    have hG := Real.Gamma_eq_integral (s := 3 / 2) (by norm_num)
    have hcongr : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.sqrt u =
        ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ ((3 / 2 : ℝ) - 1) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    rw [hcongr, ← hG, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hval_32 : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (3 / 2 : ℝ) =
      3 * Real.sqrt Real.pi / 4 := by
    have hG := Real.Gamma_eq_integral (s := 5 / 2) (by norm_num)
    have hcongr : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (3 / 2 : ℝ) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ ((5 / 2 : ℝ) - 1) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]
    rw [hcongr, ← hG, show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hint_32 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (3 / 2 : ℝ)) (Ioi 0) :=
    integrableOn_exp_neg_mul_rpow (s := 3 / 2) (by norm_num)
  have hint_main : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) * Real.sqrt u : ℂ) *
      (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ)) (Ioi 0) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ (Real.exp (-u) * Real.sqrt u : ℂ) *
        (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ)) (Ioi 0) := by
      have h1 : Continuous (fun u : ℝ ↦ (Real.exp (-u) * Real.sqrt u : ℂ)) := by fun_prop
      have h2 : Continuous (fun u : ℝ ↦ (1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ)) := by
        refine continuous_iff_continuousAt.mpr fun u ↦ ?_
        refine ContinuousAt.cpow ?_ continuousAt_const ?_
        · fun_prop
        · rw [show 1 + I * (u : ℂ) / (2 * (x : ℂ)) = 1 + I * ((u / (2 * x) : ℝ) : ℂ) by
            push_cast; ring]
          exact one_add_I_mul_mem_slitPlane _
      exact (h1.mul h2).continuousOn
    have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (1 / 2 : ℝ) +
        (2 * x)⁻¹ * (Real.exp (-u) * u ^ (3 / 2 : ℝ))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow (s := 1 / 2) (by norm_num)).add (hint_32.const_mul _)
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hnorm : ‖(1 + I * ((u / (2 * x) : ℝ) : ℂ)) ^ (1 / 2 : ℂ)‖ ≤ 1 + u / (2 * x) := by
      calc ‖(1 + I * ((u / (2 * x) : ℝ) : ℂ)) ^ (1 / 2 : ℂ)‖
          ≤ ‖(1 + I * ((u / (2 * x) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) - 1‖ + ‖(1 : ℂ)‖ := by
            simpa using norm_add_le ((1 + I * ((u / (2 * x) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) - 1) 1
        _ ≤ (u / (2 * x)) / 2 + 1 := by
            rw [norm_one]
            exact add_le_add_left (norm_one_add_I_mul_cpow_half_sub_one_le (by positivity)) 1
        _ ≤ 1 + u / (2 * x) := by linarith [show 0 ≤ u / (2 * x) by positivity]
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _),
      show 1 + I * (u : ℂ) / (2 * (x : ℂ)) = 1 + I * ((u / (2 * x) : ℝ) : ℂ) by push_cast; ring]
    calc Real.exp (-u) * Real.sqrt u * ‖(1 + I * ((u / (2 * x) : ℝ) : ℂ)) ^ (1 / 2 : ℂ)‖
        ≤ Real.exp (-u) * Real.sqrt u * (1 + u / (2 * x)) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = Real.exp (-u) * u ^ (1 / 2 : ℝ) + (2 * x)⁻¹ * (Real.exp (-u) * u ^ (3 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow]
          have hu32 : u ^ (1 / 2 : ℝ) * u = u ^ (3 / 2 : ℝ) := by
            nth_rw 2 [← Real.rpow_one u]
            rw [← Real.rpow_add hu]; norm_num
          linear_combination (2 * x)⁻¹ * Real.exp (-u) * hu32
  have h1_eq : (1 : ℂ) = (2 / Real.sqrt Real.pi : ℂ) *
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u) * Real.sqrt u : ℂ) := by
    rw [show (fun u : ℝ ↦ (Real.exp (-u) * Real.sqrt u : ℂ)) =
        fun u : ℝ ↦ ((Real.exp (-u) * Real.sqrt u : ℝ) : ℂ) from by ext u; rw [ofReal_mul],
      integral_complex_ofReal, hval_base]
    have hsqpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    push_cast; field_simp [hsqpi]
  have hsub_eq : hankelAmpOne x - 1 = (2 / Real.sqrt Real.pi : ℂ) *
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u) * Real.sqrt u : ℂ) *
        ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ) - 1) := by
    calc hankelAmpOne x - 1
        = hankelAmpOne x - (2 / Real.sqrt Real.pi : ℂ) *
            ∫ u in Ioi (0 : ℝ), (Real.exp (-u) * Real.sqrt u : ℂ) := by rw [← h1_eq]
      _ = (2 / Real.sqrt Real.pi : ℂ) *
            ∫ u in Ioi (0 : ℝ), (Real.exp (-u) * Real.sqrt u : ℂ) *
              ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ) - 1) := by
          rw [hankelAmpOne, ← mul_sub, ← integral_sub hint_main hint_base]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          ring
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      ‖(Real.exp (-u) * Real.sqrt u : ℂ) *
        ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ) - 1)‖ ≤
      (4 * x)⁻¹ * (Real.exp (-u) * u ^ (3 / 2 : ℝ)) := by
    intro u (hu : 0 < u)
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _),
      show 1 + I * (u : ℂ) / (2 * (x : ℂ)) = 1 + I * ((u / (2 * x) : ℝ) : ℂ) by push_cast; ring]
    have hstep := norm_one_add_I_mul_cpow_half_sub_one_le (y := u / (2 * x)) (by positivity)
    have hu32 : u ^ (1 / 2 : ℝ) * u = u ^ (3 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one u]
      rw [← Real.rpow_add hu]; norm_num
    calc Real.exp (-u) * Real.sqrt u * ‖(1 + I * ((u / (2 * x) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) - 1‖
        ≤ Real.exp (-u) * Real.sqrt u * ((u / (2 * x)) / 2) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (4 * x)⁻¹ * (Real.exp (-u) * u ^ (3 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow]
          linear_combination (4 * x)⁻¹ * Real.exp (-u) * hu32
  have hrem_int : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) * Real.sqrt u : ℂ) *
      ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ) - 1)) (Ioi 0) := by
    refine (hint_main.sub hint_base).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply]; ring
  rw [hsub_eq, norm_mul, norm_div, Complex.norm_ofNat, norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
  have hint_le : ‖∫ u in Ioi (0 : ℝ), (Real.exp (-u) * Real.sqrt u : ℂ) *
        ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ) - 1)‖ ≤
      (4 * x)⁻¹ * (3 * Real.sqrt Real.pi / 4) := by
    calc ‖∫ u in Ioi (0 : ℝ), (Real.exp (-u) * Real.sqrt u : ℂ) *
            ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ) - 1)‖
        ≤ ∫ u in Ioi (0 : ℝ), ‖(Real.exp (-u) * Real.sqrt u : ℂ) *
            ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ) - 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (0 : ℝ), (4 * x)⁻¹ * (Real.exp (-u) * u ^ (3 / 2 : ℝ)) :=
          setIntegral_mono_on hrem_int.norm (hint_32.const_mul _) measurableSet_Ioi hpt
      _ = (4 * x)⁻¹ * (3 * Real.sqrt Real.pi / 4) := by rw [integral_const_mul, hval_32]
  have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc 2 / Real.sqrt Real.pi * ‖∫ u in Ioi (0 : ℝ), (Real.exp (-u) * Real.sqrt u : ℂ) *
          ((1 + I * (u : ℂ) / (2 * (x : ℂ))) ^ (1 / 2 : ℂ) - 1)‖
      ≤ 2 / Real.sqrt Real.pi * ((4 * x)⁻¹ * (3 * Real.sqrt Real.pi / 4)) := by gcongr
    _ = (3 / 8 : ℝ) * x⁻¹ := by field_simp [hsqpi, hx.ne']; ring

/-- Large-argument asymptotic expansion of `Real.besselJ 1` (`main.tex`, line 284):
`J_1(ξ) - √(2 / (π ξ)) * cos(ξ - 3π / 4) = O(ξ ^ (-3 / 2))` as `ξ → +∞`. -/
theorem besselJ_one_sub_hankel_lead_isBigO :
    IsBigO atTop
      (fun ξ : ℝ ↦ Real.besselJ 1 ξ -
        Real.sqrt (2 / (Real.pi * ξ)) * Real.cos (ξ - 3 * Real.pi / 4))
      (fun ξ : ℝ ↦ ξ ^ (-(3 / 2 : ℝ))) := by
  refine IsBigO.of_bound ((3 / 8 : ℝ) * Real.sqrt (2 / Real.pi)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
  have hξ_pos : 0 < ξ := lt_of_lt_of_le zero_lt_one hξ
  have hw := besselJ_one_eq_watson hξ_pos
  have hcos : Real.cos (ξ - 3 * Real.pi / 4) =
      (exp (I * ((ξ - 3 * Real.pi / 4 : ℝ) : ℂ))).re := by
    rw [show I * ((ξ - 3 * Real.pi / 4 : ℝ) : ℂ) = ((ξ - 3 * Real.pi / 4 : ℝ) : ℂ) * I by ring,
      exp_ofReal_mul_I_re]
  have hdiff : Real.besselJ 1 ξ -
      Real.sqrt (2 / (Real.pi * ξ)) * Real.cos (ξ - 3 * Real.pi / 4) =
      Real.sqrt (2 / (Real.pi * ξ)) *
        (exp (I * ((ξ - 3 * Real.pi / 4 : ℝ) : ℂ)) * (hankelAmpOne ξ - 1)).re := by
    rw [hw, hcos]
    have hre : (exp (I * ((ξ - 3 * Real.pi / 4 : ℝ) : ℂ)) * hankelAmpOne ξ).re -
        (exp (I * ((ξ - 3 * Real.pi / 4 : ℝ) : ℂ))).re =
        (exp (I * ((ξ - 3 * Real.pi / 4 : ℝ) : ℂ)) * (hankelAmpOne ξ - 1)).re := by
      rw [mul_sub, mul_one, sub_re]
    linear_combination Real.sqrt (2 / (Real.pi * ξ)) * hre
  have hre_norm : |(exp (I * ((ξ - 3 * Real.pi / 4 : ℝ) : ℂ)) * (hankelAmpOne ξ - 1)).re| ≤
      ‖hankelAmpOne ξ - 1‖ := by
    calc |(exp (I * ((ξ - 3 * Real.pi / 4 : ℝ) : ℂ)) * (hankelAmpOne ξ - 1)).re|
        ≤ ‖exp (I * ((ξ - 3 * Real.pi / 4 : ℝ) : ℂ)) * (hankelAmpOne ξ - 1)‖ := abs_re_le_norm _
      _ = ‖hankelAmpOne ξ - 1‖ := by
          rw [norm_mul,
            show I * ((ξ - 3 * Real.pi / 4 : ℝ) : ℂ) = ((ξ - 3 * Real.pi / 4 : ℝ) : ℂ) * I by
              ring,
            norm_exp_ofReal_mul_I, one_mul]
  have hrpow : Real.sqrt (ξ⁻¹) * ξ⁻¹ = ξ ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hξ_pos.le, ← Real.rpow_neg hξ_pos.le,
      ← Real.rpow_neg_one ξ, ← Real.rpow_add hξ_pos]
    norm_num
  have hsqrt_split : Real.sqrt (2 / (Real.pi * ξ)) = Real.sqrt (2 / Real.pi) * Real.sqrt (ξ⁻¹) := by
    rw [show (2 : ℝ) / (Real.pi * ξ) = (2 / Real.pi) * ξ⁻¹ by ring,
      Real.sqrt_mul (by positivity)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hξ_pos.le (-(3 / 2 : ℝ))), hdiff, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (2 / (Real.pi * ξ)) *
        |(exp (I * ((ξ - 3 * Real.pi / 4 : ℝ) : ℂ)) * (hankelAmpOne ξ - 1)).re|
      ≤ Real.sqrt (2 / (Real.pi * ξ)) * ‖hankelAmpOne ξ - 1‖ :=
        mul_le_mul_of_nonneg_left hre_norm (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (2 / (Real.pi * ξ)) * ((3 / 8 : ℝ) * ξ⁻¹) :=
        mul_le_mul_of_nonneg_left (norm_hankelAmpOne_sub_one_le hξ_pos) (Real.sqrt_nonneg _)
    _ = (3 / 8 : ℝ) * Real.sqrt (2 / Real.pi) * (Real.sqrt (ξ⁻¹) * ξ⁻¹) := by
        rw [hsqrt_split]; ring
    _ = (3 / 8 : ℝ) * Real.sqrt (2 / Real.pi) * ξ ^ (-(3 / 2 : ℝ)) := by rw [hrpow]

end Papers.arxiv_2210_10245
