/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Title: Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking
   Creators: Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   Source: arXiv:2203.16808 (v1, 2022-03-31), https://arxiv.org/abs/2203.16808
   Copyright: Copyright (c) 2022 Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work.
-/

public import Papers.arxiv_2203_16808.Defs
public import Papers.arxiv_2203_16808.SecondOrderAveraging
public import Papers.arxiv_2203_16808.NearIdentityShift
public import Papers.arxiv_2203_16808.NearIdentityBounds
public import Papers.arxiv_2203_16808.SingularPerturbationWellPosedness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Slow-Manifold Periodic Block-Averaging Grönwall Estimate (`arXiv:2203.16808v1`, Lemma B.2)

Periodic block-averaging and Grönwall error estimates for the slow variable `x(τ)` against the
second-order reduced trajectory `x̃(t₀ + ε² τ)` in Appendix B (`\thlabel{lem:A}`, lines 495–595)
of Abdelgalil, Eldesoukey, and Taha (`arXiv:2203.16808v1`):

* `Papers.arxiv_2203_16808.shifted_slow_block_gronwall`: uniform `O(ε)` slow-variable error
  bound on `[0, t_f / ε²]` given exponential boundary-layer decay of `z(τ)`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2203_16808

open ODE
universe u

/-! ### Periodic Block-Averaging Grönwall Estimate -/

section PeriodicBlockAveraging

private lemma integral_fderiv_reducedTildeF1_eq_zero {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F}
    {g₃ : E → F → ℝ → ℝ → F} {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (u₀ v₀ : E) (a θ₀ : ℝ) :
    ∫ s in a..(a + T), fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (s + θ₀)) u₀ v₀ = 0 := by
  obtain ⟨_, _, _, _, hT, _, _, _, _, _⟩ := isRegularSingPert_iff.mp hreg
  have hF1_c2 := hreg.contDiffParam_reducedTildeF1
  have hmean_shift : ∀ w : E, ∫ s in a..(a + T), reducedTildeF1 φ₀ f₁ w (s + θ₀) = 0 := fun w ↦ by
    have hper_w : Function.Periodic (fun s : ℝ ↦ reducedTildeF1 φ₀ f₁ w (s + θ₀)) T := fun s ↦ by
      dsimp only; rw [show s + T + θ₀ = (s + θ₀) + T by ring]
      exact hreg.reducedTildeF1_periodic w _
    have hshift := intervalIntegral.integral_comp_add_right (fun r ↦ reducedTildeF1 φ₀ f₁ w r) θ₀
      (a := 0) (b := T)
    rw [zero_add, add_comm T θ₀] at hshift
    rw [hper_w.intervalIntegral_add_eq a 0, zero_add, hshift,
      Function.Periodic.intervalIntegral_add_eq (fun r ↦ hreg.reducedTildeF1_periodic w r)
        θ₀ 0, zero_add, hreg.reducedTildeF1_integral_zero w]
  let R_seg : ℝ := ‖u₀‖ + ‖v₀‖ + 1
  have hper_df : ∀ (w : E) (s : ℝ), fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + T)) w =
      fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z s) w := fun w s ↦
    congrFun (congrArg (fderiv ℝ) (funext fun z ↦ hreg.reducedTildeF1_periodic z s)) w
  obtain ⟨L_seg, hL_seg0, hL_seg⟩ := (hF1_c2.fderiv_right).periodic_exists_lipschitzOn
    le_rfl hT hper_df (isCompact_closedBall (0 : E) R_seg)
  have hDF_cont : ∀ w : E,
      Continuous (fun s : ℝ ↦ fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) w v₀) := fun w ↦
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous).comp
      (((hF1_c2.fderiv_right.continuous).comp
        (continuous_const.prodMk (continuous_id.add continuous_const))).prodMk continuous_const)
  have h_small_h : ∀ h ∈ Ioo (0 : ℝ) 1,
      ‖∫ s in a..(a + T), fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) u₀ v₀‖ ≤
        (L_seg * ‖v₀‖ ^ 2 * T) * h := by
    intro h hh
    have hpt : ∀ s ∈ Icc a (a + T),
        ‖reducedTildeF1 φ₀ f₁ (u₀ + h • v₀) (s + θ₀) - reducedTildeF1 φ₀ f₁ u₀ (s + θ₀) -
          h • fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) u₀ v₀‖ ≤
          L_seg * ‖v₀‖ ^ 2 * h ^ 2 := by
      intro s _
      let g : ℝ → E := fun r ↦ reducedTildeF1 φ₀ f₁ (u₀ + r • v₀) (s + θ₀) -
        r • fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) u₀ v₀
      have hg_d : ∀ r ∈ Icc (0 : ℝ) h, HasDerivWithinAt g
          ((fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) (u₀ + r • v₀) -
            fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) u₀) v₀) (Icc 0 h) r := by
        intro r _
        have hdiff1 : DifferentiableAt ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) (u₀ + r • v₀) :=
          ((hF1_c2.contDiff (s + θ₀)).differentiable (by decide)) _
        have hd1 : HasDerivAt ((fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) ∘ fun t : ℝ ↦ u₀ + t • v₀)
            (fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) (u₀ + r • v₀) v₀) r :=
          hdiff1.hasFDerivAt.comp_hasDerivAt r (by
            simpa using ((hasDerivAt_id' r).smul_const v₀).const_add u₀)
        have hd2 : HasDerivAt
            (fun t : ℝ ↦ t • fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) u₀ v₀)
            (fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) u₀ v₀) r := by
          simpa using (hasDerivAt_id' r).smul_const
            (fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) u₀ v₀)
        exact (hd1.sub hd2).hasDerivWithinAt
      have hg_bnd : ∀ r ∈ Icc (0 : ℝ) h,
          ‖(fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) (u₀ + r • v₀) -
            fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) u₀) v₀‖ ≤
            L_seg * ‖v₀‖ ^ 2 * h := by
        intro r hr
        have hm1 : u₀ + r • v₀ ∈ closedBall (0 : E) R_seg := by
          rw [mem_closedBall, dist_zero_right]
          have hrv : ‖r • v₀‖ ≤ ‖v₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg hr.1]
            exact mul_le_of_le_one_left (norm_nonneg v₀) (hr.2.trans hh.2.le)
          exact (norm_add_le _ _).trans (by dsimp [R_seg]; linarith)
        have hm0 : u₀ ∈ closedBall (0 : E) R_seg :=
          mem_closedBall.mpr (by rw [dist_zero_right]; dsimp [R_seg]; linarith [norm_nonneg v₀])
        have hsub_n : ‖(u₀ + r • v₀) - u₀‖ ≤ h * ‖v₀‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1]
          exact mul_le_mul_of_nonneg_right hr.2 (norm_nonneg v₀)
        calc ‖(fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) (u₀ + r • v₀) -
              fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) u₀) v₀‖
            ≤ ‖fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) (u₀ + r • v₀) -
                fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) u₀‖ * ‖v₀‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (L_seg * ‖(u₀ + r • v₀) - u₀‖) * ‖v₀‖ :=
              mul_le_mul_of_nonneg_right (hL_seg (s + θ₀) _ hm1 _ hm0) (norm_nonneg v₀)
          _ ≤ (L_seg * (h * ‖v₀‖)) * ‖v₀‖ := by gcongr
          _ = L_seg * ‖v₀‖ ^ 2 * h := by ring
      have hmv := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le hg_d hg_bnd
        ⟨le_rfl, hh.1.le⟩ ⟨hh.1.le, le_rfl⟩
      rw [show g 0 = reducedTildeF1 φ₀ f₁ u₀ (s + θ₀) by simp [g], sub_zero,
        Real.norm_of_nonneg hh.1.le] at hmv
      dsimp [g] at hmv; rw [reducedTildeF1_def]
      calc ‖f₁ (u₀ + h • v₀) (φ₀ (u₀ + h • v₀)) (s + θ₀) - f₁ u₀ (φ₀ u₀) (s + θ₀) -
              h • fderiv ℝ (fun z ↦ f₁ z (φ₀ z) (s + θ₀)) u₀ v₀‖
          = ‖f₁ (u₀ + h • v₀) (φ₀ (u₀ + h • v₀)) (s + θ₀) -
              h • fderiv ℝ (fun z ↦ f₁ z (φ₀ z) (s + θ₀)) u₀ v₀ - f₁ u₀ (φ₀ u₀) (s + θ₀)‖ := by
            congr 1; abel
        _ ≤ L_seg * ‖v₀‖ ^ 2 * h * h := hmv
        _ = L_seg * ‖v₀‖ ^ 2 * h ^ 2 := by ring
    have hcont_f1 : ∀ w : E, Continuous (fun s : ℝ ↦ reducedTildeF1 φ₀ f₁ w (s + θ₀)) := fun w ↦
      hF1_c2.continuous.comp (continuous_const.prodMk (continuous_id.add continuous_const))
    have hint_id : ∫ s in a..(a + T),
        (reducedTildeF1 φ₀ f₁ (u₀ + h • v₀) (s + θ₀) - reducedTildeF1 φ₀ f₁ u₀ (s + θ₀) -
          h • fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) u₀ v₀) =
        -(h • ∫ s in a..(a + T), fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) u₀ v₀) := by
      rw [intervalIntegral.integral_sub
        (f := fun s ↦ reducedTildeF1 φ₀ f₁ (u₀ + h • v₀) (s + θ₀) -
          reducedTildeF1 φ₀ f₁ u₀ (s + θ₀))
        (g := fun s ↦ h • fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) u₀ v₀)
        (((hcont_f1 (u₀ + h • v₀)).sub (hcont_f1 u₀)).intervalIntegrable _ _)
        ((continuous_const.smul (hDF_cont u₀)).intervalIntegrable _ _),
        intervalIntegral.integral_sub ((hcont_f1 (u₀ + h • v₀)).intervalIntegrable _ _)
          ((hcont_f1 u₀).intervalIntegrable _ _),
        hmean_shift (u₀ + h • v₀), hmean_shift u₀, sub_self, zero_sub,
        intervalIntegral.integral_smul]
    have hint_norm : ‖∫ s in a..(a + T),
        (reducedTildeF1 φ₀ f₁ (u₀ + h • v₀) (s + θ₀) - reducedTildeF1 φ₀ f₁ u₀ (s + θ₀) -
          h • fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + θ₀)) u₀ v₀)‖ ≤
        ∫ s in a..(a + T), (L_seg * ‖v₀‖ ^ 2 * h ^ 2) :=
      intervalIntegral.norm_integral_le_of_norm_le (by linarith : a ≤ a + T)
        (Eventually.of_forall fun s hs ↦ hpt s ⟨hs.1.le, hs.2⟩) intervalIntegrable_const
    rw [hint_id, norm_neg, norm_smul, Real.norm_of_nonneg hh.1.le,
      intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hint_norm
    exact ((le_div_iff₀' hh.1).mpr hint_norm).trans_eq (by field_simp [hh.1.ne'])
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  let C := L_seg * ‖v₀‖ ^ 2 * T
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let n : ℕ := ⌊C / δ⌋₊ + 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_left 2 ⌊C / δ⌋₊
    linarith
  have hCn : C * (n : ℝ)⁻¹ ≤ δ := by
    rw [mul_inv_le_iff₀ hn_pos]
    have h1 := Nat.lt_floor_add_one (C / δ)
    have h2 : ((⌊C / δ⌋₊ + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    push_cast at h1 h2; have hmul := (div_lt_iff₀ hδ).mp (by linarith : C / δ < (n : ℝ)); linarith
  linarith [h_small_h ((n : ℝ)⁻¹) ⟨inv_pos.mpr hn_pos, inv_lt_one_of_one_lt₀ hn_gt1⟩]

private lemma le_mul_exp_of_le_add_mul_integral {u : ℝ → ℝ} {a b δ K : ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K) (hu_cont : ContinuousOn u (Icc a b))
    (hu_le : ∀ t ∈ Icc a b, u t ≤ δ + K * ∫ s in a..t, u s) :
    ∀ t ∈ Icc a b, u t ≤ δ * Real.exp (K * (t - a)) := by
  let u_ext : ℝ → ℝ := fun s ↦ u (projIcc a b hab s)
  have hu_ext_cont : Continuous u_ext :=
    hu_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun s ↦ (projIcc a b hab s).2
  let W : ℝ → ℝ := fun t ↦ δ + K * ∫ s in a..t, u_ext s
  have hW_deriv (r : ℝ) : HasDerivAt W (K * u_ext r) r := by
    simpa only [add_zero] using
      (((hu_ext_cont.integral_hasStrictDerivAt a r).hasDerivAt).const_mul K).const_add δ
  have hW_eq (t : ℝ) (ht : t ∈ Icc a b) : W t = δ + K * ∫ s in a..t, u s :=
    congrArg (fun v ↦ δ + K * v) (intervalIntegral.integral_congr fun s hs ↦ by
      simp [u_ext, projIcc_of_mem hab (uIcc_subset_Icc ⟨le_rfl, hab⟩ ht hs)])
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := W) (f' := fun r ↦ K * u_ext r)
    (δ := δ) (K := K) (ε := 0) (a := a) (b := b)
    (fun r _ ↦ (hW_deriv r).continuousAt.continuousWithinAt)
    (fun r _ _ hr ↦ (hW_deriv r).hasDerivWithinAt.liminf_right_slope_le hr) (by simp [W])
    (fun r hr ↦ by
      have hr_icc := Ico_subset_Icc_self hr
      rw [show u_ext r = u r by simp [u_ext, projIcc_of_mem hab hr_icc], add_zero, hW_eq r hr_icc]
      exact mul_le_mul_of_nonneg_left (hu_le r hr_icc) hK)
  exact fun t ht ↦ (by rw [hW_eq t ht]; exact hu_le t ht : u t ≤ W t).trans
    ((hgr t ht).trans_eq (gronwallBound_ε0 δ K (t - a)))

private lemma slow_block_sum_ring
    (ε L_v1 L_v2 L_F1 L_F2 B_DF1 L_DF1 B_F1 B_F2 B_v1 B_v2 B_v3 T Iz IΔ : ℝ) :
    ((ε * L_v1 * Iz + ε * L_v2 * Iz) + L_F2 * ε ^ 2 * IΔ) + B_v3 * T * ε ^ 3 +
      ((B_DF1 * T + L_DF1 * (B_F1 + B_F2) * T ^ 2) * ε ^ 2 * (L_v1 + L_v2) * Iz +
        (B_DF1 * T * (L_F1 + L_F2) +
          L_DF1 * (B_F1 + B_F2) * T * (1 + T * (L_F1 + L_F2))) * ε ^ 2 * IΔ +
        (B_DF1 * T ^ 2 * B_v3 + L_DF1 * (B_F1 + B_F2) * T ^ 3 * B_v3 +
          L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 3) * ε ^ 3) =
    (ε * (L_v1 + L_v2) +
      (B_DF1 * T + L_DF1 * (B_F1 + B_F2) * T ^ 2) * ε ^ 2 * (L_v1 + L_v2)) * Iz +
      (L_F2 + B_DF1 * T * (L_F1 + L_F2) +
        L_DF1 * (B_F1 + B_F2) * T * (1 + T * (L_F1 + L_F2))) * ε ^ 2 * IΔ +
      (B_v3 * T + B_DF1 * T ^ 2 * B_v3 + L_DF1 * (B_F1 + B_F2) * T ^ 3 * B_v3 +
        L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 3) * ε ^ 3 := by ring

private lemma shifted_slow_p5_bound {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    {K_x : Set E} {L_v1 L_v2 B_v1 B_v2 B_v3 B_F1 B_F2 L_F1 L_F2 B_DF1 R_Kx R_big L_DF1 : ℝ}
    (hLv1 : 0 ≤ L_v1) (hLv2 : 0 ≤ L_v2) (hBv1 : 0 ≤ B_v1) (hBv2 : 0 ≤ B_v2) (hBv3 : 0 ≤ B_v3)
    (_hBF10 : 0 ≤ B_F1) (_hBF20 : 0 ≤ B_F2) (hLF10 : 0 ≤ L_F1) (hLF20 : 0 ≤ L_F2)
    (hBDF10 : 0 ≤ B_DF1) (hLDF10 : 0 ≤ L_DF1)
    (hBDF1 : ∀ w ∈ K_x, ∀ s : ℝ, ‖fderiv ℝ (fun u ↦ reducedTildeF1 φ₀ f₁ u s) w‖ ≤ B_DF1)
    (hRKx : K_x ⊆ closedBall (0 : E) R_Kx) (hRbig : R_big = 3 * max R_Kx 0 + 2)
    (hLDF1 : ∀ s : ℝ, ∀ w₁ ∈ closedBall (0 : E) R_big, ∀ w₂ ∈ closedBall (0 : E) R_big,
      ‖fderiv ℝ (fun u ↦ reducedTildeF1 φ₀ f₁ u s) w₁ -
        fderiv ℝ (fun u ↦ reducedTildeF1 φ₀ f₁ u s) w₂‖ ≤ L_DF1 * ‖w₁ - w₂‖)
    {t₀ ε ak bk : ℝ} {x xt : ℝ → E} {z : ℝ → F}
    (hT : 0 < T) (hε0 : 0 < ε) (hε_le1 : ε ≤ 1) (hbk : bk = ak + T)
    (hx_mem : ∀ s ∈ Icc ak bk, x s ∈ K_x) (hxt_mem : ∀ s ∈ Icc ak bk, xt s ∈ K_x)
    (hxc : ContinuousOn x (Icc ak bk)) (hxtc : ContinuousOn xt (Icc ak bk))
    (hΔ_seg : ∀ s ∈ Icc ak bk, ‖(x s - xt s) - (x ak - xt ak)‖ ≤
      (ε * (L_v1 + L_v2) * (∫ r in ak..bk, ‖z r‖) +
        ε * (L_F1 + L_F2) * (∫ r in ak..bk, ‖x r - xt r‖)) + B_v3 * T * ε ^ 3)
    (hx_seg : ∀ s ∈ Icc ak bk, ‖x s - x ak‖ ≤ (B_v1 + B_v2 + B_v3) * T * ε)
    (hxt_seg : ∀ s ∈ Icc ak bk, ‖xt s - xt ak‖ ≤ (B_F1 + B_F2) * T * ε) :
    ‖∫ s in ak..bk,
        ε • (reducedTildeF1 φ₀ f₁ (x s) (s + (ε ^ 2)⁻¹ * t₀) -
          reducedTildeF1 φ₀ f₁ (xt s) (s + (ε ^ 2)⁻¹ * t₀))‖ ≤
      (B_DF1 * T + L_DF1 * (B_F1 + B_F2) * T ^ 2) * ε ^ 2 * (L_v1 + L_v2) *
        (∫ s in ak..bk, ‖z s‖) +
      (B_DF1 * T * (L_F1 + L_F2) +
        L_DF1 * (B_F1 + B_F2) * T * (1 + T * (L_F1 + L_F2))) * ε ^ 2 *
        (∫ s in ak..bk, ‖x s - xt s‖) +
      (B_DF1 * T ^ 2 * B_v3 + L_DF1 * (B_F1 + B_F2) * T ^ 3 * B_v3 +
        L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 3) * ε ^ 3 := by
  have hak_le_bk : ak ≤ bk := by linarith
  have hεsq_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε_le1
  have hεcb_le : ε ^ 3 ≤ ε ^ 2 := by
    calc ε ^ 3 = ε ^ 2 * ε := by ring
      _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hε_le1 (sq_nonneg ε)
      _ = ε ^ 2 := mul_one _
  let θ : ℝ → ℝ := fun s ↦ s + (ε ^ 2)⁻¹ * t₀
  let Δ : ℝ → E := fun s ↦ x s - xt s
  have hθc : ContinuousOn θ (Icc ak bk) := (continuous_id.add continuous_const).continuousOn
  have hΔ_cont : ContinuousOn Δ (Icc ak bk) := hxc.sub hxtc
  have hf1_xc : ContinuousOn (fun s ↦ reducedTildeF1 φ₀ f₁ (x s) (θ s)) (Icc ak bk) :=
    hreg.contDiffParam_reducedTildeF1.continuous.comp_continuousOn (hxc.prodMk hθc)
  have hf1c : ContinuousOn (fun s ↦ reducedTildeF1 φ₀ f₁ (xt s) (θ s)) (Icc ak bk) :=
    hreg.contDiffParam_reducedTildeF1.continuous.comp_continuousOn (hxtc.prodMk hθc)
  let DF1_xak : ℝ → (E →L[ℝ] E) := fun s ↦
    fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s)) (x ak)
  let DF1_xtak : ℝ → (E →L[ℝ] E) := fun s ↦
    fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s)) (xt ak)
  let rem_x : ℝ → E := fun s ↦
    reducedTildeF1 φ₀ f₁ (x s) (θ s) - reducedTildeF1 φ₀ f₁ (x ak) (θ s) - DF1_xak s (x s - x ak)
  let rem_xt : ℝ → E := fun s ↦
    reducedTildeF1 φ₀ f₁ (xt s) (θ s) - reducedTildeF1 φ₀ f₁ (xt ak) (θ s) -
      DF1_xtak s (xt s - xt ak)
  have htaylor_seg : ∀ (u : ℝ → E) (C_u : ℝ), 0 ≤ C_u →
      (∀ s ∈ Icc ak bk, u s ∈ K_x) → (∀ s ∈ Icc ak bk, ‖u s - u ak‖ ≤ C_u * T * ε) →
      ∀ s ∈ Icc ak bk,
        ‖reducedTildeF1 φ₀ f₁ (u s) (θ s) - reducedTildeF1 φ₀ f₁ (u ak) (θ s) -
          fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s)) (u ak) (u s - u ak)‖ ≤
          L_DF1 * C_u ^ 2 * T ^ 2 * ε ^ 2 := by
    intro u C_u hCu hu_mem hu_seg s hs
    let g : ℝ → E := fun r ↦
      reducedTildeF1 φ₀ f₁ (u ak + r • (u s - u ak)) (θ s) -
        r • fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s)) (u ak) (u s - u ak)
    have hg_d : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g
        ((fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s)) (u ak + r • (u s - u ak)) -
          fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s)) (u ak)) (u s - u ak)) (Icc 0 1) r :=
      fun r _ ↦ by
      have hdiff1 : DifferentiableAt ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s))
          (u ak + r • (u s - u ak)) :=
        ((hreg.contDiffParam_reducedTildeF1.contDiff (θ s)).differentiable (by decide)) _
      have hlin : HasDerivAt (fun t : ℝ ↦ u ak + t • (u s - u ak)) (u s - u ak) r := by
        simpa using ((hasDerivAt_id' r).smul_const (u s - u ak)).const_add (u ak)
      have hd2 : HasDerivAt
          (fun t : ℝ ↦ t • fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s)) (u ak) (u s - u ak))
          (fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s)) (u ak) (u s - u ak)) r := by
        simpa using (hasDerivAt_id' r).smul_const _
      exact ((hdiff1.hasFDerivAt.comp_hasDerivAt r hlin).sub hd2).hasDerivWithinAt
    have hg_bnd : ∀ r ∈ Icc (0 : ℝ) 1,
        ‖(fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s)) (u ak + r • (u s - u ak)) -
          fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s)) (u ak)) (u s - u ak)‖ ≤
          L_DF1 * C_u ^ 2 * T ^ 2 * ε ^ 2 := fun r hr ↦ by
      have hus_norm : ‖u s‖ ≤ max R_Kx 0 :=
        (mem_closedBall_zero_iff.mp (hRKx (hu_mem s hs))).trans (le_max_left _ _)
      have huak_norm : ‖u ak‖ ≤ max R_Kx 0 :=
        (mem_closedBall_zero_iff.mp (hRKx (hu_mem ak ⟨le_rfl, hak_le_bk⟩))).trans (le_max_left _ _)
      have hm1 : u ak + r • (u s - u ak) ∈ closedBall (0 : E) R_big := by
        rw [mem_closedBall, dist_zero_right]
        have h1 : ‖r • (u s - u ak)‖ ≤ 2 * max R_Kx 0 := by
          rw [norm_smul, Real.norm_of_nonneg hr.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans
            ((norm_sub_le _ _).trans (by linarith only [hus_norm, huak_norm]))
        exact (norm_add_le _ _).trans (by rw [hRbig]; linarith [huak_norm, h1, le_max_right R_Kx 0])
      have hm2 : u ak ∈ closedBall (0 : E) R_big :=
        mem_closedBall_zero_iff.mpr (by rw [hRbig]; linarith [huak_norm, le_max_right R_Kx 0])
      calc ‖(fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s)) (u ak + r • (u s - u ak)) -
            fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s)) (u ak)) (u s - u ak)‖
          ≤ ‖fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s)) (u ak + r • (u s - u ak)) -
              fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s)) (u ak)‖ * ‖u s - u ak‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L_DF1 * ‖(u ak + r • (u s - u ak)) - u ak‖) * ‖u s - u ak‖ :=
            mul_le_mul_of_nonneg_right (hLDF1 (θ s) _ hm1 _ hm2) (norm_nonneg _)
        _ ≤ (L_DF1 * (C_u * T * ε)) * (C_u * T * ε) := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1]
            have h1 : r * ‖u s - u ak‖ ≤ C_u * T * ε :=
              (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (hu_seg s hs)
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hLDF10) (hu_seg s hs)
              (norm_nonneg _) (by positivity)
        _ = L_DF1 * C_u ^ 2 * T ^ 2 * ε ^ 2 := by ring
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg_d hg_bnd
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [show g 1 = reducedTildeF1 φ₀ f₁ (u s) (θ s) -
          fderiv ℝ (fun w ↦ reducedTildeF1 φ₀ f₁ w (θ s)) (u ak) (u s - u ak) by simp [g],
      show g 0 = reducedTildeF1 φ₀ f₁ (u ak) (θ s) by simp [g], sub_zero, norm_one, mul_one] at hmv
    convert hmv using 2; abel
  have hrem_x_le : ∀ s ∈ Icc ak bk,
      ‖rem_x s‖ ≤ L_DF1 * (B_v1 + B_v2 + B_v3) ^ 2 * T ^ 2 * ε ^ 2 :=
    htaylor_seg x (B_v1 + B_v2 + B_v3) (by positivity) hx_mem hx_seg
  have hrem_xt_le : ∀ s ∈ Icc ak bk,
      ‖rem_xt s‖ ≤ L_DF1 * (B_F1 + B_F2) ^ 2 * T ^ 2 * ε ^ 2 :=
    htaylor_seg xt (B_F1 + B_F2) (by positivity) hxt_mem hxt_seg
  have hp5_split : ∀ s : ℝ,
      reducedTildeF1 φ₀ f₁ (x s) (θ s) - reducedTildeF1 φ₀ f₁ (xt s) (θ s) =
        (reducedTildeF1 φ₀ f₁ (x ak) (θ s) - reducedTildeF1 φ₀ f₁ (xt ak) (θ s)) +
        DF1_xak s (Δ s - Δ ak) +
        (DF1_xak s - DF1_xtak s) (xt s - xt ak) +
        (rem_x s - rem_xt s) := fun s ↦ by
    dsimp only [rem_x, rem_xt, Δ]; simp only [sub_apply, map_sub]; abel
  have hmean0 : ∀ w : E, ∫ s in ak..bk, reducedTildeF1 φ₀ f₁ w (θ s) = 0 := fun w ↦ by
    rw [hbk]
    have hper_w : Function.Periodic (fun s : ℝ ↦ reducedTildeF1 φ₀ f₁ w (θ s)) T := fun s ↦ by
      dsimp [θ]; rw [show s + T + (ε ^ 2)⁻¹ * t₀ = s + (ε ^ 2)⁻¹ * t₀ + T by ring]
      exact hreg.reducedTildeF1_periodic w _
    have hshift := intervalIntegral.integral_comp_add_right
      (fun r ↦ reducedTildeF1 φ₀ f₁ w r) ((ε ^ 2)⁻¹ * t₀) (a := 0) (b := T)
    rw [zero_add, add_comm T] at hshift
    rw [hper_w.intervalIntegral_add_eq ak 0, zero_add, hshift,
      Function.Periodic.intervalIntegral_add_eq (fun r ↦ hreg.reducedTildeF1_periodic w r)
        ((ε ^ 2)⁻¹ * t₀) 0, zero_add, hreg.reducedTildeF1_integral_zero w]
  have hDF1_xak_c : Continuous (fun s : ℝ ↦ DF1_xak s) :=
    hreg.contDiffParam_reducedTildeF1.fderiv_right.continuous.comp
      (continuous_const.prodMk (continuous_id.add continuous_const))
  have hDF1_xtak_c : Continuous (fun s : ℝ ↦ DF1_xtak s) :=
    hreg.contDiffParam_reducedTildeF1.fderiv_right.continuous.comp
      (continuous_const.prodMk (continuous_id.add continuous_const))
  have hf1_xak_c : Continuous (fun s ↦ reducedTildeF1 φ₀ f₁ (x ak) (θ s)) :=
    hreg.contDiffParam_reducedTildeF1.continuous.comp
      (continuous_const.prodMk (continuous_id.add continuous_const))
  have hf1_xtak_c : Continuous (fun s ↦ reducedTildeF1 φ₀ f₁ (xt ak) (θ s)) :=
    hreg.contDiffParam_reducedTildeF1.continuous.comp
      (continuous_const.prodMk (continuous_id.add continuous_const))
  have htermA_c : ContinuousOn (fun s ↦
      reducedTildeF1 φ₀ f₁ (x ak) (θ s) - reducedTildeF1 φ₀ f₁ (xt ak) (θ s)) (Icc ak bk) :=
    hf1_xak_c.continuousOn.sub hf1_xtak_c.continuousOn
  have htermA : ∫ s in ak..bk,
      (reducedTildeF1 φ₀ f₁ (x ak) (θ s) - reducedTildeF1 φ₀ f₁ (xt ak) (θ s)) = 0 := by
    rw [intervalIntegral.integral_sub
        (hf1_xak_c.intervalIntegrable _ _) (hf1_xtak_c.intervalIntegrable _ _),
      hmean0 (x ak), hmean0 (xt ak), sub_self]
  have htermB_c : ContinuousOn (fun s ↦ DF1_xak s (Δ s - Δ ak)) (Icc ak bk) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn
      (hDF1_xak_c.continuousOn.prodMk (hΔ_cont.sub continuousOn_const))
  have htermC_c : ContinuousOn (fun s ↦ (DF1_xak s - DF1_xtak s) (xt s - xt ak)) (Icc ak bk) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((hDF1_xak_c.sub hDF1_xtak_c).continuousOn.prodMk (hxtc.sub continuousOn_const))
  have htermD_c : ContinuousOn (fun s ↦ rem_x s - rem_xt s) (Icc ak bk) :=
    ((hf1_xc.sub hf1_xak_c.continuousOn).sub
      (isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (hDF1_xak_c.continuousOn.prodMk (hxc.sub continuousOn_const)))).sub
    ((hf1c.sub hf1_xtak_c.continuousOn).sub
      (isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (hDF1_xtak_c.continuousOn.prodMk (hxtc.sub continuousOn_const))))
  have hp5_int_eq : ∫ s in ak..bk,
      ε • (reducedTildeF1 φ₀ f₁ (x s) (θ s) - reducedTildeF1 φ₀ f₁ (xt s) (θ s)) =
      ε • ((∫ s in ak..bk, DF1_xak s (Δ s - Δ ak)) +
        (∫ s in ak..bk, (DF1_xak s - DF1_xtak s) (xt s - xt ak)) +
        (∫ s in ak..bk, (rem_x s - rem_xt s))) := by
    rw [intervalIntegral.integral_smul]; congr 1
    refine (intervalIntegral.integral_congr fun s _ ↦ hp5_split s).trans ?_
    rw [intervalIntegral.integral_add
        (f := fun s ↦ reducedTildeF1 φ₀ f₁ (x ak) (θ s) - reducedTildeF1 φ₀ f₁ (xt ak) (θ s) +
          DF1_xak s (Δ s - Δ ak) + (DF1_xak s - DF1_xtak s) (xt s - xt ak))
        (g := fun s ↦ rem_x s - rem_xt s)
        (((htermA_c.add htermB_c).add htermC_c).intervalIntegrable_of_Icc hak_le_bk)
        (htermD_c.intervalIntegrable_of_Icc hak_le_bk),
      intervalIntegral.integral_add
        (f := fun s ↦ reducedTildeF1 φ₀ f₁ (x ak) (θ s) - reducedTildeF1 φ₀ f₁ (xt ak) (θ s) +
          DF1_xak s (Δ s - Δ ak))
        (g := fun s ↦ (DF1_xak s - DF1_xtak s) (xt s - xt ak))
        ((htermA_c.add htermB_c).intervalIntegrable_of_Icc hak_le_bk)
        (htermC_c.intervalIntegrable_of_Icc hak_le_bk),
      intervalIntegral.integral_add
        (f := fun s ↦ reducedTildeF1 φ₀ f₁ (x ak) (θ s) - reducedTildeF1 φ₀ f₁ (xt ak) (θ s))
        (g := fun s ↦ DF1_xak s (Δ s - Δ ak))
        (htermA_c.intervalIntegrable_of_Icc hak_le_bk)
        (htermB_c.intervalIntegrable_of_Icc hak_le_bk),
      htermA, zero_add]
  have htermB_le : ‖∫ s in ak..bk, DF1_xak s (Δ s - Δ ak)‖ ≤
      B_DF1 * T * (ε * (L_v1 + L_v2) * (∫ r in ak..bk, ‖z r‖) +
        ε * (L_F1 + L_F2) * (∫ r in ak..bk, ‖Δ r‖) + B_v3 * T * ε ^ 3) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le hak_le_bk
      (Eventually.of_forall fun s hs ↦ (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hBDF1 (x ak) (hx_mem ak ⟨le_rfl, hak_le_bk⟩) (θ s))
          (hΔ_seg s ⟨hs.1.le, hs.2⟩) (norm_nonneg _) hBDF10))
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hak_le_bk)
    rw [hbk] at h ⊢
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h
    exact h.trans_eq (by ring)
  have htermC_le : ‖∫ s in ak..bk, (DF1_xak s - DF1_xtak s) (xt s - xt ak)‖ ≤
      L_DF1 * (B_F1 + B_F2) * T * ε * ((∫ s in ak..bk, ‖Δ s‖) +
        T * (ε * (L_v1 + L_v2) * (∫ r in ak..bk, ‖z r‖) +
          ε * (L_F1 + L_F2) * (∫ r in ak..bk, ‖Δ r‖) + B_v3 * T * ε ^ 3)) := by
    have hxak_b : x ak ∈ closedBall (0 : E) R_big :=
      mem_closedBall_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp (hRKx (hx_mem ak ⟨le_rfl, hak_le_bk⟩))).trans
          (by have := le_max_left R_Kx (0 : ℝ); have := le_max_right R_Kx (0 : ℝ); linarith))
    have hxtak_b : xt ak ∈ closedBall (0 : E) R_big :=
      mem_closedBall_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp (hRKx (hxt_mem ak ⟨le_rfl, hak_le_bk⟩))).trans
          (by have := le_max_left R_Kx (0 : ℝ); have := le_max_right R_Kx (0 : ℝ); linarith))
    have hpt : ∀ s ∈ Icc ak bk,
        ‖(DF1_xak s - DF1_xtak s) (xt s - xt ak)‖ ≤
          L_DF1 * (B_F1 + B_F2) * T * ε * ‖Δ ak‖ := fun s hs ↦ by
      calc ‖(DF1_xak s - DF1_xtak s) (xt s - xt ak)‖
          ≤ ‖DF1_xak s - DF1_xtak s‖ * ‖xt s - xt ak‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L_DF1 * ‖Δ ak‖) * ((B_F1 + B_F2) * T * ε) :=
            mul_le_mul (hLDF1 (θ s) _ hxak_b _ hxtak_b) (hxt_seg s hs)
              (norm_nonneg _) (by positivity)
        _ = L_DF1 * (B_F1 + B_F2) * T * ε * ‖Δ ak‖ := by ring
    have hint1 := intervalIntegral.norm_integral_le_of_norm_le hak_le_bk
      (Eventually.of_forall fun s hs ↦ hpt s ⟨hs.1.le, hs.2⟩)
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hak_le_bk)
    rw [intervalIntegral.integral_const, smul_eq_mul, hbk, add_sub_cancel_left] at hint1
    let S_seg : ℝ := ε * (L_v1 + L_v2) * (∫ r in ak..bk, ‖z r‖) +
      ε * (L_F1 + L_F2) * (∫ r in ak..bk, ‖Δ r‖) + B_v3 * T * ε ^ 3
    have hΔak_int : T * ‖Δ ak‖ ≤ (∫ s in ak..bk, ‖Δ s‖) + T * S_seg := by
      have hint2 := intervalIntegral.integral_mono_on
        (f := fun _ ↦ ‖Δ ak‖) (g := fun s ↦ ‖Δ s‖ + S_seg) hak_le_bk
        (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hak_le_bk)
        ((hΔ_cont.norm.add continuousOn_const).intervalIntegrable_of_Icc (μ := volume) hak_le_bk)
        (fun s hs ↦ by
          have := norm_le_norm_add_norm_sub (Δ s) (Δ ak); have := hΔ_seg s hs; linarith)
      rw [intervalIntegral.integral_add (f := fun s ↦ ‖Δ s‖) (g := fun _ ↦ S_seg)
        (hΔ_cont.norm.intervalIntegrable_of_Icc (μ := volume) hak_le_bk)
        (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hak_le_bk),
        intervalIntegral.integral_const, intervalIntegral.integral_const,
        smul_eq_mul, smul_eq_mul, hbk, add_sub_cancel_left] at hint2
      rw [hbk]; exact hint2
    have h1 : ‖∫ s in ak..bk, (DF1_xak s - DF1_xtak s) (xt s - xt ak)‖ ≤
        L_DF1 * (B_F1 + B_F2) * T * ε * (T * ‖Δ ak‖) := by
      rw [hbk]; exact hint1.trans_eq (by ring)
    exact h1.trans (mul_le_mul_of_nonneg_left hΔak_int (by positivity))
  have htermD_le : ‖∫ s in ak..bk, (rem_x s - rem_xt s)‖ ≤
      L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 3 * ε ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le hak_le_bk
      (Eventually.of_forall fun s hs ↦ by
        calc ‖rem_x s - rem_xt s‖ ≤ ‖rem_x s‖ + ‖rem_xt s‖ := norm_sub_le _ _
          _ ≤ L_DF1 * (B_v1 + B_v2 + B_v3) ^ 2 * T ^ 2 * ε ^ 2 +
                L_DF1 * (B_F1 + B_F2) ^ 2 * T ^ 2 * ε ^ 2 :=
              add_le_add (hrem_x_le s ⟨hs.1.le, hs.2⟩) (hrem_xt_le s ⟨hs.1.le, hs.2⟩)
          _ = L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 2 * ε ^ 2 := by ring)
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hak_le_bk)
    rw [hbk] at h ⊢
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h
    exact h.trans_eq (by ring)
  rw [hp5_int_eq, norm_smul, Real.norm_of_nonneg hε0.le]
  have htri : ‖(∫ s in ak..bk, DF1_xak s (Δ s - Δ ak)) +
      (∫ s in ak..bk, (DF1_xak s - DF1_xtak s) (xt s - xt ak)) +
      ∫ s in ak..bk, (rem_x s - rem_xt s)‖ ≤
      (B_DF1 * T * (((ε * (L_v1 + L_v2) * ∫ r in ak..bk, ‖z r‖) +
        ε * (L_F1 + L_F2) * ∫ r in ak..bk, ‖Δ r‖) + B_v3 * T * ε ^ 3) +
      L_DF1 * (B_F1 + B_F2) * T * ε * ((∫ s in ak..bk, ‖Δ s‖) +
        T * (((ε * (L_v1 + L_v2) * ∫ r in ak..bk, ‖z r‖) +
          ε * (L_F1 + L_F2) * ∫ r in ak..bk, ‖Δ r‖) + B_v3 * T * ε ^ 3))) +
      L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 3 * ε ^ 2 := by
    calc ‖(∫ s in ak..bk, DF1_xak s (Δ s - Δ ak)) +
            (∫ s in ak..bk, (DF1_xak s - DF1_xtak s) (xt s - xt ak)) +
            ∫ s in ak..bk, (rem_x s - rem_xt s)‖
        ≤ ‖(∫ s in ak..bk, DF1_xak s (Δ s - Δ ak)) +
              (∫ s in ak..bk, (DF1_xak s - DF1_xtak s) (xt s - xt ak))‖ +
            ‖∫ s in ak..bk, (rem_x s - rem_xt s)‖ := norm_add_le _ _
      _ ≤ (‖∫ s in ak..bk, DF1_xak s (Δ s - Δ ak)‖ +
              ‖∫ s in ak..bk, (DF1_xak s - DF1_xtak s) (xt s - xt ak)‖) +
            ‖∫ s in ak..bk, (rem_x s - rem_xt s)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add htermB_le htermC_le) htermD_le
  have hIz_nn : 0 ≤ ∫ s in ak..bk, ‖z s‖ :=
    intervalIntegral.integral_nonneg hak_le_bk fun _ _ ↦ norm_nonneg _
  have h43 : B_DF1 * T ^ 2 * B_v3 * ε ^ 4 ≤ B_DF1 * T ^ 2 * B_v3 * ε ^ 3 := by
    have hε43 : ε ^ 4 ≤ ε ^ 3 := by
      calc ε ^ 4 = ε ^ 3 * ε := by ring
        _ ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left hε_le1 (by positivity)
        _ = ε ^ 3 := mul_one _
    exact mul_le_mul_of_nonneg_left hε43 (by positivity)
  have h53 : L_DF1 * (B_F1 + B_F2) * T ^ 3 * B_v3 * ε ^ 5 ≤
      L_DF1 * (B_F1 + B_F2) * T ^ 3 * B_v3 * ε ^ 3 := by
    have hε53 : ε ^ 5 ≤ ε ^ 3 := by
      calc ε ^ 5 = ε ^ 3 * ε ^ 2 := by ring
        _ ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left hεsq_le1 (by positivity)
        _ = ε ^ 3 := mul_one _
    exact mul_le_mul_of_nonneg_left hε53 (by positivity)
  have h32 : L_DF1 * (B_F1 + B_F2) * T ^ 2 * ε ^ 3 * (L_v1 + L_v2) * (∫ s in ak..bk, ‖z s‖) ≤
      L_DF1 * (B_F1 + B_F2) * T ^ 2 * ε ^ 2 * (L_v1 + L_v2) * (∫ s in ak..bk, ‖z s‖) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hεcb_le (by positivity)) (by positivity)) hIz_nn
  have hIΔ_nn : 0 ≤ ∫ s in ak..bk, ‖Δ s‖ :=
    intervalIntegral.integral_nonneg hak_le_bk fun _ _ ↦ norm_nonneg _
  have h32_Δ : L_DF1 * (B_F1 + B_F2) * T ^ 2 * ε ^ 3 * (L_F1 + L_F2) * (∫ s in ak..bk, ‖Δ s‖) ≤
      L_DF1 * (B_F1 + B_F2) * T ^ 2 * ε ^ 2 * (L_F1 + L_F2) * (∫ s in ak..bk, ‖Δ s‖) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hεcb_le (by positivity)) (by positivity)) hIΔ_nn
  calc ε * ‖(∫ s in ak..bk, DF1_xak s (Δ s - Δ ak)) +
          (∫ s in ak..bk, (DF1_xak s - DF1_xtak s) (xt s - xt ak)) +
          ∫ s in ak..bk, (rem_x s - rem_xt s)‖
      ≤ ε * (B_DF1 * T * (ε * (L_v1 + L_v2) * (∫ r in ak..bk, ‖z r‖) +
          ε * (L_F1 + L_F2) * (∫ r in ak..bk, ‖Δ r‖) + B_v3 * T * ε ^ 3) +
          L_DF1 * (B_F1 + B_F2) * T * ε * ((∫ s in ak..bk, ‖Δ s‖) +
            T * (ε * (L_v1 + L_v2) * (∫ r in ak..bk, ‖z r‖) +
              ε * (L_F1 + L_F2) * (∫ r in ak..bk, ‖Δ r‖) + B_v3 * T * ε ^ 3)) +
          L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 3 * ε ^ 2) :=
        mul_le_mul_of_nonneg_left htri hε0.le
    _ = B_DF1 * T * ε ^ 2 * (L_v1 + L_v2) * (∫ s in ak..bk, ‖z s‖) +
          L_DF1 * (B_F1 + B_F2) * T ^ 2 * ε ^ 3 * (L_v1 + L_v2) * (∫ s in ak..bk, ‖z s‖) +
          ((B_DF1 * T * (L_F1 + L_F2) + L_DF1 * (B_F1 + B_F2) * T) * ε ^ 2 *
              (∫ s in ak..bk, ‖Δ s‖) +
            L_DF1 * (B_F1 + B_F2) * T ^ 2 * ε ^ 3 * (L_F1 + L_F2) * (∫ s in ak..bk, ‖Δ s‖)) +
          (B_DF1 * T ^ 2 * B_v3 * ε ^ 4 +
            L_DF1 * (B_F1 + B_F2) * T ^ 3 * B_v3 * ε ^ 5 +
            L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 3 * ε ^ 3) := by ring
    _ ≤ (B_DF1 * T + L_DF1 * (B_F1 + B_F2) * T ^ 2) * ε ^ 2 * (L_v1 + L_v2) *
          (∫ s in ak..bk, ‖z s‖) +
        (B_DF1 * T * (L_F1 + L_F2) +
          L_DF1 * (B_F1 + B_F2) * T * (1 + T * (L_F1 + L_F2))) * ε ^ 2 *
          (∫ s in ak..bk, ‖x s - xt s‖) +
        (B_DF1 * T ^ 2 * B_v3 + L_DF1 * (B_F1 + B_F2) * T ^ 3 * B_v3 +
          L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 3) * ε ^ 3 := by
          dsimp only [Δ]
          have hlin1 : B_DF1 * T * ε ^ 2 * (L_v1 + L_v2) * (∫ s in ak..bk, ‖z s‖) +
              L_DF1 * (B_F1 + B_F2) * T ^ 2 * ε ^ 2 * (L_v1 + L_v2) * (∫ s in ak..bk, ‖z s‖) =
              (B_DF1 * T + L_DF1 * (B_F1 + B_F2) * T ^ 2) * ε ^ 2 * (L_v1 + L_v2) *
                (∫ s in ak..bk, ‖z s‖) := by ring
          have hlin2 : ((B_DF1 * T * (L_F1 + L_F2) + L_DF1 * (B_F1 + B_F2) * T) * ε ^ 2 *
                (∫ s in ak..bk, ‖Δ s‖) +
              L_DF1 * (B_F1 + B_F2) * T ^ 2 * ε ^ 2 * (L_F1 + L_F2) * (∫ s in ak..bk, ‖Δ s‖)) =
              (B_DF1 * T * (L_F1 + L_F2) +
                L_DF1 * (B_F1 + B_F2) * T * (1 + T * (L_F1 + L_F2))) * ε ^ 2 *
                (∫ s in ak..bk, ‖Δ s‖) := by ring
          linarith only [h43, h53, h32, h32_Δ, hlin1, hlin2]

private lemma shifted_slow_period_block_bound {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    {K_x : Set E} {L_v1 L_v2 B_v1 B_v2 B_v3 B_F1 B_F2 L_F1 L_F2 B_DF1 R_Kx R_big L_DF1 : ℝ}
    (hLv1 : 0 ≤ L_v1) (hLv2 : 0 ≤ L_v2)
    (hBv1 : 0 ≤ B_v1) (hBv2 : 0 ≤ B_v2) (hBv3 : 0 ≤ B_v3)
    (hBF10 : 0 ≤ B_F1) (hBF20 : 0 ≤ B_F2) (hLF10 : 0 ≤ L_F1) (hLF20 : 0 ≤ L_F2)
    (hBDF10 : 0 ≤ B_DF1) (hLDF10 : 0 ≤ L_DF1)
    (hBF1 : ∀ w ∈ K_x, ∀ s : ℝ, ‖reducedTildeF1 φ₀ f₁ w s‖ ≤ B_F1)
    (hBF2 : ∀ w ∈ K_x, ∀ s : ℝ, ‖reducedTildeF2 φ₀ A T f₁ f₂ g₁ w s‖ ≤ B_F2)
    (hLF1 : ∀ s : ℝ, ∀ w₁ ∈ K_x, ∀ w₂ ∈ K_x,
      ‖reducedTildeF1 φ₀ f₁ w₁ s - reducedTildeF1 φ₀ f₁ w₂ s‖ ≤ L_F1 * ‖w₁ - w₂‖)
    (hLF2 : ∀ s : ℝ, ∀ w₁ ∈ K_x, ∀ w₂ ∈ K_x,
      ‖reducedTildeF2 φ₀ A T f₁ f₂ g₁ w₁ s - reducedTildeF2 φ₀ A T f₁ f₂ g₁ w₂ s‖ ≤
        L_F2 * ‖w₁ - w₂‖)
    (hBDF1 : ∀ w ∈ K_x, ∀ s : ℝ, ‖fderiv ℝ (fun u ↦ reducedTildeF1 φ₀ f₁ u s) w‖ ≤ B_DF1)
    (hRKx : K_x ⊆ closedBall (0 : E) R_Kx)
    (hRbig : R_big = 3 * max R_Kx 0 + 2)
    (hLDF1 : ∀ s : ℝ, ∀ w₁ ∈ closedBall (0 : E) R_big, ∀ w₂ ∈ closedBall (0 : E) R_big,
      ‖fderiv ℝ (fun u ↦ reducedTildeF1 φ₀ f₁ u s) w₁ -
        fderiv ℝ (fun u ↦ reducedTildeF1 φ₀ f₁ u s) w₂‖ ≤ L_DF1 * ‖w₁ - w₂‖)
    {t₀ ε ak bk : ℝ} {x xt Δ' : ℝ → E} {z : ℝ → F}
    (hT : 0 < T) (hε0 : 0 < ε) (hε_le1 : ε ≤ 1) (hbk : bk = ak + T)
    (hx_mem : ∀ s ∈ Icc ak bk, x s ∈ K_x) (hxt_mem : ∀ s ∈ Icc ak bk, xt s ∈ K_x)
    (hxc : ContinuousOn x (Icc ak bk)) (hzc : ContinuousOn z (Icc ak bk))
    (hxtc : ContinuousOn xt (Icc ak bk))
    (hv1_lip : ∀ s ∈ Icc ak bk,
      ‖shiftedV1 φ₀ f₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) -
        shiftedV1 φ₀ f₁ (x s) 0 (s + (ε ^ 2)⁻¹ * t₀)‖ ≤ L_v1 * ‖z s‖)
    (hv2_lip : ∀ s ∈ Icc ak bk,
      ‖shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) -
        shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) 0 (s + (ε ^ 2)⁻¹ * t₀)‖ ≤ L_v2 * ‖z s‖)
    (hv1_bnd : ∀ s ∈ Icc ak bk, ‖shiftedV1 φ₀ f₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀)‖ ≤ B_v1)
    (hv2_bnd : ∀ s ∈ Icc ak bk, ‖shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀)‖ ≤ B_v2)
    (hv3_bnd : ∀ s ∈ Icc ak bk, ‖shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x s) (z s) s‖ ≤ B_v3)
    (hx_deriv : ∀ s ∈ Icc ak bk, HasDerivWithinAt x
      (ε • shiftedV1 φ₀ f₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) +
        (ε ^ 2) • shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) +
        (ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x s) (z s) s) (Icc ak bk) s)
    (hxt_deriv : ∀ s ∈ Icc ak bk, HasDerivWithinAt xt
      (ε • reducedTildeF1 φ₀ f₁ (xt s) (s + (ε ^ 2)⁻¹ * t₀) +
        (ε ^ 2) • reducedTildeF2 φ₀ A T f₁ f₂ g₁ (xt s) (s + (ε ^ 2)⁻¹ * t₀)) (Icc ak bk) s)
    (hΔ'_c : ContinuousOn Δ' (Icc ak bk))
    (hΔ'_def : ∀ s : ℝ, Δ' s =
      ε • (shiftedV1 φ₀ f₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) -
        reducedTildeF1 φ₀ f₁ (xt s) (s + (ε ^ 2)⁻¹ * t₀)) +
      (ε ^ 2) • (shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) -
        reducedTildeF2 φ₀ A T f₁ f₂ g₁ (xt s) (s + (ε ^ 2)⁻¹ * t₀)) +
      (ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x s) (z s) s) :
    ‖∫ s in ak..bk, Δ' s‖ ≤
      (ε * (L_v1 + L_v2) +
        (B_DF1 * T + L_DF1 * (B_F1 + B_F2) * T ^ 2) * ε ^ 2 * (L_v1 + L_v2)) *
        (∫ s in ak..bk, ‖z s‖) +
      (L_F2 + B_DF1 * T * (L_F1 + L_F2) +
        L_DF1 * (B_F1 + B_F2) * T * (1 + T * (L_F1 + L_F2))) * ε ^ 2 *
        (∫ s in ak..bk, ‖x s - xt s‖) +
      (B_v3 * T + B_DF1 * T ^ 2 * B_v3 + L_DF1 * (B_F1 + B_F2) * T ^ 3 * B_v3 +
        L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 3) * ε ^ 3 := by
  have hak_le_bk : ak ≤ bk := by linarith
  have hεsq_le : ε ^ 2 ≤ ε := by nlinarith
  have hεcb_le : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  let θ : ℝ → ℝ := fun s ↦ s + (ε ^ 2)⁻¹ * t₀
  let Δ : ℝ → E := fun s ↦ x s - xt s
  have hθc : ContinuousOn θ (Icc ak bk) := (continuous_id.add continuous_const).continuousOn
  have hΔ_cont : ContinuousOn Δ (Icc ak bk) := hxc.sub hxtc
  have hv1c : ContinuousOn (fun s ↦ shiftedV1 φ₀ f₁ (x s) (z s) (θ s)) (Icc ak bk) :=
    hreg.contDiffSpatial_shiftedV1.continuous.comp_continuousOn ((hxc.prodMk hzc).prodMk hθc)
  have hv1_0c : ContinuousOn (fun s ↦ shiftedV1 φ₀ f₁ (x s) 0 (θ s)) (Icc ak bk) :=
    hreg.contDiffSpatial_shiftedV1.continuous.comp_continuousOn
      ((hxc.prodMk continuousOn_const).prodMk hθc)
  have hf1_xc : ContinuousOn (fun s ↦ reducedTildeF1 φ₀ f₁ (x s) (θ s)) (Icc ak bk) :=
    hreg.contDiffParam_reducedTildeF1.continuous.comp_continuousOn (hxc.prodMk hθc)
  have hf1c : ContinuousOn (fun s ↦ reducedTildeF1 φ₀ f₁ (xt s) (θ s)) (Icc ak bk) :=
    hreg.contDiffParam_reducedTildeF1.continuous.comp_continuousOn (hxtc.prodMk hθc)
  have hv2c : ContinuousOn (fun s ↦ shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (θ s)) (Icc ak bk) :=
    hreg.contDiffSpatial_shiftedV2.continuous.comp_continuousOn ((hxc.prodMk hzc).prodMk hθc)
  have hv2_0c : ContinuousOn (fun s ↦ shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) 0 (θ s)) (Icc ak bk) :=
    hreg.contDiffSpatial_shiftedV2.continuous.comp_continuousOn
      ((hxc.prodMk continuousOn_const).prodMk hθc)
  have hf2_xc : ContinuousOn (fun s ↦ reducedTildeF2 φ₀ A T f₁ f₂ g₁ (x s) (θ s)) (Icc ak bk) :=
    hreg.contDiffParam_reducedTildeF2.continuous.comp_continuousOn (hxc.prodMk hθc)
  have hf2c : ContinuousOn (fun s ↦ reducedTildeF2 φ₀ A T f₁ f₂ g₁ (xt s) (θ s)) (Icc ak bk) :=
    hreg.contDiffParam_reducedTildeF2.continuous.comp_continuousOn (hxtc.prodMk hθc)
  let p1 : ℝ → E := fun s ↦
    ε • (shiftedV1 φ₀ f₁ (x s) (z s) (θ s) - shiftedV1 φ₀ f₁ (x s) 0 (θ s))
  let p2 : ℝ → E := fun s ↦
    (ε ^ 2) • (shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (θ s) -
      shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) 0 (θ s))
  let p3 : ℝ → E := fun s ↦
    (ε ^ 2) • (reducedTildeF2 φ₀ A T f₁ f₂ g₁ (x s) (θ s) -
      reducedTildeF2 φ₀ A T f₁ f₂ g₁ (xt s) (θ s))
  let p4 : ℝ → E := fun s ↦ (ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x s) (z s) s
  let p5 : ℝ → E := fun s ↦
    ε • (reducedTildeF1 φ₀ f₁ (x s) (θ s) - reducedTildeF1 φ₀ f₁ (xt s) (θ s))
  have hΔ'_sum : ∀ s : ℝ, Δ' s = p1 s + p2 s + p3 s + p4 s + p5 s := fun s ↦ by
    rw [hΔ'_def s]; dsimp only [p1, p2, p3, p4, p5, θ]; rw [shiftedV1_zero, shiftedV2_zero]
    simp only [smul_sub]; abel
  have hp1_c : ContinuousOn p1 (Icc ak bk) := continuousOn_const.smul (hv1c.sub hv1_0c)
  have hp2_c : ContinuousOn p2 (Icc ak bk) := continuousOn_const.smul (hv2c.sub hv2_0c)
  have hp3_c : ContinuousOn p3 (Icc ak bk) := continuousOn_const.smul (hf2_xc.sub hf2c)
  have hp5_c : ContinuousOn p5 (Icc ak bk) := continuousOn_const.smul (hf1_xc.sub hf1c)
  have hp4_c : ContinuousOn p4 (Icc ak bk) :=
    (hΔ'_c.sub (((hp1_c.add hp2_c).add hp3_c).add hp5_c)).congr fun s _ ↦ by
      dsimp only [Pi.sub_apply, Pi.add_apply]; rw [hΔ'_sum s]; abel
  have hΔ_deriv : ∀ s ∈ Icc ak bk, HasDerivWithinAt Δ (Δ' s) (Icc ak bk) s := fun s hs ↦ by
    refine ((hx_deriv s hs).sub (hxt_deriv s hs)).congr_deriv ?_
    rw [hΔ'_def s]; dsimp [θ]; simp only [smul_sub]; abel
  have hΔ_ftc : ∀ s ∈ Icc ak bk, Δ s - Δ ak = ∫ r in ak..s, Δ' r := fun s hs ↦
    (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
      (hΔ_cont.mono (Icc_subset_Icc le_rfl hs.2))
      (fun r hr ↦ (hΔ_deriv r ⟨hr.1.le, hr.2.le.trans hs.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ico_mem_nhdsGT hr.2)
          (Ico_subset_Icc_self.trans (Icc_subset_Icc hr.1.le hs.2))))
      ((hΔ'_c.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)).symm
  have hΔ'_pt : ∀ s ∈ Icc ak bk,
      ‖Δ' s‖ ≤ ε * (L_v1 + L_v2) * ‖z s‖ + ε * (L_F1 + L_F2) * ‖Δ s‖ + B_v3 * ε ^ 3 := by
    intro s hs
    have hsplit1 : shiftedV1 φ₀ f₁ (x s) (z s) (θ s) - reducedTildeF1 φ₀ f₁ (xt s) (θ s) =
        (shiftedV1 φ₀ f₁ (x s) (z s) (θ s) - shiftedV1 φ₀ f₁ (x s) 0 (θ s)) +
        (reducedTildeF1 φ₀ f₁ (x s) (θ s) - reducedTildeF1 φ₀ f₁ (xt s) (θ s)) := by
      rw [shiftedV1_zero]; abel
    have hsplit2 : shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (θ s) -
        reducedTildeF2 φ₀ A T f₁ f₂ g₁ (xt s) (θ s) =
        (shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (θ s) - shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) 0 (θ s)) +
        (reducedTildeF2 φ₀ A T f₁ f₂ g₁ (x s) (θ s) -
          reducedTildeF2 φ₀ A T f₁ f₂ g₁ (xt s) (θ s)) := by
      rw [shiftedV2_zero]; abel
    have h1 : ‖ε • (shiftedV1 φ₀ f₁ (x s) (z s) (θ s) - reducedTildeF1 φ₀ f₁ (xt s) (θ s))‖ ≤
        ε * L_v1 * ‖z s‖ + ε * L_F1 * ‖Δ s‖ := by
      rw [hsplit1, norm_smul, Real.norm_of_nonneg hε0.le]
      exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (hv1_lip s hs) (hLF1 (θ s) (x s) (hx_mem s hs) (xt s) (hxt_mem s hs))))
        hε0.le).trans_eq (by ring)
    have h2 : ‖(ε ^ 2) • (shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (θ s) -
        reducedTildeF2 φ₀ A T f₁ f₂ g₁ (xt s) (θ s))‖ ≤ ε * L_v2 * ‖z s‖ + ε * L_F2 * ‖Δ s‖ := by
      rw [hsplit2, norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
      exact (mul_le_mul hεsq_le ((norm_add_le _ _).trans
        (add_le_add (hv2_lip s hs) (hLF2 (θ s) (x s) (hx_mem s hs) (xt s) (hxt_mem s hs))))
        (norm_nonneg _) hε0.le).trans_eq (by ring)
    have h3 : ‖(ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x s) (z s) s‖ ≤ B_v3 * ε ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hε0.le 3), mul_comm]
      exact mul_le_mul_of_nonneg_right (hv3_bnd s hs) (pow_nonneg hε0.le 3)
    rw [hΔ'_def s]
    exact (((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
      (add_le_add (add_le_add h1 h2) h3)).trans_eq (by ring)
  have hΔ_seg : ∀ s ∈ Icc ak bk,
      ‖Δ s - Δ ak‖ ≤ ε * (L_v1 + L_v2) * (∫ r in ak..bk, ‖z r‖) +
        ε * (L_F1 + L_F2) * (∫ r in ak..bk, ‖Δ r‖) + B_v3 * T * ε ^ 3 := by
    intro s hs
    rw [hΔ_ftc s hs]
    have hdom_cont : ContinuousOn (fun r ↦
        ε * (L_v1 + L_v2) * ‖z r‖ + ε * (L_F1 + L_F2) * ‖Δ r‖ + B_v3 * ε ^ 3) (Icc ak bk) :=
      ((continuousOn_const.mul hzc.norm).add
        (continuousOn_const.mul hΔ_cont.norm)).add continuousOn_const
    have hint1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hs.1
      (Eventually.of_forall fun r hr ↦ hΔ'_pt r ⟨hr.1.le, hr.2.trans hs.2⟩)
      ((hdom_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
    have hint2 := intervalIntegral.integral_mono_interval
      (μ := volume) (a := ak) (b := s) (c := ak) (d := bk) le_rfl hs.1 hs.2
      (Eventually.of_forall fun r ↦ add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg hε0.le (add_nonneg hLv1 hLv2)) (norm_nonneg _))
        (mul_nonneg (mul_nonneg hε0.le (add_nonneg hLF10 hLF20)) (norm_nonneg _)))
        (mul_nonneg hBv3 (pow_nonneg hε0.le 3)))
      (hdom_cont.intervalIntegrable_of_Icc hak_le_bk)
    have heval : ∫ r in ak..bk,
        (ε * (L_v1 + L_v2) * ‖z r‖ + ε * (L_F1 + L_F2) * ‖Δ r‖ + B_v3 * ε ^ 3) =
        ε * (L_v1 + L_v2) * (∫ r in ak..bk, ‖z r‖) +
          ε * (L_F1 + L_F2) * (∫ r in ak..bk, ‖Δ r‖) + B_v3 * T * ε ^ 3 := by
      rw [intervalIntegral.integral_add
        (f := fun r ↦ ε * (L_v1 + L_v2) * ‖z r‖ + ε * (L_F1 + L_F2) * ‖Δ r‖)
        (g := fun _ ↦ B_v3 * ε ^ 3)
        (((continuousOn_const.mul hzc.norm).add
          (continuousOn_const.mul hΔ_cont.norm)).intervalIntegrable_of_Icc hak_le_bk)
        (continuousOn_const.intervalIntegrable_of_Icc hak_le_bk),
        intervalIntegral.integral_add
          (f := fun r ↦ ε * (L_v1 + L_v2) * ‖z r‖)
          (g := fun r ↦ ε * (L_F1 + L_F2) * ‖Δ r‖)
          ((continuousOn_const.mul hzc.norm).intervalIntegrable_of_Icc hak_le_bk)
          ((continuousOn_const.mul hΔ_cont.norm).intervalIntegrable_of_Icc hak_le_bk),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      rw [hbk, add_sub_cancel_left]; ring
    linarith only [hint1, hint2, heval]
  have hxt_seg : ∀ s ∈ Icc ak bk, ‖xt s - xt ak‖ ≤ (B_F1 + B_F2) * T * ε := by
    intro s hs
    have hC_xt : 0 ≤ (B_F1 + B_F2) * ε := mul_nonneg (add_nonneg hBF10 hBF20) hε0.le
    have hmv := (convex_Icc ak bk).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := (B_F1 + B_F2) * ε) (fun r hr ↦ hxt_deriv r hr)
      (fun r hr ↦ by
        have h1 : ‖ε • reducedTildeF1 φ₀ f₁ (xt r) (θ r)‖ ≤ B_F1 * ε := by
          rw [norm_smul, Real.norm_of_nonneg hε0.le, mul_comm]
          exact mul_le_mul_of_nonneg_right (hBF1 (xt r) (hxt_mem r hr) (θ r)) hε0.le
        have h2 : ‖(ε ^ 2) • reducedTildeF2 φ₀ A T f₁ f₂ g₁ (xt r) (θ r)‖ ≤ B_F2 * ε := by
          rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
          exact (mul_le_mul hεsq_le (hBF2 (xt r) (hxt_mem r hr) (θ r))
            (norm_nonneg _) hε0.le).trans_eq (mul_comm ε B_F2)
        exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (add_mul B_F1 B_F2 ε).symm))
      ⟨le_rfl, hak_le_bk⟩ hs
    have hnorm_s : ‖s - ak‖ ≤ T := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.1), hbk] at *; linarith only [hs.2]
    exact (hmv.trans (mul_le_mul_of_nonneg_left hnorm_s hC_xt)).trans_eq (by ring)
  have hp1_le : ‖∫ s in ak..bk, p1 s‖ ≤ ε * L_v1 * ∫ s in ak..bk, ‖z s‖ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le
      (f := p1) (g := fun s ↦ ε * L_v1 * ‖z s‖) hak_le_bk
      (Eventually.of_forall fun s hs ↦ by
        dsimp only [p1]; rw [norm_smul, Real.norm_of_nonneg hε0.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hv1_lip s ⟨hs.1.le, hs.2⟩) hε0.le)
      ((continuousOn_const.mul hzc.norm).intervalIntegrable_of_Icc (μ := volume) hak_le_bk)
    rwa [intervalIntegral.integral_const_mul] at h
  have hp2_le : ‖∫ s in ak..bk, p2 s‖ ≤ ε * L_v2 * ∫ s in ak..bk, ‖z s‖ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le
      (f := p2) (g := fun s ↦ ε * L_v2 * ‖z s‖) hak_le_bk
      (Eventually.of_forall fun s hs ↦ by
        dsimp only [p2]; rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
        exact (mul_le_mul hεsq_le (hv2_lip s ⟨hs.1.le, hs.2⟩)
          (norm_nonneg _) hε0.le).trans_eq (by ring))
      ((continuousOn_const.mul hzc.norm).intervalIntegrable_of_Icc (μ := volume) hak_le_bk)
    rwa [intervalIntegral.integral_const_mul] at h
  have hp3_le : ‖∫ s in ak..bk, p3 s‖ ≤ L_F2 * ε ^ 2 * ∫ s in ak..bk, ‖Δ s‖ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le
      (f := p3) (g := fun s ↦ L_F2 * ε ^ 2 * ‖Δ s‖) hak_le_bk
      (Eventually.of_forall fun s hs ↦ by
        have hs1 : s ∈ Icc ak bk := ⟨hs.1.le, hs.2⟩
        dsimp only [p3, Δ]
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε), mul_comm L_F2, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hLF2 (θ s) (x s) (hx_mem s hs1) (xt s) (hxt_mem s hs1)) (sq_nonneg ε))
      ((continuousOn_const.mul hΔ_cont.norm).intervalIntegrable_of_Icc (μ := volume) hak_le_bk)
    rwa [intervalIntegral.integral_const_mul] at h
  have hp4_le : ‖∫ s in ak..bk, p4 s‖ ≤ B_v3 * T * ε ^ 3 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le
      (f := p4) (g := fun _ ↦ B_v3 * ε ^ 3) hak_le_bk
      (Eventually.of_forall fun s hs ↦ by
        dsimp only [p4]; rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hε0.le 3), mul_comm]
        exact mul_le_mul_of_nonneg_right (hv3_bnd s ⟨hs.1.le, hs.2⟩) (pow_nonneg hε0.le 3))
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hak_le_bk)
    rw [hbk] at h ⊢
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h
    exact h.trans_eq (by ring)
  have hx_seg : ∀ s ∈ Icc ak bk, ‖x s - x ak‖ ≤ (B_v1 + B_v2 + B_v3) * T * ε := by
    intro s hs
    have hC_x : 0 ≤ (B_v1 + B_v2 + B_v3) * ε :=
      mul_nonneg (add_nonneg (add_nonneg hBv1 hBv2) hBv3) hε0.le
    have hmv := (convex_Icc ak bk).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := (B_v1 + B_v2 + B_v3) * ε) (fun r hr ↦ hx_deriv r hr)
      (fun r hr ↦ by
        have h1 : ‖ε • shiftedV1 φ₀ f₁ (x r) (z r) (r + (ε ^ 2)⁻¹ * t₀)‖ ≤ B_v1 * ε := by
          rw [norm_smul, Real.norm_of_nonneg hε0.le, mul_comm]
          exact mul_le_mul_of_nonneg_right (hv1_bnd r hr) hε0.le
        have h2 :
            ‖(ε ^ 2) • shiftedV2 φ₀ A T f₁ f₂ g₁ (x r) (z r) (r + (ε ^ 2)⁻¹ * t₀)‖ ≤ B_v2 * ε := by
          rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
          exact (mul_le_mul hεsq_le (hv2_bnd r hr) (norm_nonneg _) hε0.le).trans_eq
            (mul_comm ε B_v2)
        have h3 : ‖(ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x r) (z r) r‖ ≤ B_v3 * ε := by
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hε0.le 3)]
          exact (mul_le_mul (hεcb_le.trans hεsq_le) (hv3_bnd r hr)
            (norm_nonneg _) hε0.le).trans_eq (mul_comm ε B_v3)
        calc ‖ε • shiftedV1 φ₀ f₁ (x r) (z r) (r + (ε ^ 2)⁻¹ * t₀) +
                (ε ^ 2) • shiftedV2 φ₀ A T f₁ f₂ g₁ (x r) (z r) (r + (ε ^ 2)⁻¹ * t₀) +
                (ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x r) (z r) r‖
            ≤ ‖ε • shiftedV1 φ₀ f₁ (x r) (z r) (r + (ε ^ 2)⁻¹ * t₀) +
                (ε ^ 2) • shiftedV2 φ₀ A T f₁ f₂ g₁ (x r) (z r) (r + (ε ^ 2)⁻¹ * t₀)‖ +
              ‖(ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x r) (z r) r‖ := norm_add_le _ _
          _ ≤ (‖ε • shiftedV1 φ₀ f₁ (x r) (z r) (r + (ε ^ 2)⁻¹ * t₀)‖ +
                ‖(ε ^ 2) • shiftedV2 φ₀ A T f₁ f₂ g₁ (x r) (z r) (r + (ε ^ 2)⁻¹ * t₀)‖) +
              ‖(ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x r) (z r) r‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ (B_v1 * ε + B_v2 * ε) + B_v3 * ε := add_le_add (add_le_add h1 h2) h3
          _ = (B_v1 + B_v2 + B_v3) * ε := by ring)
      ⟨le_rfl, hak_le_bk⟩ hs
    have hnorm_s : ‖s - ak‖ ≤ T := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.1), hbk] at *; linarith only [hs.2]
    exact (hmv.trans (mul_le_mul_of_nonneg_left hnorm_s hC_x)).trans_eq (by ring)
  have hp5_le : ‖∫ s in ak..bk, p5 s‖ ≤
      (B_DF1 * T + L_DF1 * (B_F1 + B_F2) * T ^ 2) * ε ^ 2 * (L_v1 + L_v2) *
        (∫ s in ak..bk, ‖z s‖) +
      (B_DF1 * T * (L_F1 + L_F2) +
        L_DF1 * (B_F1 + B_F2) * T * (1 + T * (L_F1 + L_F2))) * ε ^ 2 *
        (∫ s in ak..bk, ‖Δ s‖) +
      (B_DF1 * T ^ 2 * B_v3 + L_DF1 * (B_F1 + B_F2) * T ^ 3 * B_v3 +
        L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 3) * ε ^ 3 :=
    shifted_slow_p5_bound hreg hLv1 hLv2 hBv1 hBv2 hBv3 hBF10 hBF20 hLF10 hLF20 hBDF10 hLDF10
      hBDF1 hRKx hRbig hLDF1 hT hε0 hε_le1 hbk hx_mem hxt_mem hxc hxtc hΔ_seg hx_seg hxt_seg
  rw [show ∫ s in ak..bk, Δ' s =
      (∫ s in ak..bk, p1 s) + (∫ s in ak..bk, p2 s) + (∫ s in ak..bk, p3 s) +
        (∫ s in ak..bk, p4 s) + (∫ s in ak..bk, p5 s) by
    simp_rw [hΔ'_sum]
    rw [intervalIntegral.integral_add
        (f := fun s ↦ p1 s + p2 s + p3 s + p4 s) (g := p5)
        ((((hp1_c.add hp2_c).add hp3_c).add hp4_c).intervalIntegrable_of_Icc hak_le_bk)
        (hp5_c.intervalIntegrable_of_Icc hak_le_bk),
      intervalIntegral.integral_add
        (f := fun s ↦ p1 s + p2 s + p3 s) (g := p4)
        (((hp1_c.add hp2_c).add hp3_c).intervalIntegrable_of_Icc hak_le_bk)
        (hp4_c.intervalIntegrable_of_Icc hak_le_bk),
      intervalIntegral.integral_add
        (f := fun s ↦ p1 s + p2 s) (g := p3)
        ((hp1_c.add hp2_c).intervalIntegrable_of_Icc hak_le_bk)
        (hp3_c.intervalIntegrable_of_Icc hak_le_bk),
      intervalIntegral.integral_add
        (f := p1) (g := p2)
        (hp1_c.intervalIntegrable_of_Icc hak_le_bk)
        (hp2_c.intervalIntegrable_of_Icc hak_le_bk)]]
  dsimp only [Δ] at hp3_le hp5_le
  have h5 : ‖((((∫ s in ak..bk, p1 s) + ∫ s in ak..bk, p2 s) + ∫ s in ak..bk, p3 s) +
      ∫ s in ak..bk, p4 s) + ∫ s in ak..bk, p5 s‖ ≤
      (((‖∫ s in ak..bk, p1 s‖ + ‖∫ s in ak..bk, p2 s‖) + ‖∫ s in ak..bk, p3 s‖) +
        ‖∫ s in ak..bk, p4 s‖) + ‖∫ s in ak..bk, p5 s‖ := by
    calc ‖((((∫ s in ak..bk, p1 s) + ∫ s in ak..bk, p2 s) + ∫ s in ak..bk, p3 s) +
            ∫ s in ak..bk, p4 s) + ∫ s in ak..bk, p5 s‖
        ≤ ‖(((∫ s in ak..bk, p1 s) + ∫ s in ak..bk, p2 s) + ∫ s in ak..bk, p3 s) +
            ∫ s in ak..bk, p4 s‖ + ‖∫ s in ak..bk, p5 s‖ := norm_add_le _ _
      _ ≤ (‖((∫ s in ak..bk, p1 s) + ∫ s in ak..bk, p2 s) +
            ∫ s in ak..bk, p3 s‖ + ‖∫ s in ak..bk, p4 s‖) + ‖∫ s in ak..bk, p5 s‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖(∫ s in ak..bk, p1 s) + ∫ s in ak..bk, p2 s‖ + ‖∫ s in ak..bk, p3 s‖) +
            ‖∫ s in ak..bk, p4 s‖) + ‖∫ s in ak..bk, p5 s‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ (((‖∫ s in ak..bk, p1 s‖ + ‖∫ s in ak..bk, p2 s‖) + ‖∫ s in ak..bk, p3 s‖) +
            ‖∫ s in ak..bk, p4 s‖) + ‖∫ s in ak..bk, p5 s‖ :=
          add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
  exact (h5.trans (add_le_add (add_le_add (add_le_add (add_le_add hp1_le hp2_le) hp3_le)
    hp4_le) hp5_le)).trans_eq (slow_block_sum_ring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

private lemma sum_block_integrals_add_tail {G : Type u}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {T τ : ℝ} {N : ℕ} (hT : 0 ≤ T) (_hτ : 0 ≤ τ) (haN : (N : ℝ) * T ≤ τ)
    (hf : ContinuousOn f (Icc 0 τ)) :
    (∑ k ∈ Finset.range N, ∫ s in ((k : ℝ) * T)..(((k + 1 : ℕ) : ℝ) * T), f s) +
      ∫ s in ((N : ℝ) * T)..τ, f s = ∫ s in (0 : ℝ)..τ, f s := by
  have ha_mono : Monotone (fun k : ℕ ↦ (k : ℝ) * T) :=
    fun i j hij ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT
  have ha_mem : ∀ k ≤ N, (k : ℝ) * T ∈ Icc (0 : ℝ) τ := fun k hk ↦
    ⟨mul_nonneg (Nat.cast_nonneg k) hT, (ha_mono hk).trans haN⟩
  have hind : ∀ m ≤ N, (∑ k ∈ Finset.range m, ∫ s in ((k : ℝ) * T)..(((k + 1 : ℕ) : ℝ) * T), f s) =
      ∫ s in (0 : ℝ)..((m : ℝ) * T), f s := fun m ↦ by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; have hm' : m ≤ N := Nat.le_of_succ_le hm
      rw [Finset.sum_range_succ, ih hm', intervalIntegral.integral_add_adjacent_intervals
        ((hf.mono (Icc_subset_Icc le_rfl (ha_mem m hm').2)).intervalIntegrable_of_Icc
          (ha_mem m hm').1)
        ((hf.mono (Icc_subset_Icc (ha_mem m hm').1
          (ha_mem (m + 1) hm).2)).intervalIntegrable_of_Icc (ha_mono (Nat.le_succ m)))]
  rw [hind N le_rfl, intervalIntegral.integral_add_adjacent_intervals
    ((hf.mono (Icc_subset_Icc le_rfl haN)).intervalIntegrable_of_Icc (ha_mem N le_rfl).1)
    ((hf.mono (Icc_subset_Icc (ha_mem N le_rfl).1 le_rfl)).intervalIntegrable_of_Icc haN)]

private lemma shifted_slow_tail_bound {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {φ₀ : E → F} {A : F →L[ℝ] F}
    {T t₀ ε aN τ L_v1 L_v2 L_F2 B_F1 B_v3 : ℝ}
    {x xt Δ' : ℝ → E} {z : ℝ → F}
    (hε0 : 0 < ε) (hε_le1 : ε ≤ 1) (haN_le : aN ≤ τ) (hτ_lt : τ < aN + T)
    (hzc : ContinuousOn z (Icc aN τ)) (hxtc : ContinuousOn xt (Icc aN τ))
    (hxc : ContinuousOn x (Icc aN τ))
    (hv1_lip : ∀ s ∈ Icc aN τ,
      ‖shiftedV1 φ₀ f₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) -
        shiftedV1 φ₀ f₁ (x s) 0 (s + (ε ^ 2)⁻¹ * t₀)‖ ≤ L_v1 * ‖z s‖)
    (hv2_lip : ∀ s ∈ Icc aN τ,
      ‖shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) -
        shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) 0 (s + (ε ^ 2)⁻¹ * t₀)‖ ≤ L_v2 * ‖z s‖)
    (hv3_bnd : ∀ s ∈ Icc aN τ, ‖shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x s) (z s) s‖ ≤ B_v3)
    (hLF2_s : ∀ s ∈ Icc aN τ,
      ‖reducedTildeF2 φ₀ A T f₁ f₂ g₁ (x s) (s + (ε ^ 2)⁻¹ * t₀) -
        reducedTildeF2 φ₀ A T f₁ f₂ g₁ (xt s) (s + (ε ^ 2)⁻¹ * t₀)‖ ≤ L_F2 * ‖x s - xt s‖)
    (hBF1_x : ∀ s ∈ Icc aN τ, ‖reducedTildeF1 φ₀ f₁ (x s) (s + (ε ^ 2)⁻¹ * t₀)‖ ≤ B_F1)
    (hBF1_xt : ∀ s ∈ Icc aN τ, ‖reducedTildeF1 φ₀ f₁ (xt s) (s + (ε ^ 2)⁻¹ * t₀)‖ ≤ B_F1)
    (hΔ'_def : ∀ s : ℝ, Δ' s =
      ε • (shiftedV1 φ₀ f₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) -
        reducedTildeF1 φ₀ f₁ (xt s) (s + (ε ^ 2)⁻¹ * t₀)) +
      (ε ^ 2) • (shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (s + (ε ^ 2)⁻¹ * t₀) -
        reducedTildeF2 φ₀ A T f₁ f₂ g₁ (xt s) (s + (ε ^ 2)⁻¹ * t₀)) +
      (ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x s) (z s) s) :
    ‖∫ s in aN..τ, Δ' s‖ ≤
      ε * (L_v1 + L_v2) * (∫ s in aN..τ, ‖z s‖) +
      L_F2 * ε ^ 2 * (∫ s in aN..τ, ‖x s - xt s‖) +
      (B_v3 * (τ - aN) * ε ^ 3 + 2 * B_F1 * T * ε) := by
  have hBF10 : 0 ≤ B_F1 := (norm_nonneg _).trans (hBF1_x aN ⟨le_rfl, haN_le⟩)
  have hεsq_le : ε ^ 2 ≤ ε := by nlinarith
  let θ : ℝ → ℝ := fun s ↦ s + (ε ^ 2)⁻¹ * t₀
  let Δ : ℝ → E := fun s ↦ x s - xt s
  have hΔ_cont : ContinuousOn Δ (Icc aN τ) := hxc.sub hxtc
  let r1 : ℝ → E := fun s ↦
    ε • (shiftedV1 φ₀ f₁ (x s) (z s) (θ s) - shiftedV1 φ₀ f₁ (x s) 0 (θ s)) +
    (ε ^ 2) • (shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (θ s) -
      shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) 0 (θ s)) +
    (ε ^ 2) • (reducedTildeF2 φ₀ A T f₁ f₂ g₁ (x s) (θ s) -
      reducedTildeF2 φ₀ A T f₁ f₂ g₁ (xt s) (θ s)) +
    (ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x s) (z s) s +
    ε • (reducedTildeF1 φ₀ f₁ (x s) (θ s) - reducedTildeF1 φ₀ f₁ (xt s) (θ s))
  have hr1_eq : ∀ s, Δ' s = r1 s := fun s ↦ by
    rw [hΔ'_def s]; dsimp [r1, θ]
    simp only [shiftedV1_zero, shiftedV2_zero, reducedTildeF1_def, smul_sub]; abel
  have hdom_c : ContinuousOn (fun s ↦ ε * (L_v1 + L_v2) * ‖z s‖ + L_F2 * ε ^ 2 * ‖Δ s‖ +
      (B_v3 * ε ^ 3 + 2 * B_F1 * ε)) (Icc aN τ) :=
    ((continuousOn_const.mul hzc.norm).add
      (continuousOn_const.mul hΔ_cont.norm)).add continuousOn_const
  have h1 : ‖∫ s in aN..τ, Δ' s‖ ≤ ∫ s in aN..τ, (ε * (L_v1 + L_v2) * ‖z s‖ +
      L_F2 * ε ^ 2 * ‖Δ s‖ + (B_v3 * ε ^ 3 + 2 * B_F1 * ε)) :=
    intervalIntegral.norm_integral_le_of_norm_le haN_le (Eventually.of_forall fun s hs ↦ by
      have hs1 : s ∈ Icc aN τ := ⟨hs.1.le, hs.2⟩
      have hv1 : ‖ε • (shiftedV1 φ₀ f₁ (x s) (z s) (θ s) - shiftedV1 φ₀ f₁ (x s) 0 (θ s))‖ ≤
          ε * L_v1 * ‖z s‖ := by
        rw [norm_smul, Real.norm_of_nonneg hε0.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hv1_lip s hs1) hε0.le
      have hv2 : ‖(ε ^ 2) • (shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (θ s) -
          shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) 0 (θ s))‖ ≤ ε * L_v2 * ‖z s‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
        exact (mul_le_mul hεsq_le (hv2_lip s hs1) (norm_nonneg _) hε0.le).trans_eq (by ring)
      have hf2 : ‖(ε ^ 2) • (reducedTildeF2 φ₀ A T f₁ f₂ g₁ (x s) (θ s) -
          reducedTildeF2 φ₀ A T f₁ f₂ g₁ (xt s) (θ s))‖ ≤ L_F2 * ε ^ 2 * ‖Δ s‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
        exact (mul_le_mul_of_nonneg_left (hLF2_s s hs1) (sq_nonneg ε)).trans_eq (by ring)
      have hv3 : ‖(ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x s) (z s) s‖ ≤
          B_v3 * ε ^ 3 := by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hε0.le 3), mul_comm]
        exact mul_le_mul_of_nonneg_right (hv3_bnd s hs1) (pow_nonneg hε0.le 3)
      have hf1 : ‖ε • (reducedTildeF1 φ₀ f₁ (x s) (θ s) -
          reducedTildeF1 φ₀ f₁ (xt s) (θ s))‖ ≤ 2 * B_F1 * ε := by
        rw [norm_smul, Real.norm_of_nonneg hε0.le]
        exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (hBF1_x s hs1) (hBF1_xt s hs1))) hε0.le).trans_eq (by ring)
      rw [hr1_eq s]; dsimp [r1]
      refine ((norm_add_le (_ : E) (_ : E)).trans (add_le_add_left
        ((norm_add_le (_ : E) (_ : E)).trans (add_le_add_left
          ((norm_add_le (_ : E) (_ : E)).trans
            (add_le_add_left (norm_add_le (_ : E) (_ : E)) _)) _)) _)).trans ?_
      exact (add_le_add (add_le_add (add_le_add (add_le_add hv1 hv2) hf2) hv3)
        hf1).trans_eq (by ring)) (hdom_c.intervalIntegrable_of_Icc haN_le)
  rw [intervalIntegral.integral_add
      (f := fun s ↦ ε * (L_v1 + L_v2) * ‖z s‖ + L_F2 * ε ^ 2 * ‖Δ s‖)
      (g := fun _ ↦ B_v3 * ε ^ 3 + 2 * B_F1 * ε)
      (((continuousOn_const.mul hzc.norm).add
        (continuousOn_const.mul hΔ_cont.norm)).intervalIntegrable_of_Icc haN_le)
      (continuousOn_const.intervalIntegrable_of_Icc haN_le),
    intervalIntegral.integral_add (f := fun s ↦ ε * (L_v1 + L_v2) * ‖z s‖)
      (g := fun s ↦ L_F2 * ε ^ 2 * ‖Δ s‖)
      ((continuousOn_const.mul hzc.norm).intervalIntegrable_of_Icc haN_le)
      ((continuousOn_const.mul hΔ_cont.norm).intervalIntegrable_of_Icc haN_le),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at h1
  have htail_len : (τ - aN) * (B_v3 * ε ^ 3 + 2 * B_F1 * ε) ≤
      B_v3 * (τ - aN) * ε ^ 3 + 2 * B_F1 * T * ε := by
    have hlen : τ - aN ≤ T := sub_le_iff_le_add'.mpr hτ_lt.le
    calc (τ - aN) * (B_v3 * ε ^ 3 + 2 * B_F1 * ε)
        = B_v3 * (τ - aN) * ε ^ 3 + (τ - aN) * (2 * B_F1 * ε) := by ring
      _ ≤ B_v3 * (τ - aN) * ε ^ 3 + T * (2 * B_F1 * ε) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hlen (by positivity))
      _ = B_v3 * (τ - aN) * ε ^ 3 + 2 * B_F1 * T * ε := by ring
  linarith only [h1, htail_len]

private lemma shifted_slow_gronwall_combine
    {T ε t_f τ aN N_r L_v1 L_v2 B_v1 B_v2 B_v3 B_F1 B_F2 L_F1 L_F2 B_DF1 L_DF1
      I_z S_z T_z J_z S_Δ T_Δ J_Δ M_gron C_δ lhs : ℝ}
    (hT : 0 ≤ T) (hε0 : 0 < ε) (hεsq_le : ε ^ 2 ≤ ε) (hε2 : ε ^ 2 ≠ 0)
    (hLv1 : 0 ≤ L_v1) (hLv2 : 0 ≤ L_v2) (_hBv1 : 0 ≤ B_v1) (_hBv2 : 0 ≤ B_v2) (hBv3 : 0 ≤ B_v3)
    (hBF1 : 0 ≤ B_F1) (hBF2 : 0 ≤ B_F2) (hLF1 : 0 ≤ L_F1) (hLF2 : 0 ≤ L_F2)
    (hBDF1 : 0 ≤ B_DF1) (hLDF1 : 0 ≤ L_DF1)
    (hTz_nn : 0 ≤ T_z) (hJz_nn : 0 ≤ J_z) (hJz_le : J_z ≤ I_z) (hSTz : S_z + T_z = J_z)
    (hTΔ_nn : 0 ≤ T_Δ) (hJΔ_nn : 0 ≤ J_Δ) (hSTΔ : S_Δ + T_Δ = J_Δ)
    (hτ_tf : τ ≤ t_f / ε ^ 2) (haN_τ : aN ≤ τ) (haN_eq : aN = N_r * T)
    (hMgron_def : M_gron = L_F2 + B_DF1 * T * (L_F1 + L_F2) +
      L_DF1 * (B_F1 + B_F2) * T * (1 + T * (L_F1 + L_F2)) + 1)
    (hCδ_def : C_δ = (L_v1 + L_v2) * I_z + B_v3 * t_f + 2 * B_F1 * T +
      (B_DF1 * T + L_DF1 * (B_F1 + B_F2) * T ^ 2) * (L_v1 + L_v2) * I_z +
      (B_DF1 * T * B_v3 + L_DF1 * (B_F1 + B_F2) * T ^ 2 * B_v3 +
        L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 2) * t_f + 1)
    (hlhs_le : lhs ≤
      (((ε * (L_v1 + L_v2) +
        (B_DF1 * T + L_DF1 * (B_F1 + B_F2) * T ^ 2) * ε ^ 2 * (L_v1 + L_v2)) * S_z +
        (L_F2 + B_DF1 * T * (L_F1 + L_F2) +
          L_DF1 * (B_F1 + B_F2) * T * (1 + T * (L_F1 + L_F2))) * ε ^ 2 * S_Δ) +
        (B_v3 * T + B_DF1 * T ^ 2 * B_v3 + L_DF1 * (B_F1 + B_F2) * T ^ 3 * B_v3 +
          L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 3) * (N_r * ε ^ 3)) +
      ((ε * (L_v1 + L_v2) * T_z + L_F2 * ε ^ 2 * T_Δ) +
        (B_v3 * (τ - aN) * ε ^ 3 + 2 * B_F1 * T * ε))) :
    lhs ≤ C_δ * ε + M_gron * ε ^ 2 * J_Δ := by
  let A_z : ℝ := (B_DF1 * T + L_DF1 * (B_F1 + B_F2) * T ^ 2) * (L_v1 + L_v2)
  have hAz : 0 ≤ A_z := by dsimp [A_z]; positivity
  have h1a : (ε * (L_v1 + L_v2) + A_z * ε ^ 2) * S_z + ε * (L_v1 + L_v2) * T_z ≤
      (ε * (L_v1 + L_v2) + A_z * ε ^ 2) * J_z := by
    rw [← hSTz]; nlinarith [mul_nonneg hAz (sq_nonneg ε)]
  have h1 : (ε * (L_v1 + L_v2) + A_z * ε ^ 2) * S_z + ε * (L_v1 + L_v2) * T_z ≤
      ((L_v1 + L_v2) * I_z + A_z * I_z) * ε :=
    (h1a.trans (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hεsq_le hAz))
      hJz_le hJz_nn (by positivity))).trans_eq (by ring)
  let K_Δ : ℝ := L_F2 + B_DF1 * T * (L_F1 + L_F2) +
    L_DF1 * (B_F1 + B_F2) * T * (1 + T * (L_F1 + L_F2))
  have h2a : K_Δ * ε ^ 2 * S_Δ + L_F2 * ε ^ 2 * T_Δ ≤ K_Δ * ε ^ 2 * J_Δ := by
    rw [← hSTΔ, mul_add]
    have hLK : L_F2 ≤ K_Δ :=
      le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (by positivity)) (by positivity)
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLK (sq_nonneg ε)) hTΔ_nn)
  have h2 : K_Δ * ε ^ 2 * S_Δ + L_F2 * ε ^ 2 * T_Δ ≤ M_gron * ε ^ 2 * J_Δ := by
    have hKM : K_Δ ≤ M_gron := by rw [hMgron_def]; dsimp [K_Δ]; linarith
    exact h2a.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKM (sq_nonneg ε)) hJΔ_nn)
  have hτ_e2 : ε ^ 2 * τ ≤ t_f :=
    (mul_le_mul_of_nonneg_left hτ_tf (sq_nonneg ε)).trans_eq (mul_div_cancel₀ _ hε2)
  have hNTe2 : N_r * T * ε ^ 2 ≤ t_f := by
    rw [← haN_eq]
    exact (mul_le_mul_of_nonneg_right (haN_τ.trans hτ_tf) (sq_nonneg ε)).trans_eq
      (div_mul_cancel₀ _ hε2)
  have hbv3_term : (N_r * T + (τ - aN)) * B_v3 * ε ^ 3 ≤ B_v3 * t_f * ε := by
    rw [haN_eq, add_sub_cancel]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ_e2 hBv3) hε0.le).trans_eq'
      (by ring)).trans_eq (by ring)
  let Q_3 : ℝ := B_DF1 * T * B_v3 + L_DF1 * (B_F1 + B_F2) * T ^ 2 * B_v3 +
    L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 2
  have hbdf_term : (Q_3 * T) * (N_r * ε ^ 3) ≤ Q_3 * t_f * ε := by
    calc (Q_3 * T) * (N_r * ε ^ 3) = (N_r * T * ε ^ 2) * (Q_3 * ε) := by ring
      _ ≤ t_f * (Q_3 * ε) := mul_le_mul_of_nonneg_right hNTe2 (by dsimp [Q_3]; positivity)
      _ = Q_3 * t_f * ε := by ring
  have h3 : (B_v3 * T + Q_3 * T) * (N_r * ε ^ 3) +
      (B_v3 * (τ - aN) * ε ^ 3 + 2 * B_F1 * T * ε) ≤
      (B_v3 * t_f + 2 * B_F1 * T + Q_3 * t_f) * ε := by
    have hb1 : (B_v3 * T + Q_3 * T) * (N_r * ε ^ 3) + B_v3 * (τ - aN) * ε ^ 3 =
        (N_r * T + (τ - aN)) * B_v3 * ε ^ 3 + (Q_3 * T) * (N_r * ε ^ 3) := by ring
    linarith only [hb1, hbv3_term, hbdf_term]
  have hCδ_eq : C_δ = (L_v1 + L_v2) * I_z + B_v3 * t_f + 2 * B_F1 * T +
      A_z * I_z + Q_3 * t_f + 1 := by rw [hCδ_def]
  rw [hCδ_eq]
  have h1e : (((L_v1 + L_v2) * I_z + A_z * I_z) + (B_v3 * t_f + 2 * B_F1 * T + Q_3 * t_f)) * ε ≤
      ((L_v1 + L_v2) * I_z + B_v3 * t_f + 2 * B_F1 * T + A_z * I_z + Q_3 * t_f + 1) * ε :=
    mul_le_mul_of_nonneg_right (by linarith [zero_le_one (α := ℝ)]) hε0.le
  have hAz_eq : (B_DF1 * T + L_DF1 * (B_F1 + B_F2) * T ^ 2) * ε ^ 2 * (L_v1 + L_v2) =
      A_z * ε ^ 2 := by dsimp [A_z]; ring
  have hQ_eq : B_v3 * T + B_DF1 * T ^ 2 * B_v3 + L_DF1 * (B_F1 + B_F2) * T ^ 3 * B_v3 +
      L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 3 =
      B_v3 * T + Q_3 * T := by dsimp [Q_3]; ring
  have hlhs_le' : lhs ≤
      (((ε * (L_v1 + L_v2) + A_z * ε ^ 2) * S_z + K_Δ * ε ^ 2 * S_Δ) +
        (B_v3 * T + Q_3 * T) * (N_r * ε ^ 3)) +
      ((ε * (L_v1 + L_v2) * T_z + L_F2 * ε ^ 2 * T_Δ) +
        (B_v3 * (τ - aN) * ε ^ 3 + 2 * B_F1 * T * ε)) := by
    have htmp := hlhs_le; rw [hAz_eq, hQ_eq] at htmp; exact htmp
  clear_value A_z K_Δ Q_3; linarith only [hlhs_le', h1, h2, h3, h1e]

private lemma shifted_slow_integral_bound {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F}
    {g₃ : E → F → ℝ → ℝ → F} {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) {K_x : Set E} {R_z : ℝ} (hRz : 0 < R_z)
    {lam gam α_z t_f : ℝ} (hlam : 0 < lam) (hgam : 0 ≤ gam) (hαz : 0 ≤ α_z)
    {ω₀ ε₀ L_v1 L_v2 L_H1 L_H2 B_v1 B_v2 B_H1 B_H2 B_v3 B_H3 C_H3
      B_F1 B_F2 L_F1 L_F2 B_DF1 R_Kx R_big L_DF1 : ℝ} (_hω₀ : 0 < ω₀)
    (h3_cont : ContinuousOn
      (fun q : ((E × F) × ℝ) × ℝ ↦ (f₃ q.1.1.1 q.1.1.2 q.1.2 q.2, g₃ q.1.1.1 q.1.1.2 q.1.2 q.2))
      (univ ×ˢ Ici ω₀)) (hφ₀ : ContDiff ℝ 3 φ₀) (hT : 0 < T)
    (hLv1 : 0 ≤ L_v1) (hLv2 : 0 ≤ L_v2) (hBv1 : 0 ≤ B_v1) (hBv2 : 0 ≤ B_v2) (hBv3 : 0 ≤ B_v3)
    (hBF10 : 0 ≤ B_F1) (hBF20 : 0 ≤ B_F2) (hLF10 : 0 ≤ L_F1) (hLF20 : 0 ≤ L_F2)
    (hBDF10 : 0 ≤ B_DF1) (hLDF10 : 0 ≤ L_DF1)
    (hbounds : ∀ ε ∈ Ioc 0 ε₀, ∀ t₀ τ : ℝ,
      ∀ p₁ ∈ K_x ×ˢ closedBall (0 : F) R_z, ∀ p₂ ∈ K_x ×ˢ closedBall (0 : F) R_z,
        ‖shiftedV1 φ₀ f₁ p₁.1 p₁.2 τ - shiftedV1 φ₀ f₁ p₂.1 p₂.2 τ‖ ≤ L_v1 * ‖p₁ - p₂‖ ∧
        ‖shiftedV2 φ₀ A T f₁ f₂ g₁ p₁.1 p₁.2 τ - shiftedV2 φ₀ A T f₁ f₂ g₁ p₂.1 p₂.2 τ‖ ≤
          L_v2 * ‖p₁ - p₂‖ ∧
        ‖shiftedH1 φ₀ f₁ g₁ p₁.1 p₁.2 τ - shiftedH1 φ₀ f₁ g₁ p₂.1 p₂.2 τ‖ ≤ L_H1 * ‖p₁ - p₂‖ ∧
        ‖shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ p₁.1 p₁.2 τ - shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ p₂.1 p₂.2 τ‖ ≤
          L_H2 * ‖p₁ - p₂‖ ∧
        ‖shiftedV1 φ₀ f₁ p₁.1 p₁.2 τ‖ ≤ B_v1 ∧ ‖shiftedV2 φ₀ A T f₁ f₂ g₁ p₁.1 p₁.2 τ‖ ≤ B_v2 ∧
        ‖shiftedH1 φ₀ f₁ g₁ p₁.1 p₁.2 τ‖ ≤ B_H1 ∧
        ‖shiftedH2 φ₀ A T f₁ f₂ g₁ g₂ p₁.1 p₁.2 τ‖ ≤ B_H2 ∧
        ‖shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε p₁.1 p₁.2 τ‖ ≤ B_v3 ∧
        ‖shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε p₁.1 p₁.2 τ‖ ≤ B_H3 + C_H3 * ε⁻¹)
    (hBF1 : ∀ x ∈ K_x, ∀ s : ℝ, ‖reducedTildeF1 φ₀ f₁ x s‖ ≤ B_F1)
    (hBF2 : ∀ x ∈ K_x, ∀ s : ℝ, ‖reducedTildeF2 φ₀ A T f₁ f₂ g₁ x s‖ ≤ B_F2)
    (hLF1 : ∀ s : ℝ, ∀ x ∈ K_x, ∀ y ∈ K_x,
      ‖reducedTildeF1 φ₀ f₁ x s - reducedTildeF1 φ₀ f₁ y s‖ ≤ L_F1 * ‖x - y‖)
    (hLF2 : ∀ s : ℝ, ∀ x ∈ K_x, ∀ y ∈ K_x,
      ‖reducedTildeF2 φ₀ A T f₁ f₂ g₁ x s - reducedTildeF2 φ₀ A T f₁ f₂ g₁ y s‖ ≤ L_F2 * ‖x - y‖)
    (hBDF1 : ∀ x ∈ K_x, ∀ s : ℝ, ‖fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z s) x‖ ≤ B_DF1)
    (hRKx : K_x ⊆ closedBall (0 : E) R_Kx) (hRbig : R_big = 3 * max R_Kx 0 + 2)
    (hLDF1 : ∀ s : ℝ, ∀ x ∈ closedBall (0 : E) R_big, ∀ y ∈ closedBall (0 : E) R_big,
      ‖fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z s) x -
        fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z s) y‖ ≤ L_DF1 * ‖x - y‖)
    {ε t₀ τ₁ : ℝ} (hε0 : 0 < ε) (hε_le_ε0 : ε ≤ ε₀) (hε_le1 : ε ≤ 1)
    (hω_ge : ω₀ ≤ (ε ^ 2)⁻¹) (hτ₁ : 0 ≤ τ₁) (hτ₁_tf : τ₁ ≤ t_f / ε ^ 2)
    {X : Set E} {x₀ : E} {z₀ : F} {x : ℝ → E} {z : ℝ → F} {x_tilde : ℝ → E}
    (hsol : IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 τ₁) x₀ z₀ x z)
    (hred : IsReducedSolIn X φ₀ A T f₁ f₂ g₁ (ε ^ 2)⁻¹ (Icc t₀ (t₀ + t_f)) t₀ x₀ x_tilde)
    (hmemK : ∀ τ ∈ Icc (0 : ℝ) τ₁, x τ ∈ K_x ∧ z τ ∈ closedBall (0 : F) R_z)
    (hmemKx : ∀ t ∈ Icc t₀ (t₀ + t_f), x_tilde t ∈ K_x)
    (hz_est : ∀ τ ∈ Icc (0 : ℝ) τ₁, ‖z τ‖ ≤ gam * R_z * Real.exp (-lam * τ) + α_z * ε ^ 2) :
    let I_z : ℝ := gam * R_z / lam + α_z * t_f
    let C_δ : ℝ := (L_v1 + L_v2) * I_z + B_v3 * t_f + 2 * B_F1 * T +
      (B_DF1 * T + L_DF1 * (B_F1 + B_F2) * T ^ 2) * (L_v1 + L_v2) * I_z +
      (B_DF1 * T * B_v3 + L_DF1 * (B_F1 + B_F2) * T ^ 2 * B_v3 +
        L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 2) * t_f + 1
    let M_gron : ℝ := L_F2 + B_DF1 * T * (L_F1 + L_F2) +
      L_DF1 * (B_F1 + B_F2) * T * (1 + T * (L_F1 + L_F2)) + 1
    ∀ τ ∈ Icc (0 : ℝ) τ₁,
      ‖x τ - x_tilde (t₀ + (ε ^ 2) * τ)‖ ≤
        C_δ * ε + M_gron * ε ^ 2 * ∫ s in (0 : ℝ)..τ, ‖x s - x_tilde (t₀ + (ε ^ 2) * s)‖ := by
  intro I_z C_δ M_gron
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε0.ne'
  have hεsq_le : ε ^ 2 ≤ ε := by nlinarith
  have hεcb_le : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  let θ : ℝ → ℝ := fun s ↦ s + (ε ^ 2)⁻¹ * t₀
  let xt : ℝ → E := fun s ↦ x_tilde (t₀ + (ε ^ 2) * s)
  let Δ : ℝ → E := fun s ↦ x s - xt s
  have hmaps : MapsTo (fun r : ℝ ↦ t₀ + (ε ^ 2) * r) (Icc 0 τ₁) (Icc t₀ (t₀ + t_f)) := fun r hr ↦
    ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg ε) hr.1), by
      have h1 : (ε ^ 2) * r ≤ t_f :=
        (mul_le_mul_of_nonneg_left hr.2 (sq_nonneg ε)).trans
          ((mul_le_mul_of_nonneg_left hτ₁_tf (sq_nonneg ε)).trans_eq (mul_div_cancel₀ _ hε2))
      linarith⟩
  have hxt_mem : ∀ s ∈ Icc (0 : ℝ) τ₁, xt s ∈ K_x := fun s hs ↦ hmemKx _ (hmaps hs)
  have hxt_deriv : ∀ s ∈ Icc (0 : ℝ) τ₁, HasDerivWithinAt xt
      (ε • reducedTildeF1 φ₀ f₁ (xt s) (θ s) +
        (ε ^ 2) • reducedTildeF2 φ₀ A T f₁ f₂ g₁ (xt s) (θ s)) (Icc 0 τ₁) s := fun s hs ↦ by
    have hb : HasDerivWithinAt (fun r : ℝ ↦ t₀ + (ε ^ 2) * r) (ε ^ 2) (Icc 0 τ₁) s := by
      simpa using (((hasDerivAt_id' s).const_mul (ε ^ 2)).const_add t₀).hasDerivWithinAt
    have hd := (hred.2 _ (hmaps hs)).2.scomp s hb hmaps
    have hsqrt : Real.sqrt (ε ^ 2)⁻¹ = ε⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hε0.le]
    have hθ_eq : (ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * s) = θ s := by
      dsimp [θ]; rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hε2, one_mul, add_comm]
    refine hd.congr_deriv ?_
    dsimp [xt]; rw [hsqrt, hθ_eq, smul_add, smul_smul]
    have he21 : (ε ^ 2) * ε⁻¹ = ε := by field_simp [hε0.ne']
    rw [he21]
  let Δ' : ℝ → E := fun s ↦
    ε • (shiftedV1 φ₀ f₁ (x s) (z s) (θ s) - reducedTildeF1 φ₀ f₁ (xt s) (θ s)) +
      (ε ^ 2) • (shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (θ s) -
        reducedTildeF2 φ₀ A T f₁ f₂ g₁ (xt s) (θ s)) +
      (ε ^ 3) • shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x s) (z s) s
  have hΔ_deriv : ∀ s ∈ Icc (0 : ℝ) τ₁, HasDerivWithinAt Δ (Δ' s) (Icc 0 τ₁) s := fun s hs ↦ by
    refine ((hsol.2.2 s hs).2.1.sub (hxt_deriv s hs)).congr_deriv ?_
    dsimp [Δ', θ]; simp only [smul_sub]; abel
  have hxc : ContinuousOn x (Icc 0 τ₁) := fun s hs ↦ (hsol.2.2 s hs).2.1.continuousWithinAt
  have hzc : ContinuousOn z (Icc 0 τ₁) := fun s hs ↦ (hsol.2.2 s hs).2.2.continuousWithinAt
  have hxtc : ContinuousOn xt (Icc 0 τ₁) := fun s hs ↦ (hxt_deriv s hs).continuousWithinAt
  have hθc : ContinuousOn θ (Icc 0 τ₁) := (continuous_id.add continuous_const).continuousOn
  have hΔ_cont : ContinuousOn Δ (Icc 0 τ₁) := hxc.sub hxtc
  have hv1c : ContinuousOn (fun s ↦ shiftedV1 φ₀ f₁ (x s) (z s) (θ s)) (Icc 0 τ₁) :=
    hreg.contDiffSpatial_shiftedV1.continuous.comp_continuousOn ((hxc.prodMk hzc).prodMk hθc)
  have hf1c : ContinuousOn (fun s ↦ reducedTildeF1 φ₀ f₁ (xt s) (θ s)) (Icc 0 τ₁) :=
    hreg.contDiffParam_reducedTildeF1.continuous.comp_continuousOn (hxtc.prodMk hθc)
  have hv2c : ContinuousOn (fun s ↦ shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (θ s)) (Icc 0 τ₁) :=
    hreg.contDiffSpatial_shiftedV2.continuous.comp_continuousOn ((hxc.prodMk hzc).prodMk hθc)
  have hf2c : ContinuousOn (fun s ↦ reducedTildeF2 φ₀ A T f₁ f₂ g₁ (xt s) (θ s)) (Icc 0 τ₁) :=
    hreg.contDiffParam_reducedTildeF2.continuous.comp_continuousOn (hxtc.prodMk hθc)
  have hv3c : ContinuousOn (fun s ↦
      shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x s) (z s) s) (Icc 0 τ₁) := by
    have hyc : ContinuousOn
        (fun s ↦ nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε (x s) (z s) (θ s)) (Icc 0 τ₁) := by
      simp only [nearIdY_def]
      exact ((hzc.add ((hφ₀.continuous).comp_continuousOn hxc)).add
        (continuousOn_const.smul
          (hreg.contDiffParam_reducedPhi1.continuous.comp_continuousOn (hxc.prodMk hθc)))).add
        (continuousOn_const.smul
          (hreg.contDiffParam_reducedPhi2.continuous.comp_continuousOn (hxc.prodMk hθc)))
    have h3c : ContinuousOn (fun s ↦ f₃ (x s) (nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε (x s) (z s) (θ s))
        (t₀ + (ε ^ 2) * s) (ε ^ 2)⁻¹) (Icc 0 τ₁) := by
      have hmap : ContinuousOn (fun s : ℝ ↦
          (((x s, nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε (x s) (z s) (θ s)),
            t₀ + (ε ^ 2) * s), (ε ^ 2)⁻¹)) (Icc 0 τ₁) :=
        (((hxc.prodMk hyc).prodMk (continuous_const.add
          (continuous_const.mul continuous_id)).continuousOn)).prodMk continuousOn_const
      exact continuous_fst.continuousOn.comp (h3_cont.comp hmap fun _ _ ↦ ⟨mem_univ _, hω_ge⟩)
        (mapsTo_univ _ _)
    simp only [shiftedV3_def, ite_eq_left_iff.mpr fun h ↦ (h hε0).elim,
      exactTauRHSX_def, singPertTotalX_apply]
    have hsq : Real.sqrt (ε ^ 2)⁻¹ = ε⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hε0.le]
    simp only [hsq, inv_inv]
    have harg : ContinuousOn (fun s ↦ ((x s, nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε (x s) (z s) (θ s)),
        (ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * s))) (Icc 0 τ₁) :=
      (hxc.prodMk hyc).prodMk (continuous_const.mul (continuous_const.add
        (continuous_const.mul continuous_id))).continuousOn
    exact continuousOn_const.smul ((continuousOn_const.smul
      (((continuousOn_const.smul ((isRegularSingPert_iff.mp hreg).1.continuous.comp_continuousOn
        harg)).add ((isRegularSingPert_iff.mp hreg).2.1.continuous.comp_continuousOn harg)).add
        (continuousOn_const.smul h3c))).sub
      ((continuousOn_const.smul hv1c).add (continuousOn_const.smul hv2c)))
  have hΔ_deriv_cont : ContinuousOn Δ' (Icc 0 τ₁) :=
    ((continuousOn_const.smul (hv1c.sub hf1c)).add
      (continuousOn_const.smul (hv2c.sub hf2c))).add (continuousOn_const.smul hv3c)
  have hΔ_ftc : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) τ₁ → b ∈ Icc (0 : ℝ) τ₁ → a ≤ b →
      Δ b - Δ a = ∫ s in a..b, Δ' s := fun a b ha hb hab ↦
    (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      (hΔ_cont.mono (Icc_subset_Icc ha.1 hb.2))
      (fun s hs ↦ (hΔ_deriv s ⟨ha.1.trans hs.1.le, hs.2.le.trans hb.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ico_mem_nhdsGT hs.2)
          (Ico_subset_Icc_self.trans (Icc_subset_Icc (ha.1.trans hs.1.le) hb.2))))
      ((hΔ_deriv_cont.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab)).symm
  have hIz_bound : ∀ τ ∈ Icc (0 : ℝ) τ₁, ∫ s in (0 : ℝ)..τ, ‖z s‖ ≤ I_z := fun τ hτ ↦ by
    have hexp_c : Continuous (fun s : ℝ ↦ Real.exp (-lam * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hle := intervalIntegral.integral_mono_on (μ := volume) hτ.1
      ((hzc.norm.mono (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1)
      (((continuous_const.mul hexp_c).add continuous_const).intervalIntegrable 0 τ)
      (fun s hs ↦ hz_est s ⟨hs.1, hs.2.trans hτ.2⟩)
    have hexp_eval : ∫ s in (0 : ℝ)..τ, (gam * R_z * Real.exp (-lam * s) + α_z * ε ^ 2) =
        gam * R_z * ((1 - Real.exp (-lam * τ)) / lam) + α_z * ε ^ 2 * τ := by
      rw [intervalIntegral.integral_add (f := fun s ↦ gam * R_z * Real.exp (-lam * s))
        (g := fun _ ↦ α_z * ε ^ 2) ((continuous_const.mul hexp_c).intervalIntegrable 0 τ)
        (continuousOn_const.intervalIntegrable_of_Icc hτ.1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have hftc : ∫ s in (0 : ℝ)..τ, Real.exp (-lam * s) = (1 - Real.exp (-lam * τ)) / lam := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt (fun r : ℝ ↦ -Real.exp (-lam * r) / lam)
            (Real.exp (-lam * s)) s := fun s _ ↦ by
          have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-lam * r)) (-lam * Real.exp (-lam * s)) s :=
            by simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-lam)).exp
          refine (h1.neg.div_const lam).congr_deriv ?_; field_simp [hlam.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hexp_c.intervalIntegrable 0 τ)]
        simp [sub_div, neg_div]; ring
      rw [hftc]; ring
    dsimp only [Pi.add_apply, Pi.mul_apply] at hle; rw [hexp_eval] at hle
    have h1 : gam * R_z * ((1 - Real.exp (-lam * τ)) / lam) ≤ gam * R_z / lam := by
      have hexp_pos : 0 < Real.exp (-lam * τ) := Real.exp_pos _
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hlam]
      exact mul_le_of_le_one_right (mul_nonneg hgam hRz.le) (by linarith only [hexp_pos])
    have h2 : α_z * ε ^ 2 * τ ≤ α_z * t_f :=
      ((mul_le_mul_of_nonneg_left hτ.2 (by positivity : 0 ≤ α_z * ε ^ 2)).trans
        (mul_le_mul_of_nonneg_left hτ₁_tf (by positivity : 0 ≤ α_z * ε ^ 2))).trans_eq
        (by rw [mul_assoc, mul_div_cancel₀ _ hε2])
    exact hle.trans (add_le_add h1 h2)
  intro τ hτ
  have hΔ0 : Δ 0 = 0 := by simp [Δ, xt, hsol.1, hred.1]
  have hΔτ_eq : Δ τ = ∫ s in (0 : ℝ)..τ, Δ' s := by
    have h := hΔ_ftc 0 τ ⟨le_rfl, hτ₁⟩ hτ hτ.1; rwa [hΔ0, sub_zero] at h
  let N : ℕ := ⌊τ / T⌋₊
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * T
  have ha_succ : ∀ k : ℕ, a (k + 1) = a k + T := fun k ↦ by dsimp [a]; push_cast; ring
  have ha_mono : Monotone a := fun i j hij ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT.le
  have haN_le : a N ≤ τ :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hτ.1 hT.le)) hT.le).trans_eq
      (div_mul_cancel₀ _ hT.ne')
  have hτ_lt : τ < a N + T := by
    have h2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (τ / T)) hT
    rw [div_mul_cancel₀ _ hT.ne'] at h2; dsimp [a, N]; linarith
  have ha_mem : ∀ k ≤ N, a k ∈ Icc (0 : ℝ) τ := fun k hk ↦
    ⟨mul_nonneg (Nat.cast_nonneg k) hT.le, (ha_mono hk).trans haN_le⟩
  have hsplit_tot : ∫ s in (0 : ℝ)..τ, Δ' s =
      (∑ k ∈ Finset.range N, ∫ s in (a k)..(a (k + 1)), Δ' s) + ∫ s in (a N)..τ, Δ' s :=
    (sum_block_integrals_add_tail hT.le hτ.1 haN_le
      (hΔ_deriv_cont.mono (Icc_subset_Icc_right hτ.2))).symm
  have hv_bnds : ∀ s ∈ Icc (0 : ℝ) τ₁,
      (‖shiftedV1 φ₀ f₁ (x s) (z s) (θ s) - shiftedV1 φ₀ f₁ (x s) 0 (θ s)‖ ≤ L_v1 * ‖z s‖) ∧
      (‖shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (θ s) -
        shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) 0 (θ s)‖ ≤ L_v2 * ‖z s‖) ∧
      (‖shiftedV1 φ₀ f₁ (x s) (z s) (θ s)‖ ≤ B_v1) ∧
      (‖shiftedV2 φ₀ A T f₁ f₂ g₁ (x s) (z s) (θ s)‖ ≤ B_v2) ∧
      (‖shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x s) (z s) s‖ ≤ B_v3) := by
    intro s hs
    have hb1 := hbounds ε ⟨hε0, hε_le_ε0⟩ t₀ (θ s) (x s, z s)
      ⟨(hmemK s hs).1, (hmemK s hs).2⟩ (x s, 0)
      ⟨(hmemK s hs).1, mem_closedBall.mpr (by simp [hRz.le])⟩
    have hb2 := hbounds ε ⟨hε0, hε_le_ε0⟩ t₀ s (x s, z s)
      ⟨(hmemK s hs).1, (hmemK s hs).2⟩ (x s, 0)
      ⟨(hmemK s hs).1, mem_closedBall.mpr (by simp [hRz.le])⟩
    have hd : ‖((x s, z s) : E × F) - (x s, 0)‖ = ‖z s‖ := by simp [Prod.norm_def]
    exact ⟨hb1.1.trans_eq (by rw [hd]), hb1.2.1.trans_eq (by rw [hd]),
      hb1.2.2.2.2.1, hb1.2.2.2.2.2.1, hb2.2.2.2.2.2.2.2.2.1⟩
  have hblock : ∀ k ∈ Finset.range N,
      ‖∫ s in (a k)..(a (k + 1)), Δ' s‖ ≤
        (ε * (L_v1 + L_v2) +
          (B_DF1 * T + L_DF1 * (B_F1 + B_F2) * T ^ 2) * ε ^ 2 * (L_v1 + L_v2)) *
          (∫ s in (a k)..(a (k + 1)), ‖z s‖) +
        (L_F2 + B_DF1 * T * (L_F1 + L_F2) +
          L_DF1 * (B_F1 + B_F2) * T * (1 + T * (L_F1 + L_F2))) * ε ^ 2 *
          (∫ s in (a k)..(a (k + 1)), ‖Δ s‖) +
        (B_v3 * T + B_DF1 * T ^ 2 * B_v3 + L_DF1 * (B_F1 + B_F2) * T ^ 3 * B_v3 +
          L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 3) * ε ^ 3 := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hsub : Icc (a k) (a (k + 1)) ⊆ Icc (0 : ℝ) τ₁ :=
      Icc_subset_Icc (ha_mem k hkN.le).1 ((ha_mem (k + 1) hkN).2.trans hτ.2)
    exact shifted_slow_period_block_bound hreg hLv1 hLv2 hBv1 hBv2 hBv3
      hBF10 hBF20 hLF10 hLF20 hBDF10 hLDF10 hBF1 hBF2 hLF1 hLF2 hBDF1 hRKx hRbig hLDF1
      hT hε0 hε_le1 (ha_succ k) (fun s hs ↦ (hmemK s (hsub hs)).1) (fun s hs ↦ hxt_mem s (hsub hs))
      (hxc.mono hsub) (hzc.mono hsub) (hxtc.mono hsub)
      (fun s hs ↦ (hv_bnds s (hsub hs)).1) (fun s hs ↦ (hv_bnds s (hsub hs)).2.1)
      (fun s hs ↦ (hv_bnds s (hsub hs)).2.2.1) (fun s hs ↦ (hv_bnds s (hsub hs)).2.2.2.1)
      (fun s hs ↦ (hv_bnds s (hsub hs)).2.2.2.2)
      (fun s hs ↦ (hsol.2.2 s (hsub hs)).2.1.mono hsub)
      (fun s hs ↦ (hxt_deriv s (hsub hs)).mono hsub) (hΔ_deriv_cont.mono hsub) (fun _ ↦ rfl)
  have htail : ‖∫ s in (a N)..τ, Δ' s‖ ≤
      ε * (L_v1 + L_v2) * (∫ s in (a N)..τ, ‖z s‖) +
      L_F2 * ε ^ 2 * (∫ s in (a N)..τ, ‖Δ s‖) +
      (B_v3 * (τ - a N) * ε ^ 3 + 2 * B_F1 * T * ε) := by
    have hsub_t : Icc (a N) τ ⊆ Icc (0 : ℝ) τ₁ := Icc_subset_Icc (ha_mem N le_rfl).1 hτ.2
    exact shifted_slow_tail_bound hε0 hε_le1 haN_le hτ_lt
      (hzc.mono hsub_t) (hxtc.mono hsub_t) (hxc.mono hsub_t)
      (fun s hs ↦ (hv_bnds s (hsub_t hs)).1) (fun s hs ↦ (hv_bnds s (hsub_t hs)).2.1)
      (fun s hs ↦ (hv_bnds s (hsub_t hs)).2.2.2.2)
      (fun s hs ↦ hLF2 (θ s) (x s) (hmemK s (hsub_t hs)).1 (xt s) (hxt_mem s (hsub_t hs)))
      (fun s hs ↦ hBF1 (x s) (hmemK s (hsub_t hs)).1 (θ s))
      (fun s hs ↦ hBF1 (xt s) (hxt_mem s (hsub_t hs)) (θ s)) (fun _ ↦ rfl)
  have hsum_z : (∑ k ∈ Finset.range N, ∫ s in (a k)..(a (k + 1)), ‖z s‖) +
      ∫ s in (a N)..τ, ‖z s‖ = ∫ s in (0 : ℝ)..τ, ‖z s‖ :=
    sum_block_integrals_add_tail hT.le hτ.1 haN_le (hzc.norm.mono (Icc_subset_Icc_right hτ.2))
  have hsum_Δ : (∑ k ∈ Finset.range N, ∫ s in (a k)..(a (k + 1)), ‖Δ s‖) +
      ∫ s in (a N)..τ, ‖Δ s‖ = ∫ s in (0 : ℝ)..τ, ‖Δ s‖ :=
    sum_block_integrals_add_tail hT.le hτ.1 haN_le (hΔ_cont.norm.mono (Icc_subset_Icc_right hτ.2))
  change ‖Δ τ‖ ≤ C_δ * ε + M_gron * ε ^ 2 * ∫ s in (0 : ℝ)..τ, ‖Δ s‖
  rw [hΔτ_eq, hsplit_tot]
  have htri_tot := (norm_add_le (_ : E) (_ : E)).trans
    (add_le_add (norm_sum_le (Finset.range N) (fun k ↦ ∫ s in (a k)..(a (k + 1)), Δ' s)) htail)
  have hsum_blk := Finset.sum_le_sum hblock
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum_blk
  exact shifted_slow_gronwall_combine (N_r := (N : ℝ)) (I_z := I_z)
    (M_gron := M_gron) (C_δ := C_δ) hT.le hε0 hεsq_le hε2 hLv1 hLv2
    hBv1 hBv2 hBv3 hBF10 hBF20 hLF10 hLF20 hBDF10 hLDF10
    (intervalIntegral.integral_nonneg haN_le fun _ _ ↦ norm_nonneg _)
    (intervalIntegral.integral_nonneg hτ.1 fun _ _ ↦ norm_nonneg _)
    (hIz_bound τ hτ) hsum_z
    (intervalIntegral.integral_nonneg haN_le fun _ _ ↦ norm_nonneg _)
    (intervalIntegral.integral_nonneg hτ.1 fun _ _ ↦ norm_nonneg _)
    hsum_Δ (hτ.2.trans hτ₁_tf) haN_le rfl rfl rfl (htri_tot.trans (add_le_add hsum_blk le_rfl))

/-- **Slow-Variable Periodic Block-Averaging Grönwall Estimate (`arXiv:2203.16808v1`, Lemma B.2)**:
if `(x, z)` solves the shifted fast-time system on `[0, τ₁]` (`τ₁ ≤ t_f / ε²`) inside compact sets
`K_x × closedBall 0 R_z`, `x̃` solves the reduced second-order oscillating system inside `K_x`, and
`‖z(τ)‖ ≤ γ R_z exp(-λ τ) + α_z ε²`, then `‖x(τ) - x̃(t₀ + ε² τ)‖ ≤ C_gron * ε`. -/
theorem shifted_slow_block_gronwall {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E} {g₁ g₂ : E → F → ℝ → F}
    {g₃ : E → F → ℝ → ℝ → F} {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    {K_x : Set E} (hKx : IsCompact K_x) {R_z : ℝ} (hRz : 0 < R_z)
    {lam gam α_z t_f : ℝ} (hlam : 0 < lam) (hgam : 0 ≤ gam) (hαz : 0 ≤ α_z) (htf : 0 < t_f) :
    ∃ eps_slow > (0 : ℝ), ∃ C_gron > (0 : ℝ),
      ∀ ε ∈ Ioc (0 : ℝ) eps_slow, ∀ t₀ τ₁ : ℝ, 0 ≤ τ₁ → τ₁ ≤ t_f / ε ^ 2 →
        ∀ {X : Set E} {x₀ : E} {z₀ : F} {x : ℝ → E} {z : ℝ → F} {x_tilde : ℝ → E},
          IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 τ₁) x₀ z₀ x z →
          IsReducedSolIn X φ₀ A T f₁ f₂ g₁ (ε ^ 2)⁻¹ (Icc t₀ (t₀ + t_f)) t₀ x₀ x_tilde →
          (∀ τ ∈ Icc (0 : ℝ) τ₁, x τ ∈ K_x ∧ z τ ∈ closedBall (0 : F) R_z) →
          (∀ t ∈ Icc t₀ (t₀ + t_f), x_tilde t ∈ K_x) →
          (∀ τ ∈ Icc (0 : ℝ) τ₁, ‖z τ‖ ≤ gam * R_z * Real.exp (-lam * τ) + α_z * ε ^ 2) →
          ∀ τ ∈ Icc (0 : ℝ) τ₁, ‖x τ - x_tilde (t₀ + (ε ^ 2) * τ)‖ ≤ C_gron * ε := by
  obtain ⟨_, _, _, _, hT, _, ⟨ω₀, hω₀, h3_cont, _, _⟩, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  obtain ⟨ε₀, hε₀, L_v1, hLv1, L_v2, hLv2, _, _, _, _,
    B_v1, hBv1, B_v2, hBv2, _, _, _, _, B_v3, hBv3, _, _, _, _, hbounds⟩ :=
    hreg.exists_shifted_bounds (hKx.prod (isCompact_closedBall (0 : F) R_z))
  obtain ⟨B_F1, hBF10, hBF1⟩ :=
    hreg.contDiffParam_reducedTildeF1.periodic_exists_norm_le hT hreg.reducedTildeF1_periodic hKx
  obtain ⟨B_F2, hBF20, hBF2⟩ :=
    hreg.contDiffParam_reducedTildeF2.periodic_exists_norm_le hT hreg.reducedTildeF2_periodic hKx
  obtain ⟨L_F1, hLF10, hLF1⟩ := hreg.contDiffParam_reducedTildeF1.periodic_exists_lipschitzOn
    (by decide) hT hreg.reducedTildeF1_periodic hKx
  obtain ⟨L_F2, hLF20, hLF2⟩ := hreg.contDiffParam_reducedTildeF2.periodic_exists_lipschitzOn
    le_rfl hT hreg.reducedTildeF2_periodic hKx
  obtain ⟨B_DF1, hBDF10, hBDF1_raw⟩ := hreg.contDiffParam_reducedTildeF1.periodic_exists_bound
    hT hreg.reducedTildeF1_periodic hKx (j := 1) (by decide)
  have hBDF1 : ∀ x ∈ K_x, ∀ s : ℝ, ‖fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z s) x‖ ≤ B_DF1 :=
    fun x hx s ↦ by simpa only [norm_iteratedFDeriv_one] using hBDF1_raw x hx s
  obtain ⟨R_Kx, hRKx⟩ := hKx.isBounded.subset_closedBall (0 : E)
  let R_big : ℝ := 3 * max R_Kx 0 + 2
  have hper_df : ∀ (w : E) (s : ℝ),
      fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z (s + T)) w =
        fderiv ℝ (fun z ↦ reducedTildeF1 φ₀ f₁ z s) w := fun w s ↦
    congrFun (congrArg (fderiv ℝ) (funext fun z ↦ hreg.reducedTildeF1_periodic z s)) w
  obtain ⟨L_DF1, hLDF10, hLDF1⟩ :=
    (hreg.contDiffParam_reducedTildeF1.fderiv_right).periodic_exists_lipschitzOn
      le_rfl hT hper_df (isCompact_closedBall (0 : E) R_big)
  let I_z : ℝ := gam * R_z / lam + α_z * t_f
  let C_δ : ℝ := (L_v1 + L_v2) * I_z + B_v3 * t_f + 2 * B_F1 * T +
    (B_DF1 * T + L_DF1 * (B_F1 + B_F2) * T ^ 2) * (L_v1 + L_v2) * I_z +
    (B_DF1 * T * B_v3 + L_DF1 * (B_F1 + B_F2) * T ^ 2 * B_v3 +
      L_DF1 * ((B_v1 + B_v2 + B_v3) ^ 2 + (B_F1 + B_F2) ^ 2) * T ^ 2) * t_f + 1
  let M_gron : ℝ := L_F2 + B_DF1 * T * (L_F1 + L_F2) +
    L_DF1 * (B_F1 + B_F2) * T * (1 + T * (L_F1 + L_F2)) + 1
  let C_gron : ℝ := C_δ * Real.exp (M_gron * t_f)
  refine ⟨min ε₀ (min 1 (Real.sqrt ω₀)⁻¹),
    lt_min hε₀ (lt_min zero_lt_one (inv_pos.mpr (Real.sqrt_pos.mpr hω₀))),
    C_gron, mul_pos (by dsimp [C_δ, I_z]; positivity) (Real.exp_pos _), ?_⟩
  intro ε hε t₀ τ₁ hτ₁ hτ₁_tf X x₀ z₀ x z x_tilde hsol hred hmemK hmemKx hz_est
  have hε0 : 0 < ε := hε.1
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε0.ne'
  have hε_le1 : ε ≤ 1 := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hω_ge : ω₀ ≤ (ε ^ 2)⁻¹ := by
    have h2 : Real.sqrt ω₀ ≤ ε⁻¹ := (le_inv_comm₀ hε0 (Real.sqrt_pos.mpr hω₀)).mp
      (hε.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc ω₀ = (Real.sqrt ω₀) ^ 2 := (Real.sq_sqrt hω₀.le).symm
      _ ≤ (ε⁻¹) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos (Real.sqrt_pos.mpr hω₀),
          abs_of_pos (inv_pos.mpr hε0)])
      _ = (ε ^ 2)⁻¹ := inv_pow ε 2
  have hmaps : MapsTo (fun r : ℝ ↦ t₀ + (ε ^ 2) * r) (Icc 0 τ₁) (Icc t₀ (t₀ + t_f)) :=
    fun r hr ↦ by
    have h1 : (ε ^ 2) * r ≤ t_f := (mul_le_mul_of_nonneg_left hr.2 (sq_nonneg ε)).trans
      ((mul_le_mul_of_nonneg_left hτ₁_tf (sq_nonneg ε)).trans_eq (mul_div_cancel₀ _ hε2))
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg ε) hr.1), by linarith⟩
  have hΔc : ContinuousOn (fun s ↦ ‖x s - x_tilde (t₀ + (ε ^ 2) * s)‖) (Icc 0 τ₁) :=
    (ContinuousOn.sub (fun s hs ↦ (hsol.2.2 s hs).2.1.continuousWithinAt)
      (ContinuousOn.comp (g := x_tilde) (f := fun r : ℝ ↦ t₀ + (ε ^ 2) * r)
        (fun t ht ↦ (hred.2 t ht).2.continuousWithinAt)
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hmaps)).norm
  have hΔ_gron := le_mul_exp_of_le_add_mul_integral hτ₁ (by positivity : 0 ≤ M_gron * ε ^ 2) hΔc
    (shifted_slow_integral_bound hreg hRz hlam hgam hαz hω₀ h3_cont hφ₀ hT
      hLv1.le hLv2.le hBv1.le hBv2.le hBv3.le hBF10 hBF20 hLF10 hLF20 hBDF10 hLDF10
      hbounds hBF1 hBF2 hLF1 hLF2 hBDF1 hRKx rfl hLDF1 hε0 (hε.2.trans (min_le_left _ _))
      hε_le1 hω_ge hτ₁ hτ₁_tf hsol hred hmemK hmemKx hz_est)
  intro τ hτ
  have h1 : (M_gron * ε ^ 2) * (τ - 0) ≤ M_gron * t_f := by
    rw [sub_zero]; exact (mul_le_mul_of_nonneg_left (hτ.2.trans hτ₁_tf)
      (by positivity)).trans_eq (by rw [mul_assoc, mul_div_cancel₀ _ hε2])
  exact ((hΔ_gron τ hτ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1)
    (by positivity))).trans_eq (by dsimp [C_gron]; ring)

end PeriodicBlockAveraging

end Papers.arxiv_2203_16808
