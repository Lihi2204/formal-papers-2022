module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Local Lipschitz Bound for Analytic ODE Right-Hand Sides

Provides the uniform Cauchy Lipschitz estimate (`fan_local_lipschitz`) on a small ball around
`c₀(x)` for a nonlinear holomorphic map `F_an(x, ℏ, y)` admitting a first-order Gevrey asymptotic
bound on `borelDisc θ d`.
-/

public section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

section FormalExtractionLip

/-- Uniform local Lipschitz estimate in `y` for `F_an (x, h, y)` near `y₀` when `F_an` is
holomorphic on `U ×ˢ borelDisc θ d ×ˢ U_y` and `O(h)`-close to `F_ser0`. -/
theorem fan_local_lipschitz {N : ℕ} {U : Set ℂ} {U_y : Set (Fin N → ℂ)}
    (hUy : IsOpen U_y) {θ d : ℝ} (hd : 0 < d)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ} {F_ser0 : ℂ × (Fin N → ℂ) → Fin N → ℂ}
    {x : ℂ} (hx : x ∈ U) {y₀ : Fin N → ℂ} {δ_y : ℝ} (hδ_y : 0 < δ_y)
    (hball_y : Metric.ball y₀ δ_y ⊆ U_y)
    (hF_an : DifferentiableOn ℂ F_an (U ×ˢ borelDisc θ d ×ˢ U_y))
    (hF_ser0 : DifferentiableOn ℂ F_ser0 (U ×ˢ U_y))
    {C₁ M₁ : ℝ} (hC₁ : 0 < C₁) (hM₁ : 0 < M₁)
    (hF1 : ∀ y ∈ Metric.ball y₀ δ_y, ∀ h ∈ borelDisc θ d,
      ‖F_an (x, h, y) - F_ser0 (x, y)‖ ≤ C₁ * M₁ * ‖h‖) :
    ∃ K_an > 0, ∀ y₁ ∈ Metric.closedBall y₀ (δ_y / 4), ∀ y₂ ∈ Metric.closedBall y₀ (δ_y / 4),
      ∀ h ∈ borelDisc θ d, ‖h‖ ≤ min d 1 →
        ‖F_an (x, h, y₁) - F_an (x, h, y₂)‖ ≤ (8 * K_an / δ_y) * ‖y₁ - y₂‖ := by
  have hF0_cont : ContinuousOn (fun y ↦ F_ser0 (x, y)) (closedBall y₀ (δ_y / 2)) :=
    (hF_ser0.comp ((differentiableOn_const x).prodMk differentiableOn_id)
      fun y hy ↦ ⟨hx, hball_y (closedBall_subset_ball (half_lt_self hδ_y) hy)⟩).continuousOn
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall y₀ (δ_y / 2)).exists_bound_of_continuousOn hF0_cont
  let K_an := max K₀ 0 + C₁ * M₁ * min d 1 + 1
  have hK_an : 0 < K_an := by positivity
  refine ⟨K_an, hK_an, fun y₁ hy₁ y₂ hy₂ h hh hh1 ↦ ?_⟩
  have hFan_bd {y : Fin N → ℂ} (hy : y ∈ closedBall y₀ (δ_y / 2)) :
      ‖F_an (x, h, y)‖ ≤ K_an := by
    have hb := hF1 y (closedBall_subset_ball (half_lt_self hδ_y) hy) h hh
    calc ‖F_an (x, h, y)‖ ≤ ‖F_ser0 (x, y)‖ + ‖F_an (x, h, y) - F_ser0 (x, y)‖ := by
          simpa using norm_add_le (F_ser0 (x, y)) (F_an (x, h, y) - F_ser0 (x, y))
      _ ≤ max K₀ 0 + C₁ * M₁ * min d 1 := add_le_add ((hK₀ y hy).trans (le_max_left _ _))
          (hb.trans (mul_le_mul_of_nonneg_left hh1 (by positivity)))
      _ ≤ K_an := by dsimp [K_an]; linarith
  let γ : ℝ → Fin N → ℂ := fun t ↦ (1 - t) • y₂ + t • y₁
  have hγ_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ closedBall y₀ (δ_y / 4) :=
    (convex_closedBall y₀ (δ_y / 4)) hy₂ hy₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_diff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      DifferentiableAt ℂ (fun y ↦ F_an (x, h, y)) (γ t) :=
    (hF_an.comp ((differentiableOn_const x).prodMk ((differentiableOn_const h).prodMk
      differentiableOn_id)) fun y hy ↦ ⟨hx, hh, hy⟩).differentiableAt
      (hUy.mem_nhds (hball_y (closedBall_subset_ball (by linarith) (hγ_mem t ht))))
  have hderiv_γ (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ F_an (x, h, γ s))
        (fderiv ℂ (fun y ↦ F_an (x, h, y)) (γ t) (y₁ - y₂)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hγ_d : HasDerivAt γ (y₁ - y₂) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • y₂) ((-1 : ℝ) • y₂) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const y₂
      have h2 : HasDerivAt (fun s : ℝ ↦ s • y₁) ((1 : ℝ) • y₁) t := by
        simpa using (hasDerivAt_id t).smul_const y₁
      simpa only [γ, neg_one_smul, one_smul, sub_eq_add_neg, add_comm] using h1.fun_add h2
    exact ((hγ_diff t ht).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ_d
  have hint_γ : IntervalIntegrable (fun t : ℝ ↦
      fderiv ℂ (fun y ↦ F_an (x, h, y)) (γ t) (y₁ - y₂)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun t ht ↦ ?_
    have hAn := (hF_an.comp ((differentiableOn_const x).prodMk ((differentiableOn_const h).prodMk
      differentiableOn_id)) fun y hy ↦ ⟨hx, hh, hy⟩).analyticOnNhd_of_finiteDimensional hUy
    exact ((hAn _ (hball_y (closedBall_subset_ball (by linarith)
      (hγ_mem t ht)))).fderiv.continuousAt.comp
      (by fun_prop : Continuous γ).continuousAt |>.clm_apply
      continuousAt_const).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_γ hint_γ
  have hγ0 : γ 0 = y₂ := by simp [γ]
  have hγ1 : γ 1 = y₁ := by simp [γ]
  rw [hγ0, hγ1] at hftc
  have hbd_fderiv (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ‖fderiv ℂ (fun y ↦ F_an (x, h, y)) (γ t)‖ ≤ 8 * K_an / δ_y := by
    have hsub_y : ball (γ t) (δ_y / 4) ⊆ closedBall y₀ (δ_y / 2) := fun u hu ↦
      mem_closedBall.mpr ((dist_triangle u (γ t) y₀).trans (by
        have h1 := (mem_ball.mp hu).le
        have h2 := mem_closedBall.mp (hγ_mem t (Ioc_subset_Icc_self ht))
        linarith))
    have hd_ball : DifferentiableOn ℂ (fun y ↦ F_an (x, h, y)) (ball (γ t) (δ_y / 4)) :=
      (hF_an.comp ((differentiableOn_const x).prodMk ((differentiableOn_const h).prodMk
        differentiableOn_id)) fun y hy ↦ ⟨hx, hh, hy⟩).mono
        (hsub_y.trans (closedBall_subset_ball (half_lt_self hδ_y)) |>.trans hball_y)
    exact (TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hd_ball (by positivity)
      fun u hu ↦ hFan_bd (hsub_y hu)).trans_eq (by field_simp [hδ_y.ne']; ring)
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (8 * K_an / δ_y) * ‖y₁ - y₂‖)
    fun t ht ↦ ?_).trans_eq (by norm_num)
  rw [uIoc_of_le zero_le_one] at ht
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hbd_fderiv t ht)
    (norm_nonneg _))

end FormalExtractionLip

end Papers.arxiv_2201_04526
