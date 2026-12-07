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
public import Papers.arxiv_2203_04807.Basic
public import Papers.arxiv_2203_04807.LocalExistence

import PaperLib.Analysis.PDE.DiagonalHyperbolic.Continuation
import PaperLib.Analysis.PDE.DiagonalHyperbolic.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.Analysis.PDE.DiagonalHyperbolic.CharacteristicDeriv
import PaperLib.Analysis.PDE.DiagonalHyperbolic.CoefficientBounds

/-!
# Uniqueness and Continuation Blow-Up Alternative for the 1D Quasilinear Wave Equation

This module establishes uniqueness and the first-order derivative continuation / blow-up alternative
for the canonical maximal classical solution `constructedWaveSol` from `LocalExistence.lean`:

* `Papers.arxiv_2203_04807.constructedWaveSol_eq_of_isClassicalWaveSol`: any compactly supported
  $C^2$ classical wave solution on `[0, T']` with `HasScaledInitData` remaining inside
  `(-δ_c, δ_c)` satisfies `ENNReal.ofReal T' < constructedWaveMaxLifespan` and agrees identically
  with `constructedWaveSol` on `[0, T'] × ℝ`.
* `Papers.arxiv_2203_04807.unbounded_grad_of_constructedWaveMaxLifespan_lt_top`: if
  `constructedWaveMaxLifespan < ⊤` and `|constructedWaveSol|` stays bounded by `δ_K < δ_c` on
  `[0, T^*)`, then `|u_t| + |u_x|` must be unbounded on `[0, T^*) × ℝ`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Interval

namespace Papers.arxiv_2203_04807

section UniquenessAndBlowupAlternative

private theorem isCompactlyEnclosedDiagSolOn_of_classical {c φ : ℝ → ℝ}
    {c₀ δ_c lam ε T' : ℝ} {v : ℝ → ℝ → ℝ}
    (hc₀ : 0 < c₀) (hδ : 0 < δ_c)
    (hc_b : ∀ θ : ℝ, |θ| < 2 * δ_c → ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ ∧ c θ ≤ 2 * c₀)
    (hφ : ContDiff ℝ 2 φ) (hε : 0 < ε)
    (hT' : 0 < T') (hv_sol : IsClassicalWaveSol c lam (Icc 0 T') v)
    (hv_supp : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → v t x = 0)
    (hv_init : HasScaledInitData c φ ε v)
    (hv_dom : ∀ t ∈ Icc 0 T', ∀ x : ℝ, |v t x| < δ_c) :
    DiagonalHyperbolic.IsCompactlyEnclosedDiagSolOn
      (waveStateDomain δ_c) (waveDiagLam c 1) (waveDiagG c lam 1)
      (waveInitData c φ ε) 0 T'
      (fun t x ↦ ![v t x, riemannR c v t x, riemannS c v t x]) := by
  let w_v : ℝ → ℝ → (Fin 3 → ℝ) := fun t x ↦ ![v t x, riemannR c v t x, riemannS c v t x]
  change DiagonalHyperbolic.IsCompactlyEnclosedDiagSolOn
    (waveStateDomain δ_c) (waveDiagLam c 1) (waveDiagG c lam 1) (waveInitData c φ ε) 0 T' w_v
  have hc_b2 : ∀ θ : ℝ, |θ| < 2 * δ_c → ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ :=
    fun θ hθ ↦ ⟨(hc_b θ hθ).1, (hc_b θ hθ).2.1⟩
  have hw_v_cd : ContDiffOn ℝ 1 (uncurry w_v) (DiagonalHyperbolic.spaceTimeSlab 0 T') := by
    rw [contDiffOn_pi]
    intro i p hp
    have hp1 := DiagonalHyperbolic.mem_spaceTimeSlab.mp hp
    fin_cases i
    · exact ((hv_sol.contDiffAt_u p.1 hp1 p.2).of_le (by norm_num)).contDiffWithinAt
    · exact (contDiffAt_riemannR (hv_sol.contDiffAt_u p.1 hp1 p.2)
        (hv_sol.contDiffAt_c p.1 hp1 p.2)).contDiffWithinAt
    · exact (contDiffAt_riemannS (hv_sol.contDiffAt_u p.1 hp1 p.2)
        (hv_sol.contDiffAt_c p.1 hp1 p.2)).contDiffWithinAt
  have hw_v_classical : DiagonalHyperbolic.IsClassicalDiagSolOn
      (waveStateDomain δ_c) (waveDiagLam c 1) (waveDiagG c lam 1)
      (waveInitData c φ ε) 0 T' w_v := by
    rw [DiagonalHyperbolic.isClassicalDiagSolOn_iff]
    refine ⟨hT'.le, hw_v_cd, fun t ht x ↦ hv_dom t ht x, fun x ↦ ?_, fun t ht x i ↦ ?_⟩
    · ext i
      fin_cases i
      · exact ((hasScaledInitData_iff c φ ε v).mp hv_init x).1
      · exact riemannR_zero_of_hasScaledInitData hv_init x
      · exact riemannS_zero_of_hasScaledInitData hv_init hε
          ((hφ.differentiable (by norm_num)).differentiableAt)
    · have hu2 := hv_sol.contDiffAt_u t ht x
      have hc1 := hv_sol.contDiffAt_c t ht x
      have hθ : |v t x| < 2 * δ_c := lt_trans (hv_dom t ht x) (by linarith)
      have hc_ne : c (v t x) ≠ 0 := by linarith [(hc_b (v t x) hθ).2.1]
      fin_cases i <;> dsimp only
      · refine ⟨dt v t x, dx v t x,
          (hasDerivAt_dt_of_contDiffAt (hu2.of_le (by norm_num))).hasDerivWithinAt,
          hasDerivAt_dx_of_contDiffAt (hu2.of_le (by norm_num)), ?_⟩
        change dt v t x + waveDiagLam c 1 t x ![v t x, riemannR c v t x, riemannS c v t x] 0 *
            dx v t x =
          waveDiagG c lam 1 t x ![v t x, riemannR c v t x, riemannS c v t x] 0
        rw [waveDiagLam_zero, waveDiagG_zero, zero_mul, add_zero, one_mul]
        change dt v t x = (riemannR c v t x + riemannS c v t x) / 2
        exact dt_eq_half_add_riemann c v t x
      · refine ⟨dt (riemannR c v) t x, dx (riemannR c v) t x,
          (hasDerivAt_dt_of_contDiffAt (contDiffAt_riemannR hu2 hc1)).hasDerivWithinAt,
          hasDerivAt_dx_of_contDiffAt (contDiffAt_riemannR hu2 hc1), ?_⟩
        simpa [w_v, waveDiagLam_one, waveDiagG_one, sub_eq_add_neg] using
          firstOrder_R_expanded hv_sol ht hc_ne
      · refine ⟨dt (riemannS c v) t x, dx (riemannS c v) t x,
          (hasDerivAt_dt_of_contDiffAt (contDiffAt_riemannS hu2 hc1)).hasDerivWithinAt,
          hasDerivAt_dx_of_contDiffAt (contDiffAt_riemannS hu2 hc1), ?_⟩
        simpa [w_v, waveDiagLam_two, waveDiagG_two] using
          firstOrder_S_expanded hv_sol ht hc_ne
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := hv_supp
  let M : ℝ := M₀ + 1
  have hvan : ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| →
      w_v t x = 0 ∧
      derivWithin (fun τ ↦ w_v τ x) (Icc 0 T') t = 0 ∧
      deriv (fun y ↦ w_v t y) x = 0 := by
    intro t ht x hx
    have hx_gt : M₀ < |x| := by linarith
    have hv0 : v t x = 0 := hM₀ t ht x hx_gt.le
    have hdt0 : dt v t x = 0 := dt_eq_zero_of_abs_ge hM₀ hT' ht hx_gt.le
      ((hasDerivAt_dt_of_contDiffAt
        ((hv_sol.contDiffAt_u t ht x).of_le (by norm_num))).differentiableAt)
    have hdx0 : dx v t x = 0 := dx_eq_zero_of_abs_gt hM₀ ht hx_gt
    have hw_zero : w_v t x = 0 := by
      ext i; fin_cases i
      · exact hv0
      · change riemannR c v t x = 0; rw [riemannR_apply, hdt0, hdx0]; ring
      · change riemannS c v t x = 0; rw [riemannS_apply, hdt0, hdx0]; ring
    have hw_time0 : ∀ τ ∈ Icc 0 T', w_v τ x = 0 := by
      intro τ hτ
      have hvτ : v τ x = 0 := hM₀ τ hτ x hx_gt.le
      have hdtτ : dt v τ x = 0 := dt_eq_zero_of_abs_ge hM₀ hT' hτ hx_gt.le
        (hasDerivAt_dt_of_contDiffAt
          ((hv_sol.contDiffAt_u τ hτ x).of_le (by norm_num))).differentiableAt
      have hdxτ : dx v τ x = 0 := dx_eq_zero_of_abs_gt hM₀ hτ hx_gt
      ext i; fin_cases i
      · exact hvτ
      · change riemannR c v τ x = 0; rw [riemannR_apply, hdtτ, hdxτ]; ring
      · change riemannS c v τ x = 0; rw [riemannS_apply, hdtτ, hdxτ]; ring
    have hdt_w : derivWithin (fun τ ↦ w_v τ x) (Icc 0 T') t = 0 := by
      rw [derivWithin_congr (fun τ hτ ↦ hw_time0 τ hτ) (hw_time0 t ht)]
      exact congrFun (derivWithin_const (Icc 0 T') (0 : Fin 3 → ℝ)) t
    have hdx_w : deriv (fun y ↦ w_v t y) x = 0 := by
      have hev : (fun y ↦ w_v t y) =ᶠ[𝓝 x] fun _ ↦ (0 : Fin 3 → ℝ) := by
        refine Filter.Eventually.mono
          ((isOpen_lt continuous_const continuous_abs).mem_nhds hx_gt) fun y hy ↦ ?_
        have hvy : v t y = 0 := hM₀ t ht y hy.le
        have hdty : dt v t y = 0 := dt_eq_zero_of_abs_ge hM₀ hT' ht hy.le
          (hasDerivAt_dt_of_contDiffAt
            ((hv_sol.contDiffAt_u t ht y).of_le (by norm_num))).differentiableAt
        have hdxy : dx v t y = 0 := dx_eq_zero_of_abs_gt hM₀ ht hy
        ext i; fin_cases i
        · exact hvy
        · change riemannR c v t y = 0; rw [riemannR_apply, hdty, hdxy]; ring
        · change riemannS c v t y = 0; rw [riemannS_apply, hdty, hdxy]; ring
      exact hev.deriv_eq.trans (deriv_const x (0 : Fin 3 → ℝ))
    exact ⟨hw_zero, hdt_w, hdx_w⟩
  let R_rect : Set (ℝ × ℝ) := Icc 0 T' ×ˢ Icc (-M) M
  have hR_comp : IsCompact R_rect := isCompact_Icc.prod isCompact_Icc
  have hR_sub : R_rect ⊆ DiagonalHyperbolic.spaceTimeSlab 0 T' := by
    rw [DiagonalHyperbolic.spaceTimeSlab_def]; exact prod_mono_right (subset_univ _)
  have hud : UniqueDiffOn ℝ (DiagonalHyperbolic.spaceTimeSlab 0 T') := by
    rw [DiagonalHyperbolic.spaceTimeSlab_def]; exact (uniqueDiffOn_Icc hT').prod uniqueDiffOn_univ
  have hfd_cont := hw_v_cd.continuousOn_fderivWithin hud le_rfl
  have hbd_slab : DiagonalHyperbolic.IsBoundedC1Slab w_v 0 T' := by
    rw [DiagonalHyperbolic.isBoundedC1Slab_iff]
    have hEx_val : ∀ i : Fin 3, ∃ B_i : ℝ, ∀ t ∈ Icc 0 T', ∀ x : ℝ, |w_v t x i| ≤ B_i := by
      intro i
      obtain ⟨B, hB⟩ := (hR_comp.image_of_continuousOn
        (((continuousOn_pi.mp hw_v_cd.continuousOn) i).mono hR_sub).abs).isBounded.subset_closedBall
        (0 : ℝ)
      refine ⟨max B 0, fun t ht x ↦ ?_⟩
      by_cases hx : |x| ≤ M
      · have hm := hB (mem_image_of_mem (fun p : ℝ × ℝ ↦ |w_v p.1 p.2 i|)
          (⟨ht, abs_le.mp hx⟩ : (t, x) ∈ R_rect))
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hm
        exact hm.trans (le_max_left _ _)
      · rw [(hvan t ht x (le_of_not_ge hx)).1, Pi.zero_apply, abs_zero]
        exact le_max_right _ _
    have hEx_dt : ∀ i : Fin 3, ∃ B_i : ℝ, ∀ t ∈ Icc 0 T', ∀ x : ℝ,
        |derivWithin (fun τ ↦ w_v τ x i) (Icc 0 T') t| ≤ B_i := by
      intro i
      have hcont_t : ContinuousOn (fun p : ℝ × ℝ ↦
          fderivWithin ℝ (uncurry w_v) (DiagonalHyperbolic.spaceTimeSlab 0 T') p (1, 0) i)
          R_rect :=
        ((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
            hfd_cont)).mono hR_sub
      obtain ⟨B, hB⟩ := (hR_comp.image_of_continuousOn hcont_t.abs).isBounded.subset_closedBall
        (0 : ℝ)
      refine ⟨max B 0, fun t ht x ↦ ?_⟩
      by_cases hx : |x| ≤ M
      · have hfd_at := (hw_v_cd (t, x)
          (DiagonalHyperbolic.mem_spaceTimeSlab.mpr ht)).differentiableWithinAt (by norm_num)
          |>.hasFDerivWithinAt
        have hd_vec := hfd_at.comp_hasDerivWithinAt t
          ((hasDerivWithinAt_id t (Icc 0 T')).prodMk (hasDerivWithinAt_const t (Icc 0 T') x))
          fun τ hτ ↦ (DiagonalHyperbolic.mem_spaceTimeSlab (p := (τ, x))).mpr hτ
        have hdw := ((hasDerivWithinAt_pi.mp hd_vec) i).derivWithin ((uniqueDiffOn_Icc hT') t ht)
        change derivWithin (fun τ ↦ w_v τ x i) (Icc 0 T') t = _ at hdw
        have hm := hB (mem_image_of_mem (fun p : ℝ × ℝ ↦
          |fderivWithin ℝ (uncurry w_v) (DiagonalHyperbolic.spaceTimeSlab 0 T') p (1, 0) i|)
          (⟨ht, abs_le.mp hx⟩ : (t, x) ∈ R_rect))
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hm
        rw [hdw]
        exact hm.trans (le_max_left _ _)
      · have hdw0 := (hvan t ht x (le_of_not_ge hx)).2.1
        have hd_vec := ((hw_v_cd (t, x)
            (DiagonalHyperbolic.mem_spaceTimeSlab.mpr ht)).differentiableWithinAt
            (by norm_num)).hasFDerivWithinAt.comp_hasDerivWithinAt t
          ((hasDerivWithinAt_id t (Icc 0 T')).prodMk (hasDerivWithinAt_const t (Icc 0 T') x))
          fun τ hτ ↦ (DiagonalHyperbolic.mem_spaceTimeSlab (p := (τ, x))).mpr hτ
        have hd_time_mem : DifferentiableWithinAt ℝ (fun τ ↦ w_v τ x) (Icc 0 T') t :=
          hd_vec.differentiableWithinAt
        have hpi := ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
          hd_time_mem.hasDerivWithinAt).derivWithin ((uniqueDiffOn_Icc hT') t ht)
        change derivWithin (fun τ ↦ w_v τ x i) (Icc 0 T') t = _ at hpi
        rw [hpi, hdw0, map_zero]
        simp [abs_zero]
    have hEx_dx : ∀ i : Fin 3, ∃ B_i : ℝ, ∀ t ∈ Icc 0 T', ∀ x : ℝ,
        |deriv (fun y ↦ w_v t y i) x| ≤ B_i := by
      intro i
      have hcont_x : ContinuousOn (fun p : ℝ × ℝ ↦
          fderivWithin ℝ (uncurry w_v) (DiagonalHyperbolic.spaceTimeSlab 0 T') p (0, 1) i)
          R_rect :=
        ((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
            hfd_cont)).mono hR_sub
      obtain ⟨B, hB⟩ := (hR_comp.image_of_continuousOn hcont_x.abs).isBounded.subset_closedBall
        (0 : ℝ)
      refine ⟨max B 0, fun t ht x ↦ ?_⟩
      by_cases hx : |x| ≤ M
      · have hfd_at := (hw_v_cd (t, x)
          (DiagonalHyperbolic.mem_spaceTimeSlab.mpr ht)).differentiableWithinAt (by norm_num)
          |>.hasFDerivWithinAt
        have hd_vec := hfd_at.comp_hasDerivAt x
          ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
          (Filter.Eventually.of_forall fun y ↦
            (DiagonalHyperbolic.mem_spaceTimeSlab (p := (t, y))).mpr ht)
        have hdx := ((hasDerivAt_pi.mp hd_vec) i).deriv
        change deriv (fun y ↦ w_v t y i) x = _ at hdx
        have hm := hB (mem_image_of_mem (fun p : ℝ × ℝ ↦
          |fderivWithin ℝ (uncurry w_v) (DiagonalHyperbolic.spaceTimeSlab 0 T') p (0, 1) i|)
          (⟨ht, abs_le.mp hx⟩ : (t, x) ∈ R_rect))
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hm
        rw [hdx]
        exact hm.trans (le_max_left _ _)
      · have hdx0 := (hvan t ht x (le_of_not_ge hx)).2.2
        have hfd_at := (hw_v_cd (t, x)
          (DiagonalHyperbolic.mem_spaceTimeSlab.mpr ht)).differentiableWithinAt (by norm_num)
          |>.hasFDerivWithinAt
        have hd_space : DifferentiableAt ℝ (fun y ↦ w_v t y) x :=
          (hfd_at.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
            (Filter.Eventually.of_forall fun y ↦
              (DiagonalHyperbolic.mem_spaceTimeSlab (p := (t, y))).mpr ht)).differentiableAt
        have hpi := ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt x
          hd_space.hasDerivAt).deriv
        change deriv (fun y ↦ w_v t y i) x = _ at hpi
        rw [hpi, hdx0, map_zero]
        simp [abs_zero]
    choose B_val hB_val using hEx_val
    choose B_dt hB_dt using hEx_dt
    choose B_dx hB_dx using hEx_dx
    let M_b : ℝ := max (max (B_val 0) (max (B_val 1) (B_val 2)))
      (max (max (B_dt 0) (max (B_dt 1) (B_dt 2))) (max (B_dx 0) (max (B_dx 1) (B_dx 2))))
    refine ⟨hT'.le, hw_v_cd, M_b, le_trans (abs_nonneg _) (le_trans
      (hB_val 0 0 (left_mem_Icc.mpr hT'.le) 0) (le_trans (le_max_left _ _) (le_max_left _ _))),
      fun t ht x i ↦ ?_⟩
    fin_cases i
    · exact ⟨(hB_val 0 t ht x).trans (le_trans (le_max_left _ _) (le_max_left _ _)),
        (hB_dt 0 t ht x).trans (le_trans (le_max_left _ _)
          (le_trans (le_max_left _ _) (le_max_right _ _))),
        (hB_dx 0 t ht x).trans (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
    · exact ⟨(hB_val 1 t ht x).trans (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _))),
        (hB_dt 1 t ht x).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_left _ _) (le_max_right _ _)))),
        (hB_dx 1 t ht x).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))⟩
    · exact ⟨(hB_val 2 t ht x).trans (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _))),
        (hB_dt 2 t ht x).trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_left _ _) (le_max_right _ _)))),
        (hB_dx 2 t ht x).trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))⟩
  rw [DiagonalHyperbolic.isCompactlyEnclosedDiagSolOn_iff]
  exact ⟨hw_v_classical, hbd_slab, uncurry w_v '' R_rect,
    hR_comp.image_of_continuousOn (hw_v_cd.continuousOn.mono hR_sub), by
      rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
      exact hv_dom t ht x, fun t ht x ↦ by
      by_cases hx : |x| ≤ M
      · exact ⟨(t, x), ⟨ht, abs_le.mp hx⟩, rfl⟩
      · have hw_x0 := (hvan t ht x (le_of_not_ge hx)).1
        have hw_M0 := (hvan 0 (left_mem_Icc.mpr hT'.le) M (by rw [abs_of_pos (by positivity)])).1
        refine ⟨(0, M), ⟨left_mem_Icc.mpr hT'.le, ⟨by linarith [hM₀_pos], by linarith [hM₀_pos]⟩⟩,
          ?_⟩
        change w_v 0 M = w_v t x
        rw [hw_M0, hw_x0]⟩

/-- Any compactly supported `C^2` classical wave solution on `[0, T']` with `HasScaledInitData`
that remains inside `(-δ_c, δ_c)` lies strictly before `constructedWaveMaxLifespan` and coincides
identically with `constructedWaveSol` on `[0, T'] × ℝ`. -/
theorem constructedWaveSol_eq_of_isClassicalWaveSol {c φ : ℝ → ℝ}
    {c₀ δ_c lam M_φ ε T' : ℝ} {v : ℝ → ℝ → ℝ}
    (hc₀ : 0 < c₀) (hδ : 0 < δ_c)
    (hc_b : ∀ θ : ℝ, |θ| < 2 * δ_c → ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ ∧ c θ ≤ 2 * c₀)
    (hφ : ContDiff ℝ 2 φ) (_hφ_supp : HasCompactSupport φ)
    (_hφ_bound : ∀ y : ℝ, |φ y| ≤ M_φ) (hε : 0 < ε) (_hε_small : ε * M_φ < δ_c)
    (hT' : 0 < T') (hv_sol : IsClassicalWaveSol c lam (Icc 0 T') v)
    (hv_supp : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → v t x = 0)
    (hv_init : HasScaledInitData c φ ε v)
    (hv_dom : ∀ t ∈ Icc 0 T', ∀ x : ℝ, |v t x| < δ_c) :
    ENNReal.ofReal T' < constructedWaveMaxLifespan c lam φ ε δ_c ∧
    ∀ t ∈ Icc 0 T', ∀ x : ℝ, v t x = constructedWaveSol c lam φ ε δ_c t x := by
  have hc_b2 : ∀ θ : ℝ, |θ| < 2 * δ_c → ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ :=
    fun θ hθ ↦ ⟨(hc_b θ hθ).1, (hc_b θ hθ).2.1⟩
  have hloc_fwd :=
    hasLocallyUniformDiagC1Bounds_waveDiag (c := c) (lam := lam) (s := 1) hc₀ hδ hc_b2
  have hw_v_comp := isCompactlyEnclosedDiagSolOn_of_classical
    hc₀ hδ hc_b hφ hε hT' hv_sol hv_supp hv_init hv_dom
  have hlt := DiagonalHyperbolic.ofReal_sub_lt_diagMaxLifespan_of_sol
    (isOpen_waveStateDomain δ_c) hloc_fwd hw_v_comp
  rw [sub_zero] at hlt
  have heq := DiagonalHyperbolic.eq_diagMaxSol_of_isCompactlyEnclosedDiagSolOn
    (isOpen_waveStateDomain δ_c) hloc_fwd hw_v_comp
  refine ⟨hlt, fun t ht x ↦ ?_⟩
  have heq0 := congrArg (fun f ↦ f 0) (heq t ht x)
  rw [constructedWaveSol_of_nonneg c lam φ ε δ_c ht.1 x]
  exact heq0

/-- **Continuation / blow-up alternative for first-order derivatives**:
if `constructedWaveMaxLifespan < ⊤` and `|constructedWaveSol|` stays strictly below `δ_c` on
`[0, T^*)`, then `|u_t| + |u_x|` must be unbounded on `[0, T^*) × ℝ`. -/
theorem unbounded_grad_of_constructedWaveMaxLifespan_lt_top {c φ : ℝ → ℝ}
    {c₀ c₁ δ_c lam M_φ ε δ_K : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hδ : 0 < δ_c)
    (hc_b : ∀ θ : ℝ, |θ| < 2 * δ_c →
      ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ ∧ c θ ≤ 2 * c₀ ∧
      (1 / 2) * c₁ ≤ deriv c θ ∧ deriv c θ ≤ 2 * c₁)
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_bound : ∀ y : ℝ, |φ y| ≤ M_φ) (hε : 0 < ε) (hε_small : ε * M_φ < δ_c)
    (hfin : constructedWaveMaxLifespan c lam φ ε δ_c < ⊤)
    (hδK : δ_K < δ_c)
    (hstay : ∀ t ∈ Ico 0 (constructedWaveMaxLifespan c lam φ ε δ_c).toReal, ∀ x : ℝ,
      |constructedWaveSol c lam φ ε δ_c t x| ≤ δ_K) :
    ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 (constructedWaveMaxLifespan c lam φ ε δ_c).toReal, ∀ x : ℝ,
      |dt (constructedWaveSol c lam φ ε δ_c) t x| +
        |dx (constructedWaveSol c lam φ ε δ_c) t x| ≤ M := by
  have hc_b2 : ∀ θ : ℝ, |θ| < 2 * δ_c → ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ :=
    fun θ hθ ↦ ⟨(hc_b θ hθ).1, (hc_b θ hθ).2.1⟩
  have hloc_fwd :=
    hasLocallyUniformDiagC1Bounds_waveDiag (c := c) (lam := lam) (s := 1) hc₀ hδ hc_b2
  obtain ⟨hinit, _, _, _⟩ :=
    isAdmissibleDiagInit_waveInitData hc₀ hδ hc_b2 hφ hφ_supp hφ_bound hε hε_small
  obtain ⟨_, _, h_on_T'⟩ := constructedWaveSol_isClassical_and_compactSupport
    hc₀ hc₁ hδ hc_b hφ hφ_supp hφ_bound hε hε_small
  let Tstar : ℝ := (constructedWaveMaxLifespan c lam φ ε δ_c).toReal
  have hTstar_pos : 0 < Tstar := by
    have h := DiagonalHyperbolic.lt_add_toReal_diagMaxLifespan_of_lt_top
      (isOpen_waveStateDomain δ_c) hloc_fwd hinit hfin
    rw [zero_add] at h
    exact h
  let w_fwd := DiagonalHyperbolic.diagMaxSol
    (waveStateDomain δ_c) (waveDiagLam c 1) (waveDiagG c lam 1) (waveInitData c φ ε) 0
  let u_sol := constructedWaveSol c lam φ ε δ_c
  rintro ⟨M₀, hM₀⟩
  let M₁ : ℝ := max M₀ 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  let δ_K' : ℝ := max δ_K 0
  have hδK'_lt : δ_K' < δ_c := max_lt hδK hδ
  let M_RS : ℝ := (1 + 2 * c₀) * M₁
  let K_box : Set (Fin 3 → ℝ) := {z | |z 0| ≤ δ_K' ∧ |z 1| ≤ M_RS ∧ |z 2| ≤ M_RS}
  have hK_comp : IsCompact K_box := by
    have hsub : K_box ⊆ Set.pi univ (fun i : Fin 3 ↦
        if i = 0 then Icc (-δ_K') δ_K' else Icc (-M_RS) M_RS) := by
      intro z hz i _
      fin_cases i
      · exact abs_le.mp hz.1
      · exact abs_le.mp hz.2.1
      · exact abs_le.mp hz.2.2
    have hcl : IsClosed K_box :=
      (isClosed_le (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
        ((isClosed_le (continuous_abs.comp (continuous_apply 1)) continuous_const).inter
          (isClosed_le (continuous_abs.comp (continuous_apply 2)) continuous_const))
    exact (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc).of_isClosed_subset
      hcl hsub
  have hK_sub : K_box ⊆ waveStateDomain δ_c := fun z hz ↦ hz.1.trans_lt hδK'_lt
  have h_mem_life : ∀ t : ℝ, 0 ≤ t → t < Tstar →
      ENNReal.ofReal t < constructedWaveMaxLifespan c lam φ ε δ_c := by
    intro t _ ht
    have hlt : ENNReal.ofReal t < ENNReal.ofReal Tstar :=
      (ENNReal.ofReal_lt_ofReal_iff hTstar_pos).mpr ht
    rwa [ENNReal.ofReal_toReal hfin.ne] at hlt
  have hw_in_K : ∀ t ∈ Ico 0 Tstar, ∀ x : ℝ, w_fwd t x ∈ K_box := by
    intro t ht x
    let T' : ℝ := max ((t + Tstar) / 2) (Tstar / 2)
    have hT' : 0 < T' := lt_of_lt_of_le (half_pos hTstar_pos) (le_max_right _ _)
    have hT'_lt : T' < Tstar := max_lt (by linarith [ht.2]) (half_lt_self hTstar_pos)
    have ht_mem : t ∈ Icc 0 T' := ⟨ht.1, le_trans (by linarith [ht.2]) (le_max_left _ _)⟩
    obtain ⟨_, _, hm⟩ := h_on_T' T' hT' (h_mem_life T' hT'.le hT'_lt)
    obtain ⟨hu_eq, hR_eq, hS_eq, _, hc_lo, hc_hi⟩ := hm t ht_mem x
    have hgrad := (hM₀ t ht x).trans (le_max_left M₀ 0)
    have hc_abs : |c (u_sol t x)| ≤ 2 * c₀ := abs_le.mpr ⟨by linarith, hc_hi⟩
    have hR_b : |w_fwd t x 1| ≤ M_RS := by
      dsimp [w_fwd]; rw [← hR_eq, riemannR_apply]
      calc |dt u_sol t x + c (u_sol t x) * dx u_sol t x|
          ≤ |dt u_sol t x| + |c (u_sol t x)| * |dx u_sol t x| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ M₁ + 2 * c₀ * M₁ := add_le_add (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hgrad)
            (mul_le_mul hc_abs (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hgrad)
              (abs_nonneg _) (by positivity))
        _ = M_RS := by ring
    have hS_b : |w_fwd t x 2| ≤ M_RS := by
      dsimp [w_fwd]; rw [← hS_eq, riemannS_apply]
      calc |dt u_sol t x - c (u_sol t x) * dx u_sol t x|
          ≤ |dt u_sol t x| + |c (u_sol t x)| * |dx u_sol t x| :=
            (abs_sub _ _).trans_eq (by rw [abs_mul])
        _ ≤ M₁ + 2 * c₀ * M₁ := add_le_add (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hgrad)
            (mul_le_mul hc_abs (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hgrad)
              (abs_nonneg _) (by positivity))
        _ = M_RS := by ring
    exact ⟨(by dsimp [w_fwd]; rw [← hu_eq]; exact (hstay t ht x).trans (le_max_left _ _)),
      hR_b, hS_b⟩
  obtain ⟨Mlam, Llam_x, Llam_w, Mg, Lg_x, Lg_w, hb_Tstar⟩ :=
    (DiagonalHyperbolic.hasLocallyUniformDiagC1Bounds_iff.mp hloc_fwd)
      Tstar hTstar_pos.le K_box hK_comp hK_sub
  have hb_Tstar' := DiagonalHyperbolic.hasUniformDiagC1Bounds_iff.mp hb_Tstar
  obtain ⟨B_init, hB_init, hB_init_b⟩ :=
    (DiagonalHyperbolic.isAdmissibleDiagInit_iff.mp hinit).2.2
  let K_lam : ℝ := 2 * c₁ * M₁
  have hK_lam_nn : 0 ≤ K_lam := by positivity
  have hLg_nn : 0 ≤ Lg_w := hb_Tstar'.1.2.2.2.2.2.2
  let L : ℝ := K_lam + Lg_w + 1
  have hL_gt : K_lam < L := by dsimp [L]; linarith
  have hL_sub_pos : 0 < L - K_lam := by dsimp [L]; linarith
  have h_deriv_bound_on_Icc : ∀ T' : ℝ, 0 < T' → T' < Tstar →
      ∀ t ∈ Icc 0 T', ∀ x : ℝ, ∀ i : Fin 3,
        |deriv (fun y ↦ w_fwd t y i) x| ≤ (Lg_w + 1) * B_init * Real.exp (L * Tstar) := by
    intro T' hT' hT'_lt
    have hw_sol : DiagonalHyperbolic.IsCompactlyEnclosedDiagSolOn
        (waveStateDomain δ_c) (waveDiagLam c 1) (waveDiagG c lam 1)
        (waveInitData c φ ε) 0 T' w_fwd := by
      refine DiagonalHyperbolic.isCompactlyEnclosedDiagSolOn_diagMaxSol (isOpen_waveStateDomain δ_c)
        hloc_fwd hT'.le ?_
      rw [sub_zero]
      exact h_mem_life T' hT'.le hT'_lt
    have hb_T' := hb_Tstar.mono_slab hT'.le (Icc_subset_Icc_right hT'_lt.le)
    have hb_T'' := DiagonalHyperbolic.hasUniformDiagC1Bounds_iff.mp hb_T'
    have hw_mem_T' : ∀ t ∈ Icc 0 T', ∀ x : ℝ, w_fwd t x ∈ K_box :=
      fun t ht x ↦ hw_in_K t ⟨ht.1, ht.2.trans_lt hT'_lt⟩ x
    obtain ⟨B_T', hB_T', hB_T'b⟩ := hw_sol.isBoundedC1Slab.exists_bound
    obtain ⟨hsol_T', _, hmatch_T'⟩ := h_on_T' T' hT' (h_mem_life T' hT'.le hT'_lt)
    let S_set : Set ℝ :=
      {r : ℝ | ∃ p : Icc 0 T' × ℝ × Fin 3,
        r = Real.exp (-L * p.1.1) * |deriv (fun y ↦ w_fwd p.1.1 y p.2.2) p.2.1|}
    have hS_ne : S_set.Nonempty :=
      ⟨Real.exp (-L * 0) * |deriv (fun y ↦ w_fwd 0 y 0) 0|,
        ⟨⟨⟨0, left_mem_Icc.mpr hT'.le⟩, 0, 0⟩, rfl⟩⟩
    have hS_bdd : BddAbove S_set := by
      refine ⟨B_T', ?_⟩
      rintro r ⟨⟨⟨τ, hτ⟩, y, j⟩, rfl⟩
      have hexp1 : Real.exp (-L * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hτ.1, hL_gt, hK_lam_nn])
      calc Real.exp (-L * τ) * |deriv (fun z ↦ w_fwd τ z j) y|
          ≤ 1 * B_T' := mul_le_mul hexp1 (hB_T'b τ hτ y j).2.2 (abs_nonneg _) zero_le_one
        _ = B_T' := one_mul _
    let M_sup : ℝ := sSup S_set
    have hM_sup_nn : 0 ≤ M_sup :=
      le_trans (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
        (le_csSup hS_bdd ⟨⟨⟨0, left_mem_Icc.mpr hT'.le⟩, 0, 0⟩, rfl⟩)
    have hM_sup_bound : ∀ τ ∈ Icc 0 T', ∀ y : ℝ, ∀ j : Fin 3,
        |deriv (fun z ↦ w_fwd τ z j) y| ≤ Real.exp (L * τ) * M_sup := by
      intro τ hτ y j
      have hle := le_csSup hS_bdd ⟨⟨⟨τ, hτ⟩, y, j⟩, rfl⟩
      have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (L * τ)).le
      rwa [← mul_assoc, ← Real.exp_add, show L * τ + -L * τ = 0 by ring,
        Real.exp_zero, one_mul] at this
    have hlam_deriv_eq : ∀ τ ∈ Icc 0 T', ∀ y : ℝ, ∀ i : Fin 3,
        deriv (fun z ↦ waveDiagLam c 1 τ z (w_fwd τ z) i) y =
          fderiv ℝ (fun z ↦ waveDiagLam c 1 τ y z i) (w_fwd τ y)
            (fun j ↦ deriv (fun z ↦ w_fwd τ z j) y) := by
      intro τ hτ y i
      have hw_diff : HasDerivAt (fun z ↦ w_fwd τ z) (fun j ↦ deriv (fun z ↦ w_fwd τ z j) y) y :=
        Iff.mpr hasDerivAt_pi fun j ↦ hw_sol.isClassicalDiagSolOn.hasDerivAt_space hτ y j
      have hd := hb_T'.hasDerivAt_lam_comp (isOpen_waveStateDomain δ_c) hτ
        (hK_sub (hw_mem_T' τ hτ y)) hw_diff i
      have hx0 : deriv (fun z ↦ waveDiagLam c 1 τ z (w_fwd τ y) i) y = 0 := deriv_const y _
      rw [hd.deriv, hx0, zero_add]
    have hg_deriv_eq : ∀ τ ∈ Icc 0 T', ∀ y : ℝ, ∀ i : Fin 3,
        deriv (fun z ↦ waveDiagG c lam 1 τ z (w_fwd τ z) i) y =
          fderiv ℝ (fun z ↦ waveDiagG c lam 1 τ y z i) (w_fwd τ y)
            (fun j ↦ deriv (fun z ↦ w_fwd τ z j) y) := by
      intro τ hτ y i
      have hw_diff : HasDerivAt (fun z ↦ w_fwd τ z) (fun j ↦ deriv (fun z ↦ w_fwd τ z j) y) y :=
        Iff.mpr hasDerivAt_pi fun j ↦ hw_sol.isClassicalDiagSolOn.hasDerivAt_space hτ y j
      have hd := hb_T'.hasDerivAt_g_comp (isOpen_waveStateDomain δ_c) hτ
        (hK_sub (hw_mem_T' τ hτ y)) hw_diff i
      have hx0 : deriv (fun z ↦ waveDiagG c lam 1 τ z (w_fwd τ y) i) y = 0 := deriv_const y _
      rw [hd.deriv, hx0, zero_add]
    have hlam_bound_Klam : ∀ τ ∈ Icc 0 T', ∀ y : ℝ, ∀ i : Fin 3,
        |deriv (fun z ↦ waveDiagLam c 1 τ z (w_fwd τ z) i) y| ≤ K_lam := by
      intro τ hτ y i
      have hτ_star : τ ∈ Ico 0 Tstar := ⟨hτ.1, hτ.2.trans_lt hT'_lt⟩
      have hθ : |w_fwd τ y 0| < 2 * δ_c := lt_trans (hK_sub (hw_mem_T' τ hτ y)) (by linarith)
      have hc'_le : |deriv c (w_fwd τ y 0)| ≤ 2 * c₁ :=
        abs_le.mpr ⟨by linarith [(hc_b _ hθ).2.2.2.1], (hc_b _ hθ).2.2.2.2⟩
      have hu_eq : (fun z ↦ w_fwd τ z 0) = fun z ↦ u_sol τ z := by
        ext z; exact (hmatch_T' τ hτ z).1.symm
      have hdx_le : |dx u_sol τ y| ≤ M₁ :=
        (le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hM₀ τ hτ_star y)).trans (le_max_left _ _)
      have hd_u : HasDerivAt (fun z ↦ w_fwd τ z 0) (dx u_sol τ y) y := by
        rw [hu_eq]
        exact hasDerivAt_dx_of_contDiffAt ((hsol_T'.contDiffAt_u τ hτ y).of_le (by norm_num))
      have hd_c : HasDerivAt (fun z ↦ c (w_fwd τ z 0))
          (deriv c (w_fwd τ y 0) * dx u_sol τ y) y :=
        ((hc_b _ hθ).1.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasDerivAt.comp
          y hd_u
      fin_cases i
      · have h0 : (fun z ↦ waveDiagLam c 1 τ z (w_fwd τ z) 0) = fun _ ↦ (0 : ℝ) := by
          ext z; exact waveDiagLam_zero c 1 τ z (w_fwd τ z)
        change |deriv (fun z ↦ waveDiagLam c 1 τ z (w_fwd τ z) 0) y| ≤ K_lam
        rw [h0, deriv_const', abs_zero]; positivity
      · have h1 : (fun z ↦ waveDiagLam c 1 τ z (w_fwd τ z) 1) = fun z ↦ -(c (w_fwd τ z 0)) := by
          ext z; simp [waveDiagLam_one]
        have hd_neg : HasDerivAt (fun z ↦ -(c (w_fwd τ z 0)))
            (-(deriv c (w_fwd τ y 0) * dx u_sol τ y)) y := hd_c.neg
        change |deriv (fun z ↦ waveDiagLam c 1 τ z (w_fwd τ z) 1) y| ≤ K_lam
        rw [h1, hd_neg.deriv, abs_neg, abs_mul]
        exact mul_le_mul hc'_le hdx_le (abs_nonneg _) (by positivity)
      · have h2 : (fun z ↦ waveDiagLam c 1 τ z (w_fwd τ z) 2) = fun z ↦ c (w_fwd τ z 0) := by
          ext z; simp [waveDiagLam_two]
        change |deriv (fun z ↦ waveDiagLam c 1 τ z (w_fwd τ z) 2) y| ≤ K_lam
        rw [h2, hd_c.deriv, abs_mul]
        exact mul_le_mul hc'_le hdx_le (abs_nonneg _) (by positivity)
    have hg_bound_grad : ∀ τ ∈ Icc 0 T', ∀ y : ℝ, ∀ i : Fin 3,
        |deriv (fun z ↦ waveDiagG c lam 1 τ z (w_fwd τ z) i) y| ≤
          Lg_w * Real.exp (L * τ) * M_sup := by
      intro τ hτ y i
      rw [hg_deriv_eq τ hτ y i]
      have hnorm_fd := (hb_T''.2.2.2.2.2 τ hτ y (w_fwd τ y) (hw_mem_T' τ hτ y) i).2.2.2.2.2
      have hnorm_dx : ‖fun j : Fin 3 ↦ deriv (fun z ↦ w_fwd τ z j) y‖ ≤
          Real.exp (L * τ) * M_sup := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le hM_sup_nn)]
        intro j
        simpa [Real.norm_eq_abs] using hM_sup_bound τ hτ y j
      calc |fderiv ℝ (fun z ↦ waveDiagG c lam 1 τ y z i) (w_fwd τ y)
              (fun j ↦ deriv (fun z ↦ w_fwd τ z j) y)|
          = ‖fderiv ℝ (fun z ↦ waveDiagG c lam 1 τ y z i) (w_fwd τ y)
              (fun j ↦ deriv (fun z ↦ w_fwd τ z j) y)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fun z ↦ waveDiagG c lam 1 τ y z i) (w_fwd τ y)‖ *
              ‖fun j : Fin 3 ↦ deriv (fun z ↦ w_fwd τ z j) y‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ Lg_w * (Real.exp (L * τ) * M_sup) :=
            mul_le_mul hnorm_fd hnorm_dx (norm_nonneg _) hLg_nn
        _ = Lg_w * Real.exp (L * τ) * M_sup := by ring
    have hw_dx_slab_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fun j : Fin 3 ↦
        deriv (fun z ↦ w_fwd p.1 z j) p.2) (DiagonalHyperbolic.spaceTimeSlab 0 T') := by
      have hud : UniqueDiffOn ℝ (DiagonalHyperbolic.spaceTimeSlab 0 T') := by
        rw [DiagonalHyperbolic.spaceTimeSlab_def]
        exact (uniqueDiffOn_Icc hT').prod uniqueDiffOn_univ
      have hfd := hw_sol.isClassicalDiagSolOn.contDiffOn.continuousOn_fderivWithin hud le_rfl
      rw [continuousOn_pi]
      intro j
      have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦
          fderivWithin ℝ (uncurry w_fwd) (DiagonalHyperbolic.spaceTimeSlab 0 T') p (0, 1) j)
          (DiagonalHyperbolic.spaceTimeSlab 0 T') :=
        (ContinuousLinearMap.proj (R := ℝ) j).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
            hfd)
      refine hcomp.congr fun p hp ↦ ?_
      have hfd_at := (hw_sol.isClassicalDiagSolOn.contDiffOn (p.1, p.2) hp).differentiableWithinAt
        (by norm_num) |>.hasFDerivWithinAt
      have hp1 := DiagonalHyperbolic.mem_spaceTimeSlab.mp hp
      have hd_vec := hfd_at.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
        (Filter.Eventually.of_forall fun y ↦
          (DiagonalHyperbolic.mem_spaceTimeSlab (p := (p.1, y))).mpr hp1)
      exact ((hasDerivAt_pi.mp hd_vec) j).deriv
    have hM_sup_le : M_sup ≤ B_init + (Lg_w / (Lg_w + 1)) * M_sup := by
      refine csSup_le hS_ne ?_
      rintro r ⟨⟨⟨t, ht⟩, x, i⟩, rfl⟩
      let γ : ℝ → ℝ := DiagonalHyperbolic.diagCharFlow (waveDiagLam c 1) w_fwd i 0 T' t x
      have hlam_cont_slab : ContinuousOn (uncurry fun σ y ↦ waveDiagLam c 1 σ y (w_fwd σ y) i)
          (DiagonalHyperbolic.spaceTimeSlab 0 T') := by
        have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2, w_fwd p.1 p.2))
            (DiagonalHyperbolic.spaceTimeSlab 0 T') :=
          continuousOn_fst.prodMk
            (continuousOn_snd.prodMk hw_sol.isClassicalDiagSolOn.contDiffOn.continuousOn)
        exact ((continuous_apply i).continuousOn.comp hb_T''.2.1 (mapsTo_univ _ _)).comp hcomp
          fun p hp ↦ ⟨DiagonalHyperbolic.mem_spaceTimeSlab.mp hp, mem_univ _,
            hK_sub (hw_mem_T' p.1 (DiagonalHyperbolic.mem_spaceTimeSlab.mp hp) p.2)⟩
      have hlam_lip_slab : ∀ σ ∈ Icc 0 T', ∀ y₁ y₂ : ℝ,
          ‖waveDiagLam c 1 σ y₁ (w_fwd σ y₁) i - waveDiagLam c 1 σ y₂ (w_fwd σ y₂) i‖ ≤
            K_lam * ‖y₁ - y₂‖ := by
        intro σ hσ y₁ y₂
        have hdiff : ∀ z : ℝ, HasDerivAt (fun y ↦ waveDiagLam c 1 σ y (w_fwd σ y) i)
            (deriv (fun y ↦ waveDiagLam c 1 σ y (w_fwd σ y) i) z) z := by
          intro z
          have hw_d : HasDerivAt (fun y ↦ w_fwd σ y)
              (fun j ↦ deriv (fun y ↦ w_fwd σ y j) z) z :=
            Iff.mpr hasDerivAt_pi fun j ↦ hw_sol.isClassicalDiagSolOn.hasDerivAt_space hσ z j
          have hd := hb_T'.hasDerivAt_lam_comp (isOpen_waveStateDomain δ_c) hσ
            (hK_sub (hw_mem_T' σ hσ z)) hw_d i
          rwa [← hd.deriv] at hd
        exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun z _ ↦ (hdiff z).hasDerivWithinAt)
          (fun z _ ↦ by simpa [Real.norm_eq_abs] using hlam_bound_Klam σ hσ z i)
          convex_univ (mem_univ y₂) (mem_univ y₁)
      have hγ_cont : ContinuousOn γ (Icc 0 T') := by
        have hEq : γ = ODE.nonautFlow (fun σ z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) 0 T' t x :=
          funext fun _ ↦ DiagonalHyperbolic.diagCharFlow_def _ _ _ _ _ _ _ _
        rw [DiagonalHyperbolic.spaceTimeSlab_def] at hlam_cont_slab
        rw [hEq]
        exact ODE.continuousOn_nonautFlow ht hlam_cont_slab hlam_lip_slab x
      have hmap_w : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2, w_fwd p.1 p.2))
          (DiagonalHyperbolic.spaceTimeSlab 0 T') :=
        continuousOn_fst.prodMk
          (continuousOn_snd.prodMk hw_sol.isClassicalDiagSolOn.contDiffOn.continuousOn)
      have hfd_lam_cont : ContinuousOn (fun p : ℝ × ℝ ↦
          deriv (fun z ↦ waveDiagLam c 1 p.1 z (w_fwd p.1 z) i) p.2)
          (DiagonalHyperbolic.spaceTimeSlab 0 T') := by
        have hf1 : ContinuousOn (fun p : ℝ × ℝ ↦
            fderiv ℝ (fun z ↦ waveDiagLam c 1 p.1 p.2 z i) (w_fwd p.1 p.2))
            (DiagonalHyperbolic.spaceTimeSlab 0 T') :=
          (hb_T''.2.2.2.2.1 i).2.1.comp hmap_w fun p hp ↦
            ⟨DiagonalHyperbolic.mem_spaceTimeSlab.mp hp, mem_univ _,
              hK_sub (hw_mem_T' p.1 (DiagonalHyperbolic.mem_spaceTimeSlab.mp hp) p.2)⟩
        exact (hf1.clm_apply hw_dx_slab_cont).congr fun p hp ↦
          hlam_deriv_eq p.1 (DiagonalHyperbolic.mem_spaceTimeSlab.mp hp) p.2 i
      have hfd_g_cont : ContinuousOn (fun p : ℝ × ℝ ↦
          deriv (fun z ↦ waveDiagG c lam 1 p.1 z (w_fwd p.1 z) i) p.2)
          (DiagonalHyperbolic.spaceTimeSlab 0 T') := by
        have hf1 : ContinuousOn (fun p : ℝ × ℝ ↦
            fderiv ℝ (fun z ↦ waveDiagG c lam 1 p.1 p.2 z i) (w_fwd p.1 p.2))
            (DiagonalHyperbolic.spaceTimeSlab 0 T') :=
          (hb_T''.2.2.2.2.1 i).2.2.2.comp hmap_w fun p hp ↦
            ⟨DiagonalHyperbolic.mem_spaceTimeSlab.mp hp, mem_univ _,
              hK_sub (hw_mem_T' p.1 (DiagonalHyperbolic.mem_spaceTimeSlab.mp hp) p.2)⟩
        exact (hf1.clm_apply hw_dx_slab_cont).congr fun p hp ↦
          hg_deriv_eq p.1 (DiagonalHyperbolic.mem_spaceTimeSlab.mp hp) p.2 i
      have hlam_γ_cont : ContinuousOn (fun σ ↦
          deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)) (Icc 0 T') :=
        hfd_lam_cont.comp (continuousOn_id.prodMk hγ_cont)
          fun σ hσ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hσ
      have hg_γ_cont : ContinuousOn (fun σ ↦
          deriv (fun z ↦ waveDiagG c lam 1 σ z (w_fwd σ z) i) (γ σ)) (Icc 0 T') :=
        hfd_g_cont.comp (continuousOn_id.prodMk hγ_cont)
          fun σ hσ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hσ
      have hlam_int_0t : IntervalIntegrable
          (fun σ ↦ deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)) volume 0 t :=
        (hlam_γ_cont.intervalIntegrable_of_Icc hT'.le).mono_set
          (by rw [uIcc_of_le hT'.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
      have hlam_exp_bd : ∀ τ ∈ Icc 0 t,
          Real.exp (∫ σ in t..τ,
            deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)) ≤
            Real.exp (K_lam * (t - τ)) := by
        intro τ hτ
        rw [Real.exp_le_exp]
        have hint_τt : IntervalIntegrable
            (fun σ ↦ deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)) volume τ t :=
          hlam_int_0t.mono_set
            (by rw [uIcc_of_le hτ.2, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hτ.1)
        calc ∫ σ in t..τ, deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)
            = -(∫ σ in τ..t, deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)) :=
              intervalIntegral.integral_symm _ _
          _ ≤ |∫ σ in τ..t, deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)| :=
              neg_le_abs _
          _ ≤ ∫ σ in τ..t, |deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)| :=
              intervalIntegral.abs_integral_le_integral_abs hτ.2
          _ ≤ ∫ _ in τ..t, K_lam := by
              refine intervalIntegral.integral_mono_on hτ.2 hint_τt.abs intervalIntegrable_const
                fun σ hσ ↦ ?_
              exact hlam_bound_Klam σ ⟨hτ.1.trans hσ.1, hσ.2.trans ht.2⟩ (γ σ) i
          _ = K_lam * (t - τ) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hduh :=
        PaperLib.DiagonalHyperbolic.IsCompactlyEnclosedDiagSolOn.deriv_space_eq_charIntegral
          hw_sol (isOpen_waveStateDomain δ_c) hK_sub hw_mem_T' hb_T' ht x i
      change deriv (fun y ↦ w_fwd t y i) x =
        deriv (fun y ↦ waveInitData c φ ε y i) (γ 0) *
          Real.exp (∫ σ in t..0, deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)) +
        ∫ τ in (0 : ℝ)..t, deriv (fun z ↦ waveDiagG c lam 1 τ z (w_fwd τ z) i) (γ τ) *
          Real.exp (∫ σ in t..τ, deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)) at hduh
      have h_integrand_le : ∀ τ ∈ Icc 0 t,
          |deriv (fun z ↦ waveDiagG c lam 1 τ z (w_fwd τ z) i) (γ τ) *
            Real.exp (∫ σ in t..τ, deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ))| ≤
          Lg_w * M_sup * Real.exp (L * τ + K_lam * (t - τ)) := by
        intro τ hτ
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc |deriv (fun z ↦ waveDiagG c lam 1 τ z (w_fwd τ z) i) (γ τ)| *
              Real.exp (∫ σ in t..τ, deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ))
            ≤ (Lg_w * Real.exp (L * τ) * M_sup) * Real.exp (K_lam * (t - τ)) :=
              mul_le_mul (hg_bound_grad τ ⟨hτ.1, hτ.2.trans ht.2⟩ (γ τ) i) (hlam_exp_bd τ hτ)
                (Real.exp_pos _).le (by positivity)
          _ = Lg_w * M_sup * Real.exp (L * τ + K_lam * (t - τ)) := by
              rw [Real.exp_add]; ring
      have h_int_exp_cont : ContinuousOn
          (fun τ ↦ Real.exp
            (∫ σ in t..τ, deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)))
          (Icc 0 t) := by
        have h_antideriv : ContinuousOn
            (fun τ ↦ ∫ σ in (0 : ℝ)..τ, deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ))
            (Icc 0 t) := by
          have h_int_on : IntegrableOn
              (fun σ ↦ deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)) (Icc 0 t) :=
            (hlam_γ_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
          rw [← uIcc_of_le ht.1] at h_int_on ⊢
          exact intervalIntegral.continuousOn_primitive_interval h_int_on
        have h_eq : ∀ τ ∈ Icc 0 t,
            ∫ σ in t..τ, deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ) =
            (∫ σ in (0 : ℝ)..τ, deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)) -
            (∫ σ in (0 : ℝ)..t, deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)) := by
          intro τ hτ
          have h1 := hlam_int_0t.mono_set
            (by rw [uIcc_of_le hτ.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hτ.2)
          have h2 := hlam_int_0t.mono_set
            (by rw [uIcc_of_le hτ.2, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hτ.1)
          have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
          rw [intervalIntegral.integral_symm τ t]
          linarith
        exact (h_antideriv.sub (continuousOn_const (c := ∫ σ in (0 : ℝ)..t,
          deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)))).rexp.congr
          fun τ hτ ↦ congrArg Real.exp (h_eq τ hτ)
      have h_rhs_int : IntervalIntegrable
          (fun τ ↦ deriv (fun z ↦ waveDiagG c lam 1 τ z (w_fwd τ z) i) (γ τ) *
            Real.exp (∫ σ in t..τ, deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ)))
          volume 0 t :=
        ((hg_γ_cont.mono (Icc_subset_Icc_right ht.2)).mul
          h_int_exp_cont).intervalIntegrable_of_Icc ht.1
      have h_exp_model_int : IntervalIntegrable
          (fun τ ↦ Lg_w * M_sup * Real.exp (L * τ + K_lam * (t - τ))) volume 0 t :=
        ((continuous_const.mul ((continuous_const.mul continuous_id).add
          (continuous_const.mul (continuous_const.sub continuous_id))).rexp).continuousOn
          ).intervalIntegrable_of_Icc ht.1
      have h_norm_duh : |deriv (fun y ↦ w_fwd t y i) x| ≤
          B_init * Real.exp (K_lam * t) +
          ∫ τ in (0 : ℝ)..t, Lg_w * M_sup * Real.exp (L * τ + K_lam * (t - τ)) := by
        rw [hduh]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (hB_init_b (γ 0) i)
            (by simpa only [sub_zero] using hlam_exp_bd 0 (left_mem_Icc.mpr ht.1))
            (Real.exp_pos _).le hB_init
        · calc |∫ τ in (0 : ℝ)..t,
                  deriv (fun z ↦ waveDiagG c lam 1 τ z (w_fwd τ z) i) (γ τ) *
                  Real.exp (∫ σ in t..τ, deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ))|
              ≤ ∫ τ in (0 : ℝ)..t, |deriv (fun z ↦ waveDiagG c lam 1 τ z (w_fwd τ z) i) (γ τ) *
                  Real.exp (∫ σ in t..τ,
                    deriv (fun z ↦ waveDiagLam c 1 σ z (w_fwd σ z) i) (γ σ))| :=
                intervalIntegral.abs_integral_le_integral_abs ht.1
            _ ≤ ∫ τ in (0 : ℝ)..t, Lg_w * M_sup * Real.exp (L * τ + K_lam * (t - τ)) :=
                intervalIntegral.integral_mono_on ht.1 h_rhs_int.abs h_exp_model_int h_integrand_le
      have h_exp_eval : Real.exp (-L * t) *
          (∫ τ in (0 : ℝ)..t, Lg_w * M_sup * Real.exp (L * τ + K_lam * (t - τ))) ≤
          (Lg_w / (Lg_w + 1)) * M_sup := by
        rw [← intervalIntegral.integral_const_mul]
        have h_rw : (fun τ ↦ Real.exp (-L * t) *
              (Lg_w * M_sup * Real.exp (L * τ + K_lam * (t - τ)))) =
            fun τ ↦ Lg_w * M_sup * Real.exp ((L - K_lam) * (τ - t)) := by
          ext τ
          rw [← mul_assoc, mul_comm (Real.exp (-L * t)) (Lg_w * M_sup), mul_assoc, ← Real.exp_add]
          congr 2; ring
        rw [h_rw, intervalIntegral.integral_const_mul]
        have h_ftc : ∫ τ in (0 : ℝ)..t, Real.exp ((L - K_lam) * (τ - t)) =
            (1 - Real.exp ((L - K_lam) * (-t))) / (L - K_lam) := by
          have hderiv : ∀ τ ∈ [[0, t]], HasDerivAt
              (fun σ ↦ Real.exp ((L - K_lam) * (σ - t)) / (L - K_lam))
              (Real.exp ((L - K_lam) * (τ - t))) τ := by
            intro τ _
            have hd := ((hasDerivAt_id' τ).sub_const t).const_mul (L - K_lam) |>.exp.div_const
              (L - K_lam)
            refine hd.congr_deriv ?_
            rw [mul_one, mul_div_cancel_right₀ _ hL_sub_pos.ne']
          have hcont_exp : Continuous (fun σ ↦ Real.exp ((L - K_lam) * (σ - t))) :=
            ((continuous_id.sub continuous_const).const_mul _).rexp
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hcont_exp.intervalIntegrable 0 t)]
          simp [sub_self, Real.exp_zero]; ring
        rw [h_ftc]
        have h_int_le : (1 - Real.exp ((L - K_lam) * (-t))) / (L - K_lam) ≤ 1 / (Lg_w + 1) := by
          have h1 : 1 - Real.exp ((L - K_lam) * (-t)) ≤ 1 := by
            linarith [Real.exp_pos ((L - K_lam) * (-t))]
          have hsub_eq : L - K_lam = Lg_w + 1 := by dsimp [L]; ring
          calc (1 - Real.exp ((L - K_lam) * (-t))) / (L - K_lam)
              ≤ 1 / (L - K_lam) := div_le_div_of_nonneg_right h1 hL_sub_pos.le
            _ = 1 / (Lg_w + 1) := by rw [hsub_eq]
        calc (Lg_w * M_sup) * ((1 - Real.exp ((L - K_lam) * (-t))) / (L - K_lam))
            ≤ (Lg_w * M_sup) * (1 / (Lg_w + 1)) :=
              mul_le_mul_of_nonneg_left h_int_le (mul_nonneg hLg_nn hM_sup_nn)
          _ = (Lg_w / (Lg_w + 1)) * M_sup := by ring
      have h1_le : Real.exp (-L * t) * (B_init * Real.exp (K_lam * t)) ≤ B_init := by
        rw [mul_comm (Real.exp (-L * t)), mul_assoc, ← Real.exp_add]
        have hexp_le : Real.exp (K_lam * t + -L * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [ht.1, hL_gt])
        calc B_init * Real.exp (K_lam * t + -L * t) ≤ B_init * 1 :=
              mul_le_mul_of_nonneg_left hexp_le hB_init
          _ = B_init := mul_one _
      calc Real.exp (-L * t) * |deriv (fun y ↦ w_fwd t y i) x|
          ≤ Real.exp (-L * t) * (B_init * Real.exp (K_lam * t) +
              ∫ τ in (0 : ℝ)..t, Lg_w * M_sup * Real.exp (L * τ + K_lam * (t - τ))) :=
            mul_le_mul_of_nonneg_left h_norm_duh (Real.exp_pos _).le
        _ = Real.exp (-L * t) * (B_init * Real.exp (K_lam * t)) +
              Real.exp (-L * t) *
                (∫ τ in (0 : ℝ)..t, Lg_w * M_sup * Real.exp (L * τ + K_lam * (t - τ))) := by ring
        _ ≤ B_init + (Lg_w / (Lg_w + 1)) * M_sup := add_le_add h1_le h_exp_eval
    have hM_sup_final : M_sup ≤ (Lg_w + 1) * B_init := by
      have hpos : 0 < Lg_w + 1 := by positivity
      have h_mul : (1 / (Lg_w + 1)) * M_sup ≤ B_init := by
        have : M_sup * (1 - Lg_w / (Lg_w + 1)) ≤ B_init := by linarith
        have heq : 1 - Lg_w / (Lg_w + 1) = 1 / (Lg_w + 1) := by field_simp [hpos.ne']; ring
        linarith [show (1 / (Lg_w + 1)) * M_sup = M_sup * (1 - Lg_w / (Lg_w + 1)) by rw [heq]; ring]
      calc M_sup = (Lg_w + 1) * ((1 / (Lg_w + 1)) * M_sup) := by field_simp [hpos.ne']
        _ ≤ (Lg_w + 1) * B_init := mul_le_mul_of_nonneg_left h_mul hpos.le
    intro t ht x i
    have hexp_le : Real.exp (L * t) ≤ Real.exp (L * Tstar) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hT'_lt.le) (by linarith))
    calc |deriv (fun y ↦ w_fwd t y i) x|
        ≤ Real.exp (L * t) * M_sup := hM_sup_bound t ht x i
      _ ≤ Real.exp (L * Tstar) * ((Lg_w + 1) * B_init) :=
          mul_le_mul hexp_le hM_sup_final hM_sup_nn (Real.exp_pos _).le
      _ = (Lg_w + 1) * B_init * Real.exp (L * Tstar) := by ring
  have h_global_deriv_bound : ∀ t ∈ Ico 0 Tstar, ∀ x : ℝ, ∀ i : Fin 3,
      |deriv (fun y ↦ w_fwd t y i) x| ≤ (Lg_w + 1) * B_init * Real.exp (L * Tstar) := by
    intro t ht x i
    let T' : ℝ := max ((t + Tstar) / 2) (Tstar / 2)
    have hT' : 0 < T' := lt_of_lt_of_le (half_pos hTstar_pos) (le_max_right _ _)
    have hT'_lt : T' < Tstar := max_lt (by linarith [ht.2]) (half_lt_self hTstar_pos)
    have ht_mem : t ∈ Icc 0 T' := ⟨ht.1, le_trans (by linarith [ht.2]) (le_max_left _ _)⟩
    exact h_deriv_bound_on_Icc T' hT' hT'_lt t ht_mem x i
  have hnot := DiagonalHyperbolic.not_compactlyEnclosed_and_deriv_bounded_of_lt_top
    (isOpen_waveStateDomain δ_c) hloc_fwd hinit hfin
  dsimp only at hnot
  rw [zero_add] at hnot
  exact hnot ⟨⟨K_box, hK_comp, hK_sub, hw_in_K⟩,
    (Lg_w + 1) * B_init * Real.exp (L * Tstar),
    by positivity, h_global_deriv_bound⟩

/-- Uniform finite propagation speed for `constructedWaveSol`: when `0 < ε ≤ 1` and `φ, φ'`
vanish for `|y| ≥ R_φ`, `constructedWaveSol` vanishes for `|x| ≥ R_φ + 2 * c₀ * T'`. -/
theorem constructedWaveSol_eq_zero_of_abs_ge {c φ : ℝ → ℝ}
    {c₀ c₁ δ_c lam M_φ R_φ ε T' : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hδ : 0 < δ_c)
    (hc_b : ∀ θ : ℝ, |θ| < 2 * δ_c →
      ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ ∧ c θ ≤ 2 * c₀ ∧
      (1 / 2) * c₁ ≤ deriv c θ ∧ deriv c θ ≤ 2 * c₁)
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_bound : ∀ y : ℝ, |φ y| ≤ M_φ)
    (hφ_R : ∀ y : ℝ, R_φ ≤ |y| → φ y = 0 ∧ deriv φ y = 0)
    (hε : 0 < ε) (hε_le1 : ε ≤ 1) (hε_small : ε * M_φ < δ_c)
    (hT' : 0 < T') (hT'_lt : ENNReal.ofReal T' < constructedWaveMaxLifespan c lam φ ε δ_c) :
    ∀ t ∈ Icc 0 T', ∀ x : ℝ, R_φ + 2 * c₀ * T' ≤ |x| →
      constructedWaveSol c lam φ ε δ_c t x = 0 := by
  obtain ⟨_, hinit_u, h_on_T'⟩ := constructedWaveSol_isClassical_and_compactSupport
    hc₀ hc₁ hδ hc_b hφ hφ_supp hφ_bound hε hε_small
  obtain ⟨hsol_T', hsupp_T', hmatch⟩ := h_on_T' T' hT' hT'_lt
  have hw_comp := isCompactlyEnclosedDiagSolOn_of_classical hc₀ hδ
    (fun θ hθ ↦ ⟨(hc_b θ hθ).1, (hc_b θ hθ).2.1, (hc_b θ hθ).2.2.1⟩)
    hφ hε hT' hsol_T' hsupp_T' hinit_u (fun t ht x ↦ (hmatch t ht x).2.2.2.1)
  have hw₀_supp : ∀ x : ℝ, R_φ ≤ |x| → waveInitData c φ ε x = 0 := by
    intro x hx
    have hle_div : |x| ≤ |x| / ε := by
      rw [le_div_iff₀ hε]
      exact mul_le_of_le_one_right (abs_nonneg x) hε_le1
    have hdiv : R_φ ≤ |x / ε| := by
      rw [abs_div, abs_of_pos hε]
      exact hx.trans hle_div
    obtain ⟨hφ0, hdφ0⟩ := hφ_R (x / ε) hdiv
    ext i
    fin_cases i
    · exact show waveInitData c φ ε x 0 = 0 by rw [waveInitData_zero, hφ0, mul_zero]
    · exact waveInitData_one c φ ε x
    · exact show waveInitData c φ ε x 2 = 0 by rw [waveInitData_two, hdφ0, mul_zero]
  have h0 := eq_zero_of_abs_ge_of_isCompactlyEnclosedDiagSolOn hc₀ hδ
    (fun θ hθ ↦ ⟨(hc_b θ hθ).1, (hc_b θ hθ).2.1, (hc_b θ hθ).2.2.1⟩)
    hT'.le hw_comp hw₀_supp
  intro t ht x hx
  exact congrArg (fun f ↦ f 0) (h0 t ht x hx)

end UniquenessAndBlowupAlternative

end Papers.arxiv_2203_04807
