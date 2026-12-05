module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, "On blow-up conditions for
   solutions of differential inequalities with $\varphi$-Laplacian", arXiv:2212.13493v1,
   https://arxiv.org/abs/2212.13493v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13493.RadialCutoffW11

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial Cutoff Weak Supersolution Construction

Provides `Papers.«arxiv-2212.13493».isWeakPhiSuperSol_radial_of_cutoff`: turns a smooth radial
barrier $w : (0, \infty) \to \mathbb{R}$ vanishing at $r_0 > 0$ with $w' > 0$ into a genuine
nontrivial nonnegative weak solution $u(x) = w(|x|)\,\mathbf{1}_{|x| > r_0}$ of
$\mathcal{L}_\varphi u \ge c(x) |u|^{p - 1}$ in $\mathbb{R}^n$ (`arXiv:2212.13493`, Section 2).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2212_13493

open TauCeti

section RadialCutoffSupersol

private noncomputable def radialSmoothStep (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (t - 1 / 4))

private theorem contDiff_radialSmoothStep : ContDiff ℝ (↑(⊤ : ℕ∞)) radialSmoothStep :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem radialSmoothStep_nonneg (t : ℝ) : 0 ≤ radialSmoothStep t :=
  Real.smoothTransition.nonneg _

private theorem radialSmoothStep_le_one (t : ℝ) : radialSmoothStep t ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem radialSmoothStep_of_le {t : ℝ} (ht : t ≤ 1 / 4) : radialSmoothStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem radialSmoothStep_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : radialSmoothStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem deriv_radialSmoothStep_nonneg (t : ℝ) : 0 ≤ deriv radialSmoothStep t := by
  have hm : Monotone radialSmoothStep := fun _ _ h ↦
    Real.smoothTransition.monotone (by linarith)
  exact hm.deriv_nonneg

private theorem exists_bound_deriv_radialSmoothStep :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ‖deriv radialSmoothStep t‖ ≤ K := by
  have hcont : Continuous (deriv radialSmoothStep) :=
    (contDiff_one_iff_deriv.mp (contDiff_radialSmoothStep.of_le (by simp))).2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (0 : ℝ) 1))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C, hC0, fun t ↦ ?_⟩
  by_cases ht0 : t < 0
  · have h0 : deriv radialSmoothStep t = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (0 : ℝ)) ?_, deriv_const]
      filter_upwards [Iio_mem_nhds (by linarith : t < 1 / 4)] with s hs
      exact radialSmoothStep_of_le hs.le
    rw [h0, norm_zero]; exact hC0
  by_cases ht1 : 1 < t
  · have h0 : deriv radialSmoothStep t = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (1 : ℝ)) ?_, deriv_const]
      filter_upwards [Ioi_mem_nhds (by linarith : 3 / 4 < t)] with s hs
      exact radialSmoothStep_of_ge hs.le
    rw [h0, norm_zero]; exact hC0
  exact hC t ⟨not_lt.mp ht0, not_lt.mp ht1⟩

private theorem radialCutoff_smooth_test_ineq {n : ℕ} {p : ℝ} (hp : 1 < p)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (w v v' : ℝ → ℝ)
    (hw_pos : ∀ {r : ℝ}, r₀ < r → 0 < w r)
    (hv_deriv : ∀ r > r₀, HasDerivAt v (v' r) r)
    (hv'_bdd : ∀ R > r₀, ∃ M : ℝ, ∀ r ∈ Ioc r₀ R, |v' r| ≤ M)
    (hv_cont_max : Continuous (fun r : ℝ ↦ v (max r r₀)))
    (hv_pos_ge : ∀ {r : ℝ}, r₀ ≤ r → 0 < v r)
    {c : EuclideanSpace ℝ (Fin n) → ℝ} (hc_nn : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ c x)
    (hpde : ∀ r > r₀, ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = r →
      c x * (w r) ^ (p - 1) ≤ v' r + ((n : ℝ) - 1) / r * v r)
    (hsrc_mem : MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1
      (fun x ↦ c x * |(if r₀ < ‖x‖ then w ‖x‖ else 0 : ℝ)| ^ (p - 1)))
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hV_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      V x = if r₀ < ‖x‖ then v ‖x‖ • (‖x‖⁻¹ • x) else 0)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (hη_nn : ∀ x, 0 ≤ (η : _ → ℝ) x) :
    ∫ x, (c x * |(if r₀ < ‖x‖ then w ‖x‖ else 0 : ℝ)| ^ (p - 1)) * (η : _ → ℝ) x ∂volume ≤
      -∫ x, inner ℝ (V x) (∇ (η : _ → ℝ) x) ∂volume := by
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if r₀ < ‖x‖ then w ‖x‖ else 0
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    obtain ⟨K_step, hK_step_nn, hK_step⟩ := exists_bound_deriv_radialSmoothStep
    let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
    have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp [ε]; positivity
    let χ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun m x ↦ radialSmoothStep ((‖x‖ - r₀) / ε m)
    let Y : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun m x ↦ χ m x • (v (max ‖x‖ r₀) • ((max ‖x‖ r₀)⁻¹ • x))
    let L_unit : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) := fun x ↦
      ‖x‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        (-(‖x‖ ^ 2)⁻¹ • (‖x‖⁻¹ • innerSL ℝ x)).smulRight x
    let G : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) := fun m x ↦
      if r₀ < ‖x‖ then
        χ m x • (v ‖x‖ • L_unit x +
          (v' ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)).smulRight (‖x‖⁻¹ • x)) +
        ((deriv radialSmoothStep ((‖x‖ - r₀) / ε m) * (ε m)⁻¹) •
          (‖x‖⁻¹ • innerSL ℝ x)).smulRight (v ‖x‖ • (‖x‖⁻¹ • x))
      else 0
    have hχ_zero_ball : ∀ m x, ‖x‖ < r₀ + ε m / 4 → χ m x = 0 := fun m x hx ↦
      radialSmoothStep_of_le ((div_le_iff₀ (hε_pos m)).mpr (by linarith))
    have hG_deriv : ∀ m x, HasFDerivAt (Y m) (G m x) x := fun m x ↦ by
      rcases lt_or_ge ‖x‖ (r₀ + ε m / 4) with hx_lt | hx_ge
      · have hG0 : G m x = 0 := by
          dsimp only [G]; split_ifs with hgt
          · have hlt : (‖x‖ - r₀) / ε m < 1 / 4 := (div_lt_iff₀ (hε_pos m)).mpr (by linarith)
            have hχ0 : χ m x = 0 := hχ_zero_ball m x hx_lt
            have hd0 : deriv radialSmoothStep ((‖x‖ - r₀) / ε m) = 0 := by
              rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (0 : ℝ)) ?_, deriv_const]
              filter_upwards [Iio_mem_nhds hlt] with s hs
              exact radialSmoothStep_of_le (le_of_lt (mem_Iio.mp hs))
            ext z; simp [hχ0, hd0]
          · rfl
        rw [hG0]
        refine (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin n)) x).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx_lt] with y hy
        dsimp only [Y]; rw [hχ_zero_ball m y hy, zero_smul]
      · have hx_gt : r₀ < ‖x‖ := by linarith [hε_pos m]
        have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hr₀.trans hx_gt).ne'
        have hx_norm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
        have hχ_fd : HasFDerivAt (χ m)
            ((deriv radialSmoothStep ((‖x‖ - r₀) / ε m) * (ε m)⁻¹) •
              (‖x‖⁻¹ • innerSL ℝ x)) x := by
          have hbase : HasDerivAt radialSmoothStep
              (deriv radialSmoothStep ((‖x‖ - r₀) / ε m)) ((‖x‖ - r₀) / ε m) :=
            ((contDiff_radialSmoothStep.differentiable (by simp)).differentiableAt).hasDerivAt
          have h1 : HasDerivAt (fun t ↦ radialSmoothStep ((t - r₀) / ε m))
              (deriv radialSmoothStep ((‖x‖ - r₀) / ε m) * (ε m)⁻¹) ‖x‖ := by
            simpa only [Function.comp_def, id_eq, one_div] using
              hbase.comp ‖x‖ (((hasDerivAt_id ‖x‖).sub_const r₀).div_const (ε m))
          exact h1.comp_hasFDerivAt x (hasFDerivAt_norm_radial hx_ne)
        have hv_fd : HasFDerivAt (fun y ↦ v ‖y‖) (v' ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
          (hv_deriv ‖x‖ hx_gt).comp_hasFDerivAt x (hasFDerivAt_norm_radial hx_ne)
        have hinv_norm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹)
            (-(‖x‖ ^ 2)⁻¹ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
          (hasDerivAt_inv hx_norm_ne).comp_hasFDerivAt x (hasFDerivAt_norm_radial hx_ne)
        have hunit_fd : HasFDerivAt (fun y ↦ ‖y‖⁻¹ • y) (L_unit x) x := by
          rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ • y) =
              ((fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹) •
                (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) from by
            funext y; change ‖y‖⁻¹ • y = ‖y‖⁻¹ • id y; rfl]
          exact hinv_norm.smul (hasFDerivAt_id x)
        have hY₀_fd := hχ_fd.smul (hv_fd.smul hunit_fd)
        have hG_eq : G m x = χ m x • (v ‖x‖ • L_unit x +
            (v' ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)).smulRight (‖x‖⁻¹ • x)) +
            ((deriv radialSmoothStep ((‖x‖ - r₀) / ε m) * (ε m)⁻¹) •
              (‖x‖⁻¹ • innerSL ℝ x)).smulRight (v ‖x‖ • (‖x‖⁻¹ • x)) :=
          ite_eq_left_iff.mpr fun h ↦ absurd hx_gt h
        rw [hG_eq]
        refine hY₀_fd.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx_gt] with y hy
        dsimp only [Y]; rw [max_eq_left hy.le]; rfl
    have hG_trace : ∀ m x,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (G m x).toLinearMap =
          if r₀ < ‖x‖ then
            χ m x * (v' ‖x‖ + ((n : ℝ) - 1) / ‖x‖ * v ‖x‖) +
              deriv radialSmoothStep ((‖x‖ - r₀) / ε m) * (ε m)⁻¹ * v ‖x‖
          else 0 := fun m x ↦ by
      dsimp only [G]; split_ifs with hx
      · have hx_pos : 0 < ‖x‖ := hr₀.trans hx
        have hLunit_tr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (L_unit x).toLinearMap =
            ((n : ℝ) - 1) / ‖x‖ := by
          dsimp only [L_unit]
          simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
            map_add, map_smul, smul_eq_mul, ContinuousLinearMap.coe_id, LinearMap.trace_id,
            finrank_euclideanSpace_fin, trace_smulRight_apply, smul_apply,
            innerSL_apply_apply, real_inner_self_eq_norm_sq]
          field_simp [hx_pos.ne']; ring
        simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
          map_add, map_smul, smul_eq_mul, hLunit_tr, trace_smulRight_apply, smul_apply,
          innerSL_apply_apply, real_inner_self_eq_norm_sq]
        field_simp [hx_pos.ne']; ring
      · change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) 0 = 0; rw [map_zero]
    have hY_lip : ∀ m, LocallyLipschitzOn (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (Y m) := by
      intro m
      refine locallyLipschitzOn_of_ball_hasFDerivAt (hG_deriv m) fun R _ ↦ ?_
      set R' : ℝ := max R (r₀ + 1)
      have hR_le_R' : R ≤ R' := le_max_left _ _
      have hr₀_lt_R' : r₀ < R' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      obtain ⟨M_v, hM_v⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R').exists_bound_of_continuousOn
          (hv_cont_max.comp continuous_norm).continuousOn
      have hM_v_nn : 0 ≤ M_v :=
        (norm_nonneg _).trans (hM_v 0 (Metric.mem_closedBall_self (by positivity)))
      obtain ⟨M_v', hM_v'⟩ := hv'_bdd R' hr₀_lt_R'
      set M_v'_nn : ℝ := max M_v' 0
      set B_G : ℝ := M_v * (2 * r₀⁻¹) + M_v'_nn + K_step * (ε m)⁻¹ * M_v
      have hB_G_nn : 0 ≤ B_G := by dsimp [B_G]; positivity
      refine ⟨B_G.toNNReal, fun x hx ↦ ?_⟩
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hB_G_nn]
      dsimp only [G]; split_ifs with hgt
      · have hx_pos : 0 < ‖x‖ := hr₀.trans hgt
        have hx_le_R' : ‖x‖ ≤ R' :=
          ((dist_zero_right x ▸ Metric.mem_ball.mp hx).trans_le hR_le_R').le
        have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
            inv_mul_cancel₀ hx_pos.ne']
        have hv_norm : ‖v ‖x‖‖ ≤ M_v := by
          have h1 := hM_v x (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx_le_R'))
          simpa [max_eq_left hgt.le] using h1
        have hv'_norm : ‖v' ‖x‖‖ ≤ M_v'_nn :=
          (hM_v' ‖x‖ ⟨hgt, hx_le_R'⟩).trans (le_max_left _ _)
        have hLunit_norm : ‖L_unit x‖ ≤ 2 * r₀⁻¹ := by
          dsimp only [L_unit]
          refine (norm_add_le _ _).trans ?_
          have h1 : ‖‖x‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ r₀⁻¹ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
            exact (mul_le_of_le_one_right (inv_nonneg.mpr hx_pos.le)
              ContinuousLinearMap.norm_id_le).trans (inv_anti₀ hr₀ hgt.le)
          have h2 : ‖(-(‖x‖ ^ 2)⁻¹ • (‖x‖⁻¹ • innerSL ℝ x)).smulRight x‖ ≤ r₀⁻¹ := by
            rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul,
              innerSL_apply_norm, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
              Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
            have heq : (‖x‖ ^ 2)⁻¹ * (‖x‖⁻¹ * ‖x‖) * ‖x‖ = ‖x‖⁻¹ := by
              field_simp [hx_pos.ne']
            rw [heq]; exact inv_anti₀ hr₀ hgt.le
          linarith
        have hχ_norm : |χ m x| ≤ 1 :=
          abs_le.mpr ⟨by linarith [radialSmoothStep_nonneg ((‖x‖ - r₀) / ε m)],
            radialSmoothStep_le_one _⟩
        have hd_norm : ‖deriv radialSmoothStep ((‖x‖ - r₀) / ε m)‖ ≤ K_step :=
          hK_step ((‖x‖ - r₀) / ε m)
        have hterm1 : ‖χ m x • (v ‖x‖ • L_unit x +
            (v' ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)).smulRight (‖x‖⁻¹ • x))‖ ≤
            M_v * (2 * r₀⁻¹) + M_v'_nn := by
          rw [norm_smul, Real.norm_eq_abs]
          refine (mul_le_of_le_one_left (norm_nonneg _) hχ_norm).trans
            ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          · rw [norm_smul]; exact mul_le_mul hv_norm hLunit_norm (norm_nonneg _) hM_v_nn
          · rw [ContinuousLinearMap.norm_smulRight_apply, hunit, mul_one, norm_smul, norm_smul,
              innerSL_apply_norm, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
            have heq : ‖v' ‖x‖‖ * (‖x‖⁻¹ * ‖x‖) = ‖v' ‖x‖‖ := by field_simp [hx_pos.ne']
            rw [heq]; exact hv'_norm
        have hterm2 : ‖((deriv radialSmoothStep ((‖x‖ - r₀) / ε m) * (ε m)⁻¹) •
            (‖x‖⁻¹ • innerSL ℝ x)).smulRight (v ‖x‖ • (‖x‖⁻¹ • x))‖ ≤
            K_step * (ε m)⁻¹ * M_v := by
          rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul, norm_smul,
            innerSL_apply_norm, hunit, mul_one, Real.norm_eq_abs, abs_mul,
            abs_of_pos (inv_pos.mpr (hε_pos m)),
            Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
          have heq : |deriv radialSmoothStep ((‖x‖ - r₀) / ε m)| * (ε m)⁻¹ * (‖x‖⁻¹ * ‖x‖) *
              ‖v ‖x‖‖ = ‖deriv radialSmoothStep ((‖x‖ - r₀) / ε m)‖ * (ε m)⁻¹ * ‖v ‖x‖‖ := by
            field_simp [hx_pos.ne']; simp only [Real.norm_eq_abs]; ring
          rw [heq]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hd_norm (inv_pos.mpr (hε_pos m)).le)
            hv_norm (norm_nonneg _) (by positivity)
        exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
      · rw [norm_zero]; exact hB_G_nn
    obtain ⟨R_η, hR_η⟩ := (η.hasCompactSupport.isCompact).isBounded.subset_ball
      (0 : EuclideanSpace ℝ (Fin n))
    set R_bd : ℝ := max R_η 1
    have hR_bd_pos : 0 < R_bd := by positivity
    have hη_supp : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R_bd →
        (η : _ → ℝ) x = 0 := fun x hx ↦ by_contra fun hne ↦
      hx (Metric.ball_subset_ball (le_max_left R_η 1)
        (hR_η (subset_tsupport _ (Function.mem_support.mpr hne))))
    obtain ⟨M_η, hM_η_nn, hη_bdd, hgradη_bdd⟩ :=
      (η.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le η.hasCompactSupport
    have hgradη_supp : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R_bd →
        ∇ (η : _ → ℝ) x = 0 := fun x hx ↦ by_contra fun hne ↦ by
      have hfd : tsupport (fderiv ℝ (η : EuclideanSpace ℝ (Fin n) → ℝ)) ⊆
          tsupport (η : EuclideanSpace ℝ (Fin n) → ℝ) := tsupport_fderiv_subset ℝ
      have hts : tsupport (fun y ↦ ∇ (η : _ → ℝ) y) ⊆
          tsupport (η : EuclideanSpace ℝ (Fin n) → ℝ) := by
        change tsupport ((fun L ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L) ∘
          fderiv ℝ (η : EuclideanSpace ℝ (Fin n) → ℝ)) ⊆ tsupport _
        exact (tsupport_comp_subset (map_zero _) _).trans hfd
      exact hx (Metric.ball_subset_ball (le_max_left R_η 1)
        (hR_η (hts (subset_tsupport _ (Function.mem_support.mpr hne)))))
    obtain ⟨B_v, hB_v⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_bd).exists_bound_of_continuousOn
        (hv_cont_max.comp continuous_norm).continuousOn
    have hB_v_nn : 0 ≤ B_v :=
      (norm_nonneg _).trans (hB_v 0 (Metric.mem_closedBall_self hR_bd_pos.le))
    have hsrc_int_ball : IntegrableOn (fun x ↦ c x * |u x| ^ (p - 1))
        (Metric.ball 0 R_bd) volume := by
      have h0 : IntegrableOn (fun x ↦ c x * |u x| ^ (p - 1))
          (((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) ∩
            Metric.ball 0 R_bd) volume :=
        memLp_one_iff_integrable.mp (hsrc_mem R_bd hR_bd_pos)
      exact h0.mono_set fun _ hx ↦ ⟨Set.mem_univ _, hx⟩
    let lhs_bound : EuclideanSpace ℝ (Fin n) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R_bd).indicator
        (fun x ↦ M_η * (c x * |u x| ^ (p - 1)))
    have hlhs_bound_int : Integrable lhs_bound volume :=
      IntegrableOn.integrable_indicator (hsrc_int_ball.const_mul M_η)
        Metric.isOpen_ball.measurableSet
    have hlhs_meas : ∀ m : ℕ, AEStronglyMeasurable
        (fun x ↦ (η : _ → ℝ) x * (χ m x * (c x * |u x| ^ (p - 1)))) volume := fun m ↦ by
      have hχ_cont : Continuous (χ m) := contDiff_radialSmoothStep.continuous.comp
        ((continuous_norm.sub continuous_const).div_const _)
      have hsrc_ae : AEStronglyMeasurable
          ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R_bd).indicator
            (fun x ↦ c x * |u x| ^ (p - 1))) volume :=
        (IntegrableOn.integrable_indicator hsrc_int_ball
          Metric.isOpen_ball.measurableSet).aestronglyMeasurable
      refine ((η.continuous.mul hχ_cont).aestronglyMeasurable.mul hsrc_ae).congr ?_
      filter_upwards with x
      by_cases hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R_bd
      · rw [Pi.mul_apply, Pi.mul_apply, Set.indicator_of_mem hxB, mul_assoc]
      · rw [Pi.mul_apply, Set.indicator_of_notMem hxB, mul_zero, hη_supp x hxB, zero_mul]
    have hlhs_dom : ∀ m : ℕ, ∀ᵐ x ∂volume,
        ‖(η : _ → ℝ) x * (χ m x * (c x * |u x| ^ (p - 1)))‖ ≤ lhs_bound x := fun m ↦ by
      filter_upwards with x
      by_cases hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R_bd
      · dsimp only [lhs_bound]
        rw [Set.indicator_of_mem hxB, Real.norm_eq_abs, abs_mul, abs_mul]
        have hsrc_nn : 0 ≤ c x * |u x| ^ (p - 1) := mul_nonneg (hc_nn x) (by positivity)
        have hχ_le1 : |χ m x| ≤ 1 := abs_le.mpr
          ⟨by linarith [radialSmoothStep_nonneg ((‖x‖ - r₀) / ε m)], radialSmoothStep_le_one _⟩
        rw [abs_of_nonneg hsrc_nn]
        calc |(η : _ → ℝ) x| * (|χ m x| * (c x * |u x| ^ (p - 1)))
            ≤ M_η * (1 * (c x * |u x| ^ (p - 1))) :=
              mul_le_mul (hη_bdd x) (mul_le_mul_of_nonneg_right hχ_le1 hsrc_nn)
                (by positivity) hM_η_nn
          _ = M_η * (c x * |u x| ^ (p - 1)) := by ring
      · dsimp only [lhs_bound]
        rw [Set.indicator_of_notMem hxB, hη_supp x hxB, zero_mul, norm_zero]
    have hlhs_ineq : ∀ m : ℕ,
        ∫ x, (η : _ → ℝ) x * (χ m x * (c x * |u x| ^ (p - 1))) ∂volume ≤
          -∫ x, inner ℝ (∇ (η : _ → ℝ) x) (Y m x) ∂volume := fun m ↦ by
      have hY_weak : HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (Y m) (G m) :=
        (hY_lip m).hasWeakFDerivOn (.of_forall fun x _ ↦ hG_deriv m x)
      have h_ibp := hY_weak.integral_inner_gradient_eq_neg_integral_smul_trace η
      have hlhs_int : Integrable (fun x ↦ (η : _ → ℝ) x * (χ m x * (c x * |u x| ^ (p - 1))))
          volume := hlhs_bound_int.mono' (hlhs_meas m) (hlhs_dom m)
      have hrhs_int : Integrable (fun x ↦ (η : _ → ℝ) x *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (G m x).toLinearMap) volume := by
        let trCLM : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
          ((LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))).comp
            (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
        have h_smul_int : Integrable (fun x ↦ (η : _ → ℝ) x • G m x) volume :=
          η.integrable_smul hY_weak.locallyIntegrableOn_deriv
        simpa only [map_smul, trCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
          ContinuousLinearMap.coeLM_apply, smul_eq_mul] using trCLM.integrable_comp h_smul_int
      have h_pt : ∀ x, (η : _ → ℝ) x * (χ m x * (c x * |u x| ^ (p - 1))) ≤
          (η : _ → ℝ) x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (G m x).toLinearMap := by
        intro x; rw [hG_trace m x]; refine mul_le_mul_of_nonneg_left ?_ (hη_nn x)
        by_cases hx : r₀ < ‖x‖
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
          have h_u_eq : u x = w ‖x‖ := by dsimp [u]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
          rw [h_u_eq, abs_of_pos (hw_pos hx)]
          have hjump_nn : 0 ≤ deriv radialSmoothStep ((‖x‖ - r₀) / ε m) * (ε m)⁻¹ * v ‖x‖ :=
            mul_nonneg (mul_nonneg (deriv_radialSmoothStep_nonneg _) (inv_pos.mpr (hε_pos m)).le)
              (hv_pos_ge hx.le).le
          have hpde_x := mul_le_mul_of_nonneg_left (hpde ‖x‖ hx x rfl)
            (radialSmoothStep_nonneg ((‖x‖ - r₀) / ε m))
          linarith
        · have hu0 : u x = 0 := by dsimp [u]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, hu0, abs_zero, Real.zero_rpow hp1.ne',
            mul_zero, mul_zero]
      have h_int_mono := integral_mono hlhs_int hrhs_int h_pt
      have h_ibp' : ∫ x, inner ℝ (∇ (η : _ → ℝ) x) (Y m x) ∂volume =
          -∫ x, (η : _ → ℝ) x *
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (G m x).toLinearMap ∂volume := by
        simpa only [smul_eq_mul] using h_ibp
      linarith
    have hlhs_tend : Tendsto
        (fun m ↦ ∫ x, (η : _ → ℝ) x * (χ m x * (c x * |u x| ^ (p - 1))) ∂volume)
        atTop (𝓝 (∫ x, (η : _ → ℝ) x * (c x * |u x| ^ (p - 1)) ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence lhs_bound hlhs_meas hlhs_bound_int
        hlhs_dom ?_
      filter_upwards with x
      by_cases hx : r₀ < ‖x‖
      · obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((‖x‖ - r₀)⁻¹)
        have hev1 : ∀ᶠ m in atTop, χ m x = 1 := eventually_atTop.mpr ⟨M₀, fun m hm ↦ by
          apply radialSmoothStep_of_ge
          have h1 : (‖x‖ - r₀)⁻¹ < (m : ℝ) + 1 :=
            hM₀.trans_le (by linarith [Nat.cast_le (α := ℝ).mpr hm])
          have hgt1 : 1 < (‖x‖ - r₀) / ε m := by
            dsimp [ε]; rw [div_inv_eq_mul]; exact (inv_lt_iff_one_lt_mul₀' (sub_pos.mpr hx)).mp h1
          linarith⟩
        refine tendsto_const_nhds.congr' (hev1.mono fun m hm ↦ ?_); dsimp only; rw [hm, one_mul]
      · have hu0 : u x = 0 := by dsimp [u]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
        simp [hu0, Real.zero_rpow hp1.ne']
    let rhs_bound : EuclideanSpace ℝ (Fin n) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R_bd).indicator (fun _ ↦ M_η * B_v)
    have hrhs_bound_int : Integrable rhs_bound volume :=
      (integrableOn_const (C := M_η * B_v)
        (hs := (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin n)))).ne)).integrable_indicator
        Metric.isOpen_ball.measurableSet
    have hcont_grad_η : Continuous (fun x ↦ ∇ (η : _ → ℝ) x) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((η.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero)
    have hrhs_tend : Tendsto (fun m ↦ -∫ x, inner ℝ (∇ (η : _ → ℝ) x) (Y m x) ∂volume)
        atTop (𝓝 (-∫ x, inner ℝ (∇ (η : _ → ℝ) x) (V x) ∂volume)) := by
      refine Filter.Tendsto.neg (tendsto_integral_of_dominated_convergence rhs_bound (fun m ↦ ?_)
        hrhs_bound_int (fun m ↦ ?_) ?_)
      · have hχ_cont : Continuous (χ m) := contDiff_radialSmoothStep.continuous.comp
          ((continuous_norm.sub continuous_const).div_const _)
        have hY_cont : Continuous (Y m) := hχ_cont.smul ((hv_cont_max.comp continuous_norm).smul
          (((continuous_norm.max continuous_const).inv₀ fun x ↦
            (lt_of_lt_of_le hr₀ (le_max_right _ _)).ne').smul continuous_id))
        exact (hcont_grad_η.inner hY_cont).aestronglyMeasurable
      · filter_upwards with x
        by_cases hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R_bd
        · dsimp only [rhs_bound]; rw [Set.indicator_of_mem hxB]
          have hY_norm : ‖Y m x‖ ≤ B_v := by
            dsimp only [Y]
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (radialSmoothStep_nonneg _)]
            have hmax_pos : 0 < max ‖x‖ r₀ := lt_of_lt_of_le hr₀ (le_max_right _ _)
            have hun_le : ‖(max ‖x‖ r₀)⁻¹ • x‖ ≤ 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmax_pos.le)]
              exact (mul_le_mul_of_nonneg_left (le_max_left ‖x‖ r₀)
                (inv_nonneg.mpr hmax_pos.le)).trans_eq (inv_mul_cancel₀ hmax_pos.ne')
            have hv_le : ‖v (max ‖x‖ r₀)‖ ≤ B_v := hB_v x (Metric.ball_subset_closedBall hxB)
            calc χ m x * (‖v (max ‖x‖ r₀)‖ * ‖(max ‖x‖ r₀)⁻¹ • x‖)
                ≤ 1 * (B_v * 1) :=
                  mul_le_mul (radialSmoothStep_le_one _)
                    (mul_le_mul hv_le hun_le (norm_nonneg _) hB_v_nn)
                    (by positivity) zero_le_one
              _ = B_v := by ring
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hgradη_bdd x) hY_norm (norm_nonneg _) hM_η_nn)
        · dsimp only [rhs_bound]
          rw [Set.indicator_of_notMem hxB, hgradη_supp x hxB, inner_zero_left, norm_zero]
      · filter_upwards with x; rw [hV_eq x]; by_cases hx : r₀ < ‖x‖
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
          obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((‖x‖ - r₀)⁻¹)
          have hev1 : ∀ᶠ m in atTop, χ m x = 1 := eventually_atTop.mpr ⟨M₀, fun m hm ↦ by
            apply radialSmoothStep_of_ge
            have h1 : (‖x‖ - r₀)⁻¹ < (m : ℝ) + 1 :=
              hM₀.trans_le (by linarith [Nat.cast_le (α := ℝ).mpr hm])
            have hgt1 : 1 < (‖x‖ - r₀) / ε m := by
              dsimp [ε]; rw [div_inv_eq_mul]; exact (inv_lt_iff_one_lt_mul₀' (sub_pos.mpr hx)).mp h1
            linarith⟩
          refine tendsto_const_nhds.congr' (hev1.mono fun m hm ↦ ?_)
          dsimp only [Y]; rw [hm, one_smul, max_eq_left hx.le]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, inner_zero_right]
          have hev0 : ∀ᶠ m in atTop, inner ℝ (∇ (η : _ → ℝ) x) (Y m x) = 0 := by
            filter_upwards with m
            have hχ0 : χ m x = 0 := hχ_zero_ball m x (lt_of_le_of_lt (not_lt.mp hx)
              (lt_add_of_pos_right r₀ (div_pos (hε_pos m) (by norm_num))))
            dsimp only [Y]; rw [hχ0, zero_smul, inner_zero_right]
          exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)
    have h_lim := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (.of_forall hlhs_ineq)
    have hcomm : ∫ x, inner ℝ (∇ (η : _ → ℝ) x) (V x) ∂volume =
        ∫ x, inner ℝ (V x) (∇ (η : _ → ℝ) x) ∂volume :=
      integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
    rw [hcomm] at h_lim
    exact le_trans (le_of_eq (integral_congr_ae (.of_forall fun x ↦ mul_comm _ _))) h_lim

private theorem radialCutoff_super_of_smooth {n : ℕ} {p : ℝ} (hp : 1 < p)
    {φ : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀) (v : ℝ → ℝ)
    (hv_cont_max : Continuous (fun r : ℝ ↦ v (max r r₀)))
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc_loc : MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (⊤ : ENNReal) c)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hu_cont : Continuous u)
    (hu_memW11 : MemW11loc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) u gradU)
    (hu_memLpinf : MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (⊤ : ENNReal) u)
    (hsrc_mem : MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1
      (fun x ↦ c x * |u x| ^ (p - 1)))
    (hgrad_mem : MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1
      (fun x ↦ φ ‖gradU x‖ * ‖gradU x‖))
    (hV_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      phiLaplaceVec φ (gradU x) = if r₀ < ‖x‖ then v ‖x‖ • (‖x‖⁻¹ • x) else 0)
    (h_smooth : ∀ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      (∀ x, 0 ≤ (η : _ → ℝ) x) →
      ∫ x, (c x * |u x| ^ (p - 1)) * (η : _ → ℝ) x ∂volume ≤
        -∫ x, inner ℝ (phiLaplaceVec φ (gradU x)) (∇ (η : _ → ℝ) x) ∂volume) :
    IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) φ
      (fun x t ↦ c x * |t| ^ (p - 1)) u gradU := by
    let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ phiLaplaceVec φ (gradU x)
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    refine ⟨hu_memW11, hu_memLpinf, hsrc_mem, hgrad_mem, fun ψ hψ_nn _ ↦ ?_⟩
    have hvol_top :
        volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) = volume := by
      simp
    have hψ_top_ne :
        eLpNormEssSup
          (W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1))
          (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n)))) ≠ ⊤ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      exact hψ_nn.1.1.eLpNorm_lt_top.ne
    let M_ψ : ℝ := (eLpNormEssSup
      (W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1))
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))))).toReal
    have hM_ψ_nn : 0 ≤ M_ψ := ENNReal.toReal_nonneg
    have hae_top : ae (volume : Measure (EuclideanSpace ℝ (Fin n))) ≤
        ae (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n)))) := by
      rw [Opens.coe_top, Measure.restrict_univ]
    obtain ⟨R, hR_pos, hR_supp⟩ := hψ_nn.1.2
    have hR_supp' : ∀ᵐ x ∂volume,
        x ∉ Metric.ball 0 R →
          W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x = 0 :=
      hR_supp.filter_mono hae_top
    have hψ_nn_ae :
        ∀ᵐ x ∂volume,
          0 ≤ W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x :=
      hψ_nn.2.filter_mono hae_top
    have hψ_le_ae :
        ∀ᵐ x ∂volume,
          W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x ≤ M_ψ := by
      have hae := (ae_le_eLpNormEssSup
        (f := W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1))
        (μ := volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))))).filter_mono hae_top
      filter_upwards [hae] with x hx
      have h1 : ‖W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x‖ ≤
          M_ψ := by
        rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
        exact ENNReal.toReal_mono hψ_top_ne hx
      exact (le_abs_self _).trans h1
    let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
    have hK_cpt : IsCompact K := isCompact_closedBall 0 R
    have hK_closed : IsClosed K := Metric.isClosed_closedBall
    let K₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (R + 1)
    have hK_sub_K₁ : K ⊆ K₁ := Metric.closedBall_subset_closedBall (by linarith)
    have hψ_val_supp₁ : ∀ᵐ x ∂volume, x ∉ K₁ → W1p.value (ψ : W1p volume ⊤ 1) x = 0 := by
      filter_upwards [hR_supp'] with x hx hxK₁
      exact hx fun hb ↦ hxK₁ (hK_sub_K₁ (Metric.ball_subset_closedBall hb))
    have hψ_grad_supp₁ : ∀ᵐ x ∂volume, x ∉ K₁ → W1p.gradient (ψ : W1p volume ⊤ 1) x = 0 := by
      have h := W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed (mu := volume)
        (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) (p := 1) hK_closed (by
          filter_upwards [hR_supp] with x hx hxK
          exact hx fun hb ↦ hxK (Metric.ball_subset_closedBall hb))
      have h' : ∀ᵐ x ∂volume,
          x ∉ K →
            W1p.gradient (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x = 0 :=
        h.filter_mono hae_top
      exact h'.mono fun x hx hxK₁ ↦ hx fun hK ↦ hxK₁ (hK_sub_K₁ hK)
    let vt' : EuclideanSpace ℝ (Fin n) → ℝ :=
      K.indicator fun x ↦ min (max (W1p.value (ψ : W1p volume ⊤ 1) x) 0) M_ψ
    have hvt'_ae : vt' =ᵐ[volume] W1p.value (ψ : W1p volume ⊤ 1) := by
      filter_upwards [hψ_nn_ae, hψ_le_ae, hR_supp'] with x hnn hle hzero
      by_cases hxK : x ∈ K
      · dsimp only [vt']; rw [Set.indicator_of_mem hxK, max_eq_left hnn, min_eq_left hle]
      · dsimp only [vt']
        rw [Set.indicator_of_notMem hxK, hzero fun hb ↦ hxK (Metric.ball_subset_closedBall hb)]
    have hvt'_memLp : MemLp vt' 1 volume :=
      ((Lp.memLp (W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1))
        ).mono_measure hvol_top.ge).ae_eq hvt'_ae.symm
    have hvt'_loc : LocallyIntegrable vt' volume := hvt'_memLp.locallyIntegrable (by norm_num)
    have hvt'_Icc : ∀ x, vt' x ∈ Icc 0 M_ψ := fun x ↦ by
      dsimp only [vt']; by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]; exact ⟨le_min (le_max_right _ _) hM_ψ_nn, min_le_right _ _⟩
      · rw [Set.indicator_of_notMem hxK]; exact ⟨le_rfl, hM_ψ_nn⟩
    have hvt'_cpt : HasCompactSupport vt' := HasCompactSupport.intro hK_cpt fun x hx ↦
      Set.indicator_of_notMem hx _
    have hvt'_tsupp : tsupport vt' ⊆ K :=
      closure_minimal (fun x hx ↦ by_contra fun hnx ↦ hx (Set.indicator_of_notMem hnx _)) hK_closed
    let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
      fun k ↦ ContDiffBump.shrinking zero_lt_one k
    let Φ_fun : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] vt'
    have hΦ_tsupp : ∀ k, tsupport (Φ_fun k) ⊆ K₁ := fun k ↦ by
      refine (ContDiffBump.tsupport_normed_convolution_subset (ρ k)).trans ?_
      intro z ⟨y, hy, w, hw, hyw⟩; subst hyw
      rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      have hrOut : (ρ k).rOut ≤ 1 := by
        dsimp only [ρ]; rw [ContDiffBump.rOut_shrinking]
        exact div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
      have hwK : ‖w‖ ≤ R := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hvt'_tsupp hw
      exact (norm_add_le y w).trans ((add_le_add (hy.trans hrOut) hwK).trans_eq (add_comm 1 R))
    let Φ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) := fun k ↦
      ⟨Φ_fun k, (ρ k).hasCompactSupport_normed.contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (ρ k).contDiff_normed hvt'_loc,
        (ρ k).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hvt'_cpt,
        subset_univ _⟩
    let ψ_k : ℕ → W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1 := fun k ↦
      W1p.normedBumpL (by norm_num) (ρ k) (ψ : W1p volume ⊤ 1)
    let μ_top : Measure (EuclideanSpace ℝ (Fin n)) :=
      volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))
    have hvt'_memLp_top : MemLp vt' 1 μ_top := hvt'_memLp.mono_measure hvol_top.le
    have hae_top_rev : ae μ_top ≤ ae (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
      dsimp only [μ_top]; rw [hvol_top]
    have hvt'_ae_top : vt' =ᵐ[μ_top] W1p.value (ψ : W1p volume ⊤ 1) :=
      hvt'_ae.filter_mono hae_top_rev
    have hψ_k_eq_ofTest : ∀ k, ψ_k k = W1p.ofTestFunctionₗ volume ⊤ 1 (Φ k) := fun k ↦ by
      refine W1p.ext_value (Lp.ext ?_)
      have hbridge : W1p.value (ψ_k k) =ᵐ[μ_top] Φ_fun k := by
        have h1 : W1p.value (ψ_k k) =
            normedBumpLp (by norm_num) (ρ k) μ_top (W1p.value (ψ : W1p volume ⊤ 1)) :=
          W1p.value_normedBumpL (by norm_num) (ρ k) (ψ : W1p volume ⊤ 1)
        have htoLp : hvt'_memLp_top.toLp vt' = W1p.value (ψ : W1p volume ⊤ 1) :=
          Lp.ext (hvt'_memLp_top.coeFn_toLp.trans hvt'_ae_top)
        rw [h1, ← htoLp]
        have h2 : normedBumpLp (by norm_num) (ρ k) μ_top (hvt'_memLp_top.toLp vt') =ᵐ[μ_top]
            (ρ k).normed μ_top ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ_top] vt' :=
          normedBumpLp_ae_eq_convolution (by norm_num) (ρ k) hvt'_memLp_top
        have h3 : (ρ k).normed μ_top ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ_top] vt' = Φ_fun k := by
          dsimp only [Φ_fun, μ_top]; rw [hvol_top]
        rw [h3] at h2
        exact h2
      filter_upwards [hbridge,
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⊤) (p := 1) (Φ k)] with x h1 h2
      exact h1.trans h2.symm
    have hψ_k_val_supp : ∀ k, ∀ᵐ x ∂volume, x ∉ K₁ → W1p.value (ψ_k k) x = 0 := fun k ↦ by
      filter_upwards [W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 1) (Φ k)]
        with x hx hxB
      rw [← hψ_k_eq_ofTest k] at hx; rw [hx]
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hxB (hΦ_tsupp k hmem)
    have hψ_k_grad_supp : ∀ k, ∀ᵐ x ∂volume, x ∉ K₁ → W1p.gradient (ψ_k k) x = 0 := fun k ↦ by
      filter_upwards [W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 1) (Φ k)]
        with x hx hxB
      rw [← hψ_k_eq_ofTest k] at hx; rw [hx]
      have hfd : tsupport (fderiv ℝ (Φ k : EuclideanSpace ℝ (Fin n) → ℝ)) ⊆
          tsupport (Φ_fun k) := tsupport_fderiv_subset ℝ
      have hts : tsupport (fun y ↦ ∇ (Φ k : _ → ℝ) y) ⊆ tsupport (Φ_fun k) := by
        change tsupport ((fun L ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L) ∘
          fderiv ℝ (Φ k : _ → ℝ)) ⊆ tsupport (Φ_fun k)
        exact (tsupport_comp_subset (map_zero _) _).trans hfd
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hxB (hΦ_tsupp k (hts hmem))
    have h_k_ineq : ∀ k : ℕ,
        ∫ x, (c x * |u x| ^ (p - 1)) * W1p.value (ψ_k k) x ∂volume ≤
          -∫ x, inner ℝ (V x) (W1p.gradient (ψ_k k) x) ∂volume := fun k ↦ by
      have hsm := h_smooth (Φ k) fun x ↦ ((ρ k).normed_convolution_mem_Icc hvt'_loc hvt'_Icc x).1
      have hl : ∫ x, (c x * |u x| ^ (p - 1)) * (Φ k : _ → ℝ) x ∂volume =
          ∫ x, (c x * |u x| ^ (p - 1)) * W1p.value (ψ_k k) x ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 1) (Φ k)] with x hx
        rw [← hψ_k_eq_ofTest k] at hx; rw [hx]
      have hr : ∫ x, inner ℝ (V x) (∇ (Φ k : _ → ℝ) x) ∂volume =
          ∫ x, inner ℝ (V x) (W1p.gradient (ψ_k k) x) ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 1) (Φ k)]
          with x hx
        rw [← hψ_k_eq_ofTest k] at hx; rw [hx]
      linarith
    have hpow_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ |u x| ^ (p - 1)) :=
      (continuous_abs.comp hu_cont).rpow_const fun _ ↦ Or.inr hp1.le
    obtain ⟨M_u1, hM_u1⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 2)).exists_bound_of_continuousOn
        hpow_cont.continuousOn
    have hM_u1_nn : 0 ≤ M_u1 :=
      (norm_nonneg _).trans (hM_u1 0 (Metric.mem_closedBall_self (by linarith)))
    have hc_R2 := hc_loc (R + 2) (by linarith)
    have htop_R2_ne : eLpNormEssSup c
        (volume.restrict
          (((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) ∩ Metric.ball 0 (R + 2))) ≠ ⊤ := by
      rw [← eLpNorm_exponent_top hc_R2.aestronglyMeasurable]
      exact hc_R2.eLpNorm_lt_top.ne
    let M_c2 : ℝ := (eLpNormEssSup c
      (volume.restrict
        (((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) ∩ Metric.ball 0 (R + 2)))).toReal
    let B_src : ℝ := M_c2 * M_u1
    have hsrc_ae_bdd : ∀ᵐ x ∂volume, x ∈ K₁ → ‖c x * |u x| ^ (p - 1)‖ ≤ B_src := by
      have h1 := ae_le_eLpNormEssSup (f := c)
        (μ := volume.restrict
          (((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) ∩ Metric.ball 0 (R + 2)))
      rw [ae_restrict_iff' (((⊤ : Opens (EuclideanSpace ℝ (Fin n))).isOpen.inter
        Metric.isOpen_ball).measurableSet)] at h1
      filter_upwards [h1] with x hx hxB
      have hx_in : x ∈ ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) ∩ Metric.ball 0 (R + 2) :=
        ⟨Set.mem_univ _, Metric.closedBall_subset_ball (by linarith) hxB⟩
      have hcx : ‖c x‖ ≤ M_c2 := by
        rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
        exact ENNReal.toReal_mono htop_R2_ne (hx hx_in)
      rw [norm_mul]
      exact mul_le_mul hcx (hM_u1 x (Metric.closedBall_subset_closedBall (by linarith) hxB))
        (norm_nonneg _) ENNReal.toReal_nonneg
    have hsrc_meas_ball : AEStronglyMeasurable
        (K₁.indicator (fun x ↦ c x * |u x| ^ (p - 1))) volume :=
      (aestronglyMeasurable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        ((hsrc_mem (R + 2) (by linarith)).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono
            (show K₁ ⊆ ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) ∩ Metric.ball 0 (R + 2)
              from fun _ hx ↦ ⟨Set.mem_univ _, Metric.closedBall_subset_ball (by linarith) hx⟩)
            le_rfl))
    obtain ⟨B_V, hB_V⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)).exists_bound_of_continuousOn
        (hv_cont_max.comp continuous_norm).continuousOn
    have hB_V_nn : 0 ≤ B_V :=
      (norm_nonneg _).trans (hB_V 0 (Metric.mem_closedBall_self (by linarith)))
    have hV_bdd : ∀ x ∈ K₁, ‖V x‖ ≤ B_V := fun x hx ↦ by
      dsimp only [V]; rw [hV_eq x]; split_ifs with hgt
      · have hx_pos : 0 < ‖x‖ := hr₀.trans hgt
        have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
        rw [norm_smul, hunit, mul_one]
        have h1 := hB_V x hx; simpa [max_eq_left hgt.le] using h1
      · rw [norm_zero]; exact hB_V_nn
    have hV_meas : AEStronglyMeasurable V volume := by
      have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
          v (max ‖x‖ r₀) • ((max ‖x‖ r₀)⁻¹ • x)) :=
        ((hv_cont_max.comp continuous_norm).smul
          (((continuous_norm.max continuous_const).inv₀ fun x ↦
            (lt_of_lt_of_le hr₀ (le_max_right _ _)).ne').smul continuous_id)).measurable
      have heq : V = fun x ↦
          if r₀ < ‖x‖ then v (max ‖x‖ r₀) • ((max ‖x‖ r₀)⁻¹ • x) else 0 := by
        ext x; dsimp only [V]; rw [hV_eq x]; split_ifs with hx
        · rw [max_eq_left hx.le]
        · rfl
      rw [heq]
      exact (Measurable.ite (isOpen_lt continuous_const continuous_norm).measurableSet hm1
        measurable_const).aestronglyMeasurable
    have hψ_tend : Tendsto ψ_k atTop (𝓝 (ψ : W1p volume ⊤ 1)) :=
      W1p.tendsto_normedBumpL (by norm_num) (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) _
    obtain ⟨hval_tend, hgrad_tend⟩ := W1p.tendsto_iff_value_gradient.mp hψ_tend
    have hlhs_conv := tendsto_integral_mul_bdd_of_L1 (μ := μ_top)
      (hsrc_meas_ball.mono_measure hvol_top.le) (hsrc_ae_bdd.filter_mono hae_top_rev)
      (g_k := fun k ↦ W1p.value (ψ_k k)) (g := W1p.value (ψ : W1p volume ⊤ 1))
      hval_tend (fun k ↦ (hψ_k_val_supp k).filter_mono hae_top_rev)
      (hψ_val_supp₁.filter_mono hae_top_rev)
    have hrhs_conv := tendsto_integral_inner_bdd_of_L1 (μ := μ_top)
      (hV_meas.mono_measure hvol_top.le) hV_bdd
      (g_k := fun k ↦ W1p.gradient (ψ_k k)) (g := W1p.gradient (ψ : W1p volume ⊤ 1))
      hgrad_tend (fun k ↦ (hψ_k_grad_supp k).filter_mono hae_top_rev)
      (hψ_grad_supp₁.filter_mono hae_top_rev)
    have h_k_ineq_top : ∀ k : ℕ,
        ∫ x, (c x * |u x| ^ (p - 1)) * W1p.value (ψ_k k) x ∂μ_top ≤
          -∫ x, inner ℝ (V x) (W1p.gradient (ψ_k k) x) ∂μ_top := fun k ↦ by
      simpa only [μ_top, hvol_top] using h_k_ineq k
    have h_final := le_of_tendsto_of_tendsto hlhs_conv hrhs_conv (.of_forall h_k_ineq_top)
    simpa only [μ_top, hvol_top, setIntegral_univ] using h_final

/-- Constructs a nontrivial nonnegative weak supersolution $u(x) = w(|x|)\,\mathbf{1}_{|x|>r_0}$
of $\mathcal{L}_\varphi u \ge c(x)|u|^{p-1}$ in $\mathbb{R}^n$ from radial $C^1$ profile data
$(w, w')$ and flux $v(r) = \varphi(w'(r))$. -/
theorem isWeakPhiSuperSol_radial_of_cutoff {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 < p)
    {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (w w' v v' : ℝ → ℝ)
    (hw_r₀ : w r₀ = 0)
    (hw_cont : ContinuousOn w (Ioi 0))
    (hw_deriv : ∀ r > 0, HasDerivAt w (w' r) r)
    (hw'_cont : ContinuousOn w' (Ioi 0))
    (hw'_pos : ∀ r > 0, 0 < w' r)
    (hv_eq : ∀ r ≥ r₀, v r = φ (w' r))
    (hv_deriv : ∀ r > r₀, HasDerivAt v (v' r) r)
    (hv'_bdd : ∀ R > r₀, ∃ M : ℝ, ∀ r ∈ Ioc r₀ R, |v' r| ≤ M)
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc_loc : MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (⊤ : ENNReal) c)
    (hc_nn : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ c x)
    (hpde : ∀ r > r₀, ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = r →
      c x * (w r) ^ (p - 1) ≤ v' r + ((n : ℝ) - 1) / r * v r) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if r₀ < ‖x‖ then w ‖x‖ else 0
    let gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ if r₀ < ‖x‖ then w' ‖x‖ • (‖x‖⁻¹ • x) else 0
    IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) φ
      (fun x t ↦ c x * |t| ^ (p - 1)) u gradU ∧
      (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ u x) ∧
      ¬ (u =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] 0) := by
  intro u gradU
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw_mono : StrictMonoOn w (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hw_cont fun r hr ↦ by
      rw [interior_Ioi] at hr; rw [(hw_deriv r hr).deriv]; exact hw'_pos r hr
  have hw_pos : ∀ {r : ℝ}, r₀ < r → 0 < w r := fun {r} hr ↦ by
    rw [← hw_r₀]; exact hw_mono hr₀ (hr₀.trans hr) hr
  have hu_nn : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ u x := fun x ↦ by
    dsimp only [u]; split_ifs with hx
    · exact (hw_pos hx).le
    · exact le_rfl
  obtain ⟨hu_memW11, hu_cont⟩ :=
    memW11loc_radial_of_cutoff hr₀ w w' hw_r₀ hw_cont hw_deriv hw'_cont hw'_pos
  have hu_memLpinf : MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (⊤ : ENNReal) u := by
    intro R _
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
        hu_cont.continuousOn
    refine memLp_top_of_bound hu_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem
      ((omegaBall (n := n) (⊤ : Opens (EuclideanSpace ℝ (Fin n))) R).isOpen.measurableSet)]
      with x hx
    exact hM x (Metric.ball_subset_closedBall hx.2)
  have hgradU_meas : Measurable gradU := by
    have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        w' (max ‖x‖ (r₀ / 8)) • ((max ‖x‖ (r₀ / 8))⁻¹ • x)) :=
      ((hw'_cont.comp_continuous (continuous_norm.max continuous_const) fun x ↦
        mem_Ioi.mpr (lt_of_lt_of_le (by positivity) (le_max_right _ _))).smul
        (((continuous_norm.max continuous_const).inv₀ fun x ↦
          (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne').smul continuous_id)).measurable
    have heq : gradU = fun x ↦
        if r₀ < ‖x‖ then w' (max ‖x‖ (r₀ / 8)) • ((max ‖x‖ (r₀ / 8))⁻¹ • x) else 0 := by
      ext x; dsimp only [gradU]; split_ifs with hx
      · rw [max_eq_left (by linarith)]
      · rfl
    rw [heq]
    exact Measurable.ite (isOpen_lt continuous_const continuous_norm).measurableSet hm1
      measurable_const
  have hsrc_mem : MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1
      (fun x ↦ c x * |u x| ^ (p - 1)) := by
    intro R hr
    rw [memLp_one_iff_integrable]
    have hpow_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ |u x| ^ (p - 1)) :=
      (continuous_abs.comp hu_cont).rpow_const fun _ ↦ Or.inr hp1.le
    obtain ⟨M_u, hM_u⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
        hpow_cont.continuousOn
    have hc_top : MemLp c ⊤
        (volume.restrict (((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) ∩ Metric.ball 0 R)) :=
      hc_loc R hr
    have htop_ne : eLpNormEssSup c
        (volume.restrict (((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) ∩ Metric.ball 0 R)) ≠
        ⊤ := by
      rw [← eLpNorm_exponent_top hc_top.aestronglyMeasurable]; exact hc_top.eLpNorm_lt_top.ne
    set M_c := (eLpNormEssSup c
      (volume.restrict
        (((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) ∩ Metric.ball 0 R))).toReal
    have hball_fin :
        volume (((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) ∩
          Metric.ball 0 R) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt
        (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin n))))).ne
    refine (integrableOn_const (C := M_c * M_u) (hs := hball_fin)).mono'
      (hc_top.aestronglyMeasurable.mul hpow_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_le_eLpNormEssSup (f := c)
      (μ := volume.restrict
        (((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) ∩ Metric.ball 0 R)),
      ae_restrict_mem ((omegaBall (n := n) ⊤ R).isOpen.measurableSet)] with x hcx hx
    rw [norm_mul]
    have hcx_le : ‖c x‖ ≤ M_c := by
      rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
      exact ENNReal.toReal_mono htop_ne hcx
    exact mul_le_mul hcx_le (hM_u x (Metric.ball_subset_closedBall hx.2))
      (norm_nonneg _) ENNReal.toReal_nonneg
  have hφ_ext_cont : Continuous (fun t : ℝ ↦ φ (max t 0)) :=
    hφ.continuousOn_Ici.comp_continuous (continuous_id.max continuous_const)
      fun t ↦ mem_Ici.mpr (le_max_right t 0)
  have hgrad_mem : MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1
      (fun x ↦ φ ‖gradU x‖ * ‖gradU x‖) := by
    intro R _
    rw [memLp_one_iff_integrable]
    have hw'_ext_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ w' (max ‖x‖ r₀)) :=
      hw'_cont.comp_continuous (continuous_norm.max continuous_const)
        fun x ↦ mem_Ioi.mpr (lt_of_lt_of_le hr₀ (le_max_right _ _))
    obtain ⟨M_g, hM_g⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
        hw'_ext_cont.continuousOn
    have hM_g_nn : 0 ≤ M_g :=
      (norm_nonneg _).trans (hM_g 0 (Metric.mem_closedBall_self (by positivity)))
    have hmeas : AEStronglyMeasurable (fun x ↦ φ ‖gradU x‖ * ‖gradU x‖)
        (volume.restrict
          (((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) ∩ Metric.ball 0 R)) := by
      have heq : (fun x ↦ φ ‖gradU x‖ * ‖gradU x‖) =
          fun x ↦ φ (max ‖gradU x‖ 0) * ‖gradU x‖ := by
        ext x; rw [max_eq_left (norm_nonneg _)]
      rw [heq]
      exact ((hφ_ext_cont.measurable.comp hgradU_meas.norm).mul
        hgradU_meas.norm).aestronglyMeasurable
    have hball_fin :
        volume (((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) ∩
          Metric.ball 0 R) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt
        (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin n))))).ne
    refine (integrableOn_const (C := φ M_g * M_g) (hs := hball_fin)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem
      ((omegaBall (n := n) ⊤ R).isOpen.measurableSet)] with x hx
    have hgn : ‖gradU x‖ ≤ M_g := by
      dsimp only [gradU]; split_ifs with hgt
      · have hx_pos : 0 < ‖x‖ := hr₀.trans hgt
        have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
            inv_mul_cancel₀ hx_pos.ne']
        rw [norm_smul, hunit, mul_one, Real.norm_of_nonneg (hw'_pos ‖x‖ hx_pos).le]
        have h1 := hM_g x (Metric.ball_subset_closedBall hx.2)
        rw [max_eq_left hgt.le, Real.norm_of_nonneg (hw'_pos ‖x‖ hx_pos).le] at h1
        exact h1
      · rw [norm_zero]; exact hM_g_nn
    have hφ_le : φ ‖gradU x‖ ≤ φ M_g :=
      hφ.strictMonoOn_Ici.monotoneOn (mem_Ici.mpr (norm_nonneg _)) (mem_Ici.mpr hM_g_nn) hgn
    rw [Real.norm_of_nonneg (mul_nonneg (hφ.map_nonneg (norm_nonneg _)) (norm_nonneg _))]
    exact mul_le_mul hφ_le hgn (norm_nonneg _) (hφ.map_nonneg hM_g_nn)
  let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ phiLaplaceVec φ (gradU x)
  have hV_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      V x = if r₀ < ‖x‖ then v ‖x‖ • (‖x‖⁻¹ • x) else 0 := fun x ↦ by
    dsimp only [V, gradU]; split_ifs with hx
    · have hx_pos : 0 < ‖x‖ := hr₀.trans hx
      have hw'_p : 0 < w' ‖x‖ := hw'_pos ‖x‖ hx_pos
      have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have hgn : ‖w' ‖x‖ • (‖x‖⁻¹ • x)‖ = w' ‖x‖ := by
        rw [norm_smul, hunit, mul_one, Real.norm_of_nonneg hw'_p.le]
      rw [phiLaplaceVec_def, hgn, smul_smul, div_mul_cancel₀ _ hw'_p.ne', hv_eq ‖x‖ hx.le]
    · rw [phiLaplaceVec_zero]
  have hv_cont_max : Continuous (fun r : ℝ ↦ v (max r r₀)) := by
    have heq : (fun r : ℝ ↦ v (max r r₀)) = fun r ↦ φ (max (w' (max r r₀)) 0) := by
      ext r
      rw [hv_eq (max r r₀) (le_max_right r r₀),
        max_eq_left (hw'_pos (max r r₀) (lt_of_lt_of_le hr₀ (le_max_right r r₀))).le]
    rw [heq]
    exact hφ_ext_cont.comp (hw'_cont.comp_continuous (continuous_id.max continuous_const)
      fun r ↦ mem_Ioi.mpr (lt_of_lt_of_le hr₀ (le_max_right r r₀)))
  have hv_pos_ge : ∀ {r : ℝ}, r₀ ≤ r → 0 < v r := fun {r} hr ↦ by
    rw [hv_eq r hr]; exact hφ.map_pos (hw'_pos r (hr₀.trans_le hr))
  have h_smooth : ∀ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      (∀ x, 0 ≤ (η : _ → ℝ) x) →
      ∫ x, (c x * |u x| ^ (p - 1)) * (η : _ → ℝ) x ∂volume ≤
        -∫ x, inner ℝ (V x) (∇ (η : _ → ℝ) x) ∂volume := fun η hη_nn ↦
    radialCutoff_smooth_test_ineq hp hr₀ w v v' hw_pos hv_deriv hv'_bdd hv_cont_max hv_pos_ge
      hc_nn hpde hsrc_mem V hV_eq η hη_nn
  have hsuper : IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) φ
      (fun x t ↦ c x * |t| ^ (p - 1)) u gradU :=
    radialCutoff_super_of_smooth hp hr₀ v hv_cont_max hc_loc u gradU hu_cont hu_memW11
      hu_memLpinf hsrc_mem hgrad_mem hV_eq h_smooth
  refine ⟨hsuper, hu_nn, ?_⟩
  intro hu0
  have hu0' : u =ᵐ[volume] 0 := by simpa using hu0
  have hvol0 : volume {x : EuclideanSpace ℝ (Fin n) | 0 < u x} = 0 :=
    measure_mono_null (fun x (hx : 0 < u x) ↦ hx.ne')
      (ae_iff.mp (hu0'.mono fun x hx ↦ by simpa [Pi.zero_apply] using hx))
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  set x₀ : EuclideanSpace ℝ (Fin n) := (r₀ + 1) • EuclideanSpace.single i0 1
  have hx₀_norm : ‖x₀‖ = r₀ + 1 := by
    dsimp only [x₀]
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
  have hx₀_mem : 0 < u x₀ := by
    dsimp only [u]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : r₀ < ‖x₀‖) h, hx₀_norm]
    exact hw_pos (by linarith)
  exact ((isOpen_lt continuous_const hu_cont).measure_ne_zero volume ⟨x₀, hx₀_mem⟩) hvol0

end RadialCutoffSupersol

end Papers.arxiv_2212_13493
