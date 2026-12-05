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

public import Papers.arxiv_2212_13493.RadialBarrierSol

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial Cutoff Sobolev Regularity and $L^1$-Convergence Helpers

Provides local $W^{1,1}$ regularity and $L^1$-dominated-convergence helpers used by
`Papers.«arxiv-2212.13493».isWeakPhiSuperSol_radial_of_cutoff` (`arXiv:2212.13493`, Section 2).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2212_13493

open TauCeti

section RadialCutoffHelpers

private noncomputable def w11SmoothStep (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (t - 1 / 4))

private theorem contDiff_w11SmoothStep : ContDiff ℝ (↑(⊤ : ℕ∞)) w11SmoothStep :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem w11SmoothStep_nonneg (t : ℝ) : 0 ≤ w11SmoothStep t :=
  Real.smoothTransition.nonneg _

private theorem w11SmoothStep_of_le {t : ℝ} (ht : t ≤ 1 / 4) : w11SmoothStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem w11SmoothStep_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : w11SmoothStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Trace of a rank-one continuous linear map `L.smulRight v` in finite-dimensional Euclidean
space equals `L v`. -/
theorem trace_smulRight_apply {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) ((L.smulRight v).toLinearMap) = L v := by
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
    real_inner_smul_right, mul_comm (L _)]
  have hsum : ∑ i, inner ℝ (b i) v * L (b i) = L (∑ i, inner ℝ (b i) v • b i) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  have hrepr : ∑ i, inner ℝ (b i) v • b i = v := by
    simpa [OrthonormalBasis.repr_apply_apply] using b.sum_repr v
  rw [hsum, hrepr]

/-- Global `LocallyLipschitzOn` criterion on `univ` from everywhere Fréchet differentiability and
ball-uniform derivative bounds. -/
theorem locallyLipschitzOn_of_ball_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E → E →L[ℝ] F}
    (hderiv : ∀ x : E, HasFDerivAt f (f' x) x)
    (hbdd : ∀ R > 0, ∃ C : ℝ≥0, ∀ x ∈ Metric.ball (0 : E) R, ‖f' x‖₊ ≤ C) :
    LocallyLipschitzOn (Set.univ : Set E) f := by
  intro x _
  obtain ⟨C, hC⟩ := hbdd (‖x‖ + 1) (by positivity)
  refine ⟨C, Metric.ball (0 : E) (‖x‖ + 1), ?_, ?_⟩
  · exact nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
      (show x ∈ Metric.ball (0 : E) (‖x‖ + 1) by rw [Metric.mem_ball, dist_zero_right]; linarith))
  · refine (convex_ball (0 : E) (‖x‖ + 1)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y _ ↦ (hderiv y).differentiableAt) (fun y hy ↦ ?_)
    rw [(hderiv y).fderiv]
    exact hC y hy

/-- Pairing an $L^1$-convergent sequence supported in `K` against an essentially bounded scalar
weight `a` on `K`. -/
theorem tendsto_integral_mul_bdd_of_L1 {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {K : Set E} {a : E → ℝ} {B : ℝ}
    (ha_meas : AEStronglyMeasurable (K.indicator a) μ)
    (ha_bdd : ∀ᵐ x ∂μ, x ∈ K → ‖a x‖ ≤ B)
    {g_k : ℕ → Lp ℝ 1 μ} {g : Lp ℝ 1 μ}
    (hg_tend : Tendsto g_k atTop (𝓝 g))
    (hk_supp : ∀ k, ∀ᵐ x ∂μ, x ∉ K → g_k k x = 0)
    (hg_supp : ∀ᵐ x ∂μ, x ∉ K → g x = 0) :
    Tendsto (fun k ↦ ∫ x, a x * g_k k x ∂μ) atTop (𝓝 (∫ x, a x * g x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_tend : Tendsto (fun k ↦ B * ‖g_k k - g‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ ‖g_k k - g‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hg_tend
    simpa [mul_zero] using h0.const_mul B
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hnorm_tend
  have hint_prod : ∀ {h : Lp ℝ 1 μ}, (∀ᵐ x ∂μ, x ∉ K → h x = 0) →
      Integrable (fun x ↦ a x * h x) μ := fun {h} hh_supp ↦ by
    refine ((memLp_one_iff_integrable.mp (Lp.memLp h)).norm.const_mul B).mono'
      ((ha_meas.mul (Lp.aestronglyMeasurable h)).congr ?_) ?_
    · filter_upwards [hh_supp] with x hx
      by_cases hxK : x ∈ K
      · rw [Pi.mul_apply, Set.indicator_of_mem hxK]
      · rw [Pi.mul_apply, Set.indicator_of_notMem hxK, hx hxK, mul_zero, mul_zero]
    · filter_upwards [ha_bdd, hh_supp] with x hbdd hx
      rw [norm_mul]
      by_cases hxK : x ∈ K
      · exact mul_le_mul_of_nonneg_right (hbdd hxK) (norm_nonneg _)
      · rw [hx hxK, norm_zero, mul_zero, mul_zero]
  have hnorm_int : Integrable (fun x ↦ B * ‖g_k k x - g x‖) μ :=
    ((memLp_one_iff_integrable.mp (Lp.memLp (g_k k - g))).norm.const_mul B).congr
      ((Lp.coeFn_sub (g_k k) g).mono fun x hx ↦ by simp only [hx, Pi.sub_apply])
  have hint_diff : Integrable (fun x ↦ a x * (g_k k x - g x)) μ := by
    refine hnorm_int.mono'
      ((ha_meas.mul ((Lp.aestronglyMeasurable (g_k k)).sub (Lp.aestronglyMeasurable g))).congr ?_)
      ?_
    · filter_upwards [hk_supp k, hg_supp] with x hk hg
      by_cases hxK : x ∈ K
      · rw [Pi.mul_apply, Pi.sub_apply, Set.indicator_of_mem hxK]
      · rw [Pi.mul_apply, Pi.sub_apply, Set.indicator_of_notMem hxK, hk hxK, hg hxK,
          sub_zero, mul_zero, mul_zero]
    · filter_upwards [ha_bdd, hk_supp k, hg_supp] with x hbdd hk hg
      rw [norm_mul]
      by_cases hxK : x ∈ K
      · exact mul_le_mul_of_nonneg_right (hbdd hxK) (norm_nonneg _)
      · rw [hk hxK, hg hxK, sub_zero, norm_zero, mul_zero, mul_zero]
  have hsub_eq : (∫ x, a x * g_k k x ∂μ) - (∫ x, a x * g x ∂μ) =
      ∫ x, a x * (g_k k x - g x) ∂μ := by
    rw [← integral_sub (hint_prod (hk_supp k)) (hint_prod hg_supp)]
    exact integral_congr_ae (.of_forall fun x ↦ (mul_sub _ _ _).symm)
  rw [Real.norm_eq_abs, hsub_eq, ← Real.norm_eq_abs]
  have hle1 : ‖∫ x, a x * (g_k k x - g x) ∂μ‖ ≤ ∫ x, B * ‖g_k k x - g x‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint_diff.norm hnorm_int ?_)
    filter_upwards [ha_bdd, hk_supp k, hg_supp] with x hbdd hk hg
    rw [norm_mul]
    by_cases hxK : x ∈ K
    · exact mul_le_mul_of_nonneg_right (hbdd hxK) (norm_nonneg _)
    · rw [hk hxK, hg hxK, sub_zero, norm_zero, mul_zero, mul_zero]
  have hnorm_lp : ∫ x, ‖g_k k x - g x‖ ∂μ = ‖g_k k - g‖ := by
    have hcongr : ∫ x, ‖g_k k x - g x‖ ∂μ = ∫ x, ‖(g_k k - g) x‖ ∂μ :=
      integral_congr_ae ((Lp.coeFn_sub (g_k k) g).mono fun x hx ↦ by simp only [hx, Pi.sub_apply])
    rw [hcongr, integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  rw [integral_const_mul, hnorm_lp] at hle1
  exact hle1

/-- Pairing an $L^1$-convergent vector field sequence supported in `K` against a bounded vector
field `V` on `K`. -/
theorem tendsto_integral_inner_bdd_of_L1 {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure E} {K : Set E} {V : E → E} {B : ℝ}
    (hV_meas : AEStronglyMeasurable V μ)
    (hV_bdd : ∀ x ∈ K, ‖V x‖ ≤ B)
    {g_k : ℕ → Lp E 1 μ} {g : Lp E 1 μ}
    (hg_tend : Tendsto g_k atTop (𝓝 g))
    (hk_supp : ∀ k, ∀ᵐ x ∂μ, x ∉ K → g_k k x = 0)
    (hg_supp : ∀ᵐ x ∂μ, x ∉ K → g x = 0) :
    Tendsto (fun k ↦ -∫ x, inner ℝ (V x) (g_k k x) ∂μ) atTop
      (𝓝 (-∫ x, inner ℝ (V x) (g x) ∂μ)) := by
  refine Filter.Tendsto.neg ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_tend : Tendsto (fun k ↦ B * ‖g_k k - g‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ ‖g_k k - g‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hg_tend
    simpa [mul_zero] using h0.const_mul B
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hnorm_tend
  have hint_prod : ∀ {h : Lp E 1 μ}, (∀ᵐ x ∂μ, x ∉ K → h x = 0) →
      Integrable (fun x ↦ inner ℝ (V x) (h x)) μ := fun {h} hh_supp ↦ by
    refine ((memLp_one_iff_integrable.mp (Lp.memLp h)).norm.const_mul B).mono'
      (hV_meas.inner (Lp.aestronglyMeasurable h)) ?_
    filter_upwards [hh_supp] with x hx
    by_cases hxK : x ∈ K
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hV_bdd x hxK)
        (norm_nonneg _))
    · rw [hx hxK, inner_zero_right, norm_zero, norm_zero, mul_zero]
  have hnorm_int : Integrable (fun x ↦ B * ‖g_k k x - g x‖) μ :=
    ((memLp_one_iff_integrable.mp (Lp.memLp (g_k k - g))).norm.const_mul B).congr
      ((Lp.coeFn_sub (g_k k) g).mono fun x hx ↦ by simp only [hx, Pi.sub_apply])
  have hint_diff : Integrable (fun x ↦ inner ℝ (V x) (g_k k x - g x)) μ := by
    refine hnorm_int.mono'
      (hV_meas.inner ((Lp.aestronglyMeasurable (g_k k)).sub (Lp.aestronglyMeasurable g))) ?_
    filter_upwards [hk_supp k, hg_supp] with x hk hg
    by_cases hxK : x ∈ K
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hV_bdd x hxK)
        (norm_nonneg _))
    · rw [hk hxK, hg hxK, sub_zero, inner_zero_right, norm_zero, norm_zero, mul_zero]
  have hsub_eq : (∫ x, inner ℝ (V x) (g_k k x) ∂μ) - (∫ x, inner ℝ (V x) (g x) ∂μ) =
      ∫ x, inner ℝ (V x) (g_k k x - g x) ∂μ := by
    rw [← integral_sub (hint_prod (hk_supp k)) (hint_prod hg_supp)]
    exact integral_congr_ae (.of_forall fun x ↦ (inner_sub_right _ _ _).symm)
  rw [Real.norm_eq_abs, hsub_eq, ← Real.norm_eq_abs]
  have hle1 : ‖∫ x, inner ℝ (V x) (g_k k x - g x) ∂μ‖ ≤ ∫ x, B * ‖g_k k x - g x‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint_diff.norm hnorm_int ?_)
    filter_upwards [hk_supp k, hg_supp] with x hk hg
    by_cases hxK : x ∈ K
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hV_bdd x hxK)
        (norm_nonneg _))
    · rw [hk hxK, hg hxK, sub_zero, norm_zero, mul_zero, inner_zero_right, norm_zero]
  have hnorm_lp : ∫ x, ‖g_k k x - g x‖ ∂μ = ‖g_k k - g‖ := by
    have hcongr : ∫ x, ‖g_k k x - g x‖ ∂μ = ∫ x, ‖(g_k k - g) x‖ ∂μ :=
      integral_congr_ae ((Lp.coeFn_sub (g_k k) g).mono fun x hx ↦ by simp only [hx, Pi.sub_apply])
    rw [hcongr, integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  rw [integral_const_mul, hnorm_lp] at hle1
  exact hle1

/-- Global $W_{1,\mathrm{loc}}^1(\mathbb{R}^n)$ membership and continuity of the zero-extended
radial cutoff function $u(x) = w(|x|)\,\mathbf{1}_{|x| > r_0}$. -/
theorem memW11loc_radial_of_cutoff {n : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (w w' : ℝ → ℝ) (hw_r₀ : w r₀ = 0)
    (hw_cont : ContinuousOn w (Ioi 0)) (hw_deriv : ∀ r > 0, HasDerivAt w (w' r) r)
    (hw'_cont : ContinuousOn w' (Ioi 0)) (hw'_pos : ∀ r > 0, 0 < w' r) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if r₀ < ‖x‖ then w ‖x‖ else 0
    let gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ if r₀ < ‖x‖ then w' ‖x‖ • (‖x‖⁻¹ • x) else 0
    MemW11loc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) u gradU ∧ Continuous u := by
  intro u gradU
  have hw_mono : StrictMonoOn w (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hw_cont fun r hr ↦ by
      rw [interior_Ioi] at hr; rw [(hw_deriv r hr).deriv]; exact hw'_pos r hr
  have hw_pos : ∀ {r : ℝ}, r₀ < r → 0 < w r := fun {r} hr ↦ by
    rw [← hw_r₀]; exact hw_mono hr₀ (hr₀.trans hr) hr
  have hw_nonpos : ∀ {r : ℝ}, 0 < r → r ≤ r₀ → w r ≤ 0 := fun {r} hr_pos hr_le ↦ by
    rw [← hw_r₀]; exact hw_mono.monotoneOn hr_pos hr₀ hr_le
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ w11SmoothStep (‖x‖ / r₀) * w (max ‖x‖ (r₀ / 8))
  let g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    if r₀ / 8 < ‖x‖ then
      (deriv w11SmoothStep (‖x‖ / r₀) * r₀⁻¹ * w ‖x‖ +
        w11SmoothStep (‖x‖ / r₀) * w' ‖x‖) • (‖x‖⁻¹ • x)
    else 0
  have hg₀_deriv : ∀ x : EuclideanSpace ℝ (Fin n), HasFDerivAt u₀ (innerSL ℝ (g₀ x)) x := by
    intro x
    rcases lt_or_ge ‖x‖ (r₀ / 4) with hx_lt | hx_ge
    · have hg0 : g₀ x = 0 := by
        dsimp only [g₀]; split_ifs with hgt
        · have hlt : ‖x‖ / r₀ < 1 / 4 := (div_lt_iff₀ hr₀).mpr (by linarith)
          have h_ev : w11SmoothStep =ᶠ[𝓝 (‖x‖ / r₀)] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds hlt] with s hs
            exact w11SmoothStep_of_le (le_of_lt (mem_Iio.mp hs))
          have hstep0 : w11SmoothStep (‖x‖ / r₀) = 0 := w11SmoothStep_of_le hlt.le
          have hd0 : deriv w11SmoothStep (‖x‖ / r₀) = 0 := by rw [h_ev.deriv_eq, deriv_const]
          simp [hstep0, hd0]
        · rfl
      rw [hg0, map_zero]
      refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx_lt] with y hy
      dsimp only [u₀]
      rw [w11SmoothStep_of_le ((div_le_iff₀ hr₀).mpr (by linarith)), zero_mul]
    · have hx_gt : r₀ / 8 < ‖x‖ := by linarith
      have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have h_step : HasDerivAt (fun r ↦ w11SmoothStep (r / r₀))
          (deriv w11SmoothStep (‖x‖ / r₀) * r₀⁻¹) ‖x‖ := by
        have hd1 : HasDerivAt w11SmoothStep (deriv w11SmoothStep (‖x‖ / r₀)) (‖x‖ / r₀) :=
          ((contDiff_w11SmoothStep.differentiable (by simp)).differentiableAt).hasDerivAt
        have hd2 := hd1.comp ‖x‖ ((hasDerivAt_id ‖x‖).div_const r₀)
        simpa only [Function.comp_def, id_eq, one_div] using hd2
      have h_prod : HasDerivAt (fun r ↦ w11SmoothStep (r / r₀) * w r)
          (deriv w11SmoothStep (‖x‖ / r₀) * r₀⁻¹ * w ‖x‖ +
            w11SmoothStep (‖x‖ / r₀) * w' ‖x‖) ‖x‖ :=
        h_step.mul (hw_deriv ‖x‖ (by linarith))
      have h_comp := h_prod.comp_hasFDerivAt x (hasFDerivAt_norm_radial hx_ne)
      have hg_eq : g₀ x = (deriv w11SmoothStep (‖x‖ / r₀) * r₀⁻¹ * w ‖x‖ +
          w11SmoothStep (‖x‖ / r₀) * w' ‖x‖) • (‖x‖⁻¹ • x) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hx_gt h
      rw [hg_eq, map_smul, map_smul]
      refine h_comp.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx_gt] with y hy
      dsimp only [u₀, Function.comp_apply]
      rw [max_eq_left hy.le]
  have hg₀_cont : Continuous g₀ := by
    have heq : g₀ = fun x ↦
        (deriv w11SmoothStep (‖x‖ / r₀) * r₀⁻¹ * w (max ‖x‖ (r₀ / 8)) +
          w11SmoothStep (‖x‖ / r₀) * w' (max ‖x‖ (r₀ / 8))) • ((max ‖x‖ (r₀ / 8))⁻¹ • x) := by
      ext x; dsimp only [g₀]; split_ifs with hgt
      · rw [max_eq_left hgt.le]
      · have hle : ‖x‖ / r₀ ≤ 1 / 4 := (div_le_iff₀ hr₀).mpr (by linarith [not_lt.mp hgt])
        have hlt : ‖x‖ / r₀ < 1 / 4 := (div_lt_iff₀ hr₀).mpr (by linarith [not_lt.mp hgt])
        have hstep0 : w11SmoothStep (‖x‖ / r₀) = 0 := w11SmoothStep_of_le hle
        have hd0 : deriv w11SmoothStep (‖x‖ / r₀) = 0 := by
          rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (0 : ℝ)) ?_, deriv_const]
          filter_upwards [Iio_mem_nhds hlt] with s hs
          exact w11SmoothStep_of_le (le_of_lt (mem_Iio.mp hs))
        simp [hstep0, hd0]
    rw [heq]
    have hmax_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ max ‖x‖ (r₀ / 8)) :=
      continuous_norm.max continuous_const
    have hmax_pos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < max ‖x‖ (r₀ / 8) :=
      fun x ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hd_cont : Continuous (deriv w11SmoothStep) :=
      (contDiff_one_iff_deriv.mp (contDiff_w11SmoothStep.of_le (by simp))).2
    exact ((((hd_cont.comp (continuous_norm.div_const r₀)).mul continuous_const).mul
      (hw_cont.comp_continuous hmax_cont fun x ↦ mem_Ioi.mpr (hmax_pos x))).add
      ((contDiff_w11SmoothStep.continuous.comp (continuous_norm.div_const r₀)).mul
      (hw'_cont.comp_continuous hmax_cont fun x ↦ mem_Ioi.mpr (hmax_pos x)))).smul
      ((hmax_cont.inv₀ fun x ↦ (hmax_pos x).ne').smul continuous_id)
  have hu₀_pos_iff : ∀ x : EuclideanSpace ℝ (Fin n), 0 < u₀ x ↔ r₀ < ‖x‖ := fun x ↦ by
    dsimp only [u₀]; constructor
    · intro h; by_contra! hle
      rcases le_or_gt ‖x‖ (r₀ / 4) with h4 | h4
      · rw [w11SmoothStep_of_le ((div_le_iff₀ hr₀).mpr (by linarith)), zero_mul] at h; linarith
      · rw [max_eq_left (by linarith)] at h
        have h1 : w11SmoothStep (‖x‖ / r₀) * w ‖x‖ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (w11SmoothStep_nonneg _) (hw_nonpos (by linarith) hle)
        linarith
    · intro hgt
      have h_ge : 3 / 4 ≤ ‖x‖ / r₀ := (le_div_iff₀ hr₀).mpr (by linarith)
      rw [w11SmoothStep_of_ge h_ge, one_mul, max_eq_left (by linarith)]
      exact hw_pos hgt
  have hu₀_max_eq : ∀ x : EuclideanSpace ℝ (Fin n), max (u₀ x) 0 = u x := fun x ↦ by
    by_cases hx : r₀ < ‖x‖
    · have hu_pos : 0 < u₀ x := (hu₀_pos_iff x).mpr hx
      have h_ge : 3 / 4 ≤ ‖x‖ / r₀ := (le_div_iff₀ hr₀).mpr (by linarith)
      rw [max_eq_left hu_pos.le]
      dsimp only [u, u₀]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, w11SmoothStep_of_ge h_ge, one_mul,
        max_eq_left (by linarith)]
    · have hu_nonpos : u₀ x ≤ 0 := not_lt.mp ((hu₀_pos_iff x).not.mpr hx)
      rw [max_eq_right hu_nonpos]
      dsimp only [u]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  have hu₀_cont : Continuous u₀ := by
    refine (contDiff_w11SmoothStep.continuous.comp (continuous_norm.div_const r₀)).mul ?_
    exact hw_cont.comp_continuous (continuous_norm.max continuous_const)
      fun x ↦ mem_Ioi.mpr (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  refine ⟨fun R _ ↦ ?_, ?_⟩
  · have hu₀_mem : MemLp u₀ 1
        (volume.restrict (omegaBall (⊤ : Opens (EuclideanSpace ℝ (Fin n))) R)) :=
      memLp_one_iff_integrable.mpr
        ((hu₀_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
          fun _ hx ↦ Metric.ball_subset_closedBall hx.2)
    have hg₀_mem : MemLp (fun x ↦ innerSL ℝ (g₀ x)) 1
        (volume.restrict (omegaBall (⊤ : Opens (EuclideanSpace ℝ (Fin n))) R)) := by
      have hc_clm : Continuous (fun x ↦ innerSL ℝ (g₀ x)) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp hg₀_cont
      exact memLp_one_iff_integrable.mpr
        ((hc_clm.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
          fun _ hx ↦ Metric.ball_subset_closedBall hx.2)
    have hu₀_lip : LocallyLipschitzOn (Set.univ : Set (EuclideanSpace ℝ (Fin n))) u₀ := by
      refine locallyLipschitzOn_of_ball_hasFDerivAt hg₀_deriv fun R' hR' ↦ ?_
      obtain ⟨M, hM⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R').exists_bound_of_continuousOn
          hg₀_cont.continuousOn
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self hR'.le))
      refine ⟨M.toNNReal, fun x hx ↦ ?_⟩
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM0, innerSL_apply_norm]
      exact hM x (Metric.ball_subset_closedBall hx)
    have hweak : HasWeakFDerivOn volume (omegaBall (⊤ : Opens (EuclideanSpace ℝ (Fin n))) R)
        u₀ (fun x ↦ innerSL ℝ (g₀ x)) :=
      (hu₀_lip.mono (subset_univ _)).hasWeakFDerivOn (.of_forall fun x _ ↦ hg₀_deriv x)
    obtain ⟨w₀, hw₀_val, hw₀_grad⟩ :=
      W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu₀_mem hg₀_mem hweak
    refine ⟨W1p.posPart (by norm_num) w₀, ?_, ?_⟩
    · rw [W1p.value_posPart]
      filter_upwards [Lp.coeFn_posPart (W1p.value w₀), hw₀_val] with x h1 h2
      rw [h1, h2, hu₀_max_eq]
    · filter_upwards [W1p.gradient_posPart_ae (by norm_num) w₀, hw₀_val, hw₀_grad]
        with x h1 h2 h3
      rw [h1]
      by_cases hx : r₀ < ‖x‖
      · have hw₀_pos : 0 < W1p.value w₀ x := by rw [h2]; exact (hu₀_pos_iff x).mpr hx
        rw [Set.indicator_of_mem (by simpa using hw₀_pos), h3]
        dsimp only [g₀, gradU]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : r₀ / 8 < ‖x‖) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hx h]
        have h_gt34 : 3 / 4 < ‖x‖ / r₀ := (lt_div_iff₀ hr₀).mpr (by linarith)
        have hd0 : deriv w11SmoothStep (‖x‖ / r₀) = 0 := by
          rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (1 : ℝ)) ?_, deriv_const]
          filter_upwards [Ioi_mem_nhds h_gt34] with s hs
          exact w11SmoothStep_of_ge (le_of_lt (mem_Ioi.mp hs))
        rw [w11SmoothStep_of_ge h_gt34.le, hd0]
        simp only [zero_mul, zero_add, one_mul]
        refine ext_inner_right ℝ fun z ↦ ?_
        rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]
      · have hw₀_nonpos : ¬ (0 < W1p.value w₀ x) := by
          rw [h2]; exact (hu₀_pos_iff x).not.mpr hx
        rw [Set.indicator_of_notMem (by simpa using hw₀_nonpos)]
        dsimp only [gradU]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  · have heq : u = fun x ↦ max (u₀ x) 0 := funext fun x ↦ (hu₀_max_eq x).symm
    rw [heq]; exact hu₀_cont.max continuous_const

end RadialCutoffHelpers

end Papers.arxiv_2212_13493
