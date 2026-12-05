module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Dugandžija, A. Michelangeli, I.
   Vojnović, "Generalised solutions to linear and non-linear Schr\"{o}dinger-type equations with
   point defect: Colombeau and non-Colombeau regimes", arXiv:2209.07207,
   https://arxiv.org/abs/2209.07207, DOI: https://doi.org/10.1016/j.exmath.2023.125533. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07207.PointInteraction

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cubic Hartree Convolution, Sharp Local Lipschitz Bounds, and `ℝ`-Fréchet Derivative

Spatial Hartree convolution `(w * |u|²)` and cubic nonlinearity `F_w(u) = (w * |u|²) u` on
`L²(ℝ³)` for `arXiv:2209.07207` (`v1`, Sections 2 and 4) under standard Lean axioms:

* `hartreeBilinearConv`, `hartreeConv`, `hartreeNonlinearity`.
* Cubic `L²` bound `norm_hartreeNonlinearity_le` (`main.tex`, lines 925–927) and sharp local
  Lipschitz bound `norm_hartreeNonlinearity_sub_le` (`\label{eq:Qeps}`, `main.tex` line 951).
* Real-inner-product identity `im_inner_hartreeNonlinearity_eq_zero`.
* Continuous `ℝ`-Fréchet derivative `hartreeFDeriv`, `hasFDerivAt_hartreeNonlinearity`, quadratic
  Taylor remainder `norm_hartreeNonlinearity_sub_hartreeFDeriv_le`, and joint continuity
  `continuous_hartreeFDeriv_uncurry`.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_07207

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real

/-- Real-bilinear spatial Hartree convolution `(x ↦ ∫ w(x - y) Re ⟪u(y), v(y)⟫_ℂ dy)`. -/
@[expose] def hartreeBilinearConv (w : R3 → ℝ) (u v : L2R3) (x : R3) : ℝ :=
  ∫ y : R3, w (x - y) * (⟪(u : R3 → ℂ) y, (v : R3 → ℂ) y⟫_ℂ).re

/-- Spatial Hartree convolution potential `(w * |u|²)(x) = ∫ w(x - y) ‖u(y)‖² dy`. -/
@[expose] def hartreeConv (w : R3 → ℝ) (u : L2R3) (x : R3) : ℝ :=
  ∫ y : R3, w (x - y) * ‖(u : R3 → ℂ) y‖ ^ 2

theorem hartreeConv_eq_bilinear (w : R3 → ℝ) (u : L2R3) (x : R3) :
    hartreeConv w u x = hartreeBilinearConv w u u x := by
  dsimp only [hartreeConv, hartreeBilinearConv]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]

private theorem integral_norm_mul_norm_le (u v : L2R3) :
    (∫ y : R3, ‖(u : R3 → ℂ) y‖ * ‖(v : R3 → ℂ) y‖) ≤ ‖u‖ * ‖v‖ := by
  have hmu : MemLp (fun y : R3 ↦ (‖(u : R3 → ℂ) y‖ : ℂ)) 2 MeasureTheory.volume :=
    Complex.ofRealCLM.comp_memLp' (Lp.memLp u).norm
  have hmv : MemLp (fun y : R3 ↦ (‖(v : R3 → ℂ) y‖ : ℂ)) 2 MeasureTheory.volume :=
    Complex.ofRealCLM.comp_memLp' (Lp.memLp v).norm
  set nu : L2R3 := hmu.toLp _
  set nv : L2R3 := hmv.toLp _
  have hnu_sq : ‖nu‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [MeasureTheory.MemLp.norm_toLp_sq, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex,
      L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner u u)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [Complex.norm_real, norm_norm, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hnv_sq : ‖nv‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [MeasureTheory.MemLp.norm_toLp_sq, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex,
      L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner v v)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [Complex.norm_real, norm_norm, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hnu : ‖nu‖ = ‖u‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnu_sq
  have hnv : ‖nv‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnv_sq
  have hinn : (∫ y : R3, ‖(u : R3 → ℂ) y‖ * ‖(v : R3 → ℂ) y‖) = (⟪nu, nv⟫_ℂ).re := by
    rw [L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner nu nv)]
    refine integral_congr_ae ?_
    filter_upwards [hmu.coeFn_toLp, hmv.coeFn_toLp] with y hyu hyv
    change _ = (⟪(nu : R3 → ℂ) y, (nv : R3 → ℂ) y⟫_ℂ).re
    rw [hyu, hyv, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]
  rw [hinn, ← hnu, ← hnv]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm nu nv)

private theorem ae_abs_sub_left_le {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) (x : R3) :
    ∀ᵐ y : R3 ∂MeasureTheory.volume,
      |w (x - y)| ≤ (eLpNorm w ∞ MeasureTheory.volume).toReal := by
  have hae : ∀ᵐ z : R3 ∂MeasureTheory.volume,
      |w z| ≤ (eLpNorm w ∞ MeasureTheory.volume).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := MeasureTheory.volume)] with z hz
    have h := ENNReal.toReal_mono hw.eLpNorm_lt_top.ne (hz.trans eLpNormEssSup_le_eLpNorm_top)
    rwa [toReal_eNorm, Real.norm_eq_abs] at h
  exact (MeasureTheory.Measure.measurePreserving_sub_left MeasureTheory.volume x)
    |>.quasiMeasurePreserving.tendsto_ae.eventually hae

theorem integrable_hartreeBilinear_integrand {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    (u v : L2R3) (x : R3) :
    Integrable (fun y : R3 ↦ w (x - y) * (⟪(u : R3 → ℂ) y, (v : R3 → ℂ) y⟫_ℂ).re)
      MeasureTheory.volume := by
  set Winf : ℝ := (eLpNorm w ∞ MeasureTheory.volume).toReal
  have hW_nn : 0 ≤ Winf := ENNReal.toReal_nonneg
  have hm_w : AEStronglyMeasurable (fun y : R3 ↦ w (x - y)) MeasureTheory.volume :=
    hw.aestronglyMeasurable.comp_quasiMeasurePreserving
      (MeasureTheory.Measure.measurePreserving_sub_left
        MeasureTheory.volume x).quasiMeasurePreserving
  have hint_uv : Integrable (fun y : R3 ↦ ‖(u : R3 → ℂ) y‖ * ‖(v : R3 → ℂ) y‖)
      MeasureTheory.volume := by
    refine (L2.integrable_inner (𝕜 := ℂ) u v).norm.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
  refine (hint_uv.const_mul Winf).mono'
    (hm_w.mul (Complex.continuous_re.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable u).inner (Lp.aestronglyMeasurable v)))) ?_
  filter_upwards [ae_abs_sub_left_le hw x] with y hy
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hy ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    (abs_nonneg _) hW_nn

theorem abs_hartreeBilinearConv_le {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    (u v : L2R3) (x : R3) :
    |hartreeBilinearConv w u v x| ≤
      (eLpNorm w ∞ MeasureTheory.volume).toReal * (‖u‖ * ‖v‖) := by
  set Winf : ℝ := (eLpNorm w ∞ MeasureTheory.volume).toReal
  have hW_nn : 0 ≤ Winf := ENNReal.toReal_nonneg
  have hint_uv : Integrable (fun y : R3 ↦ ‖(u : R3 → ℂ) y‖ * ‖(v : R3 → ℂ) y‖)
      MeasureTheory.volume := by
    refine (L2.integrable_inner (𝕜 := ℂ) u v).norm.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
  calc |hartreeBilinearConv w u v x|
      ≤ ∫ y : R3, ‖w (x - y) * (⟪(u : R3 → ℂ) y, (v : R3 → ℂ) y⟫_ℂ).re‖ := by
        simpa only [Real.norm_eq_abs, hartreeBilinearConv] using
          norm_integral_le_integral_norm
            (fun y : R3 ↦ w (x - y) * (⟪(u : R3 → ℂ) y, (v : R3 → ℂ) y⟫_ℂ).re)
    _ ≤ ∫ y : R3, Winf * (‖(u : R3 → ℂ) y‖ * ‖(v : R3 → ℂ) y‖) := by
        refine integral_mono_ae (integrable_hartreeBilinear_integrand hw u v x).norm
          (hint_uv.const_mul Winf) ?_
        filter_upwards [ae_abs_sub_left_le hw x] with y hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hy ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
          (abs_nonneg _) hW_nn
    _ = Winf * ∫ y : R3, ‖(u : R3 → ℂ) y‖ * ‖(v : R3 → ℂ) y‖ := integral_const_mul _ _
    _ ≤ Winf * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le u v) hW_nn

theorem abs_hartreeConv_le {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    (u : L2R3) (x : R3) :
    |hartreeConv w u x| ≤ (eLpNorm w ∞ MeasureTheory.volume).toReal * ‖u‖ ^ 2 := by
  rw [hartreeConv_eq_bilinear, sq]
  exact abs_hartreeBilinearConv_le hw u u x

theorem aestronglyMeasurable_hartreeBilinearConv {w : R3 → ℝ}
    (hw : MemLp w ∞ MeasureTheory.volume) (u v : L2R3) :
    AEStronglyMeasurable (hartreeBilinearConv w u v) MeasureTheory.volume := by
  set wm := hw.aestronglyMeasurable.mk w
  have hwm_meas : Measurable wm := hw.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heq (x : R3) : hartreeBilinearConv w u v x =
      ∫ y : R3, wm (x - y) * (⟪(u : R3 → ℂ) y, (v : R3 → ℂ) y⟫_ℂ).re := by
    refine integral_congr_ae ?_
    have hae := (MeasureTheory.Measure.measurePreserving_sub_left MeasureTheory.volume x)
      |>.quasiMeasurePreserving.ae_eq_comp hw.aestronglyMeasurable.ae_eq_mk
    exact hae.mono fun y hy ↦ by dsimp only [Function.comp_apply] at hy ⊢; rw [hy]
  have hm_prod : AEStronglyMeasurable
      (fun p : R3 × R3 ↦ wm (p.1 - p.2) * (⟪(u : R3 → ℂ) p.2, (v : R3 → ℂ) p.2⟫_ℂ).re)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (hwm_meas.comp (continuous_fst.sub continuous_snd).measurable).aestronglyMeasurable.mul
      ((Complex.continuous_re.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable u).inner (Lp.aestronglyMeasurable v)))
          |>.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_snd)
  exact hm_prod.integral_prod_right'.congr (ae_of_all _ fun x ↦ (heq x).symm)

theorem aestronglyMeasurable_hartreeConv {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    (u : L2R3) :
    AEStronglyMeasurable (hartreeConv w u) MeasureTheory.volume := by
  have heq : hartreeConv w u = hartreeBilinearConv w u u :=
    funext (hartreeConv_eq_bilinear w u)
  rw [heq]; exact aestronglyMeasurable_hartreeBilinearConv hw u u

/-- Cubic Hartree nonlinearity `F_w(u) = (w * |u|²) u` on `L²(ℝ³)` (totalized to `0` if
`w ∉ L^∞(ℝ³)`). -/
@[expose] def hartreeNonlinearity (w : R3 → ℝ) (u : L2R3) : L2R3 :=
  @dite L2R3 (MemLp w ∞ MeasureTheory.volume) (Classical.propDecidable _)
    (fun hw ↦ (memLp_bdd_real_mul_l2 (aestronglyMeasurable_hartreeConv hw u)
      (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg ‖u‖))
      (ae_of_all _ (abs_hartreeConv_le hw u)) u).toLp _)
    (fun _ ↦ 0)

theorem coeFn_hartreeNonlinearity {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) (u : L2R3) :
    (hartreeNonlinearity w u : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun x ↦ (hartreeConv w u x : ℂ) * (u : R3 → ℂ) x := by
  classical
  simp only [hartreeNonlinearity, hw, ↓reduceDIte]
  exact (memLp_bdd_real_mul_l2 (aestronglyMeasurable_hartreeConv hw u)
    (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg ‖u‖))
    (ae_of_all _ (abs_hartreeConv_le hw u)) u).coeFn_toLp

@[simp] theorem hartreeNonlinearity_zero_left (u : L2R3) :
    hartreeNonlinearity 0 u = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_hartreeNonlinearity MemLp.zero u,
    Lp.coeFn_zero ℂ 2 MeasureTheory.volume] with x hx h0
  rw [hx, h0, Pi.zero_apply]
  simp [hartreeConv]

@[simp] theorem hartreeNonlinearity_zero_right (w : R3 → ℝ) :
    hartreeNonlinearity w 0 = 0 := by
  classical
  by_cases hw : MemLp w ∞ MeasureTheory.volume
  · apply Lp.ext
    filter_upwards [coeFn_hartreeNonlinearity hw 0,
      Lp.coeFn_zero ℂ 2 MeasureTheory.volume] with x hx h0
    rw [hx, h0, Pi.zero_apply, mul_zero]
  · simp [hartreeNonlinearity, hw]

private theorem norm_real_mul_toLp_le {m : R3 → ℝ}
    (hm : AEStronglyMeasurable m MeasureTheory.volume) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ x : R3 ∂MeasureTheory.volume, |m x| ≤ M) (f : L2R3) :
    ‖(memLp_bdd_real_mul_l2 hm hM0 hM f).toLp _‖ ≤ M * ‖f‖ := by
  have hsq : ‖(memLp_bdd_real_mul_l2 hm hM0 hM f).toLp _‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
    rw [MeasureTheory.MemLp.norm_toLp_sq, mul_pow]
    have hint_f : Integrable (fun x : R3 ↦ ‖(f : R3 → ℂ) x‖ ^ 2) MeasureTheory.volume := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        (Lp.memLp f).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hf_sq : ∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, L2.inner_def,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [← hf_sq, ← integral_const_mul]
    have hint_m : Integrable (fun x : R3 ↦ ‖(m x : ℂ) * (f : R3 → ℂ) x‖ ^ 2)
        MeasureTheory.volume := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        (memLp_bdd_real_mul_l2 hm hM0 hM f).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    refine integral_mono_ae hint_m (hint_f.const_mul (M ^ 2)) (hM.mono fun x hx ↦ ?_)
    dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hM0 (norm_nonneg f))).2

/-- Cubic `L²`-norm bound `‖(w * |u|²) u‖_{L²} ≤ ‖w‖_{L^∞} ‖u‖_{L²}³`
(`main.tex`, lines 925–927). -/
theorem norm_hartreeNonlinearity_le {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    (u : L2R3) :
    ‖hartreeNonlinearity w u‖ ≤ (eLpNorm w ∞ MeasureTheory.volume).toReal * ‖u‖ ^ 3 := by
  classical
  simp only [hartreeNonlinearity, hw, ↓reduceDIte]
  exact (norm_real_mul_toLp_le (aestronglyMeasurable_hartreeConv hw u)
    (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg ‖u‖))
    (ae_of_all _ (abs_hartreeConv_le hw u)) u).trans_eq (by ring)

/-- The inner product `⟪u, (w * |u|²) u⟫_ℂ` is purely real (`Im ⟪u, F_w(u)⟫ = 0`). -/
theorem im_inner_hartreeNonlinearity_eq_zero (w : R3 → ℝ) (u : L2R3) :
    (⟪u, hartreeNonlinearity w u⟫_ℂ).im = 0 := by
  classical
  by_cases hw : MemLp w ∞ MeasureTheory.volume
  · rw [L2.inner_def, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm (L2.integrable_inner u (hartreeNonlinearity w u))]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.mono
      (coeFn_hartreeNonlinearity hw u) fun x hx ↦ ?_)
    dsimp only [Function.comp_apply, Pi.zero_apply]
    change (⟪(u : R3 → ℂ) x, (hartreeNonlinearity w u : R3 → ℂ) x⟫_ℂ).im = 0
    rw [hx, RCLike.inner_apply]
    have hc : (hartreeConv w u x : ℂ) * (u : R3 → ℂ) x * conj ((u : R3 → ℂ) x) =
        ((hartreeConv w u x * ‖(u : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
      have hm : (u : R3 → ℂ) x * conj ((u : R3 → ℂ) x) = ((‖(u : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.ofReal_pow] using Complex.mul_conj' ((u : R3 → ℂ) x)
      rw [mul_assoc, hm, Complex.ofReal_mul]
    rw [hc, Complex.ofReal_im]
  · simp [hartreeNonlinearity, hw]

private theorem hartreeConv_add_sub {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    (u h : L2R3) (x : R3) :
    hartreeConv w (u + h) x - hartreeConv w u x =
      2 * hartreeBilinearConv w u h x + hartreeConv w h x := by
  dsimp only [hartreeConv, hartreeBilinearConv]
  have hint_u_h := integrable_hartreeBilinear_integrand hw u h x
  have hconv (v : L2R3) : Integrable (fun y : R3 ↦ w (x - y) * ‖(v : R3 → ℂ) y‖ ^ 2)
      MeasureTheory.volume := by
    refine (integrable_hartreeBilinear_integrand hw v v x).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [← integral_sub (hconv (u + h)) (hconv u), ← integral_const_mul,
    ← integral_add (hint_u_h.const_mul 2) (hconv h)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u h] with y hy
  rw [hy, Pi.add_apply, @norm_add_sq ℂ]
  simp only [RCLike.re_to_complex]; ring

/-- Sharp local Lipschitz bound `‖F_w(u₁) - F_w(u₂)‖ ≤ 3 ‖w‖_{L^∞} max(‖u₁‖, ‖u₂‖)² ‖u₁ - u₂‖`
(`\label{eq:Qeps}`, `main.tex` line 951). -/
theorem norm_hartreeNonlinearity_sub_le {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    (u₁ u₂ : L2R3) :
    ‖hartreeNonlinearity w u₁ - hartreeNonlinearity w u₂‖ ≤
      3 * (eLpNorm w ∞ MeasureTheory.volume).toReal * max ‖u₁‖ ‖u₂‖ ^ 2 * ‖u₁ - u₂‖ := by
  set Winf : ℝ := (eLpNorm w ∞ MeasureTheory.volume).toReal
  have hW_nn : 0 ≤ Winf := ENNReal.toReal_nonneg
  set δ : L2R3 := u₁ - u₂
  have hu₁_eq : u₁ = u₂ + δ := (add_sub_cancel u₂ u₁).symm
  have hconv_diff (x : R3) : |hartreeConv w u₁ x - hartreeConv w u₂ x| ≤
      Winf * (‖u₁‖ + ‖u₂‖) * ‖δ‖ := by
    have hid : hartreeConv w u₁ x - hartreeConv w u₂ x =
        hartreeBilinearConv w (u₁ + u₂) δ x := by
      rw [hu₁_eq, hartreeConv_add_sub hw u₂ δ x, hartreeConv_eq_bilinear w δ x]
      dsimp only [hartreeBilinearConv]
      rw [← integral_const_mul,
        ← integral_add ((integrable_hartreeBilinear_integrand hw u₂ δ x).const_mul 2)
          (integrable_hartreeBilinear_integrand hw δ δ x)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (u₂ + δ) u₂, Lp.coeFn_add u₂ δ] with y h1 h2
      rw [h1, Pi.add_apply, h2, Pi.add_apply, inner_add_left, inner_add_left,
        Complex.add_re, Complex.add_re]; ring
    rw [hid]
    calc |hartreeBilinearConv w (u₁ + u₂) δ x|
        ≤ Winf * (‖u₁ + u₂‖ * ‖δ‖) := abs_hartreeBilinearConv_le hw (u₁ + u₂) δ x
      _ ≤ Winf * ((‖u₁‖ + ‖u₂‖) * ‖δ‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_add_le u₁ u₂) (norm_nonneg δ)) hW_nn
      _ = Winf * (‖u₁‖ + ‖u₂‖) * ‖δ‖ := by ring
  let term₁ : L2R3 := (memLp_bdd_real_mul_l2 (aestronglyMeasurable_hartreeConv hw u₁)
    (mul_nonneg hW_nn (sq_nonneg ‖u₁‖)) (ae_of_all _ (abs_hartreeConv_le hw u₁)) δ).toLp _
  let term₂ : L2R3 := (memLp_bdd_real_mul_l2
    ((aestronglyMeasurable_hartreeConv hw u₁).sub (aestronglyMeasurable_hartreeConv hw u₂))
    (by positivity) (ae_of_all _ hconv_diff) u₂).toLp _
  have hsplit : hartreeNonlinearity w u₁ - hartreeNonlinearity w u₂ = term₁ + term₂ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hartreeNonlinearity w u₁) (hartreeNonlinearity w u₂),
      coeFn_hartreeNonlinearity hw u₁, coeFn_hartreeNonlinearity hw u₂,
      Lp.coeFn_add term₁ term₂,
      (memLp_bdd_real_mul_l2 (aestronglyMeasurable_hartreeConv hw u₁)
        (mul_nonneg hW_nn (sq_nonneg ‖u₁‖)) (ae_of_all _ (abs_hartreeConv_le hw u₁)) δ).coeFn_toLp,
      (memLp_bdd_real_mul_l2
        ((aestronglyMeasurable_hartreeConv hw u₁).sub (aestronglyMeasurable_hartreeConv hw u₂))
        (by positivity) (ae_of_all _ hconv_diff) u₂).coeFn_toLp,
      Lp.coeFn_sub u₁ u₂] with x hsub hF1 hF2 hadd ht1 ht2 hδ
    rw [hsub, Pi.sub_apply, hF1, hF2, hadd, Pi.add_apply, ht1, ht2, hδ, Pi.sub_apply,
      Pi.sub_apply]
    push_cast; ring
  rw [hsplit]
  have hn1 : ‖term₁‖ ≤ (Winf * ‖u₁‖ ^ 2) * ‖δ‖ :=
    norm_real_mul_toLp_le (aestronglyMeasurable_hartreeConv hw u₁)
      (mul_nonneg hW_nn (sq_nonneg ‖u₁‖)) (ae_of_all _ (abs_hartreeConv_le hw u₁)) δ
  have hn2 : ‖term₂‖ ≤ (Winf * (‖u₁‖ + ‖u₂‖) * ‖δ‖) * ‖u₂‖ :=
    norm_real_mul_toLp_le
      ((aestronglyMeasurable_hartreeConv hw u₁).sub (aestronglyMeasurable_hartreeConv hw u₂))
      (by positivity) (ae_of_all _ hconv_diff) u₂
  set R := max ‖u₁‖ ‖u₂‖
  have hu₁R : ‖u₁‖ ≤ R := le_max_left _ _
  have hu₂R : ‖u₂‖ ≤ R := le_max_right _ _
  have hquad : ‖u₁‖ ^ 2 + (‖u₁‖ + ‖u₂‖) * ‖u₂‖ ≤ 3 * R ^ 2 := by
    nlinarith [norm_nonneg u₁, norm_nonneg u₂]
  calc ‖term₁ + term₂‖ ≤ ‖term₁‖ + ‖term₂‖ := norm_add_le _ _
    _ ≤ (Winf * ‖u₁‖ ^ 2) * ‖δ‖ + (Winf * (‖u₁‖ + ‖u₂‖) * ‖δ‖) * ‖u₂‖ := add_le_add hn1 hn2
    _ = Winf * (‖u₁‖ ^ 2 + (‖u₁‖ + ‖u₂‖) * ‖u₂‖) * ‖δ‖ := by ring
    _ ≤ Winf * (3 * R ^ 2) * ‖δ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquad hW_nn) (norm_nonneg δ)
    _ = 3 * Winf * R ^ 2 * ‖δ‖ := by ring

theorem continuous_hartreeNonlinearity (w : R3 → ℝ) :
    Continuous (hartreeNonlinearity w) := by
  classical
  by_cases hw : MemLp w ∞ MeasureTheory.volume
  · rw [Metric.continuous_iff]
    intro u ε hε
    set Winf : ℝ := (eLpNorm w ∞ MeasureTheory.volume).toReal
    have hW_nn : 0 ≤ Winf := ENNReal.toReal_nonneg
    set C : ℝ := 3 * Winf * (‖u‖ + 1) ^ 2 + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨min 1 (ε / C), lt_min one_pos (div_pos hε hC_pos), fun v hv ↦ ?_⟩
    rw [dist_eq_norm] at hv ⊢
    have hv1 : ‖v - u‖ < 1 := hv.trans_le (min_le_left _ _)
    have hvc : ‖v - u‖ < ε / C := hv.trans_le (min_le_right _ _)
    have hmax : max ‖v‖ ‖u‖ ≤ ‖u‖ + 1 :=
      max_le (by linarith [norm_sub_norm_le v u]) (by linarith)
    calc ‖hartreeNonlinearity w v - hartreeNonlinearity w u‖
        ≤ 3 * Winf * max ‖v‖ ‖u‖ ^ 2 * ‖v - u‖ := norm_hartreeNonlinearity_sub_le hw v u
      _ ≤ 3 * Winf * (‖u‖ + 1) ^ 2 * ‖v - u‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_max_of_le_right (norm_nonneg u)) hmax 2)
              (by positivity))
            (norm_nonneg _)
      _ ≤ C * ‖v - u‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hvc hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  · have h0 : hartreeNonlinearity w = fun _ ↦ 0 :=
      funext fun _ ↦ by simp [hartreeNonlinearity, hw]
    rw [h0]; exact continuous_const

private theorem memLp_hartreeConv_mul {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    (u h : L2R3) :
    MemLp (fun x : R3 ↦ (hartreeConv w u x : ℂ) * (h : R3 → ℂ) x) 2 MeasureTheory.volume :=
  memLp_bdd_real_mul_l2 (aestronglyMeasurable_hartreeConv hw u)
    (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg ‖u‖))
    (ae_of_all _ (abs_hartreeConv_le hw u)) h

private theorem memLp_two_hartreeBilinear_mul {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    (u h : L2R3) :
    MemLp (fun x : R3 ↦ ((2 * hartreeBilinearConv w u h x : ℝ) : ℂ) * (u : R3 → ℂ) x) 2
      MeasureTheory.volume :=
  memLp_bdd_real_mul_l2 ((aestronglyMeasurable_hartreeBilinearConv hw u h).const_mul 2)
    (mul_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
      (mul_nonneg (norm_nonneg u) (norm_nonneg h)))
    (ae_of_all _ fun x ↦ by
      rw [abs_mul, abs_of_pos two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_hartreeBilinearConv_le hw u h x) zero_le_two) u

private def hartreeFDerivLM (w : R3 → ℝ) (hw : MemLp w ∞ MeasureTheory.volume) (u : L2R3) :
    L2R3 →ₗ[ℝ] L2R3 where
  toFun h := (memLp_hartreeConv_mul hw u h).toLp _ + (memLp_two_hartreeBilinear_mul hw u h).toLp _
  map_add' h₁ h₂ := by
    have hb_add (x : R3) : hartreeBilinearConv w u (h₁ + h₂) x =
        hartreeBilinearConv w u h₁ x + hartreeBilinearConv w u h₂ x := by
      dsimp only [hartreeBilinearConv]
      rw [← integral_add (integrable_hartreeBilinear_integrand hw u h₁ x)
        (integrable_hartreeBilinear_integrand hw u h₂ x)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add h₁ h₂] with y hy
      rw [hy, Pi.add_apply, inner_add_right, Complex.add_re, mul_add]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add
        ((memLp_hartreeConv_mul hw u (h₁ + h₂)).toLp _)
        ((memLp_two_hartreeBilinear_mul hw u (h₁ + h₂)).toLp _),
      (memLp_hartreeConv_mul hw u (h₁ + h₂)).coeFn_toLp,
      (memLp_two_hartreeBilinear_mul hw u (h₁ + h₂)).coeFn_toLp,
      Lp.coeFn_add
        ((memLp_hartreeConv_mul hw u h₁).toLp _ + (memLp_two_hartreeBilinear_mul hw u h₁).toLp _)
        ((memLp_hartreeConv_mul hw u h₂).toLp _ + (memLp_two_hartreeBilinear_mul hw u h₂).toLp _),
      Lp.coeFn_add
        ((memLp_hartreeConv_mul hw u h₁).toLp _)
        ((memLp_two_hartreeBilinear_mul hw u h₁).toLp _),
      Lp.coeFn_add
        ((memLp_hartreeConv_mul hw u h₂).toLp _)
        ((memLp_two_hartreeBilinear_mul hw u h₂).toLp _),
      (memLp_hartreeConv_mul hw u h₁).coeFn_toLp,
      (memLp_two_hartreeBilinear_mul hw u h₁).coeFn_toLp,
      (memLp_hartreeConv_mul hw u h₂).coeFn_toLp,
      (memLp_two_hartreeBilinear_mul hw u h₂).coeFn_toLp,
      Lp.coeFn_add h₁ h₂] with x ha12 hc12 hb12 hsum ha1 ha2 hc1 hb1 hc2 hb2 hh
    rw [ha12, Pi.add_apply, hc12, hb12, hsum, Pi.add_apply, ha1, Pi.add_apply, ha2, Pi.add_apply,
      hc1, hb1, hc2, hb2, hh, Pi.add_apply, hb_add x]
    push_cast; ring
  map_smul' r h := by
    have hb_smul (x : R3) : hartreeBilinearConv w u (r • h) x =
        r * hartreeBilinearConv w u h x := by
      dsimp only [hartreeBilinearConv]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul r h] with y hy
      rw [hy, Pi.smul_apply, Complex.real_smul, ← smul_eq_mul (a := (r : ℂ)), inner_smul_right,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    apply Lp.ext
    filter_upwards [Lp.coeFn_add
        ((memLp_hartreeConv_mul hw u (r • h)).toLp _)
        ((memLp_two_hartreeBilinear_mul hw u (r • h)).toLp _),
      (memLp_hartreeConv_mul hw u (r • h)).coeFn_toLp,
      (memLp_two_hartreeBilinear_mul hw u (r • h)).coeFn_toLp,
      Lp.coeFn_smul r
        ((memLp_hartreeConv_mul hw u h).toLp _ + (memLp_two_hartreeBilinear_mul hw u h).toLp _),
      Lp.coeFn_add
        ((memLp_hartreeConv_mul hw u h).toLp _)
        ((memLp_two_hartreeBilinear_mul hw u h).toLp _),
      (memLp_hartreeConv_mul hw u h).coeFn_toLp,
      (memLp_two_hartreeBilinear_mul hw u h).coeFn_toLp,
      Lp.coeFn_smul r h] with x ha_r hc_r hb_r hsm ha hc hb hh
    rw [RingHom.id_apply, ha_r, Pi.add_apply, hc_r, hb_r, hsm, Pi.smul_apply, ha, Pi.add_apply,
      hc, hb, hh, Pi.smul_apply, Complex.real_smul, Complex.real_smul, hb_smul x]
    push_cast; ring

/-- Continuous `ℝ`-Fréchet derivative `DF_w(u) : L2R3 →L[ℝ] L2R3` of `hartreeNonlinearity w`. -/
def hartreeFDeriv (w : R3 → ℝ) (hw : MemLp w ∞ MeasureTheory.volume) (u : L2R3) :
    L2R3 →L[ℝ] L2R3 :=
  (hartreeFDerivLM w hw u).mkContinuous
    (3 * (eLpNorm w ∞ MeasureTheory.volume).toReal * ‖u‖ ^ 2) fun h ↦ by
      dsimp only [hartreeFDerivLM, LinearMap.coe_mk, AddHom.coe_mk]
      have hn1 := norm_real_mul_toLp_le (aestronglyMeasurable_hartreeConv hw u)
        (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg ‖u‖))
        (ae_of_all _ (abs_hartreeConv_le hw u)) h
      have hn2 := norm_real_mul_toLp_le
        ((aestronglyMeasurable_hartreeBilinearConv hw u h).const_mul 2)
        (mul_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
          (mul_nonneg (norm_nonneg u) (norm_nonneg h)))
        (ae_of_all _ fun x ↦ by
          rw [abs_mul, abs_of_pos two_pos, mul_assoc]
          exact mul_le_mul_of_nonneg_left (abs_hartreeBilinearConv_le hw u h x) zero_le_two) u
      exact (norm_add_le _ _).trans ((add_le_add hn1 hn2).trans (le_of_eq (by ring)))

theorem coeFn_hartreeFDeriv {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) (u h : L2R3) :
    (hartreeFDeriv w hw u h : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun x ↦ (hartreeConv w u x : ℂ) * (h : R3 → ℂ) x +
        ((2 * hartreeBilinearConv w u h x : ℝ) : ℂ) * (u : R3 → ℂ) x := by
  rw [hartreeFDeriv, LinearMap.mkContinuous_apply]
  dsimp only [hartreeFDerivLM, LinearMap.coe_mk, AddHom.coe_mk]
  filter_upwards [Lp.coeFn_add
      ((memLp_hartreeConv_mul hw u h).toLp _)
      ((memLp_two_hartreeBilinear_mul hw u h).toLp _),
    (memLp_hartreeConv_mul hw u h).coeFn_toLp,
    (memLp_two_hartreeBilinear_mul hw u h).coeFn_toLp]
    with x hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]

theorem norm_hartreeFDeriv_apply_le {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    (u h : L2R3) :
    ‖hartreeFDeriv w hw u h‖ ≤
      3 * (eLpNorm w ∞ MeasureTheory.volume).toReal * ‖u‖ ^ 2 * ‖h‖ := by
  rw [hartreeFDeriv, LinearMap.mkContinuous_apply]
  dsimp only [hartreeFDerivLM, LinearMap.coe_mk, AddHom.coe_mk]
  have hn1 := norm_real_mul_toLp_le (aestronglyMeasurable_hartreeConv hw u)
    (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg ‖u‖))
    (ae_of_all _ (abs_hartreeConv_le hw u)) h
  have hn2 := norm_real_mul_toLp_le
    ((aestronglyMeasurable_hartreeBilinearConv hw u h).const_mul 2)
    (mul_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
      (mul_nonneg (norm_nonneg u) (norm_nonneg h)))
    (ae_of_all _ fun x ↦ by
      rw [abs_mul, abs_of_pos two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_hartreeBilinearConv_le hw u h x) zero_le_two) u
  exact (norm_add_le _ _).trans ((add_le_add hn1 hn2).trans (le_of_eq (by ring)))

/-- Quadratic Taylor remainder bound for `hartreeNonlinearity w`:
`‖F_w(u + h) - F_w(u) - DF_w(u)(h)‖ ≤ ‖w‖_{L^∞} (3 ‖u‖ + ‖h‖) ‖h‖²`. -/
theorem norm_hartreeNonlinearity_sub_hartreeFDeriv_le {w : R3 → ℝ}
    (hw : MemLp w ∞ MeasureTheory.volume) (u h : L2R3) :
    ‖hartreeNonlinearity w (u + h) - hartreeNonlinearity w u - hartreeFDeriv w hw u h‖ ≤
      (eLpNorm w ∞ MeasureTheory.volume).toReal * (3 * ‖u‖ + ‖h‖) * ‖h‖ ^ 2 := by
  set Winf : ℝ := (eLpNorm w ∞ MeasureTheory.volume).toReal
  have hW_nn : 0 ≤ Winf := ENNReal.toReal_nonneg
  have hm1 := memLp_bdd_real_mul_l2
    ((aestronglyMeasurable_hartreeBilinearConv hw u h).const_mul 2)
    (mul_nonneg (mul_nonneg zero_le_two hW_nn) (mul_nonneg (norm_nonneg u) (norm_nonneg h)))
    (ae_of_all _ fun x ↦ by
      rw [abs_mul, abs_of_pos two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_hartreeBilinearConv_le hw u h x) zero_le_two) h
  have hm2 := memLp_bdd_real_mul_l2 (aestronglyMeasurable_hartreeConv hw h)
    (mul_nonneg hW_nn (sq_nonneg ‖h‖)) (ae_of_all _ (abs_hartreeConv_le hw h)) (u + h)
  let rem₁ : L2R3 := hm1.toLp _
  let rem₂ : L2R3 := hm2.toLp _
  have hrem_eq : hartreeNonlinearity w (u + h) - hartreeNonlinearity w u -
      hartreeFDeriv w hw u h = rem₁ + rem₂ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hartreeNonlinearity w (u + h) - hartreeNonlinearity w u)
        (hartreeFDeriv w hw u h),
      Lp.coeFn_sub (hartreeNonlinearity w (u + h)) (hartreeNonlinearity w u),
      coeFn_hartreeNonlinearity hw (u + h), coeFn_hartreeNonlinearity hw u,
      coeFn_hartreeFDeriv hw u h, Lp.coeFn_add rem₁ rem₂,
      hm1.coeFn_toLp, hm2.coeFn_toLp, Lp.coeFn_add u h]
      with x hsub1 hsub2 hFuh hFu hDF hadd hr1 hr2 huh
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hFuh, hFu, hDF, hadd, Pi.add_apply, hr1, hr2,
      huh, Pi.add_apply]
    have hcd := hartreeConv_add_sub hw u h x
    have hc_eq : hartreeConv w (u + h) x =
        hartreeConv w u x + 2 * hartreeBilinearConv w u h x + hartreeConv w h x := by linarith
    rw [hc_eq]; push_cast; ring
  rw [hrem_eq]
  have hn1 : ‖rem₁‖ ≤ (2 * Winf * (‖u‖ * ‖h‖)) * ‖h‖ :=
    norm_real_mul_toLp_le ((aestronglyMeasurable_hartreeBilinearConv hw u h).const_mul 2)
      (mul_nonneg (mul_nonneg zero_le_two hW_nn) (mul_nonneg (norm_nonneg u) (norm_nonneg h)))
      (ae_of_all _ fun x ↦ by
        rw [abs_mul, abs_of_pos two_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_hartreeBilinearConv_le hw u h x) zero_le_two) h
  have hn2 : ‖rem₂‖ ≤ (Winf * ‖h‖ ^ 2) * (‖u‖ + ‖h‖) :=
    (norm_real_mul_toLp_le (aestronglyMeasurable_hartreeConv hw h)
      (mul_nonneg hW_nn (sq_nonneg ‖h‖)) (ae_of_all _ (abs_hartreeConv_le hw h)) (u + h)).trans
      (mul_le_mul_of_nonneg_left (norm_add_le u h) (mul_nonneg hW_nn (sq_nonneg ‖h‖)))
  calc ‖rem₁ + rem₂‖ ≤ ‖rem₁‖ + ‖rem₂‖ := norm_add_le _ _
    _ ≤ (2 * Winf * (‖u‖ * ‖h‖)) * ‖h‖ + (Winf * ‖h‖ ^ 2) * (‖u‖ + ‖h‖) := add_le_add hn1 hn2
    _ = Winf * (3 * ‖u‖ + ‖h‖) * ‖h‖ ^ 2 := by ring

theorem hasFDerivAt_hartreeNonlinearity {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    (u : L2R3) :
    HasFDerivAt (hartreeNonlinearity w) (hartreeFDeriv w hw u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set Winf : ℝ := (eLpNorm w ∞ MeasureTheory.volume).toReal
  have hW_nn : 0 ≤ Winf := ENNReal.toReal_nonneg
  set K : ℝ := Winf * (3 * ‖u‖ + 1) + 1
  have hK_pos : 0 < K := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : L2R3) (lt_min one_pos (div_pos hc hK_pos))] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh1 : ‖h‖ ≤ 1 := hh.le.trans (min_le_left _ _)
  have hhc : ‖h‖ ≤ c / K := hh.le.trans (min_le_right _ _)
  calc ‖hartreeNonlinearity w (u + h) - hartreeNonlinearity w u - hartreeFDeriv w hw u h‖
      ≤ Winf * (3 * ‖u‖ + ‖h‖) * ‖h‖ ^ 2 := norm_hartreeNonlinearity_sub_hartreeFDeriv_le hw u h
    _ ≤ K * ‖h‖ * ‖h‖ := by
        have h1 : Winf * (3 * ‖u‖ + ‖h‖) ≤ K := by
          have : 3 * ‖u‖ + ‖h‖ ≤ 3 * ‖u‖ + 1 := by linarith
          have := mul_le_mul_of_nonneg_left this hW_nn
          dsimp [K]; linarith
        calc Winf * (3 * ‖u‖ + ‖h‖) * ‖h‖ ^ 2
            = (Winf * (3 * ‖u‖ + ‖h‖)) * (‖h‖ * ‖h‖) := by ring
          _ ≤ K * (‖h‖ * ‖h‖) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = K * ‖h‖ * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        have h2 : K * ‖h‖ ≤ c := (le_div_iff₀' hK_pos).mp hhc
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg h)

theorem norm_hartreeFDeriv_sub_apply_le {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    (u₁ u₂ h : L2R3) :
    ‖hartreeFDeriv w hw u₁ h - hartreeFDeriv w hw u₂ h‖ ≤
      6 * (eLpNorm w ∞ MeasureTheory.volume).toReal * max ‖u₁‖ ‖u₂‖ * ‖u₁ - u₂‖ * ‖h‖ := by
  set Winf : ℝ := (eLpNorm w ∞ MeasureTheory.volume).toReal
  have hW_nn : 0 ≤ Winf := ENNReal.toReal_nonneg
  set δ : L2R3 := u₁ - u₂
  have hconv_diff (x : R3) : |hartreeConv w u₁ x - hartreeConv w u₂ x| ≤
      Winf * (‖u₁‖ + ‖u₂‖) * ‖δ‖ := by
    have hu₁_eq : u₁ = u₂ + δ := (add_sub_cancel u₂ u₁).symm
    have hid : hartreeConv w u₁ x - hartreeConv w u₂ x =
        hartreeBilinearConv w (u₁ + u₂) δ x := by
      rw [hu₁_eq, hartreeConv_add_sub hw u₂ δ x, hartreeConv_eq_bilinear w δ x]
      dsimp only [hartreeBilinearConv]
      rw [← integral_const_mul,
        ← integral_add ((integrable_hartreeBilinear_integrand hw u₂ δ x).const_mul 2)
          (integrable_hartreeBilinear_integrand hw δ δ x)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (u₂ + δ) u₂, Lp.coeFn_add u₂ δ] with y h1 h2
      rw [h1, Pi.add_apply, h2, Pi.add_apply, inner_add_left, inner_add_left,
        Complex.add_re, Complex.add_re]; ring
    rw [hid]
    exact (abs_hartreeBilinearConv_le hw (u₁ + u₂) δ x).trans <| by
      calc Winf * (‖u₁ + u₂‖ * ‖δ‖) ≤ Winf * ((‖u₁‖ + ‖u₂‖) * ‖δ‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (norm_add_le u₁ u₂) (norm_nonneg δ)) hW_nn
        _ = Winf * (‖u₁‖ + ‖u₂‖) * ‖δ‖ := by ring
  have hb_diff (x : R3) : |2 * hartreeBilinearConv w u₁ h x - 2 * hartreeBilinearConv w u₂ h x| ≤
      2 * Winf * ‖δ‖ * ‖h‖ := by
    have heq : 2 * hartreeBilinearConv w u₁ h x - 2 * hartreeBilinearConv w u₂ h x =
        2 * hartreeBilinearConv w δ h x := by
      dsimp only [hartreeBilinearConv]
      rw [← mul_sub, ← integral_sub (integrable_hartreeBilinear_integrand hw u₁ h x)
        (integrable_hartreeBilinear_integrand hw u₂ h x)]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u₁ u₂] with y hy
      rw [hy, Pi.sub_apply, inner_sub_left, Complex.sub_re, mul_sub]
    rw [heq, abs_mul, abs_of_pos two_pos]
    exact (mul_le_mul_of_nonneg_left (abs_hartreeBilinearConv_le hw δ h x) zero_le_two).trans_eq
      (by ring)
  have hm_t1 := memLp_bdd_real_mul_l2
    ((aestronglyMeasurable_hartreeConv hw u₁).sub (aestronglyMeasurable_hartreeConv hw u₂))
    (by positivity) (ae_of_all _ hconv_diff) h
  have hm_t2 := memLp_bdd_real_mul_l2
    ((aestronglyMeasurable_hartreeBilinearConv hw u₁ h).const_mul 2)
    (mul_nonneg (mul_nonneg zero_le_two hW_nn) (mul_nonneg (norm_nonneg u₁) (norm_nonneg h)))
    (ae_of_all _ fun x ↦ by
      rw [abs_mul, abs_of_pos two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_hartreeBilinearConv_le hw u₁ h x) zero_le_two) δ
  have hm_t3 := memLp_bdd_real_mul_l2
    (((aestronglyMeasurable_hartreeBilinearConv hw u₁ h).const_mul 2).sub
      ((aestronglyMeasurable_hartreeBilinearConv hw u₂ h).const_mul 2))
    (by positivity) (ae_of_all _ hb_diff) u₂
  let t₁ : L2R3 := hm_t1.toLp _
  let t₂ : L2R3 := hm_t2.toLp _
  let t₃ : L2R3 := hm_t3.toLp _
  have hsplit : hartreeFDeriv w hw u₁ h - hartreeFDeriv w hw u₂ h = t₁ + t₂ + t₃ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hartreeFDeriv w hw u₁ h) (hartreeFDeriv w hw u₂ h),
      coeFn_hartreeFDeriv hw u₁ h, coeFn_hartreeFDeriv hw u₂ h,
      Lp.coeFn_add (t₁ + t₂) t₃, Lp.coeFn_add t₁ t₂,
      hm_t1.coeFn_toLp, hm_t2.coeFn_toLp, hm_t3.coeFn_toLp,
      Lp.coeFn_sub u₁ u₂] with x hsub hdf1 hdf2 ha123 ha12 ht1 ht2 ht3 hδ
    rw [hsub, Pi.sub_apply, hdf1, hdf2, ha123, Pi.add_apply, ha12, Pi.add_apply, ht1, ht2, ht3,
      hδ, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
    push_cast; ring
  rw [hsplit]
  have hn1 := norm_real_mul_toLp_le
    ((aestronglyMeasurable_hartreeConv hw u₁).sub (aestronglyMeasurable_hartreeConv hw u₂))
    (by positivity) (ae_of_all _ hconv_diff) h
  have hn2 := norm_real_mul_toLp_le
    ((aestronglyMeasurable_hartreeBilinearConv hw u₁ h).const_mul 2)
    (mul_nonneg (mul_nonneg zero_le_two hW_nn) (mul_nonneg (norm_nonneg u₁) (norm_nonneg h)))
    (ae_of_all _ fun x ↦ by
      rw [abs_mul, abs_of_pos two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_hartreeBilinearConv_le hw u₁ h x) zero_le_two) δ
  have hn3 := norm_real_mul_toLp_le
    (((aestronglyMeasurable_hartreeBilinearConv hw u₁ h).const_mul 2).sub
      ((aestronglyMeasurable_hartreeBilinearConv hw u₂ h).const_mul 2))
    (by positivity) (ae_of_all _ hb_diff) u₂
  set R := max ‖u₁‖ ‖u₂‖
  have hu₁R : ‖u₁‖ ≤ R := le_max_left _ _
  have hu₂R : ‖u₂‖ ≤ R := le_max_right _ _
  calc ‖t₁ + t₂ + t₃‖ ≤ ‖t₁‖ + ‖t₂‖ + ‖t₃‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (Winf * (‖u₁‖ + ‖u₂‖) * ‖δ‖) * ‖h‖ + (2 * Winf * (‖u₁‖ * ‖h‖)) * ‖δ‖ +
          (2 * Winf * ‖δ‖ * ‖h‖) * ‖u₂‖ := add_le_add (add_le_add hn1 hn2) hn3
    _ = Winf * (3 * ‖u₁‖ + 3 * ‖u₂‖) * ‖δ‖ * ‖h‖ := by ring
    _ ≤ Winf * (6 * R) * ‖δ‖ * ‖h‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hW_nn) (norm_nonneg δ))
          (norm_nonneg h)
    _ = 6 * Winf * R * ‖δ‖ * ‖h‖ := by ring

theorem continuous_hartreeFDeriv_uncurry {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) :
    Continuous (fun p : L2R3 × L2R3 ↦ hartreeFDeriv w hw p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨u, h⟩ ε hε
  set Winf : ℝ := (eLpNorm w ∞ MeasureTheory.volume).toReal
  have hW_nn : 0 ≤ Winf := ENNReal.toReal_nonneg
  set C : ℝ := 6 * Winf * (‖u‖ + 1) * (‖h‖ + 1) + 3 * Winf * ‖u‖ ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨min 1 (ε / C), lt_min one_pos (div_pos hε hC_pos), fun ⟨u', h'⟩ hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
  obtain ⟨hu', hh'⟩ := hp
  have hu1 : ‖u' - u‖ < 1 := hu'.trans_le (min_le_left _ _)
  have hh1 : ‖h' - h‖ < 1 := hh'.trans_le (min_le_left _ _)
  have huc : ‖u' - u‖ < ε / C := hu'.trans_le (min_le_right _ _)
  have hhc : ‖h' - h‖ < ε / C := hh'.trans_le (min_le_right _ _)
  have hmax_u : max ‖u'‖ ‖u‖ ≤ ‖u‖ + 1 :=
    max_le (by linarith [norm_sub_norm_le u' u]) (by linarith)
  have hh'_le : ‖h'‖ ≤ ‖h‖ + 1 := by linarith [norm_sub_norm_le h' h]
  rw [dist_eq_norm]
  have hsplit : hartreeFDeriv w hw u' h' - hartreeFDeriv w hw u h =
      (hartreeFDeriv w hw u' h' - hartreeFDeriv w hw u h') +
        hartreeFDeriv w hw u (h' - h) := by rw [map_sub]; abel
  rw [hsplit]
  have hb1 : ‖hartreeFDeriv w hw u' h' - hartreeFDeriv w hw u h'‖ ≤
      6 * Winf * (‖u‖ + 1) * (‖h‖ + 1) * ‖u' - u‖ := by
    calc ‖hartreeFDeriv w hw u' h' - hartreeFDeriv w hw u h'‖
        ≤ 6 * Winf * max ‖u'‖ ‖u‖ * ‖u' - u‖ * ‖h'‖ := norm_hartreeFDeriv_sub_apply_le hw u' u h'
      _ ≤ 6 * Winf * (‖u‖ + 1) * ‖u' - u‖ * (‖h‖ + 1) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmax_u (by positivity)) (norm_nonneg _))
            hh'_le (norm_nonneg _) (by positivity)
      _ = 6 * Winf * (‖u‖ + 1) * (‖h‖ + 1) * ‖u' - u‖ := by ring
  have hb2 : ‖hartreeFDeriv w hw u (h' - h)‖ ≤ 3 * Winf * ‖u‖ ^ 2 * ‖h' - h‖ :=
    norm_hartreeFDeriv_apply_le hw u (h' - h)
  set δm := max ‖u' - u‖ ‖h' - h‖
  have hδm_lt : δm < ε / C := max_lt huc hhc
  calc ‖(hartreeFDeriv w hw u' h' - hartreeFDeriv w hw u h') + hartreeFDeriv w hw u (h' - h)‖
      ≤ ‖hartreeFDeriv w hw u' h' - hartreeFDeriv w hw u h'‖ +
          ‖hartreeFDeriv w hw u (h' - h)‖ := norm_add_le _ _
    _ ≤ 6 * Winf * (‖u‖ + 1) * (‖h‖ + 1) * δm + 3 * Winf * ‖u‖ ^ 2 * δm :=
        add_le_add
          (hb1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
          (hb2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
    _ ≤ C * δm := by
        have hC_le : 6 * Winf * (‖u‖ + 1) * (‖h‖ + 1) + 3 * Winf * ‖u‖ ^ 2 ≤ C := by
          dsimp [C]; linarith
        have hδm_nn : 0 ≤ δm := (norm_nonneg _).trans (le_max_left _ _)
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right hC_le hδm_nn
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hδm_lt hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

end Papers.arxiv_2209_07207
