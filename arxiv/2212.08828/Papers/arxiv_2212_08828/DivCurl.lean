module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Wang, Yi Zhou, "Global well-posedness
   for radial extremal hypersurface equation in $\left(1+3 \right)$-dimensional Minkowski
   space-time in critical Sobolev space", arXiv:2212.08828 (v1), https://arxiv.org/abs/2212.08828,
   DOI: https://doi.org/10.1007/s40818-025-00228-w. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# New Div-Curl Type Lemma and Matrix Determinant Representation

This module formalizes Section 4 of the paper: the matrix determinant representation of the
bilinear density `f¹¹ f²² + f¹² f²¹`, the space-time `L¹` div-curl estimate for balance laws on
`[0, T] × (0, ∞)`, and a concrete joint non-vacuity witness.

## Main declarations

- `divCurlMatrix`, `divCurlMatrix_det`, `divCurl_eq_det`: `2 × 2` matrix `!![f11, -f12; f21, f22]`
  whose determinant equals `f11 * f22 + f12 * f21`.
- `divCurl_lemma`: space-time `L¹` bilinear estimate for two balance laws on `[0, T] × (0, ∞)`
  with boundary decay `f¹²(t, r) → 0` as `r → 0⁺` and `f²²(t, r) → 0` as `r → ∞`.
- `divCurl_lemma_nonvacuous`: explicit smooth exponential witness on `[0, 1] × (0, ∞)` satisfying
  all hypotheses of `divCurl_lemma` with strictly positive left-hand integral.

## Source correspondence

- Lemma 4.1 (`\label{dc}`, `main.tex:556-644`): `divCurl_lemma`.
- Remark 4.2 (`\label{neiji}`, `main.tex:646-657`): `divCurlMatrix`, `divCurlMatrix_det`,
  `divCurl_eq_det`.
-/

public section

namespace Papers.arxiv_2212_08828

open MeasureTheory Set Filter Topology Metric

/-! ### Matrix Determinant Formulation -/

/-- The `2 × 2` matrix `!![f11, -f12; f21, f22]` whose determinant equals
`f11 * f22 + f12 * f21`. -/
def divCurlMatrix (f11 f12 f21 f22 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![f11, -f12; f21, f22]

lemma divCurlMatrix_def (f11 f12 f21 f22 : ℝ) :
    divCurlMatrix f11 f12 f21 f22 = !![f11, -f12; f21, f22] := by rfl

/-- Determinant identity: `(divCurlMatrix f11 f12 f21 f22).det = f11 * f22 + f12 * f21`. -/
@[simp]
theorem divCurlMatrix_det (f11 f12 f21 f22 : ℝ) :
    (divCurlMatrix f11 f12 f21 f22).det = f11 * f22 + f12 * f21 := by
  rw [divCurlMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Symmetrized determinant identity:
`f11 * f22 + f12 * f21 = (divCurlMatrix f11 f12 f21 f22).det`. -/
theorem divCurl_eq_det (f11 f12 f21 f22 : ℝ) :
    f11 * f22 + f12 * f21 = (divCurlMatrix f11 f12 f21 f22).det :=
  (divCurlMatrix_det f11 f12 f21 f22).symm

/-! ### Auxiliary Analysis Lemmas for Lemma 4.1 -/

private lemma hasDerivWithinAt_setIntegral_Icc {S : Set ℝ} (hS : MeasurableSet S)
    {T : ℝ} {H H' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hH_meas : ∀ s ∈ Icc 0 T, AEStronglyMeasurable (H s) (volume.restrict S))
    (hH_int : IntegrableOn (H t) S)
    (h_bound : ∀ s ∈ Icc 0 T, ∀ a ∈ S, |H' s a| ≤ bound a)
    (hbound_int : IntegrableOn bound S)
    (h_diff : ∀ s ∈ Icc 0 T, ∀ a ∈ S, HasDerivWithinAt (fun τ ↦ H τ a) (H' s a) (Icc 0 T) s) :
    HasDerivWithinAt (fun s ↦ ∫ a in S, H s a) (∫ a in S, H' t a) (Icc 0 T) t := by
  let μ := volume.restrict S
  have hlip : ∀ s ∈ Icc 0 T, ∀ a ∈ S, ‖H s a - H t a‖ ≤ bound a * ‖s - t‖ := by
    intro s hs a ha
    exact (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ h_diff τ hτ a ha)
      (fun τ hτ ↦ by simpa [Real.norm_eq_abs] using h_bound τ hτ a ha) ht hs
  let U : Set ℝ := Icc 0 T ∩ ball t 1
  have hU_nhds : U ∈ 𝓝[Icc 0 T] t :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t one_pos))
  have hU_punct : U ∩ (Icc 0 T \ {t}) ∈ 𝓝[Icc 0 T \ {t}] t :=
    Filter.inter_mem (nhdsWithin_mono t sdiff_subset hU_nhds) self_mem_nhdsWithin
  have hH_int_U : ∀ s ∈ U, Integrable (H s) μ := by
    intro s hs
    refine integrable_of_norm_sub_le (hH_meas s hs.1) hH_int hbound_int ?_
    filter_upwards [ae_restrict_mem hS] with a ha
    rw [norm_sub_rev]
    have hst : ‖s - t‖ ≤ 1 := (mem_ball.mp hs.2).le
    have hb0 : 0 ≤ bound a := (abs_nonneg _).trans (h_bound t ht a ha)
    exact (hlip s hs.1 a ha).trans (mul_le_of_le_one_right hb0 hst)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : slope (fun s ↦ ∫ a in S, H s a) t =ᶠ[𝓝[Icc 0 T \ {t}] t]
      fun s ↦ ∫ a in S, slope (fun τ ↦ H τ a) t s := by
    filter_upwards [hU_punct] with s hs
    simp only [slope_def_module]
    rw [← integral_sub (hH_int_U s hs.1) hH_int, integral_smul]
  rw [tendsto_congr' hslope_eq]
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [hU_punct] with s hs
    exact ((hH_meas s hs.1.1).sub (hH_meas t ht)).const_smul (s - t)⁻¹
  · filter_upwards [hU_punct] with s hs
    filter_upwards [ae_restrict_mem hS] with a ha
    have hne : ‖s - t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs.2.2)
    rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, ← Real.norm_eq_abs (s - t)]
    calc ‖s - t‖⁻¹ * ‖H s a - H t a‖
        ≤ ‖s - t‖⁻¹ * (bound a * ‖s - t‖) :=
          mul_le_mul_of_nonneg_left (hlip s hs.1.1 a ha) (inv_nonneg.mpr (norm_nonneg _))
      _ = bound a := by rw [← mul_assoc, mul_comm _ (bound a), mul_assoc, inv_mul_cancel₀ hne,
          mul_one]
  · filter_upwards [ae_restrict_mem hS] with a ha
    exact hasDerivWithinAt_iff_tendsto_slope.mp (h_diff t ht a ha)

private lemma aestronglyMeasurable_Ioc_prod {T : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Ioi 0)) :
    AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [Measure.prod_restrict]
  exact (hg.mono (Set.prod_mono_left Ioc_subset_Icc_self)).aestronglyMeasurable
    (measurableSet_Ioc.prod measurableSet_Ioi)

private lemma aestronglyMeasurable_integral_Ioc_prod {T : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Ioi 0)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ∫ s in Ioc 0 p.2, g p.1 s)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let μ₁ := volume.restrict (Ioc (0 : ℝ) T)
  let μ₂ := volume.restrict (Ioi (0 : ℝ))
  have hg_meas : AEStronglyMeasurable (Function.uncurry g) (μ₁.prod μ₂) :=
    aestronglyMeasurable_Ioc_prod hg
  have hf0 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.2)
      ((μ₁.prod μ₂).prod μ₂) := by
    let e : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
      MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc
    have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)
        ((μ₁.prod μ₂).prod μ₂) (μ₁.prod (μ₂.prod μ₂)) :=
      measurePreserving_prodAssoc μ₁ μ₂ μ₂
    have h2 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (Prod.swap : ℝ × ℝ → ℝ × ℝ))
        (μ₁.prod (μ₂.prod μ₂)) (μ₁.prod (μ₂.prod μ₂)) :=
      (MeasurePreserving.id μ₁).prod Measure.measurePreserving_swap
    have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ).symm
        (μ₁.prod (μ₂.prod μ₂)) ((μ₁.prod μ₂).prod μ₂) :=
      (measurePreserving_prodAssoc μ₁ μ₂ μ₂).symm
    have he_mp : MeasurePreserving e ((μ₁.prod μ₂).prod μ₂) ((μ₁.prod μ₂).prod μ₂) :=
      h3.comp (h2.comp h1)
    have hcomp : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ Function.uncurry g q.1)
        ((μ₁.prod μ₂).prod μ₂) := hg_meas.comp_fst
    exact (hcomp.comp_quasiMeasurePreserving he_mp.quasiMeasurePreserving).congr
      (ae_of_all _ fun q ↦ rfl)
  have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.2} :=
    measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)
  have hind : AEStronglyMeasurable
      (fun q : (ℝ × ℝ) × ℝ ↦ ({q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.2}).indicator
        (fun q' ↦ g q'.1.1 q'.2) q) ((μ₁.prod μ₂).prod μ₂) :=
    hf0.indicator hset
  have hint := hind.integral_prod_right'
  refine hint.congr (ae_of_all _ fun p ↦ ?_)
  dsimp only
  have heq : (fun s : ℝ ↦ ({q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.2}).indicator
      (fun q' ↦ g q'.1.1 q'.2) (p, s)) = (Iic p.2).indicator (g p.1) := by
    ext s
    by_cases hs : s ≤ p.2 <;> simp [hs]
  rw [heq, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]

private lemma abs_integral_Ioc_le_Ioi {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (r : ℝ) :
    |∫ s in Ioc 0 r, g s| ≤ ∫ s in Ioi 0, |g s| := by
  calc |∫ s in Ioc 0 r, g s|
      ≤ ∫ s in Ioc 0 r, |g s| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ g s)
    _ ≤ ∫ s in Ioi 0, |g s| :=
      setIntegral_mono_set hg.norm (ae_of_all _ fun s ↦ abs_nonneg (g s))
        Ioc_subset_Ioi_self.eventuallySubset

private lemma continuousOn_integral_Ioc_Ioi {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    ContinuousOn (fun r ↦ ∫ s in Ioc 0 r, g s) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun r (hr : 0 < r) ↦ ?_
  have hIcc : IntegrableOn g (Icc 0 (r + 1)) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hg.mono_set Ioc_subset_Ioi_self
  have hcont := intervalIntegral.continuousOn_primitive hIcc
  exact hcont.continuousAt (Icc_mem_nhds hr (by linarith))

private lemma tendsto_integral_Ioc_zero {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun r ↦ ∫ s in Ioc 0 r, g s) (𝓝[>] 0) (𝓝 0) := by
  have hIcc : IntegrableOn g (Icc 0 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hg.mono_set Ioc_subset_Ioi_self
  have hcont := intervalIntegral.continuousOn_primitive hIcc
  have h0 : ContinuousWithinAt (fun r ↦ ∫ s in Ioc 0 r, g s) (Icc 0 1) 0 :=
    hcont 0 ⟨le_rfl, zero_le_one⟩
  have hval : ∫ s in Ioc (0 : ℝ) 0, g s = 0 := by simp
  rw [ContinuousWithinAt, hval] at h0
  refine h0.mono_left ?_
  exact nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
    ⟨Iio 1, isOpen_Iio, zero_lt_one, fun r hr ↦ ⟨hr.2.le, hr.1.le⟩⟩)

private lemma hasDerivAt_integral_Ioc_of_continuousOn {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_int : IntegrableOn g (Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun ρ ↦ ∫ s in Ioc 0 ρ, g s) (g r) r := by
  have hint_ii : IntervalIntegrable g volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
      (hg_int.mono_set Ioc_subset_Ioi_self)
  have hmeas : StronglyMeasurableAtFilter g (𝓝 r) :=
    (hg_cont.stronglyMeasurableAtFilter isOpen_Ioi) r hr
  have hca : ContinuousAt g r := hg_cont.continuousAt (Ioi_mem_nhds hr)
  have hd := intervalIntegral.integral_hasDerivAt_right hint_ii hmeas hca
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with ρ (hρ : 0 < ρ)
  exact (intervalIntegral.integral_of_le hρ.le).symm

private lemma integrableOn_mul_of_bounded {g h : ℝ → ℝ} {C : ℝ}
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_bound : ∀ r > 0, |g r| ≤ C)
    (hh_int : IntegrableOn h (Ioi 0)) :
    IntegrableOn (fun r ↦ g r * h r) (Ioi 0) := by
  refine Integrable.mono' (hh_int.abs.const_mul C) ?_ ?_
  · exact ((hg_cont.aestronglyMeasurable measurableSet_Ioi).mul
      hh_int.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hg_bound r hr) (abs_nonneg (h r))

private lemma le_of_ftc_Icc {T : ℝ} {f f' : ℝ → ℝ} {b : ℝ}
    (hf_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hf'_cont : ContinuousOn f' (Icc 0 T)) (hf'_le : ∀ t ∈ Icc 0 T, |f' t| ≤ b)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |f t| ≤ |f 0| + T * b := by
  have hcont : ContinuousOn f (Icc 0 t) := fun s hs ↦
    (hf_deriv s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono (Icc_subset_Icc_right ht.2)
  have hd : ∀ s ∈ Ioo 0 t, HasDerivAt f (f' s) s := by
    intro s hs
    exact (hf_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  have hint : IntervalIntegrable f' volume 0 t :=
    (hf'_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hd hint
  have hsub : f t = f 0 + ∫ s in (0 : ℝ)..t, f' s := by linarith
  have hb0 : 0 ≤ b := (abs_nonneg (f' 0)).trans (hf'_le 0 ⟨le_rfl, ht.1.trans ht.2⟩)
  calc |f t|
      = |f 0 + ∫ s in (0 : ℝ)..t, f' s| := by rw [hsub]
    _ ≤ |f 0| + |∫ s in (0 : ℝ)..t, f' s| := abs_add_le _ _
    _ ≤ |f 0| + ∫ s in (0 : ℝ)..t, |f' s| := by
        gcongr
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := f') ht.1
    _ ≤ |f 0| + ∫ _s in (0 : ℝ)..t, b := by
        gcongr
        apply intervalIntegral.integral_mono_on ht.1
        · exact (hf'_cont.mono (Icc_subset_Icc_right ht.2)).abs.intervalIntegrable_of_Icc ht.1
        · exact intervalIntegrable_const
        · intro s hs
          exact hf'_le s ⟨hs.1, hs.2.trans ht.2⟩
    _ = |f 0| + t * b := by simp [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ |f 0| + T * b := by gcongr; exact ht.2

/-! ### Space-Time Div-Curl Estimate (`divCurl_lemma`) -/

/-- Space-time `L¹` bilinear div-curl estimate for two balance laws
`∂_t f¹¹ + ∂_r f¹² = G¹` and `∂_t f²¹ - ∂_r f²² = G²` on `[0, T] × (0, ∞)` with boundary
decay `f¹²(t, r) → 0` as `r → 0⁺` and `f²²(t, r) → 0` as `r → ∞`. -/
theorem divCurl_lemma {T : ℝ} (hT : 0 < T)
    {f11 f12 f21 f22 G1 G2 df11_t df12_r df21_t df22_r : ℝ → ℝ → ℝ}
    (hf11_t : ∀ t ∈ Icc 0 T, ∀ r > 0,
      HasDerivWithinAt (fun s ↦ f11 s r) (df11_t t r) (Icc 0 T) t)
    (hf12_r : ∀ t ∈ Icc 0 T, ∀ r > 0,
      HasDerivAt (fun ρ ↦ f12 t ρ) (df12_r t r) r)
    (hbal1 : ∀ t ∈ Icc 0 T, ∀ r > 0, df11_t t r + df12_r t r = G1 t r)
    (hf21_t : ∀ t ∈ Icc 0 T, ∀ r > 0,
      HasDerivWithinAt (fun s ↦ f21 s r) (df21_t t r) (Icc 0 T) t)
    (hf22_r : ∀ t ∈ Icc 0 T, ∀ r > 0,
      HasDerivAt (fun ρ ↦ f22 t ρ) (df22_r t r) r)
    (hbal2 : ∀ t ∈ Icc 0 T, ∀ r > 0, df21_t t r - df22_r t r = G2 t r)
    (hf12_zero : ∀ t ∈ Icc 0 T, Tendsto (fun r ↦ f12 t r) (𝓝[>] 0) (𝓝 0))
    (hf22_infty : ∀ t ∈ Icc 0 T, Tendsto (fun r ↦ f22 t r) atTop (𝓝 0))
    (hf11_cont : ContinuousOn (Function.uncurry f11) (Icc 0 T ×ˢ Ioi 0))
    (hf12_cont : ContinuousOn (Function.uncurry f12) (Icc 0 T ×ˢ Ioi 0))
    (hf21_cont : ContinuousOn (Function.uncurry f21) (Icc 0 T ×ˢ Ioi 0))
    (hf22_cont : ContinuousOn (Function.uncurry f22) (Icc 0 T ×ˢ Ioi 0))
    (hG1_cont : ContinuousOn (Function.uncurry G1) (Icc 0 T ×ˢ Ioi 0))
    (hG2_cont : ContinuousOn (Function.uncurry G2) (Icc 0 T ×ˢ Ioi 0))
    (hdf11_cont : ContinuousOn (Function.uncurry df11_t) (Icc 0 T ×ˢ Ioi 0))
    (hdf21_cont : ContinuousOn (Function.uncurry df21_t) (Icc 0 T ×ˢ Ioi 0))
    (hf11_int : ∀ t ∈ Icc 0 T, IntegrableOn (f11 t) (Ioi 0))
    (hf21_int : ∀ t ∈ Icc 0 T, IntegrableOn (f21 t) (Ioi 0))
    (hG1_int : ∀ t ∈ Icc 0 T, IntegrableOn (G1 t) (Ioi 0))
    (hG2_int : ∀ t ∈ Icc 0 T, IntegrableOn (G2 t) (Ioi 0))
    (hG1_time : IntegrableOn (fun t ↦ ∫ r in Ioi 0, |G1 t r|) (Ioc 0 T))
    (hG2_time : IntegrableOn (fun t ↦ ∫ r in Ioi 0, |G2 t r|) (Ioc 0 T))
    (hb11 : ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
      ∀ t ∈ Icc 0 T, ∀ r > 0, |df11_t t r| ≤ b r)
    (hb21_t : ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
      ∀ t ∈ Icc 0 T, ∀ r > 0, |df21_t t r| ≤ b r)
    (hsup11 : BddAbove ((fun t ↦ ∫ r in Ioi 0, |f11 t r|) '' Icc 0 T))
    (hsup21 : BddAbove ((fun t ↦ ∫ r in Ioi 0, |f21 t r|) '' Icc 0 T)) :
    |∫ t in Ioc 0 T, ∫ r in Ioi 0, (f11 t r * f22 t r + f12 t r * f21 t r)| ≤
      ((∫ r in Ioi 0, |f11 0 r|) + sSup ((fun t ↦ ∫ r in Ioi 0, |f11 t r|) '' Icc 0 T) +
        ∫ t in Ioc 0 T, ∫ r in Ioi 0, |G1 t r|) *
      ((∫ r in Ioi 0, |f21 0 r|) + sSup ((fun t ↦ ∫ r in Ioi 0, |f21 t r|) '' Icc 0 T) +
        ∫ t in Ioc 0 T, ∫ r in Ioi 0, |G2 t r|) := by
  obtain ⟨b11, hb11_int, hb11_le⟩ := hb11
  obtain ⟨b21t, hb21t_int, hb21t_le⟩ := hb21_t
  let F : ℝ → ℝ → ℝ := fun t r ↦ ∫ s in Ioc 0 r, f11 t s
  let Ft : ℝ → ℝ → ℝ := fun t r ↦ ∫ s in Ioc 0 r, df11_t t s
  let IG1 : ℝ → ℝ → ℝ := fun t r ↦ ∫ s in Ioc 0 r, G1 t s
  let Phi : ℝ → ℝ := fun t ↦ ∫ r in Ioi 0, F t r * f21 t r
  let Phi' : ℝ → ℝ := fun t ↦ ∫ r in Ioi 0, (Ft t r * f21 t r + F t r * df21_t t r)
  let aSup : ℝ := sSup ((fun t ↦ ∫ r in Ioi 0, |f11 t r|) '' Icc 0 T)
  let bSup : ℝ := sSup ((fun t ↦ ∫ r in Ioi 0, |f21 t r|) '' Icc 0 T)
  have h0Icc : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTIcc : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have ha_le : ∀ t ∈ Icc 0 T, ∫ r in Ioi 0, |f11 t r| ≤ aSup := fun t ht ↦
    le_csSup hsup11 ⟨t, ht, rfl⟩
  have hb_le : ∀ t ∈ Icc 0 T, ∫ r in Ioi 0, |f21 t r| ≤ bSup := fun t ht ↦
    le_csSup hsup21 ⟨t, ht, rfl⟩
  have haSup_nn : 0 ≤ aSup :=
    (setIntegral_nonneg measurableSet_Ioi fun r _ ↦ abs_nonneg _).trans (ha_le 0 h0Icc)
  have hbSup_nn : 0 ≤ bSup :=
    (setIntegral_nonneg measurableSet_Ioi fun r _ ↦ abs_nonneg _).trans (hb_le 0 h0Icc)
  -- Slice continuity helpers
  have hf11_slice_cont : ∀ t ∈ Icc 0 T, ContinuousOn (f11 t) (Ioi 0) := fun t ht ↦
    hf11_cont.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨ht, hr⟩
  have hf12_slice_cont : ∀ t ∈ Icc 0 T, ContinuousOn (f12 t) (Ioi 0) := fun t ht ↦
    hf12_cont.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨ht, hr⟩
  have hf22_slice_cont : ∀ t ∈ Icc 0 T, ContinuousOn (f22 t) (Ioi 0) := fun t ht ↦
    hf22_cont.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨ht, hr⟩
  have hdf11_slice_cont : ∀ t ∈ Icc 0 T, ContinuousOn (df11_t t) (Ioi 0) := fun t ht ↦
    hdf11_cont.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨ht, hr⟩
  have hdf21_slice_cont : ∀ t ∈ Icc 0 T, ContinuousOn (df21_t t) (Ioi 0) := fun t ht ↦
    hdf21_cont.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨ht, hr⟩
  -- Slice integrability of df11_t and df21_t
  have hdf11_int : ∀ t ∈ Icc 0 T, IntegrableOn (df11_t t) (Ioi 0) := by
    intro t ht
    refine Integrable.mono' hb11_int
      ((hdf11_slice_cont t ht).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    exact hb11_le t ht r hr
  have hdf21_int : ∀ t ∈ Icc 0 T, IntegrableOn (df21_t t) (Ioi 0) := by
    intro t ht
    refine Integrable.mono' hb21t_int
      ((hdf21_slice_cont t ht).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    exact hb21t_le t ht r hr
  -- Bounds on F, Ft, IG1
  have hF_bound : ∀ t ∈ Icc 0 T, ∀ r : ℝ, |F t r| ≤ ∫ s in Ioi 0, |f11 t s| :=
    fun t ht r ↦ abs_integral_Ioc_le_Ioi (hf11_int t ht) r
  have hF_sup : ∀ t ∈ Icc 0 T, ∀ r : ℝ, |F t r| ≤ aSup := fun t ht r ↦
    (hF_bound t ht r).trans (ha_le t ht)
  have hFt_bound : ∀ t ∈ Icc 0 T, ∀ r : ℝ, |Ft t r| ≤ ∫ s in Ioi 0, b11 s := by
    intro t ht r
    calc |Ft t r|
        ≤ ∫ s in Ioi 0, |df11_t t s| := abs_integral_Ioc_le_Ioi (hdf11_int t ht) r
      _ ≤ ∫ s in Ioi 0, b11 s := by
          apply setIntegral_mono_on (hdf11_int t ht).abs hb11_int measurableSet_Ioi
          intro s (hs : 0 < s)
          exact hb11_le t ht s hs
  have hIG1_bound : ∀ t ∈ Icc 0 T, ∀ r : ℝ, |IG1 t r| ≤ ∫ s in Ioi 0, |G1 t s| :=
    fun t ht r ↦ abs_integral_Ioc_le_Ioi (hG1_int t ht) r
  -- Uniform bound on |f21 t r| via FTC in t
  have hf21_unif : ∀ t ∈ Icc 0 T, ∀ r > 0, |f21 t r| ≤ |f21 0 r| + T * b21t r := by
    intro t ht r hr
    have hcont_df : ContinuousOn (fun s ↦ df21_t s r) (Icc 0 T) :=
      hdf21_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, hr⟩
    exact le_of_ftc_Icc (fun s hs ↦ hf21_t s hs r hr) hcont_df
      (fun s hs ↦ hb21t_le s hs r hr) ht
  -- Step 1: ∂_t F + f12 = IG1
  have hF_deriv_t : ∀ t ∈ Icc 0 T, ∀ r > 0,
      HasDerivWithinAt (fun s ↦ F s r) (Ft t r) (Icc 0 T) t := by
    intro t ht r hr
    refine hasDerivWithinAt_setIntegral_Icc measurableSet_Ioc (bound := b11) ht ?_ ?_ ?_ ?_ ?_
    · exact fun s hs ↦ ((hf11_int s hs).mono_set Ioc_subset_Ioi_self).aestronglyMeasurable
    · exact (hf11_int t ht).mono_set Ioc_subset_Ioi_self
    · exact fun s hs a ha ↦ hb11_le s hs a ha.1
    · exact hb11_int.mono_set Ioc_subset_Ioi_self
    · exact fun s hs a ha ↦ hf11_t s hs a ha.1
  have hdf12_int : ∀ t ∈ Icc 0 T, IntegrableOn (df12_r t) (Ioi 0) := by
    intro t ht
    have hsub : IntegrableOn (fun r ↦ G1 t r - df11_t t r) (Ioi 0) :=
      (hG1_int t ht).sub (hdf11_int t ht)
    exact IntegrableOn.congr_fun hsub
      (fun r (hr : 0 < r) ↦ by linarith [hbal1 t ht r hr]) measurableSet_Ioi
  have hdf22_int : ∀ t ∈ Icc 0 T, IntegrableOn (df22_r t) (Ioi 0) := by
    intro t ht
    have hsub : IntegrableOn (fun r ↦ df21_t t r - G2 t r) (Ioi 0) :=
      (hdf21_int t ht).sub (hG2_int t ht)
    exact IntegrableOn.congr_fun hsub
      (fun r (hr : 0 < r) ↦ by linarith [hbal2 t ht r hr]) measurableSet_Ioi
  have hftc12 : ∀ t ∈ Icc 0 T, ∀ r > 0, Ft t r + f12 t r = IG1 t r := by
    intro t ht r hr
    have hint12 : IntervalIntegrable (df12_r t) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
        ((hdf12_int t ht).mono_set Ioc_subset_Ioi_self)
    have hlim_r : Tendsto (fun ρ ↦ f12 t ρ) (𝓝[<] r) (𝓝 (f12 t r)) :=
      (hf12_r t ht r hr).continuousAt.continuousWithinAt.tendsto
    have hval12 : ∫ s in Ioc 0 r, df12_r t s = f12 t r := by
      rw [← intervalIntegral.integral_of_le hr.le]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr
        (fun s hs ↦ hf12_r t ht s hs.1) hint12 (hf12_zero t ht) hlim_r
      linarith
    have hint11 : IntegrableOn (df11_t t) (Ioc 0 r) :=
      (hdf11_int t ht).mono_set Ioc_subset_Ioi_self
    have hint12' : IntegrableOn (df12_r t) (Ioc 0 r) :=
      (hdf12_int t ht).mono_set Ioc_subset_Ioi_self
    have hsum : ∫ s in Ioc 0 r, (df11_t t s + df12_r t s) = Ft t r + f12 t r := by
      rw [integral_add hint11 hint12', hval12]
    rw [← hsum]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    exact hbal1 t ht s hs.1
  -- Step 2: Boundedness of f12 and f22 on Ioi 0, and integration by parts in r
  have hf12_bound : ∀ t ∈ Icc 0 T, ∀ r > 0, |f12 t r| ≤ ∫ s in Ioi 0, |df12_r t s| := by
    intro t ht r hr
    have hint12 : IntervalIntegrable (df12_r t) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
        ((hdf12_int t ht).mono_set Ioc_subset_Ioi_self)
    have hlim_r : Tendsto (fun ρ ↦ f12 t ρ) (𝓝[<] r) (𝓝 (f12 t r)) :=
      (hf12_r t ht r hr).continuousAt.continuousWithinAt.tendsto
    have hval12 : f12 t r = ∫ s in Ioc 0 r, df12_r t s := by
      rw [← intervalIntegral.integral_of_le hr.le]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr
        (fun s hs ↦ hf12_r t ht s hs.1) hint12 (hf12_zero t ht) hlim_r
      linarith
    rw [hval12]
    exact abs_integral_Ioc_le_Ioi (hdf12_int t ht) r
  have hf22_bound : ∀ t ∈ Icc 0 T, ∀ r > 0, |f22 t r| ≤ ∫ s in Ioi 0, |df22_r t s| := by
    intro t ht r hr
    have hcont : ContinuousWithinAt (f22 t) (Ici r) r :=
      (hf22_r t ht r hr).continuousAt.continuousWithinAt
    have hd : ∀ s ∈ Ioi r, HasDerivAt (f22 t) (df22_r t s) s := fun s hs ↦
      hf22_r t ht s (hr.trans hs)
    have hint : IntegrableOn (df22_r t) (Ioi r) :=
      (hdf22_int t ht).mono_set (Ioi_subset_Ioi hr.le)
    have hval : ∫ s in Ioi r, df22_r t s = -f22 t r := by
      have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hd hint (hf22_infty t ht)
      linarith
    have heq : f22 t r = - ∫ s in Ioi r, df22_r t s := by linarith
    rw [heq, abs_neg]
    calc |∫ s in Ioi r, df22_r t s|
        ≤ ∫ s in Ioi r, |df22_r t s| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ df22_r t s)
      _ ≤ ∫ s in Ioi 0, |df22_r t s| :=
          setIntegral_mono_set (hdf22_int t ht).abs (ae_of_all _ fun s ↦ abs_nonneg _)
            (Ioi_subset_Ioi hr.le).eventuallySubset
  have hibp : ∀ t ∈ Icc 0 T,
      ∫ r in Ioi 0, f11 t r * f22 t r = - ∫ r in Ioi 0, df22_r t r * F t r := by
    intro t ht
    have hF_cont : ContinuousOn (F t) (Ioi 0) := continuousOn_integral_Ioc_Ioi (hf11_int t ht)
    have hu : ∀ r ∈ Ioi 0, HasDerivAt (F t) (f11 t r) r := fun r hr ↦
      hasDerivAt_integral_Ioc_of_continuousOn (hf11_slice_cont t ht) (hf11_int t ht) hr
    have hv : ∀ r ∈ Ioi 0, HasDerivAt (f22 t) (df22_r t r) r := fun r hr ↦ hf22_r t ht r hr
    have huv' : IntegrableOn (F t * df22_r t) (Ioi 0) :=
      integrableOn_mul_of_bounded hF_cont (fun r _ ↦ hF_sup t ht r) (hdf22_int t ht)
    have hu'v : IntegrableOn (f11 t * f22 t) (Ioi 0) :=
      IntegrableOn.congr_fun
        (integrableOn_mul_of_bounded (hf22_slice_cont t ht) (hf22_bound t ht) (hf11_int t ht))
        (fun r _ ↦ mul_comm _ _) measurableSet_Ioi
    have h_zero : Tendsto (F t * f22 t) (𝓝[>] 0) (𝓝 0) := by
      have hF0 := tendsto_integral_Ioc_zero (hf11_int t ht)
      let C2 := ∫ s in Ioi 0, |df22_r t s|
      have hnorm : Tendsto (fun r ↦ |F t r| * C2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hF0.abs.mul_const C2)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hnorm (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hf22_bound t ht r hr) (abs_nonneg _)
    have h_infty : Tendsto (F t * f22 t) atTop (𝓝 0) := by
      have hnorm : Tendsto (fun r ↦ aSup * |f22 t r|) atTop (𝓝 0) := by
        simpa using ((hf22_infty t ht).abs.const_mul aSup)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hnorm (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hF_sup t ht r) (abs_nonneg _)
    have hres := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
    simp only [sub_zero, zero_sub] at hres
    have hcomm : ∫ r in Ioi 0, F t r * df22_r t r = ∫ r in Ioi 0, df22_r t r * F t r :=
      setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ mul_comm _ _
    linarith
  -- Step 3: Differentiating Phi(t) on Icc 0 T
  have hPhi_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt Phi (Phi' t) (Icc 0 T) t := by
    intro t ht
    let B1 : ℝ := ∫ s in Ioi 0, b11 s
    let bound : ℝ → ℝ := fun r ↦ B1 * (|f21 0 r| + T * b21t r) + aSup * b21t r
    have hbound_int : IntegrableOn bound (Ioi 0) :=
      (((hf21_int 0 h0Icc).abs.add (hb21t_int.const_mul T)).const_mul B1).add
        (hb21t_int.const_mul aSup)
    refine hasDerivWithinAt_setIntegral_Icc measurableSet_Ioi
      (H := fun s r ↦ F s r * f21 s r)
      (H' := fun s r ↦ Ft s r * f21 s r + F s r * df21_t s r)
      (bound := bound) ht ?_ ?_ ?_ hbound_int ?_
    · intro s hs
      exact (integrableOn_mul_of_bounded (continuousOn_integral_Ioc_Ioi (hf11_int s hs))
        (fun r _ ↦ hF_sup s hs r) (hf21_int s hs)).aestronglyMeasurable
    · exact integrableOn_mul_of_bounded (continuousOn_integral_Ioc_Ioi (hf11_int t ht))
        (fun r _ ↦ hF_sup t ht r) (hf21_int t ht)
    · intro s hs r (hr : 0 < r)
      calc |Ft s r * f21 s r + F s r * df21_t s r|
          ≤ |Ft s r * f21 s r| + |F s r * df21_t s r| := abs_add_le _ _
        _ = |Ft s r| * |f21 s r| + |F s r| * |df21_t s r| := by rw [abs_mul, abs_mul]
        _ ≤ B1 * (|f21 0 r| + T * b21t r) + aSup * b21t r := by
            gcongr
            · exact (abs_nonneg _).trans (hFt_bound 0 h0Icc 0)
            · exact hFt_bound s hs r
            · exact hf21_unif s hs r hr
            · exact hF_sup s hs r
            · exact hb21t_le s hs r hr
    · intro s hs r (hr : 0 < r)
      exact (hF_deriv_t s hs r hr).mul (hf21_t s hs r hr)
  -- Step 4: Pointwise-in-t identity
  have hptwise : ∀ t ∈ Icc 0 T,
      ∫ r in Ioi 0, (f11 t r * f22 t r + f12 t r * f21 t r) =
        -Phi' t + (∫ r in Ioi 0, f21 t r * IG1 t r) + (∫ r in Ioi 0, G2 t r * F t r) := by
    intro t ht
    have hF_cont := continuousOn_integral_Ioc_Ioi (hf11_int t ht)
    have hFt_cont := continuousOn_integral_Ioc_Ioi (hdf11_int t ht)
    have hIG1_cont := continuousOn_integral_Ioc_Ioi (hG1_int t ht)
    have h11_22 : IntegrableOn (fun r ↦ f11 t r * f22 t r) (Ioi 0) :=
      IntegrableOn.congr_fun
        (integrableOn_mul_of_bounded (hf22_slice_cont t ht) (hf22_bound t ht) (hf11_int t ht))
        (fun r _ ↦ mul_comm _ _) measurableSet_Ioi
    have h12_21 : IntegrableOn (fun r ↦ f12 t r * f21 t r) (Ioi 0) :=
      integrableOn_mul_of_bounded (hf12_slice_cont t ht) (hf12_bound t ht) (hf21_int t ht)
    have hFt_21 : IntegrableOn (fun r ↦ Ft t r * f21 t r) (Ioi 0) :=
      integrableOn_mul_of_bounded hFt_cont (fun r _ ↦ hFt_bound t ht r) (hf21_int t ht)
    have hF_df21 : IntegrableOn (fun r ↦ F t r * df21_t t r) (Ioi 0) :=
      integrableOn_mul_of_bounded hF_cont (fun r _ ↦ hF_sup t ht r) (hdf21_int t ht)
    have hF_df22 : IntegrableOn (fun r ↦ df22_r t r * F t r) (Ioi 0) :=
      IntegrableOn.congr_fun
        (integrableOn_mul_of_bounded hF_cont (fun r _ ↦ hF_sup t ht r) (hdf22_int t ht))
        (fun r _ ↦ mul_comm _ _) measurableSet_Ioi
    have h21_IG1 : IntegrableOn (fun r ↦ f21 t r * IG1 t r) (Ioi 0) :=
      IntegrableOn.congr_fun
        (integrableOn_mul_of_bounded hIG1_cont (fun r _ ↦ hIG1_bound t ht r) (hf21_int t ht))
        (fun r _ ↦ mul_comm _ _) measurableSet_Ioi
    have hG2_F : IntegrableOn (fun r ↦ G2 t r * F t r) (Ioi 0) :=
      IntegrableOn.congr_fun
        (integrableOn_mul_of_bounded hF_cont (fun r _ ↦ hF_sup t ht r) (hG2_int t ht))
        (fun r _ ↦ mul_comm _ _) measurableSet_Ioi
    have hPhi'_r : IntegrableOn (fun r ↦ Ft t r * f21 t r + F t r * df21_t t r) (Ioi 0) :=
      hFt_21.add hF_df21
    have hPhi'_sub : IntegrableOn
        (fun r ↦ (Ft t r * f21 t r + F t r * df21_t t r) - df22_r t r * F t r) (Ioi 0) :=
      hPhi'_r.sub hF_df22
    have h_lhs : Phi' t + ∫ r in Ioi 0, (f11 t r * f22 t r + f12 t r * f21 t r) =
        ∫ r in Ioi 0, (f21 t r * IG1 t r + G2 t r * F t r) := by
      rw [integral_add h11_22 h12_21, hibp t ht]
      have hPhi'_eq : Phi' t = ∫ r in Ioi 0, (Ft t r * f21 t r + F t r * df21_t t r) := rfl
      rw [hPhi'_eq]
      have hsum1 : (∫ r in Ioi 0, (Ft t r * f21 t r + F t r * df21_t t r)) +
          (-∫ r in Ioi 0, df22_r t r * F t r) + ∫ r in Ioi 0, f12 t r * f21 t r =
          ∫ r in Ioi 0, ((Ft t r * f21 t r + F t r * df21_t t r) -
            df22_r t r * F t r + f12 t r * f21 t r) := by
        rw [← sub_eq_add_neg, ← integral_sub hPhi'_r hF_df22, ← integral_add hPhi'_sub h12_21]
      rw [← add_assoc, hsum1]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have h1 := hftc12 t ht r hr
      have h2 := hbal2 t ht r hr
      calc (Ft t r * f21 t r + F t r * df21_t t r) - df22_r t r * F t r + f12 t r * f21 t r
          = f21 t r * (Ft t r + f12 t r) + (df21_t t r - df22_r t r) * F t r := by ring
        _ = f21 t r * IG1 t r + G2 t r * F t r := by rw [h1, h2]
    rw [integral_add h21_IG1 hG2_F] at h_lhs
    linarith
  -- Step 5: Time integrability and FTC in t
  let μ₁ := volume.restrict (Ioc (0 : ℝ) T)
  have hPhi'_int : IntegrableOn Phi' (Ioc 0 T) := by
    have hm : AEStronglyMeasurable Phi' μ₁ :=
      (((aestronglyMeasurable_integral_Ioc_prod hdf11_cont).mul
          (aestronglyMeasurable_Ioc_prod hf21_cont)).add
        ((aestronglyMeasurable_integral_Ioc_prod hf11_cont).mul
          (aestronglyMeasurable_Ioc_prod hdf21_cont))).integral_prod_right'
    let C_Phi' : ℝ := (∫ s in Ioi 0, b11 s) * bSup + aSup * (∫ s in Ioi 0, b21t s)
    have hconst : IntegrableOn (fun _ ↦ C_Phi') (Ioc 0 T) :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine Integrable.mono' hconst hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htIcc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    have hF_cont := continuousOn_integral_Ioc_Ioi (hf11_int t htIcc)
    have hFt_cont := continuousOn_integral_Ioc_Ioi (hdf11_int t htIcc)
    have hFt_21 : IntegrableOn (fun r ↦ Ft t r * f21 t r) (Ioi 0) :=
      integrableOn_mul_of_bounded hFt_cont (fun r _ ↦ hFt_bound t htIcc r) (hf21_int t htIcc)
    have hF_df21 : IntegrableOn (fun r ↦ F t r * df21_t t r) (Ioi 0) :=
      integrableOn_mul_of_bounded hF_cont (fun r _ ↦ hF_sup t htIcc r) (hdf21_int t htIcc)
    have hb11_nn : 0 ≤ ∫ s in Ioi 0, b11 s :=
      setIntegral_nonneg measurableSet_Ioi fun r (hr : r ∈ Ioi 0) ↦
        (abs_nonneg _).trans (hb11_le 0 h0Icc r hr)
    rw [Real.norm_eq_abs]
    calc |Phi' t|
        ≤ ∫ r in Ioi 0, |Ft t r * f21 t r + F t r * df21_t t r| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun r ↦ Ft t r * f21 t r + F t r * df21_t t r)
      _ ≤ ∫ r in Ioi 0, ((∫ s in Ioi 0, b11 s) * |f21 t r| + aSup * b21t r) := by
          apply setIntegral_mono_on (hFt_21.add hF_df21).abs
            (((hf21_int t htIcc).abs.const_mul _).add (hb21t_int.const_mul aSup))
            measurableSet_Ioi
          intro r (hr : 0 < r)
          calc |Ft t r * f21 t r + F t r * df21_t t r|
              ≤ |Ft t r * f21 t r| + |F t r * df21_t t r| := abs_add_le _ _
            _ = |Ft t r| * |f21 t r| + |F t r| * |df21_t t r| := by rw [abs_mul, abs_mul]
            _ ≤ (∫ s in Ioi 0, b11 s) * |f21 t r| + aSup * b21t r := by
                gcongr
                · exact hFt_bound t htIcc r
                · exact hF_sup t htIcc r
                · exact hb21t_le t htIcc r hr
      _ = (∫ s in Ioi 0, b11 s) * (∫ r in Ioi 0, |f21 t r|) + aSup * (∫ r in Ioi 0, b21t r) := by
          rw [integral_add ((hf21_int t htIcc).abs.const_mul _) (hb21t_int.const_mul aSup),
            integral_const_mul, integral_const_mul]
      _ ≤ C_Phi' :=
          add_le_add (mul_le_mul_of_nonneg_left (hb_le t htIcc) hb11_nn) le_rfl
  have hA2_int : IntegrableOn (fun t ↦ ∫ r in Ioi 0, f21 t r * IG1 t r) (Ioc 0 T) := by
    have hm : AEStronglyMeasurable (fun t ↦ ∫ r in Ioi 0, f21 t r * IG1 t r) μ₁ :=
      ((aestronglyMeasurable_Ioc_prod hf21_cont).mul
        (aestronglyMeasurable_integral_Ioc_prod hG1_cont)).integral_prod_right'
    refine Integrable.mono' (hG1_time.const_mul bSup) hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htIcc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    have hIG1_cont := continuousOn_integral_Ioc_Ioi (hG1_int t htIcc)
    have h21_IG1 : IntegrableOn (fun r ↦ f21 t r * IG1 t r) (Ioi 0) :=
      IntegrableOn.congr_fun
        (integrableOn_mul_of_bounded hIG1_cont (fun r _ ↦ hIG1_bound t htIcc r)
          (hf21_int t htIcc))
        (fun r _ ↦ mul_comm _ _) measurableSet_Ioi
    have hg1_slice_nn : 0 ≤ ∫ s in Ioi 0, |G1 t s| :=
      setIntegral_nonneg measurableSet_Ioi fun s _ ↦ abs_nonneg _
    rw [Real.norm_eq_abs]
    calc |∫ r in Ioi 0, f21 t r * IG1 t r|
        ≤ ∫ r in Ioi 0, |f21 t r * IG1 t r| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun r ↦ f21 t r * IG1 t r)
      _ ≤ ∫ r in Ioi 0, (|f21 t r| * ∫ s in Ioi 0, |G1 t s|) := by
          apply setIntegral_mono_on h21_IG1.abs
            ((hf21_int t htIcc).abs.mul_const _) measurableSet_Ioi
          intro r _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hIG1_bound t htIcc r) (abs_nonneg _)
      _ = (∫ r in Ioi 0, |f21 t r|) * (∫ s in Ioi 0, |G1 t s|) := by
          rw [integral_mul_const]
      _ ≤ bSup * ∫ s in Ioi 0, |G1 t s| :=
          mul_le_mul_of_nonneg_right (hb_le t htIcc) hg1_slice_nn
  have hA3_int : IntegrableOn (fun t ↦ ∫ r in Ioi 0, G2 t r * F t r) (Ioc 0 T) := by
    have hm : AEStronglyMeasurable (fun t ↦ ∫ r in Ioi 0, G2 t r * F t r) μ₁ :=
      ((aestronglyMeasurable_Ioc_prod hG2_cont).mul
        (aestronglyMeasurable_integral_Ioc_prod hf11_cont)).integral_prod_right'
    refine Integrable.mono' (hG2_time.const_mul aSup) hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htIcc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    have hF_cont := continuousOn_integral_Ioc_Ioi (hf11_int t htIcc)
    have hG2_F : IntegrableOn (fun r ↦ G2 t r * F t r) (Ioi 0) :=
      IntegrableOn.congr_fun
        (integrableOn_mul_of_bounded hF_cont (fun r _ ↦ hF_sup t htIcc r) (hG2_int t htIcc))
        (fun r _ ↦ mul_comm _ _) measurableSet_Ioi
    rw [Real.norm_eq_abs]
    calc |∫ r in Ioi 0, G2 t r * F t r|
        ≤ ∫ r in Ioi 0, |G2 t r * F t r| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun r ↦ G2 t r * F t r)
      _ ≤ ∫ r in Ioi 0, (|G2 t r| * aSup) := by
          apply setIntegral_mono_on hG2_F.abs ((hG2_int t htIcc).abs.mul_const aSup)
            measurableSet_Ioi
          intro r _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hF_sup t htIcc r) (abs_nonneg _)
      _ = (∫ r in Ioi 0, |G2 t r|) * aSup := integral_mul_const _ _
      _ = aSup * ∫ r in Ioi 0, |G2 t r| := mul_comm _ _
  have hPhi_ftc : ∫ t in Ioc 0 T, Phi' t = Phi T - Phi 0 := by
    rw [← intervalIntegral.integral_of_le hT.le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (fun t ht ↦ (hPhi_deriv t ht).continuousWithinAt) ?_ ?_
    · intro t ht
      exact (hPhi_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hPhi'_int
  have h_id_int :
      ∫ t in Ioc 0 T, ∫ r in Ioi 0, (f11 t r * f22 t r + f12 t r * f21 t r) =
        (Phi 0 - Phi T) + (∫ t in Ioc 0 T, ∫ r in Ioi 0, f21 t r * IG1 t r) +
          (∫ t in Ioc 0 T, ∫ r in Ioi 0, G2 t r * F t r) := by
    have h1 : ∫ t in Ioc 0 T, ∫ r in Ioi 0, (f11 t r * f22 t r + f12 t r * f21 t r) =
        ∫ t in Ioc 0 T,
          (-Phi' t + (∫ r in Ioi 0, f21 t r * IG1 t r) + (∫ r in Ioi 0, G2 t r * F t r)) :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hptwise t (Ioc_subset_Icc_self ht)
    have hneg_Phi' : IntegrableOn (fun t ↦ -Phi' t) (Ioc 0 T) := hPhi'_int.neg
    have h12 : IntegrableOn (fun t ↦ -Phi' t + ∫ r in Ioi 0, f21 t r * IG1 t r) (Ioc 0 T) :=
      hneg_Phi'.add hA2_int
    rw [h1, integral_add h12 hA3_int, integral_add hneg_Phi' hA2_int, integral_neg, hPhi_ftc]
    ring
  -- Step 6: Bound |A1|, |A2|, |A3| and finish
  have hPhi_le : ∀ t ∈ Icc 0 T,
      |Phi t| ≤ (∫ r in Ioi 0, |f11 t r|) * (∫ r in Ioi 0, |f21 t r|) := by
    intro t ht
    have hF_cont := continuousOn_integral_Ioc_Ioi (hf11_int t ht)
    have hF_21 : IntegrableOn (fun r ↦ F t r * f21 t r) (Ioi 0) :=
      integrableOn_mul_of_bounded hF_cont (fun r _ ↦ hF_sup t ht r) (hf21_int t ht)
    calc |Phi t|
        ≤ ∫ r in Ioi 0, |F t r * f21 t r| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun r ↦ F t r * f21 t r)
      _ ≤ ∫ r in Ioi 0, ((∫ s in Ioi 0, |f11 t s|) * |f21 t r|) := by
          apply setIntegral_mono_on hF_21.abs ((hf21_int t ht).abs.const_mul _)
            measurableSet_Ioi
          intro r _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hF_bound t ht r) (abs_nonneg _)
      _ = (∫ r in Ioi 0, |f11 t r|) * (∫ r in Ioi 0, |f21 t r|) := integral_const_mul _ _
  have hA1 : |Phi 0 - Phi T| ≤
      (∫ r in Ioi 0, |f11 0 r|) * (∫ r in Ioi 0, |f21 0 r|) + aSup * bSup := by
    have haT_nn : 0 ≤ ∫ r in Ioi 0, |f11 T r| :=
      setIntegral_nonneg measurableSet_Ioi fun r _ ↦ abs_nonneg _
    have hbT_nn : 0 ≤ ∫ r in Ioi 0, |f21 T r| :=
      setIntegral_nonneg measurableSet_Ioi fun r _ ↦ abs_nonneg _
    calc |Phi 0 - Phi T|
        ≤ |Phi 0| + |Phi T| := abs_sub _ _
      _ ≤ (∫ r in Ioi 0, |f11 0 r|) * (∫ r in Ioi 0, |f21 0 r|) +
            (∫ r in Ioi 0, |f11 T r|) * (∫ r in Ioi 0, |f21 T r|) :=
          add_le_add (hPhi_le 0 h0Icc) (hPhi_le T hTIcc)
      _ ≤ (∫ r in Ioi 0, |f11 0 r|) * (∫ r in Ioi 0, |f21 0 r|) + aSup * bSup :=
          add_le_add le_rfl (mul_le_mul (ha_le T hTIcc) (hb_le T hTIcc) hbT_nn haSup_nn)
  have hA2 : |∫ t in Ioc 0 T, ∫ r in Ioi 0, f21 t r * IG1 t r| ≤
      bSup * ∫ t in Ioc 0 T, ∫ r in Ioi 0, |G1 t r| := by
    calc |∫ t in Ioc 0 T, ∫ r in Ioi 0, f21 t r * IG1 t r|
        ≤ ∫ t in Ioc 0 T, |∫ r in Ioi 0, f21 t r * IG1 t r| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun t ↦ ∫ r in Ioi 0, f21 t r * IG1 t r)
      _ ≤ ∫ t in Ioc 0 T, (bSup * ∫ r in Ioi 0, |G1 t r|) := by
          apply setIntegral_mono_on hA2_int.abs (hG1_time.const_mul bSup) measurableSet_Ioc
          intro t ht
          have htIcc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
          have hIG1_cont := continuousOn_integral_Ioc_Ioi (hG1_int t htIcc)
          have h21_IG1 : IntegrableOn (fun r ↦ f21 t r * IG1 t r) (Ioi 0) :=
            IntegrableOn.congr_fun
              (integrableOn_mul_of_bounded hIG1_cont (fun r _ ↦ hIG1_bound t htIcc r)
                (hf21_int t htIcc))
              (fun r _ ↦ mul_comm _ _) measurableSet_Ioi
          have hg1_slice_nn : 0 ≤ ∫ s in Ioi 0, |G1 t s| :=
            setIntegral_nonneg measurableSet_Ioi fun s _ ↦ abs_nonneg _
          calc |∫ r in Ioi 0, f21 t r * IG1 t r|
              ≤ ∫ r in Ioi 0, |f21 t r * IG1 t r| := by
                simpa [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (fun r ↦ f21 t r * IG1 t r)
            _ ≤ ∫ r in Ioi 0, (|f21 t r| * ∫ s in Ioi 0, |G1 t s|) := by
                apply setIntegral_mono_on h21_IG1.abs
                  ((hf21_int t htIcc).abs.mul_const _) measurableSet_Ioi
                intro r _
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hIG1_bound t htIcc r) (abs_nonneg _)
            _ = (∫ r in Ioi 0, |f21 t r|) * (∫ s in Ioi 0, |G1 t s|) :=
                integral_mul_const _ _
            _ ≤ bSup * ∫ s in Ioi 0, |G1 t s| :=
                mul_le_mul_of_nonneg_right (hb_le t htIcc) hg1_slice_nn
      _ = bSup * ∫ t in Ioc 0 T, ∫ r in Ioi 0, |G1 t r| := integral_const_mul _ _
  have hA3 : |∫ t in Ioc 0 T, ∫ r in Ioi 0, G2 t r * F t r| ≤
      aSup * ∫ t in Ioc 0 T, ∫ r in Ioi 0, |G2 t r| := by
    calc |∫ t in Ioc 0 T, ∫ r in Ioi 0, G2 t r * F t r|
        ≤ ∫ t in Ioc 0 T, |∫ r in Ioi 0, G2 t r * F t r| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun t ↦ ∫ r in Ioi 0, G2 t r * F t r)
      _ ≤ ∫ t in Ioc 0 T, (aSup * ∫ r in Ioi 0, |G2 t r|) := by
          apply setIntegral_mono_on hA3_int.abs (hG2_time.const_mul aSup) measurableSet_Ioc
          intro t ht
          have htIcc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
          have hF_cont := continuousOn_integral_Ioc_Ioi (hf11_int t htIcc)
          have hG2_F : IntegrableOn (fun r ↦ G2 t r * F t r) (Ioi 0) :=
            IntegrableOn.congr_fun
              (integrableOn_mul_of_bounded hF_cont (fun r _ ↦ hF_sup t htIcc r) (hG2_int t htIcc))
              (fun r _ ↦ mul_comm _ _) measurableSet_Ioi
          calc |∫ r in Ioi 0, G2 t r * F t r|
              ≤ ∫ r in Ioi 0, |G2 t r * F t r| := by
                simpa [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (fun r ↦ G2 t r * F t r)
            _ ≤ ∫ r in Ioi 0, (|G2 t r| * aSup) := by
                apply setIntegral_mono_on hG2_F.abs ((hG2_int t htIcc).abs.mul_const aSup)
                  measurableSet_Ioi
                intro r _
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hF_sup t htIcc r) (abs_nonneg _)
            _ = aSup * ∫ r in Ioi 0, |G2 t r| := by rw [integral_mul_const, mul_comm]
      _ = aSup * ∫ t in Ioc 0 T, ∫ r in Ioi 0, |G2 t r| := integral_const_mul _ _
  have ha0_nn : 0 ≤ ∫ r in Ioi 0, |f11 0 r| :=
    setIntegral_nonneg measurableSet_Ioi fun r _ ↦ abs_nonneg _
  have hb0_nn : 0 ≤ ∫ r in Ioi 0, |f21 0 r| :=
    setIntegral_nonneg measurableSet_Ioi fun r _ ↦ abs_nonneg _
  have hg1_nn : 0 ≤ ∫ t in Ioc 0 T, ∫ r in Ioi 0, |G1 t r| :=
    setIntegral_nonneg measurableSet_Ioc fun t _ ↦
      setIntegral_nonneg measurableSet_Ioi fun r _ ↦ abs_nonneg _
  have hg2_nn : 0 ≤ ∫ t in Ioc 0 T, ∫ r in Ioi 0, |G2 t r| :=
    setIntegral_nonneg measurableSet_Ioc fun t _ ↦
      setIntegral_nonneg measurableSet_Ioi fun r _ ↦ abs_nonneg _
  rw [h_id_int]
  calc |(Phi 0 - Phi T) + (∫ t in Ioc 0 T, ∫ r in Ioi 0, f21 t r * IG1 t r) +
          (∫ t in Ioc 0 T, ∫ r in Ioi 0, G2 t r * F t r)|
      ≤ |(Phi 0 - Phi T) + ∫ t in Ioc 0 T, ∫ r in Ioi 0, f21 t r * IG1 t r| +
          |∫ t in Ioc 0 T, ∫ r in Ioi 0, G2 t r * F t r| := abs_add_le _ _
    _ ≤ |Phi 0 - Phi T| + |∫ t in Ioc 0 T, ∫ r in Ioi 0, f21 t r * IG1 t r| +
          |∫ t in Ioc 0 T, ∫ r in Ioi 0, G2 t r * F t r| := by
        gcongr; exact abs_add_le _ _
    _ ≤ ((∫ r in Ioi 0, |f11 0 r|) * (∫ r in Ioi 0, |f21 0 r|) + aSup * bSup) +
          bSup * (∫ t in Ioc 0 T, ∫ r in Ioi 0, |G1 t r|) +
          aSup * (∫ t in Ioc 0 T, ∫ r in Ioi 0, |G2 t r|) :=
        add_le_add (add_le_add hA1 hA2) hA3
    _ ≤ ((∫ r in Ioi 0, |f11 0 r|) + aSup + ∫ t in Ioc 0 T, ∫ r in Ioi 0, |G1 t r|) *
          ((∫ r in Ioi 0, |f21 0 r|) + bSup + ∫ t in Ioc 0 T, ∫ r in Ioi 0, |G2 t r|) := by
        nlinarith

/-! ### Non-Vacuity Witness -/

private lemma integrableOn_r_mul_exp_neg :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (-r)) (Ioi 0) := by
  let F : ℝ → ℝ := fun r ↦ -(r + 1) * Real.exp (-r)
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 :=
    (by fun_prop : Continuous F).continuousWithinAt
  have hF_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F (r * Real.exp (-r)) r := by
    intro r _
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s + 1)) (-1) r :=
      ((hasDerivAt_id r).add_const 1).neg
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-r) * (-1)) r :=
      (hasDerivAt_id r).neg.exp
    convert h1.mul h2 using 1
    ring
  have hF_nonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r * Real.exp (-r) := fun r hr ↦
    mul_nonneg hr.le (Real.exp_pos _).le
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ r * Real.exp (-r)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun r : ℝ ↦ Real.exp (-r)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have hcomb := (h1.neg).sub h2
    refine (by simpa using hcomb : Tendsto (fun r ↦ -(r * Real.exp (-r)) - Real.exp (-r))
      atTop (𝓝 0)).congr (fun r ↦ ?_)
    dsimp only [F]
    ring
  exact integrableOn_Ioi_deriv_of_nonneg hF_cont hF_deriv hF_nonneg hF_tendsto

/-- Joint non-vacuity witness for `divCurl_lemma`: the smooth exponential 6-tuple
`f¹¹ = f²¹ = f²² = exp(-t - r)`, `f¹² = r exp(-t - r)`, `G¹ = -r exp(-t - r)`, `G² = 0` on
`[0, 1] × (0, ∞)` satisfies all hypotheses simultaneously with strictly positive left-hand
integral. -/
theorem divCurl_lemma_nonvacuous :
    ∃ (T : ℝ) (f11 f12 f21 f22 G1 G2 df11_t df12_r df21_t df22_r : ℝ → ℝ → ℝ),
      0 < T ∧
      (∀ t ∈ Icc 0 T, ∀ r > 0,
        HasDerivWithinAt (fun s ↦ f11 s r) (df11_t t r) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, ∀ r > 0, HasDerivAt (fun ρ ↦ f12 t ρ) (df12_r t r) r) ∧
      (∀ t ∈ Icc 0 T, ∀ r > 0, df11_t t r + df12_r t r = G1 t r) ∧
      (∀ t ∈ Icc 0 T, ∀ r > 0,
        HasDerivWithinAt (fun s ↦ f21 s r) (df21_t t r) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, ∀ r > 0, HasDerivAt (fun ρ ↦ f22 t ρ) (df22_r t r) r) ∧
      (∀ t ∈ Icc 0 T, ∀ r > 0, df21_t t r - df22_r t r = G2 t r) ∧
      (∀ t ∈ Icc 0 T, Tendsto (fun r ↦ f12 t r) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ t ∈ Icc 0 T, Tendsto (fun r ↦ f22 t r) atTop (𝓝 0)) ∧
      ContinuousOn (Function.uncurry f11) (Icc 0 T ×ˢ Ioi 0) ∧
      ContinuousOn (Function.uncurry f12) (Icc 0 T ×ˢ Ioi 0) ∧
      ContinuousOn (Function.uncurry f21) (Icc 0 T ×ˢ Ioi 0) ∧
      ContinuousOn (Function.uncurry f22) (Icc 0 T ×ˢ Ioi 0) ∧
      ContinuousOn (Function.uncurry G1) (Icc 0 T ×ˢ Ioi 0) ∧
      ContinuousOn (Function.uncurry G2) (Icc 0 T ×ˢ Ioi 0) ∧
      ContinuousOn (Function.uncurry df11_t) (Icc 0 T ×ˢ Ioi 0) ∧
      ContinuousOn (Function.uncurry df21_t) (Icc 0 T ×ˢ Ioi 0) ∧
      (∀ t ∈ Icc 0 T, IntegrableOn (f11 t) (Ioi 0)) ∧
      (∀ t ∈ Icc 0 T, IntegrableOn (f21 t) (Ioi 0)) ∧
      (∀ t ∈ Icc 0 T, IntegrableOn (G1 t) (Ioi 0)) ∧
      (∀ t ∈ Icc 0 T, IntegrableOn (G2 t) (Ioi 0)) ∧
      IntegrableOn (fun t ↦ ∫ r in Ioi 0, |G1 t r|) (Ioc 0 T) ∧
      IntegrableOn (fun t ↦ ∫ r in Ioi 0, |G2 t r|) (Ioc 0 T) ∧
      (∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧ ∀ t ∈ Icc 0 T, ∀ r > 0, |df11_t t r| ≤ b r) ∧
      (∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧ ∀ t ∈ Icc 0 T, ∀ r > 0, |df21_t t r| ≤ b r) ∧
      BddAbove ((fun t ↦ ∫ r in Ioi 0, |f11 t r|) '' Icc 0 T) ∧
      BddAbove ((fun t ↦ ∫ r in Ioi 0, |f21 t r|) '' Icc 0 T) ∧
      0 < ∫ t in Ioc 0 T, ∫ r in Ioi 0, (f11 t r * f22 t r + f12 t r * f21 t r) := by
  let f11 : ℝ → ℝ → ℝ := fun t r ↦ Real.exp (-t - r)
  let f12 : ℝ → ℝ → ℝ := fun t r ↦ r * Real.exp (-t - r)
  let f21 : ℝ → ℝ → ℝ := fun t r ↦ Real.exp (-t - r)
  let f22 : ℝ → ℝ → ℝ := fun t r ↦ Real.exp (-t - r)
  let G1 : ℝ → ℝ → ℝ := fun t r ↦ -r * Real.exp (-t - r)
  let G2 : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let df11_t : ℝ → ℝ → ℝ := fun t r ↦ -Real.exp (-t - r)
  let df12_r : ℝ → ℝ → ℝ := fun t r ↦ (1 - r) * Real.exp (-t - r)
  let df21_t : ℝ → ℝ → ℝ := fun t r ↦ -Real.exp (-t - r)
  let df22_r : ℝ → ℝ → ℝ := fun t r ↦ -Real.exp (-t - r)
  refine ⟨1, f11, f12, f21, f22, G1, G2, df11_t, df12_r, df21_t, df22_r, zero_lt_one, ?_⟩
  have hexp_t : ∀ t r : ℝ,
      HasDerivAt (fun s ↦ Real.exp (-s - r)) (-Real.exp (-t - r)) t := by
    intro t r
    have h1 : HasDerivAt (fun s : ℝ ↦ -s - r) (-1) t := by
      simpa using ((hasDerivAt_id t).neg.sub_const r)
    convert h1.exp using 1
    ring
  have hexp_r : ∀ t r : ℝ,
      HasDerivAt (fun ρ ↦ Real.exp (-t - ρ)) (-Real.exp (-t - r)) r := by
    intro t r
    have h1 : HasDerivAt (fun ρ : ℝ ↦ -t - ρ) (0 - 1) r :=
      (hasDerivAt_const r (-t)).sub (hasDerivAt_id r)
    convert h1.exp using 1
    ring
  have hexp_split : ∀ t r : ℝ, Real.exp (-t - r) = Real.exp (-t) * Real.exp (-r) := by
    intro t r
    rw [sub_eq_add_neg, Real.exp_add]
  have hexp_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-r)) (Ioi 0) :=
    integrableOn_exp_neg_Ioi 0
  have hf11_int : ∀ t ∈ Icc (0 : ℝ) 1, IntegrableOn (f11 t) (Ioi 0) := by
    intro t _
    exact IntegrableOn.congr_fun (hexp_int.const_mul (Real.exp (-t)))
      (fun r _ ↦ (hexp_split t r).symm) measurableSet_Ioi
  have hG1_int : ∀ t ∈ Icc (0 : ℝ) 1, IntegrableOn (G1 t) (Ioi 0) := by
    intro t _
    refine IntegrableOn.congr_fun (integrableOn_r_mul_exp_neg.const_mul (-Real.exp (-t)))
      (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only [G1]
    rw [hexp_split t r]
    ring
  have hG1_time : IntegrableOn (fun t ↦ ∫ r in Ioi 0, |G1 t r|) (Ioc 0 1) := by
    have heq : ∀ t : ℝ, ∫ r in Ioi 0, |G1 t r| =
        Real.exp (-t) * ∫ r in Ioi 0, r * Real.exp (-r) := by
      intro t
      have h1 : ∫ r in Ioi 0, |G1 t r| =
          ∫ r in Ioi 0, Real.exp (-t) * (r * Real.exp (-r)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        dsimp only [G1]
        rw [hexp_split t r, abs_mul, abs_neg, abs_of_pos hr, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        ring
      rw [h1, integral_const_mul]
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t) * ∫ r in Ioi 0, r * Real.exp (-r))
        (Icc 0 1) :=
      ((by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (-t) * ∫ r in Ioi 0, r * Real.exp (-r))).continuousOn
    exact IntegrableOn.congr_fun (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (fun t _ ↦ (heq t).symm) measurableSet_Ioc
  have hb : ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ r > 0, |-Real.exp (-t - r)| ≤ b r := by
    refine ⟨fun r ↦ Real.exp (-r), hexp_int, fun t ht r _ ↦ ?_⟩
    rw [abs_neg, abs_of_pos (Real.exp_pos _), hexp_split t r]
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
    exact mul_le_of_le_one_left (Real.exp_pos _).le hle
  have hsup : BddAbove ((fun t ↦ ∫ r in Ioi 0, |f11 t r|) '' Icc (0 : ℝ) 1) := by
    refine ⟨∫ r in Ioi 0, Real.exp (-r), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    have h1 : ∫ r in Ioi 0, |f11 t r| = Real.exp (-t) * ∫ r in Ioi 0, Real.exp (-r) := by
      have h2 : ∫ r in Ioi 0, |f11 t r| = ∫ r in Ioi 0, Real.exp (-t) * Real.exp (-r) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        dsimp only [f11]
        rw [abs_of_pos (Real.exp_pos _), hexp_split t r]
      rw [h2, integral_const_mul]
    rw [h1]
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
    exact mul_le_of_le_one_left
      (setIntegral_nonneg measurableSet_Ioi fun r _ ↦ (Real.exp_pos _).le) hle
  refine ⟨fun t ht r _ ↦ (hexp_t t r).hasDerivWithinAt,
    fun t _ r _ ↦ ?_, fun t _ r _ ↦ ?_,
    fun t ht r _ ↦ (hexp_t t r).hasDerivWithinAt,
    fun t _ r _ ↦ hexp_r t r, fun t _ r _ ↦ by dsimp [df21_t, df22_r, G2]; ring,
    fun t _ ↦ ?_, fun t _ ↦ ?_,
    (by fun_prop : Continuous (Function.uncurry f11)).continuousOn,
    (by fun_prop : Continuous (Function.uncurry f12)).continuousOn,
    (by fun_prop : Continuous (Function.uncurry f21)).continuousOn,
    (by fun_prop : Continuous (Function.uncurry f22)).continuousOn,
    (by fun_prop : Continuous (Function.uncurry G1)).continuousOn,
    continuousOn_const,
    (by fun_prop : Continuous (Function.uncurry df11_t)).continuousOn,
    (by fun_prop : Continuous (Function.uncurry df21_t)).continuousOn,
    hf11_int, hf11_int, hG1_int, fun _ _ ↦ integrableOn_zero,
    hG1_time, by simp [G2], hb, hb, hsup, hsup, ?_⟩
  · have hmul : HasDerivAt (fun ρ ↦ ρ * Real.exp (-t - ρ))
        (1 * Real.exp (-t - r) + r * (-Real.exp (-t - r))) r :=
      (hasDerivAt_id r).mul (hexp_r t r)
    convert hmul using 1
    dsimp only [df12_r]
    ring
  · dsimp only [df11_t, df12_r, G1]
    ring
  · have hc : Continuous (fun r : ℝ ↦ r * Real.exp (-t - r)) := by fun_prop
    have ht0 : Tendsto (fun r : ℝ ↦ r * Real.exp (-t - r)) (𝓝 0)
        (𝓝 (0 * Real.exp (-t - 0))) := hc.continuousAt.tendsto
    simpa using ht0.mono_left nhdsWithin_le_nhds
  · have hlim : Tendsto (fun r : ℝ ↦ Real.exp (-t) * Real.exp (-r)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp (-t))
    exact hlim.congr fun r ↦ (hexp_split t r).symm
  · have hmul_exp : ∀ t r : ℝ,
        Real.exp (-t - r) * Real.exp (-t - r) = Real.exp (-2 * t) * Real.exp (-2 * r) := by
      intro t r
      rw [← Real.exp_add]
      have ha1 : (-t - r) + (-t - r) = -2 * t + (-2 * r) := by ring
      rw [ha1, Real.exp_add]
    have hpos_r : ∀ t ∈ Ioc (0 : ℝ) 1,
        (1 / 2 : ℝ) * Real.exp (-2 * t) ≤
          ∫ r in Ioi 0, (f11 t r * f22 t r + f12 t r * f21 t r) := by
      intro t _
      have hexp2 : IntegrableOn (fun r : ℝ ↦ Real.exp (-2 * r)) (Ioi 0) :=
        exp_neg_integrableOn_Ioi 0 (by norm_num)
      have hF_eval : ∫ r in Ioi 0, Real.exp (-2 * r) = 1 / 2 := by
        let F : ℝ → ℝ := fun r ↦ -(1 / 2) * Real.exp (-2 * r)
        have hFc : ContinuousWithinAt F (Ici 0) 0 :=
          (by fun_prop : Continuous F).continuousWithinAt
        have hFd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F (Real.exp (-2 * r)) r := by
          intro r _
          have ha : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) r := by
            simpa using (hasDerivAt_id r).const_mul (-2 : ℝ)
          convert ha.exp.const_mul (-(1 / 2 : ℝ)) using 1
          ring
        have hFt : Tendsto F atTop (𝓝 0) := by
          have hl : Tendsto (fun r : ℝ ↦ Real.exp (-2 * r)) atTop (𝓝 0) := by
            refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
              (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).congr fun r ↦ ?_
            simp only [Function.comp_apply, id_eq]
            congr 1
            ring
          simpa [F] using hl.const_mul (-(1 / 2 : ℝ))
        have hval := integral_Ioi_of_hasDerivAt_of_tendsto hFc hFd hexp2 hFt
        simpa [F] using hval
      have h_integrable :
          IntegrableOn (fun r ↦ f11 t r * f22 t r + f12 t r * f21 t r) (Ioi 0) := by
        have h1 : IntegrableOn (fun r : ℝ ↦ Real.exp (-2 * t) * Real.exp (-2 * r)) (Ioi 0) :=
          hexp2.const_mul _
        have h2 : IntegrableOn (fun r : ℝ ↦ Real.exp (-2 * t) * (r * Real.exp (-r))) (Ioi 0) :=
          integrableOn_r_mul_exp_neg.const_mul _
        have hcomb : IntegrableOn (fun r : ℝ ↦
            Real.exp (-2 * t) * Real.exp (-2 * r) +
              Real.exp (-2 * t) * (r * Real.exp (-r))) (Ioi 0) := h1.add h2
        refine Integrable.mono' hcomb
          ((by fun_prop : Continuous fun r ↦
            f11 t r * f22 t r + f12 t r * f21 t r).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
        have h_eq : f11 t r * f22 t r + f12 t r * f21 t r =
            Real.exp (-2 * t) * Real.exp (-2 * r) +
              Real.exp (-2 * t) * (r * Real.exp (-2 * r)) := by
          dsimp only [f11, f12, f21, f22]
          rw [mul_assoc, hmul_exp t r]
          ring
        rw [Real.norm_eq_abs, h_eq, abs_of_nonneg (by positivity)]
        have hexp_le : Real.exp (-2 * r) ≤ Real.exp (-r) :=
          Real.exp_le_exp.mpr (by linarith)
        gcongr
      calc (1 / 2 : ℝ) * Real.exp (-2 * t)
          = Real.exp (-2 * t) * ∫ r in Ioi 0, Real.exp (-2 * r) := by rw [hF_eval]; ring
        _ = ∫ r in Ioi 0, Real.exp (-2 * t) * Real.exp (-2 * r) :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ r in Ioi 0, (f11 t r * f22 t r + f12 t r * f21 t r) := by
            apply setIntegral_mono_on (hexp2.const_mul _) h_integrable measurableSet_Ioi
            intro r (hr : 0 < r)
            have h_eq : f11 t r * f22 t r = Real.exp (-2 * t) * Real.exp (-2 * r) := by
              dsimp only [f11, f22]
              exact hmul_exp t r
            have hnn : 0 ≤ f12 t r * f21 t r := mul_nonneg
              (mul_nonneg hr.le (Real.exp_pos _).le) (Real.exp_pos _).le
            linarith
    have h_low_int :
        IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-2 * t)) (Ioc 0 1) :=
      ((by fun_prop : Continuous fun t : ℝ ↦
        (1 / 2 : ℝ) * Real.exp (-2 * t)).continuousOn).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have h_low_pos : 0 < ∫ t in Ioc (0 : ℝ) 1, (1 / 2 : ℝ) * Real.exp (-2 * t) := by
      have hpos_on : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (1 / 2 : ℝ) * Real.exp (-2 * t) := fun t _ ↦ by
        positivity
      rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ h_low_int]
      · have hsup_eq : Function.support (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-2 * t)) ∩
            Ioc 0 1 = Ioc 0 1 := by
          ext t
          simp only [mem_inter_iff, Function.mem_support, ne_eq, mem_Ioc, and_iff_right_iff_imp]
          intro ht
          exact (hpos_on t ht).ne'
        rw [hsup_eq, Real.volume_Ioc]
        simp
      · exact ae_of_all _ fun t ↦ by positivity
    have h_outer_int : IntegrableOn
        (fun t ↦ ∫ r in Ioi 0, (f11 t r * f22 t r + f12 t r * f21 t r)) (Ioc 0 1) := by
      have heq : ∀ t : ℝ, ∫ r in Ioi 0, (f11 t r * f22 t r + f12 t r * f21 t r) =
          Real.exp (-2 * t) * ∫ r in Ioi 0, (1 + r) * Real.exp (-2 * r) := by
        intro t
        have h1 : ∫ r in Ioi 0, (f11 t r * f22 t r + f12 t r * f21 t r) =
            ∫ r in Ioi 0, Real.exp (-2 * t) * ((1 + r) * Real.exp (-2 * r)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
          dsimp only [f11, f12, f21, f22]
          rw [mul_assoc, hmul_exp t r]
          ring
        rw [h1, integral_const_mul]
      have hcont : ContinuousOn (fun t : ℝ ↦
          Real.exp (-2 * t) * ∫ r in Ioi 0, (1 + r) * Real.exp (-2 * r)) (Icc 0 1) :=
        ((by fun_prop : Continuous fun t : ℝ ↦
          Real.exp (-2 * t) * ∫ r in Ioi 0, (1 + r) * Real.exp (-2 * r))).continuousOn
      exact IntegrableOn.congr_fun (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (fun t _ ↦ (heq t).symm) measurableSet_Ioc
    exact h_low_pos.trans_le (setIntegral_mono_on h_low_int h_outer_int measurableSet_Ioc hpos_r)

end Papers.arxiv_2212_08828

end
