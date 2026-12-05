module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_09116.PeriodicSobolevBridge

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Hermite $Q$-Periodization and $C^2$ Composition on `CircleSobolev 2 ℂ`

Cubic Hermite $Q$-periodization extending an interval $H^2(0, T_1)$ function with zero first-order
corner data $f(0) = f'(0^+) = 0$ to a $Q$-periodic element of `CircleSobolev 2 ℂ` vanishing on
`[T₁ + 1, Q]`, together with $C^2$ composition stability on `CircleSobolev 2 ℂ` for
`arXiv:2207.09116v1`.

## Main declarations

- `Papers.arxiv_2207_09116.exists_periodic_extension_of_wkp2_zero_init`: Hermite $Q$-periodization
  of `W^{2,2}(0, T₁)` with zero corner data and uniform $H^2$ energy bound.
- `Papers.arxiv_2207_09116.exists_circleSobolevTwo_comp_of_contDiff`: $C^2$ composition bound
  `ϕ ∘ a ∈ CircleSobolev 2 ℂ` for `ϕ 0 = 0` and small `a`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open Complex Filter MeasureTheory Set TauCeti
open scoped ContDiff Real Topology

/-! ### Hermite $Q$-Periodization and $C^2$ Composition on `CircleSobolev 2 ℂ` -/

section HermiteExtensionAndComposition

private def hermiteP (v0 v1 T₁ t : ℝ) : ℝ :=
  v0 * ((1 - (t - T₁)) ^ 2 * (1 + 2 * (t - T₁))) + v1 * ((t - T₁) * (1 - (t - T₁)) ^ 2)

private def hermiteP' (v0 v1 T₁ t : ℝ) : ℝ :=
  v0 * (6 * (t - T₁) * ((t - T₁) - 1)) + v1 * ((1 - (t - T₁)) * (1 - 3 * (t - T₁)))

private def hermiteP'' (v0 v1 T₁ t : ℝ) : ℝ :=
  v0 * (12 * (t - T₁) - 6) + v1 * (6 * (t - T₁) - 4)

private theorem hermiteP_props (v0 v1 T₁ : ℝ) :
    (∀ t, HasDerivAt (hermiteP v0 v1 T₁) (hermiteP' v0 v1 T₁ t) t) ∧
    (∀ t, HasDerivAt (hermiteP' v0 v1 T₁) (hermiteP'' v0 v1 T₁ t) t) ∧
    hermiteP v0 v1 T₁ T₁ = v0 ∧ hermiteP v0 v1 T₁ (T₁ + 1) = 0 ∧
    hermiteP' v0 v1 T₁ T₁ = v1 ∧ hermiteP' v0 v1 T₁ (T₁ + 1) = 0 ∧
    ∀ t ∈ Ioo T₁ (T₁ + 1), hermiteP v0 v1 T₁ t ^ 2 + hermiteP' v0 v1 T₁ t ^ 2 +
      hermiteP'' v0 v1 T₁ t ^ 2 ≤ 162 * v0 ^ 2 + 42 * v1 ^ 2 := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, by simp [hermiteP], by dsimp [hermiteP]; ring,
    by simp [hermiteP'], by dsimp [hermiteP']; ring, fun t ht ↦ ?_⟩
  · have hs : HasDerivAt (fun τ ↦ τ - T₁) 1 t := (hasDerivAt_id t).sub_const T₁
    have h1ms : HasDerivAt (fun τ ↦ 1 - (τ - T₁)) (-1) t := by simpa using hs.const_sub 1
    have hsq : HasDerivAt (fun τ ↦ (1 - (τ - T₁)) ^ 2) (2 * (1 - (t - T₁)) * (-1)) t :=
      ((h1ms.mul h1ms).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ sq _)).congr_deriv
        (by ring)
    have h2s : HasDerivAt (fun τ ↦ 1 + 2 * (τ - T₁)) 2 t := by
      simpa using (hs.const_mul 2).const_add 1
    exact (((hsq.mul h2s).const_mul v0).add ((hs.mul hsq).const_mul v1)).congr_deriv
      (by dsimp [hermiteP']; ring)
  · have hs : HasDerivAt (fun τ ↦ τ - T₁) 1 t := (hasDerivAt_id t).sub_const T₁
    exact ((((hs.const_mul 6).mul (hs.sub_const 1)).const_mul v0).add
      (((hs.const_sub 1).mul ((hs.const_mul 3).const_sub 1)).const_mul v1)).congr_deriv
      (by dsimp [hermiteP'']; ring)
  · set s := t - T₁; have hs0 : 0 ≤ s := sub_nonneg.mpr ht.1.le
    have hs1 : s ≤ 1 := by linarith [ht.2]
    have hsq : ∀ a b : ℝ, |a| ≤ b → a ^ 2 ≤ b ^ 2 := fun a b h ↦ by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) h 2
    have h0s := hsq ((1 - s) ^ 2 * (1 + 2 * s)) 3 (abs_le.mpr
      ⟨by nlinarith [sq_nonneg (1 - s)], by nlinarith [sq_nonneg (1 - s)]⟩)
    have h1s := hsq (s * (1 - s) ^ 2) 1 (abs_le.mpr
      ⟨by nlinarith [sq_nonneg (1 - s)], by nlinarith [sq_nonneg (1 - s)]⟩)
    have h2s := hsq (6 * s * (s - 1)) 6 (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    have h3s := hsq ((1 - s) * (1 - 3 * s)) 2 (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    have h4s : (12 * s - 6) ^ 2 ≤ 36 := by nlinarith
    have h5s : (6 * s - 4) ^ 2 ≤ 16 := by nlinarith
    have hp0 : hermiteP v0 v1 T₁ t ^ 2 ≤ 18 * v0 ^ 2 + 2 * v1 ^ 2 := by
      dsimp only [hermiteP]
      nlinarith [sq_nonneg (v0 * ((1 - s) ^ 2 * (1 + 2 * s)) - v1 * (s * (1 - s) ^ 2)),
        sq_nonneg v0, sq_nonneg v1]
    have hp1 : hermiteP' v0 v1 T₁ t ^ 2 ≤ 72 * v0 ^ 2 + 8 * v1 ^ 2 := by
      dsimp only [hermiteP']
      nlinarith [sq_nonneg (v0 * (6 * s * (s - 1)) - v1 * ((1 - s) * (1 - 3 * s))),
        sq_nonneg v0, sq_nonneg v1]
    have hp2 : hermiteP'' v0 v1 T₁ t ^ 2 ≤ 72 * v0 ^ 2 + 32 * v1 ^ 2 := by
      dsimp only [hermiteP'']
      nlinarith [sq_nonneg (v0 * (12 * s - 6) - v1 * (6 * s - 4)), sq_nonneg v0, sq_nonneg v1]
    linarith

/-- **Hermite $Q$-periodization from $[0, T_1]$ with zero corner data**: any $H^2(0, T_1)$ function
represented by $f \in C^1([0, T_1])$ with $f(0) = f'(0^+) = 0$ extends to a real-valued
$Q$-periodic $H^2$ element (`T₁ + 2 ≤ Q`) agreeing with `f` on `[0, T₁]`, vanishing on
`[T₁ + 1, Q]`, with squared $H^2$ energy controlled by `C_ext * ‖w‖ ^ 2`. -/
theorem exists_periodic_extension_of_wkp2_zero_init {T₁ Q : ℝ} [hQ_pos : Fact (0 < Q)]
    (hT₁ : 0 < T₁) (hQ : T₁ + 2 ≤ Q) :
    ∃ C_ext > 0, ∀ (w : TauCeti.Wkp volume (intervalOpens 0 T₁) 2 2) (f : ℝ → ℝ),
      ContDiffOn ℝ 1 f (Icc 0 T₁) →
      (TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo 0 T₁)] f) →
      f 0 = 0 →
      HasDerivWithinAt f 0 (Icc 0 T₁) 0 →
      ∃ a : CircleSobolev 2 ℂ, IsRealValued a ∧
        (∀ t ∈ Icc 0 T₁, realToContinuousMap Q (by norm_num) a t = f t) ∧
        (∀ t ∈ Icc (T₁ + 1) Q, realToContinuousMap Q (by norm_num) a t = 0) ∧
        periodicH2EnergySq Q a ≤ C_ext * ‖w‖ ^ 2 := by
  let K : ℝ := sobolevIntervalConst T₁
  refine ⟨1 + 330 * K ^ 2, by positivity, fun w f hf hw hf0 hdf0 ↦ ?_⟩
  let w' : TauCeti.Wkp volume ⟨Ioo 0 T₁, isOpen_Ioo⟩ 2 2 := w
  let g₁ : ℝ → ℝ := derivWithin f (Icc 0 T₁)
  have hg₁_cont : ContinuousOn g₁ (Icc 0 T₁) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hT₁) le_rfl
  have hg₁_zero : g₁ 0 = 0 := hdf0.derivWithin (uniqueDiffOn_Icc hT₁ 0 ⟨le_rfl, hT₁.le⟩)
  obtain ⟨hrep0, hgrad_ae⟩ := wkp2_rep_and_grad_ae hT₁ w' hf hw
  have hrep1 : Wkp.derivIntervalRepresentativeL hT₁ w' =
      ⟨fun t : Icc 0 T₁ ↦ g₁ t, hg₁_cont.domRestrict⟩ := by
    rw [Wkp.derivIntervalRepresentativeL_def, W1p.intervalRepresentativeL_eq_iff,
      Wkp.value_derivW1pL]
    filter_upwards [hgrad_ae, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hT₁.le (Ioo_subset_Icc_self htI)]; rfl
  set v0 : ℝ := f T₁; set v1 : ℝ := g₁ T₁
  have hv0_le : |v0| ≤ K * ‖w‖ := by
    have h1 := W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hT₁
      (Wkp.lowerOrder 1 w' : W1p volume ⟨Ioo 0 T₁, isOpen_Ioo⟩ 2) ⟨T₁, right_mem_Icc.mpr hT₁.le⟩
    rw [hrep0, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le 1 w')
      (sobolevIntervalConst_nonneg _))
  have hv1_le : |v1| ≤ 2 * K * ‖w‖ := by
    have h1 := W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hT₁
      (Wkp.derivW1pL 0 T₁ 2 w') ⟨T₁, right_mem_Icc.mpr hT₁.le⟩
    rw [← Wkp.derivIntervalRepresentativeL_def hT₁ w', hrep1, sub_zero] at h1
    have h2 : ‖Wkp.derivW1pL 0 T₁ 2 w'‖ ≤ 2 * ‖w‖ :=
      (Wkp.derivW1pL 0 T₁ 2).le_of_opNorm_le Wkp.norm_derivW1pL_le w'
    calc |v1| ≤ K * ‖Wkp.derivW1pL 0 T₁ 2 w'‖ := h1
      _ ≤ K * (2 * ‖w‖) := mul_le_mul_of_nonneg_left h2 (sobolevIntervalConst_nonneg _)
      _ = 2 * K * ‖w‖ := by ring
  obtain ⟨hp_der, hp'_der, hp0, hp1, hp'0, hp'1, hp_bd⟩ := hermiteP_props v0 v1 T₁
  let F'' : ℝ → ℝ := fun t ↦ if t < T₁ then Wkp.iteratedGradient 1 w' t 1
    else if t < T₁ + 1 then hermiteP'' v0 v1 T₁ t else 0
  have hh_memLp : MemLp (fun x ↦ Wkp.iteratedGradient 1 w' x 1) 2 (volume.restrict (Ioo 0 T₁)) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_memLp' (Lp.memLp (Wkp.iteratedGradient 1 w'))
  have hp''_cont : Continuous (hermiteP'' v0 v1 T₁) := by unfold hermiteP''; fun_prop
  have hF''_memLp : MemLp F'' 2 (volume.restrict (Ioo 0 Q)) := by
    have h1 : MemLp ((Ioo 0 T₁).indicator (fun x ↦ Wkp.iteratedGradient 1 w' x 1)) 2
        (volume.restrict (Ioo 0 Q)) := by
      rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right (by linarith))]
      exact hh_memLp
    have h2 : MemLp ((Ioo T₁ (T₁ + 1)).indicator (hermiteP'' v0 v1 T₁)) 2
        (volume.restrict (Ioo 0 Q)) := by
      rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo hT₁.le (by linarith))]
      exact ContinuousOn.memLp_restrict_of_subset_isCompact hp''_cont.continuousOn isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self 2
    refine (h1.add h2).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (volume.ae_ne T₁)]
      with t ht hne
    dsimp only [Pi.add_apply, F'']
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Set.indicator_of_mem (show t ∈ Ioo 0 T₁ from ⟨ht.1, hlt⟩),
        Set.indicator_of_notMem (fun h : t ∈ Ioo T₁ (T₁ + 1) ↦ hlt.not_gt h.1), add_zero]
      simp [hlt]
    · rw [Set.indicator_of_notMem (fun h : t ∈ Ioo 0 T₁ ↦ hgt.not_gt h.2), zero_add]
      by_cases h1lt : t < T₁ + 1
      · rw [Set.indicator_of_mem (show t ∈ Ioo T₁ (T₁ + 1) from ⟨hgt, h1lt⟩)]
        simp [hgt.not_gt, h1lt]
      · rw [Set.indicator_of_notMem (fun h : t ∈ Ioo T₁ (T₁ + 1) ↦ h1lt h.2)]
        simp [hgt.not_gt, h1lt]
  have hF''_int : IntegrableOn F'' (Ioo 0 Q) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo 0 Q)) := Real.isFiniteMeasure_restrict_Ioo 0 Q
    exact hF''_memLp.integrable one_le_two
  have hF''_ii : IntervalIntegrable F'' volume 0 Q :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hQ_pos.out.le).2 hF''_int
  have hmono : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume 0 Q →
      ∀ a b, 0 ≤ a → a ≤ b → b ≤ Q → IntervalIntegrable g volume a b :=
    fun hg _ _ ha hab hb ↦ hg.mono_set (uIcc_subset_uIcc
      (Icc_subset_uIcc ⟨ha, hab.trans hb⟩) (Icc_subset_uIcc ⟨ha.trans hab, hb⟩))
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, F'' s
  have hG_I1 : ∀ t ∈ Icc 0 T₁, G t = g₁ t := fun t ht ↦ by
    have h1 := W1p.integral_gradient_eq_intervalRepresentativeL_sub hT₁ (Wkp.derivW1pL 0 T₁ 2 w')
      ⟨0, left_mem_Icc.mpr hT₁.le⟩ ⟨t, ht⟩
    rw [← Wkp.derivIntervalRepresentativeL_def hT₁ w', hrep1] at h1
    change ∫ s in (0 : ℝ)..t, _ = g₁ t - g₁ 0 at h1; rw [hg₁_zero, sub_zero] at h1
    rw [← h1]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (Wkp.gradient_derivW1pL_ae w'),
      volume.ae_ne T₁] with s hs hne hsI
    rw [uIoc_of_le ht.1] at hsI
    have hslt : s < T₁ := lt_of_le_of_ne (hsI.2.trans ht.2) hne
    rw [hs ⟨hsI.1, hslt⟩]; simp [F'', hslt]
  have hG_I2 : ∀ t ∈ Icc T₁ (T₁ + 1), G t = hermiteP' v0 v1 T₁ t := fun t ht ↦ by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (b := T₁)
      (hmono hF''_ii 0 T₁ le_rfl hT₁.le (by linarith))
      (hmono hF''_ii T₁ t hT₁.le ht.1 (by linarith [ht.2]))
    have hp_int : ∫ s in T₁..t, F'' s = ∫ s in T₁..t, hermiteP'' v0 v1 T₁ s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne (T₁ + 1)] with s hne hsI
      rw [uIoc_of_le ht.1] at hsI
      simp [F'', not_lt.mpr hsI.1.le, lt_of_le_of_ne (hsI.2.trans ht.2) hne]
    change ∫ s in (0 : ℝ)..t, F'' s = _
    rw [← hsp, show ∫ s in (0 : ℝ)..T₁, F'' s = v1 from hG_I1 T₁ ⟨hT₁.le, le_rfl⟩, hp_int,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hp'_der s)
        (hp''_cont.intervalIntegrable T₁ t), hp'0]; ring
  have hG_I3 : ∀ t ∈ Icc (T₁ + 1) Q, G t = 0 := fun t ht ↦ by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (b := T₁ + 1)
      (hmono hF''_ii 0 (T₁ + 1) le_rfl (by linarith) (by linarith))
      (hmono hF''_ii (T₁ + 1) t (by linarith) ht.1 ht.2)
    have hz : ∫ s in (T₁ + 1)..t, F'' s = 0 :=
      (intervalIntegral.integral_congr_ae (by
        filter_upwards with s hsI; rw [uIoc_of_le ht.1] at hsI
        simp [F'', not_lt.mpr (by linarith [hsI.1] : T₁ ≤ s), not_lt.mpr hsI.1.le])).trans
        intervalIntegral.integral_zero
    change ∫ s in (0 : ℝ)..t, F'' s = 0
    rw [← hsp, show ∫ s in (0 : ℝ)..(T₁ + 1), F'' s = 0 from
      (hG_I2 (T₁ + 1) ⟨by linarith, le_rfl⟩).trans hp'1, hz, add_zero]
  let F' : ℝ → ℝ := fun t ↦ AddCircle.liftIco Q 0 G (t : AddCircle Q)
  have hF'_per : Function.Periodic F' Q := fun t ↦ by simp [F']
  have hG_c : ContinuousOn G (Icc 0 Q) :=
    uIcc_of_le hQ_pos.out.le ▸
      intervalIntegral.continuousOn_primitive_interval' hF''_ii left_mem_uIcc
  have hF'_cont : Continuous F' :=
    (AddCircle.liftIco_zero_continuous (by
      rw [hG_I3 Q ⟨by linarith, le_rfl⟩]; simp [G]) hG_c).comp (AddCircle.continuous_mk' Q)
  have hF'_Icc : ∀ t ∈ Icc 0 Q, F' t = G t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with hQeq | hlt
    · rw [hQeq, show Q = 0 + Q by ring, hF'_per 0,
        show F' 0 = G 0 from AddCircle.liftIco_zero_coe_apply ⟨le_rfl, hQ_pos.out⟩,
        hG_I3 (0 + Q) ⟨by linarith, by linarith⟩]; simp [G]
    · exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, hlt⟩
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, F' s
  have hF_der : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦
    (hF'_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hF_cd : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hF_der t).differentiableAt,
      by rwa [show deriv F = F' from funext fun t ↦ (hF_der t).deriv]⟩
  have hF_I1 : ∀ t ∈ Icc 0 T₁, F t = f t := fun t ht ↦ by
    have h1 := W1p.integral_gradient_eq_intervalRepresentativeL_sub hT₁
      (Wkp.lowerOrder 1 w' : W1p volume ⟨Ioo 0 T₁, isOpen_Ioo⟩ 2)
      ⟨0, left_mem_Icc.mpr hT₁.le⟩ ⟨t, ht⟩
    rw [hrep0] at h1; change ∫ s in (0 : ℝ)..t, _ = f t - f 0 at h1; rw [hf0, sub_zero] at h1
    rw [← h1]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hgrad_ae, volume.ae_ne T₁]
      with s hs hne hsI
    rw [uIoc_of_le ht.1] at hsI
    have hsT : s < T₁ := lt_of_le_of_ne (hsI.2.trans ht.2) hne
    rw [hF'_Icc s ⟨hsI.1.le, by linarith⟩, hG_I1 s ⟨hsI.1.le, hsT.le⟩, hs ⟨hsI.1, hsT⟩]
  have hF_I2 : ∀ t ∈ Icc T₁ (T₁ + 1), F t = hermiteP v0 v1 T₁ t := fun t ht ↦ by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (b := T₁)
      (hF'_cont.intervalIntegrable (μ := volume) 0 T₁)
      (hF'_cont.intervalIntegrable (μ := volume) T₁ t)
    have hp_i : ∫ s in T₁..t, F' s = ∫ s in T₁..t, hermiteP' v0 v1 T₁ s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        rw [hF'_Icc s ⟨hT₁.le.trans hs.1, by linarith [hs.2, ht.2]⟩,
          hG_I2 s ⟨hs.1, hs.2.trans ht.2⟩]
    change ∫ s in (0 : ℝ)..t, F' s = _
    rw [← hsp, show ∫ s in (0 : ℝ)..T₁, F' s = v0 from hF_I1 T₁ ⟨hT₁.le, le_rfl⟩, hp_i,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hp_der s)
        ((by unfold hermiteP'; fun_prop : Continuous (hermiteP' v0 v1 T₁)).intervalIntegrable
          T₁ t), hp0]; ring
  have hF_I3 : ∀ t ∈ Icc (T₁ + 1) Q, F t = 0 := fun t ht ↦ by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (b := T₁ + 1)
      (hF'_cont.intervalIntegrable (μ := volume) 0 (T₁ + 1))
      (hF'_cont.intervalIntegrable (μ := volume) (T₁ + 1) t)
    have hz : ∫ s in (T₁ + 1)..t, F' s = 0 :=
      (intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        rw [hF'_Icc s ⟨by linarith [hs.1], hs.2.trans ht.2⟩,
          hG_I3 s ⟨hs.1, hs.2.trans ht.2⟩]).trans intervalIntegral.integral_zero
    change ∫ s in (0 : ℝ)..t, F' s = 0
    rw [← hsp, show ∫ s in (0 : ℝ)..(T₁ + 1), F' s = 0 from
      (hF_I2 (T₁ + 1) ⟨by linarith, le_rfl⟩).trans hp1, hz, add_zero]
  have hF_per : Function.Periodic F Q := fun t ↦ by
    simp only [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hF'_cont.intervalIntegrable (μ := volume) 0 t)
        (hF'_cont.intervalIntegrable (μ := volume) t (t + Q)),
      hF'_per.intervalIntegral_add_eq t 0, zero_add,
      show ∫ s in (0 : ℝ)..Q, F' s = 0 from hF_I3 Q ⟨by linarith, le_rfl⟩, add_zero]
  have hF_m : MemLp F 2 (volume.restrict (Ioo 0 Q)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hF_cd.continuous.continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hF'_m : MemLp F' 2 (volume.restrict (Ioo 0 Q)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hF'_cont.continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hd1 : HasWeakLineDerivOn volume ⟨Ioo 0 Q, isOpen_Ioo⟩ F F' 1 :=
    hasWeakLineDerivOn_of_hasLineDerivAt
      (hF_cd.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioo)
      (hF'_cont.continuousOn.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
          (hF_der x).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hd2 : HasWeakLineDerivOn volume ⟨Ioo 0 Q, isOpen_Ioo⟩ F' F'' 1 :=
    (hasWeakLineDerivOn_intervalIntegral_left hF''_int).congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hF'_Icc t (Ioo_subset_Icc_self ht)).symm)
  obtain ⟨W, hW0, hW1, hW2⟩ :=
    Wkp.exists_two_of_hasWeakLineDerivOn hF_m hF'_m hF''_memLp hd1 hd2
  let W₁ : TauCeti.Wkp volume (intervalOpens 0 Q) 2 2 := W
  have hW_norm : ‖W₁‖ ^ 2 ≤ (1 + 330 * K ^ 2) * ‖w‖ ^ 2 := by
    have haeW : (fun x ↦ Wkp.value 2 W₁ x ^ 2 + W1p.gradient (Wkp.lowerOrder 1 W₁) x ^ 2 +
        Wkp.iteratedGradient 1 W₁ x 1 ^ 2) =ᵐ[volume.restrict (Ioo 0 Q)]
        fun x ↦ F x ^ 2 + F' x ^ 2 + F'' x ^ 2 := by
      filter_upwards [hW0, hW1, hW2] with x h0 h1 h2
      change Wkp.value 2 W x ^ 2 + W1p.gradient (Wkp.lowerOrder 1 W) x ^ 2 +
        Wkp.iteratedGradient 1 W x 1 ^ 2 = _; rw [h0, h1, h2]
    rw [norm_sq_wkp_two_eq_setIntegral_Ioo W₁, integral_congr_ae haeW,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hQ_pos.out.le]
    have hsq_i : IntervalIntegrable (fun x ↦ F x ^ 2 + F' x ^ 2 + F'' x ^ 2) volume 0 Q := by
      have hiF : IntegrableOn (fun x ↦ F x ^ 2) (Ioo 0 Q) volume :=
        (hF_cd.continuous.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hiF' : IntegrableOn (fun x ↦ F' x ^ 2) (Ioo 0 Q) volume :=
        (hF'_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hiF'' : IntegrableOn (fun x ↦ F'' x ^ 2) (Ioo 0 Q) volume := by
        change Integrable (fun x ↦ F'' x ^ 2) (volume.restrict (Ioo 0 Q))
        simpa [Real.norm_eq_abs, sq_abs] using
          (memLp_two_iff_integrable_sq_norm hF''_memLp.aestronglyMeasurable).mp hF''_memLp
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hQ_pos.out.le).2
        ((hiF.add hiF').add hiF'')
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals (b := T₁)
      (hmono hsq_i 0 T₁ le_rfl hT₁.le (by linarith)) (hmono hsq_i T₁ Q hT₁.le (by linarith) le_rfl)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (b := T₁ + 1)
      (hmono hsq_i T₁ (T₁ + 1) hT₁.le (by linarith) (by linarith))
      (hmono hsq_i (T₁ + 1) Q (by linarith) (by linarith) le_rfl)
    rw [← hsp1, ← hsp2]
    have hpart1 : ∫ x in (0 : ℝ)..T₁, (F x ^ 2 + F' x ^ 2 + F'' x ^ 2) = ‖w‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hT₁.le, integral_Ioc_eq_integral_Ioo,
        norm_sq_wkp_two_eq_setIntegral_Ioo w]
      refine integral_congr_ae ?_
      filter_upwards [hw, hgrad_ae, ae_restrict_mem measurableSet_Ioo] with x hx0 hx1 hxI
      change F x ^ 2 + F' x ^ 2 + F'' x ^ 2 =
        Wkp.value 2 w' x ^ 2 + W1p.gradient (Wkp.lowerOrder 1 w') x ^ 2 +
          Wkp.iteratedGradient 1 w' x 1 ^ 2
      have hx0' : Wkp.value 2 w' x = f x := hx0
      rw [hx0', hx1, hF_I1 x (Ioo_subset_Icc_self hxI),
        hF'_Icc x ⟨hxI.1.le, by linarith [hxI.2]⟩, hG_I1 x (Ioo_subset_Icc_self hxI)]
      simp [F'', g₁, hxI.2]
    have hpart3 : ∫ x in (T₁ + 1)..Q, (F x ^ 2 + F' x ^ 2 + F'' x ^ 2) = 0 :=
      (intervalIntegral.integral_congr_ae (by
        filter_upwards with x hxI; rw [uIoc_of_le (by linarith : T₁ + 1 ≤ Q)] at hxI
        rw [hF_I3 x ⟨hxI.1.le, hxI.2⟩, hF'_Icc x ⟨by linarith [hxI.1], hxI.2⟩,
          hG_I3 x ⟨hxI.1.le, hxI.2⟩]
        simp [F'', not_lt.mpr (by linarith [hxI.1] : T₁ ≤ x), not_lt.mpr hxI.1.le])).trans
        intervalIntegral.integral_zero
    have hpart2 : ∫ x in T₁..(T₁ + 1), (F x ^ 2 + F' x ^ 2 + F'' x ^ 2) ≤
        330 * K ^ 2 * ‖w‖ ^ 2 := by
      have hle_i : ∫ x in T₁..(T₁ + 1), (F x ^ 2 + F' x ^ 2 + F'' x ^ 2) ≤
          ∫ _ in T₁..(T₁ + 1), (162 * v0 ^ 2 + 42 * v1 ^ 2) := by
        refine intervalIntegral.integral_mono_ae_restrict (by linarith)
          (hmono hsq_i T₁ (T₁ + 1) hT₁.le (by linarith) (by linarith)) intervalIntegrable_const ?_
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [hF_I2 x (Ioo_subset_Icc_self hx), hF'_Icc x ⟨hT₁.le.trans hx.1.le, by linarith [hx.2]⟩,
          hG_I2 x (Ioo_subset_Icc_self hx)]
        simp only [F'', not_lt.mpr hx.1.le, hx.2, ↓reduceIte]; exact hp_bd x hx
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at hle_i
      have hv0_sq : v0 ^ 2 ≤ K ^ 2 * ‖w‖ ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg v0) hv0_le 2
      have hv1_sq : v1 ^ 2 ≤ 4 * K ^ 2 * ‖w‖ ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg v1) hv1_le 2
        rw [sq_abs] at h; linarith [show (2 * K * ‖w‖) ^ 2 = 4 * K ^ 2 * ‖w‖ ^ 2 by ring]
      linarith
    rw [hpart1, hpart3, add_zero]; linarith
  have hback : ∀ (b : ℝ) (_ : b = 0 + Q) (W₀ : TauCeti.Wkp volume (intervalOpens 0 b) 2 2),
      TauCeti.Wkp.value 2 W₀ =ᵐ[volume.restrict (Ioo 0 b)] F →
      ∃ a : CircleSobolev 2 ℂ, IsRealValued a ∧
        (∀ t, realToContinuousMap Q (by norm_num) a t = F t) ∧
        periodicH2EnergySq Q a = ‖W₀‖ ^ 2 := by
    rintro _ rfl W₀ hW₀
    obtain ⟨a, ha1, ha2, -, ha4⟩ := wkp2_to_circleSobolevTwo Q 0 W₀ hF_cd hF_per hW₀
    exact ⟨a, ha1, ha2, ha4⟩
  obtain ⟨a, ha_real, ha_eq, ha_en⟩ := hback Q (zero_add Q).symm W₁ hW0
  exact ⟨a, ha_real, fun t ht ↦ (ha_eq t).trans (hF_I1 t ht),
    fun t ht ↦ (ha_eq t).trans (hF_I3 t ht), ha_en.symm ▸ hW_norm⟩

/-- **$C^2$ composition on `CircleSobolev 2 ℂ`**: if `ϕ 0 = 0`, `ϕ ∈ C²([-R, R])` with
`|ϕ'|, |ϕ''| ≤ M` on `[-R, R]`, then for every real-valued `a ∈ CircleSobolev 2 ℂ` with
`|a(t)| ≤ R / 2` and `periodicH2EnergySq P a ≤ 1`, the composition `ϕ ∘ a` lies in
`CircleSobolev 2 ℂ` with `periodicH2EnergySq P b ≤ C * periodicH2EnergySq P a`. -/
theorem exists_circleSobolevTwo_comp_of_contDiff (P : ℝ) [hP : Fact (0 < P)]
    {ϕ : ℝ → ℝ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hϕ0 : ϕ 0 = 0) (hϕ : ContDiffOn ℝ 2 ϕ (Icc (-R) R))
    (hϕ_bd : ∀ y ∈ Icc (-R) R, |deriv ϕ y| ≤ M ∧ |iteratedDeriv 2 ϕ y| ≤ M) :
    ∃ C > 0, ∀ a : CircleSobolev 2 ℂ, IsRealValued a →
      (∀ t : ℝ, |realToContinuousMap P (by norm_num) a t| ≤ R / 2) →
      periodicH2EnergySq P a ≤ 1 →
      ∃ b : CircleSobolev 2 ℂ, IsRealValued b ∧
        (∀ t : ℝ, realToContinuousMap P (by norm_num) b t =
          ϕ (realToContinuousMap P (by norm_num) a t)) ∧
        periodicH2EnergySq P b ≤ C * periodicH2EnergySq P a := by
  obtain ⟨c, _, hc, _, hequiv⟩ := exists_periodicH2EnergySq_equiv P
  let K1 : ℝ := circleEmbedConst 1 * (2 * π / P) * Real.sqrt c⁻¹
  let C : ℝ := 2 * M ^ 2 * (1 + K1 ^ 2)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hϕ_oo : ContDiffOn ℝ 2 ϕ (Ioo (-R) R) := hϕ.mono Ioo_subset_Icc_self
  have hϕ_lip : ∀ x ∈ Ioo (-R) R, ∀ y ∈ Ioo (-R) R, |ϕ x - ϕ y| ≤ M * |x - y| := fun x hx y hy ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun z hz ↦ ((hϕ z (Ioo_subset_Icc_self hz)).contDiffAt
        (Icc_mem_nhds hz.1 hz.2)).differentiableAt (by norm_num))
      (fun z hz ↦ by rw [Real.norm_eq_abs]; exact (hϕ_bd z (Ioo_subset_Icc_self hz)).1)
      (convex_Ioo (-R) R) hy hx
  refine ⟨C, hC_pos, fun a ha_real ha_bd ha_en ↦ ?_⟩
  let u := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) a
  have hnorm_lim : Tendsto (fun N : ℕ ↦ circleEmbedConst 2 * ‖projN 2 N a - a‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_projN 2 a)).const_mul _
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hnorm_lim.eventually
    (ge_mem_nhds (show (0 : ℝ) < R / 4 by positivity)))
  have ha_norm : ‖a‖ ≤ Real.sqrt c⁻¹ := by
    have hsq : ‖a‖ ^ 2 ≤ c⁻¹ := by rw [← one_div, le_div_iff₀ hc]; linarith [(hequiv a).1]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1
      (by rwa [Real.sq_sqrt (inv_nonneg.mpr hc.le)])
  have hex_bk : ∀ k : ℕ, ∃ bk : CircleSobolev 2 ℂ, IsRealValued bk ∧
      (∀ t : ℝ, realToContinuousMap P (by norm_num) bk t =
        ϕ (realToContinuousMap P (by norm_num) (projN 2 (k + N₀) a) t)) ∧
      periodicH2EnergySq P bk ≤ C * periodicH2EnergySq P a := fun k ↦ by
    let aN := projN 2 (k + N₀) a
    let uN := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) aN
    have huN_Ioo : ∀ t : ℝ, uN t ∈ Ioo (-R) R := fun t ↦ by
      have hsub := abs_realToContinuousMap_le P (by norm_num) (aN - a) t
      rw [realToContinuousMap_sub] at hsub
      have hdiff : |uN t - u t| ≤ R / 4 := hsub.trans (hN₀ (k + N₀) (Nat.le_add_left N₀ k))
      exact abs_lt.mp (by linarith [abs_sub_abs_le_abs_sub (uN t) (u t), ha_bd t])
    have huN_cd : ContDiff ℝ 2 uN := by
      rw [show uN = realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3) (projN3 (k + N₀) a) from
        realToContinuousMap_projN3 P (by norm_num) (k + N₀) a]
      exact (contDiff_two_of_three P (projN3 (k + N₀) a)).1
    have hg_cd : ContDiff ℝ 2 (ϕ ∘ uN) := contDiff_iff_contDiffAt.mpr fun t ↦
      ((hϕ (uN t) (Ioo_subset_Icc_self (huN_Ioo t))).contDiffAt
        (Icc_mem_nhds (huN_Ioo t).1 (huN_Ioo t).2)).comp t huN_cd.contDiffAt
    have hg_per : Function.Periodic (ϕ ∘ uN) P := fun t ↦ by
      simp [uN, realToContinuousMap_periodic P (by norm_num) aN t]
    obtain ⟨wN, hw0, -, -⟩ :=
      exists_wkp_two_of_contDiffOn_Icc (lt_add_of_pos_right 0 hP.out) hg_cd.contDiffOn
    obtain ⟨bk, hbk_real, hbk_eq, -, -⟩ :=
      wkp2_to_circleSobolevTwo P 0 wN (hg_cd.of_le one_le_two) hg_per hw0
    refine ⟨bk, hbk_real, hbk_eq, ?_⟩
    have hduN_bd : ∀ t : ℝ, |deriv uN t| ≤ K1 := fun t ↦ by
      have hP0 := hP.out
      rw [(hasDerivAt_realToContinuousMap P (by norm_num)
        (show (1 : ℝ) + 1 ≤ 2 by norm_num) aN t).deriv]
      calc |realToContinuousMap P (by norm_num) _ t|
          ≤ circleEmbedConst 1 * ‖CircleSobolev.derivative P (s := 1) (by norm_num) aN‖ :=
            abs_realToContinuousMap_le P (by norm_num) _ t
        _ ≤ circleEmbedConst 1 * (2 * π / P * ‖aN‖) := mul_le_mul_of_nonneg_left
            (CircleSobolev.norm_derivative_le P (by norm_num) aN) (circleEmbedConst_nonneg 1)
        _ ≤ circleEmbedConst 1 * (2 * π / P * Real.sqrt c⁻¹) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((norm_projN_le 2 (k + N₀) a).trans ha_norm)
              (by positivity)) (circleEmbedConst_nonneg 1)
        _ = K1 := by dsimp only [K1]; ring
    have hpt : ∀ t : ℝ, (ϕ ∘ uN) t ^ 2 + deriv (ϕ ∘ uN) t ^ 2 + iteratedDeriv 2 (ϕ ∘ uN) t ^ 2 ≤
        C * (uN t ^ 2 + deriv uN t ^ 2 + iteratedDeriv 2 uN t ^ 2) := fun t ↦ by
      have hmem := Ioo_subset_Icc_self (huN_Ioo t)
      have h0sq : ϕ (uN t) ^ 2 ≤ M ^ 2 * uN t ^ 2 := by
        have h0 : |ϕ (uN t)| ≤ M * |uN t| := by
          simpa [hϕ0] using hϕ_lip (uN t) (huN_Ioo t) 0 ⟨by linarith, by linarith⟩
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hd1 : ∀ s : ℝ, deriv (ϕ ∘ uN) s = deriv ϕ (uN s) * deriv uN s := fun s ↦
        deriv_comp s (((hϕ (uN s) (Ioo_subset_Icc_self (huN_Ioo s))).contDiffAt
          (Icc_mem_nhds (huN_Ioo s).1 (huN_Ioo s).2)).differentiableAt (by norm_num))
          (huN_cd.differentiable (by norm_num) s)
      have hM1 : deriv ϕ (uN t) ^ 2 ≤ M ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hϕ_bd (uN t) hmem).1 2
      have hM2 : iteratedDeriv 2 ϕ (uN t) ^ 2 ≤ M ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hϕ_bd (uN t) hmem).2 2
      have hK1 : deriv uN t ^ 2 ≤ K1 ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hduN_bd t) 2
      have h1sq : deriv (ϕ ∘ uN) t ^ 2 ≤ M ^ 2 * deriv uN t ^ 2 := by
        rw [hd1 t, mul_pow]; exact mul_le_mul_of_nonneg_right hM1 (sq_nonneg _)
      have hd2 : iteratedDeriv 2 (ϕ ∘ uN) t =
          iteratedDeriv 2 ϕ (uN t) * deriv uN t ^ 2 + deriv ϕ (uN t) * iteratedDeriv 2 uN t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one,
          show deriv (ϕ ∘ uN) = fun s ↦ deriv ϕ (uN s) * deriv uN s from funext hd1]
        have hdϕ_at : DifferentiableAt ℝ (deriv ϕ) (uN t) :=
          (((hϕ_oo.deriv_of_isOpen isOpen_Ioo (by norm_num)) (uN t) (huN_Ioo t)).contDiffAt
            (Ioo_mem_nhds (huN_Ioo t).1 (huN_Ioo t).2)).differentiableAt one_ne_zero
        have hduN_at : DifferentiableAt ℝ (deriv uN) t :=
          ((contDiff_succ_iff_deriv.mp huN_cd).2.2).differentiable one_ne_zero t
        have hmul : HasDerivAt (fun s ↦ deriv ϕ (uN s) * deriv uN s)
            ((deriv (deriv ϕ) (uN t) * deriv uN t) * deriv uN t +
              deriv ϕ (uN t) * deriv (deriv uN) t) t :=
          (hdϕ_at.hasDerivAt.comp t (huN_cd.differentiable (by norm_num) t).hasDerivAt).mul
            hduN_at.hasDerivAt
        rw [hmul.deriv, ← iteratedDeriv_one (f := ϕ), ← iteratedDeriv_succ,
          ← iteratedDeriv_one (f := uN), ← iteratedDeriv_succ]; ring
      have h2sq : iteratedDeriv 2 (ϕ ∘ uN) t ^ 2 ≤
          2 * M ^ 2 * K1 ^ 2 * deriv uN t ^ 2 + 2 * M ^ 2 * iteratedDeriv 2 uN t ^ 2 := by
        rw [hd2]
        have h4 : (iteratedDeriv 2 ϕ (uN t) * deriv uN t ^ 2) ^ 2 ≤
            M ^ 2 * K1 ^ 2 * deriv uN t ^ 2 := by
          rw [mul_pow, show (deriv uN t ^ 2) ^ 2 = deriv uN t ^ 2 * deriv uN t ^ 2 by ring]
          calc iteratedDeriv 2 ϕ (uN t) ^ 2 * (deriv uN t ^ 2 * deriv uN t ^ 2)
              ≤ M ^ 2 * (K1 ^ 2 * deriv uN t ^ 2) := mul_le_mul hM2
                (mul_le_mul_of_nonneg_right hK1 (sq_nonneg _)) (by positivity) (sq_nonneg _)
            _ = M ^ 2 * K1 ^ 2 * deriv uN t ^ 2 := by ring
        have h5 : (deriv ϕ (uN t) * iteratedDeriv 2 uN t) ^ 2 ≤
            M ^ 2 * iteratedDeriv 2 uN t ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right hM1 (sq_nonneg _)
        nlinarith [sq_nonneg (iteratedDeriv 2 ϕ (uN t) * deriv uN t ^ 2 -
          deriv ϕ (uN t) * iteratedDeriv 2 uN t)]
      have hMK : 0 ≤ M ^ 2 * K1 ^ 2 := by positivity
      dsimp only [C, Function.comp_apply]
      nlinarith [sq_nonneg M, sq_nonneg (uN t), sq_nonneg (deriv uN t),
        sq_nonneg (iteratedDeriv 2 uN t)]
    rw [periodicH2EnergySq_eq_integral P 0 hg_cd hbk_real hbk_eq]
    have hci1 : Continuous fun t ↦ (ϕ ∘ uN) t ^ 2 + deriv (ϕ ∘ uN) t ^ 2 +
        iteratedDeriv 2 (ϕ ∘ uN) t ^ 2 :=
      ((hg_cd.continuous.pow 2).add ((hg_cd.continuous_deriv one_le_two).pow 2)).add
        ((hg_cd.continuous_iteratedDeriv 2 le_rfl).pow 2)
    have hci2 : Continuous fun t ↦ C * (uN t ^ 2 + deriv uN t ^ 2 + iteratedDeriv 2 uN t ^ 2) :=
      continuous_const.mul (((huN_cd.continuous.pow 2).add
        ((huN_cd.continuous_deriv one_le_two).pow 2)).add
        ((huN_cd.continuous_iteratedDeriv 2 le_rfl).pow 2))
    have hle := intervalIntegral.integral_mono_on (μ := volume) (le_add_of_nonneg_right hP.out.le)
      (hci1.intervalIntegrable 0 (0 + P)) (hci2.intervalIntegrable 0 (0 + P)) fun t _ ↦ hpt t
    rw [intervalIntegral.integral_const_mul, ← periodicH2EnergySq_eq_integral P 0 huN_cd
      (isRealValued_projN (k + N₀) ha_real) (fun _ ↦ rfl)] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (periodicH2EnergySq_projN_le P (k + N₀) a) hC_pos.le)
  let bseq (k : ℕ) := (hex_bk k).choose
  have hϕu_cont : Continuous (ϕ ∘ u) := hϕ.continuousOn.comp_continuous
    (continuous_realToContinuousMap P (by norm_num) a) fun t ↦
      abs_le.mp ((ha_bd t).trans (by linarith))
  have hϕu_per : Function.Periodic (ϕ ∘ u) P := fun t ↦ by
    simp [u, realToContinuousMap_periodic P (by norm_num) a t]
  let F_lim := periodicRealToCircleC hϕu_cont hϕu_per
  let v0 : CircleSobolev 0 ℂ := CircleSobolev.ofContinuousMap P F_lim
  have hv_tend : Tendsto (fun k ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (bseq k))
      atTop (𝓝 v0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ k : ℕ, ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (bseq k) - v0‖ ≤
        M * (circleEmbedConst 2 * ‖projN 2 (k + N₀) a - a‖) := fun k ↦ by
      rw [show CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (bseq k) - v0 =
          CircleSobolev.ofContinuousMap P
            (CircleSobolev.toContinuousMap P (by norm_num) (bseq k) - F_lim) by
        rw [map_sub, CircleSobolev.ofContinuousMap_toContinuousMap]]
      refine norm_ofContinuousMap_le_of_le P _
        (by positivity [circleEmbedConst_nonneg 2]) fun x ↦ ?_
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [ContinuousMap.sub_apply,
        toContinuousMap_eq_ofReal_realToContinuousMap P (by norm_num) (hex_bk k).choose_spec.1 t,
        (hex_bk k).choose_spec.2.1 t, show F_lim (t : AddCircle P) = (ϕ (u t) : ℂ) by simp [F_lim],
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hsub := abs_realToContinuousMap_le P (by norm_num) (projN 2 (k + N₀) a - a) t
      rw [realToContinuousMap_sub] at hsub
      let uNk := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (projN 2 (k + N₀) a) t
      have hdiff : |uNk - u t| ≤ R / 4 := hsub.trans (hN₀ (k + N₀) (Nat.le_add_left N₀ k))
      have huN_oo : uNk ∈ Ioo (-R) R :=
        abs_lt.mp (by linarith [abs_sub_abs_le_abs_sub uNk (u t), ha_bd t])
      exact (hϕ_lip uNk huN_oo (u t) (abs_lt.mp ((ha_bd t).trans_lt (by linarith)))).trans
        (mul_le_mul_of_nonneg_left hsub hM.le)
    have hlim_sub := (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_projN 2 a)).comp
      (tendsto_add_atTop_nat N₀)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd
      (by simpa using (hlim_sub.const_mul _).const_mul M)
  obtain ⟨b, hb_real, hb_inc, hb_en⟩ := exists_h2_of_tendsto_h0_and_energy_le P
    (fun k ↦ (hex_bk k).choose_spec.1) (fun k ↦ (hex_bk k).choose_spec.2.2) hv_tend
  refine ⟨b, hb_real, fun t ↦ ?_, hb_en⟩
  have hbC : CircleSobolev.toContinuousMap P (by norm_num) b = F_lim :=
    (CircleSobolev.toContinuousMap_eq_iff P _ _ _).2 fun n ↦ by
      simpa [v0] using (congrArg (fun z : CircleSobolev 0 ℂ ↦ z.coeff n) hb_inc).symm
  rw [realToContinuousMap_def, hbC]; simp [F_lim, u]

end HermiteExtensionAndComposition

end Papers.arxiv_2207_09116

end
