module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Li, Hao Cheng, Xiaoxiao Geng, "An
   inverse random source problem for the Helium production-diffusion equation driven by a
   fractional Brownian motion", arXiv:2206.02359, https://arxiv.org/abs/2206.02359. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02359.SphericalBasis
public import Papers.arxiv_2206_02359.FbmIntegral
public import Papers.arxiv_2206_02359.MolchanKernel
public import Papers.arxiv_2206_02359.MolchanReproducing
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2206_02359.FbmRegularRegime

/-!
# Singular Regime `H ∈ (0, 1 / 2)` Covariance Formula (Equation (2.1))

This module completes the singular Hurst regime `H ∈ (0, 1 / 2)` of Jing Li, Hao Cheng, and
Xiaoxiao Geng, *"An inverse random source problem for the Helium production-diffusion equation
driven by a fractional Brownian motion"* (`arXiv:2206.02359v1`, Section 2, Equation (2.1)):

1. **Integration-by-parts representation of the transfer operator**
   (`molchanAdjointOp_eq_sub_integral`): expresses `(K_{H,t}^* φ)(s)` as
   `φ(t) K_H(t, s) - ∫_s^t φ'(v) K_H(v, s) dv`.
2. **Singular-regime covariance formula** (`covariance_wienerIntegralFbm_lt_half`): proves
   `Cov[I_t(ψ), I_t(φ); P] = ∫₀ᵗ (K_{H,t}^* ψ)(s) (K_{H,t}^* φ)(s) ds` for `H ∈ (0, 1 / 2)`
   by expanding `(K_{H,t}^* ψ)(s) (K_{H,t}^* φ)(s)`, applying Fubini's theorem to each of the
   four terms using `integral_molchanKernel_mul_eq_fbmCov`, and matching the `C¹` Riemann–Stieltjes
   double covariance integral from `inner_wienerIntegralFbm_eq_double_integral`.

## Main declarations

* `Papers.arxiv_2206_02359.covariance_wienerIntegralFbm_lt_half`: repaired Equation (2.1)
  covariance formula for `H ∈ (0, 1 / 2)`.

## Source correspondence

* Section 2, Equation (2.1), covariance of deterministic fractional Brownian integrals for
  `H ∈ (0, 1 / 2)`.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Real InnerProductSpace Topology

namespace Papers.arxiv_2206_02359

section SingularRegime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma integrableOn_molchanKernel_left {H s t : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hs : 0 < s) (hst : s < t) :
    IntegrableOn (fun v : ℝ ↦ molchanKernel H v s) (Ioc s t) := by
  have hr : IntervalIntegrable (fun v : ℝ ↦ (v - s) ^ (H - 1 / 2)) volume s t := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (intervalIntegral.intervalIntegrable_rpow' (r := H - 1 / 2) (by linarith)
        (a := (0 : ℝ)) (b := t - s)).comp_sub_right s
  have hint_outer := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp hr).const_mul
    (molchanConstant H)
    |>.add (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := (H / molchanConstant H) * s ^ (H - 1 / 2)))
  refine hint_outer.mono'
    ((measurable_molchanKernel H).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  rw [Real.norm_of_nonneg (molchanKernel_nonneg hH0 hH1 hs hv.1)]
  exact molchanKernel_le_bound hH0 hH1 hs hv.1

private lemma molchanAdjointOp_eq_sub_integral {H t s : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hs : 0 < s) (hst : s < t)
    {φ φ' : ℝ → ℝ}
    (hφ_ftc : ∀ u ∈ Icc (0 : ℝ) t, φ u - φ 0 = ∫ v in (0 : ℝ)..u, φ' v)
    (hφ'_cont : ContinuousOn φ' (Icc 0 t)) :
    molchanAdjointOp H t φ s =
      φ t * molchanKernel H t s - ∫ v in s..t, φ' v * molchanKernel H v s := by
  let μ : Measure ℝ := volume.restrict (Ioc s t)
  have : SigmaFinite μ := inferInstance
  let g : ℝ → ℝ := fun u ↦
    (H - 1 / 2) * molchanConstant H * (u / s) ^ (H - 1 / 2) * (u - s) ^ (H - 3 / 2)
  have hc_pos := molchanConstant_pos hH0 hH1
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.bddAbove_image hφ'_cont.norm
  have hφ'_bdd : ∀ v ∈ Icc (0 : ℝ) t, |φ' v| ≤ Mφ := fun v hv ↦ hMφ ⟨v, hv, rfl⟩
  have hMφ_nn : 0 ≤ Mφ := (abs_nonneg (φ' 0)).trans (hφ'_bdd 0 ⟨le_rfl, (hs.trans hst).le⟩)
  have hφ'_int : IntervalIntegrable φ' volume 0 t :=
    (uIcc_of_le (hs.trans hst).le ▸ hφ'_cont).intervalIntegrable
  have hφ_sub : ∀ u ∈ Icc s t, φ u - φ s = ∫ v in s..u, φ' v := by
    intro u hu
    have hu0 : u ∈ Icc (0 : ℝ) t := ⟨hs.le.trans hu.1, hu.2⟩
    have hs0 : s ∈ Icc (0 : ℝ) t := ⟨hs.le, hst.le⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hφ'_int.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hs.le hst.le)))
      (hφ'_int.mono_set (uIcc_subset_uIcc (Set.mem_uIcc_of_le hs.le hst.le)
        (Set.mem_uIcc_of_le (hs.le.trans hu.1) hu.2)))
    linarith [hφ_ftc u hu0, hφ_ftc s hs0]
  have hk_int := integrableOn_molchanKernel_left hH0 hH1 hs hst
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 then φ' p.1 * g p.2 else 0
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) := by
    have hφ'_meas : AEStronglyMeasurable φ' μ :=
      (hφ'_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.le))).aestronglyMeasurable
        measurableSet_Ioc
    have hg_meas : Measurable g := by dsimp only [g]; fun_prop
    refine ((hφ'_meas.comp_fst).mul (hg_meas.comp measurable_snd).aestronglyMeasurable).indicator
      (measurableSet_le measurable_fst measurable_snd) |>.congr ?_
    exact ae_of_all _ fun p ↦ by by_cases hp : p.1 ≤ p.2 <;> simp [F, Set.indicator, hp]
  have hF_prod : Integrable F (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hgv : ContinuousOn (fun u : ℝ ↦ φ' v * g u) (Icc v t) := by
        dsimp only [g]
        refine continuousOn_const.mul ((continuousOn_const.mul
          ((continuousOn_id.div_const s).rpow_const
            fun u (hu : u ∈ Icc v t) ↦
              Or.inl (div_pos (by dsimp only [id]; linarith [hv.1, hu.1]) hs).ne')).mul
          ((continuousOn_id.sub continuousOn_const).rpow_const
            fun u (hu : u ∈ Icc v t) ↦
              Or.inl (by dsimp only [id, Pi.sub_apply]; linarith [hv.1, hu.1])))
      have hsplit : (fun u ↦ F (v, u)) =ᵐ[μ] (Ioc v t).indicator (fun u ↦ φ' v * g u) := by
        dsimp only [μ]; rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬u ≠ v} = 0)] with u hne hu
        by_cases hvu : v ≤ u
        · simp [F, Set.indicator, hvu, show u ∈ Ioc v t from ⟨lt_of_le_of_ne hvu hne.symm, hu.2⟩]
        · simp [F, Set.indicator, hvu, show u ∉ Ioc v t from fun h ↦ hvu h.1.le]
      exact ((hgv.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
        measurableSet_Ioc).integrableOn.congr hsplit.symm
    · refine ((Integrable.const_mul hk_int Mφ)).mono' (hF_meas.norm.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hsplit : (fun u ↦ ‖F (v, u)‖) =ᵐ[μ]
          (Ioc v t).indicator (fun u ↦ |φ' v| * (-g u)) := by
        dsimp only [μ]; rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬u ≠ v} = 0)] with u hne hu
        by_cases hvu : v ≤ u
        · have hgu_nonpos : g u ≤ 0 := by
            dsimp only [g]
            have h1 : 0 ≤ (u / s) ^ (H - 1 / 2) * (u - s) ^ (H - 3 / 2) :=
              mul_nonneg (Real.rpow_nonneg (div_nonneg (hs.le.trans hu.1.le) hs.le) _)
                (Real.rpow_nonneg (sub_nonneg.mpr hu.1.le) _)
            have : (H - 1 / 2) * molchanConstant H ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) hc_pos.le
            nlinarith
          simp [F, Set.indicator, hvu, show u ∈ Ioc v t from ⟨lt_of_le_of_ne hvu hne.symm, hu.2⟩,
            Real.norm_eq_abs, abs_of_nonpos hgu_nonpos]
        · simp [F, Set.indicator, hvu, show u ∉ Ioc v t from fun h ↦ hvu h.1.le]
      dsimp only [μ]
      rw [integral_congr_ae hsplit, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_left hv.1.le),
        integral_const_mul, ← intervalIntegral.integral_of_le hv.2, intervalIntegral.integral_neg,
        ← molchanKernel_sub_eq_integral hH0 hs hv.1 hv.2]
      have hk_nn := molchanKernel_nonneg hH0 hH1 hs (hv.1.trans_le hv.2)
      have hv_nn := molchanKernel_nonneg hH0 hH1 hs hv.1
      calc |φ' v| * -(molchanKernel H t s - molchanKernel H v s)
        _ ≤ |φ' v| * molchanKernel H v s :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ ≤ Mφ * molchanKernel H v s :=
            mul_le_mul_of_nonneg_right (hφ'_bdd v ⟨hs.le.trans hv.1.le, hv.2⟩) hv_nn
  have h1 : (∫ u, ∫ v, F (v, u) ∂μ ∂μ) = ∫ u in s..t, (φ u - φ s) * g u := by
    have hae : (fun u ↦ ∫ v, F (v, u) ∂μ) =ᵐ[μ] fun u ↦ (φ u - φ s) * g u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hsplit : (fun v ↦ F (v, u)) =ᵐ[μ] (Ioc s u).indicator (fun v ↦ φ' v * g u) := by
        dsimp only [μ]; rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        refine ae_of_all _ fun v hv ↦ ?_
        by_cases hvu : v ≤ u
        · simp [F, Set.indicator, hvu, show v ∈ Ioc s u from ⟨hv.1, hvu⟩]
        · simp [F, Set.indicator, hvu, show v ∉ Ioc s u from fun h ↦ hvu h.2]
      dsimp only [μ]
      rw [integral_congr_ae hsplit, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc_right hu.2),
        integral_mul_const, ← intervalIntegral.integral_of_le hu.1.le,
        ← hφ_sub u ⟨hu.1.le, hu.2⟩]
    dsimp only [μ]; rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le hst.le]
  have h2 : (∫ v, ∫ u, F (v, u) ∂μ ∂μ) =
      (φ t - φ s) * molchanKernel H t s - ∫ v in s..t, φ' v * molchanKernel H v s := by
    have hae : (fun v ↦ ∫ u, F (v, u) ∂μ) =ᵐ[μ]
        fun v ↦ φ' v * molchanKernel H t s - φ' v * molchanKernel H v s := by
      dsimp only [μ]; rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun v hv ↦ ?_
      have hsplit : (fun u ↦ F (v, u)) =ᵐ[volume.restrict (Ioc s t)]
          (Ioc v t).indicator (fun u ↦ φ' v * g u) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬u ≠ v} = 0)] with u hne hu
        by_cases hvu : v ≤ u
        · simp [F, Set.indicator, hvu, show u ∈ Ioc v t from ⟨lt_of_le_of_ne hvu hne.symm, hu.2⟩]
        · simp [F, Set.indicator, hvu, show u ∉ Ioc v t from fun h ↦ hvu h.1.le]
      rw [integral_congr_ae hsplit, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_left hv.1.le),
        integral_const_mul, ← intervalIntegral.integral_of_le hv.2,
        ← molchanKernel_sub_eq_integral hH0 hs hv.1 hv.2]
      ring
    have hφ'_on : IntegrableOn φ' (Ioc s t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp
        (hφ'_int.mono_set (uIcc_subset_uIcc (Set.mem_uIcc_of_le hs.le hst.le)
          (Set.mem_uIcc_of_le (hs.le.trans hst.le) le_rfl)))
    have hint_φk : IntegrableOn (fun v : ℝ ↦ φ' v * molchanKernel H v s) (Ioc s t) := by
      have hφ'_m : AEStronglyMeasurable φ' (volume.restrict (Ioc s t)) :=
        (hφ'_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.le))).aestronglyMeasurable
          measurableSet_Ioc
      refine (Integrable.const_mul hk_int Mφ).mono'
        (hφ'_m.mul ((measurable_molchanKernel H).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (molchanKernel_nonneg hH0 hH1 hs hv.1)]
      exact mul_le_mul_of_nonneg_right (hφ'_bdd v ⟨hs.le.trans hv.1.le, hv.2⟩)
        (molchanKernel_nonneg hH0 hH1 hs hv.1)
    dsimp only [μ]
    rw [integral_congr_ae hae, MeasureTheory.integral_sub (hφ'_on.mul_const _) hint_φk,
      integral_mul_const, ← intervalIntegral.integral_of_le hst.le,
      ← intervalIntegral.integral_of_le hst.le, ← hφ_sub t ⟨hst.le, le_rfl⟩]
  have hswap := MeasureTheory.integral_integral_swap (f := fun v u ↦ F (v, u)) hF_prod
  rw [h1, h2] at hswap
  rw [molchanAdjointOp_def]
  have hcm : ((H - 1 / 2) * ∫ u in s..t,
      (φ u - φ s) * molchanConstant H * (u / s) ^ (H - 1 / 2) * (u - s) ^ (H - 3 / 2)) =
      ∫ u in s..t, (φ u - φ s) * g u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [g]; ring
  rw [hcm, ← hswap]; ring

private lemma abs_integral_mul_molchanKernel_le {H s t Mk : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hs : 0 < s) (hst : s < t)
    {k : ℝ → ℝ} (hk_cont : ContinuousOn k (Icc 0 t))
    (hk_bdd : ∀ v ∈ Icc (0 : ℝ) t, |k v| ≤ Mk) :
    |∫ v in s..t, k v * molchanKernel H v s| ≤ Mk * ∫ v in s..t, molchanKernel H v s := by
  have hk_on := integrableOn_molchanKernel_left hH0 hH1 hs hst
  have hdom_k : IntervalIntegrable (fun v ↦ molchanKernel H v s) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mpr hk_on
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hst.le).trans
    (intervalIntegral.integral_mono_on hst.le ?_ (hdom_k.const_mul Mk) fun v hv ↦ ?_)
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le]
    refine (Integrable.const_mul hk_on Mk).mono'
      ((((hk_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.le))).aestronglyMeasurable
          measurableSet_Ioc).mul
        ((measurable_molchanKernel H).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable).norm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [Real.norm_eq_abs, abs_abs, abs_mul,
      abs_of_nonneg (molchanKernel_nonneg hH0 hH1 hs hv.1)]
    exact mul_le_mul_of_nonneg_right (hk_bdd v ⟨hs.le.trans hv.1.le, hv.2⟩)
      (molchanKernel_nonneg hH0 hH1 hs hv.1)
  · rcases eq_or_lt_of_le hv.1 with rfl | hsv
    · simp [molchanKernel_self (H := H) (by linarith)]
    rw [abs_mul, abs_of_nonneg (molchanKernel_nonneg hH0 hH1 hs hsv)]
    exact mul_le_mul_of_nonneg_right (hk_bdd v ⟨hs.le.trans hv.1, hv.2⟩)
      (molchanKernel_nonneg hH0 hH1 hs hsv)

private noncomputable def molchanDomFn (H t s : ℝ) : ℝ :=
  2 * (molchanConstant H + molchanConstant H * t / (H + 1 / 2)) ^ 2 * (t - s) ^ (2 * H - 1) +
    2 * (H / molchanConstant H + (H / molchanConstant H) * t) ^ 2 * s ^ (2 * H - 1)

private lemma integrableOn_molchanDomFn {H t : ℝ}
    (hH0 : 0 < H) (ht : 0 ≤ t) :
    IntegrableOn (molchanDomFn H t) (Ioc 0 t) := by
  have hp : -1 < 2 * H - 1 := by linarith
  have hi1 : IntegrableOn (fun s : ℝ ↦ s ^ (2 * H - 1)) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
  have hi2 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (2 * H - 1)) (Ioc 0 t) := by
    have hr := (intervalIntegral.intervalIntegrable_rpow' hp
      (a := (0 : ℝ)) (b := t)).comp_sub_left t
    have hr' : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (2 * H - 1)) volume 0 t := by
      simpa only [Function.comp_def, sub_zero, sub_self] using hr.symm
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hr'
  exact (hi2.const_mul _).add (hi1.const_mul _)

private lemma molchanKernel_dom_sq {H s t : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hs0 : 0 < s) (hst : s < t) :
    molchanKernel H t s ^ 2 ≤ molchanDomFn H t s ∧
      (∫ r in s..t, molchanKernel H r s) ^ 2 ≤ molchanDomFn H t s := by
  let A : ℝ := molchanConstant H
  let B : ℝ := H / molchanConstant H
  have hkt := molchanKernel_le_bound hH0 hH1 hs0 hst
  have hint_k : ∫ r in s..t, molchanKernel H r s ≤
      (A * t / (H + 1 / 2)) * (t - s) ^ (H - 1 / 2) + (B * t) * s ^ (H - 1 / 2) := by
    have hr_i : IntervalIntegrable (fun r : ℝ ↦ (r - s) ^ (H - 1 / 2)) volume s t := by
      simpa only [Function.comp_def, sub_add_cancel, zero_add] using
        (intervalIntegral.intervalIntegrable_rpow' (r := H - 1 / 2) (by linarith)
          (a := (0 : ℝ)) (b := t - s)).comp_sub_right s
    have hint_bnd : (∫ r in s..t, molchanKernel H r s) ≤
        ∫ r in s..t, (A * (r - s) ^ (H - 1 / 2) + B * s ^ (H - 1 / 2)) := by
      rw [intervalIntegral.integral_of_le hst.le, intervalIntegral.integral_of_le hst.le]
      refine setIntegral_mono_ae_restrict
        (integrableOn_molchanKernel_left hH0 hH1 hs0 hst)
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp hr_i).const_mul A
          |>.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact molchanKernel_le_bound hH0 hH1 hs0 hr.1
    have hp : -1 < H - 1 / 2 := by linarith
    rw [intervalIntegral.integral_add (hr_i.const_mul A) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (H - 1 / 2)) s,
      integral_rpow (Or.inl hp), show H - 1 / 2 + 1 = H + 1 / 2 by ring,
      sub_self, Real.zero_rpow (by linarith), sub_zero,
      intervalIntegral.integral_const, smul_eq_mul] at hint_bnd
    have hts_le : (t - s) ^ (H + 1 / 2) ≤ t * (t - s) ^ (H - 1 / 2) := by
      have hpow : (t - s) ^ (H + 1 / 2) = (t - s) ^ (H - 1 / 2) * (t - s) := by
        rw [← Real.rpow_add_one (sub_pos.mpr hst).ne']; congr 1; ring
      rw [hpow]; nlinarith [Real.rpow_nonneg (sub_nonneg.mpr hst.le) (H - 1 / 2)]
    have h1 : A * ((t - s) ^ (H + 1 / 2) / (H + 1 / 2)) ≤
        (A * t / (H + 1 / 2)) * (t - s) ^ (H - 1 / 2) := by
      have : A * ((t - s) ^ (H + 1 / 2) / (H + 1 / 2)) =
          (A / (H + 1 / 2)) * (t - s) ^ (H + 1 / 2) := by ring
      rw [this]; calc (A / (H + 1 / 2)) * (t - s) ^ (H + 1 / 2)
        _ ≤ (A / (H + 1 / 2)) * (t * (t - s) ^ (H - 1 / 2)) :=
            mul_le_mul_of_nonneg_left hts_le
              (div_nonneg (molchanConstant_pos hH0 hH1).le (by linarith))
        _ = (A * t / (H + 1 / 2)) * (t - s) ^ (H - 1 / 2) := by ring
    have h2 : (t - s) * (B * s ^ (H - 1 / 2)) ≤ (B * t) * s ^ (H - 1 / 2) := by
      have hB : 0 ≤ B := div_nonneg hH0.le (molchanConstant_pos hH0 hH1).le
      calc (t - s) * (B * s ^ (H - 1 / 2))
        _ = B * s ^ (H - 1 / 2) * (t - s) := by ring
        _ ≤ B * s ^ (H - 1 / 2) * t :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hB (Real.rpow_nonneg hs0.le _))
        _ = (B * t) * s ^ (H - 1 / 2) := by ring
    linarith
  have hts_nn : 0 ≤ (t - s) ^ (H - 1 / 2) := Real.rpow_nonneg (sub_nonneg.mpr hst.le) _
  have hs_nn : 0 ≤ s ^ (H - 1 / 2) := Real.rpow_nonneg hs0.le _
  have hsq1 : ((t - s) ^ (H - 1 / 2)) ^ 2 = (t - s) ^ (2 * H - 1) := by
    rw [sq, ← Real.rpow_add (sub_pos.mpr hst)]; congr 1; ring
  have hsq2 : (s ^ (H - 1 / 2)) ^ 2 = s ^ (2 * H - 1) := by
    rw [sq, ← Real.rpow_add hs0]; congr 1; ring
  have hA_nn : 0 ≤ A := (molchanConstant_pos hH0 hH1).le
  have hB_nn : 0 ≤ B := div_nonneg hH0.le (molchanConstant_pos hH0 hH1).le
  have ht_nn : 0 ≤ t := (hs0.trans hst).le
  have hAt_nn : 0 ≤ A * t / (H + 1 / 2) := div_nonneg (mul_nonneg hA_nn ht_nn) (by linarith)
  have hBt_nn : 0 ≤ B * t := mul_nonneg hB_nn ht_nn
  have hle_sum (c1 c2 x : ℝ) (hc1 : c1 ≤ A + A * t / (H + 1 / 2)) (hc2 : c2 ≤ B + B * t)
      (hx_nn : 0 ≤ x) (hx_le : x ≤ c1 * (t - s) ^ (H - 1 / 2) + c2 * s ^ (H - 1 / 2)) :
      x ^ 2 ≤ ((A + A * t / (H + 1 / 2)) * (t - s) ^ (H - 1 / 2) +
        (B + B * t) * s ^ (H - 1 / 2)) ^ 2 := by
    have hstep : x ≤ (A + A * t / (H + 1 / 2)) * (t - s) ^ (H - 1 / 2) +
        (B + B * t) * s ^ (H - 1 / 2) := by
      have h1 : c1 * (t - s) ^ (H - 1 / 2) ≤
          (A + A * t / (H + 1 / 2)) * (t - s) ^ (H - 1 / 2) :=
        mul_le_mul_of_nonneg_right hc1 hts_nn
      have h2 : c2 * s ^ (H - 1 / 2) ≤ (B + B * t) * s ^ (H - 1 / 2) :=
        mul_le_mul_of_nonneg_right hc2 hs_nn
      linarith
    nlinarith
  refine ⟨?_, ?_⟩
  · have hk_nn := molchanKernel_nonneg hH0 hH1 hs0 hst
    calc molchanKernel H t s ^ 2
      _ ≤ ((A + A * t / (H + 1 / 2)) * (t - s) ^ (H - 1 / 2) +
            (B + B * t) * s ^ (H - 1 / 2)) ^ 2 :=
          hle_sum A B _ (by linarith) (by linarith) hk_nn hkt
      _ ≤ 2 * (A + A * t / (H + 1 / 2)) ^ 2 * ((t - s) ^ (H - 1 / 2)) ^ 2 +
            2 * (B + B * t) ^ 2 * (s ^ (H - 1 / 2)) ^ 2 := by
          nlinarith [sq_nonneg ((A + A * t / (H + 1 / 2)) * (t - s) ^ (H - 1 / 2) -
            (B + B * t) * s ^ (H - 1 / 2))]
      _ = molchanDomFn H t s := by dsimp only [molchanDomFn, A, B]; rw [hsq1, hsq2]
  · have hi_nn : 0 ≤ ∫ r in s..t, molchanKernel H r s :=
      intervalIntegral.integral_nonneg hst.le fun r hr ↦ by
        rcases eq_or_lt_of_le hr.1 with rfl | hsr
        · simp [molchanKernel_self (H := H) (by linarith)]
        exact molchanKernel_nonneg hH0 hH1 hs0 hsr
    calc (∫ r in s..t, molchanKernel H r s) ^ 2
      _ ≤ ((A + A * t / (H + 1 / 2)) * (t - s) ^ (H - 1 / 2) +
            (B + B * t) * s ^ (H - 1 / 2)) ^ 2 :=
          hle_sum (A * t / (H + 1 / 2)) (B * t) _ (by linarith) (by linarith) hi_nn hint_k
      _ ≤ 2 * (A + A * t / (H + 1 / 2)) ^ 2 * ((t - s) ^ (H - 1 / 2)) ^ 2 +
            2 * (B + B * t) ^ 2 * (s ^ (H - 1 / 2)) ^ 2 := by
          nlinarith [sq_nonneg ((A + A * t / (H + 1 / 2)) * (t - s) ^ (H - 1 / 2) -
            (B + B * t) * s ^ (H - 1 / 2))]
      _ = molchanDomFn H t s := by dsimp only [molchanDomFn, A, B]; rw [hsq1, hsq2]

private lemma ae_mem_Ioc_prod {t : ℝ} :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))),
      p.1 ∈ Ioc (0 : ℝ) t ∧ p.2 ∈ Ioc (0 : ℝ) t := by
  let μt : Measure ℝ := volume.restrict (Ioc 0 t)
  change ∀ᵐ p : ℝ × ℝ ∂(μt.prod μt), p.1 ∈ Ioc (0 : ℝ) t ∧ p.2 ∈ Ioc (0 : ℝ) t
  rw [ae_iff]
  have hn1 : μt {x : ℝ | ¬x ∈ Ioc 0 t} = 0 := by
    rw [← ae_iff]; exact ae_restrict_mem measurableSet_Ioc
  have hsub : {p : ℝ × ℝ | ¬(p.1 ∈ Ioc 0 t ∧ p.2 ∈ Ioc 0 t)} ⊆
      ({x : ℝ | ¬x ∈ Ioc 0 t} ×ˢ univ) ∪ (univ ×ˢ {x : ℝ | ¬x ∈ Ioc 0 t}) := by
    intro p hp; simp only [mem_ofPred_eq, not_and_or] at hp
    rcases hp with h1 | h2
    · exact Or.inl ⟨h1, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, h2⟩
  exact measure_mono_null hsub (measure_union_null
    (by rw [Measure.prod_prod, hn1, zero_mul]) (by rw [Measure.prod_prod, hn1, mul_zero]))

private lemma integral_molchanKernel_swap_prod {H t Mg Mk : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (ht : 0 ≤ t) (hMg : 0 ≤ Mg) (hMk : 0 ≤ Mk)
    {g k : ℝ → ℝ}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ioc 0 t)))
    (hk_m : AEStronglyMeasurable k (volume.restrict (Ioc 0 t)))
    (hg_b : ∀ x ∈ Ioc (0 : ℝ) t, |g x| ≤ Mg)
    (hk_b : ∀ x ∈ Ioc (0 : ℝ) t, |k x| ≤ Mk) :
    (∫ s in Ioc (0 : ℝ) t,
      (∫ r in s..t, g r * molchanKernel H r s) *
        (∫ v in s..t, k v * molchanKernel H v s)) =
      ∫ r in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t,
        g r * k v * fbmCov H r.toNNReal v.toNNReal := by
  let μt : Measure ℝ := volume.restrict (Ioc 0 t)
  have : SigmaFinite μt := inferInstance
  let Φ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    if q.2 < q.1.1 ∧ q.2 < q.1.2 then
      g q.1.1 * k q.1.2 * (molchanKernel H q.1.1 q.2 * molchanKernel H q.1.2 q.2)
    else 0
  have hΦ_meas : AEStronglyMeasurable Φ ((μt.prod μt).prod μt) := by
    have hm1 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1) ((μt.prod μt).prod μt) :=
      hg_m.comp_fst.comp_fst
    have hm2 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ k q.1.2) ((μt.prod μt).prod μt) :=
      hk_m.comp_snd.comp_fst
    have hm3 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        molchanKernel H q.1.1 q.2 * molchanKernel H q.1.2 q.2) :=
      ((measurable_molchanKernel H).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        ((measurable_molchanKernel H).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 < q.1.1 ∧ q.2 < q.1.2} :=
      (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)).inter
        (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))
    refine ((hm1.mul hm2).mul hm3.aestronglyMeasurable).indicator hset |>.congr ?_
    exact ae_of_all _ fun q ↦ by
      by_cases hq : q.2 < q.1.1 ∧ q.2 < q.1.2 <;> simp [Φ, Set.indicator, hq]
  have hΦ_int : Integrable Φ ((μt.prod μt).prod μt) := by
    rw [MeasureTheory.integrable_prod_iff hΦ_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_mem_Ioc_prod (t := t)] with p hp
      have hmin_pos : 0 < min p.1 p.2 := lt_min hp.1.1 hp.2.1
      have hmin_le : min p.1 p.2 ≤ t := (min_le_left p.1 p.2).trans hp.1.2
      have hsplit : (fun s ↦ Φ (p, s)) =ᵐ[μt]
          (Ioc 0 (min p.1 p.2)).indicator
            (fun s ↦ g p.1 * k p.2 * (molchanKernel H p.1 s * molchanKernel H p.2 s)) := by
        dsimp only [μt]; rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ min p.1 p.2} = 0)] with s hne hs
        by_cases hlt : s < p.1 ∧ s < p.2
        · simp [Φ, Set.indicator, hlt,
            show s ∈ Ioc 0 (min p.1 p.2) from ⟨hs.1, (lt_min hlt.1 hlt.2).le⟩]
        · have hnot : s ∉ Ioc 0 (min p.1 p.2) := fun h ↦ by
            have hle := lt_of_le_of_ne h.2 hne
            exact hlt ⟨lt_of_lt_of_le hle (min_le_left _ _), lt_of_lt_of_le hle (min_le_right _ _)⟩
          simp [Φ, Set.indicator, hlt, hnot]
      have hint_min : IntegrableOn
          (fun s ↦ molchanKernel H (min p.1 p.2) s * molchanKernel H (max p.1 p.2) s)
          (Ioc 0 (min p.1 p.2)) := by
        refine (integrableOn_molchanKernel_sq hH0 hH1 hmin_pos).mono'
          (((measurable_molchanKernel H).comp (measurable_const.prodMk measurable_id)).mul
            ((measurable_molchanKernel H).comp
              (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
        change ∀ᵐ s ∂volume.restrict (Ioc 0 (min p.1 p.2)), _
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ min p.1 p.2} = 0)] with s hne hs
        have hsr : s < min p.1 p.2 := lt_of_le_of_ne hs.2 hne
        have hk1 := molchanKernel_nonneg hH0 hH1 hs.1 hsr
        have hk2 := molchanKernel_nonneg hH0 hH1 hs.1
          (hsr.trans_le (min_le_max : min p.1 p.2 ≤ max p.1 p.2))
        have hanti := molchanKernel_anti_left hH0 hH1 hs.1 hsr
          (min_le_max : min p.1 p.2 ≤ max p.1 p.2)
        rw [Real.norm_of_nonneg (mul_nonneg hk1 hk2), sq]
        exact mul_le_mul_of_nonneg_left hanti hk1
      have hint_p : IntegrableOn
          (fun s ↦ g p.1 * k p.2 * (molchanKernel H p.1 s * molchanKernel H p.2 s))
          (Ioc 0 (min p.1 p.2)) := by
        have heq_fn : (fun s ↦ molchanKernel H p.1 s * molchanKernel H p.2 s) =
            fun s ↦ molchanKernel H (min p.1 p.2) s * molchanKernel H (max p.1 p.2) s := by
          ext s; rcases le_total p.1 p.2 with h12 | h21
          · rw [min_eq_left h12, max_eq_right h12]
          · rw [min_eq_right h21, max_eq_left h21, mul_comm]
        rw [show (fun s ↦ g p.1 * k p.2 * (molchanKernel H p.1 s * molchanKernel H p.2 s)) =
            fun s ↦ g p.1 * k p.2 *
              (molchanKernel H (min p.1 p.2) s * molchanKernel H (max p.1 p.2) s) from
          funext fun s ↦ congr_arg _ (congr_fun heq_fn s)]
        exact hint_min.const_mul _
      have hint_ind : Integrable
          ((Ioc 0 (min p.1 p.2)).indicator
            (fun s ↦ g p.1 * k p.2 * (molchanKernel H p.1 s * molchanKernel H p.2 s))) μt :=
        (hint_p.integrable_indicator measurableSet_Ioc).integrableOn
      exact hint_ind.congr hsplit.symm
    · refine (integrable_const (Mg * Mk * t ^ (2 * H))).mono'
        (hΦ_meas.norm.integral_prod_right') ?_
      filter_upwards [ae_mem_Ioc_prod (t := t)] with p hp
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hmin_pos : 0 < min p.1 p.2 := lt_min hp.1.1 hp.2.1
      have hmin_le : min p.1 p.2 ≤ t := (min_le_left p.1 p.2).trans hp.1.2
      have hsplit : (fun s ↦ ‖Φ (p, s)‖) =ᵐ[μt]
          (Ioc 0 (min p.1 p.2)).indicator
            (fun s ↦ |g p.1 * k p.2| *
              (molchanKernel H (min p.1 p.2) s * molchanKernel H (max p.1 p.2) s)) := by
        dsimp only [μt]; rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ min p.1 p.2} = 0)] with s hne hs
        by_cases hlt : s < p.1 ∧ s < p.2
        · have hsr : s < min p.1 p.2 := lt_min hlt.1 hlt.2
          have hcomm : molchanKernel H p.1 s * molchanKernel H p.2 s =
              molchanKernel H (min p.1 p.2) s * molchanKernel H (max p.1 p.2) s := by
            rcases le_total p.1 p.2 with h12 | h21
            · rw [min_eq_left h12, max_eq_right h12]
            · rw [min_eq_right h21, max_eq_left h21, mul_comm]
          simp [Φ, Set.indicator, hlt, show s ∈ Ioc 0 (min p.1 p.2) from ⟨hs.1, hsr.le⟩,
            Real.norm_eq_abs, abs_mul, hcomm,
            abs_of_nonneg (molchanKernel_nonneg hH0 hH1 hs.1 hsr),
            abs_of_nonneg (molchanKernel_nonneg hH0 hH1 hs.1 (hsr.trans_le min_le_max))]
        · have hnot : s ∉ Ioc 0 (min p.1 p.2) := fun h ↦ by
            have hle := lt_of_le_of_ne h.2 hne
            exact hlt ⟨lt_of_lt_of_le hle (min_le_left _ _), lt_of_lt_of_le hle (min_le_right _ _)⟩
          simp [Φ, Set.indicator, hlt, hnot]
      dsimp only [μt]
      rw [integral_congr_ae hsplit, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right hmin_le),
        integral_const_mul, ← intervalIntegral.integral_of_le hmin_pos.le,
        integral_molchanKernel_mul_eq_fbmCov hH0 hH1 hmin_pos min_le_max]
      have hcov_nn : 0 ≤ fbmCov H (min p.1 p.2).toNNReal (max p.1 p.2).toNNReal := by
        rw [← integral_molchanKernel_mul_eq_fbmCov hH0 hH1 hmin_pos min_le_max]
        exact intervalIntegral.integral_nonneg hmin_pos.le fun s hs ↦ by
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · simp [molchanKernel_zero_right (by linarith : H ≠ 1 / 2)]
          rcases eq_or_lt_of_le hs.2 with rfl | hsr
          · simp [molchanKernel_self (by linarith : H ≠ 1 / 2)]
          exact mul_nonneg (molchanKernel_nonneg hH0 hH1 hs0 hsr)
            (molchanKernel_nonneg hH0 hH1 hs0 (hsr.trans_le min_le_max))
      have hcov_le : fbmCov H (min p.1 p.2).toNNReal (max p.1 p.2).toNNReal ≤ t ^ (2 * H) := by
        have hmax_pos : 0 < max p.1 p.2 := hmin_pos.trans_le min_le_max
        have hmax_le : max p.1 p.2 ≤ t := max_le hp.1.2 hp.2.2
        simp only [fbmCov_apply, Real.coe_toNNReal _ hmin_pos.le, Real.coe_toNNReal _ hmax_pos.le,
          abs_of_nonneg (sub_nonneg.mpr (min_le_max : min p.1 p.2 ≤ max p.1 p.2))]
        have h1 : (min p.1 p.2) ^ (2 * H) ≤ t ^ (2 * H) :=
          Real.rpow_le_rpow hmin_pos.le hmin_le (by positivity)
        have h2 : (max p.1 p.2) ^ (2 * H) ≤ t ^ (2 * H) :=
          Real.rpow_le_rpow hmax_pos.le hmax_le (by positivity)
        have h3 : 0 ≤ (max p.1 p.2 - min p.1 p.2) ^ (2 * H) :=
          Real.rpow_nonneg (sub_nonneg.mpr min_le_max) _
        linarith
      have hgk_le : |g p.1 * k p.2| ≤ Mg * Mk := by
        rw [abs_mul]; exact mul_le_mul (hg_b p.1 hp.1) (hk_b p.2 hp.2) (abs_nonneg _) hMg
      exact mul_le_mul hgk_le hcov_le hcov_nn (mul_nonneg hMg hMk)
  have hL : (∫ s, ∫ p, Φ (p, s) ∂(μt.prod μt) ∂μt) =
      ∫ s in Ioc (0 : ℝ) t,
        (∫ r in s..t, g r * molchanKernel H r s) *
          (∫ v in s..t, k v * molchanKernel H v s) := by
    dsimp only [μt]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsplit_p : (fun p : ℝ × ℝ ↦ Φ (p, s)) =ᵐ[μt.prod μt]
        fun p : ℝ × ℝ ↦
          ((Ioc s t).indicator (fun r ↦ g r * molchanKernel H r s) p.1) *
            ((Ioc s t).indicator (fun v ↦ k v * molchanKernel H v s) p.2) := by
      filter_upwards [ae_mem_Ioc_prod (t := t)] with p hp
      by_cases hr : s < p.1 <;> by_cases hv : s < p.2
      · simp [Φ, Set.indicator, hr, hv, mem_Ioc, hp.1.2, hp.2.2]; ring
      · simp [Φ, Set.indicator, hr, hv, mem_Ioc, hp.1.2, hp.2.2]
      · simp [Φ, Set.indicator, hr, hv, mem_Ioc, hp.1.2, hp.2.2]
      · simp [Φ, Set.indicator, hr, hv, mem_Ioc, hp.1.2, hp.2.2]
    have hdom_r : IntegrableOn (fun r ↦ molchanKernel H r s) (Ioc s t) := by
      rcases eq_or_lt_of_le hs.2 with rfl | hst
      · simp
      exact integrableOn_molchanKernel_left hH0 hH1 hs.1 hst
    have hi1 : Integrable ((Ioc s t).indicator (fun r ↦ g r * molchanKernel H r s)) μt := by
      have hdom1_on : IntegrableOn (fun r ↦ Mg * molchanKernel H r s) (Ioc s t) :=
        Integrable.const_mul hdom_r Mg
      have hdom1 : Integrable ((Ioc s t).indicator (fun r ↦ Mg * molchanKernel H r s)) μt :=
        (hdom1_on.integrable_indicator measurableSet_Ioc).integrableOn
      refine hdom1.mono'
        ((hg_m.mul ((measurable_molchanKernel H).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable).indicator
          measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      by_cases hmem : r ∈ Ioc s t
      · simp only [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (molchanKernel_nonneg hH0 hH1 hs.1 hmem.1)]
        exact mul_le_mul_of_nonneg_right (hg_b r hr)
          (molchanKernel_nonneg hH0 hH1 hs.1 hmem.1)
      · simp only [Set.indicator_of_notMem hmem, norm_zero, le_rfl]
    have hi2 : Integrable ((Ioc s t).indicator (fun v ↦ k v * molchanKernel H v s)) μt := by
      have hdom2_on : IntegrableOn (fun v ↦ Mk * molchanKernel H v s) (Ioc s t) :=
        Integrable.const_mul hdom_r Mk
      have hdom2 : Integrable ((Ioc s t).indicator (fun v ↦ Mk * molchanKernel H v s)) μt :=
        (hdom2_on.integrable_indicator measurableSet_Ioc).integrableOn
      refine hdom2.mono'
        ((hk_m.mul ((measurable_molchanKernel H).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable).indicator
          measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      by_cases hmem : v ∈ Ioc s t
      · simp only [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (molchanKernel_nonneg hH0 hH1 hs.1 hmem.1)]
        exact mul_le_mul_of_nonneg_right (hk_b v hv)
          (molchanKernel_nonneg hH0 hH1 hs.1 hmem.1)
      · simp only [Set.indicator_of_notMem hmem, norm_zero, le_rfl]
    rw [integral_congr_ae hsplit_p,
      MeasureTheory.integral_prod_mul
        (fun r ↦ (Ioc s t).indicator (fun r ↦ g r * molchanKernel H r s) r)
        (fun v ↦ (Ioc s t).indicator (fun v ↦ k v * molchanKernel H v s) v)]
    dsimp only [μt]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_left hs.1.le),
      integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_left hs.1.le),
      ← intervalIntegral.integral_of_le hs.2, ← intervalIntegral.integral_of_le hs.2]
  have hR : (∫ p, ∫ s, Φ (p, s) ∂μt ∂(μt.prod μt)) =
      ∫ r in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t,
        g r * k v * fbmCov H r.toNNReal v.toNNReal := by
    have hae_p : (fun p : ℝ × ℝ ↦ ∫ s, Φ (p, s) ∂μt) =ᵐ[μt.prod μt]
        fun p : ℝ × ℝ ↦ g p.1 * k p.2 * fbmCov H p.1.toNNReal p.2.toNNReal := by
      filter_upwards [ae_mem_Ioc_prod (t := t)] with p hp
      have hmin_pos : 0 < min p.1 p.2 := lt_min hp.1.1 hp.2.1
      have hmin_le : min p.1 p.2 ≤ t := (min_le_left p.1 p.2).trans hp.1.2
      have hsplit : (fun s ↦ Φ (p, s)) =ᵐ[μt]
          (Ioc 0 (min p.1 p.2)).indicator
            (fun s ↦ g p.1 * k p.2 * (molchanKernel H p.1 s * molchanKernel H p.2 s)) := by
        dsimp only [μt]; rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ min p.1 p.2} = 0)] with s hne hs
        by_cases hlt : s < p.1 ∧ s < p.2
        · simp [Φ, Set.indicator, hlt,
            show s ∈ Ioc 0 (min p.1 p.2) from ⟨hs.1, (lt_min hlt.1 hlt.2).le⟩]
        · have hnot : s ∉ Ioc 0 (min p.1 p.2) := fun h ↦ by
            have hle := lt_of_le_of_ne h.2 hne
            exact hlt ⟨lt_of_lt_of_le hle (min_le_left _ _), lt_of_lt_of_le hle (min_le_right _ _)⟩
          simp [Φ, Set.indicator, hlt, hnot]
      dsimp only [μt]
      rw [integral_congr_ae hsplit, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right hmin_le),
        integral_const_mul, ← intervalIntegral.integral_of_le hmin_pos.le]
      rcases le_total p.1 p.2 with h12 | h21
      · rw [min_eq_left h12, integral_molchanKernel_mul_eq_fbmCov hH0 hH1 hp.1.1 h12]
      · rw [min_eq_right h21]; simp_rw [mul_comm (molchanKernel H p.1 _)]
        rw [integral_molchanKernel_mul_eq_fbmCov hH0 hH1 hp.2.1 h21, fbmCov_symm]
    rw [integral_congr_ae hae_p]
    have hcov_meas : Measurable fun p : ℝ × ℝ ↦ fbmCov H p.1.toNNReal p.2.toNNReal := by
      simp_rw [fbmCov_apply]; fun_prop
    have hint_gk : Integrable
        (Function.uncurry fun r v : ℝ ↦ g r * k v * fbmCov H r.toNNReal v.toNNReal)
        (μt.prod μt) := by
      refine (integrable_const (Mg * Mk * t ^ (2 * H))).mono'
        (((hg_m.comp_fst.mul hk_m.comp_snd).mul hcov_meas.aestronglyMeasurable)) ?_
      filter_upwards [ae_mem_Ioc_prod (t := t)] with p hp
      have hcov_nn : 0 ≤ fbmCov H p.1.toNNReal p.2.toNNReal := by
        rcases le_total p.1 p.2 with h12 | h21
        · rw [← integral_molchanKernel_mul_eq_fbmCov hH0 hH1 hp.1.1 h12]
          exact intervalIntegral.integral_nonneg hp.1.1.le fun s hs ↦ by
            rcases eq_or_lt_of_le hs.1 with rfl | hs0
            · simp [molchanKernel_zero_right (by linarith : H ≠ 1 / 2)]
            rcases eq_or_lt_of_le hs.2 with rfl | hsr
            · simp [molchanKernel_self (by linarith : H ≠ 1 / 2)]
            exact mul_nonneg (molchanKernel_nonneg hH0 hH1 hs0 hsr)
              (molchanKernel_nonneg hH0 hH1 hs0 (hsr.trans_le h12))
        · rw [fbmCov_symm, ← integral_molchanKernel_mul_eq_fbmCov hH0 hH1 hp.2.1 h21]
          exact intervalIntegral.integral_nonneg hp.2.1.le fun s hs ↦ by
            rcases eq_or_lt_of_le hs.1 with rfl | hs0
            · simp [molchanKernel_zero_right (by linarith : H ≠ 1 / 2)]
            rcases eq_or_lt_of_le hs.2 with rfl | hsr
            · simp [molchanKernel_self (by linarith : H ≠ 1 / 2)]
            exact mul_nonneg (molchanKernel_nonneg hH0 hH1 hs0 hsr)
              (molchanKernel_nonneg hH0 hH1 hs0 (hsr.trans_le h21))
      rw [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hcov_nn]
      have hcov_le : fbmCov H p.1.toNNReal p.2.toNNReal ≤ t ^ (2 * H) := by
        simp only [fbmCov_apply, Real.coe_toNNReal _ hp.1.1.le, Real.coe_toNNReal _ hp.2.1.le]
        have h1 : p.1 ^ (2 * H) ≤ t ^ (2 * H) :=
          Real.rpow_le_rpow hp.1.1.le hp.1.2 (by positivity)
        have h2 : p.2 ^ (2 * H) ≤ t ^ (2 * H) :=
          Real.rpow_le_rpow hp.2.1.le hp.2.2 (by positivity)
        have h3 : 0 ≤ |p.2 - p.1| ^ (2 * H) := Real.rpow_nonneg (abs_nonneg _) _
        linarith
      exact mul_le_mul (mul_le_mul (hg_b p.1 hp.1) (hk_b p.2 hp.2) (abs_nonneg _) hMg)
        hcov_le hcov_nn (mul_nonneg hMg hMk)
    change ∫ z : ℝ × ℝ,
        Function.uncurry (fun r v : ℝ ↦ g r * k v * fbmCov H r.toNNReal v.toNNReal) z
        ∂(μt.prod μt) = _
    rw [MeasureTheory.integral_prod _ hint_gk]
    dsimp only [μt]
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
      dsimp only [Function.uncurry]
      exact (intervalIntegral.integral_of_le ht).symm
  have hswap := MeasureTheory.integral_integral_swap (f := fun p s ↦ Φ (p, s)) hΦ_int
  rw [hL, hR] at hswap; linarith

private lemma integral_molchanKernel_swap_single {H t Mk : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (ht : 0 ≤ t) (hMk : 0 ≤ Mk)
    {k : ℝ → ℝ}
    (hk_m : AEStronglyMeasurable k (volume.restrict (Ioc 0 t)))
    (hk_b : ∀ x ∈ Ioc (0 : ℝ) t, |k x| ≤ Mk) :
    (∫ s in Ioc (0 : ℝ) t,
      molchanKernel H t s * ∫ v in s..t, k v * molchanKernel H v s) =
      ∫ v in (0 : ℝ)..t, k v * fbmCov H t.toNNReal v.toNNReal := by
  let μt : Measure ℝ := volume.restrict (Ioc 0 t)
  have : SigmaFinite μt := inferInstance
  let Ψ : ℝ × ℝ → ℝ := fun p ↦
    if p.2 < p.1 then k p.1 * (molchanKernel H t p.2 * molchanKernel H p.1 p.2) else 0
  have hΨ_meas : AEStronglyMeasurable Ψ (μt.prod μt) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ molchanKernel H t p.2 * molchanKernel H p.1 p.2) :=
      ((measurable_molchanKernel H).comp (measurable_const.prodMk measurable_snd)).mul
        ((measurable_molchanKernel H).comp (measurable_fst.prodMk measurable_snd))
    refine ((hk_m.comp_fst).mul hm.aestronglyMeasurable).indicator
      (measurableSet_lt measurable_snd measurable_fst) |>.congr ?_
    exact ae_of_all _ fun p ↦ by by_cases hp : p.2 < p.1 <;> simp [Ψ, Set.indicator, hp]
  have hΨ_int : Integrable Ψ (μt.prod μt) := by
    rw [MeasureTheory.integrable_prod_iff hΨ_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hsplit : (fun s ↦ Ψ (v, s)) =ᵐ[μt]
          (Ioc 0 v).indicator (fun s ↦ k v * (molchanKernel H t s * molchanKernel H v s)) := by
        dsimp only [μt]; rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ v} = 0)] with s hne hs
        by_cases hlt : s < v
        · simp [Ψ, Set.indicator, hlt, show s ∈ Ioc 0 v from ⟨hs.1, hlt.le⟩]
        · have hnot : s ∉ Ioc 0 v := fun h ↦ hlt (lt_of_le_of_ne h.2 hne)
          simp [Ψ, Set.indicator, hlt, hnot]
      have hint_v : IntegrableOn
          (fun s ↦ k v * (molchanKernel H t s * molchanKernel H v s)) (Ioc 0 v) := by
        refine ((integrableOn_molchanKernel_sq hH0 hH1 hv.1).const_mul |k v|).mono'
          (((measurable_molchanKernel H).comp (measurable_const.prodMk measurable_id)).mul
            ((measurable_molchanKernel H).comp
              (measurable_const.prodMk measurable_id)) |>.const_mul (k v)).aestronglyMeasurable ?_
        change ∀ᵐ s ∂volume.restrict (Ioc 0 v), _
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ v} = 0)] with s hne hs
        have hsv : s < v := lt_of_le_of_ne hs.2 hne
        have hkt := molchanKernel_nonneg hH0 hH1 hs.1 (hsv.trans_le hv.2)
        have hkv := molchanKernel_nonneg hH0 hH1 hs.1 hsv
        have hanti := molchanKernel_anti_left hH0 hH1 hs.1 hsv hv.2
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hkt hkv), sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hanti hkv) (abs_nonneg _)
      have hint_ind : Integrable
          ((Ioc 0 v).indicator (fun s ↦ k v * (molchanKernel H t s * molchanKernel H v s))) μt :=
        (hint_v.integrable_indicator measurableSet_Ioc).integrableOn
      exact hint_ind.congr hsplit.symm
    · refine (integrable_const (Mk * t ^ (2 * H))).mono' (hΨ_meas.norm.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hsplit : (fun s ↦ ‖Ψ (v, s)‖) =ᵐ[μt]
          (Ioc 0 v).indicator (fun s ↦ |k v| * (molchanKernel H v s * molchanKernel H t s)) := by
        dsimp only [μt]; rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ v} = 0)] with s hne hs
        by_cases hlt : s < v
        · have hkt := molchanKernel_nonneg hH0 hH1 hs.1 (hlt.trans_le hv.2)
          have hkv := molchanKernel_nonneg hH0 hH1 hs.1 hlt
          simp [Ψ, Set.indicator, hlt, show s ∈ Ioc 0 v from ⟨hs.1, hlt.le⟩,
            Real.norm_eq_abs, abs_of_nonneg hkt, abs_of_nonneg hkv,
            mul_comm (molchanKernel H t s)]
        · have hnot : s ∉ Ioc 0 v := fun h ↦ hlt (lt_of_le_of_ne h.2 hne)
          simp [Ψ, Set.indicator, hlt, hnot]
      dsimp only [μt]
      rw [integral_congr_ae hsplit, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right hv.2),
        integral_const_mul, ← intervalIntegral.integral_of_le hv.1.le,
        integral_molchanKernel_mul_eq_fbmCov hH0 hH1 hv.1 hv.2]
      have hcov_nn : 0 ≤ fbmCov H v.toNNReal t.toNNReal := by
        rw [← integral_molchanKernel_mul_eq_fbmCov hH0 hH1 hv.1 hv.2]
        exact intervalIntegral.integral_nonneg hv.1.le fun s hs ↦ by
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · simp [molchanKernel_zero_right (by linarith : H ≠ 1 / 2)]
          rcases eq_or_lt_of_le hs.2 with rfl | hsr
          · simp [molchanKernel_self (by linarith : H ≠ 1 / 2)]
          exact mul_nonneg (molchanKernel_nonneg hH0 hH1 hs0 hsr)
            (molchanKernel_nonneg hH0 hH1 hs0 (hsr.trans_le hv.2))
      have hcov_le : fbmCov H v.toNNReal t.toNNReal ≤ t ^ (2 * H) := by
        simp only [fbmCov_apply, Real.coe_toNNReal _ hv.1.le, Real.coe_toNNReal _ ht,
          abs_of_nonneg (sub_nonneg.mpr hv.2)]
        have h1 : v ^ (2 * H) ≤ t ^ (2 * H) := Real.rpow_le_rpow hv.1.le hv.2 (by positivity)
        have h2 : 0 ≤ (t - v) ^ (2 * H) := Real.rpow_nonneg (sub_nonneg.mpr hv.2) _
        linarith
      exact mul_le_mul (hk_b v hv) hcov_le hcov_nn hMk
  have hL1 : (∫ s, ∫ v, Ψ (v, s) ∂μt ∂μt) =
      ∫ s in Ioc (0 : ℝ) t,
        molchanKernel H t s * ∫ v in s..t, k v * molchanKernel H v s := by
    dsimp only [μt]; refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsplit : (fun v ↦ Ψ (v, s)) =ᵐ[volume.restrict (Ioc 0 t)]
        (Ioc s t).indicator (fun v ↦ molchanKernel H t s * (k v * molchanKernel H v s)) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun v hv ↦ ?_
      by_cases hlt : s < v
      · simp [Ψ, Set.indicator, hlt, show v ∈ Ioc s t from ⟨hlt, hv.2⟩]; ring
      · simp [Ψ, Set.indicator, hlt, show v ∉ Ioc s t from fun h ↦ hlt h.1]
    rw [integral_congr_ae hsplit, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_left hs.1.le),
      integral_const_mul, ← intervalIntegral.integral_of_le hs.2]
  have hR1 : (∫ v, ∫ s, Ψ (v, s) ∂μt ∂μt) =
      ∫ v in (0 : ℝ)..t, k v * fbmCov H t.toNNReal v.toNNReal := by
    have hae : (fun v ↦ ∫ s, Ψ (v, s) ∂μt) =ᵐ[μt]
        fun v ↦ k v * fbmCov H t.toNNReal v.toNNReal := by
      dsimp only [μt]; rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun v hv ↦ ?_
      have hsplit : (fun s ↦ Ψ (v, s)) =ᵐ[volume.restrict (Ioc 0 t)]
          (Ioc 0 v).indicator (fun s ↦ k v * (molchanKernel H v s * molchanKernel H t s)) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ v} = 0)] with s hne hs
        by_cases hlt : s < v
        · simp [Ψ, Set.indicator, hlt, show s ∈ Ioc 0 v from ⟨hs.1, hlt.le⟩,
            mul_comm (molchanKernel H t s)]
        · have hnot : s ∉ Ioc 0 v := fun h ↦ hlt (lt_of_le_of_ne h.2 hne)
          simp [Ψ, Set.indicator, hlt, hnot]
      rw [integral_congr_ae hsplit, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right hv.2),
        integral_const_mul, ← intervalIntegral.integral_of_le hv.1.le,
        integral_molchanKernel_mul_eq_fbmCov hH0 hH1 hv.1 hv.2, fbmCov_symm]
    dsimp only [μt]; rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le ht]
  have hswap := MeasureTheory.integral_integral_swap (f := fun v s ↦ Ψ (v, s)) hΨ_int
  rw [hL1, hR1] at hswap; linarith

private lemma aestronglyMeasurable_intervalIntegral_mul_molchanKernel {H t : ℝ}
    {k : ℝ → ℝ} (hk_m : AEStronglyMeasurable k (volume.restrict (Ioc 0 t))) :
    AEStronglyMeasurable (fun s : ℝ ↦ ∫ v in s..t, k v * molchanKernel H v s)
      (volume.restrict (Ioc 0 t)) := by
  let μt : Measure ℝ := volume.restrict (Ioc 0 t)
  have heq : (fun s ↦ ∫ v in s..t, k v * molchanKernel H v s) =ᵐ[μt]
      fun s ↦ ∫ v, (if s < v then k v * molchanKernel H v s else 0) ∂μt := by
    dsimp only [μt]; rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun s hs ↦ ?_
    conv_lhs => rw [intervalIntegral.integral_of_le hs.2, ← integral_indicator measurableSet_Ioc]
    conv_rhs => rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    by_cases hlt : s < v <;> by_cases hvt : v ≤ t <;>
      simp [Set.indicator, mem_Ioc, hlt, hvt, show s < v → 0 < v from fun h ↦ hs.1.trans h]
  have hm_pair : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ if p.1 < p.2 then k p.2 * molchanKernel H p.2 p.1 else 0)
      (μt.prod μt) := by
    have hm_prod : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ k p.2 * molchanKernel H p.2 p.1) (μt.prod μt) :=
      hk_m.comp_snd.mul ((measurable_molchanKernel H).comp
        (measurable_snd.prodMk measurable_fst)).aestronglyMeasurable
    have hm := hm_prod.indicator (measurableSet_lt measurable_fst measurable_snd)
    exact hm.congr (ae_of_all _ fun p ↦ by by_cases hp : p.1 < p.2 <;> simp [Set.indicator, hp])
  exact hm_pair.integral_prod_right'.congr heq.symm

/-- **Covariance formula for `H ∈ (0, 1 / 2)` (Equation (2.1))**:
for `C¹` integrands `ψ, φ` on `[0, t]`,
`cov[wienerIntegralFbm hX _ t ψ ψ', wienerIntegralFbm hX _ t φ φ'; P] =
  ∫ s in 0..t, molchanAdjointOp H t ψ s * molchanAdjointOp H t φ s`. -/
public theorem covariance_wienerIntegralFbm_lt_half
    {H : ℝ} (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) (hH1 : H < 1 / 2) (t : ℝ≥0)
    {ψ ψ' φ φ' : ℝ → ℝ}
    (hψ_ftc : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), ψ u - ψ 0 = ∫ s in (0 : ℝ)..u, ψ' s)
    (hψ'_cont : ContinuousOn ψ' (Icc 0 (t : ℝ)))
    (hφ_ftc : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), φ u - φ 0 = ∫ s in (0 : ℝ)..u, φ' s)
    (hφ'_cont : ContinuousOn φ' (Icc 0 (t : ℝ))) :
    cov[wienerIntegralFbm hX hH0 t ψ ψ', wienerIntegralFbm hX hH0 t φ φ'; P] =
      ∫ s in (0 : ℝ)..(t : ℝ), molchanAdjointOp H t ψ s * molchanAdjointOp H t φ s := by
  rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
  · have ht_zero : t = 0 := NNReal.coe_eq_zero.mp ht0.symm
    subst ht_zero
    rw [covariance_wienerIntegralFbm_eq_inner hX hH0 0
        (by simp [IntervalIntegrable]) (by simp [IntervalIntegrable]),
      wienerIntegralFbm_zero, inner_zero_left]
    simp
  have hψ'_int : IntervalIntegrable ψ' volume 0 (t : ℝ) :=
    (uIcc_of_le t.coe_nonneg ▸ hψ'_cont).intervalIntegrable
  have hφ'_int : IntervalIntegrable φ' volume 0 (t : ℝ) :=
    (uIcc_of_le t.coe_nonneg ▸ hφ'_cont).intervalIntegrable
  rw [covariance_wienerIntegralFbm_eq_inner hX hH0 t hψ'_int hφ'_int,
    inner_wienerIntegralFbm_eq_double_integral hX hH0 t hψ'_int hφ'_int]
  let μt : Measure ℝ := volume.restrict (Ioc 0 (t : ℝ))
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.bddAbove_image hψ'_cont.norm
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.bddAbove_image hφ'_cont.norm
  have hψ'_bdd : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), |ψ' r| ≤ Mψ := fun r hr ↦ hMψ ⟨r, hr, rfl⟩
  have hφ'_bdd : ∀ v ∈ Icc (0 : ℝ) (t : ℝ), |φ' v| ≤ Mφ := fun v hv ↦ hMφ ⟨v, hv, rfl⟩
  have hMψ_nn : 0 ≤ Mψ := (abs_nonneg (ψ' 0)).trans (hψ'_bdd 0 ⟨le_rfl, t.coe_nonneg⟩)
  have hMφ_nn : 0 ≤ Mφ := (abs_nonneg (φ' 0)).trans (hφ'_bdd 0 ⟨le_rfl, t.coe_nonneg⟩)
  have hψ'_meas : AEStronglyMeasurable ψ' μt :=
    (hψ'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hφ'_meas : AEStronglyMeasurable φ' μt :=
    (hφ'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hgdom_int := integrableOn_molchanDomFn hH0 t.coe_nonneg
  let T1 : ℝ → ℝ := fun s ↦ ψ (t : ℝ) * φ (t : ℝ) * molchanKernel H t s ^ 2
  let T2 : ℝ → ℝ := fun s ↦
    ψ (t : ℝ) * (molchanKernel H t s * ∫ v in s..(t : ℝ), φ' v * molchanKernel H v s)
  let T3 : ℝ → ℝ := fun s ↦
    φ (t : ℝ) * (molchanKernel H t s * ∫ r in s..(t : ℝ), ψ' r * molchanKernel H r s)
  let T4 : ℝ → ℝ := fun s ↦
    (∫ r in s..(t : ℝ), ψ' r * molchanKernel H r s) *
      (∫ v in s..(t : ℝ), φ' v * molchanKernel H v s)
  have hT1_int : IntegrableOn T1 (Ioc 0 (t : ℝ)) := by
    refine (hgdom_int.const_mul (|ψ (t : ℝ) * φ (t : ℝ)|)).mono'
      (((measurable_molchanKernel H).comp (measurable_const.prodMk measurable_id)).pow_const 2
        |>.const_mul _).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ (t : ℝ)} = 0)] with s hne hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (molchanKernel H t s))]
    exact mul_le_mul_of_nonneg_left
      (molchanKernel_dom_sq hH0 hH1 hs.1 (lt_of_le_of_ne hs.2 hne)).1 (abs_nonneg _)
  have hT1_val : ∫ s in Ioc (0 : ℝ) (t : ℝ), T1 s = ψ (t : ℝ) * φ (t : ℝ) * fbmCov H t t := by
    dsimp only [T1]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le t.coe_nonneg]
    simp_rw [sq]
    rw [integral_molchanKernel_mul_eq_fbmCov hH0 hH1 ht_pos le_rfl, Real.toNNReal_coe]
  have hT2_int : IntegrableOn T2 (Ioc 0 (t : ℝ)) := by
    have hk_m : AEStronglyMeasurable (fun s : ℝ ↦ molchanKernel H t s)
        (volume.restrict (Ioc 0 (t : ℝ))) :=
      ((measurable_molchanKernel H).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    refine (hgdom_int.const_mul (|ψ (t : ℝ)| * Mφ)).mono'
      ((hk_m.mul (aestronglyMeasurable_intervalIntegral_mul_molchanKernel hφ'_meas)).const_mul
        (ψ (t : ℝ))) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ (t : ℝ)} = 0)] with s hne hs
    have hst : s < (t : ℝ) := lt_of_le_of_ne hs.2 hne
    obtain ⟨_, hk2⟩ := molchanKernel_dom_sq hH0 hH1 hs.1 hst
    have hint_le := abs_integral_mul_molchanKernel_le hH0 hH1 hs.1 hst hφ'_cont hφ'_bdd
    have hkt_nn := molchanKernel_nonneg hH0 hH1 hs.1 hst
    dsimp only [T2]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hkt_nn]
    calc |ψ (t : ℝ)| * (molchanKernel H t s * |∫ v in s..(t : ℝ), φ' v * molchanKernel H v s|)
      _ ≤ |ψ (t : ℝ)| * (molchanKernel H t s * (Mφ * ∫ v in s..(t : ℝ), molchanKernel H v s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le hkt_nn) (abs_nonneg _)
      _ = (|ψ (t : ℝ)| * Mφ) *
            (molchanKernel H t s * ∫ v in s..(t : ℝ), molchanKernel H v s) := by ring
      _ ≤ (|ψ (t : ℝ)| * Mφ) * molchanDomFn H t s := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) hMφ_nn)
          nlinarith [sq_nonneg (molchanKernel H t s - ∫ v in s..(t : ℝ), molchanKernel H v s)]
  have hT2_val : ∫ s in Ioc (0 : ℝ) (t : ℝ), T2 s =
      ψ (t : ℝ) * ∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov H t u.toNNReal := by
    dsimp only [T2]; rw [integral_const_mul,
      integral_molchanKernel_swap_single hH0 hH1 t.coe_nonneg hMφ_nn hφ'_meas
        (fun v hv ↦ hφ'_bdd v ⟨hv.1.le, hv.2⟩)]
    simp only [Real.toNNReal_coe]
  have hT3_int : IntegrableOn T3 (Ioc 0 (t : ℝ)) := by
    have hk_m : AEStronglyMeasurable (fun s : ℝ ↦ molchanKernel H t s)
        (volume.restrict (Ioc 0 (t : ℝ))) :=
      ((measurable_molchanKernel H).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    refine (hgdom_int.const_mul (|φ (t : ℝ)| * Mψ)).mono'
      ((hk_m.mul (aestronglyMeasurable_intervalIntegral_mul_molchanKernel hψ'_meas)).const_mul
        (φ (t : ℝ))) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ (t : ℝ)} = 0)] with s hne hs
    have hst : s < (t : ℝ) := lt_of_le_of_ne hs.2 hne
    obtain ⟨_, hk2⟩ := molchanKernel_dom_sq hH0 hH1 hs.1 hst
    have hint_le := abs_integral_mul_molchanKernel_le hH0 hH1 hs.1 hst hψ'_cont hψ'_bdd
    have hkt_nn := molchanKernel_nonneg hH0 hH1 hs.1 hst
    dsimp only [T3]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hkt_nn]
    calc |φ (t : ℝ)| * (molchanKernel H t s * |∫ r in s..(t : ℝ), ψ' r * molchanKernel H r s|)
      _ ≤ |φ (t : ℝ)| * (molchanKernel H t s * (Mψ * ∫ r in s..(t : ℝ), molchanKernel H r s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le hkt_nn) (abs_nonneg _)
      _ = (|φ (t : ℝ)| * Mψ) *
            (molchanKernel H t s * ∫ r in s..(t : ℝ), molchanKernel H r s) := by ring
      _ ≤ (|φ (t : ℝ)| * Mψ) * molchanDomFn H t s := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) hMψ_nn)
          nlinarith [sq_nonneg (molchanKernel H t s - ∫ r in s..(t : ℝ), molchanKernel H r s)]
  have hT3_val : ∫ s in Ioc (0 : ℝ) (t : ℝ), T3 s =
      φ (t : ℝ) * ∫ r in (0 : ℝ)..(t : ℝ), ψ' r * fbmCov H r.toNNReal t := by
    dsimp only [T3]; rw [integral_const_mul,
      integral_molchanKernel_swap_single hH0 hH1 t.coe_nonneg hMψ_nn hψ'_meas
        (fun r hr ↦ hψ'_bdd r ⟨hr.1.le, hr.2⟩)]
    simp only [Real.toNNReal_coe]
    congr 1; refine intervalIntegral.integral_congr fun r _ ↦ by rw [fbmCov_symm]
  have hT4_int : IntegrableOn T4 (Ioc 0 (t : ℝ)) := by
    refine (hgdom_int.const_mul (Mψ * Mφ)).mono'
      ((aestronglyMeasurable_intervalIntegral_mul_molchanKernel hψ'_meas).mul
        (aestronglyMeasurable_intervalIntegral_mul_molchanKernel hφ'_meas)) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ (t : ℝ)} = 0)] with s hne hs
    have hst : s < (t : ℝ) := lt_of_le_of_ne hs.2 hne
    obtain ⟨_, hk2⟩ := molchanKernel_dom_sq hH0 hH1 hs.1 hst
    have hi_nn : 0 ≤ ∫ r in s..(t : ℝ), molchanKernel H r s :=
      intervalIntegral.integral_nonneg hst.le fun r hr ↦ by
        rcases eq_or_lt_of_le hr.1 with rfl | hsr
        · simp [molchanKernel_self (by linarith : H ≠ 1 / 2)]
        exact molchanKernel_nonneg hH0 hH1 hs.1 hsr
    have hb_r := abs_integral_mul_molchanKernel_le hH0 hH1 hs.1 hst hψ'_cont hψ'_bdd
    have hb_v := abs_integral_mul_molchanKernel_le hH0 hH1 hs.1 hst hφ'_cont hφ'_bdd
    dsimp only [T4]; rw [Real.norm_eq_abs, abs_mul]
    calc |∫ r in s..(t : ℝ), ψ' r * molchanKernel H r s| *
          |∫ v in s..(t : ℝ), φ' v * molchanKernel H v s|
      _ ≤ (Mψ * ∫ r in s..(t : ℝ), molchanKernel H r s) *
            (Mφ * ∫ v in s..(t : ℝ), molchanKernel H v s) :=
          mul_le_mul hb_r hb_v (abs_nonneg _) (mul_nonneg hMψ_nn hi_nn)
      _ = (Mψ * Mφ) * (∫ r in s..(t : ℝ), molchanKernel H r s) ^ 2 := by ring
      _ ≤ (Mψ * Mφ) * molchanDomFn H t s :=
          mul_le_mul_of_nonneg_left hk2 (mul_nonneg hMψ_nn hMφ_nn)
  have hT4_val : ∫ s in Ioc (0 : ℝ) (t : ℝ), T4 s =
      ∫ r in (0 : ℝ)..(t : ℝ), ∫ v in (0 : ℝ)..(t : ℝ),
        ψ' r * φ' v * fbmCov H r.toNNReal v.toNNReal :=
    integral_molchanKernel_swap_prod hH0 hH1 t.coe_nonneg hMψ_nn hMφ_nn hψ'_meas hφ'_meas
      (fun r hr ↦ hψ'_bdd r ⟨hr.1.le, hr.2⟩) (fun v hv ↦ hφ'_bdd v ⟨hv.1.le, hv.2⟩)
  have hprod_ae :
      (fun s : ℝ ↦ molchanAdjointOp H t ψ s * molchanAdjointOp H t φ s)
        =ᵐ[volume.restrict (Ioc 0 (t : ℝ))]
        fun s ↦ T1 s - T2 s - T3 s + T4 s := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ (t : ℝ)} = 0)] with s hne hs
    have hst : s < (t : ℝ) := lt_of_le_of_ne hs.2 hne
    rw [molchanAdjointOp_eq_sub_integral hH0 hH1 hs.1 hst hψ_ftc hψ'_cont,
      molchanAdjointOp_eq_sub_integral hH0 hH1 hs.1 hst hφ_ftc hφ'_cont]
    dsimp only [T1, T2, T3, T4]; ring
  conv_rhs => rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_congr_ae hprod_ae]
  have h12 : ∫ a in Ioc (0 : ℝ) (t : ℝ), (T1 a - T2 a) =
      (∫ a in Ioc (0 : ℝ) (t : ℝ), T1 a) - ∫ a in Ioc (0 : ℝ) (t : ℝ), T2 a :=
    MeasureTheory.integral_sub hT1_int hT2_int
  have h123 : ∫ a in Ioc (0 : ℝ) (t : ℝ), (T1 a - T2 a - T3 a) =
      (∫ a in Ioc (0 : ℝ) (t : ℝ), (T1 a - T2 a)) - ∫ a in Ioc (0 : ℝ) (t : ℝ), T3 a :=
    MeasureTheory.integral_sub (hT1_int.sub hT2_int) hT3_int
  have h1234 : ∫ a in Ioc (0 : ℝ) (t : ℝ), (T1 a - T2 a - T3 a + T4 a) =
      (∫ a in Ioc (0 : ℝ) (t : ℝ), (T1 a - T2 a - T3 a)) + ∫ a in Ioc (0 : ℝ) (t : ℝ), T4 a :=
    MeasureTheory.integral_add ((hT1_int.sub hT2_int).sub hT3_int) hT4_int
  rw [h1234, h123, h12, hT1_val, hT2_val, hT3_val, hT4_val]

end SingularRegime

end Papers.arxiv_2206_02359
