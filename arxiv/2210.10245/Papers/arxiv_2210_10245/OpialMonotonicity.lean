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

public import Papers.arxiv_2210_10245.CoreDefs

import PaperLib.Analysis.RadonTransform.AbelBetaKernel
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Opial's Monotonicity Lemma

Formalization of Opial's monotonicity lemma from Section 2
(`main.tex`, `arXiv:2210.10245v2`, lines 210–214) of Jihua Wang,
*"A potential system with infinitely many critical periods"*.

## Main declarations

* **Abel integral inversion identity**:
  `Papers.arxiv_2210_10245.turningPoint_sq_div_eq_abel_integral`.
* **Opial's monotonicity theorem**:
  `Papers.arxiv_2210_10245.opial_monotone_potential_div_sq`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - `\label{OLEMA}` (lines 210–214, Opial's Theorem 6):
    `turningPoint_sq_div_eq_abel_integral`, `opial_monotone_potential_div_sq`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2210_10245

/-! ### Opial's monotonicity theorem -/

private lemma intervalIntegrable_inv_sqrt_energy_sub {g G : ℝ → ℝ}
    (hG : ∀ x : ℝ, HasDerivAt G (g x) x) {h b : ℝ} (hb : 0 < b)
    (hlt : ∀ x ∈ Ico (0 : ℝ) b, G x < h) (hGb : G b = h) (hgb : 0 < g b) :
    IntervalIntegrable (fun x ↦ (Real.sqrt (h - G x))⁻¹) volume 0 b := by
  have h2 := ODE.intervalIntegrable_inv_sqrt_right_turning (Q := fun x ↦ -g x)
    (U := fun x ↦ 2 * G x) (E := 2 * h) hb (fun x ↦ ((hG x).const_mul 2).congr_deriv (by ring))
    (fun x hx ↦ by linarith [hlt x hx]) (by linarith) (by linarith)
  refine (h2.const_mul (Real.sqrt 2)).congr fun x _ ↦ ?_
  rw [show 2 * h - 2 * G x = 2 * (h - G x) by ring, Real.sqrt_mul two_pos.le, mul_inv]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne']

private lemma turningPoint_zero {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G) :
    turningPoint G 0 = 0 := by
  classical
  rw [turningPoint_def]; split_ifs with ex
  · exfalso; rcases ex with ⟨x, hx, hGx⟩; linarith [hc.energy_pos_of_ne hx.ne', hGx]
  · rfl

private lemma strictMonoOn_turningPoint_Ici {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G) :
    StrictMonoOn (turningPoint G) (Ici 0) := fun h₁ hh₁ h₂ hh₂ hlt ↦ by
  rcases eq_or_lt_of_le hh₁ with rfl | hh₁_pos
  · rw [turningPoint_zero hc]; exact turningPoint_pos hc hlt
  · exact strictMonoOn_turningPoint hc hh₁_pos (hh₁_pos.trans hlt) hlt

private lemma continuousOn_turningPoint_Ici {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G) :
    ContinuousOn (turningPoint G) (Ici 0) := by
  have hpos_cont : ContinuousOn (turningPoint G) (Ioi 0) :=
    ODE.strictMono_inv_continuousOn hc.strictMonoOn_energy
      (fun u hu ↦ (turningPoint_pos hc hu).le) (fun u hu ↦ energy_turningPoint hc hu)
      (convex_Ici 0)
  intro h hh; rcases eq_or_lt_of_le hh with rfl | hh_pos
  · rw [Metric.continuousWithinAt_iff, turningPoint_zero hc]; intro ε hε
    refine ⟨G (ε / 2), hc.energy_pos_of_ne (half_pos hε).ne', fun u hu hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu] at hdist
    have hnn : 0 ≤ turningPoint G u := by
      have h1 := (strictMonoOn_turningPoint_Ici hc).monotoneOn le_rfl hu hu
      rwa [turningPoint_zero hc] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [turningPoint_zero hc]; exact hε
    · have hlt_tp : turningPoint G u < ε / 2 := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · linarith [energy_turningPoint hc hu_pos, congrArg G heq]
        · have := hc.strictMonoOn_energy (half_pos hε).le (turningPoint_pos hc hu_pos).le hgt
          linarith [energy_turningPoint hc hu_pos]
      linarith
  · exact ((hpos_cont h hh_pos).continuousAt (Ioi_mem_nhds hh_pos)).continuousWithinAt

private lemma hasDerivAt_turningPoint {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G)
    {u : ℝ} (hu : 0 < u) : HasDerivAt (turningPoint G) (g (turningPoint G u))⁻¹ u := by
  have hcont : ContinuousAt (turningPoint G) u :=
    (continuousOn_turningPoint_Ici hc u hu.le).continuousAt (Ici_mem_nhds hu)
  have hleft : ∀ᶠ v in 𝓝 u, G (turningPoint G v) = v := by
    filter_upwards [Ioi_mem_nhds hu] with v hv; exact energy_turningPoint hc hv
  exact HasDerivAt.of_local_left_inverse hcont (hc.hasDerivAt_energy _)
    (hc.force_pos _ (turningPoint_pos hc hu)).ne' hleft

private lemma turningPoint_change_of_vars {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G)
    {u : ℝ} (hu : 0 < u) (ψ : ℝ → ℝ) :
    (IntervalIntegrable (fun v ↦ (ψ ∘ turningPoint G) v * (g (turningPoint G v))⁻¹) volume 0 u ↔
      IntervalIntegrable ψ volume 0 (turningPoint G u)) ∧
    (∫ v in (0 : ℝ)..u, (ψ ∘ turningPoint G) v * (g (turningPoint G v))⁻¹) =
      ∫ x in (0 : ℝ)..turningPoint G u, ψ x := by
  set φ := turningPoint G
  have hφ_cont : ContinuousOn φ (uIcc (0 : ℝ) u) := by
    rw [uIcc_of_le hu.le]; exact (continuousOn_turningPoint_Ici hc).mono Icc_subset_Ici_self
  have hφ_deriv : ∀ v ∈ Ioo (min 0 u) (max 0 u), HasDerivAt φ (g (φ v))⁻¹ v := by
    rw [min_eq_left hu.le, max_eq_right hu.le]; exact fun v hv ↦ hasDerivAt_turningPoint hc hv.1
  have hφ_nonneg : ∀ v ∈ Ioo (min 0 u) (max 0 u), 0 ≤ (g (φ v))⁻¹ := by
    rw [min_eq_left hu.le, max_eq_right hu.le]
    exact fun v hv ↦ inv_nonneg.mpr (hc.force_pos _ (turningPoint_pos hc hv.1)).le
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := ψ) hφ_cont hφ_deriv hφ_nonneg
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := ψ) hφ_cont hφ_deriv hφ_nonneg
  rw [show φ 0 = 0 from turningPoint_zero hc] at hiff hsub
  exact ⟨hiff, hsub⟩

private lemma intervalIntegrable_inv_sqrt_sub_mul_inv_force {g G : ℝ → ℝ}
    (hc : IsGlobalEvenCenter g G) {u : ℝ} (hu : 0 < u) :
    IntervalIntegrable (fun v ↦ (Real.sqrt (u - v))⁻¹ * (g (turningPoint G v))⁻¹) volume 0 u ∧
      (∫ x in (0 : ℝ)..turningPoint G u, (Real.sqrt (u - G x))⁻¹) =
        ∫ v in (0 : ℝ)..u, (Real.sqrt (u - v))⁻¹ * (g (turningPoint G v))⁻¹ := by
  set φ := turningPoint G
  obtain ⟨hiff, hsub⟩ := turningPoint_change_of_vars hc hu (fun x ↦ (Real.sqrt (u - G x))⁻¹)
  have ha := turningPoint_pos hc hu
  have hint_x := intervalIntegrable_inv_sqrt_energy_sub hc.hasDerivAt_energy ha
    (fun x hx ↦ by
      have := hc.strictMonoOn_energy hx.1 ha.le hx.2; linarith [energy_turningPoint hc hu])
    (energy_turningPoint hc hu) (hc.force_pos _ ha)
  have hcongr_ae : (fun v ↦ (Real.sqrt (u - G (φ v)))⁻¹ * (g (φ v))⁻¹) =ᵐ[
      volume.restrict (uIoc 0 u)] (fun v ↦ (Real.sqrt (u - v))⁻¹ * (g (φ v))⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [uIoc_of_le hu.le] at hv; rw [energy_turningPoint hc hv.1]
  refine ⟨(hiff.mpr hint_x).congr_ae hcongr_ae, ?_⟩
  rw [← hsub]
  exact intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hcongr_ae)

private lemma integral_inv_sqrt_sub_mul_inv_sqrt_sub {v E : ℝ} (hvE : v < E) :
    IntervalIntegrable (fun u ↦ (Real.sqrt (u - v))⁻¹ * (Real.sqrt (E - u))⁻¹) volume v E ∧
      (∫ u in v..E, (Real.sqrt (u - v))⁻¹ * (Real.sqrt (E - u))⁻¹) = Real.pi := by
  let f : ℝ → ℝ := fun θ ↦ v + (E - v) * Real.sin θ ^ 2
  let f' : ℝ → ℝ := fun θ ↦ 2 * (E - v) * Real.sin θ * Real.cos θ
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hf_cont : ContinuousOn f (uIcc (0 : ℝ) (Real.pi / 2)) := by dsimp [f]; fun_prop
  have hf_deriv : ∀ θ ∈ Ioo (min 0 (Real.pi / 2)) (max 0 (Real.pi / 2)),
      HasDerivAt f (f' θ) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
      simpa [mul_assoc] using (Real.hasDerivAt_sin θ).fun_pow 2
    exact ((h1.const_mul (E - v)).const_add v).congr_deriv (by dsimp [f']; ring)
  have hf_nonneg : ∀ θ ∈ Ioo (min 0 (Real.pi / 2)) (max 0 (Real.pi / 2)), 0 ≤ f' θ := by
    rw [min_eq_left hpi2, max_eq_right hpi2]; intro θ hθ
    have hsin := Real.sin_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans (by linarith [Real.pi_pos])⟩
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    dsimp only [f']; positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun u ↦ (Real.sqrt (u - v))⁻¹ * (Real.sqrt (E - u))⁻¹) hf_cont hf_deriv hf_nonneg
  have hf0 : f 0 = v := by simp [f]
  have hfpi : f (Real.pi / 2) = E := by simp [f]
  have hcongr : (fun θ ↦ ((fun u ↦ (Real.sqrt (u - v))⁻¹ * (Real.sqrt (E - u))⁻¹) ∘ f) θ *
      f' θ) =ᵐ[volume.restrict (uIoc 0 (Real.pi / 2))] (fun _ ↦ (2 : ℝ)) := by
    have hae : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ Real.pi / 2 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_mono Measure.restrict_le_self hae] with θ hθ hne
    rw [uIoc_of_le hpi2] at hθ
    have hθ_lt : θ < Real.pi / 2 := lt_of_le_of_ne hθ.2 hne
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, Real.pi_pos], hθ_lt.trans (by linarith [Real.pi_pos])⟩
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ_lt⟩
    have hEv_pos : 0 < E - v := sub_pos.mpr hvE
    have h1 : f θ - v = (Real.sqrt (E - v) * Real.sin θ) ^ 2 := by
      dsimp only [f]; rw [mul_pow, Real.sq_sqrt hEv_pos.le]; ring
    have h2 : E - f θ = (Real.sqrt (E - v) * Real.cos θ) ^ 2 := by
      have hsc : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      calc E - f θ = (E - v) * (1 - Real.sin θ ^ 2) := by dsimp only [f]; ring
        _ = (E - v) * Real.cos θ ^ 2 := by rw [hsc]
        _ = (Real.sqrt (E - v) * Real.cos θ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hEv_pos.le]
    dsimp only [Function.comp_apply]
    rw [h1, h2, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    dsimp only [f']; field_simp [(Real.sqrt_pos.mpr hEv_pos).ne', hsin_pos.ne', hcos_pos.ne']
    rw [Real.sq_sqrt hEv_pos.le]
  have hint_u : IntervalIntegrable
      (fun u ↦ (Real.sqrt (u - v))⁻¹ * (Real.sqrt (E - u))⁻¹) volume v E := by
    have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (g := fun u ↦ (Real.sqrt (u - v))⁻¹ * (Real.sqrt (E - u))⁻¹) hf_cont hf_deriv hf_nonneg
    rw [hf0, hfpi] at hiff
    exact hiff.mp ((intervalIntegrable_const (c := (2 : ℝ))).congr_ae hcongr.symm)
  refine ⟨hint_u, ?_⟩
  rw [hf0, hfpi] at hsub
  rw [← hsub, intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hcongr),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

private lemma measurable_turningPoint {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G) :
    Measurable (turningPoint G) := by
  classical
  have heq : turningPoint G = (Ici (0 : ℝ)).piecewise (turningPoint G) 0 := by
    ext h; by_cases hh : 0 ≤ h
    · simp [Set.piecewise_eq_of_mem, hh]
    · have hnot : h ∉ Ici (0 : ℝ) := hh
      rw [Set.piecewise_eq_of_notMem (Ici (0 : ℝ)) (turningPoint G) 0 hnot]
      dsimp only [Pi.zero_apply]; rw [turningPoint_def]; split_ifs with ex
      · exfalso; rcases ex with ⟨x, hx, hGx⟩; linarith [hc.energy_pos_of_ne hx.ne', hGx]
      · rfl
  rw [heq]
  exact (continuousOn_turningPoint_Ici hc).measurable_piecewise continuousOn_const measurableSet_Ici

private lemma integral_evenCenterPeriod_mul_inv_sqrt_sub {g G : ℝ → ℝ}
    (hc : IsGlobalEvenCenter g G) (hg_cont : Continuous g) {E : ℝ} (hE : 0 < E) :
    IntervalIntegrable (fun u ↦ evenCenterPeriod G u * (Real.sqrt (E - u))⁻¹) volume 0 E ∧
      (∫ u in (0 : ℝ)..E, evenCenterPeriod G u * (Real.sqrt (E - u))⁻¹) =
        2 * Real.sqrt 2 * Real.pi * turningPoint G E := by
  set φ := turningPoint G
  let q := Real.sqrt
  have hφ_meas : Measurable φ := measurable_turningPoint hc
  have hq_meas : Measurable q := Real.continuous_sqrt.measurable
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1} ∩ ({p : ℝ × ℝ | p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 < E})
  have hS_meas : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))
  let F : ℝ × ℝ → ENNReal :=
    S.indicator fun p ↦ ENNReal.ofReal ((g (φ p.1))⁻¹ * (q (p.2 - p.1))⁻¹ * (q (E - p.2))⁻¹)
  have hF_meas : Measurable F := Measurable.indicator (ENNReal.measurable_ofReal.comp
    ((((hg_cont.measurable.comp (hφ_meas.comp measurable_fst)).inv).mul
      ((hq_meas.comp (measurable_snd.sub measurable_fst)).inv)).mul
      ((hq_meas.comp (measurable_const.sub measurable_snd)).inv))) hS_meas
  have hswap := MeasureTheory.lintegral_lintegral_swap
    (μ := volume) (ν := volume) (f := fun v u ↦ F (v, u)) hF_meas.aemeasurable
  have hrhs_inner : ∀ v : ℝ, (∫⁻ u : ℝ, F (v, u)) =
      (Ioo (0 : ℝ) E).indicator (fun w ↦ ENNReal.ofReal ((g (φ w))⁻¹ * Real.pi)) v := by
    intro v; by_cases hv : v ∈ Ioo (0 : ℝ) E
    · simp only [hv, indicator_of_mem]
      have hcongr : (fun u : ℝ ↦ F (v, u)) = (Ioo v E).indicator (fun u ↦
          ENNReal.ofReal (g (φ v))⁻¹ * ENNReal.ofReal ((q (u - v))⁻¹ * (q (E - u))⁻¹)) := by
        ext u; by_cases hu : u ∈ Ioo v E
        · have hp : (v, u) ∈ S := ⟨hv.1, hu.1, hu.2⟩; simp only [F, hp, indicator_of_mem, hu]
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hc.force_pos _ (turningPoint_pos hc hv.1)).le),
            mul_assoc]
        · have hp : (v, u) ∉ S := fun h ↦ hu ⟨h.2.1, h.2.2⟩; simp [F, hp, hu]
      have hm_u : Measurable (fun u : ℝ ↦ ENNReal.ofReal ((q (u - v))⁻¹ * (q (E - u))⁻¹)) :=
        ENNReal.measurable_ofReal.comp (((hq_meas.comp (measurable_id.sub_const v)).inv).mul
          ((hq_meas.comp (measurable_const.sub measurable_id)).inv))
      rw [hcongr, lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hm_u]
      obtain ⟨hint_u, hint_eq⟩ := integral_inv_sqrt_sub_mul_inv_sqrt_sub hv.2
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_u.1.mono_set Ioo_subset_Ioc_self)
        (Eventually.of_forall fun _ ↦ by positivity),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv.2.le, hint_eq,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (hc.force_pos _ (turningPoint_pos hc hv.1)).le)]
    · rw [indicator_of_notMem hv]
      have hzero : (fun u : ℝ ↦ F (v, u)) = 0 := by
        ext u; have hp : (v, u) ∉ S := fun h ↦ hv ⟨h.1, h.2.1.trans h.2.2⟩; simp [F, hp]
      rw [hzero]; exact lintegral_zero
  have hrhs_eq : (∫⁻ v : ℝ, ∫⁻ u : ℝ, F (v, u)) = ENNReal.ofReal (Real.pi * φ E) := by
    simp_rw [hrhs_inner]; rw [lintegral_indicator measurableSet_Ioo]
    obtain ⟨hiff_φ, heval_φ⟩ := turningPoint_change_of_vars hc hE (fun _ : ℝ ↦ (1 : ℝ))
    simp only [Function.comp_apply, one_mul, intervalIntegral.integral_const, smul_eq_mul,
      mul_one] at hiff_φ heval_φ
    have hint_φ : IntervalIntegrable (fun v ↦ (g (φ v))⁻¹) volume 0 E :=
      hiff_φ.mpr intervalIntegrable_const
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 E)] (fun v ↦ (g (φ v))⁻¹ * Real.pi) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      exact mul_nonneg
        (inv_nonneg.mpr (hc.force_pos _ (turningPoint_pos hc hv.1)).le) Real.pi_pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hint_φ.mul_const Real.pi).1.mono_set Ioo_subset_Ioc_self) hnn,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hE.le,
      intervalIntegral.integral_mul_const, heval_φ, mul_comm]; simp [φ]
  let H : ℝ → ℝ := fun u ↦ evenCenterPeriod G u * (q (E - u))⁻¹
  have h2ne : 2 * Real.sqrt 2 ≠ 0 := by positivity
  have hlhs_inner : ∀ u : ℝ, (∫⁻ v : ℝ, F (v, u)) =
      (Ioo (0 : ℝ) E).indicator (fun w ↦ ENNReal.ofReal (H w / (2 * Real.sqrt 2))) u := by
    intro u; by_cases hu : u ∈ Ioo (0 : ℝ) E
    · simp only [hu, indicator_of_mem]
      have hcongr : (fun v : ℝ ↦ F (v, u)) = (Ioo 0 u).indicator (fun v ↦
          ENNReal.ofReal (q (E - u))⁻¹ * ENNReal.ofReal ((q (u - v))⁻¹ * (g (φ v))⁻¹)) := by
        ext v; by_cases hv : v ∈ Ioo 0 u
        · have hp : (v, u) ∈ S := ⟨hv.1, hv.2, hu.2⟩; simp only [F, hp, indicator_of_mem, hv]
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]; congr 1; ring
        · have hp : (v, u) ∉ S := fun h ↦ hv ⟨h.1, h.2.1⟩; simp [F, hp, hv]
      have hm_v : Measurable (fun v : ℝ ↦ ENNReal.ofReal ((q (u - v))⁻¹ * (g (φ v))⁻¹)) :=
        ENNReal.measurable_ofReal.comp
          (((hq_meas.comp (measurable_const.sub measurable_id)).inv).mul
            ((hg_cont.measurable.comp hφ_meas).inv))
      rw [hcongr, lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hm_v]
      obtain ⟨hint_v, hint_eq⟩ := intervalIntegrable_inv_sqrt_sub_mul_inv_force hc hu.1
      have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 u)] (fun v ↦ (q (u - v))⁻¹ * (g (φ v))⁻¹) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (inv_nonneg.mpr (hc.force_pos _ (turningPoint_pos hc hv.1)).le)
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_v.1.mono_set Ioo_subset_Ioc_self) hnn,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.1.le, ← hint_eq,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      congr 1; dsimp only [H, q]; rw [evenCenterPeriod_eq_two_sqrt_two_mul_integral hc hu.1]
      field_simp [h2ne]
    · rw [indicator_of_notMem hu]
      have hzero : (fun v : ℝ ↦ F (v, u)) = 0 := by
        ext v; have hp : (v, u) ∉ S := fun h ↦ hu ⟨h.1.trans h.2.1, h.2.2⟩; simp [F, hp]
      rw [hzero]; exact lintegral_zero
  have hH_nonneg_pt : ∀ u ∈ Ioo (0 : ℝ) E, 0 ≤ H u := fun u hu ↦ by
    dsimp only [H, q]; rw [evenCenterPeriod_eq_two_sqrt_two_mul_integral hc hu.1]
    exact mul_nonneg (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg
      (turningPoint_pos hc hu.1).le fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hlhs_fin : (∫⁻ u in Ioo (0 : ℝ) E, ENNReal.ofReal (H u)) =
      ENNReal.ofReal (2 * Real.sqrt 2 * Real.pi * φ E) := by
    have hdiv_fin : (∫⁻ u in Ioo (0 : ℝ) E, ENNReal.ofReal (H u / (2 * Real.sqrt 2))) =
        ENNReal.ofReal (Real.pi * φ E) := by
      rw [← lintegral_indicator measurableSet_Ioo, show (Ioo (0 : ℝ) E).indicator
        (fun u ↦ ENNReal.ofReal (H u / (2 * Real.sqrt 2))) =
        fun u ↦ ∫⁻ v : ℝ, F (v, u) from (funext hlhs_inner).symm]
      exact hswap.symm.trans hrhs_eq
    have hmul_congr : (fun u ↦ ENNReal.ofReal (H u)) =
        fun u ↦ ENNReal.ofReal (2 * Real.sqrt 2) * ENNReal.ofReal (H u / (2 * Real.sqrt 2)) := by
      ext u; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [h2ne]
    rw [hmul_congr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hdiv_fin,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hH_meas_on : AEStronglyMeasurable H (volume.restrict (Ioo 0 E)) := by
    refine ((hF_meas.comp measurable_swap).lintegral_prod_right' (ν := volume)).ennreal_toReal
      |>.const_mul (2 * Real.sqrt 2) |>.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    dsimp only [Function.comp_apply, Prod.swap_prod_mk]
    rw [hlhs_inner u, indicator_of_mem hu,
      ENNReal.toReal_ofReal (div_nonneg (hH_nonneg_pt u hu) (by positivity))]
    field_simp [h2ne]
  have hH_nn : 0 ≤ᵐ[volume.restrict (Ioo 0 E)] H := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact hH_nonneg_pt u hu
  have hH_int : IntegrableOn H (Ioo 0 E) volume :=
    ⟨hH_meas_on, (hasFiniteIntegral_iff_ofReal hH_nn).mpr (hlhs_fin ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hE.le).mpr hH_int, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hH_int hH_nn
  have hnn_lhs : 0 ≤ ∫ u in Ioo (0 : ℝ) E, H u :=
    setIntegral_nonneg_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hH_nn)
  have hnn_rhs : 0 ≤ 2 * Real.sqrt 2 * Real.pi * φ E :=
    mul_nonneg (by positivity) (turningPoint_pos hc hE).le
  rw [hlhs_fin, ENNReal.ofReal_eq_ofReal_iff hnn_lhs hnn_rhs] at hof
  rwa [intervalIntegral.integral_of_le hE.le, integral_Ioc_eq_integral_Ioo]

private lemma intervalIntegrable_and_integral_evenCenterPeriod_div_sqrt {g G : ℝ → ℝ}
    (hc : IsGlobalEvenCenter g G) (hg_cont : Continuous g) {E : ℝ} (hE : 0 < E) :
    IntervalIntegrable (fun s ↦ evenCenterPeriod G (E * s) / Real.sqrt (1 - s)) volume 0 1 ∧
      (∫ s in (0 : ℝ)..1, evenCenterPeriod G (E * s) / Real.sqrt (1 - s)) =
        (Real.sqrt E)⁻¹ * ∫ u in (0 : ℝ)..E, evenCenterPeriod G u * (Real.sqrt (E - u))⁻¹ := by
  obtain ⟨hint, _⟩ := integral_evenCenterPeriod_mul_inv_sqrt_sub hc hg_cont hE
  have hpt (s : ℝ) : (Real.sqrt E)⁻¹ * (((fun u ↦ evenCenterPeriod G u * (Real.sqrt (E - u))⁻¹) ∘
      (fun t : ℝ ↦ E * t)) s * E) = evenCenterPeriod G (E * s) / Real.sqrt (1 - s) := by
    dsimp only [Function.comp_apply]
    rw [show E - E * s = E * (1 - s) by ring, Real.sqrt_mul hE.le, mul_inv, div_eq_mul_inv]
    have h1 : (Real.sqrt E)⁻¹ * (evenCenterPeriod G (E * s) *
        ((Real.sqrt E)⁻¹ * (Real.sqrt (1 - s))⁻¹) * E) =
        evenCenterPeriod G (E * s) * (Real.sqrt (1 - s))⁻¹ * ((Real.sqrt E)⁻¹ ^ 2 * E) := by ring
    rw [h1, inv_pow, Real.sq_sqrt hE.le, inv_mul_cancel₀ hE.ne', mul_one]
  have hd : ∀ s ∈ Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivAt (fun t : ℝ ↦ E * t) E s :=
    fun s _ ↦ ((hasDerivAt_id s).const_mul E).congr_deriv (by ring)
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := fun u ↦ evenCenterPeriod G u * (Real.sqrt (E - u))⁻¹) (by fun_prop) hd (fun _ _ ↦ hE.le)
  have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun u ↦ evenCenterPeriod G u * (Real.sqrt (E - u))⁻¹) (by fun_prop) hd (fun _ _ ↦ hE.le)
  simp only [mul_zero, mul_one] at hiff hcomp
  refine ⟨((hiff.mpr hint).const_mul (Real.sqrt E)⁻¹).congr fun s _ ↦ hpt s, ?_⟩
  rw [← hcomp, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ ↦ (hpt s).symm

/-- Abel integral inversion identity for an even global-center potential `G`:
`x_E^2 / E = (1 / (8 * π^2)) * (∫ s in 0..1, T(E * s) / √(1 - s))^2` for all `E > 0`. -/
theorem turningPoint_sq_div_eq_abel_integral {g G : ℝ → ℝ}
    (hc : IsGlobalEvenCenter g G) (hg_cont : Continuous g) {E : ℝ} (hE : 0 < E) :
    (turningPoint G E) ^ 2 / E =
      (1 / (8 * Real.pi ^ 2)) *
        (∫ s in (0 : ℝ)..1, evenCenterPeriod G (E * s) / Real.sqrt (1 - s)) ^ 2 := by
  obtain ⟨_, hab⟩ := integral_evenCenterPeriod_mul_inv_sqrt_sub hc hg_cont hE
  obtain ⟨_, hsub⟩ := intervalIntegrable_and_integral_evenCenterPeriod_div_sqrt hc hg_cont hE
  rw [hsub, hab]
  have hsqE : (Real.sqrt E)⁻¹ ^ 2 = E⁻¹ := by rw [inv_pow, Real.sq_sqrt hE.le]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  calc (turningPoint G E) ^ 2 / E
        = (1 / (8 * Real.pi ^ 2)) *
            (E⁻¹ * ((2 ^ 2 * (Real.sqrt 2) ^ 2) * Real.pi ^ 2 * (turningPoint G E) ^ 2)) := by
          rw [hsq2]; field_simp [hE.ne', Real.pi_pos.ne']; ring
    _ = (1 / (8 * Real.pi ^ 2)) *
          ((Real.sqrt E)⁻¹ * (2 * Real.sqrt 2 * Real.pi * turningPoint G E)) ^ 2 := by
        rw [mul_pow, hsqE]; congr 1; ring

/-- Opial's monotonicity theorem (`\label{OLEMA}`, Opial's Theorem 6): if the period function
`T(h)` of a global even-center system is monotone (increasing or decreasing) on `(0, ∞)`, then
`x ↦ G(x) / x^2` is monotone on `(0, ∞)`. -/
theorem opial_monotone_potential_div_sq {g G : ℝ → ℝ}
    (hc : IsGlobalEvenCenter g G) (hg_cont : Continuous g)
    (hmono : MonotoneOn (evenCenterPeriod G) (Ioi 0) ∨ AntitoneOn (evenCenterPeriod G) (Ioi 0)) :
    MonotoneOn (fun x : ℝ ↦ G x / x ^ 2) (Ioi 0) ∨
      AntitoneOn (fun x : ℝ ↦ G x / x ^ 2) (Ioi 0) := by
  let I : ℝ → ℝ := fun E ↦ ∫ s in (0 : ℝ)..1, evenCenterPeriod G (E * s) / Real.sqrt (1 - s)
  have hI_pos (E : ℝ) (hE : 0 < E) : 0 < I E := by
    have hab := turningPoint_sq_div_eq_abel_integral hc hg_cont hE
    have hlhs_pos : 0 < (turningPoint G E) ^ 2 / E :=
      div_pos (sq_pos_of_pos (turningPoint_pos hc hE)) hE
    rw [hab] at hlhs_pos
    have hsq_pos : 0 < (I E) ^ 2 := pos_of_mul_pos_right hlhs_pos (by positivity)
    have hnonneg : 0 ≤ I E := by
      have hIE : I E = ∫ s in Ioo (0 : ℝ) 1, evenCenterPeriod G (E * s) / Real.sqrt (1 - s) := by
        dsimp only [I]
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      rw [hIE]; refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
      rw [evenCenterPeriod_eq_two_sqrt_two_mul_integral hc (mul_pos hE hs.1)]
      exact div_nonneg (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg
        (turningPoint_pos hc (mul_pos hE hs.1)).le fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)))
        (Real.sqrt_nonneg _)
    nlinarith
  have hrel (x : ℝ) (hx : 0 < x) : G x / x ^ 2 = (8 * Real.pi ^ 2) / (I (G x)) ^ 2 := by
    have hGx : 0 < G x := hc.energy_pos_of_ne hx.ne'
    have hab := turningPoint_sq_div_eq_abel_integral hc hg_cont hGx
    rw [turningPoint_eq_of_eq hc hx] at hab
    have hIx_ne : I (G x) ≠ 0 := (hI_pos (G x) hGx).ne'
    have h1 : (x ^ 2 / G x) * (8 * Real.pi ^ 2) = (I (G x)) ^ 2 := by
      dsimp only [I]; rw [hab]; field_simp [Real.pi_pos.ne']
    field_simp [hx.ne', hIx_ne, hGx.ne'] at h1 ⊢; linarith
  have hI_mono {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
      (hT : ∀ s ∈ Ioo (0 : ℝ) 1, evenCenterPeriod G (E₁ * s) ≤ evenCenterPeriod G (E₂ * s)) :
      I E₁ ≤ I E₂ := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_and_integral_evenCenterPeriod_div_sqrt hc hg_cont hE₁).1
      (intervalIntegrable_and_integral_evenCenterPeriod_div_sqrt hc hg_cont hE₂).1 fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · simp
      · exact div_le_div_of_nonneg_right (hT s ⟨hs_pos, hs_lt⟩) (Real.sqrt_nonneg _)
  have hanti_step {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hIle : I (G x₁) ≤ I (G x₂)) :
      G x₂ / x₂ ^ 2 ≤ G x₁ / x₁ ^ 2 := by
    have hG1 := hc.energy_pos_of_ne hx₁.ne'; have hG2 := hc.energy_pos_of_ne hx₂.ne'
    rw [hrel x₁ hx₁, hrel x₂ hx₂]
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (hI_pos (G x₁) hG1))
      (sq_le_sq.mpr (by
        rw [abs_of_pos (hI_pos (G x₁) hG1), abs_of_pos (hI_pos (G x₂) hG2)]; exact hIle))
  rcases hmono with hinc | hdec
  · right; intro x₁ hx₁ x₂ hx₂ hle
    have hG1 := hc.energy_pos_of_ne hx₁.ne'; have hG2 := hc.energy_pos_of_ne hx₂.ne'
    exact hanti_step hx₁ hx₂ (hI_mono hG1 hG2 fun s hs ↦
      hinc (mul_pos hG1 hs.1) (mul_pos hG2 hs.1)
        (mul_le_mul_of_nonneg_right (hc.strictMonoOn_energy.monotoneOn hx₁.le hx₂.le hle) hs.1.le))
  · left; intro x₁ hx₁ x₂ hx₂ hle
    have hG1 := hc.energy_pos_of_ne hx₁.ne'; have hG2 := hc.energy_pos_of_ne hx₂.ne'
    exact hanti_step hx₂ hx₁ (hI_mono hG2 hG1 fun s hs ↦
      hdec (mul_pos hG1 hs.1) (mul_pos hG2 hs.1)
        (mul_le_mul_of_nonneg_right (hc.strictMonoOn_energy.monotoneOn hx₁.le hx₂.le hle) hs.1.le))

end Papers.arxiv_2210_10245

