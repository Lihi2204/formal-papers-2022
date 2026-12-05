module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Cook, Suzanne Lenhart, William
   Hager, Guoxun Chen, "Optimally Controlling Nutrition and Propulsion Force in a Long Distance
   Running Race", arXiv:2208.10927, https://arxiv.org/abs/2208.10927. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10927.Model

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Physical Bounds, Positivity, Monotonicity, and Energy Conservation

Closed-form constant-force trajectories, nonnegativity, strict positivity under positive impulse,
order monotonicity in force and nutrition intake, uniform upper bounds, total metabolic energy
conservation, and zero-force feasibility estimates for the four-compartment runner ODE system from
Cook, Lenhart, Hager, and Chen (`arXiv:2208.10927`).

## Main declarations

* `runnerVelocity_const`, `runnerVelocity_const_zero_init`.
* `runnerVelocity_nonneg`, `runnerNutrition_nonneg`, `runnerVelocity_pos_of_integral_pos`.
* `runnerVelocity_mono_ae`, `runnerVelocity_le_of_ae_le`, `runnerNutrition_mono_ae`,
  `runnerNutrition_le_of_ae_le`, `runnerNutrition_le_add_mul_of_ae_le`,
  `runnerGlycogenEnergy_mono_source`.
* `runnerTotalEnergy_eq`, `integral_nutritionUptake_le_add_integral_source`,
  `runnerFatEnergy_pos_of_glycogen_nonneg`, `runnerGlycogenEnergy_nonneg_of_zero_force`,
  `runnerFatEnergy_nonneg_of_zero_force`.

## Source correspondence

* `SIAPRunningCookResubmit7_7.tex` (`arXiv:2208.10927`):
  * Section 3 (`\label{myV}`–`\label{myN}`): `runnerTotalEnergy_eq`,
    `integral_nutritionUptake_le_add_integral_source`.
  * Section 4.1–4.3: `runnerVelocity_nonneg`, `runnerNutrition_nonneg`,
    `runnerVelocity_pos_of_integral_pos`, `runnerVelocity_le_of_ae_le`,
    `runnerNutrition_le_add_mul_of_ae_le`, `runnerFatEnergy_pos_of_glycogen_nonneg`,
    `runnerGlycogenEnergy_nonneg_of_zero_force`, `runnerFatEnergy_nonneg_of_zero_force`.
-/

@[expose] public section

namespace Papers.arxiv_2208_10927

open Filter Function MeasureTheory Set
open scoped Topology

section BoundsAndPositivity

private lemma intervalIntegrable_of_integrableOn_Icc_zero {g : ℝ → ℝ} {T t : ℝ}
    (hg : IntegrableOn g (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable g volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hg.mono_set (Icc_subset_Icc_right ht.2))

private lemma integrableOn_fatDrain (a : ℝ) {T : ℝ} {glyc f V : ℝ → ℝ}
    (hglyc : Continuous glyc) (hf : IntegrableOn f (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T)) :
    IntegrableOn (fun r ↦ a * f r * V r * (1 - glyc (V r))) (Icc 0 T) := by
  have hcont : ContinuousOn (fun r ↦ V r * (1 - glyc (V r))) (Icc 0 T) :=
    hV.mul ((continuousOn_const (c := (1 : ℝ))).sub (hglyc.comp_continuousOn hV))
  exact (IntegrableOn.mul_continuousOn (hf.const_mul a) hcont isCompact_Icc).congr_fun
    (fun _ _ ↦ by ring) measurableSet_Icc

/-- Closed-form velocity trajectory under constant propulsive force `f(r) = f₀` for `τ ≠ 0`. -/
theorem runnerVelocity_const {τ : ℝ} (hτ : τ ≠ 0) (V₀ f₀ t : ℝ) :
    runnerVelocity τ V₀ (fun _ ↦ f₀) t =
      V₀ * Real.exp (-t / τ) + f₀ * τ * (1 - Real.exp (-t / τ)) := by
  have hd : ∀ r ∈ uIcc 0 t,
      HasDerivAt (fun u ↦ τ * Real.exp (u / τ) * f₀) (Real.exp (r / τ) * f₀) r := by
    intro r _
    have h1 : HasDerivAt (fun u ↦ Real.exp (u / τ)) (Real.exp (r / τ) * (1 / τ)) r := by
      simpa only [one_div] using ((hasDerivAt_id' r).div_const τ).exp
    exact ((h1.const_mul τ).mul_const f₀).congr_deriv (by field_simp [hτ])
  have hint : IntervalIntegrable (fun r ↦ Real.exp (r / τ) * f₀) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_id.div_const τ)).mul continuous_const).intervalIntegrable
      0 t
  rw [runnerVelocity_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [zero_div, Real.exp_zero, mul_one]
  have hexp : Real.exp (-t / τ) * Real.exp (t / τ) = 1 := by
    rw [← Real.exp_add, show -t / τ + t / τ = 0 by ring, Real.exp_zero]
  calc Real.exp (-t / τ) * (V₀ + (τ * Real.exp (t / τ) * f₀ - τ * f₀))
    _ = V₀ * Real.exp (-t / τ) +
          f₀ * τ * (Real.exp (-t / τ) * Real.exp (t / τ) - Real.exp (-t / τ)) := by ring
    _ = V₀ * Real.exp (-t / τ) + f₀ * τ * (1 - Real.exp (-t / τ)) := by rw [hexp]

/-- Closed-form velocity trajectory starting from rest (`V₀ = 0`) under constant propulsive force
`f(r) = f₀` for `τ ≠ 0`. -/
theorem runnerVelocity_const_zero_init {τ : ℝ} (hτ : τ ≠ 0) (f₀ t : ℝ) :
    runnerVelocity τ 0 (fun _ ↦ f₀) t = f₀ * τ * (1 - Real.exp (-t / τ)) := by
  rw [runnerVelocity_const hτ, zero_mul, zero_add]

/-- Nonnegativity of `runnerVelocity` on `[0, T]` whenever `0 ≤ V₀` and `0 ≤ f` a.e. on
`[0, T]`. -/
theorem runnerVelocity_nonneg {τ V₀ T : ℝ} {f : ℝ → ℝ}
    (hV₀ : 0 ≤ V₀) (hf₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ f r) :
    ∀ t ∈ Icc 0 T, 0 ≤ runnerVelocity τ V₀ f t := by
  intro t ht; rw [runnerVelocity_apply]
  refine mul_nonneg (Real.exp_nonneg _) (add_nonneg hV₀ ?_)
  refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf₀] with r hr hrt
  exact mul_nonneg (Real.exp_nonneg _) (hr ⟨hrt.1, hrt.2.trans ht.2⟩)

/-- Nonnegativity of `runnerNutrition` on `[0, T]` whenever `0 ≤ N₀` and `0 ≤ s` a.e. on
`[0, T]`. -/
theorem runnerNutrition_nonneg {d c₄ N₀ T : ℝ} {s : ℝ → ℝ}
    (hN₀ : 0 ≤ N₀) (hs₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ s r) :
    ∀ t ∈ Icc 0 T, 0 ≤ runnerNutrition d c₄ N₀ s t := by
  intro t ht; rw [runnerNutrition_apply]
  refine mul_nonneg (Real.exp_nonneg _) (add_nonneg hN₀ ?_)
  refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hs₀] with r hr hrt
  exact mul_nonneg (Real.exp_nonneg _) (hr ⟨hrt.1, hrt.2.trans ht.2⟩)

/-- Strict positivity of `runnerVelocity` on `[t₀, T]` as soon as a nonnegative integrable
propulsive force `f` has positive impulse `0 < ∫ r in 0..t₀, f r` for some `t₀ ∈ [0, T]` with
`0 < τ` and `0 ≤ V₀`. -/
theorem runnerVelocity_pos_of_integral_pos {τ V₀ t₀ T : ℝ} {f : ℝ → ℝ}
    (hτ : 0 < τ) (hV₀ : 0 ≤ V₀) (hf : IntegrableOn f (Icc 0 T))
    (hf₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ f r)
    (ht₀ : t₀ ∈ Icc 0 T) (hpos : 0 < ∫ r in (0 : ℝ)..t₀, f r) :
    ∀ t ∈ Icc t₀ T, 0 < runnerVelocity τ V₀ f t := by
  have hexp_f_int : IntegrableOn (fun r ↦ Real.exp (r / τ) * f r) (Icc 0 T) :=
    (hf.mul_continuousOn
      (Real.continuous_exp.comp (continuous_id.div_const τ)).continuousOn isCompact_Icc).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  have hi_0_t₀ := intervalIntegrable_of_integrableOn_Icc_zero hexp_f_int ht₀
  have hle_t₀ : (∫ r in (0 : ℝ)..t₀, f r) ≤ ∫ r in (0 : ℝ)..t₀, Real.exp (r / τ) * f r := by
    refine intervalIntegral.integral_mono_ae_restrict ht₀.1
      (intervalIntegrable_of_integrableOn_Icc_zero hf ht₀) hi_0_t₀ ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf₀] with r hr hrt
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Real.one_le_exp (div_nonneg hrt.1 hτ.le)) (hr ⟨hrt.1, hrt.2.trans ht₀.2⟩)
  intro t ht
  have hi_t₀_t : IntervalIntegrable (fun r ↦ Real.exp (r / τ) * f r) volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hexp_f_int.mono_set (Icc_subset_Icc ht₀.1 ht.2))
  have hnonneg_tail : 0 ≤ ∫ r in t₀..t, Real.exp (r / τ) * f r := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf₀] with r hr hrt
    exact mul_nonneg (Real.exp_nonneg _) (hr ⟨ht₀.1.trans hrt.1, hrt.2.trans ht.2⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_0_t₀ hi_t₀_t
  rw [runnerVelocity_apply]
  exact mul_pos (Real.exp_pos _) (by linarith)

private lemma exp_integral_mono_ae {μ x₀ T : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntegrableOn g₁ (Icc 0 T)) (hg₂ : IntegrableOn g₂ (Icc 0 T))
    (hle : ∀ᵐ r ∂volume.restrict (Icc 0 T), g₁ r ≤ g₂ r) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Real.exp (-μ * t) * (x₀ + ∫ r in (0 : ℝ)..t, Real.exp (μ * r) * g₁ r) ≤
      Real.exp (-μ * t) * (x₀ + ∫ r in (0 : ℝ)..t, Real.exp (μ * r) * g₂ r) := by
  have hexp_int {g : ℝ → ℝ} (hg : IntegrableOn g (Icc 0 T)) :
      IntegrableOn (fun r ↦ Real.exp (μ * r) * g r) (Icc 0 T) := by
    have hcont : ContinuousOn (fun r ↦ Real.exp (μ * r)) (Icc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact (IntegrableOn.mul_continuousOn hg hcont isCompact_Icc).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ x₀) (Real.exp_nonneg _)
  refine intervalIntegral.integral_mono_ae_restrict ht.1
    (intervalIntegrable_of_integrableOn_Icc_zero (hexp_int hg₁) ht)
    (intervalIntegrable_of_integrableOn_Icc_zero (hexp_int hg₂) ht) ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hle] with r hr hrt
  exact mul_le_mul_of_nonneg_left (hr ⟨hrt.1, hrt.2.trans ht.2⟩) (Real.exp_nonneg _)

/-- Order monotonicity of `runnerVelocity` on `[0, T]` with respect to `f₁ ≤ᵐ f₂`. -/
theorem runnerVelocity_mono_ae {τ V₀ T : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntegrableOn f₁ (Icc 0 T)) (hf₂ : IntegrableOn f₂ (Icc 0 T))
    (hle : ∀ᵐ r ∂volume.restrict (Icc 0 T), f₁ r ≤ f₂ r) :
    ∀ t ∈ Icc 0 T, runnerVelocity τ V₀ f₁ t ≤ runnerVelocity τ V₀ f₂ t := fun t ht ↦ by
  have h := exp_integral_mono_ae (μ := 1 / τ) (x₀ := V₀) hf₁ hf₂ hle ht
  have he1 : -(1 / τ) * t = -t / τ := by ring
  have he2 : ∀ f : ℝ → ℝ, (fun r ↦ Real.exp ((1 / τ) * r) * f r) =
      fun r ↦ Real.exp (r / τ) * f r := fun f ↦ by ext r; rw [show (1 / τ) * r = r / τ by ring]
  rwa [runnerVelocity_apply, runnerVelocity_apply, ← he1, ← he2 f₁, ← he2 f₂]

/-- Uniform upper bound `runnerVelocity τ V₀ f t ≤ V₀ + f_max * τ` on `[0, T]` for `0 < τ`,
`0 ≤ V₀`, `0 ≤ f_max`, and `f ≤ᵐ f_max` on `[0, T]`. -/
theorem runnerVelocity_le_of_ae_le {τ V₀ f_max T : ℝ} {f : ℝ → ℝ}
    (hτ : 0 < τ) (hV₀ : 0 ≤ V₀) (hf_max : 0 ≤ f_max)
    (hf : IntegrableOn f (Icc 0 T))
    (hle : ∀ᵐ r ∂volume.restrict (Icc 0 T), f r ≤ f_max) :
    ∀ t ∈ Icc 0 T, runnerVelocity τ V₀ f t ≤ V₀ + f_max * τ := by
  intro t ht
  have hmono :=
    runnerVelocity_mono_ae (τ := τ) (V₀ := V₀) hf
      ((continuousOn_const (c := f_max)).integrableOn_Icc) hle t ht
  rw [runnerVelocity_const hτ.ne'] at hmono
  have hexp_le : Real.exp (-t / τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1) hτ.le)
  have h1 : V₀ * Real.exp (-t / τ) ≤ V₀ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_le hV₀
  have hsub : 1 - Real.exp (-t / τ) ≤ 1 := by linarith [Real.exp_pos (-t / τ)]
  have h2 : f_max * τ * (1 - Real.exp (-t / τ)) ≤ f_max * τ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsub (mul_nonneg hf_max hτ.le)
  linarith

/-- Order monotonicity of `runnerNutrition` on `[0, T]` with respect to `s₁ ≤ᵐ s₂`. -/
theorem runnerNutrition_mono_ae {d c₄ N₀ T : ℝ} {s₁ s₂ : ℝ → ℝ}
    (hs₁ : IntegrableOn s₁ (Icc 0 T)) (hs₂ : IntegrableOn s₂ (Icc 0 T))
    (hle : ∀ᵐ r ∂volume.restrict (Icc 0 T), s₁ r ≤ s₂ r) :
    ∀ t ∈ Icc 0 T, runnerNutrition d c₄ N₀ s₁ t ≤ runnerNutrition d c₄ N₀ s₂ t :=
  fun _ ht ↦ exp_integral_mono_ae (μ := d + c₄) (x₀ := N₀) hs₁ hs₂ hle ht

private lemma exp_mul_integral_exp_const (μ s_max t : ℝ) :
    Real.exp (-μ * t) * (∫ r in (0 : ℝ)..t, Real.exp (μ * r) * s_max) =
      ∫ r in (0 : ℝ)..t, Real.exp (μ * (r - t)) * s_max := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with r _; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma runnerNutrition_le_exp_bound {d c₄ N₀ s_max T M : ℝ} {s : ℝ → ℝ}
    (hN₀ : 0 ≤ N₀) (hs_max : 0 ≤ s_max) (hs : IntegrableOn s (Icc 0 T))
    (hle : ∀ᵐ r ∂volume.restrict (Icc 0 T), s r ≤ s_max)
    (hbnd : ∀ u ∈ Icc (-T) 0, (d + c₄) * u ≤ M) :
    ∀ t ∈ Icc 0 T, runnerNutrition d c₄ N₀ s t ≤ (N₀ + T * s_max) * Real.exp M := by
  intro t ht
  have hmono := runnerNutrition_mono_ae (d := d) (c₄ := c₄) (N₀ := N₀)
    hs ((continuousOn_const (c := s_max)).integrableOn_Icc) hle t ht
  rw [runnerNutrition_apply (s := fun _ ↦ s_max), left_distrib,
    exp_mul_integral_exp_const] at hmono
  have h1 : Real.exp (-(d + c₄) * t) * N₀ ≤ N₀ * Real.exp M := by
    have he : Real.exp (-(d + c₄) * t) ≤ Real.exp M := Real.exp_le_exp.mpr
      (by simpa only [neg_mul, mul_neg] using hbnd (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right he hN₀
  have hpt : ∀ r ∈ Icc 0 t, Real.exp ((d + c₄) * (r - t)) * s_max ≤ s_max * Real.exp M :=
    fun r hr ↦ by
      have he := Real.exp_le_exp.mpr (hbnd (r - t) ⟨by linarith [hr.1, ht.2], by linarith [hr.2]⟩)
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right he hs_max
  have hi1 : IntervalIntegrable (fun r ↦ Real.exp ((d + c₄) * (r - t)) * s_max) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).mul continuous_const).intervalIntegrable 0 t
  have h_int := intervalIntegral.integral_mono_on ht.1 hi1 intervalIntegrable_const hpt
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_int
  have htT := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hs_max (Real.exp_nonneg M))
  linarith

/-- Uniform upper bound on `runnerNutrition` on `[0, T]` valid for arbitrary clearance parameters
`d, c₄ : ℝ` when `0 ≤ N₀`, `0 ≤ s_max`, and `s ≤ᵐ s_max`. -/
theorem runnerNutrition_le_of_ae_le {d c₄ N₀ s_max T : ℝ} {s : ℝ → ℝ}
    (hN₀ : 0 ≤ N₀) (hs_max : 0 ≤ s_max) (hs : IntegrableOn s (Icc 0 T))
    (hle : ∀ᵐ r ∂volume.restrict (Icc 0 T), s r ≤ s_max) :
    ∀ t ∈ Icc 0 T,
      runnerNutrition d c₄ N₀ s t ≤ (N₀ + T * s_max) * Real.exp (|d + c₄| * T) := by
  intro t ht
  exact runnerNutrition_le_exp_bound hN₀ hs_max hs hle (fun u hu ↦ by
    calc (d + c₄) * u ≤ |(d + c₄) * u| := le_abs_self _
      _ = |d + c₄| * (-u) := by rw [abs_mul, abs_of_nonpos hu.2]
      _ ≤ |d + c₄| * T := mul_le_mul_of_nonneg_left (by linarith [hu.1]) (abs_nonneg _)) t ht

/-- Sharp non-amplifying upper bound `runnerNutrition d c₄ N₀ s t ≤ N₀ + T * s_max` on `[0, T]`
when the total clearance rate satisfies `0 ≤ d + c₄`. -/
theorem runnerNutrition_le_add_mul_of_ae_le {d c₄ N₀ s_max T : ℝ} {s : ℝ → ℝ}
    (hdc : 0 ≤ d + c₄) (hN₀ : 0 ≤ N₀) (hs_max : 0 ≤ s_max)
    (hs : IntegrableOn s (Icc 0 T))
    (hle : ∀ᵐ r ∂volume.restrict (Icc 0 T), s r ≤ s_max) :
    ∀ t ∈ Icc 0 T, runnerNutrition d c₄ N₀ s t ≤ N₀ + T * s_max := by
  intro t ht
  simpa only [Real.exp_zero, mul_one] using runnerNutrition_le_exp_bound hN₀ hs_max hs hle
    (fun u hu ↦ mul_nonpos_of_nonneg_of_nonpos hdc hu.2) t ht

/-- Monotonicity of `runnerGlycogenEnergy` on `[0, T]` with respect to nutrition intake `s₁ ≤ᵐ s₂`
when `0 ≤ c₃` and `0 ≤ c₄`. -/
theorem runnerGlycogenEnergy_mono_source {τ a c₃ c₄ d V₀ E_G0 N₀ T : ℝ}
    {glyc s₁ s₂ f : ℝ → ℝ}
    (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hs₁ : IntegrableOn s₁ (Icc 0 T)) (hs₂ : IntegrableOn s₂ (Icc 0 T))
    (hle : ∀ᵐ r ∂volume.restrict (Icc 0 T), s₁ r ≤ s₂ r) :
    ∀ t ∈ Icc 0 T,
      runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s₁ f t ≤
        runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s₂ f t := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  set W : ℝ → ℝ :=
    fun r ↦ a * f r * runnerVelocity τ V₀ f r * glyc (runnerVelocity τ V₀ f r)
  have hN1_int : IntervalIntegrable
      (fun r ↦ c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s₁ r)) volume 0 t :=
    intervalIntegrable_of_integrableOn_Icc_zero
      (((continuousOn_const (c := c₃)).mul ((continuousOn_const (c := c₄)).mul
        (continuousOn_runnerNutrition hT hs₁))).integrableOn_Icc) ht
  have hN2_int : IntervalIntegrable
      (fun r ↦ c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s₂ r)) volume 0 t :=
    intervalIntegrable_of_integrableOn_Icc_zero
      (((continuousOn_const (c := c₃)).mul ((continuousOn_const (c := c₄)).mul
        (continuousOn_runnerNutrition hT hs₂))).integrableOn_Icc) ht
  rw [runnerGlycogenEnergy_apply, runnerGlycogenEnergy_apply]
  by_cases hW : IntervalIntegrable W volume 0 t
  · refine add_le_add_right
      (intervalIntegral.integral_mono_on ht.1 (hN1_int.sub hW) (hN2_int.sub hW) fun r hr ↦ ?_) E_G0
    have hN_le := runnerNutrition_mono_ae (d := d) (c₄ := c₄) (N₀ := N₀) hs₁ hs₂ hle
      r ⟨hr.1, hr.2.trans ht.2⟩
    exact sub_le_sub_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_le hc₄) hc₃) (W r)
  · have hnot1 : ¬IntervalIntegrable
        (fun r ↦ c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s₁ r) - W r) volume 0 t :=
      fun hsub ↦ hW ((hN1_int.sub hsub).congr fun _ _ ↦ by ring)
    have hnot2 : ¬IntervalIntegrable
        (fun r ↦ c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s₂ r) - W r) volume 0 t :=
      fun hsub ↦ hW ((hN2_int.sub hsub).congr fun _ _ ↦ by ring)
    rw [intervalIntegral.integral_undef hnot1, intervalIntegral.integral_undef hnot2]

/-- Total metabolic energy balance on `[0, T]`: in `E(t) = E_F(t) + E_G(t)`, the fuel-allocation
curve `glyc` cancels identically so total work expenditure equals `∫ a * f(r) * V(r) dr`. -/
theorem runnerTotalEnergy_eq {τ a c₃ c₄ d V₀ E_F0 E_G0 N₀ T : ℝ} {glyc s f : ℝ → ℝ}
    (hτ : 0 < τ) (hglyc : Continuous glyc)
    (hs : IntegrableOn s (Icc 0 T)) (hf : IntegrableOn f (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
      runnerTotalEnergy
          (runnerFatEnergy τ a V₀ E_F0 glyc f)
          (runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s f) t =
        E_F0 + E_G0 + ∫ r in (0 : ℝ)..t,
          (c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r) -
            a * f r * runnerVelocity τ V₀ f r) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hV := continuousOn_runnerVelocity (V₀ := V₀) hT hτ hf
  have hN := continuousOn_runnerNutrition (d := d) (c₄ := c₄) (N₀ := N₀) hT hs
  have hi_F := intervalIntegrable_of_integrableOn_Icc_zero (integrableOn_fatDrain a hglyc hf hV) ht
  have hi_G := intervalIntegrable_of_integrableOn_Icc_zero
    (integrableOn_glycogenDrift a c₃ c₄ hglyc hf hV hN) ht
  rw [runnerTotalEnergy_apply, runnerFatEnergy_apply, runnerGlycogenEnergy_apply]
  have hcomb : (∫ r in (0 : ℝ)..t,
        (c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r) -
          a * f r * runnerVelocity τ V₀ f r * glyc (runnerVelocity τ V₀ f r))) -
      (∫ r in (0 : ℝ)..t,
        a * f r * runnerVelocity τ V₀ f r * (1 - glyc (runnerVelocity τ V₀ f r))) =
      ∫ r in (0 : ℝ)..t,
        (c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r) -
          a * f r * runnerVelocity τ V₀ f r) := by
    rw [← intervalIntegral.integral_sub hi_G hi_F]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with r _; ring
  linarith

/-- Conservation upper bound on cumulative muscle-glycogen uptake over `[0, T]`: when `0 ≤ d`,
`0 ≤ N₀`, and `0 ≤ᵐ s`, total uptake `∫ r in 0..T, j(N(r))` never exceeds
`N₀ + ∫ r in 0..T, s(r)`. -/
theorem integral_nutritionUptake_le_add_integral_source
    {d c₄ N₀ T : ℝ} {s : ℝ → ℝ} (hT : 0 ≤ T) (hd : 0 ≤ d) (hN₀ : 0 ≤ N₀)
    (hs : IntegrableOn s (Icc 0 T)) (hs₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ s r) :
    (∫ r in (0 : ℝ)..T, nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r)) ≤
      N₀ + ∫ r in (0 : ℝ)..T, s r := by
  set N := runnerNutrition d c₄ N₀ s
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hN_cont : ContinuousOn N (Icc 0 T) := continuousOn_runnerNutrition hT hs
  have hN_nn := runnerNutrition_nonneg (d := d) (c₄ := c₄) hN₀ hs₀
  have hi_s := intervalIntegrable_of_integrableOn_Icc_zero hs hT_mem
  have hi_dN : IntervalIntegrable (fun r ↦ d * N r) volume 0 T :=
    intervalIntegrable_of_integrableOn_Icc_zero
      ((continuousOn_const (c := d)).mul hN_cont).integrableOn_Icc hT_mem
  have hi_jN : IntervalIntegrable (fun r ↦ nutritionUptake c₄ (N r)) volume 0 T :=
    intervalIntegrable_of_integrableOn_Icc_zero
      ((continuousOn_const (c := c₄)).mul hN_cont).integrableOn_Icc hT_mem
  have hN_eq :=
    runnerNutrition_eq_add_intervalIntegral (d := d) (c₄ := c₄) (N₀ := N₀) hT hs T hT_mem
  rw [intervalIntegral.integral_sub (hi_s.sub hi_dN) hi_jN,
    intervalIntegral.integral_sub hi_s hi_dN] at hN_eq
  linarith [hN_nn T hT_mem,
    intervalIntegral.integral_nonneg (μ := volume) hT fun r hr ↦ mul_nonneg hd (hN_nn r hr)]

/-- Strict positivity of fat energy `runnerFatEnergy` throughout `[0, T]` whenever glycogen stays
nonnegative on `[0, T]`, `glyc(v) ∈ [g_min, 1]` for `v ≥ 0` with `0 < g_min ≤ 1`, and the initial
fat reserve exceeds `((1 - g_min) / g_min)` times initial glycogen plus cumulative uptake. -/
theorem runnerFatEnergy_pos_of_glycogen_nonneg
    {τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ g_min T : ℝ} {glyc s f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (ha : 0 ≤ a) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hg_pos : 0 < g_min) (hg_le : g_min ≤ 1) (hglyc : Continuous glyc)
    (hglyc_bdd : ∀ v, 0 ≤ v → g_min ≤ glyc v ∧ glyc v ≤ 1) (hV₀ : 0 ≤ V₀) (hN₀ : 0 ≤ N₀)
    (hs : IntegrableOn s (Icc 0 T)) (hf : IntegrableOn f (Icc 0 T))
    (hs₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ s r)
    (hf₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ f r)
    (hEG : ∀ t ∈ Icc 0 T, 0 ≤ runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s f t)
    (hEF0 : ((1 - g_min) / g_min) *
        (E_G0 + ∫ r in (0 : ℝ)..T, c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r)) <
      E_F0) :
    ∀ t ∈ Icc 0 T, 0 < runnerFatEnergy τ a V₀ E_F0 glyc f t := by
  set V := runnerVelocity τ V₀ f
  set N := runnerNutrition d c₄ N₀ s
  have hV_cont : ContinuousOn V (Icc 0 T) := continuousOn_runnerVelocity hT hτ hf
  have hN_cont : ContinuousOn N (Icc 0 T) := continuousOn_runnerNutrition hT hs
  have hV_nn := runnerVelocity_nonneg (τ := τ) hV₀ hf₀
  have hN_nn := runnerNutrition_nonneg (d := d) (c₄ := c₄) hN₀ hs₀
  have hF_int := integrableOn_fatDrain a hglyc hf hV_cont
  have hG_work_int : IntegrableOn (fun r ↦ a * f r * V r * glyc (V r)) (Icc 0 T) := by
    have hcont : ContinuousOn (fun r ↦ V r * glyc (V r)) (Icc 0 T) :=
      hV_cont.mul (hglyc.comp_continuousOn hV_cont)
    exact (IntegrableOn.mul_continuousOn (hf.const_mul a) hcont isCompact_Icc).congr_fun
      (fun _ _ ↦ by ring) measurableSet_Icc
  have hup_int : IntegrableOn (fun r ↦ c₃ * nutritionUptake c₄ (N r)) (Icc 0 T) :=
    ((continuousOn_const (c := c₃)).mul ((continuousOn_const (c := c₄)).mul
      hN_cont)).integrableOn_Icc
  intro t ht
  have hi_F := intervalIntegrable_of_integrableOn_Icc_zero hF_int ht
  have hi_Gw := intervalIntegrable_of_integrableOn_Icc_zero hG_work_int ht
  have hi_up_t := intervalIntegrable_of_integrableOn_Icc_zero hup_int ht
  have hF_le_G : (∫ r in (0 : ℝ)..t, a * f r * V r * (1 - glyc (V r))) ≤
      ((1 - g_min) / g_min) * ∫ r in (0 : ℝ)..t, a * f r * V r * glyc (V r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict ht.1 hi_F (hi_Gw.const_mul _) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf₀] with r hfr hrt
    have hrm : r ∈ Icc 0 T := ⟨hrt.1, hrt.2.trans ht.2⟩
    have hg_r := (hglyc_bdd (V r) (hV_nn r hrm)).1
    have hwork_nn : 0 ≤ a * f r * V r := mul_nonneg (mul_nonneg ha (hfr hrm)) (hV_nn r hrm)
    have hfrac : 1 - glyc (V r) ≤ ((1 - g_min) / g_min) * glyc (V r) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hg_pos]; linarith
    calc a * f r * V r * (1 - glyc (V r))
      _ ≤ a * f r * V r * (((1 - g_min) / g_min) * glyc (V r)) :=
          mul_le_mul_of_nonneg_left hfrac hwork_nn
      _ = ((1 - g_min) / g_min) * (a * f r * V r * glyc (V r)) := by ring
  have hEG_t := hEG t ht
  rw [runnerGlycogenEnergy_apply, intervalIntegral.integral_sub hi_up_t hi_Gw] at hEG_t
  have hup_mono : (∫ r in (0 : ℝ)..t, c₃ * nutritionUptake c₄ (N r)) ≤
      ∫ r in (0 : ℝ)..T, c₃ * nutritionUptake c₄ (N r) := by
    have hi_up_tT : IntervalIntegrable (fun r ↦ c₃ * nutritionUptake c₄ (N r)) volume t T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hup_int.mono_set (Icc_subset_Icc_left ht.1))
    have htail_nn : 0 ≤ ∫ r in t..T, c₃ * nutritionUptake c₄ (N r) :=
      intervalIntegral.integral_nonneg ht.2 fun r hr ↦
        mul_nonneg hc₃ (mul_nonneg hc₄ (hN_nn r ⟨ht.1.trans hr.1, hr.2⟩))
    linarith [intervalIntegral.integral_add_adjacent_intervals hi_up_t hi_up_tT]
  have hprod_le : ((1 - g_min) / g_min) * (∫ r in (0 : ℝ)..t, a * f r * V r * glyc (V r)) ≤
      ((1 - g_min) / g_min) * (E_G0 + ∫ r in (0 : ℝ)..T, c₃ * nutritionUptake c₄ (N r)) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sub_nonneg.mpr hg_le) hg_pos.le)
  rw [runnerFatEnergy_apply]
  linarith

/-- Under zero propulsive force `f = 0`, glycogen energy remains at least `E_G0` (and hence
nonnegative when `0 ≤ E_G0`) whenever `0 ≤ c₃, 0 ≤ c₄, 0 ≤ N₀`, and `0 ≤ᵐ s`. -/
theorem runnerGlycogenEnergy_nonneg_of_zero_force
    {τ a c₃ c₄ d V₀ E_G0 N₀ T : ℝ} {glyc s : ℝ → ℝ}
    (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hEG0 : 0 ≤ E_G0) (hN₀ : 0 ≤ N₀)
    (hs₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ s r) :
    ∀ t ∈ Icc 0 T, 0 ≤ runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s 0 t := by
  intro t ht
  rw [runnerGlycogenEnergy_zero_control]
  have hN_nn := runnerNutrition_nonneg (d := d) (c₄ := c₄) hN₀ hs₀
  have h_int : 0 ≤ ∫ r in (0 : ℝ)..t, c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r) :=
    intervalIntegral.integral_nonneg ht.1 fun r hr ↦
      mul_nonneg hc₃ (mul_nonneg hc₄ (hN_nn r ⟨hr.1, hr.2.trans ht.2⟩))
  linarith

/-- Under zero propulsive force `f = 0`, fat energy remains equal to `E_F0` and hence nonnegative
whenever `0 ≤ E_F0`. -/
theorem runnerFatEnergy_nonneg_of_zero_force
    {τ a V₀ E_F0 T : ℝ} {glyc : ℝ → ℝ} (hEF0 : 0 ≤ E_F0) :
    ∀ t ∈ Icc 0 T, 0 ≤ runnerFatEnergy τ a V₀ E_F0 glyc 0 t := by
  intro t _; simpa only [runnerFatEnergy_zero_control] using hEF0

end BoundsAndPositivity

end Papers.arxiv_2208_10927
