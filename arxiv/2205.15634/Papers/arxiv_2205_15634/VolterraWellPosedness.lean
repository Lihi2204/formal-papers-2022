module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Demongeot, Quentin Griette, Yvon
   Maday, Pierre Magal, "A Kermack-McKendrick model with age of infection starting from a single
   or multiple cohorts of infected patients", arXiv:2205.15634,
   https://arxiv.org/abs/2205.15634, DOI: https://doi.org/10.1098/rspa.2022.0381. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15634.AgeStructuredPDE

import PaperLib.Analysis.IntegralEquation.Volterra.CazenaveScialom
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Nonlinear Volterra Epidemic Well-Posedness, Perturbation Stability, and Reported Cases

This module establishes the global well-posedness and perturbation stability theory for the
Kermack–McKendrick nonlinear Volterra integral equation and connects the characteristic
age-structured model to cumulative reported-case data:

* **Exponential susceptible representation and positivity**:
  `IsVolterraEpidemicSolution.susceptible_eq_exp`,
  `IsVolterraEpidemicSolution.susceptible_pos`, and
  `IsVolterraEpidemicSolution.susceptible_nonneg`.
* **Grönwall uniqueness, homogeneous vanishing, and perturbation stability**:
  `IsVolterraEpidemicSolution.eqOn`,
  `IsVolterraEpidemicSolution.eqOn_zero_of_load_zero`, and
  `IsVolterraEpidemicSolution.abs_sub_le_of_load_sub_le`.
* **Global existence and uniqueness on `[t₀, ∞)`**:
  `exists_isVolterraEpidemicSolution` and
  `exists_kermackMcKendrickVolterra_of_integrableOn`, proved via Picard
  iteration on compact intervals `[t₀, T]` with uniform factorial convergence and a continuous
  stopping-time nonnegativity argument for `S(t)`.
* **Total infected balance ODE and connecting cumulative reported cases**:
  `totalInfected_characteristicDensity_eq`,
  `hasDerivWithinAt_totalInfected_characteristicDensity`,
  `reportedRate_eq_integral`,
  `initialInfected_eq_reportedRate_div`,
  `hasDerivWithinAt_reportedRate`,
  `flow_eq_reportedRate_add_deriv_div`, and
  `flow_eq_reportedRate_add_deriv_div_of_hasDerivAt`.

## Main declarations

* `IsVolterraEpidemicSolution.susceptible_eq_exp`,
  `IsVolterraEpidemicSolution.susceptible_pos`,
  `IsVolterraEpidemicSolution.susceptible_nonneg`.
* `IsVolterraEpidemicSolution.abs_sub_le_of_load_sub_le`,
  `IsVolterraEpidemicSolution.eqOn`,
  `IsVolterraEpidemicSolution.eqOn_zero_of_load_zero`.
* `exists_isVolterraEpidemicSolution`,
  `exists_kermackMcKendrickVolterra_of_integrableOn`.
* `totalInfected_characteristicDensity_eq`,
  `hasDerivWithinAt_totalInfected_characteristicDensity`,
  `reportedRate_eq_integral`,
  `initialInfected_eq_reportedRate_div`,
  `hasDerivWithinAt_reportedRate`,
  `flow_eq_reportedRate_add_deriv_div`,
  `flow_eq_reportedRate_add_deriv_div_of_hasDerivAt`.

## Source correspondence

Formalizes Sections 2 and 3 (`DGMM-Juin-02-2022.tex`,
`arXiv:2205.15634v2`):
* `\label{Section2}`, equations `(2.6)`–`(2.9)` and total-infected balance equation (line 418):
  `IsVolterraEpidemicSolution.susceptible_eq_exp`,
  `IsVolterraEpidemicSolution.susceptible_pos`,
  `IsVolterraEpidemicSolution.eqOn`,
  `IsVolterraEpidemicSolution.eqOn_zero_of_load_zero`,
  `IsVolterraEpidemicSolution.abs_sub_le_of_load_sub_le`,
  `exists_isVolterraEpidemicSolution`,
  `exists_kermackMcKendrickVolterra_of_integrableOn`,
  `hasDerivWithinAt_totalInfected_characteristicDensity`.
* `\label{Section3}`, equations `(3.1)`–`(3.4)`:
  `totalInfected_characteristicDensity_eq`, `reportedRate_eq_integral`,
  `initialInfected_eq_reportedRate_div`, `hasDerivWithinAt_reportedRate`,
  `flow_eq_reportedRate_add_deriv_div`, `flow_eq_reportedRate_add_deriv_div_of_hasDerivAt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15634

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### 1. Convolution Integrability and Continuity Helpers -/

section VolterraHelpers

private lemma conv_reproductionKernel_eq_shifted {t₀ ν : ℝ} {β N : ℝ → ℝ} {t : ℝ} :
    (∫ a in 0..(t - t₀), reproductionKernel ν β a * N (t - a)) =
      ∫ s in t₀..t, reproductionKernel ν β (t - s) * N s := by
  simpa only [sub_sub_cancel, sub_zero] using intervalIntegral.integral_comp_sub_left
    (fun s ↦ reproductionKernel ν β (t - s) * N s) t (a := 0) (b := t - t₀)

private lemma integrableOn_reproductionKernel_Icc {ν : ℝ} {β : ℝ → ℝ} (b : ℝ)
    (hβ : IsAdmissibleInfectiousness β) :
    IntegrableOn (reproductionKernel ν β) (Set.Icc 0 b) := by
  have hcont : IntegrableOn (fun a : ℝ ↦ Real.exp (-ν * a)) (Set.Icc 0 b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc
  refine hcont.mono' (((measurable_indicator_reproductionKernel ν hβ).aestronglyMeasurable
    (μ := volume.restrict (Set.Icc 0 b))).congr ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha; exact indicator_of_mem ha.1 _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
    rw [Real.norm_of_nonneg (reproductionKernel_nonneg ν hβ ha.1)]
    exact reproductionKernel_le_exp ν hβ ha.1

private lemma intervalIntegrable_reproductionKernel_mul_cont {ν : ℝ} {β g : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) (hg : Continuous g) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x ↦ reproductionKernel ν β x * g x) volume a b := by
  rw [intervalIntegrable_iff]
  have hsub : uIoc a b ⊆ Set.Icc 0 (max a b) := fun x hx ↦ ⟨(le_min ha hb).trans hx.1.le, hx.2⟩
  have hΓ := (integrableOn_reproductionKernel_Icc (ν := ν) (max a b) hβ).mono_set hsub
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Set.Icc 0 (max a b)))
  refine (hΓ.norm.const_mul (max Mg 0)).mono'
    (hΓ.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max Mg 0)]
  exact mul_le_mul_of_nonneg_left ((hMg x (hsub hx)).trans (le_max_left _ _)) (abs_nonneg _)

private lemma intervalIntegrable_reproductionKernel_mul_on_Icc {t₀ T ν : ℝ} {β u : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) (hu : ContinuousOn u (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    IntervalIntegrable (fun a ↦ reproductionKernel ν β a * u (t - a)) volume 0 (t - t₀) := by
  have ht₀T : t₀ ≤ T := ht.1.trans ht.2
  let extU : ℝ → ℝ := fun x ↦ u (Set.projIcc t₀ T ht₀T x)
  have hextU : Continuous extU :=
    hu.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x ↦
      (Set.projIcc t₀ T ht₀T x).2
  have hg_sub : Continuous (fun a : ℝ ↦ extU (t - a)) :=
    hextU.comp (continuous_const.sub continuous_id)
  refine (intervalIntegrable_reproductionKernel_mul_cont (ν := ν) hβ
    hg_sub le_rfl (sub_nonneg.mpr ht.1)).congr fun a ha ↦ ?_
  rw [uIoc_of_le (sub_nonneg.mpr ht.1)] at ha
  simp [extU, Set.projIcc_of_mem ht₀T (show t - a ∈ Set.Icc t₀ T from
    ⟨by linarith [ha.2], by linarith [ha.1.le, ht.2]⟩)]

private lemma intervalIntegrable_shifted_reproductionKernel_mul {t₀ T ν : ℝ} {β u : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) (hu : ContinuousOn u (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    IntervalIntegrable (fun s ↦ reproductionKernel ν β (t - s) * u s) volume t₀ t := by
  simpa only [sub_sub_cancel, sub_zero] using
    (intervalIntegrable_reproductionKernel_mul_on_Icc (ν := ν) hβ hu ht).symm.comp_sub_left t

private lemma continuousOn_conv_reproductionKernel_Icc {t₀ T ν : ℝ} {β u : ℝ → ℝ}
    (ht₀T : t₀ ≤ T) (hν : 0 ≤ ν) (hβ : IsAdmissibleInfectiousness β)
    (hu : ContinuousOn u (Set.Icc t₀ T)) :
    ContinuousOn (fun t ↦ ∫ a in 0..(t - t₀), reproductionKernel ν β a * u (t - a))
      (Set.Icc t₀ T) := by
  let extU : ℝ → ℝ := fun x ↦ u (Set.projIcc t₀ T ht₀T x)
  have hextU_cont : Continuous extU :=
    hu.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x ↦
      (Set.projIcc t₀ T ht₀T x).2
  have hextU_uc : UniformContinuousOn extU (Set.Icc (t₀ - (T - t₀) - 1) (T + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hextU_cont.continuousOn
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  let B : ℝ := max Mu 0 + 1; have hB_pos : 0 < B := by positivity
  have hextU_le : ∀ x, |extU x| ≤ B := fun x ↦
    (by simpa only [Real.norm_eq_abs] using hMu _ (Set.projIcc t₀ T ht₀T x).2 : |extU x| ≤ Mu).trans
      ((le_max_left Mu 0).trans (by dsimp [B]; linarith))
  let J : ℝ → ℝ := fun t ↦ ∫ a in 0..(t - t₀), reproductionKernel ν β a * extU (t - a)
  have hJ_cont : ContinuousOn J (Set.Icc t₀ T) := by
    rw [Metric.continuousOn_iff]; intro t₁ ht₁ ε hε
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hextU_uc
      (ε / (2 * (T - t₀ + 1))) (by positivity)
    let δ : ℝ := min (min δ₀ 1) (ε / (2 * B))
    refine ⟨δ, lt_min (lt_min hδ₀_pos zero_lt_one) (by positivity), fun t₂ ht₂ hdist ↦ ?_⟩
    have hs₁ : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht₁.1
    have hs₂ : 0 ≤ t₂ - t₀ := sub_nonneg.mpr ht₂.1
    have hg₁ : Continuous (fun a ↦ extU (t₁ - a)) :=
      hextU_cont.comp (continuous_const.sub continuous_id)
    have hg₂ : Continuous (fun a ↦ extU (t₂ - a)) :=
      hextU_cont.comp (continuous_const.sub continuous_id)
    have hint₁ := intervalIntegrable_reproductionKernel_mul_cont (ν := ν) hβ hg₁ le_rfl hs₂
    have hint₁_l := intervalIntegrable_reproductionKernel_mul_cont (ν := ν) hβ hg₁ le_rfl hs₁
    have hint₁_r := intervalIntegrable_reproductionKernel_mul_cont (ν := ν) hβ hg₁ hs₁ hs₂
    have hint₂ := intervalIntegrable_reproductionKernel_mul_cont (ν := ν) hβ hg₂ le_rfl hs₂
    have hsplit₁ := intervalIntegral.integral_add_adjacent_intervals hint₁_l hint₁_r
    have hdiff_eq : J t₂ - J t₁ =
        (∫ a in 0..(t₂ - t₀), reproductionKernel ν β a * (extU (t₂ - a) - extU (t₁ - a))) +
          ∫ a in (t₁ - t₀)..(t₂ - t₀), reproductionKernel ν β a * extU (t₁ - a) := by
      dsimp only [J]; have hsub_int := intervalIntegral.integral_sub hint₂ hint₁
      simp only [← mul_sub] at hsub_int; linarith [hsplit₁, hsub_int]
    have hterm1 : |∫ a in 0..(t₂ - t₀),
        reproductionKernel ν β a * (extU (t₂ - a) - extU (t₁ - a))| ≤ ε / 2 := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := t₂ - t₀) (C := ε / (2 * (T - t₀ + 1)))
        (f := fun a ↦ reproductionKernel ν β a * (extU (t₂ - a) - extU (t₁ - a))) fun a ha ↦ by
          rw [uIoc_of_le hs₂] at ha
          have ha0 : 0 ≤ a := ha.1.le
          have haT : a ≤ T - t₀ := ha.2.trans (sub_le_sub_right ht₂.2 t₀)
          have hd_lt : dist (t₂ - a) (t₁ - a) < δ₀ := by
            rw [show dist (t₂ - a) (t₁ - a) = dist t₂ t₁ by simp only [Real.dist_eq]; ring_nf]
            exact lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))
          have hu_lt : |extU (t₂ - a) - extU (t₁ - a)| ≤ ε / (2 * (T - t₀ + 1)) := by
            simpa [Real.dist_eq] using le_of_lt (hδ₀ (t₂ - a)
              ⟨by linarith [ht₂.1, haT], by linarith [ht₂.2, ha0]⟩
              (t₁ - a) ⟨by linarith [ht₁.1, haT], by linarith [ht₁.2, ha0]⟩ hd_lt)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (reproductionKernel_nonneg ν hβ ha0)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (reproductionKernel_le_one hν hβ ha0)).trans
            hu_lt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs₂] at hnorm
      have hpos_den : 0 < T - t₀ + 1 := by linarith
      refine hnorm.trans ?_
      calc ε / (2 * (T - t₀ + 1)) * (t₂ - t₀)
          ≤ ε / (2 * (T - t₀ + 1)) * (T - t₀ + 1) := by gcongr; linarith [ht₂.2]
        _ = ε / 2 := by field_simp [hpos_den.ne']
    have hterm2 : |∫ a in (t₁ - t₀)..(t₂ - t₀), reproductionKernel ν β a * extU (t₁ - a)| <
        ε / 2 := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := t₁ - t₀) (b := t₂ - t₀) (C := B)
        (f := fun a ↦ reproductionKernel ν β a * extU (t₁ - a)) fun a ha ↦ by
          have ha0 : 0 ≤ a := (le_min hs₁ hs₂).trans ha.1.le
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (reproductionKernel_nonneg ν hβ ha0)]
          exact (mul_le_of_le_one_left (abs_nonneg _)
            (reproductionKernel_le_one hν hβ ha0)).trans (hextU_le _)
      rw [Real.norm_eq_abs, show (t₂ - t₀) - (t₁ - t₀) = t₂ - t₁ by ring] at hnorm
      have ht_lt : |t₂ - t₁| < ε / (2 * B) := by
        have hd : |t₂ - t₁| < δ := by simpa [Real.dist_eq] using hdist
        exact lt_of_lt_of_le hd (min_le_right _ _)
      exact lt_of_le_of_lt hnorm
        ((mul_lt_mul_of_pos_left ht_lt hB_pos).trans_eq (by field_simp [hB_pos.ne']))
    rw [Real.dist_eq, hdiff_eq]; exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
  refine hJ_cont.congr fun t ht ↦ intervalIntegral.integral_congr fun a ha ↦ ?_
  rw [uIcc_of_le (sub_nonneg.mpr ht.1)] at ha
  simp [extU, Set.projIcc_of_mem ht₀T (show t - a ∈ Set.Icc t₀ T from
    ⟨by linarith [ha.2], by linarith [ha.1, ht.2]⟩)]

private lemma continuousOn_conv_reproductionKernel_Ici {t₀ ν : ℝ} {β u : ℝ → ℝ}
    (hν : 0 ≤ ν) (hβ : IsAdmissibleInfectiousness β) (hu : ContinuousOn u (Set.Ici t₀)) :
    ContinuousOn (fun t ↦ ∫ a in 0..(t - t₀), reproductionKernel ν β a * u (t - a))
      (Set.Ici t₀) :=
  continuousOn_Ici_of_forall_Icc fun _ hT ↦
    continuousOn_conv_reproductionKernel_Icc hT hν hβ (hu.mono Icc_subset_Ici_self)

end VolterraHelpers

/-! ### 2. Exponential Susceptibles, Stability, Uniqueness, and Global Existence -/

section WellPosedness

/-- Exponential representation of the susceptible trajectory `S(t) = susceptibleFromFlow t₀ S₀ N t`
for any `IsVolterraEpidemicSolution`:
`S(t) = S₀ * exp(-∫ σ in t₀..t, τ σ * (Λ σ + ∫ a in 0..(σ - t₀), Γ a * N (σ - a)))`,
where `Γ = reproductionKernel ν β`. -/
theorem IsVolterraEpidemicSolution.susceptible_eq_exp {t₀ S₀ ν : ℝ} {τ β Λ N : ℝ → ℝ}
    (hsol : IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ N)
    (hτ : ContinuousOn τ (Set.Ici t₀)) (hν : 0 ≤ ν) (hβ : IsAdmissibleInfectiousness β)
    (hΛ : ContinuousOn Λ (Set.Ici t₀)) {t : ℝ} (ht : t ≥ t₀) :
    susceptibleFromFlow t₀ S₀ N t =
      S₀ * Real.exp
        (-∫ σ in t₀..t,
          τ σ * (Λ σ + ∫ a in 0..(σ - t₀), reproductionKernel ν β a * N (σ - a))) := by
  rcases hsol with ⟨hN_cont, hN_eq⟩
  let H : ℝ → ℝ := fun σ ↦
    τ σ * (Λ σ + ∫ a in 0..(σ - t₀), reproductionKernel ν β a * N (σ - a))
  have hH_cont : ContinuousOn H (Set.Ici t₀) :=
    hτ.mul (hΛ.add (continuousOn_conv_reproductionKernel_Ici hν hβ hN_cont))
  let Φ : ℝ → ℝ := fun s ↦ ∫ σ in t₀..s, H σ
  let W : ℝ → ℝ := fun s ↦ susceptibleFromFlow t₀ S₀ N s * Real.exp (Φ s)
  have hΦ_cont : ContinuousOn Φ (Set.Ici t₀) := continuousOn_Ici_of_forall_Icc fun T hT ↦ by
    have hsub : uIcc t₀ T ⊆ Set.Ici t₀ := by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self
    have hc := intervalIntegral.continuousOn_primitive_interval
      (μ := volume) (hH_cont.mono hsub).integrableOn_Icc
    rwa [uIcc_of_le hT] at hc
  have hW_cont : ContinuousOn W (Set.Icc t₀ t) :=
    ((continuousOn_susceptibleFromFlow hN_cont).mul
      (Real.continuous_exp.comp_continuousOn hΦ_cont)).mono Icc_subset_Ici_self
  have hW_deriv : ∀ s ∈ Set.Ico t₀ t, HasDerivWithinAt W 0 (Set.Ici s) s := fun s hs ↦ by
    have hS_d :=
      (hasDerivWithinAt_susceptibleFromFlow (S₀ := S₀) hN_cont hs.1).mono (Ici_subset_Ici.mpr hs.1)
    have hΦ_d := (hasDerivWithinAt_primitive_Ici hH_cont hs.1).mono (Ici_subset_Ici.mpr hs.1)
    convert hS_d.mul hΦ_d.exp using 1
    rw [hN_eq s hs.1]; dsimp only [H]; ring
  have hconst := constant_of_has_deriv_right_zero hW_cont hW_deriv t ⟨ht, le_rfl⟩
  dsimp only [W, Φ] at hconst
  rw [susceptibleFromFlow_self, intervalIntegral.integral_same, Real.exp_zero, mul_one] at hconst
  calc
    susceptibleFromFlow t₀ S₀ N t =
        (susceptibleFromFlow t₀ S₀ N t * Real.exp (∫ σ in t₀..t, H σ)) *
          Real.exp (-∫ σ in t₀..t, H σ) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = S₀ * Real.exp (-∫ σ in t₀..t, H σ) := by rw [hconst]

/-- Strict positivity of `susceptibleFromFlow t₀ S₀ N t` on `[t₀, ∞)` when `S₀ > 0`. -/
theorem IsVolterraEpidemicSolution.susceptible_pos {t₀ S₀ ν : ℝ} {τ β Λ N : ℝ → ℝ}
    (hsol : IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ N)
    (hS₀ : 0 < S₀) (hτ : ContinuousOn τ (Set.Ici t₀)) (hν : 0 ≤ ν)
    (hβ : IsAdmissibleInfectiousness β) (hΛ : ContinuousOn Λ (Set.Ici t₀))
    {t : ℝ} (ht : t ≥ t₀) :
    0 < susceptibleFromFlow t₀ S₀ N t := by
  rw [hsol.susceptible_eq_exp hτ hν hβ hΛ ht]; exact mul_pos hS₀ (Real.exp_pos _)

/-- Nonnegativity of `susceptibleFromFlow t₀ S₀ N t` on `[t₀, ∞)` when `S₀ ≥ 0`. -/
theorem IsVolterraEpidemicSolution.susceptible_nonneg {t₀ S₀ ν : ℝ} {τ β Λ N : ℝ → ℝ}
    (hsol : IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ N)
    (hS₀ : 0 ≤ S₀) (hτ : ContinuousOn τ (Set.Ici t₀)) (hν : 0 ≤ ν)
    (hβ : IsAdmissibleInfectiousness β) (hΛ : ContinuousOn Λ (Set.Ici t₀))
    {t : ℝ} (ht : t ≥ t₀) :
    0 ≤ susceptibleFromFlow t₀ S₀ N t := by
  rw [hsol.susceptible_eq_exp hτ hν hβ hΛ ht]; exact mul_nonneg hS₀ (Real.exp_nonneg _)

private lemma abs_susceptible_sub_le_integral {t₀ T S₀ : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ (Set.Icc t₀ T)) (hu₂ : ContinuousOn u₂ (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    |susceptibleFromFlow t₀ S₀ u₁ t - susceptibleFromFlow t₀ S₀ u₂ t| ≤
      ∫ s in t₀..t, |u₁ s - u₂ s| := by
  have hint₁ : IntervalIntegrable u₁ volume t₀ t :=
    (hu₁.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hint₂ : IntervalIntegrable u₂ volume t₀ t :=
    (hu₂.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  rw [susceptibleFromFlow_apply, susceptibleFromFlow_apply,
    show (S₀ - ∫ σ in t₀..t, u₁ σ) - (S₀ - ∫ σ in t₀..t, u₂ σ) =
      -(∫ σ in t₀..t, (u₁ σ - u₂ σ)) by rw [intervalIntegral.integral_sub hint₁ hint₂]; ring,
    abs_neg]
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm (f := fun σ ↦ u₁ σ - u₂ σ) ht.1

private lemma abs_conv_reproductionKernel_sub_le_integral {t₀ T ν : ℝ} {β u₁ u₂ : ℝ → ℝ}
    (hν : 0 ≤ ν) (hβ : IsAdmissibleInfectiousness β)
    (hu₁ : ContinuousOn u₁ (Set.Icc t₀ T)) (hu₂ : ContinuousOn u₂ (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    |(∫ s in t₀..t, reproductionKernel ν β (t - s) * u₁ s) -
        ∫ s in t₀..t, reproductionKernel ν β (t - s) * u₂ s| ≤
      ∫ s in t₀..t, |u₁ s - u₂ s| := by
  have hint₁ := intervalIntegrable_shifted_reproductionKernel_mul (ν := ν) hβ hu₁ ht
  have hint₂ := intervalIntegrable_shifted_reproductionKernel_mul (ν := ν) hβ hu₂ ht
  have hint_diff : IntervalIntegrable (fun s ↦ |u₁ s - u₂ s|) volume t₀ t :=
    (((hu₁.sub hu₂).abs).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  rw [← intervalIntegral.integral_sub hint₁ hint₂]; simp only [← mul_sub]
  have hn : |∫ s in t₀..t, reproductionKernel ν β (t - s) * (u₁ s - u₂ s)| ≤
      ∫ s in t₀..t, |reproductionKernel ν β (t - s) * (u₁ s - u₂ s)| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun s ↦ reproductionKernel ν β (t - s) * (u₁ s - u₂ s)) ht.1
  refine hn.trans (intervalIntegral.integral_mono_on ht.1
    ((hint₁.sub hint₂).norm.congr fun _ _ ↦ by simp [mul_sub]) hint_diff fun s hs ↦ ?_)
  rw [abs_mul, abs_of_nonneg (reproductionKernel_nonneg ν hβ (sub_nonneg.mpr hs.2))]
  exact mul_le_of_le_one_left (abs_nonneg _) (reproductionKernel_le_one hν hβ (sub_nonneg.mpr hs.2))

private lemma volterra_step_diff_le {t₀ T ν Mτ MS₂ MA₁ δ : ℝ}
    {τ β u₁ u₂ S₁ S₂ : ℝ → ℝ} (Λ₁ Λ₂ : ℝ → ℝ)
    (hν : 0 ≤ ν) (hβ : IsAdmissibleInfectiousness β) (hMτ : 0 ≤ Mτ) (hMS₂ : 0 ≤ MS₂)
    (hu₁ : ContinuousOn u₁ (Set.Icc t₀ T)) (hu₂ : ContinuousOn u₂ (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) (hτ : |τ t| ≤ Mτ) (hS₂ : |S₂ t| ≤ MS₂)
    (hA₁ : |Λ₁ t + ∫ s in t₀..t, reproductionKernel ν β (t - s) * u₁ s| ≤ MA₁)
    (hS_diff : |S₁ t - S₂ t| ≤ ∫ s in t₀..t, |u₁ s - u₂ s|) (hΛ_diff : |Λ₁ t - Λ₂ t| ≤ δ) :
    |τ t * S₁ t * (Λ₁ t + ∫ s in t₀..t, reproductionKernel ν β (t - s) * u₁ s) -
      τ t * S₂ t * (Λ₂ t + ∫ s in t₀..t, reproductionKernel ν β (t - s) * u₂ s)| ≤
      Mτ * MS₂ * δ + (Mτ * MA₁ + Mτ * MS₂) * ∫ s in t₀..t, |u₁ s - u₂ s| := by
  let I₁ : ℝ := ∫ s in t₀..t, reproductionKernel ν β (t - s) * u₁ s
  let I₂ : ℝ := ∫ s in t₀..t, reproductionKernel ν β (t - s) * u₂ s
  have hsplit : τ t * S₁ t * (Λ₁ t + I₁) - τ t * S₂ t * (Λ₂ t + I₂) =
      τ t * (S₁ t - S₂ t) * (Λ₁ t + I₁) + τ t * S₂ t * ((Λ₁ t - Λ₂ t) + (I₁ - I₂)) := by ring
  have hI_diff : |I₁ - I₂| ≤ ∫ s in t₀..t, |u₁ s - u₂ s| :=
    abs_conv_reproductionKernel_sub_le_integral hν hβ hu₁ hu₂ ht
  have hp1 : |τ t * (S₁ t - S₂ t) * (Λ₁ t + I₁)| ≤ Mτ * MA₁ * ∫ s in t₀..t, |u₁ s - u₂ s| := by
    rw [abs_mul, abs_mul]
    calc |τ t| * |S₁ t - S₂ t| * |Λ₁ t + I₁|
        ≤ (Mτ * ∫ s in t₀..t, |u₁ s - u₂ s|) * MA₁ :=
          mul_le_mul (mul_le_mul hτ hS_diff (abs_nonneg _) hMτ) hA₁ (abs_nonneg _)
            (mul_nonneg hMτ (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _))
      _ = Mτ * MA₁ * ∫ s in t₀..t, |u₁ s - u₂ s| := by ring
  have hp2 : |τ t * S₂ t * ((Λ₁ t - Λ₂ t) + (I₁ - I₂))| ≤
      Mτ * MS₂ * (δ + ∫ s in t₀..t, |u₁ s - u₂ s|) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hτ hS₂ (abs_nonneg _) hMτ)
      ((abs_add_le _ _).trans (add_le_add hΛ_diff hI_diff)) (abs_nonneg _) (mul_nonneg hMτ hMS₂)
  rw [hsplit]; refine (abs_add_le _ _).trans ?_; linarith [hp1, hp2]

/-- Perturbation stability on compact intervals `[t₀, T]` for nonnegative solutions of
`IsVolterraEpidemicSolution`: there exists a constant `C ≥ 0` depending only on
`(t₀, T, S₀, τ, M_Λ)` (and independent of `Λ₁, Λ₂, N₁, N₂, δ`) such that whenever `Λ₁, Λ₂` take
values in `[0, M_Λ]` on `[t₀, T]`, `N₁, N₂` are nonnegative solutions on `[t₀, ∞)` for `Λ₁, Λ₂`,
and `|Λ₁ t - Λ₂ t| ≤ δ` (`δ ≥ 0`) on `[t₀, T]`, one has `|N₁ t - N₂ t| ≤ C * δ` on `[t₀, T]`. -/
theorem IsVolterraEpidemicSolution.abs_sub_le_of_load_sub_le
    {t₀ T S₀ ν M_Λ : ℝ} {τ β : ℝ → ℝ}
    (ht₀T : t₀ ≤ T) (hS₀ : 0 ≤ S₀) (hν : 0 ≤ ν) (hM_Λ : 0 ≤ M_Λ)
    (hτ : IsAdmissibleTransmission t₀ τ) (hβ : IsAdmissibleInfectiousness β) :
    ∃ C ≥ 0, ∀ {Λ₁ Λ₂ N₁ N₂ : ℝ → ℝ} {δ : ℝ},
      0 ≤ δ → ContinuousOn Λ₁ (Set.Ici t₀) → ContinuousOn Λ₂ (Set.Ici t₀) →
      (∀ t ∈ Set.Icc t₀ T, 0 ≤ Λ₁ t ∧ Λ₁ t ≤ M_Λ) →
      (∀ t ∈ Set.Icc t₀ T, 0 ≤ Λ₂ t ∧ Λ₂ t ≤ M_Λ) →
      IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ₁ N₁ →
      IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ₂ N₂ →
      (∀ t ≥ t₀, 0 ≤ N₁ t) → (∀ t ≥ t₀, 0 ≤ N₂ t) →
      (∀ t ∈ Set.Icc t₀ T, |Λ₁ t - Λ₂ t| ≤ δ) →
      ∀ t ∈ Set.Icc t₀ T, |N₁ t - N₂ t| ≤ C * δ := by
  obtain ⟨M_τ_raw, hM_τ_raw⟩ := hτ.exists_bound
  let M_τ : ℝ := max M_τ_raw 0; have hM_τ_nn : 0 ≤ M_τ := le_max_right _ _
  have hτ_le : ∀ t ≥ t₀, τ t ≤ M_τ := fun t ht ↦ (hM_τ_raw t ht).trans (le_max_left _ _)
  let K_N : ℝ := M_τ * S₀ * M_Λ * Real.exp ((M_τ * S₀) * (T - t₀))
  have hK_N_nn : 0 ≤ K_N := by positivity
  let MA : ℝ := M_Λ + K_N * (T - t₀)
  have hT_nn : 0 ≤ T - t₀ := sub_nonneg.mpr ht₀T
  let w : ℝ := M_τ * MA + M_τ * S₀; have hw_nn : 0 ≤ w := by positivity
  refine ⟨M_τ * S₀ * Real.exp (w * (T - t₀)), by positivity, ?_⟩
  intro Λ₁ Λ₂ N₁ N₂ δ hδ hΛ₁_cont hΛ₂_cont hΛ₁_bdd _ hsol₁ hsol₂ hN₁_nn hN₂_nn hΛ_diff
  have hN₁_Icc : ContinuousOn N₁ (Set.Icc t₀ T) := hsol₁.1.mono Icc_subset_Ici_self
  have hN₂_Icc : ContinuousOn N₂ (Set.Icc t₀ T) := hsol₂.1.mono Icc_subset_Ici_self
  have hS_bdd : ∀ {Λ N : ℝ → ℝ}, ContinuousOn Λ (Set.Ici t₀) →
      IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ N → (∀ t ≥ t₀, 0 ≤ N t) →
      ∀ t ∈ Set.Icc t₀ T,
        0 ≤ susceptibleFromFlow t₀ S₀ N t ∧ susceptibleFromFlow t₀ S₀ N t ≤ S₀ :=
    fun hΛ hsol hN t ht ↦ ⟨hsol.susceptible_nonneg hS₀ hτ.continuousOn hν hβ hΛ ht.1, by
      rw [susceptibleFromFlow_apply]
      linarith [intervalIntegral.integral_nonneg (μ := volume) ht.1 fun σ hσ ↦ hN σ hσ.1]⟩
  have hS₁_bdd := hS_bdd hΛ₁_cont hsol₁ hN₁_nn
  have hS₂_bdd := hS_bdd hΛ₂_cont hsol₂ hN₂_nn
  have hN₁_bound : ∀ t ∈ Set.Icc t₀ T, N₁ t ≤ K_N := by
    have hineq₁ : ∀ t ∈ Set.Icc t₀ T,
        N₁ t ≤ M_τ * S₀ * M_Λ + (M_τ * S₀) * ∫ s in t₀..t, N₁ s := fun t ht ↦ by
      have hN₁_eq := hsol₁.2 t ht.1; rw [conv_reproductionKernel_eq_shifted] at hN₁_eq
      have hint_lhs := intervalIntegrable_shifted_reproductionKernel_mul (ν := ν) hβ hN₁_Icc ht
      have hint_rhs : IntervalIntegrable N₁ volume t₀ t :=
        (hN₁_Icc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hconv_nn : 0 ≤ ∫ s in t₀..t, reproductionKernel ν β (t - s) * N₁ s :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦
          mul_nonneg (reproductionKernel_nonneg ν hβ (sub_nonneg.mpr hs.2)) (hN₁_nn s hs.1)
      have hconv_le := intervalIntegral.integral_mono_on ht.1 hint_lhs hint_rhs fun s hs ↦
        mul_le_of_le_one_left (hN₁_nn s hs.1)
          (reproductionKernel_le_one hν hβ (sub_nonneg.mpr hs.2))
      rw [hN₁_eq]
      calc τ t * susceptibleFromFlow t₀ S₀ N₁ t *
            (Λ₁ t + ∫ s in t₀..t, reproductionKernel ν β (t - s) * N₁ s)
            ≤ (M_τ * S₀) * (M_Λ + ∫ s in t₀..t, N₁ s) :=
              mul_le_mul
                (mul_le_mul (hτ_le t ht.1) (hS₁_bdd t ht).2 (hS₁_bdd t ht).1 hM_τ_nn)
                (add_le_add (hΛ₁_bdd t ht).2 hconv_le)
                (add_nonneg (hΛ₁_bdd t ht).1 hconv_nn) (mul_nonneg hM_τ_nn hS₀)
        _ = M_τ * S₀ * M_Λ + (M_τ * S₀) * ∫ s in t₀..t, N₁ s := by ring
    have hgron := MeasureTheory.le_mul_exp_of_le_add_intervalIntegral_const
      (mul_nonneg hM_τ_nn hS₀) hN₁_Icc.integrableOn_Icc hineq₁
    exact fun t ht ↦ (hgron t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₀)
        (mul_nonneg hM_τ_nn hS₀))) (by positivity))
  have hdiff_ineq : ∀ t ∈ Set.Icc t₀ T,
      |N₁ t - N₂ t| ≤ (M_τ * S₀ * δ) + w * ∫ s in t₀..t, |N₁ s - N₂ s| := fun t ht ↦ by
    have h1 := hsol₁.2 t ht.1; have h2 := hsol₂.2 t ht.1
    rw [conv_reproductionKernel_eq_shifted] at h1 h2
    have hA₁_nn : 0 ≤ Λ₁ t + ∫ s in t₀..t, reproductionKernel ν β (t - s) * N₁ s :=
      add_nonneg (hΛ₁_bdd t ht).1 (intervalIntegral.integral_nonneg ht.1 fun s hs ↦
        mul_nonneg (reproductionKernel_nonneg ν hβ (sub_nonneg.mpr hs.2)) (hN₁_nn s hs.1))
    have hA₁_le : Λ₁ t + ∫ s in t₀..t, reproductionKernel ν β (t - s) * N₁ s ≤ MA := by
      have hconv_le : (∫ s in t₀..t, reproductionKernel ν β (t - s) * N₁ s) ≤ ∫ _ in t₀..t, K_N :=
        intervalIntegral.integral_mono_on ht.1
          (intervalIntegrable_shifted_reproductionKernel_mul (ν := ν) hβ hN₁_Icc ht)
          intervalIntegrable_const fun s hs ↦
            (mul_le_of_le_one_left (hN₁_nn s hs.1)
              (reproductionKernel_le_one hν hβ (sub_nonneg.mpr hs.2))).trans
                (hN₁_bound s ⟨hs.1, hs.2.trans ht.2⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hconv_le
      dsimp only [MA]; linarith [(hΛ₁_bdd t ht).2, hconv_le,
        mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₀) hK_N_nn]
    rw [h1, h2]
    exact volterra_step_diff_le Λ₁ Λ₂ hν hβ hM_τ_nn hS₀ hN₁_Icc hN₂_Icc ht
      (by rw [abs_of_nonneg (hτ.nonneg ht.1)]; exact hτ_le t ht.1)
      (by rw [abs_of_nonneg (hS₂_bdd t ht).1]; exact (hS₂_bdd t ht).2)
      (by rw [abs_of_nonneg hA₁_nn]; exact hA₁_le)
      (abs_susceptible_sub_le_integral hN₁_Icc hN₂_Icc ht) (hΛ_diff t ht)
  have hgron_diff := MeasureTheory.le_mul_exp_of_le_add_intervalIntegral_const
    hw_nn ((hN₁_Icc.sub hN₂_Icc).abs).integrableOn_Icc hdiff_ineq
  intro t ht
  refine (hgron_diff t ht).trans ?_
  calc M_τ * S₀ * δ * Real.exp (w * (t - t₀))
      ≤ M_τ * S₀ * δ * Real.exp (w * (T - t₀)) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₀) hw_nn))
        (by positivity)
    _ = M_τ * S₀ * Real.exp (w * (T - t₀)) * δ := by ring

/-- Uniqueness of solutions to `IsVolterraEpidemicSolution` on `[t₀, ∞)` for any continuous load `Λ`
and admissible `β` (with `0 ≤ ν` and continuous `τ` on `[t₀, ∞)`). -/
theorem IsVolterraEpidemicSolution.eqOn {t₀ S₀ ν : ℝ} {τ β Λ N₁ N₂ : ℝ → ℝ}
    (hsol₁ : IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ N₁)
    (hsol₂ : IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ N₂)
    (hτ : ContinuousOn τ (Set.Ici t₀)) (hν : 0 ≤ ν) (hβ : IsAdmissibleInfectiousness β)
    (hΛ : ContinuousOn Λ (Set.Ici t₀)) : Set.EqOn N₁ N₂ (Set.Ici t₀) := by
  intro T hT
  have ht₀T : t₀ ≤ T := mem_Ici.mp hT
  have hN₁_Icc : ContinuousOn N₁ (Set.Icc t₀ T) := hsol₁.1.mono Icc_subset_Ici_self
  have hN₂_Icc : ContinuousOn N₂ (Set.Icc t₀ T) := hsol₂.1.mono Icc_subset_Ici_self
  obtain ⟨Mτ_raw, hMτ_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hτ.mono (Icc_subset_Ici_self : Set.Icc t₀ T ⊆ Set.Ici t₀))
  let A₁_fn : ℝ → ℝ := fun t ↦ Λ t + ∫ a in 0..(t - t₀), reproductionKernel ν β a * N₁ (t - a)
  have hA₁_cont : ContinuousOn A₁_fn (Set.Icc t₀ T) :=
    (hΛ.mono Icc_subset_Ici_self).add (continuousOn_conv_reproductionKernel_Icc ht₀T hν hβ hN₁_Icc)
  obtain ⟨MA₁_raw, hMA₁_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hA₁_cont
  obtain ⟨MS₂_raw, hMS₂_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_susceptibleFromFlow (S₀ := S₀) hsol₂.1).mono
      (Icc_subset_Ici_self : Set.Icc t₀ T ⊆ Set.Ici t₀))
  let Mτ : ℝ := max Mτ_raw 0; let MA₁ : ℝ := max MA₁_raw 0; let MS₂ : ℝ := max MS₂_raw 0
  have hMτ_nn : 0 ≤ Mτ := le_max_right _ _; have hMS₂_nn : 0 ≤ MS₂ := le_max_right _ _
  let w : ℝ := Mτ * MA₁ + Mτ * MS₂
  have hineq : ∀ t ∈ Set.Icc t₀ T, |N₁ t - N₂ t| ≤ 0 + w * ∫ s in t₀..t, |N₁ s - N₂ s| := by
    intro t ht
    have h1 := hsol₁.2 t ht.1; have h2 := hsol₂.2 t ht.1
    rw [conv_reproductionKernel_eq_shifted] at h1 h2; rw [h1, h2]
    have hA₁_le : |Λ t + ∫ s in t₀..t, reproductionKernel ν β (t - s) * N₁ s| ≤ MA₁ := by
      have h := (hMA₁_raw t ht).trans (le_max_left MA₁_raw 0)
      dsimp only [A₁_fn] at h; rwa [conv_reproductionKernel_eq_shifted, Real.norm_eq_abs] at h
    have hstep := volterra_step_diff_le Λ Λ (δ := 0) hν hβ hMτ_nn hMS₂_nn hN₁_Icc hN₂_Icc ht
      (by simpa only [Real.norm_eq_abs] using (hMτ_raw t ht).trans (le_max_left Mτ_raw 0))
      (by simpa only [Real.norm_eq_abs] using (hMS₂_raw t ht).trans (le_max_left MS₂_raw 0))
      hA₁_le (abs_susceptible_sub_le_integral hN₁_Icc hN₂_Icc ht) (by simp)
    simpa only [mul_zero, zero_add] using hstep
  have hgron := MeasureTheory.le_mul_exp_of_le_add_intervalIntegral_const
    (by positivity : 0 ≤ w) ((hN₁_Icc.sub hN₂_Icc).abs).integrableOn_Icc hineq T ⟨ht₀T, le_rfl⟩
  rw [zero_mul] at hgron; exact sub_eq_zero.mp (abs_nonpos_iff.mp hgron)

/-- Homogeneous vanishing for `IsVolterraEpidemicSolution`: if `Λ t = 0` for all `t ≥ t₀`, then
any continuous solution satisfies `N t = 0` for all `t ≥ t₀`. -/
theorem IsVolterraEpidemicSolution.eqOn_zero_of_load_zero {t₀ S₀ ν : ℝ} {τ β Λ N : ℝ → ℝ}
    (hsol : IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ N)
    (hτ : ContinuousOn τ (Set.Ici t₀)) (hν : 0 ≤ ν) (hβ : IsAdmissibleInfectiousness β)
    (hΛ : ∀ t ≥ t₀, Λ t = 0) : ∀ t ≥ t₀, N t = 0 := by
  have hΛ_cont : ContinuousOn Λ (Set.Ici t₀) :=
    continuousOn_const.congr fun t ht ↦ hΛ t (mem_Ici.mp ht)
  have hsol₀ : IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ (fun _ ↦ 0) :=
    ⟨continuousOn_const, fun t ht ↦ by simp [hΛ t ht]⟩
  exact fun _ ht ↦ hsol.eqOn hsol₀ hτ hν hβ hΛ_cont ht

/-- Recursive Picard sequence with truncated nonnegativity on `[t₀, ∞)`. -/
private noncomputable def picardSeq (t₀ S₀ ν : ℝ) (τ β Λ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, t =>
      τ t * max 0 (susceptibleFromFlow t₀ S₀ (picardSeq t₀ S₀ ν τ β Λ n) t) *
        (Λ t + ∫ a in 0..(t - t₀), reproductionKernel ν β a * picardSeq t₀ S₀ ν τ β Λ n (t - a))

private lemma picardSeq_zero (t₀ S₀ ν : ℝ) (τ β Λ : ℝ → ℝ) (t : ℝ) :
    picardSeq t₀ S₀ ν τ β Λ 0 t = 0 := rfl

private lemma picardSeq_succ (t₀ S₀ ν : ℝ) (τ β Λ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    picardSeq t₀ S₀ ν τ β Λ (n + 1) t =
      τ t * max 0 (susceptibleFromFlow t₀ S₀ (picardSeq t₀ S₀ ν τ β Λ n) t) *
        (Λ t + ∫ a in 0..(t - t₀), reproductionKernel ν β a * picardSeq t₀ S₀ ν τ β Λ n (t - a)) :=
  rfl

private lemma picardSeq_nonneg_and_continuousOn {t₀ S₀ ν : ℝ} {τ β Λ : ℝ → ℝ}
    (hν : 0 ≤ ν) (hτ : IsAdmissibleTransmission t₀ τ)
    (hβ : IsAdmissibleInfectiousness β) (hΛ_cont : ContinuousOn Λ (Set.Ici t₀))
    (hΛ_nn : ∀ t ≥ t₀, 0 ≤ Λ t) :
    ∀ n : ℕ, ContinuousOn (picardSeq t₀ S₀ ν τ β Λ n) (Set.Ici t₀) ∧
      ∀ t ≥ t₀, 0 ≤ picardSeq t₀ S₀ ν τ β Λ n t := by
  intro n; induction n with
  | zero => exact ⟨continuousOn_const, fun _ _ ↦ le_rfl⟩
  | succ n ih =>
      rcases ih with ⟨hcont_n, hnn_n⟩
      refine ⟨?_, fun t ht ↦ ?_⟩
      · exact (hτ.continuousOn.mul ((continuous_const.max continuous_id).comp_continuousOn
          (continuousOn_susceptibleFromFlow hcont_n))).mul
          (hΛ_cont.add (continuousOn_conv_reproductionKernel_Ici hν hβ hcont_n))
      · rw [picardSeq_succ]
        refine mul_nonneg (mul_nonneg (hτ.nonneg ht) (le_max_left _ _)) (add_nonneg (hΛ_nn t ht) ?_)
        exact intervalIntegral.integral_nonneg (sub_nonneg.mpr ht) fun a ha ↦
          mul_nonneg (reproductionKernel_nonneg ν hβ ha.1) (hnn_n (t - a) (by linarith [ha.2]))

private lemma picardSeq_bound {t₀ T S₀ ν M_τ M_Λ : ℝ} {τ β Λ : ℝ → ℝ}
    (hS₀ : 0 ≤ S₀) (hν : 0 ≤ ν) (hM_τ : 0 ≤ M_τ)
    (hτ : IsAdmissibleTransmission t₀ τ) (hτ_le : ∀ t ≥ t₀, τ t ≤ M_τ)
    (hβ : IsAdmissibleInfectiousness β) (hΛ_cont : ContinuousOn Λ (Set.Ici t₀))
    (hΛ_nn : ∀ t ≥ t₀, 0 ≤ Λ t) (hΛ_le : ∀ t ∈ Set.Icc t₀ T, Λ t ≤ M_Λ) :
    ∀ n : ℕ, ∀ t ∈ Set.Icc t₀ T,
      picardSeq t₀ S₀ ν τ β Λ n t ≤ M_τ * S₀ * M_Λ * Real.exp ((M_τ * S₀) * (t - t₀)) := by
  have hprop := picardSeq_nonneg_and_continuousOn (S₀ := S₀) hν hτ hβ hΛ_cont hΛ_nn
  have hS_le : ∀ m : ℕ, ∀ t ∈ Set.Icc t₀ T,
      max 0 (susceptibleFromFlow t₀ S₀ (picardSeq t₀ S₀ ν τ β Λ m) t) ≤ S₀ := fun m t ht ↦
    max_le hS₀ (by rw [susceptibleFromFlow_apply]; linarith
      [intervalIntegral.integral_nonneg (μ := volume) ht.1 fun σ hσ ↦ (hprop m).2 σ hσ.1])
  intro n; induction n with
  | zero =>
      intro t ht; rw [picardSeq_zero]; have hM : 0 ≤ M_Λ := (hΛ_nn t ht.1).trans (hΛ_le t ht)
      positivity
  | succ n ih =>
      intro t ht; have hM_Λ : 0 ≤ M_Λ := (hΛ_nn t ht.1).trans (hΛ_le t ht)
      rw [picardSeq_succ, conv_reproductionKernel_eq_shifted]
      have hcont_n := (hprop n).1.mono (Icc_subset_Ici_self : Set.Icc t₀ T ⊆ Set.Ici t₀)
      have hint_lhs := intervalIntegrable_shifted_reproductionKernel_mul (ν := ν) hβ hcont_n ht
      have hint_rhs : IntervalIntegrable (fun s ↦ (M_τ * S₀ * M_Λ) *
          Real.exp ((M_τ * S₀) * (s - t₀))) volume t₀ t :=
        Continuous.intervalIntegrable (by fun_prop) t₀ t
      have hconv_nn : 0 ≤ ∫ s in t₀..t,
          reproductionKernel ν β (t - s) * picardSeq t₀ S₀ ν τ β Λ n s :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦
          mul_nonneg (reproductionKernel_nonneg ν hβ (sub_nonneg.mpr hs.2)) ((hprop n).2 s hs.1)
      have hconv_le := intervalIntegral.integral_mono_on ht.1 hint_lhs hint_rhs fun s hs ↦
        (mul_le_of_le_one_left ((hprop n).2 s hs.1)
          (reproductionKernel_le_one hν hβ (sub_nonneg.mpr hs.2))).trans
            (ih s ⟨hs.1, hs.2.trans ht.2⟩)
      have hint_exp : (M_τ * S₀) *
          (∫ s in t₀..t, (M_τ * S₀ * M_Λ) * Real.exp ((M_τ * S₀) * (s - t₀))) =
          M_τ * S₀ * M_Λ * (Real.exp ((M_τ * S₀) * (t - t₀)) - 1) := by
        by_cases hα : M_τ * S₀ = 0
        · simp [hα]
        · have hcomp := intervalIntegral.integral_comp_sub_right
            (fun x ↦ Real.exp ((M_τ * S₀) * x)) t₀ (a := t₀) (b := t)
          rw [sub_self] at hcomp
          rw [intervalIntegral.integral_const_mul, hcomp,
            intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) hα,
            integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
          field_simp [hα]
      calc τ t * max 0 (susceptibleFromFlow t₀ S₀ (picardSeq t₀ S₀ ν τ β Λ n) t) *
            (Λ t + ∫ s in t₀..t, reproductionKernel ν β (t - s) * picardSeq t₀ S₀ ν τ β Λ n s)
            ≤ (M_τ * S₀) * (M_Λ + ∫ s in t₀..t,
                (M_τ * S₀ * M_Λ) * Real.exp ((M_τ * S₀) * (s - t₀))) :=
              mul_le_mul (mul_le_mul (hτ_le t ht.1) (hS_le n t ht) (le_max_left _ _) hM_τ)
                (add_le_add (hΛ_le t ht) hconv_le)
                (add_nonneg (hΛ_nn t ht.1) hconv_nn) (mul_nonneg hM_τ hS₀)
        _ = M_τ * S₀ * M_Λ + (M_τ * S₀) * ∫ s in t₀..t,
              (M_τ * S₀ * M_Λ) * Real.exp ((M_τ * S₀) * (s - t₀)) := by ring
        _ = M_τ * S₀ * M_Λ * Real.exp ((M_τ * S₀) * (t - t₀)) := by rw [hint_exp]; ring

private lemma picardSeq_simplex {t₀ T S₀ ν M_τ M_Λ : ℝ} {τ β Λ : ℝ → ℝ}
    (ht₀T : t₀ ≤ T) (hS₀ : 0 ≤ S₀) (hν : 0 ≤ ν) (hM_τ : 0 ≤ M_τ) (hM_Λ : 0 ≤ M_Λ)
    (hτ : IsAdmissibleTransmission t₀ τ) (hτ_le : ∀ t ≥ t₀, τ t ≤ M_τ)
    (hβ : IsAdmissibleInfectiousness β) (hΛ_cont : ContinuousOn Λ (Set.Ici t₀))
    (hΛ_nn : ∀ t ≥ t₀, 0 ≤ Λ t) (hΛ_le : ∀ t ∈ Set.Icc t₀ T, Λ t ≤ M_Λ) :
    let K : ℝ := M_τ * S₀ * M_Λ * Real.exp ((M_τ * S₀) * (T - t₀))
    let w : ℝ := M_τ * (M_Λ + K * (T - t₀)) + M_τ * S₀
    ∀ n : ℕ, ∀ t ∈ Set.Icc t₀ T,
      |picardSeq t₀ S₀ ν τ β Λ (n + 1) t - picardSeq t₀ S₀ ν τ β Λ n t| ≤
        (M_τ * S₀ * M_Λ) * (w * (t - t₀)) ^ n / (n.factorial : ℝ) := by
  intro K w n
  have hT_nn : 0 ≤ T - t₀ := sub_nonneg.mpr ht₀T
  have hK_nn : 0 ≤ K := by positivity
  have hw_nn : 0 ≤ w := by positivity
  have hprop := picardSeq_nonneg_and_continuousOn (S₀ := S₀) hν hτ hβ hΛ_cont hΛ_nn
  have hbd := picardSeq_bound hS₀ hν hM_τ hτ hτ_le hβ hΛ_cont hΛ_nn hΛ_le
  have hbd_K : ∀ m : ℕ, ∀ s ∈ Set.Icc t₀ T, picardSeq t₀ S₀ ν τ β Λ m s ≤ K := fun m s hs ↦
    (hbd m s hs).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 t₀)
        (mul_nonneg hM_τ hS₀))) (by positivity))
  have hS_le : ∀ m : ℕ, ∀ t ∈ Set.Icc t₀ T,
      max 0 (susceptibleFromFlow t₀ S₀ (picardSeq t₀ S₀ ν τ β Λ m) t) ≤ S₀ := fun m t ht ↦
    max_le hS₀ (by rw [susceptibleFromFlow_apply]; linarith
      [intervalIntegral.integral_nonneg (μ := volume) ht.1 fun σ hσ ↦ (hprop m).2 σ hσ.1])
  induction n with
  | zero =>
      intro t ht
      rw [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, picardSeq_zero, sub_zero,
        abs_of_nonneg ((hprop 1).2 t ht.1), picardSeq_succ]
      have hS0 : max 0 (susceptibleFromFlow t₀ S₀ (picardSeq t₀ S₀ ν τ β Λ 0) t) = S₀ := by
        simp [picardSeq_zero, susceptibleFromFlow_apply, hS₀]
      have hconv0 : (∫ a in 0..(t - t₀),
          reproductionKernel ν β a * picardSeq t₀ S₀ ν τ β Λ 0 (t - a)) = 0 := by
        simp [picardSeq_zero]
      rw [hS0, hconv0, add_zero]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hτ_le t ht.1) hS₀)
        (hΛ_le t ht) (hΛ_nn t ht.1) (mul_nonneg hM_τ hS₀)
  | succ n ih =>
      intro t ht
      let u : ℕ → ℝ → ℝ := picardSeq t₀ S₀ ν τ β Λ
      have hu_n : ContinuousOn (u n) (Set.Icc t₀ T) := (hprop n).1.mono Icc_subset_Ici_self
      have hu_n1 : ContinuousOn (u (n + 1)) (Set.Icc t₀ T) :=
        (hprop (n + 1)).1.mono Icc_subset_Ici_self
      let S_fn : ℕ → ℝ → ℝ := fun m s ↦ max 0 (susceptibleFromFlow t₀ S₀ (u m) s)
      have hA_nn : 0 ≤ Λ t + ∫ s in t₀..t, reproductionKernel ν β (t - s) * u (n + 1) s :=
        add_nonneg (hΛ_nn t ht.1) (intervalIntegral.integral_nonneg ht.1 fun s hs ↦
          mul_nonneg (reproductionKernel_nonneg ν hβ (sub_nonneg.mpr hs.2))
            ((hprop (n + 1)).2 s hs.1))
      have hA_le : Λ t + ∫ s in t₀..t, reproductionKernel ν β (t - s) * u (n + 1) s ≤
          M_Λ + K * (T - t₀) := by
        have hconv_le := intervalIntegral.integral_mono_on ht.1
          (intervalIntegrable_shifted_reproductionKernel_mul (ν := ν) hβ hu_n1 ht)
          (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ K) volume t₀ t) fun s hs ↦
            (mul_le_of_le_one_left ((hprop (n + 1)).2 s hs.1)
              (reproductionKernel_le_one hν hβ (sub_nonneg.mpr hs.2))).trans
                (hbd_K (n + 1) s ⟨hs.1, hs.2.trans ht.2⟩)
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hconv_le
        linarith [hΛ_le t ht, hconv_le, mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₀) hK_nn]
      have hS_diff : |S_fn (n + 1) t - S_fn n t| ≤ ∫ s in t₀..t, |u (n + 1) s - u n s| := by
        have hmax : |S_fn (n + 1) t - S_fn n t| ≤
            |susceptibleFromFlow t₀ S₀ (u (n + 1)) t - susceptibleFromFlow t₀ S₀ (u n) t| := by
          simpa [S_fn, max_comm (0 : ℝ)] using abs_max_sub_max_le_abs
            (susceptibleFromFlow t₀ S₀ (u (n + 1)) t) (susceptibleFromFlow t₀ S₀ (u n) t) 0
        exact hmax.trans (abs_susceptible_sub_le_integral hu_n1 hu_n ht)
      have hA_le_abs : |Λ t + ∫ s in t₀..t, reproductionKernel ν β (t - s) * u (n + 1) s| ≤
          M_Λ + K * (T - t₀) := by
        rw [abs_of_nonneg hA_nn]; exact hA_le
      have hstep := volterra_step_diff_le Λ Λ (δ := 0) hν hβ hM_τ hS₀ hu_n1 hu_n ht
        (by rw [abs_of_nonneg (hτ.nonneg ht.1)]; exact hτ_le t ht.1)
        (by rw [abs_of_nonneg (le_max_left _ _)]; exact hS_le n t ht)
        hA_le_abs hS_diff (by rw [sub_self, abs_zero])
      have hstep' : |u (n + 2) t - u (n + 1) t| ≤ w * ∫ s in t₀..t, |u (n + 1) s - u n s| := by
        change |picardSeq t₀ S₀ ν τ β Λ (n + 2) t - picardSeq t₀ S₀ ν τ β Λ (n + 1) t| ≤ _
        rw [picardSeq_succ (n := n + 1), picardSeq_succ (n := n),
          conv_reproductionKernel_eq_shifted (N := u (n + 1)),
          conv_reproductionKernel_eq_shifted (N := u n)]
        simpa only [mul_zero, zero_add] using hstep
      have hint_diff : IntervalIntegrable (fun s ↦ |u (n + 1) s - u n s|) volume t₀ t :=
        (((hu_n1.sub hu_n).abs).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hint_poly : IntervalIntegrable
          (fun s ↦ (M_τ * S₀ * M_Λ) * (w * (s - t₀)) ^ n / (n.factorial : ℝ)) volume t₀ t :=
        Continuous.intervalIntegrable (by fun_prop) t₀ t
      have hint_ih : (∫ s in t₀..t, |u (n + 1) s - u n s|) ≤
          (M_τ * S₀ * M_Λ) * w ^ n * (t - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        have hmono := intervalIntegral.integral_mono_on ht.1 hint_diff hint_poly fun s hs ↦
          ih s ⟨hs.1, hs.2.trans ht.2⟩
        have heval : (∫ s in t₀..t, (M_τ * S₀ * M_Λ) * (w * (s - t₀)) ^ n / (n.factorial : ℝ)) =
            (M_τ * S₀ * M_Λ) * w ^ n * (t - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          have heq_f : (fun s : ℝ ↦ (M_τ * S₀ * M_Λ) * (w * (s - t₀)) ^ n / (n.factorial : ℝ)) =
              fun s ↦ ((M_τ * S₀ * M_Λ) * w ^ n / (n.factorial : ℝ)) * (s - t₀) ^ n := by
            ext s; rw [mul_pow]; ring
          rw [heq_f, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ n) t₀, sub_self,
            integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, div_mul_div_comm,
            Nat.factorial_succ n, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℝ)]
          push_cast; ring
        exact hmono.trans_eq heval
      refine hstep'.trans ((mul_le_mul_of_nonneg_left hint_ih hw_nn).trans_eq ?_)
      rw [mul_pow, pow_succ']; ring

private lemma picardSeq_tendstoUniformlyOn {t₀ S₀ ν M_τ : ℝ} {τ β Λ : ℝ → ℝ}
    (hS₀ : 0 ≤ S₀) (hν : 0 ≤ ν) (hM_τ : 0 ≤ M_τ)
    (hτ : IsAdmissibleTransmission t₀ τ) (hτ_le : ∀ t ≥ t₀, τ t ≤ M_τ)
    (hβ : IsAdmissibleInfectiousness β) (hΛ_cont : ContinuousOn Λ (Set.Ici t₀))
    (hΛ_nn : ∀ t ≥ t₀, 0 ≤ Λ t) {T : ℝ} (hT : t₀ ≤ T) :
    TendstoUniformlyOn (picardSeq t₀ S₀ ν τ β Λ)
      (fun t ↦ ∑' n : ℕ, (picardSeq t₀ S₀ ν τ β Λ (n + 1) t - picardSeq t₀ S₀ ν τ β Λ n t))
      atTop (Set.Icc t₀ T) := by
  obtain ⟨M_Λ_raw, hM_Λ_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΛ_cont.mono (Icc_subset_Ici_self : Set.Icc t₀ T ⊆ Set.Ici t₀))
  let M_Λ : ℝ := max M_Λ_raw 0; have hM_Λ_nn : 0 ≤ M_Λ := le_max_right _ _
  have hΛ_le : ∀ t ∈ Set.Icc t₀ T, Λ t ≤ M_Λ := fun t ht ↦
    ((le_abs_self _).trans (hM_Λ_raw t ht)).trans (le_max_left _ _)
  let K : ℝ := M_τ * S₀ * M_Λ * Real.exp ((M_τ * S₀) * (T - t₀))
  let w : ℝ := M_τ * (M_Λ + K * (T - t₀)) + M_τ * S₀
  have hT_nn : 0 ≤ T - t₀ := sub_nonneg.mpr hT; have hw_nn : 0 ≤ w := by positivity
  let a : ℕ → ℝ := fun n ↦ (M_τ * S₀ * M_Λ) * ((w * (T - t₀)) ^ n / (n.factorial : ℝ))
  have ha_sum : Summable a := (Real.summable_pow_div_factorial (w * (T - t₀))).mul_left _
  have hsimp := picardSeq_simplex hT hS₀ hν hM_τ hM_Λ_nn hτ hτ_le hβ hΛ_cont hΛ_nn hΛ_le
  have htu := tendstoUniformlyOn_tsum_nat ha_sum
    (f := fun n t ↦ picardSeq t₀ S₀ ν τ β Λ (n + 1) t - picardSeq t₀ S₀ ν τ β Λ n t)
    (s := Set.Icc t₀ T) fun n t ht ↦ by
      rw [Real.norm_eq_abs]; refine (hsimp n t ht).trans ?_
      have hpow : (w * (t - t₀)) ^ n ≤ (w * (T - t₀)) ^ n :=
        pow_le_pow_left₀ (mul_nonneg hw_nn (sub_nonneg.mpr ht.1))
          (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₀) hw_nn) n
      dsimp only [a]; rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
        (Nat.cast_nonneg _)
  refine htu.congr (Eventually.of_forall fun k t _ ↦ ?_)
  simpa only [picardSeq_zero, sub_zero] using
    Finset.sum_range_sub (fun m ↦ picardSeq t₀ S₀ ν τ β Λ m t) k

private lemma susceptible_nonneg_of_truncated_volterra {t₀ S₀ ν : ℝ} {τ β Λ N : ℝ → ℝ}
    (hS₀ : 0 ≤ S₀) (hN_cont : ContinuousOn N (Set.Ici t₀))
    (hN_trunc : ∀ t ≥ t₀,
      N t = τ t * max 0 (susceptibleFromFlow t₀ S₀ N t) *
        (Λ t + ∫ a in 0..(t - t₀), reproductionKernel ν β a * N (t - a))) :
    ∀ t ≥ t₀, 0 ≤ susceptibleFromFlow t₀ S₀ N t := by
  intro t ht; by_contra hlt; push Not at hlt
  let S : ℝ → ℝ := susceptibleFromFlow t₀ S₀ N
  have hS_cont : ContinuousOn S (Set.Icc t₀ t) :=
    (continuousOn_susceptibleFromFlow hN_cont).mono Icc_subset_Ici_self
  let A : Set ℝ := {s ∈ Set.Icc t₀ t | 0 ≤ S s}
  have hA_ne : A.Nonempty := ⟨t₀, ⟨le_rfl, ht⟩, by simp [S, hS₀]⟩
  have hA_bdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hA_closed : IsClosed A := hS_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t₁ : ℝ := sSup A; have ht₁_mem : t₁ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have ht₁_lt : t₁ < t := lt_of_le_of_ne ht₁_mem.1.2 fun hEq ↦ by
    have : 0 ≤ S t := hEq ▸ ht₁_mem.2; linarith
  have hS_nonpos : ∀ s ∈ Set.Icc t₁ t, S s ≤ 0 := fun s hs ↦ by
    by_contra hpos; push Not at hpos
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · have hnhds := ((continuousWithinAt_const :
          ContinuousWithinAt (fun _ ↦ (0 : ℝ)) (Set.Icc t₀ t) t₁).eventually_lt
        (hS_cont.continuousWithinAt ht₁_mem.1) hpos)
      rw [eventually_nhdsWithin_iff] at hnhds
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
      let s' : ℝ := min t (t₁ + δ / 2)
      have hs'_gt : t₁ < s' := lt_min ht₁_lt (by linarith)
      have hs'_mem : s' ∈ Set.Icc t₀ t := ⟨ht₁_mem.1.1.trans hs'_gt.le, min_le_left _ _⟩
      have hs'_dist : dist s' t₁ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]; linarith [min_le_right t (t₁ + δ / 2)]
      exact absurd (le_csSup hA_bdd ⟨hs'_mem, (hδ hs'_dist hs'_mem).le⟩) (not_le.mpr hs'_gt)
    · exact absurd (le_csSup hA_bdd ⟨⟨ht₁_mem.1.1.trans hs.1, hs.2⟩, hpos.le⟩) (not_le.mpr hgt)
  have hN_zero_on : ∀ s ∈ Set.Icc t₁ t, N s = 0 := fun s hs ↦ by
    rw [hN_trunc s (ht₁_mem.1.1.trans hs.1), max_eq_left (hS_nonpos s hs), mul_zero, zero_mul]
  have hint_zero : ∫ σ in t₁..t, N σ = 0 :=
    (intervalIntegral.integral_congr fun s hs ↦
      hN_zero_on s (uIcc_of_le ht₁_lt.le ▸ hs)).trans (intervalIntegral.integral_zero (μ := volume))
  have hN_Icc : ContinuousOn N (Set.Icc t₀ t) := hN_cont.mono Icc_subset_Ici_self
  have hint₁ : IntervalIntegrable N volume t₀ t₁ :=
    (hN_Icc.mono (Icc_subset_Icc_right ht₁_lt.le)).intervalIntegrable_of_Icc ht₁_mem.1.1
  have hint₂ : IntervalIntegrable N volume t₁ t :=
    (hN_Icc.mono (Icc_subset_Icc_left ht₁_mem.1.1)).intervalIntegrable_of_Icc ht₁_lt.le
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
  have hS_eq : S t = S t₁ := by
    dsimp only [S]
    simp only [susceptibleFromFlow_apply]
    linarith [hadd, hint_zero]
  linarith [ht₁_mem.2, hS_eq]

/-- Global existence and uniqueness for the nonlinear Volterra epidemic equation on `[t₀, ∞)`:
under admissible `τ` and `β`, `0 ≤ S₀`, `0 ≤ ν`, and continuous nonnegative load `Λ` on `[t₀, ∞)`,
there exists a continuous nonnegative solution `N` on `[t₀, ∞)` such that
`0 ≤ susceptibleFromFlow t₀ S₀ N t ≤ S₀` for all `t ≥ t₀`, and any other solution agrees with `N`
on `[t₀, ∞)`. -/
theorem exists_isVolterraEpidemicSolution {t₀ S₀ ν : ℝ} {τ β Λ : ℝ → ℝ}
    (hτ : IsAdmissibleTransmission t₀ τ) (hβ : IsAdmissibleInfectiousness β)
    (hS₀ : 0 ≤ S₀) (hν : 0 ≤ ν) (hΛ_cont : ContinuousOn Λ (Set.Ici t₀))
    (hΛ_nn : ∀ t ≥ t₀, 0 ≤ Λ t) :
    ∃ N : ℝ → ℝ,
      IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ N ∧
      (∀ t ≥ t₀, 0 ≤ N t) ∧
      (∀ t ≥ t₀, 0 ≤ susceptibleFromFlow t₀ S₀ N t ∧ susceptibleFromFlow t₀ S₀ N t ≤ S₀) ∧
      (∀ N', IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ N' → Set.EqOn N' N (Set.Ici t₀)) := by
  let u : ℕ → ℝ → ℝ := picardSeq t₀ S₀ ν τ β Λ
  let N : ℝ → ℝ := fun t ↦ ∑' n : ℕ, (u (n + 1) t - u n t)
  have hprop := picardSeq_nonneg_and_continuousOn (S₀ := S₀) hν hτ hβ hΛ_cont hΛ_nn
  obtain ⟨M_τ_raw, hM_τ_raw⟩ := hτ.exists_bound
  have hIcc_tendsto : ∀ T ≥ t₀, TendstoUniformlyOn u N atTop (Set.Icc t₀ T) := fun T hT ↦
    picardSeq_tendstoUniformlyOn hS₀ hν (le_max_right M_τ_raw 0) hτ
      (fun t ht ↦ (hM_τ_raw t ht).trans (le_max_left _ _)) hβ hΛ_cont hΛ_nn hT
  have hN_cont : ContinuousOn N (Set.Ici t₀) := continuousOn_Ici_of_forall_Icc fun T hT ↦
    (hIcc_tendsto T hT).continuousOn
      (Frequently.of_forall fun n ↦ (hprop n).1.mono Icc_subset_Ici_self)
  have hN_nn : ∀ t ≥ t₀, 0 ≤ N t := fun t ht ↦
    ge_of_tendsto ((hIcc_tendsto t ht).tendsto_at ⟨ht, le_rfl⟩)
      (Eventually.of_forall fun n ↦ (hprop n).2 t ht)
  have hN_trunc_sol : ∀ t ≥ t₀,
      N t = τ t * max 0 (susceptibleFromFlow t₀ S₀ N t) *
        (Λ t + ∫ a in 0..(t - t₀), reproductionKernel ν β a * N (t - a)) := by
    intro t ht
    have hconv_tend : Tendsto (fun n ↦ ∫ a in 0..(t - t₀),
        reproductionKernel ν β a * u n (t - a)) atTop
        (𝓝 (∫ a in 0..(t - t₀), reproductionKernel ν β a * N (t - a))) := by
      have ht₀t : 0 ≤ t - t₀ := sub_nonneg.mpr ht
      have hΓ := (integrableOn_reproductionKernel_Icc (ν := ν) (t - t₀) hβ).mono_set
        Ioc_subset_Icc_self
      have huni := Metric.tendstoUniformlyOn_iff.mp (hIcc_tendsto t ht) 1 zero_lt_one
      obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hN_cont.mono (Icc_subset_Ici_self : Set.Icc t₀ t ⊆ Set.Ici t₀))
      rw [Filter.eventually_atTop] at huni; obtain ⟨M₀, hM₀⟩ := huni
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun a ↦ (max K₀ 0 + 1) * reproductionKernel ν β a) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun n ↦ ?_; rw [uIoc_of_le ht₀t]
        have hu_cont : ContinuousOn (fun a ↦ u n (t - a)) (Set.Icc 0 (t - t₀)) :=
          ((hprop n).1.mono Icc_subset_Ici_self).comp (continuousOn_const.sub continuousOn_id)
            fun a ha ↦ ⟨by linarith [ha.2], by linarith [ha.1, ht]⟩
        exact hΓ.aestronglyMeasurable.mul
          ((hu_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      · rw [Filter.eventually_atTop]; refine ⟨M₀, fun n hn ↦ ae_of_all _ fun a ha ↦ ?_⟩
        rw [uIoc_of_le ht₀t] at ha
        have hmem : t - a ∈ Set.Icc t₀ t := ⟨by linarith [ha.2], by linarith [ha.1.le]⟩
        have hd := hM₀ n hn (t - a) hmem; rw [Real.dist_eq, abs_sub_comm] at hd
        have hNu : |N (t - a)| ≤ K₀ := by simpa only [Real.norm_eq_abs] using hK₀ (t - a) hmem
        have hu_le : |u n (t - a)| ≤ max K₀ 0 + 1 := by
          calc |u n (t - a)| = |(u n (t - a) - N (t - a)) + N (t - a)| := by ring_nf
            _ ≤ |u n (t - a) - N (t - a)| + |N (t - a)| := abs_add_le _ _
            _ ≤ 1 + max K₀ 0 := add_le_add hd.le (hNu.trans (le_max_left _ _))
            _ = max K₀ 0 + 1 := by ring
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (reproductionKernel_nonneg ν hβ ha.1.le),
          mul_comm (max K₀ 0 + 1)]
        exact mul_le_mul_of_nonneg_left hu_le (reproductionKernel_nonneg ν hβ ha.1.le)
      · rw [intervalIntegrable_iff, uIoc_of_le ht₀t]; exact hΓ.const_mul _
      · refine ae_of_all _ fun a ha ↦ ?_; rw [uIoc_of_le ht₀t] at ha
        exact tendsto_const_nhds.mul
          ((hIcc_tendsto t ht).tendsto_at ⟨by linarith [ha.2], by linarith [ha.1.le]⟩)
    have hS_tend : Tendsto (fun n ↦ max 0 (susceptibleFromFlow t₀ S₀ (u n) t)) atTop
        (𝓝 (max 0 (susceptibleFromFlow t₀ S₀ N t))) := by
      have hint_u : Tendsto (fun n ↦ ∫ σ in t₀..t, u n σ) atTop (𝓝 (∫ σ in t₀..t, N σ)) :=
        TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn (μ := volume)
          (Eventually.of_forall fun n ↦ (hprop n).1.mono
            (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))
          (by rw [uIcc_of_le ht]; exact hIcc_tendsto t ht)
      exact (continuous_const.max (continuous_const.sub continuous_id)).continuousAt.tendsto.comp
        hint_u
    have hlim_rhs : Tendsto (fun n ↦ u (n + 1) t) atTop
        (𝓝 (τ t * max 0 (susceptibleFromFlow t₀ S₀ N t) *
          (Λ t + ∫ a in 0..(t - t₀), reproductionKernel ν β a * N (t - a)))) := by
      simpa only [u, picardSeq_succ] using
        ((tendsto_const_nhds.mul hS_tend).mul (tendsto_const_nhds.add hconv_tend))
    exact tendsto_nhds_unique (((hIcc_tendsto t ht).tendsto_at ⟨ht, le_rfl⟩).comp
      (tendsto_add_atTop_nat 1)) hlim_rhs
  have hS_nonneg := susceptible_nonneg_of_truncated_volterra hS₀ hN_cont hN_trunc_sol
  have hsol : IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ N :=
    ⟨hN_cont, fun t ht ↦ by rw [hN_trunc_sol t ht, max_eq_right (hS_nonneg t ht)]⟩
  refine ⟨N, hsol, hN_nn, fun t ht ↦ ⟨hS_nonneg t ht, ?_⟩,
    fun N' hN' ↦ hN'.eqOn hsol hτ.continuousOn hν hβ hΛ_cont⟩
  rw [susceptibleFromFlow_apply]
  linarith [intervalIntegral.integral_nonneg (μ := volume) ht fun σ hσ ↦ hN_nn σ hσ.1]

/-- Global existence and uniqueness for the Kermack–McKendrick nonlinear Volterra equation
with initial age distribution `i₀ ∈ L¹₊([0, ∞))`. -/
theorem exists_kermackMcKendrickVolterra_of_integrableOn {t₀ S₀ ν : ℝ} {τ β i₀ : ℝ → ℝ}
    (hτ : IsAdmissibleTransmission t₀ τ) (hβ : IsAdmissibleInfectiousness β)
    (hS₀ : 0 ≤ S₀) (hν : 0 ≤ ν) (hi₀_int : IntegrableOn i₀ (Set.Ici 0))
    (hi₀_nn : ∀ a ≥ 0, 0 ≤ i₀ a) :
    ∃ N : ℝ → ℝ,
      IsVolterraEpidemicSolution t₀ S₀ ν τ β (initialInfectiousLoad t₀ ν β i₀) N ∧
      (∀ t ≥ t₀, 0 ≤ N t) ∧
      (∀ t ≥ t₀, 0 ≤ susceptibleFromFlow t₀ S₀ N t ∧ susceptibleFromFlow t₀ S₀ N t ≤ S₀) ∧
      (∀ N', IsVolterraEpidemicSolution t₀ S₀ ν τ β (initialInfectiousLoad t₀ ν β i₀) N' →
        Set.EqOn N' N (Set.Ici t₀)) :=
  exists_isVolterraEpidemicSolution hτ hβ hS₀ hν
    (continuousOn_initialInfectiousLoad t₀ ν hβ hi₀_int)
    fun _ ht ↦ initialInfectiousLoad_nonneg hβ hi₀_nn ht

end WellPosedness

/-! ### 3. Total Infected Balance ODE and Connecting Cumulative Reported Cases -/

section ReportedCases

/-- Formula for total infected individuals along characteristics:
`totalInfected (characteristicDensity t₀ ν i₀ N) t` equals
`exp (-ν * (t - t₀)) * ∫ a in [0, ∞), i₀ a + ∫ a in 0..(t - t₀), exp (-ν * a) * N (t - a)`. -/
theorem totalInfected_characteristicDensity_eq {t₀ ν : ℝ} {i₀ N : ℝ → ℝ}
    (hi₀ : IntegrableOn i₀ (Set.Ici 0)) (hN : ContinuousOn N (Set.Ici t₀))
    {t : ℝ} (ht : t ≥ t₀) :
    totalInfected (characteristicDensity t₀ ν i₀ N) t =
      Real.exp (-ν * (t - t₀)) * (∫ a in Set.Ici 0, i₀ a) +
        ∫ a in 0..(t - t₀), Real.exp (-ν * a) * N (t - a) := by
  have hs : 0 ≤ t - t₀ := sub_nonneg.mpr ht
  rw [totalInfected_apply,
    setIntegral_Ici_eq_intervalIntegral_add_Ici hs (integrableOn_characteristicDensity hi₀ hN ht)]
  have h1 : (∫ a in 0..(t - t₀), characteristicDensity t₀ ν i₀ N t a) =
      ∫ a in 0..(t - t₀), Real.exp (-ν * a) * N (t - a) := by
    rw [integral_of_le hs, integral_of_le hs, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun a ha ↦ characteristicDensity_of_lt ha.2
  have h2 : (∫ a in Set.Ici (t - t₀), characteristicDensity t₀ ν i₀ N t a) =
      Real.exp (-ν * (t - t₀)) * ∫ a in Set.Ici 0, i₀ a := by
    have hcongr : (∫ a in Set.Ici (t - t₀), characteristicDensity t₀ ν i₀ N t a) =
        ∫ a in Set.Ici (t - t₀), Real.exp (-ν * (t - t₀)) * i₀ (a - (t - t₀)) :=
      setIntegral_congr_fun measurableSet_Ici fun a ha ↦
        characteristicDensity_of_le (mem_Ici.mp ha)
    rw [hcongr, MeasureTheory.integral_const_mul,
      setIntegral_Ici_add_right (fun a ↦ i₀ (a - (t - t₀))) (t - t₀)]
    simp only [add_sub_cancel_right]
  rw [h1, h2, add_comm]

private lemma totalInfected_characteristicDensity_eq_exp_mul {t₀ ν : ℝ} {i₀ N : ℝ → ℝ}
    (hi₀ : IntegrableOn i₀ (Set.Ici 0)) (hN : ContinuousOn N (Set.Ici t₀))
    {t : ℝ} (ht : t ≥ t₀) :
    totalInfected (characteristicDensity t₀ ν i₀ N) t =
      Real.exp (-ν * t) *
        (Real.exp (ν * t₀) * (∫ a in Set.Ici 0, i₀ a) +
          ∫ σ in t₀..t, Real.exp (ν * σ) * N σ) := by
  rw [totalInfected_characteristicDensity_eq hi₀ hN ht]
  have hconv : (∫ a in 0..(t - t₀), Real.exp (-ν * a) * N (t - a)) =
      ∫ σ in t₀..t, Real.exp (-ν * (t - σ)) * N σ := by
    simpa only [sub_sub_cancel, sub_zero] using intervalIntegral.integral_comp_sub_left
      (fun σ ↦ Real.exp (-ν * (t - σ)) * N σ) t (a := 0) (b := t - t₀)
  rw [hconv]
  have heq_int : (∫ σ in t₀..t, Real.exp (-ν * (t - σ)) * N σ) =
      Real.exp (-ν * t) * ∫ σ in t₀..t, Real.exp (ν * σ) * N σ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [heq_int, mul_add, ← mul_assoc, ← Real.exp_add]; congr 2; congr 2; ring

/-- Balance ODE for total infected individuals
`I(t) = totalInfected (characteristicDensity t₀ ν i₀ N) t`:
`HasDerivWithinAt I (N t - ν * I t) (Set.Ici t₀) t` for all `t ≥ t₀`. -/
theorem hasDerivWithinAt_totalInfected_characteristicDensity {t₀ ν : ℝ} {i₀ N : ℝ → ℝ}
    (hi₀ : IntegrableOn i₀ (Set.Ici 0)) (hN : ContinuousOn N (Set.Ici t₀))
    {t : ℝ} (ht : t ≥ t₀) :
    HasDerivWithinAt (totalInfected (characteristicDensity t₀ ν i₀ N))
      (N t - ν * totalInfected (characteristicDensity t₀ ν i₀ N) t) (Set.Ici t₀) t := by
  let I₀ : ℝ := ∫ a in Set.Ici 0, i₀ a
  have hexp_N : ContinuousOn (fun σ ↦ Real.exp (ν * σ) * N σ) (Set.Ici t₀) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hN
  have hprim_d := hasDerivWithinAt_primitive_Ici hexp_N ht
  have hexp_d : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-ν * u))
      (Real.exp (-ν * t) * (-ν)) (Set.Ici t₀) t := by
    have hl : HasDerivAt (fun u : ℝ ↦ -ν * u) (-ν) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-ν)
    exact hl.exp.hasDerivWithinAt
  have hg_d := hexp_d.mul (hprim_d.const_add (Real.exp (ν * t₀) * I₀))
  have hderiv_val :
      Real.exp (-ν * t) * (-ν) *
          (Real.exp (ν * t₀) * I₀ + ∫ σ in t₀..t, Real.exp (ν * σ) * N σ) +
        Real.exp (-ν * t) * (Real.exp (ν * t) * N t) =
      N t - ν * totalInfected (characteristicDensity t₀ ν i₀ N) t := by
    rw [totalInfected_characteristicDensity_eq_exp_mul hi₀ hN ht]
    have hexp_prod : Real.exp (-ν * t) * Real.exp (ν * t) = 1 := by
      rw [← Real.exp_add, show -ν * t + ν * t = 0 by ring, Real.exp_zero]
    calc Real.exp (-ν * t) * (-ν) *
          (Real.exp (ν * t₀) * I₀ + ∫ σ in t₀..t, Real.exp (ν * σ) * N σ) +
        Real.exp (-ν * t) * (Real.exp (ν * t) * N t)
          = (Real.exp (-ν * t) * Real.exp (ν * t)) * N t -
              ν * (Real.exp (-ν * t) *
                (Real.exp (ν * t₀) * I₀ + ∫ σ in t₀..t, Real.exp (ν * σ) * N σ)) := by ring
      _ = N t - ν * (Real.exp (-ν * t) *
            (Real.exp (ν * t₀) * I₀ + ∫ σ in t₀..t, Real.exp (ν * σ) * N σ)) := by
          rw [hexp_prod, one_mul]
  rw [hderiv_val] at hg_d
  exact hg_d.congr
    (fun s hs ↦ totalInfected_characteristicDensity_eq_exp_mul hi₀ hN (mem_Ici.mp hs))
    (totalInfected_characteristicDensity_eq_exp_mul hi₀ hN ht)

/-- Integral representation of the reported-case rate `CR'(t)` for `t ≥ t₀` when
`CR' t = f * ν * totalInfected (characteristicDensity t₀ ν i₀ N) t`. -/
theorem reportedRate_eq_integral {t₀ ν f : ℝ} {i₀ N CR' : ℝ → ℝ}
    (hi₀ : IntegrableOn i₀ (Set.Ici 0)) (hN : ContinuousOn N (Set.Ici t₀))
    (hCR' : ∀ t ≥ t₀, CR' t = f * ν * totalInfected (characteristicDensity t₀ ν i₀ N) t)
    {t : ℝ} (ht : t ≥ t₀) :
    CR' t = ν * f *
      (Real.exp (-ν * (t - t₀)) * (∫ a in Set.Ici 0, i₀ a) +
        ∫ σ in t₀..t, Real.exp (-ν * (t - σ)) * N σ) := by
  rw [hCR' t ht, totalInfected_characteristicDensity_eq hi₀ hN ht]
  have hconv : (∫ a in 0..(t - t₀), Real.exp (-ν * a) * N (t - a)) =
      ∫ σ in t₀..t, Real.exp (-ν * (t - σ)) * N σ := by
    simpa only [sub_sub_cancel, sub_zero] using intervalIntegral.integral_comp_sub_left
      (fun σ ↦ Real.exp (-ν * (t - σ)) * N σ) t (a := 0) (b := t - t₀)
  rw [hconv]; ring

/-- Identification of the initial infected population `I₀ = ∫ a in [0, ∞), i₀ a` from `CR'(t₀)`
when `ν ≠ 0` and `f ≠ 0`. -/
theorem initialInfected_eq_reportedRate_div {t₀ ν f : ℝ} {i₀ N CR' : ℝ → ℝ}
    (hν : ν ≠ 0) (hf : f ≠ 0) (hi₀ : IntegrableOn i₀ (Set.Ici 0))
    (hN : ContinuousOn N (Set.Ici t₀))
    (hCR' : ∀ t ≥ t₀, CR' t = f * ν * totalInfected (characteristicDensity t₀ ν i₀ N) t) :
    ∫ a in Set.Ici 0, i₀ a = CR' t₀ / (ν * f) := by
  have h0 := reportedRate_eq_integral hi₀ hN hCR' (le_rfl : t₀ ≥ t₀)
  rw [sub_self, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, add_zero] at h0
  field_simp [hν, hf]; linarith [h0]

/-- Right/within-`[t₀, ∞)` derivative of the reported-case rate `CR'` at `t ≥ t₀`:
`HasDerivWithinAt CR' (f * ν * (N t - ν * totalInfected (characteristicDensity t₀ ν i₀ N) t))`
within `Set.Ici t₀` at `t`. -/
theorem hasDerivWithinAt_reportedRate {t₀ ν f : ℝ} {i₀ N CR' : ℝ → ℝ}
    (hi₀ : IntegrableOn i₀ (Set.Ici 0)) (hN : ContinuousOn N (Set.Ici t₀))
    (hCR' : ∀ t ≥ t₀, CR' t = f * ν * totalInfected (characteristicDensity t₀ ν i₀ N) t)
    {t : ℝ} (ht : t ≥ t₀) :
    HasDerivWithinAt CR'
      (f * ν * (N t - ν * totalInfected (characteristicDensity t₀ ν i₀ N) t)) (Set.Ici t₀) t := by
  have hd := (hasDerivWithinAt_totalInfected_characteristicDensity (ν := ν) hi₀ hN ht).const_mul
    (f * ν)
  exact hd.congr (fun s hs ↦ hCR' s (mem_Ici.mp hs)) (hCR' t ht)

/-- Recovery of the incidence flow `N t` from the reported-case rate `CR'` and its derivative within
`[t₀, ∞)`: when `ν ≠ 0` and `f ≠ 0`, `N t = (ν * CR' t + derivWithin CR' (Set.Ici t₀) t) / (ν * f)`
for all `t ≥ t₀`. -/
theorem flow_eq_reportedRate_add_deriv_div {t₀ ν f : ℝ} {i₀ N CR' : ℝ → ℝ}
    (hν : ν ≠ 0) (hf : f ≠ 0) (hi₀ : IntegrableOn i₀ (Set.Ici 0))
    (hN : ContinuousOn N (Set.Ici t₀))
    (hCR' : ∀ t ≥ t₀, CR' t = f * ν * totalInfected (characteristicDensity t₀ ν i₀ N) t)
    {t : ℝ} (ht : t ≥ t₀) :
    N t = (ν * CR' t + derivWithin CR' (Set.Ici t₀) t) / (ν * f) := by
  have hd := hasDerivWithinAt_reportedRate hi₀ hN hCR' ht
  rw [hd.derivWithin (uniqueDiffOn_Ici t₀ t ht), hCR' t ht]
  field_simp [hν, hf]; ring

/-- Two-sided derivative version of incidence flow recovery: if `CR'` has two-sided derivative
`CR'' t` at `t ≥ t₀`, then `N t = (ν * CR' t + CR'' t) / (ν * f)`. -/
theorem flow_eq_reportedRate_add_deriv_div_of_hasDerivAt {t₀ ν f : ℝ} {i₀ N CR' CR'' : ℝ → ℝ}
    (hν : ν ≠ 0) (hf : f ≠ 0) (hi₀ : IntegrableOn i₀ (Set.Ici 0))
    (hN : ContinuousOn N (Set.Ici t₀))
    (hCR' : ∀ t ≥ t₀, CR' t = f * ν * totalInfected (characteristicDensity t₀ ν i₀ N) t)
    {t : ℝ} (ht : t ≥ t₀) (hCR'' : HasDerivAt CR' (CR'' t) t) :
    N t = (ν * CR' t + CR'' t) / (ν * f) := by
  rw [flow_eq_reportedRate_add_deriv_div hν hf hi₀ hN hCR' ht,
    (hCR''.hasDerivWithinAt (s := Set.Ici t₀)).derivWithin (uniqueDiffOn_Ici t₀ t ht)]

end ReportedCases

end Papers.arxiv_2205_15634
