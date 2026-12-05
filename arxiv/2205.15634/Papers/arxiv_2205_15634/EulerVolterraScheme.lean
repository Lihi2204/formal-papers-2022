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

public import Papers.arxiv_2205_15634.VolterraWellPosedness

import PaperLib.Analysis.IntegralEquation.Volterra.CazenaveScialom
import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Delayed-Step Euler–Volterra Scheme, Global Solvability, and Quantitative Convergence

This module formalizes the delayed-step Euler–Volterra numerical approximation scheme introduced
in Appendix A of Demongeot, Griette, Maday, and Magal (`arXiv:2205.15634v2`) for the
single-cohort Kermack–McKendrick nonlinear Volterra epidemic equation, and proves its global
well-posedness and quantitative $O(\Delta t)$ uniform convergence on compact time horizons:

* **Delayed-step Euler–Volterra scheme and first-step closed form**:
  `IsEulerVolterraApproximation` formalizes equations `(A.1)`–`(A.2)` directly on
  functions $\mathbb{R} \to \mathbb{R}$ via `susceptibleFromFlow` and `reproductionKernel`, together
  with the shifted convolution identity
  `integral_reproductionKernel_euler_eq_shifted` and the exact first-step closed
  form `IsEulerVolterraApproximation.eq_on_first_step` on $[t_0, t_0 + \Delta t]$.
* **Global existence and uniqueness for every step size $\Delta t > 0$**:
  `IsEulerVolterraApproximation.eqOn` proves uniqueness on $[t_0, \infty)$ by
  step-by-step $L^1$ Grönwall induction on $[t_0 + k \Delta t, t_0 + (k + 1) \Delta t]$, and
  `exists_isEulerVolterraApproximation` constructs the unique global continuous
  solution on $[t_0, \infty)$ via prefix-compatible Volterra Neumann series steps with exact
  endpoint matching across step boundaries.
* **Quantitative $O(\Delta t)$ error bound and uniform convergence as $\Delta t \to 0^+$**:
  `exists_eulerVolterra_error_bound` establishes nonnegativity $0 \le N_\Delta(t)$
  and explicit $O(\Delta t)$ uniform error bounds for both the incidence flow $N_\Delta$ and the
  reconstructed susceptible trajectory $S_\Delta$ on $[t_0, T]$ via a continuous stopping-time
  bootstrap from positivity of the exact susceptible population, from which
  `tendstoUniformlyOn_eulerVolterra` deduces uniform convergence on $[t_0, T]$
  along $\mathcal{N}_{>0}(0)$.

## Main declarations

* `IsEulerVolterraApproximation`,
  `isEulerVolterraApproximation_def`,
  `isEulerVolterraApproximation_iff`,
  `IsEulerVolterraApproximation.continuousOn`,
  `IsEulerVolterraApproximation.volterra_eq`.
* `integral_reproductionKernel_euler_eq_shifted`,
  `integral_reproductionKernel_euler_eq_zero_of_le`,
  `IsEulerVolterraApproximation.eq_shifted`,
  `IsEulerVolterraApproximation.eq_on_first_step`.
* `IsEulerVolterraApproximation.eqOn`,
  `exists_isEulerVolterraApproximation`.
* `IsVolterraEpidemicSolution.nonneg`,
  `exists_eulerVolterra_error_bound`,
  `tendstoUniformlyOn_eulerVolterra`.

## Source correspondence

Formalizes Appendix A (`DGMM-Juin-02-2022.tex`,
`arXiv:2205.15634v2`) and its convergence to the single-cohort Volterra model of Section 4:
* `\label{AppendixA}`, equations `\label{A.1}`–`\label{A.2}`:
  `IsEulerVolterraApproximation`, `integral_reproductionKernel_euler_eq_shifted`,
  `IsEulerVolterraApproximation.eq_shifted`, `IsEulerVolterraApproximation.eq_on_first_step`,
  `IsEulerVolterraApproximation.eqOn`, `exists_isEulerVolterraApproximation`.
* Convergence of `\label{A.1}`–`\label{A.2}` to `\label{4.3}` and `\label{2.4}` as
  $\Delta t \to 0^+$: `exists_eulerVolterra_error_bound`, `tendstoUniformlyOn_eulerVolterra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15634

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### 1. Delayed-Step Euler–Volterra Scheme and Shifted Convolution Identities -/

section SchemeDefs

/-- Solution predicate for the delayed-step Euler–Volterra approximation scheme on `[t₀, ∞)` with
step size `Δt`, constant transmission rate `τ`, initial susceptibles `S₀`, removal rate `ν`,
initial single-cohort size `I₀`, and infectiousness profile `β`: `N` is continuous on `[t₀, ∞)` and
satisfies
`N t = τ * S (max (t - Δt) t₀) * (I₀ * Γ (t - t₀) + ∫ a in 0..max (t - Δt - t₀) 0, Γ a * N (t - a))`
for all `t ≥ t₀`, where `S = susceptibleFromFlow t₀ S₀ N` and `Γ = reproductionKernel ν β`. -/
def IsEulerVolterraApproximation (t₀ Δt τ S₀ ν I₀ : ℝ) (β N : ℝ → ℝ) : Prop :=
  ContinuousOn N (Set.Ici t₀) ∧
  ∀ t ≥ t₀,
    N t =
      τ * susceptibleFromFlow t₀ S₀ N (max (t - Δt) t₀) *
        (I₀ * reproductionKernel ν β (t - t₀) +
          ∫ a in 0..max (t - Δt - t₀) 0, reproductionKernel ν β a * N (t - a))

/-- Definitional expansion of `IsEulerVolterraApproximation`. -/
theorem isEulerVolterraApproximation_def (t₀ Δt τ S₀ ν I₀ : ℝ) (β N : ℝ → ℝ) :
    IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β N =
      (ContinuousOn N (Set.Ici t₀) ∧
        ∀ t ≥ t₀,
          N t =
            τ * susceptibleFromFlow t₀ S₀ N (max (t - Δt) t₀) *
              (I₀ * reproductionKernel ν β (t - t₀) +
                ∫ a in 0..max (t - Δt - t₀) 0, reproductionKernel ν β a * N (t - a))) := rfl

@[simp, grind =]
theorem isEulerVolterraApproximation_iff {t₀ Δt τ S₀ ν I₀ : ℝ} {β N : ℝ → ℝ} :
    IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β N ↔
      ContinuousOn N (Set.Ici t₀) ∧
      ∀ t ≥ t₀,
        N t =
          τ * susceptibleFromFlow t₀ S₀ N (max (t - Δt) t₀) *
            (I₀ * reproductionKernel ν β (t - t₀) +
              ∫ a in 0..max (t - Δt - t₀) 0, reproductionKernel ν β a * N (t - a)) := Iff.rfl

/-- Continuity on `[t₀, ∞)` of any solution of `IsEulerVolterraApproximation`. -/
theorem IsEulerVolterraApproximation.continuousOn {t₀ Δt τ S₀ ν I₀ : ℝ} {β N : ℝ → ℝ}
    (h : IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β N) :
    ContinuousOn N (Set.Ici t₀) := h.1

/-- Pointwise delayed-step Volterra identity at `t ≥ t₀` for `IsEulerVolterraApproximation`. -/
theorem IsEulerVolterraApproximation.volterra_eq {t₀ Δt τ S₀ ν I₀ : ℝ} {β N : ℝ → ℝ}
    (h : IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β N) {t : ℝ} (ht : t ≥ t₀) :
    N t =
      τ * susceptibleFromFlow t₀ S₀ N (max (t - Δt) t₀) *
        (I₀ * reproductionKernel ν β (t - t₀) +
          ∫ a in 0..max (t - Δt - t₀) 0, reproductionKernel ν β a * N (t - a)) :=
  h.2 t ht

private lemma sub_max_sub_eq_min_add (t t₀ Δt : ℝ) :
    t - max (t - Δt - t₀) 0 = min t (t₀ + Δt) := by
  by_cases h : t - Δt - t₀ ≤ 0
  · rw [max_eq_right h, sub_zero, min_eq_left (by linarith)]
  · push Not at h
    rw [max_eq_left h.le, min_eq_right (by linarith)]
    ring

/-- Change of variable `s = t - a` rewriting the delayed-step Euler–Volterra convolution integral
`∫ a in 0..max (t - Δt - t₀) 0, reproductionKernel ν β a * N (t - a)` as
`∫ s in min t (t₀ + Δt)..t, reproductionKernel ν β (t - s) * N s`. -/
theorem integral_reproductionKernel_euler_eq_shifted (t₀ Δt ν : ℝ) (β N : ℝ → ℝ) (t : ℝ) :
    (∫ a in 0..max (t - Δt - t₀) 0, reproductionKernel ν β a * N (t - a)) =
      ∫ s in min t (t₀ + Δt)..t, reproductionKernel ν β (t - s) * N s := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun s ↦ reproductionKernel ν β (t - s) * N s) t (a := 0) (b := max (t - Δt - t₀) 0)
  simpa only [sub_sub_cancel, sub_zero, sub_max_sub_eq_min_add] using hcomp

/-- On `(-∞, t₀ + Δt]` (in particular on `[t₀, t₀ + Δt]`), the delayed-step Euler–Volterra
convolution integral vanishes. -/
theorem integral_reproductionKernel_euler_eq_zero_of_le
    {t₀ Δt ν : ℝ} {β N : ℝ → ℝ} {t : ℝ} (ht : t ≤ t₀ + Δt) :
    (∫ a in 0..max (t - Δt - t₀) 0, reproductionKernel ν β a * N (t - a)) = 0 := by
  rw [integral_reproductionKernel_euler_eq_shifted, min_eq_left ht, intervalIntegral.integral_same]

/-- Shifted-variable representation of `IsEulerVolterraApproximation` at `t ≥ t₀`. -/
theorem IsEulerVolterraApproximation.eq_shifted {t₀ Δt τ S₀ ν I₀ : ℝ} {β N : ℝ → ℝ}
    (h : IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β N) {t : ℝ} (ht : t ≥ t₀) :
    N t =
      τ * susceptibleFromFlow t₀ S₀ N (max (t - Δt) t₀) *
        (I₀ * reproductionKernel ν β (t - t₀) +
          ∫ s in min t (t₀ + Δt)..t, reproductionKernel ν β (t - s) * N s) := by
  rw [h.volterra_eq ht, integral_reproductionKernel_euler_eq_shifted]

/-- Closed-form evaluation of any `IsEulerVolterraApproximation` on the first step
`[t₀, t₀ + Δt]`: `N t = τ * S₀ * I₀ * reproductionKernel ν β (t - t₀)`. -/
theorem IsEulerVolterraApproximation.eq_on_first_step {t₀ Δt τ S₀ ν I₀ : ℝ} {β N : ℝ → ℝ}
    (h : IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β N)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ (t₀ + Δt)) :
    N t = τ * S₀ * I₀ * reproductionKernel ν β (t - t₀) := by
  rw [h.volterra_eq ht.1, max_eq_right (by linarith [ht.2] : t - Δt ≤ t₀),
    susceptibleFromFlow_self, integral_reproductionKernel_euler_eq_zero_of_le ht.2, add_zero]
  ring

end SchemeDefs

/-! ### 2. Integrability and Continuity Helpers for Delayed-Step Volterra Integrals -/

section AnalyticHelpers

private lemma conv_exact_eq_shifted (t₀ ν : ℝ) (β u : ℝ → ℝ) (t : ℝ) :
    (∫ a in 0..(t - t₀), reproductionKernel ν β a * u (t - a)) =
      ∫ s in t₀..t, reproductionKernel ν β (t - s) * u s := by
  simpa only [sub_sub_cancel, sub_zero] using intervalIntegral.integral_comp_sub_left
    (fun s ↦ reproductionKernel ν β (t - s) * u s) t (a := 0) (b := t - t₀)

private lemma intervalIntegrable_sub_Icc {a b c d : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hc : c ∈ Set.Icc a b) (hd : d ∈ Set.Icc a b) :
    IntervalIntegrable f volume c d :=
  (hf.mono (uIcc_subset_Icc hc hd)).intervalIntegrable

private lemma integral_tail_le_integral {a b c d : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf_nn : ∀ s ∈ Set.Icc a b, 0 ≤ f s)
    (hc : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (∫ s in c..d, f s) ≤ ∫ s in a..d, f s := by
  have hab : a ≤ b := hc.trans (hcd.trans hdb)
  have hsp := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sub_Icc hf ⟨le_rfl, hab⟩ ⟨hc, hcd.trans hdb⟩)
    (intervalIntegrable_sub_Icc hf ⟨hc, hcd.trans hdb⟩ ⟨hc.trans hcd, hdb⟩)
  have h0 : 0 ≤ ∫ s in a..c, f s := intervalIntegral.integral_nonneg (μ := volume) hc
    fun s hs ↦ hf_nn s ⟨hs.1, hs.2.trans (hcd.trans hdb)⟩
  linarith

private lemma integrableOn_reproductionKernel_Icc_zero (ν R : ℝ) {β : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) :
    IntegrableOn (reproductionKernel ν β) (Set.Icc 0 R) := by
  have hexp : IntegrableOn (fun a : ℝ ↦ Real.exp (-ν * a)) (Set.Icc 0 R) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc
  refine hexp.mono' (((measurable_indicator_reproductionKernel ν hβ).aestronglyMeasurable
    (μ := volume.restrict (Set.Icc 0 R))).congr ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha; exact indicator_of_mem ha.1 _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
    rw [Real.norm_of_nonneg (reproductionKernel_nonneg ν hβ ha.1)]
    exact reproductionKernel_le_exp ν hβ ha.1

private lemma intervalIntegrable_shifted_kernel_mul (ν : ℝ) {t₀ T : ℝ} {β u : ℝ → ℝ}
    (hβ : IsAdmissibleInfectiousness β) (hu : ContinuousOn u (Set.Icc t₀ T))
    {t a b : ℝ} (ht : t ∈ Set.Icc t₀ T) (ha : a ∈ Set.Icc t₀ t) (hb : b ∈ Set.Icc t₀ t) :
    IntervalIntegrable (fun s ↦ reproductionKernel ν β (t - s) * u s) volume a b := by
  have ht₀T : t₀ ≤ T := ht.1.trans ht.2
  let extU : ℝ → ℝ := fun s ↦ u (max t₀ (min T s))
  have hextU : Continuous extU :=
    hu.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun s ↦
      ⟨le_max_left _ _, max_le ht₀T (min_le_left _ _)⟩
  have hcomp_cont : Continuous (fun x : ℝ ↦ extU (t - x)) :=
    hextU.comp (continuous_const.sub continuous_id)
  have hint_a : IntervalIntegrable (fun x ↦ reproductionKernel ν β x * extU (t - x))
      volume (t - b) (t - a) := by
    rw [intervalIntegrable_iff]
    let R : ℝ := max (t - b) (t - a)
    have hsub : uIoc (t - b) (t - a) ⊆ Set.Icc 0 R := fun x hx ↦
      ⟨(le_min (sub_nonneg.mpr hb.2) (sub_nonneg.mpr ha.2)).trans hx.1.le, hx.2⟩
    have hΓ := (integrableOn_reproductionKernel_Icc_zero ν R hβ).mono_set hsub
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcomp_cont.continuousOn (s := Set.Icc 0 R))
    refine (hΓ.norm.const_mul (max M 0)).mono'
      (hΓ.aestronglyMeasurable.mul hcomp_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max M 0)]
    exact mul_le_mul_of_nonneg_left ((hM x (hsub hx)).trans (le_max_left _ _)) (abs_nonneg _)
  have hshift := hint_a.symm.comp_sub_left t
  rw [sub_sub_cancel, sub_sub_cancel] at hshift
  refine hshift.congr fun s hs ↦ ?_
  have hs_mem : s ∈ Set.Icc t₀ T := ⟨(le_min ha.1 hb.1).trans (uIoc_subset_uIcc hs).1,
    (uIoc_subset_uIcc hs).2.trans ((max_le ha.2 hb.2).trans ht.2)⟩
  dsimp only [extU]
  rw [sub_sub_cancel, min_eq_right hs_mem.2, max_eq_right hs_mem.1]

private lemma abs_shifted_conv_le_integral {t₀ T ν c t : ℝ} {β w : ℝ → ℝ}
    (hν : 0 ≤ ν) (hβ : IsAdmissibleInfectiousness β) (hw : ContinuousOn w (Set.Icc t₀ T))
    (ht : t ∈ Set.Icc t₀ T) (hc : c ∈ Set.Icc t₀ t) :
    |∫ s in c..t, reproductionKernel ν β (t - s) * w s| ≤ ∫ s in c..t, |w s| := by
  have hn : |∫ s in c..t, reproductionKernel ν β (t - s) * w s| ≤
      ∫ s in c..t, ‖reproductionKernel ν β (t - s) * w s‖ := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun s ↦ reproductionKernel ν β (t - s) * w s) hc.2
  refine hn.trans (intervalIntegral.integral_mono_on hc.2
    (intervalIntegrable_shifted_kernel_mul ν hβ hw ht hc ⟨ht.1, le_rfl⟩).norm
    (intervalIntegrable_sub_Icc hw.abs ⟨hc.1, hc.2.trans ht.2⟩ ht) fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (reproductionKernel_nonneg ν hβ (sub_nonneg.mpr hs.2))]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (reproductionKernel_le_one hν hβ (sub_nonneg.mpr hs.2))

private lemma continuous_reproductionKernel_max_zero {ν : ℝ} {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici 0)) :
    Continuous (fun x : ℝ ↦ reproductionKernel ν β (max x 0)) := by
  have hβ_max : Continuous (fun x : ℝ ↦ β (max x 0)) :=
    hβ_cont.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  have hexp_max : Continuous (fun x : ℝ ↦ Real.exp (-ν * max x 0)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))
  exact (hexp_max.mul hβ_max).congr fun x ↦ (reproductionKernel_apply ν β (max x 0)).symm

private lemma continuousOn_reproductionKernel_sub {t₀ ν : ℝ} {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici 0)) :
    ContinuousOn (fun t ↦ reproductionKernel ν β (t - t₀)) (Set.Ici t₀) := by
  have hc : Continuous (fun t : ℝ ↦ reproductionKernel ν β (max (t - t₀) 0)) :=
    (continuous_reproductionKernel_max_zero (ν := ν) hβ_cont).comp
      (continuous_id.sub (continuous_const (y := t₀)))
  refine hc.continuousOn.congr fun t ht ↦ ?_
  dsimp only [Function.comp_apply]
  rw [max_eq_left (sub_nonneg.mpr (mem_Ici.mp ht))]

private lemma continuousOn_susceptibleFromFlow_Icc {t₀ a S₀ : ℝ} {u : ℝ → ℝ} (ht₀a : t₀ ≤ a)
    (hu : ContinuousOn u (Set.Icc t₀ a)) :
    ContinuousOn (susceptibleFromFlow t₀ S₀ u) (Set.Icc t₀ a) := by
  let extU : ℝ → ℝ := fun x ↦ u (max t₀ (min a x))
  have hextU : Continuous extU :=
    hu.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun x ↦
      ⟨le_max_left _ _, max_le ht₀a (min_le_left _ _)⟩
  refine ((continuousOn_susceptibleFromFlow (t₀ := t₀) (S₀ := S₀) hextU.continuousOn).mono
    Icc_subset_Ici_self).congr fun t ht ↦ ?_
  rw [susceptibleFromFlow_apply, susceptibleFromFlow_apply]
  congr 1
  refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  rw [uIcc_of_le ht.1] at hσ
  dsimp only [extU]
  rw [min_eq_right (hσ.2.trans ht.2), max_eq_right hσ.1]

private lemma continuousOn_delayed_susceptible_Icc {t₀ a c d Δt S₀ : ℝ} {u : ℝ → ℝ}
    (ht₀a : t₀ ≤ a) (hd : d - Δt ≤ a) (hu : ContinuousOn u (Set.Icc t₀ a)) :
    ContinuousOn (fun t ↦ susceptibleFromFlow t₀ S₀ u (max (t - Δt) t₀)) (Set.Icc c d) :=
  (continuousOn_susceptibleFromFlow_Icc ht₀a hu).comp
    ((continuous_id.sub continuous_const).max continuous_const).continuousOn
    fun _ ht ↦ ⟨le_max_right _ _, max_le (by linarith [ht.2]) ht₀a⟩

private lemma continuousOn_glue_Icc {t₀ a b : ℝ} {u v : ℝ → ℝ} (ht₀a : t₀ ≤ a) (hab : a ≤ b)
    (hu : ContinuousOn u (Set.Icc t₀ a)) (hv : ContinuousOn v (Set.Icc a b)) (hva : v a = u a) :
    ContinuousOn (fun t ↦ if t ≤ a then u t else v t) (Set.Icc t₀ b) := by
  let U₁ : ℝ → ℝ := fun x ↦ u (max t₀ (min a x))
  let U₂ : ℝ → ℝ := fun x ↦ v (max a (min b x))
  have hU₁ : Continuous U₁ :=
    hu.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun x ↦
      ⟨le_max_left _ _, max_le ht₀a (min_le_left _ _)⟩
  have hU₂ : Continuous U₂ :=
    hv.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun x ↦
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hW : Continuous (fun x ↦ U₁ x + U₂ x - u a) := (hU₁.add hU₂).sub continuous_const
  refine hW.continuousOn.congr fun x hx ↦ ?_
  dsimp only [U₁, U₂]
  by_cases hxa : x ≤ a
  · simp only [hxa, ↓reduceIte]
    rw [min_eq_right hxa, max_eq_right hx.1, min_eq_right hx.2, max_eq_left hxa, hva]
    ring
  · simp only [hxa, ↓reduceIte]
    have hax : a ≤ x := le_of_not_ge hxa
    rw [min_eq_left hax, max_eq_right ht₀a, min_eq_right hx.2, max_eq_right hax]
    ring

private lemma abs_susceptible_sub_le_integral_Icc {t₀ T S₀ : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ (Set.Icc t₀ T)) (hu₂ : ContinuousOn u₂ (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    |susceptibleFromFlow t₀ S₀ u₁ t - susceptibleFromFlow t₀ S₀ u₂ t| ≤
      ∫ s in t₀..t, |u₁ s - u₂ s| := by
  have hint₁ := intervalIntegrable_sub_Icc hu₁ ⟨le_rfl, ht.1.trans ht.2⟩ ht
  have hint₂ := intervalIntegrable_sub_Icc hu₂ ⟨le_rfl, ht.1.trans ht.2⟩ ht
  rw [susceptibleFromFlow_apply, susceptibleFromFlow_apply,
    show (S₀ - ∫ σ in t₀..t, u₁ σ) - (S₀ - ∫ σ in t₀..t, u₂ σ) =
      -(∫ σ in t₀..t, (u₁ σ - u₂ σ)) by rw [intervalIntegral.integral_sub hint₁ hint₂]; ring,
    abs_neg]
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm (f := fun σ ↦ u₁ σ - u₂ σ) ht.1

end AnalyticHelpers

/-! ### 3. Global Uniqueness and Stepwise Existence on `[t₀, ∞)` for `Δt > 0` -/

section GlobalWellPosedness

/-- Global uniqueness of continuous solutions to `IsEulerVolterraApproximation` on `[t₀, ∞)` for
every positive step size `Δt > 0`, `ν ≥ 0`, and admissible infectiousness profile `β`. -/
theorem IsEulerVolterraApproximation.eqOn {t₀ Δt τ S₀ ν I₀ : ℝ} {β N₁ N₂ : ℝ → ℝ}
    (h₁ : IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β N₁)
    (h₂ : IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β N₂)
    (hΔt : 0 < Δt) (hν : 0 ≤ ν) (hβ : IsAdmissibleInfectiousness β) :
    Set.EqOn N₁ N₂ (Set.Ici t₀) := by
  have hstep : ∀ k : ℕ, ∀ t ∈ Set.Icc t₀ (t₀ + ((k : ℝ) + 1) * Δt), N₁ t = N₂ t := by
    intro k; induction k with
    | zero =>
      intro t ht
      have ht' : t ∈ Set.Icc t₀ (t₀ + Δt) := by simpa using ht
      rw [h₁.eq_on_first_step ht', h₂.eq_on_first_step ht']
    | succ k ih =>
      let a : ℝ := t₀ + ((k : ℝ) + 1) * Δt
      let b : ℝ := t₀ + (((k + 1 : ℕ) : ℝ) + 1) * Δt
      have ht₀1 : t₀ + Δt ≤ a := by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have ht₀a : t₀ ≤ a := by linarith
      have hba : b - Δt ≤ a := by dsimp [a, b]; push_cast; linarith
      have hN₁_b : ContinuousOn N₁ (Set.Icc t₀ b) := h₁.continuousOn.mono Icc_subset_Ici_self
      have hN₂_b : ContinuousOn N₂ (Set.Icc t₀ b) := h₂.continuousOn.mono Icc_subset_Ici_self
      let g : ℝ → ℝ := fun t ↦ τ * susceptibleFromFlow t₀ S₀ N₁ (max (t - Δt) t₀)
      have hg_cont : ContinuousOn g (Set.Icc a b) :=
        continuousOn_const.mul (continuousOn_delayed_susceptible_Icc ht₀a hba
          (h₁.continuousOn.mono Icc_subset_Ici_self))
      obtain ⟨Mg_raw, hMg_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
      let Mg : ℝ := max Mg_raw 0
      have hMg_nn : 0 ≤ Mg := le_max_right _ _
      have hg_le : ∀ t ∈ Set.Icc a b, |g t| ≤ Mg := fun t ht ↦
        (by simpa only [Real.norm_eq_abs] using hMg_raw t ht : |g t| ≤ Mg_raw).trans
          (le_max_left _ _)
      have hineq : ∀ t ∈ Set.Icc a b,
          |N₁ t - N₂ t| ≤ 0 + Mg * ∫ s in a..t, |N₁ s - N₂ s| := fun t ht ↦ by
        have ht_Icc : t ∈ Set.Icc t₀ b := ⟨ht₀a.trans ht.1, ht.2⟩
        have hu_mem : max (t - Δt) t₀ ∈ Set.Icc t₀ a :=
          ⟨le_max_right _ _, max_le (by linarith [ht.2, hba]) ht₀a⟩
        have hS_eq : susceptibleFromFlow t₀ S₀ N₁ (max (t - Δt) t₀) =
            susceptibleFromFlow t₀ S₀ N₂ (max (t - Δt) t₀) := by
          rw [susceptibleFromFlow_apply, susceptibleFromFlow_apply]
          congr 1
          refine intervalIntegral.integral_congr fun σ hσ ↦ ih σ ?_
          rw [uIcc_of_le hu_mem.1] at hσ
          exact ⟨hσ.1, hσ.2.trans hu_mem.2⟩
        have ht1_mem : t₀ + Δt ∈ Set.Icc t₀ t := ⟨by linarith, ht₀1.trans ht.1⟩
        have ha_mem : a ∈ Set.Icc t₀ t := ⟨ht₀a, ht.1⟩
        have ht_self : t ∈ Set.Icc t₀ t := ⟨ht₀a.trans ht.1, le_rfl⟩
        have hsplit₁ := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_shifted_kernel_mul ν hβ hN₁_b ht_Icc ht1_mem ha_mem)
          (intervalIntegrable_shifted_kernel_mul ν hβ hN₁_b ht_Icc ha_mem ht_self)
        have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_shifted_kernel_mul ν hβ hN₂_b ht_Icc ht1_mem ha_mem)
          (intervalIntegrable_shifted_kernel_mul ν hβ hN₂_b ht_Icc ha_mem ht_self)
        have hpref_eq :
            (∫ s in (t₀ + Δt)..a, reproductionKernel ν β (t - s) * N₁ s) =
              ∫ s in (t₀ + Δt)..a, reproductionKernel ν β (t - s) * N₂ s := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le ht₀1] at hs
          rw [ih s ⟨by linarith [hs.1], hs.2⟩]
        have heq₁ := h₁.eq_shifted (ht₀a.trans ht.1)
        have heq₂ := h₂.eq_shifted (ht₀a.trans ht.1)
        rw [min_eq_right (ht₀1.trans ht.1)] at heq₁ heq₂
        have hdiff_int := intervalIntegral.integral_sub
          (intervalIntegrable_shifted_kernel_mul ν hβ hN₁_b ht_Icc ha_mem ht_self)
          (intervalIntegrable_shifted_kernel_mul ν hβ hN₂_b ht_Icc ha_mem ht_self)
        have hdiff_eq : N₁ t - N₂ t =
            g t * ∫ s in a..t, reproductionKernel ν β (t - s) * (N₁ s - N₂ s) := by
          dsimp only [g]
          rw [heq₁, heq₂, ← hS_eq, ← hsplit₁, ← hsplit₂, hpref_eq]
          simp only [← mul_sub] at hdiff_int
          linarith [mul_add (τ * susceptibleFromFlow t₀ S₀ N₁ (max (t - Δt) t₀))
            (I₀ * reproductionKernel ν β (t - t₀) +
              ∫ s in (t₀ + Δt)..a, reproductionKernel ν β (t - s) * N₂ s)
            (∫ s in a..t, reproductionKernel ν β (t - s) * N₁ s),
            mul_add (τ * susceptibleFromFlow t₀ S₀ N₁ (max (t - Δt) t₀))
            (I₀ * reproductionKernel ν β (t - t₀) +
              ∫ s in (t₀ + Δt)..a, reproductionKernel ν β (t - s) * N₂ s)
            (∫ s in a..t, reproductionKernel ν β (t - s) * N₂ s),
            congrArg (fun x ↦ (τ * susceptibleFromFlow t₀ S₀ N₁ (max (t - Δt) t₀)) * x) hdiff_int]
        rw [hdiff_eq, abs_mul, zero_add]
        exact mul_le_mul (hg_le t ht)
          (abs_shifted_conv_le_integral hν hβ (hN₁_b.sub hN₂_b) ht_Icc ha_mem)
          (abs_nonneg _) hMg_nn
      have hgron := MeasureTheory.le_mul_exp_of_le_add_intervalIntegral_const hMg_nn
        (((hN₁_b.sub hN₂_b).abs).mono (Icc_subset_Icc_left ht₀a)).integrableOn_Icc hineq
      intro t ht
      by_cases hta : t ≤ a
      · exact ih t ⟨ht.1, hta⟩
      · push Not at hta
        have h0 := hgron t ⟨hta.le, ht.2⟩
        rw [zero_mul] at h0
        exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  intro t ht
  have ht₀ : t₀ ≤ t := mem_Ici.mp ht
  let k : ℕ := ⌊(t - t₀) / Δt⌋₊
  have ht_le : t ≤ t₀ + ((k : ℝ) + 1) * Δt := by
    have hmul := (div_lt_iff₀ hΔt).mp (Nat.lt_floor_add_one ((t - t₀) / Δt))
    linarith
  exact hstep k t ⟨ht₀, ht_le⟩

/-- Stepwise Volterra Neumann extension operator advancing a prefix `u` from
`[t₀, t₀ + (k + 1) * Δt]` to `[t₀, t₀ + (k + 2) * Δt]`. -/
private noncomputable def eulerNextStep
    (t₀ Δt τ S₀ ν I₀ : ℝ) (β : ℝ → ℝ) (k : ℕ) (u : ℝ → ℝ) : ℝ → ℝ :=
  let a : ℝ := t₀ + ((k : ℝ) + 1) * Δt
  let g : ℝ → ℝ := fun t ↦ τ * susceptibleFromFlow t₀ S₀ u (max (t - Δt) t₀)
  let f : ℝ → ℝ := fun t ↦
    g t * (I₀ * reproductionKernel ν β (t - t₀) +
      ∫ s in (t₀ + Δt)..a, reproductionKernel ν β (t - s) * u s)
  let K : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t s ↦
    (g t * reproductionKernel ν β (max (t - s) 0)) • ContinuousLinearMap.id ℝ ℝ
  fun t ↦ if t ≤ a then u t else MeasureTheory.volterraNeumannSolution K a f t

/-- Recursive prefix sequence `eulerStepSeq` solving `IsEulerVolterraApproximation` on
`[t₀, t₀ + (k + 1) * Δt]` for each `k : ℕ`. -/
private noncomputable def eulerStepSeq
    (t₀ Δt τ S₀ ν I₀ : ℝ) (β : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t ↦ τ * S₀ * I₀ * reproductionKernel ν β (max (t - t₀) 0)
  | k + 1 => eulerNextStep t₀ Δt τ S₀ ν I₀ β k (eulerStepSeq t₀ Δt τ S₀ ν I₀ β k)

private lemma eulerStepSeq_succ_eq_of_le (t₀ Δt τ S₀ ν I₀ : ℝ) (β : ℝ → ℝ) (k : ℕ)
    {t : ℝ} (ht : t ≤ t₀ + ((k : ℝ) + 1) * Δt) :
    eulerStepSeq t₀ Δt τ S₀ ν I₀ β (k + 1) t = eulerStepSeq t₀ Δt τ S₀ ν I₀ β k t := by
  dsimp [eulerStepSeq, eulerNextStep]
  simp only [ht, ↓reduceIte]

private lemma eulerStepSeq_eq_of_le {t₀ Δt τ S₀ ν I₀ : ℝ} {β : ℝ → ℝ}
    (hΔt : 0 < Δt) {m n : ℕ} (hmn : m ≤ n) {t : ℝ} (ht : t ≤ t₀ + ((m : ℝ) + 1) * Δt) :
    eulerStepSeq t₀ Δt τ S₀ ν I₀ β n t = eulerStepSeq t₀ Δt τ S₀ ν I₀ β m t := by
  induction hmn with
  | refl => rfl
  | @step l hml ih =>
    have hml_real : (m : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hml
    have htl : t ≤ t₀ + ((l : ℝ) + 1) * Δt := by nlinarith
    rw [eulerStepSeq_succ_eq_of_le _ _ _ _ _ _ _ l htl, ih]

private lemma eulerStepSeq_spec (ν : ℝ) {t₀ Δt τ S₀ I₀ : ℝ} {β : ℝ → ℝ}
    (hΔt : 0 < Δt) (hβ : IsAdmissibleInfectiousness β) (hβ_cont : ContinuousOn β (Set.Ici 0)) :
    ∀ k : ℕ,
      ContinuousOn (eulerStepSeq t₀ Δt τ S₀ ν I₀ β k)
        (Set.Icc t₀ (t₀ + ((k : ℝ) + 1) * Δt)) ∧
      ∀ t ∈ Set.Icc t₀ (t₀ + ((k : ℝ) + 1) * Δt),
        eulerStepSeq t₀ Δt τ S₀ ν I₀ β k t =
          τ * susceptibleFromFlow t₀ S₀ (eulerStepSeq t₀ Δt τ S₀ ν I₀ β k) (max (t - Δt) t₀) *
            (I₀ * reproductionKernel ν β (t - t₀) +
              ∫ s in min t (t₀ + Δt)..t,
                reproductionKernel ν β (t - s) * eulerStepSeq t₀ Δt τ S₀ ν I₀ β k s) := by
  have hΓ_max : Continuous (fun x : ℝ ↦ reproductionKernel ν β (max x 0)) :=
    continuous_reproductionKernel_max_zero hβ_cont
  intro k; induction k with
  | zero =>
    refine ⟨?_, fun t ht ↦ ?_⟩
    · exact (continuous_const.mul
        (hΓ_max.comp (continuous_id.sub continuous_const))).continuousOn
    · have ht' : t ≤ t₀ + Δt := by simpa using ht.2
      dsimp only [eulerStepSeq]
      rw [max_eq_left (sub_nonneg.mpr ht.1), max_eq_right (by linarith : t - Δt ≤ t₀),
        susceptibleFromFlow_self, min_eq_left ht', intervalIntegral.integral_same, add_zero]
      ring
  | succ k ih =>
    rcases ih with ⟨hu_cont, hu_eq⟩
    let u : ℝ → ℝ := eulerStepSeq t₀ Δt τ S₀ ν I₀ β k
    let a : ℝ := t₀ + ((k : ℝ) + 1) * Δt
    let b : ℝ := t₀ + (((k + 1 : ℕ) : ℝ) + 1) * Δt
    have ht₀1 : t₀ + Δt ≤ a := by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have ht₀a : t₀ ≤ a := by linarith
    have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
    have hba : b - Δt ≤ a := by dsimp [a, b]; push_cast; linarith
    let g : ℝ → ℝ := fun t ↦ τ * susceptibleFromFlow t₀ S₀ u (max (t - Δt) t₀)
    let f : ℝ → ℝ := fun t ↦
      g t * (I₀ * reproductionKernel ν β (t - t₀) +
        ∫ s in (t₀ + Δt)..a, reproductionKernel ν β (t - s) * u s)
    let K : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t s ↦
      (g t * reproductionKernel ν β (max (t - s) 0)) • ContinuousLinearMap.id ℝ ℝ
    let v : ℝ → ℝ := MeasureTheory.volterraNeumannSolution K a f
    have hg_cont : ContinuousOn g (Set.Icc a b) :=
      continuousOn_const.mul (continuousOn_delayed_susceptible_Icc ht₀a hba hu_cont)
    have hhist_cont : ContinuousOn
        (fun t ↦ ∫ s in (t₀ + Δt)..a, reproductionKernel ν β (t - s) * u s) (Set.Icc a b) := by
      let extU : ℝ → ℝ := fun s ↦ u (max (t₀ + Δt) (min a s))
      have hextU : Continuous extU :=
        (hu_cont.mono (Icc_subset_Icc_left (by linarith))).comp_continuous
          (continuous_const.max (continuous_const.min continuous_id)) fun s ↦
            ⟨le_max_left _ _, max_le ht₀1 (min_le_left _ _)⟩
      let G : ℝ → ℝ → ℝ := fun t s ↦ reproductionKernel ν β (max (t - s) 0) * extU s
      have hG : Continuous G.uncurry :=
        (hΓ_max.comp (continuous_fst.sub continuous_snd)).mul (hextU.comp continuous_snd)
      have hparam : Continuous (fun t ↦ ∫ s in (t₀ + Δt)..a, G t s) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_const
      refine hparam.continuousOn.congr fun t ht ↦ intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht₀1] at hs
      dsimp only [G, extU]
      rw [max_eq_left (by linarith [ht.1, hs.2] : 0 ≤ t - s), min_eq_right hs.2, max_eq_right hs.1]
    have hload_cont : ContinuousOn (fun t ↦ I₀ * reproductionKernel ν β (t - t₀))
        (Set.Icc a b) :=
      (continuousOn_const.mul
        (continuousOn_reproductionKernel_sub (t₀ := t₀) (ν := ν) hβ_cont)).mono
          (fun _ ht ↦ ht₀a.trans ht.1)
    have hf_cont : ContinuousOn f (Set.Icc a b) := hg_cont.mul (hload_cont.add hhist_cont)
    have hK_cont : ContinuousOn K.uncurry (Set.Icc a b ×ˢ Set.Icc a b) := by
      have hg_fst : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1) (Set.Icc a b ×ˢ Set.Icc a b) :=
        hg_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
      have hΓ_diff : ContinuousOn (fun p : ℝ × ℝ ↦ reproductionKernel ν β (max (p.1 - p.2) 0))
          (Set.Icc a b ×ˢ Set.Icc a b) :=
        (hΓ_max.comp (continuous_fst.sub continuous_snd)).continuousOn
      exact (hg_fst.mul hΓ_diff).smul continuousOn_const
    have hv_sol :=
      MeasureTheory.isVolterraSecondKindSolutionOn_volterraNeumannSolution hab hK_cont hf_cont
    have hva : v a = u a := by
      dsimp only [v, f, g]
      rw [MeasureTheory.volterraNeumannSolution_same]
      have hua := hu_eq a ⟨ht₀a, le_rfl⟩
      rw [min_eq_right ht₀1] at hua
      exact hua.symm
    let u' : ℝ → ℝ := eulerStepSeq t₀ Δt τ S₀ ν I₀ β (k + 1)
    have hu'_def : ∀ t, u' t = if t ≤ a then u t else v t := fun _ ↦ rfl
    have hu'_on_left : ∀ s ≤ a, u' s = u s := fun _ hs ↦
      eulerStepSeq_succ_eq_of_le _ _ _ _ _ _ _ k hs
    have hu'_on_right : ∀ t ∈ Set.Icc a b, u' t = v t := fun t ht ↦ by
      rw [hu'_def]
      rcases eq_or_lt_of_le ht.1 with hEq | hgt
      · rw [← hEq]; simp only [le_rfl, ↓reduceIte, hva]
      · simp only [not_le.mpr hgt, ↓reduceIte]
    have hu'_cont : ContinuousOn u' (Set.Icc t₀ b) :=
      continuousOn_glue_Icc ht₀a hab hu_cont hv_sol.1 hva
    refine ⟨hu'_cont, fun t ht ↦ ?_⟩
    change u' t = τ * susceptibleFromFlow t₀ S₀ u' (max (t - Δt) t₀) *
      (I₀ * reproductionKernel ν β (t - t₀) +
        ∫ s in min t (t₀ + Δt)..t, reproductionKernel ν β (t - s) * u' s)
    by_cases hta : t ≤ a
    · have hS_eq : susceptibleFromFlow t₀ S₀ u' (max (t - Δt) t₀) =
          susceptibleFromFlow t₀ S₀ u (max (t - Δt) t₀) := by
        rw [susceptibleFromFlow_apply, susceptibleFromFlow_apply]
        congr 1
        refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
        rw [uIcc_of_le (le_max_right (t - Δt) t₀)] at hσ
        exact hu'_on_left σ (hσ.2.trans (max_le (by linarith) ht₀a))
      have hint_eq :
          (∫ s in min t (t₀ + Δt)..t, reproductionKernel ν β (t - s) * u' s) =
            ∫ s in min t (t₀ + Δt)..t, reproductionKernel ν β (t - s) * u s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (min_le_left t (t₀ + Δt))] at hs
        rw [hu'_on_left s (hs.2.trans hta)]
      rw [hu'_on_left t hta, hS_eq, hint_eq]
      exact hu_eq t ⟨ht.1, hta⟩
    · push Not at hta
      have ht_ab : t ∈ Set.Icc a b := ⟨hta.le, ht.2⟩
      have hu_mem : max (t - Δt) t₀ ∈ Set.Icc t₀ a :=
        ⟨le_max_right _ _, max_le (by linarith [ht.2, hba]) ht₀a⟩
      have hS_eq : susceptibleFromFlow t₀ S₀ u' (max (t - Δt) t₀) =
          susceptibleFromFlow t₀ S₀ u (max (t - Δt) t₀) := by
        rw [susceptibleFromFlow_apply, susceptibleFromFlow_apply]
        congr 1
        refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
        rw [uIcc_of_le hu_mem.1] at hσ
        exact hu'_on_left σ (hσ.2.trans hu_mem.2)
      have hv_eq_t : v t = f t + MeasureTheory.volterraOp K a v t :=
        eq_add_of_sub_eq (hv_sol.2 t ht_ab)
      have hv_op_eq : MeasureTheory.volterraOp K a v t =
          g t * ∫ s in a..t, reproductionKernel ν β (t - s) * u' s := by
        rw [MeasureTheory.volterraOp_apply, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hta.le] at hs
        dsimp only [K]
        rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          max_eq_left (sub_nonneg.mpr hs.2), hu'_on_right s ⟨hs.1, hs.2.trans ht.2⟩, mul_assoc]
      have hpref_eq :
          (∫ s in (t₀ + Δt)..a, reproductionKernel ν β (t - s) * u s) =
            ∫ s in (t₀ + Δt)..a, reproductionKernel ν β (t - s) * u' s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht₀1] at hs
        rw [hu'_on_left s hs.2]
      have ht_Icc : t ∈ Set.Icc t₀ b := ⟨ht.1, ht.2⟩
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_shifted_kernel_mul ν hβ hu'_cont ht_Icc ⟨by linarith, ht₀1.trans hta.le⟩
          ⟨ht₀a, hta.le⟩)
        (intervalIntegrable_shifted_kernel_mul ν hβ hu'_cont ht_Icc ⟨ht₀a, hta.le⟩ ⟨ht.1, le_rfl⟩)
      rw [hu'_on_right t ht_ab, hv_eq_t, hv_op_eq]
      dsimp only [f]
      rw [hpref_eq, ← mul_add, add_assoc, hsplit, min_eq_right (ht₀1.trans hta.le)]
      dsimp only [g]
      rw [hS_eq]

/-- Global existence and uniqueness on `[t₀, ∞)` for `IsEulerVolterraApproximation`: for every step
size `Δt > 0`, `ν ≥ 0`, admissible `β` that is continuous on `[0, ∞)`, and arbitrary
`t₀ τ S₀ I₀ : ℝ`, there exists a global continuous solution `N` on `[t₀, ∞)`, unique on
`[t₀, ∞)`. -/
theorem exists_isEulerVolterraApproximation (t₀ τ S₀ I₀ : ℝ) {Δt ν : ℝ} {β : ℝ → ℝ}
    (hΔt : 0 < Δt) (hν : 0 ≤ ν) (hβ : IsAdmissibleInfectiousness β)
    (hβ_cont : ContinuousOn β (Set.Ici 0)) :
    ∃ N : ℝ → ℝ,
      IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β N ∧
      ∀ N', IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β N' → Set.EqOn N' N (Set.Ici t₀) := by
  let N : ℝ → ℝ := fun t ↦ eulerStepSeq t₀ Δt τ S₀ ν I₀ β ⌊(t - t₀) / Δt⌋₊ t
  have hspec := eulerStepSeq_spec ν (t₀ := t₀) (τ := τ) (S₀ := S₀) (I₀ := I₀) hΔt hβ hβ_cont
  have hN_eq_step : ∀ (m : ℕ) {t : ℝ}, t ∈ Set.Icc t₀ (t₀ + ((m : ℝ) + 1) * Δt) →
      N t = eulerStepSeq t₀ Δt τ S₀ ν I₀ β m t := by
    intro m t ht
    dsimp only [N]
    let k : ℕ := ⌊(t - t₀) / Δt⌋₊
    have ht_k : t ≤ t₀ + ((k : ℝ) + 1) * Δt := by
      have hmul := (div_lt_iff₀ hΔt).mp (Nat.lt_floor_add_one ((t - t₀) / Δt))
      linarith
    have h1 := eulerStepSeq_eq_of_le (τ := τ) (S₀ := S₀) (ν := ν) (I₀ := I₀) (β := β)
      hΔt (le_max_right m k) ht_k
    have h2 := eulerStepSeq_eq_of_le (τ := τ) (S₀ := S₀) (ν := ν) (I₀ := I₀) (β := β)
      hΔt (le_max_left m k) ht.2
    exact h1.symm.trans h2
  have hN_cont : ContinuousOn N (Set.Ici t₀) := continuousOn_Ici_of_forall_Icc fun T hT ↦ by
    let m : ℕ := ⌊(T - t₀) / Δt⌋₊
    have hT_m : T ≤ t₀ + ((m : ℝ) + 1) * Δt := by
      have hmul := (div_lt_iff₀ hΔt).mp (Nat.lt_floor_add_one ((T - t₀) / Δt))
      linarith
    exact ((hspec m).1.mono (Icc_subset_Icc_right hT_m)).congr fun t ht ↦
      hN_eq_step m ⟨ht.1, ht.2.trans hT_m⟩
  have hsol : IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β N := by
    refine ⟨hN_cont, fun t ht ↦ ?_⟩
    let m : ℕ := ⌊(t - t₀) / Δt⌋₊
    have ht_m : t ≤ t₀ + ((m : ℝ) + 1) * Δt := by
      have hmul := (div_lt_iff₀ hΔt).mp (Nat.lt_floor_add_one ((t - t₀) / Δt))
      linarith
    have ht_mem : t ∈ Set.Icc t₀ (t₀ + ((m : ℝ) + 1) * Δt) := ⟨ht, ht_m⟩
    have hS_eq : susceptibleFromFlow t₀ S₀ N (max (t - Δt) t₀) =
        susceptibleFromFlow t₀ S₀ (eulerStepSeq t₀ Δt τ S₀ ν I₀ β m) (max (t - Δt) t₀) := by
      rw [susceptibleFromFlow_apply, susceptibleFromFlow_apply]
      congr 1
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le (le_max_right (t - Δt) t₀)] at hσ
      exact hN_eq_step m ⟨hσ.1, hσ.2.trans (max_le (by linarith) (by linarith))⟩
    have hint_eq :
        (∫ s in min t (t₀ + Δt)..t, reproductionKernel ν β (t - s) * N s) =
          ∫ s in min t (t₀ + Δt)..t,
            reproductionKernel ν β (t - s) * eulerStepSeq t₀ Δt τ S₀ ν I₀ β m s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (min_le_left t (t₀ + Δt))] at hs
      rw [hN_eq_step m ⟨(le_min ht (by linarith)).trans hs.1, hs.2.trans ht_m⟩]
    rw [integral_reproductionKernel_euler_eq_shifted, hN_eq_step m ht_mem, hS_eq, hint_eq]
    exact (hspec m).2 t ht_mem
  exact ⟨N, hsol, fun _ hN' ↦ hN'.eqOn hsol hΔt hν hβ⟩

end GlobalWellPosedness

/-! ### 4. Quantitative $O(\Delta t)$ Error Bound and Uniform Convergence as `Δt → 0⁺` -/

section Convergence

/-- Nonnegativity on `[t₀, ∞)` of any solution `N` to `IsVolterraEpidemicSolution` under
admissible `τ` and `β`, `0 ≤ S₀`, `0 ≤ ν`, and continuous nonnegative load `Λ` on `[t₀, ∞)`. -/
theorem IsVolterraEpidemicSolution.nonneg {t₀ S₀ ν : ℝ} {τ β Λ N : ℝ → ℝ}
    (hsol : IsVolterraEpidemicSolution t₀ S₀ ν τ β Λ N)
    (hτ : IsAdmissibleTransmission t₀ τ) (hβ : IsAdmissibleInfectiousness β)
    (hS₀ : 0 ≤ S₀) (hν : 0 ≤ ν) (hΛ_cont : ContinuousOn Λ (Set.Ici t₀))
    (hΛ_nn : ∀ t ≥ t₀, 0 ≤ Λ t) {t : ℝ} (ht : t ≥ t₀) :
    0 ≤ N t := by
  obtain ⟨N₀, _, hN₀_nn, _, hN₀_uniq⟩ :=
    exists_isVolterraEpidemicSolution hτ hβ hS₀ hν hΛ_cont hΛ_nn
  exact (hN₀_uniq N hsol ht).symm ▸ hN₀_nn t ht

private lemma euler_nonneg_of_susceptible_nonneg {t₀ t₁ Δt τ S₀ ν I₀ : ℝ} {β N_Δ : ℝ → ℝ}
    (hΔ : IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β N_Δ)
    (hΔt : 0 < Δt) (hτ : 0 ≤ τ) (hI₀ : 0 ≤ I₀) (hν : 0 ≤ ν)
    (hβ : IsAdmissibleInfectiousness β)
    (hS_nn : ∀ s ∈ Set.Icc t₀ t₁, 0 ≤ susceptibleFromFlow t₀ S₀ N_Δ s) :
    ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ N_Δ t := by
  by_cases ht₀₁ : t₁ < t₀
  · intro t ht; linarith [ht.1, ht.2]
  push Not at ht₀₁
  have hN_Icc : ContinuousOn N_Δ (Set.Icc t₀ t₁) := hΔ.continuousOn.mono Icc_subset_Ici_self
  let g : ℝ → ℝ := fun t ↦ τ * susceptibleFromFlow t₀ S₀ N_Δ (max (t - Δt) t₀)
  have hg_cont : ContinuousOn g (Set.Icc t₀ t₁) :=
    continuousOn_const.mul (continuousOn_delayed_susceptible_Icc ht₀₁ (by linarith) hN_Icc)
  have hg_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ g t := fun t ht ↦
    mul_nonneg hτ (hS_nn _ ⟨le_max_right _ _, max_le (by linarith [ht.2]) ht₀₁⟩)
  obtain ⟨Mg_raw, hMg_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  let Mg : ℝ := max Mg_raw 0
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hg_le : ∀ t ∈ Set.Icc t₀ t₁, g t ≤ Mg := fun t ht ↦
    ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hMg_raw t ht)).trans
      (le_max_left _ _)
  let m : ℝ → ℝ := fun s ↦ max (-N_Δ s) 0
  have hm_cont : ContinuousOn m (Set.Icc t₀ t₁) :=
    (continuous_id.neg.max continuous_const).comp_continuousOn hN_Icc
  have hineq : ∀ t ∈ Set.Icc t₀ t₁, m t ≤ 0 + Mg * ∫ s in t₀..t, m s := fun t ht ↦ by
    let v : ℝ := min t (t₀ + Δt)
    have hv_mem : v ∈ Set.Icc t₀ t := ⟨le_min ht.1 (by linarith), min_le_left _ _⟩
    have hconv_le :
        -(∫ s in v..t, reproductionKernel ν β (t - s) * N_Δ s) ≤ ∫ s in t₀..t, m s := by
      rw [← intervalIntegral.integral_neg]
      have h1 : (∫ s in v..t, -(reproductionKernel ν β (t - s) * N_Δ s)) ≤ ∫ s in v..t, m s := by
        refine intervalIntegral.integral_mono_on hv_mem.2
          (intervalIntegrable_shifted_kernel_mul ν hβ hN_Icc ht hv_mem ⟨ht.1, le_rfl⟩).neg
          (intervalIntegrable_sub_Icc hm_cont ⟨hv_mem.1, hv_mem.2.trans ht.2⟩ ht) fun s hs ↦ ?_
        have hΓ0 := reproductionKernel_nonneg ν hβ (sub_nonneg.mpr hs.2)
        have hΓ1 := reproductionKernel_le_one hν hβ (sub_nonneg.mpr hs.2)
        calc -(reproductionKernel ν β (t - s) * N_Δ s)
            = reproductionKernel ν β (t - s) * (-N_Δ s) := by ring
          _ ≤ reproductionKernel ν β (t - s) * m s :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) hΓ0
          _ ≤ m s := mul_le_of_le_one_left (le_max_right _ _) hΓ1
      exact h1.trans (integral_tail_le_integral hm_cont (fun _ _ ↦ le_max_right _ _)
        hv_mem.1 hv_mem.2 ht.2)
    have hm_int_nn : 0 ≤ ∫ s in t₀..t, m s :=
      intervalIntegral.integral_nonneg (μ := volume) ht.1 fun _ _ ↦ le_max_right _ _
    have hneg_le : -N_Δ t ≤ Mg * ∫ s in t₀..t, m s := by
      have hload_nn : 0 ≤ I₀ * reproductionKernel ν β (t - t₀) :=
        mul_nonneg hI₀ (reproductionKernel_nonneg ν hβ (sub_nonneg.mpr ht.1))
      have hbr_le :
          -(I₀ * reproductionKernel ν β (t - t₀) +
              ∫ s in v..t, reproductionKernel ν β (t - s) * N_Δ s) ≤ ∫ s in t₀..t, m s := by
        linarith [hconv_le, hload_nn]
      have hprod : -N_Δ t = g t * -(I₀ * reproductionKernel ν β (t - t₀) +
          ∫ s in v..t, reproductionKernel ν β (t - s) * N_Δ s) := by
        dsimp only [g, v]; rw [hΔ.eq_shifted ht.1]; ring
      rw [hprod]
      exact (mul_le_mul_of_nonneg_left hbr_le (hg_nn t ht)).trans
        (mul_le_mul_of_nonneg_right (hg_le t ht) hm_int_nn)
    rw [zero_add]
    exact max_le hneg_le (mul_nonneg hMg_nn hm_int_nn)
  have hgron := MeasureTheory.le_mul_exp_of_le_add_intervalIntegral_const hMg_nn
    hm_cont.integrableOn_Icc hineq
  intro t ht
  have hm0 := hgron t ht
  rw [zero_mul] at hm0
  linarith [(le_max_left (-N_Δ t) 0).trans hm0]

private lemma euler_upper_bound_of_nonneg {t₀ t₁ T Δt τ S₀ ν I₀ : ℝ} {β N_Δ : ℝ → ℝ}
    (ht₀₁ : t₀ ≤ t₁) (ht₁T : t₁ ≤ T) (hΔt : 0 < Δt)
    (hτ : 0 ≤ τ) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hν : 0 ≤ ν)
    (hβ : IsAdmissibleInfectiousness β)
    (hΔ : IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β N_Δ)
    (hNΔ_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ N_Δ t) :
    ∀ t ∈ Set.Icc t₀ t₁, N_Δ t ≤ τ * S₀ * I₀ * Real.exp ((τ * S₀) * (T - t₀)) := by
  have hNΔ_Icc : ContinuousOn N_Δ (Set.Icc t₀ t₁) := hΔ.continuousOn.mono Icc_subset_Ici_self
  have hSΔ_le : ∀ s ∈ Set.Icc t₀ t₁, susceptibleFromFlow t₀ S₀ N_Δ s ≤ S₀ := fun s hs ↦ by
    rw [susceptibleFromFlow_apply]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hs.1 fun σ hσ ↦
      hNΔ_nn σ ⟨hσ.1, hσ.2.trans hs.2⟩]
  have hineq : ∀ t ∈ Set.Icc t₀ t₁,
      N_Δ t ≤ τ * S₀ * I₀ + (τ * S₀) * ∫ s in t₀..t, N_Δ s := fun t ht ↦ by
    let v : ℝ := min t (t₀ + Δt)
    have hv_mem : v ∈ Set.Icc t₀ t := ⟨le_min ht.1 (by linarith), min_le_left _ _⟩
    have hu_mem : max (t - Δt) t₀ ∈ Set.Icc t₀ t₁ :=
      ⟨le_max_right _ _, max_le (by linarith [ht.2]) ht₀₁⟩
    have hconv_nn : 0 ≤ ∫ s in v..t, reproductionKernel ν β (t - s) * N_Δ s :=
      intervalIntegral.integral_nonneg (μ := volume) hv_mem.2 fun s hs ↦
        mul_nonneg (reproductionKernel_nonneg ν hβ (sub_nonneg.mpr hs.2))
          (hNΔ_nn s ⟨hv_mem.1.trans hs.1, hs.2.trans ht.2⟩)
    have hconv_le : (∫ s in v..t, reproductionKernel ν β (t - s) * N_Δ s) ≤
        ∫ s in t₀..t, N_Δ s := by
      have h1 := intervalIntegral.integral_mono_on hv_mem.2
        (intervalIntegrable_shifted_kernel_mul ν hβ hNΔ_Icc ht hv_mem ⟨ht.1, le_rfl⟩)
        (intervalIntegrable_sub_Icc hNΔ_Icc ⟨hv_mem.1, hv_mem.2.trans ht.2⟩ ht) fun s hs ↦
          mul_le_of_le_one_left (hNΔ_nn s ⟨hv_mem.1.trans hs.1, hs.2.trans ht.2⟩)
            (reproductionKernel_le_one hν hβ (sub_nonneg.mpr hs.2))
      exact h1.trans (integral_tail_le_integral hNΔ_Icc hNΔ_nn hv_mem.1 hv_mem.2 ht.2)
    have hload_nn : 0 ≤ I₀ * reproductionKernel ν β (t - t₀) :=
      mul_nonneg hI₀ (reproductionKernel_nonneg ν hβ (sub_nonneg.mpr ht.1))
    have hload_le : I₀ * reproductionKernel ν β (t - t₀) ≤ I₀ :=
      mul_le_of_le_one_right hI₀ (reproductionKernel_le_one hν hβ (sub_nonneg.mpr ht.1))
    rw [hΔ.eq_shifted ht.1]
    calc τ * susceptibleFromFlow t₀ S₀ N_Δ (max (t - Δt) t₀) *
          (I₀ * reproductionKernel ν β (t - t₀) +
            ∫ s in v..t, reproductionKernel ν β (t - s) * N_Δ s)
        ≤ (τ * S₀) * (I₀ + ∫ s in t₀..t, N_Δ s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hSΔ_le _ hu_mem) hτ)
            (add_le_add hload_le hconv_le) (add_nonneg hload_nn hconv_nn) (mul_nonneg hτ hS₀)
      _ = τ * S₀ * I₀ + (τ * S₀) * ∫ s in t₀..t, N_Δ s := by ring
  have hgron := MeasureTheory.le_mul_exp_of_le_add_intervalIntegral_const
    (mul_nonneg hτ hS₀) hNΔ_Icc.integrableOn_Icc hineq
  exact fun t ht ↦ (hgron t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (ht.2.trans ht₁T) t₀) (mul_nonneg hτ hS₀)))
    (by positivity))

private lemma delayed_susceptible_sub_le {t₀ t₁ T S₀ K_N Δt : ℝ} {N N_Δ : ℝ → ℝ}
    (ht₀₁ : t₀ ≤ t₁) (hK_N : 0 ≤ K_N)
    (hNΔ_Icc : ContinuousOn N_Δ (Set.Icc t₀ t₁)) (hN_Icc₁ : ContinuousOn N (Set.Icc t₀ t₁))
    (hN_nn : ∀ s ≥ t₀, 0 ≤ N s) (hN_le : ∀ s ∈ Set.Icc t₀ T, N s ≤ K_N)
    {t u : ℝ} (ht : t ∈ Set.Icc t₀ t₁) (htT : t ≤ T) (hu_mem : u ∈ Set.Icc t₀ t)
    (htu_le : t - u ≤ Δt) :
    |susceptibleFromFlow t₀ S₀ N_Δ u - susceptibleFromFlow t₀ S₀ N t| ≤
      K_N * Δt + ∫ s in t₀..t, |N_Δ s - N s| := by
  have hu₁ : u ∈ Set.Icc t₀ t₁ := ⟨hu_mem.1, hu_mem.2.trans ht.2⟩
  have h1 : |susceptibleFromFlow t₀ S₀ N_Δ u - susceptibleFromFlow t₀ S₀ N u| ≤
      ∫ s in t₀..t, |N_Δ s - N s| := by
    have h_u := abs_susceptible_sub_le_integral_Icc (S₀ := S₀) hNΔ_Icc hN_Icc₁ hu₁
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_Icc ((hNΔ_Icc.sub hN_Icc₁).abs) ⟨le_rfl, ht₀₁⟩ hu₁)
      (intervalIntegrable_sub_Icc ((hNΔ_Icc.sub hN_Icc₁).abs) hu₁ ht)
    simp only [Pi.sub_apply] at hsp
    have h_ut_nn : 0 ≤ ∫ s in u..t, |N_Δ s - N s| :=
      intervalIntegral.integral_nonneg (μ := volume) hu_mem.2 fun _ _ ↦ abs_nonneg _
    linarith [h_u, hsp, h_ut_nn]
  have h2 : |susceptibleFromFlow t₀ S₀ N u - susceptibleFromFlow t₀ S₀ N t| ≤ K_N * Δt := by
    have hsp_N := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_Icc hN_Icc₁ ⟨le_rfl, ht₀₁⟩ hu₁)
      (intervalIntegrable_sub_Icc hN_Icc₁ hu₁ ht)
    have hsub_eq : susceptibleFromFlow t₀ S₀ N u - susceptibleFromFlow t₀ S₀ N t =
        ∫ s in u..t, N s := by
      rw [susceptibleFromFlow_apply, susceptibleFromFlow_apply]; linarith
    have h_ut_nn : 0 ≤ ∫ s in u..t, N s :=
      intervalIntegral.integral_nonneg (μ := volume) hu_mem.2 fun s hs ↦
        hN_nn s (hu_mem.1.trans hs.1)
    have h_ut_le : (∫ s in u..t, N s) ≤ ∫ _ in u..t, K_N :=
      intervalIntegral.integral_mono_on hu_mem.2
        (intervalIntegrable_sub_Icc hN_Icc₁ hu₁ ht) intervalIntegrable_const
        fun s hs ↦ hN_le s ⟨hu_mem.1.trans hs.1, hs.2.trans htT⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h_ut_le
    rw [hsub_eq, abs_of_nonneg h_ut_nn]
    exact h_ut_le.trans (mul_le_mul_of_nonneg_left htu_le hK_N)
  have htri : |susceptibleFromFlow t₀ S₀ N_Δ u - susceptibleFromFlow t₀ S₀ N t| ≤
      |susceptibleFromFlow t₀ S₀ N_Δ u - susceptibleFromFlow t₀ S₀ N u| +
        |susceptibleFromFlow t₀ S₀ N u - susceptibleFromFlow t₀ S₀ N t| := by
    simpa only [sub_add_sub_cancel] using abs_add_le
      (susceptibleFromFlow t₀ S₀ N_Δ u - susceptibleFromFlow t₀ S₀ N u)
      (susceptibleFromFlow t₀ S₀ N u - susceptibleFromFlow t₀ S₀ N t)
  linarith

private lemma euler_bound_and_error_of_susceptible_nonneg
    {t₀ t₁ T Δt τ S₀ ν I₀ : ℝ} {β N N_Δ : ℝ → ℝ}
    (ht₀₁ : t₀ ≤ t₁) (ht₁T : t₁ ≤ T)
    (hΔt : 0 < Δt) (hτ : 0 ≤ τ) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hν : 0 ≤ ν)
    (hβ : IsAdmissibleInfectiousness β)
    (hN : IsVolterraEpidemicSolution t₀ S₀ ν (fun _ ↦ τ) β
      (fun t ↦ I₀ * reproductionKernel ν β (t - t₀)) N)
    (hN_nn : ∀ t ≥ t₀, 0 ≤ N t)
    (hS_bdd : ∀ t ∈ Set.Icc t₀ T,
      0 ≤ susceptibleFromFlow t₀ S₀ N t ∧ susceptibleFromFlow t₀ S₀ N t ≤ S₀)
    (hN_le : ∀ t ∈ Set.Icc t₀ T, N t ≤ τ * S₀ * I₀ * Real.exp ((τ * S₀) * (T - t₀)))
    (hΔ : IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β N_Δ)
    (hSΔ_nn : ∀ s ∈ Set.Icc t₀ t₁, 0 ≤ susceptibleFromFlow t₀ S₀ N_Δ s) :
    let K_N : ℝ := τ * S₀ * I₀ * Real.exp ((τ * S₀) * (T - t₀))
    let w : ℝ := τ * (I₀ + K_N * (T - t₀)) + τ * S₀
    let C : ℝ := w * K_N * Real.exp (w * (T - t₀))
    (∀ t ∈ Set.Icc t₀ t₁, 0 ≤ N_Δ t) ∧
    (∀ t ∈ Set.Icc t₀ t₁, |N_Δ t - N t| ≤ C * Δt) ∧
    (∀ t ∈ Set.Icc t₀ t₁,
      |susceptibleFromFlow t₀ S₀ N_Δ t - susceptibleFromFlow t₀ S₀ N t| ≤
        C * (T - t₀) * Δt) := by
  intro K_N w C
  have ht₀T : t₀ ≤ T := ht₀₁.trans ht₁T
  have hT_nn : 0 ≤ T - t₀ := sub_nonneg.mpr ht₀T
  have hK_N_nn : 0 ≤ K_N := by positivity
  let MA : ℝ := I₀ + K_N * (T - t₀)
  have hw_nn : 0 ≤ w := by positivity
  have hC_nn : 0 ≤ C := by positivity
  have hNΔ_nn := euler_nonneg_of_susceptible_nonneg hΔ hΔt hτ hI₀ hν hβ hSΔ_nn
  have hNΔ_le := euler_upper_bound_of_nonneg ht₀₁ ht₁T hΔt hτ hS₀ hI₀ hν hβ hΔ hNΔ_nn
  have hNΔ_Icc : ContinuousOn N_Δ (Set.Icc t₀ t₁) := hΔ.continuousOn.mono Icc_subset_Ici_self
  have hN_Icc₁ : ContinuousOn N (Set.Icc t₀ t₁) := hN.1.mono Icc_subset_Ici_self
  have hN_Icc : ContinuousOn N (Set.Icc t₀ T) := hN.1.mono Icc_subset_Ici_self
  have herr_ineq : ∀ t ∈ Set.Icc t₀ t₁,
      |N_Δ t - N t| ≤ w * K_N * Δt + w * ∫ s in t₀..t, |N_Δ s - N s| := fun t ht ↦ by
    have ht_T : t ∈ Set.Icc t₀ T := ⟨ht.1, ht.2.trans ht₁T⟩
    let u : ℝ := max (t - Δt) t₀
    let v : ℝ := min t (t₀ + Δt)
    have hu_mem : u ∈ Set.Icc t₀ t := ⟨le_max_right _ _, max_le (by linarith) ht.1⟩
    have htu_le : t - u ≤ Δt := by dsimp [u]; linarith [le_max_left (t - Δt) t₀]
    have hv_mem : v ∈ Set.Icc t₀ t := ⟨le_min ht.1 (by linarith), min_le_left _ _⟩
    have hvt_le : v - t₀ ≤ Δt := by dsimp [v]; linarith [min_le_right t (t₀ + Δt)]
    have ht_self : t ∈ Set.Icc t₀ t := ⟨ht.1, le_rfl⟩
    let Λ_t : ℝ := I₀ * reproductionKernel ν β (t - t₀)
    let I_Δ : ℝ := ∫ s in v..t, reproductionKernel ν β (t - s) * N_Δ s
    let I_ex : ℝ := ∫ s in t₀..t, reproductionKernel ν β (t - s) * N s
    have hsplit_alg : N_Δ t - N t =
        τ * (susceptibleFromFlow t₀ S₀ N_Δ u - susceptibleFromFlow t₀ S₀ N t) * (Λ_t + I_Δ) +
          τ * susceptibleFromFlow t₀ S₀ N t * (I_Δ - I_ex) := by
      rw [hΔ.eq_shifted ht.1, (isVolterraEpidemicSolution_iff.mp hN).2 t ht.1,
        conv_exact_eq_shifted]; ring
    have hA_nn : 0 ≤ Λ_t + I_Δ := add_nonneg
      (mul_nonneg hI₀ (reproductionKernel_nonneg ν hβ (sub_nonneg.mpr ht.1)))
      (intervalIntegral.integral_nonneg (μ := volume) hv_mem.2 fun s hs ↦
        mul_nonneg (reproductionKernel_nonneg ν hβ (sub_nonneg.mpr hs.2))
          (hNΔ_nn s ⟨hv_mem.1.trans hs.1, hs.2.trans ht.2⟩))
    have hA_le : Λ_t + I_Δ ≤ MA := by
      have hload_le : Λ_t ≤ I₀ :=
        mul_le_of_le_one_right hI₀ (reproductionKernel_le_one hν hβ (sub_nonneg.mpr ht.1))
      have hconv_le : I_Δ ≤ ∫ _ in v..t, K_N :=
        intervalIntegral.integral_mono_on hv_mem.2
          (intervalIntegrable_shifted_kernel_mul ν hβ hNΔ_Icc ht hv_mem ht_self)
          intervalIntegrable_const fun s hs ↦
            (mul_le_of_le_one_left (hNΔ_nn s ⟨hv_mem.1.trans hs.1, hs.2.trans ht.2⟩)
              (reproductionKernel_le_one hν hβ (sub_nonneg.mpr hs.2))).trans
              (hNΔ_le s ⟨hv_mem.1.trans hs.1, hs.2.trans ht.2⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hconv_le
      dsimp only [MA]
      linarith [hload_le, hconv_le,
        mul_le_mul_of_nonneg_left (show t - v ≤ T - t₀ by linarith [hv_mem.1, ht_T.2]) hK_N_nn]
    have hS_diff := delayed_susceptible_sub_le (S₀ := S₀) ht₀₁ hK_N_nn hNΔ_Icc hN_Icc₁ hN_nn
      hN_le ht ht_T.2 hu_mem htu_le
    have hI_diff : |I_Δ - I_ex| ≤ K_N * Δt + ∫ s in t₀..t, |N_Δ s - N s| := by
      have hint_N_0v := intervalIntegrable_shifted_kernel_mul ν hβ hN_Icc ht_T
        ⟨le_rfl, ht.1⟩ hv_mem
      have hint_N_vt := intervalIntegrable_shifted_kernel_mul ν hβ hN_Icc ht_T hv_mem ht_self
      have hint_Δ_vt := intervalIntegrable_shifted_kernel_mul ν hβ hNΔ_Icc ht hv_mem ht_self
      have hsp_I := intervalIntegral.integral_add_adjacent_intervals hint_N_0v hint_N_vt
      have hsub_vt := intervalIntegral.integral_sub hint_Δ_vt hint_N_vt
      simp only [← mul_sub] at hsub_vt
      have hI_eq : I_Δ - I_ex =
          -(∫ s in t₀..v, reproductionKernel ν β (t - s) * N s) +
            ∫ s in v..t, reproductionKernel ν β (t - s) * (N_Δ s - N s) := by
        dsimp only [I_Δ, I_ex]; linarith [hsp_I, hsub_vt]
      have h_0v_nn : 0 ≤ ∫ s in t₀..v, reproductionKernel ν β (t - s) * N s :=
        intervalIntegral.integral_nonneg (μ := volume) hv_mem.1 fun s hs ↦
          mul_nonneg (reproductionKernel_nonneg ν hβ (by linarith [hs.2, hv_mem.2]))
            (hN_nn s hs.1)
      have h_0v_le : (∫ s in t₀..v, reproductionKernel ν β (t - s) * N s) ≤ K_N * Δt := by
        have hm := intervalIntegral.integral_mono_on hv_mem.1 hint_N_0v intervalIntegrable_const
          (f := fun s ↦ reproductionKernel ν β (t - s) * N s) (g := fun _ ↦ K_N) fun s hs ↦
            (mul_le_of_le_one_left (hN_nn s hs.1)
              (reproductionKernel_le_one hν hβ (by linarith [hs.2, hv_mem.2]))).trans
              (hN_le s ⟨hs.1, hs.2.trans (hv_mem.2.trans ht_T.2)⟩)
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hm
        exact hm.trans (mul_le_mul_of_nonneg_left hvt_le hK_N_nn)
      have h_vt_le :
          |∫ s in v..t, reproductionKernel ν β (t - s) * (N_Δ s - N s)| ≤
            ∫ s in t₀..t, |N_Δ s - N s| := by
        have hv_bd := abs_shifted_conv_le_integral hν hβ (hNΔ_Icc.sub hN_Icc₁) ht hv_mem
        simp only [Pi.sub_apply] at hv_bd
        exact hv_bd.trans (integral_tail_le_integral ((hNΔ_Icc.sub hN_Icc₁).abs)
          (fun _ _ ↦ abs_nonneg _) hv_mem.1 hv_mem.2 ht.2)
      rw [hI_eq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg h_0v_nn]
      linarith
    have hp1 : |τ * (susceptibleFromFlow t₀ S₀ N_Δ u - susceptibleFromFlow t₀ S₀ N t) *
        (Λ_t + I_Δ)| ≤ τ * MA * (K_N * Δt + ∫ s in t₀..t, |N_Δ s - N s|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hτ, abs_of_nonneg hA_nn]
      calc τ * |susceptibleFromFlow t₀ S₀ N_Δ u - susceptibleFromFlow t₀ S₀ N t| * (Λ_t + I_Δ)
          ≤ (τ * (K_N * Δt + ∫ s in t₀..t, |N_Δ s - N s|)) * MA :=
            mul_le_mul (mul_le_mul_of_nonneg_left hS_diff hτ) hA_le hA_nn
              (mul_nonneg hτ ((abs_nonneg _).trans hS_diff))
        _ = τ * MA * (K_N * Δt + ∫ s in t₀..t, |N_Δ s - N s|) := by ring
    have hp2 : |τ * susceptibleFromFlow t₀ S₀ N t * (I_Δ - I_ex)| ≤
        τ * S₀ * (K_N * Δt + ∫ s in t₀..t, |N_Δ s - N s|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hτ, abs_of_nonneg (hS_bdd t ht_T).1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hS_bdd t ht_T).2 hτ) hI_diff (abs_nonneg _)
        (mul_nonneg hτ hS₀)
    rw [hsplit_alg]
    refine (abs_add_le _ _).trans ?_
    dsimp only [w, MA] at hp1 ⊢
    linarith [hp1, hp2]
  have hgron := MeasureTheory.le_mul_exp_of_le_add_intervalIntegral_const hw_nn
    ((hNΔ_Icc.sub hN_Icc₁).abs).integrableOn_Icc herr_ineq
  have hN_err : ∀ t ∈ Set.Icc t₀ t₁, |N_Δ t - N t| ≤ C * Δt := fun t ht ↦ by
    refine (hgron t ht).trans ?_
    calc w * K_N * Δt * Real.exp (w * (t - t₀))
        ≤ w * K_N * Δt * Real.exp (w * (T - t₀)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (sub_le_sub_right (ht.2.trans ht₁T) t₀) hw_nn))
            (by positivity)
      _ = C * Δt := by dsimp [C]; ring
  have hS_err : ∀ t ∈ Set.Icc t₀ t₁,
      |susceptibleFromFlow t₀ S₀ N_Δ t - susceptibleFromFlow t₀ S₀ N t| ≤
        C * (T - t₀) * Δt := fun t ht ↦ by
    have h1 := abs_susceptible_sub_le_integral_Icc (S₀ := S₀) hNΔ_Icc hN_Icc₁ ht
    have h2 := intervalIntegral.integral_mono_on ht.1
      (intervalIntegrable_sub_Icc ((hNΔ_Icc.sub hN_Icc₁).abs) ⟨le_rfl, ht₀₁⟩ ht)
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ C * Δt) volume t₀ t)
      fun s hs ↦ hN_err s ⟨hs.1, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h2
    refine (h1.trans h2).trans ?_
    calc C * Δt * (t - t₀) ≤ C * Δt * (T - t₀) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right (ht.2.trans ht₁T) t₀) (by positivity)
      _ = C * (T - t₀) * Δt := by ring
  exact ⟨hNΔ_nn, hN_err, hS_err⟩

/-- Quantitative $O(\Delta t)$ error bound and nonnegativity on `[t₀, T]` for
`IsEulerVolterraApproximation` relative to any exact single-cohort nonlinear Volterra solution `N`:
there exist a step-size threshold `Δ₀ > 0` and an error constant `C ≥ 0` such that for all
`Δt ∈ (0, Δ₀]`, every solution `N_Δ` of `IsEulerVolterraApproximation` is nonnegative on `[t₀, T]`
and satisfies `|N_Δ t - N t| ≤ C * Δt` and
`|susceptibleFromFlow t₀ S₀ N_Δ t - susceptibleFromFlow t₀ S₀ N t| ≤ C * (T - t₀) * Δt` on
`[t₀, T]`. -/
theorem exists_eulerVolterra_error_bound {t₀ T τ S₀ I₀ ν : ℝ} {β N : ℝ → ℝ}
    (ht₀T : t₀ ≤ T) (hτ : 0 ≤ τ) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hν : 0 ≤ ν)
    (hβ : IsAdmissibleInfectiousness β) (hβ_cont : ContinuousOn β (Set.Ici 0))
    (hN : IsVolterraEpidemicSolution t₀ S₀ ν (fun _ ↦ τ) β
      (fun t ↦ I₀ * reproductionKernel ν β (t - t₀)) N) :
    ∃ Δ₀ > 0, ∃ C ≥ 0, ∀ {Δt : ℝ} {N_Δ : ℝ → ℝ},
      Δt ∈ Set.Ioc 0 Δ₀ →
      IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β N_Δ →
      (∀ t ∈ Set.Icc t₀ T, 0 ≤ N_Δ t) ∧
      (∀ t ∈ Set.Icc t₀ T, |N_Δ t - N t| ≤ C * Δt) ∧
      (∀ t ∈ Set.Icc t₀ T,
        |susceptibleFromFlow t₀ S₀ N_Δ t - susceptibleFromFlow t₀ S₀ N t| ≤
          C * (T - t₀) * Δt) := by
  let Λ : ℝ → ℝ := fun t ↦ I₀ * reproductionKernel ν β (t - t₀)
  have hΛ_cont : ContinuousOn Λ (Set.Ici t₀) :=
    continuousOn_const.mul (continuousOn_reproductionKernel_sub hβ_cont)
  have hΛ_nn : ∀ t ≥ t₀, 0 ≤ Λ t := fun t ht ↦
    mul_nonneg hI₀ (reproductionKernel_nonneg ν hβ (sub_nonneg.mpr ht))
  have hN_nn : ∀ t ≥ t₀, 0 ≤ N t := fun t ht ↦
    hN.nonneg (isAdmissibleTransmission_const t₀ hτ) hβ hS₀ hν hΛ_cont hΛ_nn ht
  rcases eq_or_lt_of_le hS₀ with rfl | hS₀_pos
  · refine ⟨1, zero_lt_one, 0, le_rfl, fun {Δt} {N_Δ} hΔt hΔ ↦ ?_⟩
    have hN_zero : ∀ t ≥ t₀, N t = 0 := fun t ht ↦ by
      have hS0 := hN.susceptible_eq_exp continuousOn_const hν hβ hΛ_cont ht
      rw [zero_mul] at hS0
      rw [(isVolterraEpidemicSolution_iff.mp hN).2 t ht, hS0, mul_zero, zero_mul]
    have hzero_sol : IsEulerVolterraApproximation t₀ Δt τ 0 ν I₀ β (fun _ ↦ 0) :=
      ⟨continuousOn_const, fun t _ ↦ by simp [susceptibleFromFlow_apply]⟩
    have hNΔ_zero : ∀ t ≥ t₀, N_Δ t = 0 := fun t ht ↦ hΔ.eqOn hzero_sol hΔt.1 hν hβ ht
    have hS_eq0 : ∀ {u : ℝ → ℝ}, (∀ t ≥ t₀, u t = 0) →
        ∀ t ∈ Set.Icc t₀ T, susceptibleFromFlow t₀ 0 u t = 0 := fun hu t ht ↦ by
      rw [susceptibleFromFlow_apply, zero_sub, neg_eq_zero]
      refine (intervalIntegral.integral_congr fun σ hσ ↦ ?_).trans
        (intervalIntegral.integral_zero (μ := volume))
      rw [uIcc_of_le ht.1] at hσ
      exact hu σ hσ.1
    refine ⟨fun t ht ↦ by rw [hNΔ_zero t ht.1],
      fun t ht ↦ by rw [hNΔ_zero t ht.1, hN_zero t ht.1, sub_self, abs_zero, zero_mul],
      fun t ht ↦ by
        rw [hS_eq0 hNΔ_zero t ht, hS_eq0 hN_zero t ht, sub_self, abs_zero]
        simp⟩
  · have hT_nn : 0 ≤ T - t₀ := sub_nonneg.mpr ht₀T
    have hS_bdd : ∀ t ∈ Set.Icc t₀ T,
        0 ≤ susceptibleFromFlow t₀ S₀ N t ∧ susceptibleFromFlow t₀ S₀ N t ≤ S₀ := fun t ht ↦
      ⟨hN.susceptible_nonneg hS₀_pos.le continuousOn_const hν hβ hΛ_cont ht.1, by
        rw [susceptibleFromFlow_apply]
        linarith [intervalIntegral.integral_nonneg (μ := volume) ht.1 fun σ hσ ↦ hN_nn σ hσ.1]⟩
    let K_N : ℝ := τ * S₀ * I₀ * Real.exp ((τ * S₀) * (T - t₀))
    have hN_Icc : ContinuousOn N (Set.Icc t₀ T) := hN.1.mono Icc_subset_Ici_self
    have hN_le : ∀ t ∈ Set.Icc t₀ T, N t ≤ K_N := by
      have hineq : ∀ t ∈ Set.Icc t₀ T,
          N t ≤ τ * S₀ * I₀ + (τ * S₀) * ∫ s in t₀..t, N s := fun t ht ↦ by
        rw [(isVolterraEpidemicSolution_iff.mp hN).2 t ht.1, conv_exact_eq_shifted]
        have hconv_nn : 0 ≤ ∫ s in t₀..t, reproductionKernel ν β (t - s) * N s :=
          intervalIntegral.integral_nonneg (μ := volume) ht.1 fun s hs ↦
            mul_nonneg (reproductionKernel_nonneg ν hβ (sub_nonneg.mpr hs.2)) (hN_nn s hs.1)
        have hconv_le := intervalIntegral.integral_mono_on ht.1
          (intervalIntegrable_shifted_kernel_mul ν hβ hN_Icc ht ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩)
          (intervalIntegrable_sub_Icc hN_Icc ⟨le_rfl, ht₀T⟩ ht) fun s hs ↦
            mul_le_of_le_one_left (hN_nn s hs.1)
              (reproductionKernel_le_one hν hβ (sub_nonneg.mpr hs.2))
        have hload_le : Λ t ≤ I₀ :=
          mul_le_of_le_one_right hI₀ (reproductionKernel_le_one hν hβ (sub_nonneg.mpr ht.1))
        calc τ * susceptibleFromFlow t₀ S₀ N t *
              (Λ t + ∫ s in t₀..t, reproductionKernel ν β (t - s) * N s)
            ≤ (τ * S₀) * (I₀ + ∫ s in t₀..t, N s) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hS_bdd t ht).2 hτ)
                (add_le_add hload_le hconv_le)
                (add_nonneg (hΛ_nn t ht.1) hconv_nn) (mul_nonneg hτ hS₀_pos.le)
          _ = τ * S₀ * I₀ + (τ * S₀) * ∫ s in t₀..t, N s := by ring
      have hgron := MeasureTheory.le_mul_exp_of_le_add_intervalIntegral_const
        (mul_nonneg hτ hS₀_pos.le) hN_Icc.integrableOn_Icc hineq
      exact fun t ht ↦ (hgron t ht).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₀)
          (mul_nonneg hτ hS₀_pos.le))) (by positivity))
    let w : ℝ := τ * (I₀ + K_N * (T - t₀)) + τ * S₀
    let C : ℝ := w * K_N * Real.exp (w * (T - t₀))
    have hC_nn : 0 ≤ C := by positivity
    let s_min : ℝ := susceptibleFromFlow t₀ S₀ N T
    have hs_min_pos : 0 < s_min :=
      hN.susceptible_pos hS₀_pos continuousOn_const hν hβ hΛ_cont ht₀T
    have hs_min_le : ∀ t ∈ Set.Icc t₀ T, s_min ≤ susceptibleFromFlow t₀ S₀ N t := fun t ht ↦ by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sub_Icc hN_Icc ⟨le_rfl, ht₀T⟩ ht)
        (intervalIntegrable_sub_Icc hN_Icc ht ⟨ht₀T, le_rfl⟩)
      have h_tT_nn : 0 ≤ ∫ σ in t..T, N σ :=
        intervalIntegral.integral_nonneg (μ := volume) ht.2 fun σ hσ ↦ hN_nn σ (ht.1.trans hσ.1)
      dsimp only [s_min]
      rw [susceptibleFromFlow_apply, susceptibleFromFlow_apply]
      linarith
    let Δ₀ : ℝ := s_min / (2 * (C * (T - t₀) + 1))
    have hΔ₀_pos : 0 < Δ₀ := by positivity
    refine ⟨Δ₀, hΔ₀_pos, C, hC_nn, fun {Δt} {N_Δ} hΔt hΔ ↦ ?_⟩
    have hC_Δt_lt : C * (T - t₀) * Δt < s_min / 2 := by
      have hden_pos : 0 < 2 * (C * (T - t₀) + 1) := by positivity
      have hle1 : C * (T - t₀) * Δt ≤ C * (T - t₀) * Δ₀ :=
        mul_le_mul_of_nonneg_left hΔt.2 (mul_nonneg hC_nn hT_nn)
      have hlt2 : C * (T - t₀) * Δ₀ < (C * (T - t₀) + 1) * Δ₀ :=
        mul_lt_mul_of_pos_right (by linarith) hΔ₀_pos
      have heq3 : (C * (T - t₀) + 1) * Δ₀ = s_min / 2 := by
        dsimp only [Δ₀]; field_simp [hden_pos.ne']
      linarith
    have hSΔ_nn_all : ∀ s ∈ Set.Icc t₀ T, 0 ≤ susceptibleFromFlow t₀ S₀ N_Δ s := by
      let S_Δ : ℝ → ℝ := susceptibleFromFlow t₀ S₀ N_Δ
      have hSΔ_Icc : ContinuousOn S_Δ (Set.Icc t₀ T) :=
        (continuousOn_susceptibleFromFlow hΔ.continuousOn).mono Icc_subset_Ici_self
      let B : Set ℝ := {s ∈ Set.Icc t₀ T | S_Δ s ≤ s_min / 2}
      have hB_empty : B = ∅ := by
        by_contra hne_empty
        obtain ⟨s₀, hs₀⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
        have hB_ne : B.Nonempty := ⟨s₀, hs₀⟩
        have hB_bdd : BddBelow B := ⟨t₀, fun _ hs ↦ hs.1.1⟩
        have hB_closed : IsClosed B :=
          hSΔ_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        let t₁ : ℝ := sInf B
        have ht₁_mem : t₁ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
        have ht₀_not_B : t₀ ∉ B := by
          intro h0
          have hS0 : S_Δ t₀ = S₀ := susceptibleFromFlow_self t₀ S₀ N_Δ
          have hS0_ge : s_min ≤ S₀ := by
            simpa only [susceptibleFromFlow_self] using hs_min_le t₀ ⟨le_rfl, ht₀T⟩
          linarith [h0.2, hS0, hS0_ge, hs_min_pos]
        have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun hEq ↦ ht₀_not_B (hEq ▸ ht₁_mem)
        have hSΔ_pos_lt : ∀ s ∈ Set.Ioo t₀ t₁, 0 ≤ S_Δ s := fun s hs ↦ by
          have hs_not_B : s ∉ B := fun hsB ↦ not_lt_of_ge (csInf_le hB_bdd hsB) hs.2
          have hs_Icc : s ∈ Set.Icc t₀ T := ⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩
          have hs_gt : s_min / 2 < S_Δ s := not_le.mp fun hle ↦ hs_not_B ⟨hs_Icc, hle⟩
          linarith [hs_min_pos]
        have hSΔ_t₁_nn : 0 ≤ S_Δ t₁ := by
          have : (𝓝[<] t₁).NeBot := nhdsLT_neBot t₁
          have hmem_nhds : Set.Ioo t₀ t₁ ∈ 𝓝[<] t₁ := Ioo_mem_nhdsLT ht₀_lt_t₁
          have htend : Tendsto S_Δ (𝓝[<] t₁) (𝓝 (S_Δ t₁)) :=
            (hSΔ_Icc t₁ ht₁_mem.1).mono_of_mem_nhdsWithin (mem_of_superset hmem_nhds fun x hx ↦
              ⟨hx.1.le, hx.2.le.trans ht₁_mem.1.2⟩)
          exact ge_of_tendsto htend
            (eventually_of_mem hmem_nhds fun s hs ↦ hSΔ_pos_lt s hs)
        have hSΔ_nn_t₁ : ∀ s ∈ Set.Icc t₀ t₁, 0 ≤ S_Δ s := fun s hs ↦ by
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · exact hSΔ_t₁_nn
          · rcases eq_or_lt_of_le hs.1 with rfl | hgt
            · rw [show S_Δ t₀ = S₀ from susceptibleFromFlow_self t₀ S₀ N_Δ]
              exact hS₀_pos.le
            · exact hSΔ_pos_lt s ⟨hgt, hlt⟩
        have herr_t₁ := euler_bound_and_error_of_susceptible_nonneg
          ht₀_lt_t₁.le ht₁_mem.1.2 hΔt.1 hτ hS₀_pos.le hI₀ hν hβ hN hN_nn hS_bdd hN_le hΔ hSΔ_nn_t₁
        have hS_err_t₁ := herr_t₁.2.2 t₁ ⟨ht₀_lt_t₁.le, le_rfl⟩
        have hS_ge_t₁ := hs_min_le t₁ ht₁_mem.1
        have habs := (abs_sub_le_iff.mp hS_err_t₁).2
        have ht₁_le : susceptibleFromFlow t₀ S₀ N_Δ t₁ ≤ s_min / 2 := ht₁_mem.2
        linarith [ht₁_le, hS_ge_t₁, habs, hC_Δt_lt]
      intro s hs
      have hs_not_B : s ∉ B := by rw [hB_empty]; exact notMem_empty s
      have hs_gt : s_min / 2 < S_Δ s := not_le.mp fun hle ↦ hs_not_B ⟨hs, hle⟩
      linarith [hs_min_pos]
    exact euler_bound_and_error_of_susceptible_nonneg
      ht₀T le_rfl hΔt.1 hτ hS₀_pos.le hI₀ hν hβ hN hN_nn hS_bdd hN_le hΔ hSΔ_nn_all

private lemma tendstoUniformlyOn_nhdsGT_of_linear_bound {s : Set ℝ} {G : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {Δ₀ K : ℝ} (hΔ₀ : 0 < Δ₀) (hK : 0 ≤ K)
    (hbound : ∀ᶠ Δt in 𝓝[>] (0 : ℝ), Δt ∈ Set.Ioc 0 Δ₀ → ∀ t ∈ s, |G Δt t - g t| ≤ K * Δt) :
    TendstoUniformlyOn G g (𝓝[>] 0) s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ : ℝ := min Δ₀ (ε / (K + 1))
  have hδ_pos : 0 < δ := lt_min hΔ₀ (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos, hbound] with Δt hΔt_mem hΔt_bd t ht
  have hΔt_Ioc : Δt ∈ Set.Ioc 0 Δ₀ := ⟨hΔt_mem.1, hΔt_mem.2.le.trans (min_le_left _ _)⟩
  have hΔt_lt : Δt < ε / (K + 1) := hΔt_mem.2.trans_le (min_le_right _ _)
  have hK1_pos : 0 < K + 1 := by linarith
  rw [Real.dist_eq, abs_sub_comm]
  calc |G Δt t - g t|
      ≤ K * Δt := hΔt_bd hΔt_Ioc t ht
    _ ≤ (K + 1) * Δt := mul_le_mul_of_nonneg_right (by linarith) hΔt_mem.1.le
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hΔt_lt hK1_pos
    _ = ε := by field_simp [hK1_pos.ne']

/-- Uniform convergence on `[t₀, T]` as `Δt → 0⁺` of both the incidence flow `N_Δ Δt` and the
reconstructed susceptible trajectory `susceptibleFromFlow t₀ S₀ (N_Δ Δt)` for any family of
solutions of `IsEulerVolterraApproximation` eventually defined on `𝓝[>] 0`. -/
theorem tendstoUniformlyOn_eulerVolterra {t₀ T τ S₀ I₀ ν : ℝ} {β N : ℝ → ℝ} {N_Δ : ℝ → ℝ → ℝ}
    (ht₀T : t₀ ≤ T) (hτ : 0 ≤ τ) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hν : 0 ≤ ν)
    (hβ : IsAdmissibleInfectiousness β) (hβ_cont : ContinuousOn β (Set.Ici 0))
    (hN : IsVolterraEpidemicSolution t₀ S₀ ν (fun _ ↦ τ) β
      (fun t ↦ I₀ * reproductionKernel ν β (t - t₀)) N)
    (hN_Δ : ∀ᶠ Δt in 𝓝[>] 0, IsEulerVolterraApproximation t₀ Δt τ S₀ ν I₀ β (N_Δ Δt)) :
    TendstoUniformlyOn N_Δ N (𝓝[>] 0) (Set.Icc t₀ T) ∧
    TendstoUniformlyOn (fun Δt t ↦ susceptibleFromFlow t₀ S₀ (N_Δ Δt) t)
      (susceptibleFromFlow t₀ S₀ N) (𝓝[>] 0) (Set.Icc t₀ T) := by
  obtain ⟨Δ₀, hΔ₀_pos, C, hC_nn, herr⟩ :=
    exists_eulerVolterra_error_bound ht₀T hτ hS₀ hI₀ hν hβ hβ_cont hN
  refine ⟨tendstoUniformlyOn_nhdsGT_of_linear_bound hΔ₀_pos hC_nn ?_,
    tendstoUniformlyOn_nhdsGT_of_linear_bound hΔ₀_pos
      (mul_nonneg hC_nn (sub_nonneg.mpr ht₀T)) ?_⟩
  · filter_upwards [hN_Δ] with Δt hsol hIoc t ht using (herr hIoc hsol).2.1 t ht
  · filter_upwards [hN_Δ] with Δt hsol hIoc t ht using (herr hIoc hsol).2.2 t ht

end Convergence

end Papers.arxiv_2205_15634
