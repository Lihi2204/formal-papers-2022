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

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Four-Compartment Bioenergetic Runner ODE System and Rollout Well-Posedness

Continuous-time running race ODE models, variation-of-constants state rollout operators, and global
Carathéodory existence, uniqueness, and a.e. congruence for the four-compartment system in Cook,
Lenhart, Hager, and Chen, *Optimally Controlling Nutrition and Propulsion Force in a Long Distance
Running Race* (`arXiv:2208.10927`).

## Main declarations

* `IsKellerSolution`, `isKellerSolution_def`, `isKellerSolution_iff`,
  `isKellerSolution_iff_eq_add_intervalIntegral`, `isKellerSolution_rollout`,
  `keller_const_force_witness`.
* `nutritionUptake`, `runnerVelocity`, `runnerNutrition`, `runnerGlycogenEnergy`,
  `runnerFatEnergy`, `runnerTotalEnergy`.
* `IsRunnerODESolution`, `isRunnerODESolution_def`, `isRunnerODESolution_iff`,
  `isRunnerODESolution_iff_eq_add_intervalIntegral`, `isRunnerODESolution_rollout`,
  `eqOn_runnerRollout_of_isRunnerODESolution`, `integrableOn_glycogenDrift`.
* `runnerVelocity_congr_ae`, `runnerNutrition_congr_ae`, `runnerGlycogenEnergy_congr_ae`,
  `runnerFatEnergy_congr_ae`.

## Source correspondence

* `SIAPRunningCookResubmit7_7.tex` (`arXiv:2208.10927`):
  * Section 2.1: `IsKellerSolution`,
    `isKellerSolution_iff_eq_add_intervalIntegral`, `isKellerSolution_rollout`,
    `keller_const_force_witness`.
  * Section 3: `nutritionUptake`,
    `runnerVelocity`, `runnerNutrition`, `runnerGlycogenEnergy`, `runnerFatEnergy`,
    `runnerTotalEnergy`, `IsRunnerODESolution`, `isRunnerODESolution_rollout`,
    `eqOn_runnerRollout_of_isRunnerODESolution`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2208_10927

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Integrability and Carathéodory variation-of-constants helpers -/

section Helpers

private lemma intervalIntegrable_of_integrableOn_Icc_zero {g : ℝ → ℝ} {T t : ℝ}
    (hg : IntegrableOn g (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable g volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hg.mono_set (Icc_subset_Icc_right ht.2))

private lemma integral_congr_of_eqOn_Icc {g₁ g₂ : ℝ → ℝ} {T t : ℝ}
    (heq : EqOn g₁ g₂ (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    (∫ r in (0 : ℝ)..t, g₁ r) = ∫ r in (0 : ℝ)..t, g₂ r := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with r hr
  rw [uIoc_of_le ht.1] at hr
  exact heq ⟨hr.1.le, hr.2.trans ht.2⟩

private lemma integral_congr_of_ae_Icc {g₁ g₂ : ℝ → ℝ} {T t : ℝ}
    (hg : ∀ᵐ r ∂volume.restrict (Icc 0 T), g₁ r = g₂ r) (ht : t ∈ Icc 0 T) :
    (∫ r in (0 : ℝ)..t, g₁ r) = ∫ r in (0 : ℝ)..t, g₂ r := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg] with r hr hmem
  rw [uIoc_of_le ht.1] at hmem; exact hr ⟨hmem.1.le, hmem.2.trans ht.2⟩

private lemma isCaratheodoryLipschitzOn_velocityDrift {τ T : ℝ} {f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hf : IntegrableOn f (Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn (fun t v ↦ f t - v / τ) 0 T (fun _ ↦ 1 / τ) := by
  refine ⟨hT, (continuousOn_const (c := 1 / τ)).integrableOn_Icc,
    Eventually.of_forall fun _ ↦ div_nonneg zero_le_one hτ.le,
    fun v ↦ hf.aestronglyMeasurable.sub aestronglyMeasurable_const, ?_, ?_⟩
  · simpa only [zero_div, sub_zero] using hf
  · refine Eventually.of_forall fun t x y ↦ ?_
    have hsub : (f t - x / τ) - (f t - y / τ) = -(x - y) / τ := by ring
    rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hτ, one_div,
      inv_mul_eq_div]

private lemma eqOn_variationOfConstants_of_ac_ae_hasDerivAt {μ x₀ T : ℝ} {g x : ℝ → ℝ}
    (hT : 0 ≤ T) (hx_ac : AbsolutelyContinuousOnInterval x 0 T) (hx0 : x 0 = x₀)
    (hxd : ∀ᵐ r ∂volume.restrict (Icc 0 T), HasDerivAt x (g r - μ * x r) r) :
    EqOn (fun t ↦ Real.exp (-μ * t) * (x₀ + ∫ r in (0 : ℝ)..t, Real.exp (μ * r) * g r))
      x (Icc 0 T) := by
  have hexp_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (μ * r)) 0 T :=
    ((LipschitzWith.id.lipschitzOnWith
      (s := uIcc 0 T)).absolutelyContinuousOnInterval).comp_of_contDiffAt
      (φ := fun r ↦ Real.exp (μ * r))
      fun _ _ ↦ (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hprod_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (μ * r) * x r) 0 T :=
    (hexp_ac.prodMk hx_ac).comp_of_contDiffAt (φ := fun p : ℝ × ℝ ↦ p.1 * p.2)
      fun _ _ ↦ contDiff_mul.contDiffAt
  have hprod_d : ∀ᵐ r, r ∈ uIoc 0 T →
      HasDerivAt (fun u ↦ Real.exp (μ * u) * x u) (Real.exp (μ * r) * g r) r := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hxd] with r hrx hr
    rw [uIoc_of_le hT] at hr
    have hd_exp : HasDerivAt (fun u ↦ Real.exp (μ * u)) (Real.exp (μ * r) * μ) r := by
      simpa only [mul_one] using ((hasDerivAt_id' r).const_mul μ).exp
    exact (hd_exp.mul (hrx ⟨hr.1.le, hr.2⟩)).congr_deriv (by ring)
  intro t ht
  have hsub_u : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  have hftc := (hprod_ac.mono hsub_u).integral_eq_sub_of_ae_hasDerivAt (by
    filter_upwards [hprod_d] with r hr hrt
    rw [uIoc_of_le ht.1] at hrt
    exact hr (uIoc_of_le hT ▸ ⟨hrt.1, hrt.2.trans ht.2⟩))
  simp only [mul_zero, Real.exp_zero, one_mul, hx0] at hftc
  have hkey : Real.exp (μ * t) * x t = x₀ + ∫ r in (0 : ℝ)..t, Real.exp (μ * r) * g r := by
    linarith
  dsimp only
  rw [← hkey, ← mul_assoc, ← Real.exp_add, show -μ * t + μ * t = 0 by ring, Real.exp_zero, one_mul]

end Helpers

/-! ### Keller baseline two-state ODE system -/

section Keller

/-- Carathéodory solution predicate on `[0, T]` for Keller's two-compartment running race ODE
system `V'(t) = f(t) - V(t) / τ` and `e_an'(t) = σBar - f(t) * V(t)` with resistance time constant
`τ`, excess oxygen supply rate `σBar`, propulsive force per unit mass `f`, velocity `V`, and
anaerobic oxygen reserve `eAn`. -/
def IsKellerSolution (τ σBar T : ℝ) (f V eAn : ℝ → ℝ) : Prop :=
  0 ≤ T ∧ AbsolutelyContinuousOnInterval V 0 T ∧ AbsolutelyContinuousOnInterval eAn 0 T ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt V (f t - V t / τ) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt eAn (σBar - f t * V t) t)

theorem isKellerSolution_def (τ σBar T : ℝ) (f V eAn : ℝ → ℝ) :
    IsKellerSolution τ σBar T f V eAn =
      (0 ≤ T ∧ AbsolutelyContinuousOnInterval V 0 T ∧ AbsolutelyContinuousOnInterval eAn 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt V (f t - V t / τ) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt eAn (σBar - f t * V t) t)) := rfl

@[simp, grind =]
theorem isKellerSolution_iff (τ σBar T : ℝ) (f V eAn : ℝ → ℝ) :
    IsKellerSolution τ σBar T f V eAn ↔
      0 ≤ T ∧ AbsolutelyContinuousOnInterval V 0 T ∧ AbsolutelyContinuousOnInterval eAn 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt V (f t - V t / τ) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt eAn (σBar - f t * V t) t) := Iff.rfl

/-- Integral-equation characterization of `IsKellerSolution` on `[0, T]` for `0 ≤ T`, `0 < τ`, and
`f ∈ L¹([0, T])`. -/
theorem isKellerSolution_iff_eq_add_intervalIntegral {τ σBar T : ℝ} {f V eAn : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hf : IntegrableOn f (Icc 0 T)) :
    IsKellerSolution τ σBar T f V eAn ↔
      ContinuousOn V (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, V t = V 0 + ∫ s in (0 : ℝ)..t, (f s - V s / τ)) ∧
        (∀ t ∈ Icc 0 T, eAn t = eAn 0 + ∫ s in (0 : ℝ)..t, (σBar - f s * V s)) := by
  have hdV := isCaratheodoryLipschitzOn_velocityDrift hT hτ hf
  constructor
  · rintro ⟨_, hV_ac, he_ac, hV_d, he_d⟩
    have hV_cont : ContinuousOn V (Icc 0 T) := uIcc_of_le hT ▸ hV_ac.continuousOn'
    have he_int : IntegrableOn (fun s ↦ σBar - f s * V s) (Icc 0 T) :=
      (continuousOn_const (c := σBar)).integrableOn_Icc.sub
        (hf.mul_continuousOn hV_cont isCompact_Icc)
    exact ⟨hV_cont,
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT (hdV.integrableOn_comp hV_cont)).mp ⟨hV_ac, hV_d⟩,
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT he_int).mp ⟨he_ac, he_d⟩⟩
  · rintro ⟨hV_cont, hV_eq, he_eq⟩
    have he_int : IntegrableOn (fun s ↦ σBar - f s * V s) (Icc 0 T) :=
      (continuousOn_const (c := σBar)).integrableOn_Icc.sub
        (hf.mul_continuousOn hV_cont isCompact_Icc)
    obtain ⟨hV_ac, hV_d⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT (hdV.integrableOn_comp hV_cont)).mpr hV_eq
    obtain ⟨he_ac, he_d⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT he_int).mpr he_eq
    exact ⟨hT, hV_ac, he_ac, hV_d, he_d⟩

end Keller

/-! ### Four-compartment bioenergetic runner ODE system and rollout operators -/

section RunnerRollout

/-- Linear nutrition uptake rate `j(N) = c₄ * N` transferring energy from the digestive nutrition
compartment `N` to muscle glycogen at rate constant `c₄`. -/
def nutritionUptake (c₄ N : ℝ) : ℝ := c₄ * N
theorem nutritionUptake_def (c₄ : ℝ) : nutritionUptake c₄ = fun N ↦ c₄ * N := rfl
@[simp, grind =] theorem nutritionUptake_apply (c₄ N : ℝ) : nutritionUptake c₄ N = c₄ * N := rfl

/-- Zero nutrition reserve produces zero uptake into muscle glycogen. -/
theorem nutritionUptake_zero (c₄ : ℝ) : nutritionUptake c₄ 0 = 0 := by simp

/-- Variation-of-constants velocity trajectory
`V(t) = exp(-t / τ) * (V₀ + ∫ r in 0..t, exp(r / τ) * f(r))` solving `V' = f - V / τ` with
`V(0) = V₀`. -/
noncomputable def runnerVelocity (τ V₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-t / τ) * (V₀ + ∫ r in (0 : ℝ)..t, Real.exp (r / τ) * f r)

theorem runnerVelocity_def (τ V₀ : ℝ) (f : ℝ → ℝ) :
    runnerVelocity τ V₀ f =
      fun t ↦ Real.exp (-t / τ) * (V₀ + ∫ r in (0 : ℝ)..t, Real.exp (r / τ) * f r) := rfl
theorem runnerVelocity_apply (τ V₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    runnerVelocity τ V₀ f t =
      Real.exp (-t / τ) * (V₀ + ∫ r in (0 : ℝ)..t, Real.exp (r / τ) * f r) := rfl
@[simp, grind =] theorem runnerVelocity_zero (τ V₀ : ℝ) (f : ℝ → ℝ) :
    runnerVelocity τ V₀ f 0 = V₀ := by simp [runnerVelocity_apply]

/-- Zero propulsive force produces pure exponential decay from `V₀`. -/
@[simp, grind =] theorem runnerVelocity_zero_control (τ V₀ t : ℝ) :
    runnerVelocity τ V₀ 0 t = Real.exp (-t / τ) * V₀ := by simp [runnerVelocity_apply]

/-- Variation-of-constants nutrition trajectory
`N(t) = exp(-(d + c₄) * t) * (N₀ + ∫ r in 0..t, exp((d + c₄) * r) * s(r))` solving
`N' = s - d * N - j(N)` with `N(0) = N₀`. -/
noncomputable def runnerNutrition (d c₄ N₀ : ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(d + c₄) * t) * (N₀ + ∫ r in (0 : ℝ)..t, Real.exp ((d + c₄) * r) * s r)

theorem runnerNutrition_def (d c₄ N₀ : ℝ) (s : ℝ → ℝ) :
    runnerNutrition d c₄ N₀ s =
      fun t ↦ Real.exp (-(d + c₄) * t) *
        (N₀ + ∫ r in (0 : ℝ)..t, Real.exp ((d + c₄) * r) * s r) := rfl
theorem runnerNutrition_apply (d c₄ N₀ : ℝ) (s : ℝ → ℝ) (t : ℝ) :
    runnerNutrition d c₄ N₀ s t =
      Real.exp (-(d + c₄) * t) * (N₀ + ∫ r in (0 : ℝ)..t, Real.exp ((d + c₄) * r) * s r) := rfl
@[simp, grind =] theorem runnerNutrition_zero (d c₄ N₀ : ℝ) (s : ℝ → ℝ) :
    runnerNutrition d c₄ N₀ s 0 = N₀ := by simp [runnerNutrition_apply]

/-- Zero nutrition intake `s = 0` produces exponential clearance of initial nutrition `N₀`. -/
@[simp, grind =] theorem runnerNutrition_zero_source (d c₄ N₀ t : ℝ) :
    runnerNutrition d c₄ N₀ 0 t = Real.exp (-(d + c₄) * t) * N₀ := by simp [runnerNutrition_apply]

/-- Quadrature glycogen-energy trajectory solving `E_G' = c₃ * j(N) - a * f * V * glyc(V)` with
`E_G(0) = E_G0` along the rollout `(runnerVelocity τ V₀ f, runnerNutrition d c₄ N₀ s)`. -/
noncomputable def runnerGlycogenEnergy (τ a c₃ c₄ d V₀ E_G0 N₀ : ℝ) (glyc s f : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  E_G0 + ∫ r in (0 : ℝ)..t,
    (c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r) -
      a * f r * runnerVelocity τ V₀ f r * glyc (runnerVelocity τ V₀ f r))

theorem runnerGlycogenEnergy_def (τ a c₃ c₄ d V₀ E_G0 N₀ : ℝ) (glyc s f : ℝ → ℝ) :
    runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s f =
      fun t ↦ E_G0 + ∫ r in (0 : ℝ)..t,
        (c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r) -
          a * f r * runnerVelocity τ V₀ f r * glyc (runnerVelocity τ V₀ f r)) := rfl
theorem runnerGlycogenEnergy_apply (τ a c₃ c₄ d V₀ E_G0 N₀ : ℝ) (glyc s f : ℝ → ℝ) (t : ℝ) :
    runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s f t =
      E_G0 + ∫ r in (0 : ℝ)..t,
        (c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r) -
          a * f r * runnerVelocity τ V₀ f r * glyc (runnerVelocity τ V₀ f r)) := rfl
@[simp, grind =] theorem runnerGlycogenEnergy_zero (τ a c₃ c₄ d V₀ E_G0 N₀ : ℝ)
    (glyc s f : ℝ → ℝ) : runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s f 0 = E_G0 := by
  simp [runnerGlycogenEnergy_apply]

/-- Under zero propulsive force `f = 0`, glycogen energy grows purely from nutrition uptake. -/
@[simp, grind =] theorem runnerGlycogenEnergy_zero_control (τ a c₃ c₄ d V₀ E_G0 N₀ : ℝ)
    (glyc s : ℝ → ℝ) (t : ℝ) :
    runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s 0 t =
      E_G0 + ∫ r in (0 : ℝ)..t, c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r) := by
  simp [runnerGlycogenEnergy_apply]

/-- Quadrature fat-energy trajectory solving `E_F' = -a * f * V * (1 - glyc(V))` with
`E_F(0) = E_F0` along `runnerVelocity τ V₀ f`. -/
noncomputable def runnerFatEnergy (τ a V₀ E_F0 : ℝ) (glyc f : ℝ → ℝ) (t : ℝ) : ℝ :=
  E_F0 - ∫ r in (0 : ℝ)..t,
    a * f r * runnerVelocity τ V₀ f r * (1 - glyc (runnerVelocity τ V₀ f r))

theorem runnerFatEnergy_def (τ a V₀ E_F0 : ℝ) (glyc f : ℝ → ℝ) :
    runnerFatEnergy τ a V₀ E_F0 glyc f =
      fun t ↦ E_F0 - ∫ r in (0 : ℝ)..t,
        a * f r * runnerVelocity τ V₀ f r * (1 - glyc (runnerVelocity τ V₀ f r)) := rfl
theorem runnerFatEnergy_apply (τ a V₀ E_F0 : ℝ) (glyc f : ℝ → ℝ) (t : ℝ) :
    runnerFatEnergy τ a V₀ E_F0 glyc f t =
      E_F0 - ∫ r in (0 : ℝ)..t,
        a * f r * runnerVelocity τ V₀ f r * (1 - glyc (runnerVelocity τ V₀ f r)) := rfl
@[simp, grind =] theorem runnerFatEnergy_zero (τ a V₀ E_F0 : ℝ) (glyc f : ℝ → ℝ) :
    runnerFatEnergy τ a V₀ E_F0 glyc f 0 = E_F0 := by simp [runnerFatEnergy_apply]

/-- Under zero propulsive force `f = 0`, fat energy remains constant at `E_F0`. -/
@[simp, grind =] theorem runnerFatEnergy_zero_control (τ a V₀ E_F0 : ℝ) (glyc : ℝ → ℝ) (t : ℝ) :
    runnerFatEnergy τ a V₀ E_F0 glyc 0 t = E_F0 := by simp [runnerFatEnergy_apply]

/-- Total metabolic energy `E(t) = E_F(t) + E_G(t)` combining fat and glycogen stores. -/
def runnerTotalEnergy (E_F E_G : ℝ → ℝ) (t : ℝ) : ℝ := E_F t + E_G t
theorem runnerTotalEnergy_def (E_F E_G : ℝ → ℝ) :
    runnerTotalEnergy E_F E_G = fun t ↦ E_F t + E_G t := rfl
@[simp, grind =] theorem runnerTotalEnergy_apply (E_F E_G : ℝ → ℝ) (t : ℝ) :
    runnerTotalEnergy E_F E_G t = E_F t + E_G t := rfl

end RunnerRollout

/-! ### Regularity, differential/integral equations, and Carathéodory well-posedness -/

section WellPosedness

private lemma isCaratheodoryLipschitzOn_nutritionDrift (d c₄ : ℝ) {T : ℝ} {s : ℝ → ℝ}
    (hT : 0 ≤ T) (hs : IntegrableOn s (Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t n ↦ s t - d * n - nutritionUptake c₄ n) 0 T (fun _ ↦ |d + c₄|) := by
  refine ⟨hT, (continuousOn_const (c := |d + c₄|)).integrableOn_Icc,
    Eventually.of_forall fun _ ↦ abs_nonneg _,
    fun n ↦ (hs.aestronglyMeasurable.sub aestronglyMeasurable_const).sub
      aestronglyMeasurable_const, ?_, ?_⟩
  · simpa only [nutritionUptake_apply, mul_zero, sub_zero] using hs
  · refine Eventually.of_forall fun t x y ↦ ?_
    have hsub : (s t - d * x - nutritionUptake c₄ x) - (s t - d * y - nutritionUptake c₄ y) =
        -(d + c₄) * (x - y) := by simp only [nutritionUptake_apply]; ring
    rw [hsub, norm_mul, norm_neg, Real.norm_eq_abs]

private lemma eqOn_runnerVelocity_forwardSol {τ T : ℝ} {f : ℝ → ℝ} (V₀ : ℝ)
    (hT : 0 ≤ T) (hτ : 0 < τ) (hf : IntegrableOn f (Icc 0 T)) :
    EqOn (runnerVelocity τ V₀ f)
      ((isCaratheodoryLipschitzOn_velocityDrift hT hτ hf).forwardSol V₀) (Icc 0 T) := by
  set hd := isCaratheodoryLipschitzOn_velocityDrift hT hτ hf
  have h := eqOn_variationOfConstants_of_ac_ae_hasDerivAt (μ := 1 / τ) (x₀ := V₀) (g := f)
    hT (hd.absolutelyContinuousOnInterval_forwardSol V₀) (hd.forwardSol_initial V₀) (by
      filter_upwards [hd.ae_hasDerivAt_forwardSol V₀] with r hr
      exact hr.congr_deriv (by ring))
  refine EqOn.trans (fun t _ ↦ ?_) h
  rw [runnerVelocity_apply, show -t / τ = -(1 / τ) * t by ring]
  congr 2
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with r _; rw [show r / τ = (1 / τ) * r by ring]

private lemma eqOn_runnerNutrition_forwardSol (d c₄ N₀ : ℝ) {T : ℝ} {s : ℝ → ℝ}
    (hT : 0 ≤ T) (hs : IntegrableOn s (Icc 0 T)) :
    EqOn (runnerNutrition d c₄ N₀ s)
      ((isCaratheodoryLipschitzOn_nutritionDrift d c₄ hT hs).forwardSol N₀) (Icc 0 T) := by
  set hd := isCaratheodoryLipschitzOn_nutritionDrift d c₄ hT hs
  exact eqOn_variationOfConstants_of_ac_ae_hasDerivAt (μ := d + c₄) (x₀ := N₀) (g := s)
    hT (hd.absolutelyContinuousOnInterval_forwardSol N₀) (hd.forwardSol_initial N₀) (by
      filter_upwards [hd.ae_hasDerivAt_forwardSol N₀] with r hr
      exact hr.congr_deriv (by simp only [nutritionUptake_apply]; ring))

/-- Continuity of `runnerVelocity` on `[0, T]` for `0 ≤ T`, `0 < τ`, and `f ∈ L¹([0, T])`. -/
theorem continuousOn_runnerVelocity {τ V₀ T : ℝ} {f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hf : IntegrableOn f (Icc 0 T)) :
    ContinuousOn (runnerVelocity τ V₀ f) (Icc 0 T) :=
  ((isCaratheodoryLipschitzOn_velocityDrift hT hτ hf).continuousOn_forwardSol V₀).congr
    (eqOn_runnerVelocity_forwardSol V₀ hT hτ hf)

/-- Absolute continuity of `runnerVelocity` on `[0, T]` for `0 ≤ T`, `0 < τ`, and
`f ∈ L¹([0, T])`. -/
theorem absolutelyContinuousOnInterval_runnerVelocity {τ V₀ T : ℝ} {f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hf : IntegrableOn f (Icc 0 T)) :
    AbsolutelyContinuousOnInterval (runnerVelocity τ V₀ f) 0 T :=
  ((isCaratheodoryLipschitzOn_velocityDrift hT hτ hf).absolutelyContinuousOnInterval_forwardSol
    V₀).congr (uIcc_of_le hT ▸ (eqOn_runnerVelocity_forwardSol V₀ hT hτ hf).symm)

/-- Integral equation satisfied by `runnerVelocity` on `[0, T]`. -/
theorem runnerVelocity_eq_add_intervalIntegral {τ V₀ T : ℝ} {f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hf : IntegrableOn f (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
      runnerVelocity τ V₀ f t =
        V₀ + ∫ r in (0 : ℝ)..t, (f r - runnerVelocity τ V₀ f r / τ) := by
  have heq := eqOn_runnerVelocity_forwardSol V₀ hT hτ hf
  have hsol :=
    (isCaratheodoryLipschitzOn_velocityDrift hT hτ hf).forwardSol_eq_add_intervalIntegral V₀
  intro t ht
  rw [heq ht, hsol t ht]
  exact congrArg (V₀ + ·) (integral_congr_of_eqOn_Icc (fun r hr ↦ by rw [heq hr]) ht).symm

/-- Almost-everywhere differential equation `V'(t) = f(t) - V(t) / τ` satisfied by
`runnerVelocity` on `[0, T]`. -/
theorem ae_hasDerivAt_runnerVelocity {τ V₀ T : ℝ} {f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hf : IntegrableOn f (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (runnerVelocity τ V₀ f) (f t - runnerVelocity τ V₀ f t / τ) t := by
  have hint := (isCaratheodoryLipschitzOn_velocityDrift hT hτ hf).integrableOn_comp
    (continuousOn_runnerVelocity (V₀ := V₀) hT hτ hf)
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hint).mpr fun t ht ↦ by
      rw [runnerVelocity_zero]; exact runnerVelocity_eq_add_intervalIntegral hT hτ hf t ht).2

/-- Continuity of `runnerNutrition` on `[0, T]` for `0 ≤ T` and `s ∈ L¹([0, T])`. -/
theorem continuousOn_runnerNutrition {d c₄ N₀ T : ℝ} {s : ℝ → ℝ}
    (hT : 0 ≤ T) (hs : IntegrableOn s (Icc 0 T)) :
    ContinuousOn (runnerNutrition d c₄ N₀ s) (Icc 0 T) :=
  ((isCaratheodoryLipschitzOn_nutritionDrift d c₄ hT hs).continuousOn_forwardSol N₀).congr
    (eqOn_runnerNutrition_forwardSol d c₄ N₀ hT hs)

/-- Absolute continuity of `runnerNutrition` on `[0, T]` for `0 ≤ T` and `s ∈ L¹([0, T])`. -/
theorem absolutelyContinuousOnInterval_runnerNutrition {d c₄ N₀ T : ℝ} {s : ℝ → ℝ}
    (hT : 0 ≤ T) (hs : IntegrableOn s (Icc 0 T)) :
    AbsolutelyContinuousOnInterval (runnerNutrition d c₄ N₀ s) 0 T :=
  ((isCaratheodoryLipschitzOn_nutritionDrift d c₄ hT hs).absolutelyContinuousOnInterval_forwardSol
    N₀).congr (uIcc_of_le hT ▸ (eqOn_runnerNutrition_forwardSol d c₄ N₀ hT hs).symm)

/-- Integral equation satisfied by `runnerNutrition` on `[0, T]`. -/
theorem runnerNutrition_eq_add_intervalIntegral {d c₄ N₀ T : ℝ} {s : ℝ → ℝ}
    (hT : 0 ≤ T) (hs : IntegrableOn s (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
      runnerNutrition d c₄ N₀ s t =
        N₀ + ∫ r in (0 : ℝ)..t,
          (s r - d * runnerNutrition d c₄ N₀ s r -
            nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r)) := by
  have heq := eqOn_runnerNutrition_forwardSol d c₄ N₀ hT hs
  have hsol :=
    (isCaratheodoryLipschitzOn_nutritionDrift d c₄ hT hs).forwardSol_eq_add_intervalIntegral N₀
  intro t ht
  rw [heq ht, hsol t ht]
  exact congrArg (N₀ + ·) (integral_congr_of_eqOn_Icc (fun r hr ↦ by rw [heq hr]) ht).symm

/-- Almost-everywhere differential equation `N'(t) = s(t) - d * N(t) - j(N(t))` satisfied by
`runnerNutrition` on `[0, T]`. -/
theorem ae_hasDerivAt_runnerNutrition {d c₄ N₀ T : ℝ} {s : ℝ → ℝ}
    (hT : 0 ≤ T) (hs : IntegrableOn s (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (runnerNutrition d c₄ N₀ s)
        (s t - d * runnerNutrition d c₄ N₀ s t -
          nutritionUptake c₄ (runnerNutrition d c₄ N₀ s t)) t := by
  have hint := (isCaratheodoryLipschitzOn_nutritionDrift d c₄ hT hs).integrableOn_comp
    (continuousOn_runnerNutrition (d := d) (c₄ := c₄) (N₀ := N₀) hT hs)
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hint).mpr fun t ht ↦ by
      rw [runnerNutrition_zero]; exact runnerNutrition_eq_add_intervalIntegral hT hs t ht).2

/-- Integrability of the glycogen right-hand side `c₃ * j(N) - a * f * V * glyc(V)` on
`[0, T]`. -/
theorem integrableOn_glycogenDrift (a c₃ c₄ : ℝ) {T : ℝ} {glyc f V N : ℝ → ℝ}
    (hglyc : Continuous glyc) (hf : IntegrableOn f (Icc 0 T))
    (hV : ContinuousOn V (Icc 0 T)) (hN : ContinuousOn N (Icc 0 T)) :
    IntegrableOn
      (fun r ↦ c₃ * nutritionUptake c₄ (N r) - a * f r * V r * glyc (V r)) (Icc 0 T) := by
  have h1 : IntegrableOn (fun r ↦ c₃ * nutritionUptake c₄ (N r)) (Icc 0 T) :=
    ((continuousOn_const (c := c₃)).mul ((continuousOn_const (c := c₄)).mul hN)).integrableOn_Icc
  have hcont : ContinuousOn (fun r ↦ V r * glyc (V r)) (Icc 0 T) :=
    hV.mul (hglyc.comp_continuousOn hV)
  exact h1.sub ((IntegrableOn.mul_continuousOn (hf.const_mul a) hcont isCompact_Icc).congr_fun
    (fun _ _ ↦ by ring) measurableSet_Icc)

private lemma integrableOn_fatDrain (a : ℝ) {T : ℝ} {glyc f V : ℝ → ℝ}
    (hglyc : Continuous glyc) (hf : IntegrableOn f (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T)) :
    IntegrableOn (fun r ↦ a * f r * V r * (1 - glyc (V r))) (Icc 0 T) := by
  have hcont : ContinuousOn (fun r ↦ V r * (1 - glyc (V r))) (Icc 0 T) :=
    hV.mul ((continuousOn_const (c := (1 : ℝ))).sub (hglyc.comp_continuousOn hV))
  exact (IntegrableOn.mul_continuousOn (hf.const_mul a) hcont isCompact_Icc).congr_fun
    (fun _ _ ↦ by ring) measurableSet_Icc

private lemma integrableOn_neg_fatDrain (a : ℝ) {T : ℝ} {glyc f V : ℝ → ℝ}
    (hglyc : Continuous glyc) (hf : IntegrableOn f (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T)) :
    IntegrableOn (fun r ↦ -a * f r * V r * (1 - glyc (V r))) (Icc 0 T) :=
  (integrableOn_fatDrain a hglyc hf hV).neg.congr_fun
    (fun _ _ ↦ by simp only [Pi.neg_apply]; ring) measurableSet_Icc

/-- Integral equation satisfied by `runnerGlycogenEnergy`. -/
theorem runnerGlycogenEnergy_eq_add_intervalIntegral
    (τ a c₃ c₄ d V₀ E_G0 N₀ : ℝ) (glyc s f : ℝ → ℝ) (t : ℝ) :
    runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s f t =
      E_G0 + ∫ r in (0 : ℝ)..t,
        (c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r) -
          a * f r * runnerVelocity τ V₀ f r * glyc (runnerVelocity τ V₀ f r)) := rfl

/-- Absolute continuity of `runnerGlycogenEnergy` on `[0, T]` for `0 ≤ T`, `0 < τ`, continuous
`glyc`, and `s, f ∈ L¹([0, T])`. -/
theorem absolutelyContinuousOnInterval_runnerGlycogenEnergy
    {τ a c₃ c₄ d V₀ E_G0 N₀ T : ℝ} {glyc s f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hglyc : Continuous glyc)
    (hs : IntegrableOn s (Icc 0 T)) (hf : IntegrableOn f (Icc 0 T)) :
    AbsolutelyContinuousOnInterval
      (runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s f) 0 T := by
  have hint := integrableOn_glycogenDrift a c₃ c₄ hglyc hf
    (continuousOn_runnerVelocity (V₀ := V₀) hT hτ hf)
    (continuousOn_runnerNutrition (d := d) (c₄ := c₄) (N₀ := N₀) hT hs)
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hint).mpr fun _ _ ↦ by rw [runnerGlycogenEnergy_zero]; rfl).1

/-- Continuity of `runnerGlycogenEnergy` on `[0, T]` for `0 ≤ T`, `0 < τ`, continuous `glyc`, and
`s, f ∈ L¹([0, T])`. -/
theorem continuousOn_runnerGlycogenEnergy
    {τ a c₃ c₄ d V₀ E_G0 N₀ T : ℝ} {glyc s f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hglyc : Continuous glyc)
    (hs : IntegrableOn s (Icc 0 T)) (hf : IntegrableOn f (Icc 0 T)) :
    ContinuousOn (runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s f) (Icc 0 T) :=
  uIcc_of_le hT ▸
    (absolutelyContinuousOnInterval_runnerGlycogenEnergy hT hτ hglyc hs hf).continuousOn'

/-- Almost-everywhere differential equation
`E_G'(t) = c₃ * j(N(t)) - a * f(t) * V(t) * glyc(V(t))` satisfied by `runnerGlycogenEnergy` on
`[0, T]`. -/
theorem ae_hasDerivAt_runnerGlycogenEnergy
    {τ a c₃ c₄ d V₀ E_G0 N₀ T : ℝ} {glyc s f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hglyc : Continuous glyc)
    (hs : IntegrableOn s (Icc 0 T)) (hf : IntegrableOn f (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s f)
        (c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s t) -
          a * f t * runnerVelocity τ V₀ f t * glyc (runnerVelocity τ V₀ f t)) t := by
  have hint := integrableOn_glycogenDrift a c₃ c₄ hglyc hf
    (continuousOn_runnerVelocity (V₀ := V₀) hT hτ hf)
    (continuousOn_runnerNutrition (d := d) (c₄ := c₄) (N₀ := N₀) hT hs)
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hint).mpr fun _ _ ↦ by rw [runnerGlycogenEnergy_zero]; rfl).2

/-- Integral equation satisfied by `runnerFatEnergy`. -/
theorem runnerFatEnergy_eq_sub_intervalIntegral
    (τ a V₀ E_F0 : ℝ) (glyc f : ℝ → ℝ) (t : ℝ) :
    runnerFatEnergy τ a V₀ E_F0 glyc f t =
      E_F0 - ∫ r in (0 : ℝ)..t,
        a * f r * runnerVelocity τ V₀ f r * (1 - glyc (runnerVelocity τ V₀ f r)) := rfl

/-- Additive integral form `E_F0 + ∫ (-a * f * V * (1 - glyc V))` of `runnerFatEnergy`. -/
theorem runnerFatEnergy_eq_add_neg_intervalIntegral
    (τ a V₀ E_F0 : ℝ) (glyc f : ℝ → ℝ) (t : ℝ) :
    runnerFatEnergy τ a V₀ E_F0 glyc f t =
      E_F0 + ∫ r in (0 : ℝ)..t,
        (-a * f r * runnerVelocity τ V₀ f r * (1 - glyc (runnerVelocity τ V₀ f r))) := by
  have hneg : (fun r ↦ -a * f r * runnerVelocity τ V₀ f r * (1 - glyc (runnerVelocity τ V₀ f r))) =
      fun r ↦ -(a * f r * runnerVelocity τ V₀ f r * (1 - glyc (runnerVelocity τ V₀ f r))) := by
    ext r; ring
  rw [runnerFatEnergy_apply, hneg, intervalIntegral.integral_neg, sub_eq_add_neg]

/-- Absolute continuity of `runnerFatEnergy` on `[0, T]` for `0 ≤ T`, `0 < τ`, continuous `glyc`,
and `f ∈ L¹([0, T])`. -/
theorem absolutelyContinuousOnInterval_runnerFatEnergy
    {τ a V₀ E_F0 T : ℝ} {glyc f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hglyc : Continuous glyc) (hf : IntegrableOn f (Icc 0 T)) :
    AbsolutelyContinuousOnInterval (runnerFatEnergy τ a V₀ E_F0 glyc f) 0 T :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := runnerFatEnergy τ a V₀ E_F0 glyc f) hT
    (integrableOn_neg_fatDrain a hglyc hf (continuousOn_runnerVelocity (V₀ := V₀) hT hτ hf))).mpr
    fun t _ ↦ by
      rw [runnerFatEnergy_zero]; exact runnerFatEnergy_eq_add_neg_intervalIntegral _ _ _ _ _ _ t).1

/-- Continuity of `runnerFatEnergy` on `[0, T]` for `0 ≤ T`, `0 < τ`, continuous `glyc`, and
`f ∈ L¹([0, T])`. -/
theorem continuousOn_runnerFatEnergy
    {τ a V₀ E_F0 T : ℝ} {glyc f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hglyc : Continuous glyc) (hf : IntegrableOn f (Icc 0 T)) :
    ContinuousOn (runnerFatEnergy τ a V₀ E_F0 glyc f) (Icc 0 T) :=
  uIcc_of_le hT ▸ (absolutelyContinuousOnInterval_runnerFatEnergy hT hτ hglyc hf).continuousOn'

/-- Almost-everywhere differential equation `E_F'(t) = -a * f(t) * V(t) * (1 - glyc(V(t)))`
satisfied by `runnerFatEnergy` on `[0, T]`. -/
theorem ae_hasDerivAt_runnerFatEnergy
    {τ a V₀ E_F0 T : ℝ} {glyc f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hglyc : Continuous glyc) (hf : IntegrableOn f (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (runnerFatEnergy τ a V₀ E_F0 glyc f)
        (-a * f t * runnerVelocity τ V₀ f t * (1 - glyc (runnerVelocity τ V₀ f t))) t :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := runnerFatEnergy τ a V₀ E_F0 glyc f) hT
    (integrableOn_neg_fatDrain a hglyc hf (continuousOn_runnerVelocity (V₀ := V₀) hT hτ hf))).mpr
    fun t _ ↦ by
      rw [runnerFatEnergy_zero]; exact runnerFatEnergy_eq_add_neg_intervalIntegral _ _ _ _ _ _ t).2

/-- Carathéodory solution predicate on `[0, T]` for the four-compartment bioenergetic runner ODE
system `V' = f - V / τ`, `E_G' = c₃ * j(N) - a * f * V * glyc(V)`,
`E_F' = -a * f * V * (1 - glyc(V))`, and `N' = s - d * N - j(N)`. -/
def IsRunnerODESolution (τ a c₃ c₄ d T : ℝ) (glyc s f V E_G E_F N : ℝ → ℝ) : Prop :=
  0 ≤ T ∧ AbsolutelyContinuousOnInterval V 0 T ∧ AbsolutelyContinuousOnInterval E_G 0 T ∧
    AbsolutelyContinuousOnInterval E_F 0 T ∧ AbsolutelyContinuousOnInterval N 0 T ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt V (f t - V t / τ) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt E_G (c₃ * nutritionUptake c₄ (N t) - a * f t * V t * glyc (V t)) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt E_F (-a * f t * V t * (1 - glyc (V t))) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt N (s t - d * N t - nutritionUptake c₄ (N t)) t)

theorem isRunnerODESolution_def (τ a c₃ c₄ d T : ℝ) (glyc s f V E_G E_F N : ℝ → ℝ) :
    IsRunnerODESolution τ a c₃ c₄ d T glyc s f V E_G E_F N =
      (0 ≤ T ∧ AbsolutelyContinuousOnInterval V 0 T ∧ AbsolutelyContinuousOnInterval E_G 0 T ∧
        AbsolutelyContinuousOnInterval E_F 0 T ∧ AbsolutelyContinuousOnInterval N 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt V (f t - V t / τ) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt E_G (c₃ * nutritionUptake c₄ (N t) - a * f t * V t * glyc (V t)) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt E_F (-a * f t * V t * (1 - glyc (V t))) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt N (s t - d * N t - nutritionUptake c₄ (N t)) t)) := rfl

@[simp, grind =]
theorem isRunnerODESolution_iff (τ a c₃ c₄ d T : ℝ) (glyc s f V E_G E_F N : ℝ → ℝ) :
    IsRunnerODESolution τ a c₃ c₄ d T glyc s f V E_G E_F N ↔
      0 ≤ T ∧ AbsolutelyContinuousOnInterval V 0 T ∧ AbsolutelyContinuousOnInterval E_G 0 T ∧
        AbsolutelyContinuousOnInterval E_F 0 T ∧ AbsolutelyContinuousOnInterval N 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt V (f t - V t / τ) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt E_G (c₃ * nutritionUptake c₄ (N t) - a * f t * V t * glyc (V t)) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt E_F (-a * f t * V t * (1 - glyc (V t))) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt N (s t - d * N t - nutritionUptake c₄ (N t)) t) := Iff.rfl

/-- Integral-equation characterization of `IsRunnerODESolution` on `[0, T]` for `0 ≤ T`, `0 < τ`,
continuous `glyc`, and `s, f ∈ L¹([0, T])`. -/
theorem isRunnerODESolution_iff_eq_add_intervalIntegral
    {τ a c₃ c₄ d T : ℝ} {glyc s f V E_G E_F N : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hglyc : Continuous glyc)
    (hs : IntegrableOn s (Icc 0 T)) (hf : IntegrableOn f (Icc 0 T)) :
    IsRunnerODESolution τ a c₃ c₄ d T glyc s f V E_G E_F N ↔
      ContinuousOn V (Icc 0 T) ∧ ContinuousOn N (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, V t = V 0 + ∫ r in (0 : ℝ)..t, (f r - V r / τ)) ∧
        (∀ t ∈ Icc 0 T, E_G t = E_G 0 + ∫ r in (0 : ℝ)..t,
          (c₃ * nutritionUptake c₄ (N r) - a * f r * V r * glyc (V r))) ∧
        (∀ t ∈ Icc 0 T, E_F t = E_F 0 + ∫ r in (0 : ℝ)..t,
          (-a * f r * V r * (1 - glyc (V r)))) ∧
        (∀ t ∈ Icc 0 T, N t = N 0 + ∫ r in (0 : ℝ)..t,
          (s r - d * N r - nutritionUptake c₄ (N r))) := by
  have hdV := isCaratheodoryLipschitzOn_velocityDrift hT hτ hf
  have hdN := isCaratheodoryLipschitzOn_nutritionDrift d c₄ hT hs
  constructor
  · rintro ⟨_, hV_ac, hEG_ac, hEF_ac, hN_ac, hV_d, hEG_d, hEF_d, hN_d⟩
    have hV_cont : ContinuousOn V (Icc 0 T) := uIcc_of_le hT ▸ hV_ac.continuousOn'
    have hN_cont : ContinuousOn N (Icc 0 T) := uIcc_of_le hT ▸ hN_ac.continuousOn'
    exact ⟨hV_cont, hN_cont,
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT (hdV.integrableOn_comp hV_cont)).mp ⟨hV_ac, hV_d⟩,
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT (integrableOn_glycogenDrift a c₃ c₄ hglyc hf hV_cont hN_cont)).mp ⟨hEG_ac, hEG_d⟩,
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT (integrableOn_neg_fatDrain a hglyc hf hV_cont)).mp ⟨hEF_ac, hEF_d⟩,
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT (hdN.integrableOn_comp hN_cont)).mp ⟨hN_ac, hN_d⟩⟩
  · rintro ⟨hV_cont, hN_cont, hV_eq, hEG_eq, hEF_eq, hN_eq⟩
    have pV := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT (hdV.integrableOn_comp hV_cont)).mpr hV_eq
    have pEG := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT (integrableOn_glycogenDrift a c₃ c₄ hglyc hf hV_cont hN_cont)).mpr hEG_eq
    have pEF := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT (integrableOn_neg_fatDrain a hglyc hf hV_cont)).mpr hEF_eq
    have pN := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT (hdN.integrableOn_comp hN_cont)).mpr hN_eq
    exact ⟨hT, pV.1, pEG.1, pEF.1, pN.1, pV.2, pEG.2, pEF.2, pN.2⟩

/-- Global existence of Carathéodory solutions on `[0, T]`: the explicit rollout operators
`(runnerVelocity, runnerGlycogenEnergy, runnerFatEnergy, runnerNutrition)` satisfy
`IsRunnerODESolution` for any initial state `(V₀, E_G0, E_F0, N₀)` whenever `0 ≤ T`, `0 < τ`,
`glyc` is continuous, and `s, f ∈ L¹([0, T])`. -/
theorem isRunnerODESolution_rollout
    {τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ T : ℝ} {glyc s f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hglyc : Continuous glyc)
    (hs : IntegrableOn s (Icc 0 T)) (hf : IntegrableOn f (Icc 0 T)) :
    IsRunnerODESolution τ a c₃ c₄ d T glyc s f
      (runnerVelocity τ V₀ f) (runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s f)
      (runnerFatEnergy τ a V₀ E_F0 glyc f) (runnerNutrition d c₄ N₀ s) :=
  ⟨hT, absolutelyContinuousOnInterval_runnerVelocity hT hτ hf,
    absolutelyContinuousOnInterval_runnerGlycogenEnergy hT hτ hglyc hs hf,
    absolutelyContinuousOnInterval_runnerFatEnergy hT hτ hglyc hf,
    absolutelyContinuousOnInterval_runnerNutrition hT hs,
    ae_hasDerivAt_runnerVelocity hT hτ hf,
    ae_hasDerivAt_runnerGlycogenEnergy hT hτ hglyc hs hf,
    ae_hasDerivAt_runnerFatEnergy hT hτ hglyc hf, ae_hasDerivAt_runnerNutrition hT hs⟩

/-- Global existence of Carathéodory solutions on `[0, T]` for Keller's two-compartment system: the
velocity rollout `runnerVelocity τ V₀ f` together with its quadrature anaerobic oxygen reserve
satisfy `IsKellerSolution` whenever `0 ≤ T`, `0 < τ`, and `f ∈ L¹([0, T])`. -/
theorem isKellerSolution_rollout {τ σBar V₀ e₀ T : ℝ} {f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hf : IntegrableOn f (Icc 0 T)) :
    IsKellerSolution τ σBar T f (runnerVelocity τ V₀ f)
      (fun t ↦ e₀ + ∫ r in (0 : ℝ)..t, (σBar - f r * runnerVelocity τ V₀ f r)) := by
  refine (isKellerSolution_iff_eq_add_intervalIntegral hT hτ hf).mpr ?_
  refine ⟨continuousOn_runnerVelocity hT hτ hf, fun t ht ↦ ?_, fun t _ ↦ ?_⟩
  · rw [runnerVelocity_zero]
    exact runnerVelocity_eq_add_intervalIntegral hT hτ hf t ht
  · simp only [intervalIntegral.integral_same, add_zero]

/-- Concrete non-degenerate witness for Keller's two-compartment system on `[0, 10]` with `τ = 1`,
`σBar = 40`, `V₀ = 0`, `e₀ = 100`, and constant propulsive force `f(t) = 5`: the rollout trajectory
satisfies `IsKellerSolution` with strictly positive velocity on `(0, 10]` and strictly positive
anaerobic oxygen reserve on `[0, 10]`. -/
theorem keller_const_force_witness :
    IsKellerSolution 1 40 10 (fun _ ↦ 5) (runnerVelocity 1 0 (fun _ ↦ 5))
      (fun t ↦ 100 + ∫ r in (0 : ℝ)..t, (40 - 5 * runnerVelocity 1 0 (fun _ ↦ 5) r)) ∧
    (∀ t ∈ Ioc (0 : ℝ) 10, 0 < runnerVelocity 1 0 (fun _ ↦ 5) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 10,
      0 < 100 + ∫ r in (0 : ℝ)..t, (40 - 5 * runnerVelocity 1 0 (fun _ ↦ 5) r)) := by
  have hV_eq : ∀ t : ℝ, runnerVelocity 1 0 (fun _ ↦ 5) t = 5 * (1 - Real.exp (-t)) := by
    intro t
    rw [runnerVelocity_apply, div_one, zero_add]
    have hexp_int : (∫ r in (0 : ℝ)..t, Real.exp r) = Real.exp t - 1 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := Real.exp) (f' := Real.exp) (fun r _ ↦ Real.hasDerivAt_exp r)
        (Real.continuous_exp.intervalIntegrable 0 t)
      simpa only [Real.exp_zero] using h
    have hint : (∫ r in (0 : ℝ)..t, Real.exp (r / 1) * 5) = 5 * (Real.exp t - 1) := by
      have hmul : (fun r ↦ Real.exp (r / 1) * 5) = fun r ↦ 5 * Real.exp r := by
        ext r; rw [div_one, mul_comm]
      rw [hmul, intervalIntegral.integral_const_mul, hexp_int]
    rw [hint]
    calc
      Real.exp (-t) * (5 * (Real.exp t - 1))
          = 5 * (Real.exp (-t) * Real.exp t - Real.exp (-t)) := by ring
      _ = 5 * (1 - Real.exp (-t)) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine ⟨isKellerSolution_rollout (by norm_num) (by norm_num) continuousOn_const.integrableOn_Icc,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hV_eq]
    have hexp : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht.1)
    linarith
  · have hint_nonneg : 0 ≤ ∫ r in (0 : ℝ)..t, (40 - 5 * runnerVelocity 1 0 (fun _ ↦ 5) r) := by
      refine intervalIntegral.integral_nonneg ht.1 fun r _ ↦ ?_
      rw [hV_eq]
      have hexp : 0 < Real.exp (-r) := Real.exp_pos (-r)
      linarith
    linarith

/-- Global uniqueness of Carathéodory solutions on `[0, T]`: every solution `(V, E_G, E_F, N)` of
`IsRunnerODESolution` agrees pointwise on `[0, T]` with the variation-of-constants and quadrature
rollout started at `(V 0, E_G 0, E_F 0, N 0)`. -/
theorem eqOn_runnerRollout_of_isRunnerODESolution
    {τ a c₃ c₄ d T : ℝ} {glyc s f V E_G E_F N : ℝ → ℝ}
    (hτ : 0 < τ) (hglyc : Continuous glyc)
    (hs : IntegrableOn s (Icc 0 T)) (hf : IntegrableOn f (Icc 0 T))
    (hsol : IsRunnerODESolution τ a c₃ c₄ d T glyc s f V E_G E_F N) :
    EqOn V (runnerVelocity τ (V 0) f) (Icc 0 T) ∧
      EqOn E_G (runnerGlycogenEnergy τ a c₃ c₄ d (V 0) (E_G 0) (N 0) glyc s f) (Icc 0 T) ∧
      EqOn E_F (runnerFatEnergy τ a (V 0) (E_F 0) glyc f) (Icc 0 T) ∧
      EqOn N (runnerNutrition d c₄ (N 0) s) (Icc 0 T) := by
  have hT : 0 ≤ T := hsol.1
  obtain ⟨hV_cont, hN_cont, hV_eq, hEG_eq, hEF_eq, hN_eq⟩ :=
    (isRunnerODESolution_iff_eq_add_intervalIntegral hT hτ hglyc hs hf).mp hsol
  have hdV := isCaratheodoryLipschitzOn_velocityDrift hT hτ hf
  have hdN := isCaratheodoryLipschitzOn_nutritionDrift d c₄ hT hs
  have hV_roll : EqOn V (runnerVelocity τ (V 0) f) (Icc 0 T) :=
    (hdV.eqOn_forwardSol_of_eq_add_intervalIntegral hV_cont hV_eq).trans
      (eqOn_runnerVelocity_forwardSol (V 0) hT hτ hf).symm
  have hN_roll : EqOn N (runnerNutrition d c₄ (N 0) s) (Icc 0 T) :=
    (hdN.eqOn_forwardSol_of_eq_add_intervalIntegral hN_cont hN_eq).trans
      (eqOn_runnerNutrition_forwardSol d c₄ (N 0) hT hs).symm
  refine ⟨hV_roll, fun t ht ↦ ?_, fun t ht ↦ ?_, hN_roll⟩
  · rw [hEG_eq t ht, runnerGlycogenEnergy_apply]
    exact congrArg (E_G 0 + ·)
      (integral_congr_of_eqOn_Icc (fun r hr ↦ by rw [hV_roll hr, hN_roll hr]) ht)
  · rw [hEF_eq t ht, runnerFatEnergy_eq_add_neg_intervalIntegral]
    exact congrArg (E_F 0 + ·) (integral_congr_of_eqOn_Icc (fun r hr ↦ by rw [hV_roll hr]) ht)

/-- Almost-everywhere congruence of `runnerVelocity` on `[0, T]` with respect to `f`. -/
theorem runnerVelocity_congr_ae {τ V₀ T : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[volume.restrict (Icc 0 T)] f₂) :
    EqOn (runnerVelocity τ V₀ f₁) (runnerVelocity τ V₀ f₂) (Icc 0 T) := fun t ht ↦ by
  simp only [runnerVelocity_apply]
  exact congrArg (fun z ↦ Real.exp (-t / τ) * (V₀ + z))
    (integral_congr_of_ae_Icc (hf.mono fun _ hr ↦ by rw [hr]) ht)

/-- Almost-everywhere congruence of `runnerNutrition` on `[0, T]` with respect to `s`. -/
theorem runnerNutrition_congr_ae {d c₄ N₀ T : ℝ} {s₁ s₂ : ℝ → ℝ}
    (hs : s₁ =ᵐ[volume.restrict (Icc 0 T)] s₂) :
    EqOn (runnerNutrition d c₄ N₀ s₁) (runnerNutrition d c₄ N₀ s₂) (Icc 0 T) := fun t ht ↦ by
  simp only [runnerNutrition_apply]
  exact congrArg (fun z ↦ Real.exp (-(d + c₄) * t) * (N₀ + z))
    (integral_congr_of_ae_Icc (hs.mono fun _ hr ↦ by rw [hr]) ht)

/-- Almost-everywhere congruence of `runnerGlycogenEnergy` on `[0, T]` with respect to `s` and
`f`. -/
theorem runnerGlycogenEnergy_congr_ae {τ a c₃ c₄ d V₀ E_G0 N₀ T : ℝ}
    {glyc s₁ s₂ f₁ f₂ : ℝ → ℝ}
    (hs : s₁ =ᵐ[volume.restrict (Icc 0 T)] s₂) (hf : f₁ =ᵐ[volume.restrict (Icc 0 T)] f₂) :
    EqOn (runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s₁ f₁)
      (runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s₂ f₂) (Icc 0 T) := fun t ht ↦ by
  have hN := runnerNutrition_congr_ae (d := d) (c₄ := c₄) (N₀ := N₀) hs
  have hV := runnerVelocity_congr_ae (τ := τ) (V₀ := V₀) hf
  simp only [runnerGlycogenEnergy_apply]; congr 1
  exact integral_congr_of_ae_Icc ((ae_restrict_iff' measurableSet_Icc).mpr
    (((ae_restrict_iff' measurableSet_Icc).mp hf).mono fun r hfr hrm ↦ by
      rw [hfr hrm, hN hrm, hV hrm])) ht

/-- Almost-everywhere congruence of `runnerFatEnergy` on `[0, T]` with respect to `f`. -/
theorem runnerFatEnergy_congr_ae {τ a V₀ E_F0 T : ℝ} {glyc f₁ f₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[volume.restrict (Icc 0 T)] f₂) :
    EqOn (runnerFatEnergy τ a V₀ E_F0 glyc f₁)
      (runnerFatEnergy τ a V₀ E_F0 glyc f₂) (Icc 0 T) := fun t ht ↦ by
  have hV := runnerVelocity_congr_ae (τ := τ) (V₀ := V₀) hf
  simp only [runnerFatEnergy_apply]; congr 1
  exact integral_congr_of_ae_Icc ((ae_restrict_iff' measurableSet_Icc).mpr
    (((ae_restrict_iff' measurableSet_Icc).mp hf).mono fun r hfr hrm ↦ by
      rw [hfr hrm, hV hrm])) ht

end WellPosedness

end Papers.arxiv_2208_10927
