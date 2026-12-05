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

public import Papers.arxiv_2208_10927.Bounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# VLa Fuel-Allocation Realizations and World-Record Marathon Benchmark

Smooth `C^∞` analytical Hill-type fuel-allocation curves (`glycVLa`, `glycGood`, `glycAverage`,
`glycBad`) realizing the qualitative properties of Section 3 (`glyc ∈ [0.1, 1)`, monotonicity in
speed, `good ≤ average ≤ bad` glycogen-sparing ordering, and strict second-derivative convexity
for the Generalized Legendre–Clebsch condition), together with the world-record marathon benchmark
constants from Cook, Lenhart, Hager, and Chen (`arXiv:2208.10927`).

Note: the compiled source describes `glyc(V)` qualitatively via Figures 2–3 and constructs numerical
approximations in MATLAB via cubic spline interpolation of empirical points; the closed-form Hill
family `glycVLa` below is an explicit smooth analytical realization used for concrete non-vacuity
and benchmark witnesses, while the general theorems in `Model`, `Bounds`, `OptimalControl`,
`Pontryagin`, and `Discretization` hold for arbitrary `glyc : ℝ → ℝ` satisfying the stated
hypotheses.

## Main declarations

* `glycVLa`, `glycGood`, `glycAverage`, `glycBad`.
* `contDiff_glycVLa`, `continuous_glycVLa`, `glycVLa_mem_Ico`, `monotoneOn_glycVLa_Ici`,
  `glycVLa_anti_alpha`, `glycGood_le_glycAverage`, `glycAverage_le_glycBad`,
  `glycGood_lt_glycAverage_of_ne_zero`, `glycAverage_lt_glycBad_of_ne_zero`,
  `one_div_five_le_deriv_deriv_sq_mul_glycVLa`.
* `kipchogeHorizon` through `kipchogeMaxForce`, `kipchoge_isRunnerODESolution_and_fatEnergy_pos`,
  `kipchoge_const_force_admissible`.

## Source correspondence

* `SIAPRunningCookResubmit7_7.tex` (`arXiv:2208.10927`):
  * Section 3 (qualitative VLa properties, Figure `\label{3glyc}`): `glycVLa`, `glycGood`,
    `glycAverage`, `glycBad`, and their monotonicity/sparing lemmas.
  * Section 4.3 (GLC verification): `one_div_five_le_deriv_deriv_sq_mul_glycVLa`.
  * Section 6.1: `kipchogeHorizon` through `kipchogeMaxForce`,
    `kipchoge_isRunnerODESolution_and_fatEnergy_pos`, `kipchoge_const_force_admissible`.
-/

@[expose] public section

namespace Papers.arxiv_2208_10927

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Smooth `C^∞` analytical VLa fuel-allocation curves (`good`, `average`, `bad`) -/

section VLaCurves

/-- Smooth `C^∞` Hill-type analytical realization of a glycogen fuel-allocation curve
`glycVLa α vvmax V = 1 / 10 + (9 / 10) * ((V / vvmax) ^ 2 / (α + (V / vvmax) ^ 2))`
parameterized by lactate half-saturation constant `α > 0` and velocity at `VO₂max` (`vvmax`). -/
noncomputable def glycVLa (α vvmax V : ℝ) : ℝ :=
  1 / 10 + (9 / 10) * ((V / vvmax) ^ 2 / (α + (V / vvmax) ^ 2))
theorem glycVLa_def (α vvmax : ℝ) :
    glycVLa α vvmax =
      fun V ↦ 1 / 10 + (9 / 10) * ((V / vvmax) ^ 2 / (α + (V / vvmax) ^ 2)) := rfl
theorem glycVLa_apply (α vvmax V : ℝ) :
    glycVLa α vvmax V =
      1 / 10 + (9 / 10) * ((V / vvmax) ^ 2 / (α + (V / vvmax) ^ 2)) := rfl
@[simp, grind =] theorem glycVLa_zero (α vvmax : ℝ) : glycVLa α vvmax 0 = 1 / 10 := by
  simp [glycVLa_apply]

/-- Analytical `good`-VLa fuel-allocation curve (`α = 1`), sparing glycogen at higher
velocities. -/
noncomputable def glycGood (vvmax V : ℝ) : ℝ := glycVLa 1 vvmax V
theorem glycGood_def (vvmax : ℝ) : glycGood vvmax = glycVLa 1 vvmax := rfl
@[simp, grind =] theorem glycGood_apply (vvmax V : ℝ) : glycGood vvmax V = glycVLa 1 vvmax V := rfl

/-- Analytical `average`-VLa fuel-allocation curve (`α = 1 / 2`). -/
noncomputable def glycAverage (vvmax V : ℝ) : ℝ := glycVLa (1 / 2) vvmax V
theorem glycAverage_def (vvmax : ℝ) : glycAverage vvmax = glycVLa (1 / 2) vvmax := rfl
@[simp, grind =] theorem glycAverage_apply (vvmax V : ℝ) :
    glycAverage vvmax V = glycVLa (1 / 2) vvmax V := rfl

/-- Analytical `bad`-VLa fuel-allocation curve (`α = 1 / 4`), drawing more heavily on glycogen at
submaximal speeds. -/
noncomputable def glycBad (vvmax V : ℝ) : ℝ := glycVLa (1 / 4) vvmax V
theorem glycBad_def (vvmax : ℝ) : glycBad vvmax = glycVLa (1 / 4) vvmax := rfl
@[simp, grind =] theorem glycBad_apply (vvmax V : ℝ) :
    glycBad vvmax V = glycVLa (1 / 4) vvmax V := rfl

/-- Smoothness (`C^∞`) of `glycVLa α vvmax` on `ℝ` for every `0 < α` and `vvmax : ℝ`. -/
theorem contDiff_glycVLa {α : ℝ} (hα : 0 < α) (vvmax : ℝ) :
    ContDiff ℝ ⊤ (glycVLa α vvmax) := by
  rw [glycVLa_def]
  have hsq : ContDiff ℝ ⊤ (fun V : ℝ ↦ (V / vvmax) ^ 2) := (contDiff_id.div_const vvmax).pow 2
  exact contDiff_const.add (contDiff_const.mul
    (hsq.div (contDiff_const.add hsq) fun V ↦ by positivity))

/-- Continuity of `glycVLa α vvmax` on `ℝ` for every `0 < α` and `vvmax : ℝ`. -/
theorem continuous_glycVLa {α : ℝ} (hα : 0 < α) (vvmax : ℝ) :
    Continuous (glycVLa α vvmax) :=
  (contDiff_glycVLa hα vvmax).continuous

/-- Range bound `glycVLa α vvmax V ∈ [1 / 10, 1)` for every `0 < α` and `vvmax, V : ℝ`. -/
theorem glycVLa_mem_Ico {α : ℝ} (hα : 0 < α) (vvmax V : ℝ) :
    glycVLa α vvmax V ∈ Ico (1 / 10 : ℝ) 1 := by
  rw [glycVLa_apply]
  set u : ℝ := (V / vvmax) ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hden : 0 < α + u := by positivity
  have hlt : u / (α + u) < 1 := (div_lt_one hden).mpr (by linarith)
  exact ⟨by linarith [div_nonneg hu hden.le], by linarith⟩

/-- Monotonicity of `glycVLa α vvmax` on `[0, ∞)` for every `0 < α` and `vvmax : ℝ`. -/
theorem monotoneOn_glycVLa_Ici {α : ℝ} (hα : 0 < α) (vvmax : ℝ) :
    MonotoneOn (glycVLa α vvmax) (Ici 0) := by
  intro v₁ hv₁ v₂ _ hle
  rw [glycVLa_apply, glycVLa_apply]
  have hu_le : (v₁ / vvmax) ^ 2 ≤ (v₂ / vvmax) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hv₁ hle 2) (sq_nonneg vvmax)
  set u₁ := (v₁ / vvmax) ^ 2
  set u₂ := (v₂ / vvmax) ^ 2
  have hd₁ : 0 < α + u₁ := by positivity
  have hd₂ : 0 < α + u₂ := by positivity
  have hfrac : u₁ / (α + u₁) ≤ u₂ / (α + u₂) := (div_le_div_iff₀ hd₁ hd₂).mpr (by nlinarith)
  linarith

/-- Antitonicity of `glycVLa α vvmax V` in the lactate parameter `α > 0`. -/
theorem glycVLa_anti_alpha {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) (vvmax V : ℝ) :
    glycVLa α₂ vvmax V ≤ glycVLa α₁ vvmax V := by
  rw [glycVLa_apply, glycVLa_apply]
  set u := (V / vvmax) ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hd₁ : 0 < α₁ + u := by positivity
  have hfrac : u / (α₂ + u) ≤ u / (α₁ + u) := div_le_div_of_nonneg_left hu hd₁ (by linarith)
  linarith

/-- A `good`-VLa runner uses at most as much glycogen per unit work as an `average`-VLa runner at
every velocity. -/
theorem glycGood_le_glycAverage (vvmax V : ℝ) : glycGood vvmax V ≤ glycAverage vvmax V :=
  glycVLa_anti_alpha (by norm_num) (by norm_num) vvmax V

/-- An `average`-VLa runner uses at most as much glycogen per unit work as a `bad`-VLa runner at
every velocity. -/
theorem glycAverage_le_glycBad (vvmax V : ℝ) : glycAverage vvmax V ≤ glycBad vvmax V :=
  glycVLa_anti_alpha (by norm_num) (by norm_num) vvmax V

private lemma glycVLa_strictAnti_alpha {α₁ α₂ vvmax V : ℝ}
    (hα₁ : 0 < α₁) (hlt : α₁ < α₂) (hvv : vvmax ≠ 0) (hV : V ≠ 0) :
    glycVLa α₂ vvmax V < glycVLa α₁ vvmax V := by
  rw [glycVLa_apply, glycVLa_apply]
  set u := (V / vvmax) ^ 2
  have hu : 0 < u := sq_pos_of_ne_zero (div_ne_zero hV hvv)
  have hd₁ : 0 < α₁ + u := by positivity
  have hfrac : u / (α₂ + u) < u / (α₁ + u) := div_lt_div_of_pos_left hu hd₁ (by linarith)
  linarith

/-- Strict glycogen sparing of `good` VLa relative to `average` VLa at every nonzero speed `V ≠ 0`
when `vvmax ≠ 0`. -/
theorem glycGood_lt_glycAverage_of_ne_zero {vvmax V : ℝ} (hvv : vvmax ≠ 0) (hV : V ≠ 0) :
    glycGood vvmax V < glycAverage vvmax V :=
  glycVLa_strictAnti_alpha (by norm_num) (by norm_num) hvv hV

/-- Strict glycogen sparing of `average` VLa relative to `bad` VLa at every nonzero speed `V ≠ 0`
when `vvmax ≠ 0`. -/
theorem glycAverage_lt_glycBad_of_ne_zero {vvmax V : ℝ} (hvv : vvmax ≠ 0) (hV : V ≠ 0) :
    glycAverage vvmax V < glycBad vvmax V :=
  glycVLa_strictAnti_alpha (by norm_num) (by norm_num) hvv hV

/-- Uniform second-derivative convexity bound `1 / 5 ≤ (d² / dv²)(v² * glycVLa α vvmax v)` for
all `0 < α` and `vvmax, V : ℝ`, ensuring the strict generalized Legendre–Clebsch condition on
interior singular arcs. -/
theorem one_div_five_le_deriv_deriv_sq_mul_glycVLa {α : ℝ} (hα : 0 < α) (vvmax V : ℝ) :
    (1 / 5 : ℝ) ≤ deriv (deriv (fun v ↦ v ^ 2 * glycVLa α vvmax v)) V := by
  set c : ℝ := 1 / vvmax ^ 2
  have hc : 0 ≤ c := by positivity
  have hfun_eq : (fun v : ℝ ↦ v ^ 2 * glycVLa α vvmax v) =
      fun v ↦ (1 / 10) * v ^ 2 + (9 / 10) * (c * v ^ 4 / (α + c * v ^ 2)) := by
    ext v
    rw [glycVLa_apply, show (v / vvmax) ^ 2 = c * v ^ 2 by simp only [c, div_pow]; ring]
    ring
  have hd1 : ∀ v : ℝ, HasDerivAt
      (fun u : ℝ ↦ (1 / 10) * u ^ 2 + (9 / 10) * (c * u ^ 4 / (α + c * u ^ 2)))
      ((1 / 5) * v + (9 / 10) * ((4 * α * c * v ^ 3 + 2 * c ^ 2 * v ^ 5) /
        (α + c * v ^ 2) ^ 2)) v := by
    intro v
    have hden : α + c * v ^ 2 ≠ 0 := by positivity
    have hp2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
    have hp4 : HasDerivAt (fun u : ℝ ↦ u ^ 4) (4 * v ^ 3) v := by simpa using hasDerivAt_pow 4 v
    refine ((hp2.const_mul (1 / 10)).add
      ((((hp4.const_mul c).div ((hp2.const_mul c).const_add α) hden)).const_mul
        (9 / 10))).congr_deriv ?_
    field_simp [hden]; ring
  have hderiv1_eq : deriv (fun v : ℝ ↦ v ^ 2 * glycVLa α vvmax v) =
      fun v ↦ (1 / 5) * v + (9 / 10) * ((4 * α * c * v ^ 3 + 2 * c ^ 2 * v ^ 5) /
        (α + c * v ^ 2) ^ 2) := by
    rw [hfun_eq]; ext v; exact (hd1 v).deriv
  have hd2 : HasDerivAt
      (fun v : ℝ ↦ (1 / 5) * v + (9 / 10) * ((4 * α * c * v ^ 3 + 2 * c ^ 2 * v ^ 5) /
        (α + c * v ^ 2) ^ 2))
      (1 / 5 + (9 / 10) * ((12 * α ^ 2 * c * V ^ 2 + 6 * α * c ^ 2 * V ^ 4 +
        2 * c ^ 3 * V ^ 6) / (α + c * V ^ 2) ^ 3)) V := by
    have hden : α + c * V ^ 2 ≠ 0 := by positivity
    have hden2 : (α + c * V ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    have hp2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * V) V := by simpa using hasDerivAt_pow 2 V
    have hp3 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * V ^ 2) V := by simpa using hasDerivAt_pow 3 V
    have hp5 : HasDerivAt (fun u : ℝ ↦ u ^ 5) (5 * V ^ 4) V := by simpa using hasDerivAt_pow 5 V
    have hnum_d : HasDerivAt (fun u : ℝ ↦ 4 * α * c * u ^ 3 + 2 * c ^ 2 * u ^ 5)
        (4 * α * c * (3 * V ^ 2) + 2 * c ^ 2 * (5 * V ^ 4)) V :=
      (hp3.const_mul (4 * α * c)).add (hp5.const_mul (2 * c ^ 2))
    have hden_d : HasDerivAt (fun u : ℝ ↦ (α + c * u ^ 2) ^ 2)
        (2 * (α + c * V ^ 2) ^ (2 - 1) * (c * (2 * V))) V :=
      ((hp2.const_mul c).const_add α).pow 2
    have hlin_d : HasDerivAt (fun u : ℝ ↦ (1 / 5) * u) (1 / 5) V := by
      simpa only [mul_one] using (hasDerivAt_id' V).const_mul (1 / 5 : ℝ)
    refine (hlin_d.add ((hnum_d.div hden_d hden2).const_mul (9 / 10))).congr_deriv ?_
    field_simp [hden]; ring
  rw [hderiv1_eq, hd2.deriv]
  have hrem_nn : 0 ≤ (9 / 10) * ((12 * α ^ 2 * c * V ^ 2 + 6 * α * c ^ 2 * V ^ 4 +
      2 * c ^ 3 * V ^ 6) / (α + c * V ^ 2) ^ 3) := by positivity
  linarith

end VLaCurves

/-! ### World-record marathon (Kipchoge) benchmark parameters and well-posedness -/

section Kipchoge

/-- World-record marathon simulation horizon `T = 120` minutes. -/
def kipchogeHorizon : ℝ := 120
/-- Internal resistive force time constant `τ = 1 / 60` minutes. -/
noncomputable def kipchogeTau : ℝ := 1 / 60
/-- Non-muscular nutrition clearance rate `d = 5 / 1000` per minute (`0.005` min⁻¹). -/
noncomputable def kipchogeLossRate : ℝ := 5 / 1000
/-- World-record runner body mass `m = 55` kilograms. -/
def kipchogeMass : ℝ := 55
/-- Inverse-mass conversion constant `c₃ = 1 / 55` kg⁻¹. -/
noncomputable def kipchogeMassConv : ℝ := 1 / 55
/-- Bounded-variation regularization penalty weight `p = 1 / 2`. -/
noncomputable def kipchogePenalty : ℝ := 1 / 2
/-- Mechanical-to-kilojoule unit conversion constant `a = 1 / 1000` kJ/J. -/
noncomputable def kipchogeUnitConv : ℝ := 1 / 1000
/-- Initial muscle glycogen energy per unit mass `E_G(0) = 144` kJ/kg. -/
def kipchogeInitGlycogen : ℝ := 144
/-- Initial fat energy per unit mass `E_F(0) = 3439` kJ/kg. -/
def kipchogeInitFat : ℝ := 3439
/-- Gastric-to-glycogen nutrition uptake rate `c₄ = 1 / 6` per minute. -/
noncomputable def kipchogeUptakeRate : ℝ := 1 / 6
/-- Velocity at `100%` `VO₂max`, `VVO2max = 402` meters per minute. -/
def kipchogeVVO2Max : ℝ := 402
/-- Maximum propulsive force per unit mass `f_max = 36000` m/min². -/
def kipchogeMaxForce : ℝ := 36000

theorem kipchogeHorizon_def : kipchogeHorizon = 120 := rfl
theorem kipchogeTau_def : kipchogeTau = 1 / 60 := rfl
theorem kipchogeLossRate_def : kipchogeLossRate = 5 / 1000 := rfl
theorem kipchogeMass_def : kipchogeMass = 55 := rfl
theorem kipchogeMassConv_def : kipchogeMassConv = 1 / 55 := rfl
theorem kipchogePenalty_def : kipchogePenalty = 1 / 2 := rfl
theorem kipchogeUnitConv_def : kipchogeUnitConv = 1 / 1000 := rfl
theorem kipchogeInitGlycogen_def : kipchogeInitGlycogen = 144 := rfl
theorem kipchogeInitFat_def : kipchogeInitFat = 3439 := rfl
theorem kipchogeUptakeRate_def : kipchogeUptakeRate = 1 / 6 := rfl
theorem kipchogeVVO2Max_def : kipchogeVVO2Max = 402 := rfl
theorem kipchogeMaxForce_def : kipchogeMaxForce = 36000 := rfl

/-- On the world-record marathon benchmark (`kipchoge*` parameters with `glycGood kipchogeVVO2Max`
and rest initial state `V(0) = 0`, `N(0) = 0`), every nonnegative `L¹` control pair `(s, f)` with
cumulative nutrition intake at most `13000` kJ that keeps glycogen nonnegative generates a global
Carathéodory ODE solution whose fat energy `E_F(t)` stays strictly positive throughout
`[0, kipchogeHorizon]`. -/
theorem kipchoge_isRunnerODESolution_and_fatEnergy_pos {s f : ℝ → ℝ}
    (hs : IntegrableOn s (Icc 0 kipchogeHorizon))
    (hf : IntegrableOn f (Icc 0 kipchogeHorizon))
    (hs₀ : ∀ᵐ r ∂volume.restrict (Icc 0 kipchogeHorizon), 0 ≤ s r)
    (hf₀ : ∀ᵐ r ∂volume.restrict (Icc 0 kipchogeHorizon), 0 ≤ f r)
    (hs_tot : (∫ r in (0 : ℝ)..kipchogeHorizon, s r) ≤ 13000)
    (hEG : ∀ t ∈ Icc 0 kipchogeHorizon,
      0 ≤ runnerGlycogenEnergy kipchogeTau kipchogeUnitConv kipchogeMassConv
        kipchogeUptakeRate kipchogeLossRate 0 kipchogeInitGlycogen 0
        (glycGood kipchogeVVO2Max) s f t) :
    IsRunnerODESolution kipchogeTau kipchogeUnitConv kipchogeMassConv
        kipchogeUptakeRate kipchogeLossRate kipchogeHorizon
        (glycGood kipchogeVVO2Max) s f
        (runnerVelocity kipchogeTau 0 f)
        (runnerGlycogenEnergy kipchogeTau kipchogeUnitConv kipchogeMassConv
          kipchogeUptakeRate kipchogeLossRate 0 kipchogeInitGlycogen 0
          (glycGood kipchogeVVO2Max) s f)
        (runnerFatEnergy kipchogeTau kipchogeUnitConv 0 kipchogeInitFat
          (glycGood kipchogeVVO2Max) f)
        (runnerNutrition kipchogeLossRate kipchogeUptakeRate 0 s) ∧
      (∀ t ∈ Icc 0 kipchogeHorizon,
        0 < runnerFatEnergy kipchogeTau kipchogeUnitConv 0 kipchogeInitFat
          (glycGood kipchogeVVO2Max) f t) := by
  have hT : 0 ≤ kipchogeHorizon := by norm_num [kipchogeHorizon_def]
  have hτ : 0 < kipchogeTau := by norm_num [kipchogeTau_def]
  have ha : 0 ≤ kipchogeUnitConv := by norm_num [kipchogeUnitConv_def]
  have hc₃ : 0 ≤ kipchogeMassConv := by norm_num [kipchogeMassConv_def]
  have hc₄ : 0 ≤ kipchogeUptakeRate := by norm_num [kipchogeUptakeRate_def]
  have hd : 0 ≤ kipchogeLossRate := by norm_num [kipchogeLossRate_def]
  have hcont : Continuous (glycGood kipchogeVVO2Max) := by
    rw [glycGood_def]; exact continuous_glycVLa zero_lt_one kipchogeVVO2Max
  refine ⟨isRunnerODESolution_rollout hT hτ hcont hs hf, ?_⟩
  have hup_le := integral_nutritionUptake_le_add_integral_source
    (c₄ := kipchogeUptakeRate) hT hd le_rfl hs hs₀
  have hmass_up_le :
      (∫ r in (0 : ℝ)..kipchogeHorizon,
        kipchogeMassConv *
          nutritionUptake kipchogeUptakeRate
            (runnerNutrition kipchogeLossRate kipchogeUptakeRate 0 s r)) ≤
      (1 / 55 : ℝ) * 13000 := by
    rw [intervalIntegral.integral_const_mul, kipchogeMassConv_def]
    exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  have hthresh :
      ((1 - (1 / 10 : ℝ)) / (1 / 10 : ℝ)) *
        (kipchogeInitGlycogen +
          ∫ r in (0 : ℝ)..kipchogeHorizon,
            kipchogeMassConv *
              nutritionUptake kipchogeUptakeRate
                (runnerNutrition kipchogeLossRate kipchogeUptakeRate 0 s r)) <
      kipchogeInitFat := by
    rw [kipchogeInitGlycogen_def, kipchogeInitFat_def]; linarith
  exact runnerFatEnergy_pos_of_glycogen_nonneg hT hτ ha hc₃ hc₄ (by norm_num) (by norm_num)
    hcont (fun v _ ↦ by
      have hm := glycVLa_mem_Ico zero_lt_one kipchogeVVO2Max v
      exact ⟨hm.1, hm.2.le⟩)
    le_rfl le_rfl hs hf hs₀ hf₀ hEG hthresh

/-- Unconditional concrete non-zero trajectory witness on the Kipchoge benchmark: under constant
positive propulsive force `f(t) = 200 ≤ kipchogeMaxForce` and zero in-race nutrition `s = 0`, the
rollout solves `IsRunnerODESolution` on `[0, kipchogeHorizon]` with strictly positive velocity on
`(0, kipchogeHorizon]` and strictly positive glycogen and fat reserves throughout
`[0, kipchogeHorizon]`. -/
theorem kipchoge_const_force_admissible :
    IsRunnerODESolution kipchogeTau kipchogeUnitConv kipchogeMassConv
        kipchogeUptakeRate kipchogeLossRate kipchogeHorizon
        (glycGood kipchogeVVO2Max) 0 (fun _ ↦ 200)
        (runnerVelocity kipchogeTau 0 (fun _ ↦ 200))
        (runnerGlycogenEnergy kipchogeTau kipchogeUnitConv kipchogeMassConv
          kipchogeUptakeRate kipchogeLossRate 0 kipchogeInitGlycogen 0
          (glycGood kipchogeVVO2Max) 0 (fun _ ↦ 200))
        (runnerFatEnergy kipchogeTau kipchogeUnitConv 0 kipchogeInitFat
          (glycGood kipchogeVVO2Max) (fun _ ↦ 200))
        (runnerNutrition kipchogeLossRate kipchogeUptakeRate 0 0) ∧
      (∀ t ∈ Ioc 0 kipchogeHorizon,
        0 < runnerVelocity kipchogeTau 0 (fun _ ↦ 200) t) ∧
      (∀ t ∈ Icc 0 kipchogeHorizon,
        0 < runnerGlycogenEnergy kipchogeTau kipchogeUnitConv kipchogeMassConv
          kipchogeUptakeRate kipchogeLossRate 0 kipchogeInitGlycogen 0
          (glycGood kipchogeVVO2Max) 0 (fun _ ↦ 200) t) ∧
      (∀ t ∈ Icc 0 kipchogeHorizon,
        0 < runnerFatEnergy kipchogeTau kipchogeUnitConv 0 kipchogeInitFat
          (glycGood kipchogeVVO2Max) (fun _ ↦ 200) t) := by
  have hT : 0 ≤ kipchogeHorizon := by norm_num [kipchogeHorizon_def]
  have hτ : 0 < kipchogeTau := by norm_num [kipchogeTau_def]
  have hcont : Continuous (glycGood kipchogeVVO2Max) := by
    rw [glycGood_def]; exact continuous_glycVLa zero_lt_one kipchogeVVO2Max
  have hs : IntegrableOn (0 : ℝ → ℝ) (Icc 0 kipchogeHorizon) := integrableOn_zero
  have hf : IntegrableOn (fun _ : ℝ ↦ (200 : ℝ)) (Icc 0 kipchogeHorizon) :=
    (continuousOn_const (c := (200 : ℝ))).integrableOn_Icc
  have hs₀ : ∀ᵐ r ∂volume.restrict (Icc 0 kipchogeHorizon), 0 ≤ (0 : ℝ → ℝ) r :=
    Eventually.of_forall fun _ ↦ le_rfl
  have hf₀ : ∀ᵐ r ∂volume.restrict (Icc 0 kipchogeHorizon), 0 ≤ (fun _ : ℝ ↦ (200 : ℝ)) r :=
    Eventually.of_forall fun _ ↦ by norm_num
  have hV_pos : ∀ t ∈ Ioc 0 kipchogeHorizon,
      0 < runnerVelocity kipchogeTau 0 (fun _ ↦ 200) t := by
    intro t ht
    have hpos_imp : 0 < ∫ _ in (0 : ℝ)..t, (200 : ℝ) := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; linarith [ht.1]
    exact runnerVelocity_pos_of_integral_pos hτ le_rfl hf hf₀ ⟨ht.1.le, ht.2⟩ hpos_imp t
      ⟨le_rfl, ht.2⟩
  have hEG_pos : ∀ t ∈ Icc 0 kipchogeHorizon,
      0 < runnerGlycogenEnergy kipchogeTau kipchogeUnitConv kipchogeMassConv
        kipchogeUptakeRate kipchogeLossRate 0 kipchogeInitGlycogen 0
        (glycGood kipchogeVVO2Max) 0 (fun _ ↦ 200) t := by
    intro t ht
    have hV_cont := continuousOn_runnerVelocity (V₀ := 0) hT hτ hf
    have hN_cont := continuousOn_runnerNutrition
      (d := kipchogeLossRate) (c₄ := kipchogeUptakeRate) (N₀ := 0) hT hs
    have hi_G : IntervalIntegrable
        (fun r ↦ kipchogeMassConv *
          nutritionUptake kipchogeUptakeRate
            (runnerNutrition kipchogeLossRate kipchogeUptakeRate 0 0 r) -
          kipchogeUnitConv * (200 : ℝ) * runnerVelocity kipchogeTau 0 (fun _ ↦ 200) r *
            glycGood kipchogeVVO2Max (runnerVelocity kipchogeTau 0 (fun _ ↦ 200) r))
        volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((integrableOn_glycogenDrift kipchogeUnitConv kipchogeMassConv
          kipchogeUptakeRate hcont hf hV_cont hN_cont).mono_set (Icc_subset_Icc_right ht.2))
    set v200 := runnerVelocity kipchogeTau 0 (fun _ ↦ 200)
    have hpt : ∀ r ∈ Icc 0 t,
        (-2 / 3 : ℝ) ≤ kipchogeMassConv *
          nutritionUptake kipchogeUptakeRate
            (runnerNutrition kipchogeLossRate kipchogeUptakeRate 0 0 r) -
          kipchogeUnitConv * 200 * v200 r * glycGood kipchogeVVO2Max (v200 r) := fun r hr ↦ by
      have hrm : r ∈ Icc 0 kipchogeHorizon := ⟨hr.1, hr.2.trans ht.2⟩
      have hV_nn := runnerVelocity_nonneg (τ := kipchogeTau) le_rfl hf₀ r hrm
      have hV_le : v200 r ≤ 200 * (1 / 60 : ℝ) := by
        have hb := runnerVelocity_le_of_ae_le hτ le_rfl (by norm_num) hf
          (Eventually.of_forall fun _ ↦ le_rfl) r hrm
        change v200 r ≤ 0 + 200 * kipchogeTau at hb
        rwa [zero_add, kipchogeTau_def] at hb
      have hg_mem := glycVLa_mem_Ico zero_lt_one kipchogeVVO2Max (v200 r)
      simp only [runnerNutrition_zero_source, mul_zero, nutritionUptake_apply, zero_sub,
        glycGood_apply, kipchogeUnitConv_def]
      nlinarith [hg_mem.1, hg_mem.2]
    have hint_ge := intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const hi_G hpt
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
    rw [runnerGlycogenEnergy_apply, kipchogeInitGlycogen_def]; rw [kipchogeHorizon_def] at ht
    linarith [ht.2]
  have hmain := kipchoge_isRunnerODESolution_and_fatEnergy_pos hs hf hs₀ hf₀
    (by simp) (fun t ht ↦ (hEG_pos t ht).le)
  exact ⟨hmain.1, hV_pos, hEG_pos, hmain.2⟩

end Kipchoge

end Papers.arxiv_2208_10927
