module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Alexander Vladimirsky,
   "Optimal Driving Under Traffic Signal Uncertainty", arXiv:2201.04521,
   https://arxiv.org/abs/2201.04521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Core Definitions and Vehicle Dynamics

Formalizes the physical corridor parameters, canonical Euclidean state space, frictionless
point-mass vehicle dynamics, multi-criteria running cost, and controlled integral trajectories from
Sections 2, 4.3, and 5 of Mallory E. Gaspard and Alexander Vladimirsky, *"Optimal Driving Under
Traffic Signal Uncertainty"* (`arXiv:2201.04521`, CC BY 4.0).

## Main declarations

* `Papers.arxiv_2201_04521.TrafficSignal`, `benchmarkSignal`, `equalWeightSignal`: signalized
  corridor parameters $[d^*, \bar{d}]$, intersection $d_\ell$, speed limit $\bar{v}$, control
  bounds $[-\alpha, \beta]$, phase durations $(D_Y, D_R)$, and cost weights $(c_1, c_2, c_3)$.
* `Papers.arxiv_2201_04521.StateVec`, `stateVec`, `dCoord`, `vCoord`, `spatialDomain`,
  `openSpatialDomain`, `controlSet`, `dynField`, `runningCost`, `constituentRunningCost`.
* `Papers.arxiv_2201_04521.odeVel`, `odePos`, `odeTraj`: controlled state trajectories with
  concatenation, time-shift, splicing, integral-equation, and Lipschitz drift bounds.

## Source correspondence

* `problem_formulation.tex`:
  - Lines 3–23: `TrafficSignal`, `tR`, `tG`.
  - Lines 25–53 (`eqn:frictionless_dynamics`): `StateVec`, `stateVec`, `dCoord`, `vCoord`,
    `spatialDomain`, `openSpatialDomain`, `controlSet`, `dynField`, `odeVel`, `odePos`, `odeTraj`.
  - Lines 54–66 (`eqn:running_cost_ob_paper`): `runningCost`.
* `numerics.tex` lines 146–152: `fuelRunningCost`,
  `comfortRunningCost`, `timeRunningCost`, `constituentRunningCost`.
* `examples.tex` lines 6–7: `benchmarkSignal`, `equalWeightSignal`.

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_04521

open Filter InnerProductSpace MeasureTheory Metric Set Topology

/-! ### Signalized Corridor Parameters & Phase Transitions -/

section Parameters

/-- Physical road, traffic-signal, and running-cost configuration for a single-lane approach to
a single traffic signal (`d* < d_ℓ < d̄`, `0 < v̄, α, β, D_Y, D_R`, `0 ≤ c₁, c₂, c₃`). -/
structure TrafficSignal where
  /-- Target position downstream of the intersection ($d^* < d_\ell$). -/
  dStar : ℝ
  /-- Intersection position ($d^* < d_\ell < \bar{d}$). -/
  dEll : ℝ
  /-- Upper boundary of the road segment ($\bar{d} > d_\ell$). -/
  dBar : ℝ
  /-- Maximum legal vehicle speed ($\bar{v} > 0$). -/
  vBar : ℝ
  /-- Maximum braking deceleration magnitude ($\alpha > 0$, lower control bound $-\alpha$). -/
  alpha : ℝ
  /-- Maximum acceleration ($\beta > 0$, upper control bound $\beta$). -/
  beta : ℝ
  /-- Known duration of the yellow phase ($D_Y > 0$). -/
  DY : ℝ
  /-- Known duration of the red phase ($D_R > 0$). -/
  DR : ℝ
  /-- Fuel weight $c_1 \ge 0$ in $c_1 [a]_+ + c_2 a^2 + c_3$. -/
  c1 : ℝ
  /-- Comfort weight $c_2 \ge 0$ in $c_1 [a]_+ + c_2 a^2 + c_3$. -/
  c2 : ℝ
  /-- Travel-time weight $c_3 \ge 0$ in $c_1 [a]_+ + c_2 a^2 + c_3$. -/
  c3 : ℝ
  /-- Target lies strictly past the intersection. -/
  dStar_lt_dEll : dStar < dEll
  /-- Road approach extends strictly upstream of the intersection. -/
  dEll_lt_dBar : dEll < dBar
  /-- Speed limit is strictly positive. -/
  vBar_pos : 0 < vBar
  /-- Maximum braking magnitude is strictly positive. -/
  alpha_pos : 0 < alpha
  /-- Maximum acceleration is strictly positive. -/
  beta_pos : 0 < beta
  /-- Yellow phase duration is strictly positive. -/
  dy_pos : 0 < DY
  /-- Red phase duration is strictly positive. -/
  dr_pos : 0 < DR
  /-- Fuel weight is nonnegative. -/
  c1_nonneg : 0 ≤ c1
  /-- Comfort weight is nonnegative. -/
  c2_nonneg : 0 ≤ c2
  /-- Time weight is nonnegative. -/
  c3_nonneg : 0 ≤ c3

/-- Switching time $T_R = T_Y + D_Y$ from the yellow phase to the red phase. -/
def tR (S : TrafficSignal) (tY : ℝ) : ℝ := tY + S.DY

/-- Switching time $T_G = T_Y + D_Y + D_R$ from the red phase to the final green phase. -/
def tG (S : TrafficSignal) (tY : ℝ) : ℝ := tY + S.DY + S.DR

lemma tR_def (S : TrafficSignal) (tY : ℝ) : tR S tY = tY + S.DY := by have _ := S; rw [tR]
lemma tG_def (S : TrafficSignal) (tY : ℝ) : tG S tY = tY + S.DY + S.DR := by have _ := S; rw [tG]

@[simp, grind =] lemma tR_apply (S : TrafficSignal) (tY : ℝ) : tR S tY = tY + S.DY := by rw [tR]
@[simp, grind =] lemma tG_apply (S : TrafficSignal) (tY : ℝ) :
    tG S tY = tY + S.DY + S.DR := by rw [tG]

theorem tY_lt_tR (S : TrafficSignal) (tY : ℝ) : tY < tR S tY := by
  simp [S.dy_pos]

theorem tR_lt_tG (S : TrafficSignal) (tY : ℝ) : tR S tY < tG S tY := by
  simp [add_assoc, S.dr_pos]

theorem tY_lt_tG (S : TrafficSignal) (tY : ℝ) : tY < tG S tY :=
  (tY_lt_tR S tY).trans (tR_lt_tG S tY)

theorem tG_eq_tR_add_dr (S : TrafficSignal) (tY : ℝ) : tG S tY = tR S tY + S.DR := by
  rw [tG_def S, tR_def S, add_assoc]

theorem dStar_lt_dBar (S : TrafficSignal) : S.dStar < S.dBar :=
  S.dStar_lt_dEll.trans S.dEll_lt_dBar

/-- Section 5 benchmark traffic-signal corridor ($\bar{v} = 20.12$, $\alpha = \beta = 3.8$,
$D_Y = 3$, $D_R = 60$, $d^* = -100$, $d_\ell = 0$, $\bar{d} = 100$) with weights $(c_1, c_2, c_3)$.
-/
def benchmarkSignal (c1 c2 c3 : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    TrafficSignal where
  dStar := -100
  dEll := 0
  dBar := 100
  vBar := 2012 / 100
  alpha := 38 / 10
  beta := 38 / 10
  DY := 3
  DR := 60
  c1 := c1
  c2 := c2
  c3 := c3
  dStar_lt_dEll := by norm_num
  dEll_lt_dBar := by norm_num
  vBar_pos := by norm_num
  alpha_pos := by norm_num
  beta_pos := by norm_num
  dy_pos := by norm_num
  dr_pos := by norm_num
  c1_nonneg := hc1
  c2_nonneg := hc2
  c3_nonneg := hc3

@[simp] lemma benchmarkSignal_dStar (c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    (benchmarkSignal c1 c2 c3 h1 h2 h3).dStar = -100 := by rw [benchmarkSignal]
@[simp] lemma benchmarkSignal_dEll (c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    (benchmarkSignal c1 c2 c3 h1 h2 h3).dEll = 0 := by rw [benchmarkSignal]
@[simp] lemma benchmarkSignal_dBar (c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    (benchmarkSignal c1 c2 c3 h1 h2 h3).dBar = 100 := by rw [benchmarkSignal]
@[simp] lemma benchmarkSignal_vBar (c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    (benchmarkSignal c1 c2 c3 h1 h2 h3).vBar = 2012 / 100 := by rw [benchmarkSignal]
@[simp] lemma benchmarkSignal_alpha (c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    (benchmarkSignal c1 c2 c3 h1 h2 h3).alpha = 38 / 10 := by rw [benchmarkSignal]
@[simp] lemma benchmarkSignal_beta (c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    (benchmarkSignal c1 c2 c3 h1 h2 h3).beta = 38 / 10 := by rw [benchmarkSignal]
@[simp] lemma benchmarkSignal_dy (c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    (benchmarkSignal c1 c2 c3 h1 h2 h3).DY = 3 := by rw [benchmarkSignal]
@[simp] lemma benchmarkSignal_dr (c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    (benchmarkSignal c1 c2 c3 h1 h2 h3).DR = 60 := by rw [benchmarkSignal]
@[simp] lemma benchmarkSignal_c1 (c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    (benchmarkSignal c1 c2 c3 h1 h2 h3).c1 = c1 := by rw [benchmarkSignal]
@[simp] lemma benchmarkSignal_c2 (c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    (benchmarkSignal c1 c2 c3 h1 h2 h3).c2 = c2 := by rw [benchmarkSignal]
@[simp] lemma benchmarkSignal_c3 (c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    (benchmarkSignal c1 c2 c3 h1 h2 h3).c3 = c3 := by rw [benchmarkSignal]

/-- Benchmark traffic-signal configuration with equal objective weights $(1/3, 1/3, 1/3)$. -/
def equalWeightSignal : TrafficSignal :=
  benchmarkSignal (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)

lemma equalWeightSignal_def :
    equalWeightSignal =
      benchmarkSignal (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) := by
  rw [equalWeightSignal]

@[simp] lemma equalWeightSignal_dStar : equalWeightSignal.dStar = -100 := by
  simp [equalWeightSignal_def]
@[simp] lemma equalWeightSignal_dEll : equalWeightSignal.dEll = 0 := by
  simp [equalWeightSignal_def]
@[simp] lemma equalWeightSignal_dBar : equalWeightSignal.dBar = 100 := by
  simp [equalWeightSignal_def]
@[simp] lemma equalWeightSignal_vBar : equalWeightSignal.vBar = 2012 / 100 := by
  simp [equalWeightSignal_def]
@[simp] lemma equalWeightSignal_alpha : equalWeightSignal.alpha = 38 / 10 := by
  simp [equalWeightSignal_def]
@[simp] lemma equalWeightSignal_beta : equalWeightSignal.beta = 38 / 10 := by
  simp [equalWeightSignal_def]
@[simp] lemma equalWeightSignal_dy : equalWeightSignal.DY = 3 := by
  simp [equalWeightSignal_def]
@[simp] lemma equalWeightSignal_dr : equalWeightSignal.DR = 60 := by
  simp [equalWeightSignal_def]
@[simp] lemma equalWeightSignal_c1 : equalWeightSignal.c1 = 1 / 3 := by
  simp [equalWeightSignal_def]
@[simp] lemma equalWeightSignal_c2 : equalWeightSignal.c2 = 1 / 3 := by
  simp [equalWeightSignal_def]
@[simp] lemma equalWeightSignal_c3 : equalWeightSignal.c3 = 1 / 3 := by
  simp [equalWeightSignal_def]

end Parameters

/-! ### Canonical State Space, Vector Field & Running Cost -/

section StateAndDynamics

/-- Two-dimensional state $(d, v)^T$ carried by Mathlib's canonical Euclidean space. -/
abbrev StateVec : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct `StateVec` from position `d` and velocity `v`. -/
def stateVec (d v : ℝ) : StateVec :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![d, v]

/-- Position coordinate $d$ of a state `x : StateVec`. -/
def dCoord (x : StateVec) : ℝ := x 0

/-- Velocity coordinate $v$ of a state `x : StateVec`. -/
def vCoord (x : StateVec) : ℝ := x 1

lemma stateVec_def (d v : ℝ) :
    stateVec d v = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![d, v] := by rw [stateVec]
lemma dCoord_def (x : StateVec) : dCoord x = x 0 := by rw [dCoord]
lemma vCoord_def (x : StateVec) : vCoord x = x 1 := by rw [vCoord]

@[simp, grind =] lemma dCoord_stateVec (d v : ℝ) : dCoord (stateVec d v) = d := by
  simp [dCoord_def, stateVec_def]

@[simp, grind =] lemma vCoord_stateVec (d v : ℝ) : vCoord (stateVec d v) = v := by
  simp [vCoord_def, stateVec_def]

@[simp] lemma stateVec_eta (x : StateVec) : stateVec (dCoord x) (vCoord x) = x := by
  ext i
  fin_cases i <;> simp [dCoord_def, vCoord_def, stateVec_def]

theorem stateVec_inj {d₁ d₂ v₁ v₂ : ℝ} (h : stateVec d₁ v₁ = stateVec d₂ v₂) :
    d₁ = d₂ ∧ v₁ = v₂ :=
  ⟨by simpa using congrArg dCoord h, by simpa using congrArg vCoord h⟩

@[simp] lemma stateVec_add (d₁ v₁ d₂ v₂ : ℝ) :
    stateVec d₁ v₁ + stateVec d₂ v₂ = stateVec (d₁ + d₂) (v₁ + v₂) := by
  ext i
  fin_cases i <;> simp [stateVec_def]

@[simp] lemma stateVec_sub (d₁ v₁ d₂ v₂ : ℝ) :
    stateVec d₁ v₁ - stateVec d₂ v₂ = stateVec (d₁ - d₂) (v₁ - v₂) := by
  ext i
  fin_cases i <;> simp [stateVec_def]

@[simp] lemma stateVec_smul (c d v : ℝ) :
    c • stateVec d v = stateVec (c * d) (c * v) := by
  ext i
  fin_cases i <;> simp [stateVec_def]

@[simp] lemma dCoord_add (x y : StateVec) : dCoord (x + y) = dCoord x + dCoord y := by
  rw [dCoord_def, dCoord_def, dCoord_def]; rfl
@[simp] lemma vCoord_add (x y : StateVec) : vCoord (x + y) = vCoord x + vCoord y := by
  rw [vCoord_def, vCoord_def, vCoord_def]; rfl
@[simp] lemma dCoord_sub (x y : StateVec) : dCoord (x - y) = dCoord x - dCoord y := by
  rw [dCoord_def, dCoord_def, dCoord_def]; rfl
@[simp] lemma vCoord_sub (x y : StateVec) : vCoord (x - y) = vCoord x - vCoord y := by
  rw [vCoord_def, vCoord_def, vCoord_def]; rfl
@[simp] lemma dCoord_smul (c : ℝ) (x : StateVec) : dCoord (c • x) = c * dCoord x := by
  rw [dCoord_def, dCoord_def]; rfl
@[simp] lemma vCoord_smul (c : ℝ) (x : StateVec) : vCoord (c • x) = c * vCoord x := by
  rw [vCoord_def, vCoord_def]; rfl

@[simp] lemma inner_stateVec (d₁ v₁ d₂ v₂ : ℝ) :
    ⟪stateVec d₁ v₁, stateVec d₂ v₂⟫_ℝ = d₁ * d₂ + v₁ * v₂ := by
  rw [PiLp.inner_apply]
  simp [stateVec_def, Fin.sum_univ_two, mul_comm]

lemma continuous_dCoord : Continuous dCoord := by
  rw [show dCoord = fun x : StateVec ↦ x 0 from funext dCoord_def]
  exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0

lemma continuous_vCoord : Continuous vCoord := by
  rw [show vCoord = fun x : StateVec ↦ x 1 from funext vCoord_def]
  exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1

lemma continuous_stateVec : Continuous (fun p : ℝ × ℝ ↦ stateVec p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ stateVec p.1 p.2) =
      fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2] from
    funext fun p ↦ stateVec_def p.1 p.2]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- Closed spatial state box $[d^*, \bar{d}] \times [0, \bar{v}]$ inside `StateVec`. -/
def spatialDomain (S : TrafficSignal) : Set StateVec :=
  {x | dCoord x ∈ Set.Icc S.dStar S.dBar ∧ vCoord x ∈ Set.Icc 0 S.vBar}

/-- Open interior $(d^*, \bar{d}) \times (0, \bar{v})$ of the spatial state domain. -/
def openSpatialDomain (S : TrafficSignal) : Set StateVec :=
  {x | dCoord x ∈ Set.Ioo S.dStar S.dBar ∧ vCoord x ∈ Set.Ioo 0 S.vBar}

/-- Admissible acceleration control set $A = [-\alpha, \beta]$. -/
def controlSet (S : TrafficSignal) : Set ℝ :=
  Set.Icc (-S.alpha) S.beta

/-- Frictionless point-mass dynamics $\boldsymbol{f}(\x, a) = [-v, a]^T$
(`eqn:frictionless_dynamics`). -/
def dynField (x : StateVec) (a : ℝ) : StateVec :=
  stateVec (-vCoord x) a

/-- Combined fuel, acceleration-discomfort, and time running cost
$K(\x, a) = c_1 [a]_+ + c_2 a^2 + c_3$ (`eqn:running_cost_ob_paper`). -/
def runningCost (S : TrafficSignal) (_x : StateVec) (a : ℝ) : ℝ :=
  S.c1 * max a 0 + S.c2 * a ^ 2 + S.c3

/-- Constituent fuel-consumption running cost $K_1(a) = \gamma [a]_+$ (`numerics.tex:149`). -/
def fuelRunningCost (gamma a : ℝ) : ℝ := gamma * max a 0

/-- Constituent acceleration-discomfort running cost $K_2(a) = a^2$ (`numerics.tex:149`). -/
def comfortRunningCost (a : ℝ) : ℝ := a ^ 2

/-- Constituent travel-time running cost $K_3(a) = 1$ (`numerics.tex:149`). -/
def timeRunningCost (_a : ℝ) : ℝ := 1

/-- Vector $(K_1, K_2, K_3)$ of constituent running costs with fuel proportionality $\gamma$. -/
def constituentRunningCost (gamma a : ℝ) : Fin 3 → ℝ :=
  ![fuelRunningCost gamma a, comfortRunningCost a, timeRunningCost a]

lemma spatialDomain_def (S : TrafficSignal) :
    spatialDomain S = {x | dCoord x ∈ Set.Icc S.dStar S.dBar ∧ vCoord x ∈ Set.Icc 0 S.vBar} := by
  have _ := S; rw [spatialDomain]

lemma openSpatialDomain_def (S : TrafficSignal) :
    openSpatialDomain S =
      {x | dCoord x ∈ Set.Ioo S.dStar S.dBar ∧ vCoord x ∈ Set.Ioo 0 S.vBar} := by
  have _ := S; rw [openSpatialDomain]

lemma controlSet_def (S : TrafficSignal) : controlSet S = Set.Icc (-S.alpha) S.beta := by
  have _ := S; rw [controlSet]

lemma dynField_def : dynField = fun x a ↦ stateVec (-vCoord x) a := by ext x a; rw [dynField]

lemma runningCost_def (S : TrafficSignal) :
    runningCost S = fun _x a ↦ S.c1 * max a 0 + S.c2 * a ^ 2 + S.c3 := by
  have _ := S; ext x a; rw [runningCost]

lemma fuelRunningCost_def (gamma a : ℝ) : fuelRunningCost gamma a = gamma * max a 0 := by
  rw [fuelRunningCost]
lemma comfortRunningCost_def (a : ℝ) : comfortRunningCost a = a ^ 2 := by rw [comfortRunningCost]
lemma timeRunningCost_def (a : ℝ) : timeRunningCost a = 1 := by rw [timeRunningCost]
lemma constituentRunningCost_def (gamma a : ℝ) :
    constituentRunningCost gamma a =
      ![fuelRunningCost gamma a, comfortRunningCost a, timeRunningCost a] := by
  rw [constituentRunningCost]

@[simp, grind =] lemma mem_spatialDomain_iff {S : TrafficSignal} {x : StateVec} :
    x ∈ spatialDomain S ↔ dCoord x ∈ Set.Icc S.dStar S.dBar ∧ vCoord x ∈ Set.Icc 0 S.vBar := by
  rw [spatialDomain_def]; rfl

@[simp, grind =] lemma mem_openSpatialDomain_iff {S : TrafficSignal} {x : StateVec} :
    x ∈ openSpatialDomain S ↔
      dCoord x ∈ Set.Ioo S.dStar S.dBar ∧ vCoord x ∈ Set.Ioo 0 S.vBar := by
  rw [openSpatialDomain_def]; rfl

@[simp, grind =] lemma mem_controlSet_iff {S : TrafficSignal} {a : ℝ} :
    a ∈ controlSet S ↔ a ∈ Set.Icc (-S.alpha) S.beta := by
  rw [controlSet_def]

@[simp, grind =] lemma dynField_apply (x : StateVec) (a : ℝ) :
    dynField x a = stateVec (-vCoord x) a := by rw [dynField]

@[simp, grind =] lemma runningCost_apply (S : TrafficSignal) (x : StateVec) (a : ℝ) :
    runningCost S x a = S.c1 * max a 0 + S.c2 * a ^ 2 + S.c3 := by rw [runningCost]

@[simp, grind =] lemma fuelRunningCost_apply (gamma a : ℝ) :
    fuelRunningCost gamma a = gamma * max a 0 := by rw [fuelRunningCost]

@[simp, grind =] lemma comfortRunningCost_apply (a : ℝ) : comfortRunningCost a = a ^ 2 := by
  rw [comfortRunningCost]

@[simp, grind =] lemma timeRunningCost_apply (a : ℝ) : timeRunningCost a = 1 := by
  rw [timeRunningCost]

theorem runningCost_eq_weighted_constituents (S : TrafficSignal) (x : StateVec) (a : ℝ)
    {gamma : ℝ} (hg : gamma ≠ 0) :
    runningCost S x a =
      (S.c1 / gamma) * fuelRunningCost gamma a + S.c2 * comfortRunningCost a +
        S.c3 * timeRunningCost a := by
  simp only [runningCost_apply S, fuelRunningCost_apply, comfortRunningCost_apply,
    timeRunningCost_apply]
  field_simp [hg]

theorem isOpen_openSpatialDomain (S : TrafficSignal) : IsOpen (openSpatialDomain S) := by
  rw [openSpatialDomain_def]
  have h1 : IsOpen {x : StateVec | dCoord x ∈ Set.Ioo S.dStar S.dBar} :=
    isOpen_Ioo.preimage continuous_dCoord
  have h2 : IsOpen {x : StateVec | vCoord x ∈ Set.Ioo 0 S.vBar} :=
    isOpen_Ioo.preimage continuous_vCoord
  exact h1.inter h2

theorem openSpatialDomain_subset_spatialDomain (S : TrafficSignal) :
    openSpatialDomain S ⊆ spatialDomain S := fun _ hx ↦ by
  rw [mem_openSpatialDomain_iff] at hx
  exact mem_spatialDomain_iff.mpr ⟨Set.Ioo_subset_Icc_self hx.1, Set.Ioo_subset_Icc_self hx.2⟩

theorem isCompact_controlSet (S : TrafficSignal) : IsCompact (controlSet S) := by
  rw [controlSet_def S]
  exact isCompact_Icc

theorem controlSet_nonempty (S : TrafficSignal) : (controlSet S).Nonempty :=
  ⟨0, by simp [S.alpha_pos.le, S.beta_pos.le]⟩

theorem convex_controlSet (S : TrafficSignal) : Convex ℝ (controlSet S) := by
  rw [controlSet_def]
  exact convex_Icc (-S.alpha) S.beta

theorem zero_mem_controlSet (S : TrafficSignal) : (0 : ℝ) ∈ controlSet S := by
  simp [S.alpha_pos.le, S.beta_pos.le]

theorem neg_alpha_mem_controlSet (S : TrafficSignal) : -S.alpha ∈ controlSet S := by
  simp only [mem_controlSet_iff, Set.mem_Icc]
  exact ⟨le_rfl, by linarith [S.alpha_pos, S.beta_pos]⟩

theorem beta_mem_controlSet (S : TrafficSignal) : S.beta ∈ controlSet S := by
  simp only [mem_controlSet_iff, Set.mem_Icc]
  exact ⟨by linarith [S.alpha_pos, S.beta_pos], le_rfl⟩

theorem runningCost_nonneg (S : TrafficSignal) (x : StateVec) (a : ℝ) :
    0 ≤ runningCost S x a := by
  rw [runningCost_apply]
  have h1 : 0 ≤ S.c1 * max a 0 := mul_nonneg S.c1_nonneg (le_max_right a 0)
  have h2 : 0 ≤ S.c2 * a ^ 2 := mul_nonneg S.c2_nonneg (sq_nonneg a)
  linarith [S.c3_nonneg]

theorem c3_le_runningCost (S : TrafficSignal) (x : StateVec) (a : ℝ) :
    S.c3 ≤ runningCost S x a := by
  rw [runningCost_apply]
  have h1 : 0 ≤ S.c1 * max a 0 := mul_nonneg S.c1_nonneg (le_max_right a 0)
  have h2 : 0 ≤ S.c2 * a ^ 2 := mul_nonneg S.c2_nonneg (sq_nonneg a)
  linarith

theorem continuous_dynField : Continuous (fun p : StateVec × ℝ ↦ dynField p.1 p.2) := by
  rw [show (fun p : StateVec × ℝ ↦ dynField p.1 p.2) =
      fun p ↦ stateVec (-vCoord p.1) p.2 from funext fun p ↦ dynField_apply p.1 p.2]
  exact continuous_stateVec.comp ((continuous_vCoord.comp continuous_fst).neg.prodMk continuous_snd)

theorem continuous_runningCost (S : TrafficSignal) :
    Continuous (fun p : StateVec × ℝ ↦ runningCost S p.1 p.2) := by
  rw [show (fun p : StateVec × ℝ ↦ runningCost S p.1 p.2) =
      fun p ↦ S.c1 * max p.2 0 + S.c2 * p.2 ^ 2 + S.c3 from
    funext fun p ↦ runningCost_apply S p.1 p.2]
  fun_prop

theorem convexOn_runningCost_control (S : TrafficSignal) (x : StateVec) :
    ConvexOn ℝ (controlSet S) (fun a ↦ runningCost S x a) := by
  refine ⟨convex_controlSet S, fun a _ b _ u v hu hv huv ↦ ?_⟩
  simp only [runningCost_apply, smul_eq_mul]
  have hmax : max (u * a + v * b) 0 ≤ u * max a 0 + v * max b 0 := by
    refine max_le ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left a 0) hu)
        (mul_le_mul_of_nonneg_left (le_max_left b 0) hv)
    · calc (0 : ℝ) = u * 0 + v * 0 := by ring
        _ ≤ u * max a 0 + v * max b 0 :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_right a 0) hu)
            (mul_le_mul_of_nonneg_left (le_max_right b 0) hv)
  have hsq : (u * a + v * b) ^ 2 ≤ u * a ^ 2 + v * b ^ 2 := by
    have hdiff : u * a ^ 2 + v * b ^ 2 - (u * a + v * b) ^ 2 = u * v * (a - b) ^ 2 := by
      calc u * a ^ 2 + v * b ^ 2 - (u * a + v * b) ^ 2
          = (u + v) * (u * a ^ 2 + v * b ^ 2) - (u * a + v * b) ^ 2 := by rw [huv, one_mul]
        _ = u * v * (a - b) ^ 2 := by ring
    have hnn : 0 ≤ u * v * (a - b) ^ 2 := mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)
    linarith
  have h1 := mul_le_mul_of_nonneg_left hmax S.c1_nonneg
  have h2 := mul_le_mul_of_nonneg_left hsq S.c2_nonneg
  linarith [show S.c3 = u * S.c3 + v * S.c3 by calc S.c3 = (u + v) * S.c3 := by rw [huv, one_mul]
    _ = u * S.c3 + v * S.c3 := by ring]

end StateAndDynamics

/-! ### Controlled ODE Trajectories -/

section Trajectories

/-- Velocity trajectory $v(r) = v_0 + \int_t^r a(s)\,ds$. -/
def odeVel (t v₀ : ℝ) (a : ℝ → ℝ) (r : ℝ) : ℝ :=
  v₀ + ∫ s in t..r, a s

/-- Position trajectory $d(r) = d_0 - \int_t^r v(s)\,ds$. -/
def odePos (t d₀ v₀ : ℝ) (a : ℝ → ℝ) (r : ℝ) : ℝ :=
  d₀ - ∫ s in t..r, odeVel t v₀ a s

/-- Controlled state trajectory $\y(r) = (d(r), v(r))^T$ starting from $\y(t) = \x$. -/
def odeTraj (t : ℝ) (x : StateVec) (a : ℝ → ℝ) (r : ℝ) : StateVec :=
  stateVec (odePos t (dCoord x) (vCoord x) a r) (odeVel t (vCoord x) a r)

lemma odeVel_def (t v₀ : ℝ) (a : ℝ → ℝ) (r : ℝ) : odeVel t v₀ a r = v₀ + ∫ s in t..r, a s := by
  rw [odeVel]
lemma odePos_def (t d₀ v₀ : ℝ) (a : ℝ → ℝ) (r : ℝ) :
    odePos t d₀ v₀ a r = d₀ - ∫ s in t..r, odeVel t v₀ a s := by rw [odePos]
lemma odeTraj_def (t : ℝ) (x : StateVec) (a : ℝ → ℝ) (r : ℝ) :
    odeTraj t x a r = stateVec (odePos t (dCoord x) (vCoord x) a r) (odeVel t (vCoord x) a r) := by
  rw [odeTraj]

@[simp, grind =] lemma odeVel_self (t v₀ : ℝ) (a : ℝ → ℝ) : odeVel t v₀ a t = v₀ := by
  simp [odeVel_def]

@[simp, grind =] lemma odePos_self (t d₀ v₀ : ℝ) (a : ℝ → ℝ) : odePos t d₀ v₀ a t = d₀ := by
  simp [odePos_def]

@[simp, grind =] lemma odeTraj_self (t : ℝ) (x : StateVec) (a : ℝ → ℝ) : odeTraj t x a t = x := by
  simp [odeTraj_def]

@[simp] lemma dCoord_odeTraj (t : ℝ) (x : StateVec) (a : ℝ → ℝ) (r : ℝ) :
    dCoord (odeTraj t x a r) = odePos t (dCoord x) (vCoord x) a r := by
  simp [odeTraj_def]

@[simp] lemma vCoord_odeTraj (t : ℝ) (x : StateVec) (a : ℝ → ℝ) (r : ℝ) :
    vCoord (odeTraj t x a r) = odeVel t (vCoord x) a r := by
  simp [odeTraj_def]

theorem control_norm_bound {S : TrafficSignal} {a : ℝ → ℝ}
    (ha_mem : ∀ s, a s ∈ controlSet S) (s : ℝ) :
    ‖a s‖ ≤ max S.alpha S.beta := by
  have hmem := mem_controlSet_iff.mp (ha_mem s)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le_neg (le_max_left S.alpha S.beta)).trans hmem.1,
    hmem.2.trans (le_max_right S.alpha S.beta)⟩

/-- Any measurable bounded function is interval-integrable on every compact interval. -/
theorem intervalIntegrable_of_measurable_bounded {a : ℝ → ℝ} (ha_meas : Measurable a)
    {M : ℝ} (ha_bdd : ∀ s, ‖a s‖ ≤ M) (s₁ s₂ : ℝ) :
    IntervalIntegrable a volume s₁ s₂ :=
  (intervalIntegrable_const (c := M)).mono_fun' ha_meas.aestronglyMeasurable
    (ae_of_all _ ha_bdd)

/-- Any measurable `controlSet S`-valued control is interval-integrable on every interval. -/
theorem intervalIntegrable_of_mem_controlSet {S : TrafficSignal} {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S) (s₁ s₂ : ℝ) :
    IntervalIntegrable a volume s₁ s₂ :=
  intervalIntegrable_of_measurable_bounded ha_meas (control_norm_bound ha_mem) s₁ s₂

theorem continuous_odeVel_of_bounded {t v₀ : ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    {M : ℝ} (ha_bdd : ∀ s, ‖a s‖ ≤ M) :
    Continuous (odeVel t v₀ a) := by
  rw [show odeVel t v₀ a = fun r ↦ v₀ + ∫ s in t..r, a s from funext (odeVel_def t v₀ a)]
  have hint := intervalIntegrable_of_measurable_bounded ha_meas ha_bdd
  exact continuous_const.add (intervalIntegral.continuous_primitive hint t)

theorem continuous_odePos_of_bounded {t d₀ v₀ : ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    {M : ℝ} (ha_bdd : ∀ s, ‖a s‖ ≤ M) :
    Continuous (odePos t d₀ v₀ a) := by
  rw [show odePos t d₀ v₀ a = fun r ↦ d₀ - ∫ s in t..r, odeVel t v₀ a s from
    funext (odePos_def t d₀ v₀ a)]
  have hv_cont : Continuous (odeVel t v₀ a) := continuous_odeVel_of_bounded ha_meas ha_bdd
  exact continuous_const.sub
    (intervalIntegral.continuous_primitive (fun a₁ b₁ ↦ hv_cont.intervalIntegrable a₁ b₁) t)

theorem continuous_odeTraj_of_mem_controlSet {S : TrafficSignal} {t : ℝ} {x : StateVec}
    {a : ℝ → ℝ} (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S) :
    Continuous (odeTraj t x a) := by
  rw [show odeTraj t x a =
      fun r ↦ stateVec (odePos t (dCoord x) (vCoord x) a r) (odeVel t (vCoord x) a r) from
    funext (odeTraj_def t x a)]
  exact continuous_stateVec.comp
    ((continuous_odePos_of_bounded ha_meas (control_norm_bound ha_mem)).prodMk
      (continuous_odeVel_of_bounded ha_meas (control_norm_bound ha_mem)))

theorem hasDerivAt_odePos_of_bounded {t d₀ v₀ : ℝ} {a : ℝ → ℝ} (ha_meas : Measurable a)
    {M : ℝ} (ha_bdd : ∀ s, ‖a s‖ ≤ M) (r : ℝ) :
    HasDerivAt (odePos t d₀ v₀ a) (-odeVel t v₀ a r) r := by
  rw [show odePos t d₀ v₀ a = fun u ↦ d₀ - ∫ s in t..u, odeVel t v₀ a s from
    funext (odePos_def t d₀ v₀ a)]
  have hv_cont : Continuous (odeVel t v₀ a) := continuous_odeVel_of_bounded ha_meas ha_bdd
  have hint : HasDerivAt (fun u ↦ ∫ s in t..u, odeVel t v₀ a s) (odeVel t v₀ a r) r :=
    intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable t r)
      (hv_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hv_cont.continuousAt
  exact hint.const_sub d₀

theorem odeVel_const (t v₀ c r : ℝ) :
    odeVel t v₀ (fun _ ↦ c) r = v₀ + c * (r - t) := by
  rw [odeVel_def, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

theorem odePos_const (t d₀ v₀ c r : ℝ) :
    odePos t d₀ v₀ (fun _ ↦ c) r = d₀ - v₀ * (r - t) - (c / 2) * (r - t) ^ 2 := by
  rw [odePos_def]
  have hfun : (fun s ↦ odeVel t v₀ (fun _ ↦ c) s) = fun s ↦ v₀ + c * (s - t) :=
    funext (odeVel_const t v₀ c)
  rw [hfun]
  have hd : ∀ s ∈ Set.uIcc t r,
      HasDerivAt (fun u ↦ v₀ * (u - t) + (c / 2) * (u - t) ^ 2) (v₀ + c * (s - t)) s := by
    intro s _
    have h1 : HasDerivAt (fun u ↦ u - t) 1 s := (hasDerivAt_id s).sub_const t
    have h2 : HasDerivAt (fun u ↦ v₀ * (u - t)) (v₀ * 1) s := h1.const_mul v₀
    have h3 : HasDerivAt (fun u ↦ (u - t) ^ 2) ((2 : ℕ) * (s - t) ^ (2 - 1) * 1) s :=
      h1.pow 2
    have h4 : HasDerivAt (fun u ↦ (c / 2) * (u - t) ^ 2)
        ((c / 2) * ((2 : ℕ) * (s - t) ^ (2 - 1) * 1)) s := h3.const_mul (c / 2)
    convert h2.add h4 using 1
    push_cast
    ring
  have hint : IntervalIntegrable (fun s ↦ v₀ + c * (s - t)) volume t r :=
    (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable t r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

theorem odeTraj_const (t d₀ v₀ c r : ℝ) :
    odeTraj t (stateVec d₀ v₀) (fun _ ↦ c) r =
      stateVec (d₀ - v₀ * (r - t) - (c / 2) * (r - t) ^ 2) (v₀ + c * (r - t)) := by
  simp [odeTraj_def, odePos_const, odeVel_const]

theorem hasDerivAt_odeTraj_const (t : ℝ) (x : StateVec) (c r : ℝ) :
    HasDerivAt (odeTraj t x (fun _ ↦ c)) (dynField (odeTraj t x (fun _ ↦ c) r) c) r := by
  have h1 : HasDerivAt (odePos t (dCoord x) (vCoord x) (fun _ ↦ c))
      (-odeVel t (vCoord x) (fun _ ↦ c) r) r :=
    hasDerivAt_odePos_of_bounded measurable_const (fun _ ↦ le_rfl) r
  have h2 : HasDerivAt (odeVel t (vCoord x) (fun _ ↦ c)) c r := by
    rw [show odeVel t (vCoord x) (fun _ ↦ c) = fun u ↦ vCoord x + c * (u - t) from
      funext (odeVel_const t (vCoord x) c)]
    have hsub : HasDerivAt (fun u ↦ u - t) 1 r := (hasDerivAt_id r).sub_const t
    convert (hasDerivAt_const r (vCoord x)).add (hsub.const_mul c) using 1
    ring
  convert (h1.smul_const (stateVec 1 0)).add (h2.smul_const (stateVec 0 1)) using 1
  · ext u
    simp [odeTraj_def, stateVec_smul, stateVec_add]
  · ext i
    fin_cases i <;> simp [dynField_apply, vCoord_odeTraj, stateVec_def]

theorem odeVel_concat {t₀ t₁ r v₀ : ℝ} {a : ℝ → ℝ}
    (ha01 : IntervalIntegrable a volume t₀ t₁) (ha1r : IntervalIntegrable a volume t₁ r) :
    odeVel t₁ (odeVel t₀ v₀ a t₁) a r = odeVel t₀ v₀ a r := by
  simp only [odeVel_def, add_assoc, intervalIntegral.integral_add_adjacent_intervals ha01 ha1r]

theorem odePos_concat {t₀ t₁ r d₀ v₀ : ℝ} {a : ℝ → ℝ}
    (ha_int : ∀ s₁ s₂, IntervalIntegrable a volume s₁ s₂)
    (hv01 : IntervalIntegrable (odeVel t₀ v₀ a) volume t₀ t₁)
    (hv1r : IntervalIntegrable (odeVel t₀ v₀ a) volume t₁ r) :
    odePos t₁ (odePos t₀ d₀ v₀ a t₁) (odeVel t₀ v₀ a t₁) a r = odePos t₀ d₀ v₀ a r := by
  have hcongr : ∫ s in t₁..r, odeVel t₁ (odeVel t₀ v₀ a t₁) a s =
      ∫ s in t₁..r, odeVel t₀ v₀ a s :=
    intervalIntegral.integral_congr fun s _ ↦ odeVel_concat (ha_int t₀ t₁) (ha_int t₁ s)
  simp only [odePos_def, hcongr]
  have hadd := intervalIntegral.integral_add_adjacent_intervals hv01 hv1r
  linarith

theorem odeTraj_concat {S : TrafficSignal} {t₀ t₁ r : ℝ} {x : StateVec} {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S) :
    odeTraj t₁ (odeTraj t₀ x a t₁) a r = odeTraj t₀ x a r := by
  have ha_int := intervalIntegrable_of_mem_controlSet ha_meas ha_mem
  have hvc := continuous_odeVel_of_bounded ha_meas (control_norm_bound ha_mem)
    (t := t₀) (v₀ := vCoord x)
  rw [odeTraj_def, dCoord_odeTraj, vCoord_odeTraj,
    odePos_concat ha_int (hvc.intervalIntegrable t₀ t₁) (hvc.intervalIntegrable t₁ r),
    odeVel_concat (ha_int t₀ t₁) (ha_int t₁ r), ← odeTraj_def]

/-- Shifting time origin leaves `odeTraj` invariant. -/
theorem odeTraj_shift (t₀ s r : ℝ) (x : StateVec) (a : ℝ → ℝ) :
    odeTraj (t₀ + s) x (fun θ ↦ a (θ - s)) (r + s) = odeTraj t₀ x a r := by
  have hv : ∀ u, odeVel (t₀ + s) (vCoord x) (fun θ ↦ a (θ - s)) (u + s) =
      odeVel t₀ (vCoord x) a u := by
    intro u
    simp only [odeVel_def]
    rw [intervalIntegral.integral_comp_sub_right a s]
    simp
  have hp : odePos (t₀ + s) (dCoord x) (vCoord x) (fun θ ↦ a (θ - s)) (r + s) =
      odePos t₀ (dCoord x) (vCoord x) a r := by
    simp only [odePos_def]
    have hcomp : ∫ θ in (t₀ + s)..(r + s), odeVel (t₀ + s) (vCoord x) (fun θ ↦ a (θ - s)) θ =
        ∫ u in t₀..r, odeVel (t₀ + s) (vCoord x) (fun θ ↦ a (θ - s)) (u + s) := by
      simp [add_comm]
    rw [hcomp]
    exact congrArg (dCoord x - ·) (intervalIntegral.integral_congr fun u _ ↦ hv u)
  rw [odeTraj_def, odeTraj_def, hp, hv r]

/-- Agreement of controls on `Ico t₀ b` implies identical trajectories on `[t₀, b]`. -/
theorem odeTraj_congr_Ico {t₀ b : ℝ} {x : StateVec} {a₁ a₂ : ℝ → ℝ}
    (heq : ∀ s ∈ Set.Ico t₀ b, a₁ s = a₂ s) :
    ∀ r ∈ Set.Icc t₀ b, odeTraj t₀ x a₁ r = odeTraj t₀ x a₂ r := by
  intro r hr
  have hv : ∀ u ∈ Set.Icc t₀ b, odeVel t₀ (vCoord x) a₁ u = odeVel t₀ (vCoord x) a₂ u := by
    intro u hu
    simp only [odeVel_def]
    refine congrArg (vCoord x + ·) (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with s hsb hs
    rw [Set.uIoc_of_le hu.1] at hs
    exact heq s ⟨hs.1.le, (hs.2.trans hu.2).lt_of_ne hsb⟩
  have hp : odePos t₀ (dCoord x) (vCoord x) a₁ r = odePos t₀ (dCoord x) (vCoord x) a₂ r := by
    simp only [odePos_def]
    refine congrArg (dCoord x - ·) (intervalIntegral.integral_congr fun u hu ↦ hv u ?_)
    rw [Set.uIcc_of_le hr.1] at hu
    exact ⟨hu.1, hu.2.trans hr.2⟩
  rw [odeTraj_def, odeTraj_def, hp, hv r hr]

/-- Splicing control `a₁` before `t₁` and `a₂` from `t₁` onward follows `a₁` on `[t₀, t₁]` and
switches to `a₂` from `odeTraj t₀ x a₁ t₁` on `[t₁, r]`. -/
theorem odeTraj_splice {S : TrafficSignal} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) {x : StateVec}
    {a₁ a₂ : ℝ → ℝ} (ha₁_meas : Measurable a₁) (ha₂_meas : Measurable a₂)
    (ha₁_mem : ∀ s, a₁ s ∈ controlSet S) (ha₂_mem : ∀ s, a₂ s ∈ controlSet S) :
    let a : ℝ → ℝ := fun s ↦ if s < t₁ then a₁ s else a₂ s
    Measurable a ∧ (∀ s, a s ∈ controlSet S) ∧
      (∀ r ∈ Set.Icc t₀ t₁, odeTraj t₀ x a r = odeTraj t₀ x a₁ r) ∧
      (∀ r, t₁ ≤ r → odeTraj t₀ x a r = odeTraj t₁ (odeTraj t₀ x a₁ t₁) a₂ r) := by
  classical
  intro a
  have hmeas : Measurable a := Measurable.ite (measurableSet_Iio (a := t₁)) ha₁_meas ha₂_meas
  have hmem : ∀ s, a s ∈ controlSet S := fun s ↦ by
    dsimp [a]; split_ifs
    · exact ha₁_mem s
    · exact ha₂_mem s
  have hfirst : ∀ r ∈ Set.Icc t₀ t₁, odeTraj t₀ x a r = odeTraj t₀ x a₁ r :=
    odeTraj_congr_Ico fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
  refine ⟨hmeas, hmem, hfirst, fun r hr ↦ ?_⟩
  rw [← odeTraj_concat hmeas hmem (t₁ := t₁), hfirst t₁ ⟨ht₀₁, le_rfl⟩]
  exact odeTraj_congr_Ico
    (fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1)) r ⟨hr, le_rfl⟩

/-- Every controlled trajectory satisfies the integral equation
`odeTraj t x a r - x = ∫ s in t..r, dynField (odeTraj t x a s) (a s)`. -/
theorem odeTraj_sub_eq_integral {S : TrafficSignal} {t : ℝ} {x : StateVec} {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S) (r : ℝ) :
    IntervalIntegrable (fun s ↦ dynField (odeTraj t x a s) (a s)) volume t r ∧
      odeTraj t x a r - x = ∫ s in t..r, dynField (odeTraj t x a s) (a s) := by
  let F : ℝ → StateVec := fun s ↦ dynField (odeTraj t x a s) (a s)
  have hv_cont : Continuous (odeVel t (vCoord x) a) :=
    continuous_odeVel_of_bounded ha_meas (control_norm_bound ha_mem)
  have hv_vec_int : IntervalIntegrable
      (fun s ↦ (-odeVel t (vCoord x) a s) • stateVec 1 0) volume t r :=
    (hv_cont.neg.smul continuous_const).intervalIntegrable t r
  have ha_vec_int : IntervalIntegrable (fun s ↦ (a s) • stateVec 0 1) volume t r := by
    refine (intervalIntegrable_const (c := max S.alpha S.beta * ‖stateVec 0 1‖)).mono_fun'
      (ha_meas.aestronglyMeasurable.smul_const (stateVec 0 1)) (ae_of_all _ fun s ↦ ?_)
    dsimp only
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (control_norm_bound ha_mem s) (norm_nonneg _)
  have hF_eq : F = fun s ↦ (-odeVel t (vCoord x) a s) • stateVec 1 0 + (a s) • stateVec 0 1 := by
    ext s i
    fin_cases i <;> simp [F, dynField_apply, stateVec_def]
  have hF_int : IntervalIntegrable F volume t r := by
    rw [hF_eq]
    exact hv_vec_int.add ha_vec_int
  refine ⟨hF_int, ?_⟩
  have hint_eq : ∫ s in t..r, F s =
      (∫ s in t..r, (-odeVel t (vCoord x) a s) • stateVec 1 0) +
        ∫ s in t..r, (a s) • stateVec 0 1 := by
    rw [hF_eq]
    exact intervalIntegral.integral_add hv_vec_int ha_vec_int
  rw [hint_eq, intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_neg]
  ext i
  fin_cases i <;> simp [odeTraj_def, stateVec_def, dCoord_def, vCoord_def, odePos_def, odeVel_def]

/-- Position `d` is antitone on `[t₁, t₂]` whenever velocity is nonnegative on `[t₁, t₂]`. -/
theorem odePos_antitoneOn {S : TrafficSignal} {t t₁ t₂ : ℝ} {x : StateVec} {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S)
    (hv_nn : ∀ s ∈ Set.Icc t₁ t₂, 0 ≤ vCoord (odeTraj t x a s)) :
    ∀ ⦃r₁ r₂ : ℝ⦄, r₁ ∈ Set.Icc t₁ t₂ → r₂ ∈ Set.Icc t₁ t₂ → r₁ ≤ r₂ →
      dCoord (odeTraj t x a r₂) ≤ dCoord (odeTraj t x a r₁) := by
  intro r₁ r₂ hr₁ hr₂ hr₁₂
  have hvc := continuous_odeVel_of_bounded ha_meas (control_norm_bound ha_mem)
    (t := t) (v₀ := vCoord x)
  have hint : IntervalIntegrable (odeVel t (vCoord x) a) volume r₁ r₂ :=
    hvc.intervalIntegrable r₁ r₂
  have hnonneg : 0 ≤ ∫ s in r₁..r₂, odeVel t (vCoord x) a s :=
    intervalIntegral.integral_nonneg hr₁₂ fun s hs ↦
      hv_nn s ⟨hr₁.1.trans hs.1, hs.2.trans hr₂.2⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hvc.intervalIntegrable (μ := volume) t r₁) hint
  simp only [dCoord_odeTraj, odePos_def]
  linarith

/-- Uniform Lipschitz drift bound for admissible trajectories staying in `v ∈ [0, vBar]`. -/
theorem dist_odeTraj_sub_le {S : TrafficSignal} {t : ℝ} {x : StateVec} {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S)
    {r : ℝ} (htr : t ≤ r) (hv_bdd : ∀ s ∈ Set.Icc t r, |vCoord (odeTraj t x a s)| ≤ S.vBar) :
    dist (odeTraj t x a r) x ≤ (S.vBar + max S.alpha S.beta) * (r - t) := by
  obtain ⟨_, hsub⟩ := odeTraj_sub_eq_integral ha_meas ha_mem r
  rw [dist_eq_norm, hsub]
  have hbound : ∀ s ∈ Set.uIoc t r,
      ‖dynField (odeTraj t x a s) (a s)‖ ≤ S.vBar + max S.alpha S.beta := by
    intro s hs
    rw [Set.uIoc_of_le htr] at hs
    have hsplit : dynField (odeTraj t x a s) (a s) =
        (-vCoord (odeTraj t x a s)) • stateVec 1 0 + (a s) • stateVec 0 1 := by
      ext i; fin_cases i <;> simp [dynField_apply, stateVec_def]
    rw [hsplit]
    have hn1 : ‖stateVec 1 0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [stateVec_def, Fin.sum_univ_two]
    have hn2 : ‖stateVec 0 1‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [stateVec_def, Fin.sum_univ_two]
    calc ‖(-vCoord (odeTraj t x a s)) • stateVec 1 0 + (a s) • stateVec 0 1‖
        ≤ ‖(-vCoord (odeTraj t x a s)) • stateVec 1 0‖ + ‖(a s) • stateVec 0 1‖ :=
          norm_add_le _ _
      _ = |vCoord (odeTraj t x a s)| * 1 + ‖a s‖ * 1 := by
          rw [norm_smul, norm_smul, hn1, hn2, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs]
      _ ≤ S.vBar + max S.alpha S.beta := by
          have ha_le : ‖a s‖ ≤ max S.alpha S.beta := control_norm_bound ha_mem s
          linarith [hv_bdd s ⟨hs.1.le, hs.2⟩]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htr)] using hnorm

/-- Running cost of any bounded measurable control is interval-integrable on every interval. -/
theorem intervalIntegrable_runningCost {S : TrafficSignal} {t : ℝ} {x : StateVec} {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S) (s₁ s₂ : ℝ) :
    IntervalIntegrable (fun s ↦ runningCost S (odeTraj t x a s) (a s)) volume s₁ s₂ := by
  have hm : Measurable (fun s ↦ runningCost S (odeTraj t x a s) (a s)) := by
    simp only [runningCost_apply]
    exact (((ha_meas.max measurable_const).const_mul S.c1).add
      ((ha_meas.pow_const 2).const_mul S.c2)).add measurable_const
  let M : ℝ := S.c1 * max S.alpha S.beta + S.c2 * (max S.alpha S.beta) ^ 2 + S.c3
  refine intervalIntegrable_of_measurable_bounded hm (M := M) (fun s ↦ ?_) s₁ s₂
  have hn := runningCost_nonneg S (odeTraj t x a s) (a s)
  have hnorm := control_norm_bound ha_mem s
  rw [Real.norm_eq_abs, abs_le] at hnorm
  rw [Real.norm_eq_abs, abs_of_nonneg hn, runningCost_apply]
  have hmax : max (a s) 0 ≤ max S.alpha S.beta :=
    max_le hnorm.2 (le_trans S.alpha_pos.le (le_max_left S.alpha S.beta))
  have hbm : 0 ≤ max S.alpha S.beta := le_trans S.alpha_pos.le (le_max_left S.alpha S.beta)
  have hsq : (a s) ^ 2 ≤ (max S.alpha S.beta) ^ 2 := by nlinarith [hnorm.1, hnorm.2, hbm]
  have h1 := mul_le_mul_of_nonneg_left hmax S.c1_nonneg
  have h2 := mul_le_mul_of_nonneg_left hsq S.c2_nonneg
  dsimp [M]
  linarith

end Trajectories

end Papers.arxiv_2201_04521
