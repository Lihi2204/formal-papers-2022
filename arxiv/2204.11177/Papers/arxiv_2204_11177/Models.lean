module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Michael Hopka, Devesh
   Upadhyay, Michiel Van Nieuwstadt, Gabor Orosz, "Virtual Rings on Highways: Traffic Control by
   Connected Automated Vehicles", arXiv:2204.11177 (v1), https://arxiv.org/abs/2204.11177, DOI:
   https://doi.org/10.1007/978-3-031-06780-8_16. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Longitudinal Vehicle Dynamics, Control Laws, Equilibrium, and Energy Consumption

This module formalizes the nonlinear longitudinal car-following dynamics, human driver optimal
velocity model, vehicle and traffic control strategies, controller interconnection reductions,
uniform-flow equilibrium conditions, specific energy consumption functional, and nominal
benchmark parameters from Tamas G. Molnar, Michael Hopka, Devesh Upadhyay, Michiel Van
Nieuwstadt, and Gabor Orosz, *Virtual Rings on Highways: Traffic Control by Connected Automated
Vehicles* (`arXiv:2204.11177v1`).

All definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `accelSat`: longitudinal acceleration saturation clamping desired acceleration to
  `[-aMin, aMax]`.
* `headway`, `rangeRate`, `rangePolicy`, `speedPolicy`, `ovmRangeShape`, `avRangeShape`:
  inter-vehicle headway and speed difference, saturated range and speed policies, and quadratic
  human-driver / affine automated-vehicle range-policy profiles.
* `hdmAccel`, `ccAccel`, `accAccel`, `cccAccel`, `tcMultiAccel`, `atcMultiAccel`, `atcAccel`,
  `ctcMultiAccel`: longitudinal control laws for human-driven vehicles, cruise control, adaptive
  cruise control, connected cruise control, traffic control, adaptive traffic control, and
  connected traffic control, together with their special-case reduction hierarchy.
* `equilibriumPos`, `rollingAirResistance`, `accelReLU`, `accelPower`, `energyConsumption`:
  uniform-flow equilibrium trajectories and unit-mass energy consumption over `[t0, t]`.
* `BenchmarkParams` and `nominalBenchmarkParams`: nominal physical, controller, energy, and
  linearized range-policy gradient parameters with verified consistency properties.
-/

public section

namespace Papers.arxiv_2204_11177

/-! ## Longitudinal acceleration saturation -/

/-- Acceleration saturation clamping commanded longitudinal acceleration `u` between the braking
limit `-aMin` and acceleration capability `aMax`. -/
def accelSat (aMin aMax u : ℝ) : ℝ :=
  min (max (-aMin) u) aMax

theorem accelSat_def :
    accelSat = fun aMin aMax u ↦ min (max (-aMin) u) aMax := by
  rfl

@[simp]
theorem accelSat_apply (aMin aMax u : ℝ) :
    accelSat aMin aMax u = min (max (-aMin) u) aMax := by
  rfl

/-- Lower saturation bound `-aMin ≤ accelSat aMin aMax u` whenever `-aMin ≤ aMax`. -/
theorem neg_le_accelSat {aMin aMax : ℝ} (hLimits : -aMin ≤ aMax) (u : ℝ) :
    -aMin ≤ accelSat aMin aMax u := by
  rw [accelSat_apply]
  exact le_min (le_max_left _ _) hLimits

/-- Upper saturation bound `accelSat aMin aMax u ≤ aMax`. -/
theorem accelSat_le (aMin aMax u : ℝ) :
    accelSat aMin aMax u ≤ aMax := by
  rw [accelSat_apply]
  exact min_le_right _ _

/-- Two-sided interval membership of `accelSat aMin aMax u` in `[-aMin, aMax]`. -/
theorem accelSat_mem_Icc {aMin aMax : ℝ} (hLimits : -aMin ≤ aMax) (u : ℝ) :
    accelSat aMin aMax u ∈ Set.Icc (-aMin) aMax :=
  ⟨neg_le_accelSat hLimits u, accelSat_le aMin aMax u⟩

/-- Within the unsaturated operating interval `[-aMin, aMax]`, `accelSat` acts as the identity. -/
theorem accelSat_eq_of_mem_Icc {aMin aMax u : ℝ} (hu : u ∈ Set.Icc (-aMin) aMax) :
    accelSat aMin aMax u = u := by
  rw [accelSat_apply, max_eq_right hu.1, min_eq_left hu.2]

/-- Acceleration saturation is monotone with respect to desired acceleration `u`. -/
theorem accelSat_monotone (aMin aMax : ℝ) :
    Monotone (accelSat aMin aMax) := by
  intro u₁ u₂ hu
  rw [accelSat_apply, accelSat_apply]
  exact min_le_min_right aMax (max_le_max_left (-aMin) hu)

/-- Zero desired acceleration leaves `accelSat` at zero when braking and acceleration limits are
nonnegative. -/
theorem accelSat_zero {aMin aMax : ℝ} (haMin : 0 ≤ aMin) (haMax : 0 ≤ aMax) :
    accelSat aMin aMax 0 = 0 :=
  accelSat_eq_of_mem_Icc ⟨neg_nonpos.mpr haMin, haMax⟩

/-! ## Headway, range rate, range policy, and speed policy -/

/-- Bumper-to-bumper headway (range) from a vehicle with rear-bumper position `sOwn` and length
`lOwn` to the preceding vehicle at rear-bumper position `sAhead`. -/
def headway (sAhead sOwn lOwn : ℝ) : ℝ :=
  sAhead - sOwn - lOwn

theorem headway_def :
    headway = fun sAhead sOwn lOwn ↦ sAhead - sOwn - lOwn := by
  rfl

@[simp]
theorem headway_apply (sAhead sOwn lOwn : ℝ) :
    headway sAhead sOwn lOwn = sAhead - sOwn - lOwn := by
  rfl

/-- Relative speed (range rate) between the preceding vehicle speed `vAhead` and ego vehicle
speed `vOwn`. -/
def rangeRate (vAhead vOwn : ℝ) : ℝ :=
  vAhead - vOwn

theorem rangeRate_def :
    rangeRate = fun vAhead vOwn ↦ vAhead - vOwn := by
  rfl

@[simp]
theorem rangeRate_apply (vAhead vOwn : ℝ) :
    rangeRate vAhead vOwn = vAhead - vOwn := by
  rfl

/-- Saturated range policy mapping headway `h` to a desired speed clamped to `[0, vMax]`. -/
def rangePolicy (vMax : ℝ) (F : ℝ → ℝ) (h : ℝ) : ℝ :=
  min (max 0 (F h)) vMax

theorem rangePolicy_def :
    rangePolicy = fun vMax F h ↦ min (max 0 (F h)) vMax := by
  rfl

@[simp]
theorem rangePolicy_apply (vMax : ℝ) (F : ℝ → ℝ) (h : ℝ) :
    rangePolicy vMax F h = min (max 0 (F h)) vMax := by
  rfl

/-- Saturated speed policy capping a target vehicle speed `v` at the speed limit `vMax`. -/
def speedPolicy (vMax v : ℝ) : ℝ :=
  min v vMax

theorem speedPolicy_def :
    speedPolicy = fun vMax v ↦ min v vMax := by
  rfl

@[simp]
theorem speedPolicy_apply (vMax v : ℝ) :
    speedPolicy vMax v = min v vMax := by
  rfl

/-- Quadratic range-policy profile `vMax * (1 - ((hGo - h) / (hGo - hSt)) ^ 2)` used for human
drivers between standstill headway `hSt` and free-flow headway `hGo`. -/
noncomputable def ovmRangeShape (vMax hSt hGo h : ℝ) : ℝ :=
  vMax * (1 - ((hGo - h) / (hGo - hSt)) ^ 2)

theorem ovmRangeShape_def :
    ovmRangeShape = fun vMax hSt hGo h ↦ vMax * (1 - ((hGo - h) / (hGo - hSt)) ^ 2) := by
  rfl

@[simp]
theorem ovmRangeShape_apply (vMax hSt hGo h : ℝ) :
    ovmRangeShape vMax hSt hGo h = vMax * (1 - ((hGo - h) / (hGo - hSt)) ^ 2) := by
  rfl

/-- Affine range-policy profile `vMax * ((h - hSt) / (hGo - hSt))` used for automated vehicles
between standstill headway `hSt` and free-flow headway `hGo`. -/
noncomputable def avRangeShape (vMax hSt hGo h : ℝ) : ℝ :=
  vMax * ((h - hSt) / (hGo - hSt))

theorem avRangeShape_def :
    avRangeShape = fun vMax hSt hGo h ↦ vMax * ((h - hSt) / (hGo - hSt)) := by
  rfl

@[simp]
theorem avRangeShape_apply (vMax hSt hGo h : ℝ) :
    avRangeShape vMax hSt hGo h = vMax * ((h - hSt) / (hGo - hSt)) := by
  rfl

/-- Nonnegativity of `rangePolicy` when the speed limit `vMax` is nonnegative. -/
theorem rangePolicy_nonneg {vMax : ℝ} (hvMax : 0 ≤ vMax) (F : ℝ → ℝ) (h : ℝ) :
    0 ≤ rangePolicy vMax F h := by
  rw [rangePolicy_apply]
  exact le_min (le_max_left _ _) hvMax

/-- Upper bound `rangePolicy vMax F h ≤ vMax`. -/
theorem rangePolicy_le_vMax (vMax : ℝ) (F : ℝ → ℝ) (h : ℝ) :
    rangePolicy vMax F h ≤ vMax := by
  rw [rangePolicy_apply]
  exact min_le_right _ _

/-- Interval membership `rangePolicy vMax F h ∈ [0, vMax]` when `0 ≤ vMax`. -/
theorem rangePolicy_mem_Icc {vMax : ℝ} (hvMax : 0 ≤ vMax) (F : ℝ → ℝ) (h : ℝ) :
    rangePolicy vMax F h ∈ Set.Icc 0 vMax :=
  ⟨rangePolicy_nonneg hvMax F h, rangePolicy_le_vMax vMax F h⟩

/-- When the underlying shape value `F h` lies in `[0, vMax]`, `rangePolicy` equals `F h`. -/
theorem rangePolicy_eq_of_mem_Icc {vMax : ℝ} {F : ℝ → ℝ} {h : ℝ}
    (hF : F h ∈ Set.Icc 0 vMax) :
    rangePolicy vMax F h = F h := by
  rw [rangePolicy_apply, max_eq_right hF.1, min_eq_left hF.2]

/-- When `v ≤ vMax`, `speedPolicy vMax v` equals `v`. -/
theorem speedPolicy_eq_of_le {vMax v : ℝ} (hv : v ≤ vMax) :
    speedPolicy vMax v = v := by
  rw [speedPolicy_apply, min_eq_left hv]

/-- At standstill headway `h = hSt` (with `hSt ≠ hGo`), `ovmRangeShape` vanishes. -/
theorem ovmRangeShape_at_hSt {vMax hSt hGo : ℝ} (hNe : hSt ≠ hGo) :
    ovmRangeShape vMax hSt hGo hSt = 0 := by
  have hSub : hGo - hSt ≠ 0 := sub_ne_zero.mpr hNe.symm
  rw [ovmRangeShape_apply, div_self hSub, one_pow, sub_self, mul_zero]

/-- At free-flow headway `h = hGo`, `ovmRangeShape` attains `vMax`. -/
theorem ovmRangeShape_at_hGo (vMax hSt hGo : ℝ) :
    ovmRangeShape vMax hSt hGo hGo = vMax := by
  simp [ovmRangeShape_apply]

/-- Strict monotonicity of `ovmRangeShape vMax hSt hGo` on `[hSt, hGo]` when `0 < vMax` and
`hSt < hGo`. -/
theorem ovmRangeShape_strictMonoOn {vMax hSt hGo : ℝ} (hvMax : 0 < vMax) (hHeadway : hSt < hGo) :
    StrictMonoOn (ovmRangeShape vMax hSt hGo) (Set.Icc hSt hGo) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  rw [ovmRangeShape_apply, ovmRangeShape_apply]
  have hDenPos : 0 < hGo - hSt := sub_pos.mpr hHeadway
  have hNum₂Nonneg : 0 ≤ (hGo - h₂) / (hGo - hSt) :=
    div_nonneg (sub_nonneg.mpr hh₂.2) hDenPos.le
  have hDivLt : (hGo - h₂) / (hGo - hSt) < (hGo - h₁) / (hGo - hSt) :=
    div_lt_div_of_pos_right (sub_lt_sub_left hlt hGo) hDenPos
  have hSqLt : ((hGo - h₂) / (hGo - hSt)) ^ 2 < ((hGo - h₁) / (hGo - hSt)) ^ 2 :=
    pow_lt_pow_left₀ hDivLt hNum₂Nonneg two_ne_zero
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hSqLt 1) hvMax

/-- Derivative of the quadratic human-driver range-policy profile `ovmRangeShape` with respect to
headway `h`. -/
theorem hasDerivAt_ovmRangeShape (vMax hSt hGo h : ℝ) :
    HasDerivAt (ovmRangeShape vMax hSt hGo)
      (2 * vMax * (hGo - h) / (hGo - hSt) ^ 2) h := by
  rw [ovmRangeShape_def]
  by_cases hEq : hGo - hSt = 0
  · dsimp only
    have hZero :
        (fun x : ℝ ↦ vMax * (1 - ((hGo - x) / (hGo - hSt)) ^ 2)) = fun _ ↦ vMax := by
      ext x
      simp [hEq]
    rw [hZero, hEq]
    simpa using hasDerivAt_const h vMax
  · have hInner : HasDerivAt (fun x ↦ (hGo - x) / (hGo - hSt)) ((-1) / (hGo - hSt)) h :=
      ((hasDerivAt_id h).const_sub hGo).div_const (hGo - hSt)
    have hSq :
        HasDerivAt (fun x ↦ ((hGo - x) / (hGo - hSt)) ^ 2)
          ((2 : ℕ) * ((hGo - h) / (hGo - hSt)) ^ (2 - 1) * ((-1) / (hGo - hSt))) h :=
      hInner.pow 2
    have hSub :
        HasDerivAt (fun x ↦ 1 - ((hGo - x) / (hGo - hSt)) ^ 2)
          (-((2 : ℕ) * ((hGo - h) / (hGo - hSt)) ^ (2 - 1) * ((-1) / (hGo - hSt)))) h :=
      hSq.const_sub 1
    have hMul := hSub.const_mul vMax
    convert hMul using 1
    push_cast
    field_simp [hEq]

/-- Closed-form `deriv` of `ovmRangeShape vMax hSt hGo` at headway `h`. -/
theorem deriv_ovmRangeShape (vMax hSt hGo h : ℝ) :
    deriv (ovmRangeShape vMax hSt hGo) h = 2 * vMax * (hGo - h) / (hGo - hSt) ^ 2 :=
  (hasDerivAt_ovmRangeShape vMax hSt hGo h).deriv

/-- At standstill headway `h = hSt`, `avRangeShape` vanishes. -/
theorem avRangeShape_at_hSt (vMax hSt hGo : ℝ) :
    avRangeShape vMax hSt hGo hSt = 0 := by
  simp [avRangeShape_apply]

/-- At free-flow headway `h = hGo` (with `hSt ≠ hGo`), `avRangeShape` attains `vMax`. -/
theorem avRangeShape_at_hGo {vMax hSt hGo : ℝ} (hNe : hSt ≠ hGo) :
    avRangeShape vMax hSt hGo hGo = vMax := by
  have hSub : hGo - hSt ≠ 0 := sub_ne_zero.mpr hNe.symm
  rw [avRangeShape_apply, div_self hSub, mul_one]

/-- Derivative of the affine automated-vehicle range-policy profile `avRangeShape` with respect to
headway `h`. -/
theorem hasDerivAt_avRangeShape (vMax hSt hGo h : ℝ) :
    HasDerivAt (avRangeShape vMax hSt hGo) (vMax / (hGo - hSt)) h := by
  rw [avRangeShape_def]
  have hInner : HasDerivAt (fun x ↦ (x - hSt) / (hGo - hSt)) (1 / (hGo - hSt)) h :=
    ((hasDerivAt_id h).sub_const hSt).div_const (hGo - hSt)
  have hMul := hInner.const_mul vMax
  convert hMul using 1
  ring

/-- Closed-form `deriv` of `avRangeShape vMax hSt hGo` at headway `h`. -/
theorem deriv_avRangeShape (vMax hSt hGo h : ℝ) :
    deriv (avRangeShape vMax hSt hGo) h = vMax / (hGo - hSt) :=
  (hasDerivAt_avRangeShape vMax hSt hGo h).deriv

/-! ## Human driver model and longitudinal vehicle / traffic control laws -/

/-- Optimal velocity human driver model (HDM) acceleration response to headway `h`, range rate
`hDot`, and own speed `v`. -/
def hdmAccel (αH βH vMax : ℝ) (FH : ℝ → ℝ) (h hDot v : ℝ) : ℝ :=
  αH * (rangePolicy vMax FH h - v) + βH * hDot

theorem hdmAccel_def :
    hdmAccel = fun αH βH vMax FH h hDot v ↦
      αH * (rangePolicy vMax FH h - v) + βH * hDot := by
  rfl

@[simp]
theorem hdmAccel_apply (αH βH vMax : ℝ) (FH : ℝ → ℝ) (h hDot v : ℝ) :
    hdmAccel αH βH vMax FH h hDot v = αH * (rangePolicy vMax FH h - v) + βH * hDot := by
  rfl

/-- Proportional cruise control (CC) law tracking reference speed `vRef`. -/
def ccAccel (β vRef v0 : ℝ) : ℝ :=
  β * (vRef - v0)

theorem ccAccel_def :
    ccAccel = fun β vRef v0 ↦ β * (vRef - v0) := by
  rfl

@[simp]
theorem ccAccel_apply (β vRef v0 : ℝ) :
    ccAccel β vRef v0 = β * (vRef - v0) := by
  rfl

/-- Adaptive cruise control (ACC) law responding to the ego state `(s0, v0)` and preceding
vehicle state `(s1, v1)`. -/
def accAccel (α β vMax l0 : ℝ) (F : ℝ → ℝ) (s0 v0 s1 v1 : ℝ) : ℝ :=
  α * (rangePolicy vMax F (headway s1 s0 l0) - v0) + β * (speedPolicy vMax v1 - v0)

theorem accAccel_def :
    accAccel = fun α β vMax l0 F s0 v0 s1 v1 ↦
      α * (rangePolicy vMax F (headway s1 s0 l0) - v0) + β * (speedPolicy vMax v1 - v0) := by
  rfl

@[simp]
theorem accAccel_apply (α β vMax l0 : ℝ) (F : ℝ → ℝ) (s0 v0 s1 v1 : ℝ) :
    accAccel α β vMax l0 F s0 v0 s1 v1 =
      α * (rangePolicy vMax F (headway s1 s0 l0) - v0) + β * (speedPolicy vMax v1 - v0) := by
  rfl

/-- Connected cruise control (CCC) law responding to headway from vehicle `1` ahead and the
speeds `vAhead m` of `m ∈ {1, ..., M}` vehicles ahead. -/
def cccAccel (α vMax l0 : ℝ) (F : ℝ → ℝ) (M : ℕ) (βm : ℕ → ℝ) (s0 v0 : ℝ)
    (vAhead : ℕ → ℝ) (s1 : ℝ) : ℝ :=
  α * (rangePolicy vMax F (headway s1 s0 l0) - v0) +
    ∑ m ∈ Finset.Icc 1 M, βm m * (speedPolicy vMax (vAhead m) - v0)

theorem cccAccel_def :
    cccAccel = fun α vMax l0 F M βm s0 v0 vAhead s1 ↦
      α * (rangePolicy vMax F (headway s1 s0 l0) - v0) +
        ∑ m ∈ Finset.Icc 1 M, βm m * (speedPolicy vMax (vAhead m) - v0) := by
  rfl

@[simp]
theorem cccAccel_apply (α vMax l0 : ℝ) (F : ℝ → ℝ) (M : ℕ) (βm : ℕ → ℝ) (s0 v0 : ℝ)
    (vAhead : ℕ → ℝ) (s1 : ℝ) :
    cccAccel α vMax l0 F M βm s0 v0 vAhead s1 =
      α * (rangePolicy vMax F (headway s1 s0 l0) - v0) +
        ∑ m ∈ Finset.Icc 1 M, βm m * (speedPolicy vMax (vAhead m) - v0) := by
  rfl

/-- Multi-vehicle traffic control (TC) law tracking reference speed `vRef` while responding to
connected vehicles `n ∈ {1, ..., N}` behind (corresponding to indices `-1, ..., -N`). -/
def tcMultiAccel (β vRef vMax : ℝ) (N : ℕ) (βn : ℕ → ℝ) (v0 : ℝ)
    (vBehind : ℕ → ℝ) : ℝ :=
  β * (vRef - v0) + ∑ n ∈ Finset.Icc 1 N, βn n * (speedPolicy vMax (vBehind n) - v0)

theorem tcMultiAccel_def :
    tcMultiAccel = fun β vRef vMax N βn v0 vBehind ↦
      β * (vRef - v0) + ∑ n ∈ Finset.Icc 1 N, βn n * (speedPolicy vMax (vBehind n) - v0) := by
  rfl

@[simp]
theorem tcMultiAccel_apply (β vRef vMax : ℝ) (N : ℕ) (βn : ℕ → ℝ) (v0 : ℝ)
    (vBehind : ℕ → ℝ) :
    tcMultiAccel β vRef vMax N βn v0 vBehind =
      β * (vRef - v0) + ∑ n ∈ Finset.Icc 1 N, βn n * (speedPolicy vMax (vBehind n) - v0) := by
  rfl

/-- Multi-vehicle adaptive traffic control (ATC) law combining response to the vehicle `1` ahead
and feedback from connected vehicles `n ∈ {1, ..., N}` behind. Note that the compiled ATC/CTC
formulas evaluate the range policy on `s1 - s0` (absorbing any constant vehicle-length offset
into `F`). -/
def atcMultiAccel (α β vMax : ℝ) (F : ℝ → ℝ) (N : ℕ) (βn : ℕ → ℝ) (s0 v0 s1 v1 : ℝ)
    (vBehind : ℕ → ℝ) : ℝ :=
  α * (rangePolicy vMax F (s1 - s0) - v0) + β * (speedPolicy vMax v1 - v0) +
    ∑ n ∈ Finset.Icc 1 N, βn n * (speedPolicy vMax (vBehind n) - v0)

theorem atcMultiAccel_def :
    atcMultiAccel = fun α β vMax F N βn s0 v0 s1 v1 vBehind ↦
      α * (rangePolicy vMax F (s1 - s0) - v0) + β * (speedPolicy vMax v1 - v0) +
        ∑ n ∈ Finset.Icc 1 N, βn n * (speedPolicy vMax (vBehind n) - v0) := by
  rfl

@[simp]
theorem atcMultiAccel_apply (α β vMax : ℝ) (F : ℝ → ℝ) (N : ℕ) (βn : ℕ → ℝ)
    (s0 v0 s1 v1 : ℝ) (vBehind : ℕ → ℝ) :
    atcMultiAccel α β vMax F N βn s0 v0 s1 v1 vBehind =
      α * (rangePolicy vMax F (s1 - s0) - v0) + β * (speedPolicy vMax v1 - v0) +
        ∑ n ∈ Finset.Icc 1 N, βn n * (speedPolicy vMax (vBehind n) - v0) := by
  rfl

/-- Single-CHV adaptive traffic control (ATC) law responding to vehicle `1` ahead and a single
connected vehicle `-N` behind with gain `βB`. -/
def atcAccel (α β βB vMax : ℝ) (F : ℝ → ℝ) (s0 v0 s1 v1 vBehindN : ℝ) : ℝ :=
  α * (rangePolicy vMax F (s1 - s0) - v0) + β * (speedPolicy vMax v1 - v0) +
    βB * (speedPolicy vMax vBehindN - v0)

theorem atcAccel_def :
    atcAccel = fun α β βB vMax F s0 v0 s1 v1 vBehindN ↦
      α * (rangePolicy vMax F (s1 - s0) - v0) + β * (speedPolicy vMax v1 - v0) +
        βB * (speedPolicy vMax vBehindN - v0) := by
  rfl

@[simp]
theorem atcAccel_apply (α β βB vMax : ℝ) (F : ℝ → ℝ) (s0 v0 s1 v1 vBehindN : ℝ) :
    atcAccel α β βB vMax F s0 v0 s1 v1 vBehindN =
      α * (rangePolicy vMax F (s1 - s0) - v0) + β * (speedPolicy vMax v1 - v0) +
        βB * (speedPolicy vMax vBehindN - v0) := by
  rfl

/-- Connected traffic control (CTC) law combining feedback from `M` vehicles ahead and `N`
vehicles behind. -/
def ctcMultiAccel (α vMax : ℝ) (F : ℝ → ℝ) (M N : ℕ) (βm βn : ℕ → ℝ) (s0 v0 s1 : ℝ)
    (vAhead vBehind : ℕ → ℝ) : ℝ :=
  α * (rangePolicy vMax F (s1 - s0) - v0) +
    ∑ m ∈ Finset.Icc 1 M, βm m * (speedPolicy vMax (vAhead m) - v0) +
    ∑ n ∈ Finset.Icc 1 N, βn n * (speedPolicy vMax (vBehind n) - v0)

theorem ctcMultiAccel_def :
    ctcMultiAccel = fun α vMax F M N βm βn s0 v0 s1 vAhead vBehind ↦
      α * (rangePolicy vMax F (s1 - s0) - v0) +
        ∑ m ∈ Finset.Icc 1 M, βm m * (speedPolicy vMax (vAhead m) - v0) +
        ∑ n ∈ Finset.Icc 1 N, βn n * (speedPolicy vMax (vBehind n) - v0) := by
  rfl

@[simp]
theorem ctcMultiAccel_apply (α vMax : ℝ) (F : ℝ → ℝ) (M N : ℕ) (βm βn : ℕ → ℝ)
    (s0 v0 s1 : ℝ) (vAhead vBehind : ℕ → ℝ) :
    ctcMultiAccel α vMax F M N βm βn s0 v0 s1 vAhead vBehind =
      α * (rangePolicy vMax F (s1 - s0) - v0) +
        ∑ m ∈ Finset.Icc 1 M, βm m * (speedPolicy vMax (vAhead m) - v0) +
        ∑ n ∈ Finset.Icc 1 N, βn n * (speedPolicy vMax (vBehind n) - v0) := by
  rfl

/-! ## Interconnection reductions between control strategies -/

private theorem sum_Icc_single_gain {K k₀ : ℕ} (hk : k₀ ∈ Finset.Icc 1 K) {γ : ℝ}
    {g : ℕ → ℝ} (hGain : ∀ k, g k = if k = k₀ then γ else 0) (term : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, g k * term k = γ * term k₀ := by
  have hCon :
      ∑ k ∈ Finset.Icc 1 K, g k * term k =
        ∑ k ∈ Finset.Icc 1 K, if k = k₀ then γ * term k else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hGain k]
    split_ifs <;> ring
  rw [hCon, Finset.sum_ite_eq' (Finset.Icc 1 K) k₀ (fun k ↦ γ * term k),
    ite_eq_left_iff.mpr fun hNot ↦ absurd hk hNot]

/-- When only vehicle `1` ahead (gain `β`) and vehicle `-N` behind (gain `βB`) are connected,
connected traffic control `ctcMultiAccel` reduces to `atcAccel`. -/
theorem ctcMultiAccel_reduce_atc {α β βB vMax : ℝ} {F : ℝ → ℝ} {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) {βm βn : ℕ → ℝ}
    (hβm : ∀ m, βm m = if m = 1 then β else 0)
    (hβn : ∀ n, βn n = if n = N then βB else 0)
    (s0 v0 s1 : ℝ) (vAhead vBehind : ℕ → ℝ) :
    ctcMultiAccel α vMax F M N βm βn s0 v0 s1 vAhead vBehind =
      atcAccel α β βB vMax F s0 v0 s1 (vAhead 1) (vBehind N) := by
  rw [ctcMultiAccel_apply, atcAccel_apply,
    sum_Icc_single_gain (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩) hβm,
    sum_Icc_single_gain (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩) hβn]

/-- When only vehicle `-N` behind is connected with gain `βB`, multi-vehicle ATC `atcMultiAccel`
reduces to single-CHV `atcAccel`. -/
theorem atcMultiAccel_reduce_atc {α β βB vMax : ℝ} {F : ℝ → ℝ} {N : ℕ}
    (hN : 1 ≤ N) {βn : ℕ → ℝ} (hβn : ∀ n, βn n = if n = N then βB else 0)
    (s0 v0 s1 v1 : ℝ) (vBehind : ℕ → ℝ) :
    atcMultiAccel α β vMax F N βn s0 v0 s1 v1 vBehind =
      atcAccel α β βB vMax F s0 v0 s1 v1 (vBehind N) := by
  rw [atcMultiAccel_apply, atcAccel_apply,
    sum_Icc_single_gain (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩) hβn]

/-- When the backward traffic gain `βB = 0` and the ATC range profile shifts headway by `l0`,
`atcAccel` reduces to `accAccel`. -/
theorem atcAccel_reduce_acc (α β vMax l0 : ℝ) (F : ℝ → ℝ) (s0 v0 s1 v1 vBehindN : ℝ) :
    atcAccel α β 0 vMax (fun d ↦ F (d - l0)) s0 v0 s1 v1 vBehindN =
      accAccel α β vMax l0 F s0 v0 s1 v1 := by
  simp [atcAccel_apply, accAccel_apply, headway_apply]

/-- When `βB = 0` and `l0 = 0` (bumper offset absorbed into vehicle coordinates), `atcAccel`
coincides directly with `accAccel`. -/
theorem atcAccel_zero_gain_eq_acc (α β vMax : ℝ) (F : ℝ → ℝ) (s0 v0 s1 v1 vBehindN : ℝ) :
    atcAccel α β 0 vMax F s0 v0 s1 v1 vBehindN =
      accAccel α β vMax 0 F s0 v0 s1 v1 := by
  simp [atcAccel_apply, accAccel_apply, headway_apply]

/-- When only the immediate predecessor `m = 1` has nonzero gain `β`, connected cruise control
`cccAccel` reduces to adaptive cruise control `accAccel`. -/
theorem cccAccel_reduce_acc {α β vMax l0 : ℝ} {F : ℝ → ℝ} {M : ℕ} (hM : 1 ≤ M)
    {βm : ℕ → ℝ} (hβm : ∀ m, βm m = if m = 1 then β else 0)
    (s0 v0 : ℝ) (vAhead : ℕ → ℝ) (s1 : ℝ) :
    cccAccel α vMax l0 F M βm s0 v0 vAhead s1 =
      accAccel α β vMax l0 F s0 v0 s1 (vAhead 1) := by
  rw [cccAccel_apply, accAccel_apply,
    sum_Icc_single_gain (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩) hβm]

/-- Without headway response (`α = 0`) and with `v1 = vRef ≤ vMax`, multi-vehicle ATC
`atcMultiAccel` reduces to traffic control `tcMultiAccel`. -/
theorem atcMultiAccel_reduce_tc {β vRef vMax : ℝ} (hvRef : vRef ≤ vMax) (F : ℝ → ℝ)
    (N : ℕ) (βn : ℕ → ℝ) (s0 v0 s1 : ℝ) (vBehind : ℕ → ℝ) :
    atcMultiAccel 0 β vMax F N βn s0 v0 s1 vRef vBehind =
      tcMultiAccel β vRef vMax N βn v0 vBehind := by
  rw [atcMultiAccel_apply, tcMultiAccel_apply, speedPolicy_eq_of_le hvRef, zero_mul, zero_add]

/-- Without headway response (`α = 0`) and with `v1 = vRef ≤ vMax` and single connected vehicle
`-N` behind, `atcAccel` reduces to `tcMultiAccel`. -/
theorem atcAccel_reduce_tc {β βB vRef vMax : ℝ} (hvRef : vRef ≤ vMax) (F : ℝ → ℝ)
    {N : ℕ} (hN : 1 ≤ N) {βn : ℕ → ℝ} (hβn : ∀ n, βn n = if n = N then βB else 0)
    (s0 v0 s1 : ℝ) (vBehind : ℕ → ℝ) :
    atcAccel 0 β βB vMax F s0 v0 s1 vRef (vBehind N) =
      tcMultiAccel β vRef vMax N βn v0 vBehind := by
  rw [← atcMultiAccel_reduce_atc hN hβn s0 v0 s1 vRef vBehind,
    atcMultiAccel_reduce_tc hvRef]

/-- Without feedback from vehicles behind (`N = 0`), traffic control `tcMultiAccel` reduces to
proportional cruise control `ccAccel`. -/
theorem tcMultiAccel_zero_reduce_cc (β vRef vMax v0 : ℝ) (βn : ℕ → ℝ) (vBehind : ℕ → ℝ) :
    tcMultiAccel β vRef vMax 0 βn v0 vBehind = ccAccel β vRef v0 := by
  simp [tcMultiAccel_apply, ccAccel_apply]

/-- Without headway response (`α = 0`) and with `v1 = vRef ≤ vMax`, adaptive cruise control
`accAccel` reduces to cruise control `ccAccel`. -/
theorem accAccel_reduce_cc {β vRef vMax l0 : ℝ} (hvRef : vRef ≤ vMax) (F : ℝ → ℝ)
    (s0 v0 s1 : ℝ) :
    accAccel 0 β vMax l0 F s0 v0 s1 vRef = ccAccel β vRef v0 := by
  rw [accAccel_apply, ccAccel_apply, speedPolicy_eq_of_le hvRef, zero_mul, zero_add]

/-- When `(α, β, F) = (αH, βH, FH)` and `v1 ≤ vMax`, adaptive cruise control `accAccel`
coincides with the optimal velocity human driver model `hdmAccel`. -/
theorem accAccel_reduce_hdm {αH βH vMax l0 s0 v0 s1 v1 : ℝ} (hv1 : v1 ≤ vMax)
    (FH : ℝ → ℝ) :
    accAccel αH βH vMax l0 FH s0 v0 s1 v1 =
      hdmAccel αH βH vMax FH (headway s1 s0 l0) (rangeRate v1 v0) v0 := by
  rw [accAccel_apply, hdmAccel_apply, rangeRate_apply, speedPolicy_eq_of_le hv1]

/-! ## Uniform-flow equilibrium and energy consumption -/

/-- Uniform-flow equilibrium position trajectory `s*(t) = vStar * t + sInit` associated with
constant equilibrium speed `vStar`. -/
def equilibriumPos (vStar sInit t : ℝ) : ℝ :=
  vStar * t + sInit

theorem equilibriumPos_def :
    equilibriumPos = fun vStar sInit t ↦ vStar * t + sInit := by
  rfl

@[simp]
theorem equilibriumPos_apply (vStar sInit t : ℝ) :
    equilibriumPos vStar sInit t = vStar * t + sInit := by
  rfl

/-- Time derivative of `equilibriumPos vStar sInit` equals the constant equilibrium speed
`vStar`. -/
theorem hasDerivAt_equilibriumPos (vStar sInit t : ℝ) :
    HasDerivAt (equilibriumPos vStar sInit) vStar t := by
  rw [equilibriumPos_def]
  simpa using ((hasDerivAt_id t).const_mul vStar).add_const sInit

/-- Under uniform flow `s_n(t) = vStar * t + sInit_n`, inter-vehicle headway is time-invariant and
equals `headway sInitAhead sInitOwn lOwn`. -/
theorem headway_equilibriumPos (vStar sInitAhead sInitOwn lOwn t : ℝ) :
    headway (equilibriumPos vStar sInitAhead t) (equilibriumPos vStar sInitOwn t) lOwn =
      headway sInitAhead sInitOwn lOwn := by
  simp only [headway_apply, equilibriumPos_apply]
  ring

/-- In uniform flow (`hDot = 0`, `v = vStar`) with `rangePolicy vMax FH hStar = vStar`, the
human driver model commands zero acceleration. -/
theorem hdmAccel_equilibrium_zero {αH βH vMax hStar vStar : ℝ} {FH : ℝ → ℝ}
    (hEq : rangePolicy vMax FH hStar = vStar) :
    hdmAccel αH βH vMax FH hStar 0 vStar = 0 := by
  rw [hdmAccel_apply, hEq]
  ring

/-- In uniform flow (`v0 = v1 = vStar ≤ vMax`) with equilibrium headway satisfying
`rangePolicy vMax F (headway s1 s0 l0) = vStar`, ACC commands zero acceleration. -/
theorem accAccel_equilibrium_zero {α β vMax l0 s0 s1 vStar : ℝ} {F : ℝ → ℝ}
    (hvStar : vStar ≤ vMax) (hEq : rangePolicy vMax F (headway s1 s0 l0) = vStar) :
    accAccel α β vMax l0 F s0 vStar s1 vStar = 0 := by
  rw [accAccel_apply, hEq, speedPolicy_eq_of_le hvStar]
  ring

/-- In uniform flow (`v0 = v1 = vBehindN = vStar ≤ vMax`) with equilibrium spacing satisfying
`rangePolicy vMax F (s1 - s0) = vStar`, ATC commands zero acceleration. -/
theorem atcAccel_equilibrium_zero {α β βB vMax s0 s1 vStar : ℝ} {F : ℝ → ℝ}
    (hvStar : vStar ≤ vMax) (hEq : rangePolicy vMax F (s1 - s0) = vStar) :
    atcAccel α β βB vMax F s0 vStar s1 vStar vStar = 0 := by
  rw [atcAccel_apply, hEq, speedPolicy_eq_of_le hvStar]
  ring

/-- Rolling and aerodynamic drag deceleration `p(v) = aR + cR * v ^ 2`. -/
def rollingAirResistance (aR cR v : ℝ) : ℝ :=
  aR + cR * v ^ 2

theorem rollingAirResistance_def :
    rollingAirResistance = fun aR cR v ↦ aR + cR * v ^ 2 := by
  rfl

@[simp]
theorem rollingAirResistance_apply (aR cR v : ℝ) :
    rollingAirResistance aR cR v = aR + cR * v ^ 2 := by
  rfl

/-- Positive-part (ReLU) acceleration activation `g(x) = max 0 x` modeling zero energy
consumption or regeneration during braking. -/
def accelReLU (x : ℝ) : ℝ :=
  max 0 x

theorem accelReLU_def :
    accelReLU = fun x ↦ max 0 x := by
  rfl

@[simp]
theorem accelReLU_apply (x : ℝ) :
    accelReLU x = max 0 x := by
  rfl

/-- Instantaneous unit-mass tractive power `v * g(vDot + p(v))`. -/
def accelPower (g p : ℝ → ℝ) (v vDot : ℝ) : ℝ :=
  v * g (vDot + p v)

theorem accelPower_def :
    accelPower = fun g p v vDot ↦ v * g (vDot + p v) := by
  rfl

@[simp]
theorem accelPower_apply (g p : ℝ → ℝ) (v vDot : ℝ) :
    accelPower g p v vDot = v * g (vDot + p v) := by
  rfl

/-- Unit-mass energy consumption functional `∫ θ in t0..t, v(θ) * g(vDot(θ) + p(v(θ)))` over the
time horizon `[t0, t]`. -/
noncomputable def energyConsumption (g p : ℝ → ℝ) (v vDot : ℝ → ℝ) (t0 t : ℝ) : ℝ :=
  ∫ θ in t0..t, accelPower g p (v θ) (vDot θ)

theorem energyConsumption_def :
    energyConsumption = fun g p v vDot t0 t ↦
      ∫ θ in t0..t, accelPower g p (v θ) (vDot θ) := by
  rfl

@[simp]
theorem energyConsumption_apply (g p : ℝ → ℝ) (v vDot : ℝ → ℝ) (t0 t : ℝ) :
    energyConsumption g p v vDot t0 t = ∫ θ in t0..t, accelPower g p (v θ) (vDot θ) := by
  rfl

/-- Nonnegativity of `rollingAirResistance aR cR v` for nonnegative coefficients `aR, cR`. -/
theorem rollingAirResistance_nonneg {aR cR : ℝ} (haR : 0 ≤ aR) (hcR : 0 ≤ cR) (v : ℝ) :
    0 ≤ rollingAirResistance aR cR v := by
  rw [rollingAirResistance_apply]
  positivity

/-- During braking (`vDot + p v ≤ 0`), instantaneous tractive power under `accelReLU` vanishes. -/
theorem accelPower_accelReLU_eq_zero_of_braking {p : ℝ → ℝ} {v vDot : ℝ}
    (hBrake : vDot + p v ≤ 0) :
    accelPower accelReLU p v vDot = 0 := by
  rw [accelPower_apply, accelReLU_apply, max_eq_left hBrake, mul_zero]

/-- Instantaneous tractive power under `accelReLU` is nonnegative whenever speed `v ≥ 0`. -/
theorem accelPower_accelReLU_nonneg (p : ℝ → ℝ) {v : ℝ} (hv : 0 ≤ v) (vDot : ℝ) :
    0 ≤ accelPower accelReLU p v vDot := by
  rw [accelPower_apply, accelReLU_apply]
  exact mul_nonneg hv (le_max_left 0 _)

/-- Energy consumption under `accelReLU` is nonnegative over any forward time horizon `t0 ≤ t`
with nonnegative speed `v(θ) ≥ 0` on `[t0, t]`. -/
theorem energyConsumption_accelReLU_nonneg (p : ℝ → ℝ) {v vDot : ℝ → ℝ} {t0 t : ℝ}
    (ht : t0 ≤ t) (hv : ∀ θ ∈ Set.Icc t0 t, 0 ≤ v θ) :
    0 ≤ energyConsumption accelReLU p v vDot t0 t := by
  rw [energyConsumption_apply]
  exact intervalIntegral.integral_nonneg ht fun θ hθ ↦
    accelPower_accelReLU_nonneg p (hv θ hθ) (vDot θ)

/-- Pointwise dominance of instantaneous tractive power on `[t0, t]` implies dominance of total
energy consumption. -/
theorem energyConsumption_mono_on {g p : ℝ → ℝ} {v1 vDot1 v2 vDot2 : ℝ → ℝ} {t0 t : ℝ}
    (ht : t0 ≤ t)
    (hInt1 : IntervalIntegrable (fun θ ↦ accelPower g p (v1 θ) (vDot1 θ))
      MeasureTheory.volume t0 t)
    (hInt2 : IntervalIntegrable (fun θ ↦ accelPower g p (v2 θ) (vDot2 θ))
      MeasureTheory.volume t0 t)
    (hDom : ∀ θ ∈ Set.Icc t0 t,
      accelPower g p (v1 θ) (vDot1 θ) ≤ accelPower g p (v2 θ) (vDot2 θ)) :
    energyConsumption g p v1 vDot1 t0 t ≤ energyConsumption g p v2 vDot2 t0 t := by
  rw [energyConsumption_apply, energyConsumption_apply]
  exact intervalIntegral.integral_mono_on ht hInt1 hInt2 hDom

/-! ## Nominal benchmark parameter witness -/

/-- Bundle of physical, human-driver, automated-vehicle, range-policy, resistance, and
linearized gradient parameters used in the numerical case studies and stability charts. -/
structure BenchmarkParams where
  /-- Vehicle length `l` (m). -/
  l : ℝ
  /-- Braking deceleration limit magnitude `a_min` (m/s²). -/
  aMin : ℝ
  /-- Acceleration capability `a_max` (m/s²). -/
  aMax : ℝ
  /-- Human-driver reaction delay `τ` (s). -/
  τ : ℝ
  /-- Human-driver headway gain `α_H` (s⁻¹). -/
  αH : ℝ
  /-- Human-driver relative-speed gain `β_H` (s⁻¹). -/
  βH : ℝ
  /-- Automated-vehicle feedback delay `σ` (s). -/
  σ : ℝ
  /-- Automated-vehicle headway gain `α` (s⁻¹). -/
  α : ℝ
  /-- Automated-vehicle forward speed gain `β` (s⁻¹). -/
  β : ℝ
  /-- Traffic-control backward speed gain `β_B` (s⁻¹). -/
  βB : ℝ
  /-- Standstill headway `h_st` (m). -/
  hSt : ℝ
  /-- Free-flow headway `h_go` (m). -/
  hGo : ℝ
  /-- Highway speed limit `v_max` (m/s). -/
  vMax : ℝ
  /-- Constant rolling-resistance deceleration `a_r` (m/s²). -/
  aR : ℝ
  /-- Quadratic aerodynamic-drag coefficient `c_r` (m⁻¹). -/
  cR : ℝ
  /-- Linearized human-driver range-policy gradient `κ_H` (s⁻¹). -/
  κH : ℝ
  /-- Linearized automated-vehicle range-policy gradient `κ` (s⁻¹). -/
  κ : ℝ

/-- Nominal parameter set reported in the benchmark table (`l = 5`, `aMin = 7`, `aMax = 3`,
`τ = 0.8`, `αH = 0.1`, `βH = 0.6`, `σ = 0.6`, `α = 0.4`, `β = 0.5`, `βB = 0.2`, `hSt = 5`,
`hGo = 55`, `vMax = 30`, `aR = 0.0981`, `cR = 0.0003`, `κH = 0.7`, `κ = 0.6`). -/
noncomputable def nominalBenchmarkParams : BenchmarkParams where
  l := 5
  aMin := 7
  aMax := 3
  τ := 0.8
  αH := 0.1
  βH := 0.6
  σ := 0.6
  α := 0.4
  β := 0.5
  βB := 0.2
  hSt := 5
  hGo := 55
  vMax := 30
  aR := 0.0981
  cR := 0.0003
  κH := 0.7
  κ := 0.6

theorem nominalBenchmarkParams_def :
    nominalBenchmarkParams =
      { l := 5, aMin := 7, aMax := 3, τ := 0.8, αH := 0.1, βH := 0.6, σ := 0.6,
        α := 0.4, β := 0.5, βB := 0.2, hSt := 5, hGo := 55, vMax := 30,
        aR := 0.0981, cR := 0.0003, κH := 0.7, κ := 0.6 } := by
  rfl

@[simp] theorem nominalBenchmarkParams_l : nominalBenchmarkParams.l = 5 := by rfl
@[simp] theorem nominalBenchmarkParams_aMin : nominalBenchmarkParams.aMin = 7 := by rfl
@[simp] theorem nominalBenchmarkParams_aMax : nominalBenchmarkParams.aMax = 3 := by rfl
@[simp] theorem nominalBenchmarkParams_τ : nominalBenchmarkParams.τ = 0.8 := by rfl
@[simp] theorem nominalBenchmarkParams_αH : nominalBenchmarkParams.αH = 0.1 := by rfl
@[simp] theorem nominalBenchmarkParams_βH : nominalBenchmarkParams.βH = 0.6 := by rfl
@[simp] theorem nominalBenchmarkParams_σ : nominalBenchmarkParams.σ = 0.6 := by rfl
@[simp] theorem nominalBenchmarkParams_α : nominalBenchmarkParams.α = 0.4 := by rfl
@[simp] theorem nominalBenchmarkParams_β : nominalBenchmarkParams.β = 0.5 := by rfl
@[simp] theorem nominalBenchmarkParams_βB : nominalBenchmarkParams.βB = 0.2 := by rfl
@[simp] theorem nominalBenchmarkParams_hSt : nominalBenchmarkParams.hSt = 5 := by rfl
@[simp] theorem nominalBenchmarkParams_hGo : nominalBenchmarkParams.hGo = 55 := by rfl
@[simp] theorem nominalBenchmarkParams_vMax : nominalBenchmarkParams.vMax = 30 := by rfl
@[simp] theorem nominalBenchmarkParams_aR : nominalBenchmarkParams.aR = 0.0981 := by rfl
@[simp] theorem nominalBenchmarkParams_cR : nominalBenchmarkParams.cR = 0.0003 := by rfl
@[simp] theorem nominalBenchmarkParams_κH : nominalBenchmarkParams.κH = 0.7 := by rfl
@[simp] theorem nominalBenchmarkParams_κ : nominalBenchmarkParams.κ = 0.6 := by rfl

/-- Non-degeneracy of the nominal acceleration limits, headway bounds, speed limit, delays, and
control/resistance gains. -/
theorem nominalBenchmarkParams_nondegenerate :
    -nominalBenchmarkParams.aMin < 0 ∧
      0 < nominalBenchmarkParams.aMax ∧
      0 < nominalBenchmarkParams.hSt ∧
      nominalBenchmarkParams.hSt < nominalBenchmarkParams.hGo ∧
      0 < nominalBenchmarkParams.vMax ∧
      0 < nominalBenchmarkParams.τ ∧
      0 < nominalBenchmarkParams.σ ∧
      0 < nominalBenchmarkParams.αH ∧
      0 < nominalBenchmarkParams.βH ∧
      0 < nominalBenchmarkParams.α ∧
      0 < nominalBenchmarkParams.β ∧
      0 < nominalBenchmarkParams.βB ∧
      0 < nominalBenchmarkParams.aR ∧
      0 < nominalBenchmarkParams.cR := by
  simp only [nominalBenchmarkParams_aMin, nominalBenchmarkParams_aMax,
    nominalBenchmarkParams_hSt, nominalBenchmarkParams_hGo, nominalBenchmarkParams_vMax,
    nominalBenchmarkParams_τ, nominalBenchmarkParams_σ, nominalBenchmarkParams_αH,
    nominalBenchmarkParams_βH, nominalBenchmarkParams_α, nominalBenchmarkParams_β,
    nominalBenchmarkParams_βB, nominalBenchmarkParams_aR, nominalBenchmarkParams_cR]
  norm_num

/-- Consistency check: the derivative of the nominal automated-vehicle affine range policy
`avRangeShape 30 5 55` equals `0.6 = nominalBenchmarkParams.κ` at every headway `h`. -/
theorem nominal_deriv_avRangeShape (h : ℝ) :
    deriv (avRangeShape nominalBenchmarkParams.vMax nominalBenchmarkParams.hSt
      nominalBenchmarkParams.hGo) h = nominalBenchmarkParams.κ := by
  rw [deriv_avRangeShape]
  simp only [nominalBenchmarkParams_vMax, nominalBenchmarkParams_hSt,
    nominalBenchmarkParams_hGo, nominalBenchmarkParams_κ]
  norm_num

/-- Consistency check: `κH = 0.7` corresponds to the unique equilibrium headway
`h* = 155 / 6` m (`25 + 5 / 6` m, strictly inside `(hSt, hGo) = (5, 55)` with
`0 < ovmRangeShape < vMax`) at which `deriv (ovmRangeShape 30 5 55) h* = 0.7`. -/
theorem nominal_deriv_ovmRangeShape_at_κH :
    deriv (ovmRangeShape nominalBenchmarkParams.vMax nominalBenchmarkParams.hSt
      nominalBenchmarkParams.hGo) (155 / 6) = nominalBenchmarkParams.κH ∧
    nominalBenchmarkParams.hSt < (155 / 6 : ℝ) ∧
    (155 / 6 : ℝ) < nominalBenchmarkParams.hGo ∧
    0 < ovmRangeShape nominalBenchmarkParams.vMax nominalBenchmarkParams.hSt
      nominalBenchmarkParams.hGo (155 / 6) ∧
    ovmRangeShape nominalBenchmarkParams.vMax nominalBenchmarkParams.hSt
      nominalBenchmarkParams.hGo (155 / 6) < nominalBenchmarkParams.vMax := by
  rw [deriv_ovmRangeShape, ovmRangeShape_apply]
  simp only [nominalBenchmarkParams_vMax, nominalBenchmarkParams_hSt,
    nominalBenchmarkParams_hGo, nominalBenchmarkParams_κH]
  norm_num

end Papers.arxiv_2204_11177
