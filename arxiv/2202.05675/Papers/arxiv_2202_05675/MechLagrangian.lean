module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Blaschke, Ondřej Nicolas Karpíšek,
   "Mechanization of scalar field theory in 1+1 dimensions", arXiv:2202.05675 (v1),
   https://arxiv.org/abs/2202.05675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2202_05675.FieldTheory
public import Papers.arxiv_2202_05675.MechField

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Spatial Integration and Effective Mech-Lagrangian

This module formalizes the exact spatial integration of the 1+1-dimensional scalar field
Lagrangian, energy, and momentum densities on piecewise-linear mech-field configurations from
Sections II.C–II.D of Filip Blaschke and Ondřej Nicolas Karpíšek,
*Mechanization of scalar field theory in 1+1 dimensions* (`arXiv:2202.05675v1`):

* **Time-dependent mech-field kinematics**: joint velocity vector `jointPhiDot` (vanishing at the
  fixed vacua `vL, vR`), segment velocity traces `segVelTraceA`
  (`Φ_{a+1,a} = φ̇_{a+1} - k_{a+1} ẋ_{a+1}`) and `segVelTraceB` (`Φ_{a,a} = φ̇_a - k_{a+1} ẋ_a`),
  segment slope time derivative `segSlopeDot`, average segment velocity `segAvgVel`, and piecewise
  time derivative `mechFieldTimeDeriv` (`hasDerivAt_mechField_time` away from joints).
* **Discrete effective functionals**: regularized potential slope average `potentialSlopeAvg`
  (handling both `φ_{a+1} ≠ φ_a` via `(Vcal(φ_{a+1}) - Vcal(φ_a)) / (φ_{a+1} - φ_a)` and flat
  segments `φ_{a+1} = φ_a` via `V(φ_a)`), segment mass `segMass`, `totalMass`,
  `mechKineticEnergy` (with all four equivalent algebraic forms), `mechGradientEnergy`,
  `mechPotentialEnergy`, `mechLagrangian`, `mechMomentum`, and `mechEnergy`.
* **Exact spatial integration over `ℝ`**: proving Lebesgue integrability over `ℝ` and exact
  equality between the continuum integrals of `scalarLagrangianDensity`, `scalarEnergyDensity`,
  `scalarMomentumDensity`, kinetic energy density, gradient energy density, and potential energy
  density and their discrete mechanized counterparts.

## Main declarations

* `jointPhiDot`, `segJumpDot`, `segWidthDot`, `segSlopeDot`, `segVelTraceA`, `segVelTraceB`,
  `segAvgVel`, `mechFieldTimeDeriv`, `hasDerivAt_mechField_time`
* `potentialSlopeAvg`, `segMass`, `totalMass`, `mechKineticEnergy`, `mechGradientEnergy`,
  `mechPotentialEnergy`, `mechLagrangian`, `mechSegMomentum`, `mechMomentum`, `mechEnergy`
* `mechKineticEnergy_eq_traceForm`, `mechKineticEnergy_eq_posForm`,
  `mechKineticEnergy_eq_avgVelForm`
* `integral_mechGradientDensity`, `integral_mechKineticDensity`, `integral_mechPotentialDensity`,
  `integral_mechMomentumDensity`, `integral_mechLagrangianDensity`, `integral_mechEnergyDensity`

## Source correspondence

* `master2.tex` (`arXiv:2202.05675v1`), Sections II.C–II.D:
  * Section II.C (–): exact spatial integration of gradient,
    kinetic, and potential densities, all equivalent kinetic energy forms, and `mechLagrangian`.
  * Section II.D: `mechMomentum`, `mechEnergy`, `segAvgVel`, `segMass`, and `totalMass`.

## Formalization Notes

* In `master2.tex` (`arXiv:2202.05675v1`), Section II.D displays the
  total mass sum starting at `a = 1` (`∑_{a=1}^{N-1} M_a`), omitting the leftmost interior segment
  `a = 0` (`M_0 = k_1^2 Δx_0`), which conflicts with the Galilean shift coefficient `(1/2) M V^2`
  and the `N = 1` mech-kink mass `m_K = M_0`. Here `totalMass` sums over all `a : Fin N`.
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

noncomputable section

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Time-Dependent Mech-Field Kinematics & Time Derivative -/

section TimeKinematics

/-- Joint field velocities `φ̇₀, …, φ̇_N`, vanishing at the fixed asymptotic vacua `0` and `N`
and equal to `phidot a` at interior joints `a + 1`. -/
def jointPhiDot (N : ℕ) (phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  jointPhi N 0 0 phidot i

theorem jointPhiDot_def (N : ℕ) (phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    jointPhiDot N phidot i = jointPhi N 0 0 phidot i := rfl

theorem jointPhiDot_apply (N : ℕ) (phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    jointPhiDot N phidot i = jointPhi N 0 0 phidot i := rfl

@[simp]
theorem jointPhiDot_zero (N : ℕ) (phidot : Fin (N - 1) → ℝ) :
    jointPhiDot N phidot 0 = 0 :=
  jointPhi_zero N 0 0 phidot

@[simp]
theorem jointPhiDot_last {N : ℕ} (hN : 1 ≤ N) (phidot : Fin (N - 1) → ℝ) :
    jointPhiDot N phidot ⟨N, Nat.lt_succ_self N⟩ = 0 :=
  jointPhi_last hN 0 0 phidot

@[simp]
theorem jointPhiDot_interior {N : ℕ} (phidot : Fin (N - 1) → ℝ) (a : Fin (N - 1)) :
    jointPhiDot N phidot ⟨a.1 + 1, by omega⟩ = phidot a :=
  jointPhi_interior 0 0 phidot a

/-- Time derivative `Δφ̇_a = φ̇_{a+1} - φ̇_a` of the `a`-th segment field jump. -/
def segJumpDot (N : ℕ) (phidot : Fin (N - 1) → ℝ) (a : Fin N) : ℝ :=
  jointPhiDot N phidot a.succ - jointPhiDot N phidot a.castSucc

theorem segJumpDot_def (N : ℕ) (phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segJumpDot N phidot a = jointPhiDot N phidot a.succ - jointPhiDot N phidot a.castSucc := rfl

@[simp]
theorem segJumpDot_apply (N : ℕ) (phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segJumpDot N phidot a = jointPhiDot N phidot a.succ - jointPhiDot N phidot a.castSucc := rfl

/-- Time derivative `Δẋ_a = ẋ_{a+1} - ẋ_a` of the `a`-th segment width. -/
def segWidthDot {N : ℕ} (xdot : Fin (N + 1) → ℝ) (a : Fin N) : ℝ :=
  xdot a.succ - xdot a.castSucc

theorem segWidthDot_def {N : ℕ} (xdot : Fin (N + 1) → ℝ) (a : Fin N) :
    segWidthDot xdot a = xdot a.succ - xdot a.castSucc := rfl

@[simp]
theorem segWidthDot_apply {N : ℕ} (xdot : Fin (N + 1) → ℝ) (a : Fin N) :
    segWidthDot xdot a = xdot a.succ - xdot a.castSucc := rfl

/-- Time derivative `k̇_{a+1} = (Δφ̇_a - k_{a+1} Δẋ_a) / Δx_a` of the `a`-th segment slope. -/
def segSlopeDot {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) : ℝ :=
  (segJumpDot N phidot a - segSlope vL vR x φ a * segWidthDot xdot a) / segWidth x a

theorem segSlopeDot_def {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segSlopeDot vL vR x xdot φ phidot a =
      (segJumpDot N phidot a - segSlope vL vR x φ a * segWidthDot xdot a) / segWidth x a := rfl

@[simp]
theorem segSlopeDot_apply {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segSlopeDot vL vR x xdot φ phidot a =
      (segJumpDot N phidot a - segSlope vL vR x φ a * segWidthDot xdot a) / segWidth x a := rfl

/-- Right-endpoint co-moving velocity trace `Φ_{a+1,a} = φ̇_{a+1} - k_{a+1} ẋ_{a+1}`. -/
def segVelTraceA {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) : ℝ :=
  jointPhiDot N phidot a.succ - segSlope vL vR x φ a * xdot a.succ

theorem segVelTraceA_def {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segVelTraceA vL vR x xdot φ phidot a =
      jointPhiDot N phidot a.succ - segSlope vL vR x φ a * xdot a.succ := rfl

@[simp]
theorem segVelTraceA_apply {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segVelTraceA vL vR x xdot φ phidot a =
      jointPhiDot N phidot a.succ - segSlope vL vR x φ a * xdot a.succ := rfl

/-- Left-endpoint co-moving velocity trace `Φ_{a,a} = φ̇_a - k_{a+1} ẋ_a`. -/
def segVelTraceB {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) : ℝ :=
  jointPhiDot N phidot a.castSucc - segSlope vL vR x φ a * xdot a.castSucc

theorem segVelTraceB_def {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segVelTraceB vL vR x xdot φ phidot a =
      jointPhiDot N phidot a.castSucc - segSlope vL vR x φ a * xdot a.castSucc := rfl

@[simp]
theorem segVelTraceB_apply {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segVelTraceB vL vR x xdot φ phidot a =
      jointPhiDot N phidot a.castSucc - segSlope vL vR x φ a * xdot a.castSucc := rfl

/-- Average segment velocity `Ū_a = -(1 / 2) (Φ_{a+1,a} + Φ_{a,a})`. -/
def segAvgVel {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) : ℝ :=
  -(1 / 2 : ℝ) * (segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a)

theorem segAvgVel_def {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segAvgVel vL vR x xdot φ phidot a =
      -(1 / 2 : ℝ) *
        (segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a) := rfl

@[simp]
theorem segAvgVel_apply {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segAvgVel vL vR x xdot φ phidot a =
      -(1 / 2 : ℝ) *
        (segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a) := rfl

theorem segVelTraceA_sub_segVelTraceB {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segVelTraceA vL vR x xdot φ phidot a - segVelTraceB vL vR x xdot φ phidot a =
      segJumpDot N phidot a - segSlope vL vR x φ a * segWidthDot xdot a := by
  simp only [segVelTraceA_apply, segVelTraceB_apply, segJumpDot_apply, segWidthDot_apply]
  ring

theorem segSlopeDot_mul_segWidth {N : ℕ} (vL vR : ℝ) {x : Fin (N + 1) → ℝ}
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) {a : Fin N}
    (hx : segWidth x a ≠ 0) :
    segSlopeDot vL vR x xdot φ phidot a * segWidth x a =
      segVelTraceA vL vR x xdot φ phidot a - segVelTraceB vL vR x xdot φ phidot a := by
  rw [segSlopeDot_apply, div_mul_cancel₀ _ hx, segVelTraceA_sub_segVelTraceB]

/-- Piecewise spatial-temporal derivative `∂_t φ_M(z, t)` of a time-dependent mech-field. -/
def mechFieldTimeDeriv {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (z : ℝ) : ℝ :=
  ∑ a : Fin N,
    (segSlopeDot vL vR x xdot φ phidot a * (z - x a.castSucc) +
      segVelTraceB vL vR x xdot φ phidot a) *
      (heavisideStep (z - x a.castSucc) - heavisideStep (z - x a.succ))

theorem mechFieldTimeDeriv_def {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (z : ℝ) :
    mechFieldTimeDeriv vL vR x xdot φ phidot z =
      ∑ a : Fin N,
        (segSlopeDot vL vR x xdot φ phidot a * (z - x a.castSucc) +
          segVelTraceB vL vR x xdot φ phidot a) *
          (heavisideStep (z - x a.castSucc) - heavisideStep (z - x a.succ)) := rfl

theorem mechFieldTimeDeriv_apply {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (z : ℝ) :
    mechFieldTimeDeriv vL vR x xdot φ phidot z =
      ∑ a : Fin N,
        (segSlopeDot vL vR x xdot φ phidot a * (z - x a.castSucc) +
          segVelTraceB vL vR x xdot φ phidot a) *
          (heavisideStep (z - x a.castSucc) - heavisideStep (z - x a.succ)) := rfl

theorem mechFieldTimeDeriv_eq_zero_of_lt {N : ℕ} {vL vR : ℝ} {x xdot : Fin (N + 1) → ℝ}
    {φ phidot : Fin (N - 1) → ℝ} (hx : Monotone x) {z : ℝ} (hz : z < x 0) :
    mechFieldTimeDeriv vL vR x xdot φ phidot z = 0 := by
  have h0 : ∀ i : Fin (N + 1), heavisideStep (z - x i) = 0 := fun i ↦
    heavisideStep_of_neg (sub_neg.mpr (hz.trans_le (hx (Fin.zero_le i))))
  simp [mechFieldTimeDeriv_def, h0]

theorem mechFieldTimeDeriv_eq_zero_of_gt {N : ℕ} {vL vR : ℝ} {x xdot : Fin (N + 1) → ℝ}
    {φ phidot : Fin (N - 1) → ℝ} (hx : Monotone x) {z : ℝ}
    (hz : x ⟨N, Nat.lt_succ_self N⟩ < z) :
    mechFieldTimeDeriv vL vR x xdot φ phidot z = 0 := by
  have h1 : ∀ i : Fin (N + 1), heavisideStep (z - x i) = 1 := fun i ↦
    heavisideStep_of_nonneg (sub_nonneg.mpr ((hx (Fin.le_last i)).trans hz.le))
  simp [mechFieldTimeDeriv_def, h1]

theorem mechFieldTimeDeriv_eq_on_Ioo {N : ℕ} {vL vR : ℝ} {x xdot : Fin (N + 1) → ℝ}
    {φ phidot : Fin (N - 1) → ℝ} (hx : Monotone x) (a₀ : Fin N)
    {z : ℝ} (hzL : x a₀.castSucc < z) (hzR : z < x a₀.succ) :
    mechFieldTimeDeriv vL vR x xdot φ phidot z =
      segSlopeDot vL vR x xdot φ phidot a₀ * (z - x a₀.castSucc) +
        segVelTraceB vL vR x xdot φ phidot a₀ := by
  rw [mechFieldTimeDeriv_apply]
  have hseg : ∀ a : Fin N,
      (segSlopeDot vL vR x xdot φ phidot a * (z - x a.castSucc) +
        segVelTraceB vL vR x xdot φ phidot a) *
        (heavisideStep (z - x a.castSucc) - heavisideStep (z - x a.succ)) =
        if a = a₀ then
          segSlopeDot vL vR x xdot φ phidot a * (z - x a.castSucc) +
            segVelTraceB vL vR x xdot φ phidot a
        else 0 := fun a ↦ by
    rcases lt_trichotomy a a₀ with ha | rfl | ha
    · have h1 : heavisideStep (z - x a.castSucc) = 1 :=
        heavisideStep_of_nonneg (sub_nonneg.mpr ((hx a.castSucc_le_succ).trans
          ((hx (Fin.succ_le_castSucc_iff.mpr ha)).trans hzL.le)))
      have h2 : heavisideStep (z - x a.succ) = 1 :=
        heavisideStep_of_nonneg (sub_nonneg.mpr
          ((hx (Fin.succ_le_castSucc_iff.mpr ha)).trans hzL.le))
      simp [ha.ne, h1, h2]
    · have h1 : heavisideStep (z - x a.castSucc) = 1 :=
        heavisideStep_of_nonneg (sub_nonneg.mpr hzL.le)
      have h2 : heavisideStep (z - x a.succ) = 0 :=
        heavisideStep_of_neg (sub_neg.mpr hzR)
      simp [h1, h2]
    · have h1 : heavisideStep (z - x a.castSucc) = 0 :=
        heavisideStep_of_neg (sub_neg.mpr
          (hzR.trans_le (hx (Fin.succ_le_castSucc_iff.mpr ha))))
      have h2 : heavisideStep (z - x a.succ) = 0 :=
        heavisideStep_of_neg (sub_neg.mpr
          (hzR.trans_le ((hx (Fin.succ_le_castSucc_iff.mpr ha)).trans
            (hx a.castSucc_le_succ))))
      simp [ha.ne', h1, h2]
  simp only [hseg, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma hasDerivAt_jointPhi {N : ℕ} (vL vR : ℝ) {φ : ℝ → Fin (N - 1) → ℝ}
    {phidot : Fin (N - 1) → ℝ} {t₀ : ℝ}
    (hφ : ∀ b : Fin (N - 1), HasDerivAt (fun t ↦ φ t b) (phidot b) t₀) (i : Fin (N + 1)) :
    HasDerivAt (fun t ↦ jointPhi N vL vR (φ t) i) (jointPhiDot N phidot i) t₀ := by
  simp only [jointPhi_def, jointPhiDot_def]
  split_ifs with h0 hN
  · exact hasDerivAt_const t₀ vL
  · exact hφ ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) hN⟩
  · exact hasDerivAt_const t₀ vR

private lemma exists_seg_of_strictMono_of_notMem_range {N : ℕ}
    {x : Fin (N + 1) → ℝ} {z : ℝ} (hz : z ∉ Set.range x)
    (hzL : x 0 < z) (hzR : z < x ⟨N, Nat.lt_succ_self N⟩) :
    ∃ a : Fin N, x a.castSucc < z ∧ z < x a.succ := by
  by_contra hnone
  push Not at hnone
  have hind : ∀ k : ℕ, (hk : k ≤ N) → x ⟨k, Nat.lt_succ_of_le hk⟩ < z := by
    intro k hk
    induction k with
    | zero => exact hzL
    | succ m ih =>
        have hm : m < N := hk
        let a : Fin N := ⟨m, hm⟩
        have hlt : x a.castSucc < z := ih (Nat.le_of_lt hm)
        have hle : x a.succ ≤ z := hnone a hlt
        have hs : (⟨m + 1, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = a.succ := rfl
        rw [hs]
        exact lt_of_le_of_ne hle (fun h ↦ hz ⟨a.succ, h⟩)
  exact absurd (hind N le_rfl) (not_lt.mpr hzR.le)

/-- **Time derivative of a moving mech-field**: at any time `t₀` with strictly ordered joints
`x t₀` and any point `z ∉ Set.range (x t₀)`, `t ↦ mechField vL vR (x t) (φ t) z` is
differentiable at `t₀` with derivative `mechFieldTimeDeriv vL vR (x t₀) xdot (φ t₀) phidot z`. -/
theorem hasDerivAt_mechField_time {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ)
    {x : ℝ → Fin (N + 1) → ℝ} {xdot : Fin (N + 1) → ℝ}
    {φ : ℝ → Fin (N - 1) → ℝ} {phidot : Fin (N - 1) → ℝ} {t₀ : ℝ}
    (hx_mono : StrictMono (x t₀))
    (hx : ∀ i : Fin (N + 1), HasDerivAt (fun t ↦ x t i) (xdot i) t₀)
    (hφ : ∀ b : Fin (N - 1), HasDerivAt (fun t ↦ φ t b) (phidot b) t₀)
    {z : ℝ} (hz : z ∉ Set.range (x t₀)) :
    HasDerivAt (fun t ↦ mechField vL vR (x t) (φ t) z)
      (mechFieldTimeDeriv vL vR (x t₀) xdot (φ t₀) phidot z) t₀ := by
  have hx_cont : ∀ i : Fin (N + 1), ContinuousAt (fun t ↦ x t i) t₀ := fun i ↦
    (hx i).continuousAt
  have hmono_ev : ∀ᶠ t in 𝓝 t₀, StrictMono (x t) := by
    have hstep : ∀ a : Fin N, ∀ᶠ t in 𝓝 t₀, x t a.castSucc < x t a.succ := fun a ↦
      (hx_cont a.castSucc).eventually_lt (hx_cont a.succ) (hx_mono a.castSucc_lt_succ)
    filter_upwards [eventually_all.mpr hstep] with t ht
    exact Fin.strictMono_iff_lt_succ.mpr ht
  rcases lt_or_ge z (x t₀ 0) with hzL | hzL
  · rw [mechFieldTimeDeriv_eq_zero_of_lt hx_mono.monotone hzL]
    have hlt_ev : ∀ᶠ t in 𝓝 t₀, z < x t 0 :=
      (continuousAt_const).eventually_lt (hx_cont 0) hzL
    refine (hasDerivAt_const t₀ vL).congr_of_eventuallyEq ?_
    filter_upwards [hmono_ev, hlt_ev] with t hmt hzt
    exact mechField_eq_left_of_le_of_strictMono hN vL vR (x t) (φ t) hmt hzt.le
  · have hzL' : x t₀ 0 < z := lt_of_le_of_ne hzL (fun h ↦ hz ⟨0, h⟩)
    rcases lt_or_ge (x t₀ ⟨N, Nat.lt_succ_self N⟩) z with hzR | hzR
    · rw [mechFieldTimeDeriv_eq_zero_of_gt hx_mono.monotone hzR]
      have hgt_ev : ∀ᶠ t in 𝓝 t₀, x t ⟨N, Nat.lt_succ_self N⟩ < z :=
        (hx_cont ⟨N, Nat.lt_succ_self N⟩).eventually_lt continuousAt_const hzR
      refine (hasDerivAt_const t₀ vR).congr_of_eventuallyEq ?_
      filter_upwards [hmono_ev, hgt_ev] with t hmt hzt
      exact mechField_eq_right_of_le_of_strictMono hN vL vR (x t) (φ t) hmt hzt.le
    · have hzR' : z < x t₀ ⟨N, Nat.lt_succ_self N⟩ :=
        lt_of_le_of_ne hzR (fun h ↦ hz ⟨⟨N, Nat.lt_succ_self N⟩, h.symm⟩)
      obtain ⟨a₀, haL, haR⟩ := exists_seg_of_strictMono_of_notMem_range hz hzL' hzR'
      rw [mechFieldTimeDeriv_eq_on_Ioo hx_mono.monotone a₀ haL haR]
      have haL_ev : ∀ᶠ t in 𝓝 t₀, x t a₀.castSucc < z :=
        (hx_cont a₀.castSucc).eventually_lt continuousAt_const haL
      have haR_ev : ∀ᶠ t in 𝓝 t₀, z < x t a₀.succ :=
        continuousAt_const.eventually_lt (hx_cont a₀.succ) haR
      have hd_j : HasDerivAt (fun t ↦ segJump vL vR (φ t) a₀) (segJumpDot N phidot a₀) t₀ := by
        simp_rw [segJump_apply, segJumpDot_apply]
        exact (hasDerivAt_jointPhi vL vR hφ a₀.succ).sub
          (hasDerivAt_jointPhi vL vR hφ a₀.castSucc)
      have hd_w : HasDerivAt (fun t ↦ segWidth (x t) a₀) (segWidthDot xdot a₀) t₀ := by
        simp_rw [segWidth_apply, segWidthDot_apply]
        exact (hx a₀.succ).sub (hx a₀.castSucc)
      have hw0 : segWidth (x t₀) a₀ ≠ 0 := (segWidth_pos_of_strictMono hx_mono a₀).ne'
      have hd_k : HasDerivAt (fun t ↦ segSlope vL vR (x t) (φ t) a₀)
          (segSlopeDot vL vR (x t₀) xdot (φ t₀) phidot a₀) t₀ := by
        simp_rw [segSlope_apply]
        refine (hd_j.div hd_w hw0).congr_deriv ?_
        rw [segSlopeDot_apply, segSlope_apply]
        field_simp [hw0]
      have hd_dz : HasDerivAt (fun t ↦ z - x t a₀.castSucc) (-xdot a₀.castSucc) t₀ :=
        ((hasDerivAt_const t₀ z).sub (hx a₀.castSucc)).congr_deriv (by ring)
      have hd_tot : HasDerivAt
          (fun t ↦ segSlope vL vR (x t) (φ t) a₀ * (z - x t a₀.castSucc) +
            jointPhi N vL vR (φ t) a₀.castSucc)
          (segSlopeDot vL vR (x t₀) xdot (φ t₀) phidot a₀ * (z - x t₀ a₀.castSucc) +
            segVelTraceB vL vR (x t₀) xdot (φ t₀) phidot a₀) t₀ := by
        refine ((hd_k.mul hd_dz).add (hasDerivAt_jointPhi vL vR hφ a₀.castSucc)).congr_deriv ?_
        rw [segVelTraceB_apply]
        ring
      refine hd_tot.congr_of_eventuallyEq ?_
      filter_upwards [hmono_ev, haL_ev, haR_ev] with t hmt hL' hR'
      exact mechField_eq_on_segment_of_strictMono hN vL vR (x t) (φ t) hmt a₀ hL'.le hR'.le

end TimeKinematics

/-! ### 2. Discrete Effective Lagrangian, Momentum, Energy & Mass -/

section DiscreteFunctionals

/-- Regularized potential slope average `(Vcal φ₁ - Vcal φ₀) / (φ₁ - φ₀)` for `φ₁ ≠ φ₀`
and `V φ₀` on flat segments `φ₁ = φ₀`. -/
def potentialSlopeAvg (V Vcal : ℝ → ℝ) (φ₀ φ₁ : ℝ) : ℝ :=
  if φ₁ = φ₀ then V φ₀ else (Vcal φ₁ - Vcal φ₀) / (φ₁ - φ₀)

theorem potentialSlopeAvg_def (V Vcal : ℝ → ℝ) (φ₀ φ₁ : ℝ) :
    potentialSlopeAvg V Vcal φ₀ φ₁ =
      if φ₁ = φ₀ then V φ₀ else (Vcal φ₁ - Vcal φ₀) / (φ₁ - φ₀) := rfl

@[simp]
theorem potentialSlopeAvg_self (V Vcal : ℝ → ℝ) (φ₀ : ℝ) :
    potentialSlopeAvg V Vcal φ₀ φ₀ = V φ₀ := by
  simp [potentialSlopeAvg]

theorem potentialSlopeAvg_of_ne (V Vcal : ℝ → ℝ) {φ₀ φ₁ : ℝ} (h : φ₁ ≠ φ₀) :
    potentialSlopeAvg V Vcal φ₀ φ₁ = (Vcal φ₁ - Vcal φ₀) / (φ₁ - φ₀) := by
  simp [potentialSlopeAvg, h]

/-- Effective mass `M_a = k_{a+1}^2 Δx_a` of the `a`-th interior segment. -/
def segMass {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (a : Fin N) : ℝ :=
  (segSlope vL vR x φ a) ^ 2 * segWidth x a

theorem segMass_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (a : Fin N) :
    segMass vL vR x φ a = (segSlope vL vR x φ a) ^ 2 * segWidth x a := rfl

@[simp]
theorem segMass_apply {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (a : Fin N) :
    segMass vL vR x φ a = (segSlope vL vR x φ a) ^ 2 * segWidth x a := rfl

/-- Total effective mass `M = ∑_{a=0}^{N-1} M_a` across all `N` interior segments. -/
def totalMass {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) : ℝ :=
  ∑ a : Fin N, segMass vL vR x φ a

theorem totalMass_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    totalMass vL vR x φ = ∑ a : Fin N, segMass vL vR x φ a := rfl

@[simp]
theorem totalMass_apply {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    totalMass vL vR x φ = ∑ a : Fin N, segMass vL vR x φ a := rfl

/-- Mechanized kinetic energy `T_M = ∑_{a=0}^{N-1} Δx_a [ (1/6)(Δφ̇_a - k_{a+1} Δẋ_a)^2 +
(1/2) Φ_{a+1,a} Φ_{a,a} ]`. -/
def mechKineticEnergy {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) : ℝ :=
  ∑ a : Fin N, segWidth x a *
    ((1 / 6 : ℝ) * (segJumpDot N phidot a - segSlope vL vR x φ a * segWidthDot xdot a) ^ 2 +
      (1 / 2 : ℝ) * segVelTraceA vL vR x xdot φ phidot a *
        segVelTraceB vL vR x xdot φ phidot a)

theorem mechKineticEnergy_def {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    mechKineticEnergy vL vR x xdot φ phidot =
      ∑ a : Fin N, segWidth x a *
        ((1 / 6 : ℝ) * (segJumpDot N phidot a - segSlope vL vR x φ a * segWidthDot xdot a) ^ 2 +
          (1 / 2 : ℝ) * segVelTraceA vL vR x xdot φ phidot a *
            segVelTraceB vL vR x xdot φ phidot a) := rfl

@[simp]
theorem mechKineticEnergy_apply {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    mechKineticEnergy vL vR x xdot φ phidot =
      ∑ a : Fin N, segWidth x a *
        ((1 / 6 : ℝ) * (segJumpDot N phidot a - segSlope vL vR x φ a * segWidthDot xdot a) ^ 2 +
          (1 / 2 : ℝ) * segVelTraceA vL vR x xdot φ phidot a *
            segVelTraceB vL vR x xdot φ phidot a) := rfl

theorem mechKineticEnergy_eq_traceForm {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    mechKineticEnergy vL vR x xdot φ phidot =
      ∑ a : Fin N, (segWidth x a / 6) *
        (segVelTraceA vL vR x xdot φ phidot a ^ 2 +
          segVelTraceA vL vR x xdot φ phidot a * segVelTraceB vL vR x xdot φ phidot a +
          segVelTraceB vL vR x xdot φ phidot a ^ 2) := by
  rw [mechKineticEnergy_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← segVelTraceA_sub_segVelTraceB]
  ring

theorem mechKineticEnergy_eq_posForm {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    mechKineticEnergy vL vR x xdot φ phidot =
      ∑ a : Fin N, (segWidth x a / 12) *
        ((segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a) ^ 2 +
          segVelTraceA vL vR x xdot φ phidot a ^ 2 +
          segVelTraceB vL vR x xdot φ phidot a ^ 2) := by
  rw [mechKineticEnergy_eq_traceForm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

theorem mechKineticEnergy_eq_avgVelForm {N : ℕ} (vL vR : ℝ) {x : Fin (N + 1) → ℝ}
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ)
    (hx : ∀ a : Fin N, segWidth x a ≠ 0) :
    mechKineticEnergy vL vR x xdot φ phidot =
      ∑ a : Fin N,
        ((1 / 24 : ℝ) * (segSlopeDot vL vR x xdot φ phidot a) ^ 2 * (segWidth x a) ^ 3 +
          (1 / 2 : ℝ) * (segAvgVel vL vR x xdot φ phidot a) ^ 2 * segWidth x a) := by
  rw [mechKineticEnergy_eq_traceForm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsd := segSlopeDot_mul_segWidth vL vR xdot φ phidot (hx a)
  rw [segAvgVel_apply]
  calc (segWidth x a / 6) *
        (segVelTraceA vL vR x xdot φ phidot a ^ 2 +
          segVelTraceA vL vR x xdot φ phidot a * segVelTraceB vL vR x xdot φ phidot a +
          segVelTraceB vL vR x xdot φ phidot a ^ 2)
      = (1 / 24 : ℝ) *
          (segVelTraceA vL vR x xdot φ phidot a - segVelTraceB vL vR x xdot φ phidot a) ^ 2 *
          segWidth x a +
          (1 / 2 : ℝ) *
            (-(1 / 2 : ℝ) *
              (segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a)) ^ 2 *
            segWidth x a := by ring
    _ = (1 / 24 : ℝ) * (segSlopeDot vL vR x xdot φ phidot a * segWidth x a) ^ 2 * segWidth x a +
          (1 / 2 : ℝ) *
            (-(1 / 2 : ℝ) *
              (segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a)) ^ 2 *
            segWidth x a := by rw [hsd]
    _ = (1 / 24 : ℝ) * (segSlopeDot vL vR x xdot φ phidot a) ^ 2 * (segWidth x a) ^ 3 +
          (1 / 2 : ℝ) *
            (-(1 / 2 : ℝ) *
              (segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a)) ^ 2 *
            segWidth x a := by ring

theorem mechKineticEnergy_nonneg {N : ℕ} (vL vR : ℝ) {x : Fin (N + 1) → ℝ}
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (hx : Monotone x) :
    0 ≤ mechKineticEnergy vL vR x xdot φ phidot := by
  rw [mechKineticEnergy_eq_posForm]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  have hw := segWidth_nonneg_of_monotone hx a
  positivity

/-- Mechanized gradient energy `(1 / 2) ∑_{a=0}^{N-1} k_{a+1}^2 Δx_a`. -/
def mechGradientEnergy {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin N, (segSlope vL vR x φ a) ^ 2 * segWidth x a

theorem mechGradientEnergy_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) :
    mechGradientEnergy vL vR x φ =
      (1 / 2 : ℝ) * ∑ a : Fin N, (segSlope vL vR x φ a) ^ 2 * segWidth x a := rfl

@[simp]
theorem mechGradientEnergy_apply {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) :
    mechGradientEnergy vL vR x φ =
      (1 / 2 : ℝ) * ∑ a : Fin N, (segSlope vL vR x φ a) ^ 2 * segWidth x a := rfl

theorem mechGradientEnergy_eq_half_totalMass {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) :
    mechGradientEnergy vL vR x φ = (1 / 2 : ℝ) * totalMass vL vR x φ := rfl

/-- Mechanized potential energy `∑_{a=0}^{N-1} Δx_a potentialSlopeAvg V Vcal φ_a φ_{a+1}`. -/
def mechPotentialEnergy {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) : ℝ :=
  ∑ a : Fin N,
    segWidth x a * potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc)
      (jointPhi N vL vR φ a.succ)

theorem mechPotentialEnergy_def {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) :
    mechPotentialEnergy V Vcal vL vR x φ =
      ∑ a : Fin N,
        segWidth x a * potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc)
          (jointPhi N vL vR φ a.succ) := rfl

@[simp]
theorem mechPotentialEnergy_apply {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) :
    mechPotentialEnergy V Vcal vL vR x φ =
      ∑ a : Fin N,
        segWidth x a * potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc)
          (jointPhi N vL vR φ a.succ) := rfl

/-- Effective mech-Lagrangian `L_M = T_M - U_grad - U_pot`. -/
def mechLagrangian {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) : ℝ :=
  mechKineticEnergy vL vR x xdot φ phidot -
    mechGradientEnergy vL vR x φ -
    mechPotentialEnergy V Vcal vL vR x φ

theorem mechLagrangian_def {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    mechLagrangian V Vcal vL vR x xdot φ phidot =
      mechKineticEnergy vL vR x xdot φ phidot -
        mechGradientEnergy vL vR x φ -
        mechPotentialEnergy V Vcal vL vR x φ := rfl

@[simp]
theorem mechLagrangian_apply {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    mechLagrangian V Vcal vL vR x xdot φ phidot =
      mechKineticEnergy vL vR x xdot φ phidot -
        mechGradientEnergy vL vR x φ -
        mechPotentialEnergy V Vcal vL vR x φ := rfl

/-- Segment canonical momentum `P_a = Δφ_a Ū_a`. -/
def mechSegMomentum {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) : ℝ :=
  segJump vL vR φ a * segAvgVel vL vR x xdot φ phidot a

theorem mechSegMomentum_def {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    mechSegMomentum vL vR x xdot φ phidot a =
      segJump vL vR φ a * segAvgVel vL vR x xdot φ phidot a := rfl

@[simp]
theorem mechSegMomentum_apply {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    mechSegMomentum vL vR x xdot φ phidot a =
      segJump vL vR φ a * segAvgVel vL vR x xdot φ phidot a := rfl

/-- Total discrete canonical momentum `P_M = ∑_{a=0}^{N-1} P_a = ∑_{a=0}^{N-1} Δφ_a Ū_a`. -/
def mechMomentum {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) : ℝ :=
  ∑ a : Fin N, mechSegMomentum vL vR x xdot φ phidot a

theorem mechMomentum_def {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    mechMomentum vL vR x xdot φ phidot =
      ∑ a : Fin N, mechSegMomentum vL vR x xdot φ phidot a := rfl

@[simp]
theorem mechMomentum_apply {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    mechMomentum vL vR x xdot φ phidot =
      ∑ a : Fin N, mechSegMomentum vL vR x xdot φ phidot a := rfl

/-- Total discrete mechanical energy `E_M = T_M + U_grad + U_pot`. -/
def mechEnergy {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) : ℝ :=
  mechKineticEnergy vL vR x xdot φ phidot +
    mechGradientEnergy vL vR x φ +
    mechPotentialEnergy V Vcal vL vR x φ

theorem mechEnergy_def {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    mechEnergy V Vcal vL vR x xdot φ phidot =
      mechKineticEnergy vL vR x xdot φ phidot +
        mechGradientEnergy vL vR x φ +
        mechPotentialEnergy V Vcal vL vR x φ := rfl

@[simp]
theorem mechEnergy_apply {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    mechEnergy V Vcal vL vR x xdot φ phidot =
      mechKineticEnergy vL vR x xdot φ phidot +
        mechGradientEnergy vL vR x φ +
        mechPotentialEnergy V Vcal vL vR x φ := rfl

end DiscreteFunctionals

/-! ### 3. Exact Spatial Integration of Continuum Field Densities over `ℝ` -/

section SpatialIntegration

private lemma integrable_finset_sum_seg {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_seg {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ z, ∑ i ∈ s, f i z) = ∑ i ∈ s, ∫ z, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_seg s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exists_seg_Ico_of_strictMono {N : ℕ} {x : Fin (N + 1) → ℝ}
    {z : ℝ} (hzL : x 0 ≤ z) (hzR : z < x ⟨N, Nat.lt_succ_self N⟩) :
    ∃ a : Fin N, z ∈ Ico (x a.castSucc) (x a.succ) := by
  by_contra hnone
  push Not at hnone
  have hind : ∀ k : ℕ, (hk : k ≤ N) → x ⟨k, Nat.lt_succ_of_le hk⟩ ≤ z := by
    intro k hk
    induction k with
    | zero => exact hzL
    | succ m ih =>
        have hm : m < N := hk
        let a : Fin N := ⟨m, hm⟩
        have hnot : ¬ (x a.castSucc ≤ z ∧ z < x a.succ) := hnone a
        exact not_lt.mp fun hlt ↦ hnot ⟨ih (Nat.le_of_lt hm), hlt⟩
  exact absurd (hind N le_rfl) (not_le.mpr hzR)

private lemma integral_piecewise_segments {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (F : ℝ → ℝ) (g : Fin N → ℝ → ℝ)
    (hg_cont : ∀ a : Fin N, Continuous (g a))
    (hF_lt : ∀ z < x 0, F z = 0)
    (hF_gt : ∀ z > x ⟨N, Nat.lt_succ_self N⟩, F z = 0)
    (hF_seg : ∀ (a : Fin N) (z : ℝ), z ∈ Ioo (x a.castSucc) (x a.succ) → F z = g a z) :
    Integrable F ∧
      (∫ z : ℝ, F z) = ∑ a : Fin N, ∫ z in x a.castSucc..x a.succ, g a z := by
  let term : Fin N → ℝ → ℝ := fun a z ↦ (Ico (x a.castSucc) (x a.succ)).indicator (g a) z
  have hterm_int : ∀ a : Fin N, Integrable (term a) := fun a ↦
    (integrable_indicator_iff measurableSet_Ico).mpr
      ((hg_cont a).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self)
  have hG_int : Integrable (fun z ↦ ∑ a : Fin N, term a z) :=
    integrable_finset_sum_seg Finset.univ term fun a _ ↦ hterm_int a
  have hae : F =ᵐ[volume] fun z ↦ ∑ a : Fin N, term a z := by
    have hnull : volume (Set.range x) = 0 := (Set.finite_range x).countable.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    rcases lt_or_ge z (x 0) with hzL | hzL
    · rw [hF_lt z hzL]
      symm
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hnot : z ∉ Ico (x a.castSucc) (x a.succ) := fun h ↦ by
        have h1 : x 0 ≤ x a.castSucc := hx.monotone (Fin.zero_le a.castSucc)
        exact absurd (hzL.trans_le (h1.trans h.1)) (lt_irrefl z)
      exact indicator_of_notMem hnot (g a)
    · rcases lt_or_ge (x ⟨N, Nat.lt_succ_self N⟩) z with hzR | hzR
      · rw [hF_gt z hzR]
        symm
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hnot : z ∉ Ico (x a.castSucc) (x a.succ) := fun h ↦ by
          have h1 : x a.succ ≤ x ⟨N, Nat.lt_succ_self N⟩ := hx.monotone (Fin.le_last a.succ)
          exact absurd (h.2.trans_le (h1.trans hzR.le)) (lt_irrefl z)
        exact indicator_of_notMem hnot (g a)
      · have hzR' : z < x ⟨N, Nat.lt_succ_self N⟩ :=
          lt_of_le_of_ne hzR (fun h ↦ hz ⟨⟨N, Nat.lt_succ_self N⟩, h.symm⟩)
        obtain ⟨a₀, ha₀⟩ := exists_seg_Ico_of_strictMono hzL hzR'
        have ha₀' : z ∈ Ioo (x a₀.castSucc) (x a₀.succ) :=
          ⟨lt_of_le_of_ne ha₀.1 (fun h ↦ hz ⟨a₀.castSucc, h⟩), ha₀.2⟩
        rw [hF_seg a₀ z ha₀']
        have hsum_eq : (∑ a : Fin N, term a z) =
            ∑ a : Fin N, if a = a₀ then g a z else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rcases lt_trichotomy a a₀ with ha | rfl | ha
          · have hnot : z ∉ Ico (x a.castSucc) (x a.succ) := fun h ↦ by
              have h1 : x a.succ ≤ x a₀.castSucc :=
                hx.monotone (Fin.succ_le_castSucc_iff.mpr ha)
              exact absurd (h.2.trans_le (h1.trans ha₀.1)) (lt_irrefl z)
            simp [term, indicator_of_notMem hnot, ha.ne]
          · simp [term, indicator_of_mem ha₀]
          · have hnot : z ∉ Ico (x a.castSucc) (x a.succ) := fun h ↦ by
              have h1 : x a₀.succ ≤ x a.castSucc :=
                hx.monotone (Fin.succ_le_castSucc_iff.mpr ha)
              exact absurd (ha₀.2.trans_le (h1.trans h.1)) (lt_irrefl z)
            simp [term, indicator_of_notMem hnot, ha.ne']
        rw [hsum_eq]
        simp
  refine ⟨hG_int.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_finset_sum_seg Finset.univ term fun a _ ↦ hterm_int a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le (hx a.castSucc_lt_succ).le]

private lemma integral_kinetic_seg (u v kdot ΦA ΦB Δx : ℝ)
    (hΔx : Δx = v - u) (hsd : kdot * Δx = ΦA - ΦB) :
    (∫ z in u..v, (1 / 2 : ℝ) * (kdot * (z - u) + ΦB) ^ 2) =
      (Δx / 6) * (ΦA ^ 2 + ΦA * ΦB + ΦB ^ 2) := by
  let P : ℝ → ℝ := fun z ↦
    (1 / 2 : ℝ) * ((1 / 3 : ℝ) * kdot ^ 2 * (z - u) ^ 3 +
      kdot * ΦB * (z - u) ^ 2 + ΦB ^ 2 * (z - u))
  have hP : ∀ z ∈ uIcc u v,
      HasDerivAt P ((1 / 2 : ℝ) * (kdot * (z - u) + ΦB) ^ 2) z := fun z _ ↦ by
    have hz1 : HasDerivAt (fun t : ℝ ↦ t - u) 1 z := (hasDerivAt_id' z).sub_const u
    have h1 := (hz1.pow 3).const_mul ((1 / 3 : ℝ) * kdot ^ 2)
    have h2 := (hz1.pow 2).const_mul (kdot * ΦB)
    have h3 := hz1.const_mul (ΦB ^ 2)
    refine (((h1.add h2).add h3).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    ((by fun_prop : Continuous fun z : ℝ ↦
      (1 / 2 : ℝ) * (kdot * (z - u) + ΦB) ^ 2).intervalIntegrable u v)]
  dsimp [P]
  rw [← hΔx]
  calc (1 / 2 : ℝ) * ((1 / 3 : ℝ) * kdot ^ 2 * Δx ^ 3 + kdot * ΦB * Δx ^ 2 + ΦB ^ 2 * Δx) -
        (1 / 2 : ℝ) * ((1 / 3 : ℝ) * kdot ^ 2 * (u - u) ^ 3 +
          kdot * ΦB * (u - u) ^ 2 + ΦB ^ 2 * (u - u))
      = (Δx / 6) * ((kdot * Δx) ^ 2 + 3 * (kdot * Δx) * ΦB + 3 * ΦB ^ 2) := by ring
    _ = (Δx / 6) * ((ΦA - ΦB) ^ 2 + 3 * (ΦA - ΦB) * ΦB + 3 * ΦB ^ 2) := by rw [hsd]
    _ = (Δx / 6) * (ΦA ^ 2 + ΦA * ΦB + ΦB ^ 2) := by ring

private lemma integral_potential_seg (V Vcal : ℝ → ℝ) (hV_cont : Continuous V)
    (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (u v φ₀ φ₁ : ℝ) (huv : u < v) :
    (∫ z in u..v, V (((φ₁ - φ₀) / (v - u)) * (z - u) + φ₀)) =
      (v - u) * potentialSlopeAvg V Vcal φ₀ φ₁ := by
  have huv0 : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
  by_cases hφ : φ₁ = φ₀
  · subst hφ
    simp only [sub_self, zero_div, zero_mul, zero_add, potentialSlopeAvg_self]
    rw [intervalIntegral.integral_const, smul_eq_mul]
  · rw [potentialSlopeAvg_of_ne V Vcal hφ]
    let k : ℝ := (φ₁ - φ₀) / (v - u)
    have hk0 : k ≠ 0 := div_ne_zero (sub_ne_zero.mpr hφ) huv0
    let Fcal : ℝ → ℝ := fun z ↦ Vcal (k * (z - u) + φ₀) / k
    have hFcal : ∀ z ∈ uIcc u v, HasDerivAt Fcal (V (k * (z - u) + φ₀)) z := fun z _ ↦ by
      have harg : HasDerivAt (fun t : ℝ ↦ k * (t - u) + φ₀) k z := by
        simpa using (((hasDerivAt_id' z).sub_const u).const_mul k).add_const φ₀
      have hcomp := (hVcal (k * (z - u) + φ₀)).comp z harg
      refine (hcomp.div_const k).congr_deriv ?_
      field_simp [hk0]
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hFcal
      ((hV_cont.comp (by fun_prop : Continuous fun z : ℝ ↦ k * (z - u) + φ₀)).intervalIntegrable
        u v)
    change (∫ z in u..v, V (k * (z - u) + φ₀)) = _
    rw [hint]
    dsimp [Fcal]
    have hend : k * (v - u) + φ₀ = φ₁ := by
      dsimp [k]
      field_simp [huv0]
      ring
    rw [hend, sub_self, mul_zero, zero_add]
    dsimp [k]
    field_simp [huv0, sub_ne_zero.mpr hφ]

private lemma integral_momentum_seg (u v k kdot ΦA ΦB Δx Δφ : ℝ)
    (hΔx : Δx = v - u) (hsd : kdot * Δx = ΦA - ΦB) (hΔφ : Δφ = k * Δx) :
    (∫ z in u..v, -((kdot * (z - u) + ΦB) * k)) =
      Δφ * (-(1 / 2 : ℝ) * (ΦA + ΦB)) := by
  let P : ℝ → ℝ := fun z ↦
    -((1 / 2 : ℝ) * kdot * (z - u) ^ 2 + ΦB * (z - u)) * k
  have hP : ∀ z ∈ uIcc u v, HasDerivAt P (-((kdot * (z - u) + ΦB) * k)) z := fun z _ ↦ by
    have hz1 : HasDerivAt (fun t : ℝ ↦ t - u) 1 z := (hasDerivAt_id' z).sub_const u
    have h1 := (hz1.pow 2).const_mul ((1 / 2 : ℝ) * kdot)
    have h2 := hz1.const_mul ΦB
    refine ((h1.add h2).neg.mul_const k).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    ((by fun_prop : Continuous fun z : ℝ ↦
      -((kdot * (z - u) + ΦB) * k)).intervalIntegrable u v)]
  dsimp [P]
  rw [← hΔx, hΔφ]
  calc -((1 / 2 : ℝ) * kdot * Δx ^ 2 + ΦB * Δx) * k -
        -((1 / 2 : ℝ) * kdot * (u - u) ^ 2 + ΦB * (u - u)) * k
      = (k * Δx) * (-(1 / 2 : ℝ) * ((kdot * Δx + ΦB) + ΦB)) := by ring
    _ = (k * Δx) * (-(1 / 2 : ℝ) * ((ΦA - ΦB + ΦB) + ΦB)) := by rw [hsd]
    _ = (k * Δx) * (-(1 / 2 : ℝ) * (ΦA + ΦB)) := by ring

/-- **Exact spatial integration of the gradient energy density**:
`(1 / 2) ∫ z : ℝ, (mechFieldDeriv vL vR x φ z)^2 = mechGradientEnergy vL vR x φ`. -/
theorem integral_mechGradientDensity {N : ℕ} (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (φ : Fin (N - 1) → ℝ) :
    Integrable (fun z : ℝ ↦ (1 / 2 : ℝ) * (mechFieldDeriv vL vR x φ z) ^ 2) ∧
      (∫ z : ℝ, (1 / 2 : ℝ) * (mechFieldDeriv vL vR x φ z) ^ 2) =
        mechGradientEnergy vL vR x φ := by
  let g : Fin N → ℝ → ℝ := fun a _ ↦ (1 / 2 : ℝ) * (segSlope vL vR x φ a) ^ 2
  obtain ⟨hint, heq⟩ := integral_piecewise_segments hx
    (fun z : ℝ ↦ (1 / 2 : ℝ) * (mechFieldDeriv vL vR x φ z) ^ 2) g
    (fun a ↦ continuous_const)
    (fun z hz ↦ by simp [mechFieldDeriv_eq_zero_of_lt hx.monotone hz])
    (fun z hz ↦ by simp [mechFieldDeriv_eq_zero_of_gt hx.monotone hz])
    (fun a z hz ↦ by rw [mechFieldDeriv_eq_on_Ioo hx.monotone a hz.1 hz.2])
  refine ⟨hint, heq.trans ?_⟩
  rw [mechGradientEnergy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp [g]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hw : x a.succ - x a.castSucc = segWidth x a := (segWidth_def x a).symm
  rw [hw]
  ring

/-- **Exact spatial integration of the kinetic energy density**:
`(1 / 2) ∫ z : ℝ, (mechFieldTimeDeriv vL vR x xdot φ phidot z)^2 =
mechKineticEnergy vL vR x xdot φ phidot`. -/
theorem integral_mechKineticDensity {N : ℕ} (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    Integrable (fun z : ℝ ↦ (1 / 2 : ℝ) * (mechFieldTimeDeriv vL vR x xdot φ phidot z) ^ 2) ∧
      (∫ z : ℝ, (1 / 2 : ℝ) * (mechFieldTimeDeriv vL vR x xdot φ phidot z) ^ 2) =
        mechKineticEnergy vL vR x xdot φ phidot := by
  let g : Fin N → ℝ → ℝ := fun a z ↦
    (1 / 2 : ℝ) * (segSlopeDot vL vR x xdot φ phidot a * (z - x a.castSucc) +
      segVelTraceB vL vR x xdot φ phidot a) ^ 2
  obtain ⟨hint, heq⟩ := integral_piecewise_segments hx
    (fun z : ℝ ↦ (1 / 2 : ℝ) * (mechFieldTimeDeriv vL vR x xdot φ phidot z) ^ 2) g
    (fun a ↦ by dsimp [g]; fun_prop)
    (fun z hz ↦ by rw [mechFieldTimeDeriv_eq_zero_of_lt hx.monotone hz]; ring)
    (fun z hz ↦ by rw [mechFieldTimeDeriv_eq_zero_of_gt hx.monotone hz]; ring)
    (fun a z hz ↦ by rw [mechFieldTimeDeriv_eq_on_Ioo hx.monotone a hz.1 hz.2])
  refine ⟨hint, heq.trans ?_⟩
  rw [mechKineticEnergy_eq_traceForm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hw0 : segWidth x a ≠ 0 := (segWidth_pos_of_strictMono hx a).ne'
  exact integral_kinetic_seg (x a.castSucc) (x a.succ)
    (segSlopeDot vL vR x xdot φ phidot a)
    (segVelTraceA vL vR x xdot φ phidot a)
    (segVelTraceB vL vR x xdot φ phidot a)
    (segWidth x a) (segWidth_def x a)
    (segSlopeDot_mul_segWidth vL vR xdot φ phidot hw0)

/-- **Exact spatial integration of the potential energy density**:
when `V` is continuous with primitive `Vcal` (`HasDerivAt Vcal (V y) y` on `ℝ`) and vanishes at
the asymptotic vacua (`V vL = 0` and `V vR = 0`),
`∫ z : ℝ, V (mechField vL vR x φ z) = mechPotentialEnergy V Vcal vL vR x φ`. -/
theorem integral_mechPotentialDensity {N : ℕ} (hN : 1 ≤ N) {V Vcal : ℝ → ℝ}
    (hV_cont : Continuous V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y)
    {vL vR : ℝ} (hvL : V vL = 0) (hvR : V vR = 0)
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (φ : Fin (N - 1) → ℝ) :
    Integrable (fun z : ℝ ↦ V (mechField vL vR x φ z)) ∧
      (∫ z : ℝ, V (mechField vL vR x φ z)) = mechPotentialEnergy V Vcal vL vR x φ := by
  let g : Fin N → ℝ → ℝ := fun a z ↦
    V (segSlope vL vR x φ a * (z - x a.castSucc) + jointPhi N vL vR φ a.castSucc)
  obtain ⟨hint, heq⟩ := integral_piecewise_segments hx
    (fun z : ℝ ↦ V (mechField vL vR x φ z)) g
    (fun a ↦ hV_cont.comp (by fun_prop))
    (fun z hz ↦ by
      rw [mechField_eq_left_of_le_of_strictMono hN vL vR x φ hx hz.le, hvL])
    (fun z hz ↦ by
      rw [mechField_eq_right_of_le_of_strictMono hN vL vR x φ hx hz.le, hvR])
    (fun a z hz ↦ by
      rw [mechField_eq_on_segment_of_strictMono hN vL vR x φ hx a hz.1.le hz.2.le])
  refine ⟨hint, heq.trans ?_⟩
  rw [mechPotentialEnergy_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hseg := integral_potential_seg V Vcal hV_cont hVcal (x a.castSucc) (x a.succ)
    (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ) (hx a.castSucc_lt_succ)
  rw [← segWidth_def x a, ← segJump_def vL vR φ a, ← segSlope_def vL vR x φ a] at hseg
  exact hseg

/-- **Exact spatial integration of the canonical momentum density**:
`∫ z : ℝ, scalarMomentumDensity (mechFieldTimeDeriv vL vR x xdot φ phidot z)
(mechFieldDeriv vL vR x φ z) = mechMomentum vL vR x xdot φ phidot`. -/
theorem integral_mechMomentumDensity {N : ℕ} (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    Integrable (fun z : ℝ ↦
        scalarMomentumDensity (mechFieldTimeDeriv vL vR x xdot φ phidot z)
          (mechFieldDeriv vL vR x φ z)) ∧
      (∫ z : ℝ,
        scalarMomentumDensity (mechFieldTimeDeriv vL vR x xdot φ phidot z)
          (mechFieldDeriv vL vR x φ z)) = mechMomentum vL vR x xdot φ phidot := by
  let g : Fin N → ℝ → ℝ := fun a z ↦
    -((segSlopeDot vL vR x xdot φ phidot a * (z - x a.castSucc) +
        segVelTraceB vL vR x xdot φ phidot a) * segSlope vL vR x φ a)
  obtain ⟨hint, heq⟩ := integral_piecewise_segments hx
    (fun z : ℝ ↦ scalarMomentumDensity (mechFieldTimeDeriv vL vR x xdot φ phidot z)
      (mechFieldDeriv vL vR x φ z)) g
    (fun a ↦ by dsimp [g]; fun_prop)
    (fun z hz ↦ by
      rw [scalarMomentumDensity_def, mechFieldTimeDeriv_eq_zero_of_lt hx.monotone hz,
        mechFieldDeriv_eq_zero_of_lt hx.monotone hz]
      ring)
    (fun z hz ↦ by
      rw [scalarMomentumDensity_def, mechFieldTimeDeriv_eq_zero_of_gt hx.monotone hz,
        mechFieldDeriv_eq_zero_of_gt hx.monotone hz]
      ring)
    (fun a z hz ↦ by
      rw [scalarMomentumDensity_def, mechFieldTimeDeriv_eq_on_Ioo hx.monotone a hz.1 hz.2,
        mechFieldDeriv_eq_on_Ioo hx.monotone a hz.1 hz.2])
  refine ⟨hint, heq.trans ?_⟩
  rw [mechMomentum_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hw0 : segWidth x a ≠ 0 := (segWidth_pos_of_strictMono hx a).ne'
  rw [mechSegMomentum_def, segAvgVel_def]
  exact integral_momentum_seg (x a.castSucc) (x a.succ) (segSlope vL vR x φ a)
    (segSlopeDot vL vR x xdot φ phidot a) (segVelTraceA vL vR x xdot φ phidot a)
    (segVelTraceB vL vR x xdot φ phidot a) (segWidth x a) (segJump vL vR φ a)
    (segWidth_def x a)
    (segSlopeDot_mul_segWidth vL vR xdot φ phidot hw0)
    (segSlope_mul_segWidth fun h ↦ absurd h hw0).symm

/-- **Exact spatial integration of the continuum scalar Lagrangian density**:
`∫ z : ℝ, scalarLagrangianDensity V (mechField vL vR x φ z)
(mechFieldTimeDeriv vL vR x xdot φ phidot z) (mechFieldDeriv vL vR x φ z) =
mechLagrangian V Vcal vL vR x xdot φ phidot`. -/
theorem integral_mechLagrangianDensity {N : ℕ} (hN : 1 ≤ N) {V Vcal : ℝ → ℝ}
    (hV_cont : Continuous V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y)
    {vL vR : ℝ} (hvL : V vL = 0) (hvR : V vR = 0)
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    Integrable (fun z : ℝ ↦
        scalarLagrangianDensity V (mechField vL vR x φ z)
          (mechFieldTimeDeriv vL vR x xdot φ phidot z) (mechFieldDeriv vL vR x φ z)) ∧
      (∫ z : ℝ,
        scalarLagrangianDensity V (mechField vL vR x φ z)
          (mechFieldTimeDeriv vL vR x xdot φ phidot z) (mechFieldDeriv vL vR x φ z)) =
        mechLagrangian V Vcal vL vR x xdot φ phidot := by
  obtain ⟨hk_int, hk_eq⟩ := integral_mechKineticDensity vL vR hx xdot φ phidot
  obtain ⟨hg_int, hg_eq⟩ := integral_mechGradientDensity vL vR hx φ
  obtain ⟨hp_int, hp_eq⟩ := integral_mechPotentialDensity hN hV_cont hVcal hvL hvR hx φ
  let fK : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * (mechFieldTimeDeriv vL vR x xdot φ phidot z) ^ 2
  let fG : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * (mechFieldDeriv vL vR x φ z) ^ 2
  let fP : ℝ → ℝ := fun z ↦ V (mechField vL vR x φ z)
  have hk' : Integrable fK := hk_int
  have hg' : Integrable fG := hg_int
  have hp' : Integrable fP := hp_int
  have hfun : (fun z : ℝ ↦
      scalarLagrangianDensity V (mechField vL vR x φ z)
        (mechFieldTimeDeriv vL vR x xdot φ phidot z) (mechFieldDeriv vL vR x φ z)) =
      (fK - fG) - fP := by
    ext z
    exact scalarLagrangianDensity_def _ _ _ _
  rw [hfun]
  refine ⟨(hk'.sub hg').sub hp', ?_⟩
  have h1 : (∫ z : ℝ, ((fK - fG) - fP) z) = (∫ z : ℝ, (fK - fG) z) - ∫ z : ℝ, fP z :=
    integral_sub (hk'.sub hg') hp'
  have h2 : (∫ z : ℝ, (fK - fG) z) = (∫ z : ℝ, fK z) - ∫ z : ℝ, fG z :=
    integral_sub hk' hg'
  rw [h1, h2]
  change (∫ z : ℝ, (1 / 2 : ℝ) * (mechFieldTimeDeriv vL vR x xdot φ phidot z) ^ 2) -
      (∫ z : ℝ, (1 / 2 : ℝ) * (mechFieldDeriv vL vR x φ z) ^ 2) -
      (∫ z : ℝ, V (mechField vL vR x φ z)) =
    mechLagrangian V Vcal vL vR x xdot φ phidot
  rw [hk_eq, hg_eq, hp_eq, mechLagrangian_def]

/-- **Exact spatial integration of the continuum scalar energy density**:
`∫ z : ℝ, scalarEnergyDensity V (mechField vL vR x φ z)
(mechFieldTimeDeriv vL vR x xdot φ phidot z) (mechFieldDeriv vL vR x φ z) =
mechEnergy V Vcal vL vR x xdot φ phidot`. -/
theorem integral_mechEnergyDensity {N : ℕ} (hN : 1 ≤ N) {V Vcal : ℝ → ℝ}
    (hV_cont : Continuous V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y)
    {vL vR : ℝ} (hvL : V vL = 0) (hvR : V vR = 0)
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    Integrable (fun z : ℝ ↦
        scalarEnergyDensity V (mechField vL vR x φ z)
          (mechFieldTimeDeriv vL vR x xdot φ phidot z) (mechFieldDeriv vL vR x φ z)) ∧
      (∫ z : ℝ,
        scalarEnergyDensity V (mechField vL vR x φ z)
          (mechFieldTimeDeriv vL vR x xdot φ phidot z) (mechFieldDeriv vL vR x φ z)) =
        mechEnergy V Vcal vL vR x xdot φ phidot := by
  obtain ⟨hk_int, hk_eq⟩ := integral_mechKineticDensity vL vR hx xdot φ phidot
  obtain ⟨hg_int, hg_eq⟩ := integral_mechGradientDensity vL vR hx φ
  obtain ⟨hp_int, hp_eq⟩ := integral_mechPotentialDensity hN hV_cont hVcal hvL hvR hx φ
  let fK : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * (mechFieldTimeDeriv vL vR x xdot φ phidot z) ^ 2
  let fG : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * (mechFieldDeriv vL vR x φ z) ^ 2
  let fP : ℝ → ℝ := fun z ↦ V (mechField vL vR x φ z)
  have hk' : Integrable fK := hk_int
  have hg' : Integrable fG := hg_int
  have hp' : Integrable fP := hp_int
  have hfun : (fun z : ℝ ↦
      scalarEnergyDensity V (mechField vL vR x φ z)
        (mechFieldTimeDeriv vL vR x xdot φ phidot z) (mechFieldDeriv vL vR x φ z)) =
      (fK + fG) + fP := by
    ext z
    exact scalarEnergyDensity_def _ _ _ _
  rw [hfun]
  refine ⟨(hk'.add hg').add hp', ?_⟩
  have h1 : (∫ z : ℝ, ((fK + fG) + fP) z) = (∫ z : ℝ, (fK + fG) z) + ∫ z : ℝ, fP z :=
    integral_add (hk'.add hg') hp'
  have h2 : (∫ z : ℝ, (fK + fG) z) = (∫ z : ℝ, fK z) + ∫ z : ℝ, fG z :=
    integral_add hk' hg'
  rw [h1, h2]
  change (∫ z : ℝ, (1 / 2 : ℝ) * (mechFieldTimeDeriv vL vR x xdot φ phidot z) ^ 2) +
      (∫ z : ℝ, (1 / 2 : ℝ) * (mechFieldDeriv vL vR x φ z) ^ 2) +
      (∫ z : ℝ, V (mechField vL vR x φ z)) =
    mechEnergy V Vcal vL vR x xdot φ phidot
  rw [hk_eq, hg_eq, hp_eq, mechEnergy_def]

end SpatialIntegration

end
end Papers.arxiv_2202_05675
