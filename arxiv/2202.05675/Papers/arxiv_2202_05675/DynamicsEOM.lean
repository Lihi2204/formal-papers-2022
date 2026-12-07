module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Blaschke, Ondřej Nicolas Karpíšek,
   "Mechanization of scalar field theory in 1+1 dimensions", arXiv:2202.05675 (v2),
   https://arxiv.org/abs/2202.05675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05675.Dynamics
public import Papers.arxiv_2202_05675.DynamicsEnergy
public import Papers.arxiv_2202_05675.MechField
public import Papers.arxiv_2202_05675.ModuliMetric

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Coordinate Equations of Motion and Regularity Limits

This module formalizes the explicit finite-difference Euler–Lagrange equations for the joint
coordinates `(x_i, φ_b)`, the topologically trivial low-frequency regularity of the Fourier
coefficient `Y(ξ)`, and the parabolic flat-collapse regularity of the moduli-space metric from
Sections II.B, II.D, and II.E of Filip Blaschke and Ondřej Nicolas Karpíšek,
*Mechanization of scalar field theory in 1+1 dimensions* (`arXiv:2202.05675v2`), proved under
standard Lean axioms:

* **Repaired coordinate Euler–Lagrange equation for `x_i`**: defines the segment momentum flux
  `segEomXFlux` and segment source `segEomXSource`, quantifies the exact discrepancy between
  `segEomXFlux` and the paper's displayed `(1 / 6) (Δx_a)^2 k̇_{a+1}^2` term, links
  `mechJointMomentumX` and `mechJointForceX` to discrete jumps across interior joints
  `interiorJointIdx b` as well as boundary joints `0` and `⟨N, _⟩`, and establishes
  `mechEulerLagrangeX_iff_explicit`.
* **Exact coordinate Euler–Lagrange equation for `φ_b`**: defines `segEomPhiFlux` and
  `segEomPhiSource`, proves integration-by-parts identities for `potentialSlopeAvg` partial
  derivatives, links `mechJointMomentumPhi` and `mechJointForcePhi` to segment jumps on non-flat
  configurations, and establishes `mechEulerLagrangePhi_iff_explicit` and
  `mechEulerLagrange_iff_explicit`.
* **Topologically trivial Fourier regularity (`vL = vR`)**: proves vanishing of the `1 / ξ`
  topological pole when `vL = vR = v`, `O(|ξ|)` convergence of `mechFourierCoeff v v x φ ξ` to
  `(1 / 2) slopeJumpMoment v v x φ 2` as `ξ → 0` (`ξ ≠ 0`), and `‖mechFourierCoeff v v x φ ξ‖ ≤
  C * |ξ|` with `Tendsto ... (nhds 0)` when the second slope-jump moment vanishes.
* **Moduli-space metric parabolic collapse regularity**: proves that when segment `a₀` collapses
  via `Δx_{a₀} → 0` and `Δφ_{a₀} → 0` with `(Δφ_{a₀})^2 / Δx_{a₀} → c` (in particular when
  `(Δφ_{a₀})^2 / Δx_{a₀} = c` is held fixed), every entry of `moduliMetricMatrix` converges to an
  explicit finite limit `moduliMetricCollapseLimit`, witnessed on an explicit `N = 2` path.

## Source correspondence

* `master2.tex` (`arXiv:2202.05675v2`):
  * Section II.B: topologically trivial `vL = vR` regularity near `ξ = 0`.
  * Section II.D (, , lines 382–391): explicit coordinate
    equations of motion and telescoping momentum conservation.
  * Section II.E (line 418 footnote): regularity of `g^{XX}` under `Δx_a → 0, Δφ_a → 0` with
    `(Δφ_a)^2 / Δx_a` fixed.

## Formalization Notes

* In `master2.tex` (`arXiv:2202.05675v2`), Eq. (`eq:eomNx`) writes
  `(1 / 6) (Δx_a)^2 k̇_{a+1}^2 - (1 / 2) Δφ_a Φ_{a+1,a}` inside the time derivative. Varying the
  kinetic term `(1 / 6) k̇_{a+1}^2 (Δx_a)^3` with respect to `ẋ_a` (using
  `∂k̇_{a+1} / ∂ẋ_a = k_{a+1} / Δx_a`) actually yields
  `(1 / 3) (Δx_a)^2 k_{a+1} k̇_{a+1} - (1 / 2) Δφ_a Φ_{a+1,a}` (`segEomXFlux`), differing by
  `(1 / 3) (Δx_a)^2 k_{a+1} k̇_{a+1} - (1 / 6) (Δx_a)^2 k̇_{a+1}^2` (`segEomXFlux_sub_paperFlux`).
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

noncomputable section

open Filter Matrix Set Topology

/-! ### 1. Repaired Coordinate Euler–Lagrange Equation for `x_i` -/

section CoordinateEomX

/-- Repaired segment momentum-flux term for the `x_i` Euler–Lagrange equation:
`(1 / 3) (Δx_a)^2 k_{a+1} k̇_{a+1} - (1 / 2) Δφ_a Φ_{a+1,a}`. -/
def segEomXFlux {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) : ℝ :=
  (1 / 3 : ℝ) * (segWidth x a) ^ 2 * segSlope vL vR x φ a *
      segSlopeDot vL vR x xdot φ phidot a -
    (1 / 2 : ℝ) * segJump vL vR φ a * segVelTraceA vL vR x xdot φ phidot a

theorem segEomXFlux_def {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segEomXFlux vL vR x xdot φ phidot a =
      (1 / 3 : ℝ) * (segWidth x a) ^ 2 * segSlope vL vR x φ a *
          segSlopeDot vL vR x xdot φ phidot a -
        (1 / 2 : ℝ) * segJump vL vR φ a * segVelTraceA vL vR x xdot φ phidot a := rfl

@[simp]
theorem segEomXFlux_apply {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segEomXFlux vL vR x xdot φ phidot a =
      (1 / 3 : ℝ) * (segWidth x a) ^ 2 * segSlope vL vR x φ a *
          segSlopeDot vL vR x xdot φ phidot a -
        (1 / 2 : ℝ) * segJump vL vR φ a * segVelTraceA vL vR x xdot φ phidot a := rfl

/-- Equivalent decomposition of `segEomXFlux` in terms of average segment velocity `segAvgVel`:
`(1 / 12) (Δx_a)^2 k_{a+1} k̇_{a+1} + (1 / 2) Δφ_a Ū_a`. -/
theorem segEomXFlux_eq_avgVel {N : ℕ} (vL vR : ℝ) {x : Fin (N + 1) → ℝ}
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) {a : Fin N}
    (hw : segWidth x a ≠ 0) :
    segEomXFlux vL vR x xdot φ phidot a =
      (1 / 12 : ℝ) * (segWidth x a) ^ 2 * segSlope vL vR x φ a *
          segSlopeDot vL vR x xdot φ phidot a +
        (1 / 2 : ℝ) * segJump vL vR φ a * segAvgVel vL vR x xdot φ phidot a := by
  rw [segEomXFlux_def, segAvgVel_def, segSlopeDot_def, ← segVelTraceA_sub_segVelTraceB,
    segSlope_def]
  field_simp [hw]
  ring

/-- Exact algebraic difference between the true momentum flux `segEomXFlux` and the expression
with `(1 / 6) (Δx_a)^2 k̇_{a+1}^2`. -/
theorem segEomXFlux_sub_paperFlux {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segEomXFlux vL vR x xdot φ phidot a -
        ((1 / 6 : ℝ) * (segWidth x a) ^ 2 * (segSlopeDot vL vR x xdot φ phidot a) ^ 2 -
          (1 / 2 : ℝ) * segJump vL vR φ a * segVelTraceA vL vR x xdot φ phidot a) =
      (1 / 3 : ℝ) * (segWidth x a) ^ 2 * segSlope vL vR x φ a *
          segSlopeDot vL vR x xdot φ phidot a -
        (1 / 6 : ℝ) * (segWidth x a) ^ 2 * (segSlopeDot vL vR x xdot φ phidot a) ^ 2 := by
  rw [segEomXFlux_def]
  ring

/-- Segment force-potential term for the `x_i` Euler–Lagrange equation (`∂L_{M,a} / ∂Δx_a`),
written with division-free quadratic forms and regularized `potentialSlopeAvg`. -/
def segEomXSource {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) : ℝ :=
  (1 / 6 : ℝ) *
      (jointPhiDot N phidot a.succ ^ 2 +
        jointPhiDot N phidot a.succ * jointPhiDot N phidot a.castSucc +
        jointPhiDot N phidot a.castSucc ^ 2) -
    (1 / 6 : ℝ) * (segSlope vL vR x φ a) ^ 2 *
      (xdot a.succ ^ 2 + xdot a.succ * xdot a.castSucc + xdot a.castSucc ^ 2 - 3) -
    potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)

theorem segEomXSource_def {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segEomXSource V Vcal vL vR x xdot φ phidot a =
      (1 / 6 : ℝ) *
          (jointPhiDot N phidot a.succ ^ 2 +
            jointPhiDot N phidot a.succ * jointPhiDot N phidot a.castSucc +
            jointPhiDot N phidot a.castSucc ^ 2) -
        (1 / 6 : ℝ) * (segSlope vL vR x φ a) ^ 2 *
          (xdot a.succ ^ 2 + xdot a.succ * xdot a.castSucc + xdot a.castSucc ^ 2 - 3) -
        potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc)
          (jointPhi N vL vR φ a.succ) := rfl

@[simp]
theorem segEomXSource_apply {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segEomXSource V Vcal vL vR x xdot φ phidot a =
      (1 / 6 : ℝ) *
          (jointPhiDot N phidot a.succ ^ 2 +
            jointPhiDot N phidot a.succ * jointPhiDot N phidot a.castSucc +
            jointPhiDot N phidot a.castSucc ^ 2) -
        (1 / 6 : ℝ) * (segSlope vL vR x φ a) ^ 2 *
          (xdot a.succ ^ 2 + xdot a.succ * xdot a.castSucc + xdot a.castSucc ^ 2 - 3) -
        potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc)
          (jointPhi N vL vR φ a.succ) := rfl

/-- When `Δφ̇_a ≠ 0`, `Δẋ_a ≠ 0`, and `Δφ_a ≠ 0`, `segEomXSource` rewrites in cubic difference
quotient form `(φ̇_{a+1}^3 - φ̇_a^3) / Δφ̇_a` and `(ẋ_{a+1}^3 - ẋ_a^3) / Δẋ_a`. -/
theorem segEomXSource_eq_cubicDiffQuot {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (a : Fin N)
    (hφdot : segJumpDot N phidot a ≠ 0) (hxdot : segWidthDot xdot a ≠ 0)
    (hφ : segJump vL vR φ a ≠ 0) :
    segEomXSource V Vcal vL vR x xdot φ phidot a =
      (1 / 6 : ℝ) *
          ((jointPhiDot N phidot a.succ ^ 3 - jointPhiDot N phidot a.castSucc ^ 3) /
            segJumpDot N phidot a) -
        (1 / 6 : ℝ) * (segSlope vL vR x φ a) ^ 2 *
          ((xdot a.succ ^ 3 - xdot a.castSucc ^ 3) / segWidthDot xdot a - 3) -
        (Vcal (jointPhi N vL vR φ a.succ) - Vcal (jointPhi N vL vR φ a.castSucc)) /
          segJump vL vR φ a := by
  have hφ_ne : jointPhi N vL vR φ a.succ ≠ jointPhi N vL vR φ a.castSucc :=
    sub_ne_zero.mp (by rwa [← segJump_def])
  rw [segEomXSource_def, potentialSlopeAvg_of_ne V Vcal hφ_ne, ← segJump_def]
  rw [segJumpDot_def] at hφdot ⊢
  rw [segWidthDot_def] at hxdot ⊢
  field_simp [hφdot, hxdot]
  ring

/-- Exact equality between `segLagDerivW` and `segEomXSource` when `segWidth x a ≠ 0`. -/
theorem segLagDerivW_eq_segEomXSource {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) {a : Fin N}
    (hw : segWidth x a ≠ 0) :
    segLagDerivW V Vcal (xdot a.succ) (xdot a.castSucc)
        (jointPhiDot N phidot a.succ) (jointPhiDot N phidot a.castSucc)
        (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ) (segWidth x a) =
      segEomXSource V Vcal vL vR x xdot φ phidot a := by
  rw [segLagDerivW_def, segEomXSource_def, segSlope_def, segJump_def]
  dsimp only
  field_simp [hw]
  ring

private lemma sum_joint_zero {N : ℕ} (hN : 1 ≤ N) (f g : Fin N → ℝ) :
    (∑ a : Fin N, ((if a.succ = 0 then (1 : ℝ) else 0) * f a +
        (if a.castSucc = 0 then (1 : ℝ) else 0) * g a)) = g ⟨0, hN⟩ := by
  have hterm : ∀ a : Fin N,
      (if a.succ = 0 then (1 : ℝ) else 0) * f a +
        (if a.castSucc = 0 then (1 : ℝ) else 0) * g a =
      if a = ⟨0, hN⟩ then g a else 0 := fun a ↦ by
    have hs : a.succ ≠ 0 := Fin.succ_ne_zero a
    have hc : (a.castSucc = 0) ↔ (a = ⟨0, hN⟩) := by
      rw [Fin.ext_iff, Fin.ext_iff, Fin.val_castSucc]
      rfl
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, zero_mul, zero_add]
    simp only [hc]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

private lemma sum_joint_interior {N : ℕ} (b : Fin (N - 1)) (f g : Fin N → ℝ) :
    (∑ a : Fin N,
        ((if a.succ = interiorJointIdx b then (1 : ℝ) else 0) * f a +
          (if a.castSucc = interiorJointIdx b then (1 : ℝ) else 0) * g a)) =
      f ⟨b.1, by omega⟩ + g ⟨b.1 + 1, by omega⟩ := by
  have hs_iff : ∀ a : Fin N, a.succ = interiorJointIdx b ↔ a = ⟨b.1, by omega⟩ := fun a ↦ by
    rw [Fin.ext_iff, Fin.ext_iff, interiorJointIdx_val, Fin.val_succ]
    dsimp only
    omega
  have hc_iff : ∀ a : Fin N, a.castSucc = interiorJointIdx b ↔ a = ⟨b.1 + 1, by omega⟩ :=
    fun a ↦ by rw [Fin.ext_iff, Fin.ext_iff, interiorJointIdx_val, Fin.val_castSucc]
  have hsplit : ∀ a : Fin N,
      (if a.succ = interiorJointIdx b then (1 : ℝ) else 0) * f a +
        (if a.castSucc = interiorJointIdx b then (1 : ℝ) else 0) * g a =
      (if a = ⟨b.1, by omega⟩ then f a else 0) +
        (if a = ⟨b.1 + 1, by omega⟩ then g a else 0) := fun a ↦ by
    simp only [hs_iff a, hc_iff a]
    split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

private lemma sum_joint_last {N : ℕ} (hN : 1 ≤ N) (f g : Fin N → ℝ) :
    (∑ a : Fin N,
        ((if a.succ = ⟨N, Nat.lt_succ_self N⟩ then (1 : ℝ) else 0) * f a +
          (if a.castSucc = ⟨N, Nat.lt_succ_self N⟩ then (1 : ℝ) else 0) * g a)) =
      f ⟨N - 1, by omega⟩ := by
  have hterm : ∀ a : Fin N,
      (if a.succ = ⟨N, Nat.lt_succ_self N⟩ then (1 : ℝ) else 0) * f a +
        (if a.castSucc = ⟨N, Nat.lt_succ_self N⟩ then (1 : ℝ) else 0) * g a =
      if a = ⟨N - 1, by omega⟩ then f a else 0 := fun a ↦ by
    have hc : a.castSucc ≠ ⟨N, Nat.lt_succ_self N⟩ := fun h ↦
      a.isLt.ne (congrArg Fin.val h)
    have hs : (a.succ = ⟨N, Nat.lt_succ_self N⟩) ↔ (a = ⟨N - 1, by omega⟩) := by
      rw [Fin.ext_iff, Fin.ext_iff, Fin.val_succ]
      dsimp only
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, zero_mul, add_zero]
    simp only [hs]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

private lemma mechJointMomentumX_eq_flux_sum {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    mechJointMomentumX V Vcal vL vR x xdot φ phidot i =
      ∑ a : Fin N,
        ((if a.succ = i then (1 : ℝ) else 0) *
            (mechSegMomentum vL vR x xdot φ phidot a - segEomXFlux vL vR x xdot φ phidot a) +
          (if a.castSucc = i then (1 : ℝ) else 0) * segEomXFlux vL vR x xdot φ phidot a) := by
  rw [mechJointMomentumX_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hw := hx a
  rw [mechSegMomentum_def, segAvgVel_def, segEomXFlux_def, segSlopeDot_def,
    ← segVelTraceA_sub_segVelTraceB, segSlope_def]
  field_simp [hw]
  ring

private lemma mechJointForceX_eq_source_sum {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    mechJointForceX V Vcal vL vR x xdot φ phidot i =
      ∑ a : Fin N,
        ((if a.succ = i then (1 : ℝ) else 0) * segEomXSource V Vcal vL vR x xdot φ phidot a +
          (if a.castSucc = i then (1 : ℝ) else 0) *
            (-segEomXSource V Vcal vL vR x xdot φ phidot a)) := by
  rw [mechJointForceX_eq_derivW V Vcal vL vR hx]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [segLagDerivW_eq_segEomXSource V Vcal vL vR xdot φ phidot (hx a)]
  ring

/-- Canonical momentum `∂L_M / ∂ẋ_0` at the left boundary joint `i = 0` equals `segEomXFlux` on
segment `0`. -/
theorem mechJointMomentumX_zero {N : ℕ} (hN : 1 ≤ N) (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) :
    mechJointMomentumX V Vcal vL vR x xdot φ phidot 0 =
      segEomXFlux vL vR x xdot φ phidot ⟨0, hN⟩ := by
  rw [mechJointMomentumX_eq_flux_sum V Vcal vL vR hx]
  exact sum_joint_zero hN _ _

/-- Canonical momentum `∂L_M / ∂ẋ_{b+1}` at interior joint `interiorJointIdx b` equals
`Δ[segEomXFlux]_b + P_b`. -/
theorem mechJointMomentumX_interior {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mechJointMomentumX V Vcal vL vR x xdot φ phidot (interiorJointIdx b) =
      (segEomXFlux vL vR x xdot φ phidot ⟨b.1 + 1, by omega⟩ -
          segEomXFlux vL vR x xdot φ phidot ⟨b.1, by omega⟩) +
        mechSegMomentum vL vR x xdot φ phidot ⟨b.1, by omega⟩ := by
  rw [mechJointMomentumX_eq_flux_sum V Vcal vL vR hx, sum_joint_interior b]
  ring

/-- Canonical momentum `∂L_M / ∂ẋ_N` at the right boundary joint `i = ⟨N, _⟩` equals
`-segEomXFlux_{N-1} + P_{N-1}`. -/
theorem mechJointMomentumX_last {N : ℕ} (hN : 1 ≤ N) (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) :
    mechJointMomentumX V Vcal vL vR x xdot φ phidot ⟨N, Nat.lt_succ_self N⟩ =
      -segEomXFlux vL vR x xdot φ phidot ⟨N - 1, by omega⟩ +
        mechSegMomentum vL vR x xdot φ phidot ⟨N - 1, by omega⟩ := by
  rw [mechJointMomentumX_eq_flux_sum V Vcal vL vR hx, sum_joint_last hN]
  ring

/-- Generalized coordinate force `∂L_M / ∂x_0` at the left boundary joint `i = 0`. -/
theorem mechJointForceX_zero {N : ℕ} (hN : 1 ≤ N) (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) :
    mechJointForceX V Vcal vL vR x xdot φ phidot 0 =
      -segEomXSource V Vcal vL vR x xdot φ phidot ⟨0, hN⟩ := by
  rw [mechJointForceX_eq_source_sum V Vcal vL vR hx]
  exact sum_joint_zero hN _ _

/-- Generalized coordinate force `∂L_M / ∂x_{b+1}` at interior joint `interiorJointIdx b` equals
`-Δ[segEomXSource]_b`. -/
theorem mechJointForceX_interior {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mechJointForceX V Vcal vL vR x xdot φ phidot (interiorJointIdx b) =
      -(segEomXSource V Vcal vL vR x xdot φ phidot ⟨b.1 + 1, by omega⟩ -
          segEomXSource V Vcal vL vR x xdot φ phidot ⟨b.1, by omega⟩) := by
  rw [mechJointForceX_eq_source_sum V Vcal vL vR hx, sum_joint_interior b]
  ring

/-- Generalized coordinate force `∂L_M / ∂x_N` at the right boundary joint `i = ⟨N, _⟩`. -/
theorem mechJointForceX_last {N : ℕ} (hN : 1 ≤ N) (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) :
    mechJointForceX V Vcal vL vR x xdot φ phidot ⟨N, Nat.lt_succ_self N⟩ =
      segEomXSource V Vcal vL vR x xdot φ phidot ⟨N - 1, by omega⟩ := by
  rw [mechJointForceX_eq_source_sum V Vcal vL vR hx]
  exact sum_joint_last hN _ _

/-- **Equivalence between the variational `x_i` Euler–Lagrange equations and the explicit
repaired finite-difference system** across `i = 0`, interior `interiorJointIdx b`, and
`i = ⟨N, _⟩`. -/
theorem mechEulerLagrangeX_iff_explicit {N : ℕ} (hN : 1 ≤ N) (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : ℝ → Fin (N + 1) → ℝ} (hx : ∀ (t : ℝ) (a : Fin N), segWidth (x t) a ≠ 0)
    (φ : ℝ → Fin (N - 1) → ℝ) :
    let xdot : ℝ → Fin (N + 1) → ℝ := fun s j ↦ deriv (fun τ ↦ x τ j) s
    let phidot : ℝ → Fin (N - 1) → ℝ := fun s c ↦ deriv (fun τ ↦ φ τ c) s
    (∀ (t : ℝ) (i : Fin (N + 1)),
      HasDerivAt
        (fun s ↦ mechJointMomentumX V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) i)
        (mechJointForceX V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) i) t) ↔
    ((∀ t : ℝ,
        HasDerivAt
          (fun s ↦ segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨0, hN⟩)
          (-segEomXSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨0, hN⟩) t) ∧
      (∀ (t : ℝ) (b : Fin (N - 1)),
        HasDerivAt
          (fun s ↦
            (segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1 + 1, by omega⟩ -
                segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩) +
              mechSegMomentum vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩)
          (-(segEomXSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨b.1 + 1, by omega⟩ -
              segEomXSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨b.1, by omega⟩)) t) ∧
      (∀ t : ℝ,
        HasDerivAt
          (fun s ↦
            -segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨N - 1, by omega⟩ +
              mechSegMomentum vL vR (x s) (xdot s) (φ s) (phidot s) ⟨N - 1, by omega⟩)
          (segEomXSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨N - 1, by omega⟩) t)) := by
  intro xdot phidot
  have h0_fun : (fun s ↦ mechJointMomentumX V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) 0) =
      fun s ↦ segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨0, hN⟩ :=
    funext fun s ↦ mechJointMomentumX_zero hN V Vcal vL vR (hx s) (xdot s) (φ s) (phidot s)
  have hint_fun : ∀ b : Fin (N - 1),
      (fun s ↦ mechJointMomentumX V Vcal vL vR (x s) (xdot s) (φ s) (phidot s)
        (interiorJointIdx b)) =
      fun s ↦
        (segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1 + 1, by omega⟩ -
            segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩) +
          mechSegMomentum vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩ :=
    fun b ↦ funext fun s ↦
      mechJointMomentumX_interior V Vcal vL vR (hx s) (xdot s) (φ s) (phidot s) b
  have hlast_fun :
      (fun s ↦ mechJointMomentumX V Vcal vL vR (x s) (xdot s) (φ s) (phidot s)
        ⟨N, Nat.lt_succ_self N⟩) =
      fun s ↦
        -segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨N - 1, by omega⟩ +
          mechSegMomentum vL vR (x s) (xdot s) (φ s) (phidot s) ⟨N - 1, by omega⟩ :=
    funext fun s ↦ mechJointMomentumX_last hN V Vcal vL vR (hx s) (xdot s) (φ s) (phidot s)
  constructor
  · intro h
    refine ⟨fun t ↦ ?_, fun t b ↦ ?_, fun t ↦ ?_⟩
    · have h0 := h t 0
      rwa [h0_fun, mechJointForceX_zero hN V Vcal vL vR (hx t)] at h0
    · have hb := h t (interiorJointIdx b)
      rwa [hint_fun b, mechJointForceX_interior V Vcal vL vR (hx t)] at hb
    · have hN' := h t ⟨N, Nat.lt_succ_self N⟩
      rwa [hlast_fun, mechJointForceX_last hN V Vcal vL vR (hx t)] at hN'
  · rintro ⟨h0, hint, hlast⟩ t i
    by_cases hi0 : i.1 = 0
    · have hi : i = 0 := Fin.ext hi0
      rw [hi, h0_fun, mechJointForceX_zero hN V Vcal vL vR (hx t)]
      exact h0 t
    · by_cases hiN : i.1 < N
      · let b : Fin (N - 1) := ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hiN⟩
        have hi : i = interiorJointIdx b := by
          ext
          rw [interiorJointIdx_val]
          dsimp only [b]
          omega
        rw [hi, hint_fun b, mechJointForceX_interior V Vcal vL vR (hx t)]
        exact hint t b
      · have hi : i = ⟨N, Nat.lt_succ_self N⟩ := by
          ext
          have hlt : i.1 < N + 1 := i.isLt
          dsimp only
          omega
        rw [hi, hlast_fun, mechJointForceX_last hN V Vcal vL vR (hx t)]
        exact hlast t

/-- Split-derivative interior `x_i` equation of motion: when `segEomXFlux` and `P_b` are
individually differentiable at `t`, `Δ[d/dt segEomXFlux + segEomXSource]_b = -d/dt P_b`. -/
theorem mechEulerLagrangeX_interior_rearranged {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : ℝ → Fin (N + 1) → ℝ} (hx : ∀ (t : ℝ) (a : Fin N), segWidth (x t) a ≠ 0)
    (φ : ℝ → Fin (N - 1) → ℝ) (b : Fin (N - 1)) (t : ℝ)
    (heom :
      HasDerivAt
        (fun s ↦ mechJointMomentumX V Vcal vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s)
          (φ s) (fun c ↦ deriv (fun τ ↦ φ τ c) s) (interiorJointIdx b))
        (mechJointForceX V Vcal vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t)
          (φ t) (fun c ↦ deriv (fun τ ↦ φ τ c) t) (interiorJointIdx b)) t)
    (hfluxL : DifferentiableAt ℝ
      (fun s ↦ segEomXFlux vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s)
        (φ s) (fun c ↦ deriv (fun τ ↦ φ τ c) s) ⟨b.1, by omega⟩) t)
    (hfluxR : DifferentiableAt ℝ
      (fun s ↦ segEomXFlux vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s)
        (φ s) (fun c ↦ deriv (fun τ ↦ φ τ c) s) ⟨b.1 + 1, by omega⟩) t)
    (hP : DifferentiableAt ℝ
      (fun s ↦ mechSegMomentum vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s)
        (φ s) (fun c ↦ deriv (fun τ ↦ φ τ c) s) ⟨b.1, by omega⟩) t) :
    let xdot := fun s j ↦ deriv (fun τ ↦ x τ j) s
    let phidot := fun s c ↦ deriv (fun τ ↦ φ τ c) s
    (deriv (fun s ↦ segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1 + 1, by omega⟩) t +
        segEomXSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨b.1 + 1, by omega⟩) -
      (deriv (fun s ↦ segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩) t +
        segEomXSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨b.1, by omega⟩) =
      -deriv
        (fun s ↦ mechSegMomentum vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩) t := by
  intro xdot phidot
  have hfun :
      (fun s ↦ mechJointMomentumX V Vcal vL vR (x s) (xdot s) (φ s) (phidot s)
        (interiorJointIdx b)) =
      fun s ↦
        (segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1 + 1, by omega⟩ -
            segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩) +
          mechSegMomentum vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩ :=
    funext fun s ↦ mechJointMomentumX_interior V Vcal vL vR (hx s) (xdot s) (φ s) (phidot s) b
  rw [hfun, mechJointForceX_interior V Vcal vL vR (hx t)] at heom
  have hsum := ((hfluxR.hasDerivAt.sub hfluxL.hasDerivAt).add hP.hasDerivAt).unique heom
  linarith

end CoordinateEomX

/-! ### 2. Exact Coordinate Euler–Lagrange Equation for `φ_b` -/

section CoordinateEomPhi

/-- Segment momentum-flux term for the `φ_b` Euler–Lagrange equation:
`-(1 / 3) (Δx_a)^2 k̇_{a+1} + (1 / 2) Δx_a Φ_{a+1,a}`. -/
def segEomPhiFlux {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) : ℝ :=
  -(1 / 3 : ℝ) * (segWidth x a) ^ 2 * segSlopeDot vL vR x xdot φ phidot a +
    (1 / 2 : ℝ) * segWidth x a * segVelTraceA vL vR x xdot φ phidot a

theorem segEomPhiFlux_def {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segEomPhiFlux vL vR x xdot φ phidot a =
      -(1 / 3 : ℝ) * (segWidth x a) ^ 2 * segSlopeDot vL vR x xdot φ phidot a +
        (1 / 2 : ℝ) * segWidth x a * segVelTraceA vL vR x xdot φ phidot a := rfl

@[simp]
theorem segEomPhiFlux_apply {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segEomPhiFlux vL vR x xdot φ phidot a =
      -(1 / 3 : ℝ) * (segWidth x a) ^ 2 * segSlopeDot vL vR x xdot φ phidot a +
        (1 / 2 : ℝ) * segWidth x a * segVelTraceA vL vR x xdot φ phidot a := rfl

/-- Segment source term inside the jump `Δ[...]` of the `φ_b` Euler–Lagrange equation. -/
def segEomPhiSource {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) : ℝ :=
  -(1 / 6 : ℝ) *
      (2 * segJumpDot N phidot a * segWidthDot xdot a +
        3 * xdot a.succ * jointPhiDot N phidot a.castSucc +
        3 * xdot a.castSucc * jointPhiDot N phidot a.succ) +
    (1 / 3 : ℝ) * segSlope vL vR x φ a *
      (xdot a.succ ^ 2 + xdot a.succ * xdot a.castSucc + xdot a.castSucc ^ 2 - 3) +
    (segWidth x a / segJump vL vR φ a) *
      potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)

theorem segEomPhiSource_def {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segEomPhiSource V Vcal vL vR x xdot φ phidot a =
      -(1 / 6 : ℝ) *
          (2 * segJumpDot N phidot a * segWidthDot xdot a +
            3 * xdot a.succ * jointPhiDot N phidot a.castSucc +
            3 * xdot a.castSucc * jointPhiDot N phidot a.succ) +
        (1 / 3 : ℝ) * segSlope vL vR x φ a *
          (xdot a.succ ^ 2 + xdot a.succ * xdot a.castSucc + xdot a.castSucc ^ 2 - 3) +
        (segWidth x a / segJump vL vR φ a) *
          potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc)
            (jointPhi N vL vR φ a.succ) := rfl

@[simp]
theorem segEomPhiSource_apply {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segEomPhiSource V Vcal vL vR x xdot φ phidot a =
      -(1 / 6 : ℝ) *
          (2 * segJumpDot N phidot a * segWidthDot xdot a +
            3 * xdot a.succ * jointPhiDot N phidot a.castSucc +
            3 * xdot a.castSucc * jointPhiDot N phidot a.succ) +
        (1 / 3 : ℝ) * segSlope vL vR x φ a *
          (xdot a.succ ^ 2 + xdot a.succ * xdot a.castSucc + xdot a.castSucc ^ 2 - 3) +
        (segWidth x a / segJump vL vR φ a) *
          potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc)
            (jointPhi N vL vR φ a.succ) := rfl

/-- Integration-by-parts identity for the right partial derivative of `potentialSlopeAvg`. -/
theorem mul_integral_mul_deriv_eq {V Vcal : ℝ → ℝ} (hV_c1 : ContDiff ℝ 1 V)
    (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (φ₀ φ₁ : ℝ) :
    (φ₁ - φ₀) * (∫ s in (0 : ℝ)..1, s * deriv V (φ₀ + s * (φ₁ - φ₀))) =
      V φ₁ - potentialSlopeAvg V Vcal φ₀ φ₁ := by
  have hV_cont : Continuous V := hV_c1.continuous
  have hV'_cont : Continuous (deriv V) := hV_c1.continuous_deriv_one
  let P : ℝ → ℝ := fun s ↦ s * V (φ₀ + s * (φ₁ - φ₀))
  have hP : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt P
        (V (φ₀ + s * (φ₁ - φ₀)) + (φ₁ - φ₀) * (s * deriv V (φ₀ + s * (φ₁ - φ₀)))) s :=
    fun s _ ↦ by
      have harg : HasDerivAt (fun τ : ℝ ↦ φ₀ + τ * (φ₁ - φ₀)) (φ₁ - φ₀) s := by
        simpa using ((hasDerivAt_id' s).mul_const (φ₁ - φ₀)).const_add φ₀
      have hV : HasDerivAt V (deriv V (φ₀ + s * (φ₁ - φ₀))) (φ₀ + s * (φ₁ - φ₀)) :=
        (hV_c1.differentiable one_ne_zero _).hasDerivAt
      refine ((hasDerivAt_id' s).mul (hV.comp s harg)).congr_deriv ?_
      dsimp only [Function.comp_apply]
      ring
  have hint1 :
      IntervalIntegrable (fun s : ℝ ↦ V (φ₀ + s * (φ₁ - φ₀))) MeasureTheory.volume 0 1 :=
    (hV_cont.comp
      (by fun_prop : Continuous fun s : ℝ ↦ φ₀ + s * (φ₁ - φ₀))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ (φ₁ - φ₀) * (s * deriv V (φ₀ + s * (φ₁ - φ₀)))) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_id.mul
      (hV'_cont.comp
        (by fun_prop : Continuous fun s : ℝ ↦ φ₀ + s * (φ₁ - φ₀))))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    ← potentialSlopeAvg_eq_intervalIntegral V Vcal hV_cont hVcal φ₀ φ₁] at hftc
  have hP1 : P 1 = V φ₁ := by dsimp [P]; ring_nf
  have hP0 : P 0 = 0 := by dsimp [P]; ring
  linarith

/-- Integration-by-parts identity for the left partial derivative of `potentialSlopeAvg`. -/
theorem mul_integral_one_sub_mul_deriv_eq {V Vcal : ℝ → ℝ} (hV_c1 : ContDiff ℝ 1 V)
    (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (φ₀ φ₁ : ℝ) :
    (φ₁ - φ₀) * (∫ s in (0 : ℝ)..1, (1 - s) * deriv V (φ₀ + s * (φ₁ - φ₀))) =
      potentialSlopeAvg V Vcal φ₀ φ₁ - V φ₀ := by
  have hV_cont : Continuous V := hV_c1.continuous
  have hV'_cont : Continuous (deriv V) := hV_c1.continuous_deriv_one
  let P : ℝ → ℝ := fun s ↦ (s - 1) * V (φ₀ + s * (φ₁ - φ₀))
  have hP : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt P
        (V (φ₀ + s * (φ₁ - φ₀)) - (φ₁ - φ₀) * ((1 - s) * deriv V (φ₀ + s * (φ₁ - φ₀)))) s :=
    fun s _ ↦ by
      have harg : HasDerivAt (fun τ : ℝ ↦ φ₀ + τ * (φ₁ - φ₀)) (φ₁ - φ₀) s := by
        simpa using ((hasDerivAt_id' s).mul_const (φ₁ - φ₀)).const_add φ₀
      have hV : HasDerivAt V (deriv V (φ₀ + s * (φ₁ - φ₀))) (φ₀ + s * (φ₁ - φ₀)) :=
        (hV_c1.differentiable one_ne_zero _).hasDerivAt
      refine (((hasDerivAt_id' s).sub_const 1).mul (hV.comp s harg)).congr_deriv ?_
      dsimp only [Function.comp_apply]
      ring
  have hint1 :
      IntervalIntegrable (fun s : ℝ ↦ V (φ₀ + s * (φ₁ - φ₀))) MeasureTheory.volume 0 1 :=
    (hV_cont.comp
      (by fun_prop : Continuous fun s : ℝ ↦ φ₀ + s * (φ₁ - φ₀))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ (φ₁ - φ₀) * ((1 - s) * deriv V (φ₀ + s * (φ₁ - φ₀))))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((continuous_const.sub continuous_id).mul
      (hV'_cont.comp
        (by fun_prop : Continuous fun s : ℝ ↦ φ₀ + s * (φ₁ - φ₀))))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    ← potentialSlopeAvg_eq_intervalIntegral V Vcal hV_cont hVcal φ₀ φ₁] at hftc
  have hP1 : P 1 = 0 := by dsimp [P]; ring
  have hP0 : P 0 = -V φ₀ := by dsimp [P]; ring_nf
  linarith

/-- Canonical momentum `∂L_M / ∂φ̇_b` at interior joint `b : Fin (N - 1)` equals
`Δ[segEomPhiFlux]_b - Δx_b Ū_b`. -/
theorem mechJointMomentumPhi_eq_jump {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mechJointMomentumPhi V Vcal vL vR x xdot φ phidot b =
      (segEomPhiFlux vL vR x xdot φ phidot ⟨b.1 + 1, by omega⟩ -
          segEomPhiFlux vL vR x xdot φ phidot ⟨b.1, by omega⟩) -
        segWidth x ⟨b.1, by omega⟩ * segAvgVel vL vR x xdot φ phidot ⟨b.1, by omega⟩ := by
  rw [mechJointMomentumPhi_eq_sum]
  have hj_eq : (⟨b.1 + 1, by omega⟩ : Fin (N + 1)) = interiorJointIdx b :=
    (interiorJointIdx_def b).symm
  simp_rw [hj_eq]
  have hrew : ∀ a : Fin N,
      (segWidth x a / 6) *
        ((if a.succ = interiorJointIdx b then (1 : ℝ) else 0) *
          (2 * segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a) +
        (if a.castSucc = interiorJointIdx b then (1 : ℝ) else 0) *
          (segVelTraceA vL vR x xdot φ phidot a + 2 * segVelTraceB vL vR x xdot φ phidot a)) =
      (if a.succ = interiorJointIdx b then (1 : ℝ) else 0) *
        (-segWidth x a * segAvgVel vL vR x xdot φ phidot a -
          segEomPhiFlux vL vR x xdot φ phidot a) +
      (if a.castSucc = interiorJointIdx b then (1 : ℝ) else 0) *
        segEomPhiFlux vL vR x xdot φ phidot a := fun a ↦ by
    have hw := hx a
    rw [segAvgVel_def, segEomPhiFlux_def, segSlopeDot_def, ← segVelTraceA_sub_segVelTraceB]
    field_simp [hw]
    ring
  simp_rw [hrew, sum_joint_interior b]
  ring

/-- Generalized coordinate force `∂L_M / ∂φ_b` at interior joint `b : Fin (N - 1)` on non-flat
segments (`segJump vL vR φ a ≠ 0`) equals `-Δ[segEomPhiSource]_b + V(φ_b) Δ[Δx / Δφ]_b`. -/
theorem mechJointForcePhi_eq_jump {N : ℕ} {V Vcal : ℝ → ℝ} (hV_c1 : ContDiff ℝ 1 V)
    (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) {φ : Fin (N - 1) → ℝ} (hφ : ∀ a : Fin N, segJump vL vR φ a ≠ 0)
    (phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mechJointForcePhi V Vcal vL vR x xdot φ phidot b =
      -(segEomPhiSource V Vcal vL vR x xdot φ phidot ⟨b.1 + 1, by omega⟩ -
          segEomPhiSource V Vcal vL vR x xdot φ phidot ⟨b.1, by omega⟩) +
        V (φ b) *
          (segWidth x ⟨b.1 + 1, by omega⟩ / segJump vL vR φ ⟨b.1 + 1, by omega⟩ -
            segWidth x ⟨b.1, by omega⟩ / segJump vL vR φ ⟨b.1, by omega⟩) := by
  rw [mechJointForcePhi_eq_sum hV_c1 hVcal vL vR hx]
  have hterm : ∀ a : Fin N,
      segLagPhiDeriv V vL vR x xdot φ phidot b a =
        (if a.succ = interiorJointIdx b then (1 : ℝ) else 0) *
          (segEomPhiSource V Vcal vL vR x xdot φ phidot a -
            (segWidth x a / segJump vL vR φ a) * V (jointPhi N vL vR φ a.succ)) +
        (if a.castSucc = interiorJointIdx b then (1 : ℝ) else 0) *
          (-segEomPhiSource V Vcal vL vR x xdot φ phidot a +
            (segWidth x a / segJump vL vR φ a) * V (jointPhi N vL vR φ a.castSucc)) := fun a ↦ by
    have hw : segWidth x a ≠ 0 := hx a
    have hj : segJump vL vR φ a ≠ 0 := hφ a
    have hj_eq : (⟨b.1 + 1, by omega⟩ : Fin (N + 1)) = interiorJointIdx b :=
      (interiorJointIdx_def b).symm
    have hibpL :
        (∫ s in (0 : ℝ)..1, (1 - s) * deriv V (jointPhi N vL vR φ a.castSucc +
          s * (jointPhi N vL vR φ a.succ - jointPhi N vL vR φ a.castSucc))) =
        (potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ) -
          V (jointPhi N vL vR φ a.castSucc)) / segJump vL vR φ a := by
      rw [eq_div_iff hj, mul_comm, segJump_def]
      exact mul_integral_one_sub_mul_deriv_eq hV_c1 hVcal _ _
    have hibpR :
        (∫ s in (0 : ℝ)..1, s * deriv V (jointPhi N vL vR φ a.castSucc +
          s * (jointPhi N vL vR φ a.succ - jointPhi N vL vR φ a.castSucc))) =
        (V (jointPhi N vL vR φ a.succ) -
          potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)) /
          segJump vL vR φ a := by
      rw [eq_div_iff hj, mul_comm, segJump_def]
      exact mul_integral_mul_deriv_eq hV_c1 hVcal _ _
    rw [segLagPhiDeriv_def]
    dsimp only
    rw [hj_eq, hibpL, hibpR]
    split_ifs with h1 h2
    · exact absurd (h2.trans h1.symm) a.castSucc_lt_succ.ne
    · rw [segEomPhiSource_def, segSlope_def, segJumpDot_def, segWidthDot_def]
      field_simp [hw, hj]
      ring
    · rw [segEomPhiSource_def, segSlope_def, segJumpDot_def, segWidthDot_def]
      field_simp [hw, hj]
      ring
    · ring
  simp_rw [hterm, sum_joint_interior b]
  have hφL : jointPhi N vL vR φ (⟨b.1, by omega⟩ : Fin N).succ = φ b := by
    change jointPhi N vL vR φ ⟨b.1 + 1, by omega⟩ = φ b
    exact jointPhi_interior vL vR φ b
  have hφR : jointPhi N vL vR φ (⟨b.1 + 1, by omega⟩ : Fin N).castSucc = φ b := by
    change jointPhi N vL vR φ ⟨b.1 + 1, by omega⟩ = φ b
    exact jointPhi_interior vL vR φ b
  rw [hφL, hφR]
  ring

/-- **Equivalence between the variational `φ_b` Euler–Lagrange equations and the explicit
finite-difference system** for `C¹` potentials on non-flat, nondegenerate configurations. -/
theorem mechEulerLagrangePhi_iff_explicit {N : ℕ} {V Vcal : ℝ → ℝ} (hV_c1 : ContDiff ℝ 1 V)
    (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (vL vR : ℝ)
    {x : ℝ → Fin (N + 1) → ℝ} (hx : ∀ (t : ℝ) (a : Fin N), segWidth (x t) a ≠ 0)
    {φ : ℝ → Fin (N - 1) → ℝ} (hφ : ∀ (t : ℝ) (a : Fin N), segJump vL vR (φ t) a ≠ 0) :
    let xdot : ℝ → Fin (N + 1) → ℝ := fun s j ↦ deriv (fun τ ↦ x τ j) s
    let phidot : ℝ → Fin (N - 1) → ℝ := fun s c ↦ deriv (fun τ ↦ φ τ c) s
    (∀ (t : ℝ) (b : Fin (N - 1)),
      HasDerivAt
        (fun s ↦ mechJointMomentumPhi V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) b)
        (mechJointForcePhi V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) b) t) ↔
    (∀ (t : ℝ) (b : Fin (N - 1)),
      HasDerivAt
        (fun s ↦
          (segEomPhiFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1 + 1, by omega⟩ -
              segEomPhiFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩) -
            segWidth (x s) ⟨b.1, by omega⟩ *
              segAvgVel vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩)
        (-(segEomPhiSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨b.1 + 1, by omega⟩ -
              segEomPhiSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨b.1, by omega⟩) +
          V (φ t b) *
            (segWidth (x t) ⟨b.1 + 1, by omega⟩ / segJump vL vR (φ t) ⟨b.1 + 1, by omega⟩ -
              segWidth (x t) ⟨b.1, by omega⟩ / segJump vL vR (φ t) ⟨b.1, by omega⟩)) t) := by
  intro xdot phidot
  have hmom : ∀ b : Fin (N - 1),
      (fun s ↦ mechJointMomentumPhi V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) b) =
      fun s ↦
        (segEomPhiFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1 + 1, by omega⟩ -
            segEomPhiFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩) -
          segWidth (x s) ⟨b.1, by omega⟩ *
            segAvgVel vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩ :=
    fun b ↦ funext fun s ↦
      mechJointMomentumPhi_eq_jump V Vcal vL vR (hx s) (xdot s) (φ s) (phidot s) b
  constructor <;> intro h t b <;> specialize h t b
  · rwa [hmom b, mechJointForcePhi_eq_jump hV_c1 hVcal vL vR (hx t) (xdot t) (hφ t)] at h
  · rwa [hmom b, mechJointForcePhi_eq_jump hV_c1 hVcal vL vR (hx t) (xdot t) (hφ t)]

/-- Split-derivative interior `φ_b` equation of motion: when `segEomPhiFlux` and `Δx_b Ū_b` are
individually differentiable at `t`,
`Δ[d/dt segEomPhiFlux + segEomPhiSource]_b = d/dt (Δx_b Ū_b) + V(φ_b) Δ[Δx / Δφ]_b`. -/
theorem mechEulerLagrangePhi_rearranged {N : ℕ} {V Vcal : ℝ → ℝ} (hV_c1 : ContDiff ℝ 1 V)
    (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (vL vR : ℝ)
    {x : ℝ → Fin (N + 1) → ℝ} (hx : ∀ (t : ℝ) (a : Fin N), segWidth (x t) a ≠ 0)
    {φ : ℝ → Fin (N - 1) → ℝ} (hφ : ∀ (t : ℝ) (a : Fin N), segJump vL vR (φ t) a ≠ 0)
    (b : Fin (N - 1)) (t : ℝ)
    (heom :
      HasDerivAt
        (fun s ↦ mechJointMomentumPhi V Vcal vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s)
          (φ s) (fun c ↦ deriv (fun τ ↦ φ τ c) s) b)
        (mechJointForcePhi V Vcal vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t)
          (φ t) (fun c ↦ deriv (fun τ ↦ φ τ c) t) b) t)
    (hfluxL : DifferentiableAt ℝ
      (fun s ↦ segEomPhiFlux vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s)
        (φ s) (fun c ↦ deriv (fun τ ↦ φ τ c) s) ⟨b.1, by omega⟩) t)
    (hfluxR : DifferentiableAt ℝ
      (fun s ↦ segEomPhiFlux vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s)
        (φ s) (fun c ↦ deriv (fun τ ↦ φ τ c) s) ⟨b.1 + 1, by omega⟩) t)
    (hU : DifferentiableAt ℝ
      (fun s ↦ segWidth (x s) ⟨b.1, by omega⟩ *
        segAvgVel vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s)
          (φ s) (fun c ↦ deriv (fun τ ↦ φ τ c) s) ⟨b.1, by omega⟩) t) :
    let xdot := fun s j ↦ deriv (fun τ ↦ x τ j) s
    let phidot := fun s c ↦ deriv (fun τ ↦ φ τ c) s
    (deriv (fun s ↦ segEomPhiFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1 + 1, by omega⟩) t +
        segEomPhiSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨b.1 + 1, by omega⟩) -
      (deriv (fun s ↦ segEomPhiFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩) t +
        segEomPhiSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨b.1, by omega⟩) =
      deriv (fun s ↦ segWidth (x s) ⟨b.1, by omega⟩ *
          segAvgVel vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩) t +
        V (φ t b) *
          (segWidth (x t) ⟨b.1 + 1, by omega⟩ / segJump vL vR (φ t) ⟨b.1 + 1, by omega⟩ -
            segWidth (x t) ⟨b.1, by omega⟩ / segJump vL vR (φ t) ⟨b.1, by omega⟩) := by
  intro xdot phidot
  have hfun :
      (fun s ↦ mechJointMomentumPhi V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) b) =
      fun s ↦
        (segEomPhiFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1 + 1, by omega⟩ -
            segEomPhiFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩) -
          segWidth (x s) ⟨b.1, by omega⟩ *
            segAvgVel vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩ :=
    funext fun s ↦ mechJointMomentumPhi_eq_jump V Vcal vL vR (hx s) (xdot s) (φ s) (phidot s) b
  rw [hfun, mechJointForcePhi_eq_jump hV_c1 hVcal vL vR (hx t) (xdot t) (hφ t)] at heom
  have hsum := ((hfluxR.hasDerivAt.sub hfluxL.hasDerivAt).sub hU.hasDerivAt).unique heom
  linarith

/-- Full equivalence of `MechEulerLagrange V Vcal vL vR x φ` with the combined explicit coordinate
Euler–Lagrange jump equations for `(x_i, φ_b)`. -/
theorem mechEulerLagrange_iff_explicit {N : ℕ} (hN : 1 ≤ N) {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (vL vR : ℝ)
    {x : ℝ → Fin (N + 1) → ℝ} (hx : ∀ (t : ℝ) (a : Fin N), segWidth (x t) a ≠ 0)
    {φ : ℝ → Fin (N - 1) → ℝ} (hφ : ∀ (t : ℝ) (a : Fin N), segJump vL vR (φ t) a ≠ 0) :
    let xdot : ℝ → Fin (N + 1) → ℝ := fun s j ↦ deriv (fun τ ↦ x τ j) s
    let phidot : ℝ → Fin (N - 1) → ℝ := fun s c ↦ deriv (fun τ ↦ φ τ c) s
    MechEulerLagrange V Vcal vL vR x φ ↔
      ((∀ t : ℝ,
          HasDerivAt
            (fun s ↦ segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨0, hN⟩)
            (-segEomXSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨0, hN⟩) t) ∧
        (∀ (t : ℝ) (b : Fin (N - 1)),
          HasDerivAt
            (fun s ↦
              (segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1 + 1, by omega⟩ -
                  segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩) +
                mechSegMomentum vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩)
            (-(segEomXSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨b.1 + 1, by omega⟩ -
                segEomXSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨b.1, by omega⟩)) t) ∧
        (∀ t : ℝ,
          HasDerivAt
            (fun s ↦
              -segEomXFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨N - 1, by omega⟩ +
                mechSegMomentum vL vR (x s) (xdot s) (φ s) (phidot s) ⟨N - 1, by omega⟩)
            (segEomXSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨N - 1, by omega⟩) t)) ∧
      (∀ (t : ℝ) (b : Fin (N - 1)),
        HasDerivAt
          (fun s ↦
            (segEomPhiFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1 + 1, by omega⟩ -
                segEomPhiFlux vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩) -
              segWidth (x s) ⟨b.1, by omega⟩ *
                segAvgVel vL vR (x s) (xdot s) (φ s) (phidot s) ⟨b.1, by omega⟩)
          (-(segEomPhiSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨b.1 + 1, by omega⟩ -
                segEomPhiSource V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) ⟨b.1, by omega⟩) +
            V (φ t b) *
              (segWidth (x t) ⟨b.1 + 1, by omega⟩ / segJump vL vR (φ t) ⟨b.1 + 1, by omega⟩ -
                segWidth (x t) ⟨b.1, by omega⟩ / segJump vL vR (φ t) ⟨b.1, by omega⟩)) t) := by
  intro xdot phidot
  exact and_congr (mechEulerLagrangeX_iff_explicit hN V Vcal vL vR hx φ)
    (mechEulerLagrangePhi_iff_explicit hV_c1 hVcal vL vR hx hφ)

end CoordinateEomPhi

/-! ### 3. Topologically Trivial Fourier Coefficient Regularity (`vL = vR`) -/

section TrivialFourierRegularity

/-- Both the zeroth and first slope-jump moments vanish on topologically trivial (`vL = vR`)
mech-fields, eliminating both the `1 / ξ^2` and `1 / ξ` poles in `mechFourierCoeff`. -/
theorem slopeJumpMoment_zero_and_one_of_eq {N : ℕ} (hN : 1 ≤ N) (v : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump v v φ a = 0) :
    slopeJumpMoment v v x φ 0 = 0 ∧ slopeJumpMoment v v x φ 1 = 0 := by
  refine ⟨slopeJumpMoment_zero v v x φ, ?_⟩
  rw [slopeJumpMoment_one hN v v x φ hcompat, sub_self, neg_zero]

/-- Explicit value `(1 / 2) slopeJumpMoment vL vR x φ 2` of the constant (`k = 0`) Taylor
coefficient `mechFourierTaylorCoeff vL vR x φ 0`. -/
theorem mechFourierTaylorCoeff_zero {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) :
    mechFourierTaylorCoeff vL vR x φ 0 =
      (((1 / 2 : ℝ) * slopeJumpMoment vL vR x φ 2 : ℝ) : ℂ) := by
  rw [mechFourierTaylorCoeff_def]
  norm_num

/-- In the topologically trivial sector `vL = vR = v`, `mechFourierCoeff v v x φ ξ` has no `1 / ξ`
pole and satisfies `‖mechFourierCoeff v v x φ ξ - (1 / 2) slopeJumpMoment v v x φ 2‖ ≤ C * |ξ|`
for all `0 < |ξ| ≤ R`. -/
theorem norm_mechFourierCoeff_sub_const_le_of_eq {N : ℕ} (hN : 1 ≤ N) (v : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump v v φ a = 0)
    {R : ℝ} {ξ : ℝ} (hξ : ξ ≠ 0) (hξR : |ξ| ≤ R) :
    ‖mechFourierCoeff v v x φ ξ - (((1 / 2 : ℝ) * slopeJumpMoment v v x φ 2 : ℝ) : ℂ)‖ ≤
      (∑ a : Fin (N + 1), |slopeJump v v x φ a| * |x a| ^ 3 * Real.exp (R * |x a|)) * |ξ| := by
  have h1 := norm_mechFourierCoeff_sub_taylor_le_of_eq hN v x φ hcompat 1 hξ
  have hpoly : mechFourierTaylorPoly v v x φ 1 ξ =
      (((1 / 2 : ℝ) * slopeJumpMoment v v x φ 2 : ℝ) : ℂ) := by
    rw [mechFourierTaylorPoly_def, Finset.sum_range_one, pow_zero, mul_one,
      mechFourierTaylorCoeff_zero]
  rw [hpoly, pow_one] at h1
  refine h1.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg ξ)
  refine Finset.sum_le_sum fun a _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) 3))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hξR (abs_nonneg (x a)))

/-- Punctured-origin limit of `mechFourierCoeff v v x φ` when `vL = vR = v`: `Y(ξ)` converges to
`(1 / 2) slopeJumpMoment v v x φ 2` as `ξ → 0` (`ξ ≠ 0`), with no `1 / ξ` topological
singularity. -/
theorem tendsto_mechFourierCoeff_nhdsWithin_zero_of_eq {N : ℕ} (hN : 1 ≤ N) (v : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump v v φ a = 0) :
    Tendsto (mechFourierCoeff v v x φ) (𝓝[≠] 0)
      (𝓝 (((1 / 2 : ℝ) * slopeJumpMoment v v x φ 2 : ℝ) : ℂ)) := by
  let C : ℝ := ∑ a : Fin (N + 1), |slopeJump v v x φ a| * |x a| ^ 3 * Real.exp (1 * |x a|)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun ξ : ℝ ↦ C * |ξ|) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun ξ : ℝ ↦ C * |ξ|) := continuous_const.mul continuous_abs
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  have hmem1 : Ioo (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hmem2 : ({0}ᶜ : Set ℝ) ∈ 𝓝[≠] (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [hmem1, hmem2] with ξ hξ1 hξ0
  exact norm_mechFourierCoeff_sub_const_le_of_eq hN v x φ hcompat hξ0 (abs_lt.mpr hξ1).le

/-- When `vL = vR = v` and `slopeJumpMoment v v x φ 2 = 0`, `mechFourierCoeff v v x φ` satisfies a
global linear Lipschitz bound `‖mechFourierCoeff v v x φ ξ‖ ≤ C * |ξ|` for all `ξ : ℝ` (in
particular for all `ξ ≠ 0`). -/
theorem norm_mechFourierCoeff_le_mul_abs_of_moment_two_eq_zero {N : ℕ} (hN : 1 ≤ N) (v : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump v v φ a = 0)
    (hm2 : slopeJumpMoment v v x φ 2 = 0) :
    let C : ℝ :=
      max (∑ a : Fin (N + 1), |slopeJump v v x φ a| * |x a| ^ 3 * Real.exp (1 * |x a|))
        (∑ a : Fin (N + 1), |slopeJump v v x φ a|)
    ∀ ξ : ℝ, ‖mechFourierCoeff v v x φ ξ‖ ≤ C * |ξ| := by
  intro C ξ
  by_cases hξ0 : ξ = 0
  · subst hξ0
    rw [mechFourierCoeff_def]
    simp
  · rcases le_or_gt |ξ| 1 with hle | hgt
    · have hb := norm_mechFourierCoeff_sub_const_le_of_eq hN v x φ hcompat hξ0 hle
      rw [hm2, mul_zero, Complex.ofReal_zero, sub_zero] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg ξ))
    · rw [mechFourierCoeff_def, norm_mul, norm_neg, norm_div, norm_one, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
      have hexp : ∀ a : Fin (N + 1), ‖Complex.exp (-Complex.I * ξ * x a)‖ = 1 := fun a ↦ by
        have heq : -Complex.I * (ξ : ℂ) * (x a : ℂ) = (-(ξ * x a) : ℝ) * Complex.I := by
          push_cast; ring
        rw [heq]
        exact Complex.norm_exp_ofReal_mul_I _
      have hsum : ‖∑ a : Fin (N + 1),
            (slopeJump v v x φ a : ℂ) * Complex.exp (-Complex.I * ξ * x a)‖ ≤
          ∑ a : Fin (N + 1), |slopeJump v v x φ a| := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [norm_mul, hexp a, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hdiv : 1 / |ξ| ^ 2 ≤ |ξ| := by
        have hpos : 0 < |ξ| ^ 2 := by positivity
        rw [div_le_iff₀ hpos]
        nlinarith
      calc (1 / |ξ| ^ 2) *
            ‖∑ a : Fin (N + 1), (slopeJump v v x φ a : ℂ) * Complex.exp (-Complex.I * ξ * x a)‖
          ≤ (1 / |ξ| ^ 2) * ∑ a : Fin (N + 1), |slopeJump v v x φ a| :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ |ξ| * ∑ a : Fin (N + 1), |slopeJump v v x φ a| :=
            mul_le_mul_of_nonneg_right hdiv (Finset.sum_nonneg fun a _ ↦ abs_nonneg _)
        _ = (∑ a : Fin (N + 1), |slopeJump v v x φ a|) * |ξ| := mul_comm _ _
        _ ≤ C * |ξ| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg ξ)

/-- When `vL = vR = v` and `slopeJumpMoment v v x φ 2 = 0`, `mechFourierCoeff v v x φ` vanishes at
the punctured origin: `Tendsto (mechFourierCoeff v v x φ) (𝓝[≠] 0) (𝓝 0)`. -/
theorem tendsto_mechFourierCoeff_zero_of_moment_two_eq_zero {N : ℕ} (hN : 1 ≤ N) (v : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (hcompat : ∀ a : Fin N, segWidth x a = 0 → segJump v v φ a = 0)
    (hm2 : slopeJumpMoment v v x φ 2 = 0) :
    Tendsto (mechFourierCoeff v v x φ) (𝓝[≠] 0) (𝓝 0) := by
  have ht := tendsto_mechFourierCoeff_nhdsWithin_zero_of_eq hN v x φ hcompat
  simpa [hm2] using ht

end TrivialFourierRegularity

/-! ### 4. Moduli-Space Metric Parabolic Flat-Collapse Regularity -/

section ModuliMetricCollapse

/-- Segment-weight identities under fixed parabolic ratio `d ^ 2 / w = c` (`w ≠ 0`): the `g^{xx}`
diagonal and off-diagonal weights `(1 / 3) d ^ 2 / w` and `(1 / 6) d ^ 2 / w` equal `(1 / 3) c`
and `(1 / 6) c` identically, and `w * (d / w) ^ 2 = c`. -/
theorem moduliMetricXX_segWeight_eq_of_sq_div {w d c : ℝ} (hw : w ≠ 0) (hratio : d ^ 2 / w = c) :
    (1 / 3 : ℝ) * d ^ 2 / w = (1 / 3 : ℝ) * c ∧
      (1 / 6 : ℝ) * d ^ 2 / w = (1 / 6 : ℝ) * c ∧
      w * (d / w) ^ 2 = c := by
  refine ⟨by rw [mul_div_assoc, hratio], by rw [mul_div_assoc, hratio], ?_⟩
  rw [← hratio]
  field_simp [hw]

/-- As `w → 0` and `d → 0`, the segment contributions `-(1 / 3) * d` to `g^{xφ}` and `(1 / 3) * w`
to `g^{φφ}` converge to `0`. -/
theorem tendsto_moduliMetric_segWeights_collapse {ι : Type*} {l : Filter ι} {w d : ι → ℝ}
    (hw : Tendsto w l (𝓝 0)) (hd : Tendsto d l (𝓝 0)) :
    Tendsto (fun u ↦ -(1 / 3 : ℝ) * d u) l (𝓝 0) ∧
      Tendsto (fun u ↦ (1 / 3 : ℝ) * w u) l (𝓝 0) :=
  ⟨by simpa using hd.const_mul (-(1 / 3 : ℝ)), by simpa using hw.const_mul (1 / 3 : ℝ)⟩

/-- Tridiagonal `{1/3, 1/6}` coupling stencil of segment `a` on joint indices `(i, j)`. -/
def moduliMetricSegStencil {N : ℕ} (a : Fin N) (i j : Fin (N + 1)) : ℝ :=
  ((if a.castSucc = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0) +
    (if a.succ = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0)) / 3 +
  ((if a.castSucc = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0) +
    (if a.succ = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0)) / 6

theorem moduliMetricSegStencil_def {N : ℕ} (a : Fin N) (i j : Fin (N + 1)) :
    moduliMetricSegStencil a i j =
      ((if a.castSucc = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0) +
        (if a.succ = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0)) / 3 +
      ((if a.castSucc = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0) +
        (if a.succ = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0)) / 6 := rfl

/-- Explicit finite limit of the `2N × 2N` moduli-space metric `moduliMetricMatrix` when segment
`a₀` collapses via `Δx_{a₀} → 0` and `Δφ_{a₀} → 0` with `(Δφ_{a₀})^2 / Δx_{a₀} → c`, while each
remaining segment `a ≠ a₀` approaches width `wLim a ≠ 0` and jump `dLim a`. -/
def moduliMetricCollapseLimit {N : ℕ} (a₀ : Fin N) (c : ℝ) (wLim dLim : Fin N → ℝ) :
    Matrix (Fin (N + 1) ⊕ Fin (N - 1)) (Fin (N + 1) ⊕ Fin (N - 1)) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun i j ↦
      ∑ a : Fin N, (if a = a₀ then c else dLim a ^ 2 / wLim a) * moduliMetricSegStencil a i j)
    (Matrix.of fun i b ↦
      ∑ a : Fin N,
        (if a = a₀ then 0 else -dLim a) * moduliMetricSegStencil a i (interiorJointIdx b))
    (Matrix.of fun b j ↦
      ∑ a : Fin N,
        (if a = a₀ then 0 else -dLim a) * moduliMetricSegStencil a j (interiorJointIdx b))
    (Matrix.of fun b d ↦
      ∑ a : Fin N,
        (if a = a₀ then 0 else wLim a) *
          moduliMetricSegStencil a (interiorJointIdx b) (interiorJointIdx d))

theorem moduliMetricCollapseLimit_def {N : ℕ} (a₀ : Fin N) (c : ℝ) (wLim dLim : Fin N → ℝ) :
    moduliMetricCollapseLimit a₀ c wLim dLim =
      Matrix.fromBlocks
        (Matrix.of fun i j ↦
          ∑ a : Fin N, (if a = a₀ then c else dLim a ^ 2 / wLim a) * moduliMetricSegStencil a i j)
        (Matrix.of fun i b ↦
          ∑ a : Fin N,
            (if a = a₀ then 0 else -dLim a) * moduliMetricSegStencil a i (interiorJointIdx b))
        (Matrix.of fun b j ↦
          ∑ a : Fin N,
            (if a = a₀ then 0 else -dLim a) * moduliMetricSegStencil a j (interiorJointIdx b))
        (Matrix.of fun b d ↦
          ∑ a : Fin N,
            (if a = a₀ then 0 else wLim a) *
              moduliMetricSegStencil a (interiorJointIdx b) (interiorJointIdx d)) := rfl

private lemma moduliMetricMatrix_inl_inl {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (i j : Fin (N + 1)) :
    moduliMetricMatrix vL vR x φ (Sum.inl i) (Sum.inl j) = moduliMetricXX vL vR x φ i j := rfl

private lemma moduliMetricMatrix_inl_inr {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (i : Fin (N + 1)) (b : Fin (N - 1)) :
    moduliMetricMatrix vL vR x φ (Sum.inl i) (Sum.inr b) =
      moduliMetricXPhiExt vL vR x φ i (interiorJointIdx b) := rfl

private lemma moduliMetricMatrix_inr_inl {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (b : Fin (N - 1)) (j : Fin (N + 1)) :
    moduliMetricMatrix vL vR x φ (Sum.inr b) (Sum.inl j) =
      moduliMetricXPhiExt vL vR x φ j (interiorJointIdx b) := rfl

private lemma moduliMetricMatrix_inr_inr {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (b d : Fin (N - 1)) :
    moduliMetricMatrix vL vR x φ (Sum.inr b) (Sum.inr d) =
      moduliMetricPhiPhiExt x (interiorJointIdx b) (interiorJointIdx d) := rfl

private lemma tendsto_sum_fin {ι α : Type*} {l : Filter ι} (s : Finset α)
    {f : α → ι → ℝ} {g : α → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun u ↦ ∑ a ∈ s, f a u) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : ℝ)))
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Parabolic flat-collapse regularity of `moduliMetricMatrix`**: when segment `a₀` collapses
via `Δx_{a₀} → 0` (`Δx_{a₀} ≠ 0`) and `Δφ_{a₀} → 0` with `(Δφ_{a₀})^2 / Δx_{a₀} → c`, while all
other segments `a ≠ a₀` converge to finite widths `wLim a ≠ 0` and jumps `dLim a`, every entry of
`moduliMetricMatrix` converges to `moduliMetricCollapseLimit a₀ c wLim dLim`. -/
theorem tendsto_moduliMetricMatrix_collapse {ι : Type*} {l : Filter ι} {N : ℕ} (vL vR : ℝ)
    (a₀ : Fin N) (c : ℝ) (wLim dLim : Fin N → ℝ)
    {x : ι → Fin (N + 1) → ℝ} {φ : ι → Fin (N - 1) → ℝ}
    (hw_ne : ∀ᶠ u in l, segWidth (x u) a₀ ≠ 0)
    (hw0 : Tendsto (fun u ↦ segWidth (x u) a₀) l (𝓝 0))
    (hd0 : Tendsto (fun u ↦ segJump vL vR (φ u) a₀) l (𝓝 0))
    (hratio : Tendsto (fun u ↦ (segJump vL vR (φ u) a₀) ^ 2 / segWidth (x u) a₀) l (𝓝 c))
    (hw_other : ∀ a : Fin N, a ≠ a₀ →
      wLim a ≠ 0 ∧ Tendsto (fun u ↦ segWidth (x u) a) l (𝓝 (wLim a)))
    (hd_other : ∀ a : Fin N, a ≠ a₀ →
      Tendsto (fun u ↦ segJump vL vR (φ u) a) l (𝓝 (dLim a)))
    (r s : Fin (N + 1) ⊕ Fin (N - 1)) :
    Tendsto (fun u ↦ moduliMetricMatrix vL vR (x u) (φ u) r s) l
      (𝓝 (moduliMetricCollapseLimit a₀ c wLim dLim r s)) := by
  have hxx : ∀ a : Fin N,
      Tendsto (fun u ↦ segWidth (x u) a * segSlope vL vR (x u) (φ u) a ^ 2) l
        (𝓝 (if a = a₀ then c else dLim a ^ 2 / wLim a)) := fun a ↦ by
    split_ifs with ha
    · subst ha
      refine hratio.congr' ?_
      filter_upwards [hw_ne] with u hu
      rw [segSlope_def]
      exact (moduliMetricXX_segWeight_eq_of_sq_div hu rfl).2.2.symm
    · obtain ⟨hw_lim_ne, hw_lim⟩ := hw_other a ha
      have hw_ev : ∀ᶠ u in l, segWidth (x u) a ≠ 0 := hw_lim.eventually_ne hw_lim_ne
      refine (((hd_other a ha).pow 2).div hw_lim hw_lim_ne).congr' ?_
      filter_upwards [hw_ev] with u hu
      rw [segSlope_def]
      exact (moduliMetricXX_segWeight_eq_of_sq_div hu rfl).2.2.symm
  have hxphi : ∀ a : Fin N,
      Tendsto (fun u ↦ -(segWidth (x u) a * segSlope vL vR (x u) (φ u) a)) l
        (𝓝 (if a = a₀ then 0 else -dLim a)) := fun a ↦ by
    split_ifs with ha
    · subst ha
      have hd_neg : Tendsto (fun u ↦ -segJump vL vR (φ u) a) l (𝓝 0) := by simpa using hd0.neg
      refine hd_neg.congr' ?_
      filter_upwards [hw_ne] with u hu
      rw [segSlope_def, mul_div_cancel₀ _ hu]
    · obtain ⟨hw_lim_ne, hw_lim⟩ := hw_other a ha
      refine (hd_other a ha).neg.congr' ?_
      filter_upwards [hw_lim.eventually_ne hw_lim_ne] with u hu
      rw [segSlope_def, mul_div_cancel₀ _ hu]
  have hphiphi : ∀ a : Fin N,
      Tendsto (fun u ↦ segWidth (x u) a) l (𝓝 (if a = a₀ then 0 else wLim a)) := fun a ↦ by
    split_ifs with ha
    · subst ha; exact hw0
    · exact (hw_other a ha).2
  rcases r with i | b <;> rcases s with j | d
  · simp_rw [moduliMetricMatrix_inl_inl, moduliMetricXX_def, ← moduliMetricSegStencil_def]
    rw [moduliMetricCollapseLimit_def, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
    exact tendsto_sum_fin Finset.univ fun a _ ↦ (hxx a).mul_const (moduliMetricSegStencil a i j)
  · simp_rw [moduliMetricMatrix_inl_inr, moduliMetricXPhiExt_def, ← moduliMetricSegStencil_def]
    rw [moduliMetricCollapseLimit_def, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
    exact tendsto_sum_fin Finset.univ fun a _ ↦
      (hxphi a).mul_const (moduliMetricSegStencil a i (interiorJointIdx d))
  · simp_rw [moduliMetricMatrix_inr_inl, moduliMetricXPhiExt_def, ← moduliMetricSegStencil_def]
    rw [moduliMetricCollapseLimit_def, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
    exact tendsto_sum_fin Finset.univ fun a _ ↦
      (hxphi a).mul_const (moduliMetricSegStencil a j (interiorJointIdx b))
  · simp_rw [moduliMetricMatrix_inr_inr, moduliMetricPhiPhiExt_def, ← moduliMetricSegStencil_def]
    rw [moduliMetricCollapseLimit_def, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    exact tendsto_sum_fin Finset.univ fun a _ ↦
      (hphiphi a).mul_const (moduliMetricSegStencil a (interiorJointIdx b) (interiorJointIdx d))

/-- Specialization of `tendsto_moduliMetricMatrix_collapse` when the parabolic ratio
`(Δφ_{a₀})^2 / Δx_{a₀} = c` holds identically along the collapsing family. -/
theorem tendsto_moduliMetricMatrix_collapse_of_fixed_ratio {ι : Type*} {l : Filter ι} {N : ℕ}
    (vL vR : ℝ) (a₀ : Fin N) (c : ℝ) (wLim dLim : Fin N → ℝ)
    {x : ι → Fin (N + 1) → ℝ} {φ : ι → Fin (N - 1) → ℝ}
    (hw_ne : ∀ u : ι, segWidth (x u) a₀ ≠ 0)
    (hw0 : Tendsto (fun u ↦ segWidth (x u) a₀) l (𝓝 0))
    (hd0 : Tendsto (fun u ↦ segJump vL vR (φ u) a₀) l (𝓝 0))
    (hratio : ∀ u : ι, (segJump vL vR (φ u) a₀) ^ 2 / segWidth (x u) a₀ = c)
    (hw_other : ∀ a : Fin N, a ≠ a₀ →
      wLim a ≠ 0 ∧ Tendsto (fun u ↦ segWidth (x u) a) l (𝓝 (wLim a)))
    (hd_other : ∀ a : Fin N, a ≠ a₀ →
      Tendsto (fun u ↦ segJump vL vR (φ u) a) l (𝓝 (dLim a)))
    (r s : Fin (N + 1) ⊕ Fin (N - 1)) :
    Tendsto (fun u ↦ moduliMetricMatrix vL vR (x u) (φ u) r s) l
      (𝓝 (moduliMetricCollapseLimit a₀ c wLim dLim r s)) :=
  tendsto_moduliMetricMatrix_collapse vL vR a₀ c wLim dLim (Eventually.of_forall hw_ne) hw0 hd0
    ((tendsto_const_nhds (x := c)).congr fun u ↦ (hratio u).symm) hw_other hd_other r s

/-- Concrete `N = 2` geometric parabolic-collapse family `(x ε, φ ε)` for `ε → 0⁺` with
`Δx_0(ε) = ε`, `Δφ_0(ε) = √(c ε)` (`c ≥ 0`), `Δx_1(ε) = 1`, and `(Δφ_0)^2 / Δx_0 = c`, witnessing
non-vacuous convergence of all entries of `moduliMetricMatrix`. -/
theorem tendsto_moduliMetricMatrix_parabolicPath_N2 (vL vR : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (r s : Fin 3 ⊕ Fin 1) :
    let x : ℝ → Fin 3 → ℝ := fun ε i ↦
      if i.1 = 0 then 0 else if i.1 = 1 then ε else 1 + ε
    let φ : ℝ → Fin 1 → ℝ := fun ε _ ↦ vL + Real.sqrt (c * ε)
    Tendsto (fun ε ↦ moduliMetricMatrix (N := 2) vL vR (x ε) (φ ε) r s) (𝓝[>] 0)
      (𝓝 (moduliMetricCollapseLimit (N := 2) 0 c (fun a ↦ if a = 0 then 0 else 1)
        (fun a ↦ if a = 0 then 0 else vR - vL) r s)) := by
  intro x φ
  have hw0_eq : ∀ ε : ℝ, segWidth (N := 2) (x ε) 0 = ε := fun ε ↦ by
    rw [segWidth_def]; dsimp [x]; ring
  have hw1_eq : ∀ ε : ℝ, segWidth (N := 2) (x ε) 1 = 1 := fun ε ↦ by
    rw [segWidth_def]; dsimp [x]; ring
  have hd0_eq : ∀ ε : ℝ, segJump (N := 2) vL vR (φ ε) 0 = Real.sqrt (c * ε) := fun ε ↦ by
    rw [segJump_def, jointPhi_def, jointPhi_def]; dsimp [φ]; ring
  have hd1_eq : ∀ ε : ℝ, segJump (N := 2) vL vR (φ ε) 1 = vR - vL - Real.sqrt (c * ε) :=
    fun ε ↦ by rw [segJump_def, jointPhi_def, jointPhi_def]; dsimp [φ]; ring
  have hw_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), segWidth (N := 2) (x ε) 0 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hw0_eq]
    exact ne_of_gt hε
  have hw0 : Tendsto (fun ε ↦ segWidth (N := 2) (x ε) 0) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [hw0_eq]
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  have hsqrt : Tendsto (fun ε : ℝ ↦ Real.sqrt (c * ε)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ Real.sqrt (c * ε)) :=
      Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hd0 : Tendsto (fun ε ↦ segJump (N := 2) vL vR (φ ε) 0) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [hd0_eq]; exact hsqrt
  have hratio : Tendsto
      (fun ε ↦ (segJump (N := 2) vL vR (φ ε) 0) ^ 2 / segWidth (N := 2) (x ε) 0)
      (𝓝[>] 0) (𝓝 c) := by
    refine (tendsto_const_nhds (x := c)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    rw [hd0_eq, hw0_eq, Real.sq_sqrt (mul_nonneg hc hε_pos.le),
      mul_div_cancel_right₀ c hε_pos.ne']
  refine tendsto_moduliMetricMatrix_collapse vL vR 0 c _ _ hw_ne hw0 hd0 hratio
    (fun a ha ↦ ?_) (fun a ha ↦ ?_) r s
  · have ha1 : a = 1 := by
      ext; have := a.isLt; have : a.1 ≠ 0 := fun h ↦ ha (Fin.ext h); omega
    subst ha1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    refine ⟨one_ne_zero, ?_⟩
    simp_rw [hw1_eq]
    exact tendsto_const_nhds
  · have ha1 : a = 1 := by
      ext; have := a.isLt; have : a.1 ≠ 0 := fun h ↦ ha (Fin.ext h); omega
    subst ha1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    simp_rw [hd1_eq]
    simpa using (tendsto_const_nhds (x := vR - vL)).sub hsqrt

end ModuliMetricCollapse

end
end Papers.arxiv_2202_05675
