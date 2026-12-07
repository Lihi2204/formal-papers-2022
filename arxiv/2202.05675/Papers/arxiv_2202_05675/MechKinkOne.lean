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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2202_05675.Dynamics
public import Papers.arxiv_2202_05675.DynamicsEnergy
public import Papers.arxiv_2202_05675.FieldTheory
public import Papers.arxiv_2202_05675.MechLagrangian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The `N = 1` Mech-Kink: Reduced Dynamics, BPS CCM Isomorphism, and Lorentz Contraction

Formalization in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of the `N = 1` topological mech-kink from Section III.A of Filip Blaschke and Ondřej Nicolas
Karpíšek, *"Mechanization of scalar field theory in 1+1 dimensions"* (`arXiv:2202.05675v2`):

1. **Reduced `N = 1` Lagrangian, EOMs, and conserved charges**: `mechKinkOneLagrangian`,
   `mechKinkOneEnergy`, and `mechKinkOneMomentum` in terms of width `w = x_1 - x_0` and center
   `x̄ = (x_0 + x_1) / 2`, agreement with `mechLagrangian`, `mechEnergy`, and `mechMomentum` for
   `N = 1`, `φ⁴` average `κ = 4 / 15` (`kappa_phi4_eq`), and equivalence of `MechEulerLagrange`
   with the reduced `(w, x̄)` ODEs (`mechEulerLagrange_N1_iff`).
2. **Static `N = 1` mech-kink**: rest mass `mechKinkStaticMass` (`m_K = (v_R - v_L) √(2 κ)`),
   equilibrium width `mechKinkStaticWidth` (`R_K = (v_R - v_L) / √(2 κ)`), EOM satisfaction
   (`mechKinkStatic_is_eom`), energy `m_K` (`mechKinkStatic_energy_eq`), `totalMass` identity
   (`mechKinkStatic_totalMass_eq`), positive-width uniqueness, and `φ⁴` values.
3. **Exact isomorphism to the relativistic BPS kink CCM**: second spatial moment
   `mechKinkSecondMoment`, integral `integral_mechFieldDeriv_sq_mul_sq_N1`, exact identity
   `mechKinkOneLagrangian_eq_bpsCCM` under `w = R_K / b`, `x̄ = a`, universal scaling-modulus
   reduction (`integral_scalingAnsatz_lagrangian`), and `φ⁴` values `q_M = √(5 / 6)` and
   `ω_M^2 = m_K / q_M = 8 / 5`.
4. **Moving `N = 1` mech-kink and Lorentz contraction**: exact EOM solution at `|v| < 1` with
   Lorentz-contracted width `w_v = R_K √(1 - v^2)` (`mechKinkMoving_is_eom`), relativistic
   energy `m_K / √(1 - v^2)` (`mechKinkMoving_energy_eq`), momentum `m_K v / √(1 - v^2)`
   (`mechKinkMoving_momentum_eq`), and mass-shell relation `E_K^2 - P_K^2 = m_K^2`.

## Source correspondence

- `master2.tex` (`arXiv:2202.05675v2`), Section III.A
  (, lines 442–516 and line 523).

## Formalization Notes

None in the equations formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

noncomputable section

open Filter MeasureTheory Set Topology

/-! ### 1. Reduced `N = 1` Mech-Kink Lagrangian, EOMs, and Conserved Quantities -/

section ReducedN1

/-- Reduced `N = 1` mech-kink Lagrangian
`(Δφ ^ 2 / (24 * w)) * (wdot ^ 2 - 12 + 12 * xbardot ^ 2) - κ * w`
in terms of field jump `Δφ = v_R - v_L`, potential average `κ`, segment width `w = Δx_0`,
width velocity `wdot = Δẋ_0`, and center velocity `xbardot = x̄̇`. -/
def mechKinkOneLagrangian (Δφ κ w wdot xbardot : ℝ) : ℝ :=
  (Δφ ^ 2 / (24 * w)) * (wdot ^ 2 - 12 + 12 * xbardot ^ 2) - κ * w

/-- Definitional unfolding lemma for `mechKinkOneLagrangian`. -/
theorem mechKinkOneLagrangian_def (Δφ κ w wdot xbardot : ℝ) :
    mechKinkOneLagrangian Δφ κ w wdot xbardot =
      (Δφ ^ 2 / (24 * w)) * (wdot ^ 2 - 12 + 12 * xbardot ^ 2) - κ * w := rfl

/-- Reduced `N = 1` mech-kink conserved energy
`(Δφ ^ 2 / (24 * w)) * (wdot ^ 2 + 12 + 12 * xbardot ^ 2) + κ * w`. -/
def mechKinkOneEnergy (Δφ κ w wdot xbardot : ℝ) : ℝ :=
  (Δφ ^ 2 / (24 * w)) * (wdot ^ 2 + 12 + 12 * xbardot ^ 2) + κ * w

/-- Definitional unfolding lemma for `mechKinkOneEnergy`. -/
theorem mechKinkOneEnergy_def (Δφ κ w wdot xbardot : ℝ) :
    mechKinkOneEnergy Δφ κ w wdot xbardot =
      (Δφ ^ 2 / (24 * w)) * (wdot ^ 2 + 12 + 12 * xbardot ^ 2) + κ * w := rfl

/-- Reduced `N = 1` mech-kink conserved canonical momentum `(Δφ ^ 2 / w) * xbardot`. -/
def mechKinkOneMomentum (Δφ w xbardot : ℝ) : ℝ :=
  (Δφ ^ 2 / w) * xbardot

/-- Definitional unfolding lemma for `mechKinkOneMomentum`. -/
theorem mechKinkOneMomentum_def (Δφ w xbardot : ℝ) :
    mechKinkOneMomentum Δφ w xbardot = (Δφ ^ 2 / w) * xbardot := rfl

/-- Integral representation of the constant `κ = (1 / (vR - vL)) ∫_{vL}^{vR} V(ξ) dξ`
for any continuous potential `V` with primitive `Vcal` and distinct vacua `vL ≠ vR`. -/
theorem potentialSlopeAvg_eq_div_intervalIntegral {V Vcal : ℝ → ℝ}
    (hV_cont : Continuous V) (hVcal : ∀ ξ : ℝ, HasDerivAt Vcal (V ξ) ξ)
    {vL vR : ℝ} (hv : vL ≠ vR) :
    potentialSlopeAvg V Vcal vL vR =
      (1 / (vR - vL)) * ∫ ξ in vL..vR, V ξ := by
  rw [potentialSlopeAvg_of_ne V Vcal hv.symm,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hVcal ξ)
      (hV_cont.intervalIntegrable vL vR)]
  ring

/-- For the `φ⁴` double-well potential `V(φ) = (1 / 2)(1 - φ^2)^2` with vacua `v_L = -1` and
`v_R = 1`, the average potential constant equals `κ = 4 / 15`. -/
theorem kappa_phi4_eq :
    potentialSlopeAvg phi4Potential phi4Primitive (-1) 1 = 4 / 15 := by
  rw [potentialSlopeAvg_of_ne phi4Potential phi4Primitive (by norm_num),
    phi4Primitive_one_sub_neg_one]
  norm_num

private lemma jointPhi_N1_castSucc (vL vR : ℝ) :
    jointPhi 1 vL vR ![] (0 : Fin 1).castSucc = vL := jointPhi_zero 1 vL vR ![]

private lemma jointPhi_N1_succ (vL vR : ℝ) :
    jointPhi 1 vL vR ![] (0 : Fin 1).succ = vR := jointPhi_last (N := 1) le_rfl vL vR ![]

private lemma jointPhiDot_N1_castSucc :
    jointPhiDot 1 ![] (0 : Fin 1).castSucc = 0 := jointPhiDot_zero 1 ![]

private lemma jointPhiDot_N1_succ :
    jointPhiDot 1 ![] (0 : Fin 1).succ = 0 := jointPhiDot_last (N := 1) le_rfl ![]

private lemma segWidth_N1_zero (x : Fin 2 → ℝ) :
    segWidth x (0 : Fin 1) = x 1 - x 0 := segWidth_def x 0

private lemma segJump_N1_zero (vL vR : ℝ) :
    segJump vL vR ![] (0 : Fin 1) = vR - vL := by
  rw [segJump_def, jointPhi_N1_succ, jointPhi_N1_castSucc]

private lemma segSlope_N1_zero (vL vR : ℝ) (x : Fin 2 → ℝ) :
    segSlope vL vR x ![] (0 : Fin 1) = (vR - vL) / (x 1 - x 0) := by
  rw [segSlope_def, segJump_N1_zero, segWidth_N1_zero]

private lemma segVelTraceA_N1_zero (vL vR : ℝ) (x xdot : Fin 2 → ℝ) :
    segVelTraceA vL vR x xdot ![] ![] (0 : Fin 1) =
      -((vR - vL) / (x 1 - x 0)) * xdot 1 := by
  rw [segVelTraceA_def, jointPhiDot_N1_succ, segSlope_N1_zero]
  change 0 - ((vR - vL) / (x 1 - x 0)) * xdot 1 = -((vR - vL) / (x 1 - x 0)) * xdot 1; ring

private lemma segVelTraceB_N1_zero (vL vR : ℝ) (x xdot : Fin 2 → ℝ) :
    segVelTraceB vL vR x xdot ![] ![] (0 : Fin 1) =
      -((vR - vL) / (x 1 - x 0)) * xdot 0 := by
  rw [segVelTraceB_def, jointPhiDot_N1_castSucc, segSlope_N1_zero]
  change 0 - ((vR - vL) / (x 1 - x 0)) * xdot 0 = -((vR - vL) / (x 1 - x 0)) * xdot 0; ring

/-- Closed-form reduction of `mechLagrangian` for `N = 1` in terms of `w = x 1 - x 0`,
`wdot = xdot 1 - xdot 0`, and `xbardot = (xdot 0 + xdot 1) / 2`. -/
theorem mechLagrangian_N1_eq (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin 2 → ℝ) :
    mechLagrangian V Vcal vL vR x xdot ![] ![] =
      mechKinkOneLagrangian (vR - vL) (potentialSlopeAvg V Vcal vL vR)
        (x 1 - x 0) (xdot 1 - xdot 0) ((xdot 0 + xdot 1) / 2) := by
  rw [mechLagrangian_def, mechKineticEnergy_eq_traceForm, mechGradientEnergy_def,
    mechPotentialEnergy_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
    segWidth_N1_zero, segSlope_N1_zero, segVelTraceA_N1_zero, segVelTraceB_N1_zero,
    jointPhi_N1_castSucc, jointPhi_N1_succ, mechKinkOneLagrangian_def]
  by_cases hw : x 1 - x 0 = 0
  · simp [hw]
  · field_simp [hw]; ring

/-- Closed-form reduction of `mechEnergy` for `N = 1` in terms of `w = x 1 - x 0`,
`wdot = xdot 1 - xdot 0`, and `xbardot = (xdot 0 + xdot 1) / 2`. -/
theorem mechEnergy_N1_eq (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin 2 → ℝ) :
    mechEnergy V Vcal vL vR x xdot ![] ![] =
      mechKinkOneEnergy (vR - vL) (potentialSlopeAvg V Vcal vL vR)
        (x 1 - x 0) (xdot 1 - xdot 0) ((xdot 0 + xdot 1) / 2) := by
  rw [mechEnergy_def, mechKineticEnergy_eq_traceForm, mechGradientEnergy_def,
    mechPotentialEnergy_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
    segWidth_N1_zero, segSlope_N1_zero, segVelTraceA_N1_zero, segVelTraceB_N1_zero,
    jointPhi_N1_castSucc, jointPhi_N1_succ, mechKinkOneEnergy_def]
  by_cases hw : x 1 - x 0 = 0
  · simp [hw]
  · field_simp [hw]; ring

/-- Closed-form reduction of `mechMomentum` for `N = 1` in terms of `w = x 1 - x 0` and
`xbardot = (xdot 0 + xdot 1) / 2`. -/
theorem mechMomentum_N1_eq (vL vR : ℝ) (x xdot : Fin 2 → ℝ) :
    mechMomentum vL vR x xdot ![] ![] =
      mechKinkOneMomentum (vR - vL) (x 1 - x 0) ((xdot 0 + xdot 1) / 2) := by
  rw [mechMomentum_def, Fin.sum_univ_one, mechSegMomentum_def, segAvgVel_def,
    segJump_N1_zero, segVelTraceA_N1_zero, segVelTraceB_N1_zero, mechKinkOneMomentum_def]
  by_cases hw : x 1 - x 0 = 0
  · simp [hw]
  · field_simp [hw]; ring

private lemma mechJointMomentumX_N1_zero (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin 2 → ℝ} (hx : x 0 < x 1) (xdot : Fin 2 → ℝ) :
    mechJointMomentumX V Vcal vL vR x xdot ![] ![] 0 =
      ((vR - vL) ^ 2 / (6 * (x 1 - x 0))) * (xdot 1 + 2 * xdot 0) := by
  have hw : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr hx.ne'
  rw [mechJointMomentumX_eq_sum, Fin.sum_univ_one, segWidth_N1_zero, segSlope_N1_zero,
    segVelTraceA_N1_zero, segVelTraceB_N1_zero]
  have hs : ((0 : Fin 1).succ = (0 : Fin 2)) = False := by decide
  have hc : ((0 : Fin 1).castSucc = (0 : Fin 2)) = True := by decide
  simp only [hs, hc, ↓reduceIte, zero_mul, one_mul, zero_add]
  field_simp [hw]; ring

private lemma mechJointMomentumX_N1_one (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin 2 → ℝ} (hx : x 0 < x 1) (xdot : Fin 2 → ℝ) :
    mechJointMomentumX V Vcal vL vR x xdot ![] ![] 1 =
      ((vR - vL) ^ 2 / (6 * (x 1 - x 0))) * (2 * xdot 1 + xdot 0) := by
  have hw : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr hx.ne'
  rw [mechJointMomentumX_eq_sum, Fin.sum_univ_one, segWidth_N1_zero, segSlope_N1_zero,
    segVelTraceA_N1_zero, segVelTraceB_N1_zero]
  have hs : ((0 : Fin 1).succ = (1 : Fin 2)) = True := by decide
  have hc : ((0 : Fin 1).castSucc = (1 : Fin 2)) = False := by decide
  simp only [hs, hc, ↓reduceIte, one_mul, zero_mul, add_zero]
  field_simp [hw]; ring

private lemma segLagDerivW_N1_eq (V Vcal : ℝ → ℝ) (vL vR yA yB w : ℝ) (hw : w ≠ 0) :
    segLagDerivW V Vcal yA yB 0 0 vL vR w =
      -((vR - vL) ^ 2 / (24 * w ^ 2)) *
        ((yA - yB) ^ 2 - 12 + 12 * ((yB + yA) / 2) ^ 2) -
        potentialSlopeAvg V Vcal vL vR := by
  rw [segLagDerivW_def]; field_simp [hw]; ring

private lemma mechJointForceX_N1 (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin 2 → ℝ} (hx : x 0 < x 1) (xdot : Fin 2 → ℝ) (i : Fin 2) :
    mechJointForceX V Vcal vL vR x xdot ![] ![] i =
      (if i = 0 then -1 else 1) *
        (-((vR - vL) ^ 2 / (24 * (x 1 - x 0) ^ 2)) *
          ((xdot 1 - xdot 0) ^ 2 - 12 + 12 * ((xdot 0 + xdot 1) / 2) ^ 2) -
          potentialSlopeAvg V Vcal vL vR) := by
  have hw : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hx_ne : ∀ a : Fin 1, segWidth x a ≠ 0 := fun a ↦ by
    rw [Subsingleton.elim a 0, segWidth_N1_zero]; exact hw
  rw [mechJointForceX_eq_derivW V Vcal vL vR hx_ne, Fin.sum_univ_one, segWidth_N1_zero,
    jointPhi_N1_castSucc, jointPhi_N1_succ, jointPhiDot_N1_castSucc, jointPhiDot_N1_succ]
  change ((if (0 : Fin 1).succ = i then 1 else 0) -
      (if (0 : Fin 1).castSucc = i then 1 else 0)) *
      segLagDerivW V Vcal (xdot 1) (xdot 0) 0 0 vL vR (x 1 - x 0) = _
  rw [segLagDerivW_N1_eq V Vcal vL vR (xdot 1) (xdot 0) (x 1 - x 0) hw]
  fin_cases i <;> simp

/-- **Equivalence of `MechEulerLagrange` for `N = 1` with the reduced `(w, x̄)` ODE system**:
for any differentiable joint trajectory `x : ℝ → Fin 2 → ℝ` with `x t 0 < x t 1`,
`MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![])` holds if and only if `w(t) = x_1(t) - x_0(t)`
and `x̄(t) = (x_0(t) + x_1(t)) / 2` satisfy
`d/dt ((Δφ^2 ẇ) / (12 w)) = -(Δφ^2 / (24 w^2)) (ẇ^2 - 12 + 12 x̄̇^2) - κ` and
`d/dt ((Δφ^2 x̄̇) / w) = 0`. -/
theorem mechEulerLagrange_N1_iff (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : ℝ → Fin 2 → ℝ} (hx_diff : ∀ i : Fin 2, Differentiable ℝ (fun t ↦ x t i))
    (hx_lt : ∀ t : ℝ, x t 0 < x t 1) :
    let w : ℝ → ℝ := fun t ↦ x t 1 - x t 0
    let xbar : ℝ → ℝ := fun t ↦ (x t 0 + x t 1) / 2
    let Δφ : ℝ := vR - vL
    let κ : ℝ := potentialSlopeAvg V Vcal vL vR
    MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![]) ↔
      (∀ t : ℝ, HasDerivAt (fun s ↦ (Δφ ^ 2 * deriv w s) / (12 * w s))
        (-(Δφ ^ 2 / (24 * w t ^ 2)) * (deriv w t ^ 2 - 12 + 12 * deriv xbar t ^ 2) - κ) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ (Δφ ^ 2 * deriv xbar s) / w s) 0 t) := by
  intro w xbar Δφ κ
  let xdot : ℝ → Fin 2 → ℝ := fun s j ↦ deriv (fun τ ↦ x τ j) s
  have hpd : ∀ s : ℝ,
      (fun b : Fin (1 - 1) ↦ deriv (fun _ : ℝ ↦ (![] : Fin (1 - 1) → ℝ) b) s) = ![] :=
    fun _ ↦ funext fun b ↦ Fin.elim0 b
  have hdw : ∀ s : ℝ, deriv w s = xdot s 1 - xdot s 0 := fun s ↦
    ((hx_diff 1 s).hasDerivAt.sub (hx_diff 0 s).hasDerivAt).deriv
  have hdxbar : ∀ s : ℝ, deriv xbar s = (xdot s 0 + xdot s 1) / 2 := fun s ↦
    (((hx_diff 0 s).hasDerivAt.add (hx_diff 1 s).hasDerivAt).div_const 2).deriv
  let p0 : ℝ → ℝ := fun s ↦ mechJointMomentumX V Vcal vL vR (x s) (xdot s) ![] ![] 0
  let p1 : ℝ → ℝ := fun s ↦ mechJointMomentumX V Vcal vL vR (x s) (xdot s) ![] ![] 1
  let Fw : ℝ → ℝ := fun t ↦
    -(Δφ ^ 2 / (24 * w t ^ 2)) * (deriv w t ^ 2 - 12 + 12 * deriv xbar t ^ 2) - κ
  have hp_diff : ∀ s : ℝ, (p1 s - p0 s) / 2 = (Δφ ^ 2 * deriv w s) / (12 * w s) := fun s ↦ by
    have hw0 : w s ≠ 0 := sub_ne_zero.mpr (hx_lt s).ne'
    dsimp only [p0, p1, w, Δφ]
    rw [mechJointMomentumX_N1_zero V Vcal vL vR (hx_lt s),
      mechJointMomentumX_N1_one V Vcal vL vR (hx_lt s), hdw s]
    field_simp [hw0]; ring
  have hp_sum : ∀ s : ℝ, p1 s + p0 s = (Δφ ^ 2 * deriv xbar s) / w s := fun s ↦ by
    have hw0 : w s ≠ 0 := sub_ne_zero.mpr (hx_lt s).ne'
    dsimp only [p0, p1, w, Δφ]
    rw [mechJointMomentumX_N1_zero V Vcal vL vR (hx_lt s),
      mechJointMomentumX_N1_one V Vcal vL vR (hx_lt s), hdxbar s]
    field_simp [hw0]; ring
  have hF0 : ∀ t : ℝ, mechJointForceX V Vcal vL vR (x t) (xdot t) ![] ![] 0 = -Fw t := fun t ↦ by
    rw [mechJointForceX_N1 V Vcal vL vR (hx_lt t) (xdot t) 0]
    dsimp only [Fw, w, Δφ, κ]; rw [hdw t, hdxbar t]; simp
  have hF1 : ∀ t : ℝ, mechJointForceX V Vcal vL vR (x t) (xdot t) ![] ![] 1 = Fw t := fun t ↦ by
    rw [mechJointForceX_N1 V Vcal vL vR (hx_lt t) (xdot t) 1]
    dsimp only [Fw, w, Δφ, κ]; rw [hdw t, hdxbar t]; simp
  constructor
  · intro heom
    have hd0 : ∀ t : ℝ, HasDerivAt p0 (-Fw t) t := fun t ↦ by
      have h := heom.1 t 0; simp_rw [hpd] at h; rwa [hF0 t] at h
    have hd1 : ∀ t : ℝ, HasDerivAt p1 (Fw t) t := fun t ↦ by
      have h := heom.1 t 1; simp_rw [hpd] at h; rwa [hF1 t] at h
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · exact (((hd1 t).sub (hd0 t)).div_const 2).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (hp_diff s).symm) |>.congr_deriv (by ring)
    · exact ((hd1 t).add (hd0 t)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (hp_sum s).symm) |>.congr_deriv (by ring)
  · rintro ⟨hd_w, hd_cm⟩
    refine ⟨fun t i ↦ ?_, fun _ b ↦ Fin.elim0 b⟩
    simp_rw [hpd]
    have hdw' : HasDerivAt (fun s ↦ (p1 s - p0 s) / 2) (Fw t) t :=
      (hd_w t).congr_of_eventuallyEq (Eventually.of_forall hp_diff)
    have hdcm' : HasDerivAt (fun s ↦ p1 s + p0 s) 0 t :=
      (hd_cm t).congr_of_eventuallyEq (Eventually.of_forall hp_sum)
    fin_cases i
    · change HasDerivAt p0 (mechJointForceX V Vcal vL vR (x t) (xdot t) ![] ![] 0) t
      rw [hF0 t]
      exact ((hdcm'.div_const 2).sub hdw').congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp; ring) |>.congr_deriv (by ring)
    · change HasDerivAt p1 (mechJointForceX V Vcal vL vR (x t) (xdot t) ![] ![] 1) t
      rw [hF1 t]
      exact ((hdcm'.div_const 2).add hdw').congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp; ring) |>.congr_deriv (by ring)

/-- Conservation of `mechKinkOneMomentum` along any differentiable `N = 1` mech-kink solution of
`MechEulerLagrange` with `x t 0 < x t 1`. -/
theorem mechKinkOneMomentum_conserved (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : ℝ → Fin 2 → ℝ} (hx_diff : ∀ i : Fin 2, Differentiable ℝ (fun t ↦ x t i))
    (hx_lt : ∀ t : ℝ, x t 0 < x t 1)
    (heom : MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![])) (t : ℝ) :
    mechKinkOneMomentum (vR - vL) (x t 1 - x t 0)
      (deriv (fun s ↦ (x s 0 + x s 1) / 2) t) =
    mechKinkOneMomentum (vR - vL) (x 0 1 - x 0 0)
      (deriv (fun s ↦ (x s 0 + x s 1) / 2) 0) := by
  have hx_ne : ∀ (s : ℝ) (a : Fin 1), segWidth (x s) a ≠ 0 := fun s a ↦ by
    rw [Subsingleton.elim a 0, segWidth_N1_zero]; exact sub_ne_zero.mpr (hx_lt s).ne'
  have hcons := mechMomentum_conserved V Vcal vL vR hx_ne heom t
  have hpd : ∀ s : ℝ,
      (fun b : Fin (1 - 1) ↦ deriv (fun _ : ℝ ↦ (![] : Fin (1 - 1) → ℝ) b) s) = ![] :=
    fun _ ↦ funext fun b ↦ Fin.elim0 b
  simp_rw [hpd, mechMomentum_N1_eq] at hcons
  have hdxbar : ∀ s : ℝ,
      deriv (fun τ ↦ (x τ 0 + x τ 1) / 2) s =
        (deriv (fun τ ↦ x τ 0) s + deriv (fun τ ↦ x τ 1) s) / 2 := fun s ↦
    (((hx_diff 0 s).hasDerivAt.add (hx_diff 1 s).hasDerivAt).div_const 2).deriv
  rw [hdxbar t, hdxbar 0]; exact hcons

/-- Conservation of `mechKinkOneEnergy` along any `C²` `N = 1` mech-kink solution of
`MechEulerLagrange` with `x t 0 < x t 1` for a `C¹` potential `V` with primitive `Vcal`. -/
theorem mechKinkOneEnergy_conserved {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (vL vR : ℝ)
    {x : ℝ → Fin 2 → ℝ} (hx_diff : ∀ i : Fin 2, Differentiable ℝ (fun t ↦ x t i))
    (hxdot_diff : ∀ i : Fin 2, Differentiable ℝ (fun t ↦ deriv (fun σ ↦ x σ i) t))
    (hx_lt : ∀ t : ℝ, x t 0 < x t 1)
    (heom : MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![])) (t : ℝ) :
    mechKinkOneEnergy (vR - vL) (potentialSlopeAvg V Vcal vL vR) (x t 1 - x t 0)
      (deriv (fun s ↦ x s 1 - x s 0) t) (deriv (fun s ↦ (x s 0 + x s 1) / 2) t) =
    mechKinkOneEnergy (vR - vL) (potentialSlopeAvg V Vcal vL vR) (x 0 1 - x 0 0)
      (deriv (fun s ↦ x s 1 - x s 0) 0) (deriv (fun s ↦ (x s 0 + x s 1) / 2) 0) := by
  have hx_ne : ∀ (s : ℝ) (a : Fin 1), segWidth (x s) a ≠ 0 := fun s a ↦ by
    rw [Subsingleton.elim a 0, segWidth_N1_zero]; exact sub_ne_zero.mpr (hx_lt s).ne'
  have hcons := mechEnergy_conserved hV_c1 hVcal vL vR hx_ne
    (fun i s ↦ hx_diff i s) (fun b ↦ Fin.elim0 b)
    (fun i s ↦ hxdot_diff i s) (fun b ↦ Fin.elim0 b) heom t
  have hpd : ∀ s : ℝ,
      (fun b : Fin (1 - 1) ↦ deriv (fun _ : ℝ ↦ (![] : Fin (1 - 1) → ℝ) b) s) = ![] :=
    fun _ ↦ funext fun b ↦ Fin.elim0 b
  simp_rw [hpd, mechEnergy_N1_eq] at hcons
  have hdw : ∀ s : ℝ,
      deriv (fun τ ↦ x τ 1 - x τ 0) s = deriv (fun τ ↦ x τ 1) s - deriv (fun τ ↦ x τ 0) s :=
    fun s ↦ ((hx_diff 1 s).hasDerivAt.sub (hx_diff 0 s).hasDerivAt).deriv
  have hdxbar : ∀ s : ℝ,
      deriv (fun τ ↦ (x τ 0 + x τ 1) / 2) s =
        (deriv (fun τ ↦ x τ 0) s + deriv (fun τ ↦ x τ 1) s) / 2 := fun s ↦
    (((hx_diff 0 s).hasDerivAt.add (hx_diff 1 s).hasDerivAt).div_const 2).deriv
  rw [hdw t, hdxbar t, hdw 0, hdxbar 0]; exact hcons

end ReducedN1

/-! ### 2. Static `N = 1` Mech-Kink: Mass, Width, Total Mass, and `φ⁴` Values -/

section StaticMechKink

/-- Static `N = 1` mech-kink rest mass `m_K = (v_R - v_L) √(2 κ)`. -/
def mechKinkStaticMass (vL vR κ : ℝ) : ℝ :=
  (vR - vL) * Real.sqrt (2 * κ)

/-- Definitional unfolding lemma for `mechKinkStaticMass`. -/
theorem mechKinkStaticMass_def (vL vR κ : ℝ) :
    mechKinkStaticMass vL vR κ = (vR - vL) * Real.sqrt (2 * κ) := rfl

/-- Static `N = 1` mech-kink equilibrium width `R_K = (v_R - v_L) / √(2 κ)`. -/
def mechKinkStaticWidth (vL vR κ : ℝ) : ℝ :=
  (vR - vL) / Real.sqrt (2 * κ)

/-- Definitional unfolding lemma for `mechKinkStaticWidth`. -/
theorem mechKinkStaticWidth_def (vL vR κ : ℝ) :
    mechKinkStaticWidth vL vR κ = (vR - vL) / Real.sqrt (2 * κ) := rfl

/-- Positivity of `mechKinkStaticMass` for `vL < vR` and `0 < κ`. -/
theorem mechKinkStaticMass_pos {vL vR κ : ℝ} (hv : vL < vR) (hκ : 0 < κ) :
    0 < mechKinkStaticMass vL vR κ := by
  rw [mechKinkStaticMass_def]
  exact mul_pos (sub_pos.mpr hv) (Real.sqrt_pos.mpr (by linarith))

/-- Positivity of `mechKinkStaticWidth` for `vL < vR` and `0 < κ`. -/
theorem mechKinkStaticWidth_pos {vL vR κ : ℝ} (hv : vL < vR) (hκ : 0 < κ) :
    0 < mechKinkStaticWidth vL vR κ := by
  rw [mechKinkStaticWidth_def]
  exact div_pos (sub_pos.mpr hv) (Real.sqrt_pos.mpr (by linarith))

/-- Product identity `m_K * R_K = (vR - vL) ^ 2` for `0 < κ`. -/
theorem mechKinkStaticMass_mul_width (vL vR : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    mechKinkStaticMass vL vR κ * mechKinkStaticWidth vL vR κ = (vR - vL) ^ 2 := by
  have hsq : Real.sqrt (2 * κ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
  rw [mechKinkStaticMass_def, mechKinkStaticWidth_def]
  field_simp [hsq]

/-- Ratio identity `m_K / R_K = 2 * κ` for `vL ≠ vR` and `0 ≤ κ`. -/
theorem mechKinkStaticMass_div_width {vL vR κ : ℝ} (hv : vL ≠ vR) (hκ : 0 < κ) :
    mechKinkStaticMass vL vR κ / mechKinkStaticWidth vL vR κ = 2 * κ := by
  have hsub : vR - vL ≠ 0 := sub_ne_zero.mpr hv.symm
  have hsq_pos : 0 < 2 * κ := by linarith
  have hsq_ne : Real.sqrt (2 * κ) ≠ 0 := Real.sqrt_ne_zero'.mpr hsq_pos
  rw [mechKinkStaticMass_def, mechKinkStaticWidth_def]
  calc ((vR - vL) * Real.sqrt (2 * κ)) / ((vR - vL) / Real.sqrt (2 * κ))
      = Real.sqrt (2 * κ) ^ 2 := by field_simp [hsub, hsq_ne]
    _ = 2 * κ := Real.sq_sqrt hsq_pos.le

/-- Potential-width identity `κ * R_K = m_K / 2` for `0 < κ`. -/
theorem kappa_mul_mechKinkStaticWidth (vL vR : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    κ * mechKinkStaticWidth vL vR κ = mechKinkStaticMass vL vR κ / 2 := by
  have hsq_pos : 0 < 2 * κ := by linarith
  have hsq_ne : Real.sqrt (2 * κ) ≠ 0 := Real.sqrt_ne_zero'.mpr hsq_pos
  rw [mechKinkStaticWidth_def, mechKinkStaticMass_def]
  calc κ * ((vR - vL) / Real.sqrt (2 * κ))
      = (vR - vL) * ((2 * κ) / (2 * Real.sqrt (2 * κ))) := by ring
    _ = (vR - vL) * (Real.sqrt (2 * κ) ^ 2 / (2 * Real.sqrt (2 * κ))) := by
        rw [Real.sq_sqrt hsq_pos.le]
    _ = (vR - vL) * Real.sqrt (2 * κ) / 2 := by field_simp [hsq_ne]

/-- **Static `N = 1` mech-kink solves the Euler–Lagrange equations**: for `vL < vR` and `0 < κ`,
the constant joint configuration `x_0 = x₀ - R_K / 2`, `x_1 = x₀ + R_K / 2` satisfies
`MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![])`. -/
theorem mechKinkStatic_is_eom (V Vcal : ℝ → ℝ) {vL vR : ℝ} (hv : vL < vR)
    (hκ : 0 < potentialSlopeAvg V Vcal vL vR) (x₀ : ℝ) :
    let R_K := mechKinkStaticWidth vL vR (potentialSlopeAvg V Vcal vL vR)
    let x : ℝ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then x₀ - R_K / 2 else x₀ + R_K / 2
    MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![]) := by
  intro R_K x
  have hR_pos : 0 < R_K := mechKinkStaticWidth_pos hv hκ
  have hx_diff : ∀ i : Fin 2, Differentiable ℝ (fun t ↦ x t i) := fun i ↦ by
    fin_cases i <;> exact differentiable_const _
  have hx_lt : ∀ t : ℝ, x t 0 < x t 1 := fun _ ↦ by
    change x₀ - R_K / 2 < x₀ + R_K / 2; linarith
  refine (mechEulerLagrange_N1_iff V Vcal vL vR hx_diff hx_lt).mpr ?_
  dsimp only
  have hw_at : ∀ s : ℝ, x s 1 - x s 0 = R_K := fun _ ↦ by
    change (x₀ + R_K / 2) - (x₀ - R_K / 2) = R_K; ring
  have hxbar_at : ∀ s : ℝ, (x s 0 + x s 1) / 2 = x₀ := fun _ ↦ by
    change ((x₀ - R_K / 2) + (x₀ + R_K / 2)) / 2 = x₀; ring
  simp_rw [hw_at, hxbar_at, deriv_const, mul_zero, zero_div]
  refine ⟨fun t ↦ ?_, fun t ↦ hasDerivAt_const t 0⟩
  refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
  have hR2 : R_K ^ 2 = (vR - vL) ^ 2 / (2 * potentialSlopeAvg V Vcal vL vR) := by
    dsimp only [R_K]; rw [mechKinkStaticWidth_def, div_pow, Real.sq_sqrt (by linarith)]
  rw [hR2]; field_simp [hκ.ne', sub_ne_zero.mpr hv.ne']; ring

/-- Reduced static `N = 1` mech-kink energy at equilibrium width `R_K` equals `m_K`. -/
theorem mechKinkOneEnergy_static_eq {vL vR κ : ℝ} (hv : vL < vR) (hκ : 0 < κ) :
    mechKinkOneEnergy (vR - vL) κ (mechKinkStaticWidth vL vR κ) 0 0 =
      mechKinkStaticMass vL vR κ := by
  have hR_ne : mechKinkStaticWidth vL vR κ ≠ 0 := (mechKinkStaticWidth_pos hv hκ).ne'
  rw [mechKinkOneEnergy_def, ← mechKinkStaticMass_mul_width vL vR hκ,
    kappa_mul_mechKinkStaticWidth vL vR hκ]
  field_simp [hR_ne]; ring

/-- **Static `N = 1` mech-kink energy**: for `vL < vR` and `0 < κ`, any static `N = 1`
configuration of width `x 1 - x 0 = R_K` has `mechEnergy` equal to `m_K`. -/
theorem mechKinkStatic_energy_eq (V Vcal : ℝ → ℝ) {vL vR : ℝ} (hv : vL < vR)
    (hκ : 0 < potentialSlopeAvg V Vcal vL vR) {x : Fin 2 → ℝ}
    (hx : x 1 - x 0 = mechKinkStaticWidth vL vR (potentialSlopeAvg V Vcal vL vR)) :
    mechEnergy V Vcal vL vR x (fun _ ↦ 0) ![] ![] =
      mechKinkStaticMass vL vR (potentialSlopeAvg V Vcal vL vR) := by
  rw [mechEnergy_N1_eq, hx, sub_self, show ((0 : ℝ) + 0) / 2 = 0 by norm_num]
  exact mechKinkOneEnergy_static_eq hv hκ

/-- **Static `N = 1` mech-kink total mass identity (`m_K = M_0 = (Δφ_0)^2 / R_K`)**:
at the static equilibrium width `x 1 - x 0 = R_K`, `totalMass vL vR x ![]` equals `m_K`. -/
theorem mechKinkStatic_totalMass_eq {vL vR κ : ℝ} (hv : vL < vR) (hκ : 0 < κ)
    {x : Fin 2 → ℝ} (hx : x 1 - x 0 = mechKinkStaticWidth vL vR κ) :
    totalMass vL vR x ![] = mechKinkStaticMass vL vR κ := by
  have hR_ne : mechKinkStaticWidth vL vR κ ≠ 0 := (mechKinkStaticWidth_pos hv hκ).ne'
  rw [totalMass_def, Fin.sum_univ_one, segMass_def, segSlope_N1_zero, segWidth_N1_zero, hx]
  calc ((vR - vL) / mechKinkStaticWidth vL vR κ) ^ 2 * mechKinkStaticWidth vL vR κ
      = (vR - vL) ^ 2 / mechKinkStaticWidth vL vR κ := by field_simp [hR_ne]
    _ = (mechKinkStaticMass vL vR κ * mechKinkStaticWidth vL vR κ) /
          mechKinkStaticWidth vL vR κ := by rw [mechKinkStaticMass_mul_width vL vR hκ]
    _ = mechKinkStaticMass vL vR κ := mul_div_cancel_right₀ _ hR_ne

/-- Uniqueness of the positive static equilibrium width solving the static `N = 1` width balance
`-(Δφ^2 / (24 w^2)) (-12) - κ = 0`. -/
theorem mechKinkStaticWidth_unique {vL vR κ w : ℝ} (hv : vL < vR) (hκ : 0 < κ) (hw : 0 < w)
    (heq : -((vR - vL) ^ 2 / (24 * w ^ 2)) * (-12) - κ = 0) :
    w = mechKinkStaticWidth vL vR κ := by
  have hw_ne : w ≠ 0 := hw.ne'
  have hsq_pos : 0 < 2 * κ := by linarith
  have hsq_ne : Real.sqrt (2 * κ) ≠ 0 := Real.sqrt_ne_zero'.mpr hsq_pos
  have hw2 : w ^ 2 = ((vR - vL) / Real.sqrt (2 * κ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hsq_pos.le]
    have h1 : (vR - vL) ^ 2 = 2 * κ * w ^ 2 := by field_simp [hw_ne] at heq; linarith
    rw [h1]; field_simp [hsq_ne]
  have hR_pos : 0 < (vR - vL) / Real.sqrt (2 * κ) :=
    div_pos (sub_pos.mpr hv) (Real.sqrt_pos.mpr hsq_pos)
  rw [mechKinkStaticWidth_def]
  nlinarith [sq_nonneg (w - (vR - vL) / Real.sqrt (2 * κ))]

/-- For the `φ⁴` double-well model (`v_L = -1`, `v_R = 1`, `κ = 4 / 15`), the static `N = 1`
mech-kink rest mass equals `√(32 / 15)`. -/
theorem mechKinkStaticMass_phi4 :
    mechKinkStaticMass (-1) 1 (4 / 15) = Real.sqrt (32 / 15) := by
  rw [mechKinkStaticMass_def]
  have h2 : (1 : ℝ) - -1 = Real.sqrt (2 ^ 2) := by
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [h2, ← Real.sqrt_mul (by norm_num)]; norm_num

/-- For the `φ⁴` double-well model (`v_L = -1`, `v_R = 1`, `κ = 4 / 15`), the static `N = 1`
mech-kink equilibrium width equals `√(15 / 2)`. -/
theorem mechKinkStaticWidth_phi4 :
    mechKinkStaticWidth (-1) 1 (4 / 15) = Real.sqrt (15 / 2) := by
  rw [mechKinkStaticWidth_def, div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num)),
    ← Real.sqrt_mul (by norm_num)]
  have h4 : (15 / 2 : ℝ) * (2 * (4 / 15)) = 2 ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

end StaticMechKink

/-! ### 3. Exact Isomorphism to Relativistic BPS Kink Collective Coordinate Model -/

section BPSIsomorphism

/-- Second spatial moment `q_M = (1 / 12) * R_K * (v_R - v_L)^2` of the symmetric static `N = 1`
mech-kink gradient density. -/
def mechKinkSecondMoment (vL vR κ : ℝ) : ℝ :=
  (1 / 12 : ℝ) * mechKinkStaticWidth vL vR κ * (vR - vL) ^ 2

/-- Definitional unfolding lemma for `mechKinkSecondMoment`. -/
theorem mechKinkSecondMoment_def (vL vR κ : ℝ) :
    mechKinkSecondMoment vL vR κ =
      (1 / 12 : ℝ) * mechKinkStaticWidth vL vR κ * (vR - vL) ^ 2 := rfl

/-- Positivity of `mechKinkSecondMoment` for `vL < vR` and `0 < κ`. -/
theorem mechKinkSecondMoment_pos {vL vR κ : ℝ} (hv : vL < vR) (hκ : 0 < κ) :
    0 < mechKinkSecondMoment vL vR κ := by
  rw [mechKinkSecondMoment_def]
  have hR : 0 < mechKinkStaticWidth vL vR κ := mechKinkStaticWidth_pos hv hκ
  have hsub : 0 < vR - vL := sub_pos.mpr hv
  positivity

/-- **Exact spatial second-moment integral for the symmetric static `N = 1` mech-kink**:
when `x 0 = -R_K / 2` and `x 1 = R_K / 2`,
`∫ z : ℝ, z ^ 2 * (mechFieldDeriv vL vR x ![] z) ^ 2 = mechKinkSecondMoment vL vR κ`. -/
theorem integral_mechFieldDeriv_sq_mul_sq_N1 {vL vR κ : ℝ} (hv : vL < vR) (hκ : 0 < κ)
    {x : Fin 2 → ℝ} (hx0 : x 0 = -mechKinkStaticWidth vL vR κ / 2)
    (hx1 : x 1 = mechKinkStaticWidth vL vR κ / 2) :
    ∫ z : ℝ, z ^ 2 * (mechFieldDeriv vL vR x ![] z) ^ 2 =
      mechKinkSecondMoment vL vR κ := by
  let R_K := mechKinkStaticWidth vL vR κ
  have hR_pos : 0 < R_K := mechKinkStaticWidth_pos hv hκ
  have hR_ne : R_K ≠ 0 := hR_pos.ne'
  have hx01 : x 0 < x 1 := by rw [hx0, hx1]; linarith
  have hx_mono : Monotone x :=
    (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a; exact hx01).monotone
  let k : ℝ := (vR - vL) / R_K
  let g : ℝ → ℝ := fun z ↦ k ^ 2 * z ^ 2
  have hae : (fun z : ℝ ↦ z ^ 2 * (mechFieldDeriv vL vR x ![] z) ^ 2) =ᵐ[volume]
      (Ioc (x 0) (x 1)).indicator g := by
    have hnull : volume (Set.range x) = 0 := (Set.finite_range x).countable.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    rcases lt_or_ge z (x 0) with hzL | hzL
    · have hnot : z ∉ Ioc (x 0) (x 1) := fun h ↦ absurd (hzL.trans h.1) (lt_irrefl z)
      rw [mechFieldDeriv_eq_zero_of_lt hx_mono hzL, indicator_of_notMem hnot]
      ring
    · have hzL' : x 0 < z := lt_of_le_of_ne hzL (fun h ↦ hz ⟨0, h⟩)
      rcases lt_or_ge (x 1) z with hzR | hzR
      · have hnot : z ∉ Ioc (x 0) (x 1) := fun h ↦ absurd (h.2.trans_lt hzR) (lt_irrefl z)
        have hd0 : mechFieldDeriv vL vR x ![] z = 0 :=
          mechFieldDeriv_eq_zero_of_gt (N := 1) hx_mono hzR
        rw [hd0, indicator_of_notMem hnot]
        ring
      · have hzR' : z < x 1 := lt_of_le_of_ne hzR (fun h ↦ hz ⟨1, h.symm⟩)
        have hmem : z ∈ Ioc (x 0) (x 1) := ⟨hzL', hzR'.le⟩
        have hd_seg : mechFieldDeriv vL vR x ![] z = segSlope vL vR x ![] 0 :=
          mechFieldDeriv_eq_on_Ioo hx_mono 0 hzL' hzR'
        rw [hd_seg, indicator_of_mem hmem, segSlope_N1_zero, hx0, hx1]
        have hw : R_K / 2 - -R_K / 2 = R_K := by ring
        dsimp only [g, k, R_K]
        rw [hw]
        ring
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hx01.le]
  let G : ℝ → ℝ := fun z ↦ k ^ 2 * (z ^ 3 / 3)
  have hG : ∀ z ∈ uIcc (x 0) (x 1), HasDerivAt G (g z) z := fun z _ ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (3 * z ^ 2 / 3) z :=
      (hasDerivAt_pow 3 z).div_const 3
    refine (hp.const_mul (k ^ 2)).congr_deriv ?_
    dsimp only [g]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((by fun_prop : Continuous g).intervalIntegrable (x 0) (x 1))]
  dsimp only [G, k]
  rw [hx0, hx1, mechKinkSecondMoment_def]
  change ((vR - vL) / R_K) ^ 2 * ((R_K / 2) ^ 3 / 3) -
      ((vR - vL) / R_K) ^ 2 * ((-R_K / 2) ^ 3 / 3) =
      (1 / 12 : ℝ) * R_K * (vR - vL) ^ 2
  field_simp [hR_ne]
  ring

/-- **Exact algebraic isomorphism between the `N = 1` mech-kink Lagrangian and the relativistic
BPS kink CCM Lagrangian**: under `w = R_K / b`, `wdot = -R_K * bdot / b^2`, and `xbardot = adot`
(for `vL < vR`, `0 < κ`, `0 < b`), `mechKinkOneLagrangian` coincides identically with
`bpsKinkCCMLagrangian m_K q_M a b adot bdot`. -/
theorem mechKinkOneLagrangian_eq_bpsCCM {vL vR κ : ℝ} (hv : vL < vR) (hκ : 0 < κ)
    (a : ℝ) {b : ℝ} (hb : 0 < b) (adot bdot : ℝ) :
    let R_K := mechKinkStaticWidth vL vR κ
    let m_K := mechKinkStaticMass vL vR κ
    let q_M := mechKinkSecondMoment vL vR κ
    mechKinkOneLagrangian (vR - vL) κ (R_K / b) (-R_K * bdot / b ^ 2) adot =
      bpsKinkCCMLagrangian m_K q_M a b adot bdot := by
  intro R_K m_K q_M
  have hR_ne : R_K ≠ 0 := (mechKinkStaticWidth_pos hv hκ).ne'
  have hb_ne : b ≠ 0 := hb.ne'
  have hmR : (vR - vL) ^ 2 = m_K * R_K := (mechKinkStaticMass_mul_width vL vR hκ).symm
  have hκR : κ * R_K = m_K / 2 := kappa_mul_mechKinkStaticWidth vL vR hκ
  have hq : q_M = (1 / 12 : ℝ) * m_K * R_K ^ 2 := by
    dsimp only [q_M, R_K]
    rw [mechKinkSecondMoment_def, hmR]
    ring
  rw [mechKinkOneLagrangian_def, bpsKinkCCMLagrangian_def, hmR, hq]
  have hκ_term : κ * (R_K / b) = (κ * R_K) / b := by ring
  rw [hκ_term, hκR]
  field_simp [hR_ne, hb_ne]
  ring

/-- Trajectory-level BPS CCM isomorphism: substituting `x_0(t) = a(t) - R_K / (2 b(t))` and
`x_1(t) = a(t) + R_K / (2 b(t))` into `mechLagrangian` yields `bpsKinkCCMLagrangian` along any
differentiable collective-coordinate trajectory `(a(t), b(t))` with `b(t) > 0`. -/
theorem mechLagrangian_N1_eq_bpsCCM (V Vcal : ℝ → ℝ) {vL vR : ℝ} (hv : vL < vR)
    (hκ : 0 < potentialSlopeAvg V Vcal vL vR)
    {a b : ℝ → ℝ} {t adot bdot : ℝ} (hb : 0 < b t)
    (ha : HasDerivAt a adot t) (hb_deriv : HasDerivAt b bdot t) :
    let κ := potentialSlopeAvg V Vcal vL vR
    let R_K := mechKinkStaticWidth vL vR κ
    let m_K := mechKinkStaticMass vL vR κ
    let q_M := mechKinkSecondMoment vL vR κ
    let x : ℝ → Fin 2 → ℝ := fun s i ↦
      if i = 0 then a s - R_K / (2 * b s) else a s + R_K / (2 * b s)
    mechLagrangian V Vcal vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] =
      bpsKinkCCMLagrangian m_K q_M (a t) (b t) adot bdot := by
  intro κ R_K m_K q_M x
  have hb_ne : b t ≠ 0 := hb.ne'
  have hhalf : HasDerivAt (fun s ↦ R_K / (2 * b s)) (-R_K * bdot / (2 * b t ^ 2)) t :=
    ((hasDerivAt_const t R_K).div (hb_deriv.const_mul 2)
      (mul_ne_zero two_ne_zero hb_ne)).congr_deriv (by field_simp [hb_ne]; ring)
  have hx0_d : deriv (fun τ ↦ x τ 0) t = adot - (-R_K * bdot / (2 * b t ^ 2)) :=
    (ha.sub hhalf).deriv
  have hx1_d : deriv (fun τ ↦ x τ 1) t = adot + (-R_K * bdot / (2 * b t ^ 2)) :=
    (ha.add hhalf).deriv
  have hw : x t 1 - x t 0 = R_K / b t := by
    change (a t + R_K / (2 * b t)) - (a t - R_K / (2 * b t)) = R_K / b t
    field_simp [hb_ne]; ring
  have hwdot : deriv (fun τ ↦ x τ 1) t - deriv (fun τ ↦ x τ 0) t = -R_K * bdot / b t ^ 2 := by
    rw [hx0_d, hx1_d]; field_simp [hb_ne]; ring
  have hxbardot : (deriv (fun τ ↦ x τ 0) t + deriv (fun τ ↦ x τ 1) t) / 2 = adot := by
    rw [hx0_d, hx1_d]; ring
  rw [mechLagrangian_N1_eq, hw, hwdot, hxbardot]
  exact mechKinkOneLagrangian_eq_bpsCCM hv hκ (a t) hb adot bdot

private lemma integral_comp_scale_shift {g : ℝ → ℝ} {b a : ℝ} (hb : 0 < b) :
    ∫ z : ℝ, g (b * (z - a)) = b⁻¹ * ∫ u : ℝ, g u := by
  have hshift : ∫ z : ℝ, g (b * (z - a)) = ∫ y : ℝ, g (b * y) := by
    simpa only [sub_eq_add_neg] using
      (integral_add_right_eq_self (fun y : ℝ ↦ g (b * y)) (-a))
  rw [hshift, Measure.integral_comp_mul_left g b, smul_eq_mul, abs_inv, abs_of_pos hb]

/-- **Universal scaling-modulus derivation of the BPS kink CCM structure**: for any profile `f`
with weak/piecewise derivative `df` satisfying finite first three moments (`df^2`, `u df^2`,
`u^2 df^2`), centered first moment `∫ u, u * df u ^ 2 = 0`, and Derrick virial balance
`(1 / 2) ∫ df^2 = ∫ V(f) = M / 2`, spatial integration of the 1+1D scalar Lagrangian density along
the scaling-and-translation background `ψ(t, z) = f(b(t)(z - a(t)))` (`b(t) > 0`) yields
`bpsKinkCCMLagrangian M Q (a t) (b t) adot bdot`. -/
theorem integral_scalingAnsatz_lagrangian (V f df : ℝ → ℝ) {M Q : ℝ}
    (hint0 : Integrable (fun u : ℝ ↦ df u ^ 2))
    (hint1 : Integrable (fun u : ℝ ↦ u * df u ^ 2))
    (hint2 : Integrable (fun u : ℝ ↦ u ^ 2 * df u ^ 2))
    (hintV : Integrable (fun u : ℝ ↦ V (f u)))
    (hmom0 : ∫ u : ℝ, df u ^ 2 = M)
    (hmom1 : ∫ u : ℝ, u * df u ^ 2 = 0)
    (hmom2 : ∫ u : ℝ, u ^ 2 * df u ^ 2 = Q)
    (hvirial : ∫ u : ℝ, V (f u) = M / 2)
    (a : ℝ) {b : ℝ} (hb : 0 < b) (adot bdot : ℝ) :
    ∫ z : ℝ,
      scalarLagrangianDensity V (f (b * (z - a)))
        (df (b * (z - a)) * (bdot * (z - a) - b * adot))
        (b * df (b * (z - a))) =
      bpsKinkCCMLagrangian M Q a b adot bdot := by
  have hb_ne : b ≠ 0 := hb.ne'
  let c2 : ℝ := bdot ^ 2 / (2 * b ^ 2)
  let c1 : ℝ := -(adot * bdot)
  let c0 : ℝ := (1 / 2 : ℝ) * b ^ 2 * (adot ^ 2 - 1)
  let g2 : ℝ → ℝ := fun z ↦ c2 * ((b * (z - a)) ^ 2 * df (b * (z - a)) ^ 2)
  let g1 : ℝ → ℝ := fun z ↦ c1 * ((b * (z - a)) * df (b * (z - a)) ^ 2)
  let g0 : ℝ → ℝ := fun z ↦ c0 * (df (b * (z - a)) ^ 2)
  let gV : ℝ → ℝ := fun z ↦ V (f (b * (z - a)))
  have hpoint : ∀ z : ℝ,
      scalarLagrangianDensity V (f (b * (z - a)))
        (df (b * (z - a)) * (bdot * (z - a) - b * adot))
        (b * df (b * (z - a))) = g2 z + g1 z + g0 z - gV z := fun z ↦ by
    rw [scalarLagrangianDensity_def]
    set u : ℝ := b * (z - a)
    have hz : z - a = u / b := by dsimp only [u]; field_simp [hb_ne]
    rw [hz]; dsimp only [g2, g1, g0, gV, c2, c1, c0]; field_simp [hb_ne]; ring
  have hcomp_int : ∀ {g : ℝ → ℝ}, Integrable g → Integrable (fun z : ℝ ↦ g (b * (z - a))) := by
    intro g hg
    simpa only [sub_eq_add_neg] using (hg.comp_mul_left' hb_ne).comp_add_right (-a)
  have hi2 : Integrable g2 := (hcomp_int hint2).const_mul c2
  have hi1 : Integrable g1 := (hcomp_int hint1).const_mul c1
  have hi0 : Integrable g0 := (hcomp_int hint0).const_mul c0
  have hiV : Integrable gV := hcomp_int hintV
  have hs1 : ∫ z, (g2 z + g1 z + g0 z - gV z) =
      (∫ z, (g2 z + g1 z + g0 z)) - ∫ z, gV z := integral_sub ((hi2.add hi1).add hi0) hiV
  have hs2 : ∫ z, (g2 z + g1 z + g0 z) = (∫ z, (g2 z + g1 z)) + ∫ z, g0 z :=
    integral_add (hi2.add hi1) hi0
  have hs3 : ∫ z, (g2 z + g1 z) = (∫ z, g2 z) + ∫ z, g1 z := integral_add hi2 hi1
  simp_rw [hpoint]
  rw [hs1, hs2, hs3]
  dsimp only [g2, g1, g0, gV]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_comp_scale_shift (g := fun u ↦ u ^ 2 * df u ^ 2) hb,
    integral_comp_scale_shift (g := fun u ↦ u * df u ^ 2) hb,
    integral_comp_scale_shift (g := fun u ↦ df u ^ 2) hb,
    integral_comp_scale_shift (g := fun u ↦ V (f u)) hb,
    hmom2, hmom1, hmom0, hvirial, bpsKinkCCMLagrangian_def]
  dsimp only [c2, c1, c0]; field_simp [hb_ne]; ring

/-- General Derrick mode frequency squared identity `ω_M^2 = m_K / q_M = 12 / R_K^2`
for `vL < vR` and `0 < κ`. -/
theorem mechKinkDerrickFreqSq_eq {vL vR κ : ℝ} (hv : vL < vR) (hκ : 0 < κ) :
    mechKinkStaticMass vL vR κ / mechKinkSecondMoment vL vR κ =
      12 / mechKinkStaticWidth vL vR κ ^ 2 := by
  have hR_ne : mechKinkStaticWidth vL vR κ ≠ 0 := (mechKinkStaticWidth_pos hv hκ).ne'
  have hm_ne : mechKinkStaticMass vL vR κ ≠ 0 := (mechKinkStaticMass_pos hv hκ).ne'
  rw [mechKinkSecondMoment_def, (mechKinkStaticMass_mul_width vL vR hκ).symm]
  field_simp [hR_ne, hm_ne]

/-- For the `φ⁴` double-well model (`v_L = -1`, `v_R = 1`, `κ = 4 / 15`), the second spatial
moment of the static `N = 1` mech-kink equals `q_M = √(5 / 6)`. -/
theorem mechKinkSecondMoment_phi4 :
    mechKinkSecondMoment (-1) 1 (4 / 15) = Real.sqrt (5 / 6) := by
  rw [mechKinkSecondMoment_def, mechKinkStaticWidth_phi4]
  have hcoef : (1 / 12 : ℝ) * Real.sqrt (15 / 2) * (1 - -1) ^ 2 =
      Real.sqrt ((1 / 3) ^ 2) * Real.sqrt (15 / 2) := by
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]; ring
  rw [hcoef, ← Real.sqrt_mul (by norm_num)]; norm_num

/-- For the `φ⁴` double-well model (`v_L = -1`, `v_R = 1`, `κ = 4 / 15`), the mechanized Derrick
mode frequency squared `ω_M^2 = m_K / q_M` equals `8 / 5`. -/
theorem mechKinkDerrickFreqSq_phi4 :
    mechKinkStaticMass (-1) 1 (4 / 15) / mechKinkSecondMoment (-1) 1 (4 / 15) = 8 / 5 := by
  rw [mechKinkStaticMass_phi4, mechKinkSecondMoment_phi4,
    div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have h85 : (8 / 5 : ℝ) = Real.sqrt ((8 / 5) ^ 2) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 5)).symm
  rw [h85, ← Real.sqrt_mul (by norm_num)]; norm_num

end BPSIsomorphism

/-! ### 4. Moving `N = 1` Mech-Kink: Lorentz Contraction and Relativistic Energy-Momentum -/

section MovingMechKink

private lemma deriv_linear_add (x₀ v c t : ℝ) :
    deriv (fun τ : ℝ ↦ x₀ + v * τ + c) t = v :=
  (((((hasDerivAt_id' t).const_mul v).const_add x₀).add_const c).congr_deriv (by ring)).deriv

private lemma deriv_linear_sub (x₀ v c t : ℝ) :
    deriv (fun τ : ℝ ↦ x₀ + v * τ - c) t = v :=
  (((((hasDerivAt_id' t).const_mul v).const_add x₀).sub_const c).congr_deriv (by ring)).deriv

/-- **Uniformly moving `N = 1` mech-kink solves `MechEulerLagrange` with Lorentz contraction**:
for `vL < vR`, `0 < κ`, and `|v| < 1`, the trajectory of constant Lorentz-contracted width
`w_v = R_K √(1 - v^2)` and center `x₀ + v t` solves
`MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![])`. -/
theorem mechKinkMoving_is_eom (V Vcal : ℝ → ℝ) {vL vR : ℝ} (hv : vL < vR)
    (hκ : 0 < potentialSlopeAvg V Vcal vL vR) (x₀ : ℝ) {v : ℝ} (hvel : |v| < 1) :
    let κ := potentialSlopeAvg V Vcal vL vR
    let w_v := mechKinkStaticWidth vL vR κ * Real.sqrt (1 - v ^ 2)
    let x : ℝ → Fin 2 → ℝ := fun t i ↦
      if i = 0 then x₀ + v * t - w_v / 2 else x₀ + v * t + w_v / 2
    MechEulerLagrange V Vcal vL vR x (fun _ ↦ ![]) := by
  intro κ w_v x
  have hv_bd := abs_lt.mp hvel
  have hv_sq : 0 < 1 - v ^ 2 := by nlinarith
  have hw_pos : 0 < w_v := mul_pos (mechKinkStaticWidth_pos hv hκ) (Real.sqrt_pos.mpr hv_sq)
  have hx_diff : ∀ i : Fin 2, Differentiable ℝ (fun t ↦ x t i) := fun i ↦ by
    fin_cases i
    · change Differentiable ℝ fun t : ℝ ↦ x₀ + v * t - w_v / 2; fun_prop
    · change Differentiable ℝ fun t : ℝ ↦ x₀ + v * t + w_v / 2; fun_prop
  have hx_lt : ∀ t : ℝ, x t 0 < x t 1 := fun t ↦ by
    change x₀ + v * t - w_v / 2 < x₀ + v * t + w_v / 2; linarith
  refine (mechEulerLagrange_N1_iff V Vcal vL vR hx_diff hx_lt).mpr ?_
  dsimp only
  have hw_at : ∀ s : ℝ, x s 1 - x s 0 = w_v := fun s ↦ by
    change (x₀ + v * s + w_v / 2) - (x₀ + v * s - w_v / 2) = w_v; ring
  have hxbar_at : ∀ s : ℝ, (x s 0 + x s 1) / 2 = x₀ + v * s + 0 := fun s ↦ by
    change ((x₀ + v * s - w_v / 2) + (x₀ + v * s + w_v / 2)) / 2 = x₀ + v * s + 0; ring
  simp_rw [hw_at, hxbar_at, deriv_const, deriv_linear_add, mul_zero, zero_div]
  refine ⟨fun t ↦ ?_, fun t ↦ hasDerivAt_const t ((vR - vL) ^ 2 * v / w_v)⟩
  refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
  have hw2 : w_v ^ 2 = ((vR - vL) ^ 2 / (2 * κ)) * (1 - v ^ 2) := by
    dsimp only [w_v]
    rw [mul_pow, mechKinkStaticWidth_def, div_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt hv_sq.le]
  rw [hw2]; field_simp [hκ.ne', sub_ne_zero.mpr hv.ne', hv_sq.ne']; ring

/-- **Relativistic energy of the uniformly moving `N = 1` mech-kink**:
for `vL < vR`, `0 < κ`, and `|v| < 1`, the energy of the Lorentz-contracted moving mech-kink
equals `E_K = m_K / √(1 - v^2)`. -/
theorem mechKinkMoving_energy_eq (V Vcal : ℝ → ℝ) {vL vR : ℝ} (hv : vL < vR)
    (hκ : 0 < potentialSlopeAvg V Vcal vL vR) (x₀ : ℝ) {v : ℝ} (hvel : |v| < 1) (t : ℝ) :
    let κ := potentialSlopeAvg V Vcal vL vR
    let m_K := mechKinkStaticMass vL vR κ
    let w_v := mechKinkStaticWidth vL vR κ * Real.sqrt (1 - v ^ 2)
    let x : ℝ → Fin 2 → ℝ := fun s i ↦
      if i = 0 then x₀ + v * s - w_v / 2 else x₀ + v * s + w_v / 2
    mechEnergy V Vcal vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] =
      m_K / Real.sqrt (1 - v ^ 2) := by
  intro κ m_K w_v x
  have hv_bd := abs_lt.mp hvel
  have hv_sq : 0 < 1 - v ^ 2 := by nlinarith
  have hγ_ne : Real.sqrt (1 - v ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hv_sq
  have hR_ne : mechKinkStaticWidth vL vR κ ≠ 0 := (mechKinkStaticWidth_pos hv hκ).ne'
  have hx0_d : deriv (fun τ ↦ x τ 0) t = v := deriv_linear_sub x₀ v (w_v / 2) t
  have hx1_d : deriv (fun τ ↦ x τ 1) t = v := deriv_linear_add x₀ v (w_v / 2) t
  have hw : x t 1 - x t 0 = w_v := by
    change (x₀ + v * t + w_v / 2) - (x₀ + v * t - w_v / 2) = w_v; ring
  rw [mechEnergy_N1_eq, hw, hx0_d, hx1_d, sub_self, show (v + v) / 2 = v by ring,
    mechKinkOneEnergy_def, (mechKinkStaticMass_mul_width vL vR hκ).symm]
  have hκ_wv : κ * w_v = (m_K / 2) * Real.sqrt (1 - v ^ 2) := by
    dsimp only [w_v]
    rw [← mul_assoc, kappa_mul_mechKinkStaticWidth vL vR hκ]
  rw [hκ_wv]
  dsimp only [w_v]
  have hsq : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt hv_sq.le
  field_simp [hR_ne, hγ_ne]; rw [hsq]; ring

/-- **Relativistic momentum of the uniformly moving `N = 1` mech-kink**:
for `vL < vR`, `0 < κ`, and `|v| < 1`, the canonical momentum of the Lorentz-contracted moving
mech-kink equals `P_K = m_K v / √(1 - v^2)`. -/
theorem mechKinkMoving_momentum_eq {vL vR κ : ℝ} (hv : vL < vR) (hκ : 0 < κ)
    (x₀ : ℝ) {v : ℝ} (hvel : |v| < 1) (t : ℝ) :
    let m_K := mechKinkStaticMass vL vR κ
    let w_v := mechKinkStaticWidth vL vR κ * Real.sqrt (1 - v ^ 2)
    let x : ℝ → Fin 2 → ℝ := fun s i ↦
      if i = 0 then x₀ + v * s - w_v / 2 else x₀ + v * s + w_v / 2
    mechMomentum vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t) ![] ![] =
      m_K * v / Real.sqrt (1 - v ^ 2) := by
  intro m_K w_v x
  have hv_bd := abs_lt.mp hvel
  have hv_sq : 0 < 1 - v ^ 2 := by nlinarith
  have hγ_ne : Real.sqrt (1 - v ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hv_sq
  have hR_ne : mechKinkStaticWidth vL vR κ ≠ 0 := (mechKinkStaticWidth_pos hv hκ).ne'
  have hx0_d : deriv (fun τ ↦ x τ 0) t = v := deriv_linear_sub x₀ v (w_v / 2) t
  have hx1_d : deriv (fun τ ↦ x τ 1) t = v := deriv_linear_add x₀ v (w_v / 2) t
  have hw : x t 1 - x t 0 = w_v := by
    change (x₀ + v * t + w_v / 2) - (x₀ + v * t - w_v / 2) = w_v; ring
  rw [mechMomentum_N1_eq, hw, hx0_d, hx1_d, show (v + v) / 2 = v by ring,
    mechKinkOneMomentum_def, (mechKinkStaticMass_mul_width vL vR hκ).symm]
  dsimp only [w_v, m_K]
  field_simp [hR_ne, hγ_ne]

/-- **Relativistic mass-shell relation `E_K^2 - P_K^2 = m_K^2`** for the uniformly moving
`N = 1` mech-kink at any subluminal velocity `|v| < 1`. -/
theorem mechKinkMoving_mass_shell_eq (m_K : ℝ) {v : ℝ} (hvel : |v| < 1) :
    (m_K / Real.sqrt (1 - v ^ 2)) ^ 2 - (m_K * v / Real.sqrt (1 - v ^ 2)) ^ 2 = m_K ^ 2 := by
  have hv_bd := abs_lt.mp hvel
  have hv_sq : 0 < 1 - v ^ 2 := by nlinarith
  have hv_ne : 1 - v ^ 2 ≠ 0 := hv_sq.ne'
  rw [div_pow, div_pow, Real.sq_sqrt hv_sq.le]
  field_simp [hv_ne]

end MovingMechKink

end
end Papers.arxiv_2202_05675
