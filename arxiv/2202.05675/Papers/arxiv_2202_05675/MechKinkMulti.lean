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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_05675.Dynamics
public import Papers.arxiv_2202_05675.DynamicsEnergy
public import Papers.arxiv_2202_05675.FieldTheory
public import Papers.arxiv_2202_05675.MechLagrangian

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General-`N` Mech-Kinks: Static Equations, BPS Lower Bound, Lorentz Boost, and Decoupling

Formalization in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of the general-`N` topological mech-kink theory from Sections III.B–III.C of Filip Blaschke and
Ondřej Nicolas Karpíšek, *"Mechanization of scalar field theory in 1+1 dimensions"*
(`arXiv:2202.05675v2`):

1. **General-`N` static mech-kink equations**: static equilibrium predicate `MechStaticEOM`,
   equivalence with `MechEulerLagrange` along constant trajectories
   (`mechEulerLagrange_const_iff_mechStaticEOM`), exact reduction to segment slope equations
   `k_{a+1}^2 = 2 ΔVcal_a / Δφ_a` and adjacent slope products `k_a k_{a+1} = 2 V(φ_b)`
   (`mechStaticEOM_iff_slope_conditions`), pure-`φ` algebraic system (`mechStaticEOM_phi_system`),
   and static energy / virial mass identities (`mechStaticEOM_energy_eq_totalMass`,
   `mechStaticEOM_energy_eq_sum`).
2. **Continuum BPS lower bound**: segment Cauchy–Schwarz inequality for `potentialSlopeAvg`,
   universal Bogomolny bound `|∫_{vL}^{vR} √(2 V(ξ)) dξ| ≤ E_stat` across all segment counts
   `N ≥ 1`, positive segment widths, and arbitrary interior joint values
   (`mechEnergy_static_ge_bps_integral`), and `φ⁴` double-well specialization `4 / 3 ≤ E_stat`
   (`mechEnergy_static_phi4_ge_four_thirds`).
3. **General-`N` Lorentz boost of static solutions**: Lorentz-contracted moving trajectory
   `x_boost v x_stat t i = v * t + √(1 - v^2) * x_stat i`, exact Lagrangian scaling identity
   (`mechLagrangian_x_boost_eq`), satisfaction of the full coupled `MechEulerLagrange` system for
   any `|v| < 1` (`mechStaticBoost_is_eom`), relativistic energy `E_stat / √(1 - v^2)`
   (`mechStaticBoost_energy_eq`), canonical momentum `v * E_stat / √(1 - v^2)`
   (`mechStaticBoost_momentum_eq`), and mass-shell relation (`mechStaticBoost_mass_shell_eq`).
4. **Vacuum-segment decoupling and boundary joint ejection**: exact vanishing of kinetic,
   gradient, potential, and momentum contributions on any vacuum segment
   (`mechLagrangian_vacuum_segment_zero`, `mechLagrangian_eq_sum_erase_vacuum_segment`), and
   exact reduction of the `(N + 1)`-segment Lagrangian, energy, momentum, and boundary joint
   equation of motion to `N` segments when the leftmost or rightmost segment lies in its
   asymptotic vacuum (`mechLagrangian_eject_left`, `mechEnergy_momentum_eject_left`,
   `mechEjectLeft_joint_zero_eom`, `mechLagrangian_eject_right`).

## Source correspondence

- `master2.tex` (`arXiv:2202.05675v2`), Sections III.B–III.C
  (lines 557, 615–626, and 640).

## Formalization Notes

None in the general-`N` equations formalized in this module (note that Eq. (65) at line 618
displays the exact factor `k_{a+1} k_a = 2 V(φ_a)`, whereas the `N = 2` specialization in Eq. (59)
at line 576 and prose at line 579 omitted the factor of `2`).
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

noncomputable section

open Filter MeasureTheory Set Topology

/-! ### 1. General-`N` Static Mech-Kink Equations -/

section StaticMechKink

/-- Static equilibrium equations of motion for an `N`-segment mech-field configuration `(x, φ)`:
all generalized coordinate forces `∂L_M / ∂x_i` and `∂L_M / ∂φ_b` vanish at zero velocities. -/
def MechStaticEOM (V Vcal : ℝ → ℝ) (vL vR : ℝ) {N : ℕ}
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) : Prop :=
  (∀ i : Fin (N + 1), mechJointForceX V Vcal vL vR x 0 φ 0 i = 0) ∧
  (∀ b : Fin (N - 1), mechJointForcePhi V Vcal vL vR x 0 φ 0 b = 0)

/-- Definitional unfolding lemma for `MechStaticEOM`. -/
theorem MechStaticEOM_def (V Vcal : ℝ → ℝ) (vL vR : ℝ) {N : ℕ}
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    MechStaticEOM V Vcal vL vR x φ =
      ((∀ i : Fin (N + 1), mechJointForceX V Vcal vL vR x 0 φ 0 i = 0) ∧
        (∀ b : Fin (N - 1), mechJointForcePhi V Vcal vL vR x 0 φ 0 b = 0)) := rfl

/-- Logical equivalence unfolding `MechStaticEOM`. -/
@[simp]
theorem MechStaticEOM_iff (V Vcal : ℝ → ℝ) (vL vR : ℝ) {N : ℕ}
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    MechStaticEOM V Vcal vL vR x φ ↔
      (∀ i : Fin (N + 1), mechJointForceX V Vcal vL vR x 0 φ 0 i = 0) ∧
      (∀ b : Fin (N - 1), mechJointForcePhi V Vcal vL vR x 0 φ 0 b = 0) := Iff.rfl

private lemma jointPhiDot_zero_vec (N : ℕ) (i : Fin (N + 1)) :
    jointPhiDot N 0 i = 0 := by
  rw [jointPhiDot_def, jointPhi_def]
  split_ifs <;> rfl

private lemma segVelTraceA_zero_vel {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (a : Fin N) :
    segVelTraceA vL vR x 0 φ 0 a = 0 := by
  rw [segVelTraceA_def, jointPhiDot_zero_vec]
  simp

private lemma segVelTraceB_zero_vel {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (a : Fin N) :
    segVelTraceB vL vR x 0 φ 0 a = 0 := by
  rw [segVelTraceB_def, jointPhiDot_zero_vec]
  simp

/-- Kinetic energy vanishes identically at zero joint velocities. -/
theorem mechKineticEnergy_zero_vel {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) :
    mechKineticEnergy vL vR x 0 φ 0 = 0 := by
  rw [mechKineticEnergy_eq_traceForm]
  simp_rw [segVelTraceA_zero_vel, segVelTraceB_zero_vel]
  simp

private lemma mechJointMomentumX_zero_vel {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    mechJointMomentumX V Vcal vL vR x 0 φ 0 i = 0 := by
  rw [mechJointMomentumX_eq_sum]
  simp_rw [segVelTraceA_zero_vel, segVelTraceB_zero_vel]
  simp

private lemma mechJointMomentumPhi_zero_vel {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mechJointMomentumPhi V Vcal vL vR x 0 φ 0 b = 0 := by
  rw [mechJointMomentumPhi_eq_sum]
  simp_rw [segVelTraceA_zero_vel, segVelTraceB_zero_vel]
  simp

/-- **Constant trajectories solve `MechEulerLagrange` if and only if `MechStaticEOM` holds**:
the time-independent trajectory `(fun _ ↦ x, fun _ ↦ φ)` satisfies the full Euler–Lagrange system
if and only if all static generalized forces vanish. -/
theorem mechEulerLagrange_const_iff_mechStaticEOM (V Vcal : ℝ → ℝ) (vL vR : ℝ) {N : ℕ}
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    MechEulerLagrange V Vcal vL vR (fun _ ↦ x) (fun _ ↦ φ) ↔
      MechStaticEOM V Vcal vL vR x φ := by
  have hxd : ∀ s : ℝ, (fun j : Fin (N + 1) ↦ deriv (fun _ : ℝ ↦ x j) s) = 0 :=
    fun s ↦ funext fun j ↦ deriv_const s (x j)
  have hpd : ∀ s : ℝ, (fun c : Fin (N - 1) ↦ deriv (fun _ : ℝ ↦ φ c) s) = 0 :=
    fun s ↦ funext fun c ↦ deriv_const s (φ c)
  rw [MechStaticEOM_iff]
  constructor
  · rintro ⟨hx_eom, hφ_eom⟩
    refine ⟨fun i ↦ ?_, fun b ↦ ?_⟩
    · have h0 := hx_eom 0 i
      simp_rw [hxd, hpd, mechJointMomentumX_zero_vel] at h0
      exact h0.unique (hasDerivAt_const 0 0)
    · have h0 := hφ_eom 0 b
      simp_rw [hxd, hpd, mechJointMomentumPhi_zero_vel] at h0
      exact h0.unique (hasDerivAt_const 0 0)
  · rintro ⟨hFx, hFφ⟩
    refine ⟨fun t i ↦ ?_, fun t b ↦ ?_⟩
    · simp_rw [hxd, hpd, mechJointMomentumX_zero_vel, hFx i]
      exact hasDerivAt_const t 0
    · simp_rw [hxd, hpd, mechJointMomentumPhi_zero_vel, hFφ b]
      exact hasDerivAt_const t 0

private lemma segLagDerivW_zero_vel (V Vcal : ℝ → ℝ) (φ₀ φ₁ w : ℝ) (hw : w ≠ 0) :
    segLagDerivW V Vcal 0 0 0 0 φ₀ φ₁ w =
      (1 / 2 : ℝ) * ((φ₁ - φ₀) / w) ^ 2 - potentialSlopeAvg V Vcal φ₀ φ₁ := by
  rw [segLagDerivW_def]
  dsimp only
  field_simp [hw]
  ring

/-- **Telescoping equivalence for static joint position forces**: on any configuration with
nonzero segment widths, `∀ i, mechJointForceX V Vcal vL vR x 0 φ 0 i = 0` holds if and only if
every segment slope satisfies `(segSlope vL vR x φ a) ^ 2 = 2 * potentialSlopeAvg ...`. -/
theorem mechStaticForceX_zero_iff {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0) (φ : Fin (N - 1) → ℝ) :
    (∀ i : Fin (N + 1), mechJointForceX V Vcal vL vR x 0 φ 0 i = 0) ↔
      ∀ a : Fin N,
        (segSlope vL vR x φ a) ^ 2 =
          2 * potentialSlopeAvg V Vcal
            (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ) := by
  let S : Fin N → ℝ := fun a ↦
    (1 / 2 : ℝ) * (segSlope vL vR x φ a) ^ 2 -
      potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)
  have hF_eq : ∀ i : Fin (N + 1),
      mechJointForceX V Vcal vL vR x 0 φ 0 i =
        ∑ a : Fin N,
          ((if a.succ = i then (1 : ℝ) else 0) - (if a.castSucc = i then (1 : ℝ) else 0)) *
            S a := fun i ↦ by
    rw [mechJointForceX_eq_derivW V Vcal vL vR hx 0 φ 0 i]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Pi.zero_apply, jointPhiDot_zero_vec]
    rw [segLagDerivW_zero_vel V Vcal _ _ (segWidth x a) (hx a)]
    dsimp only [S]
    rw [segSlope_def, segJump_def]
  constructor
  · intro hF
    have hind : ∀ (k : ℕ) (hk : k < N), S ⟨k, hk⟩ = 0 := by
      intro k
      induction k with
      | zero =>
          intro hk
          have h0 := hF 0
          rw [hF_eq 0] at h0
          have hterm : ∀ a : Fin N,
              ((if a.succ = 0 then (1 : ℝ) else 0) - (if a.castSucc = 0 then (1 : ℝ) else 0)) *
                S a = if a = ⟨0, hk⟩ then -S a else 0 := fun a ↦ by
            have hs : a.succ ≠ 0 := Fin.succ_ne_zero a
            have hc : a.castSucc = 0 ↔ a = ⟨0, hk⟩ := by
              rw [Fin.ext_iff, Fin.ext_iff, Fin.val_castSucc]; rfl
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
            simp only [hc]
            split_ifs <;> ring
          simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
          linarith
      | succ m ih =>
          intro hk
          have hm : m < N := Nat.lt_of_succ_lt hk
          have ih_m : S ⟨m, hm⟩ = 0 := ih hm
          let j₀ : Fin (N + 1) := ⟨m + 1, by omega⟩
          have hj := hF j₀
          rw [hF_eq j₀] at hj
          have hs_iff : ∀ a : Fin N, a.succ = j₀ ↔ a = ⟨m, hm⟩ := fun a ↦ by
            rw [Fin.ext_iff, Fin.ext_iff, Fin.val_succ]; dsimp [j₀]; omega
          have hc_iff : ∀ a : Fin N, a.castSucc = j₀ ↔ a = ⟨m + 1, hk⟩ := fun a ↦ by
            rw [Fin.ext_iff, Fin.ext_iff, Fin.val_castSucc]
          have hsplit : ∀ a : Fin N,
              ((if a.succ = j₀ then (1 : ℝ) else 0) -
                  (if a.castSucc = j₀ then (1 : ℝ) else 0)) * S a =
                (if a = ⟨m, hm⟩ then S a else 0) -
                  (if a = ⟨m + 1, hk⟩ then S a else 0) := fun a ↦ by
            simp only [hs_iff a, hc_iff a]
            split_ifs <;> ring
          simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true] at hj
          linarith
    intro a
    have ha : S a = 0 := hind a.1 a.isLt
    dsimp only [S] at ha
    linarith
  · intro hS i
    rw [hF_eq i]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have ha : S a = 0 := by
      dsimp only [S]
      linarith [hS a]
    rw [ha, mul_zero]

private lemma mul_integral_right_deriv_potentialSlopeAvg {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (φ₀ φ₁ : ℝ) :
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
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ V (φ₀ + s * (φ₁ - φ₀))) volume 0 1 :=
    (hV_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ φ₀ + s * (φ₁ - φ₀))).intervalIntegrable
      0 1
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ (φ₁ - φ₀) * (s * deriv V (φ₀ + s * (φ₁ - φ₀)))) volume 0 1 :=
    (continuous_const.mul (continuous_id.mul
      (hV'_cont.comp
        (by fun_prop : Continuous fun s : ℝ ↦ φ₀ + s * (φ₁ - φ₀))))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    ← potentialSlopeAvg_eq_intervalIntegral V Vcal hV_cont hVcal φ₀ φ₁] at hftc
  have hP1 : P 1 = V φ₁ := by dsimp [P]; ring_nf
  have hP0 : P 0 = 0 := by dsimp [P]; ring
  linarith

private lemma mul_integral_left_deriv_potentialSlopeAvg {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (φ₀ φ₁ : ℝ) :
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
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ V (φ₀ + s * (φ₁ - φ₀))) volume 0 1 :=
    (hV_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ φ₀ + s * (φ₁ - φ₀))).intervalIntegrable
      0 1
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ (φ₁ - φ₀) * ((1 - s) * deriv V (φ₀ + s * (φ₁ - φ₀)))) volume 0 1 :=
    (continuous_const.mul ((continuous_const.sub continuous_id).mul
      (hV'_cont.comp
        (by fun_prop : Continuous fun s : ℝ ↦ φ₀ + s * (φ₁ - φ₀))))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    ← potentialSlopeAvg_eq_intervalIntegral V Vcal hV_cont hVcal φ₀ φ₁] at hftc
  have hP1 : P 1 = 0 := by dsimp [P]; ring
  have hP0 : P 0 = -V φ₀ := by dsimp [P]; ring_nf
  linarith

private lemma mechJointForcePhi_static_of_slopeSq {N : ℕ} {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y)
    (vL vR : ℝ) {x : Fin (N + 1) → ℝ} {φ : Fin (N - 1) → ℝ}
    (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (hjump : ∀ a : Fin N, segJump vL vR φ a ≠ 0)
    (hS : ∀ a : Fin N,
      (segSlope vL vR x φ a) ^ 2 =
        2 * potentialSlopeAvg V Vcal
          (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ))
    (b : Fin (N - 1)) :
    let aL : Fin N := ⟨b.1, by omega⟩
    let aR : Fin N := ⟨b.1 + 1, by omega⟩
    let kL : ℝ := segSlope vL vR x φ aL
    let kR : ℝ := segSlope vL vR x φ aR
    mechJointForcePhi V Vcal vL vR x 0 φ 0 b =
      ((kR - kL) / (2 * kL * kR)) * (kL * kR - 2 * V (φ b)) := by
  intro aL aR kL kR
  let j₀ : Fin (N + 1) := ⟨b.1 + 1, by omega⟩
  rw [mechJointForcePhi_eq_sum hV_c1 hVcal vL vR hx 0 φ 0 b]
  have hs_iff : ∀ a : Fin N, a.succ = j₀ ↔ a = aL := fun a ↦ by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.val_succ]; dsimp [j₀, aL]; omega
  have hc_iff : ∀ a : Fin N, a.castSucc = j₀ ↔ a = aR := fun a ↦ by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.val_castSucc]
  have haLR : aL ≠ aR := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [aL, aR] at hv
    omega
  have hterm : ∀ a : Fin N,
      segLagPhiDeriv V vL vR x 0 φ 0 b a =
        (if a = aL then segLagPhiDeriv V vL vR x 0 φ 0 b aL else 0) +
        (if a = aR then segLagPhiDeriv V vL vR x 0 φ 0 b aR else 0) := fun a ↦ by
    by_cases hL : a = aL
    · subst hL; simp [haLR]
    · by_cases hR : a = aR
      · subst hR; simp [haLR.symm]
      · have hs : a.succ ≠ j₀ := fun h ↦ hL ((hs_iff a).mp h)
        have hc : a.castSucc ≠ j₀ := fun h ↦ hR ((hc_iff a).mp h)
        dsimp only [j₀] at hs hc
        rw [segLagPhiDeriv_def]
        simp only [hL, hR, hs, hc, ↓reduceIte, Pi.zero_apply, jointPhiDot_zero_vec,
          mul_zero, sub_self, zero_div, neg_zero, add_zero, sub_zero]
        ring
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hL_succ : aL.succ = j₀ := (hs_iff aL).mpr rfl
  have hL_cast : aL.castSucc ≠ j₀ := fun h ↦ haLR ((hc_iff aL).mp h)
  have hR_cast : aR.castSucc = j₀ := (hc_iff aR).mpr rfl
  have hR_succ : aR.succ ≠ j₀ := fun h ↦ haLR.symm ((hs_iff aR).mp h)
  have hL_succ' : aL.succ = ⟨b.1 + 1, by omega⟩ := hL_succ
  have hL_cast' : aL.castSucc ≠ ⟨b.1 + 1, by omega⟩ := hL_cast
  have hR_cast' : aR.castSucc = ⟨b.1 + 1, by omega⟩ := hR_cast
  have hR_succ' : aR.succ ≠ ⟨b.1 + 1, by omega⟩ := hR_succ
  have hkL_ne : kL ≠ 0 := div_ne_zero (hjump aL) (hx aL)
  have hkR_ne : kR ≠ 0 := div_ne_zero (hjump aR) (hx aR)
  have hvalL : segLagPhiDeriv V vL vR x 0 φ 0 b aL = -(1 / 2 : ℝ) * kL - V (φ b) / kL := by
    rw [segLagPhiDeriv_def]
    simp only [Pi.zero_apply, jointPhiDot_zero_vec, mul_zero, sub_self, neg_zero, add_zero,
      hL_succ', hL_cast', ↓reduceIte, sub_zero]
    have hibp := mul_integral_right_deriv_potentialSlopeAvg hV_c1 hVcal
      (jointPhi N vL vR φ aL.castSucc) (jointPhi N vL vR φ ⟨b.1 + 1, by omega⟩)
    have hwL := hx aL
    have hjL := hjump aL
    have hjL_eq : segJump vL vR φ aL =
        jointPhi N vL vR φ ⟨b.1 + 1, by omega⟩ - jointPhi N vL vR φ aL.castSucc := by
      rw [segJump_def, hL_succ']
    have havgL := hS aL
    rw [hL_succ', jointPhi_interior] at havgL
    have hint_eq : ∫ s in (0 : ℝ)..1, s * deriv V (jointPhi N vL vR φ aL.castSucc +
        s * (jointPhi N vL vR φ ⟨b.1 + 1, by omega⟩ - jointPhi N vL vR φ aL.castSucc)) =
        (V (φ b) - (1 / 2 : ℝ) * kL ^ 2) / segJump vL vR φ aL := by
      rw [eq_div_iff hjL, mul_comm, hjL_eq, hibp, jointPhi_interior]
      dsimp only [kL] at havgL ⊢
      linarith
    rw [hint_eq]
    dsimp only [kL] at hkL_ne ⊢
    rw [segSlope_def] at hkL_ne ⊢
    field_simp [hwL, hjL, hkL_ne]
    ring
  have hvalR : segLagPhiDeriv V vL vR x 0 φ 0 b aR = (1 / 2 : ℝ) * kR + V (φ b) / kR := by
    rw [segLagPhiDeriv_def]
    simp only [Pi.zero_apply, jointPhiDot_zero_vec, mul_zero, sub_self, neg_zero, add_zero,
      hR_cast', hR_succ', ↓reduceIte, zero_sub]
    have hibp := mul_integral_left_deriv_potentialSlopeAvg hV_c1 hVcal
      (jointPhi N vL vR φ ⟨b.1 + 1, by omega⟩) (jointPhi N vL vR φ aR.succ)
    have hwR := hx aR
    have hjR := hjump aR
    have hjR_eq : segJump vL vR φ aR =
        jointPhi N vL vR φ aR.succ - jointPhi N vL vR φ ⟨b.1 + 1, by omega⟩ := by
      rw [segJump_def, hR_cast']
    have havgR := hS aR
    rw [hR_cast', jointPhi_interior] at havgR
    have hint_eq : ∫ s in (0 : ℝ)..1, (1 - s) * deriv V (jointPhi N vL vR φ ⟨b.1 + 1, by omega⟩ +
        s * (jointPhi N vL vR φ aR.succ - jointPhi N vL vR φ ⟨b.1 + 1, by omega⟩)) =
        ((1 / 2 : ℝ) * kR ^ 2 - V (φ b)) / segJump vL vR φ aR := by
      rw [eq_div_iff hjR, mul_comm, hjR_eq, hibp, jointPhi_interior]
      dsimp only [kR] at havgR ⊢
      linarith
    rw [hint_eq]
    dsimp only [kR] at hkR_ne ⊢
    rw [segSlope_def] at hkR_ne ⊢
    field_simp [hwR, hjR, hkR_ne]
    ring
  rw [hvalL, hvalR]
  field_simp [hkL_ne, hkR_ne]
  ring

/-- **General-`N` static mech-kink slope characterization**: for a `C¹` potential `V` with
primitive `Vcal`, positive segment widths, non-flat segments, and distinct adjacent segment
slopes, `MechStaticEOM V Vcal vL vR x φ` holds if and only if
`(segSlope a)^2 = 2 * potentialSlopeAvg` on every segment `a` and
`segSlope ⟨b, _⟩ * segSlope ⟨b + 1, _⟩ = 2 * V (φ b)` at every interior joint `b`. -/
theorem mechStaticEOM_iff_slope_conditions {N : ℕ} {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y)
    (vL vR : ℝ) {x : Fin (N + 1) → ℝ} {φ : Fin (N - 1) → ℝ}
    (hx : ∀ a : Fin N, 0 < segWidth x a)
    (hjump : ∀ a : Fin N, segJump vL vR φ a ≠ 0)
    (hslope : ∀ b : Fin (N - 1),
      segSlope vL vR x φ ⟨b.1, by omega⟩ ≠ segSlope vL vR x φ ⟨b.1 + 1, by omega⟩) :
    MechStaticEOM V Vcal vL vR x φ ↔
      (∀ a : Fin N,
        (segSlope vL vR x φ a) ^ 2 =
          2 * potentialSlopeAvg V Vcal
            (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)) ∧
      (∀ b : Fin (N - 1),
        segSlope vL vR x φ ⟨b.1, by omega⟩ * segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ =
          2 * V (φ b)) := by
  have hx_ne : ∀ a : Fin N, segWidth x a ≠ 0 := fun a ↦ (hx a).ne'
  rw [MechStaticEOM_iff, mechStaticForceX_zero_iff V Vcal vL vR hx_ne φ]
  refine and_congr_right fun hS ↦ forall_congr' fun b ↦ ?_
  rw [mechJointForcePhi_static_of_slopeSq hV_c1 hVcal vL vR hx_ne hjump hS b]
  let aL : Fin N := ⟨b.1, by omega⟩
  let aR : Fin N := ⟨b.1 + 1, by omega⟩
  have hkL_ne : segSlope vL vR x φ aL ≠ 0 := div_ne_zero (hjump aL) (hx_ne aL)
  have hkR_ne : segSlope vL vR x φ aR ≠ 0 := div_ne_zero (hjump aR) (hx_ne aR)
  have hdiff_ne : segSlope vL vR x φ aR - segSlope vL vR x φ aL ≠ 0 :=
    sub_ne_zero.mpr (hslope b).symm
  have hpref_ne :
      (segSlope vL vR x φ aR - segSlope vL vR x φ aL) /
        (2 * segSlope vL vR x φ aL * segSlope vL vR x φ aR) ≠ 0 :=
    div_ne_zero hdiff_ne (mul_ne_zero (mul_ne_zero two_ne_zero hkL_ne) hkR_ne)
  rw [mul_eq_zero, or_iff_right hpref_ne, sub_eq_zero]

/-- **Pure-`φ` algebraic system for static mech-kinks**: on any static solution with positive
segment widths, strictly positive segment slopes, and distinct adjacent slopes, the interior field
values satisfy `V(φ_b) = √(potentialSlopeAvg_L * potentialSlopeAvg_R)`. -/
theorem mechStaticEOM_phi_system {N : ℕ} {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y)
    (vL vR : ℝ) {x : Fin (N + 1) → ℝ} {φ : Fin (N - 1) → ℝ}
    (hx : ∀ a : Fin N, 0 < segWidth x a)
    (hk_pos : ∀ a : Fin N, 0 < segSlope vL vR x φ a)
    (hslope : ∀ b : Fin (N - 1),
      segSlope vL vR x φ ⟨b.1, by omega⟩ ≠ segSlope vL vR x φ ⟨b.1 + 1, by omega⟩)
    (hstat : MechStaticEOM V Vcal vL vR x φ) (b : Fin (N - 1)) :
    V (φ b) =
      Real.sqrt
        (potentialSlopeAvg V Vcal
            (jointPhi N vL vR φ (⟨b.1, by omega⟩ : Fin N).castSucc)
            (jointPhi N vL vR φ (⟨b.1, by omega⟩ : Fin N).succ) *
          potentialSlopeAvg V Vcal
            (jointPhi N vL vR φ (⟨b.1 + 1, by omega⟩ : Fin N).castSucc)
            (jointPhi N vL vR φ (⟨b.1 + 1, by omega⟩ : Fin N).succ)) := by
  have hjump : ∀ a : Fin N, segJump vL vR φ a ≠ 0 := fun a ↦ by
    have hj : segJump vL vR φ a = segSlope vL vR x φ a * segWidth x a :=
      (segSlope_mul_segWidth fun h ↦ absurd h (hx a).ne').symm
    rw [hj]
    exact (mul_pos (hk_pos a) (hx a)).ne'
  obtain ⟨hS, hprod⟩ :=
    (mechStaticEOM_iff_slope_conditions hV_c1 hVcal vL vR hx hjump hslope).mp hstat
  let aL : Fin N := ⟨b.1, by omega⟩
  let aR : Fin N := ⟨b.1 + 1, by omega⟩
  set avgL := potentialSlopeAvg V Vcal (jointPhi N vL vR φ aL.castSucc)
    (jointPhi N vL vR φ aL.succ)
  set avgR := potentialSlopeAvg V Vcal (jointPhi N vL vR φ aR.castSucc)
    (jointPhi N vL vR φ aR.succ)
  have havgL_nn : 0 ≤ avgL := by
    have h1 := hS aL
    nlinarith [sq_nonneg (segSlope vL vR x φ aL)]
  have hkL_eq : segSlope vL vR x φ aL = Real.sqrt (2 * avgL) := by
    rw [← hS aL, Real.sqrt_sq (hk_pos aL).le]
  have hkR_eq : segSlope vL vR x φ aR = Real.sqrt (2 * avgR) := by
    rw [← hS aR, Real.sqrt_sq (hk_pos aR).le]
  have hb := hprod b
  change segSlope vL vR x φ aL * segSlope vL vR x φ aR = 2 * V (φ b) at hb
  rw [hkL_eq, hkR_eq, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * avgL)] at hb
  have h4 : (2 * avgL) * (2 * avgR) = (2 : ℝ) ^ 2 * (avgL * avgR) := by ring
  rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hb
  linarith

/-- **Virial equipartition identity for static mech-kinks**: at any solution of `MechStaticEOM`
with positive segment widths, `mechPotentialEnergy = mechGradientEnergy = (1 / 2) * totalMass` and
`mechEnergy V Vcal vL vR x 0 φ 0 = totalMass vL vR x φ`. -/
theorem mechStaticEOM_energy_eq_totalMass {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} {φ : Fin (N - 1) → ℝ}
    (hx : ∀ a : Fin N, 0 < segWidth x a)
    (hstat : MechStaticEOM V Vcal vL vR x φ) :
    mechEnergy V Vcal vL vR x 0 φ 0 = totalMass vL vR x φ := by
  have hx_ne : ∀ a : Fin N, segWidth x a ≠ 0 := fun a ↦ (hx a).ne'
  have hS := (mechStaticForceX_zero_iff V Vcal vL vR hx_ne φ).mp hstat.1
  have hpot : mechPotentialEnergy V Vcal vL vR x φ = (1 / 2 : ℝ) * totalMass vL vR x φ := by
    rw [mechPotentialEnergy_def, totalMass_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha := hS a
    rw [segMass_def]
    linear_combination -(1 / 2 : ℝ) * segWidth x a * ha
  rw [mechEnergy_def, mechKineticEnergy_zero_vel, mechGradientEnergy_eq_half_totalMass, hpot]
  ring

/-- **Explicit total-mass sum formula for static mech-kinks**: for any static solution with
positive segment widths, `totalMass vL vR x φ` equals
`∑ a : Fin N, |segJump vL vR φ a| * √(2 * potentialSlopeAvg ...)`. -/
theorem mechStaticEOM_totalMass_eq_sum {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} {φ : Fin (N - 1) → ℝ}
    (hx : ∀ a : Fin N, 0 < segWidth x a)
    (hstat : MechStaticEOM V Vcal vL vR x φ) :
    totalMass vL vR x φ =
      ∑ a : Fin N,
        |segJump vL vR φ a| *
          Real.sqrt (2 * potentialSlopeAvg V Vcal
            (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)) := by
  have hx_ne : ∀ a : Fin N, segWidth x a ≠ 0 := fun a ↦ (hx a).ne'
  have hS := (mechStaticForceX_zero_iff V Vcal vL vR hx_ne φ).mp hstat.1
  rw [totalMass_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [segMass_def, ← hS a, Real.sqrt_sq_eq_abs]
  have hj : segJump vL vR φ a = segSlope vL vR x φ a * segWidth x a :=
    (segSlope_mul_segWidth fun h ↦ absurd h (hx_ne a)).symm
  rw [hj, abs_mul, abs_of_pos (hx a)]
  calc
    segSlope vL vR x φ a ^ 2 * segWidth x a =
        (|segSlope vL vR x φ a| ^ 2) * segWidth x a := by rw [sq_abs]
    _ = |segSlope vL vR x φ a| * segWidth x a * |segSlope vL vR x φ a| := by ring

/-- **Explicit rest-energy sum formula for static mech-kinks**: for any static solution with
positive segment widths, `mechEnergy V Vcal vL vR x 0 φ 0` equals
`∑ a : Fin N, |segJump vL vR φ a| * √(2 * potentialSlopeAvg ...)`. -/
theorem mechStaticEOM_energy_eq_sum {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} {φ : Fin (N - 1) → ℝ}
    (hx : ∀ a : Fin N, 0 < segWidth x a)
    (hstat : MechStaticEOM V Vcal vL vR x φ) :
    mechEnergy V Vcal vL vR x 0 φ 0 =
      ∑ a : Fin N,
        |segJump vL vR φ a| *
          Real.sqrt (2 * potentialSlopeAvg V Vcal
            (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)) :=
  (mechStaticEOM_energy_eq_totalMass V Vcal vL vR hx hstat).trans
    (mechStaticEOM_totalMass_eq_sum V Vcal vL vR hx hstat)

end StaticMechKink

/-! ### 2. Continuum BPS Lower Bound -/

section BPSLowerBound

private lemma integral_comp_affine_unit {g : ℝ → ℝ} (hg : Continuous g) (φ₀ φ₁ : ℝ) :
    ∫ ξ in φ₀..φ₁, g ξ = (φ₁ - φ₀) * ∫ s in (0 : ℝ)..1, g (φ₀ + s * (φ₁ - φ₀)) := by
  let G : ℝ → ℝ := fun s ↦ ∫ ξ in φ₀..(φ₀ + s * (φ₁ - φ₀)), g ξ
  have hG : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G ((φ₁ - φ₀) * g (φ₀ + s * (φ₁ - φ₀))) s := fun s _ ↦ by
    have harg : HasDerivAt (fun τ : ℝ ↦ φ₀ + τ * (φ₁ - φ₀)) (φ₁ - φ₀) s := by
      simpa using ((hasDerivAt_id' s).mul_const (φ₁ - φ₀)).const_add φ₀
    let u := φ₀ + s * (φ₁ - φ₀)
    have hftc : HasDerivAt (fun y : ℝ ↦ ∫ ξ in φ₀..y, g ξ) (g u) u :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable φ₀ u)
        (hg.stronglyMeasurableAtFilter volume (𝓝 u)) hg.continuousAt
    refine (hftc.comp s harg).congr_deriv ?_
    ring
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ (φ₁ - φ₀) * g (φ₀ + s * (φ₁ - φ₀))) volume 0 1 :=
    (continuous_const.mul
      (hg.comp (by fun_prop : Continuous fun s : ℝ ↦ φ₀ + s * (φ₁ - φ₀)))).intervalIntegrable 0 1
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  rw [intervalIntegral.integral_const_mul] at hsub
  have hG0 : G 0 = 0 := by dsimp [G]; simp
  have hG1 : G 1 = ∫ ξ in φ₀..φ₁, g ξ := by dsimp [G]; simp
  linarith

/-- **Segment Cauchy–Schwarz inequality for `potentialSlopeAvg`**: for any continuous nonnegative
potential `V` with primitive `Vcal` and any endpoints `φ₀, φ₁ : ℝ`,
`|∫ ξ in φ₀..φ₁, √(2 * V ξ)| ≤ |φ₁ - φ₀| * √(2 * potentialSlopeAvg V Vcal φ₀ φ₁)`. -/
theorem abs_integral_sqrt_two_mul_le_potentialSlopeAvg {V Vcal : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_nonneg : ∀ ξ : ℝ, 0 ≤ V ξ)
    (hVcal : ∀ ξ : ℝ, HasDerivAt Vcal (V ξ) ξ) (φ₀ φ₁ : ℝ) :
    |∫ ξ in φ₀..φ₁, Real.sqrt (2 * V ξ)| ≤
      |φ₁ - φ₀| * Real.sqrt (2 * potentialSlopeAvg V Vcal φ₀ φ₁) := by
  let f : ℝ → ℝ := fun s ↦ Real.sqrt (2 * V (φ₀ + s * (φ₁ - φ₀)))
  have hf_cont : Continuous f :=
    Real.continuous_sqrt.comp (continuous_const.mul
      (hV_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ φ₀ + s * (φ₁ - φ₀))))
  let I : ℝ := ∫ s in (0 : ℝ)..1, f s
  let J : ℝ := 2 * potentialSlopeAvg V Vcal φ₀ φ₁
  have hJ_eq : J = 2 * ∫ s in (0 : ℝ)..1, V (φ₀ + s * (φ₁ - φ₀)) := by
    dsimp [J]
    rw [potentialSlopeAvg_eq_intervalIntegral V Vcal hV_cont hVcal φ₀ φ₁]
  have hsq_nonneg : 0 ≤ ∫ s in (0 : ℝ)..1, (f s - I) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg _
  have hsq_expand : (fun s : ℝ ↦ (f s - I) ^ 2) =
      fun s : ℝ ↦ 2 * V (φ₀ + s * (φ₁ - φ₀)) - 2 * I * f s + I ^ 2 := by
    ext s
    have hnn : 0 ≤ 2 * V (φ₀ + s * (φ₁ - φ₀)) := mul_nonneg zero_le_two (hV_nonneg _)
    dsimp [f]
    have hsq := Real.sq_sqrt hnn
    linear_combination hsq
  have hint_V : IntervalIntegrable (fun s : ℝ ↦ 2 * V (φ₀ + s * (φ₁ - φ₀))) volume 0 1 :=
    (continuous_const.mul
      (hV_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ φ₀ + s * (φ₁ - φ₀)))).intervalIntegrable
      0 1
  have hint_f : IntervalIntegrable (fun s : ℝ ↦ 2 * I * f s) volume 0 1 :=
    (continuous_const.mul hf_cont).intervalIntegrable 0 1
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ I ^ 2) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  rw [hsq_expand, intervalIntegral.integral_add (hint_V.sub hint_f) hint_c,
    intervalIntegral.integral_sub hint_V hint_f, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, one_mul, ← hJ_eq] at hsq_nonneg
  have hI_sq : I ^ 2 ≤ J := by
    change 0 ≤ J - 2 * I * I + I ^ 2 at hsq_nonneg
    nlinarith
  have hI_abs : |I| ≤ Real.sqrt J := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hI_sq
  have hg_cont : Continuous (fun ξ : ℝ ↦ Real.sqrt (2 * V ξ)) :=
    Real.continuous_sqrt.comp (continuous_const.mul hV_cont)
  rw [integral_comp_affine_unit hg_cont φ₀ φ₁, abs_mul]
  exact mul_le_mul_of_nonneg_left hI_abs (abs_nonneg _)

private lemma sum_adjacent_intervalIntegral {g : ℝ → ℝ} (hg : Continuous g) :
    ∀ (K : ℕ) (f : Fin (K + 1) → ℝ),
      (∑ a : Fin K, ∫ ξ in f a.castSucc..f a.succ, g ξ) =
        ∫ ξ in f 0..f ⟨K, Nat.lt_succ_self K⟩, g ξ
  | 0, f => by simp
  | K + 1, f => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_adjacent_intervalIntegral hg K (fun i : Fin (K + 1) ↦ f i.castSucc)
      simp_rw [Fin.succ_castSucc]
      rw [ih, Fin.castSucc_zero]
      have hL : (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)).castSucc = (Fin.last K).castSucc := rfl
      rw [hL, intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
      rfl

/-- **Segment-width AM-GM lower bound on static mech-energy**: for any `x` with positive segment
widths and any `φ`, `∑ a, |segJump a| * √(2 * potentialSlopeAvg) ≤ mechEnergy V Vcal vL vR x 0 φ 0`
whenever `potentialSlopeAvg` is nonnegative on every segment. -/
theorem mechEnergy_static_ge_sum_abs_jump_mul_sqrt {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, 0 < segWidth x a) (φ : Fin (N - 1) → ℝ)
    (havg_nn : ∀ a : Fin N,
      0 ≤ potentialSlopeAvg V Vcal
        (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)) :
    (∑ a : Fin N,
      |segJump vL vR φ a| *
        Real.sqrt (2 * potentialSlopeAvg V Vcal
          (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ))) ≤
      mechEnergy V Vcal vL vR x 0 φ 0 := by
  rw [mechEnergy_def, mechKineticEnergy_zero_vel, zero_add, mechGradientEnergy_def,
    mechPotentialEnergy_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  set w := segWidth x a
  set j := segJump vL vR φ a
  set avg := potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc)
    (jointPhi N vL vR φ a.succ)
  have hw_pos : 0 < w := hx a
  have hw_ne : w ≠ 0 := hw_pos.ne'
  have h2avg_nn : 0 ≤ 2 * avg := mul_nonneg zero_le_two (havg_nn a)
  have hsq : Real.sqrt (2 * avg) ^ 2 = 2 * avg := Real.sq_sqrt h2avg_nn
  have hj2 : |j| ^ 2 = j ^ 2 := sq_abs j
  have hdiff :
      (1 / 2 : ℝ) * ((j / w) ^ 2 * w) + w * avg - |j| * Real.sqrt (2 * avg) =
        (|j| - w * Real.sqrt (2 * avg)) ^ 2 / (2 * w) := by
    field_simp [hw_ne]
    linear_combination -hj2 - w ^ 2 * hsq
  have hnn : 0 ≤ (|j| - w * Real.sqrt (2 * avg)) ^ 2 / (2 * w) :=
    div_nonneg (sq_nonneg _) (by positivity)
  rw [segSlope_def]
  dsimp only [w, j, avg] at hdiff hnn ⊢
  linarith

/-- **Universal continuum BPS lower bound for general-`N` static mech-fields**: for any `N ≥ 1`,
any continuous nonnegative potential `V` with primitive `Vcal`, any configuration `x` with
positive segment widths, and any interior joint field values `φ`,
`|∫ ξ in vL..vR, √(2 * V ξ)| ≤ mechEnergy V Vcal vL vR x 0 φ 0`. -/
theorem mechEnergy_static_ge_bps_integral {N : ℕ} (hN : 1 ≤ N) {V Vcal : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_nonneg : ∀ ξ : ℝ, 0 ≤ V ξ)
    (hVcal : ∀ ξ : ℝ, HasDerivAt Vcal (V ξ) ξ)
    (vL vR : ℝ) {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, 0 < segWidth x a)
    (φ : Fin (N - 1) → ℝ) :
    |∫ ξ in vL..vR, Real.sqrt (2 * V ξ)| ≤ mechEnergy V Vcal vL vR x 0 φ 0 := by
  have hg_cont : Continuous (fun ξ : ℝ ↦ Real.sqrt (2 * V ξ)) :=
    Real.continuous_sqrt.comp (continuous_const.mul hV_cont)
  have hadj := sum_adjacent_intervalIntegral hg_cont N (jointPhi N vL vR φ)
  rw [jointPhi_zero, jointPhi_last hN] at hadj
  have havg_nn : ∀ a : Fin N,
      0 ≤ potentialSlopeAvg V Vcal
        (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ) := fun a ↦ by
    rw [potentialSlopeAvg_eq_intervalIntegral V Vcal hV_cont hVcal]
    exact intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ hV_nonneg _
  calc
    |∫ ξ in vL..vR, Real.sqrt (2 * V ξ)|
        = |∑ a : Fin N, ∫ ξ in jointPhi N vL vR φ a.castSucc..jointPhi N vL vR φ a.succ,
            Real.sqrt (2 * V ξ)| := by rw [hadj]
    _ ≤ ∑ a : Fin N, |∫ ξ in jointPhi N vL vR φ a.castSucc..jointPhi N vL vR φ a.succ,
          Real.sqrt (2 * V ξ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin N, |segJump vL vR φ a| *
          Real.sqrt (2 * potentialSlopeAvg V Vcal
            (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [segJump_def]
        exact abs_integral_sqrt_two_mul_le_potentialSlopeAvg hV_cont hV_nonneg hVcal _ _
    _ ≤ mechEnergy V Vcal vL vR x 0 φ 0 :=
        mechEnergy_static_ge_sum_abs_jump_mul_sqrt V Vcal vL vR hx φ havg_nn

/-- Exact Bogomolny superpotential integral `∫_{-1}^1 √(2 * phi4Potential ξ) dξ = 4 / 3` for the
double-well `φ⁴` potential. -/
theorem integral_sqrt_two_mul_phi4Potential :
    (∫ ξ in (-1 : ℝ)..1, Real.sqrt (2 * phi4Potential ξ)) = 4 / 3 := by
  have hcongr : EqOn (fun ξ : ℝ ↦ Real.sqrt (2 * phi4Potential ξ))
      (fun ξ : ℝ ↦ 1 - ξ ^ 2) (uIcc (-1 : ℝ) 1) := fun ξ hξ ↦ by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
    have h1 : 0 ≤ 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
    dsimp only
    rw [phi4Potential_def]
    have h2 : 2 * ((1 / 2 : ℝ) * (1 - ξ ^ 2) ^ 2) = (1 - ξ ^ 2) ^ 2 := by ring
    rw [h2, Real.sqrt_sq h1]
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun ξ ↦ ξ - ξ ^ 3 / 3
  have hF : ∀ ξ ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (1 - ξ ^ 2) ξ := fun ξ _ ↦ by
    refine ((hasDerivAt_id' ξ).sub ((hasDerivAt_pow 3 ξ).div_const 3)).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun ξ : ℝ ↦ 1 - ξ ^ 2).intervalIntegrable (-1) 1)]
  dsimp [F]
  norm_num

/-- **Double-well `φ⁴` static mech-kink BPS lower bound**: for any `N ≥ 1`, any configuration `x`
with positive segment widths, and any `φ : Fin (N - 1) → ℝ`,
`4 / 3 ≤ mechEnergy phi4Potential phi4Primitive (-1) 1 x 0 φ 0`. -/
theorem mechEnergy_static_phi4_ge_four_thirds {N : ℕ} (hN : 1 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, 0 < segWidth x a) (φ : Fin (N - 1) → ℝ) :
    (4 / 3 : ℝ) ≤ mechEnergy phi4Potential phi4Primitive (-1) 1 x 0 φ 0 := by
  have hcont : Continuous phi4Potential := by
    have hfn : phi4Potential = fun ξ : ℝ ↦ (1 / 2 : ℝ) * (1 - ξ ^ 2) ^ 2 :=
      funext phi4Potential_def
    rw [hfn]; fun_prop
  have hbps := mechEnergy_static_ge_bps_integral hN hcont phi4Potential_nonneg
    hasDerivAt_phi4Primitive (-1) 1 hx φ
  rw [integral_sqrt_two_mul_phi4Potential, abs_of_pos (by norm_num)] at hbps
  exact hbps

end BPSLowerBound

/-! ### 3. General-`N` Lorentz Boost of Static Solutions -/

section LorentzBoost

/-- Lorentz-contracted uniformly moving joint trajectory
`x_boost v x_stat t i = v * t + √(1 - v^2) * x_stat i` obtained by boosting a static configuration
`x_stat` to velocity `v`. -/
def x_boost {N : ℕ} (v : ℝ) (x_stat : Fin (N + 1) → ℝ) (t : ℝ) (i : Fin (N + 1)) : ℝ :=
  v * t + Real.sqrt (1 - v ^ 2) * x_stat i

/-- Definitional unfolding lemma for `x_boost`. -/
theorem x_boost_def {N : ℕ} (v : ℝ) (x_stat : Fin (N + 1) → ℝ) (t : ℝ) (i : Fin (N + 1)) :
    x_boost v x_stat t i = v * t + Real.sqrt (1 - v ^ 2) * x_stat i := rfl

/-- Pointwise evaluation lemma for `x_boost`. -/
@[simp]
theorem x_boost_apply {N : ℕ} (v : ℝ) (x_stat : Fin (N + 1) → ℝ) (t : ℝ) (i : Fin (N + 1)) :
    x_boost v x_stat t i = v * t + Real.sqrt (1 - v ^ 2) * x_stat i := rfl

/-- Lorentz length contraction of every segment width:
`segWidth (x_boost v x_stat t) a = √(1 - v^2) * segWidth x_stat a`. -/
theorem segWidth_x_boost {N : ℕ} (v : ℝ) (x_stat : Fin (N + 1) → ℝ) (t : ℝ) (a : Fin N) :
    segWidth (x_boost v x_stat t) a = Real.sqrt (1 - v ^ 2) * segWidth x_stat a := by
  simp only [segWidth_def, x_boost_apply]
  ring

/-- Inverse Lorentz scaling of every segment slope:
`segSlope vL vR (x_boost v x_stat t) φ a = segSlope vL vR x_stat φ a / √(1 - v^2)`. -/
theorem segSlope_x_boost {N : ℕ} (vL vR v : ℝ) (x_stat : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (t : ℝ) (a : Fin N) :
    segSlope vL vR (x_boost v x_stat t) φ a =
      segSlope vL vR x_stat φ a / Real.sqrt (1 - v ^ 2) := by
  rw [segSlope_def, segSlope_def, segWidth_x_boost, div_div, mul_comm (Real.sqrt (1 - v ^ 2))]

private lemma segVelTraceA_x_boost {N : ℕ} (vL vR v : ℝ) (x_stat : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (t : ℝ) (a : Fin N) :
    segVelTraceA vL vR (x_boost v x_stat t) (fun _ ↦ v) φ 0 a =
      -(segSlope vL vR x_stat φ a / Real.sqrt (1 - v ^ 2)) * v := by
  rw [segVelTraceA_def, jointPhiDot_zero_vec, segSlope_x_boost]
  ring

private lemma segVelTraceB_x_boost {N : ℕ} (vL vR v : ℝ) (x_stat : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (t : ℝ) (a : Fin N) :
    segVelTraceB vL vR (x_boost v x_stat t) (fun _ ↦ v) φ 0 a =
      -(segSlope vL vR x_stat φ a / Real.sqrt (1 - v ^ 2)) * v := by
  rw [segVelTraceB_def, jointPhiDot_zero_vec, segSlope_x_boost]
  ring

/-- **Exact Lorentz contraction scaling of `mechLagrangian`**: at uniform joint velocity `v`
(`|v| < 1`) and constant joint field values `φ`,
`mechLagrangian V Vcal vL vR (x_boost v y t) (fun _ ↦ v) φ 0 = √(1 - v^2) * L_M^stat(y, φ)`. -/
theorem mechLagrangian_x_boost_eq {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {v : ℝ} (hv : |v| < 1) (y : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (t : ℝ) :
    mechLagrangian V Vcal vL vR (x_boost v y t) (fun _ ↦ v) φ 0 =
      Real.sqrt (1 - v ^ 2) * mechLagrangian V Vcal vL vR y 0 φ 0 := by
  have hv_bd := abs_lt.mp hv
  have hv_sq : 0 < 1 - v ^ 2 := by nlinarith
  set γi := Real.sqrt (1 - v ^ 2)
  have hγ_ne : γi ≠ 0 := Real.sqrt_ne_zero'.mpr hv_sq
  have hγ_sq : γi ^ 2 = 1 - v ^ 2 := Real.sq_sqrt hv_sq.le
  have hkin : mechKineticEnergy vL vR (x_boost v y t) (fun _ ↦ v) φ 0 =
      (v ^ 2 / γi) * mechGradientEnergy vL vR y φ := by
    rw [mechKineticEnergy_eq_traceForm, mechGradientEnergy_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [segWidth_x_boost, segVelTraceA_x_boost, segVelTraceB_x_boost]
    change (γi * segWidth y a / 6) *
        ((-(segSlope vL vR y φ a / γi) * v) ^ 2 +
          (-(segSlope vL vR y φ a / γi) * v) * (-(segSlope vL vR y φ a / γi) * v) +
          (-(segSlope vL vR y φ a / γi) * v) ^ 2) =
      v ^ 2 / γi * (1 / 2 * (segSlope vL vR y φ a ^ 2 * segWidth y a))
    field_simp [hγ_ne]
    ring
  have hgrad : mechGradientEnergy vL vR (x_boost v y t) φ =
      (1 / γi) * mechGradientEnergy vL vR y φ := by
    rw [mechGradientEnergy_def, mechGradientEnergy_def, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [segWidth_x_boost, segSlope_x_boost]
    change 1 / 2 * ((segSlope vL vR y φ a / γi) ^ 2 * (γi * segWidth y a)) =
      1 / γi * (1 / 2 * (segSlope vL vR y φ a ^ 2 * segWidth y a))
    field_simp [hγ_ne]
  have hpot : mechPotentialEnergy V Vcal vL vR (x_boost v y t) φ =
      γi * mechPotentialEnergy V Vcal vL vR y φ := by
    rw [mechPotentialEnergy_def, mechPotentialEnergy_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [segWidth_x_boost]
    change (γi * segWidth y a) * _ = γi * (segWidth y a * _)
    ring
  rw [mechLagrangian_def, mechLagrangian_def, mechKineticEnergy_zero_vel, hkin, hgrad, hpot]
  change (v ^ 2 / γi) * mechGradientEnergy vL vR y φ -
      (1 / γi) * mechGradientEnergy vL vR y φ -
      γi * mechPotentialEnergy V Vcal vL vR y φ =
    γi * (0 - mechGradientEnergy vL vR y φ - mechPotentialEnergy V Vcal vL vR y φ)
  field_simp [hγ_ne]
  linear_combination mechGradientEnergy vL vR y φ * hγ_sq

/-- **General-`N` Lorentz boost theorem**: for any static solution `(x_stat, φ_stat)` satisfying
`MechStaticEOM V Vcal vL vR x_stat φ_stat` and any boost velocity `|v| < 1`, the Lorentz-contracted
uniformly moving trajectory `(x_boost v x_stat, fun _ ↦ φ_stat)` solves the full coupled
`MechEulerLagrange` system. -/
theorem mechStaticBoost_is_eom {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x_stat : Fin (N + 1) → ℝ} {φ_stat : Fin (N - 1) → ℝ}
    (hstat : MechStaticEOM V Vcal vL vR x_stat φ_stat)
    {v : ℝ} (hv : |v| < 1) :
    MechEulerLagrange V Vcal vL vR (x_boost v x_stat) (fun _ ↦ φ_stat) := by
  have hv_bd := abs_lt.mp hv
  have hv_sq : 0 < 1 - v ^ 2 := by nlinarith
  set γi := Real.sqrt (1 - v ^ 2)
  have hγ_ne : γi ≠ 0 := Real.sqrt_ne_zero'.mpr hv_sq
  have hxd : ∀ s : ℝ,
      (fun j : Fin (N + 1) ↦ deriv (fun τ : ℝ ↦ x_boost v x_stat τ j) s) = fun _ ↦ v := by
    intro s
    ext j
    have hd : HasDerivAt (fun τ : ℝ ↦ v * τ + γi * x_stat j) v s :=
      (((hasDerivAt_id' s).const_mul v).add_const (γi * x_stat j)).congr_deriv (by ring)
    exact hd.deriv
  have hpd : ∀ s : ℝ, (fun c : Fin (N - 1) ↦ deriv (fun _ : ℝ ↦ φ_stat c) s) = 0 :=
    fun s ↦ funext fun c ↦ deriv_const s (φ_stat c)
  have hmomX_const : ∀ (i : Fin (N + 1)) (s : ℝ),
      mechJointMomentumX V Vcal vL vR (x_boost v x_stat s) (fun _ ↦ v) φ_stat 0 i =
        mechJointMomentumX V Vcal vL vR (x_boost v x_stat 0) (fun _ ↦ v) φ_stat 0 i := by
    intro i s
    simp only [mechJointMomentumX_eq_sum, segWidth_x_boost, segSlope_x_boost,
      segVelTraceA_x_boost, segVelTraceB_x_boost]
  have hmomPhi_const : ∀ (b : Fin (N - 1)) (s : ℝ),
      mechJointMomentumPhi V Vcal vL vR (x_boost v x_stat s) (fun _ ↦ v) φ_stat 0 b =
        mechJointMomentumPhi V Vcal vL vR (x_boost v x_stat 0) (fun _ ↦ v) φ_stat 0 b := by
    intro b s
    simp only [mechJointMomentumPhi_eq_sum, segWidth_x_boost,
      segVelTraceA_x_boost, segVelTraceB_x_boost]
  have hForceX : ∀ (t : ℝ) (i : Fin (N + 1)),
      mechJointForceX V Vcal vL vR (x_boost v x_stat t) (fun _ ↦ v) φ_stat 0 i = 0 := by
    intro t i
    let g : ℝ → ℝ := fun w ↦ mechLagrangian V Vcal vL vR (Function.update x_stat i w) 0 φ_stat 0
    have hupd : ∀ u : ℝ,
        Function.update (x_boost v x_stat t) i u =
          x_boost v (Function.update x_stat i (γi⁻¹ * (u - v * t))) t := fun u ↦ by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, x_boost_apply]
        change u = v * t + γi * (γi⁻¹ * (u - v * t))
        field_simp [hγ_ne]; ring
      · simp [Function.update_of_ne hj, x_boost_apply]
    have hfun : (fun u : ℝ ↦
        mechLagrangian V Vcal vL vR (Function.update (x_boost v x_stat t) i u)
          (fun _ ↦ v) φ_stat 0) =
        fun u : ℝ ↦ γi * g (γi⁻¹ * (u - v * t)) := by
      ext u
      rw [hupd u, mechLagrangian_x_boost_eq V Vcal vL vR hv]
    have hd1 : deriv (fun u : ℝ ↦ γi * g (γi⁻¹ * (u - v * t))) (x_boost v x_stat t i) =
        γi * deriv (fun u : ℝ ↦ g (γi⁻¹ * (u - v * t))) (x_boost v x_stat t i) :=
      deriv_const_mul_field γi
    have hd2 : deriv (fun u : ℝ ↦ g (γi⁻¹ * (u - v * t))) (x_boost v x_stat t i) =
        deriv (fun z : ℝ ↦ g (γi⁻¹ * z)) (x_boost v x_stat t i - v * t) :=
      deriv_comp_sub_const (f := fun z : ℝ ↦ g (γi⁻¹ * z)) (a := v * t) (x_boost v x_stat t i)
    have hd3 : deriv (fun z : ℝ ↦ g (γi⁻¹ * z)) (x_boost v x_stat t i - v * t) =
        γi⁻¹ • deriv g (γi⁻¹ * (x_boost v x_stat t i - v * t)) :=
      deriv_comp_mul_left (f := g) (c := γi⁻¹) (x_boost v x_stat t i - v * t)
    have hpt : γi⁻¹ * (x_boost v x_stat t i - v * t) = x_stat i := by
      rw [x_boost_apply]
      change γi⁻¹ * (v * t + γi * x_stat i - v * t) = x_stat i
      field_simp [hγ_ne]; ring
    rw [mechJointForceX_def, hfun, hd1, hd2, hd3, smul_eq_mul, hpt]
    have hg0 : deriv g (x_stat i) = 0 := by
      rw [← mechJointForceX_def]
      exact hstat.1 i
    rw [hg0, mul_zero, mul_zero]
  have hForcePhi : ∀ (t : ℝ) (b : Fin (N - 1)),
      mechJointForcePhi V Vcal vL vR (x_boost v x_stat t) (fun _ ↦ v) φ_stat 0 b = 0 := by
    intro t b
    have hfun : (fun u : ℝ ↦
        mechLagrangian V Vcal vL vR (x_boost v x_stat t) (fun _ ↦ v)
          (Function.update φ_stat b u) 0) =
        fun u : ℝ ↦ γi *
          mechLagrangian V Vcal vL vR x_stat 0 (Function.update φ_stat b u) 0 :=
      funext fun u ↦ mechLagrangian_x_boost_eq V Vcal vL vR hv x_stat
        (Function.update φ_stat b u) t
    rw [mechJointForcePhi_def, hfun, deriv_const_mul_field, ← mechJointForcePhi_def, hstat.2 b,
      mul_zero]
  refine ⟨fun t i ↦ ?_, fun t b ↦ ?_⟩
  · simp_rw [hxd, hpd, hmomX_const i, hForceX t i]
    exact hasDerivAt_const t _
  · simp_rw [hxd, hpd, hmomPhi_const b, hForcePhi t b]
    exact hasDerivAt_const t _

/-- **Relativistic energy of a boosted general-`N` static solution**:
`mechEnergy V Vcal vL vR (x_boost v x_stat t) (fun _ ↦ v) φ_stat 0 = E_stat / √(1 - v^2)`. -/
theorem mechStaticBoost_energy_eq {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x_stat : Fin (N + 1) → ℝ} {φ_stat : Fin (N - 1) → ℝ}
    (hx : ∀ a : Fin N, 0 < segWidth x_stat a)
    (hstat : MechStaticEOM V Vcal vL vR x_stat φ_stat)
    {v : ℝ} (hv : |v| < 1) (t : ℝ) :
    mechEnergy V Vcal vL vR (x_boost v x_stat t) (fun _ ↦ v) φ_stat 0 =
      mechEnergy V Vcal vL vR x_stat 0 φ_stat 0 / Real.sqrt (1 - v ^ 2) := by
  have hv_bd := abs_lt.mp hv
  have hv_sq : 0 < 1 - v ^ 2 := by nlinarith
  set γi := Real.sqrt (1 - v ^ 2)
  have hγ_ne : γi ≠ 0 := Real.sqrt_ne_zero'.mpr hv_sq
  have hγ_sq : γi ^ 2 = 1 - v ^ 2 := Real.sq_sqrt hv_sq.le
  have hM := mechStaticEOM_energy_eq_totalMass V Vcal vL vR hx hstat
  have hpot_stat : mechPotentialEnergy V Vcal vL vR x_stat φ_stat =
      (1 / 2 : ℝ) * totalMass vL vR x_stat φ_stat := by
    have he := mechEnergy_def V Vcal vL vR x_stat 0 φ_stat 0
    rw [mechKineticEnergy_zero_vel, mechGradientEnergy_eq_half_totalMass, hM] at he
    linarith
  have hkin : mechKineticEnergy vL vR (x_boost v x_stat t) (fun _ ↦ v) φ_stat 0 =
      (v ^ 2 / (2 * γi)) * totalMass vL vR x_stat φ_stat := by
    rw [mechKineticEnergy_eq_traceForm, totalMass_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [segWidth_x_boost, segVelTraceA_x_boost, segVelTraceB_x_boost, segMass_def]
    change (γi * segWidth x_stat a / 6) *
        ((-(segSlope vL vR x_stat φ_stat a / γi) * v) ^ 2 +
          (-(segSlope vL vR x_stat φ_stat a / γi) * v) *
            (-(segSlope vL vR x_stat φ_stat a / γi) * v) +
          (-(segSlope vL vR x_stat φ_stat a / γi) * v) ^ 2) =
      v ^ 2 / (2 * γi) * (segSlope vL vR x_stat φ_stat a ^ 2 * segWidth x_stat a)
    field_simp [hγ_ne]
    ring
  have hgrad : mechGradientEnergy vL vR (x_boost v x_stat t) φ_stat =
      (1 / (2 * γi)) * totalMass vL vR x_stat φ_stat := by
    rw [mechGradientEnergy_def, totalMass_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [segWidth_x_boost, segSlope_x_boost, segMass_def]
    change 1 / 2 * ((segSlope vL vR x_stat φ_stat a / γi) ^ 2 * (γi * segWidth x_stat a)) =
      1 / (2 * γi) * (segSlope vL vR x_stat φ_stat a ^ 2 * segWidth x_stat a)
    field_simp [hγ_ne]
  have hpot : mechPotentialEnergy V Vcal vL vR (x_boost v x_stat t) φ_stat =
      (γi / 2) * totalMass vL vR x_stat φ_stat := by
    have hp : mechPotentialEnergy V Vcal vL vR (x_boost v x_stat t) φ_stat =
        γi * mechPotentialEnergy V Vcal vL vR x_stat φ_stat := by
      rw [mechPotentialEnergy_def, mechPotentialEnergy_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [segWidth_x_boost]
      change (γi * segWidth x_stat a) * _ = γi * (segWidth x_stat a * _)
      ring
    rw [hp, hpot_stat]
    ring
  rw [mechEnergy_def, hkin, hgrad, hpot, hM]
  change (v ^ 2 / (2 * γi)) * totalMass vL vR x_stat φ_stat +
      (1 / (2 * γi)) * totalMass vL vR x_stat φ_stat +
      (γi / 2) * totalMass vL vR x_stat φ_stat =
    totalMass vL vR x_stat φ_stat / γi
  field_simp [hγ_ne]
  linear_combination totalMass vL vR x_stat φ_stat * hγ_sq

/-- **Relativistic canonical momentum of a boosted general-`N` static solution**:
`mechMomentum vL vR (x_boost v x_stat t) (fun _ ↦ v) φ_stat 0 = v * E_stat / √(1 - v^2)`. -/
theorem mechStaticBoost_momentum_eq {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x_stat : Fin (N + 1) → ℝ} {φ_stat : Fin (N - 1) → ℝ}
    (hx : ∀ a : Fin N, 0 < segWidth x_stat a)
    (hstat : MechStaticEOM V Vcal vL vR x_stat φ_stat)
    {v : ℝ} (hv : |v| < 1) (t : ℝ) :
    mechMomentum vL vR (x_boost v x_stat t) (fun _ ↦ v) φ_stat 0 =
      v * mechEnergy V Vcal vL vR x_stat 0 φ_stat 0 / Real.sqrt (1 - v ^ 2) := by
  have hv_bd := abs_lt.mp hv
  have hv_sq : 0 < 1 - v ^ 2 := by nlinarith
  set γi := Real.sqrt (1 - v ^ 2)
  have hγ_ne : γi ≠ 0 := Real.sqrt_ne_zero'.mpr hv_sq
  rw [mechStaticEOM_energy_eq_totalMass V Vcal vL vR hx hstat, mechMomentum_def, totalMass_def,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hj : segJump vL vR φ_stat a = segSlope vL vR x_stat φ_stat a * segWidth x_stat a :=
    (segSlope_mul_segWidth fun h ↦ absurd h (hx a).ne').symm
  rw [mechSegMomentum_def, segAvgVel_def, segVelTraceA_x_boost, segVelTraceB_x_boost, segMass_def,
    hj]
  change (segSlope vL vR x_stat φ_stat a * segWidth x_stat a) *
      (-(1 / 2 : ℝ) * (-(segSlope vL vR x_stat φ_stat a / γi) * v +
        -(segSlope vL vR x_stat φ_stat a / γi) * v)) =
    v * (segSlope vL vR x_stat φ_stat a ^ 2 * segWidth x_stat a) / γi
  field_simp [hγ_ne]
  ring

/-- **Relativistic mass-shell identity `E^2 - P^2 = E_stat^2`** for any boosted static solution. -/
theorem mechStaticBoost_mass_shell_eq {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x_stat : Fin (N + 1) → ℝ} {φ_stat : Fin (N - 1) → ℝ}
    (hx : ∀ a : Fin N, 0 < segWidth x_stat a)
    (hstat : MechStaticEOM V Vcal vL vR x_stat φ_stat)
    {v : ℝ} (hv : |v| < 1) (t : ℝ) :
    (mechEnergy V Vcal vL vR (x_boost v x_stat t) (fun _ ↦ v) φ_stat 0) ^ 2 -
      (mechMomentum vL vR (x_boost v x_stat t) (fun _ ↦ v) φ_stat 0) ^ 2 =
      (mechEnergy V Vcal vL vR x_stat 0 φ_stat 0) ^ 2 := by
  have hv_bd := abs_lt.mp hv
  have hv_sq : 0 < 1 - v ^ 2 := by nlinarith
  rw [mechStaticBoost_energy_eq V Vcal vL vR hx hstat hv t,
    mechStaticBoost_momentum_eq V Vcal vL vR hx hstat hv t,
    div_pow, div_pow, Real.sq_sqrt hv_sq.le]
  field_simp [hv_sq.ne']

end LorentzBoost

/-! ### 4. Vacuum Segment Decoupling and Boundary Joint Ejection -/

section VacuumAndEjection

/-- **Vacuum-segment vanishing theorem**: if segment `a₀` lies in a vacuum `v₀`
(`φ_{a₀} = φ_{a₀+1} = v₀`, `φ̇_{a₀} = φ̇_{a₀+1} = 0`, `V v₀ = 0`), then segment `a₀` contributes
`0` to kinetic energy, gradient energy, potential energy, and canonical momentum regardless of its
width `segWidth x a₀` and joint velocities `xdot`. -/
theorem mechLagrangian_vacuum_segment_zero {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ)
    (a₀ : Fin N) {v₀ : ℝ}
    (hφL : jointPhi N vL vR φ a₀.castSucc = v₀)
    (hφR : jointPhi N vL vR φ a₀.succ = v₀)
    (hφdotL : jointPhiDot N phidot a₀.castSucc = 0)
    (hφdotR : jointPhiDot N phidot a₀.succ = 0)
    (hv₀ : V v₀ = 0) :
    segWidth x a₀ *
        ((1 / 6 : ℝ) * (segJumpDot N phidot a₀ - segSlope vL vR x φ a₀ * segWidthDot xdot a₀) ^ 2 +
          (1 / 2 : ℝ) * segVelTraceA vL vR x xdot φ phidot a₀ *
            segVelTraceB vL vR x xdot φ phidot a₀) = 0 ∧
      (1 / 2 : ℝ) * (segSlope vL vR x φ a₀) ^ 2 * segWidth x a₀ = 0 ∧
      segWidth x a₀ *
        potentialSlopeAvg V Vcal (jointPhi N vL vR φ a₀.castSucc)
          (jointPhi N vL vR φ a₀.succ) = 0 ∧
      mechSegMomentum vL vR x xdot φ phidot a₀ = 0 := by
  have hj : segJump vL vR φ a₀ = 0 := by rw [segJump_def, hφR, hφL, sub_self]
  have hk : segSlope vL vR x φ a₀ = 0 := by rw [segSlope_def, hj, zero_div]
  have hjd : segJumpDot N phidot a₀ = 0 := by rw [segJumpDot_def, hφdotR, hφdotL, sub_self]
  have hA : segVelTraceA vL vR x xdot φ phidot a₀ = 0 := by
    rw [segVelTraceA_def, hφdotR, hk, zero_mul, sub_self]
  have hB : segVelTraceB vL vR x xdot φ phidot a₀ = 0 := by
    rw [segVelTraceB_def, hφdotL, hk, zero_mul, sub_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hjd, hk, hA, hB]; ring
  · rw [hk]; ring
  · rw [hφL, hφR, potentialSlopeAvg_self, hv₀, mul_zero]
  · rw [mechSegMomentum_def, hj, zero_mul]

/-- **Free mech-kink gas segment erasure**: when segment `a₀` lies in a vacuum `v₀`,
`mechLagrangian` equals the sum over `Finset.univ.erase a₀` of the remaining segments, completely
decoupling the left and right subsystems from `segWidth x a₀`. -/
theorem mechLagrangian_eq_sum_erase_vacuum_segment {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ)
    (a₀ : Fin N) {v₀ : ℝ}
    (hφL : jointPhi N vL vR φ a₀.castSucc = v₀)
    (hφR : jointPhi N vL vR φ a₀.succ = v₀)
    (hφdotL : jointPhiDot N phidot a₀.castSucc = 0)
    (hφdotR : jointPhiDot N phidot a₀.succ = 0)
    (hv₀ : V v₀ = 0) :
    mechLagrangian V Vcal vL vR x xdot φ phidot =
      ∑ a ∈ Finset.univ.erase a₀,
        (segWidth x a *
          ((1 / 6 : ℝ) * (segJumpDot N phidot a - segSlope vL vR x φ a * segWidthDot xdot a) ^ 2 +
            (1 / 2 : ℝ) * segVelTraceA vL vR x xdot φ phidot a *
              segVelTraceB vL vR x xdot φ phidot a) -
          (1 / 2 : ℝ) * (segSlope vL vR x φ a) ^ 2 * segWidth x a -
          segWidth x a *
            potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc)
              (jointPhi N vL vR φ a.succ)) := by
  obtain ⟨hK, hG, hP, _⟩ :=
    mechLagrangian_vacuum_segment_zero V Vcal vL vR x xdot φ phidot a₀
      hφL hφR hφdotL hφdotR hv₀
  have hG' : (1 / 2 : ℝ) * (segSlope vL vR x φ a₀ ^ 2 * segWidth x a₀) = 0 := by linarith
  rw [mechLagrangian_def, mechKineticEnergy_def, mechGradientEnergy_def, mechPotentialEnergy_def,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀), hK, hG', hP]
  have h0 : (0 : ℝ) - 0 - 0 = 0 := by ring
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma jointPhi_succ_eject_left {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ)
    (φ : Fin ((N + 1) - 1) → ℝ) (hφ0 : φ ⟨0, hN⟩ = vL) (i : Fin (N + 1)) :
    jointPhi (N + 1) vL vR φ i.succ =
      jointPhi N vL vR (fun b : Fin (N - 1) ↦ φ ⟨b.1 + 1, by omega⟩) i := by
  rcases i with ⟨iv, isLt⟩
  by_cases hi0 : iv = 0
  · subst hi0
    have hs : (⟨0, isLt⟩ : Fin (N + 1)).succ =
        ⟨(⟨0, hN⟩ : Fin ((N + 1) - 1)).1 + 1, by omega⟩ := rfl
    have hz : (⟨0, isLt⟩ : Fin (N + 1)) = 0 := rfl
    rw [hs, hz, jointPhi_interior, hφ0, jointPhi_zero]
  · by_cases hiN : iv < N
    · let b : Fin (N - 1) := ⟨iv - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hiN⟩
      let b' : Fin ((N + 1) - 1) := ⟨b.1 + 1, by omega⟩
      have hi : (⟨iv, isLt⟩ : Fin (N + 1)) = ⟨b.1 + 1, by omega⟩ := by ext; dsimp [b]; omega
      have hs : (⟨iv, isLt⟩ : Fin (N + 1)).succ = ⟨b'.1 + 1, by omega⟩ := by
        ext; simp [b', b]; omega
      rw [hs, hi, jointPhi_interior, jointPhi_interior]
    · have hiv : iv = N := by omega
      have hi : (⟨iv, isLt⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hiv
      have hs : (⟨iv, isLt⟩ : Fin (N + 1)).succ = ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ :=
        Fin.ext (by simp [hiv])
      rw [hs, hi, jointPhi_last (by omega : 1 ≤ N + 1), jointPhi_last hN]

private lemma jointPhiDot_succ_eject_left {N : ℕ} (hN : 1 ≤ N)
    (phidot : Fin ((N + 1) - 1) → ℝ) (hpd0 : phidot ⟨0, hN⟩ = 0) (i : Fin (N + 1)) :
    jointPhiDot (N + 1) phidot i.succ =
      jointPhiDot N (fun b : Fin (N - 1) ↦ phidot ⟨b.1 + 1, by omega⟩) i := by
  rw [jointPhiDot_def, jointPhiDot_def]
  exact jointPhi_succ_eject_left hN 0 0 phidot hpd0 i

private lemma mechComponents_eject_left {N : ℕ} (hN : 1 ≤ N) (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (hvL : V vL = 0)
    (x xdot : Fin ((N + 1) + 1) → ℝ)
    (φ phidot : Fin ((N + 1) - 1) → ℝ)
    (hφ0 : φ ⟨0, hN⟩ = vL) (hpd0 : phidot ⟨0, hN⟩ = 0) :
    let φ' : Fin (N - 1) → ℝ := fun b ↦ φ ⟨b.1 + 1, by omega⟩
    let phidot' : Fin (N - 1) → ℝ := fun b ↦ phidot ⟨b.1 + 1, by omega⟩
    mechKineticEnergy vL vR x xdot φ phidot =
        mechKineticEnergy vL vR (Fin.tail x) (Fin.tail xdot) φ' phidot' ∧
      mechGradientEnergy vL vR x φ = mechGradientEnergy vL vR (Fin.tail x) φ' ∧
      mechPotentialEnergy V Vcal vL vR x φ =
        mechPotentialEnergy V Vcal vL vR (Fin.tail x) φ' ∧
      mechMomentum vL vR x xdot φ phidot =
        mechMomentum vL vR (Fin.tail x) (Fin.tail xdot) φ' phidot' := by
  intro φ' phidot'
  have h0_φL : jointPhi (N + 1) vL vR φ (0 : Fin (N + 1)).castSucc = vL :=
    jointPhi_zero (N + 1) vL vR φ
  have h0_φR : jointPhi (N + 1) vL vR φ (0 : Fin (N + 1)).succ = vL := by
    rw [jointPhi_succ_eject_left hN vL vR φ hφ0 0, jointPhi_zero]
  have h0_pdL : jointPhiDot (N + 1) phidot (0 : Fin (N + 1)).castSucc = 0 :=
    jointPhiDot_zero (N + 1) phidot
  have h0_pdR : jointPhiDot (N + 1) phidot (0 : Fin (N + 1)).succ = 0 := by
    rw [jointPhiDot_succ_eject_left hN phidot hpd0 0, jointPhiDot_zero]
  obtain ⟨hK0, hG0, hP0, hM0⟩ :=
    mechLagrangian_vacuum_segment_zero V Vcal vL vR x xdot φ phidot 0
      h0_φL h0_φR h0_pdL h0_pdR hvL
  have hw_succ : ∀ a : Fin N, segWidth x a.succ = segWidth (Fin.tail x) a := fun a ↦ by
    simp only [segWidth_def, Fin.tail, Fin.castSucc_succ]
  have hj_succ : ∀ a : Fin N, segJump vL vR φ a.succ = segJump vL vR φ' a := fun a ↦ by
    rw [segJump_def, segJump_def, Fin.castSucc_succ,
      jointPhi_succ_eject_left hN vL vR φ hφ0 a.succ,
      jointPhi_succ_eject_left hN vL vR φ hφ0 a.castSucc]
  have hk_succ : ∀ a : Fin N, segSlope vL vR x φ a.succ = segSlope vL vR (Fin.tail x) φ' a :=
    fun a ↦ by rw [segSlope_def, segSlope_def, hj_succ a, hw_succ a]
  have hjd_succ : ∀ a : Fin N, segJumpDot (N + 1) phidot a.succ = segJumpDot N phidot' a :=
    fun a ↦ by
      rw [segJumpDot_def, segJumpDot_def, Fin.castSucc_succ,
        jointPhiDot_succ_eject_left hN phidot hpd0 a.succ,
        jointPhiDot_succ_eject_left hN phidot hpd0 a.castSucc]
  have hwd_succ : ∀ a : Fin N, segWidthDot xdot a.succ = segWidthDot (Fin.tail xdot) a := fun a ↦ by
    simp only [segWidthDot_def, Fin.tail, Fin.castSucc_succ]
  have hA_succ : ∀ a : Fin N,
      segVelTraceA vL vR x xdot φ phidot a.succ =
        segVelTraceA vL vR (Fin.tail x) (Fin.tail xdot) φ' phidot' a := fun a ↦ by
    rw [segVelTraceA_def, segVelTraceA_def, jointPhiDot_succ_eject_left hN phidot hpd0 a.succ,
      hk_succ a]
    rfl
  have hB_succ : ∀ a : Fin N,
      segVelTraceB vL vR x xdot φ phidot a.succ =
        segVelTraceB vL vR (Fin.tail x) (Fin.tail xdot) φ' phidot' a := fun a ↦ by
    rw [segVelTraceB_def, segVelTraceB_def, Fin.castSucc_succ,
      jointPhiDot_succ_eject_left hN phidot hpd0 a.castSucc, hk_succ a]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mechKineticEnergy_def, mechKineticEnergy_def, Fin.sum_univ_succ, hK0, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hw_succ, hjd_succ, hk_succ, hwd_succ, hA_succ, hB_succ]
  · rw [mechGradientEnergy_def, mechGradientEnergy_def, Fin.sum_univ_succ]
    have hG0' : (segSlope vL vR x φ 0) ^ 2 * segWidth x 0 = 0 := by linarith
    rw [hG0', zero_add]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hk_succ, hw_succ]
  · rw [mechPotentialEnergy_def, mechPotentialEnergy_def, Fin.sum_univ_succ, hP0, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hw_succ, Fin.castSucc_succ,
      jointPhi_succ_eject_left hN vL vR φ hφ0 a.castSucc,
      jointPhi_succ_eject_left hN vL vR φ hφ0 a.succ]
  · rw [mechMomentum_def, mechMomentum_def, Fin.sum_univ_succ, hM0, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mechSegMomentum_def, mechSegMomentum_def, segAvgVel_def, segAvgVel_def,
      hj_succ, hA_succ, hB_succ]

/-- **Left boundary joint ejection for `mechLagrangian`**: for `N ≥ 1`, if the leftmost interior
joint lies in the left vacuum (`φ_1 = vL`, `φ̇_1 = 0`) with `V vL = 0`, the `(N + 1)`-segment
`mechLagrangian` reduces identically to the `N`-segment `mechLagrangian` on the remaining `N`
segments (`Fin.tail x`, `Fin.tail xdot`), independent of `x 0` and `xdot 0`. -/
theorem mechLagrangian_eject_left {N : ℕ} (hN : 1 ≤ N) (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (hvL : V vL = 0)
    (x xdot : Fin ((N + 1) + 1) → ℝ)
    (φ phidot : Fin ((N + 1) - 1) → ℝ)
    (hφ0 : φ ⟨0, hN⟩ = vL) (hpd0 : phidot ⟨0, hN⟩ = 0) :
    mechLagrangian V Vcal vL vR x xdot φ phidot =
      mechLagrangian V Vcal vL vR (Fin.tail x) (Fin.tail xdot)
        (fun b : Fin (N - 1) ↦ φ ⟨b.1 + 1, by omega⟩)
        (fun b : Fin (N - 1) ↦ phidot ⟨b.1 + 1, by omega⟩) := by
  obtain ⟨hK, hG, hP, _⟩ :=
    mechComponents_eject_left hN V Vcal vL vR hvL x xdot φ phidot hφ0 hpd0
  rw [mechLagrangian_def, mechLagrangian_def, hK, hG, hP]

/-- **Left boundary joint ejection for `mechEnergy` and `mechMomentum`**: under `φ_1 = vL`,
`φ̇_1 = 0`, and `V vL = 0`, both total energy and total momentum of the `(N + 1)`-segment
configuration equal those of the `N`-segment tail configuration. -/
theorem mechEnergy_momentum_eject_left {N : ℕ} (hN : 1 ≤ N) (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (hvL : V vL = 0)
    (x xdot : Fin ((N + 1) + 1) → ℝ)
    (φ phidot : Fin ((N + 1) - 1) → ℝ)
    (hφ0 : φ ⟨0, hN⟩ = vL) (hpd0 : phidot ⟨0, hN⟩ = 0) :
    mechEnergy V Vcal vL vR x xdot φ phidot =
      mechEnergy V Vcal vL vR (Fin.tail x) (Fin.tail xdot)
        (fun b : Fin (N - 1) ↦ φ ⟨b.1 + 1, by omega⟩)
        (fun b : Fin (N - 1) ↦ phidot ⟨b.1 + 1, by omega⟩) ∧
    mechMomentum vL vR x xdot φ phidot =
      mechMomentum vL vR (Fin.tail x) (Fin.tail xdot)
        (fun b : Fin (N - 1) ↦ φ ⟨b.1 + 1, by omega⟩)
        (fun b : Fin (N - 1) ↦ phidot ⟨b.1 + 1, by omega⟩) := by
  obtain ⟨hK, hG, hP, hM⟩ :=
    mechComponents_eject_left hN V Vcal vL vR hvL x xdot φ phidot hφ0 hpd0
  rw [mechEnergy_def, mechEnergy_def, hK, hG, hP]
  exact ⟨rfl, hM⟩

/-- **Free escape of the ejected left boundary joint**: when `φ t ⟨0, hN⟩ = vL`,
`deriv (fun τ ↦ φ τ ⟨0, hN⟩) t = 0`, and `V vL = 0`, both `mechJointMomentumX` and
`mechJointForceX` at `i = 0` vanish identically, so `x_0(t)` satisfies its Euler–Lagrange equation
along any trajectory (in particular constant-velocity escape `x_0(t) = x₀ - c * t` to `-∞`). -/
theorem mechEjectLeft_joint_zero_eom {N : ℕ} (hN : 1 ≤ N) (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (hvL : V vL = 0)
    (x : ℝ → Fin ((N + 1) + 1) → ℝ) (φ : ℝ → Fin ((N + 1) - 1) → ℝ)
    (hφ0 : ∀ s : ℝ, φ s ⟨0, hN⟩ = vL)
    (t : ℝ) :
    let xdot := fun s j ↦ deriv (fun τ ↦ x τ j) s
    let phidot := fun s c ↦ deriv (fun τ ↦ φ τ c) s
    mechJointMomentumX V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) 0 = 0 ∧
      mechJointForceX V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) 0 = 0 ∧
      HasDerivAt (fun s ↦ mechJointMomentumX V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) 0)
        (mechJointForceX V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) 0) t := by
  intro xdot phidot
  have hpd0 : ∀ s : ℝ, phidot s ⟨0, hN⟩ = 0 := fun s ↦ by
    dsimp only [phidot]
    simp_rw [hφ0]
    exact deriv_const s vL
  have hmom0 : ∀ s : ℝ,
      mechJointMomentumX V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) 0 = 0 := fun s ↦ by
    have hfun : (fun u : ℝ ↦
        mechLagrangian V Vcal vL vR (x s) (Function.update (xdot s) 0 u) (φ s) (phidot s)) =
        fun _ : ℝ ↦
          mechLagrangian V Vcal vL vR (Fin.tail (x s)) (Fin.tail (xdot s))
            (fun b : Fin (N - 1) ↦ φ s ⟨b.1 + 1, by omega⟩)
            (fun b : Fin (N - 1) ↦ phidot s ⟨b.1 + 1, by omega⟩) := by
      ext u
      rw [mechLagrangian_eject_left hN V Vcal vL vR hvL (x s) (Function.update (xdot s) 0 u)
        (φ s) (phidot s) (hφ0 s) (hpd0 s)]
      have htail : Fin.tail (Function.update (xdot s) 0 u) = Fin.tail (xdot s) := by
        ext j
        exact Function.update_of_ne (Fin.succ_ne_zero j) u (xdot s)
      rw [htail]
    rw [mechJointMomentumX_def, hfun, deriv_const]
  have hforce0 : mechJointForceX V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) 0 = 0 := by
    have hfun : (fun u : ℝ ↦
        mechLagrangian V Vcal vL vR (Function.update (x t) 0 u) (xdot t) (φ t) (phidot t)) =
        fun _ : ℝ ↦
          mechLagrangian V Vcal vL vR (Fin.tail (x t)) (Fin.tail (xdot t))
            (fun b : Fin (N - 1) ↦ φ t ⟨b.1 + 1, by omega⟩)
            (fun b : Fin (N - 1) ↦ phidot t ⟨b.1 + 1, by omega⟩) := by
      ext u
      rw [mechLagrangian_eject_left hN V Vcal vL vR hvL (Function.update (x t) 0 u) (xdot t)
        (φ t) (phidot t) (hφ0 t) (hpd0 t)]
      have htail : Fin.tail (Function.update (x t) 0 u) = Fin.tail (x t) := by
        ext j
        exact Function.update_of_ne (Fin.succ_ne_zero j) u (x t)
      rw [htail]
    rw [mechJointForceX_def, hfun, deriv_const]
  refine ⟨hmom0 t, hforce0, ?_⟩
  simp_rw [hmom0, hforce0]
  exact hasDerivAt_const t 0

private lemma jointPhi_castSucc_eject_right {N : ℕ} (hN : 1 ≤ N) (vL vR : ℝ)
    (φ : Fin ((N + 1) - 1) → ℝ) (hφN : φ ⟨N - 1, by omega⟩ = vR) (i : Fin (N + 1)) :
    jointPhi (N + 1) vL vR φ i.castSucc =
      jointPhi N vL vR (fun b : Fin (N - 1) ↦ φ ⟨b.1, by omega⟩) i := by
  rcases i with ⟨iv, isLt⟩
  by_cases hi0 : iv = 0
  · subst hi0
    have hz : (⟨0, isLt⟩ : Fin (N + 1)) = 0 := rfl
    rw [hz, Fin.castSucc_zero, jointPhi_zero, jointPhi_zero]
  · by_cases hiN : iv < N
    · let b : Fin (N - 1) := ⟨iv - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hiN⟩
      let b' : Fin ((N + 1) - 1) := ⟨b.1, by omega⟩
      have hi : (⟨iv, isLt⟩ : Fin (N + 1)) = ⟨b.1 + 1, by omega⟩ := by ext; dsimp [b]; omega
      have hc : (⟨iv, isLt⟩ : Fin (N + 1)).castSucc = ⟨b'.1 + 1, by omega⟩ := by
        ext; simp [b', b]; omega
      rw [hc, hi, jointPhi_interior, jointPhi_interior]
    · have hiv : iv = N := by omega
      let bN : Fin ((N + 1) - 1) := ⟨N - 1, by omega⟩
      have hi : (⟨iv, isLt⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hiv
      have hc : (⟨iv, isLt⟩ : Fin (N + 1)).castSucc = ⟨bN.1 + 1, by omega⟩ := by
        ext; simp [bN, hiv]; omega
      rw [hc, hi, jointPhi_interior, jointPhi_last hN]
      exact hφN

private lemma jointPhiDot_castSucc_eject_right {N : ℕ} (hN : 1 ≤ N)
    (phidot : Fin ((N + 1) - 1) → ℝ) (hpdN : phidot ⟨N - 1, by omega⟩ = 0) (i : Fin (N + 1)) :
    jointPhiDot (N + 1) phidot i.castSucc =
      jointPhiDot N (fun b : Fin (N - 1) ↦ phidot ⟨b.1, by omega⟩) i := by
  rw [jointPhiDot_def, jointPhiDot_def]
  exact jointPhi_castSucc_eject_right hN 0 0 phidot hpdN i

/-- **Right boundary joint ejection for `mechLagrangian`**: for `N ≥ 1`, if the rightmost interior
joint lies in the right vacuum (`φ_N = vR`, `φ̇_N = 0`) with `V vR = 0`, the `(N + 1)`-segment
`mechLagrangian` reduces identically to the `N`-segment `mechLagrangian` on the first `N` segments
(`Fin.init x`, `Fin.init xdot`), independent of `x (Fin.last (N + 1))` and
`xdot (Fin.last (N + 1))`. -/
theorem mechLagrangian_eject_right {N : ℕ} (hN : 1 ≤ N) (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (hvR : V vR = 0)
    (x xdot : Fin ((N + 1) + 1) → ℝ)
    (φ phidot : Fin ((N + 1) - 1) → ℝ)
    (hφN : φ ⟨N - 1, by omega⟩ = vR) (hpdN : phidot ⟨N - 1, by omega⟩ = 0) :
    mechLagrangian V Vcal vL vR x xdot φ phidot =
      mechLagrangian V Vcal vL vR (Fin.init x) (Fin.init xdot)
        (fun b : Fin (N - 1) ↦ φ ⟨b.1, by omega⟩)
        (fun b : Fin (N - 1) ↦ phidot ⟨b.1, by omega⟩) := by
  let φ' : Fin (N - 1) → ℝ := fun b ↦ φ ⟨b.1, by omega⟩
  let phidot' : Fin (N - 1) → ℝ := fun b ↦ phidot ⟨b.1, by omega⟩
  let aN : Fin (N + 1) := Fin.last N
  have hN_φL : jointPhi (N + 1) vL vR φ aN.castSucc = vR := by
    rw [jointPhi_castSucc_eject_right hN vL vR φ hφN aN]
    exact jointPhi_last hN vL vR φ'
  have hN_φR : jointPhi (N + 1) vL vR φ aN.succ = vR :=
    jointPhi_last (by omega : 1 ≤ N + 1) vL vR φ
  have hN_pdL : jointPhiDot (N + 1) phidot aN.castSucc = 0 := by
    rw [jointPhiDot_castSucc_eject_right hN phidot hpdN aN]
    exact jointPhiDot_last hN phidot'
  have hN_pdR : jointPhiDot (N + 1) phidot aN.succ = 0 :=
    jointPhiDot_last (by omega : 1 ≤ N + 1) phidot
  obtain ⟨hKN, hGN, hPN, _⟩ :=
    mechLagrangian_vacuum_segment_zero V Vcal vL vR x xdot φ phidot aN
      hN_φL hN_φR hN_pdL hN_pdR hvR
  have hw_cast : ∀ a : Fin N, segWidth x a.castSucc = segWidth (Fin.init x) a := fun a ↦ by
    simp only [segWidth_def, Fin.init, Fin.succ_castSucc]
  have hj_cast : ∀ a : Fin N, segJump vL vR φ a.castSucc = segJump vL vR φ' a := fun a ↦ by
    rw [segJump_def, segJump_def, Fin.succ_castSucc,
      jointPhi_castSucc_eject_right hN vL vR φ hφN a.succ,
      jointPhi_castSucc_eject_right hN vL vR φ hφN a.castSucc]
  have hk_cast : ∀ a : Fin N, segSlope vL vR x φ a.castSucc = segSlope vL vR (Fin.init x) φ' a :=
    fun a ↦ by rw [segSlope_def, segSlope_def, hj_cast a, hw_cast a]
  have hjd_cast : ∀ a : Fin N, segJumpDot (N + 1) phidot a.castSucc = segJumpDot N phidot' a :=
    fun a ↦ by
      rw [segJumpDot_def, segJumpDot_def, Fin.succ_castSucc,
        jointPhiDot_castSucc_eject_right hN phidot hpdN a.succ,
        jointPhiDot_castSucc_eject_right hN phidot hpdN a.castSucc]
  have hwd_cast : ∀ a : Fin N, segWidthDot xdot a.castSucc = segWidthDot (Fin.init xdot) a :=
    fun a ↦ by simp only [segWidthDot_def, Fin.init, Fin.succ_castSucc]
  have hA_cast : ∀ a : Fin N,
      segVelTraceA vL vR x xdot φ phidot a.castSucc =
        segVelTraceA vL vR (Fin.init x) (Fin.init xdot) φ' phidot' a := fun a ↦ by
    rw [segVelTraceA_def, segVelTraceA_def, Fin.succ_castSucc,
      jointPhiDot_castSucc_eject_right hN phidot hpdN a.succ, hk_cast a]
    rfl
  have hB_cast : ∀ a : Fin N,
      segVelTraceB vL vR x xdot φ phidot a.castSucc =
        segVelTraceB vL vR (Fin.init x) (Fin.init xdot) φ' phidot' a := fun a ↦ by
    rw [segVelTraceB_def, segVelTraceB_def,
      jointPhiDot_castSucc_eject_right hN phidot hpdN a.castSucc, hk_cast a]
    rfl
  have hK : mechKineticEnergy vL vR x xdot φ phidot =
      mechKineticEnergy vL vR (Fin.init x) (Fin.init xdot) φ' phidot' := by
    rw [mechKineticEnergy_def, mechKineticEnergy_def, Fin.sum_univ_castSucc, hKN, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hw_cast, hjd_cast, hk_cast, hwd_cast, hA_cast, hB_cast]
  have hG : mechGradientEnergy vL vR x φ = mechGradientEnergy vL vR (Fin.init x) φ' := by
    rw [mechGradientEnergy_def, mechGradientEnergy_def, Fin.sum_univ_castSucc]
    have hGN' : (segSlope vL vR x φ aN) ^ 2 * segWidth x aN = 0 := by linarith
    rw [hGN', add_zero]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hk_cast, hw_cast]
  have hP : mechPotentialEnergy V Vcal vL vR x φ =
      mechPotentialEnergy V Vcal vL vR (Fin.init x) φ' := by
    rw [mechPotentialEnergy_def, mechPotentialEnergy_def, Fin.sum_univ_castSucc, hPN, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hw_cast, Fin.succ_castSucc,
      jointPhi_castSucc_eject_right hN vL vR φ hφN a.castSucc,
      jointPhi_castSucc_eject_right hN vL vR φ hφN a.succ]
  rw [mechLagrangian_def, mechLagrangian_def, hK, hG, hP]

end VacuumAndEjection

end
end Papers.arxiv_2202_05675
