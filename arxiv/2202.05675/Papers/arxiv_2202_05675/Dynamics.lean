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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2202_05675.MechLagrangian

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Euler-Lagrange Equations, Noether Momentum, and Galilean Boost Law

This module formalizes the variational dynamics, spatial translation symmetry, Noether momentum
conservation, Legendre identity, potential-average calculus, and Galilean/comoving-frame shift
laws of the effective mech-Lagrangian `L_M` from Section II.D of Filip Blaschke and Ondřej Nicolas
Karpíšek, *Mechanization of scalar field theory in 1+1 dimensions* (`arXiv:2202.05675v1`):

* **Variational calculus and Euler–Lagrange equations (`MechEulerLagrange`)**: exact partial
  derivatives of `mechLagrangian` with respect to joint velocities `ẋ_i`, `φ̇_b` and joint
  coordinates `x_i`, `φ_b`, together with the coupled second-order ODE system `MechEulerLagrange`.
* **Spatial translation invariance and momentum conservation**: shift invariance
  `mechLagrangian_translate`, canonical momentum sum identity
  `sum_mechJointMomentumX_eq_mechMomentum`, zero net internal force `sum_mechForceX_eq_zero`, and
  Noether conservation `mechMomentum_conserved`.
* **Legendre identity and potential-average derivatives**: `mechLegendreIdentity`,
  `potentialSlopeAvg_eq_intervalIntegral`, `hasDerivAt_potentialSlopeAvg_left`,
  `hasDerivAt_potentialSlopeAvg_right`, and multivariate chain rule `hasDerivAt_comp_fin`.
* **Galilean boost and comoving-frame reduction**: exact transformation laws under uniform boosts
  `x_a(t) ↦ x_a(t) - V t` (`mechLagrangian_galileanBoost`), rigid frame shifts
  `x_a(t) = x̃_a(t) + r(t)` (`mechLagrangian_rigidShift`, `mechMomentum_rigidShift`), center-of-mass
  ODE (`mechRigidShift_eom_r`), and quadrature momentum shift (`mechMomentum_comovingQuadrature`).

Time-translation energy conservation (`mechEnergy_conserved`) and non-conservation of the boost
moment `J^{01}` live in `DynamicsEnergy` and `DynamicsBoost`; explicit finite-difference EOMs
live in `DynamicsEOM`.

## Source correspondence

* `master2.tex` (`arXiv:2202.05675v1`), Section II.D.
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

noncomputable section

open Filter Set Topology

/-! ### 1. Exact Partial Derivatives of `mechLagrangian` and Euler–Lagrange Equations -/

section EulerLagrange

/-- Canonical momentum conjugate to joint coordinate `x_i` (`∂L_M / ∂ẋ_i`). -/
def mechJointMomentumX {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  deriv (fun u : ℝ ↦ mechLagrangian V Vcal vL vR x (Function.update xdot i u) φ phidot) (xdot i)

theorem mechJointMomentumX_def {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    mechJointMomentumX V Vcal vL vR x xdot φ phidot i =
      deriv (fun u : ℝ ↦ mechLagrangian V Vcal vL vR x (Function.update xdot i u) φ phidot)
        (xdot i) := rfl

/-- Canonical momentum conjugate to interior joint field `φ_b` (`∂L_M / ∂φ̇_b`). -/
def mechJointMomentumPhi {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1)) : ℝ :=
  deriv (fun u : ℝ ↦ mechLagrangian V Vcal vL vR x xdot φ (Function.update phidot b u))
    (phidot b)

theorem mechJointMomentumPhi_def {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mechJointMomentumPhi V Vcal vL vR x xdot φ phidot b =
      deriv (fun u : ℝ ↦ mechLagrangian V Vcal vL vR x xdot φ (Function.update phidot b u))
        (phidot b) := rfl

/-- Generalized coordinate force conjugate to `x_i` (`∂L_M / ∂x_i`). -/
def mechJointForceX {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  deriv (fun u : ℝ ↦ mechLagrangian V Vcal vL vR (Function.update x i u) xdot φ phidot) (x i)

theorem mechJointForceX_def {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    mechJointForceX V Vcal vL vR x xdot φ phidot i =
      deriv (fun u : ℝ ↦ mechLagrangian V Vcal vL vR (Function.update x i u) xdot φ phidot)
        (x i) := rfl

/-- Generalized coordinate force conjugate to `φ_b` (`∂L_M / ∂φ_b`). -/
def mechJointForcePhi {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1)) : ℝ :=
  deriv (fun u : ℝ ↦ mechLagrangian V Vcal vL vR x xdot (Function.update φ b u) phidot) (φ b)

theorem mechJointForcePhi_def {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mechJointForcePhi V Vcal vL vR x xdot φ phidot b =
      deriv (fun u : ℝ ↦ mechLagrangian V Vcal vL vR x xdot (Function.update φ b u) phidot)
        (φ b) := rfl

/-- Euler–Lagrange equations of motion for a trajectory `(x(t), φ(t))` of the `N`-segment
mech-Lagrangian `L_M`. -/
def MechEulerLagrange {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x : ℝ → Fin (N + 1) → ℝ) (φ : ℝ → Fin (N - 1) → ℝ) : Prop :=
  (∀ (t : ℝ) (i : Fin (N + 1)),
    HasDerivAt
      (fun s ↦ mechJointMomentumX V Vcal vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s)
        (φ s) (fun b ↦ deriv (fun τ ↦ φ τ b) s) i)
      (mechJointForceX V Vcal vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t)
        (φ t) (fun b ↦ deriv (fun τ ↦ φ τ b) t) i) t) ∧
  (∀ (t : ℝ) (b : Fin (N - 1)),
    HasDerivAt
      (fun s ↦ mechJointMomentumPhi V Vcal vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s)
        (φ s) (fun c ↦ deriv (fun τ ↦ φ τ c) s) b)
      (mechJointForcePhi V Vcal vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t)
        (φ t) (fun c ↦ deriv (fun τ ↦ φ τ c) t) b) t)

/-- Derivative of a finite sum of real-valued functions equals the sum of their derivatives. -/
theorem hasDerivAt_finset_sum_fun {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t₀ : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t : ℝ ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t₀ (0 : ℝ)
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Segment kinetic quadratic form `(Δx / 6) * ((zA - k yA)^2 + (zA - k yA)(zB - k yB) +
(zB - k yB)^2)`. -/
def segKineticTerm (Δx k yA yB zA zB : ℝ) : ℝ :=
  (Δx / 6) * ((zA - k * yA) ^ 2 + (zA - k * yA) * (zB - k * yB) + (zB - k * yB) ^ 2)

theorem segKineticTerm_def (Δx k yA yB zA zB : ℝ) :
    segKineticTerm Δx k yA yB zA zB =
      (Δx / 6) * ((zA - k * yA) ^ 2 + (zA - k * yA) * (zB - k * yB) + (zB - k * yB) ^ 2) := rfl

/-- Decomposition of `mechLagrangian` into segment kinetic quadratic forms minus gradient and
potential energies. -/
theorem mechLagrangian_eq_segKineticTerm {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) :
    mechLagrangian V Vcal vL vR x xdot φ phidot =
      (∑ a : Fin N, segKineticTerm (segWidth x a) (segSlope vL vR x φ a)
        (xdot a.succ) (xdot a.castSucc) (jointPhiDot N phidot a.succ)
        (jointPhiDot N phidot a.castSucc)) -
        mechGradientEnergy vL vR x φ -
        mechPotentialEnergy V Vcal vL vR x φ := by
  rw [mechLagrangian_def, mechKineticEnergy_eq_traceForm]
  congr 2

/-- Exact explicit formula for the canonical momentum `mechJointMomentumX` conjugate to `x_i`. -/
theorem mechJointMomentumX_eq_sum {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    mechJointMomentumX V Vcal vL vR x xdot φ phidot i =
      ∑ a : Fin N, -(segWidth x a / 6) * segSlope vL vR x φ a *
        ((if a.succ = i then (1 : ℝ) else 0) *
          (2 * segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a) +
        (if a.castSucc = i then (1 : ℝ) else 0) *
          (segVelTraceA vL vR x xdot φ phidot a + 2 * segVelTraceB vL vR x xdot φ phidot a)) := by
  rw [mechJointMomentumX_def]
  have hfun : (fun u : ℝ ↦ mechLagrangian V Vcal vL vR x (Function.update xdot i u) φ phidot) =
      fun u : ℝ ↦
        (∑ a : Fin N, segKineticTerm (segWidth x a) (segSlope vL vR x φ a)
          (Function.update xdot i u a.succ) (Function.update xdot i u a.castSucc)
          (jointPhiDot N phidot a.succ) (jointPhiDot N phidot a.castSucc)) -
          mechGradientEnergy vL vR x φ - mechPotentialEnergy V Vcal vL vR x φ := by
    ext u
    exact mechLagrangian_eq_segKineticTerm V Vcal vL vR x (Function.update xdot i u) φ phidot
  rw [hfun]
  have hterm : ∀ a : Fin N,
      HasDerivAt (fun u : ℝ ↦
        segKineticTerm (segWidth x a) (segSlope vL vR x φ a)
          (Function.update xdot i u a.succ) (Function.update xdot i u a.castSucc)
          (jointPhiDot N phidot a.succ) (jointPhiDot N phidot a.castSucc))
        (-(segWidth x a / 6) * segSlope vL vR x φ a *
          ((if a.succ = i then (1 : ℝ) else 0) *
            (2 * segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a) +
          (if a.castSucc = i then (1 : ℝ) else 0) *
            (segVelTraceA vL vR x xdot φ phidot a + 2 * segVelTraceB vL vR x xdot φ phidot a)))
        (xdot i) := fun a ↦ by
    have hA : HasDerivAt (fun u : ℝ ↦
        jointPhiDot N phidot a.succ - segSlope vL vR x φ a * Function.update xdot i u a.succ)
        (-(segSlope vL vR x φ a * if a.succ = i then (1 : ℝ) else 0)) (xdot i) := by
      by_cases h1 : a.succ = i
      · subst h1
        simp only [Function.update_self, ↓reduceIte, mul_one]
        exact ((hasDerivAt_const (xdot a.succ) _).sub
          ((hasDerivAt_id' (xdot a.succ)).const_mul _)).congr_deriv (by ring)
      · simp only [Function.update_of_ne h1, h1, ↓reduceIte, mul_zero, neg_zero]
        exact hasDerivAt_const (xdot i) _
    have hB : HasDerivAt (fun u : ℝ ↦
        jointPhiDot N phidot a.castSucc -
          segSlope vL vR x φ a * Function.update xdot i u a.castSucc)
        (-(segSlope vL vR x φ a * if a.castSucc = i then (1 : ℝ) else 0)) (xdot i) := by
      by_cases h2 : a.castSucc = i
      · subst h2
        simp only [Function.update_self, ↓reduceIte, mul_one]
        exact ((hasDerivAt_const (xdot a.castSucc) _).sub
          ((hasDerivAt_id' (xdot a.castSucc)).const_mul _)).congr_deriv (by ring)
      · simp only [Function.update_of_ne h2, h2, ↓reduceIte, mul_zero, neg_zero]
        exact hasDerivAt_const (xdot i) _
    simp_rw [segKineticTerm]
    have hprod := (((hA.pow 2).add (hA.mul hB)).add (hB.pow 2)).const_mul (segWidth x a / 6)
    refine hprod.congr_deriv ?_
    rw [segVelTraceA_def, segVelTraceB_def]
    split_ifs <;> simp [*] <;> ring
  have hsum := hasDerivAt_finset_sum_fun Finset.univ _ _ (xdot i) fun a _ ↦ hterm a
  exact ((hsum.sub_const _).sub_const _).deriv

/-- Exact explicit formula for the canonical momentum `mechJointMomentumPhi` conjugate to `φ_b`. -/
theorem mechJointMomentumPhi_eq_sum {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mechJointMomentumPhi V Vcal vL vR x xdot φ phidot b =
      ∑ a : Fin N, (segWidth x a / 6) *
        ((if a.succ = ⟨b.1 + 1, by omega⟩ then (1 : ℝ) else 0) *
          (2 * segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a) +
        (if a.castSucc = ⟨b.1 + 1, by omega⟩ then (1 : ℝ) else 0) *
          (segVelTraceA vL vR x xdot φ phidot a + 2 * segVelTraceB vL vR x xdot φ phidot a)) := by
  rw [mechJointMomentumPhi_def]
  let j₀ : Fin (N + 1) := ⟨b.1 + 1, by omega⟩
  have hj_upd : ∀ (j : Fin (N + 1)) (u : ℝ),
      jointPhiDot N (Function.update phidot b u) j =
        if j = j₀ then u else jointPhiDot N phidot j := fun j u ↦ by
    by_cases hj : j = j₀
    · subst hj
      have h0' : j₀.1 ≠ 0 := by dsimp [j₀]; omega
      have hN' : j₀.1 < N := by have hb : b.1 < N - 1 := b.isLt; dsimp [j₀]; omega
      have hsub :
          (⟨j₀.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0') hN'⟩ : Fin (N - 1)) = b :=
        Fin.ext (by dsimp [j₀])
      rw [jointPhiDot_def, jointPhi_def]
      simp [h0', hN', hsub]
    · rw [jointPhiDot_def, jointPhi_def, jointPhiDot_def, jointPhi_def]
      simp only [hj, ite_false]
      split_ifs with h0 hN
      · rfl
      · have hne : (⟨j.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) hN⟩ :
            Fin (N - 1)) ≠ b := fun h ↦ hj (by
          have hv : j.1 - 1 = b.1 := congrArg Fin.val h
          ext
          change j.1 = b.1 + 1
          omega)
        exact Function.update_of_ne hne u phidot
      · rfl
  have hfun : (fun u : ℝ ↦ mechLagrangian V Vcal vL vR x xdot φ (Function.update phidot b u)) =
      fun u : ℝ ↦
        (∑ a : Fin N, segKineticTerm (segWidth x a) (segSlope vL vR x φ a)
          (xdot a.succ) (xdot a.castSucc)
          (jointPhiDot N (Function.update phidot b u) a.succ)
          (jointPhiDot N (Function.update phidot b u) a.castSucc)) -
          mechGradientEnergy vL vR x φ - mechPotentialEnergy V Vcal vL vR x φ := by
    ext u
    exact mechLagrangian_eq_segKineticTerm V Vcal vL vR x xdot φ (Function.update phidot b u)
  rw [hfun]
  have hterm : ∀ a : Fin N,
      HasDerivAt (fun u : ℝ ↦
        segKineticTerm (segWidth x a) (segSlope vL vR x φ a)
          (xdot a.succ) (xdot a.castSucc)
          (jointPhiDot N (Function.update phidot b u) a.succ)
          (jointPhiDot N (Function.update phidot b u) a.castSucc))
        ((segWidth x a / 6) *
          ((if a.succ = j₀ then (1 : ℝ) else 0) *
            (2 * segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a) +
          (if a.castSucc = j₀ then (1 : ℝ) else 0) *
            (segVelTraceA vL vR x xdot φ phidot a + 2 * segVelTraceB vL vR x xdot φ phidot a)))
        (phidot b) := fun a ↦ by
    have hA : HasDerivAt (fun u : ℝ ↦
        jointPhiDot N (Function.update phidot b u) a.succ - segSlope vL vR x φ a * xdot a.succ)
        (if a.succ = j₀ then (1 : ℝ) else 0) (phidot b) := by
      simp_rw [hj_upd]
      by_cases h1 : a.succ = j₀
      · simp only [h1, ↓reduceIte]
        exact ((hasDerivAt_id' (phidot b)).sub_const _).congr_deriv (by ring)
      · simp only [h1, ↓reduceIte]
        exact hasDerivAt_const (phidot b) _
    have hB : HasDerivAt (fun u : ℝ ↦
        jointPhiDot N (Function.update phidot b u) a.castSucc -
          segSlope vL vR x φ a * xdot a.castSucc)
        (if a.castSucc = j₀ then (1 : ℝ) else 0) (phidot b) := by
      simp_rw [hj_upd]
      by_cases h2 : a.castSucc = j₀
      · simp only [h2, ↓reduceIte]
        exact ((hasDerivAt_id' (phidot b)).sub_const _).congr_deriv (by ring)
      · simp only [h2, ↓reduceIte]
        exact hasDerivAt_const (phidot b) _
    simp_rw [segKineticTerm]
    have hprod := (((hA.pow 2).add (hA.mul hB)).add (hB.pow 2)).const_mul (segWidth x a / 6)
    refine hprod.congr_deriv ?_
    rw [segVelTraceA_def, segVelTraceB_def]
    split_ifs <;> simp [*]
  have hsum := hasDerivAt_finset_sum_fun Finset.univ _ _ (phidot b) fun a _ ↦ hterm a
  exact ((hsum.sub_const _).sub_const _).deriv

end EulerLagrange

/-! ### 2. Spatial Translation Symmetry & Noether Momentum Conservation -/

section SpatialTranslation

private lemma segWidth_translate {N : ℕ} (x : Fin (N + 1) → ℝ) (c : ℝ) (a : Fin N) :
    segWidth (fun i ↦ x i + c) a = segWidth x a := by
  simp only [segWidth_def]
  ring

private lemma segSlope_translate {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (c : ℝ) (a : Fin N) :
    segSlope vL vR (fun i ↦ x i + c) φ a = segSlope vL vR x φ a := by
  rw [segSlope_def, segSlope_def, segWidth_translate]

private lemma segVelTraceA_translate {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (c : ℝ) (a : Fin N) :
    segVelTraceA vL vR (fun i ↦ x i + c) xdot φ phidot a =
      segVelTraceA vL vR x xdot φ phidot a := by
  rw [segVelTraceA_def, segVelTraceA_def, segSlope_translate]

private lemma segVelTraceB_translate {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (c : ℝ) (a : Fin N) :
    segVelTraceB vL vR (fun i ↦ x i + c) xdot φ phidot a =
      segVelTraceB vL vR x xdot φ phidot a := by
  rw [segVelTraceB_def, segVelTraceB_def, segSlope_translate]

/-- **Spatial translation invariance of the mech-Lagrangian**: shifting all joint positions
simultaneously `x_i ↦ x_i + c` leaves `L_M` strictly invariant for any potential `V`. -/
theorem mechLagrangian_translate {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (c : ℝ) :
    mechLagrangian V Vcal vL vR (fun i ↦ x i + c) xdot φ phidot =
      mechLagrangian V Vcal vL vR x xdot φ phidot := by
  rw [mechLagrangian_def, mechLagrangian_def, mechKineticEnergy_eq_traceForm,
    mechKineticEnergy_eq_traceForm, mechGradientEnergy_def, mechGradientEnergy_def,
    mechPotentialEnergy_def, mechPotentialEnergy_def]
  simp only [segWidth_translate, segVelTraceA_translate, segVelTraceB_translate, segSlope_translate]

/-- **Total canonical joint momentum equals `mechMomentum`**:
`∑_{i=0}^N (∂L_M / ∂ẋ_i) = P_M` whenever `segWidth x a ≠ 0` on all interior segments. -/
theorem sum_mechJointMomentumX_eq_mechMomentum {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) :
    (∑ i : Fin (N + 1), mechJointMomentumX V Vcal vL vR x xdot φ phidot i) =
      mechMomentum vL vR x xdot φ phidot := by
  simp_rw [mechJointMomentumX_eq_sum]
  have hcomm :
      (∑ i : Fin (N + 1), ∑ a : Fin N,
        -(segWidth x a / 6) * segSlope vL vR x φ a *
          ((if a.succ = i then (1 : ℝ) else 0) *
            (2 * segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a) +
          (if a.castSucc = i then (1 : ℝ) else 0) *
            (segVelTraceA vL vR x xdot φ phidot a + 2 * segVelTraceB vL vR x xdot φ phidot a))) =
      ∑ a : Fin N, ∑ i : Fin (N + 1),
        -(segWidth x a / 6) * segSlope vL vR x φ a *
          ((if a.succ = i then (1 : ℝ) else 0) *
            (2 * segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a) +
          (if a.castSucc = i then (1 : ℝ) else 0) *
            (segVelTraceA vL vR x xdot φ phidot a + 2 * segVelTraceB vL vR x xdot φ phidot a)) :=
    Finset.sum_comm
  rw [hcomm, mechMomentum_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ i : Fin (N + 1),
      -(segWidth x a / 6) * segSlope vL vR x φ a *
        ((if a.succ = i then (1 : ℝ) else 0) *
          (2 * segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a) +
        (if a.castSucc = i then (1 : ℝ) else 0) *
          (segVelTraceA vL vR x xdot φ phidot a + 2 * segVelTraceB vL vR x xdot φ phidot a)) =
      (-(segWidth x a / 6) * segSlope vL vR x φ a *
        (2 * segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a)) *
        (if a.succ = i then (1 : ℝ) else 0) +
      (-(segWidth x a / 6) * segSlope vL vR x φ a *
        (segVelTraceA vL vR x xdot φ phidot a + 2 * segVelTraceB vL vR x xdot φ phidot a)) *
        (if a.castSucc = i then (1 : ℝ) else 0) :=
    fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ i : Fin (N + 1), if a.succ = i then (1 : ℝ) else 0) = 1 := by simp
  have h2 : (∑ i : Fin (N + 1), if a.castSucc = i then (1 : ℝ) else 0) = 1 := by simp
  rw [h1, h2, mechSegMomentum_def, segAvgVel_def, ← segSlope_mul_segWidth fun h ↦ absurd h (hx a)]
  ring

/-- **Zero net generalized coordinate force by spatial translation invariance**:
`∑_{i=0}^N (∂L_M / ∂x_i) = 0` at every nondegenerate configuration (`segWidth x a ≠ 0`). -/
theorem sum_mechForceX_eq_zero {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) :
    (∑ i : Fin (N + 1), mechJointForceX V Vcal vL vR x xdot φ phidot i) = 0 := by
  let segLag : Fin N → ℝ → ℝ := fun a w ↦
    let k := segJump vL vR φ a / w
    (w / 6) * ((jointPhiDot N phidot a.succ - k * xdot a.succ) ^ 2 +
      (jointPhiDot N phidot a.succ - k * xdot a.succ) *
        (jointPhiDot N phidot a.castSucc - k * xdot a.castSucc) +
      (jointPhiDot N phidot a.castSucc - k * xdot a.castSucc) ^ 2) -
      (1 / 2 : ℝ) * k ^ 2 * w -
      w * potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc)
        (jointPhi N vL vR φ a.succ)
  have hdiff_seg : ∀ a : Fin N, ∃ d : ℝ,
      HasDerivAt (segLag a) d (segWidth x a) := fun a ↦ by
    have hw : segWidth x a ≠ 0 := hx a
    have hk : DifferentiableAt ℝ (fun w : ℝ ↦ segJump vL vR φ a / w) (segWidth x a) :=
      (differentiableAt_const _).div differentiableAt_id hw
    have hA : DifferentiableAt ℝ
        (fun w : ℝ ↦ jointPhiDot N phidot a.succ - (segJump vL vR φ a / w) * xdot a.succ)
        (segWidth x a) :=
      (differentiableAt_const _).sub (hk.mul_const _)
    have hB : DifferentiableAt ℝ
        (fun w : ℝ ↦ jointPhiDot N phidot a.castSucc - (segJump vL vR φ a / w) * xdot a.castSucc)
        (segWidth x a) :=
      (differentiableAt_const _).sub (hk.mul_const _)
    have hT : DifferentiableAt ℝ (fun w : ℝ ↦
        (w / 6) * ((jointPhiDot N phidot a.succ - (segJump vL vR φ a / w) * xdot a.succ) ^ 2 +
          (jointPhiDot N phidot a.succ - (segJump vL vR φ a / w) * xdot a.succ) *
            (jointPhiDot N phidot a.castSucc - (segJump vL vR φ a / w) * xdot a.castSucc) +
          (jointPhiDot N phidot a.castSucc - (segJump vL vR φ a / w) * xdot a.castSucc) ^ 2))
        (segWidth x a) :=
      (differentiableAt_id.div_const 6).mul (((hA.pow 2).add (hA.mul hB)).add (hB.pow 2))
    have hG : DifferentiableAt ℝ
        (fun w : ℝ ↦ (1 / 2 : ℝ) * (segJump vL vR φ a / w) ^ 2 * w) (segWidth x a) :=
      ((hk.pow 2).const_mul (1 / 2 : ℝ)).mul differentiableAt_id
    have hP : DifferentiableAt ℝ (fun w : ℝ ↦
        w * potentialSlopeAvg V Vcal (jointPhi N vL vR φ a.castSucc)
          (jointPhi N vL vR φ a.succ)) (segWidth x a) :=
      differentiableAt_id.mul_const _
    exact ⟨_, ((hT.sub hG).sub hP).hasDerivAt⟩
  choose segDeriv hsegDeriv using hdiff_seg
  have hlag_sum : ∀ y : Fin (N + 1) → ℝ,
      mechLagrangian V Vcal vL vR y xdot φ phidot =
        ∑ a : Fin N, segLag a (y a.succ - y a.castSucc) := fun y ↦ by
    rw [mechLagrangian_eq_segKineticTerm, mechGradientEnergy_def, mechPotentialEnergy_def,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [segLag, segKineticTerm, segSlope_def, segJump_def, segWidth_def]
    ring
  have hforce : ∀ i : Fin (N + 1),
      mechJointForceX V Vcal vL vR x xdot φ phidot i =
        ∑ a : Fin N,
          ((if a.succ = i then (1 : ℝ) else 0) -
            (if a.castSucc = i then (1 : ℝ) else 0)) * segDeriv a := fun i ↦ by
    rw [mechJointForceX_def]
    have hfun : (fun u : ℝ ↦ mechLagrangian V Vcal vL vR (Function.update x i u) xdot φ phidot) =
        fun u : ℝ ↦ ∑ a : Fin N,
          segLag a (Function.update x i u a.succ - Function.update x i u a.castSucc) :=
      funext fun u ↦ hlag_sum (Function.update x i u)
    rw [hfun]
    have hterm : ∀ a : Fin N,
        HasDerivAt
          (fun u : ℝ ↦ segLag a (Function.update x i u a.succ - Function.update x i u a.castSucc))
          (((if a.succ = i then (1 : ℝ) else 0) -
            (if a.castSucc = i then (1 : ℝ) else 0)) * segDeriv a) (x i) := fun a ↦ by
      have hw : HasDerivAt
          (fun u : ℝ ↦ Function.update x i u a.succ - Function.update x i u a.castSucc)
          ((if a.succ = i then (1 : ℝ) else 0) -
            (if a.castSucc = i then (1 : ℝ) else 0)) (x i) := by
        by_cases h1 : a.succ = i <;> by_cases h2 : a.castSucc = i
        · exact absurd (h1.trans h2.symm) a.castSucc_lt_succ.ne'
        · subst h1
          simp only [Function.update_self, Function.update_of_ne h2, h2, ↓reduceIte, sub_zero]
          exact (hasDerivAt_id' (x a.succ)).sub_const _
        · subst h2
          simp only [Function.update_self, Function.update_of_ne h1, h1, ↓reduceIte, zero_sub]
          exact ((hasDerivAt_const (x a.castSucc) _).sub
            (hasDerivAt_id' (x a.castSucc))).congr_deriv (by ring)
        · simp only [Function.update_of_ne h1, Function.update_of_ne h2, h1, h2, ↓reduceIte,
            sub_self]
          exact hasDerivAt_const (x i) _
      have hseg' : HasDerivAt (segLag a) (segDeriv a)
          (Function.update x i (x i) a.succ - Function.update x i (x i) a.castSucc) := by
        simpa [segWidth_def] using hsegDeriv a
      have hcomp := hseg'.comp (x i) hw
      refine hcomp.congr_deriv ?_
      ring
    exact (hasDerivAt_finset_sum_fun Finset.univ _ _ (x i) fun a _ ↦ hterm a).deriv
  simp_rw [hforce]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin (N + 1), if a.succ = i then (1 : ℝ) else 0) = 1 := by simp
  have h2 : (∑ i : Fin (N + 1), if a.castSucc = i then (1 : ℝ) else 0) = 1 := by simp
  rw [h1, h2, sub_self, zero_mul]

/-- **Noether conservation of total discrete momentum `P_M`**: along any trajectory solving
`MechEulerLagrange` with non-vanishing segment widths (`segWidth (x t) a ≠ 0`),
`d/dt P_M(t) = 0` for all `t`, so `P_M(t) = P_M(0)`. -/
theorem mechMomentum_conserved {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : ℝ → Fin (N + 1) → ℝ} {φ : ℝ → Fin (N - 1) → ℝ}
    (hx_ne : ∀ (t : ℝ) (a : Fin N), segWidth (x t) a ≠ 0)
    (heom : MechEulerLagrange V Vcal vL vR x φ) (t : ℝ) :
    mechMomentum vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t)
      (φ t) (fun b ↦ deriv (fun τ ↦ φ τ b) t) =
    mechMomentum vL vR (x 0) (fun j ↦ deriv (fun τ ↦ x τ j) 0)
      (φ 0) (fun b ↦ deriv (fun τ ↦ φ τ b) 0) := by
  let P : ℝ → ℝ := fun s ↦
    mechMomentum vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s)
      (φ s) (fun b ↦ deriv (fun τ ↦ φ τ b) s)
  have hderiv : ∀ s : ℝ, HasDerivAt P 0 s := fun s ↦ by
    have hP_eq : P = fun r ↦ ∑ i : Fin (N + 1),
        mechJointMomentumX V Vcal vL vR (x r) (fun j ↦ deriv (fun τ ↦ x τ j) r)
          (φ r) (fun b ↦ deriv (fun τ ↦ φ τ b) r) i := by
      ext r
      exact (sum_mechJointMomentumX_eq_mechMomentum V Vcal vL vR (hx_ne r) _ _ _).symm
    have hsum := hasDerivAt_finset_sum_fun Finset.univ
      (fun i r ↦ mechJointMomentumX V Vcal vL vR (x r) (fun j ↦ deriv (fun τ ↦ x τ j) r)
        (φ r) (fun b ↦ deriv (fun τ ↦ φ τ b) r) i)
      (fun i ↦ mechJointForceX V Vcal vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s)
        (φ s) (fun b ↦ deriv (fun τ ↦ φ τ b) s) i) s
      (fun i _ ↦ heom.1 s i)
    rw [hP_eq, ← sum_mechForceX_eq_zero V Vcal vL vR (hx_ne s) _ _ _]
    exact hsum
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

end SpatialTranslation

/-! ### 3. Time-Translation Symmetry, Legendre Identity & Energy Conservation -/

section TimeTranslation

private lemma sum_phidot_ite_eq {N : ℕ} (phidot : Fin (N - 1) → ℝ) (j : Fin (N + 1)) :
    (∑ b : Fin (N - 1), phidot b * (if j = ⟨b.1 + 1, by omega⟩ then (1 : ℝ) else 0)) =
      jointPhiDot N phidot j := by
  rw [jointPhiDot_def, jointPhi_def]
  split_ifs with h0 hN
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : j ≠ ⟨b.1 + 1, by omega⟩ := fun h ↦ by
      have hv : j.1 = b.1 + 1 := congrArg Fin.val h
      omega
    simp [hne]
  · let b₀ : Fin (N - 1) := ⟨j.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) hN⟩
    have hiff : ∀ b : Fin (N - 1), j = ⟨b.1 + 1, by omega⟩ ↔ b = b₀ := fun b ↦ by
      rw [Fin.ext_iff, Fin.ext_iff]
      dsimp [b₀]
      omega
    have hterm : ∀ b : Fin (N - 1),
        phidot b * (if j = ⟨b.1 + 1, by omega⟩ then (1 : ℝ) else 0) =
          if b = b₀ then phidot b else 0 := fun b ↦ by
      by_cases hb : b = b₀
      · simp [hb, (hiff b).mpr hb]
      · have hj : j ≠ ⟨b.1 + 1, by omega⟩ := fun h ↦ hb ((hiff b).mp h)
        simp [hb, hj]
    simp [hterm]
    rfl
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hjlt : j.1 < N + 1 := j.isLt
    have hblt : b.1 < N - 1 := b.isLt
    have hne : j ≠ ⟨b.1 + 1, by omega⟩ := fun h ↦ by
      have hv : j.1 = b.1 + 1 := congrArg Fin.val h
      omega
    simp [hne]

/-- **Exact Legendre transformation identity**:
`∑_{i=0}^N ẋ_i (∂L_M / ∂ẋ_i) + ∑_{b=0}^{N-2} φ̇_b (∂L_M / ∂φ̇_b) - L_M = E_M`. -/
theorem mechLegendreIdentity {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) :
    (∑ i : Fin (N + 1), xdot i * mechJointMomentumX V Vcal vL vR x xdot φ phidot i) +
      (∑ b : Fin (N - 1), phidot b * mechJointMomentumPhi V Vcal vL vR x xdot φ phidot b) -
      mechLagrangian V Vcal vL vR x xdot φ phidot =
    mechEnergy V Vcal vL vR x xdot φ phidot := by
  have h1 :
      (∑ i : Fin (N + 1), xdot i * mechJointMomentumX V Vcal vL vR x xdot φ phidot i) =
      ∑ a : Fin N, -(segWidth x a / 6) * segSlope vL vR x φ a *
        (xdot a.succ *
          (2 * segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a) +
        xdot a.castSucc *
          (segVelTraceA vL vR x xdot φ phidot a + 2 * segVelTraceB vL vR x xdot φ phidot a)) := by
    simp_rw [mechJointMomentumX_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (N + 1))))
      (t := (Finset.univ : Finset (Fin N)))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsplit : ∀ i : Fin (N + 1),
        xdot i * (-(segWidth x a / 6) * segSlope vL vR x φ a *
          ((if a.succ = i then (1 : ℝ) else 0) *
            (2 * segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a) +
          (if a.castSucc = i then (1 : ℝ) else 0) *
            (segVelTraceA vL vR x xdot φ phidot a + 2 * segVelTraceB vL vR x xdot φ phidot a))) =
        (if a.succ = i then xdot i * (-(segWidth x a / 6) * segSlope vL vR x φ a *
            (2 * segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a))
          else 0) +
        (if a.castSucc = i then xdot i * (-(segWidth x a / 6) * segSlope vL vR x φ a *
            (segVelTraceA vL vR x xdot φ phidot a + 2 * segVelTraceB vL vR x xdot φ phidot a))
          else 0) := fun i ↦ by
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have h2 :
      (∑ b : Fin (N - 1), phidot b * mechJointMomentumPhi V Vcal vL vR x xdot φ phidot b) =
      ∑ a : Fin N, (segWidth x a / 6) *
        (jointPhiDot N phidot a.succ *
          (2 * segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a) +
        jointPhiDot N phidot a.castSucc *
          (segVelTraceA vL vR x xdot φ phidot a + 2 * segVelTraceB vL vR x xdot φ phidot a)) := by
    simp_rw [mechJointMomentumPhi_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (N - 1))))
      (t := (Finset.univ : Finset (Fin N)))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsplit : ∀ b : Fin (N - 1),
        phidot b * ((segWidth x a / 6) *
          ((if a.succ = ⟨b.1 + 1, by omega⟩ then (1 : ℝ) else 0) *
            (2 * segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a) +
          (if a.castSucc = ⟨b.1 + 1, by omega⟩ then (1 : ℝ) else 0) *
            (segVelTraceA vL vR x xdot φ phidot a + 2 * segVelTraceB vL vR x xdot φ phidot a))) =
        (phidot b * (if a.succ = ⟨b.1 + 1, by omega⟩ then (1 : ℝ) else 0)) *
          ((segWidth x a / 6) *
            (2 * segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a)) +
        (phidot b * (if a.castSucc = ⟨b.1 + 1, by omega⟩ then (1 : ℝ) else 0)) *
          ((segWidth x a / 6) *
            (segVelTraceA vL vR x xdot φ phidot a + 2 * segVelTraceB vL vR x xdot φ phidot a)) :=
      fun b ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_phidot_ite_eq phidot a.succ, sum_phidot_ite_eq phidot a.castSucc]
    ring
  have hkin2 :
      (∑ i : Fin (N + 1), xdot i * mechJointMomentumX V Vcal vL vR x xdot φ phidot i) +
        (∑ b : Fin (N - 1), phidot b * mechJointMomentumPhi V Vcal vL vR x xdot φ phidot b) =
      2 * mechKineticEnergy vL vR x xdot φ phidot := by
    rw [h1, h2, ← Finset.sum_add_distrib, mechKineticEnergy_eq_traceForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [segVelTraceA_def, segVelTraceB_def]
    ring
  rw [hkin2, mechLagrangian_def, mechEnergy_def]
  ring

/-- Exact parametric interval-integral representation of `potentialSlopeAvg`:
`potentialSlopeAvg V Vcal φ₀ φ₁ = ∫ s in 0..1, V (φ₀ + s * (φ₁ - φ₀))`, uniting the secant
formula `(Vcal φ₁ - Vcal φ₀) / (φ₁ - φ₀)` and the flat-segment limit `V φ₀`. -/
theorem potentialSlopeAvg_eq_intervalIntegral (V Vcal : ℝ → ℝ)
    (hV_cont : Continuous V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (φ₀ φ₁ : ℝ) :
    potentialSlopeAvg V Vcal φ₀ φ₁ = ∫ s in (0 : ℝ)..1, V (φ₀ + s * (φ₁ - φ₀)) := by
  by_cases hφ : φ₁ = φ₀
  · subst hφ
    simp only [potentialSlopeAvg_self, sub_self, mul_zero, add_zero,
      intervalIntegral.integral_const, sub_zero, one_smul]
  · rw [potentialSlopeAvg_of_ne V Vcal hφ]
    have hne : φ₁ - φ₀ ≠ 0 := sub_ne_zero.mpr hφ
    let F : ℝ → ℝ := fun s ↦ Vcal (φ₀ + s * (φ₁ - φ₀)) / (φ₁ - φ₀)
    have hF : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt F (V (φ₀ + s * (φ₁ - φ₀))) s := fun s _ ↦ by
      have harg : HasDerivAt (fun τ : ℝ ↦ φ₀ + τ * (φ₁ - φ₀)) (φ₁ - φ₀) s := by
        simpa using ((hasDerivAt_id' s).mul_const (φ₁ - φ₀)).const_add φ₀
      have hcomp := (hVcal (φ₀ + s * (φ₁ - φ₀))).comp s harg
      refine (hcomp.div_const (φ₁ - φ₀)).congr_deriv ?_
      field_simp [hne]
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((hV_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ φ₀ + s * (φ₁ - φ₀))).intervalIntegrable
        0 1)
    rw [hint]
    dsimp [F]
    simp only [one_mul, zero_mul, add_zero, add_sub_cancel]
    ring

/-- Joint continuity of `potentialSlopeAvg V Vcal φ₀ φ₁` when `V` is continuous with primitive
`Vcal`. -/
theorem continuous_potentialSlopeAvg (V Vcal : ℝ → ℝ)
    (hV_cont : Continuous V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) :
    Continuous (fun p : ℝ × ℝ ↦ potentialSlopeAvg V Vcal p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ potentialSlopeAvg V Vcal p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, V (p.1 + s * (p.2 - p.1)) := by
    ext p
    exact potentialSlopeAvg_eq_intervalIntegral V Vcal hV_cont hVcal p.1 p.2
  rw [hfun]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) (s : ℝ) ↦ V (p.1 + s * (p.2 - p.1))) ?_ 0 1
  exact hV_cont.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦
    q.1.1 + q.2 * (q.1.2 - q.1.1))

/-- Partial derivative of `potentialSlopeAvg V Vcal φ₀ φ₁` with respect to `φ₀` for `C¹` `V`. -/
theorem hasDerivAt_potentialSlopeAvg_left {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (φ₀ φ₁ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ potentialSlopeAvg V Vcal u φ₁)
      (∫ s in (0 : ℝ)..1, (1 - s) * deriv V (φ₀ + s * (φ₁ - φ₀))) φ₀ := by
  have hV_cont : Continuous V := hV_c1.continuous
  have hV'_cont : Continuous (deriv V) := hV_c1.continuous_deriv_one
  let F : ℝ → ℝ → ℝ := fun s u ↦ V (u + s * (φ₁ - u))
  let Ft : ℝ → ℝ → ℝ := fun s u ↦ (1 - s) * deriv V (u + s * (φ₁ - u))
  have hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Icc (φ₀ - 1) (φ₀ + 1)) :=
    (hV_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 + p.1 * (φ₁ - p.2))).continuousOn
  have hFt : ContinuousOn (Function.uncurry Ft) (Icc (0 : ℝ) 1 ×ˢ Icc (φ₀ - 1) (φ₀ + 1)) :=
    ((continuous_const.sub continuous_fst).mul
      (hV'_cont.comp
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 + p.1 * (φ₁ - p.2)))).continuousOn
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (φ₀ - 1) (φ₀ + 1),
      HasDerivAt (fun τ ↦ F s τ) (Ft s t) t := fun s _ t _ ↦ by
    have harg : HasDerivAt (fun τ : ℝ ↦ τ + s * (φ₁ - τ)) (1 - s) t := by
      have h1 := ((hasDerivAt_const t φ₁).sub (hasDerivAt_id' t)).const_mul s
      refine ((hasDerivAt_id' t).add h1).congr_deriv ?_
      ring
    have hV : HasDerivAt V (deriv V (t + s * (φ₁ - t))) (t + s * (φ₁ - t)) :=
      (hV_c1.differentiable one_ne_zero _).hasDerivAt
    refine (hV.comp t harg).congr_deriv ?_
    dsimp [Ft]
    ring
  have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn one_pos hF hFt hderiv
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (hasDerivAt_const φ₀ (0 : ℝ)) (hasDerivAt_const φ₀ (1 : ℝ))
  have hfun : (fun u : ℝ ↦ potentialSlopeAvg V Vcal u φ₁) =
      fun u : ℝ ↦ ∫ s in (0 : ℝ)..1, F s u := by
    ext u
    exact potentialSlopeAvg_eq_intervalIntegral V Vcal hV_cont hVcal u φ₁
  rw [hfun]
  refine hleib.congr_deriv ?_
  dsimp [Ft]
  ring

/-- Partial derivative of `potentialSlopeAvg V Vcal φ₀ φ₁` with respect to `φ₁` for `C¹` `V`. -/
theorem hasDerivAt_potentialSlopeAvg_right {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (φ₀ φ₁ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ potentialSlopeAvg V Vcal φ₀ u)
      (∫ s in (0 : ℝ)..1, s * deriv V (φ₀ + s * (φ₁ - φ₀))) φ₁ := by
  have hV_cont : Continuous V := hV_c1.continuous
  have hV'_cont : Continuous (deriv V) := hV_c1.continuous_deriv_one
  let F : ℝ → ℝ → ℝ := fun s u ↦ V (φ₀ + s * (u - φ₀))
  let Ft : ℝ → ℝ → ℝ := fun s u ↦ s * deriv V (φ₀ + s * (u - φ₀))
  have hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Icc (φ₁ - 1) (φ₁ + 1)) :=
    (hV_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ φ₀ + p.1 * (p.2 - φ₀))).continuousOn
  have hFt : ContinuousOn (Function.uncurry Ft) (Icc (0 : ℝ) 1 ×ˢ Icc (φ₁ - 1) (φ₁ + 1)) :=
    (continuous_fst.mul
      (hV'_cont.comp
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ φ₀ + p.1 * (p.2 - φ₀)))).continuousOn
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (φ₁ - 1) (φ₁ + 1),
      HasDerivAt (fun τ ↦ F s τ) (Ft s t) t := fun s _ t _ ↦ by
    have harg : HasDerivAt (fun τ : ℝ ↦ φ₀ + s * (τ - φ₀)) s t := by
      have h1 := ((hasDerivAt_id' t).sub_const φ₀).const_mul s
      refine (h1.const_add φ₀).congr_deriv ?_
      ring
    have hV : HasDerivAt V (deriv V (φ₀ + s * (t - φ₀))) (φ₀ + s * (t - φ₀)) :=
      (hV_c1.differentiable one_ne_zero _).hasDerivAt
    refine (hV.comp t harg).congr_deriv ?_
    dsimp [Ft]
    ring
  have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn one_pos hF hFt hderiv
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (hasDerivAt_const φ₁ (0 : ℝ)) (hasDerivAt_const φ₁ (1 : ℝ))
  have hfun : (fun u : ℝ ↦ potentialSlopeAvg V Vcal φ₀ u) =
      fun u : ℝ ↦ ∫ s in (0 : ℝ)..1, F s u := by
    ext u
    exact potentialSlopeAvg_eq_intervalIntegral V Vcal hV_cont hVcal φ₀ u
  rw [hfun]
  refine hleib.congr_deriv ?_
  dsimp [Ft]
  ring

/-- Joint continuity of the left partial derivative of `potentialSlopeAvg` for `C¹` `V`. -/
theorem continuous_potentialSlopeAvg_deriv_left {V : ℝ → ℝ} (hV_c1 : ContDiff ℝ 1 V) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, (1 - s) * deriv V (p.1 + s * (p.2 - p.1))) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) (s : ℝ) ↦ (1 - s) * deriv V (p.1 + s * (p.2 - p.1))) ?_ 0 1
  exact (continuous_const.sub continuous_snd).mul
    (hV_c1.continuous_deriv_one.comp
      (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 + q.2 * (q.1.2 - q.1.1)))

/-- Joint continuity of the right partial derivative of `potentialSlopeAvg` for `C¹` `V`. -/
theorem continuous_potentialSlopeAvg_deriv_right {V : ℝ → ℝ} (hV_c1 : ContDiff ℝ 1 V) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, s * deriv V (p.1 + s * (p.2 - p.1))) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) (s : ℝ) ↦ s * deriv V (p.1 + s * (p.2 - p.1))) ?_ 0 1
  exact continuous_snd.mul
    (hV_c1.continuous_deriv_one.comp
      (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 + q.2 * (q.1.2 - q.1.1)))

/-- Multivariate chain rule along `t ↦ F (v t)` on an open domain `U ⊆ (Fin K → ℝ)` given
continuous partial derivatives `dF`. -/
theorem hasDerivAt_comp_fin {K : ℕ} (U : Set (Fin K → ℝ)) (hU : IsOpen U)
    (F : (Fin K → ℝ) → ℝ) (dF : (Fin K → ℝ) → Fin K → ℝ)
    (hdF_part : ∀ v ∈ U, ∀ m : Fin K,
      HasDerivAt (fun u : ℝ ↦ F (Function.update v m u)) (dF v m) (v m))
    (hdF_cont : ∀ m : Fin K, ContinuousOn (fun v : Fin K → ℝ ↦ dF v m) U)
    {v : ℝ → Fin K → ℝ} {vdot : Fin K → ℝ} {t₀ : ℝ}
    (hvU : v t₀ ∈ U)
    (hv : ∀ m : Fin K, HasDerivAt (fun t ↦ v t m) (vdot m) t₀) :
    HasDerivAt (fun t : ℝ ↦ F (v t)) (∑ m : Fin K, dF (v t₀) m * vdot m) t₀ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU (v t₀) hvU
  have hv_ball : ∀ᶠ t in 𝓝 t₀, ∀ m : Fin K, |v t m - v t₀ m| < r := by
    refine eventually_all.mpr fun m ↦ ?_
    have hc : ContinuousAt (fun t ↦ v t m) t₀ := (hv m).continuousAt
    have hlt : Tendsto (fun t ↦ |v t m - v t₀ m|) (𝓝 t₀) (𝓝 0) := by
      simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hc
    exact hlt (Iio_mem_nhds hr_pos)
  let w : ℕ → ℝ → (Fin K → ℝ) := fun k t j ↦ if j.1 < k then v t j else v t₀ j
  have hw0 : ∀ t : ℝ, w 0 t = v t₀ := fun t ↦ by ext j; simp [w]
  have hwK : ∀ t : ℝ, w K t = v t := fun t ↦ by ext j; simp [w, j.isLt]
  have hw_mem : ∀ (k : ℕ) (t : ℝ), (∀ m : Fin K, |v t m - v t₀ m| < r) →
      ∀ (m₀ : Fin K) (u : ℝ), u ∈ uIcc (v t₀ m₀) (v t m₀) →
      Function.update (w k t) m₀ u ∈ U := by
    intro k t ht m₀ u hu
    apply hr_sub
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
    intro j
    rw [Real.dist_eq]
    by_cases hj : j = m₀
    · subst hj
      rw [Function.update_self]
      rw [Set.mem_uIcc] at hu
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hle : |u - v t₀ j| ≤ |v t j - v t₀ j| := by
          rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          linarith
        exact hle.trans_lt (ht j)
      · have hle : |u - v t₀ j| ≤ |v t j - v t₀ j| := by
          rw [abs_sub_comm u, abs_sub_comm (v t j),
            abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          linarith
        exact hle.trans_lt (ht j)
    · rw [Function.update_of_ne hj]
      dsimp [w]
      split_ifs
      · exact ht j
      · simpa [sub_self, abs_zero] using hr_pos
  have hstep : ∀ (k : ℕ) (hk : k ≤ K),
      HasDerivAt (fun t : ℝ ↦ F (w k t))
        (∑ m : Fin K, if m.1 < k then dF (v t₀) m * vdot m else 0) t₀ := by
    intro k hk
    induction k with
    | zero =>
        simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
        have hconst : (fun t : ℝ ↦ F (w 0 t)) = fun _ ↦ F (v t₀) := funext fun t ↦ by rw [hw0 t]
        rw [hconst]
        exact hasDerivAt_const t₀ _
    | succ n ih =>
        have hn : n < K := hk
        let m₀ : Fin K := ⟨n, hn⟩
        have ih' := ih (Nat.le_of_lt hn)
        have hdiff_lim : Tendsto
            (fun t : ℝ ↦ (t - t₀)⁻¹ * (F (w (n + 1) t) - F (w n t)))
            (𝓝[≠] t₀) (𝓝 (dF (v t₀) m₀ * vdot m₀)) := by
          have hmvt : ∀ t : ℝ, ∃ c : ℝ,
              c ∈ uIcc (v t₀ m₀) (v t m₀) ∧
              ((∀ m : Fin K, |v t m - v t₀ m| < r) →
                F (w (n + 1) t) - F (w n t) =
                  dF (Function.update (w n t) m₀ c) m₀ * (v t m₀ - v t₀ m₀)) := by
            intro t
            by_cases ht : ∀ m : Fin K, |v t m - v t₀ m| < r
            · have hw_upd : w (n + 1) t = Function.update (w n t) m₀ (v t m₀) := by
                ext j
                by_cases hj : j = m₀
                · subst hj; simp [w, m₀]
                · have hjne : j.1 ≠ n := fun h ↦ hj (Fin.ext h)
                  have hiff : j.1 < n + 1 ↔ j.1 < n := by omega
                  simp [w, hj, hiff]
              have hw_base : w n t = Function.update (w n t) m₀ (v t₀ m₀) := by
                ext j
                by_cases hj : j = m₀
                · subst hj; simp [w, m₀]
                · simp [w, hj]
              have hupd_idem : ∀ y : ℝ,
                  Function.update (Function.update (w n t) m₀ (v t₀ m₀)) m₀ y =
                    Function.update (w n t) m₀ y := by
                intro y
                ext j
                by_cases hj : j = m₀ <;> simp [hj]
              let g : ℝ → ℝ := fun u ↦ F (Function.update (w n t) m₀ u)
              have hg_deriv : ∀ u ∈ uIcc (v t₀ m₀) (v t m₀),
                  HasDerivAt g (dF (Function.update (w n t) m₀ u) m₀) u := by
                intro u hu
                have hupd : Function.update (Function.update (w n t) m₀ u) m₀ =
                    Function.update (w n t) m₀ := by
                  ext j x
                  by_cases hj : j = m₀ <;> simp [hj]
                have hd := hdF_part (Function.update (w n t) m₀ u) (hw_mem n t ht m₀ u hu) m₀
                rw [Function.update_self] at hd
                simpa [g, hupd] using hd
              rcases lt_trichotomy (v t₀ m₀) (v t m₀) with hlt | heq | hlt
              · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
                  (fun u ↦ dF (Function.update (w n t) m₀ u) m₀) hlt
                  (fun u hu ↦ (hg_deriv u (uIcc_of_le hlt.le ▸ hu)).continuousAt.continuousWithinAt)
                  (fun u hu ↦ hg_deriv u (uIcc_of_le hlt.le ▸ Set.Ioo_subset_Icc_self hu))
                have hmem : c ∈ uIcc (v t₀ m₀) (v t m₀) :=
                  ⟨min_le_of_left_le hc.1.le, le_max_of_le_right hc.2.le⟩
                refine ⟨c, hmem, fun _ ↦ ?_⟩
                have hsub : F (w (n + 1) t) - F (w n t) = g (v t m₀) - g (v t₀ m₀) := by
                  rw [hw_upd, hw_base, hupd_idem]
                rw [hsub]
                have hne : v t m₀ - v t₀ m₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
                rw [hslope]
                field_simp [hne]
              · refine ⟨v t₀ m₀, by simp [heq], fun _ ↦ ?_⟩
                have hsub : F (w (n + 1) t) - F (w n t) = g (v t m₀) - g (v t₀ m₀) := by
                  rw [hw_upd, hw_base, hupd_idem]
                rw [hsub, ← heq]
                ring
              · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
                  (fun u ↦ dF (Function.update (w n t) m₀ u) m₀) hlt
                  (fun u hu ↦ (hg_deriv u (uIcc_of_ge hlt.le ▸ hu)).continuousAt.continuousWithinAt)
                  (fun u hu ↦ hg_deriv u (uIcc_of_ge hlt.le ▸ Set.Ioo_subset_Icc_self hu))
                have hmem : c ∈ uIcc (v t₀ m₀) (v t m₀) :=
                  ⟨min_le_of_right_le hc.1.le, le_max_of_le_left hc.2.le⟩
                refine ⟨c, hmem, fun _ ↦ ?_⟩
                have hsub : F (w (n + 1) t) - F (w n t) = g (v t m₀) - g (v t₀ m₀) := by
                  rw [hw_upd, hw_base, hupd_idem]
                rw [hsub]
                have hne : v t₀ m₀ - v t m₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
                calc g (v t m₀) - g (v t₀ m₀)
                    = -(g (v t₀ m₀) - g (v t m₀)) := by ring
                  _ = -(dF (Function.update (w n t) m₀ c) m₀ * (v t₀ m₀ - v t m₀)) := by
                      rw [hslope]
                      field_simp [hne]
                  _ = dF (Function.update (w n t) m₀ c) m₀ * (v t m₀ - v t₀ m₀) := by ring
            · exact ⟨v t₀ m₀, left_mem_uIcc, fun h ↦ absurd h ht⟩
          choose c hc_mem hc_eq using hmvt
          have hc_lim : Tendsto c (𝓝 t₀) (𝓝 (v t₀ m₀)) := by
            have hvt_lim : Tendsto (fun t ↦ v t m₀) (𝓝 t₀) (𝓝 (v t₀ m₀)) :=
              (hv m₀).continuousAt
            refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
            refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
              (tendsto_iff_norm_sub_tendsto_zero.mp hvt_lim)
            have hmem := hc_mem t
            rw [Real.norm_eq_abs, Real.norm_eq_abs]
            rcases le_total (v t₀ m₀) (v t m₀) with hle | hle
            · rw [uIcc_of_le hle] at hmem
              rw [abs_of_nonneg (sub_nonneg.mpr hmem.1), abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [hmem.2]
            · rw [uIcc_of_ge hle] at hmem
              rw [abs_sub_comm (c t), abs_of_nonneg (sub_nonneg.mpr hmem.2),
                abs_sub_comm (v t m₀), abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [hmem.1]
          have hvec_lim :
              Tendsto (fun t ↦ Function.update (w n t) m₀ (c t)) (𝓝 t₀) (𝓝 (v t₀)) := by
            refine tendsto_pi_nhds.mpr fun j ↦ ?_
            by_cases hj : j = m₀
            · subst hj
              simpa using hc_lim
            · simp only [Function.update_of_ne hj, w]
              split_ifs
              · exact (hv j).continuousAt
              · exact tendsto_const_nhds
          have hd_lim : Tendsto
              (fun t ↦ dF (Function.update (w n t) m₀ (c t)) m₀)
              (𝓝[≠] t₀) (𝓝 (dF (v t₀) m₀)) :=
            (((hdF_cont m₀).continuousAt (hU.mem_nhds hvU)).tendsto.comp hvec_lim).mono_left
              nhdsWithin_le_nhds
          have hslope_lim : Tendsto
              (fun t : ℝ ↦ (t - t₀)⁻¹ * (v t m₀ - v t₀ m₀))
              (𝓝[≠] t₀) (𝓝 (vdot m₀)) := by
            have h1 := hasDerivAt_iff_tendsto_slope.mp (hv m₀)
            refine h1.congr fun t ↦ ?_
            rw [slope_def_field, div_eq_inv_mul]
          have hprod : Tendsto
              (fun t : ℝ ↦
                dF (Function.update (w n t) m₀ (c t)) m₀ * ((t - t₀)⁻¹ * (v t m₀ - v t₀ m₀)))
              (𝓝[≠] t₀) (𝓝 (dF (v t₀) m₀ * vdot m₀)) :=
            hd_lim.mul hslope_lim
          refine hprod.congr' ?_
          filter_upwards [nhdsWithin_le_nhds hv_ball] with t ht
          rw [hc_eq t ht]
          ring
        have hdiff : HasDerivAt (fun t : ℝ ↦ F (w (n + 1) t) - F (w n t))
            (dF (v t₀) m₀ * vdot m₀) t₀ := by
          have h0 : F (w (n + 1) t₀) - F (w n t₀) = 0 := by
            have h1 : w (n + 1) t₀ = v t₀ := by ext j; simp [w]
            have h2 : w n t₀ = v t₀ := by ext j; simp [w]
            rw [h1, h2, sub_self]
          rw [hasDerivAt_iff_tendsto_slope]
          refine hdiff_lim.congr fun t ↦ ?_
          rw [slope_def_field, h0, sub_zero, div_eq_inv_mul]
        have hadd := hdiff.add ih'
        have hsum_split :
            dF (v t₀) m₀ * vdot m₀ +
              (∑ m : Fin K, if m.1 < n then dF (v t₀) m * vdot m else 0) =
            ∑ m : Fin K, if m.1 < n + 1 then dF (v t₀) m * vdot m else 0 := by
          have h1 : ∀ m : Fin K,
              (if m.1 < n + 1 then dF (v t₀) m * vdot m else 0) =
              (if m = m₀ then dF (v t₀) m * vdot m else 0) +
              (if m.1 < n then dF (v t₀) m * vdot m else 0) := by
            intro m
            by_cases hm : m = m₀
            · subst hm
              have hlt : m₀.1 < n + 1 := Nat.lt_succ_self n
              have hnlt : ¬ (m₀.1 < n) := lt_irrefl n
              simp [hlt, hnlt]
            · have hmne : m.1 ≠ n := fun h ↦ hm (Fin.ext h)
              have hiff : m.1 < n + 1 ↔ m.1 < n := by omega
              simp [hm, hiff]
          simp_rw [h1, Finset.sum_add_distrib]
          simp
        rw [← hsum_split]
        refine hadd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
        dsimp
        ring
  have hK := hstep K le_rfl
  have hsum_univ : (∑ m : Fin K, if m.1 < K then dF (v t₀) m * vdot m else 0) =
      ∑ m : Fin K, dF (v t₀) m * vdot m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [m.isLt]
  rw [hsum_univ] at hK
  refine hK.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp
  rw [hwK t]

end TimeTranslation

/-! ### 4. Galilean Boost Law and Comoving-Frame Reduction -/

section GalileanBoost

/-- **Galilean boost transformation of total discrete momentum**:
under a uniform boost `x_a(t) ↦ x_a(t) - V t` (with velocity shift `ẋ_a ↦ ẋ_a - V`),
`P_M` shifts by `-M V` where `M = totalMass vL vR x φ`. -/
theorem mechMomentum_galileanBoost {N : ℕ} (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (V : ℝ) :
    mechMomentum vL vR x (fun i ↦ xdot i - V) φ phidot =
      mechMomentum vL vR x xdot φ phidot - totalMass vL vR x φ * V := by
  rw [mechMomentum_def, mechMomentum_def, totalMass_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hA : segVelTraceA vL vR x (fun i ↦ xdot i - V) φ phidot a =
      segVelTraceA vL vR x xdot φ phidot a + segSlope vL vR x φ a * V := by
    simp only [segVelTraceA_def]
    ring
  have hB : segVelTraceB vL vR x (fun i ↦ xdot i - V) φ phidot a =
      segVelTraceB vL vR x xdot φ phidot a + segSlope vL vR x φ a * V := by
    simp only [segVelTraceB_def]
    ring
  have hj : segJump vL vR φ a = segSlope vL vR x φ a * segWidth x a :=
    (segSlope_mul_segWidth fun h ↦ absurd h (hx a)).symm
  rw [mechSegMomentum_def, mechSegMomentum_def, segAvgVel_def, segAvgVel_def, hA, hB,
    segMass_def, hj]
  ring

/-- **Galilean boost transformation law of `L_M` (breaking Galilean invariance)**:
under `x_a(t) ↦ x_a(t) - V t`,
`L_M(x - V t, ẋ - V) = L_M(x, ẋ) - P_M V + (1 / 2) M V^2`.
Because `totalMass` `M` is not conserved in general, Galilean relativity is lost. -/
theorem mechLagrangian_galileanBoost {N : ℕ} (W Wcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (V : ℝ) :
    mechLagrangian W Wcal vL vR x (fun i ↦ xdot i - V) φ phidot =
      mechLagrangian W Wcal vL vR x xdot φ phidot -
        mechMomentum vL vR x xdot φ phidot * V +
        (1 / 2 : ℝ) * totalMass vL vR x φ * V ^ 2 := by
  rw [mechLagrangian_def, mechLagrangian_def, mechKineticEnergy_eq_traceForm,
    mechKineticEnergy_eq_traceForm, mechMomentum_def, totalMass_def,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  have hseg : ∀ a : Fin N,
      (segWidth x a / 6) *
        (segVelTraceA vL vR x (fun i ↦ xdot i - V) φ phidot a ^ 2 +
          segVelTraceA vL vR x (fun i ↦ xdot i - V) φ phidot a *
            segVelTraceB vL vR x (fun i ↦ xdot i - V) φ phidot a +
          segVelTraceB vL vR x (fun i ↦ xdot i - V) φ phidot a ^ 2) =
      (segWidth x a / 6) *
        (segVelTraceA vL vR x xdot φ phidot a ^ 2 +
          segVelTraceA vL vR x xdot φ phidot a * segVelTraceB vL vR x xdot φ phidot a +
          segVelTraceB vL vR x xdot φ phidot a ^ 2) -
        mechSegMomentum vL vR x xdot φ phidot a * V +
        (1 / 2 : ℝ) * segMass vL vR x φ a * V ^ 2 := fun a ↦ by
    have hA : segVelTraceA vL vR x (fun i ↦ xdot i - V) φ phidot a =
        segVelTraceA vL vR x xdot φ phidot a + segSlope vL vR x φ a * V := by
      simp only [segVelTraceA_def]
      ring
    have hB : segVelTraceB vL vR x (fun i ↦ xdot i - V) φ phidot a =
        segVelTraceB vL vR x xdot φ phidot a + segSlope vL vR x φ a * V := by
      simp only [segVelTraceB_def]
      ring
    have hj : segJump vL vR φ a = segSlope vL vR x φ a * segWidth x a :=
      (segSlope_mul_segWidth fun h ↦ absurd h (hx a)).symm
    rw [hA, hB, mechSegMomentum_def, segAvgVel_def, hj, segMass_def]
    ring
  simp_rw [hseg, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- **Rigid comoving-frame shift of momentum**: under `x_a(t) = x̃_a(t) + r(t)`,
`P_M(x̃ + r, x̃̇ + ṙ) = P_M(x̃, x̃̇) + M(x̃) ṙ`. -/
theorem mechMomentum_rigidShift {N : ℕ} (vL vR : ℝ)
    {xtilde : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth xtilde a ≠ 0)
    (xtdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (r rdot : ℝ) :
    mechMomentum vL vR (fun i ↦ xtilde i + r) (fun i ↦ xtdot i + rdot) φ phidot =
      mechMomentum vL vR xtilde xtdot φ phidot + totalMass vL vR xtilde φ * rdot := by
  have h2 := mechMomentum_galileanBoost vL vR hx xtdot φ phidot (-rdot)
  have hvel : (fun i ↦ xtdot i - -rdot) = fun i ↦ xtdot i + rdot := by
    ext i
    ring
  rw [hvel] at h2
  have hpos : mechMomentum vL vR (fun i ↦ xtilde i + r) (fun i ↦ xtdot i + rdot) φ phidot =
      mechMomentum vL vR xtilde (fun i ↦ xtdot i + rdot) φ phidot := by
    simp_rw [mechMomentum_def, mechSegMomentum_def, segAvgVel_def, segVelTraceA_translate,
      segVelTraceB_translate]
  linarith

/-- **Rigid comoving-frame shift of the mech-Lagrangian**: under `x_a(t) = x̃_a(t) + r(t)`,
`L_M(x̃ + r, x̃̇ + ṙ) = L_M(x̃, x̃̇) + P_M(x̃, x̃̇) ṙ + (1 / 2) M(x̃) ṙ^2`. -/
theorem mechLagrangian_rigidShift {N : ℕ} (W Wcal : ℝ → ℝ) (vL vR : ℝ)
    {xtilde : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth xtilde a ≠ 0)
    (xtdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (r rdot : ℝ) :
    mechLagrangian W Wcal vL vR (fun i ↦ xtilde i + r) (fun i ↦ xtdot i + rdot) φ phidot =
      mechLagrangian W Wcal vL vR xtilde xtdot φ phidot +
        mechMomentum vL vR xtilde xtdot φ phidot * rdot +
        (1 / 2 : ℝ) * totalMass vL vR xtilde φ * rdot ^ 2 := by
  rw [mechLagrangian_translate]
  have h2 := mechLagrangian_galileanBoost W Wcal vL vR hx xtdot φ phidot (-rdot)
  have hvel : (fun i ↦ xtdot i - -rdot) = fun i ↦ xtdot i + rdot := by
    ext i
    ring
  rw [hvel] at h2
  linarith

/-- Center-of-mass position `r = (1 / (N + 1)) ∑ x_i` of the `(N + 1)` joints. -/
def mechCenterPos {N : ℕ} (x : Fin (N + 1) → ℝ) : ℝ :=
  (∑ i : Fin (N + 1), x i) / (N + 1 : ℝ)

theorem mechCenterPos_def {N : ℕ} (x : Fin (N + 1) → ℝ) :
    mechCenterPos x = (∑ i : Fin (N + 1), x i) / (N + 1 : ℝ) := rfl

/-- Zero-sum relative joint coordinates `x̃_i = x_i - r` around `mechCenterPos x`. -/
def mechRelativeCoords {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  x i - mechCenterPos x

theorem mechRelativeCoords_def {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    mechRelativeCoords x i = x i - mechCenterPos x := rfl

/-- Relative coordinates sum to zero: `∑_{i=0}^N x̃_i = 0`. -/
theorem sum_mechRelativeCoords {N : ℕ} (x : Fin (N + 1) → ℝ) :
    (∑ i : Fin (N + 1), mechRelativeCoords x i) = 0 := by
  simp_rw [mechRelativeCoords_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mechCenterPos_def]
  have hN : (N + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hN]
  push_cast
  ring

/-- Reconstruction `x_i = x̃_i + r` from relative coordinates and center of mass. -/
theorem mechRelativeCoords_add_center {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    mechRelativeCoords x i + mechCenterPos x = x i := by
  rw [mechRelativeCoords_def]
  ring

/-- **Comoving center-of-mass equation of motion**: along any `MechEulerLagrange`
trajectory decomposed as `x_a(t) = x̃_a(t) + r(t)`,
`d/dt (M(x̃) ṙ + P_M(x̃)) = 0`. -/
theorem mechRigidShift_eom_r {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {xtilde : ℝ → Fin (N + 1) → ℝ} {r : ℝ → ℝ} {φ : ℝ → Fin (N - 1) → ℝ}
    (hx_ne : ∀ (s : ℝ) (a : Fin N), segWidth (xtilde s) a ≠ 0)
    (hx_diff : ∀ (j : Fin (N + 1)) (s : ℝ), DifferentiableAt ℝ (fun τ ↦ xtilde τ j) s)
    (hr_diff : ∀ s : ℝ, DifferentiableAt ℝ r s)
    (heom : MechEulerLagrange V Vcal vL vR (fun s i ↦ xtilde s i + r s) φ) (t : ℝ) :
    HasDerivAt (fun s ↦
      totalMass vL vR (xtilde s) (φ s) * deriv r s +
        mechMomentum vL vR (xtilde s) (fun j ↦ deriv (fun τ ↦ xtilde τ j) s)
          (φ s) (fun b ↦ deriv (fun τ ↦ φ τ b) s))
      0 t := by
  let x : ℝ → Fin (N + 1) → ℝ := fun s i ↦ xtilde s i + r s
  have hP_eq : (fun s ↦
      totalMass vL vR (xtilde s) (φ s) * deriv r s +
        mechMomentum vL vR (xtilde s) (fun j ↦ deriv (fun τ ↦ xtilde τ j) s)
          (φ s) (fun b ↦ deriv (fun τ ↦ φ τ b) s)) =
      fun s ↦ ∑ i : Fin (N + 1),
        mechJointMomentumX V Vcal vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s)
          (φ s) (fun b ↦ deriv (fun τ ↦ φ τ b) s) i := by
    ext s
    have hx_ne' : ∀ a : Fin N, segWidth (x s) a ≠ 0 := fun a ↦ by
      simpa [x, segWidth_translate] using hx_ne s a
    have hderiv_add : (fun j ↦ deriv (fun τ ↦ x τ j) s) =
        fun j ↦ deriv (fun τ ↦ xtilde τ j) s + deriv r s := by
      ext j
      exact deriv_add (hx_diff j s) (hr_diff s)
    rw [sum_mechJointMomentumX_eq_mechMomentum V Vcal vL vR hx_ne', hderiv_add]
    have hshift := mechMomentum_rigidShift vL vR (hx_ne s)
      (fun j ↦ deriv (fun τ ↦ xtilde τ j) s) (φ s) (fun b ↦ deriv (fun τ ↦ φ τ b) s)
      (r s) (deriv r s)
    change mechMomentum vL vR (fun i ↦ xtilde s i + r s) _ (φ s) _ = _ at hshift
    linarith
  have hsum := hasDerivAt_finset_sum_fun Finset.univ
    (fun i s ↦ mechJointMomentumX V Vcal vL vR (x s) (fun j ↦ deriv (fun τ ↦ x τ j) s)
      (φ s) (fun b ↦ deriv (fun τ ↦ φ τ b) s) i)
    (fun i ↦ mechJointForceX V Vcal vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t)
      (φ t) (fun b ↦ deriv (fun τ ↦ φ τ b) t) i)
    t (fun i _ ↦ heom.1 t i)
  have hx_ne_t : ∀ a : Fin N, segWidth (x t) a ≠ 0 := fun a ↦ by
    simpa [x, segWidth_translate] using hx_ne t a
  rw [sum_mechForceX_eq_zero V Vcal vL vR hx_ne_t] at hsum
  rwa [hP_eq]

/-- **Comoving quadrature momentum-shift law**: given any relative trajectory
`x̃(t)` with constant momentum `P̃`, setting
`r(t) = r₀ + (P - P̃) ∫_0^t dτ / M(x̃(τ))` produces `x(t) = x̃(t) + r(t)` carrying exact total
momentum `P_M(x(t)) = P` at every time `t`. -/
theorem mechMomentum_comovingQuadrature {N : ℕ} (vL vR : ℝ)
    {xtilde : ℝ → Fin (N + 1) → ℝ} {φ : ℝ → Fin (N - 1) → ℝ}
    (hx_ne : ∀ (s : ℝ) (a : Fin N), segWidth (xtilde s) a ≠ 0)
    (hx_diff : ∀ (j : Fin (N + 1)) (s : ℝ), DifferentiableAt ℝ (fun τ ↦ xtilde τ j) s)
    (hM_cont : Continuous (fun s ↦ totalMass vL vR (xtilde s) (φ s)))
    (hM_ne : ∀ s : ℝ, totalMass vL vR (xtilde s) (φ s) ≠ 0)
    {P Ptilde : ℝ}
    (hPtilde : ∀ s : ℝ,
      mechMomentum vL vR (xtilde s) (fun j ↦ deriv (fun τ ↦ xtilde τ j) s)
        (φ s) (fun b ↦ deriv (fun τ ↦ φ τ b) s) = Ptilde)
    (r0 t : ℝ) :
    let r : ℝ → ℝ := fun s ↦ r0 + (P - Ptilde) * ∫ τ in (0 : ℝ)..s,
      (totalMass vL vR (xtilde τ) (φ τ))⁻¹
    mechMomentum vL vR (fun i ↦ xtilde t i + r t)
      (fun j ↦ deriv (fun τ ↦ xtilde τ j + r τ) t)
      (φ t) (fun b ↦ deriv (fun τ ↦ φ τ b) t) = P := by
  intro r
  let g : ℝ → ℝ := fun τ ↦ (totalMass vL vR (xtilde τ) (φ τ))⁻¹
  have hg_cont : Continuous g := hM_cont.inv₀ hM_ne
  have hint_deriv : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hg_cont.continuousAt
  have hr_deriv : HasDerivAt r ((P - Ptilde) * g t) t :=
    (hint_deriv.const_mul (P - Ptilde)).const_add r0
  have hderiv_add : (fun j ↦ deriv (fun τ ↦ xtilde τ j + r τ) t) =
      fun j ↦ deriv (fun τ ↦ xtilde τ j) t + deriv r t := by
    ext j
    exact deriv_add (hx_diff j t) hr_deriv.differentiableAt
  rw [hderiv_add, mechMomentum_rigidShift vL vR (hx_ne t), hPtilde t, hr_deriv.deriv]
  dsimp [g]
  have hMt : totalMass vL vR (xtilde t) (φ t) ≠ 0 := hM_ne t
  calc Ptilde + totalMass vL vR (xtilde t) (φ t) *
        ((P - Ptilde) * (totalMass vL vR (xtilde t) (φ t))⁻¹)
      = Ptilde + (P - Ptilde) *
          (totalMass vL vR (xtilde t) (φ t) * (totalMass vL vR (xtilde t) (φ t))⁻¹) := by ring
    _ = Ptilde + (P - Ptilde) * 1 := by rw [mul_inv_cancel₀ hMt]
    _ = P := by ring

end GalileanBoost

end
end Papers.arxiv_2202_05675

