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
public import Papers.arxiv_2202_05675.Dynamics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Coordinate Forces and Time-Translation Energy Conservation

This module formalizes the explicit coordinate force representations and time-translation energy
conservation (`mechEnergy_conserved`) of the effective mech-Lagrangian `L_M` from Section II.D of
Filip Blaschke and Ondřej Nicolas Karpíšek,
*Mechanization of scalar field theory in 1+1 dimensions* (`arXiv:2202.05675v1`):

* **Explicit coordinate forces**: `segLagDerivW`, `mechJointForceX_eq_derivW`, `segLagPhiDeriv`,
  and `mechJointForcePhi_eq_sum`.
* **Time derivative of `L_M` and Noether energy conservation**: `hasDerivAt_mechLagrangian_time`
  and `mechEnergy_conserved`.

## Source correspondence

* `master2.tex` (`arXiv:2202.05675v1`), Section II.D
  (time-translation symmetry and energy conservation).
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

noncomputable section

open Filter Set Topology

/-! ### 1. Segment Force Formulas for Coordinates `x_i` and `φ_b` -/

section CoordinateForces

/-- Segment Lagrangian contribution viewed as a function of segment width `w`. -/
def segLagW (V Vcal : ℝ → ℝ) (yA yB zA zB φ₀ φ₁ w : ℝ) : ℝ :=
  let j := φ₁ - φ₀
  let k := j / w
  (w / 6) * ((zA - k * yA) ^ 2 + (zA - k * yA) * (zB - k * yB) + (zB - k * yB) ^ 2) -
    (1 / 2 : ℝ) * k ^ 2 * w - w * potentialSlopeAvg V Vcal φ₀ φ₁

theorem segLagW_def (V Vcal : ℝ → ℝ) (yA yB zA zB φ₀ φ₁ w : ℝ) :
    segLagW V Vcal yA yB zA zB φ₀ φ₁ w =
      let j := φ₁ - φ₀
      let k := j / w
      (w / 6) * ((zA - k * yA) ^ 2 + (zA - k * yA) * (zB - k * yB) + (zB - k * yB) ^ 2) -
        (1 / 2 : ℝ) * k ^ 2 * w - w * potentialSlopeAvg V Vcal φ₀ φ₁ := rfl

/-- Partial derivative of `segLagW` with respect to segment width `w`. -/
def segLagDerivW (V Vcal : ℝ → ℝ) (yA yB zA zB φ₀ φ₁ w : ℝ) : ℝ :=
  let j := φ₁ - φ₀
  let k := j / w
  let k' := -(j / w ^ 2)
  let fA := zA - k * yA
  let fB := zB - k * yB
  let fA' := -(k' * yA)
  let fB' := -(k' * yB)
  (1 / 6 : ℝ) * (fA ^ 2 + fA * fB + fB ^ 2) +
    (w / 6) * (2 * fA * fA' + (fA' * fB + fA * fB') + 2 * fB * fB') -
    (k * k' * w + (1 / 2 : ℝ) * k ^ 2) -
    potentialSlopeAvg V Vcal φ₀ φ₁

theorem segLagDerivW_def (V Vcal : ℝ → ℝ) (yA yB zA zB φ₀ φ₁ w : ℝ) :
    segLagDerivW V Vcal yA yB zA zB φ₀ φ₁ w =
      let j := φ₁ - φ₀
      let k := j / w
      let k' := -(j / w ^ 2)
      let fA := zA - k * yA
      let fB := zB - k * yB
      let fA' := -(k' * yA)
      let fB' := -(k' * yB)
      (1 / 6 : ℝ) * (fA ^ 2 + fA * fB + fB ^ 2) +
        (w / 6) * (2 * fA * fA' + (fA' * fB + fA * fB') + 2 * fB * fB') -
        (k * k' * w + (1 / 2 : ℝ) * k ^ 2) -
        potentialSlopeAvg V Vcal φ₀ φ₁ := rfl

/-- Width derivative of `segLagW` for `w ≠ 0`. -/
theorem hasDerivAt_segLagW (V Vcal : ℝ → ℝ) (yA yB zA zB φ₀ φ₁ w : ℝ) (hw : w ≠ 0) :
    HasDerivAt (segLagW V Vcal yA yB zA zB φ₀ φ₁)
      (segLagDerivW V Vcal yA yB zA zB φ₀ φ₁ w) w := by
  let j := φ₁ - φ₀
  have hk : HasDerivAt (fun u : ℝ ↦ j / u) (-(j / w ^ 2)) w := by
    have hdiv := (hasDerivAt_const w j).div (hasDerivAt_id' w) hw
    refine hdiv.congr_deriv ?_
    ring
  have hfA : HasDerivAt (fun u : ℝ ↦ zA - (j / u) * yA) (-(-(j / w ^ 2) * yA)) w :=
    ((hasDerivAt_const w zA).sub (hk.mul_const yA)).congr_deriv (by ring)
  have hfB : HasDerivAt (fun u : ℝ ↦ zB - (j / u) * yB) (-(-(j / w ^ 2) * yB)) w :=
    ((hasDerivAt_const w zB).sub (hk.mul_const yB)).congr_deriv (by ring)
  have hQ : HasDerivAt
      (fun u : ℝ ↦ (zA - (j / u) * yA) ^ 2 +
        (zA - (j / u) * yA) * (zB - (j / u) * yB) + (zB - (j / u) * yB) ^ 2)
      ((2 * (zA - (j / w) * yA) ^ 1 * (-(-(j / w ^ 2) * yA))) +
        ((-(-(j / w ^ 2) * yA)) * (zB - (j / w) * yB) +
          (zA - (j / w) * yA) * (-(-(j / w ^ 2) * yB))) +
        (2 * (zB - (j / w) * yB) ^ 1 * (-(-(j / w ^ 2) * yB)))) w :=
    ((hfA.pow 2).add (hfA.mul hfB)).add (hfB.pow 2)
  have hT : HasDerivAt
      (fun u : ℝ ↦ (u / 6) * ((zA - (j / u) * yA) ^ 2 +
        (zA - (j / u) * yA) * (zB - (j / u) * yB) + (zB - (j / u) * yB) ^ 2)) _ w :=
    ((hasDerivAt_id' w).div_const 6).mul hQ
  have hG : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (j / u) ^ 2 * u) _ w :=
    (((hk.pow 2).const_mul (1 / 2 : ℝ)).mul (hasDerivAt_id' w))
  have hP : HasDerivAt (fun u : ℝ ↦ u * potentialSlopeAvg V Vcal φ₀ φ₁)
      (1 * potentialSlopeAvg V Vcal φ₀ φ₁) w :=
    (hasDerivAt_id' w).mul_const _
  refine ((hT.sub hG).sub hP).congr_deriv ?_
  dsimp [segLagDerivW, j]
  ring

/-- Explicit segment-difference representation of `mechJointForceX` (`∂L_M / ∂x_i`). -/
theorem mechJointForceX_eq_derivW {N : ℕ} (V Vcal : ℝ → ℝ) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    mechJointForceX V Vcal vL vR x xdot φ phidot i =
      ∑ a : Fin N,
        ((if a.succ = i then (1 : ℝ) else 0) - (if a.castSucc = i then (1 : ℝ) else 0)) *
          segLagDerivW V Vcal (xdot a.succ) (xdot a.castSucc)
            (jointPhiDot N phidot a.succ) (jointPhiDot N phidot a.castSucc)
            (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)
            (segWidth x a) := by
  rw [mechJointForceX_def]
  have hlag_sum : ∀ y : Fin (N + 1) → ℝ,
      mechLagrangian V Vcal vL vR y xdot φ phidot =
        ∑ a : Fin N, segLagW V Vcal (xdot a.succ) (xdot a.castSucc)
          (jointPhiDot N phidot a.succ) (jointPhiDot N phidot a.castSucc)
          (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)
          (y a.succ - y a.castSucc) := fun y ↦ by
    rw [mechLagrangian_eq_segKineticTerm, mechGradientEnergy_def, mechPotentialEnergy_def,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [segLagW, segKineticTerm_def, segSlope_def, segJump_def, segWidth_def]
    ring
  have hfun : (fun u : ℝ ↦ mechLagrangian V Vcal vL vR (Function.update x i u) xdot φ phidot) =
      fun u : ℝ ↦ ∑ a : Fin N, segLagW V Vcal (xdot a.succ) (xdot a.castSucc)
        (jointPhiDot N phidot a.succ) (jointPhiDot N phidot a.castSucc)
        (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)
        (Function.update x i u a.succ - Function.update x i u a.castSucc) :=
    funext fun u ↦ hlag_sum (Function.update x i u)
  rw [hfun]
  have hterm : ∀ a : Fin N,
      HasDerivAt
        (fun u : ℝ ↦ segLagW V Vcal (xdot a.succ) (xdot a.castSucc)
          (jointPhiDot N phidot a.succ) (jointPhiDot N phidot a.castSucc)
          (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)
          (Function.update x i u a.succ - Function.update x i u a.castSucc))
        (((if a.succ = i then (1 : ℝ) else 0) - (if a.castSucc = i then (1 : ℝ) else 0)) *
          segLagDerivW V Vcal (xdot a.succ) (xdot a.castSucc)
            (jointPhiDot N phidot a.succ) (jointPhiDot N phidot a.castSucc)
            (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)
            (segWidth x a)) (x i) := fun a ↦ by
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
    have hseg' : HasDerivAt (segLagW V Vcal (xdot a.succ) (xdot a.castSucc)
        (jointPhiDot N phidot a.succ) (jointPhiDot N phidot a.castSucc)
        (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ))
        (segLagDerivW V Vcal (xdot a.succ) (xdot a.castSucc)
          (jointPhiDot N phidot a.succ) (jointPhiDot N phidot a.castSucc)
          (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)
          (segWidth x a))
        (Function.update x i (x i) a.succ - Function.update x i (x i) a.castSucc) := by
      simpa [segWidth_def] using hasDerivAt_segLagW V Vcal (xdot a.succ) (xdot a.castSucc)
        (jointPhiDot N phidot a.succ) (jointPhiDot N phidot a.castSucc)
        (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ) (segWidth x a) (hx a)
    refine (hseg'.comp (x i) hw).congr_deriv ?_
    ring
  exact (hasDerivAt_finset_sum_fun Finset.univ _ _ (x i) fun a _ ↦ hterm a).deriv

/-- Segment contribution to `∂L_M / ∂φ_b`. -/
def segLagPhiDeriv {N : ℕ} (V : ℝ → ℝ) (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1))
    (a : Fin N) : ℝ :=
  let j₀ : Fin (N + 1) := ⟨b.1 + 1, by omega⟩
  let c : ℝ := (if a.succ = j₀ then (1 : ℝ) else 0) - (if a.castSucc = j₀ then (1 : ℝ) else 0)
  let w := segWidth x a
  let j := segJump vL vR φ a
  let k := j / w
  let k' := c / w
  let fA := jointPhiDot N phidot a.succ - k * xdot a.succ
  let fB := jointPhiDot N phidot a.castSucc - k * xdot a.castSucc
  let fA' := -(k' * xdot a.succ)
  let fB' := -(k' * xdot a.castSucc)
  let φ0 := jointPhi N vL vR φ a.castSucc
  let φ1 := jointPhi N vL vR φ a.succ
  (w / 6) * (2 * fA * fA' + (fA' * fB + fA * fB') + 2 * fB * fB') -
    k * k' * w -
    w * (if a.castSucc = j₀ then ∫ s in (0 : ℝ)..1, (1 - s) * deriv V (φ0 + s * (φ1 - φ0))
      else if a.succ = j₀ then ∫ s in (0 : ℝ)..1, s * deriv V (φ0 + s * (φ1 - φ0))
      else 0)

theorem segLagPhiDeriv_def {N : ℕ} (V : ℝ → ℝ) (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1))
    (a : Fin N) :
    segLagPhiDeriv V vL vR x xdot φ phidot b a =
      let j₀ : Fin (N + 1) := ⟨b.1 + 1, by omega⟩
      let c : ℝ := (if a.succ = j₀ then (1 : ℝ) else 0) -
        (if a.castSucc = j₀ then (1 : ℝ) else 0)
      let w := segWidth x a
      let j := segJump vL vR φ a
      let k := j / w
      let k' := c / w
      let fA := jointPhiDot N phidot a.succ - k * xdot a.succ
      let fB := jointPhiDot N phidot a.castSucc - k * xdot a.castSucc
      let fA' := -(k' * xdot a.succ)
      let fB' := -(k' * xdot a.castSucc)
      let φ0 := jointPhi N vL vR φ a.castSucc
      let φ1 := jointPhi N vL vR φ a.succ
      (w / 6) * (2 * fA * fA' + (fA' * fB + fA * fB') + 2 * fB * fB') -
        k * k' * w -
        w * (if a.castSucc = j₀ then ∫ s in (0 : ℝ)..1, (1 - s) * deriv V (φ0 + s * (φ1 - φ0))
          else if a.succ = j₀ then ∫ s in (0 : ℝ)..1, s * deriv V (φ0 + s * (φ1 - φ0))
          else 0) := rfl

/-- Explicit segment sum representation of `mechJointForcePhi` (`∂L_M / ∂φ_b`) for `C¹` `V`. -/
theorem mechJointForcePhi_eq_sum {N : ℕ} {V Vcal : ℝ → ℝ} (hV_c1 : ContDiff ℝ 1 V)
    (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, segWidth x a ≠ 0)
    (xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mechJointForcePhi V Vcal vL vR x xdot φ phidot b =
      ∑ a : Fin N, segLagPhiDeriv V vL vR x xdot φ phidot b a := by
  rw [mechJointForcePhi_def]
  let j₀ : Fin (N + 1) := ⟨b.1 + 1, by omega⟩
  have hj_upd : ∀ (j : Fin (N + 1)) (u : ℝ),
      jointPhi N vL vR (Function.update φ b u) j =
        if j = j₀ then u else jointPhi N vL vR φ j := fun j u ↦ by
    by_cases hj : j = j₀
    · subst hj
      have h0' : j₀.1 ≠ 0 := by dsimp [j₀]; omega
      have hN' : j₀.1 < N := by have hb : b.1 < N - 1 := b.isLt; dsimp [j₀]; omega
      have hsub :
          (⟨j₀.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0') hN'⟩ : Fin (N - 1)) = b :=
        Fin.ext (by dsimp [j₀])
      rw [jointPhi_def]
      simp [h0', hN', hsub]
    · rw [jointPhi_def, jointPhi_def]
      simp only [hj, ite_false]
      split_ifs with h0 hN
      · rfl
      · have hne : (⟨j.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) hN⟩ :
            Fin (N - 1)) ≠ b := fun h ↦ hj (by
          have hv : j.1 - 1 = b.1 := congrArg Fin.val h
          ext
          change j.1 = b.1 + 1
          omega)
        exact Function.update_of_ne hne u φ
      · rfl
  have hfun : (fun u : ℝ ↦ mechLagrangian V Vcal vL vR x xdot (Function.update φ b u) phidot) =
      fun u : ℝ ↦ ∑ a : Fin N,
        (segKineticTerm (segWidth x a) (segSlope vL vR x (Function.update φ b u) a)
          (xdot a.succ) (xdot a.castSucc)
          (jointPhiDot N phidot a.succ) (jointPhiDot N phidot a.castSucc) -
        (1 / 2 : ℝ) * (segSlope vL vR x (Function.update φ b u) a) ^ 2 * segWidth x a -
        segWidth x a * potentialSlopeAvg V Vcal
          (jointPhi N vL vR (Function.update φ b u) a.castSucc)
          (jointPhi N vL vR (Function.update φ b u) a.succ)) := by
    ext u
    rw [mechLagrangian_eq_segKineticTerm, mechGradientEnergy_def, mechPotentialEnergy_def,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hfun]
  have hterm : ∀ a : Fin N,
      HasDerivAt (fun u : ℝ ↦
        segKineticTerm (segWidth x a) (segSlope vL vR x (Function.update φ b u) a)
          (xdot a.succ) (xdot a.castSucc)
          (jointPhiDot N phidot a.succ) (jointPhiDot N phidot a.castSucc) -
        (1 / 2 : ℝ) * (segSlope vL vR x (Function.update φ b u) a) ^ 2 * segWidth x a -
        segWidth x a * potentialSlopeAvg V Vcal
          (jointPhi N vL vR (Function.update φ b u) a.castSucc)
          (jointPhi N vL vR (Function.update φ b u) a.succ))
        (segLagPhiDeriv V vL vR x xdot φ phidot b a) (φ b) := fun a ↦ by
    let c : ℝ := (if a.succ = j₀ then (1 : ℝ) else 0) - (if a.castSucc = j₀ then (1 : ℝ) else 0)
    have hjb : jointPhi N vL vR φ j₀ = φ b := jointPhi_interior vL vR φ b
    have hj_deriv : HasDerivAt (fun u : ℝ ↦ segJump vL vR (Function.update φ b u) a) c (φ b) := by
      have hsub : (fun u : ℝ ↦ segJump vL vR (Function.update φ b u) a) = fun u : ℝ ↦
          (if a.succ = j₀ then u else jointPhi N vL vR φ a.succ) -
            (if a.castSucc = j₀ then u else jointPhi N vL vR φ a.castSucc) := by
        ext u
        simp only [segJump_apply, hj_upd]
      rw [hsub]
      have hA : HasDerivAt (fun u : ℝ ↦ if a.succ = j₀ then u else jointPhi N vL vR φ a.succ)
          (if a.succ = j₀ then (1 : ℝ) else 0) (φ b) := by
        by_cases h1 : a.succ = j₀ <;> simp only [h1, ↓reduceIte]
        · exact hasDerivAt_id' (φ b)
        · exact hasDerivAt_const (φ b) _
      have hB : HasDerivAt
          (fun u : ℝ ↦ if a.castSucc = j₀ then u else jointPhi N vL vR φ a.castSucc)
          (if a.castSucc = j₀ then (1 : ℝ) else 0) (φ b) := by
        by_cases h2 : a.castSucc = j₀ <;> simp only [h2, ↓reduceIte]
        · exact hasDerivAt_id' (φ b)
        · exact hasDerivAt_const (φ b) _
      exact hA.sub hB
    have hk_deriv : HasDerivAt (fun u : ℝ ↦ segSlope vL vR x (Function.update φ b u) a)
        (c / segWidth x a) (φ b) := by
      simp_rw [segSlope_apply]
      exact hj_deriv.div_const (segWidth x a)
    have hfA : HasDerivAt
        (fun u : ℝ ↦ jointPhiDot N phidot a.succ -
          segSlope vL vR x (Function.update φ b u) a * xdot a.succ)
        (-((c / segWidth x a) * xdot a.succ)) (φ b) :=
      ((hasDerivAt_const (φ b) _).sub (hk_deriv.mul_const _)).congr_deriv (by ring)
    have hfB : HasDerivAt
        (fun u : ℝ ↦ jointPhiDot N phidot a.castSucc -
          segSlope vL vR x (Function.update φ b u) a * xdot a.castSucc)
        (-((c / segWidth x a) * xdot a.castSucc)) (φ b) :=
      ((hasDerivAt_const (φ b) _).sub (hk_deriv.mul_const _)).congr_deriv (by ring)
    have hkin_eq : (fun u : ℝ ↦
        segKineticTerm (segWidth x a) (segSlope vL vR x (Function.update φ b u) a)
          (xdot a.succ) (xdot a.castSucc)
          (jointPhiDot N phidot a.succ) (jointPhiDot N phidot a.castSucc)) =
        fun u : ℝ ↦ (segWidth x a / 6) *
          ((jointPhiDot N phidot a.succ -
              segSlope vL vR x (Function.update φ b u) a * xdot a.succ) ^ 2 +
            (jointPhiDot N phidot a.succ -
              segSlope vL vR x (Function.update φ b u) a * xdot a.succ) *
              (jointPhiDot N phidot a.castSucc -
                segSlope vL vR x (Function.update φ b u) a * xdot a.castSucc) +
            (jointPhiDot N phidot a.castSucc -
              segSlope vL vR x (Function.update φ b u) a * xdot a.castSucc) ^ 2) :=
      funext fun u ↦ segKineticTerm_def _ _ _ _ _ _
    have hkin0 := (((hfA.pow 2).add (hfA.mul hfB)).add (hfB.pow 2)).const_mul (segWidth x a / 6)
    dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply] at hkin0
    rw [← hkin_eq] at hkin0
    have hkin := hkin0
    have hgrad : HasDerivAt (fun u : ℝ ↦
        (1 / 2 : ℝ) * (segSlope vL vR x (Function.update φ b u) a) ^ 2 * segWidth x a) _ (φ b) :=
      ((hk_deriv.pow 2).const_mul (1 / 2 : ℝ)).mul_const (segWidth x a)
    have hpot : HasDerivAt (fun u : ℝ ↦
        segWidth x a * potentialSlopeAvg V Vcal
          (jointPhi N vL vR (Function.update φ b u) a.castSucc)
          (jointPhi N vL vR (Function.update φ b u) a.succ))
        (segWidth x a *
          (if a.castSucc = j₀ then ∫ s in (0 : ℝ)..1,
            (1 - s) * deriv V (jointPhi N vL vR φ a.castSucc +
              s * (jointPhi N vL vR φ a.succ - jointPhi N vL vR φ a.castSucc))
          else if a.succ = j₀ then ∫ s in (0 : ℝ)..1,
            s * deriv V (jointPhi N vL vR φ a.castSucc +
              s * (jointPhi N vL vR φ a.succ - jointPhi N vL vR φ a.castSucc))
          else 0)) (φ b) := by
      by_cases hL : a.castSucc = j₀
      · have hR : a.succ ≠ j₀ := fun h ↦ a.castSucc_lt_succ.ne (hL.trans h.symm)
        simp only [hj_upd, hL, ↓reduceIte, hR]
        have hd := hasDerivAt_potentialSlopeAvg_left hV_c1 hVcal
          (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)
        have hφ_eq : jointPhi N vL vR φ a.castSucc = φ b := by rw [hL, hjb]
        rw [hφ_eq] at hd
        simpa [hL, hjb] using hd.const_mul (segWidth x a)
      · by_cases hR : a.succ = j₀
        · simp only [hj_upd, hL, ↓reduceIte, hR]
          have hd := hasDerivAt_potentialSlopeAvg_right hV_c1 hVcal
            (jointPhi N vL vR φ a.castSucc) (jointPhi N vL vR φ a.succ)
          have hφ_eq : jointPhi N vL vR φ a.succ = φ b := by rw [hR, hjb]
          rw [hφ_eq] at hd
          simpa [hL, hR, hjb] using hd.const_mul (segWidth x a)
        · simp only [hj_upd, hL, hR, ↓reduceIte]
          simpa [hL, hR] using (hasDerivAt_const (φ b) _).const_mul (segWidth x a)
    refine ((hkin.sub hgrad).sub hpot).congr_deriv ?_
    have hself : Function.update φ b (φ b) = φ := Function.update_eq_self b φ
    have hhw := hx a
    rw [hself]
    dsimp [segLagPhiDeriv, c, j₀]
    simp only [pow_one]
    ring
  exact (hasDerivAt_finset_sum_fun Finset.univ _ _ (φ b) fun a _ ↦ hterm a).deriv

end CoordinateForces

/-! ### 2. Time-Translation Symmetry & Energy Conservation -/

section TimeTranslation

private lemma hasDerivAt_mechLagrangian_time {N : ℕ} {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (vL vR : ℝ)
    {x : ℝ → Fin (N + 1) → ℝ} {φ : ℝ → Fin (N - 1) → ℝ}
    (hx_ne : ∀ (t : ℝ) (a : Fin N), segWidth (x t) a ≠ 0)
    (hx_diff : ∀ i t, DifferentiableAt ℝ (fun τ ↦ x τ i) t)
    (hφ_diff : ∀ b t, DifferentiableAt ℝ (fun τ ↦ φ τ b) t)
    (hxdot_diff : ∀ i t, DifferentiableAt ℝ (fun τ ↦ deriv (fun σ ↦ x σ i) τ) t)
    (hφdot_diff : ∀ b t, DifferentiableAt ℝ (fun τ ↦ deriv (fun σ ↦ φ σ b) τ) t)
    (t₀ : ℝ) :
    let xdot := fun t j ↦ deriv (fun σ ↦ x σ j) t
    let phidot := fun t b ↦ deriv (fun σ ↦ φ σ b) t
    let xddot := fun j ↦ deriv (fun σ ↦ xdot σ j) t₀
    let phiddot := fun b ↦ deriv (fun σ ↦ phidot σ b) t₀
    HasDerivAt
      (fun t ↦ mechLagrangian V Vcal vL vR (x t) (xdot t) (φ t) (phidot t))
      ((∑ i : Fin (N + 1),
          mechJointForceX V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) i * xdot t₀ i) +
        (∑ i : Fin (N + 1),
          mechJointMomentumX V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) i * xddot i) +
        (∑ b : Fin (N - 1),
          mechJointForcePhi V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) b * phidot t₀ b) +
        (∑ b : Fin (N - 1),
          mechJointMomentumPhi V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) b * phiddot b))
      t₀ := by
  intro xdot phidot xddot phiddot
  let K : ℕ := (N + 1) + (N + 1) + (N - 1) + (N - 1)
  let px : (Fin K → ℝ) → Fin (N + 1) → ℝ := fun v i ↦ v ⟨i.1, by omega⟩
  let pxd : (Fin K → ℝ) → Fin (N + 1) → ℝ := fun v i ↦ v ⟨(N + 1) + i.1, by omega⟩
  let pp : (Fin K → ℝ) → Fin (N - 1) → ℝ := fun v b ↦ v ⟨2 * (N + 1) + b.1, by omega⟩
  let ppd : (Fin K → ℝ) → Fin (N - 1) → ℝ := fun v b ↦
    v ⟨2 * (N + 1) + (N - 1) + b.1, by omega⟩
  let U : Set (Fin K → ℝ) := ⋂ a : Fin N, {v : Fin K → ℝ | segWidth (px v) a ≠ 0}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun a ↦
    isOpen_compl_singleton.preimage
      ((continuous_apply (⟨a.succ.1, by omega⟩ : Fin K)).sub
        (continuous_apply (⟨a.castSucc.1, by omega⟩ : Fin K)))
  let F : (Fin K → ℝ) → ℝ := fun v ↦ mechLagrangian V Vcal vL vR (px v) (pxd v) (pp v) (ppd v)
  let dF : (Fin K → ℝ) → Fin K → ℝ := fun v m ↦
    if h1 : m.1 < N + 1 then
      mechJointForceX V Vcal vL vR (px v) (pxd v) (pp v) (ppd v) ⟨m.1, h1⟩
    else if h2 : m.1 < 2 * (N + 1) then
      mechJointMomentumX V Vcal vL vR (px v) (pxd v) (pp v) (ppd v) ⟨m.1 - (N + 1), by omega⟩
    else if h3 : m.1 < 2 * (N + 1) + (N - 1) then
      mechJointForcePhi V Vcal vL vR (px v) (pxd v) (pp v) (ppd v) ⟨m.1 - 2 * (N + 1), by omega⟩
    else
      mechJointMomentumPhi V Vcal vL vR (px v) (pxd v) (pp v) (ppd v)
        ⟨m.1 - (2 * (N + 1) + (N - 1)), by omega⟩
  have hpx_cont : ∀ i : Fin (N + 1), Continuous (fun v : Fin K → ℝ ↦ px v i) := fun i ↦
    continuous_apply _
  have hpxd_cont : ∀ i : Fin (N + 1), Continuous (fun v : Fin K → ℝ ↦ pxd v i) := fun i ↦
    continuous_apply _
  have hpp_cont : ∀ b : Fin (N - 1), Continuous (fun v : Fin K → ℝ ↦ pp v b) := fun b ↦
    continuous_apply _
  have hppd_cont : ∀ b : Fin (N - 1), Continuous (fun v : Fin K → ℝ ↦ ppd v b) := fun b ↦
    continuous_apply _
  have hjointPhi_cont : ∀ i : Fin (N + 1),
      Continuous (fun v : Fin K → ℝ ↦ jointPhi N vL vR (pp v) i) := fun i ↦ by
    simp only [jointPhi_def]
    split_ifs
    · exact continuous_const
    · exact hpp_cont _
    · exact continuous_const
  have hjointPhiDot_cont : ∀ i : Fin (N + 1),
      Continuous (fun v : Fin K → ℝ ↦ jointPhiDot N (ppd v) i) := fun i ↦ by
    simp only [jointPhiDot_def, jointPhi_def]
    split_ifs
    · exact continuous_const
    · exact hppd_cont _
    · exact continuous_const
  have hw_cont : ∀ a : Fin N, Continuous (fun v : Fin K → ℝ ↦ segWidth (px v) a) := fun a ↦ by
    simp only [segWidth_apply]
    exact (hpx_cont a.succ).sub (hpx_cont a.castSucc)
  have hj_cont : ∀ a : Fin N, Continuous (fun v : Fin K → ℝ ↦ segJump vL vR (pp v) a) :=
    fun a ↦ by
      simp only [segJump_apply]
      exact (hjointPhi_cont a.succ).sub (hjointPhi_cont a.castSucc)
  have hk_cont : ∀ a : Fin N,
      ContinuousOn (fun v : Fin K → ℝ ↦ segSlope vL vR (px v) (pp v) a) U := fun a ↦ by
    simp only [segSlope_apply]
    exact (hj_cont a).continuousOn.div (hw_cont a).continuousOn fun v hv ↦ by
      have hv' : segWidth (px v) a ≠ 0 := by
        simpa [U] using (Set.mem_iInter.mp hv a)
      exact hv'
  have hfA_cont : ∀ a : Fin N, ContinuousOn (fun v : Fin K → ℝ ↦
      segVelTraceA vL vR (px v) (pxd v) (pp v) (ppd v) a) U := fun a ↦ by
    simp only [segVelTraceA_apply]
    exact (hjointPhiDot_cont a.succ).continuousOn.sub
      ((hk_cont a).mul (hpxd_cont a.succ).continuousOn)
  have hfB_cont : ∀ a : Fin N, ContinuousOn (fun v : Fin K → ℝ ↦
      segVelTraceB vL vR (px v) (pxd v) (pp v) (ppd v) a) U := fun a ↦ by
    simp only [segVelTraceB_apply]
    exact (hjointPhiDot_cont a.castSucc).continuousOn.sub
      ((hk_cont a).mul (hpxd_cont a.castSucc).continuousOn)
  have hsum_cont : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin K → ℝ) → ℝ),
      (∀ i ∈ s, ContinuousOn (f i) U) → ContinuousOn (fun v ↦ ∑ i ∈ s, f i v) U := by
    classical
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hFX_cont : ∀ i : Fin (N + 1), ContinuousOn
      (fun v : Fin K → ℝ ↦ mechJointForceX V Vcal vL vR (px v) (pxd v) (pp v) (ppd v) i) U :=
    fun i ↦ by
      have heq : Set.EqOn
          (fun v : Fin K → ℝ ↦ mechJointForceX V Vcal vL vR (px v) (pxd v) (pp v) (ppd v) i)
          (fun v : Fin K → ℝ ↦ ∑ a : Fin N,
            ((if a.succ = i then (1 : ℝ) else 0) - (if a.castSucc = i then (1 : ℝ) else 0)) *
              segLagDerivW V Vcal (pxd v a.succ) (pxd v a.castSucc)
                (jointPhiDot N (ppd v) a.succ) (jointPhiDot N (ppd v) a.castSucc)
                (jointPhi N vL vR (pp v) a.castSucc) (jointPhi N vL vR (pp v) a.succ)
                (segWidth (px v) a)) U := fun v hv ↦ by
        exact mechJointForceX_eq_derivW V Vcal vL vR
          (fun a ↦ by simpa [U] using Set.mem_iInter.mp hv a) _ _ _ i
      refine ContinuousOn.congr ?_ heq
      refine hsum_cont Finset.univ _ fun a _ ↦ ?_
      refine continuousOn_const.mul ?_
      have hne : ∀ v ∈ U, segWidth (px v) a ≠ 0 := fun v hv ↦ by
        simpa [U] using Set.mem_iInter.mp hv a
      have hpot_cont : Continuous (fun v : Fin K → ℝ ↦
          potentialSlopeAvg V Vcal (jointPhi N vL vR (pp v) a.castSucc)
            (jointPhi N vL vR (pp v) a.succ)) :=
        (continuous_potentialSlopeAvg V Vcal hV_c1.continuous hVcal).comp
          ((hjointPhi_cont a.castSucc).prodMk (hjointPhi_cont a.succ))
      dsimp only [segLagDerivW]
      have hk' : ContinuousOn (fun v : Fin K → ℝ ↦
          -((jointPhi N vL vR (pp v) a.succ - jointPhi N vL vR (pp v) a.castSucc) /
            segWidth (px v) a ^ 2)) U :=
        ((((hjointPhi_cont a.succ).sub (hjointPhi_cont a.castSucc)).continuousOn).div
          ((hw_cont a).pow 2).continuousOn (fun v hv ↦ pow_ne_zero 2 (hne v hv))).neg
      have hkj : ContinuousOn (fun v : Fin K → ℝ ↦
          (jointPhi N vL vR (pp v) a.succ - jointPhi N vL vR (pp v) a.castSucc) /
            segWidth (px v) a) U :=
        ((hjointPhi_cont a.succ).sub (hjointPhi_cont a.castSucc)).continuousOn.div
          (hw_cont a).continuousOn hne
      have hfa : ContinuousOn (fun v : Fin K → ℝ ↦
          jointPhiDot N (ppd v) a.succ -
            ((jointPhi N vL vR (pp v) a.succ - jointPhi N vL vR (pp v) a.castSucc) /
              segWidth (px v) a) * pxd v a.succ) U :=
        (hjointPhiDot_cont a.succ).continuousOn.sub (hkj.mul (hpxd_cont a.succ).continuousOn)
      have hfb : ContinuousOn (fun v : Fin K → ℝ ↦
          jointPhiDot N (ppd v) a.castSucc -
            ((jointPhi N vL vR (pp v) a.succ - jointPhi N vL vR (pp v) a.castSucc) /
              segWidth (px v) a) * pxd v a.castSucc) U :=
        (hjointPhiDot_cont a.castSucc).continuousOn.sub
          (hkj.mul (hpxd_cont a.castSucc).continuousOn)
      have hfa' : ContinuousOn (fun v : Fin K → ℝ ↦
          -(-((jointPhi N vL vR (pp v) a.succ - jointPhi N vL vR (pp v) a.castSucc) /
            segWidth (px v) a ^ 2) * pxd v a.succ)) U :=
        (hk'.mul (hpxd_cont a.succ).continuousOn).neg
      have hfb' : ContinuousOn (fun v : Fin K → ℝ ↦
          -(-((jointPhi N vL vR (pp v) a.succ - jointPhi N vL vR (pp v) a.castSucc) /
            segWidth (px v) a ^ 2) * pxd v a.castSucc)) U :=
        (hk'.mul (hpxd_cont a.castSucc).continuousOn).neg
      exact ((((continuousOn_const.mul (((hfa.pow 2).add (hfa.mul hfb)).add (hfb.pow 2))).add
        (((hw_cont a).continuousOn.div_const 6).mul
          ((((continuousOn_const.mul hfa).mul hfa').add
            ((hfa'.mul hfb).add (hfa.mul hfb'))).add
            ((continuousOn_const.mul hfb).mul hfb')))).sub
        (((hkj.mul hk').mul (hw_cont a).continuousOn).add
          (continuousOn_const.mul (hkj.pow 2)))).sub hpot_cont.continuousOn)
  have hPX_cont : ∀ i : Fin (N + 1), ContinuousOn
      (fun v : Fin K → ℝ ↦ mechJointMomentumX V Vcal vL vR (px v) (pxd v) (pp v) (ppd v) i) U :=
    fun i ↦ by
      simp_rw [mechJointMomentumX_eq_sum]
      refine hsum_cont Finset.univ _ fun a _ ↦ ?_
      exact (((((hw_cont a).continuousOn.div_const 6).neg).mul (hk_cont a)).mul
        ((continuousOn_const.mul ((continuousOn_const.mul (hfA_cont a)).add (hfB_cont a))).add
          (continuousOn_const.mul ((hfA_cont a).add (continuousOn_const.mul (hfB_cont a))))))
  have hFPhi_cont : ∀ b : Fin (N - 1), ContinuousOn
      (fun v : Fin K → ℝ ↦ mechJointForcePhi V Vcal vL vR (px v) (pxd v) (pp v) (ppd v) b) U :=
    fun b ↦ by
      have heq : Set.EqOn
          (fun v : Fin K → ℝ ↦ mechJointForcePhi V Vcal vL vR (px v) (pxd v) (pp v) (ppd v) b)
          (fun v : Fin K → ℝ ↦ ∑ a : Fin N,
            segLagPhiDeriv V vL vR (px v) (pxd v) (pp v) (ppd v) b a) U := fun v hv ↦ by
        exact mechJointForcePhi_eq_sum hV_c1 hVcal vL vR
          (fun a ↦ by simpa [U] using Set.mem_iInter.mp hv a) _ _ _ b
      refine ContinuousOn.congr ?_ heq
      refine hsum_cont Finset.univ _ fun a _ ↦ ?_
      have hne : ∀ v ∈ U, segWidth (px v) a ≠ 0 := fun v hv ↦ by
        simpa [U] using Set.mem_iInter.mp hv a
      dsimp only [segLagPhiDeriv]
      have hkj : ContinuousOn (fun v : Fin K → ℝ ↦
          segJump vL vR (pp v) a / segWidth (px v) a) U :=
        (hj_cont a).continuousOn.div (hw_cont a).continuousOn hne
      have hk' : ContinuousOn (fun v : Fin K → ℝ ↦
          ((if a.succ = (⟨b.1 + 1, by omega⟩ : Fin (N + 1)) then (1 : ℝ) else 0) -
            (if a.castSucc = (⟨b.1 + 1, by omega⟩ : Fin (N + 1)) then (1 : ℝ) else 0)) /
            segWidth (px v) a) U :=
        continuousOn_const.div (hw_cont a).continuousOn hne
      have hfa : ContinuousOn (fun v : Fin K → ℝ ↦
          jointPhiDot N (ppd v) a.succ -
            (segJump vL vR (pp v) a / segWidth (px v) a) * pxd v a.succ) U :=
        (hjointPhiDot_cont a.succ).continuousOn.sub (hkj.mul (hpxd_cont a.succ).continuousOn)
      have hfb : ContinuousOn (fun v : Fin K → ℝ ↦
          jointPhiDot N (ppd v) a.castSucc -
            (segJump vL vR (pp v) a / segWidth (px v) a) * pxd v a.castSucc) U :=
        (hjointPhiDot_cont a.castSucc).continuousOn.sub
          (hkj.mul (hpxd_cont a.castSucc).continuousOn)
      have hfa' : ContinuousOn (fun v : Fin K → ℝ ↦
          -((((if a.succ = (⟨b.1 + 1, by omega⟩ : Fin (N + 1)) then (1 : ℝ) else 0) -
            (if a.castSucc = (⟨b.1 + 1, by omega⟩ : Fin (N + 1)) then (1 : ℝ) else 0)) /
            segWidth (px v) a) * pxd v a.succ)) U :=
        (hk'.mul (hpxd_cont a.succ).continuousOn).neg
      have hfb' : ContinuousOn (fun v : Fin K → ℝ ↦
          -((((if a.succ = (⟨b.1 + 1, by omega⟩ : Fin (N + 1)) then (1 : ℝ) else 0) -
            (if a.castSucc = (⟨b.1 + 1, by omega⟩ : Fin (N + 1)) then (1 : ℝ) else 0)) /
            segWidth (px v) a) * pxd v a.castSucc)) U :=
        (hk'.mul (hpxd_cont a.castSucc).continuousOn).neg
      have hpot_deriv : ContinuousOn (fun v : Fin K → ℝ ↦
          if a.castSucc = (⟨b.1 + 1, by omega⟩ : Fin (N + 1)) then
            ∫ s in (0 : ℝ)..1, (1 - s) * deriv V (jointPhi N vL vR (pp v) a.castSucc +
              s * (jointPhi N vL vR (pp v) a.succ - jointPhi N vL vR (pp v) a.castSucc))
          else if a.succ = (⟨b.1 + 1, by omega⟩ : Fin (N + 1)) then
            ∫ s in (0 : ℝ)..1, s * deriv V (jointPhi N vL vR (pp v) a.castSucc +
              s * (jointPhi N vL vR (pp v) a.succ - jointPhi N vL vR (pp v) a.castSucc))
          else 0) U := by
        split_ifs
        · exact ((continuous_potentialSlopeAvg_deriv_left hV_c1).comp
            ((hjointPhi_cont a.castSucc).prodMk (hjointPhi_cont a.succ))).continuousOn
        · exact ((continuous_potentialSlopeAvg_deriv_right hV_c1).comp
            ((hjointPhi_cont a.castSucc).prodMk (hjointPhi_cont a.succ))).continuousOn
        · exact continuousOn_const
      exact (((((hw_cont a).continuousOn.div_const 6).mul
        ((((continuousOn_const.mul hfa).mul hfa').add ((hfa'.mul hfb).add (hfa.mul hfb'))).add
          ((continuousOn_const.mul hfb).mul hfb'))).sub
        ((hkj.mul hk').mul (hw_cont a).continuousOn)).sub
        ((hw_cont a).continuousOn.mul hpot_deriv))
  have hPPhi_cont : ∀ b : Fin (N - 1), ContinuousOn
      (fun v : Fin K → ℝ ↦ mechJointMomentumPhi V Vcal vL vR (px v) (pxd v) (pp v) (ppd v) b) U :=
    fun b ↦ by
      simp_rw [mechJointMomentumPhi_eq_sum]
      refine hsum_cont Finset.univ _ fun a _ ↦ ?_
      exact (((hw_cont a).continuousOn.div_const 6).mul
        ((continuousOn_const.mul ((continuousOn_const.mul (hfA_cont a)).add (hfB_cont a))).add
          (continuousOn_const.mul ((hfA_cont a).add (continuousOn_const.mul (hfB_cont a))))))
  have hdF_cont : ∀ m : Fin K, ContinuousOn (fun v : Fin K → ℝ ↦ dF v m) U := fun m ↦ by
    dsimp only [dF]
    split_ifs
    · exact hFX_cont _
    · exact hPX_cont _
    · exact hFPhi_cont _
    · exact hPPhi_cont _
  have hdF_part : ∀ v ∈ U, ∀ m : Fin K,
      HasDerivAt (fun u : ℝ ↦ F (Function.update v m u)) (dF v m) (v m) := by
    intro v hv m
    have hm_lt : m.1 < K := m.isLt
    have hx_ne_v : ∀ a : Fin N, segWidth (px v) a ≠ 0 := fun a ↦ by
      simpa [U] using Set.mem_iInter.mp hv a
    dsimp only [dF]
    split_ifs with h1 h2 h3
    · let i₀ : Fin (N + 1) := ⟨m.1, h1⟩
      have hm_eq : m = ⟨i₀.1, by omega⟩ := Fin.ext rfl
      have hupd : (fun u : ℝ ↦ F (Function.update v m u)) = fun u : ℝ ↦
          mechLagrangian V Vcal vL vR (Function.update (px v) i₀ u) (pxd v) (pp v) (ppd v) := by
        ext u
        dsimp only [F]
        congr 1
        · ext i
          by_cases hi : i = i₀
          · subst hi; simp [px, hm_eq]
          · have hne : (⟨i.1, by omega⟩ : Fin K) ≠ m := fun h ↦
              hi (Fin.ext (by simpa [i₀] using congrArg Fin.val h))
            simp [px, Function.update_of_ne hne, hi]
        · ext i
          have hi : i.1 < N + 1 := i.isLt
          have hne : (⟨(N + 1) + i.1, by omega⟩ : Fin K) ≠ m := fun h ↦ by
            have hv0 := congrArg Fin.val h; dsimp at hv0; omega
          simp [pxd, Function.update_of_ne hne]
        · ext b
          have hb : b.1 < N - 1 := b.isLt
          have hne : (⟨2 * (N + 1) + b.1, by omega⟩ : Fin K) ≠ m := fun h ↦ by
            have hv0 := congrArg Fin.val h; dsimp at hv0; omega
          simp [pp, Function.update_of_ne hne]
        · ext b
          have hb : b.1 < N - 1 := b.isLt
          have hne : (⟨2 * (N + 1) + (N - 1) + b.1, by omega⟩ : Fin K) ≠ m := fun h ↦ by
            have hv0 := congrArg Fin.val h; dsimp at hv0; omega
          simp [ppd, Function.update_of_ne hne]
      rw [hupd]
      have hdiff : DifferentiableAt ℝ (fun u : ℝ ↦
          mechLagrangian V Vcal vL vR (Function.update (px v) i₀ u) (pxd v) (pp v) (ppd v))
          (px v i₀) := by
        have hlag_sum : (fun u : ℝ ↦
            mechLagrangian V Vcal vL vR (Function.update (px v) i₀ u) (pxd v) (pp v) (ppd v)) =
            fun u : ℝ ↦ ∑ a : Fin N, segLagW V Vcal (pxd v a.succ) (pxd v a.castSucc)
              (jointPhiDot N (ppd v) a.succ) (jointPhiDot N (ppd v) a.castSucc)
              (jointPhi N vL vR (pp v) a.castSucc) (jointPhi N vL vR (pp v) a.succ)
              (Function.update (px v) i₀ u a.succ - Function.update (px v) i₀ u a.castSucc) := by
          ext u
          rw [mechLagrangian_eq_segKineticTerm, mechGradientEnergy_def, mechPotentialEnergy_def,
            Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [segLagW, segKineticTerm_def, segSlope_def, segJump_def, segWidth_def]
          ring
        rw [hlag_sum]
        refine DifferentiableAt.fun_sum fun a _ ↦ ?_
        have hw_diff : DifferentiableAt ℝ
            (fun u : ℝ ↦ Function.update (px v) i₀ u a.succ -
              Function.update (px v) i₀ u a.castSucc) (px v i₀) := by
          have hd1 : DifferentiableAt ℝ (fun u : ℝ ↦ Function.update (px v) i₀ u a.succ)
              (px v i₀) := by by_cases h1' : a.succ = i₀ <;> simp [h1']
          have hd2 : DifferentiableAt ℝ (fun u : ℝ ↦ Function.update (px v) i₀ u a.castSucc)
              (px v i₀) := by by_cases h2' : a.castSucc = i₀ <;> simp [h2']
          exact hd1.sub hd2
        have hseg' := hasDerivAt_segLagW V Vcal (pxd v a.succ) (pxd v a.castSucc)
          (jointPhiDot N (ppd v) a.succ) (jointPhiDot N (ppd v) a.castSucc)
          (jointPhi N vL vR (pp v) a.castSucc) (jointPhi N vL vR (pp v) a.succ)
          (segWidth (px v) a) (hx_ne_v a)
        have hseg_diff := hseg'.differentiableAt
        rw [segWidth_def, ← Function.update_eq_self i₀ (px v)] at hseg_diff
        exact hseg_diff.comp (px v i₀) hw_diff
      have hvm_eq : v m = px v i₀ := by dsimp [px, i₀]
      rw [hvm_eq, mechJointForceX_def]
      exact hdiff.hasDerivAt
    · let i₀ : Fin (N + 1) := ⟨m.1 - (N + 1), by omega⟩
      have hm_eq : m = ⟨(N + 1) + i₀.1, by omega⟩ := Fin.ext (by dsimp [i₀]; omega)
      have hupd : (fun u : ℝ ↦ F (Function.update v m u)) = fun u : ℝ ↦
          mechLagrangian V Vcal vL vR (px v) (Function.update (pxd v) i₀ u) (pp v) (ppd v) := by
        ext u
        dsimp only [F]
        congr 1
        · ext i
          have hi : i.1 < N + 1 := i.isLt
          have hne : (⟨i.1, by omega⟩ : Fin K) ≠ m := fun h ↦ by
            have hv0 := congrArg Fin.val h; dsimp at hv0; omega
          simp [px, Function.update_of_ne hne]
        · ext i
          have hi_lt : i.1 < N + 1 := i.isLt
          by_cases hi : i = i₀
          · subst hi; simp [pxd, hm_eq]
          · have hne : (⟨(N + 1) + i.1, by omega⟩ : Fin K) ≠ m := fun h ↦
              hi (Fin.ext (by have hv0 := congrArg Fin.val h; dsimp [i₀] at hv0 ⊢; omega))
            simp [pxd, Function.update_of_ne hne, hi]
        · ext b
          have hb : b.1 < N - 1 := b.isLt
          have hne : (⟨2 * (N + 1) + b.1, by omega⟩ : Fin K) ≠ m := fun h ↦ by
            have hv0 := congrArg Fin.val h; dsimp at hv0; omega
          simp [pp, Function.update_of_ne hne]
        · ext b
          have hb : b.1 < N - 1 := b.isLt
          have hne : (⟨2 * (N + 1) + (N - 1) + b.1, by omega⟩ : Fin K) ≠ m := fun h ↦ by
            have hv0 := congrArg Fin.val h; dsimp at hv0; omega
          simp [ppd, Function.update_of_ne hne]
      rw [hupd]
      have hdiff : DifferentiableAt ℝ (fun u : ℝ ↦
          mechLagrangian V Vcal vL vR (px v) (Function.update (pxd v) i₀ u) (pp v) (ppd v))
          (pxd v i₀) := by
        have hfun : (fun u : ℝ ↦
            mechLagrangian V Vcal vL vR (px v) (Function.update (pxd v) i₀ u) (pp v) (ppd v)) =
            fun u : ℝ ↦ (∑ a : Fin N, segKineticTerm (segWidth (px v) a)
              (segSlope vL vR (px v) (pp v) a)
              (Function.update (pxd v) i₀ u a.succ) (Function.update (pxd v) i₀ u a.castSucc)
              (jointPhiDot N (ppd v) a.succ) (jointPhiDot N (ppd v) a.castSucc)) -
              mechGradientEnergy vL vR (px v) (pp v) -
              mechPotentialEnergy V Vcal vL vR (px v) (pp v) := by
          ext u
          exact mechLagrangian_eq_segKineticTerm V Vcal vL vR (px v)
            (Function.update (pxd v) i₀ u) (pp v) (ppd v)
        rw [hfun]
        refine ((DifferentiableAt.fun_sum fun a _ ↦ ?_).sub_const _).sub_const _
        have hdA : DifferentiableAt ℝ (fun u : ℝ ↦
            jointPhiDot N (ppd v) a.succ -
              segSlope vL vR (px v) (pp v) a * Function.update (pxd v) i₀ u a.succ)
            (pxd v i₀) := by
          by_cases hA : a.succ = i₀
          · simp only [hA, Function.update_self]; fun_prop
          · simp only [ne_eq, hA, not_false_eq_true, Function.update_of_ne]; fun_prop
        have hdB : DifferentiableAt ℝ (fun u : ℝ ↦
            jointPhiDot N (ppd v) a.castSucc -
              segSlope vL vR (px v) (pp v) a * Function.update (pxd v) i₀ u a.castSucc)
            (pxd v i₀) := by
          by_cases hB : a.castSucc = i₀
          · simp only [hB, Function.update_self]; fun_prop
          · simp only [ne_eq, hB, not_false_eq_true, Function.update_of_ne]; fun_prop
        simp_rw [segKineticTerm_def]
        exact (differentiableAt_const _).mul (((hdA.pow 2).add (hdA.mul hdB)).add (hdB.pow 2))
      have hvm_eq : v m = pxd v i₀ := by dsimp [pxd]; congr 1
      rw [hvm_eq, mechJointMomentumX_def]
      exact hdiff.hasDerivAt
    · let b₀ : Fin (N - 1) := ⟨m.1 - 2 * (N + 1), by omega⟩
      have hm_eq : m = ⟨2 * (N + 1) + b₀.1, by omega⟩ := Fin.ext (by dsimp [b₀]; omega)
      have hupd : (fun u : ℝ ↦ F (Function.update v m u)) = fun u : ℝ ↦
          mechLagrangian V Vcal vL vR (px v) (pxd v) (Function.update (pp v) b₀ u) (ppd v) := by
        ext u
        dsimp only [F]
        congr 1
        · ext i
          have hi : i.1 < N + 1 := i.isLt
          have hne : (⟨i.1, by omega⟩ : Fin K) ≠ m := fun h ↦ by
            have hv0 := congrArg Fin.val h; dsimp at hv0; omega
          simp [px, Function.update_of_ne hne]
        · ext i
          have hi : i.1 < N + 1 := i.isLt
          have hne : (⟨(N + 1) + i.1, by omega⟩ : Fin K) ≠ m := fun h ↦ by
            have hv0 := congrArg Fin.val h; dsimp at hv0; omega
          simp [pxd, Function.update_of_ne hne]
        · ext b
          have hb_lt : b.1 < N - 1 := b.isLt
          by_cases hb : b = b₀
          · subst hb; simp [pp, hm_eq]
          · have hne : (⟨2 * (N + 1) + b.1, by omega⟩ : Fin K) ≠ m := fun h ↦
              hb (Fin.ext (by have hv0 := congrArg Fin.val h; dsimp [b₀] at hv0 ⊢; omega))
            simp [pp, Function.update_of_ne hne, hb]
        · ext b
          have hb : b.1 < N - 1 := b.isLt
          have hne : (⟨2 * (N + 1) + (N - 1) + b.1, by omega⟩ : Fin K) ≠ m := fun h ↦ by
            have hv0 := congrArg Fin.val h; dsimp at hv0; omega
          simp [ppd, Function.update_of_ne hne]
      rw [hupd]
      have hdiff : DifferentiableAt ℝ (fun u : ℝ ↦
          mechLagrangian V Vcal vL vR (px v) (pxd v) (Function.update (pp v) b₀ u) (ppd v))
          (pp v b₀) := by
        have hfun : (fun u : ℝ ↦
            mechLagrangian V Vcal vL vR (px v) (pxd v) (Function.update (pp v) b₀ u) (ppd v)) =
            fun u : ℝ ↦ (∑ a : Fin N, segKineticTerm (segWidth (px v) a)
              (segSlope vL vR (px v) (Function.update (pp v) b₀ u) a)
              (pxd v a.succ) (pxd v a.castSucc)
              (jointPhiDot N (ppd v) a.succ) (jointPhiDot N (ppd v) a.castSucc)) -
              mechGradientEnergy vL vR (px v) (Function.update (pp v) b₀ u) -
              mechPotentialEnergy V Vcal vL vR (px v) (Function.update (pp v) b₀ u) := by
          ext u
          exact mechLagrangian_eq_segKineticTerm V Vcal vL vR (px v) (pxd v)
            (Function.update (pp v) b₀ u) (ppd v)
        rw [hfun]
        let j₀ : Fin (N + 1) := ⟨b₀.1 + 1, by omega⟩
        have hj_upd : ∀ (j : Fin (N + 1)) (u : ℝ),
            jointPhi N vL vR (Function.update (pp v) b₀ u) j =
              if j = j₀ then u else jointPhi N vL vR (pp v) j := fun j u ↦ by
          by_cases hj : j = j₀
          · subst hj
            have h0' : j₀.1 ≠ 0 := by dsimp [j₀]; omega
            have hN' : j₀.1 < N := by have hb : b₀.1 < N - 1 := b₀.isLt; dsimp [j₀]; omega
            have hsub :
                (⟨j₀.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0') hN'⟩ : Fin (N - 1)) =
                  b₀ :=
              Fin.ext (by dsimp [j₀])
            rw [jointPhi_def]
            simp [h0', hN', hsub]
          · rw [jointPhi_def, jointPhi_def]
            simp only [hj, ite_false]
            split_ifs with h0 hN
            · rfl
            · have hne : (⟨j.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) hN⟩ :
                  Fin (N - 1)) ≠ b₀ := fun h ↦ hj (by
                have hv : j.1 - 1 = b₀.1 := congrArg Fin.val h
                ext
                change j.1 = b₀.1 + 1
                omega)
              exact Function.update_of_ne hne u (pp v)
            · rfl
        have hk_diff : ∀ a : Fin N, DifferentiableAt ℝ
            (fun u : ℝ ↦ segSlope vL vR (px v) (Function.update (pp v) b₀ u) a) (pp v b₀) :=
          fun a ↦ by
            simp_rw [segSlope_apply, segJump_apply, hj_upd]
            have h1 : DifferentiableAt ℝ
                (fun u : ℝ ↦ if a.succ = j₀ then u else jointPhi N vL vR (pp v) a.succ)
                (pp v b₀) := by by_cases h : a.succ = j₀ <;> simp [h]
            have h2 : DifferentiableAt ℝ
                (fun u : ℝ ↦ if a.castSucc = j₀ then u else jointPhi N vL vR (pp v) a.castSucc)
                (pp v b₀) := by by_cases h : a.castSucc = j₀ <;> simp [h]
            exact (h1.sub h2).div_const _
        have hT : DifferentiableAt ℝ (fun u : ℝ ↦ ∑ a : Fin N,
            segKineticTerm (segWidth (px v) a)
              (segSlope vL vR (px v) (Function.update (pp v) b₀ u) a)
              (pxd v a.succ) (pxd v a.castSucc)
              (jointPhiDot N (ppd v) a.succ) (jointPhiDot N (ppd v) a.castSucc)) (pp v b₀) :=
          DifferentiableAt.fun_sum fun a _ ↦ by
            simp_rw [segKineticTerm_def]
            have hfA : DifferentiableAt ℝ (fun u : ℝ ↦
                jointPhiDot N (ppd v) a.succ -
                  segSlope vL vR (px v) (Function.update (pp v) b₀ u) a * pxd v a.succ)
                (pp v b₀) :=
              (differentiableAt_const _).sub ((hk_diff a).mul_const _)
            have hfB : DifferentiableAt ℝ (fun u : ℝ ↦
                jointPhiDot N (ppd v) a.castSucc -
                  segSlope vL vR (px v) (Function.update (pp v) b₀ u) a * pxd v a.castSucc)
                (pp v b₀) :=
              (differentiableAt_const _).sub ((hk_diff a).mul_const _)
            exact (differentiableAt_const _).mul (((hfA.pow 2).add (hfA.mul hfB)).add (hfB.pow 2))
        have hG : DifferentiableAt ℝ
            (fun u : ℝ ↦ mechGradientEnergy vL vR (px v) (Function.update (pp v) b₀ u))
            (pp v b₀) := by
          simp_rw [mechGradientEnergy_apply]
          exact (differentiableAt_const _).mul
            (DifferentiableAt.fun_sum fun a _ ↦ ((hk_diff a).pow 2).mul_const _)
        have hP : DifferentiableAt ℝ
            (fun u : ℝ ↦ mechPotentialEnergy V Vcal vL vR (px v) (Function.update (pp v) b₀ u))
            (pp v b₀) := by
          simp_rw [mechPotentialEnergy_apply]
          refine DifferentiableAt.fun_sum fun a _ ↦ (differentiableAt_const _).mul ?_
          have hjb : jointPhi N vL vR (pp v) j₀ = pp v b₀ := jointPhi_interior vL vR (pp v) b₀
          by_cases hL : a.castSucc = j₀
          · have hR : a.succ ≠ j₀ := fun h ↦ a.castSucc_lt_succ.ne (hL.trans h.symm)
            have hfun_seg : (fun u : ℝ ↦ potentialSlopeAvg V Vcal
                (jointPhi N vL vR (Function.update (pp v) b₀ u) a.castSucc)
                (jointPhi N vL vR (Function.update (pp v) b₀ u) a.succ)) =
                fun u : ℝ ↦ potentialSlopeAvg V Vcal u (jointPhi N vL vR (pp v) a.succ) := by
              ext u; simp only [hj_upd, hL, hR, ↓reduceIte]
            rw [hfun_seg]
            have hd := hasDerivAt_potentialSlopeAvg_left hV_c1 hVcal
              (jointPhi N vL vR (pp v) a.castSucc) (jointPhi N vL vR (pp v) a.succ)
            rw [hL, hjb] at hd
            exact hd.differentiableAt
          · by_cases hR : a.succ = j₀
            · have hfun_seg : (fun u : ℝ ↦ potentialSlopeAvg V Vcal
                  (jointPhi N vL vR (Function.update (pp v) b₀ u) a.castSucc)
                  (jointPhi N vL vR (Function.update (pp v) b₀ u) a.succ)) =
                  fun u : ℝ ↦ potentialSlopeAvg V Vcal (jointPhi N vL vR (pp v) a.castSucc) u := by
                ext u; simp only [hj_upd, hL, hR, ↓reduceIte]
              rw [hfun_seg]
              have hd := hasDerivAt_potentialSlopeAvg_right hV_c1 hVcal
                (jointPhi N vL vR (pp v) a.castSucc) (jointPhi N vL vR (pp v) a.succ)
              rw [hR, hjb] at hd
              exact hd.differentiableAt
            · have hfun_seg : (fun u : ℝ ↦ potentialSlopeAvg V Vcal
                  (jointPhi N vL vR (Function.update (pp v) b₀ u) a.castSucc)
                  (jointPhi N vL vR (Function.update (pp v) b₀ u) a.succ)) =
                  fun _ ↦ potentialSlopeAvg V Vcal (jointPhi N vL vR (pp v) a.castSucc)
                    (jointPhi N vL vR (pp v) a.succ) := by
                ext u; simp only [hj_upd, hL, hR, ↓reduceIte]
              rw [hfun_seg]
              exact differentiableAt_const _
        exact (hT.sub hG).sub hP
      have hvm_eq : v m = pp v b₀ := by dsimp [pp]; congr 1
      rw [hvm_eq, mechJointForcePhi_def]
      exact hdiff.hasDerivAt
    · let b₀ : Fin (N - 1) := ⟨m.1 - (2 * (N + 1) + (N - 1)), by omega⟩
      have hm_eq : m = ⟨2 * (N + 1) + (N - 1) + b₀.1, by omega⟩ :=
        Fin.ext (by dsimp [b₀]; omega)
      have hupd : (fun u : ℝ ↦ F (Function.update v m u)) = fun u : ℝ ↦
          mechLagrangian V Vcal vL vR (px v) (pxd v) (pp v) (Function.update (ppd v) b₀ u) := by
        ext u
        dsimp only [F]
        congr 1
        · ext i
          have hi : i.1 < N + 1 := i.isLt
          have hne : (⟨i.1, by omega⟩ : Fin K) ≠ m := fun h ↦ by
            have hv0 := congrArg Fin.val h; dsimp at hv0; omega
          simp [px, Function.update_of_ne hne]
        · ext i
          have hi : i.1 < N + 1 := i.isLt
          have hne : (⟨(N + 1) + i.1, by omega⟩ : Fin K) ≠ m := fun h ↦ by
            have hv0 := congrArg Fin.val h; dsimp at hv0; omega
          simp [pxd, Function.update_of_ne hne]
        · ext b
          have hb : b.1 < N - 1 := b.isLt
          have hne : (⟨2 * (N + 1) + b.1, by omega⟩ : Fin K) ≠ m := fun h ↦ by
            have hv0 := congrArg Fin.val h; dsimp at hv0; omega
          simp [pp, Function.update_of_ne hne]
        · ext b
          have hb_lt : b.1 < N - 1 := b.isLt
          by_cases hb : b = b₀
          · subst hb; simp [ppd, hm_eq]
          · have hne : (⟨2 * (N + 1) + (N - 1) + b.1, by omega⟩ : Fin K) ≠ m := fun h ↦
              hb (Fin.ext (by have hv0 := congrArg Fin.val h; dsimp [b₀] at hv0 ⊢; omega))
            simp [ppd, Function.update_of_ne hne, hb]
      rw [hupd]
      have hdiff : DifferentiableAt ℝ (fun u : ℝ ↦
          mechLagrangian V Vcal vL vR (px v) (pxd v) (pp v) (Function.update (ppd v) b₀ u))
          (ppd v b₀) := by
        let j₀ : Fin (N + 1) := ⟨b₀.1 + 1, by omega⟩
        have hj_upd : ∀ (j : Fin (N + 1)) (u : ℝ),
            jointPhiDot N (Function.update (ppd v) b₀ u) j =
              if j = j₀ then u else jointPhiDot N (ppd v) j := fun j u ↦ by
          by_cases hj : j = j₀
          · subst hj
            have h0' : j₀.1 ≠ 0 := by dsimp [j₀]; omega
            have hN' : j₀.1 < N := by have hb : b₀.1 < N - 1 := b₀.isLt; dsimp [j₀]; omega
            have hsub :
                (⟨j₀.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0') hN'⟩ : Fin (N - 1)) =
                  b₀ :=
              Fin.ext (by dsimp [j₀])
            rw [jointPhiDot_def, jointPhi_def]
            simp [h0', hN', hsub]
          · rw [jointPhiDot_def, jointPhi_def, jointPhiDot_def, jointPhi_def]
            simp only [hj, ite_false]
            split_ifs with h0 hN
            · rfl
            · have hne : (⟨j.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) hN⟩ :
                  Fin (N - 1)) ≠ b₀ := fun h ↦ hj (by
                have hv : j.1 - 1 = b₀.1 := congrArg Fin.val h
                ext
                change j.1 = b₀.1 + 1
                omega)
              exact Function.update_of_ne hne u (ppd v)
            · rfl
        have hfun : (fun u : ℝ ↦
            mechLagrangian V Vcal vL vR (px v) (pxd v) (pp v) (Function.update (ppd v) b₀ u)) =
            fun u : ℝ ↦ (∑ a : Fin N, segKineticTerm (segWidth (px v) a)
              (segSlope vL vR (px v) (pp v) a)
              (pxd v a.succ) (pxd v a.castSucc)
              (jointPhiDot N (Function.update (ppd v) b₀ u) a.succ)
              (jointPhiDot N (Function.update (ppd v) b₀ u) a.castSucc)) -
              mechGradientEnergy vL vR (px v) (pp v) -
              mechPotentialEnergy V Vcal vL vR (px v) (pp v) := by
          ext u
          exact mechLagrangian_eq_segKineticTerm V Vcal vL vR (px v) (pxd v) (pp v)
            (Function.update (ppd v) b₀ u)
        rw [hfun]
        refine ((DifferentiableAt.fun_sum fun a _ ↦ ?_).sub_const _).sub_const _
        simp_rw [hj_upd]
        have hdA : DifferentiableAt ℝ (fun u : ℝ ↦
            (if a.succ = j₀ then u else jointPhiDot N (ppd v) a.succ) -
              segSlope vL vR (px v) (pp v) a * pxd v a.succ) (ppd v b₀) := by
          by_cases hA : a.succ = j₀ <;> simp [hA]
        have hdB : DifferentiableAt ℝ (fun u : ℝ ↦
            (if a.castSucc = j₀ then u else jointPhiDot N (ppd v) a.castSucc) -
              segSlope vL vR (px v) (pp v) a * pxd v a.castSucc) (ppd v b₀) := by
          by_cases hB : a.castSucc = j₀ <;> simp [hB]
        simp_rw [segKineticTerm_def]
        exact (differentiableAt_const _).mul (((hdA.pow 2).add (hdA.mul hdB)).add (hdB.pow 2))
      have hvm_eq : v m = ppd v b₀ := by dsimp [ppd]; congr 1
      rw [hvm_eq, mechJointMomentumPhi_def]
      exact hdiff.hasDerivAt
  let v : ℝ → Fin K → ℝ := fun t m ↦
    if h1 : m.1 < N + 1 then x t ⟨m.1, h1⟩
    else if h2 : m.1 < 2 * (N + 1) then xdot t ⟨m.1 - (N + 1), by omega⟩
    else if h3 : m.1 < 2 * (N + 1) + (N - 1) then φ t ⟨m.1 - 2 * (N + 1), by omega⟩
    else phidot t ⟨m.1 - (2 * (N + 1) + (N - 1)), by omega⟩
  let vdot : Fin K → ℝ := fun m ↦
    if h1 : m.1 < N + 1 then xdot t₀ ⟨m.1, h1⟩
    else if h2 : m.1 < 2 * (N + 1) then xddot ⟨m.1 - (N + 1), by omega⟩
    else if h3 : m.1 < 2 * (N + 1) + (N - 1) then phidot t₀ ⟨m.1 - 2 * (N + 1), by omega⟩
    else phiddot ⟨m.1 - (2 * (N + 1) + (N - 1)), by omega⟩
  have hpx_v : ∀ t : ℝ, px (v t) = x t := fun t ↦ by
    ext i
    have h1 : i.1 < N + 1 := i.isLt
    simp only [px, v, h1, ↓reduceDIte]
  have hpxd_v : ∀ t : ℝ, pxd (v t) = xdot t := fun t ↦ by
    ext i
    have hi : i.1 < N + 1 := i.isLt
    have h1 : ¬ ((N + 1) + i.1 < N + 1) := by omega
    have h2 : (N + 1) + i.1 < 2 * (N + 1) := by omega
    simp only [pxd, v, h1, ↓reduceDIte, h2]
    congr 1
    ext; dsimp; omega
  have hpp_v : ∀ t : ℝ, pp (v t) = φ t := fun t ↦ by
    ext b
    have hb : b.1 < N - 1 := b.isLt
    have h1 : ¬ (2 * (N + 1) + b.1 < N + 1) := by omega
    have h2 : ¬ (2 * (N + 1) + b.1 < 2 * (N + 1)) := by omega
    have h3 : 2 * (N + 1) + b.1 < 2 * (N + 1) + (N - 1) := by omega
    simp only [pp, v, h1, ↓reduceDIte, h2, h3]
    congr 1
    ext; dsimp; omega
  have hppd_v : ∀ t : ℝ, ppd (v t) = phidot t := fun t ↦ by
    ext b
    have hb : b.1 < N - 1 := b.isLt
    have h1 : ¬ (2 * (N + 1) + (N - 1) + b.1 < N + 1) := by omega
    have h2 : ¬ (2 * (N + 1) + (N - 1) + b.1 < 2 * (N + 1)) := by omega
    have h3 : ¬ (2 * (N + 1) + (N - 1) + b.1 < 2 * (N + 1) + (N - 1)) := by omega
    simp only [ppd, v, h1, ↓reduceDIte, h2, h3]
    congr 1
    ext; dsimp; omega
  have hvU : v t₀ ∈ U := by
    simp only [U, Set.mem_iInter]
    intro a
    rw [Set.mem_ofPred_eq, hpx_v]
    exact hx_ne t₀ a
  have hv_deriv : ∀ m : Fin K, HasDerivAt (fun t ↦ v t m) (vdot m) t₀ := fun m ↦ by
    dsimp only [v, vdot]
    split_ifs
    · exact (hx_diff _ t₀).hasDerivAt
    · exact (hxdot_diff _ t₀).hasDerivAt
    · exact (hφ_diff _ t₀).hasDerivAt
    · exact (hφdot_diff _ t₀).hasDerivAt
  have hchain := hasDerivAt_comp_fin U hU_open F dF hdF_part hdF_cont hvU hv_deriv
  have hF_v : (fun t ↦ F (v t)) =
      fun t ↦ mechLagrangian V Vcal vL vR (x t) (xdot t) (φ t) (phidot t) := by
    ext t
    simp [F, hpx_v, hpxd_v, hpp_v, hppd_v]
  rw [hF_v] at hchain
  refine hchain.congr_deriv ?_
  have hsplit : ∀ g : Fin K → ℝ,
      (∑ m : Fin K, g m) =
        (∑ i : Fin (N + 1), g ⟨i.1, by omega⟩) +
        (∑ i : Fin (N + 1), g ⟨(N + 1) + i.1, by omega⟩) +
        (∑ b : Fin (N - 1), g ⟨2 * (N + 1) + b.1, by omega⟩) +
        (∑ b : Fin (N - 1), g ⟨2 * (N + 1) + (N - 1) + b.1, by omega⟩) := fun g ↦ by
    have h1 := Fin.sum_univ_add (a := (N + 1) + (N + 1) + (N - 1)) (b := N - 1) g
    have h2 := Fin.sum_univ_add (a := (N + 1) + (N + 1)) (b := N - 1)
      (fun m : Fin ((N + 1) + (N + 1) + (N - 1)) ↦ g (Fin.castAdd (N - 1) m))
    have h3 := Fin.sum_univ_add (a := N + 1) (b := N + 1)
      (fun m : Fin ((N + 1) + (N + 1)) ↦
        g (Fin.castAdd (N - 1) (Fin.castAdd (N - 1) m)))
    have hA : (∑ i : Fin (N + 1),
        g (Fin.castAdd (N - 1) (Fin.castAdd (N - 1) (Fin.castAdd (N + 1) i)))) =
        ∑ i : Fin (N + 1), g ⟨i.1, by omega⟩ :=
      Finset.sum_congr rfl fun i _ ↦ congrArg g (Fin.ext rfl)
    have hB : (∑ i : Fin (N + 1),
        g (Fin.castAdd (N - 1) (Fin.castAdd (N - 1) (Fin.natAdd (N + 1) i)))) =
        ∑ i : Fin (N + 1), g ⟨(N + 1) + i.1, by omega⟩ :=
      Finset.sum_congr rfl fun i _ ↦ congrArg g (Fin.ext rfl)
    have hC : (∑ b : Fin (N - 1),
        g (Fin.castAdd (N - 1) (Fin.natAdd ((N + 1) + (N + 1)) b))) =
        ∑ b : Fin (N - 1), g ⟨2 * (N + 1) + b.1, by omega⟩ :=
      Finset.sum_congr rfl fun b _ ↦ congrArg g (Fin.ext (by
        simp only [Fin.val_castAdd, Fin.val_natAdd]; ring))
    have hD : (∑ b : Fin (N - 1),
        g (Fin.natAdd ((N + 1) + (N + 1) + (N - 1)) b)) =
        ∑ b : Fin (N - 1), g ⟨2 * (N + 1) + (N - 1) + b.1, by omega⟩ :=
      Finset.sum_congr rfl fun b _ ↦ congrArg g (Fin.ext (by
        simp only [Fin.val_natAdd]; ring))
    rw [h1, h2, h3, hA, hB, hC, hD]
  rw [hsplit (fun m ↦ dF (v t₀) m * vdot m)]
  congr 1
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : i.1 < N + 1 := i.isLt
        simp only [dF, vdot, h1, ↓reduceDIte, hpx_v, hpxd_v, hpp_v, hppd_v]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : i.1 < N + 1 := i.isLt
        have h1 : ¬ ((N + 1) + i.1 < N + 1) := by omega
        have h2 : (N + 1) + i.1 < 2 * (N + 1) := by omega
        simp only [dF, vdot, h1, ↓reduceDIte, h2, hpx_v, hpxd_v, hpp_v, hppd_v]
        have hi_eq : (⟨(N + 1 + i.1) - (N + 1), by omega⟩ : Fin (N + 1)) = i := by
          ext; dsimp; omega
        rw [hi_eq]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hb : b.1 < N - 1 := b.isLt
      have h1 : ¬ (2 * (N + 1) + b.1 < N + 1) := by omega
      have h2 : ¬ (2 * (N + 1) + b.1 < 2 * (N + 1)) := by omega
      have h3 : 2 * (N + 1) + b.1 < 2 * (N + 1) + (N - 1) := by omega
      simp only [dF, vdot, h1, ↓reduceDIte, h2, h3, hpx_v, hpxd_v, hpp_v, hppd_v]
      have hb_eq : (⟨(2 * (N + 1) + b.1) - 2 * (N + 1), by omega⟩ : Fin (N - 1)) = b := by
        ext; dsimp; omega
      rw [hb_eq]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb : b.1 < N - 1 := b.isLt
    have h1 : ¬ (2 * (N + 1) + (N - 1) + b.1 < N + 1) := by omega
    have h2 : ¬ (2 * (N + 1) + (N - 1) + b.1 < 2 * (N + 1)) := by omega
    have h3 : ¬ (2 * (N + 1) + (N - 1) + b.1 < 2 * (N + 1) + (N - 1)) := by omega
    simp only [dF, vdot, h1, ↓reduceDIte, h2, h3, hpx_v, hpxd_v, hpp_v, hppd_v]
    have hb_eq : (⟨(2 * (N + 1) + (N - 1) + b.1) - (2 * (N + 1) + (N - 1)), by omega⟩ :
        Fin (N - 1)) = b := by
      ext; dsimp; omega
    rw [hb_eq]

/-- **Time-translation invariance and conservation of total discrete energy `E_M`**:
along any `C²` trajectory `(x(t), φ(t))` solving `MechEulerLagrange` with non-vanishing segment
widths (`segWidth (x t) a ≠ 0`) for a `C¹` potential `V` with primitive `Vcal`,
`d/dt E_M(t) = 0` for all `t`, so `E_M(t) = E_M(0)`. -/
theorem mechEnergy_conserved {N : ℕ} {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y) (vL vR : ℝ)
    {x : ℝ → Fin (N + 1) → ℝ} {φ : ℝ → Fin (N - 1) → ℝ}
    (hx_ne : ∀ (t : ℝ) (a : Fin N), segWidth (x t) a ≠ 0)
    (hx_diff : ∀ i t, DifferentiableAt ℝ (fun τ ↦ x τ i) t)
    (hφ_diff : ∀ b t, DifferentiableAt ℝ (fun τ ↦ φ τ b) t)
    (hxdot_diff : ∀ i t, DifferentiableAt ℝ (fun τ ↦ deriv (fun σ ↦ x σ i) τ) t)
    (hφdot_diff : ∀ b t, DifferentiableAt ℝ (fun τ ↦ deriv (fun σ ↦ φ σ b) τ) t)
    (heom : MechEulerLagrange V Vcal vL vR x φ) (t : ℝ) :
    mechEnergy V Vcal vL vR (x t) (fun j ↦ deriv (fun τ ↦ x τ j) t)
      (φ t) (fun b ↦ deriv (fun τ ↦ φ τ b) t) =
    mechEnergy V Vcal vL vR (x 0) (fun j ↦ deriv (fun τ ↦ x τ j) 0)
      (φ 0) (fun b ↦ deriv (fun τ ↦ φ τ b) 0) := by
  let xdot : ℝ → Fin (N + 1) → ℝ := fun s j ↦ deriv (fun τ ↦ x τ j) s
  let phidot : ℝ → Fin (N - 1) → ℝ := fun s b ↦ deriv (fun τ ↦ φ τ b) s
  let E : ℝ → ℝ := fun s ↦ mechEnergy V Vcal vL vR (x s) (xdot s) (φ s) (phidot s)
  have hderiv : ∀ t₀ : ℝ, HasDerivAt E 0 t₀ := fun t₀ ↦ by
    have hE_eq : E = fun s ↦
        (∑ i : Fin (N + 1),
          xdot s i * mechJointMomentumX V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) i) +
        (∑ b : Fin (N - 1),
          phidot s b * mechJointMomentumPhi V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) b) -
        mechLagrangian V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) := by
      ext s
      exact (mechLegendreIdentity V Vcal vL vR (x s) (xdot s) (φ s) (phidot s)).symm
    let xddot := fun i ↦ deriv (fun σ ↦ xdot σ i) t₀
    let phiddot := fun b ↦ deriv (fun σ ↦ phidot σ b) t₀
    have hsum1 : HasDerivAt (fun s ↦ ∑ i : Fin (N + 1),
        xdot s i * mechJointMomentumX V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) i)
        (∑ i : Fin (N + 1),
          (xddot i * mechJointMomentumX V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) i +
            xdot t₀ i * mechJointForceX V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) i))
        t₀ :=
      hasDerivAt_finset_sum_fun Finset.univ _ _ t₀ fun i _ ↦
        (hxdot_diff i t₀).hasDerivAt.mul (heom.1 t₀ i)
    have hsum2 : HasDerivAt (fun s ↦ ∑ b : Fin (N - 1),
        phidot s b * mechJointMomentumPhi V Vcal vL vR (x s) (xdot s) (φ s) (phidot s) b)
        (∑ b : Fin (N - 1),
          (phiddot b * mechJointMomentumPhi V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) b +
            phidot t₀ b * mechJointForcePhi V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) b))
        t₀ :=
      hasDerivAt_finset_sum_fun Finset.univ _ _ t₀ fun b _ ↦
        (hφdot_diff b t₀).hasDerivAt.mul (heom.2 t₀ b)
    have hlag := hasDerivAt_mechLagrangian_time hV_c1 hVcal vL vR hx_ne hx_diff hφ_diff
      hxdot_diff hφdot_diff t₀
    rw [hE_eq]
    refine ((hsum1.add hsum2).sub hlag).congr_deriv ?_
    simp only [Finset.sum_add_distrib]
    have hm1 : (∑ i : Fin (N + 1),
        xdot t₀ i * mechJointForceX V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) i) =
        ∑ i : Fin (N + 1),
          mechJointForceX V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) i * xdot t₀ i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hm2 : (∑ i : Fin (N + 1),
        xddot i * mechJointMomentumX V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) i) =
        ∑ i : Fin (N + 1),
          mechJointMomentumX V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) i * xddot i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hm3 : (∑ b : Fin (N - 1),
        phidot t₀ b * mechJointForcePhi V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) b) =
        ∑ b : Fin (N - 1),
          mechJointForcePhi V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) b * phidot t₀ b :=
      Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    have hm4 : (∑ b : Fin (N - 1),
        phiddot b * mechJointMomentumPhi V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) b) =
        ∑ b : Fin (N - 1),
          mechJointMomentumPhi V Vcal vL vR (x t₀) (xdot t₀) (φ t₀) (phidot t₀) b * phiddot b :=
      Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    rw [hm1, hm2, hm3, hm4]
    ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

end TimeTranslation

end
end Papers.arxiv_2202_05675
