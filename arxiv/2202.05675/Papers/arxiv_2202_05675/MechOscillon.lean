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
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2202_05675.Dynamics
public import Papers.arxiv_2202_05675.DynamicsEnergy
public import Papers.arxiv_2202_05675.FieldTheory
public import Papers.arxiv_2202_05675.MechLagrangian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Rev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric `N = 2` Mech-Oscillons: Reflection Symmetry, Exponential ODEs, and Coercivity

Formalization in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of the topologically trivial mech-oscillon sector (`v_L = v_R = v`) and the reflection-symmetric
`N = 2` mech-oscillon dynamics from Section IV.A of Filip Blaschke and Ondřej Nicolas Karpíšek,
*"Mechanization of scalar field theory in 1+1 dimensions"* (`arXiv:2202.05675v1`):

1. **Spatial reflection symmetry in the topologically trivial sector (`v_L = v_R = v`)**:
   joint reflection maps `reflectX` and `reflectPhiTrivial`, invariance of `mechLagrangian`
   (`mechLagrangian_reflectTrivial_eq`) and `mechEnergy` (`mechEnergy_reflectTrivial_eq`),
   oddness of `mechMomentum` (`mechMomentum_reflectTrivial_eq_neg`), vanishing momentum on
   reflection-symmetric configurations (`mechMomentum_eq_zero_of_reflectSymmetric`), and
   covariance of `MechEulerLagrange` (`mechEulerLagrange_reflectTrivial`).
2. **Symmetric `N = 2` mech-oscillon ansatz and reduced Lagrangian**:
   triangular ansatz `mechOscillonX` and `mechOscillonPhi`, reduced Lagrangian
   `mechOscillonLagrangian`, exact reduction of `mechLagrangian` (`mechLagrangian_mechOscillon_eq`),
   identical vanishing of `mechMomentum` (`mechMomentum_mechOscillon_eq_zero`), `φ⁴` specialization
   around `v = -1` (`three_mul_mechOscillonLagrangian_phi4`), and exact EOM satisfaction of the
   flat vacuum configuration `A(t) = 0, R(t) = R₀ > 0` (`mechOscillon_vacuum_is_eom`).
3. **Exponential coordinates `R(t) = exp(b(t)), A(t) = exp(a(t))` in the `φ⁴` model**:
   exponential-coordinate energy `mechOscillonExpEnergyPhi4` and exact agreement with `mechEnergy`
   (`mechEnergy_mechOscillon_exp_phi4_eq`), second-order ODE system `MechOscillonExpODEPhi4`,
   full equivalence with both the reduced `(R, A)` Euler–Lagrange system `MechOscillonReducedEL`
   and the `N = 2` `MechEulerLagrange` system (`mechOscillonExpODEPhi4_iff_eulerLagrange`),
   exact energy conservation (`mechOscillonExpEnergyPhi4_conserved`), and global positivity and
   sharp coercivity lower bound (`mechOscillonExpEnergyPhi4_lower_bound`).

## Main declarations

- `reflectX`, `reflectPhiTrivial`, `mechLagrangian_reflectTrivial_eq`,
  `mechEnergy_reflectTrivial_eq`, `mechMomentum_reflectTrivial_eq_neg`,
  `mechMomentum_eq_zero_of_reflectSymmetric`, `mechEulerLagrange_reflectTrivial`
- `mechOscillonX`, `mechOscillonPhi`, `mechOscillonLagrangian`,
  `mechLagrangian_mechOscillon_eq`, `mechMomentum_mechOscillon_eq_zero`,
  `three_mul_mechOscillonLagrangian_phi4`, `mechOscillon_vacuum_is_eom`
- `mechOscillonExpEnergyPhi4`, `mechEnergy_mechOscillon_exp_phi4_eq`,
  `MechOscillonReducedEL`, `MechOscillonExpODEPhi4`,
  `mechOscillonExpODEPhi4_iff_eulerLagrange`, `mechOscillonExpEnergyPhi4_conserved`,
  `mechOscillonExpEnergyPhi4_lower_bound`

## Source correspondence

- `master2.tex` (`arXiv:2202.05675v1`), Section IV.A
  (lines 666–736):
  - Topologically trivial sector `v_L = v_R = v` and vanishing momentum `P_osc = 0`
    (lines 666 and 736);
  - Symmetric `N = 2` triangular ansatz and effective Lagrangian (lines 706–716);
  - Double-well `φ⁴` mech-oscillon Lagrangian (, lines 719–721) and flat
    vacuum `A(t) = 0` barrier remark (line 725 footnote);
  - Exponential ansatz `R(t) = exp(b(t)), A(t) = exp(a(t))` (, lines 727–729),
    explicit second-order `φ⁴` ODEs and conserved energy `E_osc` (lines 732–735).

## Formalization Notes

None in Section IV.A.
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

noncomputable section

open Filter MeasureTheory Set Topology

/-! ### 1. Spatial Reflection Symmetry in the Topologically Trivial Sector (`vL = vR = v`) -/

section SpatialReflection

/-- Spatial reflection of the `N + 1` joint positions `x_i ↦ -x_{N - i}`. -/
def reflectX {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  -x (Fin.rev i)

/-- Unapplied definitional unfolding lemma for `reflectX`. -/
theorem reflectX_def {N : ℕ} (x : Fin (N + 1) → ℝ) :
    reflectX x = fun i ↦ -x (Fin.rev i) := rfl

/-- Pointwise evaluation of `reflectX`. -/
@[simp]
theorem reflectX_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    reflectX x i = -x (Fin.rev i) := rfl

/-- Spatial reflection `reflectX` is an involution. -/
@[simp]
theorem reflectX_reflectX {N : ℕ} (x : Fin (N + 1) → ℝ) :
    reflectX (reflectX x) = x := by
  ext i
  simp

/-- Order-reversal reflection of the `N - 1` interior joint field values `φ_b ↦ φ_{N - 2 - b}`
in the topologically trivial sector `v_L = v_R = v`. -/
def reflectPhiTrivial {N : ℕ} (φ : Fin (N - 1) → ℝ) (b : Fin (N - 1)) : ℝ :=
  φ (Fin.rev b)

/-- Unapplied definitional unfolding lemma for `reflectPhiTrivial`. -/
theorem reflectPhiTrivial_def {N : ℕ} (φ : Fin (N - 1) → ℝ) :
    reflectPhiTrivial φ = fun b ↦ φ (Fin.rev b) := rfl

/-- Pointwise evaluation of `reflectPhiTrivial`. -/
@[simp]
theorem reflectPhiTrivial_apply {N : ℕ} (φ : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    reflectPhiTrivial φ b = φ (Fin.rev b) := rfl

/-- Interior field reflection `reflectPhiTrivial` is an involution. -/
@[simp]
theorem reflectPhiTrivial_reflectPhiTrivial {N : ℕ} (φ : Fin (N - 1) → ℝ) :
    reflectPhiTrivial (reflectPhiTrivial φ) = φ := by
  ext b
  simp

private lemma jointPhi_reflectPhiTrivial (N : ℕ) (v : ℝ) (φ : Fin (N - 1) → ℝ)
    (i : Fin (N + 1)) :
    jointPhi N v v (reflectPhiTrivial φ) i = jointPhi N v v φ (Fin.rev i) := by
  rw [jointPhi_def, jointPhi_def]
  have hi : i.1 < N + 1 := i.isLt
  have hrev : (Fin.rev i).1 = N - i.1 := by
    rw [Fin.val_rev]
    omega
  by_cases h0 : i.1 = 0
  · simp only [h0, ↓reduceDIte]
    split_ifs with hr0 hrN
    · rfl
    · omega
    · rfl
  · by_cases hN : i.1 < N
    · have hr0 : (Fin.rev i).1 ≠ 0 := by omega
      have hrN : (Fin.rev i).1 < N := by omega
      simp only [h0, hN, hr0, hrN, ↓reduceDIte, reflectPhiTrivial_apply]
      congr 1
      ext
      rw [Fin.val_rev]
      dsimp only
      omega
    · have hr0 : (Fin.rev i).1 = 0 := by omega
      simp only [h0, hN, hr0, ↓reduceDIte]

private lemma jointPhiDot_reflectPhiTrivial (N : ℕ) (phidot : Fin (N - 1) → ℝ)
    (i : Fin (N + 1)) :
    jointPhiDot N (reflectPhiTrivial phidot) i = jointPhiDot N phidot (Fin.rev i) := by
  rw [jointPhiDot_def, jointPhiDot_def]
  exact jointPhi_reflectPhiTrivial N 0 phidot i

private lemma segWidth_reflectX {N : ℕ} (x : Fin (N + 1) → ℝ) (a : Fin N) :
    segWidth (reflectX x) a = segWidth x (Fin.rev a) := by
  rw [segWidth_def, segWidth_def, reflectX_apply, reflectX_apply,
    Fin.rev_succ, Fin.rev_castSucc]
  ring

private lemma segJump_reflectTrivial {N : ℕ} (v : ℝ) (φ : Fin (N - 1) → ℝ) (a : Fin N) :
    segJump v v (reflectPhiTrivial φ) a = -segJump v v φ (Fin.rev a) := by
  rw [segJump_def, segJump_def, jointPhi_reflectPhiTrivial, jointPhi_reflectPhiTrivial,
    Fin.rev_succ, Fin.rev_castSucc]
  ring

private lemma segSlope_reflectTrivial {N : ℕ} (v : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (a : Fin N) :
    segSlope v v (reflectX x) (reflectPhiTrivial φ) a =
      -segSlope v v x φ (Fin.rev a) := by
  rw [segSlope_def, segSlope_def, segJump_reflectTrivial, segWidth_reflectX, neg_div]

private lemma segVelTraceA_reflectTrivial {N : ℕ} (v : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segVelTraceA v v (reflectX x) (reflectX xdot) (reflectPhiTrivial φ)
      (reflectPhiTrivial phidot) a =
      segVelTraceB v v x xdot φ phidot (Fin.rev a) := by
  rw [segVelTraceA_def, segVelTraceB_def, jointPhiDot_reflectPhiTrivial,
    segSlope_reflectTrivial, reflectX_apply, Fin.rev_succ]
  ring

private lemma segVelTraceB_reflectTrivial {N : ℕ} (v : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    segVelTraceB v v (reflectX x) (reflectX xdot) (reflectPhiTrivial φ)
      (reflectPhiTrivial phidot) a =
      segVelTraceA v v x xdot φ phidot (Fin.rev a) := by
  rw [segVelTraceB_def, segVelTraceA_def, jointPhiDot_reflectPhiTrivial,
    segSlope_reflectTrivial, reflectX_apply, Fin.rev_castSucc]
  ring

private lemma potentialSlopeAvg_comm (V Vcal : ℝ → ℝ) (φ₀ φ₁ : ℝ) :
    potentialSlopeAvg V Vcal φ₁ φ₀ = potentialSlopeAvg V Vcal φ₀ φ₁ := by
  rw [potentialSlopeAvg_def, potentialSlopeAvg_def]
  by_cases h : φ₀ = φ₁
  · subst h; simp
  · have h' : φ₁ ≠ φ₀ := Ne.symm h
    simp only [h, h', ↓reduceIte]
    have hsub : φ₀ - φ₁ = -(φ₁ - φ₀) := by ring
    have hnum : Vcal φ₀ - Vcal φ₁ = -(Vcal φ₁ - Vcal φ₀) := by ring
    rw [hsub, hnum, neg_div_neg_eq]

private lemma sum_fin_rev {n : ℕ} (f : Fin n → ℝ) :
    (∑ a : Fin n, f (Fin.rev a)) = ∑ a : Fin n, f a :=
  Equiv.sum_comp Fin.revPerm f

private lemma mechKineticEnergy_reflectTrivial_eq {N : ℕ} (v : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) :
    mechKineticEnergy v v (reflectX x) (reflectX xdot)
      (reflectPhiTrivial φ) (reflectPhiTrivial phidot) =
      mechKineticEnergy v v x xdot φ phidot := by
  rw [mechKineticEnergy_eq_traceForm, mechKineticEnergy_eq_traceForm,
    ← sum_fin_rev (fun a ↦ (segWidth x a / 6) *
      (segVelTraceA v v x xdot φ phidot a ^ 2 +
        segVelTraceA v v x xdot φ phidot a * segVelTraceB v v x xdot φ phidot a +
        segVelTraceB v v x xdot φ phidot a ^ 2))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [segWidth_reflectX, segVelTraceA_reflectTrivial, segVelTraceB_reflectTrivial]
  ring

private lemma mechGradientEnergy_reflectTrivial_eq {N : ℕ} (v : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) :
    mechGradientEnergy v v (reflectX x) (reflectPhiTrivial φ) =
      mechGradientEnergy v v x φ := by
  rw [mechGradientEnergy_def, mechGradientEnergy_def,
    ← sum_fin_rev (fun a ↦ (segSlope v v x φ a) ^ 2 * segWidth x a)]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [segSlope_reflectTrivial, segWidth_reflectX]
  ring

private lemma mechPotentialEnergy_reflectTrivial_eq {N : ℕ} (V Vcal : ℝ → ℝ) (v : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    mechPotentialEnergy V Vcal v v (reflectX x) (reflectPhiTrivial φ) =
      mechPotentialEnergy V Vcal v v x φ := by
  rw [mechPotentialEnergy_def, mechPotentialEnergy_def,
    ← sum_fin_rev (fun a ↦ segWidth x a *
      potentialSlopeAvg V Vcal (jointPhi N v v φ a.castSucc) (jointPhi N v v φ a.succ))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [segWidth_reflectX, jointPhi_reflectPhiTrivial, jointPhi_reflectPhiTrivial,
    Fin.rev_castSucc, Fin.rev_succ, potentialSlopeAvg_comm]

/-- Spatial reflection leaves `mechLagrangian` invariant in the topologically trivial sector
`v_L = v_R = v`. -/
theorem mechLagrangian_reflectTrivial_eq {N : ℕ} (V Vcal : ℝ → ℝ) (v : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) :
    mechLagrangian V Vcal v v (reflectX x) (reflectX xdot)
      (reflectPhiTrivial φ) (reflectPhiTrivial phidot) =
      mechLagrangian V Vcal v v x xdot φ phidot := by
  rw [mechLagrangian_def, mechLagrangian_def, mechKineticEnergy_reflectTrivial_eq,
    mechGradientEnergy_reflectTrivial_eq, mechPotentialEnergy_reflectTrivial_eq]

/-- Spatial reflection leaves `mechEnergy` invariant in the topologically trivial sector
`v_L = v_R = v`. -/
theorem mechEnergy_reflectTrivial_eq {N : ℕ} (V Vcal : ℝ → ℝ) (v : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) :
    mechEnergy V Vcal v v (reflectX x) (reflectX xdot)
      (reflectPhiTrivial φ) (reflectPhiTrivial phidot) =
      mechEnergy V Vcal v v x xdot φ phidot := by
  rw [mechEnergy_def, mechEnergy_def, mechKineticEnergy_reflectTrivial_eq,
    mechGradientEnergy_reflectTrivial_eq, mechPotentialEnergy_reflectTrivial_eq]

/-- Spatial reflection reverses the sign of `mechMomentum` in the topologically trivial sector
`v_L = v_R = v`. -/
theorem mechMomentum_reflectTrivial_eq_neg {N : ℕ} (v : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) :
    mechMomentum v v (reflectX x) (reflectX xdot)
      (reflectPhiTrivial φ) (reflectPhiTrivial phidot) =
      -mechMomentum v v x xdot φ phidot := by
  rw [mechMomentum_def, mechMomentum_def, ← Finset.sum_neg_distrib,
    ← sum_fin_rev (fun a ↦ -mechSegMomentum v v x xdot φ phidot a)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mechSegMomentum_def, mechSegMomentum_def, segAvgVel_def, segAvgVel_def,
    segJump_reflectTrivial, segVelTraceA_reflectTrivial, segVelTraceB_reflectTrivial]
  ring

/-- Any reflection-symmetric configuration in the topologically trivial sector `v_L = v_R = v`
has identically zero total momentum `P_M = 0`. -/
theorem mechMomentum_eq_zero_of_reflectSymmetric {N : ℕ} (v : ℝ)
    {x xdot : Fin (N + 1) → ℝ} {φ phidot : Fin (N - 1) → ℝ}
    (hx : reflectX x = x) (hxdot : reflectX xdot = xdot)
    (hφ : reflectPhiTrivial φ = φ) (hphidot : reflectPhiTrivial phidot = phidot) :
    mechMomentum v v x xdot φ phidot = 0 := by
  have h := mechMomentum_reflectTrivial_eq_neg v x xdot φ phidot
  rw [hx, hxdot, hφ, hphidot] at h
  linarith

private lemma update_reflectX {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (u : ℝ) :
    Function.update (reflectX x) i u = reflectX (Function.update x (Fin.rev i) (-u)) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · have hrev : Fin.rev j ≠ Fin.rev i := fun h ↦ hj (by simpa using congrArg Fin.rev h)
    simp [Function.update_of_ne hj, Function.update_of_ne hrev]

private lemma update_reflectPhiTrivial {N : ℕ} (φ : Fin (N - 1) → ℝ) (b : Fin (N - 1))
    (u : ℝ) :
    Function.update (reflectPhiTrivial φ) b u =
      reflectPhiTrivial (Function.update φ (Fin.rev b) u) := by
  ext c
  by_cases hc : c = b
  · subst hc
    simp
  · have hrev : Fin.rev c ≠ Fin.rev b := fun h ↦ hc (by simpa using congrArg Fin.rev h)
    simp [Function.update_of_ne hc, Function.update_of_ne hrev]

private lemma mechJointMomentumX_reflectTrivial {N : ℕ} (V Vcal : ℝ → ℝ) (v : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    mechJointMomentumX V Vcal v v (reflectX x) (reflectX xdot)
      (reflectPhiTrivial φ) (reflectPhiTrivial phidot) i =
      -mechJointMomentumX V Vcal v v x xdot φ phidot (Fin.rev i) := by
  rw [mechJointMomentumX_def, mechJointMomentumX_def, reflectX_apply]
  have hfun : (fun u : ℝ ↦ mechLagrangian V Vcal v v (reflectX x)
      (Function.update (reflectX xdot) i u)
      (reflectPhiTrivial φ) (reflectPhiTrivial phidot)) =
      fun u : ℝ ↦ mechLagrangian V Vcal v v x
        (Function.update xdot (Fin.rev i) (-u)) φ phidot := by
    ext u
    rw [update_reflectX, mechLagrangian_reflectTrivial_eq]
  rw [hfun, deriv_comp_neg (fun u : ℝ ↦
    mechLagrangian V Vcal v v x (Function.update xdot (Fin.rev i) u) φ phidot), neg_neg]

private lemma mechJointForceX_reflectTrivial {N : ℕ} (V Vcal : ℝ → ℝ) (v : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    mechJointForceX V Vcal v v (reflectX x) (reflectX xdot)
      (reflectPhiTrivial φ) (reflectPhiTrivial phidot) i =
      -mechJointForceX V Vcal v v x xdot φ phidot (Fin.rev i) := by
  rw [mechJointForceX_def, mechJointForceX_def, reflectX_apply]
  have hfun : (fun u : ℝ ↦ mechLagrangian V Vcal v v
      (Function.update (reflectX x) i u) (reflectX xdot)
      (reflectPhiTrivial φ) (reflectPhiTrivial phidot)) =
      fun u : ℝ ↦ mechLagrangian V Vcal v v
        (Function.update x (Fin.rev i) (-u)) xdot φ phidot := by
    ext u
    rw [update_reflectX, mechLagrangian_reflectTrivial_eq]
  rw [hfun, deriv_comp_neg (fun u : ℝ ↦
    mechLagrangian V Vcal v v (Function.update x (Fin.rev i) u) xdot φ phidot), neg_neg]

private lemma mechJointMomentumPhi_reflectTrivial {N : ℕ} (V Vcal : ℝ → ℝ) (v : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mechJointMomentumPhi V Vcal v v (reflectX x) (reflectX xdot)
      (reflectPhiTrivial φ) (reflectPhiTrivial phidot) b =
      mechJointMomentumPhi V Vcal v v x xdot φ phidot (Fin.rev b) := by
  rw [mechJointMomentumPhi_def, mechJointMomentumPhi_def, reflectPhiTrivial_apply]
  have hfun : (fun u : ℝ ↦ mechLagrangian V Vcal v v (reflectX x) (reflectX xdot)
      (reflectPhiTrivial φ) (Function.update (reflectPhiTrivial phidot) b u)) =
      fun u : ℝ ↦ mechLagrangian V Vcal v v x xdot φ
        (Function.update phidot (Fin.rev b) u) := by
    ext u
    rw [update_reflectPhiTrivial, mechLagrangian_reflectTrivial_eq]
  rw [hfun]

private lemma mechJointForcePhi_reflectTrivial {N : ℕ} (V Vcal : ℝ → ℝ) (v : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) (b : Fin (N - 1)) :
    mechJointForcePhi V Vcal v v (reflectX x) (reflectX xdot)
      (reflectPhiTrivial φ) (reflectPhiTrivial phidot) b =
      mechJointForcePhi V Vcal v v x xdot φ phidot (Fin.rev b) := by
  rw [mechJointForcePhi_def, mechJointForcePhi_def, reflectPhiTrivial_apply]
  have hfun : (fun u : ℝ ↦ mechLagrangian V Vcal v v (reflectX x) (reflectX xdot)
      (Function.update (reflectPhiTrivial φ) b u) (reflectPhiTrivial phidot)) =
      fun u : ℝ ↦ mechLagrangian V Vcal v v x xdot
        (Function.update φ (Fin.rev b) u) phidot := by
    ext u
    rw [update_reflectPhiTrivial, mechLagrangian_reflectTrivial_eq]
  rw [hfun]

/-- Spatial reflection maps solutions of `MechEulerLagrange V Vcal v v` to solutions of
`MechEulerLagrange V Vcal v v`. -/
theorem mechEulerLagrange_reflectTrivial {N : ℕ} (V Vcal : ℝ → ℝ) (v : ℝ)
    {x : ℝ → Fin (N + 1) → ℝ} {φ : ℝ → Fin (N - 1) → ℝ}
    (heom : MechEulerLagrange V Vcal v v x φ) :
    MechEulerLagrange V Vcal v v
      (fun t ↦ reflectX (x t)) (fun t ↦ reflectPhiTrivial (φ t)) := by
  have hxd : ∀ s : ℝ,
      (fun j : Fin (N + 1) ↦ deriv (fun τ ↦ reflectX (x τ) j) s) =
        reflectX (fun j ↦ deriv (fun τ ↦ x τ j) s) := fun s ↦ by
    ext j
    simp only [reflectX_apply]
    exact deriv.neg
  have hpd : ∀ s : ℝ,
      (fun c : Fin (N - 1) ↦ deriv (fun τ ↦ reflectPhiTrivial (φ τ) c) s) =
        reflectPhiTrivial (fun c ↦ deriv (fun τ ↦ φ τ c) s) := fun _ ↦ rfl
  refine ⟨fun t i ↦ ?_, fun t b ↦ ?_⟩
  · simp_rw [hxd, hpd, mechJointMomentumX_reflectTrivial, mechJointForceX_reflectTrivial]
    exact (heom.1 t (Fin.rev i)).neg
  · simp_rw [hxd, hpd, mechJointMomentumPhi_reflectTrivial, mechJointForcePhi_reflectTrivial]
    exact heom.2 t (Fin.rev b)

end SpatialReflection

/-! ### 2. Symmetric `N = 2` Mech-Oscillon Ansatz & Reduced Lagrangian -/

section MechOscillonAnsatz

/-- Symmetric `N = 2` mech-oscillon joint positions `![-R / 2, 0, R / 2]` of base width `R`
centered at the origin. -/
def mechOscillonX (R : ℝ) : Fin 3 → ℝ :=
  ![-R / 2, 0, R / 2]

/-- Definitional unfolding lemma for `mechOscillonX`. -/
theorem mechOscillonX_def (R : ℝ) :
    mechOscillonX R = ![-R / 2, 0, R / 2] := rfl

@[simp] private lemma mechOscillonX_zero (R : ℝ) : mechOscillonX R 0 = -R / 2 := rfl
@[simp] private lemma mechOscillonX_one (R : ℝ) : mechOscillonX R 1 = 0 := rfl
@[simp] private lemma mechOscillonX_two (R : ℝ) : mechOscillonX R 2 = R / 2 := rfl

/-- Symmetric `N = 2` mech-oscillon interior joint field `![v + A]` of amplitude `A` above
the vacuum `v`. -/
def mechOscillonPhi (v A : ℝ) : Fin 1 → ℝ :=
  ![v + A]

/-- Definitional unfolding lemma for `mechOscillonPhi`. -/
theorem mechOscillonPhi_def (v A : ℝ) :
    mechOscillonPhi v A = ![v + A] := rfl

@[simp] private lemma mechOscillonPhi_zero (v A : ℝ) : mechOscillonPhi v A 0 = v + A := rfl

@[simp] private lemma fin2_zero_castSucc : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
@[simp] private lemma fin2_zero_succ : (0 : Fin 2).succ = (1 : Fin 3) := rfl
@[simp] private lemma fin2_one_castSucc : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
@[simp] private lemma fin2_one_succ : (1 : Fin 2).succ = (2 : Fin 3) := rfl

/-- Reduced effective Lagrangian of the symmetric `N = 2` mech-oscillon with vacuum `v`,
base width `R`, amplitude `A`, and velocities `dR, dA`. -/
def mechOscillonLagrangian (V Vcal : ℝ → ℝ) (v R A dR dA : ℝ) : ℝ :=
  (1 / 6) * R * dA ^ 2 + (1 / 6) * A * dA * dR + (A ^ 2 / (6 * R)) * (dR ^ 2 - 12) -
    R * potentialSlopeAvg V Vcal v (v + A)

/-- Definitional unfolding lemma for `mechOscillonLagrangian`. -/
theorem mechOscillonLagrangian_def (V Vcal : ℝ → ℝ) (v R A dR dA : ℝ) :
    mechOscillonLagrangian V Vcal v R A dR dA =
      (1 / 6) * R * dA ^ 2 + (1 / 6) * A * dA * dR + (A ^ 2 / (6 * R)) * (dR ^ 2 - 12) -
        R * potentialSlopeAvg V Vcal v (v + A) := rfl

private lemma reflectX_mechOscillonX (R : ℝ) :
    reflectX (mechOscillonX R) = mechOscillonX R := by
  ext i; fin_cases i <;> simp [Fin.rev] <;> ring

private lemma reflectPhiTrivial_fin1 (f : Fin (2 - 1) → ℝ) :
    reflectPhiTrivial (N := 2) f = f := by
  ext b; fin_cases b; rfl

private lemma jointPhi_mechOscillon_zero (v A : ℝ) :
    jointPhi 2 v v (mechOscillonPhi v A) 0 = v :=
  jointPhi_zero 2 v v _

@[simp]
private lemma jointPhi_mechOscillon_one (v A : ℝ) :
    jointPhi 2 v v (mechOscillonPhi v A) 1 = v + A :=
  jointPhi_interior (N := 2) v v (mechOscillonPhi v A) 0

@[simp]
private lemma jointPhi_mechOscillon_two (v A : ℝ) :
    jointPhi 2 v v (mechOscillonPhi v A) 2 = v :=
  jointPhi_last (by omega) v v _

private lemma jointPhiDot_const_zero (dA : ℝ) :
    jointPhiDot 2 (fun _ ↦ dA) 0 = 0 :=
  jointPhiDot_zero 2 _

@[simp]
private lemma jointPhiDot_const_one (dA : ℝ) :
    jointPhiDot 2 (fun _ ↦ dA) 1 = dA :=
  jointPhiDot_interior (N := 2) (fun _ ↦ dA) 0

@[simp]
private lemma jointPhiDot_const_two (dA : ℝ) :
    jointPhiDot 2 (fun _ ↦ dA) 2 = 0 :=
  jointPhiDot_last (by omega) _

private lemma segWidth_mechOscillon (R : ℝ) (a : Fin 2) :
    segWidth (mechOscillonX R) a = R / 2 := by
  fin_cases a
  · simp; ring
  · simp

private lemma mechKineticEnergy_mechOscillon_eq {R : ℝ} (hR : R ≠ 0) (v A dR dA : ℝ) :
    mechKineticEnergy v v (mechOscillonX R) (mechOscillonX dR)
      (mechOscillonPhi v A) (fun _ ↦ dA) =
      (1 / 6) * R * dA ^ 2 + (1 / 6) * A * dA * dR + (A ^ 2 / (6 * R)) * dR ^ 2 := by
  rw [mechKineticEnergy_eq_traceForm, Fin.sum_univ_two]
  simp only [segWidth_mechOscillon, segVelTraceA_def, segVelTraceB_def, segSlope_def, segJump_def,
    fin2_zero_castSucc, fin2_zero_succ, fin2_one_castSucc, fin2_one_succ,
    jointPhi_mechOscillon_zero, jointPhi_mechOscillon_one, jointPhi_mechOscillon_two,
    jointPhiDot_const_zero, jointPhiDot_const_one, jointPhiDot_const_two,
    mechOscillonX_zero, mechOscillonX_one, mechOscillonX_two]
  field_simp [hR]
  ring

private lemma mechGradientEnergy_mechOscillon_eq {R : ℝ} (hR : R ≠ 0) (v A : ℝ) :
    mechGradientEnergy v v (mechOscillonX R) (mechOscillonPhi v A) = 2 * A ^ 2 / R := by
  rw [mechGradientEnergy_def, Fin.sum_univ_two]
  simp only [segSlope_def, segJump_def, segWidth_mechOscillon,
    fin2_zero_castSucc, fin2_zero_succ, fin2_one_castSucc, fin2_one_succ,
    jointPhi_mechOscillon_zero, jointPhi_mechOscillon_one, jointPhi_mechOscillon_two]
  field_simp [hR]
  ring

private lemma mechPotentialEnergy_mechOscillon_eq (V Vcal : ℝ → ℝ) (v R A : ℝ) :
    mechPotentialEnergy V Vcal v v (mechOscillonX R) (mechOscillonPhi v A) =
      R * potentialSlopeAvg V Vcal v (v + A) := by
  rw [mechPotentialEnergy_def, Fin.sum_univ_two]
  simp only [segWidth_mechOscillon, fin2_zero_castSucc, fin2_zero_succ,
    fin2_one_castSucc, fin2_one_succ, jointPhi_mechOscillon_zero,
    jointPhi_mechOscillon_one, jointPhi_mechOscillon_two,
    potentialSlopeAvg_comm V Vcal v (v + A)]
  ring

/-- For nonzero amplitude `A ≠ 0`, the potential term `R * potentialSlopeAvg V Vcal v (v + A)`
equals `(R / A) * (Vcal (v + A) - Vcal v)`. -/
theorem mul_potentialSlopeAvg_mechOscillon_of_ne_zero (V Vcal : ℝ → ℝ) (v R : ℝ) {A : ℝ}
    (hA : A ≠ 0) :
    R * potentialSlopeAvg V Vcal v (v + A) = (R / A) * (Vcal (v + A) - Vcal v) := by
  have hne : v + A ≠ v := by intro h; apply hA; linarith
  rw [potentialSlopeAvg_of_ne V Vcal hne]
  have hsub : v + A - v = A := by ring
  rw [hsub]
  ring

/-- Exact reduction of `mechLagrangian` on the symmetric `N = 2` mech-oscillon ansatz for `R ≠ 0`,
together with the explicit secant formula `(R / A) * (Vcal (v + A) - Vcal v)` when `A ≠ 0`. -/
theorem mechLagrangian_mechOscillon_eq (V Vcal : ℝ → ℝ) (v : ℝ) {R : ℝ} (hR : R ≠ 0)
    (A dR dA : ℝ) :
    mechLagrangian V Vcal v v (mechOscillonX R) (mechOscillonX dR)
      (mechOscillonPhi v A) (fun _ ↦ dA) =
      mechOscillonLagrangian V Vcal v R A dR dA ∧
    (A ≠ 0 →
      R * potentialSlopeAvg V Vcal v (v + A) = (R / A) * (Vcal (v + A) - Vcal v)) := by
  refine ⟨?_, fun hA ↦ mul_potentialSlopeAvg_mechOscillon_of_ne_zero V Vcal v R hA⟩
  rw [mechLagrangian_def, mechOscillonLagrangian_def,
    mechKineticEnergy_mechOscillon_eq hR, mechGradientEnergy_mechOscillon_eq hR,
    mechPotentialEnergy_mechOscillon_eq]
  field_simp [hR]
  ring

/-- The total discrete canonical momentum of any symmetric `N = 2` mech-oscillon configuration
vanishes identically (`P_osc = 0`). -/
theorem mechMomentum_mechOscillon_eq_zero (v R A dR dA : ℝ) :
    mechMomentum v v (mechOscillonX R) (mechOscillonX dR)
      (mechOscillonPhi v A) (fun _ ↦ dA) = 0 :=
  mechMomentum_eq_zero_of_reflectSymmetric (N := 2) v
    (reflectX_mechOscillonX R) (reflectX_mechOscillonX dR)
    (reflectPhiTrivial_fin1 _) (reflectPhiTrivial_fin1 _)

private lemma potentialSlopeAvg_phi4_neg_one (A : ℝ) :
    potentialSlopeAvg phi4Potential phi4Primitive (-1) (-1 + A) =
      (2 / 3) * A ^ 2 - (1 / 2) * A ^ 3 + (1 / 10) * A ^ 4 := by
  by_cases hA : A = 0
  · subst hA; simp [phi4Potential_neg_one]
  · have hne : -1 + A ≠ -1 := by intro h; apply hA; linarith
    rw [potentialSlopeAvg_of_ne phi4Potential phi4Primitive hne,
      phi4Primitive_def, phi4Primitive_def]
    have hsub : -1 + A - -1 = A := by ring
    rw [hsub]
    field_simp [hA]
    ring

/-- Explicit polynomial-rational form of `3 * mechOscillonLagrangian` for the double-well `φ⁴`
potential around the vacuum `v = -1` for `R ≠ 0`. -/
theorem three_mul_mechOscillonLagrangian_phi4 {R : ℝ} (hR : R ≠ 0) (A dR dA : ℝ) :
    3 * mechOscillonLagrangian phi4Potential phi4Primitive (-1) R A dR dA =
      (1 / 2) * R * dA ^ 2 + (1 / 2) * A * dA * dR + (A ^ 2 / (2 * R)) * dR ^ 2 -
        6 * A ^ 2 / R - 2 * A ^ 2 * R + (3 / 2) * A ^ 3 * R - (3 / 10) * A ^ 4 * R := by
  rw [mechOscillonLagrangian_def, potentialSlopeAvg_phi4_neg_one]
  field_simp [hR]
  ring

/-- For any `C¹` potential `V` with primitive `Vcal`, vacuum critical point `V v = 0`,
`deriv V v = 0`, and positive width `R₀ > 0`, the flat vacuum configuration `A(t) = 0, R(t) = R₀`
satisfies the full `N = 2` `MechEulerLagrange` equations. -/
theorem mechOscillon_vacuum_is_eom {V Vcal : ℝ → ℝ}
    (hV_c1 : ContDiff ℝ 1 V) (hVcal : ∀ y : ℝ, HasDerivAt Vcal (V y) y)
    {v R₀ : ℝ} (hR₀ : 0 < R₀) (hVv : V v = 0) (hdVv : deriv V v = 0) :
    MechEulerLagrange V Vcal v v
      (fun _ ↦ mechOscillonX R₀) (fun _ ↦ mechOscillonPhi v 0) := by
  have hxd : ∀ s : ℝ,
      (fun j : Fin 3 ↦ deriv (fun _ : ℝ ↦ mechOscillonX R₀ j) s) = 0 :=
    fun s ↦ funext fun j ↦ deriv_const s _
  have hpd : ∀ s : ℝ,
      (fun c : Fin 1 ↦ deriv (fun _ : ℝ ↦ mechOscillonPhi v 0 c) s) = 0 :=
    fun s ↦ funext fun c ↦ deriv_const s _
  have hx_ne : ∀ a : Fin 2, segWidth (mechOscillonX R₀) a ≠ 0 := fun a ↦ by
    rw [segWidth_mechOscillon]; linarith
  have hj_phi : ∀ i : Fin 3, jointPhi 2 v v (mechOscillonPhi v 0) i = v := fun i ↦ by
    fin_cases i
    · exact jointPhi_mechOscillon_zero v 0
    · simp
    · exact jointPhi_mechOscillon_two v 0
  have hj_dot : ∀ i : Fin 3, jointPhiDot 2 (0 : Fin 1 → ℝ) i = 0 := fun i ↦ by
    rw [jointPhiDot_def, jointPhi_def]; split_ifs <;> rfl
  have hVA : ∀ a : Fin 2,
      segVelTraceA v v (mechOscillonX R₀) 0 (mechOscillonPhi v 0) 0 a = 0 := fun a ↦ by
    rw [segVelTraceA_def, hj_dot]; simp
  have hVB : ∀ a : Fin 2,
      segVelTraceB v v (mechOscillonX R₀) 0 (mechOscillonPhi v 0) 0 a = 0 := fun a ↦ by
    rw [segVelTraceB_def, hj_dot]; simp
  have hpX : ∀ i : Fin 3,
      mechJointMomentumX V Vcal v v (mechOscillonX R₀) 0 (mechOscillonPhi v 0) 0 i = 0 :=
    fun i ↦ by rw [mechJointMomentumX_eq_sum]; simp_rw [hVA, hVB]; simp
  have hpPhi : ∀ b : Fin 1,
      mechJointMomentumPhi V Vcal v v (mechOscillonX R₀) 0 (mechOscillonPhi v 0) 0 b = 0 :=
    fun b ↦ by rw [mechJointMomentumPhi_eq_sum]; simp_rw [hVA, hVB]; simp
  have hFX : ∀ i : Fin 3,
      mechJointForceX V Vcal v v (mechOscillonX R₀) 0 (mechOscillonPhi v 0) 0 i = 0 :=
    fun i ↦ by
      rw [mechJointForceX_eq_derivW V Vcal v v hx_ne]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [hj_phi, hj_phi, hj_dot, hj_dot, segLagDerivW_def, potentialSlopeAvg_self, hVv]
      dsimp only [Pi.zero_apply]
      ring
  have hFPhi : ∀ b : Fin 1,
      mechJointForcePhi V Vcal v v (mechOscillonX R₀) 0 (mechOscillonPhi v 0) 0 b = 0 :=
    fun b ↦ by
      rw [mechJointForcePhi_eq_sum hV_c1 hVcal v v hx_ne]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [segLagPhiDeriv_def]
      dsimp only [Pi.zero_apply]
      simp only [hj_dot, hj_phi, segJump_def, sub_self, zero_div, mul_zero, zero_mul,
        neg_zero, add_zero, hdVv, intervalIntegral.integral_zero, ite_self]
  refine ⟨fun t i ↦ ?_, fun t b ↦ ?_⟩
  · simp_rw [hxd, hpd, hpX i, hFX i]; exact hasDerivAt_const t 0
  · simp_rw [hxd, hpd, hpPhi b, hFPhi b]; exact hasDerivAt_const t 0

/-- In the double-well `φ⁴` model around `v = -1`, the flat vacuum configuration
`A(t) = 0, R(t) = R₀` satisfies `MechEulerLagrange` for every `R₀ > 0`. -/
theorem mechOscillon_vacuum_phi4_neg_one_is_eom {R₀ : ℝ} (hR₀ : 0 < R₀) :
    MechEulerLagrange phi4Potential phi4Primitive (-1) (-1)
      (fun _ ↦ mechOscillonX R₀) (fun _ ↦ mechOscillonPhi (-1) 0) := by
  have hV_c1 : ContDiff ℝ 1 phi4Potential := by
    rw [show phi4Potential = fun φ : ℝ ↦ (1 / 2 : ℝ) * (1 - φ ^ 2) ^ 2 from
      funext phi4Potential_def]
    fun_prop
  exact mechOscillon_vacuum_is_eom hV_c1 hasDerivAt_phi4Primitive hR₀
    phi4Potential_neg_one deriv_phi4Potential_neg_one

end MechOscillonAnsatz

/-! ### 3. Exponential Coordinates `R = exp b, A = exp a`, ODE Equivalence & Coercivity -/

section ExponentialCoordinates

/-- Mech-oscillon energy `E_osc` in exponential coordinates `R = exp b, A = exp a` for the
double-well `φ⁴` potential around `v = -1`. -/
def mechOscillonExpEnergyPhi4 (a b da db : ℝ) : ℝ :=
  (1 / 6) * Real.exp (2 * a + b) * (da ^ 2 + da * db + db ^ 2 + 4) +
    2 * Real.exp (2 * a - b) + (1 / 10) * Real.exp (4 * a + b) -
    (1 / 2) * Real.exp (3 * a + b)

/-- Definitional unfolding lemma for `mechOscillonExpEnergyPhi4`. -/
theorem mechOscillonExpEnergyPhi4_def (a b da db : ℝ) :
    mechOscillonExpEnergyPhi4 a b da db =
      (1 / 6) * Real.exp (2 * a + b) * (da ^ 2 + da * db + db ^ 2 + 4) +
        2 * Real.exp (2 * a - b) + (1 / 10) * Real.exp (4 * a + b) -
        (1 / 2) * Real.exp (3 * a + b) := rfl

private lemma exp_two_mul (z : ℝ) : Real.exp (2 * z) = Real.exp z ^ 2 := by
  have h : (2 : ℝ) * z = z + z := by ring
  rw [h, Real.exp_add, sq]

private lemma exp_three_mul (z : ℝ) : Real.exp (3 * z) = Real.exp z ^ 3 := by
  have h : (3 : ℝ) * z = 2 * z + z := by ring
  rw [h, Real.exp_add, exp_two_mul]; ring

private lemma exp_four_mul (z : ℝ) : Real.exp (4 * z) = Real.exp z ^ 4 := by
  have h : (4 : ℝ) * z = 2 * z + 2 * z := by ring
  rw [h, Real.exp_add, exp_two_mul]; ring

private lemma hasDerivAt_exp_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Real.exp (f s)) (Real.exp (f t) * f') t :=
  (Real.hasDerivAt_exp (f t)).comp t hf

/-- Exact equality between the discrete mechanical energy `mechEnergy` on the `φ⁴` mech-oscillon
in exponential coordinates `R = exp b, A = exp a` and `mechOscillonExpEnergyPhi4`. -/
theorem mechEnergy_mechOscillon_exp_phi4_eq (a b da db : ℝ) :
    let R := Real.exp b
    let A := Real.exp a
    let dR := Real.exp b * db
    let dA := Real.exp a * da
    mechEnergy phi4Potential phi4Primitive (-1) (-1)
      (mechOscillonX R) (mechOscillonX dR)
      (mechOscillonPhi (-1) A) (fun _ ↦ dA) =
      mechOscillonExpEnergyPhi4 a b da db := by
  intro R A dR dA
  have hR : R ≠ 0 := Real.exp_ne_zero b
  rw [mechEnergy_def, mechKineticEnergy_mechOscillon_eq hR,
    mechGradientEnergy_mechOscillon_eq hR, mechPotentialEnergy_mechOscillon_eq,
    potentialSlopeAvg_phi4_neg_one, mechOscillonExpEnergyPhi4_def]
  dsimp only [R, A, dR, dA]
  rw [Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_add,
    exp_two_mul, exp_three_mul, exp_four_mul]
  field_simp [hR]
  ring

/-- Reduced Euler–Lagrange equations of motion for `(R(t), A(t))` generated by the symmetric
`N = 2` mech-oscillon Lagrangian `mechOscillonLagrangian V Vcal v`. -/
def MechOscillonReducedEL (V Vcal : ℝ → ℝ) (v : ℝ) (R A : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt
      (fun s ↦ deriv (fun u ↦
        mechOscillonLagrangian V Vcal v (R s) (A s) u (deriv A s)) (deriv R s))
      (deriv (fun u ↦
        mechOscillonLagrangian V Vcal v u (A t) (deriv R t) (deriv A t)) (R t)) t ∧
    HasDerivAt
      (fun s ↦ deriv (fun u ↦
        mechOscillonLagrangian V Vcal v (R s) (A s) (deriv R s) u) (deriv A s))
      (deriv (fun u ↦
        mechOscillonLagrangian V Vcal v (R t) u (deriv R t) (deriv A t)) (A t)) t

/-- Definitional unfolding lemma for `MechOscillonReducedEL`. -/
theorem MechOscillonReducedEL_def (V Vcal : ℝ → ℝ) (v : ℝ) (R A : ℝ → ℝ) :
    MechOscillonReducedEL V Vcal v R A =
      ∀ t : ℝ,
        HasDerivAt
          (fun s ↦ deriv (fun u ↦
            mechOscillonLagrangian V Vcal v (R s) (A s) u (deriv A s)) (deriv R s))
          (deriv (fun u ↦
            mechOscillonLagrangian V Vcal v u (A t) (deriv R t) (deriv A t)) (R t)) t ∧
        HasDerivAt
          (fun s ↦ deriv (fun u ↦
            mechOscillonLagrangian V Vcal v (R s) (A s) (deriv R s) u) (deriv A s))
          (deriv (fun u ↦
            mechOscillonLagrangian V Vcal v (R t) u (deriv R t) (deriv A t)) (A t)) t := rfl

/-- Logical equivalence unfolding `MechOscillonReducedEL`. -/
@[simp]
theorem MechOscillonReducedEL_iff (V Vcal : ℝ → ℝ) (v : ℝ) (R A : ℝ → ℝ) :
    MechOscillonReducedEL V Vcal v R A ↔
      ∀ t : ℝ,
        HasDerivAt
          (fun s ↦ deriv (fun u ↦
            mechOscillonLagrangian V Vcal v (R s) (A s) u (deriv A s)) (deriv R s))
          (deriv (fun u ↦
            mechOscillonLagrangian V Vcal v u (A t) (deriv R t) (deriv A t)) (R t)) t ∧
        HasDerivAt
          (fun s ↦ deriv (fun u ↦
            mechOscillonLagrangian V Vcal v (R s) (A s) (deriv R s) u) (deriv A s))
          (deriv (fun u ↦
            mechOscillonLagrangian V Vcal v (R t) u (deriv R t) (deriv A t)) (A t)) t := Iff.rfl

/-- Second-order ODE system in exponential coordinates `R(t) = exp(b(t)), A(t) = exp(a(t))`
for the symmetric `N = 2` mech-oscillon in the double-well `φ⁴` model around `v = -1`. -/
def MechOscillonExpODEPhi4 (a b : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt a (deriv a t) t ∧
    HasDerivAt b (deriv b t) t ∧
    HasDerivAt (deriv a)
      (deriv b t ^ 2 - deriv a t ^ 2 + 5 * Real.exp (a t) -
        (7 / 5) * Real.exp (2 * a t) - 20 * Real.exp (-2 * b t) - 4) t ∧
    HasDerivAt (deriv b)
      (-2 * deriv a t * deriv b t - deriv b t ^ 2 - Real.exp (a t) +
        (2 / 5) * Real.exp (2 * a t) + 16 * Real.exp (-2 * b t)) t

/-- Definitional unfolding lemma for `MechOscillonExpODEPhi4`. -/
theorem MechOscillonExpODEPhi4_def (a b : ℝ → ℝ) :
    MechOscillonExpODEPhi4 a b =
      ∀ t : ℝ,
        HasDerivAt a (deriv a t) t ∧
        HasDerivAt b (deriv b t) t ∧
        HasDerivAt (deriv a)
          (deriv b t ^ 2 - deriv a t ^ 2 + 5 * Real.exp (a t) -
            (7 / 5) * Real.exp (2 * a t) - 20 * Real.exp (-2 * b t) - 4) t ∧
        HasDerivAt (deriv b)
          (-2 * deriv a t * deriv b t - deriv b t ^ 2 - Real.exp (a t) +
            (2 / 5) * Real.exp (2 * a t) + 16 * Real.exp (-2 * b t)) t := rfl

/-- Logical equivalence unfolding `MechOscillonExpODEPhi4`. -/
@[simp]
theorem MechOscillonExpODEPhi4_iff (a b : ℝ → ℝ) :
    MechOscillonExpODEPhi4 a b ↔
      ∀ t : ℝ,
        HasDerivAt a (deriv a t) t ∧
        HasDerivAt b (deriv b t) t ∧
        HasDerivAt (deriv a)
          (deriv b t ^ 2 - deriv a t ^ 2 + 5 * Real.exp (a t) -
            (7 / 5) * Real.exp (2 * a t) - 20 * Real.exp (-2 * b t) - 4) t ∧
        HasDerivAt (deriv b)
          (-2 * deriv a t * deriv b t - deriv b t ^ 2 - Real.exp (a t) +
            (2 / 5) * Real.exp (2 * a t) + 16 * Real.exp (-2 * b t)) t := Iff.rfl

private lemma deriv_mechOscillonLagrangian_dR (V Vcal : ℝ → ℝ) (v R A dR dA : ℝ) :
    deriv (fun u ↦ mechOscillonLagrangian V Vcal v R A u dA) dR =
      (1 / 6) * A * dA + (A ^ 2 / (3 * R)) * dR := by
  have hd : HasDerivAt (fun u ↦ mechOscillonLagrangian V Vcal v R A u dA)
      ((1 / 6) * A * dA + (A ^ 2 / (3 * R)) * dR) dR := by
    simp_rw [mechOscillonLagrangian_def]
    have h1 := (hasDerivAt_const dR ((1 / 6) * R * dA ^ 2)).add
      ((hasDerivAt_id dR).const_mul ((1 / 6) * A * dA))
    have h2 := ((hasDerivAt_pow 2 dR).sub (hasDerivAt_const dR 12)).const_mul (A ^ 2 / (6 * R))
    exact ((h1.add h2).sub_const _).congr_deriv (by ring)
  exact hd.deriv

private lemma deriv_mechOscillonLagrangian_R (V Vcal : ℝ → ℝ) (v : ℝ) {R : ℝ} (hR : R ≠ 0)
    (A dR dA : ℝ) :
    deriv (fun u ↦ mechOscillonLagrangian V Vcal v u A dR dA) R =
      (1 / 6) * dA ^ 2 - (A ^ 2 / (6 * R ^ 2)) * (dR ^ 2 - 12) -
        potentialSlopeAvg V Vcal v (v + A) := by
  have hd : HasDerivAt (fun u ↦ mechOscillonLagrangian V Vcal v u A dR dA)
      ((1 / 6) * dA ^ 2 - (A ^ 2 / (6 * R ^ 2)) * (dR ^ 2 - 12) -
        potentialSlopeAvg V Vcal v (v + A)) R := by
    have hfun : (fun u : ℝ ↦ mechOscillonLagrangian V Vcal v u A dR dA) =
        fun u : ℝ ↦ (1 / 6 * dA ^ 2 - potentialSlopeAvg V Vcal v (v + A)) * u +
          (1 / 6 * A * dA * dR) + (A ^ 2 * (dR ^ 2 - 12) / 6) * u⁻¹ := by
      ext u; rw [mechOscillonLagrangian_def]; ring
    rw [hfun]
    have h1 := (hasDerivAt_id R).const_mul (1 / 6 * dA ^ 2 - potentialSlopeAvg V Vcal v (v + A))
    have h3 := (hasDerivAt_inv hR).const_mul (A ^ 2 * (dR ^ 2 - 12) / 6)
    refine ((h1.add_const _).add h3).congr_deriv ?_
    field_simp [hR]; ring
  exact hd.deriv

private lemma deriv_mechOscillonLagrangian_dA (V Vcal : ℝ → ℝ) (v R A dR dA : ℝ) :
    deriv (fun u ↦ mechOscillonLagrangian V Vcal v R A dR u) dA =
      (1 / 3) * R * dA + (1 / 6) * A * dR := by
  have hd : HasDerivAt (fun u ↦ mechOscillonLagrangian V Vcal v R A dR u)
      ((1 / 3) * R * dA + (1 / 6) * A * dR) dA := by
    simp_rw [mechOscillonLagrangian_def]
    have h1 := (hasDerivAt_pow 2 dA).const_mul ((1 / 6) * R)
    have h2 := ((hasDerivAt_id dA).const_mul ((1 / 6) * A)).mul_const dR
    exact (((h1.add h2).add_const _).sub_const _).congr_deriv (by ring)
  exact hd.deriv

private lemma deriv_mechOscillonLagrangian_phi4_A {R : ℝ} (hR : R ≠ 0) (A dR dA : ℝ) :
    deriv (fun u ↦ mechOscillonLagrangian phi4Potential phi4Primitive (-1) R u dR dA) A =
      (1 / 6) * dA * dR + (A / (3 * R)) * dR ^ 2 - 4 * A / R -
        (4 / 3) * A * R + (3 / 2) * A ^ 2 * R - (2 / 5) * A ^ 3 * R := by
  have hfun : (fun u ↦ mechOscillonLagrangian phi4Potential phi4Primitive (-1) R u dR dA) =
      fun u : ℝ ↦ (1 / 6) * R * dA ^ 2 + ((1 / 6) * dA * dR) * u +
        ((dR ^ 2 / (6 * R)) - 2 / R - (2 / 3) * R) * u ^ 2 +
        ((1 / 2) * R) * u ^ 3 - ((1 / 10) * R) * u ^ 4 := by
    ext u
    have h3 := three_mul_mechOscillonLagrangian_phi4 hR u dR dA
    linear_combination (1 / 3 : ℝ) * h3
  rw [hfun]
  have h1 := (hasDerivAt_id A).const_mul ((1 / 6) * dA * dR)
  have h2 := (hasDerivAt_pow 2 A).const_mul ((dR ^ 2 / (6 * R)) - 2 / R - (2 / 3) * R)
  have h3 := (hasDerivAt_pow 3 A).const_mul ((1 / 2) * R)
  have h4 := (hasDerivAt_pow 4 A).const_mul ((1 / 10) * R)
  refine (((((hasDerivAt_const A ((1 / 6) * R * dA ^ 2)).add h1).add h2).add h3).sub
    h4).deriv.trans ?_
  ring

private lemma mechJointMomentumX_mechOscillon_one (V Vcal : ℝ → ℝ) (v R A dR dA : ℝ) :
    mechJointMomentumX V Vcal v v (mechOscillonX R) (mechOscillonX dR)
      (mechOscillonPhi v A) (fun _ ↦ dA) 1 = 0 := by
  have h := mechJointMomentumX_reflectTrivial (N := 2) V Vcal v
    (mechOscillonX R) (mechOscillonX dR) (mechOscillonPhi v A) (fun _ ↦ dA) 1
  rw [reflectX_mechOscillonX, reflectX_mechOscillonX,
    reflectPhiTrivial_fin1, reflectPhiTrivial_fin1] at h
  have hrev : Fin.rev (1 : Fin 3) = 1 := rfl
  rw [hrev] at h; linarith

private lemma mechJointForceX_mechOscillon_one (V Vcal : ℝ → ℝ) (v R A dR dA : ℝ) :
    mechJointForceX V Vcal v v (mechOscillonX R) (mechOscillonX dR)
      (mechOscillonPhi v A) (fun _ ↦ dA) 1 = 0 := by
  have h := mechJointForceX_reflectTrivial (N := 2) V Vcal v
    (mechOscillonX R) (mechOscillonX dR) (mechOscillonPhi v A) (fun _ ↦ dA) 1
  rw [reflectX_mechOscillonX, reflectX_mechOscillonX,
    reflectPhiTrivial_fin1, reflectPhiTrivial_fin1] at h
  have hrev : Fin.rev (1 : Fin 3) = 1 := rfl
  rw [hrev] at h; linarith

private lemma mechJointMomentumX_mechOscillon_two (V Vcal : ℝ → ℝ) (v : ℝ) {R : ℝ} (hR : R ≠ 0)
    (A dR dA : ℝ) :
    mechJointMomentumX V Vcal v v (mechOscillonX R) (mechOscillonX dR)
      (mechOscillonPhi v A) (fun _ ↦ dA) 2 =
      (1 / 6) * A * dA + (A ^ 2 / (3 * R)) * dR := by
  rw [mechJointMomentumX_eq_sum, Fin.sum_univ_two]
  simp only [fin2_zero_castSucc, fin2_zero_succ, fin2_one_castSucc, fin2_one_succ,
    segWidth_mechOscillon, segSlope_def, segJump_def, segVelTraceA_def, segVelTraceB_def,
    jointPhi_mechOscillon_zero, jointPhi_mechOscillon_one, jointPhi_mechOscillon_two,
    jointPhiDot_const_zero, jointPhiDot_const_one, jointPhiDot_const_two,
    mechOscillonX_zero, mechOscillonX_one, mechOscillonX_two]
  have h02 : ((0 : Fin 3) = 2) = False := by decide
  have h12 : ((1 : Fin 3) = 2) = False := by decide
  simp only [h02, h12, ↓reduceIte, zero_mul, one_mul, add_zero, mul_zero, zero_add]
  field_simp [hR]; ring

private lemma mechJointMomentumX_mechOscillon_zero (V Vcal : ℝ → ℝ) (v : ℝ) {R : ℝ} (hR : R ≠ 0)
    (A dR dA : ℝ) :
    mechJointMomentumX V Vcal v v (mechOscillonX R) (mechOscillonX dR)
      (mechOscillonPhi v A) (fun _ ↦ dA) 0 =
      -((1 / 6) * A * dA + (A ^ 2 / (3 * R)) * dR) := by
  have h := mechJointMomentumX_reflectTrivial (N := 2) V Vcal v
    (mechOscillonX R) (mechOscillonX dR) (mechOscillonPhi v A) (fun _ ↦ dA) 0
  rw [reflectX_mechOscillonX, reflectX_mechOscillonX,
    reflectPhiTrivial_fin1, reflectPhiTrivial_fin1] at h
  have hrev : Fin.rev (0 : Fin 3) = 2 := rfl
  rw [hrev, mechJointMomentumX_mechOscillon_two V Vcal v hR] at h
  exact h

private lemma mechJointForceX_mechOscillon_two (V Vcal : ℝ → ℝ) (v : ℝ) {R : ℝ} (hR : R ≠ 0)
    (A dR dA : ℝ) :
    mechJointForceX V Vcal v v (mechOscillonX R) (mechOscillonX dR)
      (mechOscillonPhi v A) (fun _ ↦ dA) 2 =
      (1 / 6) * dA ^ 2 - (A ^ 2 / (6 * R ^ 2)) * (dR ^ 2 - 12) -
        potentialSlopeAvg V Vcal v (v + A) := by
  have hx_ne : ∀ a : Fin 2, segWidth (mechOscillonX R) a ≠ 0 := fun a ↦ by
    rw [segWidth_mechOscillon]; exact div_ne_zero hR two_ne_zero
  rw [mechJointForceX_eq_derivW V Vcal v v hx_ne, Fin.sum_univ_two]
  simp only [fin2_zero_castSucc, fin2_zero_succ, fin2_one_castSucc, fin2_one_succ,
    segWidth_mechOscillon, mechOscillonX_zero, mechOscillonX_one, mechOscillonX_two,
    jointPhiDot_const_zero, jointPhiDot_const_one, jointPhiDot_const_two,
    jointPhi_mechOscillon_zero, jointPhi_mechOscillon_one, jointPhi_mechOscillon_two]
  have h02 : ((0 : Fin 3) = 2) = False := by decide
  have h12 : ((1 : Fin 3) = 2) = False := by decide
  simp only [h02, h12, ↓reduceIte, sub_self, zero_mul, sub_zero, one_mul, zero_add]
  rw [segLagDerivW_def, potentialSlopeAvg_comm V Vcal v (v + A)]
  field_simp [hR]; ring

private lemma mechJointForceX_mechOscillon_zero (V Vcal : ℝ → ℝ) (v : ℝ) {R : ℝ} (hR : R ≠ 0)
    (A dR dA : ℝ) :
    mechJointForceX V Vcal v v (mechOscillonX R) (mechOscillonX dR)
      (mechOscillonPhi v A) (fun _ ↦ dA) 0 =
      -((1 / 6) * dA ^ 2 - (A ^ 2 / (6 * R ^ 2)) * (dR ^ 2 - 12) -
        potentialSlopeAvg V Vcal v (v + A)) := by
  have h := mechJointForceX_reflectTrivial (N := 2) V Vcal v
    (mechOscillonX R) (mechOscillonX dR) (mechOscillonPhi v A) (fun _ ↦ dA) 0
  rw [reflectX_mechOscillonX, reflectX_mechOscillonX,
    reflectPhiTrivial_fin1, reflectPhiTrivial_fin1] at h
  have hrev : Fin.rev (0 : Fin 3) = 2 := rfl
  rw [hrev, mechJointForceX_mechOscillon_two V Vcal v hR] at h
  exact h

private lemma mechJointMomentumPhi_mechOscillon_zero (V Vcal : ℝ → ℝ) (v : ℝ) {R : ℝ}
    (hR : R ≠ 0) (A dR dA : ℝ) :
    mechJointMomentumPhi V Vcal v v (mechOscillonX R) (mechOscillonX dR)
      (mechOscillonPhi v A) (fun _ ↦ dA) 0 =
      deriv (fun u ↦ mechOscillonLagrangian V Vcal v R A dR u) dA := by
  rw [mechJointMomentumPhi_def]
  congr 1; ext u
  have hupd : Function.update (fun _ : Fin 1 ↦ dA) 0 u = fun _ ↦ u := by
    ext c; rw [Subsingleton.elim c 0]; simp
  rw [hupd, (mechLagrangian_mechOscillon_eq V Vcal v hR A dR u).1]

private lemma mechJointForcePhi_mechOscillon_zero (V Vcal : ℝ → ℝ) (v : ℝ) {R : ℝ}
    (hR : R ≠ 0) (A dR dA : ℝ) :
    mechJointForcePhi V Vcal v v (mechOscillonX R) (mechOscillonX dR)
      (mechOscillonPhi v A) (fun _ ↦ dA) 0 =
      deriv (fun u ↦ mechOscillonLagrangian V Vcal v R u dR dA) A := by
  rw [mechJointForcePhi_def, mechOscillonPhi_zero]
  let g : ℝ → ℝ := fun u ↦ mechOscillonLagrangian V Vcal v R u dR dA
  have hfun : (fun u : ℝ ↦ mechLagrangian V Vcal v v (mechOscillonX R) (mechOscillonX dR)
      (Function.update (mechOscillonPhi v A) 0 u) (fun _ ↦ dA)) =
      fun x : ℝ ↦ g (x - v) := by
    ext u
    have hupd : Function.update (mechOscillonPhi v A) 0 u = mechOscillonPhi v (u - v) := by
      ext c; rw [Subsingleton.elim c 0]; simp [mechOscillonPhi_def]
    rw [hupd, (mechLagrangian_mechOscillon_eq V Vcal v hR (u - v) dR dA).1]
  rw [hfun, deriv_comp_sub_const g v (v + A)]
  have hsub : v + A - v = A := by ring
  rw [hsub]

/-- For any differentiable `(R, A)` with `R(t) ≠ 0`, the reduced Euler–Lagrange system
`MechOscillonReducedEL V Vcal v R A` is equivalent to the full `N = 2` `MechEulerLagrange`
system on the symmetric mech-oscillon ansatz. -/
theorem mechOscillonReducedEL_iff_mechEulerLagrange (V Vcal : ℝ → ℝ) (v : ℝ)
    {R A : ℝ → ℝ} (hR_diff : Differentiable ℝ R) (hA_diff : Differentiable ℝ A)
    (hR_ne : ∀ t : ℝ, R t ≠ 0) :
    MechOscillonReducedEL V Vcal v R A ↔
      MechEulerLagrange V Vcal v v
        (fun t ↦ mechOscillonX (R t)) (fun t ↦ mechOscillonPhi v (A t)) := by
  have hxd : ∀ s : ℝ,
      (fun j : Fin 3 ↦ deriv (fun τ ↦ mechOscillonX (R τ) j) s) =
        mechOscillonX (deriv R s) := fun s ↦ by
    ext j; fin_cases j
    · change deriv (fun τ ↦ -R τ / 2) s = -deriv R s / 2
      exact (((hR_diff s).hasDerivAt.neg.div_const 2).congr_deriv (by ring)).deriv
    · exact deriv_const s 0
    · change deriv (fun τ ↦ R τ / 2) s = deriv R s / 2
      exact (((hR_diff s).hasDerivAt.div_const 2).congr_deriv (by ring)).deriv
  have hpd : ∀ s : ℝ,
      (fun c : Fin 1 ↦ deriv (fun τ ↦ mechOscillonPhi v (A τ) c) s) =
        fun _ ↦ deriv A s := fun s ↦ by
    ext c; fin_cases c
    change deriv (fun τ ↦ v + A τ) s = deriv A s
    exact (((hA_diff s).hasDerivAt.const_add v).congr_deriv (by ring)).deriv
  rw [MechOscillonReducedEL_def]
  constructor
  · intro hred
    refine ⟨fun t i ↦ ?_, fun t b ↦ ?_⟩
    · simp_rw [hxd, hpd]
      have hR_el := (hred t).1
      simp_rw [deriv_mechOscillonLagrangian_dR,
        deriv_mechOscillonLagrangian_R V Vcal v (hR_ne t)] at hR_el
      fin_cases i
      · change HasDerivAt
          (fun s ↦ mechJointMomentumX V Vcal v v (mechOscillonX (R s))
            (mechOscillonX (deriv R s)) (mechOscillonPhi v (A s)) (fun _ ↦ deriv A s) 0)
          (mechJointForceX V Vcal v v (mechOscillonX (R t))
            (mechOscillonX (deriv R t)) (mechOscillonPhi v (A t)) (fun _ ↦ deriv A t) 0) t
        simp_rw [mechJointMomentumX_mechOscillon_zero V Vcal v (hR_ne _) _ _ _,
          mechJointForceX_mechOscillon_zero V Vcal v (hR_ne t)]
        exact hR_el.neg
      · change HasDerivAt
          (fun s ↦ mechJointMomentumX V Vcal v v (mechOscillonX (R s))
            (mechOscillonX (deriv R s)) (mechOscillonPhi v (A s)) (fun _ ↦ deriv A s) 1)
          (mechJointForceX V Vcal v v (mechOscillonX (R t))
            (mechOscillonX (deriv R t)) (mechOscillonPhi v (A t)) (fun _ ↦ deriv A t) 1) t
        simp_rw [mechJointMomentumX_mechOscillon_one, mechJointForceX_mechOscillon_one]
        exact hasDerivAt_const t 0
      · change HasDerivAt
          (fun s ↦ mechJointMomentumX V Vcal v v (mechOscillonX (R s))
            (mechOscillonX (deriv R s)) (mechOscillonPhi v (A s)) (fun _ ↦ deriv A s) 2)
          (mechJointForceX V Vcal v v (mechOscillonX (R t))
            (mechOscillonX (deriv R t)) (mechOscillonPhi v (A t)) (fun _ ↦ deriv A t) 2) t
        simp_rw [mechJointMomentumX_mechOscillon_two V Vcal v (hR_ne _) _ _ _,
          mechJointForceX_mechOscillon_two V Vcal v (hR_ne t)]
        exact hR_el
    · fin_cases b
      simp_rw [hxd, hpd]
      change HasDerivAt
        (fun s ↦ mechJointMomentumPhi V Vcal v v (mechOscillonX (R s))
          (mechOscillonX (deriv R s)) (mechOscillonPhi v (A s)) (fun _ ↦ deriv A s) 0)
        (mechJointForcePhi V Vcal v v (mechOscillonX (R t))
          (mechOscillonX (deriv R t)) (mechOscillonPhi v (A t)) (fun _ ↦ deriv A t) 0) t
      simp_rw [mechJointMomentumPhi_mechOscillon_zero V Vcal v (hR_ne _) _ _ _,
        mechJointForcePhi_mechOscillon_zero V Vcal v (hR_ne t)]
      exact (hred t).2
  · intro heom t
    refine ⟨?_, ?_⟩
    · have h2 := heom.1 t 2
      simp_rw [hxd, hpd, mechJointMomentumX_mechOscillon_two V Vcal v (hR_ne _) _ _ _,
        mechJointForceX_mechOscillon_two V Vcal v (hR_ne t)] at h2
      simp_rw [deriv_mechOscillonLagrangian_dR,
        deriv_mechOscillonLagrangian_R V Vcal v (hR_ne t)]
      exact h2
    · have hb := heom.2 t 0
      simp_rw [hxd, hpd, mechJointMomentumPhi_mechOscillon_zero V Vcal v (hR_ne _) _ _ _,
        mechJointForcePhi_mechOscillon_zero V Vcal v (hR_ne t)] at hb
      exact hb

/-- Equivalence between the exponential-coordinate ODE system `MechOscillonExpODEPhi4 a b`,
the reduced `(R, A)` Euler–Lagrange equations for `mechOscillonLagrangian` in the `φ⁴` model,
and the full `N = 2` `MechEulerLagrange` system on `R(t) = exp(b(t)), A(t) = exp(a(t))`. -/
theorem mechOscillonExpODEPhi4_iff_eulerLagrange {a b : ℝ → ℝ}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) :
    let R : ℝ → ℝ := fun t ↦ Real.exp (b t)
    let A : ℝ → ℝ := fun t ↦ Real.exp (a t)
    (MechOscillonExpODEPhi4 a b ↔
      MechOscillonReducedEL phi4Potential phi4Primitive (-1) R A) ∧
    (MechOscillonExpODEPhi4 a b ↔
      MechEulerLagrange phi4Potential phi4Primitive (-1) (-1)
        (fun t ↦ mechOscillonX (R t)) (fun t ↦ mechOscillonPhi (-1) (A t))) := by
  intro R A
  have hR_hd : ∀ s : ℝ, HasDerivAt R (Real.exp (b s) * deriv b s) s := fun s ↦
    hasDerivAt_exp_comp (hb s).hasDerivAt
  have hA_hd : ∀ s : ℝ, HasDerivAt A (Real.exp (a s) * deriv a s) s := fun s ↦
    hasDerivAt_exp_comp (ha s).hasDerivAt
  have hdR : ∀ s : ℝ, deriv R s = Real.exp (b s) * deriv b s := fun s ↦ (hR_hd s).deriv
  have hdA : ∀ s : ℝ, deriv A s = Real.exp (a s) * deriv a s := fun s ↦ (hA_hd s).deriv
  have hR_diff : Differentiable ℝ R := fun s ↦ (hR_hd s).differentiableAt
  have hA_diff : Differentiable ℝ A := fun s ↦ (hA_hd s).differentiableAt
  have hR_ne : ∀ s : ℝ, R s ≠ 0 := fun s ↦ Real.exp_ne_zero (b s)
  have hred_iff :
      MechOscillonExpODEPhi4 a b ↔
        MechOscillonReducedEL phi4Potential phi4Primitive (-1) R A := by
    rw [MechOscillonExpODEPhi4_def, MechOscillonReducedEL_def]
    have hPR_eq : ∀ s : ℝ,
        deriv (fun u ↦
          mechOscillonLagrangian phi4Potential phi4Primitive (-1) (R s) (A s) u (deriv A s))
          (deriv R s) =
          (1 / 6) * Real.exp (2 * a s) * (deriv a s + 2 * deriv b s) := fun s ↦ by
      rw [deriv_mechOscillonLagrangian_dR, hdR s, hdA s]
      dsimp only [R, A]; rw [exp_two_mul]
      field_simp [Real.exp_ne_zero (b s)]; ring
    have hPA_eq : ∀ s : ℝ,
        deriv (fun u ↦
          mechOscillonLagrangian phi4Potential phi4Primitive (-1) (R s) (A s) (deriv R s) u)
          (deriv A s) =
          (1 / 6) * Real.exp (a s + b s) * (2 * deriv a s + deriv b s) := fun s ↦ by
      rw [deriv_mechOscillonLagrangian_dA, hdR s, hdA s]
      dsimp only [R, A]; rw [Real.exp_add]; ring
    have hFR_eq : ∀ t : ℝ,
        deriv (fun u ↦
          mechOscillonLagrangian phi4Potential phi4Primitive (-1) u (A t) (deriv R t) (deriv A t))
          (R t) =
          Real.exp (2 * a t) *
            ((1 / 6) * deriv a t ^ 2 - (1 / 6) * deriv b t ^ 2 +
              2 * Real.exp (-2 * b t) - 2 / 3 + (1 / 2) * Real.exp (a t) -
              (1 / 10) * Real.exp (2 * a t)) := fun t ↦ by
      rw [deriv_mechOscillonLagrangian_R phi4Potential phi4Primitive (-1) (hR_ne t),
        potentialSlopeAvg_phi4_neg_one, hdR t, hdA t]
      dsimp only [R, A]
      have heb : Real.exp (b t) ≠ 0 := Real.exp_ne_zero (b t)
      have hemb : Real.exp (-2 * b t) = 1 / Real.exp (b t) ^ 2 := by
        have hneg : -2 * b t = -(2 * b t) := by ring
        rw [hneg, Real.exp_neg, exp_two_mul, one_div]
      rw [exp_two_mul, hemb]; field_simp [heb]; ring
    have hFA_eq : ∀ t : ℝ,
        deriv (fun u ↦
          mechOscillonLagrangian phi4Potential phi4Primitive (-1) (R t) u (deriv R t) (deriv A t))
          (A t) =
          Real.exp (a t + b t) *
            ((1 / 6) * deriv a t * deriv b t + (1 / 3) * deriv b t ^ 2 -
              4 * Real.exp (-2 * b t) - 4 / 3 + (3 / 2) * Real.exp (a t) -
              (2 / 5) * Real.exp (2 * a t)) := fun t ↦ by
      rw [deriv_mechOscillonLagrangian_phi4_A (hR_ne t), hdR t, hdA t]
      dsimp only [R, A]
      have heb : Real.exp (b t) ≠ 0 := Real.exp_ne_zero (b t)
      have hemb : Real.exp (-2 * b t) = 1 / Real.exp (b t) ^ 2 := by
        have hneg : -2 * b t = -(2 * b t) := by ring
        rw [hneg, Real.exp_neg, exp_two_mul, one_div]
      rw [Real.exp_add, exp_two_mul, hemb]; field_simp [heb]
    constructor
    · intro hode t
      obtain ⟨hda, hdb, hdda, hddb⟩ := hode t
      refine ⟨?_, ?_⟩
      · simp_rw [hPR_eq, hFR_eq]
        have he2a := (hasDerivAt_exp_comp (hda.const_mul 2)).const_mul (1 / 6 : ℝ)
        have hu2 := hdda.add (hddb.const_mul 2)
        refine (he2a.mul hu2).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
        dsimp only [Pi.add_apply]
        ring
      · simp_rw [hPA_eq, hFA_eq]
        have heab := (hasDerivAt_exp_comp (hda.add hdb)).const_mul (1 / 6 : ℝ)
        have hu1 := (hdda.const_mul 2).add hddb
        refine (heab.mul hu1).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
        dsimp only [Pi.add_apply]
        ring
    · intro hred t
      have hda : HasDerivAt a (deriv a t) t := (ha t).hasDerivAt
      have hdb : HasDerivAt b (deriv b t) t := (hb t).hasDerivAt
      have hPR := (hred t).1
      have hPA := (hred t).2
      simp_rw [hPR_eq, hFR_eq] at hPR
      simp_rw [hPA_eq, hFA_eq] at hPA
      have he_m2a := (hasDerivAt_exp_comp (hda.const_mul 2).neg).const_mul (6 : ℝ)
      have he_mab := (hasDerivAt_exp_comp (hda.add hdb).neg).const_mul (6 : ℝ)
      have hu2 : HasDerivAt (fun s ↦ deriv a s + 2 * deriv b s)
          (-deriv a t ^ 2 - 4 * deriv a t * deriv b t - deriv b t ^ 2 +
            3 * Real.exp (a t) - (3 / 5) * Real.exp (2 * a t) +
            12 * Real.exp (-2 * b t) - 4) t := by
        refine ((he_m2a.mul hPR).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          dsimp only [Pi.mul_apply, Pi.neg_apply, Pi.add_apply]
          have h1 : Real.exp (-(2 * a s)) * Real.exp (2 * a s) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          linear_combination -(deriv a s + 2 * deriv b s) * h1)).congr_deriv ?_
        dsimp only [Pi.neg_apply, Pi.add_apply]
        have h1 : Real.exp (-(2 * a t)) * Real.exp (2 * a t) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        linear_combination
          (deriv a t ^ 2 - deriv b t ^ 2 - 2 * deriv a t * (deriv a t + 2 * deriv b t) +
            3 * Real.exp (a t) - (3 / 5) * Real.exp (2 * a t) +
            12 * Real.exp (-2 * b t) - 4) * h1
      have hu1 : HasDerivAt (fun s ↦ 2 * deriv a s + deriv b s)
          (-2 * deriv a t ^ 2 - 2 * deriv a t * deriv b t + deriv b t ^ 2 +
            9 * Real.exp (a t) - (12 / 5) * Real.exp (2 * a t) -
            24 * Real.exp (-2 * b t) - 8) t := by
        refine ((he_mab.mul hPA).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          dsimp only [Pi.mul_apply, Pi.neg_apply, Pi.add_apply]
          have h1 : Real.exp (-(a s + b s)) * Real.exp (a s + b s) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          linear_combination -(2 * deriv a s + deriv b s) * h1)).congr_deriv ?_
        dsimp only [Pi.neg_apply, Pi.add_apply]
        have h1 : Real.exp (-(a t + b t)) * Real.exp (a t + b t) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        linear_combination
          (deriv a t * deriv b t + 2 * deriv b t ^ 2 -
            (deriv a t + deriv b t) * (2 * deriv a t + deriv b t) +
            9 * Real.exp (a t) - (12 / 5) * Real.exp (2 * a t) -
            24 * Real.exp (-2 * b t) - 8) * h1
      refine ⟨hda, hdb, ?_, ?_⟩
      · refine (((hu1.const_mul 2).sub hu2).div_const 3).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by dsimp only [Pi.sub_apply]; ring) |>.congr_deriv ?_
        ring
      · refine (((hu2.const_mul 2).sub hu1).div_const 3).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by dsimp only [Pi.sub_apply]; ring) |>.congr_deriv ?_
        ring
  exact ⟨hred_iff, hred_iff.trans
    (mechOscillonReducedEL_iff_mechEulerLagrange phi4Potential phi4Primitive (-1)
      hR_diff hA_diff hR_ne)⟩

/-- Along any solution of `MechOscillonExpODEPhi4 a b`, the exponential-coordinate energy
`t ↦ mechOscillonExpEnergyPhi4 (a t) (b t) (deriv a t) (deriv b t)` has zero derivative everywhere
and is constant in time. -/
theorem mechOscillonExpEnergyPhi4_conserved {a b : ℝ → ℝ}
    (hode : MechOscillonExpODEPhi4 a b) :
    (∀ t : ℝ,
      HasDerivAt
        (fun s ↦ mechOscillonExpEnergyPhi4 (a s) (b s) (deriv a s) (deriv b s)) 0 t) ∧
    (∀ t : ℝ,
      mechOscillonExpEnergyPhi4 (a t) (b t) (deriv a t) (deriv b t) =
        mechOscillonExpEnergyPhi4 (a 0) (b 0) (deriv a 0) (deriv b 0)) := by
  have hd : ∀ t : ℝ,
      HasDerivAt
        (fun s ↦ mechOscillonExpEnergyPhi4 (a s) (b s) (deriv a s) (deriv b s)) 0 t :=
    fun t ↦ by
      obtain ⟨hda, hdb, hdda, hddb⟩ := hode t
      simp_rw [mechOscillonExpEnergyPhi4_def]
      have h1a := (hasDerivAt_exp_comp ((hda.const_mul 2).add hdb)).const_mul (1 / 6 : ℝ)
      have h1b := (((hdda.pow 2).add (hdda.mul hddb)).add (hddb.pow 2)).add_const 4
      have h2 := (hasDerivAt_exp_comp ((hda.const_mul 2).sub hdb)).const_mul (2 : ℝ)
      have h3 := (hasDerivAt_exp_comp ((hda.const_mul 4).add hdb)).const_mul (1 / 10 : ℝ)
      have h4 := (hasDerivAt_exp_comp ((hda.const_mul 3).add hdb)).const_mul (1 / 2 : ℝ)
      refine ((((h1a.mul h1b).add h2).add h3).sub h4).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      have he2ab : Real.exp (2 * a t - b t) =
          Real.exp (2 * a t + b t) * Real.exp (-2 * b t) := by
        rw [← Real.exp_add]; congr 1; ring
      have he4ab : Real.exp (4 * a t + b t) =
          Real.exp (2 * a t + b t) * Real.exp (2 * a t) := by
        rw [← Real.exp_add]; congr 1; ring
      have he3ab : Real.exp (3 * a t + b t) =
          Real.exp (2 * a t + b t) * Real.exp (a t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he2ab, he4ab, he3ab]
      ring
  refine ⟨hd, fun t ↦ is_const_of_deriv_eq_zero
    (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0⟩

/-- Exact sum-of-squares decomposition of `mechOscillonExpEnergyPhi4`, isolating the sharp
coercive lower bound `(1 / 24) * exp(2 * a + b) + 2 * exp(2 * a - b)`. -/
theorem mechOscillonExpEnergyPhi4_eq_sum_sq (a b da db : ℝ) :
    mechOscillonExpEnergyPhi4 a b da db =
      (1 / 6) * Real.exp (2 * a + b) * ((da + db / 2) ^ 2 + (3 / 4) * db ^ 2) +
        (1 / 10) * Real.exp (2 * a + b) * (Real.exp a - 5 / 2) ^ 2 +
        (1 / 24) * Real.exp (2 * a + b) + 2 * Real.exp (2 * a - b) := by
  rw [mechOscillonExpEnergyPhi4_def]
  have he4 : Real.exp (4 * a + b) = Real.exp (2 * a + b) * Real.exp a ^ 2 := by
    rw [← exp_two_mul, ← Real.exp_add]; congr 1; ring
  have he3 : Real.exp (3 * a + b) = Real.exp (2 * a + b) * Real.exp a := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he4, he3]; ring

/-- Global positivity and sharp coercive lower bound on `mechOscillonExpEnergyPhi4`:
for all `a, b, da, db : ℝ`,
`(1 / 24) * exp(2 * a + b) + 2 * exp(2 * a - b) ≤ mechOscillonExpEnergyPhi4 a b da db`
(attained at `a = log(5 / 2), da = 0, db = 0`), and `mechOscillonExpEnergyPhi4 a b da db > 0`. -/
theorem mechOscillonExpEnergyPhi4_lower_bound (a b da db : ℝ) :
    (1 / 24) * Real.exp (2 * a + b) + 2 * Real.exp (2 * a - b) ≤
      mechOscillonExpEnergyPhi4 a b da db ∧
    0 < mechOscillonExpEnergyPhi4 a b da db := by
  rw [mechOscillonExpEnergyPhi4_eq_sum_sq]
  have h1 : 0 ≤ (1 / 6) * Real.exp (2 * a + b) * ((da + db / 2) ^ 2 + (3 / 4) * db ^ 2) := by
    positivity
  have h2 : 0 ≤ (1 / 10) * Real.exp (2 * a + b) * (Real.exp a - 5 / 2) ^ 2 := by
    positivity
  have h3 : 0 < (1 / 24) * Real.exp (2 * a + b) + 2 * Real.exp (2 * a - b) := by
    positivity
  exact ⟨by linarith, by linarith⟩

/-- Sharpness of the coercive lower bound `mechOscillonExpEnergyPhi4_lower_bound` at
`a = Real.log (5 / 2)` with zero velocities `da = 0, db = 0`. -/
theorem mechOscillonExpEnergyPhi4_lower_bound_attained (b : ℝ) :
    mechOscillonExpEnergyPhi4 (Real.log (5 / 2)) b 0 0 =
      (1 / 24) * Real.exp (2 * Real.log (5 / 2) + b) +
        2 * Real.exp (2 * Real.log (5 / 2) - b) := by
  rw [mechOscillonExpEnergyPhi4_eq_sum_sq, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 2)]
  ring

end ExponentialCoordinates

end

end Papers.arxiv_2202_05675
