module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Koegel, Mohamed Ibrahim, Christian
   Kallies, Rolf Findeisen, "Safe Hierarchical Model Predictive Control and Planning for
   Autonomous Systems", arXiv:2203.14269 (v1), https://arxiv.org/abs/2203.14269v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Hautus
public import PaperLib.Optimization.Control.ZeroOrderHold
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Quadcopter 6-DOF Rigid-Body Dynamics, Linearized 3D Model, and Multi-Rate ZOH Discretization

This module formalizes the quadcopter dynamics, linearized decoupled 3D state-space model,
multi-rate zero-order hold (ZOH) discretization identities, and polyhedral state/input operating
constraints for the unmanned aerial vehicle (UAV) example of `arXiv:2203.14269v1`:

1. **Nonlinear 6-DOF Newton--Euler rigid-body equations**: translational and rotational equations
   `newtonEulerTransEq`, `newtonEulerRotEq`, and `newtonEulerBodyDyn`, together with the
   instantaneous mechanical power identity `newtonEuler_kineticEnergy_hasDerivAt` for symmetric
   inertia tensors.
2. **Linearized decoupled 3D quadcopter model**: longitudinal, lateral, and vertical subsystem
   matrices (`quadALon`, `quadBLon`, `quadALat`, `quadBLat`, `quadAAlt`, `quadBAlt`), the block-
   diagonal 10-state 3D system `(quadA3D, quadB3D, quadC3D)`, and Popov--Belevitch--Hautus (PBH)
   controllability proofs `isControllable_quadAlt`, `isControllable_quadLon`,
   `isControllable_quadLat`, and `isControllable_quad3D`.
3. **Multi-rate zero-order hold discretization**: general `M`-step identities
   `zohStateMat_nat_mul` and `zohInputMat_nat_mul` relating fast-rate `(Tt)` and slow-rate
   `(M * Tt)` ZOH matrices, specialized to the quadcopter planning/tracking periods
   `Tp = 1 / 2` and `Tt = 1 / 20` (`M = 10`) in `zohStateMat_quad_plan` and
   `zohInputMat_quad_plan`.
4. **Quadcopter state/input constraints and operating modes**: `quadStateSet` and `quadInputSet`,
   convex polyhedron proofs `isConvexPolyhedron_quadStateSet` and
   `isConvexPolyhedron_quadInputSet` via `TauCeti.IsConvexPolyhedron`, and mode nesting
   `quadStateSet 1 ⊆ quadStateSet (3 / 2)` between slow and fast velocity bounds.

## Main declarations

- `newtonEulerTransEq`, `newtonEulerRotEq`, `newtonEulerBodyDyn`,
  `newtonEuler_kineticEnergy_hasDerivAt`.
- `quadALon`, `quadBLon`, `quadALat`, `quadBLat`, `quadAAlt`, `quadBAlt`, `quadA3D`, `quadB3D`,
  `quadC3D`, `quadC3D_mulVec`, `isControllable_quadAlt`, `isControllable_quadLon`,
  `isControllable_quadLat`, `isControllable_quad3D`.
- `zohStateMat_nat_mul`, `zohInputMat_nat_mul`, `zohStateMat_quad_plan`,
  `zohInputMat_quad_plan`.
- `quadStateSet`, `quadInputSet`, `isConvexPolyhedron_quadStateSet`,
  `isConvexPolyhedron_quadInputSet`, `quadStateSet_mono`, `quadStateSet_one_subset_three_halves`.

## Source correspondence

Corresponds to `arXiv:2203.14269v1` (`paper.tex`), Section 4 and Appendix A:
- Appendix A, Eq. (A1): `newtonEulerTransEq`, `newtonEulerRotEq`,
  `newtonEulerBodyDyn`, `newtonEuler_kineticEnergy_hasDerivAt`.
- Appendix A, decoupled linearized dynamics: `quadALon`, `quadBLon`, `quadALat`, `quadBLat`,
  `quadAAlt`, `quadBAlt`, `quadA3D`, `quadB3D`, `quadC3D`, and controllability results matching
  the standing controllability assumption in Section 3.
- Section 4, multi-rate ZOH sampling (`T_p = 0.5\,\mathrm{s}`,
  `T_t = 0.05\,\mathrm{s}`, `M = 10`) and Eq. (5): `zohStateMat_nat_mul`,
  `zohInputMat_nat_mul`, `zohStateMat_quad_plan`, `zohInputMat_quad_plan`.
- Section 4, Eq. (20) and fast/slow velocity operating modes: `quadStateSet`, `quadInputSet`,
  `isConvexPolyhedron_quadStateSet`, `isConvexPolyhedron_quadInputSet`,
  `quadStateSet_one_subset_three_halves`.

## Formalization Notes

In `arXiv:2203.14269v1`, Appendix A, Eq. (A1) omits the overdot on `W` in the derivative column
vector (`[dV/dt, W]^T` instead of `[dV/dt, dW/dt]^T`); `newtonEulerRotEq` and
`newtonEulerBodyDyn` formalize the standard rigid-body Euler equation with angular acceleration
`dW`.
-/

public section

namespace Papers.arxiv_2203_14269

open Matrix

/-! ### 1. Nonlinear 6-DOF Newton--Euler rigid-body dynamics -/

section NewtonEuler

/-- Translational Newton--Euler equation in body-fixed coordinates for mass `mt`, linear velocity
`V`, linear acceleration `dV`, angular velocity `W`, and total applied force `F`:
`mt • dV + W ⨯₃ (mt • V) = F`. -/
def newtonEulerTransEq (mt : ℝ) (V dV W F : Fin 3 → ℝ) : Prop :=
  mt • dV + W ⨯₃ (mt • V) = F

/-- Definitional equality for `newtonEulerTransEq`. -/
theorem newtonEulerTransEq_def (mt : ℝ) (V dV W F : Fin 3 → ℝ) :
    newtonEulerTransEq mt V dV W F = (mt • dV + W ⨯₃ (mt • V) = F) := by rfl

/-- Characterization of `newtonEulerTransEq`. -/
@[simp, grind =]
lemma newtonEulerTransEq_iff (mt : ℝ) (V dV W F : Fin 3 → ℝ) :
    newtonEulerTransEq mt V dV W F ↔ mt • dV + W ⨯₃ (mt • V) = F := Iff.rfl

/-- Rotational Euler equation in body-fixed coordinates for inertia matrix `I`, angular velocity
`W`, angular acceleration `dW`, and total applied moment `T`:
`I *ᵥ dW + W ⨯₃ (I *ᵥ W) = T`. -/
def newtonEulerRotEq (I : Matrix (Fin 3) (Fin 3) ℝ) (W dW T : Fin 3 → ℝ) : Prop :=
  I *ᵥ dW + W ⨯₃ (I *ᵥ W) = T

/-- Definitional equality for `newtonEulerRotEq`. -/
theorem newtonEulerRotEq_def (I : Matrix (Fin 3) (Fin 3) ℝ) (W dW T : Fin 3 → ℝ) :
    newtonEulerRotEq I W dW T = (I *ᵥ dW + W ⨯₃ (I *ᵥ W) = T) := by rfl

/-- Characterization of `newtonEulerRotEq`. -/
@[simp, grind =]
lemma newtonEulerRotEq_iff (I : Matrix (Fin 3) (Fin 3) ℝ) (W dW T : Fin 3 → ℝ) :
    newtonEulerRotEq I W dW T ↔ I *ᵥ dW + W ⨯₃ (I *ᵥ W) = T := Iff.rfl

/-- Coupled 6-DOF Newton--Euler rigid-body equations in the body frame. -/
def newtonEulerBodyDyn (mt : ℝ) (I : Matrix (Fin 3) (Fin 3) ℝ)
    (V dV W dW F T : Fin 3 → ℝ) : Prop :=
  newtonEulerTransEq mt V dV W F ∧ newtonEulerRotEq I W dW T

/-- Definitional equality for `newtonEulerBodyDyn`. -/
theorem newtonEulerBodyDyn_def (mt : ℝ) (I : Matrix (Fin 3) (Fin 3) ℝ)
    (V dV W dW F T : Fin 3 → ℝ) :
    newtonEulerBodyDyn mt I V dV W dW F T =
      (newtonEulerTransEq mt V dV W F ∧ newtonEulerRotEq I W dW T) := by rfl

/-- Characterization of `newtonEulerBodyDyn`. -/
@[grind =]
lemma newtonEulerBodyDyn_iff (mt : ℝ) (I : Matrix (Fin 3) (Fin 3) ℝ)
    (V dV W dW F T : Fin 3 → ℝ) :
    newtonEulerBodyDyn mt I V dV W dW F T ↔
      newtonEulerTransEq mt V dV W F ∧ newtonEulerRotEq I W dW T := Iff.rfl

/-- Instantaneous kinetic-energy power balance for the 6-DOF Newton--Euler equations: if the
inertia matrix `I` is symmetric and `(V, W)` solves `newtonEulerBodyDyn` at time `t`, then the
derivative of the total kinetic energy `(1 / 2) * (mt * (V ⬝ᵥ V) + W ⬝ᵥ (I *ᵥ W))` at `t` equals
the mechanical power `V t ⬝ᵥ F t + W t ⬝ᵥ T t`. -/
theorem newtonEuler_kineticEnergy_hasDerivAt
    {mt : ℝ} {I : Matrix (Fin 3) (Fin 3) ℝ} (hI : I.IsSymm)
    {V dV W dW F T : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hV : HasDerivAt V (dV t) t) (hW : HasDerivAt W (dW t) t)
    (hdyn : newtonEulerBodyDyn mt I (V t) (dV t) (W t) (dW t) (F t) (T t)) :
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * (mt * (V s ⬝ᵥ V s) + W s ⬝ᵥ (I *ᵥ W s)))
      (V t ⬝ᵥ F t + W t ⬝ᵥ T t) t := by
  have hVi : ∀ i : Fin 3, HasDerivAt (fun s ↦ V s i) (dV t i) t :=
    hasDerivAt_pi.mp hV
  have hWi : ∀ i : Fin 3, HasDerivAt (fun s ↦ W s i) (dW t i) t :=
    hasDerivAt_pi.mp hW
  have hVdot : HasDerivAt (fun s ↦ V s ⬝ᵥ V s) (2 * (V t ⬝ᵥ dV t)) t := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hVi i).mul (hVi i)
    refine hsum.congr_deriv ?_
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hIW : ∀ i : Fin 3, HasDerivAt (fun s ↦ (I *ᵥ W s) i) ((I *ᵥ dW t) i) t := by
    intro i
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hWi j).const_mul (I i j)
    simpa [Matrix.mulVec, dotProduct] using hsum
  have hWdot : HasDerivAt (fun s ↦ W s ⬝ᵥ (I *ᵥ W s)) (2 * (W t ⬝ᵥ (I *ᵥ dW t))) t := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hWi i).mul (hIW i)
    refine hsum.congr_deriv ?_
    have hsym : dW t ⬝ᵥ (I *ᵥ W t) = W t ⬝ᵥ (I *ᵥ dW t) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hI.eq,
        dotProduct_comm]
    have hsum_eq : (∑ i : Fin 3, (dW t i * (I *ᵥ W t) i + W t i * (I *ᵥ dW t) i)) =
        dW t ⬝ᵥ (I *ᵥ W t) + W t ⬝ᵥ (I *ᵥ dW t) := by
      simp [dotProduct, Finset.sum_add_distrib]
    rw [hsum_eq, hsym]
    ring
  have hcomb := ((hVdot.const_mul mt).add hWdot).const_mul (1 / 2 : ℝ)
  refine hcomb.congr_deriv ?_
  rcases hdyn with ⟨htrans, hrot⟩
  have htrans_eq : mt * (V t ⬝ᵥ dV t) = V t ⬝ᵥ F t := by
    have hdot := congrArg (fun u ↦ V t ⬝ᵥ u) htrans
    have hperp : V t ⬝ᵥ (W t ⨯₃ (mt • V t)) = 0 := by
      rw [LinearMap.map_smul, dotProduct_smul, dot_cross_self, smul_zero]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hperp, add_zero] at hdot
    exact hdot
  have hrot_eq : W t ⬝ᵥ (I *ᵥ dW t) = W t ⬝ᵥ T t := by
    have hdot := congrArg (fun u ↦ W t ⬝ᵥ u) hrot
    rw [dotProduct_add, dot_self_cross, add_zero] at hdot
    exact hdot
  calc
    (1 / 2 : ℝ) * (mt * (2 * (V t ⬝ᵥ dV t)) + 2 * (W t ⬝ᵥ (I *ᵥ dW t)))
        = mt * (V t ⬝ᵥ dV t) + W t ⬝ᵥ (I *ᵥ dW t) := by ring
    _ = V t ⬝ᵥ F t + W t ⬝ᵥ T t := by rw [htrans_eq, hrot_eq]

end NewtonEuler

/-! ### 2. Linearized decoupled 3D quadcopter model and PBH controllability -/

section LinearizedQuadcopter

/-- Longitudinal subsystem state matrix `A_lon` on `[p_x, v_x, θ, w_x]ᵀ`. -/
def quadALon (lamX g awxT awxW : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     0, -lamX, -g, 0;
     0, 0, 0, 1;
     0, 0, -awxT, -awxW]

/-- Definitional expression for `quadALon`. -/
theorem quadALon_def (lamX g awxT awxW : ℝ) :
    quadALon lamX g awxT awxW =
      !![0, 1, 0, 0;
         0, -lamX, -g, 0;
         0, 0, 0, 1;
         0, 0, -awxT, -awxW] := by rfl

/-- Entrywise evaluation of `quadALon`. -/
@[simp, grind =]
lemma quadALon_apply (lamX g awxT awxW : ℝ) (i j : Fin 4) :
    quadALon lamX g awxT awxW i j =
      ![![0, 1, 0, 0], ![0, -lamX, -g, 0], ![0, 0, 0, 1], ![0, 0, -awxT, -awxW]] i j := by rfl

/-- Longitudinal subsystem input matrix `B_lon = [0, 0, 0, b_x]ᵀ`. -/
def quadBLon (bx : ℝ) : Matrix (Fin 4) (Fin 1) ℝ :=
  !![0; 0; 0; bx]

/-- Definitional expression for `quadBLon`. -/
theorem quadBLon_def (bx : ℝ) : quadBLon bx = !![0; 0; 0; bx] := by rfl

/-- Entrywise evaluation of `quadBLon`. -/
@[simp, grind =]
lemma quadBLon_apply (bx : ℝ) (i : Fin 4) (j : Fin 1) :
    quadBLon bx i j = ![![0], ![0], ![0], ![bx]] i j := by rfl

/-- Lateral subsystem state matrix `A_lat` on `[p_y, v_y, φ, w_y]ᵀ`. -/
def quadALat (lamY g awyP awyW : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     0, -lamY, g, 0;
     0, 0, 0, 1;
     0, 0, -awyP, -awyW]

/-- Definitional expression for `quadALat`. -/
theorem quadALat_def (lamY g awyP awyW : ℝ) :
    quadALat lamY g awyP awyW =
      !![0, 1, 0, 0;
         0, -lamY, g, 0;
         0, 0, 0, 1;
         0, 0, -awyP, -awyW] := by rfl

/-- Entrywise evaluation of `quadALat`. -/
@[simp, grind =]
lemma quadALat_apply (lamY g awyP awyW : ℝ) (i j : Fin 4) :
    quadALat lamY g awyP awyW i j =
      ![![0, 1, 0, 0], ![0, -lamY, g, 0], ![0, 0, 0, 1], ![0, 0, -awyP, -awyW]] i j := by rfl

/-- Lateral subsystem input matrix `B_lat = [0, 0, 0, b_y]ᵀ`. -/
def quadBLat (byy : ℝ) : Matrix (Fin 4) (Fin 1) ℝ :=
  !![0; 0; 0; byy]

/-- Definitional expression for `quadBLat`. -/
theorem quadBLat_def (byy : ℝ) : quadBLat byy = !![0; 0; 0; byy] := by rfl

/-- Entrywise evaluation of `quadBLat`. -/
@[simp, grind =]
lemma quadBLat_apply (byy : ℝ) (i : Fin 4) (j : Fin 1) :
    quadBLat byy i j = ![![0], ![0], ![0], ![byy]] i j := by rfl

/-- Vertical (altitude) subsystem state matrix `A_alt` on `[p_z, v_z]ᵀ`. -/
def quadAAlt (lamZ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 0, -lamZ]

/-- Definitional expression for `quadAAlt`. -/
theorem quadAAlt_def (lamZ : ℝ) : quadAAlt lamZ = !![0, 1; 0, -lamZ] := by rfl

/-- Entrywise evaluation of `quadAAlt`. -/
@[simp, grind =]
lemma quadAAlt_apply (lamZ : ℝ) (i j : Fin 2) :
    quadAAlt lamZ i j = ![![0, 1], ![0, -lamZ]] i j := by rfl

/-- Vertical (altitude) subsystem input matrix `B_alt = [0, b_z]ᵀ`. -/
def quadBAlt (bz : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  !![0; bz]

/-- Definitional expression for `quadBAlt`. -/
theorem quadBAlt_def (bz : ℝ) : quadBAlt bz = !![0; bz] := by rfl

/-- Entrywise evaluation of `quadBAlt`. -/
@[simp, grind =]
lemma quadBAlt_apply (bz : ℝ) (i : Fin 2) (j : Fin 1) :
    quadBAlt bz i j = ![![0], ![bz]] i j := by rfl

/-- Block-diagonal 10-state 3D quadcopter state matrix `A_3D = diag(A_lon, A_lat, A_alt)` on
`(Fin 4 ⊕ Fin 4) ⊕ Fin 2`. -/
def quadA3D (lamX lamY lamZ g awxT awxW awyP awyW : ℝ) :
    Matrix ((Fin 4 ⊕ Fin 4) ⊕ Fin 2) ((Fin 4 ⊕ Fin 4) ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (quadALon lamX g awxT awxW) 0 0 (quadALat lamY g awyP awyW))
    0 0 (quadAAlt lamZ)

/-- Definitional block expression for `quadA3D`. -/
theorem quadA3D_def (lamX lamY lamZ g awxT awxW awyP awyW : ℝ) :
    quadA3D lamX lamY lamZ g awxT awxW awyP awyW =
      Matrix.fromBlocks
        (Matrix.fromBlocks (quadALon lamX g awxT awxW) 0 0 (quadALat lamY g awyP awyW))
        0 0 (quadAAlt lamZ) := by rfl

/-- Block-diagonal 3D quadcopter input matrix `B_3D = diag(B_lon, B_lat, B_alt)` from
`(Fin 1 ⊕ Fin 1) ⊕ Fin 1` to `(Fin 4 ⊕ Fin 4) ⊕ Fin 2`. -/
def quadB3D (bx byy bz : ℝ) :
    Matrix ((Fin 4 ⊕ Fin 4) ⊕ Fin 2) ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (quadBLon bx) 0 0 (quadBLat byy))
    0 0 (quadBAlt bz)

/-- Definitional block expression for `quadB3D`. -/
theorem quadB3D_def (bx byy bz : ℝ) :
    quadB3D bx byy bz =
      Matrix.fromBlocks
        (Matrix.fromBlocks (quadBLon bx) 0 0 (quadBLat byy))
        0 0 (quadBAlt bz) := by rfl

/-- 3D quadcopter position output matrix `C_3D` extracting `(p_x, p_y, p_z)` from the 10-state
vector `x_3D = [x_lon^T, x_lat^T, x_alt^T]^T`. -/
def quadC3D : Matrix (Fin 3) ((Fin 4 ⊕ Fin 4) ⊕ Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, Sum.inl (Sum.inl 0) => 1
    | 1, Sum.inl (Sum.inr 0) => 1
    | 2, Sum.inr 0 => 1
    | _, _ => 0

/-- Definitional expression for `quadC3D`. -/
theorem quadC3D_def :
    quadC3D =
      Matrix.of fun (i : Fin 3) (j : (Fin 4 ⊕ Fin 4) ⊕ Fin 2) ↦
        match i, j with
        | 0, Sum.inl (Sum.inl 0) => 1
        | 1, Sum.inl (Sum.inr 0) => 1
        | 2, Sum.inr 0 => 1
        | _, _ => 0 := by rfl

/-- Entrywise evaluation of `quadC3D`. -/
@[simp, grind =]
lemma quadC3D_apply (i : Fin 3) (j : (Fin 4 ⊕ Fin 4) ⊕ Fin 2) :
    quadC3D i j =
      match i, j with
      | 0, Sum.inl (Sum.inl 0) => 1
      | 1, Sum.inl (Sum.inr 0) => 1
      | 2, Sum.inr 0 => 1
      | _, _ => 0 := by rfl

/-- Action of `quadC3D` on a 10D state vector `x` returns `(p_x, p_y, p_z)`. -/
@[simp]
lemma quadC3D_mulVec (x : ((Fin 4 ⊕ Fin 4) ⊕ Fin 2) → ℝ) :
    quadC3D *ᵥ x = ![x (Sum.inl (Sum.inl 0)), x (Sum.inl (Sum.inr 0)), x (Sum.inr 0)] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_two]

private lemma isControllable_fromBlocks
    {n₁ n₂ m₁ m₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype m₁] [Fintype m₂]
    {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₁ m₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} {B₂ : Matrix n₂ m₂ ℝ}
    (h₁ : Matrix.IsControllable A₁ B₁) (h₂ : Matrix.IsControllable A₂ B₂) :
    Matrix.IsControllable (Matrix.fromBlocks A₁ 0 0 A₂) (Matrix.fromBlocks B₁ 0 0 B₂) := by
  rw [Matrix.isControllable_real_iff_pbh] at h₁ h₂ ⊢
  intro lam v hv hAv hBv
  have hAmap :
      ((Matrix.fromBlocks A₁ 0 0 A₂)ᵀ.map (algebraMap ℝ ℂ)) =
        Matrix.fromBlocks (A₁ᵀ.map (algebraMap ℝ ℂ)) 0 0 (A₂ᵀ.map (algebraMap ℝ ℂ)) := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_map]
    simp
  have hBmap :
      ((Matrix.fromBlocks B₁ 0 0 B₂)ᵀ.map (algebraMap ℝ ℂ)) =
        Matrix.fromBlocks (B₁ᵀ.map (algebraMap ℝ ℂ)) 0 0 (B₂ᵀ.map (algebraMap ℝ ℂ)) := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_map]
    simp
  simp only [hAmap, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at hAv
  simp only [hBmap, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at hBv
  have hAv₁ : (A₁ᵀ.map (algebraMap ℝ ℂ)) *ᵥ (v ∘ Sum.inl) = lam • (v ∘ Sum.inl) := by
    ext i
    exact congrFun hAv (Sum.inl i)
  have hAv₂ : (A₂ᵀ.map (algebraMap ℝ ℂ)) *ᵥ (v ∘ Sum.inr) = lam • (v ∘ Sum.inr) := by
    ext i
    exact congrFun hAv (Sum.inr i)
  have hBv₁ : (B₁ᵀ.map (algebraMap ℝ ℂ)) *ᵥ (v ∘ Sum.inl) = 0 := by
    ext i
    exact congrFun hBv (Sum.inl i)
  have hBv₂ : (B₂ᵀ.map (algebraMap ℝ ℂ)) *ᵥ (v ∘ Sum.inr) = 0 := by
    ext i
    exact congrFun hBv (Sum.inr i)
  have hv₁ : v ∘ Sum.inl = 0 := by
    by_contra hne
    exact h₁ lam (v ∘ Sum.inl) hne hAv₁ hBv₁
  have hv₂ : v ∘ Sum.inr = 0 := by
    by_contra hne
    exact h₂ lam (v ∘ Sum.inr) hne hAv₂ hBv₂
  apply hv
  ext x
  cases x with
  | inl i => exact congrFun hv₁ i
  | inr i => exact congrFun hv₂ i

/-- Controllability of the vertical (altitude) subsystem `(quadAAlt lamZ, quadBAlt bz)` whenever
`bz ≠ 0`, certified via the real PBH left-eigenvector criterion. -/
theorem isControllable_quadAlt {lamZ bz : ℝ} (hbz : bz ≠ 0) :
    Matrix.IsControllable (quadAAlt lamZ) (quadBAlt bz) := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv hAv hBv
  have hbzC : (bz : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbz
  have hv1 : v 1 = 0 := by
    have h0 := congrFun hBv 0
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, quadBAlt_apply,
      Fin.sum_univ_two, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
      zero_mul, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_left hbzC
  have hv0 : v 0 = 0 := by
    have h1 := congrFun hAv 1
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, quadAAlt_apply,
      Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, hv1, mul_zero, add_zero, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_one] at h1
    exact h1
  apply hv
  ext i
  fin_cases i
  · exact hv0
  · exact hv1

/-- Controllability of the longitudinal subsystem `(quadALon lamX g awxT awxW, quadBLon bx)`
whenever `g ≠ 0` and `bx ≠ 0`, certified via the real PBH left-eigenvector criterion. -/
theorem isControllable_quadLon {lamX g awxT awxW bx : ℝ} (hg : g ≠ 0) (hbx : bx ≠ 0) :
    Matrix.IsControllable (quadALon lamX g awxT awxW) (quadBLon bx) := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv hAv hBv
  have hgC : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  have hbxC : (bx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbx
  have hv3 : v 3 = 0 := by
    have h0 := congrFun hBv 0
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, quadBLon_apply,
      Fin.sum_univ_four, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_zero, zero_mul, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_left hbxC
  have hv2 : v 2 = 0 := by
    have h3 := congrFun hAv 3
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, quadALon_apply,
      Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, hv3, mul_zero, add_zero, zero_mul, zero_add,
      one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, map_one] at h3
    exact h3
  have hv1 : v 1 = 0 := by
    have h2 := congrFun hAv 2
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, quadALon_apply,
      Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, hv2, hv3, mul_zero, add_zero, zero_mul,
      zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, map_neg, neg_mul, neg_eq_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hgC
  have hv0 : v 0 = 0 := by
    have h1 := congrFun hAv 1
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, quadALon_apply,
      Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, hv1, mul_zero, add_zero, zero_mul, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, map_one] at h1
    exact h1
  apply hv
  ext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2
  · exact hv3

/-- Controllability of the lateral subsystem `(quadALat lamY g awyP awyW, quadBLat byy)`
whenever `g ≠ 0` and `byy ≠ 0`, certified via the real PBH left-eigenvector criterion. -/
theorem isControllable_quadLat {lamY g awyP awyW byy : ℝ} (hg : g ≠ 0) (hby : byy ≠ 0) :
    Matrix.IsControllable (quadALat lamY g awyP awyW) (quadBLat byy) := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv hAv hBv
  have hgC : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  have hbyC : (byy : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hby
  have hv3 : v 3 = 0 := by
    have h0 := congrFun hBv 0
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, quadBLat_apply,
      Fin.sum_univ_four, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_zero, zero_mul, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_left hbyC
  have hv2 : v 2 = 0 := by
    have h3 := congrFun hAv 3
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, quadALat_apply,
      Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, hv3, mul_zero, add_zero, zero_mul, zero_add,
      one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, map_one] at h3
    exact h3
  have hv1 : v 1 = 0 := by
    have h2 := congrFun hAv 2
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, quadALat_apply,
      Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, hv2, hv3, mul_zero, add_zero, zero_mul,
      zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hgC
  have hv0 : v 0 = 0 := by
    have h1 := congrFun hAv 1
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, quadALat_apply,
      Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, hv1, mul_zero, add_zero, zero_mul, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, map_one] at h1
    exact h1
  apply hv
  ext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2
  · exact hv3

/-- Controllability of the full 10-state linearized 3D quadcopter pair `(quadA3D ..., quadB3D ...)`
whenever `g ≠ 0`, `bx ≠ 0`, `byy ≠ 0`, and `bz ≠ 0`. -/
theorem isControllable_quad3D
    {lamX lamY lamZ g awxT awxW awyP awyW bx byy bz : ℝ}
    (hg : g ≠ 0) (hbx : bx ≠ 0) (hby : byy ≠ 0) (hbz : bz ≠ 0) :
    Matrix.IsControllable
      (quadA3D lamX lamY lamZ g awxT awxW awyP awyW)
      (quadB3D bx byy bz) :=
  isControllable_fromBlocks
    (isControllable_fromBlocks
      (isControllable_quadLon hg hbx)
      (isControllable_quadLat hg hby))
    (isControllable_quadAlt hbz)

end LinearizedQuadcopter

/-! ### 3. Zero-order hold multi-rate discretization -/

section MultiRateZOH

open MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- Multi-rate ZOH state transition identity: sampling at period `M * Tt` yields the `M`-th power
of the fast-rate ZOH state matrix `Dynamics.zohStateMat A Tt`. -/
theorem zohStateMat_nat_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (Tt : ℝ) (M : ℕ) :
    Dynamics.zohStateMat A ((M : ℝ) * Tt) = (Dynamics.zohStateMat A Tt) ^ M := by
  induction M with
  | zero =>
    simp [Dynamics.zohStateMat_zero]
  | succ M ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Dynamics.zohStateMat_add, ih, pow_succ]

/-- Multi-rate ZOH input matrix identity: sampling at period `M * Tt` satisfies
`Dynamics.zohInputMat A B (M * Tt) = ∑ i ∈ Finset.range M, Φ(Tt)^i * B_d(Tt)`. -/
theorem zohInputMat_nat_mul {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Tt : ℝ) (M : ℕ) :
    Dynamics.zohInputMat A B ((M : ℝ) * Tt) =
      ∑ i ∈ Finset.range M, (Dynamics.zohStateMat A Tt) ^ i * Dynamics.zohInputMat A B Tt := by
  induction M with
  | zero =>
    simp [Dynamics.zohInputMat_zero]
  | succ M ih =>
    have hsplit :
        (∫ τ in (0 : ℝ)..(((M + 1 : ℕ) : ℝ) * Tt), NormedSpace.exp (τ • A)) =
          (∫ τ in (0 : ℝ)..((M : ℝ) * Tt), NormedSpace.exp (τ • A)) +
            ∫ τ in ((M : ℝ) * Tt)..(((M + 1 : ℕ) : ℝ) * Tt), NormedSpace.exp (τ • A) := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · exact (Dynamics.continuous_zohStateMat A).intervalIntegrable _ _
      · exact (Dynamics.continuous_zohStateMat A).intervalIntegrable _ _
    have hshift :
        (∫ τ in ((M : ℝ) * Tt)..(((M + 1 : ℕ) : ℝ) * Tt), NormedSpace.exp (τ • A)) =
          (Dynamics.zohStateMat A Tt) ^ M * ∫ s in (0 : ℝ)..Tt, NormedSpace.exp (s • A) := by
      have hcast : ((M + 1 : ℕ) : ℝ) * Tt = (M : ℝ) * Tt + Tt := by
        rw [Nat.cast_succ, add_mul, one_mul]
      rw [hcast]
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun s : ℝ ↦ NormedSpace.exp (s • A)) ((M : ℝ) * Tt) (a := 0) (b := Tt)
      simp only [add_zero] at hcomp
      rw [← hcomp]
      have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • A)) volume 0 Tt :=
        (Dynamics.continuous_zohStateMat A).intervalIntegrable 0 Tt
      let L : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
        (LinearMap.mul ℝ (Matrix n n ℝ) ((Dynamics.zohStateMat A Tt) ^ M)).toContinuousLinearMap
      have hcomm := L.intervalIntegral_comp_comm hint
      change _ = L (∫ s in (0 : ℝ)..Tt, NormedSpace.exp (s • A))
      rw [← hcomm]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      change Dynamics.zohStateMat A ((M : ℝ) * Tt + s) =
        (Dynamics.zohStateMat A Tt) ^ M * Dynamics.zohStateMat A s
      rw [Dynamics.zohStateMat_add, zohStateMat_nat_mul]
    rw [Dynamics.zohInputMat_eq_integral_exp_mul, hsplit, Matrix.add_mul, hshift,
      Matrix.mul_assoc, ← Dynamics.zohInputMat_eq_integral_exp_mul,
      ← Dynamics.zohInputMat_eq_integral_exp_mul, ih, Finset.sum_range_succ]

/-- Quadcopter multi-rate state-transition identity for planning period `T_p = 1 / 2` and
tracking period `T_t = 1 / 20` (`M = 10`). -/
theorem zohStateMat_quad_plan
    (lamX lamY lamZ g awxT awxW awyP awyW : ℝ) :
    Dynamics.zohStateMat (quadA3D lamX lamY lamZ g awxT awxW awyP awyW) (1 / 2 : ℝ) =
      (Dynamics.zohStateMat (quadA3D lamX lamY lamZ g awxT awxW awyP awyW) (1 / 20 : ℝ)) ^ 10 := by
  have hhalf : (1 / 2 : ℝ) = ((10 : ℕ) : ℝ) * (1 / 20 : ℝ) := by norm_num
  rw [hhalf, zohStateMat_nat_mul]

/-- Quadcopter multi-rate input-matrix identity for planning period `T_p = 1 / 2` and tracking
period `T_t = 1 / 20` (`M = 10`). -/
theorem zohInputMat_quad_plan
    (lamX lamY lamZ g awxT awxW awyP awyW bx byy bz : ℝ) :
    Dynamics.zohInputMat (quadA3D lamX lamY lamZ g awxT awxW awyP awyW) (quadB3D bx byy bz)
        (1 / 2 : ℝ) =
      ∑ i ∈ Finset.range 10,
        (Dynamics.zohStateMat (quadA3D lamX lamY lamZ g awxT awxW awyP awyW) (1 / 20 : ℝ)) ^ i *
          Dynamics.zohInputMat (quadA3D lamX lamY lamZ g awxT awxW awyP awyW) (quadB3D bx byy bz)
            (1 / 20 : ℝ) := by
  have hhalf : (1 / 2 : ℝ) = ((10 : ℕ) : ℝ) * (1 / 20 : ℝ) := by norm_num
  rw [hhalf, zohInputMat_nat_mul]

end MultiRateZOH

/-! ### 4. Quadcopter constraints, polyhedrality, and operating modes -/

section QuadcopterConstraints

/-- Quadcopter state constraint set with horizontal velocity bound `vBound` on `(v_x, v_y)`,
vertical velocity bound `|v_z| ≤ 3 / 2`, and pitch/roll angle bounds `|θ|, |φ| ≤ π / 4`. -/
def quadStateSet (vBound : ℝ) : Set (((Fin 4 ⊕ Fin 4) ⊕ Fin 2) → ℝ) :=
  {x | |x (Sum.inl (Sum.inl 1))| ≤ vBound ∧
    |x (Sum.inl (Sum.inr 1))| ≤ vBound ∧
    |x (Sum.inr 1)| ≤ (3 / 2 : ℝ) ∧
    |x (Sum.inl (Sum.inl 2))| ≤ Real.pi / 4 ∧
    |x (Sum.inl (Sum.inr 2))| ≤ Real.pi / 4}

/-- Definitional expression for `quadStateSet`. -/
theorem quadStateSet_def (vBound : ℝ) :
    quadStateSet vBound =
      {x | |x (Sum.inl (Sum.inl 1))| ≤ vBound ∧
        |x (Sum.inl (Sum.inr 1))| ≤ vBound ∧
        |x (Sum.inr 1)| ≤ (3 / 2 : ℝ) ∧
        |x (Sum.inl (Sum.inl 2))| ≤ Real.pi / 4 ∧
        |x (Sum.inl (Sum.inr 2))| ≤ Real.pi / 4} := by rfl

/-- Membership characterization for `quadStateSet`. -/
@[grind =]
lemma mem_quadStateSet_iff (vBound : ℝ) (x : ((Fin 4 ⊕ Fin 4) ⊕ Fin 2) → ℝ) :
    x ∈ quadStateSet vBound ↔
      |x (Sum.inl (Sum.inl 1))| ≤ vBound ∧
      |x (Sum.inl (Sum.inr 1))| ≤ vBound ∧
      |x (Sum.inr 1)| ≤ (3 / 2 : ℝ) ∧
      |x (Sum.inl (Sum.inl 2))| ≤ Real.pi / 4 ∧
      |x (Sum.inl (Sum.inr 2))| ≤ Real.pi / 4 := Iff.rfl

/-- Quadcopter input constraint set enforcing `|θ_c| ≤ π / 4` and `|φ_c| ≤ π / 4`. -/
def quadInputSet : Set (((Fin 1 ⊕ Fin 1) ⊕ Fin 1) → ℝ) :=
  {u | |u (Sum.inl (Sum.inl 0))| ≤ Real.pi / 4 ∧
    |u (Sum.inl (Sum.inr 0))| ≤ Real.pi / 4}

/-- Definitional expression for `quadInputSet`. -/
theorem quadInputSet_def :
    quadInputSet =
      {u | |u (Sum.inl (Sum.inl 0))| ≤ Real.pi / 4 ∧
        |u (Sum.inl (Sum.inr 0))| ≤ Real.pi / 4} := by rfl

/-- Membership characterization for `quadInputSet`. -/
@[grind =]
lemma mem_quadInputSet_iff (u : ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) → ℝ) :
    u ∈ quadInputSet ↔
      |u (Sum.inl (Sum.inl 0))| ≤ Real.pi / 4 ∧
      |u (Sum.inl (Sum.inr 0))| ≤ Real.pi / 4 := Iff.rfl

private noncomputable def coordBoundAffine {ι : Type*} (k : ι) (sgn : Bool) (c : ℝ) :
    (ι → ℝ) →ᴬ[ℝ] ℝ :=
  let p : (ι → ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k).toContinuousAffineMap
  (if sgn then p else -p) - ContinuousAffineMap.const ℝ (ι → ℝ) c

private lemma coordBoundAffine_apply {ι : Type*} (k : ι) (sgn : Bool) (c : ℝ) (x : ι → ℝ) :
    coordBoundAffine k sgn c x = (if sgn then x k else -x k) - c := by
  simp only [coordBoundAffine, ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
    Function.const_apply]
  split_ifs <;> rfl

private lemma coordBoundAffine_le_zero_iff {ι : Type*} (k : ι) (c : ℝ) (x : ι → ℝ) :
    (∀ b : Bool, coordBoundAffine k b c x ≤ 0) ↔ |x k| ≤ c := by
  simp only [Bool.forall_bool, coordBoundAffine_apply, Bool.false_eq_true, ite_true, ite_false,
    sub_nonpos, neg_le]
  rw [abs_le, and_comm]

/-- For every horizontal velocity bound `vBound`, `quadStateSet vBound` is a convex polyhedron. -/
theorem isConvexPolyhedron_quadStateSet (vBound : ℝ) :
    TauCeti.IsConvexPolyhedron (quadStateSet vBound) := by
  let spec : Fin 5 → (((Fin 4 ⊕ Fin 4) ⊕ Fin 2) × ℝ) :=
    ![(Sum.inl (Sum.inl 1), vBound), (Sum.inl (Sum.inr 1), vBound),
      (Sum.inr 1, (3 / 2 : ℝ)), (Sum.inl (Sum.inl 2), Real.pi / 4),
      (Sum.inl (Sum.inr 2), Real.pi / 4)]
  let g : (Fin 5 × Bool) → ((((Fin 4 ⊕ Fin 4) ⊕ Fin 2) → ℝ) →ᴬ[ℝ] ℝ) :=
    fun p ↦ coordBoundAffine (spec p.1).1 p.2 (spec p.1).2
  have hset : quadStateSet vBound = {x | ∀ p, g p x ≤ 0} := by
    ext x
    simp only [mem_quadStateSet_iff, Set.mem_ofPred_eq, Prod.forall, Fin.forall_fin_succ,
      IsEmpty.forall_iff, and_true, g, spec, Matrix.cons_val_zero, Matrix.cons_val_succ]
    simp only [coordBoundAffine_le_zero_iff]
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- The quadcopter input constraint set `quadInputSet` is a convex polyhedron. -/
theorem isConvexPolyhedron_quadInputSet :
    TauCeti.IsConvexPolyhedron quadInputSet := by
  let spec : Fin 2 → (((Fin 1 ⊕ Fin 1) ⊕ Fin 1) × ℝ) :=
    ![(Sum.inl (Sum.inl 0), Real.pi / 4), (Sum.inl (Sum.inr 0), Real.pi / 4)]
  let g : (Fin 2 × Bool) → ((((Fin 1 ⊕ Fin 1) ⊕ Fin 1) → ℝ) →ᴬ[ℝ] ℝ) :=
    fun p ↦ coordBoundAffine (spec p.1).1 p.2 (spec p.1).2
  have hset : quadInputSet = {u | ∀ p, g p u ≤ 0} := by
    ext u
    simp only [mem_quadInputSet_iff, Set.mem_ofPred_eq, Prod.forall, Fin.forall_fin_succ,
      IsEmpty.forall_iff, and_true, g, spec, Matrix.cons_val_zero, Matrix.cons_val_succ]
    simp only [coordBoundAffine_le_zero_iff]
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Monotonicity of `quadStateSet` in the horizontal velocity bound `vBound`. -/
theorem quadStateSet_mono {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    quadStateSet v₁ ⊆ quadStateSet v₂ := by
  intro x hx
  simp only [mem_quadStateSet_iff] at hx ⊢
  exact ⟨hx.1.trans hv, hx.2.1.trans hv, hx.2.2⟩

/-- Slow operating mode (`vBound = 1`) is contained in fast operating mode (`vBound = 3 / 2`). -/
theorem quadStateSet_one_subset_three_halves :
    quadStateSet 1 ⊆ quadStateSet (3 / 2) :=
  quadStateSet_mono (by norm_num)

end QuadcopterConstraints

end Papers.arxiv_2203_14269
