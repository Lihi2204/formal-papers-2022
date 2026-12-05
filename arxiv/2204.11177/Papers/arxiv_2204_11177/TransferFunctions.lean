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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Linearized State-Space Dynamics and Transfer Functions for Virtual Rings on Highways

This module formalizes the linearized state-space dynamics and Laplace-domain transfer function
analysis of Molnár, Hopka, Upadhyay, Van Nieuwstadt, and Orosz, *Virtual Rings on Highways:
Traffic Control by Connected Automated Vehicles*.

## Main definitions and results

* `mat2`, `vec2`: `2 × 2` matrices and `2`-vectors with coordinate projection APIs.
* `stateMatA`, `outputVecC`, `hdmStateMatGen`, `hdmInputMatGen`, `accStateMatGen`,
  `accInputMatGen`, `atcStateMatGen`, `atcInputFwdMatGen`, `atcInputBwdMatGen`: general linearized
  state-space coefficient matrices around uniform flow equilibrium.
* `hvStateMat`, `hvInputMat`, `accStateMat`, `accInputMat`, `atcStateMat`, `atcInputFwdMat`,
  `atcInputBwdMat`: specialized coefficient matrices for the Optimal Velocity Model (OVM),
  Adaptive Cruise Control (ACC), and Augmented Traffic Control (ATC), together with specialization
  identities from the general Jacobian matrices.
* `linkResolventTF`, `linkResolventTF_eq`: Laplace-domain `2 × 2` matrix resolvent formula for
  vehicle link transfer functions and its exact rational-exponential evaluation via explicit
  `2 × 2` matrix inversion.
* `hvLinkTF`, `accLinkTF`, `atcFwdLinkTF`, `atcBwdLinkTF`: explicit link transfer functions for
  human drivers, ACC, and forward/backward ATC, their resolvent derivations, and the ACC–ATC link
  identity `T(s) = T_F(s) / (1 - T_B(s))`.
* `hvChainTF`, `hvChainHetTF`, `accHeadToTailTF`, `atcHeadToTailTF`: homogeneous and heterogeneous
  human-driver chain transfer functions and head-to-tail transfer functions for ACC and ATC,
  together with Laplace-domain algebraic elimination of intermediate speed fluctuations, ring
  characteristic equation equivalences, and special-case reductions (`β_B = 0` and `N = 0`).

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11177

/-! ### `2 × 2` Matrix and `2`-Vector Helpers -/

/-- Construct a `2 × 2` matrix from its four scalar entries `(a11, a12; a21, a22)`. -/
def mat2 {R : Type*} (a11 a12 a21 a22 : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a11
    | 0, 1 => a12
    | 1, 0 => a21
    | 1, 1 => a22

theorem mat2_def {R : Type*} (a11 a12 a21 a22 : R) :
    mat2 a11 a12 a21 a22 =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => a11
        | 0, 1 => a12
        | 1, 0 => a21
        | 1, 1 => a22 := by
  rfl

theorem mat2_apply {R : Type*} (a11 a12 a21 a22 : R) (i j : Fin 2) :
    mat2 a11 a12 a21 a22 i j =
      match i, j with
      | 0, 0 => a11
      | 0, 1 => a12
      | 1, 0 => a21
      | 1, 1 => a22 := by
  rfl

@[simp]
theorem mat2_00 {R : Type*} (a11 a12 a21 a22 : R) :
    mat2 a11 a12 a21 a22 0 0 = a11 := by
  rfl

@[simp]
theorem mat2_01 {R : Type*} (a11 a12 a21 a22 : R) :
    mat2 a11 a12 a21 a22 0 1 = a12 := by
  rfl

@[simp]
theorem mat2_10 {R : Type*} (a11 a12 a21 a22 : R) :
    mat2 a11 a12 a21 a22 1 0 = a21 := by
  rfl

@[simp]
theorem mat2_11 {R : Type*} (a11 a12 a21 a22 : R) :
    mat2 a11 a12 a21 a22 1 1 = a22 := by
  rfl

/-- Construct a `2`-component vector `(x1, x2)` indexed by `Fin 2`. -/
def vec2 {R : Type*} (x1 x2 : R) : Fin 2 → R :=
  fun i ↦
    match i with
    | 0 => x1
    | 1 => x2

theorem vec2_def {R : Type*} (x1 x2 : R) :
    vec2 x1 x2 = fun i ↦
      match i with
      | 0 => x1
      | 1 => x2 := by
  rfl

theorem vec2_apply {R : Type*} (x1 x2 : R) (i : Fin 2) :
    vec2 x1 x2 i =
      match i with
      | 0 => x1
      | 1 => x2 := by
  rfl

@[simp]
theorem vec2_0 {R : Type*} (x1 x2 : R) :
    vec2 x1 x2 0 = x1 := by
  rfl

@[simp]
theorem vec2_1 {R : Type*} (x1 x2 : R) :
    vec2 x1 x2 1 = x2 := by
  rfl

/-! ### Linearized `2 × 2` State-Space Coefficient Matrices -/

/-- Delay-free kinematic state matrix `a = [0, 1; 0, 0]`. -/
def stateMatA : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 1 0 0

theorem stateMatA_def : stateMatA = mat2 0 1 0 0 := by
  rfl

@[simp]
theorem stateMatA_apply (i j : Fin 2) :
    stateMatA i j = mat2 (0 : ℝ) 1 0 0 i j := by
  rfl

/-- Speed-perturbation output vector `c = [0, 1]`. -/
def outputVecC : Fin 2 → ℝ :=
  vec2 0 1

theorem outputVecC_def : outputVecC = vec2 0 1 := by
  rfl

@[simp]
theorem outputVecC_apply (i : Fin 2) :
    outputVecC i = vec2 (0 : ℝ) 1 i := by
  rfl

/-- Speed fluctuation recovery identity `c · [s̃, ṽ]ᵀ = ṽ`. -/
theorem dotProduct_outputVecC (sTilde vTilde : ℝ) :
    dotProduct outputVecC (vec2 sTilde vTilde) = vTilde := by
  simp [dotProduct, Fin.sum_univ_two]

/-- General linearized delayed state matrix `a_H` for human-driven vehicles. -/
def hdmStateMatGen (dfDh dfDv dfDhDot : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 0 (-dfDh) (dfDv - dfDhDot)

theorem hdmStateMatGen_def (dfDh dfDv dfDhDot : ℝ) :
    hdmStateMatGen dfDh dfDv dfDhDot = mat2 0 0 (-dfDh) (dfDv - dfDhDot) := by
  rfl

@[simp]
theorem hdmStateMatGen_apply (dfDh dfDv dfDhDot : ℝ) (i j : Fin 2) :
    hdmStateMatGen dfDh dfDv dfDhDot i j = mat2 0 0 (-dfDh) (dfDv - dfDhDot) i j := by
  rfl

/-- General linearized delayed input matrix `b_H` for human-driven vehicles. -/
def hdmInputMatGen (dfDh dfDhDot : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 0 dfDh dfDhDot

theorem hdmInputMatGen_def (dfDh dfDhDot : ℝ) :
    hdmInputMatGen dfDh dfDhDot = mat2 0 0 dfDh dfDhDot := by
  rfl

@[simp]
theorem hdmInputMatGen_apply (dfDh dfDhDot : ℝ) (i j : Fin 2) :
    hdmInputMatGen dfDh dfDhDot i j = mat2 0 0 dfDh dfDhDot i j := by
  rfl

/-- General linearized delayed state matrix `a_F` for ACC automated vehicles. -/
def accStateMatGen (dfDs0 dfDv0 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 0 dfDs0 dfDv0

theorem accStateMatGen_def (dfDs0 dfDv0 : ℝ) :
    accStateMatGen dfDs0 dfDv0 = mat2 0 0 dfDs0 dfDv0 := by
  rfl

@[simp]
theorem accStateMatGen_apply (dfDs0 dfDv0 : ℝ) (i j : Fin 2) :
    accStateMatGen dfDs0 dfDv0 i j = mat2 0 0 dfDs0 dfDv0 i j := by
  rfl

/-- General linearized delayed forward input matrix `b_F` for ACC automated vehicles. -/
def accInputMatGen (dfDs1 dfDv1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 0 dfDs1 dfDv1

theorem accInputMatGen_def (dfDs1 dfDv1 : ℝ) :
    accInputMatGen dfDs1 dfDv1 = mat2 0 0 dfDs1 dfDv1 := by
  rfl

@[simp]
theorem accInputMatGen_apply (dfDs1 dfDv1 : ℝ) (i j : Fin 2) :
    accInputMatGen dfDs1 dfDv1 i j = mat2 0 0 dfDs1 dfDv1 i j := by
  rfl

/-- General linearized delayed ego-state matrix `a_FB` for ATC connected automated vehicles. -/
def atcStateMatGen (dfDs0 dfDv0 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 0 dfDs0 dfDv0

theorem atcStateMatGen_def (dfDs0 dfDv0 : ℝ) :
    atcStateMatGen dfDs0 dfDv0 = mat2 0 0 dfDs0 dfDv0 := by
  rfl

@[simp]
theorem atcStateMatGen_apply (dfDs0 dfDv0 : ℝ) (i j : Fin 2) :
    atcStateMatGen dfDs0 dfDv0 i j = mat2 0 0 dfDs0 dfDv0 i j := by
  rfl

/-- General linearized delayed forward input matrix `b_F` for ATC connected automated vehicles. -/
def atcInputFwdMatGen (dfDs1 dfDv1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 0 dfDs1 dfDv1

theorem atcInputFwdMatGen_def (dfDs1 dfDv1 : ℝ) :
    atcInputFwdMatGen dfDs1 dfDv1 = mat2 0 0 dfDs1 dfDv1 := by
  rfl

@[simp]
theorem atcInputFwdMatGen_apply (dfDs1 dfDv1 : ℝ) (i j : Fin 2) :
    atcInputFwdMatGen dfDs1 dfDv1 i j = mat2 0 0 dfDs1 dfDv1 i j := by
  rfl

/-- General linearized delayed backward input matrix `b_B` for ATC connected automated vehicles. -/
def atcInputBwdMatGen (dfDsN dfDvN : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 0 dfDsN dfDvN

theorem atcInputBwdMatGen_def (dfDsN dfDvN : ℝ) :
    atcInputBwdMatGen dfDsN dfDvN = mat2 0 0 dfDsN dfDvN := by
  rfl

@[simp]
theorem atcInputBwdMatGen_apply (dfDsN dfDvN : ℝ) (i j : Fin 2) :
    atcInputBwdMatGen dfDsN dfDvN i j = mat2 0 0 dfDsN dfDvN i j := by
  rfl

/-- Optimal Velocity Model (OVM) delayed state matrix `a_H`. -/
def hvStateMat (αH βH κH : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 0 (-αH * κH) (-(αH + βH))

theorem hvStateMat_def (αH βH κH : ℝ) :
    hvStateMat αH βH κH = mat2 0 0 (-αH * κH) (-(αH + βH)) := by
  rfl

@[simp]
theorem hvStateMat_apply (αH βH κH : ℝ) (i j : Fin 2) :
    hvStateMat αH βH κH i j = mat2 0 0 (-αH * κH) (-(αH + βH)) i j := by
  rfl

/-- Optimal Velocity Model (OVM) delayed input matrix `b_H`. -/
def hvInputMat (αH βH κH : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 0 (αH * κH) βH

theorem hvInputMat_def (αH βH κH : ℝ) :
    hvInputMat αH βH κH = mat2 0 0 (αH * κH) βH := by
  rfl

@[simp]
theorem hvInputMat_apply (αH βH κH : ℝ) (i j : Fin 2) :
    hvInputMat αH βH κH i j = mat2 0 0 (αH * κH) βH i j := by
  rfl

/-- ACC controller delayed state matrix `a_F`. -/
def accStateMat (α β κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 0 (-α * κ) (-(α + β))

theorem accStateMat_def (α β κ : ℝ) :
    accStateMat α β κ = mat2 0 0 (-α * κ) (-(α + β)) := by
  rfl

@[simp]
theorem accStateMat_apply (α β κ : ℝ) (i j : Fin 2) :
    accStateMat α β κ i j = mat2 0 0 (-α * κ) (-(α + β)) i j := by
  rfl

/-- ACC controller delayed forward input matrix `b_F`. -/
def accInputMat (α β κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 0 (α * κ) β

theorem accInputMat_def (α β κ : ℝ) :
    accInputMat α β κ = mat2 0 0 (α * κ) β := by
  rfl

@[simp]
theorem accInputMat_apply (α β κ : ℝ) (i j : Fin 2) :
    accInputMat α β κ i j = mat2 0 0 (α * κ) β i j := by
  rfl

/-- ATC controller delayed ego-state matrix `a_FB`. -/
def atcStateMat (α β βB κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 0 (-α * κ) (-(α + β + βB))

theorem atcStateMat_def (α β βB κ : ℝ) :
    atcStateMat α β βB κ = mat2 0 0 (-α * κ) (-(α + β + βB)) := by
  rfl

@[simp]
theorem atcStateMat_apply (α β βB κ : ℝ) (i j : Fin 2) :
    atcStateMat α β βB κ i j = mat2 0 0 (-α * κ) (-(α + β + βB)) i j := by
  rfl

/-- ATC controller delayed forward input matrix `b_F`. -/
def atcInputFwdMat (α β κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 0 (α * κ) β

theorem atcInputFwdMat_def (α β κ : ℝ) :
    atcInputFwdMat α β κ = mat2 0 0 (α * κ) β := by
  rfl

@[simp]
theorem atcInputFwdMat_apply (α β κ : ℝ) (i j : Fin 2) :
    atcInputFwdMat α β κ i j = mat2 0 0 (α * κ) β i j := by
  rfl

/-- ATC controller delayed backward input matrix `b_B`. -/
def atcInputBwdMat (βB : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 0 0 βB

theorem atcInputBwdMat_def (βB : ℝ) :
    atcInputBwdMat βB = mat2 0 0 0 βB := by
  rfl

@[simp]
theorem atcInputBwdMat_apply (βB : ℝ) (i j : Fin 2) :
    atcInputBwdMat βB i j = mat2 0 0 0 βB i j := by
  rfl

/-- Specialization of the general HDM state matrix to the OVM equilibrium partial derivatives
`∂f_H/∂h = α_H κ_H`, `∂f_H/∂v = -α_H`, `∂f_H/∂ḣ = β_H`. -/
theorem hvStateMat_eq_gen (αH βH κH : ℝ) :
    hvStateMat αH βH κH = hdmStateMatGen (αH * κH) (-αH) βH := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- Specialization of the general HDM input matrix to the OVM equilibrium partial derivatives. -/
theorem hvInputMat_eq_gen (αH βH κH : ℝ) :
    hvInputMat αH βH κH = hdmInputMatGen (αH * κH) βH := by
  rfl

/-- Specialization of the general ACC state matrix to the ACC equilibrium partial derivatives
`∂f_ACC/∂s_0 = -α κ`, `∂f_ACC/∂v_0 = -(α + β)`. -/
theorem accStateMat_eq_gen (α β κ : ℝ) :
    accStateMat α β κ = accStateMatGen (-α * κ) (-(α + β)) := by
  rfl

/-- Specialization of the general ACC input matrix to `∂f_ACC/∂s_1 = α κ`, `∂f_ACC/∂v_1 = β`. -/
theorem accInputMat_eq_gen (α β κ : ℝ) :
    accInputMat α β κ = accInputMatGen (α * κ) β := by
  rfl

/-- Specialization of the general ATC ego-state matrix to
`∂f_ATC/∂s_0 = -α κ`, `∂f_ATC/∂v_0 = -(α + β + β_B)`. -/
theorem atcStateMat_eq_gen (α β βB κ : ℝ) :
    atcStateMat α β βB κ = atcStateMatGen (-α * κ) (-(α + β + βB)) := by
  rfl

/-- Specialization of the general ATC forward input matrix to
`∂f_ATC/∂s_1 = α κ`, `∂f_ATC/∂v_1 = β`. -/
theorem atcInputFwdMat_eq_gen (α β κ : ℝ) :
    atcInputFwdMat α β κ = atcInputFwdMatGen (α * κ) β := by
  rfl

/-- Specialization of the general ATC backward input matrix to
`∂f_ATC/∂s_{-N} = 0`, `∂f_ATC/∂v_{-N} = β_B`. -/
theorem atcInputBwdMat_eq_gen (βB : ℝ) :
    atcInputBwdMat βB = atcInputBwdMatGen 0 βB := by
  rfl

/-! ### Laplace-Domain `2 × 2` Matrix Resolvent & Link Transfer Functions -/

/-- General Laplace-domain `2 × 2` matrix resolvent formula for a vehicle link transfer function
with delayed state-matrix bottom row `(m1, m2)`, delayed input-matrix bottom row `(b1, b2)`, and
delay `τ`:
`c (s I - a - e^{-s τ} M)⁻¹ (e^{-s τ} B [1/s, 1]ᵀ)`. -/
noncomputable def linkResolventTF (m1 m2 b1 b2 τ : ℂ) (s : ℂ) : ℂ :=
  dotProduct (vec2 0 1)
    (((s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - mat2 0 1 0 0 -
          Complex.exp (-s * τ) • mat2 0 0 m1 m2)⁻¹).mulVec
      (Complex.exp (-s * τ) • (mat2 0 0 b1 b2).mulVec (vec2 (1 / s) 1)))

theorem linkResolventTF_def (m1 m2 b1 b2 τ : ℂ) :
    linkResolventTF m1 m2 b1 b2 τ = fun s ↦
      dotProduct (vec2 0 1)
        (((s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - mat2 0 1 0 0 -
              Complex.exp (-s * τ) • mat2 0 0 m1 m2)⁻¹).mulVec
          (Complex.exp (-s * τ) • (mat2 0 0 b1 b2).mulVec (vec2 (1 / s) 1))) := by
  rfl

@[simp]
theorem linkResolventTF_apply (m1 m2 b1 b2 τ s : ℂ) :
    linkResolventTF m1 m2 b1 b2 τ s =
      dotProduct (vec2 0 1)
        (((s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - mat2 0 1 0 0 -
              Complex.exp (-s * τ) • mat2 0 0 m1 m2)⁻¹).mulVec
          (Complex.exp (-s * τ) • (mat2 0 0 b1 b2).mulVec (vec2 (1 / s) 1))) := by
  rfl

/-- Explicit `2 × 2` inverse of the Laplace-domain characteristic matrix
`s I - a - e^{-s τ} [0, 0; m1, m2]`. -/
private theorem inv_laplaceMatrix_eq (m1 m2 τ s : ℂ)
    (hdet : s ^ 2 * Complex.exp (s * τ) - m2 * s - m1 ≠ 0) :
    (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - mat2 0 1 0 0 -
        Complex.exp (-s * τ) • mat2 0 0 m1 m2)⁻¹ =
      (s ^ 2 - m2 * s * Complex.exp (-s * τ) - m1 * Complex.exp (-s * τ))⁻¹ •
        mat2 (s - m2 * Complex.exp (-s * τ)) 1 (m1 * Complex.exp (-s * τ)) s := by
  have hexp : Complex.exp (s * τ) * Complex.exp (-s * τ) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hdet' : s ^ 2 - m2 * s * Complex.exp (-s * τ) - m1 * Complex.exp (-s * τ) ≠ 0 := by
    intro hzero
    apply hdet
    have hmul :
        (s ^ 2 - m2 * s * Complex.exp (-s * τ) - m1 * Complex.exp (-s * τ)) *
          Complex.exp (s * τ) = 0 := by
      rw [hzero, zero_mul]
    have hrew :
        (s ^ 2 - m2 * s * Complex.exp (-s * τ) - m1 * Complex.exp (-s * τ)) *
          Complex.exp (s * τ) =
          s ^ 2 * Complex.exp (s * τ) - m2 * s * (Complex.exp (s * τ) * Complex.exp (-s * τ)) -
            m1 * (Complex.exp (s * τ) * Complex.exp (-s * τ)) := by
      ring
    rw [hrew, hexp, mul_one, mul_one] at hmul
    exact hmul
  apply Matrix.inv_eq_right_inv
  have hprod :
      (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - mat2 0 1 0 0 -
          Complex.exp (-s * τ) • mat2 0 0 m1 m2) *
        mat2 (s - m2 * Complex.exp (-s * τ)) 1 (m1 * Complex.exp (-s * τ)) s =
      (s ^ 2 - m2 * s * Complex.exp (-s * τ) - m1 * Complex.exp (-s * τ)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    all_goals ring
  rw [Matrix.mul_smul, hprod, smul_smul, inv_mul_cancel₀ hdet', one_smul]

/-- Closed-form evaluation of the Laplace-domain `2 × 2` matrix resolvent link transfer function. -/
theorem linkResolventTF_eq (m1 m2 b1 b2 τ s : ℂ) (hs : s ≠ 0)
    (hdet : s ^ 2 * Complex.exp (s * τ) - m2 * s - m1 ≠ 0) :
    linkResolventTF m1 m2 b1 b2 τ s =
      (b2 * s + b1) / (s ^ 2 * Complex.exp (s * τ) - m2 * s - m1) := by
  rw [linkResolventTF_apply, inv_laplaceMatrix_eq m1 m2 τ s hdet]
  have hexp : Complex.exp (s * τ) * Complex.exp (-s * τ) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hexp_ne : Complex.exp (-s * τ) ≠ 0 := Complex.exp_ne_zero _
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul, vec2_0, vec2_1, mat2_00, mat2_01, mat2_10, mat2_11,
    zero_mul, one_mul, zero_add]
  have hdenom :
      s ^ 2 - m2 * s * Complex.exp (-s * τ) - m1 * Complex.exp (-s * τ) =
        (s ^ 2 * Complex.exp (s * τ) - m2 * s - m1) * Complex.exp (-s * τ) := by
    calc
      s ^ 2 - m2 * s * Complex.exp (-s * τ) - m1 * Complex.exp (-s * τ)
        = s ^ 2 * (Complex.exp (s * τ) * Complex.exp (-s * τ)) -
            m2 * s * Complex.exp (-s * τ) - m1 * Complex.exp (-s * τ) := by
          rw [hexp, mul_one]
      _ = (s ^ 2 * Complex.exp (s * τ) - m2 * s - m1) * Complex.exp (-s * τ) := by
          ring
  rw [hdenom, mul_inv_rev, div_eq_mul_inv, div_eq_mul_inv]
  have h1 : (Complex.exp (-s * τ))⁻¹ * Complex.exp (-s * τ) = 1 :=
    inv_mul_cancel₀ hexp_ne
  have hs' : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
  linear_combination
    b2 * s * (s ^ 2 * Complex.exp (s * τ) - m2 * s - m1)⁻¹ * h1 +
      b1 * (s ^ 2 * Complex.exp (s * τ) - m2 * s - m1)⁻¹ *
        ((Complex.exp (-s * τ))⁻¹ * Complex.exp (-s * τ)) * hs' +
      b1 * (s ^ 2 * Complex.exp (s * τ) - m2 * s - m1)⁻¹ * h1

/-- Human-driven vehicle link transfer function `T_H(s)` for the Optimal Velocity Model. -/
noncomputable def hvLinkTF (αH βH κH τ : ℝ) (s : ℂ) : ℂ :=
  (βH * s + αH * κH) / (s ^ 2 * Complex.exp (s * τ) + (αH + βH) * s + αH * κH)

theorem hvLinkTF_def (αH βH κH τ : ℝ) :
    hvLinkTF αH βH κH τ = fun s ↦
      (βH * s + αH * κH) / (s ^ 2 * Complex.exp (s * τ) + (αH + βH) * s + αH * κH) := by
  rfl

@[simp]
theorem hvLinkTF_apply (αH βH κH τ : ℝ) (s : ℂ) :
    hvLinkTF αH βH κH τ s =
      (βH * s + αH * κH) / (s ^ 2 * Complex.exp (s * τ) + (αH + βH) * s + αH * κH) := by
  rfl

/-- Adaptive Cruise Control (ACC) link transfer function `T(s)`. -/
noncomputable def accLinkTF (α β κ σ : ℝ) (s : ℂ) : ℂ :=
  (β * s + α * κ) / (s ^ 2 * Complex.exp (s * σ) + (α + β) * s + α * κ)

theorem accLinkTF_def (α β κ σ : ℝ) :
    accLinkTF α β κ σ = fun s ↦
      (β * s + α * κ) / (s ^ 2 * Complex.exp (s * σ) + (α + β) * s + α * κ) := by
  rfl

@[simp]
theorem accLinkTF_apply (α β κ σ : ℝ) (s : ℂ) :
    accLinkTF α β κ σ s =
      (β * s + α * κ) / (s ^ 2 * Complex.exp (s * σ) + (α + β) * s + α * κ) := by
  rfl

/-- Forward link transfer function `T_F(s)` for Augmented Traffic Control (ATC). -/
noncomputable def atcFwdLinkTF (α β βB κ σ : ℝ) (s : ℂ) : ℂ :=
  (β * s + α * κ) / (s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ)

theorem atcFwdLinkTF_def (α β βB κ σ : ℝ) :
    atcFwdLinkTF α β βB κ σ = fun s ↦
      (β * s + α * κ) / (s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ) := by
  rfl

@[simp]
theorem atcFwdLinkTF_apply (α β βB κ σ : ℝ) (s : ℂ) :
    atcFwdLinkTF α β βB κ σ s =
      (β * s + α * κ) / (s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ) := by
  rfl

/-- Backward link transfer function `T_B(s)` for Augmented Traffic Control (ATC). -/
noncomputable def atcBwdLinkTF (α β βB κ σ : ℝ) (s : ℂ) : ℂ :=
  (βB * s) / (s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ)

theorem atcBwdLinkTF_def (α β βB κ σ : ℝ) :
    atcBwdLinkTF α β βB κ σ = fun s ↦
      (βB * s) / (s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ) := by
  rfl

@[simp]
theorem atcBwdLinkTF_apply (α β βB κ σ : ℝ) (s : ℂ) :
    atcBwdLinkTF α β βB κ σ s =
      (βB * s) / (s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ) := by
  rfl

/-- Derivation of `hvLinkTF` from `linkResolventTF` and the OVM matrices `hvStateMat` and
`hvInputMat`. -/
theorem hvLinkTF_eq_resolvent (αH βH κH τ : ℝ) (s : ℂ) (hs : s ≠ 0)
    (hdenom : s ^ 2 * Complex.exp (s * τ) + (αH + βH) * s + αH * κH ≠ 0) :
    hvLinkTF αH βH κH τ s =
      linkResolventTF (hvStateMat αH βH κH 1 0) (hvStateMat αH βH κH 1 1)
        (hvInputMat αH βH κH 1 0) (hvInputMat αH βH κH 1 1) τ s := by
  have hdet :
      s ^ 2 * Complex.exp (s * τ) - (hvStateMat αH βH κH 1 1 : ℂ) * s -
          (hvStateMat αH βH κH 1 0 : ℂ) ≠ 0 := by
    convert hdenom using 1
    simp
    ring
  rw [linkResolventTF_eq _ _ _ _ _ _ hs hdet, hvLinkTF_apply]
  congr 1 <;> simp
  ring

/-- Derivation of `accLinkTF` from `linkResolventTF` and the ACC matrices `accStateMat` and
`accInputMat`. -/
theorem accLinkTF_eq_resolvent (α β κ σ : ℝ) (s : ℂ) (hs : s ≠ 0)
    (hdenom : s ^ 2 * Complex.exp (s * σ) + (α + β) * s + α * κ ≠ 0) :
    accLinkTF α β κ σ s =
      linkResolventTF (accStateMat α β κ 1 0) (accStateMat α β κ 1 1)
        (accInputMat α β κ 1 0) (accInputMat α β κ 1 1) σ s := by
  have hdet :
      s ^ 2 * Complex.exp (s * σ) - (accStateMat α β κ 1 1 : ℂ) * s -
          (accStateMat α β κ 1 0 : ℂ) ≠ 0 := by
    convert hdenom using 1
    simp
    ring
  rw [linkResolventTF_eq _ _ _ _ _ _ hs hdet, accLinkTF_apply]
  congr 1 <;> simp
  ring

/-- Derivation of `atcFwdLinkTF` from `linkResolventTF` and the ATC matrices `atcStateMat` and
`atcInputFwdMat`. -/
theorem atcFwdLinkTF_eq_resolvent (α β βB κ σ : ℝ) (s : ℂ) (hs : s ≠ 0)
    (hdenom : s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ ≠ 0) :
    atcFwdLinkTF α β βB κ σ s =
      linkResolventTF (atcStateMat α β βB κ 1 0) (atcStateMat α β βB κ 1 1)
        (atcInputFwdMat α β κ 1 0) (atcInputFwdMat α β κ 1 1) σ s := by
  have hdet :
      s ^ 2 * Complex.exp (s * σ) - (atcStateMat α β βB κ 1 1 : ℂ) * s -
          (atcStateMat α β βB κ 1 0 : ℂ) ≠ 0 := by
    convert hdenom using 1
    simp
    ring
  rw [linkResolventTF_eq _ _ _ _ _ _ hs hdet, atcFwdLinkTF_apply]
  congr 1 <;> simp
  ring

/-- Derivation of `atcBwdLinkTF` from `linkResolventTF` and the ATC matrices `atcStateMat` and
`atcInputBwdMat`. -/
theorem atcBwdLinkTF_eq_resolvent (α β βB κ σ : ℝ) (s : ℂ) (hs : s ≠ 0)
    (hdenom : s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ ≠ 0) :
    atcBwdLinkTF α β βB κ σ s =
      linkResolventTF (atcStateMat α β βB κ 1 0) (atcStateMat α β βB κ 1 1)
        (atcInputBwdMat βB 1 0) (atcInputBwdMat βB 1 1) σ s := by
  have hdet :
      s ^ 2 * Complex.exp (s * σ) - (atcStateMat α β βB κ 1 1 : ℂ) * s -
          (atcStateMat α β βB κ 1 0 : ℂ) ≠ 0 := by
    convert hdenom using 1
    simp
    ring
  rw [linkResolventTF_eq _ _ _ _ _ _ hs hdet, atcBwdLinkTF_apply]
  congr 1 <;> simp
  ring

/-- Exact rational relation `T(s) = T_F(s) / (1 - T_B(s))` linking the ACC link transfer function
to the forward and backward ATC link transfer functions. -/
theorem accLinkTF_eq_atcFwd_div_one_sub_atcBwd (α β βB κ σ : ℝ) (s : ℂ)
    (hAtc : s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ ≠ 0)
    (hAcc : s ^ 2 * Complex.exp (s * σ) + (α + β) * s + α * κ ≠ 0) :
    accLinkTF α β κ σ s =
      atcFwdLinkTF α β βB κ σ s / (1 - atcBwdLinkTF α β βB κ σ s) := by
  simp only [accLinkTF_apply, atcFwdLinkTF_apply, atcBwdLinkTF_apply]
  have h1 :
      1 - βB * s / (s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ) =
        (s ^ 2 * Complex.exp (s * σ) + (α + β) * s + α * κ) /
          (s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ) := by
    rw [one_sub_div hAtc]
    congr 1
    ring
  have h1_ne :
      1 - βB * s / (s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ) ≠ 0 := by
    rw [h1]
    exact div_ne_zero hAcc hAtc
  rw [eq_div_iff h1_ne, h1, div_mul_div_comm, mul_comm (β * s + α * κ),
    mul_div_mul_left _ _ hAcc]

/-! ### Head-to-Tail Transfer Functions, Interconnections, and Special Cases -/

/-- Overall transfer function `Γ(s) = T_H(s)^N` of a homogeneous chain of `N` human-driven
vehicles. -/
def hvChainTF (TH : ℂ → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  TH s ^ N

theorem hvChainTF_def (TH : ℂ → ℂ) (N : ℕ) :
    hvChainTF TH N = fun s ↦ TH s ^ N := by
  rfl

@[simp]
theorem hvChainTF_apply (TH : ℂ → ℂ) (N : ℕ) (s : ℂ) :
    hvChainTF TH N s = TH s ^ N := by
  rfl

/-- Overall transfer function `Γ(s) = ∏_{n=0}^{N-1} T_{H,n}(s)` of a heterogeneous chain of `N`
human-driven vehicles. -/
def hvChainHetTF (THn : ℕ → ℂ → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  ∏ n ∈ Finset.range N, THn n s

theorem hvChainHetTF_def (THn : ℕ → ℂ → ℂ) (N : ℕ) :
    hvChainHetTF THn N = fun s ↦ ∏ n ∈ Finset.range N, THn n s := by
  rfl

@[simp]
theorem hvChainHetTF_apply (THn : ℕ → ℂ → ℂ) (N : ℕ) (s : ℂ) :
    hvChainHetTF THn N s = ∏ n ∈ Finset.range N, THn n s := by
  rfl

/-- Head-to-tail transfer function `G(s) = T(s) Γ(s)` for vehicle control with ACC followed by a
human-driven vehicle chain. -/
def accHeadToTailTF (T Γ : ℂ → ℂ) (s : ℂ) : ℂ :=
  T s * Γ s

theorem accHeadToTailTF_def (T Γ : ℂ → ℂ) :
    accHeadToTailTF T Γ = fun s ↦ T s * Γ s := by
  rfl

@[simp]
theorem accHeadToTailTF_apply (T Γ : ℂ → ℂ) (s : ℂ) :
    accHeadToTailTF T Γ s = T s * Γ s := by
  rfl

/-- Head-to-tail transfer function `G(s) = T_F(s) Γ(s) / (1 - T_B(s) Γ(s))` for traffic control
with ATC followed by a human-driven vehicle chain (forming a virtual ring). -/
noncomputable def atcHeadToTailTF (TF TB Γ : ℂ → ℂ) (s : ℂ) : ℂ :=
  TF s * Γ s / (1 - TB s * Γ s)

theorem atcHeadToTailTF_def (TF TB Γ : ℂ → ℂ) :
    atcHeadToTailTF TF TB Γ = fun s ↦ TF s * Γ s / (1 - TB s * Γ s) := by
  rfl

@[simp]
theorem atcHeadToTailTF_apply (TF TB Γ : ℂ → ℂ) (s : ℂ) :
    atcHeadToTailTF TF TB Γ s = TF s * Γ s / (1 - TB s * Γ s) := by
  rfl

/-- A heterogeneous human-driver chain with identical link transfer functions `T_{H,n} = T_H`
reduces to `hvChainTF`. -/
theorem hvChainHetTF_const (THn : ℕ → ℂ → ℂ) (TH : ℂ → ℂ) (N : ℕ)
    (hconst : ∀ n, THn n = TH) :
    hvChainHetTF THn N = hvChainTF TH N := by
  ext s
  simp [hconst]

/-- Laplace-domain elimination for ACC: if `V_0 = T(s) V_1` and `V_{-N} = Γ(s) V_0`, then
`V_{-N} = G_ACC(s) V_1`. -/
theorem acc_response_elimination (T Γ : ℂ → ℂ) (s V0 V1 VnegN : ℂ)
    (hAcc : V0 = T s * V1) (hHv : VnegN = Γ s * V0) :
    VnegN = accHeadToTailTF T Γ s * V1 := by
  rw [hHv, hAcc, accHeadToTailTF_apply]
  ring

/-- Laplace-domain algebraic elimination for ATC: if `V_0 = T_F(s) V_1 + T_B(s) V_{-N}`,
`V_{-N} = Γ(s) V_0`, and `1 - T_B(s) Γ(s) ≠ 0`, then `V_{-N} = G_ATC(s) V_1`. -/
theorem atc_response_elimination (TF TB Γ : ℂ → ℂ) (s V0 V1 VnegN : ℂ)
    (hAtc : V0 = TF s * V1 + TB s * VnegN) (hHv : VnegN = Γ s * V0)
    (hDenom : 1 - TB s * Γ s ≠ 0) :
    VnegN = atcHeadToTailTF TF TB Γ s * V1 := by
  have hlin : VnegN * (1 - TB s * Γ s) = TF s * Γ s * V1 := by
    calc
      VnegN * (1 - TB s * Γ s) = VnegN - TB s * Γ s * VnegN := by ring
      _ = Γ s * (TF s * V1 + TB s * VnegN) - TB s * Γ s * VnegN := by
        rw [← hAtc, ← hHv]
      _ = TF s * Γ s * V1 := by ring
  rw [atcHeadToTailTF_apply, div_mul_eq_mul_div, eq_div_iff hDenom]
  exact hlin

/-- Periodic ring boundary condition `V_{-N} = V_1` combined with `V_{-N} = G(s) V_1` for a
nonzero perturbation `V_1 ≠ 0` yields the ring characteristic equation `G(s) = 1`. -/
theorem ring_charEq_of_periodic (G : ℂ → ℂ) (s V1 VnegN : ℂ)
    (hOverall : VnegN = G s * V1) (hPeriodic : VnegN = V1) (hV1 : V1 ≠ 0) :
    G s = 1 := by
  apply mul_right_cancel₀ hV1
  rw [one_mul, ← hOverall, hPeriodic]

/-- When `β_B = 0`, the backward ATC link transfer function vanishes, the forward ATC link transfer
function coincides with `accLinkTF`, and the ATC head-to-tail transfer function reduces to the ACC
head-to-tail transfer function. -/
theorem atcHeadToTailTF_betaB_zero (α β κ σ : ℝ) (Γ : ℂ → ℂ) (s : ℂ) :
    atcBwdLinkTF α β 0 κ σ s = 0 ∧
      atcFwdLinkTF α β 0 κ σ s = accLinkTF α β κ σ s ∧
      atcHeadToTailTF (atcFwdLinkTF α β 0 κ σ) (atcBwdLinkTF α β 0 κ σ) Γ s =
        accHeadToTailTF (accLinkTF α β κ σ) Γ s := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- More generally, whenever `T_B(s) = 0` and `T_F(s) = T(s)`, `atcHeadToTailTF` reduces to
`accHeadToTailTF`. -/
theorem atcHeadToTailTF_of_bwd_zero (T TF TB Γ : ℂ → ℂ) (s : ℂ)
    (hTB : TB s = 0) (hTF : TF s = T s) :
    atcHeadToTailTF TF TB Γ s = accHeadToTailTF T Γ s := by
  simp [hTB, hTF]

/-- When `N = 0` (no human-driven traffic behind the ego vehicle), `Γ(s) = 1` and the ACC
head-to-tail transfer function reduces to the single-vehicle link transfer function `T(s)`. -/
theorem accHeadToTailTF_zero_vehicles (T TH : ℂ → ℂ) (s : ℂ) :
    accHeadToTailTF T (hvChainTF TH 0) s = T s := by
  simp

/-- When `N = 0` (no human-driven traffic behind the ego CAV) and `T(s) = T_F(s) / (1 - T_B(s))`,
the ATC head-to-tail transfer function reduces to `T(s)`. -/
theorem atcHeadToTailTF_zero_vehicles (T TF TB TH : ℂ → ℂ) (s : ℂ)
    (hRel : T s = TF s / (1 - TB s)) :
    atcHeadToTailTF TF TB (hvChainTF TH 0) s = T s := by
  simp [hRel]

/-- Explicit `N = 0` reduction of the OVM/ACC/ATC head-to-tail transfer function to `accLinkTF`
when the ACC and ATC characteristic denominators are nonzero. -/
theorem atcHeadToTailTF_zero_vehicles_explicit (α β βB κ σ : ℝ) (TH : ℂ → ℂ) (s : ℂ)
    (hAtc : s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ ≠ 0)
    (hAcc : s ^ 2 * Complex.exp (s * σ) + (α + β) * s + α * κ ≠ 0) :
    atcHeadToTailTF (atcFwdLinkTF α β βB κ σ) (atcBwdLinkTF α β βB κ σ) (hvChainTF TH 0) s =
      accLinkTF α β κ σ s :=
  atcHeadToTailTF_zero_vehicles _ _ _ TH s
    (accLinkTF_eq_atcFwd_div_one_sub_atcBwd α β βB κ σ s hAtc hAcc)

/-- Virtual-ring denominator equivalence: for a feedback transfer function `T_B` and chain transfer
function `Γ`, the ATC head-to-tail denominator `1 - T_B(s) Γ(s)` vanishes if and only if the
associated virtual-ring ACC characteristic equation `1 - accHeadToTailTF T_B Γ s = 0` holds. -/
theorem atcHeadToTailTF_ring_denom (α β βB κ σ : ℝ) (Γ : ℂ → ℂ) (s : ℂ) :
    1 - atcBwdLinkTF α β βB κ σ s * Γ s = 0 ↔
      1 - accHeadToTailTF (atcBwdLinkTF α β βB κ σ) Γ s = 0 := by
  simp

/-- Equivalence between the ring characteristic equation `G_ATC(s) = 1` and `(T_F(s) + T_B(s)) Γ(s)
= 1` whenever the virtual-ring denominator `1 - T_B(s) Γ(s)` is nonzero. -/
theorem atcHeadToTailTF_eq_one_iff (TF TB Γ : ℂ → ℂ) (s : ℂ)
    (hDenom : 1 - TB s * Γ s ≠ 0) :
    atcHeadToTailTF TF TB Γ s = 1 ↔ (TF s + TB s) * Γ s = 1 := by
  rw [atcHeadToTailTF_apply, div_eq_iff hDenom, one_mul]
  constructor <;> intro h <;> linear_combination h

end Papers.arxiv_2204_11177
end
