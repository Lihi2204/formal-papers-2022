module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Babbar, Sudarshan Kumar Kenettinkara,
   Praveen Chandrashekar, "Lax-Wendroff flux reconstruction method for hyperbolic conservation
   laws", arXiv:2207.02954, https://arxiv.org/abs/2207.02954, DOI:
   https://doi.org/10.1016/j.jcp.2022.111423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver

import Mathlib.Tactic.Module

/-!
# 1D Euler Equations and Numerical Fluxes for Lax–Wendroff Flux Reconstruction

Formalization of the 1D compressible Euler equations for a polytropic gas and the numerical
interface fluxes used in Lax–Wendroff flux reconstruction (Rusanov, Roe, HLL, and HLLC),
connecting directly to `NumericalAnalysis.FiniteVolume` on `Fin 3 → ℝ` and real modules.

## Main declarations

- **1D Euler equations**: `Papers.«arxiv-2207.02954».euler1DConserved`,
  `Papers.«arxiv-2207.02954».euler1DPressure`,
  `Papers.«arxiv-2207.02954».euler1DFlux`,
  `Papers.«arxiv-2207.02954».euler1DFluxPrim`,
  `Papers.«arxiv-2207.02954».euler1DFlux_conserved_eq_prim`,
  `Papers.«arxiv-2207.02954».euler1DEnthalpy`,
  `Papers.«arxiv-2207.02954».euler1DSoundSpeed`,
  `Papers.«arxiv-2207.02954».euler1DWaveSpeed`,
  `Papers.«arxiv-2207.02954».euler1DFluxJacobian`.
- **Rusanov flux**: `Papers.«arxiv-2207.02954».lwRusanovFlux`,
  `Papers.«arxiv-2207.02954».lwRusanovFlux_self`,
  `Papers.«arxiv-2207.02954».lwRusanovFlux_reverse`,
  `Papers.«arxiv-2207.02954».lwRusanovFlux_eq_finiteVolume`,
  `Papers.«arxiv-2207.02954».lwRusanovFlux_component_eq_finiteVolume`,
  `Papers.«arxiv-2207.02954».eulerRusanovFlux`.
- **Roe flux and exact Roe linearization**:
  `Papers.«arxiv-2207.02954».roeAvgVel`,
  `Papers.«arxiv-2207.02954».roeAvgEnthalpy`,
  `Papers.«arxiv-2207.02954».roeAvgSoundSpeedSq`,
  `Papers.«arxiv-2207.02954».roeAvgSoundSpeedSq_pos`,
  `Papers.«arxiv-2207.02954».roeRightEig`,
  `Papers.«arxiv-2207.02954».roeLeftEig`,
  `Papers.«arxiv-2207.02954».roeAbsEigvals`,
  `Papers.«arxiv-2207.02954».roeLeftEig_mul_roeRightEig`,
  `Papers.«arxiv-2207.02954».roeRightEig_mul_roeLeftEig`,
  `Papers.«arxiv-2207.02954».roeRightEig_mul_diagonal_mul_roeLeftEig`,
  `Papers.«arxiv-2207.02954».euler1DFlux_sub_eq_roeJacobian_mulVec`,
  `Papers.«arxiv-2207.02954».eulerRoeFlux`,
  `Papers.«arxiv-2207.02954».eulerRoeFlux_self`,
  `Papers.«arxiv-2207.02954».eulerRoeFlux_stationary_contact`.
- **HLL flux**: `Papers.«arxiv-2207.02954».lwHLLState`,
  `Papers.«arxiv-2207.02954».lwHLLStarFlux`,
  `Papers.«arxiv-2207.02954».lwHLLFlux`,
  `Papers.«arxiv-2207.02954».lwHLLState_eq_finiteVolume`,
  `Papers.«arxiv-2207.02954».lwHLLStarFlux_eq_finiteVolume`,
  `Papers.«arxiv-2207.02954».lwHLLFlux_eq_finiteVolume`.
- **HLLC flux for LWFR**: `Papers.«arxiv-2207.02954».lwHLLCUStar`,
  `Papers.«arxiv-2207.02954».lwHLLCPStar`,
  `Papers.«arxiv-2207.02954».lwHLLCRhoStar`,
  `Papers.«arxiv-2207.02954».lwHLLCEStar`,
  `Papers.«arxiv-2207.02954».lwHLLCStarState`,
  `Papers.«arxiv-2207.02954».lwHLLCStarFlux`,
  `Papers.«arxiv-2207.02954».lwHLLCFlux`,
  `Papers.«arxiv-2207.02954».lwHLLCPStar_eq_left`,
  `Papers.«arxiv-2207.02954».lwHLLCPStar_eq_right`,
  `Papers.«arxiv-2207.02954».lwHLLCStarFlux_rankineHugoniot`,
  `Papers.«arxiv-2207.02954».lwHLLCStarFlux_eq_finiteVolume`,
  `Papers.«arxiv-2207.02954».lwHLLC_integral_consistency`,
  `Papers.«arxiv-2207.02954».lwHLLCStarFlux_contact_jump`,
  `Papers.«arxiv-2207.02954».lwHLLCFlux_self`,
  `Papers.«arxiv-2207.02954».lwHLLCFlux_stationary_contact`.

## Source correspondence

- `paper.tex`:
  - Section 9 (`\label{sec:res1dsys}`, `\label{eq:1deuler}`, `\label{eq:state}`): 1D Euler
    equations, polytropic equation of state, primitive and conserved fluxes.
  - Section 9.6: stationary contact discontinuity test for Roe and HLLC numerical fluxes.
  - Appendix A (`\label{apendix:numfluxes}`): Rusanov flux (Appendix A.1), Roe flux
    (Appendix A.2), HLL flux (Appendix A.3), and HLLC flux with `\label{eq:pstar}`
    (Appendix A.4).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2207_02954

open NumericalAnalysis

private lemma fin3_vec_ext {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma fin3_mat_ext {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private lemma fin3_mul_diagonal_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ)
    (i j : Fin 3) :
    (A * Matrix.diagonal d * B) i j =
      A i 0 * d 0 * B 0 j + A i 1 * d 1 * B 1 j + A i 2 * d 2 * B 2 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply]

/-! ### 1. 1D Euler Equations for a Polytropic Gas -/

section Euler1D

/-- Conserved state vector $U = (\rho, \rho v, E)^\top \in \mathbb{R}^3$ for a polytropic gas
with adiabatic index $\gamma$ and total energy $E = \frac{p}{\gamma - 1} + \frac{1}{2}\rho v^2$. -/
noncomputable def euler1DConserved (γ ρ v p : ℝ) : Fin 3 → ℝ :=
  ![ρ, ρ * v, p / (γ - 1) + (1 / 2 : ℝ) * ρ * v ^ 2]

theorem euler1DConserved_def (γ ρ v p : ℝ) :
    euler1DConserved γ ρ v p = ![ρ, ρ * v, p / (γ - 1) + (1 / 2 : ℝ) * ρ * v ^ 2] := rfl

@[grind =]
theorem euler1DConserved_apply (γ ρ v p : ℝ) (i : Fin 3) :
    euler1DConserved γ ρ v p i = ![ρ, ρ * v, p / (γ - 1) + (1 / 2 : ℝ) * ρ * v ^ 2] i := rfl

@[simp]
theorem euler1DConserved_zero (γ ρ v p : ℝ) : euler1DConserved γ ρ v p 0 = ρ := rfl

@[simp]
theorem euler1DConserved_one (γ ρ v p : ℝ) : euler1DConserved γ ρ v p 1 = ρ * v := rfl

@[simp]
theorem euler1DConserved_two (γ ρ v p : ℝ) :
    euler1DConserved γ ρ v p 2 = p / (γ - 1) + (1 / 2 : ℝ) * ρ * v ^ 2 := rfl

/-- Thermodynamic pressure $p = (\gamma - 1)(E - \frac{1}{2} m^2 / \rho)$ recovered from
conserved state $U = (\rho, m, E)^\top$. -/
noncomputable def euler1DPressure (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (U 2 - (1 / 2 : ℝ) * U 1 ^ 2 / U 0)

theorem euler1DPressure_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DPressure γ U = (γ - 1) * (U 2 - (1 / 2 : ℝ) * U 1 ^ 2 / U 0) := rfl

/-- Recovering pressure from `euler1DConserved γ ρ v p` when `γ ≠ 1`. -/
@[simp]
theorem euler1DPressure_euler1DConserved {γ : ℝ} (hγ : γ ≠ 1) (ρ v p : ℝ) :
    euler1DPressure γ (euler1DConserved γ ρ v p) = p := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [euler1DPressure_def, euler1DConserved_zero, euler1DConserved_one, euler1DConserved_two]
  by_cases hρ : ρ = 0
  · subst hρ
    simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero, sub_zero, add_zero]
    exact mul_div_cancel₀ p hγ1
  · field_simp [hρ, hγ1]
    ring

/-- Reconstructing a conserved state from its density, velocity, and pressure when `U 0 ≠ 0` and
`γ ≠ 1`. -/
theorem euler1DConserved_euler1DPressure {γ : ℝ} (hγ : γ ≠ 1) {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    euler1DConserved γ (U 0) (U 1 / U 0) (euler1DPressure γ U) = U := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  refine fin3_vec_ext rfl ?_ ?_
  · rw [euler1DConserved_one]
    exact mul_div_cancel₀ (U 1) hρ
  · rw [euler1DConserved_two, euler1DPressure_def]
    field_simp [hρ, hγ1]
    ring

/-- Physical flux $f(U) = (\rho v, p + \rho v^2, (E + p)v)^\top$ in conserved variables
$U = (\rho, \rho v, E)^\top$. -/
noncomputable def euler1DFlux (γ : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let p := euler1DPressure γ U
  ![U 1, p + U 1 ^ 2 / U 0, (U 2 + p) * (U 1 / U 0)]

theorem euler1DFlux_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U =
      let p := euler1DPressure γ U
      ![U 1, p + U 1 ^ 2 / U 0, (U 2 + p) * (U 1 / U 0)] := rfl

@[grind =]
theorem euler1DFlux_apply (γ : ℝ) (U : Fin 3 → ℝ) (i : Fin 3) :
    euler1DFlux γ U i =
      (let p := euler1DPressure γ U
       ![U 1, p + U 1 ^ 2 / U 0, (U 2 + p) * (U 1 / U 0)] i) := rfl

@[simp]
theorem euler1DFlux_zero (γ : ℝ) (U : Fin 3 → ℝ) : euler1DFlux γ U 0 = U 1 := rfl

@[simp]
theorem euler1DFlux_one (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U 1 = euler1DPressure γ U + U 1 ^ 2 / U 0 := rfl

@[simp]
theorem euler1DFlux_two (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U 2 = (U 2 + euler1DPressure γ U) * (U 1 / U 0) := rfl

/-- Physical flux $f(\rho, v, p) = (\rho v, p + \rho v^2, (E + p)v)^\top$ in primitive variables
with $E = \frac{p}{\gamma - 1} + \frac{1}{2}\rho v^2$. -/
noncomputable def euler1DFluxPrim (γ ρ v p : ℝ) : Fin 3 → ℝ :=
  let E := p / (γ - 1) + (1 / 2 : ℝ) * ρ * v ^ 2
  ![ρ * v, p + ρ * v ^ 2, (E + p) * v]

theorem euler1DFluxPrim_def (γ ρ v p : ℝ) :
    euler1DFluxPrim γ ρ v p =
      let E := p / (γ - 1) + (1 / 2 : ℝ) * ρ * v ^ 2
      ![ρ * v, p + ρ * v ^ 2, (E + p) * v] := rfl

@[grind =]
theorem euler1DFluxPrim_apply (γ ρ v p : ℝ) (i : Fin 3) :
    euler1DFluxPrim γ ρ v p i =
      (let E := p / (γ - 1) + (1 / 2 : ℝ) * ρ * v ^ 2
       ![ρ * v, p + ρ * v ^ 2, (E + p) * v] i) := rfl

@[simp]
theorem euler1DFluxPrim_zero (γ ρ v p : ℝ) : euler1DFluxPrim γ ρ v p 0 = ρ * v := rfl

@[simp]
theorem euler1DFluxPrim_one (γ ρ v p : ℝ) : euler1DFluxPrim γ ρ v p 1 = p + ρ * v ^ 2 := rfl

@[simp]
theorem euler1DFluxPrim_two (γ ρ v p : ℝ) :
    euler1DFluxPrim γ ρ v p 2 = (p / (γ - 1) + (1 / 2 : ℝ) * ρ * v ^ 2 + p) * v := rfl

/-- Equivalence of conserved and primitive 1D Euler fluxes whenever `ρ ≠ 0` and `γ ≠ 1`. -/
theorem euler1DFlux_conserved_eq_prim {γ ρ : ℝ} (hρ : ρ ≠ 0) (hγ : γ ≠ 1) (v p : ℝ) :
    euler1DFlux γ (euler1DConserved γ ρ v p) = euler1DFluxPrim γ ρ v p := by
  refine fin3_vec_ext rfl ?_ ?_
  · simp only [euler1DFlux_one, euler1DPressure_euler1DConserved hγ, euler1DConserved_zero,
      euler1DConserved_one, euler1DFluxPrim_one]
    field_simp [hρ]
  · simp only [euler1DFlux_two, euler1DPressure_euler1DConserved hγ, euler1DConserved_zero,
      euler1DConserved_one, euler1DConserved_two, euler1DFluxPrim_two]
    field_simp [hρ]

/-- Specific total enthalpy $H = (E + p) / \rho$ of a conserved 1D Euler state `U`. -/
noncomputable def euler1DEnthalpy (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  (U 2 + euler1DPressure γ U) / U 0

theorem euler1DEnthalpy_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DEnthalpy γ U = (U 2 + euler1DPressure γ U) / U 0 := rfl

/-- Enthalpy identity $(\gamma - 1)(H - \frac{1}{2} v^2) = \gamma p / \rho$ when `U 0 ≠ 0`. -/
theorem euler1DEnthalpy_sub_half_sq (γ : ℝ) {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    (γ - 1) * (euler1DEnthalpy γ U - (1 / 2 : ℝ) * (U 1 / U 0) ^ 2) =
      γ * euler1DPressure γ U / U 0 := by
  rw [euler1DEnthalpy_def, euler1DPressure_def]
  field_simp [hρ]
  ring

/-- Enthalpy in primitive variables when `ρ ≠ 0` and `γ ≠ 1`. -/
theorem euler1DEnthalpy_euler1DConserved {γ ρ : ℝ} (hρ : ρ ≠ 0) (hγ : γ ≠ 1) (v p : ℝ) :
    euler1DEnthalpy γ (euler1DConserved γ ρ v p) =
      γ * p / ((γ - 1) * ρ) + (1 / 2 : ℝ) * v ^ 2 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [euler1DEnthalpy_def, euler1DPressure_euler1DConserved hγ, euler1DConserved_zero,
    euler1DConserved_two]
  field_simp [hρ, hγ1]
  ring

/-- Adiabatic sound speed $c = \sqrt{\gamma p / \rho}$ of a conserved 1D Euler state `U`. -/
noncomputable def euler1DSoundSpeed (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (γ * euler1DPressure γ U / U 0)

theorem euler1DSoundSpeed_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DSoundSpeed γ U = Real.sqrt (γ * euler1DPressure γ U / U 0) := rfl

theorem euler1DSoundSpeed_nonneg (γ : ℝ) (U : Fin 3 → ℝ) :
    0 ≤ euler1DSoundSpeed γ U :=
  Real.sqrt_nonneg _

theorem euler1DSoundSpeed_sq {γ : ℝ} (hγ : 0 ≤ γ) {U : Fin 3 → ℝ} (hρ : 0 < U 0)
    (hp : 0 ≤ euler1DPressure γ U) :
    euler1DSoundSpeed γ U ^ 2 = γ * euler1DPressure γ U / U 0 :=
  Real.sq_sqrt (div_nonneg (mul_nonneg hγ hp) hρ.le)

theorem euler1DSoundSpeed_euler1DConserved {γ : ℝ} (hγ : γ ≠ 1) (ρ v p : ℝ) :
    euler1DSoundSpeed γ (euler1DConserved γ ρ v p) = Real.sqrt (γ * p / ρ) := by
  rw [euler1DSoundSpeed_def, euler1DPressure_euler1DConserved hγ, euler1DConserved_zero]

/-- Maximum characteristic wave speed (spectral radius of the flux Jacobian)
$\sigma(U) = |v| + c$ of a conserved 1D Euler state `U`. -/
noncomputable def euler1DWaveSpeed (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  |U 1 / U 0| + euler1DSoundSpeed γ U

theorem euler1DWaveSpeed_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DWaveSpeed γ U = |U 1 / U 0| + euler1DSoundSpeed γ U := rfl

theorem euler1DWaveSpeed_nonneg (γ : ℝ) (U : Fin 3 → ℝ) :
    0 ≤ euler1DWaveSpeed γ U :=
  add_nonneg (abs_nonneg _) (euler1DSoundSpeed_nonneg γ U)

theorem euler1DWaveSpeed_euler1DConserved {γ ρ : ℝ} (hρ : ρ ≠ 0) (hγ : γ ≠ 1) (v p : ℝ) :
    euler1DWaveSpeed γ (euler1DConserved γ ρ v p) = |v| + Real.sqrt (γ * p / ρ) := by
  rw [euler1DWaveSpeed_def, euler1DSoundSpeed_euler1DConserved hγ, euler1DConserved_one,
    euler1DConserved_zero, mul_div_cancel_left₀ v hρ]

/-- 1D Euler flux Jacobian $A(\gamma, v, H) = \frac{\partial f}{\partial U}$ parameterized by
adiabatic constant `γ`, velocity `v`, and specific total enthalpy `H`. -/
noncomputable def euler1DFluxJacobian (γ v H : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![0, 1, 0],
      ![(γ - 3) / 2 * v ^ 2, (3 - γ) * v, γ - 1],
      ![((γ - 1) / 2 * v ^ 2 - H) * v, H - (γ - 1) * v ^ 2, γ * v]]

theorem euler1DFluxJacobian_def (γ v H : ℝ) :
    euler1DFluxJacobian γ v H =
      Matrix.of
        ![![0, 1, 0],
          ![(γ - 3) / 2 * v ^ 2, (3 - γ) * v, γ - 1],
          ![((γ - 1) / 2 * v ^ 2 - H) * v, H - (γ - 1) * v ^ 2, γ * v]] := rfl

@[grind =]
theorem euler1DFluxJacobian_apply (γ v H : ℝ) (i j : Fin 3) :
    euler1DFluxJacobian γ v H i j =
      ![![0, 1, 0],
        ![(γ - 3) / 2 * v ^ 2, (3 - γ) * v, γ - 1],
        ![((γ - 1) / 2 * v ^ 2 - H) * v, H - (γ - 1) * v ^ 2, γ * v]] i j := rfl

/-- Homogeneity of the 1D Euler flux: $A(\gamma, v(U), H(U)) U = f(U)$ whenever `U 0 ≠ 0`. -/
theorem euler1DFluxJacobian_mulVec_self (γ : ℝ) {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    euler1DFluxJacobian γ (U 1 / U 0) (euler1DEnthalpy γ U) *ᵥ U = euler1DFlux γ U := by
  refine fin3_vec_ext ?_ ?_ ?_
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, euler1DFluxJacobian_apply]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, euler1DFluxJacobian_apply,
      euler1DFlux_one, euler1DPressure_def]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    field_simp [hρ]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, euler1DFluxJacobian_apply,
      euler1DFlux_two, euler1DEnthalpy_def, euler1DPressure_def]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    field_simp [hρ]
    ring

end Euler1D

/-! ### 2. Rusanov Numerical Flux (Appendix A.1) -/

section Rusanov

section GenericRusanov

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Lax–Wendroff Rusanov numerical flux
$F(U_l, U_r, F_l, F_r; \bar U_l, \bar U_r) = \frac{1}{2}(F_l + F_r) - \frac{1}{2}\lambda(U_r - U_l)$
with local maximum wave-speed estimate $\lambda = \max\{\sigma(\bar U_l), \sigma(\bar U_r)\}$. -/
noncomputable def lwRusanovFlux (σ : E → ℝ) (uBarL uBarR uL uR fL fR : E) : E :=
  (1 / 2 : ℝ) • (fL + fR) - (1 / 2 : ℝ) • (max (σ uBarL) (σ uBarR) • (uR - uL))

theorem lwRusanovFlux_def (σ : E → ℝ) (uBarL uBarR uL uR fL fR : E) :
    lwRusanovFlux σ uBarL uBarR uL uR fL fR =
      (1 / 2 : ℝ) • (fL + fR) - (1 / 2 : ℝ) • (max (σ uBarL) (σ uBarR) • (uR - uL)) := rfl

@[grind =]
theorem lwRusanovFlux_apply {n : ℕ} (σ : (Fin n → ℝ) → ℝ)
    (uBarL uBarR uL uR fL fR : Fin n → ℝ) (i : Fin n) :
    lwRusanovFlux σ uBarL uBarR uL uR fL fR i =
      (1 / 2 : ℝ) * (fL i + fR i) -
        (1 / 2 : ℝ) * (max (σ uBarL) (σ uBarR) * (uR i - uL i)) := by
  simp [lwRusanovFlux_def, smul_eq_mul]
  ring

/-- Consistency of `lwRusanovFlux` when left and right interface states and fluxes coincide. -/
@[simp, grind =]
theorem lwRusanovFlux_self (σ : E → ℝ) (uBarL uBarR u f : E) :
    lwRusanovFlux σ uBarL uBarR u u f f = f := by
  rw [lwRusanovFlux_def, sub_self, smul_zero, smul_zero, sub_zero, smul_add, ← add_smul]
  norm_num

/-- Interface-orientation reversal antisymmetry of `lwRusanovFlux`. -/
theorem lwRusanovFlux_reverse (σ : E → ℝ) (uBarL uBarR uL uR fL fR : E) :
    lwRusanovFlux σ uBarR uBarL uR uL (-fR) (-fL) =
      -lwRusanovFlux σ uBarL uBarR uL uR fL fR := by
  rw [lwRusanovFlux_def, lwRusanovFlux_def, max_comm]
  module

/-- Scalar match between `lwRusanovFlux` on `ℝ` and `rusanovFlux`. -/
theorem lwRusanovFlux_eq_finiteVolume (σ f : ℝ → ℝ) (uBarL uBarR uL uR : ℝ) :
    lwRusanovFlux σ uBarL uBarR uL uR (f uL) (f uR) =
      rusanovFlux f (max (σ uBarL) (σ uBarR)) uL uR := by
  rw [lwRusanovFlux_def, rusanovFlux_def, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Componentwise match between `lwRusanovFlux` on `Fin n → ℝ` and `rusanovFlux`
whenever a scalar flux `g : ℝ → ℝ` agrees with `fL i` at `uL i` and `fR i` at `uR i`. -/
theorem lwRusanovFlux_component_eq_finiteVolume {n : ℕ} (σ : (Fin n → ℝ) → ℝ)
    (uBarL uBarR uL uR fL fR : Fin n → ℝ) (i : Fin n) {g : ℝ → ℝ}
    (hgL : g (uL i) = fL i) (hgR : g (uR i) = fR i) :
    lwRusanovFlux σ uBarL uBarR uL uR fL fR i =
      rusanovFlux g (max (σ uBarL) (σ uBarR)) (uL i) (uR i) := by
  rw [lwRusanovFlux_apply, rusanovFlux_def, hgL, hgR]
  ring

/-- Unconditional componentwise match between `lwRusanovFlux` on `Fin n → ℝ` and
`rusanovFlux` evaluated at the mean component flux. -/
theorem lwRusanovFlux_component_eq_finiteVolume_mean {n : ℕ} (σ : (Fin n → ℝ) → ℝ)
    (uBarL uBarR uL uR fL fR : Fin n → ℝ) (i : Fin n) :
    lwRusanovFlux σ uBarL uBarR uL uR fL fR i =
      rusanovFlux (fun _ ↦ (1 / 2 : ℝ) * (fL i + fR i))
        (max (σ uBarL) (σ uBarR)) (uL i) (uR i) := by
  rw [lwRusanovFlux_apply, rusanovFlux_def]
  ring

end GenericRusanov

/-- 1D Euler specialization of `lwRusanovFlux` using `euler1DWaveSpeed γ` as the spectral-radius
estimate on cell averages `uBarL, uBarR`. -/
noncomputable def eulerRusanovFlux (γ : ℝ) (uBarL uBarR uL uR fL fR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  lwRusanovFlux (euler1DWaveSpeed γ) uBarL uBarR uL uR fL fR

theorem eulerRusanovFlux_def (γ : ℝ) (uBarL uBarR uL uR fL fR : Fin 3 → ℝ) :
    eulerRusanovFlux γ uBarL uBarR uL uR fL fR =
      lwRusanovFlux (euler1DWaveSpeed γ) uBarL uBarR uL uR fL fR := rfl

@[grind =]
theorem eulerRusanovFlux_apply (γ : ℝ) (uBarL uBarR uL uR fL fR : Fin 3 → ℝ) (i : Fin 3) :
    eulerRusanovFlux γ uBarL uBarR uL uR fL fR i =
      (1 / 2 : ℝ) * (fL i + fR i) -
        (1 / 2 : ℝ) * (max (euler1DWaveSpeed γ uBarL) (euler1DWaveSpeed γ uBarR) *
          (uR i - uL i)) :=
  lwRusanovFlux_apply (euler1DWaveSpeed γ) uBarL uBarR uL uR fL fR i

@[simp, grind =]
theorem eulerRusanovFlux_self (γ : ℝ) (uBarL uBarR u f : Fin 3 → ℝ) :
    eulerRusanovFlux γ uBarL uBarR u u f f = f :=
  lwRusanovFlux_self (euler1DWaveSpeed γ) uBarL uBarR u f

theorem eulerRusanovFlux_reverse (γ : ℝ) (uBarL uBarR uL uR fL fR : Fin 3 → ℝ) :
    eulerRusanovFlux γ uBarR uBarL uR uL (-fR) (-fL) =
      -eulerRusanovFlux γ uBarL uBarR uL uR fL fR :=
  lwRusanovFlux_reverse (euler1DWaveSpeed γ) uBarL uBarR uL uR fL fR

theorem eulerRusanovFlux_component_eq_finiteVolume (γ : ℝ)
    (uBarL uBarR uL uR fL fR : Fin 3 → ℝ) (i : Fin 3) {g : ℝ → ℝ}
    (hgL : g (uL i) = fL i) (hgR : g (uR i) = fR i) :
    eulerRusanovFlux γ uBarL uBarR uL uR fL fR i =
      rusanovFlux g (max (euler1DWaveSpeed γ uBarL) (euler1DWaveSpeed γ uBarR))
        (uL i) (uR i) :=
  lwRusanovFlux_component_eq_finiteVolume (euler1DWaveSpeed γ) uBarL uBarR uL uR fL fR i hgL hgR

end Rusanov

/-! ### 3. Roe Averages, Eigendecomposition, Exact Roe Property, and Roe Flux (Appendix A.2) -/

section Roe

/-- Roe-averaged velocity
$\tilde v = \frac{\sqrt{\rho_L}\, v_L + \sqrt{\rho_R}\, v_R}{\sqrt{\rho_L} + \sqrt{\rho_R}}$
from conserved 1D Euler states `UL, UR`. -/
noncomputable def roeAvgVel (UL UR : Fin 3 → ℝ) : ℝ :=
  (Real.sqrt (UL 0) * (UL 1 / UL 0) + Real.sqrt (UR 0) * (UR 1 / UR 0)) /
    (Real.sqrt (UL 0) + Real.sqrt (UR 0))

theorem roeAvgVel_def (UL UR : Fin 3 → ℝ) :
    roeAvgVel UL UR =
      (Real.sqrt (UL 0) * (UL 1 / UL 0) + Real.sqrt (UR 0) * (UR 1 / UR 0)) /
        (Real.sqrt (UL 0) + Real.sqrt (UR 0)) := rfl

theorem roeAvgVel_conserved {γ ρL ρR : ℝ} (hρL : ρL ≠ 0) (hρR : ρR ≠ 0) (vL pL vR pR : ℝ) :
    roeAvgVel (euler1DConserved γ ρL vL pL) (euler1DConserved γ ρR vR pR) =
      (Real.sqrt ρL * vL + Real.sqrt ρR * vR) / (Real.sqrt ρL + Real.sqrt ρR) := by
  rw [roeAvgVel_def, euler1DConserved_zero, euler1DConserved_one, euler1DConserved_zero,
    euler1DConserved_one, mul_div_cancel_left₀ vL hρL, mul_div_cancel_left₀ vR hρR]

/-- Roe-averaged specific total enthalpy
$\tilde H = \frac{\sqrt{\rho_L}\, H_L + \sqrt{\rho_R}\, H_R}{\sqrt{\rho_L} + \sqrt{\rho_R}}$
from conserved 1D Euler states `UL, UR`. -/
noncomputable def roeAvgEnthalpy (γ : ℝ) (UL UR : Fin 3 → ℝ) : ℝ :=
  (Real.sqrt (UL 0) * euler1DEnthalpy γ UL + Real.sqrt (UR 0) * euler1DEnthalpy γ UR) /
    (Real.sqrt (UL 0) + Real.sqrt (UR 0))

theorem roeAvgEnthalpy_def (γ : ℝ) (UL UR : Fin 3 → ℝ) :
    roeAvgEnthalpy γ UL UR =
      (Real.sqrt (UL 0) * euler1DEnthalpy γ UL + Real.sqrt (UR 0) * euler1DEnthalpy γ UR) /
        (Real.sqrt (UL 0) + Real.sqrt (UR 0)) := rfl

/-- Squared Roe-averaged sound speed
$\tilde c^2 = (\gamma - 1)(\tilde H - \frac{1}{2}\tilde v^2)$. -/
noncomputable def roeAvgSoundSpeedSq (γ : ℝ) (UL UR : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (roeAvgEnthalpy γ UL UR - (1 / 2 : ℝ) * roeAvgVel UL UR ^ 2)

theorem roeAvgSoundSpeedSq_def (γ : ℝ) (UL UR : Fin 3 → ℝ) :
    roeAvgSoundSpeedSq γ UL UR =
      (γ - 1) * (roeAvgEnthalpy γ UL UR - (1 / 2 : ℝ) * roeAvgVel UL UR ^ 2) := rfl

/-- Positivity of the squared Roe-averaged sound speed whenever `1 < γ`, densities are positive,
and pressures are positive. -/
theorem roeAvgSoundSpeedSq_pos {γ : ℝ} (hγ : 1 < γ) {UL UR : Fin 3 → ℝ}
    (hρL : 0 < UL 0) (hρR : 0 < UR 0)
    (hpL : 0 < euler1DPressure γ UL) (hpR : 0 < euler1DPressure γ UR) :
    0 < roeAvgSoundSpeedSq γ UL UR := by
  set sL := Real.sqrt (UL 0)
  set sR := Real.sqrt (UR 0)
  have hsL : 0 < sL := Real.sqrt_pos.mpr hρL
  have hsR : 0 < sR := Real.sqrt_pos.mpr hρR
  have hsL2 : sL ^ 2 = UL 0 := Real.sq_sqrt hρL.le
  have hsR2 : sR ^ 2 = UR 0 := Real.sq_sqrt hρR.le
  have hs_sum : 0 < sL + sR := add_pos hsL hsR
  have hL : (γ - 1) * euler1DEnthalpy γ UL =
      γ * euler1DPressure γ UL / sL ^ 2 + (γ - 1) / 2 * (UL 1 / sL ^ 2) ^ 2 := by
    have he := euler1DEnthalpy_sub_half_sq (γ := γ) hρL.ne'
    rw [hsL2]
    linarith
  have hR : (γ - 1) * euler1DEnthalpy γ UR =
      γ * euler1DPressure γ UR / sR ^ 2 + (γ - 1) / 2 * (UR 1 / sR ^ 2) ^ 2 := by
    have he := euler1DEnthalpy_sub_half_sq (γ := γ) hρR.ne'
    rw [hsR2]
    linarith
  have hid : (sL + sR) ^ 2 * roeAvgSoundSpeedSq γ UL UR =
      (sL + sR) * (γ * euler1DPressure γ UL / sL + γ * euler1DPressure γ UR / sR) +
        (γ - 1) / 2 * (sL * sR * (UL 1 / sL ^ 2 - UR 1 / sR ^ 2) ^ 2) := by
    rw [roeAvgSoundSpeedSq_def, roeAvgEnthalpy_def, roeAvgVel_def]
    change (sL + sR) ^ 2 *
        ((γ - 1) * ((sL * euler1DEnthalpy γ UL + sR * euler1DEnthalpy γ UR) / (sL + sR) -
          1 / 2 * ((sL * (UL 1 / UL 0) + sR * (UR 1 / UR 0)) / (sL + sR)) ^ 2)) = _
    rw [← hsL2, ← hsR2]
    have hmul : (sL + sR) ^ 2 *
        ((γ - 1) * ((sL * euler1DEnthalpy γ UL + sR * euler1DEnthalpy γ UR) / (sL + sR) -
          1 / 2 * ((sL * (UL 1 / sL ^ 2) + sR * (UR 1 / sR ^ 2)) / (sL + sR)) ^ 2)) =
        (sL + sR) * (sL * ((γ - 1) * euler1DEnthalpy γ UL) +
          sR * ((γ - 1) * euler1DEnthalpy γ UR)) -
          (γ - 1) / 2 * (sL * (UL 1 / sL ^ 2) + sR * (UR 1 / sR ^ 2)) ^ 2 := by
      field_simp [hs_sum.ne']
    rw [hmul, hL, hR]
    field_simp [hsL.ne', hsR.ne']
    ring
  have hγ_pos : 0 < γ := by linarith
  have hγ1_pos : 0 < γ - 1 := sub_pos.mpr hγ
  have hterm1 : 0 < (sL + sR) * (γ * euler1DPressure γ UL / sL + γ * euler1DPressure γ UR / sR) :=
    mul_pos hs_sum (add_pos (div_pos (mul_pos hγ_pos hpL) hsL) (div_pos (mul_pos hγ_pos hpR) hsR))
  have hterm2 : 0 ≤ (γ - 1) / 2 * (sL * sR * (UL 1 / sL ^ 2 - UR 1 / sR ^ 2) ^ 2) := by
    positivity
  have hprod_pos : 0 < (sL + sR) ^ 2 * roeAvgSoundSpeedSq γ UL UR := by linarith
  exact pos_of_mul_pos_right hprod_pos (sq_nonneg (sL + sR))

/-- Primitive-variable specialization of `roeAvgSoundSpeedSq_pos`. -/
theorem roeAvgSoundSpeedSq_pos_conserved {γ ρL ρR pL pR : ℝ} (hγ : 1 < γ)
    (hρL : 0 < ρL) (hρR : 0 < ρR) (hpL : 0 < pL) (hpR : 0 < pR) (vL vR : ℝ) :
    0 < roeAvgSoundSpeedSq γ (euler1DConserved γ ρL vL pL) (euler1DConserved γ ρR vR pR) := by
  refine roeAvgSoundSpeedSq_pos hγ hρL hρR ?_ ?_
  · simpa [euler1DPressure_euler1DConserved (ne_of_gt hγ)] using hpL
  · simpa [euler1DPressure_euler1DConserved (ne_of_gt hγ)] using hpR

/-- Right eigenvector matrix $R(v, H, c)$ of the 1D Euler flux Jacobian. -/
noncomputable def roeRightEig (v H c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1, 1, 1],
      ![v - c, v, v + c],
      ![H - v * c, (1 / 2 : ℝ) * v ^ 2, H + v * c]]

theorem roeRightEig_def (v H c : ℝ) :
    roeRightEig v H c =
      Matrix.of
        ![![1, 1, 1],
          ![v - c, v, v + c],
          ![H - v * c, (1 / 2 : ℝ) * v ^ 2, H + v * c]] := rfl

@[grind =]
theorem roeRightEig_apply (v H c : ℝ) (i j : Fin 3) :
    roeRightEig v H c i j =
      ![![1, 1, 1],
        ![v - c, v, v + c],
        ![H - v * c, (1 / 2 : ℝ) * v ^ 2, H + v * c]] i j := rfl

/-- Left eigenvector matrix $L(\gamma, v, c) = R(v, H, c)^{-1}$ of the 1D Euler flux Jacobian. -/
noncomputable def roeLeftEig (γ v c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let b2 := (γ - 1) / c ^ 2
  let b1 := (1 / 2 : ℝ) * b2 * v ^ 2
  Matrix.of
    ![![(1 / 2 : ℝ) * (b1 + v / c), -(1 / 2 : ℝ) * (b2 * v + 1 / c), (1 / 2 : ℝ) * b2],
      ![1 - b1, b2 * v, -b2],
      ![(1 / 2 : ℝ) * (b1 - v / c), -(1 / 2 : ℝ) * (b2 * v - 1 / c), (1 / 2 : ℝ) * b2]]

theorem roeLeftEig_def (γ v c : ℝ) :
    roeLeftEig γ v c =
      let b2 := (γ - 1) / c ^ 2
      let b1 := (1 / 2 : ℝ) * b2 * v ^ 2
      Matrix.of
        ![![(1 / 2 : ℝ) * (b1 + v / c), -(1 / 2 : ℝ) * (b2 * v + 1 / c), (1 / 2 : ℝ) * b2],
          ![1 - b1, b2 * v, -b2],
          ![(1 / 2 : ℝ) * (b1 - v / c), -(1 / 2 : ℝ) * (b2 * v - 1 / c), (1 / 2 : ℝ) * b2]] := rfl

@[grind =]
theorem roeLeftEig_apply (γ v c : ℝ) (i j : Fin 3) :
    roeLeftEig γ v c i j =
      (let b2 := (γ - 1) / c ^ 2
       let b1 := (1 / 2 : ℝ) * b2 * v ^ 2
       ![![(1 / 2 : ℝ) * (b1 + v / c), -(1 / 2 : ℝ) * (b2 * v + 1 / c), (1 / 2 : ℝ) * b2],
         ![1 - b1, b2 * v, -b2],
         ![(1 / 2 : ℝ) * (b1 - v / c), -(1 / 2 : ℝ) * (b2 * v - 1 / c), (1 / 2 : ℝ) * b2]] i j) :=
  rfl

/-- Absolute eigenvalue vector $(|v - c|, |v|, |v + c|)^\top$ used in Roe dissipation. -/
noncomputable def roeAbsEigvals (v c : ℝ) : Fin 3 → ℝ :=
  ![|v - c|, |v|, |v + c|]

theorem roeAbsEigvals_def (v c : ℝ) :
    roeAbsEigvals v c = ![|v - c|, |v|, |v + c|] := rfl

@[grind =]
theorem roeAbsEigvals_apply (v c : ℝ) (i : Fin 3) :
    roeAbsEigvals v c i = ![|v - c|, |v|, |v + c|] i := rfl

private lemma enthalpy_eq_of_soundSpeed_sq {γ v H c : ℝ} (hc : c ≠ 0)
    (hc2 : c ^ 2 = (γ - 1) * (H - (1 / 2 : ℝ) * v ^ 2)) :
    γ - 1 ≠ 0 ∧ H = c ^ 2 / (γ - 1) + (1 / 2 : ℝ) * v ^ 2 := by
  have hγ1 : γ - 1 ≠ 0 := by
    intro h0
    apply hc
    have hsq : c ^ 2 = 0 := by rw [hc2, h0, zero_mul]
    exact sq_eq_zero_iff.mp hsq
  have hH : H = c ^ 2 / (γ - 1) + (1 / 2 : ℝ) * v ^ 2 := by
    field_simp [hγ1]
    linarith [hc2]
  exact ⟨hγ1, hH⟩

/-- Left and right Roe eigenvector matrices satisfy $L R = I$ whenever $c \ne 0$ and
$c^2 = (\gamma - 1)(H - \frac{1}{2}v^2)$. -/
theorem roeLeftEig_mul_roeRightEig {γ v H c : ℝ} (hc : c ≠ 0)
    (hc2 : c ^ 2 = (γ - 1) * (H - (1 / 2 : ℝ) * v ^ 2)) :
    roeLeftEig γ v c * roeRightEig v H c = 1 := by
  obtain ⟨hγ1, hH⟩ := enthalpy_eq_of_soundSpeed_sq hc hc2
  subst hH
  refine fin3_mat_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, roeLeftEig_apply,
        roeRightEig_apply]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      field_simp [hc, hγ1]
      ring

/-- Right and left Roe eigenvector matrices satisfy $R L = I$ whenever $c \ne 0$ and
$c^2 = (\gamma - 1)(H - \frac{1}{2}v^2)$. -/
theorem roeRightEig_mul_roeLeftEig {γ v H c : ℝ} (hc : c ≠ 0)
    (hc2 : c ^ 2 = (γ - 1) * (H - (1 / 2 : ℝ) * v ^ 2)) :
    roeRightEig v H c * roeLeftEig γ v c = 1 := by
  obtain ⟨hγ1, hH⟩ := enthalpy_eq_of_soundSpeed_sq hc hc2
  subst hH
  refine fin3_mat_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, roeLeftEig_apply,
        roeRightEig_apply]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      field_simp [hc, hγ1]
      ring

/-- Exact spectral factorization $R \Lambda L = A(\gamma, v, H)$ of the 1D Euler flux Jacobian
with $\Lambda = \mathrm{diag}(v - c, v, v + c)$ whenever $c \ne 0$ and
$c^2 = (\gamma - 1)(H - \frac{1}{2}v^2)$. -/
theorem roeRightEig_mul_diagonal_mul_roeLeftEig {γ v H c : ℝ} (hc : c ≠ 0)
    (hc2 : c ^ 2 = (γ - 1) * (H - (1 / 2 : ℝ) * v ^ 2)) :
    roeRightEig v H c * Matrix.diagonal ![v - c, v, v + c] * roeLeftEig γ v c =
      euler1DFluxJacobian γ v H := by
  obtain ⟨hγ1, hH⟩ := enthalpy_eq_of_soundSpeed_sq hc hc2
  subst hH
  refine fin3_mat_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [fin3_mul_diagonal_mul, roeRightEig_apply, roeLeftEig_apply,
        euler1DFluxJacobian_apply]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      field_simp [hc, hγ1]
      ring

/-- **Exact Roe property**: for positive densities `0 < UL 0`, `0 < UR 0` (in particular for
`1 < γ`), $f(U_R) - f(U_L) = A(\gamma, \tilde v, \tilde H)(U_R - U_L)$. -/
theorem euler1DFlux_sub_eq_roeJacobian_mulVec (γ : ℝ)
    {UL UR : Fin 3 → ℝ} (hρL : 0 < UL 0) (hρR : 0 < UR 0) :
    euler1DFlux γ UR - euler1DFlux γ UL =
      euler1DFluxJacobian γ (roeAvgVel UL UR) (roeAvgEnthalpy γ UL UR) *ᵥ (UR - UL) := by
  set sL := Real.sqrt (UL 0)
  set sR := Real.sqrt (UR 0)
  have hsL : 0 < sL := Real.sqrt_pos.mpr hρL
  have hsR : 0 < sR := Real.sqrt_pos.mpr hρR
  have hsL2 : sL ^ 2 = UL 0 := Real.sq_sqrt hρL.le
  have hsR2 : sR ^ 2 = UR 0 := Real.sq_sqrt hρR.le
  have hs_sum : sL + sR ≠ 0 := (add_pos hsL hsR).ne'
  refine fin3_vec_ext ?_ ?_ ?_
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, euler1DFluxJacobian_apply]
  · simp only [Pi.sub_apply, euler1DFlux_one, euler1DPressure_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, euler1DFluxJacobian_apply, roeAvgVel_def, roeAvgEnthalpy_def,
      euler1DEnthalpy_def, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two]
    change (γ - 1) * (UR 2 - 1 / 2 * UR 1 ^ 2 / UR 0) + UR 1 ^ 2 / UR 0 -
        ((γ - 1) * (UL 2 - 1 / 2 * UL 1 ^ 2 / UL 0) + UL 1 ^ 2 / UL 0) =
      (γ - 3) / 2 * ((sL * (UL 1 / UL 0) + sR * (UR 1 / UR 0)) / (sL + sR)) ^ 2 *
          (UR 0 - UL 0) +
        (3 - γ) * ((sL * (UL 1 / UL 0) + sR * (UR 1 / UR 0)) / (sL + sR)) * (UR 1 - UL 1) +
        (γ - 1) * (UR 2 - UL 2)
    rw [← hsL2, ← hsR2]
    field_simp [hsL.ne', hsR.ne', hs_sum]
    ring
  · simp only [Pi.sub_apply, euler1DFlux_two, euler1DPressure_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, euler1DFluxJacobian_apply, roeAvgVel_def, roeAvgEnthalpy_def,
      euler1DEnthalpy_def, Matrix.cons_val_two]
    change (UR 2 + (γ - 1) * (UR 2 - 1 / 2 * UR 1 ^ 2 / UR 0)) * (UR 1 / UR 0) -
        (UL 2 + (γ - 1) * (UL 2 - 1 / 2 * UL 1 ^ 2 / UL 0)) * (UL 1 / UL 0) =
      ((γ - 1) / 2 * ((sL * (UL 1 / UL 0) + sR * (UR 1 / UR 0)) / (sL + sR)) ^ 2 -
          (sL * ((UL 2 + (γ - 1) * (UL 2 - 1 / 2 * UL 1 ^ 2 / UL 0)) / UL 0) +
            sR * ((UR 2 + (γ - 1) * (UR 2 - 1 / 2 * UR 1 ^ 2 / UR 0)) / UR 0)) / (sL + sR)) *
          ((sL * (UL 1 / UL 0) + sR * (UR 1 / UR 0)) / (sL + sR)) * (UR 0 - UL 0) +
        ((sL * ((UL 2 + (γ - 1) * (UL 2 - 1 / 2 * UL 1 ^ 2 / UL 0)) / UL 0) +
            sR * ((UR 2 + (γ - 1) * (UR 2 - 1 / 2 * UR 1 ^ 2 / UR 0)) / UR 0)) / (sL + sR) -
          (γ - 1) * ((sL * (UL 1 / UL 0) + sR * (UR 1 / UR 0)) / (sL + sR)) ^ 2) *
          (UR 1 - UL 1) +
        γ * ((sL * (UL 1 / UL 0) + sR * (UR 1 / UR 0)) / (sL + sR)) * (UR 2 - UL 2)
    rw [← hsL2, ← hsR2]
    field_simp [hsL.ne', hsR.ne', hs_sum]
    ring

/-- Exact Roe property in primitive variables (`1 < γ`, `0 < ρL`, `0 < ρR`). -/
theorem euler1DFluxPrim_sub_eq_roeJacobian_mulVec {γ ρL ρR : ℝ} (hγ : 1 < γ)
    (hρL : 0 < ρL) (hρR : 0 < ρR) (vL pL vR pR : ℝ) :
    let uL := euler1DConserved γ ρL vL pL
    let uR := euler1DConserved γ ρR vR pR
    euler1DFluxPrim γ ρR vR pR - euler1DFluxPrim γ ρL vL pL =
      euler1DFluxJacobian γ (roeAvgVel uL uR) (roeAvgEnthalpy γ uL uR) *ᵥ (uR - uL) := by
  intro uL uR
  rw [← euler1DFlux_conserved_eq_prim hρL.ne' hγ.ne',
    ← euler1DFlux_conserved_eq_prim hρR.ne' hγ.ne']
  exact euler1DFlux_sub_eq_roeJacobian_mulVec γ hρL hρR

/-- Roe numerical flux for the 1D Euler equations:
$F(U_l, U_r, F_l, F_r; \bar U_l, \bar U_r) = \frac{1}{2}(F_l + F_r) -
\frac{1}{2} \tilde R |\tilde \Lambda| \tilde L (U_r - U_l)$,
with eigensystem evaluated at the Roe average of cell averages $\bar U_l, \bar U_r$. -/
noncomputable def eulerRoeFlux (γ : ℝ) (uBarL uBarR uL uR fL fR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let vTilde := roeAvgVel uBarL uBarR
  let HTilde := roeAvgEnthalpy γ uBarL uBarR
  let cTilde := Real.sqrt (roeAvgSoundSpeedSq γ uBarL uBarR)
  let R := roeRightEig vTilde HTilde cTilde
  let L := roeLeftEig γ vTilde cTilde
  let D := Matrix.diagonal (roeAbsEigvals vTilde cTilde)
  (1 / 2 : ℝ) • (fL + fR) - (1 / 2 : ℝ) • ((R * D * L) *ᵥ (uR - uL))

theorem eulerRoeFlux_def (γ : ℝ) (uBarL uBarR uL uR fL fR : Fin 3 → ℝ) :
    eulerRoeFlux γ uBarL uBarR uL uR fL fR =
      let vTilde := roeAvgVel uBarL uBarR
      let HTilde := roeAvgEnthalpy γ uBarL uBarR
      let cTilde := Real.sqrt (roeAvgSoundSpeedSq γ uBarL uBarR)
      (1 / 2 : ℝ) • (fL + fR) -
        (1 / 2 : ℝ) • ((roeRightEig vTilde HTilde cTilde *
          Matrix.diagonal (roeAbsEigvals vTilde cTilde) *
          roeLeftEig γ vTilde cTilde) *ᵥ (uR - uL)) := rfl

@[grind =]
theorem eulerRoeFlux_apply (γ : ℝ) (uBarL uBarR uL uR fL fR : Fin 3 → ℝ) (i : Fin 3) :
    eulerRoeFlux γ uBarL uBarR uL uR fL fR i =
      (let vTilde := roeAvgVel uBarL uBarR
       let HTilde := roeAvgEnthalpy γ uBarL uBarR
       let cTilde := Real.sqrt (roeAvgSoundSpeedSq γ uBarL uBarR)
       (1 / 2 : ℝ) * (fL i + fR i) -
         (1 / 2 : ℝ) * ((roeRightEig vTilde HTilde cTilde *
           Matrix.diagonal (roeAbsEigvals vTilde cTilde) *
           roeLeftEig γ vTilde cTilde) *ᵥ (uR - uL)) i) := rfl

/-- Consistency of `eulerRoeFlux` when left and right interface states and fluxes coincide. -/
@[simp, grind =]
theorem eulerRoeFlux_self (γ : ℝ) (uBarL uBarR u f : Fin 3 → ℝ) :
    eulerRoeFlux γ uBarL uBarR u u f f = f := by
  rw [eulerRoeFlux_def]
  dsimp only
  rw [sub_self, Matrix.mulVec_zero, smul_zero, sub_zero, smul_add, ← add_smul]
  norm_num

/-- **Exact resolution of stationary contact discontinuities by Roe flux**: for zero velocities
$v_L = v_R = 0$ and equal pressures $p_L = p_R = p$ (`γ ≠ 1`, `ρL ≠ 0`, `ρR ≠ 0`), `eulerRoeFlux`
vanishes the dissipation across the stationary contact wave and returns `![0, p, 0]`. -/
theorem eulerRoeFlux_stationary_contact {γ ρL ρR : ℝ} (hγ : γ ≠ 1)
    (hρL : ρL ≠ 0) (hρR : ρR ≠ 0) (p : ℝ) :
    let uL := euler1DConserved γ ρL 0 p
    let uR := euler1DConserved γ ρR 0 p
    eulerRoeFlux γ uL uR uL uR (euler1DFlux γ uL) (euler1DFlux γ uR) = ![0, p, 0] := by
  intro uL uR
  have hv : roeAvgVel uL uR = 0 := by
    simp [uL, uR, roeAvgVel_def, euler1DConserved_one]
  have hfL : euler1DFlux γ uL = ![0, p, 0] := by
    rw [euler1DFlux_conserved_eq_prim hρL hγ]
    simp [euler1DFluxPrim_def]
  have hfR : euler1DFlux γ uR = ![0, p, 0] := by
    rw [euler1DFlux_conserved_eq_prim hρR hγ]
    simp [euler1DFluxPrim_def]
  have hdiff : uR - uL = ![ρR - ρL, 0, 0] := by
    refine fin3_vec_ext ?_ ?_ ?_ <;> simp [uL, uR]
  have hdiss : (roeRightEig 0 (roeAvgEnthalpy γ uL uR)
        (Real.sqrt (roeAvgSoundSpeedSq γ uL uR)) *
      Matrix.diagonal (roeAbsEigvals 0 (Real.sqrt (roeAvgSoundSpeedSq γ uL uR))) *
      roeLeftEig γ 0 (Real.sqrt (roeAvgSoundSpeedSq γ uL uR))) *ᵥ (uR - uL) = 0 := by
    rw [hdiff]
    set HTilde := roeAvgEnthalpy γ uL uR
    set cTilde := Real.sqrt (roeAvgSoundSpeedSq γ uL uR)
    have hL : roeLeftEig γ 0 cTilde *ᵥ ![ρR - ρL, 0, 0] = ![0, ρR - ρL, 0] := by
      refine fin3_vec_ext ?_ ?_ ?_ <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, roeLeftEig_apply]
    have hDL : Matrix.diagonal (roeAbsEigvals 0 cTilde) *ᵥ
        (roeLeftEig γ 0 cTilde *ᵥ ![ρR - ρL, 0, 0]) = 0 := by
      rw [hL]
      refine fin3_vec_ext ?_ ?_ ?_ <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, roeAbsEigvals_apply]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDL, Matrix.mulVec_zero]
  rw [eulerRoeFlux_def]
  dsimp only
  rw [hv, hdiss, hfL, hfR, smul_zero, sub_zero, smul_add, ← add_smul]
  norm_num

end Roe

/-! ### 4. HLL Numerical Flux (Appendix A.3) -/

section HLL

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Intermediate HLL state
$U_* = \frac{S_r U_r - S_l U_l - (F_r - F_l)}{S_r - S_l}$. -/
noncomputable def lwHLLState (sL sR : ℝ) (uL uR fL fR : E) : E :=
  (sR - sL)⁻¹ • (sR • uR - sL • uL - (fR - fL))

theorem lwHLLState_def (sL sR : ℝ) (uL uR fL fR : E) :
    lwHLLState sL sR uL uR fL fR = (sR - sL)⁻¹ • (sR • uR - sL • uL - (fR - fL)) := rfl

/-- Intermediate HLL star flux
$F_* = \frac{S_r F_l - S_l F_r + S_l S_r (U_r - U_l)}{S_r - S_l}$. -/
noncomputable def lwHLLStarFlux (sL sR : ℝ) (uL uR fL fR : E) : E :=
  (sR - sL)⁻¹ • (sR • fL - sL • fR + (sL * sR) • (uR - uL))

theorem lwHLLStarFlux_def (sL sR : ℝ) (uL uR fL fR : E) :
    lwHLLStarFlux sL sR uL uR fL fR =
      (sR - sL)⁻¹ • (sR • fL - sL • fR + (sL * sR) • (uR - uL)) := rfl

/-- Full piecewise HLL numerical flux from Appendix A.3: returns `fL` if `0 < sL`, `fR` if
`sR < 0`, and `lwHLLStarFlux sL sR uL uR fL fR` otherwise. -/
noncomputable def lwHLLFlux (sL sR : ℝ) (uL uR fL fR : E) : E :=
  if 0 < sL then fL else if sR < 0 then fR else lwHLLStarFlux sL sR uL uR fL fR

theorem lwHLLFlux_def (sL sR : ℝ) (uL uR fL fR : E) :
    lwHLLFlux sL sR uL uR fL fR =
      if 0 < sL then fL else if sR < 0 then fR else lwHLLStarFlux sL sR uL uR fL fR := rfl

theorem lwHLLState_eq_finiteVolume (sL sR : ℝ) (uL uR fL fR : E) :
    lwHLLState sL sR uL uR fL fR = FiniteVolume.hllState sL sR uL uR fL fR := rfl

theorem lwHLLStarFlux_eq_finiteVolume (sL sR : ℝ) (uL uR fL fR : E) :
    lwHLLStarFlux sL sR uL uR fL fR = FiniteVolume.hllStarFlux sL sR uL uR fL fR := rfl

/-- Equivalence of `lwHLLFlux` with `FiniteVolume.hllFlux` for all strictly ordered wave speeds
`sL < sR`, including the sonic boundary cases `sL = 0` and `sR = 0`. -/
theorem lwHLLFlux_eq_finiteVolume {sL sR : ℝ} (h : sL < sR) (uL uR fL fR : E) :
    lwHLLFlux sL sR uL uR fL fR = FiniteVolume.hllFlux sL sR uL uR fL fR := by
  rw [lwHLLFlux_def, FiniteVolume.hllFlux_def, lwHLLStarFlux_eq_finiteVolume]
  rcases lt_trichotomy sL 0 with hsL | rfl | hsL
  · rcases lt_trichotomy sR 0 with hsR | rfl | hsR
    · simp [not_lt.mpr hsL.le, not_le.mpr hsL, hsR, hsR.le]
    · simp [not_lt.mpr hsL.le, not_le.mpr hsL, FiniteVolume.hllStarFlux_zero_right hsL.ne]
    · simp [not_lt.mpr hsL.le, not_le.mpr hsL, not_lt.mpr hsR.le, not_le.mpr hsR]
  · simp [FiniteVolume.hllStarFlux_zero_left h.ne', not_lt.mpr h.le]
  · simp [hsL, hsL.le]

theorem lwHLLFlux_self {sL sR : ℝ} (h : sL < sR) (u f : E) :
    lwHLLFlux sL sR u u f f = f := by
  rw [lwHLLFlux_eq_finiteVolume h, FiniteVolume.hllFlux_self h]

theorem lwHLLFlux_reverse {sL sR : ℝ} (h : sL < sR) (uL uR fL fR : E) :
    lwHLLFlux (-sR) (-sL) uR uL (-fR) (-fL) = -lwHLLFlux sL sR uL uR fL fR := by
  rw [lwHLLFlux_eq_finiteVolume (neg_lt_neg h), lwHLLFlux_eq_finiteVolume h,
    FiniteVolume.hllFlux_reverse h]

theorem lwHLLStarFlux_sub_left {sL sR : ℝ} (h : sL ≠ sR) (uL uR fL fR : E) :
    lwHLLStarFlux sL sR uL uR fL fR - fL = sL • (lwHLLState sL sR uL uR fL fR - uL) :=
  FiniteVolume.hllStarFlux_sub_left h uL uR fL fR

theorem lwHLLStarFlux_sub_right {sL sR : ℝ} (h : sL ≠ sR) (uL uR fL fR : E) :
    lwHLLStarFlux sL sR uL uR fL fR - fR = sR • (lwHLLState sL sR uL uR fL fR - uR) :=
  FiniteVolume.hllStarFlux_sub_right h uL uR fL fR

end HLL

/-! ### 5. HLLC Numerical Flux for LWFR (Appendix A.4) -/

section HLLC

/-- Contact-wave velocity $u_*$ in the HLLC solver for LWFR:
$u_* = \frac{(S_r m_r - F_r^m) - (S_l m_l - F_l^m)}
{(S_r \rho_r - F_r^\rho) - (S_l \rho_l - F_l^\rho)}$. -/
noncomputable def lwHLLCUStar (sL sR : ℝ) (uL uR fL fR : Fin 3 → ℝ) : ℝ :=
  ((sR * uR 1 - fR 1) - (sL * uL 1 - fL 1)) /
    ((sR * uR 0 - fR 0) - (sL * uL 0 - fL 0))

theorem lwHLLCUStar_def (sL sR : ℝ) (uL uR fL fR : Fin 3 → ℝ) :
    lwHLLCUStar sL sR uL uR fL fR =
      ((sR * uR 1 - fR 1) - (sL * uL 1 - fL 1)) /
        ((sR * uR 0 - fR 0) - (sL * uL 0 - fL 0)) := rfl

/-- Star-region pressure $p_*$ in the HLLC solver for LWFR:
$p_* = \frac{(S_r m_r - F_r^m)(S_l \rho_l - F_l^\rho) - (S_l m_l - F_l^m)(S_r \rho_r - F_r^\rho)}
{(S_r \rho_r - F_r^\rho) - (S_l \rho_l - F_l^\rho)}$. -/
noncomputable def lwHLLCPStar (sL sR : ℝ) (uL uR fL fR : Fin 3 → ℝ) : ℝ :=
  ((sR * uR 1 - fR 1) * (sL * uL 0 - fL 0) -
    (sL * uL 1 - fL 1) * (sR * uR 0 - fR 0)) /
    ((sR * uR 0 - fR 0) - (sL * uL 0 - fL 0))

theorem lwHLLCPStar_def (sL sR : ℝ) (uL uR fL fR : Fin 3 → ℝ) :
    lwHLLCPStar sL sR uL uR fL fR =
      ((sR * uR 1 - fR 1) * (sL * uL 0 - fL 0) -
        (sL * uL 1 - fL 1) * (sR * uR 0 - fR 0)) /
        ((sR * uR 0 - fR 0) - (sL * uL 0 - fL 0)) := rfl

/-- Left and right star-region densities
$\rho_{*\alpha} = \frac{S_\alpha \rho_\alpha - F_\alpha^\rho}{S_\alpha - u_*}$. -/
noncomputable def lwHLLCRhoStar (sK uStar : ℝ) (uK fK : Fin 3 → ℝ) : ℝ :=
  (sK * uK 0 - fK 0) / (sK - uStar)

theorem lwHLLCRhoStar_def (sK uStar : ℝ) (uK fK : Fin 3 → ℝ) :
    lwHLLCRhoStar sK uStar uK fK = (sK * uK 0 - fK 0) / (sK - uStar) := rfl

/-- Star-region total energy
$E_{*\alpha} = \frac{p_* u_* + S_\alpha E_\alpha - F_\alpha^E}{S_\alpha - u_*}$. -/
noncomputable def lwHLLCEStar (sK uStar pStar : ℝ) (uK fK : Fin 3 → ℝ) : ℝ :=
  (pStar * uStar + sK * uK 2 - fK 2) / (sK - uStar)

theorem lwHLLCEStar_def (sK uStar pStar : ℝ) (uK fK : Fin 3 → ℝ) :
    lwHLLCEStar sK uStar pStar uK fK = (pStar * uStar + sK * uK 2 - fK 2) / (sK - uStar) := rfl

/-- Star-region conserved state vector
$U_{*\alpha} = (\rho_{*\alpha}, \rho_{*\alpha} u_*, E_{*\alpha})^\top$. -/
noncomputable def lwHLLCStarState (sK uStar pStar : ℝ) (uK fK : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let rhoStar := lwHLLCRhoStar sK uStar uK fK
  ![rhoStar, rhoStar * uStar, lwHLLCEStar sK uStar pStar uK fK]

theorem lwHLLCStarState_def (sK uStar pStar : ℝ) (uK fK : Fin 3 → ℝ) :
    lwHLLCStarState sK uStar pStar uK fK =
      let rhoStar := lwHLLCRhoStar sK uStar uK fK
      ![rhoStar, rhoStar * uStar, lwHLLCEStar sK uStar pStar uK fK] := rfl

@[grind =]
theorem lwHLLCStarState_apply (sK uStar pStar : ℝ) (uK fK : Fin 3 → ℝ) (i : Fin 3) :
    lwHLLCStarState sK uStar pStar uK fK i =
      (let rhoStar := lwHLLCRhoStar sK uStar uK fK
       ![rhoStar, rhoStar * uStar, lwHLLCEStar sK uStar pStar uK fK] i) := rfl

@[simp]
theorem lwHLLCStarState_zero (sK uStar pStar : ℝ) (uK fK : Fin 3 → ℝ) :
    lwHLLCStarState sK uStar pStar uK fK 0 = lwHLLCRhoStar sK uStar uK fK := rfl

@[simp]
theorem lwHLLCStarState_one (sK uStar pStar : ℝ) (uK fK : Fin 3 → ℝ) :
    lwHLLCStarState sK uStar pStar uK fK 1 = lwHLLCRhoStar sK uStar uK fK * uStar := rfl

@[simp]
theorem lwHLLCStarState_two (sK uStar pStar : ℝ) (uK fK : Fin 3 → ℝ) :
    lwHLLCStarState sK uStar pStar uK fK 2 = lwHLLCEStar sK uStar pStar uK fK := rfl

/-- Star-region HLLC numerical flux $F_{*\alpha} = F_\alpha + S_\alpha (U_{*\alpha} - U_\alpha)$. -/
noncomputable def lwHLLCStarFlux (sK uStar pStar : ℝ) (uK fK : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fK + sK • (lwHLLCStarState sK uStar pStar uK fK - uK)

theorem lwHLLCStarFlux_def (sK uStar pStar : ℝ) (uK fK : Fin 3 → ℝ) :
    lwHLLCStarFlux sK uStar pStar uK fK =
      fK + sK • (lwHLLCStarState sK uStar pStar uK fK - uK) := rfl

@[grind =]
theorem lwHLLCStarFlux_apply (sK uStar pStar : ℝ) (uK fK : Fin 3 → ℝ) (i : Fin 3) :
    lwHLLCStarFlux sK uStar pStar uK fK i =
      fK i + sK * (lwHLLCStarState sK uStar pStar uK fK i - uK i) := rfl

/-- Full piecewise HLLC numerical flux for LWFR from Appendix A.4. -/
noncomputable def lwHLLCFlux (sL sR : ℝ) (uL uR fL fR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let uStar := lwHLLCUStar sL sR uL uR fL fR
  let pStar := lwHLLCPStar sL sR uL uR fL fR
  if 0 < sL then fL
  else if sR < 0 then fR
  else if 0 ≤ uStar then lwHLLCStarFlux sL uStar pStar uL fL
  else lwHLLCStarFlux sR uStar pStar uR fR

theorem lwHLLCFlux_def (sL sR : ℝ) (uL uR fL fR : Fin 3 → ℝ) :
    lwHLLCFlux sL sR uL uR fL fR =
      (let uStar := lwHLLCUStar sL sR uL uR fL fR
       let pStar := lwHLLCPStar sL sR uL uR fL fR
       if 0 < sL then fL
       else if sR < 0 then fR
       else if 0 ≤ uStar then lwHLLCStarFlux sL uStar pStar uL fL
       else lwHLLCStarFlux sR uStar pStar uR fR) := rfl

/-- Left pressure consistency (`\label{eq:pstar}`):
$p_* = F_l^m - S_l m_l + u_*(S_l \rho_l - F_l^\rho)$. -/
theorem lwHLLCPStar_eq_left {sL sR : ℝ} {uL uR fL fR : Fin 3 → ℝ}
    (hden : (sR * uR 0 - fR 0) - (sL * uL 0 - fL 0) ≠ 0) :
    lwHLLCPStar sL sR uL uR fL fR =
      fL 1 - sL * uL 1 + lwHLLCUStar sL sR uL uR fL fR * (sL * uL 0 - fL 0) := by
  rw [lwHLLCPStar_def, lwHLLCUStar_def]
  field_simp [hden]
  ring

/-- Right pressure consistency (`\label{eq:pstar}`):
$p_* = F_r^m - S_r m_r + u_*(S_r \rho_r - F_r^\rho)$. -/
theorem lwHLLCPStar_eq_right {sL sR : ℝ} {uL uR fL fR : Fin 3 → ℝ}
    (hden : (sR * uR 0 - fR 0) - (sL * uL 0 - fL 0) ≠ 0) :
    lwHLLCPStar sL sR uL uR fL fR =
      fR 1 - sR * uR 1 + lwHLLCUStar sL sR uL uR fL fR * (sR * uR 0 - fR 0) := by
  rw [lwHLLCPStar_def, lwHLLCUStar_def]
  field_simp [hden]
  ring

/-- Left pressure consistency in terms of `lwHLLCRhoStar` (`\label{eq:pstar}`):
$p_* = F_l^m - S_l m_l + \rho_{*l} u_*(S_l - u_*)$. -/
theorem lwHLLCPStar_eq_left_rhoStar {sL sR : ℝ} {uL uR fL fR : Fin 3 → ℝ}
    (hden : (sR * uR 0 - fR 0) - (sL * uL 0 - fL 0) ≠ 0)
    (hsL : sL - lwHLLCUStar sL sR uL uR fL fR ≠ 0) :
    lwHLLCPStar sL sR uL uR fL fR =
      fL 1 - sL * uL 1 +
        lwHLLCRhoStar sL (lwHLLCUStar sL sR uL uR fL fR) uL fL *
          lwHLLCUStar sL sR uL uR fL fR * (sL - lwHLLCUStar sL sR uL uR fL fR) := by
  rw [lwHLLCPStar_eq_left hden, lwHLLCRhoStar_def]
  field_simp [hsL]

/-- Right pressure consistency in terms of `lwHLLCRhoStar` (`\label{eq:pstar}`):
$p_* = F_r^m - S_r m_r + \rho_{*r} u_*(S_r - u_*)$. -/
theorem lwHLLCPStar_eq_right_rhoStar {sL sR : ℝ} {uL uR fL fR : Fin 3 → ℝ}
    (hden : (sR * uR 0 - fR 0) - (sL * uL 0 - fL 0) ≠ 0)
    (hsR : sR - lwHLLCUStar sL sR uL uR fL fR ≠ 0) :
    lwHLLCPStar sL sR uL uR fL fR =
      fR 1 - sR * uR 1 +
        lwHLLCRhoStar sR (lwHLLCUStar sL sR uL uR fL fR) uR fR *
          lwHLLCUStar sL sR uL uR fL fR * (sR - lwHLLCUStar sL sR uL uR fL fR) := by
  rw [lwHLLCPStar_eq_right hden, lwHLLCRhoStar_def]
  field_simp [hsR]

/-- Componentwise Rankine–Hugoniot jump conditions across an outer wave of speed `sK`
(Appendix A.4):
$[\rho_* u_*, p_* + \rho_* u_*^2, (E_* + p_*) u_*]^\top - S_\alpha U_{*\alpha} =
F_\alpha - S_\alpha U_\alpha$. -/
theorem lwHLLCStarFlux_rankineHugoniot {sK uStar pStar : ℝ} {uK fK : Fin 3 → ℝ}
    (hs : sK - uStar ≠ 0) (hp : pStar = fK 1 - sK * uK 1 + uStar * (sK * uK 0 - fK 0)) :
    let rhoStar := lwHLLCRhoStar sK uStar uK fK
    let EStar := lwHLLCEStar sK uStar pStar uK fK
    ![rhoStar * uStar, pStar + rhoStar * uStar ^ 2, (EStar + pStar) * uStar] -
        sK • lwHLLCStarState sK uStar pStar uK fK =
      fK - sK • uK := by
  refine fin3_vec_ext ?_ ?_ ?_
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lwHLLCStarState_zero, lwHLLCRhoStar_def]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    field_simp [hs]
    ring
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lwHLLCStarState_one, lwHLLCRhoStar_def,
      hp]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    field_simp [hs]
    ring
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lwHLLCStarState_two, lwHLLCEStar_def]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    field_simp [hs]
    ring

/-- Left Rankine–Hugoniot jump conditions in terms of `lwHLLCUStar` and `lwHLLCPStar`. -/
theorem lwHLLCStarFlux_rankineHugoniot_left {sL sR : ℝ} {uL uR fL fR : Fin 3 → ℝ}
    (hden : (sR * uR 0 - fR 0) - (sL * uL 0 - fL 0) ≠ 0)
    (hsL : sL - lwHLLCUStar sL sR uL uR fL fR ≠ 0) :
    let uStar := lwHLLCUStar sL sR uL uR fL fR
    let pStar := lwHLLCPStar sL sR uL uR fL fR
    let rhoStar := lwHLLCRhoStar sL uStar uL fL
    let EStar := lwHLLCEStar sL uStar pStar uL fL
    ![rhoStar * uStar, pStar + rhoStar * uStar ^ 2, (EStar + pStar) * uStar] -
        sL • lwHLLCStarState sL uStar pStar uL fL =
      fL - sL • uL :=
  lwHLLCStarFlux_rankineHugoniot hsL (lwHLLCPStar_eq_left hden)

/-- Right Rankine–Hugoniot jump conditions in terms of `lwHLLCUStar` and `lwHLLCPStar`. -/
theorem lwHLLCStarFlux_rankineHugoniot_right {sL sR : ℝ} {uL uR fL fR : Fin 3 → ℝ}
    (hden : (sR * uR 0 - fR 0) - (sL * uL 0 - fL 0) ≠ 0)
    (hsR : sR - lwHLLCUStar sL sR uL uR fL fR ≠ 0) :
    let uStar := lwHLLCUStar sL sR uL uR fL fR
    let pStar := lwHLLCPStar sL sR uL uR fL fR
    let rhoStar := lwHLLCRhoStar sR uStar uR fR
    let EStar := lwHLLCEStar sR uStar pStar uR fR
    ![rhoStar * uStar, pStar + rhoStar * uStar ^ 2, (EStar + pStar) * uStar] -
        sR • lwHLLCStarState sR uStar pStar uR fR =
      fR - sR • uR :=
  lwHLLCStarFlux_rankineHugoniot hsR (lwHLLCPStar_eq_right hden)

/-- Explicit three-component formula for `lwHLLCStarFlux` under the star-pressure relation. -/
theorem lwHLLCStarFlux_eq_fluxVec {sK uStar pStar : ℝ} {uK fK : Fin 3 → ℝ}
    (hs : sK - uStar ≠ 0) (hp : pStar = fK 1 - sK * uK 1 + uStar * (sK * uK 0 - fK 0)) :
    let rhoStar := lwHLLCRhoStar sK uStar uK fK
    let EStar := lwHLLCEStar sK uStar pStar uK fK
    lwHLLCStarFlux sK uStar pStar uK fK =
      ![rhoStar * uStar, pStar + rhoStar * uStar ^ 2, (EStar + pStar) * uStar] := by
  have hrh := lwHLLCStarFlux_rankineHugoniot hs hp
  dsimp only at hrh
  rw [lwHLLCStarFlux_def,
    show fK + sK • (lwHLLCStarState sK uStar pStar uK fK - uK) =
      (fK - sK • uK) + sK • lwHLLCStarState sK uStar pStar uK fK by module,
    ← hrh]
  abel

theorem lwHLLCStarFlux_eq_finiteVolume (sK uStar pStar : ℝ) (uK fK : Fin 3 → ℝ) :
    lwHLLCStarFlux sK uStar pStar uK fK =
      FiniteVolume.hllcStarFlux sK uK fK (lwHLLCStarState sK uStar pStar uK fK) := rfl

/-- Equivalence of `lwHLLCFlux` and `FiniteVolume.hllcFlux` for strictly ordered wave speeds
`sL < u_* < sR`. -/
theorem lwHLLCFlux_eq_finiteVolume {sL sR : ℝ} {uL uR fL fR : Fin 3 → ℝ}
    (hL : sL < lwHLLCUStar sL sR uL uR fL fR)
    (hR : lwHLLCUStar sL sR uL uR fL fR < sR) :
    lwHLLCFlux sL sR uL uR fL fR =
      FiniteVolume.hllcFlux sL (lwHLLCUStar sL sR uL uR fL fR) sR uL uR fL fR
        (lwHLLCStarState sL (lwHLLCUStar sL sR uL uR fL fR)
          (lwHLLCPStar sL sR uL uR fL fR) uL fL)
        (lwHLLCStarState sR (lwHLLCUStar sL sR uL uR fL fR)
          (lwHLLCPStar sL sR uL uR fL fR) uR fR) := by
  rw [lwHLLCFlux_def, FiniteVolume.hllcFlux_def]
  dsimp only
  rw [← lwHLLCStarFlux_eq_finiteVolume, ← lwHLLCStarFlux_eq_finiteVolume]
  set uStar := lwHLLCUStar sL sR uL uR fL fR
  set pStar := lwHLLCPStar sL sR uL uR fL fR
  rcases lt_trichotomy sL 0 with hsL | hsL0 | hsL
  · have hnsL_lt : ¬ 0 < sL := not_lt.mpr hsL.le
    have hnsL_le : ¬ 0 ≤ sL := not_le.mpr hsL
    rcases lt_trichotomy sR 0 with hsR | hsR0 | hsR
    · have hu : ¬ 0 ≤ uStar := not_le.mpr (hR.trans hsR)
      simp [hnsL_lt, hnsL_le, hsR, hsR.le, hu]
    · have hu : ¬ 0 ≤ uStar := not_le.mpr (hsR0 ▸ hR)
      simp [hnsL_lt, hnsL_le, hsR0, hu, lwHLLCStarFlux_eq_finiteVolume]
    · have hnsR_lt : ¬ sR < 0 := not_lt.mpr hsR.le
      have hnsR_le : ¬ sR ≤ 0 := not_le.mpr hsR
      by_cases hu : 0 ≤ uStar
      · simp [hnsL_lt, hnsL_le, hnsR_lt, hu]
      · simp [hnsL_lt, hnsL_le, hnsR_lt, hnsR_le, hu]
  · have hu_pos : 0 < uStar := hsL0 ▸ hL
    simp [hsL0, hu_pos.le, not_lt.mpr (hu_pos.trans hR).le, lwHLLCStarFlux_eq_finiteVolume]
  · simp [hsL, hsL.le]

/-- **Integral consistency of the LWFR HLLC star states**:
$(u_* - S_l) U_{*l} + (S_r - u_*) U_{*r} = (S_r - S_l) U^{\mathrm{HLL}}$. -/
theorem lwHLLC_integral_consistency {sL sR pStar : ℝ} (hs : sL ≠ sR)
    {uL uR fL fR : Fin 3 → ℝ}
    (hsL : sL - lwHLLCUStar sL sR uL uR fL fR ≠ 0)
    (hsR : sR - lwHLLCUStar sL sR uL uR fL fR ≠ 0)
    (hden : (sR * uR 0 - fR 0) - (sL * uL 0 - fL 0) ≠ 0) :
    let uStar := lwHLLCUStar sL sR uL uR fL fR
    (uStar - sL) • lwHLLCStarState sL uStar pStar uL fL +
        (sR - uStar) • lwHLLCStarState sR uStar pStar uR fR =
      (sR - sL) • lwHLLState sL sR uL uR fL fR := by
  set uStar := lwHLLCUStar sL sR uL uR fL fR
  rw [lwHLLState_eq_finiteVolume, FiniteVolume.smul_hllState hs]
  refine fin3_vec_ext ?_ ?_ ?_
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lwHLLCStarState_zero,
      lwHLLCRhoStar_def]
    field_simp [hsL, hsR]
    ring
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lwHLLCStarState_one,
      lwHLLCRhoStar_def]
    have hu_eq : uStar * ((sR * uR 0 - fR 0) - (sL * uL 0 - fL 0)) =
        (sR * uR 1 - fR 1) - (sL * uL 1 - fL 1) := by
      change lwHLLCUStar sL sR uL uR fL fR * _ = _
      rw [lwHLLCUStar_def]
      exact div_mul_cancel₀ _ hden
    have hcalc : (uStar - sL) * ((sL * uL 0 - fL 0) / (sL - uStar) * uStar) +
          (sR - uStar) * ((sR * uR 0 - fR 0) / (sR - uStar) * uStar) =
        uStar * ((sR * uR 0 - fR 0) - (sL * uL 0 - fL 0)) := by
      field_simp [hsL, hsR]
      ring
    rw [hcalc, hu_eq]
    ring
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lwHLLCStarState_two,
      lwHLLCEStar_def]
    field_simp [hsL, hsR]
    ring

/-- **Contact-wave Rankine–Hugoniot jump condition** for LWFR HLLC star fluxes:
$F_{*r} - F_{*l} = u_*(U_{*r} - U_{*l})$. -/
theorem lwHLLCStarFlux_contact_jump {sL sR pStar : ℝ} (hs : sL ≠ sR)
    {uL uR fL fR : Fin 3 → ℝ}
    (hsL : sL - lwHLLCUStar sL sR uL uR fL fR ≠ 0)
    (hsR : sR - lwHLLCUStar sL sR uL uR fL fR ≠ 0)
    (hden : (sR * uR 0 - fR 0) - (sL * uL 0 - fL 0) ≠ 0) :
    let uStar := lwHLLCUStar sL sR uL uR fL fR
    lwHLLCStarFlux sR uStar pStar uR fR - lwHLLCStarFlux sL uStar pStar uL fL =
      uStar • (lwHLLCStarState sR uStar pStar uR fR - lwHLLCStarState sL uStar pStar uL fL) := by
  dsimp only
  set uStar := lwHLLCUStar sL sR uL uR fL fR
  rw [lwHLLCStarFlux_eq_finiteVolume, lwHLLCStarFlux_eq_finiteVolume,
    ← FiniteVolume.hllc_integral_consistency_iff_contact_rankineHugoniot hs]
  simpa [lwHLLState_eq_finiteVolume] using lwHLLC_integral_consistency hs hsL hsR hden

/-- **Exact resolution of stationary contact discontinuities by LWFR HLLC flux**:
for zero velocities $v_L = v_R = 0$, equal pressures $p_L = p_R = p$, and subsonic speeds
`sL < 0 < sR` (`γ ≠ 1`, `0 < ρL`, `0 < ρR`), `lwHLLCFlux` returns `![0, p, 0]`. -/
theorem lwHLLCFlux_stationary_contact {γ ρL ρR sL sR : ℝ} (hγ : γ ≠ 1)
    (hρL : 0 < ρL) (hρR : 0 < ρR) (hsL : sL < 0) (hsR : 0 < sR) (p : ℝ) :
    let uL := euler1DConserved γ ρL 0 p
    let uR := euler1DConserved γ ρR 0 p
    lwHLLCFlux sL sR uL uR (euler1DFlux γ uL) (euler1DFlux γ uR) = ![0, p, 0] := by
  intro uL uR
  have hfL : euler1DFlux γ uL = ![0, p, 0] := by
    rw [euler1DFlux_conserved_eq_prim hρL.ne' hγ]
    simp [euler1DFluxPrim_def]
  have hfR : euler1DFlux γ uR = ![0, p, 0] := by
    rw [euler1DFlux_conserved_eq_prim hρR.ne' hγ]
    simp [euler1DFluxPrim_def]
  have hden : (sR * uR 0 - euler1DFlux γ uR 0) - (sL * uL 0 - euler1DFlux γ uL 0) =
      sR * ρR - sL * ρL := by
    rw [hfL, hfR]
    simp [uL, uR]
  have hden_pos : 0 < sR * ρR - sL * ρL := by nlinarith
  have huStar : lwHLLCUStar sL sR uL uR (euler1DFlux γ uL) (euler1DFlux γ uR) = 0 := by
    rw [lwHLLCUStar_def, hden, hfL, hfR]
    simp [uL, uR]
  have hpStar : lwHLLCPStar sL sR uL uR (euler1DFlux γ uL) (euler1DFlux γ uR) = p := by
    rw [lwHLLCPStar_eq_left (hden.symm ▸ hden_pos.ne'), huStar, hfL]
    simp [uL]
  have hStateL : lwHLLCStarState sL 0 p uL (euler1DFlux γ uL) = uL := by
    refine fin3_vec_ext ?_ ?_ ?_
    · simp only [lwHLLCStarState_zero, lwHLLCRhoStar_def, hfL, Matrix.cons_val_zero, sub_zero,
        uL, euler1DConserved_zero]
      exact mul_div_cancel_left₀ ρL hsL.ne
    · simp [lwHLLCStarState_one, uL]
    · simp only [lwHLLCStarState_two, lwHLLCEStar_def, hfL, mul_zero, zero_add, sub_zero]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      exact mul_div_cancel_left₀ (uL 2) hsL.ne
  rw [lwHLLCFlux_def]
  dsimp only
  rw [huStar, hpStar]
  simp only [not_lt.mpr hsL.le, ↓reduceIte, not_lt.mpr hsR.le, le_refl, lwHLLCStarFlux_def,
    hStateL, sub_self, smul_zero, add_zero]
  exact hfL

/-- Diagonal consistency of `lwHLLCFlux` on a 1D Euler state `u` with `u 0 ≠ 0` and wave speeds
`sL < u 1 / u 0 < sR`. -/
theorem lwHLLCFlux_self {γ sL sR : ℝ} {u : Fin 3 → ℝ} (hρ : u 0 ≠ 0)
    (hsL : sL < u 1 / u 0) (hsR : u 1 / u 0 < sR) :
    lwHLLCFlux sL sR u u (euler1DFlux γ u) (euler1DFlux γ u) = euler1DFlux γ u := by
  set f := euler1DFlux γ u
  set v := u 1 / u 0
  have hf0 : f 0 = u 1 := rfl
  have hf1 : f 1 = euler1DPressure γ u + u 1 ^ 2 / u 0 := rfl
  have hf2 : f 2 = (u 2 + euler1DPressure γ u) * (u 1 / u 0) := rfl
  have hden : (sR * u 0 - f 0) - (sL * u 0 - f 0) = (sR - sL) * u 0 := by ring
  have hden_ne : (sR * u 0 - f 0) - (sL * u 0 - f 0) ≠ 0 := by
    rw [hden]
    exact mul_ne_zero (sub_ne_zero.mpr (hsL.trans hsR).ne') hρ
  have huStar : lwHLLCUStar sL sR u u f f = v := by
    rw [lwHLLCUStar_def, hden]
    have hnum : (sR * u 1 - f 1) - (sL * u 1 - f 1) = (sR - sL) * u 1 := by ring
    rw [hnum]
    dsimp only [v]
    field_simp [(sub_ne_zero.mpr (hsL.trans hsR).ne'), hρ]
  have hpStar : lwHLLCPStar sL sR u u f f = euler1DPressure γ u := by
    rw [lwHLLCPStar_eq_left hden_ne, huStar, hf1, hf0]
    dsimp only [v]
    field_simp [hρ]
    ring
  have hState : ∀ sK : ℝ, sK - v ≠ 0 → lwHLLCStarState sK v (euler1DPressure γ u) u f = u := by
    intro sK hsK
    dsimp only [v] at hsK ⊢
    have hsK_mul : sK * u 0 - u 1 ≠ 0 := fun h0 ↦
      hsK (by rw [sub_eq_zero, eq_div_iff hρ]; linarith)
    refine fin3_vec_ext ?_ ?_ ?_
    · rw [lwHLLCStarState_zero, lwHLLCRhoStar_def, hf0]
      field_simp [hρ, hsK_mul]
    · rw [lwHLLCStarState_one, lwHLLCRhoStar_def, hf0]
      field_simp [hρ, hsK_mul]
    · rw [lwHLLCStarState_two, lwHLLCEStar_def, hf2]
      have hsK_mul' : u 0 * sK - u 1 ≠ 0 := by rwa [mul_comm]
      field_simp [hρ, hsK_mul']
      ring
  have hStateL : lwHLLCStarState sL v (euler1DPressure γ u) u f = u :=
    hState sL (sub_ne_zero.mpr hsL.ne)
  have hStateR : lwHLLCStarState sR v (euler1DPressure γ u) u f = u :=
    hState sR (sub_ne_zero.mpr hsR.ne')
  rw [lwHLLCFlux_def]
  dsimp only
  rw [huStar, hpStar]
  split_ifs
  · rfl
  · rfl
  · simp [lwHLLCStarFlux_def, hStateL]
  · simp [lwHLLCStarFlux_def, hStateR]

end HLLC

/-! ### 6. Concrete Non-Vacuity Witnesses (Air Polytropic Gas `γ = 7 / 5` and Section 9.6) -/

section Witnesses

/-- Non-vacuity witness on the Section 9.6 stationary contact discontinuity (`γ = 7 / 5`,
`ρL = 1`, `ρR = 2`, `vL = vR = 0`, `p = 1`, `sL = -2`, `sR = 2`): Roe sound-speed squared is
strictly positive, the exact Roe jump holds, `eulerRoeFlux` and `lwHLLCFlux` resolve the interface
flux cleanly to `![0, 1, 0]`, whereas `lwHLLFlux` and `eulerRusanovFlux` introduce non-zero mass
dissipation. -/
theorem stationary_contact_witness :
    let γ : ℝ := 7 / 5
    let uL := euler1DConserved γ 1 0 1
    let uR := euler1DConserved γ 2 0 1
    let fL := euler1DFlux γ uL
    let fR := euler1DFlux γ uR
    0 < roeAvgSoundSpeedSq γ uL uR ∧
      fR - fL = euler1DFluxJacobian γ (roeAvgVel uL uR) (roeAvgEnthalpy γ uL uR) *ᵥ (uR - uL) ∧
      eulerRoeFlux γ uL uR uL uR fL fR = ![0, 1, 0] ∧
      lwHLLCFlux (-2) 2 uL uR fL fR = ![0, 1, 0] ∧
      lwHLLFlux (-2) 2 uL uR fL fR = ![-1, 1, 0] ∧
      eulerRusanovFlux γ uL uR uL uR fL fR =
        ![max (euler1DWaveSpeed γ uL) (euler1DWaveSpeed γ uR) * (-1 / 2), 1, 0] := by
  dsimp only
  have hfL : euler1DFlux (7 / 5) (euler1DConserved (7 / 5) 1 0 1) = ![0, 1, 0] := by
    rw [euler1DFlux_conserved_eq_prim one_ne_zero (by norm_num)]
    simp [euler1DFluxPrim_def]
  have hfR : euler1DFlux (7 / 5) (euler1DConserved (7 / 5) 2 0 1) = ![0, 1, 0] := by
    rw [euler1DFlux_conserved_eq_prim two_ne_zero (by norm_num)]
    simp [euler1DFluxPrim_def]
  refine ⟨roeAvgSoundSpeedSq_pos_conserved (by norm_num) one_pos two_pos one_pos one_pos 0 0,
    euler1DFlux_sub_eq_roeJacobian_mulVec (7 / 5) one_pos two_pos,
    eulerRoeFlux_stationary_contact (by norm_num) one_ne_zero two_ne_zero 1,
    lwHLLCFlux_stationary_contact (by norm_num) one_pos two_pos (by norm_num) (by norm_num) 1,
    ?_, ?_⟩
  · rw [lwHLLFlux_def]
    simp only [show ¬ (0 : ℝ) < -2 by norm_num, ↓reduceIte, show ¬ (2 : ℝ) < 0 by norm_num,
      lwHLLStarFlux_def, hfL, hfR]
    refine fin3_vec_ext ?_ ?_ ?_
    · simp [euler1DConserved_def]
      norm_num
    · simp [euler1DConserved_def]
    · simp [euler1DConserved_def]
  · refine fin3_vec_ext ?_ ?_ ?_
    · rw [eulerRusanovFlux_apply, hfL, hfR]
      simp only [Matrix.cons_val_zero, euler1DConserved_zero]
      ring
    · rw [eulerRusanovFlux_apply, hfL, hfR]
      simp only [Matrix.cons_val_one, euler1DConserved_one]
      norm_num
    · rw [eulerRusanovFlux_apply, hfL, hfR]
      simp only [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, euler1DConserved_two]
      norm_num

end Witnesses

end Papers.arxiv_2207_02954
