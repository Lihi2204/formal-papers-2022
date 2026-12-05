module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Shaoshuai Chu, Michael
   Herty, Alexander Kurganov, Maria Lukacova-Medvidova, "Local Characteristic Decomposition
   Based Central-Upwind Scheme", arXiv:2206.08803, https://arxiv.org/abs/2206.08803, DOI:
   https://doi.org/10.1016/j.jcp.2022.111718. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2206_08803.CentralUpwind1D
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# LCD Matrices and Spectral Decomposition for the 1-D Euler Equations

Formalization of Appendix A of Chertock, Chu, Herty, Kurganov, and
Lukáčová-Medviďová (`arXiv:2206.08803`), covering the 1-D compressible Euler equations of gas
dynamics with ideal-gas equation of state, physical flux $\mathbf{F}(\mathbf{U})$, analytical
Jacobian $A(\mathbf{U}) = \frac{\partial \mathbf{F}}{\partial \mathbf{U}}(\mathbf{U})$,
interface-averaged state $(\hat{\rho}, \hat{u}, \hat{p}, \hat{H}, \hat{E})$, right eigenvector
matrix $R_{j+1/2}$, explicit inverse matrix $R^{-1}_{j+1/2}$, and exact spectral
diagonalization $R^{-1}_{j+1/2} \widehat{A}_{j+1/2} R_{j+1/2} =
\mathrm{diag}(\hat{u}-\hat{c}, \hat{u}, \hat{u}+\hat{c})$.

## Main declarations

- `Papers.arxiv_2206_08803.eulerDensity1D`, `Papers.arxiv_2206_08803.eulerVelocity1D`,
  `Papers.arxiv_2206_08803.eulerPressure1D`, `Papers.arxiv_2206_08803.eulerEnthalpy1D`,
  `Papers.arxiv_2206_08803.eulerSoundSpeed1D`, `Papers.arxiv_2206_08803.eulerFlux1D`,
  `Papers.arxiv_2206_08803.eulerFlux1D_posHom`,
  `Papers.arxiv_2206_08803.two_mul_enthalpy_sub_sq_eq`: primitive variables, ideal-gas equation
  of state, total specific enthalpy, sound speed, conservative flux vector $\mathbf{F}(\mathbf{U})$
  for 1-D gas dynamics, degree-1 positive homogeneity, and the enthalpy parameter identity
  $\phi = 2H - u^2$.
- `Papers.arxiv_2206_08803.eulerJacobian1DFromPrim`,
  `Papers.arxiv_2206_08803.eulerJacobian1D`,
  `Papers.arxiv_2206_08803.eulerJacobian1D_eq_eulerJacobian1DFromPrim`,
  `Papers.arxiv_2206_08803.eulerJacobian1D_mulVec_self`,
  `Papers.arxiv_2206_08803.jacobianMatrix_eulerFlux1D`: analytical Jacobian matrix
  $A(\mathbf{U})$, Euler homogeneity identity $A(\mathbf{U})\mathbf{U} = \mathbf{F}(\mathbf{U})$,
  and proof that it equals the Fréchet derivative matrix `jacobianMatrix (eulerFlux1D γ) U`
  whenever $\rho \neq 0$.
- `Papers.arxiv_2206_08803.eulerAvgRho1D`, `Papers.arxiv_2206_08803.eulerAvgVel1D`,
  `Papers.arxiv_2206_08803.eulerAvgPress1D`, `Papers.arxiv_2206_08803.eulerAvgEnergy1D`,
  `Papers.arxiv_2206_08803.eulerAvgEnthalpy1D`, `Papers.arxiv_2206_08803.eulerAvgSoundSpeed1D`,
  `Papers.arxiv_2206_08803.eulerAvgJacobian1D`: interface-averaged state and Jacobian
  $\widehat{A}_{j+1/2}$.
- `Papers.arxiv_2206_08803.eulerRightEig1D`, `Papers.arxiv_2206_08803.eulerInverse1D`,
  `Papers.arxiv_2206_08803.eulerInverse1D_mul_eulerRightEig1D`,
  `Papers.arxiv_2206_08803.eulerRightEig1D_mul_eulerInverse1D`,
  `Papers.arxiv_2206_08803.eulerInverse1D_mul_eulerJacobian1D_mul_eulerRightEig1D`,
  `Papers.arxiv_2206_08803.eulerInverse1D_mul_eulerJacobian1D_mul_eulerRightEig1D_at_state`,
  `Papers.arxiv_2206_08803.jacobianMatrix_eulerFlux1D_diag`,
  `Papers.arxiv_2206_08803.eulerAvgEig1D_inv`,
  `Papers.arxiv_2206_08803.eulerAvgJacobian1D_diag`: explicit right eigenvector matrix $R$,
  inverse $R^{-1}$, two-sided invertibility, and exact eigenvalue diagonalization of the
  primitive, unaveraged Fréchet, and interface-averaged 1-D Euler Jacobians.

## Source correspondence

- `Chertock-Chu-Herty-Kurganov-Lukacova.tex` (`\label{appa}`,
  lines `902`–`950`):
  - Conservative vector, flux, and EOS (lines `904`–`912`): `eulerDensity1D`, `eulerVelocity1D`,
    `eulerPressure1D`, `eulerEnthalpy1D`, `eulerFlux1D`, `eulerFlux1D_posHom`.
  - Analytical & averaged Jacobians (lines `916`–`928`): `eulerJacobian1DFromPrim`,
    `eulerJacobian1D`, `eulerJacobian1D_mulVec_self`, `jacobianMatrix_eulerFlux1D`,
    `eulerAvgJacobian1D`.
  - Interface averages (lines `931`–`938`): `eulerAvgRho1D`, `eulerAvgVel1D`, `eulerAvgPress1D`,
    `eulerAvgEnergy1D`, `eulerAvgEnthalpy1D`.
  - Eigenvector matrices $R_{j+1/2}$ and $R^{-1}_{j+1/2}$ (lines `943`–`949`):
    `eulerRightEig1D`, `eulerInverse1D`, `eulerInverse1D_mul_eulerRightEig1D`,
    `eulerRightEig1D_mul_eulerInverse1D`,
    `eulerInverse1D_mul_eulerJacobian1D_mul_eulerRightEig1D`,
    `eulerInverse1D_mul_eulerJacobian1D_mul_eulerRightEig1D_at_state`,
    `jacobianMatrix_eulerFlux1D_diag`.

## Formalization notes

- In `Chertock-Chu-Herty-Kurganov-Lukacova.tex:919`, the `(3, 1)` entry of the unaveraged
  Jacobian $A(\mathbf{U})$ prints $-\frac{\gamma u \hat{E}}{\rho} + (\gamma - 1) u^3$ with a
  hat on $\hat{E}$ before interface averages are introduced; `eulerJacobian1D` uses the
  unaveraged total energy $E = U_2$, which matches the exact Fréchet derivative of
  $\mathbf{F}(\mathbf{U})$ (`jacobianMatrix_eulerFlux1D`).
-/

@[expose] public section

namespace Papers.arxiv_2206_08803

section EulerState1D

/-- Fluid density $\rho = U_0$ of the 1-D conservative state $\mathbf{U} = (\rho, \rho u, E)^T$. -/
def eulerDensity1D (U : Fin 3 → ℝ) : ℝ := U 0

/-- Fluid velocity $u = (\rho u) / \rho = U_1 / U_0$. -/
noncomputable def eulerVelocity1D (U : Fin 3 → ℝ) : ℝ := U 1 / U 0

/-- Ideal-gas pressure $p = (\gamma - 1)\bigl(E - \frac{1}{2}\rho u^2\bigr)$ with specific heat
ratio $\gamma$. -/
noncomputable def eulerPressure1D (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (U 2 - (1 / 2 : ℝ) * U 0 * (eulerVelocity1D U) ^ 2)

/-- Total specific enthalpy $H = \frac{E + p}{\rho}$. -/
noncomputable def eulerEnthalpy1D (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  (U 2 + eulerPressure1D γ U) / U 0

/-- Acoustic sound speed $c = \sqrt{\gamma p / \rho}$. -/
noncomputable def eulerSoundSpeed1D (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (γ * eulerPressure1D γ U / U 0)

/-- Physical flux vector $\mathbf{F}(\mathbf{U}) = (\rho u,\, \rho u^2 + p,\, u(E + p))^T$ for
the 1-D Euler equations of gas dynamics. -/
noncomputable def eulerFlux1D (γ : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => U 1
  | 1 => U 0 * (eulerVelocity1D U) ^ 2 + eulerPressure1D γ U
  | 2 => eulerVelocity1D U * (U 2 + eulerPressure1D γ U)

@[simp, grind =]
theorem eulerFlux1D_zero (γ : ℝ) (U : Fin 3 → ℝ) : eulerFlux1D γ U 0 = U 1 := rfl

@[simp, grind =]
theorem eulerFlux1D_one (γ : ℝ) (U : Fin 3 → ℝ) :
    eulerFlux1D γ U 1 = U 0 * (eulerVelocity1D U) ^ 2 + eulerPressure1D γ U := rfl

@[simp, grind =]
theorem eulerFlux1D_two (γ : ℝ) (U : Fin 3 → ℝ) :
    eulerFlux1D γ U 2 = eulerVelocity1D U * (U 2 + eulerPressure1D γ U) := rfl

/-- Specific internal energy $e = \frac{p}{(\gamma - 1)\rho}$ from the ideal-gas EOS. -/
noncomputable def eulerSpecificInternalEnergy1D (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  eulerPressure1D γ U / ((γ - 1) * U 0)

/-- Total energy recovered from ideal-gas EOS $E = \frac{p}{\gamma - 1} + \frac{1}{2}\rho u^2$
whenever $\gamma - 1 \neq 0$. -/
theorem eulerEnergy1D_eq_of_pressure {γ : ℝ} (hγ1 : γ - 1 ≠ 0) (U : Fin 3 → ℝ) :
    U 2 = eulerPressure1D γ U / (γ - 1) + (1 / 2 : ℝ) * U 0 * (eulerVelocity1D U) ^ 2 := by
  dsimp only [eulerPressure1D]
  field_simp [hγ1]
  ring

/-- Total energy identity $E = \rho e + \frac{1}{2}\rho u^2$ from Appendix A whenever
$\rho \neq 0$ and $\gamma - 1 \neq 0$. -/
theorem eulerEnergy1D_eq_internal_add_kinetic {γ : ℝ} (hγ1 : γ - 1 ≠ 0) {U : Fin 3 → ℝ}
    (hρ : U 0 ≠ 0) :
    U 2 = U 0 * eulerSpecificInternalEnergy1D γ U +
      (1 / 2 : ℝ) * U 0 * (eulerVelocity1D U) ^ 2 := by
  dsimp only [eulerSpecificInternalEnergy1D]
  rw [mul_div_assoc', mul_comm (U 0), mul_div_mul_right _ _ hρ]
  exact eulerEnergy1D_eq_of_pressure hγ1 U

/-- Enthalpy parameter identity $\phi = 2H - u^2 = \frac{2\gamma p}{(\gamma - 1)\rho}$ for an
ideal gas with $E = \frac{p}{\gamma - 1} + \frac{1}{2}\rho u^2$, $\rho \neq 0$, and
$\gamma - 1 \neq 0$. -/
theorem two_mul_enthalpy_sub_sq_eq {γ ρ u p E H : ℝ} (hρ : ρ ≠ 0) (hγ1 : γ - 1 ≠ 0)
    (hE : E = p / (γ - 1) + (1 / 2 : ℝ) * ρ * u ^ 2) (hH : H = (E + p) / ρ) :
    2 * H - u ^ 2 = 2 * γ * p / ((γ - 1) * ρ) := by
  rw [hH, hE]
  field_simp [hρ, hγ1]
  ring

theorem eulerSoundSpeed1D_sq {γ : ℝ} {U : Fin 3 → ℝ}
    (hpos : 0 ≤ γ * eulerPressure1D γ U / U 0) :
    eulerSoundSpeed1D γ U ^ 2 = γ * eulerPressure1D γ U / U 0 :=
  Real.sq_sqrt hpos

theorem eulerSoundSpeed1D_ne_zero {γ : ℝ} {U : Fin 3 → ℝ}
    (hpos : 0 < γ * eulerPressure1D γ U / U 0) :
    eulerSoundSpeed1D γ U ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr hpos)

/-- Degree-1 positive homogeneity $\mathbf{F}(t\mathbf{U}) = t\mathbf{F}(\mathbf{U})$ of the
1-D ideal-gas Euler flux for $t > 0$. -/
theorem eulerFlux1D_posHom (γ : ℝ) {t : ℝ} (ht : 0 < t) (U : Fin 3 → ℝ) :
    eulerFlux1D γ (t • U) = t • eulerFlux1D γ U := by
  have ht0 : t ≠ 0 := ht.ne'
  ext i
  fin_cases i
  · change eulerFlux1D γ (t • U) 0 = (t • eulerFlux1D γ U) 0
    simp only [eulerFlux1D_zero, Pi.smul_apply, smul_eq_mul]
  · change eulerFlux1D γ (t • U) 1 = (t • eulerFlux1D γ U) 1
    simp only [eulerFlux1D_one, eulerPressure1D, eulerVelocity1D, Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ ht0]
    ring
  · change eulerFlux1D γ (t • U) 2 = (t • eulerFlux1D γ U) 2
    simp only [eulerFlux1D_two, eulerPressure1D, eulerVelocity1D, Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ ht0]
    ring

end EulerState1D

section EulerJacobian1D

/-- 1-D Euler Jacobian matrix parameterized by $(\gamma, \rho, u, E, H)$:
$\begin{pmatrix} 0 & 1 & 0 \\ \frac{\gamma - 3}{2} u^2 & (3 - \gamma) u & \gamma - 1 \\
-\frac{\gamma u E}{\rho} + (\gamma - 1) u^3 & H - (\gamma - 1) u^2 & \gamma u \end{pmatrix}$. -/
noncomputable def eulerJacobian1DFromPrim (γ ρ u E H : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => (γ - 3) / 2 * u ^ 2
    | 1, 1 => (3 - γ) * u
    | 1, 2 => γ - 1
    | 2, 0 => -(γ * u * E / ρ) + (γ - 1) * u ^ 3
    | 2, 1 => H - (γ - 1) * u ^ 2
    | 2, 2 => γ * u

/-- Analytical 1-D Euler Jacobian matrix $A(\mathbf{U})$ evaluated at conservative state
$\mathbf{U} = (\rho, \rho u, E)^T$. -/
noncomputable def eulerJacobian1D (γ : ℝ) (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  eulerJacobian1DFromPrim γ (eulerDensity1D U) (eulerVelocity1D U) (U 2) (eulerEnthalpy1D γ U)

theorem eulerJacobian1D_eq_eulerJacobian1DFromPrim (γ : ℝ) (U : Fin 3 → ℝ) :
    eulerJacobian1D γ U =
      eulerJacobian1DFromPrim γ (eulerDensity1D U) (eulerVelocity1D U) (U 2)
        (eulerEnthalpy1D γ U) :=
  rfl

/-- Euler homogeneity identity $A(\mathbf{U}) \mathbf{U} = \mathbf{F}(\mathbf{U})$ for the
1-D ideal-gas Euler equations whenever $\rho = U_0 \neq 0$. -/
theorem eulerJacobian1D_mulVec_self (γ : ℝ) {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    (eulerJacobian1D γ U).mulVec U = eulerFlux1D γ U := by
  ext i
  fin_cases i
  · change (eulerJacobian1D γ U).mulVec U 0 = eulerFlux1D γ U 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, eulerJacobian1D,
      eulerJacobian1DFromPrim, eulerFlux1D_zero, Matrix.of_apply]
    ring
  · change (eulerJacobian1D γ U).mulVec U 1 = eulerFlux1D γ U 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, eulerJacobian1D,
      eulerJacobian1DFromPrim, eulerVelocity1D, eulerPressure1D, eulerFlux1D_one, Matrix.of_apply]
    field_simp [hρ]
    ring
  · change (eulerJacobian1D γ U).mulVec U 2 = eulerFlux1D γ U 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, eulerJacobian1D,
      eulerJacobian1DFromPrim, eulerDensity1D, eulerVelocity1D, eulerPressure1D, eulerEnthalpy1D,
      eulerFlux1D_two, Matrix.of_apply]
    field_simp [hρ]
    ring

/-- Exact Fréchet Jacobian theorem: for every conservative state $\mathbf{U}$ with
$\rho = U_0 \neq 0$, `jacobianMatrix (eulerFlux1D γ) U` equals `eulerJacobian1D γ U`. -/
theorem jacobianMatrix_eulerFlux1D (γ : ℝ) {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    jacobianMatrix (eulerFlux1D γ) U = eulerJacobian1D γ U := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hd0 : HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 0) p0 U := hasFDerivAt_apply 0 U
  have hd1 : HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 1) p1 U := hasFDerivAt_apply 1 U
  have hd2 : HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 2) p2 U := hasFDerivAt_apply 2 U
  have h1sq : HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 1 ^ 2) ((2 * U 1) • p1) U := by
    simpa [pow_one] using hd1.pow 2
  have hinv0 : HasFDerivAt (fun V : Fin 3 → ℝ ↦ (V 0)⁻¹) (-(U 0 ^ 2)⁻¹ • p0) U :=
    (hasDerivAt_inv hρ).comp_hasFDerivAt U hd0
  have hinv2 :
      HasFDerivAt (fun V : Fin 3 → ℝ ↦ (2 * V 0)⁻¹) (-((2 * U 0) ^ 2)⁻¹ • (2 : ℝ) • p0) U :=
    (hasDerivAt_inv (mul_ne_zero two_ne_zero hρ)).comp_hasFDerivAt U (hd0.const_mul 2)
  have hdiv0 := h1sq.mul hinv0
  have hdiv2 := h1sq.mul hinv2
  have hpress := (hd2.sub hdiv2).const_mul (γ - 1)
  have hvel := hd1.mul hinv0
  have hf1_rat := hdiv0.add hpress
  have hf2_rat := hvel.mul (hd2.add hpress)
  have hev : ∀ᶠ V in nhds U, V 0 ≠ 0 := hd0.continuousAt.eventually_ne hρ
  let dPress : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (γ - 1) • (p2 - (U 1 ^ 2 • -((2 * U 0) ^ 2)⁻¹ • (2 : ℝ) • p0 + (2 * U 0)⁻¹ • (2 * U 1) • p1))
  let f1' : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (U 1 ^ 2 • -(U 0 ^ 2)⁻¹ • p0 + (U 0)⁻¹ • (2 * U 1) • p1) + dPress
  let f2' : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (U 1 * (U 0)⁻¹) • (p2 + dPress) +
      (U 2 + (γ - 1) * (U 2 - U 1 ^ 2 * (2 * U 0)⁻¹)) •
        (U 1 • -(U 0 ^ 2)⁻¹ • p0 + (U 0)⁻¹ • p1)
  have hf1 : HasFDerivAt (fun V : Fin 3 → ℝ ↦ eulerFlux1D γ V 1) f1' U := by
    refine hf1_rat.congr_of_eventuallyEq (hev.mono fun V hV ↦ ?_)
    dsimp only [eulerFlux1D_one, eulerPressure1D, eulerVelocity1D,
      Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    field_simp [hV]
  have hf2 : HasFDerivAt (fun V : Fin 3 → ℝ ↦ eulerFlux1D γ V 2) f2' U := by
    refine hf2_rat.congr_of_eventuallyEq (hev.mono fun V hV ↦ ?_)
    dsimp only [eulerFlux1D_two, eulerPressure1D, eulerVelocity1D,
      Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    field_simp [hV]
  ext i j
  rw [jacobianMatrix_apply]
  fin_cases i
  · change fderiv ℝ (fun V : Fin 3 → ℝ ↦ V 1) U (Pi.single j 1) = eulerJacobian1D γ U 0 j
    rw [hd1.fderiv]
    fin_cases j <;>
      simp only [eulerJacobian1D, eulerJacobian1DFromPrim, Matrix.of_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply, p1] <;>
      norm_num
  · change fderiv ℝ (fun V : Fin 3 → ℝ ↦ eulerFlux1D γ V 1) U (Pi.single j 1) =
      eulerJacobian1D γ U 1 j
    rw [hf1.fderiv]
    fin_cases j <;>
      simp only [eulerJacobian1D, eulerJacobian1DFromPrim, eulerVelocity1D, Matrix.of_apply,
        add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
        smul_eq_mul, f1', dPress, p0, p1, p2] <;>
      norm_num <;>
      field_simp [hρ] <;>
      ring
  · change fderiv ℝ (fun V : Fin 3 → ℝ ↦ eulerFlux1D γ V 2) U (Pi.single j 1) =
      eulerJacobian1D γ U 2 j
    rw [hf2.fderiv]
    fin_cases j <;>
      simp only [eulerJacobian1D, eulerJacobian1DFromPrim, eulerDensity1D, eulerVelocity1D,
        eulerPressure1D, eulerEnthalpy1D, Matrix.of_apply, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, f2', dPress, p0, p1, p2] <;>
      norm_num <;>
      field_simp [hρ] <;>
      ring

end EulerJacobian1D

section EulerAveragesAndEigenvectors1D

/-- Interface-averaged density
$\hat{\rho} = \frac{\overline{\rho}_j + \overline{\rho}_{j+1}}{2}$. -/
noncomputable def eulerAvgRho1D (UL UR : Fin 3 → ℝ) : ℝ :=
  (eulerDensity1D UL + eulerDensity1D UR) / 2

/-- Interface-averaged velocity $\hat{u} = \frac{u_j + u_{j+1}}{2}$. -/
noncomputable def eulerAvgVel1D (UL UR : Fin 3 → ℝ) : ℝ :=
  (eulerVelocity1D UL + eulerVelocity1D UR) / 2

/-- Interface-averaged pressure $\hat{p} = \frac{p_j + p_{j+1}}{2}$. -/
noncomputable def eulerAvgPress1D (γ : ℝ) (UL UR : Fin 3 → ℝ) : ℝ :=
  (eulerPressure1D γ UL + eulerPressure1D γ UR) / 2

/-- Interface-averaged total energy
$\hat{E} = \frac{\hat{p}}{\gamma - 1} + \frac{1}{2}\hat{\rho}\hat{u}^2$. -/
noncomputable def eulerAvgEnergy1D (γ : ℝ) (UL UR : Fin 3 → ℝ) : ℝ :=
  eulerAvgPress1D γ UL UR / (γ - 1) +
    (1 / 2 : ℝ) * eulerAvgRho1D UL UR * (eulerAvgVel1D UL UR) ^ 2

/-- Interface-averaged total specific enthalpy
$\hat{H} = \frac{\hat{E} + \hat{p}}{\hat{\rho}}$. -/
noncomputable def eulerAvgEnthalpy1D (γ : ℝ) (UL UR : Fin 3 → ℝ) : ℝ :=
  (eulerAvgEnergy1D γ UL UR + eulerAvgPress1D γ UL UR) / eulerAvgRho1D UL UR

/-- Interface-averaged acoustic speed $\hat{c} = \sqrt{\gamma \hat{p} / \hat{\rho}}$. -/
noncomputable def eulerAvgSoundSpeed1D (γ : ℝ) (UL UR : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (γ * eulerAvgPress1D γ UL UR / eulerAvgRho1D UL UR)

/-- Interface-averaged 1-D Euler Jacobian matrix $\widehat{A}_{j+1/2}$. -/
noncomputable def eulerAvgJacobian1D (γ : ℝ) (UL UR : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  eulerJacobian1DFromPrim γ (eulerAvgRho1D UL UR) (eulerAvgVel1D UL UR)
    (eulerAvgEnergy1D γ UL UR) (eulerAvgEnthalpy1D γ UL UR)

theorem eulerAvgRho1D_def (UL UR : Fin 3 → ℝ) :
    eulerAvgRho1D UL UR = (eulerDensity1D UL + eulerDensity1D UR) / 2 := rfl

theorem eulerAvgVel1D_def (UL UR : Fin 3 → ℝ) :
    eulerAvgVel1D UL UR = (eulerVelocity1D UL + eulerVelocity1D UR) / 2 := rfl

theorem eulerAvgPress1D_def (γ : ℝ) (UL UR : Fin 3 → ℝ) :
    eulerAvgPress1D γ UL UR = (eulerPressure1D γ UL + eulerPressure1D γ UR) / 2 := rfl

theorem eulerAvgEnergy1D_def (γ : ℝ) (UL UR : Fin 3 → ℝ) :
    eulerAvgEnergy1D γ UL UR =
      eulerAvgPress1D γ UL UR / (γ - 1) +
        (1 / 2 : ℝ) * eulerAvgRho1D UL UR * (eulerAvgVel1D UL UR) ^ 2 := rfl

theorem eulerAvgEnthalpy1D_def (γ : ℝ) (UL UR : Fin 3 → ℝ) :
    eulerAvgEnthalpy1D γ UL UR =
      (eulerAvgEnergy1D γ UL UR + eulerAvgPress1D γ UL UR) / eulerAvgRho1D UL UR := rfl

theorem eulerAvgSoundSpeed1D_def (γ : ℝ) (UL UR : Fin 3 → ℝ) :
    eulerAvgSoundSpeed1D γ UL UR =
      Real.sqrt (γ * eulerAvgPress1D γ UL UR / eulerAvgRho1D UL UR) := rfl

theorem eulerAvgJacobian1D_def (γ : ℝ) (UL UR : Fin 3 → ℝ) :
    eulerAvgJacobian1D γ UL UR =
      eulerJacobian1DFromPrim γ (eulerAvgRho1D UL UR) (eulerAvgVel1D UL UR)
        (eulerAvgEnergy1D γ UL UR) (eulerAvgEnthalpy1D γ UL UR) := rfl

theorem eulerAvgSoundSpeed1D_sq {γ : ℝ} {UL UR : Fin 3 → ℝ}
    (hpos : 0 ≤ γ * eulerAvgPress1D γ UL UR / eulerAvgRho1D UL UR) :
    eulerAvgSoundSpeed1D γ UL UR ^ 2 = γ * eulerAvgPress1D γ UL UR / eulerAvgRho1D UL UR :=
  Real.sq_sqrt hpos

theorem eulerAvgSoundSpeed1D_ne_zero {γ : ℝ} {UL UR : Fin 3 → ℝ}
    (hpos : 0 < γ * eulerAvgPress1D γ UL UR / eulerAvgRho1D UL UR) :
    eulerAvgSoundSpeed1D γ UL UR ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr hpos)

/-- Right eigenvector matrix
$R_{j+1/2} = \begin{pmatrix} 1 & 1 & 1 \\ \hat{u} - \hat{c} & \hat{u} & \hat{u} + \hat{c} \\
\hat{H} - \hat{u}\hat{c} & \frac{\hat{u}^2}{2} & \hat{H} + \hat{u}\hat{c} \end{pmatrix}$
for the 1-D Euler equations. -/
noncomputable def eulerRightEig1D (u H c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 1
    | 1, 0 => u - c
    | 1, 1 => u
    | 1, 2 => u + c
    | 2, 0 => H - u * c
    | 2, 1 => u ^ 2 / 2
    | 2, 2 => H + u * c

/-- Explicit left eigenvector (inverse) matrix
$R^{-1}_{j+1/2} = \frac{1}{\hat{\phi}} \begin{pmatrix}
\frac{\hat{u}^2}{2} + \frac{\hat{u}\hat{\phi}}{2\hat{c}} &
-\hat{u} - \frac{\hat{\phi}}{2\hat{c}} & 1 \\
2\hat{\phi} - 2\hat{H} & 2\hat{u} & -2 \\
\frac{\hat{u}^2}{2} - \frac{\hat{u}\hat{\phi}}{2\hat{c}} &
-\hat{u} + \frac{\hat{\phi}}{2\hat{c}} & 1
\end{pmatrix}$
with $\hat{\phi} = 2\hat{H} - \hat{u}^2$. -/
noncomputable def eulerInverse1D (u H c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let phi := 2 * H - u ^ 2
  (1 / phi) • Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => u ^ 2 / 2 + u * phi / (2 * c)
    | 0, 1 => -u - phi / (2 * c)
    | 0, 2 => 1
    | 1, 0 => 2 * phi - 2 * H
    | 1, 1 => 2 * u
    | 1, 2 => -2
    | 2, 0 => u ^ 2 / 2 - u * phi / (2 * c)
    | 2, 1 => -u + phi / (2 * c)
    | 2, 2 => 1

/-- Left inverse identity $R^{-1} R = I_3$ for the 1-D Euler eigenvector matrices whenever
$\phi = 2H - u^2 \neq 0$ and $c \neq 0$. -/
theorem eulerInverse1D_mul_eulerRightEig1D {u H c : ℝ}
    (hphi : 2 * H - u ^ 2 ≠ 0) (hc : c ≠ 0) :
    eulerInverse1D u H c * eulerRightEig1D u H c = 1 := by
  have hphi' : H * 2 - u ^ 2 ≠ 0 := fun h ↦ hphi (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [eulerInverse1D, eulerRightEig1D, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.one_apply, smul_eq_mul] <;>
    norm_num <;>
    field_simp [hphi, hphi', hc] <;>
    ring

/-- Right inverse identity $R R^{-1} = I_3$ for the 1-D Euler eigenvector matrices whenever
$\phi = 2H - u^2 \neq 0$ and $c \neq 0$. -/
theorem eulerRightEig1D_mul_eulerInverse1D {u H c : ℝ}
    (hphi : 2 * H - u ^ 2 ≠ 0) (hc : c ≠ 0) :
    eulerRightEig1D u H c * eulerInverse1D u H c = 1 := by
  have hphi' : H * 2 - u ^ 2 ≠ 0 := fun h ↦ hphi (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [eulerInverse1D, eulerRightEig1D, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.one_apply, smul_eq_mul] <;>
    norm_num <;>
    field_simp [hphi, hphi', hc] <;>
    ring

/-- Right-eigenvector equation $\widehat{A} R = R\,\mathrm{diag}(\hat{u}-\hat{c}, \hat{u},
\hat{u}+\hat{c})$ for the 1-D Euler equations under the ideal-gas EOS. -/
theorem eulerJacobian1DFromPrim_mul_eulerRightEig1D {γ ρ u p E H c : ℝ}
    (hρ : ρ ≠ 0) (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0)
    (hE : E = p / (γ - 1) + (1 / 2 : ℝ) * ρ * u ^ 2)
    (hH : H = (E + p) / ρ) (hc2 : c ^ 2 = γ * p / ρ) :
    eulerJacobian1DFromPrim γ ρ u E H * eulerRightEig1D u H c =
      eulerRightEig1D u H c * Matrix.diagonal ![u - c, u, u + c] := by
  have hp : p = ρ * c ^ 2 / γ := by
    rw [hc2]; field_simp [hρ, hγ]
  have hE' : E = ρ * c ^ 2 / (γ * (γ - 1)) + (1 / 2 : ℝ) * ρ * u ^ 2 := by
    rw [hE, hp]; field_simp [hγ, hγ1]
  have hH' : H = c ^ 2 / (γ - 1) + (1 / 2 : ℝ) * u ^ 2 := by
    rw [hH, hE', hp]; field_simp [hρ, hγ, hγ1]; ring
  subst hE'
  subst hH'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [eulerJacobian1DFromPrim, eulerRightEig1D, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] <;>
    norm_num <;>
    field_simp [hρ, hγ, hγ1] <;>
    ring

/-- Exact spectral diagonalization $R^{-1} \widehat{A} R =
\mathrm{diag}(\hat{u}-\hat{c}, \hat{u}, \hat{u}+\hat{c})$ for the 1-D Euler equations. -/
theorem eulerInverse1D_mul_eulerJacobian1D_mul_eulerRightEig1D {γ ρ u p E H c : ℝ}
    (hρ : ρ ≠ 0) (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) (hc : c ≠ 0)
    (hE : E = p / (γ - 1) + (1 / 2 : ℝ) * ρ * u ^ 2)
    (hH : H = (E + p) / ρ) (hc2 : c ^ 2 = γ * p / ρ) :
    eulerInverse1D u H c * eulerJacobian1DFromPrim γ ρ u E H * eulerRightEig1D u H c =
      Matrix.diagonal ![u - c, u, u + c] := by
  have hphi : 2 * H - u ^ 2 ≠ 0 := by
    rw [two_mul_enthalpy_sub_sq_eq hρ hγ1 hE hH]
    have hp_ne : p ≠ 0 := by
      intro hp0
      rw [hp0, mul_zero, zero_div] at hc2
      exact hc (sq_eq_zero_iff.mp hc2)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hγ) hp_ne) (mul_ne_zero hγ1 hρ)
  calc
    eulerInverse1D u H c * eulerJacobian1DFromPrim γ ρ u E H * eulerRightEig1D u H c
        = eulerInverse1D u H c * (eulerJacobian1DFromPrim γ ρ u E H * eulerRightEig1D u H c) := by
          simp only [Matrix.mul_assoc]
    _ = eulerInverse1D u H c * (eulerRightEig1D u H c * Matrix.diagonal ![u - c, u, u + c]) := by
          rw [eulerJacobian1DFromPrim_mul_eulerRightEig1D hρ hγ hγ1 hE hH hc2]
    _ = (eulerInverse1D u H c * eulerRightEig1D u H c) * Matrix.diagonal ![u - c, u, u + c] := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal ![u - c, u, u + c] := by
          rw [eulerInverse1D_mul_eulerRightEig1D hphi hc, Matrix.one_mul]

/-- Exact spectral diagonalization of the unaveraged 1-D Euler Jacobian matrix
`eulerJacobian1D γ U` at any physical conservative state $\mathbf{U}$ with $\rho = U_0 \neq 0$,
$\gamma \neq 0$, $\gamma - 1 \neq 0$, and $\gamma p / \rho > 0$. -/
theorem eulerInverse1D_mul_eulerJacobian1D_mul_eulerRightEig1D_at_state {γ : ℝ}
    (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0)
    (hc2_pos : 0 < γ * eulerPressure1D γ U / U 0) :
    let u := eulerVelocity1D U
    let H := eulerEnthalpy1D γ U
    let c := eulerSoundSpeed1D γ U
    eulerInverse1D u H c * eulerJacobian1D γ U * eulerRightEig1D u H c =
      Matrix.diagonal ![u - c, u, u + c] := by
  dsimp only
  rw [eulerJacobian1D_eq_eulerJacobian1DFromPrim]
  exact eulerInverse1D_mul_eulerJacobian1D_mul_eulerRightEig1D hρ hγ hγ1
    (eulerSoundSpeed1D_ne_zero hc2_pos) (eulerEnergy1D_eq_of_pressure hγ1 U) rfl
    (eulerSoundSpeed1D_sq hc2_pos.le)

/-- Exact spectral diagonalization of the Fréchet Jacobian matrix
`jacobianMatrix (eulerFlux1D γ) U` at any physical conservative state $\mathbf{U}$ with
$\rho = U_0 \neq 0$, $\gamma \neq 0$, $\gamma - 1 \neq 0$, and $\gamma p / \rho > 0$. -/
theorem jacobianMatrix_eulerFlux1D_diag {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0)
    {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) (hc2_pos : 0 < γ * eulerPressure1D γ U / U 0) :
    let u := eulerVelocity1D U
    let H := eulerEnthalpy1D γ U
    let c := eulerSoundSpeed1D γ U
    eulerInverse1D u H c * jacobianMatrix (eulerFlux1D γ) U * eulerRightEig1D u H c =
      Matrix.diagonal ![u - c, u, u + c] := by
  dsimp only
  rw [jacobianMatrix_eulerFlux1D γ hρ]
  exact eulerInverse1D_mul_eulerJacobian1D_mul_eulerRightEig1D_at_state hγ hγ1 hρ hc2_pos

/-- Intended-domain non-vacuity witness on standard ideal gas ($\gamma = 7/5 = 1.4$, $\rho = 1$,
$u = 2$, $p = 1$, $c = \sqrt{7/5}$). -/
theorem euler1D_intended_domain_witness :
    let γ : ℝ := 7 / 5
    let ρ : ℝ := 1
    let u : ℝ := 2
    let p : ℝ := 1
    let E : ℝ := p / (γ - 1) + (1 / 2 : ℝ) * ρ * u ^ 2
    let H : ℝ := (E + p) / ρ
    let c : ℝ := Real.sqrt (γ * p / ρ)
    eulerInverse1D u H c * eulerJacobian1DFromPrim γ ρ u E H * eulerRightEig1D u H c =
      Matrix.diagonal ![u - c, u, u + c] := by
  dsimp only
  have hc2 : Real.sqrt ((7 / 5 : ℝ) * 1 / 1) ^ 2 = (7 / 5 : ℝ) * 1 / 1 :=
    Real.sq_sqrt (by norm_num)
  have hc : Real.sqrt ((7 / 5 : ℝ) * 1 / 1) ≠ 0 := by
    intro h0
    rw [h0] at hc2
    norm_num at hc2
  exact eulerInverse1D_mul_eulerJacobian1D_mul_eulerRightEig1D
    (by norm_num) (by norm_num) (by norm_num) hc rfl rfl hc2

/-- Counterexample showing that substituting an averaged energy $\hat{E} \neq E$ into the $(3,1)$
entry of the unaveraged 1-D Euler Jacobian violates equality with the Fréchet derivative matrix
`jacobianMatrix (eulerFlux1D γ) U` ($\gamma = 7/5$, $\mathbf{U} = (1, 1, 3)^T$, $\hat{E} = 4$). -/
theorem eulerJacobian1DFromPrim_hat_ne_jacobianMatrix :
    let γ : ℝ := 7 / 5
    let U : Fin 3 → ℝ := ![1, 1, 3]
    eulerJacobian1DFromPrim γ (eulerDensity1D U) (eulerVelocity1D U) 4 (eulerEnthalpy1D γ U) ≠
      jacobianMatrix (eulerFlux1D γ) U := by
  dsimp only
  intro hEq
  rw [jacobianMatrix_eulerFlux1D (7 / 5) (by simp)] at hEq
  have h20 := congr_fun (congr_fun hEq 2) 0
  simp only [eulerJacobian1D, eulerJacobian1DFromPrim, eulerDensity1D, eulerVelocity1D,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h20
  norm_num at h20

/-- Two-sided invertibility of the interface-averaged 1-D Euler eigenvector matrices
$R_{j+1/2}$ and $R^{-1}_{j+1/2}$ whenever $\gamma \ne 0$, $\gamma - 1 \ne 0$,
$\hat{\rho} \ne 0$, and $\gamma \hat{p} / \hat{\rho} > 0$. -/
theorem eulerAvgEig1D_inv {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) {UL UR : Fin 3 → ℝ}
    (hρ : eulerAvgRho1D UL UR ≠ 0)
    (hc2_pos : 0 < γ * eulerAvgPress1D γ UL UR / eulerAvgRho1D UL UR) :
    let uHat := eulerAvgVel1D UL UR
    let hHat := eulerAvgEnthalpy1D γ UL UR
    let cHat := eulerAvgSoundSpeed1D γ UL UR
    eulerRightEig1D uHat hHat cHat * eulerInverse1D uHat hHat cHat = 1 ∧
      eulerInverse1D uHat hHat cHat * eulerRightEig1D uHat hHat cHat = 1 := by
  dsimp only
  have hp_ne : eulerAvgPress1D γ UL UR ≠ 0 := by
    intro hp0
    rw [hp0, mul_zero, zero_div] at hc2_pos
    exact lt_irrefl 0 hc2_pos
  have hphi : 2 * eulerAvgEnthalpy1D γ UL UR - eulerAvgVel1D UL UR ^ 2 ≠ 0 := by
    rw [two_mul_enthalpy_sub_sq_eq hρ hγ1 (eulerAvgEnergy1D_def γ UL UR)
      (eulerAvgEnthalpy1D_def γ UL UR)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hγ) hp_ne) (mul_ne_zero hγ1 hρ)
  have hc : eulerAvgSoundSpeed1D γ UL UR ≠ 0 := eulerAvgSoundSpeed1D_ne_zero hc2_pos
  exact ⟨eulerRightEig1D_mul_eulerInverse1D hphi hc,
    eulerInverse1D_mul_eulerRightEig1D hphi hc⟩

/-- Exact spectral diagonalization of the interface-averaged 1-D Euler Jacobian matrix
`eulerAvgJacobian1D γ UL UR` by `eulerRightEig1D` and `eulerInverse1D`. -/
theorem eulerAvgJacobian1D_diag {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) {UL UR : Fin 3 → ℝ}
    (hρ : eulerAvgRho1D UL UR ≠ 0)
    (hc2_pos : 0 < γ * eulerAvgPress1D γ UL UR / eulerAvgRho1D UL UR) :
    let uHat := eulerAvgVel1D UL UR
    let hHat := eulerAvgEnthalpy1D γ UL UR
    let cHat := eulerAvgSoundSpeed1D γ UL UR
    eulerInverse1D uHat hHat cHat * eulerAvgJacobian1D γ UL UR * eulerRightEig1D uHat hHat cHat =
      Matrix.diagonal ![uHat - cHat, uHat, uHat + cHat] := by
  dsimp only
  rw [eulerAvgJacobian1D_def]
  exact eulerInverse1D_mul_eulerJacobian1D_mul_eulerRightEig1D hρ hγ hγ1
    (eulerAvgSoundSpeed1D_ne_zero hc2_pos) (eulerAvgEnergy1D_def γ UL UR)
    (eulerAvgEnthalpy1D_def γ UL UR) (eulerAvgSoundSpeed1D_sq hc2_pos.le)

/-- Intended-domain two-state non-vacuity witness for `eulerAvgJacobian1D_diag` on distinct
physical ideal-gas conservative states ($\gamma = 7/5$, $\mathbf{U}_L = (1, 2, 9/2)^T$,
$\mathbf{U}_R = (2, 2, 7/2)^T$). -/
theorem euler1D_avg_intended_domain_witness :
    let γ : ℝ := 7 / 5
    let UL : Fin 3 → ℝ := ![1, 2, 9 / 2]
    let UR : Fin 3 → ℝ := ![2, 2, 7 / 2]
    let uHat := eulerAvgVel1D UL UR
    let hHat := eulerAvgEnthalpy1D γ UL UR
    let cHat := eulerAvgSoundSpeed1D γ UL UR
    eulerInverse1D uHat hHat cHat * eulerAvgJacobian1D γ UL UR * eulerRightEig1D uHat hHat cHat =
      Matrix.diagonal ![uHat - cHat, uHat, uHat + cHat] := by
  dsimp only
  have hρ : eulerAvgRho1D ![1, 2, 9 / 2] ![2, 2, 7 / 2] ≠ 0 := by
    simp only [eulerAvgRho1D_def, eulerDensity1D, Matrix.cons_val_zero]
    norm_num
  have hc2_pos : 0 < (7 / 5 : ℝ) * eulerAvgPress1D (7 / 5) ![1, 2, 9 / 2] ![2, 2, 7 / 2] /
      eulerAvgRho1D ![1, 2, 9 / 2] ![2, 2, 7 / 2] := by
    simp only [eulerAvgPress1D_def, eulerAvgRho1D_def, eulerPressure1D, eulerDensity1D,
      eulerVelocity1D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  exact eulerAvgJacobian1D_diag (by norm_num) (by norm_num) hρ hc2_pos

/-- 1-D Euler LCD left-sided reconstructed state $\mathbf{U}^-_{j+1/2}$ at $x_{j+1/2}$ using
$R_{j+1/2}, R^{-1}_{j+1/2}$ evaluated at the interface averages $(\hat{u}, \hat{H}, \hat{c})$. -/
noncomputable def eulerLcdStateLeft1D (γ dx : ℝ) (Ubar : ℤ → (Fin 3 → ℝ)) (j : ℤ) :
    Fin 3 → ℝ :=
  let uHat := eulerAvgVel1D (Ubar j) (Ubar (j + 1))
  let hHat := eulerAvgEnthalpy1D γ (Ubar j) (Ubar (j + 1))
  let cHat := eulerAvgSoundSpeed1D γ (Ubar j) (Ubar (j + 1))
  lcdStateLeft1D dx (eulerRightEig1D uHat hHat cHat)
    (eulerInverse1D uHat hHat cHat) Ubar j

/-- 1-D Euler LCD right-sided reconstructed state $\mathbf{U}^+_{j+1/2}$ at $x_{j+1/2}$ using
$R_{j+1/2}, R^{-1}_{j+1/2}$ evaluated at the interface averages $(\hat{u}, \hat{H}, \hat{c})$. -/
noncomputable def eulerLcdStateRight1D (γ dx : ℝ) (Ubar : ℤ → (Fin 3 → ℝ)) (j : ℤ) :
    Fin 3 → ℝ :=
  let uHat := eulerAvgVel1D (Ubar j) (Ubar (j + 1))
  let hHat := eulerAvgEnthalpy1D γ (Ubar j) (Ubar (j + 1))
  let cHat := eulerAvgSoundSpeed1D γ (Ubar j) (Ubar (j + 1))
  lcdStateRight1D dx (eulerRightEig1D uHat hHat cHat)
    (eulerInverse1D uHat hHat cHat) Ubar j

/-- Constant-state preservation for 1-D Euler LCD left/right interface reconstructions. -/
theorem eulerLcdStateLeft1D_const {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) (dx : ℝ)
    {c : Fin 3 → ℝ} (hρ : eulerAvgRho1D c c ≠ 0)
    (hc2_pos : 0 < γ * eulerAvgPress1D γ c c / eulerAvgRho1D c c) (j : ℤ) :
    eulerLcdStateLeft1D γ dx (fun _ ↦ c) j = c :=
  lcdStateLeft1D_const (eulerAvgEig1D_inv hγ hγ1 hρ hc2_pos).1 c j

theorem eulerLcdStateRight1D_const {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) (dx : ℝ)
    {c : Fin 3 → ℝ} (hρ : eulerAvgRho1D c c ≠ 0)
    (hc2_pos : 0 < γ * eulerAvgPress1D γ c c / eulerAvgRho1D c c) (j : ℤ) :
    eulerLcdStateRight1D γ dx (fun _ ↦ c) j = c :=
  lcdStateRight1D_const (eulerAvgEig1D_inv hγ hγ1 hρ hc2_pos).1 c j

end EulerAveragesAndEigenvectors1D

end Papers.arxiv_2206_08803
