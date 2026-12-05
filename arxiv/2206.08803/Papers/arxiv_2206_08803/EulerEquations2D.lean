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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2206_08803.CentralUpwind2D
public import Papers.arxiv_2206_08803.EulerEquations1D
public import Papers.arxiv_2206_08803.EulerEquations2DY
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# LCD Matrices and Piecewise Linear Reconstruction for the 2-D Euler Equations

Formalization of Appendix B (lines `951`–`1037`) of Chertock, Chu, Herty,
Kurganov, and Lukáčová-Medviďová (`arXiv:2206.08803`), covering the 2-D compressible Euler
equations with ideal-gas EOS (Eqs. `(B.1)`–`(B.2)`), directional fluxes $\mathbf{F}(\mathbf{U})$
and $\mathbf{G}(\mathbf{U})$, analytical and interface-averaged Jacobians
$\widehat{A}_{j+1/2,k}$ and $\widehat{B}_{j,k+1/2}$, $x$-direction eigenvector matrices
$R_{j+1/2,k}, R^{-1}_{j+1/2,k}$, exact spectral diagonalizations in both directions, and 2-D
LCD piecewise linear reconstruction (re-exporting `Papers.arxiv_2206_08803.EulerEquations2DY`).

## Main declarations

- `Papers.arxiv_2206_08803.eulerDensity2D`, `Papers.arxiv_2206_08803.eulerVelX2D`,
  `Papers.arxiv_2206_08803.eulerVelY2D`, `Papers.arxiv_2206_08803.eulerPressure2D`,
  `Papers.arxiv_2206_08803.eulerSpecificInternalEnergy2D`,
  `Papers.arxiv_2206_08803.eulerEnergy2D_eq_internal_add_kinetic`,
  `Papers.arxiv_2206_08803.eulerEnthalpy2D`, `Papers.arxiv_2206_08803.eulerSoundSpeed2D`,
  `Papers.arxiv_2206_08803.eulerXFlux2D`, `Papers.arxiv_2206_08803.eulerYFlux2D`,
  `Papers.arxiv_2206_08803.two_mul_enthalpy_sub_sq_2d_eq`: 2-D ideal-gas primitive variables,
  equation of state, conservative directional fluxes $\mathbf{F}(\mathbf{U})$ and
  $\mathbf{G}(\mathbf{U})$, and the 2-D enthalpy parameter identity
  $\phi = 2H - u^2 - v^2 = \frac{2\gamma p}{(\gamma - 1)\rho}$.
- `Papers.arxiv_2206_08803.eulerXJacobian2DFromPrim`,
  `Papers.arxiv_2206_08803.eulerXJacobian2D`,
  `Papers.arxiv_2206_08803.eulerYJacobian2DFromPrim`,
  `Papers.arxiv_2206_08803.eulerYJacobian2D`,
  `Papers.arxiv_2206_08803.eulerXJacobian2D_mulVec_self`,
  `Papers.arxiv_2206_08803.eulerYJacobian2D_mulVec_self`,
  `Papers.arxiv_2206_08803.jacobianMatrix_eulerXFlux2D`,
  `Papers.arxiv_2206_08803.jacobianMatrix_eulerYFlux2D`: analytical 2-D Euler Jacobians
  $A(\mathbf{U})$ and $B(\mathbf{U})$, degree-1 Euler homogeneity identities
  $A(\mathbf{U})\mathbf{U} = \mathbf{F}(\mathbf{U})$ and
  $B(\mathbf{U})\mathbf{U} = \mathbf{G}(\mathbf{U})$, and exact equality with Fréchet derivative
  matrices whenever $\rho = U_0 \neq 0$.
- `Papers.arxiv_2206_08803.eulerXRightEig2D`, `Papers.arxiv_2206_08803.eulerXInverse2D`,
  `Papers.arxiv_2206_08803.eulerXInverse2D_mul_eulerXRightEig2D`,
  `Papers.arxiv_2206_08803.eulerXRightEig2D_mul_eulerXInverse2D`,
  `Papers.arxiv_2206_08803.eulerXJacobian2DFromPrim_mul_eulerXRightEig2D`,
  `Papers.arxiv_2206_08803.eulerXInverse2D_mul_eulerXJacobian2D_mul_eulerXRightEig2D`,
  `Papers.arxiv_2206_08803.eulerYInverse2D_mul_eulerYJacobian2D_mul_eulerYRightEig2D`,
  `Papers.arxiv_2206_08803.jacobianMatrix_eulerXFlux2D_diag`,
  `Papers.arxiv_2206_08803.jacobianMatrix_eulerYFlux2D_diag`: explicit 2-D $x$-direction
  eigenvector matrices, two-sided invertibility, and exact spectral diagonalizations of both the
  primitive and unaveraged Fréchet Jacobians in $x$ and $y$.
- `Papers.arxiv_2206_08803.eulerAvgRho2DX`, `Papers.arxiv_2206_08803.eulerAvgVelX2DX`,
  `Papers.arxiv_2206_08803.eulerAvgVelY2DX`, `Papers.arxiv_2206_08803.eulerAvgPress2DX`,
  `Papers.arxiv_2206_08803.eulerAvgEnergy2DX`, `Papers.arxiv_2206_08803.eulerAvgEnthalpy2DX`,
  `Papers.arxiv_2206_08803.eulerAvgSoundSpeed2DX`,
  `Papers.arxiv_2206_08803.eulerAvgXJacobian2D`, `Papers.arxiv_2206_08803.eulerAvgYJacobian2D`,
  `Papers.arxiv_2206_08803.eulerAvgXEig2D_inv`,
  `Papers.arxiv_2206_08803.eulerAvgXJacobian2D_diag`,
  `Papers.arxiv_2206_08803.eulerAvgYJacobian2D_diag`,
  `Papers.arxiv_2206_08803.eulerLcdStateEast2D`, `Papers.arxiv_2206_08803.eulerLcdStateWest2D`,
  `Papers.arxiv_2206_08803.eulerLcdStateEast2D_const`,
  `Papers.arxiv_2206_08803.eulerLcdStateWest2D_const`,
  `Papers.arxiv_2206_08803.eulerLcdStateEast2D_affine`,
  `Papers.arxiv_2206_08803.eulerLcdStateWest2D_affine`: interface-averaged states and Jacobians,
  spectral diagonalizations, and 2-D Euler LCD East/West reconstructions with constant-state
  preservation and second-order affine profile exactness.

## Source correspondence

- `Chertock-Chu-Herty-Kurganov-Lukacova.tex` (Appendix B,
  lines `951`–`1037`):
  - Eqs. `(B.1)`–`(B.2)` (lines `953`–`964`): `eulerDensity2D`, `eulerVelX2D`, `eulerVelY2D`,
    `eulerPressure2D`, `eulerSpecificInternalEnergy2D`, `eulerEnergy2D_eq_internal_add_kinetic`,
    `eulerEnthalpy2D`, `eulerSoundSpeed2D`, `eulerXFlux2D`, `eulerYFlux2D`,
    `two_mul_enthalpy_sub_sq_2d_eq`.
  - Analytical & averaged Jacobians (lines `968`–`984`): `eulerXJacobian2DFromPrim`,
    `eulerXJacobian2D`, `eulerYJacobian2DFromPrim`, `eulerYJacobian2D`,
    `eulerXJacobian2D_mulVec_self`, `eulerYJacobian2D_mulVec_self`,
    `jacobianMatrix_eulerXFlux2D`, `jacobianMatrix_eulerYFlux2D`, `eulerAvgXJacobian2D`,
    `eulerAvgYJacobian2D`.
  - Interface averages (lines `985`–`998`): `eulerAvgRho2DX`, `eulerAvgVelX2DX`,
    `eulerAvgVelY2DX`, `eulerAvgPress2DX`, `eulerAvgEnergy2DX`, `eulerAvgEnthalpy2DX`,
    `eulerAvgSoundSpeed2DX`.
  - Eigenvector matrices & spectral diagonalization (lines `1000`–`1012`): `eulerXRightEig2D`,
    `eulerXInverse2D`, `eulerXInverse2D_mul_eulerXRightEig2D`,
    `eulerXRightEig2D_mul_eulerXInverse2D`, `eulerXJacobian2DFromPrim_mul_eulerXRightEig2D`,
    `eulerXInverse2D_mul_eulerXJacobian2D_mul_eulerXRightEig2D`,
    `eulerYInverse2D_mul_eulerYJacobian2D_mul_eulerYRightEig2D`,
    `jacobianMatrix_eulerXFlux2D_diag`, `jacobianMatrix_eulerYFlux2D_diag`, `eulerAvgXEig2D_inv`,
    `eulerAvgXJacobian2D_diag`, `eulerAvgYJacobian2D_diag`.
  - 2-D LCD East/West interface reconstructions (lines `1014`–`1036`): `eulerLcdStateEast2D`,
    `eulerLcdStateWest2D`, `eulerLcdStateEast2D_const`, `eulerLcdStateWest2D_const`,
    `eulerLcdStateEast2D_affine`, `eulerLcdStateWest2D_affine`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08803

open NumericalAnalysis.FiniteVolume

section EulerState2D

/-- Fluid density $\rho = U_0$ of $\mathbf{U} = (\rho, \rho u, \rho v, E)^T$. -/
def eulerDensity2D (U : Fin 4 → ℝ) : ℝ := U 0

/-- $x$-velocity $u = (\rho u) / \rho = U_1 / U_0$. -/
noncomputable def eulerVelX2D (U : Fin 4 → ℝ) : ℝ := U 1 / U 0

/-- $y$-velocity $v = (\rho v) / \rho = U_2 / U_0$. -/
noncomputable def eulerVelY2D (U : Fin 4 → ℝ) : ℝ := U 2 / U 0

/-- Ideal-gas pressure $p = (\gamma - 1)\bigl(E - \frac{\rho}{2}(u^2 + v^2)\bigr)$. -/
noncomputable def eulerPressure2D (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  (γ - 1) * (U 3 - (1 / 2 : ℝ) * U 0 * ((eulerVelX2D U) ^ 2 + (eulerVelY2D U) ^ 2))

/-- Specific internal energy $e = \frac{p}{(\gamma - 1)\rho}$ of the 2-D ideal gas (Eq. `(B.2)`).
-/
noncomputable def eulerSpecificInternalEnergy2D (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  eulerPressure2D γ U / ((γ - 1) * U 0)

/-- Ideal-gas total energy identity $E = \rho e + \frac{\rho}{2}(u^2 + v^2)$ (Eq. `(B.2)`) for
$\rho = U_0 \neq 0$ and $\gamma - 1 \neq 0$. -/
theorem eulerEnergy2D_eq_internal_add_kinetic {γ : ℝ} (hγ1 : γ - 1 ≠ 0) {U : Fin 4 → ℝ}
    (hρ : U 0 ≠ 0) :
    U 3 = eulerDensity2D U * eulerSpecificInternalEnergy2D γ U +
      (1 / 2 : ℝ) * eulerDensity2D U * ((eulerVelX2D U) ^ 2 + (eulerVelY2D U) ^ 2) := by
  dsimp only [eulerDensity2D, eulerSpecificInternalEnergy2D, eulerPressure2D]
  field_simp [hρ, hγ1]; ring

/-- Total specific enthalpy $H = \frac{E + p}{\rho}$. -/
noncomputable def eulerEnthalpy2D (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  (U 3 + eulerPressure2D γ U) / U 0

/-- Acoustic sound speed $c = \sqrt{\gamma p / \rho}$. -/
noncomputable def eulerSoundSpeed2D (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (γ * eulerPressure2D γ U / U 0)

/-- $x$-direction physical flux $\mathbf{F}(\mathbf{U}) =
(\rho u,\, \rho u^2 + p,\, \rho u v,\, u(E + p))^T$. -/
noncomputable def eulerXFlux2D (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => U 1
  | 1 => U 0 * (eulerVelX2D U) ^ 2 + eulerPressure2D γ U
  | 2 => U 0 * eulerVelX2D U * eulerVelY2D U
  | 3 => eulerVelX2D U * (U 3 + eulerPressure2D γ U)

/-- $y$-direction physical flux $\mathbf{G}(\mathbf{U}) =
(\rho v,\, \rho u v,\, \rho v^2 + p,\, v(E + p))^T$. -/
noncomputable def eulerYFlux2D (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => U 2
  | 1 => U 0 * eulerVelX2D U * eulerVelY2D U
  | 2 => U 0 * (eulerVelY2D U) ^ 2 + eulerPressure2D γ U
  | 3 => eulerVelY2D U * (U 3 + eulerPressure2D γ U)

/-- 2-D enthalpy identity $\phi = 2H - u^2 - v^2 = \frac{2\gamma p}{(\gamma - 1)\rho}$ for an
ideal gas with $E = \frac{p}{\gamma - 1} + \frac{\rho}{2}(u^2 + v^2)$, $\rho \neq 0$, and
$\gamma - 1 \neq 0$. -/
theorem two_mul_enthalpy_sub_sq_2d_eq {γ ρ u v p E H : ℝ} (hρ : ρ ≠ 0) (hγ1 : γ - 1 ≠ 0)
    (hE : E = p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)) (hH : H = (E + p) / ρ) :
    2 * H - u ^ 2 - v ^ 2 = 2 * γ * p / ((γ - 1) * ρ) := by
  rw [hH, hE]; field_simp [hρ, hγ1]; ring

end EulerState2D

section EulerJacobians2D

/-- 2-D $x$-Jacobian matrix $A(\mathbf{U}) = \frac{\partial \mathbf{F}}{\partial \mathbf{U}}$
parameterized by $(\gamma, \rho, u, v, E, H)$. -/
noncomputable def eulerXJacobian2DFromPrim (γ ρ u v E H : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 0
    | 1, 0 => (γ - 3) / 2 * u ^ 2 + (γ - 1) / 2 * v ^ 2
    | 1, 1 => (3 - γ) * u | 1, 2 => (1 - γ) * v | 1, 3 => γ - 1
    | 2, 0 => -(u * v) | 2, 1 => v | 2, 2 => u | 2, 3 => 0
    | 3, 0 => -(γ * u * E / ρ) + (γ - 1) * u * (u ^ 2 + v ^ 2)
    | 3, 1 => H - (γ - 1) * u ^ 2 | 3, 2 => (1 - γ) * u * v | 3, 3 => γ * u

/-- Analytical 2-D $x$-Jacobian matrix $A(\mathbf{U})$ evaluated at $\mathbf{U}$. -/
noncomputable def eulerXJacobian2D (γ : ℝ) (U : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  eulerXJacobian2DFromPrim γ (eulerDensity2D U) (eulerVelX2D U) (eulerVelY2D U)
    (U 3) (eulerEnthalpy2D γ U)

/-- 2-D $y$-Jacobian matrix $B(\mathbf{U}) = \frac{\partial \mathbf{G}}{\partial \mathbf{U}}$
parameterized by $(\gamma, \rho, u, v, E, H)$. -/
noncomputable def eulerYJacobian2DFromPrim (γ ρ u v E H : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 0
    | 1, 0 => -(u * v) | 1, 1 => v | 1, 2 => u | 1, 3 => 0
    | 2, 0 => (γ - 3) / 2 * v ^ 2 + (γ - 1) / 2 * u ^ 2
    | 2, 1 => (1 - γ) * u | 2, 2 => (3 - γ) * v | 2, 3 => γ - 1
    | 3, 0 => -(γ * v * E / ρ) + (γ - 1) * v * (u ^ 2 + v ^ 2)
    | 3, 1 => (1 - γ) * u * v | 3, 2 => H - (γ - 1) * v ^ 2 | 3, 3 => γ * v

/-- Analytical 2-D $y$-Jacobian matrix $B(\mathbf{U})$ evaluated at $\mathbf{U}$. -/
noncomputable def eulerYJacobian2D (γ : ℝ) (U : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  eulerYJacobian2DFromPrim γ (eulerDensity2D U) (eulerVelX2D U) (eulerVelY2D U)
    (U 3) (eulerEnthalpy2D γ U)

private noncomputable abbrev eulerProj2D (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

private noncomputable def eulerVelDeriv2D (i : Fin 4) (U : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  U i • -(U 0 ^ 2)⁻¹ • eulerProj2D 0 + (U 0)⁻¹ • eulerProj2D i

private noncomputable def eulerPressDeriv2D (γ : ℝ) (U : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (γ - 1) • (eulerProj2D 3 -
    ((U 1 ^ 2 + U 2 ^ 2) • -((2 * U 0) ^ 2)⁻¹ • (2 : ℝ) • eulerProj2D 0 +
      (2 * U 0)⁻¹ • ((2 * U 1) • eulerProj2D 1 + (2 * U 2) • eulerProj2D 2)))

private theorem hasFDerivAt_eulerPressure2D (γ : ℝ) {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt (eulerPressure2D γ) (eulerPressDeriv2D γ U) U := by
  have hd0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) U
  have hd1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) U
  have hd2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) U
  have hd3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) U
  have h1sq : HasFDerivAt (fun V : Fin 4 → ℝ ↦ V 1 ^ 2) ((2 * U 1) • eulerProj2D 1) U := by
    simpa [pow_one] using hd1.pow 2
  have h2sq : HasFDerivAt (fun V : Fin 4 → ℝ ↦ V 2 ^ 2) ((2 * U 2) • eulerProj2D 2) U := by
    simpa [pow_one] using hd2.pow 2
  have hinv2 : HasFDerivAt (fun V : Fin 4 → ℝ ↦ (2 * V 0)⁻¹)
      (-((2 * U 0) ^ 2)⁻¹ • (2 : ℝ) • eulerProj2D 0) U :=
    (hasDerivAt_inv (mul_ne_zero two_ne_zero hρ)).comp_hasFDerivAt U (hd0.const_mul 2)
  have hev : ∀ᶠ V in nhds U, V 0 ≠ 0 := hd0.continuousAt.eventually_ne hρ
  refine ((hd3.sub ((h1sq.add h2sq).mul hinv2)).const_mul (γ - 1)).congr_of_eventuallyEq
    (hev.mono fun V hV ↦ ?_)
  dsimp only [eulerPressure2D, eulerVelX2D, eulerVelY2D, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp [hV]

private theorem hasFDerivAt_eulerVel2D (i : Fin 4) {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt (fun V : Fin 4 → ℝ ↦ V i / V 0) (eulerVelDeriv2D i U) U := by
  have hd0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) U
  have hdi := hasFDerivAt_apply (𝕜 := ℝ) i U
  have hinv0 : HasFDerivAt (fun V : Fin 4 → ℝ ↦ (V 0)⁻¹) (-(U 0 ^ 2)⁻¹ • eulerProj2D 0) U :=
    (hasDerivAt_inv hρ).comp_hasFDerivAt U hd0
  exact (hdi.mul hinv0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
    (div_eq_mul_inv _ _).symm)

/-- Exact Fréchet Jacobian theorem for `eulerXFlux2D`: for $\rho = U_0 \neq 0$,
`jacobianMatrix (eulerXFlux2D γ) U = eulerXJacobian2D γ U`. -/
theorem jacobianMatrix_eulerXFlux2D (γ : ℝ) {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) :
    jacobianMatrix (eulerXFlux2D γ) U = eulerXJacobian2D γ U := by
  have hd0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) U
  have hd1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) U
  have hd3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) U
  have hu := hasFDerivAt_eulerVel2D 1 hρ
  have hv := hasFDerivAt_eulerVel2D 2 hρ
  have hpress := hasFDerivAt_eulerPressure2D γ hρ
  have hev : ∀ᶠ V in nhds U, V 0 ≠ 0 := hd0.continuousAt.eventually_ne hρ
  let fx1' := (U 1 • eulerVelDeriv2D 1 U + (U 1 / U 0) • eulerProj2D 1) + eulerPressDeriv2D γ U
  let fx2' := U 1 • eulerVelDeriv2D 2 U + (U 2 / U 0) • eulerProj2D 1
  let fx3' := (U 1 / U 0) • (eulerProj2D 3 + eulerPressDeriv2D γ U) +
    (U 3 + eulerPressure2D γ U) • eulerVelDeriv2D 1 U
  have hf1 : HasFDerivAt (fun V : Fin 4 → ℝ ↦ eulerXFlux2D γ V 1) fx1' U := by
    refine ((hd1.mul hu).add hpress).congr_of_eventuallyEq (hev.mono fun V hV ↦ ?_)
    dsimp only [eulerXFlux2D, eulerVelX2D, Pi.add_apply, Pi.mul_apply]; field_simp [hV]
  have hf2 : HasFDerivAt (fun V : Fin 4 → ℝ ↦ eulerXFlux2D γ V 2) fx2' U := by
    refine (hd1.mul hv).congr_of_eventuallyEq (hev.mono fun V hV ↦ ?_)
    dsimp only [eulerXFlux2D, eulerVelX2D, eulerVelY2D, Pi.mul_apply]; field_simp [hV]
  have hf3 : HasFDerivAt (fun V : Fin 4 → ℝ ↦ eulerXFlux2D γ V 3) fx3' U := by
    refine (hu.mul (hd3.add hpress)).congr_of_eventuallyEq (hev.mono fun V _ ↦ ?_)
    dsimp only [eulerXFlux2D, eulerVelX2D, Pi.add_apply, Pi.mul_apply]
  ext i j
  rw [jacobianMatrix_apply]
  fin_cases i
  · change fderiv ℝ (fun V : Fin 4 → ℝ ↦ V 1) U (Pi.single j 1) = eulerXJacobian2D γ U 0 j
    rw [hd1.fderiv]
    fin_cases j <;>
      simp only [eulerXJacobian2D, eulerXJacobian2DFromPrim, Matrix.of_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply] <;>
      norm_num
  · change fderiv ℝ (fun V : Fin 4 → ℝ ↦ eulerXFlux2D γ V 1) U (Pi.single j 1) =
      eulerXJacobian2D γ U 1 j
    rw [hf1.fderiv]
    fin_cases j <;>
      simp only [eulerXJacobian2D, eulerXJacobian2DFromPrim, eulerVelX2D, eulerVelY2D,
        Matrix.of_apply, add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Pi.single_apply, smul_eq_mul, fx1', eulerVelDeriv2D, eulerPressDeriv2D] <;>
      norm_num <;> field_simp [hρ] <;> ring
  · change fderiv ℝ (fun V : Fin 4 → ℝ ↦ eulerXFlux2D γ V 2) U (Pi.single j 1) =
      eulerXJacobian2D γ U 2 j
    rw [hf2.fderiv]
    fin_cases j <;>
      simp only [eulerXJacobian2D, eulerXJacobian2DFromPrim, eulerVelX2D, eulerVelY2D,
        Matrix.of_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
        smul_eq_mul, fx2', eulerVelDeriv2D] <;>
      norm_num <;> field_simp [hρ]
  · change fderiv ℝ (fun V : Fin 4 → ℝ ↦ eulerXFlux2D γ V 3) U (Pi.single j 1) =
      eulerXJacobian2D γ U 3 j
    rw [hf3.fderiv]
    fin_cases j <;>
      simp only [eulerXJacobian2D, eulerXJacobian2DFromPrim, eulerDensity2D, eulerVelX2D,
        eulerVelY2D, eulerPressure2D, eulerEnthalpy2D, Matrix.of_apply, add_apply, sub_apply,
        smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, fx3',
        eulerVelDeriv2D, eulerPressDeriv2D] <;>
      norm_num <;> field_simp [hρ] <;> ring

/-- Exact Fréchet Jacobian theorem for `eulerYFlux2D`: for $\rho = U_0 \neq 0$,
`jacobianMatrix (eulerYFlux2D γ) U = eulerYJacobian2D γ U`. -/
theorem jacobianMatrix_eulerYFlux2D (γ : ℝ) {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) :
    jacobianMatrix (eulerYFlux2D γ) U = eulerYJacobian2D γ U := by
  have hd0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) U
  have hd1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) U
  have hd2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) U
  have hd3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) U
  have hv := hasFDerivAt_eulerVel2D 2 hρ
  have hpress := hasFDerivAt_eulerPressure2D γ hρ
  have hev : ∀ᶠ V in nhds U, V 0 ≠ 0 := hd0.continuousAt.eventually_ne hρ
  let fy1' := U 1 • eulerVelDeriv2D 2 U + (U 2 / U 0) • eulerProj2D 1
  let fy2' := (U 2 • eulerVelDeriv2D 2 U + (U 2 / U 0) • eulerProj2D 2) + eulerPressDeriv2D γ U
  let fy3' := (U 2 / U 0) • (eulerProj2D 3 + eulerPressDeriv2D γ U) +
    (U 3 + eulerPressure2D γ U) • eulerVelDeriv2D 2 U
  have hf1 : HasFDerivAt (fun V : Fin 4 → ℝ ↦ eulerYFlux2D γ V 1) fy1' U := by
    refine (hd1.mul hv).congr_of_eventuallyEq (hev.mono fun V hV ↦ ?_)
    dsimp only [eulerYFlux2D, eulerVelX2D, eulerVelY2D, Pi.mul_apply]; field_simp [hV]
  have hf2 : HasFDerivAt (fun V : Fin 4 → ℝ ↦ eulerYFlux2D γ V 2) fy2' U := by
    refine ((hd2.mul hv).add hpress).congr_of_eventuallyEq (hev.mono fun V hV ↦ ?_)
    dsimp only [eulerYFlux2D, eulerVelY2D, Pi.add_apply, Pi.mul_apply]; field_simp [hV]
  have hf3 : HasFDerivAt (fun V : Fin 4 → ℝ ↦ eulerYFlux2D γ V 3) fy3' U := by
    refine (hv.mul (hd3.add hpress)).congr_of_eventuallyEq (hev.mono fun V _ ↦ ?_)
    dsimp only [eulerYFlux2D, eulerVelY2D, Pi.add_apply, Pi.mul_apply]
  ext i j
  rw [jacobianMatrix_apply]
  fin_cases i
  · change fderiv ℝ (fun V : Fin 4 → ℝ ↦ V 2) U (Pi.single j 1) = eulerYJacobian2D γ U 0 j
    rw [hd2.fderiv]
    fin_cases j <;>
      simp only [eulerYJacobian2D, eulerYJacobian2DFromPrim, Matrix.of_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply] <;>
      norm_num
  · change fderiv ℝ (fun V : Fin 4 → ℝ ↦ eulerYFlux2D γ V 1) U (Pi.single j 1) =
      eulerYJacobian2D γ U 1 j
    rw [hf1.fderiv]
    fin_cases j <;>
      simp only [eulerYJacobian2D, eulerYJacobian2DFromPrim, eulerVelX2D, eulerVelY2D,
        Matrix.of_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
        smul_eq_mul, fy1', eulerVelDeriv2D] <;>
      norm_num <;> field_simp [hρ]
  · change fderiv ℝ (fun V : Fin 4 → ℝ ↦ eulerYFlux2D γ V 2) U (Pi.single j 1) =
      eulerYJacobian2D γ U 2 j
    rw [hf2.fderiv]
    fin_cases j <;>
      simp only [eulerYJacobian2D, eulerYJacobian2DFromPrim, eulerVelX2D, eulerVelY2D,
        Matrix.of_apply, add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Pi.single_apply, smul_eq_mul, fy2', eulerVelDeriv2D, eulerPressDeriv2D] <;>
      norm_num <;> field_simp [hρ] <;> ring
  · change fderiv ℝ (fun V : Fin 4 → ℝ ↦ eulerYFlux2D γ V 3) U (Pi.single j 1) =
      eulerYJacobian2D γ U 3 j
    rw [hf3.fderiv]
    fin_cases j <;>
      simp only [eulerYJacobian2D, eulerYJacobian2DFromPrim, eulerDensity2D, eulerVelX2D,
        eulerVelY2D, eulerPressure2D, eulerEnthalpy2D, Matrix.of_apply, add_apply, sub_apply,
        smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, fy3',
        eulerVelDeriv2D, eulerPressDeriv2D] <;>
      norm_num <;> field_simp [hρ] <;> ring

/-- Degree-1 Euler homogeneity identity $A(\mathbf{U})\mathbf{U} = \mathbf{F}(\mathbf{U})$ for
the 2-D ideal-gas Euler $x$-flux whenever $\rho = U_0 \neq 0$. -/
theorem eulerXJacobian2D_mulVec_self (γ : ℝ) {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) :
    (eulerXJacobian2D γ U).mulVec U = eulerXFlux2D γ U := by
  ext i
  fin_cases i
  · change (eulerXJacobian2D γ U).mulVec U 0 = eulerXFlux2D γ U 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, eulerXJacobian2D,
      eulerXJacobian2DFromPrim, eulerXFlux2D, Matrix.of_apply]
    ring
  · change (eulerXJacobian2D γ U).mulVec U 1 = eulerXFlux2D γ U 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, eulerXJacobian2D,
      eulerXJacobian2DFromPrim, eulerVelX2D, eulerVelY2D, eulerPressure2D, eulerXFlux2D,
      Matrix.of_apply]
    field_simp [hρ]
    ring
  · change (eulerXJacobian2D γ U).mulVec U 2 = eulerXFlux2D γ U 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, eulerXJacobian2D,
      eulerXJacobian2DFromPrim, eulerVelX2D, eulerVelY2D, eulerXFlux2D, Matrix.of_apply]
    field_simp [hρ]
    ring
  · change (eulerXJacobian2D γ U).mulVec U 3 = eulerXFlux2D γ U 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, eulerXJacobian2D,
      eulerXJacobian2DFromPrim, eulerDensity2D, eulerVelX2D, eulerVelY2D, eulerPressure2D,
      eulerEnthalpy2D, eulerXFlux2D, Matrix.of_apply]
    field_simp [hρ]
    ring

/-- Degree-1 Euler homogeneity identity $B(\mathbf{U})\mathbf{U} = \mathbf{G}(\mathbf{U})$ for
the 2-D ideal-gas Euler $y$-flux whenever $\rho = U_0 \neq 0$. -/
theorem eulerYJacobian2D_mulVec_self (γ : ℝ) {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) :
    (eulerYJacobian2D γ U).mulVec U = eulerYFlux2D γ U := by
  ext i
  fin_cases i
  · change (eulerYJacobian2D γ U).mulVec U 0 = eulerYFlux2D γ U 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, eulerYJacobian2D,
      eulerYJacobian2DFromPrim, eulerYFlux2D, Matrix.of_apply]
    ring
  · change (eulerYJacobian2D γ U).mulVec U 1 = eulerYFlux2D γ U 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, eulerYJacobian2D,
      eulerYJacobian2DFromPrim, eulerVelX2D, eulerVelY2D, eulerYFlux2D, Matrix.of_apply]
    field_simp [hρ]
    ring
  · change (eulerYJacobian2D γ U).mulVec U 2 = eulerYFlux2D γ U 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, eulerYJacobian2D,
      eulerYJacobian2DFromPrim, eulerVelX2D, eulerVelY2D, eulerPressure2D, eulerYFlux2D,
      Matrix.of_apply]
    field_simp [hρ]
    ring
  · change (eulerYJacobian2D γ U).mulVec U 3 = eulerYFlux2D γ U 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, eulerYJacobian2D,
      eulerYJacobian2DFromPrim, eulerDensity2D, eulerVelX2D, eulerVelY2D, eulerPressure2D,
      eulerEnthalpy2D, eulerYFlux2D, Matrix.of_apply]
    field_simp [hρ]
    ring

end EulerJacobians2D

section EulerEigenvectors2D

/-- Right eigenvector matrix $R_{j+1/2,k}$ for the 2-D Euler $x$-Jacobian $\widehat{A}_{j+1/2,k}$.
-/
noncomputable def eulerXRightEig2D (u v H c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 1
    | 1, 0 => u - c | 1, 1 => u | 1, 2 => 0 | 1, 3 => u + c
    | 2, 0 => v | 2, 1 => v | 2, 2 => 1 | 2, 3 => v
    | 3, 0 => H - u * c | 3, 1 => (u ^ 2 + v ^ 2) / 2 | 3, 2 => v | 3, 3 => H + u * c

/-- Explicit left eigenvector (inverse) matrix $R^{-1}_{j+1/2,k}$ for the 2-D Euler $x$-Jacobian
with $\hat{\phi} = 2\hat{H} - \hat{u}^2 - \hat{v}^2$. -/
noncomputable def eulerXInverse2D (u v H c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let phi := 2 * H - u ^ 2 - v ^ 2
  (1 / phi) • Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => (u ^ 2 + v ^ 2) / 2 + u * phi / (2 * c)
    | 0, 1 => -u - phi / (2 * c) | 0, 2 => -v | 0, 3 => 1
    | 1, 0 => 2 * phi - 2 * H | 1, 1 => 2 * u | 1, 2 => 2 * v | 1, 3 => -2
    | 2, 0 => -(v * phi) | 2, 1 => 0 | 2, 2 => phi | 2, 3 => 0
    | 3, 0 => (u ^ 2 + v ^ 2) / 2 - u * phi / (2 * c)
    | 3, 1 => -u + phi / (2 * c) | 3, 2 => -v | 3, 3 => 1

/-- Left inverse identity $R_{j+1/2,k}^{-1} R_{j+1/2,k} = I_4$ for the 2-D Euler $x$-eigenvector
matrices whenever $\phi = 2H - u^2 - v^2 \neq 0$ and $c \neq 0$. -/
theorem eulerXInverse2D_mul_eulerXRightEig2D {u v H c : ℝ}
    (hphi : 2 * H - u ^ 2 - v ^ 2 ≠ 0) (hc : c ≠ 0) :
    eulerXInverse2D u v H c * eulerXRightEig2D u v H c = 1 := by
  have hphi' : H * 2 - u ^ 2 - v ^ 2 ≠ 0 := fun h ↦ hphi (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [eulerXInverse2D, eulerXRightEig2D, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply, smul_eq_mul] <;>
    norm_num <;> field_simp [hphi, hphi', hc] <;> ring

/-- Right inverse identity $R_{j+1/2,k} R_{j+1/2,k}^{-1} = I_4$ for the 2-D Euler $x$-eigenvector
matrices whenever $\phi = 2H - u^2 - v^2 \neq 0$ and $c \neq 0$. -/
theorem eulerXRightEig2D_mul_eulerXInverse2D {u v H c : ℝ}
    (hphi : 2 * H - u ^ 2 - v ^ 2 ≠ 0) (hc : c ≠ 0) :
    eulerXRightEig2D u v H c * eulerXInverse2D u v H c = 1 := by
  have hphi' : H * 2 - u ^ 2 - v ^ 2 ≠ 0 := fun h ↦ hphi (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [eulerXInverse2D, eulerXRightEig2D, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply, smul_eq_mul] <;>
    norm_num <;> field_simp [hphi, hphi', hc] <;> ring

private theorem two_mul_enthalpy_sub_sq_2d_ne_zero {γ ρ u v p E H c : ℝ}
    (hρ : ρ ≠ 0) (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) (hc : c ≠ 0)
    (hE : E = p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2))
    (hH : H = (E + p) / ρ) (hc2 : c ^ 2 = γ * p / ρ) :
    2 * H - u ^ 2 - v ^ 2 ≠ 0 := by
  rw [two_mul_enthalpy_sub_sq_2d_eq hρ hγ1 hE hH]
  have hp_ne : p ≠ 0 := by
    intro hp0; rw [hp0, mul_zero, zero_div] at hc2; exact hc (sq_eq_zero_iff.mp hc2)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hγ) hp_ne) (mul_ne_zero hγ1 hρ)

/-- Right-eigenvector equation $\widehat{A}_{j+1/2,k} R_{j+1/2,k} =
R_{j+1/2,k}\,\mathrm{diag}(\hat{u}-\hat{c}, \hat{u}, \hat{u}, \hat{u}+\hat{c})$ for the 2-D
Euler equations. -/
theorem eulerXJacobian2DFromPrim_mul_eulerXRightEig2D {γ ρ u v p E H c : ℝ}
    (hρ : ρ ≠ 0) (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0)
    (hE : E = p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2))
    (hH : H = (E + p) / ρ) (hc2 : c ^ 2 = γ * p / ρ) :
    eulerXJacobian2DFromPrim γ ρ u v E H * eulerXRightEig2D u v H c =
      eulerXRightEig2D u v H c * Matrix.diagonal ![u - c, u, u, u + c] := by
  have hp : p = ρ * c ^ 2 / γ := by rw [hc2]; field_simp [hρ, hγ]
  have hE' : E = ρ * c ^ 2 / (γ * (γ - 1)) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2) := by
    rw [hE, hp]; field_simp [hγ, hγ1]
  have hH' : H = c ^ 2 / (γ - 1) + (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) := by
    rw [hH, hE', hp]; field_simp [hρ, hγ, hγ1]; ring
  subst hE' hH'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [eulerXJacobian2DFromPrim, eulerXRightEig2D, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] <;>
    norm_num <;> field_simp [hρ, hγ, hγ1] <;> ring

/-- Exact spectral diagonalization $R_{j+1/2,k}^{-1} \widehat{A}_{j+1/2,k} R_{j+1/2,k} =
\mathrm{diag}(\hat{u}-\hat{c}, \hat{u}, \hat{u}, \hat{u}+\hat{c})$. -/
theorem eulerXInverse2D_mul_eulerXJacobian2D_mul_eulerXRightEig2D {γ ρ u v p E H c : ℝ}
    (hρ : ρ ≠ 0) (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) (hc : c ≠ 0)
    (hE : E = p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2))
    (hH : H = (E + p) / ρ) (hc2 : c ^ 2 = γ * p / ρ) :
    eulerXInverse2D u v H c * eulerXJacobian2DFromPrim γ ρ u v E H * eulerXRightEig2D u v H c =
      Matrix.diagonal ![u - c, u, u, u + c] := by
  have hphi := two_mul_enthalpy_sub_sq_2d_ne_zero hρ hγ hγ1 hc hE hH hc2
  rw [Matrix.mul_assoc, eulerXJacobian2DFromPrim_mul_eulerXRightEig2D hρ hγ hγ1 hE hH hc2,
    ← Matrix.mul_assoc, eulerXInverse2D_mul_eulerXRightEig2D hphi hc, Matrix.one_mul]

/-- Exact spectral diagonalization $R_{j,k+1/2}^{-1} \widehat{B}_{j,k+1/2} R_{j,k+1/2} =
\mathrm{diag}(\hat{v}-\hat{c}, \hat{v}, \hat{v}, \hat{v}+\hat{c})$. -/
theorem eulerYInverse2D_mul_eulerYJacobian2D_mul_eulerYRightEig2D {γ ρ u v p E H c : ℝ}
    (hρ : ρ ≠ 0) (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) (hc : c ≠ 0)
    (hE : E = p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2))
    (hH : H = (E + p) / ρ) (hc2 : c ^ 2 = γ * p / ρ) :
    eulerYInverse2D u v H c * eulerYJacobian2DFromPrim γ ρ u v E H * eulerYRightEig2D u v H c =
      Matrix.diagonal ![v - c, v, v, v + c] := by
  have hp : p = ρ * c ^ 2 / γ := by rw [hc2]; field_simp [hρ, hγ]
  have hE' : E = ρ * c ^ 2 / (γ * (γ - 1)) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2) := by
    rw [hE, hp]; field_simp [hγ, hγ1]
  have hH' : H = c ^ 2 / (γ - 1) + (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) := by
    rw [hH, hE', hp]; field_simp [hρ, hγ, hγ1]; ring
  have hphi := two_mul_enthalpy_sub_sq_2d_ne_zero hρ hγ hγ1 hc hE hH hc2
  have hAR : eulerYJacobian2DFromPrim γ ρ u v E H * eulerYRightEig2D u v H c =
      eulerYRightEig2D u v H c * Matrix.diagonal ![v - c, v, v, v + c] := by
    subst hE' hH'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [eulerYJacobian2DFromPrim, eulerYRightEig2D_apply, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
      norm_num <;> field_simp [hρ, hγ, hγ1] <;> ring
  rw [Matrix.mul_assoc, hAR, ← Matrix.mul_assoc,
    eulerYInverse2D_mul_eulerYRightEig2D hphi hc, Matrix.one_mul]

/-- Exact spectral diagonalization of the unaveraged 2-D Euler $x$-direction Fréchet Jacobian
`jacobianMatrix (eulerXFlux2D γ) U` at any physical state $\mathbf{U}$ with $\rho = U_0 \neq 0$,
$\gamma \neq 0$, $\gamma - 1 \neq 0$, and $\gamma p / \rho > 0$. -/
theorem jacobianMatrix_eulerXFlux2D_diag {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0)
    {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) (hc2_pos : 0 < γ * eulerPressure2D γ U / U 0) :
    let u := eulerVelX2D U
    let v := eulerVelY2D U
    let H := eulerEnthalpy2D γ U
    let c := eulerSoundSpeed2D γ U
    eulerXInverse2D u v H c * jacobianMatrix (eulerXFlux2D γ) U * eulerXRightEig2D u v H c =
      Matrix.diagonal ![u - c, u, u, u + c] := by
  dsimp only
  rw [jacobianMatrix_eulerXFlux2D γ hρ]
  have hE : U 3 = eulerPressure2D γ U / (γ - 1) +
      (1 / 2 : ℝ) * U 0 * ((eulerVelX2D U) ^ 2 + (eulerVelY2D U) ^ 2) := by
    dsimp only [eulerPressure2D]
    field_simp [hγ1]
    ring
  exact eulerXInverse2D_mul_eulerXJacobian2D_mul_eulerXRightEig2D hρ hγ hγ1
    (ne_of_gt (Real.sqrt_pos.mpr hc2_pos)) hE rfl (Real.sq_sqrt hc2_pos.le)

/-- Exact spectral diagonalization of the unaveraged 2-D Euler $y$-direction Fréchet Jacobian
`jacobianMatrix (eulerYFlux2D γ) U` at any physical state $\mathbf{U}$ with $\rho = U_0 \neq 0$,
$\gamma \neq 0$, $\gamma - 1 \neq 0$, and $\gamma p / \rho > 0$. -/
theorem jacobianMatrix_eulerYFlux2D_diag {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0)
    {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) (hc2_pos : 0 < γ * eulerPressure2D γ U / U 0) :
    let u := eulerVelX2D U
    let v := eulerVelY2D U
    let H := eulerEnthalpy2D γ U
    let c := eulerSoundSpeed2D γ U
    eulerYInverse2D u v H c * jacobianMatrix (eulerYFlux2D γ) U * eulerYRightEig2D u v H c =
      Matrix.diagonal ![v - c, v, v, v + c] := by
  dsimp only
  rw [jacobianMatrix_eulerYFlux2D γ hρ]
  have hE : U 3 = eulerPressure2D γ U / (γ - 1) +
      (1 / 2 : ℝ) * U 0 * ((eulerVelX2D U) ^ 2 + (eulerVelY2D U) ^ 2) := by
    dsimp only [eulerPressure2D]
    field_simp [hγ1]
    ring
  exact eulerYInverse2D_mul_eulerYJacobian2D_mul_eulerYRightEig2D hρ hγ hγ1
    (ne_of_gt (Real.sqrt_pos.mpr hc2_pos)) hE rfl (Real.sq_sqrt hc2_pos.le)

/-- Interface-averaged density $\hat{\rho} = (\rho_{j,k} + \rho_{j+1,k})/2$. -/
noncomputable def eulerAvgRho2DX (UL UR : Fin 4 → ℝ) : ℝ :=
    (eulerDensity2D UL + eulerDensity2D UR) / 2

/-- Interface-averaged $x$-velocity $\hat{u} = \frac{u_{j,k} + u_{j+1,k}}{2}$. -/
noncomputable def eulerAvgVelX2DX (UL UR : Fin 4 → ℝ) : ℝ := (eulerVelX2D UL + eulerVelX2D UR) / 2

/-- Interface-averaged $y$-velocity $\hat{v} = \frac{v_{j,k} + v_{j+1,k}}{2}$. -/
noncomputable def eulerAvgVelY2DX (UL UR : Fin 4 → ℝ) : ℝ := (eulerVelY2D UL + eulerVelY2D UR) / 2

/-- Interface-averaged pressure $\hat{p} = \frac{p_{j,k} + p_{j+1,k}}{2}$. -/
noncomputable def eulerAvgPress2DX (γ : ℝ) (UL UR : Fin 4 → ℝ) : ℝ :=
  (eulerPressure2D γ UL + eulerPressure2D γ UR) / 2

/-- Interface energy $\hat{E} = \hat{p}/(\gamma - 1) + \hat{\rho}(\hat{u}^2 + \hat{v}^2)/2$. -/
noncomputable def eulerAvgEnergy2DX (γ : ℝ) (UL UR : Fin 4 → ℝ) : ℝ :=
  eulerAvgPress2DX γ UL UR / (γ - 1) +
    (1 / 2 : ℝ) * eulerAvgRho2DX UL UR * ((eulerAvgVelX2DX UL UR) ^ 2 + (eulerAvgVelY2DX UL UR) ^ 2)

/-- Interface-averaged total specific enthalpy $\hat{H} = \frac{\hat{E} + \hat{p}}{\hat{\rho}}$. -/
noncomputable def eulerAvgEnthalpy2DX (γ : ℝ) (UL UR : Fin 4 → ℝ) : ℝ :=
  (eulerAvgEnergy2DX γ UL UR + eulerAvgPress2DX γ UL UR) / eulerAvgRho2DX UL UR

/-- Interface-averaged acoustic speed $\hat{c} = \sqrt{\gamma \hat{p} / \hat{\rho}}$. -/
noncomputable def eulerAvgSoundSpeed2DX (γ : ℝ) (UL UR : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (γ * eulerAvgPress2DX γ UL UR / eulerAvgRho2DX UL UR)

/-- Interface-averaged 2-D Euler $x$-Jacobian matrix $\widehat{A}_{j+1/2,k}$. -/
noncomputable def eulerAvgXJacobian2D (γ : ℝ) (UL UR : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  eulerXJacobian2DFromPrim γ (eulerAvgRho2DX UL UR) (eulerAvgVelX2DX UL UR) (eulerAvgVelY2DX UL UR)
    (eulerAvgEnergy2DX γ UL UR) (eulerAvgEnthalpy2DX γ UL UR)

theorem eulerAvgEnergy2DX_def (γ : ℝ) (UL UR : Fin 4 → ℝ) :
    eulerAvgEnergy2DX γ UL UR = eulerAvgPress2DX γ UL UR / (γ - 1) +
      (1 / 2 : ℝ) * eulerAvgRho2DX UL UR *
        ((eulerAvgVelX2DX UL UR) ^ 2 + (eulerAvgVelY2DX UL UR) ^ 2) := rfl

theorem eulerAvgEnthalpy2DX_def (γ : ℝ) (UL UR : Fin 4 → ℝ) :
    eulerAvgEnthalpy2DX γ UL UR =
      (eulerAvgEnergy2DX γ UL UR + eulerAvgPress2DX γ UL UR) / eulerAvgRho2DX UL UR := rfl

theorem eulerAvgXJacobian2D_def (γ : ℝ) (UL UR : Fin 4 → ℝ) :
    eulerAvgXJacobian2D γ UL UR = eulerXJacobian2DFromPrim γ (eulerAvgRho2DX UL UR)
      (eulerAvgVelX2DX UL UR) (eulerAvgVelY2DX UL UR)
      (eulerAvgEnergy2DX γ UL UR) (eulerAvgEnthalpy2DX γ UL UR) := rfl

theorem eulerAvgSoundSpeed2DX_sq {γ : ℝ} {UL UR : Fin 4 → ℝ}
    (hpos : 0 ≤ γ * eulerAvgPress2DX γ UL UR / eulerAvgRho2DX UL UR) :
    eulerAvgSoundSpeed2DX γ UL UR ^ 2 = γ * eulerAvgPress2DX γ UL UR / eulerAvgRho2DX UL UR :=
  Real.sq_sqrt hpos

theorem eulerAvgSoundSpeed2DX_ne_zero {γ : ℝ} {UL UR : Fin 4 → ℝ}
    (hpos : 0 < γ * eulerAvgPress2DX γ UL UR / eulerAvgRho2DX UL UR) :
    eulerAvgSoundSpeed2DX γ UL UR ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)

/-- Interface-averaged 2-D Euler $y$-Jacobian matrix $\widehat{B}_{j,k+1/2}$. -/
noncomputable def eulerAvgYJacobian2D (γ : ℝ) (UB UT : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  eulerYJacobian2DFromPrim γ (eulerAvgRho2DY UB UT) (eulerAvgVelX2DY UB UT) (eulerAvgVelY2DY UB UT)
    (eulerAvgEnergy2DY γ UB UT) (eulerAvgEnthalpy2DY γ UB UT)

theorem eulerAvgYJacobian2D_def (γ : ℝ) (UB UT : Fin 4 → ℝ) :
    eulerAvgYJacobian2D γ UB UT = eulerYJacobian2DFromPrim γ (eulerAvgRho2DY UB UT)
      (eulerAvgVelX2DY UB UT) (eulerAvgVelY2DY UB UT)
      (eulerAvgEnergy2DY γ UB UT) (eulerAvgEnthalpy2DY γ UB UT) := rfl

/-- Spectral diagonalization of `eulerAvgYJacobian2D γ UB UT` by `eulerYRightEig2D` and
`eulerYInverse2D`. -/
theorem eulerAvgYJacobian2D_diag {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) {UB UT : Fin 4 → ℝ}
    (hρ : eulerAvgRho2DY UB UT ≠ 0)
    (hc2_pos : 0 < γ * eulerAvgPress2DY γ UB UT / eulerAvgRho2DY UB UT) :
    let uHat := eulerAvgVelX2DY UB UT; let vHat := eulerAvgVelY2DY UB UT
    let hHat := eulerAvgEnthalpy2DY γ UB UT; let cHat := eulerAvgSoundSpeed2DY γ UB UT
    eulerYInverse2D uHat vHat hHat cHat * eulerAvgYJacobian2D γ UB UT *
        eulerYRightEig2D uHat vHat hHat cHat =
      Matrix.diagonal ![vHat - cHat, vHat, vHat, vHat + cHat] := by
  dsimp only; rw [eulerAvgYJacobian2D_def]
  exact eulerYInverse2D_mul_eulerYJacobian2D_mul_eulerYRightEig2D hρ hγ hγ1
    (eulerAvgSoundSpeed2DY_ne_zero hc2_pos) (eulerAvgEnergy2DY_def γ UB UT)
    (eulerAvgEnthalpy2DY_def γ UB UT) (eulerAvgSoundSpeed2DY_sq hc2_pos.le)

/-- 2-D Euler LCD East-side reconstructed state $\mathbf{U}^{\mathrm{E}}_{j,k}$ at
$(x_{j+1/2}, y_k)$. -/
noncomputable def eulerLcdStateEast2D (γ dx : ℝ) (Ubar : ℤ → ℤ → (Fin 4 → ℝ)) (j k : ℤ) :
    Fin 4 → ℝ :=
  let uHat := eulerAvgVelX2DX (Ubar j k) (Ubar (j + 1) k)
  let vHat := eulerAvgVelY2DX (Ubar j k) (Ubar (j + 1) k)
  let hHat := eulerAvgEnthalpy2DX γ (Ubar j k) (Ubar (j + 1) k)
  let cHat := eulerAvgSoundSpeed2DX γ (Ubar j k) (Ubar (j + 1) k)
  lcdStateEast2D dx (eulerXRightEig2D uHat vHat hHat cHat)
    (eulerXInverse2D uHat vHat hHat cHat) Ubar j k

/-- 2-D Euler LCD West-side reconstructed state $\mathbf{U}^{\mathrm{W}}_{j+1,k}$ at
$(x_{j+1/2}, y_k)$. -/
noncomputable def eulerLcdStateWest2D (γ dx : ℝ) (Ubar : ℤ → ℤ → (Fin 4 → ℝ)) (j k : ℤ) :
    Fin 4 → ℝ :=
  let uHat := eulerAvgVelX2DX (Ubar j k) (Ubar (j + 1) k)
  let vHat := eulerAvgVelY2DX (Ubar j k) (Ubar (j + 1) k)
  let hHat := eulerAvgEnthalpy2DX γ (Ubar j k) (Ubar (j + 1) k)
  let cHat := eulerAvgSoundSpeed2DX γ (Ubar j k) (Ubar (j + 1) k)
  lcdStateWest2D dx (eulerXRightEig2D uHat vHat hHat cHat)
    (eulerXInverse2D uHat vHat hHat cHat) Ubar j k

/-- Two-sided invertibility of the interface-averaged 2-D Euler $x$-eigenvector matrices. -/
theorem eulerAvgXEig2D_inv {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) {UL UR : Fin 4 → ℝ}
    (hρ : eulerAvgRho2DX UL UR ≠ 0)
    (hc2_pos : 0 < γ * eulerAvgPress2DX γ UL UR / eulerAvgRho2DX UL UR) :
    let uHat := eulerAvgVelX2DX UL UR; let vHat := eulerAvgVelY2DX UL UR
    let hHat := eulerAvgEnthalpy2DX γ UL UR; let cHat := eulerAvgSoundSpeed2DX γ UL UR
    eulerXRightEig2D uHat vHat hHat cHat * eulerXInverse2D uHat vHat hHat cHat = 1 ∧
      eulerXInverse2D uHat vHat hHat cHat * eulerXRightEig2D uHat vHat hHat cHat = 1 := by
  dsimp only
  have hc := eulerAvgSoundSpeed2DX_ne_zero hc2_pos
  have hphi := two_mul_enthalpy_sub_sq_2d_ne_zero hρ hγ hγ1 hc
    (eulerAvgEnergy2DX_def γ UL UR) (eulerAvgEnthalpy2DX_def γ UL UR)
    (eulerAvgSoundSpeed2DX_sq hc2_pos.le)
  exact ⟨eulerXRightEig2D_mul_eulerXInverse2D hphi hc,
    eulerXInverse2D_mul_eulerXRightEig2D hphi hc⟩

/-- Spectral diagonalization of `eulerAvgXJacobian2D γ UL UR` by `eulerXRightEig2D` and
`eulerXInverse2D`. -/
theorem eulerAvgXJacobian2D_diag {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) {UL UR : Fin 4 → ℝ}
    (hρ : eulerAvgRho2DX UL UR ≠ 0)
    (hc2_pos : 0 < γ * eulerAvgPress2DX γ UL UR / eulerAvgRho2DX UL UR) :
    let uHat := eulerAvgVelX2DX UL UR; let vHat := eulerAvgVelY2DX UL UR
    let hHat := eulerAvgEnthalpy2DX γ UL UR; let cHat := eulerAvgSoundSpeed2DX γ UL UR
    eulerXInverse2D uHat vHat hHat cHat * eulerAvgXJacobian2D γ UL UR *
        eulerXRightEig2D uHat vHat hHat cHat =
      Matrix.diagonal ![uHat - cHat, uHat, uHat, uHat + cHat] := by
  dsimp only; rw [eulerAvgXJacobian2D_def]
  exact eulerXInverse2D_mul_eulerXJacobian2D_mul_eulerXRightEig2D hρ hγ hγ1
    (eulerAvgSoundSpeed2DX_ne_zero hc2_pos) (eulerAvgEnergy2DX_def γ UL UR)
    (eulerAvgEnthalpy2DX_def γ UL UR) (eulerAvgSoundSpeed2DX_sq hc2_pos.le)

/-- Constant-state preservation for 2-D Euler LCD East/West interface reconstructions. -/
theorem eulerLcdStateEast2D_const {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) (dx : ℝ)
    {c : Fin 4 → ℝ} (hρ : eulerAvgRho2DX c c ≠ 0)
    (hc2_pos : 0 < γ * eulerAvgPress2DX γ c c / eulerAvgRho2DX c c) (j k : ℤ) :
    eulerLcdStateEast2D γ dx (fun _ _ ↦ c) j k = c :=
  lcdStateEast2D_const (eulerAvgXEig2D_inv hγ hγ1 hρ hc2_pos).1 c j k

theorem eulerLcdStateWest2D_const {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) (dx : ℝ)
    {c : Fin 4 → ℝ} (hρ : eulerAvgRho2DX c c ≠ 0)
    (hc2_pos : 0 < γ * eulerAvgPress2DX γ c c / eulerAvgRho2DX c c) (j k : ℤ) :
    eulerLcdStateWest2D γ dx (fun _ _ ↦ c) j k = c :=
  lcdStateWest2D_const (eulerAvgXEig2D_inv hγ hγ1 hρ hc2_pos).1 c j k

/-- Second-order exactness of 2-D Euler LCD East/West interface reconstructions on $x$-affine
profiles $(m, n) \mapsto x_m \cdot \mathbf{s} + \mathbf{c}$. -/
theorem eulerLcdStateEast2D_affine {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) {dx : ℝ}
    (hdx : dx ≠ 0) (s c : Fin 4 → ℝ) (j k : ℤ)
    (hρ : eulerAvgRho2DX (cellCenter dx j • s + c) (cellCenter dx (j + 1) • s + c) ≠ 0)
    (hc2_pos : 0 < γ *
      eulerAvgPress2DX γ (cellCenter dx j • s + c) (cellCenter dx (j + 1) • s + c) /
      eulerAvgRho2DX (cellCenter dx j • s + c) (cellCenter dx (j + 1) • s + c)) :
    eulerLcdStateEast2D γ dx (fun m _ ↦ cellCenter dx m • s + c) j k =
      cellRightEdge dx j • s + c :=
  lcdStateEast2D_affine hdx (eulerAvgXEig2D_inv hγ hγ1 hρ hc2_pos).1 s c j k

theorem eulerLcdStateWest2D_affine {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) {dx : ℝ}
    (hdx : dx ≠ 0) (s c : Fin 4 → ℝ) (j k : ℤ)
    (hρ : eulerAvgRho2DX (cellCenter dx j • s + c) (cellCenter dx (j + 1) • s + c) ≠ 0)
    (hc2_pos : 0 < γ *
      eulerAvgPress2DX γ (cellCenter dx j • s + c) (cellCenter dx (j + 1) • s + c) /
      eulerAvgRho2DX (cellCenter dx j • s + c) (cellCenter dx (j + 1) • s + c)) :
    eulerLcdStateWest2D γ dx (fun m _ ↦ cellCenter dx m • s + c) j k =
      cellRightEdge dx j • s + c :=
  lcdStateWest2D_affine hdx (eulerAvgXEig2D_inv hγ hγ1 hρ hc2_pos).1 s c j k

/-- Intended-domain non-vacuity witness on standard 2-D ideal gas ($\gamma = 7/5 = 1.4$, $\rho = 1$,
$u = 2$, $v = -1$, $p = 1$, $c = \sqrt{7/5}$), verifying both $x$- and $y$-diagonalizations. -/
theorem euler2D_intended_domain_witness :
    let γ : ℝ := 7 / 5; let ρ : ℝ := 1; let u : ℝ := 2; let v : ℝ := -1; let p : ℝ := 1
    let E : ℝ := p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)
    let H : ℝ := (E + p) / ρ; let c : ℝ := Real.sqrt (γ * p / ρ)
    eulerXInverse2D u v H c * eulerXJacobian2DFromPrim γ ρ u v E H * eulerXRightEig2D u v H c =
      Matrix.diagonal ![u - c, u, u, u + c] ∧
    eulerYInverse2D u v H c * eulerYJacobian2DFromPrim γ ρ u v E H * eulerYRightEig2D u v H c =
      Matrix.diagonal ![v - c, v, v, v + c] := by
  dsimp only
  have hc2 : Real.sqrt ((7 / 5 : ℝ) * 1 / 1) ^ 2 = (7 / 5 : ℝ) * 1 / 1 := Real.sq_sqrt (by norm_num)
  have hc : Real.sqrt ((7 / 5 : ℝ) * 1 / 1) ≠ 0 := by intro h0; rw [h0] at hc2; norm_num at hc2
  exact ⟨eulerXInverse2D_mul_eulerXJacobian2D_mul_eulerXRightEig2D
      (by norm_num) (by norm_num) (by norm_num) hc rfl rfl hc2,
    eulerYInverse2D_mul_eulerYJacobian2D_mul_eulerYRightEig2D
      (by norm_num) (by norm_num) (by norm_num) hc rfl rfl hc2⟩

/-- Two-state non-vacuity witness for `eulerAvgXJacobian2D_diag` on distinct 2-D ideal-gas
states ($\gamma = 7/5$, $\mathbf{U}_L = (1, 2, 0, 9/2)^T$, $\mathbf{U}_R = (2, 2, -2, 9/2)^T$). -/
theorem euler2D_avg_intended_domain_witness :
    let γ : ℝ := 7 / 5
    let UL : Fin 4 → ℝ := ![1, 2, 0, 9 / 2]; let UR : Fin 4 → ℝ := ![2, 2, -2, 9 / 2]
    let uHat := eulerAvgVelX2DX UL UR; let vHat := eulerAvgVelY2DX UL UR
    let hHat := eulerAvgEnthalpy2DX γ UL UR; let cHat := eulerAvgSoundSpeed2DX γ UL UR
    eulerXInverse2D uHat vHat hHat cHat * eulerAvgXJacobian2D γ UL UR *
        eulerXRightEig2D uHat vHat hHat cHat =
      Matrix.diagonal ![uHat - cHat, uHat, uHat, uHat + cHat] := by
  dsimp only
  have hρ : eulerAvgRho2DX ![1, 2, 0, 9 / 2] ![2, 2, -2, 9 / 2] ≠ 0 := by
    simp only [eulerAvgRho2DX, eulerDensity2D, Matrix.cons_val_zero]; norm_num
  have hc2_pos : 0 < (7 / 5 : ℝ) *
      eulerAvgPress2DX (7 / 5) ![1, 2, 0, 9 / 2] ![2, 2, -2, 9 / 2] /
      eulerAvgRho2DX ![1, 2, 0, 9 / 2] ![2, 2, -2, 9 / 2] := by
    simp only [eulerAvgPress2DX, eulerAvgRho2DX, eulerPressure2D, eulerDensity2D, eulerVelX2D,
      eulerVelY2D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]; norm_num
  exact eulerAvgXJacobian2D_diag (by norm_num) (by norm_num) hρ hc2_pos

/-- Two-state non-vacuity witness for `eulerAvgYJacobian2D_diag` on distinct 2-D ideal-gas
states ($\gamma = 7/5$, $\mathbf{U}_B = (1, 0, 2, 9/2)^T$, $\mathbf{U}_T = (2, -2, 2, 9/2)^T$). -/
theorem euler2D_avgY_intended_domain_witness :
    let γ : ℝ := 7 / 5
    let UB : Fin 4 → ℝ := ![1, 0, 2, 9 / 2]; let UT : Fin 4 → ℝ := ![2, -2, 2, 9 / 2]
    let uHat := eulerAvgVelX2DY UB UT; let vHat := eulerAvgVelY2DY UB UT
    let hHat := eulerAvgEnthalpy2DY γ UB UT; let cHat := eulerAvgSoundSpeed2DY γ UB UT
    eulerYInverse2D uHat vHat hHat cHat * eulerAvgYJacobian2D γ UB UT *
        eulerYRightEig2D uHat vHat hHat cHat =
      Matrix.diagonal ![vHat - cHat, vHat, vHat, vHat + cHat] := by
  dsimp only
  have hρ : eulerAvgRho2DY ![1, 0, 2, 9 / 2] ![2, -2, 2, 9 / 2] ≠ 0 := by
    simp only [eulerAvgRho2DY_def, Matrix.cons_val_zero]; norm_num
  have hc2_pos : 0 < (7 / 5 : ℝ) *
      eulerAvgPress2DY (7 / 5) ![1, 0, 2, 9 / 2] ![2, -2, 2, 9 / 2] /
      eulerAvgRho2DY ![1, 0, 2, 9 / 2] ![2, -2, 2, 9 / 2] := by
    simp only [eulerAvgPress2DY_def, eulerAvgRho2DY_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]; norm_num
  exact eulerAvgYJacobian2D_diag (by norm_num) (by norm_num) hρ hc2_pos

end EulerEigenvectors2D

end Papers.arxiv_2206_08803
