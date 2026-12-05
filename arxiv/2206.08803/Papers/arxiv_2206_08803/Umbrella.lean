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

public import PaperLib.Analysis.PDE.HyperbolicGTV.Basic
public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind
public import PaperLib.NumericalAnalysis.FiniteVolume.ThreeArgMinmod
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2206_08803.CentralUpwind1D
public import Papers.arxiv_2206_08803.CentralUpwind2D
public import Papers.arxiv_2206_08803.EulerEquations1D
public import Papers.arxiv_2206_08803.EulerEquations2D
public import Papers.arxiv_2206_08803.EulerEquations2DY
public import Papers.arxiv_2206_08803.LinearUpwindReduction
public import Papers.arxiv_2206_08803.MinmodReconstruction

/-!
# Local Characteristic Decomposition Based Central-Upwind Scheme (`arXiv:2206.08803v1`)

Umbrella module re-exporting all seven formalization modules for Alina Chertock, Shaoshuai Chu,
Michael Herty, Alexander Kurganov, and Mária Lukáčová-Medviďová, *Local Characteristic
Decomposition Based Central-Upwind Scheme* (`arXiv:2206.08803v1`,
DOI `10.1016/j.jcp.2022.111718`), proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_08803.MinmodReconstruction`: multi-argument `minmod3` and `vecMinmod3`
  limiters and 1-D LCD piecewise linear reconstruction (`lcdSlope1D`, `lcdStateLeft1D`,
  `lcdStateRight1D`) with exactness on constant and affine profiles and bridge identities to
  `PaperLib.NumericalAnalysis.FiniteVolume`.
- `Papers.arxiv_2206_08803.CentralUpwind1D`: Fréchet Jacobian matrix `jacobianMatrix`, original
  1-D central-upwind flux `cuFlux1D`, characteristic-basis diffusion decomposition
  `cuFlux1D_eq_centered_add_cuDiffusion1D`, 1-D LCD central-upwind flux `lcdFlux1D`, and 1-D
  three-stage SSP Runge–Kutta discrete conservation (`shuOsherRK3_lcdSemiDiscreteRhs1D_sum_eq`).
- `Papers.arxiv_2206_08803.LinearUpwindReduction`: proof of Lemma 3.9
  (`lcdFlux1D_linear_eq_upwindFlux1D`, `lcdSemiDiscreteRhs1D_linear_eq_upwind`) reducing the 1-D
  LCD-CU scheme to the second-order semi-discrete upwind scheme on linear constant-coefficient
  systems, plus desingularization sharpness and sign-convention witnesses.
- `Papers.arxiv_2206_08803.CentralUpwind2D`: 2-D LCD-CU scheme (`lcdFlux2DX`, `lcdFlux2DY`,
  `lcdSemiDiscreteRhs2D`), 2-D discrete rectangular and SSP-RK3 conservation
  (`shuOsherRK3_lcdSemiDiscreteRhs2D_sum_eq`), 2-D linear upwind reduction
  (`lcdFlux2D_linear_eq_upwind`, `lcdSemiDiscreteRhs2D_linear_eq_upwind`), and sign-discrepancy
  counterexample.
- `Papers.arxiv_2206_08803.EulerEquations1D`: 1-D compressible Euler flux, exact Fréchet
  Jacobian (`jacobianMatrix_eulerFlux1D`), interface-averaged state, right eigenvector matrix
  `eulerRightEig1D`, explicit inverse `eulerInverse1D`, and spectral diagonalizations
  (`jacobianMatrix_eulerFlux1D_diag`, `eulerAvgJacobian1D_diag`).
- `Papers.arxiv_2206_08803.EulerEquations2D`, `Papers.arxiv_2206_08803.EulerEquations2DY`:
  2-D compressible Euler directional fluxes, exact Fréchet Jacobians, $x$- and $y$-direction
  eigenvector matrices, explicit inverses, interface averages, and spectral diagonalizations
  (`jacobianMatrix_eulerXFlux2D_diag`, `jacobianMatrix_eulerYFlux2D_diag`,
  `eulerAvgXJacobian2D_diag`, `eulerAvgYJacobian2D_diag`).
- `Papers.arxiv_2206_08803.lcd_cu_euler_1d_and_2d_summary`: combined theorem assembling the
  1-D/2-D linear upwind reductions, SSP-RK3 discrete conservation, and exact 1-D and 2-D Euler
  Fréchet and interface-averaged spectral decompositions.

## Formalization notes

- Section 5 of `Chertock-Chu-Herty-Kurganov-Lukacova.tex` (`arXiv:2206.08803v1`)
  consists of empirical 1-D and 2-D numerical experiments and is outside the deductive theorem
  scope of the formalization.
- Four minor notation and sign discrepancies in the compiled source are documented in the leaf
  modules with formal counterexamples and consistent repairs: the leading minus sign in the
  $y$-direction diffusion at line `546` (`lcdFlux2DYVerbatim_ne_lcdFlux2DY`), the
  desingularization cutoff condition $\varepsilon < |\lambda_i|$ in Lemma `\label{3.9}` at lines
  `451`–`480` (`lcdFlux1D_linear_ne_upwind_of_pos_eps`), the hat on $\hat{E}$ in the unaveraged
  1-D Euler Jacobian at line `919` (`eulerJacobian1DFromPrim_hat_ne_jacobianMatrix`), and the sign
  of $M$ in `(3.10)` and $\Lambda^-$ at lines `486` and `509` (`lcdDiagM_linear_ne_minSign`).
-/

public section

namespace Papers.arxiv_2206_08803

open NumericalAnalysis.FiniteVolume

/-- Combined summary theorem assembling the 1-D and 2-D semi-discrete linear upwind reductions,
three-stage SSP Runge–Kutta discrete conservation, and exact spectral diagonalizations of both the
Fréchet flux Jacobians and the interface-averaged Jacobians for the 1-D and 2-D compressible Euler
equations. -/
theorem lcd_cu_euler_1d_and_2d_summary {d : ℕ}
    {A Rx RxInv B Ry RyInv : Matrix (Fin d) (Fin d) ℝ}
    {lam mu : Fin d → ℝ} {eps dx dy : ℝ} (heps0 : 0 ≤ eps)
    (hlam : ∀ i, lam i ≠ 0 → eps < |lam i|) (hmu : ∀ i, mu i ≠ 0 → eps < |mu i|)
    (hRx : Rx * RxInv = 1) (hDiagX : RxInv * A * Rx = Matrix.diagonal lam)
    (hRy : Ry * RyInv = 1) (hDiagY : RyInv * B * Ry = Matrix.diagonal mu)
    (Ubar1D : ℤ → (Fin d → ℝ)) (Ubar2D : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ)
    {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0)
    {U1 : Fin 3 → ℝ} (hρU1 : U1 0 ≠ 0) (hcU1 : 0 < γ * eulerPressure1D γ U1 / U1 0)
    {U2 : Fin 4 → ℝ} (hρU2 : U2 0 ≠ 0) (hcU2 : 0 < γ * eulerPressure2D γ U2 / U2 0)
    {UL1 UR1 : Fin 3 → ℝ} (hρ1 : eulerAvgRho1D UL1 UR1 ≠ 0)
    (hc1 : 0 < γ * eulerAvgPress1D γ UL1 UR1 / eulerAvgRho1D UL1 UR1)
    {UL2 UR2 : Fin 4 → ℝ} (hρ2 : eulerAvgRho2DX UL2 UR2 ≠ 0)
    (hc2 : 0 < γ * eulerAvgPress2DX γ UL2 UR2 / eulerAvgRho2DX UL2 UR2)
    {UB2 UT2 : Fin 4 → ℝ} (hρ2y : eulerAvgRho2DY UB2 UT2 ≠ 0)
    (hc2y : 0 < γ * eulerAvgPress2DY γ UB2 UT2 / eulerAvgRho2DY UB2 UT2) :
    let lamPlus : Fin d → ℝ := fun i ↦ charSpeedPlus1D (lam i) (lam i)
    let lamMinus : Fin d → ℝ := fun i ↦ charSpeedMinus1D (lam i) (lam i)
    let muPlus : Fin d → ℝ := fun i ↦ charSpeedPlus1D (mu i) (mu i)
    let muMinus : Fin d → ℝ := fun i ↦ charSpeedMinus1D (mu i) (mu i)
    let uMinus := fun m ↦ lcdStateLeft1D dx Rx RxInv Ubar1D m
    let uPlus := fun m ↦ lcdStateRight1D dx Rx RxInv Ubar1D m
    let uE := fun m n ↦ lcdStateEast2D dx Rx RxInv Ubar2D m n
    let uW := fun m n ↦ lcdStateWest2D dx Rx RxInv Ubar2D m n
    let uN := fun m n ↦ lcdStateNorth2D dy Ry RyInv Ubar2D m n
    let uS := fun m n ↦ lcdStateSouth2D dy Ry RyInv Ubar2D m n
    let u1 := eulerVelocity1D U1
    let H1 := eulerEnthalpy1D γ U1
    let c1 := eulerSoundSpeed1D γ U1
    let u2 := eulerVelX2D U2
    let v2 := eulerVelY2D U2
    let H2 := eulerEnthalpy2D γ U2
    let c2 := eulerSoundSpeed2D γ U2
    let uHat1 := eulerAvgVel1D UL1 UR1
    let hHat1 := eulerAvgEnthalpy1D γ UL1 UR1
    let cHat1 := eulerAvgSoundSpeed1D γ UL1 UR1
    let uHat2 := eulerAvgVelX2DX UL2 UR2
    let vHat2 := eulerAvgVelY2DX UL2 UR2
    let hHat2 := eulerAvgEnthalpy2DX γ UL2 UR2
    let cHat2 := eulerAvgSoundSpeed2DX γ UL2 UR2
    let uHat2y := eulerAvgVelX2DY UB2 UT2
    let vHat2y := eulerAvgVelY2DY UB2 UT2
    let hHat2y := eulerAvgEnthalpy2DY γ UB2 UT2
    let cHat2y := eulerAvgSoundSpeed2DY γ UB2 UT2
    lcdSemiDiscreteRhs1D dx
        (fun m ↦ lcdFlux1D (fun V ↦ A.mulVec V) Rx RxInv eps lamPlus lamMinus
          (Ubar1D m) (Ubar1D (m + 1)) (uMinus m) (uPlus m)
          (lcdCharLeft1D dx RxInv Ubar1D m) (lcdCharRight1D dx RxInv Ubar1D m)) j =
      upwindSemiDiscreteRhs1D dx
        (fun m ↦ upwindFlux1D (fluxSplitPlus Rx RxInv lam) (fluxSplitMinus Rx RxInv lam)
          (uMinus m) (uPlus m)) j ∧
    lcdSemiDiscreteRhs2D dx dy
        (fun m n ↦ lcdFlux2DX (fun V ↦ A.mulVec V) Rx RxInv eps lamPlus lamMinus
          (Ubar2D m n) (Ubar2D (m + 1) n) (uE m n) (uW m n)
          (lcdCharEast2D dx RxInv Ubar2D m n) (lcdCharWest2D dx RxInv Ubar2D m n))
        (fun m n ↦ lcdFlux2DY (fun V ↦ B.mulVec V) Ry RyInv eps muPlus muMinus
          (Ubar2D m n) (Ubar2D m (n + 1)) (uN m n) (uS m n)
          (lcdCharNorth2D dy RyInv Ubar2D m n) (lcdCharSouth2D dy RyInv Ubar2D m n)) j k =
      lcdSemiDiscreteRhs2D dx dy
        (fun m n ↦ upwindFlux1D (fluxSplitPlus Rx RxInv lam) (fluxSplitMinus Rx RxInv lam)
          (uE m n) (uW m n))
        (fun m n ↦ upwindFlux1D (fluxSplitPlus Ry RyInv mu) (fluxSplitMinus Ry RyInv mu)
          (uN m n) (uS m n)) j k ∧
    (∀ (dt : ℝ) (fluxOp : (ℤ → (Fin d → ℝ)) → ℤ → (Fin d → ℝ)) (u₀ : ℤ → (Fin d → ℝ))
      {jMin jMax : ℤ}, jMin ≤ jMax →
      (∀ s < 3,
        fluxOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (fun u ↦ lcdSemiDiscreteRhs1D dx (fluxOp u)) dt u₀ s) jMax =
        fluxOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (fun u ↦ lcdSemiDiscreteRhs1D dx (fluxOp u)) dt u₀ s) (jMin - 1)) →
      ∑ m ∈ Finset.Icc jMin jMax,
        shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (fun u ↦ lcdSemiDiscreteRhs1D dx (fluxOp u)) dt u₀ 3 m =
        ∑ m ∈ Finset.Icc jMin jMax, u₀ m) ∧
    (∀ (dt : ℝ) (fluxXOp fluxYOp : (ℤ → ℤ → (Fin d → ℝ)) → ℤ → ℤ → (Fin d → ℝ))
      (u₀ : ℤ → ℤ → (Fin d → ℝ)) {jMin jMax kMin kMax : ℤ}, jMin ≤ jMax → kMin ≤ kMax →
      (∀ s < 3, ∀ n ∈ Finset.Icc kMin kMax,
        fluxXOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (fun u ↦ lcdSemiDiscreteRhs2D dx dy (fluxXOp u) (fluxYOp u)) dt u₀ s) jMax n =
        fluxXOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (fun u ↦ lcdSemiDiscreteRhs2D dx dy (fluxXOp u) (fluxYOp u)) dt u₀ s) (jMin - 1) n) →
      (∀ s < 3, ∀ m ∈ Finset.Icc jMin jMax,
        fluxYOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (fun u ↦ lcdSemiDiscreteRhs2D dx dy (fluxXOp u) (fluxYOp u)) dt u₀ s) m kMax =
        fluxYOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (fun u ↦ lcdSemiDiscreteRhs2D dx dy (fluxXOp u) (fluxYOp u)) dt u₀ s) m (kMin - 1)) →
      ∑ m ∈ Finset.Icc jMin jMax, ∑ n ∈ Finset.Icc kMin kMax,
        shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (fun u ↦ lcdSemiDiscreteRhs2D dx dy (fluxXOp u) (fluxYOp u)) dt u₀ 3 m n =
        ∑ m ∈ Finset.Icc jMin jMax, ∑ n ∈ Finset.Icc kMin kMax, u₀ m n) ∧
    eulerInverse1D u1 H1 c1 * jacobianMatrix (eulerFlux1D γ) U1 * eulerRightEig1D u1 H1 c1 =
      Matrix.diagonal ![u1 - c1, u1, u1 + c1] ∧
    eulerXInverse2D u2 v2 H2 c2 * jacobianMatrix (eulerXFlux2D γ) U2 *
        eulerXRightEig2D u2 v2 H2 c2 =
      Matrix.diagonal ![u2 - c2, u2, u2, u2 + c2] ∧
    eulerYInverse2D u2 v2 H2 c2 * jacobianMatrix (eulerYFlux2D γ) U2 *
        eulerYRightEig2D u2 v2 H2 c2 =
      Matrix.diagonal ![v2 - c2, v2, v2, v2 + c2] ∧
    eulerInverse1D uHat1 hHat1 cHat1 * eulerAvgJacobian1D γ UL1 UR1 *
        eulerRightEig1D uHat1 hHat1 cHat1 =
      Matrix.diagonal ![uHat1 - cHat1, uHat1, uHat1 + cHat1] ∧
    eulerXInverse2D uHat2 vHat2 hHat2 cHat2 * eulerAvgXJacobian2D γ UL2 UR2 *
        eulerXRightEig2D uHat2 vHat2 hHat2 cHat2 =
      Matrix.diagonal ![uHat2 - cHat2, uHat2, uHat2, uHat2 + cHat2] ∧
    eulerYInverse2D uHat2y vHat2y hHat2y cHat2y * eulerAvgYJacobian2D γ UB2 UT2 *
        eulerYRightEig2D uHat2y vHat2y hHat2y cHat2y =
      Matrix.diagonal ![vHat2y - cHat2y, vHat2y, vHat2y, vHat2y + cHat2y] :=
  ⟨lcdSemiDiscreteRhs1D_linear_eq_upwind heps0 hlam hRx hDiagX Ubar1D j,
    lcdSemiDiscreteRhs2D_linear_eq_upwind heps0 hlam hmu hRx hDiagX hRy hDiagY Ubar2D j k,
    fun dt fluxOp u₀ {_ _} h hflux ↦
      shuOsherRK3_lcdSemiDiscreteRhs1D_sum_eq dx dt fluxOp u₀ h hflux,
    fun dt fluxXOp fluxYOp u₀ {_ _ _ _} hj hk hfluxX hfluxY ↦
      shuOsherRK3_lcdSemiDiscreteRhs2D_sum_eq dx dy dt fluxXOp fluxYOp u₀ hj hk hfluxX hfluxY,
    jacobianMatrix_eulerFlux1D_diag hγ hγ1 hρU1 hcU1,
    jacobianMatrix_eulerXFlux2D_diag hγ hγ1 hρU2 hcU2,
    jacobianMatrix_eulerYFlux2D_diag hγ hγ1 hρU2 hcU2,
    eulerAvgJacobian1D_diag hγ hγ1 hρ1 hc1,
    eulerAvgXJacobian2D_diag hγ hγ1 hρ2 hc2,
    eulerAvgYJacobian2D_diag hγ hγ1 hρ2y hc2y⟩

end Papers.arxiv_2206_08803
