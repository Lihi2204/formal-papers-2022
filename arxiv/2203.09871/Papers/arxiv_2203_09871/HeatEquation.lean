module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v1),
   https://arxiv.org/abs/2203.09871v1, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.ControllerDesign
public import Papers.arxiv_2203_09871.HeatStabilization1D

/-!
# Controller Design for Neumann-Controlled Heat Equations

Formalization of Section 5 (*Controller Design for Heat Equations*, `lines 756–841`) of Paunonen
and Humaloja (2022), *On Robust Regulation of PDEs: from Abstract Methods to PDE Controllers*
(`arXiv:2203.09871v1`):

- General 1D and 2D Neumann boundary-controlled, Dirichlet boundary-observed heat equation model
  (`lines 763–771`), instability from $\lambda_0 = 0$
  (`NeumannHeatSystemModel.not_isExponentiallyStable`),
  coupled PDE–ODE error-feedback controller (`lines 775–781`) and weak PDE observer (`line 783`),
  and elliptic Robin/Neumann BVP (`lines 790–795`) yielding $y_0 = P_K(i\omega)$ for
  $(u_0, \psi_n) = (1, 0)$ and $y_0 = P_{KI}(i\omega)\psi_n$ for $(u_0, \psi_n) = (0, \psi_n)$.
- Complete instantiation of `NeumannHeatSystemModel` (`heatNeumannModel1D`) and unconditional
  end-to-end robust output regulation (`heatObserverBasedController1D_main`,
  `heatObserverBasedController1D_symmetric_main`,
  `heatObserverBasedController1D_symmetric_sinusoidal`) for the 1D Neumann heat equation on
  $\Omega = (a, b)$ (`a < b`, `lines 799–800`) via the concrete observer-based controller
  `observerController` and canonical closed loop `observerClosedLoop` with $K_1 = -B_1^*$.

## Main declarations

- `NeumannHeatSystemModel`, `NeumannHeatSystemModel.not_isExponentiallyStable`.
- `IsHeatPDEODEControllerTrajectory`, `isHeatPDEODEControllerTrajectory_iff_weak`.
- `IsHeatRobinEllipticBVPSolution`, `heatEllipticBVP_transferFunPK`,
  `heatEllipticBVP_transferFunPKI`.
- `heatNeumannModel1D`, `heatObserverBasedController1D_main`,
  `heatObserverBasedController1D_symmetric_main`,
  `heatObserverBasedController1D_symmetric_sinusoidal`.

## Source correspondence

Compiled source `PauHumCDC22-arXiv-ver2.tex` (`arXiv:2203.09871v1`):
- Section 5 (`lines 763–771`): `NeumannHeatSystemModel`,
  `NeumannHeatSystemModel.not_isExponentiallyStable`.
- Section 5 (`lines 775–783`): `IsHeatPDEODEControllerTrajectory`,
  `isHeatPDEODEControllerTrajectory_iff_weak`.
- Section 5 (`lines 790–795`): `IsHeatRobinEllipticBVPSolution`,
  `heatEllipticBVP_transferFunPK`, `heatEllipticBVP_transferFunPKI`.
- Section 5 (`lines 773–787, 799–800`): `heatNeumannModel1D`,
  `heatObserverBasedController1D_main`, `heatObserverBasedController1D_symmetric_main`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2203_09871

/-! ### 1. General 1D and 2D Neumann Heat Equation Model, PDE-ODE Controller, and Elliptic BVP -/

/-- General 1D ($\Omega = (a, b)$) or 2D ($\Omega \subset \mathbb{R}^2$ bounded convex with
piecewise $C^2$ boundary) Neumann boundary-controlled, Dirichlet boundary-observed heat equation
(`lines 763–771`) with zero feedthroughs $D = 0$, $D_d = 0$, and zero eigenvalue
$\lambda_0 = 0 \in \mathbb{C}$. -/
structure NeumannHeatSystemModel (X : Type*) (n_d0 n_d1 : ℕ)
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] where
  /-- Spatial dimension $n \in \{1, 2\}$ (`line 768`). -/
  dim : ℕ
  /-- Spatial dimension is either $1$ or $2$. -/
  dim_valid : dim = 1 ∨ dim = 2
  /-- Underlying regular linear system `(A, [B, B_d], C, [0, 0])` on $X$. -/
  plant : PlantWithDisturbance X (EuclideanSpace ℂ (Fin 1))
    (EuclideanSpace ℂ (Fin n_d0 ⊕ Fin n_d1)) (EuclideanSpace ℂ (Fin 1))
  /-- Zero control feedthrough $D = 0$. -/
  feedthrough_zero : plant.feedthrough = 0
  /-- Zero disturbance feedthrough $D_d = 0$. -/
  distFeedthrough_zero : plant.distFeedthrough = 0
  /-- Non-trivial boundary Neumann control weight $b \neq 0$ (`line 769`). -/
  boundaryControl_nontrivial : ∃ phi : plant.generator.adjoint.domain, plant.controlAdj phi ≠ 0
  /-- Non-trivial boundary Dirichlet observation weight $c \neq 0$ (`line 769`). -/
  boundaryObs_nontrivial :
    ∃ x : plant.generator.domain,
      plant.obsLambda ⟨(x : X), plant.domain_le_obsLambda x.property⟩ ≠ 0
  /-- Nonzero constant eigenmode in $\ker(A)$ (`line 771`: eigenvalue at $0 \in \mathbb{C}$). -/
  zeroEigenmode : plant.generator.domain
  /-- The zero eigenmode is nonzero. -/
  zeroEigenmode_ne_zero : (zeroEigenmode : X) ≠ 0
  /-- $A \phi_0 = 0$, so $0 \in \sigma_p(A)$. -/
  generator_zeroEigenmode : plant.generator zeroEigenmode = 0

/-- Because $0 \in \mathbb{C}$ is an eigenvalue of the Neumann Laplacian $A$, the open-loop
heat semigroup is never exponentially stable (`line 771`). -/
theorem NeumannHeatSystemModel.not_isExponentiallyStable {X : Type*} {n_d0 n_d1 : ℕ}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (model : NeumannHeatSystemModel X n_d0 n_d1) :
    ¬ IsExponentiallyStable model.plant.semigroup := by
  intro hstab
  have h0_res : (0 : ℂ) ∈ LinearPMap.resolventSet model.plant.generator := by
    simpa [RegularLinearSystem.generator_def] using
      hstab.imaginary_mem_resolventSet model.plant.isComplexLinear 0
  exact model.zeroEigenmode_ne_zero (congrArg Subtype.val
    (LinearPMap.eq_zero_of_apply_eq_smul h0_res model.zeroEigenmode
      (by simp [model.generator_zeroEigenmode])))

/-- Coupled PDE–ODE error-feedback controller equations (`lines 775–781`) and weak PDE observer
formulation (`line 783`) for the Neumann heat equation (`D = 0`). -/
def IsHeatPDEODEControllerTrajectory {X Z0 U U_d Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Z0] [InnerProductSpace ℂ Z0]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (plant : PlantWithDisturbance X U U_d Y) (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0)
    (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U) (L : Y →L[ℂ] X) (z1_0 : Z0) (x_hat0 : X)
    (y y_ref : ℝ → Y) (z1 : ℝ → Z0) (x_hat : ℝ → X) (y_hat : ℝ → Y) (u : ℝ → U) : Prop :=
  z1 0 = z1_0 ∧ (∀ t : ℝ, 0 ≤ t → HasDerivAt z1 (G1 (z1 t) + G2 (y t - y_ref t)) t) ∧
    ContinuousOn x_hat (Ici 0) ∧ x_hat 0 = x_hat0 ∧ MemL2Loc y_hat ∧
    (∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∃ hx : x_hat t ∈ plant.obsLambda.domain, y_hat t = plant.obsLambda ⟨x_hat t, hx⟩) ∧
    (∀ t : ℝ, u t = K1 (z1 t) + K2 (x_hat t)) ∧
    ∀ (t : ℝ) (phi : plant.generator.adjoint.domain), 0 ≤ t →
      ⟪x_hat t - x_hat0, (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t,
          (⟪x_hat s, plant.generator.adjoint phi⟫_ℂ + ⟪u s, plant.controlAdj phi⟫_ℂ +
            ⟪L (y_hat s - y s + y_ref s), (phi : X)⟫_ℂ)

/-- Identification of the observer error input `y_hat(s) - y(s) + y_ref(s)` with
`y_hat(s) - e(s)` where `e(s) = y(s) - y_ref(s)` (`line 777` vs `line 448`). -/
theorem isHeatPDEODEControllerTrajectory_iff_weak {X Z0 U U_d Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Z0] [InnerProductSpace ℂ Z0]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (plant : PlantWithDisturbance X U U_d Y) (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0)
    (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U) (L : Y →L[ℂ] X) (z1_0 : Z0) (x_hat0 : X)
    (y y_ref : ℝ → Y) (z1 : ℝ → Z0) (x_hat : ℝ → X) (y_hat : ℝ → Y) (u : ℝ → U) :
    IsHeatPDEODEControllerTrajectory plant G1 G2 K1 K2 L z1_0 x_hat0 y y_ref z1 x_hat y_hat u ↔
      z1 0 = z1_0 ∧ (∀ t : ℝ, 0 ≤ t → HasDerivAt z1 (G1 (z1 t) + G2 (y t - y_ref t)) t) ∧
      ContinuousOn x_hat (Ici 0) ∧ x_hat 0 = x_hat0 ∧ MemL2Loc y_hat ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ∃ hx : x_hat t ∈ plant.obsLambda.domain, y_hat t = plant.obsLambda ⟨x_hat t, hx⟩) ∧
      (∀ t : ℝ, u t = K1 (z1 t) + K2 (x_hat t)) ∧
      ∀ (t : ℝ) (phi : plant.generator.adjoint.domain), 0 ≤ t →
        ⟪x_hat t - x_hat0, (phi : X)⟫_ℂ =
          ∫ s in Ioc 0 t,
            (⟪x_hat s, plant.generator.adjoint phi⟫_ℂ + ⟪u s, plant.controlAdj phi⟫_ℂ +
              ⟪L (y_hat s - (y s - y_ref s)), (phi : X)⟫_ℂ) := by
  have hsub : ∀ s : ℝ, y_hat s - y s + y_ref s = y_hat s - (y s - y_ref s) := fun s ↦ by abel
  simp only [IsHeatPDEODEControllerTrajectory, hsub]

/-- Weak formulation of the elliptic Robin/Neumann boundary value problem (`lines 790–793`):
$i\omega x_0(\xi) = \Delta x_0(\xi) + \psi_n(\xi)$ in $\Omega$,
$\frac{\partial x_0}{\partial n}(\xi)\big|_{\partial\Omega} = b(\xi)(u_0 + K_0 x_0(\cdot))$. -/
def IsHeatRobinEllipticBVPSolution {X U Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {sys : RegularLinearSystem X U Y} (stab : FeedbackStabilizable sys)
    (ω : ℝ) (u0 : U) (psi_n x0 : X) : Prop :=
  ∀ phi : sys.generator.adjoint.domain,
    starRingEnd ℂ ((ω : ℂ) * Complex.I) * ⟪x0, (phi : X)⟫_ℂ =
      ⟪x0, sys.generator.adjoint phi⟫_ℂ + ⟪u0 + stab.K0 x0, sys.controlAdj phi⟫_ℂ +
        ⟪psi_n, (phi : X)⟫_ℂ

/-- Choosing $u_0 = 1$ and $\psi_n = 0$ in the elliptic Robin/Neumann BVP (`lines 790–795`)
yields $x_0 \in D(C_\Lambda)$ and $y_0 = C_\Lambda x_0 = P_K(i\omega) 1$ when $D = 0$. -/
theorem heatEllipticBVP_transferFunPK {X U Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {sys : RegularLinearSystem X U Y} (hD : sys.feedthrough = 0)
    (stab : FeedbackStabilizable sys) (ω : ℝ) (u0 : U) (x0 : X)
    (hbvp : IsHeatRobinEllipticBVPSolution stab ω u0 0 x0) :
    ∃ hx : x0 ∈ sys.obsLambda.domain,
      sys.obsLambda ⟨x0, hx⟩ = stab.transferFunPK ((ω : ℂ) * Complex.I) u0 := by
  obtain ⟨hx, hpk⟩ := stab.transferFunPK_spec
    (stab.imaginary_mem_resolventSet_stateFeedback ω) u0 x0
    (fun phi ↦ by simpa only [inner_zero_left, add_zero] using hbvp phi)
  exact ⟨hx, by simp [hpk, hD]⟩

/-- Choosing $u_0 = 0$ and $\psi_n \in X$ in the elliptic Robin/Neumann BVP (`lines 790–795`),
$x_0 = R(i\omega, A + B K_0)\psi_n \in D(A_K) \subseteq D(C_\Lambda)$ solves the weak BVP at
frequency $i\omega$ and yields $y_0 = C_\Lambda x_0 = P_{KI}(i\omega)\psi_n$ when $D = 0$. -/
theorem heatEllipticBVP_transferFunPKI {X U Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {sys : RegularLinearSystem X U Y} (hD : sys.feedthrough = 0)
    (stab : FeedbackStabilizable sys) (ω : ℝ) (psi_n : X) :
    let x0 := LinearPMap.resolvent stab.stateFeedbackGenerator ((ω : ℂ) * Complex.I) psi_n
    IsHeatRobinEllipticBVPSolution stab ω 0 psi_n x0 ∧
      ∃ hx : x0 ∈ sys.obsLambda.domain,
        sys.obsLambda ⟨x0, hx⟩ = stab.transferFunPKI ((ω : ℂ) * Complex.I) psi_n := by
  intro x0
  have hres := stab.imaginary_mem_resolventSet_stateFeedback ω
  have hxK := LinearPMap.resolvent_mem_domain hres psi_n
  refine ⟨fun phi ↦ ?_, stab.stateFeedback_domain_le_obsLambda hxK, ?_⟩
  · have hinner := congrArg (fun z ↦ ⟪z, (phi : X)⟫_ℂ)
      (LinearPMap.smul_sub_apply_resolvent hres psi_n)
    rw [inner_sub_left, inner_smul_left] at hinner
    have hmul : starRingEnd ℂ ((ω : ℂ) * Complex.I) * ⟪x0, (phi : X)⟫_ℂ =
        ⟪stab.stateFeedbackGenerator ⟨x0, hxK⟩, (phi : X)⟫_ℂ + ⟪psi_n, (phi : X)⟫_ℂ := by
      linear_combination hinner
    have hweak := stab.stateFeedback_generator_weak ⟨x0, hxK⟩ phi
    simp only [← stab.stateFeedbackGenerator_def] at hweak
    rw [hmul, hweak, zero_add]
  · rw [stab.transferFunPKI_spec hres psi_n, hD, zero_apply, add_zero]; rfl

/-! ### 2. Complete 1D Neumann Heat Equation Instantiation (`lines 773–787, 799–800`) -/

/-- Complete `NeumannHeatSystemModel` instantiation for the 1D Neumann heat equation on $(a, b)$
whenever $b_a + b_b \neq 0$ and $c_a + c_b \neq 0$ (`lines 763–771`). -/
def heatNeumannModel1D (a b : ℝ) (hab : a < b) {ba bb ca cb : ℝ}
    (hba : ba + bb ≠ 0) (hca : ca + cb ≠ 0) {n_d0 n_d1 : ℕ}
    (bd0 : EuclideanSpace ℂ (Fin n_d0) →L[ℂ] HeatState1D)
    (bd1a bd1b : Fin n_d1 → ℝ) :
    NeumannHeatSystemModel HeatState1D n_d0 n_d1 where
  dim := 1
  dim_valid := Or.inl rfl
  plant := heatPlant1D a b hab ba bb ca cb bd0 bd1a bd1b
  feedthrough_zero := rfl
  distFeedthrough_zero := rfl
  boundaryControl_nontrivial := by
    have hadjA := lpDiagGenerator_adjoint_eq (neumannMultiplier a b)
    have hmem0 : heatBasis1D 0 ∈ (heatGenerator1D a b).adjoint.domain :=
      (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ heatBasis1D 0 ∈ T.domain) hadjA.symm).mp
        (heatBasis1D_mem_lpDiagGenerator_domain (neumannMultiplier a b) 0)
    have hmem : heatBasis1D 0 ∈
        (heatPlant1D a b hab ba bb ca cb bd0 bd1a bd1b).generator.adjoint.domain :=
      (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ heatBasis1D 0 ∈ T.adjoint.domain)
        (heatSemigroup1D_complexGenerator_eq a b).symm).mp hmem0
    refine ⟨⟨heatBasis1D 0, hmem⟩, ?_⟩
    intro h0
    have hval := congrArg (fun u : EuclideanSpace ℂ (Fin 1) ↦ u 0) h0
    change (heatControlAdj1D a b hab ba bb ⟨heatBasis1D 0, hmem0⟩) 0 = 0 at hval
    rw [heatControlAdj1D_apply_zero] at hval
    rw [tsum_eq_single 0] at hval
    · simp only [heatBasis1D_apply, ↓reduceIte, mul_one, Complex.ofReal_eq_zero] at hval
      exact neumannControlWeight_zero_ne_zero hab hba hval
    · intro k hk; simp [hk]
  boundaryObs_nontrivial := by
    have hmem : heatBasis1D 0 ∈
        (heatPlant1D a b hab ba bb ca cb bd0 bd1a bd1b).generator.domain :=
      (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ heatBasis1D 0 ∈ T.domain)
        (heatSemigroup1D_complexGenerator_eq a b).symm).mp
        (heatBasis1D_mem_lpDiagGenerator_domain (neumannMultiplier a b) 0)
    refine ⟨⟨heatBasis1D 0, hmem⟩, ?_⟩
    intro h0
    have hval := congrArg (fun y : EuclideanSpace ℂ (Fin 1) ↦ y 0) h0
    simp only [heatPlant1D_toRegularLinearSystem, heatRegularSystem1D_obsLambda,
      heatObsLambda1D_apply_zero, PiLp.zero_apply] at hval
    rw [tsum_eq_single 0] at hval
    · simp only [heatBasis1D_apply, ↓reduceIte, mul_one, Complex.ofReal_eq_zero] at hval
      exact dirichletObsWeight_zero_ne_zero hab hca hval
    · intro k hk; simp [hk]
  zeroEigenmode :=
    ⟨heatBasis1D 0,
      (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ heatBasis1D 0 ∈ T.domain)
        (heatSemigroup1D_complexGenerator_eq a b).symm).mp
        (heatBasis1D_mem_lpDiagGenerator_domain (neumannMultiplier a b) 0)⟩
  zeroEigenmode_ne_zero := heatBasis1D_ne_zero 0
  generator_zeroEigenmode := by
    change (((heatSemigroup1D a b).complexGenerator
      (heatSemigroup1D_isComplexLinear a b)) ⟨heatBasis1D 0, _⟩ : HeatState1D) = 0
    rw [linearPMap_apply_eq (heatSemigroup1D_complexGenerator_eq a b) _
      ⟨heatBasis1D 0, heatBasis1D_mem_lpDiagGenerator_domain (neumannMultiplier a b) 0⟩ rfl]
    exact heatGenerator1D_apply_basis_zero a b

/-- **End-to-end 1D Neumann heat equation robust regulation (`lines 773–787, 799–800`)**:
on $\Omega = (a, b)$ (`a < b`), the open-loop heat equation is unstable
(`¬ IsExponentiallyStable`), satisfies `FeedbackStabilizable` and `NoTransmissionZeros`,
and the concrete observer-based PDE–ODE error feedback controller `observerController` with
canonical gain $K_1 = -B_1^*$ (`K1Op`) and closed loop `observerClosedLoop` solves the Robust
Output Regulation Problem (`SolvesRORP`) unconditionally, producing for any initial states and
$L^2_{\mathrm{loc}}$ exogenous signals a weak plant trajectory, an internal-model ODE state $z_1$,
and a weak PDE observer state $\hat{x} \in C([0, \infty); \ell^2(\mathbb{N}))$. -/
theorem heatObserverBasedController1D_main (a b : ℝ) (hab : a < b) {ba bb ca cb α : ℝ}
    (hba : ba + bb ≠ 0) (hca : ca + cb ≠ 0) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2)
    (h0_pos : 0 < dirichletObsWeight a b ca cb 0 * neumannControlWeight a b ba bb 0)
    (hnonneg : ∀ k : ℕ, k ≠ 0 →
      0 ≤ dirichletObsWeight a b ca cb k * neumannControlWeight a b ba bb k)
    {n_d0 n_d1 q : ℕ}
    (bd0 : EuclideanSpace ℂ (Fin n_d0) →L[ℂ] HeatState1D)
    (bd1a bd1b : Fin n_d1 → ℝ)
    (ω : ExosystemFrequencies q)
    (x0 : HeatState1D) (z1_0 : InternalModelSpace 1 q) (xhat_0 : HeatState1D)
    (w_dist : ℝ → EuclideanSpace ℂ (Fin n_d0 ⊕ Fin n_d1))
    (y_ref : ℝ → EuclideanSpace ℂ (Fin 1))
    (hw : MemL2Loc w_dist) (hyref : MemL2Loc y_ref) :
    let plant := heatPlant1D a b hab ba bb ca cb bd0 bd1a bd1b
    let stab := heatFeedbackStabilizable1D a b hab hba hca hα hα_lt
    let K1 := K1Op stab ω
    let ctrl := observerController plant stab ω K1
    let cl := observerClosedLoop plant stab ω K1
    ¬ IsExponentiallyStable plant.semigroup ∧
      NoTransmissionZeros stab ω ∧
      SolvesRORP plant ctrl cl ω ∧
      ∃ (x : ℝ → HeatState1D) (z1 : ℝ → InternalModelSpace 1 q) (xhat : ℝ → HeatState1D)
        (y yhat : ℝ → EuclideanSpace ℂ (Fin 1)),
        let u := fun t ↦ K1 (z1 t) + K2Op stab ω K1 (xhat t)
        let e := fun t ↦ y t - y_ref t
        plant.IsPlantTrajectory x0 u w_dist x y ∧
          ctrl.IsControllerTrajectory (WithLp.toLp 2 (z1_0, xhat_0)) e
            (fun t ↦ WithLp.toLp 2 (z1 t, xhat t)) ∧
          ContinuousOn z1 (Ici 0) ∧ z1 0 = z1_0 ∧
          ContinuousOn xhat (Ici 0) ∧ xhat 0 = xhat_0 ∧
          (∀ t : ℝ, 0 ≤ t →
            z1 t - z1_0 = ∫ s in Ioc 0 t, (G1Op ω 1 (z1 s) + G2Op 1 q (e s))) ∧
          ∀ (t : ℝ) (phi : plant.generator.adjoint.domain), 0 ≤ t →
            ⟪xhat t - xhat_0, (phi : HeatState1D)⟫_ℂ =
              ∫ s in Ioc 0 t,
                (⟪xhat s, plant.generator.adjoint phi⟫_ℂ +
                  ⟪u s, plant.controlAdj phi⟫_ℂ +
                  ⟪stab.L (yhat s - e s), (phi : HeatState1D)⟫_ℂ) := by
  intro plant stab K1 ctrl cl
  have hunstab := (heatNeumannModel1D a b hab hba hca bd0 bd1a bd1b).not_isExponentiallyStable
  have htz := heatNoTransmissionZeros1D a b hab hba hca hα hα_lt h0_pos hnonneg ω
  obtain ⟨hsolves, x, z1, xhat, y, yhat, hplant, hctrl, _, _, _, hz1_cont, hz1_0, hxhat_cont,
    hxhat_0, _, hz1_ode, hobs_weak⟩ :=
    observerBasedController_K1Op_main plant stab ω htz x0 z1_0 xhat_0 w_dist y_ref hw hyref
  exact ⟨hunstab, htz, hsolves, x, z1, xhat, y, yhat, hplant, hctrl, hz1_cont, hz1_0,
    hxhat_cont, hxhat_0, hz1_ode, hobs_weak⟩

/-- Specialization of `heatObserverBasedController1D_main` to symmetric co-located boundary weights
($b_a = b_b = b_0 \neq 0$, $c_a = c_b = c_0 \neq 0$, $b_0 c_0 > 0$,
such as $b \equiv 1, c \equiv 1$),
where `NoTransmissionZeros` and `SolvesRORP` hold unconditionally for every exosystem. -/
theorem heatObserverBasedController1D_symmetric_main (a b : ℝ) (hab : a < b) {b0 c0 α : ℝ}
    (hb0 : b0 ≠ 0) (hc0 : c0 ≠ 0) (hbc0 : 0 < b0 * c0) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2)
    {n_d0 n_d1 q : ℕ}
    (bd0 : EuclideanSpace ℂ (Fin n_d0) →L[ℂ] HeatState1D)
    (bd1a bd1b : Fin n_d1 → ℝ)
    (ω : ExosystemFrequencies q)
    (x0 : HeatState1D) (z1_0 : InternalModelSpace 1 q) (xhat_0 : HeatState1D)
    (w_dist : ℝ → EuclideanSpace ℂ (Fin n_d0 ⊕ Fin n_d1))
    (y_ref : ℝ → EuclideanSpace ℂ (Fin 1))
    (hw : MemL2Loc w_dist) (hyref : MemL2Loc y_ref) :
    let plant := heatPlant1D a b hab b0 b0 c0 c0 bd0 bd1a bd1b
    let stab := heatFeedbackStabilizable1D a b hab (fun h : b0 + b0 = 0 ↦ hb0 (by linarith))
      (fun h : c0 + c0 = 0 ↦ hc0 (by linarith)) hα hα_lt
    let K1 := K1Op stab ω
    let ctrl := observerController plant stab ω K1
    let cl := observerClosedLoop plant stab ω K1
    ¬ IsExponentiallyStable plant.semigroup ∧
      NoTransmissionZeros stab ω ∧
      SolvesRORP plant ctrl cl ω ∧
      ∃ (x : ℝ → HeatState1D) (z1 : ℝ → InternalModelSpace 1 q) (xhat : ℝ → HeatState1D)
        (y yhat : ℝ → EuclideanSpace ℂ (Fin 1)),
        let u := fun t ↦ K1 (z1 t) + K2Op stab ω K1 (xhat t)
        let e := fun t ↦ y t - y_ref t
        plant.IsPlantTrajectory x0 u w_dist x y ∧
          ctrl.IsControllerTrajectory (WithLp.toLp 2 (z1_0, xhat_0)) e
            (fun t ↦ WithLp.toLp 2 (z1 t, xhat t)) ∧
          ContinuousOn z1 (Ici 0) ∧ z1 0 = z1_0 ∧
          ContinuousOn xhat (Ici 0) ∧ xhat 0 = xhat_0 ∧
          (∀ t : ℝ, 0 ≤ t →
            z1 t - z1_0 = ∫ s in Ioc 0 t, (G1Op ω 1 (z1 s) + G2Op 1 q (e s))) ∧
          ∀ (t : ℝ) (phi : plant.generator.adjoint.domain), 0 ≤ t →
            ⟪xhat t - xhat_0, (phi : HeatState1D)⟫_ℂ =
              ∫ s in Ioc 0 t,
                (⟪xhat s, plant.generator.adjoint phi⟫_ℂ +
                  ⟪u s, plant.controlAdj phi⟫_ℂ +
                  ⟪stab.L (yhat s - e s), (phi : HeatState1D)⟫_ℂ) := by
  have hba : b0 + b0 ≠ 0 := fun h ↦ hb0 (by linarith)
  have hca : c0 + c0 ≠ 0 := fun h ↦ hc0 (by linarith)
  have h0_pos : 0 < dirichletObsWeight a b c0 c0 0 * neumannControlWeight a b b0 b0 0 := by
    rw [dirichletObsWeight_zero hab, neumannControlWeight_zero hab]
    have hsqrt : 0 < (Real.sqrt (b - a))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hab))
    have hmul : (c0 + c0) * (Real.sqrt (b - a))⁻¹ * ((b0 + b0) * (Real.sqrt (b - a))⁻¹) =
        4 * (b0 * c0) * ((Real.sqrt (b - a))⁻¹) ^ 2 := by ring
    rw [hmul]; positivity
  have hnonneg : ∀ k : ℕ, k ≠ 0 →
      0 ≤ dirichletObsWeight a b c0 c0 k * neumannControlWeight a b b0 b0 k := by
    intro k hk
    simp only [dirichletObsWeight_def, neumannControlWeight_def, neumannEigenfunction_left,
      neumannEigenfunction_right hab, hk, ↓reduceIte]
    have hmul : (c0 * Real.sqrt (2 / (b - a)) + c0 * (Real.sqrt (2 / (b - a)) * (-1 : ℝ) ^ k)) *
        (b0 * Real.sqrt (2 / (b - a)) + b0 * (Real.sqrt (2 / (b - a)) * (-1 : ℝ) ^ k)) =
        (b0 * c0) * (Real.sqrt (2 / (b - a)) * (1 + (-1 : ℝ) ^ k)) ^ 2 := by ring
    rw [hmul]; exact mul_nonneg hbc0.le (sq_nonneg _)
  exact heatObserverBasedController1D_main a b hab hba hca hα hα_lt h0_pos hnonneg
    bd0 bd1a bd1b ω x0 z1_0 xhat_0 w_dist y_ref hw hyref

/-- Exponential $L^2$ sinusoidal tracking and boundary/distributed disturbance rejection for the
1D Neumann heat equation on $(a, b)$ (`lines 799–800`). -/
theorem heatObserverBasedController1D_symmetric_sinusoidal (a b : ℝ) (hab : a < b) {b0 c0 α : ℝ}
    (hb0 : b0 ≠ 0) (hc0 : c0 ≠ 0) (hbc0 : 0 < b0 * c0) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2)
    {n_d0 n_d1 q : ℕ}
    (bd0 : EuclideanSpace ℂ (Fin n_d0) →L[ℂ] HeatState1D)
    (bd1a bd1b : Fin n_d1 → ℝ)
    (ω : ExosystemFrequencies q)
    (x0 : HeatState1D) (z1_0 : InternalModelSpace 1 q) (xhat_0 : HeatState1D)
    (amp_ref : Fin (q + 1) → EuclideanSpace ℂ (Fin 1))
    (amp_dist : Fin (q + 1) → EuclideanSpace ℂ (Fin n_d0 ⊕ Fin n_d1))
    (θ φ : Fin (q + 1) → ℝ) :
    let plant := heatPlant1D a b hab b0 b0 c0 c0 bd0 bd1a bd1b
    let stab := heatFeedbackStabilizable1D a b hab (fun h : b0 + b0 = 0 ↦ hb0 (by linarith))
      (fun h : c0 + c0 = 0 ↦ hc0 (by linarith)) hα hα_lt
    let K1 := K1Op stab ω
    ∃ β_dec : ℝ, 0 < β_dec ∧
      let y_ref := sinusoidalSignal ω amp_ref θ
      let w_dist := sinusoidalSignal ω amp_dist φ
      ∀ (x : ℝ → HeatState1D) (z1 : ℝ → InternalModelSpace 1 q) (xhat : ℝ → HeatState1D)
        (y : ℝ → EuclideanSpace ℂ (Fin 1)),
        plant.IsPlantTrajectory x0 (fun t ↦ K1 (z1 t) + K2Op stab ω K1 (xhat t)) w_dist x y →
        (observerController plant stab ω K1).IsControllerTrajectory
          (WithLp.toLp 2 (z1_0, xhat_0))
          (fun t ↦ y t - y_ref t) (fun t ↦ WithLp.toLp 2 (z1 t, xhat t)) →
        MemExpWeightedL2 β_dec (fun t ↦ y t - y_ref t) :=
  observerBasedController_K1Op_sinusoidal
    (heatPlant1D a b hab b0 b0 c0 c0 bd0 bd1a bd1b)
    (heatFeedbackStabilizable1D a b hab (fun h : b0 + b0 = 0 ↦ hb0 (by linarith))
      (fun h : c0 + c0 = 0 ↦ hc0 (by linarith)) hα hα_lt)
    ω (heatNoTransmissionZeros1D_symmetric a b hab hb0 hc0 hbc0 hα hα_lt ω)
    x0 z1_0 xhat_0 amp_ref amp_dist θ φ

end Papers.arxiv_2203_09871
