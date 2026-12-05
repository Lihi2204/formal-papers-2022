module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Pasiecznik, Simone Servadio, Richard
   Linares, "A Lambert's Problem Solution via the Koopman Operator with Orthogonal Polynomials",
   arXiv:2212.01390 (v1), https://arxiv.org/abs/2212.01390. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01390.KoopmanGalerkin
public import Papers.arxiv_2212_01390.OrbitalElements

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Unperturbed Two-Body Koopman Eigenfunctions and Kepler Conic Equivalence

Formalizes the unperturbed (`J₂ = 0`) two-body dynamics in Arnas–Linares orbital elements from
Sections 2 and 3.1 of Pasiecznik, Servadio, and Linares (*A Lambert's Problem Solution via the
Koopman Operator with Orthogonal Polynomials*, `arXiv:2212.01390v1`):
1. Specialization of `j2OrbitalVectorField J₂` at `J₂ = 0` to the linear harmonic-oscillator
   system `dΛ/dθ = -η`, `dη/dθ = Λ`, `ds/dθ = γ`, `dγ/dθ = -s`, `dκ/dθ = dβ/dθ = dχ/dθ = dρ/dθ = 0`,
   its matrix-vector form `M₀ *ᵥ y.toVec`, and the closed-form flow `unperturbedOrbitalFlow`
   satisfying `Dynamics.Semigroup.IsSemiflow`, `IsAutonomousOdeSol`, matrix-exponential equivalence
   `exp(θ • M₀) *ᵥ y₀.toVec`, algebraic conservation laws, and `2π N` periodicity.
2. Complete complex Koopman eigenfunction spectrum: `Λ ± iη` (eigenvalues `±i`), `s ± iγ`
   (eigenvalues `∓i`), invariant coordinates `κ, β, χ, ρ` (eigenvalue `0`), general polynomial
   eigenfunctions `koopmanEigPoly a b c d` (eigenvalues `i (a - b - c + d)`), bridge to
   `Dynamics.Semigroup.IsKoopmanGenEigenfunction`, and exact modal superpositions for all four
   oscillatory elements `Λ, η, s, γ`.
3. Direct bridge from physical spherical `J₂ = 0` Hamilton trajectories
   (`IsSphericalJ2HamiltonTraj μ Rₑ 0 q`) to `unperturbedOrbitalFlow` (both the six core elements
   under `0 < p_θ` and all eight elements on the `p_φ > 0, p_λ > 0, |p_λ| < p_θ` chart), plus
   derivation of the exact classical Kepler conic radial law
   `r(θ) = (p_θ² / μ) / (1 + (Λ₀/κ₀) cos θ - (η₀/κ₀) sin θ)`.

## Main declarations

- `Papers.arxiv_2212_01390.unperturbedOrbitalVectorField`,
  `Papers.arxiv_2212_01390.unperturbedSystemMatrix`,
  `Papers.arxiv_2212_01390.unperturbedOrbitalVectorField_eq_mulVec`.
- `Papers.arxiv_2212_01390.unperturbedOrbitalFlow`,
  `Papers.arxiv_2212_01390.isSemiflow_unperturbedOrbitalFlow`,
  `Papers.arxiv_2212_01390.hasDerivAt_unperturbedOrbitalFlow`,
  `Papers.arxiv_2212_01390.isAutonomousOdeSol_unperturbedOrbitalFlow`,
  `Papers.arxiv_2212_01390.unperturbedOrbitalFlow_eq_exp_mulVec`,
  `Papers.arxiv_2212_01390.unperturbedOrbitalFlow_two_pi_mul_nat`,
  `Papers.arxiv_2212_01390.unperturbedOrbitalFlow_s_sq_add_gamma_sq_add_rho_sq`,
  `Papers.arxiv_2212_01390.unperturbedOrbitalFlow_chi_mul_s_sq_add_gamma_sq`.
- `Papers.arxiv_2212_01390.koopmanEigLamPlus`,
  `Papers.arxiv_2212_01390.koopmanEigLamMinus`,
  `Papers.arxiv_2212_01390.koopmanEigSPlus`,
  `Papers.arxiv_2212_01390.koopmanEigSMinus`,
  `Papers.arxiv_2212_01390.koopmanEigPoly`,
  `Papers.arxiv_2212_01390.isComplexKoopmanEigenfunction_constCoord`,
  `Papers.arxiv_2212_01390.isComplexKoopmanEigenfunction_koopmanEigPoly`,
  `Papers.arxiv_2212_01390.isKoopmanGenEigenfunction_unperturbedOrbitalFlow`,
  `Papers.arxiv_2212_01390.lamElem_eq_modal_superposition`,
  `Papers.arxiv_2212_01390.eta_eq_modal_superposition`,
  `Papers.arxiv_2212_01390.s_eq_modal_superposition`,
  `Papers.arxiv_2212_01390.gamma_eq_modal_superposition`,
  `Papers.arxiv_2212_01390.unperturbedEigVals`,
  `Papers.arxiv_2212_01390.unperturbedLeftEigMatrix`,
  `Papers.arxiv_2212_01390.unperturbedModeMatrix`,
  `Papers.arxiv_2212_01390.unperturbedOrbitalFlow_eq_koopmanStateTransitionMapC`.
- `Papers.arxiv_2212_01390.kepler_conic_radius_of_unperturbedOrbitalFlow`,
  `toArnasLinares_core_eq_unperturbedOrbitalFlow_of_isSphericalJ2HamiltonTraj_zero`,
  `toArnasLinares_eq_unperturbedOrbitalFlow_of_isSphericalJ2HamiltonTraj_zero_on`,
  `Papers.arxiv_2212_01390.kepler_conic_radius_of_isSphericalJ2HamiltonTraj_zero`,
  `Papers.arxiv_2212_01390.toArnasLinares_eq_unperturbedOrbitalFlow_inclinedCircular_witness`,
  `Papers.arxiv_2212_01390.hasDerivAt_toArnasLinares_inclinedCircular_witness`.

## Source correspondence

- `main.tex` (Sections 2, 3, and 3.1):
  - Eq. (25) with `J₂ = 0` (line 297): `unperturbedOrbitalVectorField`, `unperturbedSystemMatrix`,
    `unperturbedOrbitalFlow`, `hasDerivAt_unperturbedOrbitalFlow`,
    `unperturbedOrbitalFlow_eq_exp_mulVec`.
  - Eqs. (4)–(5), (15)–(16), (20) applied to two-body element dynamics: `koopmanEigLamPlus`,
    `koopmanEigLamMinus`, `koopmanEigSPlus`, `koopmanEigSMinus`,
    `isComplexKoopmanEigenfunction_constCoord`, `koopmanEigPoly`,
    `isComplexKoopmanEigenfunction_koopmanEigPoly`, `lamElem_eq_modal_superposition`,
    `eta_eq_modal_superposition`, `s_eq_modal_superposition`, `gamma_eq_modal_superposition`,
    `unperturbedOrbitalFlow_eq_koopmanStateTransitionMapC`.
  - Spherical Hamiltonian trajectory bridge & Kepler conic radial law (Section 3.1):
    `toArnasLinares_eq_unperturbedOrbitalFlow_of_isSphericalJ2HamiltonTraj_zero_on`,
    `kepler_conic_radius_of_unperturbedOrbitalFlow`,
    `kepler_conic_radius_of_isSphericalJ2HamiltonTraj_zero`,
    `unperturbedOrbitalFlow_two_pi_mul_nat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_01390

open scoped Matrix

/-! ### 1. Unperturbed Two-Body Linear Vector Field, ODE, and Flow -/

/-- Unperturbed (`J₂ = 0`) orbital element vector field (Section 3, line 297). -/
noncomputable def unperturbedOrbitalVectorField (y : ArnasLinaresElements) : ArnasLinaresElements :=
  j2OrbitalVectorField 0 y

@[simp]
theorem unperturbedOrbitalVectorField_lamElem (y : ArnasLinaresElements) :
    (unperturbedOrbitalVectorField y).lamElem = -y.eta := by
  simp [unperturbedOrbitalVectorField]

@[simp]
theorem unperturbedOrbitalVectorField_eta (y : ArnasLinaresElements) :
    (unperturbedOrbitalVectorField y).eta = y.lamElem := by
  simp [unperturbedOrbitalVectorField]

@[simp]
theorem unperturbedOrbitalVectorField_s (y : ArnasLinaresElements) :
    (unperturbedOrbitalVectorField y).s = y.gamma := by
  simp [unperturbedOrbitalVectorField]

@[simp]
theorem unperturbedOrbitalVectorField_gamma (y : ArnasLinaresElements) :
    (unperturbedOrbitalVectorField y).gamma = -y.s := by
  simp [unperturbedOrbitalVectorField]

@[simp]
theorem unperturbedOrbitalVectorField_kappa (y : ArnasLinaresElements) :
    (unperturbedOrbitalVectorField y).kappa = 0 := by
  simp [unperturbedOrbitalVectorField]

@[simp]
theorem unperturbedOrbitalVectorField_beta (y : ArnasLinaresElements) :
    (unperturbedOrbitalVectorField y).beta = 0 := by
  simp [unperturbedOrbitalVectorField]

@[simp]
theorem unperturbedOrbitalVectorField_chi (y : ArnasLinaresElements) :
    (unperturbedOrbitalVectorField y).chi = 0 := by
  simp [unperturbedOrbitalVectorField]

@[simp]
theorem unperturbedOrbitalVectorField_rho (y : ArnasLinaresElements) :
    (unperturbedOrbitalVectorField y).rho = 0 := by
  simp [unperturbedOrbitalVectorField]

/-- Constant `8 × 8` generator matrix `M₀` for the unperturbed two-body orbital element system. -/
def unperturbedSystemMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -1
    else if i = 1 ∧ j = 0 then 1
    else if i = 2 ∧ j = 3 then 1
    else if i = 3 ∧ j = 2 then -1
    else 0

/-- Matrix-vector form `(f₀(y)).toVec = M₀ *ᵥ y.toVec` of the unperturbed two-body dynamics. -/
theorem unperturbedOrbitalVectorField_eq_mulVec (y : ArnasLinaresElements) :
    (unperturbedOrbitalVectorField y).toVec = unperturbedSystemMatrix.mulVec y.toVec := by
  ext i
  fin_cases i <;>
    simp [unperturbedSystemMatrix, Matrix.mulVec, dotProduct]

/-- Unperturbed vector field on coordinate space `Fin 8 → ℝ`. -/
noncomputable def unperturbedVecField (v : Fin 8 → ℝ) : Fin 8 → ℝ :=
  (unperturbedOrbitalVectorField (ArnasLinaresElements.ofVec v)).toVec

/-- Matrix-vector form `unperturbedVecField v = M₀ *ᵥ v` on coordinate space `Fin 8 → ℝ`. -/
theorem unperturbedVecField_eq_mulVec (v : Fin 8 → ℝ) :
    unperturbedVecField v = unperturbedSystemMatrix.mulVec v := by
  rw [unperturbedVecField, unperturbedOrbitalVectorField_eq_mulVec,
    ArnasLinaresElements.toVec_ofVec]

/-- Closed-form evolution `Φ_unpert(θ, y₀)` of the unperturbed two-body orbital elements as a
function of true anomaly `θ`. -/
noncomputable def unperturbedOrbitalFlow (θ : ℝ) (y₀ : ArnasLinaresElements) :
    ArnasLinaresElements where
  lamElem := y₀.lamElem * Real.cos θ - y₀.eta * Real.sin θ
  eta := y₀.lamElem * Real.sin θ + y₀.eta * Real.cos θ
  s := y₀.s * Real.cos θ + y₀.gamma * Real.sin θ
  gamma := -y₀.s * Real.sin θ + y₀.gamma * Real.cos θ
  kappa := y₀.kappa
  beta := y₀.beta
  chi := y₀.chi
  rho := y₀.rho

@[simp]
theorem unperturbedOrbitalFlow_zero (y₀ : ArnasLinaresElements) :
    unperturbedOrbitalFlow 0 y₀ = y₀ := by
  ext <;> simp [unperturbedOrbitalFlow]

/-- Group law `Φ_unpert(θ₁ + θ₂, y₀) = Φ_unpert(θ₁, Φ_unpert(θ₂, y₀))` for all `θ₁, θ₂ : ℝ`. -/
theorem unperturbedOrbitalFlow_add (θ₁ θ₂ : ℝ) (y₀ : ArnasLinaresElements) :
    unperturbedOrbitalFlow (θ₁ + θ₂) y₀ =
      unperturbedOrbitalFlow θ₁ (unperturbedOrbitalFlow θ₂ y₀) := by
  ext <;> simp only [unperturbedOrbitalFlow, Real.cos_add, Real.sin_add] <;> ring

/-- Bridge to `Dynamics.Semigroup.IsSemiflow`: `unperturbedOrbitalFlow` is a semiflow on
`ArnasLinaresElements`. -/
theorem isSemiflow_unperturbedOrbitalFlow :
    Dynamics.Semigroup.IsSemiflow unperturbedOrbitalFlow :=
  ⟨unperturbedOrbitalFlow_zero, fun {θ₁ θ₂} _ _ y₀ ↦ unperturbedOrbitalFlow_add θ₁ θ₂ y₀⟩

/-- `2π N`-periodicity of the unperturbed two-body flow in true anomaly (for `N : ℕ` complete
orbital revolutions). -/
theorem unperturbedOrbitalFlow_two_pi_mul_nat (N : ℕ) (y₀ : ArnasLinaresElements) :
    unperturbedOrbitalFlow (2 * Real.pi * (N : ℝ)) y₀ = y₀ := by
  have hcos : Real.cos (2 * Real.pi * (N : ℝ)) = 1 := by
    simpa [mul_comm] using Real.cos_nat_mul_two_pi N
  have hsin : Real.sin (2 * Real.pi * (N : ℝ)) = 0 := by
    simpa [mul_comm] using Real.sin_add_nat_mul_two_pi 0 N
  ext <;> simp [unperturbedOrbitalFlow, hcos, hsin]

/-- Exact ODE verification: for every initial state `y₀`, the curve
`θ ↦ (unperturbedOrbitalFlow θ y₀).toVec` solves the unperturbed two-body differential equation. -/
theorem hasDerivAt_unperturbedOrbitalFlow (y₀ : ArnasLinaresElements) (θ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (unperturbedOrbitalFlow u y₀).toVec)
      (unperturbedOrbitalVectorField (unperturbedOrbitalFlow θ y₀)).toVec θ := by
  have h0 : HasDerivAt (fun u : ℝ ↦ (unperturbedOrbitalFlow u y₀).toVec 0)
      ((unperturbedOrbitalVectorField (unperturbedOrbitalFlow θ y₀)).toVec 0) θ := by
    simp only [ArnasLinaresElements.toVec_zero, unperturbedOrbitalVectorField_lamElem,
      unperturbedOrbitalFlow]
    have h := ((Real.hasDerivAt_cos θ).const_mul y₀.lamElem).sub
      ((Real.hasDerivAt_sin θ).const_mul y₀.eta)
    convert h using 1; ring
  have h1 : HasDerivAt (fun u : ℝ ↦ (unperturbedOrbitalFlow u y₀).toVec 1)
      ((unperturbedOrbitalVectorField (unperturbedOrbitalFlow θ y₀)).toVec 1) θ := by
    simp only [ArnasLinaresElements.toVec_one, unperturbedOrbitalVectorField_eta,
      unperturbedOrbitalFlow]
    have h := ((Real.hasDerivAt_sin θ).const_mul y₀.lamElem).add
      ((Real.hasDerivAt_cos θ).const_mul y₀.eta)
    convert h using 1; ring
  have h2 : HasDerivAt (fun u : ℝ ↦ (unperturbedOrbitalFlow u y₀).toVec 2)
      ((unperturbedOrbitalVectorField (unperturbedOrbitalFlow θ y₀)).toVec 2) θ := by
    simp only [ArnasLinaresElements.toVec_two, unperturbedOrbitalVectorField_s,
      unperturbedOrbitalFlow]
    have h := ((Real.hasDerivAt_cos θ).const_mul y₀.s).add
      ((Real.hasDerivAt_sin θ).const_mul y₀.gamma)
    convert h using 1; ring
  have h3 : HasDerivAt (fun u : ℝ ↦ (unperturbedOrbitalFlow u y₀).toVec 3)
      ((unperturbedOrbitalVectorField (unperturbedOrbitalFlow θ y₀)).toVec 3) θ := by
    simp only [ArnasLinaresElements.toVec_three, unperturbedOrbitalVectorField_gamma,
      unperturbedOrbitalFlow]
    have h := ((Real.hasDerivAt_sin θ).const_mul (-y₀.s)).add
      ((Real.hasDerivAt_cos θ).const_mul y₀.gamma)
    convert h using 1; ring
  have h4 : HasDerivAt (fun u : ℝ ↦ (unperturbedOrbitalFlow u y₀).toVec 4)
      ((unperturbedOrbitalVectorField (unperturbedOrbitalFlow θ y₀)).toVec 4) θ := by
    simpa [unperturbedOrbitalFlow] using hasDerivAt_const θ y₀.kappa
  have h5 : HasDerivAt (fun u : ℝ ↦ (unperturbedOrbitalFlow u y₀).toVec 5)
      ((unperturbedOrbitalVectorField (unperturbedOrbitalFlow θ y₀)).toVec 5) θ := by
    simpa [unperturbedOrbitalFlow] using hasDerivAt_const θ y₀.beta
  have h6 : HasDerivAt (fun u : ℝ ↦ (unperturbedOrbitalFlow u y₀).toVec 6)
      ((unperturbedOrbitalVectorField (unperturbedOrbitalFlow θ y₀)).toVec 6) θ := by
    simpa [unperturbedOrbitalFlow] using hasDerivAt_const θ y₀.chi
  have h7 : HasDerivAt (fun u : ℝ ↦ (unperturbedOrbitalFlow u y₀).toVec 7)
      ((unperturbedOrbitalVectorField (unperturbedOrbitalFlow θ y₀)).toVec 7) θ := by
    simpa [unperturbedOrbitalFlow] using hasDerivAt_const θ y₀.rho
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> assumption

/-- Autonomous ODE bridge: for every initial state `y₀`, `θ ↦ (unperturbedOrbitalFlow θ y₀).toVec`
is an `IsAutonomousOdeSol` of `unperturbedVecField`. -/
theorem isAutonomousOdeSol_unperturbedOrbitalFlow (y₀ : ArnasLinaresElements) :
    IsAutonomousOdeSol unperturbedVecField (fun θ ↦ (unperturbedOrbitalFlow θ y₀).toVec) := by
  intro θ
  simpa only [unperturbedVecField, ArnasLinaresElements.ofVec_toVec] using
    hasDerivAt_unperturbedOrbitalFlow y₀ θ

/-- Matrix-exponential equivalence: `(unperturbedOrbitalFlow θ y₀).toVec = exp(θ • M₀) *ᵥ y₀.toVec`
for all `θ : ℝ` and initial states `y₀`. -/
theorem unperturbedOrbitalFlow_eq_exp_mulVec (θ : ℝ) (y₀ : ArnasLinaresElements) :
    (unperturbedOrbitalFlow θ y₀).toVec =
      NormedSpace.exp (θ • unperturbedSystemMatrix) *ᵥ y₀.toVec := by
  have hw : ∀ s : ℝ, HasDerivAt (fun u ↦ (unperturbedOrbitalFlow u y₀).toVec)
      (unperturbedSystemMatrix *ᵥ (unperturbedOrbitalFlow s y₀).toVec) s := fun s ↦ by
    rw [← unperturbedOrbitalVectorField_eq_mulVec]
    exact hasDerivAt_unperturbedOrbitalFlow y₀ s
  have hexp := Dynamics.eq_exp_smul_mulVec_of_hasDerivAt hw θ 0
  simpa only [sub_zero, unperturbedOrbitalFlow_zero] using hexp

/-- Conservation of `s² + γ² + ρ²` along `unperturbedOrbitalFlow`. -/
theorem unperturbedOrbitalFlow_s_sq_add_gamma_sq_add_rho_sq (θ : ℝ) (y₀ : ArnasLinaresElements) :
    let y := unperturbedOrbitalFlow θ y₀
    y.s ^ 2 + y.gamma ^ 2 + y.rho ^ 2 = y₀.s ^ 2 + y₀.gamma ^ 2 + y₀.rho ^ 2 := by
  dsimp only [unperturbedOrbitalFlow]
  have halg : (y₀.s * Real.cos θ + y₀.gamma * Real.sin θ) ^ 2 +
      (-y₀.s * Real.sin θ + y₀.gamma * Real.cos θ) ^ 2 =
      (y₀.s ^ 2 + y₀.gamma ^ 2) * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
  rw [halg, Real.cos_sq_add_sin_sq, mul_one]

/-- Conservation of the constraint quantity `χ (s² + γ²) - ρ κ³` along `unperturbedOrbitalFlow`. -/
theorem unperturbedOrbitalFlow_chi_mul_s_sq_add_gamma_sq (θ : ℝ) (y₀ : ArnasLinaresElements) :
    let y := unperturbedOrbitalFlow θ y₀
    y.chi * (y.s ^ 2 + y.gamma ^ 2) - y.rho * y.kappa ^ 3 =
      y₀.chi * (y₀.s ^ 2 + y₀.gamma ^ 2) - y₀.rho * y₀.kappa ^ 3 := by
  dsimp only [unperturbedOrbitalFlow]
  have halg : (y₀.s * Real.cos θ + y₀.gamma * Real.sin θ) ^ 2 +
      (-y₀.s * Real.sin θ + y₀.gamma * Real.cos θ) ^ 2 =
      (y₀.s ^ 2 + y₀.gamma ^ 2) * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
  rw [halg, Real.cos_sq_add_sin_sq, mul_one]

/-! ### 2. Complex Koopman Eigenfunctions, Semigroup Bridge, and Modal Superposition -/

/-- Complex Koopman eigenfunction `φ₁(v) = Λ + i η` with eigenvalue `+i`. -/
noncomputable def koopmanEigLamPlus (v : Fin 8 → ℝ) : ℂ :=
  (v 0 : ℂ) + Complex.I * (v 1 : ℂ)

/-- Complex Koopman eigenfunction `φ₂(v) = Λ - i η` with eigenvalue `-i`. -/
noncomputable def koopmanEigLamMinus (v : Fin 8 → ℝ) : ℂ :=
  (v 0 : ℂ) - Complex.I * (v 1 : ℂ)

/-- Complex Koopman eigenfunction `φ₃(v) = s + i γ` with eigenvalue `-i`. -/
noncomputable def koopmanEigSPlus (v : Fin 8 → ℝ) : ℂ :=
  (v 2 : ℂ) + Complex.I * (v 3 : ℂ)

/-- Complex Koopman eigenfunction `φ₄(v) = s - i γ` with eigenvalue `+i`. -/
noncomputable def koopmanEigSMinus (v : Fin 8 → ℝ) : ℂ :=
  (v 2 : ℂ) - Complex.I * (v 3 : ℂ)

private lemma hasFDerivAt_coordComplex (k : Fin 8) (v : Fin 8 → ℝ) :
    HasFDerivAt (fun w : Fin 8 → ℝ ↦ (w k : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) k)) v :=
  Complex.ofRealCLM.hasFDerivAt.comp v
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) k).hasFDerivAt

private lemma differentiable_coordComplex (k : Fin 8) :
    Differentiable ℝ (fun v : Fin 8 → ℝ ↦ (v k : ℂ)) :=
  fun v ↦ (hasFDerivAt_coordComplex k v).differentiableAt

theorem differentiable_koopmanEigLamPlus : Differentiable ℝ koopmanEigLamPlus := fun v ↦
  ((hasFDerivAt_coordComplex 0 v).add
    ((hasFDerivAt_coordComplex 1 v).const_mul Complex.I)).differentiableAt

theorem differentiable_koopmanEigLamMinus : Differentiable ℝ koopmanEigLamMinus := fun v ↦
  ((hasFDerivAt_coordComplex 0 v).sub
    ((hasFDerivAt_coordComplex 1 v).const_mul Complex.I)).differentiableAt

theorem differentiable_koopmanEigSPlus : Differentiable ℝ koopmanEigSPlus := fun v ↦
  ((hasFDerivAt_coordComplex 2 v).add
    ((hasFDerivAt_coordComplex 3 v).const_mul Complex.I)).differentiableAt

theorem differentiable_koopmanEigSMinus : Differentiable ℝ koopmanEigSMinus := fun v ↦
  ((hasFDerivAt_coordComplex 2 v).sub
    ((hasFDerivAt_coordComplex 3 v).const_mul Complex.I)).differentiableAt

/-- `Λ + i η` is an exact Koopman eigenfunction of the unperturbed dynamics with eigenvalue `+i`. -/
theorem isComplexKoopmanEigenfunction_koopmanEigLamPlus :
    IsComplexKoopmanEigenfunction unperturbedVecField koopmanEigLamPlus Complex.I := by
  intro v
  have hd : HasFDerivAt koopmanEigLamPlus
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 0)) +
        Complex.I • (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 1))) v :=
    (hasFDerivAt_coordComplex 0 v).add ((hasFDerivAt_coordComplex 1 v).const_mul Complex.I)
  rw [koopmanGenerator_def, hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, koopmanEigLamPlus, unperturbedVecField,
    ArnasLinaresElements.toVec_zero, ArnasLinaresElements.toVec_one,
    unperturbedOrbitalVectorField_lamElem, unperturbedOrbitalVectorField_eta,
    ArnasLinaresElements.ofVec_lamElem, ArnasLinaresElements.ofVec_eta, Complex.ofReal_neg]
  calc
    -(v 1 : ℂ) + Complex.I * (v 0 : ℂ) =
        Complex.I * (v 0 : ℂ) + (Complex.I * Complex.I) * (v 1 : ℂ) := by
      rw [Complex.I_mul_I]; ring
    _ = Complex.I * ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) := by ring

/-- `Λ - i η` is an exact Koopman eigenfunction of the unperturbed dynamics with eigenvalue `-i`. -/
theorem isComplexKoopmanEigenfunction_koopmanEigLamMinus :
    IsComplexKoopmanEigenfunction unperturbedVecField koopmanEigLamMinus (-Complex.I) := by
  intro v
  have hd : HasFDerivAt koopmanEigLamMinus
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 0)) -
        Complex.I • (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 1))) v :=
    (hasFDerivAt_coordComplex 0 v).sub ((hasFDerivAt_coordComplex 1 v).const_mul Complex.I)
  rw [koopmanGenerator_def, hd.fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, koopmanEigLamMinus, unperturbedVecField,
    ArnasLinaresElements.toVec_zero, ArnasLinaresElements.toVec_one,
    unperturbedOrbitalVectorField_lamElem, unperturbedOrbitalVectorField_eta,
    ArnasLinaresElements.ofVec_lamElem, ArnasLinaresElements.ofVec_eta, Complex.ofReal_neg]
  calc
    -(v 1 : ℂ) - Complex.I * (v 0 : ℂ) =
        -Complex.I * (v 0 : ℂ) + (Complex.I * Complex.I) * (v 1 : ℂ) := by
      rw [Complex.I_mul_I]; ring
    _ = -Complex.I * ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) := by ring

/-- `s + i γ` is an exact Koopman eigenfunction of the unperturbed dynamics with eigenvalue `-i`. -/
theorem isComplexKoopmanEigenfunction_koopmanEigSPlus :
    IsComplexKoopmanEigenfunction unperturbedVecField koopmanEigSPlus (-Complex.I) := by
  intro v
  have hd : HasFDerivAt koopmanEigSPlus
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 2)) +
        Complex.I • (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 3))) v :=
    (hasFDerivAt_coordComplex 2 v).add ((hasFDerivAt_coordComplex 3 v).const_mul Complex.I)
  rw [koopmanGenerator_def, hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, koopmanEigSPlus, unperturbedVecField,
    ArnasLinaresElements.toVec_two, ArnasLinaresElements.toVec_three,
    unperturbedOrbitalVectorField_s, unperturbedOrbitalVectorField_gamma,
    ArnasLinaresElements.ofVec_s, ArnasLinaresElements.ofVec_gamma, Complex.ofReal_neg]
  calc
    (v 3 : ℂ) + Complex.I * -(v 2 : ℂ) =
        -Complex.I * (v 2 : ℂ) - (Complex.I * Complex.I) * (v 3 : ℂ) := by
      rw [Complex.I_mul_I]; ring
    _ = -Complex.I * ((v 2 : ℂ) + Complex.I * (v 3 : ℂ)) := by ring

/-- `s - i γ` is an exact Koopman eigenfunction of the unperturbed dynamics with eigenvalue `+i`. -/
theorem isComplexKoopmanEigenfunction_koopmanEigSMinus :
    IsComplexKoopmanEigenfunction unperturbedVecField koopmanEigSMinus Complex.I := by
  intro v
  have hd : HasFDerivAt koopmanEigSMinus
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 2)) -
        Complex.I • (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 3))) v :=
    (hasFDerivAt_coordComplex 2 v).sub ((hasFDerivAt_coordComplex 3 v).const_mul Complex.I)
  rw [koopmanGenerator_def, hd.fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, koopmanEigSMinus, unperturbedVecField,
    ArnasLinaresElements.toVec_two, ArnasLinaresElements.toVec_three,
    unperturbedOrbitalVectorField_s, unperturbedOrbitalVectorField_gamma,
    ArnasLinaresElements.ofVec_s, ArnasLinaresElements.ofVec_gamma, Complex.ofReal_neg]
  calc
    (v 3 : ℂ) - Complex.I * -(v 2 : ℂ) =
        Complex.I * (v 2 : ℂ) - (Complex.I * Complex.I) * (v 3 : ℂ) := by
      rw [Complex.I_mul_I]; ring
    _ = Complex.I * ((v 2 : ℂ) - Complex.I * (v 3 : ℂ)) := by ring

/-- Invariant coordinate observables `κ, β, χ, ρ` (`k = 4, 5, 6, 7`) are exact Koopman
eigenfunctions of the unperturbed dynamics with eigenvalue `0`. -/
theorem isComplexKoopmanEigenfunction_constCoord (k : Fin 8) (hk : 4 ≤ k.1) :
    IsComplexKoopmanEigenfunction unperturbedVecField (fun v ↦ (v k : ℂ)) 0 := by
  intro v
  rw [koopmanGenerator_def, (hasFDerivAt_coordComplex k v).fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.proj_apply, zero_mul]
  fin_cases k
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · simp [unperturbedVecField]
  · simp [unperturbedVecField]
  · simp [unperturbedVecField]
  · simp [unperturbedVecField]

/-- Higher-order polynomial Koopman eigenfunctions
`Φ_{a,b,c,d}(v) = (Λ + iη)^a (Λ - iη)^b (s + iγ)^c (s - iγ)^d` of the unperturbed dynamics. -/
noncomputable def koopmanEigPoly (a b c d : ℕ) (v : Fin 8 → ℝ) : ℂ :=
  koopmanEigLamPlus v ^ a * koopmanEigLamMinus v ^ b *
    koopmanEigSPlus v ^ c * koopmanEigSMinus v ^ d

theorem differentiable_koopmanEigPoly (a b c d : ℕ) :
    Differentiable ℝ (koopmanEigPoly a b c d) :=
  (((differentiable_koopmanEigLamPlus.pow a).fun_mul
    (differentiable_koopmanEigLamMinus.pow b)).fun_mul
      (differentiable_koopmanEigSPlus.pow c)).fun_mul
        (differentiable_koopmanEigSMinus.pow d)

private lemma koopmanGenerator_mul_complex {f : (Fin 8 → ℝ) → (Fin 8 → ℝ)}
    {g₁ g₂ : (Fin 8 → ℝ) → ℂ} {v : Fin 8 → ℝ}
    (hg₁ : DifferentiableAt ℝ g₁ v) (hg₂ : DifferentiableAt ℝ g₂ v) :
    koopmanGenerator f (fun w ↦ g₁ w * g₂ w) v =
      koopmanGenerator f g₁ v * g₂ v + g₁ v * koopmanGenerator f g₂ v := by
  rw [koopmanGenerator_def, (hg₁.hasFDerivAt.fun_mul hg₂.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, koopmanGenerator_def]
  ring

private lemma isComplexKoopmanEigenfunction_mul {f : (Fin 8 → ℝ) → (Fin 8 → ℝ)}
    {g₁ g₂ : (Fin 8 → ℝ) → ℂ} {lam₁ lam₂ : ℂ}
    (hg₁ : Differentiable ℝ g₁) (hg₂ : Differentiable ℝ g₂)
    (h₁ : IsComplexKoopmanEigenfunction f g₁ lam₁)
    (h₂ : IsComplexKoopmanEigenfunction f g₂ lam₂) :
    IsComplexKoopmanEigenfunction f (fun w ↦ g₁ w * g₂ w) (lam₁ + lam₂) := by
  intro v
  rw [koopmanGenerator_mul_complex (hg₁ v) (hg₂ v), h₁ v, h₂ v]
  ring

private lemma isComplexKoopmanEigenfunction_pow {f : (Fin 8 → ℝ) → (Fin 8 → ℝ)}
    {g : (Fin 8 → ℝ) → ℂ} {lam : ℂ}
    (hg : Differentiable ℝ g) (h : IsComplexKoopmanEigenfunction f g lam) (n : ℕ) :
    IsComplexKoopmanEigenfunction f (fun w ↦ g w ^ n) ((n : ℂ) * lam) := by
  induction n with
  | zero =>
    intro v
    simp only [pow_zero, Nat.cast_zero, zero_mul, koopmanGenerator_def]
    rw [fderiv_const_apply]
    simp
  | succ n ih =>
    have heq : (fun w ↦ g w ^ (n + 1)) = fun w ↦ g w ^ n * g w := by
      ext w; ring
    rw [heq]
    have hmul := isComplexKoopmanEigenfunction_mul (hg.pow n) hg ih h
    convert hmul using 1
    push_cast
    ring

/-- Polynomial Koopman eigenfunctions: `koopmanEigPoly a b c d` is an exact complex Koopman
eigenfunction of `unperturbedVecField` with eigenvalue `i * (a - b - c + d)`. -/
theorem isComplexKoopmanEigenfunction_koopmanEigPoly (a b c d : ℕ) :
    IsComplexKoopmanEigenfunction unperturbedVecField (koopmanEigPoly a b c d)
      (Complex.I * ((a : ℂ) - b - c + d)) := by
  have ha := isComplexKoopmanEigenfunction_pow differentiable_koopmanEigLamPlus
    isComplexKoopmanEigenfunction_koopmanEigLamPlus a
  have hb := isComplexKoopmanEigenfunction_pow differentiable_koopmanEigLamMinus
    isComplexKoopmanEigenfunction_koopmanEigLamMinus b
  have hc := isComplexKoopmanEigenfunction_pow differentiable_koopmanEigSPlus
    isComplexKoopmanEigenfunction_koopmanEigSPlus c
  have hd := isComplexKoopmanEigenfunction_pow differentiable_koopmanEigSMinus
    isComplexKoopmanEigenfunction_koopmanEigSMinus d
  have h1 := isComplexKoopmanEigenfunction_mul
    (differentiable_koopmanEigLamPlus.pow a) (differentiable_koopmanEigLamMinus.pow b) ha hb
  have h2 := isComplexKoopmanEigenfunction_mul
    ((differentiable_koopmanEigLamPlus.pow a).fun_mul (differentiable_koopmanEigLamMinus.pow b))
    (differentiable_koopmanEigSPlus.pow c) h1 hc
  have h3 := isComplexKoopmanEigenfunction_mul
    (((differentiable_koopmanEigLamPlus.pow a).fun_mul
      (differentiable_koopmanEigLamMinus.pow b)).fun_mul (differentiable_koopmanEigSPlus.pow c))
    (differentiable_koopmanEigSMinus.pow d) h2 hd
  have hlam : Complex.I * ((a : ℂ) - b - c + d) =
      (a : ℂ) * Complex.I + (b : ℂ) * -Complex.I +
        (c : ℂ) * -Complex.I + (d : ℂ) * Complex.I := by
    ring
  rw [hlam]
  exact h3

/-- Bridge to `Dynamics.Semigroup.IsSemiflow` on coordinate space `Fin 8 → ℝ`. -/
theorem isSemiflow_unperturbedOrbitalFlow_toVec :
    Dynamics.Semigroup.IsSemiflow
      (fun θ (v : Fin 8 → ℝ) ↦
        (unperturbedOrbitalFlow θ (ArnasLinaresElements.ofVec v)).toVec) := by
  refine ⟨fun v ↦ by simp, fun {θ₁ θ₂} _ _ v ↦ ?_⟩
  simp [unperturbedOrbitalFlow_add]

/-- Bridge from `IsComplexKoopmanEigenfunction unperturbedVecField` to
`Dynamics.Semigroup.IsKoopmanGenEigenfunction` for the unperturbed two-body coordinate flow. -/
theorem isKoopmanGenEigenfunction_unperturbedOrbitalFlow
    {φ : (Fin 8 → ℝ) → ℂ} {lam : ℂ} (hφ_diff : Differentiable ℝ φ)
    (hφ_eig : IsComplexKoopmanEigenfunction unperturbedVecField φ lam) :
    Dynamics.Semigroup.IsKoopmanGenEigenfunction
      (fun θ (v : Fin 8 → ℝ) ↦ (unperturbedOrbitalFlow θ (ArnasLinaresElements.ofVec v)).toVec)
      φ lam :=
  isKoopmanGenEigenfunction_of_isComplexKoopmanEigenfunction
    (fun v ↦ by simp)
    (fun v ↦ isAutonomousOdeSol_unperturbedOrbitalFlow (ArnasLinaresElements.ofVec v))
    hφ_diff hφ_eig

/-- Semigroup generator eigenfunction bridge for `koopmanEigLamPlus` (eigenvalue `+i`). -/
theorem isKoopmanGenEigenfunction_koopmanEigLamPlus :
    Dynamics.Semigroup.IsKoopmanGenEigenfunction
      (fun θ (v : Fin 8 → ℝ) ↦ (unperturbedOrbitalFlow θ (ArnasLinaresElements.ofVec v)).toVec)
      koopmanEigLamPlus Complex.I :=
  isKoopmanGenEigenfunction_unperturbedOrbitalFlow
    differentiable_koopmanEigLamPlus isComplexKoopmanEigenfunction_koopmanEigLamPlus

/-- Semigroup generator eigenfunction bridge for `koopmanEigLamMinus` (eigenvalue `-i`). -/
theorem isKoopmanGenEigenfunction_koopmanEigLamMinus :
    Dynamics.Semigroup.IsKoopmanGenEigenfunction
      (fun θ (v : Fin 8 → ℝ) ↦ (unperturbedOrbitalFlow θ (ArnasLinaresElements.ofVec v)).toVec)
      koopmanEigLamMinus (-Complex.I) :=
  isKoopmanGenEigenfunction_unperturbedOrbitalFlow
    differentiable_koopmanEigLamMinus isComplexKoopmanEigenfunction_koopmanEigLamMinus

/-- Semigroup generator eigenfunction bridge for `koopmanEigSPlus` (eigenvalue `-i`). -/
theorem isKoopmanGenEigenfunction_koopmanEigSPlus :
    Dynamics.Semigroup.IsKoopmanGenEigenfunction
      (fun θ (v : Fin 8 → ℝ) ↦ (unperturbedOrbitalFlow θ (ArnasLinaresElements.ofVec v)).toVec)
      koopmanEigSPlus (-Complex.I) :=
  isKoopmanGenEigenfunction_unperturbedOrbitalFlow
    differentiable_koopmanEigSPlus isComplexKoopmanEigenfunction_koopmanEigSPlus

/-- Semigroup generator eigenfunction bridge for `koopmanEigSMinus` (eigenvalue `+i`). -/
theorem isKoopmanGenEigenfunction_koopmanEigSMinus :
    Dynamics.Semigroup.IsKoopmanGenEigenfunction
      (fun θ (v : Fin 8 → ℝ) ↦ (unperturbedOrbitalFlow θ (ArnasLinaresElements.ofVec v)).toVec)
      koopmanEigSMinus Complex.I :=
  isKoopmanGenEigenfunction_unperturbedOrbitalFlow
    differentiable_koopmanEigSMinus isComplexKoopmanEigenfunction_koopmanEigSMinus

/-- Semigroup generator eigenfunction bridge for invariant coordinates `k = 4, 5, 6, 7`
(eigenvalue `0`). -/
theorem isKoopmanGenEigenfunction_constCoord (k : Fin 8) (hk : 4 ≤ k.1) :
    Dynamics.Semigroup.IsKoopmanGenEigenfunction
      (fun θ (v : Fin 8 → ℝ) ↦ (unperturbedOrbitalFlow θ (ArnasLinaresElements.ofVec v)).toVec)
      (fun v ↦ (v k : ℂ)) 0 :=
  isKoopmanGenEigenfunction_unperturbedOrbitalFlow
    (differentiable_coordComplex k) (isComplexKoopmanEigenfunction_constCoord k hk)

/-- Semigroup generator eigenfunction bridge for `koopmanEigPoly a b c d`
(eigenvalue `i * (a - b - c + d)`). -/
theorem isKoopmanGenEigenfunction_koopmanEigPoly (a b c d : ℕ) :
    Dynamics.Semigroup.IsKoopmanGenEigenfunction
      (fun θ (v : Fin 8 → ℝ) ↦ (unperturbedOrbitalFlow θ (ArnasLinaresElements.ofVec v)).toVec)
      (koopmanEigPoly a b c d) (Complex.I * ((a : ℂ) - b - c + d)) :=
  isKoopmanGenEigenfunction_unperturbedOrbitalFlow
    (differentiable_koopmanEigPoly a b c d) (isComplexKoopmanEigenfunction_koopmanEigPoly a b c d)

private lemma exp_I_mul_real (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma exp_neg_I_mul_real (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_neg]; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- Recovery of the evolved radial-eccentricity coordinate `Λ(θ)` as a linear combination of the
exponentially propagated Koopman eigenfunctions `φ₁(θ) = e^{iθ} φ₁(0)` and
`φ₂(θ) = e^{-iθ} φ₂(0)`. -/
theorem lamElem_eq_modal_superposition (θ : ℝ) (y₀ : ArnasLinaresElements) :
    (((unperturbedOrbitalFlow θ y₀).lamElem : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * koopmanEigLamPlus y₀.toVec +
        Complex.exp (-Complex.I * (θ : ℂ)) * koopmanEigLamMinus y₀.toVec) := by
  rw [exp_I_mul_real, exp_neg_I_mul_real]
  simp only [unperturbedOrbitalFlow, koopmanEigLamPlus, koopmanEigLamMinus,
    ArnasLinaresElements.toVec_zero, ArnasLinaresElements.toVec_one,
    Complex.ofReal_sub, Complex.ofReal_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Recovery of the evolved radial-velocity coordinate `η(θ)` as a linear combination of the
exponentially propagated Koopman eigenfunctions `φ₁(θ) = e^{iθ} φ₁(0)` and
`φ₂(θ) = e^{-iθ} φ₂(0)`. -/
theorem eta_eq_modal_superposition (θ : ℝ) (y₀ : ArnasLinaresElements) :
    (((unperturbedOrbitalFlow θ y₀).eta : ℝ) : ℂ) =
      (1 / (2 * Complex.I) : ℂ) *
        (Complex.exp (Complex.I * (θ : ℂ)) * koopmanEigLamPlus y₀.toVec -
          Complex.exp (-Complex.I * (θ : ℂ)) * koopmanEigLamMinus y₀.toVec) := by
  rw [exp_I_mul_real, exp_neg_I_mul_real]
  simp only [unperturbedOrbitalFlow, koopmanEigLamPlus, koopmanEigLamMinus,
    ArnasLinaresElements.toVec_zero, ArnasLinaresElements.toVec_one,
    Complex.ofReal_add, Complex.ofReal_mul]
  field_simp [Complex.I_ne_zero]
  ring_nf

/-- Recovery of the evolved latitude sine `s(θ)` as a linear combination of the exponentially
propagated Koopman eigenfunctions `φ₃(θ) = e^{-iθ} φ₃(0)` and `φ₄(θ) = e^{iθ} φ₄(0)`. -/
theorem s_eq_modal_superposition (θ : ℝ) (y₀ : ArnasLinaresElements) :
    (((unperturbedOrbitalFlow θ y₀).s : ℝ) : ℂ) =
      (1 / 2 : ℂ) *
        (Complex.exp (-Complex.I * (θ : ℂ)) * koopmanEigSPlus y₀.toVec +
          Complex.exp (Complex.I * (θ : ℂ)) * koopmanEigSMinus y₀.toVec) := by
  rw [exp_I_mul_real, exp_neg_I_mul_real]
  simp only [unperturbedOrbitalFlow, koopmanEigSPlus, koopmanEigSMinus,
    ArnasLinaresElements.toVec_two, ArnasLinaresElements.toVec_three,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Recovery of the evolved latitudinal momentum projection `γ(θ)` as a linear combination of the
exponentially propagated Koopman eigenfunctions `φ₃(θ) = e^{-iθ} φ₃(0)` and
`φ₄(θ) = e^{iθ} φ₄(0)`. -/
theorem gamma_eq_modal_superposition (θ : ℝ) (y₀ : ArnasLinaresElements) :
    (((unperturbedOrbitalFlow θ y₀).gamma : ℝ) : ℂ) =
      (1 / (2 * Complex.I) : ℂ) *
        (Complex.exp (-Complex.I * (θ : ℂ)) * koopmanEigSPlus y₀.toVec -
          Complex.exp (Complex.I * (θ : ℂ)) * koopmanEigSMinus y₀.toVec) := by
  rw [exp_I_mul_real, exp_neg_I_mul_real]
  simp only [unperturbedOrbitalFlow, koopmanEigSPlus, koopmanEigSMinus,
    ArnasLinaresElements.toVec_two, ArnasLinaresElements.toVec_three,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
  field_simp [Complex.I_ne_zero]
  ring_nf

/-- Complex Koopman eigenvalues for the unperturbed two-body linear generator
`unperturbedSystemMatrix`: `(i, -i, -i, i, 0, 0, 0, 0)`. -/
def unperturbedEigVals : Fin 8 → ℂ :=
  ![Complex.I, -Complex.I, -Complex.I, Complex.I, 0, 0, 0, 0]

/-- Complex left-eigenvector matrix `P` diagonalizing `unperturbedSystemMatrix`, with rows
`e₀ + i e₁`, `e₀ - i e₁`, `e₂ + i e₃`, `e₂ - i e₃`, and `e₄, e₅, e₆, e₇`. -/
def unperturbedLeftEigMatrix : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∧ j = 1 then Complex.I
    else if i = 1 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then -Complex.I
    else if i = 2 ∧ j = 2 then 1
    else if i = 2 ∧ j = 3 then Complex.I
    else if i = 3 ∧ j = 2 then 1
    else if i = 3 ∧ j = 3 then -Complex.I
    else if 4 ≤ i.1 ∧ i = j then 1
    else 0

/-- Explicit complex Koopman mode matrix `B = P⁻¹` for `unperturbedSystemMatrix`. -/
noncomputable def unperturbedModeMatrix : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 / 2
    else if i = 0 ∧ j = 1 then 1 / 2
    else if i = 1 ∧ j = 0 then 1 / (2 * Complex.I)
    else if i = 1 ∧ j = 1 then -1 / (2 * Complex.I)
    else if i = 2 ∧ j = 2 then 1 / 2
    else if i = 2 ∧ j = 3 then 1 / 2
    else if i = 3 ∧ j = 2 then 1 / (2 * Complex.I)
    else if i = 3 ∧ j = 3 then -1 / (2 * Complex.I)
    else if 4 ≤ i.1 ∧ i = j then 1
    else 0

private lemma unperturbedLeftEigMatrix_mul_row (M : Matrix (Fin 8) (Fin 8) ℂ) (i j : Fin 8) :
    (unperturbedLeftEigMatrix * M) i j =
      if i = 0 then M 0 j + Complex.I * M 1 j
      else if i = 1 then M 0 j - Complex.I * M 1 j
      else if i = 2 then M 2 j + Complex.I * M 3 j
      else if i = 3 then M 2 j - Complex.I * M 3 j
      else M i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_eight]
  fin_cases i <;>
    simp [unperturbedLeftEigMatrix, Matrix.of_apply] <;>
    ring

private lemma unperturbedModeMatrix_mul_row (M : Matrix (Fin 8) (Fin 8) ℂ) (i j : Fin 8) :
    (unperturbedModeMatrix * M) i j =
      if i = 0 then (1 / 2 : ℂ) * (M 0 j + M 1 j)
      else if i = 1 then (1 / (2 * Complex.I)) * (M 0 j - M 1 j)
      else if i = 2 then (1 / 2 : ℂ) * (M 2 j + M 3 j)
      else if i = 3 then (1 / (2 * Complex.I)) * (M 2 j - M 3 j)
      else M i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_eight]
  fin_cases i <;>
    simp [unperturbedModeMatrix, Matrix.of_apply] <;>
    field_simp [Complex.I_ne_zero] <;>
    simp only [Complex.I_sq] <;>
    ring

/-- Right-inverse identity `P * B = 1` for the unperturbed complex Koopman eigenbasis. -/
theorem unperturbedLeftEigMatrix_mul_modeMatrix :
    unperturbedLeftEigMatrix * unperturbedModeMatrix = 1 := by
  ext i j
  rw [unperturbedLeftEigMatrix_mul_row]
  fin_cases i
  · fin_cases j <;> simp [unperturbedModeMatrix] <;> field_simp [Complex.I_ne_zero] <;> norm_num
  · fin_cases j <;> simp [unperturbedModeMatrix] <;> field_simp [Complex.I_ne_zero] <;> norm_num
  · fin_cases j <;> simp [unperturbedModeMatrix] <;> field_simp [Complex.I_ne_zero] <;> norm_num
  · fin_cases j <;> simp [unperturbedModeMatrix] <;> field_simp [Complex.I_ne_zero] <;> norm_num
  all_goals (fin_cases j <;> simp [unperturbedModeMatrix])

/-- Left-inverse identity `B * P = 1` for the unperturbed complex Koopman eigenbasis. -/
theorem unperturbedModeMatrix_mul_leftEigMatrix :
    unperturbedModeMatrix * unperturbedLeftEigMatrix = 1 := by
  ext i j
  rw [unperturbedModeMatrix_mul_row]
  fin_cases i
  · fin_cases j <;> simp [unperturbedLeftEigMatrix, Complex.ext_iff]; norm_num
  · fin_cases j <;> simp [unperturbedLeftEigMatrix, Complex.ext_iff]; norm_num
  · fin_cases j <;> simp [unperturbedLeftEigMatrix, Complex.ext_iff]; norm_num
  · fin_cases j <;> simp [unperturbedLeftEigMatrix, Complex.ext_iff]; norm_num
  all_goals (fin_cases j <;> simp [unperturbedLeftEigMatrix])

/-- Invertibility of the complex left-eigenvector matrix `unperturbedLeftEigMatrix`. -/
theorem isUnit_unperturbedLeftEigMatrix : IsUnit unperturbedLeftEigMatrix :=
  ⟨⟨unperturbedLeftEigMatrix, unperturbedModeMatrix,
    unperturbedLeftEigMatrix_mul_modeMatrix, unperturbedModeMatrix_mul_leftEigMatrix⟩, rfl⟩

/-- Left-eigenvector similarity relation `P * M₀ = diag(λ) * P` over `ℂ` for
`unperturbedSystemMatrix`. -/
theorem unperturbedLeftEigMatrix_mul_systemMatrix :
    unperturbedLeftEigMatrix * unperturbedSystemMatrix.map Complex.ofReal =
      diagMatrixC unperturbedEigVals * unperturbedLeftEigMatrix := by
  ext i j
  change (unperturbedLeftEigMatrix * unperturbedSystemMatrix.map Complex.ofReal) i j =
    (Matrix.diagonal unperturbedEigVals * unperturbedLeftEigMatrix) i j
  rw [unperturbedLeftEigMatrix_mul_row, Matrix.diagonal_mul]
  fin_cases i
  · fin_cases j <;>
      simp [unperturbedSystemMatrix, unperturbedEigVals, unperturbedLeftEigMatrix]
  · fin_cases j <;>
      simp [unperturbedSystemMatrix, unperturbedEigVals, unperturbedLeftEigMatrix]
  · fin_cases j <;>
      simp [unperturbedSystemMatrix, unperturbedEigVals, unperturbedLeftEigMatrix]
  · fin_cases j <;>
      simp [unperturbedSystemMatrix, unperturbedEigVals, unperturbedLeftEigMatrix]
  all_goals (fin_cases j <;>
    simp [unperturbedSystemMatrix, unperturbedEigVals, unperturbedLeftEigMatrix])

/-- **Section 2 ↔ Section 3 STM bridge**: the complexified unperturbed two-body orbital element
flow agrees identically with `koopmanStateTransitionMapC` from Section 2 instantiated on
`unperturbedModeMatrix`, `unperturbedEigVals`, `unperturbedLeftEigMatrix`, and `L = id`. -/
theorem unperturbedOrbitalFlow_eq_koopmanStateTransitionMapC (θ : ℝ) (y₀ : ArnasLinaresElements) :
    (fun i ↦ ((unperturbedOrbitalFlow θ y₀).toVec i : ℂ)) =
      koopmanStateTransitionMapC unperturbedModeMatrix unperturbedEigVals
        unperturbedLeftEigMatrix id θ y₀.toVec := by
  have hΦ₀ : ∀ v : Fin 8 → ℝ,
      (unperturbedOrbitalFlow 0 (ArnasLinaresElements.ofVec v)).toVec = v := fun v ↦ by simp
  have hΦ : ∀ v : Fin 8 → ℝ,
      IsAutonomousOdeSol unperturbedVecField
        (fun t ↦ (unperturbedOrbitalFlow t (ArnasLinaresElements.ofVec v)).toVec) :=
    fun v ↦ isAutonomousOdeSol_unperturbedOrbitalFlow (ArnasLinaresElements.ofVec v)
  have hL : Differentiable ℝ (id : (Fin 8 → ℝ) → (Fin 8 → ℝ)) := differentiable_id
  have hL_inv : ∀ (y : Fin 8 → ℝ) (i : Fin 8),
      koopmanGenerator unperturbedVecField (fun z ↦ id z i) y =
        (unperturbedSystemMatrix.mulVec (id y)) i := fun y i ↦ by
    have hd : HasFDerivAt (fun z : Fin 8 → ℝ ↦ id z i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) i) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) i).hasFDerivAt
    rw [koopmanGenerator_def, hd.fderiv, ContinuousLinearMap.proj_apply,
      ← unperturbedVecField_eq_mulVec]
    rfl
  have hid : ∀ (y : Fin 8 → ℝ) (i : Fin 8),
      (y i : ℂ) = ((unperturbedModeMatrix * unperturbedLeftEigMatrix).mulVec
        (fun k ↦ (id y k : ℂ))) i := fun y i ↦ by
    rw [unperturbedModeMatrix_mul_leftEigMatrix, Matrix.one_mulVec]
    rfl
  have hev := state_eq_koopmanStateTransitionMapC hΦ₀ hΦ unperturbedModeMatrix unperturbedEigVals
    unperturbedSystemMatrix unperturbedLeftEigMatrix id hL hL_inv
    unperturbedLeftEigMatrix_mul_systemMatrix isUnit_unperturbedLeftEigMatrix hid θ 0 y₀.toVec
  simpa only [sub_zero, ArnasLinaresElements.ofVec_toVec] using hev

/-! ### 3. Physical Hamiltonian Trajectory Equivalence and Kepler Conic Orbit Law -/

/-- Exact classical Kepler conic orbit equation along the Koopman-propagated unperturbed orbit:
`r(θ) = R⊕ / (κ(θ)(Λ(θ) + κ(θ))) = p / (1 + (Λ₀/κ₀) cos θ - (η₀/κ₀) sin θ)`, where
`p = p_θ² / μ` is the orbital semi-latus rectum. -/
theorem kepler_conic_radius_of_unperturbedOrbitalFlow {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ)
    {q₀ : SphericalState} (hpθ : 0 < angularMomentumMag q₀) (θ : ℝ) :
    let y₀ := toArnasLinares μ Rₑ q₀
    let y := unperturbedOrbitalFlow θ y₀
    let p := (angularMomentumMag q₀) ^ 2 / μ
    Rₑ / (y.kappa * (y.lamElem + y.kappa)) =
      p / (1 + (y₀.lamElem / y₀.kappa) * Real.cos θ - (y₀.eta / y₀.kappa) * Real.sin θ) := by
  dsimp only [unperturbedOrbitalFlow]
  have hkappa_pos : 0 < (toArnasLinares μ Rₑ q₀).kappa := by
    rw [toArnasLinares_kappa_eq hμ.le hR.le]
    exact div_pos (Real.sqrt_pos.mpr (mul_pos hμ hR)) hpθ
  have hkappa_ne : (toArnasLinares μ Rₑ q₀).kappa ≠ 0 := hkappa_pos.ne'
  have hp_eq : (angularMomentumMag q₀) ^ 2 / μ = Rₑ / (toArnasLinares μ Rₑ q₀).kappa ^ 2 := by
    rw [toArnasLinares_kappa_eq hμ.le hR.le, div_pow, Real.sq_sqrt (mul_nonneg hμ.le hR.le)]
    field_simp [hμ.ne', hR.ne', hpθ.ne']
  rw [hp_eq]
  field_simp [hkappa_ne]
  ring

private lemma eq_of_hasDerivAt_zero_uIcc {f : ℝ → ℝ} {t : ℝ}
    (hf : ∀ s ∈ Set.uIcc 0 t, HasDerivAt f 0 s) : f t = f 0 := by
  have hnorm : ‖f t - f 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hf s hs).hasDerivWithinAt) (fun _ _ ↦ by simp)
      Set.left_mem_uIcc Set.right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

/-- **Core six-element trajectory equivalence** along any unperturbed (`J₂ = 0`) spherical
Hamilton trajectory `q` with `0 < p_θ(t)` and true anomaly `θ(t)` satisfying `θ(0) = 0` and
`θ̇(t) = p_θ(t) / r(t)²`: the six core Arnas–Linares elements `(Λ, η, s, γ, κ, ρ)` of
`toArnasLinares μ Rₑ (q t)` agree with `unperturbedOrbitalFlow (θ t)
  (toArnasLinares μ Rₑ (q 0))`. -/
theorem toArnasLinares_core_eq_unperturbedOrbitalFlow_of_isSphericalJ2HamiltonTraj_zero
    {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ) {q : ℝ → SphericalState}
    (hq : IsSphericalJ2HamiltonTraj μ Rₑ 0 q) (hpθ : ∀ t : ℝ, 0 < angularMomentumMag (q t))
    (θ : ℝ → ℝ) (hθ₀ : θ 0 = 0)
    (hθ : ∀ t : ℝ, HasDerivAt θ (angularMomentumMag (q t) / (q t).r ^ 2) t) (t : ℝ) :
    let y := toArnasLinares μ Rₑ (q t)
    let yf := unperturbedOrbitalFlow (θ t) (toArnasLinares μ Rₑ (q 0))
    y.lamElem = yf.lamElem ∧ y.eta = yf.eta ∧ y.s = yf.s ∧
      y.gamma = yf.gamma ∧ y.kappa = yf.kappa ∧ y.rho = yf.rho := by
  let y : ℝ → ArnasLinaresElements := fun u ↦ toArnasLinares μ Rₑ (q u)
  let c : ℝ → ℝ := fun u ↦ angularMomentumMag (q u) / (q u).r ^ 2
  have hd_lam : ∀ u : ℝ, HasDerivAt (fun s ↦ (y s).lamElem) (c u * -(y u).eta) u := fun u ↦ by
    simpa [y, c] using hasDerivAt_toArnasLinares_lamElem hμ hR hq (hpθ u)
  have hd_eta : ∀ u : ℝ, HasDerivAt (fun s ↦ (y s).eta) (c u * (y u).lamElem) u := fun u ↦ by
    simpa [y, c] using hasDerivAt_toArnasLinares_eta hμ hR hq (hpθ u)
  have hd_s : ∀ u : ℝ, HasDerivAt (fun s ↦ (y s).s) (c u * (y u).gamma) u := fun u ↦ by
    simpa [y, c] using hasDerivAt_toArnasLinares_s hq (hpθ u)
  have hd_gamma : ∀ u : ℝ, HasDerivAt (fun s ↦ (y s).gamma) (c u * -(y u).s) u := fun u ↦ by
    simpa [y, c] using hasDerivAt_toArnasLinares_gamma hμ hR hq (hpθ u)
  have hd_kappa : ∀ u : ℝ, HasDerivAt (fun s ↦ (y s).kappa) 0 u := fun u ↦ by
    simpa [y] using hasDerivAt_toArnasLinares_kappa hμ hR hq (hpθ u)
  have hd_rho : ∀ u : ℝ, HasDerivAt (fun s ↦ (y s).rho) 0 u := fun u ↦ by
    simpa [y] using hasDerivAt_toArnasLinares_rho hμ hR hq (hpθ u)
  have hd_cos : ∀ u : ℝ, HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ u) * c u) u :=
    fun u ↦ (Real.hasDerivAt_cos (θ u)).comp u (hθ u)
  have hd_sin : ∀ u : ℝ, HasDerivAt (fun s ↦ Real.sin (θ s)) (Real.cos (θ u) * c u) u :=
    fun u ↦ (Real.hasDerivAt_sin (θ u)).comp u (hθ u)
  let I₁ : ℝ → ℝ := fun u ↦ (y u).lamElem * Real.cos (θ u) + (y u).eta * Real.sin (θ u)
  let I₂ : ℝ → ℝ := fun u ↦ -(y u).lamElem * Real.sin (θ u) + (y u).eta * Real.cos (θ u)
  let J₁ : ℝ → ℝ := fun u ↦ (y u).s * Real.cos (θ u) - (y u).gamma * Real.sin (θ u)
  let J₂ : ℝ → ℝ := fun u ↦ (y u).s * Real.sin (θ u) + (y u).gamma * Real.cos (θ u)
  have hd_I₁ : ∀ u : ℝ, HasDerivAt I₁ 0 u := fun u ↦ by
    refine (((hd_lam u).mul (hd_cos u)).add ((hd_eta u).mul (hd_sin u))).congr_deriv ?_
    ring
  have hd_I₂ : ∀ u : ℝ, HasDerivAt I₂ 0 u := fun u ↦ by
    refine (((((hd_lam u).neg).mul (hd_sin u))).add
      ((hd_eta u).mul (hd_cos u))).congr_deriv ?_
    dsimp only [Pi.neg_apply]
    ring
  have hd_J₁ : ∀ u : ℝ, HasDerivAt J₁ 0 u := fun u ↦ by
    refine (((hd_s u).mul (hd_cos u)).sub ((hd_gamma u).mul (hd_sin u))).congr_deriv ?_
    ring
  have hd_J₂ : ∀ u : ℝ, HasDerivAt J₂ 0 u := fun u ↦ by
    refine (((hd_s u).mul (hd_sin u)).add ((hd_gamma u).mul (hd_cos u))).congr_deriv ?_
    ring
  have hI₁ : I₁ t = (y 0).lamElem := by
    have h := is_const_of_deriv_eq_zero (fun u ↦ (hd_I₁ u).differentiableAt)
      (fun u ↦ (hd_I₁ u).deriv) t 0
    simpa [I₁, hθ₀] using h
  have hI₂ : I₂ t = (y 0).eta := by
    have h := is_const_of_deriv_eq_zero (fun u ↦ (hd_I₂ u).differentiableAt)
      (fun u ↦ (hd_I₂ u).deriv) t 0
    simpa [I₂, hθ₀] using h
  have hJ₁ : J₁ t = (y 0).s := by
    have h := is_const_of_deriv_eq_zero (fun u ↦ (hd_J₁ u).differentiableAt)
      (fun u ↦ (hd_J₁ u).deriv) t 0
    simpa [J₁, hθ₀] using h
  have hJ₂ : J₂ t = (y 0).gamma := by
    have h := is_const_of_deriv_eq_zero (fun u ↦ (hd_J₂ u).differentiableAt)
      (fun u ↦ (hd_J₂ u).deriv) t 0
    simpa [J₂, hθ₀] using h
  have hkappa : (y t).kappa = (y 0).kappa :=
    is_const_of_deriv_eq_zero (fun u ↦ (hd_kappa u).differentiableAt)
      (fun u ↦ (hd_kappa u).deriv) t 0
  have hrho : (y t).rho = (y 0).rho :=
    is_const_of_deriv_eq_zero (fun u ↦ (hd_rho u).differentiableAt)
      (fun u ↦ (hd_rho u).deriv) t 0
  have hlam_eq : (y t).lamElem = (y 0).lamElem * Real.cos (θ t) - (y 0).eta * Real.sin (θ t) := by
    calc
      (y t).lamElem = (y t).lamElem * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by
        rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = I₁ t * Real.cos (θ t) - I₂ t * Real.sin (θ t) := by dsimp [I₁, I₂]; ring
      _ = (y 0).lamElem * Real.cos (θ t) - (y 0).eta * Real.sin (θ t) := by rw [hI₁, hI₂]
  have heta_eq : (y t).eta = (y 0).lamElem * Real.sin (θ t) + (y 0).eta * Real.cos (θ t) := by
    calc
      (y t).eta = (y t).eta * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) := by
        rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = I₁ t * Real.sin (θ t) + I₂ t * Real.cos (θ t) := by dsimp [I₁, I₂]; ring
      _ = (y 0).lamElem * Real.sin (θ t) + (y 0).eta * Real.cos (θ t) := by rw [hI₁, hI₂]
  have hs_eq : (y t).s = (y 0).s * Real.cos (θ t) + (y 0).gamma * Real.sin (θ t) := by
    calc
      (y t).s = (y t).s * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by
        rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = J₁ t * Real.cos (θ t) + J₂ t * Real.sin (θ t) := by dsimp [J₁, J₂]; ring
      _ = (y 0).s * Real.cos (θ t) + (y 0).gamma * Real.sin (θ t) := by rw [hJ₁, hJ₂]
  have hgamma_eq : (y t).gamma = -(y 0).s * Real.sin (θ t) + (y 0).gamma * Real.cos (θ t) := by
    calc
      (y t).gamma = (y t).gamma * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) := by
        rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = -J₁ t * Real.sin (θ t) + J₂ t * Real.cos (θ t) := by dsimp [J₁, J₂]; ring
      _ = -(y 0).s * Real.sin (θ t) + (y 0).gamma * Real.cos (θ t) := by rw [hJ₁, hJ₂]
  exact ⟨hlam_eq, heta_eq, hs_eq, hgamma_eq, hkappa, hrho⟩

/-- **Interval-local full orbital-element equivalence** along a `J₂ = 0` spherical Hamilton
trajectory on any time segment `Set.uIcc 0 t` lying inside the positive-momentum chart
(`p_φ > 0`, `p_λ > 0`, `|p_λ| < p_θ`). -/
theorem toArnasLinares_eq_unperturbedOrbitalFlow_of_isSphericalJ2HamiltonTraj_zero_on
    {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ) {q : ℝ → SphericalState}
    (hq : IsSphericalJ2HamiltonTraj μ Rₑ 0 q) (hpθ : ∀ s : ℝ, 0 < angularMomentumMag (q s))
    (θ : ℝ → ℝ) (hθ₀ : θ 0 = 0)
    (hθ : ∀ s : ℝ, HasDerivAt θ (angularMomentumMag (q s) / (q s).r ^ 2) s)
    {t : ℝ} (hpφ : ∀ s ∈ Set.uIcc 0 t, 0 < (q s).pφ)
    (hplam : ∀ s ∈ Set.uIcc 0 t, 0 < (q s).plam)
    (hplam_lt : ∀ s ∈ Set.uIcc 0 t, |(q s).plam| < angularMomentumMag (q s)) :
    toArnasLinares μ Rₑ (q t) = unperturbedOrbitalFlow (θ t) (toArnasLinares μ Rₑ (q 0)) := by
  have hcore := toArnasLinares_core_eq_unperturbedOrbitalFlow_of_isSphericalJ2HamiltonTraj_zero
    hμ hR hq hpθ θ hθ₀ hθ t
  have hbeta : (toArnasLinares μ Rₑ (q t)).beta = (toArnasLinares μ Rₑ (q 0)).beta := by
    refine eq_of_hasDerivAt_zero_uIcc (f := fun u ↦ (toArnasLinares μ Rₑ (q u)).beta)
      fun s hs ↦ ?_
    simpa using hasDerivAt_toArnasLinares_beta hμ hR hq (hpφ s hs) (hplam s hs) (hplam_lt s hs)
  have hchi : (toArnasLinares μ Rₑ (q t)).chi = (toArnasLinares μ Rₑ (q 0)).chi := by
    refine eq_of_hasDerivAt_zero_uIcc (f := fun u ↦ (toArnasLinares μ Rₑ (q u)).chi)
      fun s hs ↦ ?_
    simpa using hasDerivAt_toArnasLinares_chi hμ hR hq (hplam_lt s hs)
  rcases hcore with ⟨hlam, heta, hs, hgamma, hkappa, hrho⟩
  ext
  · exact hlam
  · exact heta
  · exact hs
  · exact hgamma
  · exact hkappa
  · exact hbeta
  · exact hchi
  · exact hrho

/-- **Kepler conic radial law for physical spherical Hamilton trajectories**: along any `J₂ = 0`
canonical spherical Hamilton trajectory `q` with `0 < p_θ` and `0 < r(t)`, the orbital radius
satisfies `r(t) = (p_θ(0)² / μ) / (1 + (Λ₀/κ₀) cos θ(t) - (η₀/κ₀) sin θ(t))`. -/
theorem kepler_conic_radius_of_isSphericalJ2HamiltonTraj_zero
    {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ) {q : ℝ → SphericalState}
    (hq : IsSphericalJ2HamiltonTraj μ Rₑ 0 q) (hpθ : ∀ t : ℝ, 0 < angularMomentumMag (q t))
    (θ : ℝ → ℝ) (hθ₀ : θ 0 = 0)
    (hθ : ∀ t : ℝ, HasDerivAt θ (angularMomentumMag (q t) / (q t).r ^ 2) t)
    {t : ℝ} (hr_pos : 0 < (q t).r) :
    let y₀ := toArnasLinares μ Rₑ (q 0)
    (q t).r = ((angularMomentumMag (q 0)) ^ 2 / μ) /
      (1 + (y₀.lamElem / y₀.kappa) * Real.cos (θ t) -
        (y₀.eta / y₀.kappa) * Real.sin (θ t)) := by
  have hcore := toArnasLinares_core_eq_unperturbedOrbitalFlow_of_isSphericalJ2HamiltonTraj_zero
    hμ hR hq hpθ θ hθ₀ hθ t
  rcases hcore with ⟨hlam, _, _, _, hkappa, _⟩
  rw [← toArnasLinares_r_eq hμ hR hr_pos (hpθ t), hlam, hkappa]
  exact kepler_conic_radius_of_unperturbedOrbitalFlow hμ hR (hpθ 0) (θ t)

/-- Joint-hypothesis non-vacuity witness for
`toArnasLinares_core_eq_unperturbedOrbitalFlow_of_isSphericalJ2HamiltonTraj_zero` and
`kepler_conic_radius_of_isSphericalJ2HamiltonTraj_zero` via the unit equatorial circular orbit
(`μ = 1, Rₑ = 1, r₀ = 1, ω = 1, θ(t) = t`). -/
theorem kepler_conic_radius_circular_witness (t : ℝ) :
    let q := equatorialCircularSphericalTraj 1 1
    let y₀ := toArnasLinares 1 1 (q 0)
    IsSphericalJ2HamiltonTraj 1 1 0 q ∧
      (∀ s : ℝ, 0 < angularMomentumMag (q s)) ∧
      (∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u) (angularMomentumMag (q s) / (q s).r ^ 2) s) ∧
      0 < (q t).r ∧
      (q t).r = ((angularMomentumMag (q 0)) ^ 2 / 1) /
        (1 + (y₀.lamElem / y₀.kappa) * Real.cos t - (y₀.eta / y₀.kappa) * Real.sin t) := by
  let q := equatorialCircularSphericalTraj 1 1
  have hq : IsSphericalJ2HamiltonTraj 1 1 0 q := by
    refine isSphericalJ2HamiltonTraj_equatorialCircular one_ne_zero ?_
    norm_num
  have hpθ_one : ∀ s : ℝ, angularMomentumMag (q s) = 1 := fun s ↦ by
    rw [angularMomentumMag_def]
    simp [q]
  have hpθ : ∀ s : ℝ, 0 < angularMomentumMag (q s) := fun s ↦ by
    rw [hpθ_one s]; exact zero_lt_one
  have hθ : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u) (angularMomentumMag (q s) / (q s).r ^ 2) s :=
    fun s ↦ by
      rw [hpθ_one s]
      simp only [q, equatorialCircularSphericalTraj_r, one_pow, div_one]
      exact hasDerivAt_id s
  have hr_pos : 0 < (q t).r := by simp [q]
  refine ⟨hq, hpθ, hθ, hr_pos, ?_⟩
  exact kepler_conic_radius_of_isSphericalJ2HamiltonTraj_zero zero_lt_one zero_lt_one hq hpθ
    (fun u ↦ u) rfl hθ hr_pos

/-- Joint-hypothesis non-vacuity witness for
`toArnasLinares_eq_unperturbedOrbitalFlow_of_isSphericalJ2HamiltonTraj_zero_on` via the unit
inclined circular Keplerian orbit `inclinedCircularSphericalTraj` (`μ = 1, Rₑ = 1, θ = id`) on
`[0, π / 4]`. -/
theorem toArnasLinares_eq_unperturbedOrbitalFlow_inclinedCircular_witness {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Real.pi / 4)) :
    let q := inclinedCircularSphericalTraj
    IsSphericalJ2HamiltonTraj 1 1 0 q ∧
      (∀ s : ℝ, 0 < angularMomentumMag (q s)) ∧
      id (0 : ℝ) = 0 ∧
      (∀ s : ℝ, HasDerivAt id (angularMomentumMag (q s) / (q s).r ^ 2) s) ∧
      (∀ s ∈ Set.uIcc 0 t, 0 < (q s).pφ) ∧
      (∀ s ∈ Set.uIcc 0 t, 0 < (q s).plam) ∧
      (∀ s ∈ Set.uIcc 0 t, |(q s).plam| < angularMomentumMag (q s)) ∧
      toArnasLinares 1 1 (q t) = unperturbedOrbitalFlow t (toArnasLinares 1 1 (q 0)) := by
  let q := inclinedCircularSphericalTraj
  have hq : IsSphericalJ2HamiltonTraj 1 1 0 q := isSphericalJ2HamiltonTraj_inclinedCircular
  have hpθ : ∀ s : ℝ, 0 < angularMomentumMag (q s) := fun s ↦ by
    rw [angularMomentumMag_inclinedCircular s]
    exact zero_lt_one
  have hθ₀ : id (0 : ℝ) = 0 := rfl
  have hθ : ∀ s : ℝ, HasDerivAt id (angularMomentumMag (q s) / (q s).r ^ 2) s := fun s ↦ by
    rw [angularMomentumMag_inclinedCircular s, inclinedCircularSphericalTraj_r, one_pow, div_one]
    exact hasDerivAt_id s
  have hchart : ∀ s ∈ Set.uIcc 0 t,
      0 < (q s).pφ ∧ 0 < (q s).plam ∧ |(q s).plam| < angularMomentumMag (q s) := by
    intro s hs
    have hs_mem : s ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4) := by
      have hu : Set.uIcc 0 t = Set.Icc 0 t := Set.uIcc_of_le ht.1
      rw [hu] at hs
      exact ⟨by linarith [Real.pi_pos, hs.1], le_trans hs.2 ht.2⟩
    exact inclinedCircularSphericalTraj_pos_chart hs_mem
  have hpφ : ∀ s ∈ Set.uIcc 0 t, 0 < (q s).pφ := fun s hs ↦ (hchart s hs).1
  have hplam : ∀ s ∈ Set.uIcc 0 t, 0 < (q s).plam := fun s hs ↦ (hchart s hs).2.1
  have hplam_lt : ∀ s ∈ Set.uIcc 0 t, |(q s).plam| < angularMomentumMag (q s) :=
    fun s hs ↦ (hchart s hs).2.2
  refine ⟨hq, hpθ, hθ₀, hθ, hpφ, hplam, hplam_lt, ?_⟩
  exact toArnasLinares_eq_unperturbedOrbitalFlow_of_isSphericalJ2HamiltonTraj_zero_on
    zero_lt_one zero_lt_one hq hpθ id hθ₀ hθ hpφ hplam hplam_lt

/-- Joint-hypothesis non-vacuity witness at `t = 0` for
`hasDerivAt_toArnasLinares_of_isSphericalJ2HamiltonTraj` via `inclinedCircularSphericalTraj`
(`μ = 1, Rₑ = 1, J₂ = 0`). -/
theorem hasDerivAt_toArnasLinares_inclinedCircular_witness :
    let q := inclinedCircularSphericalTraj
    IsSphericalJ2HamiltonTraj 1 1 0 q ∧
      0 < (q 0).pφ ∧
      0 < (q 0).plam ∧
      |(q 0).plam| < angularMomentumMag (q 0) ∧
      HasDerivAt (fun u ↦ (toArnasLinares 1 1 (q u)).toVec)
        ((angularMomentumMag (q 0) / (q 0).r ^ 2) •
          (j2OrbitalVectorFieldRepaired 0 (toArnasLinares 1 1 (q 0))).toVec) 0 := by
  let q := inclinedCircularSphericalTraj
  have hq : IsSphericalJ2HamiltonTraj 1 1 0 q := isSphericalJ2HamiltonTraj_inclinedCircular
  have h0 : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨hpφ, hplam, hplam_lt⟩ := inclinedCircularSphericalTraj_pos_chart h0
  refine ⟨hq, hpφ, hplam, hplam_lt, ?_⟩
  exact hasDerivAt_toArnasLinares_of_isSphericalJ2HamiltonTraj
    zero_lt_one zero_lt_one hq hpφ hplam hplam_lt

end Papers.arxiv_2212_01390

