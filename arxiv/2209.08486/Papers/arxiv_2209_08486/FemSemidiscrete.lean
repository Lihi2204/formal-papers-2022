module

/- Source paper attribution (adapted work):
   Adapted from: Pelin G. Geredeli, Carson Givens, and Ahmed Zytoon, "Numerical Approximations
   for the Null Controllers of Structurally Damped Plate Dynamics", arXiv:2209.08486 (v1),
   https://arxiv.org/abs/2209.08486.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Papers.arxiv_2209_08486.DampedPlateMatrix
public import Papers.arxiv_2209_08486.TriggianiSteering
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Conforming $H_0^1(\Omega)$ Semidiscrete FEM Control System and Uniform Null-Controllability

Formalizes Sections 2 and 3.1 of Geredeli–Givens–Zytoon (`arXiv:2209.08486v1`) for conforming
$H_0^1(\Omega)$ finite element discretizations of structurally damped plate dynamics on a bounded
open planar domain $\Omega \subset \mathbb{R}^2$:

1. **Conforming $H_0^1(\Omega)$ FEM Mass, Stiffness, and Finite Element Subspace**:
   `dirichletGradForm`, `femMassMatrix`, `femStiffnessMatrix`, `femCombo`, `femSubspace`,
   Poincaré coercivity `poincare_dirichletGradForm`, and positive definiteness
   `posDef_femMassMatrix` and `posDef_femStiffnessMatrix`.
2. **Whitened SPD Matrix, FEM Generator, and Kalman Conjugation**:
   `femMassSqrt`, $L^2$-norm isometric identification `norm_value_femCombo_eq`, whitened SPD
   matrix `femWhitenedMatrix = M_N^{-1/2} S_N M_N^{-1/2}`, uniform Poincaré eigenvalue floor
   `rayleigh_lower_femWhitenedMatrix`, semidiscrete generator `femGenerator`, block Kalman matrix
   `femKalman`, explicit inverse `femKalmanInv`, reindexed `femKalmanBlockInv`, and similarity
   conjugation via `femConjMatrix = diag(M_N^{1/2}, M_N^{1/2})`.
3. **Semidiscrete ODE / Variation-of-Constants / Variational Equivalence**:
   `femCoeffSolution`, `hasDerivAt_femCoeffSolution`, `femCoeffODE_iff_variational`, and
   `femCoeffSolution_satisfies_femVF`.
4. **Uniform FEM Null-Controllability and $T^{-3/2}$ Energy Bound**:
   explicit constructive control `femSteeringControlCoeff`, `femSteeringControl`, all-$T > 0$
   bound `fem_null_controllability_uniform_bound_all_pos`, and bounded-horizon uniform bound
   `fem_null_controllability_uniform_bound`.

## Main declarations

- `Papers.arxiv_2209_08486.dirichletGradForm`, `femMassMatrix`, `femStiffnessMatrix`,
  `femCombo`, `femSubspace`, `valueL_injective_w1p0`, `poincare_dirichletGradForm`,
  `isSymm_femMassMatrix`, `posDef_femMassMatrix`, `isUnit_femMassMatrix`,
  `isSymm_femStiffnessMatrix`, `posDef_femStiffnessMatrix`, `isUnit_femStiffnessMatrix`.
- `Papers.arxiv_2209_08486.femMassSqrt`, `norm_value_femCombo_eq`, `femWhitenedMatrix`,
  `posDef_femWhitenedMatrix`, `rayleigh_lower_femWhitenedMatrix`, `femOp`, `femGenerator`,
  `femInput`, `femKalman`, `femKalmanInv`, `femKalmanBlockInv`, `femConjMatrix`,
  `femConjMatrix_mul_femGenerator_mul_inv`, `femConjMatrix_mul_femKalmanInv_mul_inv`,
  `kalmanBlockMatrix_femGenerator_mul_femKalmanBlockInv`,
  `femKalmanBlockInv_mul_kalmanBlockMatrix_femGenerator`.
- `Papers.arxiv_2209_08486.femCoeffSolution`, `femCoeffPos`, `femCoeffVel`,
  `hasDerivAt_femCoeffSolution`, `femCoeffODE_iff_variational`,
  `femCoeffSolution_satisfies_femVF`.
- `Papers.arxiv_2209_08486.femSteeringControlCoeff`, `femSteeringControl`,
  `fem_null_controllability_uniform_bound`, `fem_null_controllability_uniform_bound_all_pos`.

## Source correspondence

Formalizes Section 2 (`lines 303–411`) of `main.tex`
(`arXiv:2209.08486v1`): , , ,
, , , ,
.
-/

@[expose] public section

noncomputable section

open MeasureTheory TauCeti TopologicalSpace
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace MatrixOrder

namespace Papers.arxiv_2209_08486

/-! ### 1. Conforming $H_0^1(\Omega)$ FEM Mass, Stiffness, and Finite Element Subspace -/

section FemMatrices

/-- The Dirichlet gradient bilinear form $(u, v) \mapsto \langle \nabla u, \nabla v \rangle$ on
$H_0^1(\Omega)$. -/
def dirichletGradForm (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v : W1p0 volume Omega 2) : ℝ :=
  ⟪W1p.gradient (u : W1p volume Omega 2), W1p.gradient (v : W1p volume Omega 2)⟫_ℝ

/-- Definitional evaluation of `dirichletGradForm`. -/
theorem dirichletGradForm_def (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v : W1p0 volume Omega 2) :
    dirichletGradForm Omega u v =
      ⟪W1p.gradient (u : W1p volume Omega 2), W1p.gradient (v : W1p volume Omega 2)⟫_ℝ := rfl

/-- Simp evaluation of `dirichletGradForm`. -/
@[simp, grind =]
theorem dirichletGradForm_apply (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v : W1p0 volume Omega 2) :
    dirichletGradForm Omega u v =
      ⟪W1p.gradient (u : W1p volume Omega 2), W1p.gradient (v : W1p volume Omega 2)⟫_ℝ := rfl

/-- Symmetry of `dirichletGradForm`. -/
theorem dirichletGradForm_comm (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v : W1p0 volume Omega 2) : dirichletGradForm Omega u v = dirichletGradForm Omega v u := by
  simp only [dirichletGradForm_apply, real_inner_comm]

/-- Diagonal evaluation of `dirichletGradForm` as squared $L^2$ gradient norm. -/
theorem dirichletGradForm_self (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : W1p0 volume Omega 2) :
    dirichletGradForm Omega u u = ‖W1p.gradient (u : W1p volume Omega 2)‖ ^ 2 := by
  rw [dirichletGradForm_apply, real_inner_self_eq_norm_sq]

variable {Omega : Opens (EuclideanSpace ℝ (Fin 2))}

/-- Conforming $H_0^1(\Omega)$ FEM mass matrix $(M_N)_{ij} = (\phi_j, \phi_i)_{L^2(\Omega)}$. -/
def femMassMatrix {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.gramMass (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).toLinearMap φ

/-- Definitional unfolding of `femMassMatrix`. -/
theorem femMassMatrix_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) :
    femMassMatrix φ =
      Matrix.gramMass (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).toLinearMap φ := rfl

/-- Entry formula for `femMassMatrix`. -/
@[simp, grind =]
theorem femMassMatrix_apply {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (i j : Fin N) :
    femMassMatrix φ i j =
      ⟪W1p.value (φ j : W1p volume Omega 2), W1p.value (φ i : W1p volume Omega 2)⟫_ℝ := by
  rw [femMassMatrix_def, Matrix.gramMass_apply]
  simp only [ContinuousLinearMap.coe_coe, W1p0.valueL_apply]

/-- Conforming $H_0^1(\Omega)$ FEM stiffness matrix
$(S_N)_{ij} = (\nabla \phi_j, \nabla \phi_i)_{L^2(\Omega)}$. -/
def femStiffnessMatrix {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ dirichletGradForm Omega (φ j) (φ i)

/-- Definitional unfolding of `femStiffnessMatrix`. -/
theorem femStiffnessMatrix_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) :
    femStiffnessMatrix φ = Matrix.of fun i j ↦ dirichletGradForm Omega (φ j) (φ i) := rfl

/-- Entry formula for `femStiffnessMatrix`. -/
@[simp, grind =]
theorem femStiffnessMatrix_apply {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (i j : Fin N) :
    femStiffnessMatrix φ i j = dirichletGradForm Omega (φ j) (φ i) := rfl

/-- Linear combination $\sum_{i=1}^N c_i \phi_i \in H_0^1(\Omega)$ in the finite element basis. -/
def femCombo {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (c : Fin N → ℝ) : W1p0 volume Omega 2 :=
  ∑ i : Fin N, c i • φ i

/-- Definitional unfolding of `femCombo`. -/
theorem femCombo_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (c : Fin N → ℝ) :
    femCombo φ c = ∑ i : Fin N, c i • φ i := rfl

/-- Zero coefficient vector maps to zero under `femCombo`. -/
@[simp]
theorem femCombo_zero {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) :
    femCombo φ 0 = 0 := by
  simp [femCombo_def]

/-- Additivity of `femCombo` in the coefficient vector. -/
@[simp]
theorem femCombo_add {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (c d : Fin N → ℝ) :
    femCombo φ (c + d) = femCombo φ c + femCombo φ d := by
  simp only [femCombo_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Subtractivity of `femCombo` in the coefficient vector. -/
@[simp]
theorem femCombo_sub {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (c d : Fin N → ℝ) :
    femCombo φ (c - d) = femCombo φ c - femCombo φ d := by
  simp only [femCombo_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- Negation under `femCombo`. -/
@[simp]
theorem femCombo_neg {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (c : Fin N → ℝ) :
    femCombo φ (-c) = -femCombo φ c := by
  simp only [femCombo_def, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `femCombo`. -/
@[simp]
theorem femCombo_smul {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (r : ℝ) (c : Fin N → ℝ) :
    femCombo φ (r • c) = r • femCombo φ c := by
  simp only [femCombo_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Injectivity of `femCombo` when the basis `φ` is linearly independent. -/
theorem femCombo_injective {N : ℕ} {φ : Fin N → W1p0 volume Omega 2}
    (hφ : LinearIndependent ℝ φ) : Function.Injective (femCombo φ) := fun c d hcd ↦ by
  have hzero : femCombo φ (c - d) = 0 := by rw [femCombo_sub, hcd, sub_self]
  ext i; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hφ (c - d) hzero i)

/-- $L^2(\Omega)$-value expansion of `femCombo φ c`. -/
theorem value_femCombo {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (c : Fin N → ℝ) :
    W1p.value (femCombo φ c : W1p volume Omega 2) =
      ∑ i : Fin N, c i • W1p.value (φ i : W1p volume Omega 2) := by
  simp only [← W1p0.valueL_apply, femCombo_def, map_sum, map_smul]

/-- The finite element subspace $V_N = \{ \sum_{i=1}^N c_i \phi_i : c \in \mathbb{R}^N \} \subset
H_0^1(\Omega)$. -/
def femSubspace {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) : Set (W1p0 volume Omega 2) :=
  Set.range (femCombo φ)

/-- Definitional unfolding of `femSubspace`. -/
theorem femSubspace_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) :
    femSubspace φ = Set.range (femCombo φ) := rfl

/-- Membership characterization for `femSubspace`. -/
@[simp]
theorem mem_femSubspace_iff {N : ℕ} (φ : Fin N → W1p0 volume Omega 2)
    (ψ : W1p0 volume Omega 2) :
    ψ ∈ femSubspace φ ↔ ∃ c : Fin N → ℝ, ψ = femCombo φ c := by
  simp only [femSubspace_def, Set.mem_range, eq_comm]

/-- Universal quantification over `femSubspace φ` reduces to quantification over coefficient
vectors `d : Fin N → ℝ`. -/
theorem forall_mem_femSubspace_iff {N : ℕ} (φ : Fin N → W1p0 volume Omega 2)
    (P : W1p0 volume Omega 2 → Prop) :
    (∀ ψ ∈ femSubspace φ, P ψ) ↔ ∀ d : Fin N → ℝ, P (femCombo φ d) :=
  Set.forall_mem_range

/-- Extensionality of `Fin N → ℝ` via dot products. -/
theorem forall_dotProduct_eq_iff {N : ℕ} (u v : Fin N → ℝ) :
    (∀ d : Fin N → ℝ, d ⬝ᵥ u = d ⬝ᵥ v) ↔ u = v :=
  ⟨fun h ↦ funext fun i ↦ by simpa [dotProduct, Pi.single_apply] using h (Pi.single i 1),
   fun h d ↦ by rw [h]⟩

/-- Quadratic/bilinear inner-product identity for `femMassMatrix`. -/
theorem dotProduct_mulVec_femMassMatrix {N : ℕ} (φ : Fin N → W1p0 volume Omega 2)
    (c d : Fin N → ℝ) :
    c ⬝ᵥ (femMassMatrix φ *ᵥ d) =
      ⟪W1p.value (femCombo φ d : W1p volume Omega 2),
        W1p.value (femCombo φ c : W1p volume Omega 2)⟫_ℝ := by
  rw [femMassMatrix_def, Matrix.dotProduct_mulVec_gramMass]
  simp only [ContinuousLinearMap.coe_coe, W1p0.valueL_apply, femCombo_def]

/-- Diagonal quadratic form of `femMassMatrix` equals squared $L^2(\Omega)$ norm. -/
theorem dotProduct_mulVec_femMassMatrix_self {N : ℕ} (φ : Fin N → W1p0 volume Omega 2)
    (c : Fin N → ℝ) :
    c ⬝ᵥ (femMassMatrix φ *ᵥ c) = ‖W1p.value (femCombo φ c : W1p volume Omega 2)‖ ^ 2 := by
  rw [dotProduct_mulVec_femMassMatrix, real_inner_self_eq_norm_sq]

/-- Left linearity of `dirichletGradForm` over `femCombo`. -/
theorem dirichletGradForm_femCombo_left {N : ℕ} (φ : Fin N → W1p0 volume Omega 2)
    (d : Fin N → ℝ) (v : W1p0 volume Omega 2) :
    dirichletGradForm Omega (femCombo φ d) v =
      ∑ j : Fin N, d j * dirichletGradForm Omega (φ j) v := by
  rw [dirichletGradForm_apply]
  have hgrad : W1p.gradient (femCombo φ d : W1p volume Omega 2) =
      ∑ j : Fin N, d j • W1p.gradient (φ j : W1p volume Omega 2) := by
    have hL : (W1p.gradientL (mu := volume) (Omega := Omega) (p := 2))
        ((w1p0Submodule volume Omega 2).toSubmodule.subtype (femCombo φ d)) =
        ∑ j : Fin N, d j • (W1p.gradientL (mu := volume) (Omega := Omega) (p := 2))
          ((w1p0Submodule volume Omega 2).toSubmodule.subtype (φ j)) := by
      simp only [femCombo_def, map_sum, map_smul]
    simpa only [W1p.gradientL_apply, Submodule.coe_subtype] using hL
  rw [hgrad, sum_inner]
  simp only [real_inner_smul_left, dirichletGradForm_apply]

/-- Right linearity of `dirichletGradForm` over `femCombo`. -/
theorem dirichletGradForm_femCombo_right {N : ℕ} (φ : Fin N → W1p0 volume Omega 2)
    (u : W1p0 volume Omega 2) (c : Fin N → ℝ) :
    dirichletGradForm Omega u (femCombo φ c) =
      ∑ i : Fin N, c i * dirichletGradForm Omega u (φ i) := by
  rw [dirichletGradForm_comm, dirichletGradForm_femCombo_left]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [dirichletGradForm_comm]

/-- Bilinear Dirichlet energy identity for `femStiffnessMatrix`. -/
theorem dotProduct_mulVec_femStiffnessMatrix {N : ℕ} (φ : Fin N → W1p0 volume Omega 2)
    (c d : Fin N → ℝ) :
    c ⬝ᵥ (femStiffnessMatrix φ *ᵥ d) = dirichletGradForm Omega (femCombo φ d) (femCombo φ c) := by
  rw [dirichletGradForm_femCombo_left]
  simp only [dotProduct, Matrix.mulVec, femStiffnessMatrix_apply,
    dirichletGradForm_femCombo_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Diagonal quadratic form of `femStiffnessMatrix` equals squared $L^2(\Omega)$ gradient norm. -/
theorem dotProduct_mulVec_femStiffnessMatrix_self {N : ℕ}
    (φ : Fin N → W1p0 volume Omega 2) (c : Fin N → ℝ) :
    c ⬝ᵥ (femStiffnessMatrix φ *ᵥ c) =
      ‖W1p.gradient (femCombo φ c : W1p volume Omega 2)‖ ^ 2 := by
  rw [dotProduct_mulVec_femStiffnessMatrix, dirichletGradForm_self]

/-- Injectivity of the $L^2(\Omega)$ value embedding `W1p0.valueL` on $H_0^1(\Omega)$. -/
theorem valueL_injective_w1p0 (Omega : Opens (EuclideanSpace ℝ (Fin 2))) :
    Function.Injective (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)) := by
  intro u v huv
  simp only [W1p0.valueL_apply] at huv
  exact Subtype.ext (W1p.ext_value huv)

/-- Poincaré coercivity of `dirichletGradForm` on $H_0^1(\Omega)$ for any bounded open planar
domain $\Omega \subset \mathbb{R}^2$. -/
theorem poincare_dirichletGradForm {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ lam₁ : ℝ, 0 < lam₁ ∧ ∀ u : W1p0 volume Omega 2,
      lam₁ * ‖W1p.value (u : W1p volume Omega 2)‖ ^ 2 ≤ dirichletGradForm Omega u u := by
  have hbdd' : @Bornology.IsBounded (EuclideanSpace ℝ (Fin 2)) PseudoMetricSpace.toBornology
      (Omega : Set (EuclideanSpace ℝ (Fin 2))) := by
    convert hOmega_bdd
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin 2))).mp hbdd'
  let R' : ℝ := max R 1
  have hR'pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hball : (Omega : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R' :=
    hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  let lam₁ : ℝ := ((2 * R') ^ 2)⁻¹
  refine ⟨lam₁, by positivity, fun u ↦ ?_⟩
  have hsq : ‖W1p.value (u : W1p volume Omega 2)‖ ^ 2 ≤
      (2 * R') ^ 2 * ‖W1p.gradient (u : W1p volume Omega 2)‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _)
      (W1p.norm_value_le_mul_norm_gradient_of_subset_ball (p := 2)
        (u := (u : W1p volume Omega 2)) hball u.2) 2
    rwa [mul_pow] at hpow
  rw [dirichletGradForm_self]
  calc lam₁ * ‖W1p.value (u : W1p volume Omega 2)‖ ^ 2
      ≤ lam₁ * ((2 * R') ^ 2 * ‖W1p.gradient (u : W1p volume Omega 2)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = ‖W1p.gradient (u : W1p volume Omega 2)‖ ^ 2 := by
        dsimp only [lam₁]
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (by positivity)), one_mul]

/-- Symmetry of the FEM mass matrix `femMassMatrix`. -/
theorem isSymm_femMassMatrix {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) :
    (femMassMatrix φ).IsSymm := by
  rw [femMassMatrix_def]
  exact Matrix.isSymm_gramMass _ φ

/-- Positive definiteness of `femMassMatrix` for linearly independent basis functions. -/
theorem posDef_femMassMatrix {N : ℕ} {φ : Fin N → W1p0 volume Omega 2}
    (hφ : LinearIndependent ℝ φ) : (femMassMatrix φ).PosDef := by
  rw [femMassMatrix_def]
  exact Matrix.posDef_gramMass hφ fun _ _ hxy ↦ Subtype.ext (valueL_injective_w1p0 Omega
    (by simpa using hxy))

/-- Invertibility of `femMassMatrix` for linearly independent basis functions. -/
theorem isUnit_femMassMatrix {N : ℕ} {φ : Fin N → W1p0 volume Omega 2}
    (hφ : LinearIndependent ℝ φ) : IsUnit (femMassMatrix φ) :=
  (posDef_femMassMatrix hφ).isUnit

/-- Symmetry of the FEM stiffness matrix `femStiffnessMatrix`. -/
theorem isSymm_femStiffnessMatrix {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) :
    (femStiffnessMatrix φ).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    rw [femStiffnessMatrix_apply, femStiffnessMatrix_apply, dirichletGradForm_comm]

/-- Positive definiteness of `femStiffnessMatrix` on bounded planar domains for linearly
independent $H_0^1(\Omega)$ basis functions. -/
theorem posDef_femStiffnessMatrix {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ) :
    (femStiffnessMatrix φ).PosDef := by
  obtain ⟨lam₁, hlam₁, hpoinc⟩ := poincare_dirichletGradForm hOmega_bdd
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_femStiffnessMatrix φ)) fun c hc ↦ ?_
  rw [star_trivial, dotProduct_mulVec_femStiffnessMatrix_self]
  have hne : W1p.value (femCombo φ c : W1p volume Omega 2) ≠ 0 := by
    intro h0
    have h0' : W1p0.valueL (femCombo φ c) = W1p0.valueL 0 := by
      rw [map_zero, W1p0.valueL_apply, h0]
    have hc0 : c = 0 :=
      femCombo_injective hφ ((valueL_injective_w1p0 Omega h0').trans (femCombo_zero φ).symm)
    exact hc hc0
  have hval_pos : 0 < ‖W1p.value (femCombo φ c : W1p volume Omega 2)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hne)
  have h1 := hpoinc (femCombo φ c)
  rw [dirichletGradForm_self] at h1
  exact lt_of_lt_of_le (mul_pos hlam₁ hval_pos) h1

/-- Invertibility of `femStiffnessMatrix` on bounded planar domains. -/
theorem isUnit_femStiffnessMatrix {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ) :
    IsUnit (femStiffnessMatrix φ) :=
  (posDef_femStiffnessMatrix hOmega_bdd hφ).isUnit

end FemMatrices

/-! ### 2. Whitened SPD Matrix, FEM Generator, and Kalman Conjugation -/

section WhitenedAndGenerator

variable {Omega : Opens (EuclideanSpace ℝ (Fin 2))}

/-- Symmetric positive semidefinite square root $M_N^{1/2}$ of `femMassMatrix φ`. -/
def femMassSqrt {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) : Matrix (Fin N) (Fin N) ℝ :=
  CFC.sqrt (femMassMatrix φ)

/-- Definitional unfolding of `femMassSqrt`. -/
theorem femMassSqrt_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) :
    femMassSqrt φ = CFC.sqrt (femMassMatrix φ) := rfl

/-- Symmetry of `femMassSqrt φ`. -/
theorem isSymm_femMassSqrt {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) :
    (femMassSqrt φ).IsSymm := by
  rw [femMassSqrt_def]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (femMassMatrix φ))).isHermitian.isSymm

/-- Square identity $M_N^{1/2} M_N^{1/2} = M_N$. -/
theorem femMassSqrt_mul_self {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) :
    femMassSqrt φ * femMassSqrt φ = femMassMatrix φ := by
  rw [femMassSqrt_def, femMassMatrix_def]
  exact CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_gramMass _ φ).nonneg

/-- Positive definiteness of `femMassSqrt φ` when `φ` is linearly independent. -/
theorem posDef_femMassSqrt {N : ℕ} {φ : Fin N → W1p0 volume Omega 2}
    (hφ : LinearIndependent ℝ φ) : (femMassSqrt φ).PosDef := by
  have hM := posDef_femMassMatrix hφ
  have hpsd : (femMassSqrt φ).PosSemidef := by
    rw [femMassSqrt_def]
    exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (femMassMatrix φ))
  have hdet : (femMassSqrt φ).det ≠ 0 := fun h0 ↦ by
    have hpos := hM.det_pos
    rw [← femMassSqrt_mul_self φ, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact hpsd.posDef_iff_det_ne_zero.mpr hdet

/-- Invertibility of `femMassSqrt φ`. -/
theorem isUnit_femMassSqrt {N : ℕ} {φ : Fin N → W1p0 volume Omega 2}
    (hφ : LinearIndependent ℝ φ) : IsUnit (femMassSqrt φ) :=
  (posDef_femMassSqrt hφ).isUnit

/-- Right inverse identity $M_N^{1/2} M_N^{-1/2} = I$. -/
theorem femMassSqrt_mul_inv {N : ℕ} {φ : Fin N → W1p0 volume Omega 2}
    (hφ : LinearIndependent ℝ φ) : femMassSqrt φ * (femMassSqrt φ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_femMassSqrt hφ))

/-- Left inverse identity $M_N^{-1/2} M_N^{1/2} = I$. -/
theorem inv_femMassSqrt_mul {N : ℕ} {φ : Fin N → W1p0 volume Omega 2}
    (hφ : LinearIndependent ℝ φ) : (femMassSqrt φ)⁻¹ * femMassSqrt φ = 1 :=
  Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_femMassSqrt hφ))

/-- Symmetry of $M_N^{-1/2}$. -/
theorem isSymm_inv_femMassSqrt {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) :
    (femMassSqrt φ)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_femMassSqrt φ).eq]

/-- Isometric identification $\|\sum_i c_i \phi_i\|_{L^2(\Omega)} = \|M_N^{1/2} c\|_{\ell^2}$. -/
theorem norm_value_femCombo_eq {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (c : Fin N → ℝ) :
    ‖W1p.value (femCombo φ c : W1p volume Omega 2)‖ = ‖WithLp.toLp 2 (femMassSqrt φ *ᵥ c)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← dotProduct_mulVec_femMassMatrix_self, EuclideanSpace.real_norm_sq_eq]
  have hdot : ∑ i : Fin N, ((WithLp.toLp 2 (femMassSqrt φ *ᵥ c)).ofLp i) ^ 2 =
      (femMassSqrt φ *ᵥ c) ⬝ᵥ (femMassSqrt φ *ᵥ c) := by simp [dotProduct, sq]
  rw [hdot, Matrix.dotProduct_mulVec (femMassSqrt φ *ᵥ c) (femMassSqrt φ) c,
    ← Matrix.mulVec_transpose, (isSymm_femMassSqrt φ).eq, Matrix.mulVec_mulVec,
    femMassSqrt_mul_self, dotProduct_comm]

/-- Whitened FEM stiffness matrix $D_N = M_N^{-1/2} S_N M_N^{-1/2}$. -/
def femWhitenedMatrix {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) : Matrix (Fin N) (Fin N) ℝ :=
  (femMassSqrt φ)⁻¹ * femStiffnessMatrix φ * (femMassSqrt φ)⁻¹

/-- Definitional unfolding of `femWhitenedMatrix`. -/
theorem femWhitenedMatrix_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) :
    femWhitenedMatrix φ = (femMassSqrt φ)⁻¹ * femStiffnessMatrix φ * (femMassSqrt φ)⁻¹ := rfl

/-- Symmetry of `femWhitenedMatrix φ`. -/
theorem isSymm_femWhitenedMatrix {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) :
    (femWhitenedMatrix φ).IsSymm := by
  rw [femWhitenedMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_inv_femMassSqrt φ).eq, (isSymm_femStiffnessMatrix φ).eq, Matrix.mul_assoc]

/-- Quadratic form identity $\langle x, D_N x \rangle_{\ell^2} =
\langle \nabla (\sum_i (M_N^{-1/2} x)_i \phi_i), \nabla (\sum_i (M_N^{-1/2} x)_i \phi_i)
\rangle_{L^2}$. -/
theorem inner_femWhitenedMatrix_toEuclideanLin {N : ℕ}
    (φ : Fin N → W1p0 volume Omega 2) (x : EuclideanSpace ℝ (Fin N)) :
    ⟪x, (femWhitenedMatrix φ).toEuclideanLin x⟫_ℝ =
      dirichletGradForm Omega (femCombo φ ((femMassSqrt φ)⁻¹ *ᵥ x.ofLp))
        (femCombo φ ((femMassSqrt φ)⁻¹ *ᵥ x.ofLp)) := by
  have hinner : ⟪x, (femWhitenedMatrix φ).toEuclideanLin x⟫_ℝ =
      x.ofLp ⬝ᵥ (femWhitenedMatrix φ *ᵥ x.ofLp) := by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
  rw [hinner, femWhitenedMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (isSymm_inv_femMassSqrt φ).eq, dotProduct_mulVec_femStiffnessMatrix]

/-- Positive definiteness of `femWhitenedMatrix φ`. -/
theorem posDef_femWhitenedMatrix {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ) :
    (femWhitenedMatrix φ).PosDef := by
  have hS := posDef_femStiffnessMatrix hOmega_bdd hφ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_femWhitenedMatrix φ)) fun c hc ↦ ?_
  rw [star_trivial, femWhitenedMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (isSymm_inv_femMassSqrt φ).eq]
  have hne : (femMassSqrt φ)⁻¹ *ᵥ c ≠ 0 := fun h0 ↦ hc <| by
    have hmul : femMassSqrt φ *ᵥ ((femMassSqrt φ)⁻¹ *ᵥ c) = 0 := by rw [h0, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, femMassSqrt_mul_inv hφ, Matrix.one_mulVec] at hmul
  simpa only [star_trivial] using hS.dotProduct_mulVec_pos hne

/-- Mesh-independent Poincaré lower bound $\lambda_1 \|x\|_{\ell^2}^2 \le \langle x, D_N x
\rangle_{\ell^2}$ for all linearly independent $H_0^1(\Omega)$ bases. -/
theorem rayleigh_lower_femWhitenedMatrix {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ lam₁ : ℝ, 0 < lam₁ ∧ ∀ {N : ℕ} {φ : Fin N → W1p0 volume Omega 2},
      LinearIndependent ℝ φ → ∀ x : EuclideanSpace ℝ (Fin N),
        lam₁ * ‖x‖ ^ 2 ≤ ⟪x, (femWhitenedMatrix φ).toEuclideanLin x⟫_ℝ := by
  obtain ⟨lam₁, hlam₁, hpoinc⟩ := poincare_dirichletGradForm hOmega_bdd
  refine ⟨lam₁, hlam₁, fun {N} {φ} hφ x ↦ ?_⟩
  rw [inner_femWhitenedMatrix_toEuclideanLin]
  have h1 := hpoinc (femCombo φ ((femMassSqrt φ)⁻¹ *ᵥ x.ofLp))
  have hnorm : ‖WithLp.toLp 2 ((femMassSqrt φ * (femMassSqrt φ)⁻¹) *ᵥ x.ofLp)‖ = ‖x‖ := by
    rw [femMassSqrt_mul_inv hφ, Matrix.one_mulVec]
  rw [norm_value_femCombo_eq, Matrix.mulVec_mulVec, hnorm] at h1
  exact h1

/-- Discrete FEM elliptic operator $A_{h,N} = M_N^{-1} S_N$. -/
def femOp {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) : Matrix (Fin N) (Fin N) ℝ :=
  (femMassMatrix φ)⁻¹ * femStiffnessMatrix φ

/-- Definitional unfolding of `femOp`. -/
theorem femOp_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) :
    femOp φ = (femMassMatrix φ)⁻¹ * femStiffnessMatrix φ := rfl

/-- Similarity conjugation $M_N^{1/2} A_{h,N} M_N^{-1/2} = D_N$. -/
theorem femMassSqrt_mul_femOp_mul_inv {N : ℕ} {φ : Fin N → W1p0 volume Omega 2}
    (hφ : LinearIndependent ℝ φ) :
    femMassSqrt φ * femOp φ * (femMassSqrt φ)⁻¹ = femWhitenedMatrix φ := by
  have hM := Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_femMassMatrix hφ)
  have h1 : femMassSqrt φ * (femMassMatrix φ)⁻¹ =
      ((femMassSqrt φ)⁻¹ * (femMassSqrt φ * femMassSqrt φ)) * (femMassMatrix φ)⁻¹ := by
    rw [← Matrix.mul_assoc, inv_femMassSqrt_mul hφ, Matrix.one_mul]
  rw [femOp_def, femWhitenedMatrix_def, ← Matrix.mul_assoc, h1, femMassSqrt_mul_self,
    Matrix.mul_assoc (femMassSqrt φ)⁻¹ (femMassMatrix φ), Matrix.mul_nonsing_inv _ hM,
    Matrix.mul_one]

/-- First-order FEM system generator $A_N = \begin{pmatrix} 0 & A_{h,N} \\ -A_{h,N} &
-\rho A_{h,N} \end{pmatrix}$. -/
def femGenerator {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  dampedPlateGenerator (femOp φ) rho

/-- Block formula for `femGenerator`. -/
theorem femGenerator_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ) :
    femGenerator φ rho = Matrix.fromBlocks 0 (femOp φ) (-femOp φ) (-rho • femOp φ) := by
  rw [femGenerator, dampedPlateGenerator_def]

/-- FEM control input matrix $B_N = \begin{pmatrix} 0 \\ I \end{pmatrix}$. -/
def femInput (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N) ℝ :=
  dampedPlateInput (Fin N)

/-- Block formula for `femInput`. -/
theorem femInput_def (N : ℕ) : femInput N = Matrix.fromRows 0 1 := by
  rw [femInput, dampedPlateInput_def]

/-- Block Kalman controllability matrix $K_N = [B_N, A_N B_N]$ for the FEM system. -/
def femKalman {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  dampedPlateKalman (femOp φ) rho

/-- Block formula for `femKalman`. -/
theorem femKalman_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ) :
    femKalman φ rho = Matrix.fromBlocks 0 (femOp φ) 1 (-rho • femOp φ) := by
  rw [femKalman, dampedPlateKalman_def]

/-- Explicit inverse $K_N^{-1} = \begin{pmatrix} \rho I & I \\ S_N^{-1} M_N & 0 \end{pmatrix}$
of the FEM Kalman matrix. -/
def femKalmanInv {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (rho • 1) 1 ((femStiffnessMatrix φ)⁻¹ * femMassMatrix φ) 0

/-- Block formula for `femKalmanInv`. -/
theorem femKalmanInv_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ) :
    femKalmanInv φ rho =
      Matrix.fromBlocks (rho • 1) 1 ((femStiffnessMatrix φ)⁻¹ * femMassMatrix φ) 0 := rfl

/-- Reindexed FEM Kalman inverse on `(Fin 2 × Fin N) × (Fin N ⊕ Fin N)`. -/
def femKalmanBlockInv {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ) :
    Matrix (Fin 2 × Fin N) (Fin N ⊕ Fin N) ℝ :=
  (femKalmanInv φ rho).submatrix (finTwoProdEquivSum (Fin N)) id

/-- Definitional unfolding of `femKalmanBlockInv`. -/
theorem femKalmanBlockInv_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ) :
    femKalmanBlockInv φ rho = (femKalmanInv φ rho).submatrix (finTwoProdEquivSum (Fin N)) id := rfl

/-- Right inverse identity $K_N K_N^{-1} = I$. -/
theorem femKalman_mul_inv {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ) (rho : ℝ) :
    femKalman φ rho * femKalmanInv φ rho = 1 := by
  have hM := Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_femMassMatrix hφ)
  have hS := Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_femStiffnessMatrix hOmega_bdd hφ)
  have hprod : femOp φ * ((femStiffnessMatrix φ)⁻¹ * femMassMatrix φ) = 1 := by
    rw [femOp_def, Matrix.mul_assoc, ← Matrix.mul_assoc (femStiffnessMatrix φ),
      Matrix.mul_nonsing_inv _ hS, Matrix.one_mul, Matrix.nonsing_inv_mul _ hM]
  rw [femKalman_def, femKalmanInv_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1 <;> simp [hprod]

/-- Left inverse identity $K_N^{-1} K_N = I$. -/
theorem femKalmanInv_mul {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ) (rho : ℝ) :
    femKalmanInv φ rho * femKalman φ rho = 1 := by
  have hM := Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_femMassMatrix hφ)
  have hS := Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_femStiffnessMatrix hOmega_bdd hφ)
  have hprod : ((femStiffnessMatrix φ)⁻¹ * femMassMatrix φ) * femOp φ = 1 := by
    rw [femOp_def, Matrix.mul_assoc, ← Matrix.mul_assoc (femMassMatrix φ),
      Matrix.mul_nonsing_inv _ hM, Matrix.one_mul, Matrix.nonsing_inv_mul _ hS]
  rw [femKalmanInv_def, femKalman_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1 <;> simp [hprod]

/-- Block-diagonal whitening conjugation matrix $P_N = \mathrm{diag}(M_N^{1/2},
M_N^{1/2})$. -/
def femConjMatrix {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (femMassSqrt φ) 0 0 (femMassSqrt φ)

/-- Block formula for `femConjMatrix`. -/
theorem femConjMatrix_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) :
    femConjMatrix φ = Matrix.fromBlocks (femMassSqrt φ) 0 0 (femMassSqrt φ) := rfl

/-- Explicit inverse $P_N^{-1} = \mathrm{diag}(M_N^{-1/2}, M_N^{-1/2})$. -/
theorem femConjMatrix_inv {N : ℕ} {φ : Fin N → W1p0 volume Omega 2}
    (hφ : LinearIndependent ℝ φ) :
    (femConjMatrix φ)⁻¹ = Matrix.fromBlocks (femMassSqrt φ)⁻¹ 0 0 (femMassSqrt φ)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [femConjMatrix_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1 <;> simp [femMassSqrt_mul_inv hφ]

/-- Invertibility of `femConjMatrix φ`. -/
theorem isUnit_femConjMatrix {N : ℕ} {φ : Fin N → W1p0 volume Omega 2}
    (hφ : LinearIndependent ℝ φ) : IsUnit (femConjMatrix φ) := by
  refine ⟨⟨femConjMatrix φ, (femConjMatrix φ)⁻¹, ?_, ?_⟩, rfl⟩ <;>
  · rw [femConjMatrix_inv hφ, femConjMatrix_def, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one]
    congr 1 <;> simp [femMassSqrt_mul_inv hφ, inv_femMassSqrt_mul hφ]

/-- Similarity conjugation $P_N A_N P_N^{-1} = \widehat{A}_N$ to the whitened generator. -/
theorem femConjMatrix_mul_femGenerator_mul_inv {N : ℕ}
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ) (rho : ℝ) :
    femConjMatrix φ * femGenerator φ rho * (femConjMatrix φ)⁻¹ =
      dampedPlateGenerator (femWhitenedMatrix φ) rho := by
  rw [femConjMatrix_inv hφ, femConjMatrix_def, femGenerator_def, dampedPlateGenerator_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1 <;> simp [femMassSqrt_mul_femOp_mul_inv hφ]

/-- Similarity conjugation $P_N K_N^{-1} P_N^{-1} = \widehat{K}_N^{-1}$. -/
theorem femConjMatrix_mul_femKalmanInv_mul_inv {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ) (rho : ℝ) :
    femConjMatrix φ * femKalmanInv φ rho * (femConjMatrix φ)⁻¹ =
      dampedPlateKalmanInv (femWhitenedMatrix φ) rho := by
  have hS := Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_femStiffnessMatrix hOmega_bdd hφ)
  have hDinv : (femWhitenedMatrix φ)⁻¹ =
      femMassSqrt φ * (femStiffnessMatrix φ)⁻¹ * femMassSqrt φ := by
    refine Matrix.inv_eq_right_inv ?_; rw [femWhitenedMatrix_def]
    calc ((femMassSqrt φ)⁻¹ * femStiffnessMatrix φ * (femMassSqrt φ)⁻¹) *
          (femMassSqrt φ * (femStiffnessMatrix φ)⁻¹ * femMassSqrt φ)
        = (femMassSqrt φ)⁻¹ * (femStiffnessMatrix φ * ((femMassSqrt φ)⁻¹ * femMassSqrt φ) *
            (femStiffnessMatrix φ)⁻¹) * femMassSqrt φ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [inv_femMassSqrt_mul hφ, Matrix.mul_one, Matrix.mul_nonsing_inv _ hS, Matrix.mul_one,
            inv_femMassSqrt_mul hφ]
  have h21 : femMassSqrt φ * ((femStiffnessMatrix φ)⁻¹ * femMassMatrix φ) *
      (femMassSqrt φ)⁻¹ = (femWhitenedMatrix φ)⁻¹ := by
    rw [hDinv, ← femMassSqrt_mul_self φ]; simp only [Matrix.mul_assoc]
    rw [femMassSqrt_mul_inv hφ, Matrix.mul_one]
  rw [femConjMatrix_inv hφ, femConjMatrix_def, femKalmanInv_def, dampedPlateKalmanInv_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1 <;> simp [femMassSqrt_mul_inv hφ, h21]

private lemma kalmanBlockMatrix_dampedPlate_eq_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (rho : ℝ) :
    kalmanBlockMatrix 1 (dampedPlateGenerator D rho) (dampedPlateInput ι) =
      (dampedPlateKalman D rho).submatrix id (finTwoProdEquivSum ι) := by
  ext r ⟨j, c⟩; rw [kalmanBlockMatrix_apply, Matrix.submatrix_apply, id_eq]; fin_cases j
  · simp only [pow_zero, Matrix.one_mul, dampedPlateInput_def, dampedPlateKalman_def]
    cases r <;> simp [Matrix.fromBlocks]
  · simp only [pow_one, dampedPlateGenerator_mul_dampedPlateInput, dampedPlateKalman_def]
    cases r <;> simp [Matrix.fromBlocks]

/-- Right inverse identity `[B_N, A_N B_N] * femKalmanBlockInv = 1`. -/
theorem kalmanBlockMatrix_femGenerator_mul_femKalmanBlockInv {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ) (rho : ℝ) :
    kalmanBlockMatrix 1 (femGenerator φ rho) (femInput N) * femKalmanBlockInv φ rho = 1 := by
  rw [femGenerator, femInput, kalmanBlockMatrix_dampedPlate_eq_submatrix, femKalmanBlockInv_def]
  ext r s; rw [Matrix.mul_apply]; simp only [Matrix.submatrix_apply, id_eq]
  have hkeq : dampedPlateKalman (femOp φ) rho = femKalman φ rho := rfl; simp_rw [hkeq]
  rw [Fintype.sum_equiv (finTwoProdEquivSum (Fin N)) _
    (fun k ↦ femKalman φ rho r k * femKalmanInv φ rho k s) (fun _ ↦ rfl)]
  change (femKalman φ rho * femKalmanInv φ rho) r s = _
  rw [femKalman_mul_inv hOmega_bdd hφ rho]

/-- Left inverse identity `femKalmanBlockInv * [B_N, A_N B_N] = 1`. -/
theorem femKalmanBlockInv_mul_kalmanBlockMatrix_femGenerator {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ) (rho : ℝ) :
    femKalmanBlockInv φ rho * kalmanBlockMatrix 1 (femGenerator φ rho) (femInput N) = 1 := by
  rw [femGenerator, femInput, kalmanBlockMatrix_dampedPlate_eq_submatrix, femKalmanBlockInv_def]
  ext p q; rw [Matrix.mul_apply]; simp only [Matrix.submatrix_apply, id_eq]
  have hkeq : dampedPlateKalman (femOp φ) rho = femKalman φ rho := rfl; simp_rw [hkeq]
  change (femKalmanInv φ rho * femKalman φ rho)
      (finTwoProdEquivSum (Fin N) p) (finTwoProdEquivSum (Fin N) q) = _
  rw [femKalmanInv_mul hOmega_bdd hφ rho, Matrix.one_apply, Matrix.one_apply]
  simp [(finTwoProdEquivSum (Fin N)).apply_eq_iff_eq]

end WhitenedAndGenerator

/-! ### 3. Equivalence of `\eqref{ASOLREPFEM}`, `\eqref{FEMMainNCq}`, and `\eqref{FEMVF}` -/

section SemidiscreteEquivalence

variable {Omega : Opens (EuclideanSpace ℝ (Fin 2))}

/-- Variation-of-constants state vector $Y_N(t) = e^{t A_N} Y_{0,N} + \int_0^t e^{(t-s) A_N} B_N
\zeta(s)\,ds$. -/
def femCoeffSolution {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ)
    (f g : Fin N → ℝ) (ζ : ℝ → Fin N → ℝ) (t : ℝ) : Fin N ⊕ Fin N → ℝ :=
  Matrix.linearVariationOfConstants (femGenerator φ rho) (fun s ↦ femInput N *ᵥ ζ s) 0
    (Sum.elim f g) t

/-- Definitional unfolding of `femCoeffSolution`. -/
theorem femCoeffSolution_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ)
    (f g : Fin N → ℝ) (ζ : ℝ → Fin N → ℝ) (t : ℝ) :
    femCoeffSolution φ rho f g ζ t =
      Matrix.linearVariationOfConstants (femGenerator φ rho) (fun s ↦ femInput N *ᵥ ζ s) 0
        (Sum.elim f g) t := rfl

/-- Displacement coefficient component $\xi(t)$ of `femCoeffSolution`. -/
def femCoeffPos {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ)
    (f g : Fin N → ℝ) (ζ : ℝ → Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  fun i ↦ femCoeffSolution φ rho f g ζ t (Sum.inl i)

/-- Velocity coefficient component $\widetilde{\xi}(t)$ of `femCoeffSolution`. -/
def femCoeffVel {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ)
    (f g : Fin N → ℝ) (ζ : ℝ → Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  fun i ↦ femCoeffSolution φ rho f g ζ t (Sum.inr i)

/-- Initial condition at $t = 0$ for `femCoeffPos` and `femCoeffVel`. -/
theorem femCoeffSolution_zero {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ)
    (f g : Fin N → ℝ) (ζ : ℝ → Fin N → ℝ) :
    femCoeffPos φ rho f g ζ 0 = f ∧ femCoeffVel φ rho f g ζ 0 = g := by
  constructor <;> ext i <;>
    simp [femCoeffPos, femCoeffVel, femCoeffSolution_def, Matrix.linearVariationOfConstants_self]

private lemma contDiff_exp_smul_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (v : α → ℝ) :
    ContDiff ℝ ⊤ (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ v) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A; let x₀ : EuclideanSpace ℝ α := WithLp.toLp 2 v
  let ev : EuclideanSpace ℝ α →L[ℝ] (α → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (α → ℝ)).toContinuousLinearEquiv
  have hfn : (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ v) =
      fun s ↦ ev (NormedSpace.exp (s • L) x₀) := funext fun s ↦ by
    change _ = (NormedSpace.exp (s • L) x₀).ofLp; rw [← Matrix.toEuclideanCLM_exp_smul]; rfl
  rw [hfn]
  have han : AnalyticOnNhd ℝ (fun M : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α ↦
      NormedSpace.exp M) Set.univ := fun M _ ↦ NormedSpace.exp_analytic M
  exact ev.contDiff.comp
    ((han.contDiff.comp (contDiff_id.smul contDiff_const)).clm_apply contDiff_const)

private lemma hasDerivAt_linearVariationOfConstants_cont {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) {f : ℝ → α → ℝ} (hf : Continuous f) (x₀ : α → ℝ) (t : ℝ) :
    HasDerivAt (Matrix.linearVariationOfConstants A f 0 x₀)
      (A *ᵥ Matrix.linearVariationOfConstants A f 0 x₀ t + f t) t := by
  have hM : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const A s).continuousAt
  let g : ℝ → α → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ f s
  have hg_cont : Continuous g := continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp (hM.comp continuous_neg))).mul
      ((continuous_apply j).comp hf)
  have hY : Matrix.linearVariationOfConstants A f 0 x₀ =
      fun s ↦ NormedSpace.exp (s • A) *ᵥ (x₀ + ∫ u in (0 : ℝ)..s, g u) := by
    ext s i; rw [Matrix.linearVariationOfConstants_def, sub_zero, Matrix.mulVec_add]
    have hcomm : (∫ u in (0 : ℝ)..s, NormedSpace.exp (s • A) *ᵥ g u) =
        NormedSpace.exp (s • A) *ᵥ (∫ u in (0 : ℝ)..s, g u) :=
      (NormedSpace.exp (s • A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm
        (hg_cont.intervalIntegrable 0 s)
    have hint_eq : (∫ u in (0 : ℝ)..s, NormedSpace.exp ((s - u) • A) *ᵥ f u) =
        ∫ u in (0 : ℝ)..s, NormedSpace.exp (s • A) *ᵥ g u := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [g, Matrix.mulVec_mulVec, sub_eq_add_neg, add_smul]
      rw [Matrix.exp_add_of_commute (s • A) ((-u) • A)
        (((Commute.refl A).smul_left s).smul_right (-u))]
    rw [hint_eq, hcomm]
  rw [hY]
  have hMd := hasDerivAt_exp_smul_const' A t
  have hprim : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, g u) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (nhds t)) hg_cont.continuousAt
  have hv := hprim.const_add x₀
  have hprod : HasDerivAt (fun s ↦ NormedSpace.exp (s • A) *ᵥ (x₀ + ∫ u in (0 : ℝ)..s, g u))
      ((A * NormedSpace.exp (t • A)) *ᵥ (x₀ + ∫ u in (0 : ℝ)..t, g u) +
        NormedSpace.exp (t • A) *ᵥ g t) t := by
    rw [hasDerivAt_pi]; intro i
    exact (HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
      ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hMd) i)) l).mul ((hasDerivAt_pi.mp hv) l)).congr_deriv
      (by simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib])
  refine hprod.congr_deriv ?_
  have hcancel : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute (t • A) ((-t) • A)
      (((Commute.refl A).smul_left t).smul_right (-t)), ← add_smul, add_neg_cancel,
      zero_smul, NormedSpace.exp_zero]
  have hYt : NormedSpace.exp (t • A) *ᵥ (x₀ + ∫ u in (0 : ℝ)..t, g u) =
      Matrix.linearVariationOfConstants A f 0 x₀ t := (congrFun hY t).symm
  dsimp only
  rw [← Matrix.mulVec_mulVec (x₀ + ∫ u in (0 : ℝ)..t, g u) A (NormedSpace.exp (t • A)), hYt,
    show NormedSpace.exp (t • A) *ᵥ g t = f t by
      simp only [g, Matrix.mulVec_mulVec, hcancel, Matrix.one_mulVec]]

/-- Differentiation of `femCoeffSolution`: `femCoeffPos` and `femCoeffVel` satisfy the
coupled first-order FEM ODE system. -/
theorem hasDerivAt_femCoeffSolution {N : ℕ} (φ : Fin N → W1p0 volume Omega 2)
    (rho : ℝ) (f g : Fin N → ℝ) {ζ : ℝ → Fin N → ℝ} (hζ : Continuous ζ) (t : ℝ) :
    HasDerivAt (femCoeffPos φ rho f g ζ) (femOp φ *ᵥ femCoeffVel φ rho f g ζ t) t ∧
    HasDerivAt (femCoeffVel φ rho f g ζ)
      (-(femOp φ *ᵥ femCoeffPos φ rho f g ζ t) -
        rho • (femOp φ *ᵥ femCoeffVel φ rho f g ζ t) + ζ t) t ∧
    (femCoeffPos φ rho f g ζ 0 = f ∧ femCoeffVel φ rho f g ζ 0 = g) := by
  have hBcont : Continuous fun s : ℝ ↦ femInput N *ᵥ ζ s :=
    continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp hζ)
  have hd := hasDerivAt_linearVariationOfConstants_cont (femGenerator φ rho) hBcont
    (Sum.elim f g) t
  have heq : Matrix.linearVariationOfConstants (femGenerator φ rho) (fun s ↦ femInput N *ᵥ ζ s)
      0 (Sum.elim f g) t = Sum.elim (femCoeffPos φ rho f g ζ t) (femCoeffVel φ rho f g ζ t) := by
    ext s; cases s <;> rfl
  refine ⟨?_, ?_, femCoeffSolution_zero φ rho f g ζ⟩
  · rw [hasDerivAt_pi]; intro i
    refine ((hasDerivAt_pi.mp hd) (Sum.inl i)).congr_deriv ?_
    rw [Pi.add_apply, heq, femGenerator_def, Matrix.fromBlocks_mulVec, femInput_def]; simp
  · rw [hasDerivAt_pi]; intro i
    refine ((hasDerivAt_pi.mp hd) (Sum.inr i)).congr_deriv ?_
    rw [Pi.add_apply, heq, femGenerator_def, Matrix.fromBlocks_mulVec, femInput_def]
    simp [Matrix.neg_mulVec, Matrix.smul_mulVec, sub_eq_add_neg]

private lemma hasDerivAt_value_femCombo {N : ℕ} (φ : Fin N → W1p0 volume Omega 2)
    {ξ : ℝ → Fin N → ℝ} {ξ' : Fin N → ℝ} {t : ℝ} (hξ : HasDerivAt ξ ξ' t) :
    HasDerivAt (fun s ↦ W1p.value (femCombo φ (ξ s) : W1p volume Omega 2))
      (W1p.value (femCombo φ ξ' : W1p volume Omega 2)) t := by
  simp_rw [value_femCombo]
  exact HasDerivAt.fun_sum fun i _ ↦
    ((hasDerivAt_pi.mp hξ) i).smul_const (W1p.value (φ i : W1p volume Omega 2))

private lemma femCoeffODE_imp_variational {N : ℕ} {φ : Fin N → W1p0 volume Omega 2}
    (hφ : LinearIndependent ℝ φ) (rho : ℝ) (f g : Fin N → ℝ)
    (ξ ξtilde ζ ξ' ξtilde' : ℝ → Fin N → ℝ)
    (h : (∀ t, ξ' t = femOp φ *ᵥ ξtilde t) ∧
      (∀ t, ξtilde' t = -(femOp φ *ᵥ ξ t) - rho • (femOp φ *ᵥ ξtilde t) + ζ t) ∧
      (ξ 0 = f ∧ ξtilde 0 = g)) :
    (∀ t (d : Fin N → ℝ),
      ⟪W1p.value (femCombo φ (ξ' t) : W1p volume Omega 2),
          W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ =
        dirichletGradForm Omega (femCombo φ (ξtilde t)) (femCombo φ d)) ∧
    (∀ t (d : Fin N → ℝ),
      ⟪W1p.value (femCombo φ (ξtilde' t) : W1p volume Omega 2),
          W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ =
        -dirichletGradForm Omega (femCombo φ (ξ t)) (femCombo φ d) -
          rho * dirichletGradForm Omega (femCombo φ (ξtilde t)) (femCombo φ d) +
          ⟪W1p.value (femCombo φ (ζ t) : W1p volume Omega 2),
            W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ) ∧
    (femCombo φ (ξ 0) = femCombo φ f ∧ femCombo φ (ξtilde 0) = femCombo φ g) := by
  have hM := Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_femMassMatrix hφ)
  have hMMinv : femMassMatrix φ * (femMassMatrix φ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hM
  have hMop : ∀ v : Fin N → ℝ, femMassMatrix φ *ᵥ (femOp φ *ᵥ v) = femStiffnessMatrix φ *ᵥ v :=
    fun v ↦ by rw [femOp_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hMMinv, Matrix.one_mul]
  obtain ⟨h1, h2, h0⟩ := h
  refine ⟨fun t d ↦ ?_, fun t d ↦ ?_, ⟨congrArg (femCombo φ) h0.1, congrArg (femCombo φ) h0.2⟩⟩
  · have ha := congrArg (fun v ↦ d ⬝ᵥ (femMassMatrix φ *ᵥ v)) (h1 t)
    rwa [dotProduct_mulVec_femMassMatrix, hMop, dotProduct_mulVec_femStiffnessMatrix] at ha
  · calc ⟪W1p.value (femCombo φ (ξtilde' t) : W1p volume Omega 2),
            W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ
        = d ⬝ᵥ (femMassMatrix φ *ᵥ ξtilde' t) :=
          (dotProduct_mulVec_femMassMatrix φ d (ξtilde' t)).symm
      _ = d ⬝ᵥ (femMassMatrix φ *ᵥ
            (-(femOp φ *ᵥ ξ t) - rho • (femOp φ *ᵥ ξtilde t) + ζ t)) := by rw [h2 t]
      _ = -(d ⬝ᵥ (femStiffnessMatrix φ *ᵥ ξ t)) -
            rho * (d ⬝ᵥ (femStiffnessMatrix φ *ᵥ ξtilde t)) +
            d ⬝ᵥ (femMassMatrix φ *ᵥ ζ t) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul,
            hMop, hMop, dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul,
            smul_eq_mul]
      _ = -dirichletGradForm Omega (femCombo φ (ξ t)) (femCombo φ d) -
            rho * dirichletGradForm Omega (femCombo φ (ξtilde t)) (femCombo φ d) +
            ⟪W1p.value (femCombo φ (ζ t) : W1p volume Omega 2),
              W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ :=
          congrArg₂ (· + ·)
            (congrArg₂ (· - ·)
              (congrArg Neg.neg (dotProduct_mulVec_femStiffnessMatrix φ d (ξ t)))
              (congrArg (rho * ·) (dotProduct_mulVec_femStiffnessMatrix φ d (ξtilde t))))
            (dotProduct_mulVec_femMassMatrix φ d (ζ t))

private lemma femCoeffODE_of_variational {N : ℕ} {φ : Fin N → W1p0 volume Omega 2}
    (hφ : LinearIndependent ℝ φ) (rho : ℝ) (f g : Fin N → ℝ)
    (ξ ξtilde ζ ξ' ξtilde' : ℝ → Fin N → ℝ)
    (h : (∀ t (d : Fin N → ℝ),
      ⟪W1p.value (femCombo φ (ξ' t) : W1p volume Omega 2),
          W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ =
        dirichletGradForm Omega (femCombo φ (ξtilde t)) (femCombo φ d)) ∧
      (∀ t (d : Fin N → ℝ),
        ⟪W1p.value (femCombo φ (ξtilde' t) : W1p volume Omega 2),
            W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ =
          -dirichletGradForm Omega (femCombo φ (ξ t)) (femCombo φ d) -
            rho * dirichletGradForm Omega (femCombo φ (ξtilde t)) (femCombo φ d) +
            ⟪W1p.value (femCombo φ (ζ t) : W1p volume Omega 2),
              W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ) ∧
      (femCombo φ (ξ 0) = femCombo φ f ∧ femCombo φ (ξtilde 0) = femCombo φ g)) :
    (∀ t, ξ' t = femOp φ *ᵥ ξtilde t) ∧
    (∀ t, ξtilde' t = -(femOp φ *ᵥ ξ t) - rho • (femOp φ *ᵥ ξtilde t) + ζ t) ∧
    (ξ 0 = f ∧ ξtilde 0 = g) := by
  have hM := Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_femMassMatrix hφ)
  have hMinvM : (femMassMatrix φ)⁻¹ * femMassMatrix φ = 1 := Matrix.nonsing_inv_mul _ hM
  have hMMinv : femMassMatrix φ * (femMassMatrix φ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hM
  have hM_mul : ∀ u v : Fin N → ℝ, u = (femMassMatrix φ)⁻¹ *ᵥ v ↔ femMassMatrix φ *ᵥ u = v :=
    fun u v ↦ ⟨fun h ↦ by rw [h, Matrix.mulVec_mulVec, hMMinv, Matrix.one_mulVec],
      fun h ↦ by rw [← h, Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec]⟩
  obtain ⟨h1, h2, h0⟩ := h
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ⟨femCombo_injective hφ h0.1, femCombo_injective hφ h0.2⟩⟩
  · rw [femOp_def, ← Matrix.mulVec_mulVec, hM_mul, ← forall_dotProduct_eq_iff]
    intro d
    rw [dotProduct_mulVec_femMassMatrix, dotProduct_mulVec_femStiffnessMatrix]
    exact h1 t d
  · have hmul : femMassMatrix φ *ᵥ ξtilde' t =
        -(femStiffnessMatrix φ *ᵥ ξ t) - rho • (femStiffnessMatrix φ *ᵥ ξtilde t) +
          femMassMatrix φ *ᵥ ζ t := by
      rw [← forall_dotProduct_eq_iff]; intro d
      calc d ⬝ᵥ (femMassMatrix φ *ᵥ ξtilde' t)
          = ⟪W1p.value (femCombo φ (ξtilde' t) : W1p volume Omega 2),
              W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ :=
            dotProduct_mulVec_femMassMatrix φ d (ξtilde' t)
        _ = -dirichletGradForm Omega (femCombo φ (ξ t)) (femCombo φ d) -
              rho * dirichletGradForm Omega (femCombo φ (ξtilde t)) (femCombo φ d) +
              ⟪W1p.value (femCombo φ (ζ t) : W1p volume Omega 2),
                W1p.value (femCombo φ d : W1p volume Omega 2)⟫_ℝ := h2 t d
        _ = -(d ⬝ᵥ (femStiffnessMatrix φ *ᵥ ξ t)) -
              rho * (d ⬝ᵥ (femStiffnessMatrix φ *ᵥ ξtilde t)) +
              d ⬝ᵥ (femMassMatrix φ *ᵥ ζ t) :=
            congrArg₂ (· + ·)
              (congrArg₂ (· - ·)
                (congrArg Neg.neg (dotProduct_mulVec_femStiffnessMatrix φ d (ξ t)).symm)
                (congrArg (rho * ·) (dotProduct_mulVec_femStiffnessMatrix φ d (ξtilde t)).symm))
              (dotProduct_mulVec_femMassMatrix φ d (ζ t)).symm
        _ = d ⬝ᵥ (-(femStiffnessMatrix φ *ᵥ ξ t) -
              rho • (femStiffnessMatrix φ *ᵥ ξtilde t) + femMassMatrix φ *ᵥ ζ t) := by
            simp only [dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul,
              smul_eq_mul]
    rw [(hM_mul _ _).mpr hmul, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_neg,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec (ζ t) (femMassMatrix φ)⁻¹ (femMassMatrix φ),
      hMinvM, Matrix.one_mulVec]
    simp only [femOp_def, Matrix.mulVec_mulVec]

/-- Equivalence between the matrix ODE system (`\eqref{FEMMainNCq}`) and the weak variational
formulation (`\eqref{FEMVF}`) on `femSubspace φ`. -/
theorem femCoeffODE_iff_variational {N : ℕ} {φ : Fin N → W1p0 volume Omega 2}
    (hφ : LinearIndependent ℝ φ) (rho : ℝ) (f g : Fin N → ℝ)
    (ξ ξtilde ζ ξ' ξtilde' : ℝ → Fin N → ℝ)
    (hξ : ∀ t, HasDerivAt ξ (ξ' t) t) (hξtilde : ∀ t, HasDerivAt ξtilde (ξtilde' t) t) :
    ((∀ t, ξ' t = femOp φ *ᵥ ξtilde t) ∧
     (∀ t, ξtilde' t = -(femOp φ *ᵥ ξ t) - rho • (femOp φ *ᵥ ξtilde t) + ζ t) ∧
     (ξ 0 = f ∧ ξtilde 0 = g)) ↔
    ((∀ t, ∀ ψ ∈ femSubspace φ,
      ⟪deriv (fun s ↦ W1p.value (femCombo φ (ξ s) : W1p volume Omega 2)) t,
          W1p.value (ψ : W1p volume Omega 2)⟫_ℝ =
        dirichletGradForm Omega (femCombo φ (ξtilde t)) ψ) ∧
     (∀ t, ∀ ψ ∈ femSubspace φ,
      ⟪deriv (fun s ↦ W1p.value (femCombo φ (ξtilde s) : W1p volume Omega 2)) t,
          W1p.value (ψ : W1p volume Omega 2)⟫_ℝ =
        -dirichletGradForm Omega (femCombo φ (ξ t)) ψ -
          rho * dirichletGradForm Omega (femCombo φ (ξtilde t)) ψ +
          ⟪W1p.value (femCombo φ (ζ t) : W1p volume Omega 2),
            W1p.value (ψ : W1p volume Omega 2)⟫_ℝ) ∧
     (femCombo φ (ξ 0) = femCombo φ f ∧ femCombo φ (ξtilde 0) = femCombo φ g)) := by
  have hd1 : ∀ t, deriv (fun s ↦ W1p.value (femCombo φ (ξ s) : W1p volume Omega 2)) t =
      W1p.value (femCombo φ (ξ' t) : W1p volume Omega 2) :=
    fun t ↦ (hasDerivAt_value_femCombo φ (hξ t)).deriv
  have hd2 : ∀ t, deriv (fun s ↦ W1p.value (femCombo φ (ξtilde s) : W1p volume Omega 2)) t =
      W1p.value (femCombo φ (ξtilde' t) : W1p volume Omega 2) :=
    fun t ↦ (hasDerivAt_value_femCombo φ (hξtilde t)).deriv
  simp_rw [hd1, hd2, forall_mem_femSubspace_iff]
  exact ⟨femCoeffODE_imp_variational hφ rho f g ξ ξtilde ζ ξ' ξtilde',
    femCoeffODE_of_variational hφ rho f g ξ ξtilde ζ ξ' ξtilde'⟩

/-- The variation-of-constants solution `femCoeffSolution` satisfies the variational FEM
system (`\eqref{FEMVF}`). -/
theorem femCoeffSolution_satisfies_femVF {N : ℕ} {φ : Fin N → W1p0 volume Omega 2}
    (hφ : LinearIndependent ℝ φ) (rho : ℝ) (f g : Fin N → ℝ)
    {ζ : ℝ → Fin N → ℝ} (hζ : Continuous ζ) :
    (∀ t, ∀ ψ ∈ femSubspace φ,
      ⟪deriv (fun s ↦ W1p.value (femCombo φ (femCoeffPos φ rho f g ζ s) :
          W1p volume Omega 2)) t, W1p.value (ψ : W1p volume Omega 2)⟫_ℝ =
        dirichletGradForm Omega (femCombo φ (femCoeffVel φ rho f g ζ t)) ψ) ∧
    (∀ t, ∀ ψ ∈ femSubspace φ,
      ⟪deriv (fun s ↦ W1p.value (femCombo φ (femCoeffVel φ rho f g ζ s) :
          W1p volume Omega 2)) t, W1p.value (ψ : W1p volume Omega 2)⟫_ℝ =
        -dirichletGradForm Omega (femCombo φ (femCoeffPos φ rho f g ζ t)) ψ -
          rho * dirichletGradForm Omega (femCombo φ (femCoeffVel φ rho f g ζ t)) ψ +
          ⟪W1p.value (femCombo φ (ζ t) : W1p volume Omega 2),
            W1p.value (ψ : W1p volume Omega 2)⟫_ℝ) ∧
    (femCombo φ (femCoeffPos φ rho f g ζ 0) = femCombo φ f ∧
     femCombo φ (femCoeffVel φ rho f g ζ 0) = femCombo φ g) := by
  have hode := hasDerivAt_femCoeffSolution φ rho f g hζ
  exact (femCoeffODE_iff_variational hφ rho f g (femCoeffPos φ rho f g ζ)
    (femCoeffVel φ rho f g ζ) ζ _ _ (fun t ↦ (hode t).1) (fun t ↦ (hode t).2.1)).mp
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, femCoeffSolution_zero φ rho f g ζ⟩

end SemidiscreteEquivalence

/-! ### 4. Uniform FEM Null-Controllability and $T^{-3/2}$ Estimate -/

section FemNullControllability

variable {Omega : Opens (EuclideanSpace ℝ (Fin 2))}

/-- Coefficient vector $\zeta_N(t)$ of the constructive Triggiani FEM null-steering control. -/
def femSteeringControlCoeff {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ)
    (f g : Fin N → ℝ) (T t : ℝ) : Fin N → ℝ :=
  triggianiControl 1 (femGenerator φ rho) (femKalmanBlockInv φ rho) (Sum.elim f g) T t

/-- Definitional unfolding of `femSteeringControlCoeff`. -/
theorem femSteeringControlCoeff_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ)
    (f g : Fin N → ℝ) (T t : ℝ) :
    femSteeringControlCoeff φ rho f g T t =
      triggianiControl 1 (femGenerator φ rho) (femKalmanBlockInv φ rho) (Sum.elim f g) T t := rfl

/-- Constructive FEM null-steering control $u_N(t) = \sum_{i=1}^N (\zeta_N(t))_i \phi_i
\in V_N$. -/
def femSteeringControl {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ)
    (f g : Fin N → ℝ) (T t : ℝ) : W1p0 volume Omega 2 :=
  femCombo φ (femSteeringControlCoeff φ rho f g T t)

/-- Definitional unfolding of `femSteeringControl`. -/
theorem femSteeringControl_def {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ)
    (f g : Fin N → ℝ) (T t : ℝ) :
    femSteeringControl φ rho f g T t = femCombo φ (femSteeringControlCoeff φ rho f g T t) := rfl

private def whitenedKalmanBlockInv {N : ℕ} (φ : Fin N → W1p0 volume Omega 2) (rho : ℝ) :
    Matrix (Fin 2 × Fin N) (Fin N ⊕ Fin N) ℝ :=
  (dampedPlateKalmanInv (femWhitenedMatrix φ) rho).submatrix (finTwoProdEquivSum (Fin N)) id

private lemma l2_opNorm_submatrix_equiv_left {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Fintype γ] (e : α ≃ γ) (M : Matrix γ β ℝ) : ‖M.submatrix e id‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg x))).mp ?_
  have h1 : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) ≪≫ₗ LinearMap.toContinuousLinearMap)
      (M.submatrix e id)) x‖ ^ 2 = ‖(EuclideanSpace.equiv γ ℝ).symm (M *ᵥ x.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Fintype.sum_equiv e (fun a ↦ ((M.submatrix e id *ᵥ x.ofLp) a) ^ 2)
      (fun c ↦ ((M *ᵥ x.ofLp) c) ^ 2) fun _ ↦ rfl
  rw [h1, mul_pow]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec M x) 2

private lemma l2_opNorm_whitenedKalmanBlockInv_le {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ) {lam₁ rho : ℝ} (hlam₁ : 0 < lam₁)
    (hray : ∀ x : EuclideanSpace ℝ (Fin N),
      lam₁ * ‖x‖ ^ 2 ≤ ⟪x, (femWhitenedMatrix φ).toEuclideanLin x⟫_ℝ) :
    ‖whitenedKalmanBlockInv φ rho‖ ≤ Real.sqrt (rho ^ 2 + 1 + lam₁⁻¹ ^ 2) := by
  refine (l2_opNorm_submatrix_equiv_left (finTwoProdEquivSum (Fin N)) _).trans
    ((l2_opNorm_dampedPlateKalmanInv_le (femWhitenedMatrix φ) rho).trans (Real.sqrt_le_sqrt ?_))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_inv_le_of_posDef_lower
    (posDef_femWhitenedMatrix hOmega_bdd hφ) hlam₁ hray) 2
  linarith

private lemma femMassSqrt_mulVec_femSteeringControlCoeff {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ)
    (rho : ℝ) (f g : Fin N → ℝ) (T t : ℝ) :
    femMassSqrt φ *ᵥ femSteeringControlCoeff φ rho f g T t =
      triggianiControl 1 (dampedPlateGenerator (femWhitenedMatrix φ) rho)
        (whitenedKalmanBlockInv φ rho) (femConjMatrix φ *ᵥ Sum.elim f g) T t := by
  let P := femConjMatrix φ; let R := femMassSqrt φ
  let A := femGenerator φ rho; let Ahat := dampedPlateGenerator (femWhitenedMatrix φ) rho
  let Kinv := femKalmanBlockInv φ rho; let KhatInv := whitenedKalmanBlockInv φ rho
  let Y₀ := Sum.elim f g; let Y₀hat := P *ᵥ Y₀
  have hPunit : IsUnit P := isUnit_femConjMatrix hφ
  have hPdet := Matrix.isUnit_iff_isUnit_det P |>.mp hPunit
  have hA_conj : A = P⁻¹ * Ahat * P := by
    dsimp only [A, Ahat]; rw [← femConjMatrix_mul_femGenerator_mul_inv hφ rho]
    calc femGenerator φ rho = (P⁻¹ * P) * femGenerator φ rho * (P⁻¹ * P) := by
          rw [Matrix.nonsing_inv_mul P hPdet, Matrix.one_mul, Matrix.mul_one]
      _ = P⁻¹ * (P * femGenerator φ rho * P⁻¹) * P := by simp only [Matrix.mul_assoc]
  have hexp_conj : ∀ s : ℝ, NormedSpace.exp (s • A) = P⁻¹ * NormedSpace.exp (s • Ahat) * P :=
    fun s ↦ by
      rw [hA_conj, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_conj' P (s • Ahat) hPunit]
  have hK_conj : femKalmanInv φ rho * P⁻¹ =
      P⁻¹ * dampedPlateKalmanInv (femWhitenedMatrix φ) rho := by
    rw [← femConjMatrix_mul_femKalmanInv_mul_inv hOmega_bdd hφ rho]
    calc femKalmanInv φ rho * P⁻¹ = (P⁻¹ * P) * femKalmanInv φ rho * P⁻¹ := by
          rw [Matrix.nonsing_inv_mul P hPdet, Matrix.one_mul]
      _ = P⁻¹ * (P * femKalmanInv φ rho * P⁻¹) := by simp only [Matrix.mul_assoc]
  have hmu : ∀ j : Fin 2, ∀ s : ℝ,
      R *ᵥ triggianiMuComp 1 A Kinv Y₀ T j s = triggianiMuComp 1 Ahat KhatInv Y₀hat T j s := by
    intro j s; ext c
    rw [triggianiMuComp_def, triggianiMuComp_def, Matrix.mulVec, dotProduct]
    simp only [triggianiMu_def, Pi.smul_apply, smul_eq_mul, neg_mul, mul_neg,
      Finset.sum_neg_distrib]; congr 1
    simp_rw [mul_left_comm (R c _)]; rw [← Finset.mul_sum]; congr 1
    have hvec : ∀ c', (Kinv *ᵥ (NormedSpace.exp (s • A) *ᵥ Y₀)) (j, c') =
        (P⁻¹ *ᵥ (dampedPlateKalmanInv (femWhitenedMatrix φ) rho *ᵥ
          (NormedSpace.exp (s • Ahat) *ᵥ Y₀hat))) (finTwoProdEquivSum (Fin N) (j, c')) := by
      intro c'
      calc (Kinv *ᵥ (NormedSpace.exp (s • A) *ᵥ Y₀)) (j, c')
          = (Kinv *ᵥ ((P⁻¹ * NormedSpace.exp (s • Ahat) * P) *ᵥ Y₀)) (j, c') := by
              rw [hexp_conj s]
        _ = ((Kinv * P⁻¹) *ᵥ (NormedSpace.exp (s • Ahat) *ᵥ (P *ᵥ Y₀))) (j, c') := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = ((femKalmanInv φ rho * P⁻¹) *ᵥ (NormedSpace.exp (s • Ahat) *ᵥ Y₀hat))
              (finTwoProdEquivSum (Fin N) (j, c')) := rfl
        _ = (P⁻¹ *ᵥ (dampedPlateKalmanInv (femWhitenedMatrix φ) rho *ᵥ
              (NormedSpace.exp (s • Ahat) *ᵥ Y₀hat)))
              (finTwoProdEquivSum (Fin N) (j, c')) := by rw [hK_conj, ← Matrix.mulVec_mulVec]
    have hRrow : ∀ v : Fin N ⊕ Fin N → ℝ,
        (R *ᵥ (fun c' ↦ v (finTwoProdEquivSum (Fin N) (j, c')))) c =
        (P *ᵥ v) (finTwoProdEquivSum (Fin N) (j, c)) := fun v ↦ by
      fin_cases j <;> simp [P, R, femConjMatrix_def, Matrix.fromBlocks, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type]
    simp_rw [hvec]
    change (R *ᵥ (fun c' ↦ (P⁻¹ *ᵥ (dampedPlateKalmanInv (femWhitenedMatrix φ) rho *ᵥ
      (NormedSpace.exp (s • Ahat) *ᵥ Y₀hat))) (finTwoProdEquivSum (Fin N) (j, c')))) c = _
    rw [hRrow, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet, Matrix.one_mulVec]
    fin_cases j <;> rfl
  have hcomp_deriv : ∀ j : Fin 2,
      R *ᵥ iteratedDeriv j.1 (triggianiMuComp 1 A Kinv Y₀ T j) t =
        iteratedDeriv j.1 (triggianiMuComp 1 Ahat KhatInv Y₀hat T j) t := fun j ↦ by
    let L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := R.mulVecLin.toContinuousLinearMap
    have hcd : ContDiff ℝ ⊤ (triggianiMuComp 1 A Kinv Y₀ T j) := by
      have h0 : ContDiff ℝ ⊤ (triggianiWeight 1 T) := by
        rw [show triggianiWeight 1 T = fun s ↦ s ^ 1 * (T - s) ^ 1 / triggianiWeightDenom 1 T from
          funext (triggianiWeight_def 1 T)]; fun_prop
      let Pj : (Fin 2 × Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := LinearMap.toContinuousLinearMap
        { toFun := fun v c ↦ v (j, c), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      rw [show triggianiMuComp 1 A Kinv Y₀ T j =
          fun s ↦ Pj (-(triggianiWeight 1 T s) • (Kinv *ᵥ (NormedSpace.exp (s • A) *ᵥ Y₀))) from
        funext fun s ↦ by rw [triggianiMuComp_def, triggianiMu_def]; rfl]
      exact Pj.contDiff.comp (h0.neg.smul
        (Kinv.mulVecLin.toContinuousLinearMap.contDiff.comp (contDiff_exp_smul_mulVec A Y₀)))
    have hind : ∀ n : ℕ, ∀ s : ℝ, L (iteratedDeriv n (triggianiMuComp 1 A Kinv Y₀ T j) s) =
        iteratedDeriv n (fun r ↦ L (triggianiMuComp 1 A Kinv Y₀ T j r)) s := by
      intro n; induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s
        rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv n
          (fun r ↦ L (triggianiMuComp 1 A Kinv Y₀ T j r)) =
            fun r ↦ L (iteratedDeriv n (triggianiMuComp 1 A Kinv Y₀ T j) r) from
          funext (fun r ↦ (ih r).symm)]
        exact ((L.hasFDerivAt.comp_hasDerivAt s
          ((hcd.differentiable_iteratedDeriv n (by simp)).differentiableAt.hasDerivAt)).deriv).symm
    change L (iteratedDeriv j.1 (triggianiMuComp 1 A Kinv Y₀ T j) t) = _
    rw [hind j.1 t]; congr 1; exact funext (hmu j)
  rw [femSteeringControlCoeff_def, triggianiControl_def, triggianiControl_def, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hcomp_deriv j

private lemma norm_value_femSteeringControl_eq {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ)
    (rho : ℝ) (f g : Fin N → ℝ) (T t : ℝ) :
    ‖W1p.value (femSteeringControl φ rho f g T t : W1p volume Omega 2)‖ =
      ‖WithLp.toLp 2 (triggianiControl 1 (dampedPlateGenerator (femWhitenedMatrix φ) rho)
        (whitenedKalmanBlockInv φ rho) (femConjMatrix φ *ᵥ Sum.elim f g) T t)‖ := by
  rw [femSteeringControl_def, norm_value_femCombo_eq,
    femMassSqrt_mulVec_femSteeringControlCoeff hOmega_bdd hφ]

private lemma norm_femConjMatrix_mulVec_elim {N : ℕ}
    (φ : Fin N → W1p0 volume Omega 2) (f g : Fin N → ℝ) :
    ‖WithLp.toLp 2 (femConjMatrix φ *ᵥ Sum.elim f g)‖ =
      Real.sqrt (‖W1p.value (femCombo φ f : W1p volume Omega 2)‖ ^ 2 +
        ‖W1p.value (femCombo φ g : W1p volume Omega 2)‖ ^ 2) := by
  have hvec : femConjMatrix φ *ᵥ Sum.elim f g =
      Sum.elim (femMassSqrt φ *ᵥ f) (femMassSqrt φ *ᵥ g) := by
    ext s; cases s <;> simp [femConjMatrix_def, Matrix.fromBlocks_mulVec]
  have hsq : ‖WithLp.toLp 2 (femConjMatrix φ *ᵥ Sum.elim f g)‖ ^ 2 =
      ‖W1p.value (femCombo φ f : W1p volume Omega 2)‖ ^ 2 +
        ‖W1p.value (femCombo φ g : W1p volume Omega 2)‖ ^ 2 := by
    rw [hvec, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, norm_value_femCombo_eq,
      norm_value_femCombo_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma femCoeffSolution_steering_eq_zero {N : ℕ}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : Fin N → W1p0 volume Omega 2} (hφ : LinearIndependent ℝ φ)
    (rho : ℝ) (f g : Fin N → ℝ) {T : ℝ} (hT : 0 < T) :
    femCoeffSolution φ rho f g (femSteeringControlCoeff φ rho f g T) T = 0 := by
  rw [femCoeffSolution_def]; simp only [femSteeringControlCoeff_def]
  exact linearVariationOfConstants_triggianiControl_eq_zero (Sum.elim f g)
    (kalmanBlockMatrix_femGenerator_mul_femKalmanBlockInv hOmega_bdd hφ rho) hT

private lemma femWhitenedMatrix_eigenvalue_ge {N : ℕ} (φ : Fin N → W1p0 volume Omega 2)
    (hD : (femWhitenedMatrix φ).PosDef) {lam₁ : ℝ}
    (hray : ∀ x : EuclideanSpace ℝ (Fin N),
      lam₁ * ‖x‖ ^ 2 ≤ ⟪x, (femWhitenedMatrix φ).toEuclideanLin x⟫_ℝ) (i : Fin N) :
    lam₁ ≤ hD.isHermitian.eigenvalues i := by
  let hH := hD.isHermitian; let v : EuclideanSpace ℝ (Fin N) := hH.eigenvectorBasis i
  have hmul : (femWhitenedMatrix φ).toEuclideanLin v = hH.eigenvalues i • v := by
    ext j; change ((femWhitenedMatrix φ) *ᵥ ⇑(hH.eigenvectorBasis i)) j = _
    rw [hH.mulVec_eigenvectorBasis i]; rfl
  have h1 := hray v
  rw [hmul, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hH.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one, mul_one] at h1
  exact h1

private lemma t_mul_exp_neg_le_div {γ t : ℝ} (hγ : 0 < γ) : t * Real.exp (-γ * t) ≤ 1 / γ := by
  have h2 : γ * t * Real.exp (-(γ * t)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (γ * t)]
  rw [neg_mul, le_div_iff₀ hγ, mul_comm, ← mul_assoc]; exact h2

private lemma integral_exp_neg_mul_le {γ T : ℝ} (hγ : 0 < γ) :
    (∫ t in (0 : ℝ)..T, Real.exp (-γ * t)) ≤ 1 / γ := by
  have hder : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun r ↦ -(Real.exp (-γ * r)) / γ) (Real.exp (-γ * s)) s := fun s _ ↦ by
    refine (((Real.hasDerivAt_exp (-γ * s)).comp s
      ((hasDerivAt_id s).const_mul (-γ))).neg.div_const γ).congr_deriv ?_
    field_simp [hγ.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (Continuous.intervalIntegrable (by fun_prop) 0 T)]
  simp only [mul_zero, Real.exp_zero]
  have hle : (1 - Real.exp (-γ * T)) / γ ≤ 1 / γ :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-γ * T)]) hγ.le
  linarith [show (-Real.exp (-γ * T) / γ - -1 / γ) = (1 - Real.exp (-γ * T)) / γ by ring]

private lemma norm_whitened_triggianiControl_decay {N : ℕ} {φ : Fin N → W1p0 volume Omega 2}
    (hD : (femWhitenedMatrix φ).PosDef) {lam₁ rho C_k : ℝ}
    (hlam₁ : 0 < lam₁) (hrho : 0 < rho) (hC_k : 0 ≤ C_k)
    (hray : ∀ x : EuclideanSpace ℝ (Fin N),
      lam₁ * ‖x‖ ^ 2 ≤ ⟪x, (femWhitenedMatrix φ).toEuclideanLin x⟫_ℝ)
    (hKinv : ‖whitenedKalmanBlockInv φ rho‖ ≤ C_k)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Ioc (0 : ℝ) T) (Y₀ : Fin N ⊕ Fin N → ℝ) :
    let γ : ℝ := modalDecayRate rho * lam₁
    let K : ℝ := 6 * C_k * modalDecayConst rho * (4 / γ + 1 + 2 * modalAnalyticConst rho 1)
    ‖WithLp.toLp 2 (triggianiControl 1 (dampedPlateGenerator (femWhitenedMatrix φ) rho)
        (whitenedKalmanBlockInv φ rho) Y₀ T t)‖ ≤
      (K / T ^ 2) * Real.exp (-(γ / 2) * t) * ‖WithLp.toLp 2 Y₀‖ := by
  intro γ K; let Ahat := dampedPlateGenerator (femWhitenedMatrix φ) rho
  let KhatInv := whitenedKalmanBlockInv φ rho
  have hγ : 0 < γ := mul_pos (modalDecayRate_pos hrho) hlam₁
  have hCdec : 0 ≤ modalDecayConst rho := (modalDecayConst_pos hrho).le
  have hE1 : 0 ≤ modalAnalyticConst rho 1 := (modalAnalyticConst_pos hrho 1).le
  have ht0 : 0 ≤ t := ht.1.le
  have hdec : ∀ s ≥ 0, ‖NormedSpace.exp (s • Ahat)‖ ≤ modalDecayConst rho * Real.exp (-γ * s) :=
    fun s hs ↦ by
      dsimp only [Ahat, γ]
      rw [show -(modalDecayRate rho * lam₁) * s = -modalDecayRate rho * lam₁ * s by ring]
      exact l2_opNorm_exp_dampedPlateGenerator_le_exp_decay hD
        (femWhitenedMatrix_eigenvalue_ge φ hD hray) hrho hs
  have hweight_le : |triggianiWeight 1 T t| ≤ 6 * t / T ^ 2 := by
    rw [triggianiWeight_one_eq hT, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num),
      abs_of_pos ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_pos (pow_pos hT 3),
      div_le_div_iff₀ (pow_pos hT 3) (pow_pos hT 2)]
    linarith [mul_le_mul_of_nonneg_left (show T - t ≤ T by linarith [ht.1])
      (by positivity : 0 ≤ 6 * t * T ^ 2)]
  have hderiv_le : |deriv (triggianiWeight 1 T) t| ≤ 6 / T ^ 2 := by
    rw [deriv_triggianiWeight_one_eq hT, abs_div, abs_mul, abs_of_pos (by norm_num),
      abs_of_pos (pow_pos hT 3), div_le_div_iff₀ (pow_pos hT 3) (pow_pos hT 2)]
    have hsub : |T - 2 * t| ≤ T := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    nlinarith [pow_pos hT 2]
  have hA1_bound : ‖Ahat * NormedSpace.exp (t • Ahat)‖ ≤
      (2 * modalAnalyticConst rho 1 / t) * modalDecayConst rho * Real.exp (-(γ / 2) * t) := by
    have hsplit : Ahat * NormedSpace.exp (t • Ahat) =
        (Ahat * NormedSpace.exp ((t / 2) • Ahat)) * NormedSpace.exp ((t / 2) • Ahat) := by
      rw [Matrix.mul_assoc, ← Matrix.exp_add_of_commute ((t / 2) • Ahat) ((t / 2) • Ahat)
        (((Commute.refl Ahat).smul_left _).smul_right _), ← add_smul, add_halves]
    have hE := l2_opNorm_pow_mul_exp_dampedPlateGenerator_le hD hrho (half_pos ht.1) 1
    simp only [pow_one] at hE
    have hdec_half : ‖NormedSpace.exp ((t / 2) • Ahat)‖ ≤
        modalDecayConst rho * Real.exp (-(γ / 2) * t) := by
      have h1 := hdec (t / 2) (by linarith); rwa [show -γ * (t / 2) = -(γ / 2) * t by ring] at h1
    rw [hsplit]
    calc ‖(Ahat * NormedSpace.exp ((t / 2) • Ahat)) * NormedSpace.exp ((t / 2) • Ahat)‖
        ≤ ‖Ahat * NormedSpace.exp ((t / 2) • Ahat)‖ * ‖NormedSpace.exp ((t / 2) • Ahat)‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (modalAnalyticConst rho 1 / (t / 2)) * (modalDecayConst rho * Real.exp (-(γ / 2) * t)) :=
          mul_le_mul hE hdec_half (norm_nonneg _) (div_nonneg hE1 (half_pos ht.1).le)
      _ = _ := by ring
  have hblock : ∀ j : Fin 2, ∀ v : Fin N ⊕ Fin N → ℝ,
      ‖WithLp.toLp 2 (fun c : Fin N ↦ (KhatInv *ᵥ v) (j, c))‖ ≤ C_k * ‖WithLp.toLp 2 v‖ :=
    fun j v ↦ by
      have hslice : ‖WithLp.toLp 2 (fun c : Fin N ↦ (KhatInv *ᵥ v) (j, c))‖ ≤
          ‖WithLp.toLp 2 (KhatInv *ᵥ v)‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun j' : Fin 2 ↦ ∑ c : Fin N, ‖(KhatInv *ᵥ v) (j', c)‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      exact hslice.trans ((KhatInv.l2_opNorm_mulVec (WithLp.toLp 2 v)).trans
        (mul_le_mul_of_nonneg_right hKinv (norm_nonneg _)))
  have hsplit_ctrl : WithLp.toLp 2 (triggianiControl 1 Ahat KhatInv Y₀ T t) =
      -((triggianiWeight 1 T t) • WithLp.toLp 2 (fun c ↦
          (KhatInv *ᵥ (NormedSpace.exp (t • Ahat) *ᵥ Y₀)) (0, c)) +
        (deriv (triggianiWeight 1 T) t) • WithLp.toLp 2 (fun c ↦
          (KhatInv *ᵥ (NormedSpace.exp (t • Ahat) *ᵥ Y₀)) (1, c)) +
        (triggianiWeight 1 T t) • WithLp.toLp 2 (fun c ↦
          (KhatInv *ᵥ ((Ahat * NormedSpace.exp (t • Ahat)) *ᵥ Y₀)) (1, c))) := by
    rw [triggianiControl_leibniz]; ext c; simp [Finset.sum_range_succ, iteratedDeriv_zero]; ring
  rw [hsplit_ctrl, norm_neg]
  have h1 : ‖(triggianiWeight 1 T t) • WithLp.toLp 2 (fun c ↦
      (KhatInv *ᵥ (NormedSpace.exp (t • Ahat) *ᵥ Y₀)) (0, c))‖ ≤
      (6 * C_k * modalDecayConst rho * (4 / γ) / T ^ 2) *
        Real.exp (-(γ / 2) * t) * ‖WithLp.toLp 2 Y₀‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hkv := (hblock 0 _).trans (mul_le_mul_of_nonneg_left
      ((NormedSpace.exp (t • Ahat)).l2_opNorm_mulVec (WithLp.toLp 2 Y₀) |>.trans
        (mul_le_mul_of_nonneg_right (hdec t ht0) (norm_nonneg _))) hC_k)
    have hte := t_mul_exp_neg_le_div (t := t) (half_pos hγ)
    have hexp_eq : Real.exp (-γ * t) = Real.exp (-(γ / 2) * t) * Real.exp (-(γ / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hle4 : 1 / (γ / 2) ≤ 4 / γ := by
      rw [show (1 : ℝ) / (γ / 2) = 2 / γ by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hγ.le
    have hfac : 0 ≤ (6 * C_k * modalDecayConst rho / T ^ 2) *
        Real.exp (-(γ / 2) * t) * ‖WithLp.toLp 2 Y₀‖ := by positivity
    calc |triggianiWeight 1 T t| *
            ‖WithLp.toLp 2 fun c ↦ (KhatInv *ᵥ NormedSpace.exp (t • Ahat) *ᵥ Y₀) (0, c)‖
        ≤ (6 * t / T ^ 2) * (C_k * (modalDecayConst rho * Real.exp (-γ * t) *
            ‖WithLp.toLp 2 Y₀‖)) := mul_le_mul hweight_le hkv (norm_nonneg _) (by positivity)
      _ = (t * Real.exp (-(γ / 2) * t)) * ((6 * C_k * modalDecayConst rho / T ^ 2) *
            Real.exp (-(γ / 2) * t) * ‖WithLp.toLp 2 Y₀‖) := by rw [hexp_eq]; ring
      _ ≤ (4 / γ) * ((6 * C_k * modalDecayConst rho / T ^ 2) *
            Real.exp (-(γ / 2) * t) * ‖WithLp.toLp 2 Y₀‖) :=
          mul_le_mul_of_nonneg_right (hte.trans hle4) hfac
      _ = _ := by ring
  have h2 : ‖(deriv (triggianiWeight 1 T) t) • WithLp.toLp 2 (fun c ↦
      (KhatInv *ᵥ (NormedSpace.exp (t • Ahat) *ᵥ Y₀)) (1, c))‖ ≤
      (6 * C_k * modalDecayConst rho / T ^ 2) * Real.exp (-(γ / 2) * t) * ‖WithLp.toLp 2 Y₀‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hexp_half : Real.exp (-γ * t) ≤ Real.exp (-(γ / 2) * t) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1])
    have hkv := (hblock 1 _).trans (mul_le_mul_of_nonneg_left
      ((NormedSpace.exp (t • Ahat)).l2_opNorm_mulVec (WithLp.toLp 2 Y₀) |>.trans
        (mul_le_mul_of_nonneg_right ((hdec t ht0).trans
          (mul_le_mul_of_nonneg_left hexp_half hCdec)) (norm_nonneg _))) hC_k)
    exact (mul_le_mul hderiv_le hkv (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h3 : ‖(triggianiWeight 1 T t) • WithLp.toLp 2 (fun c ↦
      (KhatInv *ᵥ ((Ahat * NormedSpace.exp (t • Ahat)) *ᵥ Y₀)) (1, c))‖ ≤
      (6 * C_k * modalDecayConst rho * (2 * modalAnalyticConst rho 1) / T ^ 2) *
        Real.exp (-(γ / 2) * t) * ‖WithLp.toLp 2 Y₀‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hkv := (hblock 1 _).trans (mul_le_mul_of_nonneg_left
      (((Ahat * NormedSpace.exp (t • Ahat)).l2_opNorm_mulVec (WithLp.toLp 2 Y₀)).trans
        (mul_le_mul_of_nonneg_right hA1_bound (norm_nonneg _))) hC_k)
    have hcancel : (6 * t / T ^ 2) * (C_k * ((2 * modalAnalyticConst rho 1 / t) *
        modalDecayConst rho * Real.exp (-(γ / 2) * t) * ‖WithLp.toLp 2 Y₀‖)) =
        (6 * C_k * modalDecayConst rho * (2 * modalAnalyticConst rho 1) / T ^ 2) *
          Real.exp (-(γ / 2) * t) * ‖WithLp.toLp 2 Y₀‖ := by field_simp [ht.1.ne', hT.ne']
    exact (mul_le_mul hweight_le hkv (norm_nonneg _) (by positivity)).trans_eq hcancel
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add h1 h2)) h3)).trans_eq (by dsimp only [K]; ring)

/-- All-$T > 0$ uniform FEM null-controllability theorem: for any bounded open planar domain
$\Omega \subset \mathbb{R}^2$ and damping parameter $\rho > 0$, there exists $C > 0$ independent
of $N$, $\phi$, and $T > 0$ such that `femSteeringControl` steers $(f, g)$ to $(0, 0)$ at time $T$
with $\|u_N\|_{L^2(0,T;L^2(\Omega))} \le C T^{-3/2} \|(w_0, w_1)\|_{L^2 \times L^2}$. -/
theorem fem_null_controllability_uniform_bound_all_pos
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {rho : ℝ} (hrho : 0 < rho) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} (φ : Fin N → W1p0 volume Omega 2),
      LinearIndependent ℝ φ → ∀ {T : ℝ}, 0 < T → ∀ f g : Fin N → ℝ,
        femCoeffSolution φ rho f g (femSteeringControlCoeff φ rho f g T) T = 0 ∧
        Real.sqrt (∫ t in (0 : ℝ)..T,
          ‖W1p.value (femSteeringControl φ rho f g T t : W1p volume Omega 2)‖ ^ 2) ≤
          C * T ^ (-(3 / 2 : ℝ)) *
            Real.sqrt (‖W1p.value (femCombo φ f : W1p volume Omega 2)‖ ^ 2 +
              ‖W1p.value (femCombo φ g : W1p volume Omega 2)‖ ^ 2) := by
  obtain ⟨lam₁, hlam₁, hray⟩ := rayleigh_lower_femWhitenedMatrix hOmega_bdd
  obtain ⟨M, _, hms⟩ := exists_triggianiControl_l2_bound_multiscale 1
  let γ : ℝ := modalDecayRate rho * lam₁
  have hγ : 0 < γ := mul_pos (modalDecayRate_pos hrho) hlam₁
  let C_k : ℝ := Real.sqrt (rho ^ 2 + 1 + lam₁⁻¹ ^ 2)
  let E_k : ℝ := max (modalAnalyticConst rho 0) (modalAnalyticConst rho 1)
  have hC_k : 0 ≤ C_k := Real.sqrt_nonneg _
  have hE_k : 0 ≤ E_k := le_max_of_le_left (modalAnalyticConst_pos hrho 0).le
  have hCdec := (modalDecayConst_pos hrho).le
  have hE1 := (modalAnalyticConst_pos hrho 1).le
  let C₁ : ℝ := M * C_k * E_k * 2 + 1
  let K : ℝ := 6 * C_k * modalDecayConst rho * (4 / γ + 1 + 2 * modalAnalyticConst rho 1)
  have hK0 : 0 ≤ K := by positivity
  let C₂ : ℝ := K / Real.sqrt γ + 1
  refine ⟨max C₁ C₂, by positivity, fun {N} φ hφ {T} hT f g ↦ ?_⟩
  refine ⟨femCoeffSolution_steering_eq_zero hOmega_bdd hφ rho f g hT, ?_⟩
  have hDpos := posDef_femWhitenedMatrix hOmega_bdd hφ
  have hKinv := l2_opNorm_whitenedKalmanBlockInv_le hOmega_bdd hφ hlam₁ (rho := rho) (hray hφ)
  let Y₀hat := femConjMatrix φ *ᵥ Sum.elim f g
  have hY₀_eq : ‖WithLp.toLp 2 Y₀hat‖ =
      Real.sqrt (‖W1p.value (femCombo φ f : W1p volume Omega 2)‖ ^ 2 +
        ‖W1p.value (femCombo φ g : W1p volume Omega 2)‖ ^ 2) :=
    norm_femConjMatrix_mulVec_elim φ f g
  have hY0 := norm_nonneg (WithLp.toLp 2 Y₀hat)
  rw [← hY₀_eq]
  by_cases hT1 : T ≤ 1
  · have hExp : ∀ j : Fin 2, ∀ t > 0,
        ‖dampedPlateGenerator (femWhitenedMatrix φ) rho ^ j.1 *
            NormedSpace.exp (t • dampedPlateGenerator (femWhitenedMatrix φ) rho)‖ ≤ E_k / t ^ j.1 :=
      fun j t ht ↦ by
        have h1 := l2_opNorm_pow_mul_exp_dampedPlateGenerator_le hDpos hrho ht j.1
        fin_cases j
        · exact h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.le _))
        · exact h1.trans (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg ht.le _))
    have hbound := hms (dampedPlateGenerator (femWhitenedMatrix φ) rho)
      (whitenedKalmanBlockInv φ rho) C_k E_k hC_k hE_k hKinv hExp hT Y₀hat
    have hnorm_ctrl : Real.sqrt (∫ t in (0 : ℝ)..T,
        ‖W1p.value (femSteeringControl φ rho f g T t : W1p volume Omega 2)‖ ^ 2) =
        Real.sqrt (∫ t in (0 : ℝ)..T,
          ‖WithLp.toLp 2 (triggianiControl 1 (dampedPlateGenerator (femWhitenedMatrix φ) rho)
            (whitenedKalmanBlockInv φ rho) Y₀hat T t)‖ ^ 2) := by
      congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by
        dsimp only [Y₀hat]; simp_rw [norm_value_femSteeringControl_eq hOmega_bdd hφ]
    have hsum : (∑ j : Fin 2, T ^ (-(j.1 + 1 / 2 : ℝ))) ≤ 2 * T ^ (-(3 / 2 : ℝ)) := by
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add]
      have h0 : T ^ (-(1 / 2 : ℝ)) = T * T ^ (-(3 / 2 : ℝ)) := by
        calc T ^ (-(1 / 2 : ℝ)) = T ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := by congr 1; norm_num
          _ = T * T ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_add hT, Real.rpow_one]
      rw [h0, show T ^ (-(1 + 1 / 2 : ℝ)) = T ^ (-(3 / 2 : ℝ)) by congr 1; norm_num]
      nlinarith [Real.rpow_nonneg hT.le (-(3 / 2 : ℝ))]
    rw [hnorm_ctrl]
    calc Real.sqrt (∫ t in (0 : ℝ)..T, ‖WithLp.toLp 2 (triggianiControl 1
          (dampedPlateGenerator (femWhitenedMatrix φ) rho) (whitenedKalmanBlockInv φ rho)
            Y₀hat T t)‖ ^ 2)
        ≤ M * C_k * E_k * ‖WithLp.toLp 2 Y₀hat‖ * ∑ j : Fin 2, T ^ (-(j.1 + 1 / 2 : ℝ)) := hbound
      _ ≤ M * C_k * E_k * ‖WithLp.toLp 2 Y₀hat‖ * (2 * T ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (M * C_k * E_k * 2) * T ^ (-(3 / 2 : ℝ)) * ‖WithLp.toLp 2 Y₀hat‖ := by ring
      _ ≤ max C₁ C₂ * T ^ (-(3 / 2 : ℝ)) * ‖WithLp.toLp 2 Y₀hat‖ := by
          have hCle : M * C_k * E_k * 2 ≤ max C₁ C₂ :=
            le_trans (by dsimp only [C₁]; linarith) (le_max_left _ _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCle (Real.rpow_nonneg hT.le _)) hY0
  · push Not at hT1
    have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) T,
        ‖W1p.value (femSteeringControl φ rho f g T t : W1p volume Omega 2)‖ ^ 2 ≤
          ((K / T ^ 2 * ‖WithLp.toLp 2 Y₀hat‖) ^ 2) * Real.exp (-γ * t) := fun t ht ↦ by
      rw [norm_value_femSteeringControl_eq hOmega_bdd hφ]
      have hdec := norm_whitened_triggianiControl_decay hDpos hlam₁ hrho hC_k (hray hφ) hKinv
        hT ht Y₀hat
      have hsq_exp : (Real.exp (-(γ / 2) * t)) ^ 2 = Real.exp (-γ * t) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      refine (pow_le_pow_left₀ (norm_nonneg _) hdec 2).trans_eq ?_
      calc (K / T ^ 2 * Real.exp (-(γ / 2) * t) * ‖WithLp.toLp 2 Y₀hat‖) ^ 2
          = (K / T ^ 2 * ‖WithLp.toLp 2 Y₀hat‖) ^ 2 * (Real.exp (-(γ / 2) * t)) ^ 2 := by ring
        _ = (K / T ^ 2 * ‖WithLp.toLp 2 Y₀hat‖) ^ 2 * Real.exp (-γ * t) := by rw [hsq_exp]
    have hcont : Continuous (fun t ↦
        ‖W1p.value (femSteeringControl φ rho f g T t : W1p volume Omega 2)‖ ^ 2) := by
      simp_rw [femSteeringControl_def, femSteeringControlCoeff_def, value_femCombo]
      exact (continuous_finsetSum Finset.univ fun i _ ↦
        ((continuous_apply i).comp (contDiff_triggianiControl 1 _ _ _ _).continuous).smul
          continuous_const).norm.pow 2
    have hint_le : (∫ t in (0 : ℝ)..T,
        ‖W1p.value (femSteeringControl φ rho f g T t : W1p volume Omega 2)‖ ^ 2) ≤
        ((K / T ^ 2 * ‖WithLp.toLp 2 Y₀hat‖) ^ 2) * (1 / γ) := by
      rw [intervalIntegral.integral_of_le hT.le]
      refine (setIntegral_mono_on hcont.integrableOn_Ioc
        (Continuous.integrableOn_Ioc (by fun_prop)) measurableSet_Ioc hpt).trans ?_
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hT.le]
      exact mul_le_mul_of_nonneg_left (integral_exp_neg_mul_le hγ) (sq_nonneg _)
    have hsqrt : Real.sqrt (∫ t in (0 : ℝ)..T,
        ‖W1p.value (femSteeringControl φ rho f g T t : W1p volume Omega 2)‖ ^ 2) ≤
        (K / Real.sqrt γ) * (T ^ (-2 : ℝ)) * ‖WithLp.toLp 2 Y₀hat‖ := by
      refine (Real.sqrt_le_sqrt hint_le).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), one_div, Real.sqrt_inv,
        show T ^ (-2 : ℝ) = (T ^ 2)⁻¹ by
          rw [Real.rpow_neg hT.le, ← Nat.cast_ofNat (n := 2), Real.rpow_natCast]]; ring
    have hrpow : T ^ (-2 : ℝ) ≤ T ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hT1.le (by norm_num)
    calc Real.sqrt (∫ t in (0 : ℝ)..T,
          ‖W1p.value (femSteeringControl φ rho f g T t : W1p volume Omega 2)‖ ^ 2)
        ≤ (K / Real.sqrt γ) * (T ^ (-2 : ℝ)) * ‖WithLp.toLp 2 Y₀hat‖ := hsqrt
      _ ≤ (K / Real.sqrt γ) * (T ^ (-(3 / 2 : ℝ))) * ‖WithLp.toLp 2 Y₀hat‖ := by gcongr
      _ ≤ max C₁ C₂ * T ^ (-(3 / 2 : ℝ)) * ‖WithLp.toLp 2 Y₀hat‖ := by
          have hC₂ : K / Real.sqrt γ ≤ max C₁ C₂ :=
            le_trans (by dsimp only [C₂]; linarith) (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC₂ (Real.rpow_nonneg hT.le _)) hY0

/-- Bounded-horizon uniform FEM null-controllability theorem for $0 < T \le T_0$. -/
theorem fem_null_controllability_uniform_bound
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {rho T₀ : ℝ} (hrho : 0 < rho) (_ : 0 < T₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} (φ : Fin N → W1p0 volume Omega 2),
      LinearIndependent ℝ φ → ∀ {T : ℝ}, T ∈ Set.Ioc (0 : ℝ) T₀ → ∀ f g : Fin N → ℝ,
        femCoeffSolution φ rho f g (femSteeringControlCoeff φ rho f g T) T = 0 ∧
        Real.sqrt (∫ t in (0 : ℝ)..T,
          ‖W1p.value (femSteeringControl φ rho f g T t : W1p volume Omega 2)‖ ^ 2) ≤
          C * T ^ (-(3 / 2 : ℝ)) *
            Real.sqrt (‖W1p.value (femCombo φ f : W1p volume Omega 2)‖ ^ 2 +
              ‖W1p.value (femCombo φ g : W1p volume Omega 2)‖ ^ 2) := by
  obtain ⟨C, hC, hall⟩ := fem_null_controllability_uniform_bound_all_pos hOmega_bdd hrho
  exact ⟨C, hC, fun φ hφ _ hT f g ↦ hall φ hφ hT.1 f g⟩

end FemNullControllability

end Papers.arxiv_2209_08486
