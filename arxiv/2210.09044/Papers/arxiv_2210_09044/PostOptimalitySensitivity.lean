module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   "Hyper-differential sensitivity analysis with respect to model discrepancy: Optimal solution
   updating", arXiv:2210.09044 (v3), https://arxiv.org/abs/2210.09044v3, DOI:
   https://doi.org/10.1016/j.cma.2023.116082. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09044.DiscrepancyOperator
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Post-Optimality Sensitivity Analysis with Respect to Model Discrepancy

This module formalizes the parameterized optimization formulation, first- and second-order
optimality operators, Implicit Function Theorem sensitivity operator, and Chain/Product Rule
Kronecker representation of the mixed second-derivative matrix `B` from Sections 2 and 3 of
`arXiv:2210.09044v3`.

## Main declarations

* `Papers.arxiv_2210_09044.perturbedObjective` and
  `Papers.arxiv_2210_09044.perturbedObjectiveLp`: parameterized reduced objective
  `Ĵ(z, θ) = J(S̃(z) + δ(z, θ), z)` and its `EuclideanSpace` lift.
* `Papers.arxiv_2210_09044.gradZ`, `Papers.arxiv_2210_09044.hessZZ`,
  `Papers.arxiv_2210_09044.hessZTheta`, and `Papers.arxiv_2210_09044.mixedSensitivityMatrix`:
  coordinate gradient `∇_z Ĵ`, Hessian `H = ∇_{z,z} Ĵ`, and mixed sensitivity Jacobian
  `B = ∇_{z,θ} Ĵ(z̃, 0)`.
* `Papers.arxiv_2210_09044.jacZ`, `Papers.arxiv_2210_09044.gradU`,
  `Papers.arxiv_2210_09044.gradJZ`, `Papers.arxiv_2210_09044.hessUU`,
  `Papers.arxiv_2210_09044.crossZU`, and `Papers.arxiv_2210_09044.gradUCrossKron`:
  discretized state/controller derivatives and Kronecker block `(0, ∇_u J ⊗ M_z)`.
* `Papers.arxiv_2210_09044.exists_local_optimal_solution_map` and
  `Papers.arxiv_2210_09044.fderiv_sensitivity_eq`: Implicit Function Theorem existence and
  differentiability of the local stationary-point solution map `F` around `θ = 0` with Fréchet
  derivative `-H⁻¹ B`.
* `Papers.arxiv_2210_09044.mixed_second_deriv_perturbedObjective_eq`,
  `Papers.arxiv_2210_09044.mixedSensitivityMatrix_eq_abstract`,
  `Papers.arxiv_2210_09044.crossZU_eq_zero_of_separable`, and
  `Papers.arxiv_2210_09044.mixedSensitivityMatrix_eq_of_zero_cross`: Chain and Product Rule
  derivations for `∇_{z,θ} Ĵ` and `B`.

## Source correspondence

* `main.tex` (`arXiv:2210.09044v3`): Section 2 and Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_09044

open Matrix
open scoped Topology ContDiff Kronecker

section ParameterizedObjective

variable {ιm ιn : Type*}

/-- The parameterized discretized reduced objective `Ĵ(z, θ) = J(S̃(z) + δ(z, θ), z)`. -/
noncomputable def perturbedObjective [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) : ℝ :=
  J (STilde z + discrepancyEval M_z z θ) z

theorem perturbedObjective_def [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ)) (M_z : Matrix ιn ιn ℝ) :
    perturbedObjective J STilde M_z = fun z θ ↦ J (STilde z + discrepancyEval M_z z θ) z := by
  rfl

@[simp]
theorem perturbedObjective_apply [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    perturbedObjective J STilde M_z z θ = J (STilde z + discrepancyEval M_z z θ) z := by
  rfl

/-- At `θ = 0`, `perturbedObjective` recovers the low-fidelity objective `J(S̃(z), z)`. -/
theorem perturbedObjective_zero [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) :
    perturbedObjective J STilde M_z z 0 = J (STilde z) z := by
  simp [perturbedObjective_apply]

/-- When `δ(z, θ) = S(z) - S̃(z)`, `perturbedObjective` recovers `J(S(z), z)`. -/
theorem perturbedObjective_of_true_discrepancy [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (S STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ)
    (hδ : discrepancyEval M_z z θ = S z - STilde z) :
    perturbedObjective J STilde M_z z θ = J (S z) z := by
  rw [perturbedObjective_apply, hδ, add_sub_cancel]

/-- Lift of `perturbedObjective` to `EuclideanSpace ℝ ιn × EuclideanSpace ℝ (ParamIdx ιm ιn)`. -/
noncomputable def perturbedObjectiveLp [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ)) (M_z : Matrix ιn ιn ℝ)
    (p : EuclideanSpace ℝ ιn × EuclideanSpace ℝ (ParamIdx ιm ιn)) : ℝ :=
  perturbedObjective J STilde M_z p.1.ofLp p.2.ofLp

theorem perturbedObjectiveLp_def [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ)) (M_z : Matrix ιn ιn ℝ) :
    perturbedObjectiveLp J STilde M_z =
      fun p ↦ perturbedObjective J STilde M_z p.1.ofLp p.2.ofLp := by
  rfl

@[simp]
theorem perturbedObjectiveLp_apply [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ)) (M_z : Matrix ιn ιn ℝ)
    (p : EuclideanSpace ℝ ιn × EuclideanSpace ℝ (ParamIdx ιm ιn)) :
    perturbedObjectiveLp J STilde M_z p = perturbedObjective J STilde M_z p.1.ofLp p.2.ofLp := by
  rfl

end ParameterizedObjective

section DerivativeOperators

variable {ιm ιn : Type*}

/-- Coordinate bridge: `ContDiffAt` of `perturbedObjectiveLp` on `EuclideanSpace` is equivalent
to `ContDiffAt` of uncurried `perturbedObjective` on `(ιn → ℝ) × (ParamIdx ιm ιn → ℝ)`. -/
theorem contDiffAt_perturbedObjectiveLp_iff [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (n : ℕ∞ω) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    ContDiffAt ℝ n (perturbedObjectiveLp J STilde M_z) (WithLp.toLp 2 z, WithLp.toLp 2 θ) ↔
      ContDiffAt ℝ n
        (fun p : (ιn → ℝ) × (ParamIdx ιm ιn → ℝ) ↦ perturbedObjective J STilde M_z p.1 p.2)
        (z, θ) := by
  let e := (EuclideanSpace.equiv ιn ℝ).prodCongr (EuclideanSpace.equiv (ParamIdx ιm ιn) ℝ)
  constructor
  · intro h
    exact (h.comp (z, θ) e.symm.contDiff.contDiffAt : _)
  · intro h
    exact (h.comp (WithLp.toLp 2 z, WithLp.toLp 2 θ) e.contDiff.contDiffAt : _)

/-- Arbitrary-order `C^n` smoothness of the discrepancy map `(z, θ) ↦ δ(z, θ)`. -/
theorem contDiff_discrepancyEval [Fintype ιm] [Fintype ιn] (M_z : Matrix ιn ιn ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n
      (fun p : (ιn → ℝ) × (ParamIdx ιm ιn → ℝ) ↦ discrepancyEval (ιm := ιm) M_z p.1 p.2) := by
  rw [contDiff_pi]
  intro i
  simp only [discrepancyEval_apply, Matrix.mulVec, dotProduct]
  fun_prop

/-- `C^2` regularity of `perturbedObjectiveLp` at `(z̃, 0)` from `C^2` of `J` and `S̃`. -/
theorem contDiffAt_perturbedObjectiveLp [Fintype ιm] [Fintype ιn]
    {J : (ιm → ℝ) → (ιn → ℝ) → ℝ} {STilde : (ιn → ℝ) → (ιm → ℝ)}
    (M_z : Matrix ιn ιn ℝ) {zTilde : ιn → ℝ}
    (hJ : ContDiffAt ℝ 2 (Function.uncurry J) (STilde zTilde, zTilde))
    (hS : ContDiffAt ℝ 2 STilde zTilde) :
    ContDiffAt ℝ 2 (perturbedObjectiveLp J STilde M_z) (WithLp.toLp 2 zTilde, 0) := by
  rw [show (0 : EuclideanSpace ℝ (ParamIdx ιm ιn)) = WithLp.toLp 2 0 from rfl,
    contDiffAt_perturbedObjectiveLp_iff]
  have harg : ContDiffAt ℝ 2
      (fun p : (ιn → ℝ) × (ParamIdx ιm ιn → ℝ) ↦
        (STilde p.1 + discrepancyEval M_z p.1 p.2, p.1)) (zTilde, 0) :=
    ((hS.comp (zTilde, 0) contDiffAt_fst).add
      (contDiff_discrepancyEval M_z).contDiffAt).prodMk contDiffAt_fst
  have hJ0 : ContDiffAt ℝ 2 (Function.uncurry J)
      (STilde zTilde + discrepancyEval M_z zTilde 0, zTilde) := by simpa using hJ
  exact hJ0.comp (zTilde, 0) harg

private theorem fderiv_coord_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (L : (ι → ℝ) →L[ℝ] E) (v : ι → ℝ) :
    L v = ∑ j : ι, v j • L (Pi.single j 1) := by
  have hv : v = ∑ j : ι, v j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

/-- Coordinate gradient `∇_z Ĵ(z, θ)` of `perturbedObjective` with respect to `z`. -/
noncomputable def gradZ [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) : ιn → ℝ := by
  classical
  exact fun j ↦ fderiv ℝ (fun z' ↦ perturbedObjective J STilde M_z z' θ) z (Pi.single j 1)

theorem gradZ_def [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    gradZ J STilde M_z z θ = by
      classical
      exact fun j ↦ fderiv ℝ (fun z' ↦ perturbedObjective J STilde M_z z' θ) z (Pi.single j 1) := by
  rfl

@[simp]
theorem gradZ_apply [Fintype ιm] [Fintype ιn] [DecidableEq ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) (j : ιn) :
    gradZ J STilde M_z z θ j =
      fderiv ℝ (fun z' ↦ perturbedObjective J STilde M_z z' θ) z (Pi.single j 1) := by
  rw [gradZ_def]; dsimp only; congr!

/-- Directional Fréchet derivative of `perturbedObjective` in `z` equals `gradZ ⬝ᵥ dz`. -/
theorem fderiv_perturbedObjective_z_eq_dotProduct [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z dz : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    fderiv ℝ (fun z' ↦ perturbedObjective J STilde M_z z' θ) z dz =
      gradZ J STilde M_z z θ ⬝ᵥ dz := by
  classical
  rw [fderiv_coord_sum]
  simp [dotProduct, mul_comm]

/-- Hessian matrix `H = ∇_{z,z} Ĵ(z, θ)` with `(j, k)` entry `∂_{z_k} (∇_z Ĵ)_j`. -/
noncomputable def hessZZ [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) : Matrix ιn ιn ℝ := by
  classical
  exact Matrix.of fun j k ↦ fderiv ℝ (fun z' ↦ gradZ J STilde M_z z' θ) z (Pi.single k 1) j

theorem hessZZ_def [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    hessZZ J STilde M_z z θ = by
      classical
      exact Matrix.of fun j k ↦
        fderiv ℝ (fun z' ↦ gradZ J STilde M_z z' θ) z (Pi.single k 1) j := by
  rfl

@[simp]
theorem hessZZ_apply [Fintype ιm] [Fintype ιn] [DecidableEq ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) (j k : ιn) :
    hessZZ J STilde M_z z θ j k =
      fderiv ℝ (fun z' ↦ gradZ J STilde M_z z' θ) z (Pi.single k 1) j := by
  rw [hessZZ_def]; simp only [Matrix.of_apply]; congr!

/-- Directional Fréchet derivative of `gradZ` in `z` equals `hessZZ *ᵥ dz`. -/
theorem fderiv_gradZ_z_eq_mulVec [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z dz : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    fderiv ℝ (fun z' ↦ gradZ J STilde M_z z' θ) z dz = hessZZ J STilde M_z z θ *ᵥ dz := by
  classical
  ext j; rw [fderiv_coord_sum]; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- At `θ = 0`, `gradZ` does not depend on `M_z` since `δ(z, 0) = 0`. -/
theorem gradZ_zero_indep_massMatrix [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M₁ M₂ : Matrix ιn ιn ℝ) (z : ιn → ℝ) :
    gradZ J STilde M₁ z 0 = gradZ J STilde M₂ z 0 := by
  classical
  ext j; simp only [gradZ_apply, perturbedObjective_zero]

/-- At `θ = 0`, the Hessian `H` is independent of `M_z` (`main.tex` Section 3, line 156). -/
theorem hessZZ_zero_indep_massMatrix [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M₁ M₂ : Matrix ιn ιn ℝ) (z : ιn → ℝ) :
    hessZZ J STilde M₁ z 0 = hessZZ J STilde M₂ z 0 := by
  classical
  ext j k; simp only [hessZZ_apply, funext (gradZ_zero_indep_massMatrix J STilde M₁ M₂)]

/-- Mixed second-derivative matrix `∇_{z,θ} Ĵ(z, θ)` with `(j, q)` entry `∂_{θ_q} (∇_z Ĵ)_j`. -/
noncomputable def hessZTheta [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    Matrix ιn (ParamIdx ιm ιn) ℝ := by
  classical
  exact Matrix.of fun j q ↦ fderiv ℝ (fun θ' ↦ gradZ J STilde M_z z θ') θ (Pi.single q 1) j

theorem hessZTheta_def [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    hessZTheta J STilde M_z z θ = by
      classical
      exact Matrix.of fun j q ↦
        fderiv ℝ (fun θ' ↦ gradZ J STilde M_z z θ') θ (Pi.single q 1) j := by
  rfl

@[simp]
theorem hessZTheta_apply [Fintype ιm] [Fintype ιn] [DecidableEq (ParamIdx ιm ιn)]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ)
    (j : ιn) (q : ParamIdx ιm ιn) :
    hessZTheta J STilde M_z z θ j q =
      fderiv ℝ (fun θ' ↦ gradZ J STilde M_z z θ') θ (Pi.single q 1) j := by
  rw [hessZTheta_def]; simp only [Matrix.of_apply]; congr!

/-- Directional Fréchet derivative of `gradZ` in `θ` equals `hessZTheta *ᵥ dθ`. -/
theorem fderiv_gradZ_theta_eq_mulVec [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ dθ : ParamIdx ιm ιn → ℝ) :
    fderiv ℝ (fun θ' ↦ gradZ J STilde M_z z θ') θ dθ = hessZTheta J STilde M_z z θ *ᵥ dθ := by
  classical
  ext j; rw [fderiv_coord_sum]; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- The mixed sensitivity matrix `B = ∇_{z,θ} Ĵ(z̃, 0)` evaluated at `θ = 0`. -/
noncomputable def mixedSensitivityMatrix [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) : Matrix ιn (ParamIdx ιm ιn) ℝ :=
  hessZTheta J STilde M_z z 0

theorem mixedSensitivityMatrix_def [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) :
    mixedSensitivityMatrix J STilde M_z z = hessZTheta J STilde M_z z 0 := by
  rfl

@[simp]
theorem mixedSensitivityMatrix_apply [Fintype ιm] [Fintype ιn] [DecidableEq (ParamIdx ιm ιn)]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (STilde : (ιn → ℝ) → (ιm → ℝ))
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (j : ιn) (q : ParamIdx ιm ιn) :
    mixedSensitivityMatrix J STilde M_z z j q =
      fderiv ℝ (fun θ' ↦ gradZ J STilde M_z z θ') 0 (Pi.single q 1) j := by
  rw [mixedSensitivityMatrix_def, hessZTheta_apply]

/-- Coordinate Jacobian matrix `∇_z S(z)` of `S : (ιq → ℝ) → (ιp → ℝ)`. -/
noncomputable def jacZ {ιp ιq : Type*}
    (S : (ιq → ℝ) → (ιp → ℝ)) (z : ιq → ℝ) : Matrix ιp ιq ℝ := by
  classical
  exact Matrix.of fun i j ↦ fderiv ℝ S z (Pi.single j 1) i

theorem jacZ_def {ιp ιq : Type*}
    (S : (ιq → ℝ) → (ιp → ℝ)) (z : ιq → ℝ) :
    jacZ S z = by classical exact Matrix.of fun i j ↦ fderiv ℝ S z (Pi.single j 1) i := by
  rfl

@[simp]
theorem jacZ_apply {ιp ιq : Type*} [DecidableEq ιq]
    (S : (ιq → ℝ) → (ιp → ℝ)) (z : ιq → ℝ) (i : ιp) (j : ιq) :
    jacZ S z i j = fderiv ℝ S z (Pi.single j 1) i := by
  rw [jacZ_def]; simp only [Matrix.of_apply]; congr!

/-- Directional Fréchet derivative of `S` equals `jacZ S z *ᵥ dz`. -/
theorem fderiv_eq_jacZ_mulVec {ιp ιq : Type*} [Fintype ιq]
    (S : (ιq → ℝ) → (ιp → ℝ)) (z dz : ιq → ℝ) :
    fderiv ℝ S z dz = jacZ S z *ᵥ dz := by
  classical
  ext i; rw [fderiv_coord_sum]; simp [Matrix.mulVec, dotProduct, mul_comm]

@[simp]
theorem jacZ_const {ιp ιq : Type*} (c : ιp → ℝ) (z : ιq → ℝ) :
    jacZ (fun _ : ιq → ℝ ↦ c) z = 0 := by
  classical
  ext i j; simp

/-- Partial gradient `∇_u J(u, z)` of `J` with respect to the state vector `u`. -/
noncomputable def gradU
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u : ιm → ℝ) (z : ιn → ℝ) : ιm → ℝ := by
  classical
  exact fun i ↦ fderiv ℝ (fun u' ↦ J u' z) u (Pi.single i 1)

theorem gradU_def
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u : ιm → ℝ) (z : ιn → ℝ) :
    gradU J u z = by classical exact fun i ↦ fderiv ℝ (fun u' ↦ J u' z) u (Pi.single i 1) := by
  rfl

@[simp]
theorem gradU_apply [DecidableEq ιm]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u : ιm → ℝ) (z : ιn → ℝ) (i : ιm) :
    gradU J u z i = fderiv ℝ (fun u' ↦ J u' z) u (Pi.single i 1) := by
  rw [gradU_def]; dsimp only; congr!

/-- Partial directional Fréchet derivative of `J` in `u` equals `gradU J u z ⬝ᵥ du`. -/
theorem fderiv_u_eq_gradU_dotProduct [Fintype ιm]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u du : ιm → ℝ) (z : ιn → ℝ) :
    fderiv ℝ (fun u' ↦ J u' z) u du = gradU J u z ⬝ᵥ du := by
  classical
  rw [fderiv_coord_sum]; simp [dotProduct, mul_comm]

/-- Partial gradient `∇_z J(u, z)` of `J` with respect to `z` (holding `u` fixed). -/
noncomputable def gradJZ
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u : ιm → ℝ) (z : ιn → ℝ) : ιn → ℝ := by
  classical
  exact fun j ↦ fderiv ℝ (fun z' ↦ J u z') z (Pi.single j 1)

theorem gradJZ_def
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u : ιm → ℝ) (z : ιn → ℝ) :
    gradJZ J u z = by classical exact fun j ↦ fderiv ℝ (fun z' ↦ J u z') z (Pi.single j 1) := by
  rfl

@[simp]
theorem gradJZ_apply [DecidableEq ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u : ιm → ℝ) (z : ιn → ℝ) (j : ιn) :
    gradJZ J u z j = fderiv ℝ (fun z' ↦ J u z') z (Pi.single j 1) := by
  rw [gradJZ_def]; dsimp only; congr!

/-- Partial directional Fréchet derivative of `J` in `z` equals `gradJZ J u z ⬝ᵥ dz`. -/
theorem fderiv_z_eq_gradJZ_dotProduct [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u : ιm → ℝ) (z dz : ιn → ℝ) :
    fderiv ℝ (fun z' ↦ J u z') z dz = gradJZ J u z ⬝ᵥ dz := by
  classical
  rw [fderiv_coord_sum]; simp [dotProduct, mul_comm]

/-- State Hessian matrix `∇_{u,u} J(u, z)` with `(i, k)` entry `∂_{u_k} (∇_u J)_i`. -/
noncomputable def hessUU
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u : ιm → ℝ) (z : ιn → ℝ) : Matrix ιm ιm ℝ := by
  classical
  exact Matrix.of fun i k ↦ fderiv ℝ (fun u' ↦ gradU J u' z) u (Pi.single k 1) i

theorem hessUU_def
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u : ιm → ℝ) (z : ιn → ℝ) :
    hessUU J u z = by
      classical
      exact Matrix.of fun i k ↦ fderiv ℝ (fun u' ↦ gradU J u' z) u (Pi.single k 1) i := by
  rfl

@[simp]
theorem hessUU_apply [DecidableEq ιm]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u : ιm → ℝ) (z : ιn → ℝ) (i k : ιm) :
    hessUU J u z i k = fderiv ℝ (fun u' ↦ gradU J u' z) u (Pi.single k 1) i := by
  rw [hessUU_def]; simp only [Matrix.of_apply]; congr!

/-- Directional Fréchet derivative of `gradU` in `u` equals `hessUU J u z *ᵥ du`. -/
theorem fderiv_gradU_eq_hessUU_mulVec [Fintype ιm]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u du : ιm → ℝ) (z : ιn → ℝ) :
    fderiv ℝ (fun u' ↦ gradU J u' z) u du = hessUU J u z *ᵥ du := by
  classical
  ext i; rw [fderiv_coord_sum]; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Cross partial-derivative matrix `∇_{z,u} J(u, z)` with `(j, k)` entry `∂_{u_k} (∇_z J)_j`. -/
noncomputable def crossZU
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u : ιm → ℝ) (z : ιn → ℝ) : Matrix ιn ιm ℝ := by
  classical
  exact Matrix.of fun j k ↦ fderiv ℝ (fun u' ↦ gradJZ J u' z) u (Pi.single k 1) j

theorem crossZU_def
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u : ιm → ℝ) (z : ιn → ℝ) :
    crossZU J u z = by
      classical
      exact Matrix.of fun j k ↦ fderiv ℝ (fun u' ↦ gradJZ J u' z) u (Pi.single k 1) j := by
  rfl

@[simp]
theorem crossZU_apply [DecidableEq ιm]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u : ιm → ℝ) (z : ιn → ℝ) (j : ιn) (k : ιm) :
    crossZU J u z j k = fderiv ℝ (fun u' ↦ gradJZ J u' z) u (Pi.single k 1) j := by
  rw [crossZU_def]; simp only [Matrix.of_apply]; congr!

/-- Directional Fréchet derivative of `gradJZ` in `u` equals `crossZU J u z *ᵥ du`. -/
theorem fderiv_gradJZ_eq_crossZU_mulVec [Fintype ιm]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (u du : ιm → ℝ) (z : ιn → ℝ) :
    fderiv ℝ (fun u' ↦ gradJZ J u' z) u du = crossZU J u z *ᵥ du := by
  classical
  ext i; rw [fderiv_coord_sum]; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Block Kronecker matrix `(0, ∇_u J(u, z) ⊗ M_z) : Matrix ιn (ParamIdx ιm ιn) ℝ`. -/
noncomputable def gradUCrossKron
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (M_z : Matrix ιn ιn ℝ)
    (u : ιm → ℝ) (z : ιn → ℝ) : Matrix ιn (ParamIdx ιm ιn) ℝ :=
  Matrix.of fun j ↦ Sum.elim (fun _ ↦ 0) (fun ir ↦ gradU J u z ir.1 * M_z j ir.2)

theorem gradUCrossKron_def
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (M_z : Matrix ιn ιn ℝ) (u : ιm → ℝ) (z : ιn → ℝ) :
    gradUCrossKron J M_z u z =
      Matrix.of fun j ↦ Sum.elim (fun _ ↦ 0) (fun ir ↦ gradU J u z ir.1 * M_z j ir.2) := by
  rfl

@[simp]
theorem gradUCrossKron_inl
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (M_z : Matrix ιn ιn ℝ)
    (u : ιm → ℝ) (z : ιn → ℝ) (j : ιn) (k : ιm) :
    gradUCrossKron J M_z u z j (Sum.inl k) = 0 := by
  rfl

@[simp]
theorem gradUCrossKron_inr
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (M_z : Matrix ιn ιn ℝ)
    (u : ιm → ℝ) (z : ιn → ℝ) (j : ιn) (ir : ιm × ιn) :
    gradUCrossKron J M_z u z j (Sum.inr ir) = gradU J u z ir.1 * M_z j ir.2 := by
  rfl

/-- Bridge showing the `Sum.inr` block of `gradUCrossKron` equals
`replicateRow Unit (gradU J u z) ⊗ₖ M_z`. -/
theorem gradUCrossKron_inr_eq_kronecker
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (M_z : Matrix ιn ιn ℝ) (u : ιm → ℝ) (z : ιn → ℝ) :
    (Matrix.of fun j (ir : ιm × ιn) ↦ gradUCrossKron J M_z u z j (Sum.inr ir)) =
      (Matrix.replicateRow Unit (gradU J u z) ⊗ₖ M_z).submatrix
        (Equiv.punitProd ιn).symm id := by
  ext j ⟨i, r⟩; simp

/-- Action of `gradUCrossKron` on `Sum.elim θ₀ (v ⊗ w)` gives `(∇_u J ⬝ᵥ v) • (M_z *ᵥ w)`. -/
theorem gradUCrossKron_mulVec_tensor [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (M_z : Matrix ιn ιn ℝ)
    (u : ιm → ℝ) (z : ιn → ℝ) (θ₀ v : ιm → ℝ) (w : ιn → ℝ) :
    gradUCrossKron J M_z u z *ᵥ Sum.elim θ₀ (fun ir ↦ v ir.1 * w ir.2) =
      (gradU J u z ⬝ᵥ v) • (M_z *ᵥ w) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    gradUCrossKron_inl, gradUCrossKron_inr, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, zero_add, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

end DerivativeOperators

section ImplicitFunctionSensitivity

variable {ιm ιn : Type*}

private theorem coordHess_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} {x : ι → ℝ} (hg : ContDiffAt ℝ 2 g x) :
    (Matrix.of fun j k : ι ↦
      fderiv ℝ (fun x' j' ↦ fderiv ℝ g x' (Pi.single j' 1)) x (Pi.single k 1) j).IsSymm := by
  have hsymm : IsSymmSndFDerivAt ℝ g x := hg.isSymmSndFDerivAt (by simp)
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    hg.fderiv_right_succ.differentiableAt one_ne_zero
  let ev : ι → ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun j' ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single j' 1)
  have hdiff : ∀ j' : ι, DifferentiableAt ℝ (fun x' ↦ ev j' (fderiv ℝ g x')) x :=
    fun j' ↦ (ev j').differentiableAt.comp x hg'
  have hcomp : ∀ j' r : ι,
      fderiv ℝ (fun x' ↦ ev j' (fderiv ℝ g x')) x (Pi.single r 1) =
        fderiv ℝ (fderiv ℝ g) x (Pi.single r 1) (Pi.single j' 1) :=
    fun j' r ↦ DFunLike.congr_fun
      (((ev j').hasFDerivAt.comp x hg'.hasFDerivAt).fderiv) (Pi.single r 1)
  ext j k
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  change (fderiv ℝ (fun x' j' ↦ ev j' (fderiv ℝ g x')) x (Pi.single j 1)) k =
    (fderiv ℝ (fun x' j' ↦ ev j' (fderiv ℝ g x')) x (Pi.single k 1)) j
  rw [fderiv_pi hdiff, ContinuousLinearMap.pi_apply, ContinuousLinearMap.pi_apply,
    hcomp k j, hcomp j k]
  exact hsymm.eq (Pi.single j 1) (Pi.single k 1)

/-- Symmetry of `hessZZ` whenever `perturbedObjectiveLp` is `C^2` at `(z, θ)`. -/
theorem hessZZ_isSymm [Fintype ιm] [Fintype ιn]
    {J : (ιm → ℝ) → (ιn → ℝ) → ℝ} {STilde : (ιn → ℝ) → (ιm → ℝ)}
    {M_z : Matrix ιn ιn ℝ} {z : ιn → ℝ} {θ : ParamIdx ιm ιn → ℝ}
    (hJ : ContDiffAt ℝ 2 (perturbedObjectiveLp J STilde M_z)
      (WithLp.toLp 2 z, WithLp.toLp 2 θ)) :
    (hessZZ J STilde M_z z θ).IsSymm := by
  classical
  have hφ := (contDiffAt_perturbedObjectiveLp_iff J STilde M_z 2 z θ).mp hJ
  have hg : ContDiffAt ℝ 2 (fun z' ↦ perturbedObjective J STilde M_z z' θ) z :=
    hφ.comp z (contDiffAt_id.prodMk contDiffAt_const)
  simpa [hessZZ_def, gradZ_def] using coordHess_isSymm hg

/-- Symmetry of `hessUU J u z` whenever `u' ↦ J u' z` is `C^2` at `u`. -/
theorem hessUU_isSymm [Fintype ιm]
    {J : (ιm → ℝ) → (ιn → ℝ) → ℝ} {u : ιm → ℝ} {z : ιn → ℝ}
    (hJ : ContDiffAt ℝ 2 (fun u' ↦ J u' z) u) :
    (hessUU J u z).IsSymm := by
  classical
  simpa [hessUU_def, gradU_def] using coordHess_isSymm hJ

private theorem contDiffAt_gradZ_prod [Fintype ιm] [Fintype ιn]
    {J : (ιm → ℝ) → (ιn → ℝ) → ℝ} {STilde : (ιn → ℝ) → (ιm → ℝ)}
    {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {θ₀ : ParamIdx ιm ιn → ℝ}
    (hJ : ContDiffAt ℝ 2 (perturbedObjectiveLp J STilde M_z)
      (WithLp.toLp 2 zTilde, WithLp.toLp 2 θ₀)) :
    ContDiffAt ℝ 1
      (fun q : (ParamIdx ιm ιn → ℝ) × (ιn → ℝ) ↦ gradZ J STilde M_z q.2 q.1) (θ₀, zTilde) := by
  classical
  let φ : (ιn → ℝ) × (ParamIdx ιm ιn → ℝ) → ℝ := fun p ↦ perturbedObjective J STilde M_z p.1 p.2
  have hφ : ContDiffAt ℝ 2 φ (zTilde, θ₀) :=
    (contDiffAt_perturbedObjectiveLp_iff J STilde M_z 2 zTilde θ₀).mp hJ
  let L : (((ιn → ℝ) × (ParamIdx ιm ιn → ℝ)) →L[ℝ] ℝ) →L[ℝ] (ιn → ℝ) :=
    ContinuousLinearMap.pi fun j ↦
      ContinuousLinearMap.apply ℝ ℝ ((Pi.single j 1 : ιn → ℝ), (0 : ParamIdx ιm ιn → ℝ))
  have hswap : ContDiffAt ℝ 1
      (fun q : (ParamIdx ιm ιn → ℝ) × (ιn → ℝ) ↦ (q.2, q.1)) (θ₀, zTilde) :=
    contDiffAt_snd.prodMk contDiffAt_fst
  have hcomp : ContDiffAt ℝ 1
      (fun q : (ParamIdx ιm ιn → ℝ) × (ιn → ℝ) ↦ L (fderiv ℝ φ (q.2, q.1))) (θ₀, zTilde) :=
    L.contDiff.contDiffAt.comp (θ₀, zTilde) (hφ.fderiv_right_succ.comp (θ₀, zTilde) hswap)
  obtain ⟨u, hu_mem, hu_diff⟩ := hφ.contDiffOn (by decide : (1 : ℕ∞ω) ≤ 2) (by simp)
  have hev_diff := (hu_diff.differentiableOn one_ne_zero).eventually_differentiableAt hu_mem
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hswap.continuousAt.eventually hev_diff] with q hq
  ext j
  simp only [gradZ_apply, L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.apply_apply]
  have hinl : HasFDerivAt (fun z' : ιn → ℝ ↦ (z', q.1))
      (ContinuousLinearMap.inl ℝ (ιn → ℝ) (ParamIdx ιm ιn → ℝ)) q.2 :=
    (hasFDerivAt_id q.2).prodMk (hasFDerivAt_const q.1 q.2)
  have hslice : HasFDerivAt (φ ∘ fun z' : ιn → ℝ ↦ (z', q.1))
      ((fderiv ℝ φ (q.2, q.1)).comp (.inl ℝ (ιn → ℝ) (ParamIdx ιm ιn → ℝ))) q.2 :=
    hq.hasFDerivAt.comp q.2 hinl
  exact DFunLike.congr_fun hslice.fderiv (Pi.single j 1)

private noncomputable def mulVecCLM {ιp ιq : Type*} [Fintype ιq]
    (M : Matrix ιp ιq ℝ) : (ιq → ℝ) →L[ℝ] (ιp → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j : ιq, M i j • ContinuousLinearMap.proj j

private theorem mulVecCLM_apply {ιp ιq : Type*} [Fintype ιq]
    (M : Matrix ιp ιq ℝ) (v : ιq → ℝ) : mulVecCLM M v = M *ᵥ v := by
  ext i; simp [mulVecCLM, Matrix.mulVec, dotProduct]

/-- **Implicit Function Theorem Post-Optimality Sensitivity** (`main.tex` Section 3,
Eq. `\eqref{eqn:dis_sen_op}`): under `C^2` regularity at `(z̃, 0)`, first-order optimality
`gradZ J STilde M_z z̃ 0 = 0`, and positive definiteness of `H = hessZZ J STilde M_z z̃ 0`, there
exists a local stationary-point map `F` with `F 0 = z̃` and Fréchet derivative `-H⁻¹ B` at `0`. -/
theorem exists_local_optimal_solution_map [Fintype ιm] [Fintype ιn] [DecidableEq ιn]
    {J : (ιm → ℝ) → (ιn → ℝ) → ℝ} {STilde : (ιn → ℝ) → (ιm → ℝ)}
    {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ}
    (hJ : ContDiffAt ℝ 2 (perturbedObjectiveLp J STilde M_z) (WithLp.toLp 2 zTilde, 0))
    (hopt : gradZ J STilde M_z zTilde 0 = 0)
    (hH : (hessZZ J STilde M_z zTilde 0).PosDef) :
    ∃ F : (ParamIdx ιm ιn → ℝ) → (ιn → ℝ),
      F 0 = zTilde ∧
      (∀ᶠ θ in 𝓝 0, gradZ J STilde M_z (F θ) θ = 0) ∧
      ContDiffAt ℝ 1
        (fun θ : EuclideanSpace ℝ (ParamIdx ιm ιn) ↦ WithLp.toLp 2 (F θ.ofLp)) 0 ∧
      DifferentiableAt ℝ
        (fun θ : EuclideanSpace ℝ (ParamIdx ιm ιn) ↦ WithLp.toLp 2 (F θ.ofLp)) 0 ∧
      (∀ θLp : EuclideanSpace ℝ (ParamIdx ιm ιn),
        fderiv ℝ (fun θ : EuclideanSpace ℝ (ParamIdx ιm ιn) ↦ WithLp.toLp 2 (F θ.ofLp)) 0 θLp =
          WithLp.toLp 2 (-((hessZZ J STilde M_z zTilde 0)⁻¹ *ᵥ
            (mixedSensitivityMatrix J STilde M_z zTilde *ᵥ θLp.ofLp)))) := by
  let Eθ := EuclideanSpace ℝ (ParamIdx ιm ιn)
  let Ez := EuclideanSpace ℝ ιn
  let eθ : Eθ ≃L[ℝ] (ParamIdx ιm ιn → ℝ) := EuclideanSpace.equiv (ParamIdx ιm ιn) ℝ
  let ez : Ez ≃L[ℝ] (ιn → ℝ) := EuclideanSpace.equiv ιn ℝ
  let G : Eθ × Ez → Ez := fun q ↦ ez.symm (gradZ J STilde M_z (ez q.2) (eθ q.1))
  have hG_pi := contDiffAt_gradZ_prod hJ
  have hG : ContDiffAt ℝ 1 G (0, WithLp.toLp 2 zTilde) := by
    have he : ContDiffAt ℝ 1 (eθ.prodCongr ez) (0, WithLp.toLp 2 zTilde) :=
      (eθ.prodCongr ez).contDiff.contDiffAt
    have h1 : ContDiffAt ℝ 1
        ((fun q : (ParamIdx ιm ιn → ℝ) × (ιn → ℝ) ↦ gradZ J STilde M_z q.2 q.1) ∘
          (eθ.prodCongr ez)) (0, WithLp.toLp 2 zTilde) :=
      ContDiffAt.comp (0, WithLp.toLp 2 zTilde) hG_pi he
    exact ez.symm.contDiff.contDiffAt.comp (0, WithLp.toLp 2 zTilde) h1
  have hG_diff : DifferentiableAt ℝ G (0, WithLp.toLp 2 zTilde) :=
    hG.differentiableAt one_ne_zero
  let H := hessZZ J STilde M_z zTilde 0
  let B := mixedSensitivityMatrix J STilde M_z zTilde
  have hGz : fderiv ℝ G (0, WithLp.toLp 2 zTilde) ∘L .inr ℝ Eθ Ez =
      (ez.symm : (ιn → ℝ) →L[ℝ] Ez) ∘L mulVecCLM H ∘L (ez : Ez →L[ℝ] (ιn → ℝ)) := by
    have hinr : HasFDerivAt (fun zLp : Ez ↦ ((0 : Eθ), zLp))
        (.inr ℝ Eθ Ez) (WithLp.toLp 2 zTilde) :=
      (hasFDerivAt_const (0 : Eθ) (WithLp.toLp 2 zTilde)).prodMk (hasFDerivAt_id _)
    have hslice : fderiv ℝ (G ∘ fun zLp : Ez ↦ ((0 : Eθ), zLp)) (WithLp.toLp 2 zTilde) =
        fderiv ℝ G (0, WithLp.toLp 2 zTilde) ∘L .inr ℝ Eθ Ez :=
      (hG_diff.hasFDerivAt.comp (WithLp.toLp 2 zTilde) hinr).fderiv
    rw [← hslice]
    have hfn : (G ∘ fun zLp : Ez ↦ ((0 : Eθ), zLp)) =
        (ez.symm ∘ fun z' ↦ gradZ J STilde M_z z' 0) ∘ ez := rfl
    rw [hfn, ez.comp_right_fderiv, ez.symm.comp_fderiv]
    ext v j
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    change (fderiv ℝ (fun z' ↦ gradZ J STilde M_z z' 0) zTilde v.ofLp) j =
      (mulVecCLM H v.ofLp) j
    rw [fderiv_gradZ_z_eq_mulVec, mulVecCLM_apply]
  have hGθ : fderiv ℝ G (0, WithLp.toLp 2 zTilde) ∘L .inl ℝ Eθ Ez =
      (ez.symm : (ιn → ℝ) →L[ℝ] Ez) ∘L mulVecCLM B ∘L (eθ : Eθ →L[ℝ] (ParamIdx ιm ιn → ℝ)) := by
    have hinl : HasFDerivAt (fun θLp : Eθ ↦ (θLp, WithLp.toLp 2 zTilde))
        (.inl ℝ Eθ Ez) (0 : Eθ) :=
      (hasFDerivAt_id (0 : Eθ)).prodMk (hasFDerivAt_const _ _)
    have hslice : fderiv ℝ (G ∘ fun θLp : Eθ ↦ (θLp, WithLp.toLp 2 zTilde)) 0 =
        fderiv ℝ G (0, WithLp.toLp 2 zTilde) ∘L .inl ℝ Eθ Ez :=
      (hG_diff.hasFDerivAt.comp (0 : Eθ) hinl).fderiv
    rw [← hslice]
    have hfn : (G ∘ fun θLp : Eθ ↦ (θLp, WithLp.toLp 2 zTilde)) =
        (ez.symm ∘ fun θ' ↦ gradZ J STilde M_z zTilde θ') ∘ eθ := rfl
    rw [hfn, eθ.comp_right_fderiv, ez.symm.comp_fderiv]
    ext w j
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    change (fderiv ℝ (fun θ' ↦ gradZ J STilde M_z zTilde θ') 0 w.ofLp) j =
      (mulVecCLM B w.ofLp) j
    rw [fderiv_gradZ_theta_eq_mulVec, mulVecCLM_apply, ← mixedSensitivityMatrix_def]
  let HinvCLM : Ez →L[ℝ] Ez :=
    (ez.symm : (ιn → ℝ) →L[ℝ] Ez) ∘L mulVecCLM H⁻¹ ∘L (ez : Ez →L[ℝ] (ιn → ℝ))
  have hH_unit : IsUnit H.det := hH.det_pos.ne'.isUnit
  have hcomp_right : (fderiv ℝ G (0, WithLp.toLp 2 zTilde) ∘L .inr ℝ Eθ Ez) ∘L HinvCLM =
      .id ℝ Ez := by
    rw [hGz]; ext v j
    simp only [HinvCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.id_apply]
    change (mulVecCLM H (mulVecCLM H⁻¹ v.ofLp)) j = v.ofLp j
    rw [mulVecCLM_apply, mulVecCLM_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv H hH_unit, Matrix.one_mulVec]
  have hcomp_left : HinvCLM ∘L (fderiv ℝ G (0, WithLp.toLp 2 zTilde) ∘L .inr ℝ Eθ Ez) =
      .id ℝ Ez := by
    rw [hGz]; ext v j
    simp only [HinvCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.id_apply]
    change (mulVecCLM H⁻¹ (mulVecCLM H v.ofLp)) j = v.ofLp j
    rw [mulVecCLM_apply, mulVecCLM_apply, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul H hH_unit, Matrix.one_mulVec]
  have hinv : (fderiv ℝ G (0, WithLp.toLp 2 zTilde) ∘L .inr ℝ Eθ Ez).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse hcomp_right hcomp_left
  have hinv_eq : (fderiv ℝ G (0, WithLp.toLp 2 zTilde) ∘L .inr ℝ Eθ Ez).inverse = HinvCLM :=
    ContinuousLinearMap.inverse_eq hcomp_right hcomp_left
  let ψ : Eθ → Ez := hG.implicitFunction one_ne_zero hinv
  let F : (ParamIdx ιm ιn → ℝ) → (ιn → ℝ) := fun θ ↦ (ψ (WithLp.toLp 2 θ)).ofLp
  have hψ_eq : (fun θ : Eθ ↦ WithLp.toLp 2 (F θ.ofLp)) = ψ := rfl
  refine ⟨F, congrArg WithLp.ofLp (hG.implicitFunction_apply_self one_ne_zero hinv), ?_, ?_, ?_, ?_⟩
  · have hev := hG.eventually_apply_implicitFunction one_ne_zero hinv
    have hG0 : G (0, WithLp.toLp 2 zTilde) = 0 := by
      change ez.symm (gradZ J STilde M_z zTilde 0) = 0; rw [hopt, map_zero]
    filter_upwards [eθ.symm.continuous.continuousAt.eventually hev] with θ hθ
    rw [hG0] at hθ
    exact congrArg ez hθ
  · rw [hψ_eq]; exact hG.contDiffAt_implicitFunction one_ne_zero hinv
  · rw [hψ_eq]
    exact (hG.hasStrictFDerivAt_implicitFunction one_ne_zero hinv).hasFDerivAt.differentiableAt
  · intro θLp
    rw [hψ_eq, (hG.hasStrictFDerivAt_implicitFunction one_ne_zero hinv).hasFDerivAt.fderiv,
      hinv_eq, hGθ]
    ext j
    simp only [HinvCLM, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearEquiv.coe_coe]
    change -(mulVecCLM H⁻¹ (mulVecCLM B θLp.ofLp) j) = (-(H⁻¹ *ᵥ (B *ᵥ θLp.ofLp))) j
    rw [mulVecCLM_apply, mulVecCLM_apply, Pi.neg_apply]

/-- Coordinate Jacobian formulation of Eq. `\eqref{eqn:dis_sen_op}`: `jacZ F 0 = -(H⁻¹ * B)`. -/
theorem fderiv_sensitivity_eq [Fintype ιm] [Fintype ιn] [DecidableEq ιn]
    {F : (ParamIdx ιm ιn → ℝ) → (ιn → ℝ)} {H : Matrix ιn ιn ℝ}
    {B : Matrix ιn (ParamIdx ιm ιn) ℝ}
    (hF : ∀ θLp : EuclideanSpace ℝ (ParamIdx ιm ιn),
      fderiv ℝ (fun θ : EuclideanSpace ℝ (ParamIdx ιm ιn) ↦ WithLp.toLp 2 (F θ.ofLp)) 0 θLp =
        WithLp.toLp 2 (-(H⁻¹ *ᵥ (B *ᵥ θLp.ofLp)))) :
    jacZ F 0 = -(H⁻¹ * B) := by
  classical
  let eθ := EuclideanSpace.equiv (ParamIdx ιm ιn) ℝ
  let ez := EuclideanSpace.equiv ιn ℝ
  ext j q
  rw [jacZ_apply]
  have h1 := hF (eθ.symm (Pi.single q 1))
  have h2 : fderiv ℝ ((ez.symm ∘ F) ∘ eθ) 0 =
      (ez.symm : (ιn → ℝ) →L[ℝ] EuclideanSpace ℝ ιn) ∘L fderiv ℝ F 0 ∘L
        (eθ : EuclideanSpace ℝ (ParamIdx ιm ιn) →L[ℝ] (ParamIdx ιm ιn → ℝ)) := by
    rw [eθ.comp_right_fderiv, ez.symm.comp_fderiv]; rfl
  change (fderiv ℝ ((ez.symm ∘ F) ∘ eθ) 0) (eθ.symm (Pi.single q 1)) = _ at h1
  rw [h2] at h1
  have h3 := congrArg (fun v ↦ v.ofLp j) h1
  change fderiv ℝ F 0 (Pi.single q 1) j = (-(H⁻¹ *ᵥ (B *ᵥ Pi.single q 1))) j at h3
  rw [h3, Matrix.mulVec_mulVec, Pi.neg_apply, Matrix.neg_apply]
  congr 1
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

end ImplicitFunctionSensitivity

section MixedSensitivityChainRule

variable {ιm ιn : Type*}

/-- Jacobian of `δ(z, θ)` with respect to `θ` (`main.tex` line 165). -/
@[simp]
theorem jacZ_discrepancyEval_theta [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    jacZ (fun θ' ↦ discrepancyEval M_z z θ') θ = discrepancyMatrix ιm M_z z := by
  classical
  have hlin : (fun θ' ↦ discrepancyEval M_z z θ') = mulVecCLM (discrepancyMatrix ιm M_z z) := by
    ext θ' i; rw [mulVecCLM_apply, discrepancyEval_def]
  ext i q
  rw [jacZ_apply, hlin, (mulVecCLM (discrepancyMatrix ιm M_z z)).fderiv, mulVecCLM_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Jacobian of `δ(z, θ)` with respect to `z`. -/
theorem jacZ_discrepancyEval_z [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    jacZ (fun z' ↦ discrepancyEval M_z z' θ) z =
      Matrix.of fun i j ↦ ∑ r : ιn, M_z r j * θ (Sum.inr (i, r)) := by
  classical
  let K : Matrix ιm ιn ℝ := Matrix.of fun i j ↦ ∑ r : ιn, M_z r j * θ (Sum.inr (i, r))
  have haff : (fun z' ↦ discrepancyEval M_z z' θ) =
      fun z' ↦ (fun i ↦ θ (Sum.inl i)) + mulVecCLM K z' := by
    ext z' i
    rw [Pi.add_apply, mulVecCLM_apply, discrepancyEval_apply]
    congr 1
    simp only [Matrix.mulVec, dotProduct, K, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  ext i j
  rw [jacZ_apply, haff, fderiv_const_add, (mulVecCLM K).fderiv, mulVecCLM_apply]
  simp [K, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- At the nominal parameter `θ = 0`, `∇_z δ(z, 0) = 0` (`main.tex` line 163). -/
theorem jacZ_discrepancyEval_zero [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) :
    jacZ (fun z' ↦ discrepancyEval (ιm := ιm) M_z z' 0) z = 0 := by
  ext i j; rw [jacZ_discrepancyEval_z]; simp

/-- Mixed derivative contraction `∇_u J ∇_{z,θ} δ(z, θ) = (0, ∇_u J ⊗ M_z)`
(`main.tex` line 170). -/
theorem jacZ_discrepancy_mixed_eq_gradUCrossKron [Fintype ιm] [Fintype ιn]
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) {M_z : Matrix ιn ιn ℝ} (hMz : M_z.IsSymm)
    (u : ιm → ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    jacZ (fun θ' ↦ (jacZ (fun z' ↦ discrepancyEval M_z z' θ') z)ᵀ *ᵥ gradU J u z) θ =
      gradUCrossKron J M_z u z := by
  classical
  have hlin : (fun θ' ↦ (jacZ (fun z' ↦ discrepancyEval M_z z' θ') z)ᵀ *ᵥ gradU J u z) =
      mulVecCLM (gradUCrossKron J M_z u z) := by
    ext θ' j
    rw [mulVecCLM_apply, jacZ_discrepancyEval_z]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, gradUCrossKron_inl, gradUCrossKron_inr,
      zero_mul, Finset.sum_const_zero, zero_add, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by rw [hMz.apply r j]; ring
  ext j q
  rw [jacZ_apply, hlin, (mulVecCLM (gradUCrossKron J M_z u z)).fderiv, mulVecCLM_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- First-order Chain Rule for `gradZ J STilde M_z z θ`. -/
theorem gradZ_eq_chain [Fintype ιm] [Fintype ιn]
    {J : (ιm → ℝ) → (ιn → ℝ) → ℝ} {STilde : (ιn → ℝ) → (ιm → ℝ)}
    (M_z : Matrix ιn ιn ℝ) {z : ιn → ℝ} {θ : ParamIdx ιm ιn → ℝ}
    (hJ : DifferentiableAt ℝ (Function.uncurry J) (STilde z + discrepancyEval M_z z θ, z))
    (hS : DifferentiableAt ℝ STilde z) :
    gradZ J STilde M_z z θ =
      (jacZ STilde z + jacZ (fun z' ↦ discrepancyEval M_z z' θ) z)ᵀ *ᵥ
        gradU J (STilde z + discrepancyEval M_z z θ) z +
      gradJZ J (STilde z + discrepancyEval M_z z θ) z := by
  classical
  let u := STilde z + discrepancyEval M_z z θ
  have hδ : DifferentiableAt ℝ (fun z' ↦ discrepancyEval M_z z' θ) z :=
    ((contDiff_discrepancyEval (n := 1) M_z).contDiffAt.comp z
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  have harg : HasFDerivAt (fun z' : ιn → ℝ ↦ (STilde z' + discrepancyEval M_z z' θ, z'))
      ((fderiv ℝ STilde z + fderiv ℝ (fun z' ↦ discrepancyEval M_z z' θ) z).prod
        (ContinuousLinearMap.id ℝ (ιn → ℝ))) z :=
    (hS.hasFDerivAt.add hδ.hasFDerivAt).prodMk (hasFDerivAt_id z)
  have hcomp : HasFDerivAt
      ((Function.uncurry J) ∘ fun z' : ιn → ℝ ↦ (STilde z' + discrepancyEval M_z z' θ, z'))
      ((fderiv ℝ (Function.uncurry J) (u, z)).comp
        ((fderiv ℝ STilde z + fderiv ℝ (fun z' ↦ discrepancyEval M_z z' θ) z).prod
          (ContinuousLinearMap.id ℝ (ιn → ℝ)))) z :=
    HasFDerivAt.comp z (f := fun z' : ιn → ℝ ↦ (STilde z' + discrepancyEval M_z z' θ, z'))
      hJ.hasFDerivAt harg
  have hJu : fderiv ℝ ((Function.uncurry J) ∘ fun u' : ιm → ℝ ↦ (u', z)) u =
      (fderiv ℝ (Function.uncurry J) (u, z)).comp (.inl ℝ (ιm → ℝ) (ιn → ℝ)) :=
    (HasFDerivAt.comp u (f := fun u' : ιm → ℝ ↦ (u', z)) hJ.hasFDerivAt
      ((hasFDerivAt_id u).prodMk (hasFDerivAt_const z u))).fderiv
  have hJz : fderiv ℝ ((Function.uncurry J) ∘ fun z' : ιn → ℝ ↦ (u, z')) z =
      (fderiv ℝ (Function.uncurry J) (u, z)).comp (.inr ℝ (ιm → ℝ) (ιn → ℝ)) :=
    (HasFDerivAt.comp z (f := fun z' : ιn → ℝ ↦ (u, z')) hJ.hasFDerivAt
      ((hasFDerivAt_const u z).prodMk (hasFDerivAt_id z))).fderiv
  ext j
  rw [gradZ_apply]
  change fderiv ℝ ((Function.uncurry J) ∘
    fun z' : ιn → ℝ ↦ (STilde z' + discrepancyEval M_z z' θ, z')) z (Pi.single j 1) = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.id_apply]
  set du : ιm → ℝ := fderiv ℝ STilde z (Pi.single j 1) +
    fderiv ℝ (fun z' ↦ discrepancyEval M_z z' θ) z (Pi.single j 1)
  have hsplit : (du, (Pi.single j 1 : ιn → ℝ)) = (du, 0) + (0, Pi.single j 1) := by ext <;> simp
  rw [hsplit, map_add]
  have hinl_eq : fderiv ℝ (Function.uncurry J) (u, z) (du, 0) =
      fderiv ℝ (fun u' ↦ J u' z) u du :=
    (DFunLike.congr_fun hJu du).symm
  have hinr_eq : fderiv ℝ (Function.uncurry J) (u, z) (0, Pi.single j 1) = gradJZ J u z j := by
    rw [gradJZ_apply]
    exact (DFunLike.congr_fun hJz (Pi.single j 1)).symm
  rw [hinl_eq, hinr_eq, fderiv_u_eq_gradU_dotProduct]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply,
    jacZ_apply, du]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem differentiableAt_gradU_and_gradJZ [Fintype ιm] [Fintype ιn]
    {J : (ιm → ℝ) → (ιn → ℝ) → ℝ} {u : ιm → ℝ} {z : ιn → ℝ}
    (hJ : ContDiffAt ℝ 2 (Function.uncurry J) (u, z)) :
    DifferentiableAt ℝ (fun u' ↦ gradU J u' z) u ∧
      DifferentiableAt ℝ (fun u' ↦ gradJZ J u' z) u := by
  classical
  have hinl_slice : ContDiffAt ℝ 1 (fun u' : ιm → ℝ ↦ (u', z)) u :=
    contDiffAt_id.prodMk contDiffAt_const
  let Lu : (((ιm → ℝ) × (ιn → ℝ)) →L[ℝ] ℝ) →L[ℝ] (ιm → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.apply ℝ ℝ ((Pi.single i 1 : ιm → ℝ), (0 : ιn → ℝ))
  let Lz : (((ιm → ℝ) × (ιn → ℝ)) →L[ℝ] ℝ) →L[ℝ] (ιn → ℝ) :=
    ContinuousLinearMap.pi fun j ↦
      ContinuousLinearMap.apply ℝ ℝ ((0 : ιm → ℝ), (Pi.single j 1 : ιn → ℝ))
  obtain ⟨s, hs_mem, hs_diff⟩ := hJ.contDiffOn (by decide : (1 : ℕ∞ω) ≤ 2) (by simp)
  have hev_diff := (hs_diff.differentiableOn one_ne_zero).eventually_differentiableAt hs_mem
  have hpull : ∀ᶠ u' : ιm → ℝ in 𝓝 u, DifferentiableAt ℝ (Function.uncurry J) (u', z) :=
    hinl_slice.continuousAt.eventually hev_diff
  constructor
  · refine ((Lu.contDiff.contDiffAt.comp u (hJ.fderiv_right_succ.comp u hinl_slice)
        ).congr_of_eventuallyEq ?_).differentiableAt one_ne_zero
    filter_upwards [hpull] with u' hu'
    ext i
    rw [gradU_apply]
    have hslice := (HasFDerivAt.comp u' (f := fun w : ιm → ℝ ↦ (w, z)) hu'.hasFDerivAt
      ((hasFDerivAt_id u').prodMk (hasFDerivAt_const z u'))).fderiv
    exact DFunLike.congr_fun hslice (Pi.single i 1)
  · refine ((Lz.contDiff.contDiffAt.comp u (hJ.fderiv_right_succ.comp u hinl_slice)
        ).congr_of_eventuallyEq ?_).differentiableAt one_ne_zero
    filter_upwards [hpull] with u' hu'
    ext j
    rw [gradJZ_apply]
    have hslice := (HasFDerivAt.comp z (f := fun z' : ιn → ℝ ↦ (u', z')) hu'.hasFDerivAt
      ((hasFDerivAt_const u' z).prodMk (hasFDerivAt_id z))).fderiv
    exact DFunLike.congr_fun hslice (Pi.single j 1)

/-- **Chain and Product Rule for `∇_{z,θ} Ĵ(z, θ)`** (`main.tex` Eq. `\eqref{eqn:B_abstract}`,
line 159): full four-term expansion at arbitrary `(z, θ)` for symmetric mass matrix `M_z`. -/
theorem mixed_second_deriv_perturbedObjective_eq [Fintype ιm] [Fintype ιn]
    {J : (ιm → ℝ) → (ιn → ℝ) → ℝ} {STilde : (ιn → ℝ) → (ιm → ℝ)}
    {M_z : Matrix ιn ιn ℝ} {z : ιn → ℝ} {θ : ParamIdx ιm ιn → ℝ}
    (hJ : ContDiffAt ℝ 2 (Function.uncurry J) (STilde z + discrepancyEval M_z z θ, z))
    (hS : DifferentiableAt ℝ STilde z) (hMz : M_z.IsSymm) :
    let u := STilde z + discrepancyEval M_z z θ
    hessZTheta J STilde M_z z θ =
      (jacZ STilde z)ᵀ * hessUU J u z * discrepancyMatrix ιm M_z z +
      (jacZ (fun z' ↦ discrepancyEval M_z z' θ) z)ᵀ * hessUU J u z *
        discrepancyMatrix ιm M_z z +
      gradUCrossKron J M_z u z +
      crossZU J u z * discrepancyMatrix ιm M_z z := by
  classical
  intro u
  obtain ⟨hgradU_diff, hgradJZ_diff⟩ := differentiableAt_gradU_and_gradJZ hJ
  let uOf : (ParamIdx ιm ιn → ℝ) → (ιm → ℝ) :=
    fun θ' ↦ STilde z + mulVecCLM (discrepancyMatrix ιm M_z z) θ'
  have huOf_eq : ∀ θ', uOf θ' = STilde z + discrepancyEval M_z z θ' := fun θ' ↦ by
    simp [uOf, mulVecCLM_apply, discrepancyEval_def]
  have huOf_theta : uOf θ = u := huOf_eq θ
  have huOf_fderiv : HasFDerivAt uOf (mulVecCLM (discrepancyMatrix ιm M_z z)) θ := by
    simpa [uOf] using (mulVecCLM (discrepancyMatrix ιm M_z z)).hasFDerivAt.const_add (STilde z)
  obtain ⟨s, hs_mem, hs_diff⟩ := hJ.contDiffOn (by decide : (1 : ℕ∞ω) ≤ 2) (by simp)
  have hev_J : ∀ᶠ p in 𝓝 (uOf θ, z), DifferentiableAt ℝ (Function.uncurry J) p := by
    rw [huOf_theta]
    exact (hs_diff.differentiableOn one_ne_zero).eventually_differentiableAt hs_mem
  have hev_chain : (fun θ' ↦ gradZ J STilde M_z z θ') =ᶠ[𝓝 θ]
      fun θ' ↦
        mulVecCLM (jacZ STilde z)ᵀ (gradU J (uOf θ') z) +
        ((jacZ (fun z' ↦ discrepancyEval M_z z' θ') z)ᵀ *ᵥ gradU J (uOf θ') z) +
        gradJZ J (uOf θ') z := by
    filter_upwards [(huOf_fderiv.continuousAt.prodMk continuousAt_const).eventually hev_J]
      with θ' hθ'
    rw [huOf_eq θ'] at hθ' ⊢
    rw [gradZ_eq_chain M_z hθ' hS, mulVecCLM_apply, Matrix.transpose_add, Matrix.add_mulVec]
  let gU : (ParamIdx ιm ιn → ℝ) → (ιm → ℝ) := fun θ' ↦ gradU J (uOf θ') z
  let gU' : (ParamIdx ιm ιn → ℝ) →L[ℝ] (ιm → ℝ) :=
    (fderiv ℝ (fun u' ↦ gradU J u' z) u).comp (mulVecCLM (discrepancyMatrix ιm M_z z))
  have hgU_at : HasFDerivAt (fun u' ↦ gradU J u' z) (fderiv ℝ (fun u' ↦ gradU J u' z) u) (uOf θ) :=
    huOf_theta.symm ▸ hgradU_diff.hasFDerivAt
  have hgU : HasFDerivAt gU gU' θ := hgU_at.comp θ huOf_fderiv
  have hT1 : HasFDerivAt (fun θ' ↦ mulVecCLM (jacZ STilde z)ᵀ (gU θ'))
      ((mulVecCLM (jacZ STilde z)ᵀ).comp gU') θ :=
    (mulVecCLM (jacZ STilde z)ᵀ).hasFDerivAt.comp θ hgU
  let dJac : (ParamIdx ιm ιn → ℝ) → (ιn → ℝ) :=
    fun θ' ↦ (jacZ (fun z' ↦ discrepancyEval M_z z' θ') z)ᵀ *ᵥ gU θ'
  have hdJac : HasFDerivAt dJac
      ((mulVecCLM (jacZ (fun z' ↦ discrepancyEval M_z z' θ) z)ᵀ).comp gU' +
        mulVecCLM (gradUCrossKron J M_z u z)) θ := by
    rw [hasFDerivAt_pi']
    intro j
    have hcoord : (fun θ' ↦ dJac θ' j) =
        fun θ' ↦ ∑ i ∈ (Finset.univ : Finset ιm),
          (∑ r ∈ (Finset.univ : Finset ιn), M_z r j * θ' (Sum.inr (i, r))) * gU θ' i := by
      ext θ'; simp [dJac, jacZ_discrepancyEval_z, Matrix.mulVec, dotProduct]
    rw [hcoord]
    have hsum : HasFDerivAt
        (fun θ' : ParamIdx ιm ιn → ℝ ↦ ∑ i ∈ (Finset.univ : Finset ιm),
          (∑ r ∈ (Finset.univ : Finset ιn), M_z r j * θ' (Sum.inr (i, r))) * gU θ' i)
        (∑ i ∈ (Finset.univ : Finset ιm),
          ((∑ r ∈ (Finset.univ : Finset ιn), M_z r j * θ (Sum.inr (i, r))) •
              ((ContinuousLinearMap.proj i).comp gU') +
            gU θ i • ∑ r ∈ (Finset.univ : Finset ιn),
              M_z r j • ContinuousLinearMap.proj (Sum.inr (i, r)))) θ := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hlin_i : HasFDerivAt
          (fun θ' : ParamIdx ιm ιn → ℝ ↦
            ∑ r ∈ (Finset.univ : Finset ιn), M_z r j * θ' (Sum.inr (i, r)))
          (∑ r ∈ (Finset.univ : Finset ιn),
            M_z r j • ContinuousLinearMap.proj (R := ℝ) (ι := ParamIdx ιm ιn) (φ := fun _ ↦ ℝ)
              (Sum.inr (i, r))) θ := by
        refine HasFDerivAt.fun_sum fun r _ ↦ ?_
        exact (hasFDerivAt_apply (Sum.inr (i, r)) θ).const_mul (M_z r j)
      have hgU_i : HasFDerivAt (fun θ' ↦ gU θ' i)
          ((ContinuousLinearMap.proj (R := ℝ) (ι := ιm) (φ := fun _ ↦ ℝ) i).comp gU') θ :=
        ((ContinuousLinearMap.proj (R := ℝ) (ι := ιm) (φ := fun _ ↦ ℝ) i).hasFDerivAt
          (x := gU θ)).comp θ hgU
      exact hlin_i.mul hgU_i
    refine hsum.congr_fderiv ?_
    ext dθ
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib]
    rw [mulVecCLM_apply, mulVecCLM_apply]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      jacZ_discrepancyEval_z, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      gradUCrossKron_inl, gradUCrossKron_inr, zero_mul, Finset.sum_const_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgU_pt : gU θ i = gradU J u z i := by simp [gU, huOf_theta]
    rw [hgU_pt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hMz.apply r j]; ring
  have hgJZ_at : HasFDerivAt (fun u' ↦ gradJZ J u' z)
      (fderiv ℝ (fun u' ↦ gradJZ J u' z) u) (uOf θ) :=
    huOf_theta.symm ▸ hgradJZ_diff.hasFDerivAt
  have hT4 : HasFDerivAt (fun θ' ↦ gradJZ J (uOf θ') z)
      ((fderiv ℝ (fun u' ↦ gradJZ J u' z) u).comp (mulVecCLM (discrepancyMatrix ιm M_z z))) θ :=
    hgJZ_at.comp θ huOf_fderiv
  have htotal : fderiv ℝ (fun θ' ↦ gradZ J STilde M_z z θ') θ =
      (mulVecCLM (jacZ STilde z)ᵀ).comp gU' +
      ((mulVecCLM (jacZ (fun z' ↦ discrepancyEval M_z z' θ) z)ᵀ).comp gU' +
        mulVecCLM (gradUCrossKron J M_z u z)) +
      (fderiv ℝ (fun u' ↦ gradJZ J u' z) u).comp (mulVecCLM (discrepancyMatrix ιm M_z z)) := by
    rw [hev_chain.fderiv_eq]
    exact ((hT1.add hdJac).add hT4).fderiv
  ext j q
  rw [hessZTheta_apply, htotal]
  simp only [add_apply, ContinuousLinearMap.comp_apply, Pi.add_apply, gU', mulVecCLM_apply,
    fderiv_gradU_eq_hessUU_mulVec, fderiv_gradJZ_eq_crossZU_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, Matrix.add_apply]
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- **Chain and Product Rule for `B`** (`main.tex` Eq. `\eqref{eqn:B_abstract}` at `(z̃, 0)`). -/
theorem mixedSensitivityMatrix_eq_abstract [Fintype ιm] [Fintype ιn]
    {J : (ιm → ℝ) → (ιn → ℝ) → ℝ} {STilde : (ιn → ℝ) → (ιm → ℝ)}
    {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ}
    (hJ : ContDiffAt ℝ 2 (Function.uncurry J) (STilde zTilde, zTilde))
    (hS : DifferentiableAt ℝ STilde zTilde) (hMz : M_z.IsSymm) :
    let uTilde := STilde zTilde
    mixedSensitivityMatrix J STilde M_z zTilde =
      (jacZ STilde zTilde)ᵀ * hessUU J uTilde zTilde * discrepancyMatrix ιm M_z zTilde +
      gradUCrossKron J M_z uTilde zTilde +
      crossZU J uTilde zTilde * discrepancyMatrix ιm M_z zTilde := by
  intro uTilde
  have hJ0 : ContDiffAt ℝ 2 (Function.uncurry J)
      (STilde zTilde + discrepancyEval M_z zTilde 0, zTilde) := by simpa using hJ
  have h := mixed_second_deriv_perturbedObjective_eq (θ := 0) hJ0 hS hMz
  dsimp only at h
  rw [mixedSensitivityMatrix_def, h]
  simp [uTilde]

/-- Footnote 1 (`main.tex` line 163): for separable `J(u, z) = Jmis(u) + Jreg(z)`, `crossZU = 0`. -/
@[simp]
theorem crossZU_eq_zero_of_separable [Finite ιn]
    (Jmis : (ιm → ℝ) → ℝ) (Jreg : (ιn → ℝ) → ℝ) (u : ιm → ℝ) (z : ιn → ℝ) :
    crossZU (fun u' z' ↦ Jmis u' + Jreg z') u z = 0 := by
  classical
  have := Fintype.ofFinite ιn
  have hconst : (fun u' : ιm → ℝ ↦ gradJZ (fun u'' z' ↦ Jmis u'' + Jreg z') u' z) =
      fun _ j ↦ fderiv ℝ Jreg z (Pi.single j 1) := by
    ext u' j; rw [gradJZ_apply, fderiv_const_add]
  ext j k; rw [crossZU_apply, hconst]; simp

/-- **Kronecker Form of `B`** (`main.tex` Eq. `\eqref{eqn:B}`, line 177) when `crossZU = 0`. -/
theorem mixedSensitivityMatrix_eq_of_zero_cross [Fintype ιm] [Fintype ιn]
    {J : (ιm → ℝ) → (ιn → ℝ) → ℝ} {STilde : (ιn → ℝ) → (ιm → ℝ)}
    {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ}
    (hJ : ContDiffAt ℝ 2 (Function.uncurry J) (STilde zTilde, zTilde))
    (hS : DifferentiableAt ℝ STilde zTilde) (hMz : M_z.IsSymm)
    (hcross : crossZU J (STilde zTilde) zTilde = 0) :
    let uTilde := STilde zTilde
    mixedSensitivityMatrix J STilde M_z zTilde =
      (jacZ STilde zTilde)ᵀ * hessUU J uTilde zTilde * discrepancyMatrix ιm M_z zTilde +
      gradUCrossKron J M_z uTilde zTilde := by
  intro uTilde
  rw [mixedSensitivityMatrix_eq_abstract hJ hS hMz]
  simp [uTilde, hcross]

/-- Specialization of Eq. `\eqref{eqn:B}` to separable objectives `J(u, z) = Jmis(u) + Jreg(z)`. -/
theorem mixedSensitivityMatrix_eq_of_separable [Fintype ιm] [Fintype ιn]
    {Jmis : (ιm → ℝ) → ℝ} {Jreg : (ιn → ℝ) → ℝ} {STilde : (ιn → ℝ) → (ιm → ℝ)}
    {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ}
    (hJ : ContDiffAt ℝ 2 (Function.uncurry fun u z ↦ Jmis u + Jreg z) (STilde zTilde, zTilde))
    (hS : DifferentiableAt ℝ STilde zTilde) (hMz : M_z.IsSymm) :
    let J := fun u z ↦ Jmis u + Jreg z
    let uTilde := STilde zTilde
    mixedSensitivityMatrix J STilde M_z zTilde =
      (jacZ STilde zTilde)ᵀ * hessUU J uTilde zTilde * discrepancyMatrix ιm M_z zTilde +
      gradUCrossKron J M_z uTilde zTilde :=
  mixedSensitivityMatrix_eq_of_zero_cross hJ hS hMz
    (crossZU_eq_zero_of_separable Jmis Jreg (STilde zTilde) zTilde)

end MixedSensitivityChainRule

end Papers.arxiv_2210_09044
