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

public import Papers.arxiv_2210_09044.EllipticPrior
public import Papers.arxiv_2210_09044.KroneckerGSVD
public import Papers.arxiv_2210_09044.PostOptimalitySensitivity
public import Papers.arxiv_2210_09044.PriorSampling

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-!
# Counterexample to Unqualified `N = 1` Claim and Intended-Domain Witness

This module provides two concrete finite-dimensional PDE-constrained control examples on genuine
Hilbert carriers `EuclideanSpace ℝ (Fin d)` for `arXiv:2210.09044v3`:

1. **Disproof of the unqualified `N = 1` invariance claim** (`main.tex` Section 6.2, line 581):
   when `N = 1` (`ιN = Fin 1`) and the single high-fidelity sample controller `z₁` differs from
   the low-fidelity minimizer `z̃` (`z₁ ≠ z̃`), the posterior mean discrepancy
   `δ(z, θ̄)` varies non-trivially with `z`, and both `B θ̄` and the updated optimal controller
   `z̃ - H⁻¹ B θ̄` depend strictly on the controller length scale parameter `ζ` (`ζ = 1` vs
   `ζ = 2`). Constructed on `m = 2`, `n = 2`, `N = 1` with non-scalar bi-elliptic precision
   `L = D M⁻¹ D = diag(4, 9)`.
2. **Intended-domain multi-sample witness (`N = 2 < n = 3`, `m = 2`)**: simultaneous joint
   non-vacuity of all standing assumptions, boundary-rescaled bi-elliptic state prior (`γ = 2`,
   non-identity diagonal `E`, coupled discrete elliptic `D`, non-diagonal `M`), non-diagonal
   controller mass matrix `M_z`, non-trivial low- and high-fidelity solvers `S̃ ≠ S`, exact
   minimizer `z̃ ≠ 0`, `K = 11`, `α = 1 / 100`, `ζ = 2`, and direct instantiations of
   `obsMatrix_mulVec_surjective`, `priorPrecision_posDef`,
   `gibbsPosterior_prior_eq_multivariateGaussian`, `posteriorCovariance_eq_priorInv_sub_gsvd`,
   `alg1RaySample_law_eq_prior_law`, and `rescaledEllipticPrecision_inv_spectral`.

## Main declarations

* `Papers.arxiv_2210_09044.eq_posteriorMean_of_mulVec`: uniqueness characterization of the
  posterior mean from the normal equation `(M_θ + α⁻¹ Aᵀ A) θ̄ = α⁻¹ Aᵀ b`.
* `Papers.arxiv_2210_09044.counterexample_n_eq_one_zeta_dependence`: concrete `m = 2, n = 2,
  N = 1` counterexample showing `z₁ ≠ z̃` yields `z`-varying discrepancy and `ζ`-dependent
  `B θ̄` and `z̃ - H⁻¹ B θ̄` under all standing assumptions.
* `Papers.arxiv_2210_09044.exists_intended_domain_hdsa_instance`: joint non-vacuity witness
  with `N = 2 < n = 3`, `m = 2`, `K = 11`, `α = 1 / 100`, `ζ = 2`, `γ = 2`, instantiating all
  six main structural theorems.

## Source correspondence

* `main.tex` (`arXiv:2210.09044v3`): Section 4 (`N << n`, line
  193), Section 6.1 (`K = 11`, `α = 0.01`, `ζ = 2`, `N = 2`, lines 516–529), and Section 6.2
  (boundary-rescaled elliptic prior and `N = 1` claim, lines 580–586).

## Formalization Notes

At `main.tex:581`, the statement that `ζ` is immaterial and the
posterior mean discrepancy is independent of `z` when `N = 1` holds at `z₁ = z̃`, but does not
hold in general when `N = 1` and `z₁ ≠ z̃`; `counterexample_n_eq_one_zeta_dependence` provides
a concrete `m = 2, n = 2, N = 1` witness under all standing hypotheses.
-/

public section

namespace Papers.arxiv_2210_09044

open Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section NormalEquationHelper

/-- Uniqueness characterization of `posteriorMean`: any vector `θ` solving the normal equation
`posteriorPrecision M_θ A α *ᵥ θ = α⁻¹ • (Aᵀ *ᵥ b)` equals `posteriorMean M_θ A b α` when
`M_θ` is positive definite and `0 < α`. -/
theorem eq_posteriorMean_of_mulVec {ιm ιn ιN : Type*}
    [Fintype ιm] [Fintype ιn] [Fintype ιN] [DecidableEq ιm] [DecidableEq ιn]
    {M_θ : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ} (hMθ : M_θ.PosDef)
    {α : ℝ} (hα : 0 < α)
    (A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ) (b : ιN × ιm → ℝ)
    (θ : ParamIdx ιm ιn → ℝ)
    (hsol : posteriorPrecision M_θ A α *ᵥ θ = α⁻¹ • (Aᵀ *ᵥ b)) :
    θ = posteriorMean M_θ A b α := by
  have hnorm : posteriorPrecision M_θ A α *ᵥ posteriorMean M_θ A b α = α⁻¹ • (Aᵀ *ᵥ b) :=
    posteriorPrecision_mulVec_posteriorMean hMθ hα A b
  exact (posteriorPrecision_posDef hMθ hα A).mulVec_injective (hsol.trans hnorm.symm)

end NormalEquationHelper

section CounterexampleNOne

/-- Orthonormal basis `{ψ₀, ψ₁}` of `EuclideanSpace ℝ (Fin 2)` for the `N = 1` example. -/
noncomputable def counterexampleBasis : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ EuclideanSpace.single i 1

theorem counterexampleBasis_def :
    counterexampleBasis = fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ) := by rfl

@[simp]
theorem counterexampleBasis_apply (i : Fin 2) :
    counterexampleBasis i = EuclideanSpace.single i (1 : ℝ) := by rfl

/-- Non-scalar symmetric invertible state operator `D = diag(2, 3)` on `Fin 2`. -/
def counterexampleStateD : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 3)

theorem counterexampleStateD_def :
    counterexampleStateD = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 3) := by
  rfl

/-- Target state profile `(2, 0)` on `Fin 2`. -/
def counterexampleTarget : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0

theorem counterexampleTarget_def :
    counterexampleTarget = fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 0 := by rfl

/-- Separable tracking-plus-regularization objective `J(u, z)` on `Fin 2`. -/
noncomputable def counterexampleObj (u z : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((u - counterexampleTarget) ⬝ᵥ (u - counterexampleTarget)) +
    (1 / 2 : ℝ) * (z ⬝ᵥ (Matrix.gram ℝ counterexampleBasis *ᵥ z))

theorem counterexampleObj_def (u z : Fin 2 → ℝ) :
    counterexampleObj u z =
      (1 / 2 : ℝ) * ((u - counterexampleTarget) ⬝ᵥ (u - counterexampleTarget)) +
        (1 / 2 : ℝ) * (z ⬝ᵥ (Matrix.gram ℝ counterexampleBasis *ᵥ z)) := by rfl

/-- Low-fidelity control-to-state map `S̃(z) = z` on `Fin 2`. -/
def counterexampleLowFid (z : Fin 2 → ℝ) : Fin 2 → ℝ := z

theorem counterexampleLowFid_def (z : Fin 2 → ℝ) : counterexampleLowFid z = z := by rfl

/-- High-fidelity control-to-state map `S(z) = 2 z - (1, 0)` on `Fin 2`. -/
def counterexampleHighFid (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  2 • z - (fun i ↦ if i = 0 then 1 else 0)

theorem counterexampleHighFid_def (z : Fin 2 → ℝ) :
    counterexampleHighFid z = 2 • z - (fun i ↦ if i = 0 then 1 else 0) := by rfl

/-- Exact low-fidelity optimal controller `z̃ = (1, 0)` for `counterexampleObj`. -/
def counterexampleZTilde : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0

theorem counterexampleZTilde_def :
    counterexampleZTilde = fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0 := by rfl

/-- Single (`N = 1`) high-fidelity sample controller `z₁ = (2, 0) ≠ z̃`. -/
def counterexampleZData : Fin 1 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 2 else 0

theorem counterexampleZData_def :
    counterexampleZData = fun (_ : Fin 1) (i : Fin 2) ↦ if i = 0 then (2 : ℝ) else 0 := by rfl

private theorem counterexampleBasis_linearIndependent :
    LinearIndependent ℝ counterexampleBasis := by
  simpa only [counterexampleBasis_def] using
    (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℝ)).linearIndependent

private theorem gram_counterexampleBasis_eq :
    Matrix.gram ℝ counterexampleBasis = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [Matrix.gram_apply, counterexampleBasis_apply, counterexampleBasis_apply,
    EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
  fin_cases i <;> fin_cases j <;> simp

private theorem counterexampleL_posDef :
    (ellipticPrecision counterexampleStateD (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  have hsymm : counterexampleStateD.IsSymm := by
    rw [counterexampleStateD_def]; exact Matrix.isSymm_diagonal _
  have hunit : IsUnit counterexampleStateD := by
    let invD : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else (1 / 3 : ℝ))
    refine ⟨⟨counterexampleStateD, invD, ?_, ?_⟩, rfl⟩
    · ext i j; rw [counterexampleStateD_def]
      fin_cases i <;> fin_cases j <;> simp [invD, Matrix.mul_apply]
    · ext i j; rw [counterexampleStateD_def]
      fin_cases i <;> fin_cases j <;> simp [invD, Matrix.mul_apply]
  exact ellipticPrecision_posDef hsymm hunit Matrix.PosDef.one

private theorem counterexampleL_eq :
    ellipticPrecision counterexampleStateD (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (4 : ℝ) else 9) := by
  rw [ellipticPrecision_def, counterexampleStateD_def, inv_one, Matrix.mul_one,
    Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp; all_goals norm_num

private theorem counterexampleObj_eq_coord (u z : Fin 2 → ℝ) :
    counterexampleObj u z =
      (1 / 2 : ℝ) * ((u 0 - 2) ^ 2 + (u 1) ^ 2) +
        (1 / 2 : ℝ) * ((z 0) ^ 2 + (z 1) ^ 2) := by
  rw [counterexampleObj_def, gram_counterexampleBasis_eq, Matrix.one_mulVec,
    counterexampleTarget_def]
  simp [dotProduct, Fin.sum_univ_two]; ring

private theorem counterexampleObj_contDiffAt :
    ContDiffAt ℝ 2 (Function.uncurry counterexampleObj)
      (counterexampleLowFid counterexampleZTilde, counterexampleZTilde) := by
  have hfn : Function.uncurry counterexampleObj =
      fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        (1 / 2 : ℝ) * ((p.1 0 - 2) ^ 2 + (p.1 1) ^ 2) +
          (1 / 2 : ℝ) * ((p.2 0) ^ 2 + (p.2 1) ^ 2) := by
    ext ⟨u, z⟩; exact counterexampleObj_eq_coord u z
  rw [hfn]; fun_prop

private theorem gradZ_counterexample_zero_eq (z : Fin 2 → ℝ) :
    gradZ counterexampleObj counterexampleLowFid (Matrix.gram ℝ counterexampleBasis) z 0 =
      fun j ↦ if j = 0 then 2 * (z 0 - 1) else 2 * z 1 := by
  have hfn : (fun z' : Fin 2 → ℝ ↦
      perturbedObjective counterexampleObj counterexampleLowFid
        (Matrix.gram ℝ counterexampleBasis) z' 0) =
      fun z' : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * ((z' 0 - 2) ^ 2 + (z' 1) ^ 2) +
        (1 / 2 : ℝ) * ((z' 0) ^ 2 + (z' 1) ^ 2) := by
    ext z'; rw [perturbedObjective_zero, counterexampleLowFid_def, counterexampleObj_eq_coord]
  have h0 : HasFDerivAt (fun z' : Fin 2 → ℝ ↦ z' 0)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) z :=
    hasFDerivAt_apply 0 z
  have h1 : HasFDerivAt (fun z' : Fin 2 → ℝ ↦ z' 1)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1) z :=
    hasFDerivAt_apply 1 z
  have hsum := (((((h0.sub_const 2).pow 2).add (h1.pow 2)).const_mul (1 / 2 : ℝ)).add
    (((h0.pow 2).add (h1.pow 2)).const_mul (1 / 2 : ℝ)))
  have hfd : HasFDerivAt (fun z' : Fin 2 → ℝ ↦
      perturbedObjective counterexampleObj counterexampleLowFid
        (Matrix.gram ℝ counterexampleBasis) z' 0)
      ((2 * (z 0 - 1)) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0 +
        (2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1) z := by
    rw [hfn]
    refine hsum.congr_fderiv ?_
    ext dz; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  ext j; rw [gradZ_apply, hfd.fderiv]; fin_cases j <;> simp

private theorem hessZZ_counterexample_zero_eq :
    hessZZ counterexampleObj counterexampleLowFid (Matrix.gram ℝ counterexampleBasis)
      counterexampleZTilde 0 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hpi : HasFDerivAt
      (fun z' : Fin 2 → ℝ ↦
        gradZ counterexampleObj counterexampleLowFid (Matrix.gram ℝ counterexampleBasis) z' 0)
      (ContinuousLinearMap.pi fun j : Fin 2 ↦
        if j = 0 then
          (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0
        else
          (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1)
      counterexampleZTilde := by
    simp_rw [gradZ_counterexample_zero_eq]; rw [hasFDerivAt_pi']; intro j; fin_cases j
    · simpa using ((hasFDerivAt_apply (0 : Fin 2) counterexampleZTilde).sub_const 1).const_mul
        (2 : ℝ)
    · simpa using (hasFDerivAt_apply (1 : Fin 2) counterexampleZTilde).const_mul (2 : ℝ)
  ext j k; rw [hessZZ_apply, hpi.fderiv]; fin_cases j <;> fin_cases k <;> simp

private theorem hasFDerivAt_counterexampleObj_u (u z : Fin 2 → ℝ) :
    HasFDerivAt (fun w : Fin 2 → ℝ ↦ counterexampleObj w z)
      ((u 0 - 2) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0 +
        u 1 • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1) u := by
  have heq : (fun w : Fin 2 → ℝ ↦ counterexampleObj w z) =
      fun w : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * ((w 0 - 2) ^ 2 + (w 1) ^ 2) +
        (1 / 2 : ℝ) * ((z 0) ^ 2 + (z 1) ^ 2) := by
    ext w; exact counterexampleObj_eq_coord w z
  rw [heq]
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) u).sub_const 2
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) u
  have hsum := (((h0.pow 2).add (h1.pow 2)).const_mul (1 / 2 : ℝ)).add_const
    ((1 / 2 : ℝ) * ((z 0) ^ 2 + (z 1) ^ 2))
  refine hsum.congr_fderiv ?_
  ext dw; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring

private theorem gradU_counterexample_eq :
    gradU counterexampleObj (counterexampleLowFid counterexampleZTilde) counterexampleZTilde =
      fun i ↦ if i = 0 then (-1 : ℝ) else 0 := by
  ext i
  rw [gradU_apply,
    (hasFDerivAt_counterexampleObj_u (counterexampleLowFid counterexampleZTilde)
      counterexampleZTilde).fderiv]
  fin_cases i <;> simp [counterexampleLowFid_def, counterexampleZTilde_def]; norm_num

private theorem hessUU_counterexample_eq :
    hessUU counterexampleObj (counterexampleLowFid counterexampleZTilde) counterexampleZTilde =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let u0 := counterexampleLowFid counterexampleZTilde
  let z0 := counterexampleZTilde
  have hgrad : ∀ u' : Fin 2 → ℝ,
      gradU counterexampleObj u' z0 = fun i ↦ if i = 0 then u' 0 - 2 else u' 1 := fun u' ↦ by
    ext i; rw [gradU_apply, (hasFDerivAt_counterexampleObj_u u' z0).fderiv]
    fin_cases i <;> simp
  have hpi : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ gradU counterexampleObj u' z0)
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) u0 := by
    simp_rw [hgrad]; rw [hasFDerivAt_pi']; intro i; fin_cases i
    · simpa using (hasFDerivAt_apply (0 : Fin 2) u0).sub_const (2 : ℝ)
    · simpa using hasFDerivAt_apply (1 : Fin 2) u0
  ext i k; rw [hessUU_apply, hpi.fderiv]; fin_cases i <;> fin_cases k <;> simp

private theorem jacZ_counterexampleLowFid_eq :
    jacZ counterexampleLowFid counterexampleZTilde = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; rw [jacZ_apply]
  have hfd : HasFDerivAt counterexampleLowFid (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
      counterexampleZTilde := by
    simpa [counterexampleLowFid_def] using hasFDerivAt_id (𝕜 := ℝ) counterexampleZTilde
  rw [hfd.fderiv]; fin_cases i <;> fin_cases j <;> simp

private theorem crossZU_counterexample_eq :
    crossZU counterexampleObj (counterexampleLowFid counterexampleZTilde) counterexampleZTilde =
      0 := by
  change crossZU (fun u z ↦
    ((1 / 2 : ℝ) * ((u - counterexampleTarget) ⬝ᵥ (u - counterexampleTarget))) +
      ((1 / 2 : ℝ) * (z ⬝ᵥ (Matrix.gram ℝ counterexampleBasis *ᵥ z)))) _ _ = 0
  exact crossZU_eq_zero_of_separable _ _ _ _

private def nOneAnsatz (c₀ c₁ : ℝ) : ParamIdx (Fin 2) (Fin 2) → ℝ :=
  Sum.elim (fun i ↦ if i = 0 then c₀ else 0) (fun ij ↦ if ij = (0, 0) then c₁ else 0)

private theorem counterexampleZData_linearIndependent :
    LinearIndependent ℝ counterexampleZData := by
  rw [Fintype.linearIndependent_iff]; intro c hc l; fin_cases l
  have h0 := congrFun hc 0; simpa [counterexampleZData_def] using h0

private theorem nOne_obs_rhs_eq (p : ParamIdx (Fin 2) (Fin 2)) :
    ((1 : ℝ)⁻¹ •
      ((obsMatrix (Fin 2) (Matrix.gram ℝ counterexampleBasis) counterexampleZData)ᵀ *ᵥ
        stackedObs (discrepancyData counterexampleHighFid counterexampleLowFid
          counterexampleZData))) p =
      match p with
      | Sum.inl 0 => (1 : ℝ)
      | Sum.inr (0, 0) => (2 : ℝ)
      | _ => 0 := by
  rw [inv_one, one_smul, gram_counterexampleBasis_eq]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_one, Fin.sum_univ_two, stackedObs_discrepancyData_apply]
  have hy00 : counterexampleHighFid (counterexampleZData 0) 0 -
      counterexampleLowFid (counterexampleZData 0) 0 = 1 := by
    simp [counterexampleHighFid_def, counterexampleLowFid_def, counterexampleZData_def]; norm_num
  have hy01 : counterexampleHighFid (counterexampleZData 0) 1 -
      counterexampleLowFid (counterexampleZData 0) 1 = 0 := by
    simp [counterexampleHighFid_def, counterexampleLowFid_def, counterexampleZData_def]
  rcases p with i | ⟨i, r⟩
  · fin_cases i
    · simp [obsMatrix_inl, hy00]
    · simp [obsMatrix_inl, hy01]
  · fin_cases i <;> fin_cases r <;>
      simp only [obsMatrix_inr, hy00, hy01] <;> simp [counterexampleZData_def]

private theorem nOne_posteriorMean_eq {ζ c₀ c₁ : ℝ} (hζ : ζ ≠ 0)
    (h1 : 5 * c₀ + 6 * c₁ = 1) (h2 : 6 * c₀ + 4 * (ζ ^ 2 + 2) * c₁ = 2) :
    posteriorMean
        (priorPrecision (ellipticPrecision counterexampleStateD (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (Matrix.gram ℝ counterexampleBasis) counterexampleZTilde ζ)
        (obsMatrix (Fin 2) (Matrix.gram ℝ counterexampleBasis) counterexampleZData)
        (stackedObs (discrepancyData counterexampleHighFid counterexampleLowFid
          counterexampleZData))
        1 = nOneAnsatz c₀ c₁ := by
  symm
  have hMz := Matrix.posDef_gram_of_linearIndependent counterexampleBasis_linearIndependent
  have hMθ := priorPrecision_posDef counterexampleL_posDef hMz counterexampleZTilde hζ
  refine eq_posteriorMean_of_mulVec hMθ zero_lt_one _ _ (nOneAnsatz c₀ c₁) ?_
  ext p
  rw [nOne_obs_rhs_eq, posteriorPrecision_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    inv_one, one_mul, counterexampleL_eq, gram_counterexampleBasis_eq]
  have hA : obsMatrix (Fin 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) counterexampleZData *ᵥ
      nOneAnsatz c₀ c₁ = fun li ↦ if li = (0, 0) then c₀ + 2 * c₁ else 0 := by
    ext ⟨l, i⟩; fin_cases l; fin_cases i
    · rw [obsMatrix_mulVec_apply, discrepancyEval_apply]
      simp [nOneAnsatz, counterexampleZData_def]
    · rw [obsMatrix_mulVec_apply, discrepancyEval_apply]
      simp [nOneAnsatz, counterexampleZData_def]
  rw [hA]
  rcases p with i | ⟨i, r⟩
  · fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, nOneAnsatz,
      counterexampleZTilde_def, counterexampleZData_def, Matrix.diagonal_apply, Matrix.one_apply]
    linarith
  · fin_cases i <;> fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      nOneAnsatz, counterexampleZTilde_def, counterexampleZData_def, Matrix.diagonal_apply,
      Matrix.one_apply]
    linarith

private theorem mixedSensitivityMatrix_counterexample_mulVec (θ : ParamIdx (Fin 2) (Fin 2) → ℝ) :
    mixedSensitivityMatrix counterexampleObj counterexampleLowFid
        (Matrix.gram ℝ counterexampleBasis) counterexampleZTilde *ᵥ θ =
      discrepancyEval (Matrix.gram ℝ counterexampleBasis) counterexampleZTilde θ +
        gradUCrossKron counterexampleObj (Matrix.gram ℝ counterexampleBasis)
          (counterexampleLowFid counterexampleZTilde) counterexampleZTilde *ᵥ θ := by
  have hS : DifferentiableAt ℝ counterexampleLowFid counterexampleZTilde := by
    change DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z) counterexampleZTilde
    exact differentiableAt_id
  have hB := mixedSensitivityMatrix_eq_of_zero_cross counterexampleObj_contDiffAt hS
    (Matrix.isHermitian_gram (𝕜 := ℝ) counterexampleBasis).isSymm crossZU_counterexample_eq
  dsimp only at hB
  rw [hB, jacZ_counterexampleLowFid_eq, hessUU_counterexample_eq, Matrix.transpose_one,
    Matrix.one_mul, Matrix.one_mul, Matrix.add_mulVec, discrepancyEval_def]

/-- **Counterexample to the unqualified `N = 1` claim** (`main.tex`
line 581, `arXiv:2210.09044v3`): on a non-degenerate `m = 2, n = 2, N = 1` discretized control
problem with non-scalar bi-elliptic state precision `L = diag(4, 9)` and single sample
`z₁ = (2, 0) ≠ z̃ = (1, 0)`, all standing assumptions hold simultaneously, the posterior mean
discrepancy varies with `z`, and both `B θ̄` and the updated optimal solution `z̃ - H⁻¹ B θ̄`
differ strictly between `ζ = 1` and `ζ = 2`. -/
theorem counterexample_n_eq_one_zeta_dependence :
    let ψ := counterexampleBasis
    let M_z := Matrix.gram ℝ ψ
    let L := ellipticPrecision counterexampleStateD (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let J := counterexampleObj
    let STilde := counterexampleLowFid
    let S := counterexampleHighFid
    let zTilde := counterexampleZTilde
    let zData := counterexampleZData
    let α : ℝ := 1
    let ζ₁ : ℝ := 1
    let ζ₂ : ℝ := 2
    let A := obsMatrix (Fin 2) M_z zData
    let b := stackedObs (discrepancyData S STilde zData)
    let θbar₁ := posteriorMean (priorPrecision L M_z zTilde ζ₁) A b α
    let θbar₂ := posteriorMean (priorPrecision L M_z zTilde ζ₂) A b α
    let B := mixedSensitivityMatrix J STilde M_z zTilde
    let H := hessZZ J STilde M_z zTilde 0
    (LinearIndependent ℝ ψ ∧
      M_z.PosDef ∧
      L.PosDef ∧
      ContDiffAt ℝ 2 (Function.uncurry J) (STilde zTilde, zTilde) ∧
      DifferentiableAt ℝ STilde zTilde ∧
      gradZ J STilde M_z zTilde 0 = 0 ∧
      H.PosDef ∧
      crossZU J (STilde zTilde) zTilde = 0 ∧
      Fintype.card (Fin 1) = 1 ∧
      LinearIndependent ℝ zData ∧
      zData 0 ≠ zTilde ∧
      0 < α ∧ ζ₁ ≠ 0 ∧ ζ₂ ≠ 0) ∧
    (∃ z₁ z₂ : Fin 2 → ℝ,
      discrepancyEval M_z z₁ θbar₁ ≠ discrepancyEval M_z z₂ θbar₁) ∧
    B *ᵥ θbar₁ ≠ B *ᵥ θbar₂ ∧
    zTilde - H⁻¹ *ᵥ (B *ᵥ θbar₁) ≠ zTilde - H⁻¹ *ᵥ (B *ᵥ θbar₂) := by
  dsimp only
  have hψ := counterexampleBasis_linearIndependent
  have hMz := Matrix.posDef_gram_of_linearIndependent hψ
  have hL := counterexampleL_posDef
  have hMean1 : posteriorMean
      (priorPrecision (ellipticPrecision counterexampleStateD (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (Matrix.gram ℝ counterexampleBasis) counterexampleZTilde 1)
      (obsMatrix (Fin 2) (Matrix.gram ℝ counterexampleBasis) counterexampleZData)
      (stackedObs (discrepancyData counterexampleHighFid counterexampleLowFid
        counterexampleZData)) 1 = nOneAnsatz 0 (1 / 6) :=
    nOne_posteriorMean_eq one_ne_zero (by norm_num) (by norm_num)
  have hMean2 : posteriorMean
      (priorPrecision (ellipticPrecision counterexampleStateD (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (Matrix.gram ℝ counterexampleBasis) counterexampleZTilde 2)
      (obsMatrix (Fin 2) (Matrix.gram ℝ counterexampleBasis) counterexampleZData)
      (stackedObs (discrepancyData counterexampleHighFid counterexampleLowFid
        counterexampleZData)) 1 = nOneAnsatz (1 / 7) (1 / 21) :=
    nOne_posteriorMean_eq two_ne_zero (by norm_num) (by norm_num)
  have hgrad : gradZ counterexampleObj counterexampleLowFid
      (Matrix.gram ℝ counterexampleBasis) counterexampleZTilde 0 = 0 := by
    rw [gradZ_counterexample_zero_eq]; ext j; fin_cases j <;> simp [counterexampleZTilde_def]
  have hH_eq := hessZZ_counterexample_zero_eq
  have hH : (hessZZ counterexampleObj counterexampleLowFid
      (Matrix.gram ℝ counterexampleBasis) counterexampleZTilde 0).PosDef := by
    rw [hH_eq]; exact Matrix.PosDef.one.smul (by norm_num)
  have hHinv : (hessZZ counterexampleObj counterexampleLowFid
      (Matrix.gram ℝ counterexampleBasis) counterexampleZTilde 0)⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hH_eq]; apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; norm_num
  have hB_coord : ∀ c₀ c₁ : ℝ, (mixedSensitivityMatrix counterexampleObj counterexampleLowFid
      (Matrix.gram ℝ counterexampleBasis) counterexampleZTilde *ᵥ nOneAnsatz c₀ c₁) 0 = c₀ := by
    intro c₀ c₁
    rw [mixedSensitivityMatrix_counterexample_mulVec, Pi.add_apply, discrepancyEval_apply]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      gradUCrossKron_inl, gradUCrossKron_inr, zero_mul, Finset.sum_const_zero, zero_add]
    rw [gradU_counterexample_eq, gram_counterexampleBasis_eq]
    simp [nOneAnsatz, counterexampleZTilde_def, Fin.sum_univ_two, Matrix.one_apply]
  refine ⟨⟨hψ, hMz, hL, counterexampleObj_contDiffAt, differentiableAt_id, hgrad, hH,
    crossZU_counterexample_eq, Fintype.card_fin 1, counterexampleZData_linearIndependent,
    ?_, zero_lt_one, one_ne_zero, two_ne_zero⟩, ?_, ?_, ?_⟩
  · intro heq; have h0 := congrFun heq 0
    simp [counterexampleZData_def, counterexampleZTilde_def] at h0
  · refine ⟨0, fun i ↦ if i = 0 then 1 else 0, ?_⟩
    rw [hMean1, gram_counterexampleBasis_eq]
    intro heq; have h0 := congrFun heq 0
    simp [discrepancyEval_apply, nOneAnsatz] at h0
  · rw [hMean1, hMean2]
    intro heq; have h0 := congrFun heq 0; rw [hB_coord, hB_coord] at h0; norm_num at h0
  · rw [hMean1, hMean2, hHinv]
    intro heq; have h0 := congrFun heq 0
    simp only [Pi.sub_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.one_mulVec] at h0
    rw [hB_coord, hB_coord] at h0; linarith

end CounterexampleNOne

section IntendedDomainWitness

private noncomputable def witnessBasis : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦
    if i = 0 then EuclideanSpace.single 0 1
    else if i = 1 then
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1
    else EuclideanSpace.single 2 1

private def witnessBoundaryScale : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 4)

private def witnessEllipticOp : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1

private def witnessStateMass : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1

private def witnessTarget : Fin 2 → ℝ := fun _ ↦ 2

private noncomputable def witnessObj (u : Fin 2 → ℝ) (z : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((u - witnessTarget) ⬝ᵥ (u - witnessTarget)) +
    (1 / 2 : ℝ) * (z ⬝ᵥ (Matrix.gram ℝ witnessBasis *ᵥ z))

private def witnessLowFid (z : Fin 3 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then z 0 + z 1 else z 1 + z 2

private def witnessHighFid (z : Fin 3 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then z 0 + z 1 + z 2 else z 1 + 2 * z 2

private def witnessZTilde : Fin 3 → ℝ := fun j ↦ if j = 1 then 0 else 1

private def witnessZData : Fin 2 → Fin 3 → ℝ :=
  fun l j ↦ if l.val = j.val then 1 else 0

private def witnessZRef : Fin 3 → ℝ :=
  fun j ↦ if j = 0 then 2 else if j = 1 then 1 else 0

private theorem witnessBasis_linearIndependent : LinearIndependent ℝ witnessBasis := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hc1 : c 1 = 0 := by
    simpa [Fin.sum_univ_three, witnessBasis, PiLp.single_apply] using
      congrFun (congrArg WithLp.ofLp hc) 1
  have hc0 : c 0 = 0 := by
    simpa [Fin.sum_univ_three, witnessBasis, PiLp.single_apply, hc1] using
      congrFun (congrArg WithLp.ofLp hc) 0
  have hc2 : c 2 = 0 := by
    simpa [Fin.sum_univ_three, witnessBasis, PiLp.single_apply, hc1] using
      congrFun (congrArg WithLp.ofLp hc) 2
  fin_cases i <;> assumption

private theorem gram_witnessBasis_mulVec (z : Fin 3 → ℝ) :
    z ⬝ᵥ (Matrix.gram ℝ witnessBasis *ᵥ z) =
      (z 0 + z 1) ^ 2 + (z 1) ^ 2 + (z 1 + z 2) ^ 2 := by
  have hinner : ∀ a b : Fin 3,
      Matrix.gram ℝ witnessBasis a b =
        if a = 0 then (if b = 2 then 0 else 1)
        else if a = 1 then (if b = 1 then 3 else 1)
        else (if b = 0 then 0 else 1) := fun a b ↦ by
    rw [Matrix.gram_apply, PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;>
      simp [witnessBasis, PiLp.add_apply]; norm_num
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  rw [hinner 0 0, hinner 0 1, hinner 0 2, hinner 1 0, hinner 1 1, hinner 1 2,
    hinner 2 0, hinner 2 1, hinner 2 2]
  simp; ring

private theorem witnessEllipticOp_isUnit : IsUnit witnessEllipticOp := by
  let invD : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (2 / 3 : ℝ) else (1 / 3 : ℝ)
  refine ⟨⟨witnessEllipticOp, invD, ?_, ?_⟩, rfl⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [witnessEllipticOp, invD, Matrix.mul_apply];
      all_goals norm_num)

private theorem witnessStateMass_posDef : witnessStateMass.PosDef := by
  have hsymm : witnessStateMass.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessStateMass]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (witnessStateMass *ᵥ x) =
      (x 0) ^ 2 + (x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, witnessStateMass, Fin.sum_univ_two]; ring
  rw [hquad]; by_contra hle; push Not at hle
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

private theorem witnessObj_eq_coord (u : Fin 2 → ℝ) (z : Fin 3 → ℝ) :
    witnessObj u z =
      (1 / 2 : ℝ) * ((u 0 - 2) ^ 2 + (u 1 - 2) ^ 2) +
        (1 / 2 : ℝ) * ((z 0 + z 1) ^ 2 + (z 1) ^ 2 + (z 1 + z 2) ^ 2) := by
  rw [witnessObj, gram_witnessBasis_mulVec]
  simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, witnessTarget]; ring

private theorem witnessReduced_eq (z : Fin 3 → ℝ) :
    witnessObj (witnessLowFid z) z =
      (z 0 + z 1 - 1) ^ 2 + (z 1 + z 2 - 1) ^ 2 + (1 / 2 : ℝ) * (z 1) ^ 2 + 2 := by
  rw [witnessObj_eq_coord]; simp [witnessLowFid]; ring

private theorem gradZ_witness_zero_eq (z : Fin 3 → ℝ) :
    gradZ witnessObj witnessLowFid (Matrix.gram ℝ witnessBasis) z 0 =
      fun j ↦
        if j = 0 then 2 * (z 0 + z 1 - 1)
        else if j = 1 then 2 * (z 0 + z 1 - 1) + 2 * (z 1 + z 2 - 1) + z 1
        else 2 * (z 1 + z 2 - 1) := by
  have hfn : (fun z' : Fin 3 → ℝ ↦
      perturbedObjective witnessObj witnessLowFid (Matrix.gram ℝ witnessBasis) z' 0) =
      fun z' : Fin 3 → ℝ ↦
        (z' 0 + z' 1 - 1) ^ 2 + (z' 1 + z' 2 - 1) ^ 2 + (1 / 2 : ℝ) * (z' 1) ^ 2 + 2 := by
    ext z'; rw [perturbedObjective_zero, witnessReduced_eq]
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) z
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) z
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) z
  have hsum := (((((h0.add h1).sub_const 1).pow 2).add
    (((h1.add h2).sub_const 1).pow 2)).add ((h1.pow 2).const_mul (1 / 2 : ℝ))).add_const 2
  have hfd : HasFDerivAt (fun z' : Fin 3 → ℝ ↦
      perturbedObjective witnessObj witnessLowFid (Matrix.gram ℝ witnessBasis) z' 0)
      ((2 * (z 0 + z 1 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0 +
        (2 * (z 0 + z 1 - 1) + 2 * (z 1 + z 2 - 1) + z 1) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1 +
        (2 * (z 1 + z 2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2) z := by
    rw [hfn]; refine hsum.congr_fderiv ?_
    ext dz
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Pi.add_apply]
    ring
  ext j; rw [gradZ_apply, hfd.fderiv]; fin_cases j <;> simp

private theorem hessZZ_witness_posDef :
    (hessZZ witnessObj witnessLowFid (Matrix.gram ℝ witnessBasis) witnessZTilde 0).PosDef := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2
  have hpi : HasFDerivAt
      (fun z' : Fin 3 → ℝ ↦
        gradZ witnessObj witnessLowFid (Matrix.gram ℝ witnessBasis) z' 0)
      (ContinuousLinearMap.pi fun j : Fin 3 ↦
        if j = 0 then (2 : ℝ) • (p0 + p1)
        else if j = 1 then (2 : ℝ) • p0 + (5 : ℝ) • p1 + (2 : ℝ) • p2
        else (2 : ℝ) • (p1 + p2))
      witnessZTilde := by
    simp_rw [gradZ_witness_zero_eq]; rw [hasFDerivAt_pi']; intro j
    have ha0 : HasFDerivAt (fun z' : Fin 3 → ℝ ↦ z' 0) p0 witnessZTilde :=
      hasFDerivAt_apply 0 witnessZTilde
    have ha1 : HasFDerivAt (fun z' : Fin 3 → ℝ ↦ z' 1) p1 witnessZTilde :=
      hasFDerivAt_apply 1 witnessZTilde
    have ha2 : HasFDerivAt (fun z' : Fin 3 → ℝ ↦ z' 2) p2 witnessZTilde :=
      hasFDerivAt_apply 2 witnessZTilde
    fin_cases j
    · simpa [p0, p1] using ((ha0.add ha1).sub_const 1).const_mul (2 : ℝ)
    · refine (((((ha0.add ha1).sub_const 1).const_mul (2 : ℝ)).add
        (((ha1.add ha2).sub_const 1).const_mul (2 : ℝ))).add ha1).congr_fderiv ?_
      ext dz; simp [p0, p1, p2]; ring
    · simpa [p1, p2] using ((ha1.add ha2).sub_const 1).const_mul (2 : ℝ)
  have hH_symm : (hessZZ witnessObj witnessLowFid (Matrix.gram ℝ witnessBasis)
      witnessZTilde 0).IsSymm := by
    ext j k; rw [Matrix.transpose_apply, hessZZ_apply, hessZZ_apply, hpi.fderiv]
    fin_cases j <;> fin_cases k <;> simp [p0, p1, p2]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hH_symm) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (hessZZ witnessObj witnessLowFid (Matrix.gram ℝ witnessBasis)
      witnessZTilde 0 *ᵥ x) =
      2 * (x 0 + x 1) ^ 2 + (x 1) ^ 2 + 2 * (x 1 + x 2) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, hessZZ_apply,
      hpi.fderiv]
    simp [p0, p1, p2]; ring
  rw [hquad]; by_contra hle; push Not at hle
  have h1 : x 1 = 0 := by
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1), sq_nonneg (x 1 + x 2)]
  have h0 : x 0 = 0 := by
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1), sq_nonneg (x 1 + x 2)]
  have h2 : x 2 = 0 := by
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1), sq_nonneg (x 1 + x 2)]
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

private theorem witnessZData_linearIndependent : LinearIndependent ℝ witnessZData := by
  rw [Fintype.linearIndependent_iff]; intro c hc l
  fin_cases l
  · simpa [Fin.sum_univ_two, witnessZData] using congrFun hc 0
  · simpa [Fin.sum_univ_two, witnessZData] using congrFun hc 1

/-- **Intended-domain multi-sample witness (`N = 2 < n = 3`, `m = 2`)**: establishes joint
non-vacuity of all standing assumptions on genuine Hilbert spaces `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 3)` with boundary-rescaled bi-elliptic state precision (`γ = 2`,
non-identity `E`, off-diagonal `D` and `M`), non-diagonal `M_z`, distinct nonlinear/linear
solvers `S ≠ S̃`, `z̃ ≠ 0`, `K = 11`, `α = 1 / 100`, `ζ = 2`, and instantiates
`obsMatrix_mulVec_surjective`, `priorPrecision_posDef`,
`gibbsPosterior_prior_eq_multivariateGaussian`, `posteriorCovariance_eq_priorInv_sub_gsvd`,
`alg1RaySample_law_eq_prior_law`, and `rescaledEllipticPrecision_inv_spectral`. -/
theorem exists_intended_domain_hdsa_instance :
    ∃ (ψ : Fin 3 → EuclideanSpace ℝ (Fin 3))
      (E D M : Matrix (Fin 2) (Fin 2) ℝ)
      (J : (Fin 2 → ℝ) → (Fin 3 → ℝ) → ℝ)
      (STilde S : (Fin 3 → ℝ) → (Fin 2 → ℝ))
      (zTilde : Fin 3 → ℝ)
      (zData : Fin 2 → Fin 3 → ℝ)
      (zRef : Fin 3 → ℝ)
      (K : ℕ) (γ α ζ : ℝ),
      let M_z := Matrix.gram ℝ ψ
      let L := rescaledEllipticPrecision γ E D M
      let A := obsMatrix (Fin 2) M_z zData
      let b := stackedObs (discrepancyData S STilde zData)
      Fintype.card (Fin 2) < Fintype.card (Fin 3) ∧
      LinearIndependent ℝ ψ ∧
      M_z.PosDef ∧
      E.PosDef ∧ D.IsSymm ∧ IsUnit D ∧ M.PosDef ∧ D 0 1 ≠ 0 ∧
      L.PosDef ∧
      ContDiffAt ℝ 2 (Function.uncurry J) (STilde zTilde, zTilde) ∧
      ContDiffAt ℝ 2 STilde zTilde ∧
      IsMinOn (fun z ↦ J (STilde z) z) Set.univ zTilde ∧
      gradZ J STilde M_z zTilde 0 = 0 ∧
      (hessZZ J STilde M_z zTilde 0).PosDef ∧
      crossZU J (STilde zTilde) zTilde = 0 ∧
      zTilde ≠ 0 ∧
      S zTilde ≠ STilde zTilde ∧
      LinearIndependent ℝ zData ∧
      (controllerGram M_z zTilde zData ζ).PosDef ∧
      zRef ≠ zTilde ∧
      0 < rayDistance M_z zTilde zRef ∧
      K = 11 ∧ K ≠ 0 ∧ γ = 2 ∧ γ ≠ 0 ∧ α = 1 / 100 ∧ 0 < α ∧ ζ = 2 ∧ ζ ≠ 0 ∧
      Function.Surjective A.mulVec ∧
      (priorPrecision L M_z zTilde ζ).PosDef ∧
      (ProbabilityTheory.gibbsPosterior
          (ProbabilityTheory.multivariateGaussian 0 (priorPrecision L M_z zTilde ζ)⁻¹)
          (likelihoodPotential A b α) =
        ProbabilityTheory.multivariateGaussian
          (WithLp.toLp 2 (posteriorMean (priorPrecision L M_z zTilde ζ) A b α))
          (posteriorCovariance (priorPrecision L M_z zTilde ζ) A α)) ∧
      (∀ (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef),
        posteriorCovariance (priorPrecision L M_z zTilde ζ) A α =
          (priorPrecision L M_z zTilde ζ)⁻¹ -
            gsvdRight hG hL * gsvdWeightDiag hG hL α * (gsvdRight hG hL)ᵀ) ∧
      (((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
            (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)))).map
          (alg1RaySample L M_z zTilde zRef ζ K) =
        (ProbabilityTheory.multivariateGaussian 0 (priorPrecision L M_z zTilde ζ)⁻¹).map
          (truePriorRaySample M_z zTilde zRef K)) ∧
      (L⁻¹ = ellipticEigenvectors E D M *
        Matrix.diagonal (fun k ↦ (γ * ellipticGSVDSingularValues E D M k) ^ 2) *
        (ellipticEigenvectors E D M)ᵀ) := by
  refine ⟨witnessBasis, witnessBoundaryScale, witnessEllipticOp, witnessStateMass,
    witnessObj, witnessLowFid, witnessHighFid, witnessZTilde, witnessZData, witnessZRef,
    11, 2, 1 / 100, 2, ?_⟩
  dsimp only
  have hMz := Matrix.posDef_gram_of_linearIndependent witnessBasis_linearIndependent
  have hE : witnessBoundaryScale.PosDef := by
    rw [witnessBoundaryScale, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hD_symm : witnessEllipticOp.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessEllipticOp]
  have hD_unit := witnessEllipticOp_isUnit
  have hM := witnessStateMass_posDef
  have hγ : (2 : ℝ) ≠ 0 := by norm_num
  have hα : (0 : ℝ) < 1 / 100 := by norm_num
  have hζ : (2 : ℝ) ≠ 0 := by norm_num
  have hL := rescaledEllipticPrecision_posDef hγ hE hD_symm hD_unit hM
  have hMθ := priorPrecision_posDef hL hMz witnessZTilde hζ
  have hObj_diff : ContDiffAt ℝ 2 (Function.uncurry witnessObj)
      (witnessLowFid witnessZTilde, witnessZTilde) := by
    have hfn : Function.uncurry witnessObj =
        fun p : (Fin 2 → ℝ) × (Fin 3 → ℝ) ↦
          (1 / 2 : ℝ) * ((p.1 0 - 2) ^ 2 + (p.1 1 - 2) ^ 2) +
            (1 / 2 : ℝ) * ((p.2 0 + p.2 1) ^ 2 + (p.2 1) ^ 2 + (p.2 1 + p.2 2) ^ 2) := by
      ext ⟨u, z⟩; exact witnessObj_eq_coord u z
    rw [hfn]; fun_prop
  have hLow_diff : ContDiffAt ℝ 2 witnessLowFid witnessZTilde := by
    rw [show witnessLowFid =
      fun z : Fin 3 → ℝ ↦ fun i : Fin 2 ↦ if i = 0 then z 0 + z 1 else z 1 + z 2 from rfl]
    rw [contDiffAt_pi]; intro i; fin_cases i
    · change ContDiffAt ℝ 2 (fun z : Fin 3 → ℝ ↦ z 0 + z 1) witnessZTilde; fun_prop
    · change ContDiffAt ℝ 2 (fun z : Fin 3 → ℝ ↦ z 1 + z 2) witnessZTilde; fun_prop
  have hMin : IsMinOn (fun z ↦ witnessObj (witnessLowFid z) z) Set.univ witnessZTilde := by
    rw [isMinOn_iff]; intro z _; rw [witnessReduced_eq, witnessReduced_eq]
    simp [witnessZTilde]
    nlinarith [sq_nonneg (z 0 + z 1 - 1), sq_nonneg (z 1 + z 2 - 1), sq_nonneg (z 1)]
  have hgrad : gradZ witnessObj witnessLowFid (Matrix.gram ℝ witnessBasis) witnessZTilde 0 = 0 := by
    rw [gradZ_witness_zero_eq]; ext j; fin_cases j <;> simp [witnessZTilde]
  have hcross : crossZU witnessObj (witnessLowFid witnessZTilde) witnessZTilde = 0 := by
    change crossZU (fun u z ↦ ((1 / 2 : ℝ) * ((u - witnessTarget) ⬝ᵥ (u - witnessTarget))) +
      ((1 / 2 : ℝ) * (z ⬝ᵥ (Matrix.gram ℝ witnessBasis *ᵥ z)))) _ _ = 0
    exact crossZU_eq_zero_of_separable _ _ _ _
  have hzTilde_ne : witnessZTilde ≠ 0 := fun h0 ↦ by simpa [witnessZTilde] using congrFun h0 0
  have hS_ne : witnessHighFid witnessZTilde ≠ witnessLowFid witnessZTilde := fun h0 ↦ by
    simpa [witnessHighFid, witnessLowFid, witnessZTilde] using congrFun h0 0
  have hzRef_ne : witnessZRef ≠ witnessZTilde := fun h0 ↦ by
    simpa [witnessZRef, witnessZTilde] using congrFun h0 0
  have hG := controllerGram_posDef hMz witnessZTilde witnessZData_linearIndependent hζ
  refine ⟨by decide, witnessBasis_linearIndependent, hMz, hE, hD_symm, hD_unit, hM,
    by simp [witnessEllipticOp], hL, hObj_diff, hLow_diff, hMin, hgrad, hessZZ_witness_posDef,
    hcross, hzTilde_ne, hS_ne, witnessZData_linearIndependent, hG, hzRef_ne,
    rayDistance_pos hMz hzRef_ne, rfl, by decide, rfl, hγ, rfl, hα, rfl, hζ, ?_, hMθ, ?_, ?_, ?_,
    ?_⟩
  · exact obsMatrix_mulVec_surjective hMz witnessZData_linearIndependent
  · exact gibbsPosterior_prior_eq_multivariateGaussian hMθ hα _ _
  · intro hG' hL'; exact posteriorCovariance_eq_priorInv_sub_gsvd hG' hL' hMz hζ hα
  · exact alg1RaySample_law_eq_prior_law hL hMz witnessZTilde witnessZRef hζ 11
  · exact rescaledEllipticPrecision_inv_spectral hγ hE hD_symm hD_unit hM

end IntendedDomainWitness

end Papers.arxiv_2210_09044
