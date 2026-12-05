module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajit Desai, "Solving Stochastic PDEs Using
   FEniCS and UQtk", arXiv:2209.07882, https://arxiv.org/abs/2209.07882. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.BoundaryTrace
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.VariationalForms
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2209_07882.DeterministicFEM
public import Papers.arxiv_2209_07882.PolynomialChaos

import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

/-!
# Intrusive Spectral Stochastic Finite Element Method and Block-Galerkin Assembly

This module formalizes Section 3.1 and its bridge to the conforming
deterministic FEM formulation (`DeterministicFEM`) of Ajit Desai, *Solving Stochastic PDEs Using
FEniCS and UQTk* (`arXiv:2209.07882`), under standard Lean axioms.

## Main declarations

1. **Triple-product PCE moments and PCE expansions**:
   * `pceTripleMoment`, `cijk`, `cijkTensor`: triple-product Hermite chaos moment tensor
     `C_{ijk} = ⟨Ψ_i Ψ_j Ψ_k⟩` and symmetry, zero-mode, and product factorization identities.
   * `stiffnessPCE`, `solPCE`: truncated PCE representations of the random stiffness matrix and
     solution vector.
2. **Intrusive SSFEM Galerkin system and well-posedness**:
   * `ssfemResidual`, `ssfemRhsBlock`, `ssfemBlockSubmatrix`, `ssfemBlockMatrix`: random residual,
     projected RHS blocks, submatrices `A_{jk} = ∑ i, C_{ijk} \hat{A}_i`, and global block matrix.
   * `galerkin_projection_iff_ssfemBlockMatrix`: exact equivalence between the stochastic
     Galerkin projection equations and the coupled block linear system `𝒜 𝒰 = ℱ`.
   * `isSymm_ssfemBlockMatrix`, `posDef_ssfemBlockMatrix_of_L2_coercive`,
     `posDef_ssfemBlockMatrix`, `isUnit_ssfemBlockMatrix`, `existsUnique_ssfem_solution`,
     `intrusiveSSFEM_witness`: symmetry, positive definiteness, invertibility, unique solvability
     of the intrusive SSFEM system, and a concrete non-degenerate witness.
3. **Algorithm 1 (`alg:smap_local`) assembly**:
   * `assembleStochasticMatrixAlg`, `assembleStochasticMatrixAlg_eq_nested_sum`,
     `assembleStochasticMatrixAlg_eq_ssfemBlockMatrix`: sparse nonzero-triple accumulation
     equivalence with `ssfemBlockMatrix`.
4. **FEM-to-SSFEM bridge and 2D unit-square intrusive witness**:
   * `memLp_pceDiffusivity`, `detStiffnessMatrix_pce`, `posDef_ssfemBlockMatrix_fem`,
     `existsUnique_ssfem_fem_solution`, `assembleStochasticMatrixAlg_fem_eq_ssfemBlockMatrix`:
     direct bridge connecting conforming Dirichlet FEM stiffness matrices (`detStiffnessMatrix`) to
     `ssfemBlockMatrix`, `existsUnique_ssfem_solution`, and Algorithm 1 assembly.
   * `unitSquareIntrusiveSSFEMWitness`: non-degenerate 2-DOF (`N = 2`, degree `k = 4`)
     unit-square FEM-to-intrusive-SSFEM witness with Courant hat and quartic bubble modes.

## Source correspondence

Corresponds to `myArxivTemplate.tex`, Section 3.1, lines 551–760:
* : `stiffnessPCE`, `solPCE`.
* : `ssfemResidual`.
* , , , ,
  : `pceTripleMoment`, `cijk`, `cijkTensor`, `ssfemRhsBlock`,
  `ssfemBlockSubmatrix`, `ssfemBlockMatrix`, `galerkin_projection_iff_ssfemBlockMatrix`,
  `posDef_ssfemBlockMatrix`, `existsUnique_ssfem_solution`, `posDef_ssfemBlockMatrix_fem`,
  `existsUnique_ssfem_fem_solution`, `unitSquareIntrusiveSSFEMWitness`.
* , `assemble_local`: `assembleStochasticMatrixAlg`,
  `assembleStochasticMatrixAlg_eq_ssfemBlockMatrix`,
  `assembleStochasticMatrixAlg_fem_eq_ssfemBlockMatrix`.

## Formalization Notes

The following typographical discrepancies in the compiled source text (`arXiv:2209.07882`,
Sections 3 and 3.1) are accounted for in the formalization:
1. In  and  (lines 584 and 594), the summand inside
   `∑_{j=0}^{P_u}` prints `\hat{u}_k` instead of `\hat{u}_j` (cf.  on line 579,
   which correctly uses `\hat{u}_j`). The formalization uses the intended index `\hat{u}_j`.
2. Throughout lines 554–724, sums run `0, …, P_A` and `0, …, P_u` (so `P_A + 1` and `P_u + 1`
   terms, consistent with ), whereas lines 558 and 672 describe `P_A` and `P_u`
   as the term counts and matrix block size. In Lean we parameterize directly by term counts
   `PA` and `Pu` (matching `pceTermCount`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2209_07882

open MeasureTheory ProbabilityTheory
open scoped Nat RealInnerProductSpace Matrix

/-! ## Section 3.1 (Part 1): Triple-Product PCE Moments and Stochastic Expansions -/

section TripleMomentAndExpansions

/-- Triple-product multidimensional Hermite chaos moment tensor
`⟨Ψ_{α_i} Ψ_{α_j} Ψ_{α_k}⟩ = ∫ Ψ_{α_i}(ξ) Ψ_{α_j}(ξ) Ψ_{α_k}(ξ) dγ^L(ξ)`. -/
noncomputable def pceTripleMoment {L : ℕ} (α_i α_j α_k : Fin L → ℕ) : ℝ :=
  ∫ ξ : Fin L → ℝ, multiHermite α_i ξ * multiHermite α_j ξ * multiHermite α_k ξ
    ∂(stdGaussianPi L)

/-- Definitional formula for `pceTripleMoment`. -/
theorem pceTripleMoment_def {L : ℕ} (α_i α_j α_k : Fin L → ℕ) :
    pceTripleMoment α_i α_j α_k =
      ∫ ξ : Fin L → ℝ, multiHermite α_i ξ * multiHermite α_j ξ * multiHermite α_k ξ
        ∂(stdGaussianPi L) :=
  rfl

/-- Integrability of any triple product of multidimensional Hermite chaos polynomials under
`stdGaussianPi L`. -/
theorem integrable_multiHermite_mul_three {L : ℕ} (α_i α_j α_k : Fin L → ℕ) :
    Integrable (fun ξ : Fin L → ℝ ↦ multiHermite α_i ξ * multiHermite α_j ξ * multiHermite α_k ξ)
      (stdGaussianPi L) := by
  let α : Fin 3 → Fin L → ℕ := ![α_i, α_j, α_k]
  have h := integrable_prod_multiHermite α
  simpa only [Fin.prod_univ_three, α, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] using h

/-- Symmetry of `pceTripleMoment` in the first two arguments. -/
theorem pceTripleMoment_symm_left {L : ℕ} (α_i α_j α_k : Fin L → ℕ) :
    pceTripleMoment α_i α_j α_k = pceTripleMoment α_j α_i α_k := by
  simp only [pceTripleMoment_def, mul_comm (multiHermite α_i _)]

/-- Symmetry of `pceTripleMoment` in the last two arguments. -/
theorem pceTripleMoment_symm_right {L : ℕ} (α_i α_j α_k : Fin L → ℕ) :
    pceTripleMoment α_i α_j α_k = pceTripleMoment α_i α_k α_j := by
  simp only [pceTripleMoment_def, mul_assoc, mul_comm (multiHermite α_j _)]

/-- Cyclic symmetry of `pceTripleMoment`. -/
theorem pceTripleMoment_rotate {L : ℕ} (α_i α_j α_k : Fin L → ℕ) :
    pceTripleMoment α_i α_j α_k = pceTripleMoment α_j α_k α_i := by
  rw [pceTripleMoment_symm_left, pceTripleMoment_symm_right]

/-- Zeroth-mode evaluation `pceTripleMoment 0 α_j α_k = δ_{α_j, α_k} ∏ m, (α_j m)!`. -/
theorem pceTripleMoment_zero_left {L : ℕ} (α_j α_k : Fin L → ℕ) :
    pceTripleMoment (0 : Fin L → ℕ) α_j α_k =
      if α_j = α_k then ∏ m : Fin L, ((α_j m)! : ℝ) else 0 := by
  simp only [pceTripleMoment_def, multiHermite_zero, one_mul, integral_multiHermite_mul]

/-- Zeroth-mode evaluation in the middle argument. -/
theorem pceTripleMoment_zero_mid {L : ℕ} (α_i α_k : Fin L → ℕ) :
    pceTripleMoment α_i (0 : Fin L → ℕ) α_k =
      if α_i = α_k then ∏ m : Fin L, ((α_i m)! : ℝ) else 0 := by
  rw [pceTripleMoment_symm_left, pceTripleMoment_zero_left]

/-- Zeroth-mode evaluation in the right argument. -/
theorem pceTripleMoment_zero_right {L : ℕ} (α_i α_j : Fin L → ℕ) :
    pceTripleMoment α_i α_j (0 : Fin L → ℕ) =
      if α_i = α_j then ∏ m : Fin L, ((α_i m)! : ℝ) else 0 := by
  rw [pceTripleMoment_rotate, pceTripleMoment_rotate, pceTripleMoment_zero_left]

/-- **Product factorization of triple PCE moments**: `pceTripleMoment α_i α_j α_k` equals the
product over coordinates `m : Fin L` of 1D Gaussian triple Hermite integrals. -/
theorem pceTripleMoment_eq_prod {L : ℕ} (α_i α_j α_k : Fin L → ℕ) :
    pceTripleMoment α_i α_j α_k =
      ∏ m : Fin L, ∫ t : ℝ,
        (TauCeti.hermiteℝ (α_i m)).eval t *
        (TauCeti.hermiteℝ (α_j m)).eval t *
        (TauCeti.hermiteℝ (α_k m)).eval t ∂(gaussianReal 0 1) := by
  let α : Fin 3 → Fin L → ℕ := ![α_i, α_j, α_k]
  have h := integral_prod_multiHermite α
  simpa only [pceTripleMoment_def, Fin.prod_univ_three, α, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] using h

/-- Triple-product PCE tensor `C_{ijk} = ⟨Ψ_{αA i} Ψ_{αu j} Ψ_{αu k}⟩` for general multi-index
families `αA` and `αu`. -/
noncomputable def cijk {L PA Pu : ℕ} (αA : Fin PA → Fin L → ℕ) (αu : Fin Pu → Fin L → ℕ)
    (i : Fin PA) (j k : Fin Pu) : ℝ :=
  pceTripleMoment (αA i) (αu j) (αu k)

/-- Definitional formula for `cijk`. -/
theorem cijk_def {L PA Pu : ℕ} (αA : Fin PA → Fin L → ℕ) (αu : Fin Pu → Fin L → ℕ)
    (i : Fin PA) (j k : Fin Pu) :
    cijk αA αu i j k = pceTripleMoment (αA i) (αu j) (αu k) :=
  rfl

/-- Symmetry of `cijk` in the trial/test chaos indices `j` and `k`. -/
theorem cijk_symm_jk {L PA Pu : ℕ} (αA : Fin PA → Fin L → ℕ) (αu : Fin Pu → Fin L → ℕ)
    (i : Fin PA) (j k : Fin Pu) :
    cijk αA αu i j k = cijk αA αu i k j :=
  pceTripleMoment_symm_right (αA i) (αu j) (αu k)

/-- Canonical graded-indexed triple-product PCE moment tensor `C_{ijk}` for dimensions `L`,
input order `pA`, and solution order `pu`. -/
noncomputable def cijkTensor (L pA pu : ℕ)
    (i : Fin (pceTermCount L pA)) (j k : Fin (pceTermCount L pu)) : ℝ :=
  pceTripleMoment (pceBasisIndex L pA i : Fin L →₀ ℕ)
    (pceBasisIndex L pu j : Fin L →₀ ℕ) (pceBasisIndex L pu k : Fin L →₀ ℕ)

/-- Definitional formula for `cijkTensor`. -/
theorem cijkTensor_def (L pA pu : ℕ)
    (i : Fin (pceTermCount L pA)) (j k : Fin (pceTermCount L pu)) :
    cijkTensor L pA pu i j k =
      pceTripleMoment (pceBasisIndex L pA i : Fin L →₀ ℕ)
        (pceBasisIndex L pu j : Fin L →₀ ℕ) (pceBasisIndex L pu k : Fin L →₀ ℕ) :=
  rfl

/-- Truncated polynomial chaos expansion `A(ξ) = ∑ i, Ψ_i(ξ) • \hat{A}_i` of the stochastic
stiffness matrix. -/
noncomputable def stiffnessPCE {L PA N : ℕ} (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ)
    (αA : Fin PA → Fin L → ℕ) (ξ : Fin L → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ i : Fin PA, multiHermite (αA i) ξ • A_hat i

/-- Definitional formula for `stiffnessPCE`. -/
theorem stiffnessPCE_def {L PA N : ℕ} (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ)
    (αA : Fin PA → Fin L → ℕ) (ξ : Fin L → ℝ) :
    stiffnessPCE A_hat αA ξ = ∑ i : Fin PA, multiHermite (αA i) ξ • A_hat i :=
  rfl

/-- Entrywise evaluation formula for `stiffnessPCE`. -/
@[simp, grind =]
theorem stiffnessPCE_apply {L PA N : ℕ} (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ)
    (αA : Fin PA → Fin L → ℕ) (ξ : Fin L → ℝ) (r s : Fin N) :
    stiffnessPCE A_hat αA ξ r s = ∑ i : Fin PA, multiHermite (αA i) ξ * A_hat i r s := by
  simp [stiffnessPCE_def, Matrix.sum_apply, smul_eq_mul]

/-- Truncated polynomial chaos expansion `u(ξ) = ∑ j, Ψ_j(ξ) • \hat{u}_j` of the stochastic
FEM solution vector. -/
noncomputable def solPCE {L Pu N : ℕ} (u_hat : Fin Pu → Fin N → ℝ)
    (αu : Fin Pu → Fin L → ℕ) (ξ : Fin L → ℝ) : Fin N → ℝ :=
  ∑ j : Fin Pu, multiHermite (αu j) ξ • u_hat j

/-- Definitional formula for `solPCE`. -/
theorem solPCE_def {L Pu N : ℕ} (u_hat : Fin Pu → Fin N → ℝ)
    (αu : Fin Pu → Fin L → ℕ) (ξ : Fin L → ℝ) :
    solPCE u_hat αu ξ = ∑ j : Fin Pu, multiHermite (αu j) ξ • u_hat j :=
  rfl

/-- Componentwise evaluation formula for `solPCE`. -/
@[simp, grind =]
theorem solPCE_apply {L Pu N : ℕ} (u_hat : Fin Pu → Fin N → ℝ)
    (αu : Fin Pu → Fin L → ℕ) (ξ : Fin L → ℝ) (r : Fin N) :
    solPCE u_hat αu ξ r = ∑ j : Fin Pu, multiHermite (αu j) ξ * u_hat j r := by
  simp [solPCE_def, Finset.sum_apply, smul_eq_mul]

end TripleMomentAndExpansions

/-! ## Section 3.1 (Part 2): Intrusive SSFEM Galerkin System and Well-Posedness -/

section IntrusiveSystem

/-- Intrusive SSFEM random residual `ε(ξ) = A(ξ) u(ξ) - f`. -/
noncomputable def ssfemResidual {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ) (αA : Fin PA → Fin L → ℕ)
    (u_hat : Fin Pu → Fin N → ℝ) (αu : Fin Pu → Fin L → ℕ)
    (f : Fin N → ℝ) (ξ : Fin L → ℝ) : Fin N → ℝ :=
  stiffnessPCE A_hat αA ξ *ᵥ solPCE u_hat αu ξ - f

/-- Definitional formula for `ssfemResidual`. -/
theorem ssfemResidual_def {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ) (αA : Fin PA → Fin L → ℕ)
    (u_hat : Fin Pu → Fin N → ℝ) (αu : Fin Pu → Fin L → ℕ)
    (f : Fin N → ℝ) (ξ : Fin L → ℝ) :
    ssfemResidual A_hat αA u_hat αu f ξ =
      stiffnessPCE A_hat αA ξ *ᵥ solPCE u_hat αu ξ - f :=
  rfl

/-- Componentwise expansion of `ssfemResidual`. -/
theorem ssfemResidual_apply {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ) (αA : Fin PA → Fin L → ℕ)
    (u_hat : Fin Pu → Fin N → ℝ) (αu : Fin Pu → Fin L → ℕ)
    (f : Fin N → ℝ) (ξ : Fin L → ℝ) (r : Fin N) :
    ssfemResidual A_hat αA u_hat αu f ξ r =
      (∑ i : Fin PA, ∑ j : Fin Pu,
        multiHermite (αA i) ξ * multiHermite (αu j) ξ * (A_hat i *ᵥ u_hat j) r) - f r := by
  simp only [ssfemResidual_def, Pi.sub_apply, Matrix.mulVec, dotProduct, stiffnessPCE_apply,
    solPCE_apply, Finset.sum_mul, Finset.mul_sum]
  congr 1
  trans ∑ s : Fin N, ∑ i : Fin PA, ∑ j : Fin Pu,
      multiHermite (αA i) ξ * A_hat i r s * (multiHermite (αu j) ξ * u_hat j s)
  · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))
      (t := (Finset.univ : Finset (Fin PA)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))
      (t := (Finset.univ : Finset (Fin Pu)))]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- Galerkin-projected RHS block `f_k = ⟨f Ψ_k⟩` for deterministic forcing `f : Fin N → ℝ`. -/
noncomputable def ssfemRhsBlock {L Pu N : ℕ} (f : Fin N → ℝ) (αu : Fin Pu → Fin L → ℕ)
    (k : Fin Pu) (r : Fin N) : ℝ :=
  ∫ ξ : Fin L → ℝ, f r * multiHermite (αu k) ξ ∂(stdGaussianPi L)

/-- Definitional formula for `ssfemRhsBlock`. -/
theorem ssfemRhsBlock_def {L Pu N : ℕ} (f : Fin N → ℝ) (αu : Fin Pu → Fin L → ℕ)
    (k : Fin Pu) (r : Fin N) :
    ssfemRhsBlock f αu k r =
      ∫ ξ : Fin L → ℝ, f r * multiHermite (αu k) ξ ∂(stdGaussianPi L) :=
  rfl

/-- Closed-form evaluation of `ssfemRhsBlock`: equals `f r` if `αu k = 0` and `0` otherwise. -/
theorem ssfemRhsBlock_eq_ite {L Pu N : ℕ} (f : Fin N → ℝ) (αu : Fin Pu → Fin L → ℕ)
    (k : Fin Pu) (r : Fin N) :
    ssfemRhsBlock f αu k r = if αu k = 0 then f r else 0 := by
  rw [ssfemRhsBlock_def, integral_const_mul, integral_multiHermite_gaussianPi]
  split_ifs <;> simp

/-- When `αu 0 = 0` and `αu` is injective, `ssfemRhsBlock` equals `f` at `k = 0` and `0` for
`k ≠ 0`. -/
theorem ssfemRhsBlock_eq_zero_of_ne {L Pu N : ℕ} (hPu : 0 < Pu) (f : Fin N → ℝ)
    {αu : Fin Pu → Fin L → ℕ} (h0 : αu ⟨0, hPu⟩ = 0) (hinj : Function.Injective αu) :
    ssfemRhsBlock f αu ⟨0, hPu⟩ = f ∧
      ∀ k : Fin Pu, k ≠ ⟨0, hPu⟩ → ssfemRhsBlock f αu k = 0 := by
  refine ⟨funext fun r ↦ ?_, fun k hk ↦ funext fun r ↦ ?_⟩
  · simp [ssfemRhsBlock_eq_ite, h0]
  · have hne : αu k ≠ 0 := fun h ↦ hk (hinj (h.trans h0.symm))
    simp [ssfemRhsBlock_eq_ite, hne]

/-- `(N × N)` block submatrix `A_{jk} = ∑ i, C_{ijk} • \hat{A}_i` of the intrusive SSFEM system
matrix. -/
noncomputable def ssfemBlockSubmatrix {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ) (αA : Fin PA → Fin L → ℕ)
    (αu : Fin Pu → Fin L → ℕ) (j k : Fin Pu) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ i : Fin PA, cijk αA αu i j k • A_hat i

/-- Definitional formula for `ssfemBlockSubmatrix`. -/
theorem ssfemBlockSubmatrix_def {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ) (αA : Fin PA → Fin L → ℕ)
    (αu : Fin Pu → Fin L → ℕ) (j k : Fin Pu) :
    ssfemBlockSubmatrix A_hat αA αu j k = ∑ i : Fin PA, cijk αA αu i j k • A_hat i :=
  rfl

/-- Block-index symmetry `A_{jk} = A_{kj}` of `ssfemBlockSubmatrix`. -/
theorem ssfemBlockSubmatrix_symm_jk {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ) (αA : Fin PA → Fin L → ℕ)
    (αu : Fin Pu → Fin L → ℕ) (j k : Fin Pu) :
    ssfemBlockSubmatrix A_hat αA αu j k = ssfemBlockSubmatrix A_hat αA αu k j := by
  simp only [ssfemBlockSubmatrix_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cijk_symm_jk]

/-- Global `(Pu × N) × (Pu × N)` intrusive SSFEM block system matrix `𝒜`. -/
noncomputable def ssfemBlockMatrix {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ) (αA : Fin PA → Fin L → ℕ)
    (αu : Fin Pu → Fin L → ℕ) : Matrix (Fin Pu × Fin N) (Fin Pu × Fin N) ℝ :=
  Matrix.of fun ⟨k, r⟩ ⟨j, s⟩ ↦ ssfemBlockSubmatrix A_hat αA αu j k r s

/-- Definitional formula for `ssfemBlockMatrix`. -/
theorem ssfemBlockMatrix_def {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ) (αA : Fin PA → Fin L → ℕ)
    (αu : Fin Pu → Fin L → ℕ) :
    ssfemBlockMatrix A_hat αA αu =
      Matrix.of fun ⟨k, r⟩ ⟨j, s⟩ ↦ ssfemBlockSubmatrix A_hat αA αu j k r s :=
  rfl

/-- Entry formula for `ssfemBlockMatrix`. -/
@[simp, grind =]
theorem ssfemBlockMatrix_apply {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ) (αA : Fin PA → Fin L → ℕ)
    (αu : Fin Pu → Fin L → ℕ) (k j : Fin Pu) (r s : Fin N) :
    ssfemBlockMatrix A_hat αA αu (k, r) (j, s) =
      ∑ i : Fin PA, cijk αA αu i j k * A_hat i r s := by
  simp [ssfemBlockMatrix_def, ssfemBlockSubmatrix_def, Matrix.sum_apply]

/-- Evaluation of the Galerkin-projected residual `∫ ξ, ε(ξ)_r Ψ_k(ξ) dγ^L(ξ)`. -/
theorem integral_ssfemResidual_mul_multiHermite {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ) (αA : Fin PA → Fin L → ℕ)
    (u_hat : Fin Pu → Fin N → ℝ) (αu : Fin Pu → Fin L → ℕ)
    (f : Fin N → ℝ) (k : Fin Pu) (r : Fin N) :
    ∫ ξ : Fin L → ℝ, ssfemResidual A_hat αA u_hat αu f ξ r * multiHermite (αu k) ξ
        ∂(stdGaussianPi L) =
      (ssfemBlockMatrix A_hat αA αu *ᵥ Function.uncurry u_hat) (k, r) -
        ssfemRhsBlock f αu k r := by
  have hpt : (fun ξ : Fin L → ℝ ↦
      ssfemResidual A_hat αA u_hat αu f ξ r * multiHermite (αu k) ξ) =
      fun ξ : Fin L → ℝ ↦
        (∑ i : Fin PA, ∑ j : Fin Pu,
          (A_hat i *ᵥ u_hat j) r *
            (multiHermite (αA i) ξ * multiHermite (αu j) ξ * multiHermite (αu k) ξ)) -
          f r * multiHermite (αu k) ξ := by
    ext ξ
    rw [ssfemResidual_apply, sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint1 : Integrable (fun ξ : Fin L → ℝ ↦ ∑ i : Fin PA, ∑ j : Fin Pu,
      (A_hat i *ᵥ u_hat j) r *
        (multiHermite (αA i) ξ * multiHermite (αu j) ξ * multiHermite (αu k) ξ))
      (stdGaussianPi L) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_multiHermite_mul_three (αA i) (αu j) (αu k)).const_mul _
  have hint2 : Integrable (fun ξ : Fin L → ℝ ↦ f r * multiHermite (αu k) ξ)
      (stdGaussianPi L) :=
    ((memLp_multiHermite (αu k)).integrable one_le_two).const_mul (f r)
  rw [hpt, integral_sub hint1 hint2, ← ssfemRhsBlock_def]
  congr 1
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_multiHermite_mul_three (αA i) (αu j) (αu k)).const_mul _]
  have hsum : (∑ i : Fin PA, ∫ ξ : Fin L → ℝ, ∑ j : Fin Pu,
      (A_hat i *ᵥ u_hat j) r *
        (multiHermite (αA i) ξ * multiHermite (αu j) ξ * multiHermite (αu k) ξ)
      ∂(stdGaussianPi L)) =
      ∑ i : Fin PA, ∑ j : Fin Pu, cijk αA αu i j k * (A_hat i *ᵥ u_hat j) r := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (integrable_multiHermite_mul_three (αA i) (αu j) (αu k)).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, ← pceTripleMoment_def, ← cijk_def, mul_comm]
  rw [hsum, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Function.uncurry_apply_pair, ssfemBlockMatrix_apply]
  trans ∑ i : Fin PA, ∑ j : Fin Pu, ∑ s : Fin N,
      cijk αA αu i j k * (A_hat i r s * u_hat j s)
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  · rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin PA)))
      (t := (Finset.univ : Finset (Fin Pu)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin PA)))
      (t := (Finset.univ : Finset (Fin N)))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Intrusive Galerkin Equivalence Theorem (`eq:gpkuf` <-> `eq:sFEM`)**:
vanishing of all polynomial chaos Galerkin projections of the stochastic residual is equivalent
to the coupled block matrix equation `𝒜 𝒰 = ℱ`. -/
theorem galerkin_projection_iff_ssfemBlockMatrix {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ) (αA : Fin PA → Fin L → ℕ)
    (u_hat : Fin Pu → Fin N → ℝ) (αu : Fin Pu → Fin L → ℕ) (f : Fin N → ℝ) :
    (∀ (k : Fin Pu) (r : Fin N),
      ∫ ξ : Fin L → ℝ, ssfemResidual A_hat αA u_hat αu f ξ r * multiHermite (αu k) ξ
        ∂(stdGaussianPi L) = 0) ↔
      ssfemBlockMatrix A_hat αA αu *ᵥ Function.uncurry u_hat =
        Function.uncurry (ssfemRhsBlock f αu) := by
  simp_rw [integral_ssfemResidual_mul_multiHermite, sub_eq_zero]
  constructor
  · intro h
    ext ⟨k, r⟩
    exact h k r
  · intro h k r
    exact congrFun h (k, r)

private lemma integrand_solPCE_stiffnessPCE_eq {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ) (αA : Fin PA → Fin L → ℕ)
    (αu : Fin Pu → Fin L → ℕ) (u_hat : Fin Pu → Fin N → ℝ) (ξ : Fin L → ℝ) :
    dotProduct (solPCE u_hat αu ξ) (stiffnessPCE A_hat αA ξ *ᵥ solPCE u_hat αu ξ) =
      ∑ k : Fin Pu, ∑ j : Fin Pu, ∑ i : Fin PA,
        dotProduct (u_hat k) (A_hat i *ᵥ u_hat j) *
          (multiHermite (αA i) ξ * multiHermite (αu j) ξ * multiHermite (αu k) ξ) := by
  let term : Fin Pu → Fin Pu → Fin PA → Fin N → Fin N → ℝ := fun k j i r s ↦
    (u_hat k r * (A_hat i r s * u_hat j s)) *
      (multiHermite (αA i) ξ * multiHermite (αu j) ξ * multiHermite (αu k) ξ)
  have hl :
      dotProduct (solPCE u_hat αu ξ) (stiffnessPCE A_hat αA ξ *ᵥ solPCE u_hat αu ξ) =
        ∑ p : Fin N × Fin N × Fin Pu × Fin PA × Fin Pu,
          term p.2.2.2.2 p.2.2.1 p.2.2.2.1 p.1 p.2.1 := by
    simp only [dotProduct, Matrix.mulVec, solPCE_apply, stiffnessPCE_apply,
      Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type, term]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  have hr :
      (∑ k : Fin Pu, ∑ j : Fin Pu, ∑ i : Fin PA,
        dotProduct (u_hat k) (A_hat i *ᵥ u_hat j) *
          (multiHermite (αA i) ξ * multiHermite (αu j) ξ * multiHermite (αu k) ξ)) =
        ∑ q : (Fin Pu × Fin Pu × Fin PA) × (Fin N × Fin N),
          term q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum,
      Fintype.sum_prod_type, term]
  rw [hl, hr]
  exact Fintype.sum_equiv
    { toFun := fun ⟨r, s, j, i, k⟩ ↦ ⟨⟨k, j, i⟩, ⟨r, s⟩⟩
      invFun := fun ⟨⟨k, j, i⟩, ⟨r, s⟩⟩ ↦ ⟨r, s, j, i, k⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

private lemma integrand_solPCE_dotProduct_self_eq {L Pu N : ℕ}
    (u_hat : Fin Pu → Fin N → ℝ) (αu : Fin Pu → Fin L → ℕ) (ξ : Fin L → ℝ) :
    dotProduct (solPCE u_hat αu ξ) (solPCE u_hat αu ξ) =
      ∑ j : Fin Pu, ∑ k : Fin Pu,
        dotProduct (u_hat j) (u_hat k) * (multiHermite (αu j) ξ * multiHermite (αu k) ξ) := by
  simp only [dotProduct, solPCE_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

private lemma integrable_solPCE_stiffnessPCE {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ) (αA : Fin PA → Fin L → ℕ)
    (αu : Fin Pu → Fin L → ℕ) (u_hat : Fin Pu → Fin N → ℝ) :
    Integrable (fun ξ : Fin L → ℝ ↦
      dotProduct (solPCE u_hat αu ξ) (stiffnessPCE A_hat αA ξ *ᵥ solPCE u_hat αu ξ))
      (stdGaussianPi L) := by
  rw [show (fun ξ : Fin L → ℝ ↦
      dotProduct (solPCE u_hat αu ξ) (stiffnessPCE A_hat αA ξ *ᵥ solPCE u_hat αu ξ)) =
      fun ξ : Fin L → ℝ ↦ ∑ k : Fin Pu, ∑ j : Fin Pu, ∑ i : Fin PA,
        dotProduct (u_hat k) (A_hat i *ᵥ u_hat j) *
          (multiHermite (αA i) ξ * multiHermite (αu j) ξ * multiHermite (αu k) ξ) from
    funext (integrand_solPCE_stiffnessPCE_eq A_hat αA αu u_hat)]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_multiHermite_mul_three (αA i) (αu j) (αu k)).const_mul _

private lemma integrable_solPCE_dotProduct_self {L Pu N : ℕ}
    (u_hat : Fin Pu → Fin N → ℝ) (αu : Fin Pu → Fin L → ℕ) :
    Integrable (fun ξ : Fin L → ℝ ↦ dotProduct (solPCE u_hat αu ξ) (solPCE u_hat αu ξ))
      (stdGaussianPi L) := by
  rw [show (fun ξ : Fin L → ℝ ↦ dotProduct (solPCE u_hat αu ξ) (solPCE u_hat αu ξ)) =
      fun ξ : Fin L → ℝ ↦ ∑ j : Fin Pu, ∑ k : Fin Pu,
        dotProduct (u_hat j) (u_hat k) * (multiHermite (αu j) ξ * multiHermite (αu k) ξ) from
    funext (integrand_solPCE_dotProduct_self_eq u_hat αu)]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_multiHermite_mul (αu j) (αu k)).const_mul _

/-- Exact Gaussian integral representation of the quadratic form of `ssfemBlockMatrix`:
`w ⬝ᵥ (𝒜 *ᵥ w) = ∫ ξ, u(ξ) ⬝ᵥ (A(ξ) *ᵥ u(ξ)) dγ^L(ξ)` where `w = Function.uncurry u_hat`. -/
theorem dotProduct_mulVec_ssfemBlockMatrix_eq_integral {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ) (αA : Fin PA → Fin L → ℕ)
    (αu : Fin Pu → Fin L → ℕ) (u_hat : Fin Pu → Fin N → ℝ) :
    dotProduct (Function.uncurry u_hat)
        (ssfemBlockMatrix A_hat αA αu *ᵥ Function.uncurry u_hat) =
      ∫ ξ : Fin L → ℝ,
        dotProduct (solPCE u_hat αu ξ) (stiffnessPCE A_hat αA ξ *ᵥ solPCE u_hat αu ξ)
        ∂(stdGaussianPi L) := by
  have hint_ij (k j : Fin Pu) : Integrable (fun ξ : Fin L → ℝ ↦ ∑ i : Fin PA,
      dotProduct (u_hat k) (A_hat i *ᵥ u_hat j) *
        (multiHermite (αA i) ξ * multiHermite (αu j) ξ * multiHermite (αu k) ξ))
      (stdGaussianPi L) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_multiHermite_mul_three (αA i) (αu j) (αu k)).const_mul _
  rw [show (fun ξ : Fin L → ℝ ↦
      dotProduct (solPCE u_hat αu ξ) (stiffnessPCE A_hat αA ξ *ᵥ solPCE u_hat αu ξ)) =
      fun ξ : Fin L → ℝ ↦ ∑ k : Fin Pu, ∑ j : Fin Pu, ∑ i : Fin PA,
        dotProduct (u_hat k) (A_hat i *ᵥ u_hat j) *
          (multiHermite (αA i) ξ * multiHermite (αu j) ξ * multiHermite (αu k) ξ) from
    funext (integrand_solPCE_stiffnessPCE_eq A_hat αA αu u_hat),
    integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint_ij k j]
  have hint_eq : (∑ k : Fin Pu, ∫ ξ : Fin L → ℝ, ∑ j : Fin Pu, ∑ i : Fin PA,
      dotProduct (u_hat k) (A_hat i *ᵥ u_hat j) *
        (multiHermite (αA i) ξ * multiHermite (αu j) ξ * multiHermite (αu k) ξ)
      ∂(stdGaussianPi L)) =
      ∑ k : Fin Pu, ∑ j : Fin Pu, ∑ i : Fin PA,
        cijk αA αu i j k * dotProduct (u_hat k) (A_hat i *ᵥ u_hat j) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij k j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun i _ ↦
      (integrable_multiHermite_mul_three (αA i) (αu j) (αu k)).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, ← pceTripleMoment_def, ← cijk_def, mul_comm]
  rw [hint_eq]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Function.uncurry_apply_pair,
    ssfemBlockMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let g : Fin N → Fin Pu → Fin N → Fin PA → ℝ := fun r j s i ↦
    cijk αA αu i j k * (u_hat k r * (A_hat i r s * u_hat j s))
  have hl : (∑ r : Fin N, ∑ j : Fin Pu, ∑ s : Fin N, ∑ i : Fin PA,
      u_hat k r * (cijk αA αu i j k * A_hat i r s * u_hat j s)) =
      ∑ p : (Fin N × Fin Pu) × (Fin N × Fin PA), g p.1.1 p.1.2 p.2.1 p.2.2 := by
    simp only [Fintype.sum_prod_type, g]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hr : (∑ j : Fin Pu, ∑ i : Fin PA, ∑ r : Fin N, ∑ s : Fin N,
      cijk αA αu i j k * (u_hat k r * (A_hat i r s * u_hat j s))) =
      ∑ q : (Fin Pu × Fin PA) × (Fin N × Fin N), g q.2.1 q.1.1 q.2.2 q.1.2 := by
    simp only [Fintype.sum_prod_type, g]
  rw [hl, hr]
  exact Fintype.sum_equiv
    { toFun := fun ⟨⟨r, j⟩, ⟨s, i⟩⟩ ↦ ⟨⟨j, i⟩, ⟨r, s⟩⟩
      invFun := fun ⟨⟨j, i⟩, ⟨r, s⟩⟩ ↦ ⟨⟨r, j⟩, ⟨s, i⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

/-- `L²(γ^L)` energy identity for `solPCE`: when the chaos multi-indices `αu` are pairwise
distinct (`Function.Injective αu`),
`∫ ξ, ‖solPCE u_hat αu ξ‖² dγ^L(ξ) = ∑ j, (∏ m, (αu j m)!) * (u_hat j ⬝ᵥ u_hat j)`. -/
theorem integral_solPCE_dotProduct_self {L Pu N : ℕ} (u_hat : Fin Pu → Fin N → ℝ)
    {αu : Fin Pu → Fin L → ℕ} (hinj : Function.Injective αu) :
    ∫ ξ : Fin L → ℝ, dotProduct (solPCE u_hat αu ξ) (solPCE u_hat αu ξ)
        ∂(stdGaussianPi L) =
      ∑ j : Fin Pu, (∏ m : Fin L, ((αu j m)! : ℝ)) * dotProduct (u_hat j) (u_hat j) := by
  have hpt : (fun ξ : Fin L → ℝ ↦
      dotProduct (solPCE u_hat αu ξ) (solPCE u_hat αu ξ)) =
      fun ξ : Fin L → ℝ ↦
        ∑ j : Fin Pu, ∑ k : Fin Pu,
          dotProduct (u_hat j) (u_hat k) * (multiHermite (αu j) ξ * multiHermite (αu k) ξ) :=
    funext (integrand_solPCE_dotProduct_self_eq u_hat αu)
  have hint_j (j : Fin Pu) : Integrable (fun ξ : Fin L → ℝ ↦ ∑ k : Fin Pu,
      dotProduct (u_hat j) (u_hat k) * (multiHermite (αu j) ξ * multiHermite (αu k) ξ))
      (stdGaussianPi L) :=
    integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_multiHermite_mul (αu j) (αu k)).const_mul _
  rw [hpt, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦
    (integrable_multiHermite_mul (αu j) (αu k)).const_mul _]
  have hterm : ∀ k : Fin Pu,
      (∫ ξ : Fin L → ℝ,
        dotProduct (u_hat j) (u_hat k) * (multiHermite (αu j) ξ * multiHermite (αu k) ξ)
        ∂(stdGaussianPi L)) =
        if k = j then (∏ m : Fin L, ((αu j m)! : ℝ)) * dotProduct (u_hat j) (u_hat j)
        else 0 := fun k ↦ by
    rw [integral_const_mul, integral_multiHermite_mul]
    by_cases hkj : k = j
    · subst hkj; simp [mul_comm]
    · have hne : αu j ≠ αu k := fun h ↦ hkj (hinj h).symm
      simp [hkj, hne]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Symmetry of the intrusive SSFEM block matrix `ssfemBlockMatrix` when every PCE stiffness
mode `\hat{A}_i` is symmetric. -/
theorem isSymm_ssfemBlockMatrix {L PA Pu N : ℕ}
    {A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ} (hA_sym : ∀ i : Fin PA, (A_hat i).IsSymm)
    (αA : Fin PA → Fin L → ℕ) (αu : Fin Pu → Fin L → ℕ) :
    (ssfemBlockMatrix A_hat αA αu).IsSymm := by
  refine Matrix.IsSymm.ext fun ⟨k, r⟩ ⟨j, s⟩ ↦ ?_
  simp only [ssfemBlockMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cijk_symm_jk, (hA_sym i).apply r s]

/-- **Symmetric positive definiteness of `ssfemBlockMatrix` under `L²(γ^L)` coercivity**:
if every `\hat{A}_i` is symmetric, the chaos multi-indices `αu` are pairwise distinct, and the
stochastic stiffness operator is `L²(γ^L)`-coercive with constant `c > 0`, then
`ssfemBlockMatrix A_hat αA αu` is symmetric positive definite. -/
theorem posDef_ssfemBlockMatrix_of_L2_coercive {L PA Pu N : ℕ}
    {A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ} (hA_sym : ∀ i : Fin PA, (A_hat i).IsSymm)
    (αA : Fin PA → Fin L → ℕ) {αu : Fin Pu → Fin L → ℕ} (hinj : Function.Injective αu)
    {c : ℝ} (hc_pos : 0 < c)
    (hcoer : ∀ u_hat : Fin Pu → Fin N → ℝ,
      c * ∫ ξ : Fin L → ℝ, dotProduct (solPCE u_hat αu ξ) (solPCE u_hat αu ξ)
          ∂(stdGaussianPi L) ≤
        ∫ ξ : Fin L → ℝ,
          dotProduct (solPCE u_hat αu ξ) (stiffnessPCE A_hat αA ξ *ᵥ solPCE u_hat αu ξ)
          ∂(stdGaussianPi L)) :
    (ssfemBlockMatrix A_hat αA αu).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_ssfemBlockMatrix hA_sym αA αu)) fun w hw ↦ ?_
  let u_hat : Fin Pu → Fin N → ℝ := Function.curry w
  rw [star_trivial, show w = Function.uncurry u_hat from (Function.uncurry_curry w).symm,
    dotProduct_mulVec_ssfemBlockMatrix_eq_integral]
  obtain ⟨⟨j₀, r₀⟩, hj₀r₀⟩ := Function.ne_iff.mp hw
  change u_hat j₀ r₀ ≠ 0 at hj₀r₀
  have hdot_pos : 0 < dotProduct (u_hat j₀) (u_hat j₀) :=
    lt_of_lt_of_le (mul_self_pos.mpr hj₀r₀)
      (Finset.single_le_sum (f := fun r ↦ u_hat j₀ r * u_hat j₀ r)
        (fun r _ ↦ mul_self_nonneg _) (Finset.mem_univ r₀))
  have hterm_pos : 0 < (∏ m : Fin L, ((αu j₀ m)! : ℝ)) * dotProduct (u_hat j₀) (u_hat j₀) :=
    mul_pos (Finset.prod_pos fun m _ ↦ Nat.cast_pos.mpr (αu j₀ m).factorial_pos) hdot_pos
  have hnonneg : ∀ j : Fin Pu,
      0 ≤ (∏ m : Fin L, ((αu j m)! : ℝ)) * dotProduct (u_hat j) (u_hat j) := fun j ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (by simpa [dotProduct] using Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (u_hat j r))
  have hnorm_pos : 0 < ∑ j : Fin Pu,
      (∏ m : Fin L, ((αu j m)! : ℝ)) * dotProduct (u_hat j) (u_hat j) :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ j₀))
  rw [← integral_solPCE_dotProduct_self u_hat hinj] at hnorm_pos
  exact lt_of_lt_of_le (mul_pos hc_pos hnorm_pos) (hcoer u_hat)

/-- **Symmetric positive definiteness of `ssfemBlockMatrix` under uniform pointwise coercivity**:
if every `\hat{A}_i` is symmetric, the chaos multi-indices `αu` are pairwise distinct, and
`c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (stiffnessPCE A_hat αA ξ *ᵥ v)` with `c > 0` for all `ξ, v`, then
`ssfemBlockMatrix A_hat αA αu` is symmetric positive definite. -/
theorem posDef_ssfemBlockMatrix {L PA Pu N : ℕ}
    {A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ} (hA_sym : ∀ i : Fin PA, (A_hat i).IsSymm)
    (αA : Fin PA → Fin L → ℕ) {αu : Fin Pu → Fin L → ℕ} (hinj : Function.Injective αu)
    {c : ℝ} (hc_pos : 0 < c)
    (hcoer : ∀ (ξ : Fin L → ℝ) (v : Fin N → ℝ),
      c * dotProduct v v ≤ dotProduct v (stiffnessPCE A_hat αA ξ *ᵥ v)) :
    (ssfemBlockMatrix A_hat αA αu).PosDef := by
  refine posDef_ssfemBlockMatrix_of_L2_coercive hA_sym αA hinj hc_pos fun u_hat ↦ ?_
  rw [← integral_const_mul]
  exact integral_mono ((integrable_solPCE_dotProduct_self u_hat αu).const_mul c)
    (integrable_solPCE_stiffnessPCE A_hat αA αu u_hat)
    fun ξ ↦ hcoer ξ (solPCE u_hat αu ξ)

private lemma posDef_isUnit {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}
    (hpd : M.PosDef) : IsUnit M := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
  by_contra hne
  have hpos : 0 < dotProduct (x - y) (M *ᵥ (x - y)) := by
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Invertibility (`IsUnit`) of `ssfemBlockMatrix` under uniform coercivity and pairwise distinct
chaos multi-indices `αu`. -/
theorem isUnit_ssfemBlockMatrix {L PA Pu N : ℕ}
    {A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ} (hA_sym : ∀ i : Fin PA, (A_hat i).IsSymm)
    (αA : Fin PA → Fin L → ℕ) {αu : Fin Pu → Fin L → ℕ} (hinj : Function.Injective αu)
    {c : ℝ} (hc_pos : 0 < c)
    (hcoer : ∀ (ξ : Fin L → ℝ) (v : Fin N → ℝ),
      c * dotProduct v v ≤ dotProduct v (stiffnessPCE A_hat αA ξ *ᵥ v)) :
    IsUnit (ssfemBlockMatrix A_hat αA αu) :=
  posDef_isUnit (posDef_ssfemBlockMatrix hA_sym αA hinj hc_pos hcoer)

/-- **Existence and uniqueness of the intrusive SSFEM solution**: under symmetry of `\hat{A}_i`,
uniform coercivity of `stiffnessPCE`, and pairwise distinct chaos multi-indices `αu`, there
exists a unique coefficient vector `u_hat : Fin Pu → Fin N → ℝ` satisfying the stochastic
Galerkin projection equations (equivalently `𝒜 𝒰 = ℱ`). -/
theorem existsUnique_ssfem_solution {L PA Pu N : ℕ}
    {A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ} (hA_sym : ∀ i : Fin PA, (A_hat i).IsSymm)
    (αA : Fin PA → Fin L → ℕ) {αu : Fin Pu → Fin L → ℕ} (hinj : Function.Injective αu)
    {c : ℝ} (hc_pos : 0 < c)
    (hcoer : ∀ (ξ : Fin L → ℝ) (v : Fin N → ℝ),
      c * dotProduct v v ≤ dotProduct v (stiffnessPCE A_hat αA ξ *ᵥ v))
    (f : Fin N → ℝ) :
    ∃! u_hat : Fin Pu → Fin N → ℝ,
      ∀ (k : Fin Pu) (r : Fin N),
        ∫ ξ : Fin L → ℝ, ssfemResidual A_hat αA u_hat αu f ξ r * multiHermite (αu k) ξ
          ∂(stdGaussianPi L) = 0 := by
  obtain ⟨uinv, huinv⟩ := isUnit_ssfemBlockMatrix hA_sym αA hinj hc_pos hcoer
  let rhs := Function.uncurry (ssfemRhsBlock f αu)
  let u_hat₀ : Fin Pu → Fin N → ℝ := Function.curry ((uinv⁻¹ : _ˣ).val *ᵥ rhs)
  have h0 : ssfemBlockMatrix A_hat αA αu *ᵥ Function.uncurry u_hat₀ = rhs := by
    change ssfemBlockMatrix A_hat αA αu *ᵥ ((uinv⁻¹ : _ˣ).val *ᵥ rhs) = rhs
    rw [Matrix.mulVec_mulVec, ← huinv, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  refine ⟨u_hat₀, (galerkin_projection_iff_ssfemBlockMatrix A_hat αA u_hat₀ αu f).mpr h0,
    fun u_hat hu ↦ ?_⟩
  have heq := (galerkin_projection_iff_ssfemBlockMatrix A_hat αA u_hat αu f).mp hu
  have hinj_mv := Matrix.mulVec_injective_iff_isUnit.mpr (huinv ▸ uinv.isUnit)
  exact (Function.curry_uncurry u_hat).symm.trans
    (congrArg Function.curry (hinj_mv (heq.trans h0.symm)) |>.trans
      (Function.curry_uncurry u_hat₀))

/-- Concrete non-degenerate intrusive SSFEM witness (`L = 1`, `PA = 2`, `Pu = 2`, `N = 2`) with
stochastic stiffness `A(ξ) = 2 diag(1, 2) + (1/2) (ξ² - 1) diag(1, 2) = (3/2 + ξ²/2) diag(1, 2)`,
satisfying uniform coercivity (`c = 3/2 > 0`), `ssfemBlockMatrix.PosDef`, and unique intrusive
solvability. -/
theorem intrusiveSSFEM_witness :
    let αA : Fin 2 → Fin 1 → ℕ := ![fun _ ↦ 0, fun _ ↦ 2]
    let αu : Fin 2 → Fin 1 → ℕ := ![fun _ ↦ 0, fun _ ↦ 1]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let A_hat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![(2 : ℝ) • D, (1 / 2 : ℝ) • D]
    (ssfemBlockMatrix A_hat αA αu).PosDef ∧
      ∀ f : Fin 2 → ℝ, ∃! u_hat : Fin 2 → Fin 2 → ℝ,
        ∀ (k r : Fin 2),
          ∫ ξ : Fin 1 → ℝ, ssfemResidual A_hat αA u_hat αu f ξ r * multiHermite (αu k) ξ
            ∂(stdGaussianPi 1) = 0 := by
  intro αA αu D A_hat
  have hA_sym : ∀ i : Fin 2, (A_hat i).IsSymm := fun i ↦ by
    fin_cases i
    · exact (Matrix.isSymm_diagonal _).smul 2
    · exact (Matrix.isSymm_diagonal _).smul (1 / 2 : ℝ)
  have hinj : Function.Injective αu := fun j k hjk ↦ by
    have h0 := congrFun hjk 0
    fin_cases j <;> fin_cases k
    · rfl
    · simp only [αu] at h0; norm_num at h0
    · simp only [αu] at h0; norm_num at h0
    · rfl
  have hcoer : ∀ (ξ : Fin 1 → ℝ) (v : Fin 2 → ℝ),
      (3 / 2 : ℝ) * dotProduct v v ≤ dotProduct v (stiffnessPCE A_hat αA ξ *ᵥ v) := by
    intro ξ v
    have hstiff : stiffnessPCE A_hat αA ξ = (3 / 2 + (1 / 2 : ℝ) * ξ 0 ^ 2) • D := by
      ext r s
      simp only [stiffnessPCE_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        A_hat, αA, multiHermite_apply, Fin.prod_univ_one, eval_hermiteℝ_zero, eval_hermiteℝ_two,
        Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hstiff, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hD : dotProduct v v ≤ dotProduct v (D *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, D, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [sq_nonneg (v 1)]
    have hcoeff : (3 / 2 : ℝ) ≤ 3 / 2 + (1 / 2 : ℝ) * ξ 0 ^ 2 := by
      linarith [sq_nonneg (ξ 0)]
    have hvv : 0 ≤ dotProduct v v := by
      simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    calc (3 / 2 : ℝ) * dotProduct v v
        ≤ (3 / 2 + (1 / 2 : ℝ) * ξ 0 ^ 2) * dotProduct v v :=
          mul_le_mul_of_nonneg_right hcoeff hvv
      _ ≤ (3 / 2 + (1 / 2 : ℝ) * ξ 0 ^ 2) * dotProduct v (D *ᵥ v) :=
          mul_le_mul_of_nonneg_left hD (by linarith [sq_nonneg (ξ 0)])
  refine ⟨posDef_ssfemBlockMatrix hA_sym αA hinj (by norm_num) hcoer, fun f ↦ ?_⟩
  exact existsUnique_ssfem_solution hA_sym αA hinj (by norm_num) hcoer f

end IntrusiveSystem

/-! ## Section 3.1 (Part 3): Algorithm 1 (`alg:smap_local`) Stochastic Matrix Assembly -/

section Algorithm1Assembly

/-- **Algorithm 1 (`alg:smap_local`) stochastic system matrix assembly**: accumulates the
block contributions `C_{ijk} \hat{A}_i` into the `(j, k)` block over a precomputed finset
`nonzeroTriples` of triples `(i, j, k)`. -/
noncomputable def assembleStochasticMatrixAlg {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ)
    (αA : Fin PA → Fin L → ℕ) (αu : Fin Pu → Fin L → ℕ)
    (nonzeroTriples : Finset (Fin PA × Fin Pu × Fin Pu)) :
    Matrix (Fin Pu × Fin N) (Fin Pu × Fin N) ℝ :=
  ∑ t ∈ nonzeroTriples, Matrix.of fun ⟨k, r⟩ ⟨j, s⟩ ↦
    if t.2.1 = j ∧ t.2.2 = k then cijk αA αu t.1 t.2.1 t.2.2 * A_hat t.1 r s else 0

/-- Definitional formula for `assembleStochasticMatrixAlg`. -/
theorem assembleStochasticMatrixAlg_def {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ)
    (αA : Fin PA → Fin L → ℕ) (αu : Fin Pu → Fin L → ℕ)
    (nonzeroTriples : Finset (Fin PA × Fin Pu × Fin Pu)) :
    assembleStochasticMatrixAlg A_hat αA αu nonzeroTriples =
      ∑ t ∈ nonzeroTriples, Matrix.of fun ⟨k, r⟩ ⟨j, s⟩ ↦
        if t.2.1 = j ∧ t.2.2 = k then cijk αA αu t.1 t.2.1 t.2.2 * A_hat t.1 r s else 0 :=
  rfl

private lemma ite_matrix_apply {I J α : Type*} [Zero α] (p : Prop) [Decidable p]
    (M : Matrix I J α) (i : I) (j : J) :
    (if p then M else 0) i j = if p then M i j else 0 := by
  split_ifs <;> rfl

/-- Nested-loop (`i → j → k`) reformulation matching the imperative loop structure of
Algorithm 1. -/
theorem assembleStochasticMatrixAlg_eq_nested_sum {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ)
    (αA : Fin PA → Fin L → ℕ) (αu : Fin Pu → Fin L → ℕ)
    (nonzeroTriples : Finset (Fin PA × Fin Pu × Fin Pu)) :
    assembleStochasticMatrixAlg A_hat αA αu nonzeroTriples =
      ∑ i : Fin PA, ∑ j : Fin Pu, ∑ k : Fin Pu,
        if (i, j, k) ∈ nonzeroTriples then
          Matrix.of fun ⟨k', r⟩ ⟨j', s⟩ ↦
            if j = j' ∧ k = k' then cijk αA αu i j k * A_hat i r s else 0
        else 0 := by
  classical
  ext ⟨k', r⟩ ⟨j', s⟩
  simp only [assembleStochasticMatrixAlg_def, Matrix.sum_apply, ite_matrix_apply, Matrix.of_apply]
  rw [show (∑ t ∈ nonzeroTriples, if t.2.1 = j' ∧ t.2.2 = k' then
      cijk αA αu t.1 t.2.1 t.2.2 * A_hat t.1 r s else 0) =
      ∑ t : Fin PA × Fin Pu × Fin Pu, if t ∈ nonzeroTriples then
        if t.2.1 = j' ∧ t.2.2 = k' then cijk αA αu t.1 t.2.1 t.2.2 * A_hat t.1 r s else 0
      else 0 from by rw [Finset.sum_ite_mem, Finset.univ_inter]]
  simp_rw [Fintype.sum_prod_type]

/-- **Correctness of Algorithm 1 (`alg:smap_local`)**: whenever `nonzeroTriples` contains every
triple `(i, j, k)` with `C_{ijk} ≠ 0`, `assembleStochasticMatrixAlg` produces the exact
intrusive SSFEM block matrix `ssfemBlockMatrix A_hat αA αu`. -/
theorem assembleStochasticMatrixAlg_eq_ssfemBlockMatrix {L PA Pu N : ℕ}
    (A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ)
    (αA : Fin PA → Fin L → ℕ) (αu : Fin Pu → Fin L → ℕ)
    (nonzeroTriples : Finset (Fin PA × Fin Pu × Fin Pu))
    (h_nz : ∀ i j k, cijk αA αu i j k ≠ 0 → (i, j, k) ∈ nonzeroTriples) :
    assembleStochasticMatrixAlg A_hat αA αu nonzeroTriples =
      ssfemBlockMatrix A_hat αA αu := by
  classical
  ext ⟨k, r⟩ ⟨j, s⟩
  rw [assembleStochasticMatrixAlg_eq_nested_sum, ssfemBlockMatrix_apply]
  simp only [Matrix.sum_apply, ite_matrix_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fintype.sum_prod_type (f := fun p : Fin Pu × Fin Pu ↦ if (i, p.1, p.2) ∈ nonzeroTriples
    then (if p.1 = j ∧ p.2 = k then cijk αA αu i p.1 p.2 * A_hat i r s else 0) else 0)]
  rw [Finset.sum_eq_single (j, k)]
  · simp only [and_self, ↓reduceIte]
    split_ifs with hmem
    · rfl
    · rw [by_contra fun hc ↦ hmem (h_nz i j k hc), zero_mul]
  · intro p _ hp
    have hnot : ¬(p.1 = j ∧ p.2 = k) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
    simp [hnot]
  · intro h
    exact absurd (Finset.mem_univ (j, k)) h

end Algorithm1Assembly

/-! ## Section 3.1 (Part 4): FEM-to-SSFEM Bridge and Concrete 2D FEM Witness -/

section FEMSSFEMBridge

/-- For bounded measurable PCE diffusivity modes `c_hat i ∈ L^∞(Ω)`, every realization
`x ↦ ∑ i, c_hat i x * multiHermite (αA i) ξ` lies in `L^∞(Ω)`. -/
theorem memLp_pceDiffusivity {d L PA : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {c_hat : Fin PA → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ∀ i : Fin PA, MemLp (c_hat i) ⊤ (volume.restrict Ω))
    (αA : Fin PA → Fin L → ℕ) (ξ : Fin L → ℝ) :
    MemLp (fun x ↦ ∑ i : Fin PA, c_hat i x * multiHermite (αA i) ξ) ⊤ (volume.restrict Ω) := by
  have hsum : ∀ s : Finset (Fin PA),
      MemLp (fun x ↦ ∑ i ∈ s, c_hat i x * multiHermite (αA i) ξ) ⊤ (volume.restrict Ω) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hfun : (fun x ↦ ∑ i ∈ insert a s, c_hat i x * multiHermite (αA i) ξ) =
          (fun x ↦ c_hat a x * multiHermite (αA a) ξ) +
            fun x ↦ ∑ i ∈ s, c_hat i x * multiHermite (αA i) ξ := by
        ext x; simp [Finset.sum_insert ha]
      rw [hfun]
      exact ((hc a).mul_const (multiHermite (αA a) ξ)).add ih
  exact hsum Finset.univ

/-- **FEM stiffness PCE linearity**: the deterministic FEM stiffness matrix for the PCE diffusivity
field `x ↦ ∑ i, c_hat i x * Ψ_i(ξ)` equals `stiffnessPCE` applied to the deterministic mode
stiffness matrices `detStiffnessMatrix hmesh k (c_hat i) (hc i) Φ`. -/
theorem detStiffnessMatrix_pce {d L PA N : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    {c_hat : Fin PA → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ∀ i : Fin PA, MemLp (c_hat i) ⊤ (volume.restrict Ω))
    (αA : Fin PA → Fin L → ℕ) (ξ : Fin L → ℝ) (Φ : Fin N → DirichletScalarFE hmesh k) :
    detStiffnessMatrix hmesh k (fun x ↦ ∑ i : Fin PA, c_hat i x * multiHermite (αA i) ξ)
        (memLp_pceDiffusivity hc αA ξ) Φ =
      stiffnessPCE (fun i ↦ detStiffnessMatrix hmesh k (c_hat i) (hc i) Φ) αA ξ := by
  ext r s
  rw [detStiffnessMatrix_apply, diffusionBilin_apply, stiffnessPCE_apply]
  have hpt : (fun x ↦ (∑ i : Fin PA, c_hat i x * multiHermite (αA i) ξ) *
      ⟪(Φ s).1.grad x, (Φ r).1.grad x⟫) =
      fun x ↦ ∑ i : Fin PA, multiHermite (αA i) ξ *
        (c_hat i x * ⟪(Φ s).1.grad x, (Φ r).1.grad x⟫) := by
    ext x; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin PA)), IntegrableOn
      (fun x ↦ multiHermite (αA i) ξ * (c_hat i x * ⟪(Φ s).1.grad x, (Φ r).1.grad x⟫))
      Ω volume := fun i _ ↦
    (integrableOn_diffusionBilin hmesh (hc i) (Φ s).1 (Φ r).1).const_mul _
  rw [hpt, integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, detStiffnessMatrix_apply, diffusionBilin_apply]

private lemma fem_stiffnessPCE_coercive {d L PA N : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (hconn : IsPreconnected Ω)
    (hbdry : (FiniteElement.boundaryMeshFacets Ω mesh).Nonempty) (k : ℕ)
    {c_hat : Fin PA → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ∀ i : Fin PA, MemLp (c_hat i) ⊤ (volume.restrict Ω))
    (αA : Fin PA → Fin L → ℕ) {Φ : Fin N → DirichletScalarFE hmesh k}
    (hli : LinearIndependent ℝ Φ) {κ : ℝ} (hκ_pos : 0 < κ)
    (hκ_ae : ∀ ξ : Fin L → ℝ,
      ∀ᵐ x ∂volume.restrict Ω, κ ≤ ∑ i : Fin PA, c_hat i x * multiHermite (αA i) ξ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ξ : Fin L → ℝ) (v : Fin N → ℝ),
      c * dotProduct v v ≤
        dotProduct v
          (stiffnessPCE (fun i ↦ detStiffnessMatrix hmesh k (c_hat i) (hc i) Φ) αA ξ *ᵥ v) := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨1, one_pos, fun _ v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    simp
  · have hne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hN)
    have hc₁ : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) ⊤ (volume.restrict Ω) :=
      memLp_top_of_ae_bounds aestronglyMeasurable_const (M := 1)
        (Filter.Eventually.of_forall fun _ ↦ by norm_num)
    let A₁ := detStiffnessMatrix hmesh k (fun _ ↦ 1) hc₁ Φ
    have hA₁_pd : A₁.PosDef := posDef_detStiffnessMatrix hmesh hconn hbdry k hc₁ one_pos
      (Filter.Eventually.of_forall fun _ ↦ (le_rfl : (1 : ℝ) ≤ 1)) hli
    have hlam_pos : 0 < hA₁_pd.isHermitian.isSymm.minEigenvalue :=
      Matrix.PosDef.isSymm_minEigenvalue_pos hA₁_pd
    refine ⟨κ * hA₁_pd.isHermitian.isSymm.minEigenvalue, mul_pos hκ_pos hlam_pos, fun ξ v ↦ ?_⟩
    rw [← detStiffnessMatrix_pce hmesh k hc αA ξ Φ, detStiffnessMatrix_def,
      Matrix.dotProduct_mulVec_galerkinStiffness]
    let u : DirichletScalarFE hmesh k := ∑ r : Fin N, v r • Φ r
    have hray : hA₁_pd.isHermitian.isSymm.minEigenvalue * dotProduct v v ≤
        diffusionBilin hmesh k (fun _ ↦ 1) hc₁ u u := by
      simpa only [A₁, detStiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness] using
        hA₁_pd.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le v
    have hint_mono : κ * diffusionBilin hmesh k (fun _ ↦ 1) hc₁ u u ≤
        diffusionBilin hmesh k (fun x ↦ ∑ i : Fin PA, c_hat i x * multiHermite (αA i) ξ)
          (memLp_pceDiffusivity hc αA ξ) u u := by
      rw [diffusionBilin_def, diffusionBilin_def, ← integral_const_mul]
      refine integral_mono_ae ((integrableOn_diffusionBilin hmesh hc₁ u.1 u.1).const_mul κ)
        (integrableOn_diffusionBilin hmesh (memLp_pceDiffusivity hc αA ξ) u.1 u.1) ?_
      filter_upwards [hκ_ae ξ] with x hx
      calc κ * ((1 : ℝ) * ⟪u.1.grad x, u.1.grad x⟫) = κ * ⟪u.1.grad x, u.1.grad x⟫ := by ring
        _ ≤ (∑ i : Fin PA, c_hat i x * multiHermite (αA i) ξ) * ⟪u.1.grad x, u.1.grad x⟫ :=
          mul_le_mul_of_nonneg_right hx real_inner_self_nonneg
    calc (κ * hA₁_pd.isHermitian.isSymm.minEigenvalue) * dotProduct v v
        = κ * (hA₁_pd.isHermitian.isSymm.minEigenvalue * dotProduct v v) := by ring
      _ ≤ κ * diffusionBilin hmesh k (fun _ ↦ 1) hc₁ u u :=
        mul_le_mul_of_nonneg_left hray hκ_pos.le
      _ ≤ _ := hint_mono

/-- **Symmetric positive definiteness of `ssfemBlockMatrix` for FEM mode stiffness matrices**
when the spatial diffusivity PCE is uniformly bounded below by `κ > 0` a.e. on `Ω`. -/
theorem posDef_ssfemBlockMatrix_fem {d L PA Pu N : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (hconn : IsPreconnected Ω)
    (hbdry : (FiniteElement.boundaryMeshFacets Ω mesh).Nonempty) (k : ℕ)
    {c_hat : Fin PA → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ∀ i : Fin PA, MemLp (c_hat i) ⊤ (volume.restrict Ω))
    (αA : Fin PA → Fin L → ℕ) {αu : Fin Pu → Fin L → ℕ} (hinj : Function.Injective αu)
    {Φ : Fin N → DirichletScalarFE hmesh k} (hli : LinearIndependent ℝ Φ)
    {κ : ℝ} (hκ_pos : 0 < κ)
    (hκ_ae : ∀ ξ : Fin L → ℝ,
      ∀ᵐ x ∂volume.restrict Ω, κ ≤ ∑ i : Fin PA, c_hat i x * multiHermite (αA i) ξ) :
    (ssfemBlockMatrix (fun i ↦ detStiffnessMatrix hmesh k (c_hat i) (hc i) Φ) αA αu).PosDef := by
  obtain ⟨c, hc_pos, hcoer⟩ :=
    fem_stiffnessPCE_coercive hmesh hconn hbdry k hc αA hli hκ_pos hκ_ae
  exact posDef_ssfemBlockMatrix (fun i ↦ isSymm_detStiffnessMatrix hmesh k (c_hat i) (hc i) Φ)
    αA hinj hc_pos hcoer

/-- **Unique intrusive SSFEM solvability on conforming FEM discretizations** with forcing
`f r = sourceFunctional hmesh k F hF (Φ r)` and uniformly coercive PCE diffusivity. -/
theorem existsUnique_ssfem_fem_solution {d L PA Pu N : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (hconn : IsPreconnected Ω)
    (hbdry : (FiniteElement.boundaryMeshFacets Ω mesh).Nonempty) (k : ℕ)
    {c_hat : Fin PA → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ∀ i : Fin PA, MemLp (c_hat i) ⊤ (volume.restrict Ω))
    (αA : Fin PA → Fin L → ℕ) {αu : Fin Pu → Fin L → ℕ} (hinj : Function.Injective αu)
    {Φ : Fin N → DirichletScalarFE hmesh k} (hli : LinearIndependent ℝ Φ)
    {κ : ℝ} (hκ_pos : 0 < κ)
    (hκ_ae : ∀ ξ : Fin L → ℝ,
      ∀ᵐ x ∂volume.restrict Ω, κ ≤ ∑ i : Fin PA, c_hat i x * multiHermite (αA i) ξ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : IntegrableOn F Ω volume) :
    let A_hat : Fin PA → Matrix (Fin N) (Fin N) ℝ :=
      fun i ↦ detStiffnessMatrix hmesh k (c_hat i) (hc i) Φ
    let f : Fin N → ℝ := fun r ↦ sourceFunctional hmesh k F hF (Φ r)
    ∃! u_hat : Fin Pu → Fin N → ℝ,
      ∀ (k_pce : Fin Pu) (r : Fin N),
        ∫ ξ : Fin L → ℝ, ssfemResidual A_hat αA u_hat αu f ξ r * multiHermite (αu k_pce) ξ
          ∂(stdGaussianPi L) = 0 := by
  obtain ⟨c, hc_pos, hcoer⟩ :=
    fem_stiffnessPCE_coercive hmesh hconn hbdry k hc αA hli hκ_pos hκ_ae
  exact existsUnique_ssfem_solution
    (fun i ↦ isSymm_detStiffnessMatrix hmesh k (c_hat i) (hc i) Φ)
    αA hinj hc_pos hcoer (fun r ↦ sourceFunctional hmesh k F hF (Φ r))

/-- **FEM-to-Algorithm 1 equivalence**: assembling `assembleStochasticMatrixAlg` from
elementwise FEM stiffness integrals equals `ssfemBlockMatrix` for `detStiffnessMatrix`. -/
theorem assembleStochasticMatrixAlg_fem_eq_ssfemBlockMatrix {d L PA Pu N : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    {c_hat : Fin PA → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ∀ i : Fin PA, MemLp (c_hat i) ⊤ (volume.restrict Ω))
    (αA : Fin PA → Fin L → ℕ) (αu : Fin Pu → Fin L → ℕ)
    (Φ : Fin N → DirichletScalarFE hmesh k)
    (nonzeroTriples : Finset (Fin PA × Fin Pu × Fin Pu))
    (h_nz : ∀ i j k, cijk αA αu i j k ≠ 0 → (i, j, k) ∈ nonzeroTriples) :
    assembleStochasticMatrixAlg
        (fun i ↦ ∑ T ∈ mesh, Matrix.of fun r s ↦
          ∫ x in T.closedInterior, c_hat i x * ⟪(Φ s).1.grad x, (Φ r).1.grad x⟫)
        αA αu nonzeroTriples =
      ssfemBlockMatrix (fun i ↦ detStiffnessMatrix hmesh k (c_hat i) (hc i) Φ) αA αu := by
  have hA : (fun i : Fin PA ↦ ∑ T ∈ mesh, Matrix.of fun r s ↦
      ∫ x in T.closedInterior, c_hat i x * ⟪(Φ s).1.grad x, (Φ r).1.grad x⟫) =
      fun i ↦ detStiffnessMatrix hmesh k (c_hat i) (hc i) Φ :=
    funext fun i ↦ (detStiffnessMatrix_eq_sum_mesh hmesh k (c_hat i) (hc i) Φ).symm
  rw [hA]
  exact assembleStochasticMatrixAlg_eq_ssfemBlockMatrix _ αA αu nonzeroTriples h_nz

section UnitSquareIntrusiveWitness

open FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood

/-- Concrete 2-DOF (`N = 2`) 2D unit-square FEM-to-intrusive-SSFEM witness (`uniformTriMesh 2`,
degree `k = 4`, spatially varying diffusivity `c_d(x, ξ) = (2 + x₀) + (1/2)(ξ² - 1)`):
both `detStiffnessMatrix` mode matrices yield a symmetric positive definite `4 × 4` block matrix
`ssfemBlockMatrix` and a unique Galerkin solution for `F = 1`. -/
theorem unitSquareIntrusiveSSFEMWitness :
    let hmesh := FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num)
    let Φ : Fin 2 → DirichletScalarFE hmesh 4 :=
      ![courantHatDirichletFE 4 (by norm_num), unitSquareBubbleDirichletFE]
    let c_hat : Fin 2 → Vec2 → ℝ := ![fun x ↦ 2 + x 0, fun _ ↦ 1 / 2]
    let αA : Fin 2 → Fin 1 → ℕ := ![fun _ ↦ 0, fun _ ↦ 2]
    let αu : Fin 2 → Fin 1 → ℕ := ![fun _ ↦ 0, fun _ ↦ 1]
    let F : Vec2 → ℝ := fun _ ↦ 1
    ∃ (hc : ∀ i : Fin 2, MemLp (c_hat i) ⊤ (volume.restrict unitSquareOpen))
      (hF : IntegrableOn F unitSquareOpen volume),
      let A_hat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun i ↦ detStiffnessMatrix hmesh 4 (c_hat i) (hc i) Φ
      let f : Fin 2 → ℝ := fun r ↦ sourceFunctional hmesh 4 F hF (Φ r)
      (ssfemBlockMatrix A_hat αA αu).PosDef ∧
        ∃! u_hat : Fin 2 → Fin 2 → ℝ,
          ∀ (k_pce r : Fin 2),
            ∫ ξ : Fin 1 → ℝ, ssfemResidual A_hat αA u_hat αu f ξ r * multiHermite (αu k_pce) ξ
              ∂(stdGaussianPi 1) = 0 := by
  intro hmesh Φ c_hat αA αu F
  have hc : ∀ i : Fin 2, MemLp (c_hat i) ⊤ (volume.restrict unitSquareOpen) := fun i ↦ by
    refine TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨unitSquareOpen, hmesh.isOpen⟩)
      volume hmesh.isBounded ?_
    fin_cases i
    · exact continuousOn_const.add
        ((PiLp.continuous_apply 2 _ (0 : Fin 2)).continuousOn)
    · exact continuousOn_const
  have hF : IntegrableOn F unitSquareOpen volume :=
    integrableOn_const (by rw [volume_unitSquareOpen]; exact ENNReal.one_ne_top)
  have hli : LinearIndependent ℝ Φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    have hp1 : vec2 (3 / 4 : ℝ) (1 / 4) ∈ closure unitSquareOpen := by
      rw [closure_unitSquareOpen, mem_unitSquareClosed_iff]; norm_num
    have hp2 : vec2 (1 / 2 : ℝ) (1 / 2) ∈ closure unitSquareOpen := by
      rw [closure_unitSquareOpen, mem_unitSquareClosed_iff]; norm_num
    have hv1 := congrArg (fun w : DirichletScalarFE hmesh 4 ↦ w.1 (vec2 (3 / 4) (1 / 4))) hsum
    have hv2 := congrArg (fun w : DirichletScalarFE hmesh 4 ↦ w.1 (vec2 (1 / 2) (1 / 2))) hsum
    have h0_p1 : (Φ 0).1 (vec2 (3 / 4) (1 / 4)) = 0 := by
      rw [show Φ 0 = courantHatDirichletFE 4 (by norm_num) from rfl,
        courantHatDirichletFE_apply_of_mem_closure 4 (by norm_num) hp1,
        FiniteElement.courantHatUnitSquare2Fun_def, vec2_zero, vec2_one]
      norm_num
    have h1_p1 : (Φ 1).1 (vec2 (3 / 4) (1 / 4)) = 9 / 256 := by
      rw [show Φ 1 = unitSquareBubbleDirichletFE from rfl,
        unitSquareBubbleDirichletFE_apply_of_mem_closure hp1,
        unitSquareBubbleFun_def, vec2_zero, vec2_one]
      norm_num
    have h0_p2 : (Φ 0).1 (vec2 (1 / 2) (1 / 2)) = 1 :=
      courantHatDirichletFE_one_half 4 (by norm_num)
    have h1_p2 : (Φ 1).1 (vec2 (1 / 2) (1 / 2)) = 1 / 16 := by
      rw [show Φ 1 = unitSquareBubbleDirichletFE from rfl,
        unitSquareBubbleDirichletFE_apply_of_mem_closure hp2,
        unitSquareBubbleFun_def, vec2_zero, vec2_one]
      norm_num
    have hv1' : c 0 * (Φ 0).1 (vec2 (3 / 4) (1 / 4)) +
        c 1 * (Φ 1).1 (vec2 (3 / 4) (1 / 4)) = 0 := by
      simpa only [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul,
        FiniteElement.ConformingFE.coe_add, FiniteElement.ConformingFE.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, FiniteElement.ConformingFE.coe_zero,
        Pi.zero_apply] using hv1
    have hv2' : c 0 * (Φ 0).1 (vec2 (1 / 2) (1 / 2)) +
        c 1 * (Φ 1).1 (vec2 (1 / 2) (1 / 2)) = 0 := by
      simpa only [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul,
        FiniteElement.ConformingFE.coe_add, FiniteElement.ConformingFE.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, FiniteElement.ConformingFE.coe_zero,
        Pi.zero_apply] using hv2
    rw [h0_p1, h1_p1] at hv1'
    rw [h0_p2, h1_p2] at hv2'
    have hc1 : c 1 = 0 := by linarith
    have hc0 : c 0 = 0 := by linarith
    intro i; fin_cases i <;> [exact hc0; exact hc1]
  have hinj : Function.Injective αu := fun j k hjk ↦ by
    have h0 := congrFun hjk 0
    fin_cases j <;> fin_cases k
    · rfl
    · simp only [αu] at h0; norm_num at h0
    · simp only [αu] at h0; norm_num at h0
    · rfl
  have hκ_ae : ∀ ξ : Fin 1 → ℝ, ∀ᵐ x ∂volume.restrict unitSquareOpen,
      (3 / 2 : ℝ) ≤ ∑ i : Fin 2, c_hat i x * multiHermite (αA i) ξ := fun ξ ↦ by
    refine (ae_restrict_iff' hmesh.isOpen.measurableSet).mpr (.of_forall fun x hx ↦ ?_)
    have hx0 : 0 < x 0 := (mem_unitSquareOpen_iff x).mp hx |>.1.1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, c_hat, αA,
      multiHermite_apply, Fin.prod_univ_one, eval_hermiteℝ_zero, eval_hermiteℝ_two]
    nlinarith [sq_nonneg (ξ 0)]
  refine ⟨hc, hF,
    posDef_ssfemBlockMatrix_fem hmesh FiniteElement.isPreconnected_unitSquareOpen
      unitSquare2_boundaryMeshFacets_nonempty 4 hc αA hinj hli (by norm_num) hκ_ae,
    existsUnique_ssfem_fem_solution hmesh FiniteElement.isPreconnected_unitSquareOpen
      unitSquare2_boundaryMeshFacets_nonempty 4 hc αA hinj hli (by norm_num) hκ_ae hF⟩

end UnitSquareIntrusiveWitness

end FEMSSFEMBridge

end Papers.arxiv_2209_07882
