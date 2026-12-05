module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, "Strongly Imposing the Free
   Surface Boundary Condition for Wave Equations with Finite Difference Operators",
   arXiv:2209.00713, https://arxiv.org/abs/2209.00713, DOI: https://doi.org/10.1137/22m1519572.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2209_00713.IntertwinedSBP
public import Papers.arxiv_2209_00713.TwoDimElasticContinuous
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Semi-Discretized 2D Elastic Wave System, Kronecker Energy Analysis, and Intertwined Conservation

Staggered 2D elastic wave semi-discretization under standard Lean axioms via Kronecker 1D SBP
operators, energy positivity, four-bracket energy derivative, and `intertwinedDiffM` conservation.
## Main declarations
* `Papers.arxiv_2209_00713.Elastic1DOperators`, `intertwinedOpsM`, `intertwinedOpsN`,
  `elasticNormSxy`..`elasticNormNormalPrinted`, `elasticDiffSxyX`..`elasticDiffSyyY`.
* `Papers.arxiv_2209_00713.discreteElasticEnergy2D`, `discreteElasticEnergy2D_diagonal_pos`,
  `IsElasticStep2DOps`, `exists_global_elasticStep2D`, `hasDerivAt_discreteElasticEnergy2D`,
  `hasDerivAt_discreteElasticEnergy2D_kronecker`, `discreteElasticEnergy2D_conserved_shared_norms`.
* `Papers.arxiv_2209_00713.errata_elasticEnergy_not_conserved`,
  `discreteElasticEnergy2D_conserved_intertwined_strong`, `intertwined_preserves_boundary_sxy`,
  `exists_nontrivial_intertwined_elastic_solution`.
## Formalization Notes
* Section 4.3 (`arXiv:2209.00713`, `main.tex` lines 1092, 1196, 1220, 1246--1247):
  Eq. `\label{Elastic_2D_norm_matrices}` prints $\mathcal{A}^{M,\mathbb{M}}_x \otimes
  \mathcal{A}^{M,\mathbb{N}}_y$ for $\mathcal{A}^{\Sigma_{xx}}, \mathcal{A}^{\Sigma_{yy}}$,
  Eq. `\label{Energy_analysis_derivation_2D_elastic_1D_operators}` uses
  $\mathcal{A}^{M,\mathbb{M}}_x \otimes \mathcal{A}^{M,\mathbb{M}}_y$, and
  Eq. `\label{requirement_equal_norm_matrices}` omits $M$-grid norm equality (satisfied by line 1279
  and `\label{SBP_matrices_1D_intertwined_A}`). Theorem `errata_elasticEnergy_not_conserved` proves
  energy drift on $M_x = M_y = 7$, $N_x = N_y = 8$ under both normal-stress norms; theorem
  `discreteElasticEnergy2D_conserved_shared_norms` proves conservation under full norm sharing.
-/

@[expose] public section
open scoped Kronecker Matrix
namespace Papers.arxiv_2209_00713

/-! ### Part 1: 1D Operator Quadruples, 2D Kronecker Operators, Discrete Energy, and Global ODE -/
/-- One-dimensional staggered SBP operator quadruple `(AM, AN, DN, DM)` on `Fin M` and `Fin N`. -/
@[ext] structure Elastic1DOperators (M N : ℕ) where
  /-- Norm matrix on the `M`-grid. -/
  AM : Matrix (Fin M) (Fin M) ℝ
  /-- Norm matrix on the `N`-grid. -/
  AN : Matrix (Fin N) (Fin N) ℝ
  /-- Difference matrix mapping `N`-grid values to `M`-grid derivatives. -/
  DN : Matrix (Fin M) (Fin N) ℝ
  /-- Difference matrix mapping `M`-grid values to `N`-grid derivatives. -/
  DM : Matrix (Fin N) (Fin M) ℝ
/-- 1D SBP operator quadruple with diagonal norm matrices `diagonal wM` and `diagonal wN`. -/
def diagElasticOps {M N : ℕ} (wM : Fin M → ℝ) (wN : Fin N → ℝ)
    (DN : Matrix (Fin M) (Fin N) ℝ) (DM : Matrix (Fin N) (Fin M) ℝ) : Elastic1DOperators M N :=
  ⟨Matrix.diagonal wM, Matrix.diagonal wN, DN, DM⟩
/-- Concrete `𝕄`-set 1D intertwined SBP operator quadruple on `Fin M` and `Fin (M + 1)`. -/
noncomputable def intertwinedOpsM (M : ℕ) (dx : ℝ) : Elastic1DOperators M (M + 1) :=
  ⟨extrapNormM M dx, extrapNormN M dx, extrapDiffN M dx, intertwinedDiffM M dx⟩
/-- Concrete strong `ℕ`-set 1D intertwined SBP operator quadruple with boundary resets. -/
noncomputable def intertwinedOpsN (M : ℕ) (dx : ℝ) : Elastic1DOperators M (M + 1) :=
  ⟨extrapNormM M dx, extrapNormN M dx, zeroBoundaryCols (extrapDiffN M dx),
    zeroBoundaryRows (intertwinedDiffM M dx)⟩
@[simp, grind =] theorem intertwinedOpsN_AN (M : ℕ) (dx : ℝ) :
    (intertwinedOpsN M dx).AN = extrapNormN M dx := rfl
@[simp, grind =] theorem intertwinedOpsN_DM (M : ℕ) (dx : ℝ) :
    (intertwinedOpsN M dx).DM = zeroBoundaryRows (intertwinedDiffM M dx) := rfl
section KroneckerOperators
variable {Mx Nx My Ny : ℕ}
/-- Two-dimensional norm matrix `A^{Σxy} = A^{N,ℕ}_x ⊗ₖ A^{N,ℕ}_y`. -/
def elasticNormSxy (xN : Elastic1DOperators Mx Nx) (yN : Elastic1DOperators My Ny) := xN.AN ⊗ₖ yN.AN
/-- Two-dimensional norm matrix `A^{Vx} = A^{N,𝕄}_x ⊗ₖ A^{M,ℕ}_y`. -/
def elasticNormVx (xM : Elastic1DOperators Mx Nx) (yN : Elastic1DOperators My Ny) := xM.AN ⊗ₖ yN.AM
/-- Two-dimensional norm matrix `A^{Vy} = A^{M,ℕ}_x ⊗ₖ A^{N,𝕄}_y`. -/
def elasticNormVy (xN : Elastic1DOperators Mx Nx) (yM : Elastic1DOperators My Ny) := xN.AM ⊗ₖ yM.AN
/-- Symmetric `𝕄 ⊗ₖ 𝕄` normal-stress norm matrix `A^{M,𝕄}_x ⊗ₖ A^{M,𝕄}_y`. -/
def elasticNormNormal (xM : Elastic1DOperators Mx Nx) (yM : Elastic1DOperators My Ny) :=
  xM.AM ⊗ₖ yM.AM
/-- Asymmetric `𝕄 ⊗ₖ ℕ` normal-stress norm matrix `A^{M,𝕄}_x ⊗ₖ A^{M,ℕ}_y`. -/
def elasticNormNormalPrinted (xM : Elastic1DOperators Mx Nx) (yN : Elastic1DOperators My Ny) :=
  xM.AM ⊗ₖ yN.AM
/-- Equality of `elasticNormNormal` and `elasticNormNormalPrinted` when `yN.AM = yM.AM`. -/
theorem elasticNormNormal_eq_printed (xM : Elastic1DOperators Mx Nx)
    {yN yM : Elastic1DOperators My Ny} (hAMy : yN.AM = yM.AM) :
    elasticNormNormal xM yM = elasticNormNormalPrinted xM yN := by
  simp [elasticNormNormal, elasticNormNormalPrinted, hAMy]
/-- Horizontal shear-stress difference operator `D_x^{Σxy} = D^{N,ℕ}_x ⊗ₖ INy`. -/
def elasticDiffSxyX (x : Elastic1DOperators Mx Nx) (INy : Matrix (Fin Ny) (Fin Ny) ℝ) := x.DN ⊗ₖ INy
/-- Horizontal `Vx` difference operator `D_x^{Vx} = D^{N,𝕄}_x ⊗ₖ 1`. -/
def elasticDiffVxX (x : Elastic1DOperators Mx Nx) (My) := x.DN ⊗ₖ (1 : Matrix (Fin My) (Fin My) ℝ)
/-- Horizontal `Vy` difference operator `D_x^{Vy} = D^{M,ℕ}_x ⊗ₖ INy`. -/
def elasticDiffVyX (x : Elastic1DOperators Mx Nx) (INy : Matrix (Fin Ny) (Fin Ny) ℝ) := x.DM ⊗ₖ INy
/-- Horizontal normal-stress difference operator `D_x^{Σxx} = D^{M,𝕄}_x ⊗ₖ 1`. -/
def elasticDiffSxxX (x : Elastic1DOperators Mx Nx) (My) := x.DM ⊗ₖ (1 : Matrix (Fin My) (Fin My) ℝ)
/-- Vertical shear-stress difference operator `D_y^{Σxy} = INx ⊗ₖ D^{N,ℕ}_y`. -/
def elasticDiffSxyY (INx : Matrix (Fin Nx) (Fin Nx) ℝ) (y : Elastic1DOperators My Ny) := INx ⊗ₖ y.DN
/-- Vertical `Vx` difference operator `D_y^{Vx} = INx ⊗ₖ D^{M,ℕ}_y`. -/
def elasticDiffVxY (INx : Matrix (Fin Nx) (Fin Nx) ℝ) (y : Elastic1DOperators My Ny) := INx ⊗ₖ y.DM
/-- Vertical `Vy` difference operator `D_y^{Vy} = 1 ⊗ₖ D^{N,𝕄}_y`. -/
def elasticDiffVyY (Mx) (y : Elastic1DOperators My Ny) := (1 : Matrix (Fin Mx) (Fin Mx) ℝ) ⊗ₖ y.DN
/-- Vertical normal-stress difference operator `D_y^{Σyy} = 1 ⊗ₖ D^{M,𝕄}_y`. -/
def elasticDiffSyyY (Mx) (y : Elastic1DOperators My Ny) := (1 : Matrix (Fin Mx) (Fin Mx) ℝ) ⊗ₖ y.DM
end KroneckerOperators
private lemma quadForm_stressTensor2D_normal (S : Compliance2D) (sxx syy : ℝ) :
    S.quadForm (stressTensor2D sxx 0 syy) = sxx * S.val 0 0 0 0 * sxx +
      sxx * S.val 0 0 1 1 * syy + syy * S.val 1 1 0 0 * sxx + syy * S.val 1 1 1 1 * syy := by
  rw [Compliance2D.quadForm_def]; simp only [Fin.sum_univ_two, stressTensor2D_zero_zero,
    stressTensor2D_zero_one, stressTensor2D_one_zero, stressTensor2D_one_one]; ring
private lemma quadForm_stressTensor2D_shear (S : Compliance2D) (sxy : ℝ) :
    S.quadForm (stressTensor2D 0 sxy 0) = sxy * (4 * S.val 0 1 0 1) * sxy := by
  rw [Compliance2D.quadForm_def]; simp only [Fin.sum_univ_two, stressTensor2D_zero_zero,
    stressTensor2D_zero_one, stressTensor2D_one_zero, stressTensor2D_one_one]
  rw [S.symm_right 0 1 1 0, S.symm_left 1 0 0 1, (S.symm_left 1 0 1 0).trans (S.symm_right 0 1 1 0)]
  ring
private lemma compliance2D_posDef_invariants {S : Compliance2D} (hS : S.IsPosDef) :
    0 < S.val 0 1 0 1 ∧ 0 < S.val 0 0 0 0 ∧
      0 < S.val 0 0 0 0 * S.val 1 1 1 1 - (S.val 0 0 1 1) ^ 2 := by
  have hsh := hS _ (stressTensor2D_symm 0 1 0) ⟨0, 1, one_ne_zero⟩
  have hn0 := hS _ (stressTensor2D_symm 1 0 0) ⟨0, 0, one_ne_zero⟩
  rw [quadForm_stressTensor2D_shear] at hsh; rw [quadForm_stressTensor2D_normal] at hn0
  have hs00 : 0 < S.val 0 0 0 0 := by linarith
  have hq := hS _ (stressTensor2D_symm (-S.val 0 0 1 1) 0 (S.val 0 0 0 0)) ⟨1, 1, hs00.ne'⟩
  rw [quadForm_stressTensor2D_normal, S.symm_major 1 1 0 0] at hq
  replace hq : 0 < S.val 0 0 0 0 * (S.val 0 0 0 0 * S.val 1 1 1 1 - (S.val 0 0 1 1) ^ 2) := by
    convert hq using 1; ring
  exact ⟨by linarith, hs00, (mul_pos_iff_of_pos_left hs00).mp hq⟩
private lemma exists_linear_ode_fin {K : ℕ} (L₀ : (Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ)) (u₀ : Fin K → ℝ) :
    ∃ u : ℝ → Fin K → ℝ, u 0 = u₀ ∧ ∀ t i, HasDerivAt (u · i) (L₀ (u t) i) t := by
  let L : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ) := LinearMap.toContinuousLinearMap L₀
  have : CompleteSpace ((Fin K → ℝ) →L[ℝ] (Fin K → ℝ)) := FiniteDimensional.completeSpace ℝ _
  refine ⟨fun τ ↦ (NormedSpace.exp (τ • L)) u₀, by simp [zero_smul, NormedSpace.exp_zero],
    fun t i ↦ (((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.apply ℝ (Fin K → ℝ) u₀)).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' L t)⟩
private abbrev ElasticIdx2D (Mx Nx My Ny : ℕ) :=
  (Fin Nx × Fin My) ⊕ (Fin Mx × Fin Ny) ⊕ (Fin Mx × Fin My) ⊕ (Fin Mx × Fin My) ⊕ (Fin Nx × Fin Ny)
private lemma comp_add_fn {α β} (g : α → β) (u v : β → ℝ) : (u + v) ∘ g = u ∘ g + v ∘ g := rfl
private lemma comp_smul_fn {α β} (g : α → β) (c : ℝ) (u : β → ℝ) : (c • u) ∘ g = c • (u ∘ g) := rfl
section EnergyAndStep
variable {Mx Nx My Ny : ℕ} (AVx : Matrix (Fin Nx × Fin My) (Fin Nx × Fin My) ℝ)
  (AVy : Matrix (Fin Mx × Fin Ny) (Fin Mx × Fin Ny) ℝ)
  (ANorm : Matrix (Fin Mx × Fin My) (Fin Mx × Fin My) ℝ)
  (ASxy : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ) (ρVx : Fin Nx × Fin My → ℝ)
  (ρVy : Fin Mx × Fin Ny → ℝ) (S_norm : Fin Mx × Fin My → Compliance2D)
  (S_shear : Fin Nx × Fin Ny → Compliance2D)
/-- Discrete mechanical energy of the staggered 2D elastic wave system. -/
noncomputable def discreteElasticEnergy2D (Vx : Fin Nx × Fin My → ℝ) (Vy : Fin Mx × Fin Ny → ℝ)
    (Sxx Syy : Fin Mx × Fin My → ℝ) (Sxy : Fin Nx × Fin Ny → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct Vx ((AVx * Matrix.diagonal ρVx).mulVec Vx) +
    (1 / 2 : ℝ) * dotProduct Vy ((AVy * Matrix.diagonal ρVy).mulVec Vy) + (1 / 2 : ℝ) *
      (dotProduct Sxx ((ANorm * Matrix.diagonal fun p ↦ (S_norm p).val 0 0 0 0).mulVec Sxx) +
        dotProduct Sxx ((ANorm * Matrix.diagonal fun p ↦ (S_norm p).val 0 0 1 1).mulVec Syy) +
        dotProduct Syy ((ANorm * Matrix.diagonal fun p ↦ (S_norm p).val 1 1 0 0).mulVec Sxx) +
        dotProduct Syy ((ANorm * Matrix.diagonal fun p ↦ (S_norm p).val 1 1 1 1).mulVec Syy)) +
    (1 / 2 : ℝ) * dotProduct Sxy
      ((ASxy * Matrix.diagonal fun q ↦ 4 * (S_shear q).val 0 1 0 1).mulVec Sxy)
@[simp, grind =] theorem discreteElasticEnergy2D_zero :
    discreteElasticEnergy2D AVx AVy ANorm ASxy ρVx ρVy S_norm S_shear 0 0 0 0 0 = 0 := by
  simp [discreteElasticEnergy2D]
/-- Pointwise-in-time satisfaction of the source-free staggered 2D elastic semi-discretization. -/
def IsElasticSemiDiscreteStep2D (DSxyX : Matrix (Fin Mx × Fin Ny) (Fin Nx × Fin Ny) ℝ)
    (DVxX : Matrix (Fin Mx × Fin My) (Fin Nx × Fin My) ℝ)
    (DVyX : Matrix (Fin Nx × Fin Ny) (Fin Mx × Fin Ny) ℝ)
    (DSxxX : Matrix (Fin Nx × Fin My) (Fin Mx × Fin My) ℝ)
    (DSxyY : Matrix (Fin Nx × Fin My) (Fin Nx × Fin Ny) ℝ)
    (DVxY : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin My) ℝ)
    (DVyY : Matrix (Fin Mx × Fin My) (Fin Mx × Fin Ny) ℝ)
    (DSyyY : Matrix (Fin Mx × Fin Ny) (Fin Mx × Fin My) ℝ) (Vx : ℝ → Fin Nx × Fin My → ℝ)
    (Vy : ℝ → Fin Mx × Fin Ny → ℝ) (Sxx Syy : ℝ → Fin Mx × Fin My → ℝ)
    (Sxy : ℝ → Fin Nx × Fin Ny → ℝ) (t : ℝ) : Prop :=
  ∃ dVx dVy dSxx dSyy dSxy, (∀ p, HasDerivAt (Vx · p) (dVx p) t) ∧
    (∀ p, HasDerivAt (Vy · p) (dVy p) t) ∧ (∀ p, HasDerivAt (Sxx · p) (dSxx p) t) ∧
    (∀ p, HasDerivAt (Syy · p) (dSyy p) t) ∧ (∀ q, HasDerivAt (Sxy · q) (dSxy q) t) ∧
    (AVx * Matrix.diagonal ρVx).mulVec dVx =
      (AVx * DSxxX).mulVec (Sxx t) + (AVx * DSxyY).mulVec (Sxy t) ∧
    (AVy * Matrix.diagonal ρVy).mulVec dVy =
      (AVy * DSxyX).mulVec (Sxy t) + (AVy * DSyyY).mulVec (Syy t) ∧
    (ANorm * Matrix.diagonal fun p ↦ (S_norm p).val 0 0 0 0).mulVec dSxx +
      (ANorm * Matrix.diagonal fun p ↦ (S_norm p).val 0 0 1 1).mulVec dSyy =
        (ANorm * DVxX).mulVec (Vx t) ∧
    (ASxy * Matrix.diagonal fun q ↦ 2 * (S_shear q).val 0 1 0 1).mulVec dSxy =
      (1 / 2 : ℝ) • ((ASxy * DVyX).mulVec (Vy t) + (ASxy * DVxY).mulVec (Vx t)) ∧
    (ANorm * Matrix.diagonal fun p ↦ (S_norm p).val 1 1 0 0).mulVec dSxx +
      (ANorm * Matrix.diagonal fun p ↦ (S_norm p).val 1 1 1 1).mulVec dSyy =
        (ANorm * DVyY).mulVec (Vy t)
end EnergyAndStep
section OpsWrappers
variable {Mx Nx My Ny : ℕ} (opxN opxM : Elastic1DOperators Mx Nx)
  (opyN opyM : Elastic1DOperators My Ny)
/-- Specialization of `discreteElasticEnergy2D` to Kronecker norm matrices (`elasticNormNormal`). -/
noncomputable abbrev discreteElasticEnergy2DOps :=
  discreteElasticEnergy2D (elasticNormVx opxM opyN) (elasticNormVy opxN opyM)
    (elasticNormNormal opxM opyM) (elasticNormSxy opxN opyN)
/-- Specialization of `IsElasticSemiDiscreteStep2D` to Kronecker operators with custom `ANorm`. -/
def IsElasticStep2DWithNorm (ANorm : Matrix (Fin Mx × Fin My) (Fin Mx × Fin My) ℝ)
    (INx : Matrix (Fin Nx) (Fin Nx) ℝ) (INy : Matrix (Fin Ny) (Fin Ny) ℝ)
    (ρVx : Fin Nx × Fin My → ℝ) (ρVy : Fin Mx × Fin Ny → ℝ)
    (S_norm : Fin Mx × Fin My → Compliance2D) (S_shear : Fin Nx × Fin Ny → Compliance2D) :=
  IsElasticSemiDiscreteStep2D (elasticNormVx opxM opyN) (elasticNormVy opxN opyM) ANorm
    (elasticNormSxy opxN opyN) ρVx ρVy S_norm S_shear (elasticDiffSxyX opxN INy)
    (elasticDiffVxX opxM My) (elasticDiffVyX opxN INy) (elasticDiffSxxX opxM My)
    (elasticDiffSxyY INx opyN) (elasticDiffVxY INx opyN) (elasticDiffVyY Mx opyM)
    (elasticDiffSyyY Mx opyM)
/-- Specialization of `IsElasticStep2DWithNorm` to `ANorm = elasticNormNormal opxM opyM`. -/
abbrev IsElasticStep2DOps (INx : Matrix (Fin Nx) (Fin Nx) ℝ) (INy : Matrix (Fin Ny) (Fin Ny) ℝ) :=
  IsElasticStep2DWithNorm opxN opxM opyN opyM (elasticNormNormal opxM opyM) INx INy
/-- Global-in-time ODE solution existence for the Kronecker 2D elastic semi-discretization. -/
theorem exists_global_elasticStep2D (INx : Matrix (Fin Nx) (Fin Nx) ℝ)
    (INy : Matrix (Fin Ny) (Fin Ny) ℝ) {ρVx : Fin Nx × Fin My → ℝ} {ρVy : Fin Mx × Fin Ny → ℝ}
    {S_norm : Fin Mx × Fin My → Compliance2D} {S_shear : Fin Nx × Fin Ny → Compliance2D}
    (hρVx : ∀ p, 0 < ρVx p) (hρVy : ∀ p, 0 < ρVy p) (hS_norm : ∀ p, (S_norm p).IsPosDef)
    (hS_shear : ∀ q, (S_shear q).IsPosDef) (Vx₀ : Fin Nx × Fin My → ℝ) (Vy₀ : Fin Mx × Fin Ny → ℝ)
    (Sxx₀ Syy₀ : Fin Mx × Fin My → ℝ) (Sxy₀ : Fin Nx × Fin Ny → ℝ) :
    ∃ Vx Vy Sxx Syy Sxy, Vx 0 = Vx₀ ∧ Vy 0 = Vy₀ ∧ Sxx 0 = Sxx₀ ∧ Syy 0 = Syy₀ ∧ Sxy 0 = Sxy₀ ∧
      ∀ (t : ℝ) ANorm, IsElasticStep2DWithNorm opxN opxM opyN opyM ANorm INx INy ρVx ρVy S_norm
        S_shear Vx Vy Sxx Syy Sxy t := by
  let detN := fun p ↦ (S_norm p).val 0 0 0 0 * (S_norm p).val 1 1 1 1 - ((S_norm p).val 0 0 1 1) ^ 2
  let pack (vx : Fin Nx × Fin My → ℝ) (vy : Fin Mx × Fin Ny → ℝ) (sxx syy : Fin Mx × Fin My → ℝ)
      (sxy : Fin Nx × Fin Ny → ℝ) : ElasticIdx2D Mx Nx My Ny → ℝ :=
    Sum.elim vx (Sum.elim vy (Sum.elim sxx (Sum.elim syy sxy)))
  let e := Fintype.equivFin (ElasticIdx2D Mx Nx My Ny)
  let g1 := e ∘ Sum.inl; let g2 := e ∘ Sum.inr ∘ Sum.inl; let g3 := e ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
  let g4 := e ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
  let g5 := e ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr
  let F (w : Fin (Fintype.card (ElasticIdx2D Mx Nx My Ny)) → ℝ) : ElasticIdx2D Mx Nx My Ny → ℝ :=
    pack (fun p ↦ (ρVx p)⁻¹ * (((elasticDiffSxxX opxM My).mulVec (w ∘ g3)) p +
        ((elasticDiffSxyY INx opyN).mulVec (w ∘ g5)) p))
      (fun p ↦ (ρVy p)⁻¹ * (((elasticDiffSxyX opxN INy).mulVec (w ∘ g5)) p +
        ((elasticDiffSyyY Mx opyM).mulVec (w ∘ g4)) p))
      (fun p ↦ ((S_norm p).val 1 1 1 1 * ((elasticDiffVxX opxM My).mulVec (w ∘ g1)) p -
        (S_norm p).val 0 0 1 1 * ((elasticDiffVyY Mx opyM).mulVec (w ∘ g2)) p) / detN p)
      (fun p ↦ (-(S_norm p).val 0 0 1 1 * ((elasticDiffVxX opxM My).mulVec (w ∘ g1)) p +
        (S_norm p).val 0 0 0 0 * ((elasticDiffVyY Mx opyM).mulVec (w ∘ g2)) p) / detN p)
      (fun q ↦ (4 * (S_shear q).val 0 1 0 1)⁻¹ * (((elasticDiffVyX opxN INy).mulVec (w ∘ g2)) q +
        ((elasticDiffVxY INx opyN).mulVec (w ∘ g1)) q))
  let L₁ : (Fin (Fintype.card (ElasticIdx2D Mx Nx My Ny)) → ℝ) →ₗ[ℝ]
      (Fin (Fintype.card (ElasticIdx2D Mx Nx My Ny)) → ℝ) :=
    { toFun := fun w i ↦ F w (e.symm i)
      map_add' := fun u v ↦ by
        ext i; simp only [Pi.add_apply]; rcases e.symm i with _ | _ | _ | _ | _ <;>
          simp only [F, pack, comp_add_fn, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec_add,
            Pi.add_apply] <;> ring
      map_smul' := fun c u ↦ by
        ext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rcases e.symm i with _ | _ | _ | _ | _ <;> simp only [F, pack, comp_smul_fn, Sum.elim_inl,
          Sum.elim_inr, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] <;> ring }
  obtain ⟨u₁, hu₁0, hu₁d⟩ := exists_linear_ode_fin L₁ (pack Vx₀ Vy₀ Sxx₀ Syy₀ Sxy₀ ∘ e.symm)
  have hd : ∀ t x, HasDerivAt (fun τ ↦ u₁ τ (e x)) (F (u₁ t) x) t := fun t x ↦
    (hu₁d t (e x)).congr_deriv (by dsimp only [L₁, LinearMap.coe_mk, AddHom.coe_mk]; simp)
  refine ⟨fun t ↦ u₁ t ∘ g1, fun t ↦ u₁ t ∘ g2, fun t ↦ u₁ t ∘ g3, fun t ↦ u₁ t ∘ g4,
    fun t ↦ u₁ t ∘ g5, by ext p; simp [g1, hu₁0, pack], by ext p; simp [g2, hu₁0, pack],
    by ext p; simp [g3, hu₁0, pack], by ext p; simp [g4, hu₁0, pack],
    by ext q; simp [g5, hu₁0, pack], fun t _ ↦ ⟨_, _, _, _, _, fun p ↦ hd t (Sum.inl p),
      fun p ↦ hd t (Sum.inr (Sum.inl p)), fun p ↦ hd t (Sum.inr (Sum.inr (Sum.inl p))),
      fun p ↦ hd t (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))),
      fun q ↦ hd t (Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))), ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
    congr 1; ext p; simp [Matrix.mulVec_diagonal, F, pack, mul_inv_cancel_left₀ (hρVx p).ne']
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
    congr 1; ext p; simp [Matrix.mulVec_diagonal, F, pack, mul_inv_cancel_left₀ (hρVy p).ne']
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
    congr 1; ext p; have hdet : detN p ≠ 0 := (compliance2D_posDef_invariants (hS_norm p)).2.2.ne'
    simp only [Pi.add_apply, Matrix.mulVec_diagonal, F, pack, Sum.elim_inr, Sum.elim_inl]
    field_simp [hdet]; dsimp only [detN]; ring
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
      ← Matrix.mulVec_smul]; congr 1; ext q
    have hsh := (compliance2D_posDef_invariants (hS_shear q)).1.ne'
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec_diagonal, F, pack,
      Sum.elim_inr]; field_simp [hsh]; ring
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
    congr 1; ext p; have hdet : detN p ≠ 0 := (compliance2D_posDef_invariants (hS_norm p)).2.2.ne'
    simp only [Pi.add_apply, Matrix.mulVec_diagonal, F, pack, Sum.elim_inr, Sum.elim_inl,
      (S_norm p).symm_major 1 1 0 0]; field_simp [hdet]; dsimp only [detN]; ring
end OpsWrappers
/-! ### Part 2: Diagonal Positivity, Exact Energy Derivative, and Kronecker Expansion -/
private lemma sum_pos_of_nonneg {K : Type*} [Fintype K] {f : K → ℝ} (hf : ∀ r, 0 ≤ f r) {p : K}
    (hp : 0 < f p) : 0 < ∑ r, f r :=
  lt_of_lt_of_le hp (Finset.single_le_sum (fun r _ ↦ hf r) (Finset.mem_univ p))
private lemma transpose_kronecker {l m n p : Type*} (A : Matrix l m ℝ) (B : Matrix n p ℝ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := (Matrix.kroneckerMap_transpose (· * ·) A B).symm
private lemma dotProduct_mulVec_transpose_comm {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    dotProduct u (B.mulVec v) = dotProduct v ((Bᵀ).mulVec u) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
private lemma hasDerivAt_dot_diag {K : Type*} [Fintype K] [DecidableEq K] (w c : K → ℝ)
    {u v : ℝ → K → ℝ} {du dv : K → ℝ} {t : ℝ} (hu : ∀ p, HasDerivAt (u · p) (du p) t)
    (hv : ∀ p, HasDerivAt (v · p) (dv p) t) :
    HasDerivAt (fun τ ↦ dotProduct (u τ) ((Matrix.diagonal w * Matrix.diagonal c).mulVec (v τ)))
      (dotProduct (u t) ((Matrix.diagonal w * Matrix.diagonal c).mulVec dv) +
        dotProduct (v t) ((Matrix.diagonal w * Matrix.diagonal c).mulVec du)) t := by
  have h : (fun τ ↦ dotProduct (u τ) ((Matrix.diagonal w * Matrix.diagonal c).mulVec (v τ))) =
      fun τ ↦ ∑ p : K, w p * c p * (u τ p * v τ p) := funext fun τ ↦ by
    simp only [Matrix.diagonal_mul_diagonal, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h]; refine (HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) ↦
    (((hu p).mul (hv p)).const_mul (w p * c p))).congr_deriv ?_
  simp only [Matrix.diagonal_mul_diagonal, dotProduct, Matrix.mulVec_diagonal,
    ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
section DiagonalEnergy
variable {Mx Nx My Ny : ℕ} {wVx : Fin Nx × Fin My → ℝ} {wVy : Fin Mx × Fin Ny → ℝ}
  {wNorm : Fin Mx × Fin My → ℝ} {wSxy : Fin Nx × Fin Ny → ℝ} {ρVx : Fin Nx × Fin My → ℝ}
  {ρVy : Fin Mx × Fin Ny → ℝ} {S_norm : Fin Mx × Fin My → Compliance2D}
  {S_shear : Fin Nx × Fin Ny → Compliance2D}
/-- Weighted nodewise sum formula for `discreteElasticEnergy2D` on diagonal norm matrices. -/
theorem discreteElasticEnergy2D_diagonal_eq (Vx : Fin Nx × Fin My → ℝ) (Vy : Fin Mx × Fin Ny → ℝ)
    (Sxx Syy : Fin Mx × Fin My → ℝ) (Sxy : Fin Nx × Fin Ny → ℝ) :
    discreteElasticEnergy2D (Matrix.diagonal wVx) (Matrix.diagonal wVy) (Matrix.diagonal wNorm)
        (Matrix.diagonal wSxy) ρVx ρVy S_norm S_shear Vx Vy Sxx Syy Sxy =
      (1 / 2 : ℝ) * (∑ p, wVx p * ρVx p * (Vx p) ^ 2) +
        (1 / 2 : ℝ) * (∑ p, wVy p * ρVy p * (Vy p) ^ 2) +
        (1 / 2 : ℝ) * (∑ p, wNorm p * (S_norm p).quadForm (stressTensor2D (Sxx p) 0 (Syy p))) +
        (1 / 2 : ℝ) * (∑ q, wSxy q * (S_shear q).quadForm (stressTensor2D 0 (Sxy q) 0)) := by
  simp only [discreteElasticEnergy2D, Matrix.diagonal_mul_diagonal, dotProduct,
    Matrix.mulVec_diagonal, quadForm_stressTensor2D_normal, quadForm_stressTensor2D_shear,
    ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
/-- Nonnegativity of `discreteElasticEnergy2D` for nonnegative weights/densities and `IsPosDef`. -/
theorem discreteElasticEnergy2D_diagonal_nonneg (hwVx : ∀ p, 0 ≤ wVx p) (hwVy : ∀ p, 0 ≤ wVy p)
    (hwNorm : ∀ p, 0 ≤ wNorm p) (hwSxy : ∀ q, 0 ≤ wSxy q) (hρVx : ∀ p, 0 ≤ ρVx p)
    (hρVy : ∀ p, 0 ≤ ρVy p) (hS_norm : ∀ p, (S_norm p).IsPosDef)
    (hS_shear : ∀ q, (S_shear q).IsPosDef) (Vx : Fin Nx × Fin My → ℝ) (Vy : Fin Mx × Fin Ny → ℝ)
    (Sxx Syy : Fin Mx × Fin My → ℝ) (Sxy : Fin Nx × Fin Ny → ℝ) :
    0 ≤ discreteElasticEnergy2D (Matrix.diagonal wVx) (Matrix.diagonal wVy) (Matrix.diagonal wNorm)
      (Matrix.diagonal wSxy) ρVx ρVy S_norm S_shear Vx Vy Sxx Syy Sxy := by
  rw [discreteElasticEnergy2D_diagonal_eq]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ ?_)
  · exact mul_nonneg (mul_nonneg (hwVx p) (hρVx p)) (sq_nonneg _)
  · exact mul_nonneg (mul_nonneg (hwVy p) (hρVy p)) (sq_nonneg _)
  · exact mul_nonneg (hwNorm p)
      (Compliance2D.quadForm_nonneg_of_isPosDef (hS_norm p) (stressTensor2D_symm (Sxx p) 0 (Syy p)))
  · exact mul_nonneg (hwSxy p)
      (Compliance2D.quadForm_nonneg_of_isPosDef (hS_shear p) (stressTensor2D_symm 0 (Sxy p) 0))
/-- Strict positivity of `discreteElasticEnergy2D` when at least one discrete field is nonzero. -/
theorem discreteElasticEnergy2D_diagonal_pos (hwVx : ∀ p, 0 < wVx p) (hwVy : ∀ p, 0 < wVy p)
    (hwNorm : ∀ p, 0 < wNorm p) (hwSxy : ∀ q, 0 < wSxy q) (hρVx : ∀ p, 0 < ρVx p)
    (hρVy : ∀ p, 0 < ρVy p) (hS_norm : ∀ p, (S_norm p).IsPosDef)
    (hS_shear : ∀ q, (S_shear q).IsPosDef) {Vx : Fin Nx × Fin My → ℝ} {Vy : Fin Mx × Fin Ny → ℝ}
    {Sxx Syy : Fin Mx × Fin My → ℝ} {Sxy : Fin Nx × Fin Ny → ℝ}
    (hne : Vx ≠ 0 ∨ Vy ≠ 0 ∨ Sxx ≠ 0 ∨ Syy ≠ 0 ∨ Sxy ≠ 0) :
    0 < discreteElasticEnergy2D (Matrix.diagonal wVx) (Matrix.diagonal wVy) (Matrix.diagonal wNorm)
      (Matrix.diagonal wSxy) ρVx ρVy S_norm S_shear Vx Vy Sxx Syy Sxy := by
  rw [discreteElasticEnergy2D_diagonal_eq]
  have f1 := fun r ↦ mul_nonneg (mul_nonneg (hwVx r).le (hρVx r).le) (sq_nonneg (Vx r))
  have f2 := fun r ↦ mul_nonneg (mul_nonneg (hwVy r).le (hρVy r).le) (sq_nonneg (Vy r))
  have f3 := fun r ↦ mul_nonneg (hwNorm r).le
    (Compliance2D.quadForm_nonneg_of_isPosDef (hS_norm r) (stressTensor2D_symm (Sxx r) 0 (Syy r)))
  have f4 := fun r ↦ mul_nonneg (hwSxy r).le
    (Compliance2D.quadForm_nonneg_of_isPosDef (hS_shear r) (stressTensor2D_symm 0 (Sxy r) 0))
  have h1 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ f1 p
  have h2 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ f2 p
  have h3 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ f3 p
  have h4 := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ f4 q
  rcases hne with h | h | h | h | h <;> obtain ⟨p, hp⟩ := Function.ne_iff.mp h
  · linarith [sum_pos_of_nonneg f1 (mul_pos (mul_pos (hwVx p) (hρVx p)) (sq_pos_of_ne_zero hp))]
  · linarith [sum_pos_of_nonneg f2 (mul_pos (mul_pos (hwVy p) (hρVy p)) (sq_pos_of_ne_zero hp))]
  · linarith [sum_pos_of_nonneg f3
      (mul_pos (hwNorm p) (hS_norm p _ (stressTensor2D_symm (Sxx p) 0 (Syy p)) ⟨0, 0, hp⟩))]
  · linarith [sum_pos_of_nonneg f3
      (mul_pos (hwNorm p) (hS_norm p _ (stressTensor2D_symm (Sxx p) 0 (Syy p)) ⟨1, 1, hp⟩))]
  · linarith [sum_pos_of_nonneg f4
      (mul_pos (hwSxy p) (hS_shear p _ (stressTensor2D_symm 0 (Sxy p) 0) ⟨0, 1, hp⟩))]
/-- Exact time derivative of `discreteElasticEnergy2D` along `IsElasticSemiDiscreteStep2D`. -/
theorem hasDerivAt_discreteElasticEnergy2D
    {DSxyX DVxX DVyX DSxxX DSxyY DVxY DVyY DSyyY Vx Vy Sxx Syy Sxy t}
    (hstep : IsElasticSemiDiscreteStep2D (Matrix.diagonal wVx) (Matrix.diagonal wVy)
      (Matrix.diagonal wNorm) (Matrix.diagonal wSxy) ρVx ρVy S_norm S_shear
      DSxyX DVxX DVyX DSxxX DSxyY DVxY DVyY DSyyY Vx Vy Sxx Syy Sxy t) :
    HasDerivAt (fun τ ↦ discreteElasticEnergy2D (Matrix.diagonal wVx) (Matrix.diagonal wVy)
        (Matrix.diagonal wNorm) (Matrix.diagonal wSxy) ρVx ρVy S_norm S_shear
        (Vx τ) (Vy τ) (Sxx τ) (Syy τ) (Sxy τ))
      (dotProduct (Vx t) ((Matrix.diagonal wVx * DSxxX + (Matrix.diagonal wNorm * DVxX)ᵀ).mulVec
          (Sxx t)) + dotProduct (Vy t) ((Matrix.diagonal wVy * DSxyX +
          (Matrix.diagonal wSxy * DVyX)ᵀ).mulVec (Sxy t)) + dotProduct (Vy t)
          ((Matrix.diagonal wVy * DSyyY + (Matrix.diagonal wNorm * DVyY)ᵀ).mulVec (Syy t)) +
        dotProduct (Vx t) ((Matrix.diagonal wVx * DSxyY + (Matrix.diagonal wSxy * DVxY)ᵀ).mulVec
          (Sxy t))) t := by
  obtain ⟨dVx, dVy, dSxx, dSyy, dSxy, hVx, hVy, hSxx, hSyy, hSxy,
    heqVx, heqVy, heqSxx, heqSxy, heqSyy⟩ := hstep
  refine (((((hasDerivAt_dot_diag wVx ρVx hVx hVx).const_mul (1 / 2 : ℝ)).add
    ((hasDerivAt_dot_diag wVy ρVy hVy hVy).const_mul (1 / 2 : ℝ))).add
    (((((hasDerivAt_dot_diag wNorm _ hSxx hSxx).add (hasDerivAt_dot_diag wNorm _ hSxx hSyy)).add
      (hasDerivAt_dot_diag wNorm _ hSyy hSxx)).add
      (hasDerivAt_dot_diag wNorm _ hSyy hSyy)).const_mul (1 / 2 : ℝ))).add
    ((hasDerivAt_dot_diag wSxy (fun q ↦ 4 * (S_shear q).val 0 1 0 1) hSxy hSxy).const_mul
      (1 / 2 : ℝ))).congr_deriv ?_
  have hd10 : (fun p ↦ (S_norm p).val 1 1 0 0) = fun p ↦ (S_norm p).val 0 0 1 1 :=
    funext fun p ↦ (S_norm p).symm_major 1 1 0 0
  have hsh_eq : (Matrix.diagonal wSxy *
      Matrix.diagonal fun q ↦ 4 * (S_shear q).val 0 1 0 1).mulVec dSxy = (2 : ℝ) •
        ((Matrix.diagonal wSxy * Matrix.diagonal fun q ↦ 2 * (S_shear q).val 0 1 0 1).mulVec
          dSxy) := funext fun q ↦ by
    simp only [Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hd10] at heqSyy ⊢
  rw [eq_sub_of_add_eq heqSxx, eq_sub_of_add_eq heqSyy, heqVx, heqVy, hsh_eq, heqSxy, smul_smul]
  simp only [dotProduct_sub, dotProduct_smul, dotProduct_add, Matrix.add_mulVec, smul_eq_mul,
    dotProduct_mulVec_transpose_comm (Matrix.diagonal wNorm * DVxX),
    dotProduct_mulVec_transpose_comm (Matrix.diagonal wNorm * DVyY),
    dotProduct_mulVec_transpose_comm (Matrix.diagonal wSxy * DVyX),
    dotProduct_mulVec_transpose_comm (Matrix.diagonal wSxy * DVxY)]; ring
end DiagonalEnergy
private lemma diag_kronecker_diag {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    Matrix.diagonal a ⊗ₖ Matrix.diagonal b = Matrix.diagonal fun p ↦ a p.1 * b p.2 :=
  Matrix.diagonal_kronecker_diagonal a b

section KroneckerEnergy
variable {Mx Nx My Ny : ℕ} {DNxN DNxM : Matrix (Fin Mx) (Fin Nx) ℝ}
  {DMxN DMxM : Matrix (Fin Nx) (Fin Mx) ℝ} {DNyN DNyM : Matrix (Fin My) (Fin Ny) ℝ}
  {DMyN DMyM : Matrix (Fin Ny) (Fin My) ℝ} {INx : Matrix (Fin Nx) (Fin Nx) ℝ}
  {INy : Matrix (Fin Ny) (Fin Ny) ℝ} {ρVx : Fin Nx × Fin My → ℝ} {ρVy : Fin Mx × Fin Ny → ℝ}
  {S_norm : Fin Mx × Fin My → Compliance2D} {S_shear : Fin Nx × Fin Ny → Compliance2D}
  {Vx : ℝ → Fin Nx × Fin My → ℝ} {Vy : ℝ → Fin Mx × Fin Ny → ℝ}
  {Sxx Syy : ℝ → Fin Mx × Fin My → ℝ} {Sxy : ℝ → Fin Nx × Fin Ny → ℝ}
/-- Four-bracket 1D Kronecker expansion of `dE/dt` on diagonal 1D norm matrices. -/
theorem hasDerivAt_discreteElasticEnergy2D_kronecker {wMxN wMxM : Fin Mx → ℝ}
    {wNxN wNxM : Fin Nx → ℝ} {wMyN wMyM : Fin My → ℝ} {wNyN wNyM : Fin Ny → ℝ}
    (hINx : (Matrix.diagonal wNxM * INx).IsSymm) (hINy : (Matrix.diagonal wNyM * INy).IsSymm)
    {t : ℝ} :
    let opxN := diagElasticOps wMxN wNxN DNxN DMxN; let opxM := diagElasticOps wMxM wNxM DNxM DMxM
    let opyN := diagElasticOps wMyN wNyN DNyN DMyN; let opyM := diagElasticOps wMyM wNyM DNyM DMyM
    IsElasticStep2DOps opxN opxM opyN opyM INx INy ρVx ρVy S_norm S_shear Vx Vy Sxx Syy Sxy t →
    HasDerivAt (fun τ ↦ discreteElasticEnergy2DOps opxN opxM opyN opyM ρVx ρVy S_norm S_shear
        (Vx τ) (Vy τ) (Sxx τ) (Syy τ) (Sxy τ))
      (dotProduct (Vx t) (((Matrix.diagonal wNxM * DMxM) ⊗ₖ Matrix.diagonal wMyN +
          (Matrix.diagonal wMxM * DNxM)ᵀ ⊗ₖ Matrix.diagonal wMyM).mulVec (Sxx t)) +
        dotProduct (Sxy t) (((Matrix.diagonal wNxN * DMxN) ⊗ₖ (Matrix.diagonal wNyN * INy) +
          (Matrix.diagonal wMxN * DNxN)ᵀ ⊗ₖ (Matrix.diagonal wNyM * INy)).mulVec (Vy t)) +
        dotProduct (Vy t) ((Matrix.diagonal wMxN ⊗ₖ (Matrix.diagonal wNyM * DMyM) +
          Matrix.diagonal wMxM ⊗ₖ (Matrix.diagonal wMyM * DNyM)ᵀ).mulVec (Syy t)) +
        dotProduct (Sxy t) (((Matrix.diagonal wNxN * INx) ⊗ₖ (Matrix.diagonal wNyN * DMyN) +
          (Matrix.diagonal wNxM * INx) ⊗ₖ (Matrix.diagonal wMyN * DNyN)ᵀ).mulVec (Vx t))) t := by
  intro opxN opxM opyN opyM hstep
  have hAVx : elasticNormVx opxM opyN = _ := diag_kronecker_diag wNxM wMyN
  have hAVy : elasticNormVy opxN opyM = _ := diag_kronecker_diag wMxN wNyM
  have hANorm : elasticNormNormal opxM opyM = _ := diag_kronecker_diag wMxM wMyM
  have hASxy : elasticNormSxy opxN opyN = _ := diag_kronecker_diag wNxN wNyN
  unfold discreteElasticEnergy2DOps; unfold IsElasticStep2DOps IsElasticStep2DWithNorm at hstep
  rw [hAVx, hAVy, hANorm, hASxy] at hstep ⊢
  refine (hasDerivAt_discreteElasticEnergy2D hstep).congr_deriv ?_
  rw [← hAVx, ← hAVy, ← hANorm, ← hASxy,
    dotProduct_mulVec_transpose_comm (elasticNormVy opxN opyM * elasticDiffSxyX opxN INy + _),
    Matrix.transpose_add, Matrix.transpose_transpose, add_comm ((elasticNormVy _ _ * _)ᵀ),
    dotProduct_mulVec_transpose_comm (elasticNormVx opxM opyN * elasticDiffSxyY INx opyN + _),
    Matrix.transpose_add, Matrix.transpose_transpose, add_comm ((elasticNormVx _ _ * _)ᵀ)]
  simp only [opxN, opxM, opyN, opyM, diagElasticOps, elasticNormVx, elasticNormVy,
    elasticNormNormal, elasticNormSxy, elasticDiffSxxX, elasticDiffVxX, elasticDiffSxyX,
    elasticDiffVyX, elasticDiffSyyY, elasticDiffVyY, elasticDiffSxyY, elasticDiffVxY,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  simp only [transpose_kronecker, Matrix.diagonal_transpose, hINx.eq, hINy.eq]
/-- Repaired shared-norm conservation theorem when both `N`-grid and `M`-grid norms coincide. -/
theorem discreteElasticEnergy2D_conserved_shared_norms {wMx : Fin Mx → ℝ} {wNx : Fin Nx → ℝ}
    {wMy : Fin My → ℝ} {wNy : Fin Ny → ℝ} (hINx : (Matrix.diagonal wNx * INx).IsSymm)
    (hINy : (Matrix.diagonal wNy * INy).IsSymm)
    (hQxN : sbpQ (Matrix.diagonal wMx) (Matrix.diagonal wNx) DNxN DMxN = 0)
    (hQxM : sbpQ (Matrix.diagonal wMx) (Matrix.diagonal wNx) DNxM DMxM = 0)
    (hQyN : sbpQ (Matrix.diagonal wMy) (Matrix.diagonal wNy) DNyN DMyN = 0)
    (hQyM : sbpQ (Matrix.diagonal wMy) (Matrix.diagonal wNy) DNyM DMyM = 0) :
    let opxN := diagElasticOps wMx wNx DNxN DMxN; let opxM := diagElasticOps wMx wNx DNxM DMxM
    let opyN := diagElasticOps wMy wNy DNyN DMyN; let opyM := diagElasticOps wMy wNy DNyM DMyM
    let Efun := fun τ ↦ discreteElasticEnergy2DOps opxN opxM opyN opyM ρVx ρVy S_norm S_shear
      (Vx τ) (Vy τ) (Sxx τ) (Syy τ) (Sxy τ)
    (∀ t : ℝ, IsElasticStep2DOps opxN opxM opyN opyM INx INy ρVx ρVy S_norm S_shear
      Vx Vy Sxx Syy Sxy t) → (∀ t : ℝ, HasDerivAt Efun 0 t) ∧ ∀ t₁ t₂ : ℝ, Efun t₁ = Efun t₂ := by
  intro opxN opxM opyN opyM Efun hstep; have hd : ∀ t : ℝ, HasDerivAt Efun 0 t := fun t ↦
    (hasDerivAt_discreteElasticEnergy2D_kronecker hINx hINy (hstep t)).congr_deriv (by
      rw [← Matrix.add_kronecker, ← sbpQ_def, hQxM, Matrix.zero_kronecker,
        ← Matrix.add_kronecker, ← sbpQ_def, hQxN, Matrix.zero_kronecker,
        ← Matrix.kronecker_add, ← sbpQ_def, hQyM, Matrix.kronecker_zero,
        ← Matrix.kronecker_add, ← sbpQ_def, hQyN, Matrix.kronecker_zero]; simp)
  exact ⟨hd, is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv)⟩
end KroneckerEnergy
/-! ### Part 3: Source Discrepancy Counterexample -/
/-- Rescaled `𝕄`-set 1D SBP quadruple on `Fin 7` and `Fin 8` sharing `AN` with `sbpQ = 0`. -/
noncomputable def errataScaledOpsM : Elastic1DOperators 7 8 :=
  ⟨Matrix.diagonal fun l ↦ 2 * extrapWeightM 7 1 l, extrapNormN 7 1,
    (1 / 2 : ℝ) • extrapDiffN 7 1, intertwinedDiffM 7 1⟩
/-- Positive diagonal weights, shared `N`-grid norms, and `sbpQ = 0` for `errataScaledOpsM`. -/
theorem errataScaledOpsM_sbp_and_equal_N_norms :
    (∀ l : Fin 7, 0 < 2 * extrapWeightM 7 1 l) ∧
      (intertwinedOpsN 7 1).AN = (intertwinedOpsM 7 1).AN ∧
      (intertwinedOpsN 7 1).AN = errataScaledOpsM.AN ∧
      sbpQ (intertwinedOpsN 7 1).AM (intertwinedOpsN 7 1).AN
        (intertwinedOpsN 7 1).DN (intertwinedOpsN 7 1).DM = 0 ∧
      sbpQ (intertwinedOpsM 7 1).AM (intertwinedOpsM 7 1).AN
        (intertwinedOpsM 7 1).DN (intertwinedOpsM 7 1).DM = 0 ∧
      sbpQ errataScaledOpsM.AM errataScaledOpsM.AN errataScaledOpsM.DN errataScaledOpsM.DM = 0 := by
  refine ⟨fun l ↦ mul_pos zero_lt_two (extrapWeightM_pos zero_lt_one l), rfl, rfl,
    sbpQ_intertwined_strong_eq_zero (by decide) one_ne_zero,
    sbpQ_intertwined_eq_zero (by decide) one_ne_zero, ?_⟩
  have hAM_DN : errataScaledOpsM.AM * errataScaledOpsM.DN = extrapNormM 7 1 * extrapDiffN 7 1 := by
    ext k j; simp only [errataScaledOpsM, extrapNormM_def, Matrix.diagonal_mul, Matrix.smul_apply,
      smul_eq_mul]; ring
  change sbpQ errataScaledOpsM.AM (extrapNormN 7 1) errataScaledOpsM.DN (intertwinedDiffM 7 1) = 0
  rw [sbpQ_def, hAM_DN, ← sbpQ_def]; exact sbpQ_intertwined_eq_zero (by decide) one_ne_zero
private lemma single_dot_mulVec_single {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (B : Matrix α β ℝ) (i : α) (j : β) :
    dotProduct (Pi.single i 1) (B.mulVec (Pi.single j 1)) = B i j := by
  rw [Matrix.mulVec_single_one, dotProduct, Fintype.sum_eq_single i]
  · simp [Matrix.col_apply]
  · intro x hx; simp [Pi.single_eq_of_ne hx]
private lemma not_const_of_deriv_ne_zero {f : ℝ → ℝ} {c : ℝ} (hd : HasDerivAt f c 0) (hc : c ≠ 0) :
    ∃ t : ℝ, f t ≠ f 0 := by
  by_contra h; push Not at h; have hfn : (fun _ : ℝ ↦ f 0) = f := funext fun t ↦ (h t).symm
  exact hc ((hd.unique (hfn ▸ hasDerivAt_const (0 : ℝ) (f 0))).symm ▸ rfl)
/-- Counterexample on `Mx = My = 7`, `Nx = Ny = 8` showing energy drift under both normal-stress
norms (`dE/dt|_{t=0} = -1027/864` and `1027/1728`) when only `N`-grid norm matrices are shared. -/
theorem errata_elasticEnergy_not_conserved :
    let opxN := intertwinedOpsN 7 1; let opxM := intertwinedOpsM 7 1
    let S₀ := isotropicCompliance2D 1 1
    let Enorm := discreteElasticEnergy2DOps opxN opxM opxN errataScaledOpsM
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ S₀) (fun _ ↦ S₀)
    let Eprint := discreteElasticEnergy2D (elasticNormVx opxM opxN)
      (elasticNormVy opxN errataScaledOpsM) (elasticNormNormalPrinted opxM opxN)
      (elasticNormSxy opxN opxN) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ S₀) (fun _ ↦ S₀)
    ∃ Vx Vy Sxx Syy Sxy, (∀ t, IsElasticStep2DOps opxN opxM opxN errataScaledOpsM 1 1
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ S₀) (fun _ ↦ S₀) Vx Vy Sxx Syy Sxy t) ∧
      (∀ t, IsElasticStep2DWithNorm opxN opxM opxN errataScaledOpsM
        (elasticNormNormalPrinted opxM opxN) 1 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ S₀) (fun _ ↦ S₀)
        Vx Vy Sxx Syy Sxy t) ∧
      HasDerivAt (fun τ ↦ Enorm (Vx τ) (Vy τ) (Sxx τ) (Syy τ) (Sxy τ)) (-(1027 / 864 : ℝ)) 0 ∧
      (∃ t, Enorm (Vx t) (Vy t) (Sxx t) (Syy t) (Sxy t) ≠
        Enorm (Vx 0) (Vy 0) (Sxx 0) (Syy 0) (Sxy 0)) ∧
      HasDerivAt (fun τ ↦ Eprint (Vx τ) (Vy τ) (Sxx τ) (Syy τ) (Sxy τ)) (1027 / 1728 : ℝ) 0 ∧
      ∃ t, Eprint (Vx t) (Vy t) (Sxx t) (Syy t) (Sxy t) ≠
        Eprint (Vx 0) (Vy 0) (Sxx 0) (Syy 0) (Sxy 0) := by
  intro opxN opxM S₀ Enorm Eprint
  have hwM : extrapWeightM 7 1 0 = 13 / 12 := by rw [extrapWeightM_apply]; norm_num
  have hwN : extrapWeightN 7 1 0 = 7 / 18 := by rw [extrapWeightN_apply]; norm_num
  have hDM : intertwinedDiffM 7 1 0 0 = 79 / 28 := by rw [intertwinedDiffM_row0 7 1 rfl 0]; norm_num
  have hQ0 := congr_fun (congr_fun (sbpQ_intertwined_eq_zero (M := 7) (by decide) one_ne_zero) 0) 0
  rw [extrapNormM_def, extrapNormN_def, sbpQ_diagonal_apply, Matrix.zero_apply,
    hwM, hwN, hDM] at hQ0; have hDN : extrapDiffN 7 1 0 0 = -(79 / 78) := by linarith
  have hS₀ := isotropicCompliance2D_isPosDef (lam := 1) zero_lt_one (by norm_num)
  obtain ⟨Vx, Vy, Sxx, Syy, Sxy, hVx0, hVy0, hSxx0, hSyy0, hSxy0, hsol⟩ :=
    exists_global_elasticStep2D opxN opxM opxN errataScaledOpsM 1 1 (fun _ ↦ zero_lt_one)
      (fun _ ↦ zero_lt_one) (fun _ ↦ hS₀) (fun _ ↦ hS₀) (Pi.single (0, 0) 1) (Pi.single (0, 0) 1)
      (Pi.single (0, 0) 1) (Pi.single (0, 0) 1) 0
  have hd_w (wMy : Fin 7 → ℝ) : HasDerivAt (fun τ ↦ discreteElasticEnergy2D
      (elasticNormVx opxM opxN) (elasticNormVy opxN errataScaledOpsM)
      (opxM.AM ⊗ₖ Matrix.diagonal wMy) (elasticNormSxy opxN opxN) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ S₀) (fun _ ↦ S₀) (Vx τ) (Vy τ) (Sxx τ) (Syy τ) (Sxy τ))
      (1027 / 432 + (13 / 12) * wMy 0 * (-(79 / 78)) * (3 / 2)) 0 := by
    have hAVx : elasticNormVx opxM opxN = _ := diag_kronecker_diag _ _
    have hAVy : elasticNormVy opxN errataScaledOpsM = _ := diag_kronecker_diag _ _
    have hAN : opxM.AM ⊗ₖ Matrix.diagonal wMy = _ := diag_kronecker_diag _ _
    have hASxy : elasticNormSxy opxN opxN = _ := diag_kronecker_diag _ _
    have hs := hsol 0 (opxM.AM ⊗ₖ Matrix.diagonal wMy); unfold IsElasticStep2DWithNorm at hs
    rw [hAVx, hAVy, hAN, hASxy] at hs; have hd := hasDerivAt_discreteElasticEnergy2D hs
    rw [← hAVx, ← hAVy, ← hAN, ← hASxy] at hd; refine hd.congr_deriv ?_
    rw [hVx0, hVy0, hSxx0, hSyy0, hSxy0, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero,
      dotProduct_zero, add_zero, add_zero, single_dot_mulVec_single, single_dot_mulVec_single]
    simp only [opxM, opxN, intertwinedOpsM, intertwinedOpsN, errataScaledOpsM, elasticNormVx,
      elasticNormVy, elasticDiffSxxX, elasticDiffVxX, elasticDiffSyyY, elasticDiffVyY,
      extrapNormM_def, extrapNormN_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      transpose_kronecker, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
      Matrix.diagonal_mul, Matrix.diagonal_transpose, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      smul_eq_mul, hwM, hwN, hDM, hDN]; ring
  have hdN' : HasDerivAt (fun τ ↦ Enorm (Vx τ) (Vy τ) (Sxx τ) (Syy τ) (Sxy τ))
      (-(1027 / 864 : ℝ)) 0 := (hd_w _).congr_deriv (by simp only [hwM]; norm_num)
  have hdP' : HasDerivAt (fun τ ↦ Eprint (Vx τ) (Vy τ) (Sxx τ) (Syy τ) (Sxy τ))
      (1027 / 1728 : ℝ) 0 := (hd_w _).congr_deriv (by simp only [hwM]; norm_num)
  exact ⟨Vx, Vy, Sxx, Syy, Sxy, fun t ↦ hsol t _, fun t ↦ hsol t _, hdN',
    not_const_of_deriv_ne_zero hdN' (by norm_num), hdP',
    not_const_of_deriv_ne_zero hdP' (by norm_num)⟩
/-! ### Part 4: Concrete Instantiation on `IntertwinedSBP` and `isotropicCompliance2D` -/
/-- Boundary node predicate on the 2D shear-stress grid `Fin (Mx + 1) × Fin (My + 1)`. -/
def IsElasticShearBoundaryNode {Mx My : ℕ} (q : Fin (Mx + 1) × Fin (My + 1)) : Prop :=
  q.1.1 = 0 ∨ q.1.1 = Mx ∨ q.2.1 = 0 ∨ q.2.1 = My
/-- Coordinate characterization of boundary nodes on `Fin (Mx + 1) × Fin (My + 1)`. -/
theorem isElasticShearBoundaryNode_mk_iff {Mx My : ℕ} (i) (j) :
    IsElasticShearBoundaryNode (Mx := Mx) (My := My) (i, j) ↔
      i.1 = 0 ∨ i.1 = Mx ∨ j.1 = 0 ∨ j.1 = My := Iff.rfl
/-- Discrete 2D elastic energy specialized to the concrete intertwined 1D SBP operators. -/
noncomputable abbrev intertwinedElasticEnergy2D (Mx My : ℕ) (dx dy : ℝ) :=
  discreteElasticEnergy2DOps (intertwinedOpsN Mx dx) (intertwinedOpsM Mx dx)
    (intertwinedOpsN My dy) (intertwinedOpsM My dy)
/-- Semi-discrete 2D elastic step specialized to the concrete intertwined 1D SBP operators. -/
abbrev IsIntertwinedElasticStep2D (Mx My : ℕ) (dx dy : ℝ) :=
  IsElasticStep2DOps (intertwinedOpsN Mx dx) (intertwinedOpsM Mx dx)
    (intertwinedOpsN My dy) (intertwinedOpsM My dy)
section IntertwinedConservation
variable {Mx My : ℕ} {dx dy : ℝ} {ρVx : Fin (Mx + 1) × Fin My → ℝ}
  {ρVy : Fin Mx × Fin (My + 1) → ℝ} {S_norm : Fin Mx × Fin My → Compliance2D}
  {S_shear : Fin (Mx + 1) × Fin (My + 1) → Compliance2D} {Vx : ℝ → Fin (Mx + 1) × Fin My → ℝ}
  {Vy : ℝ → Fin Mx × Fin (My + 1) → ℝ} {Sxx Syy : ℝ → Fin Mx × Fin My → ℝ}
  {Sxy : ℝ → Fin (Mx + 1) × Fin (My + 1) → ℝ}
/-- Exact discrete energy conservation for concrete intertwined operators with `INx = INy = 1`. -/
theorem discreteElasticEnergy2D_conserved_intertwined_one (hMx : 7 ≤ Mx) (hMy : 7 ≤ My)
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (hstep : ∀ t : ℝ, IsIntertwinedElasticStep2D Mx My dx dy 1 1
      ρVx ρVy S_norm S_shear Vx Vy Sxx Syy Sxy t) (t₁ t₂ : ℝ) :
    intertwinedElasticEnergy2D Mx My dx dy ρVx ρVy S_norm S_shear
        (Vx t₁) (Vy t₁) (Sxx t₁) (Syy t₁) (Sxy t₁) =
      intertwinedElasticEnergy2D Mx My dx dy ρVx ρVy S_norm S_shear
        (Vx t₂) (Vy t₂) (Sxx t₂) (Syy t₂) (Sxy t₂) :=
  (discreteElasticEnergy2D_conserved_shared_norms
    (by rw [Matrix.mul_one]; exact Matrix.isSymm_diagonal _)
    (by rw [Matrix.mul_one]; exact Matrix.isSymm_diagonal _)
    (sbpQ_intertwined_strong_eq_zero hMx hdx) (sbpQ_intertwined_eq_zero hMx hdx)
    (sbpQ_intertwined_strong_eq_zero hMy hdy) (sbpQ_intertwined_eq_zero hMy hdy) hstep).2 t₁ t₂
/-- Exact discrete energy conservation for strong intertwined operators with `zeroBoundaryDiag`. -/
theorem discreteElasticEnergy2D_conserved_intertwined_strong (hMx : 7 ≤ Mx) (hMy : 7 ≤ My)
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (hstep : ∀ t : ℝ, IsIntertwinedElasticStep2D Mx My dx dy
      (zeroBoundaryDiag (Mx + 1)) (zeroBoundaryDiag (My + 1)) ρVx ρVy S_norm S_shear
      Vx Vy Sxx Syy Sxy t) (t₁ t₂ : ℝ) :
    intertwinedElasticEnergy2D Mx My dx dy ρVx ρVy S_norm S_shear
        (Vx t₁) (Vy t₁) (Sxx t₁) (Syy t₁) (Sxy t₁) =
      intertwinedElasticEnergy2D Mx My dx dy ρVx ρVy S_norm S_shear
        (Vx t₂) (Vy t₂) (Sxx t₂) (Syy t₂) (Sxy t₂) :=
  (discreteElasticEnergy2D_conserved_shared_norms
    (by rw [zeroBoundaryDiag_def, Matrix.diagonal_mul_diagonal]; exact Matrix.isSymm_diagonal _)
    (by rw [zeroBoundaryDiag_def, Matrix.diagonal_mul_diagonal]; exact Matrix.isSymm_diagonal _)
    (sbpQ_intertwined_strong_eq_zero hMx hdx) (sbpQ_intertwined_eq_zero hMx hdx)
    (sbpQ_intertwined_strong_eq_zero hMy hdy) (sbpQ_intertwined_eq_zero hMy hdy) hstep).2 t₁ t₂
/-- Exact preservation of `Sxy = 0` on all four boundary edges under strong intertwined SBP. -/
theorem intertwined_preserves_boundary_sxy (hdx : 0 < dx) (hdy : 0 < dy)
    (hS_shear : ∀ q, (S_shear q).IsPosDef) (hstep : ∀ t : ℝ, IsIntertwinedElasticStep2D Mx My dx dy
      (zeroBoundaryDiag (Mx + 1)) (zeroBoundaryDiag (My + 1)) ρVx ρVy S_norm S_shear
      Vx Vy Sxx Syy Sxy t) {q : Fin (Mx + 1) × Fin (My + 1)} (hq : IsElasticShearBoundaryNode q)
    (hq0 : Sxy 0 q = 0) (t : ℝ) : Sxy t q = 0 := by
  have hd_zero : ∀ τ : ℝ, HasDerivAt (Sxy · q) 0 τ := fun τ ↦ by
    obtain ⟨_, _, _, _, dSxy, _, _, _, _, hSxy, _, _, _, heqSxy, _⟩ := hstep τ
    have hsh := (compliance2D_posDef_invariants (hS_shear q)).1; have hq_eq := congr_fun heqSxy q
    have hASxy := diag_kronecker_diag (extrapWeightN Mx dx) (extrapWeightN My dy)
    dsimp only [elasticNormSxy, intertwinedOpsN_AN, extrapNormN_def] at hq_eq
    rw [hASxy, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply, Pi.add_apply,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
      Matrix.mulVec_diagonal, smul_eq_mul] at hq_eq
    have hw := mul_pos (extrapWeightN_pos hdx q.1) (extrapWeightN_pos hdy q.2)
    have hrhs : (elasticDiffVyX (intertwinedOpsN Mx dx) (zeroBoundaryDiag (My + 1))).mulVec
          (Vy τ) q = 0 ∧
        (elasticDiffVxY (zeroBoundaryDiag (Mx + 1)) (intertwinedOpsN My dy)).mulVec
          (Vx τ) q = 0 := by
      constructor <;> simp only [elasticDiffVyX, elasticDiffVxY, intertwinedOpsN_DM, Matrix.mulVec,
        dotProduct] <;> refine Finset.sum_eq_zero fun _ _ ↦ ?_ <;>
        simp only [Matrix.kroneckerMap_apply, zeroBoundaryRows_apply, zeroBoundaryDiag_apply,
          Nat.add_sub_cancel] <;> (rcases hq with h | h | h | h <;> simp [h])
    rw [hrhs.1, hrhs.2, mul_zero, add_zero, mul_zero] at hq_eq
    exact ((mul_eq_zero.mp hq_eq).resolve_left (by positivity)) ▸ hSxy q
  exact (is_const_of_deriv_eq_zero (fun τ ↦ (hd_zero τ).differentiableAt)
    (fun τ ↦ (hd_zero τ).deriv) t 0).trans hq0
end IntertwinedConservation
private lemma single_one_ne_zero {α} [DecidableEq α] (a : α) : (Pi.single a (1 : ℝ) : α → ℝ) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun h a)
/-- Non-vacuity witness on `Mx, My ≥ 7`, `dx, dy > 0`, and `isotropicCompliance2D`. -/
theorem exists_nontrivial_intertwined_elastic_solution {Mx My : ℕ} (hMx : 7 ≤ Mx) (hMy : 7 ≤ My)
    {dx dy lam mu : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (hmu : 0 < mu) (hlam : 0 < lam + mu) :
    let S₀ := isotropicCompliance2D lam mu
    let E := intertwinedElasticEnergy2D Mx My dx dy (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ S₀)
      (fun _ ↦ S₀)
    ∃ Vx Vy Sxx Syy Sxy, Vx 0 ≠ 0 ∧ Vy 0 ≠ 0 ∧ Sxx 0 ≠ 0 ∧ Syy 0 ≠ 0 ∧ Sxy 0 ≠ 0 ∧
      (∀ t : ℝ, IsIntertwinedElasticStep2D Mx My dx dy (zeroBoundaryDiag (Mx + 1))
        (zeroBoundaryDiag (My + 1)) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ S₀) (fun _ ↦ S₀)
        Vx Vy Sxx Syy Sxy t) ∧ (∀ t : ℝ, ∀ q, IsElasticShearBoundaryNode q → Sxy t q = 0) ∧
      ∀ t : ℝ, E (Vx t) (Vy t) (Sxx t) (Syy t) (Sxy t) =
          E (Vx 0) (Vy 0) (Sxx 0) (Syy 0) (Sxy 0) ∧
        0 < E (Vx t) (Vy t) (Sxx t) (Syy t) (Sxy t) := by
  intro S₀ E; have hS₀ := isotropicCompliance2D_isPosDef hmu hlam
  obtain ⟨Vx, Vy, Sxx, Syy, Sxy, hVx0, hVy0, hSxx0, hSyy0, hSxy0, hsol⟩ :=
    exists_global_elasticStep2D (intertwinedOpsN Mx dx) (intertwinedOpsM Mx dx)
      (intertwinedOpsN My dy) (intertwinedOpsM My dy) (zeroBoundaryDiag (Mx + 1))
      (zeroBoundaryDiag (My + 1)) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ ↦ hS₀)
      (fun _ ↦ hS₀) (Pi.single (⟨0, by omega⟩, ⟨0, by omega⟩) 1)
      (Pi.single (⟨0, by omega⟩, ⟨0, by omega⟩) 1) (Pi.single (⟨0, by omega⟩, ⟨0, by omega⟩) 1)
      (Pi.single (⟨0, by omega⟩, ⟨0, by omega⟩) 1) (Pi.single (⟨1, by omega⟩, ⟨1, by omega⟩) 1)
  have hstep := fun t ↦ hsol t (elasticNormNormal (intertwinedOpsM Mx dx) (intertwinedOpsM My dy))
  have hVx_ne : Vx 0 ≠ 0 := hVx0.symm ▸ single_one_ne_zero _
  have hbc0 : ∀ q, IsElasticShearBoundaryNode q → Sxy 0 q = 0 := fun q hq ↦ by
    rw [hSxy0]; refine Pi.single_eq_of_ne (fun heq ↦ ?_) 1
    rw [heq] at hq; simp only [isElasticShearBoundaryNode_mk_iff] at hq; omega
  have hE0_pos : 0 < E (Vx 0) (Vy 0) (Sxx 0) (Syy 0) (Sxy 0) := by
    dsimp only [E, intertwinedElasticEnergy2D, discreteElasticEnergy2DOps, elasticNormVx,
      elasticNormVy, elasticNormNormal, elasticNormSxy, intertwinedOpsM, intertwinedOpsN,
      extrapNormM_def, extrapNormN_def]
    rw [diag_kronecker_diag, diag_kronecker_diag, diag_kronecker_diag, diag_kronecker_diag]
    exact discreteElasticEnergy2D_diagonal_pos
      (fun p ↦ mul_pos (extrapWeightN_pos hdx p.1) (extrapWeightM_pos hdy p.2))
      (fun p ↦ mul_pos (extrapWeightM_pos hdx p.1) (extrapWeightN_pos hdy p.2))
      (fun p ↦ mul_pos (extrapWeightM_pos hdx p.1) (extrapWeightM_pos hdy p.2))
      (fun q ↦ mul_pos (extrapWeightN_pos hdx q.1) (extrapWeightN_pos hdy q.2))
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ ↦ hS₀) (fun _ ↦ hS₀) (Or.inl hVx_ne)
  refine ⟨Vx, Vy, Sxx, Syy, Sxy, hVx_ne, hVy0.symm ▸ single_one_ne_zero _,
    hSxx0.symm ▸ single_one_ne_zero _, hSyy0.symm ▸ single_one_ne_zero _,
    hSxy0.symm ▸ single_one_ne_zero _, hstep, fun t q hq ↦ intertwined_preserves_boundary_sxy
      hdx hdy (fun _ ↦ hS₀) hstep hq (hbc0 q hq) t, fun t ↦ ?_⟩
  have hcons := discreteElasticEnergy2D_conserved_intertwined_strong hMx hMy hdx.ne' hdy.ne'
    hstep t 0; dsimp only [E]; exact ⟨hcons, hcons ▸ hE0_pos⟩
end Papers.arxiv_2209_00713
