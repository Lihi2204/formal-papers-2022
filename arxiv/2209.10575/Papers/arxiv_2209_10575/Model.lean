module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Aravkin, James Burke, Aleksei
   Sholokhov, Peng Zheng, "Analysis of Relaxation Methods for Feature Selection in Mixed Effects
   Models", arXiv:2209.10575 (v2), https://arxiv.org/abs/2209.10575. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Linear Mixed-Effects Model, Marginal Log-Likelihood, and Spectral Bounds

Core model definitions, structural positivity and continuity properties, extended-real regularized
objective, and Rayleigh-quotient spectral lower bounds for linear mixed-effects (LME) models
(Aravkin, Burke, Sholokhov, and Zheng, arXiv:2209.10575v2).

## Main declarations

- `Papers.«arxiv-2209.10575».omegaMat`, `Papers.«arxiv-2209.10575».omegaMat_def`,
  `Papers.«arxiv-2209.10575».omegaMat_transpose`, `Papers.«arxiv-2209.10575».omegaMat_isSymm`,
  `Papers.«arxiv-2209.10575».posSemidef_omegaMat`, `Papers.«arxiv-2209.10575».posDef_omegaMat`,
  `Papers.«arxiv-2209.10575».continuous_omegaMat`: groupwise marginal covariance matrix
  $\Omega_i(\Gamma) = Z_i \Gamma Z_i^T + \Lambda_i$.
- `Papers.«arxiv-2209.10575».omegaDiag`, `Papers.«arxiv-2209.10575».omegaDiag_def`,
  `Papers.«arxiv-2209.10575».posDef_omegaDiag`, `Papers.«arxiv-2209.10575».continuous_omegaDiag`:
  diagonal random-effects specialization $\Omega_i(\mathrm{Diag}(\gamma))$.
- `Papers.«arxiv-2209.10575».blockOmega`, `Papers.«arxiv-2209.10575».blockOmega_def`,
  `Papers.«arxiv-2209.10575».blockOmegaDiag`, `Papers.«arxiv-2209.10575».blockOmegaDiag_def`,
  `Papers.«arxiv-2209.10575».posDef_blockOmega`,
  `Papers.«arxiv-2209.10575».posDef_blockOmegaDiag`,
  `Papers.«arxiv-2209.10575».continuous_blockOmega`: full block-diagonal covariance matrix
  $\Omega(\Gamma)$ across $m$ groups.
- `Papers.«arxiv-2209.10575».residualVec`, `Papers.«arxiv-2209.10575».residualVec_def`,
  `Papers.«arxiv-2209.10575».residualVec_apply`,
  `Papers.«arxiv-2209.10575».continuous_residualVec`: stacked residual vector
  $r(\beta) = X\beta - Y$.
- `Papers.«arxiv-2209.10575».lmeNegLogLik`, `Papers.«arxiv-2209.10575».lmeNegLogLik_def`,
  `Papers.«arxiv-2209.10575».lmeDiagNegLogLik`, `Papers.«arxiv-2209.10575».lmeDiagNegLogLik_def`,
  `Papers.«arxiv-2209.10575».lmeNegLogLik_eq_sum_residual`,
  `Papers.«arxiv-2209.10575».lmeNegLogLik_eq_block`,
  `Papers.«arxiv-2209.10575».continuousOn_lmeNegLogLik`,
  `Papers.«arxiv-2209.10575».continuousOn_lmeDiagNegLogLik`: marginalized negative log-likelihood
  functions $\mathcal{L}_{ML}(\beta, \Gamma)$ and $\mathcal{L}(\beta, \gamma)$.
- `Papers.«arxiv-2209.10575».nonnegCone`, `Papers.«arxiv-2209.10575».nonnegCone_def`,
  `Papers.«arxiv-2209.10575».mem_nonnegCone_iff`, `Papers.«arxiv-2209.10575».convex_nonnegCone`,
  `Papers.«arxiv-2209.10575».isClosed_nonnegCone`, `Papers.«arxiv-2209.10575».regularizedLmeObj`,
  `Papers.«arxiv-2209.10575».regularizedLmeObj_def`: feasible cone $\mathbb{R}^p \times
  \mathbb{R}_+^q$ and extended-real regularized objective.
- `Papers.«arxiv-2209.10575».minEigenvalue`, `Papers.«arxiv-2209.10575».minEigenvalue_def`,
  `Papers.«arxiv-2209.10575».minEigenvalue_pos`,
  `Papers.«arxiv-2209.10575».minEigenvalue_mul_norm_sq_le_dotProduct`,
  `Papers.«arxiv-2209.10575».minEigenvalue_lambda_le_minEigenvalue_blockOmega`: minimum
  eigenvalue Rayleigh-quotient bound and uniform spectral lower bound $\mu_{\min}(\Lambda) \le
  \mu_{\min}(\Omega(\Gamma))$.

## Source correspondence

Formalizes the LME model setup, marginal negative log-likelihood, regularized feature-selection
objective, and uniform eigenvalue lower bound from `FS-Theory.tex`
(Section 2 and Appendix A).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_10575

open Matrix
open scoped ComplexOrder

/-! ### Groupwise and block-diagonal marginal covariance matrices -/

/-- Marginal covariance matrix $\Omega_i(\Gamma) = Z_i \Gamma Z_i^T + \Lambda_i$ for a single
group in a linear mixed-effects model. -/
noncomputable def omegaMat {n q : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Z * Γ * Zᵀ + Λ

/-- Definitional unfolding of `omegaMat`. -/
theorem omegaMat_def {n q : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) :
    omegaMat Z Λ Γ = Z * Γ * Zᵀ + Λ :=
  rfl

/-- Transpose of `omegaMat Z Λ Γ`. -/
@[simp]
theorem omegaMat_transpose {n q : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) :
    (omegaMat Z Λ Γ)ᵀ = omegaMat Z Λᵀ Γᵀ := by
  simp [omegaMat_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Symmetry of `omegaMat Z Λ Γ` when `Λ` and `Γ` are symmetric. -/
@[simp]
theorem omegaMat_isSymm {n q : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hΛ : Λ.IsSymm) (hΓ : Γ.IsSymm) : (omegaMat Z Λ Γ).IsSymm := by
  rw [Matrix.IsSymm, omegaMat_transpose, hΛ.eq, hΓ.eq]

/-- `omegaMat Z Λ Γ` is positive semidefinite when `Λ` and `Γ` are positive semidefinite. -/
theorem posSemidef_omegaMat {n q : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hΛ : Λ.PosSemidef) (hΓ : Γ.PosSemidef) : (omegaMat Z Λ Γ).PosSemidef := by
  rw [omegaMat_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (hΓ.mul_mul_conjTranspose_same Z).add hΛ

/-- `omegaMat Z Λ Γ` is positive definite when `Λ` is positive definite and `Γ` is positive
semidefinite. -/
theorem posDef_omegaMat {n q : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hΛ : Λ.PosDef) (hΓ : Γ.PosSemidef) : (omegaMat Z Λ Γ).PosDef := by
  rw [omegaMat_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.posSemidef_add (hΓ.mul_mul_conjTranspose_same Z) hΛ

private lemma continuous_omegaMat_comp {X : Type*} [TopologicalSpace X] {n q : ℕ}
    {Z : X → Matrix (Fin n) (Fin q) ℝ} {Λ : X → Matrix (Fin n) (Fin n) ℝ}
    {Γ : X → Matrix (Fin q) (Fin q) ℝ}
    (hZ : Continuous Z) (hΛ : Continuous Λ) (hΓ : Continuous Γ) :
    Continuous fun x ↦ omegaMat (Z x) (Λ x) (Γ x) := by
  simp only [omegaMat_def]
  fun_prop

/-- Continuity of `(Z, Λ, Γ) ↦ omegaMat Z Λ Γ`. -/
@[continuity, fun_prop]
theorem continuous_omegaMat {n q : ℕ} :
    Continuous fun x :
        Matrix (Fin n) (Fin q) ℝ × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin q) (Fin q) ℝ ↦
      omegaMat x.1 x.2.1 x.2.2 :=
  continuous_omegaMat_comp continuous_fst (continuous_fst.comp continuous_snd)
    (continuous_snd.comp continuous_snd)

/-- Groupwise marginal covariance matrix $\Omega_i(\mathrm{Diag}(\gamma)) =
Z_i \mathrm{Diag}(\gamma) Z_i^T + \Lambda_i$ for diagonal random-effects covariance. -/
noncomputable def omegaDiag {n q : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (γ : EuclideanSpace ℝ (Fin q)) :
    Matrix (Fin n) (Fin n) ℝ :=
  omegaMat Z Λ (Matrix.diagonal γ)

/-- Definitional unfolding of `omegaDiag`. -/
theorem omegaDiag_def {n q : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (γ : EuclideanSpace ℝ (Fin q)) :
    omegaDiag Z Λ γ = omegaMat Z Λ (Matrix.diagonal γ) :=
  rfl

/-- `omegaDiag Z Λ γ` is positive definite when `Λ` is positive definite and `γ` has
nonnegative entries. -/
theorem posDef_omegaDiag {n q : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (γ : EuclideanSpace ℝ (Fin q))
    (hΛ : Λ.PosDef) (hγ : ∀ j, 0 ≤ γ j) : (omegaDiag Z Λ γ).PosDef :=
  posDef_omegaMat Z Λ (Matrix.diagonal γ) hΛ (Matrix.PosSemidef.diagonal fun j ↦ hγ j)

/-- Continuity of `(Z, Λ, γ) ↦ omegaDiag Z Λ γ`. -/
@[continuity, fun_prop]
theorem continuous_omegaDiag {n q : ℕ} :
    Continuous fun x :
        Matrix (Fin n) (Fin q) ℝ × Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin q) ↦
      omegaDiag x.1 x.2.1 x.2.2 := by
  simp only [omegaDiag_def]
  refine continuous_omegaMat_comp continuous_fst (continuous_fst.comp continuous_snd) ?_
  exact (PiLp.continuous_ofLp 2 (fun _ : Fin q ↦ ℝ)).comp
    (continuous_snd.comp continuous_snd) |>.matrix_diagonal

/-- Block-diagonal marginal covariance matrix
$\Omega(\Gamma) = \mathrm{Diag}(\Omega_1(\Gamma), \dots, \Omega_m(\Gamma))$ across all $m$
groups. -/
noncomputable def blockOmega {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Σ i, Fin (n i)) (Σ i, Fin (n i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ omegaMat (Z i) (Λ i) Γ

/-- Definitional unfolding of `blockOmega`. -/
theorem blockOmega_def {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) :
    blockOmega n Z Λ Γ = Matrix.blockDiagonal' fun i ↦ omegaMat (Z i) (Λ i) Γ :=
  rfl

/-- Block-diagonal marginal covariance matrix $\Omega(\mathrm{Diag}(\gamma))$ for diagonal
random-effects covariance. -/
noncomputable def blockOmegaDiag {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (γ : EuclideanSpace ℝ (Fin q)) :
    Matrix (Σ i, Fin (n i)) (Σ i, Fin (n i)) ℝ :=
  blockOmega n Z Λ (Matrix.diagonal γ)

/-- Definitional unfolding of `blockOmegaDiag`. -/
theorem blockOmegaDiag_def {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (γ : EuclideanSpace ℝ (Fin q)) :
    blockOmegaDiag n Z Λ γ = blockOmega n Z Λ (Matrix.diagonal γ) :=
  rfl

private lemma dotProduct_blockDiagonal'_mulVec {m : ℕ} {n : Fin m → ℕ}
    (u : (Σ i, Fin (n i)) → ℝ) (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (v : (Σ i, Fin (n i)) → ℝ) :
    dotProduct u (Matrix.blockDiagonal' M *ᵥ v) =
      ∑ i : Fin m, dotProduct (fun j ↦ u ⟨i, j⟩) (M i *ᵥ fun j ↦ v ⟨i, j⟩) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne M j l hi'.symm, zero_mul]
  · simp

private lemma posDef_blockDiagonal' {m : ℕ} (n : Fin m → ℕ)
    (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hM : ∀ i, (M i).PosDef) :
    (Matrix.blockDiagonal' M).PosDef := by
  have hsym : (Matrix.blockDiagonal' M).IsSymm := by
    rw [Matrix.IsSymm, Matrix.blockDiagonal'_transpose]
    congr 1
    exact funext fun i ↦ (hM i).isHermitian.isSymm.eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hsym) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_blockDiagonal'_mulVec]
  obtain ⟨⟨i₀, j₀⟩, hij⟩ := Function.ne_iff.mp hv
  have hv₀ : (fun j ↦ v ⟨i₀, j⟩) ≠ 0 := fun h0 ↦ hij (congrFun h0 j₀)
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simpa only [star_trivial] using (hM i).posSemidef.dotProduct_mulVec_nonneg _
  · simpa only [star_trivial] using (hM i₀).dotProduct_mulVec_pos hv₀

/-- `blockOmega n Z Λ Γ` is positive definite when each `Λ i` is positive definite and `Γ` is
positive semidefinite. -/
theorem posDef_blockOmega {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) (hΓ : Γ.PosSemidef) :
    (blockOmega n Z Λ Γ).PosDef :=
  posDef_blockDiagonal' n (fun i ↦ omegaMat (Z i) (Λ i) Γ)
    fun i ↦ posDef_omegaMat (Z i) (Λ i) Γ (hΛ i) hΓ

/-- `blockOmegaDiag n Z Λ γ` is positive definite when each `Λ i` is positive definite and `γ` has
nonnegative entries. -/
theorem posDef_blockOmegaDiag {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (γ : EuclideanSpace ℝ (Fin q))
    (hΛ : ∀ i, (Λ i).PosDef) (hγ : ∀ j, 0 ≤ γ j) :
    (blockOmegaDiag n Z Λ γ).PosDef :=
  posDef_blockOmega n Z Λ (Matrix.diagonal γ) hΛ (Matrix.PosSemidef.diagonal fun j ↦ hγ j)

/-- Continuity of `(Z, Λ, Γ) ↦ blockOmega n Z Λ Γ`. -/
@[continuity, fun_prop]
theorem continuous_blockOmega {m q : ℕ} (n : Fin m → ℕ) :
    Continuous fun x :
        (∀ i, Matrix (Fin (n i)) (Fin q) ℝ) ×
        (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) ×
        Matrix (Fin q) (Fin q) ℝ ↦
      blockOmega n x.1 x.2.1 x.2.2 := by
  simp only [blockOmega_def]
  refine Continuous.matrix_blockDiagonal' (continuous_pi fun i ↦ ?_)
  exact continuous_omegaMat_comp
    ((continuous_apply i).comp continuous_fst)
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd)

/-! ### Residual vector and marginalized negative log-likelihood -/

/-- Stacked residual vector $r(\beta) = X\beta - Y \in \mathbb{R}^n$ across all $m$ groups. -/
noncomputable def residualVec {m p : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (β : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Σ i, Fin (n i)) :=
  WithLp.toLp 2 fun ij : Σ i, Fin (n i) ↦ (X ij.1 *ᵥ β.ofLp) ij.2 - Y ij.1 ij.2

/-- Definitional unfolding of `residualVec`. -/
theorem residualVec_def {m p : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (β : EuclideanSpace ℝ (Fin p)) :
    residualVec n X Y β =
      WithLp.toLp 2 fun ij : Σ i, Fin (n i) ↦ (X ij.1 *ᵥ β.ofLp) ij.2 - Y ij.1 ij.2 :=
  rfl

/-- Coordinatewise evaluation of `residualVec`. -/
@[simp]
theorem residualVec_apply {m p : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (β : EuclideanSpace ℝ (Fin p)) (i : Fin m) (j : Fin (n i)) :
    (residualVec n X Y β) ⟨i, j⟩ = (X i *ᵥ β.ofLp) j - Y i j :=
  rfl

/-- Continuity of `(X, Y, β) ↦ residualVec n X Y β`. -/
@[continuity, fun_prop]
theorem continuous_residualVec {m p : ℕ} (n : Fin m → ℕ) :
    Continuous fun x :
        (∀ i, Matrix (Fin (n i)) (Fin p) ℝ) ×
        (∀ i, EuclideanSpace ℝ (Fin (n i))) ×
        EuclideanSpace ℝ (Fin p) ↦
      residualVec n x.1 x.2.1 x.2.2 := by
  simp only [residualVec_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Σ i, Fin (n i) ↦ ℝ)).comp
    (continuous_pi fun ⟨i, j⟩ ↦ ?_)
  have hX : Continuous fun x :
      (∀ i, Matrix (Fin (n i)) (Fin p) ℝ) ×
      (∀ i, EuclideanSpace ℝ (Fin (n i))) ×
      EuclideanSpace ℝ (Fin p) ↦ x.1 i :=
    (continuous_apply i).comp continuous_fst
  have hβ : Continuous fun x :
      (∀ i, Matrix (Fin (n i)) (Fin p) ℝ) ×
      (∀ i, EuclideanSpace ℝ (Fin (n i))) ×
      EuclideanSpace ℝ (Fin p) ↦ x.2.2.ofLp :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)).comp (continuous_snd.comp continuous_snd)
  have hY : Continuous fun x :
      (∀ i, Matrix (Fin (n i)) (Fin p) ℝ) ×
      (∀ i, EuclideanSpace ℝ (Fin (n i))) ×
      EuclideanSpace ℝ (Fin p) ↦ (x.2.1 i).ofLp j :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (n i) ↦ ℝ) j).comp
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  exact ((continuous_apply j).comp (hX.matrix_mulVec hβ)).sub hY

/-- Marginalized negative log-likelihood $\mathcal{L}_{ML}(\beta, \Gamma)$ for a linear
mixed-effects model. -/
noncomputable def lmeNegLogLik {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (Γ : Matrix (Fin q) (Fin q) ℝ) : ℝ :=
  ∑ i : Fin m, (1 / 2 : ℝ) *
    (dotProduct ((Y i).ofLp - X i *ᵥ β.ofLp)
      ((omegaMat (Z i) (Λ i) Γ)⁻¹ *ᵥ ((Y i).ofLp - X i *ᵥ β.ofLp)) +
      Real.log (omegaMat (Z i) (Λ i) Γ).det)

/-- Definitional unfolding of `lmeNegLogLik`. -/
theorem lmeNegLogLik_def {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (Γ : Matrix (Fin q) (Fin q) ℝ) :
    lmeNegLogLik n X Z Y Λ β Γ =
      ∑ i : Fin m, (1 / 2 : ℝ) *
        (dotProduct ((Y i).ofLp - X i *ᵥ β.ofLp)
          ((omegaMat (Z i) (Λ i) Γ)⁻¹ *ᵥ ((Y i).ofLp - X i *ᵥ β.ofLp)) +
          Real.log (omegaMat (Z i) (Λ i) Γ).det) :=
  rfl

/-- Diagonal-covariance marginalized negative log-likelihood
$\mathcal{L}(\beta, \gamma) := \mathcal{L}_{ML}(\beta, \mathrm{Diag}(\gamma))$. -/
noncomputable def lmeDiagNegLogLik {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) : ℝ :=
  lmeNegLogLik n X Z Y Λ β (Matrix.diagonal γ)

/-- Definitional unfolding of `lmeDiagNegLogLik`. -/
theorem lmeDiagNegLogLik_def {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)) :
    lmeDiagNegLogLik n X Z Y Λ β γ = lmeNegLogLik n X Z Y Λ β (Matrix.diagonal γ) :=
  rfl

/-- Groupwise residual representation of `lmeNegLogLik` in terms of the blocks of
`residualVec`. -/
theorem lmeNegLogLik_eq_sum_residual {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (Γ : Matrix (Fin q) (Fin q) ℝ) :
    lmeNegLogLik n X Z Y Λ β Γ =
      ∑ i : Fin m, (1 / 2 : ℝ) *
        (dotProduct (fun j ↦ residualVec n X Y β ⟨i, j⟩)
          ((omegaMat (Z i) (Λ i) Γ)⁻¹ *ᵥ fun j ↦ residualVec n X Y β ⟨i, j⟩) +
          Real.log (omegaMat (Z i) (Λ i) Γ).det) := by
  rw [lmeNegLogLik_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hres : (fun j ↦ (residualVec n X Y β) ⟨i, j⟩) = -((Y i).ofLp - X i *ᵥ β.ofLp) := by
    ext j
    simp [residualVec_apply]
  rw [hres, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

private lemma blockDiagonal'_inv_of_det_ne_zero {m : ℕ} (n : Fin m → ℕ)
    (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hdet : ∀ i, (M i).det ≠ 0) :
    (Matrix.blockDiagonal' M)⁻¹ = Matrix.blockDiagonal' fun i ↦ (M i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.blockDiagonal'_mul]
  have h1 : (fun i ↦ M i * (M i)⁻¹) = 1 :=
    funext fun i ↦ Matrix.mul_nonsing_inv (M i) (isUnit_iff_ne_zero.mpr (hdet i))
  rw [h1, Matrix.blockDiagonal'_one]

/-- Block-matrix representation of `lmeNegLogLik` in terms of `blockOmega` and `residualVec`:
$\mathcal{L}_{ML}(\beta, \Gamma) = \frac{1}{2}\left(r(\beta)^T \Omega(\Gamma)^{-1} r(\beta)
+ \ln \det \Omega(\Gamma)\right)$. -/
theorem lmeNegLogLik_eq_block {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) (hΓ : Γ.PosSemidef) :
    lmeNegLogLik n X Z Y Λ β Γ =
      (1 / 2 : ℝ) *
        (dotProduct (residualVec n X Y β) ((blockOmega n Z Λ Γ)⁻¹ *ᵥ residualVec n X Y β) +
          Real.log (blockOmega n Z Λ Γ).det) := by
  have hΩ : ∀ i, (omegaMat (Z i) (Λ i) Γ).PosDef :=
    fun i ↦ posDef_omegaMat (Z i) (Λ i) Γ (hΛ i) hΓ
  have hdet : ∀ i, (omegaMat (Z i) (Λ i) Γ).det ≠ 0 :=
    fun i ↦ (hΩ i).det_pos.ne'
  rw [lmeNegLogLik_eq_sum_residual, blockOmega_def,
    blockDiagonal'_inv_of_det_ne_zero n _ hdet,
    dotProduct_blockDiagonal'_mulVec, Matrix.det_blockDiagonal',
    Real.log_prod (fun i _ ↦ hdet i),
    ← Finset.sum_add_distrib, Finset.mul_sum]

private lemma continuousOn_finsetSum {ι X M : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → X → M} {t : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_lmeNegLogLik_of_det_ne_zero {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    ContinuousOn
      (fun w : EuclideanSpace ℝ (Fin p) × Matrix (Fin q) (Fin q) ℝ ↦
        lmeNegLogLik n X Z Y Λ w.1 w.2)
      {w | ∀ i, (omegaMat (Z i) (Λ i) w.2).det ≠ 0} := by
  simp only [lmeNegLogLik_def]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
  refine ContinuousOn.const_mul ?_ (1 / 2 : ℝ)
  have hΩ_cont : Continuous fun w : EuclideanSpace ℝ (Fin p) × Matrix (Fin q) (Fin q) ℝ ↦
      omegaMat (Z i) (Λ i) w.2 :=
    continuous_omegaMat_comp continuous_const continuous_const continuous_snd
  have hinv_cont : ContinuousOn
      (fun w : EuclideanSpace ℝ (Fin p) × Matrix (Fin q) (Fin q) ℝ ↦
        (omegaMat (Z i) (Λ i) w.2)⁻¹)
      {w | ∀ i, (omegaMat (Z i) (Λ i) w.2).det ≠ 0} := by
    intro w hw
    have hdet_inv : ContinuousAt Ring.inverse (omegaMat (Z i) (Λ i) w.2).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hw i)
    have h1 : ContinuousAt Inv.inv (omegaMat (Z i) (Λ i) w.2) :=
      continuousAt_matrix_inv (omegaMat (Z i) (Λ i) w.2) hdet_inv
    have h2 : ContinuousAt
        (fun u : EuclideanSpace ℝ (Fin p) × Matrix (Fin q) (Fin q) ℝ ↦
          omegaMat (Z i) (Λ i) u.2) w :=
      hΩ_cont.continuousAt
    exact (h1.comp_of_eq h2 rfl).continuousWithinAt
  have hres_cont : Continuous fun w : EuclideanSpace ℝ (Fin p) × Matrix (Fin q) (Fin q) ℝ ↦
      (Y i).ofLp - X i *ᵥ w.1.ofLp := by
    refine continuous_const.sub (Continuous.matrix_mulVec continuous_const ?_)
    exact (PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)).comp continuous_fst
  have hquad_cont : ContinuousOn
      (fun w : EuclideanSpace ℝ (Fin p) × Matrix (Fin q) (Fin q) ℝ ↦
        dotProduct ((Y i).ofLp - X i *ᵥ w.1.ofLp)
          ((omegaMat (Z i) (Λ i) w.2)⁻¹ *ᵥ ((Y i).ofLp - X i *ᵥ w.1.ofLp)))
      {w | ∀ i, (omegaMat (Z i) (Λ i) w.2).det ≠ 0} := by
    simp only [dotProduct, Matrix.mulVec]
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    refine ((continuous_apply j).comp hres_cont).continuousOn.mul ?_
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
    have hentry : ContinuousOn
        (fun w : EuclideanSpace ℝ (Fin p) × Matrix (Fin q) (Fin q) ℝ ↦
          (omegaMat (Z i) (Λ i) w.2)⁻¹ j k)
        {w | ∀ i, (omegaMat (Z i) (Λ i) w.2).det ≠ 0} :=
      (continuous_apply k).comp_continuousOn ((continuous_apply j).comp_continuousOn hinv_cont)
    exact hentry.mul ((continuous_apply k).comp hres_cont).continuousOn
  have hlog_cont : ContinuousOn
      (fun w : EuclideanSpace ℝ (Fin p) × Matrix (Fin q) (Fin q) ℝ ↦
        Real.log (omegaMat (Z i) (Λ i) w.2).det)
      {w | ∀ i, (omegaMat (Z i) (Λ i) w.2).det ≠ 0} := by
    intro w hw
    have hdet_cont : ContinuousAt
        (fun u : EuclideanSpace ℝ (Fin p) × Matrix (Fin q) (Fin q) ℝ ↦
          (omegaMat (Z i) (Λ i) u.2).det) w :=
      hΩ_cont.matrix_det.continuousAt
    exact ((Real.continuousAt_log (hw i)).comp_of_eq hdet_cont rfl).continuousWithinAt
  exact hquad_cont.add hlog_cont

/-- Continuity of $(\beta, \Gamma) \mapsto \mathcal{L}_{ML}(\beta, \Gamma)$ on the positive
semidefinite cone $\mathbb{R}^p \times \mathbb{S}_+^q$ when each $\Lambda_i$ is positive
definite. -/
theorem continuousOn_lmeNegLogLik {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) :
    ContinuousOn
      (fun w : EuclideanSpace ℝ (Fin p) × Matrix (Fin q) (Fin q) ℝ ↦
        lmeNegLogLik n X Z Y Λ w.1 w.2)
      {w | w.2.PosSemidef} :=
  (continuousOn_lmeNegLogLik_of_det_ne_zero n X Z Y Λ).mono
    fun w hw i ↦ (posDef_omegaMat (Z i) (Λ i) w.2 (hΛ i) hw).det_pos.ne'

/-! ### Feasible cone and regularized LME objective -/

/-- Nonnegative orthant cone $\mathcal{C} = \mathbb{R}^p \times \mathbb{R}_+^q$ for LME feature
selection, constraining the random-effects variance vector $\gamma$ to be entrywise
nonnegative. -/
def nonnegCone (p q : ℕ) : Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
  {w | ∀ j, 0 ≤ w.2 j}

/-- Definitional unfolding of `nonnegCone`. -/
theorem nonnegCone_def (p q : ℕ) :
    nonnegCone p q = {w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) | ∀ j, 0 ≤ w.2 j} :=
  rfl

/-- Membership characterization for `nonnegCone`. -/
@[simp]
theorem mem_nonnegCone_iff {p q : ℕ}
    (w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    w ∈ nonnegCone p q ↔ ∀ j, 0 ≤ w.2 j :=
  Iff.rfl

/-- Convexity of `nonnegCone p q`. -/
theorem convex_nonnegCone (p q : ℕ) : Convex ℝ (nonnegCone p q) := by
  intro x hx y hy a b ha hb _ j
  exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

/-- Closedness of `nonnegCone p q`. -/
theorem isClosed_nonnegCone (p q : ℕ) : IsClosed (nonnegCone p q) := by
  have heq : nonnegCone p q =
      ⋂ j : Fin q, {w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) | 0 ≤ w.2 j} := by
    ext w
    simp
  rw [heq]
  refine isClosed_iInter fun j ↦ ?_
  exact isClosed_Ici.preimage
    ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin q ↦ ℝ) j).comp continuous_snd)

/-- Continuity of $(\beta, \gamma) \mapsto \mathcal{L}(\beta, \gamma)$ on `nonnegCone p q` when
each $\Lambda_i$ is positive definite. -/
theorem continuousOn_lmeDiagNegLogLik {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) :
    ContinuousOn
      (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        lmeDiagNegLogLik n X Z Y Λ w.1 w.2)
      (nonnegCone p q) := by
  simp only [lmeDiagNegLogLik_def]
  have hmap : Continuous fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      (w.1, Matrix.diagonal w.2) :=
    continuous_fst.prodMk
      ((PiLp.continuous_ofLp 2 (fun _ : Fin q ↦ ℝ)).comp continuous_snd).matrix_diagonal
  exact (continuousOn_lmeNegLogLik n X Z Y Λ hΛ).comp
    (f := fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      (w.1, Matrix.diagonal w.2))
    hmap.continuousOn fun w hw ↦ Matrix.PosSemidef.diagonal fun j ↦ hw j

/-- Extended-real regularized LME objective
$\mathcal{L}(\beta, \gamma) + R(\beta, \gamma) + \delta_{\mathcal{C}}(\beta, \gamma)$. -/
noncomputable def regularizedLmeObj {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (R : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → EReal)
    (w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) : EReal :=
  ((lmeDiagNegLogLik n X Z Y Λ w.1 w.2 : ℝ) : EReal) + R w +
    VariationalAnalysis.charIndicator (nonnegCone p q) w

/-- Definitional unfolding of `regularizedLmeObj`. -/
theorem regularizedLmeObj_def {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (R : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → EReal)
    (w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    regularizedLmeObj n X Z Y Λ R w =
      ((lmeDiagNegLogLik n X Z Y Λ w.1 w.2 : ℝ) : EReal) + R w +
        VariationalAnalysis.charIndicator (nonnegCone p q) w :=
  rfl

/-! ### Minimum eigenvalue and uniform spectral lower bound -/

/-- Minimum eigenvalue $\mu_{\min}(A)$ of a real Hermitian matrix $A$ on a nonempty finite
index type. -/
noncomputable def minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues

/-- Definitional unfolding of `minEigenvalue`. -/
theorem minEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    minEigenvalue A hA = Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues :=
  rfl

/-- The minimum eigenvalue of a positive definite real matrix is strictly positive. -/
theorem minEigenvalue_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : 0 < minEigenvalue A hA.isHermitian := by
  rw [minEigenvalue_def, Finset.lt_inf'_iff]
  intro k _
  exact hA.eigenvalues_pos k

/-- Rayleigh-quotient lower bound $\mu_{\min}(A) \|x\|^2 \le x^T A x$ for a real Hermitian
matrix $A$. -/
theorem minEigenvalue_mul_norm_sq_le_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : EuclideanSpace ℝ ι) :
    minEigenvalue A hA * ‖x‖ ^ 2 ≤ dotProduct x (A *ᵥ x) := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let y : ι → ℝ := (star U) *ᵥ x.ofLp
  have hU_star : U * star U = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hstar_eq : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hA_spec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
    have hs := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply] using hs
  have hquad : dotProduct x.ofLp (A *ᵥ x.ofLp) = ∑ k : ι, hA.eigenvalues k * (y k) ^ 2 := by
    conv_lhs => rw [hA_spec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hstar_eq]
    simp only [y, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hnorm : ‖x‖ ^ 2 = ∑ k : ι, (y k) ^ 2 := by
    have hx_norm : ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    have hy_norm : dotProduct y y = dotProduct x.ofLp x.ofLp := by
      simp only [y]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hstar_eq,
        Matrix.transpose_transpose, Matrix.mulVec_mulVec, ← hstar_eq, hU_star, Matrix.one_mulVec]
    rw [hx_norm, ← hy_norm]
    simp [dotProduct, sq]
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ k)) (sq_nonneg _)

private lemma le_minEigenvalue_of_mul_norm_sq_le_dotProduct {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (B : Matrix ι ι ℝ) (hB : B.IsHermitian) {c : ℝ}
    (hc : ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ dotProduct x (B *ᵥ x)) :
    c ≤ minEigenvalue B hB := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hB.eigenvalues
  let v : EuclideanSpace ℝ ι := hB.eigenvectorBasis k₀
  have hv_norm : ‖v‖ ^ 2 = 1 := by
    have hv1 : ‖v‖ = 1 := hB.eigenvectorBasis.orthonormal.norm_eq_one k₀
    rw [hv1, one_pow]
  have hv_quad : dotProduct v.ofLp (B *ᵥ v.ofLp) = minEigenvalue B hB := by
    have hmul : B *ᵥ v.ofLp = (hB.eigenvalues k₀) • v.ofLp :=
      hB.mulVec_eigenvectorBasis k₀
    have hv_dot : dotProduct v.ofLp v.ofLp = 1 := by
      have hx_norm : ‖v‖ ^ 2 = dotProduct v.ofLp v.ofLp := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq]
      rw [← hx_norm, hv_norm]
    rw [hmul, dotProduct_smul, smul_eq_mul, hv_dot, mul_one, ← hk₀, ← minEigenvalue_def]
  have hcv := hc v
  rw [hv_norm, mul_one, hv_quad] at hcv
  exact hcv

/-- Block-diagonal Hermitian preservation for `Matrix.blockDiagonal'`. -/
theorem isHermitian_blockDiagonal' {m : ℕ} (n : Fin m → ℕ)
    (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hM : ∀ i, (M i).IsHermitian) :
    (Matrix.blockDiagonal' M).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.blockDiagonal'_transpose]
  congr 1
  exact funext fun i ↦ (hM i).isSymm.eq

/-- Uniform spectral lower bound $\mu_{\min}(\Lambda) \le \mu_{\min}(\Omega(\Gamma))$ across all
positive semidefinite $\Gamma \in \mathbb{S}_+^q$ when every $\Lambda_i \in \mathbb{S}_{++}^{n_i}$.
-/
theorem minEigenvalue_lambda_le_minEigenvalue_blockOmega {m q : ℕ} [NeZero m]
    (n : Fin m → ℕ) (hn : ∀ i, 0 < n i)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) (hΓ : Γ.PosSemidef) :
    let _ : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
    minEigenvalue (Matrix.blockDiagonal' Λ)
        (isHermitian_blockDiagonal' n Λ fun i ↦ (hΛ i).isHermitian) ≤
      minEigenvalue (blockOmega n Z Λ Γ)
        (posDef_blockOmega n Z Λ Γ hΛ hΓ).isHermitian := by
  let instNE : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
  let Λblk : Matrix (Σ i, Fin (n i)) (Σ i, Fin (n i)) ℝ := Matrix.blockDiagonal' Λ
  have hΛblk : Λblk.PosDef := posDef_blockDiagonal' n Λ hΛ
  have hΩ : (blockOmega n Z Λ Γ).PosDef := posDef_blockOmega n Z Λ Γ hΛ hΓ
  refine le_minEigenvalue_of_mul_norm_sq_le_dotProduct (blockOmega n Z Λ Γ) hΩ.isHermitian
    fun x ↦ ?_
  have h1 : minEigenvalue Λblk hΛblk.isHermitian * ‖x‖ ^ 2 ≤ dotProduct x (Λblk *ᵥ x) :=
    minEigenvalue_mul_norm_sq_le_dotProduct Λblk hΛblk.isHermitian x
  have h2 : dotProduct x (Λblk *ᵥ x) ≤ dotProduct x (blockOmega n Z Λ Γ *ᵥ x) := by
    rw [blockOmega_def, dotProduct_blockDiagonal'_mulVec, dotProduct_blockDiagonal'_mulVec]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let xi : Fin (n i) → ℝ := fun j ↦ x ⟨i, j⟩
    have hdiff : dotProduct xi (omegaMat (Z i) (Λ i) Γ *ᵥ xi) - dotProduct xi (Λ i *ᵥ xi) =
        dotProduct ((Z i)ᵀ *ᵥ xi) (Γ *ᵥ ((Z i)ᵀ *ᵥ xi)) := by
      rw [omegaMat_def, Matrix.add_mulVec, dotProduct_add, add_sub_cancel_right,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose]
    have hnonneg : 0 ≤ dotProduct ((Z i)ᵀ *ᵥ xi) (Γ *ᵥ ((Z i)ᵀ *ᵥ xi)) := by
      simpa only [star_trivial] using hΓ.dotProduct_mulVec_nonneg ((Z i)ᵀ *ᵥ xi)
    linarith
  exact h1.trans h2

end Papers.arxiv_2209_10575
