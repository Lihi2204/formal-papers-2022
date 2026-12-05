module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, Ignacio Muga,
   "A Deep Fourier Residual Method for solving PDEs using Neural Networks", arXiv:2210.14129v1,
   https://arxiv.org/abs/2210.14129v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for the Deep Fourier Residual (DFR) Method

This module provides the shared definitions and definitional boundary API for the formalization of
Jamie M. Taylor, David Pardo, and Ignacio Muga, *A Deep Fourier Residual Method for solving PDEs
using Neural Networks* (`arXiv:2210.14129v1`).

## Contents

* Section 2 (`secPrelim`): feedforward neural network layers, boundary-condition cutoff ansätze,
  collocation loss, and VPINN loss.
* Section 3.1 (`secDualNorms`): linear weak-form residual operators, bilinear continuity and
  inf-sup stability predicates, and the dual-norm supremum expression.
* Section 3.2 (`tableBases`): 1D Laplacian eigenbasis families on `(0, π)` for the four boundary
  conditions `Γ_D ⊆ {0, π}`, interval rescaling to `(a, b)`, and `d`-dimensional tensor-product
  eigenfunctions and eigenvalues on `(0, π)^d`.
* Section 3.3 & Appendix B (`subsecDefinitionLoss`, `appFFT`): type-II and type-IV Discrete Cosine
  and Sine Transform (DCT/DST) matrices, sign/reversal matrices `D` and `J`, midpoint quadrature
  functionals, and the discretised DFR loss.
-/

public section

namespace Papers.arxiv_2210_14129

/-! ### Section 2: Neural network layers, cutoff ansätze, and comparison losses -/

/-- A single fully-connected feedforward neural network layer `L(x) = σ(A x + b)` from `ℝ^m` to
`ℝ^n`, where `σ` acts componentwise (Section 2.1, eq. (4)). -/
def nnLayer {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (σ : ℝ → ℝ)
    (x : Fin m → ℝ) : Fin n → ℝ :=
  fun i => σ (A.mulVec x i + b i)

/-- Pointwise evaluation of a feedforward layer `nnLayer`. -/
@[simp]
theorem nnLayer_apply {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (σ : ℝ → ℝ)
    (x : Fin m → ℝ) (i : Fin n) :
    nnLayer A b σ x i = σ (A.mulVec x i + b i) := by
  rfl

/-- Boundary-condition cutoff ansatz `u(x) = φ₁(x) ũ(x) + φ₂(x)` enforcing Dirichlet data `u₀` on
`Γ_D` when `φ₁|_{Γ_D} = 0` and `φ₂|_{Γ_D} = u₀` (Section 2.1, eq. (6)). -/
def cutoffAnsatz {α : Type*} (φ₁ φ₂ uTilde : α → ℝ) (x : α) : ℝ :=
  φ₁ x * uTilde x + φ₂ x

/-- Pointwise evaluation of `cutoffAnsatz`. -/
@[simp]
theorem cutoffAnsatz_apply {α : Type*} (φ₁ φ₂ uTilde : α → ℝ) (x : α) :
    cutoffAnsatz φ₁ φ₂ uTilde x = φ₁ x * uTilde x + φ₂ x := by
  rfl

/-- Collocation (PINN) loss combining weighted interior and boundary squared residuals
(Section 2.2.1, eq. (8)). -/
noncomputable def collocationLoss {α : Type*} {K₁ K₂ : ℕ} (L_u G_u : α → ℝ)
    (x : Fin K₁ → α) (ω : Fin K₁ → ℝ) (x_b : Fin K₂ → α) (ω_b : Fin K₂ → ℝ) : ℝ :=
  (1 / (K₁ : ℝ)) * ∑ i : Fin K₁, ω i * |L_u (x i)| ^ 2 +
    (1 / (K₂ : ℝ)) * ∑ i : Fin K₂, ω_b i * |G_u (x_b i)| ^ 2

/-- Unfolded formula for `collocationLoss`. -/
theorem collocationLoss_def {α : Type*} {K₁ K₂ : ℕ} (L_u G_u : α → ℝ)
    (x : Fin K₁ → α) (ω : Fin K₁ → ℝ) (x_b : Fin K₂ → α) (ω_b : Fin K₂ → ℝ) :
    collocationLoss L_u G_u x ω x_b ω_b =
      (1 / (K₁ : ℝ)) * ∑ i : Fin K₁, ω i * |L_u (x i)| ^ 2 +
        (1 / (K₂ : ℝ)) * ∑ i : Fin K₂, ω_b i * |G_u (x_b i)| ^ 2 := by
  rfl

/-- Variational PINN (VPINN) loss `∑_{k=1}^K |⟨R(u), v_k⟩|²` against a finite family of test
functions `(v_k)` (Section 2.2.2, eq. (9)). -/
def vpinnLoss {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] {K : ℕ}
    (R_u : StrongDual ℝ V) (v : Fin K → V) : ℝ :=
  ∑ k : Fin K, |R_u (v k)| ^ 2

/-- Unfolded formula for `vpinnLoss`. -/
theorem vpinnLoss_def {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] {K : ℕ}
    (R_u : StrongDual ℝ V) (v : Fin K → V) :
    vpinnLoss R_u v = ∑ k : Fin K, |R_u (v k)| ^ 2 := by
  rfl

/-! ### Section 3.1: Linear weak-form residuals, continuity, and inf-sup stability -/

section LinearWeakForm

/-- Continuity bound `|b(u, v)| ≤ M ‖u‖ ‖v‖` for a bilinear map `b : U → V → ℝ`
(Section 3.1, eq. (11)). -/
def IsBilinearContinuous {U V : Type*} [SeminormedAddCommGroup U] [SeminormedAddCommGroup V]
    (b : U → V → ℝ) (M : ℝ) : Prop :=
  ∀ u : U, ∀ v : V, |b u v| ≤ M * ‖u‖ * ‖v‖

/-- Definitional characterization of `IsBilinearContinuous`. -/
@[simp]
theorem isBilinearContinuous_iff {U V : Type*} [SeminormedAddCommGroup U]
    [SeminormedAddCommGroup V] (b : U → V → ℝ) (M : ℝ) :
    IsBilinearContinuous b M ↔ ∀ u : U, ∀ v : V, |b u v| ≤ M * ‖u‖ * ‖v‖ := by
  rfl

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Linear inhomogeneous weak-form residual `R(u) = B u - f ∈ V*` associated with a continuous
linear operator `B : U →L[ℝ] StrongDual ℝ V` and forcing functional `f : StrongDual ℝ V`
(Section 1, eq. (2); Section 3.1). -/
def linearResidual (B : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u : U) :
    StrongDual ℝ V :=
  B u - f

/-- Evaluation of `linearResidual`. -/
@[simp]
theorem linearResidual_apply (B : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u : U) :
    linearResidual B f u = B u - f := by
  rfl

/-- Pairing evaluation `⟨R(u), v⟩ = B u v - f v`. -/
theorem linearResidual_apply_apply (B : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V)
    (u : U) (v : V) :
    linearResidual B f u v = B u v - f v := by
  rfl

/-- Inf-sup stability condition: for every `u ∈ U`, the supremum over nonzero `v ∈ V` of
`|b(u, v)| / ‖v‖` is at least `γ ‖u‖`, equivalently `γ ‖u‖ ≤ ‖B u‖` (Section 3.1, eq. (12)). -/
def IsInfSupStable (B : U →L[ℝ] StrongDual ℝ V) (γ : ℝ) : Prop :=
  ∀ u : U, γ * ‖u‖ ≤ ‖B u‖

/-- Definitional characterization of `IsInfSupStable`. -/
@[simp]
theorem isInfSupStable_iff (B : U →L[ℝ] StrongDual ℝ V) (γ : ℝ) :
    IsInfSupStable B γ ↔ ∀ u : U, γ * ‖u‖ ≤ ‖B u‖ := by
  rfl

/-- Explicit supremum formula `sup_{v ≠ 0} |f(v)| / ‖v‖` for the dual norm (Section 1, eq. (3)). -/
noncomputable def dualNormSup (f : StrongDual ℝ V) : ℝ :=
  sSup {r : ℝ | ∃ v : V, v ≠ 0 ∧ r = |f v| / ‖v‖}

/-- Definitional formula for `dualNormSup`. -/
theorem dualNormSup_def (f : StrongDual ℝ V) :
    dualNormSup f = sSup {r : ℝ | ∃ v : V, v ≠ 0 ∧ r = |f v| / ‖v‖} := by
  rfl

end LinearWeakForm

/-! ### Section 3.2: 1D, rescaled, and tensor-product Laplacian eigenbases -/

/-- The four possible Dirichlet boundary subsets `Γ_D ⊆ {0, π}` for a 1D interval `(0, π)`
(Section 3.2, Table 1). -/
inductive IntervalBC : Type
  /-- Homogeneous Dirichlet at both endpoints: `Γ_D = {0, π}`. -/
  | dirichletDirichlet
  /-- Homogeneous Dirichlet at `0`, Neumann at `π`: `Γ_D = {0}`. -/
  | dirichletNeumann
  /-- Homogeneous Neumann at `0`, Dirichlet at `π`: `Γ_D = {π}`. -/
  | neumannDirichlet
  /-- Homogeneous Neumann at both endpoints: `Γ_D = ∅`. -/
  | neumannNeumann
  deriving DecidableEq, Repr

/-- Eigenvalues `λ_k` (`k ≥ 1`, 1-indexed as in Table 1) of `1 - d²/dx²` on `(0, π)` for each of
the four boundary conditions in Table 1 (Section 3.2, Table 1). -/
noncomputable def eigenvalue1D (bc : IntervalBC) (k : ℕ) : ℝ :=
  match bc with
  | .dirichletDirichlet => 1 + (k : ℝ) ^ 2
  | .dirichletNeumann => 1 + ((k : ℝ) - 1 / 2) ^ 2
  | .neumannDirichlet => 1 + ((k : ℝ) - 1 / 2) ^ 2
  | .neumannNeumann => 1 + (1 - (k : ℝ)) ^ 2

/-- Formula for `eigenvalue1D` in the Dirichlet-Dirichlet case. -/
@[simp]
theorem eigenvalue1D_dd (k : ℕ) :
    eigenvalue1D .dirichletDirichlet k = 1 + (k : ℝ) ^ 2 := by
  rfl

/-- Formula for `eigenvalue1D` in the Dirichlet-Neumann case. -/
@[simp]
theorem eigenvalue1D_dn (k : ℕ) :
    eigenvalue1D .dirichletNeumann k = 1 + ((k : ℝ) - 1 / 2) ^ 2 := by
  rfl

/-- Formula for `eigenvalue1D` in the Neumann-Dirichlet case. -/
@[simp]
theorem eigenvalue1D_nd (k : ℕ) :
    eigenvalue1D .neumannDirichlet k = 1 + ((k : ℝ) - 1 / 2) ^ 2 := by
  rfl

/-- Formula for `eigenvalue1D` in the Neumann-Neumann case. -/
@[simp]
theorem eigenvalue1D_nn (k : ℕ) :
    eigenvalue1D .neumannNeumann k = 1 + (1 - (k : ℝ)) ^ 2 := by
  rfl

/-- `L²(0, π)`-orthonormal eigenfunctions `φ_k` (`k ≥ 1`, 1-indexed) of `1 - d²/dx²` on `(0, π)`
for the four boundary conditions of Table 1, using the unit-norm constant mode `π^{-1/2}` at
`k = 1` for `Γ_D = ∅` (see `README.md` for the literal Table 1 formula at `k = 1`). -/
noncomputable def basis1D (bc : IntervalBC) (k : ℕ) (x : ℝ) : ℝ :=
  match bc with
  | .dirichletDirichlet => Real.sqrt (2 / Real.pi) * Real.sin ((k : ℝ) * x)
  | .dirichletNeumann => Real.sqrt (2 / Real.pi) * Real.sin (((k : ℝ) - 1 / 2) * x)
  | .neumannDirichlet => Real.sqrt (2 / Real.pi) * Real.cos (((k : ℝ) - 1 / 2) * x)
  | .neumannNeumann =>
      if k = 1 then (Real.pi) ^ (-(1 / 2 : ℝ))
      else Real.sqrt (2 / Real.pi) * Real.cos (((k : ℝ) - 1) * x)

/-- Formula for `basis1D` in the Dirichlet-Dirichlet case. -/
@[simp]
theorem basis1D_dd (k : ℕ) (x : ℝ) :
    basis1D .dirichletDirichlet k x = Real.sqrt (2 / Real.pi) * Real.sin ((k : ℝ) * x) := by
  rfl

/-- Formula for `basis1D` in the Dirichlet-Neumann case. -/
@[simp]
theorem basis1D_dn (k : ℕ) (x : ℝ) :
    basis1D .dirichletNeumann k x =
      Real.sqrt (2 / Real.pi) * Real.sin (((k : ℝ) - 1 / 2) * x) := by
  rfl

/-- Formula for `basis1D` in the Neumann-Dirichlet case. -/
@[simp]
theorem basis1D_nd (k : ℕ) (x : ℝ) :
    basis1D .neumannDirichlet k x =
      Real.sqrt (2 / Real.pi) * Real.cos (((k : ℝ) - 1 / 2) * x) := by
  rfl

/-- Formula for `basis1D` in the Neumann-Neumann case at `k = 1`. -/
@[simp]
theorem basis1D_nn_one (x : ℝ) :
    basis1D .neumannNeumann 1 x = Real.pi ^ (-(1 / 2 : ℝ)) := by
  rfl

/-- Formula for `basis1D` in the Neumann-Neumann case for `k ≠ 1`. -/
@[simp]
theorem basis1D_nn_of_ne_one {k : ℕ} (hk : k ≠ 1) (x : ℝ) :
    basis1D .neumannNeumann k x =
      Real.sqrt (2 / Real.pi) * Real.cos (((k : ℝ) - 1) * x) := by
  simp [basis1D, hk]

/-- The literal formula printed in row 4 of Table 1 (`DualNormV6.tex:461`) for `Γ_D = ∅`:
`√(2/π) cos((k - 1) x) - δ_{k, 1} π^{-1/2}`. At `k = 1` this gives `(√2 - 1) π^{-1/2}`, which does
not have unit `L²(0, π)` norm (see `README.md`). -/
noncomputable def basis1DLiteralNeumann (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.cos (((k : ℝ) - 1) * x) -
    if k = 1 then Real.pi ^ (-(1 / 2 : ℝ)) else 0

/-- Evaluation of `basis1DLiteralNeumann`. -/
theorem basis1DLiteralNeumann_def (k : ℕ) (x : ℝ) :
    basis1DLiteralNeumann k x =
      Real.sqrt (2 / Real.pi) * Real.cos (((k : ℝ) - 1) * x) -
        if k = 1 then Real.pi ^ (-(1 / 2 : ℝ)) else 0 := by
  rfl

/-- Unnormalized rescaled eigenfunction `φ̃_k(x) = φ_k(π (x - a) / (b - a))` printed in
Section 3.2, eq. (16) (`DualNormV6.tex:473`). -/
noncomputable def rescaledBasis1DLiteral (bc : IntervalBC) (a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  basis1D bc k (Real.pi * (x - a) / (b - a))

/-- Evaluation of `rescaledBasis1DLiteral`. -/
@[simp]
theorem rescaledBasis1DLiteral_apply (bc : IntervalBC) (a b : ℝ) (k : ℕ) (x : ℝ) :
    rescaledBasis1DLiteral bc a b k x = basis1D bc k (Real.pi * (x - a) / (b - a)) := by
  rfl

/-- `L²(a, b)`-orthonormal rescaled eigenfunction `√(π / (b - a)) φ_k(π (x - a) / (b - a))`
on an interval `(a, b)` with `a < b` (repairing the normalization factor in eq. (16)). -/
noncomputable def rescaledBasis1D (bc : IntervalBC) (a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (Real.pi / (b - a)) * basis1D bc k (Real.pi * (x - a) / (b - a))

/-- Evaluation of `rescaledBasis1D`. -/
@[simp]
theorem rescaledBasis1D_apply (bc : IntervalBC) (a b : ℝ) (k : ℕ) (x : ℝ) :
    rescaledBasis1D bc a b k x =
      Real.sqrt (Real.pi / (b - a)) * basis1D bc k (Real.pi * (x - a) / (b - a)) := by
  rfl

/-- Rescaled eigenvalue `λ̃_k = (π / (b - a))² (λ_k - 1) + 1` of `1 - d²/dx²` on `(a, b)`
(Section 3.2, eq. (17)). -/
noncomputable def rescaledEigenvalue1D (bc : IntervalBC) (a b : ℝ) (k : ℕ) : ℝ :=
  Real.pi ^ 2 / (b - a) ^ 2 * (eigenvalue1D bc k - 1) + 1

/-- Evaluation of `rescaledEigenvalue1D`. -/
@[simp]
theorem rescaledEigenvalue1D_apply (bc : IntervalBC) (a b : ℝ) (k : ℕ) :
    rescaledEigenvalue1D bc a b k =
      Real.pi ^ 2 / (b - a) ^ 2 * (eigenvalue1D bc k - 1) + 1 := by
  rfl

/-- Tensor-product basis function `φ_{k₁, ..., k_d}(x) = ∏_{i} φ^i_{k_i}(x_i)` on `(0, π)^d`
(Section 3.3.2, Step 2). -/
noncomputable def tensorBasis {d : ℕ} (bc : Fin d → IntervalBC) (k : Fin d → ℕ)
    (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, basis1D (bc i) (k i) (x i)

/-- Evaluation of `tensorBasis`. -/
@[simp]
theorem tensorBasis_apply {d : ℕ} (bc : Fin d → IntervalBC) (k : Fin d → ℕ) (x : Fin d → ℝ) :
    tensorBasis bc k x = ∏ i : Fin d, basis1D (bc i) (k i) (x i) := by
  rfl

/-- Tensor-product eigenvalue `λ_{k₁, ..., k_d} = 1 - d + ∑_{i} λ^i_{k_i}` of `1 - Δ` on
`(0, π)^d` (Section 3.3.2, Step 3). -/
noncomputable def tensorEigenvalue {d : ℕ} (bc : Fin d → IntervalBC) (k : Fin d → ℕ) : ℝ :=
  1 - (d : ℝ) + ∑ i : Fin d, eigenvalue1D (bc i) (k i)

/-- Evaluation of `tensorEigenvalue`. -/
@[simp]
theorem tensorEigenvalue_apply {d : ℕ} (bc : Fin d → IntervalBC) (k : Fin d → ℕ) :
    tensorEigenvalue bc k = 1 - (d : ℝ) + ∑ i : Fin d, eigenvalue1D (bc i) (k i) := by
  rfl

/-! ### Appendix B & Section 3.3: DCT/DST matrices, quadrature, and discretised DFR loss -/

/-- Endpoint weight `ε_k` for DST-II: `1 / √2` if `k = N - 1`, else `1` (Appendix B, eq. (35)). -/
noncomputable def dstIIWeight (N : ℕ) (k : Fin N) : ℝ :=
  if k.1 = N - 1 then 1 / Real.sqrt 2 else 1

/-- Definitional formula for `dstIIWeight`. -/
theorem dstIIWeight_def (N : ℕ) (k : Fin N) :
    dstIIWeight N k = if k.1 = N - 1 then 1 / Real.sqrt 2 else 1 := by
  rfl

/-- Endpoint weight `ε'_k` for DCT-II: `1 / √2` if `k = 0`, else `1` (Appendix B, eq. (35)). -/
noncomputable def dctIIWeight (N : ℕ) (k : Fin N) : ℝ :=
  if k.1 = 0 then 1 / Real.sqrt 2 else 1

/-- Definitional formula for `dctIIWeight`. -/
theorem dctIIWeight_def (N : ℕ) (k : Fin N) :
    dctIIWeight N k = if k.1 = 0 then 1 / Real.sqrt 2 else 1 := by
  rfl

/-- Type-II Discrete Sine Transform orthogonal matrix `S^{II}_N` (Appendix B, eq. (34)). -/
noncomputable def dstII (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k n =>
    Real.sqrt (2 / (N : ℝ)) * dstIIWeight N k *
      Real.sin (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((k.1 : ℝ) + 1))

/-- Entry formula for `dstII`. -/
@[simp]
theorem dstII_apply (N : ℕ) (k n : Fin N) :
    dstII N k n = Real.sqrt (2 / (N : ℝ)) * dstIIWeight N k *
      Real.sin (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((k.1 : ℝ) + 1)) := by
  rfl

/-- Type-IV Discrete Sine Transform orthogonal matrix `S^{IV}_N` (Appendix B, eq. (34)). -/
noncomputable def dstIV (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k n =>
    Real.sqrt (2 / (N : ℝ)) *
      Real.sin (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((k.1 : ℝ) + 1 / 2))

/-- Entry formula for `dstIV`. -/
@[simp]
theorem dstIV_apply (N : ℕ) (k n : Fin N) :
    dstIV N k n = Real.sqrt (2 / (N : ℝ)) *
      Real.sin (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((k.1 : ℝ) + 1 / 2)) := by
  rfl

/-- Type-II Discrete Cosine Transform orthogonal matrix `C^{II}_N` (Appendix B, eq. (34)). -/
noncomputable def dctII (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k n =>
    Real.sqrt (2 / (N : ℝ)) * dctIIWeight N k *
      Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * (k.1 : ℝ))

/-- Entry formula for `dctII`. -/
@[simp]
theorem dctII_apply (N : ℕ) (k n : Fin N) :
    dctII N k n = Real.sqrt (2 / (N : ℝ)) * dctIIWeight N k *
      Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * (k.1 : ℝ)) := by
  rfl

/-- Type-IV Discrete Cosine Transform orthogonal matrix `C^{IV}_N` (Appendix B, eq. (34)). -/
noncomputable def dctIV (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k n =>
    Real.sqrt (2 / (N : ℝ)) *
      Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((k.1 : ℝ) + 1 / 2))

/-- Entry formula for `dctIV`. -/
@[simp]
theorem dctIV_apply (N : ℕ) (k n : Fin N) :
    dctIV N k n = Real.sqrt (2 / (N : ℝ)) *
      Real.cos (Real.pi / (N : ℝ) * ((n.1 : ℝ) + 1 / 2) * ((k.1 : ℝ) + 1 / 2)) := by
  rfl

/-- Diagonal alternating-sign matrix `D` with `D_{kk} = (-1)^k` (Appendix B, eq. (36)). -/
def signDiag (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun k : Fin N => (-1 : ℝ) ^ k.1

/-- Entry formula for `signDiag`. -/
@[simp]
theorem signDiag_apply (N : ℕ) (j k : Fin N) :
    signDiag N j k = if j = k then (-1 : ℝ) ^ j.1 else 0 := by
  simp [signDiag, Matrix.diagonal]

/-- Order-reversal permutation matrix `J` satisfying `(J y)_k = y_{N - 1 - k}`
(Appendix B, eq. (36)). -/
def revMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k j => if j = k.rev then 1 else 0

/-- Entry formula for `revMatrix`. -/
@[simp]
theorem revMatrix_apply (N : ℕ) (k j : Fin N) :
    revMatrix N k j = if j = k.rev then 1 else 0 := by
  rfl

/-- `n`-th midpoint quadrature node `(2 n + 1) π / (2 N)` on `(0, π)` (Appendix B, eq. (33)). -/
noncomputable def midpointNode (N : ℕ) (n : Fin N) : ℝ :=
  (2 * (n.1 : ℝ) + 1) / (2 * (N : ℝ)) * Real.pi

/-- Definitional formula for `midpointNode`. -/
theorem midpointNode_def (N : ℕ) (n : Fin N) :
    midpointNode N n = (2 * (n.1 : ℝ) + 1) / (2 * (N : ℝ)) * Real.pi := by
  rfl

/-- `N`-point midpoint quadrature rule `(π / N) ∑_{n=0}^{N-1} f(x_n)` on `(0, π)`
(Appendix B, eq. (33)). -/
noncomputable def midpointRule (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  Real.pi / (N : ℝ) * ∑ n : Fin N, f (midpointNode N n)

/-- Definitional formula for `midpointRule`. -/
theorem midpointRule_def (N : ℕ) (f : ℝ → ℝ) :
    midpointRule N f = Real.pi / (N : ℝ) * ∑ n : Fin N, f (midpointNode N n) := by
  rfl

/-- DST-II quadrature operator `S^{II}_{N, k}(g)` indexed by `k : Fin N` (representing mode `k + 1`,
i.e., `k - 1` in the 1-indexed notation of Appendix B, eq. (32)). -/
noncomputable def quadDSTII (N : ℕ) (k : Fin N) (g : ℝ → ℝ) : ℝ :=
  ∑ n : Fin N, Real.pi / Real.sqrt (2 * (N : ℝ)) * dstII N k n * g (midpointNode N n)

/-- Definitional formula for `quadDSTII`. -/
theorem quadDSTII_def (N : ℕ) (k : Fin N) (g : ℝ → ℝ) :
    quadDSTII N k g =
      ∑ n : Fin N, Real.pi / Real.sqrt (2 * (N : ℝ)) * dstII N k n * g (midpointNode N n) := by
  rfl

/-- DST-IV quadrature operator `S^{IV}_{N, k}(g)` indexed by `k : Fin N` (representing mode `k + 1`,
Appendix B, eq. (32)). -/
noncomputable def quadDSTIV (N : ℕ) (k : Fin N) (g : ℝ → ℝ) : ℝ :=
  ∑ n : Fin N, Real.pi / Real.sqrt (2 * (N : ℝ)) * dstIV N k n * g (midpointNode N n)

/-- Definitional formula for `quadDSTIV`. -/
theorem quadDSTIV_def (N : ℕ) (k : Fin N) (g : ℝ → ℝ) :
    quadDSTIV N k g =
      ∑ n : Fin N, Real.pi / Real.sqrt (2 * (N : ℝ)) * dstIV N k n * g (midpointNode N n) := by
  rfl

/-- DCT-II quadrature operator `C^{II}_{N, k}(g)` indexed by `k : Fin N` (representing mode `k + 1`,
Appendix B, eq. (32)). -/
noncomputable def quadDCTII (N : ℕ) (k : Fin N) (g : ℝ → ℝ) : ℝ :=
  ∑ n : Fin N, Real.pi / Real.sqrt (2 * (N : ℝ)) * dctII N k n * g (midpointNode N n)

/-- Definitional formula for `quadDCTII`. -/
theorem quadDCTII_def (N : ℕ) (k : Fin N) (g : ℝ → ℝ) :
    quadDCTII N k g =
      ∑ n : Fin N, Real.pi / Real.sqrt (2 * (N : ℝ)) * dctII N k n * g (midpointNode N n) := by
  rfl

/-- DCT-IV quadrature operator `C^{IV}_{N, k}(g)` indexed by `k : Fin N` (representing mode `k + 1`,
Appendix B, eq. (32)). -/
noncomputable def quadDCTIV (N : ℕ) (k : Fin N) (g : ℝ → ℝ) : ℝ :=
  ∑ n : Fin N, Real.pi / Real.sqrt (2 * (N : ℝ)) * dctIV N k n * g (midpointNode N n)

/-- Definitional formula for `quadDCTIV`. -/
theorem quadDCTIV_def (N : ℕ) (k : Fin N) (g : ℝ → ℝ) :
    quadDCTIV N k g =
      ∑ n : Fin N, Real.pi / Real.sqrt (2 * (N : ℝ)) * dctIV N k n * g (midpointNode N n) := by
  rfl

/-- General discretised DFR loss `L_{V*}(u) = ∑_{k} |R̂(u)(k)|² / λ_k` over a finite multi-index
grid `(Fin N)^d` (Section 3.3.2, Step 5; 1D case in Section 3.3.1, eq. (20)). -/
noncomputable def dfrLoss {ι : Type*} [Fintype ι] (lam : ι → ℝ) (rHat : ι → ℝ) : ℝ :=
  ∑ k : ι, (rHat k) ^ 2 / lam k

/-- Definitional formula for `dfrLoss`. -/
theorem dfrLoss_def {ι : Type*} [Fintype ι] (lam : ι → ℝ) (rHat : ι → ℝ) :
    dfrLoss lam rHat = ∑ k : ι, (rHat k) ^ 2 / lam k := by
  rfl

end Papers.arxiv_2210_14129
