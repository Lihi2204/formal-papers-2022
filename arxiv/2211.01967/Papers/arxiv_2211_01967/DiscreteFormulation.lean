module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana Giunzioni, John E. Ortiz G., Adrien
   Merlini, Simon B. Adrian, Francesco P. Andriulli, "On a Calder\'on preconditioner for the
   symmetric formulation of the electroencephalography forward problem without barycentric
   refinements", arXiv:2211.01967 (v1), https://arxiv.org/abs/2211.01967, DOI:
   https://doi.org/10.1016/j.jcp.2023.112374. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Discrete Symmetric BEM Formulation, Rank-One Stabilization, and Preconditioning

This module formalizes the discrete boundary element linear algebra of Sections 2.3 and 4.1–4.3
of Giunzioni, Ortiz G., Merlini, Adrian, and Andriulli, *On a Calderón preconditioner for the
symmetric formulation of the electroencephalography forward problem without barycentric refinements*
(`arXiv:2211.01967v1`):

1. **Discrete symmetric formulation block matrix $\mathbf{Z}$**: block-tridiagonal assembly of the
   hypersingular, adjoint double-layer, double-layer, and single-layer Galerkin blocks after
   eliminating the exterior $N$-th cell row and column when $\sigma_{N+1} = 0$, together with
   symmetry of $\mathbf{Z}$ under Galerkin adjoint relations.
2. **Nullspace characterization, rank-one stabilization, and deflation equivalence**: verification
   that the piecewise-constant potential vector $\mathbf{z}_0 = [\mathbf{1}_{N_{V,1}}^{\mathsf{T}},
   \dots, \mathbf{1}_{N_{V,N}}^{\mathsf{T}}, \mathbf{0}_{N_{C,1}}^{\mathsf{T}}, \dots,
   \mathbf{0}_{N_{C,N-1}}^{\mathsf{T}}]^{\mathsf{T}}$ spans $\ker(\mathbf{Z})$ under discrete
   constant-function identities, positive definiteness of rank-one stabilized operators
   $A + w w^{\mathsf{T}}$ (covering $\hat{\mathbf{\Delta}}_i$, $\hat{\tilde{\mathbf{\Delta}}}_i$,
   and $\hat{\mathbf{N}}_{ii}$), proof-of-concept single-layer preconditioning equivalence, and
   deflation equivalence enforcing zero mean outer-layer potential.
3. **Preconditioned discrete system, orthonormal identities, PCG similarity, and Proposition 1**:
   contrast scaling factors $q_{V,i}$ and $q_{C,i}$, block-diagonal preconditioner factors
   $\mathbf{Q}, \mathbf{P}, \mathbf{G}, \mathbf{M}$, solution retrieval from the preconditioned
   system $\mathbf{Z}_{\mathrm{p}} \vec{y} = \dots$, orthonormal-basis matrix identities,
   similarity transformation for preconditioned conjugate gradient (PCG) eigenvalue preservation,
   and symmetric positive definiteness of $\mathbf{Z}_{\mathrm{p}}$.

## Main declarations

* `VertexIdx`, `CellIdx`, `SymmIdx`, `symmNBlock`, `symmDstarBlock`, `symmDBlock`, `symmSBlock`,
  `discreteSymmetricZ`, `isSymm_discreteSymmetricZ`: discrete symmetric BEM block system and
  symmetry theorem.
* `onesVec`, `nullspaceVec`, `mulVec_discreteSymmetricZ_nullspaceVec`: nullspace vector and
  discrete kernel theorem.
* `posDef_add_vecMulVec_self`, `isUnit_add_vecMulVec_self`, `stabilizedLaplaceMat`,
  `posDef_stabilizedLaplaceMat`, `stabilizedPrimalLaplacian`, `stabilizedDualLaplacian`,
  `stabilizedHypersingularDiag`: general rank-one stabilization and BEM matrix specializations.
* `poc_preconditioned_singleLayer_iff`, `outerInterfaceIdx`, `deflationVec`,
  `dotProduct_deflationVec_nullspaceVec`, `deflatedSystem_orthog`, `deflatedSystem_solves`,
  `deflatedSystem_unique`, `deflated_system_iff`: proof-of-concept single-layer equivalence and
  deflation equivalence theorem.
* `qV`, `qC`, `precondQ`, `isSymm_precondQ`, `isUnit_precondQ`, `precondP`, `isSymm_precondP`,
  `precondG`, `precondM`, `isSymm_precondM`, `preconditionedZ`, `preconditioned_system_iff`,
  `orthonormal_hypersingular_prod`, `orthonormal_singleLayer_prod`,
  `not_orthonormal_singleLayer_prod_untransposed`, `pcgSimilarityMatrix`,
  `pcg_similarity_charpoly`, `posDef_preconditionedMatrix`: preconditioned system, orthonormal
  identities, PCG similarity, and symmetric positive definiteness.

## Source correspondence

* Section 2.3 (`\label{sec:symmform_discr}`, Eqs. 333–363, line 396): `symmNBlock`,
  `symmDstarBlock`, `symmDBlock`, `symmSBlock`, `discreteSymmetricZ`, `isSymm_discreteSymmetricZ`.
* Section 4.1 (`\label{sec:POC}`, Eqs. 602, 606, 620): `posDef_add_vecMulVec_self`,
  `stabilizedPrimalLaplacian`, `stabilizedDualLaplacian`, `poc_preconditioned_singleLayer_iff`.
* Section 4.2 (Eqs. 627–705): `nullspaceVec`, `mulVec_discreteSymmetricZ_nullspaceVec`,
  `stabilizedHypersingularDiag`, `deflationVec`, `deflatedSystem_orthog`,
  `deflatedSystem_solves`, `deflatedSystem_unique`, `deflated_system_iff`.
* Section 4.3 (`\label{sec:newformulation}`, Eqs. 720–830, Proposition 1): `qV`, `qC`,
  `precondQ`, `precondP`, `precondG`, `precondM`, `preconditionedZ`, `preconditioned_system_iff`,
  `orthonormal_hypersingular_prod`, `orthonormal_singleLayer_prod`, `pcgSimilarityMatrix`,
  `pcg_similarity_charpoly`, `posDef_preconditionedMatrix`.

## Formalization Notes

* In Section 4.3, Eq. (802), the right-hand side prints the same non-transposed factor
  $(\mathbf{G}_{1,\tilde{\lambda}\tilde{\lambda}}^{-1/2} \mathbf{G}_{1,\tilde{\lambda}\pi}
  \mathbf{G}_{1,\pi\pi}^{-1/2})^{-1}$ on both sides of
  $\mathbf{G}_{1,\tilde{\lambda}\tilde{\lambda}}^{-1/2} \hat{\tilde{\mathbf{\Delta}}}_1
  \mathbf{G}_{1,\tilde{\lambda}\tilde{\lambda}}^{-1/2}$; since $\mathbf{G}_{1,\pi\tilde{\lambda}}
  = \mathbf{G}_{1,\tilde{\lambda}\pi}^{\mathsf{T}}$ is generally non-symmetric, the right factor
  must be its transpose $(\mathbf{G}_{1,\tilde{\lambda}\tilde{\lambda}}^{-1/2}
  \mathbf{G}_{1,\tilde{\lambda}\pi} \mathbf{G}_{1,\pi\pi}^{-1/2})^{-\mathsf{T}}$
  (`orthonormal_singleLayer_prod`, refuted for the untransposed form by
  `not_orthonormal_singleLayer_prod_untransposed`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_01967

open Matrix
open scoped ComplexOrder

/-! ### Section 2.3: Discrete Symmetric Formulation Block Matrix -/

section DiscreteSymmetricSystem

variable {N : ℕ}

/-- Dependent index type for vertex degrees of freedom across the `N` interface meshes. -/
abbrev VertexIdx (nv : Fin N → ℕ) := Σ i : Fin N, Fin (nv i)

/-- Dependent index type for cell degrees of freedom across the `N - 1` interior interfaces. -/
abbrev CellIdx (nc : Fin (N - 1) → ℕ) := Σ i : Fin (N - 1), Fin (nc i)

/-- Combined index type for the reduced discrete symmetric formulation matrix `Z`. -/
abbrev SymmIdx (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ) := VertexIdx nv ⊕ CellIdx nc

/-- Block-tridiagonal hypersingular matrix `N` in the discrete symmetric formulation. -/
def symmNBlock (nv : Fin N → ℕ) (σ : Fin (N + 1) → ℝ)
    (Nmat : ∀ i j : Fin N, Matrix (Fin (nv i)) (Fin (nv j)) ℝ) :
    Matrix (VertexIdx nv) (VertexIdx nv) ℝ :=
  Matrix.of fun ⟨x, m⟩ ⟨y, n⟩ ↦
    if x.1 = y.1 then (σ (Fin.castSucc x) + σ x.succ) * Nmat x y m n
    else if x.1 + 1 = y.1 then -(σ (Fin.castSucc y)) * Nmat x y m n
    else if y.1 + 1 = x.1 then -(σ (Fin.castSucc x)) * Nmat x y m n
    else 0

@[simp]
theorem symmNBlock_apply (nv : Fin N → ℕ) (σ : Fin (N + 1) → ℝ)
    (Nmat : ∀ i j : Fin N, Matrix (Fin (nv i)) (Fin (nv j)) ℝ)
    (x : Fin N) (m : Fin (nv x)) (y : Fin N) (n : Fin (nv y)) :
    symmNBlock nv σ Nmat ⟨x, m⟩ ⟨y, n⟩ =
      if x.1 = y.1 then (σ (Fin.castSucc x) + σ x.succ) * Nmat x y m n
      else if x.1 + 1 = y.1 then -(σ (Fin.castSucc y)) * Nmat x y m n
      else if y.1 + 1 = x.1 then -(σ (Fin.castSucc x)) * Nmat x y m n
      else 0 := by
  rw [symmNBlock, Matrix.of_apply]

/-- Block-tridiagonal adjoint double-layer matrix `D*` in the discrete symmetric formulation. -/
def symmDstarBlock (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (DstarMat : ∀ i : Fin N, ∀ j : Fin (N - 1), Matrix (Fin (nv i)) (Fin (nc j)) ℝ) :
    Matrix (VertexIdx nv) (CellIdx nc) ℝ :=
  Matrix.of fun ⟨x, m⟩ ⟨y, n⟩ ↦
    if x.1 = y.1 then -2 * DstarMat x y m n
    else if x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 then DstarMat x y m n
    else 0

@[simp]
theorem symmDstarBlock_apply (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (DstarMat : ∀ i : Fin N, ∀ j : Fin (N - 1), Matrix (Fin (nv i)) (Fin (nc j)) ℝ)
    (x : Fin N) (m : Fin (nv x)) (y : Fin (N - 1)) (n : Fin (nc y)) :
    symmDstarBlock nv nc DstarMat ⟨x, m⟩ ⟨y, n⟩ =
      if x.1 = y.1 then -2 * DstarMat x y m n
      else if x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 then DstarMat x y m n
      else 0 := by
  rw [symmDstarBlock, Matrix.of_apply]

/-- Block-tridiagonal double-layer matrix `D` in the discrete symmetric formulation. -/
def symmDBlock (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (Dmat : ∀ i : Fin (N - 1), ∀ j : Fin N, Matrix (Fin (nc i)) (Fin (nv j)) ℝ) :
    Matrix (CellIdx nc) (VertexIdx nv) ℝ :=
  Matrix.of fun ⟨x, m⟩ ⟨y, n⟩ ↦
    if x.1 = y.1 then -2 * Dmat x y m n
    else if x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 then Dmat x y m n
    else 0

@[simp]
theorem symmDBlock_apply (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (Dmat : ∀ i : Fin (N - 1), ∀ j : Fin N, Matrix (Fin (nc i)) (Fin (nv j)) ℝ)
    (x : Fin (N - 1)) (m : Fin (nc x)) (y : Fin N) (n : Fin (nv y)) :
    symmDBlock nv nc Dmat ⟨x, m⟩ ⟨y, n⟩ =
      if x.1 = y.1 then -2 * Dmat x y m n
      else if x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 then Dmat x y m n
      else 0 := by
  rw [symmDBlock, Matrix.of_apply]

/-- Block-tridiagonal single-layer matrix `S` after eliminating the exterior cell block. -/
def symmSBlock (nc : Fin (N - 1) → ℕ) (σ : Fin (N + 1) → ℝ)
    (Smat : ∀ i j : Fin (N - 1), Matrix (Fin (nc i)) (Fin (nc j)) ℝ) :
    Matrix (CellIdx nc) (CellIdx nc) ℝ :=
  Matrix.of fun ⟨x, m⟩ ⟨y, n⟩ ↦
    if x.1 = y.1 then ((σ ⟨x.1, by omega⟩)⁻¹ + (σ ⟨x.1 + 1, by omega⟩)⁻¹) * Smat x y m n
    else if x.1 + 1 = y.1 then -(σ ⟨y.1, by omega⟩)⁻¹ * Smat x y m n
    else if y.1 + 1 = x.1 then -(σ ⟨x.1, by omega⟩)⁻¹ * Smat x y m n
    else 0

@[simp]
theorem symmSBlock_apply (nc : Fin (N - 1) → ℕ) (σ : Fin (N + 1) → ℝ)
    (Smat : ∀ i j : Fin (N - 1), Matrix (Fin (nc i)) (Fin (nc j)) ℝ)
    (x : Fin (N - 1)) (m : Fin (nc x)) (y : Fin (N - 1)) (n : Fin (nc y)) :
    symmSBlock nc σ Smat ⟨x, m⟩ ⟨y, n⟩ =
      if x.1 = y.1 then ((σ ⟨x.1, by omega⟩)⁻¹ + (σ ⟨x.1 + 1, by omega⟩)⁻¹) * Smat x y m n
      else if x.1 + 1 = y.1 then -(σ ⟨y.1, by omega⟩)⁻¹ * Smat x y m n
      else if y.1 + 1 = x.1 then -(σ ⟨x.1, by omega⟩)⁻¹ * Smat x y m n
      else 0 := by
  rw [symmSBlock, Matrix.of_apply]

/-- The reduced `2 × 2` block matrix `Z` of the discrete symmetric BEM formulation. -/
def discreteSymmetricZ (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ) (σ : Fin (N + 1) → ℝ)
    (Nmat : ∀ i j : Fin N, Matrix (Fin (nv i)) (Fin (nv j)) ℝ)
    (DstarMat : ∀ i : Fin N, ∀ j : Fin (N - 1), Matrix (Fin (nv i)) (Fin (nc j)) ℝ)
    (Dmat : ∀ i : Fin (N - 1), ∀ j : Fin N, Matrix (Fin (nc i)) (Fin (nv j)) ℝ)
    (Smat : ∀ i j : Fin (N - 1), Matrix (Fin (nc i)) (Fin (nc j)) ℝ) :
    Matrix (SymmIdx nv nc) (SymmIdx nv nc) ℝ :=
  Matrix.fromBlocks (symmNBlock nv σ Nmat) (symmDstarBlock nv nc DstarMat)
    (symmDBlock nv nc Dmat) (symmSBlock nc σ Smat)

theorem discreteSymmetricZ_def (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ) (σ : Fin (N + 1) → ℝ)
    (Nmat : ∀ i j : Fin N, Matrix (Fin (nv i)) (Fin (nv j)) ℝ)
    (DstarMat : ∀ i : Fin N, ∀ j : Fin (N - 1), Matrix (Fin (nv i)) (Fin (nc j)) ℝ)
    (Dmat : ∀ i : Fin (N - 1), ∀ j : Fin N, Matrix (Fin (nc i)) (Fin (nv j)) ℝ)
    (Smat : ∀ i j : Fin (N - 1), Matrix (Fin (nc i)) (Fin (nc j)) ℝ) :
    discreteSymmetricZ nv nc σ Nmat DstarMat Dmat Smat =
      Matrix.fromBlocks (symmNBlock nv σ Nmat) (symmDstarBlock nv nc DstarMat)
        (symmDBlock nv nc Dmat) (symmSBlock nc σ Smat) := by
  rw [discreteSymmetricZ]

private theorem isSymm_symmNBlock (nv : Fin N → ℕ) (σ : Fin (N + 1) → ℝ)
    (Nmat : ∀ i j : Fin N, Matrix (Fin (nv i)) (Fin (nv j)) ℝ)
    (hN : ∀ i j : Fin N, (Nmat j i)ᵀ = Nmat i j) :
    (symmNBlock nv σ Nmat).IsSymm := by
  ext ⟨x, m⟩ ⟨y, n⟩
  simp only [transpose_apply, symmNBlock_apply]
  have hxy : Nmat y x n m = Nmat x y m n := by
    simpa [transpose_apply] using congrFun (congrFun (hN x y) m) n
  by_cases h1 : x.1 = y.1
  · have hxy' : x = y := Fin.ext h1
    subst hxy'
    simp only [↓reduceIte, hxy]
  · by_cases h2 : x.1 + 1 = y.1
    · have h1' : y.1 ≠ x.1 := by omega
      have h2' : ¬ y.1 + 1 = x.1 := by omega
      simp [h1, h1', h2, h2', hxy]
    · by_cases h3 : y.1 + 1 = x.1
      · have h1' : y.1 ≠ x.1 := by omega
        simp [h1, h1', h2, h3, hxy]
      · have h1' : y.1 ≠ x.1 := Ne.symm h1
        simp [h1, h1', h2, h3]

private theorem transpose_symmDstarBlock (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (DstarMat : ∀ i : Fin N, ∀ j : Fin (N - 1), Matrix (Fin (nv i)) (Fin (nc j)) ℝ)
    (Dmat : ∀ i : Fin (N - 1), ∀ j : Fin N, Matrix (Fin (nc i)) (Fin (nv j)) ℝ)
    (hD : ∀ (i : Fin N) (j : Fin (N - 1)), (Dmat j i)ᵀ = DstarMat i j) :
    (symmDstarBlock nv nc DstarMat)ᵀ = symmDBlock nv nc Dmat := by
  ext ⟨x, m⟩ ⟨y, n⟩
  simp only [transpose_apply, symmDstarBlock_apply, symmDBlock_apply]
  have hxy : DstarMat y x n m = Dmat x y m n := by
    simpa [transpose_apply] using (congrFun (congrFun (hD y x) n) m).symm
  split_ifs <;> first | rfl | exact hxy | exact congrArg (-2 * ·) hxy | omega

private theorem isSymm_symmSBlock (nc : Fin (N - 1) → ℕ) (σ : Fin (N + 1) → ℝ)
    (Smat : ∀ i j : Fin (N - 1), Matrix (Fin (nc i)) (Fin (nc j)) ℝ)
    (hS : ∀ i j : Fin (N - 1), (Smat j i)ᵀ = Smat i j) :
    (symmSBlock nc σ Smat).IsSymm := by
  ext ⟨x, m⟩ ⟨y, n⟩
  simp only [transpose_apply, symmSBlock_apply]
  have hxy : Smat y x n m = Smat x y m n := by
    simpa [transpose_apply] using congrFun (congrFun (hS x y) m) n
  by_cases h1 : x.1 = y.1
  · have hxy' : x = y := Fin.ext h1
    subst hxy'
    simp only [↓reduceIte, hxy]
  · by_cases h2 : x.1 + 1 = y.1
    · have h1' : y.1 ≠ x.1 := by omega
      have h2' : ¬ y.1 + 1 = x.1 := by omega
      simp [h1, h1', h2, h2', hxy]
    · by_cases h3 : y.1 + 1 = x.1
      · have h1' : y.1 ≠ x.1 := by omega
        simp [h1, h1', h2, h3, hxy]
      · have h1' : y.1 ≠ x.1 := Ne.symm h1
        simp [h1, h1', h2, h3]

/-- Symmetry of the discrete symmetric BEM matrix `Z` under Galerkin adjoint relations. -/
theorem isSymm_discreteSymmetricZ (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ) (σ : Fin (N + 1) → ℝ)
    (Nmat : ∀ i j : Fin N, Matrix (Fin (nv i)) (Fin (nv j)) ℝ)
    (DstarMat : ∀ i : Fin N, ∀ j : Fin (N - 1), Matrix (Fin (nv i)) (Fin (nc j)) ℝ)
    (Dmat : ∀ i : Fin (N - 1), ∀ j : Fin N, Matrix (Fin (nc i)) (Fin (nv j)) ℝ)
    (Smat : ∀ i j : Fin (N - 1), Matrix (Fin (nc i)) (Fin (nc j)) ℝ)
    (hN : ∀ i j : Fin N, (Nmat j i)ᵀ = Nmat i j)
    (hS : ∀ i j : Fin (N - 1), (Smat j i)ᵀ = Smat i j)
    (hD : ∀ (i : Fin N) (j : Fin (N - 1)), (Dmat j i)ᵀ = DstarMat i j) :
    (discreteSymmetricZ nv nc σ Nmat DstarMat Dmat Smat).IsSymm :=
  (isSymm_symmNBlock nv σ Nmat hN).fromBlocks
    (transpose_symmDstarBlock nv nc DstarMat Dmat hD) (isSymm_symmSBlock nc σ Smat hS)

end DiscreteSymmetricSystem

/-! ### Section 4.1–4.2: Nullspace of `Z`, Rank-One Stabilization, and Deflation Equivalence -/

section NullspaceAndDeflation

/-- All-ones vector of length `n`. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

@[simp]
theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rw [onesVec]

/-- Nullspace basis vector `z₀` of `Z`, equal to `1` on all vertices and `0` on all cells. -/
def nullspaceVec {N : ℕ} (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ) : SymmIdx nv nc → ℝ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

@[simp]
theorem nullspaceVec_apply_inl {N : ℕ} (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (i : VertexIdx nv) : nullspaceVec nv nc (Sum.inl i) = 1 := by
  rw [nullspaceVec, Sum.elim_inl]

@[simp]
theorem nullspaceVec_apply_inr {N : ℕ} (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (j : CellIdx nc) : nullspaceVec nv nc (Sum.inr j) = 0 := by
  rw [nullspaceVec, Sum.elim_inr]

private theorem mulVec_symmNBlock_ones {N : ℕ} (nv : Fin N → ℕ) (σ : Fin (N + 1) → ℝ)
    (Nmat : ∀ i j : Fin N, Matrix (Fin (nv i)) (Fin (nv j)) ℝ)
    (hN : ∀ i j : Fin N, Nmat i j *ᵥ onesVec (nv j) = 0) :
    symmNBlock nv σ Nmat *ᵥ (fun _ ↦ 1) = 0 := by
  ext ⟨x, m⟩
  simp only [mulVec, dotProduct, symmNBlock_apply, Pi.zero_apply, Fintype.sum_sigma, mul_one]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  have hNy : ∑ n : Fin (nv y), Nmat x y m n = 0 := by
    simpa [mulVec, dotProduct, onesVec_apply] using congrFun (hN x y) m
  by_cases h1 : x.1 = y.1
  · simp [h1, ← Finset.mul_sum, hNy]
  · by_cases h2 : x.1 + 1 = y.1
    · simp [h1, h2, ← Finset.mul_sum, hNy]
    · by_cases h3 : y.1 + 1 = x.1
      · simp [h1, h2, h3, ← Finset.mul_sum, hNy]
      · simp [h1, h2, h3]

private theorem mulVec_symmDBlock_ones {N : ℕ} (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (Dmat : ∀ i : Fin (N - 1), ∀ j : Fin N, Matrix (Fin (nc i)) (Fin (nv j)) ℝ)
    (Gpp : ∀ i : Fin (N - 1), Matrix (Fin (nc i)) (Fin (nc i)) ℝ)
    (hD_super : ∀ (i : Fin (N - 1)) (j : Fin N), i.1 + 1 = j.1 →
      Dmat i j *ᵥ onesVec (nv j) = -((Gpp i) *ᵥ onesVec (nc i)))
    (hD_diag : ∀ (i : Fin (N - 1)) (j : Fin N), i.1 = j.1 →
      Dmat i j *ᵥ onesVec (nv j) = -((1 / 2 : ℝ) • ((Gpp i) *ᵥ onesVec (nc i))))
    (hD_sub : ∀ (i : Fin (N - 1)) (j : Fin N), j.1 + 1 = i.1 →
      Dmat i j *ᵥ onesVec (nv j) = 0) :
    symmDBlock nv nc Dmat *ᵥ (fun _ ↦ 1) = 0 := by
  ext ⟨i, m⟩
  simp only [mulVec, dotProduct, Pi.zero_apply, Fintype.sum_sigma, mul_one]
  let j₀ : Fin N := ⟨i.1, by omega⟩
  let j₁ : Fin N := ⟨i.1 + 1, by omega⟩
  have hj₀_ne_j₁ : j₀ ≠ j₁ := fun h ↦ by
    have := congrArg Fin.val h; simp [j₀, j₁] at this
  have hsum : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      j ∉ ({j₀, j₁} : Finset (Fin N)) →
        (∑ n : Fin (nv j), symmDBlock nv nc Dmat ⟨i, m⟩ ⟨j, n⟩) = 0 := by
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hne0 : i.1 ≠ j.1 := fun h ↦ hj.1 (Fin.ext h.symm)
    have hne1 : i.1 + 1 ≠ j.1 := fun h ↦ hj.2 (Fin.ext h.symm)
    simp only [symmDBlock_apply, hne0, ↓reduceIte]
    by_cases hprev : j.1 + 1 = i.1
    · simp only [hprev, or_true, ↓reduceIte]
      have hDj := congrFun (hD_sub i j hprev) m
      simpa [mulVec, dotProduct, onesVec_apply, mul_one] using hDj
    · simp [hne1, hprev]
  rw [← Finset.sum_subset (Finset.subset_univ {j₀, j₁}) hsum, Finset.sum_pair hj₀_ne_j₁]
  have hterm0 : (∑ n : Fin (nv j₀), symmDBlock nv nc Dmat ⟨i, m⟩ ⟨j₀, n⟩) =
      -2 * ∑ n : Fin (nv j₀), Dmat i j₀ m n := by
    simp [symmDBlock_apply, j₀, ← Finset.mul_sum]
  have hterm1 : (∑ n : Fin (nv j₁), symmDBlock nv nc Dmat ⟨i, m⟩ ⟨j₁, n⟩) =
      ∑ n : Fin (nv j₁), Dmat i j₁ m n := by
    simp [symmDBlock_apply, j₁]
  have hDj₀ := congrFun (hD_diag i j₀ rfl) m
  simp only [mulVec, dotProduct, onesVec_apply, mul_one, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul] at hDj₀
  have hDj₁ := congrFun (hD_super i j₁ rfl) m
  simp only [mulVec, dotProduct, onesVec_apply, mul_one, Pi.neg_apply] at hDj₁
  rw [hterm0, hterm1, hDj₀, hDj₁]
  ring

/-- Nullspace theorem: `Z *ᵥ nullspaceVec = 0` under the discrete constant-function identities. -/
theorem mulVec_discreteSymmetricZ_nullspaceVec {N : ℕ} (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (σ : Fin (N + 1) → ℝ)
    (Nmat : ∀ i j : Fin N, Matrix (Fin (nv i)) (Fin (nv j)) ℝ)
    (DstarMat : ∀ i : Fin N, ∀ j : Fin (N - 1), Matrix (Fin (nv i)) (Fin (nc j)) ℝ)
    (Dmat : ∀ i : Fin (N - 1), ∀ j : Fin N, Matrix (Fin (nc i)) (Fin (nv j)) ℝ)
    (Smat : ∀ i j : Fin (N - 1), Matrix (Fin (nc i)) (Fin (nc j)) ℝ)
    (Gpp : ∀ i : Fin (N - 1), Matrix (Fin (nc i)) (Fin (nc i)) ℝ)
    (hN : ∀ i j : Fin N, Nmat i j *ᵥ onesVec (nv j) = 0)
    (hD_super : ∀ (i : Fin (N - 1)) (j : Fin N), i.1 + 1 = j.1 →
      Dmat i j *ᵥ onesVec (nv j) = -((Gpp i) *ᵥ onesVec (nc i)))
    (hD_diag : ∀ (i : Fin (N - 1)) (j : Fin N), i.1 = j.1 →
      Dmat i j *ᵥ onesVec (nv j) = -((1 / 2 : ℝ) • ((Gpp i) *ᵥ onesVec (nc i))))
    (hD_sub : ∀ (i : Fin (N - 1)) (j : Fin N), j.1 + 1 = i.1 →
      Dmat i j *ᵥ onesVec (nv j) = 0) :
    discreteSymmetricZ nv nc σ Nmat DstarMat Dmat Smat *ᵥ nullspaceVec nv nc = 0 := by
  ext (i | j)
  · simp [discreteSymmetricZ_def, nullspaceVec, fromBlocks_mulVec, ← Pi.zero_def,
      congrFun (mulVec_symmNBlock_ones nv σ Nmat hN) i]
  · simp [discreteSymmetricZ_def, nullspaceVec, fromBlocks_mulVec, ← Pi.zero_def,
      congrFun (mulVec_symmDBlock_ones nv nc Dmat Gpp hD_super hD_diag hD_sub) j]

private theorem vecMulVec_mulVec_apply {ι : Type*} [Fintype ι] (w v x : ι → ℝ) :
    Matrix.vecMulVec w v *ᵥ x = (dotProduct v x) • w := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem dotProduct_mulVec_eq_transpose {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (A : Matrix ι ι ℝ) (y : ι → ℝ) :
    dotProduct x (A *ᵥ y) = dotProduct (Aᵀ *ᵥ x) y := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Rank-one stabilization: adding `vecMulVec w w` to a positive semidefinite matrix `A` whose
kernel is spanned by `u` with `w ⬝ᵥ u ≠ 0` yields a symmetric positive definite matrix. -/
theorem posDef_add_vecMulVec_self {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {u w : ι → ℝ} (hA : A.PosSemidef)
    (hker : ∀ x : ι → ℝ, A *ᵥ x = 0 → ∃ c : ℝ, x = c • u)
    (hwu : dotProduct w u ≠ 0) :
    (A + Matrix.vecMulVec w w).PosDef := by
  classical
  have hw_psd : (Matrix.vecMulVec w w).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star w
  have hsum_psd : (A + Matrix.vecMulVec w w).PosSemidef := hA.add hw_psd
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsum_psd.isHermitian, fun x hx ↦ ?_⟩
  have hquad_nonneg : 0 ≤ dotProduct x ((A + Matrix.vecMulVec w w) *ᵥ x) := by
    simpa using hsum_psd.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hquad_nonneg fun hquad_eq ↦ hx ?_
  have hquad : dotProduct x ((A + Matrix.vecMulVec w w) *ᵥ x) = 0 := hquad_eq.symm
  rw [add_mulVec, dotProduct_add] at hquad
  have h1 : 0 ≤ dotProduct x (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_nonneg x
  have h2 : dotProduct x (Matrix.vecMulVec w w *ᵥ x) = (dotProduct w x) ^ 2 := by
    simp [vecMulVec_mulVec_apply, dotProduct_smul, smul_eq_mul, dotProduct_comm w x, sq]
  have h2_nonneg : 0 ≤ dotProduct x (Matrix.vecMulVec w w *ᵥ x) := by rw [h2]; exact sq_nonneg _
  have hAx0 : dotProduct x (A *ᵥ x) = 0 := by linarith
  have hwx_sq0 : (dotProduct w x) ^ 2 = 0 := by linarith
  have hwx0 : dotProduct w x = 0 := sq_eq_zero_iff.mp hwx_sq0
  have hAx : A *ᵥ x = 0 := by simpa using (hA.dotProduct_mulVec_zero_iff).mp hAx0
  obtain ⟨c, rfl⟩ := hker x hAx
  rw [dotProduct_smul, smul_eq_mul, mul_eq_zero] at hwx0
  rcases hwx0 with rfl | h0
  · simp
  · exact absurd h0 hwu

/-- Invertibility of the rank-one stabilized matrix `A + vecMulVec w w`. -/
theorem isUnit_add_vecMulVec_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {u w : ι → ℝ} (hA : A.PosSemidef)
    (hker : ∀ x : ι → ℝ, A *ᵥ x = 0 → ∃ c : ℝ, x = c • u)
    (hwu : dotProduct w u ≠ 0) :
    IsUnit (A + Matrix.vecMulVec w w) :=
  (posDef_add_vecMulVec_self hA hker hwu).isUnit

/-- Rank-one stabilized Galerkin operator `Δ + (Gᵀ 1) (Gᵀ 1)ᵀ`. -/
def stabilizedLaplaceMat {n : ℕ} (Δ G_ll : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Δ + Matrix.vecMulVec (G_llᵀ *ᵥ onesVec n) (G_llᵀ *ᵥ onesVec n)

@[simp]
theorem stabilizedLaplaceMat_apply {n : ℕ} (Δ G_ll : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    stabilizedLaplaceMat Δ G_ll i j =
      Δ i j + (G_llᵀ *ᵥ onesVec n) i * (G_llᵀ *ᵥ onesVec n) j := by
  rw [stabilizedLaplaceMat, Matrix.add_apply, Matrix.vecMulVec_apply]

/-- Positive definiteness of `stabilizedLaplaceMat Δ G_ll` when `Δ` has constant kernel and
`1ᵀ G 1 ≠ 0`. -/
theorem posDef_stabilizedLaplaceMat {n : ℕ} {Δ G_ll : Matrix (Fin n) (Fin n) ℝ}
    (hΔ : Δ.PosSemidef) (hker : ∀ x : Fin n → ℝ, Δ *ᵥ x = 0 → ∃ c : ℝ, x = c • onesVec n)
    (hmass : dotProduct (G_llᵀ *ᵥ onesVec n) (onesVec n) ≠ 0) :
    (stabilizedLaplaceMat Δ G_ll).PosDef :=
  posDef_add_vecMulVec_self hΔ hker hmass

/-- Stabilized primal Laplace–Beltrami matrix `Δ̂ᵢ = Δᵢ + G_{i,λλ}ᵀ 1 1ᵀ G_{i,λλ}`. -/
def stabilizedPrimalLaplacian {n : ℕ} (Δᵢ Gᵢ_ll : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  stabilizedLaplaceMat Δᵢ Gᵢ_ll

/-- Stabilized dual Laplace–Beltrami matrix `Δ̂̃ᵢ = Δ̃ᵢ + G_{i,λ̃λ̃}ᵀ 1 1ᵀ G_{i,λ̃λ̃}`. -/
def stabilizedDualLaplacian {n : ℕ} (Δ_tilde_i Gᵢ_tltl : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  stabilizedLaplaceMat Δ_tilde_i Gᵢ_tltl

/-- Stabilized diagonal hypersingular block `N̂ᵢᵢ = Nᵢᵢ + G_{i,λλ}ᵀ 1 1ᵀ G_{i,λλ}`. -/
def stabilizedHypersingularDiag {n : ℕ} (Nᵢᵢ Gᵢ_ll : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  stabilizedLaplaceMat Nᵢᵢ Gᵢ_ll

/-- Proof-of-concept single-layer preconditioning equivalence for invertible `S₁₁`, `G_lp`, and
`Δ_dual_hat`. -/
theorem poc_preconditioned_singleLayer_iff {n : ℕ}
    {S₁₁ G_lp Δ_dual_hat : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsUnit S₁₁) (hG : IsUnit G_lp) (hΔ : IsUnit Δ_dual_hat) (x f : Fin n → ℝ) :
    (S₁₁ * G_lp⁻¹ * Δ_dual_hat * G_lp⁻¹ * S₁₁) *ᵥ x =
      (S₁₁ * G_lp⁻¹ * Δ_dual_hat * G_lp⁻¹) *ᵥ f ↔ S₁₁ *ᵥ x = f := by
  have hG_inv : IsUnit G_lp⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hG
  have hL : IsUnit (S₁₁ * G_lp⁻¹ * Δ_dual_hat * G_lp⁻¹) := ((hS.mul hG_inv).mul hΔ).mul hG_inv
  have hinj := Matrix.mulVec_injective_of_isUnit hL
  rw [← mulVec_mulVec]
  exact hinj.eq_iff

/-- Index of the outer head-scalp interface `N` in `Fin N` when `N ≥ 1`. -/
def outerInterfaceIdx (N : ℕ) [NeZero N] : Fin N :=
  ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩

/-- Deflation vector `ζ` supported on the outer interface `N` with block `G_{N,λλ}ᵀ 1`. -/
def deflationVec {N : ℕ} [NeZero N] (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (G_N_ll : Matrix (Fin (nv (outerInterfaceIdx N))) (Fin (nv (outerInterfaceIdx N))) ℝ) :
    SymmIdx nv nc → ℝ :=
  Sum.elim
    (fun ⟨i, m⟩ ↦ if h : i = outerInterfaceIdx N then (G_N_llᵀ *ᵥ onesVec _) (h ▸ m) else 0)
    (fun _ ↦ 0)

@[simp]
theorem deflationVec_apply_inl {N : ℕ} [NeZero N] (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (G_N_ll : Matrix (Fin (nv (outerInterfaceIdx N))) (Fin (nv (outerInterfaceIdx N))) ℝ)
    (i : Fin N) (m : Fin (nv i)) :
    deflationVec nv nc G_N_ll (Sum.inl ⟨i, m⟩) =
      if h : i = outerInterfaceIdx N then (G_N_llᵀ *ᵥ onesVec _) (h ▸ m) else 0 := by
  rw [deflationVec, Sum.elim_inl]

@[simp]
theorem deflationVec_apply_inr {N : ℕ} [NeZero N] (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (G_N_ll : Matrix (Fin (nv (outerInterfaceIdx N))) (Fin (nv (outerInterfaceIdx N))) ℝ)
    (j : CellIdx nc) :
    deflationVec nv nc G_N_ll (Sum.inr j) = 0 := by
  rw [deflationVec, Sum.elim_inr]

/-- Pairing `ζ ⬝ᵥ z₀` reduces to the outer-interface mass `1ᵀ G_{N,λλ} 1`. -/
theorem dotProduct_deflationVec_nullspaceVec {N : ℕ} [NeZero N]
    (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (G_N_ll : Matrix (Fin (nv (outerInterfaceIdx N))) (Fin (nv (outerInterfaceIdx N))) ℝ) :
    dotProduct (deflationVec nv nc G_N_ll) (nullspaceVec nv nc) =
      dotProduct (G_N_llᵀ *ᵥ onesVec _) (onesVec _) := by
  simp only [dotProduct, Fintype.sum_sum_type, deflationVec_apply_inl, deflationVec_apply_inr,
    nullspaceVec_apply_inl, nullspaceVec_apply_inr, mul_one, mul_zero, Finset.sum_const_zero,
    add_zero, Fintype.sum_sigma, onesVec_apply]
  rw [Finset.sum_eq_single (outerInterfaceIdx N)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Orthogonality `ζ ⬝ᵥ x̂ = 0` of the deflated solution `x̂ = (Z + ζ ζᵀ)⁻¹ f` for any
consistent right-hand side `f = Z *ᵥ x₀`. -/
theorem deflatedSystem_orthog {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Matrix ι ι ℝ} {z₀ ζ x₀ : ι → ℝ} (hZ : Z.IsSymm)
    (hz₀ : Z *ᵥ z₀ = 0) (hζz₀ : dotProduct ζ z₀ ≠ 0)
    (hZ_hat : IsUnit (Z + Matrix.vecMulVec ζ ζ)) :
    dotProduct ζ ((Z + Matrix.vecMulVec ζ ζ)⁻¹ *ᵥ (Z *ᵥ x₀)) = 0 := by
  set Z_hat := Z + Matrix.vecMulVec ζ ζ
  set x_hat := Z_hat⁻¹ *ᵥ (Z *ᵥ x₀)
  have hx_eq : Z_hat *ᵥ x_hat = Z *ᵥ x₀ := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hZ_hat),
      one_mulVec]
  have hexp : Z *ᵥ x_hat + (dotProduct ζ x_hat) • ζ = Z *ᵥ x₀ := by
    simpa [Z_hat, add_mulVec, vecMulVec_mulVec_apply] using hx_eq
  have hdot : dotProduct z₀ (Z *ᵥ x_hat + (dotProduct ζ x_hat) • ζ) =
      dotProduct z₀ (Z *ᵥ x₀) := congrArg (dotProduct z₀) hexp
  have hsymm_dot : ∀ y : ι → ℝ, dotProduct z₀ (Z *ᵥ y) = 0 := fun y ↦ by
    rw [dotProduct_mulVec_eq_transpose, hZ.eq, hz₀, zero_dotProduct]
  rw [dotProduct_add, hsymm_dot x_hat, hsymm_dot x₀, zero_add, dotProduct_smul,
    smul_eq_mul, mul_eq_zero] at hdot
  rcases hdot with h0 | h0
  · exact h0
  · rw [dotProduct_comm] at h0; exact absurd h0 hζz₀

/-- Consistency: `x̂ = (Z + ζ ζᵀ)⁻¹ f` solves the undeflated system `Z *ᵥ x̂ = f` for any
consistent right-hand side `f = Z *ᵥ x₀`. -/
theorem deflatedSystem_solves {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Matrix ι ι ℝ} {z₀ ζ x₀ : ι → ℝ} (hZ : Z.IsSymm)
    (hz₀ : Z *ᵥ z₀ = 0) (hζz₀ : dotProduct ζ z₀ ≠ 0)
    (hZ_hat : IsUnit (Z + Matrix.vecMulVec ζ ζ)) :
    Z *ᵥ ((Z + Matrix.vecMulVec ζ ζ)⁻¹ *ᵥ (Z *ᵥ x₀)) = Z *ᵥ x₀ := by
  set Z_hat := Z + Matrix.vecMulVec ζ ζ
  set x_hat := Z_hat⁻¹ *ᵥ (Z *ᵥ x₀)
  have hx_eq : Z_hat *ᵥ x_hat = Z *ᵥ x₀ := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hZ_hat),
      one_mulVec]
  have horth := deflatedSystem_orthog (x₀ := x₀) hZ hz₀ hζz₀ hZ_hat
  have hexp : Z *ᵥ x_hat + (dotProduct ζ x_hat) • ζ = Z *ᵥ x₀ := by
    simpa [Z_hat, add_mulVec, vecMulVec_mulVec_apply] using hx_eq
  rw [horth, zero_smul, add_zero] at hexp
  exact hexp

/-- Uniqueness: any solution `x` of `Z *ᵥ x = Z *ᵥ x₀` satisfying `ζ ⬝ᵥ x = 0` coincides with
`x̂ = (Z + ζ ζᵀ)⁻¹ (Z *ᵥ x₀)`. -/
theorem deflatedSystem_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Matrix ι ι ℝ} {ζ x₀ x : ι → ℝ} (hZ_hat : IsUnit (Z + Matrix.vecMulVec ζ ζ))
    (hx : Z *ᵥ x = Z *ᵥ x₀) (horth : dotProduct ζ x = 0) :
    x = (Z + Matrix.vecMulVec ζ ζ)⁻¹ *ᵥ (Z *ᵥ x₀) := by
  set Z_hat := Z + Matrix.vecMulVec ζ ζ
  apply Matrix.mulVec_injective_of_isUnit hZ_hat
  have h1 : Z_hat *ᵥ x = Z *ᵥ x₀ := by
    simp [Z_hat, add_mulVec, vecMulVec_mulVec_apply, hx, horth]
  have h2 : Z_hat *ᵥ (Z_hat⁻¹ *ᵥ (Z *ᵥ x₀)) = Z *ᵥ x₀ := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hZ_hat),
      one_mulVec]
  exact h1.trans h2.symm

/-- Deflation equivalence theorem: `Z *ᵥ x = f` and `ζ ⬝ᵥ x = 0` hold jointly iff `x` is the
unique solution of `(Z + ζ ζᵀ) *ᵥ x = f` (for any consistent `f = Z *ᵥ x₀`). -/
theorem deflated_system_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Matrix ι ι ℝ} {z₀ ζ x₀ x : ι → ℝ} (hZ : Z.IsSymm)
    (hz₀ : Z *ᵥ z₀ = 0) (hζz₀ : dotProduct ζ z₀ ≠ 0)
    (hZ_hat : IsUnit (Z + Matrix.vecMulVec ζ ζ)) :
    (Z *ᵥ x = Z *ᵥ x₀ ∧ dotProduct ζ x = 0) ↔
      (Z + Matrix.vecMulVec ζ ζ) *ᵥ x = Z *ᵥ x₀ := by
  constructor
  · rintro ⟨hx, horth⟩
    simp [add_mulVec, vecMulVec_mulVec_apply, hx, horth]
  · intro hx_hat
    have h2 : (Z + Matrix.vecMulVec ζ ζ) *ᵥ
        ((Z + Matrix.vecMulVec ζ ζ)⁻¹ *ᵥ (Z *ᵥ x₀)) = Z *ᵥ x₀ := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hZ_hat),
        one_mulVec]
    have hx_eq : x = (Z + Matrix.vecMulVec ζ ζ)⁻¹ *ᵥ (Z *ᵥ x₀) :=
      Matrix.mulVec_injective_of_isUnit hZ_hat (hx_hat.trans h2.symm)
    subst hx_eq
    exact ⟨deflatedSystem_solves hZ hz₀ hζz₀ hZ_hat, deflatedSystem_orthog hZ hz₀ hζz₀ hZ_hat⟩

end NullspaceAndDeflation

/-! ### Section 4.3: Preconditioned System, Similarity, and Proposition 1 -/

section PreconditionedFormulation

/-- High-contrast vertex scaling coefficient `q_{V,i} = max(σᵢ, σ_{i+1})^{-1/2}`. -/
def qV (σ₁ σ₂ : ℝ) : ℝ := (max σ₁ σ₂) ^ (-(1 / 2 : ℝ))

theorem qV_pos {σ₁ σ₂ : ℝ} (h : 0 < max σ₁ σ₂) : 0 < qV σ₁ σ₂ :=
  Real.rpow_pos_of_pos h _

/-- High-contrast cell scaling coefficient `q_{C,i} = min(σᵢ, σ_{i+1})^{1/2}`. -/
def qC (σ₁ σ₂ : ℝ) : ℝ := (min σ₁ σ₂) ^ (1 / 2 : ℝ)

theorem qC_pos {σ₁ σ₂ : ℝ} (h : 0 < min σ₁ σ₂) : 0 < qC σ₁ σ₂ :=
  Real.rpow_pos_of_pos h _

/-- Diagonal contrast-and-radius scaling matrix `Q`. -/
def precondQ {N : ℕ} (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ) (σ R : Fin (N + 1) → ℝ) :
    Matrix (SymmIdx nv nc) (SymmIdx nv nc) ℝ :=
  Matrix.fromBlocks
    (Matrix.blockDiagonal' fun i : Fin N ↦
      (qV (σ (Fin.castSucc i)) (σ i.succ) * Real.sqrt (R (Fin.castSucc i))) •
        (1 : Matrix (Fin (nv i)) (Fin (nv i)) ℝ))
    0 0
    (Matrix.blockDiagonal' fun i : Fin (N - 1) ↦
      (qC (σ ⟨i.1, by omega⟩) (σ ⟨i.1 + 1, by omega⟩) / Real.sqrt (R ⟨i.1, by omega⟩)) •
        (1 : Matrix (Fin (nc i)) (Fin (nc i)) ℝ))

/-- Symmetry of the diagonal scaling matrix `Q`. -/
theorem isSymm_precondQ {N : ℕ} (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (σ R : Fin (N + 1) → ℝ) : (precondQ nv nc σ R).IsSymm := by
  refine IsSymm.fromBlocks ?_ (by simp) ?_
  · rw [IsSymm, blockDiagonal'_transpose]
    refine congrArg blockDiagonal' (funext fun i ↦ by simp)
  · rw [IsSymm, blockDiagonal'_transpose]
    refine congrArg blockDiagonal' (funext fun i ↦ by simp)

private theorem isUnit_fromBlocks_diag {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {D : Matrix n n ℝ}
    (hA : IsUnit A) (hD : IsUnit D) :
    IsUnit (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) D) := by
  obtain ⟨uA, rfl⟩ := hA
  obtain ⟨uD, rfl⟩ := hD
  refine ⟨⟨Matrix.fromBlocks uA 0 0 uD,
    Matrix.fromBlocks (↑uA⁻¹ : Matrix m m ℝ) 0 0 (↑uD⁻¹ : Matrix n n ℝ), ?_, ?_⟩, rfl⟩
  · simp [fromBlocks_multiply, ← fromBlocks_one]
  · simp [fromBlocks_multiply, ← fromBlocks_one]

/-- Invertibility of `Q` when interior conductivities and compartment radii are strictly positive
(allowing the physical insulating exterior conductivity `σ_{N+1} = 0`). -/
theorem isUnit_precondQ {N : ℕ} (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (σ R : Fin (N + 1) → ℝ) (hσ : ∀ i : Fin N, 0 < σ i.castSucc)
    (hR : ∀ i : Fin N, 0 < R i.castSucc) :
    IsUnit (precondQ nv nc σ R) := by
  refine isUnit_fromBlocks_diag ?_ ?_
  · rw [← blockDiagonal'RingHom_apply]
    refine RingHom.isUnit_map _ (Pi.isUnit_iff.mpr fun i ↦ ?_)
    have hq : 0 < qV (σ (Fin.castSucc i)) (σ i.succ) * Real.sqrt (R (Fin.castSucc i)) :=
      mul_pos (qV_pos (lt_max_of_lt_left (hσ i))) (Real.sqrt_pos.mpr (hR i))
    rw [← Algebra.algebraMap_eq_smul_one]
    exact RingHom.isUnit_map _ (isUnit_iff_ne_zero.mpr hq.ne')
  · rw [← blockDiagonal'RingHom_apply]
    refine RingHom.isUnit_map _ (Pi.isUnit_iff.mpr fun i ↦ ?_)
    have hσ₀ : 0 < σ ⟨i.1, by omega⟩ := hσ ⟨i.1, by omega⟩
    have hσ₁ : 0 < σ ⟨i.1 + 1, by omega⟩ := hσ ⟨i.1 + 1, by omega⟩
    have hR₀ : 0 < R ⟨i.1, by omega⟩ := hR ⟨i.1, by omega⟩
    have hq : 0 <
        qC (σ ⟨i.1, by omega⟩) (σ ⟨i.1 + 1, by omega⟩) / Real.sqrt (R ⟨i.1, by omega⟩) :=
      div_pos (qC_pos (lt_min hσ₀ hσ₁)) (Real.sqrt_pos.mpr hR₀)
    rw [← Algebra.algebraMap_eq_smul_one]
    exact RingHom.isUnit_map _ (isUnit_iff_ne_zero.mpr hq.ne')

/-- Block-diagonal inverse/direct stabilized Laplace–Beltrami preconditioner core `P`. -/
def precondP {N : ℕ} (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ) (R : Fin (N + 1) → ℝ)
    (Δ_hat : ∀ i : Fin N, Matrix (Fin (nv i)) (Fin (nv i)) ℝ)
    (Δ_dual_hat : ∀ i : Fin (N - 1), Matrix (Fin (nc i)) (Fin (nc i)) ℝ) :
    Matrix (SymmIdx nv nc) (SymmIdx nv nc) ℝ :=
  Matrix.fromBlocks
    (Matrix.blockDiagonal' fun i : Fin N ↦ ((R (Fin.castSucc i)) ^ 2)⁻¹ • (Δ_hat i)⁻¹)
    0 0
    (Matrix.blockDiagonal' fun i : Fin (N - 1) ↦ ((R ⟨i.1, by omega⟩) ^ 2) • Δ_dual_hat i)

/-- Symmetry of `P` when each stabilized Laplace–Beltrami block is symmetric. -/
theorem isSymm_precondP {N : ℕ} (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (R : Fin (N + 1) → ℝ)
    (Δ_hat : ∀ i : Fin N, Matrix (Fin (nv i)) (Fin (nv i)) ℝ)
    (Δ_dual_hat : ∀ i : Fin (N - 1), Matrix (Fin (nc i)) (Fin (nc i)) ℝ)
    (hΔ : ∀ i, (Δ_hat i).IsSymm) (hΔ_dual : ∀ i, (Δ_dual_hat i).IsSymm) :
    (precondP nv nc R Δ_hat Δ_dual_hat).IsSymm := by
  refine IsSymm.fromBlocks ?_ (by simp) ?_
  · rw [IsSymm, blockDiagonal'_transpose]
    refine congrArg blockDiagonal' (funext fun i ↦ ?_)
    rw [transpose_smul, Matrix.transpose_nonsing_inv, (hΔ i).eq]
  · rw [IsSymm, blockDiagonal'_transpose]
    refine congrArg blockDiagonal' (funext fun i ↦ ?_)
    rw [transpose_smul, (hΔ_dual i).eq]

/-- Block-diagonal dual-primal Gram inverse matrix `G`. -/
def precondG {N : ℕ} (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (G_lp : ∀ i : Fin (N - 1), Matrix (Fin (nc i)) (Fin (nc i)) ℝ) :
    Matrix (SymmIdx nv nc) (SymmIdx nv nc) ℝ :=
  Matrix.fromBlocks 1 0 0 (Matrix.blockDiagonal' fun i : Fin (N - 1) ↦ (G_lp i)⁻¹)

/-- Block-diagonal Gram inverse square-root matrix `M`. -/
def precondM {N : ℕ} (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (G_ll_inv_sqrt : ∀ i : Fin N, Matrix (Fin (nv i)) (Fin (nv i)) ℝ)
    (G_pp_inv_sqrt : ∀ i : Fin (N - 1), Matrix (Fin (nc i)) (Fin (nc i)) ℝ) :
    Matrix (SymmIdx nv nc) (SymmIdx nv nc) ℝ :=
  Matrix.fromBlocks
    (Matrix.blockDiagonal' G_ll_inv_sqrt) 0 0 (Matrix.blockDiagonal' G_pp_inv_sqrt)

/-- Symmetry of `M` when each Gram inverse square-root block is symmetric. -/
theorem isSymm_precondM {N : ℕ} (nv : Fin N → ℕ) (nc : Fin (N - 1) → ℕ)
    (G_ll_inv_sqrt : ∀ i : Fin N, Matrix (Fin (nv i)) (Fin (nv i)) ℝ)
    (G_pp_inv_sqrt : ∀ i : Fin (N - 1), Matrix (Fin (nc i)) (Fin (nc i)) ℝ)
    (hll : ∀ i, (G_ll_inv_sqrt i).IsSymm) (hpp : ∀ i, (G_pp_inv_sqrt i).IsSymm) :
    (precondM nv nc G_ll_inv_sqrt G_pp_inv_sqrt).IsSymm := by
  refine IsSymm.fromBlocks ?_ (by simp) ?_
  · rw [IsSymm, blockDiagonal'_transpose]
    refine congrArg blockDiagonal' (funext fun i ↦ (hll i).eq)
  · rw [IsSymm, blockDiagonal'_transpose]
    refine congrArg blockDiagonal' (funext fun i ↦ (hpp i).eq)

private theorem isUnit_matrix_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : IsUnit Aᵀ := by
  obtain ⟨uA, rfl⟩ := hA
  refine ⟨⟨(uA : Matrix ι ι ℝ)ᵀ, (↑uA⁻¹ : Matrix ι ι ℝ)ᵀ, ?_, ?_⟩, rfl⟩
  · rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one]
  · rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]

/-- The preconditioned system matrix `Z_p = M Q Ẑ Q G P Gᵀ Q Ẑ Q M`. -/
def preconditionedZ {ι : Type*} [Fintype ι]
    (M Q Z_hat G P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  M * Q * Z_hat * Q * G * P * Gᵀ * Q * Z_hat * Q * M

theorem preconditionedZ_def {ι : Type*} [Fintype ι]
    (M Q Z_hat G P : Matrix ι ι ℝ) :
    preconditionedZ M Q Z_hat G P = M * Q * Z_hat * Q * G * P * Gᵀ * Q * Z_hat * Q * M := by
  rw [preconditionedZ]

/-- Preconditioned linear system equivalence: `y` solves `Z_p *ᵥ y = (M Q Ẑ Q G P Gᵀ Q) *ᵥ rhs`
iff `x = (Q * M) *ᵥ y` solves `Ẑ *ᵥ x = rhs`. -/
theorem preconditioned_system_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Q Z_hat G P : Matrix ι ι ℝ}
    (hM : IsUnit M) (hQ : IsUnit Q) (hZ : IsUnit Z_hat) (hG : IsUnit G) (hP : IsUnit P)
    (y rhs : ι → ℝ) :
    preconditionedZ M Q Z_hat G P *ᵥ y = (M * Q * Z_hat * Q * G * P * Gᵀ * Q) *ᵥ rhs ↔
      Z_hat *ᵥ ((Q * M) *ᵥ y) = rhs := by
  have hL : IsUnit (M * Q * Z_hat * Q * G * P * Gᵀ * Q) :=
    ((((((hM.mul hQ).mul hZ).mul hQ).mul hG).mul hP).mul (isUnit_matrix_transpose hG)).mul hQ
  have hinj := Matrix.mulVec_injective_of_isUnit hL
  have hfact : preconditionedZ M Q Z_hat G P *ᵥ y =
      (M * Q * Z_hat * Q * G * P * Gᵀ * Q) *ᵥ (Z_hat *ᵥ ((Q * M) *ᵥ y)) := by
    simp only [preconditionedZ_def, ← mulVec_mulVec, mul_assoc]
  rw [hfact]
  exact hinj.eq_iff

/-- Orthonormal-basis factorization for the hypersingular Calderón product block. -/
theorem orthonormal_hypersingular_prod {n : ℕ}
    {M_V N₁₁ Δ_hat : Matrix (Fin n) (Fin n) ℝ} (hMu : IsUnit M_V) (hΔu : IsUnit Δ_hat) :
    M_V * N₁₁ * Δ_hat⁻¹ * N₁₁ * M_V =
      (M_V * N₁₁ * M_V) * (M_V * Δ_hat * M_V)⁻¹ * (M_V * N₁₁ * M_V) := by
  obtain ⟨uM, rfl⟩ := hMu
  obtain ⟨uΔ, rfl⟩ := hΔu
  let MV : Matrix (Fin n) (Fin n) ℝ := uM
  let MVi : Matrix (Fin n) (Fin n) ℝ := ↑uM⁻¹
  let Δ : Matrix (Fin n) (Fin n) ℝ := uΔ
  let Δi : Matrix (Fin n) (Fin n) ℝ := ↑uΔ⁻¹
  have h1 : MV * MVi = 1 := by simp [MV, MVi]
  have h2 : MVi * MV = 1 := by simp [MV, MVi]
  have hinv : (MV * Δ * MV)⁻¹ = MVi * Δi * MVi := by
    simp only [MV, MVi, Δ, Δi]
    rw [← Units.val_mul, ← Units.val_mul, ← Matrix.coe_units_inv, _root_.mul_inv_rev,
      _root_.mul_inv_rev, Units.val_mul, Units.val_mul, mul_assoc]
  rw [← Matrix.coe_units_inv uΔ]
  change MV * N₁₁ * Δi * N₁₁ * MV = (MV * N₁₁ * MV) * (MV * Δ * MV)⁻¹ * (MV * N₁₁ * MV)
  rw [hinv]
  calc
    MV * N₁₁ * Δi * N₁₁ * MV
      = MV * N₁₁ * (MV * MVi) * Δi * (MVi * MV) * N₁₁ * MV := by rw [h1, h2, mul_one, mul_one]
    _ = (MV * N₁₁ * MV) * (MVi * Δi * MVi) * (MV * N₁₁ * MV) := by simp only [mul_assoc]

/-- Orthonormal-basis factorization for the single-layer Calderón product block. -/
theorem orthonormal_singleLayer_prod {n : ℕ}
    {M_C S₁₁ G_lp M_D Δ_tilde : Matrix (Fin n) (Fin n) ℝ}
    (hMC_symm : M_C.IsSymm) (hMD_symm : M_D.IsSymm)
    (hMCu : IsUnit M_C) (hMDu : IsUnit M_D) (hGu : IsUnit G_lp) :
    M_C * S₁₁ * G_lp⁻¹ * Δ_tilde * G_lp⁻¹ᵀ * S₁₁ * M_C =
      (M_C * S₁₁ * M_C) * (M_D * G_lp * M_C)⁻¹ * (M_D * Δ_tilde * M_D) *
        (M_D * G_lp * M_C)⁻¹ᵀ * (M_C * S₁₁ * M_C) := by
  obtain ⟨uMC, rfl⟩ := hMCu
  obtain ⟨uMD, rfl⟩ := hMDu
  obtain ⟨uG, rfl⟩ := hGu
  let MC : Matrix (Fin n) (Fin n) ℝ := uMC
  let MCi : Matrix (Fin n) (Fin n) ℝ := ↑uMC⁻¹
  let MD : Matrix (Fin n) (Fin n) ℝ := uMD
  let MDi : Matrix (Fin n) (Fin n) ℝ := ↑uMD⁻¹
  let G : Matrix (Fin n) (Fin n) ℝ := uG
  let Gi : Matrix (Fin n) (Fin n) ℝ := ↑uG⁻¹
  have hMC : MC * MCi = 1 := by simp [MC, MCi]
  have hMD' : MDi * MD = 1 := by simp [MD, MDi]
  have hinv : (MD * G * MC)⁻¹ = MCi * Gi * MDi := by
    simp only [MC, MCi, MD, MDi, G, Gi]
    rw [← Units.val_mul, ← Units.val_mul, ← Matrix.coe_units_inv, _root_.mul_inv_rev,
      _root_.mul_inv_rev, Units.val_mul, Units.val_mul, mul_assoc]
  rw [← Matrix.coe_units_inv uG]
  change MC * S₁₁ * Gi * Δ_tilde * Giᵀ * S₁₁ * MC =
    (MC * S₁₁ * MC) * (MD * G * MC)⁻¹ * (MD * Δ_tilde * MD) * (MD * G * MC)⁻¹ᵀ * (MC * S₁₁ * MC)
  rw [hinv, transpose_mul, transpose_mul]
  have hMC_t : MCiᵀ * MC = 1 := by
    calc
      MCiᵀ * MC = MCiᵀ * MCᵀ := by rw [hMC_symm.eq]
      _ = (MC * MCi)ᵀ := (transpose_mul _ _).symm
      _ = 1 := by rw [hMC, transpose_one]
  have hMD_t : MD * MDiᵀ = 1 := by
    calc
      MD * MDiᵀ = MDᵀ * MDiᵀ := by rw [hMD_symm.eq]
      _ = (MDi * MD)ᵀ := (transpose_mul _ _).symm
      _ = 1 := by rw [hMD', transpose_one]
  calc
    MC * S₁₁ * Gi * Δ_tilde * Giᵀ * S₁₁ * MC
      = MC * S₁₁ * (MC * MCi) * Gi * (MDi * MD) * Δ_tilde * (MD * MDiᵀ) * Giᵀ *
          (MCiᵀ * MC) * S₁₁ * MC := by
        rw [hMC, hMD', hMD_t, hMC_t, mul_one, mul_one, mul_one, mul_one]
    _ = (MC * S₁₁ * MC) * (MCi * Gi * MDi) * (MD * Δ_tilde * MD) *
          (MDiᵀ * (Giᵀ * MCiᵀ)) * (MC * S₁₁ * MC) := by
        simp only [mul_assoc]

/-- **Refutation of the literal non-transposed Eq. (802) (`jcomp-template.tex:802`,
`arXiv:2211.01967v1`)**: using the untransposed factor `(M_D * G * M_C)⁻¹` on both sides fails
even with identity mass/layer matrices `M_C = M_D = S₁₁ = 1` and invertible `G` whenever `G` is
non-symmetric (`!![1, 1; 0, 1]`). -/
theorem not_orthonormal_singleLayer_prod_untransposed :
    ∃ (M_C S₁₁ G M_D Δ_tilde : Matrix (Fin 2) (Fin 2) ℝ),
      M_C.IsSymm ∧ M_D.IsSymm ∧ IsUnit M_C ∧ IsUnit M_D ∧ IsUnit G ∧
      M_C * S₁₁ * G⁻¹ * Δ_tilde * G⁻¹ᵀ * S₁₁ * M_C ≠
        (M_C * S₁₁ * M_C) * (M_D * G * M_C)⁻¹ * (M_D * Δ_tilde * M_D) *
          (M_D * G * M_C)⁻¹ * (M_C * S₁₁ * M_C) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let Ginv : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]
  have hG_inv_r : G * Ginv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, Ginv]
  have hG_inv_l : Ginv * G = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, Ginv]
  let uG : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨G, Ginv, hG_inv_r, hG_inv_l⟩
  have hG_inv : G⁻¹ = Ginv := by
    rw [show G = (uG : Matrix (Fin 2) (Fin 2) ℝ) from rfl, ← Matrix.coe_units_inv]; rfl
  refine ⟨1, 1, G, 1, 1, isSymm_one, isSymm_one, isUnit_one, isUnit_one, ⟨uG, rfl⟩, ?_⟩
  intro hEq
  simp only [Matrix.one_mul, Matrix.mul_one, hG_inv] at hEq
  have h01 := congr_fun (congr_fun hEq 0) 1
  simp [Ginv, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Similarity-transformed PCG matrix `M² Q Ẑ Q G P Gᵀ Q Ẑ Q` avoiding explicit matrix square
roots. -/
def pcgSimilarityMatrix {ι : Type*} [Fintype ι]
    (M Q Z_hat G P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (M * M) * Q * Z_hat * Q * G * P * Gᵀ * Q * Z_hat * Q

theorem pcgSimilarityMatrix_def {ι : Type*} [Fintype ι]
    (M Q Z_hat G P : Matrix ι ι ℝ) :
    pcgSimilarityMatrix M Q Z_hat G P =
      (M * M) * Q * Z_hat * Q * G * P * Gᵀ * Q * Z_hat * Q := by
  rw [pcgSimilarityMatrix]

/-- The PCG similarity transformation preserves the characteristic polynomial (and hence all
eigenvalues). -/
theorem pcg_similarity_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Q Z_hat G P : Matrix ι ι ℝ} (hM : IsUnit M) :
    (pcgSimilarityMatrix M Q Z_hat G P).charpoly =
      (preconditionedZ M Q Z_hat G P).charpoly := by
  obtain ⟨uM, rfl⟩ := hM
  have hconj : pcgSimilarityMatrix (uM : Matrix ι ι ℝ) Q Z_hat G P =
      (uM : Matrix ι ι ℝ) * preconditionedZ (uM : Matrix ι ι ℝ) Q Z_hat G P *
        (uM : Matrix ι ι ℝ)⁻¹ := by
    rw [← Matrix.coe_units_inv]
    simp only [pcgSimilarityMatrix_def, preconditionedZ_def, mul_assoc]
    simp
  rw [hconj]
  exact Matrix.charpoly_units_conj uM _

/-- Algebraic factorization `Z_p = (P_sqrt Gᵀ Q Ẑ Q M)ᵀ (P_sqrt Gᵀ Q Ẑ Q M)` when
`P = P_sqrtᵀ * P_sqrt` and `M, Q, Ẑ` are symmetric. -/
theorem preconditionedZ_eq_transpose_mul_self {ι : Type*} [Fintype ι]
    {M Q Z_hat G P P_sqrt : Matrix ι ι ℝ}
    (hM_symm : M.IsSymm) (hQ_symm : Q.IsSymm) (hZ_symm : Z_hat.IsSymm)
    (hP : P = P_sqrtᵀ * P_sqrt) :
    preconditionedZ M Q Z_hat G P =
      (P_sqrt * Gᵀ * Q * Z_hat * Q * M)ᵀ * (P_sqrt * Gᵀ * Q * Z_hat * Q * M) := by
  rw [preconditionedZ_def, hP]
  simp only [transpose_mul, transpose_transpose, hM_symm.eq, hQ_symm.eq, hZ_symm.eq, mul_assoc]

/-- Proposition 1: The preconditioned discrete system matrix `Z_p` is symmetric positive
definite when `P = P_sqrtᵀ * P_sqrt` with `P_sqrt` invertible and `M, Q, Ẑ, G` invertible
with `M, Q, Ẑ` symmetric. -/
theorem posDef_preconditionedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Q Z_hat G P P_sqrt : Matrix ι ι ℝ}
    (hM_symm : M.IsSymm) (hQ_symm : Q.IsSymm) (hZ_symm : Z_hat.IsSymm)
    (hM_unit : IsUnit M) (hQ_unit : IsUnit Q) (hZ_unit : IsUnit Z_hat)
    (hG_unit : IsUnit G) (hP_unit : IsUnit P_sqrt)
    (hP : P = P_sqrtᵀ * P_sqrt) :
    (preconditionedZ M Q Z_hat G P).PosDef := by
  rw [preconditionedZ_eq_transpose_mul_self hM_symm hQ_symm hZ_symm hP]
  set B := P_sqrt * Gᵀ * Q * Z_hat * Q * M
  have hB_unit : IsUnit B :=
    ((((hP_unit.mul (isUnit_matrix_transpose hG_unit)).mul hQ_unit).mul hZ_unit).mul hQ_unit).mul
      hM_unit
  simpa using Matrix.PosDef.conjTranspose_mul_self B (Matrix.mulVec_injective_of_isUnit hB_unit)

/-- Corollary of Proposition 1 when `P` is directly assumed positive definite. -/
theorem posDef_preconditionedMatrix_of_posDef_P {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M Q Z_hat G P : Matrix ι ι ℝ}
    (hM_symm : M.IsSymm) (hQ_symm : Q.IsSymm) (hZ_symm : Z_hat.IsSymm)
    (hM_unit : IsUnit M) (hQ_unit : IsUnit Q) (hZ_unit : IsUnit Z_hat)
    (hG_unit : IsUnit G) (hP : P.PosDef) :
    (preconditionedZ M Q Z_hat G P).PosDef := by
  set C := Gᵀ * Q * Z_hat * Q * M
  have hC_unit : IsUnit C :=
    ((((isUnit_matrix_transpose hG_unit).mul hQ_unit).mul hZ_unit).mul hQ_unit).mul hM_unit
  have hfact : preconditionedZ M Q Z_hat G P = Cᴴ * P * C := by
    simp only [C, preconditionedZ_def, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      transpose_transpose, hM_symm.eq, hQ_symm.eq, hZ_symm.eq, mul_assoc]
  rw [hfact]
  exact hP.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hC_unit)

end PreconditionedFormulation

/-! ### Section 4.3: Concrete Two-Compartment BEM Non-Vacuity Witness -/

section TwoCompartmentWitness

/-- Vertex DOF counts per interface (`2` vertices on each of the two interfaces) for the
two-compartment BEM witness. -/
abbrev twoCompNv : Fin 2 → ℕ := fun _ ↦ 2

/-- Cell DOF counts (`2` cells on the single interior interface) for the two-compartment BEM
witness. -/
abbrev twoCompNc : Fin 1 → ℕ := fun _ ↦ 2

/-- Insulating-exterior conductivity vector `(1, 1, 0)` for the two-compartment BEM witness. -/
def twoCompSigma : Fin 3 → ℝ := ![1, 1, 0]

/-- Concentric radii `(0.087, 0.092, 0.1)` used in `Q` for the two-compartment BEM witness. -/
def twoCompRadii : Fin 3 → ℝ := ![87 / 1000, 92 / 1000, 1 / 10]

/-- $2 \times 2$ discrete graph Laplacian matrix on two vertices for the two-compartment BEM
witness. -/
def twoCompLap2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else -1

private def twoCompSpd2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1

private def twoCompD00 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ : Fin 2 ↦ -(1 / 4 : ℝ)

private def twoCompD01 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ : Fin 2 ↦ -(1 / 2 : ℝ)

/-- Hypersingular block matrices $\mathbf{N}_{ij}$ ($2 \times 2$ per pair of interfaces) for the
two-compartment BEM witness. -/
def twoCompNmat (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if i.1 = 0 ∧ j.1 = 0 then twoCompLap2 + twoCompSpd2
  else if i.1 = 1 ∧ j.1 = 1 then twoCompLap2 + (2 : ℝ) • twoCompSpd2
  else (2 : ℝ) • twoCompSpd2

/-- Single-layer $2 \times 2$ block matrix $\mathbf{S}_{11}$ for the two-compartment BEM witness. -/
def twoCompSmat (_i _j : Fin 1) : Matrix (Fin 2) (Fin 2) ℝ := twoCompSpd2

/-- Double-layer $2 \times 2$ block matrices $\mathbf{D}_{1j}$ ($j \in \{0, 1\}$) for the
two-compartment BEM witness. -/
def twoCompDmat (_i : Fin 1) (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if j.1 = 0 then twoCompD00 else twoCompD01

/-- Adjoint double-layer $2 \times 2$ blocks $\mathbf{D}^*_{i1} = \mathbf{D}_{1i}^{\mathsf{T}}$ for
the two-compartment BEM witness. -/
def twoCompDstarMat (i : Fin 2) (j : Fin 1) : Matrix (Fin 2) (Fin 2) ℝ :=
  (twoCompDmat j i)ᵀ

private theorem twoCompNmat_adj (i j : Fin 2) : (twoCompNmat j i)ᵀ = twoCompNmat i j := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [twoCompNmat, twoCompLap2, twoCompSpd2]

private theorem twoCompSmat_adj (i j : Fin 1) : (twoCompSmat j i)ᵀ = twoCompSmat i j := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [twoCompSmat, twoCompSpd2]

private theorem posDef_twoCompZHat :
    (discreteSymmetricZ twoCompNv twoCompNc twoCompSigma twoCompNmat twoCompDstarMat
        twoCompDmat twoCompSmat +
      Matrix.vecMulVec (deflationVec twoCompNv twoCompNc 1)
        (deflationVec twoCompNv twoCompNc 1)).PosDef := by
  have hSymmZ : (discreteSymmetricZ twoCompNv twoCompNc twoCompSigma twoCompNmat twoCompDstarMat
      twoCompDmat twoCompSmat).IsSymm :=
    isSymm_discreteSymmetricZ twoCompNv twoCompNc twoCompSigma twoCompNmat twoCompDstarMat
      twoCompDmat twoCompSmat twoCompNmat_adj twoCompSmat_adj (fun _ _ ↦ rfl)
  have hSymm : (discreteSymmetricZ twoCompNv twoCompNc twoCompSigma twoCompNmat twoCompDstarMat
      twoCompDmat twoCompSmat +
    Matrix.vecMulVec (deflationVec twoCompNv twoCompNc 1)
      (deflationVec twoCompNv twoCompNc 1)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, hSymmZ.eq, Matrix.transpose_vecMulVec]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hSymm, fun x hx ↦ ?_⟩
  let x₀ : ℝ := x (Sum.inl ⟨0, 0⟩)
  let x₁ : ℝ := x (Sum.inl ⟨0, 1⟩)
  let x₂ : ℝ := x (Sum.inl ⟨1, 0⟩)
  let x₃ : ℝ := x (Sum.inl ⟨1, 1⟩)
  let x₄ : ℝ := x (Sum.inr ⟨0, 0⟩)
  let x₅ : ℝ := x (Sum.inr ⟨0, 1⟩)
  have hquad : star x ⬝ᵥ ((discreteSymmetricZ twoCompNv twoCompNc twoCompSigma twoCompNmat
      twoCompDstarMat twoCompDmat twoCompSmat +
      Matrix.vecMulVec (deflationVec twoCompNv twoCompNc 1)
        (deflationVec twoCompNv twoCompNc 1)) *ᵥ x) =
      (1 / 2 : ℝ) * ((x₀ + x₁) - (x₂ + x₃) + (x₄ + x₅)) ^ 2 +
      (5 / 2 : ℝ) * ((x₀ + x₁) - (x₂ + x₃)) ^ 2 +
      (x₂ + x₃) ^ 2 +
      3 * ((x₀ - x₁) - (x₂ - x₃) / 3) ^ 2 +
      (5 / 3 : ℝ) * (x₂ - x₃) ^ 2 +
      (5 / 2 : ℝ) * (x₄ + x₅) ^ 2 +
      (x₄ - x₅) ^ 2 := by
    simp [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_sigma,
      Fin.sum_univ_two, discreteSymmetricZ, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, symmNBlock, symmDstarBlock, symmDBlock,
      symmSBlock, Matrix.vecMulVec, deflationVec, outerInterfaceIdx, onesVec, twoCompNv,
      twoCompNc, twoCompSigma, twoCompNmat, twoCompDstarMat, twoCompDmat, twoCompSmat,
      twoCompLap2, twoCompSpd2, twoCompD00, twoCompD01, x₀, x₁, x₂, x₃, x₄, x₅]
    ring
  rw [hquad]
  have hsq1 : 0 ≤ (1 / 2 : ℝ) * ((x₀ + x₁) - (x₂ + x₃) + (x₄ + x₅)) ^ 2 := by positivity
  have hsq2 : 0 ≤ (5 / 2 : ℝ) * ((x₀ + x₁) - (x₂ + x₃)) ^ 2 := by positivity
  have hsq3 : 0 ≤ (x₂ + x₃) ^ 2 := sq_nonneg _
  have hsq4 : 0 ≤ 3 * ((x₀ - x₁) - (x₂ - x₃) / 3) ^ 2 := by positivity
  have hsq5 : 0 ≤ (5 / 3 : ℝ) * (x₂ - x₃) ^ 2 := by positivity
  have hsq6 : 0 ≤ (5 / 2 : ℝ) * (x₄ + x₅) ^ 2 := by positivity
  have hsq7 : 0 ≤ (x₄ - x₅) ^ 2 := sq_nonneg _
  by_contra! hle
  have ha2 : (5 / 2 : ℝ) * ((x₀ + x₁) - (x₂ + x₃)) ^ 2 = 0 := by linarith
  have ha3 : (x₂ + x₃) ^ 2 = 0 := by linarith
  have ha4 : 3 * ((x₀ - x₁) - (x₂ - x₃) / 3) ^ 2 = 0 := by linarith
  have ha5 : (5 / 3 : ℝ) * (x₂ - x₃) ^ 2 = 0 := by linarith
  have ha6 : (5 / 2 : ℝ) * (x₄ + x₅) ^ 2 = 0 := by linarith
  have ha7 : (x₄ - x₅) ^ 2 = 0 := by linarith
  have hdiff : (x₀ + x₁) - (x₂ + x₃) = 0 := by simpa using ha2
  have hs23 : x₂ + x₃ = 0 := sq_eq_zero_iff.mp ha3
  have hd0123 : (x₀ - x₁) - (x₂ - x₃) / 3 = 0 := by simpa using ha4
  have h23 : x₂ - x₃ = 0 := by simpa using ha5
  have hs45 : x₄ + x₅ = 0 := by simpa using ha6
  have hd45 : x₄ - x₅ = 0 := sq_eq_zero_iff.mp ha7
  apply hx
  ext (⟨i, m⟩ | ⟨i, m⟩)
  · fin_cases i <;> fin_cases m
    · change x₀ = 0; linarith
    · change x₁ = 0; linarith
    · change x₂ = 0; linarith
    · change x₃ = 0; linarith
  · fin_cases i; fin_cases m
    · change x₄ = 0; linarith
    · change x₅ = 0; linarith

/-- Joint non-vacuity witness on a concrete two-compartment BEM system (`N = 2`, `nv = ![2, 2]`,
`nc = ![2]`): the assembled matrix `Z` is symmetric and annihilates `nullspaceVec`, the stabilized
diagonal hypersingular block is symmetric positive definite, the deflated matrix `Ẑ = Z + ζ ζᵀ`
is symmetric positive definite and satisfies `deflated_system_iff`, and the preconditioned system
matrix `Z_p` satisfies `preconditioned_system_iff`, `pcg_similarity_charpoly`, and
`posDef_preconditionedMatrix`. -/
theorem exists_twoCompartmentBEM_nonvacuity_witness :
    let Z := discreteSymmetricZ twoCompNv twoCompNc twoCompSigma twoCompNmat twoCompDstarMat
      twoCompDmat twoCompSmat
    let z₀ := nullspaceVec twoCompNv twoCompNc
    let ζ := deflationVec twoCompNv twoCompNc 1
    let Z_hat := Z + Matrix.vecMulVec ζ ζ
    let Q := precondQ twoCompNv twoCompNc twoCompSigma twoCompRadii
    Z.IsSymm ∧ Z *ᵥ z₀ = 0 ∧ (stabilizedHypersingularDiag twoCompLap2 1).PosDef ∧
      Z_hat.PosDef ∧
      (∀ x₀ x : SymmIdx twoCompNv twoCompNc → ℝ,
        (Z *ᵥ x = Z *ᵥ x₀ ∧ dotProduct ζ x = 0) ↔ Z_hat *ᵥ x = Z *ᵥ x₀) ∧
      (∀ y rhs : SymmIdx twoCompNv twoCompNc → ℝ,
        preconditionedZ 1 Q Z_hat 1 1 *ᵥ y = (1 * Q * Z_hat * Q * 1 * 1 * 1ᵀ * Q) *ᵥ rhs ↔
          Z_hat *ᵥ ((Q * 1) *ᵥ y) = rhs) ∧
      (pcgSimilarityMatrix 1 Q Z_hat 1 1).charpoly =
        (preconditionedZ 1 Q Z_hat 1 1).charpoly ∧
      (preconditionedZ 1 Q Z_hat 1 1).PosDef := by
  intro Z z₀ ζ Z_hat Q
  have hSymmZ : Z.IsSymm :=
    isSymm_discreteSymmetricZ twoCompNv twoCompNc twoCompSigma twoCompNmat twoCompDstarMat
      twoCompDmat twoCompSmat twoCompNmat_adj twoCompSmat_adj (fun _ _ ↦ rfl)
  have hz₀ : Z *ᵥ z₀ = 0 := by
    ext (⟨i, m⟩ | ⟨i, m⟩)
    · fin_cases i <;> fin_cases m <;>
        simp [Z, z₀, discreteSymmetricZ, twoCompNv, mulVec, dotProduct, Fintype.sum_sum_type,
          Fintype.sum_sigma, Fin.sum_univ_two, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          symmNBlock_apply, twoCompSigma, twoCompNmat, twoCompLap2, twoCompSpd2] <;>
        norm_num
    · fin_cases i; fin_cases m <;>
        simp [Z, z₀, discreteSymmetricZ, twoCompNv, twoCompNc, mulVec, dotProduct,
          Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two, fromBlocks_apply₂₁,
          fromBlocks_apply₂₂, symmDBlock, twoCompDmat, twoCompD00, twoCompD01] <;>
        norm_num
  have hLap_psd : twoCompLap2.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> rfl, fun x ↦ ?_⟩
    simp [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, twoCompLap2]
    have hsq : 0 ≤ (x 0 - x 1) ^ 2 := sq_nonneg _
    nlinarith
  have hLap_ker : ∀ x : Fin 2 → ℝ, twoCompLap2 *ᵥ x = 0 → ∃ c : ℝ, x = c • onesVec 2 := by
    intro x hx
    refine ⟨x 0, ?_⟩
    have h0 := congrFun hx 0
    simp [mulVec, dotProduct, Fin.sum_univ_two, twoCompLap2] at h0
    ext i; fin_cases i <;> simp [onesVec_apply]; linarith
  have hNhat : (stabilizedHypersingularDiag twoCompLap2 1).PosDef :=
    posDef_stabilizedLaplaceMat hLap_psd hLap_ker (by simp [dotProduct])
  have hZhat_pd : Z_hat.PosDef := posDef_twoCompZHat
  have hZhat_unit : IsUnit Z_hat := hZhat_pd.isUnit
  have hζz₀ : dotProduct ζ z₀ ≠ 0 := by
    rw [dotProduct_deflationVec_nullspaceVec]
    simp [dotProduct]
  have hQ_symm : Q.IsSymm := isSymm_precondQ twoCompNv twoCompNc twoCompSigma twoCompRadii
  have hQ_unit : IsUnit Q := by
    refine isUnit_precondQ twoCompNv twoCompNc twoCompSigma twoCompRadii
      (fun i ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> norm_num [twoCompSigma]
    · fin_cases i <;> norm_num [twoCompRadii]
  exact ⟨hSymmZ, hz₀, hNhat, hZhat_pd,
    fun x₀ x ↦ deflated_system_iff hSymmZ hz₀ hζz₀ hZhat_unit,
    fun y rhs ↦ preconditioned_system_iff isUnit_one hQ_unit hZhat_unit isUnit_one isUnit_one y rhs,
    pcg_similarity_charpoly isUnit_one,
    posDef_preconditionedMatrix Matrix.isSymm_one hQ_symm hZhat_pd.isHermitian
      isUnit_one hQ_unit hZhat_unit isUnit_one isUnit_one (by simp)⟩

private def threeCompSigma : Fin 4 → ℝ := ![1, 1 / 20, 1, 0]

private def threeCompDmat (i : Fin 2) (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  if i.1 < j.1 then twoCompD01 else if i.1 = j.1 then twoCompD00 else 0

/-- Three-compartment (`N = 3`) non-vacuity witness for `mulVec_discreteSymmetricZ_nullspaceVec`:
demonstrates that the discrete nullspace theorem applies to a concrete symmetric `N = 3` system
(with physical insulating exterior `σ₃ = 0` and `2` DOFs per interface) whose strictly enclosed
non-adjacent double-layer block satisfies `Dmat 0 2 *ᵥ 1 = -(Gpp 0 *ᵥ 1) ≠ 0`. -/
theorem exists_threeCompartment_nullspace_witness :
    ∃ (nv : Fin 3 → ℕ) (nc : Fin 2 → ℕ) (σ : Fin 4 → ℝ)
      (Nmat : ∀ i j : Fin 3, Matrix (Fin (nv i)) (Fin (nv j)) ℝ)
      (DstarMat : ∀ i : Fin 3, ∀ j : Fin 2, Matrix (Fin (nv i)) (Fin (nc j)) ℝ)
      (Dmat : ∀ i : Fin 2, ∀ j : Fin 3, Matrix (Fin (nc i)) (Fin (nv j)) ℝ)
      (Smat : ∀ i j : Fin 2, Matrix (Fin (nc i)) (Fin (nc j)) ℝ)
      (Gpp : ∀ i : Fin 2, Matrix (Fin (nc i)) (Fin (nc i)) ℝ),
      (∀ i, nv i = 2) ∧ (∀ i, nc i = 2) ∧ σ (Fin.last 3) = 0 ∧
      (discreteSymmetricZ nv nc σ Nmat DstarMat Dmat Smat).IsSymm ∧
      discreteSymmetricZ nv nc σ Nmat DstarMat Dmat Smat *ᵥ nullspaceVec nv nc = 0 ∧
      Dmat 0 2 *ᵥ onesVec (nv 2) = -((Gpp 0) *ᵥ onesVec (nc 0)) ∧
      Dmat 0 2 *ᵥ onesVec (nv 2) ≠ 0 := by
  have hLap_symm : twoCompLap2ᵀ = twoCompLap2 := by
    ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hSpd_symm : twoCompSpd2ᵀ = twoCompSpd2 := by
    ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hLap_ones : twoCompLap2 *ᵥ onesVec 2 = 0 := by
    ext a; fin_cases a <;>
      simp [twoCompLap2, mulVec, dotProduct, Fin.sum_univ_two, onesVec_apply]
  have hD01_ones : twoCompD01 *ᵥ onesVec 2 = -((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ onesVec 2) := by
    ext a; fin_cases a <;>
      simp [twoCompD01, mulVec, dotProduct, onesVec_apply]
  have hD00_ones :
      twoCompD00 *ᵥ onesVec 2 = -((1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ onesVec 2)) := by
    ext a; fin_cases a <;>
      simp [twoCompD00, mulVec, dotProduct, onesVec_apply] <;>
      norm_num
  have hD02_eq :
      threeCompDmat 0 2 *ᵥ onesVec 2 = -((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ onesVec 2) := by
    have hlt : (0 : Fin 2).1 < (2 : Fin 3).1 := by decide
    simpa [threeCompDmat, hlt] using hD01_ones
  have hD02_ne : threeCompDmat 0 2 *ᵥ onesVec 2 ≠ 0 := by
    intro h
    have h0 := congrFun (hD02_eq.symm.trans h) 0
    simp [onesVec_apply] at h0
  refine ⟨fun _ ↦ 2, fun _ ↦ 2, threeCompSigma, fun _ _ ↦ twoCompLap2,
    fun i j ↦ (threeCompDmat j i)ᵀ, threeCompDmat, fun _ _ ↦ twoCompSpd2, fun _ ↦ 1,
    fun _ ↦ rfl, fun _ ↦ rfl, by simp [threeCompSigma], ?_, ?_, hD02_eq, hD02_ne⟩
  · exact isSymm_discreteSymmetricZ (fun _ ↦ 2) (fun _ ↦ 2) threeCompSigma
      (fun _ _ ↦ twoCompLap2) (fun i j ↦ (threeCompDmat j i)ᵀ) threeCompDmat
      (fun _ _ ↦ twoCompSpd2) (fun _ _ ↦ hLap_symm) (fun _ _ ↦ hSpd_symm) (fun _ _ ↦ rfl)
  · refine mulVec_discreteSymmetricZ_nullspaceVec (fun _ ↦ 2) (fun _ ↦ 2) threeCompSigma
      (fun _ _ ↦ twoCompLap2) (fun i j ↦ (threeCompDmat j i)ᵀ) threeCompDmat
      (fun _ _ ↦ twoCompSpd2) (fun _ ↦ 1) (fun _ _ ↦ hLap_ones) ?_ ?_ ?_
    · intro i j hij
      have hlt : i.1 < j.1 := by omega
      simpa [threeCompDmat, hlt] using hD01_ones
    · intro i j hij
      have hnotlt : ¬ i.1 < j.1 := by omega
      simpa [threeCompDmat, hnotlt, hij] using hD00_ones
    · intro i j hij
      have hnotlt : ¬ i.1 < j.1 := by omega
      have hne : i.1 ≠ j.1 := by omega
      simp [threeCompDmat, hnotlt, hne]

end TwoCompartmentWitness

end Papers.arxiv_2211_01967
