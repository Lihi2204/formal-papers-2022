module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Niccolò Pilloni and Claudio Saccon, "On an analytical method for the satellite problem revisited",
arXiv:2212.14243 (v1), https://arxiv.org/abs/2212.14243. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Symplectic Matrices, Hamilton's Equations, and Canonical Transformations

Formalization (under standard Lean axioms) of Appendix B (lines 1690–1806) and the first half
of Appendix A (lines 1117–1419) of Niccolò Pilloni and Claudio Saccon, *"On an analytical method
for the satellite problem revisited"*, `arXiv:2212.14243v1`
(`Satellite_revisited.tex`).

## Main declarations

- **Appendix B — Symplectic Matrices**:
  `symplectic_def_typo_counterexample` (line 1694 erratum witness for $M J M^t = M$ vs
  $M J M^t = J$), and Proposition B.2:
  `fromBlocks_mem_symplecticGroup_iff_rows`, `fromBlocks_mem_symplecticGroup_iff_cols`,
  `symplecticGroup_mul_mem`, `symplecticGroup_isUnit_det`, `symplecticGroup_inv_eq`,
  `symplecticGroup_inv_fromBlocks`, `symplecticGroup_transpose_mem`.
- **Appendix A — Phase Space, Hamilton's Equations & Canonical Transformations**:
  `PhaseSpace`, `phaseJ`, `phaseMatrix`, `jacobianMatrix`, `partialJacobianP`, `partialJacobianQ`,
  `partialGradP`, `partialGradQ`, `phaseGrad`, `IsSymplecticCLM`, Remark A.3
  (`isSymplecticCLM_fderiv_iff_rows`, `isSymplecticCLM_fderiv_iff_cols`),
  `IsHamiltonianSolution`, `IsForcedHamiltonianSolution`, `IsCanonicalTransform`, Theorem A.2
  (`isCanonicalTransform_of_isSymplecticCLM`), Remark A.4
  (`isForcedHamiltonianSolution_comp_symplectic`, `transformedForce_components`), and
  harmonic-oscillator witnesses (`harmonicOscillator_isHamiltonianSolution`,
  `forcedHarmonicOscillator_isForcedHamiltonianSolution`).

## Formalization Notes (`arXiv:2212.14243v1`)

- Appendix B Definition (line 1694) writes $M J M^t = M$ instead of $M J M^t = J$ (used in
  Eq. (14), line 1228, and line 1784); witnessed at $N = 1$ by `symplectic_def_typo_counterexample`.
- Line 1781 (proof of Proposition B.2) prints $-DC^t - CD^t$ instead of $DC^t - CD^t$.
-/

namespace Papers.arxiv_2212_14243

open Filter Matrix Metric Set Topology
open scoped ContDiff RealInnerProductSpace InnerProductSpace Gradient

@[expose] public section

/-! ### Part 1: Appendix B — Symplectic Matrices -/

section SymplecticMatrices

/-- Counterexample witness for the Appendix B definition typo (`arXiv:2212.14243v1`, line 1694)
writing `M J M^t = M` instead of `M J M^t = J`: at `N = 1`, the identity matrix belongs to
`Matrix.symplecticGroup (Fin 1) ℝ` (`1 * J * 1ᵀ = J ≠ 1`), whereas `0` satisfies `0 * J * 0ᵀ = 0`
but is not symplectic. -/
theorem symplectic_def_typo_counterexample :
    ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∈ Matrix.symplecticGroup (Fin 1) ℝ ∧
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) * Matrix.J (Fin 1) ℝ *
          (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)ᵀ = Matrix.J (Fin 1) ℝ ∧
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) * Matrix.J (Fin 1) ℝ *
          (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)ᵀ ≠ 1) ∧
    ((0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) * Matrix.J (Fin 1) ℝ *
        (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)ᵀ = 0 ∧
      (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∉ Matrix.symplecticGroup (Fin 1) ℝ) := by
  refine ⟨⟨one_mem _, by simp, fun h ↦ ?_⟩, by simp, fun h0 ↦ ?_⟩
  · have h0 := congrArg (fun M ↦ M (Sum.inl 0) (Sum.inl 0)) h
    simp [Matrix.J, Matrix.fromBlocks] at h0
  · rw [SymplecticGroup.mem_iff] at h0
    have h1 := congrArg (fun M ↦ M (Sum.inr 0) (Sum.inl 0)) h0
    simp [Matrix.J, Matrix.fromBlocks] at h1

section PropB2

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Row-block
characterization of symplectic matrices. -/
theorem fromBlocks_mem_symplecticGroup_iff_rows (A B C D : Matrix ι ι R) :
    Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup ι R ↔
      A * Bᵀ = B * Aᵀ ∧ C * Dᵀ = D * Cᵀ ∧ A * Dᵀ - B * Cᵀ = 1 := by
  rw [SymplecticGroup.mem_iff]
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero, Matrix.neg_mul,
    ← sub_eq_add_neg, Matrix.fromBlocks_inj]
  refine ⟨fun ⟨h11, h12, _, h22⟩ ↦ ⟨(sub_eq_zero.mp h11).symm,
      (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h22)).symm,
      neg_inj.mp (by simpa [sub_eq_add_neg, add_comm] using h12)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨sub_eq_zero.mpr h1.symm, by rw [← neg_sub, h3],
      by simpa [Matrix.transpose_sub, Matrix.transpose_mul] using congrArg Matrix.transpose h3,
      sub_eq_zero.mpr h2.symm⟩⟩

/-- Column-block
characterization of symplectic matrices. -/
theorem fromBlocks_mem_symplecticGroup_iff_cols (A B C D : Matrix ι ι R) :
    Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup ι R ↔
      Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D - Cᵀ * B = 1 :=
  SymplecticGroup.fromBlocks_mem_iff

/-- The product of two
symplectic matrices is symplectic. -/
theorem symplecticGroup_mul_mem {M M₁ : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (hM : M ∈ Matrix.symplecticGroup ι R) (hM₁ : M₁ ∈ Matrix.symplecticGroup ι R) :
    M * M₁ ∈ Matrix.symplecticGroup ι R :=
  (Matrix.symplecticGroup ι R).mul_mem hM hM₁

/-- Every symplectic matrix
has unit determinant (and hence is invertible). -/
theorem symplecticGroup_isUnit_det {M : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (hM : M ∈ Matrix.symplecticGroup ι R) : IsUnit M.det :=
  SymplecticGroup.symplectic_det hM

/-- The inverse of a
symplectic matrix `M` equals `-J * Mᵀ * J`. -/
theorem symplecticGroup_inv_eq {M : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (hM : M ∈ Matrix.symplecticGroup ι R) :
    M⁻¹ = -Matrix.J ι R * Mᵀ * Matrix.J ι R := by
  simpa using SymplecticGroup.inv_eq_symplectic_inv M hM

/-- Block-matrix formula for
the inverse of a symplectic matrix `fromBlocks A B C D`. -/
theorem symplecticGroup_inv_fromBlocks {A B C D : Matrix ι ι R}
    (hM : Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup ι R) :
    (Matrix.fromBlocks A B C D)⁻¹ = Matrix.fromBlocks Dᵀ (-Bᵀ) (-Cᵀ) Aᵀ := by
  rw [symplecticGroup_inv_eq hM]
  simp [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]

/-- The transpose of a
symplectic matrix is symplectic. -/
theorem symplecticGroup_transpose_mem {M : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (hM : M ∈ Matrix.symplecticGroup ι R) : Mᵀ ∈ Matrix.symplecticGroup ι R :=
  SymplecticGroup.transpose_mem hM

end PropB2

end SymplecticMatrices

/-! ### Part 2: Appendix A — Phase Space, Canonical Transformations, and Generating Functions -/

section PhaseSpaceBasics

/-- Phase space $\mathbb{R}^N \times \mathbb{R}^N$ modeled on Euclidean spaces, with points
`v = (p, q)` (`p` momentum, `q` coordinate) matching Appendix A of `arXiv:2212.14243v1`. -/
abbrev PhaseSpace (N : ℕ) := EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)

variable {N M : ℕ}

/-- Standard symplectic matrix operator $J(p, q) = (-q, p)$ on `PhaseSpace N`, matching
$J = \begin{pmatrix} 0 & -I_N \\ I_N & 0 \end{pmatrix}$ in Appendix A. -/
noncomputable def phaseJ (N : ℕ) : PhaseSpace N →L[ℝ] PhaseSpace N :=
  (-ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))).prod
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))

/-- Definitional equation for `phaseJ`. -/
theorem phaseJ_def (N : ℕ) :
    phaseJ N =
      (-ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))).prod
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))) := rfl

@[simp, grind =]
theorem phaseJ_apply (v : PhaseSpace N) : phaseJ N v = (-v.2, v.1) := rfl

/-- `J^2 = -I` on `PhaseSpace N`. -/
@[simp, grind =]
theorem phaseJ_comp_phaseJ : phaseJ N ∘L phaseJ N = -1 := by
  ext v <;> simp

/-- `phaseJ` applied twice gives `-v`. -/
@[grind =]
theorem phaseJ_phaseJ (v : PhaseSpace N) : phaseJ N (phaseJ N v) = -v := by
  ext <;> simp

/-- Canonical matrix of a continuous linear map `A : EuclideanSpace ℝ (Fin N) →L[ℝ]
EuclideanSpace ℝ (Fin M)` in the standard orthonormal bases `EuclideanSpace.basisFun`. -/
noncomputable def euclideanCLMMatrix (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)) :
    Matrix (Fin M) (Fin N) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin M) ℝ).toBasis A.toLinearMap

/-- Definitional equation for `euclideanCLMMatrix`. -/
theorem euclideanCLMMatrix_def (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)) :
    euclideanCLMMatrix A =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin M) ℝ).toBasis A.toLinearMap := rfl

@[simp, grind =]
theorem toEuclideanLin_euclideanCLMMatrix
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)) :
    Matrix.toEuclideanLin (euclideanCLMMatrix A) = A.toLinearMap := by
  rw [euclideanCLMMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_toMatrix _ _ _

@[simp, grind =]
theorem euclideanCLMMatrix_toEuclideanLin (A : Matrix (Fin M) (Fin N) ℝ) :
    euclideanCLMMatrix (Matrix.toEuclideanLin A).toContinuousLinearMap = A := by
  rw [euclideanCLMMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact LinearMap.toMatrix_toLin _ _ A

@[simp, grind =]
theorem euclideanCLMMatrix_id :
    euclideanCLMMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) = 1 := by
  rw [euclideanCLMMatrix_def]
  exact LinearMap.toMatrix_id (v₁ := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis)

@[simp, grind =]
theorem euclideanCLMMatrix_zero :
    euclideanCLMMatrix (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)) = 0 := by
  simp [euclideanCLMMatrix_def]

@[simp, grind =]
theorem euclideanCLMMatrix_neg (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)) :
    euclideanCLMMatrix (-A) = -euclideanCLMMatrix A := by
  simp [euclideanCLMMatrix_def]

@[simp, grind =]
theorem euclideanCLMMatrix_add (A B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)) :
    euclideanCLMMatrix (A + B) = euclideanCLMMatrix A + euclideanCLMMatrix B := by
  simp [euclideanCLMMatrix_def]

@[simp, grind =]
theorem euclideanCLMMatrix_sub (A B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)) :
    euclideanCLMMatrix (A - B) = euclideanCLMMatrix A - euclideanCLMMatrix B := by
  simp [euclideanCLMMatrix_def]

@[simp, grind =]
theorem euclideanCLMMatrix_comp {K : ℕ}
    (A : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin K))
    (B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)) :
    euclideanCLMMatrix (A ∘L B) = euclideanCLMMatrix A * euclideanCLMMatrix B := by
  rw [euclideanCLMMatrix_def, euclideanCLMMatrix_def, euclideanCLMMatrix_def]
  exact LinearMap.toMatrix_comp (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin M) ℝ).toBasis (EuclideanSpace.basisFun (Fin K) ℝ).toBasis
    A.toLinearMap B.toLinearMap

@[simp, grind =]
theorem euclideanCLMMatrix_adjoint
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)) :
    euclideanCLMMatrix (ContinuousLinearMap.adjoint A) = (euclideanCLMMatrix A)ᵀ := by
  rw [euclideanCLMMatrix_def, euclideanCLMMatrix_def]
  have h1 : (ContinuousLinearMap.adjoint A).toLinearMap =
      LinearMap.adjoint A.toLinearMap := rfl
  rw [h1]
  simpa using LinearMap.toMatrix_adjoint (EuclideanSpace.basisFun (Fin N) ℝ)
    (EuclideanSpace.basisFun (Fin M) ℝ) A.toLinearMap

theorem euclideanCLMMatrix_apply_mulVec
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) :
    WithLp.toLp 2 (euclideanCLMMatrix A *ᵥ x.ofLp) = A x := by
  have h := congrArg (fun (L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin M)) ↦ L x)
    (toEuclideanLin_euclideanCLMMatrix A)
  exact h

@[simp, grind =]
theorem euclideanCLMMatrix_ofLp_apply
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) :
    (A x).ofLp = euclideanCLMMatrix A *ᵥ x.ofLp := by
  have h := congrArg WithLp.ofLp (euclideanCLMMatrix_apply_mulVec A x)
  exact h.symm

/-- Standard product basis on `PhaseSpace N` indexed by `Fin N ⊕ Fin N`. -/
noncomputable def phaseBasis (N : ℕ) : Module.Basis (Fin N ⊕ Fin N) ℝ (PhaseSpace N) :=
  (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin N) ℝ).toBasis

/-- Matrix representation of a continuous linear endomorphism `L : PhaseSpace N →L[ℝ] PhaseSpace N`
with respect to the split basis `(p, q)`. -/
noncomputable def phaseMatrix (L : PhaseSpace N →L[ℝ] PhaseSpace N) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  LinearMap.toMatrix (phaseBasis N) (phaseBasis N) L.toLinearMap

/-- Definitional equation for `phaseMatrix`. -/
theorem phaseMatrix_def (L : PhaseSpace N →L[ℝ] PhaseSpace N) :
    phaseMatrix L = LinearMap.toMatrix (phaseBasis N) (phaseBasis N) L.toLinearMap := rfl

private lemma phaseMatrix_eq_fromBlocks_aux (L : PhaseSpace N →L[ℝ] PhaseSpace N) :
    phaseMatrix L = Matrix.fromBlocks
      (euclideanCLMMatrix ((ContinuousLinearMap.fst ℝ _ _).comp (L.comp (.inl ℝ _ _))))
      (euclideanCLMMatrix ((ContinuousLinearMap.fst ℝ _ _).comp (L.comp (.inr ℝ _ _))))
      (euclideanCLMMatrix ((ContinuousLinearMap.snd ℝ _ _).comp (L.comp (.inl ℝ _ _))))
      (euclideanCLMMatrix ((ContinuousLinearMap.snd ℝ _ _).comp (L.comp (.inr ℝ _ _)))) := by
  ext i j
  cases i <;> cases j <;>
    simp [phaseMatrix_def, phaseBasis, euclideanCLMMatrix_def, LinearMap.toMatrix_apply]

@[simp, grind =]
theorem phaseMatrix_id : phaseMatrix (ContinuousLinearMap.id ℝ (PhaseSpace N)) = 1 := by
  rw [phaseMatrix_def]
  exact LinearMap.toMatrix_id (v₁ := phaseBasis N)

@[simp, grind =]
theorem phaseMatrix_one : phaseMatrix (1 : PhaseSpace N →L[ℝ] PhaseSpace N) = 1 := phaseMatrix_id

@[simp, grind =]
theorem phaseMatrix_comp (L₁ L₂ : PhaseSpace N →L[ℝ] PhaseSpace N) :
    phaseMatrix (L₁ ∘L L₂) = phaseMatrix L₁ * phaseMatrix L₂ := by
  rw [phaseMatrix_def, phaseMatrix_def, phaseMatrix_def]
  exact LinearMap.toMatrix_comp (phaseBasis N) (phaseBasis N) (phaseBasis N)
    L₁.toLinearMap L₂.toLinearMap

@[simp, grind =]
theorem phaseMatrix_neg (L : PhaseSpace N →L[ℝ] PhaseSpace N) :
    phaseMatrix (-L) = -phaseMatrix L := by simp [phaseMatrix_def]

@[simp, grind =]
theorem phaseMatrix_add (L₁ L₂ : PhaseSpace N →L[ℝ] PhaseSpace N) :
    phaseMatrix (L₁ + L₂) = phaseMatrix L₁ + phaseMatrix L₂ := by simp [phaseMatrix_def]

@[simp, grind =]
theorem phaseMatrix_sub (L₁ L₂ : PhaseSpace N →L[ℝ] PhaseSpace N) :
    phaseMatrix (L₁ - L₂) = phaseMatrix L₁ - phaseMatrix L₂ := by simp [phaseMatrix_def]

/-- `phaseMatrix (phaseJ N) = Matrix.J (Fin N) ℝ`, matching the sign convention of Appendix A. -/
@[simp, grind =]
theorem phaseMatrix_phaseJ : phaseMatrix (phaseJ N) = Matrix.J (Fin N) ℝ := by
  rw [phaseMatrix_eq_fromBlocks_aux, Matrix.J]
  have h11 : (ContinuousLinearMap.fst ℝ _ _).comp ((phaseJ N).comp (.inl ℝ _ _)) = 0 := by
    ext x; simp
  have h12 : (ContinuousLinearMap.fst ℝ _ _).comp ((phaseJ N).comp (.inr ℝ _ _)) =
      -ContinuousLinearMap.id ℝ _ := by ext x; simp
  have h21 : (ContinuousLinearMap.snd ℝ _ _).comp ((phaseJ N).comp (.inl ℝ _ _)) =
      ContinuousLinearMap.id ℝ _ := by ext x; simp
  have h22 : (ContinuousLinearMap.snd ℝ _ _).comp ((phaseJ N).comp (.inr ℝ _ _)) = 0 := by
    ext x; simp
  simp [h11, h12, h21, h22]

theorem phaseMatrix_fromBlocks (L : PhaseSpace N →L[ℝ] PhaseSpace N) :
    phaseMatrix L = Matrix.fromBlocks
      (euclideanCLMMatrix ((ContinuousLinearMap.fst ℝ _ _).comp (L.comp (.inl ℝ _ _))))
      (euclideanCLMMatrix ((ContinuousLinearMap.fst ℝ _ _).comp (L.comp (.inr ℝ _ _))))
      (euclideanCLMMatrix ((ContinuousLinearMap.snd ℝ _ _).comp (L.comp (.inl ℝ _ _))))
      (euclideanCLMMatrix ((ContinuousLinearMap.snd ℝ _ _).comp (L.comp (.inr ℝ _ _)))) :=
  phaseMatrix_eq_fromBlocks_aux L

theorem phaseMatrix_injective : Function.Injective (@phaseMatrix N) := by
  intro L₁ L₂ h
  apply ContinuousLinearMap.coe_injective
  exact (LinearMap.toMatrix (phaseBasis N) (phaseBasis N)).injective h

/-- Block decomposition of `L : PhaseSpace N →L[ℝ] PhaseSpace N`:
`L (u, v) = (L₁₁ u + L₁₂ v, L₂₁ u + L₂₂ v)`. -/
theorem clm_phase_apply_split (L : PhaseSpace N →L[ℝ] PhaseSpace N)
    (u v : EuclideanSpace ℝ (Fin N)) :
    L (u, v) =
      ((ContinuousLinearMap.fst ℝ _ _).comp (L.comp (ContinuousLinearMap.inl ℝ _ _)) u +
          (ContinuousLinearMap.fst ℝ _ _).comp (L.comp (ContinuousLinearMap.inr ℝ _ _)) v,
        (ContinuousLinearMap.snd ℝ _ _).comp (L.comp (ContinuousLinearMap.inl ℝ _ _)) u +
          (ContinuousLinearMap.snd ℝ _ _).comp (L.comp (ContinuousLinearMap.inr ℝ _ _)) v) := by
  have hsum : (u, v) = (u, (0 : EuclideanSpace ℝ (Fin N))) + (0, v) := by ext <;> simp
  conv_lhs => rw [hsum, map_add]
  ext i <;> simp

private lemma phaseMatrix_apply_sumElim (L : PhaseSpace N →L[ℝ] PhaseSpace N)
    (u : PhaseSpace N) :
    phaseMatrix L *ᵥ Sum.elim u.1.ofLp u.2.ofLp = Sum.elim (L u).1.ofLp (L u).2.ofLp := by
  rw [phaseMatrix_fromBlocks, Matrix.fromBlocks_mulVec]
  have hL := clm_phase_apply_split L u.1 u.2
  change L u = _ at hL
  rw [hL]; ext i
  cases i with
  | inl i =>
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_def, Pi.add_apply,
      ← euclideanCLMMatrix_ofLp_apply]
    rfl
  | inr i =>
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_def, Pi.add_apply,
      ← euclideanCLMMatrix_ofLp_apply]
    rfl

/-- Adjoint of a block continuous linear map on `PhaseSpace N`: its matrix is `(phaseMatrix L)ᵀ`. -/
noncomputable def phaseTranspose (L : PhaseSpace N →L[ℝ] PhaseSpace N) :
    PhaseSpace N →L[ℝ] PhaseSpace N :=
  let L11 := ContinuousLinearMap.adjoint
    ((ContinuousLinearMap.fst ℝ _ _).comp (L.comp (ContinuousLinearMap.inl ℝ _ _)))
  let L12 := ContinuousLinearMap.adjoint
    ((ContinuousLinearMap.snd ℝ _ _).comp (L.comp (ContinuousLinearMap.inl ℝ _ _)))
  let L21 := ContinuousLinearMap.adjoint
    ((ContinuousLinearMap.fst ℝ _ _).comp (L.comp (ContinuousLinearMap.inr ℝ _ _)))
  let L22 := ContinuousLinearMap.adjoint
    ((ContinuousLinearMap.snd ℝ _ _).comp (L.comp (ContinuousLinearMap.inr ℝ _ _)))
  (L11.comp (ContinuousLinearMap.fst ℝ _ _) + L12.comp (ContinuousLinearMap.snd ℝ _ _)).prod
    (L21.comp (ContinuousLinearMap.fst ℝ _ _) + L22.comp (ContinuousLinearMap.snd ℝ _ _))

@[simp, grind =]
theorem phaseMatrix_phaseTranspose (L : PhaseSpace N →L[ℝ] PhaseSpace N) :
    phaseMatrix (phaseTranspose L) = (phaseMatrix L)ᵀ := by
  rw [phaseMatrix_fromBlocks, phaseMatrix_fromBlocks, Matrix.fromBlocks_transpose]
  congr 1 <;>
    (rw [← euclideanCLMMatrix_adjoint]; congr 1; exact ContinuousLinearMap.ext fun x ↦ by
      simp [phaseTranspose])

@[simp, grind =]
theorem inner_phaseTranspose (L : PhaseSpace N →L[ℝ] PhaseSpace N) (u v : PhaseSpace N) :
    ⟪u.1, (phaseTranspose L v).1⟫_ℝ + ⟪u.2, (phaseTranspose L v).2⟫_ℝ =
      ⟪(L u).1, v.1⟫_ℝ + ⟪(L u).2, v.2⟫_ℝ := by
  rw [clm_phase_apply_split L u.1 u.2]
  simp only [phaseTranspose, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  ring

/-- Jacobian matrix of `f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)` at `x`. -/
noncomputable def jacobianMatrix (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) : Matrix (Fin M) (Fin N) ℝ :=
  euclideanCLMMatrix (fderiv ℝ f x)

/-- Definitional equation for `jacobianMatrix`. -/
theorem jacobianMatrix_def (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) :
    jacobianMatrix f x = euclideanCLMMatrix (fderiv ℝ f x) := rfl

/-- Partial Jacobian matrix `∂f/∂p(p, q)` with respect to the momentum variable `p`. -/
noncomputable def partialJacobianP (f : PhaseSpace N → EuclideanSpace ℝ (Fin M))
    (v : PhaseSpace N) : Matrix (Fin M) (Fin N) ℝ :=
  jacobianMatrix (fun p ↦ f (p, v.2)) v.1

/-- Definitional equation for `partialJacobianP`. -/
theorem partialJacobianP_def (f : PhaseSpace N → EuclideanSpace ℝ (Fin M)) (v : PhaseSpace N) :
    partialJacobianP f v = jacobianMatrix (fun p ↦ f (p, v.2)) v.1 := rfl

/-- Partial Jacobian matrix `∂f/∂q(p, q)` with respect to the coordinate variable `q`. -/
noncomputable def partialJacobianQ (f : PhaseSpace N → EuclideanSpace ℝ (Fin M))
    (v : PhaseSpace N) : Matrix (Fin M) (Fin N) ℝ :=
  jacobianMatrix (fun q ↦ f (v.1, q)) v.2

/-- Definitional equation for `partialJacobianQ`. -/
theorem partialJacobianQ_def (f : PhaseSpace N → EuclideanSpace ℝ (Fin M)) (v : PhaseSpace N) :
    partialJacobianQ f v = jacobianMatrix (fun q ↦ f (v.1, q)) v.2 := rfl

/-- Partial Fréchet derivative along the first (`p`) factor of `PhaseSpace N`. -/
theorem fderiv_comp_inl_eq (f : PhaseSpace N → EuclideanSpace ℝ (Fin M)) (v : PhaseSpace N)
    (hf : DifferentiableAt ℝ f v) :
    (fderiv ℝ f v).comp (ContinuousLinearMap.inl ℝ _ _) =
      fderiv ℝ (fun p ↦ f (p, v.2)) v.1 :=
  (hf.hasFDerivAt.comp v.1 (hasFDerivAt_prodMk_left v.1 v.2)).fderiv.symm

/-- Partial Fréchet derivative along the second (`q`) factor of `PhaseSpace N`. -/
theorem fderiv_comp_inr_eq (f : PhaseSpace N → EuclideanSpace ℝ (Fin M)) (v : PhaseSpace N)
    (hf : DifferentiableAt ℝ f v) :
    (fderiv ℝ f v).comp (ContinuousLinearMap.inr ℝ _ _) =
      fderiv ℝ (fun q ↦ f (v.1, q)) v.2 :=
  (hf.hasFDerivAt.comp v.2 (hasFDerivAt_prodMk_right v.1 v.2)).fderiv.symm

/-- Block form of `phaseMatrix (fderiv ℝ Φ v)` in terms of `partialJacobianP` and
`partialJacobianQ`. -/
theorem phaseMatrix_fderiv_eq_fromBlocks {Φ : PhaseSpace N → PhaseSpace N} {v : PhaseSpace N}
    (hΦ : DifferentiableAt ℝ Φ v) :
    phaseMatrix (fderiv ℝ Φ v) = Matrix.fromBlocks
      (partialJacobianP (Prod.fst ∘ Φ) v) (partialJacobianQ (Prod.fst ∘ Φ) v)
      (partialJacobianP (Prod.snd ∘ Φ) v) (partialJacobianQ (Prod.snd ∘ Φ) v) := by
  have h1 := differentiableAt_fst.comp v hΦ
  have h2 := differentiableAt_snd.comp v hΦ
  have hfst : (ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ Φ v) = fderiv ℝ (Prod.fst ∘ Φ) v :=
    (hasFDerivAt_fst.comp v hΦ.hasFDerivAt).fderiv.symm
  have hsnd : (ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ Φ v) = fderiv ℝ (Prod.snd ∘ Φ) v :=
    (hasFDerivAt_snd.comp v hΦ.hasFDerivAt).fderiv.symm
  rw [phaseMatrix_fromBlocks, ← ContinuousLinearMap.comp_assoc, hfst,
    ← ContinuousLinearMap.comp_assoc, hfst, ← ContinuousLinearMap.comp_assoc, hsnd,
    ← ContinuousLinearMap.comp_assoc, hsnd, fderiv_comp_inl_eq _ v h1,
    fderiv_comp_inr_eq _ v h1, fderiv_comp_inl_eq _ v h2, fderiv_comp_inr_eq _ v h2]
  rfl

/-- Partial gradient `∇_p H(p, q)` of a scalar function `H : PhaseSpace N → ℝ`. -/
noncomputable def partialGradP (H : PhaseSpace N → ℝ) (v : PhaseSpace N) :
    EuclideanSpace ℝ (Fin N) :=
  ∇ (fun p ↦ H (p, v.2)) v.1

/-- Definitional equation for `partialGradP`. -/
theorem partialGradP_def (H : PhaseSpace N → ℝ) (v : PhaseSpace N) :
    partialGradP H v = ∇ (fun p ↦ H (p, v.2)) v.1 := rfl

/-- Partial gradient `∇_q H(p, q)` of a scalar function `H : PhaseSpace N → ℝ`. -/
noncomputable def partialGradQ (H : PhaseSpace N → ℝ) (v : PhaseSpace N) :
    EuclideanSpace ℝ (Fin N) :=
  ∇ (fun q ↦ H (v.1, q)) v.2

/-- Definitional equation for `partialGradQ`. -/
theorem partialGradQ_def (H : PhaseSpace N → ℝ) (v : PhaseSpace N) :
    partialGradQ H v = ∇ (fun q ↦ H (v.1, q)) v.2 := rfl

/-- Phase-space gradient `∇ H(p, q) = (∇_p H(p, q), ∇_q H(p, q))` on `PhaseSpace N`. -/
noncomputable def phaseGrad (H : PhaseSpace N → ℝ) (v : PhaseSpace N) : PhaseSpace N :=
  (partialGradP H v, partialGradQ H v)

/-- Definitional equation for `phaseGrad`. -/
theorem phaseGrad_def (H : PhaseSpace N → ℝ) (v : PhaseSpace N) :
    phaseGrad H v = (partialGradP H v, partialGradQ H v) := rfl

@[simp, grind =]
theorem phaseGrad_fst (H : PhaseSpace N → ℝ) (v : PhaseSpace N) :
    (phaseGrad H v).1 = partialGradP H v := rfl

@[simp, grind =]
theorem phaseGrad_snd (H : PhaseSpace N → ℝ) (v : PhaseSpace N) :
    (phaseGrad H v).2 = partialGradQ H v := rfl

@[simp, grind =]
theorem phaseJ_phaseGrad (H : PhaseSpace N → ℝ) (v : PhaseSpace N) :
    phaseJ N (phaseGrad H v) = (-partialGradQ H v, partialGradP H v) := rfl

/-- Fréchet derivative of `H : PhaseSpace N → ℝ` expressed in terms of its partial gradients
`partialGradP H v` and `partialGradQ H v`. -/
theorem hasFDerivAt_phaseGrad {H : PhaseSpace N → ℝ} {v : PhaseSpace N}
    (hH : DifferentiableAt ℝ H v) :
    HasFDerivAt H
      ((innerSL ℝ (partialGradP H v)).coprod (innerSL ℝ (partialGradQ H v))) v := by
  have hp : (fderiv ℝ H v).comp (ContinuousLinearMap.inl ℝ _ _) = innerSL ℝ (partialGradP H v) := by
    have h1 : HasFDerivAt (fun p ↦ H (p, v.2))
        ((fderiv ℝ H v).comp (ContinuousLinearMap.inl ℝ _ _)) v.1 :=
      hH.hasFDerivAt.comp v.1 (hasFDerivAt_prodMk_left v.1 v.2)
    have h2 : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (partialGradP H v) =
        fderiv ℝ (fun p ↦ H (p, v.2)) v.1 := by rw [partialGradP_def, toDual_gradient]
    rw [← h1.fderiv, ← h2]; rfl
  have hq : (fderiv ℝ H v).comp (ContinuousLinearMap.inr ℝ _ _) = innerSL ℝ (partialGradQ H v) := by
    have h1 : HasFDerivAt (fun q ↦ H (v.1, q))
        ((fderiv ℝ H v).comp (ContinuousLinearMap.inr ℝ _ _)) v.2 :=
      hH.hasFDerivAt.comp v.2 (hasFDerivAt_prodMk_right v.1 v.2)
    have h2 : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (partialGradQ H v) =
        fderiv ℝ (fun q ↦ H (v.1, q)) v.2 := by rw [partialGradQ_def, toDual_gradient]
    rw [← h1.fderiv, ← h2]; rfl
  have heq : (innerSL ℝ (partialGradP H v)).coprod (innerSL ℝ (partialGradQ H v)) =
      fderiv ℝ H v := by rw [← hp, ← hq]; ext x <;> simp
  exact heq ▸ hH.hasFDerivAt

theorem fderiv_phaseGrad_eq {H : PhaseSpace N → ℝ} {v : PhaseSpace N}
    (hH : DifferentiableAt ℝ H v) :
    fderiv ℝ H v = (innerSL ℝ (partialGradP H v)).coprod (innerSL ℝ (partialGradQ H v)) :=
  (hasFDerivAt_phaseGrad hH).fderiv

/-- Chain rule for `phaseGrad (K ∘ Φ)` in terms of `phaseTranspose (fderiv ℝ Φ v)`. -/
theorem phaseGrad_comp {K : PhaseSpace N → ℝ} {Φ : PhaseSpace N → PhaseSpace N}
    {v : PhaseSpace N} (hK : DifferentiableAt ℝ K (Φ v)) (hΦ : DifferentiableAt ℝ Φ v) :
    phaseGrad (K ∘ Φ) v = phaseTranspose (fderiv ℝ Φ v) (phaseGrad K (Φ v)) := by
  have hf := ((hasFDerivAt_phaseGrad hK).comp v hΦ.hasFDerivAt).unique
    (hasFDerivAt_phaseGrad (hK.comp v hΦ))
  set L := fderiv ℝ Φ v
  have h1 : ∀ u, ⟪partialGradP (K ∘ Φ) v, u⟫_ℝ = ⟪(phaseTranspose L (phaseGrad K (Φ v))).1, u⟫_ℝ :=
    fun u ↦ by
      have hu := congrArg (fun (T : PhaseSpace N →L[ℝ] ℝ) ↦ T (u, 0)) hf
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
        innerSL_apply_apply, map_zero, add_zero] at hu
      have hs : L (u, 0) = ((ContinuousLinearMap.fst ℝ _ _).comp (L.comp (.inl ℝ _ _)) u,
          (ContinuousLinearMap.snd ℝ _ _).comp (L.comp (.inl ℝ _ _)) u) := by ext <;> rfl
      rw [hs] at hu
      simpa [phaseTranspose, inner_add_left, ContinuousLinearMap.adjoint_inner_left] using hu.symm
  have h2 : ∀ u, ⟪partialGradQ (K ∘ Φ) v, u⟫_ℝ = ⟪(phaseTranspose L (phaseGrad K (Φ v))).2, u⟫_ℝ :=
    fun u ↦ by
      have hu := congrArg (fun (T : PhaseSpace N →L[ℝ] ℝ) ↦ T (0, u)) hf
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
        innerSL_apply_apply, map_zero, zero_add] at hu
      have hs : L (0, u) = ((ContinuousLinearMap.fst ℝ _ _).comp (L.comp (.inr ℝ _ _)) u,
          (ContinuousLinearMap.snd ℝ _ _).comp (L.comp (.inr ℝ _ _)) u) := by ext <;> rfl
      rw [hs] at hu
      simpa [phaseTranspose, inner_add_left, ContinuousLinearMap.adjoint_inner_left] using hu.symm
  exact Prod.ext (ext_inner_right ℝ h1) (ext_inner_right ℝ h2)

/-- A continuous linear endomorphism `L : PhaseSpace N →L[ℝ] PhaseSpace N` is symplectic if its
matrix representation belongs to `Matrix.symplecticGroup (Fin N) ℝ`. -/
def IsSymplecticCLM (L : PhaseSpace N →L[ℝ] PhaseSpace N) : Prop :=
  phaseMatrix L ∈ Matrix.symplecticGroup (Fin N) ℝ

/-- Definitional equation for `IsSymplecticCLM`. -/
theorem isSymplecticCLM_def (L : PhaseSpace N →L[ℝ] PhaseSpace N) :
    IsSymplecticCLM L = (phaseMatrix L ∈ Matrix.symplecticGroup (Fin N) ℝ) := rfl

@[simp, grind =]
theorem isSymplecticCLM_iff {L : PhaseSpace N →L[ℝ] PhaseSpace N} :
    IsSymplecticCLM L ↔ phaseMatrix L ∈ Matrix.symplecticGroup (Fin N) ℝ := Iff.rfl

/-- Operator form of the symplectic condition: `L ∘L phaseJ N ∘L phaseTranspose L = phaseJ N`. -/
theorem isSymplecticCLM_iff_comp {L : PhaseSpace N →L[ℝ] PhaseSpace N} :
    IsSymplecticCLM L ↔ L ∘L phaseJ N ∘L phaseTranspose L = phaseJ N := by
  rw [isSymplecticCLM_iff, SymplecticGroup.mem_iff]
  refine ⟨fun h ↦ phaseMatrix_injective ?_, fun h ↦ ?_⟩
  · simpa [phaseMatrix_comp, phaseMatrix_phaseJ, phaseMatrix_phaseTranspose, Matrix.mul_assoc]
      using h
  · simpa [phaseMatrix_comp, phaseMatrix_phaseJ, phaseMatrix_phaseTranspose, Matrix.mul_assoc] using
      congrArg phaseMatrix h

/-- Row-block Jacobian
characterization of `IsSymplecticCLM (fderiv ℝ Φ v)`. -/
theorem isSymplecticCLM_fderiv_iff_rows {Φ : PhaseSpace N → PhaseSpace N} {v : PhaseSpace N}
    (hΦ : DifferentiableAt ℝ Φ v) :
    IsSymplecticCLM (fderiv ℝ Φ v) ↔
      partialJacobianP (Prod.fst ∘ Φ) v * (partialJacobianQ (Prod.fst ∘ Φ) v)ᵀ =
        partialJacobianQ (Prod.fst ∘ Φ) v * (partialJacobianP (Prod.fst ∘ Φ) v)ᵀ ∧
      partialJacobianP (Prod.snd ∘ Φ) v * (partialJacobianQ (Prod.snd ∘ Φ) v)ᵀ =
        partialJacobianQ (Prod.snd ∘ Φ) v * (partialJacobianP (Prod.snd ∘ Φ) v)ᵀ ∧
      partialJacobianP (Prod.fst ∘ Φ) v * (partialJacobianQ (Prod.snd ∘ Φ) v)ᵀ -
        partialJacobianQ (Prod.fst ∘ Φ) v * (partialJacobianP (Prod.snd ∘ Φ) v)ᵀ = 1 := by
  rw [isSymplecticCLM_iff, phaseMatrix_fderiv_eq_fromBlocks hΦ]
  exact fromBlocks_mem_symplecticGroup_iff_rows _ _ _ _

/-- Column-block Jacobian
characterization of `IsSymplecticCLM (fderiv ℝ Φ v)`. -/
theorem isSymplecticCLM_fderiv_iff_cols {Φ : PhaseSpace N → PhaseSpace N} {v : PhaseSpace N}
    (hΦ : DifferentiableAt ℝ Φ v) :
    IsSymplecticCLM (fderiv ℝ Φ v) ↔
      (partialJacobianP (Prod.fst ∘ Φ) v)ᵀ * partialJacobianP (Prod.snd ∘ Φ) v =
        (partialJacobianP (Prod.snd ∘ Φ) v)ᵀ * partialJacobianP (Prod.fst ∘ Φ) v ∧
      (partialJacobianQ (Prod.fst ∘ Φ) v)ᵀ * partialJacobianQ (Prod.snd ∘ Φ) v =
        (partialJacobianQ (Prod.snd ∘ Φ) v)ᵀ * partialJacobianQ (Prod.fst ∘ Φ) v ∧
      (partialJacobianP (Prod.fst ∘ Φ) v)ᵀ * partialJacobianQ (Prod.snd ∘ Φ) v -
        (partialJacobianP (Prod.snd ∘ Φ) v)ᵀ * partialJacobianQ (Prod.fst ∘ Φ) v = 1 := by
  rw [isSymplecticCLM_iff, phaseMatrix_fderiv_eq_fromBlocks hΦ]
  exact fromBlocks_mem_symplecticGroup_iff_cols _ _ _ _

end PhaseSpaceBasics

section HamiltonianEquations

variable {N : ℕ}

/-- A trajectory `v : ℝ → PhaseSpace N` solves Hamilton's equations
`\label{eqn:hamilton-formulation}` for Hamiltonian `H` if `v'(t) = J (∇ H(v(t)))` for all `t`. -/
def IsHamiltonianSolution (H : PhaseSpace N → ℝ) (v : ℝ → PhaseSpace N) : Prop :=
  ∀ t : ℝ, HasDerivAt v (phaseJ N (phaseGrad H (v t))) t

/-- Definitional equation for `IsHamiltonianSolution`. -/
theorem isHamiltonianSolution_def (H : PhaseSpace N → ℝ) (v : ℝ → PhaseSpace N) :
    IsHamiltonianSolution H v = (∀ t : ℝ, HasDerivAt v (phaseJ N (phaseGrad H (v t))) t) := rfl

@[simp, grind =]
theorem isHamiltonianSolution_iff {H : PhaseSpace N → ℝ} {v : ℝ → PhaseSpace N} :
    IsHamiltonianSolution H v ↔ ∀ t : ℝ, HasDerivAt v (phaseJ N (phaseGrad H (v t))) t := Iff.rfl

/-- Split `(p, q)` formulation of Hamilton's equations. -/
theorem isHamiltonianSolution_iff_split (H : PhaseSpace N → ℝ) (v : ℝ → PhaseSpace N) :
    IsHamiltonianSolution H v ↔
      (∀ t : ℝ, HasDerivAt (fun s ↦ (v s).1) (-partialGradQ H (v t)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ (v s).2) (partialGradP H (v t)) t) :=
  ⟨fun hv ↦ ⟨fun t ↦ (hv t).fst, fun t ↦ (hv t).snd⟩,
    fun ⟨hp, hq⟩ t ↦ by rw [phaseJ_phaseGrad]; exact (hp t).prodMk (hq t)⟩

/-- A trajectory `v : ℝ → PhaseSpace N` solves Hamilton's equations with nonconservative force
`f`. -/
def IsForcedHamiltonianSolution (H : PhaseSpace N → ℝ) (f : PhaseSpace N → PhaseSpace N)
    (v : ℝ → PhaseSpace N) : Prop :=
  ∀ t : ℝ, HasDerivAt v (phaseJ N (phaseGrad H (v t)) + f (v t)) t

/-- Definitional equation for `IsForcedHamiltonianSolution`. -/
theorem isForcedHamiltonianSolution_def (H : PhaseSpace N → ℝ) (f : PhaseSpace N → PhaseSpace N)
    (v : ℝ → PhaseSpace N) :
    IsForcedHamiltonianSolution H f v =
      (∀ t : ℝ, HasDerivAt v (phaseJ N (phaseGrad H (v t)) + f (v t)) t) := rfl

@[simp, grind =]
theorem isForcedHamiltonianSolution_iff {H : PhaseSpace N → ℝ} {f : PhaseSpace N → PhaseSpace N}
    {v : ℝ → PhaseSpace N} :
    IsForcedHamiltonianSolution H f v ↔
      ∀ t : ℝ, HasDerivAt v (phaseJ N (phaseGrad H (v t)) + f (v t)) t := Iff.rfl

/-- Split `(p, q)` formulation of the forced Hamiltonian equations. -/
theorem isForcedHamiltonianSolution_iff_split (H : PhaseSpace N → ℝ)
    (f : PhaseSpace N → PhaseSpace N) (v : ℝ → PhaseSpace N) :
    IsForcedHamiltonianSolution H f v ↔
      (∀ t : ℝ, HasDerivAt (fun s ↦ (v s).1) (-partialGradQ H (v t) + (f (v t)).1) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ (v s).2) (partialGradP H (v t) + (f (v t)).2) t) :=
  ⟨fun hv ↦ ⟨fun t ↦ (hv t).fst, fun t ↦ (hv t).snd⟩,
    fun ⟨hp, hq⟩ t ↦ by rw [phaseJ_phaseGrad]; exact (hp t).prodMk (hq t)⟩

/-- Canonical transformation: a smooth (`C^∞`) diffeomorphism `Φ : PhaseSpace N ≃
PhaseSpace N` that preserves the form of Hamilton's equations with transformed Hamiltonian
`H ∘ Φ.symm`. -/
def IsCanonicalTransform (Φ : PhaseSpace N ≃ PhaseSpace N) : Prop :=
  ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
    ∀ (H : PhaseSpace N → ℝ), ContDiff ℝ ∞ H →
      ∀ (v : ℝ → PhaseSpace N), IsHamiltonianSolution H v →
        IsHamiltonianSolution (H ∘ Φ.symm) (Φ ∘ v)

/-- Definitional equation for `IsCanonicalTransform`. -/
theorem isCanonicalTransform_def (Φ : PhaseSpace N ≃ PhaseSpace N) :
    IsCanonicalTransform Φ =
      (ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
        ∀ (H : PhaseSpace N → ℝ), ContDiff ℝ ∞ H →
          ∀ (v : ℝ → PhaseSpace N), IsHamiltonianSolution H v →
            IsHamiltonianSolution (H ∘ Φ.symm) (Φ ∘ v)) := rfl

@[simp, grind =]
theorem isCanonicalTransform_iff {Φ : PhaseSpace N ≃ PhaseSpace N} :
    IsCanonicalTransform Φ ↔
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
        ∀ (H : PhaseSpace N → ℝ), ContDiff ℝ ∞ H →
          ∀ (v : ℝ → PhaseSpace N), IsHamiltonianSolution H v →
            IsHamiltonianSolution (H ∘ Φ.symm) (Φ ∘ v) := Iff.rfl

private lemma pushforward_hamiltonian_vectorField {Φ : PhaseSpace N ≃ PhaseSpace N}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦinv : ContDiff ℝ ∞ Φ.symm)
    (hsymp : ∀ v : PhaseSpace N, IsSymplecticCLM (fderiv ℝ Φ v))
    {H : PhaseSpace N → ℝ} (hH : ContDiff ℝ ∞ H) (x : PhaseSpace N) :
    fderiv ℝ Φ x (phaseJ N (phaseGrad H x)) = phaseJ N (phaseGrad (H ∘ Φ.symm) (Φ x)) := by
  have hΦ_diff : DifferentiableAt ℝ Φ x := (hΦ.differentiable (by simp)).differentiableAt
  have hK_diff : DifferentiableAt ℝ (H ∘ Φ.symm) (Φ x) :=
    ((hH.comp hΦinv).differentiable (by simp)).differentiableAt
  have hH_eq : H = (H ∘ Φ.symm) ∘ Φ := by ext y; simp
  have hgrad : phaseGrad H x = phaseTranspose (fderiv ℝ Φ x) (phaseGrad (H ∘ Φ.symm) (Φ x)) := by
    conv_lhs => rw [hH_eq]
    exact phaseGrad_comp hK_diff hΦ_diff
  rw [hgrad]
  change (fderiv ℝ Φ x ∘L phaseJ N ∘L phaseTranspose (fderiv ℝ Φ x))
      (phaseGrad (H ∘ Φ.symm) (Φ x)) = _
  rw [isSymplecticCLM_iff_comp.mp (hsymp x)]

/-- If `Φ : PhaseSpace N ≃ PhaseSpace N` is a `C^∞` diffeomorphism whose Jacobian matrix is
everywhere symplectic, then `Φ` is a canonical transformation. -/
theorem isCanonicalTransform_of_isSymplecticCLM (Φ : PhaseSpace N ≃ PhaseSpace N)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦinv : ContDiff ℝ ∞ Φ.symm)
    (hsymp : ∀ v : PhaseSpace N, IsSymplecticCLM (fderiv ℝ Φ v)) :
    IsCanonicalTransform Φ := by
  refine ⟨hΦ, hΦinv, fun H hH v hv t ↦ ?_⟩
  have hΦ_diff : DifferentiableAt ℝ Φ (v t) := (hΦ.differentiable (by simp)).differentiableAt
  have hderiv := hΦ_diff.hasFDerivAt.comp_hasDerivAt t (hv t)
  rwa [pushforward_hamiltonian_vectorField hΦ hΦinv hsymp hH (v t)] at hderiv

/-- A `C^∞` symplectic diffeomorphism `Φ` transforms solutions of the forced
Hamiltonian system `v' = J ∇H(v) + f(v)` into solutions of `V' = J ∇K(V) + F(V)` where
`K = H ∘ Φ.symm` and `F(V) = DΦ(Φ.symm V)(f(Φ.symm V))`. -/
theorem isForcedHamiltonianSolution_comp_symplectic (Φ : PhaseSpace N ≃ PhaseSpace N)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦinv : ContDiff ℝ ∞ Φ.symm)
    (hsymp : ∀ v : PhaseSpace N, IsSymplecticCLM (fderiv ℝ Φ v))
    (H : PhaseSpace N → ℝ) (hH : ContDiff ℝ ∞ H)
    (f : PhaseSpace N → PhaseSpace N) (v : ℝ → PhaseSpace N)
    (hv : IsForcedHamiltonianSolution H f v) :
    IsForcedHamiltonianSolution (H ∘ Φ.symm)
      (fun V ↦ fderiv ℝ Φ (Φ.symm V) (f (Φ.symm V))) (Φ ∘ v) := by
  intro t
  have hΦ_diff : DifferentiableAt ℝ Φ (v t) := (hΦ.differentiable (by simp)).differentiableAt
  have hderiv := hΦ_diff.hasFDerivAt.comp_hasDerivAt t (hv t)
  rw [map_add, pushforward_hamiltonian_vectorField hΦ hΦinv hsymp hH (v t)] at hderiv
  simpa [Function.comp_def, Φ.symm_apply_apply] using hderiv

/-- Block-matrix component
formula for the transformed nonconservative force `F(V) = DΦ(Φ⁻¹ V) f(Φ⁻¹ V)` in terms of the
partial Jacobians of `Φ⁻¹(P, Q) = (p(P, Q), q(P, Q))`. -/
theorem transformedForce_components (Φ : PhaseSpace N ≃ PhaseSpace N)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦinv : ContDiff ℝ ∞ Φ.symm)
    (hsymp : ∀ v : PhaseSpace N, IsSymplecticCLM (fderiv ℝ Φ v))
    (f : PhaseSpace N → PhaseSpace N) (V : PhaseSpace N) :
    let F := fderiv ℝ Φ (Φ.symm V) (f (Φ.symm V))
    F.1.ofLp =
      (partialJacobianQ (Prod.snd ∘ Φ.symm) V)ᵀ *ᵥ (f (Φ.symm V)).1.ofLp -
      (partialJacobianQ (Prod.fst ∘ Φ.symm) V)ᵀ *ᵥ (f (Φ.symm V)).2.ofLp ∧
    F.2.ofLp =
      -(partialJacobianP (Prod.snd ∘ Φ.symm) V)ᵀ *ᵥ (f (Φ.symm V)).1.ofLp +
      (partialJacobianP (Prod.fst ∘ Φ.symm) V)ᵀ *ᵥ (f (Φ.symm V)).2.ofLp := by
  dsimp only
  have hΦ_diff : DifferentiableAt ℝ Φ (Φ.symm V) :=
    (hΦ.differentiable (by simp)).differentiableAt
  have hΦinv_diff : DifferentiableAt ℝ Φ.symm V :=
    (hΦinv.differentiable (by simp)).differentiableAt
  have hcomp_id : fderiv ℝ Φ (Φ.symm V) ∘L fderiv ℝ Φ.symm V = ContinuousLinearMap.id ℝ _ := by
    have h := (hΦ_diff.hasFDerivAt.comp V hΦinv_diff.hasFDerivAt).fderiv
    have hid : (Φ : PhaseSpace N → PhaseSpace N) ∘ Φ.symm = id := funext Φ.apply_symm_apply
    rw [hid, fderiv_id] at h; exact h.symm
  have hcomp_id' : fderiv ℝ Φ.symm V ∘L fderiv ℝ Φ (Φ.symm V) = ContinuousLinearMap.id ℝ _ := by
    have hΦinv_diff' : DifferentiableAt ℝ Φ.symm (Φ (Φ.symm V)) := by
      simpa [Φ.apply_symm_apply V] using hΦinv_diff
    have h := (hΦinv_diff'.hasFDerivAt.comp (Φ.symm V) hΦ_diff.hasFDerivAt).fderiv
    have hid : (Φ.symm : PhaseSpace N → PhaseSpace N) ∘ Φ = id := funext Φ.symm_apply_apply
    rw [hid, fderiv_id, Φ.apply_symm_apply V] at h; exact h.symm
  set M := phaseMatrix (fderiv ℝ Φ (Φ.symm V))
  set Minv := phaseMatrix (fderiv ℝ Φ.symm V)
  have hmul : M * Minv = 1 := by rw [← phaseMatrix_comp, hcomp_id, phaseMatrix_id]
  have hmul' : Minv * M = 1 := by rw [← phaseMatrix_comp, hcomp_id', phaseMatrix_id]
  have hMinv_eq : Minv = M⁻¹ := (Matrix.inv_eq_right_inv hmul).symm
  have hM_eq : M = Minv⁻¹ := (Matrix.inv_eq_right_inv hmul').symm
  have hMinv_symp : Minv ∈ Matrix.symplecticGroup (Fin N) ℝ := by
    rw [hMinv_eq, symplecticGroup_inv_eq (hsymp (Φ.symm V))]
    exact (Matrix.symplecticGroup (Fin N) ℝ).mul_mem
      ((Matrix.symplecticGroup (Fin N) ℝ).mul_mem
        (SymplecticGroup.neg_mem (SymplecticGroup.J_mem _ _))
        (symplecticGroup_transpose_mem (hsymp (Φ.symm V)))) (SymplecticGroup.J_mem _ _)
  have hMinv_blocks : Minv = Matrix.fromBlocks
      (partialJacobianP (Prod.fst ∘ Φ.symm) V) (partialJacobianQ (Prod.fst ∘ Φ.symm) V)
      (partialJacobianP (Prod.snd ∘ Φ.symm) V) (partialJacobianQ (Prod.snd ∘ Φ.symm) V) :=
    phaseMatrix_fderiv_eq_fromBlocks hΦinv_diff
  have hM_blocks : M = Matrix.fromBlocks
      (partialJacobianQ (Prod.snd ∘ Φ.symm) V)ᵀ (-(partialJacobianQ (Prod.fst ∘ Φ.symm) V)ᵀ)
      (-(partialJacobianP (Prod.snd ∘ Φ.symm) V)ᵀ) (partialJacobianP (Prod.fst ∘ Φ.symm) V)ᵀ := by
    rw [hM_eq, hMinv_blocks]
    exact symplecticGroup_inv_fromBlocks (hMinv_blocks ▸ hMinv_symp)
  have hvec := phaseMatrix_apply_sumElim (fderiv ℝ Φ (Φ.symm V)) (f (Φ.symm V))
  change M *ᵥ Sum.elim (f (Φ.symm V)).1.ofLp (f (Φ.symm V)).2.ofLp = _ at hvec
  rw [hM_blocks, Matrix.fromBlocks_mulVec] at hvec
  refine ⟨?_, ?_⟩
  · have h1 : ((partialJacobianQ (Prod.snd ∘ Φ.symm) V)ᵀ *ᵥ (f (Φ.symm V)).1.ofLp +
        -(partialJacobianQ (Prod.fst ∘ Φ.symm) V)ᵀ *ᵥ (f (Φ.symm V)).2.ofLp) =
        (fderiv ℝ Φ (Φ.symm V) (f (Φ.symm V))).1.ofLp := funext fun i ↦ congrFun hvec (Sum.inl i)
    rw [← h1, Matrix.neg_mulVec, sub_eq_add_neg]
  · have h2 : (-(partialJacobianP (Prod.snd ∘ Φ.symm) V)ᵀ *ᵥ (f (Φ.symm V)).1.ofLp +
        (partialJacobianP (Prod.fst ∘ Φ.symm) V)ᵀ *ᵥ (f (Φ.symm V)).2.ofLp) =
        (fderiv ℝ Φ (Φ.symm V) (f (Φ.symm V))).2.ofLp := funext fun i ↦ congrFun hvec (Sum.inr i)
    rw [← h2, Matrix.neg_mulVec]

end HamiltonianEquations

section HamiltonianWitnesses

/-- One-dimensional harmonic oscillator Hamiltonian `H(p, q) = (1 / 2) * (‖p‖^2 + ‖q‖^2)` on
`PhaseSpace 1`. -/
noncomputable def harmonicOscillatorH (v : PhaseSpace 1) : ℝ :=
  (1 / 2 : ℝ) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)

/-- Definitional equation for `harmonicOscillatorH`. -/
theorem harmonicOscillatorH_def (v : PhaseSpace 1) :
    harmonicOscillatorH v = (1 / 2 : ℝ) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := rfl

/-- The harmonic oscillator Hamiltonian is `C^∞`. -/
theorem harmonicOscillatorH_contDiff : ContDiff ℝ ∞ harmonicOscillatorH := by
  have heq : harmonicOscillatorH = fun v : PhaseSpace 1 ↦
      (1 / 2 : ℝ) * (⟪v.1, v.1⟫_ℝ + ⟪v.2, v.2⟫_ℝ) := by
    ext v
    simp only [harmonicOscillatorH, real_inner_self_eq_norm_sq]
  rw [heq]
  exact contDiff_const.mul ((contDiff_fst.inner ℝ contDiff_fst).add
    (contDiff_snd.inner ℝ contDiff_snd))

private lemma hasFDerivAt_half_norm_sq {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (innerSL ℝ x) x := by
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have hclm : fderivInnerCLM ℝ (x, x) ∘L
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).prod
          (ContinuousLinearMap.id ℝ _)) = (2 : ℝ) • innerSL ℝ x :=
      ContinuousLinearMap.ext fun u ↦ by simp [two_smul, real_inner_comm]
    have hfun : (fun y : EuclideanSpace ℝ (Fin N) ↦ ⟪y, y⟫_ℝ) = fun y ↦ ‖y‖ ^ 2 := by
      ext y; exact real_inner_self_eq_norm_sq y
    dsimp only [id] at h
    rwa [hfun, hclm] at h
  have hscaled := hinner.const_mul (1 / 2 : ℝ)
  have hclm : (1 / 2 : ℝ) • ((2 : ℝ) • innerSL ℝ x) = innerSL ℝ x := by
    rw [smul_smul]; norm_num
  rwa [hclm] at hscaled

/-- Momentum gradient of the harmonic oscillator Hamiltonian: `∇_p H(p, q) = p`. -/
@[simp]
theorem harmonicOscillatorH_partialGradP (v : PhaseSpace 1) :
    partialGradP harmonicOscillatorH v = v.1 := by
  have hfun : (fun p : EuclideanSpace ℝ (Fin 1) ↦ harmonicOscillatorH (p, v.2)) =
      fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2 + (1 / 2 : ℝ) * ‖v.2‖ ^ 2 := by
    ext p; simp [harmonicOscillatorH, mul_add]
  have hd : HasFDerivAt (fun p ↦ harmonicOscillatorH (p, v.2)) (innerSL ℝ v.1) v.1 := by
    rw [hfun]; exact (hasFDerivAt_half_norm_sq v.1).add_const _
  rw [partialGradP_def, gradient, hd.fderiv]
  exact ext_inner_right ℝ fun u ↦ by rw [InnerProductSpace.toDual_symm_apply]; rfl

/-- Coordinate gradient of the harmonic oscillator Hamiltonian: `∇_q H(p, q) = q`. -/
@[simp]
theorem harmonicOscillatorH_partialGradQ (v : PhaseSpace 1) :
    partialGradQ harmonicOscillatorH v = v.2 := by
  have hfun : (fun q : EuclideanSpace ℝ (Fin 1) ↦ harmonicOscillatorH (v.1, q)) =
      fun q ↦ (1 / 2 : ℝ) * ‖v.1‖ ^ 2 + (1 / 2 : ℝ) * ‖q‖ ^ 2 := by
    ext q; simp [harmonicOscillatorH, mul_add]
  have hd : HasFDerivAt (fun q ↦ harmonicOscillatorH (v.1, q)) (innerSL ℝ v.2) v.2 := by
    rw [hfun]; exact (hasFDerivAt_half_norm_sq v.2).const_add _
  rw [partialGradQ_def, gradient, hd.fderiv]
  exact ext_inner_right ℝ fun u ↦ by rw [InnerProductSpace.toDual_symm_apply]; rfl

/-- Unit-circle trajectory `v(t) = (cos t, sin t)` on `PhaseSpace 1`. -/
noncomputable def harmonicOscillatorTrajectory (t : ℝ) : PhaseSpace 1 :=
  (WithLp.toLp 2 ![Real.cos t], WithLp.toLp 2 ![Real.sin t])

private lemma toLp_fin1_eq_smul (a : ℝ) :
    (WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1)) =
      a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i; fin_cases i; simp

/-- Non-degenerate intended-domain witness for `IsHamiltonianSolution`: the trajectory
`t ↦ (cos t, sin t)` solves Hamilton's equations for `harmonicOscillatorH`. -/
theorem harmonicOscillator_isHamiltonianSolution :
    IsHamiltonianSolution harmonicOscillatorH harmonicOscillatorTrajectory := by
  rw [isHamiltonianSolution_iff_split]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have h1 : (fun s ↦ (harmonicOscillatorTrajectory s).1) =
        fun s ↦ Real.cos s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext s; exact congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp _) (toLp_fin1_eq_smul _)
    have hval : -partialGradQ harmonicOscillatorH (harmonicOscillatorTrajectory t) =
        (-Real.sin t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      rw [harmonicOscillatorH_partialGradQ]
      ext i; fin_cases i; simp [harmonicOscillatorTrajectory]
    rw [h1, hval]
    exact (Real.hasDerivAt_cos t).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  · have h2 : (fun s ↦ (harmonicOscillatorTrajectory s).2) =
        fun s ↦ Real.sin s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext s; exact congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp _) (toLp_fin1_eq_smul _)
    have hval : partialGradP harmonicOscillatorH (harmonicOscillatorTrajectory t) =
        Real.cos t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      rw [harmonicOscillatorH_partialGradP]
      ext i; fin_cases i; simp [harmonicOscillatorTrajectory]
    rw [h2, hval]
    exact (Real.hasDerivAt_sin t).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- Non-degeneracy of the harmonic oscillator witness: `v 0 ≠ v (π / 2)`. -/
theorem harmonicOscillatorTrajectory_nonconstant :
    harmonicOscillatorTrajectory 0 ≠ harmonicOscillatorTrajectory (Real.pi / 2) := by
  intro h
  have h0 := congrArg (fun v : PhaseSpace 1 ↦ v.1.ofLp 0) h
  simp [harmonicOscillatorTrajectory] at h0

/-- Constant nonzero external force `f(p, q) = (1, 0)` acting on the momentum component in
`PhaseSpace 1`. -/
noncomputable def constantMomentumForce : PhaseSpace 1 → PhaseSpace 1 :=
  fun _ ↦ (WithLp.toLp 2 ![(1 : ℝ)], 0)

/-- The constant external force `constantMomentumForce` is everywhere nonzero. -/
theorem constantMomentumForce_ne_zero (v : PhaseSpace 1) : constantMomentumForce v ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : PhaseSpace 1 ↦ x.1.ofLp 0) h
  simp [constantMomentumForce] at h0

/-- Shifted harmonic-oscillator trajectory `v(t) = (cos t, 1 + sin t)` solving the forced
Hamiltonian system with `harmonicOscillatorH` and `constantMomentumForce`. -/
noncomputable def forcedHarmonicOscillatorTrajectory (t : ℝ) : PhaseSpace 1 :=
  (WithLp.toLp 2 ![Real.cos t], WithLp.toLp 2 ![1 + Real.sin t])

/-- Non-degenerate intended-domain witness for `IsForcedHamiltonianSolution`: the trajectory
`t ↦ (cos t, 1 + sin t)` solves the forced Hamiltonian equations for `harmonicOscillatorH` with
the nonzero constant external force `constantMomentumForce`. -/
theorem forcedHarmonicOscillator_isForcedHamiltonianSolution :
    IsForcedHamiltonianSolution harmonicOscillatorH constantMomentumForce
      forcedHarmonicOscillatorTrajectory := by
  rw [isForcedHamiltonianSolution_iff_split]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have h1 : (fun s ↦ (forcedHarmonicOscillatorTrajectory s).1) =
        fun s ↦ Real.cos s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext s; exact congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp _) (toLp_fin1_eq_smul _)
    have hval : -partialGradQ harmonicOscillatorH (forcedHarmonicOscillatorTrajectory t) +
        (constantMomentumForce (forcedHarmonicOscillatorTrajectory t)).1 =
        (-Real.sin t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      rw [harmonicOscillatorH_partialGradQ]
      ext i; fin_cases i
      simp [forcedHarmonicOscillatorTrajectory, constantMomentumForce]
    rw [h1, hval]
    exact (Real.hasDerivAt_cos t).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  · have h2 : (fun s ↦ (forcedHarmonicOscillatorTrajectory s).2) =
        fun s ↦ (1 + Real.sin s) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext s; exact congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp _) (toLp_fin1_eq_smul _)
    have hval : partialGradP harmonicOscillatorH (forcedHarmonicOscillatorTrajectory t) +
        (constantMomentumForce (forcedHarmonicOscillatorTrajectory t)).2 =
        Real.cos t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      rw [harmonicOscillatorH_partialGradP]
      ext i; fin_cases i
      simp [forcedHarmonicOscillatorTrajectory, constantMomentumForce]
    rw [h2, hval]
    exact ((Real.hasDerivAt_sin t).const_add 1).smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- Non-degeneracy of the forced harmonic oscillator witness: `v 0 ≠ v (π / 2)`. -/
theorem forcedHarmonicOscillatorTrajectory_nonconstant :
    forcedHarmonicOscillatorTrajectory 0 ≠ forcedHarmonicOscillatorTrajectory (Real.pi / 2) := by
  intro h
  have h0 := congrArg (fun v : PhaseSpace 1 ↦ v.1.ofLp 0) h
  simp [forcedHarmonicOscillatorTrajectory] at h0

end HamiltonianWitnesses

end

end Papers.arxiv_2212_14243
