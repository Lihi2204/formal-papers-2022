module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florio M. Ciaglia, Fabio Di Cosmo, Alberto
   Ibort, Giuseppe Marmo, "Quantum Tomography and Schwinger's Picture of Quantum Mechanics",
   arXiv:2205.00170 (v1), https://arxiv.org/abs/2205.00170, DOI:
   https://doi.org/10.1088/1751-8121/ac7591. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00170.PairGroupoidAlgebra
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Trace

/-!
# Bisection Frame, Block Projectors, and 2-Transitive Frame Bounds

Formalization of Section 4.3 (part 1) of Ciaglia, Di Cosmo, Ibort, and Marmo (`arXiv:2205.00170v1`,
lines 436–518), together with explicit counterexamples and repaired theorems for Erratum 2:

1. **Permutation representation & bisection characteristic vectors**:
   we define the permutation matrix representation `permMatrix σ`, prove it lands in
   `Matrix.unitaryGroup Ω ℂ`, construct the unitary representation `permUnitary` on
   `EuclideanSpace ℂ Ω`, and relate `bisectionChi b` and `permChi σ` in `L2PairGroupoid Ω` to
   Frobenius matrix traces.
2. **Four orthogonal block projectors & balanced subspace**:
   using the uniform rank-one projector `avgProj Ω` and `orthAvgProj Ω = 1 - avgProj Ω`, we
   construct the four mutually orthogonal self-adjoint projectors `blockProj00 Ω`,
   `blockProj01 Ω`, `blockProj10 Ω`, `blockProj11 Ω` summing to `1` on `L2PairGroupoid Ω`, and
   define `balancedSubspace Ω = LinearMap.range (blockProj00 Ω + blockProj11 Ω)`.
3. **2-Transitive frame operator, repaired Theorem 1, sharpness & Erratum 2**:
   for any `2`-pretransitive subgroup `G ≤ Equiv.Perm Ω` (`2 ≤ Fintype.card Ω`), we prove
   `bisectionFrameOp G = blockProj00 Ω + ((Fintype.card Ω : ℝ) - 1)⁻¹ • blockProj11 Ω`,
   establish sharp frame bounds `((Fintype.card Ω - 1)⁻¹, 1)` on `↥(balancedSubspace Ω)`,
   refute the full-space frame claim (`not_isFrame_permChi_full`), and refute the strict lower
   frame inequality (`exists_strict_lower_frame_bound_counterexample`).

## Main declarations

* `Papers.«arxiv-2205.00170».permMatrix`, `Papers.«arxiv-2205.00170».permUnitary`,
  `Papers.«arxiv-2205.00170».bisectionChi`, `Papers.«arxiv-2205.00170».permChi`.
* `Papers.«arxiv-2205.00170».avgProj`, `Papers.«arxiv-2205.00170».orthAvgProj`,
  `Papers.«arxiv-2205.00170».blockProj00`, `Papers.«arxiv-2205.00170».blockProj01`,
  `Papers.«arxiv-2205.00170».blockProj10`, `Papers.«arxiv-2205.00170».blockProj11`,
  `Papers.«arxiv-2205.00170».balancedSubspace`.
* `Papers.«arxiv-2205.00170».bisectionFrameOp`,
  `Papers.«arxiv-2205.00170».bisectionFrameOp_eq`,
  `Papers.«arxiv-2205.00170».hasBounds_balancedSubspace_permChi`,
  `Papers.«arxiv-2205.00170».not_isFrame_permChi_full`,
  `Papers.«arxiv-2205.00170».exists_strict_lower_frame_bound_counterexample`.

## Source correspondence

* Source: `Tomography_koopman_revision_submitted.tex`,
  Section 4.3 (*Spin Tomography and frames on `𝒢(Ω)`*, lines 436–518).
* Dual frame, reconstruction, eigenbasis tomograms, and realizability (lines 520–566 and 637–641)
  are formalized in `Papers.«arxiv-2205.00170».BisectionTomogramRealizability`.
-/

@[expose] public section

open CategoryTheory
open scoped Matrix ComplexOrder InnerProductSpace

namespace Papers.arxiv_2205_00170

/-- Finite type instance on global bisections of `Codiscrete Ω` induced by
`pairGroupoidBisectionEquiv Ω`. -/
noncomputable instance instFintypeGroupoidBisectionCodiscrete
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    Fintype (GroupoidBisection (Codiscrete Ω)) :=
  Fintype.ofEquiv (Equiv.Perm Ω) (pairGroupoidBisectionEquiv Ω).symm.toEquiv

/-- Multiple transitivity instance for the top subgroup `⊤ ≤ Equiv.Perm Ω`. -/
scoped instance instIsMultiplyPretransitiveTopPerm (Ω : Type*) (n : ℕ) :
    MulAction.IsMultiplyPretransitive (⊤ : Subgroup (Equiv.Perm Ω)) Ω n where
  exists_smul_eq x y := by
    obtain ⟨σ, hσ⟩ := (Equiv.Perm.isMultiplyPretransitive Ω n).exists_smul_eq x y
    exact ⟨⟨σ, Subgroup.mem_top σ⟩, hσ⟩

private instance instDecidablePredMemTop {G : Type*} [Group G] :
    DecidablePred (· ∈ (⊤ : Subgroup G)) :=
  fun x ↦ isTrue (Subgroup.mem_top x)

/-! ### 1. Permutation Representation and Bisection Characteristic Vectors -/

section PermutationRepresentation

/-- Permutation matrix `U(σ)` on `Ω` with `(k, j)` entry `1` if `k = σ j` and `0` otherwise. -/
def permMatrix {Ω : Type*} [DecidableEq Ω] (σ : Equiv.Perm Ω) :
    Matrix Ω Ω ℂ :=
  Matrix.of fun k j ↦ if k = σ j then 1 else 0

/-- Definitional equation for `permMatrix`. -/
theorem permMatrix_def {Ω : Type*} [DecidableEq Ω] (σ : Equiv.Perm Ω) :
    permMatrix σ = Matrix.of fun k j ↦ if k = σ j then 1 else 0 := rfl

/-- Entrywise evaluation of `permMatrix`. -/
@[simp, grind =]
theorem permMatrix_apply {Ω : Type*} [DecidableEq Ω] (σ : Equiv.Perm Ω)
    (k j : Ω) :
    permMatrix σ k j = if k = σ j then 1 else 0 := rfl

/-- The permutation matrix of the identity permutation is the identity matrix. -/
@[simp]
theorem permMatrix_one {Ω : Type*} [DecidableEq Ω] :
    permMatrix (1 : Equiv.Perm Ω) = 1 := by
  ext k j
  by_cases h : k = j <;> simp [h, Matrix.one_apply]

/-- Multiplicativity of the permutation matrix representation:
`permMatrix (σ * τ) = permMatrix σ * permMatrix τ`. -/
@[simp]
theorem permMatrix_mul {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (σ τ : Equiv.Perm Ω) :
    permMatrix (σ * τ) = permMatrix σ * permMatrix τ := by
  ext k j
  simp only [permMatrix_apply, Equiv.Perm.mul_apply, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (τ j) (fun l _ hl ↦ by simp [hl])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases h : k = σ (τ j) <;> simp [h]

/-- The conjugate transpose of `permMatrix σ` is `permMatrix σ⁻¹`. -/
@[simp]
theorem permMatrix_conjTranspose {Ω : Type*} [DecidableEq Ω]
    (σ : Equiv.Perm Ω) :
    (permMatrix σ)ᴴ = permMatrix σ⁻¹ := by
  ext k j
  simp only [Matrix.conjTranspose_apply, permMatrix_apply]
  by_cases h : σ k = j
  · have h' : k = σ⁻¹ j := (Equiv.eq_symm_apply σ).mpr h
    have hL : star (if j = σ k then (1 : ℂ) else 0) = 1 := by simp [h.symm]
    have hR : (if k = σ⁻¹ j then (1 : ℂ) else 0) = 1 := by simp [h']
    exact hL.trans hR.symm
  · have h' : k ≠ σ⁻¹ j := fun hk ↦ h ((Equiv.eq_symm_apply σ).mp hk)
    have hL : star (if j = σ k then (1 : ℂ) else 0) = 0 := by simp [Ne.symm h]
    have hR : (if k = σ⁻¹ j then (1 : ℂ) else 0) = 0 := ite_eq_right h'
    exact hL.trans hR.symm

/-- Every permutation matrix `permMatrix σ` belongs to `Matrix.unitaryGroup Ω ℂ`. -/
theorem permMatrix_mem_unitary {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (σ : Equiv.Perm Ω) :
    permMatrix σ ∈ Matrix.unitaryGroup Ω ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change permMatrix σ * (permMatrix σ)ᴴ = 1
  rw [permMatrix_conjTranspose, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- Unitary representation `Equiv.Perm Ω →* (EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω)`
acting by `(permUnitary σ x) k = x (σ⁻¹ k)`. -/
def permUnitary {Ω : Type*} [Fintype Ω] :
    Equiv.Perm Ω →* (EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω) where
  toFun σ :=
    { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ x (σ⁻¹ k)
      invFun := fun x ↦ WithLp.toLp 2 fun k ↦ x (σ k)
      left_inv := fun x ↦ by ext k; exact congrArg x (Equiv.symm_apply_apply σ k)
      right_inv := fun x ↦ by ext k; exact congrArg x (Equiv.apply_symm_apply σ k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun x ↦ by
        simp only [EuclideanSpace.norm_eq]
        exact congrArg Real.sqrt (Equiv.sum_comp σ⁻¹ fun k ↦ ‖x k‖ ^ 2) }
  map_one' := by ext x k; rfl
  map_mul' σ τ := by ext x k; rfl

/-- Definitional equation for `permUnitary`. -/
theorem permUnitary_def {Ω : Type*} [Fintype Ω] (σ : Equiv.Perm Ω) :
    permUnitary σ =
      { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ x (σ⁻¹ k)
        invFun := fun x ↦ WithLp.toLp 2 fun k ↦ x (σ k)
        left_inv := fun x ↦ by ext k; exact congrArg x (Equiv.symm_apply_apply σ k)
        right_inv := fun x ↦ by ext k; exact congrArg x (Equiv.apply_symm_apply σ k)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := (permUnitary σ).norm_map' } := rfl

/-- Coordinate action of `permUnitary σ` on `EuclideanSpace ℂ Ω`. -/
@[simp, grind =]
theorem permUnitary_apply {Ω : Type*} [Fintype Ω] (σ : Equiv.Perm Ω)
    (x : EuclideanSpace ℂ Ω) (k : Ω) :
    permUnitary σ x k = x (σ⁻¹ k) := rfl

/-- Compatibility of `Matrix.toEuclideanLin (permMatrix σ)` with `permUnitary σ`. -/
theorem toEuclideanLin_permMatrix {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (σ : Equiv.Perm Ω) (x : EuclideanSpace ℂ Ω) :
    Matrix.toEuclideanLin (permMatrix σ) x = permUnitary σ x := by
  ext k
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, permMatrix_apply,
    permUnitary_apply]
  rw [Finset.sum_eq_single (σ⁻¹ k) (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
  · simp [Equiv.apply_symm_apply]
  · have hne : k ≠ σ j := fun hk ↦ hj ((Equiv.eq_symm_apply σ).mpr hk.symm)
    simp [hne]

/-- Adjoint relation for `permUnitary σ` in the left inner-product slot. -/
theorem inner_permUnitary_left {Ω : Type*} [Fintype Ω] (σ : Equiv.Perm Ω)
    (x y : EuclideanSpace ℂ Ω) :
    ⟪permUnitary σ x, y⟫_ℂ = ⟪x, permUnitary σ⁻¹ y⟫_ℂ := by
  simp only [PiLp.inner_apply, permUnitary_apply, inv_inv]
  simpa only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using
    Equiv.sum_comp σ⁻¹ fun k ↦ inner ℂ (x k) (y (σ k))

/-- Adjoint relation for `permUnitary σ` in the right inner-product slot. -/
theorem inner_permUnitary_right {Ω : Type*} [Fintype Ω] (σ : Equiv.Perm Ω)
    (x y : EuclideanSpace ℂ Ω) :
    ⟪x, permUnitary σ y⟫_ℂ = ⟪permUnitary σ⁻¹ x, y⟫_ℂ := by
  rw [← inner_conj_symm, inner_permUnitary_left, inner_conj_symm]

/-- Characteristic vector `χ_b ∈ L2PairGroupoid Ω` of a global bisection
`b : GroupoidBisection (Codiscrete Ω)`. -/
noncomputable def bisectionChi {Ω : Type*}
    (b : GroupoidBisection (Codiscrete Ω)) : L2PairGroupoid Ω := by
  classical
  exact ofFunL2 fun p : Ω × Ω ↦
    if (⟨Codiscrete.mk p.2, Codiscrete.mk p.1, default⟩ : Quiver.Total (Codiscrete Ω)) ∈ b
    then 1 else 0

/-- Definitional equation for `bisectionChi`. -/
theorem bisectionChi_def {Ω : Type*}
    (b : GroupoidBisection (Codiscrete Ω)) :
    bisectionChi b =
      (by
        classical
        exact ofFunL2 fun p : Ω × Ω ↦
          if (⟨Codiscrete.mk p.2, Codiscrete.mk p.1, default⟩ : Quiver.Total (Codiscrete Ω)) ∈ b
          then 1 else 0) := rfl

/-- Characteristic vector `χ_σ ∈ L2PairGroupoid Ω` supported on the graph
`{(σ j, j) | j ∈ Ω}` of `σ : Equiv.Perm Ω`. -/
def permChi {Ω : Type*} [DecidableEq Ω] (σ : Equiv.Perm Ω) :
    L2PairGroupoid Ω :=
  ofFunL2 fun p : Ω × Ω ↦ if p.1 = σ p.2 then 1 else 0

/-- Definitional equation for `permChi`. -/
theorem permChi_def {Ω : Type*} [DecidableEq Ω] (σ : Equiv.Perm Ω) :
    permChi σ = ofFunL2 fun p : Ω × Ω ↦ if p.1 = σ p.2 then 1 else 0 := rfl

/-- Coordinate evaluation of `permChi σ`. -/
@[simp, grind =]
theorem permChi_apply {Ω : Type*} [DecidableEq Ω] (σ : Equiv.Perm Ω)
    (p : Ω × Ω) :
    permChi σ p = if p.1 = σ p.2 then 1 else 0 := rfl

/-- `bisectionChi b` coincides with `permChi (pairGroupoidBisectionEquiv Ω b)`. -/
theorem bisectionChi_eq_permChi {Ω : Type*} [DecidableEq Ω]
    (b : GroupoidBisection (Codiscrete Ω)) :
    bisectionChi b = permChi (pairGroupoidBisectionEquiv Ω b) := by
  classical
  ext ⟨k, j⟩
  have hb : b = (pairGroupoidBisectionEquiv Ω).symm (pairGroupoidBisectionEquiv Ω b) :=
    ((pairGroupoidBisectionEquiv Ω).symm_apply_apply b).symm
  have hmem :
      (⟨Codiscrete.mk j, Codiscrete.mk k, default⟩ : Quiver.Total (Codiscrete Ω)) ∈ b ↔
        k = pairGroupoidBisectionEquiv Ω b j := by
    conv_lhs => rw [hb]
    exact mem_pairGroupoidBisectionEquiv_symm_iff (pairGroupoidBisectionEquiv Ω b)
      ⟨Codiscrete.mk j, Codiscrete.mk k, default⟩
  simp only [bisectionChi, ofFunL2_apply, permChi_apply, hmem]

/-- Evaluation of `bisectionChi b` on `(k, j)`. -/
theorem bisectionChi_apply {Ω : Type*} [DecidableEq Ω]
    (b : GroupoidBisection (Codiscrete Ω)) (p : Ω × Ω) :
    bisectionChi b p = if p.1 = pairGroupoidBisectionEquiv Ω b p.2 then 1 else 0 := by
  rw [bisectionChi_eq_permChi, permChi_apply]

/-- `bisectionChi` applied to `(pairGroupoidBisectionEquiv Ω).symm σ` equals `permChi σ`. -/
@[simp]
theorem bisectionChi_symm {Ω : Type*} [DecidableEq Ω] (σ : Equiv.Perm Ω) :
    bisectionChi ((pairGroupoidBisectionEquiv Ω).symm σ) = permChi σ := by
  rw [bisectionChi_eq_permChi, (pairGroupoidBisectionEquiv Ω).apply_symm_apply]

/-- Matrix realization of `permChi σ` is `permMatrix σ`. -/
@[simp]
theorem toMatrix_permChi {Ω : Type*} [DecidableEq Ω] (σ : Equiv.Perm Ω) :
    toMatrix (permChi σ) = permMatrix σ := rfl

/-- Inner product with `permChi σ` on the left expressed as a Frobenius matrix trace. -/
theorem inner_permChi_left {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (σ : Equiv.Perm Ω)
    (ψ : L2PairGroupoid Ω) :
    ⟪permChi σ, ψ⟫_ℂ = ((permMatrix σ)ᴴ * toMatrix ψ).trace := by
  rw [inner_eq_trace_conjTranspose_mul, toMatrix_permChi]

/-- Inner product with `permChi σ` on the right expressed as a Frobenius matrix trace. -/
theorem inner_permChi_right {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ψ : L2PairGroupoid Ω)
    (σ : Equiv.Perm Ω) :
    ⟪ψ, permChi σ⟫_ℂ = ((toMatrix ψ)ᴴ * permMatrix σ).trace := by
  rw [inner_eq_trace_conjTranspose_mul, toMatrix_permChi]

/-- Coordinate sum formula for `⟪permChi σ, ψ⟫_ℂ`. -/
theorem inner_permChi_left_eq_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (σ : Equiv.Perm Ω) (ψ : L2PairGroupoid Ω) :
    ⟪permChi σ, ψ⟫_ℂ = ∑ j : Ω, ψ (σ j, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (σ j) (fun k _ hk ↦ by simp [hk])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- Coordinate sum formula for `⟪ψ, permChi σ⟫_ℂ`. -/
theorem inner_permChi_right_eq_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ψ : L2PairGroupoid Ω) (σ : Equiv.Perm Ω) :
    ⟪ψ, permChi σ⟫_ℂ = ∑ j : Ω, star (ψ (σ j, j)) := by
  rw [← inner_conj_symm, inner_permChi_left_eq_sum]
  simp [map_sum]

end PermutationRepresentation

/-! ### 2. Four Orthogonal Block Projectors and Balanced Subspace -/

section BlockProjectorsAndBalancedSubspace

@[simp]
private lemma toMatrix_add {Ω : Type*} (ψ₁ ψ₂ : L2PairGroupoid Ω) :
    toMatrix (ψ₁ + ψ₂) = toMatrix ψ₁ + toMatrix ψ₂ := rfl

@[simp]
private lemma toMatrix_sub {Ω : Type*} (ψ₁ ψ₂ : L2PairGroupoid Ω) :
    toMatrix (ψ₁ - ψ₂) = toMatrix ψ₁ - toMatrix ψ₂ := rfl

@[simp]
private lemma toMatrix_smul {Ω : Type*} (c : ℂ) (ψ : L2PairGroupoid Ω) :
    toMatrix (c • ψ) = c • toMatrix ψ := rfl

/-- Matrix realization of `0 : L2PairGroupoid Ω` is `0`. -/
@[simp]
lemma toMatrix_zero {Ω : Type*} :
    toMatrix (0 : L2PairGroupoid Ω) = 0 := rfl

/-- Injectivity of `toMatrix : L2PairGroupoid Ω → Matrix Ω Ω ℂ`. -/
lemma toMatrix_injective {Ω : Type*} :
    Function.Injective (toMatrix (Ω := Ω)) := by
  intro ψ₁ ψ₂ h
  ext ⟨j, k⟩
  exact congrArg (fun M : Matrix Ω Ω ℂ ↦ M j k) h

/-- Left-right matrix multiplication operator `ψ ↦ A * toMatrix ψ * B` on `L2PairGroupoid Ω`.
-/
noncomputable def sandwichCLM {Ω : Type*} [Fintype Ω] (A B : Matrix Ω Ω ℂ) :
    L2PairGroupoid Ω →L[ℂ] L2PairGroupoid Ω :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ ofFunL2 fun p : Ω × Ω ↦ (A * toMatrix ψ * B) p.1 p.2
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext ⟨j, k⟩
        change (A * toMatrix (ψ₁ + ψ₂) * B) j k =
          (A * toMatrix ψ₁ * B) j k + (A * toMatrix ψ₂ * B) j k
        rw [toMatrix_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun c ψ ↦ by
        ext ⟨j, k⟩
        change (A * toMatrix (c • ψ) * B) j k = c * (A * toMatrix ψ * B) j k
        rw [toMatrix_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] }

/-- Matrix realization of `sandwichCLM A B ψ`. -/
@[simp]
lemma toMatrix_sandwichCLM {Ω : Type*} [Fintype Ω] (A B : Matrix Ω Ω ℂ)
    (ψ : L2PairGroupoid Ω) :
    toMatrix (sandwichCLM A B ψ) = A * toMatrix ψ * B := rfl

/-- Composition law for `sandwichCLM`. -/
lemma sandwichCLM_comp {Ω : Type*} [Fintype Ω] (A₁ B₁ A₂ B₂ : Matrix Ω Ω ℂ) :
    sandwichCLM A₁ B₁ ∘L sandwichCLM A₂ B₂ = sandwichCLM (A₁ * A₂) (B₂ * B₁) := by
  ext ψ ⟨j, k⟩
  change (A₁ * (A₂ * toMatrix ψ * B₂) * B₁) j k = (A₁ * A₂ * toMatrix ψ * (B₂ * B₁)) j k
  simp only [Matrix.mul_assoc]

/-- Adjoint formula for `sandwichCLM`. -/
lemma sandwichCLM_adjoint {Ω : Type*} [Fintype Ω] (A B : Matrix Ω Ω ℂ) :
    (sandwichCLM A B).adjoint = sandwichCLM Aᴴ Bᴴ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro ψ₁ ψ₂
  simp only [inner_eq_trace_conjTranspose_mul, toMatrix_sandwichCLM,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc B, Matrix.trace_mul_comm B]
  simp only [Matrix.mul_assoc]

/-- Left matrix multiplication operator `ψ ↦ A * toMatrix ψ` on `L2PairGroupoid Ω`. -/
noncomputable def leftMulCLM {Ω : Type*} [Fintype Ω] (A : Matrix Ω Ω ℂ) :
    L2PairGroupoid Ω →L[ℂ] L2PairGroupoid Ω :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ ofFunL2 fun p : Ω × Ω ↦ (A * toMatrix ψ) p.1 p.2
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext ⟨j, k⟩
        change (A * toMatrix (ψ₁ + ψ₂)) j k = (A * toMatrix ψ₁) j k + (A * toMatrix ψ₂) j k
        rw [toMatrix_add, Matrix.mul_add, Matrix.add_apply]
      map_smul' := fun c ψ ↦ by
        ext ⟨j, k⟩
        change (A * toMatrix (c • ψ)) j k = c * (A * toMatrix ψ) j k
        rw [toMatrix_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] }

/-- Right matrix multiplication operator `ψ ↦ toMatrix ψ * B` on `L2PairGroupoid Ω`. -/
noncomputable def rightMulCLM {Ω : Type*} [Fintype Ω] (B : Matrix Ω Ω ℂ) :
    L2PairGroupoid Ω →L[ℂ] L2PairGroupoid Ω :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ ofFunL2 fun p : Ω × Ω ↦ (toMatrix ψ * B) p.1 p.2
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext ⟨j, k⟩
        change (toMatrix (ψ₁ + ψ₂) * B) j k = (toMatrix ψ₁ * B) j k + (toMatrix ψ₂ * B) j k
        rw [toMatrix_add, Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun c ψ ↦ by
        ext ⟨j, k⟩
        change (toMatrix (c • ψ) * B) j k = c * (toMatrix ψ * B) j k
        rw [toMatrix_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] }

/-- Uniform rank-one projector `P` on `Ω` with every entry equal to `(Fintype.card Ω)⁻¹`. -/
noncomputable def avgProj (Ω : Type*) [Fintype Ω] : Matrix Ω Ω ℂ :=
  Matrix.of fun _ _ ↦ ((Fintype.card Ω : ℂ)⁻¹)

/-- Definitional equation for `avgProj`. -/
theorem avgProj_def (Ω : Type*) [Fintype Ω] :
    avgProj Ω = Matrix.of fun _ _ ↦ ((Fintype.card Ω : ℂ)⁻¹) := rfl

/-- Entrywise evaluation of `avgProj`. -/
@[simp, grind =]
theorem avgProj_apply (Ω : Type*) [Fintype Ω] (j k : Ω) :
    avgProj Ω j k = ((Fintype.card Ω : ℂ)⁻¹) := rfl

/-- Complementary orthogonal projector `Q = 1 - P` on `Ω`. -/
noncomputable def orthAvgProj (Ω : Type*) [Fintype Ω] [DecidableEq Ω] : Matrix Ω Ω ℂ :=
  1 - avgProj Ω

/-- Definitional equation for `orthAvgProj`. -/
theorem orthAvgProj_def (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    orthAvgProj Ω = 1 - avgProj Ω := rfl

/-- Entrywise evaluation of `orthAvgProj`. -/
@[simp, grind =]
theorem orthAvgProj_apply (Ω : Type*) [Fintype Ω] [DecidableEq Ω] (j k : Ω) :
    orthAvgProj Ω j k = (if j = k then 1 else 0) - ((Fintype.card Ω : ℂ)⁻¹) := by
  simp [orthAvgProj_def, Matrix.one_apply]

/-- `avgProj Ω` is Hermitian (`Pᴴ = P`). -/
@[simp]
theorem avgProj_conjTranspose (Ω : Type*) [Fintype Ω] :
    (avgProj Ω)ᴴ = avgProj Ω := by
  ext j k; simp [Matrix.conjTranspose_apply]

/-- `avgProj Ω` satisfies `Matrix.IsHermitian`. -/
theorem isHermitian_avgProj (Ω : Type*) [Fintype Ω] :
    (avgProj Ω).IsHermitian :=
  avgProj_conjTranspose Ω

/-- `orthAvgProj Ω` is Hermitian (`Qᴴ = Q`). -/
@[simp]
theorem orthAvgProj_conjTranspose (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    (orthAvgProj Ω)ᴴ = orthAvgProj Ω := by
  simp [orthAvgProj_def, Matrix.conjTranspose_sub]

/-- `orthAvgProj Ω` satisfies `Matrix.IsHermitian`. -/
theorem isHermitian_orthAvgProj (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    (orthAvgProj Ω).IsHermitian :=
  orthAvgProj_conjTranspose Ω

/-- `avgProj Ω` is idempotent: `P * P = P`. -/
@[simp]
theorem avgProj_mul_self (Ω : Type*) [Fintype Ω] :
    avgProj Ω * avgProj Ω = avgProj Ω := by
  ext j k
  simp only [Matrix.mul_apply, avgProj_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h : (Fintype.card Ω : ℂ) = 0
  · simp [h]
  · rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- `avgProj Ω * orthAvgProj Ω = 0`. -/
@[simp]
theorem avgProj_mul_orthAvgProj (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    avgProj Ω * orthAvgProj Ω = 0 := by
  rw [orthAvgProj_def, Matrix.mul_sub, Matrix.mul_one, avgProj_mul_self, sub_self]

/-- `orthAvgProj Ω * avgProj Ω = 0`. -/
@[simp]
theorem orthAvgProj_mul_avgProj (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    orthAvgProj Ω * avgProj Ω = 0 := by
  rw [orthAvgProj_def, Matrix.sub_mul, Matrix.one_mul, avgProj_mul_self, sub_self]

/-- `orthAvgProj Ω` is idempotent: `Q * Q = Q`. -/
@[simp]
theorem orthAvgProj_mul_self (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    orthAvgProj Ω * orthAvgProj Ω = orthAvgProj Ω := by
  rw [orthAvgProj_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    avgProj_mul_self, sub_self, sub_zero]

/-- Completeness relation `avgProj Ω + orthAvgProj Ω = 1`. -/
@[simp]
theorem avgProj_add_orthAvgProj (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    avgProj Ω + orthAvgProj Ω = 1 := by
  rw [orthAvgProj_def, add_sub_cancel]

/-- Orthogonal block projector `Ψ ↦ P * Ψ * P` onto the trivial-representation block. -/
noncomputable def blockProj00 (Ω : Type*) [Fintype Ω] :
    L2PairGroupoid Ω →L[ℂ] L2PairGroupoid Ω :=
  sandwichCLM (avgProj Ω) (avgProj Ω)

/-- Orthogonal block projector `Ψ ↦ P * Ψ * Q` onto the constant-column, trace-free-row
block. -/
noncomputable def blockProj01 (Ω : Type*) [Fintype Ω] :
    L2PairGroupoid Ω →L[ℂ] L2PairGroupoid Ω :=
  leftMulCLM (avgProj Ω) - blockProj00 Ω

/-- Orthogonal block projector `Ψ ↦ Q * Ψ * P` onto the trace-free-column, constant-row
block. -/
noncomputable def blockProj10 (Ω : Type*) [Fintype Ω] :
    L2PairGroupoid Ω →L[ℂ] L2PairGroupoid Ω :=
  rightMulCLM (avgProj Ω) - blockProj00 Ω

/-- Orthogonal block projector `Ψ ↦ Q * Ψ * Q` onto the `(n - 1)²`-dimensional irreducible
block. -/
noncomputable def blockProj11 (Ω : Type*) [Fintype Ω] :
    L2PairGroupoid Ω →L[ℂ] L2PairGroupoid Ω :=
  1 - leftMulCLM (avgProj Ω) - rightMulCLM (avgProj Ω) + blockProj00 Ω

private lemma blockProj00_eq_sandwich {Ω : Type*} [Fintype Ω] :
    blockProj00 Ω = sandwichCLM (avgProj Ω) (avgProj Ω) := rfl

private lemma blockProj01_eq_sandwich {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    blockProj01 Ω = sandwichCLM (avgProj Ω) (orthAvgProj Ω) := by
  ext ψ ⟨j, k⟩
  change (avgProj Ω * toMatrix ψ) j k - (avgProj Ω * toMatrix ψ * avgProj Ω) j k =
    (avgProj Ω * toMatrix ψ * orthAvgProj Ω) j k
  simp [orthAvgProj_def, Matrix.mul_sub]

private lemma blockProj10_eq_sandwich {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    blockProj10 Ω = sandwichCLM (orthAvgProj Ω) (avgProj Ω) := by
  ext ψ ⟨j, k⟩
  change (toMatrix ψ * avgProj Ω) j k - (avgProj Ω * toMatrix ψ * avgProj Ω) j k =
    (orthAvgProj Ω * toMatrix ψ * avgProj Ω) j k
  simp [orthAvgProj_def, Matrix.sub_mul]

private lemma blockProj11_eq_sandwich {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    blockProj11 Ω = sandwichCLM (orthAvgProj Ω) (orthAvgProj Ω) := by
  ext ψ ⟨j, k⟩
  change ψ (j, k) - (avgProj Ω * toMatrix ψ) j k - (toMatrix ψ * avgProj Ω) j k +
      (avgProj Ω * toMatrix ψ * avgProj Ω) j k =
    (orthAvgProj Ω * toMatrix ψ * orthAvgProj Ω) j k
  simp [orthAvgProj_def, Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- Matrix representation of `blockProj00 Ω ψ`: `P * toMatrix ψ * P`. -/
@[simp]
theorem toMatrix_blockProj00 {Ω : Type*} [Fintype Ω] (ψ : L2PairGroupoid Ω) :
    toMatrix (blockProj00 Ω ψ) = avgProj Ω * toMatrix ψ * avgProj Ω := rfl

/-- Matrix representation of `blockProj01 Ω ψ`: `P * toMatrix ψ * Q`. -/
@[simp]
theorem toMatrix_blockProj01 {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ψ : L2PairGroupoid Ω) :
    toMatrix (blockProj01 Ω ψ) = avgProj Ω * toMatrix ψ * orthAvgProj Ω := by
  rw [blockProj01_eq_sandwich, toMatrix_sandwichCLM]

/-- Matrix representation of `blockProj10 Ω ψ`: `Q * toMatrix ψ * P`. -/
@[simp]
theorem toMatrix_blockProj10 {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ψ : L2PairGroupoid Ω) :
    toMatrix (blockProj10 Ω ψ) = orthAvgProj Ω * toMatrix ψ * avgProj Ω := by
  rw [blockProj10_eq_sandwich, toMatrix_sandwichCLM]

/-- Matrix representation of `blockProj11 Ω ψ`: `Q * toMatrix ψ * Q`. -/
@[simp]
theorem toMatrix_blockProj11 {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ψ : L2PairGroupoid Ω) :
    toMatrix (blockProj11 Ω ψ) = orthAvgProj Ω * toMatrix ψ * orthAvgProj Ω := by
  rw [blockProj11_eq_sandwich, toMatrix_sandwichCLM]

/-- Coordinate formula for `blockProj00 Ω ψ`. -/
theorem blockProj00_apply {Ω : Type*} [Fintype Ω] (ψ : L2PairGroupoid Ω) (p : Ω × Ω) :
    blockProj00 Ω ψ p =
      ((Fintype.card Ω : ℂ)⁻¹) * ((Fintype.card Ω : ℂ)⁻¹) *
        ∑ a : Ω, ∑ b : Ω, ψ (a, b) := by
  change (avgProj Ω * toMatrix ψ * avgProj Ω) p.1 p.2 = _
  simp only [Matrix.mul_apply, avgProj_apply, toMatrix_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Coordinate formula for `blockProj11 Ω ψ`. -/
theorem blockProj11_apply {Ω : Type*} [Fintype Ω] (ψ : L2PairGroupoid Ω) (p : Ω × Ω) :
    blockProj11 Ω ψ p =
      ψ p - ((Fintype.card Ω : ℂ)⁻¹) * (∑ b : Ω, ψ (p.1, b)) -
        ((Fintype.card Ω : ℂ)⁻¹) * (∑ a : Ω, ψ (a, p.2)) +
        ((Fintype.card Ω : ℂ)⁻¹) * ((Fintype.card Ω : ℂ)⁻¹) *
          ∑ a : Ω, ∑ b : Ω, ψ (a, b) := by
  have h00 := blockProj00_apply ψ p
  have hl : (leftMulCLM (avgProj Ω) ψ) p = ((Fintype.card Ω : ℂ)⁻¹) * ∑ a : Ω, ψ (a, p.2) := by
    change (avgProj Ω * toMatrix ψ) p.1 p.2 = _
    simp [Matrix.mul_apply, Finset.mul_sum]
  have hr : (rightMulCLM (avgProj Ω) ψ) p =
      ((Fintype.card Ω : ℂ)⁻¹) * ∑ b : Ω, ψ (p.1, b) := by
    change (toMatrix ψ * avgProj Ω) p.1 p.2 = _
    simp [Matrix.mul_apply, Finset.mul_sum, mul_comm]
  rw [blockProj11, add_apply, sub_apply, sub_apply, one_apply_eq_self,
    PiLp.add_apply, PiLp.sub_apply, PiLp.sub_apply, hl, hr, h00]
  ring

/-- Completeness of the four orthogonal block projectors:
`blockProj00 Ω + blockProj01 Ω + blockProj10 Ω + blockProj11 Ω = 1`. -/
theorem blockProj_sum_eq_one (Ω : Type*) [Fintype Ω] :
    blockProj00 Ω + blockProj01 Ω + blockProj10 Ω + blockProj11 Ω = 1 := by
  simp only [blockProj01, blockProj10, blockProj11]
  abel

/-- Idempotence of `blockProj00 Ω`. -/
@[simp]
theorem blockProj00_comp_self (Ω : Type*) [Fintype Ω] :
    blockProj00 Ω ∘L blockProj00 Ω = blockProj00 Ω := by
  rw [blockProj00_eq_sandwich, sandwichCLM_comp, avgProj_mul_self]

/-- Idempotence of `blockProj01 Ω`. -/
@[simp]
theorem blockProj01_comp_self (Ω : Type*) [Fintype Ω] :
    blockProj01 Ω ∘L blockProj01 Ω = blockProj01 Ω := by
  classical
  rw [blockProj01_eq_sandwich, sandwichCLM_comp, avgProj_mul_self, orthAvgProj_mul_self]

/-- Idempotence of `blockProj10 Ω`. -/
@[simp]
theorem blockProj10_comp_self (Ω : Type*) [Fintype Ω] :
    blockProj10 Ω ∘L blockProj10 Ω = blockProj10 Ω := by
  classical
  rw [blockProj10_eq_sandwich, sandwichCLM_comp, orthAvgProj_mul_self, avgProj_mul_self]

/-- Idempotence of `blockProj11 Ω`. -/
@[simp]
theorem blockProj11_comp_self (Ω : Type*) [Fintype Ω] :
    blockProj11 Ω ∘L blockProj11 Ω = blockProj11 Ω := by
  classical
  rw [blockProj11_eq_sandwich, sandwichCLM_comp, orthAvgProj_mul_self]

/-- Self-adjointness of `blockProj00 Ω`. -/
theorem isSelfAdjoint_blockProj00 (Ω : Type*) [Fintype Ω] :
    IsSelfAdjoint (blockProj00 Ω) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, blockProj00_eq_sandwich,
    sandwichCLM_adjoint, avgProj_conjTranspose]

/-- Self-adjointness of `blockProj01 Ω`. -/
theorem isSelfAdjoint_blockProj01 (Ω : Type*) [Fintype Ω] :
    IsSelfAdjoint (blockProj01 Ω) := by
  classical
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, blockProj01_eq_sandwich,
    sandwichCLM_adjoint, avgProj_conjTranspose, orthAvgProj_conjTranspose]

/-- Self-adjointness of `blockProj10 Ω`. -/
theorem isSelfAdjoint_blockProj10 (Ω : Type*) [Fintype Ω] :
    IsSelfAdjoint (blockProj10 Ω) := by
  classical
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, blockProj10_eq_sandwich,
    sandwichCLM_adjoint, orthAvgProj_conjTranspose, avgProj_conjTranspose]

/-- Self-adjointness of `blockProj11 Ω`. -/
theorem isSelfAdjoint_blockProj11 (Ω : Type*) [Fintype Ω] :
    IsSelfAdjoint (blockProj11 Ω) := by
  classical
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, blockProj11_eq_sandwich,
    sandwichCLM_adjoint, orthAvgProj_conjTranspose]

/-- Adjoint of `blockProj00 Ω` is itself. -/
@[simp]
lemma blockProj00_adjoint (Ω : Type*) [Fintype Ω] :
    (blockProj00 Ω).adjoint = blockProj00 Ω := (isSelfAdjoint_blockProj00 Ω).adjoint_eq

@[simp]
private lemma blockProj01_adjoint (Ω : Type*) [Fintype Ω] :
    (blockProj01 Ω).adjoint = blockProj01 Ω := (isSelfAdjoint_blockProj01 Ω).adjoint_eq

@[simp]
private lemma blockProj10_adjoint (Ω : Type*) [Fintype Ω] :
    (blockProj10 Ω).adjoint = blockProj10 Ω := (isSelfAdjoint_blockProj10 Ω).adjoint_eq

/-- Adjoint of `blockProj11 Ω` is itself. -/
@[simp]
lemma blockProj11_adjoint (Ω : Type*) [Fintype Ω] :
    (blockProj11 Ω).adjoint = blockProj11 Ω := (isSelfAdjoint_blockProj11 Ω).adjoint_eq

@[simp]
private lemma sandwichCLM_zero_left {Ω : Type*} [Fintype Ω] (B : Matrix Ω Ω ℂ) :
    sandwichCLM (0 : Matrix Ω Ω ℂ) B = 0 := by
  ext; simp [sandwichCLM]

@[simp]
private lemma sandwichCLM_zero_right {Ω : Type*} [Fintype Ω] (A : Matrix Ω Ω ℂ) :
    sandwichCLM A (0 : Matrix Ω Ω ℂ) = 0 := by
  ext; simp [sandwichCLM]

/-- Mutual orthogonality `blockProj00 Ω ∘L blockProj01 Ω = 0`. -/
@[simp]
theorem blockProj00_comp_blockProj01 (Ω : Type*) [Fintype Ω] :
    blockProj00 Ω ∘L blockProj01 Ω = 0 := by
  classical
  rw [blockProj00_eq_sandwich, blockProj01_eq_sandwich, sandwichCLM_comp, orthAvgProj_mul_avgProj]
  simp

/-- Mutual orthogonality `blockProj00 Ω ∘L blockProj10 Ω = 0`. -/
@[simp]
theorem blockProj00_comp_blockProj10 (Ω : Type*) [Fintype Ω] :
    blockProj00 Ω ∘L blockProj10 Ω = 0 := by
  classical
  rw [blockProj00_eq_sandwich, blockProj10_eq_sandwich, sandwichCLM_comp, avgProj_mul_orthAvgProj]
  simp

/-- Mutual orthogonality `blockProj00 Ω ∘L blockProj11 Ω = 0`. -/
@[simp]
theorem blockProj00_comp_blockProj11 (Ω : Type*) [Fintype Ω] :
    blockProj00 Ω ∘L blockProj11 Ω = 0 := by
  classical
  rw [blockProj00_eq_sandwich, blockProj11_eq_sandwich, sandwichCLM_comp, avgProj_mul_orthAvgProj]
  simp

/-- Mutual orthogonality `blockProj01 Ω ∘L blockProj00 Ω = 0`. -/
@[simp]
theorem blockProj01_comp_blockProj00 (Ω : Type*) [Fintype Ω] :
    blockProj01 Ω ∘L blockProj00 Ω = 0 := by
  classical
  rw [blockProj01_eq_sandwich, blockProj00_eq_sandwich, sandwichCLM_comp, avgProj_mul_orthAvgProj]
  simp

/-- Mutual orthogonality `blockProj01 Ω ∘L blockProj10 Ω = 0`. -/
@[simp]
theorem blockProj01_comp_blockProj10 (Ω : Type*) [Fintype Ω] :
    blockProj01 Ω ∘L blockProj10 Ω = 0 := by
  classical
  rw [blockProj01_eq_sandwich, blockProj10_eq_sandwich, sandwichCLM_comp, avgProj_mul_orthAvgProj]
  simp

/-- Mutual orthogonality `blockProj01 Ω ∘L blockProj11 Ω = 0`. -/
@[simp]
theorem blockProj01_comp_blockProj11 (Ω : Type*) [Fintype Ω] :
    blockProj01 Ω ∘L blockProj11 Ω = 0 := by
  classical
  rw [blockProj01_eq_sandwich, blockProj11_eq_sandwich, sandwichCLM_comp, avgProj_mul_orthAvgProj]
  simp

/-- Mutual orthogonality `blockProj10 Ω ∘L blockProj00 Ω = 0`. -/
@[simp]
theorem blockProj10_comp_blockProj00 (Ω : Type*) [Fintype Ω] :
    blockProj10 Ω ∘L blockProj00 Ω = 0 := by
  classical
  rw [blockProj10_eq_sandwich, blockProj00_eq_sandwich, sandwichCLM_comp, orthAvgProj_mul_avgProj]
  simp

/-- Mutual orthogonality `blockProj10 Ω ∘L blockProj01 Ω = 0`. -/
@[simp]
theorem blockProj10_comp_blockProj01 (Ω : Type*) [Fintype Ω] :
    blockProj10 Ω ∘L blockProj01 Ω = 0 := by
  classical
  rw [blockProj10_eq_sandwich, blockProj01_eq_sandwich, sandwichCLM_comp, orthAvgProj_mul_avgProj]
  simp

/-- Mutual orthogonality `blockProj10 Ω ∘L blockProj11 Ω = 0`. -/
@[simp]
theorem blockProj10_comp_blockProj11 (Ω : Type*) [Fintype Ω] :
    blockProj10 Ω ∘L blockProj11 Ω = 0 := by
  classical
  rw [blockProj10_eq_sandwich, blockProj11_eq_sandwich, sandwichCLM_comp, orthAvgProj_mul_avgProj]
  simp

/-- Mutual orthogonality `blockProj11 Ω ∘L blockProj00 Ω = 0`. -/
@[simp]
theorem blockProj11_comp_blockProj00 (Ω : Type*) [Fintype Ω] :
    blockProj11 Ω ∘L blockProj00 Ω = 0 := by
  classical
  rw [blockProj11_eq_sandwich, blockProj00_eq_sandwich, sandwichCLM_comp, orthAvgProj_mul_avgProj]
  simp

/-- Mutual orthogonality `blockProj11 Ω ∘L blockProj01 Ω = 0`. -/
@[simp]
theorem blockProj11_comp_blockProj01 (Ω : Type*) [Fintype Ω] :
    blockProj11 Ω ∘L blockProj01 Ω = 0 := by
  classical
  rw [blockProj11_eq_sandwich, blockProj01_eq_sandwich, sandwichCLM_comp, orthAvgProj_mul_avgProj]
  simp

/-- Mutual orthogonality `blockProj11 Ω ∘L blockProj10 Ω = 0`. -/
@[simp]
theorem blockProj11_comp_blockProj10 (Ω : Type*) [Fintype Ω] :
    blockProj11 Ω ∘L blockProj10 Ω = 0 := by
  classical
  rw [blockProj11_eq_sandwich, blockProj10_eq_sandwich, sandwichCLM_comp, avgProj_mul_orthAvgProj]
  simp

private lemma norm_sq_add_of_comp_zero {Ω : Type*} [Fintype Ω]
    {P Q : L2PairGroupoid Ω →L[ℂ] L2PairGroupoid Ω}
    (hP : P.adjoint = P) (hPQ : P ∘L Q = 0) (ψ : L2PairGroupoid Ω) :
    ‖P ψ + Q ψ‖ ^ 2 = ‖P ψ‖ ^ 2 + ‖Q ψ‖ ^ 2 := by
  have h : ⟪P ψ, Q ψ⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hP, ← ContinuousLinearMap.comp_apply,
      hPQ, zero_apply, inner_zero_right]
  apply Complex.ofReal_injective
  have h1 : ((‖P ψ + Q ψ‖ ^ 2 : ℝ) : ℂ) = ⟪P ψ + Q ψ, P ψ + Q ψ⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h2 : ((‖P ψ‖ ^ 2 : ℝ) : ℂ) = ⟪P ψ, P ψ⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h3 : ((‖Q ψ‖ ^ 2 : ℝ) : ℂ) = ⟪Q ψ, Q ψ⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [Complex.ofReal_add, h1, h2, h3, inner_add_left, inner_add_right, inner_add_right, h,
    ← inner_conj_symm (Q ψ) (P ψ), h, map_zero, add_zero, zero_add]

/-- Pythagorean norm-squared decomposition across the four orthogonal block projectors. -/
theorem norm_sq_eq_sum_blockProj {Ω : Type*} [Fintype Ω] (ψ : L2PairGroupoid Ω) :
    ‖ψ‖ ^ 2 =
      ‖blockProj00 Ω ψ‖ ^ 2 + ‖blockProj01 Ω ψ‖ ^ 2 +
        ‖blockProj10 Ω ψ‖ ^ 2 + ‖blockProj11 Ω ψ‖ ^ 2 := by
  have hsum : ψ = ((blockProj00 Ω + blockProj01 Ω) + blockProj10 Ω) ψ + blockProj11 Ω ψ := by
    simp only [blockProj01, blockProj10, blockProj11, add_apply, sub_apply, one_apply_eq_self]
    abel
  have ha1 : ((blockProj00 Ω + blockProj01 Ω) + blockProj10 Ω).adjoint =
      (blockProj00 Ω + blockProj01 Ω) + blockProj10 Ω := by
    simp only [map_add, blockProj00_adjoint, blockProj01_adjoint, blockProj10_adjoint]
  have ha2 : (blockProj00 Ω + blockProj01 Ω).adjoint = blockProj00 Ω + blockProj01 Ω := by
    simp only [map_add, blockProj00_adjoint, blockProj01_adjoint]
  have hc1 : ((blockProj00 Ω + blockProj01 Ω) + blockProj10 Ω) ∘L blockProj11 Ω = 0 := by
    simp only [ContinuousLinearMap.add_comp, blockProj00_comp_blockProj11,
      blockProj01_comp_blockProj11, blockProj10_comp_blockProj11, add_zero]
  have hc2 : (blockProj00 Ω + blockProj01 Ω) ∘L blockProj10 Ω = 0 := by
    simp only [ContinuousLinearMap.add_comp, blockProj00_comp_blockProj10,
      blockProj01_comp_blockProj10, add_zero]
  conv_lhs => rw [hsum]
  have hstep1 := norm_sq_add_of_comp_zero ha1 hc1 ψ
  have hstep2 := norm_sq_add_of_comp_zero ha2 hc2 ψ
  have hstep3 := norm_sq_add_of_comp_zero (blockProj00_adjoint Ω) (blockProj00_comp_blockProj01 Ω) ψ
  simp only [add_apply] at hstep1 hstep2 hstep3 ⊢
  linarith

/-- The balanced subspace `LinearMap.range (blockProj00 Ω + blockProj11 Ω) ⊆ L2PairGroupoid Ω`
spanned by the `1`-dimensional trivial block and the `(n - 1)²`-dimensional irreducible block. -/
noncomputable def balancedSubspace (Ω : Type*) [Fintype Ω] :
    Submodule ℂ (L2PairGroupoid Ω) :=
  LinearMap.range
    ((blockProj00 Ω + blockProj11 Ω : L2PairGroupoid Ω →L[ℂ] L2PairGroupoid Ω) :
      L2PairGroupoid Ω →ₗ[ℂ] L2PairGroupoid Ω)

/-- Definitional equation for `balancedSubspace`. -/
theorem balancedSubspace_def (Ω : Type*) [Fintype Ω] :
    balancedSubspace Ω =
      LinearMap.range
        ((blockProj00 Ω + blockProj11 Ω : L2PairGroupoid Ω →L[ℂ] L2PairGroupoid Ω) :
          L2PairGroupoid Ω →ₗ[ℂ] L2PairGroupoid Ω) := rfl

private lemma balancedProj_comp_self (Ω : Type*) [Fintype Ω] :
    (blockProj00 Ω + blockProj11 Ω) ∘L (blockProj00 Ω + blockProj11 Ω) =
      blockProj00 Ω + blockProj11 Ω := by
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    blockProj00_comp_self, blockProj00_comp_blockProj11, blockProj11_comp_blockProj00,
    blockProj11_comp_self, add_zero, zero_add]

/-- Membership in `balancedSubspace Ω` is equivalent to invariance under
`blockProj00 Ω + blockProj11 Ω`. -/
@[simp, grind =]
theorem mem_balancedSubspace_iff {Ω : Type*} [Fintype Ω] (ψ : L2PairGroupoid Ω) :
    ψ ∈ balancedSubspace Ω ↔ (blockProj00 Ω + blockProj11 Ω) ψ = ψ := by
  rw [balancedSubspace_def, LinearMap.mem_range]
  refine ⟨?_, fun h ↦ ⟨ψ, h⟩⟩
  rintro ⟨φ, rfl⟩
  have h := DFunLike.congr_fun (balancedProj_comp_self Ω) φ
  exact h

/-- Membership in `balancedSubspace Ω` is equivalent to vanishing of the off-diagonal block
projections `blockProj01 Ω ψ` and `blockProj10 Ω ψ`. -/
theorem mem_balancedSubspace_iff_blockProj_eq_zero {Ω : Type*} [Fintype Ω]
    (ψ : L2PairGroupoid Ω) :
    ψ ∈ balancedSubspace Ω ↔ blockProj01 Ω ψ = 0 ∧ blockProj10 Ω ψ = 0 := by
  rw [mem_balancedSubspace_iff]
  have hsum : ψ = blockProj00 Ω ψ + blockProj01 Ω ψ + blockProj10 Ω ψ + blockProj11 Ω ψ := by
    simp only [blockProj01, blockProj10, blockProj11, add_apply, sub_apply, one_apply_eq_self]
    abel
  refine ⟨fun h ↦ ?_, fun ⟨h01, h10⟩ ↦ ?_⟩
  · have h01' := congrArg (blockProj01 Ω) h
    have h10' := congrArg (blockProj10 Ω) h
    simp only [add_apply, map_add, ← ContinuousLinearMap.comp_apply,
      blockProj01_comp_blockProj00, blockProj01_comp_blockProj11, blockProj10_comp_blockProj00,
      blockProj10_comp_blockProj11, zero_apply, add_zero] at h01' h10'
    exact ⟨h01'.symm, h10'.symm⟩
  · conv_rhs => rw [hsum, h01, h10]
    simp only [add_apply, add_zero]

/-- Pythagorean norm-squared identity on `balancedSubspace Ω`. -/
theorem norm_sq_eq_of_mem_balancedSubspace {Ω : Type*} [Fintype Ω]
    {ψ : L2PairGroupoid Ω} (hψ : ψ ∈ balancedSubspace Ω) :
    ‖ψ‖ ^ 2 = ‖blockProj00 Ω ψ‖ ^ 2 + ‖blockProj11 Ω ψ‖ ^ 2 := by
  obtain ⟨h01, h10⟩ := (mem_balancedSubspace_iff_blockProj_eq_zero ψ).mp hψ
  rw [norm_sq_eq_sum_blockProj ψ, h01, h10, norm_zero]
  ring

/-- Multiplying `avgProj Ω` on the right by `permMatrix σ` yields `avgProj Ω`. -/
lemma avgProj_mul_permMatrix {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (σ : Equiv.Perm Ω) :
    avgProj Ω * permMatrix σ = avgProj Ω := by
  ext k j
  simp only [Matrix.mul_apply, avgProj_apply, permMatrix_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ j) (fun l _ hl ↦ by simp [hl])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma permMatrix_mul_avgProj {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (σ : Equiv.Perm Ω) :
    permMatrix σ * avgProj Ω = avgProj Ω := by
  ext k j
  simp only [Matrix.mul_apply, permMatrix_apply, avgProj_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ⁻¹ k) (fun l _ hl ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
  · simp
  · have hne : k ≠ σ l := fun hk ↦ hl ((Equiv.eq_symm_apply σ).mpr hk.symm)
    simp [hne]

/-- Every permutation characteristic vector `permChi σ` lies in `balancedSubspace Ω`. -/
theorem permChi_mem_balancedSubspace {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (σ : Equiv.Perm Ω) :
    permChi σ ∈ balancedSubspace Ω := by
  rw [mem_balancedSubspace_iff_blockProj_eq_zero]
  refine ⟨toMatrix_injective ?_, toMatrix_injective ?_⟩
  · rw [toMatrix_blockProj01, toMatrix_permChi, avgProj_mul_permMatrix,
      avgProj_mul_orthAvgProj, toMatrix_zero]
  · rw [toMatrix_blockProj10, toMatrix_permChi, mul_assoc, permMatrix_mul_avgProj,
      orthAvgProj_mul_avgProj, toMatrix_zero]

/-- Every bisection characteristic vector `bisectionChi b` lies in `balancedSubspace Ω`. -/
theorem bisectionChi_mem_balancedSubspace {Ω : Type*} [Fintype Ω]
    (b : GroupoidBisection (Codiscrete Ω)) :
    bisectionChi b ∈ balancedSubspace Ω := by
  classical
  rw [bisectionChi_eq_permChi]
  exact permChi_mem_balancedSubspace _

private lemma starProjection_balancedSubspace_eq {Ω : Type*} [Fintype Ω]
    (ψ : L2PairGroupoid Ω) :
    (balancedSubspace Ω).starProjection ψ = (blockProj00 Ω + blockProj11 Ω) ψ := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((mem_balancedSubspace_iff _).mpr (DFunLike.congr_fun (balancedProj_comp_self Ω) ψ))
    fun w ⟨u, hu⟩ ↦ ?_
  subst hu
  have hadj : (blockProj00 Ω + blockProj11 Ω).adjoint = blockProj00 Ω + blockProj11 Ω := by
    simp only [map_add, blockProj00_adjoint, blockProj11_adjoint]
  change ⟪ψ - (blockProj00 Ω + blockProj11 Ω) ψ, (blockProj00 Ω + blockProj11 Ω) u⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj, map_sub]
  have hcomp := DFunLike.congr_fun (balancedProj_comp_self Ω) ψ
  rw [ContinuousLinearMap.comp_apply] at hcomp
  rw [hcomp, sub_self, inner_zero_left]

end BlockProjectorsAndBalancedSubspace

/-! ### 3. 2-Transitive Frame Operator, Repaired Theorem 1, Sharpness & Erratum 2 -/

section TwoTransitiveFrame

/-- Normalized bisection frame operator
`S_G = (card G)⁻¹ ∑_{g ∈ G} |χ_g⟩ ⟨χ_g|` for a subgroup `G ≤ Equiv.Perm Ω`. -/
noncomputable def bisectionFrameOp {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) : L2PairGroupoid Ω →L[ℂ] L2PairGroupoid Ω := by
  classical
  exact ((Fintype.card G : ℂ)⁻¹) •
    ∑ g : G, (innerSL ℂ (permChi g.1)).smulRight (permChi g.1)

/-- Definitional equation for `bisectionFrameOp`. -/
theorem bisectionFrameOp_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) :
    bisectionFrameOp G =
      (by
        classical
        exact ((Fintype.card G : ℂ)⁻¹) •
          ∑ g : G, (innerSL ℂ (permChi g.1)).smulRight (permChi g.1)) := rfl

/-- Action of `bisectionFrameOp G` on `ψ : L2PairGroupoid Ω`. -/
@[simp, grind =]
theorem bisectionFrameOp_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [Fintype G] (ψ : L2PairGroupoid Ω) :
    bisectionFrameOp G ψ =
      ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ⟪permChi g.1, ψ⟫_ℂ • permChi g.1 := by
  classical
  simp only [bisectionFrameOp, smul_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  convert rfl

/-- Orbit-stabilizer counting lemma for a `2`-pretransitive subgroup `G ≤ Equiv.Perm Ω`
on single points: `#{g ∈ G | g j = k} * card Ω = card G`. -/
theorem card_filter_perm_apply_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [Fintype G] [MulAction.IsMultiplyPretransitive G Ω 2]
    (j k : Ω) :
    (Finset.univ.filter fun g : G ↦ g.1 j = k).card * Fintype.card Ω = Fintype.card G := by
  have : MulAction.IsPretransitive G Ω := MulAction.isPretransitive_of_is_two_pretransitive
  have hconst : ∀ a : Ω,
      (Finset.univ.filter fun g : G ↦ g.1 j = a).card =
        (Finset.univ.filter fun g : G ↦ g.1 j = k).card := by
    intro a
    obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq G a k
    have hg₀' : g₀.1 a = k := hg₀
    refine Finset.card_bij (fun g _ ↦ g₀ * g) (fun g hg ↦ ?_)
      (fun _ _ _ _ h ↦ mul_left_cancel h) (fun h hh ↦ ?_)
    · rw [Finset.mem_filter] at hg ⊢
      exact ⟨Finset.mem_univ _, by simp [hg.2, hg₀']⟩
    · rw [Finset.mem_filter] at hh
      refine ⟨g₀⁻¹ * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left g₀ h⟩
      simp [hh.2, ← hg₀']
  have hpart :
      ∑ a : Ω, (Finset.univ.filter fun g : G ↦ g.1 j = a).card = Fintype.card G := by
    rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_filter.mpr
      fun g _ ha hb ↦ hab (ha.symm.trans hb))]
    congr 1; ext g; simp
  rw [Finset.sum_congr rfl (fun a _ ↦ hconst a), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm] at hpart
  exact hpart

/-- Orbit-stabilizer counting lemma for a `2`-pretransitive subgroup `G ≤ Equiv.Perm Ω`
on ordered pairs of distinct points: `#{g ∈ G | g j = k ∧ g b = a} * (card Ω * (card Ω - 1)) =
card G` whenever `j ≠ b` and `k ≠ a`. -/
theorem card_filter_perm_apply_pair_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [Fintype G] [MulAction.IsMultiplyPretransitive G Ω 2]
    {j b k a : Ω} (hjb : j ≠ b) (hka : k ≠ a) :
    (Finset.univ.filter fun g : G ↦ g.1 j = k ∧ g.1 b = a).card *
        (Fintype.card Ω * (Fintype.card Ω - 1)) = Fintype.card G := by
  have hconst : ∀ u v : Ω, u ≠ v →
      (Finset.univ.filter fun g : G ↦ g.1 j = u ∧ g.1 b = v).card =
        (Finset.univ.filter fun g : G ↦ g.1 j = k ∧ g.1 b = a).card := by
    intro u v huv
    obtain ⟨g₀, hg₀k, hg₀a⟩ := (MulAction.is_two_pretransitive_iff.mp ‹_›) huv hka
    have hg₀k' : g₀.1 u = k := hg₀k
    have hg₀a' : g₀.1 v = a := hg₀a
    refine Finset.card_bij (fun g _ ↦ g₀ * g) (fun g hg ↦ ?_)
      (fun _ _ _ _ h ↦ mul_left_cancel h) (fun h hh ↦ ?_)
    · rw [Finset.mem_filter] at hg ⊢
      exact ⟨Finset.mem_univ _, by simp [hg.2.1, hg.2.2, hg₀k', hg₀a']⟩
    · rw [Finset.mem_filter] at hh
      refine ⟨g₀⁻¹ * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left g₀ h⟩
      simp [hh.2.1, hh.2.2, ← hg₀k', ← hg₀a']
  let P : Finset (Ω × Ω) := Finset.univ.filter fun p : Ω × Ω ↦ p.1 ≠ p.2
  have hP_card : P.card = Fintype.card Ω * (Fintype.card Ω - 1) := by
    have hbij : P = Finset.univ.biUnion fun u : Ω ↦
        (Finset.univ.erase u).image fun v : Ω ↦ (u, v) := by
      ext ⟨u, v⟩; simp [P, ne_comm]
    rw [hbij, Finset.card_biUnion (fun u₁ _ u₂ _ hu ↦ Finset.disjoint_left.mpr fun ⟨x, y⟩ hx hy ↦
      by rw [Finset.mem_image] at hx hy
         rcases hx with ⟨v₁, _, hxv₁⟩
         rcases hy with ⟨v₂, _, hyv₂⟩
         exact hu ((Prod.ext_iff.mp hxv₁).1.trans (Prod.ext_iff.mp hyv₂).1.symm))]
    have hsum :
        (∑ u : Ω, ((Finset.univ.erase u).image fun v : Ω ↦ (u, v)).card) =
          ∑ _u : Ω, (Fintype.card Ω - 1) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun v₁ v₂ h ↦ (Prod.mk.injEq u v₁ u v₂).mp h |>.2),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hpart :
      ∑ p ∈ P, (Finset.univ.filter fun g : G ↦ g.1 j = p.1 ∧ g.1 b = p.2).card =
        Fintype.card G := by
    rw [← Finset.card_biUnion (fun p₁ _ p₂ _ hp ↦ Finset.disjoint_filter.mpr
      fun g _ h₁ h₂ ↦ hp (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2)))]
    congr 1; ext g; simp [P, g.1.injective.ne hjb]
  rw [Finset.sum_congr rfl (fun p hp ↦ hconst p.1 p.2 (Finset.mem_filter.mp hp).2),
    Finset.sum_const, smul_eq_mul, hP_card, mul_comm] at hpart
  exact hpart

private lemma l2_sum_apply {Ω : Type*} {ι : Type*} (s : Finset ι)
    (f : ι → L2PairGroupoid Ω) (p : Ω × Ω) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Spectral decomposition of the bisection frame operator for any `2`-pretransitive
subgroup `G ≤ Equiv.Perm Ω`:
`bisectionFrameOp G = blockProj00 Ω + ((Fintype.card Ω : ℝ) - 1)⁻¹ • blockProj11 Ω`. -/
theorem bisectionFrameOp_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [MulAction.IsMultiplyPretransitive G Ω 2]
    (hΩ : 2 ≤ Fintype.card Ω) :
    bisectionFrameOp G =
      blockProj00 Ω + (((Fintype.card Ω : ℝ) - 1)⁻¹ : ℂ) • blockProj11 Ω := by
  classical
  ext ψ ⟨k, j⟩
  rw [bisectionFrameOp_apply, add_apply, smul_apply, PiLp.add_apply]
  simp_rw [PiLp.smul_apply, smul_eq_mul]
  have hG_ne : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  have hn_ne : (Fintype.card Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : ((Fintype.card Ω : ℂ) - 1) ≠ 0 := fun h ↦ by
    have hnat : Fintype.card Ω = 1 :=
      Nat.cast_injective (R := ℂ) (by simpa using sub_eq_zero.mp h)
    omega
  have hcast_n1 : (((Fintype.card Ω : ℝ) - 1)⁻¹ : ℂ) = ((Fintype.card Ω : ℂ) - 1)⁻¹ := by
    simp
  have h00_eval := blockProj00_apply ψ (k, j)
  have h11_eval := blockProj11_apply ψ (k, j)
  dsimp only at h11_eval
  rw [hcast_n1, h00_eval, h11_eval]
  have hsum_split :
      (∑ g : G, ⟪permChi g.1, ψ⟫_ℂ • permChi g.1) (k, j) =
        (∑ g : G, if k = g.1 j then ψ (k, j) else 0) +
        ∑ b ∈ Finset.univ.erase j, ∑ a ∈ Finset.univ.erase k,
          ((Finset.univ.filter fun g : G ↦ g.1 j = k ∧ g.1 b = a).card : ℂ) * ψ (a, b) := by
    rw [l2_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, permChi_apply, mul_ite, mul_one,
      mul_zero, inner_permChi_left_eq_sum]
    have hsplit_b : ∀ g : G,
        (if k = g.1 j then ∑ b : Ω, ψ (g.1 b, b) else 0) =
          (if k = g.1 j then ψ (k, j) else 0) +
          ∑ b ∈ Finset.univ.erase j, if k = g.1 j then ψ (g.1 b, b) else 0 := fun g ↦ by
      split_ifs with hkj
      · rw [← Finset.add_sum_erase Finset.univ (fun b ↦ ψ (g.1 b, b)) (Finset.mem_univ j), hkj]
      · rw [Finset.sum_const_zero, add_zero]
    simp_rw [hsplit_b, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
    have hsplit_a : ∀ g : G,
        (if k = g.1 j then ψ (g.1 b, b) else 0) =
          ∑ a ∈ Finset.univ.erase k, if g.1 j = k ∧ g.1 b = a then ψ (a, b) else 0 := fun g ↦ by
      by_cases hkj : g.1 j = k
      · have hne : g.1 b ≠ k := hkj ▸ g.1.injective.ne hbj
        have hL : (if k = g.1 j then ψ (g.1 b, b) else 0) = ψ (g.1 b, b) := by simp [hkj]
        have hR :
            (∑ a ∈ Finset.univ.erase k, if g.1 j = k ∧ g.1 b = a then ψ (a, b) else 0) =
              ψ (g.1 b, b) := by
          rw [Finset.sum_eq_single (g.1 b) (fun a _ ha ↦ by simp [Ne.symm ha])
            (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) h)]
          simp [hkj]
        exact hL.trans hR.symm
      · simp [Ne.symm hkj, hkj]
    simp_rw [hsplit_a]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ by simp [Finset.sum_ite]
  have hdiag_count :
      ((Fintype.card G : ℂ)⁻¹) * (∑ g : G, if k = g.1 j then ψ (k, j) else 0) =
        ((Fintype.card Ω : ℂ)⁻¹) * ψ (k, j) := by
    have hcardC :
        ((Finset.univ.filter fun g : G ↦ g.1 j = k).card : ℂ) * (Fintype.card Ω : ℂ) =
          (Fintype.card G : ℂ) := by exact_mod_cast card_filter_perm_apply_eq G j k
    have hsum_eq :
        (∑ g : G, if k = g.1 j then ψ (k, j) else 0) =
          ((Finset.univ.filter fun g : G ↦ g.1 j = k).card : ℂ) * ψ (k, j) := by
      have hcomm : (∑ g : G, if k = g.1 j then ψ (k, j) else 0) =
          ∑ g : G, if g.1 j = k then ψ (k, j) else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by simp only [eq_comm]
      rw [hcomm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq, ← mul_assoc]; congr 1; field_simp; exact hcardC
  have hoff_count :
      ((Fintype.card G : ℂ)⁻¹) *
        ∑ b ∈ Finset.univ.erase j, ∑ a ∈ Finset.univ.erase k,
          ((Finset.univ.filter fun g : G ↦ g.1 j = k ∧ g.1 b = a).card : ℂ) * ψ (a, b) =
        (((Fintype.card Ω : ℂ) * ((Fintype.card Ω : ℂ) - 1))⁻¹) *
          (((∑ a : Ω, ∑ b : Ω, ψ (a, b)) - (∑ a : Ω, ψ (a, j))) -
            ((∑ b : Ω, ψ (k, b)) - ψ (k, j))) := by
    rw [Finset.mul_sum]
    have hterm :
        (∑ b ∈ Finset.univ.erase j, ((Fintype.card G : ℂ)⁻¹) * ∑ a ∈ Finset.univ.erase k,
          ((Finset.univ.filter fun g : G ↦ g.1 j = k ∧ g.1 b = a).card : ℂ) * ψ (a, b)) =
          ∑ b ∈ Finset.univ.erase j,
            (((Fintype.card Ω : ℂ) * ((Fintype.card Ω : ℂ) - 1))⁻¹) *
              ∑ a ∈ Finset.univ.erase k, ψ (a, b) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hcard := card_filter_perm_apply_pair_eq G
        (Finset.mem_erase.mp hb).1.symm (Finset.mem_erase.mp ha).1.symm
      have hcardC :
          ((Finset.univ.filter fun g : G ↦ g.1 j = k ∧ g.1 b = a).card : ℂ) *
            ((Fintype.card Ω : ℂ) * ((Fintype.card Ω : ℂ) - 1)) =
            (Fintype.card G : ℂ) := by
        have hcast : ((Fintype.card Ω * (Fintype.card Ω - 1) : ℕ) : ℂ) =
            (Fintype.card Ω : ℂ) * ((Fintype.card Ω : ℂ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card Ω), Nat.cast_one]
        simpa [hcast] using congrArg (Nat.cast (R := ℂ)) hcard
      rw [← mul_assoc]; congr 1; field_simp; rw [mul_assoc]; exact hcardC
    rw [hterm, ← Finset.mul_sum]; congr 1
    simp_rw [fun b : Ω ↦ Finset.sum_erase_eq_sub (Finset.mem_univ k) (f := fun a ↦ ψ (a, b)),
      Finset.sum_sub_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    rw [Finset.sum_comm]
  rw [hsum_split, mul_add, hdiag_count, hoff_count]
  field_simp; ring

/-- Quadratic form identity for the bisection frame operator:
`(card G)⁻¹ ∑_{g ∈ G} ‖⟪permChi g.1, ψ⟫_ℂ‖² =`
`‖blockProj00 Ω ψ‖² + (card Ω - 1)⁻¹ ‖blockProj11 Ω ψ‖²`. -/
theorem bisectionFrameOp_quadratic {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [Fintype G] [MulAction.IsMultiplyPretransitive G Ω 2]
    (hΩ : 2 ≤ Fintype.card Ω) (ψ : L2PairGroupoid Ω) :
    ((Fintype.card G : ℝ)⁻¹) * ∑ g : G, ‖⟪permChi g.1, ψ⟫_ℂ‖ ^ 2 =
      ‖blockProj00 Ω ψ‖ ^ 2 + ((Fintype.card Ω : ℝ) - 1)⁻¹ * ‖blockProj11 Ω ψ‖ ^ 2 := by
  have hC :
      ⟪ψ, bisectionFrameOp G ψ⟫_ℂ =
        ⟪ψ, (blockProj00 Ω + (((Fintype.card Ω : ℝ) - 1)⁻¹ : ℂ) • blockProj11 Ω) ψ⟫_ℂ := by
    rw [bisectionFrameOp_eq G hΩ]
  have hL :
      ⟪ψ, bisectionFrameOp G ψ⟫_ℂ =
        ((((Fintype.card G : ℝ)⁻¹) * ∑ g : G, ‖⟪permChi g.1, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [bisectionFrameOp_apply, inner_smul_right, inner_sum]
    push_cast
    refine congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
    rw [inner_smul_right, ← inner_conj_symm, mul_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_conj, norm_inner_symm]
    push_cast; rfl
  have hR :
      ⟪ψ, (blockProj00 Ω + (((Fintype.card Ω : ℝ) - 1)⁻¹ : ℂ) • blockProj11 Ω) ψ⟫_ℂ =
        ((‖blockProj00 Ω ψ‖ ^ 2 + ((Fintype.card Ω : ℝ) - 1)⁻¹ * ‖blockProj11 Ω ψ‖ ^ 2 : ℝ) :
          ℂ) := by
    rw [add_apply, smul_apply, inner_add_right, inner_smul_right]
    have h00 : ⟪ψ, blockProj00 Ω ψ⟫_ℂ = ((‖blockProj00 Ω ψ‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [← blockProj00_comp_self Ω]
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
        blockProj00_adjoint, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    have h11 : ⟪ψ, blockProj11 Ω ψ⟫_ℂ = ((‖blockProj11 Ω ψ‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [← blockProj11_comp_self Ω]
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
        blockProj11_adjoint, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [h00, h11]; push_cast; rfl
  exact Complex.ofReal_injective (hL.symm.trans (hC.trans hR))

private lemma balancedPermChi_quad {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [Fintype G] [MulAction.IsMultiplyPretransitive G Ω 2]
    (hΩ : 2 ≤ Fintype.card Ω) (ψ : ↥(balancedSubspace Ω)) :
    ∑ g : G,
        ‖⟪((Real.sqrt (Fintype.card G) : ℂ)⁻¹) •
            (⟨(balancedSubspace Ω).starProjection (permChi g.1),
              Submodule.starProjection_apply_mem _ _⟩ : ↥(balancedSubspace Ω)),
          ψ⟫_ℂ‖ ^ 2 =
      ‖blockProj00 Ω (ψ : L2PairGroupoid Ω)‖ ^ 2 +
        ((Fintype.card Ω : ℝ) - 1)⁻¹ * ‖blockProj11 Ω (ψ : L2PairGroupoid Ω)‖ ^ 2 := by
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hterm : ∀ g : G,
      ‖⟪((Real.sqrt (Fintype.card G) : ℂ)⁻¹) •
          (⟨(balancedSubspace Ω).starProjection (permChi g.1),
            Submodule.starProjection_apply_mem _ _⟩ : ↥(balancedSubspace Ω)),
        ψ⟫_ℂ‖ ^ 2 =
        ((Fintype.card G : ℝ)⁻¹) * ‖⟪permChi g.1, (ψ : L2PairGroupoid Ω)⟫_ℂ‖ ^ 2 := fun g ↦ by
    have hproj : (balancedSubspace Ω).starProjection (permChi g.1) = permChi g.1 := by
      rw [starProjection_balancedSubspace_eq]
      exact (mem_balancedSubspace_iff (permChi g.1)).mp (permChi_mem_balancedSubspace g.1)
    change ‖⟪((Real.sqrt (Fintype.card G) : ℂ)⁻¹) •
        (balancedSubspace Ω).starProjection (permChi g.1), (ψ : L2PairGroupoid Ω)⟫_ℂ‖ ^ 2 = _
    rw [hproj, inner_smul_left, norm_mul, mul_pow]
    congr 1
    have hsc : (starRingEnd ℂ) ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) =
        (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) := by simp
    rw [hsc, Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hG_pos.le]
  simp_rw [hterm, ← Finset.mul_sum]
  exact bisectionFrameOp_quadratic G hΩ ψ

/-- Repaired Theorem 1: on `↥(balancedSubspace Ω)`, the normalized bisection frame
`(Real.sqrt (card G))⁻¹ • starProjection (permChi g)` has frame bounds
`((Fintype.card Ω - 1)⁻¹, 1)` whenever `G ≤ Equiv.Perm Ω` acts `2`-pretransitively and
`2 ≤ Fintype.card Ω`. -/
theorem hasBounds_balancedSubspace_permChi {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [Fintype G] [MulAction.IsMultiplyPretransitive G Ω 2]
    (hΩ : 2 ≤ Fintype.card Ω) :
    FiniteFrame.HasBounds ℂ (((Fintype.card Ω : ℝ) - 1)⁻¹) 1
      (fun g : G ↦ ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) •
        (⟨(balancedSubspace Ω).starProjection (permChi g.1),
          Submodule.starProjection_apply_mem _ _⟩ : ↥(balancedSubspace Ω))) := by
  have hn1_ge : (1 : ℝ) ≤ (Fintype.card Ω : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ Fintype.card Ω := by exact_mod_cast hΩ
    linarith
  have hinv_le : ((Fintype.card Ω : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1_ge
  refine ⟨inv_pos.mpr (lt_of_lt_of_le zero_lt_one hn1_ge), hinv_le, fun ψ ↦ ?_⟩
  change ((Fintype.card Ω : ℝ) - 1)⁻¹ * ‖(ψ : L2PairGroupoid Ω)‖ ^ 2 ≤ _ ∧
    _ ≤ 1 * ‖(ψ : L2PairGroupoid Ω)‖ ^ 2
  rw [balancedPermChi_quad G hΩ ψ, norm_sq_eq_of_mem_balancedSubspace ψ.2, mul_add, one_mul]
  have hlow :
      ((Fintype.card Ω : ℝ) - 1)⁻¹ * ‖blockProj00 Ω (ψ : L2PairGroupoid Ω)‖ ^ 2 +
        ((Fintype.card Ω : ℝ) - 1)⁻¹ * ‖blockProj11 Ω (ψ : L2PairGroupoid Ω)‖ ^ 2 ≤
      ‖blockProj00 Ω (ψ : L2PairGroupoid Ω)‖ ^ 2 +
        ((Fintype.card Ω : ℝ) - 1)⁻¹ * ‖blockProj11 Ω (ψ : L2PairGroupoid Ω)‖ ^ 2 := by
    gcongr
    exact mul_le_of_le_one_left (sq_nonneg _) hinv_le
  have hhigh :
      ‖blockProj00 Ω (ψ : L2PairGroupoid Ω)‖ ^ 2 +
        ((Fintype.card Ω : ℝ) - 1)⁻¹ * ‖blockProj11 Ω (ψ : L2PairGroupoid Ω)‖ ^ 2 ≤
      ‖blockProj00 Ω (ψ : L2PairGroupoid Ω)‖ ^ 2 +
        ‖blockProj11 Ω (ψ : L2PairGroupoid Ω)‖ ^ 2 := by
    gcongr
    exact mul_le_of_le_one_left (sq_nonneg _) hinv_le
  exact ⟨hlow, hhigh⟩

/-- The normalized bisection family is a finite frame on `↥(balancedSubspace Ω)` whenever
`G ≤ Equiv.Perm Ω` acts `2`-pretransitively and `2 ≤ Fintype.card Ω`. -/
theorem isFrame_balancedSubspace_permChi {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [Fintype G] [MulAction.IsMultiplyPretransitive G Ω 2]
    (hΩ : 2 ≤ Fintype.card Ω) :
    FiniteFrame.IsFrame ℂ
      (fun g : G ↦ ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) •
        (⟨(balancedSubspace Ω).starProjection (permChi g.1),
          Submodule.starProjection_apply_mem _ _⟩ : ↥(balancedSubspace Ω))) :=
  (hasBounds_balancedSubspace_permChi G hΩ).isFrame

/-- Sharpness of the upper frame bound `1` on `↥(balancedSubspace Ω)`. -/
theorem exists_balancedSubspace_upper_sharpness {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [Fintype G] [MulAction.IsMultiplyPretransitive G Ω 2]
    (hΩ : 2 ≤ Fintype.card Ω) :
    ∃ ψ : ↥(balancedSubspace Ω), ψ ≠ 0 ∧
      ∑ g : G,
          ‖⟪((Real.sqrt (Fintype.card G) : ℂ)⁻¹) •
              (⟨(balancedSubspace Ω).starProjection (permChi g.1),
                Submodule.starProjection_apply_mem _ _⟩ : ↥(balancedSubspace Ω)),
            ψ⟫_ℂ‖ ^ 2 =
        1 * ‖ψ‖ ^ 2 := by
  have : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  let φ : L2PairGroupoid Ω := ofFunL2 fun _ ↦ 1
  have h00 : blockProj00 Ω φ = φ := by
    ext ⟨k, j⟩
    rw [blockProj00_apply]
    simp only [φ, ofFunL2_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hn : (Fintype.card Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have h11 : blockProj11 Ω φ = 0 := by
    rw [← h00, ← ContinuousLinearMap.comp_apply, blockProj11_comp_blockProj00, zero_apply]
  have hmem : φ ∈ balancedSubspace Ω := by
    rw [mem_balancedSubspace_iff, add_apply, h00, h11, add_zero]
  let ψ : ↥(balancedSubspace Ω) := ⟨φ, hmem⟩
  have hψ_ne : ψ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : ↥(balancedSubspace Ω) ↦
      (x : L2PairGroupoid Ω) (Classical.arbitrary Ω, Classical.arbitrary Ω)) h
    simp [ψ, φ] at h0
  refine ⟨ψ, hψ_ne, ?_⟩
  change _ = 1 * ‖(ψ : L2PairGroupoid Ω)‖ ^ 2
  rw [balancedPermChi_quad G hΩ ψ, one_mul, norm_sq_eq_of_mem_balancedSubspace ψ.2]
  simp [ψ, h11]

/-- Sharpness of the lower frame bound `(Fintype.card Ω - 1)⁻¹` on `↥(balancedSubspace Ω)`. -/
theorem exists_balancedSubspace_lower_sharpness {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [Fintype G] [MulAction.IsMultiplyPretransitive G Ω 2]
    (hΩ : 2 ≤ Fintype.card Ω) :
    ∃ ψ : ↥(balancedSubspace Ω), ψ ≠ 0 ∧
      ∑ g : G,
          ‖⟪((Real.sqrt (Fintype.card G) : ℂ)⁻¹) •
              (⟨(balancedSubspace Ω).starProjection (permChi g.1),
                Submodule.starProjection_apply_mem _ _⟩ : ↥(balancedSubspace Ω)),
            ψ⟫_ℂ‖ ^ 2 =
        ((Fintype.card Ω : ℝ) - 1)⁻¹ * ‖ψ‖ ^ 2 := by
  obtain ⟨ω₀, _, _⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card Ω)
  let δ : L2PairGroupoid Ω := ofFunL2 fun p : Ω × Ω ↦ if p = (ω₀, ω₀) then 1 else 0
  let φ : L2PairGroupoid Ω := blockProj11 Ω δ
  have h11 : blockProj11 Ω φ = φ := by
    change (blockProj11 Ω ∘L blockProj11 Ω) δ = blockProj11 Ω δ
    rw [blockProj11_comp_self]
  have h00 : blockProj00 Ω φ = 0 := by
    change (blockProj00 Ω ∘L blockProj11 Ω) δ = 0
    rw [blockProj00_comp_blockProj11]
    rfl
  have hmem : φ ∈ balancedSubspace Ω := by
    rw [mem_balancedSubspace_iff, add_apply, h00, h11, zero_add]
  let ψ : ↥(balancedSubspace Ω) := ⟨φ, hmem⟩
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have heval := congrArg (fun x : L2PairGroupoid Ω ↦ x (ω₀, ω₀)) h0
    have hs1 : (∑ b : Ω, if b = ω₀ then (1 : ℂ) else 0) = 1 := by simp
    have hs3 : (∑ a : Ω, ∑ b : Ω, if a = ω₀ ∧ b = ω₀ then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single ω₀ (fun a _ ha ↦ by simp [ha])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have hval : φ (ω₀, ω₀) =
        (1 - ((Fintype.card Ω : ℂ)⁻¹)) * (1 - ((Fintype.card Ω : ℂ)⁻¹)) := by
      simp only [φ, blockProj11_apply, δ, ofFunL2_apply, Prod.mk.injEq,
        and_true, true_and, ↓reduceIte, hs1, hs3]
      ring
    have heval' :
        (1 - ((Fintype.card Ω : ℂ)⁻¹)) * (1 - ((Fintype.card Ω : ℂ)⁻¹)) = 0 := by
      simpa [hval] using heval.symm
    have hsub : (1 : ℂ) - ((Fintype.card Ω : ℂ)⁻¹) = 0 := by
      rcases mul_eq_zero.mp heval' with h | h <;> exact h
    have hinv1 : ((Fintype.card Ω : ℂ)⁻¹) = 1 := by linear_combination -hsub
    have hn : (Fintype.card Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcardC : (Fintype.card Ω : ℂ) = ((1 : ℕ) : ℂ) := by
      simpa [hn] using congrArg Inv.inv hinv1
    have hnat : Fintype.card Ω = 1 := Nat.cast_injective hcardC
    omega
  refine ⟨ψ, fun h ↦ hφ_ne (congrArg Subtype.val h), ?_⟩
  change _ = ((Fintype.card Ω : ℝ) - 1)⁻¹ * ‖(ψ : L2PairGroupoid Ω)‖ ^ 2
  rw [balancedPermChi_quad G hΩ ψ, norm_sq_eq_of_mem_balancedSubspace ψ.2]
  simp [ψ, h00, h11]

/-- Non-tightness of the normalized bisection frame on `balancedSubspace Ω` when
`3 ≤ Fintype.card Ω` ($n > 2$, Section 4.3, conclusion of Theorem 1, line 517): because the upper
frame bound `1` and lower frame bound `(n - 1)⁻¹` are both attained and `(n - 1)⁻¹ < 1` for
$n \ge 3$, the frame is not tight for any frame constant `A : ℝ`. -/
theorem not_isTight_balancedSubspace_permChi {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [Fintype G] [MulAction.IsMultiplyPretransitive G Ω 2]
    (hΩ : 3 ≤ Fintype.card Ω) (A : ℝ) :
    ¬ FiniteFrame.IsTight ℂ A
      (fun g : G ↦
        ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) •
          (⟨(balancedSubspace Ω).starProjection (permChi g.1),
            Submodule.starProjection_apply_mem _ _⟩ : ↥(balancedSubspace Ω))) := by
  intro hA
  obtain ⟨ψ₁, hψ₁_ne, hψ₁_eq⟩ := exists_balancedSubspace_upper_sharpness G (by omega)
  obtain ⟨ψ₂, hψ₂_ne, hψ₂_eq⟩ := exists_balancedSubspace_lower_sharpness G (by omega)
  have h1 : A * ‖ψ₁‖ ^ 2 = 1 * ‖ψ₁‖ ^ 2 :=
    (hA.sum_norm_inner_sq ψ₁).symm.trans hψ₁_eq
  have h2 : A * ‖ψ₂‖ ^ 2 = ((Fintype.card Ω : ℝ) - 1)⁻¹ * ‖ψ₂‖ ^ 2 :=
    (hA.sum_norm_inner_sq ψ₂).symm.trans hψ₂_eq
  have hA1 : A = 1 :=
    mul_right_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hψ₁_ne)).ne' h1
  have hA2 : A = ((Fintype.card Ω : ℝ) - 1)⁻¹ :=
    mul_right_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hψ₂_ne)).ne' h2
  have heq : ((Fintype.card Ω : ℝ) - 1)⁻¹ = 1 := hA2.symm.trans hA1
  have hgt : (1 : ℝ) < (Fintype.card Ω : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Fintype.card Ω : ℝ) := by exact_mod_cast hΩ
    linarith
  have hlt : ((Fintype.card Ω : ℝ) - 1)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hgt
  linarith

/-- Erratum 2 (part 1): for `2 ≤ Fintype.card Ω`, the full family
`permChi : Equiv.Perm Ω → L2PairGroupoid Ω` is not a frame on `L2PairGroupoid Ω`, as
`range (blockProj01 Ω) ⊕ range (blockProj10 Ω)` lies in its kernel. -/
theorem not_isFrame_permChi_full {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hΩ : 2 ≤ Fintype.card Ω) :
    ¬ FiniteFrame.IsFrame ℂ (permChi : Equiv.Perm Ω → L2PairGroupoid Ω) := by
  obtain ⟨ω₀, ω₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card Ω)
  let ψ₀ : L2PairGroupoid Ω :=
    ofFunL2 fun p : Ω × Ω ↦ if p.1 = ω₀ then 1 else if p.1 = ω₁ then -1 else 0
  have hψ₀_ne : ψ₀ ≠ 0 := fun h ↦ by
    have hval := congrArg (fun x : L2PairGroupoid Ω ↦ x (ω₀, ω₀)) h
    simp [ψ₀] at hval
  have horth : ∀ σ : Equiv.Perm Ω, ⟪permChi σ, ψ₀⟫_ℂ = 0 := fun σ ↦ by
    rw [inner_permChi_left_eq_sum]
    simp only [ψ₀, ofFunL2_apply]
    rw [Equiv.sum_comp σ fun k : Ω ↦ if k = ω₀ then (1 : ℂ) else if k = ω₁ then -1 else 0,
      Finset.sum_eq_add ω₀ ω₁ hne (fun k _ hk ↦ by simp [hk.1, hk.2])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hne.symm]
  rintro ⟨A, B, hAB⟩
  have hlow := hAB.lower_bound ψ₀
  simp_rw [horth, norm_zero, sq, mul_zero, Finset.sum_const_zero] at hlow
  linarith [mul_pos hAB.pos_lower (sq_pos_of_pos (norm_pos_iff.mpr hψ₀_ne))]

/-- Erratum 2 (part 2): on `Ω = Fin 3`, there exists a nonzero balanced vector `ψ` achieving
equality in the lower frame bound `(3 - 1)⁻¹ ‖ψ‖²`, disproving the strict inequality `>`. -/
theorem exists_strict_lower_frame_bound_counterexample :
    ∃ ψ ∈ balancedSubspace (Fin 3), ψ ≠ 0 ∧
      ((3 : ℝ) - 1)⁻¹ * ‖ψ‖ ^ 2 =
        ((Nat.factorial 3 : ℝ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin 3), ‖⟪permChi σ, ψ⟫_ℂ‖ ^ 2 := by
  let δ : L2PairGroupoid (Fin 3) := ofFunL2 fun p : Fin 3 × Fin 3 ↦ if p = (0, 0) then 1 else 0
  let ψ : L2PairGroupoid (Fin 3) := blockProj11 (Fin 3) δ
  have h11 : blockProj11 (Fin 3) ψ = ψ := by
    change (blockProj11 (Fin 3) ∘L blockProj11 (Fin 3)) δ = blockProj11 (Fin 3) δ
    rw [blockProj11_comp_self]
  have h00 : blockProj00 (Fin 3) ψ = 0 := by
    change (blockProj00 (Fin 3) ∘L blockProj11 (Fin 3)) δ = 0
    rw [blockProj00_comp_blockProj11]
    rfl
  have hmem : ψ ∈ balancedSubspace (Fin 3) := by
    rw [mem_balancedSubspace_iff, add_apply, h00, h11, zero_add]
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    have heval := congrArg (fun x : L2PairGroupoid (Fin 3) ↦ x (0, 0)) h0
    have hval : ψ (0, 0) = (4 / 9 : ℂ) := by
      simp only [ψ, blockProj11_apply, δ, ofFunL2_apply, Fintype.card_fin, Fin.sum_univ_three]
      norm_num
    rw [PiLp.zero_apply, hval] at heval
    norm_num at heval
  refine ⟨ψ, hmem, hψ_ne, ?_⟩
  have hquad := bisectionFrameOp_quadratic (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    (by simp : 2 ≤ Fintype.card (Fin 3)) ψ
  have hsum :
      ((Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) : ℝ)⁻¹) *
          ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))), ‖⟪permChi g.1, ψ⟫_ℂ‖ ^ 2 =
        ((Nat.factorial 3 : ℝ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin 3), ‖⟪permChi σ, ψ⟫_ℂ‖ ^ 2 := by
    have hcard : Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) = Nat.factorial 3 := by
      rw [Fintype.card_congr (Subgroup.topEquiv (G := Equiv.Perm (Fin 3))).toEquiv,
        Fintype.card_perm, Fintype.card_fin]
    rw [hcard]
    exact congrArg _ (Fintype.sum_equiv (Subgroup.topEquiv (G := Equiv.Perm (Fin 3))).toEquiv
      (fun g ↦ ‖⟪permChi g.1, ψ⟫_ℂ‖ ^ 2) (fun σ ↦ ‖⟪permChi σ, ψ⟫_ℂ‖ ^ 2) (fun _ ↦ rfl))
  rw [← hsum, hquad, h00, h11]
  simp

end TwoTransitiveFrame

end Papers.arxiv_2205_00170
