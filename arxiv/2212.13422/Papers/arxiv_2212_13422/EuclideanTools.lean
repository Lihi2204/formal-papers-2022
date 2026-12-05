module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Lämmel, Vladimir Shikhman,
   "Global aspects of the continuous reformulation for cardinality-constrained optimization
   problems", arXiv:2212.13422, https://arxiv.org/abs/2212.13422. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuadraticForm.Signature
public import PaperLib.Optimization.NonlinearProgramming.SecondOrderNecessity
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Euclidean Product Space, Calculus Rules, and Quadratic-Index Tools

Foundational finite-dimensional Euclidean tools for the product decision space
$\mathbb{R}^n \times \mathbb{R}^n$ and restricted Hessian bilinear forms used across the
formalization of *Global aspects of the continuous reformulation for cardinality-constrained
optimization problems* (`arXiv:2212.13422`).

## Main declarations

- **Product Euclidean space (`PairSpace n`)**:
  `PairSpace`, `pairSpace_def`, `pairVec`, `fstVec`, `sndVec`, `inner_pairVec`,
  `inner_eq_inner_fstVec_add_sndVec`, `norm_sq_pairVec`, `norm_fstVec_le`, `norm_sndVec_le`,
  `norm_pairVec_zero`, `norm_zero_pairVec`, `pairVec_injective`, `pairVec_inj`,
  `pairVec_eq_zero_iff`, `coordVec`, `pairInlVec`, `pairInrVec`, `onesVec`,
  `pairVec_coordVec_zero`, `pairVec_zero_coordVec`, `sum_pairInrVec_eq`, `sum_coordVec_eq`,
  `inner_coordVec_left`, `inner_coordVec_right`, `inner_pairInlVec_left`,
  `inner_pairInlVec_right`, `inner_pairInrVec_left`, `inner_pairInrVec_right`,
  `inner_onesVec_left`, `inner_onesVec_right`.
- **Continuous linear projections and block independence**:
  `fstVecL`, `sndVecL`, `inlPairL`, `inrPairL`, `fstVecL_comp_inlPairL`,
  `fstVecL_comp_inrPairL`, `sndVecL_comp_inlPairL`, `sndVecL_comp_inrPairL`,
  `linearIndependent_coordVec`, `linearIndependent_pairVec_zero`,
  `linearIndependent_zero_pairVec`, `linearIndependent_pairVec_inl_inr`.
- **First- and second-order calculus on `PairSpace n`**:
  `contDiffAt_comp_fstVec`, `contDiff_comp_fstVec`, `differentiableAt_comp_fstVec_iff`,
  `fderiv_comp_fstVec`, `gradient_comp_fstVec`, `contDiff_fstVec_apply`,
  `contDiff_sndVec_apply`, `contDiff_inner_const_sndVec`, `contDiff_sum_sndVec`,
  `contDiff_coord_mul`, `fderiv_fst_apply`, `gradient_fst_apply`, `fderiv_snd_apply`,
  `gradient_snd_apply`, `fderiv_inner_const_sndVec`, `gradient_inner_const_sndVec`,
  `fderiv_sum_sndVec`, `gradient_sum_sndVec`, `gradient_sum_sndVec_sub`,
  `fderiv_coord_mul`, `gradient_coord_mul`, `fderiv_fderiv_comp_fstVec_eq`,
  `fderiv_fderiv_comp_fstVec`, `fderiv_fderiv_add_of_contDiffAt`,
  `fderiv_fderiv_sub_of_contDiffAt`, `fderiv_fderiv_smul_of_contDiffAt`,
  `fderiv_fderiv_sum_of_contDiffAt`, `fderiv_fderiv_of_hasFDerivAt_const`,
  `fderiv_fderiv_add_of_hasFDerivAt_const`,
  `fderiv_fderiv_sub_of_hasFDerivAt_const`, `fderiv_fderiv_add_affine`,
  `fderiv_fderiv_sub_affine`, `hasFDerivAt_const_inner_sndVec`,
  `hasFDerivAt_const_mul_sum_sndVec_sub`, `hasFDerivAt_const_mul_sndVec_sub`,
  `hasFDerivAt_const_mul_fstVec_apply`, `hasFDerivAt_const_mul_sndVec_apply`,
  `fderiv_fderiv_comp_fstVec_add_affine`.
- **Second-derivative bilinear forms, inertia, eigenvalues, and congruence**:
  `sndDerivBilin`, `isSymm_sndDerivBilin`, `sigNeg_restrict_eq_zero_iff_forall_nonneg`,
  `isHermitian_toMatrix_restrict`, `sigNeg_toQuadraticForm'_eq_card_neg_eigenvalues`,
  `sigNeg_restrict_eq_card_neg_eigenvalues`, `nondegenerate_and_sigNeg_congr`.

## Source correspondence

Supports the ambient product space $(x, y) \in \mathbb{R}^{2n}$, the block-separated LICQ and
gradient calculations, the second-order Lagrangian Hessian identities, and the identification of
negative-eigenvalue quadratic indices with Sylvester negative inertia across the CCOP and MPOC
tangent spaces in `arXiv:2212.13422`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2212_13422

/-! ### 1. Product Euclidean Space `PairSpace n` -/

section PairSpaceBasic

/-- The `2n`-dimensional real Euclidean product space `EuclideanSpace ℝ (Fin n ⊕ Fin n)`
representing `(x, y) ∈ ℝⁿ × ℝⁿ`. -/
abbrev PairSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- Definitional unfolding of `PairSpace`. -/
theorem pairSpace_def (n : ℕ) : PairSpace n = EuclideanSpace ℝ (Fin n ⊕ Fin n) := rfl

/-- Embed a pair `(x, y)` of vectors in `EuclideanSpace ℝ (Fin n)` into `PairSpace n`. -/
def pairVec {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : PairSpace n :=
  WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)

/-- Definitional unfolding of `pairVec`. -/
theorem pairVec_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    pairVec x y = WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp) := rfl

/-- Extract the first `Fin n`-block `x` from `z : PairSpace n`. -/
def fstVec {n : ℕ} (z : PairSpace n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ z (Sum.inl i))

/-- Definitional unfolding of `fstVec`. -/
theorem fstVec_def {n : ℕ} (z : PairSpace n) :
    fstVec z = WithLp.toLp 2 (fun i ↦ z (Sum.inl i)) := rfl

/-- Extract the second `Fin n`-block `y` from `z : PairSpace n`. -/
def sndVec {n : ℕ} (z : PairSpace n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ z (Sum.inr i))

/-- Definitional unfolding of `sndVec`. -/
theorem sndVec_def {n : ℕ} (z : PairSpace n) :
    sndVec z = WithLp.toLp 2 (fun i ↦ z (Sum.inr i)) := rfl

@[simp, grind =]
theorem pairVec_inl {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    pairVec x y (Sum.inl i) = x i := rfl

@[simp, grind =]
theorem pairVec_inr {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    pairVec x y (Sum.inr i) = y i := rfl

@[simp, grind =]
theorem fstVec_apply {n : ℕ} (z : PairSpace n) (i : Fin n) :
    fstVec z i = z (Sum.inl i) := rfl

@[simp, grind =]
theorem sndVec_apply {n : ℕ} (z : PairSpace n) (i : Fin n) :
    sndVec z i = z (Sum.inr i) := rfl

@[simp, grind =]
theorem fstVec_pairVec {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    fstVec (pairVec x y) = x := by
  ext i; rfl

@[simp, grind =]
theorem sndVec_pairVec {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    sndVec (pairVec x y) = y := by
  ext i; rfl

@[simp, grind =]
theorem pairVec_fstVec_sndVec {n : ℕ} (z : PairSpace n) :
    pairVec (fstVec z) (sndVec z) = z := by
  ext k
  rcases k with i | i <;> rfl

/-- `pairVec` is injective on pairs `(x, y)`. -/
theorem pairVec_injective (n : ℕ) :
    Function.Injective (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      pairVec p.1 p.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hx := congr_arg fstVec h
  have hy := congr_arg sndVec h
  simp only [fstVec_pairVec, sndVec_pairVec] at hx hy
  exact Prod.ext hx hy

/-- Extensional equality criterion for `pairVec`. -/
@[simp, grind =]
theorem pairVec_inj {n : ℕ} {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin n)} :
    pairVec x₁ y₁ = pairVec x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa only [fstVec_pairVec] using congr_arg fstVec h,
      by simpa only [sndVec_pairVec] using congr_arg sndVec h⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

@[simp, grind =]
theorem pairVec_zero (n : ℕ) :
    pairVec (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  ext k; rcases k with i | i <;> rfl

@[simp, grind =]
theorem pairVec_eq_zero_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} :
    pairVec x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← pairVec_zero n, pairVec_inj]

@[simp, grind =]
theorem pairVec_add {n : ℕ} (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin n)) :
    pairVec x₁ y₁ + pairVec x₂ y₂ = pairVec (x₁ + x₂) (y₁ + y₂) := by
  ext k; rcases k with i | i <;> rfl

@[simp, grind =]
theorem pairVec_sub {n : ℕ} (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin n)) :
    pairVec x₁ y₁ - pairVec x₂ y₂ = pairVec (x₁ - x₂) (y₁ - y₂) := by
  ext k; rcases k with i | i <;> rfl

@[simp, grind =]
theorem pairVec_neg {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    -pairVec x y = pairVec (-x) (-y) := by
  ext k; rcases k with i | i <;> rfl

@[simp, grind =]
theorem pairVec_smul {n : ℕ} (r : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    r • pairVec x y = pairVec (r • x) (r • y) := by
  ext k; rcases k with i | i <;> rfl

@[simp, grind =]
theorem fstVec_zero (n : ℕ) : fstVec (0 : PairSpace n) = 0 := by
  ext i; rfl

@[simp, grind =]
theorem sndVec_zero (n : ℕ) : sndVec (0 : PairSpace n) = 0 := by
  ext i; rfl

@[simp, grind =]
theorem fstVec_add {n : ℕ} (z₁ z₂ : PairSpace n) :
    fstVec (z₁ + z₂) = fstVec z₁ + fstVec z₂ := by
  ext i; rfl

@[simp, grind =]
theorem sndVec_add {n : ℕ} (z₁ z₂ : PairSpace n) :
    sndVec (z₁ + z₂) = sndVec z₁ + sndVec z₂ := by
  ext i; rfl

@[simp, grind =]
theorem fstVec_sub {n : ℕ} (z₁ z₂ : PairSpace n) :
    fstVec (z₁ - z₂) = fstVec z₁ - fstVec z₂ := by
  ext i; rfl

@[simp, grind =]
theorem sndVec_sub {n : ℕ} (z₁ z₂ : PairSpace n) :
    sndVec (z₁ - z₂) = sndVec z₁ - sndVec z₂ := by
  ext i; rfl

@[simp, grind =]
theorem fstVec_neg {n : ℕ} (z : PairSpace n) : fstVec (-z) = -fstVec z := by
  ext i; rfl

@[simp, grind =]
theorem sndVec_neg {n : ℕ} (z : PairSpace n) : sndVec (-z) = -sndVec z := by
  ext i; rfl

@[simp, grind =]
theorem fstVec_smul {n : ℕ} (r : ℝ) (z : PairSpace n) :
    fstVec (r • z) = r • fstVec z := by
  ext i; rfl

@[simp, grind =]
theorem sndVec_smul {n : ℕ} (r : ℝ) (z : PairSpace n) :
    sndVec (r • z) = r • sndVec z := by
  ext i; rfl

/-- Inner product on `PairSpace n` splits orthogonally into `x` and `y` inner products. -/
theorem inner_pairVec {n : ℕ} (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪pairVec x₁ y₁, pairVec x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, pairVec_inl, pairVec_inr, RCLike.inner_apply,
    conj_trivial, mul_comm]

/-- Inner product of arbitrary vectors in `PairSpace n` in terms of `fstVec` and `sndVec`. -/
theorem inner_eq_inner_fstVec_add_sndVec {n : ℕ} (z₁ z₂ : PairSpace n) :
    ⟪z₁, z₂⟫_ℝ = ⟪fstVec z₁, fstVec z₂⟫_ℝ + ⟪sndVec z₁, sndVec z₂⟫_ℝ := by
  simpa only [pairVec_fstVec_sndVec] using
    inner_pairVec (fstVec z₁) (sndVec z₁) (fstVec z₂) (sndVec z₂)

/-- Squared Euclidean norm of `pairVec x y` equals `‖x‖ ^ 2 + ‖y‖ ^ 2`. -/
theorem norm_sq_pairVec {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖pairVec x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_pairVec]

/-- Norm bound `‖fstVec z‖ ≤ ‖z‖`. -/
theorem norm_fstVec_le {n : ℕ} (z : PairSpace n) : ‖fstVec z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_eq_inner_fstVec_add_sndVec]
  exact le_add_of_nonneg_right real_inner_self_nonneg

/-- Norm bound `‖sndVec z‖ ≤ ‖z‖`. -/
theorem norm_sndVec_le {n : ℕ} (z : PairSpace n) : ‖sndVec z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_eq_inner_fstVec_add_sndVec]
  exact le_add_of_nonneg_left real_inner_self_nonneg

@[simp]
theorem norm_pairVec_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖pairVec x 0‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_pairVec]
  simp

@[simp]
theorem norm_zero_pairVec {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ‖pairVec 0 y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_pairVec]
  simp

end PairSpaceBasic

section BasisVectors

/-- The `i`-th standard coordinate vector `eᵢ` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordVec {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (1 : ℝ)

/-- Definitional unfolding of `coordVec`. -/
theorem coordVec_def {n : ℕ} (i : Fin n) :
    coordVec i = EuclideanSpace.single i (1 : ℝ) := rfl

/-- The `i`-th first-block coordinate vector `(eᵢ, 0)` in `PairSpace n`. -/
noncomputable def pairInlVec {n : ℕ} (i : Fin n) : PairSpace n :=
  EuclideanSpace.single (Sum.inl i) (1 : ℝ)

/-- Definitional unfolding of `pairInlVec`. -/
theorem pairInlVec_def {n : ℕ} (i : Fin n) :
    pairInlVec i = EuclideanSpace.single (Sum.inl i) (1 : ℝ) := rfl

/-- The `i`-th second-block coordinate vector `(0, eᵢ)` in `PairSpace n`. -/
noncomputable def pairInrVec {n : ℕ} (i : Fin n) : PairSpace n :=
  EuclideanSpace.single (Sum.inr i) (1 : ℝ)

/-- Definitional unfolding of `pairInrVec`. -/
theorem pairInrVec_def {n : ℕ} (i : Fin n) :
    pairInrVec i = EuclideanSpace.single (Sum.inr i) (1 : ℝ) := rfl

/-- The all-ones vector `e = (1, …, 1)` in `EuclideanSpace ℝ (Fin n)`. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := rfl

@[simp, grind =]
theorem coordVec_apply {n : ℕ} (i j : Fin n) :
    coordVec i j = if j = i then (1 : ℝ) else 0 := by
  simp [coordVec]

@[simp, grind =]
theorem pairInlVec_inl {n : ℕ} (i j : Fin n) :
    pairInlVec i (Sum.inl j) = if j = i then (1 : ℝ) else 0 := by
  simp [pairInlVec]

@[simp, grind =]
theorem pairInlVec_inr {n : ℕ} (i j : Fin n) :
    pairInlVec i (Sum.inr j) = 0 := by
  simp [pairInlVec]

@[simp, grind =]
theorem pairInrVec_inl {n : ℕ} (i j : Fin n) :
    pairInrVec i (Sum.inl j) = 0 := by
  simp [pairInrVec]

@[simp, grind =]
theorem pairInrVec_inr {n : ℕ} (i j : Fin n) :
    pairInrVec i (Sum.inr j) = if j = i then (1 : ℝ) else 0 := by
  simp [pairInrVec]

@[simp, grind =]
theorem onesVec_apply {n : ℕ} (i : Fin n) : onesVec n i = 1 := rfl

@[simp, grind =]
theorem fstVec_pairInlVec {n : ℕ} (i : Fin n) :
    fstVec (pairInlVec i) = coordVec i := by
  ext j; simp

@[simp, grind =]
theorem sndVec_pairInlVec {n : ℕ} (i : Fin n) :
    sndVec (pairInlVec i) = 0 := by
  ext j; simp

@[simp, grind =]
theorem fstVec_pairInrVec {n : ℕ} (i : Fin n) :
    fstVec (pairInrVec i) = 0 := by
  ext j; simp

@[simp, grind =]
theorem sndVec_pairInrVec {n : ℕ} (i : Fin n) :
    sndVec (pairInrVec i) = coordVec i := by
  ext j; simp

/-- `(coordVec i, 0)` equals `pairInlVec i`. -/
theorem pairVec_coordVec_zero {n : ℕ} (i : Fin n) :
    pairVec (coordVec i) 0 = pairInlVec i := by
  ext k; rcases k with j | j <;> simp

/-- `(0, coordVec i)` equals `pairInrVec i`. -/
theorem pairVec_zero_coordVec {n : ℕ} (i : Fin n) :
    pairVec 0 (coordVec i) = pairInrVec i := by
  ext k; rcases k with j | j <;> simp

/-- Sum of `coordVec i` over `Fin n` is `onesVec n`. -/
theorem sum_coordVec_eq (n : ℕ) :
    ∑ i : Fin n, coordVec i = onesVec n := by
  ext j
  simp

/-- Sum of `pairInrVec i` over `Fin n` equals `(0, onesVec n)`. -/
theorem sum_pairInrVec_eq (n : ℕ) :
    ∑ i : Fin n, pairInrVec i = pairVec 0 (onesVec n) := by
  ext k
  rcases k with j | j <;> simp

@[simp]
theorem inner_coordVec_left {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪coordVec i, x⟫_ℝ = x i := by
  simp [coordVec, EuclideanSpace.inner_single_left]

@[simp]
theorem inner_coordVec_right {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, coordVec i⟫_ℝ = x i := by
  rw [real_inner_comm, inner_coordVec_left]

@[simp]
theorem inner_pairInlVec_left {n : ℕ} (i : Fin n) (z : PairSpace n) :
    ⟪pairInlVec i, z⟫_ℝ = fstVec z i := by
  simp [pairInlVec, EuclideanSpace.inner_single_left]

@[simp]
theorem inner_pairInlVec_right {n : ℕ} (i : Fin n) (z : PairSpace n) :
    ⟪z, pairInlVec i⟫_ℝ = fstVec z i := by
  rw [real_inner_comm, inner_pairInlVec_left]

@[simp]
theorem inner_pairInrVec_left {n : ℕ} (i : Fin n) (z : PairSpace n) :
    ⟪pairInrVec i, z⟫_ℝ = sndVec z i := by
  simp [pairInrVec, EuclideanSpace.inner_single_left]

@[simp]
theorem inner_pairInrVec_right {n : ℕ} (i : Fin n) (z : PairSpace n) :
    ⟪z, pairInrVec i⟫_ℝ = sndVec z i := by
  rw [real_inner_comm, inner_pairInrVec_left]

@[simp]
theorem inner_onesVec_left {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ⟪onesVec n, y⟫_ℝ = ∑ i : Fin n, y i := by
  simp [PiLp.inner_apply]

@[simp]
theorem inner_onesVec_right {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ⟪y, onesVec n⟫_ℝ = ∑ i : Fin n, y i := by
  rw [real_inner_comm, inner_onesVec_left]

end BasisVectors

/-! ### 2. Continuous Linear Projections and Block Linear Independence -/

section ProjectionsAndIndependence

/-- Continuous linear projection `PairSpace n →L[ℝ] EuclideanSpace ℝ (Fin n)` onto the first
block `x`. -/
noncomputable def fstVecL (n : ℕ) : PairSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    ({ toFun := fstVec
       map_add' := fun _ _ ↦ fstVec_add _ _
       map_smul' := fun _ _ ↦ fstVec_smul _ _ } :
      PairSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    1 (fun z ↦ by simpa [one_mul] using norm_fstVec_le z)

/-- Definitional unfolding of `fstVecL`. -/
theorem fstVecL_def (n : ℕ) :
    ⇑(fstVecL n) = fstVec := rfl

@[simp, grind =]
theorem fstVecL_apply {n : ℕ} (z : PairSpace n) : fstVecL n z = fstVec z := rfl

/-- Continuous linear projection `PairSpace n →L[ℝ] EuclideanSpace ℝ (Fin n)` onto the second
block `y`. -/
noncomputable def sndVecL (n : ℕ) : PairSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    ({ toFun := sndVec
       map_add' := fun _ _ ↦ sndVec_add _ _
       map_smul' := fun _ _ ↦ sndVec_smul _ _ } :
      PairSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    1 (fun z ↦ by simpa [one_mul] using norm_sndVec_le z)

/-- Definitional unfolding of `sndVecL`. -/
theorem sndVecL_def (n : ℕ) :
    ⇑(sndVecL n) = sndVec := rfl

@[simp, grind =]
theorem sndVecL_apply {n : ℕ} (z : PairSpace n) : sndVecL n z = sndVec z := rfl

/-- Continuous linear embedding `x ↦ pairVec x 0` into `PairSpace n`. -/
noncomputable def inlPairL (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] PairSpace n :=
  LinearMap.mkContinuous
    ({ toFun := fun x ↦ pairVec x 0
       map_add' := fun x₁ x₂ ↦ by simp
       map_smul' := fun r x ↦ by simp } :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] PairSpace n)
    1 (fun x ↦ by simp)

/-- Definitional unfolding of `inlPairL`. -/
theorem inlPairL_def (n : ℕ) :
    ⇑(inlPairL n) = fun x ↦ pairVec x 0 := rfl

@[simp, grind =]
theorem inlPairL_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    inlPairL n x = pairVec x 0 := rfl

/-- Continuous linear embedding `y ↦ pairVec 0 y` into `PairSpace n`. -/
noncomputable def inrPairL (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] PairSpace n :=
  LinearMap.mkContinuous
    ({ toFun := fun y ↦ pairVec 0 y
       map_add' := fun y₁ y₂ ↦ by simp
       map_smul' := fun r y ↦ by simp } :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] PairSpace n)
    1 (fun y ↦ by simp)

/-- Definitional unfolding of `inrPairL`. -/
theorem inrPairL_def (n : ℕ) :
    ⇑(inrPairL n) = fun y ↦ pairVec 0 y := rfl

@[simp, grind =]
theorem inrPairL_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    inrPairL n y = pairVec 0 y := rfl

@[simp]
theorem fstVecL_comp_inlPairL (n : ℕ) :
    (fstVecL n).comp (inlPairL n) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x i; simp

@[simp]
theorem fstVecL_comp_inrPairL (n : ℕ) :
    (fstVecL n).comp (inrPairL n) = 0 := by
  ext y i; simp

@[simp]
theorem sndVecL_comp_inlPairL (n : ℕ) :
    (sndVecL n).comp (inlPairL n) = 0 := by
  ext x i; simp

@[simp]
theorem sndVecL_comp_inrPairL (n : ℕ) :
    (sndVecL n).comp (inrPairL n) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext y i; simp

/-- The standard coordinate vectors `coordVec` are linearly independent in
`EuclideanSpace ℝ (Fin n)`. -/
theorem linearIndependent_coordVec (n : ℕ) :
    LinearIndependent ℝ (coordVec (n := n)) :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).linearIndependent

/-- Lifting a family along `x ↦ pairVec x 0` preserves linear independence. -/
theorem linearIndependent_pairVec_zero {n : ℕ} {α : Type*} (u : α → EuclideanSpace ℝ (Fin n)) :
    LinearIndependent ℝ (fun a ↦ pairVec (u a) 0) ↔ LinearIndependent ℝ u := by
  constructor
  · intro hu
    exact hu.of_comp (inlPairL n).toLinearMap
  · intro hu
    have hinj : LinearMap.ker (inlPairL n).toLinearMap = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x₁ x₂ hx
      simpa using hx
    exact hu.map' (inlPairL n).toLinearMap hinj

/-- Lifting a family along `y ↦ pairVec 0 y` preserves linear independence. -/
theorem linearIndependent_zero_pairVec {n : ℕ} {β : Type*} (w : β → EuclideanSpace ℝ (Fin n)) :
    LinearIndependent ℝ (fun b ↦ pairVec 0 (w b)) ↔ LinearIndependent ℝ w := by
  constructor
  · intro hw
    exact hw.of_comp (inrPairL n).toLinearMap
  · intro hw
    have hinj : LinearMap.ker (inrPairL n).toLinearMap = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro y₁ y₂ hy
      simpa using hy
    exact hw.map' (inrPairL n).toLinearMap hinj

/-- A block-diagonal family `Sum.elim (fun a ↦ pairVec (u a) 0) (fun b ↦ pairVec 0 (w b))`
in `PairSpace n` is linearly independent if and only if both blocks `u` and `w` are linearly
independent. -/
theorem linearIndependent_pairVec_inl_inr {n : ℕ} {α β : Type*}
    (u : α → EuclideanSpace ℝ (Fin n)) (w : β → EuclideanSpace ℝ (Fin n)) :
    LinearIndependent ℝ (Sum.elim (fun a ↦ pairVec (u a) 0) (fun b ↦ pairVec 0 (w b))) ↔
      LinearIndependent ℝ u ∧ LinearIndependent ℝ w := by
  classical
  constructor
  · intro huv
    exact ⟨(linearIndependent_pairVec_zero u).1 (huv.comp Sum.inl Sum.inl_injective),
      (linearIndependent_zero_pairVec w).1 (huv.comp Sum.inr Sum.inr_injective)⟩
  · rintro ⟨hu, hw⟩
    rw [linearIndependent_iff'] at hu hw ⊢
    intro s c hsum k hk
    let F : α ⊕ β → PairSpace n := Sum.elim (fun a ↦ pairVec (u a) 0) (fun b ↦ pairVec 0 (w b))
    have hfst : ∑ a ∈ s.preimage Sum.inl Sum.inl_injective.injOn, c (Sum.inl a) • u a = 0 := by
      have h0 := congr_arg (fstVecL n) hsum
      rw [map_sum, map_zero] at h0
      rw [← Finset.sum_filter_add_sum_filter_not s (fun x ↦ x ∈ Set.range Sum.inl)] at h0
      have hinr : ∑ x ∈ s.filter (fun x ↦ x ∉ Set.range Sum.inl),
          (fstVecL n) (c x • F x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rcases x with a | b
        · exfalso; exact (Finset.mem_filter.1 hx).2 ⟨a, rfl⟩
        · simp [F]
      rw [hinr, add_zero] at h0
      have hbij : ∑ a ∈ s.preimage Sum.inl Sum.inl_injective.injOn, c (Sum.inl a) • u a =
          ∑ x ∈ s.filter (fun x ↦ x ∈ Set.range Sum.inl), (fstVecL n) (c x • F x) := by
        refine Finset.sum_bij (fun a _ ↦ Sum.inl a) ?_ ?_ ?_ ?_
        · intro a ha
          exact Finset.mem_filter.2 ⟨Finset.mem_preimage.1 ha, ⟨a, rfl⟩⟩
        · intro a₁ _ a₂ _ h
          exact Sum.inl_injective h
        · intro x hx
          rcases Finset.mem_filter.1 hx with ⟨hxs, a, rfl⟩
          exact ⟨a, Finset.mem_preimage.2 hxs, rfl⟩
        · intro a _
          simp [F]
      rw [hbij]
      exact h0
    have hsnd : ∑ b ∈ s.preimage Sum.inr Sum.inr_injective.injOn, c (Sum.inr b) • w b = 0 := by
      have h0 := congr_arg (sndVecL n) hsum
      rw [map_sum, map_zero] at h0
      rw [← Finset.sum_filter_add_sum_filter_not s (fun x ↦ x ∈ Set.range Sum.inr)] at h0
      have hinl : ∑ x ∈ s.filter (fun x ↦ x ∉ Set.range Sum.inr),
          (sndVecL n) (c x • F x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rcases x with a | b
        · simp [F]
        · exfalso; exact (Finset.mem_filter.1 hx).2 ⟨b, rfl⟩
      rw [hinl, add_zero] at h0
      have hbij : ∑ b ∈ s.preimage Sum.inr Sum.inr_injective.injOn, c (Sum.inr b) • w b =
          ∑ x ∈ s.filter (fun x ↦ x ∈ Set.range Sum.inr), (sndVecL n) (c x • F x) := by
        refine Finset.sum_bij (fun b _ ↦ Sum.inr b) ?_ ?_ ?_ ?_
        · intro b hb
          exact Finset.mem_filter.2 ⟨Finset.mem_preimage.1 hb, ⟨b, rfl⟩⟩
        · intro b₁ _ b₂ _ h
          exact Sum.inr_injective h
        · intro x hx
          rcases Finset.mem_filter.1 hx with ⟨hxs, b, rfl⟩
          exact ⟨b, Finset.mem_preimage.2 hxs, rfl⟩
        · intro b _
          simp [F]
      rw [hbij]
      exact h0
    rcases k with a | b
    · exact hu _ _ hfst a (Finset.mem_preimage.2 hk)
    · exact hw _ _ hsnd b (Finset.mem_preimage.2 hk)

end ProjectionsAndIndependence

/-! ### 3. First- and Second-Order Calculus on `PairSpace n` -/

section FirstOrderCalculus

/-- Composition with `fstVec` preserves `ContDiffAt` regularity of any order `m`. -/
theorem contDiffAt_comp_fstVec {n : ℕ} {m : ℕ∞ω} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : PairSpace n} (hφ : ContDiffAt ℝ m φ (fstVec z)) :
    ContDiffAt ℝ m (fun w ↦ φ (fstVec w)) z := by
  have heq : (fun w ↦ φ (fstVec w)) = φ ∘ ⇑(fstVecL n) := rfl
  rw [heq]
  exact hφ.comp z (fstVecL n).contDiff.contDiffAt

/-- Composition with `fstVec` preserves global `ContDiff` regularity of any order `m`. -/
theorem contDiff_comp_fstVec {n : ℕ} {m : ℕ∞ω} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ m φ) :
    ContDiff ℝ m (fun w ↦ φ (fstVec w)) := by
  have heq : (fun w ↦ φ (fstVec w)) = φ ∘ ⇑(fstVecL n) := rfl
  rw [heq]
  exact hφ.comp (fstVecL n).contDiff

/-- `fun w ↦ φ (fstVec w)` is differentiable at `z` iff `φ` is differentiable at `fstVec z`. -/
theorem differentiableAt_comp_fstVec_iff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : PairSpace n} :
    DifferentiableAt ℝ (fun w ↦ φ (fstVec w)) z ↔ DifferentiableAt ℝ φ (fstVec z) := by
  constructor
  · intro h
    let j : EuclideanSpace ℝ (Fin n) → PairSpace n := fun u ↦ inlPairL n u + pairVec 0 (sndVec z)
    have hj_diff : DifferentiableAt ℝ j (fstVec z) :=
      (inlPairL n).differentiableAt.fun_add (differentiableAt_const (pairVec 0 (sndVec z)))
    have hj_eq : j (fstVec z) = z := by
      simp [j]
    have hcomp : DifferentiableAt ℝ (fun u ↦ (fun w ↦ φ (fstVec w)) (j u)) (fstVec z) :=
      (hj_eq ▸ h).comp (fstVec z) hj_diff
    simpa [j] using hcomp
  · intro h
    have heq : (fun w ↦ φ (fstVec w)) = φ ∘ ⇑(fstVecL n) := rfl
    rw [heq]
    exact h.comp z (fstVecL n).differentiableAt

/-- First Fréchet derivative of `φ ∘ fstVec` at `z`. -/
theorem fderiv_comp_fstVec {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (z : PairSpace n) :
    fderiv ℝ (φ ∘ fstVec) z = (fderiv ℝ φ (fstVec z)).comp (fstVecL n) := by
  by_cases hφ : DifferentiableAt ℝ φ (fstVec z)
  · have heq : φ ∘ fstVec = φ ∘ ⇑(fstVecL n) := rfl
    rw [heq]
    exact (hφ.hasFDerivAt.comp z (fstVecL n).hasFDerivAt).fderiv
  · have hcomp : ¬ DifferentiableAt ℝ (φ ∘ fstVec) z :=
      fun hc ↦ hφ ((differentiableAt_comp_fstVec_iff).1 hc)
    rw [fderiv_zero_of_not_differentiableAt hcomp, fderiv_zero_of_not_differentiableAt hφ,
      ContinuousLinearMap.zero_comp]

/-- Gradient of `φ ∘ fstVec` at `z` equals `pairVec (∇ φ (fstVec z)) 0`. -/
theorem gradient_comp_fstVec {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (z : PairSpace n) :
    ∇ (φ ∘ fstVec) z = pairVec (∇ φ (fstVec z)) 0 := by
  apply (InnerProductSpace.toDual ℝ (PairSpace n)).injective
  rw [toDual_gradient, fderiv_comp_fstVec]
  ext w
  simp only [ContinuousLinearMap.comp_apply, fstVecL_apply, InnerProductSpace.toDual_apply_apply]
  rw [← toDual_gradient]
  rw [← pairVec_fstVec_sndVec w, inner_pairVec, inner_zero_left, add_zero,
    InnerProductSpace.toDual_apply_apply, fstVec_pairVec]

/-- Smoothness of `z ↦ fstVec z i`. -/
theorem contDiff_fstVec_apply (n : ℕ) (m : ℕ∞ω) (i : Fin n) :
    ContDiff ℝ m (fun z : PairSpace n ↦ fstVec z i) := by
  have heq : (fun z : PairSpace n ↦ fstVec z i) =
      ⇑(InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i)) := by
    ext w; simp
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i)).contDiff

/-- Smoothness of `z ↦ sndVec z i`. -/
theorem contDiff_sndVec_apply (n : ℕ) (m : ℕ∞ω) (i : Fin n) :
    ContDiff ℝ m (fun z : PairSpace n ↦ sndVec z i) := by
  have heq : (fun z : PairSpace n ↦ sndVec z i) =
      ⇑(InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) := by
    ext w; simp
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)).contDiff

/-- Smoothness of `z ↦ ⟪c, sndVec z⟫_ℝ`. -/
theorem contDiff_inner_const_sndVec {n : ℕ} (m : ℕ∞ω) (c : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ m (fun z : PairSpace n ↦ ⟪c, sndVec z⟫_ℝ) := by
  have heq : (fun z : PairSpace n ↦ ⟪c, sndVec z⟫_ℝ) =
      ⇑(InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 c)) := by
    ext z
    simp only [InnerProductSpace.toDual_apply_apply]
    rw [inner_eq_inner_fstVec_add_sndVec]
    simp
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 c)).contDiff

/-- Smoothness of `z ↦ ∑ i : Fin n, sndVec z i`. -/
theorem contDiff_sum_sndVec (n : ℕ) (m : ℕ∞ω) :
    ContDiff ℝ m (fun z : PairSpace n ↦ ∑ i : Fin n, sndVec z i) := by
  simpa only [← inner_onesVec_left] using contDiff_inner_const_sndVec m (onesVec n)

/-- Smoothness of `z ↦ fstVec z i * sndVec z i`. -/
theorem contDiff_coord_mul (n : ℕ) (m : ℕ∞ω) (i : Fin n) :
    ContDiff ℝ m (fun z : PairSpace n ↦ fstVec z i * sndVec z i) :=
  (contDiff_fstVec_apply n m i).mul (contDiff_sndVec_apply n m i)

/-- Fréchet derivative of `z ↦ fstVec z i`. -/
theorem fderiv_fst_apply {n : ℕ} (i : Fin n) (z : PairSpace n) :
    fderiv ℝ (fun z : PairSpace n ↦ fstVec z i) z =
      InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i) := by
  have heq : (fun z : PairSpace n ↦ fstVec z i) =
      ⇑(InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i)) := by
    ext w; simp
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i)).hasFDerivAt.fderiv

/-- Gradient of `z ↦ fstVec z i` equals `pairInlVec i`. -/
theorem gradient_fst_apply {n : ℕ} (i : Fin n) (z : PairSpace n) :
    ∇ (fun z : PairSpace n ↦ fstVec z i) z = pairInlVec i := by
  apply (InnerProductSpace.toDual ℝ (PairSpace n)).injective
  rw [toDual_gradient, fderiv_fst_apply]

/-- Fréchet derivative of `z ↦ sndVec z i`. -/
theorem fderiv_snd_apply {n : ℕ} (i : Fin n) (z : PairSpace n) :
    fderiv ℝ (fun z : PairSpace n ↦ sndVec z i) z =
      InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i) := by
  have heq : (fun z : PairSpace n ↦ sndVec z i) =
      ⇑(InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) := by
    ext w; simp
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)).hasFDerivAt.fderiv

/-- Gradient of `z ↦ sndVec z i` equals `pairInrVec i`. -/
theorem gradient_snd_apply {n : ℕ} (i : Fin n) (z : PairSpace n) :
    ∇ (fun z : PairSpace n ↦ sndVec z i) z = pairInrVec i := by
  apply (InnerProductSpace.toDual ℝ (PairSpace n)).injective
  rw [toDual_gradient, fderiv_snd_apply]

/-- Fréchet derivative of `z ↦ ⟪c, sndVec z⟫_ℝ`. -/
theorem fderiv_inner_const_sndVec {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (z : PairSpace n) :
    fderiv ℝ (fun z : PairSpace n ↦ ⟪c, sndVec z⟫_ℝ) z =
      InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 c) := by
  have heq : (fun z : PairSpace n ↦ ⟪c, sndVec z⟫_ℝ) =
      ⇑(InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 c)) := by
    ext w
    simp only [InnerProductSpace.toDual_apply_apply]
    rw [inner_eq_inner_fstVec_add_sndVec]
    simp
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 c)).hasFDerivAt.fderiv

/-- Gradient of `z ↦ ⟪c, sndVec z⟫_ℝ` equals `pairVec 0 c`. -/
theorem gradient_inner_const_sndVec {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (z : PairSpace n) :
    ∇ (fun z : PairSpace n ↦ ⟪c, sndVec z⟫_ℝ) z = pairVec 0 c := by
  apply (InnerProductSpace.toDual ℝ (PairSpace n)).injective
  rw [toDual_gradient, fderiv_inner_const_sndVec]

/-- Fréchet derivative of `z ↦ ∑ i : Fin n, sndVec z i`. -/
theorem fderiv_sum_sndVec {n : ℕ} (z : PairSpace n) :
    fderiv ℝ (fun z : PairSpace n ↦ ∑ i : Fin n, sndVec z i) z =
      InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n)) := by
  simpa only [← inner_onesVec_left] using fderiv_inner_const_sndVec (onesVec n) z

/-- Gradient of `z ↦ ∑ i : Fin n, sndVec z i` equals `pairVec 0 (onesVec n)`. -/
theorem gradient_sum_sndVec {n : ℕ} (z : PairSpace n) :
    ∇ (fun z : PairSpace n ↦ ∑ i : Fin n, sndVec z i) z = pairVec 0 (onesVec n) := by
  apply (InnerProductSpace.toDual ℝ (PairSpace n)).injective
  rw [toDual_gradient, fderiv_sum_sndVec]

/-- Gradient of `z ↦ (∑ i : Fin n, sndVec z i) - a` equals `pairVec 0 (onesVec n)`. -/
theorem gradient_sum_sndVec_sub {n : ℕ} (a : ℝ) (z : PairSpace n) :
    ∇ (fun z : PairSpace n ↦ (∑ i : Fin n, sndVec z i) - a) z = pairVec 0 (onesVec n) := by
  have hd : HasFDerivAt (fun z : PairSpace n ↦ (∑ i : Fin n, sndVec z i) - a)
      (InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n))) z := by
    have hsum : HasFDerivAt (fun z : PairSpace n ↦ ∑ i : Fin n, sndVec z i)
        (InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n))) z := by
      simpa only [fderiv_sum_sndVec] using
        ((contDiff_sum_sndVec n 1).differentiable one_ne_zero z).hasFDerivAt
    exact hsum.sub_const a
  apply (InnerProductSpace.toDual ℝ (PairSpace n)).injective
  rw [toDual_gradient, hd.fderiv]

/-- Fréchet derivative of `z ↦ fstVec z i * sndVec z i`. -/
theorem fderiv_coord_mul {n : ℕ} (i : Fin n) (z : PairSpace n) :
    fderiv ℝ (fun z : PairSpace n ↦ fstVec z i * sndVec z i) z =
      InnerProductSpace.toDual ℝ (PairSpace n)
        ((sndVec z i) • pairInlVec i + (fstVec z i) • pairInrVec i) := by
  have hfst : HasFDerivAt (fun w : PairSpace n ↦ fstVec w i)
      (InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i)) z := by
    simpa only [fderiv_fst_apply] using
      ((contDiff_fstVec_apply n 1 i).differentiable one_ne_zero z).hasFDerivAt
  have hsnd : HasFDerivAt (fun w : PairSpace n ↦ sndVec w i)
      (InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) z := by
    simpa only [fderiv_snd_apply] using
      ((contDiff_sndVec_apply n 1 i).differentiable one_ne_zero z).hasFDerivAt
  have hmul : HasFDerivAt (fun w : PairSpace n ↦ fstVec w i * sndVec w i)
      ((fstVec z i) • InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i) +
        (sndVec z i) • InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i)) z :=
    hfst.mul hsnd
  rw [hmul.fderiv]
  simp only [map_add, map_smul, add_comm]

/-- Gradient of `z ↦ fstVec z i * sndVec z i` equals
`sndVec z i • pairInlVec i + fstVec z i • pairInrVec i`. -/
theorem gradient_coord_mul {n : ℕ} (i : Fin n) (z : PairSpace n) :
    ∇ (fun z : PairSpace n ↦ fstVec z i * sndVec z i) z =
      (sndVec z i) • pairInlVec i + (fstVec z i) • pairInrVec i := by
  apply (InnerProductSpace.toDual ℝ (PairSpace n)).injective
  rw [toDual_gradient, fderiv_coord_mul]

end FirstOrderCalculus

section SecondOrderCalculus

private lemma hasFDerivAt_fderiv_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
  ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

/-- Operator identity for the second Fréchet derivative of `φ ∘ fstVec` at `pairVec x y`. -/
theorem fderiv_fderiv_comp_fstVec_eq {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) :
    fderiv ℝ (fderiv ℝ (fun z ↦ φ (fstVec z))) (pairVec x y) =
      (fderiv ℝ (fderiv ℝ φ) x).bilinearComp (fstVecL n) (fstVecL n) := by
  have hev : (fun w ↦ fderiv ℝ (fun z ↦ φ (fstVec z)) w) =ᶠ[𝓝 (pairVec x y)]
      fun w ↦ (fderiv ℝ φ (fstVec w)).comp (fstVecL n) := by
    have hdiff_ev : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ φ u :=
      (hφ.eventually (by norm_num)).mono fun _ hu ↦ hu.differentiableAt (by norm_num)
    have hcont : ContinuousAt (fstVecL n) (pairVec x y) := (fstVecL n).continuous.continuousAt
    have hcomp_ev : ∀ᶠ w in 𝓝 (pairVec x y), DifferentiableAt ℝ φ (fstVecL n w) :=
      hcont.tendsto.eventually (by simpa only [fstVecL_apply, fstVec_pairVec] using hdiff_ev)
    filter_upwards [hcomp_ev] with w hw
    have heq : (fun z ↦ φ (fstVec z)) = φ ∘ ⇑(fstVecL n) := rfl
    rw [heq]
    exact (hw.hasFDerivAt.comp w (fstVecL n).hasFDerivAt).fderiv
  rw [hev.fderiv_eq]
  let post : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] (PairSpace n →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (PairSpace n) (EuclideanSpace ℝ (Fin n)) ℝ).flip (fstVecL n)
  have h1 : HasFDerivAt (fun w : PairSpace n ↦ fderiv ℝ φ (fstVecL n w))
      ((fderiv ℝ (fderiv ℝ φ) x).comp (fstVecL n)) (pairVec x y) := by
    have hfd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) (fstVecL n (pairVec x y)) := by
      simpa only [fstVecL_apply, fstVec_pairVec] using hasFDerivAt_fderiv_of_contDiffAt hφ
    exact hfd.comp (pairVec x y) (fstVecL n).hasFDerivAt
  have h2 : HasFDerivAt (fun w : PairSpace n ↦ (fderiv ℝ φ (fstVecL n w)).comp (fstVecL n))
      (post.comp ((fderiv ℝ (fderiv ℝ φ) x).comp (fstVecL n))) (pairVec x y) :=
    post.hasFDerivAt.comp (pairVec x y) h1
  have h2' : HasFDerivAt (fun w : PairSpace n ↦ (fderiv ℝ φ (fstVec w)).comp (fstVecL n))
      (post.comp ((fderiv ℝ (fderiv ℝ φ) x).comp (fstVecL n))) (pairVec x y) := h2
  rw [h2'.fderiv]
  ext u v
  simp [post]

/-- Second Fréchet derivative of `φ ∘ fstVec` at `(x, y)` evaluated on `(ξ₁, η₁)` and `(ξ₂, η₂)`
equals `fderiv ℝ (fderiv ℝ φ) x ξ₁ ξ₂`. -/
theorem fderiv_fderiv_comp_fstVec {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y ξ₁ η₁ ξ₂ η₂ : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) :
    fderiv ℝ (fderiv ℝ (fun z ↦ φ (fstVec z))) (pairVec x y)
        (pairVec ξ₁ η₁) (pairVec ξ₂ η₂) =
      fderiv ℝ (fderiv ℝ φ) x ξ₁ ξ₂ := by
  rw [fderiv_fderiv_comp_fstVec_eq (y := y) hφ]
  simp

/-- Second Fréchet derivative is additive for `ContDiffAt ℝ 2` functions. -/
theorem fderiv_fderiv_add_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : E → ℝ} {x : E} (hg₁ : ContDiffAt ℝ 2 g₁ x) (hg₂ : ContDiffAt ℝ 2 g₂ x) :
    fderiv ℝ (fderiv ℝ (fun z ↦ g₁ z + g₂ z)) x =
      fderiv ℝ (fderiv ℝ g₁) x + fderiv ℝ (fderiv ℝ g₂) x := by
  have hev : (fun w ↦ fderiv ℝ (fun z ↦ g₁ z + g₂ z) w) =ᶠ[𝓝 x]
      fun w ↦ fderiv ℝ g₁ w + fderiv ℝ g₂ w := by
    filter_upwards [(hg₁.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      (hg₂.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)] with
      w hw₁ hw₂
    exact (hw₁.hasFDerivAt.fun_add hw₂.hasFDerivAt).fderiv
  rw [hev.fderiv_eq]
  exact ((hasFDerivAt_fderiv_of_contDiffAt hg₁).fun_add
    (hasFDerivAt_fderiv_of_contDiffAt hg₂)).fderiv

/-- Second Fréchet derivative respects subtraction for `ContDiffAt ℝ 2` functions. -/
theorem fderiv_fderiv_sub_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : E → ℝ} {x : E} (hg₁ : ContDiffAt ℝ 2 g₁ x) (hg₂ : ContDiffAt ℝ 2 g₂ x) :
    fderiv ℝ (fderiv ℝ (fun z ↦ g₁ z - g₂ z)) x =
      fderiv ℝ (fderiv ℝ g₁) x - fderiv ℝ (fderiv ℝ g₂) x := by
  have hev : (fun w ↦ fderiv ℝ (fun z ↦ g₁ z - g₂ z) w) =ᶠ[𝓝 x]
      fun w ↦ fderiv ℝ g₁ w - fderiv ℝ g₂ w := by
    filter_upwards [(hg₁.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      (hg₂.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)] with
      w hw₁ hw₂
    exact (hw₁.hasFDerivAt.fun_sub hw₂.hasFDerivAt).fderiv
  rw [hev.fderiv_eq]
  exact ((hasFDerivAt_fderiv_of_contDiffAt hg₁).fun_sub
    (hasFDerivAt_fderiv_of_contDiffAt hg₂)).fderiv

/-- Second Fréchet derivative commutes with constant scalar multiplication for `ContDiffAt ℝ 2`
functions. -/
theorem fderiv_fderiv_smul_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (fun z ↦ a * g z)) x = a • fderiv ℝ (fderiv ℝ g) x := by
  have hev : (fun w ↦ fderiv ℝ (fun z ↦ a * g z) w) =ᶠ[𝓝 x]
      fun w ↦ a • fderiv ℝ g w := by
    filter_upwards [(hg.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
      with w hw
    exact (hw.hasFDerivAt.const_mul a).fderiv
  rw [hev.fderiv_eq]
  exact ((hasFDerivAt_fderiv_of_contDiffAt hg).const_smul a).fderiv

/-- Second Fréchet derivative commutes with finite sums of `ContDiffAt ℝ 2` functions. -/
theorem fderiv_fderiv_sum_of_contDiffAt {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {g : ι → E → ℝ} {x : E} (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) x) :
    fderiv ℝ (fderiv ℝ (fun z ↦ ∑ i ∈ s, g i z)) x = ∑ i ∈ s, fderiv ℝ (fderiv ℝ (g i)) x := by
  have hev : (fun w ↦ fderiv ℝ (fun z ↦ ∑ i ∈ s, g i z) w) =ᶠ[𝓝 x]
      fun w ↦ ∑ i ∈ s, fderiv ℝ (g i) w := by
    have hall : ∀ᶠ w in 𝓝 x, ∀ i ∈ s, DifferentiableAt ℝ (g i) w :=
      (Finset.eventually_all s).2 fun i hi ↦
        ((hg i hi).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
    filter_upwards [hall] with w hw
    exact (HasFDerivAt.fun_sum fun i hi ↦ (hw i hi).hasFDerivAt).fderiv
  rw [hev.fderiv_eq]
  exact (HasFDerivAt.fun_sum fun i hi ↦ hasFDerivAt_fderiv_of_contDiffAt (hg i hi)).fderiv

/-- A function with constant global Fréchet derivative `ℓ` has vanishing second Fréchet
derivative everywhere. -/
theorem fderiv_fderiv_of_hasFDerivAt_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → ℝ} {ℓ : StrongDual ℝ E} (hA : ∀ w, HasFDerivAt A ℓ w) (x : E) :
    fderiv ℝ (fderiv ℝ A) x = 0 := by
  have heq : fderiv ℝ A = fun _ ↦ ℓ := funext fun w ↦ (hA w).fderiv
  rw [heq, fderiv_const_apply]

/-- Adding a function with constant global Fréchet derivative `ℓ` leaves the second Fréchet
derivative unchanged. -/
theorem fderiv_fderiv_add_of_hasFDerivAt_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g A : E → ℝ} {ℓ : StrongDual ℝ E} {x : E}
    (hg : ∀ᶠ w in 𝓝 x, DifferentiableAt ℝ g w) (hA : ∀ w, HasFDerivAt A ℓ w) :
    fderiv ℝ (fderiv ℝ (fun z ↦ g z + A z)) x = fderiv ℝ (fderiv ℝ g) x := by
  have hev : (fun w ↦ fderiv ℝ (fun z ↦ g z + A z) w) =ᶠ[𝓝 x]
      fun w ↦ fderiv ℝ g w + ℓ := by
    filter_upwards [hg] with w hw
    exact (hw.hasFDerivAt.fun_add (hA w)).fderiv
  have hadd : fderiv ℝ (fun w ↦ fderiv ℝ g w + ℓ) x = fderiv ℝ (fderiv ℝ g) x := by
    by_cases hd : DifferentiableAt ℝ (fderiv ℝ g) x
    · exact (hd.hasFDerivAt.add_const ℓ).fderiv
    · have hnd : ¬ DifferentiableAt ℝ (fun w ↦ fderiv ℝ g w + ℓ) x := by
        intro h
        have hsub : DifferentiableAt ℝ (fun w ↦ (fderiv ℝ g w + ℓ) - ℓ) x :=
          h.sub_const ℓ
        exact hd (by simpa using hsub)
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
  rw [hev.fderiv_eq, hadd]

/-- Subtracting a function with constant global Fréchet derivative `ℓ` leaves the second Fréchet
derivative unchanged. -/
theorem fderiv_fderiv_sub_of_hasFDerivAt_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g A : E → ℝ} {ℓ : StrongDual ℝ E} {x : E}
    (hg : ∀ᶠ w in 𝓝 x, DifferentiableAt ℝ g w) (hA : ∀ w, HasFDerivAt A ℓ w) :
    fderiv ℝ (fderiv ℝ (fun z ↦ g z - A z)) x = fderiv ℝ (fderiv ℝ g) x := by
  have hneg : ∀ w, HasFDerivAt (fun z ↦ -A z) (-ℓ) w := fun w ↦ (hA w).neg
  simpa only [sub_eq_add_neg] using fderiv_fderiv_add_of_hasFDerivAt_const hg hneg

/-- Adding an explicit continuous affine function `z ↦ ℓ z + b` leaves the second Fréchet
derivative unchanged. -/
theorem fderiv_fderiv_add_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (ℓ : StrongDual ℝ E) (b : ℝ) {x : E}
    (hg : ∀ᶠ w in 𝓝 x, DifferentiableAt ℝ g w) :
    fderiv ℝ (fderiv ℝ (fun z ↦ g z + (ℓ z + b))) x = fderiv ℝ (fderiv ℝ g) x :=
  fderiv_fderiv_add_of_hasFDerivAt_const hg fun _ ↦ ℓ.hasFDerivAt.add_const b

/-- Subtracting an explicit continuous affine function `z ↦ ℓ z + b` leaves the second Fréchet
derivative unchanged. -/
theorem fderiv_fderiv_sub_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (ℓ : StrongDual ℝ E) (b : ℝ) {x : E}
    (hg : ∀ᶠ w in 𝓝 x, DifferentiableAt ℝ g w) :
    fderiv ℝ (fderiv ℝ (fun z ↦ g z - (ℓ z + b))) x = fderiv ℝ (fderiv ℝ g) x :=
  fderiv_fderiv_sub_of_hasFDerivAt_const hg fun _ ↦ ℓ.hasFDerivAt.add_const b

/-- Global constant Fréchet derivative of `z ↦ ⟪c, sndVec z⟫_ℝ`. -/
theorem hasFDerivAt_const_inner_sndVec {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (z : PairSpace n) :
    HasFDerivAt (fun w : PairSpace n ↦ ⟪c, sndVec w⟫_ℝ)
      (InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 c)) z := by
  simpa only [fderiv_inner_const_sndVec] using
    ((contDiff_inner_const_sndVec 1 c).differentiable one_ne_zero z).hasFDerivAt

/-- Global constant Fréchet derivative of `z ↦ μ₃ * ((∑ i, sndVec z i) - a)`. -/
theorem hasFDerivAt_const_mul_sum_sndVec_sub {n : ℕ} (μ₃ a : ℝ) (z : PairSpace n) :
    HasFDerivAt (fun w : PairSpace n ↦ μ₃ * ((∑ i : Fin n, sndVec w i) - a))
      (μ₃ • InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n))) z := by
  have hsum : HasFDerivAt (fun w : PairSpace n ↦ ∑ i : Fin n, sndVec w i)
      (InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n))) z := by
    simpa only [← inner_onesVec_left] using hasFDerivAt_const_inner_sndVec (onesVec n) z
  exact (hsum.sub_const a).const_mul μ₃

/-- Global constant Fréchet derivative of `z ↦ μ₂ * (sndVec z i - b)`. -/
theorem hasFDerivAt_const_mul_sndVec_sub {n : ℕ} (μ₂ b : ℝ) (i : Fin n) (z : PairSpace n) :
    HasFDerivAt (fun w : PairSpace n ↦ μ₂ * (sndVec w i - b))
      (μ₂ • InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) z := by
  have hs : HasFDerivAt (fun w : PairSpace n ↦ sndVec w i)
      (InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) z := by
    simpa only [fderiv_snd_apply] using
      ((contDiff_sndVec_apply n 1 i).differentiable one_ne_zero z).hasFDerivAt
  exact (hs.sub_const b).const_mul μ₂

/-- Global constant Fréchet derivative of `z ↦ σ₁ * fstVec z i`. -/
theorem hasFDerivAt_const_mul_fstVec_apply {n : ℕ} (σ₁ : ℝ) (i : Fin n) (z : PairSpace n) :
    HasFDerivAt (fun w : PairSpace n ↦ σ₁ * fstVec w i)
      (σ₁ • InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i)) z := by
  have hf : HasFDerivAt (fun w : PairSpace n ↦ fstVec w i)
      (InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i)) z := by
    simpa only [fderiv_fst_apply] using
      ((contDiff_fstVec_apply n 1 i).differentiable one_ne_zero z).hasFDerivAt
  exact hf.const_mul σ₁

/-- Global constant Fréchet derivative of `z ↦ σ₂ * sndVec z i`. -/
theorem hasFDerivAt_const_mul_sndVec_apply {n : ℕ} (σ₂ : ℝ) (i : Fin n) (z : PairSpace n) :
    HasFDerivAt (fun w : PairSpace n ↦ σ₂ * sndVec w i)
      (σ₂ • InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) z := by
  have hs : HasFDerivAt (fun w : PairSpace n ↦ sndVec w i)
      (InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) z := by
    simpa only [fderiv_snd_apply] using
      ((contDiff_sndVec_apply n 1 i).differentiable one_ne_zero z).hasFDerivAt
  exact hs.const_mul σ₂

/-- Second Fréchet derivative of `z ↦ φ (fstVec z) + A z` when `φ` is `C²` at `x` and `A` has
constant global Fréchet derivative `ℓ`. -/
theorem fderiv_fderiv_comp_fstVec_add_affine {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : PairSpace n → ℝ} {ℓ : StrongDual ℝ (PairSpace n)}
    {x y ξ₁ η₁ ξ₂ η₂ : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x)
    (hA : ∀ z, HasFDerivAt A ℓ z) :
    fderiv ℝ (fderiv ℝ (fun z ↦ φ (fstVec z) + A z)) (pairVec x y)
        (pairVec ξ₁ η₁) (pairVec ξ₂ η₂) =
      fderiv ℝ (fderiv ℝ φ) x ξ₁ ξ₂ := by
  have hcomp : ContDiffAt ℝ 2 (fun z ↦ φ (fstVec z)) (pairVec x y) :=
    contDiffAt_comp_fstVec (by simpa only [fstVec_pairVec] using hφ)
  have hdiff_ev : ∀ᶠ w in 𝓝 (pairVec x y), DifferentiableAt ℝ (fun z ↦ φ (fstVec z)) w :=
    (hcomp.eventually (by norm_num)).mono fun _ hw ↦ hw.differentiableAt (by norm_num)
  rw [fderiv_fderiv_add_of_hasFDerivAt_const hdiff_ev hA]
  exact fderiv_fderiv_comp_fstVec hφ

end SecondOrderCalculus

/-! ### 4. Second-Derivative Bilinear Forms, Inertia, Eigenvalues, and Congruence -/

section BilinearFormAndIndex

/-- The bilinear form `LinearMap.BilinForm ℝ E` induced by `fderiv ℝ (fderiv ℝ L) x`. -/
noncomputable def sndDerivBilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (x : E) : LinearMap.BilinForm ℝ E :=
  ContinuousLinearMap.toBilinForm (fderiv ℝ (fderiv ℝ L) x)

/-- Definitional unfolding of `sndDerivBilin`. -/
theorem sndDerivBilin_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (x : E) :
    sndDerivBilin L x = ContinuousLinearMap.toBilinForm (fderiv ℝ (fderiv ℝ L) x) := rfl

@[simp, grind =]
theorem sndDerivBilin_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (x u v : E) :
    sndDerivBilin L x u v = fderiv ℝ (fderiv ℝ L) x u v := rfl

/-- When `L` is `C²` at `x`, `sndDerivBilin L x` is symmetric by Schwarz's theorem. -/
theorem isSymm_sndDerivBilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {x : E} (hL : ContDiffAt ℝ 2 L x) :
    (sndDerivBilin L x).IsSymm :=
  ⟨fun u v ↦ hL.isSymmSndFDerivAt (by norm_num) u v⟩

/-- Vanishing of the negative index of inertia of a symmetric bilinear form restricted to a
subspace `T` is equivalent to positive semidefiniteness on `T`. -/
theorem sigNeg_restrict_eq_zero_iff_forall_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {B : LinearMap.BilinForm ℝ E} (hBs : B.IsSymm)
    (T : Submodule ℝ E) :
    _root_.sigNeg (B.restrict T).toQuadraticMap = 0 ↔ ∀ d ∈ T, 0 ≤ B d d := by
  rw [← LinearMap.BilinForm.isPosSemidef_iff_sigNeg_eq_zero (B.restrict T) (hBs.restrict T),
    LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg (B.restrict T) (hBs.restrict T)]
  exact ⟨fun h d hd ↦ h ⟨d, hd⟩, fun h d ↦ h d.1 d.2⟩

/-- The Gram matrix `(B.restrict T).toMatrix b.toBasis` of a symmetric bilinear form in any
orthonormal basis `b` of `T` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_toMatrix_restrict {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype I] [DecidableEq I] {B : LinearMap.BilinForm ℝ E}
    (hBs : B.IsSymm) (T : Submodule ℝ E) (b : OrthonormalBasis I ℝ T) :
    ((B.restrict T).toMatrix b.toBasis).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr
    ((LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b.toBasis).2 (hBs.restrict T))

/-- The negative index of inertia of a real Hermitian matrix equals the number of its strictly
negative eigenvalues. -/
theorem sigNeg_toQuadraticForm'_eq_card_neg_eigenvalues {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.IsHermitian) :
    _root_.sigNeg M.toQuadraticForm' = (Finset.univ.filter fun i ↦ hM.eigenvalues i < 0).card := by
  let U : Matrix I I ℝ := (hM.eigenvectorUnitary : Matrix I I ℝ)
  have hU_mem : U ∈ Matrix.unitaryGroup I ℝ := hM.eigenvectorUnitary.2
  have hU_mul : U * Uᵀ = 1 := by
    have hmul := (Matrix.mem_unitaryGroup_iff.1 hU_mem)
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hmul
  have hU : IsUnit U.det := Matrix.isUnit_det_of_mul_eq_one hU_mul
  have hM_eq : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    have hs := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hs
  have heq : M.toQuadraticForm'.Equivalent (Matrix.diagonal hM.eigenvalues).toQuadraticForm' := by
    conv_lhs => rw [hM_eq]
    exact ⟨Matrix.isometryEquivCongr hU (Matrix.diagonal hM.eigenvalues)⟩
  rw [heq.sigNeg_eq, Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigNeg_weightedSumSquares,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]

/-- The negative index of inertia of `B.restrict T` equals the number of strictly negative
eigenvalues of its Gram matrix in any orthonormal basis `b` of `T`. -/
theorem sigNeg_restrict_eq_card_neg_eigenvalues {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype I] [DecidableEq I] {B : LinearMap.BilinForm ℝ E}
    (hBs : B.IsSymm) (T : Submodule ℝ E) (b : OrthonormalBasis I ℝ T) :
    _root_.sigNeg (B.restrict T).toQuadraticMap =
      (Finset.univ.filter fun i ↦
        (isHermitian_toMatrix_restrict hBs T b).eigenvalues i < 0).card := by
  rw [← LinearMap.BilinForm.sigNeg_toMatrix b.toBasis (B.restrict T)]
  exact sigNeg_toQuadraticForm'_eq_card_neg_eigenvalues (isHermitian_toMatrix_restrict hBs T b)

/-- Equivalence of restricted bilinear forms across a linear isomorphism `e : T₁ ≃ₗ[ℝ] T₂`
preserves both nondegeneracy and the negative index of inertia. -/
theorem nondegenerate_and_sigNeg_congr {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (T₁ : Submodule ℝ E₁) (T₂ : Submodule ℝ E₂)
    (B₁ : LinearMap.BilinForm ℝ E₁) (B₂ : LinearMap.BilinForm ℝ E₂) (e : T₁ ≃ₗ[ℝ] T₂)
    (he : ∀ u v : T₁, B₂ (e u) (e v) = B₁ u v) :
    ((B₁.restrict T₁).Nondegenerate ↔ (B₂.restrict T₂).Nondegenerate) ∧
      _root_.sigNeg (B₁.restrict T₁).toQuadraticMap =
        _root_.sigNeg (B₂.restrict T₂).toQuadraticMap := by
  have hcongr : B₂.restrict T₂ = LinearMap.BilinForm.congr e (B₁.restrict T₁) := by
    ext u v
    rw [LinearMap.BilinForm.congr_apply]
    change B₂ u.1 v.1 = B₁ (e.symm u).1 (e.symm v).1
    have huv := he (e.symm u) (e.symm v)
    simpa only [LinearEquiv.apply_symm_apply] using huv
  have hnondeg : (B₁.restrict T₁).Nondegenerate ↔ (B₂.restrict T₂).Nondegenerate := by
    rw [hcongr, LinearMap.BilinForm.nondegenerate_congr_iff]
  have hiso : (B₁.restrict T₁).toQuadraticMap.Equivalent (B₂.restrict T₂).toQuadraticMap :=
    ⟨{ toLinearEquiv := e
       map_app' := fun u ↦ by
         change B₂ (e u).1 (e u).1 = B₁ u.1 u.1
         exact he u u }⟩
  exact ⟨hnondeg, hiso.sigNeg_eq⟩

end BilinearFormAndIndex

end Papers.arxiv_2212_13422
