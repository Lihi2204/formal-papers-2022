module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "Modular Bourgain-Tzafriri Restricted Invertibility Conjectures and Johnson-Lindenstrauss
   Flattening Conjecture", arXiv:2208.05223 (v1), https://arxiv.org/abs/2208.05223. Original
   paper copyright (c) 2022 K. Mahesh Krishna, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2208_05223.Defs

/-!
# Matrix Operators on Standard Left Hilbert $C^*$-Modules and `A = ℂ` Equivalence

This module develops continuous linear matrix operators on standard left Hilbert $C^*$-modules
`C⋆ᵐᵒᵈ(A, Fin n → A) →L[ℂ] C⋆ᵐᵒᵈ(A, Fin m → A)`—comparing the genuine left $\mathcal{A}$-module
homomorphism `matrixModHom` ($x \mapsto (\sum_j x_j M_{i,j})_i$), its bundled
`CStarModule.AdjointableMap` form `matrixModHomAdjointable`, and standard matrix-vector
multiplication `matrixMulVecCLM` ($x \mapsto M x$)—and establishes the isometric identification
with `EuclideanSpace ℂ (Fin d)` at $\mathcal{A} = \mathbb{C}$.

## Main declarations

- `Papers.«arxiv-2208.05223».matrixCol`, `Papers.«arxiv-2208.05223».matrixCol_def`,
  `Papers.«arxiv-2208.05223».matrixCol_apply`,
  `Papers.«arxiv-2208.05223».modularInner_matrixCol`: columns of `M : Matrix (Fin m) (Fin n) A`
  inside `C⋆ᵐᵒᵈ(A, Fin m → A)`.
- `Papers.«arxiv-2208.05223».matrixModHom`, `Papers.«arxiv-2208.05223».matrixModHom_def`,
  `Papers.«arxiv-2208.05223».matrixModHom_apply`,
  `Papers.«arxiv-2208.05223».matrixModHom_stdBasis`,
  `Papers.«arxiv-2208.05223».matrixModHom_smul_left`,
  `Papers.«arxiv-2208.05223».matrixModHom_eq_sum_smul_matrixCol`,
  `Papers.«arxiv-2208.05223».matrixModHom_one`,
  `Papers.«arxiv-2208.05223».modularInner_matrixModHom_left`,
  `Papers.«arxiv-2208.05223».modularInner_matrixModHom_right`,
  `Papers.«arxiv-2208.05223».isAdjointPair_matrixModHom`,
  `Papers.«arxiv-2208.05223».matrixModHomAdjointable`,
  `Papers.«arxiv-2208.05223».norm_matrixModHomAdjointable`,
  `Papers.«arxiv-2208.05223».modularInner_sum_smul_matrixModHom`,
  `Papers.«arxiv-2208.05223».one_le_norm_matrixModHom_of_unit_col`,
  `Papers.«arxiv-2208.05223».sq_norm_matrixModHom_pos_of_unit_col`: continuous left Hilbert
  $\mathcal{A}$-module homomorphism determined by column evaluations $e_j \mapsto M_{\bullet, j}$,
  its adjointability, subset quadratic-form identity, and unit-column lower norm bound.
- `Papers.«arxiv-2208.05223».matrixMulVecCLM`, `Papers.«arxiv-2208.05223».matrixMulVecCLM_def`,
  `Papers.«arxiv-2208.05223».matrixMulVecCLM_apply`,
  `Papers.«arxiv-2208.05223».matrixMulVecCLM_stdBasis`,
  `Papers.«arxiv-2208.05223».matrixMulVecCLM_one`,
  `Papers.«arxiv-2208.05223».matrixMulVecCLM_mul`,
  `Papers.«arxiv-2208.05223».one_le_norm_matrixMulVecCLM_of_unit_col`,
  `Papers.«arxiv-2208.05223».sq_norm_matrixMulVecCLM_pos_of_unit_col`,
  `Papers.«arxiv-2208.05223».matrixMulVecCLM_eq_matrixModHom`,
  `Papers.«arxiv-2208.05223».norm_matrixMulVecCLM_eq_norm_matrixModHom`: standard matrix-vector
  continuous linear operator $x \mapsto M x$, agreeing with `matrixModHom` over commutative
  $C^*$-algebras.
- `Papers.«arxiv-2208.05223».stdModComplexEquiv`,
  `Papers.«arxiv-2208.05223».stdModComplexCLMEquiv`,
  `Papers.«arxiv-2208.05223».norm_stdModComplexCLMEquiv`,
  `Papers.«arxiv-2208.05223».norm_stdModComplexCLMEquiv_symm`,
  `Papers.«arxiv-2208.05223».modularInner_eq_complex_inner`,
  `Papers.«arxiv-2208.05223».modularInner_self_eq_norm_sq_complex`,
  `Papers.«arxiv-2208.05223».norm_matrixModHom_complex`,
  `Papers.«arxiv-2208.05223».norm_matrixMulVecCLM_complex`,
  `Papers.«arxiv-2208.05223».norm_matrixModHom_complex_square`,
  `Papers.«arxiv-2208.05223».matrixModHom_symm_toEuclideanCLM`: $\mathbb{C}$-linear isometric
  identification between `C⋆ᵐᵒᵈ(ℂ, Fin d → ℂ)` and `EuclideanSpace ℂ (Fin d)` preserving inner
  products and operator norms.

## Source correspondence

`RESTRICTED.tex` (`arXiv:2208.05223v1`), Sections 1 and 2:
matrix operators on $\mathcal{A}^d$ and $\mathcal{A}^N \to \mathcal{A}^m$, subset quadratic forms
in Conjectures 1.2–1.3 (`\label{RC}`, `\label{NRC}`), and specialization to $\mathcal{A} =
\mathbb{C}$.

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder Matrix WithCStarModule

namespace Papers.arxiv_2208_05223

/-! ### Matrix Columns and Matrix Operators -/

section MatrixOps

private lemma norm_mul_sum_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {m n : ℕ} (M : Matrix (Fin m) (Fin n) A)
    (x : C⋆ᵐᵒᵈ(A, Fin n → A)) (y : C⋆ᵐᵒᵈ(A, Fin m → A))
    (hy : ∀ i, y i = ∑ j : Fin n, x j * M i j ∨ y i = ∑ j : Fin n, M i j * x j) :
    ‖y‖ ≤ (∑ i : Fin m, ∑ j : Fin n, ‖M i j‖) * ‖x‖ := by
  refine (WithCStarModule.pi_norm_le_sum_norm y).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  rcases hy i with h | h <;> rw [h] <;>
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  · calc ‖x j * M i j‖ ≤ ‖x j‖ * ‖M i j‖ := norm_mul_le _ _
      _ = ‖M i j‖ * ‖x j‖ := mul_comm _ _
      _ ≤ ‖M i j‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_left (WithCStarModule.norm_apply_le_norm x j) (norm_nonneg _)
  · calc ‖M i j * x j‖ ≤ ‖M i j‖ * ‖x j‖ := norm_mul_le _ _
      _ ≤ ‖M i j‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_left (WithCStarModule.norm_apply_le_norm x j) (norm_nonneg _)

/-- The `j`-th column of `M : Matrix (Fin m) (Fin n) A`, viewed in `C⋆ᵐᵒᵈ(A, Fin m → A)`. -/
def matrixCol {A : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) A) (j : Fin n) :
    C⋆ᵐᵒᵈ(A, Fin m → A) :=
  (WithCStarModule.equiv A (Fin m → A)).symm (fun i ↦ M i j)

/-- Definitional identity for `matrixCol`. -/
theorem matrixCol_def {A : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) A) (j : Fin n) :
    matrixCol M j = (WithCStarModule.equiv A (Fin m → A)).symm (fun i ↦ M i j) :=
  rfl

/-- Coordinate evaluation `matrixCol M j i = M i j`. -/
@[simp, grind =]
theorem matrixCol_apply {A : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) A)
    (j : Fin n) (i : Fin m) :
    matrixCol M j i = M i j :=
  rfl

/-- Modular inner product of two columns of `M`. -/
theorem modularInner_matrixCol {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {m n : ℕ} (M : Matrix (Fin m) (Fin n) A) (j k : Fin n) :
    modularInner (matrixCol M j) (matrixCol M k) = ∑ i : Fin m, M i j * star (M i k) :=
  rfl

section NonUnitalMatrix

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {m n : ℕ}

/-- The genuine continuous left Hilbert `A`-module homomorphism
`C⋆ᵐᵒᵈ(A, Fin n → A) →L[ℂ] C⋆ᵐᵒᵈ(A, Fin m → A)` associated to `M : Matrix (Fin m) (Fin n) A`,
acting by $x \mapsto (i \mapsto \sum_j x_j M_{i,j})$. -/
noncomputable def matrixModHom (M : Matrix (Fin m) (Fin n) A) :
    C⋆ᵐᵒᵈ(A, Fin n → A) →L[ℂ] C⋆ᵐᵒᵈ(A, Fin m → A) :=
  LinearMap.mkContinuous
    ({ toFun := fun x ↦
          (WithCStarModule.equiv A (Fin m → A)).symm (fun i ↦ ∑ j : Fin n, x j * M i j)
       map_add' := fun x y ↦ by
         ext i
         simp [add_mul, Finset.sum_add_distrib]
       map_smul' := fun c x ↦ by
         ext i
         simp [smul_mul_assoc, Finset.smul_sum] } :
      C⋆ᵐᵒᵈ(A, Fin n → A) →ₗ[ℂ] C⋆ᵐᵒᵈ(A, Fin m → A))
    (∑ i : Fin m, ∑ j : Fin n, ‖M i j‖)
    fun x ↦ by exact norm_mul_sum_le M x _ fun _ ↦ Or.inl rfl

/-- Definitional formula for `matrixModHom`. -/
theorem matrixModHom_def (M : Matrix (Fin m) (Fin n) A) (x : C⋆ᵐᵒᵈ(A, Fin n → A)) :
    matrixModHom M x =
      (WithCStarModule.equiv A (Fin m → A)).symm (fun i ↦ ∑ j : Fin n, x j * M i j) :=
  rfl

/-- Coordinate evaluation `(matrixModHom M x) i = ∑ j, x j * M i j`. -/
@[simp, grind =]
theorem matrixModHom_apply (M : Matrix (Fin m) (Fin n) A)
    (x : C⋆ᵐᵒᵈ(A, Fin n → A)) (i : Fin m) :
    matrixModHom M x i = ∑ j : Fin n, x j * M i j :=
  rfl

/-- Left `A`-linearity of `matrixModHom`: `matrixModHom M (a • x) = a • matrixModHom M x`. -/
@[simp]
theorem matrixModHom_smul_left (M : Matrix (Fin m) (Fin n) A)
    (a : A) (x : C⋆ᵐᵒᵈ(A, Fin n → A)) :
    matrixModHom M (a • x) = a • matrixModHom M x := by
  ext i
  simp [Finset.mul_sum, mul_assoc]

/-- Adjointability in `modularInner`:
`modularInner (matrixModHom M x) y = modularInner x (matrixModHom Mᴴ y)`. -/
theorem modularInner_matrixModHom_left (M : Matrix (Fin m) (Fin n) A)
    (x : C⋆ᵐᵒᵈ(A, Fin n → A)) (y : C⋆ᵐᵒᵈ(A, Fin m → A)) :
    modularInner (matrixModHom M x) y = modularInner x (matrixModHom Mᴴ y) := by
  simp only [modularInner_eq_sum, matrixModHom_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]

/-- Right-slot adjointability in `modularInner`:
`modularInner x (matrixModHom M y) = modularInner (matrixModHom Mᴴ x) y`. -/
theorem modularInner_matrixModHom_right (M : Matrix (Fin m) (Fin n) A)
    (x : C⋆ᵐᵒᵈ(A, Fin m → A)) (y : C⋆ᵐᵒᵈ(A, Fin n → A)) :
    modularInner x (matrixModHom M y) = modularInner (matrixModHom Mᴴ x) y := by
  simpa using (modularInner_matrixModHom_left Mᴴ x y).symm

/-- `matrixModHom M` and `matrixModHom Mᴴ` form an `A`-adjoint pair in `CStarModule`. -/
theorem isAdjointPair_matrixModHom (M : Matrix (Fin m) (Fin n) A) :
    CStarModule.IsAdjointPair A (matrixModHom M) (matrixModHom Mᴴ) := fun x y ↦ by
  rw [← modularInner_def, modularInner_matrixModHom_right, modularInner_def]

/-- The bundled adjointable left Hilbert `A`-module homomorphism
`CStarModule.AdjointableMap A C⋆ᵐᵒᵈ(A, Fin n → A) C⋆ᵐᵒᵈ(A, Fin m → A)` induced by `M`. -/
noncomputable def matrixModHomAdjointable (M : Matrix (Fin m) (Fin n) A) :
    CStarModule.AdjointableMap A C⋆ᵐᵒᵈ(A, Fin n → A) C⋆ᵐᵒᵈ(A, Fin m → A) where
  toContinuousLinearMap := matrixModHom M
  adjoint := matrixModHom Mᴴ
  inner_map_left' := isAdjointPair_matrixModHom M

/-- The operator norm of `matrixModHomAdjointable M` agrees with `‖matrixModHom M‖`. -/
theorem norm_matrixModHomAdjointable (M : Matrix (Fin m) (Fin n) A) :
    ‖matrixModHomAdjointable M‖ = ‖matrixModHom M‖ :=
  CStarModule.AdjointableMap.norm_def _

/-- The standard matrix-vector continuous `ℂ`-linear map
`C⋆ᵐᵒᵈ(A, Fin n → A) →L[ℂ] C⋆ᵐᵒᵈ(A, Fin m → A)` sending $x \mapsto M x$, i.e.,
$(M x)_i = \sum_j M_{i,j} x_j$. -/
noncomputable def matrixMulVecCLM (M : Matrix (Fin m) (Fin n) A) :
    C⋆ᵐᵒᵈ(A, Fin n → A) →L[ℂ] C⋆ᵐᵒᵈ(A, Fin m → A) :=
  LinearMap.mkContinuous
    ({ toFun := fun x ↦
          (WithCStarModule.equiv A (Fin m → A)).symm (fun i ↦ ∑ j : Fin n, M i j * x j)
       map_add' := fun x y ↦ by
         ext i
         simp [mul_add, Finset.sum_add_distrib]
       map_smul' := fun c x ↦ by
         ext i
         simp [mul_smul_comm, Finset.smul_sum] } :
      C⋆ᵐᵒᵈ(A, Fin n → A) →ₗ[ℂ] C⋆ᵐᵒᵈ(A, Fin m → A))
    (∑ i : Fin m, ∑ j : Fin n, ‖M i j‖)
    fun x ↦ by exact norm_mul_sum_le M x _ fun _ ↦ Or.inr rfl

/-- Definitional formula for `matrixMulVecCLM`. -/
theorem matrixMulVecCLM_def (M : Matrix (Fin m) (Fin n) A) (x : C⋆ᵐᵒᵈ(A, Fin n → A)) :
    matrixMulVecCLM M x =
      (WithCStarModule.equiv A (Fin m → A)).symm (M *ᵥ x) :=
  rfl

/-- Coordinate evaluation `(matrixMulVecCLM M x) i = ∑ j, M i j * x j`. -/
@[simp, grind =]
theorem matrixMulVecCLM_apply (M : Matrix (Fin m) (Fin n) A)
    (x : C⋆ᵐᵒᵈ(A, Fin n → A)) (i : Fin m) :
    matrixMulVecCLM M x i = ∑ j : Fin n, M i j * x j :=
  rfl

/-- Composition compatibility
`matrixMulVecCLM (M * N) = (matrixMulVecCLM M).comp (matrixMulVecCLM N)` for matrix
multiplication. -/
theorem matrixMulVecCLM_mul {k : ℕ} (M : Matrix (Fin m) (Fin n) A)
    (N : Matrix (Fin n) (Fin k) A) :
    matrixMulVecCLM (M * N) = (matrixMulVecCLM M).comp (matrixMulVecCLM N) := by
  ext x i
  simp only [matrixMulVecCLM_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]

end NonUnitalMatrix

section UnitalMatrix

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {m n : ℕ}

/-- Evaluation of `matrixModHom M` on the canonical basis vector `stdBasis A j` equals the
`j`-th column `matrixCol M j`. -/
@[simp, grind =]
theorem matrixModHom_stdBasis (M : Matrix (Fin m) (Fin n) A) (j : Fin n) :
    matrixModHom M (stdBasis A j) = matrixCol M j := by
  ext i
  simp

/-- Column expansion `matrixModHom M x = ∑ j, x j • matrixCol M j`. -/
theorem matrixModHom_eq_sum_smul_matrixCol (M : Matrix (Fin m) (Fin n) A)
    (x : C⋆ᵐᵒᵈ(A, Fin n → A)) :
    matrixModHom M x = ∑ j : Fin n, x j • matrixCol M j := by
  conv_lhs => rw [eq_sum_smul_stdBasis x]
  simp only [map_sum, matrixModHom_smul_left, matrixModHom_stdBasis]

/-- Subset quadratic-form identity for `matrixModHom M`:
$\sum_{j \in \sigma} \sum_{k \in \sigma} a_j \langle M e_j, M e_k \rangle a_k^* =
\langle \sum_{j \in \sigma} a_j M e_j, \sum_{k \in \sigma} a_k M e_k \rangle$. -/
theorem modularInner_sum_smul_matrixModHom (M : Matrix (Fin m) (Fin n) A)
    (σ : Finset (Fin n)) (a : Fin n → A) :
    ∑ j ∈ σ, ∑ k ∈ σ,
        a j * modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A k)) *
          star (a k) =
      modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis A j))
        (∑ k ∈ σ, a k • matrixModHom M (stdBasis A k)) :=
  (modularInner_sum_smul σ a a (fun j ↦ matrixModHom M (stdBasis A j))
    (fun k ↦ matrixModHom M (stdBasis A k))).symm

/-- Lower operator-norm bound `1 ≤ ‖matrixModHom M‖` whenever column `j` has unit modular norm
`modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1`. -/
theorem one_le_norm_matrixModHom_of_unit_col [Nontrivial A] (M : Matrix (Fin m) (Fin n) A)
    {j : Fin n} (hcol : modularInner (matrixModHom M (stdBasis A j))
      (matrixModHom M (stdBasis A j)) = 1) :
    1 ≤ ‖matrixModHom M‖ := by
  have hvec : ‖matrixModHom M (stdBasis A j)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      norm_sq_eq_norm_modularInner_self, hcol, norm_one]
  calc (1 : ℝ) = ‖matrixModHom M (stdBasis A j)‖ := hvec.symm
    _ ≤ ‖matrixModHom M‖ * ‖stdBasis A j‖ := (matrixModHom M).le_opNorm _
    _ = ‖matrixModHom M‖ := by rw [norm_stdBasis, mul_one]

/-- Strict positivity `0 < ‖matrixModHom M‖ ^ 2` whenever column `j` has unit modular norm. -/
theorem sq_norm_matrixModHom_pos_of_unit_col [Nontrivial A] (M : Matrix (Fin m) (Fin n) A)
    {j : Fin n} (hcol : modularInner (matrixModHom M (stdBasis A j))
      (matrixModHom M (stdBasis A j)) = 1) :
    0 < ‖matrixModHom M‖ ^ 2 :=
  pow_pos (zero_lt_one.trans_le (one_le_norm_matrixModHom_of_unit_col M hcol)) 2

/-- Evaluation of `matrixMulVecCLM M` on the canonical basis vector `stdBasis A j` equals the
`j`-th column `matrixCol M j`. -/
@[simp, grind =]
theorem matrixMulVecCLM_stdBasis (M : Matrix (Fin m) (Fin n) A) (j : Fin n) :
    matrixMulVecCLM M (stdBasis A j) = matrixCol M j := by
  ext i
  simp

/-- Lower operator-norm bound `1 ≤ ‖matrixMulVecCLM M‖` whenever column `j` has unit modular
norm. -/
theorem one_le_norm_matrixMulVecCLM_of_unit_col [Nontrivial A] (M : Matrix (Fin m) (Fin n) A)
    {j : Fin n} (hcol : modularInner (matrixMulVecCLM M (stdBasis A j))
      (matrixMulVecCLM M (stdBasis A j)) = 1) :
    1 ≤ ‖matrixMulVecCLM M‖ := by
  have hvec : ‖matrixMulVecCLM M (stdBasis A j)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      norm_sq_eq_norm_modularInner_self, hcol, norm_one]
  calc (1 : ℝ) = ‖matrixMulVecCLM M (stdBasis A j)‖ := hvec.symm
    _ ≤ ‖matrixMulVecCLM M‖ * ‖stdBasis A j‖ := (matrixMulVecCLM M).le_opNorm _
    _ = ‖matrixMulVecCLM M‖ := by rw [norm_stdBasis, mul_one]

/-- Strict positivity `0 < ‖matrixMulVecCLM M‖ ^ 2` whenever column `j` has unit modular
norm. -/
theorem sq_norm_matrixMulVecCLM_pos_of_unit_col [Nontrivial A] (M : Matrix (Fin m) (Fin n) A)
    {j : Fin n} (hcol : modularInner (matrixMulVecCLM M (stdBasis A j))
      (matrixMulVecCLM M (stdBasis A j)) = 1) :
    0 < ‖matrixMulVecCLM M‖ ^ 2 :=
  pow_pos (zero_lt_one.trans_le (one_le_norm_matrixMulVecCLM_of_unit_col M hcol)) 2

/-- The identity matrix acts as the identity operator under `matrixModHom`. -/
@[simp]
theorem matrixModHom_one {d : ℕ} :
    matrixModHom (1 : Matrix (Fin d) (Fin d) A) =
      ContinuousLinearMap.id ℂ C⋆ᵐᵒᵈ(A, Fin d → A) := by
  ext x i
  simp only [matrixModHom_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ContinuousLinearMap.id_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The identity matrix acts as the identity operator under `matrixMulVecCLM`. -/
@[simp]
theorem matrixMulVecCLM_one {d : ℕ} :
    matrixMulVecCLM (1 : Matrix (Fin d) (Fin d) A) =
      ContinuousLinearMap.id ℂ C⋆ᵐᵒᵈ(A, Fin d → A) := by
  ext x i
  simp only [matrixMulVecCLM_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    ContinuousLinearMap.id_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

end UnitalMatrix

section CommMatrix

variable {A : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {m n : ℕ}

/-- Over a commutative $C^*$-algebra `A`, standard matrix-vector multiplication
`matrixMulVecCLM M` coincides with the left Hilbert `A`-module homomorphism `matrixModHom M`. -/
theorem matrixMulVecCLM_eq_matrixModHom (M : Matrix (Fin m) (Fin n) A) :
    matrixMulVecCLM M = matrixModHom M := by
  ext x i
  simp [matrixMulVecCLM_apply, matrixModHom_apply, mul_comm]

/-- Equality of operator norms `‖matrixMulVecCLM M‖ = ‖matrixModHom M‖` over a commutative
$C^*$-algebra `A`. -/
theorem norm_matrixMulVecCLM_eq_norm_matrixModHom (M : Matrix (Fin m) (Fin n) A) :
    ‖matrixMulVecCLM M‖ = ‖matrixModHom M‖ := by
  rw [matrixMulVecCLM_eq_matrixModHom]

end CommMatrix

end MatrixOps

/-! ### Isometric Identification at `A = ℂ` with `EuclideanSpace ℂ (Fin d)` -/

section ComplexEquiv

/-- Canonical `ℂ`-linear isometric equivalence `C⋆ᵐᵒᵈ(ℂ, Fin d → ℂ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)`
identifying the standard complex Hilbert $C^*$-module with Euclidean $d$-space. -/
noncomputable def stdModComplexEquiv (d : ℕ) :
    C⋆ᵐᵒᵈ(ℂ, Fin d → ℂ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) where
  toFun x := WithLp.toLp 2 (WithCStarModule.equiv ℂ (Fin d → ℂ) x)
  invFun v := (WithCStarModule.equiv ℂ (Fin d → ℂ)).symm (WithLp.ofLp v)
  left_inv x := by ext j; rfl
  right_inv v := by ext j; rfl
  map_add' x y := by ext j; rfl
  map_smul' c x := by ext j; rfl
  norm_map' x := by
    rw [norm_eq_sqrt_norm_sum, EuclideanSpace.norm_eq]
    have hsum : (∑ j : Fin d, x j * star (x j)) = ((∑ j : Fin d, ‖x j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa [Complex.star_def] using RCLike.mul_conj (x j)
    rw [hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rfl

/-- Definitional formula for `stdModComplexEquiv`. -/
theorem stdModComplexEquiv_def (d : ℕ) (x : C⋆ᵐᵒᵈ(ℂ, Fin d → ℂ)) :
    stdModComplexEquiv d x = WithLp.toLp 2 (WithCStarModule.equiv ℂ (Fin d → ℂ) x) :=
  rfl

/-- Coordinate evaluation of `stdModComplexEquiv`. -/
@[simp, grind =]
theorem stdModComplexEquiv_apply (d : ℕ) (x : C⋆ᵐᵒᵈ(ℂ, Fin d → ℂ)) (j : Fin d) :
    stdModComplexEquiv d x j = x j :=
  rfl

/-- Coordinate evaluation of `(stdModComplexEquiv d).symm`. -/
@[simp, grind =]
theorem stdModComplexEquiv_symm_apply (d : ℕ) (v : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    (stdModComplexEquiv d).symm v j = v j :=
  rfl

/-- `stdModComplexEquiv d` sends the canonical basis vector `stdBasis ℂ j` to
`EuclideanSpace.single j 1`. -/
@[simp, grind =]
theorem stdModComplexEquiv_stdBasis (d : ℕ) (j : Fin d) :
    stdModComplexEquiv d (stdBasis ℂ j) = EuclideanSpace.single j 1 := by
  ext k
  simp [PiLp.single_apply]

/-- `(stdModComplexEquiv d).symm` sends `EuclideanSpace.single j 1` to `stdBasis ℂ j`. -/
@[simp, grind =]
theorem stdModComplexEquiv_symm_single (d : ℕ) (j : Fin d) :
    (stdModComplexEquiv d).symm (EuclideanSpace.single j 1) = stdBasis ℂ j := by
  ext k
  simp [PiLp.single_apply]

/-- Under `stdModComplexEquiv d`, the modular inner product corresponds to the Euclidean inner
product with arguments swapped (reflecting left-linearity vs. Mathlib's right-linearity):
`modularInner x y = ⟪stdModComplexEquiv d y, stdModComplexEquiv d x⟫_ℂ`. -/
theorem modularInner_eq_complex_inner {d : ℕ} (x y : C⋆ᵐᵒᵈ(ℂ, Fin d → ℂ)) :
    modularInner x y = ⟪stdModComplexEquiv d y, stdModComplexEquiv d x⟫_ℂ := by
  rw [modularInner_eq_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Self-inner-product norm identity `modularInner x x = ((‖stdModComplexEquiv d x‖ ^ 2 : ℝ) : ℂ)`
at `A = ℂ`. -/
theorem modularInner_self_eq_norm_sq_complex {d : ℕ} (x : C⋆ᵐᵒᵈ(ℂ, Fin d → ℂ)) :
    modularInner x x = ((‖stdModComplexEquiv d x‖ ^ 2 : ℝ) : ℂ) := by
  rw [modularInner_eq_complex_inner, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Isometric conjugation identifying continuous `ℂ`-linear operators
`C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ) →L[ℂ] C⋆ᵐᵒᵈ(ℂ, Fin m → ℂ)` with
`EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)`. -/
noncomputable def stdModComplexCLMEquiv (m n : ℕ) :
    (C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ) →L[ℂ] C⋆ᵐᵒᵈ(ℂ, Fin m → ℂ)) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) where
  toFun T :=
    ((stdModComplexEquiv m : C⋆ᵐᵒᵈ(ℂ, Fin m → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin m)).comp
      (T.comp ((stdModComplexEquiv n).symm :
        EuclideanSpace ℂ (Fin n) →L[ℂ] C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ))))
  invFun S :=
    (((stdModComplexEquiv m).symm :
        EuclideanSpace ℂ (Fin m) →L[ℂ] C⋆ᵐᵒᵈ(ℂ, Fin m → ℂ)).comp
      (S.comp (stdModComplexEquiv n :
        C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin n))))
  left_inv T := by
    ext x j
    simp
  right_inv S := by
    ext v j
    simp
  map_add' T₁ T₂ := by
    ext v j
    simp
  map_smul' c T := by
    ext v j
    simp
  norm_map' T := by
    change ‖(stdModComplexEquiv m : C⋆ᵐᵒᵈ(ℂ, Fin m → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin m)).comp
      (T.comp ((stdModComplexEquiv n).symm :
        EuclideanSpace ℂ (Fin n) →L[ℂ] C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ)))‖ = ‖T‖
    rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- Definitional formula for `stdModComplexCLMEquiv`. -/
theorem stdModComplexCLMEquiv_def (m n : ℕ)
    (T : C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ) →L[ℂ] C⋆ᵐᵒᵈ(ℂ, Fin m → ℂ)) :
    stdModComplexCLMEquiv m n T =
      (stdModComplexEquiv m : C⋆ᵐᵒᵈ(ℂ, Fin m → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin m)).comp
        (T.comp ((stdModComplexEquiv n).symm :
          EuclideanSpace ℂ (Fin n) →L[ℂ] C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ))) :=
  rfl

/-- Evaluation formula for `stdModComplexCLMEquiv`. -/
@[simp, grind =]
theorem stdModComplexCLMEquiv_apply (m n : ℕ)
    (T : C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ) →L[ℂ] C⋆ᵐᵒᵈ(ℂ, Fin m → ℂ)) (v : EuclideanSpace ℂ (Fin n)) :
    stdModComplexCLMEquiv m n T v = stdModComplexEquiv m (T ((stdModComplexEquiv n).symm v)) :=
  rfl

/-- Inverse evaluation formula for `stdModComplexCLMEquiv`. -/
@[simp, grind =]
theorem stdModComplexCLMEquiv_symm_apply (m n : ℕ)
    (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) (x : C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ)) :
    (stdModComplexCLMEquiv m n).symm S x =
      (stdModComplexEquiv m).symm (S (stdModComplexEquiv n x)) :=
  rfl

/-- Operator-norm preservation under `stdModComplexCLMEquiv`. -/
theorem norm_stdModComplexCLMEquiv {m n : ℕ}
    (T : C⋆ᵐᵒᵈ(ℂ, Fin n → ℂ) →L[ℂ] C⋆ᵐᵒᵈ(ℂ, Fin m → ℂ)) :
    ‖stdModComplexCLMEquiv m n T‖ = ‖T‖ :=
  (stdModComplexCLMEquiv m n).norm_map T

/-- Transporting `matrixMulVecCLM M` across `stdModComplexEquiv` yields the Euclidean linear map
induced by `M`. -/
theorem stdModComplexCLMEquiv_matrixMulVecCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    stdModComplexCLMEquiv m n (matrixMulVecCLM M) =
      (Matrix.toEuclideanLin (𝕜 := ℂ) M).toContinuousLinearMap := by
  ext v i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Transporting `matrixModHom M` across `stdModComplexEquiv` yields the Euclidean linear map
induced by `M`. -/
theorem stdModComplexCLMEquiv_matrixModHom {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    stdModComplexCLMEquiv m n (matrixModHom M) =
      (Matrix.toEuclideanLin (𝕜 := ℂ) M).toContinuousLinearMap := by
  rw [← matrixMulVecCLM_eq_matrixModHom]
  exact stdModComplexCLMEquiv_matrixMulVecCLM M

/-- Operator-norm agreement
`‖matrixMulVecCLM M‖ = ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖` at `A = ℂ`. -/
theorem norm_matrixMulVecCLM_complex {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    ‖matrixMulVecCLM M‖ = ‖(Matrix.toEuclideanLin (𝕜 := ℂ) M).toContinuousLinearMap‖ := by
  rw [← norm_stdModComplexCLMEquiv, stdModComplexCLMEquiv_matrixMulVecCLM]

/-- Operator-norm agreement
`‖matrixModHom M‖ = ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖` at `A = ℂ`. -/
theorem norm_matrixModHom_complex {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    ‖matrixModHom M‖ = ‖(Matrix.toEuclideanLin (𝕜 := ℂ) M).toContinuousLinearMap‖ := by
  rw [← norm_stdModComplexCLMEquiv, stdModComplexCLMEquiv_matrixModHom]

/-- Operator-norm preservation under `(stdModComplexCLMEquiv m n).symm`. -/
theorem norm_stdModComplexCLMEquiv_symm {m n : ℕ}
    (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    ‖(stdModComplexCLMEquiv m n).symm S‖ = ‖S‖ :=
  (stdModComplexCLMEquiv m n).symm.norm_map S

/-- Square-matrix operator-norm agreement `‖matrixModHom M‖ = ‖Matrix.toEuclideanCLM M‖`
at `A = ℂ`. -/
theorem norm_matrixModHom_complex_square {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖matrixModHom M‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ :=
  norm_matrixModHom_complex M

/-- Any continuous `ℂ`-linear endomorphism `T` on `EuclideanSpace ℂ (Fin d)` pulls back along
`stdModComplexCLMEquiv d d` to `matrixModHom ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm T)`. -/
theorem matrixModHom_symm_toEuclideanCLM {d : ℕ}
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    matrixModHom ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm T) =
      (stdModComplexCLMEquiv d d).symm T := by
  apply (stdModComplexCLMEquiv d d).injective
  rw [stdModComplexCLMEquiv_matrixModHom, LinearIsometryEquiv.apply_symm_apply]
  change (Matrix.toEuclideanLin (𝕜 := ℂ)
    ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm T)).toContinuousLinearMap = T
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply T

end ComplexEquiv

end Papers.arxiv_2208_05223
