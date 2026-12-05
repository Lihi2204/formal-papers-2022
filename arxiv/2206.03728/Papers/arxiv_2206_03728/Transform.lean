/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Bácsi, Albert Tihamér Kocsis, "Exactly
   solvable quadratic differential equation systems through generalized inversion",
   arXiv:2206.03728 (v1), https://arxiv.org/abs/2206.03728, DOI:
   https://doi.org/10.1007/s12346-023-00738-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Generalized Inversion Transformation for Quadratic Differential Equations

Formalization of the generalized inversion ($B$-transformation) theory for autonomous quadratic
differential equation (QDE) systems on finite-dimensional real vector spaces, bridging QDEs to
linear differential equation (LDE) systems on the non-null quadric
$\{x \mid x^T B x \neq 0\}$.

## Main declarations

- **Quadratic form, non-null quadric, and $B$-transformation**:
  - `Papers.arxiv_2206_03728.quadForm`, `Papers.arxiv_2206_03728.nonNullQuadric`,
    `Papers.arxiv_2206_03728.bTransform`: the quadratic form $x^T B x$, the open non-null
    domain $\{x \mid x^T B x \neq 0\}$, and the generalized inversion $x \mapsto (x^T B x)^{-1} x$.
  - `Papers.arxiv_2206_03728.quadForm_eq_zero_of_mulVec_eq_zero`,
    `Papers.arxiv_2206_03728.not_mem_nonNullQuadric_of_mulVec_eq_zero`,
    `Papers.arxiv_2206_03728.exists_quadForm_ne_zero_of_isSymm_ne_zero`,
    `Papers.arxiv_2206_03728.contDiff_quadForm`,
    `Papers.arxiv_2206_03728.hasDerivAt_quadForm`,
    `Papers.arxiv_2206_03728.hasDerivAt_quadForm_of_isSymm`,
    `Papers.arxiv_2206_03728.bTransform_bTransform`,
    `Papers.arxiv_2206_03728.contDiffOn_bTransform`,
    `Papers.arxiv_2206_03728.hasDerivAt_bTransform_comp`.
- **QDE, LDE, and inverse $B$-transform vector fields**:
  - `Papers.arxiv_2206_03728.coeffMatrix`, `Papers.arxiv_2206_03728.qdeField`,
    `Papers.arxiv_2206_03728.ldeField`, `Papers.arxiv_2206_03728.invBTransformField`:
    coefficient matrix built from row vectors $v_i^T$, the QDE vector field
    $(x^T A_i x + v_i^T x)_i$, the LDE vector field $M x + w$, and the pulled-back inverse
    $B$-transform vector field.
  - `Papers.arxiv_2206_03728.hasDerivAt_bTransform_of_hasDerivAt_lde`.
- **Matrix compatibility conditions and bidirectional ODE equivalence**:
  - `Papers.arxiv_2206_03728.quadKernel`, `Papers.arxiv_2206_03728.delRowCol`,
    `Papers.arxiv_2206_03728.finDelEquiv`: the rank-two-perturbed quadratic kernel
    $w_i B - B (w \circ e_i^T) - (e_i \circ w^T) B$, the principal submatrix obtained by
    deleting row and column $i$, and the indexing equivalence between `Fin n` and
    `{j : Fin (n + 1) // j ≠ i}`.
  - `Papers.arxiv_2206_03728.quadKernel_eq_iff_delRowCol_and_mulVec_single`,
    `Papers.arxiv_2206_03728.transpose_mul_add_mul_sub_smul_one`,
    `Papers.arxiv_2206_03728.transpose_mul_add_mul_add_smul_one`,
    `Papers.arxiv_2206_03728.transpose_mul_add_mul_eq_neg_smul_iff`,
    `Papers.arxiv_2206_03728.invBTransformField_eq_qdeField_of_conditions`,
    `Papers.arxiv_2206_03728.hasDerivAt_bTransform_lde_eq_qde`,
    `Papers.arxiv_2206_03728.hasDerivAt_bTransform_qde_eq_lde`.
- **Converse / necessity theorem**:
  - `Papers.arxiv_2206_03728.conditions_of_invBTransformField_eq_qdeField`: equality of the
    inverse $B$-transform vector field and a QDE vector field on the non-null quadric forces the
    linear shift $V = M + \lambda I$, the eigenmatrix conditions $M^T B + B M = -\lambda B$ and
    $V^T B + B V = \lambda B$, and all quadratic kernel, submatrix proportionality, and column
    compatibility equations uniformly in all finite dimensions.

## Source correspondence

Corresponds to Section 2 ("Generalized inversion transformation", lines 114–213) and the
Section 3 nullspace remark (line 255) of Ádám Bácsi and Albert Tihamér Kocsis, *Exactly solvable
quadratic differential equation systems through generalized inversion* (`arXiv:2206.03728v1`,
`quadratic.tex`):
- `\eqref{eq:diff}`: `Papers.arxiv_2206_03728.qdeField`,
  `Papers.arxiv_2206_03728.coeffMatrix`.
- `\eqref{eq:btr}`, `\eqref{eq:btrinverse}`: `Papers.arxiv_2206_03728.bTransform`,
  `Papers.arxiv_2206_03728.quadForm_bTransform`,
  `Papers.arxiv_2206_03728.bTransform_bTransform`.
- `\eqref{eq:yeq}`, `\eqref{eq:dotxi}`: `Papers.arxiv_2206_03728.ldeField`,
  `Papers.arxiv_2206_03728.invBTransformField`,
  `Papers.arxiv_2206_03728.hasDerivAt_bTransform_of_hasDerivAt_lde`.
- `\eqref{eq:Mcond}`, `\eqref{eq:xeqB}`, `\eqref{eq:vm}`, `\eqref{eq:Vcond}`:
  `Papers.arxiv_2206_03728.transpose_mul_add_mul_sub_smul_one`,
  `Papers.arxiv_2206_03728.transpose_mul_add_mul_add_smul_one`,
  `Papers.arxiv_2206_03728.transpose_mul_add_mul_eq_neg_smul_iff`,
  `Papers.arxiv_2206_03728.invBTransformField_eq_qdeField_of_conditions`,
  `Papers.arxiv_2206_03728.hasDerivAt_bTransform_lde_eq_qde`,
  `Papers.arxiv_2206_03728.hasDerivAt_bTransform_qde_eq_lde`.
- `\eqref{eq:Acond}`, `\eqref{eq:prop}`, `\eqref{eq:ai}`:
  `Papers.arxiv_2206_03728.quadKernel`, `Papers.arxiv_2206_03728.delRowCol`,
  `Papers.arxiv_2206_03728.finDelEquiv`, `Papers.arxiv_2206_03728.delRowCol_quadKernel`,
  `Papers.arxiv_2206_03728.mulVec_single_quadKernel`,
  `Papers.arxiv_2206_03728.quadKernel_eq_iff_delRowCol_and_mulVec_single`.
- Necessity argument (lines 161–212):
  `Papers.arxiv_2206_03728.conditions_of_invBTransformField_eq_qdeField`.
- Nullspace of $B$ outside the non-null quadric (line 255):
  `Papers.arxiv_2206_03728.quadForm_eq_zero_of_mulVec_eq_zero`,
  `Papers.arxiv_2206_03728.not_mem_nonNullQuadric_of_mulVec_eq_zero`.
-/

public section

namespace Papers.arxiv_2206_03728

open Filter Matrix Topology
open scoped ContDiff

section QuadraticFormAndBTransform

variable {ι : Type*} [Fintype ι]

/-- The quadratic form `x ↦ x ⬝ᵥ B *ᵥ x` associated to a real square matrix `B`. -/
def quadForm (B : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ B *ᵥ x

/-- Definitional unfolding of `quadForm`. -/
theorem quadForm_def (B : Matrix ι ι ℝ) (x : ι → ℝ) : quadForm B x = x ⬝ᵥ B *ᵥ x :=
  by rfl

@[simp, grind =]
theorem quadForm_smul (B : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    quadForm B (c • x) = c ^ 2 * quadForm B x := by
  simp only [quadForm_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

@[simp, grind =]
theorem quadForm_zero_vec (B : Matrix ι ι ℝ) : quadForm B 0 = 0 := by
  simp only [quadForm_def, Matrix.mulVec_zero, dotProduct_zero]

@[simp, grind =]
theorem quadForm_zero_mat (x : ι → ℝ) : quadForm (0 : Matrix ι ι ℝ) x = 0 := by
  simp only [quadForm_def, Matrix.zero_mulVec, dotProduct_zero]

@[simp, grind =]
theorem quadForm_neg_vec (B : Matrix ι ι ℝ) (x : ι → ℝ) : quadForm B (-x) = quadForm B x := by
  simp only [quadForm_def, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- Transposing the matrix leaves `quadForm` unchanged. -/
theorem quadForm_transpose (B : Matrix ι ι ℝ) (x : ι → ℝ) : quadForm Bᵀ x = quadForm B x := by
  simp only [quadForm_def, Matrix.dotProduct_transpose_mulVec]

/-- Scaling the matrix scales `quadForm`. -/
theorem quadForm_smul_mat (c : ℝ) (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (c • B) x = c * quadForm B x := by
  simp only [quadForm_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Negating the matrix negates `quadForm`. -/
theorem quadForm_neg_mat (B : Matrix ι ι ℝ) (x : ι → ℝ) : quadForm (-B) x = -quadForm B x := by
  simp only [quadForm_def, Matrix.neg_mulVec, dotProduct_neg]

/-- `quadForm` is additive in the matrix argument. -/
theorem quadForm_add_mat (B₁ B₂ : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (B₁ + B₂) x = quadForm B₁ x + quadForm B₂ x := by
  simp only [quadForm_def, Matrix.add_mulVec, dotProduct_add]

/-- `quadForm` is subtractive in the matrix argument. -/
theorem quadForm_sub_mat (B₁ B₂ : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (B₁ - B₂) x = quadForm B₁ x - quadForm B₂ x := by
  simp only [quadForm_def, Matrix.sub_mulVec, dotProduct_sub]

/-- Expansion of `quadForm B (x + y)` for an arbitrary square matrix `B`. -/
theorem quadForm_add_vec (B : Matrix ι ι ℝ) (x y : ι → ℝ) :
    quadForm B (x + y) = quadForm B x + x ⬝ᵥ B *ᵥ y + y ⬝ᵥ B *ᵥ x + quadForm B y := by
  simp only [quadForm_def, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  ring

/-- Expansion of `quadForm B (x + y)` when `B` is symmetric. -/
theorem quadForm_add_of_isSymm {B : Matrix ι ι ℝ} (hB : B.IsSymm) (x y : ι → ℝ) :
    quadForm B (x + y) = quadForm B x + quadForm B y + 2 * (x ⬝ᵥ B *ᵥ y) :=
  hB.add_dotProduct_mulVec_add x y

/-- Expansion of `quadForm B (x - y)` when `B` is symmetric. -/
theorem quadForm_sub_of_isSymm {B : Matrix ι ι ℝ} (hB : B.IsSymm) (x y : ι → ℝ) :
    quadForm B (x - y) = quadForm B x + quadForm B y - 2 * (x ⬝ᵥ B *ᵥ y) :=
  hB.sub_dotProduct_mulVec_sub x y

/-- Polarization identity recovering the bilinear pairing `x ⬝ᵥ B *ᵥ y` from `quadForm B` when
`B` is symmetric. -/
theorem quadForm_polarize_of_isSymm {B : Matrix ι ι ℝ} (hB : B.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ B *ᵥ y = (quadForm B (x + y) - quadForm B (x - y)) / 4 := by
  rw [quadForm_add_of_isSymm hB, quadForm_sub_of_isSymm hB]
  ring

/-- Two symmetric real matrices with equal quadratic forms are equal. -/
theorem eq_of_isSymm_of_quadForm_eq {B₁ B₂ : Matrix ι ι ℝ} (h₁ : B₁.IsSymm) (h₂ : B₂.IsSymm)
    (h : ∀ x : ι → ℝ, quadForm B₁ x = quadForm B₂ x) : B₁ = B₂ := by
  classical
  have hbilin : ∀ x y : ι → ℝ, x ⬝ᵥ B₁ *ᵥ y = x ⬝ᵥ B₂ *ᵥ y := fun x y ↦ by
    rw [quadForm_polarize_of_isSymm h₁, quadForm_polarize_of_isSymm h₂, h (x + y), h (x - y)]
  ext j k
  have hjk := hbilin (Pi.single j 1) (Pi.single k 1)
  simpa only [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply] using hjk

/-- A nonzero symmetric real matrix attains a nonzero value in its quadratic form. -/
theorem exists_quadForm_ne_zero_of_isSymm_ne_zero {B : Matrix ι ι ℝ} (hSymm : B.IsSymm)
    (hB : B ≠ 0) : ∃ x : ι → ℝ, quadForm B x ≠ 0 := by
  by_contra! hzero
  exact hB <| eq_of_isSymm_of_quadForm_eq hSymm Matrix.isSymm_zero fun x ↦ by
    rw [hzero x, quadForm_zero_mat]

/-- The quadratic form `quadForm B` is smooth (`C^ω`) on `ι → ℝ`. -/
@[fun_prop]
theorem contDiff_quadForm (B : Matrix ι ι ℝ) {n : ℕ∞ω} : ContDiff ℝ n (quadForm B) := by
  have hcoord : ∀ i : ι, ContDiff ℝ n fun x : ι → ℝ ↦ x i := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff
  have hsum : quadForm B = fun x ↦ ∑ i : ι, x i * ∑ j : ι, B i j * x j := by
    ext x
    simp only [quadForm_def, dotProduct, Matrix.mulVec]
  rw [hsum]
  exact ContDiff.sum fun i _ ↦ (hcoord i).mul <| ContDiff.sum fun j _ ↦
    contDiff_const.mul (hcoord j)

private lemma hasDerivAt_dotProduct {u v : ℝ → ι → ℝ} {u' v' : ι → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ v s) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  have hu_coord : ∀ i, HasDerivAt (fun s ↦ u s i) (u' i) t := hasDerivAt_pi.mp hu
  have hv_coord : ∀ i, HasDerivAt (fun s ↦ v s i) (v' i) t := hasDerivAt_pi.mp hv
  simpa only [dotProduct, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun i _ ↦ (hu_coord i).fun_mul (hv_coord i)

private lemma hasDerivAt_mulVec {x : ℝ → ι → ℝ} {x' : ι → ℝ} {t : ℝ}
    (B : Matrix ι ι ℝ) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ B *ᵥ x s) (B *ᵥ x') t := by
  have hx_coord : ∀ j, HasDerivAt (fun s ↦ x s j) (x' j) t := hasDerivAt_pi.mp hx
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  simpa only [Matrix.mulVec, dotProduct] using
    HasDerivAt.fun_sum fun j _ ↦ (hx_coord j).const_mul (B i j)

/-- Derivative of `s ↦ quadForm B (x s)` along a differentiable curve `x` for any matrix `B`. -/
theorem hasDerivAt_quadForm (B : Matrix ι ι ℝ) {x : ℝ → ι → ℝ} {x' : ι → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ quadForm B (x s)) (x' ⬝ᵥ B *ᵥ x t + x t ⬝ᵥ B *ᵥ x') t := by
  simpa only [quadForm_def] using hasDerivAt_dotProduct hx (hasDerivAt_mulVec B hx)

/-- Derivative of `s ↦ quadForm B (x s)` along a differentiable curve `x` when `B` is symmetric. -/
theorem hasDerivAt_quadForm_of_isSymm {B : Matrix ι ι ℝ} (hB : B.IsSymm) {x : ℝ → ι → ℝ}
    {x' : ι → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ quadForm B (x s)) (2 * (x t ⬝ᵥ B *ᵥ x')) t := by
  have h := hasDerivAt_quadForm B hx
  rwa [hB.dotProduct_mulVec_comm (x := x') (y := x t), ← two_mul] at h

/-- The open domain where `quadForm B` is nonzero, i.e., where the generalized $B$-inversion is
defined. -/
def nonNullQuadric (B : Matrix ι ι ℝ) : Set (ι → ℝ) :=
  {x | quadForm B x ≠ 0}

/-- Definitional unfolding of `nonNullQuadric`. -/
theorem nonNullQuadric_def (B : Matrix ι ι ℝ) : nonNullQuadric B = {x | quadForm B x ≠ 0} :=
  by rfl

@[simp, grind =]
theorem mem_nonNullQuadric_iff (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ∈ nonNullQuadric B ↔ quadForm B x ≠ 0 :=
  Iff.rfl

/-- Membership in `nonNullQuadric B` is invariant under negation. -/
theorem neg_mem_nonNullQuadric_iff (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    -x ∈ nonNullQuadric B ↔ x ∈ nonNullQuadric B := by
  simp only [mem_nonNullQuadric_iff, quadForm_neg_vec]

/-- `nonNullQuadric B` is an open subset of `ι → ℝ`. -/
theorem isOpen_nonNullQuadric (B : Matrix ι ι ℝ) : IsOpen (nonNullQuadric B) :=
  isOpen_ne.preimage (contDiff_quadForm B (n := 0)).continuous

/-- Every vector in the nullspace of `B` (`B *ᵥ x = 0`) has vanishing quadratic form. -/
theorem quadForm_eq_zero_of_mulVec_eq_zero {B : Matrix ι ι ℝ} {x : ι → ℝ} (hx : B *ᵥ x = 0) :
    quadForm B x = 0 := by
  simp only [quadForm_def, hx, dotProduct_zero]

/-- Every vector in the nullspace of `B` (`B *ᵥ x = 0`) lies outside `nonNullQuadric B`. -/
theorem not_mem_nonNullQuadric_of_mulVec_eq_zero {B : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : B *ᵥ x = 0) : x ∉ nonNullQuadric B := by
  rw [mem_nonNullQuadric_iff, not_ne_iff]
  exact quadForm_eq_zero_of_mulVec_eq_zero hx

/-- The generalized inversion ($B$-transformation) `x ↦ (quadForm B x)⁻¹ • x`. -/
noncomputable def bTransform (B : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  (quadForm B x)⁻¹ • x

/-- Definitional unfolding of `bTransform`. -/
theorem bTransform_def (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    bTransform B x = (quadForm B x)⁻¹ • x :=
  by rfl

@[simp, grind =]
theorem bTransform_apply (B : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    bTransform B x i = (quadForm B x)⁻¹ * x i :=
  by rfl

/-- Scaling behaviour of `bTransform`: scaling `x` by `c` scales `bTransform B x` by `c⁻¹`. -/
theorem bTransform_smul_eq (B : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    bTransform B (c • x) = c⁻¹ • bTransform B x := by
  ext i
  simp only [bTransform_apply, Pi.smul_apply, smul_eq_mul, quadForm_smul]
  by_cases hc : c = 0
  · simp [hc]
  · field_simp

@[simp, grind =]
theorem bTransform_neg (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    bTransform B (-x) = -bTransform B x := by
  ext i
  simp only [bTransform_apply, Pi.neg_apply, quadForm_neg_vec, mul_neg]

/-- The quadratic form of `bTransform B x` equals `(quadForm B x)⁻¹`. -/
theorem quadForm_bTransform (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm B (bTransform B x) = (quadForm B x)⁻¹ := by
  rw [bTransform_def, quadForm_smul]
  by_cases h : quadForm B x = 0
  · simp [h]
  · field_simp

/-- `bTransform B` maps `nonNullQuadric B` into itself. -/
theorem bTransform_mem_nonNullQuadric_iff (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    bTransform B x ∈ nonNullQuadric B ↔ x ∈ nonNullQuadric B := by
  simp only [mem_nonNullQuadric_iff, quadForm_bTransform, ne_eq, inv_eq_zero]

/-- `bTransform B` preserves membership in `nonNullQuadric B`. -/
theorem bTransform_mem_nonNullQuadric {B : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : x ∈ nonNullQuadric B) : bTransform B x ∈ nonNullQuadric B :=
  (bTransform_mem_nonNullQuadric_iff B x).mpr hx

/-- `bTransform B` is an involution on `nonNullQuadric B`. -/
@[simp]
theorem bTransform_bTransform (B : Matrix ι ι ℝ) {x : ι → ℝ} (hx : x ∈ nonNullQuadric B) :
    bTransform B (bTransform B x) = x := by
  have hne : quadForm B x ≠ 0 := (mem_nonNullQuadric_iff B x).mp hx
  ext i
  simp only [bTransform_apply, quadForm_bTransform, inv_inv]
  field_simp

/-- `bTransform B` is smooth (`C^ω`) on `nonNullQuadric B`. -/
@[fun_prop]
theorem contDiffOn_bTransform (B : Matrix ι ι ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (bTransform B) (nonNullQuadric B) :=
  ((contDiff_quadForm B).contDiffOn.inv fun x hx ↦
    (mem_nonNullQuadric_iff B x).mp hx).smul contDiff_id.contDiffOn

/-- Derivative of `s ↦ bTransform B (y s)` when `B` is symmetric and `y t ∈ nonNullQuadric B`. -/
theorem hasDerivAt_bTransform_comp {B : Matrix ι ι ℝ} (hSymm : B.IsSymm) {y : ℝ → ι → ℝ}
    {y' : ι → ℝ} {t : ℝ} (hy : HasDerivAt y y' t) (hne : y t ∈ nonNullQuadric B) :
    HasDerivAt (fun s ↦ bTransform B (y s))
      ((quadForm B (y t))⁻¹ • y' -
        ((2 * (y t ⬝ᵥ B *ᵥ y')) / (quadForm B (y t)) ^ 2) • y t) t := by
  have hq : HasDerivAt (fun s ↦ quadForm B (y s)) (2 * (y t ⬝ᵥ B *ᵥ y')) t :=
    hasDerivAt_quadForm_of_isSymm hSymm hy
  have hinv := hq.fun_inv ((mem_nonNullQuadric_iff B (y t)).mp hne)
  have hsmul := hinv.fun_smul hy
  have hderiv :
      (quadForm B (y t))⁻¹ • y' + (-(2 * (y t ⬝ᵥ B *ᵥ y')) / (quadForm B (y t)) ^ 2) • y t =
        (quadForm B (y t))⁻¹ • y' -
          ((2 * (y t ⬝ᵥ B *ᵥ y')) / (quadForm B (y t)) ^ 2) • y t := by
    rw [neg_div, neg_smul, ← sub_eq_add_neg]
  simpa only [bTransform_def, hderiv] using hsmul

end QuadraticFormAndBTransform

section VectorFields

variable {ι : Type*}

/-- Matrix whose `i`-th row is the vector `v i`. -/
def coeffMatrix (v : ι → (ι → ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ v i j

/-- Definitional unfolding of `coeffMatrix`. -/
theorem coeffMatrix_def (v : ι → (ι → ℝ)) : coeffMatrix v = Matrix.of fun i j ↦ v i j :=
  by rfl

@[simp, grind =]
theorem coeffMatrix_apply (v : ι → (ι → ℝ)) (i j : ι) : coeffMatrix v i j = v i j :=
  by rfl

/-- Applying `coeffMatrix v` to a column vector `x` computes the dot products `v i ⬝ᵥ x`. -/
theorem coeffMatrix_mulVec [Fintype ι] (v : ι → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    (coeffMatrix v *ᵥ x) i = v i ⬝ᵥ x :=
  by rfl

variable [Fintype ι]

/-- The quadratic differential equation (QDE) vector field `x ↦ (x ⬝ᵥ A i *ᵥ x + v i ⬝ᵥ x)_i`. -/
def qdeField (A : ι → Matrix ι ι ℝ) (v : ι → (ι → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ x ⬝ᵥ A i *ᵥ x + v i ⬝ᵥ x

/-- Definitional unfolding of `qdeField`. -/
theorem qdeField_def (A : ι → Matrix ι ι ℝ) (v : ι → (ι → ℝ)) (x : ι → ℝ) :
    qdeField A v x = fun i ↦ x ⬝ᵥ A i *ᵥ x + v i ⬝ᵥ x :=
  by rfl

@[simp, grind =]
theorem qdeField_apply (A : ι → Matrix ι ι ℝ) (v : ι → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    qdeField A v x i = x ⬝ᵥ A i *ᵥ x + v i ⬝ᵥ x :=
  by rfl

/-- The QDE vector field `qdeField A v` is smooth (`C^ω`) on `ι → ℝ`. -/
@[fun_prop]
theorem contDiff_qdeField (A : ι → Matrix ι ι ℝ) (v : ι → (ι → ℝ)) {n : ℕ∞ω} :
    ContDiff ℝ n (qdeField A v) := by
  refine contDiff_pi' fun i ↦ ?_
  have hlin : ContDiff ℝ n fun x : ι → ℝ ↦ v i ⬝ᵥ x := by
    have hcoord : ∀ j : ι, ContDiff ℝ n fun x : ι → ℝ ↦ x j := fun j ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).contDiff
    simpa only [dotProduct] using ContDiff.sum fun j _ ↦ contDiff_const.mul (hcoord j)
  simpa only [qdeField_apply, ← quadForm_def] using (contDiff_quadForm (A i)).add hlin

/-- The linear differential equation (LDE) vector field `x ↦ M *ᵥ x + w`. -/
def ldeField (M : Matrix ι ι ℝ) (w x : ι → ℝ) : ι → ℝ :=
  M *ᵥ x + w

/-- Definitional unfolding of `ldeField`. -/
theorem ldeField_def (M : Matrix ι ι ℝ) (w x : ι → ℝ) : ldeField M w x = M *ᵥ x + w :=
  by rfl

@[simp, grind =]
theorem ldeField_apply (M : Matrix ι ι ℝ) (w x : ι → ℝ) (i : ι) :
    ldeField M w x i = (M *ᵥ x) i + w i :=
  by rfl

/-- The LDE vector field `ldeField M w` is smooth (`C^ω`) on `ι → ℝ`. -/
@[fun_prop]
theorem contDiff_ldeField (M : Matrix ι ι ℝ) (w : ι → ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (ldeField M w) := by
  refine contDiff_pi' fun i ↦ ?_
  have hcoord : ∀ j : ι, ContDiff ℝ n fun x : ι → ℝ ↦ x j := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).contDiff
  have hmul : ContDiff ℝ n fun x : ι → ℝ ↦ (M *ᵥ x) i := by
    simpa only [Matrix.mulVec, dotProduct] using
      ContDiff.sum fun j _ ↦ contDiff_const.mul (hcoord j)
  simpa only [ldeField_apply] using hmul.add contDiff_const

/-- The vector field obtained by pulling back the LDE vector field `(M, w)` under the inverse
$B$-transformation. -/
noncomputable def invBTransformField (B M : Matrix ι ι ℝ) (w x : ι → ℝ) : ι → ℝ :=
  fun i ↦ (M *ᵥ x) i + w i * quadForm B x - (x ⬝ᵥ B *ᵥ w) * x i - (w ⬝ᵥ B *ᵥ x) * x i -
    ((x ⬝ᵥ (Mᵀ * B + B * M) *ᵥ x) / quadForm B x) * x i

/-- Definitional unfolding of `invBTransformField`. -/
theorem invBTransformField_def (B M : Matrix ι ι ℝ) (w x : ι → ℝ) :
    invBTransformField B M w x = fun i ↦ (M *ᵥ x) i + w i * quadForm B x -
      (x ⬝ᵥ B *ᵥ w) * x i - (w ⬝ᵥ B *ᵥ x) * x i -
      ((x ⬝ᵥ (Mᵀ * B + B * M) *ᵥ x) / quadForm B x) * x i :=
  by rfl

@[simp, grind =]
theorem invBTransformField_apply (B M : Matrix ι ι ℝ) (w x : ι → ℝ) (i : ι) :
    invBTransformField B M w x i = (M *ᵥ x) i + w i * quadForm B x -
      (x ⬝ᵥ B *ᵥ w) * x i - (w ⬝ᵥ B *ᵥ x) * x i -
      ((x ⬝ᵥ (Mᵀ * B + B * M) *ᵥ x) / quadForm B x) * x i :=
  by rfl

/-- Simplification of `invBTransformField` when `B` is symmetric. -/
theorem invBTransformField_eq_of_isSymm {B : Matrix ι ι ℝ} (hB : B.IsSymm) (M : Matrix ι ι ℝ)
    (w x : ι → ℝ) :
    invBTransformField B M w x = fun i ↦ (M *ᵥ x) i + w i * quadForm B x -
      2 * (x ⬝ᵥ B *ᵥ w) * x i - ((x ⬝ᵥ (Mᵀ * B + B * M) *ᵥ x) / quadForm B x) * x i := by
  ext i
  rw [invBTransformField_apply, hB.dotProduct_mulVec_comm (x := w) (y := x)]
  ring

private lemma two_mul_dotProduct_mulVec_mulVec_of_isSymm {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    2 * (x ⬝ᵥ B *ᵥ (M *ᵥ x)) = x ⬝ᵥ (Mᵀ * B + B * M) *ᵥ x := by
  have h1 : x ⬝ᵥ (Mᵀ * B) *ᵥ x = x ⬝ᵥ B *ᵥ (M *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      hB.dotProduct_mulVec_comm (x := M *ᵥ x) (y := x)]
  rw [Matrix.add_mulVec, dotProduct_add, h1, ← Matrix.mulVec_mulVec, two_mul]

/-- If `y` solves the LDE `y' = M *ᵥ y + w` at `t` inside `nonNullQuadric B` (with `B` symmetric),
then `s ↦ bTransform B (y s)` has derivative `invBTransformField B M w (bTransform B (y t))`
at `t`. -/
theorem hasDerivAt_bTransform_of_hasDerivAt_lde {B M : Matrix ι ι ℝ} (hSymm : B.IsSymm)
    {w : ι → ℝ} {y : ℝ → ι → ℝ} {t : ℝ} (hy : HasDerivAt y (ldeField M w (y t)) t)
    (hne : y t ∈ nonNullQuadric B) :
    HasDerivAt (fun s ↦ bTransform B (y s)) (invBTransformField B M w (bTransform B (y t))) t := by
  have hcomp := hasDerivAt_bTransform_comp hSymm hy hne
  have hq_ne : quadForm B (y t) ≠ 0 := (mem_nonNullQuadric_iff B (y t)).mp hne
  have hderiv_eq :
      ((quadForm B (y t))⁻¹ • ldeField M w (y t) -
        ((2 * (y t ⬝ᵥ B *ᵥ ldeField M w (y t))) / (quadForm B (y t)) ^ 2) • y t) =
        invBTransformField B M w (bTransform B (y t)) := by
    set q := quadForm B (y t)
    set x := bTransform B (y t)
    have hy_eq : y t = q • x := by
      ext i
      simp only [x, q, bTransform_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hq_ne]
    have hqx : quadForm B x = q⁻¹ := quadForm_bTransform B (y t)
    have hdot_y : y t ⬝ᵥ B *ᵥ ldeField M w (y t) =
        q ^ 2 * (x ⬝ᵥ B *ᵥ (M *ᵥ x)) + q * (x ⬝ᵥ B *ᵥ w) := by
      rw [hy_eq, ldeField_def, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        dotProduct_add, dotProduct_smul, smul_dotProduct, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      ring
    ext i
    rw [invBTransformField_eq_of_isSymm hSymm, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      ldeField_apply, hdot_y, hy_eq, Matrix.mulVec_smul,
      ← two_mul_dotProduct_mulVec_mulVec_of_isSymm hSymm, hqx]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rwa [hderiv_eq] at hcomp

end VectorFields

section CompatibilityAndEquivalence

variable {ι : Type*}

/-- The quadratic coefficient matrix `w i • B - B * (w ∘ e_iᵀ) - (e_i ∘ wᵀ) * B` matching the
`i`-th equation of the inverse $B$-transformed system. -/
def quadKernel [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (w : ι → ℝ) (i : ι) :
    Matrix ι ι ℝ :=
  w i • B - B * Matrix.vecMulVec w (Pi.single i 1) - Matrix.vecMulVec (Pi.single i 1) w * B

/-- Definitional unfolding of `quadKernel`. -/
theorem quadKernel_def [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (w : ι → ℝ) (i : ι) :
    quadKernel B w i =
      w i • B - B * Matrix.vecMulVec w (Pi.single i 1) -
        Matrix.vecMulVec (Pi.single i 1) w * B :=
  by rfl

@[simp, grind =]
theorem quadKernel_apply [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (w : ι → ℝ)
    (i j k : ι) :
    quadKernel B w i j k =
      w i * B j k - (B *ᵥ w) j * (Pi.single i (1 : ℝ) : ι → ℝ) k -
        (Pi.single i (1 : ℝ) : ι → ℝ) j * (w ᵥ* B) k := by
  simp only [quadKernel_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMulVec_apply]

/-- `quadKernel B w i` is symmetric whenever `B` is symmetric. -/
theorem isSymm_quadKernel [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (w : ι → ℝ) (i : ι) : (quadKernel B w i).IsSymm := by
  rw [Matrix.IsSymm, quadKernel_def, Matrix.transpose_sub, Matrix.transpose_sub,
    Matrix.transpose_smul, hB.eq, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec, hB.eq, sub_right_comm]

private lemma vecMulVec_mulVec_eq [Fintype ι] (u v w : ι → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Quadratic form evaluation of `quadKernel B w i` when `B` is symmetric. -/
theorem quadForm_quadKernel_eq [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (w : ι → ℝ) (i : ι) (x : ι → ℝ) :
    x ⬝ᵥ quadKernel B w i *ᵥ x = w i * quadForm B x - 2 * (x ⬝ᵥ B *ᵥ w) * x i := by
  rw [quadKernel_def, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq,
    dotProduct_smul, dotProduct_smul, single_dotProduct, one_mul,
    dotProduct_single, mul_one, ← Matrix.mulVec_transpose, hB.eq,
    dotProduct_comm (B *ᵥ w) x, smul_eq_mul, smul_eq_mul, ← quadForm_def]
  ring

/-- The principal submatrix obtained by deleting row `i` and column `i` from `M`. -/
def delRowCol (M : Matrix ι ι ℝ) (i : ι) : Matrix {j : ι // j ≠ i} {j : ι // j ≠ i} ℝ :=
  M.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `delRowCol`. -/
theorem delRowCol_def (M : Matrix ι ι ℝ) (i : ι) :
    delRowCol M i = M.submatrix Subtype.val Subtype.val :=
  by rfl

@[simp, grind =]
theorem delRowCol_apply (M : Matrix ι ι ℝ) (i : ι) (j k : {r : ι // r ≠ i}) :
    delRowCol M i j k = M j.1 k.1 :=
  by rfl

/-- Scalar multiplication commutes with deleting row and column `i`. -/
theorem delRowCol_smul (c : ℝ) (M : Matrix ι ι ℝ) (i : ι) :
    delRowCol (c • M) i = c • delRowCol M i :=
  by rfl

/-- Deleting row and column `i` preserves matrix symmetry. -/
theorem isSymm_delRowCol {M : Matrix ι ι ℝ} (hM : M.IsSymm) (i : ι) :
    (delRowCol M i).IsSymm := by
  ext j k
  simpa only [Matrix.transpose_apply, delRowCol_apply] using hM.apply j.1 k.1

/-- Deleting row and column `i` from `quadKernel B w i` leaves `w i • delRowCol B i`. -/
theorem delRowCol_quadKernel [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (w : ι → ℝ)
    (i : ι) : delRowCol (quadKernel B w i) i = w i • delRowCol B i := by
  ext j k
  simp only [delRowCol_apply, quadKernel_apply, Pi.single_eq_of_ne j.2, Pi.single_eq_of_ne k.2,
    Matrix.smul_apply, smul_eq_mul, mul_zero, zero_mul, sub_zero]

/-- The `i`-th column of `quadKernel B w i` when `B` is symmetric. -/
theorem mulVec_single_quadKernel [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (w : ι → ℝ) (i : ι) :
    quadKernel B w i *ᵥ Pi.single i 1 =
      w i • (B *ᵥ Pi.single i 1) - B *ᵥ w -
        ((Pi.single i 1 : ι → ℝ) ⬝ᵥ (B *ᵥ w)) • Pi.single i 1 := by
  rw [quadKernel_def, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq,
    dotProduct_single, mul_one, Pi.single_eq_same, one_smul, ← Matrix.mulVec_transpose, hB.eq,
    dotProduct_comm (B *ᵥ w) (Pi.single i 1)]

/-- Order-preserving bijection `Fin n ≃ {j : Fin (n + 1) // j ≠ i}` realizing `Fin.succAbove i`
with inverse given via `Fin.predAbove`. -/
def finDelEquiv {n : ℕ} (i : Fin (n + 1)) : Fin n ≃ {j : Fin (n + 1) // j ≠ i} :=
  finSuccAboveEquiv i

/-- Definitional unfolding of `finDelEquiv`. -/
theorem finDelEquiv_def {n : ℕ} (i : Fin (n + 1)) : finDelEquiv i = finSuccAboveEquiv i :=
  by rfl

@[simp, grind =]
theorem finDelEquiv_apply {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    (finDelEquiv i k : Fin (n + 1)) = i.succAbove k :=
  by rfl

/-- Inverse of `finDelEquiv` away from `Fin.last n`, expressed via `Fin.predAbove`. -/
theorem finDelEquiv_symm_apply_ne_last {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ Fin.last n)
    (x : {j : Fin (n + 1) // j ≠ i}) :
    (finDelEquiv i).symm x = (i.castLT (Fin.val_lt_last hi)).predAbove x.1 :=
  finSuccAboveEquiv_symm_apply_ne_last hi x

/-- Inverse of `finDelEquiv` at `Fin.last n`. -/
theorem finDelEquiv_symm_apply_last {n : ℕ} (x : {j : Fin (n + 1) // j ≠ Fin.last n}) :
    (finDelEquiv (Fin.last n)).symm x = Fin.castLT x.1 (Fin.val_lt_last x.2) :=
  finSuccAboveEquiv_symm_apply_last x

/-- Transporting `delRowCol M i` along `finDelEquiv i` yields
`M.submatrix i.succAbove i.succAbove`. -/
theorem delRowCol_submatrix_finDelEquiv {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    (delRowCol M i).submatrix (finDelEquiv i) (finDelEquiv i) =
      M.submatrix i.succAbove i.succAbove := by
  ext r s
  simp only [Matrix.submatrix_apply, delRowCol_apply, finDelEquiv_apply]

/-- For symmetric `A` and `B`, `A = quadKernel B w i` holds if and only if the deleted
`(n - 1) × (n - 1)` submatrix satisfies `delRowCol A i = w i • delRowCol B i` and the `i`-th
column satisfies `A *ᵥ e_i = w i • (B *ᵥ e_i) - B *ᵥ w - (e_i ⬝ᵥ B *ᵥ w) • e_i`. -/
theorem quadKernel_eq_iff_delRowCol_and_mulVec_single [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {w : ι → ℝ} {i : ι} :
    A = quadKernel B w i ↔
      delRowCol A i = w i • delRowCol B i ∧
        A *ᵥ Pi.single i 1 =
          w i • (B *ᵥ Pi.single i 1) - B *ᵥ w -
            ((Pi.single i 1 : ι → ℝ) ⬝ᵥ (B *ᵥ w)) • Pi.single i 1 := by
  constructor
  · rintro rfl
    exact ⟨delRowCol_quadKernel B w i, mulVec_single_quadKernel hB w i⟩
  · rintro ⟨hsub, hcol⟩
    have hcol' : A *ᵥ Pi.single i 1 = quadKernel B w i *ᵥ Pi.single i 1 := by
      rw [hcol, mulVec_single_quadKernel hB w i]
    have hcol_entry : ∀ j : ι, A j i = quadKernel B w i j i := fun j ↦ by
      have h := congrFun hcol' j
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using h
    have hKsymm : (quadKernel B w i).IsSymm := isSymm_quadKernel hB w i
    ext j k
    by_cases hk : k = i
    · rw [hk]
      exact hcol_entry j
    · by_cases hj : j = i
      · rw [hj, ← hA.apply i k, ← hKsymm.apply i k]
        exact hcol_entry k
      · have h := congrFun₂ hsub ⟨j, hj⟩ ⟨k, hk⟩
        have hker := congrFun₂ (delRowCol_quadKernel B w i) ⟨j, hj⟩ ⟨k, hk⟩
        simp only [delRowCol_apply, Matrix.smul_apply, smul_eq_mul] at h hker
        exact h.trans hker.symm

/-- Shifting a matrix by `-lam • 1` shifts the symmetric matrix equation `Vᵀ * B + B * V` by
`-(2 * lam) • B`. -/
theorem transpose_mul_add_mul_sub_smul_one [Fintype ι] [DecidableEq ι]
    (V B : Matrix ι ι ℝ) (lam : ℝ) :
    (V - lam • (1 : Matrix ι ι ℝ))ᵀ * B + B * (V - lam • (1 : Matrix ι ι ℝ)) =
      Vᵀ * B + B * V - (2 * lam) • B := by
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, two_mul, add_smul]
  abel

/-- Shifting a matrix by `lam • 1` shifts `Mᵀ * B + B * M` by `(2 * lam) • B`. -/
theorem transpose_mul_add_mul_add_smul_one [Fintype ι] [DecidableEq ι]
    (M B : Matrix ι ι ℝ) (lam : ℝ) :
    (M + lam • (1 : Matrix ι ι ℝ))ᵀ * B + B * (M + lam • (1 : Matrix ι ι ℝ)) =
      Mᵀ * B + B * M + (2 * lam) • B := by
  simpa only [sub_neg_eq_add, neg_smul, smul_neg, neg_neg, sub_neg_eq_add, mul_neg] using
    transpose_mul_add_mul_sub_smul_one M B (-lam)

/-- Under `V = M + lam • 1`, the eigenmatrix condition `Mᵀ * B + B * M = -(lam • B)` is
equivalent to `Vᵀ * B + B * V = lam • B`. -/
theorem transpose_mul_add_mul_eq_neg_smul_iff [Fintype ι] [DecidableEq ι]
    {B M V : Matrix ι ι ℝ} {lam : ℝ} (hV : V = M + lam • (1 : Matrix ι ι ℝ)) :
    Mᵀ * B + B * M = -(lam • B) ↔ Vᵀ * B + B * V = lam • B := by
  subst hV
  rw [transpose_mul_add_mul_add_smul_one]
  constructor
  · intro h
    rw [h, ← neg_smul, ← add_smul]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  · intro h
    have h' : Mᵀ * B + B * M = lam • B - (2 * lam) • B := eq_sub_of_add_eq h
    rw [h', ← sub_smul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring

/-- On `nonNullQuadric B`, if `B` is symmetric and `(M, w, lam, A, v)` satisfy the compatibility
conditions, then `invBTransformField B M w x = qdeField A v x`. -/
theorem invBTransformField_eq_qdeField_of_conditions [Fintype ι] [DecidableEq ι]
    {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)} {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ}
    (hSymm : B.IsSymm) (hM : Mᵀ * B + B * M = -(lam • B)) (hV : coeffMatrix v = M + lam • 1)
    (hA : ∀ i, A i = quadKernel B w i) {x : ι → ℝ} (hx : x ∈ nonNullQuadric B) :
    invBTransformField B M w x = qdeField A v x := by
  have hne : quadForm B x ≠ 0 := (mem_nonNullQuadric_iff B x).mp hx
  ext i
  have hv_i : v i ⬝ᵥ x = (M *ᵥ x) i + lam * x i := by
    rw [← coeffMatrix_mulVec v x i, hV, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [invBTransformField_eq_of_isSymm hSymm, qdeField_apply, hA i, quadForm_quadKernel_eq hSymm,
    hv_i, hM, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_neg,
    dotProduct_smul, smul_eq_mul, ← quadForm_def]
  field_simp
  ring

/-- Forward ODE transformation: if `y` solves the LDE `y' = M *ᵥ y + w` at `t` inside
`nonNullQuadric B` and the compatibility conditions hold, then `s ↦ bTransform B (y s)` solves
the QDE at `t`. -/
theorem hasDerivAt_bTransform_lde_eq_qde [Fintype ι] [DecidableEq ι]
    {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)} {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ}
    (hSymm : B.IsSymm) (hM : Mᵀ * B + B * M = -(lam • B)) (hV : coeffMatrix v = M + lam • 1)
    (hA : ∀ i, A i = quadKernel B w i) {y : ℝ → ι → ℝ} {t : ℝ}
    (hy : HasDerivAt y (ldeField M w (y t)) t) (hne : y t ∈ nonNullQuadric B) :
    HasDerivAt (fun s ↦ bTransform B (y s)) (qdeField A v (bTransform B (y t))) t := by
  have hinv := hasDerivAt_bTransform_of_hasDerivAt_lde hSymm hy hne
  rwa [invBTransformField_eq_qdeField_of_conditions hSymm hM hV hA
    (bTransform_mem_nonNullQuadric hne)] at hinv

/-- Backward ODE transformation: if `x` solves the QDE at `t` inside `nonNullQuadric B` and the
compatibility conditions hold, then `s ↦ bTransform B (x s)` solves the LDE `y' = M *ᵥ y + w`
at `t`. -/
theorem hasDerivAt_bTransform_qde_eq_lde [Fintype ι] [DecidableEq ι]
    {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)} {B M : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ}
    (hSymm : B.IsSymm) (hM : Mᵀ * B + B * M = -(lam • B)) (hV : coeffMatrix v = M + lam • 1)
    (hA : ∀ i, A i = quadKernel B w i) {x : ℝ → ι → ℝ} {t : ℝ}
    (hx : HasDerivAt x (qdeField A v (x t)) t) (hne : x t ∈ nonNullQuadric B) :
    HasDerivAt (fun s ↦ bTransform B (x s)) (ldeField M w (bTransform B (x t))) t := by
  have hcomp := hasDerivAt_bTransform_comp hSymm hx hne
  have hq_ne : quadForm B (x t) ≠ 0 := (mem_nonNullQuadric_iff B (x t)).mp hne
  have hqde_vec : qdeField A v (x t) =
      M *ᵥ x t + lam • x t + quadForm B (x t) • w - (2 * (x t ⬝ᵥ B *ᵥ w)) • x t := by
    ext i
    have hv_i : v i ⬝ᵥ x t = (M *ᵥ x t) i + lam * x t i := by
      rw [← coeffMatrix_mulVec v (x t) i, hV, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [qdeField_apply, hA i, quadForm_quadKernel_eq hSymm, hv_i, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdot_M : 2 * (x t ⬝ᵥ B *ᵥ (M *ᵥ x t)) = -(lam * quadForm B (x t)) := by
    rw [two_mul_dotProduct_mulVec_mulVec_of_isSymm hSymm, hM, Matrix.neg_mulVec,
      Matrix.smul_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul, ← quadForm_def]
  have hdot_qde :
      2 * (x t ⬝ᵥ B *ᵥ qdeField A v (x t)) =
        (lam - 2 * (x t ⬝ᵥ B *ᵥ w)) * quadForm B (x t) := by
    rw [hqde_vec, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← quadForm_def]
    linear_combination hdot_M
  have hderiv_eq :
      ((quadForm B (x t))⁻¹ • qdeField A v (x t) -
        ((2 * (x t ⬝ᵥ B *ᵥ qdeField A v (x t))) / (quadForm B (x t)) ^ 2) • x t) =
        ldeField M w (bTransform B (x t)) := by
    rw [hdot_qde, hqde_vec]
    ext i
    simp only [ldeField_apply, bTransform_def, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rwa [hderiv_eq] at hcomp

end CompatibilityAndEquivalence

section ConverseTheorem

variable {ι : Type*} [Fintype ι]

private lemma eventually_add_smul_mem_nonNullQuadric {B : Matrix ι ι ℝ} (hSymm : B.IsSymm)
    {z : ι → ℝ} (hz : quadForm B z ≠ 0) (x : ι → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, x + t • z ∈ nonNullQuadric B := by
  have hpoly : ∀ t : ℝ,
      quadForm B (x + t • z) =
        quadForm B x + (2 * (x ⬝ᵥ B *ᵥ z)) * t + quadForm B z * t ^ 2 := fun t ↦ by
    rw [quadForm_add_of_isSymm hSymm, quadForm_smul, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul]
    ring
  simp only [mem_nonNullQuadric_iff, hpoly]
  by_cases hc : quadForm B x ≠ 0
  · have hcont : Continuous fun t : ℝ ↦
        quadForm B x + (2 * (x ⬝ᵥ B *ᵥ z)) * t + quadForm B z * t ^ 2 := by
      fun_prop
    have h0 : quadForm B x + (2 * (x ⬝ᵥ B *ᵥ z)) * 0 + quadForm B z * (0 : ℝ) ^ 2 ≠ 0 := by
      simpa using hc
    exact nhdsWithin_le_nhds (hcont.continuousAt.eventually_ne h0)
  · push Not at hc
    simp only [hc, zero_add]
    by_cases hb : 2 * (x ⬝ᵥ B *ᵥ z) ≠ 0
    · have hcont : Continuous fun t : ℝ ↦ 2 * (x ⬝ᵥ B *ᵥ z) + quadForm B z * t := by fun_prop
      have h0 : 2 * (x ⬝ᵥ B *ᵥ z) + quadForm B z * 0 ≠ 0 := by simpa using hb
      have hlin : ∀ᶠ t : ℝ in 𝓝[≠] 0, 2 * (x ⬝ᵥ B *ᵥ z) + quadForm B z * t ≠ 0 :=
        nhdsWithin_le_nhds (hcont.continuousAt.eventually_ne h0)
      filter_upwards [self_mem_nhdsWithin, hlin] with t ht hlt
      have hprod : t * (2 * (x ⬝ᵥ B *ᵥ z) + quadForm B z * t) ≠ 0 := mul_ne_zero ht hlt
      convert hprod using 1
      ring
    · push Not at hb
      simp only [hb, zero_mul, zero_add]
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero hz (pow_ne_zero 2 ht)

private lemma eq_zero_of_continuous_of_eq_zero_on_nonNullQuadric {B : Matrix ι ι ℝ}
    (hSymm : B.IsSymm) (hBne : B ≠ 0) {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    (hzero : ∀ x ∈ nonNullQuadric B, f x = 0) (x : ι → ℝ) : f x = 0 := by
  obtain ⟨z, hz⟩ := exists_quadForm_ne_zero_of_isSymm_ne_zero hSymm hBne
  have hmem := eventually_add_smul_mem_nonNullQuadric hSymm hz x
  have htend0 : Tendsto (fun t : ℝ ↦ f (x + t • z)) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hmem.mono fun t ht ↦ (hzero _ ht).symm)
  have htendx : Tendsto (fun t : ℝ ↦ f (x + t • z)) (𝓝[≠] 0) (𝓝 (f x)) := by
    have hcont : Continuous fun t : ℝ ↦ f (x + t • z) :=
      hf.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hlim := (hcont.continuousAt (x := (0 : ℝ))).tendsto
    simpa only [zero_smul, add_zero] using hlim.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique htendx htend0

/-- Necessity / converse theorem for the generalized inversion transformation: if
`invBTransformField B M w x = qdeField A v x` holds for every `x ∈ nonNullQuadric B` (with
symmetric `A i` and nonzero symmetric `B`), then there exists a scalar `lam : ℝ` such that
`coeffMatrix v = M + lam • 1`, `B` is a symmetric eigenmatrix of `M` with eigenvalue `-lam` and
of `coeffMatrix v` with eigenvalue `lam`, and every `A i` satisfies the quadratic kernel,
deleted-submatrix proportionality, and column compatibility equations. -/
theorem conditions_of_invBTransformField_eq_qdeField [DecidableEq ι]
    {A : ι → Matrix ι ι ℝ} {v : ι → (ι → ℝ)} {B M : Matrix ι ι ℝ} {w : ι → ℝ}
    (hA : ∀ i, (A i).IsSymm) (hB : B.IsSymm) (hBne : B ≠ 0)
    (heq : ∀ x ∈ nonNullQuadric B, invBTransformField B M w x = qdeField A v x) :
    ∃ lam : ℝ, coeffMatrix v = M + lam • 1 ∧ Mᵀ * B + B * M = -(lam • B) ∧
      (coeffMatrix v)ᵀ * B + B * coeffMatrix v = lam • B ∧
      (∀ i, A i = quadKernel B w i) ∧
      (∀ i, delRowCol (A i) i = w i • delRowCol B i) ∧
      (∀ i, A i *ᵥ Pi.single i 1 =
        w i • (B *ᵥ Pi.single i 1) - B *ᵥ w -
          ((Pi.single i 1 : ι → ℝ) ⬝ᵥ (B *ᵥ w)) • Pi.single i 1) := by
  have hcoord : ∀ j : ι, Continuous fun x : ι → ℝ ↦ x j := fun j ↦ continuous_apply j
  have heq_pos_neg : ∀ x ∈ nonNullQuadric B, ∀ i : ι,
      x ⬝ᵥ A i *ᵥ x = w i * quadForm B x - 2 * (x ⬝ᵥ B *ᵥ w) * x i ∧
      ((coeffMatrix v - M) *ᵥ x) i =
        -((x ⬝ᵥ (Mᵀ * B + B * M) *ᵥ x) / quadForm B x) * x i := by
    intro x hx i
    have hpos := congrFun (heq x hx) i
    have hneg := congrFun (heq (-x) ((neg_mem_nonNullQuadric_iff B x).mpr hx)) i
    rw [invBTransformField_eq_of_isSymm hB, qdeField_apply] at hpos hneg
    simp only [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      quadForm_neg_vec, Pi.neg_apply, mul_neg, neg_mul, sub_neg_eq_add] at hneg
    have hlin : (coeffMatrix v *ᵥ x) i = v i ⬝ᵥ x := coeffMatrix_mulVec v x i
    rw [Matrix.sub_mulVec, Pi.sub_apply, hlin]
    constructor <;> linarith
  have hA_eq : ∀ i, A i = quadKernel B w i := by
    intro i
    have hf : Continuous fun x : ι → ℝ ↦ quadForm (A i - quadKernel B w i) x :=
      (contDiff_quadForm _ (n := 0)).continuous
    have hzero : ∀ x ∈ nonNullQuadric B, quadForm (A i - quadKernel B w i) x = 0 := by
      intro x hx
      rw [quadForm_sub_mat, quadForm_def, quadForm_def, (heq_pos_neg x hx i).1,
        quadForm_quadKernel_eq hB w i x, sub_self]
    have hall := eq_zero_of_continuous_of_eq_zero_on_nonNullQuadric hB hBne hf hzero
    exact eq_of_isSymm_of_quadForm_eq (hA i) (isSymm_quadKernel hB w i) fun x ↦
      sub_eq_zero.mp (by simpa only [quadForm_sub_mat] using hall x)
  let D : Matrix ι ι ℝ := coeffMatrix v - M
  let E : Matrix ι ι ℝ := Mᵀ * B + B * M
  have hD_cont : ∀ r : ι, Continuous fun y : ι → ℝ ↦ (D *ᵥ y) r := fun r ↦ by
    simpa only [Function.comp_def, ldeField_apply, Pi.zero_apply, add_zero] using
      (continuous_apply r).comp (contDiff_ldeField D 0 (n := 0)).continuous
  have hodd_on : ∀ x ∈ nonNullQuadric B, ∀ i : ι,
      quadForm B x * (D *ᵥ x) i + quadForm E x * x i = 0 := by
    intro x hx i
    have hne : quadForm B x ≠ 0 := (mem_nonNullQuadric_iff B x).mp hx
    have h := (heq_pos_neg x hx i).2
    change (D *ᵥ x) i = -(quadForm E x / quadForm B x) * x i at h
    rw [h]
    field_simp
    ring
  have hodd_all : ∀ x : ι → ℝ, ∀ i : ι, quadForm B x * (D *ᵥ x) i + quadForm E x * x i = 0 := by
    intro x i
    have hf : Continuous fun y : ι → ℝ ↦ quadForm B y * (D *ᵥ y) i + quadForm E y * y i :=
      ((contDiff_quadForm B (n := 0)).continuous.mul (hD_cont i)).add
        ((contDiff_quadForm E (n := 0)).continuous.mul (hcoord i))
    exact eq_zero_of_continuous_of_eq_zero_on_nonNullQuadric hB hBne hf
      (fun y hy ↦ hodd_on y hy i) x
  have hcross_all : ∀ x : ι → ℝ, ∀ j k : ι, (D *ᵥ x) j * x k = (D *ᵥ x) k * x j := by
    intro x j k
    have hf : Continuous fun y : ι → ℝ ↦ (D *ᵥ y) j * y k - (D *ᵥ y) k * y j :=
      ((hD_cont j).mul (hcoord k)).sub ((hD_cont k).mul (hcoord j))
    refine sub_eq_zero.mp (eq_zero_of_continuous_of_eq_zero_on_nonNullQuadric hB hBne hf ?_ x)
    intro y hy
    have hne : quadForm B y ≠ 0 := (mem_nonNullQuadric_iff B y).mp hy
    have hj := hodd_all y j
    have hk := hodd_all y k
    have h0 : quadForm B y * ((D *ᵥ y) j * y k - (D *ᵥ y) k * y j) = 0 := by
      linear_combination y k * hj - y j * hk
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hD_off : ∀ j k : ι, j ≠ k → D j k = 0 := by
    intro j k hjk
    have h := hcross_all (Pi.single k 1) j k
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hjk, mul_one, mul_zero] using h
  have hD_diag : ∀ j k : ι, D j j = D k k := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      rfl
    · have h := hcross_all (Pi.single j 1 + Pi.single k 1) j k
      have hkj : k ≠ j := Ne.symm hjk
      simpa only [Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.col_apply,
        Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hkj,
        add_zero, zero_add, hD_off j k hjk, hD_off k j hkj, mul_one] using h
  obtain ⟨z, hz⟩ := exists_quadForm_ne_zero_of_isSymm_ne_zero hB hBne
  have hnonempty : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hz (by simp [quadForm_def, dotProduct])
  obtain ⟨i₀⟩ := hnonempty
  let lam : ℝ := D i₀ i₀
  have hD_eq : D = lam • (1 : Matrix ι ι ℝ) := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact hD_diag j i₀
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne hjk, smul_eq_mul, mul_zero]
      exact hD_off j k hjk
  have hV_eq : coeffMatrix v = M + lam • 1 := eq_add_of_sub_eq' hD_eq
  have hEsymm : E.IsSymm := by
    rw [Matrix.IsSymm]
    simp only [E, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hB.eq,
      add_comm]
  have hquad_zero : ∀ x : ι → ℝ, quadForm (E + lam • B) x = 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      exact quadForm_zero_vec _
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      have h := hodd_all x i
      rw [hD_eq, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at h
      have hfac : quadForm (E + lam • B) x * x i = 0 := by
        rw [quadForm_add_mat, quadForm_smul_mat]
        linear_combination h
      exact (mul_eq_zero.mp hfac).resolve_right hi
  have hE_add_zero : E + lam • B = 0 :=
    eq_of_isSymm_of_quadForm_eq (hEsymm.add (hB.smul lam)) Matrix.isSymm_zero fun x ↦ by
      rw [hquad_zero x, quadForm_zero_mat]
  have hM_eq : Mᵀ * B + B * M = -(lam • B) := eq_neg_of_add_eq_zero_left hE_add_zero
  have hV_cond : (coeffMatrix v)ᵀ * B + B * coeffMatrix v = lam • B :=
    (transpose_mul_add_mul_eq_neg_smul_iff hV_eq).mp hM_eq
  refine ⟨lam, hV_eq, hM_eq, hV_cond, hA_eq, ?_, ?_⟩
  · intro i
    rw [hA_eq i, delRowCol_quadKernel]
  · intro i
    rw [hA_eq i, mulVec_single_quadKernel hB]

end ConverseTheorem

end Papers.arxiv_2206_03728
