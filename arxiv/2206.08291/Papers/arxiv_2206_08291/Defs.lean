module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youchan Kim, Pilsoo Shin, "A geometric
   result for composite materials with $C^{1,\gamma}$-boundaries", arXiv:2206.08291 (v1),
   https://arxiv.org/abs/2206.08291. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.ReifenbergFlat.DisjointNormals
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Definitions, Frame-Graph Geometry, and Composite $C^{1,\gamma}$-Domains

This module formalizes the foundational coordinate conventions, $C^{1,\gamma}$ graph norms on
tangential balls $B'_R \subset \mathbb{R}^{n-1}$, $(C^{1,\gamma}, R, \theta)$-domains, composite
$(C^{1,\gamma}, R, \theta)$-domains, exterior-closure complementation, component partitions
$U = W_0 \sqcup \cdots \sqcup W_K$, and explicit scale thresholds $R_1, R_2, R_3, R_4, R_0$ for
Kim and Shin (`arXiv:2206.08291v1`).

## Main declarations

* `Papers.arxiv_2206_08291.rowMulMat`, `Papers.arxiv_2206_08291.graphSurface`,
  `Papers.arxiv_2206_08291.graphSurfaceInBall`, `Papers.arxiv_2206_08291.rotatedGraphResidual`
* `Papers.arxiv_2206_08291.frameGraphUpper`, `Papers.arxiv_2206_08291.frameGraphLower`,
  `Papers.arxiv_2206_08291.frameGraphEq`
* `Papers.arxiv_2206_08291.tangentialGrad`, `Papers.arxiv_2206_08291.supNormOn`,
  `Papers.arxiv_2206_08291.gradSupNormOn`, `Papers.arxiv_2206_08291.normalGraphFactorNormOn`,
  `Papers.arxiv_2206_08291.gradHolderSeminormOn`, `Papers.arxiv_2206_08291.IsC1GammaOn`,
  `Papers.arxiv_2206_08291.c1GammaNormOn`
* `Papers.arxiv_2206_08291.IsC1GammaDomain`, `Papers.arxiv_2206_08291.IsC1GammaDomain.isOpen`,
  `Papers.arxiv_2206_08291.IsC1GammaDomain.compl_closure`
* `Papers.arxiv_2206_08291.IsCompositeC1GammaDomain`,
  `Papers.arxiv_2206_08291.compositeFamily`, `Papers.arxiv_2206_08291.compositeExtendedFamily`,
  `Papers.arxiv_2206_08291.compositeComponent`,
  `Papers.arxiv_2206_08291.pairwise_disjoint_compositeComponent`,
  `Papers.arxiv_2206_08291.iUnion_compositeComponent_eq`
* `Papers.arxiv_2206_08291.radiusR1`, `Papers.arxiv_2206_08291.radiusR2`,
  `Papers.arxiv_2206_08291.radiusR3`, `Papers.arxiv_2206_08291.radiusR4`,
  `Papers.arxiv_2206_08291.radiusR0`

## Source correspondence

* `arXiv:2206.08291v1`:
  * Definition 1.1 (Section 1, restated in Section 3): `IsC1GammaDomain`.
  * Definition 1.2 & Equations (1.1)–(1.2) (Section 1, restated in Section 3):
    `IsCompositeC1GammaDomain`, `compositeFamily`, `compositeExtendedFamily`,
    `compositeComponent`.
  * Remark 3.4 (Section 3): `IsC1GammaDomain.compl_closure`.
  * Lemma 3.9 (Section 3): `pairwise_disjoint_compositeComponent`,
    `iUnion_compositeComponent_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08291

open Metric Set Matrix EuclideanGeometry
open scoped InnerProductSpace BigOperators

/-! ### 1. Row-Vector Matrix Multiplication and Oriented Frame Graph Sets -/

section FrameGraphAlgebra

variable {n : ℕ}

/-- First standard basis vector `e₁ ∈ ℝⁿ` (`0` when `n = 0`). -/
def firstBasisVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ 1 else 0

theorem firstBasisVec_def (n : ℕ) :
    firstBasisVec n = if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ 1 else 0 := by
  rfl

@[simp, grind =]
theorem firstBasisVec_of_pos {n : ℕ} (hn : 0 < n) :
    firstBasisVec n = EuclideanSpace.single ⟨0, hn⟩ 1 := by
  simp [firstBasisVec_def, hn]

/-- Row-vector right multiplication `zO ∈ ℝⁿ` with `j`-th entry `∑ i, z_i O_{i j}`, unifying
`zO`, `y Oᵀ = (y · O₁, ..., y · Oₙ)`, and `∑_k x^k V_k` in the source paper. -/
def rowMulMat (z : EuclideanSpace ℝ (Fin n)) (O : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (z.ofLp ᵥ* O)

theorem rowMulMat_def (z : EuclideanSpace ℝ (Fin n)) (O : Matrix (Fin n) (Fin n) ℝ) :
    rowMulMat z O = WithLp.toLp 2 (z.ofLp ᵥ* O) := by
  rfl

@[simp, grind =]
theorem rowMulMat_apply (z : EuclideanSpace ℝ (Fin n)) (O : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) :
    rowMulMat z O j = ∑ i : Fin n, z i * O i j := by
  simp [rowMulMat_def, Matrix.vecMul, dotProduct]

@[simp, grind =]
theorem rowMulMat_zero (O : Matrix (Fin n) (Fin n) ℝ) :
    rowMulMat (0 : EuclideanSpace ℝ (Fin n)) O = 0 := by
  ext j; simp

@[simp, grind =]
theorem rowMulMat_one (z : EuclideanSpace ℝ (Fin n)) :
    rowMulMat z (1 : Matrix (Fin n) (Fin n) ℝ) = z := by
  ext j; simp [rowMulMat_def]

@[simp, grind =]
theorem rowMulMat_add (x y : EuclideanSpace ℝ (Fin n)) (O : Matrix (Fin n) (Fin n) ℝ) :
    rowMulMat (x + y) O = rowMulMat x O + rowMulMat y O := by
  ext j; simp [rowMulMat_def, Matrix.add_vecMul]

@[simp, grind =]
theorem rowMulMat_sub (x y : EuclideanSpace ℝ (Fin n)) (O : Matrix (Fin n) (Fin n) ℝ) :
    rowMulMat (x - y) O = rowMulMat x O - rowMulMat y O := by
  ext j; simp [rowMulMat_def, Matrix.sub_vecMul]

@[simp, grind =]
theorem rowMulMat_neg (x : EuclideanSpace ℝ (Fin n)) (O : Matrix (Fin n) (Fin n) ℝ) :
    rowMulMat (-x) O = -rowMulMat x O := by
  ext j; simp

@[simp, grind =]
theorem rowMulMat_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (O : Matrix (Fin n) (Fin n) ℝ) :
    rowMulMat (c • x) O = c • rowMulMat x O := by
  ext j; simp [rowMulMat_def, Matrix.smul_vecMul]

@[simp, grind =]
theorem rowMulMat_mul (z : EuclideanSpace ℝ (Fin n)) (A B : Matrix (Fin n) (Fin n) ℝ) :
    rowMulMat (rowMulMat z A) B = rowMulMat z (A * B) := by
  ext j; simp [rowMulMat_def, Matrix.vecMul_vecMul]

/-- `rowMulMat z Vᵀ` coincides with `toFrameCoords V 0 z = (z · V₁, ..., z · Vₙ)`. -/
theorem rowMulMat_transpose_eq_toFrameCoords (z : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin n) ℝ) :
    rowMulMat z Vᵀ = toFrameCoords V 0 z := by
  ext k
  simp [rowMulMat_apply, toFrameCoords_def, Matrix.mulVec, dotProduct, mul_comm]

/-- `rowMulMat x V` equals the row-frame linear combination `∑ k, x_k • V_k`. -/
theorem rowMulMat_eq_sum_frameVec (x : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin n) ℝ) :
    rowMulMat x V = ∑ k : Fin n, x k • frameVec V k := by
  ext j
  simp [rowMulMat_apply, frameVec_apply]

/-- Orthogonality preserves Euclidean norm under `rowMulMat`. -/
theorem norm_rowMulMat_of_mem_orthogonalGroup {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖rowMulMat z O‖ = ‖z‖ := by
  have hO' : Oᵀ * O = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hO
  have hOt : Oᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa using hO'
  have heq : rowMulMat z O = toFrameCoords Oᵀ 0 z := by
    simpa using rowMulMat_transpose_eq_toFrameCoords z Oᵀ
  rw [heq, norm_toFrameCoords_of_mem_orthogonalGroup hOt, sub_zero]

theorem rowMulMat_transpose_cancel_of_mem_orthogonalGroup {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    rowMulMat (rowMulMat z O) Oᵀ = z := by
  have h1 : O * Oᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hO
  rw [rowMulMat_mul, h1, rowMulMat_one]

theorem rowMulMat_cancel_transpose_of_mem_orthogonalGroup {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    rowMulMat (rowMulMat z Oᵀ) O = z := by
  have h1 : Oᵀ * O = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hO
  rw [rowMulMat_mul, h1, rowMulMat_one]

/-- Graph hypersurface `S = {(ψ(x'), x') | x' ∈ B'_ρ} ⊆ ℝⁿ`. -/
def graphSurface (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | tailCoords z ∈ ball 0 ρ ∧ headCoord z = ψ (tailCoords z)}

theorem graphSurface_def (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (ρ : ℝ) :
    graphSurface ψ ρ = {z | tailCoords z ∈ ball 0 ρ ∧ headCoord z = ψ (tailCoords z)} := by
  rfl

/-- Graph hypersurface truncated to the Euclidean ball `B_ρ`:
`S = {(ψ(x'), x') ∈ B_ρ | x' ∈ B'_ρ}`. -/
def graphSurfaceInBall (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  graphSurface ψ ρ ∩ ball 0 ρ

theorem graphSurfaceInBall_def (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (ρ : ℝ) :
    graphSurfaceInBall ψ ρ = graphSurface ψ ρ ∩ ball 0 ρ := by
  rfl

/-- Implicit rotated-graph residual `y · O₁ - ψ(y · O₂, ..., y · Oₙ) = (y Oᵀ)¹ - ψ((y Oᵀ)')`. -/
def rotatedGraphResidual (O : Matrix (Fin n) (Fin n) ℝ)
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  headCoord (rowMulMat y Oᵀ) - ψ (tailCoords (rowMulMat y Oᵀ))

theorem rotatedGraphResidual_def (O : Matrix (Fin n) (Fin n) ℝ)
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    rotatedGraphResidual O ψ y =
      headCoord (rowMulMat y Oᵀ) - ψ (tailCoords (rowMulMat y Oᵀ)) := by
  rfl

/-- Upper epigraph ball slice `{z ∈ B_R(y₀) | c_V¹(y₀, z) > ψ(c_V'(y₀, z))}` in frame `V`. -/
def frameGraphUpper (V : Matrix (Fin n) (Fin n) ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z ∈ ball y₀ R | ψ (tailCoords (toFrameCoords V y₀ z)) < headCoord (toFrameCoords V y₀ z)}

theorem frameGraphUpper_def (V : Matrix (Fin n) (Fin n) ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (R : ℝ) :
    frameGraphUpper V y₀ ψ R =
      {z ∈ ball y₀ R | ψ (tailCoords (toFrameCoords V y₀ z)) <
        headCoord (toFrameCoords V y₀ z)} := by
  rfl

/-- Lower subgraph ball slice `{z ∈ B_R(y₀) | c_V¹(y₀, z) < ψ(c_V'(y₀, z))}` in frame `V`. -/
def frameGraphLower (V : Matrix (Fin n) (Fin n) ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z ∈ ball y₀ R | headCoord (toFrameCoords V y₀ z) < ψ (tailCoords (toFrameCoords V y₀ z))}

theorem frameGraphLower_def (V : Matrix (Fin n) (Fin n) ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (R : ℝ) :
    frameGraphLower V y₀ ψ R =
      {z ∈ ball y₀ R | headCoord (toFrameCoords V y₀ z) <
        ψ (tailCoords (toFrameCoords V y₀ z))} := by
  rfl

/-- Zero-locus graph ball slice `{z ∈ B_R(y₀) | c_V¹(y₀, z) = ψ(c_V'(y₀, z))}` in frame `V`. -/
def frameGraphEq (V : Matrix (Fin n) (Fin n) ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z ∈ ball y₀ R | headCoord (toFrameCoords V y₀ z) = ψ (tailCoords (toFrameCoords V y₀ z))}

theorem frameGraphEq_def (V : Matrix (Fin n) (Fin n) ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (R : ℝ) :
    frameGraphEq V y₀ ψ R =
      {z ∈ ball y₀ R | headCoord (toFrameCoords V y₀ z) =
        ψ (tailCoords (toFrameCoords V y₀ z))} := by
  rfl

/-- Basis-expansion characterization of `frameGraphUpper V 0 ψ R` for `V ∈ O(n)`:
`{∑_k x^k V_k ∈ B_R | x¹ > ψ(x')}`. -/
theorem mem_frameGraphUpper_zero_iff_exists_rowMulMat {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (R : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    z ∈ frameGraphUpper V 0 ψ R ↔
      ∃ x : EuclideanSpace ℝ (Fin n),
        z = rowMulMat x V ∧ z ∈ ball 0 R ∧ ψ (tailCoords x) < headCoord x := by
  constructor
  · rintro ⟨hzB, hgt⟩
    refine ⟨toFrameCoords V 0 z, ?_, hzB, hgt⟩
    rw [← rowMulMat_transpose_eq_toFrameCoords,
      rowMulMat_cancel_transpose_of_mem_orthogonalGroup hV]
  · rintro ⟨x, rfl, hzB, hgt⟩
    refine ⟨hzB, ?_⟩
    rw [← rowMulMat_transpose_eq_toFrameCoords,
      rowMulMat_transpose_cancel_of_mem_orthogonalGroup hV]
    exact hgt

end FrameGraphAlgebra

/-! ### 2. Tangential Gradient and Guarded $C^{1,\gamma}$ Norms on Balls -/

section HolderCalculus

variable {m : ℕ}

/-- Euclidean Riesz gradient `D_{x'} φ(w') ∈ ℝᵐ` of `φ : ℝᵐ → ℝ`. -/
def tangentialGrad (φ : EuclideanSpace ℝ (Fin m) → ℝ) (w' : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (fderiv ℝ φ w')

theorem tangentialGrad_def (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (w' : EuclideanSpace ℝ (Fin m)) :
    tangentialGrad φ w' =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (fderiv ℝ φ w') := by
  rfl

@[simp]
theorem inner_tangentialGrad (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (w' v : EuclideanSpace ℝ (Fin m)) :
    ⟪tangentialGrad φ w', v⟫_ℝ = fderiv ℝ φ w' v := by
  rw [tangentialGrad_def, InnerProductSpace.toDual_symm_apply]

@[simp]
theorem norm_tangentialGrad (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (w' : EuclideanSpace ℝ (Fin m)) :
    ‖tangentialGrad φ w'‖ = ‖fderiv ℝ φ w'‖ :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.norm_map (fderiv ℝ φ w')

theorem norm_tangentialGrad_sub (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (w' z' : EuclideanSpace ℝ (Fin m)) :
    ‖tangentialGrad φ w' - tangentialGrad φ z'‖ = ‖fderiv ℝ φ w' - fderiv ℝ φ z'‖ := by
  rw [tangentialGrad_def, tangentialGrad_def, ← map_sub]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.norm_map _

@[simp]
theorem tangentialGrad_apply (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (w' : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    tangentialGrad φ w' i = fderiv ℝ φ w' (EuclideanSpace.single i 1) := by
  have h := inner_tangentialGrad φ w' (EuclideanSpace.single i 1)
  simpa [PiLp.inner_apply] using h

/-- Supremum norm `sup_{x ∈ s} ‖f(x)‖` on a subset `s` (`0` when `s = ∅`). -/
def supNormOn {α E : Type*} [Norm E] (f : α → E) (s : Set α) : ℝ :=
  sSup ((fun x ↦ ‖f x‖) '' s)

theorem supNormOn_def {α E : Type*} [Norm E] (f : α → E) (s : Set α) :
    supNormOn f s = sSup ((fun x ↦ ‖f x‖) '' s) := by
  rfl

/-- Gradient supremum norm `‖D_{x'} φ‖_{L^∞(s)}` on `s ⊆ ℝᵐ`. -/
def gradSupNormOn (φ : EuclideanSpace ℝ (Fin m) → ℝ) (s : Set (EuclideanSpace ℝ (Fin m))) :
    ℝ :=
  supNormOn (tangentialGrad φ) s

theorem gradSupNormOn_def (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    gradSupNormOn φ s = supNormOn (tangentialGrad φ) s := by
  rfl

/-- Graph normal-factor supremum `‖(-1, D_{x'} ψ)‖_{L^∞(s)} = sup_{x' ∈ s} √(1 + ‖Dψ(x')‖²)`. -/
def normalGraphFactorNormOn (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  sSup ((fun x' ↦ Real.sqrt (1 + ‖tangentialGrad ψ x'‖ ^ 2)) '' s)

theorem normalGraphFactorNormOn_def (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    normalGraphFactorNormOn ψ s =
      sSup ((fun x' ↦ Real.sqrt (1 + ‖tangentialGrad ψ x'‖ ^ 2)) '' s) := by
  rfl

/-- Gradient Hölder seminorm `[D_{x'} φ]_{C^γ(s)} = sup_{x ≠ y ∈ s} ‖Dφ(x) - Dφ(y)‖ / ‖x - y‖^γ`. -/
def gradHolderSeminormOn (γ : ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  sSup {q : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
    q = ‖tangentialGrad φ x - tangentialGrad φ y‖ / dist x y ^ γ}

theorem gradHolderSeminormOn_def (γ : ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    gradHolderSeminormOn γ φ s =
      sSup {q : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
        q = ‖tangentialGrad φ x - tangentialGrad φ y‖ / dist x y ^ γ} := by
  rfl

/-- Guarded $C^1$ predicate with bounded gradient on `s ⊆ ℝᵐ`, preventing `sSup` junk defaults. -/
def IsC1BoundedOn (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ContDiffOn ℝ 1 φ s ∧ ∃ M₁ ≥ 0, ∀ x ∈ s, ‖tangentialGrad φ x‖ ≤ M₁

theorem isC1BoundedOn_def (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    IsC1BoundedOn φ s ↔
      ContDiffOn ℝ 1 φ s ∧ ∃ M₁ ≥ 0, ∀ x ∈ s, ‖tangentialGrad φ x‖ ≤ M₁ :=
  Iff.rfl

/-- Guarded $C^{1,\gamma}$ regularity predicate on `s ⊆ ℝᵐ` ensuring `φ ∈ C¹(s)` together with
boundedness of `φ`, boundedness of `Dφ`, and finiteness of `[Dφ]_{C^γ(s)}`. -/
def IsC1GammaOn (γ : ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ContDiffOn ℝ 1 φ s ∧
    (∃ M₀ ≥ 0, ∀ x ∈ s, |φ x| ≤ M₀) ∧
    (∃ M₁ ≥ 0, ∀ x ∈ s, ‖tangentialGrad φ x‖ ≤ M₁) ∧
    (∃ H ≥ 0, ∀ x ∈ s, ∀ y ∈ s, ‖tangentialGrad φ x - tangentialGrad φ y‖ ≤ H * dist x y ^ γ)

theorem isC1GammaOn_def (γ : ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    IsC1GammaOn γ φ s ↔
      ContDiffOn ℝ 1 φ s ∧
        (∃ M₀ ≥ 0, ∀ x ∈ s, |φ x| ≤ M₀) ∧
        (∃ M₁ ≥ 0, ∀ x ∈ s, ‖tangentialGrad φ x‖ ≤ M₁) ∧
        (∃ H ≥ 0, ∀ x ∈ s, ∀ y ∈ s,
          ‖tangentialGrad φ x - tangentialGrad φ y‖ ≤ H * dist x y ^ γ) :=
  Iff.rfl

/-- Full $C^{1,\gamma}(s)$ norm `‖φ‖_{L^∞(s)} + ‖Dφ‖_{L^∞(s)} + [Dφ]_{C^γ(s)}`. -/
def c1GammaNormOn (γ : ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  supNormOn φ s + gradSupNormOn φ s + gradHolderSeminormOn γ φ s

theorem c1GammaNormOn_def (γ : ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    c1GammaNormOn γ φ s = supNormOn φ s + gradSupNormOn φ s + gradHolderSeminormOn γ φ s := by
  rfl

theorem supNormOn_nonneg {α E : Type*} [SeminormedAddCommGroup E] (f : α → E) (s : Set α) :
    0 ≤ supNormOn f s :=
  Real.sSup_nonneg fun _ ⟨x, _, h⟩ ↦ h ▸ norm_nonneg (f x)

theorem gradSupNormOn_nonneg (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    0 ≤ gradSupNormOn φ s :=
  supNormOn_nonneg _ _

theorem gradHolderSeminormOn_nonneg (γ : ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    0 ≤ gradHolderSeminormOn γ φ s := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, _, y, _, _, rfl⟩
  exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _)

theorem norm_le_supNormOn {α E : Type*} [SeminormedAddCommGroup E] {f : α → E} {s : Set α}
    (hbdd : ∃ M ≥ 0, ∀ x ∈ s, ‖f x‖ ≤ M) {x : α} (hx : x ∈ s) :
    ‖f x‖ ≤ supNormOn f s := by
  rcases hbdd with ⟨M, _, hM⟩
  exact le_csSup ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hM z hz⟩ ⟨x, hx, rfl⟩

theorem supNormOn_le_of_forall {α E : Type*} [SeminormedAddCommGroup E] {f : α → E} {s : Set α}
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ s, ‖f x‖ ≤ M) :
    supNormOn f s ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa [supNormOn_def] using hM0
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hM x hx

theorem norm_tangentialGrad_le_gradSupNormOn {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin m))}
    (hbdd : ∃ M₁ ≥ 0, ∀ x ∈ s, ‖tangentialGrad φ x‖ ≤ M₁) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ s) :
    ‖tangentialGrad φ x‖ ≤ gradSupNormOn φ s :=
  norm_le_supNormOn hbdd hx

theorem gradSupNormOn_le_of_forall {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin m))} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ s, ‖tangentialGrad φ x‖ ≤ M) :
    gradSupNormOn φ s ≤ M :=
  supNormOn_le_of_forall hM0 hM

theorem norm_tangentialGrad_sub_le_gradHolderSeminormOn {γ : ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {s : Set (EuclideanSpace ℝ (Fin m))}
    (hhld : ∃ H ≥ 0, ∀ x ∈ s, ∀ y ∈ s,
      ‖tangentialGrad φ x - tangentialGrad φ y‖ ≤ H * dist x y ^ γ)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ s) (hy : y ∈ s) :
    ‖tangentialGrad φ x - tangentialGrad φ y‖ ≤ gradHolderSeminormOn γ φ s * dist x y ^ γ := by
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, norm_zero, dist_self]
    exact mul_nonneg (gradHolderSeminormOn_nonneg γ φ s) (Real.rpow_nonneg le_rfl _)
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    have hdr : 0 < dist x y ^ γ := Real.rpow_pos_of_pos hd _
    rw [← div_le_iff₀ hdr]
    rcases hhld with ⟨H, _, hH⟩
    refine le_csSup ⟨H, ?_⟩ ⟨x, hx, y, hy, hxy, rfl⟩
    rintro _ ⟨u, hu, v, hv, huv, rfl⟩
    have hduv : 0 < dist u v ^ γ := Real.rpow_pos_of_pos (dist_pos.mpr huv) _
    exact (div_le_iff₀ hduv).mpr (hH u hu v hv)

theorem gradHolderSeminormOn_le_of_forall {γ : ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin m))} {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ x ∈ s, ∀ y ∈ s, ‖tangentialGrad φ x - tangentialGrad φ y‖ ≤ H * dist x y ^ γ) :
    gradHolderSeminormOn γ φ s ≤ H := by
  let Q : Set ℝ := {q : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
    q = ‖tangentialGrad φ x - tangentialGrad φ y‖ / dist x y ^ γ}
  change sSup Q ≤ H
  rcases Q.eq_empty_or_nonempty with hQ | hQ
  · rw [hQ, Real.sSup_empty]; exact hH0
  · refine csSup_le hQ ?_
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    have hdr : 0 < dist x y ^ γ := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
    exact (div_le_iff₀ hdr).mpr (hH x hx y hy)

theorem one_le_normalGraphFactorNormOn {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin m))} (hs : s.Nonempty)
    (hbdd : ∃ M₁ ≥ 0, ∀ x ∈ s, ‖tangentialGrad ψ x‖ ≤ M₁) :
    1 ≤ normalGraphFactorNormOn ψ s := by
  rcases hs with ⟨x₀, hx₀⟩
  rcases hbdd with ⟨M₁, hM₁0, hM₁⟩
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + ‖tangentialGrad ψ x₀‖ ^ 2) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖tangentialGrad ψ x₀‖ ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖tangentialGrad ψ x₀‖])
  refine h1.trans (le_csSup ⟨Real.sqrt (1 + M₁ ^ 2), ?_⟩ ⟨x₀, hx₀, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩
  exact Real.sqrt_le_sqrt (by nlinarith [hM₁ x hx, norm_nonneg (tangentialGrad ψ x), hM₁0])

theorem sqrt_one_add_norm_tangentialGrad_sq_le_normalGraphFactorNormOn
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} {s : Set (EuclideanSpace ℝ (Fin m))}
    (hbdd : ∃ M₁ ≥ 0, ∀ x ∈ s, ‖tangentialGrad ψ x‖ ≤ M₁)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ s) :
    Real.sqrt (1 + ‖tangentialGrad ψ x‖ ^ 2) ≤ normalGraphFactorNormOn ψ s := by
  rcases hbdd with ⟨M₁, hM₁0, hM₁⟩
  refine le_csSup ⟨Real.sqrt (1 + M₁ ^ 2), ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact Real.sqrt_le_sqrt (by nlinarith [hM₁ z hz, norm_nonneg (tangentialGrad ψ z), hM₁0])

theorem IsC1GammaOn.mono {γ : ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {s t : Set (EuclideanSpace ℝ (Fin m))} (h : IsC1GammaOn γ φ t) (hst : s ⊆ t) :
    IsC1GammaOn γ φ s := by
  rcases h with ⟨hc, ⟨M₀, hM₀, b0⟩, ⟨M₁, hM₁, b1⟩, ⟨H, hH, bh⟩⟩
  exact ⟨hc.mono hst, ⟨M₀, hM₀, fun x hx ↦ b0 x (hst hx)⟩,
    ⟨M₁, hM₁, fun x hx ↦ b1 x (hst hx)⟩,
    ⟨H, hH, fun x hx y hy ↦ bh x (hst hx) y (hst hy)⟩⟩

theorem IsC1GammaOn.c1GammaNormOn_mono {γ : ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {s t : Set (EuclideanSpace ℝ (Fin m))} (ht : IsC1GammaOn γ φ t) (hst : s ⊆ t) :
    c1GammaNormOn γ φ s ≤ c1GammaNormOn γ φ t := by
  rcases ht with ⟨_, h0, h1, hh⟩
  have hsup : supNormOn φ s ≤ supNormOn φ t :=
    supNormOn_le_of_forall (supNormOn_nonneg φ t) fun x hx ↦
      norm_le_supNormOn (by
        rcases h0 with ⟨M₀, hM₀, b0⟩
        exact ⟨M₀, hM₀, fun z hz ↦ by simpa [Real.norm_eq_abs] using b0 z hz⟩) (hst hx)
  have hgrad : gradSupNormOn φ s ≤ gradSupNormOn φ t :=
    gradSupNormOn_le_of_forall (gradSupNormOn_nonneg φ t) fun x hx ↦
      norm_tangentialGrad_le_gradSupNormOn h1 (hst hx)
  have hhld : gradHolderSeminormOn γ φ s ≤ gradHolderSeminormOn γ φ t :=
    gradHolderSeminormOn_le_of_forall (gradHolderSeminormOn_nonneg γ φ t) fun x hx y hy ↦
      norm_tangentialGrad_sub_le_gradHolderSeminormOn hh (hst hx) (hst hy)
  linarith [c1GammaNormOn_def γ φ s, c1GammaNormOn_def γ φ t]

theorem IsC1GammaOn.gradHolderSeminormOn_le_c1GammaNormOn {γ : ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {s : Set (EuclideanSpace ℝ (Fin m))} :
    gradHolderSeminormOn γ φ s ≤ c1GammaNormOn γ φ s := by
  linarith [c1GammaNormOn_def γ φ s, supNormOn_nonneg φ s, gradSupNormOn_nonneg φ s]

theorem IsC1GammaOn.gradSupNormOn_le_c1GammaNormOn {γ : ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {s : Set (EuclideanSpace ℝ (Fin m))} :
    gradSupNormOn φ s ≤ c1GammaNormOn γ φ s := by
  linarith [c1GammaNormOn_def γ φ s, supNormOn_nonneg φ s, gradHolderSeminormOn_nonneg γ φ s]

end HolderCalculus

/-! ### 3. $(C^{1,\gamma}, R, \theta)$-Domains, Openness, and Exterior Complementation -/

section C1GammaDomains

/-- **Definition 1.1 (`\label{intro_domain}`)**: for `2 ≤ n`, `U ⊆ ℝⁿ` is a
`(C^{1,γ}, R, θ)`-domain (`0 < γ ≤ 1`, `0 < R`, `0 ≤ θ`) if for every `y ∈ ℝⁿ` with
`B_R(y) ∩ ∂U ≠ ∅` there exist an oriented orthonormal frame `V ∈ SO(n)` and a
`C^{1,γ}(B'_R)` function `ψ : ℝⁿ⁻¹ → ℝ` with `‖ψ‖_{C^{1,γ}(B'_R)} ≤ θ` and
`U ∩ B_R(y) = {z ∈ B_R(y) | c_V¹(y, z) > ψ(c_V'(y, z))}`. -/
def IsC1GammaDomain (n : ℕ) (γ R θ : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  2 ≤ n ∧ γ ∈ Ioc 0 1 ∧ 0 < R ∧ 0 ≤ θ ∧
    ∀ y : EuclideanSpace ℝ (Fin n), (ball y R ∩ frontier U).Nonempty →
      ∃ V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
        ∃ ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
          IsC1GammaOn γ ψ (ball 0 R) ∧
          c1GammaNormOn γ ψ (ball 0 R) ≤ θ ∧
          U ∩ ball y R = frameGraphUpper V y ψ R

theorem isC1GammaDomain_def (n : ℕ) (γ R θ : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsC1GammaDomain n γ R θ U ↔
      2 ≤ n ∧ γ ∈ Ioc 0 1 ∧ 0 < R ∧ 0 ≤ θ ∧
        ∀ y : EuclideanSpace ℝ (Fin n), (ball y R ∩ frontier U).Nonempty →
          ∃ V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
            ∃ ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
              IsC1GammaOn γ ψ (ball 0 R) ∧
              c1GammaNormOn γ ψ (ball 0 R) ≤ θ ∧
              U ∩ ball y R = frameGraphUpper V y ψ R :=
  Iff.rfl

/-- Openness of `frameGraphUpper V y₀ ψ R` when `ψ` is continuous on `B'_R` and `V ∈ O(n)`. -/
theorem isOpen_frameGraphUpper {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ}
    (hψ : ContinuousOn ψ (ball 0 R)) :
    IsOpen (frameGraphUpper V y₀ ψ R) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hzB, hgt⟩
  have htail_mem :
      tailCoords (toFrameCoords V y₀ z) ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
    rw [mem_ball_zero_iff]
    exact (norm_tailCoords_le _).trans_lt
      ((norm_toFrameCoords_of_mem_orthogonalGroup hV y₀ z).trans_lt
        (by simpa [mem_ball, dist_eq_norm] using hzB))
  have hcont_tail : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      tailCoords (toFrameCoords V y₀ x) :=
    (continuous_tailCoords n).comp (continuous_toFrameCoords V y₀)
  have hcont_head : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      headCoord (toFrameCoords V y₀ x) :=
    (continuous_headCoord n).comp (continuous_toFrameCoords V y₀)
  have hψ_at : ContinuousAt ψ (tailCoords (toFrameCoords V y₀ z)) :=
    hψ.continuousAt (isOpen_ball.mem_nhds htail_mem)
  have hcomp_at : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦
      ψ (tailCoords (toFrameCoords V y₀ x))) z :=
    ContinuousAt.comp (g := ψ) (f := fun x ↦ tailCoords (toFrameCoords V y₀ x))
      hψ_at hcont_tail.continuousAt
  have hdiff_at : ContinuousAt
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        headCoord (toFrameCoords V y₀ x) - ψ (tailCoords (toFrameCoords V y₀ x))) z :=
    hcont_head.continuousAt.sub hcomp_at
  have hpos : 0 < headCoord (toFrameCoords V y₀ z) - ψ (tailCoords (toFrameCoords V y₀ z)) :=
    sub_pos.mpr hgt
  filter_upwards [isOpen_ball.mem_nhds hzB, hdiff_at.eventually (lt_mem_nhds hpos)] with x hxB hxp
  exact ⟨hxB, sub_pos.mp hxp⟩

/-- Every `(C^{1,γ}, R, θ)`-domain is automatically open in `ℝⁿ`. -/
theorem IsC1GammaDomain.isOpen {n : ℕ} {γ R θ : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsC1GammaDomain n γ R θ U) :
    IsOpen U := by
  rcases hU with ⟨_, _, hR, _, hchart⟩
  rw [isOpen_iff_mem_nhds]
  intro y hy
  by_cases hyfr : y ∈ frontier U
  · have hne : (ball y R ∩ frontier U).Nonempty := ⟨y, mem_ball_self hR, hyfr⟩
    obtain ⟨V, hV, ψ, hψ, _, heq⟩ := hchart y hne
    have hopen : IsOpen (U ∩ ball y R) := by
      rw [heq]
      exact isOpen_frameGraphUpper hV.1 y hψ.1.continuousOn
    have hy_in : y ∈ interior U :=
      interior_maximal inter_subset_left hopen ⟨hy, mem_ball_self hR⟩
    exact False.elim (hyfr.2 hy_in)
  · have hy_cl : y ∈ closure U := subset_closure hy
    have hy_int : y ∈ interior U := by
      by_contra hni
      exact hyfr ⟨hy_cl, hni⟩
    exact mem_interior_iff_mem_nhds.mp hy_int

/-- Downward scale monotonicity of `IsC1GammaDomain`: if `0 < R' ≤ R`, every
`(C^{1,γ}, R, θ)`-domain is also a `(C^{1,γ}, R', θ)`-domain. -/
theorem IsC1GammaDomain.mono_radius {n : ℕ} {γ R R' θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsC1GammaDomain n γ R θ U)
    (hR'0 : 0 < R') (hR' : R' ≤ R) :
    IsC1GammaDomain n γ R' θ U := by
  rcases hU with ⟨hn, hγ, _, hθ, hchart⟩
  refine ⟨hn, hγ, hR'0, hθ, fun y hne ↦ ?_⟩
  have hneR : (ball y R ∩ frontier U).Nonempty :=
    hne.mono (inter_subset_inter_left _ (ball_subset_ball hR'))
  obtain ⟨V, hV, ψ, hψ, hnorm, heq⟩ := hchart y hneR
  refine ⟨V, hV, ψ, hψ.mono (ball_subset_ball hR'),
    (hψ.c1GammaNormOn_mono (ball_subset_ball hR')).trans hnorm, ?_⟩
  ext z
  constructor
  · rintro ⟨hzU, hzB'⟩
    have hzR : z ∈ U ∩ ball y R := ⟨hzU, ball_subset_ball hR' hzB'⟩
    rw [heq] at hzR
    exact ⟨hzB', hzR.2⟩
  · rintro ⟨hzB', hgt⟩
    have hzR : z ∈ frameGraphUpper V y ψ R := ⟨ball_subset_ball hR' hzB', hgt⟩
    rw [← heq] at hzR
    exact ⟨hzR.1, hzB'⟩

/-- Upward norm-bound monotonicity of `IsC1GammaDomain`. -/
theorem IsC1GammaDomain.mono_theta {n : ℕ} {γ R θ θ' : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsC1GammaDomain n γ R θ U) (hθ' : θ ≤ θ') :
    IsC1GammaDomain n γ R θ' U := by
  rcases hU with ⟨hn, hγ, hR, hθ, hchart⟩
  refine ⟨hn, hγ, hR, hθ.trans hθ', fun y hne ↦ ?_⟩
  obtain ⟨V, hV, ψ, hψ, hnorm, heq⟩ := hchart y hne
  exact ⟨V, hV, ψ, hψ, hnorm.trans hθ', heq⟩

/-- Translation invariance of `IsC1GammaDomain`. -/
theorem IsC1GammaDomain.image_add_left {n : ℕ} {γ R θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsC1GammaDomain n γ R θ U)
    (v₀ : EuclideanSpace ℝ (Fin n)) :
    IsC1GammaDomain n γ R θ ((v₀ + ·) '' U) := by
  rcases hU with ⟨hn, hγ, hR, hθ, hchart⟩
  refine ⟨hn, hγ, hR, hθ, fun y ⟨p, hpB, hpF⟩ ↦ ?_⟩
  have hfr_eq : frontier ((v₀ + ·) '' U) = (v₀ + ·) '' frontier U :=
    ((Homeomorph.addLeft v₀).image_frontier U).symm
  rw [hfr_eq] at hpF
  rcases hpF with ⟨q, hqF, rfl⟩
  have hqB : q ∈ ball (y - v₀) R := by
    rw [mem_ball, dist_eq_norm] at hpB ⊢
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hpB
  obtain ⟨V, hV, ψ, hψ, hnorm, heq⟩ := hchart (y - v₀) ⟨q, hqB, hqF⟩
  refine ⟨V, hV, ψ, hψ, hnorm, ?_⟩
  ext z
  have hcoord : toFrameCoords V y z = toFrameCoords V (y - v₀) (z - v₀) := by
    ext k; simp [toFrameCoords_apply, sub_sub_sub_cancel_right]
  constructor
  · rintro ⟨⟨u, huU, rfl⟩, hzB⟩
    have huB : u ∈ ball (y - v₀) R := by
      rw [mem_ball, dist_eq_norm] at hzB ⊢
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hzB
    have huG : u ∈ frameGraphUpper V (y - v₀) ψ R := by
      rw [← heq]; exact ⟨huU, huB⟩
    refine ⟨hzB, ?_⟩
    simpa [hcoord] using huG.2
  · rintro ⟨hzB, hgt⟩
    have hz_sub_B : z - v₀ ∈ ball (y - v₀) R := by
      rw [mem_ball, dist_eq_norm] at hzB ⊢
      simpa [sub_sub_sub_cancel_right] using hzB
    have hzG : z - v₀ ∈ frameGraphUpper V (y - v₀) ψ R := ⟨hz_sub_B, by simpa [hcoord] using hgt⟩
    rw [← heq] at hzG
    exact ⟨⟨z - v₀, hzG.1, add_sub_cancel _ _⟩, hzB⟩

/-- Oriented orthogonal transformation invariance of `IsC1GammaDomain`: if `U` is a
`(C^{1,γ}, R, θ)`-domain and `B ∈ SO(n)`, then `{rowMulMat x B | x ∈ U}` is also a
`(C^{1,γ}, R, θ)`-domain. -/
theorem IsC1GammaDomain.image_rowMulMat {n : ℕ} {γ R θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsC1GammaDomain n γ R θ U)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    IsC1GammaDomain n γ R θ ((fun x ↦ rowMulMat x B) '' U) := by
  rcases hU with ⟨hn, hγ, hR, hθ, hchart⟩
  have hBO : B ∈ Matrix.orthogonalGroup (Fin n) ℝ := hB.1
  let eIso : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ rowMulMat x B
      invFun := fun y ↦ rowMulMat y Bᵀ
      left_inv := rowMulMat_transpose_cancel_of_mem_orthogonalGroup hBO
      right_inv := rowMulMat_cancel_transpose_of_mem_orthogonalGroup hBO
      isometry_toFun := fun x₁ x₂ ↦ by
        simp only [edist_dist, dist_eq_norm, ← rowMulMat_sub,
          norm_rowMulMat_of_mem_orthogonalGroup hBO] }
  refine ⟨hn, hγ, hR, hθ, fun y ⟨p, hpB, hpF⟩ ↦ ?_⟩
  have hfr_eq : frontier (eIso '' U) = eIso '' frontier U :=
    (eIso.toHomeomorph.image_frontier U).symm
  change p ∈ frontier (eIso '' U) at hpF
  rw [hfr_eq] at hpF
  rcases hpF with ⟨q, hqF, rfl⟩
  let y₀ := eIso.symm y
  have hqB : q ∈ ball y₀ R := by
    rw [mem_ball] at hpB ⊢
    calc
      dist q y₀ = dist (eIso q) (eIso y₀) := (eIso.dist_eq q y₀).symm
      _ = dist (eIso q) y := by simp [y₀]
      _ < R := hpB
  obtain ⟨V, hV, ψ, hψ, hnorm, heq⟩ := hchart y₀ ⟨q, hqB, hqF⟩
  have hVB_mem : V * B ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := Submonoid.mul_mem _ hV hB
  refine ⟨V * B, hVB_mem, ψ, hψ, hnorm, ?_⟩
  have hcoord : ∀ z : EuclideanSpace ℝ (Fin n),
      toFrameCoords (V * B) y z = toFrameCoords V y₀ (eIso.symm z) := by
    intro z
    ext k
    rw [toFrameCoords_def, toFrameCoords_def]
    change ((V * B) *ᵥ (z - y).ofLp) k = (V *ᵥ (rowMulMat z Bᵀ - rowMulMat y Bᵀ).ofLp) k
    rw [← rowMulMat_sub, rowMulMat_def, ← Matrix.mulVec_mulVec]
    congr 2
    ext j
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  ext z
  constructor
  · rintro ⟨⟨u, huU, rfl⟩, hzB⟩
    have huB : u ∈ ball y₀ R := by
      rw [mem_ball] at hzB ⊢
      have heu : eIso u = rowMulMat u B := rfl
      calc
        dist u y₀ = dist (eIso u) (eIso y₀) := (eIso.dist_eq u y₀).symm
        _ = dist (rowMulMat u B) y := by
          rw [heu, eIso.apply_symm_apply]
        _ < R := hzB
    have huG : u ∈ frameGraphUpper V y₀ ψ R := by
      rw [← heq]; exact ⟨huU, huB⟩
    refine ⟨hzB, ?_⟩
    have hsym : eIso.symm (rowMulMat u B) = u := eIso.symm_apply_apply u
    simpa [hcoord (rowMulMat u B), hsym] using huG.2
  · rintro ⟨hzB, hgt⟩
    have hsymB : eIso.symm z ∈ ball y₀ R := by
      rw [mem_ball] at hzB ⊢
      simpa [y₀] using eIso.symm.dist_eq z y ▸ hzB
    have hzG : eIso.symm z ∈ frameGraphUpper V y₀ ψ R :=
      ⟨hsymB, by simpa [hcoord z] using hgt⟩
    rw [← heq] at hzG
    exact ⟨⟨eIso.symm z, hzG.1, eIso.apply_symm_apply z⟩, hzB⟩

/-- Orientation-preserving reflection matrix `diag(-1, -1, 1, ..., 1) ∈ SO(n)` for `2 ≤ n`. -/
private def flipFirstTwoMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 ∨ i.1 = 1 then -1 else 1

private lemma flipFirstTwoMat_mem_specialOrthogonalGroup {n : ℕ} (hn : 2 ≤ n) :
    flipFirstTwoMat n ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    simp only [flipFirstTwoMat, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      by_cases h01 : i.1 = 0 ∨ i.1 = 1 <;> simp [h01]
    · simp [h]
  · rw [flipFirstTwoMat, Matrix.det_diagonal]
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := fun h ↦ by
      have := congrArg Fin.val h
      dsimp [i0, i1] at this
      omega
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase (Finset.univ.erase i0) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
    have hrest : ∀ j ∈ (Finset.univ.erase i0).erase i1,
        (if j.1 = 0 ∨ j.1 = 1 then (-1 : ℝ) else 1) = 1 := by
      intro j hj
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have h0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have h1 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
      simp [h0, h1]
    rw [Finset.prod_eq_one hrest]
    simp [i0, i1]

/-- Tangential first-coordinate reflection `(x'₀, x'₁, ...) ↦ (-x'₀, x'₁, ...)` on `ℝⁿ⁻¹`. -/
private def reflectTailFirst {m : ℕ} :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  { toLinearMap :=
      { toFun := fun x' ↦ WithLp.toLp 2 fun i : Fin m ↦ if i.1 = 0 then -x' i else x' i
        map_add' := fun x y ↦ by ext i; simp; split_ifs <;> ring
        map_smul' := fun c x ↦ by ext i; simp }
    invFun := fun x' ↦ WithLp.toLp 2 fun i : Fin m ↦ if i.1 = 0 then -x' i else x' i
    left_inv := fun x' ↦ by ext i; simp; split_ifs <;> ring
    right_inv := fun x' ↦ by ext i; simp; split_ifs <;> ring
    norm_map' := fun x' ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if i.1 = 0 then -x' i else x' i) ^ 2 = (x' i) ^ 2
      split_ifs <;> ring }

/-- **Remark 3.4 (`main.tex:1732-1734`)**: if `U` is a `(C^{1,γ}, R, θ)`-domain, then its
exterior `(closure U)ᶜ = ℝⁿ \ Ū` is also a `(C^{1,γ}, R, θ)`-domain. -/
theorem IsC1GammaDomain.compl_closure {n : ℕ} {γ R θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsC1GammaDomain n γ R θ U) :
    IsC1GammaDomain n γ R θ (closure U)ᶜ := by
  have hU_open : IsOpen U := hU.isOpen
  rcases hU with ⟨hn, hγ, hR, hθ, hchart⟩
  refine ⟨hn, hγ, hR, hθ, fun y hne ↦ ?_⟩
  have hfr_sub : frontier (closure U)ᶜ ⊆ frontier U := by
    rw [frontier_compl]
    exact frontier_closure_subset
  obtain ⟨V, hV, ψ, hψ, hnorm, heq⟩ := hchart y (hne.mono (inter_subset_inter_right _ hfr_sub))
  let J := flipFirstTwoMat n
  have hJ : J ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    flipFirstTwoMat_mem_specialOrthogonalGroup hn
  let W := J * V
  have hW : W ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := Submonoid.mul_mem _ hJ hV
  let σ : EuclideanSpace ℝ (Fin (n - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) := reflectTailFirst
  let ψ' : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun x' ↦ -ψ (σ x')
  have hσ_ball : ∀ x' : EuclideanSpace ℝ (Fin (n - 1)), σ x' ∈ ball 0 R ↔ x' ∈ ball 0 R := by
    intro x'
    simp [σ.norm_map]
  have hnorm_comp_σ : ∀ L : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ,
      ‖L.comp σ.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖L‖ := by
    intro L
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v ↦ ?_
      simpa [σ.norm_map] using L.le_opNorm (σ v)
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      have h1 := (L.comp σ.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (σ.symm v)
      simpa [σ.symm.norm_map] using h1
  have hgrad_ψ' : ∀ w' : EuclideanSpace ℝ (Fin (n - 1)),
      ‖tangentialGrad ψ' w'‖ = ‖tangentialGrad ψ (σ w')‖ := by
    intro w'
    rw [norm_tangentialGrad, norm_tangentialGrad]
    have hcomp : ψ' = (-ψ) ∘ σ.toContinuousLinearEquiv := rfl
    rw [hcomp, σ.toContinuousLinearEquiv.comp_right_fderiv, fderiv_neg,
      ContinuousLinearMap.neg_comp, norm_neg]
    exact hnorm_comp_σ (fderiv ℝ ψ (σ w'))
  have hsub_ψ' : ∀ w' z' : EuclideanSpace ℝ (Fin (n - 1)),
      ‖tangentialGrad ψ' w' - tangentialGrad ψ' z'‖ =
        ‖tangentialGrad ψ (σ w') - tangentialGrad ψ (σ z')‖ := by
    intro w' z'
    rw [norm_tangentialGrad_sub, norm_tangentialGrad_sub]
    have hcomp : ψ' = (-ψ) ∘ σ.toContinuousLinearEquiv := rfl
    rw [hcomp, σ.toContinuousLinearEquiv.comp_right_fderiv,
      σ.toContinuousLinearEquiv.comp_right_fderiv, fderiv_neg, fderiv_neg]
    have heqL : (-fderiv ℝ ψ (σ.toContinuousLinearEquiv w')).comp
          σ.toContinuousLinearEquiv.toContinuousLinearMap -
        (-fderiv ℝ ψ (σ.toContinuousLinearEquiv z')).comp
          σ.toContinuousLinearEquiv.toContinuousLinearMap =
        -(fderiv ℝ ψ (σ w') - fderiv ℝ ψ (σ z')).comp
          σ.toContinuousLinearEquiv.toContinuousLinearMap := by
      ext v; simp [sub_eq_add_neg, add_comm]
    calc
      ‖(-fderiv ℝ ψ (σ.toContinuousLinearEquiv w')).comp
            σ.toContinuousLinearEquiv.toContinuousLinearMap -
          (-fderiv ℝ ψ (σ.toContinuousLinearEquiv z')).comp
            σ.toContinuousLinearEquiv.toContinuousLinearMap‖
          = ‖-(fderiv ℝ ψ (σ w') - fderiv ℝ ψ (σ z')).comp
              σ.toContinuousLinearEquiv.toContinuousLinearMap‖ := by rw [heqL]
      _ = ‖(fderiv ℝ ψ (σ w') - fderiv ℝ ψ (σ z')).comp
            σ.toContinuousLinearEquiv.toContinuousLinearMap‖ := norm_neg _
      _ = ‖fderiv ℝ ψ (σ w') - fderiv ℝ ψ (σ z')‖ := hnorm_comp_σ _
  have hψ'_c1g : IsC1GammaOn γ ψ' (ball 0 R) := by
    rcases hψ with ⟨hc, ⟨M₀, hM₀, b0⟩, ⟨M₁, hM₁, b1⟩, ⟨H, hH, bh⟩⟩
    have hcomp_cd : ContDiffOn ℝ 1 (fun x ↦ ψ (σ x)) (ball 0 R) :=
      hc.comp (σ.contDiff (n := 1)).contDiffOn (fun x hx ↦ (hσ_ball x).mpr hx)
    refine ⟨hcomp_cd.neg,
      ⟨M₀, hM₀, fun x hx ↦ by simpa [ψ'] using b0 (σ x) ((hσ_ball x).mpr hx)⟩,
      ⟨M₁, hM₁, fun x hx ↦ by rw [hgrad_ψ']; exact b1 (σ x) ((hσ_ball x).mpr hx)⟩,
      ⟨H, hH, fun x hx y hy ↦ ?_⟩⟩
    rw [hsub_ψ']
    have hd : dist (σ x) (σ y) = dist x y := σ.isometry.dist_eq x y
    simpa [hd] using bh (σ x) ((hσ_ball x).mpr hx) (σ y) ((hσ_ball y).mpr hy)
  have hψ'_norm : c1GammaNormOn γ ψ' (ball 0 R) ≤ θ := by
    rcases hψ with ⟨_, h0, h1, hh⟩
    have hs0 : supNormOn ψ' (ball 0 R) ≤ supNormOn ψ (ball 0 R) :=
      supNormOn_le_of_forall (supNormOn_nonneg ψ (ball 0 R)) fun x hx ↦ by
        have hx' : σ x ∈ ball 0 R := (hσ_ball x).mpr hx
        have hbdd : ∃ M₀ ≥ 0, ∀ z ∈ ball 0 R, ‖ψ z‖ ≤ M₀ := by
          rcases h0 with ⟨M₀, hM₀, b0⟩
          exact ⟨M₀, hM₀, fun z hz ↦ by simpa [Real.norm_eq_abs] using b0 z hz⟩
        have hb := norm_le_supNormOn hbdd hx'
        simpa [ψ'] using hb
    have hs1 : gradSupNormOn ψ' (ball 0 R) ≤ gradSupNormOn ψ (ball 0 R) :=
      gradSupNormOn_le_of_forall (gradSupNormOn_nonneg ψ (ball 0 R)) fun x hx ↦ by
        rw [hgrad_ψ']
        exact norm_tangentialGrad_le_gradSupNormOn h1 ((hσ_ball x).mpr hx)
    have hsh : gradHolderSeminormOn γ ψ' (ball 0 R) ≤ gradHolderSeminormOn γ ψ (ball 0 R) :=
      gradHolderSeminormOn_le_of_forall (gradHolderSeminormOn_nonneg γ ψ (ball 0 R))
        fun x hx y hy ↦ by
          rw [hsub_ψ']
          have hd : dist (σ x) (σ y) = dist x y := σ.isometry.dist_eq x y
          simpa [hd] using norm_tangentialGrad_sub_le_gradHolderSeminormOn hh
            ((hσ_ball x).mpr hx) ((hσ_ball y).mpr hy)
    linarith [c1GammaNormOn_def γ ψ' (ball 0 R), c1GammaNormOn_def γ ψ (ball 0 R), hnorm]
  -- Relate `toFrameCoords W y z` to `toFrameCoords V y z`.
  have hW_apply : ∀ (z : EuclideanSpace ℝ (Fin n)) (k : Fin n),
      toFrameCoords W y z k =
        (if k.1 = 0 ∨ k.1 = 1 then -1 else 1) * toFrameCoords V y z k := by
    intro z k
    simp only [toFrameCoords_def, W, J, flipFirstTwoMat]
    change ((Matrix.diagonal (fun i : Fin n ↦ if i.1 = 0 ∨ i.1 = 1 then (-1 : ℝ) else 1) * V) *ᵥ
      (z - y).ofLp) k =
      (if k.1 = 0 ∨ k.1 = 1 then -1 else 1) * (V *ᵥ (z - y).ofLp) k
    rw [← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec_diagonal]
  have hhead_W : ∀ z : EuclideanSpace ℝ (Fin n),
      headCoord (toFrameCoords W y z) = -headCoord (toFrameCoords V y z) := by
    intro z
    have hn0 : 0 < n := by omega
    rw [headCoord_apply_of_pos hn0, headCoord_apply_of_pos hn0, hW_apply]
    simp
  have htail_W : ∀ z : EuclideanSpace ℝ (Fin n),
      σ (tailCoords (toFrameCoords W y z)) = tailCoords (toFrameCoords V y z) := by
    intro z
    ext i
    change (if i.1 = 0 then -tailCoords (toFrameCoords W y z) i
      else tailCoords (toFrameCoords W y z) i) = tailCoords (toFrameCoords V y z) i
    rw [tailCoords_apply, tailCoords_apply, hW_apply]
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · simp [hi0]
  -- Identify `(closure U)ᶜ ∩ ball y R` with `frameGraphLower V y ψ R = frameGraphUpper W y ψ' R`.
  refine ⟨W, hW, ψ', hψ'_c1g, hψ'_norm, ?_⟩
  ext z
  constructor
  · rintro ⟨hz_ncl, hzB⟩
    refine ⟨hzB, ?_⟩
    rw [hhead_W]
    change -ψ (σ (tailCoords (toFrameCoords W y z))) < -headCoord (toFrameCoords V y z)
    rw [htail_W, neg_lt_neg_iff]
    by_contra! hle
    rcases lt_or_eq_of_le hle with hgt | heq_c
    · have hzU : z ∈ U ∩ ball y R := by rw [heq]; exact ⟨hzB, hgt⟩
      exact hz_ncl (subset_closure hzU.1)
    · -- Approximate `z` inside `ball y R` along `+frameFirstVec V` to show `z ∈ closure U`.
      have hVO : V ∈ Matrix.orthogonalGroup (Fin n) ℝ := hV.1
      have hn0 : 0 < n := by omega
      let v₁ := frameFirstVec V
      have hv₁_norm : ‖v₁‖ = 1 := norm_frameFirstVec_of_mem_orthogonalGroup hVO hn0
      have hz_cl : z ∈ closure U := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hd_lt : ‖z - y‖ < R := by simpa [mem_ball, dist_eq_norm] using hzB
        let η : ℝ := min (ε / 2) ((R - ‖z - y‖) / 2)
        have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos (sub_pos.mpr hd_lt))
        let z' := z + η • v₁
        have hsub : z' - y = (z - y) + η • v₁ := by dsimp [z']; abel
        have hz'_B : z' ∈ ball y R := by
          rw [mem_ball, dist_eq_norm, hsub]
          calc
            ‖(z - y) + η • v₁‖ ≤ ‖z - y‖ + ‖η • v₁‖ := norm_add_le _ _
            _ = ‖z - y‖ + η := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos, hv₁_norm, mul_one]
            _ ≤ ‖z - y‖ + (R - ‖z - y‖) / 2 := add_le_add_right (min_le_right _ _) _
            _ < R := by linarith
        have hz'_head : headCoord (toFrameCoords V y z') = headCoord (toFrameCoords V y z) + η := by
          rw [headCoord_toFrameCoords, headCoord_toFrameCoords, hsub, inner_add_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hv₁_norm]
          ring
        have hz'_tail : tailCoords (toFrameCoords V y z') = tailCoords (toFrameCoords V y z) := by
          ext i
          rw [tailCoords_toFrameCoords_apply, tailCoords_toFrameCoords_apply, hsub, inner_add_left,
            real_inner_smul_left]
          have horth : ⟪v₁, frameVec V ⟨i.1 + 1, by omega⟩⟫_ℝ = 0 := by
            rw [show v₁ = frameVec V ⟨0, hn0⟩ from frameFirstVec_of_pos hn0 V]
            exact inner_frameVec_eq_zero_of_ne hVO
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          rw [horth, mul_zero, add_zero]
        have hz'_U : z' ∈ U ∩ ball y R := by
          rw [heq]
          refine ⟨hz'_B, ?_⟩
          rw [hz'_tail, hz'_head, ← heq_c]
          linarith
        refine ⟨z', hz'_U.1, ?_⟩
        rw [dist_eq_norm]
        have hdiff : z - z' = -(η • v₁) := by simp [z']
        rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos, hv₁_norm, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      exact hz_ncl hz_cl
  · rintro ⟨hzB, hgt⟩
    refine ⟨?_, hzB⟩
    rw [hhead_W] at hgt
    change -ψ (σ (tailCoords (toFrameCoords W y z))) < -headCoord (toFrameCoords V y z) at hgt
    rw [htail_W, neg_lt_neg_iff] at hgt
    have hlow_open : IsOpen (frameGraphLower V y ψ R) := by
      have hVO : V ∈ Matrix.orthogonalGroup (Fin n) ℝ := hV.1
      rw [isOpen_iff_mem_nhds]
      rintro w ⟨hwB, hwlt⟩
      have htail_mem : tailCoords (toFrameCoords V y w) ∈
          ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
        rw [mem_ball_zero_iff]
        exact (norm_tailCoords_le _).trans_lt
          ((norm_toFrameCoords_of_mem_orthogonalGroup hVO y w).trans_lt
            (by simpa [mem_ball, dist_eq_norm] using hwB))
      have hcont_tail : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
          tailCoords (toFrameCoords V y x) :=
        (continuous_tailCoords n).comp (continuous_toFrameCoords V y)
      have hcont_head : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
          headCoord (toFrameCoords V y x) :=
        (continuous_headCoord n).comp (continuous_toFrameCoords V y)
      have hψ_at : ContinuousAt ψ (tailCoords (toFrameCoords V y w)) :=
        hψ.1.continuousOn.continuousAt (isOpen_ball.mem_nhds htail_mem)
      have hcomp_at : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦
          ψ (tailCoords (toFrameCoords V y x))) w :=
        ContinuousAt.comp (g := ψ) (f := fun x ↦ tailCoords (toFrameCoords V y x))
          hψ_at hcont_tail.continuousAt
      have hdiff_at : ContinuousAt
          (fun x : EuclideanSpace ℝ (Fin n) ↦
            ψ (tailCoords (toFrameCoords V y x)) - headCoord (toFrameCoords V y x)) w :=
        hcomp_at.sub hcont_head.continuousAt
      filter_upwards [isOpen_ball.mem_nhds hwB,
        hdiff_at.eventually (lt_mem_nhds (sub_pos.mpr hwlt))] with x hxB hxp
      exact ⟨hxB, sub_pos.mp hxp⟩
    have hdisj : Disjoint (frameGraphLower V y ψ R) U := by
      rw [Set.disjoint_left]
      intro w hwL hwU
      have hwG : w ∈ frameGraphUpper V y ψ R := by
        rw [← heq]; exact ⟨hwU, hwL.1⟩
      exact lt_asymm hwL.2 hwG.2
    intro hz_cl
    rcases Metric.isOpen_iff.mp hlow_open z ⟨hzB, hgt⟩ with ⟨ε, hε, hsub⟩
    obtain ⟨q, hqU, hqd⟩ := Metric.mem_closure_iff.mp hz_cl ε hε
    have hqB : q ∈ ball z ε := by simpa [dist_comm] using hqd
    exact Set.disjoint_left.mp hdisj (hsub hqB) hqU

end C1GammaDomains

/-! ### 4. Composite $(C^{1,\gamma}, R, \theta)$-Domains and Component Partition (`JJJ1000`) -/

section CompositeDomains

/-- Indexed family `S = (U₀ := U, U₁, ..., U_K)` of a composite domain on `Fin (K + 1)`. -/
def compositeFamily {n K : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) :
    Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n)) :=
  Fin.cases U U_sub

theorem compositeFamily_def {n K : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) :
    compositeFamily U U_sub = Fin.cases U U_sub := by
  rfl

@[simp]
theorem compositeFamily_zero {n K : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) :
    compositeFamily U U_sub 0 = U := by
  rfl

@[simp]
theorem compositeFamily_succ {n K : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) (k : Fin K) :
    compositeFamily U U_sub k.succ = U_sub k := by
  rfl

/-- Extended family `(U₀ := U, U₁, ..., U_K, U_{K+1} := ∅)` on `Fin (K + 2)`. -/
def compositeExtendedFamily {n K : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) :
    Fin (K + 2) → Set (EuclideanSpace ℝ (Fin n)) :=
  Fin.snoc (compositeFamily U U_sub) ∅

theorem compositeExtendedFamily_def {n K : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) :
    compositeExtendedFamily U U_sub = Fin.snoc (compositeFamily U U_sub) ∅ := by
  rfl

@[simp]
theorem compositeExtendedFamily_castSucc {n K : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) (j : Fin (K + 1)) :
    compositeExtendedFamily U U_sub j.castSucc = compositeFamily U U_sub j :=
  Fin.snoc_castSucc _ _ _

@[simp]
theorem compositeExtendedFamily_last {n K : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) :
    compositeExtendedFamily U U_sub (Fin.last (K + 1)) = ∅ :=
  Fin.snoc_last _ _

/-- **Definition 1.2 (`\label{intro_composite domain}`, `\label{HHH6500}`)**: `U ⊆ ℝⁿ` is a
composite `(C^{1,γ}, R, θ)`-domain with subdomains `U₁, ..., U_K ⊆ U` if each `U_j` (`0 ≤ j ≤ K`,
`U₀ := U`) is a `(C^{1,γ}, R, θ)`-domain and for every `i ≠ j` in `{0, ..., K}`, either
`U_i ⊂ U_j`, `U_j ⊂ U_i`, or `U_i ∩ U_j = ∅`. -/
def IsCompositeC1GammaDomain (n : ℕ) (γ R θ : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    {K : ℕ} (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ i : Fin (K + 1), IsC1GammaDomain n γ R θ (compositeFamily U U_sub i)) ∧
    (∀ k : Fin K, U_sub k ⊆ U) ∧
    (∀ i j : Fin (K + 1), i ≠ j →
      compositeFamily U U_sub i ⊂ compositeFamily U U_sub j ∨
        compositeFamily U U_sub j ⊂ compositeFamily U U_sub i ∨
        compositeFamily U U_sub i ∩ compositeFamily U U_sub j = ∅)

theorem isCompositeC1GammaDomain_def (n : ℕ) (γ R θ : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) {K : ℕ}
    (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) :
    IsCompositeC1GammaDomain n γ R θ U U_sub ↔
      (∀ i : Fin (K + 1), IsC1GammaDomain n γ R θ (compositeFamily U U_sub i)) ∧
        (∀ k : Fin K, U_sub k ⊆ U) ∧
        (∀ i j : Fin (K + 1), i ≠ j →
          compositeFamily U U_sub i ⊂ compositeFamily U U_sub j ∨
            compositeFamily U U_sub j ⊂ compositeFamily U U_sub i ∨
            compositeFamily U U_sub i ∩ compositeFamily U U_sub j = ∅) :=
  Iff.rfl

/-- Individual material component `W_j = U_j \ ⋃_{U_i ⊂ U_j} U_i` (`\label{intro_W_{j}}`). -/
def compositeComponent {n K : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) (j : Fin (K + 1)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  compositeFamily U U_sub j \
    ⋃ (i : Fin (K + 1)) (_ : compositeFamily U U_sub i ⊂ compositeFamily U U_sub j),
      compositeFamily U U_sub i

theorem compositeComponent_def {n K : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) (j : Fin (K + 1)) :
    compositeComponent U U_sub j =
      compositeFamily U U_sub j \
        ⋃ (i : Fin (K + 1)) (_ : compositeFamily U U_sub i ⊂ compositeFamily U U_sub j),
          compositeFamily U U_sub i := by
  rfl

theorem compositeComponent_subset_family {n K : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) (j : Fin (K + 1)) :
    compositeComponent U U_sub j ⊆ compositeFamily U U_sub j :=
  Set.sdiff_subset

theorem compositeFamily_subset_top {n K : ℕ} {γ R θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompositeC1GammaDomain n γ R θ U U_sub) (j : Fin (K + 1)) :
    compositeFamily U U_sub j ⊆ U := by
  refine Fin.cases ?_ (fun k ↦ hcomp.2.1 k) j
  exact Subset.rfl

/-- Set-level trichotomy for members of `S = {U₀, ..., U_K, ∅}`: any two overlapping members of
`compositeExtendedFamily U U_sub` satisfy `A ⊆ B` or `B ⊆ A`. -/
theorem IsCompositeC1GammaDomain.subset_or_subset_of_inter_nonempty {n K : ℕ} {γ R θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompositeC1GammaDomain n γ R θ U U_sub)
    {a b : Fin (K + 2)}
    (hne : (compositeExtendedFamily U U_sub a ∩ compositeExtendedFamily U U_sub b).Nonempty) :
    compositeExtendedFamily U U_sub a ⊆ compositeExtendedFamily U U_sub b ∨
      compositeExtendedFamily U U_sub b ⊆ compositeExtendedFamily U U_sub a := by
  induction a using Fin.lastCases with
  | last =>
    simp at hne
  | cast i =>
    induction b using Fin.lastCases with
    | last =>
      simp at hne
    | cast j =>
      simp only [compositeExtendedFamily_castSucc] at hne ⊢
      by_cases hij : i = j
      · subst hij; exact Or.inl Subset.rfl
      · rcases hcomp.2.2 i j hij with h1 | h2 | hdisj
        · exact Or.inl h1.subset
        · exact Or.inr h2.subset
        · exact False.elim (hne.ne_empty hdisj)

/-- **Lemma 3.9, Part 1 (`\label{JJJ1000}`)**: the components `W₀, ..., W_K` of a composite
`(C^{1,γ}, R, θ)`-domain are pairwise disjoint. -/
theorem pairwise_disjoint_compositeComponent {n K : ℕ} {γ R θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompositeC1GammaDomain n γ R θ U U_sub) :
    Pairwise fun i j ↦ Disjoint (compositeComponent U U_sub i) (compositeComponent U U_sub j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro y hyi hyj
  rcases hcomp.2.2 i j hij with hsub | hsup | hdisj
  · exact hyj.2 (mem_iUnion₂.mpr ⟨i, hsub, hyi.1⟩)
  · exact hyi.2 (mem_iUnion₂.mpr ⟨j, hsup, hyj.1⟩)
  · have : y ∈ compositeFamily U U_sub i ∩ compositeFamily U U_sub j := ⟨hyi.1, hyj.1⟩
    rw [hdisj] at this
    exact this

/-- **Lemma 3.9, Part 2 (`\label{JJJ1200}`)**: the components `W₀, ..., W_K` partition `U`:
`U = ⋃ j, W_j`. -/
theorem iUnion_compositeComponent_eq {n K : ℕ} {γ R θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompositeC1GammaDomain n γ R θ U U_sub) :
    (⋃ j : Fin (K + 1), compositeComponent U U_sub j) = U := by
  ext y
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hyW⟩
    exact compositeFamily_subset_top hcomp j hyW.1
  · intro hyU
    classical
    let A : Finset (Fin (K + 1)) :=
      Finset.univ.filter fun i ↦ y ∈ compositeFamily U U_sub i
    have hA_ne : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyU⟩⟩
    -- Choose an element `k ∈ A` minimizing `(A.filter (fun i ↦ U_i ⊂ U_k)).card`.
    obtain ⟨k, hkA, hkmin⟩ := A.exists_min_image
      (fun k ↦ (A.filter fun i ↦ compositeFamily U U_sub i ⊂ compositeFamily U U_sub k).card)
      hA_ne
    refine mem_iUnion.mpr ⟨k, (Finset.mem_filter.mp hkA).2, ?_⟩
    intro hy_union
    rcases mem_iUnion₂.mp hy_union with ⟨j, hjk, hyj⟩
    have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj⟩
    have hssub : (A.filter fun i ↦ compositeFamily U U_sub i ⊂ compositeFamily U U_sub j) ⊂
        (A.filter fun i ↦ compositeFamily U U_sub i ⊂ compositeFamily U U_sub k) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨j, Finset.mem_filter.mpr ⟨hjA, hjk⟩,
          fun hj_in ↦ (Finset.mem_filter.mp hj_in).2.ne rfl⟩
      · intro i hi
        have hi' := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hi'.1, hi'.2.trans hjk⟩
    exact Nat.not_lt.mpr (hkmin j hjA) (Finset.card_lt_card hssub)

end CompositeDomains

/-! ### 5. Explicit Scale Thresholds $R_1, R_2, R_3, R_4, R_0$ -/

section ScaleThresholds

/-- Auxiliary dimensionless smallness factor for `radiusR1`. -/
def etaR1 (n : ℕ) (θ τ : ℝ) : ℝ :=
  min 1 (min (1 / (4 * ((n : ℝ) + 1) * (max θ 0 + 1)))
    (min (max τ 0) 1 / (36 * ((n : ℝ) + 1) * (max θ 0 + 1))))

theorem etaR1_def (n : ℕ) (θ τ : ℝ) :
    etaR1 n θ τ =
      min 1 (min (1 / (4 * ((n : ℝ) + 1) * (max θ 0 + 1)))
        (min (max τ 0) 1 / (36 * ((n : ℝ) + 1) * (max θ 0 + 1)))) := by
  rfl

/-- Scale threshold `R₁(n, γ, θ, τ) ∈ (0, 1]` from Lemma 3.5 (`\label{CTS8000}`). -/
def radiusR1 (n : ℕ) (γ θ τ : ℝ) : ℝ :=
  (1 / 16) * etaR1 n θ τ ^ (1 / γ)

theorem radiusR1_def (n : ℕ) (γ θ τ : ℝ) :
    radiusR1 n γ θ τ = (1 / 16) * etaR1 n θ τ ^ (1 / γ) := by
  rfl

/-- Auxiliary dimensionless smallness factor for `radiusR2`. -/
def etaR2 (n : ℕ) (θ δ : ℝ) : ℝ :=
  min (etaR1 n θ 2) (max δ 0 / (72 * ((n : ℝ) + 1) * (max θ 0 + 1)))

theorem etaR2_def (n : ℕ) (θ δ : ℝ) :
    etaR2 n θ δ =
      min (etaR1 n θ 2) (max δ 0 / (72 * ((n : ℝ) + 1) * (max θ 0 + 1))) := by
  rfl

/-- Scale threshold `R₂(n, γ, θ, δ) ∈ (0, R₁(n, γ, θ, 2)]` from Lemma 3.6 (`\label{GGG1000}`). -/
def radiusR2 (n : ℕ) (γ θ δ : ℝ) : ℝ :=
  (1 / 16) * etaR2 n θ δ ^ (1 / γ)

theorem radiusR2_def (n : ℕ) (γ θ δ : ℝ) :
    radiusR2 n γ θ δ = (1 / 16) * etaR2 n θ δ ^ (1 / γ) := by
  rfl

/-- Scale threshold `R₃(n, γ, θ) = R₂(n, γ, θ, δ₁(n)) / 10` from Lemma 3.6 (`\label{GGG1000}`). -/
def radiusR3 (n : ℕ) (γ θ : ℝ) : ℝ :=
  radiusR2 n γ θ (reifDeltaOne n) / 10

theorem radiusR3_def (n : ℕ) (γ θ : ℝ) :
    radiusR3 n γ θ = radiusR2 n γ θ (reifDeltaOne n) / 10 := by
  rfl

/-- Scale threshold `R₄(n, γ, θ, τ) ∈ (0, min(R₁, R₃)]` from Lemma 3.7 (`\label{HHH1000}`). -/
def radiusR4 (n : ℕ) (γ θ τ : ℝ) : ℝ :=
  min (min (radiusR1 n γ θ τ) (radiusR3 n γ θ))
    (min (radiusR2 n γ θ (min (reifDeltaOne n) ((max τ 0 / (16 * ((n : ℝ) + 1))) ^ 4)) / 10)
      (radiusR1 n γ θ (τ / (8 * ((n : ℝ) + 1))) / 8))

theorem radiusR4_def (n : ℕ) (γ θ τ : ℝ) :
    radiusR4 n γ θ τ =
      min (min (radiusR1 n γ θ τ) (radiusR3 n γ θ))
        (min (radiusR2 n γ θ (min (reifDeltaOne n) ((max τ 0 / (16 * ((n : ℝ) + 1))) ^ 4)) / 10)
          (radiusR1 n γ θ (τ / (8 * ((n : ℝ) + 1))) / 8)) := by
  rfl

/-- Headline threshold `R₀(n, γ, θ, τ) := R₄(n, γ, θ, τ) ∈ (0, 1]` for Theorems 1.3 and 1.4. -/
def radiusR0 (n : ℕ) (γ θ τ : ℝ) : ℝ :=
  radiusR4 n γ θ τ

theorem radiusR0_def (n : ℕ) (γ θ τ : ℝ) :
    radiusR0 n γ θ τ = radiusR4 n γ θ τ := by
  rfl

theorem etaR1_pos (n : ℕ) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ) : 0 < etaR1 n θ τ := by
  unfold etaR1
  have h1 : 0 < (n : ℝ) + 1 := by positivity
  have h2 : 0 < max θ 0 + 1 := by positivity
  have h3 : 0 < min (max τ 0) 1 := lt_min (lt_max_of_lt_left hτ) zero_lt_one
  positivity

theorem etaR1_le_one (n : ℕ) (θ τ : ℝ) : etaR1 n θ τ ≤ 1 :=
  min_le_left _ _

theorem radiusR1_pos (n : ℕ) (γ θ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    0 < radiusR1 n γ θ τ := by
  rw [radiusR1_def]
  have heta := etaR1_pos n θ hτ
  positivity

theorem radiusR1_le_one (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    radiusR1 n γ θ τ ≤ 1 := by
  rw [radiusR1_def]
  have heta0 : 0 ≤ etaR1 n θ τ := (etaR1_pos n θ hτ).le
  have hrpow : etaR1 n θ τ ^ (1 / γ) ≤ 1 :=
    Real.rpow_le_one heta0 (etaR1_le_one n θ τ) (by positivity)
  linarith

theorem sixteen_mul_rpow_le_etaR1 {n : ℕ} {γ θ τ R : ℝ} (hγ : 0 < γ) (hτ : 0 < τ)
    (hR0 : 0 < R) (hR : R ≤ radiusR1 n γ θ τ) :
    (16 * R) ^ γ ≤ etaR1 n θ τ := by
  have h16 : 16 * R ≤ etaR1 n θ τ ^ (1 / γ) := by
    rw [radiusR1_def] at hR; linarith
  calc
    (16 * R) ^ γ ≤ (etaR1 n θ τ ^ (1 / γ)) ^ γ :=
      Real.rpow_le_rpow (by positivity) h16 hγ.le
    _ = etaR1 n θ τ := by
      rw [← Real.rpow_mul (etaR1_pos n θ hτ).le, one_div_mul_cancel hγ.ne', Real.rpow_one]

theorem radiusR2_pos (n : ℕ) (γ θ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < radiusR2 n γ θ δ := by
  rw [radiusR2_def]
  have heta : 0 < etaR2 n θ δ := by
    unfold etaR2
    refine lt_min (etaR1_pos n θ (by norm_num)) ?_
    have h1 : 0 < (n : ℝ) + 1 := by positivity
    have h2 : 0 < max θ 0 + 1 := by positivity
    have h3 : 0 < max δ 0 := lt_max_of_lt_left hδ
    positivity
  positivity

theorem radiusR2_le_radiusR1_two (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    radiusR2 n γ θ δ ≤ radiusR1 n γ θ 2 := by
  rw [radiusR2_def, radiusR1_def]
  have heta2_pos : 0 < etaR2 n θ δ := by
    unfold etaR2
    refine lt_min (etaR1_pos n θ (by norm_num)) ?_
    have h3 : 0 < max δ 0 := lt_max_of_lt_left hδ
    positivity
  have hle : etaR2 n θ δ ≤ etaR1 n θ 2 := min_le_left _ _
  have hrp : etaR2 n θ δ ^ (1 / γ) ≤ etaR1 n θ 2 ^ (1 / γ) :=
    Real.rpow_le_rpow heta2_pos.le hle (by positivity)
  linarith

theorem sixteen_mul_rpow_le_etaR2 {n : ℕ} {γ θ δ R : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hR0 : 0 < R) (hR : R ≤ radiusR2 n γ θ δ) :
    (16 * R) ^ γ ≤ etaR2 n θ δ := by
  have heta2_pos : 0 < etaR2 n θ δ := by
    unfold etaR2
    refine lt_min (etaR1_pos n θ (by norm_num)) ?_
    have h3 : 0 < max δ 0 := lt_max_of_lt_left hδ
    positivity
  have h16 : 16 * R ≤ etaR2 n θ δ ^ (1 / γ) := by
    rw [radiusR2_def] at hR; linarith
  calc
    (16 * R) ^ γ ≤ (etaR2 n θ δ ^ (1 / γ)) ^ γ :=
      Real.rpow_le_rpow (by positivity) h16 hγ.le
    _ = etaR2 n θ δ := by
      rw [← Real.rpow_mul heta2_pos.le, one_div_mul_cancel hγ.ne', Real.rpow_one]

theorem radiusR3_pos (n : ℕ) (γ θ : ℝ) :
    0 < radiusR3 n γ θ := by
  rw [radiusR3_def]
  exact div_pos (radiusR2_pos n γ θ (reifDeltaOne_pos n)) (by norm_num)

theorem radiusR3_le_one (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (θ : ℝ) :
    radiusR3 n γ θ ≤ 1 := by
  rw [radiusR3_def]
  have h1 := radiusR2_le_radiusR1_two n hγ θ (reifDeltaOne_pos n)
  have h2 := radiusR1_le_one n hγ θ (by norm_num : (0 : ℝ) < 2)
  linarith

theorem radiusR4_pos (n : ℕ) (γ θ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    0 < radiusR4 n γ θ τ := by
  rw [radiusR4_def]
  have hδ : 0 < min (reifDeltaOne n) ((max τ 0 / (16 * ((n : ℝ) + 1))) ^ 4) := by
    refine lt_min (reifDeltaOne_pos n) ?_
    have h1 : 0 < max τ 0 := lt_max_of_lt_left hτ
    positivity
  refine lt_min (lt_min (radiusR1_pos n γ θ hτ) (radiusR3_pos n γ θ))
    (lt_min (div_pos (radiusR2_pos n γ θ hδ) (by norm_num))
      (div_pos (radiusR1_pos n γ θ (by positivity)) (by norm_num)))

theorem radiusR4_le_min (n : ℕ) (γ θ τ : ℝ) :
    radiusR4 n γ θ τ ≤ min (radiusR1 n γ θ τ) (radiusR3 n γ θ) :=
  min_le_left _ _

theorem radiusR4_le_one (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    radiusR4 n γ θ τ ≤ 1 :=
  (radiusR4_le_min n γ θ τ).trans ((min_le_left _ _).trans (radiusR1_le_one n hγ θ hτ))

theorem radiusR0_mem_Ioc (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    radiusR0 n γ θ τ ∈ Ioc 0 1 :=
  ⟨radiusR4_pos n γ θ hτ, radiusR4_le_one n hγ θ hτ⟩

end ScaleThresholds

end Papers.arxiv_2206_08291
