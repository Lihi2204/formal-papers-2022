module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Firas Laakom, Jenni Raitoharju, Nikolaos
   Passalis, Alexandros Iosifidis, Moncef Gabbouj, "Non-Linear Spectral Dimensionality Reduction
   Under Uncertainty", arXiv:2202.04678 (v1), https://arxiv.org/abs/2202.04678. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Matrix.Basic

import PaperLib.Combinatorics.SpectralGraph.LaplacianZero
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Weighted Graph Laplacians, Graph Embedding Criteria, and Generalized Eigenvalue Stationarity

Formalizes the weighted graph degree and Laplacian matrices, the Section II linear and kernel
Graph Embedding (GE) quadratic criteria (`\eqref{equ41}`, `\eqref{Eq:CriterionGElinear}`,
`\eqref{Eq:CriterionGEkernel}`), and generalized eigenvalue stationarity, positivity, and
existence (`\eqref{Eq:EigGElinear}`, `\eqref{Eq:EigGEkernel}`, and line 741) for
`arXiv:2202.04678v1`.

## Main declarations

- `weightedDegMatrix`, `weightedLapMatrix`: weighted graph degree and Laplacian matrices
  `L = D - W` backed by `Matrix.outWeight` and `Matrix.outLaplacian`, with symmetry, positive
  semidefiniteness, quadratic-form identity `\eqref{equ41}`, `graphPreserving_isMinOn_iff_quadForm`,
  and bridge to `SimpleGraph.lapMatrix`.
- `kernelQuadObjective`, `kernelNormQuad`, `linearGEObjective`, `linearGE_criterion_eq`,
  `kernelGE_criterion_eq`: Section II linear and kernel GE quadratic criteria
  `\eqref{Eq:CriterionGElinear}` and `\eqref{Eq:CriterionGEkernel}`.
- `IsGenEigenvec`, `IsGenEigenMatrix`, `isGenEigenMatrix_iff_mul_eq_mul_diagonal`,
  `isPencilEigenbasis_iff_isGenEigenMatrix`, `isGenEigenvec_rayleigh_eq`,
  `isGenEigenMatrix_trace_rayleigh_eq`, `trace_transpose_mul_mul_eq_sum`,
  `isMinOn_quadForm_imp_isGenEigenvec`, `isMinOn_quadForm_imp_isGenEigenvec_min_eigenvalue`,
  `isMinOn_quadForm_of_isGenEigenvec_posSemidef`, `isMinOn_quadForm_iff_isGenEigenvec_posSemidef`,
  `isMinOn_trace_quadForm_of_isGenEigenBasis`, `exists_isMinOn_quadForm_of_posDef`,
  `exists_isMinOn_trace_quadForm_of_posDef`, `isMinOn_linearGE_*`, `exists_isMinOn_*_of_posDef`,
  `isMinOn_kernelQuadObjective_*`, `isMinOn_kernelNorm_*`: generalized eigenvalue stationarity,
  sufficiency, equivalence, positive-definiteness existence, and $d \ge 1$ trace minimization
  `\eqref{Eq:EigGElinear}` and `\eqref{Eq:EigGEkernel}`.

## Source correspondence

`my_bib.tex` (`arXiv:2202.04678v1`):
- Section II (`\eqref{equ41}`, lines 636–643): `weightedDegMatrix`, `weightedLapMatrix`,
  `weightedLapMatrix_adjMatrix_eq`, `sum_ne_sq_mul_eq_two_mul_dotProduct_lapMatrix`,
  `posSemidef_weightedLapMatrix`, `graphPreserving_isMinOn_iff_quadForm`.
- Section II Linear & Kernel GE (`\eqref{Eq:CriterionGElinear}`, `\eqref{Eq:EigGElinear}`,
  `\eqref{Eq:CriterionGEkernel}`, `\eqref{Eq:EigGEkernel}`, lines 645–668) and Section III.B
  (`line 741`): `linearGEObjective`, `linearGE_criterion_eq`, `kernelQuadObjective`,
  `kernelNormQuad`, `kernelGE_criterion_eq`, `IsGenEigenvec`, `IsGenEigenMatrix`,
  `isGenEigenMatrix_iff_mul_eq_mul_diagonal`, `isPencilEigenbasis_iff_isGenEigenMatrix`,
  `isMinOn_quadForm_*`, `isMinOn_trace_quadForm_of_isGenEigenBasis`,
  `exists_isMinOn_quadForm_of_posDef`, `exists_isMinOn_trace_quadForm_of_posDef`,
  `isMinOn_linearGE_*`, `exists_isMinOn_linearGE_of_posDef`,
  `exists_isMinOn_trace_linearGE_of_posDef`, `isMinOn_kernelQuadObjective_*`,
  `exists_isMinOn_kernelQuadObjective_of_posDef`, `isMinOn_trace_kernelQuad_of_isGenEigenBasis`,
  `exists_isMinOn_trace_kernelQuad_of_posDef`, `isMinOn_kernelNorm_*`,
  `exists_isMinOn_kernelNorm_of_posDef`, `isMinOn_trace_kernelNorm_of_isGenEigenBasis`,
  `exists_isMinOn_trace_kernelNorm_of_posDef`.
-/

public section

namespace Papers.arxiv_2202_04678

open Matrix Real
open scoped BigOperators

section WeightedLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Degree matrix $\mathbf{D} = \mathrm{diag}(\mathbf{W}\mathbf{1})$ of a graph weight matrix
$\mathbf{W}$, backed by `Matrix.outWeight`. -/
abbrev weightedDegMatrix (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (Matrix.outWeight W)

/-- Unfolding lemma for `weightedDegMatrix`. -/
lemma weightedDegMatrix_def (W : Matrix V V ℝ) :
    weightedDegMatrix W = Matrix.diagonal (Matrix.outWeight W) :=
  rfl

/-- Graph Laplacian $\mathbf{L} = \mathbf{D} - \mathbf{W}$ of a graph weight matrix
$\mathbf{W}$, backed by `Matrix.outLaplacian`. -/
abbrev weightedLapMatrix (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.outLaplacian W

/-- Unfolding lemma for `weightedLapMatrix`. -/
lemma weightedLapMatrix_def (W : Matrix V V ℝ) :
    weightedLapMatrix W = Matrix.outLaplacian W :=
  rfl

/-- Symmetry of the weighted graph Laplacian when `W` is symmetric. -/
lemma weightedLapMatrix_isSymm {W : Matrix V V ℝ} (hW : W.IsSymm) :
    (weightedLapMatrix W).IsSymm :=
  (Matrix.isSymm_outLaplacian_iff W).mpr hW

/-- Bridge to Mathlib's `SimpleGraph.lapMatrix`: for the adjacency matrix `G.adjMatrix ℝ`,
`weightedLapMatrix (G.adjMatrix ℝ) = G.lapMatrix ℝ`. -/
lemma weightedLapMatrix_adjMatrix_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedLapMatrix (G.adjMatrix ℝ) = G.lapMatrix ℝ :=
  SimpleGraph.outLaplacian_adjMatrix G

/-- Quadratic-form identity for symmetric weight matrices (`\eqref{equ41}`):
$\sum_{i \ne j} (y_i - y_j)^2 W_{ij} = 2\, \mathbf{y}^T \mathbf{L} \mathbf{y}$. -/
lemma sum_ne_sq_mul_eq_two_mul_dotProduct_lapMatrix {W : Matrix V V ℝ} (hW : W.IsSymm)
    (y : V → ℝ) :
    (∑ i : V, ∑ j : V, if i = j then 0 else (y i - y j) ^ 2 * W i j) =
      2 * dotProduct y ((weightedLapMatrix W).mulVec y) := by
  have hdir := Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hW.isWeightBalanced y
  have hdiag : (∑ i : V, ∑ j : V, if i = j then 0 else (y i - y j) ^ 2 * W i j) =
      ∑ i : V, ∑ j : V, W i j * (y i - y j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · subst hij; simp
    · ring
  rw [hdiag, weightedLapMatrix_def, hdir]
  ring

/-- A symmetric nonnegative weight matrix has a positive semidefinite Laplacian matrix. -/
lemma posSemidef_weightedLapMatrix {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hnn : ∀ i j, 0 ≤ W i j) : (weightedLapMatrix W).PosSemidef := by
  rw [weightedLapMatrix_def, ← Matrix.symOutLaplacian_eq_of_isSymm hW]
  exact Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced hnn hW.isWeightBalanced

/-- **Section II Graph Preserving Criterion (`\eqref{equ41}`)**: for any symmetric weight matrix
`W`, constraint matrix `B`, and constant `m`, minimizing the pairwise graph preserving objective
$\sum_{i \ne j} (y_i - y_j)^2 W_{ij}$ over $\{\mathbf{y} \mid \mathbf{y}^T \mathbf{B} \mathbf{y}
= m\}$ is equivalent to minimizing the Laplacian quadratic form $\mathbf{y}^T \mathbf{L}
\mathbf{y}$ over the same constraint set. -/
theorem graphPreserving_isMinOn_iff_quadForm {W : Matrix V V ℝ} (hW : W.IsSymm)
    (B : Matrix V V ℝ) (m : ℝ) (y : V → ℝ) :
    IsMinOn (fun z : V → ℝ ↦ ∑ i : V, ∑ j : V, if i = j then 0 else (z i - z j) ^ 2 * W i j)
        {z : V → ℝ | dotProduct z (B.mulVec z) = m} y ↔
      IsMinOn (fun z : V → ℝ ↦ dotProduct z ((weightedLapMatrix W).mulVec z))
        {z : V → ℝ | dotProduct z (B.mulVec z) = m} y := by
  constructor <;> intro h z hz
  · have hle : (∑ i : V, ∑ j : V, if i = j then 0 else (y i - y j) ^ 2 * W i j) ≤
        ∑ i : V, ∑ j : V, if i = j then 0 else (z i - z j) ^ 2 * W i j := h hz
    rw [sum_ne_sq_mul_eq_two_mul_dotProduct_lapMatrix hW y,
      sum_ne_sq_mul_eq_two_mul_dotProduct_lapMatrix hW z] at hle
    change dotProduct y ((weightedLapMatrix W).mulVec y) ≤
      dotProduct z ((weightedLapMatrix W).mulVec z)
    linarith
  · have hle : dotProduct y ((weightedLapMatrix W).mulVec y) ≤
        dotProduct z ((weightedLapMatrix W).mulVec z) := h hz
    change (∑ i : V, ∑ j : V, if i = j then 0 else (y i - y j) ^ 2 * W i j) ≤
      ∑ i : V, ∑ j : V, if i = j then 0 else (z i - z j) ^ 2 * W i j
    rw [sum_ne_sq_mul_eq_two_mul_dotProduct_lapMatrix hW y,
      sum_ne_sq_mul_eq_two_mul_dotProduct_lapMatrix hW z]
    linarith

end WeightedLaplacian

section GraphEmbeddingCriteria

/-- Matrix quadratic objective $\boldsymbol{\alpha}^T \mathbf{K} \mathbf{L} \mathbf{K}^T
\boldsymbol{\alpha}$. -/
def kernelQuadObjective {N : ℕ} (K L : Matrix (Fin N) (Fin N) ℝ) (α : Fin N → ℝ) : ℝ :=
  dotProduct α ((K * L * Kᵀ).mulVec α)

/-- Unfolding lemma for `kernelQuadObjective`. -/
lemma kernelQuadObjective_def {N : ℕ} (K L : Matrix (Fin N) (Fin N) ℝ) (α : Fin N → ℝ) :
    kernelQuadObjective K L α = dotProduct α ((K * L * Kᵀ).mulVec α) := by
  rfl

/-- RKHS-norm quadratic form $\boldsymbol{\alpha}^T \mathbf{K} \boldsymbol{\alpha}$. -/
def kernelNormQuad {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (α : Fin N → ℝ) : ℝ :=
  dotProduct α (K.mulVec α)

/-- Unfolding lemma for `kernelNormQuad`. -/
lemma kernelNormQuad_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (α : Fin N → ℝ) :
    kernelNormQuad K α = dotProduct α (K.mulVec α) := by
  rfl

/-- Sandwich identity $(\mathbf{X}^T \mathbf{p})^T \mathbf{B} (\mathbf{X}^T \mathbf{p}) =
\mathbf{p}^T (\mathbf{X} \mathbf{B} \mathbf{X}^T) \mathbf{p}$. -/
lemma dotProduct_mulVec_sandwich {D N : ℕ} (X : Matrix (Fin D) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) (p : Fin D → ℝ) :
    dotProduct (Xᵀ.mulVec p) (B.mulVec (Xᵀ.mulVec p)) =
      dotProduct p ((X * B * Xᵀ).mulVec p) := by
  have hvec : dotProduct (Xᵀ.mulVec p) (B.mulVec (Xᵀ.mulVec p)) =
      dotProduct p (X.mulVec (B.mulVec (Xᵀ.mulVec p))) := by
    rw [← Matrix.vecMul_transpose Xᵀ p, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec]
  rw [hvec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Linear graph embedding quadratic objective $\mathbf{p}^T \mathbf{X} \mathbf{L}
\mathbf{X}^T \mathbf{p}$ (`\eqref{Eq:CriterionGElinear}`). -/
def linearGEObjective {D N : ℕ} (X : Matrix (Fin D) (Fin N) ℝ) (L : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin D → ℝ) : ℝ :=
  dotProduct p ((X * L * Xᵀ).mulVec p)

/-- Unfolding lemma for `linearGEObjective`. -/
lemma linearGEObjective_def {D N : ℕ} (X : Matrix (Fin D) (Fin N) ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (p : Fin D → ℝ) :
    linearGEObjective X L p = dotProduct p ((X * L * Xᵀ).mulVec p) := by
  rfl

/-- **Section II Linear GE Criterion (`\eqref{Eq:CriterionGElinear}`)**: for $\mathbf{y} =
\mathbf{X}^T \mathbf{p}$, the graph preserving objective equals
$2\,\mathbf{p}^T \mathbf{X} \mathbf{L} \mathbf{X}^T \mathbf{p}$ and the constraint quadratic form
equals $\mathbf{p}^T \mathbf{X} \mathbf{B} \mathbf{X}^T \mathbf{p}$. -/
lemma linearGE_criterion_eq {D N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    (X : Matrix (Fin D) (Fin N) ℝ) (B : Matrix (Fin N) (Fin N) ℝ) (p : Fin D → ℝ) :
    let y := Xᵀ.mulVec p
    (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else (y i - y j) ^ 2 * W i j) =
        2 * linearGEObjective X (weightedLapMatrix W) p ∧
      dotProduct y (B.mulVec y) = linearGEObjective X B p := by
  intro y
  refine ⟨?_, ?_⟩
  · rw [sum_ne_sq_mul_eq_two_mul_dotProduct_lapMatrix hW y, dotProduct_mulVec_sandwich,
      linearGEObjective_def]
  · rw [dotProduct_mulVec_sandwich, linearGEObjective_def]

/-- **Section II Kernel GE Criterion (`\eqref{Eq:CriterionGEkernel}`)**: for $\mathbf{y} =
\mathbf{K}^T \boldsymbol{\alpha}$, the graph preserving objective equals
$2\,\boldsymbol{\alpha}^T \mathbf{K} \mathbf{L} \mathbf{K}^T \boldsymbol{\alpha}$ and the
constraint quadratic form equals $\boldsymbol{\alpha}^T \mathbf{K} \mathbf{B} \mathbf{K}^T
\boldsymbol{\alpha}$. -/
lemma kernelGE_criterion_eq {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    (K B : Matrix (Fin N) (Fin N) ℝ) (α : Fin N → ℝ) :
    let y := Kᵀ.mulVec α
    (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else (y i - y j) ^ 2 * W i j) =
        2 * kernelQuadObjective K (weightedLapMatrix W) α ∧
      dotProduct y (B.mulVec y) = kernelQuadObjective K B α := by
  intro y
  refine ⟨?_, ?_⟩
  · rw [sum_ne_sq_mul_eq_two_mul_dotProduct_lapMatrix hW y, dotProduct_mulVec_sandwich,
      kernelQuadObjective_def]
  · rw [dotProduct_mulVec_sandwich, kernelQuadObjective_def]

end GraphEmbeddingCriteria

section GeneralizedEigenvalue

private lemma isSymm_mul_mul_transpose {m n : Type*} [Fintype n]
    (X : Matrix m n ℝ) {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (X * M * Xᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]

/-- Positive definiteness is preserved by congruence `X * B * Xᵀ` when `X` is invertible. -/
lemma posDef_mul_mul_transpose_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {X B : Matrix n n ℝ} (hX : IsUnit X) (hB : B.PosDef) :
    (X * B * Xᵀ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (isSymm_mul_mul_transpose X hB.isHermitian) fun v hv ↦ ?_
  have hXt_det : IsUnit Xᵀ.det := by
    simpa only [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hXt_ne : Xᵀ.mulVec v ≠ 0 := fun h0 ↦ hv <| by
    have hmul := congrArg ((Xᵀ)⁻¹.mulVec ·) h0
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hXt_det, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
  have hsand : dotProduct (Xᵀ.mulVec v) (B.mulVec (Xᵀ.mulVec v)) =
      dotProduct v ((X * B * Xᵀ).mulVec v) := by
    have hvec : dotProduct (Xᵀ.mulVec v) (B.mulVec (Xᵀ.mulVec v)) =
        dotProduct v (X.mulVec (B.mulVec (Xᵀ.mulVec v))) := by
      rw [← Matrix.vecMul_transpose Xᵀ v, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec]
    rw [hvec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [star_trivial, ← hsand]
  simpa only [star_trivial] using hB.dotProduct_mulVec_pos hXt_ne

/-- Positive definiteness is preserved by congruence `K * B * Kᵀ` when both `K` and `B` are
positive definite. -/
lemma posDef_mul_mul_transpose_of_posDef {n : Type*} [Fintype n]
    {K B : Matrix n n ℝ} (hK : K.PosDef) (hB : B.PosDef) :
    (K * B * Kᵀ).PosDef := by
  classical
  exact posDef_mul_mul_transpose_of_isUnit hK.isUnit hB

private lemma dotProduct_mulVec_comm_of_isSymm {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (u v : n → ℝ) :
    dotProduct u (M.mulVec v) = dotProduct v (M.mulVec u) := by
  calc dotProduct u (M.mulVec v)
      = dotProduct (M.vecMul u) v := Matrix.dotProduct_mulVec u M v
    _ = dotProduct (Mᵀ.mulVec u) v := by rw [Matrix.mulVec_transpose]
    _ = dotProduct (M.mulVec u) v := by rw [hM.eq]
    _ = dotProduct v (M.mulVec u) := dotProduct_comm _ _

private lemma quadForm_add_smul_add_smul {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (p h w : n → ℝ) (t s : ℝ) :
    dotProduct (p + t • h + s • w) (M.mulVec (p + t • h + s • w)) =
      dotProduct p (M.mulVec p) + 2 * t * dotProduct h (M.mulVec p) +
        2 * s * dotProduct w (M.mulVec p) + t ^ 2 * dotProduct h (M.mulVec h) +
        2 * t * s * dotProduct h (M.mulVec w) + s ^ 2 * dotProduct w (M.mulVec w) := by
  let b (x y : n → ℝ) := dotProduct x (M.mulVec y)
  have hb_symm : ∀ x y, b x y = b y x := dotProduct_mulVec_comm_of_isSymm hM
  have hb_add_l : ∀ x y z, b (x + y) z = b x z + b y z := fun x y z ↦ add_dotProduct x y _
  have hb_add_r : ∀ x y z, b x (y + z) = b x y + b x z := fun x y z ↦ by
    rw [hb_symm, hb_add_l, hb_symm y x, hb_symm z x]
  have hb_smul_l : ∀ (c : ℝ) x y, b (c • x) y = c * b x y := fun c x y ↦ by
    simp only [b, smul_dotProduct, smul_eq_mul]
  have hb_smul_r : ∀ (c : ℝ) x y, b x (c • y) = c * b x y := fun c x y ↦ by
    rw [hb_symm, hb_smul_l, hb_symm y x]
  change b (p + t • h + s • w) (p + t • h + s • w) =
    b p p + 2 * t * b h p + 2 * s * b w p +
      t ^ 2 * b h h + 2 * t * s * b h w + s ^ 2 * b w w
  rw [hb_add_l, hb_add_l, hb_add_r, hb_add_r, hb_add_r, hb_add_r, hb_add_r, hb_add_r]
  simp only [hb_smul_l, hb_smul_r]
  rw [hb_symm p h, hb_symm p w, hb_symm w h]
  ring

/-- Generalized eigenvector condition `v ≠ 0` and $\mathbf{A}\mathbf{v} =
\rho\,\mathbf{B}\mathbf{v}$ (`\eqref{Eq:EigGElinear}`, `\eqref{Eq:EigGEkernel}`), backed by
`Matrix.IsPencilEigenpair`. -/
abbrev IsGenEigenvec {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (ρ : ℝ) (v : n → ℝ) : Prop :=
  Matrix.IsPencilEigenpair A B ρ v

/-- Unfolding lemma for `IsGenEigenvec`. -/
lemma isGenEigenvec_def {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (ρ : ℝ) (v : n → ℝ) :
    IsGenEigenvec A B ρ v ↔ v ≠ 0 ∧ A.mulVec v = ρ • B.mulVec v :=
  Matrix.isPencilEigenpair_iff

/-- Any vector satisfying `v ⬝ᵥ B *ᵥ v ≠ 0` and `A *ᵥ v = ρ • B *ᵥ v` is automatically
nonzero and hence forms a `IsGenEigenvec`. -/
lemma isGenEigenvec_of_dotProduct_ne_zero {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} {ρ : ℝ} {v : n → ℝ}
    (hvB : dotProduct v (B.mulVec v) ≠ 0) (hmul : A.mulVec v = ρ • B.mulVec v) :
    IsGenEigenvec A B ρ v :=
  (isGenEigenvec_def A B ρ v).mpr ⟨fun h0 ↦ hvB (by rw [h0, zero_dotProduct]), hmul⟩

/-- Multi-dimensional generalized eigenvector matrix condition: every column of $\mathbf{V}$ is a
nonzero generalized eigenvector (`Matrix.IsPencilEigenpair`) of $(\mathbf{A}, \mathbf{B})$ with
eigenvalue $\rho_k$ (lines 654 and 667). -/
def IsGenEigenMatrix {n d : Type*} [Fintype n]
    (A B : Matrix n n ℝ) (ρ : d → ℝ) (V : Matrix n d ℝ) : Prop :=
  ∀ k : d, Matrix.IsPencilEigenpair A B (ρ k) (V.col k)

/-- Unfolding lemma for `IsGenEigenMatrix`. -/
lemma isGenEigenMatrix_def {n d : Type*} [Fintype n]
    (A B : Matrix n n ℝ) (ρ : d → ℝ) (V : Matrix n d ℝ) :
    IsGenEigenMatrix A B ρ V ↔ ∀ k : d, IsGenEigenvec A B (ρ k) (V.col k) := by
  rfl

/-- Matrix-product characterization of `IsGenEigenMatrix`:
`IsGenEigenMatrix A B ρ V ↔ (∀ k, V.col k ≠ 0) ∧ A * V = B * V * Matrix.diagonal ρ`. -/
lemma isGenEigenMatrix_iff_mul_eq_mul_diagonal {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (A B : Matrix n n ℝ) (ρ : d → ℝ) (V : Matrix n d ℝ) :
    IsGenEigenMatrix A B ρ V ↔
      (∀ k : d, V.col k ≠ 0) ∧ A * V = B * V * Matrix.diagonal ρ := by
  rw [isGenEigenMatrix_def]
  constructor
  · intro h
    refine ⟨fun k ↦ (h k).ne_zero, Matrix.ext fun i k ↦ ?_⟩
    rw [Matrix.mul_diagonal]
    have hk := congrFun (h k).mulVec_eq i
    simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at hk
    simpa only [Matrix.mul_apply] using hk.trans (mul_comm _ _)
  · rintro ⟨hne, hmul⟩ k
    refine (isGenEigenvec_def A B (ρ k) (V.col k)).mpr ⟨hne k, funext fun i ↦ ?_⟩
    have hi := congr_fun₂ hmul i k
    rw [Matrix.mul_diagonal] at hi
    simp only [Matrix.mul_apply] at hi
    simpa only [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.smul_apply, smul_eq_mul] using
      hi.trans (mul_comm _ _)

/-- Columnwise nonzero projection of `IsGenEigenMatrix`. -/
lemma IsGenEigenMatrix.col_ne_zero {n d : Type*} [Fintype n]
    {A B : Matrix n n ℝ} {ρ : d → ℝ} {V : Matrix n d ℝ}
    (hV : IsGenEigenMatrix A B ρ V) (k : d) : V.col k ≠ 0 :=
  (hV k).ne_zero

/-- Matrix-product projection of `IsGenEigenMatrix`. -/
lemma IsGenEigenMatrix.mul_eq_mul_diagonal {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    {A B : Matrix n n ℝ} {ρ : d → ℝ} {V : Matrix n d ℝ}
    (hV : IsGenEigenMatrix A B ρ V) : A * V = B * V * Matrix.diagonal ρ :=
  ((isGenEigenMatrix_iff_mul_eq_mul_diagonal A B ρ V).mp hV).2

/-- A `B`-orthonormal matrix `V` satisfying `A * V = B * V * diagonal ρ` automatically has nonzero
columns and hence satisfies `IsGenEigenMatrix A B ρ V`. -/
lemma isGenEigenMatrix_of_transpose_mul_self_eq_one {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq d] {A B : Matrix n n ℝ} {ρ : d → ℝ} {V : Matrix n d ℝ}
    (hVBV : Vᵀ * B * V = 1) (hmul : A * V = B * V * Matrix.diagonal ρ) :
    IsGenEigenMatrix A B ρ V := by
  refine (isGenEigenMatrix_iff_mul_eq_mul_diagonal A B ρ V).mpr ⟨fun k hk ↦ ?_, hmul⟩
  have h1 : (Vᵀ * B * V) k k = 1 := by rw [hVBV, Matrix.one_apply_eq]
  have hcol : (Vᵀ * B * V) k k = dotProduct (V.col k) (B.mulVec (V.col k)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcol, hk, zero_dotProduct] at h1
  exact zero_ne_one h1

/-- Every `Matrix.IsPencilEigenbasis A B V eig` induces an `IsGenEigenMatrix A B eig V`. -/
lemma isGenEigenMatrix_of_isPencilEigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    {A B V : Matrix n n ℝ} {eig : n → ℝ} (h : Matrix.IsPencilEigenbasis A B V eig) :
    IsGenEigenMatrix A B eig V :=
  fun k ↦ h.isPencilEigenpair k

/-- Square-matrix equivalence with `Matrix.IsPencilEigenbasis`: `V` is a `B`-orthonormal pencil
eigenbasis for `(A, B)` iff `Vᵀ * B * V = 1` and `IsGenEigenMatrix A B eig V`. -/
theorem isPencilEigenbasis_iff_isGenEigenMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A B V : Matrix n n ℝ) (eig : n → ℝ) :
    Matrix.IsPencilEigenbasis A B V eig ↔ Vᵀ * B * V = 1 ∧ IsGenEigenMatrix A B eig V := by
  constructor
  · intro h
    exact ⟨(Matrix.isPencilEigenbasis_iff.mp h).1, isGenEigenMatrix_of_isPencilEigenbasis h⟩
  · rintro ⟨hVBV, hEig⟩
    exact Matrix.isPencilEigenbasis_of_mulVec_cols hVBV fun j ↦ (hEig j).mulVec_eq

/-- Along a generalized eigenvector $\mathbf{A}\mathbf{v} = \rho\,\mathbf{B}\mathbf{v}$, the
Rayleigh identity $\mathbf{v}^T \mathbf{A} \mathbf{v} = \rho\,\mathbf{v}^T \mathbf{B} \mathbf{v}$
holds. -/
lemma isGenEigenvec_rayleigh_eq {n : Type*} [Fintype n] {A B : Matrix n n ℝ} {ρ : ℝ}
    {v : n → ℝ} (hv : IsGenEigenvec A B ρ v) :
    dotProduct v (A.mulVec v) = ρ * dotProduct v (B.mulVec v) := by
  rw [hv.mulVec_eq, dotProduct_smul, smul_eq_mul]

/-- Trace of a congruence quadratic form $\mathrm{Tr}(\mathbf{V}^T \mathbf{M} \mathbf{V})$
equals the columnwise sum $\sum_k \mathbf{v}_k^T \mathbf{M} \mathbf{v}_k$. -/
lemma trace_transpose_mul_mul_eq_sum {n d : Type*} [Fintype n] [Fintype d]
    (M : Matrix n n ℝ) (V : Matrix n d ℝ) :
    Matrix.trace (Vᵀ * M * V) = ∑ k : d, dotProduct (V.col k) (M.mulVec (V.col k)) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply,
    dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Along a generalized eigenvector matrix $\mathbf{V} = [\mathbf{v}_1, \dots, \mathbf{v}_d]$,
the trace objective decomposes as
$\mathrm{Tr}(\mathbf{V}^T \mathbf{A} \mathbf{V}) =
\sum_{k=1}^d \rho_k (\mathbf{v}_k^T \mathbf{B} \mathbf{v}_k)$. -/
lemma isGenEigenMatrix_trace_rayleigh_eq {n d : Type*} [Fintype n] [Fintype d]
    {A B : Matrix n n ℝ} {ρ : d → ℝ} {V : Matrix n d ℝ} (hV : IsGenEigenMatrix A B ρ V) :
    Matrix.trace (Vᵀ * A * V) =
      ∑ k : d, ρ k * dotProduct (V.col k) (B.mulVec (V.col k)) := by
  rw [trace_transpose_mul_mul_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ isGenEigenvec_rayleigh_eq (hV k)

/-- **First-order optimality for quadratically constrained quadratic forms**: any regular
constrained minimizer `p` ($\mathbf{B}\mathbf{p} \neq 0$) of $\mathbf{v}^T \mathbf{A} \mathbf{v}$
subject to $\mathbf{v}^T \mathbf{B} \mathbf{v} = m$ satisfies the generalized eigenvalue equation
$\mathbf{A}\mathbf{p} = \rho\,\mathbf{B}\mathbf{p}$ with `p ≠ 0`. -/
theorem isMinOn_quadForm_imp_isGenEigenvec {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (m : ℝ) {p : n → ℝ}
    (hp : dotProduct p (B.mulVec p) = m)
    (hmin : IsMinOn (fun v ↦ dotProduct v (A.mulVec v)) {v | dotProduct v (B.mulVec v) = m} p)
    (hreg : B.mulVec p ≠ 0) :
    ∃ ρ : ℝ, IsGenEigenvec A B ρ p := by
  have hp_ne : p ≠ 0 := fun hp0 ↦ hreg (by rw [hp0, Matrix.mulVec_zero])
  set w : n → ℝ := B.mulVec p
  have hγ_pos : 0 < dotProduct w w := by
    have hnn : 0 ≤ dotProduct w w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
    refine lt_of_le_of_ne hnn fun h0 ↦ hreg ?_
    ext i
    have hi : w i * w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (w j)).mp h0.symm i
        (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  set γ : ℝ := dotProduct w w
  set ρ : ℝ := dotProduct (A.mulVec p) w / γ
  refine ⟨ρ, (isGenEigenvec_def A B ρ p).mpr ⟨hp_ne, ?_⟩⟩
  by_contra hne
  set h : n → ℝ := A.mulVec p - ρ • w
  have hh_ne : h ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0)
  have hα_pos : 0 < dotProduct h h := by
    have hnn : 0 ≤ dotProduct h h := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (h i)
    refine lt_of_le_of_ne hnn fun h0 ↦ hh_ne ?_
    ext i
    have hi : h i * h i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (h j)).mp h0.symm i
        (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  set α : ℝ := dotProduct h h
  have hhw : dotProduct h w = 0 := by
    simp only [h, ρ, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [div_mul_cancel₀ _ hγ_pos.ne', sub_self]
  have hbB_hp : dotProduct h (B.mulVec p) = 0 := hhw
  have hbB_wp : dotProduct w (B.mulVec p) = γ := rfl
  have hbA_hp : dotProduct h (A.mulVec p) = α := by
    have hAp : A.mulVec p = h + ρ • w := by simp [h]
    rw [hAp, dotProduct_add, dotProduct_smul, smul_eq_mul, hhw]
    ring
  set c1 : ℝ := dotProduct h (B.mulVec h)
  set c2 : ℝ := 2 * dotProduct h (B.mulVec w)
  set c3 : ℝ := dotProduct w (B.mulVec w)
  set d1 : ℝ := dotProduct h (A.mulVec h)
  set d2 : ℝ := 2 * dotProduct h (A.mulVec w)
  set d3 : ℝ := dotProduct w (A.mulVec w)
  set d0 : ℝ := 2 * dotProduct w (A.mulVec p)
  set C1 : ℝ := 2 * |c1| / γ
  have hC1_nn : 0 ≤ C1 := div_nonneg (mul_nonneg two_pos.le (abs_nonneg _)) hγ_pos.le
  set K : ℝ := C1 * |d0| + |d1| + C1 * |d2| + C1 ^ 2 * |d3|
  have hK_nn : 0 ≤ K := by positivity
  set δ : ℝ := min 1 (min (γ / (|c2| + 1))
    (min (3 * γ ^ 2 / (4 * γ * |c2| + |c2 ^ 2 - 4 * c3 * c1| + 1)) (α / (K + 1))))
  have hδ_pos : 0 < δ := by
    refine lt_min zero_lt_one (lt_min ?_ (lt_min ?_ ?_)) <;> positivity
  set t : ℝ := -δ
  have ht_neg : t < 0 := neg_lt_zero.mpr hδ_pos
  have ht_abs : |t| = δ := by
    rw [show t = -δ from rfl, abs_neg, abs_of_pos hδ_pos]
  have ht_le_one : |t| ≤ 1 := ht_abs ▸ min_le_left _ _
  have ht_le_1 : |t| ≤ γ / (|c2| + 1) :=
    ht_abs ▸ (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_2 : |t| ≤ 3 * γ ^ 2 / (4 * γ * |c2| + |c2 ^ 2 - 4 * c3 * c1| + 1) :=
    ht_abs ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_le_3 : |t| ≤ α / (K + 1) :=
    ht_abs ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlin_ge : γ ≤ 2 * γ + c2 * t := by
    have h1 : |c2 * t| ≤ γ := by
      rw [abs_mul]
      calc |c2| * |t| ≤ |c2| * (γ / (|c2| + 1)) := mul_le_mul_of_nonneg_left ht_le_1 (abs_nonneg _)
        _ = (|c2| / (|c2| + 1)) * γ := by ring
        _ ≤ 1 * γ := by
            gcongr
            rw [div_le_one (by positivity)]
            linarith
        _ = γ := one_mul _
    linarith [(abs_le.mp h1).1]
  set Δ : ℝ := (2 * γ + c2 * t) ^ 2 - 4 * c3 * c1 * t ^ 2
  have hΔ_ge : γ ^ 2 ≤ Δ := by
    have hquad : |4 * γ * c2 * t + (c2 ^ 2 - 4 * c3 * c1) * t ^ 2| ≤ 3 * γ ^ 2 := by
      have ht_sq : t ^ 2 ≤ |t| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg t]
      calc |4 * γ * c2 * t + (c2 ^ 2 - 4 * c3 * c1) * t ^ 2|
          ≤ |4 * γ * c2 * t| + |(c2 ^ 2 - 4 * c3 * c1) * t ^ 2| := abs_add_le _ _
        _ = 4 * γ * |c2| * |t| + |c2 ^ 2 - 4 * c3 * c1| * t ^ 2 := by
            rw [abs_mul (4 * γ * c2) t, abs_mul (4 * γ) c2, abs_mul 4 γ,
              abs_of_pos four_pos, abs_of_pos hγ_pos,
              abs_mul (c2 ^ 2 - 4 * c3 * c1) (t ^ 2), abs_of_nonneg (sq_nonneg t)]
        _ ≤ (4 * γ * |c2| + |c2 ^ 2 - 4 * c3 * c1|) * |t| := by
            nlinarith [abs_nonneg (c2 ^ 2 - 4 * c3 * c1)]
        _ ≤ (4 * γ * |c2| + |c2 ^ 2 - 4 * c3 * c1|) *
              (3 * γ ^ 2 / (4 * γ * |c2| + |c2 ^ 2 - 4 * c3 * c1| + 1)) := by
            gcongr
        _ = ((4 * γ * |c2| + |c2 ^ 2 - 4 * c3 * c1|) /
              (4 * γ * |c2| + |c2 ^ 2 - 4 * c3 * c1| + 1)) * (3 * γ ^ 2) := by ring
        _ ≤ 1 * (3 * γ ^ 2) := by
            gcongr
            rw [div_le_one (by positivity)]
            linarith
        _ = 3 * γ ^ 2 := one_mul _
    have hΔ_eq : Δ = 4 * γ ^ 2 + (4 * γ * c2 * t + (c2 ^ 2 - 4 * c3 * c1) * t ^ 2) := by
      dsimp [Δ]; ring
    linarith [(abs_le.mp hquad).1]
  have hΔ_nn : 0 ≤ Δ := (sq_nonneg γ).trans hΔ_ge
  set D : ℝ := 2 * γ + c2 * t + Real.sqrt Δ
  have hD_ge : γ ≤ D := by
    have := Real.sqrt_nonneg Δ
    linarith
  have hD_pos : 0 < D := hγ_pos.trans_le hD_ge
  set s : ℝ := -2 * c1 * t ^ 2 / D
  have hfeas : p + t • h + s • w ∈ {v | dotProduct v (B.mulVec v) = m} := by
    change dotProduct (p + t • h + s • w) (B.mulVec (p + t • h + s • w)) = m
    rw [quadForm_add_smul_add_smul hB p h w t s, hp, hbB_hp, hbB_wp]
    have hquad_s : c3 * s ^ 2 + (2 * γ + c2 * t) * s + c1 * t ^ 2 = 0 := by
      have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_nn
      have hfactor : D * (D - 2 * (2 * γ + c2 * t)) = -4 * c3 * c1 * t ^ 2 := by
        calc D * (D - 2 * (2 * γ + c2 * t))
            = (Real.sqrt Δ + (2 * γ + c2 * t)) * (Real.sqrt Δ - (2 * γ + c2 * t)) := by
                dsimp [D]; ring
          _ = Real.sqrt Δ ^ 2 - (2 * γ + c2 * t) ^ 2 := by ring
          _ = Δ - (2 * γ + c2 * t) ^ 2 := by rw [hsq]
          _ = -4 * c3 * c1 * t ^ 2 := by dsimp [Δ]; ring
      dsimp [s]
      field_simp [hD_pos.ne']
      linear_combination c1 * t ^ 2 * hfactor
    have hcoeff : m + 2 * t * 0 + 2 * s * γ +
        t ^ 2 * dotProduct h (B.mulVec h) + 2 * t * s * dotProduct h (B.mulVec w) +
        s ^ 2 * dotProduct w (B.mulVec w) =
        m + (c3 * s ^ 2 + (2 * γ + c2 * t) * s + c1 * t ^ 2) := by
      dsimp [c1, c2, c3]
      ring
    rw [hcoeff, hquad_s, add_zero]
  have hs_abs : |s| ≤ C1 * t ^ 2 := by
    dsimp [s, C1]
    rw [abs_div, abs_of_pos hD_pos, abs_mul, abs_mul, abs_neg, abs_two,
      abs_of_nonneg (sq_nonneg t)]
    calc 2 * |c1| * t ^ 2 / D ≤ 2 * |c1| * t ^ 2 / γ :=
          div_le_div_of_nonneg_left (by positivity) hγ_pos hD_ge
      _ = 2 * |c1| / γ * t ^ 2 := by ring
  have hobj_le : dotProduct (p + t • h + s • w) (A.mulVec (p + t • h + s • w)) ≤
      dotProduct p (A.mulVec p) + 2 * α * t + K * t ^ 2 := by
    rw [quadForm_add_smul_add_smul hA p h w t s, hbA_hp]
    have hpow3 : |t| * t ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
    have hpow4 : t ^ 4 ≤ t ^ 2 := by
      have ht2_le_one : t ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg t]
      nlinarith [sq_nonneg t]
    have h1 : s * d0 ≤ C1 * |d0| * t ^ 2 := by
      calc s * d0 ≤ |s * d0| := le_abs_self _
        _ = |s| * |d0| := abs_mul _ _
        _ ≤ (C1 * t ^ 2) * |d0| := mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)
        _ = C1 * |d0| * t ^ 2 := by ring
    have h2 : t ^ 2 * d1 ≤ |d1| * t ^ 2 := by
      calc t ^ 2 * d1 ≤ t ^ 2 * |d1| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg t)
        _ = |d1| * t ^ 2 := by ring
    have h3 : t * s * d2 ≤ C1 * |d2| * t ^ 2 := by
      calc t * s * d2 ≤ |t * s * d2| := le_abs_self _
        _ = |t| * |s| * |d2| := by rw [abs_mul, abs_mul]
        _ ≤ |t| * (C1 * t ^ 2) * |d2| := by gcongr
        _ = C1 * |d2| * (|t| * t ^ 2) := by ring
        _ ≤ C1 * |d2| * t ^ 2 := mul_le_mul_of_nonneg_left hpow3 (by positivity)
    have h4 : s ^ 2 * d3 ≤ C1 ^ 2 * |d3| * t ^ 2 := by
      have hs_sq : s ^ 2 ≤ C1 ^ 2 * t ^ 4 := by
        calc s ^ 2 = |s| ^ 2 := (sq_abs s).symm
          _ ≤ (C1 * t ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
          _ = C1 ^ 2 * t ^ 4 := by ring
      calc s ^ 2 * d3 ≤ |s ^ 2 * d3| := le_abs_self _
        _ = s ^ 2 * |d3| := by rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
        _ ≤ (C1 ^ 2 * t ^ 4) * |d3| := mul_le_mul_of_nonneg_right hs_sq (abs_nonneg _)
        _ = C1 ^ 2 * |d3| * t ^ 4 := by ring
        _ ≤ C1 ^ 2 * |d3| * t ^ 2 := mul_le_mul_of_nonneg_left hpow4 (by positivity)
    have hid : dotProduct p (A.mulVec p) + 2 * t * α + 2 * s * dotProduct w (A.mulVec p) +
        t ^ 2 * dotProduct h (A.mulVec h) + 2 * t * s * dotProduct h (A.mulVec w) +
        s ^ 2 * dotProduct w (A.mulVec w) =
        dotProduct p (A.mulVec p) + 2 * α * t +
          (s * d0 + t ^ 2 * d1 + t * s * d2 + s ^ 2 * d3) := by
      dsimp [d0, d1, d2, d3]
      ring
    rw [hid]
    dsimp [K]
    linarith
  have hmin_le : dotProduct p (A.mulVec p) ≤
      dotProduct (p + t • h + s • w) (A.mulVec (p + t • h + s • w)) := hmin hfeas
  have hKt : K * |t| ≤ α := by
    calc K * |t| ≤ K * (α / (K + 1)) := mul_le_mul_of_nonneg_left ht_le_3 hK_nn
      _ = (K / (K + 1)) * α := by ring
      _ ≤ 1 * α := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = α := one_mul _
  have hneg : 2 * α * t + K * t ^ 2 < 0 := by
    have ht2 : t ^ 2 = (-t) * |t| := by
      rw [← sq_abs t, abs_of_neg ht_neg]; ring
    have hstep : 2 * α * t + K * t ^ 2 = t * (2 * α - K * |t|) := by
      rw [ht2]; ring
    rw [hstep]
    exact mul_neg_of_neg_of_pos ht_neg (by linarith)
  linarith

/-- **Minimal generalized eigenvalue property** (lines 654 & 667): when `0 < m`, any constrained
minimizer `p` of `vᵀ A v` on `vᵀ B v = m` is automatically regular (`B *ᵥ p ≠ 0`) and is a
generalized eigenvector with eigenvalue `ρ` that is minimal among all generalized eigenpairs
`(ρ', q)` with `qᵀ B q > 0`, nonnegative whenever `A` is positive semidefinite, and strictly
positive whenever `A` is positive definite. -/
theorem isMinOn_quadForm_imp_isGenEigenvec_min_eigenvalue {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {m : ℝ} (hm : 0 < m)
    {p : n → ℝ} (hp : dotProduct p (B.mulVec p) = m)
    (hmin : IsMinOn (fun v ↦ dotProduct v (A.mulVec v)) {v | dotProduct v (B.mulVec v) = m} p) :
    ∃ ρ : ℝ, IsGenEigenvec A B ρ p ∧
      (∀ (ρ' : ℝ) (q : n → ℝ), IsGenEigenvec A B ρ' q →
        0 < dotProduct q (B.mulVec q) → ρ ≤ ρ') ∧
      (A.PosSemidef → 0 ≤ ρ) ∧
      (A.PosDef → 0 < ρ) := by
  have hreg : B.mulVec p ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hp
    linarith
  obtain ⟨ρ, hρ⟩ := isMinOn_quadForm_imp_isGenEigenvec hA hB m hp hmin hreg
  refine ⟨ρ, hρ, ?_, ?_, ?_⟩
  · intro ρ' q hq hqB
    set c : ℝ := Real.sqrt (m / dotProduct q (B.mulVec q))
    have hc_sq : c * c = m / dotProduct q (B.mulVec q) := by
      rw [← sq, Real.sq_sqrt (div_nonneg hm.le hqB.le)]
    have hcq_mem : c • q ∈ {v | dotProduct v (B.mulVec v) = m} := by
      change dotProduct (c • q) (B.mulVec (c • q)) = m
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, hc_sq, div_mul_cancel₀ _ hqB.ne']
    have hle : dotProduct p (A.mulVec p) ≤ dotProduct (c • q) (A.mulVec (c • q)) :=
      hmin hcq_mem
    have hLHS : dotProduct p (A.mulVec p) = ρ * m := by
      rw [isGenEigenvec_rayleigh_eq hρ, hp]
    have hRHS : dotProduct (c • q) (A.mulVec (c • q)) = ρ' * m := by
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, hc_sq, isGenEigenvec_rayleigh_eq hq]
      field_simp [hqB.ne']
    rw [hLHS, hRHS] at hle
    exact le_of_mul_le_mul_right hle hm
  · intro hApsd
    have hpA : 0 ≤ dotProduct p (A.mulVec p) := by
      simpa [star_trivial] using hApsd.dotProduct_mulVec_nonneg p
    rw [isGenEigenvec_rayleigh_eq hρ, hp] at hpA
    exact nonneg_of_mul_nonneg_left hpA hm
  · intro hApd
    have hpA : 0 < dotProduct p (A.mulVec p) := by
      simpa [star_trivial] using hApd.dotProduct_mulVec_pos hρ.ne_zero
    rw [isGenEigenvec_rayleigh_eq hρ, hp] at hpA
    exact pos_of_mul_pos_left hpA hm.le

/-- **Sufficiency of minimal generalized eigenvector** (`\eqref{Eq:EigGElinear}`,
`\eqref{Eq:EigGEkernel}`): if `p` satisfies `pᵀ B p = m`, `IsGenEigenvec A B ρ p`, and
`(A - ρ • B)` is positive semidefinite, then `p` is a global minimizer of `vᵀ A v` on
`{v | vᵀ B v = m}`. -/
theorem isMinOn_quadForm_of_isGenEigenvec_posSemidef {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} {ρ m : ℝ} {p : n → ℝ}
    (hp : dotProduct p (B.mulVec p) = m)
    (hρ : IsGenEigenvec A B ρ p)
    (hpsd : (A - ρ • B).PosSemidef) :
    IsMinOn (fun v ↦ dotProduct v (A.mulVec v)) {v | dotProduct v (B.mulVec v) = m} p := by
  intro v hv
  change dotProduct p (A.mulVec p) ≤ dotProduct v (A.mulVec v)
  change dotProduct v (B.mulVec v) = m at hv
  have hnonneg : 0 ≤ dotProduct v ((A - ρ • B).mulVec v) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hv]
    at hnonneg
  rw [isGenEigenvec_rayleigh_eq hρ, hp]
  linarith

private lemma posSemidef_mul_mul_transpose {m n : Type*} [Finite m] [Fintype n]
    (X : Matrix m n ℝ) {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    (X * M * Xᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.mul_mul_conjTranspose_same X

private lemma posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {n : Type*} [Fintype n]
    {B : Matrix n n ℝ} (hB : B.PosSemidef) {v : n → ℝ}
    (hv : dotProduct v (B.mulVec v) = 0) : B.mulVec v = 0 := by
  set w : n → ℝ := B.mulVec v
  by_contra hw
  have hww_pos : 0 < dotProduct w w := by
    have hnn : 0 ≤ dotProduct w w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
    refine lt_of_le_of_ne hnn fun h0 ↦ hw ?_
    ext i
    have hi : w i * w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (w j)).mp h0.symm i
        (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  have hwBw : 0 ≤ dotProduct w (B.mulVec w) := by
    simpa [star_trivial] using hB.dotProduct_mulVec_nonneg w
  set t : ℝ := -(dotProduct w w) / (dotProduct w (B.mulVec w) + 1)
  have hquad : dotProduct (v + t • w) (B.mulVec (v + t • w)) =
      2 * t * dotProduct w w + t ^ 2 * dotProduct w (B.mulVec w) := by
    have hcomm : dotProduct v (B.mulVec w) = dotProduct w (B.mulVec v) :=
      dotProduct_mulVec_comm_of_isSymm hB.isHermitian v w
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hv, hcomm, show B.mulVec v = w from rfl]
    ring
  have hneg_eq : 2 * t * dotProduct w w + t ^ 2 * dotProduct w (B.mulVec w) =
      -(dotProduct w w ^ 2 * (dotProduct w (B.mulVec w) + 2)) /
        (dotProduct w (B.mulVec w) + 1) ^ 2 := by
    dsimp [t]
    have hden : dotProduct w (B.mulVec w) + 1 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hlt : dotProduct (v + t • w) (B.mulVec (v + t • w)) < 0 := by
    rw [hquad, hneg_eq]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  have hnn : 0 ≤ dotProduct (v + t • w) (B.mulVec (v + t • w)) := by
    simpa [star_trivial] using hB.dotProduct_mulVec_nonneg (v + t • w)
  linarith

/-- **Full equivalence with the generalized eigenvalue problem for positive semidefinite `B`**
(lines 650 & 663): when `B` is positive semidefinite and `0 < m`, a feasible vector `p` with
`pᵀ B p = m` minimizes `vᵀ A v` on `{v | vᵀ B v = m}` if and only if there exists `ρ` such that
`A *ᵥ p = ρ • B *ᵥ p` and `A - ρ • B` is positive semidefinite. -/
theorem isMinOn_quadForm_iff_isGenEigenvec_posSemidef {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.PosSemidef) {m : ℝ} (hm : 0 < m)
    {p : n → ℝ} (hp : dotProduct p (B.mulVec p) = m) :
    IsMinOn (fun v ↦ dotProduct v (A.mulVec v)) {v | dotProduct v (B.mulVec v) = m} p ↔
      ∃ ρ : ℝ, IsGenEigenvec A B ρ p ∧ (A - ρ • B).PosSemidef := by
  constructor
  · intro hmin
    have hBsymm : B.IsSymm := hB.isHermitian
    obtain ⟨ρ, hρ, _, _⟩ := isMinOn_quadForm_imp_isGenEigenvec_min_eigenvalue hA hBsymm hm hp hmin
    refine ⟨ρ, hρ, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_⟩
    · change (A - ρ • B).IsSymm
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hA.eq, hBsymm.eq]
    · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      have hvB_nn : 0 ≤ dotProduct v (B.mulVec v) := by
        simpa [star_trivial] using hB.dotProduct_mulVec_nonneg v
      rcases eq_or_lt_of_le hvB_nn with hvB0 | hvB_pos
      · have hvB : dotProduct v (B.mulVec v) = 0 := hvB0.symm
        have hBv : B.mulVec v = 0 := posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hB hvB
        rw [hvB, mul_zero, sub_zero]
        by_contra hlt
        push Not at hlt
        have hmem : ∀ t : ℝ, p + t • v ∈ {u | dotProduct u (B.mulVec u) = m} := fun t ↦ by
          change dotProduct (p + t • v) (B.mulVec (p + t • v)) = m
          have hBp : dotProduct v (B.mulVec p) = 0 := by
            rw [dotProduct_mulVec_comm_of_isSymm hBsymm v p, hBv, dotProduct_zero]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hBv, smul_zero, add_zero,
            add_dotProduct, smul_dotProduct, smul_eq_mul, hBp, mul_zero, add_zero, hp]
        set t : ℝ := (2 * |dotProduct v (A.mulVec p)| + 1) / (-dotProduct v (A.mulVec v))
        have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hlt)
        have hle : dotProduct p (A.mulVec p) ≤
            dotProduct (p + t • v) (A.mulVec (p + t • v)) := hmin (hmem t)
        have hquadA : dotProduct (p + t • v) (A.mulVec (p + t • v)) =
            dotProduct p (A.mulVec p) + 2 * t * dotProduct v (A.mulVec p) +
              t ^ 2 * dotProduct v (A.mulVec v) := by
          have hcomm : dotProduct p (A.mulVec v) = dotProduct v (A.mulVec p) :=
            dotProduct_mulVec_comm_of_isSymm hA p v
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomm]
          ring
        have ht_mul : t ^ 2 * dotProduct v (A.mulVec v) =
            -(t * (2 * |dotProduct v (A.mulVec p)| + 1)) := by
          have ht_eq : t * (-dotProduct v (A.mulVec v)) =
              2 * |dotProduct v (A.mulVec p)| + 1 :=
            div_mul_cancel₀ _ (neg_pos.mpr hlt).ne'
          calc t ^ 2 * dotProduct v (A.mulVec v)
              = -(t * (t * (-dotProduct v (A.mulVec v)))) := by ring
            _ = -(t * (2 * |dotProduct v (A.mulVec p)| + 1)) := by rw [ht_eq]
        have hlin : 2 * t * dotProduct v (A.mulVec p) ≤
            2 * t * |dotProduct v (A.mulVec p)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        rw [hquadA] at hle
        linarith
      · set c : ℝ := Real.sqrt (m / dotProduct v (B.mulVec v))
        have hc_sq : c * c = m / dotProduct v (B.mulVec v) := by
          rw [← sq, Real.sq_sqrt (div_nonneg hm.le hvB_pos.le)]
        have hcv_mem : c • v ∈ {u | dotProduct u (B.mulVec u) = m} := by
          change dotProduct (c • v) (B.mulVec (c • v)) = m
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            ← mul_assoc, hc_sq, div_mul_cancel₀ _ hvB_pos.ne']
        have hle : dotProduct p (A.mulVec p) ≤ dotProduct (c • v) (A.mulVec (c • v)) :=
          hmin hcv_mem
        rw [isGenEigenvec_rayleigh_eq hρ, hp, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, hc_sq] at hle
        have hscaled : ρ * dotProduct v (B.mulVec v) ≤ dotProduct v (A.mulVec v) := by
          have hmul : ρ * m * dotProduct v (B.mulVec v) ≤ m * dotProduct v (A.mulVec v) := by
            have := mul_le_mul_of_nonneg_right hle hvB_pos.le
            rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hvB_pos.ne'] at this
          have hmul' : m * (ρ * dotProduct v (B.mulVec v)) ≤ m * dotProduct v (A.mulVec v) := by
            linarith
          exact le_of_mul_le_mul_left hmul' hm
        linarith
  · rintro ⟨ρ, hρ, hpsd⟩
    exact isMinOn_quadForm_of_isGenEigenvec_posSemidef hp hρ hpsd

/-- **Section II Linear GE Generalized Eigenvalue Stationarity (`\eqref{Eq:EigGElinear}`)**:
any regular constrained minimizer $\mathbf{p}$ of $\mathbf{p}^T \mathbf{X}\mathbf{L}\mathbf{X}^T
\mathbf{p}$ subject to $\mathbf{p}^T \mathbf{X}\mathbf{B}\mathbf{X}^T \mathbf{p} = m$ satisfies
$(\mathbf{X}\mathbf{L}\mathbf{X}^T)\mathbf{p} =
  \rho(\mathbf{X}\mathbf{B}\mathbf{X}^T)\mathbf{p}$. -/
theorem isMinOn_linearGE_imp_isGenEigenvec {D N : ℕ} {L B : Matrix (Fin N) (Fin N) ℝ}
    (hL : L.IsSymm) (hB : B.IsSymm) (X : Matrix (Fin D) (Fin N) ℝ) (m : ℝ) {p : Fin D → ℝ}
    (hp : linearGEObjective X B p = m)
    (hmin : IsMinOn (linearGEObjective X L) {q : Fin D → ℝ | linearGEObjective X B q = m} p)
    (hreg : (X * B * Xᵀ).mulVec p ≠ 0) :
    ∃ ρ : ℝ, IsGenEigenvec (X * L * Xᵀ) (X * B * Xᵀ) ρ p :=
  isMinOn_quadForm_imp_isGenEigenvec
    (isSymm_mul_mul_transpose X hL) (isSymm_mul_mul_transpose X hB) m hp hmin hreg

/-- **Minimal generalized eigenvalue property for Linear GE** (line 654): when `0 < m`, any
constrained minimizer `p` of `linearGEObjective X L` on `linearGEObjective X B q = m` attains the
minimal generalized eigenvalue among pairs `(ρ', q)` with `0 < linearGEObjective X B q`, nonnegative
whenever `X * L * Xᵀ` is positive semidefinite, and strictly positive whenever `X * L * Xᵀ` is
positive definite. -/
theorem isMinOn_linearGE_imp_isGenEigenvec_min_eigenvalue {D N : ℕ}
    {L B : Matrix (Fin N) (Fin N) ℝ} (hL : L.IsSymm) (hB : B.IsSymm)
    (X : Matrix (Fin D) (Fin N) ℝ) {m : ℝ} (hm : 0 < m) {p : Fin D → ℝ}
    (hp : linearGEObjective X B p = m)
    (hmin : IsMinOn (linearGEObjective X L) {q : Fin D → ℝ | linearGEObjective X B q = m} p) :
    ∃ ρ : ℝ, IsGenEigenvec (X * L * Xᵀ) (X * B * Xᵀ) ρ p ∧
      (∀ (ρ' : ℝ) (q : Fin D → ℝ), IsGenEigenvec (X * L * Xᵀ) (X * B * Xᵀ) ρ' q →
        0 < linearGEObjective X B q → ρ ≤ ρ') ∧
      ((X * L * Xᵀ).PosSemidef → 0 ≤ ρ) ∧
      ((X * L * Xᵀ).PosDef → 0 < ρ) :=
  isMinOn_quadForm_imp_isGenEigenvec_min_eigenvalue
    (isSymm_mul_mul_transpose X hL) (isSymm_mul_mul_transpose X hB) hm hp hmin

/-- **Section II Linear GE Generalized Eigenvalue Equivalence (`\eqref{Eq:EigGElinear}`)**:
for symmetric `L`, positive semidefinite `B`, and `0 < m`, `p` minimizes `linearGEObjective X L` on
`{q | linearGEObjective X B q = m}` iff there exists `ρ` such that `p` is a generalized eigenvector
of `(X * L * Xᵀ, X * B * Xᵀ)` with eigenvalue `ρ` and `(X * L * Xᵀ) - ρ • (X * B * Xᵀ)` is
positive semidefinite. -/
theorem isMinOn_linearGE_iff_isGenEigenvec_posSemidef {D N : ℕ}
    {L B : Matrix (Fin N) (Fin N) ℝ} (hL : L.IsSymm) (hB : B.PosSemidef)
    (X : Matrix (Fin D) (Fin N) ℝ) {m : ℝ} (hm : 0 < m) {p : Fin D → ℝ}
    (hp : linearGEObjective X B p = m) :
    IsMinOn (linearGEObjective X L) {q | linearGEObjective X B q = m} p ↔
      ∃ ρ : ℝ, IsGenEigenvec (X * L * Xᵀ) (X * B * Xᵀ) ρ p ∧
        ((X * L * Xᵀ) - ρ • (X * B * Xᵀ)).PosSemidef :=
  isMinOn_quadForm_iff_isGenEigenvec_posSemidef
    (isSymm_mul_mul_transpose X hL) (posSemidef_mul_mul_transpose X hB) hm hp

/-- **Section II & Line 741 Kernel / NGEU Generalized Eigenvalue Stationarity
(`\eqref{Eq:EigGEkernel}`)**: any regular constrained minimizer $\boldsymbol{\alpha}$ of
$\boldsymbol{\alpha}^T \mathbf{K}\mathbf{L}\mathbf{K}^T \boldsymbol{\alpha}$ subject to
$\boldsymbol{\alpha}^T \mathbf{K}\mathbf{B}\mathbf{K}^T \boldsymbol{\alpha} = m$ satisfies
$(\mathbf{K}\mathbf{L}\mathbf{K}^T)\boldsymbol{\alpha} =
\rho(\mathbf{K}\mathbf{B}\mathbf{K}^T)\boldsymbol{\alpha}$. -/
theorem isMinOn_kernelQuadObjective_imp_isGenEigenvec {N : ℕ} {L B : Matrix (Fin N) (Fin N) ℝ}
    (hL : L.IsSymm) (hB : B.IsSymm) (K : Matrix (Fin N) (Fin N) ℝ) (m : ℝ) {α : Fin N → ℝ}
    (hα : kernelQuadObjective K B α = m)
    (hmin : IsMinOn (kernelQuadObjective K L) {β : Fin N → ℝ | kernelQuadObjective K B β = m} α)
    (hreg : (K * B * Kᵀ).mulVec α ≠ 0) :
    ∃ ρ : ℝ, IsGenEigenvec (K * L * Kᵀ) (K * B * Kᵀ) ρ α :=
  isMinOn_quadForm_imp_isGenEigenvec
    (isSymm_mul_mul_transpose K hL) (isSymm_mul_mul_transpose K hB) m hα hmin hreg

/-- **Minimal generalized eigenvalue property for Kernel GE** (line 667): when `0 < m`, any
constrained minimizer `α` of `kernelQuadObjective K L` on `kernelQuadObjective K B β = m` attains
the minimal generalized eigenvalue among pairs `(ρ', β)` with `0 < kernelQuadObjective K B β`,
nonnegative whenever `K * L * Kᵀ` is positive semidefinite, and strictly positive whenever
`K * L * Kᵀ` is positive definite. -/
theorem isMinOn_kernelQuadObjective_imp_isGenEigenvec_min_eigenvalue {N : ℕ}
    {L B : Matrix (Fin N) (Fin N) ℝ} (hL : L.IsSymm) (hB : B.IsSymm)
    (K : Matrix (Fin N) (Fin N) ℝ) {m : ℝ} (hm : 0 < m) {α : Fin N → ℝ}
    (hα : kernelQuadObjective K B α = m)
    (hmin : IsMinOn (kernelQuadObjective K L) {β : Fin N → ℝ | kernelQuadObjective K B β = m} α) :
    ∃ ρ : ℝ, IsGenEigenvec (K * L * Kᵀ) (K * B * Kᵀ) ρ α ∧
      (∀ (ρ' : ℝ) (β : Fin N → ℝ), IsGenEigenvec (K * L * Kᵀ) (K * B * Kᵀ) ρ' β →
        0 < kernelQuadObjective K B β → ρ ≤ ρ') ∧
      ((K * L * Kᵀ).PosSemidef → 0 ≤ ρ) ∧
      ((K * L * Kᵀ).PosDef → 0 < ρ) :=
  isMinOn_quadForm_imp_isGenEigenvec_min_eigenvalue
    (isSymm_mul_mul_transpose K hL) (isSymm_mul_mul_transpose K hB) hm hα hmin

/-- **Section II Kernel GE Generalized Eigenvalue Equivalence (`\eqref{Eq:EigGEkernel}`)**:
for symmetric `L`, positive semidefinite `B`, and `0 < m`, `α` minimizes `kernelQuadObjective K L`
on `{β | kernelQuadObjective K B β = m}` iff there exists `ρ` such that `α` is a generalized
eigenvector of `(K * L * Kᵀ, K * B * Kᵀ)` with eigenvalue `ρ` and
`(K * L * Kᵀ) - ρ • (K * B * Kᵀ)` is positive semidefinite. -/
theorem isMinOn_kernelQuadObjective_iff_isGenEigenvec_posSemidef {N : ℕ}
    {L B : Matrix (Fin N) (Fin N) ℝ} (hL : L.IsSymm) (hB : B.PosSemidef)
    (K : Matrix (Fin N) (Fin N) ℝ) {m : ℝ} (hm : 0 < m) {α : Fin N → ℝ}
    (hα : kernelQuadObjective K B α = m) :
    IsMinOn (kernelQuadObjective K L) {β | kernelQuadObjective K B β = m} α ↔
      ∃ ρ : ℝ, IsGenEigenvec (K * L * Kᵀ) (K * B * Kᵀ) ρ α ∧
        ((K * L * Kᵀ) - ρ • (K * B * Kᵀ)).PosSemidef :=
  isMinOn_quadForm_iff_isGenEigenvec_posSemidef
    (isSymm_mul_mul_transpose K hL) (posSemidef_mul_mul_transpose K hB) hm hα

/-- **Section II RKHS-Norm Branch Generalized Eigenvalue Stationarity (`\eqref{Eq:EigGEkernel}`)**:
any regular constrained minimizer $\boldsymbol{\alpha}$ of
$\boldsymbol{\alpha}^T \mathbf{K}\mathbf{L}\mathbf{K}^T \boldsymbol{\alpha}$ subject to
$\boldsymbol{\alpha}^T \mathbf{K} \boldsymbol{\alpha} = m$ satisfies
$(\mathbf{K}\mathbf{L}\mathbf{K}^T)\boldsymbol{\alpha} = \rho\,\mathbf{K}\boldsymbol{\alpha}$. -/
theorem isMinOn_kernelNorm_imp_isGenEigenvec {N : ℕ} {L K : Matrix (Fin N) (Fin N) ℝ}
    (hL : L.IsSymm) (hK : K.IsSymm) (m : ℝ) {α : Fin N → ℝ}
    (hα : kernelNormQuad K α = m)
    (hmin : IsMinOn (kernelQuadObjective K L) {β : Fin N → ℝ | kernelNormQuad K β = m} α)
    (hreg : K.mulVec α ≠ 0) :
    ∃ ρ : ℝ, IsGenEigenvec (K * L * Kᵀ) K ρ α :=
  isMinOn_quadForm_imp_isGenEigenvec (isSymm_mul_mul_transpose K hL) hK m hα hmin hreg

/-- **Minimal generalized eigenvalue property for the RKHS-Norm Branch** (line 667): when `0 < m`,
any constrained minimizer `α` of `kernelQuadObjective K L` on `kernelNormQuad K β = m` attains the
minimal generalized eigenvalue among pairs `(ρ', β)` with `0 < kernelNormQuad K β`, nonnegative
whenever `K * L * Kᵀ` is positive semidefinite, and strictly positive whenever `K * L * Kᵀ` is
positive definite. -/
theorem isMinOn_kernelNorm_imp_isGenEigenvec_min_eigenvalue {N : ℕ}
    {L K : Matrix (Fin N) (Fin N) ℝ} (hL : L.IsSymm) (hK : K.IsSymm)
    {m : ℝ} (hm : 0 < m) {α : Fin N → ℝ}
    (hα : kernelNormQuad K α = m)
    (hmin : IsMinOn (kernelQuadObjective K L) {β : Fin N → ℝ | kernelNormQuad K β = m} α) :
    ∃ ρ : ℝ, IsGenEigenvec (K * L * Kᵀ) K ρ α ∧
      (∀ (ρ' : ℝ) (β : Fin N → ℝ), IsGenEigenvec (K * L * Kᵀ) K ρ' β →
        0 < kernelNormQuad K β → ρ ≤ ρ') ∧
      ((K * L * Kᵀ).PosSemidef → 0 ≤ ρ) ∧
      ((K * L * Kᵀ).PosDef → 0 < ρ) :=
  isMinOn_quadForm_imp_isGenEigenvec_min_eigenvalue (isSymm_mul_mul_transpose K hL) hK hm hα hmin

/-- **Section II RKHS-Norm Branch Generalized Eigenvalue Equivalence (`\eqref{Eq:EigGEkernel}`)**:
for symmetric `L`, positive semidefinite `K`, and `0 < m`, `α` minimizes `kernelQuadObjective K L`
on `{β | kernelNormQuad K β = m}` iff there exists `ρ` such that `α` is a generalized eigenvector
of `(K * L * Kᵀ, K)` with eigenvalue `ρ` and `(K * L * Kᵀ) - ρ • K` is positive semidefinite. -/
theorem isMinOn_kernelNorm_iff_isGenEigenvec_posSemidef {N : ℕ}
    {L K : Matrix (Fin N) (Fin N) ℝ} (hL : L.IsSymm) (hK : K.PosSemidef)
    {m : ℝ} (hm : 0 < m) {α : Fin N → ℝ} (hα : kernelNormQuad K α = m) :
    IsMinOn (kernelQuadObjective K L) {β | kernelNormQuad K β = m} α ↔
      ∃ ρ : ℝ, IsGenEigenvec (K * L * Kᵀ) K ρ α ∧ ((K * L * Kᵀ) - ρ • K).PosSemidef :=
  isMinOn_quadForm_iff_isGenEigenvec_posSemidef (isSymm_mul_mul_transpose K hL) hK hm hα

private lemma rowSqSum_le_one_of_transpose_mul_self_eq_one {N d : ℕ}
    {C : Matrix (Fin N) (Fin d) ℝ} (hC : Cᵀ * C = 1) (i : Fin N) :
    ∑ k : Fin d, C i k ^ 2 ≤ 1 := by
  let P : Matrix (Fin N) (Fin N) ℝ := 1 - C * Cᵀ
  have hP_symm : Pᵀ = P := by
    simp only [P, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hP_idem : Pᵀ * P = P := by
    rw [hP_symm]
    calc P * P
        = (1 - C * Cᵀ) * (1 - C * Cᵀ) := rfl
      _ = 1 - C * Cᵀ - C * Cᵀ + C * (Cᵀ * C) * Cᵀ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
      _ = P := by
          rw [hC, Matrix.mul_one]
          simp only [P]
          abel
  have hdiag_nn : 0 ≤ (Pᵀ * P) i i := by
    have hsum : (Pᵀ * P) i i = ∑ j : Fin N, P j i ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [hsum]
    exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hP_diag : P i i = 1 - ∑ k : Fin d, C i k ^ 2 := by
    simp only [P, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.transpose_apply,
      sq]
  rw [hP_idem, hP_diag] at hdiag_nn
  linarith

private lemma sum_castLE_le_sum_mul_of_monotone {N d : ℕ} (hd : d ≤ N) {eig w : Fin N → ℝ}
    (heig : Monotone eig) (hw_nn : ∀ i, 0 ≤ w i) (hw_le : ∀ i, w i ≤ 1)
    (hw_sum : ∑ i : Fin N, w i = d) :
    ∑ k : Fin d, eig (Fin.castLE hd k) ≤ ∑ i : Fin N, w i * eig i := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hw0 : ∀ i, w i = 0 := fun i ↦ by
      have h0 : ∑ j : Fin N, w j = 0 := by simpa using hw_sum
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw_nn j).mp h0 i (Finset.mem_univ i)
    simp [hw0]
  · let m₀ : Fin N := ⟨d - 1, by omega⟩
    let c : ℝ := eig m₀
    let S : Finset (Fin N) := Finset.univ.map (Fin.castLEEmb hd)
    have hS_sum : ∑ i ∈ S, (eig i - c) = (∑ k : Fin d, eig (Fin.castLE hd k)) - (d : ℝ) * c := by
      rw [Finset.sum_map, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rfl
    have h_term : ∀ i : Fin N, (if i ∈ S then eig i - c else 0) ≤ w i * (eig i - c) := by
      intro i
      split_ifs with hi
      · obtain ⟨k, _, hk_eq⟩ := Finset.mem_map.mp hi
        have hik : i ≤ m₀ := by
          change (i : ℕ) ≤ d - 1
          have : (i : ℕ) = k := by simpa using congrArg Fin.val hk_eq.symm
          omega
        have hle : eig i ≤ c := heig hik
        have hprod : 0 ≤ (1 - w i) * (c - eig i) :=
          mul_nonneg (sub_nonneg.mpr (hw_le _)) (sub_nonneg.mpr hle)
        linarith
      · have hnotlt : ¬ (i : ℕ) < d := fun hlt ↦
          hi (Finset.mem_map.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have hmi : m₀ ≤ i := by
          change d - 1 ≤ (i : ℕ)
          omega
        exact mul_nonneg (hw_nn i) (sub_nonneg.mpr (heig hmi))
    have hsum_le : (∑ i : Fin N, if i ∈ S then eig i - c else 0) ≤
        ∑ i : Fin N, w i * (eig i - c) :=
      Finset.sum_le_sum fun i _ ↦ h_term i
    have hlhs : (∑ i : Fin N, if i ∈ S then eig i - c else 0) =
        (∑ k : Fin d, eig (Fin.castLE hd k)) - (d : ℝ) * c := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hS_sum]
    have hrhs : (∑ i : Fin N, w i * (eig i - c)) = (∑ i : Fin N, w i * eig i) - (d : ℝ) * c := by
      have hsplit : ∀ i : Fin N, w i * (eig i - c) = w i * eig i - w i * c := fun i ↦ by ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum]
    linarith

/-- **Multi-dimensional ($d \ge 1$) generalized eigenbasis trace minimization** (lines 654 & 667):
given a complete $\mathbf{B}$-orthonormal generalized eigenbasis `U` with monotonically ordered
eigenvalues `eig`, the top-$d$ eigenvector matrix `V₀` is a generalized eigenmatrix with
`V₀ᵀ B V₀ = 1`, attains trace $\sum_{k=1}^d \rho_k$, and globally minimizes
$\mathrm{Tr}(\mathbf{V}^T \mathbf{A} \mathbf{V})$ over
$\{ \mathbf{V} \mid \mathbf{V}^T \mathbf{B} \mathbf{V} = \mathbf{I}_d \}$. -/
theorem isMinOn_trace_quadForm_of_isGenEigenBasis {N d : ℕ} (hd : d ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ} {eig : Fin N → ℝ}
    (hU : IsGenEigenMatrix A B eig U) (hU_orth : Uᵀ * B * U = 1) (heig : Monotone eig) :
    let V₀ : Matrix (Fin N) (Fin d) ℝ := Matrix.of fun i (k : Fin d) ↦ U i (Fin.castLE hd k)
    let ρ₀ : Fin d → ℝ := fun k ↦ eig (Fin.castLE hd k)
    IsGenEigenMatrix A B ρ₀ V₀ ∧
      V₀ᵀ * B * V₀ = 1 ∧
      Matrix.trace (V₀ᵀ * A * V₀) = ∑ k : Fin d, ρ₀ k ∧
      IsMinOn (fun V : Matrix (Fin N) (Fin d) ℝ ↦ Matrix.trace (Vᵀ * A * V))
        {V | Vᵀ * B * V = 1} V₀ := by
  intro V₀ ρ₀
  have hV₀ : IsGenEigenMatrix A B ρ₀ V₀ := fun k ↦ by
    have hcol : V₀.col k = U.col (Fin.castLE hd k) := rfl
    rw [hcol]
    exact hU (Fin.castLE hd k)
  have hV₀_orth : V₀ᵀ * B * V₀ = 1 := by
    ext k l
    have hentry : (V₀ᵀ * B * V₀) k l = (Uᵀ * B * U) (Fin.castLE hd k) (Fin.castLE hd l) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, V₀]
    rw [hentry, hU_orth]
    simp only [Matrix.one_apply, Fin.ext_iff, Fin.val_castLE]
  have hV₀_trace : Matrix.trace (V₀ᵀ * A * V₀) = ∑ k : Fin d, ρ₀ k := by
    rw [isGenEigenMatrix_trace_rayleigh_eq hV₀]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : dotProduct (V₀.col k) (B.mulVec (V₀.col k)) = 1 := by
      have hdiag : dotProduct (V₀.col k) (B.mulVec (V₀.col k)) = (V₀ᵀ * B * V₀) k k := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.col_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hdiag, hV₀_orth, Matrix.one_apply_eq]
    rw [hk, mul_one]
  refine ⟨hV₀, hV₀_orth, hV₀_trace, ?_⟩
  intro V hV
  change Matrix.trace (V₀ᵀ * A * V₀) ≤ Matrix.trace (Vᵀ * A * V)
  rw [hV₀_trace]
  have hUBU : U * (Uᵀ * B) = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin N))).mp
      (by simpa [Matrix.mul_assoc] using hU_orth)
  let C : Matrix (Fin N) (Fin d) ℝ := Uᵀ * B * V
  have hUC : U * C = V := by
    calc U * C = (U * (Uᵀ * B)) * V := by simp only [C, Matrix.mul_assoc]
      _ = V := by rw [hUBU, Matrix.one_mul]
  have hCTC : Cᵀ * C = 1 := by
    calc Cᵀ * C = Cᵀ * (Uᵀ * B * U) * C := by rw [hU_orth, Matrix.mul_one]
      _ = (U * C)ᵀ * B * (U * C) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Vᵀ * B * V := by rw [hUC]
      _ = 1 := hV
  have hAU : A * U = B * U * Matrix.diagonal eig := hU.mul_eq_mul_diagonal
  have hUAU : Uᵀ * A * U = Matrix.diagonal eig := by
    calc Uᵀ * A * U = Uᵀ * (A * U) := by rw [Matrix.mul_assoc]
      _ = (Uᵀ * B * U) * Matrix.diagonal eig := by
          rw [hAU]
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal eig := by rw [hU_orth, Matrix.one_mul]
  have hVAV : Vᵀ * A * V = Cᵀ * Matrix.diagonal eig * C := by
    calc Vᵀ * A * V = (U * C)ᵀ * A * (U * C) := by rw [hUC]
      _ = Cᵀ * (Uᵀ * A * U) * C := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Cᵀ * Matrix.diagonal eig * C := by rw [hUAU]
  let w : Fin N → ℝ := fun i ↦ ∑ k : Fin d, C i k ^ 2
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hw_le : ∀ i, w i ≤ 1 := rowSqSum_le_one_of_transpose_mul_self_eq_one hCTC
  have hw_sum : ∑ i : Fin N, w i = d := by
    calc ∑ i : Fin N, w i
        = ∑ k : Fin d, ∑ i : Fin N, C i k * C i k := by
            simp only [w, sq]
            exact Finset.sum_comm
      _ = ∑ k : Fin d, (Cᵀ * C) k k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ k : Fin d, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hCTC, Matrix.one_apply_eq]
      _ = d := by simp
  have htrace_C : Matrix.trace (Cᵀ * Matrix.diagonal eig * C) = ∑ i : Fin N, w i * eig i := by
    rw [Matrix.trace]
    have hdiag : ∀ k : Fin d, (Cᵀ * Matrix.diagonal eig * C).diag k =
        ∑ i : Fin N, C i k ^ 2 * eig i := fun k ↦ by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hdiag]
    rw [Finset.sum_comm]
    simp only [w, Finset.sum_mul]
  rw [hVAV, htrace_C]
  exact sum_castLE_le_sum_mul_of_monotone hd heig hw_nn hw_le hw_sum

/-- **Multi-dimensional ($d \ge 1$) Linear GE trace minimization** (line 654): selecting the $d$
smallest-eigenvalue columns of a $(\mathbf{X}\mathbf{B}\mathbf{X}^T)$-orthonormal generalized
eigenbasis of $(\mathbf{X}\mathbf{L}\mathbf{X}^T, \mathbf{X}\mathbf{B}\mathbf{X}^T)$ globally
minimizes $\sum_{k=1}^d \mathbf{p}_k^T \mathbf{X}\mathbf{L}\mathbf{X}^T \mathbf{p}_k$ subject to
$\mathbf{P}^T (\mathbf{X}\mathbf{B}\mathbf{X}^T) \mathbf{P} = \mathbf{I}_d$. -/
theorem isMinOn_trace_linearGE_of_isGenEigenBasis {D N d : ℕ} (hd : d ≤ D)
    {L B : Matrix (Fin N) (Fin N) ℝ} (X : Matrix (Fin D) (Fin N) ℝ)
    {U : Matrix (Fin D) (Fin D) ℝ} {eig : Fin D → ℝ}
    (hU : IsGenEigenMatrix (X * L * Xᵀ) (X * B * Xᵀ) eig U)
    (hU_orth : Uᵀ * (X * B * Xᵀ) * U = 1) (heig : Monotone eig) :
    let P₀ : Matrix (Fin D) (Fin d) ℝ := Matrix.of fun i (k : Fin d) ↦ U i (Fin.castLE hd k)
    let ρ₀ : Fin d → ℝ := fun k ↦ eig (Fin.castLE hd k)
    IsGenEigenMatrix (X * L * Xᵀ) (X * B * Xᵀ) ρ₀ P₀ ∧
      P₀ᵀ * (X * B * Xᵀ) * P₀ = 1 ∧
      (∑ k : Fin d, linearGEObjective X L (P₀.col k)) = ∑ k : Fin d, ρ₀ k ∧
      IsMinOn (fun P : Matrix (Fin D) (Fin d) ℝ ↦ ∑ k : Fin d, linearGEObjective X L (P.col k))
        {P | Pᵀ * (X * B * Xᵀ) * P = 1} P₀ := by
  intro P₀ ρ₀
  obtain ⟨hP₀, hP₀_orth, hP₀_trace, hP₀_min⟩ :=
    isMinOn_trace_quadForm_of_isGenEigenBasis hd hU hU_orth heig
  refine ⟨hP₀, hP₀_orth, ?_, ?_⟩
  · simpa only [linearGEObjective_def, ← trace_transpose_mul_mul_eq_sum] using hP₀_trace
  · intro P hP
    change ∑ k : Fin d, linearGEObjective X L (P₀.col k) ≤
      ∑ k : Fin d, linearGEObjective X L (P.col k)
    have hle : Matrix.trace (P₀ᵀ * (X * L * Xᵀ) * P₀) ≤ Matrix.trace (Pᵀ * (X * L * Xᵀ) * P) :=
      hP₀_min hP
    simpa only [linearGEObjective_def, ← trace_transpose_mul_mul_eq_sum] using hle

/-- **Multi-dimensional ($d \ge 1$) Kernel GE trace minimization** (line 667): selecting the $d$
smallest-eigenvalue columns of a $(\mathbf{K}\mathbf{B}\mathbf{K}^T)$-orthonormal generalized
eigenbasis of $(\mathbf{K}\mathbf{L}\mathbf{K}^T, \mathbf{K}\mathbf{B}\mathbf{K}^T)$ globally
minimizes $\sum_{k=1}^d \boldsymbol{\alpha}_k^T \mathbf{K}\mathbf{L}\mathbf{K}^T
\boldsymbol{\alpha}_k$ subject to $\mathbf{A}^T (\mathbf{K}\mathbf{B}\mathbf{K}^T) \mathbf{A} =
\mathbf{I}_d$. -/
theorem isMinOn_trace_kernelQuad_of_isGenEigenBasis {N d : ℕ} (hd : d ≤ N)
    {L B : Matrix (Fin N) (Fin N) ℝ} (K : Matrix (Fin N) (Fin N) ℝ)
    {U : Matrix (Fin N) (Fin N) ℝ} {eig : Fin N → ℝ}
    (hU : IsGenEigenMatrix (K * L * Kᵀ) (K * B * Kᵀ) eig U)
    (hU_orth : Uᵀ * (K * B * Kᵀ) * U = 1) (heig : Monotone eig) :
    let V₀ : Matrix (Fin N) (Fin d) ℝ := Matrix.of fun i (k : Fin d) ↦ U i (Fin.castLE hd k)
    let ρ₀ : Fin d → ℝ := fun k ↦ eig (Fin.castLE hd k)
    IsGenEigenMatrix (K * L * Kᵀ) (K * B * Kᵀ) ρ₀ V₀ ∧
      V₀ᵀ * (K * B * Kᵀ) * V₀ = 1 ∧
      (∑ k : Fin d, kernelQuadObjective K L (V₀.col k)) = ∑ k : Fin d, ρ₀ k ∧
      IsMinOn (fun V : Matrix (Fin N) (Fin d) ℝ ↦ ∑ k : Fin d, kernelQuadObjective K L (V.col k))
        {V | Vᵀ * (K * B * Kᵀ) * V = 1} V₀ := by
  intro V₀ ρ₀
  obtain ⟨hV₀, hV₀_orth, hV₀_trace, hV₀_min⟩ :=
    isMinOn_trace_quadForm_of_isGenEigenBasis hd hU hU_orth heig
  refine ⟨hV₀, hV₀_orth, ?_, ?_⟩
  · simpa only [kernelQuadObjective_def, ← trace_transpose_mul_mul_eq_sum] using hV₀_trace
  · intro V hV
    change ∑ k : Fin d, kernelQuadObjective K L (V₀.col k) ≤
      ∑ k : Fin d, kernelQuadObjective K L (V.col k)
    have hle : Matrix.trace (V₀ᵀ * (K * L * Kᵀ) * V₀) ≤ Matrix.trace (Vᵀ * (K * L * Kᵀ) * V) :=
      hV₀_min hV
    simpa only [kernelQuadObjective_def, ← trace_transpose_mul_mul_eq_sum] using hle

/-- **Multi-dimensional ($d \ge 1$) Kernel GE RKHS-norm trace minimization** (line 667): selecting
the $d$ smallest-eigenvalue columns of a $\mathbf{K}$-orthonormal generalized eigenbasis of
$(\mathbf{K}\mathbf{L}\mathbf{K}^T, \mathbf{K})$ globally minimizes
$\sum_{k=1}^d \boldsymbol{\alpha}_k^T \mathbf{K}\mathbf{L}\mathbf{K}^T \boldsymbol{\alpha}_k$
subject to $\mathbf{A}^T \mathbf{K} \mathbf{A} = \mathbf{I}_d$. -/
theorem isMinOn_trace_kernelNorm_of_isGenEigenBasis {N d : ℕ} (hd : d ≤ N)
    {L K : Matrix (Fin N) (Fin N) ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ} {eig : Fin N → ℝ}
    (hU : IsGenEigenMatrix (K * L * Kᵀ) K eig U)
    (hU_orth : Uᵀ * K * U = 1) (heig : Monotone eig) :
    let V₀ : Matrix (Fin N) (Fin d) ℝ := Matrix.of fun i (k : Fin d) ↦ U i (Fin.castLE hd k)
    let ρ₀ : Fin d → ℝ := fun k ↦ eig (Fin.castLE hd k)
    IsGenEigenMatrix (K * L * Kᵀ) K ρ₀ V₀ ∧
      V₀ᵀ * K * V₀ = 1 ∧
      (∑ k : Fin d, kernelQuadObjective K L (V₀.col k)) = ∑ k : Fin d, ρ₀ k ∧
      IsMinOn (fun V : Matrix (Fin N) (Fin d) ℝ ↦ ∑ k : Fin d, kernelQuadObjective K L (V.col k))
        {V | Vᵀ * K * V = 1} V₀ := by
  intro V₀ ρ₀
  obtain ⟨hV₀, hV₀_orth, hV₀_trace, hV₀_min⟩ :=
    isMinOn_trace_quadForm_of_isGenEigenBasis hd hU hU_orth heig
  refine ⟨hV₀, hV₀_orth, ?_, ?_⟩
  · simpa only [kernelQuadObjective_def, ← trace_transpose_mul_mul_eq_sum] using hV₀_trace
  · intro V hV
    change ∑ k : Fin d, kernelQuadObjective K L (V₀.col k) ≤
      ∑ k : Fin d, kernelQuadObjective K L (V.col k)
    have hle : Matrix.trace (V₀ᵀ * (K * L * Kᵀ) * V₀) ≤ Matrix.trace (Vᵀ * (K * L * Kᵀ) * V) :=
      hV₀_min hV
    simpa only [kernelQuadObjective_def, ← trace_transpose_mul_mul_eq_sum] using hle

private lemma exists_monotone_isGenEigenBasis_of_posDef {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    ∃ (U : Matrix (Fin N) (Fin N) ℝ) (eig : Fin N → ℝ),
      IsGenEigenMatrix A B eig U ∧ Uᵀ * B * U = 1 ∧ Monotone eig := by
  obtain ⟨V, d, hV, _⟩ := hB.exists_isPencilEigenbasis hA
  let σ : Equiv.Perm (Fin N) := Tuple.sort d
  let U : Matrix (Fin N) (Fin N) ℝ := V.submatrix id σ
  let eig : Fin N → ℝ := d ∘ σ
  have hU_orth : Uᵀ * B * U = 1 := hV.transpose_submatrix_mul_mul_eq_one σ.injective
  have hU_basis : Matrix.IsPencilEigenbasis A B U eig :=
    Matrix.isPencilEigenbasis_of_mulVec_cols hU_orth fun j ↦ hV.mulVec_col (σ j)
  exact ⟨U, eig, isGenEigenMatrix_of_isPencilEigenbasis hU_basis, hU_orth, Tuple.monotone_sort d⟩

/-- **Existence of a global 1-D constrained minimizer under `B.PosDef`**: for symmetric `A`,
positive definite `B`, nonempty index type `n`, and `0 < m`, there exists a generalized
eigenpair `(p, ρ)` attaining `pᵀ B p = m`, `(A - ρ • B).PosSemidef`, and global optimality on
`{v | vᵀ B v = m}`. -/
theorem exists_isMinOn_quadForm_of_posDef {n : Type*} [Fintype n] [Nonempty n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.PosDef) {m : ℝ} (hm : 0 < m) :
    ∃ (p : n → ℝ) (ρ : ℝ),
      dotProduct p (B.mulVec p) = m ∧
      IsGenEigenvec A B ρ p ∧
      (A - ρ • B).PosSemidef ∧
      IsMinOn (fun v ↦ dotProduct v (A.mulVec v)) {v | dotProduct v (B.mulVec v) = m} p := by
  classical
  obtain ⟨U, d, hU, hU_unit⟩ := hB.exists_isPencilEigenbasis hA
  obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_min_image d Finset.univ_nonempty
  let ρ : ℝ := d j₀
  let u : n → ℝ := fun i ↦ U i j₀
  let c : ℝ := Real.sqrt m
  let p : n → ℝ := c • u
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hm
  have hc_sq : c * c = m := by rw [← sq, Real.sq_sqrt hm.le]
  have hp_feas : dotProduct p (B.mulVec p) = m := by
    change dotProduct (c • u) (B.mulVec (c • u)) = m
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hc_sq, hU.col_dotProduct_mulVec_self j₀, mul_one]
  have hp_eig : IsGenEigenvec A B ρ p := by
    refine (isGenEigenvec_def A B ρ p).mpr ⟨smul_ne_zero hc_pos.ne' (hU.col_ne_zero j₀), ?_⟩
    change A.mulVec (c • u) = ρ • B.mulVec (c • u)
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hU.mulVec_col j₀, smul_comm]
  have hpsd : (A - ρ • B).PosSemidef := by
    have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
    obtain ⟨hU1, hU2⟩ := Matrix.isPencilEigenbasis_iff.mp hU
    have hdiag_eq : Uᵀ * (A - ρ • B) * U = Matrix.diagonal (fun j ↦ d j - ρ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hU2, hU1]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hcong : A - ρ • B = (U⁻¹)ᵀ * Matrix.diagonal (fun j ↦ d j - ρ) * U⁻¹ := by
      rw [Matrix.transpose_nonsing_inv]
      have hUt_det : IsUnit Uᵀ.det := by simpa only [Matrix.det_transpose] using hU_det
      calc A - ρ • B
          = (Uᵀ)⁻¹ * (Uᵀ * (A - ρ • B) * U) * U⁻¹ := by
              simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv U hU_det, Matrix.mul_one]
              simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Uᵀ hUt_det, Matrix.one_mul]
        _ = (Uᵀ)⁻¹ * Matrix.diagonal (fun j ↦ d j - ρ) * U⁻¹ := by rw [hdiag_eq]
    rw [hcong]
    have hD_psd : (Matrix.diagonal (fun j ↦ d j - ρ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun j ↦ sub_nonneg.mpr (hj₀ j (Finset.mem_univ j))
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD_psd.conjTranspose_mul_mul_same U⁻¹
  exact ⟨p, ρ, hp_feas, hp_eig, hpsd,
    isMinOn_quadForm_of_isGenEigenvec_posSemidef hp_feas hp_eig hpsd⟩

/-- **Existence of a global $d$-dimensional trace minimizer under `B.PosDef`**: for symmetric
`A`, positive definite `B`, and `d ≤ N`, there exists a `B`-orthonormal generalized eigenmatrix
`V₀` with monotone eigenvalues `ρ₀` globally minimizing `Tr(Vᵀ A V)` on `{V | Vᵀ B V = 1}`. -/
theorem exists_isMinOn_trace_quadForm_of_posDef {N d : ℕ} (hd : d ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    ∃ (V₀ : Matrix (Fin N) (Fin d) ℝ) (ρ₀ : Fin d → ℝ),
      Monotone ρ₀ ∧
      IsGenEigenMatrix A B ρ₀ V₀ ∧
      V₀ᵀ * B * V₀ = 1 ∧
      Matrix.trace (V₀ᵀ * A * V₀) = ∑ k : Fin d, ρ₀ k ∧
      IsMinOn (fun V : Matrix (Fin N) (Fin d) ℝ ↦ Matrix.trace (Vᵀ * A * V))
        {V | Vᵀ * B * V = 1} V₀ := by
  obtain ⟨U, eig, hU, hU_orth, heig⟩ := exists_monotone_isGenEigenBasis_of_posDef hA hB
  obtain ⟨hV₀, hV₀_orth, hV₀_trace, hV₀_min⟩ :=
    isMinOn_trace_quadForm_of_isGenEigenBasis hd hU hU_orth heig
  exact ⟨_, _, fun _ _ h ↦ heig h, hV₀, hV₀_orth, hV₀_trace, hV₀_min⟩

/-- **Existence of a global 1-D Linear GE minimizer** (`\eqref{Eq:CriterionGElinear}`,
`\eqref{Eq:EigGElinear}`): when `0 < D`, `L` is symmetric, `(X * B * Xᵀ).PosDef`, and `0 < m`,
there exists a generalized eigenpair `(p, ρ)` attaining `linearGEObjective X B p = m`,
`((X * L * Xᵀ) - ρ • (X * B * Xᵀ)).PosSemidef`, and global optimality. -/
theorem exists_isMinOn_linearGE_of_posDef {D N : ℕ} (hD : 0 < D)
    {L B : Matrix (Fin N) (Fin N) ℝ} (hL : L.IsSymm) (X : Matrix (Fin D) (Fin N) ℝ)
    (hXBX : (X * B * Xᵀ).PosDef) {m : ℝ} (hm : 0 < m) :
    ∃ (p : Fin D → ℝ) (ρ : ℝ),
      linearGEObjective X B p = m ∧
      IsGenEigenvec (X * L * Xᵀ) (X * B * Xᵀ) ρ p ∧
      ((X * L * Xᵀ) - ρ • (X * B * Xᵀ)).PosSemidef ∧
      IsMinOn (linearGEObjective X L) {q | linearGEObjective X B q = m} p := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  exact exists_isMinOn_quadForm_of_posDef (isSymm_mul_mul_transpose X hL) hXBX hm

/-- **Existence of a global $d$-dimensional Linear GE trace minimizer** (line 654): when `d ≤ D`,
`L` is symmetric, and `(X * B * Xᵀ).PosDef`, there exists a `(X * B * Xᵀ)`-orthonormal
generalized eigenmatrix `P₀` with monotone eigenvalues `ρ₀` globally minimizing
`∑ k, linearGEObjective X L (P.col k)` on `{P | Pᵀ * (X * B * Xᵀ) * P = 1}`. -/
theorem exists_isMinOn_trace_linearGE_of_posDef {D N d : ℕ} (hd : d ≤ D)
    {L B : Matrix (Fin N) (Fin N) ℝ} (hL : L.IsSymm) (X : Matrix (Fin D) (Fin N) ℝ)
    (hXBX : (X * B * Xᵀ).PosDef) :
    ∃ (P₀ : Matrix (Fin D) (Fin d) ℝ) (ρ₀ : Fin d → ℝ),
      Monotone ρ₀ ∧
      IsGenEigenMatrix (X * L * Xᵀ) (X * B * Xᵀ) ρ₀ P₀ ∧
      P₀ᵀ * (X * B * Xᵀ) * P₀ = 1 ∧
      (∑ k : Fin d, linearGEObjective X L (P₀.col k)) = ∑ k : Fin d, ρ₀ k ∧
      IsMinOn (fun P : Matrix (Fin D) (Fin d) ℝ ↦ ∑ k : Fin d, linearGEObjective X L (P.col k))
        {P | Pᵀ * (X * B * Xᵀ) * P = 1} P₀ := by
  obtain ⟨U, eig, hU, hU_orth, heig⟩ :=
    exists_monotone_isGenEigenBasis_of_posDef (isSymm_mul_mul_transpose X hL) hXBX
  obtain ⟨hP₀, hP₀_orth, hP₀_trace, hP₀_min⟩ :=
    isMinOn_trace_linearGE_of_isGenEigenBasis hd X hU hU_orth heig
  exact ⟨_, _, fun _ _ h ↦ heig h, hP₀, hP₀_orth, hP₀_trace, hP₀_min⟩

/-- **Existence of a global 1-D Kernel GE minimizer** (`\eqref{Eq:CriterionGEkernel}`,
`\eqref{Eq:EigGEkernel}`, line 741): when `0 < N`, `L` is symmetric, `(K * B * Kᵀ).PosDef`,
and `0 < m`, there exists a generalized eigenpair `(α, ρ)` attaining
`kernelQuadObjective K B α = m`, `((K * L * Kᵀ) - ρ • (K * B * Kᵀ)).PosSemidef`, and global
optimality. -/
theorem exists_isMinOn_kernelQuadObjective_of_posDef {N : ℕ} (hN : 0 < N)
    {L B : Matrix (Fin N) (Fin N) ℝ} (hL : L.IsSymm) (K : Matrix (Fin N) (Fin N) ℝ)
    (hKBK : (K * B * Kᵀ).PosDef) {m : ℝ} (hm : 0 < m) :
    ∃ (α : Fin N → ℝ) (ρ : ℝ),
      kernelQuadObjective K B α = m ∧
      IsGenEigenvec (K * L * Kᵀ) (K * B * Kᵀ) ρ α ∧
      ((K * L * Kᵀ) - ρ • (K * B * Kᵀ)).PosSemidef ∧
      IsMinOn (kernelQuadObjective K L) {β | kernelQuadObjective K B β = m} α := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact exists_isMinOn_quadForm_of_posDef (isSymm_mul_mul_transpose K hL) hKBK hm

/-- **Existence of a global $d$-dimensional Kernel GE trace minimizer** (line 667): when `d ≤ N`,
`L` is symmetric, and `(K * B * Kᵀ).PosDef`, there exists a `(K * B * Kᵀ)`-orthonormal
generalized eigenmatrix `V₀` with monotone eigenvalues `ρ₀` globally minimizing
`∑ k, kernelQuadObjective K L (V.col k)` on `{V | Vᵀ * (K * B * Kᵀ) * V = 1}`. -/
theorem exists_isMinOn_trace_kernelQuad_of_posDef {N d : ℕ} (hd : d ≤ N)
    {L B : Matrix (Fin N) (Fin N) ℝ} (hL : L.IsSymm) (K : Matrix (Fin N) (Fin N) ℝ)
    (hKBK : (K * B * Kᵀ).PosDef) :
    ∃ (V₀ : Matrix (Fin N) (Fin d) ℝ) (ρ₀ : Fin d → ℝ),
      Monotone ρ₀ ∧
      IsGenEigenMatrix (K * L * Kᵀ) (K * B * Kᵀ) ρ₀ V₀ ∧
      V₀ᵀ * (K * B * Kᵀ) * V₀ = 1 ∧
      (∑ k : Fin d, kernelQuadObjective K L (V₀.col k)) = ∑ k : Fin d, ρ₀ k ∧
      IsMinOn (fun V : Matrix (Fin N) (Fin d) ℝ ↦ ∑ k : Fin d, kernelQuadObjective K L (V.col k))
        {V | Vᵀ * (K * B * Kᵀ) * V = 1} V₀ := by
  obtain ⟨U, eig, hU, hU_orth, heig⟩ :=
    exists_monotone_isGenEigenBasis_of_posDef (isSymm_mul_mul_transpose K hL) hKBK
  obtain ⟨hV₀, hV₀_orth, hV₀_trace, hV₀_min⟩ :=
    isMinOn_trace_kernelQuad_of_isGenEigenBasis hd K hU hU_orth heig
  exact ⟨_, _, fun _ _ h ↦ heig h, hV₀, hV₀_orth, hV₀_trace, hV₀_min⟩

/-- **Existence of a global 1-D Kernel GE RKHS-norm minimizer** (`\eqref{Eq:CriterionGEkernel}`,
`\eqref{Eq:EigGEkernel}`): when `0 < N`, `L` is symmetric, `K.PosDef`, and `0 < m`, there
exists a generalized eigenpair `(α, ρ)` attaining `kernelNormQuad K α = m`,
`((K * L * Kᵀ) - ρ • K).PosSemidef`, and global optimality. -/
theorem exists_isMinOn_kernelNorm_of_posDef {N : ℕ} (hN : 0 < N)
    {L K : Matrix (Fin N) (Fin N) ℝ} (hL : L.IsSymm) (hK : K.PosDef) {m : ℝ} (hm : 0 < m) :
    ∃ (α : Fin N → ℝ) (ρ : ℝ),
      kernelNormQuad K α = m ∧
      IsGenEigenvec (K * L * Kᵀ) K ρ α ∧
      ((K * L * Kᵀ) - ρ • K).PosSemidef ∧
      IsMinOn (kernelQuadObjective K L) {β | kernelNormQuad K β = m} α := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact exists_isMinOn_quadForm_of_posDef (isSymm_mul_mul_transpose K hL) hK hm

/-- **Existence of a global $d$-dimensional Kernel GE RKHS-norm trace minimizer** (line 667):
when `d ≤ N`, `L` is symmetric, and `K.PosDef`, there exists a `K`-orthonormal generalized
eigenmatrix `V₀` with monotone eigenvalues `ρ₀` globally minimizing
`∑ k, kernelQuadObjective K L (V.col k)` on `{V | Vᵀ * K * V = 1}`. -/
theorem exists_isMinOn_trace_kernelNorm_of_posDef {N d : ℕ} (hd : d ≤ N)
    {L K : Matrix (Fin N) (Fin N) ℝ} (hL : L.IsSymm) (hK : K.PosDef) :
    ∃ (V₀ : Matrix (Fin N) (Fin d) ℝ) (ρ₀ : Fin d → ℝ),
      Monotone ρ₀ ∧
      IsGenEigenMatrix (K * L * Kᵀ) K ρ₀ V₀ ∧
      V₀ᵀ * K * V₀ = 1 ∧
      (∑ k : Fin d, kernelQuadObjective K L (V₀.col k)) = ∑ k : Fin d, ρ₀ k ∧
      IsMinOn (fun V : Matrix (Fin N) (Fin d) ℝ ↦ ∑ k : Fin d, kernelQuadObjective K L (V.col k))
        {V | Vᵀ * K * V = 1} V₀ := by
  obtain ⟨U, eig, hU, hU_orth, heig⟩ :=
    exists_monotone_isGenEigenBasis_of_posDef (isSymm_mul_mul_transpose K hL) hK
  obtain ⟨hV₀, hV₀_orth, hV₀_trace, hV₀_min⟩ :=
    isMinOn_trace_kernelNorm_of_isGenEigenBasis hd hU hU_orth heig
  exact ⟨_, _, fun _ _ h ↦ heig h, hV₀, hV₀_orth, hV₀_trace, hV₀_min⟩

end GeneralizedEigenvalue

end Papers.arxiv_2202_04678
