module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Yang Chen, Jeon Yu Lee, Qiyu
   Sun, "Graph Fourier transforms on directed product graphs", arXiv:2209.01336 (v2),
   https://arxiv.org/abs/2209.01336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01336.Defs
public import Papers.arxiv_2209_01336.CartesianProductGFT
public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity
public import PaperLib.Combinatorics.SpectralGraph.GraphFilter

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import PaperLib.Combinatorics.Digraph.RootedForest

/-!
# Undirected Spectral Coincidence and Symmetry Rigidity

Formalizes the undirected specialization of $\mathcal{F}_\square$ and $\mathcal{F}_\otimes$ in
Sections 2 and 3 of Cheng, Chen, Lee, and Sun (`arXiv:2209.01336v2`), together with Theorem 3.3
and Appendix C, plus non-vacuity and sharpness
witnesses.

## Main declarations

* `exists_symm_isAscSVD_of_posSemidef`, `posSemidef_digraphInLaplacian_of_isSymmetric`,
  `exists_symm_isAscSVD_digraph_of_isSymmetric`, `exists_symm_eigen_decomp_digraph`,
  `exists_symm_isAscSVD_weightedGraph`, `exists_symm_isAscSVD_simpleGraph`: symmetric ascending
  eigendecompositions.
* `symm_kroneckerSum_eigen_eq`, `symm_digraphInLaplacian_boxProd_eigen_eq`,
  `undirected_gftBox_eq_gftKron`, `undirected_digraph_gftBox_eq_gftKron_of_svd`,
  `undirected_digraph_gftBox_eq_gftKron`, `undirected_weightedGraph_gftBox_eq_gftKron`,
  `undirected_simpleGraph_gftBox_eq_gftKron`,
  `svdGFT_eigenvectorUnitary_eq_graphFourierTransform`: Kronecker-sum eigendecomposition,
  coincidence $\mathcal{F}_\square = \mathcal{F}_\otimes$, and bridge to
  `Matrix.IsHermitian.graphFourierTransform`.
* `linearIndependent_one_inLaplacian_matrix`,
  `linearIndependent_one_inLaplacian_of_diag_zero_ne_zero`,
  `linearIndependent_one_inLaplacian_of_isLoopless_ne_bot`, `isSymm_of_gftBox_eq_gftKron`,
  `isSymmetric_of_gftBox_eq_gftKron`, `isSymmetric_of_ascSVD_gftBox_eq_gftKron`,
  `isSymmetric_of_gftBox_eq_gftKron_eq`: Appendix C matrix characterization and Theorem 3.3.
* `witness_undirected_gftBox_eq_gftKron`, `witness_theorem22_orientedPath_boxProd`,
  `witness_theorem33_pos`, `witness_theorem33_sharpness_edgeless`,
  `witness_theorem33_sharpness_selfLoop`: positive non-vacuity and sharpness counterexample
  witnesses.

## Source correspondence

Formalizes eqs. , ,
, Theorem , and Appendix  of
`arXiv:2209.01336v2`.

## Formalization notes

See `README.md` for formalization notes.
-/

public section

namespace Papers.arxiv_2209_01336

open scoped Kronecker Matrix

/-! ### 1. Undirected Spectral Decomposition (Eqs. 2.3, 2.4, and 3.7) -/

section UndirectedSpectral

private lemma kronecker_transpose_mul_self {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {Q₁ : Matrix V₁ ι₁ ℝ} {Q₂ : Matrix V₂ ι₂ ℝ}
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) :
    (Q₁ ⊗ₖ Q₂)ᵀ * (Q₁ ⊗ₖ Q₂) = 1 := by
  rw [Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul, hQ₁, hQ₂, Matrix.one_kronecker_one]

private lemma kronecker_mul_transpose_self {V₁ V₂ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq V₁] [DecidableEq V₂] {Q₁ : Matrix V₁ ι₁ ℝ} {Q₂ : Matrix V₂ ι₂ ℝ}
    (hQ₁ : Q₁ * Q₁ᵀ = 1) (hQ₂ : Q₂ * Q₂ᵀ = 1) :
    (Q₁ ⊗ₖ Q₂) * (Q₁ ⊗ₖ Q₂)ᵀ = 1 := by
  rw [Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul, hQ₁, hQ₂, Matrix.one_kronecker_one]

private lemma submatrix_id_equiv_transpose_mul {W ι ι' : Type*} [Fintype W] [DecidableEq ι]
    [DecidableEq ι'] {Q : Matrix W ι ℝ} (hQ : Qᵀ * Q = 1) (e : ι' ≃ ι) :
    (Q.submatrix id e)ᵀ * Q.submatrix id e = 1 := by
  ext a b
  have h := congrFun (congrFun hQ (e a)) (e b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, e.apply_eq_iff_eq] at h
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] using h

private lemma submatrix_id_equiv_mul_transpose {W ι ι' : Type*} [Fintype ι] [DecidableEq W]
    [Fintype ι'] {Q : Matrix W ι ℝ} (hQ : Q * Qᵀ = 1) (e : ι' ≃ ι) :
    Q.submatrix id e * (Q.submatrix id e)ᵀ = 1 := by
  ext u v
  have h := congrFun (congrFun hQ u) v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] at h ⊢
  rw [Equiv.sum_comp e (fun k ↦ Q u k * Q v k)]
  exact h

private lemma diagonal_kronecker_one {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (s₁ : ι₁ → ℝ) :
    Matrix.diagonal s₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℝ) = Matrix.diagonal (fun p : ι₁ × ι₂ ↦ s₁ p.1) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;> simp [h₁, h₂]

private lemma one_kronecker_diagonal {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (s₂ : ι₂ → ℝ) :
    (1 : Matrix ι₁ ι₁ ℝ) ⊗ₖ Matrix.diagonal s₂ = Matrix.diagonal (fun p : ι₁ × ι₂ ↦ s₂ p.2) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;> simp [h₁, h₂]

private lemma mul_diagonal_transpose_eq_sum_vecMulVec {W ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix W ι ℝ) (σ : ι → ℝ) :
    U * Matrix.diagonal σ * Uᵀ =
      ∑ k : ι, σ k • Matrix.vecMulVec (fun w ↦ U w k) (fun w ↦ U w k) := by
  ext u v
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  ring

/-- Every real positive semidefinite matrix `L` admits a symmetric (`D.U = D.V`) orthogonal
ascending SVD. -/
theorem exists_symm_isAscSVD_of_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.PosSemidef) :
    ∃ D : MatrixSVD V (Fin (Fintype.card V)), D.U = D.V ∧ D.IsAscSVD L := by
  let hH : L.IsHermitian := hL.isHermitian
  let Q : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hQQt : Q * Qᵀ = 1 := by
    simpa only [Q, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let μ : Fin (Fintype.card V) → ℝ := fun k ↦ hH.eigenvalues (e.symm k)
  let p : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort μ
  let pe : Fin (Fintype.card V) ≃ V := p.trans e.symm
  let U : Matrix V (Fin (Fintype.card V)) ℝ := Q.submatrix id pe
  let s : Fin (Fintype.card V) → ℝ := μ ∘ p
  refine ⟨⟨U, s, U⟩, rfl, ?_⟩
  rw [MatrixSVD.isAscSVD_def, MatrixSVD.isOrthoSVD_def]
  refine ⟨⟨submatrix_id_equiv_transpose_mul hQtQ pe,
    submatrix_id_equiv_mul_transpose hQQt pe,
    submatrix_id_equiv_transpose_mul hQtQ pe,
    submatrix_id_equiv_mul_transpose hQQt pe, ?_, ?_⟩, Tuple.monotone_sort μ⟩
  · exact fun k ↦ hL.eigenvalues_nonneg (pe k)
  · ext u v
    have hspec : L = Q * Matrix.diagonal hH.eigenvalues * Qᵀ := by
      have hs := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      simpa only [Q, RCLike.ofReal_real_eq_id, Function.id_comp, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hs
    rw [MatrixSVD.eval_apply]
    conv_lhs => rw [hspec]
    rw [Matrix.mul_apply]
    have hsum :
        ∑ k : Fin (Fintype.card V), U u k * s k * U v k =
          ∑ j : V, (Q * Matrix.diagonal hH.eigenvalues) u j * Qᵀ j v := by
      simpa [U, s, μ, pe, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply]
        using Equiv.sum_comp pe
          (fun j ↦ (Q * Matrix.diagonal hH.eigenvalues) u j * Qᵀ j v)
    exact hsum.symm

/-- The in-degree Laplacian `digraphInLaplacian D` of any symmetric finite digraph `D` is positive
semidefinite. -/
theorem posSemidef_digraphInLaplacian_of_isSymmetric {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsSymmetric) : (digraphInLaplacian D).PosSemidef := by
  let A : Matrix V V ℝ := D.reverse.adjMatrix ℝ
  have hsymm : (digraphInLaplacian D).IsSymm := (isSymm_digraphInLaplacian_iff D).mpr hD
  rw [digraphInLaplacian_def] at hsymm
  have hAsymm : A.IsSymm := (Matrix.isSymm_outLaplacian_iff A).mp hsymm
  have hAnn : ∀ i j, 0 ≤ A i j := by
    intro i j
    classical
    simp only [A, Digraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hpsd := Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced hAnn hAsymm.isWeightBalanced
  rw [Matrix.symOutLaplacian_eq_of_isSymm hAsymm] at hpsd
  simpa [digraphInLaplacian_def, A] using hpsd

/-- Symmetric ascending eigendecomposition of `digraphInLaplacian D` for any symmetric finite
digraph `D`. -/
theorem exists_symm_isAscSVD_digraph_of_isSymmetric {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsSymmetric) :
    ∃ S : MatrixSVD V (Fin (Fintype.card V)),
      S.U = S.V ∧ S.IsAscSVD (digraphInLaplacian D) :=
  exists_symm_isAscSVD_of_posSemidef (posSemidef_digraphInLaplacian_of_isSymmetric hD)

/-- Explicit rank-one symmetric eigendecomposition (eq. 2.3, )
of `digraphInLaplacian D` on a nonempty finite vertex set, with `S.s 0 = 0` and
`digraphInLaplacian D = ∑ i, S.s i • (w_i w_iᵀ)`. -/
theorem exists_symm_eigen_decomp_digraph {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hD : D.IsSymmetric) :
    ∃ S : MatrixSVD V (Fin (Fintype.card V)),
      S.U = S.V ∧ S.IsAscSVD (digraphInLaplacian D) ∧ S.s 0 = 0 ∧
        digraphInLaplacian D = ∑ i : Fin (Fintype.card V),
          S.s i • Matrix.vecMulVec (fun v ↦ S.U v i) (fun v ↦ S.U v i) := by
  obtain ⟨S, hUV, hS⟩ := exists_symm_isAscSVD_digraph_of_isSymmetric hD
  have hs0 : S.s 0 = 0 := digraphInLaplacian_s_zero_eq_zero hS
  have heq : digraphInLaplacian D = ∑ i : Fin (Fintype.card V),
      S.s i • Matrix.vecMulVec (fun v ↦ S.U v i) (fun v ↦ S.U v i) := by
    have hL := ((MatrixSVD.isAscSVD_def S _).mp hS).1.eq_sum_vecMulVec
    simpa [← hUV] using hL
  exact ⟨S, hUV, hS, hs0, heq⟩

section
open PaperLib

/-- Symmetric ascending eigendecomposition of `X.laplacian` for any finite weighted undirected
graph `X : SimpleGraph.WeightedGraph V`. -/
theorem exists_symm_isAscSVD_weightedGraph {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph.WeightedGraph V) :
    ∃ D : MatrixSVD V (Fin (Fintype.card V)), D.U = D.V ∧ D.IsAscSVD X.laplacian :=
  exists_symm_isAscSVD_of_posSemidef X.posSemidef_laplacian

end

/-- Symmetric ascending eigendecomposition of `G.lapMatrix ℝ` for any finite `SimpleGraph V`. -/
theorem exists_symm_isAscSVD_simpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ D : MatrixSVD V (Fin (Fintype.card V)), D.U = D.V ∧ D.IsAscSVD (G.lapMatrix ℝ) :=
  exists_symm_isAscSVD_of_posSemidef (G.posSemidef_lapMatrix ℝ)

/-- Rank-one eigendecomposition of the Kronecker-sum Laplacian `L₁ ⊗ₖ 1 + 1 ⊗ₖ L₂` from
symmetric SVDs of `L₁` and `L₂` (eq. 2.4, ). -/
theorem symm_kroneckerSum_eigen_eq {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    {D₁ : MatrixSVD V₁ ι₁} {D₂ : MatrixSVD V₂ ι₂}
    (hD₁ : D₁.IsOrthoSVD L₁) (hUV₁ : D₁.U = D₁.V)
    (hD₂ : D₂.IsOrthoSVD L₂) (hUV₂ : D₂.U = D₂.V) :
    Matrix.kroneckerSum L₁ L₂ =
      ∑ p : ι₁ × ι₂, (D₁.s p.1 + D₂.s p.2) •
        Matrix.vecMulVec (fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p) (fun uv ↦ (D₁.U ⊗ₖ D₂.U) uv p) := by
  rw [MatrixSVD.isOrthoSVD_def] at hD₁ hD₂
  rcases hD₁ with ⟨_, hUUt₁, _, _, _, rfl⟩
  rcases hD₂ with ⟨_, hUUt₂, _, _, _, rfl⟩
  have hL₁ : D₁.eval = D₁.U * Matrix.diagonal D₁.s * D₁.Uᵀ := by
    rw [MatrixSVD.eval_def, ← hUV₁]
  have hL₂ : D₂.eval = D₂.U * Matrix.diagonal D₂.s * D₂.Uᵀ := by
    rw [MatrixSVD.eval_def, ← hUV₂]
  have hleft :
      D₁.eval ⊗ₖ (1 : Matrix V₂ V₂ ℝ) =
        (D₁.U ⊗ₖ D₂.U) * Matrix.diagonal (fun p : ι₁ × ι₂ ↦ D₁.s p.1) * (D₁.U ⊗ₖ D₂.U)ᵀ := by
    calc
      D₁.eval ⊗ₖ (1 : Matrix V₂ V₂ ℝ)
          = (D₁.U * Matrix.diagonal D₁.s * D₁.Uᵀ) ⊗ₖ (D₂.U * (1 : Matrix ι₂ ι₂ ℝ) * D₂.Uᵀ) := by
            rw [hL₁, Matrix.mul_one, hUUt₂]
      _ = (D₁.U ⊗ₖ D₂.U) * (Matrix.diagonal D₁.s ⊗ₖ (1 : Matrix ι₂ ι₂ ℝ)) *
            (D₁.Uᵀ ⊗ₖ D₂.Uᵀ) := by
            rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
      _ = (D₁.U ⊗ₖ D₂.U) * Matrix.diagonal (fun p : ι₁ × ι₂ ↦ D₁.s p.1) * (D₁.U ⊗ₖ D₂.U)ᵀ := by
            rw [diagonal_kronecker_one, Matrix.transpose_kronecker]
  have hright :
      (1 : Matrix V₁ V₁ ℝ) ⊗ₖ D₂.eval =
        (D₁.U ⊗ₖ D₂.U) * Matrix.diagonal (fun p : ι₁ × ι₂ ↦ D₂.s p.2) * (D₁.U ⊗ₖ D₂.U)ᵀ := by
    calc
      (1 : Matrix V₁ V₁ ℝ) ⊗ₖ D₂.eval
          = (D₁.U * (1 : Matrix ι₁ ι₁ ℝ) * D₁.Uᵀ) ⊗ₖ (D₂.U * Matrix.diagonal D₂.s * D₂.Uᵀ) := by
            rw [hL₂, Matrix.mul_one, hUUt₁]
      _ = (D₁.U ⊗ₖ D₂.U) * ((1 : Matrix ι₁ ι₁ ℝ) ⊗ₖ Matrix.diagonal D₂.s) *
            (D₁.Uᵀ ⊗ₖ D₂.Uᵀ) := by
            rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
      _ = (D₁.U ⊗ₖ D₂.U) * Matrix.diagonal (fun p : ι₁ × ι₂ ↦ D₂.s p.2) * (D₁.U ⊗ₖ D₂.U)ᵀ := by
            rw [one_kronecker_diagonal, Matrix.transpose_kronecker]
  have hsum : Matrix.diagonal (fun p : ι₁ × ι₂ ↦ D₁.s p.1) +
      Matrix.diagonal (fun p : ι₁ × ι₂ ↦ D₂.s p.2) =
      Matrix.diagonal (fun p : ι₁ × ι₂ ↦ D₁.s p.1 + D₂.s p.2) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [Matrix.kroneckerSum_def, hleft, hright, ← Matrix.add_mul, ← Matrix.mul_add, hsum]
  exact mul_diagonal_transpose_eq_sum_vecMulVec (D₁.U ⊗ₖ D₂.U) (fun p ↦ D₁.s p.1 + D₂.s p.2)

/-- Rank-one Kronecker-product eigendecomposition of `digraphInLaplacian (D₁.boxProd D₂)` from
symmetric SVDs of `digraphInLaplacian D₁` and `digraphInLaplacian D₂` (eq. 2.4,
). -/
theorem symm_digraphInLaplacian_boxProd_eigen_eq {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {S₁ : MatrixSVD V₁ ι₁} {S₂ : MatrixSVD V₂ ι₂}
    (hS₁ : S₁.IsOrthoSVD (digraphInLaplacian D₁)) (hUV₁ : S₁.U = S₁.V)
    (hS₂ : S₂.IsOrthoSVD (digraphInLaplacian D₂)) (hUV₂ : S₂.U = S₂.V) :
    digraphInLaplacian (D₁.boxProd D₂) =
      ∑ p : ι₁ × ι₂, (S₁.s p.1 + S₂.s p.2) •
        Matrix.vecMulVec (fun uv ↦ (S₁.U ⊗ₖ S₂.U) uv p) (fun uv ↦ (S₁.U ⊗ₖ S₂.U) uv p) := by
  rw [digraphInLaplacian_boxProd]
  exact symm_kroneckerSum_eigen_eq hS₁ hUV₁ hS₂ hUV₂

/-- Coincidence of $\mathcal{F}_\square$ and $\mathcal{F}_\otimes$ in the undirected setting
(eq. 3.7, ). -/
theorem undirected_gftBox_eq_gftKron {V₁ V₂ : Type*} {N₁ N₂ : ℕ}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    {D₁ : MatrixSVD V₁ (Fin N₁)} {D₂ : MatrixSVD V₂ (Fin N₂)}
    (hD₁ : D₁.IsOrthoSVD L₁) (hUV₁ : D₁.U = D₁.V)
    (hD₂ : D₂.IsOrthoSVD L₂) (hUV₂ : D₂.U = D₂.V) :
    let e := kronFreqSortEquiv D₁.s D₂.s
    let U := (D₁.U ⊗ₖ D₂.U).submatrix id e
    let D_box : MatrixSVD (V₁ × V₂) (Fin (N₁ * N₂)) := ⟨U, kronFreqSum D₁.s D₂.s, U⟩
    D_box.IsAscSVD (Matrix.kroneckerSum L₁ L₂) ∧
      ∀ x : V₁ × V₂ → ℝ,
        (gftBox D_box x).2 = 0 ∧
        (gftKron D₁ D₂ x).2 = 0 ∧
        ∀ k : Fin (N₁ * N₂),
          (gftBox D_box x).1 k = (gftKron D₁ D₂ x).1 (e k) ∧
          (gftBox D_box x).1 k = ((D₁.U ⊗ₖ D₂.U)ᵀ *ᵥ x) (e k) := by
  intro e U D_box
  have hD₁' := hD₁
  have hD₂' := hD₂
  rw [MatrixSVD.isOrthoSVD_def] at hD₁' hD₂'
  rcases hD₁' with ⟨hUtU₁, hUUt₁, _, _, hs₁_nn, _⟩
  rcases hD₂' with ⟨hUtU₂, hUUt₂, _, _, hs₂_nn, _⟩
  have hQtQ : (D₁.U ⊗ₖ D₂.U)ᵀ * (D₁.U ⊗ₖ D₂.U) = 1 := kronecker_transpose_mul_self hUtU₁ hUtU₂
  have hQQt : (D₁.U ⊗ₖ D₂.U) * (D₁.U ⊗ₖ D₂.U)ᵀ = 1 := kronecker_mul_transpose_self hUUt₁ hUUt₂
  have hAsc : D_box.IsAscSVD (Matrix.kroneckerSum L₁ L₂) := by
    rw [MatrixSVD.isAscSVD_def, MatrixSVD.isOrthoSVD_def]
    refine ⟨⟨submatrix_id_equiv_transpose_mul hQtQ e, submatrix_id_equiv_mul_transpose hQQt e,
      submatrix_id_equiv_transpose_mul hQtQ e, submatrix_id_equiv_mul_transpose hQQt e,
      fun k ↦ by
        simp only [D_box, kronFreqSum_def]
        exact add_nonneg (hs₁_nn (e k).1) (hs₂_nn (e k).2), ?_⟩,
      monotone_kronFreqSum D₁.s D₂.s⟩
    rw [symm_kroneckerSum_eigen_eq hD₁ hUV₁ hD₂ hUV₂]
    ext uv uv'
    rw [Matrix.sum_apply, MatrixSVD.eval_apply]
    have hcomp :
        (∑ k : Fin (N₁ * N₂),
            U uv k * kronFreqSum D₁.s D₂.s k * U uv' k) =
          ∑ p : Fin N₁ × Fin N₂,
            (D₁.U ⊗ₖ D₂.U) uv p * (D₁.s p.1 + D₂.s p.2) * (D₁.U ⊗ₖ D₂.U) uv' p := by
      simpa [U, kronFreqSum_def, e] using Equiv.sum_comp e
        (fun p : Fin N₁ × Fin N₂ ↦
          (D₁.U ⊗ₖ D₂.U) uv p * (D₁.s p.1 + D₂.s p.2) * (D₁.U ⊗ₖ D₂.U) uv' p)
    rw [hcomp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  refine ⟨hAsc, fun x ↦ ⟨?_, ?_, fun k ↦ ⟨?_, ?_⟩⟩⟩
  · ext k
    simp [gftBox_def, D_box]
  · ext p
    simp [gftKron_def, hUV₁, hUV₂]
  · simp only [gftBox_def, gftKron_def, svdGFT_fst_apply, D_box, U, Matrix.submatrix_apply,
      id_eq, ← hUV₁, ← hUV₂]
  · simp only [gftBox_def, svdGFT_fst_apply, D_box, U, Matrix.submatrix_apply, id_eq,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hsum : ∑ w : V₁ × V₂,
        ((D₁.U ⊗ₖ D₂.U) w (e k) + (D₁.U ⊗ₖ D₂.U) w (e k)) * x w =
        2 * ∑ w : V₁ × V₂, (D₁.U ⊗ₖ D₂.U) w (e k) * x w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    rw [hsum]
    ring

/-- Digraph specialization of eq. 3.7 given symmetric factor SVDs of
`digraphInLaplacian D₁` and `digraphInLaplacian D₂`. -/
theorem undirected_digraph_gftBox_eq_gftKron_of_svd {V₁ V₂ : Type*} {N₁ N₂ : ℕ}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {S₁ : MatrixSVD V₁ (Fin N₁)} {S₂ : MatrixSVD V₂ (Fin N₂)}
    (hS₁ : S₁.IsOrthoSVD (digraphInLaplacian D₁)) (hUV₁ : S₁.U = S₁.V)
    (hS₂ : S₂.IsOrthoSVD (digraphInLaplacian D₂)) (hUV₂ : S₂.U = S₂.V) :
    let e := kronFreqSortEquiv S₁.s S₂.s
    let U := (S₁.U ⊗ₖ S₂.U).submatrix id e
    let S_box : MatrixSVD (V₁ × V₂) (Fin (N₁ * N₂)) := ⟨U, kronFreqSum S₁.s S₂.s, U⟩
    S_box.IsAscSVD (digraphInLaplacian (D₁.boxProd D₂)) ∧
      ∀ x : V₁ × V₂ → ℝ,
        (gftBox S_box x).2 = 0 ∧
        (gftKron S₁ S₂ x).2 = 0 ∧
        ∀ k : Fin (N₁ * N₂),
          (gftBox S_box x).1 k = (gftKron S₁ S₂ x).1 (e k) ∧
          (gftBox S_box x).1 k = ((S₁.U ⊗ₖ S₂.U)ᵀ *ᵥ x) (e k) := by
  simpa only [digraphInLaplacian_boxProd] using
    undirected_gftBox_eq_gftKron hS₁ hUV₁ hS₂ hUV₂

/-- Undirected product digraph coincidence (eq. 3.7, ): for symmetric
digraphs `D₁`, `D₂`, there exist symmetric ascending SVDs `S₁`, `S₂`, `S_box` such that
$\mathcal{F}_\square$ and $\mathcal{F}_\otimes$ coincide on `D₁.boxProd D₂`. -/
theorem undirected_digraph_gftBox_eq_gftKron {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (h₁ : D₁.IsSymmetric) (h₂ : D₂.IsSymmetric) :
    ∃ (S₁ : MatrixSVD V₁ (Fin (Fintype.card V₁)))
      (S₂ : MatrixSVD V₂ (Fin (Fintype.card V₂)))
      (S_box : MatrixSVD (V₁ × V₂) (Fin (Fintype.card V₁ * Fintype.card V₂))),
      S₁.IsAscSVD (digraphInLaplacian D₁) ∧ S₁.U = S₁.V ∧
      S₂.IsAscSVD (digraphInLaplacian D₂) ∧ S₂.U = S₂.V ∧
      S_box.IsAscSVD (digraphInLaplacian (D₁.boxProd D₂)) ∧ S_box.U = S_box.V ∧
      ∀ x : V₁ × V₂ → ℝ,
        (gftBox S_box x).2 = 0 ∧
        (gftKron S₁ S₂ x).2 = 0 ∧
        ∀ k : Fin (Fintype.card V₁ * Fintype.card V₂),
          (gftBox S_box x).1 k = (gftKron S₁ S₂ x).1 (kronFreqSortEquiv S₁.s S₂.s k) ∧
          (gftBox S_box x).1 k = ((S₁.U ⊗ₖ S₂.U)ᵀ *ᵥ x) (kronFreqSortEquiv S₁.s S₂.s k) := by
  obtain ⟨S₁, hUV₁, hS₁⟩ := exists_symm_isAscSVD_digraph_of_isSymmetric h₁
  obtain ⟨S₂, hUV₂, hS₂⟩ := exists_symm_isAscSVD_digraph_of_isSymmetric h₂
  have ho₁ : S₁.IsOrthoSVD (digraphInLaplacian D₁) :=
    (MatrixSVD.isAscSVD_def S₁ _).mp hS₁ |>.1
  have ho₂ : S₂.IsOrthoSVD (digraphInLaplacian D₂) :=
    (MatrixSVD.isAscSVD_def S₂ _).mp hS₂ |>.1
  have hmain := undirected_digraph_gftBox_eq_gftKron_of_svd ho₁ hUV₁ ho₂ hUV₂
  exact ⟨S₁, S₂, _, hS₁, hUV₁, hS₂, hUV₂, hmain.1, rfl, hmain.2⟩

section
open PaperLib

/-- Coincidence of $\mathcal{F}_\square$ and $\mathcal{F}_\otimes$ directly on finite
weighted undirected graphs `X₁ : SimpleGraph.WeightedGraph V₁` and
`X₂ : SimpleGraph.WeightedGraph V₂` (eq. 3.7, ). -/
theorem undirected_weightedGraph_gftBox_eq_gftKron {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (X₁ : SimpleGraph.WeightedGraph V₁) (X₂ : SimpleGraph.WeightedGraph V₂) :
    ∃ (S₁ : MatrixSVD V₁ (Fin (Fintype.card V₁)))
      (S₂ : MatrixSVD V₂ (Fin (Fintype.card V₂)))
      (S_box : MatrixSVD (V₁ × V₂) (Fin (Fintype.card V₁ * Fintype.card V₂))),
      S₁.IsAscSVD X₁.laplacian ∧ S₁.U = S₁.V ∧
      S₂.IsAscSVD X₂.laplacian ∧ S₂.U = S₂.V ∧
      S_box.IsAscSVD (Matrix.kroneckerSum X₁.laplacian X₂.laplacian) ∧ S_box.U = S_box.V ∧
      ∀ x : V₁ × V₂ → ℝ,
        (gftBox S_box x).2 = 0 ∧
        (gftKron S₁ S₂ x).2 = 0 ∧
        ∀ k : Fin (Fintype.card V₁ * Fintype.card V₂),
          (gftBox S_box x).1 k = (gftKron S₁ S₂ x).1 (kronFreqSortEquiv S₁.s S₂.s k) ∧
          (gftBox S_box x).1 k = ((S₁.U ⊗ₖ S₂.U)ᵀ *ᵥ x) (kronFreqSortEquiv S₁.s S₂.s k) := by
  obtain ⟨S₁, hUV₁, hS₁⟩ := exists_symm_isAscSVD_weightedGraph X₁
  obtain ⟨S₂, hUV₂, hS₂⟩ := exists_symm_isAscSVD_weightedGraph X₂
  have ho₁ : S₁.IsOrthoSVD X₁.laplacian := (MatrixSVD.isAscSVD_def S₁ _).mp hS₁ |>.1
  have ho₂ : S₂.IsOrthoSVD X₂.laplacian := (MatrixSVD.isAscSVD_def S₂ _).mp hS₂ |>.1
  have hmain := undirected_gftBox_eq_gftKron ho₁ hUV₁ ho₂ hUV₂
  exact ⟨S₁, S₂, _, hS₁, hUV₁, hS₂, hUV₂, hmain.1, rfl, hmain.2⟩

end

/-- Coincidence of $\mathcal{F}_\square$ and $\mathcal{F}_\otimes$ directly on finite simple
graphs `G₁ : SimpleGraph V₁` and `G₂ : SimpleGraph V₂` with Cartesian product `G₁ □ G₂`
(eq. 3.7, ). -/
theorem undirected_simpleGraph_gftBox_eq_gftKron {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ □ G₂).Adj] :
    ∃ (S₁ : MatrixSVD V₁ (Fin (Fintype.card V₁)))
      (S₂ : MatrixSVD V₂ (Fin (Fintype.card V₂)))
      (S_box : MatrixSVD (V₁ × V₂) (Fin (Fintype.card V₁ * Fintype.card V₂))),
      S₁.IsAscSVD (G₁.lapMatrix ℝ) ∧ S₁.U = S₁.V ∧
      S₂.IsAscSVD (G₂.lapMatrix ℝ) ∧ S₂.U = S₂.V ∧
      S_box.IsAscSVD ((G₁ □ G₂).lapMatrix ℝ) ∧ S_box.U = S_box.V ∧
      ∀ x : V₁ × V₂ → ℝ,
        (gftBox S_box x).2 = 0 ∧
        (gftKron S₁ S₂ x).2 = 0 ∧
        ∀ k : Fin (Fintype.card V₁ * Fintype.card V₂),
          (gftBox S_box x).1 k = (gftKron S₁ S₂ x).1 (kronFreqSortEquiv S₁.s S₂.s k) ∧
          (gftBox S_box x).1 k = ((S₁.U ⊗ₖ S₂.U)ᵀ *ᵥ x) (kronFreqSortEquiv S₁.s S₂.s k) := by
  obtain ⟨S₁, S₂, S_box, hS₁, hUV₁, hS₂, hUV₂, hbox, hUVb, hcoinc⟩ :=
    undirected_digraph_gftBox_eq_gftKron
      (SimpleGraph.isSymmetric_toDigraph G₁) (SimpleGraph.isSymmetric_toDigraph G₂)
  have hbox' : S_box.IsAscSVD ((G₁ □ G₂).lapMatrix ℝ) := by
    rwa [← digraphInLaplacian_toDigraph (G₁ □ G₂), SimpleGraph.toDigraph_boxProd]
  have hS₁' : S₁.IsAscSVD (G₁.lapMatrix ℝ) := by
    rwa [← digraphInLaplacian_toDigraph G₁]
  have hS₂' : S₂.IsAscSVD (G₂.lapMatrix ℝ) := by
    rwa [← digraphInLaplacian_toDigraph G₂]
  exact ⟨S₁, S₂, S_box, hS₁', hUV₁, hS₂', hUV₂, hbox', hUVb, hcoinc⟩

/-- For any real Hermitian matrix `L`, the symmetric SVD graph Fourier transform `svdGFT U U x`
at `U := hL.eigenvectorUnitary` recovers `(hL.graphFourierTransform x, 0)`. -/
theorem svdGFT_eigenvectorUnitary_eq_graphFourierTransform {V : Type*} [Fintype V]
    [DecidableEq V] {L : Matrix V V ℝ} (hL : L.IsHermitian) (x : V → ℝ) :
    let U : Matrix V V ℝ := (hL.eigenvectorUnitary : Matrix V V ℝ)
    (svdGFT U U x).1 = hL.graphFourierTransform x ∧ (svdGFT U U x).2 = 0 := by
  intro U
  constructor
  · ext k
    rw [Matrix.IsHermitian.graphFourierTransform_def, svdGFT_fst_apply, Matrix.mulVec, dotProduct]
    have hsum : ∑ w : V, (U w k + U w k) * x w = 2 * ∑ w : V, Uᵀ k w * x w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Matrix.transpose_apply]
      ring
    rw [hsum]
    ring
  · ext k
    simp [svdGFT_snd_apply]

end UndirectedSpectral

/-! ### 2. Theorem 3.3 (`sameGFT.thm`) and Appendix C (`proof.appendix`) -/

section Theorem33AndAppendixC

private lemma linearIndependent_one_of_offDiag_ne_zero {V : Type*} [DecidableEq V]
    {L : Matrix V V ℝ} (hL : ∃ i j : V, i ≠ j ∧ L i j ≠ 0) :
    LinearIndependent ℝ ![1, L] := by
  obtain ⟨i, j, hij, hLij⟩ := hL
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
  have hij_eq := congrFun (congrFun hg i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte,
    smul_eq_mul, mul_zero, zero_add, Matrix.zero_apply] at hij_eq
  have hg1 : g 1 = 0 := (mul_eq_zero.mp hij_eq).resolve_right hLij
  have hii_eq := congrFun (congrFun hg i) i
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
    mul_one, hg1, zero_mul, add_zero, Matrix.zero_apply] at hii_eq
  intro k
  fin_cases k
  · exact hii_eq
  · exact hg1

/-- Linear independence of `1` and `inLaplacian A` whenever `A` has a nonzero off-diagonal
entry. -/
theorem linearIndependent_one_inLaplacian_matrix {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hoff : ∃ i j : V, i ≠ j ∧ A i j ≠ 0) :
    LinearIndependent ℝ ![1, inLaplacian A] := by
  obtain ⟨i, j, hij, hAij⟩ := hoff
  refine linearIndependent_one_of_offDiag_ne_zero ⟨i, j, hij, ?_⟩
  simp [inLaplacian_apply, hij, hAij]

/-- Linear independence of `1` and `inLaplacian A` whenever `A ≠ 0` has zero diagonal. -/
theorem linearIndependent_one_inLaplacian_of_diag_zero_ne_zero {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hdiag : ∀ i, A i i = 0) (hAne : A ≠ 0) :
    LinearIndependent ℝ ![1, inLaplacian A] := by
  have hoff : ∃ i j : V, i ≠ j ∧ A i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hAne
    ext i j
    by_cases hij : i = j
    · subst hij; exact hdiag i
    · exact h i j hij
  exact linearIndependent_one_inLaplacian_matrix hoff

/-- Linear independence of `1` and `digraphInLaplacian D` for any loopless non-edgeless finite
digraph `D` (Appendix ). -/
theorem linearIndependent_one_inLaplacian_of_isLoopless_ne_bot {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hloop : D.IsLoopless) (hne : D ≠ ⊥) :
    LinearIndependent ℝ ![1, digraphInLaplacian D] := by
  have hadj : ∃ u v : V, D.Adj u v := by
    by_contra h
    push Not at h
    apply hne
    ext u v
    simp only [Digraph.bot_adj, iff_false]
    exact h u v
  obtain ⟨u, v, huv⟩ := hadj
  have hvu : v ≠ u := (hloop.ne_of_adj huv).symm
  refine linearIndependent_one_of_offDiag_ne_zero ⟨v, u, hvu, ?_⟩
  classical
  simp [digraphInLaplacian_apply, hvu, huv]

private lemma gft_eq_implies_U_V_eq {V₁ V₂ ι ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    {D₁ : MatrixSVD V₁ ι₁} {D₂ : MatrixSVD V₂ ι₂} {D_box : MatrixSVD (V₁ × V₂) ι}
    {e : ι ≃ ι₁ × ι₂}
    (heq : ∀ x : V₁ × V₂ → ℝ,
      (gftBox D_box x).1 = (gftKron D₁ D₂ x).1 ∘ e ∧
      (gftBox D_box x).2 = (gftKron D₁ D₂ x).2 ∘ e) :
    (∀ w k, D_box.U w k = (D₁.U ⊗ₖ D₂.U) w (e k)) ∧
    (∀ w k, D_box.V w k = (D₁.V ⊗ₖ D₂.V) w (e k)) := by
  classical
  have h1 : ∀ w k, D_box.U w k + D_box.V w k =
      (D₁.U ⊗ₖ D₂.U) w (e k) + (D₁.V ⊗ₖ D₂.V) w (e k) := by
    intro w k
    have h := congrFun (heq (Pi.single (M := fun _ ↦ ℝ) w 1)).1 k
    simp only [gftBox_def, gftKron_def, Function.comp_apply, svdGFT_fst_apply] at h
    have hsumL :
        ∑ u : V₁ × V₂, (D_box.U u k + D_box.V u k) * Pi.single (M := fun _ ↦ ℝ) w 1 u =
          D_box.U w k + D_box.V w k := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro u _ hu; simp [Pi.single_eq_of_ne hu]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    have hsumR :
        ∑ u : V₁ × V₂, ((D₁.U ⊗ₖ D₂.U) u (e k) + (D₁.V ⊗ₖ D₂.V) u (e k)) *
            Pi.single (M := fun _ ↦ ℝ) w 1 u =
          (D₁.U ⊗ₖ D₂.U) w (e k) + (D₁.V ⊗ₖ D₂.V) w (e k) := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro u _ hu; simp [Pi.single_eq_of_ne hu]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    rw [hsumL, hsumR] at h
    linarith
  have h2 : ∀ w k, D_box.U w k - D_box.V w k =
      (D₁.U ⊗ₖ D₂.U) w (e k) - (D₁.V ⊗ₖ D₂.V) w (e k) := by
    intro w k
    have h := congrFun (heq (Pi.single (M := fun _ ↦ ℝ) w 1)).2 k
    simp only [gftBox_def, gftKron_def, Function.comp_apply, svdGFT_snd_apply] at h
    have hsumL :
        ∑ u : V₁ × V₂, (D_box.U u k - D_box.V u k) * Pi.single (M := fun _ ↦ ℝ) w 1 u =
          D_box.U w k - D_box.V w k := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro u _ hu; simp [Pi.single_eq_of_ne hu]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    have hsumR :
        ∑ u : V₁ × V₂, ((D₁.U ⊗ₖ D₂.U) u (e k) - (D₁.V ⊗ₖ D₂.V) u (e k)) *
            Pi.single (M := fun _ ↦ ℝ) w 1 u =
          (D₁.U ⊗ₖ D₂.U) w (e k) - (D₁.V ⊗ₖ D₂.V) w (e k) := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro u _ hu; simp [Pi.single_eq_of_ne hu]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    rw [hsumL, hsumR] at h
    linarith
  exact ⟨fun w k ↦ by linarith [h1 w k, h2 w k], fun w k ↦ by linarith [h1 w k, h2 w k]⟩

private lemma isSymm_of_diagonal_factorization {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] [DecidableEq ι] {U Vm : Matrix V ι ℝ} (hVtV : Vmᵀ * Vm = 1)
    {L : Matrix V V ℝ} {b c : ι → ℝ}
    (hL : U * Matrix.diagonal b * Vmᵀ = L)
    (hI : U * Matrix.diagonal c * Vmᵀ = 1) :
    L.IsSymm := by
  have hVm : U * Matrix.diagonal c = Vm := by
    calc
      U * Matrix.diagonal c = (U * Matrix.diagonal c) * (Vmᵀ * Vm) := by
        rw [hVtV, Matrix.mul_one]
      _ = (U * Matrix.diagonal c * Vmᵀ) * Vm := by simp only [Matrix.mul_assoc]
      _ = Vm := by rw [hI, Matrix.one_mul]
  have hVmT : Vmᵀ = Matrix.diagonal c * Uᵀ := by
    rw [← hVm, Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hL' : L = U * Matrix.diagonal (fun k ↦ b k * c k) * Uᵀ := by
    calc
      L = U * Matrix.diagonal b * Vmᵀ := hL.symm
      _ = U * (Matrix.diagonal b * Matrix.diagonal c) * Uᵀ := by
        rw [hVmT]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k ↦ b k * c k) * Uᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
  rw [Matrix.IsSymm, hL', Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma linearIndependent_pair_coeffs_eq {M : Type*} [AddCommGroup M] [Module ℝ M]
    {X Y : M} (hLI : LinearIndependent ℝ ![X, Y]) {a₀ a₁ b₀ b₁ : ℝ}
    (h : a₀ • X + a₁ • Y = b₀ • X + b₁ • Y) :
    a₀ = b₀ ∧ a₁ = b₁ := by
  rw [Fintype.linearIndependent_iff] at hLI
  have hzero : (a₀ - b₀) • X + (a₁ - b₁) • Y = 0 := by
    rw [sub_smul, sub_smul]
    calc
      (a₀ • X - b₀ • X) + (a₁ • Y - b₁ • Y) =
          (a₀ • X + a₁ • Y) - (b₀ • X + b₁ • Y) := by abel
      _ = 0 := sub_eq_zero.mpr h
  have hg := hLI ![a₀ - b₀, a₁ - b₁] (by simpa [Fin.sum_univ_two] using hzero)
  exact ⟨sub_eq_zero.mp (hg 0), sub_eq_zero.mp (hg 1)⟩

/-- Algebraic matrix form of Theorem 3.3 (Appendix ): if `1` and `L₁` are
linearly independent, `1` and `L₂` are linearly independent, and $\mathcal{F}_\square$ and
$\mathcal{F}_\otimes$ agree up to any frequency bijection `e : ι ≃ ι₁ × ι₂`, then both `L₁` and
`L₂` are symmetric. -/
theorem isSymm_of_gftBox_eq_gftKron {V₁ V₂ ι ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [Fintype ι] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂]
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₂ V₂ ℝ}
    (hLI₁ : LinearIndependent ℝ ![1, L₁]) (hLI₂ : LinearIndependent ℝ ![1, L₂])
    {D₁ : MatrixSVD V₁ ι₁} {D₂ : MatrixSVD V₂ ι₂} {D_box : MatrixSVD (V₁ × V₂) ι}
    (hD₁ : D₁.IsOrthoSVD L₁) (hD₂ : D₂.IsOrthoSVD L₂)
    (hDbox : D_box.IsOrthoSVD (Matrix.kroneckerSum L₁ L₂))
    (e : ι ≃ ι₁ × ι₂)
    (heq : ∀ x : V₁ × V₂ → ℝ,
      (gftBox D_box x).1 = (gftKron D₁ D₂ x).1 ∘ e ∧
      (gftBox D_box x).2 = (gftKron D₁ D₂ x).2 ∘ e) :
    L₁.IsSymm ∧ L₂.IsSymm := by
  have hUV := gft_eq_implies_U_V_eq heq
  rcases hUV with ⟨hU_eq, hV_eq⟩
  rw [MatrixSVD.isOrthoSVD_def] at hD₁ hD₂ hDbox
  rcases hD₁ with ⟨hUtU₁, hUUt₁, hVtV₁, _, _, _⟩
  rcases hD₂ with ⟨hUtU₂, _, hVtV₂, _, _, _⟩
  rcases hDbox with ⟨_, _, _, _, _, hLbox⟩
  let σ' : ι₁ × ι₂ → ℝ := fun p ↦ D_box.s (e.symm p)
  let M : ι₁ → Matrix V₂ V₂ ℝ := fun k₁ ↦ D₂.U * Matrix.diagonal (fun k₂ ↦ σ' (k₁, k₂)) * D₂.Vᵀ
  have hblock : ∀ i j : V₁,
      ∑ k₁ : ι₁, (D₁.U i k₁ * D₁.V j k₁) • M k₁ =
        L₁ i j • (1 : Matrix V₂ V₂ ℝ) + (1 : Matrix V₁ V₁ ℝ) i j • L₂ := by
    intro i j
    ext i₂ j₂
    have hLij := congrFun (congrFun hLbox (i, i₂)) (j, j₂)
    rw [MatrixSVD.eval_apply] at hLij
    have hcomp :
        (∑ k : ι, D_box.U (i, i₂) k * D_box.s k * D_box.V (j, j₂) k) =
          ∑ p : ι₁ × ι₂,
            (D₁.U ⊗ₖ D₂.U) (i, i₂) p * σ' p * (D₁.V ⊗ₖ D₂.V) (j, j₂) p := by
      have hsub :
          (∑ k : ι, D_box.U (i, i₂) k * D_box.s k * D_box.V (j, j₂) k) =
            ∑ k : ι, (D₁.U ⊗ₖ D₂.U) (i, i₂) (e k) * σ' (e k) *
              (D₁.V ⊗ₖ D₂.V) (j, j₂) (e k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hU_eq, hV_eq]
        simp [σ']
      rw [hsub]
      exact Equiv.sum_comp e (fun p ↦
        (D₁.U ⊗ₖ D₂.U) (i, i₂) p * σ' p * (D₁.V ⊗ₖ D₂.V) (j, j₂) p)
    rw [hcomp, Fintype.sum_prod_type] at hLij
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have hM_eq :
        ∑ k₁ : ι₁, D₁.U i k₁ * D₁.V j k₁ * M k₁ i₂ j₂ =
          ∑ k₁ : ι₁, ∑ k₂ : ι₂,
            (D₁.U ⊗ₖ D₂.U) (i, i₂) (k₁, k₂) * σ' (k₁, k₂) *
              (D₁.V ⊗ₖ D₂.V) (j, j₂) (k₁, k₂) := by
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      have hMk : M k₁ i₂ j₂ =
          ∑ k₂ : ι₂, D₂.U i₂ k₂ * σ' (k₁, k₂) * D₂.V j₂ k₂ := by
        dsimp only [M]
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      rw [hMk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      simp only [Matrix.kronecker_apply]
      ring
    rw [hM_eq, ← hLij]
    simp [Matrix.kroneckerSum_apply, Matrix.one_apply]
  let b : ι₁ → ℝ := fun k ↦ ∑ i : V₁, ∑ j : V₁, D₁.U i k * D₁.V j k * L₁ i j
  let c : ι₁ → ℝ := fun k ↦ ∑ i : V₁, ∑ j : V₁, D₁.U i k * D₁.V j k * (1 : Matrix V₁ V₁ ℝ) i j
  have hMk : ∀ k : ι₁, M k = b k • (1 : Matrix V₂ V₂ ℝ) + c k • L₂ := by
    intro k
    have hsum :
        (∑ i : V₁, ∑ j : V₁, (D₁.U i k * D₁.V j k) •
            ∑ k₁ : ι₁, (D₁.U i k₁ * D₁.V j k₁) • M k₁) =
          ∑ i : V₁, ∑ j : V₁, (D₁.U i k * D₁.V j k) •
            (L₁ i j • (1 : Matrix V₂ V₂ ℝ) + (1 : Matrix V₁ V₁ ℝ) i j • L₂) :=
      Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by rw [hblock i j]
    have hLhs :
        (∑ i : V₁, ∑ j : V₁, (D₁.U i k * D₁.V j k) •
            ∑ k₁ : ι₁, (D₁.U i k₁ * D₁.V j k₁) • M k₁) = M k := by
      have hexp :
          (∑ i : V₁, ∑ j : V₁, (D₁.U i k * D₁.V j k) •
              ∑ k₁ : ι₁, (D₁.U i k₁ * D₁.V j k₁) • M k₁) =
            ∑ k₁ : ι₁, ((∑ i : V₁, D₁.U i k * D₁.U i k₁) *
              (∑ j : V₁, D₁.V j k * D₁.V j k₁)) • M k₁ := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext i
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        simp_rw [← Finset.sum_smul]
        congr 1
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hexp, Finset.sum_eq_single k]
      · have h1 : ∑ i : V₁, D₁.U i k * D₁.U i k = 1 := by
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hUtU₁ k) k
        have h2 : ∑ j : V₁, D₁.V j k * D₁.V j k = 1 := by
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hVtV₁ k) k
        rw [h1, h2, one_mul, one_smul]
      · intro k₁ _ hk₁
        have h1 : ∑ i : V₁, D₁.U i k * D₁.U i k₁ = 0 := by
          have h := congrFun (congrFun hUtU₁ k) k₁
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hk₁.symm] using h
        rw [h1, zero_mul, zero_smul]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hRhs :
        (∑ i : V₁, ∑ j : V₁, (D₁.U i k * D₁.V j k) •
            (L₁ i j • (1 : Matrix V₂ V₂ ℝ) + (1 : Matrix V₁ V₁ ℝ) i j • L₂)) =
          b k • (1 : Matrix V₂ V₂ ℝ) + c k • L₂ := by
      simp_rw [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
      rfl
    rw [hLhs, hRhs] at hsum
    exact hsum
  have h1_factor : D₁.U * Matrix.diagonal b * D₁.Vᵀ = L₁ ∧
      D₁.U * Matrix.diagonal c * D₁.Vᵀ = 1 := by
    have hent : ∀ i j : V₁,
        (D₁.U * Matrix.diagonal b * D₁.Vᵀ) i j = L₁ i j ∧
        (D₁.U * Matrix.diagonal c * D₁.Vᵀ) i j = (1 : Matrix V₁ V₁ ℝ) i j := by
      intro i j
      have hbi := hblock i j
      simp_rw [hMk, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul] at hbi
      have hpair := linearIndependent_pair_coeffs_eq hLI₂ hbi
      refine ⟨?_, ?_⟩
      · calc
          (D₁.U * Matrix.diagonal b * D₁.Vᵀ) i j =
              ∑ k₁ : ι₁, D₁.U i k₁ * b k₁ * D₁.V j k₁ := by
            rw [Matrix.mul_apply]
            simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
          _ = ∑ k₁ : ι₁, D₁.U i k₁ * D₁.V j k₁ * b k₁ := by
            refine Finset.sum_congr rfl fun k₁ _ ↦ by ring
          _ = L₁ i j := hpair.1
      · calc
          (D₁.U * Matrix.diagonal c * D₁.Vᵀ) i j =
              ∑ k₁ : ι₁, D₁.U i k₁ * c k₁ * D₁.V j k₁ := by
            rw [Matrix.mul_apply]
            simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
          _ = ∑ k₁ : ι₁, D₁.U i k₁ * D₁.V j k₁ * c k₁ := by
            refine Finset.sum_congr rfl fun k₁ _ ↦ by ring
          _ = (1 : Matrix V₁ V₁ ℝ) i j := hpair.2
    exact ⟨Matrix.ext fun i j ↦ (hent i j).1, Matrix.ext fun i j ↦ (hent i j).2⟩
  have hL₁_symm : L₁.IsSymm :=
    isSymm_of_diagonal_factorization hVtV₁ h1_factor.1 h1_factor.2
  have hV₁_eq : D₁.U * Matrix.diagonal c = D₁.V := by
    calc
      D₁.U * Matrix.diagonal c = (D₁.U * Matrix.diagonal c) * (D₁.Vᵀ * D₁.V) := by
        rw [hVtV₁, Matrix.mul_one]
      _ = (D₁.U * Matrix.diagonal c * D₁.Vᵀ) * D₁.V := by simp only [Matrix.mul_assoc]
      _ = D₁.V := by rw [h1_factor.2, Matrix.one_mul]
  have hc_sq : ∀ k : ι₁, c k ^ 2 = 1 := by
    intro k
    have hdiag : Matrix.diagonal c * Matrix.diagonal c = 1 := by
      calc
        Matrix.diagonal c * Matrix.diagonal c =
            Matrix.diagonal c * (D₁.Uᵀ * D₁.U) * Matrix.diagonal c := by
          rw [hUtU₁, Matrix.mul_one]
        _ = (D₁.U * Matrix.diagonal c)ᵀ * (D₁.U * Matrix.diagonal c) := by
          rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
          simp only [Matrix.mul_assoc]
        _ = D₁.Vᵀ * D₁.V := by rw [hV₁_eq]
        _ = 1 := hVtV₁
    have hk := congrFun (congrFun hdiag k) k
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ↓reduceIte,
      Matrix.one_apply] at hk
    simpa [sq] using hk
  have hL₁_diag : L₁ = D₁.U * Matrix.diagonal (fun k ↦ b k * c k) * D₁.Uᵀ := by
    have hVT : D₁.Vᵀ = Matrix.diagonal c * D₁.Uᵀ := by
      rw [← hV₁_eq, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc
      L₁ = D₁.U * Matrix.diagonal b * D₁.Vᵀ := h1_factor.1.symm
      _ = D₁.U * (Matrix.diagonal b * Matrix.diagonal c) * D₁.Uᵀ := by
        rw [hVT]; simp only [Matrix.mul_assoc]
      _ = D₁.U * Matrix.diagonal (fun k ↦ b k * c k) * D₁.Uᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
  have hpair_ne : ∃ k₁ k₂ : ι₁, b k₁ * c k₁ ≠ b k₂ * c k₂ := by
    by_contra hconst
    push Not at hconst
    have hneι₁ : Nonempty ι₁ := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have h0 : (1 : Matrix V₁ V₁ ℝ) = 0 := by
        rw [← hUUt₁]
        ext a b
        simp [Matrix.mul_apply]
      rw [Fintype.linearIndependent_iff] at hLI₁
      have hbad := hLI₁ ![1, 0] (by simp [Fin.sum_univ_two, h0]) 0
      simp at hbad
    obtain ⟨k₀⟩ := hneι₁
    let r : ℝ := b k₀ * c k₀
    have hdiag_const : Matrix.diagonal (fun k ↦ b k * c k) = r • (1 : Matrix ι₁ ι₁ ℝ) := by
      ext a b
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs with h
      · subst h; simpa using hconst a k₀
      · simp
    have hL₁_smul : L₁ = r • (1 : Matrix V₁ V₁ ℝ) := by
      rw [hL₁_diag, hdiag_const, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUUt₁]
    rw [Fintype.linearIndependent_iff] at hLI₁
    have hsum : ∑ i : Fin 2, ![r, -1] i • ![1, L₁] i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hL₁_smul,
        smul_smul]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      ring
    have hbad := hLI₁ ![r, -1] hsum 1
    simp at hbad
  obtain ⟨k₁, k₂, hbc⟩ := hpair_ne
  let d : ℝ := b k₁ * c k₂ - b k₂ * c k₁
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hmul : d * (c k₁ * c k₂) = b k₁ * c k₁ - b k₂ * c k₂ := by
      calc
        d * (c k₁ * c k₂) = b k₁ * c k₁ * (c k₂ ^ 2) - b k₂ * c k₂ * (c k₁ ^ 2) := by
          dsimp only [d]; ring
        _ = b k₁ * c k₁ - b k₂ * c k₂ := by rw [hc_sq k₁, hc_sq k₂]; ring
    rw [hd0, zero_mul] at hmul
    exact hbc (sub_eq_zero.mp hmul.symm)
  let c' : ι₂ → ℝ := fun m ↦ d⁻¹ * (c k₂ * σ' (k₁, m) - c k₁ * σ' (k₂, m))
  let b' : ι₂ → ℝ := fun m ↦ d⁻¹ * (b k₁ * σ' (k₂, m) - b k₂ * σ' (k₁, m))
  have h2_I : D₂.U * Matrix.diagonal c' * D₂.Vᵀ = 1 := by
    have hc'_eq : D₂.U * Matrix.diagonal c' * D₂.Vᵀ =
        d⁻¹ • (c k₂ • M k₁ - c k₁ • M k₂) := by
      have hdiag_c' : Matrix.diagonal c' =
          d⁻¹ • (c k₂ • Matrix.diagonal (fun m ↦ σ' (k₁, m)) -
            c k₁ • Matrix.diagonal (fun m ↦ σ' (k₂, m))) := by
        ext a b
        simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, c']
        split_ifs <;> ring
      rw [hdiag_c', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hc'_eq, hMk k₁, hMk k₂]
    have hcomb : c k₂ • (b k₁ • (1 : Matrix V₂ V₂ ℝ) + c k₁ • L₂) -
        c k₁ • (b k₂ • (1 : Matrix V₂ V₂ ℝ) + c k₂ • L₂) = d • (1 : Matrix V₂ V₂ ℝ) := by
      simp only [smul_add, smul_smul, d]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hcomb, smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
  have h2_L : D₂.U * Matrix.diagonal b' * D₂.Vᵀ = L₂ := by
    have hb'_eq : D₂.U * Matrix.diagonal b' * D₂.Vᵀ =
        d⁻¹ • (b k₁ • M k₂ - b k₂ • M k₁) := by
      have hdiag_b' : Matrix.diagonal b' =
          d⁻¹ • (b k₁ • Matrix.diagonal (fun m ↦ σ' (k₂, m)) -
            b k₂ • Matrix.diagonal (fun m ↦ σ' (k₁, m))) := by
        ext a b
        simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, b']
        split_ifs <;> ring
      rw [hdiag_b', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hb'_eq, hMk k₁, hMk k₂]
    have hcomb : b k₁ • (b k₂ • (1 : Matrix V₂ V₂ ℝ) + c k₂ • L₂) -
        b k₂ • (b k₁ • (1 : Matrix V₂ V₂ ℝ) + c k₁ • L₂) = d • L₂ := by
      simp only [smul_add, smul_smul, d]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hcomb, smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
  exact ⟨hL₁_symm, isSymm_of_diagonal_factorization hVtV₂ h2_L h2_I⟩

/-- **Theorem 3.3**: for loopless non-edgeless finite digraphs `D₁`,
`D₂`, if the joint GFT $\mathcal{F}_\square$ and the separable GFT $\mathcal{F}_\otimes$ agree up
to any frequency bijection `e : ι ≃ ι₁ × ι₂`, then both `D₁` and `D₂` are symmetric (bidirected
simple graphs). -/
theorem isSymmetric_of_gftBox_eq_gftKron {V₁ V₂ ι ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [Fintype ι] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (hloop₁ : D₁.IsLoopless) (hloop₂ : D₂.IsLoopless)
    (hne₁ : D₁ ≠ ⊥) (hne₂ : D₂ ≠ ⊥)
    {D_svd₁ : MatrixSVD V₁ ι₁} {D_svd₂ : MatrixSVD V₂ ι₂} {D_box : MatrixSVD (V₁ × V₂) ι}
    (h₁ : D_svd₁.IsOrthoSVD (digraphInLaplacian D₁))
    (h₂ : D_svd₂.IsOrthoSVD (digraphInLaplacian D₂))
    (hbox : D_box.IsOrthoSVD (digraphInLaplacian (D₁.boxProd D₂)))
    (e : ι ≃ ι₁ × ι₂)
    (heq : ∀ x : V₁ × V₂ → ℝ,
      (gftBox D_box x).1 = (gftKron D_svd₁ D_svd₂ x).1 ∘ e ∧
      (gftBox D_box x).2 = (gftKron D_svd₁ D_svd₂ x).2 ∘ e) :
    (D₁.IsSymmetric ∧ D₂.IsSymmetric) ∧
      ∃ (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
        D₁ = G₁.toDigraph ∧ D₂ = G₂.toDigraph := by
  have hbox' : D_box.IsOrthoSVD
      (Matrix.kroneckerSum (digraphInLaplacian D₁) (digraphInLaplacian D₂)) := by
    rwa [← digraphInLaplacian_boxProd]
  have hsymm := isSymm_of_gftBox_eq_gftKron
    (linearIndependent_one_inLaplacian_of_isLoopless_ne_bot hloop₁ hne₁)
    (linearIndependent_one_inLaplacian_of_isLoopless_ne_bot hloop₂ hne₂)
    h₁ h₂ hbox' e heq
  have hs₁ : D₁.IsSymmetric := (isSymm_digraphInLaplacian_iff D₁).mp hsymm.1
  have hs₂ : D₂.IsSymmetric := (isSymm_digraphInLaplacian_iff D₂).mp hsymm.2
  refine ⟨⟨hs₁, hs₂⟩, ⟨D₁.Adj, ⟨fun _ _ h ↦ hs₁ h⟩, ⟨hloop₁⟩⟩,
    ⟨D₂.Adj, ⟨fun _ _ h ↦ hs₂ h⟩, ⟨hloop₂⟩⟩, rfl, rfl⟩

/-- **Theorem 3.3 with ascending SVD hypotheses**: for loopless
non-edgeless finite digraphs `D₁`, `D₂`, if ascending SVDs of `digraphInLaplacian D₁`,
`digraphInLaplacian D₂`, and `digraphInLaplacian (D₁.boxProd D₂)` have agreeing
$\mathcal{F}_\square$ and $\mathcal{F}_\otimes$ up to a frequency bijection `e : ι ≃ ι₁ × ι₂`,
then both `D₁` and `D₂` are symmetric. -/
theorem isSymmetric_of_ascSVD_gftBox_eq_gftKron {V₁ V₂ ι ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [Fintype ι] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂]
    [LinearOrder ι] [LinearOrder ι₁] [LinearOrder ι₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (hloop₁ : D₁.IsLoopless) (hloop₂ : D₂.IsLoopless)
    (hne₁ : D₁ ≠ ⊥) (hne₂ : D₂ ≠ ⊥)
    {D_svd₁ : MatrixSVD V₁ ι₁} {D_svd₂ : MatrixSVD V₂ ι₂} {D_box : MatrixSVD (V₁ × V₂) ι}
    (h₁ : D_svd₁.IsAscSVD (digraphInLaplacian D₁))
    (h₂ : D_svd₂.IsAscSVD (digraphInLaplacian D₂))
    (hbox : D_box.IsAscSVD (digraphInLaplacian (D₁.boxProd D₂)))
    (e : ι ≃ ι₁ × ι₂)
    (heq : ∀ x : V₁ × V₂ → ℝ,
      (gftBox D_box x).1 = (gftKron D_svd₁ D_svd₂ x).1 ∘ e ∧
      (gftBox D_box x).2 = (gftKron D_svd₁ D_svd₂ x).2 ∘ e) :
    (D₁.IsSymmetric ∧ D₂.IsSymmetric) ∧
      ∃ (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
        D₁ = G₁.toDigraph ∧ D₂ = G₂.toDigraph :=
  isSymmetric_of_gftBox_eq_gftKron hloop₁ hloop₂ hne₁ hne₂
    ((MatrixSVD.isAscSVD_def D_svd₁ _).mp h₁).1
    ((MatrixSVD.isAscSVD_def D_svd₂ _).mp h₂).1
    ((MatrixSVD.isAscSVD_def D_box _).mp hbox).1 e heq

/-- Unpermuted corollary of Theorem 3.3 on `ι = ι₁ × ι₂` when
`gftBox D_box x = gftKron D_svd₁ D_svd₂ x` identically. -/
theorem isSymmetric_of_gftBox_eq_gftKron_eq {V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (hloop₁ : D₁.IsLoopless) (hloop₂ : D₂.IsLoopless)
    (hne₁ : D₁ ≠ ⊥) (hne₂ : D₂ ≠ ⊥)
    {D_svd₁ : MatrixSVD V₁ ι₁} {D_svd₂ : MatrixSVD V₂ ι₂} {D_box : MatrixSVD (V₁ × V₂) (ι₁ × ι₂)}
    (h₁ : D_svd₁.IsOrthoSVD (digraphInLaplacian D₁))
    (h₂ : D_svd₂.IsOrthoSVD (digraphInLaplacian D₂))
    (hbox : D_box.IsOrthoSVD (digraphInLaplacian (D₁.boxProd D₂)))
    (heq : ∀ x : V₁ × V₂ → ℝ, gftBox D_box x = gftKron D_svd₁ D_svd₂ x) :
    (D₁.IsSymmetric ∧ D₂.IsSymmetric) ∧
      ∃ (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
        D₁ = G₁.toDigraph ∧ D₂ = G₂.toDigraph :=
  isSymmetric_of_gftBox_eq_gftKron hloop₁ hloop₂ hne₁ hne₂ h₁ h₂ hbox (Equiv.refl (ι₁ × ι₂))
    fun x ↦ ⟨congrArg Prod.fst (heq x), congrArg Prod.snd (heq x)⟩

end Theorem33AndAppendixC

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive intended-domain non-vacuity witness for eq. 3.7 on the
Cartesian product of the nontrivial simple graphs `K₂` (`SimpleGraph.completeGraph (Fin 2)`) and
`P₃` (`SimpleGraph.pathGraph 3`). -/
theorem witness_undirected_gftBox_eq_gftKron :
    let G₁ : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
    let G₂ : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let D₁ := G₁.toDigraph
    let D₂ := G₂.toDigraph
    D₁ ≠ ⊥ ∧ D₂ ≠ ⊥ ∧
      ∃ (S₁ : MatrixSVD (Fin 2) (Fin 2)) (S₂ : MatrixSVD (Fin 3) (Fin 3))
        (S_box : MatrixSVD (Fin 2 × Fin 3) (Fin 6)),
        S₁.IsAscSVD (digraphInLaplacian D₁) ∧ S₁.U = S₁.V ∧
        S₂.IsAscSVD (digraphInLaplacian D₂) ∧ S₂.U = S₂.V ∧
        S_box.IsAscSVD (digraphInLaplacian (D₁.boxProd D₂)) ∧ S_box.U = S_box.V ∧
        ∀ x : Fin 2 × Fin 3 → ℝ,
          (gftBox S_box x).2 = 0 ∧
          (gftKron S₁ S₂ x).2 = 0 ∧
          ∀ k : Fin 6,
            (gftBox S_box x).1 k = (gftKron S₁ S₂ x).1 (kronFreqSortEquiv S₁.s S₂.s k) ∧
            (gftBox S_box x).1 k = ((S₁.U ⊗ₖ S₂.U)ᵀ *ᵥ x) (kronFreqSortEquiv S₁.s S₂.s k) := by
  classical
  intro G₁ G₂ D₁ D₂
  have hne₁ : D₁ ≠ ⊥ := fun h ↦ by
    have hadj : D₁.Adj 0 1 := by simp [D₁, G₁]
    rw [h] at hadj
    exact hadj
  have hne₂ : D₂ ≠ ⊥ := fun h ↦ by
    have hadj : D₂.Adj 0 1 := by simp [D₂, G₂, SimpleGraph.pathGraph_adj]
    rw [h] at hadj
    exact hadj
  obtain ⟨S₁, S₂, S_box, hS₁, hUV₁, hS₂, hUV₂, hbox, hUVb, hcoinc⟩ :=
    undirected_digraph_gftBox_eq_gftKron G₁.isSymmetric_toDigraph G₂.isSymmetric_toDigraph
  exact ⟨hne₁, hne₂, S₁, S₂, S_box, hS₁, hUV₁, hS₂, hUV₂, hbox, hUVb, hcoinc⟩

/-- Positive intended-domain non-vacuity witness for Theorem 2.2
on the non-symmetric directed grid `(Digraph.orientedPath 2).boxProd (Digraph.orientedPath 2)` at
bandwidth `M = 2`, establishing `¬ D.IsSymmetric`, `0 < S.s ⟨2 - 1, _⟩`, and the full chained
approximation estimate `l2Norm_sub_lowFreqBox_le_digraph`. -/
theorem witness_theorem22_orientedPath_boxProd :
    let P := Digraph.orientedPath 2
    let D := P.boxProd P
    ¬ D.IsSymmetric ∧
      ∃ S : MatrixSVD (Fin 2 × Fin 2) (Fin 4),
        S.IsAscSVD (digraphInLaplacian D) ∧
        0 < S.s ⟨2 - 1, by omega⟩ ∧
        ∀ x : Fin 2 × Fin 2 → ℝ,
          l2Norm (x - lowFreqBox S 2 x) ≤
            (1 / (2 * S.s ⟨2 - 1, by omega⟩)) *
              (l2Norm (digraphInLaplacian D *ᵥ x) +
                l2Norm ((digraphInLaplacian D)ᵀ *ᵥ x)) ∧
          (1 / (2 * S.s ⟨2 - 1, by omega⟩)) *
              (l2Norm (digraphInLaplacian D *ᵥ x) +
                l2Norm ((digraphInLaplacian D)ᵀ *ᵥ x)) ≤
            (1 / (2 * S.s ⟨2 - 1, by omega⟩)) *
              (l2Norm ((digraphInLaplacian P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) +
                l2Norm (((digraphInLaplacian P)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) +
                l2Norm (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ digraphInLaplacian P) *ᵥ x) +
                l2Norm (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (digraphInLaplacian P)ᵀ) *ᵥ x)) := by
  classical
  intro P D
  have hP_loop : P.IsLoopless := (Digraph.isOriented_orientedPath 2).isLoopless
  have hnsymm : ¬ D.IsSymmetric := by
    intro hs
    have h01 : D.Adj (0, 0) (0, 1) := Or.inr ⟨rfl, rfl⟩
    have h10 := hs h01
    rcases h10 with ⟨h1, _⟩ | ⟨_, h2⟩
    · simp [P] at h1
    · simp [P] at h2
  obtain ⟨S, hS⟩ := exists_isAscSVD_fin (by simp : Fintype.card (Fin 2 × Fin 2) = 4)
    (digraphInLaplacian D)
  have hker : ∀ y : Fin 2 × Fin 2 → ℝ,
      digraphInLaplacian D *ᵥ y = 0 → ∀ u : Fin 2 × Fin 2, y u = y (0, 0) := by
    intro y hy u
    have hL_apply : ∀ a b : Fin 2 × Fin 2,
        digraphInLaplacian D a b =
          (if a = b then (D.inDegree a : ℝ) else 0) - if D.Adj b a then 1 else 0 :=
      fun a b ↦ digraphInLaplacian_apply D a b
    have hp0 : P.inDegree 0 = 0 := by
      rw [Digraph.inDegree_eq_zero_iff]
      intro x hx; simp [P] at hx
    have hp1 : P.inDegree 1 = 1 := by
      rw [Digraph.inDegree_eq_card_filter]
      have heq : Finset.univ.filter (fun x : Fin 2 ↦ P.Adj x 1) = {0} := by
        ext x; fin_cases x <;> simp [P]
      rw [heq, Finset.card_singleton]
    have hdeg01 : D.inDegree (0, 1) = 1 := by
      dsimp only [D]
      rw [Digraph.inDegree_boxProd (.inl hP_loop)]
      dsimp only
      rw [hp0, hp1]
    have hdeg10 : D.inDegree (1, 0) = 1 := by
      dsimp only [D]
      rw [Digraph.inDegree_boxProd (.inl hP_loop)]
      dsimp only
      rw [hp1, hp0]
    have hdeg11 : D.inDegree (1, 1) = 2 := by
      dsimp only [D]
      rw [Digraph.inDegree_boxProd (.inl hP_loop)]
      dsimp only
      rw [hp1]
    have hy01 : (digraphInLaplacian D *ᵥ y) (0, 1) = 0 := congrFun hy (0, 1)
    have hy10 : (digraphInLaplacian D *ᵥ y) (1, 0) = 0 := congrFun hy (1, 0)
    have hy11 : (digraphInLaplacian D *ᵥ y) (1, 1) = 0 := congrFun hy (1, 1)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hL_apply,
      hdeg01, hdeg10, hdeg11, D, P, Digraph.boxProd_adj, Digraph.orientedPath_adj]
      at hy01 hy10 hy11
    norm_num at hy01 hy10 hy11
    rcases u with ⟨u₁, u₂⟩
    fin_cases u₁ <;> fin_cases u₂ <;> dsimp <;> linarith
  have hs1_pos : 0 < S.s ⟨2 - 1, by omega⟩ := by
    have hS' := hS
    rw [MatrixSVD.isAscSVD_def, MatrixSVD.isOrthoSVD_def] at hS'
    rcases hS' with ⟨⟨_, _, hVtV, _, hs_nn, hLeval⟩, hs_mono⟩
    by_contra hle
    have hle' : ¬ 0 < S.s (1 : Fin 4) := hle
    have hs1_eq : S.s (1 : Fin 4) = 0 := le_antisymm (not_lt.mp hle') (hs_nn (1 : Fin 4))
    have hs0_eq : S.s (0 : Fin 4) = 0 :=
      le_antisymm ((hs_mono (by decide : (0 : Fin 4) ≤ 1)).trans hs1_eq.le) (hs_nn (0 : Fin 4))
    have hmulV : ∀ k : Fin 4, S.s k = 0 →
        digraphInLaplacian D *ᵥ (fun uv ↦ S.V uv k) = 0 := by
      intro k hk
      have hVtV_col : S.Vᵀ *ᵥ (fun uv ↦ S.V uv k) = Pi.single (M := fun _ ↦ ℝ) k 1 := by
        ext j
        calc
          (S.Vᵀ *ᵥ fun uv ↦ S.V uv k) j = (S.Vᵀ * S.V) j k := by
            simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
          _ = (1 : Matrix (Fin 4) (Fin 4) ℝ) j k := by rw [hVtV]
          _ = Pi.single (M := fun _ ↦ ℝ) k 1 j := by
            by_cases hjk : j = k
            · subst hjk; simp
            · simp [hjk]
      have hdiag0 : Matrix.diagonal S.s *ᵥ Pi.single (M := fun _ ↦ ℝ) k 1 = 0 := by
        ext j
        by_cases hjk : j = k
        · subst hjk; simp [Matrix.mulVec_diagonal, hk]
        · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hjk]
      rw [hLeval, MatrixSVD.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVtV_col,
        hdiag0, Matrix.mulVec_zero]
    have hv0 : ∀ u : Fin 2 × Fin 2, S.V u (0 : Fin 4) = S.V (0, 0) (0 : Fin 4) :=
      hker _ (hmulV (0 : Fin 4) hs0_eq)
    have hv1 : ∀ u : Fin 2 × Fin 2, S.V u (1 : Fin 4) = S.V (0, 0) (1 : Fin 4) :=
      hker _ (hmulV (1 : Fin 4) hs1_eq)
    have h00 := congrFun (congrFun hVtV (0 : Fin 4)) (0 : Fin 4)
    have h11 := congrFun (congrFun hVtV (1 : Fin 4)) (1 : Fin 4)
    have h01 := congrFun (congrFun hVtV (0 : Fin 4)) (1 : Fin 4)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
      Fintype.sum_prod_type, Fin.sum_univ_two, hv0, hv1] at h00 h11 h01
    have h01' : S.V (0, 0) 0 * S.V (0, 0) 1 = 0 := by
      have hne : (0 : Fin 4) ≠ 1 := by decide
      simp only [hne, ↓reduceIte] at h01
      linarith
    rcases mul_eq_zero.mp h01' with h0 | h1 <;> nlinarith
  exact ⟨hnsymm, S, hS, hs1_pos,
    fun x ↦ l2Norm_sub_lowFreqBox_le_digraph hS (by omega) (by decide) hs1_pos x⟩

/-- Positive intended-domain non-vacuity witness for Theorem 3.3,
showing that the full hypothesis bundle of `isSymmetric_of_gftBox_eq_gftKron` and
`isSymmetric_of_ascSVD_gftBox_eq_gftKron` is jointly inhabited on the non-edgeless loopless graphs
`K₂` (`SimpleGraph.completeGraph (Fin 2)`) and `P₃` (`SimpleGraph.pathGraph 3`). -/
theorem witness_theorem33_pos :
    let D₁ := (SimpleGraph.completeGraph (Fin 2)).toDigraph
    let D₂ := (SimpleGraph.pathGraph 3).toDigraph
    ∃ (D_svd₁ : MatrixSVD (Fin 2) (Fin 2)) (D_svd₂ : MatrixSVD (Fin 3) (Fin 3))
      (D_box : MatrixSVD (Fin 2 × Fin 3) (Fin 6)) (e : Fin 6 ≃ Fin 2 × Fin 3),
      D₁.IsLoopless ∧ D₂.IsLoopless ∧ D₁ ≠ ⊥ ∧ D₂ ≠ ⊥ ∧
      D_svd₁.IsAscSVD (digraphInLaplacian D₁) ∧
      D_svd₂.IsAscSVD (digraphInLaplacian D₂) ∧
      D_box.IsAscSVD (digraphInLaplacian (D₁.boxProd D₂)) ∧
      D_svd₁.IsOrthoSVD (digraphInLaplacian D₁) ∧
      D_svd₂.IsOrthoSVD (digraphInLaplacian D₂) ∧
      D_box.IsOrthoSVD (digraphInLaplacian (D₁.boxProd D₂)) ∧
      (∀ x : Fin 2 × Fin 3 → ℝ,
        (gftBox D_box x).1 = (gftKron D_svd₁ D_svd₂ x).1 ∘ e ∧
        (gftBox D_box x).2 = (gftKron D_svd₁ D_svd₂ x).2 ∘ e) ∧
      (D₁.IsSymmetric ∧ D₂.IsSymmetric) ∧
      ∃ (G₁ : SimpleGraph (Fin 2)) (G₂ : SimpleGraph (Fin 3)),
        D₁ = G₁.toDigraph ∧ D₂ = G₂.toDigraph := by
  intro D₁ D₂
  obtain ⟨hne₁, hne₂, S₁, S₂, S_box, hS₁, _, hS₂, _, hbox, _, hcoinc⟩ :=
    witness_undirected_gftBox_eq_gftKron
  have ho₁ : S₁.IsOrthoSVD (digraphInLaplacian D₁) :=
    (MatrixSVD.isAscSVD_def S₁ _).mp hS₁ |>.1
  have ho₂ : S₂.IsOrthoSVD (digraphInLaplacian D₂) :=
    (MatrixSVD.isAscSVD_def S₂ _).mp hS₂ |>.1
  have hob : S_box.IsOrthoSVD (digraphInLaplacian (D₁.boxProd D₂)) :=
    (MatrixSVD.isAscSVD_def S_box _).mp hbox |>.1
  have hloop₁ : D₁.IsLoopless := SimpleGraph.isLoopless_toDigraph _
  have hloop₂ : D₂.IsLoopless := SimpleGraph.isLoopless_toDigraph _
  have hthm := isSymmetric_of_ascSVD_gftBox_eq_gftKron hloop₁ hloop₂ hne₁ hne₂ hS₁ hS₂ hbox
    (kronFreqSortEquiv S₁.s S₂.s) fun x ↦
      ⟨funext fun k ↦ (hcoinc x).2.2 k |>.1, funext fun k ↦ by
        simp [(hcoinc x).1, (hcoinc x).2.1]⟩
  exact ⟨S₁, S₂, S_box, kronFreqSortEquiv S₁.s S₂.s, hloop₁, hloop₂, hne₁, hne₂,
    hS₁, hS₂, hbox, ho₁, ho₂, hob, fun x ↦ ⟨funext fun k ↦ (hcoinc x).2.2 k |>.1, funext fun k ↦ by
      simp [(hcoinc x).1, (hcoinc x).2.1]⟩, hthm.1, hthm.2⟩

/-- Negative sharpness witness for Theorem 3.3: dropping the
non-edgelessness assumption `D₁ ≠ ⊥` permits $\mathcal{F}_\square = \mathcal{F}_\otimes$ (even
with ascending SVDs on non-subsingleton vertex sets `Fin 2 × Fin 2`) while `D₂` fails to be
symmetric (`D₁ = ⊥ : Digraph (Fin 2)` and `D₂ = Digraph.orientedPath 2`). -/
theorem witness_theorem33_sharpness_edgeless :
    let D₁ : Digraph (Fin 2) := ⊥
    let D₂ : Digraph (Fin 2) := Digraph.orientedPath 2
    ∃ (D_svd₁ : MatrixSVD (Fin 2) (Fin 2)) (D_svd₂ : MatrixSVD (Fin 2) (Fin 2))
      (D_box : MatrixSVD (Fin 2 × Fin 2) (Fin 4)) (e : Fin 4 ≃ Fin 2 × Fin 2),
      D₁.IsLoopless ∧ D₂.IsLoopless ∧ D₂ ≠ ⊥ ∧ ¬ D₂.IsSymmetric ∧
      D_svd₁.IsAscSVD (digraphInLaplacian D₁) ∧
      D_svd₂.IsAscSVD (digraphInLaplacian D₂) ∧
      D_box.IsAscSVD (digraphInLaplacian (D₁.boxProd D₂)) ∧
      ∀ x : Fin 2 × Fin 2 → ℝ,
        (gftBox D_box x).1 = (gftKron D_svd₁ D_svd₂ x).1 ∘ e ∧
        (gftBox D_box x).2 = (gftKron D_svd₁ D_svd₂ x).2 ∘ e := by
  intro D₁ D₂
  have hloop₁ : D₁.IsLoopless := Digraph.isLoopless_bot
  have hloop₂ : D₂.IsLoopless := (Digraph.isOriented_orientedPath 2).isLoopless
  have hne₂ : D₂ ≠ ⊥ := fun h ↦ by
    have hadj : D₂.Adj 0 1 := rfl
    rw [h] at hadj
    exact hadj
  have hnsymm₂ : ¬ D₂.IsSymmetric := fun hs ↦ by
    have h10 : D₂.Adj 1 0 := hs (rfl : D₂.Adj 0 1)
    simp [D₂] at h10
  have hL₁_zero : digraphInLaplacian D₁ = 0 := by
    ext i j
    classical
    simp [digraphInLaplacian_apply, D₁, Digraph.inDegree_bot]
  let D_svd₁ : MatrixSVD (Fin 2) (Fin 2) := ⟨1, 0, 1⟩
  have hD₁ : D_svd₁.IsAscSVD (digraphInLaplacian D₁) := by
    rw [MatrixSVD.isAscSVD_def, MatrixSVD.isOrthoSVD_def]
    refine ⟨⟨by simp [D_svd₁], by simp [D_svd₁], by simp [D_svd₁], by simp [D_svd₁],
      fun _ ↦ le_rfl, ?_⟩, fun _ _ _ ↦ le_rfl⟩
    rw [hL₁_zero, MatrixSVD.eval_def]
    simp [D_svd₁]
  obtain ⟨D_svd₂, hD₂⟩ := exists_isAscSVD_fin (by simp : Fintype.card (Fin 2) = 2)
    (digraphInLaplacian D₂)
  let e : Fin 4 ≃ Fin 2 × Fin 2 := finProdFinEquiv.symm.trans (Equiv.prodComm (Fin 2) (Fin 2))
  let U_box : Matrix (Fin 2 × Fin 2) (Fin 4) ℝ := (D_svd₁.U ⊗ₖ D_svd₂.U).submatrix id e
  let V_box : Matrix (Fin 2 × Fin 2) (Fin 4) ℝ := (D_svd₁.V ⊗ₖ D_svd₂.V).submatrix id e
  let s_box : Fin 4 → ℝ := fun k ↦ D_svd₂.s (e k).2
  let D_box : MatrixSVD (Fin 2 × Fin 2) (Fin 4) := ⟨U_box, s_box, V_box⟩
  have hD₂' := hD₂
  rw [MatrixSVD.isAscSVD_def, MatrixSVD.isOrthoSVD_def] at hD₂'
  rcases hD₂' with ⟨⟨hUtU₂, hUUt₂, hVtV₂, hVVt₂, hs₂_nn, hL₂⟩, hs₂_mono⟩
  have hbox : D_box.IsAscSVD (digraphInLaplacian (D₁.boxProd D₂)) := by
    rw [MatrixSVD.isAscSVD_def, MatrixSVD.isOrthoSVD_def]
    have hUtU_k : (D_svd₁.U ⊗ₖ D_svd₂.U)ᵀ * (D_svd₁.U ⊗ₖ D_svd₂.U) = 1 :=
      kronecker_transpose_mul_self (by simp [D_svd₁]) hUtU₂
    have hUUt_k : (D_svd₁.U ⊗ₖ D_svd₂.U) * (D_svd₁.U ⊗ₖ D_svd₂.U)ᵀ = 1 :=
      kronecker_mul_transpose_self (by simp [D_svd₁]) hUUt₂
    have hVtV_k : (D_svd₁.V ⊗ₖ D_svd₂.V)ᵀ * (D_svd₁.V ⊗ₖ D_svd₂.V) = 1 :=
      kronecker_transpose_mul_self (by simp [D_svd₁]) hVtV₂
    have hVVt_k : (D_svd₁.V ⊗ₖ D_svd₂.V) * (D_svd₁.V ⊗ₖ D_svd₂.V)ᵀ = 1 :=
      kronecker_mul_transpose_self (by simp [D_svd₁]) hVVt₂
    refine ⟨⟨submatrix_id_equiv_transpose_mul hUtU_k e,
      submatrix_id_equiv_mul_transpose hUUt_k e,
      submatrix_id_equiv_transpose_mul hVtV_k e,
      submatrix_id_equiv_mul_transpose hVVt_k e,
      fun k ↦ hs₂_nn (e k).2, ?_⟩, ?_⟩
    · rw [digraphInLaplacian_boxProd, hL₁_zero, Matrix.kroneckerSum_zero_left]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      rw [MatrixSVD.eval_apply]
      have hcomp :
          (∑ k : Fin 4, U_box (i₁, i₂) k * s_box k * V_box (j₁, j₂) k) =
            ∑ p : Fin 2 × Fin 2,
              (D_svd₁.U ⊗ₖ D_svd₂.U) (i₁, i₂) p * D_svd₂.s p.2 *
                (D_svd₁.V ⊗ₖ D_svd₂.V) (j₁, j₂) p := by
        simpa [U_box, V_box, s_box] using Equiv.sum_comp e
          (fun p : Fin 2 × Fin 2 ↦
            (D_svd₁.U ⊗ₖ D_svd₂.U) (i₁, i₂) p * D_svd₂.s p.2 *
              (D_svd₁.V ⊗ₖ D_svd₂.V) (j₁, j₂) p)
      rw [hcomp, Fintype.sum_prod_type]
      simp only [Matrix.kronecker_apply, D_svd₁, Matrix.one_apply]
      have hsum :
          ∑ p₁ : Fin 2, ∑ p₂ : Fin 2,
              ((if i₁ = p₁ then (1 : ℝ) else 0) * D_svd₂.U i₂ p₂) * D_svd₂.s p₂ *
                ((if j₁ = p₁ then (1 : ℝ) else 0) * D_svd₂.V j₂ p₂) =
            (if i₁ = j₁ then (1 : ℝ) else 0) *
              ∑ p₂ : Fin 2, D_svd₂.U i₂ p₂ * D_svd₂.s p₂ * D_svd₂.V j₂ p₂ := by
        rw [Finset.sum_eq_single i₁]
        · simp only [↓reduceIte, one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
          by_cases hij : i₁ = j₁
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · intro p₁ _ hp₁
          simp [hp₁.symm]
        · intro hi; exact absurd (Finset.mem_univ i₁) hi
      rw [hsum, ← MatrixSVD.eval_apply, ← hL₂]
    · intro a b hab
      apply hs₂_mono
      have hmono : ∀ x y : Fin 4, x ≤ y → (e x).2 ≤ (e y).2 := by decide
      exact hmono a b hab
  refine ⟨D_svd₁, D_svd₂, D_box, e, hloop₁, hloop₂, hne₂, hnsymm₂, hD₁, hD₂, hbox, fun x ↦ ?_⟩
  constructor <;> ext k <;>
    simp [gftBox_def, gftKron_def, D_box, U_box, V_box]

/-- Negative sharpness witness showing that `D₁.IsLoopless` is indispensable in Theorem 3.3:
taking `D₁ : Digraph (Fin 2)` with a single self-loop at `0` (so `D₁ ≠ ⊥`
and `¬ D₁.IsLoopless`) and `D₂ := Digraph.orientedPath 2` yields `digraphInLaplacian D₁ = 0`,
permitting $\mathcal{F}_\square = \mathcal{F}_\otimes$ with ascending SVDs while
`¬ D₂.IsSymmetric`. -/
theorem witness_theorem33_sharpness_selfLoop :
    let D₁ : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 0⟩
    let D₂ : Digraph (Fin 2) := Digraph.orientedPath 2
    D₁ ≠ ⊥ ∧ ¬ D₁.IsLoopless ∧ D₂.IsLoopless ∧ D₂ ≠ ⊥ ∧ ¬ D₂.IsSymmetric ∧
      digraphInLaplacian D₁ = 0 ∧
      ∃ (D_svd₁ : MatrixSVD (Fin 2) (Fin 2)) (D_svd₂ : MatrixSVD (Fin 2) (Fin 2))
        (D_box : MatrixSVD (Fin 2 × Fin 2) (Fin 4)) (e : Fin 4 ≃ Fin 2 × Fin 2),
        D_svd₁.IsAscSVD (digraphInLaplacian D₁) ∧
        D_svd₂.IsAscSVD (digraphInLaplacian D₂) ∧
        D_box.IsAscSVD (digraphInLaplacian (D₁.boxProd D₂)) ∧
        ∀ x : Fin 2 × Fin 2 → ℝ,
          (gftBox D_box x).1 = (gftKron D_svd₁ D_svd₂ x).1 ∘ e ∧
          (gftBox D_box x).2 = (gftKron D_svd₁ D_svd₂ x).2 ∘ e := by
  intro D₁ D₂
  have hne₁ : D₁ ≠ ⊥ := fun h ↦ by
    have hadj : D₁.Adj 0 0 := ⟨rfl, rfl⟩
    rw [h] at hadj
    exact hadj
  have hnl₁ : ¬ D₁.IsLoopless := fun h ↦ h 0 ⟨rfl, rfl⟩
  have hloop₂ : D₂.IsLoopless := (Digraph.isOriented_orientedPath 2).isLoopless
  have hne₂ : D₂ ≠ ⊥ := fun h ↦ by
    have hadj : D₂.Adj 0 1 := rfl
    rw [h] at hadj
    exact hadj
  have hnsymm₂ : ¬ D₂.IsSymmetric := fun hs ↦ by
    have h10 : D₂.Adj 1 0 := hs (rfl : D₂.Adj 0 1)
    simp [D₂] at h10
  have hL₁_zero : digraphInLaplacian D₁ = 0 := by
    rw [← digraphInLaplacian_loopless D₁]
    have hloopless_bot : D₁.loopless = ⊥ := by
      ext u v
      simp only [Digraph.loopless_adj, Digraph.bot_adj, iff_false, not_and]
      rintro ⟨rfl, rfl⟩
      exact fun hne ↦ hne rfl
    rw [hloopless_bot]
    ext i j
    classical
    simp [digraphInLaplacian_apply, Digraph.inDegree_bot]
  let D_svd₁ : MatrixSVD (Fin 2) (Fin 2) := ⟨1, 0, 1⟩
  have hD₁ : D_svd₁.IsAscSVD (digraphInLaplacian D₁) := by
    rw [MatrixSVD.isAscSVD_def, MatrixSVD.isOrthoSVD_def]
    refine ⟨⟨by simp [D_svd₁], by simp [D_svd₁], by simp [D_svd₁], by simp [D_svd₁],
      fun _ ↦ le_rfl, ?_⟩, fun _ _ _ ↦ le_rfl⟩
    rw [hL₁_zero, MatrixSVD.eval_def]
    simp [D_svd₁]
  obtain ⟨D_svd₂, hD₂⟩ := exists_isAscSVD_fin (by simp : Fintype.card (Fin 2) = 2)
    (digraphInLaplacian D₂)
  let e : Fin 4 ≃ Fin 2 × Fin 2 := finProdFinEquiv.symm.trans (Equiv.prodComm (Fin 2) (Fin 2))
  let U_box : Matrix (Fin 2 × Fin 2) (Fin 4) ℝ := (D_svd₁.U ⊗ₖ D_svd₂.U).submatrix id e
  let V_box : Matrix (Fin 2 × Fin 2) (Fin 4) ℝ := (D_svd₁.V ⊗ₖ D_svd₂.V).submatrix id e
  let s_box : Fin 4 → ℝ := fun k ↦ D_svd₂.s (e k).2
  let D_box : MatrixSVD (Fin 2 × Fin 2) (Fin 4) := ⟨U_box, s_box, V_box⟩
  have hD₂' := hD₂
  rw [MatrixSVD.isAscSVD_def, MatrixSVD.isOrthoSVD_def] at hD₂'
  rcases hD₂' with ⟨⟨hUtU₂, hUUt₂, hVtV₂, hVVt₂, hs₂_nn, hL₂⟩, hs₂_mono⟩
  have hbox : D_box.IsAscSVD (digraphInLaplacian (D₁.boxProd D₂)) := by
    rw [MatrixSVD.isAscSVD_def, MatrixSVD.isOrthoSVD_def]
    have hUtU_k : (D_svd₁.U ⊗ₖ D_svd₂.U)ᵀ * (D_svd₁.U ⊗ₖ D_svd₂.U) = 1 :=
      kronecker_transpose_mul_self (by simp [D_svd₁]) hUtU₂
    have hUUt_k : (D_svd₁.U ⊗ₖ D_svd₂.U) * (D_svd₁.U ⊗ₖ D_svd₂.U)ᵀ = 1 :=
      kronecker_mul_transpose_self (by simp [D_svd₁]) hUUt₂
    have hVtV_k : (D_svd₁.V ⊗ₖ D_svd₂.V)ᵀ * (D_svd₁.V ⊗ₖ D_svd₂.V) = 1 :=
      kronecker_transpose_mul_self (by simp [D_svd₁]) hVtV₂
    have hVVt_k : (D_svd₁.V ⊗ₖ D_svd₂.V) * (D_svd₁.V ⊗ₖ D_svd₂.V)ᵀ = 1 :=
      kronecker_mul_transpose_self (by simp [D_svd₁]) hVVt₂
    refine ⟨⟨submatrix_id_equiv_transpose_mul hUtU_k e,
      submatrix_id_equiv_mul_transpose hUUt_k e,
      submatrix_id_equiv_transpose_mul hVtV_k e,
      submatrix_id_equiv_mul_transpose hVVt_k e,
      fun k ↦ hs₂_nn (e k).2, ?_⟩, ?_⟩
    · rw [digraphInLaplacian_boxProd, hL₁_zero, Matrix.kroneckerSum_zero_left]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      rw [MatrixSVD.eval_apply]
      have hcomp :
          (∑ k : Fin 4, U_box (i₁, i₂) k * s_box k * V_box (j₁, j₂) k) =
            ∑ p : Fin 2 × Fin 2,
              (D_svd₁.U ⊗ₖ D_svd₂.U) (i₁, i₂) p * D_svd₂.s p.2 *
                (D_svd₁.V ⊗ₖ D_svd₂.V) (j₁, j₂) p := by
        simpa [U_box, V_box, s_box] using Equiv.sum_comp e
          (fun p : Fin 2 × Fin 2 ↦
            (D_svd₁.U ⊗ₖ D_svd₂.U) (i₁, i₂) p * D_svd₂.s p.2 *
              (D_svd₁.V ⊗ₖ D_svd₂.V) (j₁, j₂) p)
      rw [hcomp, Fintype.sum_prod_type]
      simp only [Matrix.kronecker_apply, D_svd₁, Matrix.one_apply]
      have hsum :
          ∑ p₁ : Fin 2, ∑ p₂ : Fin 2,
              ((if i₁ = p₁ then (1 : ℝ) else 0) * D_svd₂.U i₂ p₂) * D_svd₂.s p₂ *
                ((if j₁ = p₁ then (1 : ℝ) else 0) * D_svd₂.V j₂ p₂) =
            (if i₁ = j₁ then (1 : ℝ) else 0) *
              ∑ p₂ : Fin 2, D_svd₂.U i₂ p₂ * D_svd₂.s p₂ * D_svd₂.V j₂ p₂ := by
        rw [Finset.sum_eq_single i₁]
        · simp only [↓reduceIte, one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
          by_cases hij : i₁ = j₁
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · intro p₁ _ hp₁
          simp [hp₁.symm]
        · intro hi; exact absurd (Finset.mem_univ i₁) hi
      rw [hsum, ← MatrixSVD.eval_apply, ← hL₂]
    · intro a b hab
      apply hs₂_mono
      have hmono : ∀ x y : Fin 4, x ≤ y → (e x).2 ≤ (e y).2 := by decide
      exact hmono a b hab
  refine ⟨hne₁, hnl₁, hloop₂, hne₂, hnsymm₂, hL₁_zero,
    D_svd₁, D_svd₂, D_box, e, hD₁, hD₂, hbox, fun x ↦ ?_⟩
  constructor <;> ext k <;>
    simp [gftBox_def, gftKron_def, D_box, U_box, V_box]

end Witnesses

end Papers.arxiv_2209_01336
