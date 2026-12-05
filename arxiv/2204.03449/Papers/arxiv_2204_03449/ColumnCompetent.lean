module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, R. Deb, A. K. Das, "Column
   competent tensors and tensor complementarity problem", arXiv:2204.03449,
   https://arxiv.org/abs/2204.03449. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03449.Preliminaries

/-!
# Section 3 (Part 1): Column Competent Tensors and Tensor-Theoretic Properties

This module formalizes Definition 3.1, Theorems 3.1–3.6, Corollary 3.1, Propositions 3.3–3.4,
Lemma 3.1, and Corollary 3.2 of A. Dutta, R. Deb, and A. K. Das, *"Column competent tensors
and tensor complementarity problem"* (`arXiv:2204.03449v1`).

Note: Propositions 3.1–3.2 and Examples 3.1–3.5 (including formal counterexamples and repaired
versions for Propositions 3.1 and 3.2) are formalized in
`Papers/arxiv_2204_03449/ExamplesAndErrata.lean`.

## Main declarations

- **Principal subtensor inheritance**: `thm_3_1_principalSubtensor`,
  `thm_3_1_principalSubtensorByFinset`.
- **Diagonal scaling, diagonal conjugation, and permutation similarity**:
  `thm_3_2_diagonal_scaling`, `cor_3_1_diagonal_conj`, `thm_3_3_perm_similarity`.
- **Relations with column adequacy, positive semidefiniteness, kernels, `R₀`, and
  nondegeneracy**: `thm_3_4_isColumnAdequate_of_isPosSemidef`,
  `prop_3_3_tcpSolution_zero`, `thm_3_5_kerHadamard_eq_ker`,
  `prop_3_4_isR0Tensor_of_isNondegenerate`, `thm_3_6_isColumnCompetent_of_isNondegenerate`.
- **Row-diagonal characterizations**: `lem_3_1_rowDiagonal_even`,
  `cor_3_2_rowDiagonal_of_majorizationMatrix`.

## Source correspondence

- `Competent-1.tex`, Section 3 (*Main results*, before Subsection
  3.1):
  - Definition 3.1 (Column competent tensor): `CubicTensor.IsColumnCompetent`.
  - Theorem 3.1: `thm_3_1_principalSubtensor`, `thm_3_1_principalSubtensorByFinset`.
  - Theorem 3.2: `thm_3_2_diagonal_scaling`.
  - Corollary 3.1: `cor_3_1_diagonal_conj`.
  - Theorem 3.3: `thm_3_3_perm_similarity`.
  - Theorem 3.4: `thm_3_4_isColumnAdequate_of_isPosSemidef`.
  - Proposition 3.3: `prop_3_3_tcpSolution_zero`.
  - Theorem 3.5: `thm_3_5_kerHadamard_eq_ker`.
  - Proposition 3.4: `prop_3_4_isR0Tensor_of_isNondegenerate`.
  - Theorem 3.6: `thm_3_6_isColumnCompetent_of_isNondegenerate`.
  - Lemma 3.1: `lem_3_1_rowDiagonal_even`.
  - Corollary 3.2: `cor_3_2_rowDiagonal_of_majorizationMatrix`.

## Formalization Notes

Theorem 3.4 generalizes the source paper's even-order hypothesis to `0 < m`. Discrepancies in
Propositions 3.1 and 3.2 are documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2204_03449

open Matrix

section MainTensorTheorems

variable {m n r : ℕ}

/-- **Theorem 3.1**: every principal subtensor of a column competent tensor along an injective map
`e : Fin r → Fin n` is column competent. -/
theorem thm_3_1_principalSubtensor {A : CubicTensor m n ℝ} (hA : A.IsColumnCompetent)
    {e : Fin r → Fin n} (he : Function.Injective e) :
    (A.principalSubtensor e).IsColumnCompetent :=
  hA.principalSubtensor he

/-- **Theorem 3.1 (Finset form)**: every principal subtensor `𝒜_r^J` (`|J| = r`) of a column
competent tensor `𝒜` is column competent. -/
theorem thm_3_1_principalSubtensorByFinset {A : CubicTensor m n ℝ} (hA : A.IsColumnCompetent)
    (J : Finset (Fin n)) (hJ : J.card = r) :
    (principalSubtensorByFinset A J hJ).IsColumnCompetent :=
  hA.principalSubtensor (J.orderEmbOfFin hJ).injective

/-- **Theorem 3.2**: let `𝒜 ∈ T_{m, n}` and let `P = diag(p)`, `Q = diag(q)` have nonzero
diagonal entries (`p_i, q_i ≠ 0`). Then `𝒜` is column competent if and only if `P 𝒜 Q` is column
competent. -/
theorem thm_3_2_diagonal_scaling {A : CubicTensor m n ℝ} {p q : Fin n → ℝ}
    (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0) :
    A.IsColumnCompetent ↔
      (CubicTensor.leftMatrixMul (Matrix.diagonal p)
        (CubicTensor.rightMatrixMul A (Matrix.diagonal q))).IsColumnCompetent :=
  (CubicTensor.isColumnCompetent_leftMatrixMul_rightMatrixMul_diagonal_iff hp hq).symm

/-- **Corollary 3.1**: if `𝒜 ∈ T_{m, n}` is column competent and `D = diag(d)` is any diagonal
matrix of order `n`, then `D 𝒜 D` is column competent. -/
theorem cor_3_1_diagonal_conj {A : CubicTensor m n ℝ} (hA : A.IsColumnCompetent)
    (d : Fin n → ℝ) :
    (CubicTensor.leftMatrixMul (Matrix.diagonal d)
      (CubicTensor.rightMatrixMul A (Matrix.diagonal d))).IsColumnCompetent :=
  hA.diagonal_conj d

/-- **Theorem 3.3**: let `𝒜 ∈ T_{m, n}` and let `P` be a permutation matrix of order `n`. Then `𝒜`
is column competent if and only if `Pᵀ 𝒜 P` is column competent. -/
theorem thm_3_3_perm_similarity (A : CubicTensor m n ℝ)
    (σ : Equiv.Perm (Fin n)) :
    A.IsColumnCompetent ↔
      (CubicTensor.leftMatrixMul (σ.permMatrix ℝ)ᵀ
        (CubicTensor.rightMatrixMul A (σ.permMatrix ℝ))).IsColumnCompetent :=
  (CubicTensor.isColumnCompetent_perm_iff A σ).symm

/-- **Theorem 3.4**: let `𝒜 ∈ T_{m, n}` have positive order (`0 < m`; generalizing the source
paper's even-order assumption). If `𝒜` is column competent and positive semidefinite, then `𝒜` is
column adequate. -/
theorem thm_3_4_isColumnAdequate_of_isPosSemidef (hm : 0 < m)
    {A : CubicTensor m n ℝ} (hcomp : A.IsColumnCompetent) (hpsd : A.IsPosSemidef) :
    A.IsColumnAdequate :=
  hcomp.isColumnAdequate_of_isPosSemidef hm hpsd

/-- **Proposition 3.3**: let `𝒜 ∈ T_{m, n}` be column competent. If `x ≥ 0` and
`x_i (𝒜 x^{m-1})_i = 0` for all `i`, then `x ∈ SOL(0, 𝒜)` and `𝒜 x^{m-1} = 0`. -/
theorem prop_3_3_tcpSolution_zero {A : CubicTensor m n ℝ} (hcomp : A.IsColumnCompetent)
    {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hmul : ∀ i, x i * A.vecContract x i = 0) :
    x ∈ A.tcpSolutionSet 0 ∧ A.vecContract x = 0 := by
  have hAx : A.vecContract x = 0 := hcomp x hmul
  refine ⟨⟨hx0, fun i ↦ ?_, fun i ↦ ?_⟩, hAx⟩
  · simp [hAx]
  · simp [hAx]

/-- **Theorem 3.5**: `𝒜 ∈ T_{m, n}` is column competent if and only if `ker ψ_𝒜 = ker 𝒜`. -/
theorem thm_3_5_kerHadamard_eq_ker (A : CubicTensor m n ℝ) :
    A.IsColumnCompetent ↔ A.kerHadamardContract = A.kerVecContract :=
  CubicTensor.isColumnCompetent_iff_kerHadamardContract_eq_kerVecContract A

/-- **Proposition 3.4**: every nondegenerate tensor `𝒜 ∈ T_{m, n}` is an `R₀`-tensor. -/
theorem prop_3_4_isR0Tensor_of_isNondegenerate {A : CubicTensor m n ℝ} (hA : A.IsNondegenerate) :
    A.IsR0Tensor :=
  hA.isR0Tensor

/-- **Theorem 3.6**: every nondegenerate tensor `𝒜 ∈ T_{m, n}` (`2 ≤ m`) is column competent. -/
theorem thm_3_6_isColumnCompetent_of_isNondegenerate (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsNondegenerate) : A.IsColumnCompetent :=
  hA.isColumnCompetent hm

/-- **Lemma 3.1**: let `𝒜 ∈ T_{m, n}` be a row-diagonal tensor of even order (`2 ≤ m`). Then `𝒜`
is column competent if and only if `M(𝒜)` is a column competent matrix. -/
theorem lem_3_1_rowDiagonal_even (hm : 2 ≤ m) (he : Even m) {A : CubicTensor m n ℝ}
    (hrow : A.IsRowDiagonal) :
    A.IsColumnCompetent ↔ A.majorizationMatrix.IsColumnCompetent :=
  hrow.isColumnCompetent_iff_majorizationMatrix hm he

/-- **Corollary 3.2**: let `𝒜 ∈ T_{m, n}` (`2 ≤ m`) be a row-diagonal tensor. If `M(𝒜)` is a
column competent matrix, then `𝒜` is a column competent tensor. -/
theorem cor_3_2_rowDiagonal_of_majorizationMatrix (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hrow : A.IsRowDiagonal) (hM : A.majorizationMatrix.IsColumnCompetent) :
    A.IsColumnCompetent :=
  hrow.isColumnCompetent_of_majorizationMatrix hm hM

end MainTensorTheorems

end Papers.arxiv_2204_03449
