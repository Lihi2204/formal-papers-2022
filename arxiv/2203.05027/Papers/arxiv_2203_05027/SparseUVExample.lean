module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Muhammad Adil, Ramtin Madani, Sasan Tavakkol,
and Ali Davoudi, "A First-Order Numerical Algorithm without Matrix Operations",
arXiv:2203.05027 (v1), https://arxiv.org/abs/2203.05027. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_05027.UVDecomposition

/-!
# Worked 3 × 5 Sparse UV Decomposition Example (Example 1)

Formalization of the worked $3 \times 5$ sparse matrix $\mathbf{A}$ with $o = 8$ nonzero entries,
its explicit sparse factors $(\mathbf{U}, \mathbf{V})$, and the resulting diagonal inversion
factors $\mathbf{F}_{\mathbf{U}}$ and $\mathbf{F}_{\mathbf{V}}$ from Example 1 (eqs. (9a)–(9c))
of Adil, Madani, Tavakkol, and Davoudi (`arXiv:2203.05027`).

## Main declarations

* `Papers.arxiv_2203_05027.example1A`, `Papers.arxiv_2203_05027.example1A_def`.
* `Papers.arxiv_2203_05027.example1U`, `Papers.arxiv_2203_05027.example1U_def`.
* `Papers.arxiv_2203_05027.example1V`, `Papers.arxiv_2203_05027.example1V_def`.
* `Papers.arxiv_2203_05027.card_support_example1A`,
  `Papers.arxiv_2203_05027.exists_equiv_sparseUV_eq_example1`,
  `Papers.arxiv_2203_05027.example1A_eq_mul_transpose`,
  `Papers.arxiv_2203_05027.existsUnique_nonzero_col_example1U`,
  `Papers.arxiv_2203_05027.existsUnique_nonzero_col_example1V`,
  `Papers.arxiv_2203_05027.isUVDecomposition_example1`,
  `Papers.arxiv_2203_05027.example1U_mul_transpose`,
  `Papers.arxiv_2203_05027.example1V_mul_transpose`,
  `Papers.arxiv_2203_05027.uvFactorF_example1U`,
  `Papers.arxiv_2203_05027.uvFactorF_example1V`.

## Source correspondence

Corresponds to Section IV, Example 1 (`main_admm.tex`, lines 509–533) of `arXiv:2203.05027`:
* Matrix $\mathbf{A}$ (`eq. (9a)`): `example1A`, `card_support_example1A`.
* Factors $\mathbf{U}, \mathbf{V}$ (`eqs. (9b)–(9c)`): `example1U`, `example1V`,
  `exists_equiv_sparseUV_eq_example1`, `example1A_eq_mul_transpose`,
  `existsUnique_nonzero_col_example1U`, `existsUnique_nonzero_col_example1V`,
  `isUVDecomposition_example1`.
* Gram products and matrix-free diagonal inversion factors: `example1U_mul_transpose`,
  `example1V_mul_transpose`, `uvFactorF_example1U`, `uvFactorF_example1V`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_05027

open Matrix

/-- The $3 \times 5$ sparse matrix $\mathbf{A}$ with $8$ nonzero entries from Example 1
(eq. (9a)). -/
def example1A : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of ![![1, 0, 4, 6, 8],
              ![0, 0, 5, 0, 0],
              ![2, 3, 0, 7, 0]]

/-- Definitional equation for `example1A`. -/
theorem example1A_def :
    example1A = Matrix.of ![![1, 0, 4, 6, 8],
                            ![0, 0, 5, 0, 0],
                            ![2, 3, 0, 7, 0]] :=
  rfl

/-- The $3 \times 8$ factor $\mathbf{U}$ from Example 1 (eq. (9b)). -/
def example1U : Matrix (Fin 3) (Fin 8) ℝ :=
  Matrix.of ![![1, 0, 0, 4, 0, 6, 0, 8],
              ![0, 0, 0, 0, 5, 0, 0, 0],
              ![0, 2, 3, 0, 0, 0, 7, 0]]

/-- Definitional equation for `example1U`. -/
theorem example1U_def :
    example1U = Matrix.of ![![1, 0, 0, 4, 0, 6, 0, 8],
                            ![0, 0, 0, 0, 5, 0, 0, 0],
                            ![0, 2, 3, 0, 0, 0, 7, 0]] :=
  rfl

/-- The $5 \times 8$ factor $\mathbf{V}$ from Example 1 (eq. (9c)). -/
def example1V : Matrix (Fin 5) (Fin 8) ℝ :=
  Matrix.of ![![1, 1, 0, 0, 0, 0, 0, 0],
              ![0, 0, 1, 0, 0, 0, 0, 0],
              ![0, 0, 0, 1, 1, 0, 0, 0],
              ![0, 0, 0, 0, 0, 1, 1, 0],
              ![0, 0, 0, 0, 0, 0, 0, 1]]

/-- Definitional equation for `example1V`. -/
theorem example1V_def :
    example1V = Matrix.of ![![1, 1, 0, 0, 0, 0, 0, 0],
                            ![0, 0, 1, 0, 0, 0, 0, 0],
                            ![0, 0, 0, 1, 1, 0, 0, 0],
                            ![0, 0, 0, 0, 0, 1, 1, 0],
                            ![0, 0, 0, 0, 0, 0, 0, 1]] :=
  rfl

private def example1SupportIdx : Fin 8 → Fin 3 × Fin 5 :=
  ![(0, 0), (2, 0), (2, 1), (0, 2), (1, 2), (0, 3), (2, 3), (0, 4)]

private lemma example1A_supportIdx_ne_zero (k : Fin 8) :
    example1A (example1SupportIdx k).1 (example1SupportIdx k).2 ≠ 0 := by
  fin_cases k <;> simp [example1A_def, example1SupportIdx]

private noncomputable def example1Equiv :
    Fin 8 ≃ {p : Fin 3 × Fin 5 // example1A p.1 p.2 ≠ 0} :=
  Equiv.ofBijective
    (fun k ↦ ⟨example1SupportIdx k, example1A_supportIdx_ne_zero k⟩)
    ⟨by
      intro k₁ k₂ h
      have hval : example1SupportIdx k₁ = example1SupportIdx k₂ := congrArg Subtype.val h
      revert k₁ k₂ hval
      decide,
     by
      rintro ⟨⟨i, j⟩, hp⟩
      have hex : ∃ k : Fin 8, example1SupportIdx k = (i, j) := by
        fin_cases i <;> fin_cases j <;> simp [example1A_def] at hp <;> decide
      rcases hex with ⟨k, hk⟩
      exact ⟨k, Subtype.ext hk⟩⟩

private lemma coe_example1Equiv (k : Fin 8) :
    (example1Equiv k).1 = example1SupportIdx k :=
  rfl

private lemma sparseUVFactorU_example1Equiv :
    sparseUVFactorU example1A example1Equiv = example1U := by
  ext i k
  rw [sparseUVFactorU_apply, coe_example1Equiv]
  fin_cases i <;> fin_cases k <;>
    simp [example1SupportIdx, example1A_def, example1U_def]

private lemma sparseUVFactorV_example1Equiv :
    sparseUVFactorV example1A example1Equiv = example1V := by
  ext j k
  rw [sparseUVFactorV_apply]
  fin_cases j <;> fin_cases k <;>
    simp [coe_example1Equiv, example1SupportIdx, example1V_def]

/-- The sparse matrix `example1A` has exactly `8` nonzero entries. -/
theorem card_support_example1A :
    Fintype.card {p : Fin 3 × Fin 5 // example1A p.1 p.2 ≠ 0} = 8 := by
  simpa using Fintype.card_congr example1Equiv.symm

/-- The concrete matrices `(example1U, example1V)` arise directly from the general sparse
construction `(sparseUVFactorU, sparseUVFactorV)` under the column-major enumeration of
`example1A`'s nonzero entries. -/
theorem exists_equiv_sparseUV_eq_example1 :
    ∃ e : Fin 8 ≃ {p : Fin 3 × Fin 5 // example1A p.1 p.2 ≠ 0},
      sparseUVFactorU example1A e = example1U ∧ sparseUVFactorV example1A e = example1V :=
  ⟨example1Equiv, sparseUVFactorU_example1Equiv, sparseUVFactorV_example1Equiv⟩

/-- Exact matrix factorization `example1A = example1U * example1Vᵀ`. -/
theorem example1A_eq_mul_transpose : example1A = example1U * example1Vᵀ := by
  rw [← sparseUVFactorU_example1Equiv, ← sparseUVFactorV_example1Equiv]
  exact eq_sparseUVFactorU_mul_transpose_sparseUVFactorV example1A example1Equiv

/-- Every column of `example1U` has a unique nonzero entry. -/
theorem existsUnique_nonzero_col_example1U :
    ∀ k : Fin 8, ∃! i : Fin 3, example1U i k ≠ 0 := by
  rw [← sparseUVFactorU_example1Equiv]
  exact existsUnique_nonzero_col_sparseUVFactorU example1A example1Equiv

/-- Every column of `example1V` has a unique nonzero entry. -/
theorem existsUnique_nonzero_col_example1V :
    ∀ k : Fin 8, ∃! j : Fin 5, example1V j k ≠ 0 := by
  rw [← sparseUVFactorV_example1Equiv]
  exact existsUnique_nonzero_col_sparseUVFactorV example1A example1Equiv

/-- `(example1U, example1V)` is a UV decomposition of `example1A`. -/
theorem isUVDecomposition_example1 : IsUVDecomposition example1A example1U example1V :=
  isUVDecomposition_of_existsUnique_col_nonzero
    example1A_eq_mul_transpose
    existsUnique_nonzero_col_example1U
    existsUnique_nonzero_col_example1V

/-- Explicit diagonal Gram product `example1U * example1Uᵀ = diagonal ![117, 25, 62]`. -/
theorem example1U_mul_transpose :
    example1U * example1Uᵀ = Matrix.diagonal ![117, 25, 62] := by
  rw [← sparseUVFactorU_example1Equiv, sparseUVFactorU_mul_transpose_eq_diagonal]
  rw [diagonal_eq_diagonal_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_five, example1A_def] <;> norm_num

/-- Explicit diagonal Gram product `example1V * example1Vᵀ = diagonal ![2, 1, 2, 2, 1]`. -/
theorem example1V_mul_transpose :
    example1V * example1Vᵀ = Matrix.diagonal ![2, 1, 2, 2, 1] := by
  rw [mul_transpose_eq_diagonal_of_isDiag isUVDecomposition_example1.isDiag_mul_transpose_right]
  rw [diagonal_eq_diagonal_iff]
  intro j
  fin_cases j <;> simp [Fin.sum_univ_eight, example1V_def] <;> norm_num

/-- Explicit diagonal matrix-free factor `uvFactorF example1U = diagonal ![1/118, 1/26, 1/63]`. -/
theorem uvFactorF_example1U :
    uvFactorF example1U = Matrix.diagonal ![(118 : ℝ)⁻¹, (26 : ℝ)⁻¹, (63 : ℝ)⁻¹] := by
  rw [uvFactorF_def, example1U_mul_transpose]
  refine inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Explicit diagonal matrix-free factor
`uvFactorF example1V = diagonal ![1/3, 1/2, 1/3, 1/3, 1/2]`. -/
theorem uvFactorF_example1V :
    uvFactorF example1V =
      Matrix.diagonal ![(3 : ℝ)⁻¹, (2 : ℝ)⁻¹, (3 : ℝ)⁻¹, (3 : ℝ)⁻¹, (2 : ℝ)⁻¹] := by
  rw [uvFactorF_def, example1V_mul_transpose]
  refine inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num

end Papers.arxiv_2203_05027
