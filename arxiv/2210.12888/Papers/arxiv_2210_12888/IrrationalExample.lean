module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Edward Yu, "Turán problems for
   mixed graphs", arXiv:2210.12888, https://arxiv.org/abs/2210.12888, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2210_12888.Variational

import Mathlib.Tactic.Positivity

/-!
# A Mixed Graph with Irrational Turán Density Coefficient

Formalizes Section 5.1, Proposition 5.1, Figures 16–21, and the candidate-matrix optimization table
(lines 913–922) of Mani and Yu, *Turán Problems for Mixed Graphs* (`arXiv:2210.12888`), under
standard Lean axioms:

1. **Permutation invariance and size-at-most-3 classification of mixed adjacency matrices**:
   `MixedAdjMatrix.reindex` preserves freeness, weighted density, `matrixTheta`, zero diagonal,
   existence of a directed arc, and underlying completeness. Every zero-diagonal,
   complete-underlying mixed adjacency matrix of size `r ≤ 3` with at least one directed arc
   reindexes to `dirEdgeTwo` (`G₁`, `r = 2`) or one of the six `3 × 3` matrices
   `exIrrationalG2`–`exIrrationalG7` (Figure 17).
2. **Exact simplex minima for `G₁`, `G₂`, and `G₄`**:
   proves `dirEdgeTwo.matrixTheta = 2` at `(1 / 2, 1 / 2)`, `exIrrationalG2.matrixTheta = 2` at
   `(1 / 2, 1 / 2, 0)`, and `exIrrationalG4.matrixTheta = ENNReal.ofReal (1 + 1 / Real.sqrt 2)` at
   `(1 - 1 / Real.sqrt 2, Real.sqrt 2 - 1, 1 - 1 / Real.sqrt 2)` via an exact sum-of-squares
   decomposition.
3. **The `9`-vertex mixed graph `exIrrationalF` (Figure 16)**:
   proves `exIrrationalF.dirEdgeCount = 3`, `IsCollapsible exIrrationalF`,
   `exIrrationalF.chromaticNumber = 3`, and `(headTailCollapse exIrrationalF).chromaticNumber = 4`.
4. **Blowup embeddings (Figures 18–20) and freeness (Figure 21)**:
   embeds `exIrrationalF` into `3`-blowups of `exIrrationalG3` (hence `exIrrationalG6`),
   `exIrrationalG5`, and `exIrrationalG7`, and proves by direct case analysis that there is no
   weak homomorphism from `exIrrationalF` to `exIrrationalG4.toMixedGraph`, establishing
   freeness of `exIrrationalG4`, `exIrrationalG2`, and `dirEdgeTwo`.
5. **Irrationality of `θ(F)` (Proposition 5.1)**:
   applies `turanDensityCoeff_variational` to evaluate
   `turanDensityCoeff exIrrationalF = ENNReal.ofReal (1 + 1 / Real.sqrt 2)` and deduce
   `Irrational (turanDensityCoeffReal exIrrationalF)`.

## Main declarations

All declarations reside in `Papers.arxiv_2210_12888` (with matrix API nested in
`Papers.arxiv_2210_12888.MixedAdjMatrix`):

- `MixedAdjMatrix.reindex`, `MixedAdjMatrix.isFree_reindex_iff`,
  `MixedAdjMatrix.density_reindex`, `MixedAdjMatrix.matrixTheta_reindex`
- `MixedAdjMatrix.exIrrationalG2` .. `MixedAdjMatrix.exIrrationalG7`,
  `MixedAdjMatrix.exists_reindex_eq_dirEdgeTwo`,
  `MixedAdjMatrix.exists_reindex_fin_three`
- `MixedAdjMatrix.matrixTheta_dirEdgeTwo`,
  `MixedAdjMatrix.matrixTheta_exIrrationalG2`,
  `MixedAdjMatrix.matrixTheta_exIrrationalG4`
- `exIrrationalF`, `dirEdgeCount_exIrrationalF`,
  `isCollapsible_exIrrationalF`, `chromaticNumber_exIrrationalF`,
  `chromaticNumber_headTailCollapse_exIrrationalF`
- `exIrrationalF_isContained_exIrrationalG3`,
  `exIrrationalF_isContained_exIrrationalG5`,
  `exIrrationalF_isContained_exIrrationalG7`,
  `not_exists_isWeakHom_exIrrationalG4`,
  `isFree_exIrrationalG4`, `isFree_exIrrationalG2`,
  `isFree_dirEdgeTwo_exIrrationalF`
- `turanDensityCoeff_exIrrationalF`,
  `turanDensityCoeffReal_exIrrationalF`,
  `irrational_turanDensityCoeffReal_exIrrationalF`,
  `exists_mixedGraph_irrational_turanDensityCoeff`

## Source correspondence

- `arxiv_submission.tex`:
  - `\label{subsec.irrational-theta}`, `\label{fig.irrational-theta}` (Figure 16):
    `exIrrationalF`, `dirEdgeCount_exIrrationalF`, `isCollapsible_exIrrationalF`,
    `chromaticNumber_exIrrationalF`, `chromaticNumber_headTailCollapse_exIrrationalF`.
  - `\label{fig.exg1234}` (Figure 17): `MixedAdjMatrix.exIrrationalG2`–`exIrrationalG7`,
    `MixedAdjMatrix.exists_reindex_eq_dirEdgeTwo`, `MixedAdjMatrix.exists_reindex_fin_three`.
  - `\label{fig.fsubg3t}`–`\label{fig.fsubg4t}` (Figures 18–21):
    `exIrrationalF_isContained_exIrrationalG3`, `not_isFree_exIrrationalG3`,
    `not_isFree_exIrrationalG6`, `exIrrationalF_isContained_exIrrationalG5`,
    `not_isFree_exIrrationalG5`, `exIrrationalF_isContained_exIrrationalG7`,
    `not_isFree_exIrrationalG7`, `not_exists_isWeakHom_exIrrationalG4`, `isFree_exIrrationalG4`,
    `isFree_exIrrationalG2`, `isFree_dirEdgeTwo_exIrrationalF`.
  - Optimization table (lines 913–922): `MixedAdjMatrix.simplexRatio_dirEdgeTwo_opt`,
    `MixedAdjMatrix.matrixTheta_dirEdgeTwo`, `MixedAdjMatrix.simplexRatio_exIrrationalG2_opt`,
    `MixedAdjMatrix.matrixTheta_exIrrationalG2`, `MixedAdjMatrix.simplexRatio_exIrrationalG4_opt`,
    `MixedAdjMatrix.matrixTheta_exIrrationalG4`.
  - `\label{thm.irrational-theta}` (Proposition 5.1): `turanDensityCoeff_exIrrationalF`,
    `turanDensityCoeffReal_exIrrationalF`, `irrational_turanDensityCoeffReal_exIrrationalF`,
    `exists_mixedGraph_irrational_turanDensityCoeff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Finset Function Matrix Set
open scoped Combinatorics.MixedGraph ENNReal NNReal SimpleGraph

namespace MixedAdjMatrix

section PermutationInvariance
variable {r : ℕ}

/-- Permuting the row and column indices of a mixed adjacency matrix `A` along `e : Fin r ≃ Fin r`.
-/
def reindex (A : MixedAdjMatrix r) (e : Fin r ≃ Fin r) : MixedAdjMatrix r :=
  A.restrict e.toEmbedding

lemma reindex_def (A : MixedAdjMatrix r) (e : Fin r ≃ Fin r) :
    A.reindex e = A.restrict e.toEmbedding := rfl

@[simp, grind =] theorem reindex_U (A : MixedAdjMatrix r) (e : Fin r ≃ Fin r) (i j : Fin r) :
    (A.reindex e).U i j = A.U (e i) (e j) := rfl

@[simp, grind =] theorem reindex_D (A : MixedAdjMatrix r) (e : Fin r ≃ Fin r) (i j : Fin r) :
    (A.reindex e).D i j = A.D (e i) (e j) := rfl

@[simp] theorem reindex_refl (A : MixedAdjMatrix r) : A.reindex (Equiv.refl (Fin r)) = A := by
  ext i j <;> rfl

/-- Composition law for reindexing mixed adjacency matrices. -/
theorem reindex_trans (A : MixedAdjMatrix r) (e₁ e₂ : Fin r ≃ Fin r) :
    (A.reindex e₁).reindex e₂ = A.reindex (e₂.trans e₁) := by
  ext i j <;> rfl

@[simp] theorem reindex_symm_reindex (A : MixedAdjMatrix r) (e : Fin r ≃ Fin r) :
    (A.reindex e).reindex e.symm = A := by ext i j <;> simp

@[simp] theorem reindex_reindex_symm (A : MixedAdjMatrix r) (e : Fin r ≃ Fin r) :
    (A.reindex e.symm).reindex e = A := by ext i j <;> simp

/-- Reindexing a mixed adjacency matrix by `e` preserves `F`-freeness. -/
@[simp] theorem isFree_reindex_iff {W : Type*} (A : MixedAdjMatrix r) (e : Fin r ≃ Fin r)
    (F : MixedGraph W) : (A.reindex e).IsFree F ↔ A.IsFree F := by
  constructor
  · intro h t ht hsub
    refine h t ht (hsub.trans ?_)
    have hback := (A.reindex e).matrixGraph_restrict_isContained e.symm.toEmbedding
      (fun _ ↦ t) (fun _ ↦ t) (fun _ ↦ le_rfl)
    simpa only [← reindex_def, reindex_symm_reindex] using hback
  · intro h t ht hsub
    exact h t ht (hsub.trans (A.matrixGraph_restrict_isContained e.toEmbedding
      (fun _ ↦ t) (fun _ ↦ t) (fun _ ↦ le_rfl)))

private lemma dotProduct_mulVec_reindex (M : Matrix (Fin r) (Fin r) ℕ) (e : Fin r ≃ Fin r)
    (y : Fin r → ℝ) :
    dotProduct (y ∘ e) ((Matrix.of fun i j ↦ M (e i) (e j)).map Nat.cast *ᵥ (y ∘ e)) =
      dotProduct y (M.map Nat.cast *ᵥ y) := by
  simp only [dotProduct, mulVec, map_apply, Matrix.of_apply, Function.comp_apply]
  calc ∑ i : Fin r, y (e i) * ∑ j : Fin r, (M (e i) (e j) : ℝ) * y (e j)
        = ∑ i : Fin r, y (e i) * ∑ j : Fin r, (M (e i) j : ℝ) * y j :=
          Finset.sum_congr rfl fun i _ ↦
            congrArg (y (e i) * ·) (Equiv.sum_comp e fun j ↦ (M (e i) j : ℝ) * y j)
    _ = ∑ i : Fin r, y i * ∑ j : Fin r, (M i j : ℝ) * y j :=
          Equiv.sum_comp e fun i ↦ y i * ∑ j : Fin r, (M i j : ℝ) * y j

/-- Reindexing commutes with the undirected quadratic form. -/
theorem undirQuadForm_reindex (A : MixedAdjMatrix r) (e : Fin r ≃ Fin r) (y : Fin r → ℝ) :
    (A.reindex e).undirQuadForm (y ∘ e) = A.undirQuadForm y :=
  dotProduct_mulVec_reindex A.U e y

/-- Reindexing commutes with the directed quadratic form. -/
theorem dirQuadForm_reindex (A : MixedAdjMatrix r) (e : Fin r ≃ Fin r) (y : Fin r → ℝ) :
    (A.reindex e).dirQuadForm (y ∘ e) = A.dirQuadForm y :=
  dotProduct_mulVec_reindex A.D e y

/-- Reindexing commutes with the fractional simplex objective. -/
theorem simplexRatio_reindex (A : MixedAdjMatrix r) (e : Fin r ≃ Fin r) (y : Fin r → ℝ) :
    (A.reindex e).simplexRatio (y ∘ e) = A.simplexRatio y := by
  rw [simplexRatio_def, simplexRatio_def, A.dirQuadForm_reindex e y, A.undirQuadForm_reindex e y]

/-- Reindexing preserves the `ρ`-density of a mixed adjacency matrix. -/
@[simp] theorem density_reindex (A : MixedAdjMatrix r) (e : Fin r ≃ Fin r) (ρ : ℝ) :
    (A.reindex e).density ρ = A.density ρ := by
  refine le_antisymm (A.density_restrict_le e.toEmbedding ρ) ?_
  simpa only [← reindex_def, reindex_symm_reindex] using
    (A.reindex e).density_restrict_le e.symm.toEmbedding ρ

/-- Reindexing preserves the matrix Turán threshold `matrixTheta`. -/
@[simp] theorem matrixTheta_reindex (A : MixedAdjMatrix r) (e : Fin r ≃ Fin r) :
    (A.reindex e).matrixTheta = A.matrixTheta := by
  have hle : ∀ (B : MixedAdjMatrix r) (σ : Fin r ≃ Fin r),
      (B.reindex σ).matrixTheta ≤ B.matrixTheta := fun B σ ↦ by
    rw [matrixTheta_def, matrixTheta_def, le_sInf_iff]
    rintro _ ⟨t, rfl⟩
    have h0 : ∀ i, 0 ≤ (t.weights ∘ σ) i := fun i ↦ t.weights_nonneg (σ i)
    have hsum : ∑ i, (t.weights ∘ σ) i = 1 := by
      simpa only [Function.comp_apply] using (Equiv.sum_comp σ t.weights).trans t.total_of_fintype
    obtain ⟨t', ht'⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨h0, hsum⟩
    refine sInf_le ⟨t', ?_⟩
    dsimp only at ht' ⊢
    rw [ht', B.simplexRatio_reindex σ t.weights]
  refine le_antisymm (hle A e) ?_
  simpa only [reindex_symm_reindex] using hle (A.reindex e) e.symm

/-- Reindexing preserves vanishing of the diagonal of `U`. -/
theorem diag_zero_reindex_iff (A : MixedAdjMatrix r) (e : Fin r ≃ Fin r) :
    (∀ i, (A.reindex e).U i i = 0) ↔ ∀ i, A.U i i = 0 :=
  ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩

/-- Reindexing preserves existence of a directed arc. -/
theorem exists_dir_reindex_iff (A : MixedAdjMatrix r) (e : Fin r ≃ Fin r) :
    (∃ i j, (A.reindex e).D i j = 2) ↔ ∃ i j, A.D i j = 2 :=
  ⟨fun ⟨i, j, h⟩ ↦ ⟨e i, e j, h⟩, fun ⟨i, j, h⟩ ↦ ⟨e.symm i, e.symm j, by simpa using h⟩⟩

/-- Reindexing preserves underlying completeness of a mixed adjacency matrix. -/
theorem complete_underlying_reindex_iff (A : MixedAdjMatrix r) (e : Fin r ≃ Fin r) :
    (∀ i j, i ≠ j → 0 < (A.reindex e).U i j + (A.reindex e).U j i +
        (A.reindex e).D i j + (A.reindex e).D j i) ↔
      ∀ i j, i ≠ j → 0 < A.U i j + A.U j i + A.D i j + A.D j i :=
  ⟨fun h i j hij ↦ by simpa using h (e.symm i) (e.symm j) (e.symm.injective.ne hij),
    fun h i j hij ↦ h (e i) (e j) (e.injective.ne hij)⟩

end PermutationInvariance

section Figure17Matrices

/-- The `3 × 3` mixed adjacency matrix `G₂`: single directed arc `0 → 1` and undirected edges
`{0, 2}` and `{1, 2}`. -/
def exIrrationalG2 : MixedAdjMatrix 3 where
  U := Matrix.of fun i j ↦ if i ≠ j ∧ (i = 2 ∨ j = 2) then 1 else 0
  D := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 0
  U_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  U_mem i j := by simp only [Matrix.of_apply]; split_ifs <;> simp
  D_mem i j := by simp only [Matrix.of_apply]; split_ifs <;> simp
  D_asymm i j h := by fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] at h ⊢
  disjoint_U_D i j := by fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
@[simp, grind =] theorem exIrrationalG2_U (i j : Fin 3) :
    exIrrationalG2.U i j = if i ≠ j ∧ (i = 2 ∨ j = 2) then 1 else 0 := rfl
@[simp, grind =] theorem exIrrationalG2_D (i j : Fin 3) :
    exIrrationalG2.D i j = if i = 0 ∧ j = 1 then 2 else 0 := rfl

/-- The `3 × 3` out-star mixed adjacency matrix `G₃`: directed arcs `0 → 1` and `0 → 2`, and
undirected edge `{1, 2}`. -/
def exIrrationalG3 : MixedAdjMatrix 3 where
  U := Matrix.of fun i j ↦ if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
  D := Matrix.of fun i j ↦ if i = 0 ∧ (j = 1 ∨ j = 2) then 2 else 0
  U_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  U_mem i j := by simp only [Matrix.of_apply]; split_ifs <;> simp
  D_mem i j := by simp only [Matrix.of_apply]; split_ifs <;> simp
  D_asymm i j h := by fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] at h ⊢
  disjoint_U_D i j := by fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
@[simp, grind =] theorem exIrrationalG3_U (i j : Fin 3) :
    exIrrationalG3.U i j = if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0 := rfl
@[simp, grind =] theorem exIrrationalG3_D (i j : Fin 3) :
    exIrrationalG3.D i j = if i = 0 ∧ (j = 1 ∨ j = 2) then 2 else 0 := rfl

/-- The `3 × 3` path-plus-chord mixed adjacency matrix `G₄`: directed path `0 → 1 → 2` and
undirected chord `{0, 2}`. -/
def exIrrationalG4 : MixedAdjMatrix 3 where
  U := Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
  D := Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 2 else 0
  U_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  U_mem i j := by simp only [Matrix.of_apply]; split_ifs <;> simp
  D_mem i j := by simp only [Matrix.of_apply]; split_ifs <;> simp
  D_asymm i j h := by fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] at h ⊢
  disjoint_U_D i j := by fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
@[simp, grind =] theorem exIrrationalG4_U (i j : Fin 3) :
    exIrrationalG4.U i j = if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0 := rfl
@[simp, grind =] theorem exIrrationalG4_D (i j : Fin 3) :
    exIrrationalG4.D i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 2 else 0 := rfl

/-- The `3 × 3` in-star mixed adjacency matrix `G₅`: directed arcs `0 → 2` and `1 → 2`, and
undirected edge `{0, 1}`. -/
def exIrrationalG5 : MixedAdjMatrix 3 where
  U := Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  D := Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ j = 2 then 2 else 0
  U_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  U_mem i j := by simp only [Matrix.of_apply]; split_ifs <;> simp
  D_mem i j := by simp only [Matrix.of_apply]; split_ifs <;> simp
  D_asymm i j h := by fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] at h ⊢
  disjoint_U_D i j := by fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
@[simp, grind =] theorem exIrrationalG5_U (i j : Fin 3) :
    exIrrationalG5.U i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 := rfl
@[simp, grind =] theorem exIrrationalG5_D (i j : Fin 3) :
    exIrrationalG5.D i j = if (i = 0 ∨ i = 1) ∧ j = 2 then 2 else 0 := rfl

/-- The `3 × 3` transitive tournament mixed adjacency matrix `G₆`: no undirected edges and
directed arcs `0 → 1`, `0 → 2`, `1 → 2`. -/
def exIrrationalG6 : MixedAdjMatrix 3 where
  U := 0
  D := Matrix.of fun i j ↦ if i < j then 2 else 0
  U_symm _ _ := rfl; U_mem _ _ := Or.inl rfl
  D_mem i j := by simp only [Matrix.of_apply]; split_ifs <;> simp
  D_asymm i j h := by fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] at h ⊢
  disjoint_U_D _ _ := Or.inl rfl
@[simp, grind =] theorem exIrrationalG6_U (i j : Fin 3) : exIrrationalG6.U i j = 0 := rfl
@[simp, grind =] theorem exIrrationalG6_D (i j : Fin 3) :
    exIrrationalG6.D i j = if i < j then 2 else 0 := rfl

/-- The `3 × 3` directed `3`-cycle mixed adjacency matrix `G₇`: no undirected edges and directed
arcs `0 → 1`, `1 → 2`, `2 → 0`. -/
def exIrrationalG7 : MixedAdjMatrix 3 where
  U := 0
  D := Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2 else 0
  U_symm _ _ := rfl; U_mem _ _ := Or.inl rfl
  D_mem i j := by simp only [Matrix.of_apply]; split_ifs <;> simp
  D_asymm i j h := by fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] at h ⊢
  disjoint_U_D _ _ := Or.inl rfl
@[simp, grind =] theorem exIrrationalG7_U (i j : Fin 3) : exIrrationalG7.U i j = 0 := rfl
@[simp, grind =] theorem exIrrationalG7_D (i j : Fin 3) :
    exIrrationalG7.D i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2 else 0 := rfl

/-- No size-`1` mixed adjacency matrix contains a directed arc. -/
theorem not_exists_dir_fin_one (B : MixedAdjMatrix 1) : ¬ ∃ i j, B.D i j = 2 := by
  rintro ⟨i, j, h⟩
  obtain rfl : i = j := Subsingleton.elim i j
  rw [B.D_diag] at h; omega

/-- Every zero-diagonal `2 × 2` mixed adjacency matrix with a directed arc reindexes to
`dirEdgeTwo`. -/
theorem exists_reindex_eq_dirEdgeTwo (B : MixedAdjMatrix 2) (hdiag : ∀ i, B.U i i = 0)
    (hdir : ∃ i j, B.D i j = 2) : ∃ e : Fin 2 ≃ Fin 2, B.reindex e = dirEdgeTwo := by
  obtain ⟨a, b, hab⟩ := hdir
  have hne : a ≠ b := fun h ↦ by subst h; rw [B.D_diag] at hab; omega
  let e : Fin 2 ≃ Fin 2 := if a = 0 then Equiv.refl _ else Equiv.swap 0 1
  have he0 : e 0 = a := by fin_cases a <;> simp [e]
  have he1 : e 1 = b := by fin_cases a <;> fin_cases b <;> simp_all [e]
  have hD01 : B.D (e 0) (e 1) = 2 := by rw [he0, he1, hab]
  have hD10 : B.D (e 1) (e 0) = 0 := B.D_asymm _ _ (by omega)
  have hU01 : B.U (e 0) (e 1) = 0 := B.U_eq_zero_of_D_eq_two hD01
  have hU10 : B.U (e 1) (e 0) = 0 := B.U_symm (e 0) (e 1) ▸ hU01
  have hEU : ∀ i j : Fin 2, dirEdgeTwo.U i j = 0 := fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hED : ∀ i j : Fin 2, dirEdgeTwo.D i j = if i = 0 ∧ j = 1 then 2 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨e, ?_⟩
  ext i j
  · fin_cases i <;> fin_cases j <;>
      first | exact (hdiag _).trans (hEU _ _).symm | exact hU01.trans (hEU _ _).symm |
        exact hU10.trans (hEU _ _).symm
  · fin_cases i <;> fin_cases j
    · rw [reindex_D, hED, B.D_diag]; rfl
    · rw [reindex_D, hED]; exact hD01
    · rw [reindex_D, hED]; exact hD10
    · rw [reindex_D, hED, B.D_diag]; rfl

private lemma exists_perm_fin_three_pair {a b : Fin 3} (hab : a ≠ b) :
    ∃ e : Fin 3 ≃ Fin 3, e 0 = a ∧ e 1 = b := by
  let c : Fin 3 := ⟨3 - a.val - b.val, by omega⟩
  have hca : c ≠ a := fun h ↦ by have hv := congrArg Fin.val h; dsimp [c] at hv; omega
  have hcb : c ≠ b := fun h ↦ by have hv := congrArg Fin.val h; dsimp [c] at hv; omega
  let f : Fin 3 → Fin 3 := ![a, b, c]
  have hf : Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact (hab hij).elim | exact (hab hij.symm).elim |
      exact (hca hij).elim | exact (hca hij.symm).elim |
      exact (hcb hij).elim | exact (hcb hij.symm).elim
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), rfl, rfl⟩

private def cycleFinThree : Fin 3 ≃ Fin 3 where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma ext_fin_three_of_zero_diag {A B : MixedAdjMatrix 3}
    (hAd : ∀ i, A.U i i = 0) (hBd : ∀ i, B.U i i = 0)
    (hU01 : A.U 0 1 = B.U 0 1) (hU02 : A.U 0 2 = B.U 0 2) (hU12 : A.U 1 2 = B.U 1 2)
    (hD01 : A.D 0 1 = B.D 0 1) (hD10 : A.D 1 0 = B.D 1 0)
    (hD02 : A.D 0 2 = B.D 0 2) (hD20 : A.D 2 0 = B.D 2 0)
    (hD12 : A.D 1 2 = B.D 1 2) (hD21 : A.D 2 1 = B.D 2 1) : A = B := by
  ext i j
  · fin_cases i <;> fin_cases j <;>
      first | rw [hAd, hBd] | assumption | rwa [A.U_symm, B.U_symm]
  · fin_cases i <;> fin_cases j <;> first | rw [A.D_diag, B.D_diag] | assumption

private lemma complete_entry_cases {B : MixedAdjMatrix 3}
    (hcomp : ∀ i j, i ≠ j → 0 < B.U i j + B.U j i + B.D i j + B.D j i)
    {i j : Fin 3} (hij : i ≠ j) :
    (B.U i j = 1 ∧ B.D i j = 0 ∧ B.D j i = 0) ∨
      (B.U i j = 0 ∧ B.D i j = 2 ∧ B.D j i = 0) ∨
      (B.U i j = 0 ∧ B.D i j = 0 ∧ B.D j i = 2) := by
  have hpos := hcomp i j hij; have hUs := B.U_symm i j
  rcases B.entry_cases i j with h | h | h | ⟨hU, hD₁, hD₂⟩
  exacts [.inl h, .inr (.inl h), .inr (.inr h), by omega]

/-- Every zero-diagonal, complete-underlying `3 × 3` mixed adjacency matrix with at least one
directed arc reindexes to one of `exIrrationalG2`–`exIrrationalG7`. -/
theorem exists_reindex_fin_three (B : MixedAdjMatrix 3) (hdiag : ∀ i, B.U i i = 0)
    (hdir : ∃ i j, B.D i j = 2)
    (hcomp : ∀ i j, i ≠ j → 0 < B.U i j + B.U j i + B.D i j + B.D j i) :
    ∃ e : Fin 3 ≃ Fin 3,
      B.reindex e = exIrrationalG2 ∨ B.reindex e = exIrrationalG3 ∨
        B.reindex e = exIrrationalG4 ∨ B.reindex e = exIrrationalG5 ∨
        B.reindex e = exIrrationalG6 ∨ B.reindex e = exIrrationalG7 := by
  obtain ⟨a, b, hab⟩ := hdir
  have hne : a ≠ b := fun h ↦ by subst h; rw [B.D_diag] at hab; omega
  obtain ⟨e, he0, he1⟩ := exists_perm_fin_three_pair hne
  set B' : MixedAdjMatrix 3 := B.reindex e
  have hdiag' : ∀ i, B'.U i i = 0 := (B.diag_zero_reindex_iff e).mpr hdiag
  have hcomp' : ∀ i j, i ≠ j → 0 < B'.U i j + B'.U j i + B'.D i j + B'.D j i :=
    (B.complete_underlying_reindex_iff e).mpr hcomp
  have hD01 : B'.D 0 1 = 2 := by simp [B', he0, he1, hab]
  have hU01 : B'.U 0 1 = 0 := B'.U_eq_zero_of_D_eq_two hD01
  have hD10 : B'.D 1 0 = 0 := B'.D_asymm 0 1 (by omega)
  have hsw_diag : ∀ σ : Fin 3 ≃ Fin 3, ∀ i, (B'.reindex σ).U i i = 0 := fun σ ↦
    (B'.diag_zero_reindex_iff σ).mpr hdiag'
  have hG2d : ∀ i, exIrrationalG2.U i i = 0 := fun i ↦ by fin_cases i <;> rfl
  have hG3d : ∀ i, exIrrationalG3.U i i = 0 := fun i ↦ by fin_cases i <;> rfl
  have hG4d : ∀ i, exIrrationalG4.U i i = 0 := fun i ↦ by fin_cases i <;> rfl
  have hG5d : ∀ i, exIrrationalG5.U i i = 0 := fun i ↦ by fin_cases i <;> rfl
  have hG6d : ∀ i, exIrrationalG6.U i i = 0 := fun _ ↦ rfl
  have hG7d : ∀ i, exIrrationalG7.U i i = 0 := fun _ ↦ rfl
  rcases complete_entry_cases hcomp' (by decide : (0 : Fin 3) ≠ 2) with
      ⟨hU02, hD02, hD20⟩ | ⟨hU02, hD02, hD20⟩ | ⟨hU02, hD02, hD20⟩ <;>
    rcases complete_entry_cases hcomp' (by decide : (1 : Fin 3) ≠ 2) with
      ⟨hU12, hD12, hD21⟩ | ⟨hU12, hD12, hD21⟩ | ⟨hU12, hD12, hD21⟩
  · exact ⟨e, .inl (ext_fin_three_of_zero_diag hdiag' hG2d
      hU01 hU02 hU12 hD01 hD10 hD02 hD20 hD12 hD21)⟩
  · exact ⟨e, .inr (.inr (.inl (ext_fin_three_of_zero_diag hdiag' hG4d
      hU01 hU02 hU12 hD01 hD10 hD02 hD20 hD12 hD21)))⟩
  · refine ⟨(Equiv.swap (1 : Fin 3) 2).trans e, .inr (.inr (.inr (.inl ?_)))⟩
    rw [← reindex_trans]
    exact ext_fin_three_of_zero_diag (hsw_diag _) hG5d
      hU02 hU01 (B'.U_symm 2 1 ▸ hU12) hD02 hD20 hD01 hD10 hD21 hD12
  · exact ⟨e, .inr (.inl (ext_fin_three_of_zero_diag hdiag' hG3d
      hU01 hU02 hU12 hD01 hD10 hD02 hD20 hD12 hD21))⟩
  · exact ⟨e, .inr (.inr (.inr (.inr (.inl (ext_fin_three_of_zero_diag hdiag' hG6d
      hU01 hU02 hU12 hD01 hD10 hD02 hD20 hD12 hD21)))))⟩
  · refine ⟨(Equiv.swap (1 : Fin 3) 2).trans e, .inr (.inr (.inr (.inr (.inl ?_))))⟩
    rw [← reindex_trans]
    exact ext_fin_three_of_zero_diag (hsw_diag _) hG6d
      hU02 hU01 (B'.U_symm 2 1 ▸ hU12) hD02 hD20 hD01 hD10 hD21 hD12
  · refine ⟨cycleFinThree.trans e, .inr (.inr (.inl ?_))⟩
    rw [← reindex_trans]
    exact ext_fin_three_of_zero_diag (hsw_diag _) hG4d
      (B'.U_symm 2 0 ▸ hU02) (B'.U_symm 2 1 ▸ hU12) hU01 hD20 hD02 hD21 hD12 hD01 hD10
  · exact ⟨e, .inr (.inr (.inr (.inr (.inr (ext_fin_three_of_zero_diag hdiag' hG7d
      hU01 hU02 hU12 hD01 hD10 hD02 hD20 hD12 hD21)))))⟩
  · refine ⟨cycleFinThree.trans e, .inr (.inr (.inr (.inr (.inl ?_))))⟩
    rw [← reindex_trans]
    exact ext_fin_three_of_zero_diag (hsw_diag _) hG6d
      (B'.U_symm 2 0 ▸ hU02) (B'.U_symm 2 1 ▸ hU12) hU01 hD20 hD02 hD21 hD12 hD01 hD10

end Figure17Matrices

section TableMinima

/-- The fractional simplex objective of `dirEdgeTwo` equals `2` at `(1 / 2, 1 / 2)`. -/
theorem simplexRatio_dirEdgeTwo_opt : dirEdgeTwo.simplexRatio ![1 / 2, 1 / 2] = 2 := by
  have hEU : ∀ i j : Fin 2, dirEdgeTwo.U i j = 0 := fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hED : ∀ i j : Fin 2, dirEdgeTwo.D i j = if i = 0 ∧ j = 1 then 2 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  have hU : dirEdgeTwo.undirQuadForm ![1 / 2, 1 / 2] = 0 := by
    simp [undirQuadForm_def, dotProduct, mulVec, hEU]
  have hD : dirEdgeTwo.dirQuadForm ![1 / 2, 1 / 2] = 1 / 2 := by
    simp only [dirQuadForm_def, dotProduct, mulVec, map_apply, Fin.sum_univ_two, hED]; norm_num
  rw [simplexRatio_def, hU, hD]; norm_num

/-- The matrix Turán threshold of `dirEdgeTwo` equals `2`. -/
theorem matrixTheta_dirEdgeTwo : dirEdgeTwo.matrixTheta = 2 :=
  turanDensityCoeff_variational_witness_singleArcClique_three.2.2.2.2

/-- The fractional simplex objective of `exIrrationalG2` equals `2` at `(1 / 2, 1 / 2, 0)`. -/
theorem simplexRatio_exIrrationalG2_opt : exIrrationalG2.simplexRatio ![1 / 2, 1 / 2, 0] = 2 := by
  have hU : exIrrationalG2.undirQuadForm ![1 / 2, 1 / 2, 0] = 0 := by
    simp [undirQuadForm_def, dotProduct, mulVec, Fin.sum_univ_three]
  have hD : exIrrationalG2.dirQuadForm ![1 / 2, 1 / 2, 0] = 1 / 2 := by
    simp only [dirQuadForm_def, dotProduct, mulVec, map_apply, Fin.sum_univ_three,
      exIrrationalG2_D]
    norm_num
  rw [simplexRatio_def, hU, hD]; norm_num

/-- The matrix Turán threshold of `exIrrationalG2` equals `2`. -/
theorem matrixTheta_exIrrationalG2 : exIrrationalG2.matrixTheta = 2 := by
  refine le_antisymm
    (exIrrationalG2.matrixTheta_le_two_of_diag_zero_of_exists_dir
      (fun i ↦ by fin_cases i <;> rfl) ⟨0, 1, rfl⟩) ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    exIrrationalG2.ofReal_le_matrixTheta_iff_density_le_one (by norm_num) 2,
    density_le_iff (by norm_num)]
  intro y _ hysum
  rw [Fin.sum_univ_three] at hysum
  rw [quadForm_eq_sum]
  simp only [Fin.sum_univ_three, symWeightedMat_apply, exIrrationalG2_U, exIrrationalG2_D]
  norm_num; nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 2)]

/-- Exact sum-of-squares identity for the quadratic form of `exIrrationalG4` at
`ρ = 1 + 1 / Real.sqrt 2` on the affine hyperplane `∑ i, y i = 1`. -/
theorem one_sub_quadForm_exIrrationalG4 {y : Fin 3 → ℝ} (hysum : ∑ i, y i = 1) :
    1 - exIrrationalG4.quadForm (1 + 1 / Real.sqrt 2) y =
      (y 0 - y 2) ^ 2 / 2 + ((1 + 1 / Real.sqrt 2) * (y 0 + y 2) - 1) ^ 2 := by
  rw [Fin.sum_univ_three] at hysum
  have hq : exIrrationalG4.quadForm (1 + 1 / Real.sqrt 2) y =
      2 * y 0 * y 2 + 2 * (1 + 1 / Real.sqrt 2) * (y 0 + y 2) * y 1 := by
    rw [quadForm_eq_sum]
    simp only [Fin.sum_univ_three, symWeightedMat_apply, exIrrationalG4_U, exIrrationalG4_D]
    norm_num; ring
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hy1 : y 1 = 1 - y 0 - y 2 := by linarith
  have hzero : (1 + 1 / Real.sqrt 2) ^ 2 - 2 * (1 + 1 / Real.sqrt 2) + 1 / 2 = 0 := by
    field_simp [hne]; nlinarith [hsq]
  have hexp :
      (y 0 - y 2) ^ 2 / 2 + ((1 + 1 / Real.sqrt 2) * (y 0 + y 2) - 1) ^ 2 =
        1 - 2 * y 0 * y 2 - 2 * (1 + 1 / Real.sqrt 2) * (y 0 + y 2) * (1 - y 0 - y 2) +
          ((1 + 1 / Real.sqrt 2) ^ 2 - 2 * (1 + 1 / Real.sqrt 2) + 1 / 2) * (y 0 + y 2) ^ 2 := by
    ring
  rw [hq, hy1, hexp, hzero, zero_mul, add_zero]; ring

/-- The fractional simplex objective of `exIrrationalG4` attains `1 + 1 / Real.sqrt 2` at
`(1 - 1 / Real.sqrt 2, Real.sqrt 2 - 1, 1 - 1 / Real.sqrt 2)`. -/
theorem simplexRatio_exIrrationalG4_opt :
    exIrrationalG4.simplexRatio ![1 - 1 / Real.sqrt 2, Real.sqrt 2 - 1, 1 - 1 / Real.sqrt 2] =
      ENNReal.ofReal (1 + 1 / Real.sqrt 2) := by
  let y : Fin 3 → ℝ := ![1 - 1 / Real.sqrt 2, Real.sqrt 2 - 1, 1 - 1 / Real.sqrt 2]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hgt1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hU : exIrrationalG4.undirQuadForm y = 2 * (1 - 1 / Real.sqrt 2) ^ 2 := by
    simp only [undirQuadForm_def, dotProduct, mulVec, map_apply, Fin.sum_univ_three,
      exIrrationalG4_U, y]
    norm_num; ring
  have hD : exIrrationalG4.dirQuadForm y = 4 * (1 - 1 / Real.sqrt 2) * (Real.sqrt 2 - 1) := by
    simp only [dirQuadForm_def, dotProduct, mulVec, map_apply, Fin.sum_univ_three,
      exIrrationalG4_D, y]
    norm_num; ring
  have hD_pos : 0 < exIrrationalG4.dirQuadForm y := by
    rw [hD]
    have h1 : 0 < 1 - 1 / Real.sqrt 2 := by rw [sub_pos, div_lt_one hpos]; exact hgt1
    have h2 : 0 < Real.sqrt 2 - 1 := sub_pos.mpr hgt1
    positivity
  change exIrrationalG4.simplexRatio y = ENNReal.ofReal (1 + 1 / Real.sqrt 2)
  rw [simplexRatio_def, ite_eq_right_iff.mpr fun h ↦ absurd h hD_pos.ne']
  congr 1
  rw [div_eq_iff hD_pos.ne', hU, hD]
  field_simp [hpos.ne']; nlinarith [hsq]

/-- The matrix Turán threshold of `exIrrationalG4` equals `ENNReal.ofReal (1 + 1 / Real.sqrt 2)`.
-/
theorem matrixTheta_exIrrationalG4 :
    exIrrationalG4.matrixTheta = ENNReal.ofReal (1 + 1 / Real.sqrt 2) := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hgt1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hlb : ENNReal.ofReal (1 + 1 / Real.sqrt 2) ≤ exIrrationalG4.matrixTheta := by
    rw [exIrrationalG4.ofReal_le_matrixTheta_iff_density_le_one (by norm_num),
      density_le_iff (by norm_num)]
    intro y _ hysum
    have hsos := one_sub_quadForm_exIrrationalG4 hysum
    linarith [sq_nonneg (y 0 - y 2), sq_nonneg ((1 + 1 / Real.sqrt 2) * (y 0 + y 2) - 1)]
  have hub : exIrrationalG4.matrixTheta ≤ ENNReal.ofReal (1 + 1 / Real.sqrt 2) := by
    let y : Fin 3 → ℝ := ![1 - 1 / Real.sqrt 2, Real.sqrt 2 - 1, 1 - 1 / Real.sqrt 2]
    have h1 : 0 ≤ 1 - 1 / Real.sqrt 2 := by rw [sub_nonneg, div_le_one hpos]; exact hgt1.le
    have h2 : 0 ≤ Real.sqrt 2 - 1 := sub_nonneg.mpr hgt1.le
    have hy0 : ∀ i, 0 ≤ y i := fun i ↦ by fin_cases i <;> assumption
    have hysum : ∑ i, y i = 1 := by
      rw [Fin.sum_univ_three]
      change (1 - 1 / Real.sqrt 2) + (Real.sqrt 2 - 1) + (1 - 1 / Real.sqrt 2) = 1
      field_simp [hpos.ne']; nlinarith [hsq]
    obtain ⟨t, ht⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨hy0, hysum⟩
    refine (exIrrationalG4.matrixTheta_le_simplexRatio t).trans_eq ?_
    dsimp only at ht; rw [ht]; exact simplexRatio_exIrrationalG4_opt
  exact le_antisymm hub hlb

end TableMinima

end MixedAdjMatrix

section IrrationalGraphF

/-- The `10` undirected edges of `exIrrationalF` on `Fin 9` (with vertices `0..2 = a₁..a₃`,
`3..5 = b₁..b₃`, `6..8 = c₁..c₃`). -/
def exIrrationalFUndirEdges : List (Fin 9 × Fin 9) :=
  [(4, 0), (0, 7), (7, 5), (5, 1), (1, 8), (8, 6), (6, 4), (6, 2), (2, 3), (3, 8)]

lemma exIrrationalFUndirEdges_def :
    exIrrationalFUndirEdges =
      [(4, 0), (0, 7), (7, 5), (5, 1), (1, 8), (8, 6), (6, 4), (6, 2), (2, 3), (3, 8)] := rfl

/-- The `9`-vertex collapsible mixed graph `F` with irrational Turán density coefficient
`1 + 1 / Real.sqrt 2`: vertices `0, 1, 2` (`a₁, a₂, a₃`), `3, 4, 5` (`b₁, b₂, b₃`), `6, 7, 8`
(`c₁, c₂, c₃`), directed arcs `aᵢ → bᵢ` (`i = 1, 2, 3`), and the `10` undirected edges in
`exIrrationalFUndirEdges`. -/
def exIrrationalF : MixedGraph (Fin 9) where
  undir :=
    { Adj := fun u v ↦ (u, v) ∈ exIrrationalFUndirEdges ∨ (v, u) ∈ exIrrationalFUndirEdges
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩ }
  dir := ⟨fun u v ↦ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5)⟩
  isOriented_dir := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> simp at h
  disjoint_undir_dir := by
    rintro _ _ hu (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact absurd hu (by decide)

@[simp, grind =] theorem exIrrationalF_undir_adj (u v : Fin 9) :
    exIrrationalF.undir.Adj u v ↔
      (u, v) ∈ exIrrationalFUndirEdges ∨ (v, u) ∈ exIrrationalFUndirEdges := .rfl

@[simp, grind =] theorem exIrrationalF_dir_adj (u v : Fin 9) :
    exIrrationalF.dir.Adj u v ↔ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5) := .rfl

/-- `exIrrationalF` has exactly `3` directed arcs. -/
theorem dirEdgeCount_exIrrationalF : exIrrationalF.dirEdgeCount = 3 := by
  let : DecidableRel exIrrationalF.dir.Adj := fun u v ↦
    inferInstanceAs (Decidable ((u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5)))
  rw [dirEdgeCount_eq_card_filter]; decide

/-- Tail vertices of `exIrrationalF` are precisely `0, 1, 2`. -/
theorem isTail_exIrrationalF_iff (v : Fin 9) :
    exIrrationalF.IsTail v ↔ v = 0 ∨ v = 1 ∨ v = 2 :=
  ⟨fun ⟨_, h⟩ ↦ by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp,
    fun h ↦ by
      rcases h with rfl | rfl | rfl
      exacts [⟨3, .inl ⟨rfl, rfl⟩⟩, ⟨4, .inr (.inl ⟨rfl, rfl⟩)⟩, ⟨5, .inr (.inr ⟨rfl, rfl⟩)⟩]⟩

/-- Head vertices of `exIrrationalF` are precisely `3, 4, 5`. -/
theorem isHead_exIrrationalF_iff (v : Fin 9) :
    exIrrationalF.IsHead v ↔ v = 3 ∨ v = 4 ∨ v = 5 :=
  ⟨fun ⟨_, h⟩ ↦ by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp,
    fun h ↦ by
      rcases h with rfl | rfl | rfl
      exacts [⟨0, .inl ⟨rfl, rfl⟩⟩, ⟨1, .inr (.inl ⟨rfl, rfl⟩)⟩, ⟨2, .inr (.inr ⟨rfl, rfl⟩)⟩]⟩

/-- `exIrrationalF` is collapsible: neither its head set `{3, 4, 5}` nor its tail set `{0, 1, 2}`
contains an adjacent pair. -/
theorem isCollapsible_exIrrationalF : IsCollapsible exIrrationalF := by
  rw [isCollapsible_iff]
  refine ⟨fun u v hu hv hadj ↦ ?_, fun u v hu hv hadj ↦ ?_⟩
  · rw [isHead_exIrrationalF_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases (exIrrationalF.adj_iff _ _).mp hadj with h | h | h <;>
      simp [exIrrationalFUndirEdges] at h
  · rw [isTail_exIrrationalF_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases (exIrrationalF.adj_iff _ _).mp hadj with h | h | h <;>
      simp [exIrrationalFUndirEdges] at h

/-- `exIrrationalF` has chromatic number `3`: it admits a proper `3`-coloring and contains the
`5`-cycle `0 – 3 – 2 – 5 – 7 – 0`. -/
theorem chromaticNumber_exIrrationalF : exIrrationalF.chromaticNumber = 3 := by
  apply le_antisymm
  · let col : Fin 9 → Fin 3 := ![0, 0, 0, 1, 2, 1, 1, 2, 2]
    have hund : ∀ p ∈ exIrrationalFUndirEdges, col p.1 ≠ col p.2 := by decide
    let c : exIrrationalF.underlying.Coloring (Fin 3) :=
      SimpleGraph.Coloring.mk col fun {u v} huv ↦ by
        rcases (exIrrationalF.underlying_adj u v).mp huv with (hu | hu) | hd | hd
        · exact hund (u, v) hu
        · exact (hund (v, u) hu).symm
        · rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    simpa [chromaticNumber_def, Fintype.card_fin] using c.colorable.chromaticNumber_le
  · have hnot2 : ¬ exIrrationalF.underlying.Colorable 2 := by
      rintro ⟨c⟩
      have h03 : (c 0).val ≠ (c 3).val := fun h ↦
        c.valid ((exIrrationalF.underlying_adj 0 3).mpr (.inr (.inl (.inl ⟨rfl, rfl⟩)))) (Fin.ext h)
      have h32 : (c 3).val ≠ (c 2).val := fun h ↦
        c.valid ((exIrrationalF.underlying_adj 3 2).mpr (.inl (.inr (by decide)))) (Fin.ext h)
      have h25 : (c 2).val ≠ (c 5).val := fun h ↦
        c.valid ((exIrrationalF.underlying_adj 2 5).mpr (.inr (.inl (.inr (.inr ⟨rfl, rfl⟩)))))
          (Fin.ext h)
      have h57 : (c 5).val ≠ (c 7).val := fun h ↦
        c.valid ((exIrrationalF.underlying_adj 5 7).mpr (.inl (.inr (by decide)))) (Fin.ext h)
      have h70 : (c 7).val ≠ (c 0).val := fun h ↦
        c.valid ((exIrrationalF.underlying_adj 7 0).mpr (.inl (.inr (by decide)))) (Fin.ext h)
      omega
    have hgt2 : (2 : ℕ∞) < exIrrationalF.chromaticNumber := by
      by_contra hle; push Not at hle
      exact hnot2 (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle)
    rw [chromaticNumber_def] at hgt2 ⊢
    cases hchi : exIrrationalF.underlying.chromaticNumber with
    | top => exact le_top
    | coe n =>
      rw [hchi] at hgt2
      have h2n : 2 < n := by exact_mod_cast hgt2
      exact_mod_cast (show 3 ≤ n by omega)

/-- The head-tail collapsing `headTailCollapse exIrrationalF` has chromatic number `4`: the
collapsed tail, collapsed head, `6`, and `8` induce `K_4`, while `7` can share a color with `6`.
-/
theorem chromaticNumber_headTailCollapse_exIrrationalF :
    (headTailCollapse exIrrationalF).chromaticNumber = 4 := by
  have hdir : ∃ u w, exIrrationalF.dir.Adj u w := ⟨0, 3, .inl ⟨rfl, rfl⟩⟩
  apply le_antisymm
  · let col : CollapseVert exIrrationalF → Fin 4
      | .tail _ => 0
      | .head _ => 1
      | .plain v _ _ => if v = 8 then 3 else 2
    let c : (headTailCollapse exIrrationalF).underlying.Coloring (Fin 4) :=
      SimpleGraph.Coloring.mk col fun {x y} hxy ↦ by
        rw [underlying_adj] at hxy
        cases x with
        | plain u hu₁ hu₂ =>
          cases y with
          | plain v hv₁ hv₂ =>
            have hu_mem : u = 6 ∨ u = 7 ∨ u = 8 := by
              rw [isHead_exIrrationalF_iff] at hu₁; rw [isTail_exIrrationalF_iff] at hu₂
              fin_cases u <;> simp_all
            have hv_mem : v = 6 ∨ v = 7 ∨ v = 8 := by
              rw [isHead_exIrrationalF_iff] at hv₁; rw [isTail_exIrrationalF_iff] at hv₂
              fin_cases v <;> simp_all
            rcases hxy with hu | hd | hd
            · simp only [col]
              rcases hu_mem with rfl | rfl | rfl <;> rcases hv_mem with rfl | rfl | rfl
              all_goals first | decide | (exfalso; simp [exIrrationalFUndirEdges] at hu)
            · exact hd.elim
            · exact hd.elim
          | tail _ => simp only [col]; split_ifs <;> decide
          | head _ => simp only [col]; split_ifs <;> decide
        | tail _ =>
          cases y with
          | plain _ _ _ => simp only [col]; split_ifs <;> decide
          | tail _ => rcases hxy with h | h | h <;> exact h.elim
          | head _ => simp only [col]; decide
        | head _ =>
          cases y with
          | plain _ _ _ => simp only [col]; split_ifs <;> decide
          | tail _ => simp only [col]; decide
          | head _ => rcases hxy with h | h | h <;> exact h.elim
    simpa [chromaticNumber_def, Fintype.card_fin] using c.colorable.chromaticNumber_le
  · have h6h : ¬ exIrrationalF.IsHead 6 := by rw [isHead_exIrrationalF_iff]; decide
    have h6t : ¬ exIrrationalF.IsTail 6 := by rw [isTail_exIrrationalF_iff]; decide
    have h8h : ¬ exIrrationalF.IsHead 8 := by rw [isHead_exIrrationalF_iff]; decide
    have h8t : ¬ exIrrationalF.IsTail 8 := by rw [isTail_exIrrationalF_iff]; decide
    let v : Fin 4 → CollapseVert exIrrationalF :=
      ![.tail hdir, .head hdir, .plain 6 h6h h6t, .plain 8 h8h h8t]
    have hadj_lt : ∀ {a b : Fin 4}, a < b →
        (headTailCollapse exIrrationalF).underlying.Adj (v a) (v b) := by
      intro a b hab
      rw [underlying_adj]
      fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
      · exact .inr (.inl (headTailCollapse_dir_adj_tail_head exIrrationalF hdir))
      · exact .inl ⟨2, (isTail_exIrrationalF_iff 2).mpr (.inr (.inr rfl)),
          .of_undir (.inl (by decide))⟩
      · exact .inl ⟨1, (isTail_exIrrationalF_iff 1).mpr (.inr (.inl rfl)),
          .of_undir (.inr (by decide))⟩
      · exact .inl ⟨4, (isHead_exIrrationalF_iff 4).mpr (.inr (.inl rfl)),
          .of_undir (.inl (by decide))⟩
      · exact .inl ⟨3, (isHead_exIrrationalF_iff 3).mpr (.inl rfl),
          .of_undir (.inr (by decide))⟩
      · exact .inl (.inr (by decide))
    let f : (⊤ : SimpleGraph (Fin 4)) →g (headTailCollapse exIrrationalF).underlying :=
      ⟨v, fun {a b} hab ↦ (lt_or_gt_of_ne hab).elim hadj_lt fun h ↦ (hadj_lt h).symm⟩
    simpa [chromaticNumber_def, SimpleGraph.chromaticNumber_top] using
      SimpleGraph.chromaticNumber_mono_of_hom f

end IrrationalGraphF

section EmbeddingsAndFreeness

private lemma exIrrationalF_isContained_matrixGraph_three (A : MixedAdjMatrix 3)
    (φ : Fin 9 → Σ _ : Fin 3, Fin 3) (ψ : (Σ _ : Fin 3, Fin 3) → Fin 9)
    (hinv : LeftInverse ψ φ)
    (hdir : A.D (φ 0).1 (φ 3).1 = 2 ∧ A.D (φ 1).1 (φ 4).1 = 2 ∧ A.D (φ 2).1 (φ 5).1 = 2)
    (hundir : ∀ p ∈ exIrrationalFUndirEdges,
      A.U (φ p.1).1 (φ p.2).1 = 1 ∨ A.D (φ p.1).1 (φ p.2).1 = 2 ∨ A.D (φ p.2).1 (φ p.1).1 = 2) :
    exIrrationalF ⊑ₘ A.matrixGraph (fun _ ↦ 3) := by
  have hinj : Injective φ := hinv.injective
  have hmap_pair : ∀ {u v : Fin 9}, (u, v) ∈ exIrrationalFUndirEdges →
      (A.matrixGraph (fun _ ↦ 3)).Adj (φ u) (φ v) := fun {u v} huv ↦ by
    have hne : u ≠ v := exIrrationalF.undir.ne_of_adj (.inl huv)
    rcases hundir (u, v) huv with hU | hD | hD
    exacts [.of_undir ⟨hinj.ne hne, hU⟩, .of_dir hD, .of_dir_symm hD]
  refine isContained_iff_exists_injective.mpr ⟨φ, hinj, ?_, ?_⟩
  · rintro u v (huv | hvu)
    exacts [hmap_pair huv, (hmap_pair hvu).symm]
  · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [hdir.1, hdir.2.1, hdir.2.2]

/-- `exIrrationalF` embeds into the `3`-blowup of `exIrrationalG3`. -/
theorem exIrrationalF_isContained_exIrrationalG3 :
    exIrrationalF ⊑ₘ MixedAdjMatrix.exIrrationalG3.matrixGraph (fun _ ↦ 3) := by
  let φ : Fin 9 → Σ _ : Fin 3, Fin 3 :=
    ![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 1⟩, ⟨2, 2⟩]
  let ψ : (Σ _ : Fin 3, Fin 3) → Fin 9
    | ⟨0, a⟩ => ![0, 1, 2] a | ⟨1, a⟩ => ![3, 5, 6] a | ⟨2, a⟩ => ![4, 7, 8] a
  exact exIrrationalF_isContained_matrixGraph_three MixedAdjMatrix.exIrrationalG3 φ ψ
    (fun u ↦ by fin_cases u <;> rfl) (by decide) (by decide)

/-- `exIrrationalG3` is not `exIrrationalF`-free. -/
theorem not_isFree_exIrrationalG3 : ¬ MixedAdjMatrix.exIrrationalG3.IsFree exIrrationalF :=
  fun h ↦ h 3 (by norm_num) exIrrationalF_isContained_exIrrationalG3

/-- For every allocation `x`, `exIrrationalG3.matrixGraph x ⊑ₘ exIrrationalG6.matrixGraph x`. -/
theorem exIrrationalG3_matrixGraph_isContained_exIrrationalG6 (x : Fin 3 → ℕ) :
    MixedAdjMatrix.exIrrationalG3.matrixGraph x ⊑ₘ
      MixedAdjMatrix.exIrrationalG6.matrixGraph x := by
  refine isContained_iff_exists_injective.mpr ⟨id, injective_id, ?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨_, hU⟩
    rw [MixedAdjMatrix.exIrrationalG3_U] at hU
    fin_cases i <;> fin_cases j <;> simp at hU
    · exact .of_dir (by simp [MixedAdjMatrix.matrixGraph_dir_adj])
    · exact .of_dir_symm (by simp [MixedAdjMatrix.matrixGraph_dir_adj])
  · rintro ⟨i, a⟩ ⟨j, b⟩ hD
    rw [MixedAdjMatrix.matrixGraph_dir_adj, MixedAdjMatrix.exIrrationalG3_D] at hD
    rw [MixedAdjMatrix.matrixGraph_dir_adj, MixedAdjMatrix.exIrrationalG6_D]
    fin_cases i <;> fin_cases j <;> simp at hD ⊢

/-- `exIrrationalG6` is not `exIrrationalF`-free. -/
theorem not_isFree_exIrrationalG6 : ¬ MixedAdjMatrix.exIrrationalG6.IsFree exIrrationalF :=
  fun h ↦ h 3 (by norm_num)
    (exIrrationalF_isContained_exIrrationalG3.trans
      (exIrrationalG3_matrixGraph_isContained_exIrrationalG6 (fun _ ↦ 3)))

/-- `exIrrationalF` embeds into the `3`-blowup of `exIrrationalG5`. -/
theorem exIrrationalF_isContained_exIrrationalG5 :
    exIrrationalF ⊑ₘ MixedAdjMatrix.exIrrationalG5.matrixGraph (fun _ ↦ 3) := by
  let φ : Fin 9 → Σ _ : Fin 3, Fin 3 :=
    ![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨0, 2⟩, ⟨1, 1⟩, ⟨1, 2⟩]
  let ψ : (Σ _ : Fin 3, Fin 3) → Fin 9
    | ⟨0, a⟩ => ![0, 1, 6] a | ⟨1, a⟩ => ![2, 7, 8] a | ⟨2, a⟩ => ![3, 4, 5] a
  exact exIrrationalF_isContained_matrixGraph_three MixedAdjMatrix.exIrrationalG5 φ ψ
    (fun u ↦ by fin_cases u <;> rfl) (by decide) (by decide)

/-- `exIrrationalG5` is not `exIrrationalF`-free. -/
theorem not_isFree_exIrrationalG5 : ¬ MixedAdjMatrix.exIrrationalG5.IsFree exIrrationalF :=
  fun h ↦ h 3 (by norm_num) exIrrationalF_isContained_exIrrationalG5

/-- `exIrrationalF` embeds into the `3`-blowup of `exIrrationalG7`. -/
theorem exIrrationalF_isContained_exIrrationalG7 :
    exIrrationalF ⊑ₘ MixedAdjMatrix.exIrrationalG7.matrixGraph (fun _ ↦ 3) := by
  let φ : Fin 9 → Σ _ : Fin 3, Fin 3 :=
    ![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 2⟩, ⟨2, 2⟩]
  let ψ : (Σ _ : Fin 3, Fin 3) → Fin 9
    | ⟨0, a⟩ => ![0, 5, 6] a | ⟨1, a⟩ => ![1, 3, 7] a | ⟨2, a⟩ => ![2, 4, 8] a
  exact exIrrationalF_isContained_matrixGraph_three MixedAdjMatrix.exIrrationalG7 φ ψ
    (fun u ↦ by fin_cases u <;> rfl) (by decide) (by decide)

/-- `exIrrationalG7` is not `exIrrationalF`-free. -/
theorem not_isFree_exIrrationalG7 : ¬ MixedAdjMatrix.exIrrationalG7.IsFree exIrrationalF :=
  fun h ↦ h 3 (by norm_num) exIrrationalF_isContained_exIrrationalG7

/-- There is no weak homomorphism from `exIrrationalF` to `exIrrationalG4.toMixedGraph`. -/
theorem not_exists_isWeakHom_exIrrationalG4 :
    ¬ ∃ f : Fin 9 → Fin 3,
      exIrrationalF.IsWeakHom MixedAdjMatrix.exIrrationalG4.toMixedGraph f := by
  rintro ⟨f, hf⟩
  have hdir : ∀ {u v : Fin 9}, exIrrationalF.dir.Adj u v →
      (f u = 0 ∧ f v = 1) ∨ (f u = 1 ∧ f v = 2) := fun huv ↦ by
    have h := hf.map_dir huv
    rw [MixedAdjMatrix.toMixedGraph_dir_adj, MixedAdjMatrix.exIrrationalG4_D] at h
    split_ifs at h with hc; exact hc
  have hne : ∀ {u v : Fin 9}, (u, v) ∈ exIrrationalFUndirEdges → f u ≠ f v := fun huv ↦
    MixedAdjMatrix.exIrrationalG4.toMixedGraph.ne_of_adj (hf.map_undir (.inl huv))
  have h03 := hdir (.inl ⟨rfl, rfl⟩)
  have h14 := hdir (.inr (.inl ⟨rfl, rfl⟩))
  have h25 := hdir (.inr (.inr ⟨rfl, rfl⟩))
  have h40 : f 4 ≠ f 0 := hne (by decide)
  have h51 : f 5 ≠ f 1 := hne (by decide)
  have h18 : f 1 ≠ f 8 := hne (by decide)
  have h86 : f 8 ≠ f 6 := hne (by decide)
  have h64 : f 6 ≠ f 4 := hne (by decide)
  have h62 : f 6 ≠ f 2 := hne (by decide)
  have h23 : f 2 ≠ f 3 := hne (by decide)
  have h38 : f 3 ≠ f 8 := hne (by decide)
  have hthird : ∀ {x a b : Fin 3}, x ≠ a → x ≠ b → a ≠ b →
      (a = 0 ∧ b = 1 → x = 2) ∧ (a = 1 ∧ b = 2 → x = 0) := fun {x a b} hxa hxb _ ↦
    ⟨fun ⟨ha, hb⟩ ↦ by fin_cases x <;> simp_all, fun ⟨ha, hb⟩ ↦ by fin_cases x <;> simp_all⟩
  rcases h03 with ⟨hf0, hf3⟩ | ⟨hf0, hf3⟩
  · have hf25 : f 2 = 0 ∧ f 5 = 1 :=
      h25.resolve_right fun ⟨hf2, _⟩ ↦ h23 (hf2.trans hf3.symm)
    have hf14 : f 1 = 0 ∧ f 4 = 1 :=
      h14.resolve_right fun ⟨hf1, _⟩ ↦ h51 (hf25.2.trans hf1.symm)
    have hf6 : f 6 = 2 := (hthird (hf25.1 ▸ h62) (hf14.2 ▸ h64) (by decide)).1 ⟨rfl, rfl⟩
    have hf8 : f 8 = 2 := (hthird (hf14.1 ▸ h18.symm) (hf3 ▸ h38.symm) (by decide)).1 ⟨rfl, rfl⟩
    exact h86 (hf8.trans hf6.symm)
  · have hf14 : f 1 = 1 ∧ f 4 = 2 :=
      h14.resolve_left fun ⟨_, hf4⟩ ↦ h40 (hf4.trans hf0.symm)
    have hf25 : f 2 = 1 ∧ f 5 = 2 :=
      h25.resolve_left fun ⟨_, hf5⟩ ↦ h51 (hf5.trans hf14.1.symm)
    have hf6 : f 6 = 0 := (hthird (hf25.1 ▸ h62) (hf14.2 ▸ h64) (by decide)).2 ⟨rfl, rfl⟩
    have hf8 : f 8 = 0 := (hthird (hf14.1 ▸ h18.symm) (hf3 ▸ h38.symm) (by decide)).2 ⟨rfl, rfl⟩
    exact h86 (hf8.trans hf6.symm)

private lemma isFree_of_not_exists_isWeakHom_toMixedGraph {r : ℕ} (A : MixedAdjMatrix r)
    (hdiag : ∀ i, A.U i i = 0)
    (hno : ¬ ∃ f : Fin 9 → Fin r, exIrrationalF.IsWeakHom A.toMixedGraph f) :
    A.IsFree exIrrationalF := fun t _ hsub ↦
  hno (exists_isWeakHom_of_isContained_blowup
    (hsub.trans (A.matrixGraphConstIsoBlowup hdiag t).isContained))

/-- `exIrrationalG4` is `exIrrationalF`-free. -/
theorem isFree_exIrrationalG4 : MixedAdjMatrix.exIrrationalG4.IsFree exIrrationalF :=
  isFree_of_not_exists_isWeakHom_toMixedGraph MixedAdjMatrix.exIrrationalG4
    (fun i ↦ by fin_cases i <;> rfl) not_exists_isWeakHom_exIrrationalG4

/-- `exIrrationalG2` is `exIrrationalF`-free. -/
theorem isFree_exIrrationalG2 : MixedAdjMatrix.exIrrationalG2.IsFree exIrrationalF := by
  refine isFree_of_not_exists_isWeakHom_toMixedGraph MixedAdjMatrix.exIrrationalG2
    (fun i ↦ by fin_cases i <;> rfl) ?_
  rintro ⟨f, hf⟩
  have h24 : MixedAdjMatrix.exIrrationalG2.toMixedGraph.IsWeakHom
      MixedAdjMatrix.exIrrationalG4.toMixedGraph id := by
    refine ⟨fun i j ⟨hne, hU⟩ ↦ ?_, fun i j hD ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hne hU
      · exact .of_undir ⟨by decide, by simp⟩
      · exact .of_dir (by simp)
      · exact .of_undir ⟨by decide, by simp⟩
      · exact .of_dir_symm (by simp)
    · fin_cases i <;> fin_cases j <;> simp at hD ⊢
  exact not_exists_isWeakHom_exIrrationalG4 ⟨id ∘ f, h24.comp hf⟩

/-- `dirEdgeTwo` is `exIrrationalF`-free. -/
theorem isFree_dirEdgeTwo_exIrrationalF : MixedAdjMatrix.dirEdgeTwo.IsFree exIrrationalF := by
  have hEU : ∀ i j : Fin 2, MixedAdjMatrix.dirEdgeTwo.U i j = 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  have hED : ∀ i j : Fin 2, MixedAdjMatrix.dirEdgeTwo.D i j = if i = 0 ∧ j = 1 then 2 else 0 :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  refine isFree_of_not_exists_isWeakHom_toMixedGraph MixedAdjMatrix.dirEdgeTwo
    (fun i ↦ hEU i i) ?_
  rintro ⟨f, hf⟩
  let g : Fin 2 → Fin 3 := Fin.castLE (by decide)
  have h14 : MixedAdjMatrix.dirEdgeTwo.toMixedGraph.IsWeakHom
      MixedAdjMatrix.exIrrationalG4.toMixedGraph g := by
    refine ⟨fun i j ⟨_, hU⟩ ↦ by rw [hEU] at hU; omega, fun i j hD ↦ ?_⟩
    rw [MixedAdjMatrix.toMixedGraph_dir_adj, hED] at hD
    fin_cases i <;> fin_cases j <;> simp [g] at hD ⊢
  exact not_exists_isWeakHom_exIrrationalG4 ⟨g ∘ f, h14.comp hf⟩

end EmbeddingsAndFreeness

section MainTheorem

/-- The Turán density coefficient of `exIrrationalF` is `ENNReal.ofReal (1 + 1 / Real.sqrt 2)`. -/
theorem turanDensityCoeff_exIrrationalF :
    turanDensityCoeff exIrrationalF = ENNReal.ofReal (1 + 1 / Real.sqrt 2) := by
  have hdir : 0 < exIrrationalF.dirEdgeCount := by rw [dirEdgeCount_exIrrationalF]; norm_num
  have hgt1 : 1 < turanDensityCoeff exIrrationalF :=
    lt_of_le_of_ne (one_le_turanDensityCoeff exIrrationalF) fun h1 ↦
      isCollapsible_exIrrationalF (turanDensityCoeff_eq_one_iff_isUncollapsible.mp h1.symm)
  have hfin : turanDensityCoeff exIrrationalF ≠ ⊤ := fun htop ↦ by
    have hle2 := (chromaticNumber_headTailCollapse_le_two_iff isCollapsible_exIrrationalF).mpr
      (turanDensityCoeff_eq_top_iff_coloring_eq_one.mp htop)
    rw [chromaticNumber_headTailCollapse_exIrrationalF] at hle2; norm_num at hle2
  obtain ⟨_, ⟨⟨r, B⟩, hp_mem, _, hB_theta, _⟩, hlb_all⟩ :=
    turanDensityCoeff_variational exIrrationalF hdir hgt1 hfin
  have hchi4 : (headTailCollapse exIrrationalF).chromaticNumber.toNat - 1 = 3 := by
    rw [chromaticNumber_headTailCollapse_exIrrationalF]; rfl
  have hG4_mem : (⟨3, MixedAdjMatrix.exIrrationalG4⟩ : Σ r : ℕ, MixedAdjMatrix r) ∈
      candidateMatrices exIrrationalF \ {⟨1, MixedAdjMatrix.cliqueOne⟩} := by
    rw [candidateMatrices_sdiff_cliqueOne, hchi4, mem_familyCandidateMatrices]
    refine ⟨by norm_num, le_rfl, (MixedAdjMatrix.isFamilyFree_unit _ _).mpr isFree_exIrrationalG4,
      fun i ↦ by fin_cases i <;> rfl, ⟨0, 1, rfl⟩, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hub : turanDensityCoeff exIrrationalF ≤ ENNReal.ofReal (1 + 1 / Real.sqrt 2) := by
    rw [← MixedAdjMatrix.matrixTheta_exIrrationalG4, MixedAdjMatrix.matrixTheta_def, le_sInf_iff]
    rintro _ ⟨y, rfl⟩; exact hlb_all ⟨3, MixedAdjMatrix.exIrrationalG4⟩ hG4_mem y
  have hle2 : ENNReal.ofReal (1 + 1 / Real.sqrt 2) ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hge1 : 1 ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt one_le_two
    linarith [(div_le_one hpos).mpr hge1]
  have hlb : ENNReal.ofReal (1 + 1 / Real.sqrt 2) ≤ turanDensityCoeff exIrrationalF := by
    rw [candidateMatrices_sdiff_cliqueOne, hchi4, mem_familyCandidateMatrices] at hp_mem
    obtain ⟨hr1, hr3, hfree_fam, hdiag, hdirB, hcomp⟩ := hp_mem
    dsimp only at hr1 hr3 hfree_fam hdiag hdirB hcomp
    have hfree : B.IsFree exIrrationalF := (MixedAdjMatrix.isFamilyFree_unit B _).mp hfree_fam
    rw [← hB_theta]
    have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · exact absurd hdirB (MixedAdjMatrix.not_exists_dir_fin_one B)
    · obtain ⟨e, he⟩ := MixedAdjMatrix.exists_reindex_eq_dirEdgeTwo B hdiag hdirB
      rw [← B.matrixTheta_reindex e, he, MixedAdjMatrix.matrixTheta_dirEdgeTwo]; exact hle2
    · obtain ⟨e, he⟩ := MixedAdjMatrix.exists_reindex_fin_three B hdiag hdirB hcomp
      have hfree' : (B.reindex e).IsFree exIrrationalF :=
        (B.isFree_reindex_iff e exIrrationalF).mpr hfree
      rw [← B.matrixTheta_reindex e]
      rcases he with he | he | he | he | he | he
      · rw [he, MixedAdjMatrix.matrixTheta_exIrrationalG2]; exact hle2
      · exact absurd (he ▸ hfree') not_isFree_exIrrationalG3
      · rw [he, MixedAdjMatrix.matrixTheta_exIrrationalG4]
      · exact absurd (he ▸ hfree') not_isFree_exIrrationalG5
      · exact absurd (he ▸ hfree') not_isFree_exIrrationalG6
      · exact absurd (he ▸ hfree') not_isFree_exIrrationalG7
  exact le_antisymm hub hlb

/-- Real-valued form: `turanDensityCoeffReal exIrrationalF = 1 + 1 / Real.sqrt 2`. -/
theorem turanDensityCoeffReal_exIrrationalF :
    turanDensityCoeffReal exIrrationalF = 1 + 1 / Real.sqrt 2 := by
  rw [turanDensityCoeffReal_def, turanDensityCoeff_exIrrationalF,
    ENNReal.toReal_ofReal (by positivity)]

/-- The Turán density coefficient of `exIrrationalF` is irrational. -/
theorem irrational_turanDensityCoeffReal_exIrrationalF :
    Irrational (turanDensityCoeffReal exIrrationalF) := by
  rw [turanDensityCoeffReal_exIrrationalF]
  simpa [one_div] using (irrational_inv_iff.mpr irrational_sqrt_two).ratCast_add 1

/-- There exists a finite mixed graph whose Turán density coefficient is finite and irrational. -/
theorem exists_mixedGraph_irrational_turanDensityCoeff :
    ∃ F : MixedGraph (Fin 9), turanDensityCoeff F ≠ ⊤ ∧ Irrational (turanDensityCoeffReal F) :=
  ⟨exIrrationalF, by rw [turanDensityCoeff_exIrrationalF]; exact ENNReal.ofReal_ne_top,
    irrational_turanDensityCoeffReal_exIrrationalF⟩

end MainTheorem

end Papers.arxiv_2210_12888
