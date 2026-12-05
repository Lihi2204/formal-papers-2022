module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugnė Čižikovienė and Viktor Skorniakov,
   "On the Optimal Pairwise Group Testing Algorithm", arXiv:2207.10331,
   https://arxiv.org/abs/2207.10331, DOI: https://doi.org/10.1214/24-BJPS603. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2207_10331.PairwiseTesting

/-!
# Explicit Matrix-Product Representation of the Pairwise Testing Cost Process

This module formalizes the finite matrix semigroup and explicit representation of the Pairwise
Testing Algorithm test-count process `Papers.arxiv_2207_10331.ptaCost` (`T_n`) from
Ugnė Čižikovienė and Viktor Skorniakov, *On the Optimal Pairwise Group Testing Algorithm*
(`arXiv:2207.10331v1`), together with formal deterministic and measure-theoretic disproofs of the
typographical error in the paper's displayed formula:

1. **Four-element matrix submonoid and target set**:
   the `2 × 2` real matrices `Papers.arxiv_2207_10331.ptaMatrix0`,
   `Papers.arxiv_2207_10331.ptaMatrix1`, `Papers.arxiv_2207_10331.ptaMatrix2`,
   `Papers.arxiv_2207_10331.ptaMatrix3`, all nine closure relations, the finite carrier
   `Papers.arxiv_2207_10331.ptaMatrixSet` and submonoid
   `Papers.arxiv_2207_10331.ptaMatrixSubmonoid`, right-absorption by `ptaMatrix0`, the target set
   `Papers.arxiv_2207_10331.ptaTargetMatrices` (`A = {M_1, M_0 M_1} = {M_1, M_3}`), and the
   transition characterization `Papers.arxiv_2207_10331.mul_ptaMatrix1_mem_zero_two_iff`.
2. **Random step matrices and descending matrix products**:
   `Papers.arxiv_2207_10331.ptaStepMatrix` (`B_k`) and
   `Papers.arxiv_2207_10331.ptaDescMatrixProd` (`B_n B_{n-1} ⋯ B_m`), together with
   right-factorization and semigroup membership under `{0, 1}` item status indicators.
3. **Repaired explicit `T_n` formula (deterministic and BTA almost everywhere)**:
   `Papers.arxiv_2207_10331.ptaCost_explicit_of_mem_zero_one`,
   `Papers.arxiv_2207_10331.ptaCost_explicit_ae`, and the full sequence bundle
   `Papers.arxiv_2207_10331.ptaCost_two_three_explicit_ae`.
4. **Formal disproofs of the literal displayed formula**:
   `Papers.arxiv_2207_10331.proposition2_1_literal_formula_false`,
   `Papers.arxiv_2207_10331.not_ae_ptaCost_four_eq_literal`, and the canonical Bernoulli
   product-space instantiation `Papers.arxiv_2207_10331.proposition2_1_bta_literal_formula_false`.

## Main declarations

- `Papers.arxiv_2207_10331.ptaMatrix0`, `Papers.arxiv_2207_10331.ptaMatrix1`,
  `Papers.arxiv_2207_10331.ptaMatrix2`, `Papers.arxiv_2207_10331.ptaMatrix3`,
  `Papers.arxiv_2207_10331.ptaMatrix2_eq_one`
- `Papers.arxiv_2207_10331.ptaMatrix0_sq`,
  `Papers.arxiv_2207_10331.ptaMatrix0_mul_ptaMatrix1`,
  `Papers.arxiv_2207_10331.ptaMatrix0_mul_ptaMatrix3`,
  `Papers.arxiv_2207_10331.ptaMatrix1_mul_ptaMatrix0`,
  `Papers.arxiv_2207_10331.ptaMatrix1_sq`,
  `Papers.arxiv_2207_10331.ptaMatrix1_mul_ptaMatrix3`,
  `Papers.arxiv_2207_10331.ptaMatrix3_mul_ptaMatrix0`,
  `Papers.arxiv_2207_10331.ptaMatrix3_mul_ptaMatrix1`,
  `Papers.arxiv_2207_10331.ptaMatrix3_sq`
- `Papers.arxiv_2207_10331.ptaMatrixSet`, `Papers.arxiv_2207_10331.ptaMatrixSubmonoid`,
  `Papers.arxiv_2207_10331.mul_ptaMatrix0_of_mem`,
  `Papers.arxiv_2207_10331.ptaTargetMatrices`,
  `Papers.arxiv_2207_10331.ptaTargetMatrices_eq`,
  `Papers.arxiv_2207_10331.mul_ptaMatrix1_mem_zero_two_iff`
- `Papers.arxiv_2207_10331.ptaStepMatrix`, `Papers.arxiv_2207_10331.ptaStepMatrix_eq_add`,
  `Papers.arxiv_2207_10331.ptaStepMatrix_mem_ptaMatrixSet`,
  `Papers.arxiv_2207_10331.ptaDescMatrixProd`,
  `Papers.arxiv_2207_10331.ptaDescMatrixProd_mul_right`,
  `Papers.arxiv_2207_10331.ptaDescMatrixProd_mem_ptaMatrixSet`
- `Papers.arxiv_2207_10331.ptaCost_explicit_of_mem_zero_one`,
  `Papers.arxiv_2207_10331.ptaCost_explicit_ae`,
  `Papers.arxiv_2207_10331.ptaCost_two_three_explicit_ae`,
  `Papers.arxiv_2207_10331.ptaCost_explicit_bernoulliPi_ae`
- `Papers.arxiv_2207_10331.proposition2_1_literal_formula_false`,
  `Papers.arxiv_2207_10331.not_ae_ptaCost_four_eq_literal`,
  `Papers.arxiv_2207_10331.proposition2_1_bta_literal_formula_false`

## Source correspondence (`main.tex`)

- Equations `\eqref{e:M0_M1}`, `\eqref{e:M2_M3}`, and `\eqref{e:M_closure_props}`
  (lines 205--214, 320--335): `Papers.arxiv_2207_10331.ptaMatrix0`,
  `Papers.arxiv_2207_10331.ptaMatrix1`, `Papers.arxiv_2207_10331.ptaMatrix2`,
  `Papers.arxiv_2207_10331.ptaMatrix3`, `Papers.arxiv_2207_10331.ptaMatrix2_eq_one`,
  `Papers.arxiv_2207_10331.ptaMatrix0_sq`,
  `Papers.arxiv_2207_10331.ptaMatrix0_mul_ptaMatrix1`,
  `Papers.arxiv_2207_10331.ptaMatrix0_mul_ptaMatrix3`,
  `Papers.arxiv_2207_10331.ptaMatrix1_mul_ptaMatrix0`,
  `Papers.arxiv_2207_10331.ptaMatrix1_sq`,
  `Papers.arxiv_2207_10331.ptaMatrix1_mul_ptaMatrix3`,
  `Papers.arxiv_2207_10331.ptaMatrix3_mul_ptaMatrix0`,
  `Papers.arxiv_2207_10331.ptaMatrix3_mul_ptaMatrix1`,
  `Papers.arxiv_2207_10331.ptaMatrix3_sq`, `Papers.arxiv_2207_10331.ptaMatrixSet`,
  `Papers.arxiv_2207_10331.ptaMatrixSubmonoid`,
  `Papers.arxiv_2207_10331.mul_ptaMatrix0_of_mem`.
- Proposition `\ref{p:Tn_explicated}`, equation `\eqref{e:Tn_explicitly}`, and Appendix proof
  (lines 216--227, 287--356): `Papers.arxiv_2207_10331.ptaTargetMatrices`,
  `Papers.arxiv_2207_10331.ptaTargetMatrices_eq`,
  `Papers.arxiv_2207_10331.mul_ptaMatrix1_mem_zero_two_iff`,
  `Papers.arxiv_2207_10331.ptaStepMatrix`, `Papers.arxiv_2207_10331.ptaDescMatrixProd`,
  `Papers.arxiv_2207_10331.ptaCost_explicit_of_mem_zero_one`,
  `Papers.arxiv_2207_10331.ptaCost_explicit_ae`,
  `Papers.arxiv_2207_10331.ptaCost_two_three_explicit_ae`,
  `Papers.arxiv_2207_10331.ptaCost_explicit_bernoulliPi_ae`.

## Formalization Notes

- **Erratum 2 (Proposition `\ref{p:Tn_explicated}`, equation `\eqref{e:Tn_explicitly}`,
  `main.tex:224`)**: The displayed middle sum writes
  `(X_j + \bar{X}_{j-1} \mathbf{1}\{B_n B_{n-1} \cdots B_{j+1} \in A\})`, whereas line 343 of the
  authors' own proof expands over `j \in J_0` with coefficient `\bar{X}_j`, so the true factor is
  `(X_j + \bar{X}_j \mathbf{1}\{B_n B_{n-1} \cdots B_{j+1} \in A\})`. At `n = 4` and
  `(X_1, X_2, X_3, X_4) = (0, 0, 1, 0)`, true `T_4 = 3` while the literal displayed formula
  evaluates to `4`. Formally refuted deterministically in
  `Papers.arxiv_2207_10331.proposition2_1_literal_formula_false` and almost everywhere for every
  `p ∈ (0, 1)` under the Binomial Testing Assumptions in
  `Papers.arxiv_2207_10331.not_ae_ptaCost_four_eq_literal` and
  `Papers.arxiv_2207_10331.proposition2_1_bta_literal_formula_false`.
-/

@[expose] public section

namespace Papers.arxiv_2207_10331

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory unitInterval

/-! ### Transition Matrices, Four-Element Submonoid, and Target Set -/

section TransitionMatrices

private lemma matrix_fin2_ext {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private lemma matrix_fin2_mul_eq {A B C : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 = C 0 0)
    (h01 : A 0 0 * B 0 1 + A 0 1 * B 1 1 = C 0 1)
    (h10 : A 1 0 * B 0 0 + A 1 1 * B 1 0 = C 1 0)
    (h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 = C 1 1) : A * B = C := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
    simpa [Matrix.mul_apply, Fin.sum_univ_two]

/-- Right-absorbing `2 × 2` real transition matrix `[[1, 0], [1, 0]]` corresponding to a defective
tested item in the Pairwise Testing Algorithm recurrence. -/
noncomputable def ptaMatrix0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Swap `2 × 2` real transition matrix `[[0, 1], [1, 0]]` corresponding to a non-defective tested
item in the Pairwise Testing Algorithm recurrence. -/
noncomputable def ptaMatrix1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1)
    else (if j = 0 then 1 else 0)

/-- Identity `2 × 2` real transition matrix `[[1, 0], [0, 1]]` appearing as the square of
`ptaMatrix1` in the Pairwise Testing Algorithm matrix submonoid. -/
noncomputable def ptaMatrix2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 0

/-- Second-column idempotent `2 × 2` real transition matrix `[[0, 1], [0, 1]]` equal to
`ptaMatrix0 * ptaMatrix1`. -/
noncomputable def ptaMatrix3 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 0 else 1

lemma ptaMatrix0_def :
    ptaMatrix0 = Matrix.of (fun (_ j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0) := rfl

lemma ptaMatrix1_def :
    ptaMatrix1 = Matrix.of (fun (i j : Fin 2) ↦
      if i = 0 then (if j = 0 then (0 : ℝ) else 1)
      else (if j = 0 then 1 else 0)) := rfl

lemma ptaMatrix2_def :
    ptaMatrix2 = Matrix.of (fun (i j : Fin 2) ↦ if i = j then (1 : ℝ) else 0) := rfl

lemma ptaMatrix3_def :
    ptaMatrix3 = Matrix.of (fun (_ j : Fin 2) ↦ if j = 0 then (0 : ℝ) else 1) := rfl

@[simp, grind =] lemma ptaMatrix0_zero_zero : ptaMatrix0 0 0 = 1 := rfl
@[simp, grind =] lemma ptaMatrix0_zero_one : ptaMatrix0 0 1 = 0 := by simp [ptaMatrix0_def]
@[simp, grind =] lemma ptaMatrix0_one_zero : ptaMatrix0 1 0 = 1 := rfl
@[simp, grind =] lemma ptaMatrix0_one_one : ptaMatrix0 1 1 = 0 := by simp [ptaMatrix0_def]

@[simp, grind =] lemma ptaMatrix1_zero_zero : ptaMatrix1 0 0 = 0 := rfl
@[simp, grind =] lemma ptaMatrix1_zero_one : ptaMatrix1 0 1 = 1 := by simp [ptaMatrix1_def]
@[simp, grind =] lemma ptaMatrix1_one_zero : ptaMatrix1 1 0 = 1 := by simp [ptaMatrix1_def]
@[simp, grind =] lemma ptaMatrix1_one_one : ptaMatrix1 1 1 = 0 := by simp [ptaMatrix1_def]

@[simp, grind =] lemma ptaMatrix2_zero_zero : ptaMatrix2 0 0 = 1 := rfl
@[simp, grind =] lemma ptaMatrix2_zero_one : ptaMatrix2 0 1 = 0 := by simp [ptaMatrix2_def]
@[simp, grind =] lemma ptaMatrix2_one_zero : ptaMatrix2 1 0 = 0 := by simp [ptaMatrix2_def]
@[simp, grind =] lemma ptaMatrix2_one_one : ptaMatrix2 1 1 = 1 := rfl

@[simp, grind =] lemma ptaMatrix3_zero_zero : ptaMatrix3 0 0 = 0 := rfl
@[simp, grind =] lemma ptaMatrix3_zero_one : ptaMatrix3 0 1 = 1 := by simp [ptaMatrix3_def]
@[simp, grind =] lemma ptaMatrix3_one_zero : ptaMatrix3 1 0 = 0 := rfl
@[simp, grind =] lemma ptaMatrix3_one_one : ptaMatrix3 1 1 = 1 := by simp [ptaMatrix3_def]

/-- The matrix `ptaMatrix2` is the `2 × 2` identity matrix `1`. -/
@[grind =] theorem ptaMatrix2_eq_one : ptaMatrix2 = 1 := by
  apply matrix_fin2_ext <;> simp

@[simp, grind =] lemma ptaMatrix2_mul (M : Matrix (Fin 2) (Fin 2) ℝ) : ptaMatrix2 * M = M := by
  rw [ptaMatrix2_eq_one, one_mul]

@[simp, grind =] lemma mul_ptaMatrix2 (M : Matrix (Fin 2) (Fin 2) ℝ) : M * ptaMatrix2 = M := by
  rw [ptaMatrix2_eq_one, mul_one]

@[simp, grind =] lemma ptaMatrix0_mul_ptaMatrix0 : ptaMatrix0 * ptaMatrix0 = ptaMatrix0 := by
  apply matrix_fin2_mul_eq <;> simp

/-- Idempotence `ptaMatrix0 ^ 2 = ptaMatrix0`. -/
@[simp, grind =] theorem ptaMatrix0_sq : ptaMatrix0 ^ 2 = ptaMatrix0 := by
  rw [sq, ptaMatrix0_mul_ptaMatrix0]

/-- Product identity `ptaMatrix0 * ptaMatrix1 = ptaMatrix3`. -/
@[simp, grind =] theorem ptaMatrix0_mul_ptaMatrix1 : ptaMatrix0 * ptaMatrix1 = ptaMatrix3 := by
  apply matrix_fin2_mul_eq <;> simp

/-- Product identity `ptaMatrix0 * ptaMatrix3 = ptaMatrix3`. -/
@[simp, grind =] theorem ptaMatrix0_mul_ptaMatrix3 : ptaMatrix0 * ptaMatrix3 = ptaMatrix3 := by
  apply matrix_fin2_mul_eq <;> simp

/-- Product identity `ptaMatrix1 * ptaMatrix0 = ptaMatrix0`. -/
@[simp, grind =] theorem ptaMatrix1_mul_ptaMatrix0 : ptaMatrix1 * ptaMatrix0 = ptaMatrix0 := by
  apply matrix_fin2_mul_eq <;> simp

@[simp, grind =] lemma ptaMatrix1_mul_ptaMatrix1 : ptaMatrix1 * ptaMatrix1 = ptaMatrix2 := by
  apply matrix_fin2_mul_eq <;> simp

/-- Involution identity `ptaMatrix1 ^ 2 = ptaMatrix2`. -/
@[simp, grind =] theorem ptaMatrix1_sq : ptaMatrix1 ^ 2 = ptaMatrix2 := by
  rw [sq, ptaMatrix1_mul_ptaMatrix1]

/-- Product identity `ptaMatrix1 * ptaMatrix3 = ptaMatrix3`. -/
@[simp, grind =] theorem ptaMatrix1_mul_ptaMatrix3 : ptaMatrix1 * ptaMatrix3 = ptaMatrix3 := by
  apply matrix_fin2_mul_eq <;> simp

/-- Product identity `ptaMatrix3 * ptaMatrix0 = ptaMatrix0`. -/
@[simp, grind =] theorem ptaMatrix3_mul_ptaMatrix0 : ptaMatrix3 * ptaMatrix0 = ptaMatrix0 := by
  apply matrix_fin2_mul_eq <;> simp

/-- Product identity `ptaMatrix3 * ptaMatrix1 = ptaMatrix0`. -/
@[simp, grind =] theorem ptaMatrix3_mul_ptaMatrix1 : ptaMatrix3 * ptaMatrix1 = ptaMatrix0 := by
  apply matrix_fin2_mul_eq <;> simp

@[simp, grind =] lemma ptaMatrix3_mul_ptaMatrix3 : ptaMatrix3 * ptaMatrix3 = ptaMatrix3 := by
  apply matrix_fin2_mul_eq <;> simp

/-- Idempotence `ptaMatrix3 ^ 2 = ptaMatrix3`. -/
@[simp, grind =] theorem ptaMatrix3_sq : ptaMatrix3 ^ 2 = ptaMatrix3 := by
  rw [sq, ptaMatrix3_mul_ptaMatrix3]

private lemma ptaMatrix0_ne_ptaMatrix1 : ptaMatrix0 ≠ ptaMatrix1 := fun h ↦ by
  have h00 := congrFun (congrFun h 0) 0; norm_num at h00

private lemma ptaMatrix0_ne_ptaMatrix3 : ptaMatrix0 ≠ ptaMatrix3 := fun h ↦ by
  have h00 := congrFun (congrFun h 0) 0; norm_num at h00

private lemma ptaMatrix1_ne_ptaMatrix2 : ptaMatrix1 ≠ ptaMatrix2 := fun h ↦ by
  have h00 := congrFun (congrFun h 0) 0; norm_num at h00

private lemma ptaMatrix2_ne_ptaMatrix3 : ptaMatrix2 ≠ ptaMatrix3 := fun h ↦ by
  have h00 := congrFun (congrFun h 0) 0; norm_num at h00

/-- Carrier set `{ptaMatrix0, ptaMatrix1, ptaMatrix2, ptaMatrix3}` of the four-element transition
matrix semigroup. -/
noncomputable def ptaMatrixSet : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {ptaMatrix0, ptaMatrix1, ptaMatrix2, ptaMatrix3}

lemma ptaMatrixSet_def :
    ptaMatrixSet = {ptaMatrix0, ptaMatrix1, ptaMatrix2, ptaMatrix3} := rfl

@[simp, grind =] lemma mem_ptaMatrixSet_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    M ∈ ptaMatrixSet ↔
      M = ptaMatrix0 ∨ M = ptaMatrix1 ∨ M = ptaMatrix2 ∨ M = ptaMatrix3 := by
  simp [ptaMatrixSet_def]

lemma ptaMatrix0_mem_ptaMatrixSet : ptaMatrix0 ∈ ptaMatrixSet := by simp
lemma ptaMatrix1_mem_ptaMatrixSet : ptaMatrix1 ∈ ptaMatrixSet := by simp
lemma ptaMatrix2_mem_ptaMatrixSet : ptaMatrix2 ∈ ptaMatrixSet := by simp
lemma ptaMatrix3_mem_ptaMatrixSet : ptaMatrix3 ∈ ptaMatrixSet := by simp

/-- The `2 × 2` identity matrix belongs to `ptaMatrixSet`. -/
theorem one_mem_ptaMatrixSet : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ ptaMatrixSet := by
  rw [← ptaMatrix2_eq_one]
  exact ptaMatrix2_mem_ptaMatrixSet

/-- Multiplicative closure of `ptaMatrixSet`. -/
theorem mul_mem_ptaMatrixSet {M N : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ ptaMatrixSet) (hN : N ∈ ptaMatrixSet) :
    M * N ∈ ptaMatrixSet := by
  rw [mem_ptaMatrixSet_iff] at hM hN ⊢
  rcases hM with rfl | rfl | rfl | rfl <;>
    rcases hN with rfl | rfl | rfl | rfl <;> simp

/-- Four-element multiplicative submonoid of `Matrix (Fin 2) (Fin 2) ℝ` with carrier
`ptaMatrixSet`. -/
noncomputable def ptaMatrixSubmonoid : Submonoid (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := ptaMatrixSet
  one_mem' := one_mem_ptaMatrixSet
  mul_mem' := mul_mem_ptaMatrixSet

lemma ptaMatrixSubmonoid_def :
    ptaMatrixSubmonoid =
      ⟨⟨ptaMatrixSet, mul_mem_ptaMatrixSet⟩, one_mem_ptaMatrixSet⟩ := rfl

@[simp, grind =] lemma coe_ptaMatrixSubmonoid :
    (ptaMatrixSubmonoid : Set (Matrix (Fin 2) (Fin 2) ℝ)) = ptaMatrixSet := rfl

@[simp, grind =] lemma mem_ptaMatrixSubmonoid_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    M ∈ ptaMatrixSubmonoid ↔
      M = ptaMatrix0 ∨ M = ptaMatrix1 ∨ M = ptaMatrix2 ∨ M = ptaMatrix3 := by
  change M ∈ ptaMatrixSet ↔ _
  exact mem_ptaMatrixSet_iff

/-- Right-absorption of `ptaMatrixSet` by `ptaMatrix0`: every `M ∈ ptaMatrixSet` satisfies
`M * ptaMatrix0 = ptaMatrix0`. -/
theorem mul_ptaMatrix0_of_mem {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ ptaMatrixSet) :
    M * ptaMatrix0 = ptaMatrix0 := by
  rw [mem_ptaMatrixSet_iff] at hM
  rcases hM with rfl | rfl | rfl | rfl <;> simp

/-- Target subset `{ptaMatrix1, ptaMatrix0 * ptaMatrix1}` governing indicator contributions from
clean items in the explicit cost decomposition. -/
noncomputable def ptaTargetMatrices : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {ptaMatrix1, ptaMatrix0 * ptaMatrix1}

lemma ptaTargetMatrices_def :
    ptaTargetMatrices = {ptaMatrix1, ptaMatrix0 * ptaMatrix1} := rfl

/-- Evaluation of `ptaTargetMatrices` as `{ptaMatrix1, ptaMatrix3}`. -/
theorem ptaTargetMatrices_eq : ptaTargetMatrices = {ptaMatrix1, ptaMatrix3} := by
  rw [ptaTargetMatrices_def, ptaMatrix0_mul_ptaMatrix1]

@[simp, grind =] lemma mem_ptaTargetMatrices_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    M ∈ ptaTargetMatrices ↔ M = ptaMatrix1 ∨ M = ptaMatrix3 := by
  simp [ptaTargetMatrices_eq]

/-- For every `M ∈ ptaMatrixSet`, right-multiplying by `ptaMatrix1` lands in
`{ptaMatrix0, ptaMatrix2}` if and only if `M ∈ ptaTargetMatrices`. -/
theorem mul_ptaMatrix1_mem_zero_two_iff :
    ∀ M ∈ ptaMatrixSet,
      M * ptaMatrix1 ∈ ({ptaMatrix0, ptaMatrix2} : Set (Matrix (Fin 2) (Fin 2) ℝ)) ↔
        M ∈ ptaTargetMatrices := by
  intro M hM
  rw [mem_ptaMatrixSet_iff] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · simp [ptaMatrix0_ne_ptaMatrix3.symm, ptaMatrix2_ne_ptaMatrix3.symm, ptaMatrix0_ne_ptaMatrix1,
      ptaMatrix0_ne_ptaMatrix3]
  · simp
  · simp [ptaMatrix0_ne_ptaMatrix1.symm, ptaMatrix1_ne_ptaMatrix2, ptaMatrix1_ne_ptaMatrix2.symm,
      ptaMatrix2_ne_ptaMatrix3]
  · simp

end TransitionMatrices

/-! ### Step Matrices and Descending Matrix Products -/

section StepMatrixProduct

variable {Ω : Type*}

/-- Random `2 × 2` step matrix `[[X k ω, 1 - X k ω], [1, 0]]` governing the linear recurrence of
the Pairwise Testing Algorithm cost vector at index `k`. -/
noncomputable def ptaStepMatrix (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then X k ω else 1 - X k ω)
    else (if j = 0 then 1 else 0)

lemma ptaStepMatrix_def (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ptaStepMatrix X k ω =
      Matrix.of (fun (i j : Fin 2) ↦
        if i = 0 then (if j = 0 then X k ω else 1 - X k ω)
        else (if j = 0 then 1 else 0)) := rfl

@[simp, grind =] lemma ptaStepMatrix_zero_zero (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ptaStepMatrix X k ω 0 0 = X k ω := rfl

@[simp, grind =] lemma ptaStepMatrix_zero_one (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ptaStepMatrix X k ω 0 1 = 1 - X k ω := by simp [ptaStepMatrix_def]

@[simp, grind =] lemma ptaStepMatrix_one_zero (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ptaStepMatrix X k ω 1 0 = 1 := by simp [ptaStepMatrix_def]

@[simp, grind =] lemma ptaStepMatrix_one_one (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ptaStepMatrix X k ω 1 1 = 0 := by simp [ptaStepMatrix_def]

/-- Affine decomposition of `ptaStepMatrix X k ω` as a linear combination of `ptaMatrix0` and
`ptaMatrix1`. -/
theorem ptaStepMatrix_eq_add (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ptaStepMatrix X k ω = X k ω • ptaMatrix0 + (1 - X k ω) • ptaMatrix1 := by
  apply matrix_fin2_ext <;> simp

lemma ptaStepMatrix_of_eq_zero {X : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω} (h : X k ω = 0) :
    ptaStepMatrix X k ω = ptaMatrix1 := by
  rw [ptaStepMatrix_eq_add, h, zero_smul, sub_zero, one_smul, zero_add]

lemma ptaStepMatrix_of_eq_one {X : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω} (h : X k ω = 1) :
    ptaStepMatrix X k ω = ptaMatrix0 := by
  rw [ptaStepMatrix_eq_add, h, one_smul, sub_self, zero_smul, add_zero]

/-- Whenever `X k ω ∈ {0, 1}`, the step matrix `ptaStepMatrix X k ω` belongs to `ptaMatrixSet`. -/
theorem ptaStepMatrix_mem_ptaMatrixSet {X : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω}
    (hX : X k ω = 0 ∨ X k ω = 1) :
    ptaStepMatrix X k ω ∈ ptaMatrixSet := by
  rcases hX with h0 | h1
  · rw [ptaStepMatrix_of_eq_zero h0]; exact ptaMatrix1_mem_ptaMatrixSet
  · rw [ptaStepMatrix_of_eq_one h1]; exact ptaMatrix0_mem_ptaMatrixSet

/-- Descending step-matrix product `ptaStepMatrix X n ω * ptaStepMatrix X (n - 1) ω * ⋯ *
ptaStepMatrix X m ω` for `m ≤ n`, equal to `1` when `n < m`. -/
noncomputable def ptaDescMatrixProd (X : ℕ → Ω → ℝ) : ℕ → ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ
  | 0, m, ω => if m = 0 then ptaStepMatrix X 0 ω else 1
  | n + 1, m, ω =>
      if m ≤ n + 1 then ptaStepMatrix X (n + 1) ω * ptaDescMatrixProd X n m ω else 1

lemma ptaDescMatrixProd_def (X : ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    ptaDescMatrixProd X n m ω =
      match n with
      | 0 => if m = 0 then ptaStepMatrix X 0 ω else 1
      | k + 1 =>
          if m ≤ k + 1 then ptaStepMatrix X (k + 1) ω * ptaDescMatrixProd X k m ω else 1 := by
  cases n <;> rfl

lemma ptaDescMatrixProd_zero (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    ptaDescMatrixProd X 0 m ω = if m = 0 then ptaStepMatrix X 0 ω else 1 := rfl

lemma ptaDescMatrixProd_succ (X : ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    ptaDescMatrixProd X (n + 1) m ω =
      if m ≤ n + 1 then ptaStepMatrix X (n + 1) ω * ptaDescMatrixProd X n m ω else 1 := rfl

@[simp, grind =] lemma ptaDescMatrixProd_of_lt (X : ℕ → Ω → ℝ) {n m : ℕ} (h : n < m) (ω : Ω) :
    ptaDescMatrixProd X n m ω = 1 := by
  cases n with
  | zero => rw [ptaDescMatrixProd_zero]; simp [show m ≠ 0 by omega]
  | succ k => rw [ptaDescMatrixProd_succ]; simp [show ¬ m ≤ k + 1 by omega]

@[simp, grind =] lemma ptaDescMatrixProd_self (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ptaDescMatrixProd X n n ω = ptaStepMatrix X n ω := by
  cases n with
  | zero => simp [ptaDescMatrixProd_zero]
  | succ k => simp [ptaDescMatrixProd_succ]

@[simp, grind =] lemma ptaDescMatrixProd_succ_left (X : ℕ → Ω → ℝ) {n m : ℕ}
    (h : m ≤ n + 1) (ω : Ω) :
    ptaDescMatrixProd X (n + 1) m ω =
      ptaStepMatrix X (n + 1) ω * ptaDescMatrixProd X n m ω := by
  simp [ptaDescMatrixProd_succ, h]

/-- Right-factorization of the descending step-matrix product: for `m ≤ n`,
`ptaDescMatrixProd X n (m + 1) ω * ptaStepMatrix X m ω = ptaDescMatrixProd X n m ω`. -/
@[simp, grind =] theorem ptaDescMatrixProd_mul_right (X : ℕ → Ω → ℝ) {n m : ℕ}
    (h : m ≤ n) (ω : Ω) :
    ptaDescMatrixProd X n (m + 1) ω * ptaStepMatrix X m ω = ptaDescMatrixProd X n m ω := by
  induction n with
  | zero =>
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
      simp
  | succ k ih =>
      rcases eq_or_lt_of_le h with rfl | hlt
      · rw [ptaDescMatrixProd_of_lt X (Nat.lt_succ_self (k + 1)) ω, one_mul, ptaDescMatrixProd_self]
      · have hle : m ≤ k := Nat.lt_succ_iff.mp hlt
        rw [ptaDescMatrixProd_succ_left X (Nat.succ_le_succ hle), mul_assoc, ih hle,
          ← ptaDescMatrixProd_succ_left X (Nat.le_succ_of_le hle)]

/-- Whenever every `X k ω` (`k ∈ Finset.Icc m n`) lies in `{0, 1}`, the descending matrix product
`ptaDescMatrixProd X n m ω` belongs to `ptaMatrixSet`. -/
theorem ptaDescMatrixProd_mem_ptaMatrixSet {X : ℕ → Ω → ℝ} {n m : ℕ} {ω : Ω}
    (hX : ∀ k ∈ Finset.Icc m n, X k ω = 0 ∨ X k ω = 1) :
    ptaDescMatrixProd X n m ω ∈ ptaMatrixSet := by
  induction n with
  | zero =>
      rw [ptaDescMatrixProd_zero]
      split_ifs with hm
      · subst hm
        exact ptaStepMatrix_mem_ptaMatrixSet (hX 0 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))
      · exact one_mem_ptaMatrixSet
  | succ k ih =>
      rw [ptaDescMatrixProd_succ]
      split_ifs with hm
      · exact mul_mem_ptaMatrixSet
          (ptaStepMatrix_mem_ptaMatrixSet (hX (k + 1) (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)))
          (ih fun j hj ↦ hX j (Finset.Icc_subset_Icc_right (Nat.le_succ k) hj))
      · exact one_mem_ptaMatrixSet

end StepMatrixProduct

/-! ### Explicit Cost Formula (Deterministic and BTA Almost Everywhere) -/

section ExplicitCostFormula

variable {Ω : Type*}

private noncomputable def ptaStateVec (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then ptaCost X k ω else ptaCost X (k - 1) ω

private noncomputable def ptaStepVec (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then
      if k ≤ 1 then 1 else (1 - X k ω) * (1 + X (k - 1) ω) + 2 * X k ω
    else 0

private lemma ptaStateVec_one (X : ℕ → Ω → ℝ) (ω : Ω) :
    ptaStateVec X 1 ω = ptaStepVec X 1 ω := by
  ext i
  fin_cases i <;> simp [ptaStateVec, ptaStepVec]

private lemma ptaStateVec_succ_succ {X : ℕ → Ω → ℝ} (k : ℕ) {ω : Ω}
    (h1 : X (k + 1) ω = 0 ∨ X (k + 1) ω = 1) (h2 : X (k + 2) ω = 0 ∨ X (k + 2) ω = 1) :
    ptaStateVec X (k + 2) ω =
      ptaStepVec X (k + 2) ω + (ptaStepMatrix X (k + 2) ω).mulVec (ptaStateVec X (k + 1) ω) := by
  ext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp only [ptaStateVec, ↓reduceIte, Pi.add_apply, ptaStepVec,
      show ¬ k + 2 ≤ 1 by omega, show k + 2 - 1 = k + 1 by omega,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      ptaStepMatrix_zero_zero, ptaStepMatrix_zero_one,
      show (1 : Fin 2) ≠ 0 by decide, Nat.add_sub_cancel]
    rw [ptaCost_succ_succ_of_mem_zero_one X k ω h1 h2]
    ring
  · simp [ptaStateVec, ptaStepVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mulVec_sum_fin2 {ι : Type*} (M : Matrix (Fin 2) (Fin 2) ℝ)
    (s : Finset ι) (f : ι → Fin 2 → ℝ) :
    M.mulVec (∑ j ∈ s, f j) = ∑ j ∈ s, M.mulVec (f j) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Finset.sum_apply,
    Finset.mul_sum, Finset.sum_add_distrib]

private lemma ptaStateVec_eq_sum {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hX : ∀ i ∈ Finset.Icc 1 n, X i ω = 0 ∨ X i ω = 1) :
    ptaStateVec X n ω =
      ptaStepVec X n ω +
        ∑ j ∈ Finset.Icc 2 n, (ptaDescMatrixProd X n j ω).mulVec (ptaStepVec X (j - 1) ω) := by
  induction n with
  | zero => omega
  | succ m ih =>
      rcases m with _ | r
      · simp [ptaStateVec_one]
      · have hr1 : X (r + 1) ω = 0 ∨ X (r + 1) ω = 1 :=
          hX (r + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hr2 : X (r + 2) ω = 0 ∨ X (r + 2) ω = 1 :=
          hX (r + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hih := ih (by omega) fun i hi ↦
          hX i (Finset.Icc_subset_Icc_right (by omega) hi)
        rw [ptaStateVec_succ_succ r hr1 hr2, hih, Matrix.mulVec_add, mulVec_sum_fin2]
        have hIcc : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : r + 2 ∉ Finset.Icc 2 (r + 1) := by simp
        rw [hIcc, Finset.sum_insert hnot, ptaDescMatrixProd_self,
          show r + 2 - 1 = r + 1 by omega, add_assoc]
        congr 2
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjle : j ≤ r + 1 + 1 := by rw [Finset.mem_Icc] at hj; omega
        rw [Matrix.mulVec_mulVec, ← ptaDescMatrixProd_succ_left X hjle]
        rfl

private lemma mul_ptaStepMatrix_zero_zero_of_mem {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ ptaMatrixSet) {X : ℕ → Ω → ℝ} {j : ℕ} {ω : Ω}
    (hX : X j ω = 0 ∨ X j ω = 1) :
    (M * ptaStepMatrix X j ω) 0 0 =
      X j ω + (1 - X j ω) * ptaTargetMatrices.indicator 1 M := by
  rcases hX with h0 | h1
  · rw [ptaStepMatrix_of_eq_zero h0, h0, zero_add, sub_zero, one_mul]
    rw [mem_ptaMatrixSet_iff] at hM
    rcases hM with rfl | rfl | rfl | rfl
    · rw [ptaMatrix0_mul_ptaMatrix1, ptaMatrix3_zero_zero, Set.indicator_of_notMem]
      simp [ptaMatrix0_ne_ptaMatrix1, ptaMatrix0_ne_ptaMatrix3]
    · rw [ptaMatrix1_mul_ptaMatrix1, ptaMatrix2_zero_zero, Set.indicator_of_mem] <;> simp
    · rw [ptaMatrix2_mul, ptaMatrix1_zero_zero, Set.indicator_of_notMem]
      simp [ptaMatrix1_ne_ptaMatrix2.symm, ptaMatrix2_ne_ptaMatrix3]
    · rw [ptaMatrix3_mul_ptaMatrix1, ptaMatrix0_zero_zero, Set.indicator_of_mem] <;> simp
  · rw [ptaStepMatrix_of_eq_one h1, mul_ptaMatrix0_of_mem hM, ptaMatrix0_zero_zero,
      h1, sub_self, zero_mul, add_zero]

/-- Deterministic explicit representation of `ptaCost X n ω` for `4 ≤ n` whenever every item
indicator `X i ω` (`1 ≤ i ≤ n`) takes values in `{0, 1}`, with clean-item indicator coefficient
`1 - X j ω`. -/
theorem ptaCost_explicit_of_mem_zero_one {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 4 ≤ n) {ω : Ω}
    (hX : ∀ i ∈ Finset.Icc 1 n, X i ω = 0 ∨ X i ω = 1) :
    ptaCost X n ω =
      1 + X n ω * ((1 - X (n - 1) ω) * X (n - 2) ω + 2) + X (n - 1) ω +
        (∑ j ∈ Finset.Icc 3 (n - 1),
          ((1 - X (j - 1) ω) * X (j - 2) ω + X (j - 1) ω + 1) *
            (X j ω + (1 - X j ω) *
              ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X n (j + 1) ω))) +
        X 2 ω + (1 - X 2 ω) * ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X n 3 ω) := by
  have hvec := congrFun (ptaStateVec_eq_sum (by omega : 1 ≤ n) hX) 0
  simp only [ptaStateVec, ↓reduceIte, Pi.add_apply, Finset.sum_apply] at hvec
  have hmul0 : ∀ j : ℕ,
      ((ptaDescMatrixProd X n j ω).mulVec (ptaStepVec X (j - 1) ω)) 0 =
        ptaDescMatrixProd X n j ω 0 0 * ptaStepVec X (j - 1) ω 0 := fun j ↦ by
    simp [Matrix.mulVec, dotProduct, ptaStepVec]
  simp_rw [hmul0] at hvec
  have hsplit1 : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsplit2 : Finset.Icc 2 (n - 1) = insert 2 (Finset.Icc 3 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit1, Finset.sum_insert (by simp; omega), hsplit2, Finset.sum_insert (by simp)] at hvec
  have htop :
      ptaStepVec X n ω 0 + ptaDescMatrixProd X n n ω 0 0 * ptaStepVec X (n - 1) ω 0 =
        1 + X n ω * ((1 - X (n - 1) ω) * X (n - 2) ω + 2) + X (n - 1) ω := by
    simp only [ptaStepVec, ↓reduceIte, show ¬ n ≤ 1 by omega, show ¬ n - 1 ≤ 1 by omega,
      show n - 1 - 1 = n - 2 by omega, ptaDescMatrixProd_self, ptaStepMatrix_zero_zero]
    ring
  have hbot :
      ptaDescMatrixProd X n 2 ω 0 0 * ptaStepVec X (2 - 1) ω 0 =
        X 2 ω + (1 - X 2 ω) * ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X n 3 ω) := by
    have hM3 : ptaDescMatrixProd X n 3 ω ∈ ptaMatrixSet :=
      ptaDescMatrixProd_mem_ptaMatrixSet fun k hk ↦
        hX k (Finset.Icc_subset_Icc (by omega) le_rfl hk)
    have hX2 : X 2 ω = 0 ∨ X 2 ω = 1 := hX 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show (2 - 1 : ℕ) = 1 from rfl, show ptaStepVec X 1 ω 0 = 1 by simp [ptaStepVec], mul_one,
      ← ptaDescMatrixProd_mul_right X (by omega : 2 ≤ n) ω,
      mul_ptaStepMatrix_zero_zero_of_mem hM3 hX2]
  have hmid :
      ∑ j ∈ Finset.Icc 3 (n - 1),
          ptaDescMatrixProd X n j ω 0 0 * ptaStepVec X (j - 1) ω 0 =
        ∑ j ∈ Finset.Icc 3 (n - 1),
          ((1 - X (j - 1) ω) * X (j - 2) ω + X (j - 1) ω + 1) *
            (X j ω + (1 - X j ω) *
              ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X n (j + 1) ω)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hMj : ptaDescMatrixProd X n (j + 1) ω ∈ ptaMatrixSet :=
      ptaDescMatrixProd_mem_ptaMatrixSet fun k hk ↦
        hX k (Finset.Icc_subset_Icc (by omega) le_rfl hk)
    have hXj : X j ω = 0 ∨ X j ω = 1 := hX j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hstepj : ptaStepVec X (j - 1) ω 0 =
        (1 - X (j - 1) ω) * X (j - 2) ω + X (j - 1) ω + 1 := by
      simp only [ptaStepVec, ↓reduceIte, show ¬ j - 1 ≤ 1 by omega,
        show j - 1 - 1 = j - 2 by omega]
      ring
    rw [← ptaDescMatrixProd_mul_right X (by omega : j ≤ n) ω,
      mul_ptaStepMatrix_zero_zero_of_mem hMj hXj, hstepj, mul_comm]
  rw [← add_assoc, htop, hbot, hmid] at hvec
  linarith

section BernoulliExplicitFormula

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- Almost-everywhere explicit representation of `ptaCost X n` for `4 ≤ n` whenever every item
indicator `X i` (`1 ≤ i ≤ n`) has Bernoulli law `Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩)`, requiring no
ambient measurability assumption on `X i`. -/
theorem ptaCost_explicit_ae {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 4 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) :
    ∀ᵐ ω ∂P,
      ptaCost X n ω =
        1 + X n ω * ((1 - X (n - 1) ω) * X (n - 2) ω + 2) + X (n - 1) ω +
          (∑ j ∈ Finset.Icc 3 (n - 1),
            ((1 - X (j - 1) ω) * X (j - 2) ω + X (j - 1) ω + 1) *
              (X j ω + (1 - X j ω) *
                ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X n (j + 1) ω))) +
          X 2 ω + (1 - X 2 ω) * ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X n 3 ω) := by
  have hX_ae : ∀ᵐ ω ∂P, ∀ i ∈ Finset.Icc 1 n, X i ω = 0 ∨ X i ω = 1 := by
    rw [Finset.eventually_all]
    exact fun i hi ↦ ae_zero_or_one_of_hasLaw_bernoulli (hX_law i hi)
  filter_upwards [hX_ae] with ω hω
  exact ptaCost_explicit_of_mem_zero_one hn hω

/-- Complete almost-everywhere explicit decomposition of `ptaCost X 2`, `ptaCost X 3`, and
`ptaCost X n` (`4 ≤ n`) for any sequence of `Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩)` item indicators
indexed by `1 ≤ i`. -/
theorem ptaCost_two_three_explicit_ae {X : ℕ → Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX_law : ∀ i : ℕ, 1 ≤ i → HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) :
    (∀ᵐ ω ∂P, ptaCost X 2 ω = 3 * X 2 ω + (1 - X 2 ω) * (1 + X 1 ω)) ∧
      (∀ᵐ ω ∂P, ptaCost X 3 ω = 2 + (1 - X 3 ω) * X 2 ω + X 3 ω * ptaCost X 2 ω) ∧
      ∀ n : ℕ, 4 ≤ n → ∀ᵐ ω ∂P,
        ptaCost X n ω =
          1 + X n ω * ((1 - X (n - 1) ω) * X (n - 2) ω + 2) + X (n - 1) ω +
            (∑ j ∈ Finset.Icc 3 (n - 1),
              ((1 - X (j - 1) ω) * X (j - 2) ω + X (j - 1) ω + 1) *
                (X j ω + (1 - X j ω) *
                  ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X n (j + 1) ω))) +
            X 2 ω + (1 - X 2 ω) * ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X n 3 ω) :=
  ⟨ptaCost_two_ae hp0 hp1 (hX_law 1 le_rfl) (hX_law 2 (by omega)),
    ptaCost_three_ae hp0 hp1 (hX_law 2 (by omega)) (hX_law 3 (by omega)),
    fun _ hn ↦ ptaCost_explicit_ae hn hp0 hp1 fun i hi ↦ hX_law i (Finset.mem_Icc.mp hi).1⟩

end BernoulliExplicitFormula

/-- Explicit instantiation of the almost-everywhere `ptaCost` representation on the canonical
Bernoulli product probability space
`Measure.pi (fun _ : ↥(Finset.Icc 1 n) ↦ Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩))` for every `4 ≤ n` and
`p ∈ [0, 1]`. -/
theorem ptaCost_explicit_bernoulliPi_ae {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let X : ℕ → (↥(Finset.Icc 1 n) → ℝ) → ℝ :=
      fun i ω ↦ if hi : i ∈ Finset.Icc 1 n then ω ⟨i, hi⟩ else 0
    ∀ᵐ ω ∂(Measure.pi fun _ : ↥(Finset.Icc 1 n) ↦ Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩)),
      ptaCost X n ω =
        1 + X n ω * ((1 - X (n - 1) ω) * X (n - 2) ω + 2) + X (n - 1) ω +
          (∑ j ∈ Finset.Icc 3 (n - 1),
            ((1 - X (j - 1) ω) * X (j - 2) ω + X (j - 1) ω + 1) *
              (X j ω + (1 - X j ω) *
                ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X n (j + 1) ω))) +
          X 2 ω + (1 - X 2 ω) * ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X n 3 ω) := by
  intro X
  refine ptaCost_explicit_ae hn hp0 hp1 fun i hi ↦ ?_
  have heq : X i = fun ω : ↥(Finset.Icc 1 n) → ℝ ↦ ω ⟨i, hi⟩ := by
    ext ω; dsimp only [X]; simp only [hi, ↓reduceDIte]
  rw [heq]
  exact hasLaw_coord_bernoulliPi (Finset.Icc 1 n) hp0 hp1 ⟨i, hi⟩

end ExplicitCostFormula

/-! ### Counterexamples to the Uncorrected Indicator Coefficient `1 - X_{j-1}` -/

section LiteralFormulaCounterexample

private lemma ptaCost_four_ne_literal_of_pattern {Ω : Type*} {X : ℕ → Ω → ℝ} {ω : Ω}
    (h1 : X 1 ω = 0) (h2 : X 2 ω = 0) (h3 : X 3 ω = 1) (h4 : X 4 ω = 0) :
    ptaCost X 4 ω ≠
      1 + X 4 ω * ((1 - X 3 ω) * X 2 ω + 2) + X 3 ω +
        (∑ j ∈ Finset.Icc 3 3,
          ((1 - X (j - 1) ω) * X (j - 2) ω + X (j - 1) ω + 1) *
            (X j ω + (1 - X (j - 1) ω) *
              ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X 4 (j + 1) ω))) +
        X 2 ω + (1 - X 2 ω) * ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X 4 3 ω) := by
  have hcost2 : ptaCost X 2 ω = 1 := by
    rw [ptaCost_two_of_mem_zero_one X ω (Or.inl h1) (Or.inl h2), h1, h2]
    ring
  have hcost3 : ptaCost X 3 ω = 3 := by
    rw [ptaCost_three_of_mem_zero_one X ω (Or.inl h2) (Or.inr h3), h2, h3, hcost2]
    ring
  have hcost4 : ptaCost X 4 ω = 3 := by
    rw [ptaCost_succ_succ_of_mem_zero_one X 2 ω (Or.inr h3) (Or.inl h4), h3, h4, hcost2, hcost3]
    ring
  have hB4 : ptaDescMatrixProd X 4 4 ω = ptaMatrix1 := by
    rw [ptaDescMatrixProd_self, ptaStepMatrix_of_eq_zero h4]
  have hB43 : ptaDescMatrixProd X 4 3 ω = ptaMatrix0 := by
    rw [ptaDescMatrixProd_succ_left X (by decide : 3 ≤ 3 + 1), ptaDescMatrixProd_self,
      ptaStepMatrix_of_eq_zero h4, ptaStepMatrix_of_eq_one h3, ptaMatrix1_mul_ptaMatrix0]
  have hind4 : ptaTargetMatrices.indicator (1 : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (ptaDescMatrixProd X 4 4 ω) = 1 := by
    rw [hB4, Set.indicator_of_mem (by simp)]; rfl
  have hind43 : ptaTargetMatrices.indicator (1 : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (ptaDescMatrixProd X 4 3 ω) = 0 := by
    rw [hB43, Set.indicator_of_notMem]
    simp [ptaMatrix0_ne_ptaMatrix1, ptaMatrix0_ne_ptaMatrix3]
  rw [hcost4, Finset.Icc_self, Finset.sum_singleton, show (3 - 1 : ℕ) = 2 from rfl,
    show (3 - 2 : ℕ) = 1 from rfl, hind4, hind43, h1, h2, h3, h4]
  norm_num

/-- Deterministic counterexample at `n = 4` (`(X_1, X_2, X_3, X_4) = (0, 0, 1, 0)`): every
`X i ()` (`1 ≤ i ≤ 4`) lies in `{0, 1}`, yet `ptaCost X 4 ()` (`= 3`) differs from the formula
using `1 - X (j - 1) ()` in place of `1 - X j ()` as the clean-item indicator coefficient (`= 4`).
-/
theorem proposition2_1_literal_formula_false :
    ∃ X : ℕ → Unit → ℝ,
      (∀ i ∈ Finset.Icc 1 4, X i () = 0 ∨ X i () = 1) ∧
        ptaCost X 4 () ≠
          1 + X 4 () * ((1 - X 3 ()) * X 2 () + 2) + X 3 () +
            (∑ j ∈ Finset.Icc 3 3,
              ((1 - X (j - 1) ()) * X (j - 2) () + X (j - 1) () + 1) *
                (X j () + (1 - X (j - 1) ()) *
                  ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X 4 (j + 1) ()))) +
            X 2 () +
            (1 - X 2 ()) * ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X 4 3 ()) := by
  refine ⟨fun i _ ↦ if i = 3 then 1 else 0, fun i _ ↦ ?_, ?_⟩
  · by_cases hi : i = 3 <;> simp [hi]
  · exact ptaCost_four_ne_literal_of_pattern (by simp) (by simp) (by simp) (by simp)

/-- On any probability space and for every `p ∈ (0, 1)`, mutually independent
`Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)` item indicators `X 1, X 2, X 3, X 4` never satisfy the
uncorrected `n = 4` formula with indicator coefficient `1 - X (j - 1) ω` almost everywhere,
because the configuration `(0, 0, 1, 0)` occurs with strictly positive probability `p * (1 - p)^3`.
-/
theorem not_ae_ptaCost_four_eq_literal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 4) ↦ X i.1) P)
    (hX_law : ∀ i ∈ Finset.Icc 1 4, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩) P) :
    ¬ (∀ᵐ ω ∂P,
        ptaCost X 4 ω =
          1 + X 4 ω * ((1 - X 3 ω) * X 2 ω + 2) + X 3 ω +
            (∑ j ∈ Finset.Icc 3 3,
              ((1 - X (j - 1) ω) * X (j - 2) ω + X (j - 1) ω + 1) *
                (X j ω + (1 - X (j - 1) ω) *
                  ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X 4 (j + 1) ω))) +
            X 2 ω +
            (1 - X 2 ω) * ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X 4 3 ω)) := by
  intro hae
  let U : Finset ℕ := Finset.Icc 1 4
  let w : U → Bool := fun i ↦ decide (i.1 = 3)
  let E : Set Ω := {ω | (fun i : U ↦ decide (X i.1 ω = 1)) = w}
  have hpos_wt : 0 < binomCostWeight U p w := by
    rw [binomCostWeight_def]
    exact Finset.prod_pos fun i _ ↦ by cases w i <;> simp <;> linarith
  have hprob : P.real E = binomCostWeight U p w :=
    measureReal_decide_eq_binomCostWeight hp0.le hp1.le hX_indep (fun i ↦ hX_law i.1 i.2) w
  have hX01 : ∀ᵐ ω ∂P, ∀ i ∈ U, X i ω = 0 ∨ X i ω = 1 := by
    rw [Finset.eventually_all]
    exact fun i hi ↦ ae_zero_or_one_of_hasLaw_bernoulli (hX_law i hi)
  have hgood := hX01.and hae
  rw [ae_iff] at hgood
  have hsub : E ⊆ {ω | ¬ ((∀ i ∈ U, X i ω = 0 ∨ X i ω = 1) ∧
      ptaCost X 4 ω =
        1 + X 4 ω * ((1 - X 3 ω) * X 2 ω + 2) + X 3 ω +
          (∑ j ∈ Finset.Icc 3 3,
            ((1 - X (j - 1) ω) * X (j - 2) ω + X (j - 1) ω + 1) *
              (X j ω + (1 - X (j - 1) ω) *
                ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X 4 (j + 1) ω))) +
          X 2 ω +
          (1 - X 2 ω) * ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X 4 3 ω))} := by
    intro ω hE ⟨h01, heq⟩
    have hw_at : ∀ (k : ℕ) (hk : k ∈ U), decide (X k ω = 1) = decide (k = 3) := fun k hk ↦
      congrFun hE ⟨k, hk⟩
    have h1 : X 1 ω = 0 := by
      have hd := hw_at 1 (by decide)
      rcases h01 1 (by decide) with h | h <;> simp [h] at hd ⊢
    have h2 : X 2 ω = 0 := by
      have hd := hw_at 2 (by decide)
      rcases h01 2 (by decide) with h | h <;> simp [h] at hd ⊢
    have h3 : X 3 ω = 1 := of_decide_eq_true (by simpa using hw_at 3 (by decide))
    have h4 : X 4 ω = 0 := by
      have hd := hw_at 4 (by decide)
      rcases h01 4 (by decide) with h | h <;> simp [h] at hd ⊢
    exact ptaCost_four_ne_literal_of_pattern h1 h2 h3 h4 heq
  have hPE_zero : P E = 0 := measure_mono_null hsub hgood
  have hreal_zero : P.real E = 0 := by simp [measureReal_def, hPE_zero]
  linarith

/-- Explicit witness on the canonical Bernoulli product probability space
`Measure.pi (fun _ : ↥(Finset.Icc 1 4) ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩))` showing that for
every `p ∈ (0, 1)`, the `n = 4` formula with indicator coefficient `1 - X (j - 1) ω` fails with
strictly positive probability. -/
theorem proposition2_1_bta_literal_formula_false {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let X : ℕ → (↥(Finset.Icc 1 4) → ℝ) → ℝ :=
      fun i ω ↦ if hi : i ∈ Finset.Icc 1 4 then ω ⟨i, hi⟩ else 0
    ¬ ∀ᵐ ω ∂(Measure.pi fun _ : ↥(Finset.Icc 1 4) ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)),
        ptaCost X 4 ω =
          1 + X 4 ω * ((1 - X 3 ω) * X 2 ω + 2) + X 3 ω +
            (∑ j ∈ Finset.Icc 3 3,
              ((1 - X (j - 1) ω) * X (j - 2) ω + X (j - 1) ω + 1) *
                (X j ω + (1 - X (j - 1) ω) *
                  ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X 4 (j + 1) ω))) +
            X 2 ω +
            (1 - X 2 ω) * ptaTargetMatrices.indicator 1 (ptaDescMatrixProd X 4 3 ω) := by
  intro X
  have hindep :
      iIndepFun (fun i : ↥(Finset.Icc 1 4) ↦ X i.1)
        (Measure.pi fun _ : ↥(Finset.Icc 1 4) ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) := by
    have heq : (fun i : ↥(Finset.Icc 1 4) ↦ X i.1) =
        fun (i : ↥(Finset.Icc 1 4)) (ω : ↥(Finset.Icc 1 4) → ℝ) ↦ ω i := by
      ext i ω; dsimp only [X]; simp only [i.2, ↓reduceDIte]
    rw [heq]
    exact iIndepFun_coord_bernoulliPi (Finset.Icc 1 4) hp0.le hp1.le
  have hlaw :
      ∀ i ∈ Finset.Icc 1 4,
        HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)
          (Measure.pi fun _ : ↥(Finset.Icc 1 4) ↦ Ber((1 : ℝ), 0, ⟨p, hp0.le, hp1.le⟩)) := by
    intro i hi
    have heq : X i = fun ω : ↥(Finset.Icc 1 4) → ℝ ↦ ω ⟨i, hi⟩ := by
      ext ω; dsimp only [X]; simp only [hi, ↓reduceDIte]
    rw [heq]
    exact hasLaw_coord_bernoulliPi (Finset.Icc 1 4) hp0.le hp1.le ⟨i, hi⟩
  exact not_ae_ptaCost_four_eq_literal hp0 hp1 hindep hlaw

end LiteralFormulaCounterexample

end Papers.arxiv_2207_10331
