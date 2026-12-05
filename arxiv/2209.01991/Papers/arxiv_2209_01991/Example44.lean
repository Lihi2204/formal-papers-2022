module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Michael Engel, Sergei Sergeev,
   "Bounding the row sum arithmetic mean by Perron roots of row-permuted matrices",
   arXiv:2209.01991 (v1), https://arxiv.org/abs/2209.01991, DOI:
   https://doi.org/10.1016/j.laa.2023.05.014. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01991.IterativeSteps

/-!
# Verified `5 × 5` Benchmark Trace, Perron-Root Enclosure, and Optimality (Example 4.4)

Verified two-step execution trace of Algorithm 1 (`Q = 1 ↦ example44Perm ↦ example44Perm`),
Collatz–Wielandt Perron-root enclosure, Perron eigenvector strict monotonicity, and global
Perron-root optimality over `Papers.arxiv_2209_01991.rowPermutedSet` for the `5 × 5` strictly
positive benchmark matrix of Section 4, Example 4.4.

## Main declarations

* `Papers.arxiv_2209_01991.example44Matrix`, `Papers.arxiv_2209_01991.example44Matrix_def`,
  `Papers.arxiv_2209_01991.example44Perm`, `Papers.arxiv_2209_01991.example44Perm_def`,
  `Papers.arxiv_2209_01991.example44Output`, `Papers.arxiv_2209_01991.example44Output_def`.
* `Papers.arxiv_2209_01991.example44Matrix_pos`,
  `Papers.arxiv_2209_01991.example44Matrix_isFullyIndecomposable`,
  `Papers.arxiv_2209_01991.rowSortAsc_example44Matrix`,
  `Papers.arxiv_2209_01991.sum_sq_rowSortAsc_example44Matrix`,
  `Papers.arxiv_2209_01991.sum_col_rowSortAsc_example44Matrix`,
  `Papers.arxiv_2209_01991.not_monotone_norm_rowSortAsc_example44Matrix`.
* `Papers.arxiv_2209_01991.example44Perm_isPermutationMatrix`,
  `Papers.arxiv_2209_01991.isPermutationMatrix_and_monotone_norm_example44Matrix_iff`,
  `Papers.arxiv_2209_01991.rowSortAsc_example44Matrix_mul_example44Perm`,
  `Papers.arxiv_2209_01991.example44Output_mem_rowPermutedSet`.
* `Papers.arxiv_2209_01991.perronRoot_example44Output_bounds`,
  `Papers.arxiv_2209_01991.strictMono_of_isPerronEigenvector_example44Perm_mul_rowSortAsc`,
  `Papers.arxiv_2209_01991.perronRoot_example44Output_eq_sSup_rowPermutedSet`,
  `Papers.arxiv_2209_01991.isMaxIterStep_example44Matrix_from_one`,
  `Papers.arxiv_2209_01991.isMaxIterStep_example44Matrix_halts_immediately`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.01991v1`), Section 4,
Example 4.4 (lines 1112–1193).

## Formalization Notes

Documents Erratum 3 in `main.tex` (line 1124): line 1124 lists
`11, 12, 18, 27, 31` as the Euclidean norms of the row sums of `C₀ = rowSortAsc example44Matrix`
and initializes `Q = I`; in fact `![11, 12, 18, 27, 31]` are the column sums of `C₀`
(`Papers.arxiv_2209_01991.sum_col_rowSortAsc_example44Matrix`), whereas its squared Euclidean row
norms are `![62, 86, 117, 134, 74]`
(`Papers.arxiv_2209_01991.sum_sq_rowSortAsc_example44Matrix`, not monotone), and
`Papers.arxiv_2209_01991.example44Perm` is the unique permutation matrix sorting the Euclidean row
norms of `Q * C₀` in ascending order, producing `Papers.arxiv_2209_01991.example44Output`.
-/

public section

namespace Papers.arxiv_2209_01991

open Matrix
open scoped Matrix

/-! ### 1. Private permutation and row-sorting helpers -/

section Helpers

private theorem permMatrix_mul_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (σ.permMatrix ℝ * M) i j = M (σ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro k _ hk
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hk.symm]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

private theorem permMatrix_mulVec_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) (i : Fin n) :
    (σ.permMatrix ℝ *ᵥ x) i = x (σ i) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (σ i)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro k _ hk
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hk.symm]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

private theorem mul_permMatrix_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (M * σ.permMatrix ℝ) i j = M i (σ⁻¹ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ j)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro k _ hk
    have hne : σ k ≠ j := fun h ↦ hk (by simp [← h])
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
  · intro hj
    exact absurd (Finset.mem_univ _) hj

private theorem permMatrix_mul_row {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (σ.permMatrix ℝ * M) i = M (σ i) :=
  funext fun j ↦ permMatrix_mul_apply σ M i j

private theorem perm_eq_one_of_strictMono {n : ℕ} {τ : Equiv.Perm (Fin n)}
    (hτ : StrictMono τ) : τ = 1 := by
  have hle_of_strictMono {π : Equiv.Perm (Fin n)} (hπ : StrictMono π) (i : Fin n) :
      i ≤ π i :=
    WellFoundedLT.induction (motive := fun k ↦ k ≤ π k) i fun j ih ↦ by
      by_contra hlt
      rw [not_le] at hlt
      exact (hπ hlt).not_ge (ih (π j) hlt)
  have hτ_inv : StrictMono (τ⁻¹ : Equiv.Perm (Fin n)) := fun a b hab ↦ by
    by_contra hge
    rw [not_lt] at hge
    exact hab.not_ge (by simpa using hτ.monotone hge)
  exact Equiv.ext fun i ↦ (le_antisymm (hle_of_strictMono hτ i)
    (by simpa using hle_of_strictMono hτ_inv (τ i))).symm

private theorem perm_eq_of_strictMono_comp_of_monotone_comp {n : ℕ} {f : Fin n → ℝ}
    {σ₀ σ : Equiv.Perm (Fin n)} (h₀ : StrictMono (f ∘ σ₀)) (h : Monotone (f ∘ σ)) :
    σ = σ₀ := by
  have hτ : StrictMono (σ₀⁻¹ * σ) := fun i j hij ↦ by
    by_contra hge
    rw [not_lt] at hge
    have h1 : f (σ j) ≤ f (σ i) := by
      simpa [Function.comp_apply] using h₀.monotone hge
    have h2 : f (σ i) ≤ f (σ j) := h hij.le
    have heq : (f ∘ σ₀) (σ₀⁻¹ (σ i)) = (f ∘ σ₀) (σ₀⁻¹ (σ j)) := by
      simp [Function.comp_apply, le_antisymm h2 h1]
    exact hij.ne (σ.injective (σ₀⁻¹.injective (h₀.injective heq)))
  exact (inv_mul_eq_one.mp (perm_eq_one_of_strictMono hτ)).symm

private theorem toLp_norm_lt_iff_sum_sq_lt {n : ℕ} {u w : Fin n → ℝ} :
    ‖WithLp.toLp 2 u‖ < ‖WithLp.toLp 2 w‖ ↔ ∑ j, (u j) ^ 2 < ∑ j, (w j) ^ 2 := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 u),
    EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 w)]

private theorem isPermutationMatrix_and_monotone_rowNorm_iff {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {σ₀ : Equiv.Perm (Fin n)}
    (h₀ : StrictMono fun i ↦ ∑ j, (M (σ₀ i) j) ^ 2) (Q : Matrix (Fin n) (Fin n) ℝ) :
    (Q.IsPermutationMatrix ∧ Monotone fun i ↦ ‖WithLp.toLp 2 ((Q * M) i)‖) ↔
      Q = σ₀.permMatrix ℝ := by
  have h₀' : StrictMono ((fun i ↦ ‖WithLp.toLp 2 (M i)‖) ∘ σ₀) :=
    fun a b hab ↦ toLp_norm_lt_iff_sum_sq_lt.mpr (h₀ hab)
  constructor
  · rintro ⟨hQ, hmono⟩
    obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def Q).mp hQ
    have hcomp : Monotone ((fun i ↦ ‖WithLp.toLp 2 (M i)‖) ∘ σ) := by
      simpa [Function.comp_def, permMatrix_mul_row] using hmono
    rw [perm_eq_of_strictMono_comp_of_monotone_comp h₀' hcomp]
  · rintro rfl
    refine ⟨(isPermutationMatrix_def _).mpr ⟨σ₀, rfl⟩, ?_⟩
    simpa [Function.comp_def, permMatrix_mul_row] using h₀'.monotone

private theorem rowSortAsc_eq_of_mem_of_monotone {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ rowPermutedSet A) (hmono : ∀ i, Monotone (B i)) :
    rowSortAsc A = B := by
  rw [← rowSortAsc_eq_of_mem_rowPermutedSet hB]
  ext i j
  rw [rowSortAsc_apply, Tuple.sort_eq_refl_iff_monotone.mpr (hmono i)]
  rfl

private theorem isIrreducible_of_pos_fin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) : A.IsIrreducible :=
  (isIrreducible_iff_forall_hasAccess fun i j ↦ (hA i j).le).mpr
    fun i j ↦ hasAccess_of_pos (hA i j)

end Helpers

/-! ### 2. Verified `5 × 5` benchmark matrix, Perron-root enclosure, and optimality -/

section Example44

/-- The strictly positive `5 × 5` benchmark input matrix
`[[2, 5, 2, 2, 5], [6, 6, 2, 3, 1], [7, 3, 5, 5, 3], [3, 3, 4, 6, 8], [2, 4, 2, 5, 5]]`. -/
def example44Matrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![2, 5, 2, 2, 5],
      ![6, 6, 2, 3, 1],
      ![7, 3, 5, 5, 3],
      ![3, 3, 4, 6, 8],
      ![2, 4, 2, 5, 5]]

theorem example44Matrix_def :
    example44Matrix =
      Matrix.of
        ![![2, 5, 2, 2, 5],
          ![6, 6, 2, 3, 1],
          ![7, 3, 5, 5, 3],
          ![3, 3, 4, 6, 8],
          ![2, 4, 2, 5, 5]] := by
  unfold example44Matrix; rfl

/-- The `5 × 5` cyclic-shift permutation matrix sorting rows `(0, 4, 1, 2, 3)` of
`rowSortAsc example44Matrix` in ascending order of Euclidean norm and Perron eigenvector entry. -/
def example44Perm : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1],
      ![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0]]

theorem example44Perm_def :
    example44Perm =
      Matrix.of
        ![![1, 0, 0, 0, 0],
          ![0, 0, 0, 0, 1],
          ![0, 1, 0, 0, 0],
          ![0, 0, 1, 0, 0],
          ![0, 0, 0, 1, 0]] := by
  unfold example44Perm; rfl

/-- The row-permuted `5 × 5` output matrix `rowSortAsc example44Matrix * example44Perm` attaining
the maximum Perron root over `rowPermutedSet example44Matrix`. -/
def example44Output : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![2, 2, 5, 5, 2],
      ![1, 3, 6, 6, 2],
      ![3, 5, 5, 7, 3],
      ![3, 4, 6, 8, 3],
      ![2, 4, 5, 5, 2]]

theorem example44Output_def :
    example44Output =
      Matrix.of
        ![![2, 2, 5, 5, 2],
          ![1, 3, 6, 6, 2],
          ![3, 5, 5, 7, 3],
          ![3, 4, 6, 8, 3],
          ![2, 4, 5, 5, 2]] := by
  unfold example44Output; rfl

/-- Every entry of `example44Matrix` is strictly positive. -/
theorem example44Matrix_pos (i j : Fin 5) : 0 < example44Matrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [example44Matrix_def]

/-- The benchmark matrix `example44Matrix` is fully indecomposable. -/
theorem example44Matrix_isFullyIndecomposable : IsFullyIndecomposable example44Matrix :=
  isFullyIndecomposable_of_pos example44Matrix_pos

/-- Explicit ascending row-sorted form `rowSortAsc example44Matrix`. -/
theorem rowSortAsc_example44Matrix :
    rowSortAsc example44Matrix =
      Matrix.of
        ![![2, 2, 2, 5, 5],
          ![1, 2, 3, 6, 6],
          ![3, 3, 5, 5, 7],
          ![3, 3, 4, 6, 8],
          ![2, 2, 4, 5, 5]] := by
  let C₀ : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of
      ![![2, 2, 2, 5, 5],
        ![1, 2, 3, 6, 6],
        ![3, 3, 5, 5, 7],
        ![3, 3, 4, 6, 8],
        ![2, 2, 4, 5, 5]]
  refine rowSortAsc_eq_of_mem_of_monotone (B := C₀) ?_
    fun i ↦ Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
  · rw [mem_rowPermutedSet_iff]
    intro i
    fin_cases i
    · exact ⟨Equiv.swap 1 3,
        fun j ↦ by fin_cases j <;> norm_num [example44Matrix_def, C₀, Equiv.swap_apply_def]⟩
    · exact ⟨Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 3,
        fun j ↦ by fin_cases j <;> norm_num [example44Matrix_def, C₀, Equiv.swap_apply_def]⟩
    · exact ⟨Equiv.swap 0 4,
        fun j ↦ by fin_cases j <;> norm_num [example44Matrix_def, C₀, Equiv.swap_apply_def]⟩
    · exact ⟨1, fun j ↦ by fin_cases j <;> norm_num [example44Matrix_def, C₀]⟩
    · exact ⟨Equiv.swap 1 2,
        fun j ↦ by fin_cases j <;> norm_num [example44Matrix_def, C₀, Equiv.swap_apply_def]⟩
  · fin_cases i <;> fin_cases k <;> norm_num [C₀]

/-- The squared Euclidean row norms of `rowSortAsc example44Matrix` equal `![62, 86, 117, 134, 74]`.
-/
theorem sum_sq_rowSortAsc_example44Matrix :
    (fun i ↦ ∑ j, (rowSortAsc example44Matrix i j) ^ 2) = ![62, 86, 117, 134, 74] := by
  rw [rowSortAsc_example44Matrix]
  ext i
  fin_cases i <;> norm_num [Fin.sum_univ_five]

/-- The column sums of `rowSortAsc example44Matrix` equal `![11, 12, 18, 27, 31]`. -/
theorem sum_col_rowSortAsc_example44Matrix :
    (fun j ↦ ∑ i, rowSortAsc example44Matrix i j) = ![11, 12, 18, 27, 31] := by
  rw [rowSortAsc_example44Matrix]
  ext j
  fin_cases j <;> norm_num [Fin.sum_univ_five]

/-- The Euclidean row norms of `rowSortAsc example44Matrix` are not in ascending order
(`‖row 4‖ = √74 < √86 = ‖row 1‖`). -/
theorem not_monotone_norm_rowSortAsc_example44Matrix :
    ¬ Monotone fun i ↦ ‖WithLp.toLp 2 (rowSortAsc example44Matrix i)‖ := by
  intro hmono
  have hle : ‖WithLp.toLp 2 (rowSortAsc example44Matrix 3)‖ ≤
      ‖WithLp.toLp 2 (rowSortAsc example44Matrix 4)‖ := hmono (by decide : (3 : Fin 5) ≤ 4)
  have hlt : ‖WithLp.toLp 2 (rowSortAsc example44Matrix 4)‖ <
      ‖WithLp.toLp 2 (rowSortAsc example44Matrix 3)‖ := by
    rw [toLp_norm_lt_iff_sum_sq_lt,
      congrFun sum_sq_rowSortAsc_example44Matrix 4,
      congrFun sum_sq_rowSortAsc_example44Matrix 3]
    norm_num
  exact hlt.not_ge hle

private def example44Equiv : Equiv.Perm (Fin 5) :=
  Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4

private theorem example44Equiv_permMatrix :
    example44Equiv.permMatrix ℝ = example44Perm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [example44Equiv, example44Perm_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Equiv.swap_apply_def]

/-- `example44Perm` is a permutation matrix. -/
theorem example44Perm_isPermutationMatrix : example44Perm.IsPermutationMatrix :=
  (isPermutationMatrix_def example44Perm).mpr ⟨example44Equiv, example44Equiv_permMatrix.symm⟩

/-- `example44Perm` is the unique permutation matrix `Q` sorting the Euclidean row norms of
`Q * rowSortAsc example44Matrix` in ascending order (`[√62, √74, √86, √117, √134]`). -/
theorem isPermutationMatrix_and_monotone_norm_example44Matrix_iff
    (Q : Matrix (Fin 5) (Fin 5) ℝ) :
    (Q.IsPermutationMatrix ∧
        Monotone fun i ↦ ‖WithLp.toLp 2 ((Q * rowSortAsc example44Matrix) i)‖) ↔
      Q = example44Perm := by
  rw [← example44Equiv_permMatrix]
  refine isPermutationMatrix_and_monotone_rowNorm_iff (σ₀ := example44Equiv) ?_ Q
  have hfn : (fun i ↦ ∑ j, (rowSortAsc example44Matrix (example44Equiv i) j) ^ 2) =
      (![62, 86, 117, 134, 74] : Fin 5 → ℝ) ∘ example44Equiv :=
    congrArg (fun g : Fin 5 → ℝ ↦ g ∘ example44Equiv) sum_sq_rowSortAsc_example44Matrix
  rw [hfn]
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  fin_cases k <;> norm_num [Function.comp_apply, example44Equiv, Equiv.swap_apply_def]

/-- Right-multiplying `rowSortAsc example44Matrix` by `example44Perm` yields `example44Output`. -/
theorem rowSortAsc_example44Matrix_mul_example44Perm :
    rowSortAsc example44Matrix * example44Perm = example44Output := by
  rw [rowSortAsc_example44Matrix, ← example44Equiv_permMatrix]
  ext i j
  rw [mul_permMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [example44Equiv, example44Output_def, Equiv.swap_apply_def]

/-- `example44Output` belongs to `rowPermutedSet example44Matrix`. -/
theorem example44Output_mem_rowPermutedSet :
    example44Output ∈ rowPermutedSet example44Matrix := by
  rw [← rowSortAsc_example44Matrix_mul_example44Perm]
  exact mul_mem_rowPermutedSet_of_isPermutationMatrix
    (rowSortAsc_mem_rowPermutedSet example44Matrix) example44Perm_isPermutationMatrix

private theorem example44Perm_mul_rowSortAsc_eq :
    example44Perm * rowSortAsc example44Matrix =
      Matrix.of
        ![![2, 2, 2, 5, 5],
          ![2, 2, 4, 5, 5],
          ![1, 2, 3, 6, 6],
          ![3, 3, 5, 5, 7],
          ![3, 3, 4, 6, 8]] := by
  rw [rowSortAsc_example44Matrix, ← example44Equiv_permMatrix]
  ext i j
  rw [permMatrix_mul_apply]
  fin_cases i <;> fin_cases j <;> norm_num [example44Equiv, Equiv.swap_apply_def]

/-- Tight Collatz–Wielandt enclosure `20.9862 < perronRoot example44Output < 20.9864` (and hence
`20.985 < perronRoot example44Output < 20.987`). -/
theorem perronRoot_example44Output_bounds :
    (20.9862 < perronRoot example44Output ∧ perronRoot example44Output < 20.9864) ∧
      (20.985 < perronRoot example44Output ∧ perronRoot example44Output < 20.987) := by
  let M : Matrix (Fin 5) (Fin 5) ℝ := example44Perm * rowSortAsc example44Matrix
  have hC₀_nn : ∀ i j, 0 ≤ rowSortAsc example44Matrix i j :=
    nonneg_rowSortAsc (fun i j ↦ (example44Matrix_pos i j).le)
  have hρ_eq : perronRoot example44Output = perronRoot M := by
    rw [← rowSortAsc_example44Matrix_mul_example44Perm,
      ← perronRoot_mul_eq_of_isPermutationMatrix hC₀_nn example44Perm_isPermutationMatrix]
  have hM_pos : ∀ i j, 0 < M i j := by
    rw [show M = example44Perm * rowSortAsc example44Matrix from rfl,
      example44Perm_mul_rowSortAsc_eq]
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hM_irr : M.IsIrreducible := isIrreducible_of_pos_fin hM_pos
  let v : Fin 5 → ℝ := ![162611, 180353, 186170, 228650, 242216]
  have hv_nn : 0 ≤ v := by intro i; fin_cases i <;> norm_num [v]
  have hv_ne : v ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [v] at h0
  have hlo : (20.9862 : ℝ) • v ≤ M *ᵥ v := by
    rw [show M = example44Perm * rowSortAsc example44Matrix from rfl,
      example44Perm_mul_rowSortAsc_eq]
    intro i; fin_cases i <;> norm_num [v, mulVec, dotProduct, Fin.sum_univ_five]
  have hlo_lt : ∃ i, (20.9862 : ℝ) * v i < ∑ j, M i j * v j := by
    refine ⟨0, ?_⟩
    rw [show M = example44Perm * rowSortAsc example44Matrix from rfl,
      example44Perm_mul_rowSortAsc_eq]
    norm_num [v, Fin.sum_univ_five]
  have hhi : M *ᵥ v ≤ (20.9864 : ℝ) • v := by
    rw [show M = example44Perm * rowSortAsc example44Matrix from rfl,
      example44Perm_mul_rowSortAsc_eq]
    intro i; fin_cases i <;> norm_num [v, mulVec, dotProduct, Fin.sum_univ_five]
  have hhi_lt : ∃ i, ∑ j, M i j * v j < (20.9864 : ℝ) * v i := by
    refine ⟨0, ?_⟩
    rw [show M = example44Perm * rowSortAsc example44Matrix from rfl,
      example44Perm_mul_rowSortAsc_eq]
    norm_num [v, Fin.sum_univ_five]
  have hgt : 20.9862 < perronRoot example44Output :=
    hρ_eq ▸ lt_perronRoot_of_isIrreducible_of_smul_le_mulVec_of_exists_lt
      hM_irr hv_nn hv_ne hlo hlo_lt
  have hlt : perronRoot example44Output < 20.9864 :=
    hρ_eq ▸ perronRoot_lt_of_isIrreducible_of_mulVec_le_smul_of_exists_lt
      hM_irr hv_nn hv_ne hhi hhi_lt
  exact ⟨⟨hgt, hlt⟩, ⟨by linarith, by linarith⟩⟩

/-- Every Perron eigenvector `x` of `example44Perm * rowSortAsc example44Matrix` is strictly
monotone (and hence monotone). -/
theorem strictMono_of_isPerronEigenvector_example44Perm_mul_rowSortAsc
    {x : Fin 5 → ℝ} (hx : IsPerronEigenvector (example44Perm * rowSortAsc example44Matrix) x) :
    StrictMono x ∧ Monotone x := by
  let M : Matrix (Fin 5) (Fin 5) ℝ := example44Perm * rowSortAsc example44Matrix
  have hC₀_nn : ∀ i j, 0 ≤ rowSortAsc example44Matrix i j :=
    nonneg_rowSortAsc (fun i j ↦ (example44Matrix_pos i j).le)
  have hM_pos : ∀ i j, 0 < M i j := by
    rw [show M = example44Perm * rowSortAsc example44Matrix from rfl,
      example44Perm_mul_rowSortAsc_eq]
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hM_irr : M.IsIrreducible := isIrreducible_of_pos_fin hM_pos
  have hx0_pos : 0 < x 0 := pos_of_isIrreducible_of_isPerronEigenvector hM_irr hx 0
  let r : ℝ := perronRoot M
  have hr_gt : 20 < r := by
    have hρ_eq : perronRoot example44Output = r := by
      rw [← rowSortAsc_example44Matrix_mul_example44Perm,
        ← perronRoot_mul_eq_of_isPermutationMatrix hC₀_nn example44Perm_isPermutationMatrix]
    have hb := perronRoot_example44Output_bounds.1.1
    linarith
  have hmul : M *ᵥ x = r • x := hx.mulVec_eq
  rw [show M = example44Perm * rowSortAsc example44Matrix from rfl,
    example44Perm_mul_rowSortAsc_eq] at hmul
  have h0 : 2 * x 0 + 2 * x 1 + 2 * x 2 + 5 * x 3 + 5 * x 4 = r * x 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_five] using congrFun hmul 0
  have h1 : 2 * x 0 + 2 * x 1 + 4 * x 2 + 5 * x 3 + 5 * x 4 = r * x 1 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_five] using congrFun hmul 1
  have h2 : x 0 + 2 * x 1 + 3 * x 2 + 6 * x 3 + 6 * x 4 = r * x 2 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_five] using congrFun hmul 2
  have h3 : 3 * x 0 + 3 * x 1 + 5 * x 2 + 5 * x 3 + 7 * x 4 = r * x 3 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_five] using congrFun hmul 3
  have h4 : 3 * x 0 + 3 * x 1 + 4 * x 2 + 6 * x 3 + 8 * x 4 = r * x 4 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_five] using congrFun hmul 4
  have hP0_pos : 0 < 15 * r ^ 2 - 9 * r + 12 := by nlinarith
  let c : ℝ := x 0 / (15 * r ^ 2 - 9 * r + 12)
  have hc_pos : 0 < c := div_pos hx0_pos hP0_pos
  have hx0_c : x 0 = (15 * r ^ 2 - 9 * r + 12) * c :=
    (mul_div_cancel₀ (x 0) hP0_pos.ne').symm
  have hrel02 : (18 * r ^ 2 - 27 * r) * x 0 = (15 * r ^ 2 - 9 * r + 12) * x 2 := by
    linear_combination -(18 * r - 6) * h0 - 6 * h1 + 15 * r * h2
  have hx2_c : x 2 = (18 * r ^ 2 - 27 * r) * c := by
    apply mul_left_cancel₀ hP0_pos.ne'
    linear_combination -hrel02 + (18 * r ^ 2 - 27 * r) * hx0_c
  have hr_x1 : r * x 1 = (15 * r ^ 2 + 27 * r - 42) * r * c := by
    linear_combination h0 - h1 + r * hx0_c + 2 * hx2_c
  have hx1_c : x 1 = (15 * r ^ 2 + 27 * r - 42) * c := by
    apply mul_left_cancel₀ (by linarith : r ≠ 0)
    linear_combination hr_x1
  have ht_c : x 3 + x 4 = (3 * r ^ 3 - 21 * r ^ 2 + 6 * r + 12) * c := by
    linear_combination (1 / 5 : ℝ) * h0 + ((r - 2) / 5) * hx0_c - (2 / 5 : ℝ) * hx1_c -
      (2 / 5 : ℝ) * hx2_c
  have hdiff34 : r * (x 4 - x 3) = (3 * r ^ 3 - 39 * r ^ 2 + 33 * r + 12) * c := by
    linear_combination h3 - h4 + ht_c - hx2_c
  have hlt01 : x 0 < x 1 := by
    have hpos : 0 < (36 * r - 54) * c := mul_pos (by linarith) hc_pos
    linarith [hx0_c, hx1_c]
  have hlt12 : x 1 < x 2 := by
    have hpos : 0 < (3 * r ^ 2 - 54 * r + 42) * c := mul_pos (by nlinarith) hc_pos
    linarith [hx1_c, hx2_c]
  have hlt23 : x 2 < x 3 := by
    have h2r : 2 * r * (x 3 - x 2) = (3 * r ^ 4 - 60 * r ^ 3 + 99 * r ^ 2 - 21 * r - 12) * c := by
      linear_combination r * ht_c - hdiff34 - 2 * r * hx2_c
    have hpoly : 0 < 3 * r ^ 4 - 60 * r ^ 3 + 99 * r ^ 2 - 21 * r - 12 := by
      have hsub : 0 < 3 * r ^ 3 * (r - 20) := mul_pos (by positivity) (by linarith)
      have hquad : 0 < 99 * r ^ 2 - 21 * r - 12 := by nlinarith
      linarith
    have hprod : 0 < 2 * r * (x 3 - x 2) := by
      rw [h2r]
      exact mul_pos hpoly hc_pos
    have h2r_pos : 0 < 2 * r := by linarith
    exact sub_pos.mp (pos_of_mul_pos_right hprod h2r_pos.le)
  have hlt34 : x 3 < x 4 := by
    have hpoly : 0 < 3 * r ^ 3 - 39 * r ^ 2 + 33 * r + 12 := by
      have hsub : 0 < 3 * r ^ 2 * (r - 13) := mul_pos (by positivity) (by linarith)
      linarith
    have hprod : 0 < r * (x 4 - x 3) := by
      rw [hdiff34]
      exact mul_pos hpoly hc_pos
    exact sub_pos.mp (pos_of_mul_pos_right hprod (by linarith : (0 : ℝ) ≤ r))
  have hsm : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> simp_all
  exact ⟨hsm, hsm.monotone⟩

/-- Global optimality of `example44Output`: its Perron root equals the maximum Perron root over
`rowPermutedSet example44Matrix`. -/
theorem perronRoot_example44Output_eq_sSup_rowPermutedSet :
    perronRoot example44Output = sSup (perronRoot '' rowPermutedSet example44Matrix) := by
  let C₀ : Matrix (Fin 5) (Fin 5) ℝ := rowSortAsc example44Matrix
  let M : Matrix (Fin 5) (Fin 5) ℝ := example44Perm * C₀
  have hC₀_nn : ∀ i j, 0 ≤ C₀ i j :=
    nonneg_rowSortAsc (fun i j ↦ (example44Matrix_pos i j).le)
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦ by
    change 0 ≤ (example44Perm * C₀) i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (isPermutationMatrix_nonneg example44Perm_isPermutationMatrix i k) (hC₀_nn k j)
  obtain ⟨x, hx⟩ := exists_isPerronEigenvector_of_nonneg hM_nn
  have hx_sm : StrictMono x :=
    (strictMono_of_isPerronEigenvector_example44Perm_mul_rowSortAsc hx).1
  have hM_rows_mono : ∀ i, Monotone (M i) := fun i ↦ by
    change Monotone ((example44Perm * C₀) i)
    rw [← example44Equiv_permMatrix, permMatrix_mul_row]
    exact monotone_rowSortAsc example44Matrix (example44Equiv i)
  have hord : ∀ i j k, x k < x j → M i k ≤ M i j := fun i j k hlt ↦ by
    refine hM_rows_mono i ?_
    by_contra! hgt
    exact hlt.not_ge (hx_sm.monotone hgt.le)
  calc perronRoot example44Output
      = perronRoot (C₀ * example44Perm) := by rw [← rowSortAsc_example44Matrix_mul_example44Perm]
    _ = perronRoot M :=
        (perronRoot_mul_eq_of_isPermutationMatrix hC₀_nn example44Perm_isPermutationMatrix).symm
    _ = sSup (perronRoot '' rowPermutedSet M) :=
        hx.perronRoot_eq_sSup_rowPermutedSet_of_lt_imp_le hM_nn hord
    _ = sSup (perronRoot '' rowPermutedSet C₀) :=
        sSup_perronRoot_rowPermutedSet_mul_eq hC₀_nn example44Perm_isPermutationMatrix
    _ = sSup (perronRoot '' rowPermutedSet example44Matrix) := by
        rw [rowPermutedSet_rowSortAsc]

private theorem perronRoot_rowSortAsc_example44Matrix_bounds :
    20.30 < perronRoot (rowSortAsc example44Matrix) ∧
      perronRoot (rowSortAsc example44Matrix) < 20.31 := by
  let C₀ : Matrix (Fin 5) (Fin 5) ℝ := rowSortAsc example44Matrix
  have hC₀_pos : ∀ i j, 0 < C₀ i j := by
    rw [show C₀ = rowSortAsc example44Matrix from rfl, rowSortAsc_example44Matrix]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hC₀_irr : C₀.IsIrreducible := isIrreducible_of_pos_fin hC₀_pos
  let v : Fin 5 → ℝ := ![100000, 115063, 142944, 148853, 114079]
  have hv_nn : 0 ≤ v := by intro i; fin_cases i <;> norm_num [v]
  have hv_ne : v ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [v] at h0
  have hlo : (20.30 : ℝ) • v ≤ C₀ *ᵥ v := by
    rw [show C₀ = rowSortAsc example44Matrix from rfl, rowSortAsc_example44Matrix]
    intro i; fin_cases i <;> norm_num [v, mulVec, dotProduct, Fin.sum_univ_five]
  have hlo_lt : ∃ i, (20.30 : ℝ) * v i < ∑ j, C₀ i j * v j := by
    refine ⟨0, ?_⟩
    rw [show C₀ = rowSortAsc example44Matrix from rfl, rowSortAsc_example44Matrix]
    norm_num [v, Fin.sum_univ_five]
  have hhi : C₀ *ᵥ v ≤ (20.31 : ℝ) • v := by
    rw [show C₀ = rowSortAsc example44Matrix from rfl, rowSortAsc_example44Matrix]
    intro i; fin_cases i <;> norm_num [v, mulVec, dotProduct, Fin.sum_univ_five]
  have hhi_lt : ∃ i, ∑ j, C₀ i j * v j < (20.31 : ℝ) * v i := by
    refine ⟨0, ?_⟩
    rw [show C₀ = rowSortAsc example44Matrix from rfl, rowSortAsc_example44Matrix]
    norm_num [v, Fin.sum_univ_five]
  exact ⟨lt_perronRoot_of_isIrreducible_of_smul_le_mulVec_of_exists_lt
    hC₀_irr hv_nn hv_ne hlo hlo_lt,
    perronRoot_lt_of_isIrreducible_of_mulVec_le_smul_of_exists_lt
      hC₀_irr hv_nn hv_ne hhi hhi_lt⟩

private theorem example44_poly_diffs {r : ℝ} (hr_lo : 20.30 < r) (hr_hi : r < 20.31) :
    0 < (r ^ 4 - 15 * r ^ 3 + 8 * r ^ 2 + 7 * r - 1) - (5 * r ^ 3 + r ^ 2 - 15 * r - 8) ∧
    0 < (6 * r ^ 3 - 4 * r ^ 2 - 16 * r + 22) - (r ^ 4 - 15 * r ^ 3 + 8 * r ^ 2 + 7 * r - 1) ∧
    0 < (7 * r ^ 3 + 3 * r ^ 2 + 7 * r - 4) - (6 * r ^ 3 - 4 * r ^ 2 - 16 * r + 22) ∧
    0 < (8 * r ^ 3 - 11 * r ^ 2 + r - 3) - (7 * r ^ 3 + 3 * r ^ 2 + 7 * r - 4) := by
  have hr_pos : 0 < r := by linarith
  have hr2_lo : (20.30 : ℝ) ^ 2 < r ^ 2 := by gcongr
  have hr3_lo : (20.30 : ℝ) ^ 3 < r ^ 3 := by gcongr
  have hr2_hi : r ^ 2 < (20.31 : ℝ) ^ 2 := by gcongr
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdiff :
        (r ^ 4 - 15 * r ^ 3 + 8 * r ^ 2 + 7 * r - 1) - (5 * r ^ 3 + r ^ 2 - 15 * r - 8) =
          r ^ 3 * (r - 20) + 7 * r ^ 2 + 22 * r + 7 := by ring
    rw [hdiff]
    have hlead : 0 < r ^ 3 * (r - 20) := mul_pos (by positivity) (by linarith)
    linarith
  · have hdiff :
        (6 * r ^ 3 - 4 * r ^ 2 - 16 * r + 22) - (r ^ 4 - 15 * r ^ 3 + 8 * r ^ 2 + 7 * r - 1) =
          r ^ 3 * (21 - r) - 12 * r ^ 2 - 23 * r + 23 := by ring
    rw [hdiff]
    have hlead : (20.30 : ℝ) ^ 3 * (21 - 20.31) < r ^ 3 * (21 - r) := by gcongr
    linarith
  · have hdiff :
        (7 * r ^ 3 + 3 * r ^ 2 + 7 * r - 4) - (6 * r ^ 3 - 4 * r ^ 2 - 16 * r + 22) =
          r ^ 3 + 7 * r ^ 2 + 23 * r - 26 := by ring
    rw [hdiff]
    linarith
  · have hdiff :
        (8 * r ^ 3 - 11 * r ^ 2 + r - 3) - (7 * r ^ 3 + 3 * r ^ 2 + 7 * r - 4) =
          r ^ 2 * (r - 15) + r * (r - 6) + 1 := by ring
    rw [hdiff]
    have hlead1 : 0 < r ^ 2 * (r - 15) := mul_pos (by positivity) (by linarith)
    have hlead2 : 0 < r * (r - 6) := mul_pos hr_pos (by linarith)
    linarith

private theorem order_of_isPerronEigenvector_one_mul_rowSortAsc
    {x : Fin 5 → ℝ} (hx : IsPerronEigenvector (1 * rowSortAsc example44Matrix) x) :
    x 0 < x 4 ∧ x 4 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 3 := by
  let C₀ : Matrix (Fin 5) (Fin 5) ℝ := rowSortAsc example44Matrix
  have hx' : IsPerronEigenvector C₀ x := by simpa [C₀] using hx
  have hC₀_pos : ∀ i j, 0 < C₀ i j := by
    rw [show C₀ = rowSortAsc example44Matrix from rfl, rowSortAsc_example44Matrix]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hC₀_irr : C₀.IsIrreducible := isIrreducible_of_pos_fin hC₀_pos
  have hx0_pos : 0 < x 0 := pos_of_isIrreducible_of_isPerronEigenvector hC₀_irr hx' 0
  let r : ℝ := perronRoot C₀
  obtain ⟨hr_lo, hr_hi⟩ := perronRoot_rowSortAsc_example44Matrix_bounds
  have hmul : C₀ *ᵥ x = r • x := hx'.mulVec_eq
  rw [show C₀ = rowSortAsc example44Matrix from rfl, rowSortAsc_example44Matrix] at hmul
  have h0 : 2 * x 0 + 2 * x 1 + 2 * x 2 + 5 * x 3 + 5 * x 4 = r * x 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_five] using congrFun hmul 0
  have h1 : 1 * x 0 + 2 * x 1 + 3 * x 2 + 6 * x 3 + 6 * x 4 = r * x 1 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_five] using congrFun hmul 1
  have h2 : 3 * x 0 + 3 * x 1 + 5 * x 2 + 5 * x 3 + 7 * x 4 = r * x 2 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_five] using congrFun hmul 2
  have h3 : 3 * x 0 + 3 * x 1 + 4 * x 2 + 6 * x 3 + 8 * x 4 = r * x 3 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_five] using congrFun hmul 3
  let P0 : ℝ := 5 * r ^ 3 + r ^ 2 - 15 * r - 8
  let P1 : ℝ := 6 * r ^ 3 - 4 * r ^ 2 - 16 * r + 22
  let P2 : ℝ := 7 * r ^ 3 + 3 * r ^ 2 + 7 * r - 4
  let P3 : ℝ := 8 * r ^ 3 - 11 * r ^ 2 + r - 3
  let P4 : ℝ := r ^ 4 - 15 * r ^ 3 + 8 * r ^ 2 + 7 * r - 1
  have hP0_pos : 0 < P0 := by
    have hrewrite : P0 = r ^ 2 * (5 * r + 1) - 15 * r - 8 := by dsimp [P0]; ring
    rw [hrewrite]
    have hr20 : 20 < r := by linarith
    have hr2 : (20 : ℝ) ^ 2 < r ^ 2 := by gcongr
    have hlead : (20 : ℝ) ^ 2 * (5 * 20 + 1) < r ^ 2 * (5 * r + 1) := by gcongr
    linarith
  let c : ℝ := x 0 / P0
  have hc_pos : 0 < c := div_pos hx0_pos hP0_pos
  have hx0_c : x 0 = P0 * c := (mul_div_cancel₀ (x 0) hP0_pos.ne').symm
  have hrel1 : P1 * x 0 = P0 * x 1 := by
    dsimp [P0, P1]
    linear_combination (-3 * (r + 2) * (2 * r - 3)) * h0 +
      (5 * r ^ 2 - r - 14) * h1 + (3 * (r + 2)) * h2 - 6 * h3
  have hx1_c : x 1 = P1 * c := by
    apply mul_left_cancel₀ hP0_pos.ne'
    linear_combination -hrel1 + P1 * hx0_c
  have hrel2 : P2 * x 0 = P0 * x 2 := by
    dsimp [P0, P2]
    linear_combination (-7 * r ^ 2 - 2 * r - 4) * h0 +
      (r + 4) * h1 + ((r + 2) * (5 * r + 2)) * h2 - 2 * (5 * r + 2) * h3
  have hx2_c : x 2 = P2 * c := by
    apply mul_left_cancel₀ hP0_pos.ne'
    linear_combination -hrel2 + P2 * hx0_c
  have hrel3 : P3 * x 0 = P0 * x 3 := by
    dsimp [P0, P3]
    linear_combination (-(2 * r - 3) * (4 * r + 1)) * h0 +
      (3 - r) * h1 + (4 * r + 1) * h2 + (5 * r ^ 2 - 9 * r - 5) * h3
  have hx3_c : x 3 = P3 * c := by
    apply mul_left_cancel₀ hP0_pos.ne'
    linear_combination -hrel3 + P3 * hx0_c
  have hrel4 : P4 * x 0 = P0 * x 4 := by
    dsimp [P0, P4]
    linear_combination (-(r - 1) * (r ^ 2 - 12 * r - 7)) * h0 -
      (r - 1) * (2 * r + 1) * h1 + (-2 * r ^ 2 - 10 * r - 5) * h2 +
      (-5 * r ^ 2 + 13 * r + 9) * h3
  have hx4_c : x 4 = P4 * c := by
    apply mul_left_cancel₀ hP0_pos.ne'
    linear_combination -hrel4 + P4 * hx0_c
  obtain ⟨hP04, hP41, hP12, hP23⟩ := example44_poly_diffs hr_lo hr_hi
  have hlt04 : x 0 < x 4 := by
    have hpos : 0 < (P4 - P0) * c := mul_pos hP04 hc_pos
    linarith [hx0_c, hx4_c]
  have hlt41 : x 4 < x 1 := by
    have hpos : 0 < (P1 - P4) * c := mul_pos hP41 hc_pos
    linarith [hx4_c, hx1_c]
  have hlt12 : x 1 < x 2 := by
    have hpos : 0 < (P2 - P1) * c := mul_pos hP12 hc_pos
    linarith [hx1_c, hx2_c]
  have hlt23 : x 2 < x 3 := by
    have hpos : 0 < (P3 - P2) * c := mul_pos hP23 hc_pos
    linarith [hx2_c, hx3_c]
  exact ⟨hlt04, hlt41, hlt12, hlt23⟩

/-- Starting Algorithm 1 from `Q = 1` on `C₀ = rowSortAsc example44Matrix` produces the non-trivial
sorting step `P = example44Perm` (`Q' = example44Perm * 1 = example44Perm`), permuting the Perron
eigenvector entries `x 0 < x 4 < x 1 < x 2 < x 3` into ascending order. -/
theorem isMaxIterStep_example44Matrix_from_one :
    IsMaxIterStep (rowSortAsc example44Matrix) 1 example44Perm example44Perm := by
  have hC₀_nn : ∀ i j, 0 ≤ rowSortAsc example44Matrix i j :=
    nonneg_rowSortAsc (fun i j ↦ (example44Matrix_pos i j).le)
  have hM_nn : ∀ i j, 0 ≤ ((1 : Matrix (Fin 5) (Fin 5) ℝ) * rowSortAsc example44Matrix) i j := by
    simpa using hC₀_nn
  obtain ⟨x, hx⟩ := exists_isPerronEigenvector_of_nonneg hM_nn
  obtain ⟨h04, h41, h12, h23⟩ := order_of_isPerronEigenvector_one_mul_rowSortAsc hx
  have hnot_mono : ¬ Monotone x := fun hmono ↦
    h41.not_ge (hmono (by decide : (1 : Fin 5) ≤ 4))
  have hmono_perm : Monotone (example44Perm *ᵥ x) := by
    rw [← example44Equiv_permMatrix]
    refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
    rw [permMatrix_mulVec_apply, permMatrix_mulVec_apply]
    fin_cases k <;> simp [example44Equiv, Equiv.swap_apply_def, h04.le, h41.le, h12.le, h23.le]
  exact isMaxIterStep_iff.mpr
    ⟨x, hx, Or.inl ⟨hnot_mono, example44Perm_isPermutationMatrix, hmono_perm⟩,
      (Matrix.mul_one _).symm⟩

/-- Starting Algorithm 1 from the unique Step-2 row-norm sorting permutation `example44Perm`
terminates immediately in one halting step (`P = 1`). -/
theorem isMaxIterStep_example44Matrix_halts_immediately :
    IsMaxIterStep (rowSortAsc example44Matrix) example44Perm 1 example44Perm := by
  have hC₀_nn : ∀ i j, 0 ≤ rowSortAsc example44Matrix i j :=
    nonneg_rowSortAsc (fun i j ↦ (example44Matrix_pos i j).le)
  have hM_nn : ∀ i j, 0 ≤ (example44Perm * rowSortAsc example44Matrix) i j := fun i j ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (isPermutationMatrix_nonneg example44Perm_isPermutationMatrix i k) (hC₀_nn k j)
  obtain ⟨x, hx⟩ := exists_isPerronEigenvector_of_nonneg hM_nn
  have hmono : Monotone x :=
    (strictMono_of_isPerronEigenvector_example44Perm_mul_rowSortAsc hx).2
  exact isMaxIterStep_iff.mpr ⟨x, hx, Or.inr ⟨hmono, rfl⟩, (Matrix.one_mul _).symm⟩

end Example44

end Papers.arxiv_2209_01991
