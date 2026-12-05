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
# Counterexample Witnesses for Iterative Perron-Root Algorithms

Concrete counterexamples refuting the unrepaired minimization branch, row-sorting irreducibility
preservation, and single-step strict Perron-root increase under tied row entries for the iterative
row-permutation algorithms in Section 4 of `main.tex`
(`arXiv:2209.01991v1`). (The `4 × 4` non-terminating `2`-cycle witness is formalized in
`Papers/arxiv_2209_01991/IterativeTwoCycle.lean`, and Example 4.4 is formalized in
`Papers/arxiv_2209_01991/Example44.lean`.)

## Main declarations

* `Papers.arxiv_2209_01991.exists_pos_unrepaired_min_suboptimal_fin_two`: strictly positive
  `2 × 2` matrix on which unrepaired descending-alignment minimization terminates immediately at a
  strictly suboptimal matrix.
* `Papers.arxiv_2209_01991.exists_isFullyIndecomposable_not_isIrreducible_rowSort_fin_three`:
  `3 × 3` fully indecomposable `{0, 1}` matrix whose ascending and descending row-sorted forms fail
  to be irreducible under every left permutation matrix `Q`.
* `Papers.arxiv_2209_01991.exists_pos_not_monotone_perronRoot_mul_eq_fin_three`: strictly positive
  `3 × 3` matrix whose Perron eigenvector is not monotone, yet permuting rows by the unique sorting
  permutation `P` leaves the Perron root unchanged (`perronRoot (P * A) = perronRoot A`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.01991v1`), Section 4
(lines 999–1110):
* Algorithm 1 (`\label{a:max}`, lines 999–1020), Algorithm 2 (`\label{a:min}`, lines 1022–1043),
  and the validity/termination arguments (lines 1047–1053 and 1109):
  `Papers.arxiv_2209_01991.exists_pos_unrepaired_min_suboptimal_fin_two`,
  `Papers.arxiv_2209_01991.exists_isFullyIndecomposable_not_isIrreducible_rowSort_fin_three`,
  `Papers.arxiv_2209_01991.exists_pos_not_monotone_perronRoot_mul_eq_fin_three`.

## Formalization Notes

Disproves and documents three Section 4 algorithmic errata in
`main.tex` (Errata 1, 2a, and 2b; Erratum 2c is in
`Papers/arxiv_2209_01991/IterativeTwoCycle.lean`, and Example 4.4 is in
`Papers/arxiv_2209_01991/Example44.lean`):
1. **Algorithm 2 descending-order bug (lines 1029, 1033–1035, 1109)**: Step 2 writes "Euclidean
   norms of the row sums" instead of Euclidean row norms, and Steps 6–8 sort `P *ᵥ x` in descending
   (`Antitone`) order rather than ascending (`Monotone`) order when `C₀ = rowSortDesc A` already has
   descending rows, aligning rows similarly rather than oppositely with `x`. Theorem
   `Papers.arxiv_2209_01991.exists_pos_unrepaired_min_suboptimal_fin_two` shows that on
   `A = [[3, 1], [2, 1]] > 0`, unrepaired Algorithm 2 terminates immediately at `A` while
   `sInf (perronRoot '' rowPermutedSet A) < perronRoot A`.
2. **Loss of irreducibility after row-sorting a fully indecomposable matrix (lines 1004, 1027,
   1052)**: Full indecomposability with zero entries allowed does not keep `Q * rowSortAsc A` or
   `Q * rowSortDesc A` irreducible. Theorem
   `Papers.arxiv_2209_01991.exists_isFullyIndecomposable_not_isIrreducible_rowSort_fin_three`
   proves that `A = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]` is fully indecomposable, yet
   `Q * rowSortAsc A` and `Q * rowSortDesc A` have an identically zero column and are reducible for
   every permutation matrix `Q`.
3. **Failure of strict single-step increase `ρ(C) < ρ(PC)` under tied row entries (line 1052)**:
   Even for `A > 0`, non-monotonicity of the Perron eigenvector `x` of `C` need not yield strict
   inequality `perronRoot C < perronRoot (P * C)` on that step. Theorem
   `Papers.arxiv_2209_01991.exists_pos_not_monotone_perronRoot_mul_eq_fin_three` exhibits
   `A = [[6, 6, 6], [1, 1, 11], [10, 10, 10]] > 0` with non-monotone Perron eigenvector `x` and
   unique sorting permutation matrix `P ≠ 1` satisfying `perronRoot (P * A) = perronRoot A`.
-/

public section

namespace Papers.arxiv_2209_01991

open Matrix
open scoped Matrix

/-! ### 1. Private permutation, row-sorting, and Collatz–Wielandt helpers -/

section Helpers

private theorem antitone_fin_of_le_succ {n : ℕ} {f : Fin (n + 1) → ℝ}
    (h : ∀ i : Fin n, f i.succ ≤ f i.castSucc) : Antitone f := by
  have hm : Monotone (fun k ↦ -f k) := Fin.monotone_iff_le_succ.mpr fun i ↦ neg_le_neg (h i)
  simpa using hm.neg

private theorem strictAnti_fin_of_lt_succ {n : ℕ} {f : Fin (n + 1) → ℝ}
    (h : ∀ i : Fin n, f i.succ < f i.castSucc) : StrictAnti f := by
  have hm : StrictMono (fun k ↦ -f k) := Fin.strictMono_iff_lt_succ.mpr fun i ↦ neg_lt_neg (h i)
  simpa using hm.neg

private theorem permMatrix_mul_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (σ.permMatrix ℝ * M) i j = M (σ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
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

private theorem perm_eq_of_strictAnti_comp_of_antitone_comp {n : ℕ} {f : Fin n → ℝ}
    {σ₀ σ : Equiv.Perm (Fin n)} (h₀ : StrictAnti (f ∘ σ₀)) (h : Antitone (f ∘ σ)) :
    σ = σ₀ :=
  perm_eq_of_strictMono_comp_of_monotone_comp (f := fun i ↦ -f i)
    (fun _ _ hij ↦ neg_lt_neg (h₀ hij)) (fun _ _ hij ↦ neg_le_neg (h hij))

private theorem isPermutationMatrix_and_monotone_mulVec_iff {n : ℕ} {x : Fin n → ℝ}
    {σ₀ : Equiv.Perm (Fin n)} (h₀ : StrictMono (x ∘ σ₀)) (P : Matrix (Fin n) (Fin n) ℝ) :
    (P.IsPermutationMatrix ∧ Monotone (P *ᵥ x)) ↔ P = σ₀.permMatrix ℝ := by
  constructor
  · rintro ⟨hP, hmono⟩
    obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def P).mp hP
    rw [permMatrix_mulVec] at hmono
    rw [perm_eq_of_strictMono_comp_of_monotone_comp h₀ hmono]
  · rintro rfl
    refine ⟨(isPermutationMatrix_def _).mpr ⟨σ₀, rfl⟩, ?_⟩
    rw [permMatrix_mulVec]
    exact h₀.monotone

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

private theorem isPermutationMatrix_and_antitone_rowNorm_iff {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {σ₀ : Equiv.Perm (Fin n)}
    (h₀ : StrictAnti fun i ↦ ∑ j, (M (σ₀ i) j) ^ 2) (Q : Matrix (Fin n) (Fin n) ℝ) :
    (Q.IsPermutationMatrix ∧ Antitone fun i ↦ ‖WithLp.toLp 2 ((Q * M) i)‖) ↔
      Q = σ₀.permMatrix ℝ := by
  have h₀' : StrictAnti ((fun i ↦ ‖WithLp.toLp 2 (M i)‖) ∘ σ₀) :=
    fun a b hab ↦ toLp_norm_lt_iff_sum_sq_lt.mpr (h₀ hab)
  constructor
  · rintro ⟨hQ, hanti⟩
    obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def Q).mp hQ
    have hcomp : Antitone ((fun i ↦ ‖WithLp.toLp 2 (M i)‖) ∘ σ) := by
      simpa [Function.comp_def, permMatrix_mul_row] using hanti
    rw [perm_eq_of_strictAnti_comp_of_antitone_comp h₀' hcomp]
  · rintro rfl
    refine ⟨(isPermutationMatrix_def _).mpr ⟨σ₀, rfl⟩, ?_⟩
    simpa [Function.comp_def, permMatrix_mul_row] using h₀'.antitone

private theorem isPermutationMatrix_and_antitone_abs_rowSum_iff {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {σ₀ : Equiv.Perm (Fin n)}
    (h₀ : StrictAnti fun i ↦ |∑ j, M (σ₀ i) j|) (Q : Matrix (Fin n) (Fin n) ℝ) :
    (Q.IsPermutationMatrix ∧ Antitone fun i ↦ |∑ j, (Q * M) i j|) ↔
      Q = σ₀.permMatrix ℝ := by
  constructor
  · rintro ⟨hQ, hanti⟩
    obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def Q).mp hQ
    have hcomp : Antitone ((fun i ↦ |∑ j, M i j|) ∘ σ) := by
      simpa [Function.comp_def, permMatrix_mul_apply] using hanti
    rw [perm_eq_of_strictAnti_comp_of_antitone_comp h₀ hcomp]
  · rintro rfl
    refine ⟨(isPermutationMatrix_def _).mpr ⟨σ₀, rfl⟩, ?_⟩
    simpa [Function.comp_def, permMatrix_mul_apply] using h₀.antitone

private theorem rowSortAsc_eq_of_mem_of_monotone {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ rowPermutedSet A) (hmono : ∀ i, Monotone (B i)) :
    rowSortAsc A = B := by
  rw [← rowSortAsc_eq_of_mem_rowPermutedSet hB]
  ext i j
  rw [rowSortAsc_apply, Tuple.sort_eq_refl_iff_monotone.mpr (hmono i)]
  rfl

private theorem rowSortDesc_eq_of_mem_of_antitone {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ rowPermutedSet A) (hanti : ∀ i, Antitone (B i)) :
    rowSortDesc A = B := by
  rw [← rowSortDesc_eq_of_mem_rowPermutedSet hB]
  ext i j
  have hrev_mono : Monotone (B i ∘ ⇑Fin.revPerm) := (hanti i).comp Fin.rev_anti
  have hcomp : B i ∘ ⇑Fin.revPerm = B i ∘ ⇑(Tuple.sort (B i)) :=
    Tuple.comp_sort_eq_comp_iff_monotone.mpr hrev_mono
  have hj := congrFun hcomp (Fin.rev j)
  simpa [Function.comp_apply, Fin.rev_rev, rowSortDesc_apply] using hj.symm

private theorem isIrreducible_of_pos_fin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) : A.IsIrreducible :=
  (isIrreducible_iff_forall_hasAccess fun i j ↦ (hA i j).le).mpr
    fun i j ↦ hasAccess_of_pos (hA i j)

private theorem not_isIrreducible_of_col_zero {n : ℕ} [Nontrivial (Fin n)]
    {M : Matrix (Fin n) (Fin n) ℝ} (j₀ : Fin n) (hcol : ∀ i, M i j₀ = 0) :
    ¬ M.IsIrreducible := fun hirr ↦ by
  obtain ⟨i, hi⟩ := hirr.transpose.exists_pos j₀
  rw [transpose_apply, hcol i] at hi
  exact lt_irrefl 0 hi

end Helpers

/-! ### 2. Disproofs of Section 4 errata -/

section Counterexamples

/-- Strictly positive `2 × 2` counterexample (`A = [[3, 1], [2, 1]]`) disproving unrepaired
descending-order Perron-root minimization: `rowSortDesc A = A`, `Q = 1` is the unique permutation
matrix sorting either the Euclidean row norms or the row-sum magnitudes of `Q * rowSortDesc A` in
descending order, and every Perron eigenvector of `1 * rowSortDesc A` is strictly descending
(causing the descending-order loop to terminate immediately at `A`), whereas
`sInf (perronRoot '' rowPermutedSet A) < perronRoot A`. -/
theorem exists_pos_unrepaired_min_suboptimal_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, 0 < A i j) ∧
      IsFullyIndecomposable A ∧
      rowSortDesc A = A ∧
      (∀ Q : Matrix (Fin 2) (Fin 2) ℝ,
        (Q.IsPermutationMatrix ∧ Antitone fun i ↦ ‖WithLp.toLp 2 ((Q * rowSortDesc A) i)‖) ↔
          Q = 1) ∧
      (∀ Q : Matrix (Fin 2) (Fin 2) ℝ,
        (Q.IsPermutationMatrix ∧ Antitone fun i ↦ |∑ j, (Q * rowSortDesc A) i j|) ↔
          Q = 1) ∧
      (∀ x : Fin 2 → ℝ, IsPerronEigenvector (1 * rowSortDesc A) x → x 1 < x 0 ∧ Antitone x) ∧
      (∃ B ∈ rowPermutedSet A, perronRoot B < (7 : ℝ) / 2) ∧
      (7 : ℝ) / 2 < perronRoot A ∧
      sInf (perronRoot '' rowPermutedSet A) < perronRoot A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 1], ![2, 1]]
  have hApos : ∀ i j, 0 < A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hAfi : IsFullyIndecomposable A := isFullyIndecomposable_of_pos hApos
  have hAirr : A.IsIrreducible := hAfi.isIrreducible
  have hsort : rowSortDesc A = A := by
    refine rowSortDesc_eq_of_mem_of_antitone (self_mem_rowPermutedSet A) fun i ↦ ?_
    refine antitone_fin_of_le_succ fun k ↦ ?_
    fin_cases i <;> fin_cases k <;> norm_num [A]
  have hQ_norm : ∀ Q : Matrix (Fin 2) (Fin 2) ℝ,
      (Q.IsPermutationMatrix ∧ Antitone fun i ↦ ‖WithLp.toLp 2 ((Q * rowSortDesc A) i)‖) ↔
        Q = 1 := by
    intro Q
    rw [hsort, ← permMatrix_one]
    refine isPermutationMatrix_and_antitone_rowNorm_iff (σ₀ := 1) ?_ Q
    refine strictAnti_fin_of_lt_succ fun k ↦ ?_
    fin_cases k; norm_num [A, Fin.sum_univ_two]
  have hQ_sum : ∀ Q : Matrix (Fin 2) (Fin 2) ℝ,
      (Q.IsPermutationMatrix ∧ Antitone fun i ↦ |∑ j, (Q * rowSortDesc A) i j|) ↔ Q = 1 := by
    intro Q
    rw [hsort, ← permMatrix_one]
    refine isPermutationMatrix_and_antitone_abs_rowSum_iff (σ₀ := 1) ?_ Q
    refine strictAnti_fin_of_lt_succ fun k ↦ ?_
    fin_cases k; norm_num [A, Fin.sum_univ_two]
  have hρA_gt : (7 : ℝ) / 2 < perronRoot A := by
    let v : Fin 2 → ℝ := ![4, 3]
    have hv_nn : 0 ≤ v := by intro i; fin_cases i <;> norm_num [v]
    have hv_ne : v ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [v] at h0
    have hAv_ge : ((7 : ℝ) / 2) • v ≤ A *ᵥ v := by
      intro i; fin_cases i <;> norm_num [A, v, mulVec, dotProduct, Fin.sum_univ_two]
    have hAv_gt : ∃ i, ((7 : ℝ) / 2) * v i < ∑ j, A i j * v j :=
      ⟨0, by norm_num [A, v, Fin.sum_univ_two]⟩
    exact lt_perronRoot_of_isIrreducible_of_smul_le_mulVec_of_exists_lt hAirr
      hv_nn hv_ne hAv_ge hAv_gt
  have heig : ∀ x : Fin 2 → ℝ, IsPerronEigenvector (1 * rowSortDesc A) x →
      x 1 < x 0 ∧ Antitone x := by
    intro x hx
    rw [hsort, Matrix.one_mul] at hx
    have hx0_pos : 0 < x 0 := pos_of_isIrreducible_of_isPerronEigenvector hAirr hx 0
    have h0 : 3 * x 0 + x 1 = perronRoot A * x 0 := by
      simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx.mulVec_eq 0
    have h1 : 2 * x 0 + x 1 = perronRoot A * x 1 := by
      simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx.mulVec_eq 1
    have hlt : x 1 < x 0 := by nlinarith
    refine ⟨hlt, antitone_fin_of_le_succ fun k ↦ ?_⟩
    fin_cases k; exact hlt.le
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 3], ![2, 1]]
  have hBmem : B ∈ rowPermutedSet A := by
    rw [mem_rowPermutedSet_iff]
    intro i
    fin_cases i
    · exact ⟨Equiv.swap 0 1, fun j ↦ by fin_cases j <;> norm_num [A, B, Equiv.swap_apply_def]⟩
    · exact ⟨1, fun j ↦ by fin_cases j <;> norm_num [A, B]⟩
  have hBirr : B.IsIrreducible := isIrreducible_of_pos_fin (pos_of_mem_rowPermutedSet hApos hBmem)
  have hρB_lt : perronRoot B < (7 : ℝ) / 2 := by
    let w : Fin 2 → ℝ := ![5, 4]
    have hw_nn : 0 ≤ w := by intro i; fin_cases i <;> norm_num [w]
    have hw_ne : w ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [w] at h0
    have hBw_le : B *ᵥ w ≤ ((7 : ℝ) / 2) • w := by
      intro i; fin_cases i <;> norm_num [B, w, mulVec, dotProduct, Fin.sum_univ_two]
    have hBw_lt : ∃ i, ∑ j, B i j * w j < ((7 : ℝ) / 2) * w i :=
      ⟨0, by norm_num [B, w, Fin.sum_univ_two]⟩
    exact perronRoot_lt_of_isIrreducible_of_mulVec_le_smul_of_exists_lt hBirr
      hw_nn hw_ne hBw_le hBw_lt
  exact ⟨A, hApos, hAfi, hsort, hQ_norm, hQ_sum, heig, ⟨B, hBmem, hρB_lt⟩, hρA_gt,
    ((sInf_rowPermutedSet_le_perronRoot hBmem).trans_lt hρB_lt).trans hρA_gt⟩

/-- Concrete `3 × 3` counterexample (`A = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]`) showing that full
indecomposability of `A` does not preserve irreducibility after row sorting: `Q * rowSortAsc A` and
`Q * rowSortDesc A` fail to be irreducible for every permutation matrix `Q`. -/
theorem exists_isFullyIndecomposable_not_isIrreducible_rowSort_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      IsFullyIndecomposable A ∧
      (∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.IsPermutationMatrix →
        ¬ (Q * rowSortAsc A).IsIrreducible ∧ ¬ (Q * rowSortDesc A).IsIrreducible) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(0 : ℝ), 1, 1], ![1, 0, 1], ![1, 1, 0]]
  have hA_bounds : ∀ i j : Fin 3, 0 ≤ A i j ∧ A i j ≤ 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hA_row : ∀ i : Fin 3, ∑ k : Fin 3, A i k = 2 := by
    intro i; fin_cases i <;> norm_num [A, Fin.sum_univ_three]
  have hA_col : ∀ j : Fin 3, ∑ k : Fin 3, A k j = 2 := by
    intro j; fin_cases j <;> norm_num [A, Fin.sum_univ_three]
  have hAfi : IsFullyIndecomposable A := by
    rw [isFullyIndecomposable_iff]
    intro P Q hP hQ
    obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def P).mp hP
    obtain ⟨τ, rfl⟩ := (isPermutationMatrix_def Q).mp hQ
    let M : Matrix (Fin 3) (Fin 3) ℝ := σ.permMatrix ℝ * A * τ.permMatrix ℝ
    have hM_eq : ∀ i j, M i j = A (σ i) (τ⁻¹ j) := fun i j ↦ by
      change (σ.permMatrix ℝ * A * τ.permMatrix ℝ) i j = A (σ i) (τ⁻¹ j)
      rw [mul_permMatrix_apply, permMatrix_mul_apply]
    have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦ hM_eq i j ▸ (hA_bounds _ _).1
    refine (isIrreducible_iff_forall_hasAccess hM_nn).mpr fun i j ↦ ⟨2, by omega, ?_⟩
    have hsum4 : ∑ k : Fin 3, (M i k + M k j) = 4 := by
      rw [Finset.sum_add_distrib]
      have hr : ∑ k : Fin 3, M i k = 2 := by
        simp_rw [hM_eq]
        exact (Equiv.sum_comp τ⁻¹ fun k ↦ A (σ i) k).trans (hA_row (σ i))
      have hc : ∑ k : Fin 3, M k j = 2 := by
        simp_rw [hM_eq]
        exact (Equiv.sum_comp σ fun k ↦ A k (τ⁻¹ j)).trans (hA_col (τ⁻¹ j))
      linarith
    have hex : ∃ k : Fin 3, 1 < M i k + M k j := by
      by_contra! hle
      have h3 : ∑ k : Fin 3, (M i k + M k j) ≤ ∑ _k : Fin 3, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ hle k
      norm_num [hsum4] at h3
    obtain ⟨k, hk⟩ := hex
    have hik_le : M i k ≤ 1 := hM_eq i k ▸ (hA_bounds _ _).2
    have hkj_le : M k j ≤ 1 := hM_eq k j ▸ (hA_bounds _ _).2
    have hik_pos : 0 < M i k := by linarith
    have hkj_pos : 0 < M k j := by linarith
    rw [sq, Matrix.mul_apply]
    exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hM_nn i l) (hM_nn l j))
      ⟨k, Finset.mem_univ k, mul_pos hik_pos hkj_pos⟩
  let B_asc : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(0 : ℝ), 1, 1], ![0, 1, 1], ![0, 1, 1]]
  have hsort_asc : rowSortAsc A = B_asc := by
    refine rowSortAsc_eq_of_mem_of_monotone ?_ fun i ↦ Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
    · rw [mem_rowPermutedSet_iff]
      intro i
      fin_cases i
      · exact ⟨1, fun j ↦ by fin_cases j <;> norm_num [A, B_asc]⟩
      · exact ⟨Equiv.swap 0 1,
          fun j ↦ by fin_cases j <;> norm_num [A, B_asc, Equiv.swap_apply_def]⟩
      · exact ⟨Equiv.swap 0 2,
          fun j ↦ by fin_cases j <;> norm_num [A, B_asc, Equiv.swap_apply_def]⟩
    · fin_cases i <;> fin_cases k <;> norm_num [B_asc]
  let B_desc : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 1, 0], ![1, 1, 0], ![1, 1, 0]]
  have hsort_desc : rowSortDesc A = B_desc := by
    refine rowSortDesc_eq_of_mem_of_antitone ?_ fun i ↦ antitone_fin_of_le_succ fun k ↦ ?_
    · rw [mem_rowPermutedSet_iff]
      intro i
      fin_cases i
      · exact ⟨Equiv.swap 0 2,
          fun j ↦ by fin_cases j <;> norm_num [A, B_desc, Equiv.swap_apply_def]⟩
      · exact ⟨Equiv.swap 1 2,
          fun j ↦ by fin_cases j <;> norm_num [A, B_desc, Equiv.swap_apply_def]⟩
      · exact ⟨1, fun j ↦ by fin_cases j <;> norm_num [A, B_desc]⟩
    · fin_cases i <;> fin_cases k <;> norm_num [B_desc]
  refine ⟨A, hAfi, fun Q _ ↦ ⟨?_, ?_⟩⟩
  · refine not_isIrreducible_of_col_zero 0 fun i ↦ ?_
    rw [hsort_asc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by fin_cases k <;> simp [B_asc]
  · refine not_isIrreducible_of_col_zero 2 fun i ↦ ?_
    rw [hsort_desc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by fin_cases k <;> simp [B_desc]

/-- Strictly positive `3 × 3` counterexample (`A = [[6, 6, 6], [1, 1, 11], [10, 10, 10]]`)
refuting single-step strict Perron-root increase: `rowSortAsc A = A`, `Q = 1` is the unique
permutation matrix sorting the Euclidean row norms of `Q * rowSortAsc A` in ascending order, every
Perron eigenvector `x` of `A` satisfies `x 1 < x 0 < x 2` (so `x` is not monotone and `P = swap 0 1`
is the unique permutation matrix making `P *ᵥ x` monotone), yet `perronRoot (P * A) = perronRoot A`.
-/
theorem exists_pos_not_monotone_perronRoot_mul_eq_fin_three :
    ∃ (A P : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i j, 0 < A i j) ∧
      IsFullyIndecomposable A ∧
      rowSortAsc A = A ∧
      (∀ Q : Matrix (Fin 3) (Fin 3) ℝ,
        (Q.IsPermutationMatrix ∧ Monotone fun i ↦ ‖WithLp.toLp 2 ((Q * rowSortAsc A) i)‖) ↔
          Q = 1) ∧
      P.IsPermutationMatrix ∧
      P ≠ 1 ∧
      (∀ x : Fin 3 → ℝ, IsPerronEigenvector A x →
        x 1 < x 0 ∧ x 0 < x 2 ∧ ¬ Monotone x ∧
          ∀ P' : Matrix (Fin 3) (Fin 3) ℝ,
            (P'.IsPermutationMatrix ∧ Monotone (P' *ᵥ x)) ↔ P' = P) ∧
      perronRoot (P * A) = perronRoot A := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(6 : ℝ), 6, 6], ![1, 1, 11], ![10, 10, 10]]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let P : Matrix (Fin 3) (Fin 3) ℝ := σ.permMatrix ℝ
  have hApos : ∀ i j, 0 < A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hAfi : IsFullyIndecomposable A := isFullyIndecomposable_of_pos hApos
  have hAirr : A.IsIrreducible := hAfi.isIrreducible
  have hsort : rowSortAsc A = A := by
    refine rowSortAsc_eq_of_mem_of_monotone (self_mem_rowPermutedSet A)
      fun i ↦ Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
    fin_cases i <;> fin_cases k <;> norm_num [A]
  have hQ_norm : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ,
      (Q.IsPermutationMatrix ∧ Monotone fun i ↦ ‖WithLp.toLp 2 ((Q * rowSortAsc A) i)‖) ↔
        Q = 1 := by
    intro Q
    rw [hsort, ← permMatrix_one]
    refine isPermutationMatrix_and_monotone_rowNorm_iff (σ₀ := 1) ?_ Q
    refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
    fin_cases k <;> norm_num [A, Fin.sum_univ_three]
  have hP_perm : P.IsPermutationMatrix := (isPermutationMatrix_def P).mpr ⟨σ, rfl⟩
  have hP_ne : P ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    norm_num [P, σ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply] at h00
  have hρA_ge : (21 : ℝ) ≤ perronRoot A := by
    let v : Fin 3 → ℝ := ![6, 5, 10]
    have hv_nn : 0 ≤ v := by intro i; fin_cases i <;> norm_num [v]
    have hv_ne : v ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [v] at h0
    refine le_perronRoot_of_smul_le_mulVec (fun i j ↦ (hApos i j).le) hv_nn hv_ne ?_
    intro i; fin_cases i <;> norm_num [A, v, mulVec, dotProduct, Fin.sum_univ_three]
  have heig : ∀ x : Fin 3 → ℝ, IsPerronEigenvector A x →
      x 1 < x 0 ∧ x 0 < x 2 ∧ ¬ Monotone x ∧
        ∀ P' : Matrix (Fin 3) (Fin 3) ℝ,
          (P'.IsPermutationMatrix ∧ Monotone (P' *ᵥ x)) ↔ P' = P := by
    intro x hx
    have hx0 : 0 < x 0 := pos_of_isIrreducible_of_isPerronEigenvector hAirr hx 0
    have hx1 : 0 < x 1 := pos_of_isIrreducible_of_isPerronEigenvector hAirr hx 1
    have hx2 : 0 < x 2 := pos_of_isIrreducible_of_isPerronEigenvector hAirr hx 2
    have h0 : 6 * (x 0 + x 1 + x 2) = perronRoot A * x 0 := by
      have h : (A *ᵥ x) 0 = (perronRoot A • x) 0 := congrFun hx.mulVec_eq 0
      have h' : 6 * x 0 + 6 * x 1 + 6 * x 2 = perronRoot A * x 0 := by
        simpa [A, mulVec, dotProduct, Fin.sum_univ_three] using h
      linarith
    have h1 : (x 0 + x 1 + x 2) + 10 * x 2 = perronRoot A * x 1 := by
      have h : (A *ᵥ x) 1 = (perronRoot A • x) 1 := congrFun hx.mulVec_eq 1
      have h' : 1 * x 0 + 1 * x 1 + 11 * x 2 = perronRoot A * x 1 := by
        simpa [A, mulVec, dotProduct, Fin.sum_univ_three] using h
      linarith
    have h2 : 10 * (x 0 + x 1 + x 2) = perronRoot A * x 2 := by
      have h : (A *ᵥ x) 2 = (perronRoot A • x) 2 := congrFun hx.mulVec_eq 2
      have h' : 10 * x 0 + 10 * x 1 + 10 * x 2 = perronRoot A * x 2 := by
        simpa [A, mulVec, dotProduct, Fin.sum_univ_three] using h
      linarith
    have hlt10 : x 1 < x 0 := by nlinarith
    have hlt02 : x 0 < x 2 := by nlinarith
    have hnot_mono : ¬ Monotone x := fun hm ↦ (hm (by decide : (0 : Fin 3) ≤ 1)).not_gt hlt10
    have hstrict : StrictMono (x ∘ σ) := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
      fin_cases k
      · simpa [Function.comp_apply, σ, Equiv.swap_apply_def] using hlt10
      · simpa [Function.comp_apply, σ, Equiv.swap_apply_def] using hlt02
    exact ⟨hlt10, hlt02, hnot_mono, isPermutationMatrix_and_monotone_mulVec_iff hstrict⟩
  have hρ_eq : perronRoot (P * A) = perronRoot A := by
    obtain ⟨x, hx⟩ := exists_isPerronEigenvector_of_nonneg fun i j ↦ (hApos i j).le
    have hPA_pos : ∀ i j, 0 < (P * A) i j := fun i j ↦ by
      change 0 < (σ.permMatrix ℝ * A) i j
      rw [permMatrix_mul_apply]
      exact hApos (σ i) j
    have hPA_irr : (P * A).IsIrreducible := isIrreducible_of_pos_fin hPA_pos
    have hPx_nn : 0 ≤ P *ᵥ x := fun i ↦ by
      change 0 ≤ (σ.permMatrix ℝ *ᵥ x) i
      rw [permMatrix_mulVec]
      exact hx.nonneg (σ i)
    have hPx_ne : P *ᵥ x ≠ 0 := isPermutationMatrix_mulVec_ne_zero hP_perm hx.ne_zero
    have hAPx : A *ᵥ (P *ᵥ x) = A *ᵥ x := by
      change A *ᵥ (σ.permMatrix ℝ *ᵥ x) = A *ᵥ x
      rw [permMatrix_mulVec]
      ext i
      have hcol : A i 0 = A i 1 := by fin_cases i <;> norm_num [A]
      simp only [mulVec, dotProduct, Fin.sum_univ_three, Function.comp_apply, σ,
        Equiv.swap_apply_def, hcol]
      norm_num
      ring
    have hPAPx : (P * A) *ᵥ (P *ᵥ x) = perronRoot A • (P *ᵥ x) := by
      rw [← mulVec_mulVec, hAPx, hx.mulVec_eq, mulVec_smul]
    exact (isPerronEigenvector_of_isIrreducible_mulVec_eq_smul hPA_irr hPx_nn hPx_ne hPAPx).1.symm
  exact ⟨A, P, hApos, hAfi, hsort, hQ_norm, hP_perm, hP_ne, heig, hρ_eq⟩

end Counterexamples

end Papers.arxiv_2209_01991
