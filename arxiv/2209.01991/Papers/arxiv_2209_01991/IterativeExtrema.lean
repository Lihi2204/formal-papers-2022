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

import Mathlib.Algebra.Order.Rearrangement

/-!
# Stopping Optimality, Step Dichotomies, and Finite Termination of Iterative Extrema Algorithms

Unconditional stopping optimality and step monotonicity over entrywise nonnegative matrices, sharp
two-case non-terminal step dichotomies under irreducibility, bounded finite termination in at most
`n!` non-terminal updates (`≤ n! + 1` loop iterations), and a concrete strictly positive `Fin 2`
witness with strict separation `sInf < perronRoot < sSup` for the iterative row-permutation
algorithms on `Papers.arxiv_2209_01991.rowPermutedSet`.

## Main declarations

* `Papers.arxiv_2209_01991.perronRoot_rowSortAsc_mul_eq_sSup_of_monotone`,
  `Papers.arxiv_2209_01991.IsFullyIndecomposable.perronRoot_rowSortAsc_mul_eq_sSup_of_monotone`,
  `Papers.arxiv_2209_01991.perronRoot_rowSortDesc_mul_eq_sInf_of_monotone`,
  `Papers.arxiv_2209_01991.IsFullyIndecomposable.perronRoot_rowSortDesc_mul_eq_sInf_of_monotone`,
  `Papers.arxiv_2209_01991.IsMaxExecTrace.perronRoot_eq_sSup_of_eq_one`,
  `Papers.arxiv_2209_01991.IsMinExecTrace.perronRoot_eq_sInf_of_eq_one`,
  `Papers.arxiv_2209_01991.perronRoot_le_perronRoot_mul_of_monotone_mulVec`.
* `Papers.arxiv_2209_01991.perronRoot_lt_or_eq_and_forall_monotone_rowSortAsc`,
  `Papers.arxiv_2209_01991.ne_one_and_perronRoot_lt_or_eq_rowSortAsc`,
  `Papers.arxiv_2209_01991.perronRoot_mul_le_perronRoot_of_monotone_mulVec`,
  `Papers.arxiv_2209_01991.perronRoot_lt_or_eq_and_forall_monotone_rowSortDesc`,
  `Papers.arxiv_2209_01991.ne_one_and_perronRoot_lt_or_eq_rowSortDesc`,
  `Papers.arxiv_2209_01991.le_factorial_of_isMaxIterStep_ne_one`,
  `Papers.arxiv_2209_01991.le_factorial_of_isMinIterStep_ne_one`,
  `Papers.arxiv_2209_01991.IsMaxExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sSup`,
`Papers.arxiv_2209_01991.IsMaxExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sSup_of_pos`,
  `Papers.arxiv_2209_01991.exists_isMaxExecTrace_and_forall_terminates_of_pos`,
  `Papers.arxiv_2209_01991.IsMinExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sInf`,
`Papers.arxiv_2209_01991.IsMinExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sInf_of_pos`,
  `Papers.arxiv_2209_01991.exists_isMinExecTrace_and_forall_terminates_of_pos`,
  `Papers.arxiv_2209_01991.pos_and_sInf_lt_perronRoot_lt_sSup_fin_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.01991v1`), Section 4
(lines 999–1110):
* Validity and finite termination of Algorithm 1 (`\label{a:max}`, lines 1047–1053):
  `Papers.arxiv_2209_01991.perronRoot_rowSortAsc_mul_eq_sSup_of_monotone`,
  `Papers.arxiv_2209_01991.IsFullyIndecomposable.perronRoot_rowSortAsc_mul_eq_sSup_of_monotone`,
  `Papers.arxiv_2209_01991.IsMaxExecTrace.perronRoot_eq_sSup_of_eq_one`,
  `Papers.arxiv_2209_01991.perronRoot_le_perronRoot_mul_of_monotone_mulVec`,
  `Papers.arxiv_2209_01991.perronRoot_lt_or_eq_and_forall_monotone_rowSortAsc`,
  `Papers.arxiv_2209_01991.ne_one_and_perronRoot_lt_or_eq_rowSortAsc`,
  `Papers.arxiv_2209_01991.le_factorial_of_isMaxIterStep_ne_one`,
  `Papers.arxiv_2209_01991.IsMaxExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sSup`,
`Papers.arxiv_2209_01991.IsMaxExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sSup_of_pos`,
  `Papers.arxiv_2209_01991.exists_isMaxExecTrace_and_forall_terminates_of_pos`.
* Validity and finite termination of repaired Algorithm 2 (`\label{a:min}`, line 1109):
  `Papers.arxiv_2209_01991.perronRoot_rowSortDesc_mul_eq_sInf_of_monotone`,
  `Papers.arxiv_2209_01991.IsFullyIndecomposable.perronRoot_rowSortDesc_mul_eq_sInf_of_monotone`,
  `Papers.arxiv_2209_01991.IsMinExecTrace.perronRoot_eq_sInf_of_eq_one`,
  `Papers.arxiv_2209_01991.perronRoot_mul_le_perronRoot_of_monotone_mulVec`,
  `Papers.arxiv_2209_01991.perronRoot_lt_or_eq_and_forall_monotone_rowSortDesc`,
  `Papers.arxiv_2209_01991.ne_one_and_perronRoot_lt_or_eq_rowSortDesc`,
  `Papers.arxiv_2209_01991.le_factorial_of_isMinIterStep_ne_one`,
  `Papers.arxiv_2209_01991.IsMinExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sInf`,
`Papers.arxiv_2209_01991.IsMinExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sInf_of_pos`,
  `Papers.arxiv_2209_01991.exists_isMinExecTrace_and_forall_terminates_of_pos`.

## Formalization Notes

Two mathematical errata in Section 4 (together with minor Step 2 wording ambiguities in lines 1006
and 1029, where `QC` denotes `Q C_0` prior to `C := Q C_0` and line 1029 writes "Euclidean norms of
the row sums"):

1. **Algorithm 2 sorting direction in Steps 6–7 (lines 1033–1035)**: Algorithm 2 places each row of
   `C_0 = rowSortDesc A` in descending (`Antitone`) order in Step 1, but Steps 6–7 test whether the
   Perron eigenvector `x` of `C` is in descending order and permute `P *ᵥ x` into descending order.
   Descending `x` aligns `x` *similarly* with the descending rows of `C`, which increases rather
   than decreases `perronRoot`. Attaining `sInf (perronRoot '' rowPermutedSet A)` via the opposite
   row-ordering criterion (`x k < x j → C i j ≤ C i k`) requires `x` and `P *ᵥ x` to be sorted in
   *ascending* (`Monotone`) order in Steps 6–7 (`Papers.arxiv_2209_01991.IsMinIterStep`,
   `Papers.arxiv_2209_01991.perronRoot_rowSortDesc_mul_eq_sInf_of_monotone`).
2. **Irreducibility preservation and single-step tie equality before termination (lines 1004, 1027,
   1049–1053, 1109)**: Full indecomposability (`Papers.arxiv_2209_01991.IsFullyIndecomposable`)
   requires `P * A * Q` to be irreducible for a *shared* column permutation `Q`, whereas independent
   per-row sorting in `rowSortAsc A` and `rowSortDesc A` need not preserve irreducibility of
   `Q * C_0`. Moreover, even when `∀ i j, 0 < A i j` (so `Q * C_0` is irreducible for every
   permutation matrix `Q`), a non-terminal step with `¬ Monotone x` and `Monotone (P *ᵥ x)` can
   satisfy `(P * C) *ᵥ (P *ᵥ x) = perronRoot C • (P *ᵥ x)` in every coordinate when all rows of `C`
   are constant across the indices where `x` violates monotonicity, giving
   `perronRoot (P * C) = perronRoot C` rather than strict inequality. When `P * C` is irreducible,
   however, equality forces `P *ᵥ x` to be a Perron eigenvector of `P * C`, and uniqueness of the
   Perron eigenvector up to positive scalar forces *every* Perron eigenvector of `P * C` to be
   `Monotone`, so the very next iteration sets `P = 1` and halts. Hence whenever
   `∀ Q, Q.IsPermutationMatrix → (Q * C_0).IsIrreducible` (in particular whenever
   `∀ i j, 0 < A i j`), every execution trace halts in at most `n!` non-terminal steps (`≤ n! + 1`
   loop iterations) at the global extremum over `rowPermutedSet A`.
-/

public section

namespace Papers.arxiv_2209_01991

open Matrix
open scoped Matrix

/-! ### 1. Unconditional stopping optimality and step monotonicity -/

section StoppingAndMonotonicity

variable {n : ℕ}

private theorem permMatrix_mul_row (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : (σ.permMatrix ℝ * A) i = A (σ i) := by
  ext j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro k _ hk
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hk.symm]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

private theorem permMatrix_mulVec_apply (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    (σ.permMatrix ℝ *ᵥ x) i = x (σ i) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (σ i)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro k _ hk
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hk.symm]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

private theorem mul_nonneg_of_isPermutationMatrix {Q M : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsPermutationMatrix) (hM : ∀ i j, 0 ≤ M i j) (i j : Fin n) :
    0 ≤ (Q * M) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (isPermutationMatrix_nonneg hQ i k) (hM k j)

private theorem mulVec_nonneg_of_isPermutationMatrix {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsPermutationMatrix) {x : Fin n → ℝ} (hx : 0 ≤ x) : 0 ≤ P *ᵥ x := fun i ↦ by
  rw [Pi.zero_apply, mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (isPermutationMatrix_nonneg hP i j) (hx j)

private theorem monotone_row_of_mul_rowSortAsc {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsPermutationMatrix) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Monotone ((Q * rowSortAsc A) i) := by
  obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def Q).mp hQ
  rw [permMatrix_mul_row]
  exact monotone_rowSortAsc A (σ i)

private theorem antitone_row_of_mul_rowSortDesc {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsPermutationMatrix) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Antitone ((Q * rowSortDesc A) i) := by
  obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def Q).mp hQ
  rw [permMatrix_mul_row]
  exact antitone_rowSortDesc A (σ i)

/-- **Unconditional stopping optimality for the maximizing algorithm**: if `A` is entrywise
nonnegative, `Q` is a permutation matrix, and `Q * rowSortAsc A` admits a monotone Perron
eigenvector `x`, then `rowSortAsc A * Q` belongs to `rowPermutedSet A` and attains the maximum
Perron root over `rowPermutedSet A`. -/
theorem perronRoot_rowSortAsc_mul_eq_sSup_of_monotone {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hQ : Q.IsPermutationMatrix) {x : Fin n → ℝ}
    (hx : IsPerronEigenvector (Q * rowSortAsc A) x) (hmono : Monotone x) :
    rowSortAsc A * Q ∈ rowPermutedSet A ∧
      perronRoot (rowSortAsc A * Q) = sSup (perronRoot '' rowPermutedSet A) := by
  have hC₀_nn : ∀ i j, 0 ≤ rowSortAsc A i j := nonneg_rowSortAsc hA
  have hC_nn : ∀ i j, 0 ≤ (Q * rowSortAsc A) i j := mul_nonneg_of_isPermutationMatrix hQ hC₀_nn
  have hord : ∀ i j k : Fin n, x k < x j → (Q * rowSortAsc A) i k ≤ (Q * rowSortAsc A) i j := by
    intro i j k hlt
    have hkj : k ≤ j := le_of_not_ge fun hjk ↦ (hmono hjk).not_gt hlt
    exact monotone_row_of_mul_rowSortAsc hQ A i hkj
  refine ⟨mul_mem_rowPermutedSet_of_isPermutationMatrix (rowSortAsc_mem_rowPermutedSet A) hQ, ?_⟩
  rw [← perronRoot_mul_eq_of_isPermutationMatrix hC₀_nn hQ,
    hx.perronRoot_eq_sSup_rowPermutedSet_of_lt_imp_le hC_nn hord,
    sSup_perronRoot_rowPermutedSet_mul_eq hC₀_nn hQ, rowPermutedSet_rowSortAsc]

/-- Stopping optimality for the maximizing algorithm on a fully indecomposable matrix `A`. -/
theorem IsFullyIndecomposable.perronRoot_rowSortAsc_mul_eq_sSup_of_monotone
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hA : IsFullyIndecomposable A) (hQ : Q.IsPermutationMatrix)
    {x : Fin n → ℝ} (hx : IsPerronEigenvector (Q * rowSortAsc A) x) (hmono : Monotone x) :
    rowSortAsc A * Q ∈ rowPermutedSet A ∧
      perronRoot (rowSortAsc A * Q) = sSup (perronRoot '' rowPermutedSet A) :=
  Papers.arxiv_2209_01991.perronRoot_rowSortAsc_mul_eq_sSup_of_monotone hA.nonneg hQ hx hmono

/-- **Unconditional stopping optimality for the repaired minimizing algorithm**: if `A` is entrywise
nonnegative, `Q` is a permutation matrix, and `Q * rowSortDesc A` admits a monotone Perron
eigenvector `x`, then `rowSortDesc A * Q` belongs to `rowPermutedSet A` and attains the minimum
Perron root over `rowPermutedSet A`. -/
theorem perronRoot_rowSortDesc_mul_eq_sInf_of_monotone {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hQ : Q.IsPermutationMatrix) {x : Fin n → ℝ}
    (hx : IsPerronEigenvector (Q * rowSortDesc A) x) (hmono : Monotone x) :
    rowSortDesc A * Q ∈ rowPermutedSet A ∧
      perronRoot (rowSortDesc A * Q) = sInf (perronRoot '' rowPermutedSet A) := by
  have hC₀_nn : ∀ i j, 0 ≤ rowSortDesc A i j := nonneg_rowSortDesc hA
  have hC_nn : ∀ i j, 0 ≤ (Q * rowSortDesc A) i j := mul_nonneg_of_isPermutationMatrix hQ hC₀_nn
  have hord : ∀ i j k : Fin n, x k < x j → (Q * rowSortDesc A) i j ≤ (Q * rowSortDesc A) i k := by
    intro i j k hlt
    have hkj : k ≤ j := le_of_not_ge fun hjk ↦ (hmono hjk).not_gt hlt
    exact antitone_row_of_mul_rowSortDesc hQ A i hkj
  refine ⟨mul_mem_rowPermutedSet_of_isPermutationMatrix (rowSortDesc_mem_rowPermutedSet A) hQ, ?_⟩
  rw [← perronRoot_mul_eq_of_isPermutationMatrix hC₀_nn hQ,
    hx.perronRoot_eq_sInf_rowPermutedSet_of_lt_imp_ge hC_nn hord,
    sInf_perronRoot_rowPermutedSet_mul_eq hC₀_nn hQ, rowPermutedSet_rowSortDesc]

/-- Stopping optimality for the repaired minimizing algorithm on a fully indecomposable matrix
`A`. -/
theorem IsFullyIndecomposable.perronRoot_rowSortDesc_mul_eq_sInf_of_monotone
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hA : IsFullyIndecomposable A) (hQ : Q.IsPermutationMatrix)
    {x : Fin n → ℝ} (hx : IsPerronEigenvector (Q * rowSortDesc A) x) (hmono : Monotone x) :
    rowSortDesc A * Q ∈ rowPermutedSet A ∧
      perronRoot (rowSortDesc A * Q) = sInf (perronRoot '' rowPermutedSet A) :=
  Papers.arxiv_2209_01991.perronRoot_rowSortDesc_mul_eq_sInf_of_monotone hA.nonneg hQ hx hmono

/-- Whenever an `IsMaxExecTrace` on an entrywise nonnegative matrix `A` reaches `Pseq k = 1`, the
output matrix `rowSortAsc A * Qseq (k + 1)` equals `rowSortAsc A * Qseq k`, belongs to
`rowPermutedSet A`, and attains `sSup (perronRoot '' rowPermutedSet A)`. -/
theorem IsMaxExecTrace.perronRoot_eq_sSup_of_eq_one {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (htrace : IsMaxExecTrace A Qseq Pseq) {k : ℕ} (hk : Pseq k = 1) :
    Qseq (k + 1) = Qseq k ∧
      rowSortAsc A * Qseq (k + 1) ∈ rowPermutedSet A ∧
      perronRoot (rowSortAsc A * Qseq (k + 1)) = sSup (perronRoot '' rowPermutedSet A) := by
  obtain ⟨⟨x, hx, hmono⟩, hQeq⟩ := ((isMaxExecTrace_iff.mp htrace).2 k).exists_monotone_of_eq_one hk
  rw [hQeq]
  exact ⟨rfl, perronRoot_rowSortAsc_mul_eq_sSup_of_monotone hA
    (htrace.isPermutationMatrix_qseq k) hx hmono⟩

/-- Whenever an `IsMinExecTrace` on an entrywise nonnegative matrix `A` reaches `Pseq k = 1`, the
output matrix `rowSortDesc A * Qseq (k + 1)` equals `rowSortDesc A * Qseq k`, belongs to
`rowPermutedSet A`, and attains `sInf (perronRoot '' rowPermutedSet A)`. -/
theorem IsMinExecTrace.perronRoot_eq_sInf_of_eq_one {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (htrace : IsMinExecTrace A Qseq Pseq) {k : ℕ} (hk : Pseq k = 1) :
    Qseq (k + 1) = Qseq k ∧
      rowSortDesc A * Qseq (k + 1) ∈ rowPermutedSet A ∧
      perronRoot (rowSortDesc A * Qseq (k + 1)) = sInf (perronRoot '' rowPermutedSet A) := by
  obtain ⟨⟨x, hx, hmono⟩, hQeq⟩ := ((isMinExecTrace_iff.mp htrace).2 k).exists_monotone_of_eq_one hk
  rw [hQeq]
  exact ⟨rfl, perronRoot_rowSortDesc_mul_eq_sInf_of_monotone hA
    (htrace.isPermutationMatrix_qseq k) hx hmono⟩

private theorem smul_le_mulVec_of_monotone_mulVec {A Q P : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsPermutationMatrix) {x : Fin n → ℝ}
    (hx : IsPerronEigenvector (Q * rowSortAsc A) x) (hP : P.IsPermutationMatrix)
    (hPx : Monotone (P *ᵥ x)) :
    perronRoot (Q * rowSortAsc A) • (P *ᵥ x) ≤ (P * (Q * rowSortAsc A)) *ᵥ (P *ᵥ x) := by
  obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def P).mp hP
  intro i
  let y : Fin n → ℝ := σ.permMatrix ℝ *ᵥ x
  have hrow := monotone_row_of_mul_rowSortAsc hQ A (σ i)
  have hmv : Monovary ((Q * rowSortAsc A) (σ i)) y := hrow.monovary hPx
  have hx_eq : ∀ j : Fin n, x j = y (σ⁻¹ j) := fun j ↦ by
    dsimp [y]
    rw [permMatrix_mulVec_apply, Equiv.apply_symm_apply]
  calc (perronRoot (Q * rowSortAsc A) • y) i
      = perronRoot (Q * rowSortAsc A) * x (σ i) := by
          simp [y, Pi.smul_apply, smul_eq_mul, permMatrix_mulVec_apply]
    _ = ((Q * rowSortAsc A) *ᵥ x) (σ i) := (congrFun hx.mulVec_eq (σ i)).symm
    _ = ∑ j, (Q * rowSortAsc A) (σ i) j * y (σ⁻¹ j) := by
          rw [mulVec, dotProduct]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hx_eq j]
    _ ≤ ∑ j, (Q * rowSortAsc A) (σ i) j * y j :=
          hmv.sum_mul_comp_perm_le_sum_mul
    _ = ((σ.permMatrix ℝ * (Q * rowSortAsc A)) *ᵥ y) i := by
          simp [mulVec, dotProduct, permMatrix_mul_row]

/-- **Unconditional step monotonicity for the maximizing algorithm**: if `A` is entrywise
nonnegative, `Q` and `P` are permutation matrices, `x` is a Perron eigenvector of
`Q * rowSortAsc A`, and `P *ᵥ x` is monotone, then
`perronRoot (Q * rowSortAsc A) ≤ perronRoot (P * (Q * rowSortAsc A))`. -/
theorem perronRoot_le_perronRoot_mul_of_monotone_mulVec {A Q P : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hQ : Q.IsPermutationMatrix) {x : Fin n → ℝ}
    (hx : IsPerronEigenvector (Q * rowSortAsc A) x) (hP : P.IsPermutationMatrix)
    (hPx : Monotone (P *ᵥ x)) :
    perronRoot (Q * rowSortAsc A) ≤ perronRoot (P * (Q * rowSortAsc A)) := by
  have hPC_nn : ∀ i j, 0 ≤ (P * (Q * rowSortAsc A)) i j :=
    mul_nonneg_of_isPermutationMatrix hP
      (mul_nonneg_of_isPermutationMatrix hQ (nonneg_rowSortAsc hA))
  exact le_perronRoot_of_smul_le_mulVec hPC_nn
    (mulVec_nonneg_of_isPermutationMatrix hP hx.nonneg)
    (isPermutationMatrix_mulVec_ne_zero hP hx.ne_zero)
    (smul_le_mulVec_of_monotone_mulVec hQ hx hP hPx)

end StoppingAndMonotonicity

/-! ### 2. Sharp two-case step dichotomy and bounded finite termination -/

section DichotomyAndTermination

variable {n : ℕ}

/-- **Two-case step dichotomy for the maximizing algorithm**: if `A` is entrywise nonnegative, `Q`
and `P` are permutation matrices, `x` is a Perron eigenvector of `Q * rowSortAsc A`, `P *ᵥ x` is
monotone, and `P * (Q * rowSortAsc A)` is irreducible, then either the Perron root strictly
increases (`perronRoot (Q * rowSortAsc A) < perronRoot (P * (Q * rowSortAsc A))`), or equality holds
and *every* Perron eigenvector of `P * (Q * rowSortAsc A)` is monotone. -/
theorem perronRoot_lt_or_eq_and_forall_monotone_rowSortAsc {A Q P : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hQ : Q.IsPermutationMatrix) {x : Fin n → ℝ}
    (hx : IsPerronEigenvector (Q * rowSortAsc A) x) (hP : P.IsPermutationMatrix)
    (hPx : Monotone (P *ᵥ x)) (hirr : (P * (Q * rowSortAsc A)).IsIrreducible) :
    perronRoot (Q * rowSortAsc A) < perronRoot (P * (Q * rowSortAsc A)) ∨
      (perronRoot (P * (Q * rowSortAsc A)) = perronRoot (Q * rowSortAsc A) ∧
        ∀ y, IsPerronEigenvector (P * (Q * rowSortAsc A)) y → Monotone y) := by
  have hle := perronRoot_le_perronRoot_mul_of_monotone_mulVec hA hQ hx hP hPx
  rcases hle.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq.symm, fun y hy ↦ ?_⟩
    have hPx_nn : 0 ≤ P *ᵥ x := mulVec_nonneg_of_isPermutationMatrix hP hx.nonneg
    have hPx_ne : P *ᵥ x ≠ 0 := isPermutationMatrix_mulVec_ne_zero hP hx.ne_zero
    have hsub := smul_le_mulVec_of_monotone_mulVec hQ hx hP hPx
    have heig : (P * (Q * rowSortAsc A)) *ᵥ (P *ᵥ x) =
        perronRoot (P * (Q * rowSortAsc A)) • (P *ᵥ x) := by
      rw [← heq]
      ext i
      refine le_antisymm ?_ (hsub i)
      by_contra! hlt_i
      have hstrict := lt_perronRoot_of_isIrreducible_of_smul_le_mulVec_of_exists_lt
        hirr hPx_nn hPx_ne hsub
        ⟨i, by simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hlt_i⟩
      exact hstrict.ne heq
    have hPx_perron : IsPerronEigenvector (P * (Q * rowSortAsc A)) (P *ᵥ x) :=
      isPerronEigenvector_iff.mpr ⟨hPx_nn, hPx_ne, heig⟩
    exact monotone_of_isIrreducible_of_isPerronEigenvector hirr hPx_perron hPx hy

/-- **Non-terminal step dichotomy for the maximizing algorithm**: when `¬ Monotone x` and
`Monotone (P *ᵥ x)`, necessarily `P ≠ 1`, and if `P * (Q * rowSortAsc A)` is irreducible then either
`perronRoot` strictly increases or equality holds and every Perron eigenvector of
`P * (Q * rowSortAsc A)` is already monotone. -/
theorem ne_one_and_perronRoot_lt_or_eq_rowSortAsc {A Q P : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hQ : Q.IsPermutationMatrix) {x : Fin n → ℝ}
    (hx : IsPerronEigenvector (Q * rowSortAsc A) x) (hnot : ¬ Monotone x)
    (hP : P.IsPermutationMatrix) (hPx : Monotone (P *ᵥ x))
    (hirr : (P * (Q * rowSortAsc A)).IsIrreducible) :
    P ≠ 1 ∧
      (perronRoot (Q * rowSortAsc A) < perronRoot (P * (Q * rowSortAsc A)) ∨
        (perronRoot (P * (Q * rowSortAsc A)) = perronRoot (Q * rowSortAsc A) ∧
          ∀ y, IsPerronEigenvector (P * (Q * rowSortAsc A)) y → Monotone y)) := by
  refine ⟨?_, perronRoot_lt_or_eq_and_forall_monotone_rowSortAsc hA hQ hx hP hPx hirr⟩
  rintro rfl
  rw [one_mulVec] at hPx
  exact hnot hPx

private theorem mulVec_le_smul_of_monotone_mulVec {A Q P : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsPermutationMatrix) {x : Fin n → ℝ}
    (hx : IsPerronEigenvector (Q * rowSortDesc A) x) (hP : P.IsPermutationMatrix)
    (hPx : Monotone (P *ᵥ x)) :
    (P * (Q * rowSortDesc A)) *ᵥ (P *ᵥ x) ≤ perronRoot (Q * rowSortDesc A) • (P *ᵥ x) := by
  obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def P).mp hP
  intro i
  let y : Fin n → ℝ := σ.permMatrix ℝ *ᵥ x
  have hrow := antitone_row_of_mul_rowSortDesc hQ A (σ i)
  have hav : Antivary ((Q * rowSortDesc A) (σ i)) y := hrow.antivary hPx
  have hx_eq : ∀ j : Fin n, x j = y (σ⁻¹ j) := fun j ↦ by
    dsimp [y]
    rw [permMatrix_mulVec_apply, Equiv.apply_symm_apply]
  calc ((σ.permMatrix ℝ * (Q * rowSortDesc A)) *ᵥ y) i
      = ∑ j, (Q * rowSortDesc A) (σ i) j * y j := by
          simp [mulVec, dotProduct, permMatrix_mul_row]
    _ ≤ ∑ j, (Q * rowSortDesc A) (σ i) j * y (σ⁻¹ j) :=
          hav.sum_mul_le_sum_mul_comp_perm
    _ = ((Q * rowSortDesc A) *ᵥ x) (σ i) := by
          rw [mulVec, dotProduct]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hx_eq j]
    _ = (perronRoot (Q * rowSortDesc A) • y) i := by
          rw [congrFun hx.mulVec_eq (σ i)]
          simp [y, Pi.smul_apply, smul_eq_mul, permMatrix_mulVec_apply]

/-- **Step monotonicity for the repaired minimizing algorithm**: if `A` is entrywise nonnegative,
`Q` and `P` are permutation matrices, `Q * rowSortDesc A` is irreducible with Perron eigenvector
`x`, and `P *ᵥ x` is monotone, then
`perronRoot (P * (Q * rowSortDesc A)) ≤ perronRoot (Q * rowSortDesc A)`. -/
theorem perronRoot_mul_le_perronRoot_of_monotone_mulVec {A Q P : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hQ : Q.IsPermutationMatrix)
    (hirrC : (Q * rowSortDesc A).IsIrreducible) {x : Fin n → ℝ}
    (hx : IsPerronEigenvector (Q * rowSortDesc A) x) (hP : P.IsPermutationMatrix)
    (hPx : Monotone (P *ᵥ x)) :
    perronRoot (P * (Q * rowSortDesc A)) ≤ perronRoot (Q * rowSortDesc A) := by
  have hPC_nn : ∀ i j, 0 ≤ (P * (Q * rowSortDesc A)) i j :=
    mul_nonneg_of_isPermutationMatrix hP
      (mul_nonneg_of_isPermutationMatrix hQ (nonneg_rowSortDesc hA))
  have hPx_pos : ∀ i, 0 < (P *ᵥ x) i := by
    obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def P).mp hP
    intro i
    rw [permMatrix_mulVec_apply]
    exact pos_of_isIrreducible_of_isPerronEigenvector hirrC hx (σ i)
  exact perronRoot_le_of_mulVec_le_smul hPC_nn hPx_pos
    (isPermutationMatrix_mulVec_ne_zero hP hx.ne_zero)
    (mulVec_le_smul_of_monotone_mulVec hQ hx hP hPx)

/-- **Two-case step dichotomy for the repaired minimizing algorithm**: if `A` is entrywise
nonnegative, `Q` and `P` are permutation matrices, `Q * rowSortDesc A` and
`P * (Q * rowSortDesc A)` are irreducible, `x` is a Perron eigenvector of `Q * rowSortDesc A`, and
`P *ᵥ x` is monotone, then `perronRoot (P * (Q * rowSortDesc A)) ≤ perronRoot (Q * rowSortDesc A)`,
and either strict inequality holds or equality holds and *every* Perron eigenvector of
`P * (Q * rowSortDesc A)` is monotone. -/
theorem perronRoot_lt_or_eq_and_forall_monotone_rowSortDesc {A Q P : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hQ : Q.IsPermutationMatrix)
    (hirrC : (Q * rowSortDesc A).IsIrreducible)
    (hirrPC : (P * (Q * rowSortDesc A)).IsIrreducible) {x : Fin n → ℝ}
    (hx : IsPerronEigenvector (Q * rowSortDesc A) x) (hP : P.IsPermutationMatrix)
    (hPx : Monotone (P *ᵥ x)) :
    perronRoot (P * (Q * rowSortDesc A)) ≤ perronRoot (Q * rowSortDesc A) ∧
      (perronRoot (P * (Q * rowSortDesc A)) < perronRoot (Q * rowSortDesc A) ∨
        (perronRoot (P * (Q * rowSortDesc A)) = perronRoot (Q * rowSortDesc A) ∧
          ∀ y, IsPerronEigenvector (P * (Q * rowSortDesc A)) y → Monotone y)) := by
  have hle := perronRoot_mul_le_perronRoot_of_monotone_mulVec hA hQ hirrC hx hP hPx
  refine ⟨hle, ?_⟩
  rcases hle.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, fun y hy ↦ ?_⟩
    have hPx_nn : 0 ≤ P *ᵥ x := mulVec_nonneg_of_isPermutationMatrix hP hx.nonneg
    have hPx_ne : P *ᵥ x ≠ 0 := isPermutationMatrix_mulVec_ne_zero hP hx.ne_zero
    have hsup := mulVec_le_smul_of_monotone_mulVec hQ hx hP hPx
    have heig : (P * (Q * rowSortDesc A)) *ᵥ (P *ᵥ x) =
        perronRoot (P * (Q * rowSortDesc A)) • (P *ᵥ x) := by
      rw [heq]
      ext i
      refine le_antisymm (hsup i) ?_
      by_contra! hlt_i
      have hstrict := perronRoot_lt_of_isIrreducible_of_mulVec_le_smul_of_exists_lt
        hirrPC hPx_nn hPx_ne hsup
        ⟨i, by simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hlt_i⟩
      exact hstrict.ne heq
    have hPx_perron : IsPerronEigenvector (P * (Q * rowSortDesc A)) (P *ᵥ x) :=
      isPerronEigenvector_iff.mpr ⟨hPx_nn, hPx_ne, heig⟩
    exact monotone_of_isIrreducible_of_isPerronEigenvector hirrPC hPx_perron hPx hy

/-- **Non-terminal step dichotomy for the repaired minimizing algorithm**: when `¬ Monotone x` and
`Monotone (P *ᵥ x)`, necessarily `P ≠ 1`, `perronRoot` is nonincreasing, and under irreducibility of
`Q * rowSortDesc A` and `P * (Q * rowSortDesc A)` either `perronRoot` strictly decreases or equality
holds and every Perron eigenvector of `P * (Q * rowSortDesc A)` is already monotone. -/
theorem ne_one_and_perronRoot_lt_or_eq_rowSortDesc {A Q P : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hQ : Q.IsPermutationMatrix)
    (hirrC : (Q * rowSortDesc A).IsIrreducible)
    (hirrPC : (P * (Q * rowSortDesc A)).IsIrreducible) {x : Fin n → ℝ}
    (hx : IsPerronEigenvector (Q * rowSortDesc A) x) (hnot : ¬ Monotone x)
    (hP : P.IsPermutationMatrix) (hPx : Monotone (P *ᵥ x)) :
    P ≠ 1 ∧ perronRoot (P * (Q * rowSortDesc A)) ≤ perronRoot (Q * rowSortDesc A) ∧
      (perronRoot (P * (Q * rowSortDesc A)) < perronRoot (Q * rowSortDesc A) ∨
        (perronRoot (P * (Q * rowSortDesc A)) = perronRoot (Q * rowSortDesc A) ∧
          ∀ y, IsPerronEigenvector (P * (Q * rowSortDesc A)) y → Monotone y)) := by
  refine ⟨?_, perronRoot_lt_or_eq_and_forall_monotone_rowSortDesc hA hQ hirrC hirrPC hx hP hPx⟩
  rintro rfl
  rw [one_mulVec] at hPx
  exact hnot hPx

private theorem le_factorial_of_iterStep_prefix {C₀ : Matrix (Fin n) (Fin n) ℝ}
    {rel : ℝ → ℝ → Prop} (htrans : ∀ {a b c}, rel a b → rel b c → rel a c)
    (hirrefl : ∀ a, ¬ rel a a)
    (hdich : ∀ {Q P : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ},
      Q.IsPermutationMatrix → IsPerronEigenvector (Q * C₀) x → ¬ Monotone x →
        P.IsPermutationMatrix → Monotone (P *ᵥ x) →
        rel (perronRoot (Q * C₀)) (perronRoot ((P * Q) * C₀)) ∨
          ∀ y, IsPerronEigenvector ((P * Q) * C₀) y → Monotone y)
    {m : ℕ} {Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hQ0 : (Qseq 0).IsPermutationMatrix)
    (hstep : ∀ t < m, IsMaxIterStep C₀ (Qseq t) (Pseq t) (Qseq (t + 1)))
    (hne : ∀ t < m, Pseq t ≠ 1) : m ≤ n.factorial := by
  have hQperm : ∀ t ≤ m, (Qseq t).IsPermutationMatrix := by
    intro t ht
    induction t with
    | zero => exact hQ0
    | succ t ih =>
      exact (hstep t (Nat.lt_of_succ_le ht)).next_isPermutationMatrix (ih (Nat.le_of_succ_le ht))
  have hrel_step : ∀ t, t + 1 < m →
      rel (perronRoot (Qseq t * C₀)) (perronRoot (Qseq (t + 1) * C₀)) := by
    intro t ht1
    have ht : t < m := Nat.lt_of_succ_lt ht1
    obtain ⟨⟨x, hx, hnot, hP, hPx⟩, hQnext⟩ :=
      (hstep t ht).exists_not_monotone_of_ne_one (hne t ht)
    rw [hQnext]
    rcases hdich (hQperm t ht.le) hx hnot hP hPx with hstrict | hall
    · exact hstrict
    · obtain ⟨⟨y, hy, hnoty, _, _⟩, _⟩ :=
        (hstep (t + 1) ht1).exists_not_monotone_of_ne_one (hne (t + 1) ht1)
      rw [hQnext] at hy
      exact absurd (hall y hy) hnoty
  have hrel_lt : ∀ {i j : ℕ}, i < j → j < m →
      rel (perronRoot (Qseq i * C₀)) (perronRoot (Qseq j * C₀)) := by
    intro i j hij hjm
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hij'
      · exact hrel_step i hjm
      · exact htrans (ih hij' (Nat.lt_of_succ_lt hjm)) (hrel_step j hjm)
  classical
  choose σ hσ using fun i : Fin m ↦
    (isPermutationMatrix_def (Qseq i.1)).mp (hQperm i.1 i.2.le)
  have hσ_inj : Function.Injective σ := by
    intro i j hij
    have hQeq : Qseq i.1 = Qseq j.1 := by rw [hσ i, hσ j, hij]
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exfalso
      have hr := hrel_lt hlt j.2
      rw [hQeq] at hr
      exact hirrefl _ hr
    · exact Fin.ext heq
    · exfalso
      have hr := hrel_lt hgt i.2
      rw [hQeq] at hr
      exact hirrefl _ hr
  simpa [Fintype.card_fin, Fintype.card_perm] using Fintype.card_le_of_injective σ hσ_inj

private theorem nonneg_of_forall_mul_rowSortAsc_isIrreducible {A : Matrix (Fin n) (Fin n) ℝ}
    (hirr : ∀ Q : Matrix (Fin n) (Fin n) ℝ,
      Q.IsPermutationMatrix → (Q * rowSortAsc A).IsIrreducible)
    (i j : Fin n) : 0 ≤ A i j := by
  have h1 := (hirr 1 isPermutationMatrix_one).nonneg
  simp only [Matrix.one_mul] at h1
  exact nonneg_of_mem_rowPermutedSet h1 (symm_mem_rowPermutedSet (rowSortAsc_mem_rowPermutedSet A))
    i j

private theorem nonneg_of_forall_mul_rowSortDesc_isIrreducible {A : Matrix (Fin n) (Fin n) ℝ}
    (hirr : ∀ Q : Matrix (Fin n) (Fin n) ℝ,
      Q.IsPermutationMatrix → (Q * rowSortDesc A).IsIrreducible)
    (i j : Fin n) : 0 ≤ A i j := by
  have h1 := (hirr 1 isPermutationMatrix_one).nonneg
  simp only [Matrix.one_mul] at h1
  exact nonneg_of_mem_rowPermutedSet h1 (symm_mem_rowPermutedSet (rowSortDesc_mem_rowPermutedSet A))
    i j

/-- **Finite non-terminal prefix bound for the maximizing algorithm**: if `Q * rowSortAsc A` is
irreducible for every permutation matrix `Q`, then any sequence of `m` consecutive non-terminal
steps (`Pseq t ≠ 1` for all `t < m`) starting from a permutation matrix `Qseq 0` satisfies
`m ≤ n.factorial`. -/
theorem le_factorial_of_isMaxIterStep_ne_one {A : Matrix (Fin n) (Fin n) ℝ}
    (hirr : ∀ Q : Matrix (Fin n) (Fin n) ℝ,
      Q.IsPermutationMatrix → (Q * rowSortAsc A).IsIrreducible)
    {m : ℕ} {Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hQ0 : (Qseq 0).IsPermutationMatrix)
    (hstep : ∀ t < m, IsMaxIterStep (rowSortAsc A) (Qseq t) (Pseq t) (Qseq (t + 1)))
    (hne : ∀ t < m, Pseq t ≠ 1) : m ≤ n.factorial := by
  have hA : ∀ i j, 0 ≤ A i j := nonneg_of_forall_mul_rowSortAsc_isIrreducible hirr
  refine le_factorial_of_iterStep_prefix (rel := (· < ·)) lt_trans lt_irrefl
    (fun {Q P x} hQ hx _ hP hPx ↦ ?_) hQ0 hstep hne
  rw [Matrix.mul_assoc]
  have hd := perronRoot_lt_or_eq_and_forall_monotone_rowSortAsc hA hQ hx hP hPx
    (by rw [← Matrix.mul_assoc]; exact hirr (P * Q) (isPermutationMatrix_mul hP hQ))
  exact hd.imp_right And.right

/-- **Finite non-terminal prefix bound for the repaired minimizing algorithm**: if
`Q * rowSortDesc A` is irreducible for every permutation matrix `Q`, then any sequence of `m`
consecutive non-terminal steps (`Pseq t ≠ 1` for all `t < m`) starting from a permutation matrix
`Qseq 0` satisfies `m ≤ n.factorial`. -/
theorem le_factorial_of_isMinIterStep_ne_one {A : Matrix (Fin n) (Fin n) ℝ}
    (hirr : ∀ Q : Matrix (Fin n) (Fin n) ℝ,
      Q.IsPermutationMatrix → (Q * rowSortDesc A).IsIrreducible)
    {m : ℕ} {Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hQ0 : (Qseq 0).IsPermutationMatrix)
    (hstep : ∀ t < m, IsMinIterStep (rowSortDesc A) (Qseq t) (Pseq t) (Qseq (t + 1)))
    (hne : ∀ t < m, Pseq t ≠ 1) : m ≤ n.factorial := by
  have hA : ∀ i j, 0 ≤ A i j := nonneg_of_forall_mul_rowSortDesc_isIrreducible hirr
  refine le_factorial_of_iterStep_prefix (rel := (· > ·)) (fun hab hbc ↦ lt_trans hbc hab)
    lt_irrefl (fun {Q P x} hQ hx _ hP hPx ↦ ?_) hQ0
    (fun t ht ↦ isMinIterStep_iff_isMaxIterStep.mp (hstep t ht)) hne
  rw [Matrix.mul_assoc]
  have hd := (perronRoot_lt_or_eq_and_forall_monotone_rowSortDesc hA hQ (hirr Q hQ)
    (by rw [← Matrix.mul_assoc]; exact hirr (P * Q) (isPermutationMatrix_mul hP hQ))
    hx hP hPx).2
  exact hd.imp_right And.right

private theorem exists_first_eq_one_le {N : ℕ} {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hbound : ∀ m, (∀ t < m, Pseq t ≠ 1) → m ≤ N) :
    ∃ k ≤ N, (∀ s < k, Pseq s ≠ 1) ∧ Pseq k = 1 := by
  classical
  have hex : ∃ k ≤ N, Pseq k = 1 := by
    by_contra! hne
    have hle := hbound (N + 1) fun t ht ↦ hne t (Nat.le_of_lt_succ ht)
    omega
  obtain ⟨k₀, hk₀_le, hk₀⟩ := hex
  have hex_any : ∃ k, Pseq k = 1 := ⟨k₀, hk₀⟩
  exact ⟨Nat.find hex_any, (Nat.find_min' hex_any hk₀).trans hk₀_le,
    fun s hs ↦ Nat.find_min hex_any hs, Nat.find_spec hex_any⟩

/-- **Bounded finite termination and optimality of the maximizing algorithm**: if
`Q * rowSortAsc A` is irreducible for every permutation matrix `Q`, then every execution trace
`IsMaxExecTrace A Qseq Pseq` reaches a first halting index `k ≤ n.factorial` (`∀ s < k, Pseq s ≠ 1`
and `Pseq k = 1`), at which `rowSortAsc A * Qseq (k + 1)` belongs to `rowPermutedSet A` and attains
`sSup (perronRoot '' rowPermutedSet A)`. -/
theorem IsMaxExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sSup
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hirr : ∀ Q : Matrix (Fin n) (Fin n) ℝ,
      Q.IsPermutationMatrix → (Q * rowSortAsc A).IsIrreducible)
    {Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} (htrace : IsMaxExecTrace A Qseq Pseq) :
    ∃ k ≤ n.factorial, (∀ s < k, Pseq s ≠ 1) ∧ Pseq k = 1 ∧ Qseq (k + 1) = Qseq k ∧
      rowSortAsc A * Qseq (k + 1) ∈ rowPermutedSet A ∧
      perronRoot (rowSortAsc A * Qseq (k + 1)) = sSup (perronRoot '' rowPermutedSet A) := by
  obtain ⟨hQ0, hstep⟩ := isMaxExecTrace_iff.mp htrace
  obtain ⟨k, hk_le, hk_min, hk_eq⟩ := exists_first_eq_one_le fun m hne ↦
    le_factorial_of_isMaxIterStep_ne_one hirr hQ0 (fun t _ ↦ hstep t) hne
  obtain ⟨hQeq, hmem, hopt⟩ := htrace.perronRoot_eq_sSup_of_eq_one
    (nonneg_of_forall_mul_rowSortAsc_isIrreducible hirr) hk_eq
  exact ⟨k, hk_le, hk_min, hk_eq, hQeq, hmem, hopt⟩

/-- Specialization of bounded finite termination and optimality of the maximizing algorithm to
strictly positive matrices `∀ i j, 0 < A i j`. -/
theorem IsMaxExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sSup_of_pos
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j)
    {Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} (htrace : IsMaxExecTrace A Qseq Pseq) :
    ∃ k ≤ n.factorial, (∀ s < k, Pseq s ≠ 1) ∧ Pseq k = 1 ∧ Qseq (k + 1) = Qseq k ∧
      rowSortAsc A * Qseq (k + 1) ∈ rowPermutedSet A ∧
      perronRoot (rowSortAsc A * Qseq (k + 1)) = sSup (perronRoot '' rowPermutedSet A) := by
  refine htrace.exists_le_factorial_eq_one_and_perronRoot_eq_sSup fun Q hQ ↦ ?_
  simpa using (isFullyIndecomposable_iff.mp (isFullyIndecomposable_of_pos (pos_rowSortAsc hA)))
    Q 1 hQ isPermutationMatrix_one

/-- End-to-end validity of the maximizing iterative algorithm on any strictly positive `n × n`
matrix (`1 ≤ n`): an execution trace initialized with ascending row Euclidean norms exists, and
every execution trace halts in at most `n.factorial` non-terminal updates (`≤ n.factorial + 1` loop
iterations) at a matrix in `rowPermutedSet A` attaining `sSup (perronRoot '' rowPermutedSet A)`. -/
theorem exists_isMaxExecTrace_and_forall_terminates_of_pos (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j) :
    (∃ Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ,
      IsMaxExecTrace A Qseq Pseq ∧ Monotone (rowEuclideanNorm (Qseq 0 * rowSortAsc A))) ∧
      ∀ Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ, IsMaxExecTrace A Qseq Pseq →
        ∃ k ≤ n.factorial, (∀ s < k, Pseq s ≠ 1) ∧ Pseq k = 1 ∧ Qseq (k + 1) = Qseq k ∧
          rowSortAsc A * Qseq (k + 1) ∈ rowPermutedSet A ∧
          perronRoot (rowSortAsc A * Qseq (k + 1)) = sSup (perronRoot '' rowPermutedSet A) :=
  ⟨exists_isMaxExecTrace hn fun i j ↦ (hA i j).le,
    fun _ _ htrace ↦ htrace.exists_le_factorial_eq_one_and_perronRoot_eq_sSup_of_pos hA⟩

/-- **Bounded finite termination and optimality of the repaired minimizing algorithm**: if
`Q * rowSortDesc A` is irreducible for every permutation matrix `Q`, then every execution trace
`IsMinExecTrace A Qseq Pseq` reaches a first halting index `k ≤ n.factorial` (`∀ s < k, Pseq s ≠ 1`
and `Pseq k = 1`), at which `rowSortDesc A * Qseq (k + 1)` belongs to `rowPermutedSet A` and attains
`sInf (perronRoot '' rowPermutedSet A)`. -/
theorem IsMinExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sInf
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hirr : ∀ Q : Matrix (Fin n) (Fin n) ℝ,
      Q.IsPermutationMatrix → (Q * rowSortDesc A).IsIrreducible)
    {Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} (htrace : IsMinExecTrace A Qseq Pseq) :
    ∃ k ≤ n.factorial, (∀ s < k, Pseq s ≠ 1) ∧ Pseq k = 1 ∧ Qseq (k + 1) = Qseq k ∧
      rowSortDesc A * Qseq (k + 1) ∈ rowPermutedSet A ∧
      perronRoot (rowSortDesc A * Qseq (k + 1)) = sInf (perronRoot '' rowPermutedSet A) := by
  obtain ⟨hQ0, hstep⟩ := isMinExecTrace_iff.mp htrace
  obtain ⟨k, hk_le, hk_min, hk_eq⟩ := exists_first_eq_one_le fun m hne ↦
    le_factorial_of_isMinIterStep_ne_one hirr hQ0 (fun t _ ↦ hstep t) hne
  obtain ⟨hQeq, hmem, hopt⟩ := htrace.perronRoot_eq_sInf_of_eq_one
    (nonneg_of_forall_mul_rowSortDesc_isIrreducible hirr) hk_eq
  exact ⟨k, hk_le, hk_min, hk_eq, hQeq, hmem, hopt⟩

/-- Specialization of bounded finite termination and optimality of the repaired minimizing algorithm
to strictly positive matrices `∀ i j, 0 < A i j`. -/
theorem IsMinExecTrace.exists_le_factorial_eq_one_and_perronRoot_eq_sInf_of_pos
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j)
    {Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} (htrace : IsMinExecTrace A Qseq Pseq) :
    ∃ k ≤ n.factorial, (∀ s < k, Pseq s ≠ 1) ∧ Pseq k = 1 ∧ Qseq (k + 1) = Qseq k ∧
      rowSortDesc A * Qseq (k + 1) ∈ rowPermutedSet A ∧
      perronRoot (rowSortDesc A * Qseq (k + 1)) = sInf (perronRoot '' rowPermutedSet A) := by
  refine htrace.exists_le_factorial_eq_one_and_perronRoot_eq_sInf fun Q hQ ↦ ?_
  simpa using (isFullyIndecomposable_iff.mp (isFullyIndecomposable_of_pos (pos_rowSortDesc hA)))
    Q 1 hQ isPermutationMatrix_one

/-- End-to-end validity of the repaired minimizing iterative algorithm on any strictly positive
`n × n` matrix (`1 ≤ n`): an execution trace initialized with descending row Euclidean norms exists,
and every execution trace halts in at most `n.factorial` non-terminal updates (`≤ n.factorial + 1`
loop iterations) at a matrix in `rowPermutedSet A` attaining
`sInf (perronRoot '' rowPermutedSet A)`. -/
theorem exists_isMinExecTrace_and_forall_terminates_of_pos (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j) :
    (∃ Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ,
      IsMinExecTrace A Qseq Pseq ∧ Antitone (rowEuclideanNorm (Qseq 0 * rowSortDesc A))) ∧
      ∀ Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ, IsMinExecTrace A Qseq Pseq →
        ∃ k ≤ n.factorial, (∀ s < k, Pseq s ≠ 1) ∧ Pseq k = 1 ∧ Qseq (k + 1) = Qseq k ∧
          rowSortDesc A * Qseq (k + 1) ∈ rowPermutedSet A ∧
          perronRoot (rowSortDesc A * Qseq (k + 1)) = sInf (perronRoot '' rowPermutedSet A) :=
  ⟨exists_isMinExecTrace hn fun i j ↦ (hA i j).le,
    fun _ _ htrace ↦ htrace.exists_le_factorial_eq_one_and_perronRoot_eq_sInf_of_pos hA⟩

/-- Concrete strictly positive `2 × 2` matrix `[[1, 2], [6, 2]]` with strict Perron-root separation
`sInf (perronRoot '' rowPermutedSet A) < perronRoot A < sSup (perronRoot '' rowPermutedSet A)`
jointly satisfying all hypotheses and conclusions of both end-to-end iterative validity theorems. -/
theorem pos_and_sInf_lt_perronRoot_lt_sSup_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![6, 2]]
    (∀ i j, 0 < A i j) ∧
      sInf (perronRoot '' rowPermutedSet A) < perronRoot A ∧
      perronRoot A < sSup (perronRoot '' rowPermutedSet A) ∧
      ((∃ Qseq Pseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
          IsMaxExecTrace A Qseq Pseq ∧ Monotone (rowEuclideanNorm (Qseq 0 * rowSortAsc A))) ∧
        ∀ Qseq Pseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ, IsMaxExecTrace A Qseq Pseq →
          ∃ k ≤ 2, (∀ s < k, Pseq s ≠ 1) ∧ Pseq k = 1 ∧ Qseq (k + 1) = Qseq k ∧
            rowSortAsc A * Qseq (k + 1) ∈ rowPermutedSet A ∧
            perronRoot (rowSortAsc A * Qseq (k + 1)) = sSup (perronRoot '' rowPermutedSet A)) ∧
      ((∃ Qseq Pseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
          IsMinExecTrace A Qseq Pseq ∧ Antitone (rowEuclideanNorm (Qseq 0 * rowSortDesc A))) ∧
        ∀ Qseq Pseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ, IsMinExecTrace A Qseq Pseq →
          ∃ k ≤ 2, (∀ s < k, Pseq s ≠ 1) ∧ Pseq k = 1 ∧ Qseq (k + 1) = Qseq k ∧
            rowSortDesc A * Qseq (k + 1) ∈ rowPermutedSet A ∧
            perronRoot (rowSortDesc A * Qseq (k + 1)) = sInf (perronRoot '' rowPermutedSet A)) := by
  intro A
  have hApos : ∀ i j, 0 < A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hAirr : A.IsIrreducible := (isFullyIndecomposable_of_pos hApos).isIrreducible
  let x : Fin 2 → ℝ := ![1, 2]
  have hx_nn : 0 ≤ x := by intro i; fin_cases i <;> norm_num [x]
  have hx_ne : x ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [x] at this
  have hAx : A *ᵥ x = (5 : ℝ) • x := by
    ext i; fin_cases i <;> norm_num [A, x, mulVec, dotProduct, Fin.sum_univ_two]
  have hx_perron : IsPerronEigenvector A x :=
    (isPerronEigenvector_of_isIrreducible_mulVec_eq_smul hAirr hx_nn hx_ne hAx).2
  have hsInf_lt : sInf (perronRoot '' rowPermutedSet A) < perronRoot A := by
    refine (sInf_rowPermutedSet_le_perronRoot (self_mem_rowPermutedSet A)).lt_of_ne fun heq ↦ ?_
    have hanti := (perronRoot_eq_sInf_rowPermutedSet_iff_lt_imp_ge hAirr hx_perron).mp heq.symm
    have h0 := hanti 0 1 0 (by norm_num [x])
    norm_num [A] at h0
  have hlt_sSup : perronRoot A < sSup (perronRoot '' rowPermutedSet A) := by
    refine (perronRoot_le_sSup_rowPermutedSet (self_mem_rowPermutedSet A)).lt_of_ne fun heq ↦ ?_
    have hmono := (perronRoot_eq_sSup_rowPermutedSet_iff_lt_imp_le hAirr hx_perron).mp heq
    have h1 := hmono 1 1 0 (by norm_num [x])
    norm_num [A] at h1
  have hfac : Nat.factorial 2 = 2 := rfl
  refine ⟨hApos, hsInf_lt, hlt_sSup, ?_, ?_⟩
  · simpa [hfac] using exists_isMaxExecTrace_and_forall_terminates_of_pos (by omega) hApos
  · simpa [hfac] using exists_isMinExecTrace_and_forall_terminates_of_pos (by omega) hApos

end DichotomyAndTermination

end Papers.arxiv_2209_01991
