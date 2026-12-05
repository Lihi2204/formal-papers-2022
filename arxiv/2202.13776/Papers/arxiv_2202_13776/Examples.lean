module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph P. Stover,
   "Bounds via spectral radius-preserving row sum expansions", arXiv:2202.13776,
   https://arxiv.org/abs/2202.13776. Original paper copyright (c) 2022 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2202_13776.Bounds

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Worked Examples and Erratum Witness for Row Sum Expansions and Contractions

Formalization of every concrete worked example in Sections 1 and 3 of Joseph P. Stover,
*Bounds via spectral radius-preserving row sum expansions* (`arXiv:2202.13776`), together with
a compiling counterexample to the numerical expression `(9 + √153) / 2` in Section 3:

1. **Section 1 introductory chain (`main.tex`, lines 143–167)**: `ex1M0`, `ex1M1`, `ex1M2`, `ex1M3`
   with `IsExpansionReachable` and `perronRoot = 5` (`ex1_chain_reachable`, `ex1_perronRoot_eq`).
2. **Section 1 simultaneous row expansion (`main.tex`, lines 170–195)**: `ex2M` and `5 × 5`
   expansion `ex2Mtilde` (`ex2_isSimultaneousRowSumExpansion`, `ex2_perronRoot_eq`).
3. **Section 1 mixed column/row expansion (`main.tex`, lines 198–221)**: `ex3M` and `4 × 4`
   expansion `ex3Mtilde` (`ex3_isExpansionReachable`, `ex3_perronRoot_eq`).
4. **Section 3 `6 × 6` block contractions and adjustments (`main.tex`, lines 336–401)**: `ex4M`,
   `ex4Down`, `ex4Up`, `ex4TildeDown`, `ex4TildeUp` (`ex4_contractions_eq`,
   `ex4_adjustments_and_bounds`).
5. **Section 3 `3 × 3` refinements (`main.tex`, lines 441–465)**: `ex5M`, standard row/column sum
   bounds, and improved `2 × 2` row and column contraction bounds (`ex5_row_bounds`,
   `ex5_col_bounds`).
6. **Section 3 `5 × 5` permuted contraction and erratum witness (`main.tex`, lines 468–493)**:
   `ex6M`, `ex6Down`, `ex6Up`, exact contraction spectral radii `4 + √33` and `(9 + √221) / 2`
   (`ex6_bounds`), and the counterexample `ex6_claimed_upper_bound_erratum` proving
   `perronRoot ex6Up ≠ (9 + √153) / 2` and `(9 + √153) / 2 < perronRoot ex6M`.
7. **Section 3 two-matrix comparison (`main.tex`, lines 505–545)**: `ex7A` (`4 × 4`) and `ex7B`
   (`3 × 3`), `ex7Aup`, `ex7Bdown`, and strict inequality `perronRoot ex7A < perronRoot ex7B`
   (`ex7_strict_comparison`).

## Main declarations

* `Papers.arxiv_2202_13776.ex1_chain_reachable`, `Papers.arxiv_2202_13776.ex1_perronRoot_eq`.
* `Papers.arxiv_2202_13776.ex2_isSimultaneousRowSumExpansion`,
  `Papers.arxiv_2202_13776.ex2_perronRoot_eq`.
* `Papers.arxiv_2202_13776.ex3_isExpansionReachable`, `Papers.arxiv_2202_13776.ex3_perronRoot_eq`.
* `Papers.arxiv_2202_13776.ex4_contractions_eq`,
  `Papers.arxiv_2202_13776.ex4_adjustments_and_bounds`.
* `Papers.arxiv_2202_13776.ex5_row_bounds`, `Papers.arxiv_2202_13776.ex5_col_bounds`.
* `Papers.arxiv_2202_13776.ex6_bounds`, `Papers.arxiv_2202_13776.ex6_claimed_upper_bound_erratum`.
* `Papers.arxiv_2202_13776.ex7_strict_comparison`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (lines 143–221): `ex1_*`, `ex2_*`, `ex3_*`.
- Section 3 (lines 336–401, 441–493, 505–545): `ex4_*`, `ex5_*`, `ex6_*`, `ex7_*`
  (with the line 492 radical typo documented in `README.md#formalization-notes`).
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2202_13776

section Helpers

private lemma fin_two_perronRoot_eq_sqrt {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsEntrywiseNonneg) {t r : ℝ} (ht : A.trace = t)
    (hr : (t / 2) ^ 2 - A.det = r / 4) :
    perronRoot A = (t + Real.sqrt r) / 2 := by
  rw [perronRoot_fin_two hA, ht, hr, show r / 4 = r / 2 ^ 2 by norm_num,
    Real.sqrt_div' r (by positivity), Real.sqrt_sq (by norm_num)]
  ring

private lemma fin_two_perronRoot_eq_add_sqrt {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsEntrywiseNonneg) {t2 r : ℝ} (ht : A.trace / 2 = t2)
    (hr : t2 ^ 2 - A.det = r) :
    perronRoot A = t2 + Real.sqrt r := by
  rw [perronRoot_fin_two hA, ht, hr]

private lemma downwardRowContraction_eq_of_witness {n s : ℕ}
    {π : Fin n → Fin s} (hπ : Function.Surjective π)
    {M : Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin s) (Fin s) ℝ}
    (w : Fin s → Fin s → Fin n)
    (hw_mem : ∀ a b, π (w a b) = a)
    (hw_eq : ∀ a b, ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), M (w a b) j = Q a b)
    (hle : ∀ i : Fin n, ∀ b : Fin s,
      Q (π i) b ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), M i j) :
    downwardRowContraction π hπ M = Q := by
  ext a b
  rw [downwardRowContraction_apply]
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le (fun i ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), M i j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_mem a b⟩)).trans_eq (hw_eq a b)
  · rw [Finset.le_inf'_iff]
    intro i hi
    rw [← (Finset.mem_filter.mp hi).2]
    exact hle i b

private lemma upwardRowContraction_eq_of_witness {n s : ℕ}
    {π : Fin n → Fin s} (hπ : Function.Surjective π)
    {M : Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin s) (Fin s) ℝ}
    (w : Fin s → Fin s → Fin n)
    (hw_mem : ∀ a b, π (w a b) = a)
    (hw_eq : ∀ a b, ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), M (w a b) j = Q a b)
    (hle : ∀ i : Fin n, ∀ b : Fin s,
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), M i j ≤ Q (π i) b) :
    upwardRowContraction π hπ M = Q := by
  ext a b
  rw [upwardRowContraction_apply]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro i hi
    rw [← (Finset.mem_filter.mp hi).2]
    exact hle i b
  · exact (hw_eq a b).symm.trans_le
      (Finset.le_sup' (fun i ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), M i j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_mem a b⟩))

end Helpers

/-! ### 1. Section 1 Introductory Examples -/

section Example1

/-- Initial `1 × 1` matrix `[5]`. -/
def ex1M0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![5]]

/-- First `2 × 2` row-sum expansion `[[2, 3], [4, 1]]` of `ex1M0`. -/
def ex1M1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 3], ![4, 1]]

/-- Transpose `[[2, 4], [3, 1]]` of `ex1M1`. -/
def ex1M2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 4], ![3, 1]]

/-- Row-sum expansion `[[1, 1, 4], [2, 0, 4], [1, 2, 1]]` of `ex1M2` on diagonal entry `0`. -/
def ex1M3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 4], ![2, 0, 4], ![1, 2, 1]]

/-- `ex1M1`, `ex1M2`, and `ex1M3` are all expansion-reachable from `ex1M0`. -/
theorem ex1_chain_reachable :
    IsExpansionReachable ex1M0 ex1M1 ∧
      IsExpansionReachable ex1M0 ex1M2 ∧
      IsExpansionReachable ex1M0 ex1M3 := by
  have h1 : IsRowSumExpansion ex1M0 0 ex1M1 := by
    refine ⟨fun _ ↦ 0, ?_⟩
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ex1M1], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a; exact ⟨0, (Fin.eq_zero a).symm⟩
    · intro j hj; exact absurd (Fin.eq_zero j) hj
    · intro x _ hx; exact absurd rfl hx
    · intro x hx; exact absurd rfl hx
    · intro x y _ hy; exact absurd rfl hy
    · intro x _
      rw [Finset.sum_filter, Fin.sum_univ_two]
      fin_cases x <;> simp [ex1M1, ex1M0] <;> norm_num
  have h2 : ex1M2 = ex1M1ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex1M2, ex1M1]
  have h3 : IsRowSumExpansion ex1M2 0 ex1M3 := by
    let π : Fin 3 → Fin 2 := ![0, 0, 1]
    refine ⟨π, ?_⟩
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ex1M3], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b; fin_cases b
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
    · intro j hj
      fin_cases j
      · exact absurd rfl hj
      · refine ⟨2, rfl, ?_⟩
        intro k hk; fin_cases k <;> simp [π] at hk ⊢
    · intro x y hx hy
      fin_cases x <;> fin_cases y <;> simp [π] at hx hy ⊢; simp [ex1M3, ex1M2]
    · intro x hx
      fin_cases x
      · exact absurd rfl hx
      · exact absurd rfl hx
      · rw [Finset.sum_filter, Fin.sum_univ_three]
        simp [π, ex1M3, ex1M2]; norm_num
    · intro x y hx hy
      fin_cases x <;> fin_cases y <;> simp [π] at hx hy ⊢ <;> simp [ex1M3, ex1M2]
    · intro x hx
      rw [Finset.sum_filter, Fin.sum_univ_three]
      fin_cases x <;> simp [π] at hx ⊢ <;> simp [ex1M3, ex1M2]; norm_num
  have r01 : IsExpansionReachable ex1M0 ex1M1 :=
    Relation.ReflTransGen.single (.rowExp ex1M0 0 ex1M1 h1)
  have r02 : IsExpansionReachable ex1M0 ex1M2 := by
    rw [h2]; exact r01.tail (.transpose ex1M1)
  have r03 : IsExpansionReachable ex1M0 ex1M3 := r02.tail (.rowExp ex1M2 0 ex1M3 h3)
  exact ⟨r01, r02, r03⟩

/-- All four matrices in the introductory chain have Perron root `5`. -/
theorem ex1_perronRoot_eq :
    perronRoot ex1M0 = 5 ∧ perronRoot ex1M1 = 5 ∧
      perronRoot ex1M2 = 5 ∧ perronRoot ex1M3 = 5 := by
  have h0 : perronRoot ex1M0 = 5 :=
    perronRoot_unique (fun i j ↦ by simp [ex1M0])
  obtain ⟨r01, r02, r03⟩ := ex1_chain_reachable
  exact ⟨h0,
    (perronRoot_eq_of_isExpansionReachable r01).trans h0,
    (perronRoot_eq_of_isExpansionReachable r02).trans h0,
    (perronRoot_eq_of_isExpansionReachable r03).trans h0⟩

end Example1

section Example2

/-- `2 × 2` matrix `[[5, 7], [2, 4]]`. -/
def ex2M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 7], ![2, 4]]

/-- Simultaneous `5 × 5` row-sum expansion of `ex2M` into `2 × 2` and `3 × 3` diagonal blocks. -/
noncomputable def ex2Mtilde : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![3, 2, 1, 4, 2],
      ![0, 5, 3, 3 / 2, 5 / 2],
      ![1, 1, 3, 1 / 2, 1 / 2],
      ![0, 2, 1, 1, 2],
      ![3 / 2, 1 / 2, 0, 4, 0]]

/-- `ex2Mtilde` is a simultaneous row-sum expansion of `ex2M`. -/
theorem ex2_isSimultaneousRowSumExpansion :
    IsSimultaneousRowSumExpansion ex2M ex2Mtilde := by
  let π : Fin 5 → Fin 2 := ![0, 0, 1, 1, 1]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ex2Mtilde], π, ?_, ?_⟩
  · intro b; fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  · intro i b
    rw [Finset.sum_filter, Fin.sum_univ_five]
    fin_cases i <;> fin_cases b <;> simp [π, ex2Mtilde, ex2M] <;> norm_num

/-- `ex2Mtilde` and `ex2M` have the same Perron root. -/
theorem ex2_perronRoot_eq : perronRoot ex2Mtilde = perronRoot ex2M :=
  perronRoot_eq_of_isSimultaneousRowSumExpansion ex2_isSimultaneousRowSumExpansion

end Example2

section Example3

/-- `2 × 2` matrix `[[5, 8], [7, 3]]`. -/
def ex3M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 8], ![7, 3]]

/-- Intermediate `3 × 3` column-sum expansion of `ex3M` on diagonal entry `0`. -/
def ex3Mid : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![4, 2, 1], ![1, 3, 7], ![7, 7, 3]]

/-- Final `4 × 4` mixed column- and row-sum expansion of `ex3M`. -/
def ex3Mtilde : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![4, 2, 0, 1], ![1, 3, 2, 5], ![7, 7, 3, 0], ![7, 7, 2, 1]]

/-- `ex3Mtilde` is expansion-reachable from `ex3M` via a column expansion on diagonal entry `0`
followed by a row expansion on diagonal entry `2`. -/
theorem ex3_isExpansionReachable : IsExpansionReachable ex3M ex3Mtilde := by
  let π₁ : Fin 3 → Fin 2 := ![0, 0, 1]
  have hcol : IsColSumExpansion ex3M 0 ex3Mid := by
    refine ⟨π₁, ?_⟩
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ex3Mid], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b; fin_cases b
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
    · intro j hj
      fin_cases j
      · exact absurd rfl hj
      · refine ⟨2, rfl, ?_⟩
        intro k hk; fin_cases k <;> simp [π₁] at hk ⊢
    · intro x y hx hy
      fin_cases x <;> fin_cases y <;> simp [π₁] at hx hy ⊢; simp [ex3Mid, ex3M]
    · intro x hx
      fin_cases x
      · exact absurd rfl hx
      · exact absurd rfl hx
      · rw [Finset.sum_filter, Fin.sum_univ_three]
        simp [π₁, ex3Mid, ex3M]; norm_num
    · intro x y hx hy
      fin_cases x <;> fin_cases y <;> simp [π₁] at hx hy ⊢ <;> simp [ex3Mid, ex3M]
    · intro x hx
      rw [Finset.sum_filter, Fin.sum_univ_three]
      fin_cases x <;> simp [π₁] at hx ⊢ <;> simp [ex3Mid, ex3M] <;> norm_num
  let π₂ : Fin 4 → Fin 3 := ![0, 1, 2, 2]
  have hrow : IsRowSumExpansion ex3Mid 2 ex3Mtilde := by
    refine ⟨π₂, ?_⟩
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ex3Mtilde],
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b; fin_cases b
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · intro j hj
      fin_cases j
      · refine ⟨0, rfl, ?_⟩; intro k hk; fin_cases k <;> simp [π₂] at hk ⊢
      · refine ⟨1, rfl, ?_⟩; intro k hk; fin_cases k <;> simp [π₂] at hk ⊢
      · exact absurd rfl hj
    · intro x y hx hy
      fin_cases x <;> fin_cases y <;> simp [π₂] at hx hy ⊢ <;> simp [ex3Mtilde, ex3Mid]
    · intro x hx
      rw [Finset.sum_filter, Fin.sum_univ_four]
      fin_cases x <;> simp [π₂] at hx ⊢ <;> simp [ex3Mtilde, ex3Mid]; norm_num
    · intro x y hx hy
      fin_cases x <;> fin_cases y <;> simp [π₂] at hx hy ⊢ <;> simp [ex3Mtilde, ex3Mid]
    · intro x hx
      rw [Finset.sum_filter, Fin.sum_univ_four]
      fin_cases x <;> simp [π₂] at hx ⊢ <;> simp [ex3Mtilde, ex3Mid]; norm_num
  exact (Relation.ReflTransGen.single (.colExp ex3M 0 ex3Mid hcol)).tail
    (.rowExp ex3Mid 2 ex3Mtilde hrow)

/-- `ex3Mtilde` and `ex3M` have the same Perron root. -/
theorem ex3_perronRoot_eq : perronRoot ex3Mtilde = perronRoot ex3M :=
  perronRoot_eq_of_isExpansionReachable ex3_isExpansionReachable

end Example3

/-! ### 2. Section 3 Worked Examples and Erratum Witness -/

section Example4

/-- `6 × 6` nonnegative matrix with `3 × 3` block contractions along sizes `(1, 3, 2)`. -/
def ex4M : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![1, 2, 0, 3, 7, 1],
      ![4, 1, 0, 5, 1, 0],
      ![0, 2, 3, 0, 0, 5],
      ![5, 2, 0, 1, 3, 1],
      ![0, 0, 3, 5, 0, 2],
      ![4, 1, 3, 0, 1, 3]]

/-- Downward row-sum contraction `M^↓` of `ex4M` along block sizes `(1, 3, 2)`. -/
def ex4Down : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 5, 8], ![0, 3, 1], ![0, 4, 2]]

/-- Upward row-sum contraction `M^↑` of `ex4M` along block sizes `(1, 3, 2)`. -/
def ex4Up : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 5, 8], ![5, 6, 5], ![4, 8, 4]]

/-- Explicit component-adjusted downward equitable lift `\tilde M^↓ ≤ ex4M`. -/
def ex4TildeDown : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![1, 2, 0, 3, 7, 1],
      ![0, 1, 0, 2, 1, 0],
      ![0, 2, 1, 0, 0, 1],
      ![0, 2, 0, 1, 0, 1],
      ![0, 0, 3, 1, 0, 2],
      ![0, 1, 3, 0, 1, 1]]

/-- Explicit component-adjusted upward equitable lift `ex4M ≤ \tilde M^↑`. -/
def ex4TildeUp : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![1, 2, 0, 3, 7, 1],
      ![5, 1, 0, 5, 5, 0],
      ![5, 2, 3, 1, 0, 5],
      ![5, 2, 3, 1, 3, 2],
      ![4, 0, 3, 5, 0, 4],
      ![4, 1, 3, 4, 1, 3]]

/-- Partition map `Fin 6 → Fin 3` with block sizes `(1, 3, 2)`. -/
def ex4Part : Fin 6 → Fin 3 := ![0, 1, 1, 1, 2, 2]

/-- `ex4Part` is surjective. -/
theorem ex4Part_surjective : Function.Surjective ex4Part := fun b ↦ by
  fin_cases b
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨4, rfl⟩

/-- `ex4Down` and `ex4Up` equal the downward and upward row-sum contractions of `ex4M` along
`ex4Part`. -/
theorem ex4_contractions_eq :
    downwardRowContraction ex4Part ex4Part_surjective ex4M = ex4Down ∧
      upwardRowContraction ex4Part ex4Part_surjective ex4M = ex4Up := by
  let wDown : Fin 3 → Fin 3 → Fin 6 := ![![0, 0, 0], ![2, 3, 1], ![4, 5, 4]]
  let wUp : Fin 3 → Fin 3 → Fin 6 := ![![0, 0, 0], ![3, 1, 2], ![5, 4, 5]]
  refine ⟨downwardRowContraction_eq_of_witness ex4Part_surjective wDown (by decide) ?_ ?_,
    upwardRowContraction_eq_of_witness ex4Part_surjective wUp (by decide) ?_ ?_⟩
  · intro a b
    rw [Finset.sum_filter, Fin.sum_univ_six]
    fin_cases a <;> fin_cases b <;> simp [wDown, ex4Part, ex4M, ex4Down] <;> norm_num
  · intro i b
    rw [Finset.sum_filter, Fin.sum_univ_six]
    fin_cases i <;> fin_cases b <;> simp [ex4Part, ex4M, ex4Down] <;> norm_num
  · intro a b
    rw [Finset.sum_filter, Fin.sum_univ_six]
    fin_cases a <;> fin_cases b <;> simp [wUp, ex4Part, ex4M, ex4Up] <;> norm_num
  · intro i b
    rw [Finset.sum_filter, Fin.sum_univ_six]
    fin_cases i <;> fin_cases b <;> simp [ex4Part, ex4M, ex4Up] <;> norm_num

/-- The explicit lifts satisfy `0 ≤ ex4TildeDown ≤ ex4M ≤ ex4TildeUp`, admit equitable
partitions with quotients `ex4Down` and `ex4Up`, and yield
`perronRoot ex4Down ≤ perronRoot ex4M ≤ perronRoot ex4Up`. -/
theorem ex4_adjustments_and_bounds :
    ex4TildeDown.IsEntrywiseNonneg ∧
      ex4M.IsEntrywiseNonneg ∧
      ex4TildeUp.IsEntrywiseNonneg ∧
      (∀ i j, ex4TildeDown i j ≤ ex4M i j) ∧
      (∀ i j, ex4M i j ≤ ex4TildeUp i j) ∧
      IsEquitablePartition ex4Part ex4Down ex4TildeDown ∧
      IsEquitablePartition ex4Part ex4Up ex4TildeUp ∧
      perronRoot ex4Down ≤ perronRoot ex4M ∧
      perronRoot ex4M ≤ perronRoot ex4Up := by
  have hDown_nn : ex4TildeDown.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex4TildeDown]
  have hM_nn : ex4M.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex4M]
  have hUp_nn : ex4TildeUp.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex4TildeUp]
  have hle1 : ∀ i j, ex4TildeDown i j ≤ ex4M i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex4TildeDown, ex4M]
  have hle2 : ∀ i j, ex4M i j ≤ ex4TildeUp i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex4M, ex4TildeUp]
  have hEq1 : IsEquitablePartition ex4Part ex4Down ex4TildeDown := fun i b ↦ by
    rw [Finset.sum_filter, Fin.sum_univ_six]
    fin_cases i <;> fin_cases b <;> simp [ex4Part, ex4TildeDown, ex4Down] <;> norm_num
  have hEq2 : IsEquitablePartition ex4Part ex4Up ex4TildeUp := fun i b ↦ by
    rw [Finset.sum_filter, Fin.sum_univ_six]
    fin_cases i <;> fin_cases b <;> simp [ex4Part, ex4TildeUp, ex4Up] <;> norm_num
  have hρ1 : perronRoot ex4Down ≤ perronRoot ex4M := by
    rw [← perronRoot_eq_of_isEquitablePartition ex4Part_surjective hDown_nn hEq1]
    exact perronRoot_le_of_entrywise_le hDown_nn hle1
  have hρ2 : perronRoot ex4M ≤ perronRoot ex4Up := by
    rw [← perronRoot_eq_of_isEquitablePartition ex4Part_surjective hUp_nn hEq2]
    exact perronRoot_le_of_entrywise_le hM_nn hle2
  exact ⟨hDown_nn, hM_nn, hUp_nn, hle1, hle2, hEq1, hEq2, hρ1, hρ2⟩

end Example4

section Example5

/-- `3 × 3` matrix `[[1, 3, 2], [5, 1, 1], [2, 4, 3]]`. -/
def ex5M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 3, 2], ![5, 1, 1], ![2, 4, 3]]

/-- `ex5M` is entrywise nonnegative. -/
theorem ex5M_nonneg : ex5M.IsEntrywiseNonneg := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> norm_num [ex5M]

/-- Standard row-sum bounds and `2 × 2` row-contraction refinements for `ex5M`:
`6 ≤ perronRoot ex5M ≤ 9`, upper-left contraction bounds `6 ≤ perronRoot ex5M ≤ (9 + √57) / 2`,
and `{0, 2}`-vs-`{1}` contraction lower bound `2 + √19 ≤ perronRoot ex5M`. -/
theorem ex5_row_bounds :
    6 ≤ perronRoot ex5M ∧ perronRoot ex5M ≤ 9 ∧
      perronRoot ex5M ≤ (9 + Real.sqrt 57) / 2 ∧
      2 + Real.sqrt 19 ≤ perronRoot ex5M := by
  have hstd := rowSum_bounds_perronRoot ex5M_nonneg
  have hmin :
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 3 ↦ ∑ j : Fin 3, ex5M i j) = 6 := by
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le (fun i : Fin 3 ↦ ∑ j : Fin 3, ex5M i j)
        (Finset.mem_univ 0)).trans_eq (by simp [ex5M, Fin.sum_univ_three]; norm_num)
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      fin_cases i <;> simp [ex5M, Fin.sum_univ_three] <;> norm_num
  have hmax :
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦ ∑ j : Fin 3, ex5M i j) = 9 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i <;> simp [ex5M, Fin.sum_univ_three] <;> norm_num
    · exact (show (9 : ℝ) = ∑ j : Fin 3, ex5M 2 j by
        simp [ex5M, Fin.sum_univ_three]; norm_num).trans_le
        (Finset.le_sup' (fun i : Fin 3 ↦ ∑ j : Fin 3, ex5M i j) (Finset.mem_univ 2))
  rw [hmin, hmax] at hstd
  let π₁ : Fin 3 → Fin 2 := ![0, 0, 1]
  have hπ₁ : Function.Surjective π₁ := fun b ↦ by
    fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  let M1up : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![6, 2], ![6, 3]]
  have hM1up_eq : upwardRowContraction π₁ hπ₁ ex5M = M1up := by
    let w : Fin 2 → Fin 2 → Fin 3 := ![![1, 0], ![2, 2]]
    refine upwardRowContraction_eq_of_witness hπ₁ w (by decide) ?_ ?_
    · intro a b
      rw [Finset.sum_filter, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> simp [w, π₁, ex5M, M1up] <;> norm_num
    · intro i b
      rw [Finset.sum_filter, Fin.sum_univ_three]
      fin_cases i <;> fin_cases b <;> simp [π₁, ex5M, M1up] <;> norm_num
  have hM1up_nn : M1up.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M1up]
  have hM1up_rho : perronRoot M1up = (9 + Real.sqrt 57) / 2 :=
    fin_two_perronRoot_eq_sqrt hM1up_nn (by simp [M1up, trace_fin_two]; norm_num)
      (by simp [M1up, det_fin_two]; norm_num)
  have hup_le : perronRoot ex5M ≤ (9 + Real.sqrt 57) / 2 := by
    have h := perronRoot_le_upwardRowContraction hπ₁ ex5M_nonneg
    rwa [hM1up_eq, hM1up_rho] at h
  let π₂ : Fin 3 → Fin 2 := ![0, 1, 0]
  have hπ₂ : Function.Surjective π₂ := fun b ↦ by
    fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  let M2down : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 3], ![6, 1]]
  have hM2down_eq : downwardRowContraction π₂ hπ₂ ex5M = M2down := by
    let w : Fin 2 → Fin 2 → Fin 3 := ![![0, 0], ![1, 1]]
    refine downwardRowContraction_eq_of_witness hπ₂ w (by decide) ?_ ?_
    · intro a b
      rw [Finset.sum_filter, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> simp [w, π₂, ex5M, M2down] <;> norm_num
    · intro i b
      rw [Finset.sum_filter, Fin.sum_univ_three]
      fin_cases i <;> fin_cases b <;> simp [π₂, ex5M, M2down] <;> norm_num
  have hM2down_nn : M2down.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M2down]
  have hM2down_rho : perronRoot M2down = 2 + Real.sqrt 19 :=
    fin_two_perronRoot_eq_add_sqrt hM2down_nn (by simp [M2down, trace_fin_two]; norm_num)
      (by simp [M2down, det_fin_two]; norm_num)
  have hdown_le : 2 + Real.sqrt 19 ≤ perronRoot ex5M := by
    have h := perronRoot_downwardRowContraction_le hπ₂ ex5M_nonneg
    rwa [hM2down_eq, hM2down_rho] at h
  exact ⟨hstd.1, hstd.2, hup_le, hdown_le⟩

/-- Standard column-sum bounds and `2 × 2` column-contraction refinement for `ex5M`:
`(5 + √65) / 2 ≤ perronRoot ex5M ≤ 8`. -/
theorem ex5_col_bounds :
    6 ≤ perronRoot ex5M ∧ perronRoot ex5M ≤ 8 ∧
      (5 + Real.sqrt 65) / 2 ≤ perronRoot ex5M := by
  have hstd := colSum_bounds_perronRoot ex5M_nonneg
  have hmin :
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 3 ↦ ∑ i : Fin 3, ex5M i j) = 6 := by
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le (fun j : Fin 3 ↦ ∑ i : Fin 3, ex5M i j)
        (Finset.mem_univ 2)).trans_eq (by simp [ex5M, Fin.sum_univ_three]; norm_num)
    · refine Finset.le_inf' _ _ fun j _ ↦ ?_
      fin_cases j <;> simp [ex5M, Fin.sum_univ_three] <;> norm_num
  have hmax :
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 3 ↦ ∑ i : Fin 3, ex5M i j) = 8 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j <;> simp [ex5M, Fin.sum_univ_three] <;> norm_num
    · exact (show (8 : ℝ) = ∑ i : Fin 3, ex5M i 0 by
        simp [ex5M, Fin.sum_univ_three]; norm_num).trans_le
        (Finset.le_sup' (fun j : Fin 3 ↦ ∑ i : Fin 3, ex5M i j) (Finset.mem_univ 0))
  rw [hmin, hmax] at hstd
  let πc : Fin 3 → Fin 2 := ![0, 1, 1]
  have hπc : Function.Surjective πc := fun b ↦ by
    fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  let Mc : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![7, 4]]
  have hMc_eq : downwardColContraction πc hπc ex5M = Mc := by
    rw [downwardColContraction_def]
    let w : Fin 2 → Fin 2 → Fin 3 := ![![0, 0], ![2, 2]]
    have hrow : downwardRowContraction πc hπc ex5Mᵀ = Mcᵀ := by
      refine downwardRowContraction_eq_of_witness hπc w (by decide) ?_ ?_
      · intro a b
        rw [Finset.sum_filter, Fin.sum_univ_three]
        fin_cases a <;> fin_cases b <;> simp [w, πc, ex5M, Mc] <;> norm_num
      · intro i b
        rw [Finset.sum_filter, Fin.sum_univ_three]
        fin_cases i <;> fin_cases b <;> simp [πc, ex5M, Mc] <;> norm_num
    rw [hrow, transpose_transpose]
  have hMc_nn : Mc.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [Mc]
  have hMc_rho : perronRoot Mc = (5 + Real.sqrt 65) / 2 :=
    fin_two_perronRoot_eq_sqrt hMc_nn (by simp [Mc, trace_fin_two]; norm_num)
      (by simp [Mc, det_fin_two]; norm_num)
  have hle_col : (5 + Real.sqrt 65) / 2 ≤ perronRoot ex5M := by
    have h := perronRoot_downwardColContraction_le hπc ex5M_nonneg
    rwa [hMc_eq, hMc_rho] at h
  exact ⟨hstd.1, hstd.2, hle_col⟩

end Example5

section Example6

/-- `5 × 5` nonnegative matrix with `{0, 2, 4}`-vs-`{1, 3}` contraction refinement. -/
def ex6M : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![1, 3, 2, 1, 2],
      ![7, 1, 1, 3, 3],
      ![2, 4, 3, 1, 0],
      ![1, 1, 5, 2, 2],
      ![4, 3, 0, 2, 1]]

/-- `ex6M` is entrywise nonnegative. -/
theorem ex6M_nonneg : ex6M.IsEntrywiseNonneg := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> norm_num [ex6M]

/-- Downward `2 × 2` contraction `M^↓ = [[5, 4], [8, 3]]` of `ex6M`. -/
def ex6Down : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 4], ![8, 3]]

/-- Upward `2 × 2` contraction `M^↑ = [[5, 5], [11, 4]]` of `ex6M`. -/
def ex6Up : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 5], ![11, 4]]

/-- Standard column-sum bounds `8 ≤ ρ(M) ≤ 15` and sharpened `2 × 2` contraction bounds
`4 + √33 = ρ(M^↓) ≤ ρ(M) ≤ ρ(M^↑) = (9 + √221) / 2` for `ex6M`. -/
theorem ex6_bounds :
    8 ≤ perronRoot ex6M ∧ perronRoot ex6M ≤ 15 ∧
      perronRoot ex6Down = 4 + Real.sqrt 33 ∧
      perronRoot ex6Up = (9 + Real.sqrt 221) / 2 ∧
      4 + Real.sqrt 33 ≤ perronRoot ex6M ∧
      perronRoot ex6M ≤ (9 + Real.sqrt 221) / 2 := by
  have hcol := colSum_bounds_perronRoot ex6M_nonneg
  have hmin :
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 5 ↦ ∑ i : Fin 5, ex6M i j) = 8 := by
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le (fun j : Fin 5 ↦ ∑ i : Fin 5, ex6M i j)
        (Finset.mem_univ 4)).trans_eq (by simp [ex6M, Fin.sum_univ_five]; norm_num)
    · refine Finset.le_inf' _ _ fun j _ ↦ ?_
      fin_cases j <;> simp [ex6M, Fin.sum_univ_five] <;> norm_num
  have hmax :
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 5 ↦ ∑ i : Fin 5, ex6M i j) = 15 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j <;> simp [ex6M, Fin.sum_univ_five] <;> norm_num
    · exact (show (15 : ℝ) = ∑ i : Fin 5, ex6M i 0 by
        simp [ex6M, Fin.sum_univ_five]; norm_num).trans_le
        (Finset.le_sup' (fun j : Fin 5 ↦ ∑ i : Fin 5, ex6M i j) (Finset.mem_univ 0))
  rw [hmin, hmax] at hcol
  let π : Fin 5 → Fin 2 := ![0, 1, 0, 1, 0]
  have hπ : Function.Surjective π := fun b ↦ by
    fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  let wDown : Fin 2 → Fin 2 → Fin 5 := ![![0, 0], ![3, 3]]
  let wUp : Fin 2 → Fin 2 → Fin 5 := ![![0, 2], ![1, 1]]
  have hDown_eq : downwardRowContraction π hπ ex6M = ex6Down := by
    refine downwardRowContraction_eq_of_witness hπ wDown (by decide) ?_ ?_
    · intro a b
      rw [Finset.sum_filter, Fin.sum_univ_five]
      fin_cases a <;> fin_cases b <;> simp [wDown, π, ex6M, ex6Down] <;> norm_num
    · intro i b
      rw [Finset.sum_filter, Fin.sum_univ_five]
      fin_cases i <;> fin_cases b <;> simp [π, ex6M, ex6Down] <;> norm_num
  have hUp_eq : upwardRowContraction π hπ ex6M = ex6Up := by
    refine upwardRowContraction_eq_of_witness hπ wUp (by decide) ?_ ?_
    · intro a b
      rw [Finset.sum_filter, Fin.sum_univ_five]
      fin_cases a <;> fin_cases b <;> simp [wUp, π, ex6M, ex6Up] <;> norm_num
    · intro i b
      rw [Finset.sum_filter, Fin.sum_univ_five]
      fin_cases i <;> fin_cases b <;> simp [π, ex6M, ex6Up] <;> norm_num
  have hDown_nn : ex6Down.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex6Down]
  have hUp_nn : ex6Up.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex6Up]
  have hDown_rho : perronRoot ex6Down = 4 + Real.sqrt 33 :=
    fin_two_perronRoot_eq_add_sqrt hDown_nn (by simp [ex6Down, trace_fin_two]; norm_num)
      (by simp [ex6Down, det_fin_two]; norm_num)
  have hUp_rho : perronRoot ex6Up = (9 + Real.sqrt 221) / 2 :=
    fin_two_perronRoot_eq_sqrt hUp_nn (by simp [ex6Up, trace_fin_two]; norm_num)
      (by simp [ex6Up, det_fin_two]; norm_num)
  have hle_down : 4 + Real.sqrt 33 ≤ perronRoot ex6M := by
    have h := perronRoot_downwardRowContraction_le hπ ex6M_nonneg
    rwa [hDown_eq, hDown_rho] at h
  have hle_up : perronRoot ex6M ≤ (9 + Real.sqrt 221) / 2 := by
    have h := perronRoot_le_upwardRowContraction hπ ex6M_nonneg
    rwa [hUp_eq, hUp_rho] at h
  exact ⟨hcol.1, hcol.2, hDown_rho, hUp_rho, hle_down, hle_up⟩

/-- Disproof of the stated value `(9 + √153) / 2` for `ex6Up`: for the `5 × 5` matrix `ex6M`
and its upward contraction `ex6Up = [[5, 5], [11, 4]]`, the true spectral radius is
`(9 + √221) / 2 ≠ (9 + √153) / 2`, and `(9 + √153) / 2 < perronRoot ex6M`. -/
theorem ex6_claimed_upper_bound_erratum :
    perronRoot ex6Up ≠ (9 + Real.sqrt 153) / 2 ∧
      (9 + Real.sqrt 153) / 2 < perronRoot ex6M := by
  have hUp_rho : perronRoot ex6Up = (9 + Real.sqrt 221) / 2 := ex6_bounds.2.2.2.1
  have hne : perronRoot ex6Up ≠ (9 + Real.sqrt 153) / 2 := by
    intro heq
    rw [hUp_rho] at heq
    have hsq : Real.sqrt 221 = Real.sqrt 153 := by linarith
    have h221 : (221 : ℝ) = 153 := by
      have h1 := congrArg (fun x : ℝ ↦ x ^ 2) hsq
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at h1
      exact h1
    norm_num at h221
  let v : Fin 5 → ℝ := ![17, 25, 19, 19, 18]
  have hv_nn : 0 ≤ v := fun i ↦ by fin_cases i <;> norm_num [v]
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 0
    norm_num [v] at this
  have hMv : (54 / 5 : ℝ) • v ≤ ex6M *ᵥ v := fun i ↦ by
    fin_cases i <;> simp [ex6M, v, mulVec, dotProduct, Fin.sum_univ_five] <;> norm_num
  have hspec := ofReal_le_spectralRadius_of_smul_le_mulVec ex6M_nonneg hv_nn hv_ne hMv
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot ex6M,
    ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg ex6M)] at hspec
  have hsqrt_lt : Real.sqrt 153 < 63 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlt : (9 + Real.sqrt 153) / 2 < perronRoot ex6M := by linarith
  exact ⟨hne, hlt⟩

end Example6

section Example7

/-- `4 × 4` matrix `A` for the two-matrix comparison example. -/
def ex7A : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![2, 1, 1, 2], ![1, 1, 3, 0], ![0, 0, 2, 1], ![1, 2, 0, 4]]

/-- `3 × 3` matrix `B` for the two-matrix comparison example. -/
def ex7B : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 2, 2], ![3, 1, 3], ![1, 1, 5]]

/-- Permutation `(1, 2, 3, 4) ↦ (3, 1, 2, 4)` (in 0-based indexing: `0 ↦ 2, 1 ↦ 0, 2 ↦ 1, 3 ↦ 3`).
-/
def ex7Perm : Equiv.Perm (Fin 4) where
  toFun := ![2, 0, 1, 3]
  invFun := ![1, 2, 0, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Permuted matrix `\tilde A = ex7A.reindex ex7Perm ex7Perm`. -/
def ex7Atilde : Matrix (Fin 4) (Fin 4) ℝ := ex7A.reindex ex7Perm ex7Perm

/-- Upward `2 × 2` contraction `A^↑ = [[4, 1], [2, 5]]`. -/
def ex7Aup : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![2, 5]]

/-- Downward `2 × 2` contraction `B^↓ = [[3, 2], [2, 5]]`. -/
def ex7Bdown : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 2], ![2, 5]]

/-- Strict comparison `perronRoot ex7A < perronRoot ex7B` via `perronRoot ex7Aup = 6` and
`perronRoot ex7Bdown = 4 + √5 > 6`. -/
theorem ex7_strict_comparison :
    perronRoot ex7Aup = 6 ∧
      perronRoot ex7Bdown = 4 + Real.sqrt 5 ∧
      perronRoot ex7A < perronRoot ex7B := by
  have hA_nn : ex7A.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex7A]
  have hB_nn : ex7B.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex7B]
  have hAtilde_nn : ex7Atilde.IsEntrywiseNonneg := IsEntrywiseNonneg.reindex (e := ex7Perm) hA_nn
  have hAup_nn : ex7Aup.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex7Aup]
  have hBdown_nn : ex7Bdown.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex7Bdown]
  let πA : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  have hπA : Function.Surjective πA := fun b ↦ by
    fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  let πB : Fin 3 → Fin 2 := ![0, 0, 1]
  have hπB : Function.Surjective πB := fun b ↦ by
    fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  let wA : Fin 2 → Fin 2 → Fin 4 := ![![0, 0], ![2, 3]]
  have hAup_eq : upwardRowContraction πA hπA ex7Atilde = ex7Aup := by
    refine upwardRowContraction_eq_of_witness hπA wA (by decide) ?_ ?_
    · intro a b
      rw [Finset.sum_filter, Fin.sum_univ_four]
      fin_cases a <;> fin_cases b <;>
        simp [wA, πA, ex7Atilde, ex7A, ex7Perm, ex7Aup, reindex_apply] <;> norm_num
    · intro i b
      rw [Finset.sum_filter, Fin.sum_univ_four]
      fin_cases i <;> fin_cases b <;>
        simp [πA, ex7Atilde, ex7A, ex7Perm, ex7Aup, reindex_apply] <;> norm_num
  let wB : Fin 2 → Fin 2 → Fin 3 := ![![0, 0], ![2, 2]]
  have hBdown_eq : downwardRowContraction πB hπB ex7B = ex7Bdown := by
    refine downwardRowContraction_eq_of_witness hπB wB (by decide) ?_ ?_
    · intro a b
      rw [Finset.sum_filter, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> simp [wB, πB, ex7B, ex7Bdown] <;> norm_num
    · intro i b
      rw [Finset.sum_filter, Fin.sum_univ_three]
      fin_cases i <;> fin_cases b <;> simp [πB, ex7B, ex7Bdown] <;> norm_num
  have hAup_rho : perronRoot ex7Aup = 6 :=
    perronRoot_eq_of_colSum_const hAup_nn fun j ↦ by
      fin_cases j <;> simp [ex7Aup] <;> norm_num
  have hBdown_rho : perronRoot ex7Bdown = 4 + Real.sqrt 5 :=
    fin_two_perronRoot_eq_add_sqrt hBdown_nn (by simp [ex7Bdown, trace_fin_two]; norm_num)
      (by simp [ex7Bdown, det_fin_two]; norm_num)
  have hA_le : perronRoot ex7A ≤ 6 := by
    calc perronRoot ex7A = perronRoot ex7Atilde := (perronRoot_reindex ex7Perm ex7A).symm
      _ ≤ perronRoot (upwardRowContraction πA hπA ex7Atilde) :=
          perronRoot_le_upwardRowContraction hπA hAtilde_nn
      _ = 6 := by rw [hAup_eq, hAup_rho]
  have hB_ge : 4 + Real.sqrt 5 ≤ perronRoot ex7B := by
    calc 4 + Real.sqrt 5 = perronRoot ex7Bdown := hBdown_rho.symm
      _ = perronRoot (downwardRowContraction πB hπB ex7B) := by rw [hBdown_eq]
      _ ≤ perronRoot ex7B := perronRoot_downwardRowContraction_le hπB hB_nn
  have hsqrt5 : 2 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact ⟨hAup_rho, hBdown_rho, by linarith⟩

end Example7

end Papers.arxiv_2202_13776
