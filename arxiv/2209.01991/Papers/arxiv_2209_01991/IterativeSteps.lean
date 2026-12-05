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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2209_01991.ExtremalCriteria

/-!
# Row Euclidean Norms, Sorting Permutations, and Iterative Algorithm Traces

Row Euclidean (`ℓ²`) norms, sorting-permutation existence lemmas for row norms, absolute row sums,
and vectors, and faithful single-step transition relations and infinite execution traces for the
iterative Perron-root maximization algorithm and the repaired minimization algorithm on
row-permuted matrix sets `Papers.arxiv_2209_01991.rowPermutedSet`.

## Main declarations

* `Papers.arxiv_2209_01991.rowEuclideanNorm`,
  `Papers.arxiv_2209_01991.rowEuclideanNorm_def`,
  `Papers.arxiv_2209_01991.rowEuclideanNorm_apply`,
  `Papers.arxiv_2209_01991.rowEuclideanNorm_nonneg`,
  `Papers.arxiv_2209_01991.rowEuclideanNorm_sq`,
  `Papers.arxiv_2209_01991.rowEuclideanNorm_permMatrix_mul`,
  `Papers.arxiv_2209_01991.exists_isPermutationMatrix_monotone_rowEuclideanNorm`,
  `Papers.arxiv_2209_01991.exists_isPermutationMatrix_antitone_rowEuclideanNorm`,
  `Papers.arxiv_2209_01991.exists_isPermutationMatrix_antitone_abs_rowSum`,
  `Papers.arxiv_2209_01991.exists_isPermutationMatrix_monotone_mulVec`,
  `Papers.arxiv_2209_01991.exists_isPermutationMatrix_antitone_mulVec`.
* `Papers.arxiv_2209_01991.monotone_of_isIrreducible_of_isPerronEigenvector`,
  `Papers.arxiv_2209_01991.IsMaxIterStep`,
  `Papers.arxiv_2209_01991.isMaxIterStep_def`,
  `Papers.arxiv_2209_01991.isMaxIterStep_iff`,
  `Papers.arxiv_2209_01991.IsMaxIterStep.isPermutationMatrix`,
  `Papers.arxiv_2209_01991.IsMaxIterStep.next_isPermutationMatrix`,
  `Papers.arxiv_2209_01991.IsMaxIterStep.exists_monotone_of_eq_one`,
  `Papers.arxiv_2209_01991.IsMaxIterStep.exists_not_monotone_of_ne_one`,
  `Papers.arxiv_2209_01991.IsMaxIterStep.eq_one_iff_forall_monotone`,
  `Papers.arxiv_2209_01991.IsMaxIterStep.eq_one_iff_monotone`.
* `Papers.arxiv_2209_01991.IsMinIterStep`,
  `Papers.arxiv_2209_01991.isMinIterStep_def`,
  `Papers.arxiv_2209_01991.isMinIterStep_iff`,
  `Papers.arxiv_2209_01991.isMinIterStep_iff_isMaxIterStep`,
  `Papers.arxiv_2209_01991.IsMinIterStep.isPermutationMatrix`,
  `Papers.arxiv_2209_01991.IsMinIterStep.next_isPermutationMatrix`,
  `Papers.arxiv_2209_01991.IsMinIterStep.exists_monotone_of_eq_one`,
  `Papers.arxiv_2209_01991.IsMinIterStep.exists_not_monotone_of_ne_one`,
  `Papers.arxiv_2209_01991.IsMinIterStep.eq_one_iff_forall_monotone`,
  `Papers.arxiv_2209_01991.IsMinIterStep.eq_one_iff_monotone`.
* `Papers.arxiv_2209_01991.exists_isMaxIterStep`,
  `Papers.arxiv_2209_01991.exists_isMinIterStep`,
  `Papers.arxiv_2209_01991.IsMaxExecTrace`,
  `Papers.arxiv_2209_01991.isMaxExecTrace_def`,
  `Papers.arxiv_2209_01991.isMaxExecTrace_iff`,
  `Papers.arxiv_2209_01991.IsMaxExecTrace.isPermutationMatrix_qseq`,
  `Papers.arxiv_2209_01991.IsMaxExecTrace.isPermutationMatrix_pseq`,
  `Papers.arxiv_2209_01991.IsMinExecTrace`,
  `Papers.arxiv_2209_01991.isMinExecTrace_def`,
  `Papers.arxiv_2209_01991.isMinExecTrace_iff`,
  `Papers.arxiv_2209_01991.IsMinExecTrace.isPermutationMatrix_qseq`,
  `Papers.arxiv_2209_01991.IsMinExecTrace.isPermutationMatrix_pseq`,
  `Papers.arxiv_2209_01991.exists_isMaxExecTrace`,
  `Papers.arxiv_2209_01991.exists_isMinExecTrace`,
  `Papers.arxiv_2209_01991.exists_isMinExecTrace_antitone_abs_rowSum`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.01991v1`), Section 4
(lines 999–1043):
* Algorithm 1 (`\label{a:max}`, lines 999–1020):
  `Papers.arxiv_2209_01991.rowEuclideanNorm`,
  `Papers.arxiv_2209_01991.exists_isPermutationMatrix_monotone_rowEuclideanNorm`,
  `Papers.arxiv_2209_01991.exists_isPermutationMatrix_monotone_mulVec`,
  `Papers.arxiv_2209_01991.IsMaxIterStep`,
  `Papers.arxiv_2209_01991.IsMaxIterStep.eq_one_iff_monotone`,
  `Papers.arxiv_2209_01991.exists_isMaxIterStep`,
  `Papers.arxiv_2209_01991.IsMaxExecTrace`,
  `Papers.arxiv_2209_01991.exists_isMaxExecTrace`.
* Algorithm 2 (`\label{a:min}`, lines 1022–1043, repaired in Steps 6–7):
  `Papers.arxiv_2209_01991.exists_isPermutationMatrix_antitone_rowEuclideanNorm`,
  `Papers.arxiv_2209_01991.exists_isPermutationMatrix_antitone_abs_rowSum`,
  `Papers.arxiv_2209_01991.exists_isPermutationMatrix_antitone_mulVec`,
  `Papers.arxiv_2209_01991.IsMinIterStep`,
  `Papers.arxiv_2209_01991.IsMinIterStep.eq_one_iff_monotone`,
  `Papers.arxiv_2209_01991.exists_isMinIterStep`,
  `Papers.arxiv_2209_01991.IsMinExecTrace`,
  `Papers.arxiv_2209_01991.exists_isMinExecTrace`,
  `Papers.arxiv_2209_01991.exists_isMinExecTrace_antitone_abs_rowSum`.

## Formalization Notes

* **Erratum 1 (Algorithm 2 sorting direction in Steps 6–7, lines 1033–1035)**: In `main.tex`,
  Algorithm 2 places each row of `C_0 = rowSortDesc A` in descending (`Antitone`) order in
  Step 1, but Steps 6–7 test whether the Perron eigenvector `x` of `C` is in descending order and
  permute `P *ᵥ x` into descending order, which aligns `x` similarly with the descending rows of
  `C` and increases rather than decreases `perronRoot`. Attaining
  `sInf (perronRoot '' rowPermutedSet A)` requires sorting `x` and `P *ᵥ x` in *ascending*
  (`Monotone`) order in Steps 6–7 (`Papers.arxiv_2209_01991.IsMinIterStep`).
-/

public section

namespace Papers.arxiv_2209_01991

open Matrix
open scoped Matrix

/-! ### 1. Row Euclidean norms and sorting-permutation existence -/

section RowNormAndSorting

variable {n : ℕ}

/-- The Euclidean (`ℓ²`) norm of row `i` of a square real matrix `A : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def rowEuclideanNorm (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ‖WithLp.toLp 2 (A i)‖

theorem rowEuclideanNorm_def (A : Matrix (Fin n) (Fin n) ℝ) :
    rowEuclideanNorm A = fun i ↦ ‖WithLp.toLp 2 (A i)‖ := by
  unfold rowEuclideanNorm; rfl

@[simp, grind =]
theorem rowEuclideanNorm_apply (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowEuclideanNorm A i = ‖WithLp.toLp 2 (A i)‖ := by
  unfold rowEuclideanNorm; rfl

/-- The Euclidean norm of every row of `A` is nonnegative. -/
theorem rowEuclideanNorm_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 ≤ rowEuclideanNorm A i := by
  rw [rowEuclideanNorm_apply]
  exact norm_nonneg _

/-- The squared Euclidean norm of row `i` of `A` equals the sum of squares of its entries. -/
theorem rowEuclideanNorm_sq (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowEuclideanNorm A i ^ 2 = ∑ j, (A i j) ^ 2 := by
  rw [rowEuclideanNorm_apply]
  exact EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (A i))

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

/-- Left-multiplying `A` by the permutation matrix `σ.permMatrix ℝ` permutes `rowEuclideanNorm` by
`σ`. -/
theorem rowEuclideanNorm_permMatrix_mul (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : rowEuclideanNorm (σ.permMatrix ℝ * A) i = rowEuclideanNorm A (σ i) := by
  simp [permMatrix_mul_row]

/-- For every matrix `C₀`, there exists a permutation matrix `Q` sorting the row Euclidean norms of
`Q * C₀` in ascending (`Monotone`) order. -/
theorem exists_isPermutationMatrix_monotone_rowEuclideanNorm (C₀ : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      Q.IsPermutationMatrix ∧ Monotone (rowEuclideanNorm (Q * C₀)) := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort (rowEuclideanNorm C₀)
  refine ⟨σ.permMatrix ℝ, (isPermutationMatrix_def _).mpr ⟨σ, rfl⟩, ?_⟩
  intro i j hij
  rw [rowEuclideanNorm_permMatrix_mul, rowEuclideanNorm_permMatrix_mul]
  exact Tuple.monotone_sort (rowEuclideanNorm C₀) hij

/-- For every matrix `C₀`, there exists a permutation matrix `Q` sorting the row Euclidean norms of
`Q * C₀` in descending (`Antitone`) order. -/
theorem exists_isPermutationMatrix_antitone_rowEuclideanNorm (C₀ : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      Q.IsPermutationMatrix ∧ Antitone (rowEuclideanNorm (Q * C₀)) := by
  let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort (rowEuclideanNorm C₀))
  refine ⟨σ.permMatrix ℝ, (isPermutationMatrix_def _).mpr ⟨σ, rfl⟩, ?_⟩
  intro i j hij
  rw [rowEuclideanNorm_permMatrix_mul, rowEuclideanNorm_permMatrix_mul]
  exact ((Tuple.monotone_sort (rowEuclideanNorm C₀)).comp_antitone Fin.rev_anti) hij

/-- For every matrix `C₀`, there exists a permutation matrix `Q` sorting the absolute row sums
`fun i ↦ |∑ j, (Q * C₀) i j|` in descending (`Antitone`) order. -/
theorem exists_isPermutationMatrix_antitone_abs_rowSum (C₀ : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      Q.IsPermutationMatrix ∧ Antitone fun i ↦ |∑ j, (Q * C₀) i j| := by
  let f : Fin n → ℝ := fun i ↦ |∑ j, C₀ i j|
  let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort f)
  refine ⟨σ.permMatrix ℝ, (isPermutationMatrix_def _).mpr ⟨σ, rfl⟩, ?_⟩
  intro i j hij
  simp only [permMatrix_mul_row]
  exact ((Tuple.monotone_sort f).comp_antitone Fin.rev_anti) hij

/-- For every vector `x : Fin n → ℝ`, there exists a permutation matrix `P` sorting the entries of
`P *ᵥ x` in ascending (`Monotone`) order. -/
theorem exists_isPermutationMatrix_monotone_mulVec (x : Fin n → ℝ) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.IsPermutationMatrix ∧ Monotone (P *ᵥ x) := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  refine ⟨σ.permMatrix ℝ, (isPermutationMatrix_def _).mpr ⟨σ, rfl⟩, ?_⟩
  intro i j hij
  rw [permMatrix_mulVec_apply, permMatrix_mulVec_apply]
  exact Tuple.monotone_sort x hij

/-- For every vector `x : Fin n → ℝ`, there exists a permutation matrix `P` sorting the entries of
`P *ᵥ x` in descending (`Antitone`) order. -/
theorem exists_isPermutationMatrix_antitone_mulVec (x : Fin n → ℝ) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.IsPermutationMatrix ∧ Antitone (P *ᵥ x) := by
  let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort x)
  refine ⟨σ.permMatrix ℝ, (isPermutationMatrix_def _).mpr ⟨σ, rfl⟩, ?_⟩
  intro i j hij
  rw [permMatrix_mulVec_apply, permMatrix_mulVec_apply]
  exact ((Tuple.monotone_sort x).comp_antitone Fin.rev_anti) hij

end RowNormAndSorting

/-! ### 2. Faithful while-loop step relations and execution traces -/

section StepAndTrace

variable {n : ℕ}

/-- On an irreducible real matrix `M`, if one Perron eigenvector `u` is monotone, then every Perron
eigenvector `y` of `M` is a positive scalar multiple of `u` and is therefore monotone. -/
theorem monotone_of_isIrreducible_of_isPerronEigenvector {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsIrreducible) {u y : Fin n → ℝ} (hu : IsPerronEigenvector M u) (hmono : Monotone u)
    (hy : IsPerronEigenvector M y) : Monotone y := by
  obtain ⟨c, hc, rfl⟩ := hM.exists_pos_eq_smul_of_mulVec_eq_smul
    (pos_of_isIrreducible_of_isPerronEigenvector hM hu)
    hu.mulVec_eq hy.nonneg hy.ne_zero hy.mulVec_eq
  exact fun i j hij ↦ mul_le_mul_of_nonneg_left (hmono hij) hc.le

/-- Single while-loop body transition of the maximizing iterative algorithm on base matrix `C₀`
(`C₀ = rowSortAsc A`): choose a Perron eigenvector `x` of `Q * C₀`; if `x` is not monotone, choose
a permutation matrix `P` sorting `P *ᵥ x` in ascending order, otherwise set `P = 1`; and update
`Q' = P * Q`. -/
def IsMaxIterStep (C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ x : Fin n → ℝ, IsPerronEigenvector (Q * C₀) x ∧
    ((¬ Monotone x ∧ P.IsPermutationMatrix ∧ Monotone (P *ᵥ x)) ∨ (Monotone x ∧ P = 1)) ∧
    Q' = P * Q

theorem isMaxIterStep_def (C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ) :
    IsMaxIterStep C₀ Q P Q' ↔
      ∃ x : Fin n → ℝ, IsPerronEigenvector (Q * C₀) x ∧
        ((¬ Monotone x ∧ P.IsPermutationMatrix ∧ Monotone (P *ᵥ x)) ∨ (Monotone x ∧ P = 1)) ∧
        Q' = P * Q := by
  unfold IsMaxIterStep; rfl

@[simp, grind =]
theorem isMaxIterStep_iff {C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ} :
    IsMaxIterStep C₀ Q P Q' ↔
      ∃ x : Fin n → ℝ, IsPerronEigenvector (Q * C₀) x ∧
        ((¬ Monotone x ∧ P.IsPermutationMatrix ∧ Monotone (P *ᵥ x)) ∨ (Monotone x ∧ P = 1)) ∧
        Q' = P * Q := by
  unfold IsMaxIterStep; rfl

/-- Every step matrix `P` produced by `IsMaxIterStep` is a permutation matrix. -/
theorem IsMaxIterStep.isPermutationMatrix {C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ}
    (hstep : IsMaxIterStep C₀ Q P Q') : P.IsPermutationMatrix := by
  obtain ⟨_, _, hbranch, _⟩ := isMaxIterStep_iff.mp hstep
  rcases hbranch with ⟨_, hP, _⟩ | ⟨_, rfl⟩
  · exact hP
  · exact isPermutationMatrix_one

/-- `IsMaxIterStep` preserves `IsPermutationMatrix` from `Q` to `Q'`. -/
theorem IsMaxIterStep.next_isPermutationMatrix {C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ}
    (hstep : IsMaxIterStep C₀ Q P Q') (hQ : Q.IsPermutationMatrix) : Q'.IsPermutationMatrix := by
  have hP := hstep.isPermutationMatrix
  obtain ⟨_, _, _, rfl⟩ := isMaxIterStep_iff.mp hstep
  exact isPermutationMatrix_mul hP hQ

/-- When a step sets `P = 1`, `Q * C₀` admits a monotone Perron eigenvector and `Q' = Q`. -/
theorem IsMaxIterStep.exists_monotone_of_eq_one {C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ}
    (hstep : IsMaxIterStep C₀ Q P Q') (hP : P = 1) :
    (∃ x : Fin n → ℝ, IsPerronEigenvector (Q * C₀) x ∧ Monotone x) ∧ Q' = Q := by
  subst hP
  obtain ⟨x, hx, hbranch, rfl⟩ := isMaxIterStep_iff.mp hstep
  rcases hbranch with ⟨hnot, _, h1x⟩ | ⟨hmono, _⟩
  · rw [one_mulVec] at h1x
    exact absurd h1x hnot
  · exact ⟨⟨x, hx, hmono⟩, Matrix.one_mul Q⟩

/-- When a step has `P ≠ 1`, it arises from a non-monotone Perron eigenvector `x` of `Q * C₀` sorted
into ascending order by `P`. -/
theorem IsMaxIterStep.exists_not_monotone_of_ne_one {C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ}
    (hstep : IsMaxIterStep C₀ Q P Q') (hP : P ≠ 1) :
    (∃ x : Fin n → ℝ,
      IsPerronEigenvector (Q * C₀) x ∧ ¬ Monotone x ∧ P.IsPermutationMatrix ∧ Monotone (P *ᵥ x)) ∧
      Q' = P * Q := by
  obtain ⟨x, hx, hbranch, hQ'⟩ := isMaxIterStep_iff.mp hstep
  rcases hbranch with ⟨hnot, hPperm, hPx⟩ | ⟨_, rfl⟩
  · exact ⟨⟨x, hx, hnot, hPperm, hPx⟩, hQ'⟩
  · exact absurd rfl hP

/-- When `Q * C₀` is irreducible, the loop-termination condition `P = 1` in `IsMaxIterStep` is
equivalent to every Perron eigenvector of `Q * C₀` being monotone. -/
theorem IsMaxIterStep.eq_one_iff_forall_monotone {C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ}
    (hstep : IsMaxIterStep C₀ Q P Q') (hirr : (Q * C₀).IsIrreducible) :
    P = 1 ↔ ∀ x : Fin n → ℝ, IsPerronEigenvector (Q * C₀) x → Monotone x := by
  refine ⟨fun hP y hy ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨⟨x, hx, hmono⟩, _⟩ := hstep.exists_monotone_of_eq_one hP
    exact monotone_of_isIrreducible_of_isPerronEigenvector hirr hx hmono hy
  · obtain ⟨x, hx, hbranch, _⟩ := isMaxIterStep_iff.mp hstep
    rcases hbranch with ⟨hnot, _, _⟩ | ⟨_, hP⟩
    · exact absurd (hall x hx) hnot
    · exact hP

/-- When `Q * C₀` is irreducible and `x` is any Perron eigenvector of `Q * C₀`, `P = 1` in
`IsMaxIterStep` holds if and only if `Monotone x`. -/
theorem IsMaxIterStep.eq_one_iff_monotone {C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ}
    (hstep : IsMaxIterStep C₀ Q P Q') (hirr : (Q * C₀).IsIrreducible) {x : Fin n → ℝ}
    (hx : IsPerronEigenvector (Q * C₀) x) : P = 1 ↔ Monotone x := by
  rw [hstep.eq_one_iff_forall_monotone hirr]
  exact ⟨fun hall ↦ hall x hx,
    fun hmono y hy ↦ monotone_of_isIrreducible_of_isPerronEigenvector hirr hx hmono hy⟩

/-- Single while-loop body transition of the repaired minimizing iterative algorithm on descending
row-sorted base matrix `C₀` (`C₀ = rowSortDesc A`): choose a Perron eigenvector `x` of `Q * C₀`; if
`x` is not monotone (ascending), choose a permutation matrix `P` sorting `P *ᵥ x` in ascending
order, otherwise set `P = 1`; and update `Q' = P * Q`. -/
def IsMinIterStep (C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ x : Fin n → ℝ, IsPerronEigenvector (Q * C₀) x ∧
    ((¬ Monotone x ∧ P.IsPermutationMatrix ∧ Monotone (P *ᵥ x)) ∨ (Monotone x ∧ P = 1)) ∧
    Q' = P * Q

theorem isMinIterStep_def (C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ) :
    IsMinIterStep C₀ Q P Q' ↔
      ∃ x : Fin n → ℝ, IsPerronEigenvector (Q * C₀) x ∧
        ((¬ Monotone x ∧ P.IsPermutationMatrix ∧ Monotone (P *ᵥ x)) ∨ (Monotone x ∧ P = 1)) ∧
        Q' = P * Q := by
  unfold IsMinIterStep; rfl

@[simp, grind =]
theorem isMinIterStep_iff {C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ} :
    IsMinIterStep C₀ Q P Q' ↔
      ∃ x : Fin n → ℝ, IsPerronEigenvector (Q * C₀) x ∧
        ((¬ Monotone x ∧ P.IsPermutationMatrix ∧ Monotone (P *ᵥ x)) ∨ (Monotone x ∧ P = 1)) ∧
        Q' = P * Q := by
  unfold IsMinIterStep; rfl

/-- The repaired minimizing while-loop transition on a given base matrix `C₀` has the same step
relation as `IsMaxIterStep` (applied to `C₀ = rowSortDesc A` instead of `rowSortAsc A`). -/
theorem isMinIterStep_iff_isMaxIterStep {C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ} :
    IsMinIterStep C₀ Q P Q' ↔ IsMaxIterStep C₀ Q P Q' := by
  rw [isMinIterStep_iff, isMaxIterStep_iff]

/-- Every step matrix `P` produced by `IsMinIterStep` is a permutation matrix. -/
theorem IsMinIterStep.isPermutationMatrix {C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ}
    (hstep : IsMinIterStep C₀ Q P Q') : P.IsPermutationMatrix :=
  (isMinIterStep_iff_isMaxIterStep.mp hstep).isPermutationMatrix

/-- `IsMinIterStep` preserves `IsPermutationMatrix` from `Q` to `Q'`. -/
theorem IsMinIterStep.next_isPermutationMatrix {C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ}
    (hstep : IsMinIterStep C₀ Q P Q') (hQ : Q.IsPermutationMatrix) : Q'.IsPermutationMatrix :=
  (isMinIterStep_iff_isMaxIterStep.mp hstep).next_isPermutationMatrix hQ

/-- When a repaired minimizing step sets `P = 1`, `Q * C₀` admits a monotone Perron eigenvector and
`Q' = Q`. -/
theorem IsMinIterStep.exists_monotone_of_eq_one {C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ}
    (hstep : IsMinIterStep C₀ Q P Q') (hP : P = 1) :
    (∃ x : Fin n → ℝ, IsPerronEigenvector (Q * C₀) x ∧ Monotone x) ∧ Q' = Q :=
  (isMinIterStep_iff_isMaxIterStep.mp hstep).exists_monotone_of_eq_one hP

/-- When a repaired minimizing step has `P ≠ 1`, it arises from a non-monotone Perron eigenvector
`x` of `Q * C₀` sorted into ascending order by `P`. -/
theorem IsMinIterStep.exists_not_monotone_of_ne_one {C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ}
    (hstep : IsMinIterStep C₀ Q P Q') (hP : P ≠ 1) :
    (∃ x : Fin n → ℝ,
      IsPerronEigenvector (Q * C₀) x ∧ ¬ Monotone x ∧ P.IsPermutationMatrix ∧ Monotone (P *ᵥ x)) ∧
      Q' = P * Q :=
  (isMinIterStep_iff_isMaxIterStep.mp hstep).exists_not_monotone_of_ne_one hP

/-- When `Q * C₀` is irreducible, `P = 1` in `IsMinIterStep` holds if and only if every Perron
eigenvector of `Q * C₀` is monotone. -/
theorem IsMinIterStep.eq_one_iff_forall_monotone {C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ}
    (hstep : IsMinIterStep C₀ Q P Q') (hirr : (Q * C₀).IsIrreducible) :
    P = 1 ↔ ∀ x : Fin n → ℝ, IsPerronEigenvector (Q * C₀) x → Monotone x :=
  (isMinIterStep_iff_isMaxIterStep.mp hstep).eq_one_iff_forall_monotone hirr

/-- When `Q * C₀` is irreducible and `x` is any Perron eigenvector of `Q * C₀`, `P = 1` in
`IsMinIterStep` holds if and only if `Monotone x`. -/
theorem IsMinIterStep.eq_one_iff_monotone {C₀ Q P Q' : Matrix (Fin n) (Fin n) ℝ}
    (hstep : IsMinIterStep C₀ Q P Q') (hirr : (Q * C₀).IsIrreducible) {x : Fin n → ℝ}
    (hx : IsPerronEigenvector (Q * C₀) x) : P = 1 ↔ Monotone x :=
  (isMinIterStep_iff_isMaxIterStep.mp hstep).eq_one_iff_monotone hirr hx

private theorem mul_nonneg_of_isPermutationMatrix {Q M : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsPermutationMatrix) (hM : ∀ i j, 0 ≤ M i j) (i j : Fin n) :
    0 ≤ (Q * M) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (isPermutationMatrix_nonneg hQ i k) (hM k j)

private theorem exists_iterStep_of_nonneg (hn : 1 ≤ n) {C₀ Q : Matrix (Fin n) (Fin n) ℝ}
    (hC₀ : ∀ i j, 0 ≤ C₀ i j) (hQ : Q.IsPermutationMatrix) :
    ∃ P Q' : Matrix (Fin n) (Fin n) ℝ, IsMaxIterStep C₀ Q P Q' := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, hx⟩ := exists_isPerronEigenvector_of_nonneg (mul_nonneg_of_isPermutationMatrix hQ hC₀)
  by_cases hmono : Monotone x
  · exact ⟨1, 1 * Q, isMaxIterStep_iff.mpr ⟨x, hx, Or.inr ⟨hmono, rfl⟩, rfl⟩⟩
  · obtain ⟨P, hP, hPx⟩ := exists_isPermutationMatrix_monotone_mulVec x
    exact ⟨P, P * Q, isMaxIterStep_iff.mpr ⟨x, hx, Or.inl ⟨hmono, hP, hPx⟩, rfl⟩⟩

/-- Step totality for the maximizing algorithm: for `1 ≤ n`, any entrywise nonnegative matrix `A`,
and any permutation matrix `Q`, there exist `P` and `Q'` satisfying
`IsMaxIterStep (rowSortAsc A) Q P Q'`. -/
theorem exists_isMaxIterStep (hn : 1 ≤ n) {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hQ : Q.IsPermutationMatrix) :
    ∃ P Q' : Matrix (Fin n) (Fin n) ℝ, IsMaxIterStep (rowSortAsc A) Q P Q' :=
  exists_iterStep_of_nonneg hn (nonneg_rowSortAsc hA) hQ

/-- Step totality for the repaired minimizing algorithm: for `1 ≤ n`, any entrywise nonnegative
matrix `A`, and any permutation matrix `Q`, there exist `P` and `Q'` satisfying
`IsMinIterStep (rowSortDesc A) Q P Q'`. -/
theorem exists_isMinIterStep (hn : 1 ≤ n) {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hQ : Q.IsPermutationMatrix) :
    ∃ P Q' : Matrix (Fin n) (Fin n) ℝ, IsMinIterStep (rowSortDesc A) Q P Q' := by
  obtain ⟨P, Q', hstep⟩ := exists_iterStep_of_nonneg hn (nonneg_rowSortDesc hA) hQ
  exact ⟨P, Q', isMinIterStep_iff_isMaxIterStep.mpr hstep⟩

/-- An execution trace `(Qseq, Pseq)` of the maximizing iterative algorithm on `A`: `Qseq 0` is a
permutation matrix, and every step `t` satisfies
`IsMaxIterStep (rowSortAsc A) (Qseq t) (Pseq t) (Qseq (t + 1))`. -/
def IsMaxExecTrace (A : Matrix (Fin n) (Fin n) ℝ)
    (Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (Qseq 0).IsPermutationMatrix ∧
    ∀ t : ℕ, IsMaxIterStep (rowSortAsc A) (Qseq t) (Pseq t) (Qseq (t + 1))

theorem isMaxExecTrace_def (A : Matrix (Fin n) (Fin n) ℝ)
    (Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsMaxExecTrace A Qseq Pseq ↔
      (Qseq 0).IsPermutationMatrix ∧
        ∀ t : ℕ, IsMaxIterStep (rowSortAsc A) (Qseq t) (Pseq t) (Qseq (t + 1)) := by
  unfold IsMaxExecTrace; rfl

@[simp, grind =]
theorem isMaxExecTrace_iff {A : Matrix (Fin n) (Fin n) ℝ}
    {Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} :
    IsMaxExecTrace A Qseq Pseq ↔
      (Qseq 0).IsPermutationMatrix ∧
        ∀ t : ℕ, IsMaxIterStep (rowSortAsc A) (Qseq t) (Pseq t) (Qseq (t + 1)) := by
  unfold IsMaxExecTrace; rfl

/-- Every iterate `Qseq t` along an `IsMaxExecTrace` is a permutation matrix. -/
theorem IsMaxExecTrace.isPermutationMatrix_qseq {A : Matrix (Fin n) (Fin n) ℝ}
    {Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} (htrace : IsMaxExecTrace A Qseq Pseq) (t : ℕ) :
    (Qseq t).IsPermutationMatrix := by
  obtain ⟨h0, hstep⟩ := isMaxExecTrace_iff.mp htrace
  induction t with
  | zero => exact h0
  | succ t ih => exact (hstep t).next_isPermutationMatrix ih

/-- Every step matrix `Pseq t` along an `IsMaxExecTrace` is a permutation matrix. -/
theorem IsMaxExecTrace.isPermutationMatrix_pseq {A : Matrix (Fin n) (Fin n) ℝ}
    {Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} (htrace : IsMaxExecTrace A Qseq Pseq) (t : ℕ) :
    (Pseq t).IsPermutationMatrix :=
  ((isMaxExecTrace_iff.mp htrace).2 t).isPermutationMatrix

/-- An execution trace `(Qseq, Pseq)` of the repaired minimizing iterative algorithm on `A`:
`Qseq 0` is a permutation matrix, and every step `t` satisfies
`IsMinIterStep (rowSortDesc A) (Qseq t) (Pseq t) (Qseq (t + 1))`. -/
def IsMinExecTrace (A : Matrix (Fin n) (Fin n) ℝ)
    (Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (Qseq 0).IsPermutationMatrix ∧
    ∀ t : ℕ, IsMinIterStep (rowSortDesc A) (Qseq t) (Pseq t) (Qseq (t + 1))

theorem isMinExecTrace_def (A : Matrix (Fin n) (Fin n) ℝ)
    (Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsMinExecTrace A Qseq Pseq ↔
      (Qseq 0).IsPermutationMatrix ∧
        ∀ t : ℕ, IsMinIterStep (rowSortDesc A) (Qseq t) (Pseq t) (Qseq (t + 1)) := by
  unfold IsMinExecTrace; rfl

@[simp, grind =]
theorem isMinExecTrace_iff {A : Matrix (Fin n) (Fin n) ℝ}
    {Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} :
    IsMinExecTrace A Qseq Pseq ↔
      (Qseq 0).IsPermutationMatrix ∧
        ∀ t : ℕ, IsMinIterStep (rowSortDesc A) (Qseq t) (Pseq t) (Qseq (t + 1)) := by
  unfold IsMinExecTrace; rfl

/-- Every iterate `Qseq t` along an `IsMinExecTrace` is a permutation matrix. -/
theorem IsMinExecTrace.isPermutationMatrix_qseq {A : Matrix (Fin n) (Fin n) ℝ}
    {Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} (htrace : IsMinExecTrace A Qseq Pseq) (t : ℕ) :
    (Qseq t).IsPermutationMatrix := by
  obtain ⟨h0, hstep⟩ := isMinExecTrace_iff.mp htrace
  induction t with
  | zero => exact h0
  | succ t ih => exact (hstep t).next_isPermutationMatrix ih

/-- Every step matrix `Pseq t` along an `IsMinExecTrace` is a permutation matrix. -/
theorem IsMinExecTrace.isPermutationMatrix_pseq {A : Matrix (Fin n) (Fin n) ℝ}
    {Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} (htrace : IsMinExecTrace A Qseq Pseq) (t : ℕ) :
    (Pseq t).IsPermutationMatrix :=
  ((isMinExecTrace_iff.mp htrace).2 t).isPermutationMatrix

private theorem exists_trace_from_init (hn : 1 ≤ n) {C₀ Q₀ : Matrix (Fin n) (Fin n) ℝ}
    (hC₀ : ∀ i j, 0 ≤ C₀ i j) (hQ₀ : Q₀.IsPermutationMatrix) :
    ∃ Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ,
      Qseq 0 = Q₀ ∧ ∀ t : ℕ, IsMaxIterStep C₀ (Qseq t) (Pseq t) (Qseq (t + 1)) := by
  classical
  have hnext : ∀ Q : {M : Matrix (Fin n) (Fin n) ℝ // M.IsPermutationMatrix},
      ∃ P : Matrix (Fin n) (Fin n) ℝ,
        ∃ Q' : {M : Matrix (Fin n) (Fin n) ℝ // M.IsPermutationMatrix},
          IsMaxIterStep C₀ Q.1 P Q'.1 := fun Q ↦ by
    obtain ⟨P, Q', hstep⟩ := exists_iterStep_of_nonneg hn hC₀ Q.2
    exact ⟨P, ⟨Q', hstep.next_isPermutationMatrix Q.2⟩, hstep⟩
  choose Pfun Qfun hstep using hnext
  let state : ℕ → {M : Matrix (Fin n) (Fin n) ℝ // M.IsPermutationMatrix} :=
    fun t ↦ Nat.rec ⟨Q₀, hQ₀⟩ (fun _ s ↦ Qfun s) t
  exact ⟨fun t ↦ (state t).1, fun t ↦ Pfun (state t), rfl, fun t ↦ hstep (state t)⟩

/-- For `1 ≤ n` and any entrywise nonnegative matrix `A`, there exists an `IsMaxExecTrace` whose
initial permutation `Qseq 0` sorts the row Euclidean norms of `Qseq 0 * rowSortAsc A` in ascending
order. -/
theorem exists_isMaxExecTrace (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    ∃ Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ,
      IsMaxExecTrace A Qseq Pseq ∧
        Monotone (rowEuclideanNorm (Qseq 0 * rowSortAsc A)) := by
  obtain ⟨Q₀, hQ₀, hnorm⟩ := exists_isPermutationMatrix_monotone_rowEuclideanNorm (rowSortAsc A)
  obtain ⟨Qseq, Pseq, h0, hstep⟩ := exists_trace_from_init hn (nonneg_rowSortAsc hA) hQ₀
  exact ⟨Qseq, Pseq, isMaxExecTrace_iff.mpr ⟨h0 ▸ hQ₀, hstep⟩, h0 ▸ hnorm⟩

/-- For `1 ≤ n` and any entrywise nonnegative matrix `A`, there exists an `IsMinExecTrace` whose
initial permutation `Qseq 0` sorts the row Euclidean norms of `Qseq 0 * rowSortDesc A` in descending
order. -/
theorem exists_isMinExecTrace (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    ∃ Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ,
      IsMinExecTrace A Qseq Pseq ∧
        Antitone (rowEuclideanNorm (Qseq 0 * rowSortDesc A)) := by
  obtain ⟨Q₀, hQ₀, hnorm⟩ := exists_isPermutationMatrix_antitone_rowEuclideanNorm (rowSortDesc A)
  obtain ⟨Qseq, Pseq, h0, hstep⟩ := exists_trace_from_init hn (nonneg_rowSortDesc hA) hQ₀
  exact ⟨Qseq, Pseq,
    isMinExecTrace_iff.mpr ⟨h0 ▸ hQ₀, fun t ↦ isMinIterStep_iff_isMaxIterStep.mpr (hstep t)⟩,
    h0 ▸ hnorm⟩

/-- For `1 ≤ n` and any entrywise nonnegative matrix `A`, there exists an `IsMinExecTrace` whose
initial permutation `Qseq 0` sorts the absolute row sums of `Qseq 0 * rowSortDesc A` in descending
order. -/
theorem exists_isMinExecTrace_antitone_abs_rowSum (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    ∃ Qseq Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ,
      IsMinExecTrace A Qseq Pseq ∧
        Antitone fun i ↦ |∑ j, (Qseq 0 * rowSortDesc A) i j| := by
  obtain ⟨Q₀, hQ₀, hnorm⟩ := exists_isPermutationMatrix_antitone_abs_rowSum (rowSortDesc A)
  obtain ⟨Qseq, Pseq, h0, hstep⟩ := exists_trace_from_init hn (nonneg_rowSortDesc hA) hQ₀
  exact ⟨Qseq, Pseq,
    isMinExecTrace_iff.mpr ⟨h0 ▸ hQ₀, fun t ↦ isMinIterStep_iff_isMaxIterStep.mpr (hstep t)⟩,
    h0 ▸ hnorm⟩

end StepAndTrace

end Papers.arxiv_2209_01991
