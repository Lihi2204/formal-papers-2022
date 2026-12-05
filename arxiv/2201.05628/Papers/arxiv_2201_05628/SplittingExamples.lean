module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas P. Wihler, "A note on the Sassenfeld
   criterion and its relation to H-matrices", arXiv:2201.05628,
   https://arxiv.org/abs/2201.05628. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05628.SassenfeldIndex
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Jacobi and Gauss–Seidel Examples and Classical Finite-Difference Bounds

Formalization of the Section 3 Examples (, lines 313–336) and Section 4.3
Examples (lines 474–476) of Thomas P. Wihler, *A note on the Sassenfeld criterion and its
relation to H-matrices* (`arXiv:2201.05628`):

1. **Jacobi preconditioner (`P = diag(A)`)**: H-matrix characterization
   (`isHMatrix_diagPart_iff`), Sassenfeld index upper bound (`sassenfeldIndex_diagPart_le`),
   and explicit Sassenfeld vector formula (`sassenfeldVec_diagPart_apply`).
2. **Gauss–Seidel preconditioner (`P = diag(A) + tril(A) = A.diagPart - A.strictLowerNegPart`)**:
   definition (`gaussSeidelPrecond`), H-matrix characterization
   (`isHMatrix_gaussSeidelPrecond_iff`), Sassenfeld criterion bound
   (`sassenfeldIndex_gaussSeidelPrecond_le`), and recursive Sassenfeld equation `\eqref{eq:SF}`
   (`comparisonMatrix_mulVec_sassenfeldVec_gaussSeidel_apply`).
3. **Classical 1D finite-difference tridiagonal matrix (`\eqref{eq:FDM}`)**:
   `fdmTridiagMatrix`, proof that `fdmTridiagMatrix m` is an H-matrix
   (`fdmTridiagMatrix_isHMatrix`), exact Jacobi Sassenfeld index `μ(A, 2 I_m) = 1` for `m ≥ 3`
   (`sassenfeldIndex_fdmTridiagMatrix_jacobi`), exact closed-form Gauss–Seidel Sassenfeld vector
   (`sassenfeldVec_fdmTridiagMatrix_gaussSeidel_apply`), and exact Gauss–Seidel Sassenfeld index
   `μ(A, diag(A) + tril(A)) = 1 - 2^{1 - m} < 1` (`sassenfeldIndex_fdmTridiagMatrix_gaussSeidel`).
4. **Section 4.3 splitting convergence on H-matrices**: global convergence of Jacobi and
   Gauss–Seidel iterations on H-matrices (`tendsto_iterate_splittingStep_jacobi_of_isHMatrix`,
   `exists_pos_diagonal_sassenfeldIndex_gaussSeidel_lt_one`, and
   `tendsto_iterate_splittingStep_gaussSeidel_of_isHMatrix`).

## Main declarations

- `Papers.arxiv_2201_05628.isHMatrix_diagPart_iff`,
  `Papers.arxiv_2201_05628.sassenfeldIndex_diagPart_le`,
  `Papers.arxiv_2201_05628.sassenfeldVec_diagPart_apply`.
- `Papers.arxiv_2201_05628.gaussSeidelPrecond`,
  `Papers.arxiv_2201_05628.isHMatrix_gaussSeidelPrecond_iff`,
  `Papers.arxiv_2201_05628.sassenfeldIndex_gaussSeidelPrecond_le`,
  `Papers.arxiv_2201_05628.comparisonMatrix_mulVec_sassenfeldVec_gaussSeidel_apply`.
- `Papers.arxiv_2201_05628.fdmTridiagMatrix`,
  `Papers.arxiv_2201_05628.fdmTridiagMatrix_isHMatrix`,
  `Papers.arxiv_2201_05628.sassenfeldIndex_fdmTridiagMatrix_jacobi`,
  `Papers.arxiv_2201_05628.sassenfeldVec_fdmTridiagMatrix_gaussSeidel_apply`,
  `Papers.arxiv_2201_05628.sassenfeldIndex_fdmTridiagMatrix_gaussSeidel`.
- `Papers.arxiv_2201_05628.tendsto_iterate_splittingStep_jacobi_of_isHMatrix`,
  `Papers.arxiv_2201_05628.exists_pos_diagonal_sassenfeldIndex_gaussSeidel_lt_one`,
  `Papers.arxiv_2201_05628.tendsto_iterate_splittingStep_gaussSeidel_of_isHMatrix`.

## Source correspondence

Corresponds to `paper1.tex`:
* Section 3, Example (Jacobi preconditioner, lines 313–328, ):
  `isHMatrix_diagPart_iff`, `sassenfeldIndex_diagPart_le`, `sassenfeldVec_diagPart_apply`,
  `fdmTridiagMatrix`, `fdmTridiagMatrix_isHMatrix`, `sassenfeldIndex_fdmTridiagMatrix_jacobi`.
* Section 3, Example (Gauß–Seidel preconditioner, lines 330–336):
  `gaussSeidelPrecond`, `isHMatrix_gaussSeidelPrecond_iff`,
  `sassenfeldIndex_gaussSeidelPrecond_le`,
  `comparisonMatrix_mulVec_sassenfeldVec_gaussSeidel_apply`,
  `sassenfeldVec_fdmTridiagMatrix_gaussSeidel_apply`,
  `sassenfeldIndex_fdmTridiagMatrix_gaussSeidel`.
* Section 4.3, Examples (lines 474–476):
  `tendsto_iterate_splittingStep_jacobi_of_isHMatrix`,
  `exists_pos_diagonal_sassenfeldIndex_gaussSeidel_lt_one`,
  `tendsto_iterate_splittingStep_gaussSeidel_of_isHMatrix`.

## Formalization Notes

None.
-/

public section

open Filter Matrix
open scoped Matrix.Norms.Operator NNReal ENNReal Topology

namespace Papers.arxiv_2201_05628

section JacobiPreconditioner

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- The diagonal preconditioner `A.diagPart` is an H-matrix if and only if all diagonal entries of
`A` are nonzero. -/
theorem isHMatrix_diagPart_iff (A : Matrix n n K) :
    A.diagPart.IsHMatrix ↔ ∀ i : n, A i i ≠ 0 := by
  rw [diagPart_def, Matrix.isHMatrix_diagonal_iff]
  exact forall_congr' fun i ↦ norm_pos_iff

private lemma entrywiseAbs_sub_diagPart_mulVec_one (A : Matrix n n K) (i : n) :
    ((A - A.diagPart).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) i =
      ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  simp only [mulVec, dotProduct, entrywiseAbs_apply, mul_one, Matrix.sub_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), diagPart_apply_eq, sub_self,
    norm_zero, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [diagPart_apply_ne A (Finset.mem_erase.mp hj).1.symm, sub_zero]

private lemma comparisonMatrix_diagPart_mulVec_apply (A : Matrix n n K) (v : n → ℝ) (i : n) :
    (A.diagPart.comparisonMatrix *ᵥ v) i = ‖A i i‖ * v i := by
  simp only [mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), comparisonMatrix_apply_self,
    diagPart_apply_eq]
  have hzero : ∑ j ∈ Finset.univ.erase i, A.diagPart.comparisonMatrix i j * v j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [comparisonMatrix_apply_ne A.diagPart (Finset.mem_erase.mp hj).1.symm,
        diagPart_apply_ne A (Finset.mem_erase.mp hj).1.symm, norm_zero, neg_zero, zero_mul]
  rw [hzero, add_zero]

/-- **Section 3 Example (Jacobi preconditioner)**: if `∀ i, A i i ≠ 0` and
`(∑_{j ≠ i} ‖A i j‖) / ‖A i i‖ ≤ v i` for all `i`, then `μ(A, diag(A)) ≤ ‖v‖_∞`. -/
theorem sassenfeldIndex_diagPart_le {A : Matrix n n K} (hd : ∀ i : n, A i i ≠ 0) {v : n → ℝ}
    (hv : ∀ i : n, (∑ j ∈ Finset.univ.erase i, ‖A i j‖) / ‖A i i‖ ≤ v i) :
    sassenfeldIndex A A.diagPart ≤ ‖v‖ := by
  refine sassenfeldIndex_le_of_comparisonMatrix_mulVec_ge A ((isHMatrix_diagPart_iff A).mpr hd)
    fun i ↦ ?_
  rw [entrywiseAbs_sub_diagPart_mulVec_one, comparisonMatrix_diagPart_mulVec_apply, mul_comm]
  exact (div_le_iff₀ (norm_pos_iff.mpr (hd i))).mp (hv i)

/-- Exact formula for the Jacobi Sassenfeld vector:
`s(A, diag(A))_i = (∑_{j ≠ i} ‖A i j‖) / ‖A i i‖`. -/
theorem sassenfeldVec_diagPart_apply {A : Matrix n n K} (hd : ∀ i : n, A i i ≠ 0) (i : n) :
    sassenfeldVec A A.diagPart i = (∑ j ∈ Finset.univ.erase i, ‖A i j‖) / ‖A i i‖ := by
  have hP : A.diagPart.IsHMatrix := (isHMatrix_diagPart_iff A).mpr hd
  have hrow := congrFun (comparisonMatrix_mulVec_sassenfeldVec A hP) i
  rw [comparisonMatrix_diagPart_mulVec_apply, entrywiseAbs_sub_diagPart_mulVec_one,
    mul_comm] at hrow
  exact eq_div_of_mul_eq (norm_ne_zero_iff.mpr (hd i)) hrow

end JacobiPreconditioner

section GaussSeidelPreconditioner

/-- The Gauss–Seidel preconditioner `P = D - L = diag(A) + tril(A)` of a square matrix `A`. -/
def gaussSeidelPrecond {n K : Type*} [LinearOrder n] [Ring K] (A : Matrix n n K) :
    Matrix n n K :=
  A.diagPart - A.strictLowerNegPart

/-- Definitional formula for `gaussSeidelPrecond`. -/
theorem gaussSeidelPrecond_def {n K : Type*} [LinearOrder n] [Ring K] (A : Matrix n n K) :
    gaussSeidelPrecond A = A.diagPart - A.strictLowerNegPart := by rfl

/-- Entrywise formula for `gaussSeidelPrecond`. -/
@[simp]
theorem gaussSeidelPrecond_apply {n K : Type*} [LinearOrder n] [Ring K] (A : Matrix n n K)
    (i j : n) :
    gaussSeidelPrecond A i j = if j ≤ i then A i j else 0 := by
  rw [gaussSeidelPrecond_def, Matrix.sub_apply]
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · simp [hlt.le, hlt.ne', hlt]
  · simp
  · simp [not_le_of_gt hgt, hgt.ne, not_lt_of_gt hgt]

/-- The Gauss–Seidel preconditioner `gaussSeidelPrecond A` is an H-matrix if and only if every
diagonal entry of `A` is nonzero. -/
theorem isHMatrix_gaussSeidelPrecond_iff {n K : Type*} [Fintype n] [LinearOrder n]
    [NormedField K] (A : Matrix n n K) :
    (gaussSeidelPrecond A).IsHMatrix ↔ ∀ i : n, A i i ≠ 0 := by
  refine ⟨fun hP i ↦ by simpa using hP.diag_ne_zero i, fun hd ↦ ?_⟩
  rw [Matrix.isHMatrix_iff_diag_ne_zero_and_perronRoot_jacobiIter_lt_one]
  refine ⟨fun i ↦ by simpa using hd i, ?_⟩
  let L : Matrix n n ℝ := (gaussSeidelPrecond A).jacobiIter.entrywiseAbs
  have htri : L.IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij
    dsimp only [L]
    rw [entrywiseAbs_jacobiIter_apply_ne (gaussSeidelPrecond A) hij.ne,
      gaussSeidelPrecond_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hij),
      norm_zero, zero_div]
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · rw [perronRoot_eq_zero_of_isEmpty]; exact zero_lt_one
  · rw [Matrix.perronRoot_of_isLowerTriangular (entrywiseAbs_isEntrywiseNonneg _) htri]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : n ↦ L i i) = 0 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · simp [L]
      · have _ : Nonempty n := hNonempty
        obtain ⟨i₀⟩ := hNonempty
        calc (0 : ℝ) = L i₀ i₀ := by simp [L]
          _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : n ↦ L i i) :=
              Finset.le_sup' (fun i : n ↦ L i i) (Finset.mem_univ i₀)
    rw [hsup]; exact zero_lt_one

private lemma entrywiseAbs_sub_gaussSeidelPrecond_mulVec_one {n K : Type*} [Fintype n]
    [LinearOrder n] [NormedField K] (A : Matrix n n K) (i : n) :
    ((A - gaussSeidelPrecond A).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) i =
      ∑ j ∈ Finset.univ.filter (i < ·), ‖A i j‖ := by
  simp only [mulVec, dotProduct, entrywiseAbs_apply, mul_one, Matrix.sub_apply,
    gaussSeidelPrecond_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hlt : i < j
  · simp [hlt, not_le_of_gt hlt]
  · simp [hlt, le_of_not_gt hlt]

private lemma comparisonMatrix_gaussSeidelPrecond_mulVec_apply {n K : Type*} [Fintype n]
    [LinearOrder n] [NormedField K] (A : Matrix n n K) (v : n → ℝ) (i : n) :
    ((gaussSeidelPrecond A).comparisonMatrix *ᵥ v) i =
      ‖A i i‖ * v i - ∑ j ∈ Finset.univ.filter (· < i), ‖A i j‖ * v j := by
  simp only [mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), comparisonMatrix_apply_self,
    gaussSeidelPrecond_apply, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), sub_eq_add_neg]
  congr 1
  rw [Finset.sum_filter, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl i)), zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  rw [comparisonMatrix_apply_ne (gaussSeidelPrecond A) hne.symm, gaussSeidelPrecond_apply]
  by_cases hlt : j < i
  · simp [hlt, hlt.le, neg_mul]
  · simp [hlt, show ¬ j ≤ i from fun hle ↦ hlt (lt_of_le_of_ne hle hne)]

/-- **Section 3 Example (Gauss–Seidel preconditioner)**: if `∀ i, A i i ≠ 0` and
`∑_{j > i} ‖A i j‖ ≤ ‖A i i‖ * v i - ∑_{j < i} ‖A i j‖ * v j` for all `i`, then
`μ(A, diag(A) + tril(A)) ≤ ‖v‖_∞`. -/
theorem sassenfeldIndex_gaussSeidelPrecond_le {n K : Type*} [Fintype n] [LinearOrder n]
    [NormedField K] {A : Matrix n n K} (hd : ∀ i : n, A i i ≠ 0) {v : n → ℝ}
    (hv : ∀ i : n,
      ∑ j ∈ Finset.univ.filter (i < ·), ‖A i j‖ ≤
        ‖A i i‖ * v i - ∑ j ∈ Finset.univ.filter (· < i), ‖A i j‖ * v j) :
    sassenfeldIndex A (gaussSeidelPrecond A) ≤ ‖v‖ := by
  refine sassenfeldIndex_le_of_comparisonMatrix_mulVec_ge A
    ((isHMatrix_gaussSeidelPrecond_iff A).mpr hd) fun i ↦ ?_
  rw [entrywiseAbs_sub_gaussSeidelPrecond_mulVec_one,
    comparisonMatrix_gaussSeidelPrecond_mulVec_apply]
  exact hv i

/-- **Recursive formula `\eqref{eq:SF}` for the Gauss–Seidel Sassenfeld vector**:
`s_i = (∑_{j < i} ‖A i j‖ * s_j + ∑_{j > i} ‖A i j‖) / ‖A i i‖`. -/
theorem comparisonMatrix_mulVec_sassenfeldVec_gaussSeidel_apply {n K : Type*} [Fintype n]
    [LinearOrder n] [NormedField K] {A : Matrix n n K} (hd : ∀ i : n, A i i ≠ 0) (i : n) :
    sassenfeldVec A (gaussSeidelPrecond A) i =
      (∑ j ∈ Finset.univ.filter (· < i), ‖A i j‖ * sassenfeldVec A (gaussSeidelPrecond A) j +
        ∑ j ∈ Finset.univ.filter (i < ·), ‖A i j‖) / ‖A i i‖ := by
  have hP : (gaussSeidelPrecond A).IsHMatrix := (isHMatrix_gaussSeidelPrecond_iff A).mpr hd
  have hrow := congrFun (comparisonMatrix_mulVec_sassenfeldVec A hP) i
  rw [comparisonMatrix_gaussSeidelPrecond_mulVec_apply,
    entrywiseAbs_sub_gaussSeidelPrecond_mulVec_one] at hrow
  have hmul : sassenfeldVec A (gaussSeidelPrecond A) i * ‖A i i‖ =
      ∑ j ∈ Finset.univ.filter (· < i), ‖A i j‖ * sassenfeldVec A (gaussSeidelPrecond A) j +
        ∑ j ∈ Finset.univ.filter (i < ·), ‖A i j‖ := by
    linarith
  exact eq_div_of_mul_eq (norm_ne_zero_iff.mpr (hd i)) hmul

end GaussSeidelPreconditioner

section FDMTridiagonal

/-- Classical 1D finite-difference tridiagonal matrix `tridiag(-1, 2, -1)` of size `m × m`
(`\eqref{eq:FDM}`). -/
def fdmTridiagMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j : Fin m ↦
    if i = j then 2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1 else 0

/-- Definitional formula for `fdmTridiagMatrix`. -/
theorem fdmTridiagMatrix_def (m : ℕ) :
    fdmTridiagMatrix m = Matrix.of fun i j : Fin m ↦
      if i = j then 2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1 else 0 := by
  rfl

/-- Entrywise formula for `fdmTridiagMatrix`. -/
@[simp]
theorem fdmTridiagMatrix_apply (m : ℕ) (i j : Fin m) :
    fdmTridiagMatrix m i j =
      if i = j then 2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1 else 0 := by
  rfl

/-- The diagonal part of `fdmTridiagMatrix m` is `2 • 1`. -/
theorem diagPart_fdmTridiagMatrix (m : ℕ) :
    (fdmTridiagMatrix m).diagPart = (2 : ℝ) • 1 := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma sum_filter_lt_norm_fdmTridiagMatrix_mul (m : ℕ) (x : Fin m → ℝ) (i : Fin m) :
    ∑ j ∈ Finset.univ.filter (· < i), ‖fdmTridiagMatrix m i j‖ * x j =
      if h : 0 < (i : ℕ) then x ⟨(i : ℕ) - 1, by omega⟩ else 0 := by
  rw [Finset.sum_filter]
  by_cases h0 : 0 < (i : ℕ)
  · simp only [h0, ↓reduceDIte]
    let p : Fin m := ⟨(i : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single p]
    · have hpi : p < i := Fin.lt_def.mpr (by dsimp [p]; omega)
      have hne : i ≠ p := hpi.ne'
      have hadj : (p : ℕ) + 1 = (i : ℕ) := by dsimp [p]; omega
      simp only [hpi, ↓reduceIte, fdmTridiagMatrix_apply, hne, hadj, or_true, norm_neg,
        Real.norm_of_nonneg zero_le_one, one_mul]
      rfl
    · intro j _ hjp
      by_cases hji : j < i
      · have hne : i ≠ j := hji.ne'
        have hadj : ¬ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by
          have hj_ne : (j : ℕ) ≠ (i : ℕ) - 1 := fun h ↦ hjp (Fin.ext h)
          have hlt_nat : (j : ℕ) < (i : ℕ) := Fin.lt_def.mp hji
          omega
        simp [hji, hne, hadj]
      · simp [hji]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · simp only [h0, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hji : j < i
    · have hlt_nat : (j : ℕ) < (i : ℕ) := Fin.lt_def.mp hji
      omega
    · simp [hji]

private lemma sum_filter_gt_norm_fdmTridiagMatrix_mul (m : ℕ) (x : Fin m → ℝ) (i : Fin m) :
    ∑ j ∈ Finset.univ.filter (i < ·), ‖fdmTridiagMatrix m i j‖ * x j =
      if h : (i : ℕ) + 1 < m then x ⟨(i : ℕ) + 1, h⟩ else 0 := by
  rw [Finset.sum_filter]
  by_cases hm : (i : ℕ) + 1 < m
  · simp only [hm, ↓reduceDIte]
    let q : Fin m := ⟨(i : ℕ) + 1, hm⟩
    rw [Finset.sum_eq_single q]
    · have hiq : i < q := Fin.lt_def.mpr (by dsimp [q]; omega)
      have hne : i ≠ q := hiq.ne
      have hadj : (i : ℕ) + 1 = (q : ℕ) := by dsimp [q]
      simp only [hiq, ↓reduceIte, fdmTridiagMatrix_apply, hne, hadj, true_or, norm_neg,
        Real.norm_of_nonneg zero_le_one, one_mul]
    · intro j _ hjq
      by_cases hij : i < j
      · have hne : i ≠ j := hij.ne
        have hadj : ¬ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by
          have hj_ne : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hjq (Fin.ext h)
          have hlt_nat : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hij
          omega
        simp [hij, hne, hadj]
      · simp [hij]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  · simp only [hm, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i < j
    · have hlt_nat : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hij
      have hj_lt : (j : ℕ) < m := j.2
      omega
    · simp [hij]

private lemma sum_erase_norm_fdmTridiagMatrix_mul (m : ℕ) (x : Fin m → ℝ) (i : Fin m) :
    ∑ j ∈ Finset.univ.erase i, ‖fdmTridiagMatrix m i j‖ * x j =
      (if h : 0 < (i : ℕ) then x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h : (i : ℕ) + 1 < m then x ⟨(i : ℕ) + 1, h⟩ else 0) := by
  rw [← sum_filter_lt_norm_fdmTridiagMatrix_mul, ← sum_filter_gt_norm_fdmTridiagMatrix_mul,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [lt_irrefl, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hlt | hgt
  · simp [hlt, not_lt_of_gt hlt]
  · simp [hgt, not_lt_of_gt hgt]

/-- The 1D finite-difference tridiagonal matrix `fdmTridiagMatrix m` is an H-matrix for every
dimension `m : ℕ` (witnessed by the positive discrete parabolic profile
`u_i = (i + 1)(m - i)`). -/
theorem fdmTridiagMatrix_isHMatrix (m : ℕ) : (fdmTridiagMatrix m).IsHMatrix := by
  rw [Matrix.isHMatrix_iff_exists_pos_generalizedRowDiagDom]
  let u : Fin m → ℝ := fun i ↦ (((i : ℕ) + 1 : ℕ) : ℝ) * ((m - (i : ℕ) : ℕ) : ℝ)
  refine ⟨u, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi1 : (0 : ℝ) < ((i : ℕ) + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hi2 : (0 : ℝ) < (m - (i : ℕ) : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.2)
    exact mul_pos hi1 hi2
  · rw [sum_erase_norm_fdmTridiagMatrix_mul]
    have hdiag : ‖fdmTridiagMatrix m i i‖ = 2 := by simp
    rw [hdiag]
    have h0 : (if h : 0 < (i : ℕ) then u ⟨(i : ℕ) - 1, by omega⟩ else 0) =
        (((i : ℕ) : ℝ) * ((m - (i : ℕ) + 1 : ℕ) : ℝ)) := by
      by_cases h : 0 < (i : ℕ)
      · simp only [h, ↓reduceDIte, u]
        have h1 : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
        have h2 : m - ((i : ℕ) - 1) = m - (i : ℕ) + 1 := by omega
        rw [h1, h2]
      · simp only [h, ↓reduceDIte]
        have hi0 : (i : ℕ) = 0 := by omega
        simp [hi0]
    have h1 : (if h : (i : ℕ) + 1 < m then u ⟨(i : ℕ) + 1, h⟩ else 0) =
        (((i : ℕ) + 2 : ℕ) : ℝ) * ((m - ((i : ℕ) + 1) : ℕ) : ℝ) := by
      by_cases h : (i : ℕ) + 1 < m
      · simp only [h, ↓reduceDIte, u]
      · simp only [h, ↓reduceDIte]
        have hm0 : m - ((i : ℕ) + 1) = 0 := by omega
        simp [hm0]
    rw [h0, h1]
    have hnat :
        (i : ℕ) * (m - (i : ℕ) + 1) + ((i : ℕ) + 2) * (m - ((i : ℕ) + 1)) + 2 =
          2 * (((i : ℕ) + 1) * (m - (i : ℕ))) := by
      have hi_lt : (i : ℕ) < m := i.2
      zify [hi_lt.le, show (i : ℕ) + 1 ≤ m by omega]
      ring
    have hreal :
        (((i : ℕ) : ℝ) * ((m - (i : ℕ) + 1 : ℕ) : ℝ)) +
          (((i : ℕ) + 2 : ℕ) : ℝ) * ((m - ((i : ℕ) + 1) : ℕ) : ℝ) + 2 =
          2 * u i := by
      dsimp only [u]
      exact_mod_cast hnat
    linarith

/-- **Section 3 Example (Jacobi Sassenfeld index for `\eqref{eq:FDM}`)**: for `m ≥ 3`,
`μ(fdmTridiagMatrix m, (fdmTridiagMatrix m).diagPart) = 1`. -/
theorem sassenfeldIndex_fdmTridiagMatrix_jacobi {m : ℕ} (hm : 3 ≤ m) :
    sassenfeldIndex (fdmTridiagMatrix m) (fdmTridiagMatrix m).diagPart = 1 := by
  have hd : ∀ i : Fin m, fdmTridiagMatrix m i i ≠ 0 := fun i ↦ by simp
  have hP : (fdmTridiagMatrix m).diagPart.IsHMatrix := (isHMatrix_diagPart_iff _).mpr hd
  have hcomp : ∀ i : Fin m,
      sassenfeldVec (fdmTridiagMatrix m) (fdmTridiagMatrix m).diagPart i =
        ((if 0 < (i : ℕ) then (1 : ℝ) else 0) + (if (i : ℕ) + 1 < m then 1 else 0)) / 2 := by
    intro i
    rw [sassenfeldVec_diagPart_apply hd i]
    have hsum : ∑ j ∈ Finset.univ.erase i, ‖fdmTridiagMatrix m i j‖ =
        (if 0 < (i : ℕ) then (1 : ℝ) else 0) + (if (i : ℕ) + 1 < m then 1 else 0) := by
      simpa using sum_erase_norm_fdmTridiagMatrix_mul m (fun _ ↦ (1 : ℝ)) i
    have hdiag : ‖fdmTridiagMatrix m i i‖ = 2 := by simp
    rw [hsum, hdiag]
  refine le_antisymm ?_ ?_
  · rw [sassenfeldIndex_le_iff _ hP zero_le_one]
    intro i
    rw [hcomp i]
    split_ifs <;> norm_num
  · let i₁ : Fin m := ⟨1, by omega⟩
    have hval : sassenfeldVec (fdmTridiagMatrix m) (fdmTridiagMatrix m).diagPart i₁ = 1 := by
      rw [hcomp i₁]
      have h0 : 0 < (i₁ : ℕ) := by dsimp [i₁]; omega
      have h1 : (i₁ : ℕ) + 1 < m := by dsimp [i₁]; omega
      simp [h0, h1]
    exact hval ▸ sassenfeldVec_apply_le_sassenfeldIndex _ _ i₁

/-- **Exact Gauss–Seidel Sassenfeld vector for `\eqref{eq:FDM}`**:
`s_i = 1 - 2^{-(i + 1)}` for `i + 1 < m` and `s_{m - 1} = (1 - 2^{-(m - 1)}) / 2`. -/
theorem sassenfeldVec_fdmTridiagMatrix_gaussSeidel_apply {m : ℕ} (i : Fin m) :
    sassenfeldVec (fdmTridiagMatrix m) (gaussSeidelPrecond (fdmTridiagMatrix m)) i =
      if (i : ℕ) + 1 < m then 1 - (2 : ℝ) ^ (-((i : ℕ) + 1 : ℤ))
      else (1 - (2 : ℝ) ^ (-(m - 1 : ℤ))) / 2 := by
  have hd : ∀ j : Fin m, fdmTridiagMatrix m j j ≠ 0 := fun j ↦ by simp
  have hrec : ∀ j : Fin m,
      sassenfeldVec (fdmTridiagMatrix m) (gaussSeidelPrecond (fdmTridiagMatrix m)) j =
        ((if h : 0 < (j : ℕ) then
            sassenfeldVec (fdmTridiagMatrix m) (gaussSeidelPrecond (fdmTridiagMatrix m))
              ⟨(j : ℕ) - 1, by omega⟩
          else 0) + (if (j : ℕ) + 1 < m then (1 : ℝ) else 0)) / 2 := fun j ↦ by
    rw [comparisonMatrix_mulVec_sassenfeldVec_gaussSeidel_apply hd j,
      sum_filter_lt_norm_fdmTridiagMatrix_mul]
    have hgt : ∑ l ∈ Finset.univ.filter (j < ·), ‖fdmTridiagMatrix m j l‖ =
        if (j : ℕ) + 1 < m then (1 : ℝ) else 0 := by
      have h := sum_filter_gt_norm_fdmTridiagMatrix_mul m (fun _ ↦ (1 : ℝ)) j
      simp only [mul_one] at h
      rw [h]
      split_ifs <;> rfl
    have hdiag : ‖fdmTridiagMatrix m j j‖ = 2 := by simp
    rw [hgt, hdiag]
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
    rw [hrec ⟨0, hk⟩]
    simp only [Nat.not_lt_zero, ↓reduceDIte, zero_add]
    by_cases h1 : 0 + 1 < m
    · simp only [h1, ↓reduceIte]
      norm_num
    · simp only [h1, ↓reduceIte]
      have hm1 : (m : ℤ) - 1 = 0 := by omega
      simp [hm1]
  | succ k ih =>
    have hk_lt : k < m := by omega
    have hprev :
        sassenfeldVec (fdmTridiagMatrix m) (gaussSeidelPrecond (fdmTridiagMatrix m)) ⟨k, hk_lt⟩ =
          1 - (2 : ℝ) ^ (-((k : ℤ) + 1)) := by
      simpa [hk] using ih hk_lt
    rw [hrec ⟨k + 1, hk⟩]
    simp only [Nat.succ_pos, ↓reduceDIte]
    change (sassenfeldVec (fdmTridiagMatrix m) (gaussSeidelPrecond (fdmTridiagMatrix m))
      ⟨k, hk_lt⟩ + (if (k + 1) + 1 < m then (1 : ℝ) else 0)) / 2 = _
    rw [hprev]
    by_cases h2 : (k + 1) + 1 < m
    · simp only [h2, ↓reduceIte]
      have hz : (-((k + 1 : ℕ) + 1 : ℤ)) = -((k : ℤ) + 1) + (-1 : ℤ) := by push_cast; ring
      rw [hz, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
      ring
    · simp only [h2, ↓reduceIte]
      have heq : (-((k : ℤ) + 1)) = -((m : ℤ) - 1) := by omega
      rw [heq]
      ring

/-- **Section 3 Example (Gauss–Seidel Sassenfeld index for `\eqref{eq:FDM}`)**: for `m ≥ 1`,
`μ(fdmTridiagMatrix m, gaussSeidelPrecond (fdmTridiagMatrix m)) = 1 - 2^{1 - m}`. -/
theorem sassenfeldIndex_fdmTridiagMatrix_gaussSeidel {m : ℕ} (hm : 1 ≤ m) :
    sassenfeldIndex (fdmTridiagMatrix m) (gaussSeidelPrecond (fdmTridiagMatrix m)) =
      1 - (2 : ℝ) ^ (1 - (m : ℤ)) := by
  have hd : ∀ j : Fin m, fdmTridiagMatrix m j j ≠ 0 := fun j ↦ by simp
  have hP : (gaussSeidelPrecond (fdmTridiagMatrix m)).IsHMatrix :=
    (isHMatrix_gaussSeidelPrecond_iff _).mpr hd
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have h0 : sassenfeldIndex (fdmTridiagMatrix 1)
        (gaussSeidelPrecond (fdmTridiagMatrix 1)) ≤ 0 := by
      rw [sassenfeldIndex_le_iff _ hP le_rfl]
      intro i
      fin_cases i
      rw [sassenfeldVec_fdmTridiagMatrix_gaussSeidel_apply]
      simp
    have heq0 : sassenfeldIndex (fdmTridiagMatrix 1)
        (gaussSeidelPrecond (fdmTridiagMatrix 1)) = 0 :=
      le_antisymm h0 (sassenfeldIndex_nonneg _ _)
    rw [heq0]
    norm_num
  · have hpow_le : (2 : ℝ) ^ (1 - (m : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hrhs_nn : 0 ≤ 1 - (2 : ℝ) ^ (1 - (m : ℤ)) := sub_nonneg.mpr hpow_le
    refine le_antisymm ?_ ?_
    · rw [sassenfeldIndex_le_iff _ hP hrhs_nn]
      intro i
      rw [sassenfeldVec_fdmTridiagMatrix_gaussSeidel_apply]
      by_cases hi : (i : ℕ) + 1 < m
      · simp only [hi, ↓reduceIte]
        have hle : (2 : ℝ) ^ (1 - (m : ℤ)) ≤ (2 : ℝ) ^ (-((i : ℕ) + 1 : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith
      · simp only [hi, ↓reduceIte]
        have heq : (-(m - 1 : ℤ)) = 1 - (m : ℤ) := by omega
        rw [heq]
        linarith
    · let im2 : Fin m := ⟨m - 2, by omega⟩
      have hval :
          sassenfeldVec (fdmTridiagMatrix m) (gaussSeidelPrecond (fdmTridiagMatrix m)) im2 =
            1 - (2 : ℝ) ^ (1 - (m : ℤ)) := by
        rw [sassenfeldVec_fdmTridiagMatrix_gaussSeidel_apply]
        have hlt : (im2 : ℕ) + 1 < m := by dsimp [im2]; omega
        have heq : (-((im2 : ℕ) + 1 : ℤ)) = 1 - (m : ℤ) := by dsimp [im2]; omega
        simp only [hlt, ↓reduceIte, heq]
      exact hval ▸ sassenfeldVec_apply_le_sassenfeldIndex _ _ im2

/-- For every `m ≥ 1`, the Gauss–Seidel Sassenfeld index of `fdmTridiagMatrix m` is strictly less
than `1`. -/
theorem sassenfeldIndex_fdmTridiagMatrix_gaussSeidel_lt_one {m : ℕ} (hm : 1 ≤ m) :
    sassenfeldIndex (fdmTridiagMatrix m) (gaussSeidelPrecond (fdmTridiagMatrix m)) < 1 := by
  rw [sassenfeldIndex_fdmTridiagMatrix_gaussSeidel hm]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 - (m : ℤ)) := zpow_pos (by norm_num) _
  linarith

end FDMTridiagonal

section SplittingConvergenceExamples

/-- **Section 4.3 Example (Jacobi convergence for H-matrices)**: for any H-matrix `A`, right-hand
side `b`, and initial vector `x₀`, the Jacobi splitting iteration converges to `A⁻¹ *ᵥ b`. -/
theorem tendsto_iterate_splittingStep_jacobi_of_isHMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHMatrix) (b x₀ : n → ℂ) :
    Tendsto (fun k : ℕ ↦ (Matrix.splittingStep A.diagPart (A.diagPart - A) b)^[k] x₀)
      atTop (nhds (A⁻¹ *ᵥ b)) := by
  have hsplit : A.IsMatrixSplitting A.diagPart (A.diagPart - A) :=
    Matrix.isMatrixSplitting_jacobi hA.diag_ne_zero
  refine ((Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one hsplit
    hA.isUnit).mpr ?_) b x₀
  have hiter_eq : Matrix.splittingIterMatrix A.diagPart (A.diagPart - A) = A.jacobiIter := by
    rw [Matrix.splittingIterMatrix_def,
      Matrix.jacobiIter_eq_inv_jacobiDiag_mul_jacobiOffDiag hA.diag_ne_zero,
      Matrix.jacobiOffDiag_def, Matrix.jacobiDiag_def, Matrix.diagPart_def]
  rw [hiter_eq]
  have hreal_lt : (spectralRadius ℂ A.jacobiIter).toReal < (1 : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_one]
    exact (Matrix.toReal_spectralRadius_le_perronRoot_entrywiseAbs A.jacobiIter).trans_lt
      hA.perronRoot_entrywiseAbs_jacobiIter_lt_one
  have hne_top : spectralRadius ℂ A.jacobiIter ≠ ⊤ :=
    ((Matrix.spectralRadius_le_of_norm_le fun i j ↦
      le_of_eq (entrywiseAbs_apply A.jacobiIter i j).symm).trans_lt
      ENNReal.ofReal_lt_top).ne
  exact (ENNReal.toReal_lt_toReal hne_top ENNReal.one_ne_top).mp hreal_lt

/-- **Section 4.3 Example (diagonal scaling to Gauss–Seidel Sassenfeld index `< 1`)**: for any
H-matrix `A` over `[RCLike 𝕜]`, there exists a positive diagonal right scaling `D = diag(d)` such
that `μ(A D, gaussSeidelPrecond (A D)) < 1`. -/
theorem exists_pos_diagonal_sassenfeldIndex_gaussSeidel_lt_one {n 𝕜 : Type*} [Fintype n]
    [LinearOrder n] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHMatrix) :
    ∃ d : n → ℝ, (∀ i : n, 0 < d i) ∧
      sassenfeldIndex (A * diagonal fun i ↦ (d i : 𝕜))
        (gaussSeidelPrecond (A * diagonal fun i ↦ (d i : 𝕜))) < 1 := by
  obtain ⟨d, hd_pos, hB_sdd⟩ :=
    (Matrix.isHMatrix_iff_exists_pos_mul_diagonal_isStrictlyRowDiagDominant A).mp hA
  set B : Matrix n n 𝕜 := A * diagonal fun i ↦ (d i : 𝕜)
  have hdB : ∀ i : n, B i i ≠ 0 := hB_sdd.diag_ne_zero
  have hPB : (gaussSeidelPrecond B).IsHMatrix := (isHMatrix_gaussSeidelPrecond_iff B).mpr hdB
  have hs_lt : ∀ i : n, sassenfeldVec B (gaussSeidelPrecond B) i < 1 := fun i ↦
    @WellFounded.induction n (· < ·) (Finite.wellFounded_of_trans_of_irrefl (· < ·))
      (fun x ↦ sassenfeldVec B (gaussSeidelPrecond B) x < 1) i fun x ih ↦ by
        rw [comparisonMatrix_mulVec_sassenfeldVec_gaussSeidel_apply hdB x,
          div_lt_one (norm_pos_iff.mpr (hdB x))]
        have hlt_le :
            ∑ j ∈ Finset.univ.filter (· < x),
              ‖B x j‖ * sassenfeldVec B (gaussSeidelPrecond B) j ≤
            ∑ j ∈ Finset.univ.filter (· < x), ‖B x j‖ :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_of_le_one_right (norm_nonneg _) (ih j (Finset.mem_filter.mp hj).2).le
        have hsum_eq :
            ∑ j ∈ Finset.univ.filter (· < x), ‖B x j‖ +
              ∑ j ∈ Finset.univ.filter (x < ·), ‖B x j‖ =
            ∑ j ∈ Finset.univ.erase x, ‖B x j‖ := by
          rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
          simp only [lt_irrefl, ↓reduceIte, add_zero, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hlt | hgt
          · simp [hlt, not_lt_of_gt hlt]
          · simp [hgt, not_lt_of_gt hgt]
        have hsdd_x : ∑ j ∈ Finset.univ.erase x, ‖B x j‖ < ‖B x x‖ := by
          have hraw := isStrictlyRowDiagDominant_iff.mp hB_sdd x
          change (A * diagonal fun i ↦ (d i : 𝕜)).offDiagRowSum x < ‖B x x‖ at hraw
          rwa [offDiagRowSum_def] at hraw
        linarith
  refine ⟨d, hd_pos, ?_⟩
  rw [sassenfeldIndex_def]
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · rw [Subsingleton.elim (sassenfeldVec B (gaussSeidelPrecond B)) 0, norm_zero]
    exact zero_lt_one
  · rw [pi_norm_lt_iff zero_lt_one]
    intro i
    rw [Real.norm_of_nonneg (sassenfeldVec_nonneg B hPB i)]
    exact hs_lt i

/-- **Section 4.3 Example (Gauss–Seidel convergence for H-matrices)**: for any H-matrix `A`,
right-hand side `b`, and initial vector `x₀`, the forward Gauss–Seidel splitting iteration
converges to `A⁻¹ *ᵥ b`. -/
theorem tendsto_iterate_splittingStep_gaussSeidel_of_isHMatrix {n : Type*} [Fintype n]
    [LinearOrder n] {A : Matrix n n ℂ} (hA : A.IsHMatrix) (b x₀ : n → ℂ) :
    Tendsto
      (fun k : ℕ ↦ (Matrix.splittingStep (gaussSeidelPrecond A) A.strictUpperNegPart b)^[k] x₀)
      atTop (nhds (A⁻¹ *ᵥ b)) := by
  have hsplit : A.IsMatrixSplitting (gaussSeidelPrecond A) A.strictUpperNegPart := by
    rw [gaussSeidelPrecond_def]
    exact Matrix.isMatrixSplitting_gaussSeidel hA.diag_ne_zero
  refine ((Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one hsplit
    hA.isUnit).mpr ?_) b x₀
  obtain ⟨d, hd_pos, hmu_lt⟩ := exists_pos_diagonal_sassenfeldIndex_gaussSeidel_lt_one hA
  let D : Matrix n n ℂ := diagonal fun i ↦ (d i : ℂ)
  let Dinv : Matrix n n ℂ := diagonal fun i ↦ ((d i : ℂ))⁻¹
  have hd_ne : ∀ i : n, (d i : ℂ) ≠ 0 := fun i ↦ Complex.ofReal_ne_zero.mpr (hd_pos i).ne'
  have hDDinv : D * Dinv = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd_ne i)]
    · simp [hij]
  have hDinvD : Dinv * D = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hd_ne i)]
    · simp [hij]
  have hPB : (gaussSeidelPrecond (A * D)).IsHMatrix :=
    (isHMatrix_gaussSeidelPrecond_iff (A * D)).mpr (hA.mul_diagonal hd_ne).diag_ne_zero
  have hPA : (gaussSeidelPrecond A).IsHMatrix :=
    (isHMatrix_gaussSeidelPrecond_iff A).mpr hA.diag_ne_zero
  have hGS_B : gaussSeidelPrecond (A * D) = gaussSeidelPrecond A * D := by
    ext i j
    simp only [D, gaussSeidelPrecond_apply, Matrix.mul_diagonal]
    split_ifs <;> simp
  have hdetPA : IsUnit (gaussSeidelPrecond A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hPA.isUnit
  have hPB_inv : (gaussSeidelPrecond (A * D))⁻¹ = Dinv * (gaussSeidelPrecond A)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hGS_B, Matrix.mul_assoc, ← Matrix.mul_assoc D Dinv, hDDinv, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hdetPA]
  let TA : Matrix n n ℂ := Matrix.splittingIterMatrix (gaussSeidelPrecond A) A.strictUpperNegPart
  let TB : Matrix n n ℂ := 1 - (gaussSeidelPrecond (A * D))⁻¹ * (A * D)
  have hTA_eq : TA = 1 - (gaussSeidelPrecond A)⁻¹ * A := by
    have h1 := Matrix.one_sub_splittingIterMatrix hsplit
    change 1 - TA = (gaussSeidelPrecond A)⁻¹ * A at h1
    rw [← h1, sub_sub_cancel]
  have hTB_conj : TB = Dinv * TA * D := by
    dsimp only [TB]
    rw [hTA_eq, hPB_inv, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hDinvD]
    simp only [Matrix.mul_assoc]
  have hnorm_TB : ‖TB‖ < 1 :=
    (linfty_opNorm_one_sub_inv_mul_le (A * D) hPB).trans_lt hmu_lt
  have hchar : TA.charpoly = TB.charpoly := by
    have h1 : TA = (TA * D) * Dinv := by
      rw [Matrix.mul_assoc, hDDinv, Matrix.mul_one]
    rw [h1, Matrix.charpoly_mul_comm (TA * D) Dinv, ← Matrix.mul_assoc, ← hTB_conj]
  have hspec_eq : spectrum ℂ TA = spectrum ℂ TB := by
    ext μ
    rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly, hchar]
  have hrho_TB : spectralRadius ℂ TB < 1 := by
    refine (spectralRadius_le_nnNorm TB).trans_lt ?_
    exact_mod_cast hnorm_TB
  rw [spectralRadius_eq_of_unital] at hrho_TB ⊢
  rw [hspec_eq]
  exact hrho_TB

end SplittingConvergenceExamples

end Papers.arxiv_2201_05628
