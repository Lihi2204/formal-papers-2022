module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mach, Lothar Reichel, and Marc Van
   Barel, "Adaptive cross approximation for Tikhonov regularization in general form",
   arXiv:2204.05740 (v1), https://arxiv.org/abs/2204.05740 (2022-04-12). Original paper copyright
   (c) 2022 Thomas Mach, Lothar Reichel, and Marc Van Barel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import Mathlib.Algebra.Order.Star.Real

/-!
# Adaptive Cross Approximation and Skeleton Decomposition

Formalization of the exact cross (skeleton) decomposition and iterative rank-one adaptive cross
approximation (ACA) over `ℝ` for rectangular matrices `A : Matrix m n ℝ` (generalizing the square
case in Thomas Mach, Lothar Reichel, and Marc Van Barel, *Adaptive cross approximation for
Tikhonov regularization in general form*, `arXiv:2204.05740v1`).

## Main declarations

- **Cross / skeleton approximation with nonsingular core**:
  `Papers.arxiv_2204_05740.crossApprox`,
  `Papers.arxiv_2204_05740.crossApprox_eq_pinvCurApprox_of_isUnit`,
  `Papers.arxiv_2204_05740.submatrix_row_crossApprox`,
  `Papers.arxiv_2204_05740.submatrix_col_crossApprox`,
  `Papers.arxiv_2204_05740.crossApprox_apply_row`,
  `Papers.arxiv_2204_05740.crossApprox_apply_col`,
  `Papers.arxiv_2204_05740.rank_crossApprox_le`,
  `Papers.arxiv_2204_05740.rank_crossApprox_eq_of_isUnit`,
  `Papers.arxiv_2204_05740.crossApprox_eq_self_of_rank_le`,
  `Papers.arxiv_2204_05740.crossApprox_eq_self_of_rank_eq`,
  `Papers.arxiv_2204_05740.isSymm_crossApprox_self`.
- **Greedy maximum-magnitude pivot selection**:
  `Papers.arxiv_2204_05740.IsMaxAbsPivot`,
  `Papers.arxiv_2204_05740.exists_isMaxAbsPivot`,
  `Papers.arxiv_2204_05740.ne_zero_of_isMaxAbsPivot`.
- **Iterative rank-one ACA recurrence, remainders, and factor matrices**:
  `Papers.arxiv_2204_05740.acaStep`, `Papers.arxiv_2204_05740.acaRowVec`,
  `Papers.arxiv_2204_05740.acaPivotVal`, `Papers.arxiv_2204_05740.acaColVec`,
  `Papers.arxiv_2204_05740.acaApprox`, `Papers.arxiv_2204_05740.acaRem`,
  `Papers.arxiv_2204_05740.acaColMatrix`, `Papers.arxiv_2204_05740.acaRowMatrix`,
  `Papers.arxiv_2204_05740.acaRowVec_eq`, `Papers.arxiv_2204_05740.acaColVec_eq`,
  `Papers.arxiv_2204_05740.acaRowVec_eq_acaRem`,
  `Papers.arxiv_2204_05740.acaPivotVal_eq_acaRem`,
  `Papers.arxiv_2204_05740.acaColVec_eq_inv_mul_acaRem`,
  `Papers.arxiv_2204_05740.acaRem_succ`, `Papers.arxiv_2204_05740.acaRem_succ_apply`,
  `Papers.arxiv_2204_05740.acaRem_succ_on_sampleSet`,
  `Papers.arxiv_2204_05740.acaApprox_eq_colMatrix_mul_rowMatrix_transpose`,
  `Papers.arxiv_2204_05740.rank_acaApprox_le`.
- **Pivot annihilation, LDU core determinant, and exact bridge to
  `Papers.arxiv_2204_05740.crossApprox`**:
  `Papers.arxiv_2204_05740.acaRem_pivot_row_eq_zero`,
  `Papers.arxiv_2204_05740.acaRem_pivot_col_eq_zero`,
  `Papers.arxiv_2204_05740.det_submatrix_eq_prod_acaPivotVal`,
  `Papers.arxiv_2204_05740.isUnit_submatrix_of_acaPivotVal_ne_zero`,
  `Papers.arxiv_2204_05740.acaApprox_eq_crossApprox`,
  `Papers.arxiv_2204_05740.rank_acaApprox_eq_of_acaPivotVal_ne_zero`,
  `Papers.arxiv_2204_05740.acaApprox_eq_self_of_rank_le`,
  `Papers.arxiv_2204_05740.acaApprox_eq_self_of_rank_eq`,
  `Papers.arxiv_2204_05740.acaRem_eq_zero_of_rank_le`,
  `Papers.arxiv_2204_05740.acaRem_eq_zero_of_rank_eq`.

## Source correspondence

- `paper15.tex`, Section 2 (lines 289–380) and Section 3.1
  (`\eqref{Mk}`, lines 388–396):
  - Skeleton / cross decomposition (`lines 301–318`):
    `Papers.arxiv_2204_05740.crossApprox`, `Papers.arxiv_2204_05740.crossApprox_def`,
    `Papers.arxiv_2204_05740.crossApprox_zero`,
    `Papers.arxiv_2204_05740.crossApprox_eq_pinvCurApprox_of_isUnit`,
    `Papers.arxiv_2204_05740.submatrix_row_crossApprox`,
    `Papers.arxiv_2204_05740.submatrix_col_crossApprox`,
    `Papers.arxiv_2204_05740.crossApprox_apply_row`,
    `Papers.arxiv_2204_05740.crossApprox_apply_col`,
    `Papers.arxiv_2204_05740.rank_crossApprox_le`,
    `Papers.arxiv_2204_05740.rank_crossApprox_eq_of_isUnit`,
    `Papers.arxiv_2204_05740.crossApprox_eq_self_of_rank_le`,
    `Papers.arxiv_2204_05740.crossApprox_eq_self_of_rank_eq`,
    `Papers.arxiv_2204_05740.isSymm_crossApprox_self`.
  - Greedy pivot selection (`lines 330–332`): `Papers.arxiv_2204_05740.IsMaxAbsPivot`,
    `Papers.arxiv_2204_05740.isMaxAbsPivot_def`,
    `Papers.arxiv_2204_05740.isMaxAbsPivot_iff`,
    `Papers.arxiv_2204_05740.exists_isMaxAbsPivot`,
    `Papers.arxiv_2204_05740.ne_zero_of_isMaxAbsPivot`.
  - Iterative rank-one ACA recurrence and remainders (`lines 324–367`, `\eqref{set_pi}`,
    `\eqref{Rk}`): `Papers.arxiv_2204_05740.acaStep`, `Papers.arxiv_2204_05740.acaRowVec`,
    `Papers.arxiv_2204_05740.acaPivotVal`, `Papers.arxiv_2204_05740.acaColVec`,
    `Papers.arxiv_2204_05740.acaRowVec_def`, `Papers.arxiv_2204_05740.acaColVec_def`,
    `Papers.arxiv_2204_05740.acaRowVec_eq`, `Papers.arxiv_2204_05740.acaColVec_eq`,
    `Papers.arxiv_2204_05740.acaApprox`, `Papers.arxiv_2204_05740.acaApprox_def`,
    `Papers.arxiv_2204_05740.acaApprox_zero`, `Papers.arxiv_2204_05740.acaApprox_succ`,
    `Papers.arxiv_2204_05740.acaRem`, `Papers.arxiv_2204_05740.acaRem_def`,
    `Papers.arxiv_2204_05740.acaRem_zero`, `Papers.arxiv_2204_05740.acaRowVec_eq_acaRem`,
    `Papers.arxiv_2204_05740.acaPivotVal_eq_acaRem`,
    `Papers.arxiv_2204_05740.acaColVec_eq_inv_mul_acaRem`,
    `Papers.arxiv_2204_05740.acaRem_succ`, `Papers.arxiv_2204_05740.acaRem_succ_apply`,
    `Papers.arxiv_2204_05740.acaRem_succ_on_sampleSet`,
    `Papers.arxiv_2204_05740.acaRem_pivot_row_eq_zero`,
    `Papers.arxiv_2204_05740.acaRem_pivot_col_eq_zero`,
    `Papers.arxiv_2204_05740.det_submatrix_eq_prod_acaPivotVal`,
    `Papers.arxiv_2204_05740.isUnit_submatrix_of_acaPivotVal_ne_zero`,
    `Papers.arxiv_2204_05740.acaApprox_eq_crossApprox`,
    `Papers.arxiv_2204_05740.rank_acaApprox_eq_of_acaPivotVal_ne_zero`,
    `Papers.arxiv_2204_05740.acaApprox_eq_self_of_rank_le`,
    `Papers.arxiv_2204_05740.acaApprox_eq_self_of_rank_eq`,
    `Papers.arxiv_2204_05740.acaRem_eq_zero_of_rank_le`,
    `Papers.arxiv_2204_05740.acaRem_eq_zero_of_rank_eq`.
  - Factor matrix representation (`\eqref{Mk}`, lines 389–396):
    `Papers.arxiv_2204_05740.acaColMatrix`, `Papers.arxiv_2204_05740.acaColMatrix_def`,
    `Papers.arxiv_2204_05740.acaColMatrix_apply`, `Papers.arxiv_2204_05740.acaRowMatrix`,
    `Papers.arxiv_2204_05740.acaRowMatrix_def`, `Papers.arxiv_2204_05740.acaRowMatrix_apply`,
    `Papers.arxiv_2204_05740.acaApprox_eq_colMatrix_mul_rowMatrix_transpose`,
    `Papers.arxiv_2204_05740.rank_acaApprox_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05740

open Matrix

/-! ### 1. Exact cross / skeleton approximation with nonsingular core -/

section CrossApprox

private lemma mul_submatrix_id {R l m n q : Type*} [Semiring R] [Fintype m]
    (L : Matrix l m R) (R₀ : Matrix m n R) (J : q → n) :
    (L * R₀).submatrix id J = L * R₀.submatrix id J := by
  ext i j
  simp [Matrix.mul_apply]

private lemma submatrix_id_mul {R l m n p : Type*} [Semiring R] [Fintype m]
    (L : Matrix l m R) (R₀ : Matrix m n R) (I : p → l) :
    (L * R₀).submatrix I id = L.submatrix I id * R₀ := by
  ext i j
  simp [Matrix.mul_apply]

/-- The **cross (skeleton) approximation** `A(:, ci) * A(ri, ci)⁻¹ * A(ri, :)` of a rectangular
real matrix `A : Matrix m n ℝ` from `k` row indices `ri : Fin k → m` and `k` column indices
`ci : Fin k → n`. -/
noncomputable def crossApprox {m n : Type*} {k : ℕ} (A : Matrix m n ℝ)
    (ri : Fin k → m) (ci : Fin k → n) : Matrix m n ℝ :=
  A.submatrix id ci * (A.submatrix ri ci)⁻¹ * A.submatrix ri id

/-- Definitional expansion of `crossApprox`. -/
theorem crossApprox_def {m n : Type*} {k : ℕ} (A : Matrix m n ℝ)
    (ri : Fin k → m) (ci : Fin k → n) :
    crossApprox A ri ci = A.submatrix id ci * (A.submatrix ri ci)⁻¹ * A.submatrix ri id := by
  rfl

/-- The cross approximation of the zero matrix is zero. -/
@[simp, grind =] theorem crossApprox_zero {m n : Type*} {k : ℕ}
    (ri : Fin k → m) (ci : Fin k → n) :
    crossApprox (0 : Matrix m n ℝ) ri ci = 0 := by
  simp [crossApprox_def]

/-- When the core submatrix `A.submatrix ri ci` is invertible (`IsUnit`), `crossApprox`
agrees with `Matrix.pinvCurApprox`. -/
theorem crossApprox_eq_pinvCurApprox_of_isUnit {m n : Type*} {k : ℕ} (A : Matrix m n ℝ)
    (ri : Fin k → m) (ci : Fin k → n) (hcore : IsUnit (A.submatrix ri ci)) :
    crossApprox A ri ci = A.pinvCurApprox ri ci := by
  rw [crossApprox_def, pinvCurApprox_def, IsUnit.pinv_eq_inv hcore]

/-- **Row interpolation**: when `A.submatrix ri ci` is invertible, `crossApprox A ri ci` agrees
with `A` on the selected rows `ri`. -/
theorem submatrix_row_crossApprox {m n : Type*} {k : ℕ} (A : Matrix m n ℝ)
    (ri : Fin k → m) (ci : Fin k → n) (hcore : IsUnit (A.submatrix ri ci)) :
    (crossApprox A ri ci).submatrix ri id = A.submatrix ri id := by
  have hdet : IsUnit (A.submatrix ri ci).det := (isUnit_iff_isUnit_det _).mp hcore
  rw [crossApprox_def, submatrix_id_mul, submatrix_id_mul]
  have hsub : (A.submatrix id ci).submatrix ri id = A.submatrix ri ci := rfl
  rw [hsub, mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- **Column interpolation**: when `A.submatrix ri ci` is invertible, `crossApprox A ri ci` agrees
with `A` on the selected columns `ci`. -/
theorem submatrix_col_crossApprox {m n : Type*} {k : ℕ} (A : Matrix m n ℝ)
    (ri : Fin k → m) (ci : Fin k → n) (hcore : IsUnit (A.submatrix ri ci)) :
    (crossApprox A ri ci).submatrix id ci = A.submatrix id ci := by
  have hdet : IsUnit (A.submatrix ri ci).det := (isUnit_iff_isUnit_det _).mp hcore
  rw [crossApprox_def, Matrix.mul_assoc, mul_submatrix_id, mul_submatrix_id]
  have hsub : (A.submatrix ri id).submatrix id ci = A.submatrix ri ci := rfl
  rw [hsub, nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Entrywise row interpolation: `(crossApprox A ri ci) (ri s) j = A (ri s) j` whenever
`A.submatrix ri ci` is invertible. -/
theorem crossApprox_apply_row {m n : Type*} {k : ℕ} (A : Matrix m n ℝ)
    (ri : Fin k → m) (ci : Fin k → n) (hcore : IsUnit (A.submatrix ri ci))
    (s : Fin k) (j : n) :
    crossApprox A ri ci (ri s) j = A (ri s) j := by
  have h := congrArg (fun M : Matrix (Fin k) n ℝ ↦ M s j)
    (submatrix_row_crossApprox A ri ci hcore)
  simpa using h

/-- Entrywise column interpolation: `(crossApprox A ri ci) i (ci s) = A i (ci s)` whenever
`A.submatrix ri ci` is invertible. -/
theorem crossApprox_apply_col {m n : Type*} {k : ℕ} (A : Matrix m n ℝ)
    (ri : Fin k → m) (ci : Fin k → n) (hcore : IsUnit (A.submatrix ri ci))
    (i : m) (s : Fin k) :
    crossApprox A ri ci i (ci s) = A i (ci s) := by
  have h := congrArg (fun M : Matrix m (Fin k) ℝ ↦ M i s)
    (submatrix_col_crossApprox A ri ci hcore)
  simpa using h

/-- The rank of a `k`-cross approximation `crossApprox A ri ci` is at most `k`. -/
theorem rank_crossApprox_le {m n : Type*} [Fintype n] {k : ℕ} (A : Matrix m n ℝ)
    (ri : Fin k → m) (ci : Fin k → n) :
    (crossApprox A ri ci).rank ≤ k := by
  rw [crossApprox_def]
  exact (rank_mul_le_left _ _).trans
    ((A.submatrix id ci * (A.submatrix ri ci)⁻¹).rank_le_card_width.trans_eq (Fintype.card_fin k))

/-- When the `k × k` core submatrix `A.submatrix ri ci` is invertible, `crossApprox A ri ci` has
exact rank `k`. -/
theorem rank_crossApprox_eq_of_isUnit {m n : Type*} [Fintype n] {k : ℕ} (A : Matrix m n ℝ)
    (ri : Fin k → m) (ci : Fin k → n) (hcore : IsUnit (A.submatrix ri ci)) :
    (crossApprox A ri ci).rank = k := by
  refine le_antisymm (rank_crossApprox_le A ri ci) ?_
  have hsub : (crossApprox A ri ci).submatrix ri ci = A.submatrix ri ci := by
    ext s t
    exact crossApprox_apply_row A ri ci hcore s (ci t)
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = (A.submatrix ri ci).rank := (rank_of_isUnit _ hcore).symm
    _ = ((crossApprox A ri ci).submatrix ri ci).rank := congrArg Matrix.rank hsub.symm
    _ ≤ (crossApprox A ri ci).rank := rank_submatrix_le _ ri ci

/-- **Exact skeleton recovery**: if `A.submatrix ri ci` is invertible and `A.rank ≤ k`, then
`crossApprox A ri ci = A`. -/
theorem crossApprox_eq_self_of_rank_le {m n : Type*} [Fintype n] {k : ℕ} (A : Matrix m n ℝ)
    (ri : Fin k → m) (ci : Fin k → n) (hcore : IsUnit (A.submatrix ri ci))
    (hrank : A.rank ≤ k) :
    crossApprox A ri ci = A := by
  have hsub_le : (A.submatrix ri ci).rank ≤ A.rank := rank_submatrix_le A ri ci
  have hsub_eq_k : (A.submatrix ri ci).rank = k :=
    (rank_of_isUnit _ hcore).trans (Fintype.card_fin k)
  have hrank_eq : (A.submatrix ri ci).rank = A.rank :=
    le_antisymm hsub_le (hrank.trans_eq hsub_eq_k.symm)
  rw [crossApprox_eq_pinvCurApprox_of_isUnit A ri ci hcore]
  exact pinvCurApprox_eq_self_of_rank_eq A ri ci hrank_eq

/-- **Exact skeleton recovery at rank `k`**: if `A.submatrix ri ci` is invertible and
`A.rank = k`, then `crossApprox A ri ci = A`. -/
theorem crossApprox_eq_self_of_rank_eq {m n : Type*} [Fintype n] {k : ℕ} (A : Matrix m n ℝ)
    (ri : Fin k → m) (ci : Fin k → n) (hcore : IsUnit (A.submatrix ri ci))
    (hrank : A.rank = k) :
    crossApprox A ri ci = A :=
  crossApprox_eq_self_of_rank_le A ri ci hcore hrank.le

/-- **Symmetry preservation**: if `A : Matrix n n ℝ` is symmetric and `ri : Fin k → n`, then the
symmetric cross approximation `crossApprox A ri ri` is symmetric. -/
theorem isSymm_crossApprox_self {n : Type*} {k : ℕ} {A : Matrix n n ℝ} (hA : A.IsSymm)
    (ri : Fin k → n) :
    (crossApprox A ri ri).IsSymm := by
  rw [IsSymm, crossApprox_def, transpose_mul, transpose_mul, Matrix.mul_assoc,
    transpose_nonsing_inv]
  have h1 : (A.submatrix ri id)ᵀ = A.submatrix id ri := by
    ext i j
    simp [hA.apply (ri j) i]
  have h2 : (A.submatrix id ri)ᵀ = A.submatrix ri id := by
    ext i j
    simp [hA.apply j (ri i)]
  have h3 : (A.submatrix ri ri)ᵀ = A.submatrix ri ri := by
    ext i j
    simp [hA.apply (ri j) (ri i)]
  rw [h1, h2, h3]

end CrossApprox

/-! ### 2. Greedy maximum-magnitude pivot predicate -/

section MaxAbsPivot

/-- Predicate expressing that index `iStar : ι` achieves the maximum absolute value among the
entries of a real vector `v : ι → ℝ`. -/
def IsMaxAbsPivot {ι : Type*} (v : ι → ℝ) (iStar : ι) : Prop :=
  ∀ i : ι, |v i| ≤ |v iStar|

/-- Definitional expansion of `IsMaxAbsPivot`. -/
theorem isMaxAbsPivot_def {ι : Type*} (v : ι → ℝ) (iStar : ι) :
    IsMaxAbsPivot v iStar ↔ ∀ i : ι, |v i| ≤ |v iStar| := by
  rfl

/-- Characterization of `IsMaxAbsPivot v iStar` as `∀ i, |v i| ≤ |v iStar|`. -/
@[simp, grind =] theorem isMaxAbsPivot_iff {ι : Type*} {v : ι → ℝ} {iStar : ι} :
    IsMaxAbsPivot v iStar ↔ ∀ i : ι, |v i| ≤ |v iStar| := by
  rfl

/-- Every real-valued function on a nonempty finite index type admits an index achieving the
maximum magnitude. -/
theorem exists_isMaxAbsPivot {ι : Type*} [Finite ι] [Nonempty ι] (v : ι → ℝ) :
    ∃ iStar : ι, IsMaxAbsPivot v iStar := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨iStar, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|) Finset.univ_nonempty
  exact ⟨iStar, fun i ↦ hi i (Finset.mem_univ i)⟩

/-- If `jStar` maximizes the magnitude of a nonzero vector `v`, then `v jStar ≠ 0`. -/
theorem ne_zero_of_isMaxAbsPivot {ι : Type*} {v : ι → ℝ} {jStar : ι}
    (hmax : IsMaxAbsPivot v jStar) (hv : v ≠ 0) :
    v jStar ≠ 0 := by
  intro hzero
  apply hv
  ext i
  have hi : |v i| ≤ 0 := by simpa [hzero] using hmax i
  exact abs_nonpos_iff.mp hi

end MaxAbsPivot

/-! ### 3. Iterative rank-one adaptive cross approximation (ACA) recurrence -/

section ACA

/-- Combined step pair `(w_t^{(r)}, w_t^{(c)})` computed at step `t` of the 0-indexed ACA
recurrence on `A : Matrix m n ℝ` with pivot sequence `pivots : ℕ → m × n`. -/
noncomputable def acaStep {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) :
    ℕ → (n → ℝ) × (m → ℝ) :=
  WellFounded.fix Nat.lt_wfRel.wf fun t prev ↦
    let r : n → ℝ := fun j ↦
      A (pivots t).1 j -
        ∑ ℓ : Fin t, (prev ℓ ℓ.isLt).2 (pivots t).1 * (prev ℓ ℓ.isLt).1 j
    let c : m → ℝ := fun i ↦
      (r (pivots t).2)⁻¹ *
        (A i (pivots t).2 -
          ∑ ℓ : Fin t, (prev ℓ ℓ.isLt).2 i * (prev ℓ ℓ.isLt).1 (pivots t).2)
    (r, c)

/-- The `t`-th ACA row vector `w_t^{(r)} : n → ℝ` (0-indexed) generated by `A` and pivot
sequence `pivots : ℕ → m × n`. -/
noncomputable def acaRowVec {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (t : ℕ) :
    n → ℝ :=
  (acaStep A pivots t).1

/-- The `t`-th ACA pivot value `δ_t = (w_t^{(r)})_{j_t^*}` (0-indexed). -/
noncomputable def acaPivotVal {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (t : ℕ) :
    ℝ :=
  acaRowVec A pivots t (pivots t).2

/-- The `t`-th ACA column vector `w_t^{(c)} : m → ℝ` (0-indexed) generated by `A` and pivot
sequence `pivots : ℕ → m × n`. -/
noncomputable def acaColVec {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (t : ℕ) :
    m → ℝ :=
  (acaStep A pivots t).2

/-- Definitional expansion of `acaRowVec`. -/
theorem acaRowVec_def {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (t : ℕ) :
    acaRowVec A pivots t = (acaStep A pivots t).1 := by
  rfl

/-- Definitional expansion of `acaColVec`. -/
theorem acaColVec_def {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (t : ℕ) :
    acaColVec A pivots t = (acaStep A pivots t).2 := by
  rfl

/-- Definitional expansion of `acaPivotVal`. -/
theorem acaPivotVal_def {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (t : ℕ) :
    acaPivotVal A pivots t = acaRowVec A pivots t (pivots t).2 := by
  rfl

/-- Defining recurrence for the ACA row vector `acaRowVec` at step `t`. -/
theorem acaRowVec_eq {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (t : ℕ) (j : n) :
    acaRowVec A pivots t j =
      A (pivots t).1 j -
        ∑ ℓ : Fin t, acaColVec A pivots ℓ (pivots t).1 * acaRowVec A pivots ℓ j := by
  rw [acaRowVec, acaStep, WellFounded.fix_eq]
  rfl

/-- Defining recurrence for the ACA column vector `acaColVec` at step `t`. -/
theorem acaColVec_eq {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (t : ℕ) (i : m) :
    acaColVec A pivots t i =
      (acaPivotVal A pivots t)⁻¹ *
        (A i (pivots t).2 -
          ∑ ℓ : Fin t, acaColVec A pivots ℓ i * acaRowVec A pivots ℓ (pivots t).2) := by
  rw [acaColVec, acaStep, WellFounded.fix_eq]
  dsimp only
  rw [acaPivotVal_def, acaRowVec_eq]
  rfl

/-- The `k`-step ACA skeleton approximation
`M_k = ∑ ℓ < k, w_ℓ^{(c)} (w_ℓ^{(r)})^T` of `A : Matrix m n ℝ`. -/
noncomputable def acaApprox {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    Matrix m n ℝ :=
  ∑ ℓ : Fin k, vecMulVec (acaColVec A pivots ℓ) (acaRowVec A pivots ℓ)

/-- Definitional expansion of `acaApprox`. -/
theorem acaApprox_def {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    acaApprox A pivots k =
      ∑ ℓ : Fin k, vecMulVec (acaColVec A pivots ℓ) (acaRowVec A pivots ℓ) := by
  rfl

/-- Zero steps of ACA produce the zero matrix. -/
@[simp, grind =] theorem acaApprox_zero {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) :
    acaApprox A pivots 0 = 0 := by
  simp [acaApprox_def]

/-- Successor recurrence for `acaApprox`: adding the `k`-th rank-one skeleton. -/
theorem acaApprox_succ {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    acaApprox A pivots (k + 1) =
      acaApprox A pivots k + vecMulVec (acaColVec A pivots k) (acaRowVec A pivots k) := by
  rw [acaApprox_def, acaApprox_def, Fin.sum_univ_castSucc]
  rfl

/-- Entrywise expansion of `acaApprox`. -/
theorem acaApprox_apply {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ)
    (i : m) (j : n) :
    acaApprox A pivots k i j = ∑ ℓ : Fin k, acaColVec A pivots ℓ i * acaRowVec A pivots ℓ j := by
  rw [acaApprox_def, Matrix.sum_apply]
  simp [vecMulVec_apply]

/-- The `k`-step ACA remainder matrix `R_k = A - M_k`. -/
noncomputable def acaRem {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    Matrix m n ℝ :=
  A - acaApprox A pivots k

/-- Definitional expansion of `acaRem`. -/
theorem acaRem_def {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    acaRem A pivots k = A - acaApprox A pivots k := by
  rfl

/-- At step `0`, the ACA remainder equals the original matrix `A`. -/
@[simp, grind =] theorem acaRem_zero {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) :
    acaRem A pivots 0 = A := by
  simp [acaRem_def]

/-- Entrywise expansion of `acaRem`. -/
theorem acaRem_apply {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ)
    (i : m) (j : n) :
    acaRem A pivots k i j = A i j - acaApprox A pivots k i j := by
  rfl

/-- The `m × k` column-factor matrix `W_k^{(c)} = [w_0^{(c)}, …, w_{k-1}^{(c)}]`. -/
noncomputable def acaColMatrix {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    Matrix m (Fin k) ℝ :=
  Matrix.of fun (i : m) (ℓ : Fin k) ↦ acaColVec A pivots ℓ i

/-- Definitional expansion of `acaColMatrix`. -/
theorem acaColMatrix_def {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    acaColMatrix A pivots k = Matrix.of fun (i : m) (ℓ : Fin k) ↦ acaColVec A pivots ℓ i := by
  rfl

/-- Entrywise evaluation of `acaColMatrix`. -/
@[simp, grind =] theorem acaColMatrix_apply {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n)
    (k : ℕ) (i : m) (ℓ : Fin k) :
    acaColMatrix A pivots k i ℓ = acaColVec A pivots ℓ i := by
  rfl

/-- The `n × k` row-factor matrix `W_k^{(r)} = [w_0^{(r)}, …, w_{k-1}^{(r)}]`. -/
noncomputable def acaRowMatrix {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    Matrix n (Fin k) ℝ :=
  Matrix.of fun (j : n) (ℓ : Fin k) ↦ acaRowVec A pivots ℓ j

/-- Definitional expansion of `acaRowMatrix`. -/
theorem acaRowMatrix_def {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    acaRowMatrix A pivots k = Matrix.of fun (j : n) (ℓ : Fin k) ↦ acaRowVec A pivots ℓ j := by
  rfl

/-- Entrywise evaluation of `acaRowMatrix`. -/
@[simp, grind =] theorem acaRowMatrix_apply {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n)
    (k : ℕ) (j : n) (ℓ : Fin k) :
    acaRowMatrix A pivots k j ℓ = acaRowVec A pivots ℓ j := by
  rfl

/-- The `t`-th ACA row vector is the `(pivots t).1`-th row of the remainder `acaRem A pivots t`. -/
theorem acaRowVec_eq_acaRem {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n)
    (t : ℕ) (j : n) :
    acaRowVec A pivots t j = acaRem A pivots t (pivots t).1 j := by
  rw [acaRowVec_eq, acaRem_apply, acaApprox_apply]

/-- The `t`-th ACA pivot value equals the `(pivots t)` entry of the remainder `acaRem A pivots t`.
-/
theorem acaPivotVal_eq_acaRem {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (t : ℕ) :
    acaPivotVal A pivots t = acaRem A pivots t (pivots t).1 (pivots t).2 := by
  rw [acaPivotVal_def, acaRowVec_eq_acaRem]

/-- The `t`-th ACA column vector equals `(acaPivotVal A pivots t)⁻¹` times the `(pivots t).2`-th
column of the remainder `acaRem A pivots t`. -/
theorem acaColVec_eq_inv_mul_acaRem {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n)
    (t : ℕ) (i : m) :
    acaColVec A pivots t i = (acaPivotVal A pivots t)⁻¹ * acaRem A pivots t i (pivots t).2 := by
  rw [acaColVec_eq, acaRem_apply, acaApprox_apply]

/-- One-step remainder update `R_{k+1} = R_k - w_k^{(c)} (w_k^{(r)})^T`. -/
theorem acaRem_succ {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    acaRem A pivots (k + 1) =
      acaRem A pivots k - vecMulVec (acaColVec A pivots k) (acaRowVec A pivots k) := by
  rw [acaRem_def, acaApprox_succ, acaRem_def, sub_add_eq_sub_sub]

/-- Entrywise one-step remainder update
`(R_{k+1})_{i, j} = (R_k)_{i, j} - (w_k^{(c)})_i (w_k^{(r)})_j`. -/
theorem acaRem_succ_apply {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ)
    (i : m) (j : n) :
    acaRem A pivots (k + 1) i j =
      acaRem A pivots k i j - acaColVec A pivots k i * acaRowVec A pivots k j := by
  rw [acaRem_succ, Matrix.sub_apply, vecMulVec_apply]

/-- Entrywise one-step remainder update restricted to any finite sample set `S : Finset (m × n)`.
-/
theorem acaRem_succ_on_sampleSet {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ)
    (S : Finset (m × n)) :
    ∀ p ∈ S, acaRem A pivots (k + 1) p.1 p.2 =
      acaRem A pivots k p.1 p.2 - acaColVec A pivots k p.1 * acaRowVec A pivots k p.2 :=
  fun p _ ↦ acaRem_succ_apply A pivots k p.1 p.2

/-- Factor-matrix representation `M_k = W_k^{(c)} (W_k^{(r)})^T`. -/
theorem acaApprox_eq_colMatrix_mul_rowMatrix_transpose {m n : Type*} (A : Matrix m n ℝ)
    (pivots : ℕ → m × n) (k : ℕ) :
    acaApprox A pivots k = acaColMatrix A pivots k * (acaRowMatrix A pivots k)ᵀ := by
  ext i j
  simp [acaApprox_apply, Matrix.mul_apply]

/-- Every `k`-step ACA approximation has rank at most `k`. -/
theorem rank_acaApprox_le {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (pivots : ℕ → m × n)
    (k : ℕ) :
    (acaApprox A pivots k).rank ≤ k := by
  rw [acaApprox_eq_colMatrix_mul_rowMatrix_transpose]
  exact (rank_mul_le_left _ _).trans
    ((acaColMatrix A pivots k).rank_le_card_width.trans_eq (Fintype.card_fin k))

private lemma acaRem_pivot_annihilation {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) :
    ∀ k : ℕ, (∀ t < k, acaPivotVal A pivots t ≠ 0) →
      (∀ s < k, ∀ j : n, acaRem A pivots k (pivots s).1 j = 0) ∧
      (∀ s < k, ∀ i : m, acaRem A pivots k i (pivots s).2 = 0)
  | 0, _ => ⟨fun _ hs ↦ absurd hs (Nat.not_lt_zero _), fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
  | k + 1, hpiv => by
    have hk_piv : ∀ t < k, acaPivotVal A pivots t ≠ 0 :=
      fun t ht ↦ hpiv t (Nat.lt_succ_of_lt ht)
    obtain ⟨hrow_prev, hcol_prev⟩ := acaRem_pivot_annihilation A pivots k hk_piv
    have hpk : acaPivotVal A pivots k ≠ 0 := hpiv k (Nat.lt_succ_self k)
    refine ⟨fun s hs j ↦ ?_, fun s hs i ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs_lt | rfl
      · have hc : acaColVec A pivots k (pivots s).1 = 0 := by
          rw [acaColVec_eq_inv_mul_acaRem, hrow_prev s hs_lt (pivots k).2, mul_zero]
        rw [acaRem_succ_apply, hrow_prev s hs_lt j, hc, zero_mul, sub_zero]
      · have hc : acaColVec A pivots s (pivots s).1 = 1 := by
          rw [acaColVec_eq_inv_mul_acaRem, ← acaPivotVal_eq_acaRem, inv_mul_cancel₀ hpk]
        rw [acaRem_succ_apply, hc, one_mul, acaRowVec_eq_acaRem, sub_self]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs_lt | rfl
      · have hr : acaRowVec A pivots k (pivots s).2 = 0 := by
          rw [acaRowVec_eq_acaRem, hcol_prev s hs_lt (pivots k).1]
        rw [acaRem_succ_apply, hcol_prev s hs_lt i, hr, mul_zero, sub_zero]
      · rw [acaRem_succ_apply, acaColVec_eq_inv_mul_acaRem, acaRowVec_eq_acaRem,
          ← acaPivotVal_eq_acaRem, mul_right_comm, inv_mul_cancel₀ hpk, one_mul, sub_self]

/-- **Row annihilation**: if all first `k` ACA pivot values are nonzero, then the remainder
`acaRem A pivots k` vanishes identically on every selected pivot row `(pivots s).1` for `s < k`.
-/
theorem acaRem_pivot_row_eq_zero {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ)
    (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0) {s : ℕ} (hs : s < k) (j : n) :
    acaRem A pivots k (pivots s).1 j = 0 :=
  (acaRem_pivot_annihilation A pivots k hpiv).1 s hs j

/-- **Column annihilation**: if all first `k` ACA pivot values are nonzero, then the remainder
`acaRem A pivots k` vanishes identically on every selected pivot column `(pivots s).2` for `s < k`.
-/
theorem acaRem_pivot_col_eq_zero {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ)
    (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0) (i : m) {s : ℕ} (hs : s < k) :
    acaRem A pivots k i (pivots s).2 = 0 :=
  (acaRem_pivot_annihilation A pivots k hpiv).2 s hs i

private lemma acaColMatrix_submatrix_isLowerTriangular {m n : Type*} (A : Matrix m n ℝ)
    (pivots : ℕ → m × n) (k : ℕ) (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0) :
    ((acaColMatrix A pivots k).submatrix (fun s : Fin k ↦ (pivots s).1) id).IsLowerTriangular := by
  intro s ℓ hsl
  have hsl' : s.1 < ℓ.1 := OrderDual.toDual_lt_toDual.mp hsl
  have hℓ_piv : ∀ t < ℓ.1, acaPivotVal A pivots t ≠ 0 :=
    fun t ht ↦ hpiv t (ht.trans ℓ.2)
  simp only [submatrix_apply, acaColMatrix_apply, id_eq]
  rw [acaColVec_eq_inv_mul_acaRem,
    acaRem_pivot_row_eq_zero A pivots ℓ.1 hℓ_piv hsl' (pivots ℓ.1).2, mul_zero]

private lemma acaColMatrix_submatrix_diag {m n : Type*} (A : Matrix m n ℝ)
    (pivots : ℕ → m × n) (k : ℕ) (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0) (s : Fin k) :
    (acaColMatrix A pivots k).submatrix (fun t : Fin k ↦ (pivots t).1) id s s = 1 := by
  simp only [submatrix_apply, acaColMatrix_apply, id_eq]
  rw [acaColVec_eq_inv_mul_acaRem, ← acaPivotVal_eq_acaRem, inv_mul_cancel₀ (hpiv s.1 s.2)]

private lemma acaRowMatrix_transpose_submatrix_isUpperTriangular {m n : Type*} (A : Matrix m n ℝ)
    (pivots : ℕ → m × n) (k : ℕ) (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0) :
    ((acaRowMatrix A pivots k)ᵀ.submatrix id (fun s : Fin k ↦ (pivots s).2)).IsUpperTriangular := by
  intro ℓ t htℓ
  have htℓ' : t.1 < ℓ.1 := htℓ
  have hℓ_piv : ∀ u < ℓ.1, acaPivotVal A pivots u ≠ 0 :=
    fun u hu ↦ hpiv u (hu.trans ℓ.2)
  simp only [submatrix_apply, id_eq, transpose_apply, acaRowMatrix_apply]
  rw [acaRowVec_eq_acaRem, acaRem_pivot_col_eq_zero A pivots ℓ.1 hℓ_piv (pivots ℓ.1).1 htℓ']

private lemma acaRowMatrix_transpose_submatrix_diag {m n : Type*} (A : Matrix m n ℝ)
    (pivots : ℕ → m × n) (k : ℕ) (ℓ : Fin k) :
    (acaRowMatrix A pivots k)ᵀ.submatrix id (fun s : Fin k ↦ (pivots s).2) ℓ ℓ =
      acaPivotVal A pivots ℓ := by
  simp [acaPivotVal_def]

private lemma acaColMatrix_submatrix_mul_rowMatrix_transpose_submatrix {m n : Type*}
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ)
    (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0) :
    (acaColMatrix A pivots k).submatrix (fun s : Fin k ↦ (pivots s).1) id *
        (acaRowMatrix A pivots k)ᵀ.submatrix id (fun s : Fin k ↦ (pivots s).2) =
      A.submatrix (fun s : Fin k ↦ (pivots s).1) (fun s : Fin k ↦ (pivots s).2) := by
  ext s t
  have happ : acaApprox A pivots k (pivots s).1 (pivots t).2 = A (pivots s).1 (pivots t).2 := by
    have hrem := acaRem_pivot_row_eq_zero A pivots k hpiv s.2 (pivots t).2
    rw [acaRem_apply] at hrem
    linarith
  simpa [Matrix.mul_apply, acaApprox_apply] using happ

/-- **Core determinant formula**: when the first `k` ACA pivot values are nonzero, the determinant
of the `k × k` core submatrix `A(ri, ci)` equals the product of the pivot values
`∏ ℓ < k, acaPivotVal A pivots ℓ`. -/
theorem det_submatrix_eq_prod_acaPivotVal {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n)
    (k : ℕ) (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0) :
    (A.submatrix (fun s : Fin k ↦ (pivots s).1) (fun s : Fin k ↦ (pivots s).2)).det =
      ∏ ℓ : Fin k, acaPivotVal A pivots ℓ := by
  rw [← acaColMatrix_submatrix_mul_rowMatrix_transpose_submatrix A pivots k hpiv, det_mul]
  have hL : ((acaColMatrix A pivots k).submatrix (fun s : Fin k ↦ (pivots s).1) id).det = 1 := by
    rw [det_of_isLowerTriangular _ (acaColMatrix_submatrix_isLowerTriangular A pivots k hpiv)]
    exact Finset.prod_eq_one fun s _ ↦ acaColMatrix_submatrix_diag A pivots k hpiv s
  have hU :
      ((acaRowMatrix A pivots k)ᵀ.submatrix id (fun s : Fin k ↦ (pivots s).2)).det =
        ∏ ℓ : Fin k, acaPivotVal A pivots ℓ := by
    have htri := acaRowMatrix_transpose_submatrix_isUpperTriangular A pivots k hpiv
    rw [det_of_isUpperTriangular htri]
    exact Finset.prod_congr rfl fun ℓ _ ↦ acaRowMatrix_transpose_submatrix_diag A pivots k ℓ
  rw [hL, hU, one_mul]

/-- When the first `k` ACA pivot values are nonzero, the `k × k` core submatrix `A(ri, ci)` is
invertible (`IsUnit`). -/
theorem isUnit_submatrix_of_acaPivotVal_ne_zero {m n : Type*} (A : Matrix m n ℝ)
    (pivots : ℕ → m × n) (k : ℕ) (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0) :
    IsUnit (A.submatrix (fun s : Fin k ↦ (pivots s).1) (fun s : Fin k ↦ (pivots s).2)) := by
  rw [isUnit_iff_isUnit_det, det_submatrix_eq_prod_acaPivotVal A pivots k hpiv, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ hpiv ℓ.1 ℓ.2

/-- **Bridge between ACA and skeleton decomposition**: when the first `k` ACA pivot values are
nonzero, the rank-`k` ACA approximant `acaApprox A pivots k` equals the cross approximation
`crossApprox A ri ci` on the selected pivot rows `ri` and columns `ci`. -/
theorem acaApprox_eq_crossApprox {m n : Type*} (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ)
    (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0) :
    acaApprox A pivots k =
      crossApprox A (fun s : Fin k ↦ (pivots s).1) (fun s : Fin k ↦ (pivots s).2) := by
  let ri : Fin k → m := fun s ↦ (pivots s).1
  let ci : Fin k → n := fun s ↦ (pivots s).2
  let Wc : Matrix m (Fin k) ℝ := acaColMatrix A pivots k
  let WrT : Matrix (Fin k) n ℝ := (acaRowMatrix A pivots k)ᵀ
  let L : Matrix (Fin k) (Fin k) ℝ := Wc.submatrix ri id
  let U : Matrix (Fin k) (Fin k) ℝ := WrT.submatrix id ci
  have hL_det : IsUnit L.det := by
    rw [det_of_isLowerTriangular _ (acaColMatrix_submatrix_isLowerTriangular A pivots k hpiv)]
    have h1 : (∏ s : Fin k, L s s) = 1 :=
      Finset.prod_eq_one fun s _ ↦ acaColMatrix_submatrix_diag A pivots k hpiv s
    rw [h1]
    exact isUnit_one
  have hU_det : IsUnit U.det := by
    have htri := acaRowMatrix_transpose_submatrix_isUpperTriangular A pivots k hpiv
    rw [det_of_isUpperTriangular htri, isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ ?_
    rw [acaRowMatrix_transpose_submatrix_diag]
    exact hpiv ℓ.1 ℓ.2
  have hLU : L * U = A.submatrix ri ci :=
    acaColMatrix_submatrix_mul_rowMatrix_transpose_submatrix A pivots k hpiv
  have hWcU : Wc * U = A.submatrix id ci := by
    ext i t
    have hrem := acaRem_pivot_col_eq_zero A pivots k hpiv i t.2
    rw [acaRem_apply] at hrem
    have happ : acaApprox A pivots k i (ci t) = A i (ci t) := by linarith
    simpa [Wc, U, WrT, ci, Matrix.mul_apply, acaApprox_apply] using happ
  have hLWrT : L * WrT = A.submatrix ri id := by
    ext s j
    have hrem := acaRem_pivot_row_eq_zero A pivots k hpiv s.2 j
    rw [acaRem_apply] at hrem
    have happ : acaApprox A pivots k (ri s) j = A (ri s) j := by linarith
    simpa [L, Wc, WrT, ri, Matrix.mul_apply, acaApprox_apply] using happ
  have hWc : Wc = A.submatrix id ci * U⁻¹ := by
    rw [← hWcU, Matrix.mul_assoc, mul_nonsing_inv _ hU_det, Matrix.mul_one]
  have hWrT : WrT = L⁻¹ * A.submatrix ri id := by
    rw [← hLWrT, ← Matrix.mul_assoc, nonsing_inv_mul _ hL_det, Matrix.one_mul]
  rw [acaApprox_eq_colMatrix_mul_rowMatrix_transpose]
  change Wc * WrT = crossApprox A ri ci
  rw [hWc, hWrT, crossApprox_def, ← hLU, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

/-- When all first `k` ACA pivot values are nonzero, `acaApprox A pivots k` has exact rank `k`. -/
theorem rank_acaApprox_eq_of_acaPivotVal_ne_zero {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (pivots : ℕ → m × n) (k : ℕ) (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0) :
    (acaApprox A pivots k).rank = k := by
  rw [acaApprox_eq_crossApprox A pivots k hpiv]
  exact rank_crossApprox_eq_of_isUnit A _ _
    (isUnit_submatrix_of_acaPivotVal_ne_zero A pivots k hpiv)

/-- **Exact finite termination of ACA**: if `A.rank ≤ k` and the first `k` ACA pivot values are
nonzero, then `acaApprox A pivots k = A`. -/
theorem acaApprox_eq_self_of_rank_le {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (pivots : ℕ → m × n) (k : ℕ) (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0)
    (hrank : A.rank ≤ k) :
    acaApprox A pivots k = A := by
  rw [acaApprox_eq_crossApprox A pivots k hpiv]
  exact crossApprox_eq_self_of_rank_le A _ _
    (isUnit_submatrix_of_acaPivotVal_ne_zero A pivots k hpiv) hrank

/-- **Exact finite termination of ACA at rank `k`**: if `A.rank = k` and the first `k` ACA pivot
values are nonzero, then `acaApprox A pivots k = A`. -/
theorem acaApprox_eq_self_of_rank_eq {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (pivots : ℕ → m × n) (k : ℕ) (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0)
    (hrank : A.rank = k) :
    acaApprox A pivots k = A :=
  acaApprox_eq_self_of_rank_le A pivots k hpiv hrank.le

/-- If `A.rank ≤ k` and the first `k` ACA pivot values are nonzero, the `k`-step remainder vanishes.
-/
theorem acaRem_eq_zero_of_rank_le {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (pivots : ℕ → m × n) (k : ℕ) (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0)
    (hrank : A.rank ≤ k) :
    acaRem A pivots k = 0 := by
  rw [acaRem_def, acaApprox_eq_self_of_rank_le A pivots k hpiv hrank, sub_self]

/-- If `A.rank = k` and the first `k` ACA pivot values are nonzero, the `k`-step remainder vanishes.
-/
theorem acaRem_eq_zero_of_rank_eq {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (pivots : ℕ → m × n) (k : ℕ) (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0)
    (hrank : A.rank = k) :
    acaRem A pivots k = 0 :=
  acaRem_eq_zero_of_rank_le A pivots k hpiv hrank.le

end ACA

end Papers.arxiv_2204_05740
