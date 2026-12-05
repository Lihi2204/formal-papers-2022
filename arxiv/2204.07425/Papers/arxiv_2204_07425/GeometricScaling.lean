module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe,
   "Finding Hall Blockers by Matrix Scaling", arXiv:2204.07425 (v2),
   https://arxiv.org/abs/2204.07425, DOI: https://doi.org/10.1287/moor.2022.0198. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07425.Defs
public import PaperLib.Optimization.GeometricProgramming.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Scaling as Geometric Programming

Formalizes Section 2.1 ("Matrix scaling as geometric programming") and the scaling-vector Sinkhorn
iteration of Koyo Hayashi, Hiroshi Hirai, and Keiya Sakabe, *"Finding Hall Blockers by Matrix
Scaling"*, `matrixscaling_rev.tex` (`arXiv:2204.07425v2`, lines
466–603), under standard Lean axioms.

## Main declarations

- `rowScaleVec`, `colScaleVec`, `scaleMatrix`, `ExactScalable`, `sinkhornScaleVecs`:
  row/column normalization scaling vectors `R(y)` and `C(x)`, diagonal scaling `A_{ij} x_i y_j`,
  exact `(r, c)`-scalability, and scaling-vector Sinkhorn iterates bridged to `Matrix.sinkhornPair`.
- `capacity`, `capacity_pos`, `capacity_smul_left`, `capacity_smul_right`,
  `capacity_rowScaleVec_le`, `capacity_colScaleVec_le`: the matrix capacity objective `κ(x, y)`
  (Eq. ) and its alternating row/column minimization properties.
- `log_capacity_rowScaleVec_sub`, `log_capacity_colScaleVec_sub`, `log_capacity_decrement`:
  single-step log-capacity decrement identities and Lemma 2.4 (,
  Eq. ).
- `exactScalable_of_isMin_capacity`, `exactScalable_iff_exists_min_capacity`,
  `approxScalable_iff_exists_pos_lower_bound_capacity`, `approxScalable_iff_pos_inf_capacity`:
  Theorem 2.3 characterizing exact and approximate scalability
  via attainment and strict positivity of the infimum of `κ`.
- `unconstrainedGP`, `unconstrainedGP_eq_log_posynomial_eval`, `convexOn_univ_unconstrainedGP`,
  `log_capacity_coordExp_eq`, `log_capacity_coordExp_eq_unconstrainedGP`,
  `unconstrainedGP_cert_of_lt_log_min`, `unconstrainedGP_cert_of_le_log_min`,
  `unconstrainedGP_unbounded_below_iff`: unconstrained geometric programs bridged to
  `Optimization.Posynomial` and Lemma 2.5.
- `posSupport`, `supportCard`, `matrixPosMin`, `matrixMax`, `sum_sum_le_supportCard_mul_matrixMax`,
  `scaling_vec_lt_geomMean_of_capacity_le`, `not_approxScalable_iff_exists_capacity_le`,
  `not_approxScalable_iff_exists_capacity_lt`: support bounds and Corollary 2.6, including the
  unconditional sharp strict-inequality characterization.
-/

public section

namespace Papers.arxiv_2204_07425

open Matrix

/-! ### Scaling vectors, diagonal scaling matrix, and Sinkhorn vector iteration -/

section VectorScaling

variable {ι κ : Type*}

/-- Row-normalization scaling vector `R(y)_i = r_i / ∑ j, A_{ij} y_j`. -/
noncomputable def rowScaleVec [Fintype κ] (A : Matrix ι κ ℝ) (r : ι → ℝ) (y : κ → ℝ)
    (i : ι) : ℝ := r i / ∑ j, A i j * y j

/-- Unapplied definitional equality for `rowScaleVec`. -/
theorem rowScaleVec_def [Fintype κ] (A : Matrix ι κ ℝ) (r : ι → ℝ) (y : κ → ℝ) :
    rowScaleVec A r y = fun i ↦ r i / ∑ j, A i j * y j := by rfl

/-- Pointwise evaluation of `rowScaleVec`. -/
@[simp] theorem rowScaleVec_apply [Fintype κ] (A : Matrix ι κ ℝ) (r : ι → ℝ) (y : κ → ℝ)
    (i : ι) : rowScaleVec A r y i = r i / ∑ j, A i j * y j := by rfl

/-- Column-normalization scaling vector `C(x)_j = c_j / ∑ i, A_{ij} x_i`. -/
noncomputable def colScaleVec [Fintype ι] (A : Matrix ι κ ℝ) (c : κ → ℝ) (x : ι → ℝ)
    (j : κ) : ℝ := c j / ∑ i, A i j * x i

/-- Unapplied definitional equality for `colScaleVec`. -/
theorem colScaleVec_def [Fintype ι] (A : Matrix ι κ ℝ) (c : κ → ℝ) (x : ι → ℝ) :
    colScaleVec A c x = fun j ↦ c j / ∑ i, A i j * x i := by rfl

/-- Pointwise evaluation of `colScaleVec`. -/
@[simp] theorem colScaleVec_apply [Fintype ι] (A : Matrix ι κ ℝ) (c : κ → ℝ) (x : ι → ℝ)
    (j : κ) : colScaleVec A c x j = c j / ∑ i, A i j * x i := by rfl

private lemma colScaleVec_eq_rowScaleVec_transpose [Fintype ι] (A : Matrix ι κ ℝ) (c : κ → ℝ)
    (x : ι → ℝ) : colScaleVec A c x = rowScaleVec Aᵀ c x := by
  ext j; simp only [colScaleVec_apply, rowScaleVec_apply, transpose_apply]

private lemma exists_pos_entry_of_row_pos [Fintype κ] [Nonempty ι] {A : Matrix ι κ ℝ}
    (hA_row : ∀ i, 0 < ∑ j, A i j) : ∃ i j, 0 < A i j := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < A i₀ j := by
    by_contra! h; exact (hA_row i₀).not_ge (Finset.sum_nonpos fun j _ ↦ h j)
  exact ⟨i₀, j₀, hj₀⟩

private lemma sum_mul_pos_of_pos {α : Type*} [Fintype α] {f g : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hf_pos : 0 < ∑ a, f a) (hg : ∀ a, 0 < g a) :
    0 < ∑ a, f a * g a := by
  obtain ⟨a₀, ha₀⟩ : ∃ a, 0 < f a := by
    by_contra! h; exact hf_pos.not_ge (Finset.sum_nonpos fun a _ ↦ h a)
  exact lt_of_lt_of_le (mul_pos ha₀ (hg a₀))
    (Finset.single_le_sum (fun a _ ↦ mul_nonneg (hf a) (hg a).le) (Finset.mem_univ a₀))

/-- Positivity of `rowScaleVec` under positive `r`, `y`, and positive row sums of `A ≥ 0`. -/
theorem rowScaleVec_pos [Fintype κ] {A : Matrix ι κ ℝ} {r : ι → ℝ} {y : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hr : ∀ i, 0 < r i)
    (hy : ∀ j, 0 < y j) (i : ι) : 0 < rowScaleVec A r y i := by
  rw [rowScaleVec_apply]
  exact div_pos (hr i) (sum_mul_pos_of_pos (hA i) (hA_row i) hy)

/-- Positivity of `colScaleVec` under positive `c`, `x`, and positive column sums of `A ≥ 0`. -/
theorem colScaleVec_pos [Fintype ι] {A : Matrix ι κ ℝ} {c : κ → ℝ} {x : ι → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_col : ∀ j, 0 < ∑ i, A i j) (hc : ∀ j, 0 < c j)
    (hx : ∀ i, 0 < x i) (j : κ) : 0 < colScaleVec A c x j := by
  rw [colScaleVec_eq_rowScaleVec_transpose]
  exact rowScaleVec_pos (fun j' i' ↦ hA i' j') hA_col hc hx j

/-- Row normalization `rowScaleVec A r y` achieves exact row marginal `r i`. -/
theorem sum_rowScaleVec_mul [Fintype κ] {A : Matrix ι κ ℝ} (r : ι → ℝ) {y : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hy : ∀ j, 0 < y j) (i : ι) :
    ∑ j, A i j * rowScaleVec A r y i * y j = r i := by
  have hS : 0 < ∑ j, A i j * y j := sum_mul_pos_of_pos (hA i) (hA_row i) hy
  have hsum : ∑ j, A i j * rowScaleVec A r y i * y j =
      rowScaleVec A r y i * ∑ j, A i j * y j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, rowScaleVec_apply, div_mul_cancel₀ _ hS.ne']

/-- Column normalization `colScaleVec A c x` achieves exact column marginal `c j`. -/
theorem sum_colScaleVec_mul [Fintype ι] {A : Matrix ι κ ℝ} (c : κ → ℝ) {x : ι → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_col : ∀ j, 0 < ∑ i, A i j) (hx : ∀ i, 0 < x i) (j : κ) :
    ∑ i, A i j * x i * colScaleVec A c x j = c j := by
  have h := sum_rowScaleVec_mul (A := Aᵀ) c (fun j' i' ↦ hA i' j') hA_col hx j
  rw [← colScaleVec_eq_rowScaleVec_transpose] at h
  simpa only [transpose_apply, mul_comm, mul_left_comm, mul_assoc] using h

/-- Diagonally scaled matrix `(scaleMatrix A x y)_{ij} = A_{ij} x_i y_j`. -/
noncomputable def scaleMatrix (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ A i j * x i * y j

/-- Unapplied definitional equality for `scaleMatrix`. -/
theorem scaleMatrix_def (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    scaleMatrix A x y = Matrix.of fun i j ↦ A i j * x i * y j := by rfl

/-- Pointwise evaluation of `scaleMatrix`. -/
@[simp] theorem scaleMatrix_apply (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) (i : ι) (j : κ) :
    scaleMatrix A x y i j = A i j * x i * y j := by rfl

/-- `scaleMatrix A x y` is a diagonal scaling of `A` with factors `x` and `y`. -/
theorem isDiagonalScaling_scaleMatrix (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    IsDiagonalScaling (scaleMatrix A x y) A x y := by
  rw [isDiagonalScaling_def]; intro i j; simp only [scaleMatrix_apply]; ring

/-- Exact `(r, c)`-scalability of `A`: existence of a positive diagonal scaling with row sums
`r` and column sums `c`. -/
def ExactScalable [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) : Prop :=
  ∃ (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ),
    (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧ IsDiagonalScaling P A u v ∧ HasMarginals P r c

/-- Definitional equality for `ExactScalable`. -/
theorem exactScalable_def [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    ExactScalable A r c = (∃ (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ),
      (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧ IsDiagonalScaling P A u v ∧ HasMarginals P r c) := by
  rfl

/-- Characterization of `ExactScalable`. -/
@[simp] theorem exactScalable_iff [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    ExactScalable A r c ↔ ∃ (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ),
      (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧ IsDiagonalScaling P A u v ∧ HasMarginals P r c :=
  Iff.rfl

/-- `ExactScalable A r c` in terms of `scaleMatrix`. -/
theorem exactScalable_iff_exists_scaleMatrix [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    ExactScalable A r c ↔ ∃ (x : ι → ℝ) (y : κ → ℝ),
      (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧ HasMarginals (scaleMatrix A x y) r c := by
  constructor
  · rintro ⟨P, u, v, hu, hv, hP, hPm⟩
    have hEq : scaleMatrix A u v = P := by
      ext i j; rw [scaleMatrix_apply, (isDiagonalScaling_def _ _ _ _).1 hP i j]; ring
    exact ⟨u, v, hu, hv, hEq ▸ hPm⟩
  · rintro ⟨x, y, hx, hy, hm⟩
    exact ⟨scaleMatrix A x y, x, y, hx, hy, isDiagonalScaling_scaleMatrix A x y, hm⟩

/-- Scaling-vector Sinkhorn iterates `(x_k, y_k)` starting from `(1, C(1))` and updating
`x_{k+1} = R(y_k)`, `y_{k+1} = C(x_{k+1})`. -/
noncomputable def sinkhornScaleVecs [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) : ℕ → (ι → ℝ) × (κ → ℝ)
  | 0 => (fun _ ↦ 1, colScaleVec A c fun _ ↦ 1)
  | k + 1 =>
      let y := (sinkhornScaleVecs A r c k).2
      let x' := rowScaleVec A r y
      (x', colScaleVec A c x')

/-- Definitional recursion characterization of `sinkhornScaleVecs`. -/
theorem sinkhornScaleVecs_def [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    sinkhornScaleVecs A r c = Nat.rec (fun _ ↦ 1, colScaleVec A c fun _ ↦ 1)
      (fun _ p ↦ let x' := rowScaleVec A r p.2; (x', colScaleVec A c x')) := by
  funext k; induction k with
  | zero => rfl
  | succ _ ih => exact congrArg (fun p ↦ let x' := rowScaleVec A r p.2; (x', colScaleVec A c x')) ih

/-- Initial iterate of `sinkhornScaleVecs`. -/
@[simp] theorem sinkhornScaleVecs_zero [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    sinkhornScaleVecs A r c 0 = (fun _ ↦ 1, colScaleVec A c fun _ ↦ 1) := by rfl

/-- Recursive step of `sinkhornScaleVecs`. -/
@[simp] theorem sinkhornScaleVecs_succ [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (k : ℕ) :
    sinkhornScaleVecs A r c (k + 1) =
      (rowScaleVec A r (sinkhornScaleVecs A r c k).2,
        colScaleVec A c (rowScaleVec A r (sinkhornScaleVecs A r c k).2)) := by rfl

/-- Positivity of every iterate `(x_k, y_k)` of `sinkhornScaleVecs`. -/
theorem sinkhornScaleVecs_pos [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (k : ℕ) :
    (∀ i, 0 < (sinkhornScaleVecs A r c k).1 i) ∧
      ∀ j, 0 < (sinkhornScaleVecs A r c k).2 j := by
  induction k with
  | zero =>
    exact ⟨fun _ ↦ zero_lt_one, colScaleVec_pos hA hA_col hc fun _ ↦ zero_lt_one⟩
  | succ k ih =>
    have hx' : ∀ i, 0 < rowScaleVec A r (sinkhornScaleVecs A r c k).2 i :=
      rowScaleVec_pos hA hA_row hr ih.2
    exact ⟨hx', colScaleVec_pos hA hA_col hc hx'⟩

/-- Every iterate `(x_k, y_k)` of `sinkhornScaleVecs` has column sums `c`. -/
theorem sum_sinkhornScaleVecs_col [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} {r : ι → ℝ}
    {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (k : ℕ) (j : κ) :
    ∑ i, A i j * (sinkhornScaleVecs A r c k).1 i * (sinkhornScaleVecs A r c k).2 j = c j := by
  have hx := (sinkhornScaleVecs_pos hA hA_row hA_col hr hc k).1
  cases k with
  | zero => exact sum_colScaleVec_mul c hA hA_col (fun _ ↦ zero_lt_one) j
  | succ k =>
    simp only [sinkhornScaleVecs_succ]
    exact sum_colScaleVec_mul c hA hA_col
      (fun i ↦ by simpa only [sinkhornScaleVecs_succ] using hx i) j

private lemma rowMargScale_scaleMatrix [Fintype κ] {A : Matrix ι κ ℝ} (r : ι → ℝ)
    {x : ι → ℝ} {y : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    rowMargScale r (scaleMatrix A x y) = scaleMatrix A (rowScaleVec A r y) y := by
  ext i j
  have hrow_eq : ∑ j', scaleMatrix A x y i j' = x i * ∑ j', A i j' * y j' := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by
      simp only [scaleMatrix_apply]; ring
  have hS : 0 < ∑ j', A i j' * y j' := sum_mul_pos_of_pos (hA i) (hA_row i) hy
  have hpos : ∑ j', scaleMatrix A x y i j' ≠ 0 := by
    rw [hrow_eq]; exact mul_ne_zero (hx i).ne' hS.ne'
  rw [rowMargScale_apply_of_sum_ne_zero hpos, hrow_eq]
  simp only [scaleMatrix_apply, rowScaleVec_apply]
  field_simp [(hx i).ne', hS.ne']

private lemma colMargScale_scaleMatrix [Fintype ι] {A : Matrix ι κ ℝ} (c : κ → ℝ)
    {x : ι → ℝ} {y : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    colMargScale c (scaleMatrix A x y) = scaleMatrix A x (colScaleVec A c x) := by
  ext i j
  have hcol_eq : ∑ i', scaleMatrix A x y i' j = (∑ i', A i' j * x i') * y j := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i' _ ↦ by simp only [scaleMatrix_apply]
  have hS : 0 < ∑ i', A i' j * x i' := sum_mul_pos_of_pos (fun i' ↦ hA i' j) (hA_col j) hx
  have hpos : ∑ i', scaleMatrix A x y i' j ≠ 0 := by
    rw [hcol_eq]; exact mul_ne_zero hS.ne' (hy j).ne'
  rw [colMargScale_apply_of_sum_ne_zero hpos, hcol_eq]
  simp only [scaleMatrix_apply, colScaleVec_apply]
  field_simp [hS.ne', (hy j).ne']

/-- Exact bridge from `sinkhornScaleVecs` to `(sinkhornPair A r c k).2`. -/
theorem scaleMatrix_sinkhornScaleVecs_eq_sinkhornPair_snd [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (k : ℕ) :
    scaleMatrix A (sinkhornScaleVecs A r c k).1 (sinkhornScaleVecs A r c k).2 =
      (sinkhornPair A r c k).2 := by
  induction k with
  | zero =>
    ext i j
    rw [sinkhornPair_zero_snd, colMargScale_apply_of_sum_ne_zero (hA_col j).ne']
    simp only [sinkhornScaleVecs_zero, scaleMatrix_apply, colScaleVec_apply, mul_one]
    ring
  | succ k ih =>
    obtain ⟨hxk, hyk⟩ := sinkhornScaleVecs_pos hA hA_row hA_col hr hc k
    let x' := rowScaleVec A r (sinkhornScaleVecs A r c k).2
    have hx' : ∀ i, 0 < x' i := rowScaleVec_pos hA hA_row hr hyk
    rw [sinkhornPair_succ_snd, sinkhornPair_fst, ← ih,
      rowMargScale_scaleMatrix r hA hA_row hxk hyk]
    exact (colMargScale_scaleMatrix c hA hA_col hx' hyk).symm

/-- Exact bridge from `rowScaleVec` of `sinkhornScaleVecs` to `(sinkhornPair A r c k).1`. -/
theorem scaleMatrix_rowScaleVec_sinkhornScaleVecs_eq_sinkhornPair_fst [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (k : ℕ) :
    scaleMatrix A (rowScaleVec A r (sinkhornScaleVecs A r c k).2)
      (sinkhornScaleVecs A r c k).2 = (sinkhornPair A r c k).1 := by
  obtain ⟨hxk, hyk⟩ := sinkhornScaleVecs_pos hA hA_row hA_col hr hc k
  rw [sinkhornPair_fst,
    ← scaleMatrix_sinkhornScaleVecs_eq_sinkhornPair_snd hA hA_row hA_col hr hc k,
    rowMargScale_scaleMatrix r hA hA_row hxk hyk]

end VectorScaling

/-! ### Capacity objective and alternating minimization -/

section Capacity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Matrix capacity objective
`κ(x, y) = (∑ i, ∑ j, A_{ij} x_i y_j) / ((∏ i, x_i^{r_i / R}) * ∏ j, y_j^{c_j / C})`. -/
noncomputable def capacity (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  (∑ i, ∑ j, A i j * x i * y j) /
    ((∏ i, (x i) ^ (r i / ∑ i', r i')) * ∏ j, (y j) ^ (c j / ∑ j', c j'))

/-- Unapplied definitional equality for `capacity`. -/
theorem capacity_def (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    capacity A r c = fun x y ↦ (∑ i, ∑ j, A i j * x i * y j) /
      ((∏ i, (x i) ^ (r i / ∑ i', r i')) * ∏ j, (y j) ^ (c j / ∑ j', c j')) := by rfl

/-- Evaluation of `capacity A r c x y`. -/
@[simp] theorem capacity_apply (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (x : ι → ℝ) (y : κ → ℝ) :
    capacity A r c x y = (∑ i, ∑ j, A i j * x i * y j) /
      ((∏ i, (x i) ^ (r i / ∑ i', r i')) * ∏ j, (y j) ^ (c j / ∑ j', c j')) := by rfl

private lemma capacity_transpose (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (x : ι → ℝ) (y : κ → ℝ) : capacity Aᵀ c r y x = capacity A r c x y := by
  simp only [capacity_apply, transpose_apply]
  rw [Finset.sum_comm (f := fun j i ↦ A i j * y j * x i),
    mul_comm (∏ j, (y j) ^ (c j / ∑ j', c j'))]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_sum_scaleMatrix_pos_of_exists {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hA_pos : ∃ i j, 0 < A i j) {x : ι → ℝ} {y : κ → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) : 0 < ∑ i, ∑ j, A i j * x i * y j := by
  obtain ⟨i₀, j₀, h0⟩ := hA_pos
  have hij : 0 < A i₀ j₀ * x i₀ * y j₀ := mul_pos (mul_pos h0 (hx i₀)) (hy j₀)
  have hcol : 0 < ∑ j, A i₀ j * x i₀ * y j :=
    lt_of_lt_of_le hij (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (mul_nonneg (hA i₀ j) (hx i₀).le) (hy j).le) (Finset.mem_univ j₀))
  exact lt_of_lt_of_le hcol (Finset.single_le_sum
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hA i j) (hx i).le) (hy j).le)
    (Finset.mem_univ i₀))

/-- Strict positivity of `capacity A r c x y` when `A ≥ 0` has a positive entry and `x, y > 0`. -/
theorem capacity_pos_of_exists_pos {A : Matrix ι κ ℝ} (r : ι → ℝ) (c : κ → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hA_pos : ∃ i j, 0 < A i j) {x : ι → ℝ} {y : κ → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) : 0 < capacity A r c x y := by
  rw [capacity_apply]
  refine div_pos (sum_sum_scaleMatrix_pos_of_exists hA hA_pos hx hy) (mul_pos ?_ ?_)
  · exact Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) _
  · exact Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hy j) _

/-- Strict positivity of `capacity A r c x y` under positive row sums of `A ≥ 0` and `x, y > 0`. -/
theorem capacity_pos [Nonempty ι] {A : Matrix ι κ ℝ} (r : ι → ℝ) (c : κ → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) {x : ι → ℝ} {y : κ → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) : 0 < capacity A r c x y :=
  capacity_pos_of_exists_pos r c hA (exists_pos_entry_of_row_pos hA_row) hx hy

/-- Positive scalar homogeneity of `capacity` in `x` when `0 < ∑ i, r i`. -/
theorem capacity_smul_left (A : Matrix ι κ ℝ) {r : ι → ℝ} (c : κ → ℝ)
    (hR : 0 < ∑ i, r i) {x : ι → ℝ} {y : κ → ℝ} {t : ℝ} (ht : 0 < t)
    (hx : ∀ i, 0 < x i) : capacity A r c (fun i ↦ t * x i) y = capacity A r c x y := by
  have hnum : ∑ i, ∑ j, A i j * (t * x i) * y j = t * ∑ i, ∑ j, A i j * x i * y j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hprod : ∏ i, (t * x i) ^ (r i / ∑ i', r i') =
      t * ∏ i, (x i) ^ (r i / ∑ i', r i') := by
    have hmul : ∀ i, (t * x i) ^ (r i / ∑ i', r i') =
        t ^ (r i / ∑ i', r i') * (x i) ^ (r i / ∑ i', r i') := fun i ↦
      Real.mul_rpow ht.le (hx i).le
    simp_rw [hmul, Finset.prod_mul_distrib]
    congr 1
    rw [← Real.rpow_sum_of_pos ht, ← Finset.sum_div, div_self hR.ne', Real.rpow_one]
  rw [capacity_apply, capacity_apply, hnum, hprod, mul_assoc, mul_div_mul_left _ _ ht.ne']

/-- Positive scalar homogeneity of `capacity` in `y` when `0 < ∑ j, c j`. -/
theorem capacity_smul_right (A : Matrix ι κ ℝ) (r : ι → ℝ) {c : κ → ℝ}
    (hC : 0 < ∑ j, c j) {x : ι → ℝ} {y : κ → ℝ} {t : ℝ} (ht : 0 < t)
    (hy : ∀ j, 0 < y j) : capacity A r c x (fun j ↦ t * y j) = capacity A r c x y := by
  rw [← capacity_transpose, ← capacity_transpose A r c x y]
  exact capacity_smul_left Aᵀ r hC ht hy

/-- Fixing `y > 0`, `rowScaleVec A r y` minimizes `x ↦ capacity A r c x y`. -/
theorem capacity_rowScaleVec_le [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ} (c : κ → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hr : ∀ i, 0 < r i)
    {x : ι → ℝ} {y : κ → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    capacity A r c (rowScaleVec A r y) y ≤ capacity A r c x y := by
  let R : ℝ := ∑ i, r i
  have hR : 0 < R := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  let s : ι → ℝ := fun i ↦ ∑ j, A i j * y j
  have hs : ∀ i, 0 < s i := fun i ↦ sum_mul_pos_of_pos (hA i) (hA_row i) hy
  have hx' : ∀ i, 0 < rowScaleVec A r y i := rowScaleVec_pos hA hA_row hr hy
  have hnum' : ∑ i, ∑ j, A i j * rowScaleVec A r y i * y j = R :=
    Finset.sum_congr rfl fun i _ ↦ sum_rowScaleVec_mul r hA hA_row hy i
  have hnum : ∑ i, ∑ j, A i j * x i * y j = ∑ i, s i * x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (∑ j, A i j * x i * y j) = (∑ j, A i j * y j) * x i
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  let Py : ℝ := ∏ j, (y j) ^ (c j / ∑ j', c j')
  have hPy : 0 < Py := Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hy j) _
  let Px : ℝ := ∏ i, (x i) ^ (r i / R)
  have hPx : 0 < Px := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) _
  let Px' : ℝ := ∏ i, (rowScaleVec A r y i) ^ (r i / R)
  have hPx' : 0 < Px' := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx' i) _
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun i ↦ r i / R) (fun i ↦ (s i * x i) / r i)
    (fun i _ ↦ div_nonneg (hr i).le hR.le)
    (by rw [← Finset.sum_div, div_self hR.ne'])
    (fun i _ ↦ div_nonneg (mul_nonneg (hs i).le (hx i).le) (hr i).le)
  have hlhs : ∏ i, ((s i * x i) / r i) ^ (r i / R) = Px / Px' := by
    dsimp only [Px, Px']
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.div_rpow (hx i).le (hx' i).le, rowScaleVec_apply]
    congr 1; change s i * x i / r i = x i / (r i / s i); field_simp [(hr i).ne', (hs i).ne']
  have hrhs : ∑ i, (r i / R) * ((s i * x i) / r i) = (∑ i, s i * x i) / R := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [(hr i).ne', hR.ne']
  rw [hlhs, hrhs] at hamgm
  have hmain : R * Px ≤ (∑ i, s i * x i) * Px' := by
    have h1 := (div_le_div_iff₀ hPx' hR).mp hamgm; linarith
  rw [capacity_apply, capacity_apply, hnum', hnum]
  change R / (Px' * Py) ≤ (∑ i, s i * x i) / (Px * Py)
  rw [div_le_div_iff₀ (mul_pos hPx' hPy) (mul_pos hPx hPy)]
  calc
    R * (Px * Py) = (R * Px) * Py := by ring
    _ ≤ ((∑ i, s i * x i) * Px') * Py := mul_le_mul_of_nonneg_right hmain hPy.le
    _ = (∑ i, s i * x i) * (Px' * Py) := by ring

/-- Fixing `x > 0`, `colScaleVec A c x` minimizes `y ↦ capacity A r c x y`. -/
theorem capacity_colScaleVec_le [Nonempty κ] {A : Matrix ι κ ℝ} (r : ι → ℝ) {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_col : ∀ j, 0 < ∑ i, A i j) (hc : ∀ j, 0 < c j)
    {x : ι → ℝ} {y : κ → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    capacity A r c x (colScaleVec A c x) ≤ capacity A r c x y := by
  rw [← capacity_transpose, ← capacity_transpose A r c x y, colScaleVec_eq_rowScaleVec_transpose]
  exact capacity_rowScaleVec_le r (fun j i ↦ hA i j) hA_col hc hy hx

end Capacity

/-! ### Log-capacity decrement formula (Lemma 2.4) -/

section DecrementFormula

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Single row-normalization log-capacity decrement identity: when `∑ i, ∑ j, A_{ij} x_i y_j = R`,
`log κ(R(y), y) - log κ(x, y) = - D(r ‖ p) / R` where `p_i = ∑ j, A_{ij} x_i y_j`. -/
theorem log_capacity_rowScaleVec_sub [Nonempty ι] {A : Matrix ι κ ℝ} {r : ι → ℝ} (c : κ → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hr : ∀ i, 0 < r i)
    {x : ι → ℝ} {y : κ → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hsum : ∑ i, ∑ j, A i j * x i * y j = ∑ i, r i) :
    Real.log (capacity A r c (rowScaleVec A r y) y) - Real.log (capacity A r c x y) =
      -InformationTheory.discreteKLDiv r (fun i ↦ ∑ j, A i j * x i * y j) / ∑ i, r i := by
  have hR : 0 < ∑ i, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  have hS : ∀ i, 0 < ∑ j, A i j * y j := fun i ↦ sum_mul_pos_of_pos (hA i) (hA_row i) hy
  have hx' : ∀ i, 0 < rowScaleVec A r y i := rowScaleVec_pos hA hA_row hr hy
  have hnum' : ∑ i, ∑ j, A i j * rowScaleVec A r y i * y j = ∑ i, r i :=
    Finset.sum_congr rfl fun i _ ↦ sum_rowScaleVec_mul r hA hA_row hy i
  let Py : ℝ := ∏ j, (y j) ^ (c j / ∑ j', c j')
  have hPy : 0 < Py := Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hy j) _
  let Px : ℝ := ∏ i, (x i) ^ (r i / ∑ i', r i')
  have hPx : 0 < Px := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) _
  let Px' : ℝ := ∏ i, (rowScaleVec A r y i) ^ (r i / ∑ i', r i')
  have hPx' : 0 < Px' := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx' i) _
  have hcap' : capacity A r c (rowScaleVec A r y) y = (∑ i, r i) / (Px' * Py) := by
    simp only [capacity_apply, hnum', Px', Py]
  have hcap : capacity A r c x y = (∑ i, r i) / (Px * Py) := by
    simp only [capacity_apply, hsum, Px, Py]
  rw [hcap', hcap, Real.log_div hR.ne' (mul_pos hPx' hPy).ne',
    Real.log_div hR.ne' (mul_pos hPx hPy).ne',
    Real.log_mul hPx'.ne' hPy.ne', Real.log_mul hPx.ne' hPy.ne']
  have hlog_sub : Real.log Px - Real.log Px' =
      ∑ i, (r i / ∑ i', r i') * Real.log (x i / rowScaleVec A r y i) := by
    dsimp only [Px, Px']
    rw [Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (hx i) _).ne',
      Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (hx' i) _).ne',
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_rpow (hx i), Real.log_rpow (hx' i), ← mul_sub,
      Real.log_div (hx i).ne' (hx' i).ne']
  have hratio : ∀ i, x i / rowScaleVec A r y i = (∑ j, A i j * x i * y j) / r i := fun i ↦ by
    have heq : ∑ j, A i j * x i * y j = x i * ∑ j, A i j * y j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [rowScaleVec_apply, heq]; field_simp [(hr i).ne', (hS i).ne', (hx i).ne']
  rw [show Real.log (∑ i, r i) - (Real.log Px' + Real.log Py) -
      (Real.log (∑ i, r i) - (Real.log Px + Real.log Py)) = Real.log Px - Real.log Px' by ring,
    hlog_sub, InformationTheory.discreteKLDiv_eq_sum, neg_div, div_eq_inv_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hratio i, ← inv_div (r i) _, Real.log_inv]; ring

/-- Single column-normalization log-capacity decrement identity: when
`∑ i, ∑ j, A_{ij} x_i y_j = C`, `log κ(x, C(x)) - log κ(x, y) = - D(c ‖ q) / C` where
`q_j = ∑ i, A_{ij} x_i y_j`. -/
theorem log_capacity_colScaleVec_sub [Nonempty κ] {A : Matrix ι κ ℝ} (r : ι → ℝ) {c : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hA_col : ∀ j, 0 < ∑ i, A i j) (hc : ∀ j, 0 < c j)
    {x : ι → ℝ} {y : κ → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hsum : ∑ i, ∑ j, A i j * x i * y j = ∑ j, c j) :
    Real.log (capacity A r c x (colScaleVec A c x)) - Real.log (capacity A r c x y) =
      -InformationTheory.discreteKLDiv c (fun j ↦ ∑ i, A i j * x i * y j) / ∑ j, c j := by
  have hsumT : ∑ j, ∑ i, Aᵀ j i * y j * x i = ∑ j, c j := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
    simp only [transpose_apply]; ring
  have h := log_capacity_rowScaleVec_sub (A := Aᵀ) r (fun j i ↦ hA i j) hA_col hc hy hx hsumT
  rw [capacity_transpose, capacity_transpose, ← colScaleVec_eq_rowScaleVec_transpose] at h
  have hq : (fun j ↦ ∑ i, Aᵀ j i * y j * x i) = fun j ↦ ∑ i, A i j * x i * y j := by
    ext j; exact Finset.sum_congr rfl fun i _ ↦ by simp only [transpose_apply]; ring
  rwa [hq] at h

/-- **Lemma 2.4 (, Eq. )**:
log-capacity decrement across one row-normalization and one column-normalization step. -/
theorem log_capacity_decrement [Nonempty ι] [Nonempty κ] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hRC : ∑ i, r i = ∑ j, c j) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    let y := colScaleVec A c x
    let x' := rowScaleVec A r y
    let y' := colScaleVec A c x'
    let p := fun i ↦ ∑ j, A i j * x i * y j
    let q := fun j ↦ ∑ i, A i j * x' i * y j
    Real.log (capacity A r c x' y') - Real.log (capacity A r c x y) =
      -InformationTheory.discreteKLDiv r p / ∑ i, r i -
        InformationTheory.discreteKLDiv c q / ∑ j, c j := by
  intro y x' y' p q
  have hy : ∀ j, 0 < y j := colScaleVec_pos hA hA_col hc hx
  have hx' : ∀ i, 0 < x' i := rowScaleVec_pos hA hA_row hr hy
  have hsum_xy : ∑ i, ∑ j, A i j * x i * y j = ∑ i, r i := by
    rw [Finset.sum_comm]
    calc
      ∑ j, ∑ i, A i j * x i * y j = ∑ j, c j :=
        Finset.sum_congr rfl fun j _ ↦ sum_colScaleVec_mul c hA hA_col hx j
      _ = ∑ i, r i := hRC.symm
  have hsum_x'y : ∑ i, ∑ j, A i j * x' i * y j = ∑ j, c j := by
    calc
      ∑ i, ∑ j, A i j * x' i * y j = ∑ i, r i :=
        Finset.sum_congr rfl fun i _ ↦ sum_rowScaleVec_mul r hA hA_row hy i
      _ = ∑ j, c j := hRC
  have h1 := log_capacity_rowScaleVec_sub c hA hA_row hr hx hy hsum_xy
  have h2 := log_capacity_colScaleVec_sub r hA hA_col hc hx' hy hsum_x'y
  calc
    Real.log (capacity A r c x' y') - Real.log (capacity A r c x y)
        = (Real.log (capacity A r c x' y') - Real.log (capacity A r c x' y)) +
            (Real.log (capacity A r c x' y) - Real.log (capacity A r c x y)) := by ring
    _ = -InformationTheory.discreteKLDiv c q / ∑ j, c j +
          -InformationTheory.discreteKLDiv r p / ∑ i, r i := by rw [h2, h1]
    _ = -InformationTheory.discreteKLDiv r p / ∑ i, r i -
          InformationTheory.discreteKLDiv c q / ∑ j, c j := by ring

end DecrementFormula

/-! ### Theorem 2.3: Scalability via attainment and positivity of infimum of capacity -/

section ScalabilityCharacterization

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma prod_rpow_hasMarginals {P : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hPm : HasMarginals P r c) (hRC : ∑ i, r i = ∑ j, c j) {f : ι → ℝ} {g : κ → ℝ}
    (hf : ∀ i, 0 < f i) (hg : ∀ j, 0 < g j) :
    ∏ p : ι × κ, (f p.1 * g p.2) ^ (P p.1 p.2 / ∑ i, r i) =
      (∏ i, (f i) ^ (r i / ∑ i', r i')) * ∏ j, (g j) ^ (c j / ∑ j', c j') := by
  rw [hasMarginals_def] at hPm
  rw [Fintype.prod_prod_type]
  have hsplit : ∀ i j, (f i * g j) ^ (P i j / ∑ i', r i') =
      (f i) ^ (P i j / ∑ i', r i') * (g j) ^ (P i j / ∑ i', r i') := fun i j ↦
    Real.mul_rpow (hf i).le (hg j).le
  simp_rw [hsplit, Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_sum_of_pos (hf i), ← Finset.sum_div, hPm.1 i]
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_sum_of_pos (hg j), ← Finset.sum_div, hPm.2 j, hRC]

private lemma eq_of_discreteKLDiv_nonpos {α : Type*} [Fintype α] [Nonempty α]
    {a b : α → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hsum : ∑ i, a i = ∑ i, b i)
    (hkl : InformationTheory.discreteKLDiv a b ≤ 0) : ∀ i, b i = a i := by
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hpins := pinsker_ineq (fun i ↦ (ha i).le) (fun i ↦ (hb i).le) hsum hA
    (fun i h0 ↦ absurd h0 (hb i).ne')
  have hdiv : (∑ i, |a i - b i|) ^ 2 / (2 * ∑ i, a i) ≤ 0 := hpins.trans hkl
  have hsq0 : (∑ i, |a i - b i|) ^ 2 ≤ 0 := by
    rwa [div_le_iff₀ (by linarith : 0 < 2 * ∑ i, a i), zero_mul] at hdiv
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _).mp
    (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  intro i; linarith [abs_eq_zero.mp (hzero i (Finset.mem_univ i))]

/-- An explicit `(r, c)`-scaling obtained by rescaling any positive minimizer `(x, y)` of
`capacity A r c` to total mass `∑ i, r i`. -/
theorem exactScalable_of_isMin_capacity [Nonempty ι] [Nonempty κ] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hRC : ∑ i, r i = ∑ j, c j) {x : ι → ℝ} {y : κ → ℝ} (hx : ∀ i, 0 < x i)
    (hy : ∀ j, 0 < y j) (hmin : ∀ (x' : ι → ℝ) (y' : κ → ℝ),
      (∀ i, 0 < x' i) → (∀ j, 0 < y' j) → capacity A r c x y ≤ capacity A r c x' y') :
    ExactScalable A r c := by
  let R : ℝ := ∑ i, r i
  have hR : 0 < R := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  have hC : 0 < ∑ j, c j := hRC ▸ hR
  let S : ℝ := ∑ i, ∑ j, A i j * x i * y j
  have hS : 0 < S :=
    sum_sum_scaleMatrix_pos_of_exists hA (exists_pos_entry_of_row_pos hA_row) hx hy
  let x₀ : ι → ℝ := fun i ↦ (R / S) * x i
  have hx₀ : ∀ i, 0 < x₀ i := fun i ↦ mul_pos (div_pos hR hS) (hx i)
  have hmin₀ : ∀ (x' : ι → ℝ) (y' : κ → ℝ), (∀ i, 0 < x' i) → (∀ j, 0 < y' j) →
      capacity A r c x₀ y ≤ capacity A r c x' y' := fun x' y' hx' hy' ↦ by
    simpa only [x₀, capacity_smul_left A c hR (div_pos hR hS) hx] using hmin x' y' hx' hy'
  have hsum₀ : ∑ i, ∑ j, A i j * x₀ i * y j = R := by
    have heq : ∑ i, ∑ j, A i j * x₀ i * y j = (R / S) * S := by
      dsimp only [x₀, S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq, div_mul_cancel₀ _ hS.ne']
  let p : ι → ℝ := fun i ↦ ∑ j, A i j * x₀ i * y j
  let q : κ → ℝ := fun j ↦ ∑ i, A i j * x₀ i * y j
  have hp_pos : ∀ i, 0 < p i := fun i ↦ by
    have heq : p i = x₀ i * ∑ j, A i j * y j := by
      dsimp only [p]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]; exact mul_pos (hx₀ i) (sum_mul_pos_of_pos (hA i) (hA_row i) hy)
  have hq_pos : ∀ j, 0 < q j := fun j ↦ by
    have heq : q j = (∑ i, A i j * x₀ i) * y j := by dsimp only [q]; rw [Finset.sum_mul]
    rw [heq]; exact mul_pos (sum_mul_pos_of_pos (fun i ↦ hA i j) (hA_col j) hx₀) (hy j)
  have hrow_kl : InformationTheory.discreteKLDiv r p ≤ 0 := by
    have hx' := rowScaleVec_pos hA hA_row hr hy
    have hlog := Real.log_le_log (capacity_pos r c hA hA_row hx₀ hy)
      (hmin₀ (rowScaleVec A r y) y hx' hy)
    have hsub := log_capacity_rowScaleVec_sub c hA hA_row hr hx₀ hy hsum₀
    have hneg : 0 ≤ -InformationTheory.discreteKLDiv r p / R := by linarith
    rw [neg_div, le_neg, neg_zero, div_le_iff₀ hR, zero_mul] at hneg
    exact hneg
  have hcol_kl : InformationTheory.discreteKLDiv c q ≤ 0 := by
    have hy' := colScaleVec_pos hA hA_col hc hx₀
    have hlog := Real.log_le_log (capacity_pos r c hA hA_row hx₀ hy)
      (hmin₀ x₀ (colScaleVec A c x₀) hx₀ hy')
    have hsub := log_capacity_colScaleVec_sub r hA hA_col hc hx₀ hy (hsum₀.trans hRC)
    have hneg : 0 ≤ -InformationTheory.discreteKLDiv c q / ∑ j, c j := by linarith
    rw [neg_div, le_neg, neg_zero, div_le_iff₀ hC, zero_mul] at hneg
    exact hneg
  have hp_eq := eq_of_discreteKLDiv_nonpos hr hp_pos (by simpa only [p] using hsum₀.symm) hrow_kl
  have hq_eq := eq_of_discreteKLDiv_nonpos hc hq_pos
    (by dsimp only [q]; rw [Finset.sum_comm]; exact (hsum₀.trans hRC).symm) hcol_kl
  exact (exactScalable_iff_exists_scaleMatrix A r c).mpr ⟨x₀, y, hx₀, hy,
    (hasMarginals_def _ _ _).mpr ⟨fun i ↦ by simpa only [scaleMatrix_apply] using hp_eq i,
      fun j ↦ by simpa only [scaleMatrix_apply] using hq_eq j⟩⟩

/-- **Theorem 2.3(1)**:
`A` is exactly `(r, c)`-scalable iff `κ(x, y)` attains its infimum on positive `(x, y)`. -/
theorem exactScalable_iff_exists_min_capacity [Nonempty ι] [Nonempty κ] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hA_col : ∀ j, 0 < ∑ i, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hRC : ∑ i, r i = ∑ j, c j) :
    ExactScalable A r c ↔ ∃ (x : ι → ℝ) (y : κ → ℝ), (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
      ∀ (x' : ι → ℝ) (y' : κ → ℝ), (∀ i, 0 < x' i) → (∀ j, 0 < y' j) →
        capacity A r c x y ≤ capacity A r c x' y' := by
  refine ⟨fun h ↦ ?_, fun ⟨x, y, hx, hy, hmin⟩ ↦
    exactScalable_of_isMin_capacity hA hA_row hA_col hr hc hRC hx hy hmin⟩
  obtain ⟨P, u, v, hu, hv, hP, hPm⟩ := h
  refine ⟨u, v, hu, hv, fun x' y' hx' hy' ↦ ?_⟩
  let R : ℝ := ∑ i, r i
  have hR : 0 < R := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  have hP_eq : ∀ i j, P i j = u i * A i j * v j := (isDiagonalScaling_def _ _ _ _).1 hP
  have hP0 : ∀ i j, 0 ≤ P i j := fun i j ↦ by
    rw [hP_eq i j]; exact mul_nonneg (mul_nonneg (hu i).le (hA i j)) (hv j).le
  have hPm' := (hasMarginals_def _ _ _).1 hPm
  have hnum_uv : ∑ i, ∑ j, A i j * u i * v j = R := by
    calc
      ∑ i, ∑ j, A i j * u i * v j = ∑ i, ∑ j, P i j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hP_eq i j]; ring
      _ = R := Finset.sum_congr rfl fun i _ ↦ hPm'.1 i
  have hw_sum : ∑ p : ι × κ, P p.1 p.2 / R = 1 := by
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    have hPsum : ∑ i, ∑ j, P i j = R := Finset.sum_congr rfl fun i _ ↦ hPm'.1 i
    rw [hPsum, div_self hR.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun p : ι × κ ↦ P p.1 p.2 / R)
    (fun p : ι × κ ↦ (x' p.1 / u p.1) * (y' p.2 / v p.2))
    (fun p _ ↦ div_nonneg (hP0 p.1 p.2) hR.le) hw_sum
    (fun p _ ↦ mul_nonneg (div_pos (hx' p.1) (hu p.1)).le (div_pos (hy' p.2) (hv p.2)).le)
  let Pu : ℝ := ∏ i, (u i) ^ (r i / R)
  let Pv : ℝ := ∏ j, (v j) ^ (c j / ∑ j', c j')
  let Px' : ℝ := ∏ i, (x' i) ^ (r i / R)
  let Py' : ℝ := ∏ j, (y' j) ^ (c j / ∑ j', c j')
  have hPu : 0 < Pu := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hu i) _
  have hPv : 0 < Pv := Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hv j) _
  have hPx' : 0 < Px' := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx' i) _
  have hPy' : 0 < Py' := Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hy' j) _
  have hlhs : ∏ p : ι × κ, ((x' p.1 / u p.1) * (y' p.2 / v p.2)) ^ (P p.1 p.2 / R) =
      (Px' * Py') / (Pu * Pv) := by
    rw [prod_rpow_hasMarginals hPm hRC (fun i ↦ div_pos (hx' i) (hu i))
      (fun j ↦ div_pos (hy' j) (hv j))]
    have h1 : ∏ i, (x' i / u i) ^ (r i / R) = Px' / Pu := by
      dsimp only [Px', Pu]; rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ Real.div_rpow (hx' i).le (hu i).le _
    have h2 : ∏ j, (y' j / v j) ^ (c j / ∑ j', c j') = Py' / Pv := by
      dsimp only [Py', Pv]; rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ Real.div_rpow (hy' j).le (hv j).le _
    rw [h1, h2, div_mul_div_comm]
  have hrhs : ∑ p : ι × κ, (P p.1 p.2 / R) * ((x' p.1 / u p.1) * (y' p.2 / v p.2)) =
      (∑ i, ∑ j, A i j * x' i * y' j) / R := by
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hP_eq i j]; field_simp [(hu i).ne', (hv j).ne', hR.ne']
  rw [hlhs, hrhs] at hamgm
  have hmain := (div_le_div_iff₀ (mul_pos hPu hPv) hR).mp hamgm
  rw [capacity_apply, capacity_apply, hnum_uv]
  change R / (Pu * Pv) ≤ (∑ i, ∑ j, A i j * x' i * y' j) / (Px' * Py')
  rw [div_le_div_iff₀ (mul_pos hPu hPv) (mul_pos hPx' hPy')]
  linarith

/-- Approximate `(r, c)`-scalability is equivalent to a uniform positive lower bound on
`capacity A r c`. -/
theorem approxScalable_iff_exists_pos_lower_bound_capacity [Nonempty ι]
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hRC : ∑ i, r i = ∑ j, c j) :
    ApproxScalable A r c ↔ ∃ δ > 0, ∀ (x : ι → ℝ) (y : κ → ℝ),
      (∀ i, 0 < x i) → (∀ j, 0 < y j) → δ ≤ capacity A r c x y := by
  let R : ℝ := ∑ i, r i
  have hR : 0 < R := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  constructor
  · intro happrox
    obtain ⟨M, hM⟩ := (approxScalable_iff_nonempty_inter hA).mp happrox
    obtain ⟨⟨hM0, hMK⟩, hMm⟩ := mem_rowMarginSlice_inter_colMarginSlice_iff.mp hM
    have hMm' := (hasMarginals_def _ _ _).1 hMm
    let K : ℝ := 1 + ∑ p : ι × κ, if A p.1 p.2 = 0 then 0 else M p.1 p.2 / A p.1 p.2
    have hK_pos : 0 < K := by
      have hsum_nn : 0 ≤ ∑ p : ι × κ, if A p.1 p.2 = 0 then 0 else M p.1 p.2 / A p.1 p.2 :=
        Finset.sum_nonneg fun p _ ↦ by
          split_ifs <;> [exact le_rfl; exact div_nonneg (hM0 p.1 p.2) (hA p.1 p.2)]
      linarith
    have hMK_le : ∀ i j, M i j ≤ K * A i j := fun i j ↦ by
      by_cases h0 : A i j = 0
      · rw [hMK i j h0, h0, mul_zero]
      · have hterm_le : M i j / A i j ≤ K := by
          have hsingle := Finset.single_le_sum
            (f := fun p : ι × κ ↦ if A p.1 p.2 = 0 then 0 else M p.1 p.2 / A p.1 p.2)
            (fun p _ ↦ by split_ifs <;> [exact le_rfl; exact div_nonneg (hM0 p.1 p.2) (hA p.1 p.2)])
            (Finset.mem_univ (i, j))
          simp only [h0, ↓reduceIte] at hsingle; dsimp only [K]; linarith
        exact (div_le_iff₀ ((hA i j).lt_of_ne' h0)).mp hterm_le
    refine ⟨R / K, div_pos hR hK_pos, fun x y hx hy ↦ ?_⟩
    have hw_sum : ∑ p : ι × κ, M p.1 p.2 / R = 1 := by
      rw [← Finset.sum_div, Fintype.sum_prod_type]
      have hMsum : ∑ i, ∑ j, M i j = R := Finset.sum_congr rfl fun i _ ↦ hMm'.1 i
      rw [hMsum, div_self hR.ne']
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun p : ι × κ ↦ M p.1 p.2 / R) (fun p : ι × κ ↦ x p.1 * y p.2)
      (fun p _ ↦ div_nonneg (hM0 p.1 p.2) hR.le) hw_sum
      (fun p _ ↦ mul_nonneg (hx p.1).le (hy p.2).le)
    let Px : ℝ := ∏ i, (x i) ^ (r i / R)
    let Py : ℝ := ∏ j, (y j) ^ (c j / ∑ j', c j')
    have hPx : 0 < Px := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) _
    have hPy : 0 < Py := Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hy j) _
    have hlhs : ∏ p : ι × κ, (x p.1 * y p.2) ^ (M p.1 p.2 / R) = Px * Py :=
      prod_rpow_hasMarginals hMm hRC hx hy
    have hrhs : ∑ p : ι × κ, (M p.1 p.2 / R) * (x p.1 * y p.2) ≤
        (K / R) * ∑ i, ∑ j, A i j * x i * y j := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hle := mul_le_mul_of_nonneg_right (hMK_le i j) (mul_nonneg (hx i).le (hy j).le)
      calc
        M i j / R * (x i * y j) = M i j * (x i * y j) / R := by ring
        _ ≤ K * A i j * (x i * y j) / R := div_le_div_of_nonneg_right hle hR.le
        _ = K / R * (A i j * x i * y j) := by ring
    rw [hlhs] at hamgm
    have hprod_le := hamgm.trans hrhs
    rw [capacity_apply]
    change R / K ≤ (∑ i, ∑ j, A i j * x i * y j) / (Px * Py)
    rw [div_le_div_iff₀ hK_pos (mul_pos hPx hPy)]
    have hmul := mul_le_mul_of_nonneg_left hprod_le hR.le
    have heq1 : R * ((K / R) * ∑ i, ∑ j, A i j * x i * y j) =
        K * ∑ i, ∑ j, A i j * x i * y j := by field_simp [hR.ne']
    linarith
  · rintro ⟨δ, hδ, hbound⟩
    by_contra hnot
    have hns := (rothblum_schneider_approx hA hr hc).not.mp hnot
    push Not at hns
    obtain ⟨X, Y, hXY, hlt⟩ := hns hRC
    let excess : ℝ := ∑ i ∈ X, r i + ∑ j ∈ Y, c j - ∑ j, c j
    have hexcess : 0 < excess := sub_pos.mpr hlt
    let M : ℝ := ∑ i, ∑ j, A i j
    have hM_pos : 0 < M := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact lt_of_lt_of_le (hA_row i₀) (Finset.single_le_sum
        (fun i _ ↦ (hA_row i).le) (Finset.mem_univ i₀))
    let t : ℝ := max 0 ((∑ j, c j) / excess * Real.log (2 * M / δ))
    have ht_nn : 0 ≤ t := le_max_left _ _
    have ht_ge : (∑ j, c j) / excess * Real.log (2 * M / δ) ≤ t := le_max_right _ _
    let x : ι → ℝ := fun i ↦ by classical exact if i ∈ X then Real.exp t else 1
    let y : κ → ℝ := fun j ↦ by classical exact if j ∈ Y then Real.exp t else 1
    have hx : ∀ i, 0 < x i := fun i ↦ by
      classical dsimp only [x]; split_ifs <;> [exact Real.exp_pos t; exact zero_lt_one]
    have hy : ∀ j, 0 < y j := fun j ↦ by
      classical dsimp only [y]; split_ifs <;> [exact Real.exp_pos t; exact zero_lt_one]
    have hnum_le : ∑ i, ∑ j, A i j * x i * y j ≤ M * Real.exp t := by
      classical
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [x, y]
      have h1_le : 1 ≤ Real.exp t := Real.one_le_exp ht_nn
      by_cases hi : i ∈ X <;> by_cases hj : j ∈ Y
      · have h0 : A i j = 0 := isSupportStable_iff.mp hXY i hi j hj
        simp [h0]
      · simp only [hi, hj, ↓reduceIte, mul_one]; exact le_rfl
      · simp only [hi, hj, ↓reduceIte, mul_one]; exact le_rfl
      · simp only [hi, hj, ↓reduceIte, mul_one]; exact le_mul_of_one_le_right (hA i j) h1_le
    have hdenom_x : ∏ i, (x i) ^ (r i / R) = Real.exp (t * (∑ i ∈ X, r i) / R) := by
      classical
      have hterm : ∀ i, (x i) ^ (r i / R) =
          Real.exp (if i ∈ X then t * (r i / R) else 0) := fun i ↦ by
        dsimp only [x]; split_ifs
        · exact (Real.exp_mul t (r i / R)).symm
        · rw [Real.one_rpow, Real.exp_zero]
      simp_rw [hterm, ← Real.exp_sum, Finset.sum_ite_mem, Finset.univ_inter]
      congr 1; rw [← Finset.mul_sum, ← Finset.sum_div]; ring
    have hdenom_y : ∏ j, (y j) ^ (c j / ∑ j', c j') =
        Real.exp (t * (∑ j ∈ Y, c j) / ∑ j', c j') := by
      classical
      have hterm : ∀ j, (y j) ^ (c j / ∑ j', c j') =
          Real.exp (if j ∈ Y then t * (c j / ∑ j', c j') else 0) := fun j ↦ by
        dsimp only [y]; split_ifs
        · exact (Real.exp_mul t (c j / ∑ j', c j')).symm
        · rw [Real.one_rpow, Real.exp_zero]
      simp_rw [hterm, ← Real.exp_sum, Finset.sum_ite_mem, Finset.univ_inter]
      congr 1; rw [← Finset.mul_sum, ← Finset.sum_div]; ring
    have hC : 0 < ∑ j, c j := hRC ▸ hR
    have hcap_le : capacity A r c x y ≤ M * Real.exp (-t * (excess / ∑ j, c j)) := by
      rw [capacity_apply, hdenom_x, hdenom_y, ← Real.exp_add]
      have hdenom_eq : t * (∑ i ∈ X, r i) / R + t * (∑ j ∈ Y, c j) / ∑ j', c j' =
          t * (∑ i ∈ X, r i + ∑ j ∈ Y, c j) / ∑ j, c j := by
        dsimp only [R]; rw [hRC]; ring
      have hexp_eq : Real.exp t / Real.exp (t * (∑ i ∈ X, r i + ∑ j ∈ Y, c j) / ∑ j, c j) =
          Real.exp (-t * (excess / ∑ j, c j)) := by
        rw [← Real.exp_sub]; congr 1; dsimp only [excess]
        field_simp [hC.ne']; ring
      rw [hdenom_eq]
      calc
        (∑ i, ∑ j, A i j * x i * y j) /
            Real.exp (t * (∑ i ∈ X, r i + ∑ j ∈ Y, c j) / ∑ j, c j)
            ≤ (M * Real.exp t) / Real.exp (t * (∑ i ∈ X, r i + ∑ j ∈ Y, c j) / ∑ j, c j) :=
              div_le_div_of_nonneg_right hnum_le (Real.exp_pos _).le
        _ = M * (Real.exp t / Real.exp (t * (∑ i ∈ X, r i + ∑ j ∈ Y, c j) / ∑ j, c j)) := by ring
        _ = M * Real.exp (-t * (excess / ∑ j, c j)) := by rw [hexp_eq]
    have harg : -t * (excess / ∑ j, c j) ≤ Real.log (δ / (2 * M)) := by
      have hmul := mul_le_mul_of_nonneg_right ht_ge (div_pos hexcess hC).le
      have heq_cancel : (∑ j, c j) / excess * Real.log (2 * M / δ) * (excess / ∑ j, c j) =
          Real.log (2 * M / δ) := by field_simp [hC.ne', hexcess.ne']
      rw [heq_cancel] at hmul
      rw [← inv_div (2 * M) δ, Real.log_inv]; linarith
    have hexp_le : Real.exp (-t * (excess / ∑ j, c j)) ≤ δ / (2 * M) :=
      (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log (div_pos hδ (by linarith)))
    have hfinal : capacity A r c x y ≤ δ / 2 := by
      calc
        capacity A r c x y ≤ M * Real.exp (-t * (excess / ∑ j, c j)) := hcap_le
        _ ≤ M * (δ / (2 * M)) := mul_le_mul_of_nonneg_left hexp_le hM_pos.le
        _ = δ / 2 := by field_simp [hM_pos.ne']
    linarith [hbound x y hx hy]

/-- **Theorem 2.3(2)**:
`A` is approximately `(r, c)`-scalable iff `0 < inf_{x, y > 0} κ(x, y)`. -/
theorem approxScalable_iff_pos_inf_capacity [Nonempty ι] {A : Matrix ι κ ℝ}
    {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hRC : ∑ i, r i = ∑ j, c j) :
    ApproxScalable A r c ↔
      0 < sInf {v : ℝ | ∃ (x : ι → ℝ) (y : κ → ℝ),
        (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧ v = capacity A r c x y} := by
  let S : Set ℝ := {v : ℝ | ∃ (x : ι → ℝ) (y : κ → ℝ),
    (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧ v = capacity A r c x y}
  have hS_ne : S.Nonempty := ⟨capacity A r c (fun _ ↦ 1) (fun _ ↦ 1),
    ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, rfl⟩⟩
  have hS_bdd : BddBelow S := ⟨0, by
    rintro v ⟨x, y, hx, hy, rfl⟩; exact (capacity_pos r c hA hA_row hx hy).le⟩
  rw [approxScalable_iff_exists_pos_lower_bound_capacity hA hA_row hr hc hRC]
  constructor
  · rintro ⟨δ, hδ, hbound⟩
    refine lt_of_lt_of_le hδ (le_csInf hS_ne ?_)
    rintro v ⟨x, y, hx, hy, rfl⟩; exact hbound x y hx hy
  · intro hinf
    exact ⟨sInf S, hinf, fun x y hx hy ↦ csInf_le hS_bdd ⟨x, y, hx, hy, rfl⟩⟩

end ScalabilityCharacterization

/-! ### Unconstrained geometric programming and unboundedness certificates (Lemma 2.5) -/

section UnconstrainedGeometricProgram

/-- Objective `f(ξ) = log ∑ k, q_k exp(ω_k ⬝ᵥ ξ)` of an unconstrained geometric program. -/
noncomputable def unconstrainedGP {α d : Type*} [Fintype α] [Fintype d]
    (q : α → ℝ) (ω : α → d → ℝ) (ξ : d → ℝ) : ℝ :=
  Real.log (∑ k, q k * Real.exp (ω k ⬝ᵥ ξ))

/-- Unapplied definitional equality for `unconstrainedGP`. -/
theorem unconstrainedGP_def {α d : Type*} [Fintype α] [Fintype d]
    (q : α → ℝ) (ω : α → d → ℝ) :
    unconstrainedGP q ω = fun ξ ↦ Real.log (∑ k, q k * Real.exp (ω k ⬝ᵥ ξ)) := by rfl

/-- Pointwise evaluation of `unconstrainedGP`. -/
@[simp] theorem unconstrainedGP_apply {α d : Type*} [Fintype α] [Fintype d]
    (q : α → ℝ) (ω : α → d → ℝ) (ξ : d → ℝ) :
    unconstrainedGP q ω ξ = Real.log (∑ k, q k * Real.exp (ω k ⬝ᵥ ξ)) := by rfl

/-- Bridge between `unconstrainedGP` and canonical `Optimization.Posynomial.eval` on
`Optimization.coordExp ξ`. -/
theorem unconstrainedGP_eq_log_posynomial_eval {α d : Type*} [Fintype α] [Fintype d]
    {q : α → ℝ} (hq : ∀ k, 0 < q k) (ω : α → d → ℝ) (ξ : d → ℝ) :
    unconstrainedGP q ω ξ =
      Real.log ((Optimization.Posynomial.mk (fun k ↦ ⟨q k, hq k, ω k⟩)).eval
        (Optimization.coordExp ξ)) := by
  rw [unconstrainedGP_apply, Optimization.Posynomial.eval_coordExp]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.exp_add, Real.exp_log (hq k), mul_comm]

/-- Global convexity of `unconstrainedGP q ω` when `α` is nonempty and `∀ k, 0 < q k`. -/
theorem convexOn_univ_unconstrainedGP {α d : Type*} [Fintype α] [Fintype d] [Nonempty α]
    {q : α → ℝ} (hq : ∀ k, 0 < q k) (ω : α → d → ℝ) :
    ConvexOn ℝ Set.univ (unconstrainedGP q ω) := by
  have heq : unconstrainedGP q ω = fun ξ ↦
      Real.log ((Optimization.Posynomial.mk (fun k ↦ ⟨q k, hq k, ω k⟩)).eval
        (Optimization.coordExp ξ)) :=
    funext (unconstrainedGP_eq_log_posynomial_eval hq ω)
  rw [heq]; exact Optimization.Posynomial.convexOn_univ_log_eval_coordExp _

/-- Finset of positive matrix entries `{(i, j) | 0 < A_{ij}}`. -/
noncomputable def posSupport {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : Finset (ι × κ) :=
  @Finset.filter (ι × κ) (fun p ↦ 0 < A p.1 p.2) (Classical.decPred _) Finset.univ

/-- Definitional equality for `posSupport`. -/
theorem posSupport_def {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    posSupport A =
      @Finset.filter (ι × κ) (fun p ↦ 0 < A p.1 p.2) (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `posSupport`. -/
@[simp] theorem mem_posSupport_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {p : ι × κ} : p ∈ posSupport A ↔ 0 < A p.1 p.2 := by
  classical simp only [posSupport_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exponent family `ω_{ij} = (e_i, e_j) - (r / R, c / C)` indexed by `posSupport A` in
Eq. . -/
noncomputable def gpExponents {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (p : posSupport A) : ι ⊕ κ → ℝ :=
  Sum.elim
    (fun i ↦ (@ite ℝ (i = p.1.1) (Classical.propDecidable _) 1 0) - r i / ∑ i', r i')
    (fun j ↦ (@ite ℝ (j = p.1.2) (Classical.propDecidable _) 1 0) - c j / ∑ j', c j')

/-- Unapplied definitional equality for `gpExponents`. -/
theorem gpExponents_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (p : posSupport A) :
    gpExponents A r c p = Sum.elim
      (fun i ↦ (@ite ℝ (i = p.1.1) (Classical.propDecidable _) 1 0) - r i / ∑ i', r i')
      (fun j ↦ (@ite ℝ (j = p.1.2) (Classical.propDecidable _) 1 0) - c j / ∑ j', c j') := by rfl

/-- Evaluation of `gpExponents` dot product against `Sum.elim ξ η`. -/
@[simp] theorem gpExponents_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (p : posSupport A)
    (ξ : ι → ℝ) (η : κ → ℝ) :
    gpExponents A r c p ⬝ᵥ Sum.elim ξ η =
      ξ p.1.1 + η p.1.2 - (∑ i, (r i / ∑ i', r i') * ξ i + ∑ j, (c j / ∑ j', c j') * η j) := by
  classical
  simp only [gpExponents, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hL : ∑ i, ((@ite ℝ (i = p.1.1) (Classical.propDecidable _) 1 0) - r i / ∑ i', r i') * ξ i =
      ξ p.1.1 - ∑ i, (r i / ∑ i', r i') * ξ i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hR : ∑ j, ((@ite ℝ (j = p.1.2) (Classical.propDecidable _) 1 0) - c j / ∑ j', c j') * η j =
      η p.1.2 - ∑ j, (c j / ∑ j', c j') * η j := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [hL, hR]; ring

/-- Log-capacity in exponential coordinates `x = exp ξ`, `y = exp η`
(Eq. ). -/
theorem log_capacity_coordExp_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} (r : ι → ℝ) (c : κ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hA_pos : ∃ i j, 0 < A i j) (ξ : ι → ℝ) (η : κ → ℝ) :
    Real.log (capacity A r c (Optimization.coordExp ξ) (Optimization.coordExp η)) =
      Real.log (∑ i, ∑ j, A i j * Real.exp (ξ i + η j)) -
        (∑ i, (r i / ∑ i', r i') * ξ i + ∑ j, (c j / ∑ j', c j') * η j) := by
  have hx := Optimization.coordExp_mem_positiveOrthant ξ
  have hy := Optimization.coordExp_mem_positiveOrthant η
  have hnum_eq : ∑ i, ∑ j, A i j * Optimization.coordExp ξ i * Optimization.coordExp η j =
      ∑ i, ∑ j, A i j * Real.exp (ξ i + η j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Optimization.coordExp_apply, Optimization.coordExp_apply, Real.exp_add]; ring
  have hnum_pos : 0 < ∑ i, ∑ j, A i j * Real.exp (ξ i + η j) := by
    rw [← hnum_eq]; exact sum_sum_scaleMatrix_pos_of_exists hA hA_pos hx hy
  have hpx : ∏ i, (Optimization.coordExp ξ i) ^ (r i / ∑ i', r i') =
      Real.exp (∑ i, (r i / ∑ i', r i') * ξ i) := by
    rw [Real.exp_sum]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Optimization.coordExp_apply, ← Real.exp_mul, mul_comm]
  have hpy : ∏ j, (Optimization.coordExp η j) ^ (c j / ∑ j', c j') =
      Real.exp (∑ j, (c j / ∑ j', c j') * η j) := by
    rw [Real.exp_sum]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Optimization.coordExp_apply, ← Real.exp_mul, mul_comm]
  rw [capacity_apply, hnum_eq, hpx, hpy, ← Real.exp_add,
    Real.log_div hnum_pos.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- Exact equality between `Real.log (capacity A r c (coordExp ξ) (coordExp η))` and
`unconstrainedGP` over `posSupport A` (Eq. ). -/
theorem log_capacity_coordExp_eq_unconstrainedGP {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} (r : ι → ℝ) (c : κ → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hA_pos : ∃ i j, 0 < A i j) (ξ : ι → ℝ) (η : κ → ℝ) :
    Real.log (capacity A r c (Optimization.coordExp ξ) (Optimization.coordExp η)) =
      unconstrainedGP (fun p : posSupport A ↦ A p.1.1 p.1.2) (gpExponents A r c)
        (Sum.elim ξ η) := by
  rw [log_capacity_coordExp_eq r c hA hA_pos ξ η, unconstrainedGP_apply]
  let L : ℝ := ∑ i, (r i / ∑ i', r i') * ξ i + ∑ j, (c j / ∑ j', c j') * η j
  have hsum_filt : ∑ p : posSupport A, A p.1.1 p.1.2 * Real.exp (ξ p.1.1 + η p.1.2) =
      ∑ i, ∑ j, A i j * Real.exp (ξ i + η j) := by
    have hprod : ∑ p : ι × κ, A p.1 p.2 * Real.exp (ξ p.1 + η p.2) =
        ∑ i, ∑ j, A i j * Real.exp (ξ i + η j) := Fintype.sum_prod_type _
    rw [Finset.sum_coe_sort (posSupport A) (fun p ↦ A p.1 p.2 * Real.exp (ξ p.1 + η p.2)),
      ← hprod]
    refine Finset.sum_subset (Finset.subset_univ (posSupport A)) fun p _ hp ↦ ?_
    rw [mem_posSupport_iff, not_lt] at hp
    simp [le_antisymm hp (hA p.1 p.2)]
  have hsum_gp : ∑ p : posSupport A,
      A p.1.1 p.1.2 * Real.exp (gpExponents A r c p ⬝ᵥ Sum.elim ξ η) =
      (∑ i, ∑ j, A i j * Real.exp (ξ i + η j)) * Real.exp (-L) := by
    rw [← hsum_filt, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [gpExponents_dotProduct]
    change A p.1.1 p.1.2 * Real.exp (ξ p.1.1 + η p.1.2 - L) =
      A p.1.1 p.1.2 * Real.exp (ξ p.1.1 + η p.1.2) * Real.exp (-L)
    rw [sub_eq_add_neg, Real.exp_add]; ring
  have hnum_pos : 0 < ∑ i, ∑ j, A i j * Real.exp (ξ i + η j) := by
    rw [← hsum_filt]
    obtain ⟨i₀, j₀, h0⟩ := hA_pos
    have : Nonempty (posSupport A) := ⟨⟨(i₀, j₀), mem_posSupport_iff.mpr h0⟩⟩
    exact Finset.sum_pos (fun p _ ↦ mul_pos (mem_posSupport_iff.mp p.2) (Real.exp_pos _))
      Finset.univ_nonempty
  rw [hsum_gp, Real.log_mul hnum_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

/-- Strict-inequality certificate for `unconstrainedGP` holding for any nonempty `α`:
if `unconstrainedGP q ω ξ < Real.log q_min` with `0 < q_min ≤ q k`, then `ω k ⬝ᵥ ξ < 0` for all
`k`. -/
theorem unconstrainedGP_cert_of_lt_log_min {α d : Type*} [Fintype α] [Fintype d]
    {q : α → ℝ} (hq : ∀ k, 0 < q k) {q_min : ℝ} (hq_min_pos : 0 < q_min)
    (hq_min : ∀ k, q_min ≤ q k) (ω : α → d → ℝ) (ξ : d → ℝ)
    (h : unconstrainedGP q ω ξ < Real.log q_min) : ∀ k, ω k ⬝ᵥ ξ < 0 := by
  intro k'; by_contra! hk'
  have hterm_ge : q_min ≤ q k' * Real.exp (ω k' ⬝ᵥ ξ) :=
    (hq_min k').trans (le_mul_of_one_le_right (hq k').le (Real.one_le_exp hk'))
  have hsum_ge : q_min ≤ ∑ k, q k * Real.exp (ω k ⬝ᵥ ξ) :=
    hterm_ge.trans (Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (hq k).le (Real.exp_pos (ω k ⬝ᵥ ξ)).le) (Finset.mem_univ k'))
  exact h.not_ge (unconstrainedGP_apply q ω ξ ▸ Real.log_le_log hq_min_pos hsum_ge)

/-- **Lemma 2.5(2)**:
when `2 ≤ Fintype.card α` and `0 < q_min ≤ q k`, `unconstrainedGP q ω ξ ≤ Real.log q_min`
implies `ω k ⬝ᵥ ξ < 0` for every `k`. -/
theorem unconstrainedGP_cert_of_le_log_min {α d : Type*} [Fintype α] [Fintype d]
    (hcard : 2 ≤ Fintype.card α) {q : α → ℝ} (hq : ∀ k, 0 < q k) {q_min : ℝ}
    (hq_min_pos : 0 < q_min) (hq_min : ∀ k, q_min ≤ q k) (ω : α → d → ℝ) (ξ : d → ℝ)
    (h : unconstrainedGP q ω ξ ≤ Real.log q_min) : ∀ k, ω k ⬝ᵥ ξ < 0 := by
  classical
  intro k'; by_contra! hk'
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le one_lt_two hcard)
  obtain ⟨k'', hk''_ne⟩ := exists_ne k'
  have hterm1 : q_min ≤ q k' * Real.exp (ω k' ⬝ᵥ ξ) :=
    (hq_min k').trans (le_mul_of_one_le_right (hq k').le (Real.one_le_exp hk'))
  have hterm2 : 0 < q k'' * Real.exp (ω k'' ⬝ᵥ ξ) := mul_pos (hq k'') (Real.exp_pos _)
  have hpair : q k' * Real.exp (ω k' ⬝ᵥ ξ) + q k'' * Real.exp (ω k'' ⬝ᵥ ξ) ≤
      ∑ k, q k * Real.exp (ω k ⬝ᵥ ξ) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({k', k''} : Finset α))
      (fun k _ _ ↦ mul_nonneg (hq k).le (Real.exp_pos (ω k ⬝ᵥ ξ)).le)
    rwa [Finset.sum_pair hk''_ne.symm] at hle
  have hlt : q_min < ∑ k, q k * Real.exp (ω k ⬝ᵥ ξ) := by linarith
  exact h.not_gt (unconstrainedGP_apply q ω ξ ▸ Real.log_lt_log hq_min_pos hlt)

/-- Unboundedness below of `unconstrainedGP` for any nonempty index type `α`. -/
theorem unconstrainedGP_unbounded_below_iff_of_nonempty {α d : Type*} [Fintype α] [Fintype d]
    [Nonempty α] {q : α → ℝ} (hq : ∀ k, 0 < q k) (ω : α → d → ℝ) :
    (∀ B : ℝ, ∃ ξ, unconstrainedGP q ω ξ < B) ↔ ∃ ξ, ∀ k, ω k ⬝ᵥ ξ < 0 := by
  constructor
  · intro hunbdd
    let q_min : ℝ := Finset.univ.inf' Finset.univ_nonempty q
    obtain ⟨ξ, hξ⟩ := hunbdd (Real.log q_min)
    exact ⟨ξ, unconstrainedGP_cert_of_lt_log_min hq ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hq k)
      (fun k ↦ Finset.inf'_le q (Finset.mem_univ k)) ω ξ hξ⟩
  · rintro ⟨ξ, hξ⟩ B
    let M : ℝ := ∑ k, q k
    have hM_pos : 0 < M := Finset.sum_pos (fun k _ ↦ hq k) Finset.univ_nonempty
    let ε : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ ω k ⬝ᵥ ξ
    have hε_neg : ε < 0 := (Finset.sup'_lt_iff _).mpr fun k _ ↦ hξ k
    have hle_ε : ∀ k, ω k ⬝ᵥ ξ ≤ ε := fun k ↦ Finset.le_sup' (fun k ↦ ω k ⬝ᵥ ξ) (Finset.mem_univ k)
    let t : ℝ := max 0 ((B - Real.log M - 1) / ε)
    refine ⟨t • ξ, ?_⟩
    have hsum_le : ∑ k, q k * Real.exp (ω k ⬝ᵥ (t • ξ)) ≤ M * Real.exp (t * ε) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hle_ε k) (le_max_left _ _))) (hq k).le
    have hsum_pos : 0 < ∑ k, q k * Real.exp (ω k ⬝ᵥ (t • ξ)) :=
      Finset.sum_pos (fun k _ ↦ mul_pos (hq k) (Real.exp_pos _)) Finset.univ_nonempty
    have hlog_le : unconstrainedGP q ω (t • ξ) ≤ Real.log M + t * ε := by
      rw [unconstrainedGP_apply]
      calc
        Real.log (∑ k, q k * Real.exp (ω k ⬝ᵥ (t • ξ)))
            ≤ Real.log (M * Real.exp (t * ε)) := Real.log_le_log hsum_pos hsum_le
        _ = Real.log M + t * ε := by
          rw [Real.log_mul hM_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hmul_ε : t * ε ≤ B - Real.log M - 1 := by
      have h1 := mul_le_mul_of_nonpos_right (le_max_right 0 ((B - Real.log M - 1) / ε)) hε_neg.le
      rwa [div_mul_cancel₀ _ hε_neg.ne] at h1
    linarith

/-- **Lemma 2.5(1)**:
`unconstrainedGP q ω` is unbounded below iff there exists `ξ` with `ω k ⬝ᵥ ξ < 0` for all `k`. -/
theorem unconstrainedGP_unbounded_below_iff {α d : Type*} [Fintype α] [Fintype d]
    (hcard : 2 ≤ Fintype.card α) {q : α → ℝ} (hq : ∀ k, 0 < q k) (ω : α → d → ℝ) :
    (∀ B : ℝ, ∃ ξ, unconstrainedGP q ω ξ < B) ↔ ∃ ξ, ∀ k, ω k ⬝ᵥ ξ < 0 := by
  have : Nonempty α := Fintype.card_pos_iff.mp (lt_of_lt_of_le two_pos hcard)
  exact unconstrainedGP_unbounded_below_iff_of_nonempty hq ω

end UnconstrainedGeometricProgram

/-! ### Support bounds, matrix extrema, and Corollary 2.6 -/

section SupportBoundsAndCertificate

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Number of strictly positive entries of `A`. -/
noncomputable def supportCard (A : Matrix ι κ ℝ) : ℕ := (posSupport A).card

/-- Definitional equality for `supportCard`. -/
theorem supportCard_def (A : Matrix ι κ ℝ) : supportCard A = (posSupport A).card := by rfl

/-- `Fintype.card` of the subtype `posSupport A` equals `supportCard A`. -/
theorem card_posSupport_eq_supportCard (A : Matrix ι κ ℝ) :
    Fintype.card (posSupport A) = supportCard A := by
  rw [Fintype.card_coe, supportCard_def]

/-- Positivity of `supportCard A` when `A` has a positive row sum on a nonempty row type. -/
theorem supportCard_pos [Nonempty ι] {A : Matrix ι κ ℝ} (hA_row : ∀ i, 0 < ∑ j, A i j) :
    0 < supportCard A := by
  obtain ⟨i₀, j₀, hj₀⟩ := exists_pos_entry_of_row_pos hA_row
  rw [supportCard_def]
  exact Finset.card_pos.mpr ⟨(i₀, j₀), mem_posSupport_iff.mpr hj₀⟩

/-- If `A` has positive row sums and `2 ≤ Fintype.card ι`, then `2 ≤ supportCard A`. -/
theorem two_le_supportCard_of_row_pos {A : Matrix ι κ ℝ} (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hcard : 2 ≤ Fintype.card ι) : 2 ≤ supportCard A := by
  have hex : ∀ i : ι, ∃ j : κ, 0 < A i j := fun i ↦ by
    by_contra! h; exact (hA_row i).not_ge (Finset.sum_nonpos fun j _ ↦ h j)
  choose jOf hjOf using hex
  let f : ι ↪ posSupport A :=
    ⟨fun i ↦ ⟨(i, jOf i), mem_posSupport_iff.mpr (hjOf i)⟩, fun _ _ h ↦
      congrArg (fun p : posSupport A ↦ p.1.1) h⟩
  exact hcard.trans ((Fintype.card_le_of_injective f f.injective).trans_eq
    (card_posSupport_eq_supportCard A))

/-- If `A` has positive column sums and `2 ≤ Fintype.card κ`, then `2 ≤ supportCard A`. -/
theorem two_le_supportCard_of_col_pos {A : Matrix ι κ ℝ} (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hcard : 2 ≤ Fintype.card κ) : 2 ≤ supportCard A := by
  have hex : ∀ j : κ, ∃ i : ι, 0 < A i j := fun j ↦ by
    by_contra! h; exact (hA_col j).not_ge (Finset.sum_nonpos fun i _ ↦ h i)
  choose iOf hiOf using hex
  let f : κ ↪ posSupport A :=
    ⟨fun j ↦ ⟨(iOf j, j), mem_posSupport_iff.mpr (hiOf j)⟩, fun _ _ h ↦
      congrArg (fun p : posSupport A ↦ p.1.2) h⟩
  exact hcard.trans ((Fintype.card_le_of_injective f f.injective).trans_eq
    (card_posSupport_eq_supportCard A))

/-- Minimum of strictly positive entries of `A` (`0` if `A` has no positive entry). -/
noncomputable def matrixPosMin (A : Matrix ι κ ℝ) : ℝ :=
  if h : (posSupport A).Nonempty then (posSupport A).inf' h fun p ↦ A p.1 p.2 else 0

/-- Definitional equality for `matrixPosMin`. -/
theorem matrixPosMin_def (A : Matrix ι κ ℝ) : matrixPosMin A =
    if h : (posSupport A).Nonempty then (posSupport A).inf' h fun p ↦ A p.1 p.2 else 0 := by rfl

/-- Positivity of `matrixPosMin A` whenever `A` has at least one positive entry. -/
theorem matrixPosMin_pos {A : Matrix ι κ ℝ} (hpos : ∃ i j, 0 < A i j) : 0 < matrixPosMin A := by
  obtain ⟨i₀, j₀, h0⟩ := hpos
  have hne : (posSupport A).Nonempty := ⟨(i₀, j₀), mem_posSupport_iff.mpr h0⟩
  rw [matrixPosMin_def, dite_eq_left hne, Finset.lt_inf'_iff]
  intro p hp; exact mem_posSupport_iff.mp hp

/-- Every positive entry of `A` is at least `matrixPosMin A`. -/
theorem matrixPosMin_le {A : Matrix ι κ ℝ} {i : ι} {j : κ} (h0 : 0 < A i j) :
    matrixPosMin A ≤ A i j := by
  have hmem : (i, j) ∈ posSupport A := mem_posSupport_iff.mpr h0
  have hne : (posSupport A).Nonempty := ⟨(i, j), hmem⟩
  rw [matrixPosMin_def, dite_eq_left hne]
  exact Finset.inf'_le (fun p : ι × κ ↦ A p.1 p.2) hmem

/-- Attainment of `matrixPosMin A` at some positive entry of `A`. -/
theorem exists_eq_matrixPosMin {A : Matrix ι κ ℝ} (hpos : ∃ i j, 0 < A i j) :
    ∃ i j, 0 < A i j ∧ A i j = matrixPosMin A := by
  obtain ⟨i₀, j₀, h0⟩ := hpos
  have hne : (posSupport A).Nonempty := ⟨(i₀, j₀), mem_posSupport_iff.mpr h0⟩
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_inf' hne (fun p : ι × κ ↦ A p.1 p.2)
  exact ⟨p.1, p.2, mem_posSupport_iff.mp hp, by rw [matrixPosMin_def, dite_eq_left hne, heq]⟩

/-- Maximum entry of `A` (`0` if `ι × κ` is empty). -/
noncomputable def matrixMax (A : Matrix ι κ ℝ) : ℝ :=
  if h : (Finset.univ : Finset (ι × κ)).Nonempty then
    Finset.univ.sup' h fun p : ι × κ ↦ A p.1 p.2
  else 0

/-- Definitional equality for `matrixMax`. -/
theorem matrixMax_def (A : Matrix ι κ ℝ) : matrixMax A =
    if h : (Finset.univ : Finset (ι × κ)).Nonempty then
      Finset.univ.sup' h fun p : ι × κ ↦ A p.1 p.2
    else 0 := by rfl

/-- Every entry of `A` is at most `matrixMax A`. -/
theorem le_matrixMax (A : Matrix ι κ ℝ) (i : ι) (j : κ) : A i j ≤ matrixMax A := by
  have hne : (Finset.univ : Finset (ι × κ)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
  rw [matrixMax_def, dite_eq_left hne]
  exact Finset.le_sup' (fun p : ι × κ ↦ A p.1 p.2) (Finset.mem_univ (i, j))

/-- Positivity of `matrixMax A` when `A` has a positive entry. -/
theorem matrixMax_pos {A : Matrix ι κ ℝ} (hpos : ∃ i j, 0 < A i j) : 0 < matrixMax A := by
  obtain ⟨i, j, h0⟩ := hpos; exact lt_of_lt_of_le h0 (le_matrixMax A i j)

/-- Attainment of `matrixMax A` on nonempty matrices. -/
theorem exists_eq_matrixMax [Nonempty ι] [Nonempty κ] (A : Matrix ι κ ℝ) :
    ∃ i j, A i j = matrixMax A := by
  have hne : (Finset.univ : Finset (ι × κ)).Nonempty := Finset.univ_nonempty
  obtain ⟨p, _, heq⟩ := Finset.exists_mem_eq_sup' hne (fun p : ι × κ ↦ A p.1 p.2)
  exact ⟨p.1, p.2, by rw [matrixMax_def, dite_eq_left hne, heq]⟩

/-- Total entry sum bound `∑ i, ∑ j, A_{ij} ≤ supportCard A * matrixMax A` for `A ≥ 0`. -/
theorem sum_sum_le_supportCard_mul_matrixMax {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∑ i, ∑ j, A i j ≤ (supportCard A : ℝ) * matrixMax A := by
  have hsplit : ∑ i, ∑ j, A i j = ∑ p ∈ posSupport A, A p.1 p.2 := by
    have hprod : ∑ p : ι × κ, A p.1 p.2 = ∑ i, ∑ j, A i j := Fintype.sum_prod_type _
    rw [← hprod]; symm
    refine Finset.sum_subset (Finset.subset_univ (posSupport A)) fun p _ hp ↦ ?_
    rw [mem_posSupport_iff, not_lt] at hp; exact le_antisymm hp (hA p.1 p.2)
  rw [hsplit, supportCard_def]
  calc
    ∑ p ∈ posSupport A, A p.1 p.2 ≤ ∑ _ ∈ posSupport A, matrixMax A :=
      Finset.sum_le_sum fun p _ ↦ le_matrixMax A p.1 p.2
    _ = ((posSupport A).card : ℝ) * matrixMax A := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma scaling_vec_lt_geomMean_of_gp {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {x : ι → ℝ} {y : κ → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hneg : ∀ p : posSupport A,
      gpExponents A r c p ⬝ᵥ Sum.elim (Optimization.coordLog x) (Optimization.coordLog y) < 0) :
    ∀ i j, 0 < A i j →
      x i * y j < (∏ i', (x i') ^ (r i' / ∑ i'', r i'')) * ∏ j', (y j') ^ (c j' / ∑ j'',
        c j'') := by
  intro i j hij
  have hdot := hneg ⟨(i, j), mem_posSupport_iff.mpr hij⟩
  rw [gpExponents_dotProduct] at hdot
  have hlt : Optimization.coordLog x i + Optimization.coordLog y j <
      ∑ i', (r i' / ∑ i'', r i'') * Optimization.coordLog x i' +
        ∑ j', (c j' / ∑ j'', c j'') * Optimization.coordLog y j' := by
    change Optimization.coordLog x i + Optimization.coordLog y j -
      (∑ i', (r i' / ∑ i'', r i'') * Optimization.coordLog x i' +
        ∑ j', (c j' / ∑ j'', c j'') * Optimization.coordLog y j') < 0 at hdot
    linarith
  have hexp := Real.exp_lt_exp.mpr hlt
  rw [Real.exp_add, Real.exp_add, Real.exp_sum, Real.exp_sum] at hexp
  have hlhs : Real.exp (Optimization.coordLog x i) * Real.exp (Optimization.coordLog y j) =
      x i * y j := by
    rw [Optimization.coordLog_apply, Optimization.coordLog_apply,
      Real.exp_log (hx i), Real.exp_log (hy j)]
  have hrhs1 : ∏ i', Real.exp ((r i' / ∑ i'', r i'') * Optimization.coordLog x i') =
      ∏ i', (x i') ^ (r i' / ∑ i'', r i'') := Finset.prod_congr rfl fun i' _ ↦ by
    rw [Optimization.coordLog_apply, mul_comm, Real.exp_mul, Real.exp_log (hx i')]
  have hrhs2 : ∏ j', Real.exp ((c j' / ∑ j'', c j'') * Optimization.coordLog y j') =
      ∏ j', (y j') ^ (c j' / ∑ j'', c j'') := Finset.prod_congr rfl fun j' _ ↦ by
    rw [Optimization.coordLog_apply, mul_comm, Real.exp_mul, Real.exp_log (hy j')]
  rwa [hlhs, hrhs1, hrhs2] at hexp

private lemma not_approxScalable_of_forall_gpExponent_neg [Nonempty ι]
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hRC : ∑ i, r i = ∑ j, c j)
    (hneg : ∃ (ξ : ι → ℝ) (η : κ → ℝ), ∀ p : posSupport A,
      gpExponents A r c p ⬝ᵥ Sum.elim ξ η < 0) :
    ¬ ApproxScalable A r c := by
  intro happrox
  obtain ⟨δ, hδ, hbound⟩ :=
    (approxScalable_iff_exists_pos_lower_bound_capacity hA hA_row hr hc hRC).mp happrox
  obtain ⟨i₀, j₀, hj₀⟩ := exists_pos_entry_of_row_pos hA_row
  have : Nonempty (posSupport A) := ⟨⟨(i₀, j₀), mem_posSupport_iff.mpr hj₀⟩⟩
  obtain ⟨ξ₀, η₀, hξ₀⟩ := hneg
  have hunbdd := (unconstrainedGP_unbounded_below_iff_of_nonempty
    (q := fun p : posSupport A ↦ A p.1.1 p.1.2)
    (fun p ↦ mem_posSupport_iff.mp p.2) (gpExponents A r c)).mpr ⟨Sum.elim ξ₀ η₀, hξ₀⟩
  obtain ⟨ζ, hζ⟩ := hunbdd (Real.log δ)
  let ξ : ι → ℝ := ζ ∘ Sum.inl; let η : κ → ℝ := ζ ∘ Sum.inr
  have hζ_eq : Sum.elim ξ η = ζ := by funext z; cases z <;> rfl
  rw [← hζ_eq, ← log_capacity_coordExp_eq_unconstrainedGP r c hA ⟨i₀, j₀, hj₀⟩ ξ η] at hζ
  have hcap_lt : capacity A r c (Optimization.coordExp ξ) (Optimization.coordExp η) < δ :=
    (Real.log_lt_log_iff (capacity_pos r c hA hA_row
      (Optimization.coordExp_mem_positiveOrthant ξ)
      (Optimization.coordExp_mem_positiveOrthant η)) hδ).mp hζ
  exact hcap_lt.not_ge (hbound _ _ (Optimization.coordExp_mem_positiveOrthant ξ)
    (Optimization.coordExp_mem_positiveOrthant η))

/-- **Corollary 2.6 (, second sentence)**:
when `2 ≤ supportCard A` and `κ(x, y) ≤ A_min`, every positive entry `(i, j)` satisfies
`x_i y_j < ∏ i', x_{i'}^{r_{i'}/R} ∏ j', y_{j'}^{c_{j'}/C}`. -/
theorem scaling_vec_lt_geomMean_of_capacity_le {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {x : ι → ℝ} {y : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hsupp : 2 ≤ supportCard A)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hcap : capacity A r c x y ≤ matrixPosMin A) :
    ∀ i j, 0 < A i j →
      x i * y j < (∏ i', (x i') ^ (r i' / ∑ i'', r i'')) * ∏ j', (y j') ^ (c j' / ∑ j'',
        c j'') := by
  have hcard : 2 ≤ Fintype.card (posSupport A) := by rwa [card_posSupport_eq_supportCard]
  obtain ⟨⟨i₀, j₀⟩, hp₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le two_pos hsupp)
  have hA_pos : ∃ i j, 0 < A i j := ⟨i₀, j₀, mem_posSupport_iff.mp hp₀⟩
  have hlog : Real.log (capacity A r c x y) ≤ Real.log (matrixPosMin A) :=
    Real.log_le_log (capacity_pos_of_exists_pos r c hA hA_pos hx hy) hcap
  rw [← Optimization.coordExp_coordLog hx, ← Optimization.coordExp_coordLog hy,
    log_capacity_coordExp_eq_unconstrainedGP r c hA hA_pos] at hlog
  exact scaling_vec_lt_geomMean_of_gp hx hy (unconstrainedGP_cert_of_le_log_min hcard
    (q := fun p : posSupport A ↦ A p.1.1 p.1.2) (fun p ↦ mem_posSupport_iff.mp p.2)
    (matrixPosMin_pos hA_pos) (fun p ↦ matrixPosMin_le (mem_posSupport_iff.mp p.2))
    (gpExponents A r c) _ hlog)

/-- **Corollary 2.6 (, first sentence)**:
when `2 ≤ supportCard A`, `A` is not approximately `(r, c)`-scalable iff there exist positive
scaling vectors `x, y` with `κ(x, y) ≤ A_min`. -/
theorem not_approxScalable_iff_exists_capacity_le [Nonempty ι]
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hRC : ∑ i, r i = ∑ j, c j) (hsupp : 2 ≤ supportCard A) :
    ¬ ApproxScalable A r c ↔
      ∃ (x : ι → ℝ) (y : κ → ℝ), (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
        capacity A r c x y ≤ matrixPosMin A := by
  obtain ⟨i₀, j₀, hj₀⟩ := exists_pos_entry_of_row_pos hA_row
  have hA_pos : ∃ i j, 0 < A i j := ⟨i₀, j₀, hj₀⟩
  constructor
  · intro hnot; by_contra! hge
    exact hnot ((approxScalable_iff_exists_pos_lower_bound_capacity hA hA_row hr hc hRC).mpr
      ⟨matrixPosMin A, matrixPosMin_pos hA_pos, fun x y hx hy ↦ (hge x y hx hy).le⟩)
  · rintro ⟨x, y, hx, hy, hcap⟩
    have hcard : 2 ≤ Fintype.card (posSupport A) := by rwa [card_posSupport_eq_supportCard]
    have hlog := Real.log_le_log (capacity_pos r c hA hA_row hx hy) hcap
    rw [← Optimization.coordExp_coordLog hx, ← Optimization.coordExp_coordLog hy,
      log_capacity_coordExp_eq_unconstrainedGP r c hA hA_pos] at hlog
    exact not_approxScalable_of_forall_gpExponent_neg hA hA_row hr hc hRC
      ⟨Optimization.coordLog x, Optimization.coordLog y, unconstrainedGP_cert_of_le_log_min hcard
        (q := fun p : posSupport A ↦ A p.1.1 p.1.2) (fun p ↦ mem_posSupport_iff.mp p.2)
        (matrixPosMin_pos hA_pos) (fun p ↦ matrixPosMin_le (mem_posSupport_iff.mp p.2))
        (gpExponents A r c) _ hlog⟩

/-- Unconditional sharp certificate (valid for all nonempty `ι, κ`, including `1 × 1`):
`A` is not approximately `(r, c)`-scalable iff there exist positive `x, y` with
`κ(x, y) < A_min`. -/
theorem not_approxScalable_iff_exists_capacity_lt [Nonempty ι]
    {A : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hA_row : ∀ i, 0 < ∑ j, A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hRC : ∑ i, r i = ∑ j, c j) :
    ¬ ApproxScalable A r c ↔
      ∃ (x : ι → ℝ) (y : κ → ℝ), (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
        capacity A r c x y < matrixPosMin A := by
  obtain ⟨i₀, j₀, hj₀⟩ := exists_pos_entry_of_row_pos hA_row
  have hA_pos : ∃ i j, 0 < A i j := ⟨i₀, j₀, hj₀⟩
  constructor
  · intro hnot; by_contra! hge
    exact hnot ((approxScalable_iff_exists_pos_lower_bound_capacity hA hA_row hr hc hRC).mpr
      ⟨matrixPosMin A, matrixPosMin_pos hA_pos, hge⟩)
  · rintro ⟨x, y, hx, hy, hcap⟩
    have : Nonempty (posSupport A) := ⟨⟨(i₀, j₀), mem_posSupport_iff.mpr hj₀⟩⟩
    have hlog := Real.log_lt_log (capacity_pos r c hA hA_row hx hy) hcap
    rw [← Optimization.coordExp_coordLog hx, ← Optimization.coordExp_coordLog hy,
      log_capacity_coordExp_eq_unconstrainedGP r c hA hA_pos] at hlog
    exact not_approxScalable_of_forall_gpExponent_neg hA hA_row hr hc hRC
      ⟨Optimization.coordLog x, Optimization.coordLog y, unconstrainedGP_cert_of_lt_log_min
        (q := fun p : posSupport A ↦ A p.1.1 p.1.2) (fun p ↦ mem_posSupport_iff.mp p.2)
        (matrixPosMin_pos hA_pos) (fun p ↦ matrixPosMin_le (mem_posSupport_iff.mp p.2))
        (gpExponents A r c) _ hlog⟩

end SupportBoundsAndCertificate

end Papers.arxiv_2204_07425
