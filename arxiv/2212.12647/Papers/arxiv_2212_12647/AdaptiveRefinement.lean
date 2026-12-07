module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai Ming Chau, Shingyu Leung, "Within-Cluster
   Variability Exponent for Identifying Coherent Structures in Dynamical Systems", arXiv:2212.12647
   (v1), https://arxiv.org/abs/2212.12647. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12647.TrajectoryClustering

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Adaptive Refinement Trajectory Clustering (`arXiv:2212.12647`, Section 3.3)

Formalization of the coarse-to-fine dyadic adaptive refinement $k$-means algorithm and its
within-cluster sum of squares (WCSS) jump and descent properties from Chau–Leung
(`arXiv:2212.12647v1`, Section 3.3 and Section 4.1):

1. **Dyadic subsampling operator (Step 1)**: exact column count
   `subsampleLen n r = n / 2 ^ r + 1`, column embedding `subsampleColIdx` mapping
   `i` to `i * 2 ^ r`, matrix subsampling `subsampleMatrix`, recovery of the full matrix at
   level `0`, agreement with `trajectoryMatrix` and `trajectoryMatrixGlobal` on
   dyadically divisible grids (`2 ^ r ∣ n`), and nested compatibility across refinement levels
   via the even-column embedding `liftEvenIdx` (`subsampleMatrix_step_eq`).
2. **Upsampling mean initialization and coordinate-split consistency (Step 3)**: level-`(r - 1)`
   initial cluster means `upsampleInitMeans` induced by a coarse level-`r` label assignment,
   exact preservation of cached level-`r` cluster means on all previously sampled even columns
   (`upsampleInitMeans_even_eq`), and equivalence with the fast coordinate-split initializer
   `upsampleInitMeansFast` that averages only over newly introduced odd columns
   (`upsampleInitMeansFast_eq`, `trajPartitionWCSS_upsampleInitMeansFast_eq`).
3. **Upsampling WCSS jump, refinement descent, and non-coincidence with full $k$-means**:
   level-`r` WCSS functional `adaptiveWCSS`, exact upsampling WCSS jump formula as the sum of
   squared residuals over odd columns (`adaptiveWCSS_pred_sub_eq`), WCSS monotonicity across
   upsampling (`adaptiveWCSS_le_pred`), coarse-to-fine Lloyd refinement step
   `adaptiveRefineStep` with monotone and strict WCSS descent, and an explicit 3-trajectory
   witness in $\mathbb{R}^{2 \times 3}$ where adaptive refinement and full-trajectory Lloyd
   clustering of genuine $C^\infty$ 2D ODE trajectories stabilize at genuinely distinct partitions
   and WCSS values (`adaptive_differs_from_full_witness`).

## Main declarations

- `subsampleLen`, `subsampleColIdx`, `subsampleLen_eq_of_dvd`,
  `erratum_paper_dim_div_fails_at_sixteen`, `subsampleMatrix`,
  `subsampleMatrix_zero`, `subsampleMatrix_trajectoryMatrix_of_dvd`,
  `liftEvenIdx`, `subsampleMatrix_step_eq`, `halfColIdx`,
  `sum_subsampleLen_pred_eq_even_add_odd`: dyadic time-subsampling operator, exact column
  count, ODE grid compatibility, and even/odd column decomposition.
- `subsampleFamily`, `upsampleInitMeans`, `upsampleInitMeans_even_eq`,
  `upsampleInitMeansFast`, `upsampleInitMeansFast_eq`,
  `trajPartitionWCSS_upsampleInitMeansFast_eq`: Step 3 upsampled centroid initialization and
  coordinate-split fast mean computation.
- `adaptiveWCSS`, `adaptiveWCSS_zero`, `adaptiveWCSS_pred_sub_eq`,
  `adaptiveWCSS_le_pred`, `adaptiveRefineStep`,
  `adaptiveRefineStep_eq_voronoi_upsampleInitMeans`, `adaptiveRefineStep_one`,
  `adaptiveWCSS_refineStep_le`, `adaptiveWCSS_refineStep_lt_of_ne`,
  `exists_adaptiveRefineStep_fixed`, `adaptive_differs_from_full_witness`: upsampling
  WCSS jump identity, coarse-to-fine Lloyd descent, and explicit adaptive-vs-full non-coincidence
  witness.

## Source correspondence

- `chaleu22_NonFormat.tex` (Section 3.3, ,
  lines 199–243, and Section 4.1, , line 539):
  - Step 1 dyadic trajectory decomposition (lines 207–228): `subsampleLen`, `subsampleColIdx`,
    `subsampleLen_eq_of_dvd`, `erratum_paper_dim_div_fails_at_sixteen`, `subsampleMatrix`,
    `subsampleMatrix_zero`, `subsampleMatrix_trajectoryMatrix_of_dvd`,
    `subsampleMatrix_trajectoryMatrixGlobal_of_dvd`, `liftEvenIdx`, `subsampleMatrix_step_eq`.
  - Step 2–3 upsampling centroid initialization and even-column reuse (lines 229–239):
    `subsampleFamily`, `upsampleInitMeans`, `upsampleInitMeans_entry_apply`,
    `upsampleInitMeans_even_eq`, `upsampleInitMeansFast`, `upsampleInitMeansFast_eq`,
    `trajPartitionWCSS_upsampleInitMeansFast_eq`.
  - Upsampling WCSS jumps and intermediate Lloyd refinement (lines 236, 240–241, and Section 4.1
    , line 539): `adaptiveWCSS`, `adaptiveWCSS_pred_sub_eq`,
    `adaptiveWCSS_le_pred`, `adaptiveRefineStep`, `adaptiveWCSS_refineStep_le`,
    `adaptiveWCSS_refineStep_lt_of_ne`, `exists_adaptiveRefineStep_fixed`.
  - Classification and WCSS non-coincidence between adaptive and full $k$-means (lines 242, 537,
    543): `adaptive_differs_from_full_witness`.

## Formalization Notes

- **Subsampled column count $\mathbb{R}^{d \times (n+1)/2^N}$**: Step 1 (lines 214, 220, 226, 228)
  writes $\mathbf{X}_j^r \in \mathbb{R}^{d \times \frac{n+1}{2^r}}$ for columns
  $(t_0, t_{2^r}, t_{2 \cdot 2^r}, \dots, t_n)$. Including both endpoints $t_0$ and $t_n$ requires
  $2^r \mid n$, in which case $2^r \nmid (n + 1)$ for $r \ge 1$ and the exact number of retained
  columns is $n / 2^r + 1$ (`subsampleLen n r`), whereas when $2^r \mid (n + 1)$ the $(n+1)/2^r$
  stride-$2^r$ columns starting at $t_0$ miss $t_n$
  (`subsampleLen_eq_of_dvd`, `erratum_paper_dim_div_fails_at_sixteen`).
- **Finest-level superscript convention**: line 236 refers to the finest $d \times (n + 1)$ data
  matrices as $\{\mathbf{X}_j^1\}$, whereas lines 209–214 define $\mathbf{X}_j^1$ as the stride-2
  subsampled matrix. Indexing levels by `r : ℕ` with stride $2^r$ makes `r = 1` the stride-2 level
  and `r = 0` the full $d \times (n + 1)$ matrix (`subsampleMatrix_zero`, `adaptiveWCSS_zero`,
  `adaptiveRefineStep_one`).
- **Empty clusters in Step 3 mean formula**: the expression
  $\frac{1}{\mathrm{card}(C_l)} \sum_{\lambda_j = l} \mathbf{X}_j^{N-1}$ (lines 231–233, 238)
  requires $C_l \neq \emptyset$. Accordingly, `upsampleInitMeans_even_eq` and
  `upsampleInitMeansFast_eq` guard `(clusterSet assign l).Nonempty`, while
  `trajPartitionWCSS_upsampleInitMeansFast_eq`, `adaptiveWCSS_pred_sub_eq`, and
  `adaptiveWCSS_le_pred` hold unconditionally for all assignments because empty clusters contribute
  zero to WCSS.
-/

public section

namespace Papers.arxiv_2212_12647

open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Dyadic Subsampling Operator -/

section DyadicSubsampling

/-- Number of retained time columns `n / 2 ^ r + 1` at dyadic subsampling level `r`. -/
abbrev subsampleLen (n r : ℕ) : ℕ :=
  n / 2 ^ r + 1

/-- Unfolding lemma for `subsampleLen`. -/
lemma subsampleLen_def (n : ℕ) : subsampleLen n = fun r : ℕ ↦ n / 2 ^ r + 1 := rfl

/-- Pointwise formula for `subsampleLen`. -/
lemma subsampleLen_apply (n r : ℕ) : subsampleLen n r = n / 2 ^ r + 1 := rfl

/-- Positivity of `subsampleLen` at every grid size `n` and level `r`. -/
lemma subsampleLen_pos (n r : ℕ) : 0 < subsampleLen n r :=
  Nat.succ_pos _

/-- `subsampleLen n r` is always nonzero. -/
instance instNeZeroSubsampleLen (n r : ℕ) : NeZero (subsampleLen n r) :=
  ⟨Nat.succ_ne_zero _⟩

/-- At level `r = 0` (stride `1`), `subsampleLen n 0 = n + 1`. -/
theorem subsampleLen_zero (n : ℕ) : subsampleLen n 0 = n + 1 := by
  simp

/-- Column embedding `i ↦ i * 2 ^ r` from level-`r` subsampled indices `Fin (subsampleLen n r)`
into full trajectory column indices `Fin (n + 1)`. -/
@[expose] def subsampleColIdx {n r : ℕ} (i : Fin (subsampleLen n r)) : Fin (n + 1) :=
  ⟨i.1 * 2 ^ r,
    Nat.lt_succ_of_le
      ((Nat.mul_le_mul_right (2 ^ r) (Nat.lt_succ_iff.mp i.isLt)).trans
        (Nat.div_mul_le_self n (2 ^ r)))⟩

/-- Unfolding lemma for `subsampleColIdx`. -/
lemma subsampleColIdx_def {n r : ℕ} (i : Fin (subsampleLen n r)) :
    subsampleColIdx i =
      ⟨i.1 * 2 ^ r,
        Nat.lt_succ_of_le
          ((Nat.mul_le_mul_right (2 ^ r) (Nat.lt_succ_iff.mp i.isLt)).trans
            (Nat.div_mul_le_self n (2 ^ r)))⟩ := rfl

/-- Underlying natural-number index `(subsampleColIdx i).1 = i.1 * 2 ^ r`. -/
@[simp, grind =]
lemma val_subsampleColIdx {n r : ℕ} (i : Fin (subsampleLen n r)) :
    (subsampleColIdx i).1 = i.1 * 2 ^ r := rfl

/-- At every subsampling level `r`, index `0` maps to initial column `0` ($t_0$). -/
@[simp, grind =]
lemma subsampleColIdx_zero {n r : ℕ} :
    subsampleColIdx (0 : Fin (subsampleLen n r)) = 0 := by
  ext
  simp

/-- At level `r = 0`, `subsampleColIdx` agrees with `Fin.cast (subsampleLen_zero n)`. -/
@[simp, grind =]
lemma subsampleColIdx_zero_level {n : ℕ} (i : Fin (subsampleLen n 0)) :
    subsampleColIdx i = Fin.cast (subsampleLen_zero n) i := by
  ext
  simp

/-- `subsampleColIdx` is strictly monotone. -/
theorem subsampleColIdx_strictMono (n r : ℕ) :
    StrictMono (subsampleColIdx (n := n) (r := r)) := by
  intro i j hij
  rw [Fin.lt_def, val_subsampleColIdx, val_subsampleColIdx]
  exact Nat.mul_lt_mul_of_pos_right hij (Nat.two_pow_pos r)

/-- `subsampleColIdx` is injective. -/
theorem subsampleColIdx_injective (n r : ℕ) :
    Function.Injective (subsampleColIdx (n := n) (r := r)) :=
  (subsampleColIdx_strictMono n r).injective

/-- **Exact column-count repair**: whenever `2 ^ r ∣ n`, level `r` has `n / 2 ^ r + 1` columns and
its final index `Fin.last (n / 2 ^ r)` lands exactly on the terminal column `Fin.last n` ($t_n$). -/
theorem subsampleLen_eq_of_dvd {n r : ℕ} (h : 2 ^ r ∣ n) :
    subsampleLen n r = n / 2 ^ r + 1 ∧
      subsampleColIdx (n := n) (r := r) (Fin.last (n / 2 ^ r)) = Fin.last n := by
  refine ⟨rfl, ?_⟩
  ext
  simp [Nat.div_mul_cancel h]

/-- **Dimension-formula counterexample**: at `n = 16` and `r = 1` (`2 ^ 1 ∣ 16`), `(16 + 1)` is not
divisible by `2`, whereas `subsampleLen 16 1 = 9` reaches `Fin.last 16`; conversely, at `n = 15`
where `2 ∣ (15 + 1)`, the `(15 + 1) / 2 = 8` stride-`2` indices end at `14 ≠ 15`. -/
theorem erratum_paper_dim_div_fails_at_sixteen :
    (16 + 1) % 2 ≠ 0 ∧
      subsampleLen 16 1 = 9 ∧
      subsampleColIdx (n := 16) (r := 1) (Fin.last 8) = Fin.last 16 ∧
      2 ∣ (15 + 1) ∧
      subsampleLen 15 1 = (15 + 1) / 2 ∧
      (subsampleColIdx (n := 15) (r := 1) (Fin.last 7)).1 = 14 ∧
      subsampleColIdx (n := 15) (r := 1) (Fin.last 7) ≠ Fin.last 15 := by
  refine ⟨by decide, rfl, ?_, by decide, rfl, rfl, ?_⟩
  · ext
    decide
  · intro h
    have hval := congrArg Fin.val h
    norm_num [val_subsampleColIdx] at hval

/-- Level-`r` dyadically subsampled trajectory matrix
$\mathbf{X}^r = (\mathbf{x}(t_0)\ \mathbf{x}(t_{2^r})\ \dots) \in
\mathbb{R}^{d \times (n / 2^r + 1)}$. -/
@[expose] def subsampleMatrix {d n : ℕ} (r : ℕ) (X : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    Matrix (Fin d) (Fin (subsampleLen n r)) ℝ :=
  Matrix.of fun row i ↦ X row (subsampleColIdx i)

/-- Unfolding lemma for `subsampleMatrix`. -/
lemma subsampleMatrix_def {d n : ℕ} (r : ℕ) (X : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    subsampleMatrix r X = Matrix.of fun row i ↦ X row (subsampleColIdx i) := rfl

/-- Entrywise evaluation of `subsampleMatrix`. -/
@[simp, grind =]
lemma subsampleMatrix_apply {d n : ℕ} (r : ℕ) (X : Matrix (Fin d) (Fin (n + 1)) ℝ)
    (row : Fin d) (i : Fin (subsampleLen n r)) :
    subsampleMatrix r X row i = X row (subsampleColIdx i) := rfl

/-- At level `r = 0`, `subsampleMatrix 0 X` recovers `X` up to `Fin.cast (subsampleLen_zero n)`. -/
theorem subsampleMatrix_zero {d n : ℕ} (X : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    subsampleMatrix 0 X = X.submatrix id (Fin.cast (subsampleLen_zero n)) := by
  ext row i
  simp

/-- When `2 ^ r ∣ n`, subsampling `timeGrid t₀ T n` along `subsampleColIdx` coincides with the
coarse uniform grid `timeGrid t₀ T (n / 2 ^ r)`. -/
theorem timeGrid_subsampleColIdx_of_dvd (t₀ T : ℝ) {n r : ℕ} (h : 2 ^ r ∣ n)
    (i : Fin (subsampleLen n r)) :
    timeGrid t₀ T n (subsampleColIdx i) = timeGrid t₀ T (n / 2 ^ r) i := by
  simp only [timeGrid_apply, val_subsampleColIdx]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_eq : (n : ℝ) = ((n / 2 ^ r : ℕ) : ℝ) * (2 : ℝ) ^ r := by
      exact_mod_cast (Nat.div_mul_cancel h).symm
    have hpow : (2 : ℝ) ^ r ≠ 0 := by positivity
    push_cast
    rw [hn_eq]
    congr 1
    calc ((i : ℕ) : ℝ) * (2 : ℝ) ^ r * (T / (((n / 2 ^ r : ℕ) : ℝ) * (2 : ℝ) ^ r))
        = ((i : ℕ) : ℝ) * (((2 : ℝ) ^ r * T) / (((n / 2 ^ r : ℕ) : ℝ) * (2 : ℝ) ^ r)) := by
          ring
      _ = ((i : ℕ) : ℝ) * (((2 : ℝ) ^ r * T) / ((2 : ℝ) ^ r * ((n / 2 ^ r : ℕ) : ℝ))) := by
          rw [mul_comm ((n / 2 ^ r : ℕ) : ℝ) ((2 : ℝ) ^ r)]
      _ = ((i : ℕ) : ℝ) * (T / ((n / 2 ^ r : ℕ) : ℝ)) := by
          rw [mul_div_mul_left T _ hpow]

/-- When `2 ^ r ∣ n`, subsampling `trajectoryMatrix u a b t₀ T n x₀` at level `r` equals the
coarse-grid trajectory matrix `trajectoryMatrix u a b t₀ T (n / 2 ^ r) x₀`. -/
theorem subsampleMatrix_trajectoryMatrix_of_dvd {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ T : ℝ) {n r : ℕ} (h : 2 ^ r ∣ n) (x₀ : EuclideanSpace ℝ (Fin d)) :
    subsampleMatrix r (trajectoryMatrix u a b t₀ T n x₀) =
      trajectoryMatrix u a b t₀ T (n / 2 ^ r) x₀ := by
  ext row i
  rw [subsampleMatrix_apply, trajectoryMatrix_apply, trajectoryMatrix_apply,
    timeGrid_subsampleColIdx_of_dvd t₀ T h i]

/-- When `2 ^ r ∣ n`, subsampling `trajectoryMatrixGlobal u t₀ T n x₀` at level `r` equals the
coarse-grid global trajectory matrix `trajectoryMatrixGlobal u t₀ T (n / 2 ^ r) x₀`. -/
theorem subsampleMatrix_trajectoryMatrixGlobal_of_dvd {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₀ T : ℝ) {n r : ℕ} (h : 2 ^ r ∣ n) (x₀ : EuclideanSpace ℝ (Fin d)) :
    subsampleMatrix r (trajectoryMatrixGlobal u t₀ T n x₀) =
      trajectoryMatrixGlobal u t₀ T (n / 2 ^ r) x₀ := by
  ext row i
  rw [subsampleMatrix_apply, trajectoryMatrixGlobal_apply, trajectoryMatrixGlobal_apply,
    timeGrid_subsampleColIdx_of_dvd t₀ T h i]

private lemma two_pow_pred_mul_two {r : ℕ} (hr : 1 ≤ r) :
    2 ^ (r - 1) * 2 = 2 ^ r := by
  rw [← Nat.pow_add_one, Nat.sub_add_cancel hr]

/-- Even-index embedding `i ↦ 2 * i` from coarse level `r` into the refined level `r - 1`
when `1 ≤ r`. -/
@[expose] def liftEvenIdx {n r : ℕ} (hr : 1 ≤ r) (i : Fin (subsampleLen n r)) :
    Fin (subsampleLen n (r - 1)) :=
  ⟨2 * i.1, by
    have hi : i.1 ≤ (n / 2 ^ (r - 1)) / 2 := by
      rw [Nat.div_div_eq_div_mul, two_pow_pred_mul_two hr]
      exact Nat.lt_succ_iff.mp i.isLt
    exact Nat.lt_succ_of_le (by
      calc 2 * i.1 = i.1 * 2 := Nat.mul_comm 2 i.1
        _ ≤ ((n / 2 ^ (r - 1)) / 2) * 2 := Nat.mul_le_mul_right 2 hi
        _ ≤ n / 2 ^ (r - 1) := Nat.div_mul_le_self _ 2)⟩

/-- Unfolding lemma for `liftEvenIdx`. -/
lemma liftEvenIdx_def {n r : ℕ} (hr : 1 ≤ r) (i : Fin (subsampleLen n r)) :
    liftEvenIdx hr i = ⟨2 * i.1, (liftEvenIdx hr i).isLt⟩ := rfl

/-- Underlying natural-number value `(liftEvenIdx hr i).1 = 2 * i.1`. -/
@[simp, grind =]
lemma val_liftEvenIdx {n r : ℕ} (hr : 1 ≤ r) (i : Fin (subsampleLen n r)) :
    (liftEvenIdx hr i).1 = 2 * i.1 := rfl

/-- `liftEvenIdx hr` is strictly monotone. -/
theorem liftEvenIdx_strictMono {n r : ℕ} (hr : 1 ≤ r) :
    StrictMono (liftEvenIdx (n := n) hr) := by
  intro i j hij
  rw [Fin.lt_def, val_liftEvenIdx, val_liftEvenIdx]
  exact Nat.mul_lt_mul_of_pos_left hij Nat.zero_lt_two

/-- `liftEvenIdx hr` is injective. -/
theorem liftEvenIdx_injective {n r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (liftEvenIdx (n := n) hr) :=
  (liftEvenIdx_strictMono hr).injective

/-- Compatibility of `subsampleColIdx` with `liftEvenIdx`: column `2 * i` at level `r - 1`
represents the same original trajectory column as `i` at level `r`. -/
@[simp, grind =]
theorem subsampleColIdx_liftEvenIdx {n r : ℕ} (hr : 1 ≤ r) (i : Fin (subsampleLen n r)) :
    subsampleColIdx (liftEvenIdx hr i) = subsampleColIdx i := by
  ext
  simp only [val_subsampleColIdx, val_liftEvenIdx]
  calc 2 * i.1 * 2 ^ (r - 1) = i.1 * (2 ^ (r - 1) * 2) := by ring
    _ = i.1 * 2 ^ r := by rw [two_pow_pred_mul_two hr]

/-- **Nested subsampling compatibility**: for `1 ≤ r`, column `i` of `subsampleMatrix r X` equals
column `liftEvenIdx hr i` (`2 * i`) of `subsampleMatrix (r - 1) X`. -/
theorem subsampleMatrix_step_eq {d n r : ℕ} (hr : 1 ≤ r)
    (X : Matrix (Fin d) (Fin (n + 1)) ℝ) (row : Fin d) (i : Fin (subsampleLen n r)) :
    subsampleMatrix r X row i = subsampleMatrix (r - 1) X row (liftEvenIdx hr i) := by
  simp

/-- Halving projection `col ↦ col / 2` from level `r - 1` indices `Fin (subsampleLen n (r - 1))`
to coarse level `r` indices `Fin (subsampleLen n r)` when `1 ≤ r`. -/
@[expose] def halfColIdx {n r : ℕ} (hr : 1 ≤ r) (col : Fin (subsampleLen n (r - 1))) :
    Fin (subsampleLen n r) :=
  ⟨col.1 / 2, Nat.lt_succ_of_le (by
    rw [← two_pow_pred_mul_two hr, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right (Nat.lt_succ_iff.mp col.isLt))⟩

/-- Unfolding lemma for `halfColIdx`. -/
lemma halfColIdx_def {n r : ℕ} (hr : 1 ≤ r) (col : Fin (subsampleLen n (r - 1))) :
    halfColIdx hr col = ⟨col.1 / 2, (halfColIdx hr col).isLt⟩ := rfl

/-- Underlying natural-number value `(halfColIdx hr col).1 = col.1 / 2`. -/
@[simp, grind =]
lemma val_halfColIdx {n r : ℕ} (hr : 1 ≤ r) (col : Fin (subsampleLen n (r - 1))) :
    (halfColIdx hr col).1 = col.1 / 2 := rfl

/-- `halfColIdx hr` is a left inverse to `liftEvenIdx hr`. -/
@[simp, grind =]
lemma halfColIdx_liftEvenIdx {n r : ℕ} (hr : 1 ≤ r) (i : Fin (subsampleLen n r)) :
    halfColIdx hr (liftEvenIdx hr i) = i := by
  ext
  simp

/-- On even indices (`col.1 % 2 = 0`), `liftEvenIdx hr` is a left inverse to `halfColIdx hr`. -/
lemma liftEvenIdx_halfColIdx_of_even {n r : ℕ} (hr : 1 ≤ r)
    {col : Fin (subsampleLen n (r - 1))} (heven : col.1 % 2 = 0) :
    liftEvenIdx hr (halfColIdx hr col) = col := by
  ext
  simp only [val_liftEvenIdx, val_halfColIdx]
  exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heven)

private lemma image_liftEvenIdx_eq_filter_even {n r : ℕ} (hr : 1 ≤ r) :
    Finset.univ.image (liftEvenIdx (n := n) hr) =
      Finset.univ.filter (fun col : Fin (subsampleLen n (r - 1)) ↦ col.1 % 2 = 0) := by
  ext col
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨i, rfl⟩
    simp
  · intro heven
    exact ⟨halfColIdx hr col, liftEvenIdx_halfColIdx_of_even hr heven⟩

/-- **Even/odd column sum decomposition**: at level `r - 1` (`1 ≤ r`), any sum over
`col : Fin (subsampleLen n (r - 1))` splits into the coarse-grid sum along `liftEvenIdx hr` plus
the sum over newly introduced odd columns `col.1 % 2 = 1`. -/
theorem sum_subsampleLen_pred_eq_even_add_odd {α : Type*} [AddCommMonoid α] {n r : ℕ}
    (hr : 1 ≤ r) (f : Fin (subsampleLen n (r - 1)) → α) :
    ∑ col : Fin (subsampleLen n (r - 1)), f col =
      (∑ i : Fin (subsampleLen n r), f (liftEvenIdx hr i)) +
        ∑ col ∈ Finset.univ.filter (fun col : Fin (subsampleLen n (r - 1)) ↦ col.1 % 2 = 1),
          f col := by
  have hpart := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun col : Fin (subsampleLen n (r - 1)) ↦ col.1 % 2 = 0) f).symm
  have hodd : Finset.univ.filter (fun col : Fin (subsampleLen n (r - 1)) ↦ ¬ col.1 % 2 = 0) =
      Finset.univ.filter (fun col : Fin (subsampleLen n (r - 1)) ↦ col.1 % 2 = 1) := by
    ext col
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Nat.mod_two_eq_zero_or_one col.1 with hmod | hmod <;> simp [hmod]
  have heven : ∑ col ∈ Finset.univ.filter (fun col : Fin (subsampleLen n (r - 1)) ↦ col.1 % 2 = 0),
      f col = ∑ i : Fin (subsampleLen n r), f (liftEvenIdx hr i) := by
    rw [← image_liftEvenIdx_eq_filter_even hr,
      Finset.sum_image fun i _ j _ hij ↦ liftEvenIdx_injective hr hij]
  rw [hpart, heven, hodd]

end DyadicSubsampling

/-! ### 2. Step 3 Upsampling Initialization and Centroid Consistency -/

section UpsampleInitialization

/-- Family of level-`r` dyadically subsampled trajectory matrices `j ↦ subsampleMatrix r (X j)`. -/
@[expose] def subsampleFamily {M d n : ℕ} (r : ℕ) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    Fin M → Matrix (Fin d) (Fin (subsampleLen n r)) ℝ :=
  fun j ↦ subsampleMatrix r (X j)

/-- Unfolding lemma for `subsampleFamily`. -/
lemma subsampleFamily_def {M d n : ℕ} (r : ℕ) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    subsampleFamily r X = fun j ↦ subsampleMatrix r (X j) := rfl

/-- Pointwise evaluation of `subsampleFamily`. -/
@[simp, grind =]
lemma subsampleFamily_apply {M d n : ℕ} (r : ℕ) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (j : Fin M) :
    subsampleFamily r X j = subsampleMatrix r (X j) := rfl

/-- Step 3 upsampled initial cluster means at level `r - 1` induced by a coarse label assignment
`assign : Fin M → Fin k` from level `r`. -/
@[expose] noncomputable def upsampleInitMeans {M k d n : ℕ} (r : ℕ) (assign : Fin M → Fin k)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    Fin k → Matrix (Fin d) (Fin (subsampleLen n (r - 1))) ℝ :=
  lloydUpdateMeans (subsampleFamily (r - 1) X) assign

/-- Unfolding lemma for `upsampleInitMeans`. -/
lemma upsampleInitMeans_def {M k d n : ℕ} (r : ℕ) (assign : Fin M → Fin k)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    upsampleInitMeans r assign X = lloydUpdateMeans (subsampleFamily (r - 1) X) assign := rfl

/-- Clusterwise evaluation of `upsampleInitMeans`. -/
@[simp, grind =]
lemma upsampleInitMeans_apply {M k d n : ℕ} (r : ℕ) (assign : Fin M → Fin k)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (l : Fin k) :
    upsampleInitMeans r assign X l =
      clusterMean (clusterSet assign l) (subsampleFamily (r - 1) X) := by
  rw [upsampleInitMeans_def, lloydUpdateMeans_apply]

/-- Explicit Step 3 empirical average formula on any nonempty cluster `clusterSet assign l`:
$\mathbf{m}_l^{r-1} = \frac{1}{\mathrm{card}(C_l)} \sum_{j \in C_l} \mathbf{X}_j^{r-1}$. -/
theorem upsampleInitMeans_entry_apply {M k d n : ℕ} (r : ℕ) (assign : Fin M → Fin k)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) {l : Fin k}
    (hC : (clusterSet assign l).Nonempty) (row : Fin d) (col : Fin (subsampleLen n (r - 1))) :
    upsampleInitMeans r assign X l row col =
      ((clusterSet assign l).card : ℝ)⁻¹ *
        ∑ j ∈ clusterSet assign l, subsampleMatrix (r - 1) (X j) row col := by
  rw [upsampleInitMeans_apply, clusterMean_apply hC]
  simp only [subsampleFamily_apply]

/-- **Subsampled-mean consistency**: for `1 ≤ r` and any nonempty cluster `clusterSet assign l`,
evaluating the upsampled initial mean `upsampleInitMeans r assign X l` at any even column
`liftEvenIdx hr i` recovers the level-`r` cluster mean
`lloydUpdateMeans (subsampleFamily r X) assign l row i`. -/
theorem upsampleInitMeans_even_eq {M k d n r : ℕ} (hr : 1 ≤ r) (assign : Fin M → Fin k)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) {l : Fin k}
    (hC : (clusterSet assign l).Nonempty) (row : Fin d) (i : Fin (subsampleLen n r)) :
    upsampleInitMeans r assign X l row (liftEvenIdx hr i) =
      lloydUpdateMeans (subsampleFamily r X) assign l row i := by
  rw [upsampleInitMeans_entry_apply r assign X hC row (liftEvenIdx hr i),
    lloydUpdateMeans_apply, clusterMean_apply hC]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [subsampleFamily_apply, subsampleMatrix_step_eq hr (X j) row i]

/-- Coordinate-split fast centroid initialization at level `r - 1`: copies even columns `2 * i`
directly from a cached level-`r` centroid family `m_prev` and averages `X` over
`clusterSet assign l` only at odd columns. -/
@[expose] noncomputable def upsampleInitMeansFast {M k d n r : ℕ} (hr : 1 ≤ r)
    (assign : Fin M → Fin k) (m_prev : Fin k → Matrix (Fin d) (Fin (subsampleLen n r)) ℝ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    Fin k → Matrix (Fin d) (Fin (subsampleLen n (r - 1))) ℝ :=
  fun l ↦ Matrix.of fun row col ↦
    if col.1 % 2 = 0 then
      m_prev l row (halfColIdx hr col)
    else
      ((clusterSet assign l).card : ℝ)⁻¹ *
        ∑ j ∈ clusterSet assign l, X j row (subsampleColIdx col)

/-- Unfolding lemma for `upsampleInitMeansFast`. -/
lemma upsampleInitMeansFast_def {M k d n r : ℕ} (hr : 1 ≤ r)
    (assign : Fin M → Fin k) (m_prev : Fin k → Matrix (Fin d) (Fin (subsampleLen n r)) ℝ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    upsampleInitMeansFast hr assign m_prev X =
      fun l ↦ Matrix.of fun row col ↦
        if col.1 % 2 = 0 then
          m_prev l row (halfColIdx hr col)
        else
          ((clusterSet assign l).card : ℝ)⁻¹ *
            ∑ j ∈ clusterSet assign l, X j row (subsampleColIdx col) := rfl

/-- Entrywise evaluation of `upsampleInitMeansFast`. -/
@[simp, grind =]
lemma upsampleInitMeansFast_apply {M k d n r : ℕ} (hr : 1 ≤ r)
    (assign : Fin M → Fin k) (m_prev : Fin k → Matrix (Fin d) (Fin (subsampleLen n r)) ℝ)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (l : Fin k) (row : Fin d) (col : Fin (subsampleLen n (r - 1))) :
    upsampleInitMeansFast hr assign m_prev X l row col =
      if col.1 % 2 = 0 then
        m_prev l row (halfColIdx hr col)
      else
        ((clusterSet assign l).card : ℝ)⁻¹ *
          ∑ j ∈ clusterSet assign l, X j row (subsampleColIdx col) := rfl

/-- On any nonempty cluster `clusterSet assign l`, `upsampleInitMeansFast` agrees identically with
`upsampleInitMeans` whenever `m_prev l = lloydUpdateMeans (subsampleFamily r X) assign l`. -/
theorem upsampleInitMeansFast_apply_eq {M k d n r : ℕ} (hr : 1 ≤ r)
    (assign : Fin M → Fin k) {m_prev : Fin k → Matrix (Fin d) (Fin (subsampleLen n r)) ℝ}
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) {l : Fin k}
    (hC : (clusterSet assign l).Nonempty)
    (hm : m_prev l = lloydUpdateMeans (subsampleFamily r X) assign l) :
    upsampleInitMeansFast hr assign m_prev X l = upsampleInitMeans r assign X l := by
  ext row col
  rw [upsampleInitMeansFast_apply]
  split_ifs with heven
  · rw [hm, ← upsampleInitMeans_even_eq hr assign X hC row (halfColIdx hr col),
      liftEvenIdx_halfColIdx_of_even hr heven]
  · rw [upsampleInitMeans_entry_apply r assign X hC row col]
    simp only [subsampleMatrix_apply]

/-- **Coordinate-split mean initialization equivalence**: when all clusters `clusterSet assign l`
are nonempty and `m_prev = lloydUpdateMeans (subsampleFamily r X) assign`, `upsampleInitMeansFast`
equals `upsampleInitMeans`. -/
theorem upsampleInitMeansFast_eq {M k d n r : ℕ} (hr : 1 ≤ r)
    (assign : Fin M → Fin k) {m_prev : Fin k → Matrix (Fin d) (Fin (subsampleLen n r)) ℝ}
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (hC : ∀ l : Fin k, (clusterSet assign l).Nonempty)
    (hm : m_prev = lloydUpdateMeans (subsampleFamily r X) assign) :
    upsampleInitMeansFast hr assign m_prev X = upsampleInitMeans r assign X := by
  funext l
  exact upsampleInitMeansFast_apply_eq hr assign X (hC l) (congrFun hm l)

/-- Unconditional WCSS equivalence between `upsampleInitMeansFast` and `upsampleInitMeans` for any
assignment `assign` (including assignments with empty clusters) when
`m_prev = lloydUpdateMeans (subsampleFamily r X) assign`. -/
theorem trajPartitionWCSS_upsampleInitMeansFast_eq {M k d n r : ℕ} (hr : 1 ≤ r)
    (assign : Fin M → Fin k) {m_prev : Fin k → Matrix (Fin d) (Fin (subsampleLen n r)) ℝ}
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (hm : m_prev = lloydUpdateMeans (subsampleFamily r X) assign) :
    trajPartitionWCSS (subsampleFamily (r - 1) X) assign
        (upsampleInitMeansFast hr assign m_prev X) =
      trajPartitionWCSS (subsampleFamily (r - 1) X) assign (upsampleInitMeans r assign X) := by
  simp only [trajPartitionWCSS_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hC : (clusterSet assign l).Nonempty
  · rw [upsampleInitMeansFast_apply_eq hr assign X hC (congrFun hm l)]
  · have hC0 : clusterSet assign l = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    simp [hC0]

end UpsampleInitialization

/-! ### 3. Upsampling WCSS Jump, Adaptive Step Descent, and Non-Coincidence Witness -/

section AdaptiveRefinementWCSS

private lemma apply_family_cast_eq {M d m₁ m₂ : ℕ} {α : Type*}
    (F : ∀ m : ℕ, (Fin M → Matrix (Fin d) (Fin (m + 1)) ℝ) → α)
    {Y₁ : Fin M → Matrix (Fin d) (Fin (m₁ + 1)) ℝ}
    {Y₂ : Fin M → Matrix (Fin d) (Fin (m₂ + 1)) ℝ}
    (hm : m₁ = m₂)
    (hY : ∀ j row (i : Fin (m₁ + 1)),
      Y₁ j row i = Y₂ j row (Fin.cast (congrArg (· + 1) hm) i)) :
    F m₁ Y₁ = F m₂ Y₂ := by
  subst hm
  congr 1
  ext j row i
  exact hY j row i

/-- Within-cluster sum of squares at dyadic subsampling level `r` for label assignment `assign`,
evaluated at its level-`r` empirical cluster means. -/
@[expose] noncomputable def adaptiveWCSS {M k d n : ℕ} (r : ℕ) (assign : Fin M → Fin k)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) : ℝ :=
  trajPartitionWCSS (subsampleFamily r X) assign (lloydUpdateMeans (subsampleFamily r X) assign)

/-- Unfolding lemma for `adaptiveWCSS`. -/
lemma adaptiveWCSS_def {M k d n : ℕ} (r : ℕ) (assign : Fin M → Fin k)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    adaptiveWCSS r assign X =
      trajPartitionWCSS (subsampleFamily r X) assign
        (lloydUpdateMeans (subsampleFamily r X) assign) := rfl

/-- Pointwise evaluation of `adaptiveWCSS`. -/
@[simp, grind =]
lemma adaptiveWCSS_apply {M k d n : ℕ} (r : ℕ) (assign : Fin M → Fin k)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    adaptiveWCSS r assign X =
      trajPartitionWCSS (subsampleFamily r X) assign
        (lloydUpdateMeans (subsampleFamily r X) assign) := rfl

/-- `adaptiveWCSS r assign X` coincides with `lloydEnergy (subsampleFamily r X) assign`. -/
theorem adaptiveWCSS_eq_lloydEnergy {M k d n : ℕ} (r : ℕ) (assign : Fin M → Fin k)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    adaptiveWCSS r assign X = lloydEnergy (subsampleFamily r X) assign :=
  (lloydEnergy_apply (subsampleFamily r X) assign).symm

/-- Nonnegativity of `adaptiveWCSS`. -/
lemma adaptiveWCSS_nonneg {M k d n : ℕ} (r : ℕ) (assign : Fin M → Fin k)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    0 ≤ adaptiveWCSS r assign X :=
  trajPartitionWCSS_nonneg _ _ _

/-- At the finest level `r = 0`, `adaptiveWCSS 0 assign X` equals the full-dataset WCSS
`lloydEnergy X assign`. -/
theorem adaptiveWCSS_zero {M k d n : ℕ} (assign : Fin M → Fin k)
    (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    adaptiveWCSS 0 assign X = lloydEnergy X assign := by
  rw [adaptiveWCSS_eq_lloydEnergy]
  exact apply_family_cast_eq (fun _ Y ↦ lloydEnergy Y assign) (Nat.div_one n) fun j row i ↦ by
    rw [subsampleFamily_apply, subsampleMatrix_apply]
    congr 1
    ext
    simp

/-- **Exact upsampling WCSS jump formula**: for `1 ≤ r` and any assignment `assign`, the WCSS
increase upon upsampling from level `r` to level `r - 1` equals the sum of squared residuals on the
newly introduced odd columns `col.1 % 2 = 1`. -/
theorem adaptiveWCSS_pred_sub_eq {M k d n r : ℕ} (hr : 1 ≤ r)
    (assign : Fin M → Fin k) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    adaptiveWCSS (r - 1) assign X - adaptiveWCSS r assign X =
      ∑ l : Fin k, ∑ j ∈ clusterSet assign l, ∑ row : Fin d,
        ∑ col ∈ Finset.univ.filter (fun col : Fin (subsampleLen n (r - 1)) ↦ col.1 % 2 = 1),
          (subsampleMatrix (r - 1) (X j) row col -
            upsampleInitMeans r assign X l row col) ^ 2 := by
  have hsum : adaptiveWCSS (r - 1) assign X =
      adaptiveWCSS r assign X +
        ∑ l : Fin k, ∑ j ∈ clusterSet assign l, ∑ row : Fin d,
          ∑ col ∈ Finset.univ.filter (fun col : Fin (subsampleLen n (r - 1)) ↦ col.1 % 2 = 1),
            (subsampleMatrix (r - 1) (X j) row col -
              upsampleInitMeans r assign X l row col) ^ 2 := by
    rw [adaptiveWCSS_apply, adaptiveWCSS_apply, trajPartitionWCSS_eq_sum_entries,
      trajPartitionWCSS_eq_sum_entries, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hC : (clusterSet assign l).Nonempty
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun row _ ↦ ?_
      rw [sum_subsampleLen_pred_eq_even_add_odd hr]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hX : subsampleFamily (r - 1) X j row (liftEvenIdx hr i) =
          subsampleFamily r X j row i := by
        simp only [subsampleFamily_apply, subsampleMatrix_step_eq hr (X j) row i]
      have hm : lloydUpdateMeans (subsampleFamily (r - 1) X) assign l row (liftEvenIdx hr i) =
          lloydUpdateMeans (subsampleFamily r X) assign l row i := by
        rw [← upsampleInitMeans_def, upsampleInitMeans_even_eq hr assign X hC row i]
      rw [hX, hm]
    · have hC0 : clusterSet assign l = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      simp [hC0]
  linarith

/-- **WCSS upsampling monotonicity**: for `1 ≤ r` and any assignment `assign`, upsampling from
level `r` to level `r - 1` never decreases `adaptiveWCSS`. -/
theorem adaptiveWCSS_le_pred {M k d n r : ℕ} (hr : 1 ≤ r)
    (assign : Fin M → Fin k) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    adaptiveWCSS r assign X ≤ adaptiveWCSS (r - 1) assign X := by
  have hdiff := adaptiveWCSS_pred_sub_eq hr assign X
  have hnonneg : 0 ≤ adaptiveWCSS (r - 1) assign X - adaptiveWCSS r assign X := by
    rw [hdiff]
    exact Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun row _ ↦ Finset.sum_nonneg fun col _ ↦ sq_nonneg _
  linarith

/-- Coarse-to-fine adaptive refinement step at level `r - 1`: runs one conservative Lloyd step on
`subsampleFamily (r - 1) X` initialized from the coarse assignment `assign`. -/
@[expose] noncomputable def adaptiveRefineStep {M k d n : ℕ} [NeZero k] (r : ℕ)
    (assign : Fin M → Fin k) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    Fin M → Fin k :=
  lloydStep (subsampleFamily (r - 1) X) assign

/-- Unfolding lemma for `adaptiveRefineStep`. -/
lemma adaptiveRefineStep_def {M k d n : ℕ} [NeZero k] (r : ℕ)
    (assign : Fin M → Fin k) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    adaptiveRefineStep r assign X = lloydStep (subsampleFamily (r - 1) X) assign := rfl

/-- Pointwise evaluation of `adaptiveRefineStep`. -/
@[simp, grind =]
lemma adaptiveRefineStep_apply {M k d n : ℕ} [NeZero k] (r : ℕ)
    (assign : Fin M → Fin k) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) (j : Fin M) :
    adaptiveRefineStep r assign X j = lloydStep (subsampleFamily (r - 1) X) assign j := rfl

/-- `adaptiveRefineStep` equals conservative Voronoi reassignment on `subsampleFamily (r - 1) X`
against the Step 3 upsampled centroids `upsampleInitMeans r assign X`. -/
theorem adaptiveRefineStep_eq_voronoi_upsampleInitMeans {M k d n : ℕ} [NeZero k] (r : ℕ)
    (assign : Fin M → Fin k) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    adaptiveRefineStep r assign X =
      lloydAssignConservative (subsampleFamily (r - 1) X) assign
        (upsampleInitMeans r assign X) := by
  rw [adaptiveRefineStep_def, lloydStep_def, upsampleInitMeans_def]

/-- At the final upsampling step (`r = 1`, transitioning to `r - 1 = 0`), `adaptiveRefineStep`
coincides with the full-trajectory Lloyd step `lloydStep X assign`. -/
theorem adaptiveRefineStep_one {M k d n : ℕ} [NeZero k]
    (assign : Fin M → Fin k) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    adaptiveRefineStep 1 assign X = lloydStep X assign := by
  rw [adaptiveRefineStep_def]
  exact apply_family_cast_eq (fun _ Y ↦ lloydStep Y assign) (Nat.div_one n) fun j row i ↦ by
    rw [subsampleFamily_apply, subsampleMatrix_apply]
    congr 1
    ext
    simp

/-- **Adaptive step monotone WCSS descent**: `adaptiveRefineStep r assign X` monotonically
decreases WCSS at level `r - 1`. -/
theorem adaptiveWCSS_refineStep_le {M k d n : ℕ} [NeZero k] (r : ℕ)
    (assign : Fin M → Fin k) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    adaptiveWCSS (r - 1) (adaptiveRefineStep r assign X) X ≤
      adaptiveWCSS (r - 1) assign X := by
  rw [adaptiveWCSS_eq_lloydEnergy, adaptiveWCSS_eq_lloydEnergy, adaptiveRefineStep_def]
  exact lloydEnergy_step_le (subsampleFamily (r - 1) X) assign

/-- **Adaptive step strict WCSS descent**: whenever `adaptiveRefineStep r assign X ≠ assign`,
WCSS at level `r - 1` strictly decreases. -/
theorem adaptiveWCSS_refineStep_lt_of_ne {M k d n : ℕ} [NeZero k] (r : ℕ)
    {assign : Fin M → Fin k} (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ)
    (hne : adaptiveRefineStep r assign X ≠ assign) :
    adaptiveWCSS (r - 1) (adaptiveRefineStep r assign X) X <
      adaptiveWCSS (r - 1) assign X := by
  rw [adaptiveWCSS_eq_lloydEnergy, adaptiveWCSS_eq_lloydEnergy, adaptiveRefineStep_def]
  exact lloydEnergy_step_lt_of_ne (subsampleFamily (r - 1) X) hne

/-- **Finite-step termination of level-`(r - 1)` refinement**: iterating `adaptiveRefineStep r · X`
from any `assign₀` reaches a fixed point within `Fintype.card (Fin M → Fin k)` steps. -/
theorem exists_adaptiveRefineStep_fixed {M k d n : ℕ} [NeZero k] (r : ℕ)
    (assign₀ : Fin M → Fin k) (X : Fin M → Matrix (Fin d) (Fin (n + 1)) ℝ) :
    ∃ t : ℕ, t ≤ Fintype.card (Fin M → Fin k) ∧
      adaptiveRefineStep r ((fun a ↦ adaptiveRefineStep r a X)^[t] assign₀) X =
        (fun a ↦ adaptiveRefineStep r a X)^[t] assign₀ := by
  simpa only [adaptiveRefineStep_def] using
    exists_lloydStep_fixed (subsampleFamily (r - 1) X) assign₀

private lemma frobenius_sq_fin2_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ^ 2 = (A 0 0) ^ 2 + (A 0 1) ^ 2 + ((A 1 0) ^ 2 + (A 1 1) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq A, Matrix.frobenius_real_inner_eq_sum_mul,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

private lemma frobenius_sq_fin2_fin3 (A : Matrix (Fin 2) (Fin 3) ℝ) :
    ‖A‖ ^ 2 = (A 0 0) ^ 2 + (A 0 1) ^ 2 + (A 0 2) ^ 2 +
      ((A 1 0) ^ 2 + (A 1 1) ^ 2 + (A 1 2) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq A, Matrix.frobenius_real_inner_eq_sum_mul,
    Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

private lemma norm_lt_of_sq_lt {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m n ℝ} (h : ‖A‖ ^ 2 < ‖B‖ ^ 2) : ‖A‖ < ‖B‖ := by
  nlinarith [norm_nonneg A, norm_nonneg B]

private lemma lloydStep_fin2_eq_of_sq_lt {M d m : ℕ}
    (Y : Fin M → Matrix (Fin d) (Fin (m + 1)) ℝ) (assign target : Fin M → Fin 2)
    (hlt : ∀ j : Fin M,
      ‖Y j - lloydUpdateMeans Y assign (target j)‖ ^ 2 <
        ‖Y j - lloydUpdateMeans Y assign (1 - target j)‖ ^ 2) :
    lloydStep Y assign = target := by
  funext j
  rw [lloydStep_apply]
  refine lloydAssignConservative_eq_of_strict Y assign _ fun l hl ↦ norm_lt_of_sq_lt ?_
  have h1 : l = 1 - target j := by
    generalize target j = tj at hl ⊢
    fin_cases l <;> fin_cases tj <;> simp_all
  simpa only [h1] using hlt j

private lemma coordOne_fin2_eq_inner_ad (p : EuclideanSpace ℝ (Fin 2)) :
    p 1 = ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

private lemma clusterMean_singleton_local {M d m : ℕ} (j : Fin M)
    (Y : Fin M → Matrix (Fin d) (Fin (m + 1)) ℝ) :
    clusterMean ({j} : Finset (Fin M)) Y = Y j := by
  rw [clusterMean_eq_smul_sum (Finset.singleton_nonempty j) Y, Finset.card_singleton,
    Nat.cast_one, inv_one, one_smul, Finset.sum_singleton]

private lemma clusterMean_pair_apply {M d m : ℕ} {j₁ j₂ : Fin M} (hne : j₁ ≠ j₂)
    (Y : Fin M → Matrix (Fin d) (Fin (m + 1)) ℝ) (r : Fin d) (c : Fin (m + 1)) :
    clusterMean ({j₁, j₂} : Finset (Fin M)) Y r c = (Y j₁ r c + Y j₂ r c) / 2 := by
  have hne_set : ({j₁, j₂} : Finset (Fin M)).Nonempty := ⟨j₁, by simp⟩
  rw [clusterMean_apply_div hne_set Y r c, Finset.card_pair hne, Finset.sum_pair hne]
  norm_num

private noncomputable def witnessPulse (t : ℝ) : ℝ :=
  10 * Real.pi * Real.sin (2 * Real.pi * t)

private noncomputable def witnessDisp (t : ℝ) : ℝ :=
  5 * (1 - Real.cos (2 * Real.pi * t))

private noncomputable def witnessVel (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (witnessPulse t * Real.sin ((Real.pi / 2) * p 1)) •
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private noncomputable def witnessInit : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![4, 0]]

private def witnessAssignZero : Fin 3 → Fin 2 :=
  fun j ↦ if j = 0 then 0 else 1

private def witnessAssignOne : Fin 3 → Fin 2 :=
  fun j ↦ if j = 2 then 1 else 0

private noncomputable def witnessTraj : Fin 3 → Matrix (Fin 2) (Fin 3) ℝ :=
  fun j ↦ trajectoryMatrixGlobal witnessVel 0 1 2 (witnessInit j)

private lemma contDiff_witnessVel : ContDiff ℝ ∞ (Function.uncurry witnessVel) := by
  have hf : ContDiff ℝ ∞ witnessPulse :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hfun : Function.uncurry witnessVel = fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (witnessPulse q.1 * Real.sin ((Real.pi / 2) * L q.2)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    funext ⟨t, p⟩
    have hLp : L p = p 1 := (coordOne_fin2_eq_inner_ad p).symm
    simp [witnessVel, hLp]
  rw [hfun]
  have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ witnessPulse q.1 :=
    hf.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      Real.sin ((Real.pi / 2) * L q.2) :=
    Real.contDiff_sin.comp (contDiff_const.mul (L.contDiff.comp contDiff_snd))
  exact (h1.mul h2).smul contDiff_const

private lemma norm_witnessVel_sub_le (t : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessVel t p - witnessVel t q‖ ≤ (10 * Real.pi * (Real.pi / 2)) * ‖p - q‖ := by
  have hB : (0 : ℝ) ≤ 10 * Real.pi := by positivity
  have hf_bound : |witnessPulse t| ≤ 10 * Real.pi := by
    rw [show witnessPulse t = (10 * Real.pi) * Real.sin (2 * Real.pi * t) from rfl,
      abs_mul, abs_of_nonneg hB]
    exact mul_le_of_le_one_right hB (Real.abs_sin_le_one _)
  have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hsub : witnessVel t p - witnessVel t q =
      (witnessPulse t * (Real.sin ((Real.pi / 2) * p 1) - Real.sin ((Real.pi / 2) * q 1))) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    simp only [witnessVel, ← sub_smul]
    congr 1
    ring
  rw [hsub, norm_smul, he0, mul_one, Real.norm_eq_abs, abs_mul]
  have hsin : |Real.sin ((Real.pi / 2) * p 1) - Real.sin ((Real.pi / 2) * q 1)| ≤
      (Real.pi / 2) * ‖p - q‖ := by
    have h1 : |Real.sin ((Real.pi / 2) * p 1) - Real.sin ((Real.pi / 2) * q 1)| ≤
        |(Real.pi / 2) * p 1 - (Real.pi / 2) * q 1| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_sin.dist_le_mul ((Real.pi / 2) * p 1) ((Real.pi / 2) * q 1)
    have h2 : |(Real.pi / 2) * p 1 - (Real.pi / 2) * q 1| = (Real.pi / 2) * |p 1 - q 1| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have h3 : |p 1 - q 1| ≤ ‖p - q‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p - q) 1
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (by positivity))
  calc |witnessPulse t| * |Real.sin ((Real.pi / 2) * p 1) - Real.sin ((Real.pi / 2) * q 1)|
      ≤ (10 * Real.pi) * ((Real.pi / 2) * ‖p - q‖) :=
        mul_le_mul hf_bound hsin (abs_nonneg _) hB
    _ = (10 * Real.pi * (Real.pi / 2)) * ‖p - q‖ := by ring

private lemma nonautFlowGlobal_witnessVel (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ODE.nonautFlowGlobal witnessVel 0 p₀ t =
      p₀ + (witnessDisp t * Real.sin ((Real.pi / 2) * p₀ 1)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  have hF0 : witnessDisp 0 = 0 := by simp [witnessDisp]
  have hF_deriv : ∀ r : ℝ, HasDerivAt witnessDisp (witnessPulse r) r := fun r ↦ by
    have hlin : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * Real.pi)
    have hcos : HasDerivAt (fun s ↦ Real.cos (2 * Real.pi * s))
        (-Real.sin (2 * Real.pi * r) * (2 * Real.pi)) r :=
      (Real.hasDerivAt_cos (2 * Real.pi * r)).comp r hlin
    have h1 : HasDerivAt witnessDisp
        (5 * (0 - (-Real.sin (2 * Real.pi * r) * (2 * Real.pi)))) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub hcos).const_mul 5
    exact h1.congr_deriv (by simp only [witnessPulse]; ring)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ p₀ + (witnessDisp r * Real.sin ((Real.pi / 2) * p₀ 1)) • e₀
  have hγ0 : γ 0 = p₀ := by simp [γ, hF0]
  have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (witnessVel r (γ r)) r := fun r ↦ by
    have hcoord : γ r 1 = p₀ 1 := by
      simp [γ, e₀, PiLp.add_apply, PiLp.smul_apply]
    have hvec : HasDerivAt γ ((witnessPulse r * Real.sin ((Real.pi / 2) * p₀ 1)) • e₀) r :=
      (((hF_deriv r).mul_const _).smul_const e₀).const_add p₀
    simpa [witnessVel, e₀, hcoord] using hvec
  exact (ODE.eq_nonautFlowGlobal_of_hasDerivAt
    contDiff_witnessVel.continuous norm_witnessVel_sub_le hγ0 hγ_deriv t).symm

private lemma witnessTraj_apply_val (j : Fin 3) (r : Fin 2) (c : Fin 3) :
    witnessTraj j r c =
      if r = 0 then
        if j = 0 then 0
        else if j = 1 then if c = 1 then 10 else 0
        else 4
      else if j = 1 then 1 else 0 := by
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by fin_cases i <;> simp
  have hF_grid : witnessDisp (timeGrid 0 1 2 c) = if c = 1 then 10 else 0 := by
    rcases hfin3 c with rfl | rfl | rfl
    · simp [witnessDisp]
    · have ht1 : timeGrid 0 1 2 1 = 1 / 2 := by simp [timeGrid_apply]
      rw [ht1]
      simp only [↓reduceIte, witnessDisp,
        show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
      norm_num
    · have ht2 : timeGrid 0 1 2 2 = 1 := by simp [timeGrid_apply]
      rw [ht2]
      simp [witnessDisp]
  have hsin_init : Real.sin ((Real.pi / 2) * (witnessInit j) 1) = if j = 1 then 1 else 0 := by
    rcases hfin3 j with rfl | rfl | rfl <;> simp [witnessInit]
  rw [witnessTraj, trajectoryMatrixGlobal_apply, nonautFlowGlobal_witnessVel,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hF_grid, hsin_init]
  fin_cases j <;> fin_cases r <;> fin_cases c <;>
    norm_num [witnessInit, PiLp.single_apply]

/-- **Adaptive vs. full $k$-means non-coincidence witness**: exhibits a $C^\infty$ globally
spatially Lipschitz velocity field `u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)`,
three distinct initial positions `x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)`, the corresponding ODE
trajectory matrices `X j := trajectoryMatrixGlobal u 0 1 2 (x₀ j)` in $\mathbb{R}^{2 \times 3}$
(`d = 2, n = 2`), and common initial `k = 2` assignment `assign₀` such that:
1. Full-trajectory Lloyd clustering at level `r = 0` (`{0, 1, 2}`) is already converged at
   `assign₀` (`{{0}, {1, 2}}`).
2. Subsampled Lloyd clustering at level `r = 1` (`{0, 2}`) transitions in one step from `assign₀`
   to `assign₁` (`{{0, 1}, {2}}`), converges at `assign₁`, exhibits a strict upsampling WCSS jump
   `adaptiveWCSS 1 assign₁ X < adaptiveWCSS 0 assign₁ X`, and remains converged after upsampling to
   `r = 0` (`adaptiveRefineStep 1 assign₁ X = assign₁` and `lloydStep X assign₁ = assign₁`) at a
   genuinely distinct partition and strictly different full-dataset WCSS. -/
theorem adaptive_differs_from_full_witness :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (assign₀ assign₁ : Fin 3 → Fin 2),
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∃ K ≥ 0, ∀ t p q, ‖u t p - u t q‖ ≤ K * ‖p - q‖) ∧
      Function.Injective x₀ ∧
      let X : Fin 3 → Matrix (Fin 2) (Fin 3) ℝ :=
        fun j ↦ trajectoryMatrixGlobal u 0 1 2 (x₀ j)
      lloydStep X assign₀ = assign₀ ∧
        lloydStep (subsampleFamily 1 X) assign₀ = assign₁ ∧
        lloydStep (subsampleFamily 1 X) assign₁ = assign₁ ∧
        adaptiveRefineStep 1 assign₁ X = assign₁ ∧
        lloydStep X assign₁ = assign₁ ∧
        assign₁ ≠ assign₀ ∧
        clusterSet assign₁ 0 ≠ clusterSet assign₀ 0 ∧
        clusterSet assign₁ 0 ≠ clusterSet assign₀ 1 ∧
        adaptiveWCSS 1 assign₁ X < adaptiveWCSS 0 assign₁ X ∧
        lloydEnergy X assign₁ ≠ lloydEnergy X assign₀ := by
  have hinj : Function.Injective witnessInit := fun j₁ j₂ heq ↦ by
    have h01 : witnessInit j₁ 0 = witnessInit j₂ 0 ∧ witnessInit j₁ 1 = witnessInit j₂ 1 :=
      ⟨congrArg (fun v ↦ v 0) heq, congrArg (fun v ↦ v 1) heq⟩
    fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | norm_num [witnessInit] at h01
  refine ⟨witnessVel, witnessInit, witnessAssignZero, witnessAssignOne, contDiff_witnessVel,
    ⟨10 * Real.pi * (Real.pi / 2), by positivity, norm_witnessVel_sub_le⟩, hinj, ?_⟩
  dsimp only
  rw [show (fun j ↦ trajectoryMatrixGlobal witnessVel 0 1 2 (witnessInit j)) = witnessTraj from rfl]
  have hc0_0 : clusterSet witnessAssignZero 0 = {0} := by
    ext j; fin_cases j <;> simp [witnessAssignZero]
  have hc0_1 : clusterSet witnessAssignZero 1 = {1, 2} := by
    ext j; fin_cases j <;> simp [witnessAssignZero]
  have hc1_0 : clusterSet witnessAssignOne 0 = {0, 1} := by
    ext j; fin_cases j <;> simp [witnessAssignOne]
  have hc1_1 : clusterSet witnessAssignOne 1 = {2} := by
    ext j; fin_cases j <;> simp [witnessAssignOne]
  have hpair12 : ∀ {m : ℕ} (Y : Fin 3 → Matrix (Fin 2) (Fin (m + 1)) ℝ) (r : Fin 2)
      (c : Fin (m + 1)), clusterMean ({1, 2} : Finset (Fin 3)) Y r c = (Y 1 r c + Y 2 r c) / 2 :=
    fun Y r c ↦ clusterMean_pair_apply (by decide) Y r c
  have hpair01 : ∀ {m : ℕ} (Y : Fin 3 → Matrix (Fin 2) (Fin (m + 1)) ℝ) (r : Fin 2)
      (c : Fin (m + 1)), clusterMean ({0, 1} : Finset (Fin 3)) Y r c = (Y 0 r c + Y 1 r c) / 2 :=
    fun Y r c ↦ clusterMean_pair_apply (by decide) Y r c
  have hcol1 : subsampleColIdx (n := 2) (r := 1) 1 = 2 := by ext; decide
  have hfin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j ↦ by fin_cases j <;> simp
  have hfull_fixed0 : lloydStep witnessTraj witnessAssignZero = witnessAssignZero :=
    lloydStep_fin2_eq_of_sq_lt witnessTraj witnessAssignZero witnessAssignZero fun j ↦ by
      rw [frobenius_sq_fin2_fin3, frobenius_sq_fin2_fin3]
      rcases hfin3 j with rfl | rfl | rfl <;>
        norm_num [witnessAssignZero, hc0_0, hc0_1,
          clusterMean_singleton_local, hpair12, witnessTraj_apply_val]
  have hsub_step0 :
      lloydStep (subsampleFamily 1 witnessTraj) witnessAssignZero = witnessAssignOne :=
    lloydStep_fin2_eq_of_sq_lt (subsampleFamily 1 witnessTraj)
        witnessAssignZero witnessAssignOne fun j ↦ by
      rw [frobenius_sq_fin2_fin2, frobenius_sq_fin2_fin2]
      rcases hfin3 j with rfl | rfl | rfl <;>
        norm_num [witnessAssignOne, hc0_0, hc0_1,
          clusterMean_singleton_local, hpair12, witnessTraj_apply_val, hcol1]
  have hsub_fixed1 :
      lloydStep (subsampleFamily 1 witnessTraj) witnessAssignOne = witnessAssignOne :=
    lloydStep_fin2_eq_of_sq_lt (subsampleFamily 1 witnessTraj)
        witnessAssignOne witnessAssignOne fun j ↦ by
      rw [frobenius_sq_fin2_fin2, frobenius_sq_fin2_fin2]
      rcases hfin3 j with rfl | rfl | rfl <;>
        norm_num [witnessAssignOne, hc1_0, hc1_1,
          clusterMean_singleton_local, hpair01, witnessTraj_apply_val, hcol1]
  have hfull_fixed1 : lloydStep witnessTraj witnessAssignOne = witnessAssignOne :=
    lloydStep_fin2_eq_of_sq_lt witnessTraj witnessAssignOne witnessAssignOne fun j ↦ by
      rw [frobenius_sq_fin2_fin3, frobenius_sq_fin2_fin3]
      rcases hfin3 j with rfl | rfl | rfl <;>
        norm_num [witnessAssignOne, hc1_0, hc1_1,
          clusterMean_singleton_local, hpair01, witnessTraj_apply_val]
  have hrefine_fixed1 : adaptiveRefineStep 1 witnessAssignOne witnessTraj = witnessAssignOne := by
    rw [adaptiveRefineStep_one, hfull_fixed1]
  have henergy0 : lloydEnergy witnessTraj witnessAssignZero = 71 / 2 := by
    rw [lloydEnergy_eq_sum_frobenius_sq, Fin.sum_univ_three,
      frobenius_sq_fin2_fin3, frobenius_sq_fin2_fin3, frobenius_sq_fin2_fin3]
    norm_num [witnessAssignZero, hc0_0, hc0_1,
      clusterMean_singleton_local, hpair12, witnessTraj_apply_val]
  have henergy1 : lloydEnergy witnessTraj witnessAssignOne = 103 / 2 := by
    rw [lloydEnergy_eq_sum_frobenius_sq, Fin.sum_univ_three,
      frobenius_sq_fin2_fin3, frobenius_sq_fin2_fin3, frobenius_sq_fin2_fin3]
    norm_num [witnessAssignOne, hc1_0, hc1_1,
      clusterMean_singleton_local, hpair01, witnessTraj_apply_val]
  have hwcss_sub1 : adaptiveWCSS 1 witnessAssignOne witnessTraj = 1 := by
    rw [adaptiveWCSS_eq_lloydEnergy, lloydEnergy_eq_sum_frobenius_sq, Fin.sum_univ_three,
      frobenius_sq_fin2_fin2, frobenius_sq_fin2_fin2, frobenius_sq_fin2_fin2]
    norm_num [witnessAssignOne, hc1_0, hc1_1,
      clusterMean_singleton_local, hpair01, witnessTraj_apply_val, hcol1]
  have hjump : adaptiveWCSS 1 witnessAssignOne witnessTraj <
      adaptiveWCSS 0 witnessAssignOne witnessTraj := by
    rw [hwcss_sub1, adaptiveWCSS_zero, henergy1]
    norm_num
  have hne_assign : witnessAssignOne ≠ witnessAssignZero := by
    intro h
    have h1 := congrFun h 1
    simp [witnessAssignZero, witnessAssignOne] at h1
  have hne_c00 : clusterSet witnessAssignOne 0 ≠ clusterSet witnessAssignZero 0 := by
    rw [hc1_0, hc0_0]
    decide
  have hne_c01 : clusterSet witnessAssignOne 0 ≠ clusterSet witnessAssignZero 1 := by
    rw [hc1_0, hc0_1]
    decide
  have hne_energy :
      lloydEnergy witnessTraj witnessAssignOne ≠ lloydEnergy witnessTraj witnessAssignZero := by
    rw [henergy1, henergy0]
    norm_num
  exact ⟨hfull_fixed0, hsub_step0, hsub_fixed1, hrefine_fixed1, hfull_fixed1, hne_assign,
    hne_c00, hne_c01, hjump, hne_energy⟩

end AdaptiveRefinementWCSS

end Papers.arxiv_2212_12647
