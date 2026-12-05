module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Cheng, Benjamin Jarman, Deanna Needell,
   Elizaveta Rebrova, "On block accelerations of quantile randomized Kaczmarz for corrupted
   systems of linear equations", arXiv:2206.12554, https://arxiv.org/abs/2206.12554, DOI:
   https://doi.org/10.1088/1361-6420/aca78a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedKaczmarz
public import TauCeti.Probability.Distributions.Uniform.Finite
public import TauCeti.Probability.Quantile.Finite

/-!
# Definitions and Algorithmic Primitives for Quantile Block Kaczmarz

Core definitions, quantile bridges, accepted row blocks, and iterative update operators for solving
sparsely corrupted linear systems $A x = b^t + b^c$ via quantile-filtered Kaczmarz methods under
standard Lean axioms (`arXiv:2206.12554`).

## Main declarations

* **Sparse corruption**: `Papers.«arxiv-2206.12554».corruptedRows`,
  `Papers.«arxiv-2206.12554».uncorruptedRows`, `Papers.«arxiv-2206.12554».corruptionRate`.
* **Residuals and quantiles**: `Papers.«arxiv-2206.12554».absResidual`,
  `Papers.«arxiv-2206.12554».subresidualQuantile`, `Papers.«arxiv-2206.12554».residualQuantile`,
  `Papers.«arxiv-2206.12554».subresidualQuantile_eq_measure_quantile`,
  `Papers.«arxiv-2206.12554».subresidualQuantile_eq_sort_get`,
  `Papers.«arxiv-2206.12554».lt_card_ge_subresidualQuantile`.
* **Quantile blocks**: `Papers.«arxiv-2206.12554».strictSubresidualBlock`,
  `Papers.«arxiv-2206.12554».strictQuantileBlock`,
  `Papers.«arxiv-2206.12554».IsSubresidualQuantileBlock`,
  `Papers.«arxiv-2206.12554».IsQuantileBlock`,
  `Papers.«arxiv-2206.12554».subresidualQuantileBlock`,
  `Papers.«arxiv-2206.12554».quantileBlock`.
* **Algorithms**: `Papers.«arxiv-2206.12554».quantileABKStepOfBlock`,
  `Papers.«arxiv-2206.12554».quantileABKStrictStep`,
  `Papers.«arxiv-2206.12554».quantileABKStrictIter`,
  `Papers.«arxiv-2206.12554».quantileABKStep`, `Papers.«arxiv-2206.12554».quantileABKIter`,
  `Papers.«arxiv-2206.12554».IsQuantileABKSeq`,
  `Papers.«arxiv-2206.12554».quantileRKRejectStepPMF`,
  `Papers.«arxiv-2206.12554».quantileRKRejectIterPMF`,
  `Papers.«arxiv-2206.12554».quantileRKStepOfBlockPMF`,
  `Papers.«arxiv-2206.12554».quantileRKBlockStepPMF`,
  `Papers.«arxiv-2206.12554».quantileRKBlockIterPMF`,
  `Papers.«arxiv-2206.12554».sampledQABKStepPMF`,
  `Papers.«arxiv-2206.12554».sampledQABKStrictStepPMF`,
  `Papers.«arxiv-2206.12554».sampledQABKIterPMF`,
  `Papers.«arxiv-2206.12554».projectiveBlockStep`,
  `Papers.«arxiv-2206.12554».quantilePBKStep`, `Papers.«arxiv-2206.12554».quantilePBKIter`,
  `Papers.«arxiv-2206.12554».quantilePBKStrictStep`,
  `Papers.«arxiv-2206.12554».IsQuantilePBKSeq`.

## Source correspondence

Corresponds to `arxiv_new.tex` (`arXiv:2206.12554`):
* `\label{sec:notation}`: `corruptedRows`, `uncorruptedRows`, `corruptionRate`, `absResidual`,
  `subresidualQuantile`, `residualQuantile`.
* `\label{sec:background}`: `quantileRKRejectStepPMF`, `quantileRKRejectIterPMF`,
  `quantileRKStepOfBlockPMF`, `quantileRKBlockStepPMF`, `quantileRKBlockIterPMF`.
* `\label{alg:QBRK}`, `\label{sec:proof_main}`, `\label{alg:SQBRK}`, `\label{alg:QPBK}`:
  `strictQuantileBlock`, `IsQuantileBlock`, `quantileBlock`, `quantileABKStep`,
  `IsQuantileABKSeq`, `sampledQABKStepPMF`, `projectiveBlockStep`, `quantilePBKStep`,
  `IsQuantilePBKSeq`.

## Formalization notes

Pseudocode in `\label{alg:QBRK}`, `\label{alg:SQBRK}`, and `\label{alg:QPBK}` writes strict
inequality `< Q_q(x)`, whereas `\label{sec:proof_main}` uses a tie-broken `≤ Q_q(x)` block of
cardinality `⌈q m⌉`; both `strictQuantileBlock` and `IsQuantileBlock` / `quantileBlock` are
formalized.
-/

public section

namespace Papers.arxiv_2206_12554

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator ProbabilityTheory

/-! ### 1. Sparse Corruption Model -/

section SparseCorruption
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Indices of corrupted rows `{i : m | b i ≠ ⟪A.rowLp i, x_star⟫_ℝ}` relative to `x_star`. -/
noncomputable def corruptedRows (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star : EuclideanSpace ℝ n) : Finset m :=
  ({i : m | b i ≠ ⟪A.rowLp i, x_star⟫_ℝ}).toFinite.toFinset

theorem corruptedRows_def (A : Matrix m n ℝ) (b : m → ℝ) (x_star : EuclideanSpace ℝ n) :
    corruptedRows A b x_star = ({i : m | b i ≠ ⟪A.rowLp i, x_star⟫_ℝ}).toFinite.toFinset := by rfl

@[simp, grind =] theorem mem_corruptedRows_iff {A : Matrix m n ℝ} {b : m → ℝ}
    {x_star : EuclideanSpace ℝ n} {i : m} :
    i ∈ corruptedRows A b x_star ↔ b i ≠ ⟪A.rowLp i, x_star⟫_ℝ := by simp [corruptedRows]

/-- Indices of uncorrupted rows `{i : m | b i = ⟪A.rowLp i, x_star⟫_ℝ}` relative to `x_star`. -/
noncomputable def uncorruptedRows (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star : EuclideanSpace ℝ n) : Finset m :=
  ({i : m | b i = ⟪A.rowLp i, x_star⟫_ℝ}).toFinite.toFinset

theorem uncorruptedRows_def (A : Matrix m n ℝ) (b : m → ℝ) (x_star : EuclideanSpace ℝ n) :
    uncorruptedRows A b x_star = ({i : m | b i = ⟪A.rowLp i, x_star⟫_ℝ}).toFinite.toFinset := by rfl

@[simp, grind =] theorem mem_uncorruptedRows_iff {A : Matrix m n ℝ} {b : m → ℝ}
    {x_star : EuclideanSpace ℝ n} {i : m} :
    i ∈ uncorruptedRows A b x_star ↔ b i = ⟪A.rowLp i, x_star⟫_ℝ := by simp [uncorruptedRows]

/-- `uncorruptedRows` and `corruptedRows` are disjoint. -/
theorem disjoint_uncorruptedRows_corruptedRows (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star : EuclideanSpace ℝ n) :
    Disjoint (uncorruptedRows A b x_star) (corruptedRows A b x_star) :=
  Finset.disjoint_left.mpr fun _ hu hc ↦
    (mem_corruptedRows_iff.mp hc) (mem_uncorruptedRows_iff.mp hu)

/-- `uncorruptedRows` and `corruptedRows` partition `Finset.univ`. -/
theorem uncorruptedRows_union_corruptedRows [DecidableEq m] (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star : EuclideanSpace ℝ n) :
    uncorruptedRows A b x_star ∪ corruptedRows A b x_star = Finset.univ := by ext i; simp [em]

/-- The cardinalities of `uncorruptedRows` and `corruptedRows` sum to `Fintype.card m`. -/
theorem card_uncorruptedRows_add_card_corruptedRows (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star : EuclideanSpace ℝ n) :
    (uncorruptedRows A b x_star).card + (corruptedRows A b x_star).card = Fintype.card m := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_uncorruptedRows_corruptedRows A b x_star),
    uncorruptedRows_union_corruptedRows, Finset.card_univ]

/-- Fraction of corrupted rows `|(corruptedRows A b x_star)| / |m|`. -/
noncomputable def corruptionRate (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star : EuclideanSpace ℝ n) : ℝ :=
  ((corruptedRows A b x_star).card : ℝ) / (Fintype.card m : ℝ)

theorem corruptionRate_def (A : Matrix m n ℝ) (b : m → ℝ) (x_star : EuclideanSpace ℝ n) :
    corruptionRate A b x_star = ((corruptedRows A b x_star).card : ℝ) / (Fintype.card m : ℝ) :=
  by rfl

/-- `corruptionRate` is nonnegative. -/
theorem corruptionRate_nonneg (A : Matrix m n ℝ) (b : m → ℝ) (x_star : EuclideanSpace ℝ n) :
    0 ≤ corruptionRate A b x_star := by rw [corruptionRate_def]; positivity

/-- `corruptionRate` is at most `1`. -/
theorem corruptionRate_le_one (A : Matrix m n ℝ) (b : m → ℝ) (x_star : EuclideanSpace ℝ n) :
    corruptionRate A b x_star ≤ 1 := by
  rw [corruptionRate_def]; rcases eq_or_ne (Fintype.card m) 0 with h0 | hne
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))]
    exact_mod_cast (corruptedRows A b x_star).card_le_univ

/-- For `[Nonempty m]`, `|corruptedRows| = corruptionRate * |m|`. -/
theorem card_corruptedRows_eq_mul [Nonempty m] (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star : EuclideanSpace ℝ n) :
    ((corruptedRows A b x_star).card : ℝ) = corruptionRate A b x_star * (Fintype.card m : ℝ) := by
  rw [corruptionRate_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- For `[Nonempty m]`, `|uncorruptedRows| = (1 - corruptionRate) * |m|`. -/
theorem card_uncorruptedRows_eq_mul [Nonempty m] (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star : EuclideanSpace ℝ n) :
    ((uncorruptedRows A b x_star).card : ℝ) =
      (1 - corruptionRate A b x_star) * (Fintype.card m : ℝ) := by
  have hsum : ((uncorruptedRows A b x_star).card : ℝ) + ((corruptedRows A b x_star).card : ℝ) =
      (Fintype.card m : ℝ) := by
    exact_mod_cast card_uncorruptedRows_add_card_corruptedRows A b x_star
  linarith [card_corruptedRows_eq_mul A b x_star]

end SparseCorruption

/-! ### 2. Absolute Residual & Empirical $q$-Quantiles -/

section ResidualsAndQuantiles
variable {m n : Type*}

/-- Absolute residual entry `|⟪A.rowLp i, x⟫_ℝ - b i|` of row `i` at iterate `x`. -/
noncomputable def absResidual [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : EuclideanSpace ℝ n)
    (i : m) : ℝ := |⟪A.rowLp i, x⟫_ℝ - b i|

theorem absResidual_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : EuclideanSpace ℝ n) :
    absResidual A b x = fun i ↦ |⟪A.rowLp i, x⟫_ℝ - b i| := by rfl

@[simp, grind =] theorem absResidual_apply [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (x : EuclideanSpace ℝ n) (i : m) : absResidual A b x i = |⟪A.rowLp i, x⟫_ℝ - b i| := by rfl

theorem absResidual_nonneg [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : EuclideanSpace ℝ n)
    (i : m) : 0 ≤ absResidual A b x i := abs_nonneg _

theorem absResidual_symm [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : EuclideanSpace ℝ n)
    (i : m) : |b i - ⟪A.rowLp i, x⟫_ℝ| = absResidual A b x i := abs_sub_comm _ _

/-- On `uncorruptedRows`, `absResidual A b x i = |⟪A.rowLp i, x - x_star⟫_ℝ|`. -/
theorem absResidual_eq_of_mem_uncorruptedRows [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) {x_star : EuclideanSpace ℝ n} (x : EuclideanSpace ℝ n) {i : m}
    (hi : i ∈ uncorruptedRows A b x_star) :
    absResidual A b x i = |⟪A.rowLp i, x - x_star⟫_ℝ| := by
  rw [absResidual_apply, mem_uncorruptedRows_iff.mp hi, ← inner_sub_right]

/-- For `S.Nonempty` and `q ≤ 1`, `{v ∈ S.image r | q * |S| ≤ |{i ∈ S : r i ≤ v}|}` is nonempty. -/
theorem nonempty_subresidualCrossing (r : m → ℝ) {S : Finset m} (hS : S.Nonempty) {q : ℝ}
    (hq : q ≤ 1) :
    ((S.image r).filter fun v ↦
      q * (S.card : ℝ) ≤ ((S.filter fun i ↦ r i ≤ v).card : ℝ)).Nonempty := by
  refine ⟨(S.image r).max' (hS.image r), Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ?_⟩⟩
  have hall : S.filter (fun i ↦ r i ≤ (S.image r).max' (hS.image r)) = S :=
    Finset.filter_eq_self.mpr fun i hi ↦ Finset.le_max' _ _ (Finset.mem_image_of_mem r hi)
  rw [hall]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) hq

/-- Empirical `q`-quantile of `r : m → ℝ` over `S : Finset m`. -/
noncomputable def subresidualQuantile (r : m → ℝ) (S : Finset m) (q : ℝ) : ℝ :=
  if hS : S.Nonempty then
    if 0 < q then
      if hq1 : q ≤ 1 then
        ((S.image r).filter fun v ↦
          q * (S.card : ℝ) ≤ ((S.filter fun i ↦ r i ≤ v).card : ℝ)).min'
          (nonempty_subresidualCrossing r hS hq1)
      else (S.image r).max' (hS.image r)
    else 0
  else 0

theorem subresidualQuantile_def (r : m → ℝ) {S : Finset m} (hS : S.Nonempty) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) :
    subresidualQuantile r S q =
      ((S.image r).filter fun v ↦
        q * (S.card : ℝ) ≤ ((S.filter fun i ↦ r i ≤ v).card : ℝ)).min'
        (nonempty_subresidualCrossing r hS hq1) := by simp [subresidualQuantile, hS, hq0, hq1]

@[simp, grind =] theorem subresidualQuantile_empty (r : m → ℝ) (q : ℝ) :
    subresidualQuantile r (∅ : Finset m) q = 0 := by simp [subresidualQuantile]

theorem subresidualQuantile_of_nonpos (r : m → ℝ) (S : Finset m) {q : ℝ} (hq : q ≤ 0) :
    subresidualQuantile r S q = 0 := by simp [subresidualQuantile, not_lt.mpr hq]

@[simp, grind =] theorem subresidualQuantile_zero (r : m → ℝ) (S : Finset m) :
    subresidualQuantile r S 0 = 0 := subresidualQuantile_of_nonpos r S le_rfl

theorem subresidualQuantile_of_gt_one (r : m → ℝ) {S : Finset m} (hS : S.Nonempty) {q : ℝ}
    (hq : 1 < q) : subresidualQuantile r S q = (S.image r).max' (hS.image r) := by
  simp [subresidualQuantile, hS, zero_lt_one.trans hq, not_le.mpr hq]

theorem subresidualQuantile_mem_image (r : m → ℝ) {S : Finset m} (hS : S.Nonempty) {q : ℝ}
    (hq : 0 < q) : subresidualQuantile r S q ∈ S.image r := by
  by_cases hq1 : q ≤ 1
  · rw [subresidualQuantile_def r hS hq hq1]; exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
  · rw [subresidualQuantile_of_gt_one r hS (not_le.mp hq1)]; exact Finset.max'_mem _ _

theorem subresidualQuantile_nonneg {r : m → ℝ} {S : Finset m} (hr : ∀ i ∈ S, 0 ≤ r i) (q : ℝ) :
    0 ≤ subresidualQuantile r S q := by
  by_cases hS : S.Nonempty
  · by_cases hq : 0 < q
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (subresidualQuantile_mem_image r hS hq)
      exact heq ▸ hr i hi
    · simp [subresidualQuantile_of_nonpos r S (not_lt.mp hq)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, subresidualQuantile_empty]

/-- Weak lower cumulative count bound `q * |S| ≤ |{i ∈ S : r i ≤ subresidualQuantile r S q}|`. -/
theorem le_card_le_subresidualQuantile (r : m → ℝ) {S : Finset m} (hS : S.Nonempty) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    q * (S.card : ℝ) ≤ ((S.filter fun i ↦ r i ≤ subresidualQuantile r S q).card : ℝ) := by
  have hmem := Finset.min'_mem _ (nonempty_subresidualCrossing r hS hq1)
  rw [← subresidualQuantile_def r hS hq0 hq1] at hmem; exact (Finset.mem_filter.mp hmem).2

/-- Strict lower cumulative count bound `|{i ∈ S : r i < subresidualQuantile r S q}| < q * |S|`. -/
theorem card_lt_subresidualQuantile_lt (r : m → ℝ) {S : Finset m} (hS : S.Nonempty) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ((S.filter fun i ↦ r i < subresidualQuantile r S q).card : ℝ) < q * (S.card : ℝ) := by
  by_contra! hge
  set Q := subresidualQuantile r S q
  have hpos : 0 < ((S.filter fun i ↦ r i < Q).card : ℝ) :=
    (mul_pos hq0 (Nat.cast_pos.mpr hS.card_pos)).trans_le hge
  obtain ⟨i₀, hi₀⟩ : (S.filter fun i ↦ r i < Q).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  let B := (S.image r).filter (· < Q)
  have hB : B.Nonempty := ⟨r i₀, Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem r (Finset.mem_filter.mp hi₀).1, (Finset.mem_filter.mp hi₀).2⟩⟩
  let y := B.max' hB
  have hy_lt : y < Q := (Finset.mem_filter.mp (B.max'_mem hB)).2
  have hfilt : S.filter (fun i ↦ r i ≤ y) = S.filter (fun i ↦ r i < Q) := by
    ext i; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hiS, hle⟩ ↦ ⟨hiS, hle.trans_lt hy_lt⟩, fun ⟨hiS, hlt⟩ ↦
      ⟨hiS, B.le_max' (r i) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem r hiS, hlt⟩)⟩⟩
  have hQ_le : Q ≤ y := by
    rw [show Q = subresidualQuantile r S q from rfl, subresidualQuantile_def r hS hq0 hq1]
    exact Finset.min'_le _ y (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (B.max'_mem hB)).1, by rwa [hfilt]⟩)
  exact hy_lt.not_ge hQ_le

/-- Cumulative-crossing characterization of `subresidualQuantile` for `0 < q ≤ 1`. -/
theorem subresidualQuantile_eq_iff (r : m → ℝ) {S : Finset m} (hS : S.Nonempty) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) {v : ℝ} :
    subresidualQuantile r S q = v ↔
      ((S.filter fun i ↦ r i < v).card : ℝ) < q * (S.card : ℝ) ∧
        q * (S.card : ℝ) ≤ ((S.filter fun i ↦ r i ≤ v).card : ℝ) := by
  refine ⟨fun h ↦ h ▸ ⟨card_lt_subresidualQuantile_lt r hS hq0 hq1,
    le_card_le_subresidualQuantile r hS hq0 hq1⟩, fun ⟨hlt, hle⟩ ↦ le_antisymm ?_ ?_⟩
  · by_contra! hgt
    have hcard : ((S.filter fun i ↦ r i ≤ v).card : ℝ) ≤
        ((S.filter fun i ↦ r i < subresidualQuantile r S q).card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi).1, LE.le.trans_lt (Finset.mem_filter.mp hi).2 hgt⟩
    exact (card_lt_subresidualQuantile_lt r hS hq0 hq1).not_ge (hle.trans hcard)
  · by_contra! hlt'
    have hcard : ((S.filter fun i ↦ r i ≤ subresidualQuantile r S q).card : ℝ) ≤
        ((S.filter fun i ↦ r i < v).card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi).1, LE.le.trans_lt (Finset.mem_filter.mp hi).2 hlt'⟩
    exact hlt.not_ge ((le_card_le_subresidualQuantile r hS hq0 hq1).trans hcard)

/-- Strict upper-tail count bound `(1 - q) * |S| < |{i ∈ S : subresidualQuantile r S q ≤ r i}|`. -/
theorem lt_card_ge_subresidualQuantile (r : m → ℝ) {S : Finset m} (hS : S.Nonempty) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (1 - q) * (S.card : ℝ) < ((S.filter fun i ↦ subresidualQuantile r S q ≤ r i).card : ℝ) := by
  have hpart := S.card_filter_add_card_filter_not (fun i ↦ r i < subresidualQuantile r S q)
  have hnot : (S.filter fun i ↦ ¬ r i < subresidualQuantile r S q) =
      S.filter (fun i ↦ subresidualQuantile r S q ≤ r i) := by ext i; simp [not_lt]
  rw [hnot] at hpart
  have hreal : ((S.filter fun i ↦ r i < subresidualQuantile r S q).card : ℝ) +
      ((S.filter fun i ↦ subresidualQuantile r S q ≤ r i).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hpart
  linarith [card_lt_subresidualQuantile_lt r hS hq0 hq1]

/-- Bridge to `MeasureTheory.Measure.quantile` on `ProbabilityTheory.uniformOn (S : Set m)`. -/
theorem subresidualQuantile_eq_measure_quantile [MeasurableSpace m] [MeasurableSingletonClass m]
    (r : m → ℝ) {S : Finset m} (hS : S.Nonempty) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    subresidualQuantile r S q = ((ProbabilityTheory.uniformOn (S : Set m)).map r).quantile q := by
  let μ0 : Measure m := ProbabilityTheory.uniformOn (S : Set m)
  have hprob0 : IsProbabilityMeasure μ0 := isProbabilityMeasure_uniformOn S.finite_toSet hS
  let μ : Measure ℝ := μ0.map r
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (S.aemeasurable_uniformOn_finset r)).mpr hprob0
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  symm; rw [(μ.quantile_eq_iff_of_ae_mem_finset (S.ae_mem_image_map_uniformOn_finset r) hq)]
  refine ⟨⟨subresidualQuantile_mem_image r hS hq.1, ?_⟩, fun y hy ↦ ?_⟩
  · rw [S.cdf_map_uniformOn_finset hS r, le_div_iff₀ hpos]
    exact le_card_le_subresidualQuantile r hS hq.1 hq.2.le
  · rw [subresidualQuantile_def r hS hq.1 hq.2.le]
    refine Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy.1, ?_⟩)
    have hcdf := hy.2; rwa [S.cdf_map_uniformOn_finset hS r, le_div_iff₀ hpos] at hcdf

private lemma pairwise_le_getElem {L : List ℝ} (hL : L.Pairwise (· ≤ ·)) {a b : ℕ} (hab : a ≤ b)
    (hb : b < L.length) : L[a]'(hab.trans_lt hb) ≤ L[b] := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hL a b (hab.trans_lt hb) hb hlt

private lemma card_filter_eq_length_filter_sort (r : m → ℝ) (S : Finset m) (p : ℝ → Prop)
    [DecidablePred p] :
    (S.filter fun i ↦ p (r i)).card = (((S.val.map r).sort (· ≤ ·)).filter p).length := by
  set L := (S.val.map r).sort (· ≤ ·)
  have hLM : (L : Multiset ℝ) = S.val.map r := Multiset.sort_eq (S.val.map r) (· ≤ ·)
  calc (S.filter fun i ↦ p (r i)).card = (Multiset.filter (p ∘ r) S.val).card := rfl
    _ = (Multiset.filter p (S.val.map r)).card := by rw [Multiset.filter_map, Multiset.card_map]
    _ = (Multiset.filter p (L : Multiset ℝ)).card := by rw [hLM]
    _ = (L.filter p).length := by rw [Multiset.filter_coe, Multiset.coe_card]

/-- Order-statistic characterization at 0-based index `⌈q * |S|⌉₊ - 1` of `(S.val.map r).sort`. -/
theorem subresidualQuantile_eq_sort_get (r : m → ℝ) {S : Finset m} (hS : S.Nonempty) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    let L := (S.val.map r).sort (· ≤ ·)
    have hk : Nat.ceil (q * (S.card : ℝ)) - 1 < L.length := by
      have hpos : 0 < Nat.ceil (q * (S.card : ℝ)) :=
        Nat.ceil_pos.mpr (mul_pos hq0 (Nat.cast_pos.mpr hS.card_pos))
      have hle : Nat.ceil (q * (S.card : ℝ)) ≤ S.card :=
        Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hq1)
      have hlen : L.length = S.card := by simp [L]
      omega
    subresidualQuantile r S q = L[Nat.ceil (q * (S.card : ℝ)) - 1] := by
  set L := (S.val.map r).sort (· ≤ ·); set k := Nat.ceil (q * (S.card : ℝ))
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (mul_pos hq0 (Nat.cast_pos.mpr hS.card_pos))
  have hlen : L.length = S.card := by simp [L]
  have hk_le : k ≤ L.length :=
    hlen ▸ Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hq1)
  have hk_idx : k - 1 < L.length := by omega
  have hpw : L.Pairwise (· ≤ ·) := (S.val.map r).pairwise_sort (· ≤ ·)
  set v := L[k - 1]
  rw [subresidualQuantile_eq_iff r hS hq0 hq1]
  refine ⟨Nat.lt_ceil.mp ?_, Nat.ceil_le.mp ?_⟩
  · rw [card_filter_eq_length_filter_sort r S (· < v)]
    have hsplit : L = L.take (k - 1) ++ L.drop (k - 1) := (List.take_append_drop (k - 1) L).symm
    have hdrop : (L.drop (k - 1)).filter (· < v) = [] := by
      rw [List.filter_eq_nil_iff]; intro y hy
      obtain ⟨j, hj_len, rfl⟩ := List.getElem_of_mem hy
      simp only [List.getElem_drop, decide_eq_true_eq, not_lt]
      exact pairwise_le_getElem hpw (Nat.le_add_right (k - 1) j) (by simp at hj_len; omega)
    calc (L.filter (· < v)).length
        = ((L.take (k - 1) ++ L.drop (k - 1)).filter (· < v)).length := by rw [← hsplit]
      _ = ((L.take (k - 1)).filter (· < v)).length := by
          rw [List.filter_append, hdrop, List.append_nil]
      _ ≤ (L.take (k - 1)).length := List.length_filter_le _ _
      _ ≤ k - 1 := List.length_take_le (k - 1) L
      _ < k := by omega
  · rw [card_filter_eq_length_filter_sort r S (· ≤ v)]
    have hsplit : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
    have htake : (L.take k).filter (· ≤ v) = L.take k := by
      rw [List.filter_eq_self]; intro y hy
      obtain ⟨j, hj_len, rfl⟩ := List.getElem_of_mem hy
      simp only [List.length_take] at hj_len
      simp only [List.getElem_take, decide_eq_true_eq]
      exact pairwise_le_getElem hpw (by omega) hk_idx
    calc k = (L.take k).length := (List.length_take_of_le hk_le).symm
      _ = ((L.take k).filter (· ≤ v)).length := by rw [htake]
      _ ≤ ((L.take k).filter (· ≤ v)).length + ((L.drop k).filter (· ≤ v)).length :=
          Nat.le_add_right _ _
      _ = ((L.take k ++ L.drop k).filter (· ≤ v)).length := by
          rw [List.filter_append, List.length_append]
      _ = (L.filter (· ≤ v)).length := by rw [← hsplit]

/-- Empirical `q`-quantile `Q_q(x)` of the full absolute residual `absResidual A b x`. -/
noncomputable def residualQuantile [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ n) : ℝ := subresidualQuantile (absResidual A b x) Finset.univ q

theorem residualQuantile_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ n) :
    residualQuantile A b q x = subresidualQuantile (absResidual A b x) Finset.univ q := by rfl

theorem residualQuantile_nonneg [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ n) : 0 ≤ residualQuantile A b q x :=
  subresidualQuantile_nonneg (fun i _ ↦ absResidual_nonneg A b x i) q

theorem residualQuantile_eq_measure_quantile [Fintype m] [Nonempty m] [Fintype n]
    [MeasurableSpace m] [MeasurableSingletonClass m] (A : Matrix m n ℝ) (b : m → ℝ) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ n) :
    residualQuantile A b q x =
      ((ProbabilityTheory.uniformOn (Set.univ : Set m)).map (absResidual A b x)).quantile q := by
  simpa [residualQuantile_def] using
    subresidualQuantile_eq_measure_quantile (absResidual A b x) Finset.univ_nonempty hq

theorem card_lt_residualQuantile_lt [Fintype m] [Nonempty m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : EuclideanSpace ℝ n) :
    ((Finset.univ.filter fun i ↦ absResidual A b x i < residualQuantile A b q x).card : ℝ) <
      q * (Fintype.card m : ℝ) := by
  rw [residualQuantile_def, ← Finset.card_univ]
  exact card_lt_subresidualQuantile_lt (absResidual A b x) Finset.univ_nonempty hq0 hq1

theorem le_card_le_residualQuantile [Fintype m] [Nonempty m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : EuclideanSpace ℝ n) :
    q * (Fintype.card m : ℝ) ≤
      ((Finset.univ.filter fun i ↦ absResidual A b x i ≤ residualQuantile A b q x).card : ℝ) := by
  rw [residualQuantile_def, ← Finset.card_univ]
  exact le_card_le_subresidualQuantile (absResidual A b x) Finset.univ_nonempty hq0 hq1

theorem lt_card_ge_residualQuantile [Fintype m] [Nonempty m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : EuclideanSpace ℝ n) :
    (1 - q) * (Fintype.card m : ℝ) <
      ((Finset.univ.filter fun i ↦ residualQuantile A b q x ≤ absResidual A b x i).card : ℝ) := by
  rw [residualQuantile_def, ← Finset.card_univ]
  exact lt_card_ge_subresidualQuantile (absResidual A b x) Finset.univ_nonempty hq0 hq1

theorem le_card_ge_residualQuantile [Fintype m] [Nonempty m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : EuclideanSpace ℝ n) :
    (1 - q) * (Fintype.card m : ℝ) ≤
      ((Finset.univ.filter fun i ↦ residualQuantile A b q x ≤ absResidual A b x i).card : ℝ) := by
  rcases eq_or_lt_of_le hq0 with rfl | hpos
  · have hall : (Finset.univ.filter fun i ↦
        residualQuantile A b 0 x ≤ absResidual A b x i) = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ ↦ by
        rw [residualQuantile_def, subresidualQuantile_zero]; exact absResidual_nonneg A b x i
    rw [hall]; simp
  · exact (lt_card_ge_residualQuantile A b hpos hq1 x).le

end ResidualsAndQuantiles

/-! ### 3. Accepted Quantile Blocks -/

section QuantileBlocks
variable {m n : Type*}

/-- Strict subresidual block `{i ∈ S | r i < subresidualQuantile r S q}`. -/
noncomputable def strictSubresidualBlock (r : m → ℝ) (S : Finset m) (q : ℝ) : Finset m :=
  S.filter fun i ↦ r i < subresidualQuantile r S q

theorem strictSubresidualBlock_def (r : m → ℝ) (S : Finset m) (q : ℝ) :
    strictSubresidualBlock r S q = S.filter fun i ↦ r i < subresidualQuantile r S q := by rfl

@[simp, grind =] theorem mem_strictSubresidualBlock_iff {r : m → ℝ} {S : Finset m} {q : ℝ} {i : m} :
    i ∈ strictSubresidualBlock r S q ↔ i ∈ S ∧ r i < subresidualQuantile r S q := Finset.mem_filter

/-- Strict full-residual block `{i : m | absResidual A b x i < residualQuantile A b q x}`. -/
noncomputable def strictQuantileBlock [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : ℝ) (x : EuclideanSpace ℝ n) : Finset m :=
  strictSubresidualBlock (absResidual A b x) Finset.univ q

theorem strictQuantileBlock_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ n) :
    strictQuantileBlock A b q x = strictSubresidualBlock (absResidual A b x) Finset.univ q := by rfl

@[simp, grind =] theorem mem_strictQuantileBlock_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {q : ℝ} {x : EuclideanSpace ℝ n} {i : m} :
    i ∈ strictQuantileBlock A b q x ↔ absResidual A b x i < residualQuantile A b q x := by
  simp [strictQuantileBlock_def, residualQuantile_def]

/-- Predicate characterizing a tie-broken block `τ ⊆ S` of exact cardinality `⌈q * |S|⌉₊`. -/
def IsSubresidualQuantileBlock (r : m → ℝ) (S : Finset m) (q : ℝ) (τ : Finset m) : Prop :=
  τ ⊆ S ∧ τ.card = Nat.ceil (q * (S.card : ℝ)) ∧
    (∀ i ∈ τ, r i ≤ subresidualQuantile r S q) ∧
    (∀ i ∈ S, r i < subresidualQuantile r S q → i ∈ τ)

theorem isSubresidualQuantileBlock_def (r : m → ℝ) (S : Finset m) (q : ℝ) (τ : Finset m) :
    IsSubresidualQuantileBlock r S q τ ↔
      τ ⊆ S ∧ τ.card = Nat.ceil (q * (S.card : ℝ)) ∧
        (∀ i ∈ τ, r i ≤ subresidualQuantile r S q) ∧
        (∀ i ∈ S, r i < subresidualQuantile r S q → i ∈ τ) := by rfl

@[simp, grind =] theorem isSubresidualQuantileBlock_iff {r : m → ℝ} {S : Finset m} {q : ℝ}
    {τ : Finset m} :
    IsSubresidualQuantileBlock r S q τ ↔
      τ ⊆ S ∧ τ.card = Nat.ceil (q * (S.card : ℝ)) ∧
        (∀ i ∈ τ, r i ≤ subresidualQuantile r S q) ∧
        (∀ i ∈ S, r i < subresidualQuantile r S q → i ∈ τ) := by rfl

/-- Existence of a tie-broken subresidual quantile block for `S.Nonempty` and `q ∈ Set.Ioc 0 1`. -/
theorem exists_isSubresidualQuantileBlock (r : m → ℝ) {S : Finset m} (hS : S.Nonempty) {q : ℝ}
    (hq : q ∈ Set.Ioc 0 1) : ∃ τ : Finset m, IsSubresidualQuantileBlock r S q τ := by
  classical
  set Q := subresidualQuantile r S q
  let S_lt := S.filter fun i ↦ r i < Q; let S_le := S.filter fun i ↦ r i ≤ Q
  have hsub : S_lt ⊆ S_le := fun i hi ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.le⟩
  have hlt_k : S_lt.card ≤ Nat.ceil (q * (S.card : ℝ)) :=
    (Nat.lt_ceil.mpr (card_lt_subresidualQuantile_lt r hS hq.1 hq.2)).le
  have hk_le : Nat.ceil (q * (S.card : ℝ)) ≤ S_le.card :=
    Nat.ceil_le.mpr (le_card_le_subresidualQuantile r hS hq.1 hq.2)
  have hsdiff : Nat.ceil (q * (S.card : ℝ)) - S_lt.card ≤ (S_le \ S_lt).card := by
    rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hsdiff
  refine ⟨S_lt ∪ T, Finset.union_subset (Finset.filter_subset _ S)
    (hT_sub.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ S))), ?_, ?_,
    fun i hi hlt ↦ Finset.mem_union_left T (Finset.mem_filter.mpr ⟨hi, hlt⟩)⟩
  · have hdisj : Disjoint S_lt T :=
      Finset.disjoint_left.mpr fun i hi_lt hiT ↦ (Finset.mem_sdiff.mp (hT_sub hiT)).2 hi_lt
    rw [Finset.card_union_of_disjoint hdisj, hT_card, Nat.add_sub_of_le hlt_k]
  · intro i hi; rcases Finset.mem_union.mp hi with hi_lt | hiT
    · exact (Finset.mem_filter.mp hi_lt).2.le
    · exact (Finset.mem_filter.mp (Finset.sdiff_subset (hT_sub hiT))).2

/-- Full-residual tie-broken `⌈q * |m|⌉₊`-smallest block predicate at iterate `x`. -/
def IsQuantileBlock [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ n) (τ : Finset m) : Prop :=
  IsSubresidualQuantileBlock (absResidual A b x) Finset.univ q τ

theorem isQuantileBlock_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ n) (τ : Finset m) :
    IsQuantileBlock A b q x τ ↔
      IsSubresidualQuantileBlock (absResidual A b x) Finset.univ q τ := by rfl

@[simp, grind =] theorem isQuantileBlock_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {q : ℝ} {x : EuclideanSpace ℝ n} {τ : Finset m} :
    IsQuantileBlock A b q x τ ↔
      τ.card = Nat.ceil (q * (Fintype.card m : ℝ)) ∧
        (∀ i ∈ τ, absResidual A b x i ≤ residualQuantile A b q x) ∧
        (∀ i : m, absResidual A b x i < residualQuantile A b q x → i ∈ τ) := by
  simp [IsQuantileBlock, residualQuantile_def]

theorem exists_isQuantileBlock [Fintype m] [Nonempty m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (x : EuclideanSpace ℝ n) :
    ∃ τ : Finset m, IsQuantileBlock A b q x τ :=
  exists_isSubresidualQuantileBlock (absResidual A b x) Finset.univ_nonempty hq

theorem IsQuantileBlock.card_ge [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {q : ℝ}
    {x : EuclideanSpace ℝ n} {τ : Finset m} (hτ : IsQuantileBlock A b q x τ) :
    q * (Fintype.card m : ℝ) ≤ (τ.card : ℝ) := by
  rw [(isQuantileBlock_iff.mp hτ).1]; exact Nat.le_ceil _

theorem IsQuantileBlock.nonempty [Fintype m] [Nonempty m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {q : ℝ} {x : EuclideanSpace ℝ n} {τ : Finset m} (hτ : IsQuantileBlock A b q x τ) (hq : 0 < q) :
    τ.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro hempty
  have hpos : 0 < q * (Fintype.card m : ℝ) := mul_pos hq (Nat.cast_pos.mpr Fintype.card_pos)
  have hle := hτ.card_ge; simp [hempty] at hle; linarith

/-- Canonical deterministic tie-broken selector on `[LinearOrder m]`. -/
noncomputable def subresidualQuantileBlock [LinearOrder m] (r : m → ℝ) (S : Finset m)
    (q : ℝ) : Finset m :=
  let Q := subresidualQuantile r S q; let S_lt := S.filter fun i ↦ r i < Q
  S_lt ∪ (((S.filter fun i ↦ r i = Q).sort (· ≤ ·)).take
    (Nat.ceil (q * (S.card : ℝ)) - S_lt.card)).toFinset

theorem subresidualQuantileBlock_def [LinearOrder m] (r : m → ℝ) (S : Finset m) (q : ℝ) :
    subresidualQuantileBlock r S q =
      (S.filter fun i ↦ r i < subresidualQuantile r S q) ∪
        (((S.filter fun i ↦ r i = subresidualQuantile r S q).sort (· ≤ ·)).take
          (Nat.ceil (q * (S.card : ℝ)) -
            (S.filter fun i ↦ r i < subresidualQuantile r S q).card)).toFinset := by rfl

/-- For `S.Nonempty` and `q ∈ Set.Ioc 0 1`, `subresidualQuantileBlock` satisfies
`IsSubresidualQuantileBlock`. -/
theorem isSubresidualQuantileBlock_subresidualQuantileBlock [LinearOrder m] (r : m → ℝ)
    {S : Finset m} (hS : S.Nonempty) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) :
    IsSubresidualQuantileBlock r S q (subresidualQuantileBlock r S q) := by
  set Q := subresidualQuantile r S q
  let S_lt := S.filter fun i ↦ r i < Q; let S_eq := S.filter fun i ↦ r i = Q
  let d := Nat.ceil (q * (S.card : ℝ)) - S_lt.card
  let T := ((S_eq.sort (· ≤ ·)).take d).toFinset
  have hT_sub : T ⊆ S_eq := fun i hi ↦
    (S_eq.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))
  have hdisj : Disjoint S_lt S_eq := Finset.disjoint_left.mpr fun i hlt heq ↦
    ((Finset.mem_filter.mp hlt).2).ne (Finset.mem_filter.mp heq).2
  have hunion : S_lt ∪ S_eq = S.filter (fun i ↦ r i ≤ Q) := by
    ext i; simp only [S_lt, S_eq, Finset.mem_union, Finset.mem_filter, le_iff_lt_or_eq]; tauto
  have hd_le : d ≤ S_eq.card := by
    have hcard_le : Nat.ceil (q * (S.card : ℝ)) ≤ S_lt.card + S_eq.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      exact Nat.ceil_le.mpr (le_card_le_subresidualQuantile r hS hq.1 hq.2)
    omega
  have hlt_k : S_lt.card ≤ Nat.ceil (q * (S.card : ℝ)) :=
    (Nat.lt_ceil.mpr (card_lt_subresidualQuantile_lt r hS hq.1 hq.2)).le
  have hT_card : T.card = d := by
    rw [List.toFinset_card_of_nodup ((S_eq.sort_nodup (· ≤ ·)).take),
      List.length_take_of_le (by simpa [Finset.length_sort] using hd_le)]
  change IsSubresidualQuantileBlock r S q (S_lt ∪ T)
  refine ⟨Finset.union_subset (Finset.filter_subset _ S) (hT_sub.trans (Finset.filter_subset _ S)),
    ?_, ?_, fun i hi hlt ↦ Finset.mem_union_left T (Finset.mem_filter.mpr ⟨hi, hlt⟩)⟩
  · rw [Finset.card_union_of_disjoint (hdisj.mono_right hT_sub), hT_card, Nat.add_sub_of_le hlt_k]
  · intro i hi; rcases Finset.mem_union.mp hi with hi_lt | hiT
    · exact (Finset.mem_filter.mp hi_lt).2.le
    · exact (Finset.mem_filter.mp (hT_sub hiT)).2.le

theorem card_subresidualQuantileBlock [LinearOrder m] (r : m → ℝ) {S : Finset m} (hS : S.Nonempty)
    {q : ℝ} (hq : q ∈ Set.Ioc 0 1) :
    (subresidualQuantileBlock r S q).card = Nat.ceil (q * (S.card : ℝ)) :=
  (isSubresidualQuantileBlock_subresidualQuantileBlock r hS hq).2.1

/-- Canonical deterministic full-residual quantile block on `[LinearOrder m]`. -/
noncomputable def quantileBlock [Fintype m] [LinearOrder m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (x : EuclideanSpace ℝ n) : Finset m :=
  subresidualQuantileBlock (absResidual A b x) Finset.univ q

theorem quantileBlock_def [Fintype m] [LinearOrder m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : ℝ) (x : EuclideanSpace ℝ n) :
    quantileBlock A b q x = subresidualQuantileBlock (absResidual A b x) Finset.univ q := by rfl

theorem isQuantileBlock_quantileBlock [Fintype m] [LinearOrder m] [Nonempty m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (x : EuclideanSpace ℝ n) :
    IsQuantileBlock A b q x (quantileBlock A b q x) :=
  isSubresidualQuantileBlock_subresidualQuantileBlock (absResidual A b x) Finset.univ_nonempty hq

theorem card_quantileBlock [Fintype m] [LinearOrder m] [Nonempty m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (x : EuclideanSpace ℝ n) :
    (quantileBlock A b q x).card = Nat.ceil (q * (Fintype.card m : ℝ)) :=
  (isQuantileBlock_iff.mp (isQuantileBlock_quantileBlock A b hq x)).1

end QuantileBlocks

/-! ### 4. QuantileABK, QuantileRK, SampledQABK, and QuantilePBK Algorithms -/

section PMFHelpers

/-- Uniform pushforward `PMF` sampling uniformly from a nonempty `s : Finset α` and applying `f`. -/
noncomputable def uniformFinsetMapPMF {α β : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → β) : PMF β :=
  (PMF.ofFintype (fun _ : ↥s ↦ (s.card : ℝ≥0∞)⁻¹) (by
    simp [ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr hs.card_pos.ne') (ENNReal.natCast_ne_top _)])).map fun a ↦ f a.1

theorem uniformFinsetMapPMF_def {α β : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → β) :
    uniformFinsetMapPMF s hs f =
      (PMF.ofFintype (fun _ : ↥s ↦ (s.card : ℝ≥0∞)⁻¹) (by
        simp [ENNReal.mul_inv_cancel
          (Nat.cast_ne_zero.mpr hs.card_pos.ne') (ENNReal.natCast_ne_top _)])).map
        fun a ↦ f a.1 := by rfl

theorem support_finite_uniformFinsetMapPMF {α β : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → β) : (uniformFinsetMapPMF s hs f).support.Finite := by
  rw [uniformFinsetMapPMF, PMF.support_map]; exact (Set.toFinite _).image _

@[simp, grind =] theorem uniformFinsetMapPMF_singleton {α β : Type*} (a : α) (f : α → β) :
    uniformFinsetMapPMF {a} (Finset.singleton_nonempty a) f = PMF.pure (f a) := by
  have hp : PMF.ofFintype (fun _ : ↥({a} : Finset α) ↦ (({a} : Finset α).card : ℝ≥0∞)⁻¹)
      (by simp) = PMF.pure ⟨a, Finset.mem_singleton_self a⟩ := by
    ext x
    have hx : x = ⟨a, Finset.mem_singleton_self a⟩ := Subtype.ext (Finset.mem_singleton.mp x.2)
    subst hx; simp
  rw [uniformFinsetMapPMF, hp, PMF.pure_map]

/-- Expectation of `g` under `uniformFinsetMapPMF s hs f`. -/
theorem integral_uniformFinsetMapPMF {α E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (s : Finset α) (hs : s.Nonempty) (f : α → E) (g : E → ℝ) :
    ∫ y, g y ∂(uniformFinsetMapPMF s hs f).toMeasure = (s.card : ℝ)⁻¹ * ∑ a ∈ s, g (f a) := by
  set p0 : PMF ↥s := PMF.ofFintype (fun _ : ↥s ↦ (s.card : ℝ≥0∞)⁻¹) (by
    simp [ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr hs.card_pos.ne') (ENNReal.natCast_ne_top _)])
  have hfin : (uniformFinsetMapPMF s hs f).support.Finite :=
    support_finite_uniformFinsetMapPMF s hs f
  rw [PMF.integral_toMeasure_eq_sum_of_support_finite hfin g]
  have hy_eq (y : E) : ((uniformFinsetMapPMF s hs f) y).toReal • g y =
      ∑ a : ↥s, (p0 a).toReal * (((PMF.pure (f a.1)) y).toReal * g y) := by
    change ((p0.bind fun a : ↥s ↦ PMF.pure (f a.1)) y).toReal * g y = _
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦
      ENNReal.mul_ne_top (p0.apply_ne_top a) ((PMF.pure (f a.1)).apply_ne_top y)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [ENNReal.toReal_mul, mul_assoc]
  simp_rw [hy_eq]; rw [Finset.sum_comm]
  have ha_eq (a : ↥s) :
      ∑ y ∈ hfin.toFinset, (p0 a).toReal * (((PMF.pure (f a.1)) y).toReal * g y) =
        (s.card : ℝ)⁻¹ * g (f a.1) := by
    rw [← Finset.mul_sum]
    have hmem : f a.1 ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset, uniformFinsetMapPMF, PMF.mem_support_map_iff]
      exact ⟨a, by simp [ENNReal.natCast_ne_top], rfl⟩
    have hsingle : ∑ y ∈ hfin.toFinset, ((PMF.pure (f a.1)) y).toReal * g y = g (f a.1) := by
      refine (Finset.sum_eq_single (f a.1) (fun y _ hne ↦ ?_)
        (fun hnot ↦ absurd hmem hnot)).trans (by simp)
      rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, zero_mul]
    rw [hsingle]; simp [p0, ENNReal.toReal_inv]
  simp_rw [ha_eq, ← Finset.mul_sum, Finset.sum_coe_sort s (fun a ↦ g (f a))]

end PMFHelpers

section Algorithms
variable {m n : Type*} [Fintype n]

/-- Averaged block Kaczmarz update over row block `τ : Finset m` with step size `α`. -/
noncomputable def quantileABKStepOfBlock (A : Matrix m n ℝ) (b : m → ℝ) (α : ℝ) (τ : Finset m)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x - (α / (τ.card : ℝ)) • ∑ i ∈ τ, (⟪A.rowLp i, x⟫_ℝ - b i) • A.rowLp i

theorem quantileABKStepOfBlock_def (A : Matrix m n ℝ) (b : m → ℝ) (α : ℝ) (τ : Finset m)
    (x : EuclideanSpace ℝ n) :
    quantileABKStepOfBlock A b α τ x =
      x - (α / (τ.card : ℝ)) • ∑ i ∈ τ, (⟪A.rowLp i, x⟫_ℝ - b i) • A.rowLp i := by rfl

@[simp, grind =] theorem quantileABKStepOfBlock_empty (A : Matrix m n ℝ) (b : m → ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ n) : quantileABKStepOfBlock A b α ∅ x = x := by
  simp [quantileABKStepOfBlock]

/-- Bridge identifying `quantileABKStepOfBlock` with `Matrix.averagedBlockKaczmarzUnitStep`. -/
theorem quantileABKStepOfBlock_eq_averagedBlockKaczmarzUnitStep (A : Matrix m n ℝ) (b : m → ℝ)
    (α : ℝ) (τ : Finset m) (x : EuclideanSpace ℝ n) :
    quantileABKStepOfBlock A b α τ x = A.averagedBlockKaczmarzUnitStep b α τ x := by
  have hneg : ∑ i ∈ τ, (⟪A.rowLp i, x⟫_ℝ - b i) • A.rowLp i =
      -∑ i ∈ τ, (b i - ⟪A.rowLp i, x⟫_ℝ) • A.rowLp i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← neg_smul, neg_sub]
  rw [quantileABKStepOfBlock_def, Matrix.averagedBlockKaczmarzUnitStep_def, hneg, smul_neg,
    sub_neg_eq_add]

/-- Strict-threshold Quantile Averaged Block Kaczmarz step (`strictQuantileBlock`). -/
noncomputable def quantileABKStrictStep [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (q α : ℝ)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  quantileABKStepOfBlock A b α (strictQuantileBlock A b q x) x

theorem quantileABKStrictStep_def [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (q α : ℝ)
    (x : EuclideanSpace ℝ n) :
    quantileABKStrictStep A b q α x =
      quantileABKStepOfBlock A b α (strictQuantileBlock A b q x) x := by rfl

/-- Iterate sequence of strict-threshold Quantile Averaged Block Kaczmarz from `x₀`. -/
noncomputable def quantileABKStrictIter [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (q α : ℝ)
    (x₀ : EuclideanSpace ℝ n) : ℕ → EuclideanSpace ℝ n
  | 0 => x₀
  | k + 1 => quantileABKStrictStep A b q α (quantileABKStrictIter A b q α x₀ k)

@[simp, grind =] theorem quantileABKStrictIter_zero [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q α : ℝ) (x₀ : EuclideanSpace ℝ n) : quantileABKStrictIter A b q α x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem quantileABKStrictIter_succ [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q α : ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    quantileABKStrictIter A b q α x₀ (k + 1) =
      quantileABKStrictStep A b q α (quantileABKStrictIter A b q α x₀ k) := by rfl

/-- Tie-broken Quantile Averaged Block Kaczmarz step (`quantileBlock`). -/
noncomputable def quantileABKStep [Fintype m] [LinearOrder m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q α : ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  quantileABKStepOfBlock A b α (quantileBlock A b q x) x

theorem quantileABKStep_def [Fintype m] [LinearOrder m] (A : Matrix m n ℝ) (b : m → ℝ) (q α : ℝ)
    (x : EuclideanSpace ℝ n) :
    quantileABKStep A b q α x = quantileABKStepOfBlock A b α (quantileBlock A b q x) x := by rfl

/-- Iterate sequence of Quantile Averaged Block Kaczmarz (`quantileBlock`) from `x₀`. -/
noncomputable def quantileABKIter [Fintype m] [LinearOrder m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q α : ℝ) (x₀ : EuclideanSpace ℝ n) : ℕ → EuclideanSpace ℝ n
  | 0 => x₀
  | k + 1 => quantileABKStep A b q α (quantileABKIter A b q α x₀ k)

@[simp, grind =] theorem quantileABKIter_zero [Fintype m] [LinearOrder m] (A : Matrix m n ℝ)
    (b : m → ℝ) (q α : ℝ) (x₀ : EuclideanSpace ℝ n) : quantileABKIter A b q α x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem quantileABKIter_succ [Fintype m] [LinearOrder m] (A : Matrix m n ℝ)
    (b : m → ℝ) (q α : ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    quantileABKIter A b q α x₀ (k + 1) =
      quantileABKStep A b q α (quantileABKIter A b q α x₀ k) := by rfl

/-- Trajectory predicate for Quantile Averaged Block Kaczmarz under `IsQuantileBlock`. -/
def IsQuantileABKSeq [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (q α : ℝ)
    (x₀ : EuclideanSpace ℝ n) (x : ℕ → EuclideanSpace ℝ n) : Prop :=
  x 0 = x₀ ∧ ∀ k : ℕ, ∃ τ : Finset m,
    IsQuantileBlock A b q (x k) τ ∧ x (k + 1) = quantileABKStepOfBlock A b α τ (x k)

theorem isQuantileABKSeq_def [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (q α : ℝ)
    (x₀ : EuclideanSpace ℝ n) (x : ℕ → EuclideanSpace ℝ n) :
    IsQuantileABKSeq A b q α x₀ x ↔
      x 0 = x₀ ∧ ∀ k : ℕ, ∃ τ : Finset m,
        IsQuantileBlock A b q (x k) τ ∧ x (k + 1) = quantileABKStepOfBlock A b α τ (x k) := by rfl

@[simp, grind =] theorem isQuantileABKSeq_iff [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ} {q α : ℝ}
    {x₀ : EuclideanSpace ℝ n} {x : ℕ → EuclideanSpace ℝ n} :
    IsQuantileABKSeq A b q α x₀ x ↔
      x 0 = x₀ ∧ ∀ k : ℕ, ∃ τ : Finset m,
        IsQuantileBlock A b q (x k) τ ∧ x (k + 1) = quantileABKStepOfBlock A b α τ (x k) := by rfl

theorem isQuantileABKSeq_quantileABKIter [Fintype m] [LinearOrder m] [Nonempty m]
    (A : Matrix m n ℝ) (b : m → ℝ) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (α : ℝ)
    (x₀ : EuclideanSpace ℝ n) : IsQuantileABKSeq A b q α x₀ (quantileABKIter A b q α x₀) :=
  ⟨rfl, fun k ↦ ⟨quantileBlock A b q (quantileABKIter A b q α x₀ k),
    isQuantileBlock_quantileBlock A b hq _, rfl⟩⟩

/-- Rejection-sampling Markov step of Quantile Randomized Kaczmarz (`Matrix.kaczmarzRowStep`). -/
noncomputable def quantileRKRejectStepPMF [Fintype m] [Nonempty m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : ℝ) (x : EuclideanSpace ℝ n) : PMF (EuclideanSpace ℝ n) :=
  uniformFinsetMapPMF (Finset.univ : Finset m) Finset.univ_nonempty fun i ↦
    if absResidual A b x i ≤ residualQuantile A b q x then A.kaczmarzRowStep b i x else x

theorem quantileRKRejectStepPMF_def [Fintype m] [Nonempty m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : ℝ) (x : EuclideanSpace ℝ n) :
    quantileRKRejectStepPMF A b q x =
      uniformFinsetMapPMF (Finset.univ : Finset m) Finset.univ_nonempty fun i ↦
        if absResidual A b x i ≤ residualQuantile A b q x then A.kaczmarzRowStep b i x else x :=
  by rfl

theorem support_finite_quantileRKRejectStepPMF [Fintype m] [Nonempty m] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (x : EuclideanSpace ℝ n) :
    (quantileRKRejectStepPMF A b q x).support.Finite :=
  support_finite_uniformFinsetMapPMF Finset.univ Finset.univ_nonempty _

theorem integral_quantileRKRejectStepPMF [Fintype m] [Nonempty m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : ℝ) (x : EuclideanSpace ℝ n) (g : EuclideanSpace ℝ n → ℝ) :
    ∫ y, g y ∂(quantileRKRejectStepPMF A b q x).toMeasure =
      (Fintype.card m : ℝ)⁻¹ * ∑ i : m,
        g (if absResidual A b x i ≤ residualQuantile A b q x then A.kaczmarzRowStep b i x
          else x) := by
  simpa [quantileRKRejectStepPMF] using
    integral_uniformFinsetMapPMF (Finset.univ : Finset m) Finset.univ_nonempty _ g

/-- Multi-step Markov iterate distribution of rejection-sampling Quantile Randomized Kaczmarz. -/
noncomputable def quantileRKRejectIterPMF [Fintype m] [Nonempty m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : ℝ) (x₀ : EuclideanSpace ℝ n) : ℕ → PMF (EuclideanSpace ℝ n) :=
  PMF.iterBind (quantileRKRejectStepPMF A b q) x₀

theorem quantileRKRejectIterPMF_def [Fintype m] [Nonempty m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    quantileRKRejectIterPMF A b q x₀ k = PMF.iterBind (quantileRKRejectStepPMF A b q) x₀ k := by rfl

@[simp, grind =] theorem quantileRKRejectIterPMF_zero [Fintype m] [Nonempty m] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (x₀ : EuclideanSpace ℝ n) :
    quantileRKRejectIterPMF A b q x₀ 0 = PMF.pure x₀ := by
  rw [quantileRKRejectIterPMF_def, PMF.iterBind_zero]

@[simp, grind =] theorem quantileRKRejectIterPMF_succ [Fintype m] [Nonempty m] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    quantileRKRejectIterPMF A b q x₀ (k + 1) =
      (quantileRKRejectIterPMF A b q x₀ k).bind (quantileRKRejectStepPMF A b q) := by
  rw [quantileRKRejectIterPMF_def, quantileRKRejectIterPMF_def, PMF.iterBind_succ]

/-- Accepted-block QuantileRK Markov step over `τ : Finset m` (`Matrix.kaczmarzRowStep`). -/
noncomputable def quantileRKStepOfBlockPMF (A : Matrix m n ℝ) (b : m → ℝ) (τ : Finset m)
    (x : EuclideanSpace ℝ n) : PMF (EuclideanSpace ℝ n) :=
  if hτ : τ.Nonempty then uniformFinsetMapPMF τ hτ (fun i ↦ A.kaczmarzRowStep b i x)
  else PMF.pure x

theorem quantileRKStepOfBlockPMF_def (A : Matrix m n ℝ) (b : m → ℝ) (τ : Finset m)
    (x : EuclideanSpace ℝ n) :
    quantileRKStepOfBlockPMF A b τ x =
      if hτ : τ.Nonempty then uniformFinsetMapPMF τ hτ (fun i ↦ A.kaczmarzRowStep b i x)
      else PMF.pure x := by rfl

@[simp, grind =] theorem quantileRKStepOfBlockPMF_empty (A : Matrix m n ℝ) (b : m → ℝ)
    (x : EuclideanSpace ℝ n) : quantileRKStepOfBlockPMF A b ∅ x = PMF.pure x := by
  simp [quantileRKStepOfBlockPMF]

theorem support_finite_quantileRKStepOfBlockPMF (A : Matrix m n ℝ) (b : m → ℝ) (τ : Finset m)
    (x : EuclideanSpace ℝ n) : (quantileRKStepOfBlockPMF A b τ x).support.Finite := by
  by_cases hτ : τ.Nonempty
  · simp only [quantileRKStepOfBlockPMF, hτ, ↓reduceDIte]
    exact support_finite_uniformFinsetMapPMF τ hτ _
  · simp [quantileRKStepOfBlockPMF, hτ]

theorem integral_quantileRKStepOfBlockPMF (A : Matrix m n ℝ) (b : m → ℝ) {τ : Finset m}
    (hτ : τ.Nonempty) (x : EuclideanSpace ℝ n) (g : EuclideanSpace ℝ n → ℝ) :
    ∫ y, g y ∂(quantileRKStepOfBlockPMF A b τ x).toMeasure =
      (τ.card : ℝ)⁻¹ * ∑ i ∈ τ, g (A.kaczmarzRowStep b i x) := by
  simp only [quantileRKStepOfBlockPMF, hτ, ↓reduceDIte]
  exact integral_uniformFinsetMapPMF τ hτ (fun i ↦ A.kaczmarzRowStep b i x) g

/-- Accepted-block QuantileRK Markov step on `[LinearOrder m]` using `quantileBlock A b q x`. -/
noncomputable def quantileRKBlockStepPMF [Fintype m] [LinearOrder m] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (x : EuclideanSpace ℝ n) : PMF (EuclideanSpace ℝ n) :=
  quantileRKStepOfBlockPMF A b (quantileBlock A b q x) x

theorem quantileRKBlockStepPMF_def [Fintype m] [LinearOrder m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : ℝ) (x : EuclideanSpace ℝ n) :
    quantileRKBlockStepPMF A b q x = quantileRKStepOfBlockPMF A b (quantileBlock A b q x) x :=
  by rfl

theorem support_finite_quantileRKBlockStepPMF [Fintype m] [LinearOrder m] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (x : EuclideanSpace ℝ n) :
    (quantileRKBlockStepPMF A b q x).support.Finite :=
  support_finite_quantileRKStepOfBlockPMF A b _ x

/-- Multi-step Markov iterate distribution of accepted-block Quantile Randomized Kaczmarz. -/
noncomputable def quantileRKBlockIterPMF [Fintype m] [LinearOrder m] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (x₀ : EuclideanSpace ℝ n) : ℕ → PMF (EuclideanSpace ℝ n) :=
  PMF.iterBind (quantileRKBlockStepPMF A b q) x₀

theorem quantileRKBlockIterPMF_def [Fintype m] [LinearOrder m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    quantileRKBlockIterPMF A b q x₀ k = PMF.iterBind (quantileRKBlockStepPMF A b q) x₀ k := by rfl

@[simp, grind =] theorem quantileRKBlockIterPMF_zero [Fintype m] [LinearOrder m] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (x₀ : EuclideanSpace ℝ n) :
    quantileRKBlockIterPMF A b q x₀ 0 = PMF.pure x₀ := by
  rw [quantileRKBlockIterPMF_def, PMF.iterBind_zero]

@[simp, grind =] theorem quantileRKBlockIterPMF_succ [Fintype m] [LinearOrder m] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    quantileRKBlockIterPMF A b q x₀ (k + 1) =
      (quantileRKBlockIterPMF A b q x₀ k).bind (quantileRKBlockStepPMF A b q) := by
  rw [quantileRKBlockIterPMF_def, quantileRKBlockIterPMF_def, PMF.iterBind_succ]

/-- Sampled Quantile Averaged Block Kaczmarz step (`subresidualQuantileBlock`) over a uniform
`t`-subset `S ⊆ Finset.univ`. -/
noncomputable def sampledQABKStepPMF [Fintype m] [LinearOrder m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : ℝ) (t : ℕ) (α : ℝ) (x : EuclideanSpace ℝ n) : PMF (EuclideanSpace ℝ n) :=
  let P := (Finset.univ : Finset m).powersetCard t
  if hP : P.Nonempty then
    uniformFinsetMapPMF P hP fun S ↦
      quantileABKStepOfBlock A b α (subresidualQuantileBlock (absResidual A b x) S q) x
  else PMF.pure x

theorem sampledQABKStepPMF_def [Fintype m] [LinearOrder m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : ℝ) (t : ℕ) (α : ℝ) (x : EuclideanSpace ℝ n) :
    sampledQABKStepPMF A b q t α x =
      if hP : ((Finset.univ : Finset m).powersetCard t).Nonempty then
        uniformFinsetMapPMF _ hP fun S ↦
          quantileABKStepOfBlock A b α (subresidualQuantileBlock (absResidual A b x) S q) x
      else PMF.pure x := by rfl

/-- Sampled Quantile Averaged Block Kaczmarz step using strict subresidual filtering. -/
noncomputable def sampledQABKStrictStepPMF [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (q : ℝ)
    (t : ℕ) (α : ℝ) (x : EuclideanSpace ℝ n) : PMF (EuclideanSpace ℝ n) :=
  let P := (Finset.univ : Finset m).powersetCard t
  if hP : P.Nonempty then
    uniformFinsetMapPMF P hP fun S ↦
      quantileABKStepOfBlock A b α (strictSubresidualBlock (absResidual A b x) S q) x
  else PMF.pure x

theorem sampledQABKStrictStepPMF_def [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (q : ℝ) (t : ℕ)
    (α : ℝ) (x : EuclideanSpace ℝ n) :
    sampledQABKStrictStepPMF A b q t α x =
      if hP : ((Finset.univ : Finset m).powersetCard t).Nonempty then
        uniformFinsetMapPMF _ hP fun S ↦
          quantileABKStepOfBlock A b α (strictSubresidualBlock (absResidual A b x) S q) x
      else PMF.pure x := by rfl

/-- Multi-step Markov iterate distribution of `sampledQABKStepPMF`. -/
noncomputable def sampledQABKIterPMF [Fintype m] [LinearOrder m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : ℝ) (t : ℕ) (α : ℝ) (x₀ : EuclideanSpace ℝ n) : ℕ → PMF (EuclideanSpace ℝ n) :=
  PMF.iterBind (sampledQABKStepPMF A b q t α) x₀

theorem sampledQABKIterPMF_def [Fintype m] [LinearOrder m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : ℝ) (t : ℕ) (α : ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    sampledQABKIterPMF A b q t α x₀ k = PMF.iterBind (sampledQABKStepPMF A b q t α) x₀ k := by rfl

@[simp, grind =] theorem sampledQABKIterPMF_zero [Fintype m] [LinearOrder m] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (t : ℕ) (α : ℝ) (x₀ : EuclideanSpace ℝ n) :
    sampledQABKIterPMF A b q t α x₀ 0 = PMF.pure x₀ := by
  rw [sampledQABKIterPMF_def, PMF.iterBind_zero]

@[simp, grind =] theorem sampledQABKIterPMF_succ [Fintype m] [LinearOrder m] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (t : ℕ) (α : ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    sampledQABKIterPMF A b q t α x₀ (k + 1) =
      (sampledQABKIterPMF A b q t α x₀ k).bind (sampledQABKStepPMF A b q t α) := by
  rw [sampledQABKIterPMF_def, sampledQABKIterPMF_def, PMF.iterBind_succ]

theorem sampledQABKStepPMF_card_univ [Fintype m] [LinearOrder m] (A : Matrix m n ℝ) (b : m → ℝ)
    (q α : ℝ) (x : EuclideanSpace ℝ n) :
    sampledQABKStepPMF A b q (Fintype.card m) α x = PMF.pure (quantileABKStep A b q α x) := by
  have hP : (Finset.univ : Finset m).powersetCard (Fintype.card m) = {Finset.univ} := by
    rw [← Finset.card_univ, Finset.powersetCard_self]
  simp only [sampledQABKStepPMF, hP, Finset.singleton_nonempty, ↓reduceDIte]
  exact uniformFinsetMapPMF_singleton Finset.univ _

@[simp, grind =] theorem sampledQABKStepPMF_fin_self {m₀ : ℕ} (A : Matrix (Fin m₀) n ℝ)
    (b : Fin m₀ → ℝ) (q α : ℝ) (x : EuclideanSpace ℝ n) :
    sampledQABKStepPMF A b q m₀ α x = PMF.pure (quantileABKStep A b q α x) := by
  simpa using sampledQABKStepPMF_card_univ A b q α x

theorem sampledQABKStrictStepPMF_card_univ [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (q α : ℝ)
    (x : EuclideanSpace ℝ n) :
    sampledQABKStrictStepPMF A b q (Fintype.card m) α x =
      PMF.pure (quantileABKStrictStep A b q α x) := by
  have hP : (Finset.univ : Finset m).powersetCard (Fintype.card m) = {Finset.univ} := by
    rw [← Finset.card_univ, Finset.powersetCard_self]
  simp only [sampledQABKStrictStepPMF, hP, Finset.singleton_nonempty, ↓reduceDIte]
  exact uniformFinsetMapPMF_singleton Finset.univ _

/-- Projective block Kaczmarz update `x + A_τ⁺ (b_τ - A_τ x)` via `Matrix.pinv`. -/
noncomputable def projectiveBlockStep [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    (b : m → ℝ) (τ : Finset m) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x + (A.finsetRowSubmatrix τ).pinv.toEuclideanLin
    (WithLp.toLp 2 (fun i : ↥τ ↦ b i.1) - (A.finsetRowSubmatrix τ).toEuclideanLin x)

theorem projectiveBlockStep_def [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (τ : Finset m) (x : EuclideanSpace ℝ n) :
    projectiveBlockStep A b τ x =
      x + (A.finsetRowSubmatrix τ).pinv.toEuclideanLin
        (WithLp.toLp 2 (fun i : ↥τ ↦ b i.1) - (A.finsetRowSubmatrix τ).toEuclideanLin x) := by rfl

/-- Quantile Projective Block Kaczmarz step using `quantileBlock A b q x`. -/
noncomputable def quantilePBKStep [Fintype m] [LinearOrder m] [DecidableEq n] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  projectiveBlockStep A b (quantileBlock A b q x) x

theorem quantilePBKStep_def [Fintype m] [LinearOrder m] [DecidableEq n] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (x : EuclideanSpace ℝ n) :
    quantilePBKStep A b q x = projectiveBlockStep A b (quantileBlock A b q x) x := by rfl

/-- Iterate sequence of Quantile Projective Block Kaczmarz (`quantileBlock`) from `x₀`. -/
noncomputable def quantilePBKIter [Fintype m] [LinearOrder m] [DecidableEq n] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (x₀ : EuclideanSpace ℝ n) : ℕ → EuclideanSpace ℝ n
  | 0 => x₀
  | k + 1 => quantilePBKStep A b q (quantilePBKIter A b q x₀ k)

@[simp, grind =] theorem quantilePBKIter_zero [Fintype m] [LinearOrder m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (q : ℝ) (x₀ : EuclideanSpace ℝ n) :
    quantilePBKIter A b q x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem quantilePBKIter_succ [Fintype m] [LinearOrder m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (q : ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    quantilePBKIter A b q x₀ (k + 1) = quantilePBKStep A b q (quantilePBKIter A b q x₀ k) := by rfl

/-- Strict-threshold Quantile Projective Block Kaczmarz step (`strictQuantileBlock`). -/
noncomputable def quantilePBKStrictStep [Fintype m] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (q : ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  projectiveBlockStep A b (strictQuantileBlock A b q x) x

theorem quantilePBKStrictStep_def [Fintype m] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (x : EuclideanSpace ℝ n) :
    quantilePBKStrictStep A b q x = projectiveBlockStep A b (strictQuantileBlock A b q x) x :=
  by rfl

/-- Trajectory predicate for Quantile Projective Block Kaczmarz under `IsQuantileBlock`. -/
def IsQuantilePBKSeq [Fintype m] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (q : ℝ) (x₀ : EuclideanSpace ℝ n) (x : ℕ → EuclideanSpace ℝ n) : Prop :=
  x 0 = x₀ ∧ ∀ k : ℕ, ∃ τ : Finset m,
    IsQuantileBlock A b q (x k) τ ∧ x (k + 1) = projectiveBlockStep A b τ (x k)

theorem isQuantilePBKSeq_def [Fintype m] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    (b : m → ℝ) (q : ℝ) (x₀ : EuclideanSpace ℝ n) (x : ℕ → EuclideanSpace ℝ n) :
    IsQuantilePBKSeq A b q x₀ x ↔
      x 0 = x₀ ∧ ∀ k : ℕ, ∃ τ : Finset m,
        IsQuantileBlock A b q (x k) τ ∧ x (k + 1) = projectiveBlockStep A b τ (x k) := by rfl

@[simp, grind =] theorem isQuantilePBKSeq_iff [Fintype m] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {q : ℝ} {x₀ : EuclideanSpace ℝ n}
    {x : ℕ → EuclideanSpace ℝ n} :
    IsQuantilePBKSeq A b q x₀ x ↔
      x 0 = x₀ ∧ ∀ k : ℕ, ∃ τ : Finset m,
        IsQuantileBlock A b q (x k) τ ∧ x (k + 1) = projectiveBlockStep A b τ (x k) := by rfl

theorem isQuantilePBKSeq_quantilePBKIter [Fintype m] [LinearOrder m] [Nonempty m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (x₀ : EuclideanSpace ℝ n) :
    IsQuantilePBKSeq A b q x₀ (quantilePBKIter A b q x₀) :=
  ⟨rfl, fun k ↦ ⟨quantileBlock A b q (quantilePBKIter A b q x₀ k),
    isQuantileBlock_quantileBlock A b hq _, rfl⟩⟩

end Algorithms

end Papers.arxiv_2206_12554
