module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01443.InteractionDefs

import Mathlib.MeasureTheory.Measure.Real

/-!
# Perturbation-Robust Indicator Networks and Shifted Dyadic Coverings

Perturbation-robust single-subnetwork box-indicator neural networks, `c₁`-scaled
box indicators, `c₁`-scaled indicator networks for arbitrary initialization radii,
and shifted half-open dyadic cube partitions with `O(d 2^k δ)` border probability under standard
Lean axioms for Section 4.3 of Kohler and Krzyżak
(`arXiv:2210.01443`, `main.tex`).

## Main declarations

* `IsScaledBoxIndicatorWeights`, `IsBoxIndicatorWeights`, `isBoxIndicatorWeights_iff`,
  `scaledBoxIndicatorWeights`, `boxIndicatorWeights`, `isBoxIndicatorWeights_boxIndicatorWeights`,
  `boxIndicatorScale`, `abs_hidden_scaledBoxIndicatorWeights_le`,
  `abs_input_scaledBoxIndicatorWeights_le`, `parallelSubNet_sigmoid_mem_Icc`,
  `parallelSubNet_scaledBoxIndicator_inner`, `parallelSubNet_scaledBoxIndicator_outer`,
  `parallelSubNet_boxIndicator_le5`
* `dyadicGridPt`, `dyadicCellLo`, `dyadicCellHi`, `dyadicCellCenter`, `dyadicHalfOpenCell`,
  `dyadicBorderSet`, `measurableSet_dyadicBorderSet`, `dyadicCell_corners_mem_Icc`,
  `pairwise_disjoint_dyadicHalfOpenCell`, `exists_unique_mem_dyadicHalfOpenCell`,
  `norm_sub_dyadicCellCenter_le`, `card_enlarged_dyadicCell_le`,
  `exists_dyadicShift_border_measureReal_le`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`):
  - `\label{le5}`, `\label{le5eq1}`–`\label{le5eq10}` (lines 2020–2141):
    `IsBoxIndicatorWeights`, `boxIndicatorWeights`, `parallelSubNet_boxIndicator_le5` (dropping the
    redundant upper bound `δ ≤ 1` and side-length hypothesis `2 * δ ≤ v j - u j`, since
    `x j ∈ [u j + δ, v j - δ]` already implies `2 * δ ≤ v j - u j` on the inner region and the
    outer bound holds for arbitrary intervals).
  - `\label{ple8eq1}` (lines 2228–2292): `dyadicGridPt`, `dyadicHalfOpenCell`, `dyadicBorderSet`,
    `exists_unique_mem_dyadicHalfOpenCell`, `exists_dyadicShift_border_measureReal_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ContDiff ENNReal Topology

/-! ### 1. Logistic Tail Estimates and Perturbation-Robust Indicator Networks -/

section IndicatorNetwork

private lemma sigmoid_le_exp (z : ℝ) : Real.sigmoid z ≤ Real.exp z := by
  rw [Real.sigmoid_def, inv_le_iff_one_le_mul₀' (by positivity)]
  have hmul : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith [Real.exp_pos z,
    show Real.exp z * (1 + Real.exp (-z)) = Real.exp z + 1 by linear_combination hmul]

private lemma one_sub_exp_neg_le_sigmoid (z : ℝ) : 1 - Real.exp (-z) ≤ Real.sigmoid z := by
  have h := sigmoid_le_exp (-z); rw [Real.sigmoid_neg] at h; linarith

private lemma exp_neg_nat_mul_log_eq {n : ℕ} (hn : 0 < (n : ℝ)) (s : ℕ) :
    Real.exp (-(s : ℝ) * Real.log n) = 1 / (n : ℝ) ^ s := by
  rw [neg_mul, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hn s), one_div]

private lemma mul_exp_neg_le_one (y : ℝ) : y * Real.exp (-y) ≤ 1 := by
  rw [Real.exp_neg]
  exact (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp y])
    (inv_nonneg.mpr (Real.exp_pos y).le)).trans_eq (mul_inv_cancel₀ (Real.exp_pos y).ne')

/-- Predicate characterizing single-subnetwork weights `w : ParallelDNNWeights 1 d r L` whose
layer-`0` weights encode the `2d` half-space margin hyperplanes of `[u, v]` at slope
`4 * d * (log n)^2 / δ` and whose hidden layers (`1 .. L - 1`) apply `η`-scaled threshold gates. -/
def IsScaledBoxIndicatorWeights (η : ℝ) {d r L : ℕ} (n : ℕ) (δ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) (w : ParallelDNNWeights 1 d r L) : Prop :=
  (∀ (j : Fin d) (hj1 : j.1 < r),
    w (.input 0 ⟨j.1, hj1⟩ j.succ) = 4 * (d : ℝ) * Real.log n ^ 2 / δ ∧
      w (.input 0 ⟨j.1, hj1⟩ 0) = -(4 * (d : ℝ) * Real.log n ^ 2 / δ) * u j) ∧
  (∀ (j : Fin d) (hj2 : j.1 + d < r),
    w (.input 0 ⟨j.1 + d, hj2⟩ j.succ) = -(4 * (d : ℝ) * Real.log n ^ 2 / δ) ∧
      w (.input 0 ⟨j.1 + d, hj2⟩ 0) = (4 * (d : ℝ) * Real.log n ^ 2 / δ) * v j) ∧
  (∀ (i : Fin r) (j : Fin d),
    i.1 < 2 * d → i.1 ≠ j.1 → i.1 ≠ j.1 + d → w (.input 0 i j.succ) = 0) ∧
  (∀ (hl0 : 0 < L - 1) (hr0 : 0 < r),
    (∀ t : Fin r, t.1 < 2 * d →
      w (.hidden ⟨0, hl0⟩ 0 ⟨0, hr0⟩ t.succ) = 8 * η * Real.log n ^ 2) ∧
    w (.hidden ⟨0, hl0⟩ 0 ⟨0, hr0⟩ 0) =
      -8 * η * Real.log n ^ 2 * (2 * (d : ℝ) - 1 / 2) ∧
      (∀ t : Fin r, 2 * d ≤ t.1 → w (.hidden ⟨0, hl0⟩ 0 ⟨0, hr0⟩ t.succ) = 0)) ∧
  (∀ (l : Fin (L - 1)) (hr0 : 0 < r), 1 ≤ l.1 →
    w (.hidden l 0 ⟨0, hr0⟩ (⟨0, hr0⟩ : Fin r).succ) = 6 * η * Real.log n ^ 2 ∧
    w (.hidden l 0 ⟨0, hr0⟩ 0) = -3 * η * Real.log n ^ 2 ∧
    (∀ t : Fin r, 1 ≤ t.1 → w (.hidden l 0 ⟨0, hr0⟩ t.succ) = 0))

/-- Unscaled box-indicator weight specification (`η = 1`) for single-subnetwork box indicators. -/
def IsBoxIndicatorWeights {d r L : ℕ} (n : ℕ) (δ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) (w : ParallelDNNWeights 1 d r L) : Prop :=
  IsScaledBoxIndicatorWeights 1 n δ u v w

@[simp, grind =]
theorem isBoxIndicatorWeights_iff {d r L : ℕ} (n : ℕ) (δ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) (w : ParallelDNNWeights 1 d r L) :
    IsBoxIndicatorWeights n δ u v w ↔
      (∀ (j : Fin d) (hj1 : j.1 < r),
        w (.input 0 ⟨j.1, hj1⟩ j.succ) = 4 * (d : ℝ) * Real.log n ^ 2 / δ ∧
          w (.input 0 ⟨j.1, hj1⟩ 0) = -(4 * (d : ℝ) * Real.log n ^ 2 / δ) * u j) ∧
      (∀ (j : Fin d) (hj2 : j.1 + d < r),
        w (.input 0 ⟨j.1 + d, hj2⟩ j.succ) = -(4 * (d : ℝ) * Real.log n ^ 2 / δ) ∧
          w (.input 0 ⟨j.1 + d, hj2⟩ 0) = (4 * (d : ℝ) * Real.log n ^ 2 / δ) * v j) ∧
      (∀ (i : Fin r) (j : Fin d),
        i.1 < 2 * d → i.1 ≠ j.1 → i.1 ≠ j.1 + d → w (.input 0 i j.succ) = 0) ∧
      (∀ (hl0 : 0 < L - 1) (hr0 : 0 < r),
        (∀ t : Fin r, t.1 < 2 * d →
          w (.hidden ⟨0, hl0⟩ 0 ⟨0, hr0⟩ t.succ) = 8 * Real.log n ^ 2) ∧
        w (.hidden ⟨0, hl0⟩ 0 ⟨0, hr0⟩ 0) =
          -8 * Real.log n ^ 2 * (2 * (d : ℝ) - 1 / 2) ∧
        (∀ t : Fin r, 2 * d ≤ t.1 → w (.hidden ⟨0, hl0⟩ 0 ⟨0, hr0⟩ t.succ) = 0)) ∧
      (∀ (l : Fin (L - 1)) (hr0 : 0 < r), 1 ≤ l.1 →
        w (.hidden l 0 ⟨0, hr0⟩ (⟨0, hr0⟩ : Fin r).succ) = 6 * Real.log n ^ 2 ∧
        w (.hidden l 0 ⟨0, hr0⟩ 0) = -3 * Real.log n ^ 2 ∧
        (∀ t : Fin r, 1 ≤ t.1 → w (.hidden l 0 ⟨0, hr0⟩ t.succ) = 0)) := by
  simp [IsBoxIndicatorWeights, IsScaledBoxIndicatorWeights]

/-- Canonical zero-padded `η`-scaled box-indicator weight vector in `ParallelDNNWeights 1 d r L`. -/
def scaledBoxIndicatorWeights (η : ℝ) {d r L : ℕ} (n : ℕ) (δ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) : ParallelDNNWeights 1 d r L :=
  toLp 2 fun idx ↦
    let S := 4 * (d : ℝ) * Real.log n ^ 2 / δ
    match idx with
    | .input _ i t =>
      if hi1 : i.1 < d then
        Fin.cases (-S * u ⟨i.1, hi1⟩) (fun j : Fin d ↦ if j.1 = i.1 then S else 0) t
      else if hi2 : i.1 < 2 * d then
        Fin.cases (S * v ⟨i.1 - d, by omega⟩) (fun j : Fin d ↦ if j.1 = i.1 - d then -S else 0) t
      else 0
    | .hidden l _ i t =>
      if i.1 = 0 then
        if l.1 = 0 then
          Fin.cases (-8 * η * Real.log n ^ 2 * (2 * (d : ℝ) - 1 / 2))
            (fun j : Fin r ↦ if j.1 < 2 * d then 8 * η * Real.log n ^ 2 else 0) t
        else
          Fin.cases (-3 * η * Real.log n ^ 2)
            (fun j : Fin r ↦ if j.1 = 0 then 6 * η * Real.log n ^ 2 else 0) t
      else 0
    | .outer _ => 0

/-- Canonical unscaled (`η = 1`) box-indicator weight vector in `ParallelDNNWeights 1 d r L`. -/
def boxIndicatorWeights {d r L : ℕ} (n : ℕ) (δ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) : ParallelDNNWeights 1 d r L :=
  scaledBoxIndicatorWeights 1 n δ u v

/-- `scaledBoxIndicatorWeights` satisfies `IsScaledBoxIndicatorWeights`. -/
theorem isScaledBoxIndicatorWeights_scaledBoxIndicatorWeights (η : ℝ) {d r L : ℕ} (n : ℕ) (δ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    IsScaledBoxIndicatorWeights η n δ u v
      (scaledBoxIndicatorWeights (r := r) (L := L) η n δ u v) := by
  refine ⟨fun j _ ↦ by simp [scaledBoxIndicatorWeights, j.2], fun j _ ↦ ?_,
    fun i j hi2 hne1 hne2 ↦ ?_,
    fun _ _ ↦ ⟨fun t ht ↦ by simp [scaledBoxIndicatorWeights, ht],
      by simp [scaledBoxIndicatorWeights],
      fun t ht ↦ by simp [scaledBoxIndicatorWeights, not_lt.mpr ht]⟩,
    fun l _ hl1 ↦ ?_⟩
  · have hnot : ¬ j.1 + d < d := by omega
    have hlt : j.1 + d < 2 * d := by omega
    have hsub : j.1 + d - d = j.1 := by omega
    simp [scaledBoxIndicatorWeights, hnot, hlt, hsub]
  · by_cases hi1 : i.1 < d
    · simp [scaledBoxIndicatorWeights, hi1, Ne.symm hne1]
    · have hne : j.1 ≠ i.1 - d := by omega
      simp [scaledBoxIndicatorWeights, hi1, hi2, hne]
  · have hl0 : l.1 ≠ 0 := by omega
    refine ⟨by simp [scaledBoxIndicatorWeights, hl0], by simp [scaledBoxIndicatorWeights, hl0],
      fun t ht ↦ ?_⟩
    have ht0 : t.1 ≠ 0 := by omega
    simp [scaledBoxIndicatorWeights, hl0, ht0]

/-- `boxIndicatorWeights` satisfies `IsBoxIndicatorWeights`. -/
theorem isBoxIndicatorWeights_boxIndicatorWeights {d r L : ℕ} (n : ℕ) (δ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    IsBoxIndicatorWeights n δ u v (boxIndicatorWeights (r := r) (L := L) n δ u v) :=
  isScaledBoxIndicatorWeights_scaledBoxIndicatorWeights 1 n δ u v

/-- Hidden-weight scaling factor `min 1 (c1 / (16 * d + 6))` keeping all hidden weights inside
`[-c1 * (log n)^2, c1 * (log n)^2]` for arbitrary `c1 > 0`. -/
def boxIndicatorScale (d : ℕ) (c1 : ℝ) : ℝ := min 1 (c1 / (16 * (d : ℝ) + 6))

/-- Positivity of `boxIndicatorScale d c1` when `0 < c1`. -/
theorem boxIndicatorScale_pos {d : ℕ} {c1 : ℝ} (hc1 : 0 < c1) : 0 < boxIndicatorScale d c1 :=
  lt_min zero_lt_one (div_pos hc1 (by positivity))

/-- Upper bound `boxIndicatorScale d c1 ≤ 1`. -/
theorem boxIndicatorScale_le_one (d : ℕ) (c1 : ℝ) : boxIndicatorScale d c1 ≤ 1 := min_le_left _ _

/-- Hidden-layer weight bound `|w (.hidden l 0 i t)| ≤ c1 * (log n)^2` for
`scaledBoxIndicatorWeights (boxIndicatorScale d c1) n δ u v` when `1 ≤ d` and `0 < c1`. -/
theorem abs_hidden_scaledBoxIndicatorWeights_le {d r L : ℕ} (hd : 1 ≤ d) {c1 : ℝ} (hc1 : 0 < c1)
    (n : ℕ) (δ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) (l : Fin (L - 1)) (i : Fin r)
    (t : Fin (r + 1)) :
    |scaledBoxIndicatorWeights (r := r) (L := L) (boxIndicatorScale d c1) n δ u v
        (.hidden l 0 i t)| ≤ c1 * Real.log n ^ 2 := by
  have hη0 : 0 ≤ boxIndicatorScale d c1 := (boxIndicatorScale_pos hc1).le
  have hd_pos : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hdenom : 0 < 16 * (d : ℝ) + 6 := by positivity
  have hη_mul : boxIndicatorScale d c1 * (16 * (d : ℝ) + 6) ≤ c1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hdenom.le).trans_eq
      (div_mul_cancel₀ c1 hdenom.ne')
  have hsq : 0 ≤ Real.log n ^ 2 := sq_nonneg _
  have hbound (coeff : ℝ) (hcoeff : |coeff| ≤ 16 * (d : ℝ) + 6) :
      |coeff * boxIndicatorScale d c1 * Real.log n ^ 2| ≤ c1 * Real.log n ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hη0, abs_of_nonneg hsq]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hη0) hsq,
      mul_le_mul_of_nonneg_right hη_mul hsq]
  simp only [scaledBoxIndicatorWeights]; change |if i.1 = 0 then _ else 0| ≤ _
  split_ifs with hi0 hl0
  · refine Fin.cases ?_ (fun j ↦ ?_) t
    · simp only [Fin.cases_zero]
      rw [show -8 * boxIndicatorScale d c1 * Real.log n ^ 2 * (2 * (d : ℝ) - 1 / 2) =
        (-8 * (2 * (d : ℝ) - 1 / 2)) * boxIndicatorScale d c1 * Real.log n ^ 2 by ring]
      exact hbound _ (abs_le.mpr ⟨by linarith, by linarith⟩)
    · simp only [Fin.cases_succ]; split_ifs
      · exact hbound 8 (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [abs_zero]; positivity
  · refine Fin.cases (by simp only [Fin.cases_zero]; exact hbound (-3) (abs_le.mpr
      ⟨by linarith, by linarith⟩)) (fun j ↦ ?_) t
    simp only [Fin.cases_succ]; split_ifs
    · exact hbound 6 (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rw [abs_zero]; positivity
  · rw [abs_zero]; positivity

/-- Input-layer weight bound `|w (.input 0 i t)| ≤ 8 * d * (log n)^2 / δ` for
`scaledBoxIndicatorWeights` whenever `0 < δ` and `u j, v j ∈ [-2, 2]`. -/
theorem abs_input_scaledBoxIndicatorWeights_le (η : ℝ) {d r L : ℕ} (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ∀ j : Fin d, u j ∈ Icc (-2 : ℝ) 2)
    (hv : ∀ j : Fin d, v j ∈ Icc (-2 : ℝ) 2) (i : Fin r) (t : Fin (d + 1)) :
    |scaledBoxIndicatorWeights (r := r) (L := L) η n δ u v (.input 0 i t)| ≤
      8 * (d : ℝ) * Real.log n ^ 2 / δ := by
  let S := 4 * (d : ℝ) * Real.log n ^ 2 / δ
  have hS : 0 ≤ S := div_nonneg (by positivity) hδ.le
  rw [show 8 * (d : ℝ) * Real.log n ^ 2 / δ = 2 * S by dsimp [S]; ring]
  simp only [scaledBoxIndicatorWeights]
  change |if hi1 : i.1 < d then
      Fin.cases (-S * u ⟨i.1, hi1⟩) (fun j : Fin d ↦ if j.1 = i.1 then S else 0) t
    else if hi2 : i.1 < 2 * d then
      Fin.cases (S * v ⟨i.1 - d, by omega⟩) (fun j : Fin d ↦ if j.1 = i.1 - d then -S else 0) t
    else 0| ≤ 2 * S
  by_cases hi1 : i.1 < d
  · simp only [hi1, ↓reduceDIte]
    refine Fin.cases ?_ (fun j ↦ ?_) t
    · simp only [Fin.cases_zero]; rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hS]
      nlinarith [abs_le.mpr (hu ⟨i.1, hi1⟩)]
    · simp only [Fin.cases_succ]; split_ifs <;> [rw [abs_of_nonneg hS]; rw [abs_zero]] <;> linarith
  · by_cases hi2 : i.1 < 2 * d
    · simp only [hi1, hi2, ↓reduceDIte]
      refine Fin.cases ?_ (fun j ↦ ?_) t
      · simp only [Fin.cases_zero]; rw [abs_mul, abs_of_nonneg hS]
        nlinarith [abs_le.mpr (hv ⟨i.1 - d, by omega⟩)]
      · simp only [Fin.cases_succ]; split_ifs <;>
          [rw [abs_neg, abs_of_nonneg hS]; rw [abs_zero]] <;> linarith
    · simp only [hi1, hi2, ↓reduceDIte, abs_zero]; linarith

private lemma parallelLayerAct_sigmoid_mem_Icc {K d r L : ℕ} (w : ParallelDNNWeights K d r L)
    (k : Fin K) (m : ℕ) (i : Fin r) (x : EuclideanSpace ℝ (Fin d)) :
    parallelLayerAct Real.sigmoid w k m i x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, (le_abs_self _).trans (abs_parallelLayerAct_le abs_sigmoid_le_one w k m i x)⟩
  induction m generalizing i with
  | zero => exact Real.sigmoid_nonneg _
  | succ l ih => rw [parallelLayerAct_succ]; split_ifs <;> [exact Real.sigmoid_nonneg _; exact ih i]

/-- Every logistic parallel subnetwork output lies in `Set.Icc 0 1`. -/
theorem parallelSubNet_sigmoid_mem_Icc {K d r L : ℕ} (w : ParallelDNNWeights K d r L) (k : Fin K)
    (x : EuclideanSpace ℝ (Fin d)) :
    parallelSubNet Real.sigmoid w k x ∈ Icc (0 : ℝ) 1 :=
  ⟨parallelSubNet_sigmoid_nonneg w k x,
    (le_abs_self _).trans (abs_parallelSubNet_sigmoid_le_one w k x)⟩

private lemma layer0_preact_diff_le {d r L : ℕ} (hd : 1 ≤ d) {n : ℕ} {α_n : ℝ}
    (hα1 : 1 ≤ α_n) (hαn : α_n ≤ Real.log n) (hlog_nonneg : 0 ≤ Real.log n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j : Fin d, x j ∈ Icc (-α_n) α_n)
    {w wBar : ParallelDNNWeights 1 d r L}
    (hwBar_in : ∀ (i : Fin r) (t : Fin (d + 1)),
      |wBar (.input 0 i t) - w (.input 0 i t)| ≤ Real.log n) (i : Fin r) :
    |((∑ j : Fin d, wBar (.input 0 i j.succ) * x j) + wBar (.input 0 i 0)) -
        ((∑ j : Fin d, w (.input 0 i j.succ) * x j) + w (.input 0 i 0))| ≤
      2 * (d : ℝ) * Real.log n ^ 2 := by
  rw [show ((∑ j : Fin d, wBar (.input 0 i j.succ) * x j) + wBar (.input 0 i 0)) -
      ((∑ j : Fin d, w (.input 0 i j.succ) * x j) + w (.input 0 i 0)) =
      (∑ j : Fin d, (wBar (.input 0 i j.succ) - w (.input 0 i j.succ)) * x j) +
        (wBar (.input 0 i 0) - w (.input 0 i 0)) by
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]; simp_rw [sub_mul]]
  have hsum : |∑ j : Fin d, (wBar (.input 0 i j.succ) - w (.input 0 i j.succ)) * x j| ≤
      (d : ℝ) * Real.log n * α_n :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ Real.log n * α_n) fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hwBar_in i j.succ) (abs_le.mpr (hx j)) (abs_nonneg _)
          hlog_nonneg).trans_eq (by simp [mul_assoc]))
  have hdα : 1 ≤ (d : ℝ) * α_n := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hd) hα1
  have h1 := (abs_add_le _ _).trans (add_le_add hsum (hwBar_in i 0))
  nlinarith [mul_le_mul_of_nonneg_right hdα hlog_nonneg,
    mul_le_mul_of_nonneg_left hαn (show 0 ≤ 2 * (d : ℝ) * Real.log n by positivity)]

private lemma layer0_nominal_lower {η : ℝ} {d r L n : ℕ} {δ : ℝ}
    {u v x : EuclideanSpace ℝ (Fin d)} {w : ParallelDNNWeights 1 d r L}
    (hw : IsScaledBoxIndicatorWeights η n δ u v w) (j : Fin d) (hj1 : j.1 < r) :
    (∑ j' : Fin d, w (.input 0 ⟨j.1, hj1⟩ j'.succ) * x j') + w (.input 0 ⟨j.1, hj1⟩ 0) =
      (4 * (d : ℝ) * Real.log n ^ 2 / δ) * (x j - u j) := by
  rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by
      have h1 : (⟨j.1, hj1⟩ : Fin r).1 < 2 * d := by dsimp; omega
      have h2 : (⟨j.1, hj1⟩ : Fin r).1 ≠ j'.1 := fun h ↦ hj' (Fin.ext h.symm)
      have h3 : (⟨j.1, hj1⟩ : Fin r).1 ≠ j'.1 + d := by dsimp; omega
      rw [hw.2.2.1 ⟨j.1, hj1⟩ j' h1 h2 h3, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ j) h), (hw.1 j hj1).1, (hw.1 j hj1).2]; ring

private lemma layer0_nominal_upper {η : ℝ} {d r L n : ℕ} {δ : ℝ}
    {u v x : EuclideanSpace ℝ (Fin d)} {w : ParallelDNNWeights 1 d r L}
    (hw : IsScaledBoxIndicatorWeights η n δ u v w) (j : Fin d) (hj2 : j.1 + d < r) :
    (∑ j' : Fin d, w (.input 0 ⟨j.1 + d, hj2⟩ j'.succ) * x j') + w (.input 0 ⟨j.1 + d, hj2⟩ 0) =
      (4 * (d : ℝ) * Real.log n ^ 2 / δ) * (v j - x j) := by
  rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by
      have h1 : (⟨j.1 + d, hj2⟩ : Fin r).1 < 2 * d := by dsimp; omega
      have h2 : (⟨j.1 + d, hj2⟩ : Fin r).1 ≠ j'.1 := by dsimp; omega
      have h3 : (⟨j.1 + d, hj2⟩ : Fin r).1 ≠ j'.1 + d := fun h ↦
        hj' (Fin.ext (by dsimp at h; omega))
      rw [hw.2.2.1 ⟨j.1 + d, hj2⟩ j' h1 h2 h3, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ j) h), (hw.2.1 j hj2).1, (hw.2.1 j hj2).2]
  ring

private lemma card_filter_lt_of_le {r m : ℕ} (hm : m ≤ r) :
    (Finset.univ.filter fun t : Fin r ↦ t.1 < m).card = m := by
  rw [show (Finset.univ.filter fun t : Fin r ↦ t.1 < m) =
    Finset.univ.map ⟨fun j : Fin m ↦ ⟨j.1, lt_of_lt_of_le j.2 hm⟩,
      fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩ by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun ht ↦ ⟨⟨t.1, ht⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩, Finset.card_map, Finset.card_fin]

private lemma card_filter_ge_of_le {r m : ℕ} (hm : m ≤ r) :
    (Finset.univ.filter fun t : Fin r ↦ ¬ t.1 < m).card = r - m := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
    (p := fun t : Fin r ↦ t.1 < m)
  rw [card_filter_lt_of_le hm, Finset.card_fin] at h; omega

private lemma hidden0_inner_algebra {η L1 : ℝ} {d r : ℕ} (hη0 : 0 < η) (hr : 2 * d ≤ r)
    (hL1_ge3 : 3 ≤ L1) (hηL1_ge : (r : ℝ) + 1 ≤ η * L1) (hL1_le_y : L1 ≤ η * L1 ^ 2)
    {wt : Fin (r + 1) → ℝ} {a : Fin r → ℝ} (ha : ∀ t, a t ∈ Icc (0 : ℝ) 1)
    (ha_in : ∀ t : Fin r, t.1 < 2 * d → 1 - Real.exp (-(2 * (d : ℝ) * L1 ^ 2)) ≤ a t)
    (hwt_lt : ∀ t : Fin r, t.1 < 2 * d → 8 * η * L1 ^ 2 - L1 ≤ wt t.succ)
    (hwt_ge : ∀ t : Fin r, 2 * d ≤ t.1 → -L1 ≤ wt t.succ)
    (hwt0 : -8 * η * L1 ^ 2 * (2 * (d : ℝ) - 1 / 2) - L1 ≤ wt 0) :
    η * L1 ^ 2 ≤ (∑ t : Fin r, wt t.succ * a t) + wt 0 := by
  let A := Finset.univ.filter fun t : Fin r ↦ t.1 < 2 * d
  let Ac := Finset.univ.filter fun t : Fin r ↦ ¬ t.1 < 2 * d
  let E0 := Real.exp (-(2 * (d : ℝ) * L1 ^ 2))
  have hE0_nonneg : 0 ≤ E0 := (Real.exp_pos _).le
  have h1_sub_E0 : 0 ≤ 1 - E0 := by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ 2 * (d : ℝ) * L1 ^ 2))]
  have hsumA : (2 * (d : ℝ)) * (8 * η * L1 ^ 2 * (1 - E0) - L1) ≤ ∑ t ∈ A, wt t.succ * a t := by
    refine (Finset.sum_le_sum (f := fun _ ↦ 8 * η * L1 ^ 2 * (1 - E0) - L1) fun t ht ↦ ?_).trans'
      (by rw [Finset.sum_const, card_filter_lt_of_le hr, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat])
    have ht_lt : t.1 < 2 * d := (Finset.mem_filter.mp ht).2
    have hwb := hwt_lt t ht_lt
    exact (by nlinarith [mul_nonneg (show 0 ≤ L1 by linarith) hE0_nonneg] :
      8 * η * L1 ^ 2 * (1 - E0) - L1 ≤ (8 * η * L1 ^ 2 - L1) * (1 - E0)).trans
      (mul_le_mul hwb (ha_in t ht_lt) h1_sub_E0
        ((by linarith : (0 : ℝ) ≤ 8 * η * L1 ^ 2 - L1).trans hwb))
  have hsumAc : -(((r : ℝ) - 2 * (d : ℝ)) * L1) ≤ ∑ t ∈ Ac, wt t.succ * a t := by
    refine (Finset.sum_le_sum (f := fun _ ↦ -L1) fun t ht ↦ ?_).trans'
      (by rw [Finset.sum_const, card_filter_ge_of_le hr, nsmul_eq_mul, Nat.cast_sub hr,
        Nat.cast_mul, Nat.cast_ofNat]; linarith)
    obtain ⟨ha0, ha1⟩ := ha t; nlinarith [hwt_ge t (not_lt.mp (Finset.mem_filter.mp ht).2)]
  have hE0_term : 16 * (d : ℝ) * η * L1 ^ 2 * E0 ≤ η * L1 ^ 2 :=
    ((by ring : 16 * (d : ℝ) * η * L1 ^ 2 * E0 = 8 * η * ((2 * (d : ℝ) * L1 ^ 2) * E0)).trans_le
      ((mul_le_mul_of_nonneg_left (mul_exp_neg_le_one _) (by positivity)).trans_eq
        (mul_one _))).trans (by nlinarith [show (9 : ℝ) ≤ L1 ^ 2 by nlinarith])
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin r ↦ t.1 < 2 * d)]
  nlinarith [mul_le_mul_of_nonneg_right hηL1_ge (show 0 ≤ L1 by linarith)]

private lemma hidden_succ_inner_algebra {η L1 : ℝ} {r : ℕ} (hr0 : 0 < r)
    (hL1_ge3 : 3 ≤ L1) (hηL1_ge : (r : ℝ) + 1 ≤ η * L1) (hy_ge9 : 9 ≤ η * L1 ^ 2)
    (hL1_le_y : L1 ≤ η * L1 ^ 2) {wt : Fin (r + 1) → ℝ} {a : Fin r → ℝ}
    (ha : ∀ t, a t ∈ Icc (0 : ℝ) 1) (ha0 : 1 - Real.exp (-(η * L1 ^ 2)) ≤ a ⟨0, hr0⟩)
    (hwt_zero : 6 * η * L1 ^ 2 - L1 ≤ wt (⟨0, hr0⟩ : Fin r).succ)
    (hwt_pos : ∀ t : Fin r, 1 ≤ t.1 → -L1 ≤ wt t.succ) (hwt0 : -3 * η * L1 ^ 2 - L1 ≤ wt 0) :
    η * L1 ^ 2 ≤ (∑ t : Fin r, wt t.succ * a t) + wt 0 := by
  let E1 := Real.exp (-(η * L1 ^ 2))
  have hE1_nonneg : 0 ≤ E1 := (Real.exp_pos _).le
  have hE1_le : E1 ≤ 1 / 10 := by
    dsimp [E1]; rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (η * L1 ^ 2)])
  have hterm0 : 6 * η * L1 ^ 2 * (1 - E1) - L1 ≤ wt (⟨0, hr0⟩ : Fin r).succ * a ⟨0, hr0⟩ :=
    (by nlinarith [mul_nonneg (show 0 ≤ L1 by linarith) hE1_nonneg] :
      6 * η * L1 ^ 2 * (1 - E1) - L1 ≤ (6 * η * L1 ^ 2 - L1) * (1 - E1)).trans
      (mul_le_mul hwt_zero ha0 (by linarith)
        ((by linarith : (0 : ℝ) ≤ 6 * η * L1 ^ 2 - L1).trans hwt_zero))
  have hrest : -(((r : ℝ) - 1) * L1) ≤
      ∑ t ∈ Finset.univ.erase (⟨0, hr0⟩ : Fin r), wt t.succ * a t := by
    refine (Finset.sum_le_sum (f := fun _ ↦ -L1) fun t ht ↦ ?_).trans'
      (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
        nsmul_eq_mul, Nat.cast_sub hr0, Nat.cast_one]; linarith)
    obtain ⟨hat0, hat1⟩ := ha t
    nlinarith [hwt_pos t (Nat.one_le_iff_ne_zero.mpr fun h0 ↦
      (Finset.mem_erase.mp ht).1 (Fin.ext h0))]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hr0⟩ : Fin r))]
  nlinarith [mul_le_mul_of_nonneg_right hηL1_ge (show 0 ≤ L1 by linarith)]

private lemma hidden0_outer_algebra {η L1 : ℝ} {d r : ℕ} (hη0 : 0 < η) (hd : 1 ≤ d) (hr : 2 * d ≤ r)
    (hL1_ge3 : 3 ≤ L1) (hηL1_ge : (r : ℝ) + 1 ≤ η * L1) (hL1_le_y : L1 ≤ η * L1 ^ 2)
    {wt : Fin (r + 1) → ℝ} {a : Fin r → ℝ} (ha : ∀ t, a t ∈ Icc (0 : ℝ) 1)
    {i0 : Fin r} (hi0_lt : i0.1 < 2 * d) (hi0_act : a i0 ≤ Real.exp (-(2 * (d : ℝ) * L1 ^ 2)))
    (hwt_lt : ∀ t : Fin r, t.1 < 2 * d → wt t.succ ≤ 8 * η * L1 ^ 2 + L1)
    (hwt_ge : ∀ t : Fin r, 2 * d ≤ t.1 → wt t.succ ≤ L1)
    (hwt0 : wt 0 ≤ -8 * η * L1 ^ 2 * (2 * (d : ℝ) - 1 / 2) + L1) :
    (∑ t : Fin r, wt t.succ * a t) + wt 0 ≤ -(η * L1 ^ 2) := by
  let A := Finset.univ.filter fun t : Fin r ↦ t.1 < 2 * d
  let Ac := Finset.univ.filter fun t : Fin r ↦ ¬ t.1 < 2 * d
  have hi0_mem : i0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0_lt⟩
  let E0 := Real.exp (-(2 * (d : ℝ) * L1 ^ 2))
  have hterm_i0 : wt i0.succ * a i0 ≤ (8 * η * L1 ^ 2 + L1) * E0 :=
    mul_le_mul (hwt_lt i0 hi0_lt) hi0_act (ha i0).1 (by positivity)
  have hsumA_erase : ∑ t ∈ A.erase i0, wt t.succ * a t ≤
      (2 * (d : ℝ) - 1) * (8 * η * L1 ^ 2 + L1) :=
    (Finset.sum_le_sum (g := fun _ ↦ 8 * η * L1 ^ 2 + L1) fun t ht ↦ by
      obtain ⟨hat0, hat1⟩ := ha t
      nlinarith [hwt_lt t (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).2]).trans_eq
      (by rw [Finset.sum_const, Finset.card_erase_of_mem hi0_mem, card_filter_lt_of_le hr,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ 2 * d), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one])
  have hsumAc : ∑ t ∈ Ac, wt t.succ * a t ≤ ((r : ℝ) - 2 * (d : ℝ)) * L1 :=
    (Finset.sum_le_sum (g := fun _ ↦ L1) fun t ht ↦ by
      obtain ⟨hat0, hat1⟩ := ha t
      nlinarith [hwt_ge t (not_lt.mp (Finset.mem_filter.mp ht).2)]).trans_eq
      (by rw [Finset.sum_const, card_filter_ge_of_le hr, nsmul_eq_mul, Nat.cast_sub hr,
        Nat.cast_mul, Nat.cast_ofNat])
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hE0_term : (8 * η * L1 ^ 2 + L1) * E0 ≤ η * L1 ^ 2 := by
    calc (8 * η * L1 ^ 2 + L1) * E0 ≤ (9 * (d : ℝ) * η * L1 ^ 2) * E0 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
      _ = (9 / 2) * η * ((2 * (d : ℝ) * L1 ^ 2) * E0) := by ring
      _ ≤ (9 / 2) * η * 1 := mul_le_mul_of_nonneg_left (mul_exp_neg_le_one _) (by positivity)
      _ ≤ η * L1 ^ 2 := by nlinarith [show (9 : ℝ) ≤ L1 ^ 2 by nlinarith]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin r ↦ t.1 < 2 * d),
    ← Finset.add_sum_erase A _ hi0_mem]
  nlinarith [mul_le_mul_of_nonneg_right hηL1_ge (show 0 ≤ L1 by linarith)]

private lemma hidden_succ_outer_algebra {η L1 : ℝ} {r : ℕ} (hη0 : 0 < η) (hr0 : 0 < r)
    (hL1_ge3 : 3 ≤ L1) (hηL1_ge : (r : ℝ) + 1 ≤ η * L1) (hy_ge9 : 9 ≤ η * L1 ^ 2)
    (hL1_le_y : L1 ≤ η * L1 ^ 2) {wt : Fin (r + 1) → ℝ} {a : Fin r → ℝ}
    (ha : ∀ t, a t ∈ Icc (0 : ℝ) 1) (ha0 : a ⟨0, hr0⟩ ≤ Real.exp (-(η * L1 ^ 2)))
    (hwt_zero : wt (⟨0, hr0⟩ : Fin r).succ ≤ 6 * η * L1 ^ 2 + L1)
    (hwt_pos : ∀ t : Fin r, 1 ≤ t.1 → wt t.succ ≤ L1) (hwt0 : wt 0 ≤ -3 * η * L1 ^ 2 + L1) :
    (∑ t : Fin r, wt t.succ * a t) + wt 0 ≤ -(η * L1 ^ 2) := by
  let E1 := Real.exp (-(η * L1 ^ 2))
  have hE1_le : E1 ≤ 1 / 10 := by
    dsimp [E1]; rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (η * L1 ^ 2)])
  have hterm0 : wt (⟨0, hr0⟩ : Fin r).succ * a ⟨0, hr0⟩ ≤ (6 * η * L1 ^ 2 + L1) * E1 :=
    mul_le_mul hwt_zero ha0 (ha ⟨0, hr0⟩).1 (by positivity)
  have hrest : ∑ t ∈ Finset.univ.erase (⟨0, hr0⟩ : Fin r), wt t.succ * a t ≤ ((r : ℝ) - 1) * L1 :=
    (Finset.sum_le_sum (g := fun _ ↦ L1) fun t ht ↦ by
      obtain ⟨hat0, hat1⟩ := ha t
      nlinarith [hwt_pos t (Nat.one_le_iff_ne_zero.mpr fun h0 ↦
        (Finset.mem_erase.mp ht).1 (Fin.ext h0))]).trans_eq
      (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
        nsmul_eq_mul, Nat.cast_sub hr0, Nat.cast_one])
  have h7 : (6 * η * L1 ^ 2 + L1) * E1 ≤ η * L1 ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith : 6 * η * L1 ^ 2 + L1 ≤ 7 * (η * L1 ^ 2))
      (Real.exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_left hE1_le (by positivity)).trans (by linarith))
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hr0⟩ : Fin r))]
  nlinarith [mul_le_mul_of_nonneg_right hηL1_ge (show 0 ≤ L1 by linarith)]

private lemma layer0_inner_act_ge {η : ℝ} {d r L n : ℕ} (hd : 1 ≤ d) {δ α_n : ℝ}
    (hδ0 : 0 < δ) (hα1 : 1 ≤ α_n) (hαn : α_n ≤ Real.log n) (hlog0 : 0 ≤ Real.log n)
    {u v x : EuclideanSpace ℝ (Fin d)} (hx_box : ∀ j : Fin d, x j ∈ Icc (-α_n) α_n)
    (hx_in : ∀ j : Fin d, x j ∈ Icc (u j + δ) (v j - δ))
    {w wBar : ParallelDNNWeights 1 d r L} (hw : IsScaledBoxIndicatorWeights η n δ u v w)
    (hwBar_in : ∀ (i : Fin r) (t : Fin (d + 1)),
      |wBar (.input 0 i t) - w (.input 0 i t)| ≤ Real.log n) (t : Fin r) (ht : t.1 < 2 * d) :
    1 - Real.exp (-(2 * (d : ℝ) * Real.log n ^ 2)) ≤
      parallelLayerAct Real.sigmoid wBar 0 0 t x := by
  have hdiff := layer0_preact_diff_le hd hα1 hαn hlog0 hx_box hwBar_in t
  have hnom : 4 * (d : ℝ) * Real.log n ^ 2 ≤
      (∑ j' : Fin d, w (.input 0 t j'.succ) * x j') + w (.input 0 t 0) := by
    by_cases ht1 : t.1 < d
    · let j : Fin d := ⟨t.1, ht1⟩
      rw [show t = ⟨j.1, t.2⟩ from rfl, layer0_nominal_lower hw j t.2]
      exact (div_mul_cancel₀ _ hδ0.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (by linarith [(hx_in j).1]) (div_nonneg (by positivity) hδ0.le))
    · let j : Fin d := ⟨t.1 - d, by omega⟩
      have hj2 : j.1 + d < r := by dsimp [j]; omega
      rw [show t = ⟨j.1 + d, hj2⟩ from Fin.ext (by dsimp [j]; omega), layer0_nominal_upper hw j hj2]
      exact (div_mul_cancel₀ _ hδ0.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (by linarith [(hx_in j).2]) (div_nonneg (by positivity) hδ0.le))
  rw [parallelLayerAct_zero]
  exact (one_sub_exp_neg_le_sigmoid _).trans (Real.sigmoid_le (by linarith [(abs_le.mp hdiff).1]))

private lemma layer0_outer_exists_act_le {η : ℝ} {d r L n : ℕ} (hd : 1 ≤ d) (hr : 2 * d ≤ r)
    {δ α_n : ℝ} (hδ0 : 0 < δ) (hα1 : 1 ≤ α_n) (hαn : α_n ≤ Real.log n) (hlog0 : 0 ≤ Real.log n)
    {u v x : EuclideanSpace ℝ (Fin d)} (hx_box : ∀ j : Fin d, x j ∈ Icc (-α_n) α_n)
    (hx_out : ∃ j : Fin d, x j ∉ Icc (u j - δ) (v j + δ))
    {w wBar : ParallelDNNWeights 1 d r L} (hw : IsScaledBoxIndicatorWeights η n δ u v w)
    (hwBar_in : ∀ (i : Fin r) (t : Fin (d + 1)),
      |wBar (.input 0 i t) - w (.input 0 i t)| ≤ Real.log n) :
    ∃ i0 : Fin r, i0.1 < 2 * d ∧
      parallelLayerAct Real.sigmoid wBar 0 0 i0 x ≤
        Real.exp (-(2 * (d : ℝ) * Real.log n ^ 2)) := by
  obtain ⟨j0, hj0⟩ := hx_out
  rw [mem_Icc, not_and_or, not_le, not_le] at hj0
  rcases hj0 with hlt_u | hgt_v
  · refine ⟨⟨j0.1, by omega⟩, lt_of_lt_of_le j0.2 (by omega), ?_⟩
    have hdiff := layer0_preact_diff_le hd hα1 hαn hlog0 hx_box hwBar_in ⟨j0.1, by omega⟩
    have hnom := layer0_nominal_lower (x := x) hw j0 (by omega)
    have hnom_le := (mul_le_mul_of_nonneg_left (by linarith : x j0 - u j0 ≤ -δ)
      (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * d * Real.log n ^ 2) hδ0.le)).trans_eq
      (by rw [mul_neg, div_mul_cancel₀ _ hδ0.ne'])
    rw [parallelLayerAct_zero]
    exact (Real.sigmoid_le (by linarith [(abs_le.mp hdiff).2, hnom])).trans (sigmoid_le_exp _)
  · refine ⟨⟨j0.1 + d, by omega⟩, by simp only; omega, ?_⟩
    have hdiff := layer0_preact_diff_le hd hα1 hαn hlog0 hx_box hwBar_in ⟨j0.1 + d, by omega⟩
    have hnom := layer0_nominal_upper (x := x) hw j0 (by omega)
    have hnom_le := (mul_le_mul_of_nonneg_left (by linarith : v j0 - x j0 ≤ -δ)
      (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * d * Real.log n ^ 2) hδ0.le)).trans_eq
      (by rw [mul_neg, div_mul_cancel₀ _ hδ0.ne'])
    rw [parallelLayerAct_zero]
    exact (Real.sigmoid_le (by linarith [(abs_le.mp hdiff).2, hnom])).trans (sigmoid_le_exp _)

private lemma scaledBoxIndicator_log_setup {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {d r n s : ℕ}
    (hd : 1 ≤ d) (hr : 2 * d ≤ r) (hnr : ((r : ℝ) + 1) / η ≤ Real.log n)
    (hns : (s : ℝ) / η ≤ Real.log n) :
    (r : ℝ) + 1 ≤ η * Real.log n ∧ 3 ≤ Real.log n ∧ 0 < (n : ℝ) ∧
      9 ≤ η * Real.log n ^ 2 ∧ Real.log n ≤ η * Real.log n ^ 2 ∧
      Real.exp (-(η * Real.log n ^ 2)) ≤ 1 / (n : ℝ) ^ s := by
  have hr1_ge3 : (3 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ r + 1)
  let L1 := Real.log n
  have hηL1_ge : (r : ℝ) + 1 ≤ η * L1 := by have := (div_le_iff₀ hη0).mp hnr; dsimp [L1]; linarith
  have hL1_ge3 : 3 ≤ L1 := by nlinarith
  have hn_pos : 0 < (n : ℝ) := by
    by_contra hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm (not_lt.mp hle) (Nat.cast_nonneg n)
    subst hn0; simp [L1] at hL1_ge3; linarith
  have hsη : (s : ℝ) ≤ η * L1 := by have := (div_le_iff₀ hη0).mp hns; dsimp [L1]; linarith
  refine ⟨hηL1_ge, hL1_ge3, hn_pos,
    by nlinarith [mul_le_mul (show 3 ≤ η * L1 by linarith) hL1_ge3 (by positivity) (by positivity)],
    by nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ η * L1 by linarith)
        (show 0 ≤ L1 by positivity)], ?_⟩
  rw [← exp_neg_nat_mul_log_eq hn_pos s]
  exact Real.exp_le_exp.mpr
    (by nlinarith [mul_le_mul_of_nonneg_right hsη (show 0 ≤ Real.log n by linarith)])

/-- Perturbation-robust inner bound for any `η`-scaled box-indicator subnetwork (`0 < η ≤ 1`):
on `∏_j [u_j + δ, v_j - δ]`, the perturbed subnetwork outputs at least `1 - 1 / n^s`. -/
theorem parallelSubNet_scaledBoxIndicator_inner {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d r L n s : ℕ} (hd : 1 ≤ d) (hL : 2 ≤ L) (hr : 2 * d ≤ r)
    (hnr : ((r : ℝ) + 1) / η ≤ Real.log n) (hns : (s : ℝ) / η ≤ Real.log n)
    {δ α_n : ℝ} (hδ0 : 0 < δ) (hα1 : 1 ≤ α_n) (hαn : α_n ≤ Real.log n)
    {u v x : EuclideanSpace ℝ (Fin d)} (hx_box : ∀ j : Fin d, x j ∈ Icc (-α_n) α_n)
    (hx_in : ∀ j : Fin d, x j ∈ Icc (u j + δ) (v j - δ))
    {w wBar : ParallelDNNWeights 1 d r L} (hw : IsScaledBoxIndicatorWeights η n δ u v w)
    (hwBar_in : ∀ (i : Fin r) (t : Fin (d + 1)),
      |wBar (.input 0 i t) - w (.input 0 i t)| ≤ Real.log n)
    (hwBar_hid : ∀ (l : Fin (L - 1)) (i : Fin r) (t : Fin (r + 1)),
      |wBar (.hidden l 0 i t) - w (.hidden l 0 i t)| ≤ Real.log n) :
    1 - 1 / (n : ℝ) ^ s ≤ parallelSubNet Real.sigmoid wBar 0 x := by
  have hr0 : 0 < r := by omega
  have hl0 : 0 < L - 1 := by omega
  obtain ⟨hηL1_ge, hL1_ge3, _, hy_ge9, hL1_le_y, hexp_le⟩ :=
    scaledBoxIndicator_log_setup hη0 hη1 hd hr hnr hns
  have hact1 : 1 - Real.exp (-(η * Real.log n ^ 2)) ≤
      parallelLayerAct Real.sigmoid wBar 0 1 ⟨0, hr0⟩ x := by
    rw [parallelLayerAct_succ_of_lt _ _ _ hl0]; have hw0 := hw.2.2.2.1 hl0 hr0
    exact (one_sub_exp_neg_le_sigmoid _).trans (Real.sigmoid_le (hidden0_inner_algebra hη0 hr
      hL1_ge3 hηL1_ge hL1_le_y (wt := fun t ↦ wBar (.hidden ⟨0, hl0⟩ 0 ⟨0, hr0⟩ t))
      (fun t ↦ parallelLayerAct_sigmoid_mem_Icc wBar 0 0 t x)
      (layer0_inner_act_ge hd hδ0 hα1 hαn (by linarith) hx_box hx_in hw hwBar_in)
      (fun t ht ↦ by linarith [(abs_le.mp (hwBar_hid ⟨0, hl0⟩ ⟨0, hr0⟩ t.succ)).1, hw0.1 t ht])
      (fun t ht ↦ by linarith [(abs_le.mp (hwBar_hid ⟨0, hl0⟩ ⟨0, hr0⟩ t.succ)).1, hw0.2.2 t ht])
      (by linarith [(abs_le.mp (hwBar_hid ⟨0, hl0⟩ ⟨0, hr0⟩ 0)).1, hw0.2.1])))
  have hind (m : ℕ) (hm1 : 1 ≤ m) (hmL : m ≤ L - 1) :
      1 - Real.exp (-(η * Real.log n ^ 2)) ≤
        parallelLayerAct Real.sigmoid wBar 0 m ⟨0, hr0⟩ x := by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact hact1
      · have hm_lt : m < L - 1 := by omega
        rw [parallelLayerAct_succ_of_lt _ _ _ hm_lt]; have hwm := hw.2.2.2.2 ⟨m, hm_lt⟩ hr0 hm_pos
        exact (one_sub_exp_neg_le_sigmoid _).trans (Real.sigmoid_le (hidden_succ_inner_algebra hr0
          hL1_ge3 hηL1_ge hy_ge9 hL1_le_y (wt := fun t ↦ wBar (.hidden ⟨m, hm_lt⟩ 0 ⟨0, hr0⟩ t))
          (fun t ↦ parallelLayerAct_sigmoid_mem_Icc wBar 0 m t x) (ih hm_pos hm_lt.le)
          (by linarith [(abs_le.mp (hwBar_hid ⟨m, hm_lt⟩ ⟨0, hr0⟩ (⟨0, hr0⟩ : Fin r).succ)).1,
                hwm.1])
          (fun t ht ↦ by linarith [(abs_le.mp (hwBar_hid ⟨m, hm_lt⟩ ⟨0, hr0⟩ t.succ)).1,
                           hwm.2.2 t ht])
          (by linarith [(abs_le.mp (hwBar_hid ⟨m, hm_lt⟩ ⟨0, hr0⟩ 0)).1, hwm.2.1])))
  rw [parallelSubNet_of_pos _ _ _ hr0]; linarith [hind (L - 1) hl0 le_rfl]

/-- Perturbation-robust outer bound for any `η`-scaled box-indicator subnetwork (`0 < η ≤ 1`),
valid **without** any side-length lower bound `2 * δ ≤ v j - u j`: whenever
`x j ∉ [u_j - δ, v_j + δ]` for some coordinate `j`, the perturbed subnetwork outputs at most
`1 / n^s`. -/
theorem parallelSubNet_scaledBoxIndicator_outer {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d r L n s : ℕ} (hd : 1 ≤ d) (hL : 2 ≤ L) (hr : 2 * d ≤ r)
    (hnr : ((r : ℝ) + 1) / η ≤ Real.log n) (hns : (s : ℝ) / η ≤ Real.log n)
    {δ α_n : ℝ} (hδ0 : 0 < δ) (hα1 : 1 ≤ α_n) (hαn : α_n ≤ Real.log n)
    {u v x : EuclideanSpace ℝ (Fin d)} (hx_box : ∀ j : Fin d, x j ∈ Icc (-α_n) α_n)
    (hx_out : ∃ j : Fin d, x j ∉ Icc (u j - δ) (v j + δ))
    {w wBar : ParallelDNNWeights 1 d r L} (hw : IsScaledBoxIndicatorWeights η n δ u v w)
    (hwBar_in : ∀ (i : Fin r) (t : Fin (d + 1)),
      |wBar (.input 0 i t) - w (.input 0 i t)| ≤ Real.log n)
    (hwBar_hid : ∀ (l : Fin (L - 1)) (i : Fin r) (t : Fin (r + 1)),
      |wBar (.hidden l 0 i t) - w (.hidden l 0 i t)| ≤ Real.log n) :
    parallelSubNet Real.sigmoid wBar 0 x ≤ 1 / (n : ℝ) ^ s := by
  have hr0 : 0 < r := by omega
  have hl0 : 0 < L - 1 := by omega
  obtain ⟨hηL1_ge, hL1_ge3, _, hy_ge9, hL1_le_y, hexp_le⟩ :=
    scaledBoxIndicator_log_setup hη0 hη1 hd hr hnr hns
  obtain ⟨i0, hi0_lt, hi0_act⟩ :=
    layer0_outer_exists_act_le hd hr hδ0 hα1 hαn (by linarith) hx_box hx_out hw hwBar_in
  have hact1 : parallelLayerAct Real.sigmoid wBar 0 1 ⟨0, hr0⟩ x ≤
      Real.exp (-(η * Real.log n ^ 2)) := by
    rw [parallelLayerAct_succ_of_lt _ _ _ hl0]; have hw0 := hw.2.2.2.1 hl0 hr0
    exact (Real.sigmoid_le (hidden0_outer_algebra hη0 hd hr hL1_ge3 hηL1_ge hL1_le_y
      (wt := fun t ↦ wBar (.hidden ⟨0, hl0⟩ 0 ⟨0, hr0⟩ t))
      (fun t ↦ parallelLayerAct_sigmoid_mem_Icc wBar 0 0 t x) hi0_lt hi0_act
      (fun t ht ↦ by linarith [(abs_le.mp (hwBar_hid ⟨0, hl0⟩ ⟨0, hr0⟩ t.succ)).2, hw0.1 t ht])
      (fun t ht ↦ by linarith [(abs_le.mp (hwBar_hid ⟨0, hl0⟩ ⟨0, hr0⟩ t.succ)).2, hw0.2.2 t ht])
      (by linarith [(abs_le.mp (hwBar_hid ⟨0, hl0⟩ ⟨0, hr0⟩ 0)).2, hw0.2.1]))).trans
      (sigmoid_le_exp _)
  have hind (m : ℕ) (hm1 : 1 ≤ m) (hmL : m ≤ L - 1) :
      parallelLayerAct Real.sigmoid wBar 0 m ⟨0, hr0⟩ x ≤ Real.exp (-(η * Real.log n ^ 2)) := by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact hact1
      · have hm_lt : m < L - 1 := by omega
        rw [parallelLayerAct_succ_of_lt _ _ _ hm_lt]; have hwm := hw.2.2.2.2 ⟨m, hm_lt⟩ hr0 hm_pos
        exact (Real.sigmoid_le (hidden_succ_outer_algebra hη0 hr0 hL1_ge3 hηL1_ge hy_ge9 hL1_le_y
          (wt := fun t ↦ wBar (.hidden ⟨m, hm_lt⟩ 0 ⟨0, hr0⟩ t))
          (fun t ↦ parallelLayerAct_sigmoid_mem_Icc wBar 0 m t x) (ih hm_pos hm_lt.le)
          (by linarith [(abs_le.mp (hwBar_hid ⟨m, hm_lt⟩ ⟨0, hr0⟩ (⟨0, hr0⟩ : Fin r).succ)).2,
                hwm.1])
          (fun t ht ↦ by linarith [(abs_le.mp (hwBar_hid ⟨m, hm_lt⟩ ⟨0, hr0⟩ t.succ)).2,
                           hwm.2.2 t ht])
          (by linarith [(abs_le.mp (hwBar_hid ⟨m, hm_lt⟩ ⟨0, hr0⟩ 0)).2, hwm.2.1]))).trans
          (sigmoid_le_exp _)
  rw [parallelSubNet_of_pos _ _ _ hr0]; exact (hind (L - 1) hl0 le_rfl).trans hexp_le

/-- Perturbation-robust box-indicator single-subnetwork approximation on `[-α_n, α_n]^d` under
coordinatewise `log n` perturbations of input and hidden weights: outputs at least `1 - 1 / n^s` on
the `δ`-interior `∏_j [u_j + δ, v_j - δ]` and at most `1 / n^s` outside the `δ`-enlargement
`∏_j [u_j - δ, v_j + δ]`. -/
theorem parallelSubNet_boxIndicator_le5 {d r L n s : ℕ} (hd : 1 ≤ d) (hL : 2 ≤ L)
    (hr : 2 * d ≤ r) (hn8d : 8 * d ≤ n) (hnr : Real.exp ((r : ℝ) + 1) ≤ (n : ℝ))
    (hns : Real.exp (s : ℝ) ≤ (n : ℝ)) {δ α_n : ℝ} (hδ0 : 0 < δ)
    (hα1 : 1 ≤ α_n) (hαn : α_n ≤ Real.log n) {u v x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin d, x j ∈ Icc (-α_n) α_n)
    {w wBar : ParallelDNNWeights 1 d r L} (hw : IsBoxIndicatorWeights n δ u v w)
    (hwBar_in : ∀ (i : Fin r) (t : Fin (d + 1)),
      |wBar (.input 0 i t) - w (.input 0 i t)| ≤ Real.log n)
    (hwBar_hid : ∀ (l : Fin (L - 1)) (i : Fin r) (t : Fin (r + 1)),
      |wBar (.hidden l 0 i t) - w (.hidden l 0 i t)| ≤ Real.log n) :
    ((∀ j : Fin d, x j ∈ Icc (u j + δ) (v j - δ)) →
      1 - 1 / (n : ℝ) ^ s ≤ parallelSubNet Real.sigmoid wBar 0 x) ∧
    ((∃ j : Fin d, x j ∉ Icc (u j - δ) (v j + δ)) →
      parallelSubNet Real.sigmoid wBar 0 x ≤ 1 / (n : ℝ) ^ s) := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnr' : ((r : ℝ) + 1) / 1 ≤ Real.log n := by
    rw [div_one, ← Real.exp_le_exp, Real.exp_log hn_pos]; exact hnr
  have hns' : (s : ℝ) / 1 ≤ Real.log n := by
    rw [div_one, ← Real.exp_le_exp, Real.exp_log hn_pos]; exact hns
  exact ⟨fun hx_in ↦ parallelSubNet_scaledBoxIndicator_inner zero_lt_one le_rfl hd hL hr hnr' hns'
      hδ0 hα1 hαn hx hx_in hw hwBar_in hwBar_hid,
    fun hx_out ↦ parallelSubNet_scaledBoxIndicator_outer zero_lt_one le_rfl hd hL hr hnr' hns'
      hδ0 hα1 hαn hx hx_out hw hwBar_in hwBar_hid⟩

end IndicatorNetwork

/-! ### 2. Shifted Half-Open Dyadic Cube Covering and Border Probability -/

section DyadicCovering

/-- Shifted `1`-dimensional dyadic grid point `-2^{-k} + τ + r * 2^{-k}` (`r : Fin (2^k + 2)`). -/
def dyadicGridPt (k : ℕ) (τ : ℝ) (r : Fin (2 ^ k + 2)) : ℝ :=
  -(1 / (2 : ℝ) ^ k) + τ + (r.1 : ℝ) * (1 / (2 : ℝ) ^ k)

/-- Definitional expansion of `dyadicGridPt`. -/
@[simp, grind =]
theorem dyadicGridPt_def (k : ℕ) (τ : ℝ) (r : Fin (2 ^ k + 2)) :
    dyadicGridPt k τ r = -(1 / (2 : ℝ) ^ k) + τ + (r.1 : ℝ) * (1 / (2 : ℝ) ^ k) := by rfl

/-- Lower corner vector of cell `m : Fin d → Fin (2 ^ k + 1)` for shift `τ : Fin d → ℝ`. -/
def dyadicCellLo {d : ℕ} (k : ℕ) (τ : Fin d → ℝ) (m : Fin d → Fin (2 ^ k + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  toLp 2 fun j ↦ dyadicGridPt k (τ j) ⟨(m j).1, by omega⟩

@[simp, grind =]
theorem dyadicCellLo_apply {d : ℕ} (k : ℕ) (τ : Fin d → ℝ) (m : Fin d → Fin (2 ^ k + 1))
    (j : Fin d) :
    dyadicCellLo k τ m j = dyadicGridPt k (τ j) ⟨(m j).1, by omega⟩ := by rfl

/-- Upper corner vector of cell `m : Fin d → Fin (2 ^ k + 1)` for shift `τ : Fin d → ℝ`. -/
def dyadicCellHi {d : ℕ} (k : ℕ) (τ : Fin d → ℝ) (m : Fin d → Fin (2 ^ k + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  toLp 2 fun j ↦ dyadicGridPt k (τ j) ⟨(m j).1 + 1, by omega⟩

@[simp, grind =]
theorem dyadicCellHi_apply {d : ℕ} (k : ℕ) (τ : Fin d → ℝ) (m : Fin d → Fin (2 ^ k + 1))
    (j : Fin d) :
    dyadicCellHi k τ m j = dyadicGridPt k (τ j) ⟨(m j).1 + 1, by omega⟩ := by rfl

@[grind =]
theorem dyadicCellHi_sub_dyadicCellLo {d : ℕ} (k : ℕ) (τ : Fin d → ℝ)
    (m : Fin d → Fin (2 ^ k + 1)) (j : Fin d) :
    dyadicCellHi k τ m j - dyadicCellLo k τ m j = 1 / (2 : ℝ) ^ k := by
  simp [dyadicGridPt, Nat.cast_add]; ring

/-- Center `z_A` of cell `m : Fin d → Fin (2 ^ k + 1)` at scale `k`. -/
def dyadicCellCenter {d : ℕ} (k : ℕ) (τ : Fin d → ℝ) (m : Fin d → Fin (2 ^ k + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  toLp 2 fun j ↦ (dyadicCellLo k τ m j + dyadicCellHi k τ m j) / 2

@[simp, grind =]
theorem dyadicCellCenter_apply {d : ℕ} (k : ℕ) (τ : Fin d → ℝ) (m : Fin d → Fin (2 ^ k + 1))
    (j : Fin d) :
    dyadicCellCenter k τ m j = (dyadicCellLo k τ m j + dyadicCellHi k τ m j) / 2 := by rfl

/-- Half-open shifted dyadic cube `∏_j [u_j, v_j)` indexed by `m : Fin d → Fin (2 ^ k + 1)`. -/
def dyadicHalfOpenCell {d : ℕ} (k : ℕ) (τ : Fin d → ℝ) (m : Fin d → Fin (2 ^ k + 1)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Ico (dyadicCellLo k τ m j) (dyadicCellHi k τ m j)}

@[simp, grind =]
theorem mem_dyadicHalfOpenCell_iff {d : ℕ} {k : ℕ} {τ : Fin d → ℝ}
    {m : Fin d → Fin (2 ^ k + 1)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ dyadicHalfOpenCell k τ m ↔
      ∀ j : Fin d, x j ∈ Ico (dyadicCellLo k τ m j) (dyadicCellHi k τ m j) := by rfl

/-- Coordinatewise `δ`-border set `{x | ∃ j r, |x j - dyadicGridPt k (τ j) r| ≤ δ}` bounding the
union of `δ`-boundaries of all cells at scale `k`. -/
def dyadicBorderSet {d : ℕ} (k : ℕ) (τ : Fin d → ℝ) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ (j : Fin d) (r : Fin (2 ^ k + 2)), |x j - dyadicGridPt k (τ j) r| ≤ δ}

@[simp, grind =]
theorem mem_dyadicBorderSet_iff {d : ℕ} {k : ℕ} {τ : Fin d → ℝ} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ dyadicBorderSet k τ δ ↔
      ∃ (j : Fin d) (r : Fin (2 ^ k + 2)), |x j - dyadicGridPt k (τ j) r| ≤ δ := by rfl

/-- Measurability of `dyadicBorderSet k τ δ`. -/
theorem measurableSet_dyadicBorderSet {d : ℕ} (k : ℕ) (τ : Fin d → ℝ) (δ : ℝ) :
    MeasurableSet (dyadicBorderSet k τ δ) := by
  rw [show dyadicBorderSet k τ δ = ⋃ (j : Fin d) (r : Fin (2 ^ k + 2)),
      {x : EuclideanSpace ℝ (Fin d) | |x j - dyadicGridPt k (τ j) r| ≤ δ} by
    ext x; simp [dyadicBorderSet]]
  refine MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun r ↦ ?_
  exact (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).abs)
    continuous_const).measurableSet

/-- For `1 ≤ k` and `τ j ∈ (0, 2^{-k})`, all cell corners `dyadicCellLo` and `dyadicCellHi` lie in
`[-1, 2]`. -/
theorem dyadicCell_corners_mem_Icc {d : ℕ} {k : ℕ} (hk : 1 ≤ k) {τ : Fin d → ℝ}
    (hτ : ∀ j : Fin d, τ j ∈ Ioo (0 : ℝ) (1 / (2 : ℝ) ^ k))
    (m : Fin d → Fin (2 ^ k + 1)) (j : Fin d) :
    dyadicCellLo k τ m j ∈ Icc (-1 : ℝ) 2 ∧ dyadicCellHi k τ m j ∈ Icc (-1 : ℝ) 2 := by
  let h := 1 / (2 : ℝ) ^ k
  have hh_pos : 0 < h := by positivity
  have hh_le : h ≤ 1 / 2 :=
    one_div_le_one_div_of_le zero_lt_two (by simpa using pow_le_pow_right₀ (by norm_num) hk)
  have hm_hi : ((m j).1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_succ_iff.mp (m j).2
  obtain ⟨hτ0, hτh⟩ := hτ j
  have hmh_lo : 0 ≤ ((m j).1 : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
  have hmh_hi : ((m j).1 : ℝ) * h ≤ 1 :=
    (mul_le_mul_of_nonneg_right hm_hi hh_pos.le).trans_eq (mul_one_div_cancel (by positivity))
  have hhi : dyadicCellHi k τ m j = -h + τ j + (((m j).1 : ℝ) + 1) * h := by
    simp [dyadicCellHi, dyadicGridPt, Nat.cast_add]; ring
  rw [show dyadicCellLo k τ m j = -h + τ j + ((m j).1 : ℝ) * h from rfl, hhi]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Pairwise disjointness of `dyadicHalfOpenCell k τ m` across `m : Fin d → Fin (2 ^ k + 1)`. -/
theorem pairwise_disjoint_dyadicHalfOpenCell {d : ℕ} (k : ℕ) (τ : Fin d → ℝ) :
    Pairwise fun m₁ m₂ : Fin d → Fin (2 ^ k + 1) ↦
      Disjoint (dyadicHalfOpenCell k τ m₁) (dyadicHalfOpenCell k τ m₂) := by
  intro m₁ m₂ hne; rw [Set.disjoint_left]; intro x hx1 hx2
  obtain ⟨j, hj⟩ : ∃ j : Fin d, m₁ j ≠ m₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hh_pos : 0 < 1 / (2 : ℝ) ^ k := by positivity
  rcases lt_trichotomy (m₁ j).1 (m₂ j).1 with hlt | heq | hgt
  · have hle : ((m₁ j).1 : ℝ) + 1 ≤ (m₂ j).1 := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hhi_lo : dyadicCellHi k τ m₁ j ≤ dyadicCellLo k τ m₂ j := by
      simp only [dyadicCellHi_apply, dyadicCellLo_apply, dyadicGridPt, Nat.cast_add, Nat.cast_one]
      nlinarith
    linarith [(hx1 j).2, (hx2 j).1]
  · exact hj (Fin.ext heq)
  · have hle : ((m₂ j).1 : ℝ) + 1 ≤ (m₁ j).1 := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hhi_lo : dyadicCellHi k τ m₂ j ≤ dyadicCellLo k τ m₁ j := by
      simp only [dyadicCellHi_apply, dyadicCellLo_apply, dyadicGridPt, Nat.cast_add, Nat.cast_one]
      nlinarith
    linarith [(hx2 j).2, (hx1 j).1]

/-- Every `x ∈ EuclideanSpace.unitCube d` belongs to a unique shifted dyadic half-open cell
`dyadicHalfOpenCell k τ m` whenever `τ j ∈ (0, 2^{-k})`. -/
theorem exists_unique_mem_dyadicHalfOpenCell {d : ℕ} (k : ℕ) {τ : Fin d → ℝ}
    (hτ : ∀ j : Fin d, τ j ∈ Ioo (0 : ℝ) (1 / (2 : ℝ) ^ k))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ EuclideanSpace.unitCube d) :
    ∃! m : Fin d → Fin (2 ^ k + 1), x ∈ dyadicHalfOpenCell k τ m := by
  let h := 1 / (2 : ℝ) ^ k
  have hh_pos : 0 < h := by positivity
  have hpow_mul : ((2 : ℝ) ^ k) * h = 1 := mul_one_div_cancel (by positivity)
  have hex_coord (j : Fin d) : ∃ q : Fin (2 ^ k + 1),
      x j ∈ Ico (-h + τ j + (q.1 : ℝ) * h) (-h + τ j + ((q.1 : ℝ) + 1) * h) := by
    obtain ⟨hx0, hx1⟩ := hx j; obtain ⟨hτ0, hτh⟩ := hτ j
    let s := (x j + h - τ j) / h
    have hs_pos : 0 ≤ s := div_nonneg (by linarith) hh_pos.le
    have hs_lt : s < ((2 ^ k + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hh_pos, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_mul,
        hpow_mul, one_mul]; linarith
    refine ⟨⟨⌊s⌋₊, (Nat.floor_lt hs_pos).mpr hs_lt⟩,
      by linarith [(le_div_iff₀ hh_pos).mp (Nat.floor_le hs_pos)],
      by linarith [(div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one s)]⟩
  choose m hm using hex_coord
  refine ⟨m, fun j ↦ ?_, fun m' hm' ↦ ?_⟩
  · simpa [dyadicCellLo, dyadicCellHi, dyadicGridPt, Nat.cast_add, h] using hm j
  · by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_dyadicHalfOpenCell k τ hne) hm' fun j ↦ by
      simpa [dyadicCellLo, dyadicCellHi, dyadicGridPt, Nat.cast_add, h] using hm j

/-- Euclidean distance from any point in the closure of `dyadicHalfOpenCell k τ m` to its center is
at most `√d / 2 ^ k`. -/
theorem norm_sub_dyadicCellCenter_le {d : ℕ} (k : ℕ) (τ : Fin d → ℝ)
    (m : Fin d → Fin (2 ^ k + 1)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin d, x j ∈ Icc (dyadicCellLo k τ m j) (dyadicCellHi k τ m j)) :
    ‖x - dyadicCellCenter k τ m‖ ≤ Real.sqrt d / (2 : ℝ) ^ k := by
  have hh_nonneg : 0 ≤ 1 / (2 : ℝ) ^ k := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 / (2 : ℝ) ^ k) ^ 2) fun j _ ↦ ?_).trans_eq ?_
  · have hmid : |(x - dyadicCellCenter k τ m) j| ≤ 1 / (2 : ℝ) ^ k := by
      simp only [PiLp.sub_apply, dyadicCellCenter_apply]
      obtain ⟨hx_lo, hx_hi⟩ := hx j
      exact abs_le.mpr ⟨by linarith [dyadicCellHi_sub_dyadicCellLo k τ m j],
        by linarith [dyadicCellHi_sub_dyadicCellLo k τ m j]⟩
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg hh_nonneg])
  · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, div_pow, one_pow,
      Real.sq_sqrt (Nat.cast_nonneg d)]; ring

/-- For any probability measure `μ` on `ℝ^d`, scale `k`, and margin `δ > 0`, there exists a
coordinatewise shift `τ : Fin d → (0, 2^{-k})` whose `δ`-border set has probability at most
`6 * d * 2^k * δ`. -/
theorem exists_dyadicShift_border_measureReal_le {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ : Fin d → ℝ,
      (∀ j : Fin d, τ j ∈ Ioo (0 : ℝ) (1 / (2 : ℝ) ^ k)) ∧
      μ.real (dyadicBorderSet k τ δ) ≤ 6 * (d : ℝ) * (2 : ℝ) ^ k * δ := by
  let h := 1 / (2 : ℝ) ^ k
  have hh_pos : 0 < h := by positivity
  have hpow_mul : ((2 : ℝ) ^ k) * h = 1 := mul_one_div_cancel (by positivity)
  have hex1d (j : Fin d) : ∃ τj ∈ Ioo (0 : ℝ) h,
      μ.real {x : EuclideanSpace ℝ (Fin d) |
        ∃ r : Fin (2 ^ k + 2), |x j - dyadicGridPt k τj r| ≤ δ} ≤ 6 * (2 : ℝ) ^ k * δ := by
    by_cases hlarge : 1 < 6 * (2 : ℝ) ^ k * δ
    · exact ⟨h / 2, ⟨by linarith, by linarith⟩,
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans hlarge.le⟩
    · push Not at hlarge
      have h6δ_le_h : 6 * δ ≤ h := by nlinarith [mul_le_mul_of_nonneg_right hlarge hh_pos.le]
      let δ' := (6 / 5 : ℝ) * δ
      have h2δ'_pos : 0 < 2 * δ' := by positivity
      let M : ℕ := ⌊h / (2 * δ')⌋₊
      have hratio_ge : (5 / 2 : ℝ) ≤ h / (2 * δ') := by
        rw [le_div_iff₀ h2δ'_pos]; dsimp [δ']; linarith
      have hM_ge2 : 2 ≤ M := Nat.le_floor (by linarith)
      have hM_pos : 0 < M := by omega
      have hM_real_pos : (0 : ℝ) < M := by exact_mod_cast hM_pos
      have h2Mδ'_le_h : 2 * (M : ℝ) * δ' ≤ h := by
        linarith [(le_div_iff₀ h2δ'_pos).mp (Nat.floor_le (by positivity : 0 ≤ h / (2 * δ')))]
      have hinvM_le : 1 / (M : ℝ) ≤ 6 * (2 : ℝ) ^ k * δ := by
        have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM_ge2
        have hlt2 : h / (2 * δ') < (3 / 2) * (M : ℝ) := by
          linarith [Nat.lt_floor_add_one (h / (2 * δ'))]
        have hh_lt : h < 6 * δ * (M : ℝ) := by
          have := (div_lt_iff₀ h2δ'_pos).mp hlt2; dsimp [δ'] at this; linarith
        rw [div_le_iff₀ hM_real_pos]
        nlinarith [hpow_mul.symm, (show (0 : ℝ) < (2 : ℝ) ^ k by positivity)]
      let τ_cand : Fin M → ℝ := fun q ↦ (2 * (q.1 : ℝ) + 1) * δ'
      let slab : Fin M → Set (EuclideanSpace ℝ (Fin d)) := fun q ↦
        {x | ∃ r : Fin (2 ^ k + 2), |x j - dyadicGridPt k (τ_cand q) r| ≤ δ}
      have hτ_mem (q : Fin M) : τ_cand q ∈ Ioo (0 : ℝ) h := ⟨by positivity, by
        have hq : (q.1 : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt q.2
        dsimp [τ_cand]; nlinarith⟩
      have hslab_meas (q : Fin M) : MeasurableSet (slab q) := by
        rw [show slab q = ⋃ r : Fin (2 ^ k + 2),
          {x | |x j - dyadicGridPt k (τ_cand q) r| ≤ δ} by ext x; simp [slab]]
        exact MeasurableSet.iUnion fun r ↦
          (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).abs)
            continuous_const).measurableSet
      have hnat_diff {a b : ℕ} (hab : a ≠ b) : 1 ≤ |(a : ℝ) - (b : ℝ)| := by
        rcases lt_trichotomy a b with hlt | heq | hgt
        · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_nonpos (by linarith)]; linarith
        · exact absurd heq hab
        · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      have hslab_disj : Pairwise fun q₁ q₂ : Fin M ↦ Disjoint (slab q₁) (slab q₂) := by
        intro q₁ q₂ hne; rw [Set.disjoint_left]; rintro x ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
        have htri : |(τ_cand q₁ - τ_cand q₂) + ((r₁.1 : ℝ) - (r₂.1 : ℝ)) * h| ≤ 2 * δ := by
          rw [show (τ_cand q₁ - τ_cand q₂) + ((r₁.1 : ℝ) - (r₂.1 : ℝ)) * h =
            (x j - dyadicGridPt k (τ_cand q₂) r₂) - (x j - dyadicGridPt k (τ_cand q₁) r₁) by
            simp only [dyadicGridPt]; dsimp [h]; ring]
          linarith [(abs_sub (x j - dyadicGridPt k (τ_cand q₂) r₂)
            (x j - dyadicGridPt k (τ_cand q₁) r₁)).trans (add_le_add hr₂ hr₁)]
        have hτ_eq : τ_cand q₁ - τ_cand q₂ = (2 * δ') * ((q₁.1 : ℝ) - (q₂.1 : ℝ)) := by
          dsimp [τ_cand]; ring
        by_cases hr_eq : r₁ = r₂
        · subst hr_eq; simp only [sub_self, zero_mul, add_zero] at htri
          rw [hτ_eq, abs_mul, abs_of_pos h2δ'_pos] at htri
          nlinarith [hnat_diff (fun h ↦ hne (Fin.ext h)), show δ' = (6 / 5) * δ from rfl]
        · have hrh : h ≤ |((r₁.1 : ℝ) - (r₂.1 : ℝ)) * h| := by
            rw [abs_mul, abs_of_pos hh_pos]; nlinarith [hnat_diff (fun h ↦ hr_eq (Fin.ext h))]
          have hq1 : (q₁.1 : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt q₁.2
          have hq2 : (q₂.1 : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt q₂.2
          have hq_hi : |(q₁.1 : ℝ) - (q₂.1 : ℝ)| ≤ (M : ℝ) - 1 :=
            abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) q₁.1],
              by linarith [Nat.cast_nonneg (α := ℝ) q₂.1]⟩
          have hτ_hi : |τ_cand q₁ - τ_cand q₂| ≤ h - 2 * δ' := by
            rw [hτ_eq, abs_mul, abs_of_pos h2δ'_pos]; nlinarith
          let a := ((r₁.1 : ℝ) - (r₂.1 : ℝ)) * h
          let b := τ_cand q₁ - τ_cand q₂
          have hrev := abs_sub_abs_le_abs_sub a (-b)
          rw [abs_neg, sub_neg_eq_add, add_comm a b] at hrev
          dsimp [δ'] at hτ_hi; linarith
      have hsum_le1 : ∑ q : Fin M, μ.real (slab q) ≤ 1 := by
        rw [← measureReal_biUnion_finset (fun q₁ _ q₂ _ hne ↦ hslab_disj hne)
          (fun q _ ↦ hslab_meas q)]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hex_q : ∃ q : Fin M, μ.real (slab q) ≤ 1 / (M : ℝ) := by
        by_contra hall; push Not at hall
        have hgt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
          fun q _ ↦ hall q
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_one_div_cancel hM_real_pos.ne'] at hgt
        linarith
      obtain ⟨q, hq⟩ := hex_q
      exact ⟨τ_cand q, hτ_mem q, hq.trans hinvM_le⟩
  choose τ hτ_mem hτ_meas using hex1d
  refine ⟨τ, hτ_mem, ?_⟩
  rw [show dyadicBorderSet k τ δ = ⋃ j : Fin d,
    {x | ∃ r : Fin (2 ^ k + 2), |x j - dyadicGridPt k (τ j) r| ≤ δ} by
      ext x; simp [dyadicBorderSet]]
  exact (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun j _ ↦ hτ_meas j).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring))

/-- Number of `δ`-enlarged dyadic cells at scale `k` containing any fixed point `x : ℝ^d` is at
most `(2 / c34 + 3)^d` whenever `δ ≤ (1 / c34) * 2^{-k}`. -/
theorem card_enlarged_dyadicCell_le {d k : ℕ} (τ : Fin d → ℝ) {δ c34 : ℝ}
    (hc34 : 0 < c34) (hδ_bound : δ ≤ (1 / c34) * (1 / (2 : ℝ) ^ k))
    (x : EuclideanSpace ℝ (Fin d)) :
    ((Finset.univ.filter fun m : Fin d → Fin (2 ^ k + 1) ↦
        ∀ j : Fin d, x j ∈ Icc (dyadicCellLo k τ m j - δ) (dyadicCellHi k τ m j + δ)).card : ℝ) ≤
      (2 / c34 + 3) ^ d := by
  let h := 1 / (2 : ℝ) ^ k
  have hh_pos : 0 < h := by positivity
  have h1d (j : Fin d) :
      ((Finset.univ.filter fun q : Fin (2 ^ k + 1) ↦
          x j ∈ Icc (-h + τ j + (q.1 : ℝ) * h - δ)
            (-h + τ j + ((q.1 : ℝ) + 1) * h + δ)).card : ℝ) ≤ 2 / c34 + 3 := by
    let S := Finset.univ.filter fun q : Fin (2 ^ k + 1) ↦
      x j ∈ Icc (-h + τ j + (q.1 : ℝ) * h - δ) (-h + τ j + ((q.1 : ℝ) + 1) * h + δ)
    change (S.card : ℝ) ≤ 2 / c34 + 3
    rcases S.eq_empty_or_nonempty with hEmpty | hne
    · rw [hEmpty, Finset.card_empty, Nat.cast_zero]; positivity
    · let qmin := S.min' hne; let qmax := S.max' hne
      have hcard_nat : S.card ≤ qmax.1 + 1 - qmin.1 :=
        (Finset.card_le_card fun q hq ↦
          Finset.mem_Icc.mpr ⟨Finset.min'_le S q hq, Finset.le_max' S q hq⟩).trans_eq
          (Fin.card_Icc qmin qmax)
      have hq_le : qmin.1 ≤ qmax.1 := Finset.min'_le S qmax (Finset.max'_mem S hne)
      have hmin_hi : x j ≤ -h + τ j + ((qmin.1 : ℝ) + 1) * h + δ :=
        (Finset.mem_filter.mp (Finset.min'_mem S hne)).2.2
      have hmax_lo : -h + τ j + (qmax.1 : ℝ) * h - δ ≤ x j :=
        (Finset.mem_filter.mp (Finset.max'_mem S hne)).2.1
      have h2δ : 2 * δ ≤ (2 / c34) * h := by
        linarith [mul_le_mul_of_nonneg_left hδ_bound zero_le_two,
          show 2 * (1 / c34 * h) = (2 / c34) * h by ring]
      have hdiff_bound : (qmax.1 : ℝ) - (qmin.1 : ℝ) ≤ 2 / c34 + 1 := by
        rw [← mul_le_mul_iff_left₀ hh_pos]; linarith
      calc (S.card : ℝ) ≤ ((qmax.1 + 1 - qmin.1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
        _ = (qmax.1 : ℝ) - (qmin.1 : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
        _ ≤ 2 / c34 + 3 := by linarith
  have hpi : (Finset.univ.filter fun m : Fin d → Fin (2 ^ k + 1) ↦
        ∀ j : Fin d, x j ∈ Icc (dyadicCellLo k τ m j - δ) (dyadicCellHi k τ m j + δ)) =
      Fintype.piFinset fun j : Fin d ↦
        Finset.univ.filter fun q : Fin (2 ^ k + 1) ↦
          x j ∈ Icc (-h + τ j + (q.1 : ℝ) * h - δ) (-h + τ j + ((q.1 : ℝ) + 1) * h + δ) := by
    ext m; simp [Fintype.mem_piFinset, dyadicCellLo, dyadicCellHi, dyadicGridPt, Nat.cast_add, h]
  rw [hpi, Fintype.card_piFinset, Nat.cast_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ h1d j).trans_eq
    (by rw [Finset.prod_const, Finset.card_fin])

end DyadicCovering

end Papers.arxiv_2210_01443

end
