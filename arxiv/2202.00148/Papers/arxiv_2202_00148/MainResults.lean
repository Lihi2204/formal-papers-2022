module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xhevat Z. Krasniqi, "On the degree of
   approximation of continuous functions by a linear transformation of their Fourier series",
   arXiv:2202.00148, https://arxiv.org/abs/2202.00148, DOI: https://doi.org/10.46298/cm.9273.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xhevat Z. Krasniqi,
"On the degree of approximation of continuous functions by a linear transformation of their Fourier
series", arXiv:2202.00148 (v1), https://arxiv.org/abs/2202.00148 (Communications in Mathematics 30
(2022), no. 1, 37-53, DOI: 10.46298/cm.9273). Original paper copyright (c) 2022 Xhevat Z. Krasniqi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2202_00148.AuxiliaryLemmas

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Main Approximation Theorems and Classical Specializations

This module formalizes Section 3 (Main Results, Theorems 10–13) and the classical Section 1
specializations (Leindler's Theorem 5 and Chandra's Theorems 1–4) of Xhevat Z. Krasniqi, *On the
degree of approximation of continuous functions by a linear transformation of their Fourier series*
(`arXiv:2202.00148v1`).

## Main declarations

* `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_of_isWeightedRowHBV_on_one`,
  `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_of_isWeightedRowHBV`:
  **Theorem 10** — `‖T_{n,A}(f) - f‖ = O(a_{n,n} H(a_{n,n}))` for lower-triangular nonnegative
  row-normalized matrices satisfying the weighted head-bounded-variation condition.
* `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_modulus_add_of_isWeightedRowHBV`,
  `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_pi_div_succ_of_isWeightedRowHBV`:
  **Theorem 11** — `‖T_{n,A}(f) - f‖ = O(ω(π / (n + 1)) + a_{n,n} H(π / (n + 1)))` and, under
  the mediate integral condition, `‖T_{n,A}(f) - f‖ = O(a_{n,n} H(π / (n + 1)))`.
* `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_sum_of_isWeightedRowRBV`:
  **Theorem 12** — `‖T_{n,A}(f) - f‖ = O(ω(π / (n + 1)) + ∑_{v=1}^n v⁻¹ ω(π / v) A_{n,v})` for
  weighted rest-bounded-variation matrices.
* `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_of_isWeightedRowRBV_on_one`,
  `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_of_isWeightedRowRBV`:
  **Theorem 13** — `‖T_{n,A}(f) - f‖ = O(a_{n,0} H(a_{n,0}))` for weighted
  rest-bounded-variation matrices under mediate-function hypotheses.
* `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_of_isRowHBVMatrix`,
  `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_pi_div_succ_of_isRowHBVMatrix`,
  `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_sum_of_isRowRBVMatrix`,
  `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_of_isRowRBVMatrix`:
  **Leindler's Theorem 5** (`β = 0` specialization to `HBVS`/`RBVS` matrices).
* `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_of_isNondecRowMatrix`,
  `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_modulus_add_pi_div_of_isNondecRowMatrix`,
  `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_pi_div_of_isNondecRowMatrix`,
  `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_sum_of_isNonincRowMatrix`,
  `Papers.arxiv_2202_00148.norm_matrixTransform_sub_le_of_isNonincRowMatrix`:
  **Chandra's Theorems 1–4** (monotone-row specializations).

## Source correspondence

* `648-Krasniqi-1.tex` (Section 3, lines 246–453, and Section 1,
  lines 42–111):
  * Theorem 10 (, `\eqref{eq55}`) —
    `norm_matrixTransform_sub_le_of_isWeightedRowHBV_on_one`,
    `norm_matrixTransform_sub_le_of_isWeightedRowHBV`.
  * Theorem 11 (, `\eqref{eq59}`, `\eqref{eq60}`) —
    `norm_matrixTransform_sub_le_modulus_add_of_isWeightedRowHBV`,
    `norm_matrixTransform_sub_le_pi_div_succ_of_isWeightedRowHBV`.
  * Theorem 12 (, `\eqref{eq67}`) —
    `norm_matrixTransform_sub_le_sum_of_isWeightedRowRBV`.
  * Theorem 13 (, `\eqref{eq70}`) —
    `norm_matrixTransform_sub_le_of_isWeightedRowRBV_on_one`,
    `norm_matrixTransform_sub_le_of_isWeightedRowRBV`.
  * Remark 3.5 (`β = 0`) and Leindler's Theorem 5 —
    `norm_matrixTransform_sub_le_of_isRowHBVMatrix`,
    `norm_matrixTransform_sub_le_pi_div_succ_of_isRowHBVMatrix`,
    `norm_matrixTransform_sub_le_sum_of_isRowRBVMatrix`,
    `norm_matrixTransform_sub_le_of_isRowRBVMatrix`.
  * Chandra's Theorems 1–4 (–) —
    `norm_matrixTransform_sub_le_of_isNondecRowMatrix`,
    `norm_matrixTransform_sub_le_modulus_add_pi_div_of_isNondecRowMatrix`,
    `norm_matrixTransform_sub_le_pi_div_of_isNondecRowMatrix`,
    `norm_matrixTransform_sub_le_sum_of_isNonincRowMatrix`,
    `norm_matrixTransform_sub_le_of_isNonincRowMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2202_00148

local notation "Circle2Pi" => AddCircle (2 * Real.pi)

/-! ### 1. Uniform-in-Row Kernel and Entry Helpers -/

private lemma abel_sum_backward_local (u d : ℕ → ℝ) (q : ℕ) :
    ∑ k ∈ Finset.range (q + 1), u k * d k =
      u q * (∑ j ∈ Finset.range (q + 1), d j) +
        ∑ k ∈ Finset.range q, (u k - u (k + 1)) * (∑ j ∈ Finset.range (k + 1), d j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ (fun k ↦ u k * d k) (q + 1), ih,
      Finset.sum_range_succ d (q + 1),
      Finset.sum_range_succ
        (fun k ↦ (u k - u (k + 1)) * (∑ j ∈ Finset.range (k + 1), d j)) q]
    ring

private lemma abel_sum_Ico_local (u d : ℕ → ℝ) {τ q : ℕ} (h : τ + 1 ≤ q) :
    ∑ k ∈ Finset.Ico (τ + 1) (q + 1), u k * d k =
      u q * (∑ j ∈ Finset.range (q + 1), d j) -
        u (τ + 1) * (∑ j ∈ Finset.range (τ + 1), d j) +
        ∑ k ∈ Finset.Ico (τ + 1) q, (u k - u (k + 1)) * (∑ j ∈ Finset.range (k + 1), d j) := by
  induction q, h using Nat.le_induction with
  | base =>
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
      Finset.sum_range_succ]
    ring
  | succ q hq ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_Ico_succ_top hq,
      Finset.sum_range_succ d (q + 1)]
    ring

private lemma abs_matrixKernel_le_diag_add_head_uniform {β : ℝ} (hβ : 0 ≤ β)
    {a : ℕ → ℕ → ℝ} {n : ℕ} (hann : 0 ≤ a n n) {t : ℝ} (ht : t ∈ Set.Ioc 0 Real.pi) :
    |matrixKernel a n t| ≤
      Real.pi ^ 2 * (a n n / t ^ 2) +
        (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.range n, weightedTerm β a n k := by
  set u : ℕ → ℝ := fun k ↦ a n k / ((k : ℝ) + 1) ^ β
  set d : ℕ → ℝ := fun k ↦
    ((k : ℝ) + 1) ^ β * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))
  set D : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), d j
  have hud : ∀ k : ℕ, u k * d k =
      a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) := fun k ↦ by
    have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
    dsimp only [u, d]; field_simp [hpos.ne']
  have hD_bound : ∀ m : ℕ, |D m| ≤ Real.pi ^ 2 * ((m : ℝ) + 1) ^ β / t ^ 2 :=
    fun m ↦ abs_sum_rpow_mul_dirichletHalf_le hβ m ht
  have hun_bound : |u n * D n| ≤ Real.pi ^ 2 * (a n n / t ^ 2) := by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
    rw [abs_mul, abs_of_nonneg (div_nonneg hann hpos.le)]
    calc
      (a n n / ((n : ℝ) + 1) ^ β) * |D n|
          ≤ (a n n / ((n : ℝ) + 1) ^ β) * (Real.pi ^ 2 * ((n : ℝ) + 1) ^ β / t ^ 2) :=
            mul_le_mul_of_nonneg_left (hD_bound n) (div_nonneg hann hpos.le)
      _ = Real.pi ^ 2 * (a n n / t ^ 2) := by field_simp [hpos.ne', ht.1.ne']
  have hmid_bound : |∑ k ∈ Finset.range n, (u k - u (k + 1)) * D k| ≤
      (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.range n, weightedTerm β a n k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [abs_mul, weightedTerm_def]
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    calc
      |u k - u (k + 1)| * |D k|
          ≤ |u k - u (k + 1)| * (Real.pi ^ 2 * ((k : ℝ) + 1) ^ β / t ^ 2) :=
            mul_le_mul_of_nonneg_left (hD_bound k) (abs_nonneg _)
      _ = (Real.pi ^ 2 / t ^ 2) *
            (((k : ℝ) + 1) ^ β *
              |a n k / ((k : ℝ) + 1) ^ β - a n (k + 1) / ((k : ℝ) + 2) ^ β|) := by
            dsimp only [u]; rw [hcast]; ring
  rw [matrixKernel_def]
  have hcongr : ∑ k ∈ Finset.range (n + 1),
      a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) =
        ∑ k ∈ Finset.range (n + 1), u k * d k :=
    Finset.sum_congr rfl fun k _ ↦ (hud k).symm
  rw [hcongr, abel_sum_backward_local]
  exact (abs_add_le _ _).trans (add_le_add hun_bound hmid_bound)

private lemma abs_matrixKernel_le_diag_div_sq_uniform {β K : ℝ} (hβ : 0 ≤ β) {a : ℕ → ℕ → ℝ}
    {n : ℕ} (hann : 0 ≤ a n n)
    (hhbv : ∀ m ≤ n, ∑ k ∈ Finset.range m, weightedTerm β a n k ≤ K * a n m)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 Real.pi) :
    |matrixKernel a n t| ≤ (Real.pi ^ 2 * (1 + K)) * (a n n / t ^ 2) := by
  have hhead_le : (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.range n, weightedTerm β a n k ≤
      (Real.pi ^ 2 / t ^ 2) * (K * a n n) :=
    mul_le_mul_of_nonneg_left (hhbv n le_rfl) (by positivity)
  calc
    |matrixKernel a n t|
        ≤ Real.pi ^ 2 * (a n n / t ^ 2) +
            (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.range n, weightedTerm β a n k :=
          abs_matrixKernel_le_diag_add_head_uniform hβ hann ht
    _ ≤ Real.pi ^ 2 * (a n n / t ^ 2) + (Real.pi ^ 2 / t ^ 2) * (K * a n n) := by linarith
    _ = (Real.pi ^ 2 * (1 + K)) * (a n n / t ^ 2) := by ring

private lemma entry_le_sum_Ico_weightedTerm_uniform {β : ℝ} (hβ : 0 ≤ β) {a : ℕ → ℕ → ℝ}
    (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a) {n m : ℕ} (hmn : m ≤ n) :
    a n m ≤ ∑ i ∈ Finset.Ico m (n + 1), weightedTerm β a n i := by
  rw [isNonnegMatrix_def] at hnn
  have hm_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
  set u : ℕ → ℝ := fun i ↦ a n i / ((i : ℝ) + 1) ^ β
  have htel : ∑ i ∈ Finset.Ico m (n + 1), (u i - u (i + 1)) = u m := by
    rw [Finset.sum_Ico_eq_sub _ (Nat.le_succ_of_le hmn),
      Finset.sum_range_sub' u (n + 1), Finset.sum_range_sub' u m]
    have hu_succ : u (n + 1) = 0 := by simp [u, hlt.succ_eq_zero n]
    linarith
  calc
    a n m = ((m : ℝ) + 1) ^ β * |u m| := by
      rw [abs_of_nonneg (div_nonneg (hnn n m) hm_pos.le)]; field_simp [hm_pos.ne']
    _ = ((m : ℝ) + 1) ^ β * |∑ i ∈ Finset.Ico m (n + 1), (u i - u (i + 1))| := by rw [htel]
    _ ≤ ((m : ℝ) + 1) ^ β * ∑ i ∈ Finset.Ico m (n + 1), |u i - u (i + 1)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hm_pos.le
    _ = ∑ i ∈ Finset.Ico m (n + 1), ((m : ℝ) + 1) ^ β * |u i - u (i + 1)| := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.Ico m (n + 1), weightedTerm β a n i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hmi : m ≤ i := (Finset.mem_Ico.mp hi).1
      rw [weightedTerm_def]
      have hcast : ((i + 1 : ℕ) : ℝ) + 1 = (i : ℝ) + 2 := by push_cast; ring
      simpa only [u, hcast] using mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hmi) hβ)
        (abs_nonneg _)

private lemma abs_matrixKernel_le_zero_div_sq_uniform {β K : ℝ} (hβ : 0 ≤ β) {a : ℕ → ℕ → ℝ}
    (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a) {n : ℕ}
    (hrbv : ∀ m ≤ n, ∑ k ∈ Finset.Ico m (n + 1), weightedTerm β a n k ≤ K * a n m)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 Real.pi) :
    |matrixKernel a n t| ≤ (2 * Real.pi ^ 2 * K) * (a n 0 / t ^ 2) := by
  have hnn_entry := (isNonnegMatrix_def a).mp hnn
  have hsum_zero : ∑ k ∈ Finset.range (n + 1), weightedTerm β a n k ≤ K * a n 0 := by
    have h0 := hrbv 0 (Nat.zero_le n)
    rwa [Nat.Ico_zero_eq_range] at h0
  have hann_le : a n n ≤ K * a n 0 := by
    have hdiag : a n n ≤ ∑ k ∈ Finset.range (n + 1), weightedTerm β a n k := by
      rw [← abs_of_nonneg (hnn_entry n n), ← weightedTerm_diag_of_isLowerTriangular hlt β n]
      exact Finset.single_le_sum (fun k _ ↦ weightedTerm_nonneg β a n k)
        (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact hdiag.trans hsum_zero
  have hhead_le : ∑ k ∈ Finset.range n, weightedTerm β a n k ≤ K * a n 0 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
      fun k _ _ ↦ weightedTerm_nonneg β a n k).trans hsum_zero
  have h1 : Real.pi ^ 2 * (a n n / t ^ 2) ≤ Real.pi ^ 2 * ((K * a n 0) / t ^ 2) := by gcongr
  have h2 : (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.range n, weightedTerm β a n k ≤
      (Real.pi ^ 2 / t ^ 2) * (K * a n 0) :=
    mul_le_mul_of_nonneg_left hhead_le (by positivity)
  calc
    |matrixKernel a n t|
        ≤ Real.pi ^ 2 * (a n n / t ^ 2) +
            (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.range n, weightedTerm β a n k :=
          abs_matrixKernel_le_diag_add_head_uniform hβ (hnn_entry n n) ht
    _ ≤ Real.pi ^ 2 * ((K * a n 0) / t ^ 2) + (Real.pi ^ 2 / t ^ 2) * (K * a n 0) := by linarith
    _ = (2 * Real.pi ^ 2 * K) * (a n 0 / t ^ 2) := by ring

private lemma abs_matrixKernel_le_inv_mul_rowPartialSum_uniform {β K : ℝ} (hβ : 0 ≤ β)
    (hK : 0 < K) {a : ℕ → ℕ → ℝ} (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a) {n : ℕ}
    (hrbv : ∀ m ≤ n, ∑ k ∈ Finset.Ico m (n + 1), weightedTerm β a n k ≤ K * a n m)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 Real.pi) :
    |matrixKernel a n t| ≤
      (Real.pi / 2 + 3 * Real.pi * K ^ 2) * (t⁻¹ * rowPartialSum a n ⌊Real.pi / t⌋₊) := by
  have hnn_entry := (isNonnegMatrix_def a).mp hnn
  set τ : ℕ := ⌊Real.pi / t⌋₊
  have hdir_le : ∀ k : ℕ,
      |Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))| ≤ (Real.pi / 2) * t⁻¹ := by
    intro k
    have hsin_pos : 0 < 2 * Real.sin (t / 2) :=
      mul_pos zero_lt_two
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos]))
    have hj : (2 / Real.pi) * (t / 2) ≤ Real.sin (t / 2) :=
      Real.mul_le_sin (by linarith [ht.1]) (by linarith [ht.2])
    have hden_pos : 0 < 2 * ((2 / Real.pi) * (t / 2)) := by
      have := ht.1; have := Real.pi_pos; positivity
    have hinv : (2 * Real.sin (t / 2))⁻¹ ≤ (Real.pi / 2) * t⁻¹ := by
      refine (inv_anti₀ hden_pos (mul_le_mul_of_nonneg_left hj zero_le_two)).trans_eq ?_
      field_simp [Real.pi_ne_zero, ht.1.ne']
    rw [abs_div, abs_of_pos hsin_pos, div_eq_mul_inv]
    exact (mul_le_of_le_one_left (inv_nonneg.mpr hsin_pos.le) (Real.abs_sin_le_one _)).trans hinv
  rcases le_or_gt n τ with hnτ | hτn
  · rw [matrixKernel_def]
    have hle₁ : |∑ k ∈ Finset.range (n + 1),
        a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))| ≤
          (Real.pi / 2) * (t⁻¹ * ∑ k ∈ Finset.range (n + 1), a n k) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum : ∑ k ∈ Finset.range (n + 1),
          |a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))| ≤
            ∑ k ∈ Finset.range (n + 1), a n k * ((Real.pi / 2) * t⁻¹) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hnn_entry n k)]
        exact mul_le_mul_of_nonneg_left (hdir_le k) (hnn_entry n k)
      rw [← Finset.sum_mul] at hsum; linarith
    have hle₂ : ∑ k ∈ Finset.range (n + 1), a n k ≤ rowPartialSum a n τ := by
      rw [rowPartialSum_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hnτ))
        fun k _ _ ↦ hnn_entry n k
    have h3 : 0 ≤ 3 * Real.pi * K ^ 2 := by have := Real.pi_pos; positivity
    calc
      |∑ k ∈ Finset.range (n + 1),
          a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))|
          ≤ (Real.pi / 2) * (t⁻¹ * ∑ k ∈ Finset.range (n + 1), a n k) := hle₁
      _ ≤ (Real.pi / 2) * (t⁻¹ * rowPartialSum a n τ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hle₂ (inv_nonneg.mpr ht.1.le)) (by positivity)
      _ ≤ (Real.pi / 2 + 3 * Real.pi * K ^ 2) * (t⁻¹ * rowPartialSum a n τ) :=
            mul_le_mul_of_nonneg_right (by linarith)
              (mul_nonneg (inv_nonneg.mpr ht.1.le) (rowPartialSum_nonneg hnn n τ))
  · have hτ_succ_n : τ + 1 ≤ n := Nat.succ_le_of_lt hτn
    rw [matrixKernel_def, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hτn.le)]
    have hhead : |∑ k ∈ Finset.range (τ + 1),
        a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))| ≤
          (Real.pi / 2) * (t⁻¹ * rowPartialSum a n τ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum : ∑ k ∈ Finset.range (τ + 1),
          |a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))| ≤
            ∑ k ∈ Finset.range (τ + 1), a n k * ((Real.pi / 2) * t⁻¹) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hnn_entry n k)]
        exact mul_le_mul_of_nonneg_left (hdir_le k) (hnn_entry n k)
      rw [← Finset.sum_mul, ← rowPartialSum_def] at hsum; linarith
    set u : ℕ → ℝ := fun k ↦ a n k / ((k : ℝ) + 1) ^ β
    set d : ℕ → ℝ := fun k ↦
      ((k : ℝ) + 1) ^ β * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))
    set D : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), d j
    have hud : ∀ k : ℕ, u k * d k =
        a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) := fun k ↦ by
      have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
      dsimp only [u, d]; field_simp [hpos.ne']
    have hD_bound : ∀ m : ℕ, |D m| ≤ Real.pi ^ 2 * ((m : ℝ) + 1) ^ β / t ^ 2 :=
      fun m ↦ abs_sum_rpow_mul_dirichletHalf_le hβ m ht
    have hun_bound : |u n * D n| ≤ Real.pi ^ 2 * (a n n / t ^ 2) := by
      have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
      rw [abs_mul, abs_of_nonneg (div_nonneg (hnn_entry n n) hpos.le)]
      calc
        (a n n / ((n : ℝ) + 1) ^ β) * |D n|
            ≤ (a n n / ((n : ℝ) + 1) ^ β) * (Real.pi ^ 2 * ((n : ℝ) + 1) ^ β / t ^ 2) :=
              mul_le_mul_of_nonneg_left (hD_bound n) (div_nonneg (hnn_entry n n) hpos.le)
        _ = Real.pi ^ 2 * (a n n / t ^ 2) := by field_simp [hpos.ne', ht.1.ne']
    have huτ_bound : |u (τ + 1) * D τ| ≤ Real.pi ^ 2 * (a n (τ + 1) / t ^ 2) := by
      have hpos₂ : (0 : ℝ) < (((τ + 1 : ℕ) : ℝ) + 1) ^ β :=
        Real.rpow_pos_of_pos (by positivity) β
      have hrpow_le : ((τ : ℝ) + 1) ^ β ≤ (((τ + 1 : ℕ) : ℝ) + 1) ^ β :=
        Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hβ
      rw [abs_mul, abs_of_nonneg (div_nonneg (hnn_entry n (τ + 1)) hpos₂.le)]
      calc
        (a n (τ + 1) / (((τ + 1 : ℕ) : ℝ) + 1) ^ β) * |D τ|
            ≤ (a n (τ + 1) / (((τ + 1 : ℕ) : ℝ) + 1) ^ β) *
                (Real.pi ^ 2 * ((τ : ℝ) + 1) ^ β / t ^ 2) :=
              mul_le_mul_of_nonneg_left (hD_bound τ) (div_nonneg (hnn_entry n (τ + 1)) hpos₂.le)
        _ ≤ (a n (τ + 1) / (((τ + 1 : ℕ) : ℝ) + 1) ^ β) *
              (Real.pi ^ 2 * (((τ + 1 : ℕ) : ℝ) + 1) ^ β / t ^ 2) := by
            have hnn_entry' := hnn_entry n (τ + 1); gcongr
        _ = Real.pi ^ 2 * (a n (τ + 1) / t ^ 2) := by field_simp [hpos₂.ne', ht.1.ne']
    have hmid_bound : |∑ k ∈ Finset.Ico (τ + 1) n, (u k - u (k + 1)) * D k| ≤
        (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.Ico (τ + 1) n, weightedTerm β a n k := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_mul, weightedTerm_def]
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      calc
        |u k - u (k + 1)| * |D k|
            ≤ |u k - u (k + 1)| * (Real.pi ^ 2 * ((k : ℝ) + 1) ^ β / t ^ 2) :=
              mul_le_mul_of_nonneg_left (hD_bound k) (abs_nonneg _)
        _ = (Real.pi ^ 2 / t ^ 2) *
              (((k : ℝ) + 1) ^ β *
                |a n k / ((k : ℝ) + 1) ^ β - a n (k + 1) / ((k : ℝ) + 2) ^ β|) := by
              dsimp only [u]; rw [hcast]; ring
    have htail_Ico : ∑ k ∈ Finset.Ico (τ + 1) n, weightedTerm β a n k ≤ K * a n τ :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico (Nat.le_succ τ) (Nat.le_succ n))
        fun k _ _ ↦ weightedTerm_nonneg β a n k).trans (hrbv τ hτn.le)
    have ha_succ_le : a n (τ + 1) ≤ K * a n τ :=
      (entry_le_sum_Ico_weightedTerm_uniform hβ hlt hnn hτ_succ_n).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (Nat.le_succ τ) le_rfl)
          fun i _ _ ↦ weightedTerm_nonneg β a n i).trans (hrbv τ hτn.le))
    have hann_le : a n n ≤ K * a n τ := by
      have h1 : a n n ≤ ∑ i ∈ Finset.Ico τ (n + 1), weightedTerm β a n i := by
        rw [← abs_of_nonneg (hnn_entry n n), ← weightedTerm_diag_of_isLowerTriangular hlt β n]
        exact Finset.single_le_sum (fun i _ ↦ weightedTerm_nonneg β a n i)
          (Finset.mem_Ico.mpr ⟨hτn.le, Nat.lt_succ_self n⟩)
      exact h1.trans (hrbv τ hτn.le)
    have haτ_le : ((τ : ℝ) + 1) * a n τ ≤ K * rowPartialSum a n τ := by
      have hterm : ∀ k ∈ Finset.range (τ + 1), a n τ ≤ K * a n k := fun k hk ↦ by
        have hkτ : k ≤ τ := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        exact (entry_le_sum_Ico_weightedTerm_uniform hβ hlt hnn hτn.le).trans
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hkτ le_rfl)
            fun i _ _ ↦ weightedTerm_nonneg β a n i).trans (hrbv k (hkτ.trans hτn.le)))
      have hsum := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        ← Finset.mul_sum, ← rowPartialSum_def] at hsum
      exact hsum
    have hfl : Real.pi / t < (τ : ℝ) + 1 := Nat.lt_floor_add_one (Real.pi / t)
    have htail : |∑ k ∈ Finset.Ico (τ + 1) (n + 1),
        a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))| ≤
          (3 * Real.pi * K ^ 2) * (t⁻¹ * rowPartialSum a n τ) := by
      have hcongr : ∑ k ∈ Finset.Ico (τ + 1) (n + 1),
          a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) =
            ∑ k ∈ Finset.Ico (τ + 1) (n + 1), u k * d k :=
        Finset.sum_congr rfl fun k _ ↦ (hud k).symm
      rw [hcongr, abel_sum_Ico_local u d hτ_succ_n]
      have htri : |u n * D n - u (τ + 1) * D τ +
          ∑ k ∈ Finset.Ico (τ + 1) n, (u k - u (k + 1)) * D k| ≤
            |u n * D n| + |u (τ + 1) * D τ| +
              |∑ k ∈ Finset.Ico (τ + 1) n, (u k - u (k + 1)) * D k| :=
        (abs_add_le _ _).trans (by linarith [abs_sub (u n * D n) (u (τ + 1) * D τ)])
      have hsum3 : |u n * D n| + |u (τ + 1) * D τ| +
          |∑ k ∈ Finset.Ico (τ + 1) n, (u k - u (k + 1)) * D k| ≤
            3 * Real.pi ^ 2 * K * (a n τ / t ^ 2) := by
        have hb1 : Real.pi ^ 2 * (a n n / t ^ 2) ≤ Real.pi ^ 2 * (K * a n τ / t ^ 2) := by gcongr
        have hb2 : Real.pi ^ 2 * (a n (τ + 1) / t ^ 2) ≤ Real.pi ^ 2 * (K * a n τ / t ^ 2) := by
          gcongr
        have hb3 : (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.Ico (τ + 1) n, weightedTerm β a n k ≤
            (Real.pi ^ 2 / t ^ 2) * (K * a n τ) := by gcongr
        linarith [show 3 * Real.pi ^ 2 * K * (a n τ / t ^ 2) =
          Real.pi ^ 2 * (K * a n τ / t ^ 2) + Real.pi ^ 2 * (K * a n τ / t ^ 2) +
            (Real.pi ^ 2 / t ^ 2) * (K * a n τ) by ring]
      have hpi_inv : Real.pi / t ^ 2 ≤ ((τ : ℝ) + 1) * t⁻¹ := by
        have hmul : Real.pi ≤ ((τ : ℝ) + 1) * t := ((div_lt_iff₀ ht.1).mp hfl).le
        calc
          Real.pi / t ^ 2 = Real.pi * (t ^ 2)⁻¹ := div_eq_mul_inv _ _
          _ ≤ (((τ : ℝ) + 1) * t) * (t ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (sq_nonneg t))
          _ = ((τ : ℝ) + 1) * t⁻¹ := by field_simp [ht.1.ne']
      calc
        |u n * D n - u (τ + 1) * D τ +
            ∑ k ∈ Finset.Ico (τ + 1) n, (u k - u (k + 1)) * D k|
            ≤ 3 * Real.pi ^ 2 * K * (a n τ / t ^ 2) := htri.trans hsum3
        _ = (3 * Real.pi * K) * ((Real.pi / t ^ 2) * a n τ) := by ring
        _ ≤ (3 * Real.pi * K) * ((((τ : ℝ) + 1) * t⁻¹) * a n τ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpi_inv (hnn_entry n τ)) (by positivity)
        _ = (3 * Real.pi * K) * (t⁻¹ * (((τ : ℝ) + 1) * a n τ)) := by ring
        _ ≤ (3 * Real.pi * K) * (t⁻¹ * (K * rowPartialSum a n τ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left haτ_le (inv_nonneg.mpr ht.1.le)) (by positivity)
        _ = (3 * Real.pi * K ^ 2) * (t⁻¹ * rowPartialSum a n τ) := by ring
    exact (abs_add_le _ _).trans (by linarith)

private lemma one_div_succ_le_mul_diag {β K : ℝ} (hβ : 0 ≤ β) (hK : 0 < K) {a : ℕ → ℕ → ℝ}
    (hnn : IsNonnegMatrix a) (hnorm : IsNormalizedMatrix a)
    (hhbv : ∀ n : ℕ, ∀ m ≤ n, ∑ k ∈ Finset.range m, weightedTerm β a n k ≤ K * a n m) :
    ∀ n : ℕ, 0 < a n n ∧ ((n : ℝ) + 1)⁻¹ ≤ (K + 1) * a n n := by
  rw [isNonnegMatrix_def] at hnn
  rw [isNormalizedMatrix_def] at hnorm
  intro n
  have hle : ∀ l ≤ n, a n l ≤ (K + 1) * a n n := by
    intro l hln
    rcases eq_or_lt_of_le hln with heq | hlt_n
    · rw [heq]; nlinarith [hnn n n]
    · set u : ℕ → ℝ := fun k ↦ a n k / ((k : ℝ) + 1) ^ β
      have hl_pos : (0 : ℝ) < ((l : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
      have hn_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
      have htel : ∑ k ∈ Finset.Ico l n, (u k - u (k + 1)) = u l - u n := by
        rw [Finset.sum_Ico_eq_sub _ hln, Finset.sum_range_sub' u n, Finset.sum_range_sub' u l]
        ring
      have hsum_le : ((l : ℝ) + 1) ^ β * |u l - u n| ≤ K * a n n := by
        calc
          ((l : ℝ) + 1) ^ β * |u l - u n|
              = ((l : ℝ) + 1) ^ β * |∑ k ∈ Finset.Ico l n, (u k - u (k + 1))| := by rw [htel]
          _ ≤ ((l : ℝ) + 1) ^ β * ∑ k ∈ Finset.Ico l n, |u k - u (k + 1)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hl_pos.le
          _ = ∑ k ∈ Finset.Ico l n, ((l : ℝ) + 1) ^ β * |u k - u (k + 1)| :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ k ∈ Finset.Ico l n, weightedTerm β a n k := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [weightedTerm_def]
              have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
              simpa only [u, hcast] using mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (by positivity)
                  (by exact_mod_cast Nat.succ_le_succ (Finset.mem_Ico.mp hk).1) hβ)
                (abs_nonneg _)
          _ ≤ ∑ k ∈ Finset.range n, weightedTerm β a n k :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
                fun k _ _ ↦ weightedTerm_nonneg β a n k
          _ ≤ K * a n n := hhbv n n le_rfl
      have hrpow_le : ((l : ℝ) + 1) ^ β ≤ ((n : ℝ) + 1) ^ β :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hln) hβ
      have hun_le : u n ≤ a n n / ((l : ℝ) + 1) ^ β :=
        div_le_div_of_nonneg_left (hnn n n) hl_pos hrpow_le
      have hdiff : a n l - a n n ≤ ((l : ℝ) + 1) ^ β * |u l - u n| := by
        calc
          a n l - a n n = ((l : ℝ) + 1) ^ β * (u l - a n n / ((l : ℝ) + 1) ^ β) := by
            dsimp only [u]; field_simp [hl_pos.ne']
          _ ≤ ((l : ℝ) + 1) ^ β * (u l - u n) :=
            mul_le_mul_of_nonneg_left (by linarith) hl_pos.le
          _ ≤ ((l : ℝ) + 1) ^ β * |u l - u n| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hl_pos.le
      linarith
  have hrow_le : (1 : ℝ) ≤ ((n : ℝ) + 1) * ((K + 1) * a n n) := by
    calc
      (1 : ℝ) = ∑ l ∈ Finset.range (n + 1), a n l := (hnorm n).symm
      _ ≤ ∑ _ ∈ Finset.range (n + 1), (K + 1) * a n n :=
        Finset.sum_le_sum fun l hl ↦ hle l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
      _ = ((n : ℝ) + 1) * ((K + 1) * a n n) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hK1_pos : (0 : ℝ) < K + 1 := by linarith
  have hann_pos : 0 < a n n := by
    by_contra hle0
    push Not at hle0
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hn1_pos.le hK1_pos.le) hle0]
  refine ⟨hann_pos, ?_⟩
  rw [inv_eq_one_div, div_le_iff₀ hn1_pos]
  linarith

private lemma one_div_succ_le_mul_zero {β K : ℝ} (hβ : 0 ≤ β) (hK : 0 < K) {a : ℕ → ℕ → ℝ}
    (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a) (hnorm : IsNormalizedMatrix a)
    (hrbv : ∀ n : ℕ, ∀ m ≤ n, ∑ k ∈ Finset.Ico m (n + 1), weightedTerm β a n k ≤ K * a n m) :
    ∀ n : ℕ, 0 < a n 0 ∧ ((n : ℝ) + 1)⁻¹ ≤ K * a n 0 := by
  rw [isNormalizedMatrix_def] at hnorm
  intro n
  have hle : ∀ m ≤ n, a n m ≤ K * a n 0 := fun m hmn ↦
    (entry_le_sum_Ico_weightedTerm_uniform hβ hlt hnn hmn).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (Nat.zero_le m) le_rfl)
        fun i _ _ ↦ weightedTerm_nonneg β a n i).trans (hrbv n 0 (Nat.zero_le n)))
  have hrow_le : (1 : ℝ) ≤ ((n : ℝ) + 1) * (K * a n 0) := by
    calc
      (1 : ℝ) = ∑ m ∈ Finset.range (n + 1), a n m := (hnorm n).symm
      _ ≤ ∑ _ ∈ Finset.range (n + 1), K * a n 0 :=
        Finset.sum_le_sum fun m hm ↦ hle m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
      _ = ((n : ℝ) + 1) * (K * a n 0) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha0_pos : 0 < a n 0 := by
    by_contra hle0
    push Not at hle0
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hn1_pos.le hK.le) hle0]
  refine ⟨ha0_pos, ?_⟩
  rw [inv_eq_one_div, div_le_iff₀ hn1_pos]
  linarith

private lemma tail_integral_bound_of_diag {β K C₃ : ℝ} (hβ : 0 ≤ β) (hK : 0 < K) {a : ℕ → ℕ → ℝ}
    (hnn : IsNonnegMatrix a)
    (hhbv : ∀ n : ℕ, ∀ m ≤ n, ∑ k ∈ Finset.range m, weightedTerm β a n k ≤ K * a n m)
    {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ} {δ₀ : ℝ} (hδ₀ : δ₀ ≤ Real.pi)
    (hup : ∀ u ∈ Set.Ioc 0 δ₀, ∫ t in u..Real.pi, modulusOfContinuity f t / t ^ 2 ≤ C₃ * H u)
    (n : ℕ) (x : Circle2Pi) {c : ℝ} (hc : c ∈ Set.Ioc 0 δ₀) :
    ∫ t in c..Real.pi, |symDiff f x t| * |matrixKernel a n t| ≤
      (Real.pi ^ 2 * (1 + K) * C₃) * (a n n * H c) := by
  have hnn_entry := (isNonnegMatrix_def a).mp hnn
  have hc_pi : c ≤ Real.pi := hc.2.trans hδ₀
  have hle : ∫ t in c..Real.pi, |symDiff f x t| * |matrixKernel a n t| ≤
      ∫ t in c..Real.pi,
        (Real.pi ^ 2 * (1 + K) * a n n) * (modulusOfContinuity f t / t ^ 2) := by
    refine intervalIntegral.integral_mono_on hc_pi
      (intervalIntegrable_abs_symDiff_mul_abs_matrixKernel a n f x
        ⟨hc.1.le, hc_pi⟩ ⟨Real.pi_pos.le, le_rfl⟩)
      ((intervalIntegrable_modulusOfContinuity_div_sq f hc.1 Real.pi_pos).const_mul
        (Real.pi ^ 2 * (1 + K) * a n n))
      fun t ht ↦ ?_
    have ht_mem : t ∈ Set.Ioc 0 Real.pi := ⟨lt_of_lt_of_le hc.1 ht.1, ht.2⟩
    have h1 : |symDiff f x t| ≤ modulusOfContinuity f t :=
      abs_symDiff_le_modulusOfContinuity f x ht_mem.1.le
    have h2 : |matrixKernel a n t| ≤ (Real.pi ^ 2 * (1 + K)) * (a n n / t ^ 2) :=
      abs_matrixKernel_le_diag_div_sq_uniform hβ (hnn_entry n n) (hhbv n) ht_mem
    calc
      |symDiff f x t| * |matrixKernel a n t|
          ≤ modulusOfContinuity f t * ((Real.pi ^ 2 * (1 + K)) * (a n n / t ^ 2)) :=
            mul_le_mul h1 h2 (abs_nonneg _) (modulusOfContinuity_nonneg f t)
      _ = (Real.pi ^ 2 * (1 + K) * a n n) * (modulusOfContinuity f t / t ^ 2) := by ring
  calc
    ∫ t in c..Real.pi, |symDiff f x t| * |matrixKernel a n t|
        ≤ (Real.pi ^ 2 * (1 + K) * a n n) *
            ∫ t in c..Real.pi, modulusOfContinuity f t / t ^ 2 := by
          simpa [intervalIntegral.integral_const_mul] using hle
    _ ≤ (Real.pi ^ 2 * (1 + K) * a n n) * (C₃ * H c) :=
          mul_le_mul_of_nonneg_left (hup c hc) (mul_nonneg (by positivity) (hnn_entry n n))
    _ = (Real.pi ^ 2 * (1 + K) * C₃) * (a n n * H c) := by ring

private lemma head_integral_bound_of_mediate {a : ℕ → ℕ → ℝ}
    (hnn : IsNonnegMatrix a) (hnorm : IsNormalizedMatrix a) {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc 0 Real.pi)
    (hup : IsMediateUpperBoundOn f H δ₀) (hint : IsMediateIntegralBoundOn H δ₀) :
    ∃ C > 0, ∀ (n : ℕ) (x : Circle2Pi) {c : ℝ}, c ∈ Set.Ioc 0 δ₀ →
      ∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t| ≤ C * (c * H c) := by
  have hnn_entry := (isNonnegMatrix_def a).mp hnn
  have hnorm_row := (isNormalizedMatrix_def a).mp hnorm
  obtain ⟨hint_inv, C₁, hC₁, hbound⟩ := integral_inv_mul_modulusOfContinuity_le_on hδ₀ hup hint
  refine ⟨(Real.pi / 2) * C₁, by positivity, fun n x c hc ↦ ?_⟩
  have hc_pi : c ≤ Real.pi := hc.2.trans hδ₀.2
  have hle : ∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t| ≤
      ∫ t in (0 : ℝ)..c, (Real.pi / 2) * (t⁻¹ * modulusOfContinuity f t) := by
    refine intervalIntegral.integral_mono_on hc.1.le
      (intervalIntegrable_abs_symDiff_mul_abs_matrixKernel a n f x
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨hc.1.le, hc_pi⟩)
      ((hint_inv c hc).const_mul (Real.pi / 2)) fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [symDiff_zero_right]
    · have ht_mem : t ∈ Set.Ioc 0 Real.pi := ⟨ht_pos, ht.2.trans hc_pi⟩
      calc
        |symDiff f x t| * |matrixKernel a n t|
            ≤ modulusOfContinuity f t * ((Real.pi / 2) * t⁻¹) :=
              mul_le_mul (abs_symDiff_le_modulusOfContinuity f x ht_pos.le)
                (abs_matrixKernel_le_pi_div_two_mul_inv (fun k _ ↦ hnn_entry n k)
                  (hnorm_row n) ht_mem)
                (abs_nonneg _) (modulusOfContinuity_nonneg f t)
        _ = (Real.pi / 2) * (t⁻¹ * modulusOfContinuity f t) := by ring
  calc
    ∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t|
        ≤ (Real.pi / 2) * ∫ t in (0 : ℝ)..c, t⁻¹ * modulusOfContinuity f t := by
          simpa [intervalIntegral.integral_const_mul] using hle
    _ ≤ (Real.pi / 2) * (C₁ * (c * H c)) :=
          mul_le_mul_of_nonneg_left (hbound c hc) (by positivity)
    _ = ((Real.pi / 2) * C₁) * (c * H c) := by ring

private lemma head_integral_bound_of_pi_div_succ {a : ℕ → ℕ → ℝ} (hnn : IsNonnegMatrix a)
    (hnorm : IsNormalizedMatrix a) (f : C(Circle2Pi, ℝ)) (n : ℕ) (x : Circle2Pi) :
    ∫ t in (0 : ℝ)..(Real.pi / ((n : ℝ) + 1)), |symDiff f x t| * |matrixKernel a n t| ≤
      (Real.pi ^ 2 / 2) * modulusOfContinuity f (Real.pi / ((n : ℝ) + 1)) := by
  have hnn_entry := (isNonnegMatrix_def a).mp hnn
  have hnorm_row := (isNormalizedMatrix_def a).mp hnorm
  set c : ℝ := Real.pi / ((n : ℝ) + 1)
  have hc_mem : c ∈ Set.Ioc 0 Real.pi :=
    ⟨div_pos Real.pi_pos (by positivity), div_le_self Real.pi_pos.le (by linarith)⟩
  have hle : ∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t| ≤
      ∫ _ in (0 : ℝ)..c, modulusOfContinuity f c * ((Real.pi / 2) * ((n : ℝ) + 1)) := by
    refine intervalIntegral.integral_mono_on hc_mem.1.le
      (intervalIntegrable_abs_symDiff_mul_abs_matrixKernel a n f x
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨hc_mem.1.le, hc_mem.2⟩)
      intervalIntegrable_const fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp only [symDiff_zero_right, abs_zero, zero_mul]
      exact mul_nonneg (modulusOfContinuity_nonneg f c) (by positivity)
    · exact mul_le_mul
        ((abs_symDiff_le_modulusOfContinuity f x ht_pos.le).trans
          (modulusOfContinuity_mono f ht.2))
        (abs_matrixKernel_le_pi_div_two_mul_succ (fun k _ ↦ hnn_entry n k)
          (hnorm_row n) ⟨ht_pos, ht.2.trans hc_mem.2⟩)
        (abs_nonneg _) (modulusOfContinuity_nonneg f c)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  exact hle.trans_eq (by dsimp only [c]; field_simp; ring)

/-! ### 2. Theorem 10 (Weighted Head-Bounded-Variation Diagonal Estimate) -/

/-- **Theorem 10** (, `\eqref{eq55}`), local `(0, 1]` mediate version:
for `β ≥ 0` and a nonnegative row-normalized matrix `a` satisfying `IsWeightedRowHBV β a`,
`‖T_{n,A}(f) - f‖ = O(a_{n,n} H(a_{n,n}))`. -/
theorem norm_matrixTransform_sub_le_of_isWeightedRowHBV_on_one {β : ℝ} (hβ : 0 ≤ β)
    {a : ℕ → ℕ → ℝ} (hnn : IsNonnegMatrix a)
    (hnorm : IsNormalizedMatrix a) (hhbv : IsWeightedRowHBV β a)
    {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBoundOn f H 1) (hint : IsMediateIntegralBoundOn H 1) :
    ∃ C > 0, ∀ n : ℕ, ‖matrixTransform a n f - f‖ ≤ C * (a n n * H (a n n)) := by
  have hnorm_row := (isNormalizedMatrix_def a).mp hnorm
  obtain ⟨K, hK, hhbv_bound⟩ := (isWeightedRowHBV_def β a).mp hhbv
  obtain ⟨C₁, hC₁, hhead⟩ := head_integral_bound_of_mediate hnn hnorm
    ⟨zero_lt_one, by linarith [Real.pi_gt_three]⟩ hup hint
  obtain ⟨C₃, hC₃, hup_bound⟩ := (isMediateUpperBoundOn_def f H 1).mp hup
  have hH_nn := ((isMediateIntegralBoundOn_def H 1).mp hint).1
  have hdiag := one_div_succ_le_mul_diag hβ hK hnn hnorm hhbv_bound
  refine ⟨(2 / Real.pi) * (C₁ + Real.pi ^ 2 * (1 + K) * C₃), by positivity, fun n ↦ ?_⟩
  have hann_mem : a n n ∈ Set.Ioc 0 1 :=
    ⟨(hdiag n).1, entry_le_one_of_isNormalizedMatrix hnn hnorm le_rfl⟩
  have hann_Icc : a n n ∈ Set.Icc 0 Real.pi :=
    ⟨hann_mem.1.le, hann_mem.2.trans (by linarith [Real.pi_gt_three])⟩
  have hrhs_nn : 0 ≤ ((2 / Real.pi) * (C₁ + Real.pi ^ 2 * (1 + K) * C₃)) * (a n n * H (a n n)) :=
    mul_nonneg (by positivity) (mul_nonneg hann_mem.1.le (hH_nn (a n n) hann_mem))
  refine (ContinuousMap.norm_le _ hrhs_nn).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  have hsplit := abs_matrixTransform_sub_apply_le_split (hnorm_row n) f x hann_Icc
  have h1 := hhead n x hann_mem
  have h2 := tail_integral_bound_of_diag hβ hK hnn hhbv_bound
    (by linarith [Real.pi_gt_three]) hup_bound n x hann_mem
  calc
    |matrixTransform a n f x - f x|
        ≤ (2 / Real.pi) * ((∫ t in (0 : ℝ)..(a n n), |symDiff f x t| * |matrixKernel a n t|) +
            ∫ t in (a n n)..Real.pi, |symDiff f x t| * |matrixKernel a n t|) := hsplit
    _ ≤ (2 / Real.pi) * (C₁ * (a n n * H (a n n)) +
          (Real.pi ^ 2 * (1 + K) * C₃) * (a n n * H (a n n))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = ((2 / Real.pi) * (C₁ + Real.pi ^ 2 * (1 + K) * C₃)) * (a n n * H (a n n)) := by ring

/-- **Theorem 10** (, `\eqref{eq55}`), global `(0, π]` mediate version:
under `IsMediateUpperBound f H` and `IsMediateIntegralBound H`,
`‖T_{n,A}(f) - f‖ = O(a_{n,n} H(a_{n,n}))`. -/
theorem norm_matrixTransform_sub_le_of_isWeightedRowHBV {β : ℝ} (hβ : 0 ≤ β)
    {a : ℕ → ℕ → ℝ} (hnn : IsNonnegMatrix a)
    (hnorm : IsNormalizedMatrix a) (hhbv : IsWeightedRowHBV β a)
    {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBound f H) (hint : IsMediateIntegralBound H) :
    ∃ C > 0, ∀ n : ℕ, ‖matrixTransform a n f - f‖ ≤ C * (a n n * H (a n n)) := by
  rw [isMediateUpperBound_def] at hup
  rw [isMediateIntegralBound_def] at hint
  exact norm_matrixTransform_sub_le_of_isWeightedRowHBV_on_one hβ hnn hnorm hhbv
    (hup.mono (by linarith [Real.pi_gt_three])) (hint.mono (by linarith [Real.pi_gt_three]))

/-! ### 3. Theorem 11 (Weighted Head-Bounded-Variation `π / (n + 1)` Estimates) -/

/-- **Theorem 11 (Part 1, , `\eqref{eq59}`)**:
under `IsWeightedRowHBV β a` and `IsMediateUpperBound f H`,
`‖T_{n,A}(f) - f‖ = O(ω(π / (n + 1)) + a_{n,n} H(π / (n + 1)))`. -/
theorem norm_matrixTransform_sub_le_modulus_add_of_isWeightedRowHBV {β : ℝ} (hβ : 0 ≤ β)
    {a : ℕ → ℕ → ℝ} (hnn : IsNonnegMatrix a) (hnorm : IsNormalizedMatrix a)
    (hhbv : IsWeightedRowHBV β a) {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBound f H) :
    ∃ C > 0, ∀ n : ℕ,
      ‖matrixTransform a n f - f‖ ≤
        C * (modulusOfContinuity f (Real.pi / ((n : ℝ) + 1)) +
          a n n * H (Real.pi / ((n : ℝ) + 1))) := by
  rw [isMediateUpperBound_def] at hup
  have hnn_entry := (isNonnegMatrix_def a).mp hnn
  have hnorm_row := (isNormalizedMatrix_def a).mp hnorm
  obtain ⟨K, hK, hhbv_bound⟩ := (isWeightedRowHBV_def β a).mp hhbv
  obtain ⟨C₃, hC₃, hup_bound⟩ := (isMediateUpperBoundOn_def f H Real.pi).mp hup
  set M : ℝ := max (Real.pi ^ 2 / 2) (Real.pi ^ 2 * (1 + K) * C₃)
  refine ⟨(2 / Real.pi) * M, by positivity, fun n ↦ ?_⟩
  set c : ℝ := Real.pi / ((n : ℝ) + 1)
  have hc_mem : c ∈ Set.Ioc 0 Real.pi :=
    ⟨div_pos Real.pi_pos (by positivity), div_le_self Real.pi_pos.le (by linarith)⟩
  have hHc_nn : 0 ≤ H c := by
    have hnonneg : 0 ≤ ∫ t in c..Real.pi, modulusOfContinuity f t / t ^ 2 :=
      intervalIntegral.integral_nonneg hc_mem.2 fun s _ ↦
        div_nonneg (modulusOfContinuity_nonneg f s) (sq_nonneg s)
    nlinarith [hup_bound c hc_mem]
  have hrhs_nn : 0 ≤ ((2 / Real.pi) * M) * (modulusOfContinuity f c + a n n * H c) :=
    mul_nonneg (by positivity)
      (add_nonneg (modulusOfContinuity_nonneg f c) (mul_nonneg (hnn_entry n n) hHc_nn))
  refine (ContinuousMap.norm_le _ hrhs_nn).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  have h1 := head_integral_bound_of_pi_div_succ hnn hnorm f n x
  have h2 := tail_integral_bound_of_diag hβ hK hnn hhbv_bound le_rfl hup_bound n x hc_mem
  calc
    |matrixTransform a n f x - f x|
        ≤ (2 / Real.pi) * ((∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t|) +
            ∫ t in c..Real.pi, |symDiff f x t| * |matrixKernel a n t|) :=
          abs_matrixTransform_sub_apply_le_split (hnorm_row n) f x ⟨hc_mem.1.le, hc_mem.2⟩
    _ ≤ (2 / Real.pi) * (M * modulusOfContinuity f c + M * (a n n * H c)) := by
          have hm1 : (Real.pi ^ 2 / 2) * modulusOfContinuity f c ≤ M * modulusOfContinuity f c :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (modulusOfContinuity_nonneg f c)
          have hm2 : (Real.pi ^ 2 * (1 + K) * C₃) * (a n n * H c) ≤ M * (a n n * H c) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (hnn_entry n n) hHc_nn)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((2 / Real.pi) * M) * (modulusOfContinuity f c + a n n * H c) := by ring

/-- **Theorem 11 (Part 2, , `\eqref{eq60}`)**:
when in addition `IsMediateIntegralBound H` holds,
`‖T_{n,A}(f) - f‖ = O(a_{n,n} H(π / (n + 1)))`. -/
theorem norm_matrixTransform_sub_le_pi_div_succ_of_isWeightedRowHBV {β : ℝ} (hβ : 0 ≤ β)
    {a : ℕ → ℕ → ℝ} (hnn : IsNonnegMatrix a) (hnorm : IsNormalizedMatrix a)
    (hhbv : IsWeightedRowHBV β a) {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBound f H) (hint : IsMediateIntegralBound H) :
    ∃ C > 0, ∀ n : ℕ, ‖matrixTransform a n f - f‖ ≤ C * (a n n * H (Real.pi / ((n : ℝ) + 1))) := by
  rw [isMediateUpperBound_def] at hup
  rw [isMediateIntegralBound_def] at hint
  have hnn_entry := (isNonnegMatrix_def a).mp hnn
  have hnorm_row := (isNormalizedMatrix_def a).mp hnorm
  obtain ⟨K, hK, hhbv_bound⟩ := (isWeightedRowHBV_def β a).mp hhbv
  obtain ⟨C₃, hC₃, hup_bound⟩ := (isMediateUpperBoundOn_def f H Real.pi).mp hup
  have hH_nn := ((isMediateIntegralBoundOn_def H Real.pi).mp hint).1
  obtain ⟨C₄, hC₄, hlem7⟩ := integral_modulusOfContinuity_pi_div_le_on
    ⟨Real.pi_pos, le_rfl⟩ hup hint
  have hdiag := one_div_succ_le_mul_diag hβ hK hnn hnorm hhbv_bound
  set C := (2 / Real.pi) * ((Real.pi / 2) * C₄ * (K + 1) + Real.pi ^ 2 * (1 + K) * C₃)
  refine ⟨C, by positivity, fun n ↦ ?_⟩
  set c : ℝ := Real.pi / ((n : ℝ) + 1)
  have hc_mem : c ∈ Set.Ioc 0 Real.pi :=
    ⟨div_pos Real.pi_pos (by positivity), div_le_self Real.pi_pos.le (by linarith)⟩
  have hrhs_nn : 0 ≤ C * (a n n * H c) :=
    mul_nonneg (by positivity) (mul_nonneg (hnn_entry n n) (hH_nn c hc_mem))
  refine (ContinuousMap.norm_le _ hrhs_nn).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  have h1 : ∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t| ≤
      ((Real.pi / 2) * C₄ * (K + 1)) * (a n n * H c) := by
    have hle : ∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t| ≤
        ∫ t in (0 : ℝ)..c, modulusOfContinuity f t * ((Real.pi / 2) * ((n : ℝ) + 1)) := by
      refine intervalIntegral.integral_mono_on hc_mem.1.le
        (intervalIntegrable_abs_symDiff_mul_abs_matrixKernel a n f x
          ⟨le_rfl, Real.pi_pos.le⟩ ⟨hc_mem.1.le, hc_mem.2⟩)
        ((intervalIntegrable_modulusOfContinuity f 0 c).mul_const
          ((Real.pi / 2) * ((n : ℝ) + 1))) fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [symDiff_zero_right]
      · exact mul_le_mul
          (abs_symDiff_le_modulusOfContinuity f x ht_pos.le)
          (abs_matrixKernel_le_pi_div_two_mul_succ (fun k _ ↦ hnn_entry n k)
            (hnorm_row n) ⟨ht_pos, ht.2.trans hc_mem.2⟩)
          (abs_nonneg _) (modulusOfContinuity_nonneg f t)
    have hcast_c : Real.pi / ((n + 1 : ℕ) : ℝ) = c := by dsimp only [c]; push_cast; rfl
    have hmod_int : ∫ t in (0 : ℝ)..c, modulusOfContinuity f t ≤
        C₄ * ((((n : ℝ) + 1)⁻¹) ^ 2 * H c) := by
      have hm := hlem7 (n + 1) (Nat.succ_pos n) (hcast_c.symm ▸ hc_mem.2)
      rwa [hcast_c, Nat.cast_add, Nat.cast_one] at hm
    have hinv_le : ((n : ℝ) + 1)⁻¹ * H c ≤ (K + 1) * (a n n * H c) := by
      calc
        ((n : ℝ) + 1)⁻¹ * H c ≤ ((K + 1) * a n n) * H c :=
          mul_le_mul_of_nonneg_right (hdiag n).2 (hH_nn c hc_mem)
        _ = (K + 1) * (a n n * H c) := by ring
    calc
      ∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t|
          ≤ (∫ t in (0 : ℝ)..c, modulusOfContinuity f t) * ((Real.pi / 2) * ((n : ℝ) + 1)) := by
            simpa [intervalIntegral.integral_mul_const] using hle
      _ ≤ (C₄ * ((((n : ℝ) + 1)⁻¹) ^ 2 * H c)) * ((Real.pi / 2) * ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hmod_int (by positivity)
      _ = ((Real.pi / 2) * C₄) * (((n : ℝ) + 1)⁻¹ * H c) := by field_simp
      _ ≤ ((Real.pi / 2) * C₄) * ((K + 1) * (a n n * H c)) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = ((Real.pi / 2) * C₄ * (K + 1)) * (a n n * H c) := by ring
  have h2 := tail_integral_bound_of_diag hβ hK hnn hhbv_bound le_rfl hup_bound n x hc_mem
  calc
    |matrixTransform a n f x - f x|
        ≤ (2 / Real.pi) * ((∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t|) +
            ∫ t in c..Real.pi, |symDiff f x t| * |matrixKernel a n t|) :=
          abs_matrixTransform_sub_apply_le_split (hnorm_row n) f x ⟨hc_mem.1.le, hc_mem.2⟩
    _ ≤ (2 / Real.pi) * (((Real.pi / 2) * C₄ * (K + 1)) * (a n n * H c) +
          (Real.pi ^ 2 * (1 + K) * C₃) * (a n n * H c)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = C * (a n n * H c) := by dsimp only [C]; ring

/-! ### 4. Theorem 12 (Weighted Rest-Bounded-Variation Partial-Sum Estimate) -/

private lemma integral_dyadic_partition_eq (g : ℝ → ℝ) (n : ℕ)
    (hg : IntervalIntegrable g MeasureTheory.volume (Real.pi / ((n : ℝ) + 1)) Real.pi) :
    ∫ t in (Real.pi / ((n : ℝ) + 1))..Real.pi, g t =
      ∑ v ∈ Finset.Icc 1 n, ∫ t in (Real.pi / ((v : ℝ) + 1))..(Real.pi / (v : ℝ)), g t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hle1 : Real.pi / (((n + 1 : ℕ) : ℝ) + 1) ≤ Real.pi / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by push_cast; linarith)
    have hle2 : Real.pi / ((n : ℝ) + 1) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by linarith)
    have hsub1 : Set.uIcc (Real.pi / (((n + 1 : ℕ) : ℝ) + 1)) (Real.pi / ((n : ℝ) + 1)) ⊆
        Set.uIcc (Real.pi / (((n + 1 : ℕ) : ℝ) + 1)) Real.pi := by
      rw [Set.uIcc_of_le hle1, Set.uIcc_of_le (hle1.trans hle2)]
      exact Set.Icc_subset_Icc le_rfl hle2
    have hsub2 : Set.uIcc (Real.pi / ((n : ℝ) + 1)) Real.pi ⊆
        Set.uIcc (Real.pi / (((n + 1 : ℕ) : ℝ) + 1)) Real.pi := by
      rw [Set.uIcc_of_le hle2, Set.uIcc_of_le (hle1.trans hle2)]
      exact Set.Icc_subset_Icc hle1 le_rfl
    rw [hIcc, Finset.sum_insert hnot, ← ih (hg.mono_set hsub2)]
    push_cast at hg hsub1 hsub2 ⊢
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg.mono_set hsub1) (hg.mono_set hsub2)).symm

private lemma rowPartialSum_succ_le_of_rbv {β K : ℝ} (hβ : 0 ≤ β) (hK : 0 < K)
    {a : ℕ → ℕ → ℝ} (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a) {n v : ℕ}
    (hrbv : ∀ m ≤ n, ∑ k ∈ Finset.Ico m (n + 1), weightedTerm β a n k ≤ K * a n m) :
    rowPartialSum a n (v + 1) ≤ (1 + 2 ^ β * (K + 1)) * rowPartialSum a n v := by
  have hnn_entry := (isNonnegMatrix_def a).mp hnn
  have hpos : 0 ≤ 2 ^ β * (K + 1) := mul_nonneg (Real.rpow_nonneg zero_le_two β) (by linarith)
  rw [rowPartialSum_succ]
  rcases le_or_gt n v with hnv | hvn
  · rw [(isLowerTriangular_def a).mp hlt n (v + 1) (Nat.lt_succ_of_le hnv), add_zero]
    nlinarith [rowPartialSum_nonneg hnn n v]
  · have hv_pos : (0 : ℝ) < ((v : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
    have hv1_pos : (0 : ℝ) < ((v : ℝ) + 2) ^ β := Real.rpow_pos_of_pos (by positivity) β
    have hwt_le : weightedTerm β a n v ≤ K * a n v := by
      have h1 : weightedTerm β a n v ≤ ∑ k ∈ Finset.Ico v (n + 1), weightedTerm β a n k :=
        Finset.single_le_sum (fun k _ ↦ weightedTerm_nonneg β a n k)
          (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_lt hvn⟩)
      exact h1.trans (hrbv v hvn.le)
    have hdiff : ((v : ℝ) + 1) ^ β *
        (a n (v + 1) / ((v : ℝ) + 2) ^ β - a n v / ((v : ℝ) + 1) ^ β) ≤ K * a n v := by
      rw [weightedTerm_def, abs_sub_comm] at hwt_le
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hv_pos.le).trans hwt_le
    have hratio_le : (((v : ℝ) + 2) / ((v : ℝ) + 1)) ^ β ≤ (2 : ℝ) ^ β :=
      Real.rpow_le_rpow (by positivity)
        ((div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) v])) hβ
    have ha_succ : a n (v + 1) ≤ (2 ^ β * (K + 1)) * a n v := by
      have h1 : a n (v + 1) / ((v : ℝ) + 2) ^ β ≤ (K + 1) * (a n v / ((v : ℝ) + 1) ^ β) := by
        rw [mul_comm, ← le_div_iff₀ hv_pos] at hdiff
        calc
          a n (v + 1) / ((v : ℝ) + 2) ^ β
              ≤ a n v / ((v : ℝ) + 1) ^ β + K * a n v / ((v : ℝ) + 1) ^ β := by linarith
          _ = (K + 1) * (a n v / ((v : ℝ) + 1) ^ β) := by ring
      have h2 : a n (v + 1) ≤ (((v : ℝ) + 2) / ((v : ℝ) + 1)) ^ β * ((K + 1) * a n v) := by
        rw [div_le_iff₀ hv1_pos] at h1
        calc
          a n (v + 1) ≤ (K + 1) * (a n v / ((v : ℝ) + 1) ^ β) * ((v : ℝ) + 2) ^ β := h1
          _ = (((v : ℝ) + 2) ^ β / ((v : ℝ) + 1) ^ β) * ((K + 1) * a n v) := by ring
          _ = (((v : ℝ) + 2) / ((v : ℝ) + 1)) ^ β * ((K + 1) * a n v) := by
            rw [Real.div_rpow (by positivity) (by positivity)]
      exact h2.trans
        ((mul_le_mul_of_nonneg_right hratio_le
          (mul_nonneg (by linarith) (hnn_entry n v))).trans_eq (by ring))
    have hav_le : a n v ≤ rowPartialSum a n v := by
      rw [rowPartialSum_def]
      exact Finset.single_le_sum (fun r _ ↦ hnn_entry n r)
        (Finset.mem_range.mpr (Nat.lt_succ_self v))
    nlinarith

/-- **Theorem 12** (, `\eqref{eq67}`):
for `β ≥ 0` and a lower-triangular nonnegative row-normalized matrix `a` satisfying
`IsWeightedRowRBV β a`,
`‖T_{n,A}(f) - f‖ = O(ω(π / (n + 1)) + ∑_{v=1}^n v⁻¹ ω(π / v) A_{n,v})`. -/
theorem norm_matrixTransform_sub_le_sum_of_isWeightedRowRBV {β : ℝ} (hβ : 0 ≤ β)
    {a : ℕ → ℕ → ℝ} (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a)
    (hnorm : IsNormalizedMatrix a) (hrbv : IsWeightedRowRBV β a) (f : C(Circle2Pi, ℝ)) :
    ∃ C > 0, ∀ n : ℕ,
      ‖matrixTransform a n f - f‖ ≤
        C * (modulusOfContinuity f (Real.pi / ((n : ℝ) + 1)) +
          ∑ v ∈ Finset.Icc 1 n,
            ((v : ℝ)⁻¹ * modulusOfContinuity f (Real.pi / (v : ℝ))) * rowPartialSum a n v) := by
  have hnorm_row := (isNormalizedMatrix_def a).mp hnorm
  obtain ⟨K, hK, hrbv_bound⟩ := (isWeightedRowRBV_iff_sum_Ico hlt β).mp hrbv
  set C₁ : ℝ := Real.pi / 2 + 3 * Real.pi * K ^ 2
  set C₂ : ℝ := C₁ * (1 + 2 ^ β * (K + 1))
  set M : ℝ := max (Real.pi ^ 2 / 2) C₂
  refine ⟨(2 / Real.pi) * M, by positivity, fun n ↦ ?_⟩
  set c : ℝ := Real.pi / ((n : ℝ) + 1)
  have hc_mem : c ∈ Set.Ioc 0 Real.pi :=
    ⟨div_pos Real.pi_pos (by positivity), div_le_self Real.pi_pos.le (by linarith)⟩
  have hsum_nn : 0 ≤ ∑ v ∈ Finset.Icc 1 n,
      ((v : ℝ)⁻¹ * modulusOfContinuity f (Real.pi / (v : ℝ))) * rowPartialSum a n v :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg v)) (modulusOfContinuity_nonneg f _))
      (rowPartialSum_nonneg hnn n v)
  have hrhs_nn : 0 ≤ ((2 / Real.pi) * M) * (modulusOfContinuity f c +
      ∑ v ∈ Finset.Icc 1 n,
        ((v : ℝ)⁻¹ * modulusOfContinuity f (Real.pi / (v : ℝ))) * rowPartialSum a n v) :=
    mul_nonneg (by positivity) (add_nonneg (modulusOfContinuity_nonneg f c) hsum_nn)
  refine (ContinuousMap.norm_le _ hrhs_nn).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  have h1 := head_integral_bound_of_pi_div_succ hnn hnorm f n x
  have h2 : ∫ t in c..Real.pi, |symDiff f x t| * |matrixKernel a n t| ≤
      C₂ * ∑ v ∈ Finset.Icc 1 n,
        ((v : ℝ)⁻¹ * modulusOfContinuity f (Real.pi / (v : ℝ))) * rowPartialSum a n v := by
    rw [integral_dyadic_partition_eq (fun t ↦ |symDiff f x t| * |matrixKernel a n t|) n
      (intervalIntegrable_abs_symDiff_mul_abs_matrixKernel a n f x
        ⟨hc_mem.1.le, hc_mem.2⟩ ⟨Real.pi_pos.le, le_rfl⟩),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv1
    set αv : ℝ := Real.pi / ((v : ℝ) + 1)
    set βv : ℝ := Real.pi / (v : ℝ)
    have hαv_pos : 0 < αv := div_pos Real.pi_pos (by positivity)
    have hαβ : αv ≤ βv := div_le_div_of_nonneg_left Real.pi_pos.le hv_pos (by linarith)
    have hβv_pi : βv ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast hv1)
    set const_v : ℝ := modulusOfContinuity f βv *
      (C₁ * (((v : ℝ) + 1) / Real.pi * ((1 + 2 ^ β * (K + 1)) * rowPartialSum a n v)))
    have hsub_le : ∫ t in αv..βv, |symDiff f x t| * |matrixKernel a n t| ≤
        ∫ _ in αv..βv, const_v := by
      refine intervalIntegral.integral_mono_on hαβ
        (intervalIntegrable_abs_symDiff_mul_abs_matrixKernel a n f x
          ⟨hαv_pos.le, hαβ.trans hβv_pi⟩ ⟨(hαv_pos.trans_le hαβ).le, hβv_pi⟩)
        intervalIntegrable_const fun t ht ↦ ?_
      have ht_mem : t ∈ Set.Ioc 0 Real.pi := ⟨lt_of_lt_of_le hαv_pos ht.1, ht.2.trans hβv_pi⟩
      have hfl_le : ⌊Real.pi / t⌋₊ ≤ v + 1 := by
        refine Nat.floor_le_of_le ?_
        rw [div_le_iff₀ ht_mem.1, Nat.cast_add, Nat.cast_one]
        have hmul : Real.pi ≤ t * ((v : ℝ) + 1) :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < (v : ℝ) + 1)).mp ht.1
        nlinarith
      have hpart_le : rowPartialSum a n ⌊Real.pi / t⌋₊ ≤
          (1 + 2 ^ β * (K + 1)) * rowPartialSum a n v :=
        (rowPartialSum_mono hnn n hfl_le).trans
          (rowPartialSum_succ_le_of_rbv hβ hK hlt hnn (hrbv_bound n))
      have hinv_le : t⁻¹ ≤ ((v : ℝ) + 1) / Real.pi := by
        rw [inv_le_comm₀ ht_mem.1 (by positivity)]
        simpa [αv] using ht.1
      have hker : |matrixKernel a n t| ≤
          C₁ * (((v : ℝ) + 1) / Real.pi * ((1 + 2 ^ β * (K + 1)) * rowPartialSum a n v)) :=
        (abs_matrixKernel_le_inv_mul_rowPartialSum_uniform
          hβ hK hlt hnn (hrbv_bound n) ht_mem).trans
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hinv_le hpart_le (rowPartialSum_nonneg hnn n _) (by positivity))
            (by positivity))
      exact mul_le_mul
        ((abs_symDiff_le_modulusOfContinuity f x ht_mem.1.le).trans
          (modulusOfContinuity_mono f ht.2))
        hker (abs_nonneg _) (modulusOfContinuity_nonneg f βv)
    have hlen : βv - αv = Real.pi / ((v : ℝ) * ((v : ℝ) + 1)) := by
      dsimp only [αv, βv]; field_simp [hv_pos.ne']; ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at hsub_le
    refine hsub_le.trans_eq ?_
    rw [hlen]; dsimp only [const_v, C₂]; field_simp [hv_pos.ne', Real.pi_ne_zero]
  calc
    |matrixTransform a n f x - f x|
        ≤ (2 / Real.pi) * ((∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t|) +
            ∫ t in c..Real.pi, |symDiff f x t| * |matrixKernel a n t|) :=
          abs_matrixTransform_sub_apply_le_split (hnorm_row n) f x ⟨hc_mem.1.le, hc_mem.2⟩
    _ ≤ (2 / Real.pi) * (M * modulusOfContinuity f c +
          M * ∑ v ∈ Finset.Icc 1 n,
            ((v : ℝ)⁻¹ * modulusOfContinuity f (Real.pi / (v : ℝ))) * rowPartialSum a n v) := by
          have hm1 : (Real.pi ^ 2 / 2) * modulusOfContinuity f c ≤ M * modulusOfContinuity f c :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (modulusOfContinuity_nonneg f c)
          have hm2 : C₂ * ∑ v ∈ Finset.Icc 1 n,
              ((v : ℝ)⁻¹ * modulusOfContinuity f (Real.pi / (v : ℝ))) * rowPartialSum a n v ≤
                M * ∑ v ∈ Finset.Icc 1 n,
                  ((v : ℝ)⁻¹ * modulusOfContinuity f (Real.pi / (v : ℝ))) *
                    rowPartialSum a n v :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hsum_nn
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((2 / Real.pi) * M) * (modulusOfContinuity f c +
          ∑ v ∈ Finset.Icc 1 n,
            ((v : ℝ)⁻¹ * modulusOfContinuity f (Real.pi / (v : ℝ))) * rowPartialSum a n v) := by
          ring

/-! ### 5. Theorem 13 (Weighted Rest-Bounded-Variation `a_{n,0} H(a_{n,0})` Estimate) -/

/-- **Theorem 13** (, `\eqref{eq70}`), local `(0, 1]` mediate version:
for `β ≥ 0` and a lower-triangular nonnegative row-normalized matrix `a` satisfying
`IsWeightedRowRBV β a`, `‖T_{n,A}(f) - f‖ = O(a_{n,0} H(a_{n,0}))`. -/
theorem norm_matrixTransform_sub_le_of_isWeightedRowRBV_on_one {β : ℝ} (hβ : 0 ≤ β)
    {a : ℕ → ℕ → ℝ} (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a)
    (hnorm : IsNormalizedMatrix a) (hrbv : IsWeightedRowRBV β a)
    {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBoundOn f H 1) (hint : IsMediateIntegralBoundOn H 1) :
    ∃ C > 0, ∀ n : ℕ, ‖matrixTransform a n f - f‖ ≤ C * (a n 0 * H (a n 0)) := by
  have hnn_entry := (isNonnegMatrix_def a).mp hnn
  have hnorm_row := (isNormalizedMatrix_def a).mp hnorm
  obtain ⟨K, hK, hrbv_bound⟩ := (isWeightedRowRBV_iff_sum_Ico hlt β).mp hrbv
  obtain ⟨C₁, hC₁, hhead⟩ := head_integral_bound_of_mediate hnn hnorm
    ⟨zero_lt_one, by linarith [Real.pi_gt_three]⟩ hup hint
  obtain ⟨C₃, hC₃, hup_bound⟩ := (isMediateUpperBoundOn_def f H 1).mp hup
  have hH_nn := ((isMediateIntegralBoundOn_def H 1).mp hint).1
  have hzero := one_div_succ_le_mul_zero hβ hK hlt hnn hnorm hrbv_bound
  refine ⟨(2 / Real.pi) * (C₁ + 2 * Real.pi ^ 2 * K * C₃), by positivity, fun n ↦ ?_⟩
  have ha0_mem : a n 0 ∈ Set.Ioc 0 1 :=
    ⟨(hzero n).1, entry_le_one_of_isNormalizedMatrix hnn hnorm (Nat.zero_le n)⟩
  have ha0_Icc : a n 0 ∈ Set.Icc 0 Real.pi :=
    ⟨ha0_mem.1.le, ha0_mem.2.trans (by linarith [Real.pi_gt_three])⟩
  have hrhs_nn : 0 ≤ ((2 / Real.pi) * (C₁ + 2 * Real.pi ^ 2 * K * C₃)) * (a n 0 * H (a n 0)) :=
    mul_nonneg (by positivity) (mul_nonneg ha0_mem.1.le (hH_nn (a n 0) ha0_mem))
  refine (ContinuousMap.norm_le _ hrhs_nn).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  have h1 := hhead n x ha0_mem
  have h2 : ∫ t in (a n 0)..Real.pi, |symDiff f x t| * |matrixKernel a n t| ≤
      (2 * Real.pi ^ 2 * K * C₃) * (a n 0 * H (a n 0)) := by
    have hle : ∫ t in (a n 0)..Real.pi, |symDiff f x t| * |matrixKernel a n t| ≤
        ∫ t in (a n 0)..Real.pi,
          (2 * Real.pi ^ 2 * K * a n 0) * (modulusOfContinuity f t / t ^ 2) := by
      refine intervalIntegral.integral_mono_on ha0_Icc.2
        (intervalIntegrable_abs_symDiff_mul_abs_matrixKernel a n f x
          ha0_Icc ⟨Real.pi_pos.le, le_rfl⟩)
        ((intervalIntegrable_modulusOfContinuity_div_sq f ha0_mem.1 Real.pi_pos).const_mul
          (2 * Real.pi ^ 2 * K * a n 0))
        fun t ht ↦ ?_
      have ht_mem : t ∈ Set.Ioc 0 Real.pi := ⟨lt_of_lt_of_le ha0_mem.1 ht.1, ht.2⟩
      calc
        |symDiff f x t| * |matrixKernel a n t|
            ≤ modulusOfContinuity f t * ((2 * Real.pi ^ 2 * K) * (a n 0 / t ^ 2)) :=
              mul_le_mul (abs_symDiff_le_modulusOfContinuity f x ht_mem.1.le)
                (abs_matrixKernel_le_zero_div_sq_uniform hβ hlt hnn (hrbv_bound n) ht_mem)
                (abs_nonneg _) (modulusOfContinuity_nonneg f t)
        _ = (2 * Real.pi ^ 2 * K * a n 0) * (modulusOfContinuity f t / t ^ 2) := by ring
    calc
      ∫ t in (a n 0)..Real.pi, |symDiff f x t| * |matrixKernel a n t|
          ≤ (2 * Real.pi ^ 2 * K * a n 0) *
              ∫ t in (a n 0)..Real.pi, modulusOfContinuity f t / t ^ 2 := by
            simpa [intervalIntegral.integral_const_mul] using hle
      _ ≤ (2 * Real.pi ^ 2 * K * a n 0) * (C₃ * H (a n 0)) :=
            mul_le_mul_of_nonneg_left (hup_bound (a n 0) ha0_mem)
              (mul_nonneg (by positivity) (hnn_entry n 0))
      _ = (2 * Real.pi ^ 2 * K * C₃) * (a n 0 * H (a n 0)) := by ring
  calc
    |matrixTransform a n f x - f x|
        ≤ (2 / Real.pi) * ((∫ t in (0 : ℝ)..(a n 0), |symDiff f x t| * |matrixKernel a n t|) +
            ∫ t in (a n 0)..Real.pi, |symDiff f x t| * |matrixKernel a n t|) :=
          abs_matrixTransform_sub_apply_le_split (hnorm_row n) f x ha0_Icc
    _ ≤ (2 / Real.pi) * (C₁ * (a n 0 * H (a n 0)) +
          (2 * Real.pi ^ 2 * K * C₃) * (a n 0 * H (a n 0))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = ((2 / Real.pi) * (C₁ + 2 * Real.pi ^ 2 * K * C₃)) * (a n 0 * H (a n 0)) := by ring

/-- **Theorem 13** (, `\eqref{eq70}`), global `(0, π]` mediate version:
under `IsMediateUpperBound f H` and `IsMediateIntegralBound H`,
`‖T_{n,A}(f) - f‖ = O(a_{n,0} H(a_{n,0}))`. -/
theorem norm_matrixTransform_sub_le_of_isWeightedRowRBV {β : ℝ} (hβ : 0 ≤ β)
    {a : ℕ → ℕ → ℝ} (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a)
    (hnorm : IsNormalizedMatrix a) (hrbv : IsWeightedRowRBV β a)
    {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBound f H) (hint : IsMediateIntegralBound H) :
    ∃ C > 0, ∀ n : ℕ, ‖matrixTransform a n f - f‖ ≤ C * (a n 0 * H (a n 0)) := by
  rw [isMediateUpperBound_def] at hup
  rw [isMediateIntegralBound_def] at hint
  exact norm_matrixTransform_sub_le_of_isWeightedRowRBV_on_one hβ hlt hnn hnorm hrbv
    (hup.mono (by linarith [Real.pi_gt_three])) (hint.mono (by linarith [Real.pi_gt_three]))

/-! ### 6. Historical Specializations: Leindler's Theorem 5 and Chandra's Theorems 1–4 -/

/-- **Leindler's Theorem 5 (HBV diagonal part, )**:
specialization of Theorem 10 at `β = 0` (`IsRowHBVMatrix`). -/
theorem norm_matrixTransform_sub_le_of_isRowHBVMatrix {a : ℕ → ℕ → ℝ}
    (hnn : IsNonnegMatrix a) (hnorm : IsNormalizedMatrix a)
    (hhbv : IsRowHBVMatrix a) {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBound f H) (hint : IsMediateIntegralBound H) :
    ∃ C > 0, ∀ n : ℕ, ‖matrixTransform a n f - f‖ ≤ C * (a n n * H (a n n)) :=
  norm_matrixTransform_sub_le_of_isWeightedRowHBV le_rfl hnn hnorm
    ((isWeightedRowHBV_zero_iff a).mpr hhbv) hup hint

/-- **Leindler's Theorem 5 (HBV `π / (n + 1)` part, )**:
specialization of Theorem 11 at `β = 0` (`IsRowHBVMatrix`). -/
theorem norm_matrixTransform_sub_le_pi_div_succ_of_isRowHBVMatrix {a : ℕ → ℕ → ℝ}
    (hnn : IsNonnegMatrix a) (hnorm : IsNormalizedMatrix a) (hhbv : IsRowHBVMatrix a)
    {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBound f H) (hint : IsMediateIntegralBound H) :
    ∃ C > 0, ∀ n : ℕ, ‖matrixTransform a n f - f‖ ≤ C * (a n n * H (Real.pi / ((n : ℝ) + 1))) :=
  norm_matrixTransform_sub_le_pi_div_succ_of_isWeightedRowHBV le_rfl hnn hnorm
    ((isWeightedRowHBV_zero_iff a).mpr hhbv) hup hint

/-- **Leindler's Theorem 5 (RBV partial-sum part, )**:
specialization of Theorem 12 at `β = 0` (`IsRowRBVMatrix`). -/
theorem norm_matrixTransform_sub_le_sum_of_isRowRBVMatrix {a : ℕ → ℕ → ℝ}
    (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a) (hnorm : IsNormalizedMatrix a)
    (hrbv : IsRowRBVMatrix a) (f : C(Circle2Pi, ℝ)) :
    ∃ C > 0, ∀ n : ℕ,
      ‖matrixTransform a n f - f‖ ≤
        C * (modulusOfContinuity f (Real.pi / ((n : ℝ) + 1)) +
          ∑ v ∈ Finset.Icc 1 n,
            ((v : ℝ)⁻¹ * modulusOfContinuity f (Real.pi / (v : ℝ))) * rowPartialSum a n v) :=
  norm_matrixTransform_sub_le_sum_of_isWeightedRowRBV le_rfl hlt hnn hnorm
    ((isWeightedRowRBV_zero_iff a).mpr hrbv) f

/-- **Leindler's Theorem 5 (RBV `a_{n,0} H(a_{n,0})` part, )**:
specialization of Theorem 13 at `β = 0` (`IsRowRBVMatrix`). -/
theorem norm_matrixTransform_sub_le_of_isRowRBVMatrix {a : ℕ → ℕ → ℝ}
    (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a) (hnorm : IsNormalizedMatrix a)
    (hrbv : IsRowRBVMatrix a) {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBound f H) (hint : IsMediateIntegralBound H) :
    ∃ C > 0, ∀ n : ℕ, ‖matrixTransform a n f - f‖ ≤ C * (a n 0 * H (a n 0)) :=
  norm_matrixTransform_sub_le_of_isWeightedRowRBV le_rfl hlt hnn hnorm
    ((isWeightedRowRBV_zero_iff a).mpr hrbv) hup hint

/-- **Chandra's Theorem 1** (, `\eqref{eq15}`):
for a nonnegative row-normalized matrix with nondecreasing rows,
`‖T_{n,A}(f) - f‖ = O(a_{n,n} H(a_{n,n}))`. -/
theorem norm_matrixTransform_sub_le_of_isNondecRowMatrix {a : ℕ → ℕ → ℝ}
    (hnn : IsNonnegMatrix a) (hnorm : IsNormalizedMatrix a)
    (hmono : IsNondecRowMatrix a) {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBound f H) (hint : IsMediateIntegralBound H) :
    ∃ C > 0, ∀ n : ℕ, ‖matrixTransform a n f - f‖ ≤ C * (a n n * H (a n n)) :=
  norm_matrixTransform_sub_le_of_isRowHBVMatrix hnn hnorm
    (isRowHBVMatrix_of_isNondecRowMatrix hnn hmono) hup hint

/-- **Chandra's Theorem 2 (Part 1, , `\eqref{eq16}`)**:
for a nonnegative row-normalized matrix with nondecreasing rows and `IsMediateUpperBound f H`,
`‖T_{n,A}(f) - f‖ = O(ω(π / n) + a_{n,n} H(π / n))` for `1 ≤ n`. -/
theorem norm_matrixTransform_sub_le_modulus_add_pi_div_of_isNondecRowMatrix {a : ℕ → ℕ → ℝ}
    (hnn : IsNonnegMatrix a) (hnorm : IsNormalizedMatrix a) (hmono : IsNondecRowMatrix a)
    {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ} (hup : IsMediateUpperBound f H) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ‖matrixTransform a n f - f‖ ≤
        C * (modulusOfContinuity f (Real.pi / (n : ℝ)) + a n n * H (Real.pi / (n : ℝ))) := by
  rw [isMediateUpperBound_def] at hup
  have hnn_entry := (isNonnegMatrix_def a).mp hnn
  have hnorm_row := (isNormalizedMatrix_def a).mp hnorm
  obtain ⟨K, hK, hhbv_bound⟩ :=
    (isWeightedRowHBV_def 0 a).mp
      ((isWeightedRowHBV_zero_iff a).mpr (isRowHBVMatrix_of_isNondecRowMatrix hnn hmono))
  obtain ⟨C₃, hC₃, hup_bound⟩ := (isMediateUpperBoundOn_def f H Real.pi).mp hup
  set M : ℝ := max (Real.pi ^ 2) (Real.pi ^ 2 * (1 + K) * C₃)
  refine ⟨(2 / Real.pi) * M, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  set c : ℝ := Real.pi / (n : ℝ)
  have hc_mem : c ∈ Set.Ioc 0 Real.pi :=
    ⟨div_pos Real.pi_pos hn_pos, div_le_self Real.pi_pos.le hn_ge_one⟩
  have hHc_nn : 0 ≤ H c := by
    have hnonneg : 0 ≤ ∫ t in c..Real.pi, modulusOfContinuity f t / t ^ 2 :=
      intervalIntegral.integral_nonneg hc_mem.2 fun s _ ↦
        div_nonneg (modulusOfContinuity_nonneg f s) (sq_nonneg s)
    nlinarith [hup_bound c hc_mem]
  have hrhs_nn : 0 ≤ ((2 / Real.pi) * M) * (modulusOfContinuity f c + a n n * H c) :=
    mul_nonneg (by positivity)
      (add_nonneg (modulusOfContinuity_nonneg f c) (mul_nonneg (hnn_entry n n) hHc_nn))
  refine (ContinuousMap.norm_le _ hrhs_nn).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  have h1 : ∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t| ≤
      Real.pi ^ 2 * modulusOfContinuity f c := by
    have hle : ∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t| ≤
        ∫ _ in (0 : ℝ)..c, modulusOfContinuity f c * (Real.pi * (n : ℝ)) := by
      refine intervalIntegral.integral_mono_on hc_mem.1.le
        (intervalIntegrable_abs_symDiff_mul_abs_matrixKernel a n f x
          ⟨le_rfl, Real.pi_pos.le⟩ ⟨hc_mem.1.le, hc_mem.2⟩)
        intervalIntegrable_const fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp only [symDiff_zero_right, abs_zero, zero_mul]
        exact mul_nonneg (modulusOfContinuity_nonneg f c) (by positivity)
      · have hker : |matrixKernel a n t| ≤ Real.pi * (n : ℝ) :=
          (abs_matrixKernel_le_pi_div_two_mul_succ (fun k _ ↦ hnn_entry n k)
            (hnorm_row n) ⟨ht_pos, ht.2.trans hc_mem.2⟩).trans (by nlinarith [Real.pi_pos])
        exact mul_le_mul
          ((abs_symDiff_le_modulusOfContinuity f x ht_pos.le).trans
            (modulusOfContinuity_mono f ht.2))
          hker (abs_nonneg _) (modulusOfContinuity_nonneg f c)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle.trans_eq (by dsimp only [c]; field_simp [hn_pos.ne']; ring)
  have h2 := tail_integral_bound_of_diag le_rfl hK hnn hhbv_bound le_rfl hup_bound n x hc_mem
  calc
    |matrixTransform a n f x - f x|
        ≤ (2 / Real.pi) * ((∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t|) +
            ∫ t in c..Real.pi, |symDiff f x t| * |matrixKernel a n t|) :=
          abs_matrixTransform_sub_apply_le_split (hnorm_row n) f x ⟨hc_mem.1.le, hc_mem.2⟩
    _ ≤ (2 / Real.pi) * (M * modulusOfContinuity f c + M * (a n n * H c)) := by
          have hm1 : Real.pi ^ 2 * modulusOfContinuity f c ≤ M * modulusOfContinuity f c :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (modulusOfContinuity_nonneg f c)
          have hm2 : (Real.pi ^ 2 * (1 + K) * C₃) * (a n n * H c) ≤ M * (a n n * H c) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (hnn_entry n n) hHc_nn)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((2 / Real.pi) * M) * (modulusOfContinuity f c + a n n * H c) := by ring

/-- **Chandra's Theorem 2 (Part 2, , `\eqref{eq17}`)**:
when in addition `IsMediateIntegralBound H` holds,
`‖T_{n,A}(f) - f‖ = O(a_{n,n} H(π / n))` for `1 ≤ n`. -/
theorem norm_matrixTransform_sub_le_pi_div_of_isNondecRowMatrix {a : ℕ → ℕ → ℝ}
    (hnn : IsNonnegMatrix a) (hnorm : IsNormalizedMatrix a) (hmono : IsNondecRowMatrix a)
    {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBound f H) (hint : IsMediateIntegralBound H) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ‖matrixTransform a n f - f‖ ≤ C * (a n n * H (Real.pi / (n : ℝ))) := by
  rw [isMediateUpperBound_def] at hup
  rw [isMediateIntegralBound_def] at hint
  have hnn_entry := (isNonnegMatrix_def a).mp hnn
  have hnorm_row := (isNormalizedMatrix_def a).mp hnorm
  obtain ⟨K, hK, hhbv_bound⟩ :=
    (isWeightedRowHBV_def 0 a).mp
      ((isWeightedRowHBV_zero_iff a).mpr (isRowHBVMatrix_of_isNondecRowMatrix hnn hmono))
  obtain ⟨C₃, hC₃, hup_bound⟩ := (isMediateUpperBoundOn_def f H Real.pi).mp hup
  have hH_nn := ((isMediateIntegralBoundOn_def H Real.pi).mp hint).1
  obtain ⟨C₄, hC₄, hlem7⟩ := integral_modulusOfContinuity_pi_div_le_on
    ⟨Real.pi_pos, le_rfl⟩ hup hint
  have hdiag := one_div_succ_le_mul_diag le_rfl hK hnn hnorm hhbv_bound
  set C := (2 / Real.pi) * (2 * Real.pi * C₄ * (K + 1) + Real.pi ^ 2 * (1 + K) * C₃)
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  set c : ℝ := Real.pi / (n : ℝ)
  have hc_mem : c ∈ Set.Ioc 0 Real.pi :=
    ⟨div_pos Real.pi_pos hn_pos, div_le_self Real.pi_pos.le hn_ge_one⟩
  have hrhs_nn : 0 ≤ C * (a n n * H c) :=
    mul_nonneg (by positivity) (mul_nonneg (hnn_entry n n) (hH_nn c hc_mem))
  refine (ContinuousMap.norm_le _ hrhs_nn).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  have h1 : ∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t| ≤
      (2 * Real.pi * C₄ * (K + 1)) * (a n n * H c) := by
    have hle : ∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t| ≤
        ∫ t in (0 : ℝ)..c, modulusOfContinuity f t * (Real.pi * (n : ℝ)) := by
      refine intervalIntegral.integral_mono_on hc_mem.1.le
        (intervalIntegrable_abs_symDiff_mul_abs_matrixKernel a n f x
          ⟨le_rfl, Real.pi_pos.le⟩ ⟨hc_mem.1.le, hc_mem.2⟩)
        ((intervalIntegrable_modulusOfContinuity f 0 c).mul_const
          (Real.pi * (n : ℝ))) fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [symDiff_zero_right]
      · have hker : |matrixKernel a n t| ≤ Real.pi * (n : ℝ) :=
          (abs_matrixKernel_le_pi_div_two_mul_succ (fun k _ ↦ hnn_entry n k)
            (hnorm_row n) ⟨ht_pos, ht.2.trans hc_mem.2⟩).trans (by nlinarith [Real.pi_pos])
        exact mul_le_mul (abs_symDiff_le_modulusOfContinuity f x ht_pos.le)
          hker (abs_nonneg _) (modulusOfContinuity_nonneg f t)
    have hmod_int := hlem7 n hn hc_mem.2
    have hn_inv : (n : ℝ)⁻¹ ≤ 2 * (K + 1) * a n n := by
      have hmul : (1 : ℝ) ≤ (2 * ((n : ℝ) + 1)⁻¹) * (n : ℝ) := by
        have hinv : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
        nlinarith
      have h2 : (n : ℝ)⁻¹ ≤ 2 * ((n : ℝ) + 1)⁻¹ := by
        rw [inv_eq_one_div, div_le_iff₀ hn_pos]
        exact hmul
      linarith [(hdiag n).2]
    have hinv_le : (n : ℝ)⁻¹ * H c ≤ 2 * (K + 1) * (a n n * H c) := by
      calc
        (n : ℝ)⁻¹ * H c ≤ (2 * (K + 1) * a n n) * H c :=
          mul_le_mul_of_nonneg_right hn_inv (hH_nn c hc_mem)
        _ = 2 * (K + 1) * (a n n * H c) := by ring
    calc
      ∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t|
          ≤ (∫ t in (0 : ℝ)..c, modulusOfContinuity f t) * (Real.pi * (n : ℝ)) := by
            simpa [intervalIntegral.integral_mul_const] using hle
      _ ≤ (C₄ * (((n : ℝ)⁻¹) ^ 2 * H c)) * (Real.pi * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hmod_int (by positivity)
      _ = (Real.pi * C₄) * ((n : ℝ)⁻¹ * H c) := by field_simp [hn_pos.ne']
      _ ≤ (Real.pi * C₄) * (2 * (K + 1) * (a n n * H c)) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (2 * Real.pi * C₄ * (K + 1)) * (a n n * H c) := by ring
  have h2 := tail_integral_bound_of_diag le_rfl hK hnn hhbv_bound le_rfl hup_bound n x hc_mem
  calc
    |matrixTransform a n f x - f x|
        ≤ (2 / Real.pi) * ((∫ t in (0 : ℝ)..c, |symDiff f x t| * |matrixKernel a n t|) +
            ∫ t in c..Real.pi, |symDiff f x t| * |matrixKernel a n t|) :=
          abs_matrixTransform_sub_apply_le_split (hnorm_row n) f x ⟨hc_mem.1.le, hc_mem.2⟩
    _ ≤ (2 / Real.pi) * ((2 * Real.pi * C₄ * (K + 1)) * (a n n * H c) +
          (Real.pi ^ 2 * (1 + K) * C₃) * (a n n * H c)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = C * (a n n * H c) := by dsimp only [C]; ring

/-- **Chandra's Theorem 3** (, `\eqref{eq19}`):
for a lower-triangular nonnegative row-normalized matrix with nonincreasing rows,
`‖T_{n,A}(f) - f‖ = O(ω(π / n) + ∑_{k=1}^n k⁻¹ ω(π / k) ∑_{r=0}^{k+1} a_{n,r})` for `1 ≤ n`. -/
theorem norm_matrixTransform_sub_le_sum_of_isNonincRowMatrix {a : ℕ → ℕ → ℝ}
    (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a) (hnorm : IsNormalizedMatrix a)
    (hmono : IsNonincRowMatrix a) (f : C(Circle2Pi, ℝ)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ‖matrixTransform a n f - f‖ ≤
        C * (modulusOfContinuity f (Real.pi / (n : ℝ)) +
          ∑ k ∈ Finset.Icc 1 n,
            ((k : ℝ)⁻¹ * modulusOfContinuity f (Real.pi / (k : ℝ))) *
              rowPartialSum a n (k + 1)) := by
  obtain ⟨C, hC, hbound⟩ := norm_matrixTransform_sub_le_sum_of_isRowRBVMatrix hlt hnn hnorm
    (isRowRBVMatrix_of_isNonincRowMatrix hlt hnn hmono) f
  refine ⟨C, hC, fun n hn ↦ (hbound n).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine add_le_add
    (modulusOfContinuity_mono f
      (div_le_div_of_nonneg_left Real.pi_pos.le hn_pos (by linarith)))
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (rowPartialSum_mono hnn n (Nat.le_succ k))
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) (modulusOfContinuity_nonneg f _)))

/-- **Chandra's Theorem 4** (, `\eqref{eq20}`):
for a lower-triangular nonnegative row-normalized matrix with nonincreasing rows,
`‖T_{n,A}(f) - f‖ = O(a_{n,0} H(a_{n,0}))`. -/
theorem norm_matrixTransform_sub_le_of_isNonincRowMatrix {a : ℕ → ℕ → ℝ}
    (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a) (hnorm : IsNormalizedMatrix a)
    (hmono : IsNonincRowMatrix a) {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsMediateUpperBound f H) (hint : IsMediateIntegralBound H) :
    ∃ C > 0, ∀ n : ℕ, ‖matrixTransform a n f - f‖ ≤ C * (a n 0 * H (a n 0)) :=
  norm_matrixTransform_sub_le_of_isRowRBVMatrix hlt hnn hnorm
    (isRowRBVMatrix_of_isNonincRowMatrix hlt hnn hmono) hup hint

end Papers.arxiv_2202_00148
