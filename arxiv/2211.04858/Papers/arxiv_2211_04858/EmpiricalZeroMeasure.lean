module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Papers.arxiv_2211_04858.RecurrenceCoeffs
public import Papers.arxiv_2211_04858.TypeIIZeros
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Measure.ResolventTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NNRR Asymptotics, Scaled Empirical Zero Measures, and Stieltjes Transform

Formalizes the empirical-measure and recurrence-coefficient preliminaries of Section 3.4.2
(*Asymptotic zero distribution and largest zero*, lines 644–677) of Van Assche and Wolfs,
*"Multiple orthogonal polynomials associated with the exponential integral"* (`arXiv:2211.04858`),
proved under standard Lean axioms:

1. **NNRR asymptotics (line 644)**: establishes `nnrrA = O(N^2)`, `nnrrB = O(N^2)`,
   `nnrrC = O(N)`, and `nnrrD = O(N)` along any multi-index sequence with `N k = n₁ k + n₂ k → ∞`,
   using `nnrrA_eq_partial_fraction` to cancel the leading `N^2` terms in `c` and `d`.
2. **Empirical zero measure (lines 668–677)**: defines `scaledTypeIIZero`,
   `typeIIEmpiricalMeasure`, and `typeIIEmpiricalProbMeasure`, proves eventual support in
   `[0, 4 + ε]` and `[0, 5]` as well as tightness, and establishes the exact Stieltjes
   log-derivative identity `resolventTransform_typeIIEmpiricalMeasure`.

## Main declarations

* `nnrrA_isBigO`, `nnrrB_isBigO`, `nnrrC_isBigO`, `nnrrD_isBigO`.
* `scaledTypeIIZero`, `typeIIEmpiricalMeasure`, `typeIIEmpiricalProbMeasure`.
* `scaledTypeIIZero_mem_Icc_uniform`, `eventually_scaledTypeIIZero_mem_Icc`,
  `eventually_typeIIEmpiricalMeasure_compl_Icc_eq_zero`,
  `eventually_typeIIEmpiricalMeasure_Icc_zero_five_compl_eq_zero`,
  `isTightMeasureSet_range_typeIIEmpiricalMeasure`, `resolventTransform_typeIIEmpiricalMeasure`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 3.4.2 (line 644): `nnrrA_isBigO`, `nnrrB_isBigO`, `nnrrC_isBigO`, `nnrrD_isBigO`.
  - Section 3.4.2 (lines 668–677): `scaledTypeIIZero`, `typeIIEmpiricalMeasure`,
    `typeIIEmpiricalProbMeasure`, `resolventTransform_typeIIEmpiricalMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Asymptotics Complex Filter Finset MeasureTheory Polynomial Set
open scoped ENNReal Topology

/-! ### 1. Nearest-Neighbor Recurrence Coefficient Asymptotics (Line 644) -/

section NNRRAsymptotics

private lemma eventually_N_cast_ge (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop) (M : ℝ) :
    ∀ᶠ k in atTop, M ≤ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) :=
  (tendsto_natCast_atTop_atTop.comp hN) (eventually_ge_atTop M)

private lemma isBigO_of_eventually_abs_le {f g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k)
    (h : ∃ C : ℝ, ∀ᶠ k in atTop, |f k| ≤ C * g k) : f =O[atTop] g := by
  obtain ⟨C, hC⟩ := h
  refine IsBigO.of_bound C ?_
  filter_upwards [hC] with k hk
  simpa [Real.norm_eq_abs, abs_of_nonneg (hg k)] using hk

private lemma abs_add_shift_le {x y N : ℝ} (hx0 : 0 ≤ x) (hxN : x ≤ N) (hy : |y| ≤ N) :
    |x + y| ≤ 2 * N :=
  (abs_add_le x y).trans (by rw [abs_of_nonneg hx0]; linarith)

private lemma abs_add_two_shift_le {x a b N : ℝ} (hx0 : 0 ≤ x) (hxN : x ≤ N)
    (hab : |a| + |b| ≤ N) : |x + a + b| ≤ 2 * N :=
  (abs_add_le (x + a) b).trans <|
    (add_le_add (abs_add_le x a) le_rfl).trans (by rw [abs_of_nonneg hx0]; linarith)

/-- Nearest-neighbor recurrence coefficient `a_{n₁, n₂}` satisfies `a_{n₁, n₂} = O(N^2)` as
`N = n₁ + n₂ → ∞`. -/
theorem nnrrA_isBigO (α ν : ℝ) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop) :
    (fun k ↦ nnrrA α ν (nSeq k).1 (nSeq k).2) =O[atTop]
      (fun k ↦ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) ^ 2) := by
  refine isBigO_of_eventually_abs_le (fun _ ↦ sq_nonneg _) ⟨8, ?_⟩
  filter_upwards [eventually_N_cast_ge nSeq hN (max 1 (2 * |α| + 2 * |ν| + 2))] with k hk
  set n := (nSeq k).1; set m := (nSeq k).2; set N : ℝ := ((n + m : ℕ) : ℝ)
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hk
  have hNa : 2 * |α| + 2 * |ν| + 2 ≤ N := le_trans (le_max_right _ _) hk
  have hnm : N ≤ ((n + 2 * m : ℕ) : ℝ) := by
    dsimp only [N]; exact_mod_cast (by omega : n + m ≤ n + 2 * m)
  have hden_ge : N / 2 ≤ ((n + 2 * m : ℕ) : ℝ) + α + ν := by
    linarith [neg_abs_le α, neg_abs_le ν]
  have hden_pos : 0 < ((n + 2 * m : ℕ) : ℝ) + α + ν := by linarith
  have ha1 : |N + α| ≤ 2 * N :=
    abs_add_shift_le (by linarith) le_rfl (by linarith [abs_nonneg ν])
  have ha2 : |N + α + ν| ≤ 2 * N := abs_add_two_shift_le (by linarith) le_rfl (by linarith)
  rw [nnrrA_def, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ N)]
  calc N * |N + α| * |N + α + ν| ≤ N * (2 * N) * (2 * N) := by gcongr
    _ = 8 * N ^ 2 * (N / 2) := by ring
    _ ≤ 8 * N ^ 2 * (((n + 2 * m : ℕ) : ℝ) + α + ν) := by gcongr

/-- Nearest-neighbor recurrence coefficient `b_{n₁, n₂}` satisfies `b_{n₁, n₂} = O(N^2)` as
`N = n₁ + n₂ → ∞`. -/
theorem nnrrB_isBigO (α ν : ℝ) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop) :
    (fun k ↦ nnrrB α ν (nSeq k).1 (nSeq k).2) =O[atTop]
      (fun k ↦ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) ^ 2) := by
  refine isBigO_of_eventually_abs_le (fun _ ↦ sq_nonneg _) ⟨256, ?_⟩
  filter_upwards [eventually_N_cast_ge nSeq hN (max 2 (2 * |α| + 2 * |ν| + 4))] with k hk
  set n := (nSeq k).1; set m := (nSeq k).2; set N : ℝ := ((n + m : ℕ) : ℝ)
  set D : ℝ := ((n + 2 * m : ℕ) : ℝ) + α + ν
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hk
  have hNa : 2 * |α| + 2 * |ν| + 4 ≤ N := le_trans (le_max_right _ _) hk
  have hnm : N ≤ ((n + 2 * m : ℕ) : ℝ) := by
    dsimp only [N]; exact_mod_cast (by omega : n + m ≤ n + 2 * m)
  have hm_le : (m : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast (by omega : m ≤ n + m)
  have hD_ge : N / 2 + 1 ≤ D := by linarith [neg_abs_le α, neg_abs_le ν]
  have hDm1_pos : 0 < D - 1 := by linarith
  have hD_pos : 0 < D := by linarith
  have hDp1_pos : 0 < D + 1 := by linarith
  have hden_ge : (N / 2) ^ 4 ≤ (D - 1) * D ^ 2 * (D + 1) := by
    have h1 : N / 2 ≤ D - 1 := by linarith
    have h2 : N / 2 ≤ D := by linarith
    have h3 : N / 2 ≤ D + 1 := by linarith
    have hsq : (N / 2) ^ 2 ≤ D ^ 2 := by nlinarith
    have h1nn : 0 ≤ D - 1 := hDm1_pos.le
    have hsqnn : 0 ≤ D ^ 2 := sq_nonneg _
    calc (N / 2) ^ 4 = (N / 2) * (N / 2) ^ 2 * (N / 2) := by ring
      _ ≤ (D - 1) * D ^ 2 * (D + 1) := by gcongr
  have hden_pos : 0 < (D - 1) * D ^ 2 * (D + 1) := by positivity
  have hb1 : |N + α| ≤ 2 * N :=
    abs_add_shift_le (by linarith) le_rfl (by linarith [abs_nonneg ν])
  have hb2 : |N + α + ν| ≤ 2 * N := abs_add_two_shift_le (by linarith) le_rfl (by linarith)
  have hb3 : |(m : ℝ) + ν| ≤ 2 * N :=
    abs_add_shift_le (Nat.cast_nonneg _) hm_le (by linarith [abs_nonneg α])
  have hb4 : |(m : ℝ) + α + ν| ≤ 2 * N :=
    abs_add_two_shift_le (Nat.cast_nonneg _) hm_le (by linarith)
  rw [nnrrB_def, abs_div, abs_neg, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ N),
    abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (m : ℝ))]
  calc N * |N + α| * |N + α + ν| * (m : ℝ) * |(m : ℝ) + ν| * |(m : ℝ) + α + ν|
      ≤ N * (2 * N) * (2 * N) * N * (2 * N) * (2 * N) := by gcongr
    _ = 256 * N ^ 2 * (N / 2) ^ 4 := by ring
    _ ≤ 256 * N ^ 2 * ((D - 1) * D ^ 2 * (D + 1)) := by gcongr

/-- Nearest-neighbor recurrence coefficient `c_{n₁, n₂}` satisfies `c_{n₁, n₂} = O(N)` as
`N = n₁ + n₂ → ∞`. -/
theorem nnrrC_isBigO (α ν : ℝ) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop) :
    (fun k ↦ nnrrC α ν (nSeq k).1 (nSeq k).2) =O[atTop]
      (fun k ↦ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) := by
  refine isBigO_of_eventually_abs_le (fun _ ↦ Nat.cast_nonneg _) ⟨19, ?_⟩
  filter_upwards [eventually_N_cast_ge nSeq hN (max 1 (2 * |α| + 2 * |ν| + 2))] with k hk
  set n := (nSeq k).1; set m := (nSeq k).2; set N : ℝ := ((n + m : ℕ) : ℝ)
  set D : ℝ := ((n + 2 * m : ℕ) : ℝ) + α + ν
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hk
  have hNa : 2 * |α| + 2 * |ν| + 2 ≤ N := le_trans (le_max_right _ _) hk
  have hnm : N ≤ ((n + 2 * m : ℕ) : ℝ) := by
    dsimp only [N]; exact_mod_cast (by omega : n + m ≤ n + 2 * m)
  have hm_le : (m : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast (by omega : m ≤ n + m)
  have hn_le : (n : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast (by omega : n ≤ n + m)
  have hD_ge : N / 2 ≤ D := by linarith [neg_abs_le α, neg_abs_le ν]
  have hD_pos : 0 < D := by linarith
  have hDp1_eq : (((n + 1 + 2 * m : ℕ) : ℝ) + α + ν) = D + 1 := by
    dsimp only [D]; push_cast; ring
  have hDp1_pos : 0 < D + 1 := by linarith
  rw [nnrrC_def, nnrrA_eq_partial_fraction α ν (n + 1) m (hDp1_eq ▸ hDp1_pos.ne'),
    nnrrA_eq_partial_fraction α ν n m hD_pos.ne', hDp1_eq]
  have hdecomp :
      (((n + 1 + m : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + α) +
          ((n + 1 + m : ℕ) : ℝ) * (m : ℝ) * ((m : ℝ) + ν) / (D + 1)) -
        (N * ((n : ℝ) + α) + N * (m : ℝ) * ((m : ℝ) + ν) / D) =
      (N + (n : ℝ) + α + 1) +
        ((m : ℝ) * ((m : ℝ) + ν) * ((m : ℝ) + α + ν)) / (D * (D + 1)) := by
    have hD_sub : D - N = (m : ℝ) + α + ν := by dsimp only [D, N]; push_cast; ring
    have hN1_eq : ((n + 1 + m : ℕ) : ℝ) = N + 1 := by dsimp only [N]; push_cast; ring
    have hn1_eq : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hN1_eq, hn1_eq]; field_simp [hD_pos.ne', hDp1_pos.ne']
    linear_combination (m : ℝ) * ((m : ℝ) + ν) * hD_sub
  rw [hdecomp]
  have hp1 : |N + (n : ℝ) + α + 1| ≤ 3 * N := by
    calc |N + (n : ℝ) + α + 1| ≤ |N + (n : ℝ) + α| + 1 := by simpa using abs_add_le _ (1 : ℝ)
      _ ≤ |N + (n : ℝ)| + |α| + 1 := add_le_add (abs_add_le _ _) le_rfl
      _ = N + (n : ℝ) + |α| + 1 := by rw [abs_of_nonneg (by positivity)]
      _ ≤ 3 * N := by linarith [abs_nonneg ν]
  have hden_pos : 0 < D * (D + 1) := by positivity
  have hden_ge : (N / 2) ^ 2 ≤ D * (D + 1) := by nlinarith
  have hb1 : |(m : ℝ) + ν| ≤ 2 * N :=
    abs_add_shift_le (Nat.cast_nonneg _) hm_le (by linarith [abs_nonneg α])
  have hb2 : |(m : ℝ) + α + ν| ≤ 2 * N :=
    abs_add_two_shift_le (Nat.cast_nonneg _) hm_le (by linarith)
  have hp2 : |(m : ℝ) * ((m : ℝ) + ν) * ((m : ℝ) + α + ν)| / (D * (D + 1)) ≤ 16 * N := by
    rw [div_le_iff₀ hden_pos, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (m : ℝ) * |(m : ℝ) + ν| * |(m : ℝ) + α + ν| ≤ N * (2 * N) * (2 * N) := by gcongr
      _ = 16 * N * (N / 2) ^ 2 := by ring
      _ ≤ 16 * N * (D * (D + 1)) := by gcongr
  calc |N + (n : ℝ) + α + 1 + (m : ℝ) * ((m : ℝ) + ν) * ((m : ℝ) + α + ν) / (D * (D + 1))|
      ≤ |N + (n : ℝ) + α + 1| +
          |(m : ℝ) * ((m : ℝ) + ν) * ((m : ℝ) + α + ν)| / (D * (D + 1)) := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_div, abs_of_pos hden_pos]
    _ ≤ 3 * N + 16 * N := add_le_add hp1 hp2
    _ = 19 * N := by ring

/-- Nearest-neighbor recurrence coefficient `d_{n₁, n₂}` satisfies `d_{n₁, n₂} = O(N)` as
`N = n₁ + n₂ → ∞`. -/
theorem nnrrD_isBigO (α ν : ℝ) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop) :
    (fun k ↦ nnrrD α ν (nSeq k).1 (nSeq k).2) =O[atTop]
      (fun k ↦ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) := by
  refine isBigO_of_eventually_abs_le (fun _ ↦ Nat.cast_nonneg _) ⟨218, ?_⟩
  filter_upwards [eventually_N_cast_ge nSeq hN (max 2 (2 * |α| + 2 * |ν| + 2))] with k hk
  set n := (nSeq k).1; set m := (nSeq k).2; set N : ℝ := ((n + m : ℕ) : ℝ)
  set D : ℝ := ((n + 2 * m : ℕ) : ℝ) + α + ν
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hk
  have hNa : 2 * |α| + 2 * |ν| + 2 ≤ N := le_trans (le_max_right _ _) hk
  have hnm : N ≤ ((n + 2 * m : ℕ) : ℝ) := by
    dsimp only [N]; exact_mod_cast (by omega : n + m ≤ n + 2 * m)
  have hm_le : (m : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast (by omega : m ≤ n + m)
  have hn_le : (n : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast (by omega : n ≤ n + m)
  have hD_ge : N / 2 ≤ D := by linarith [neg_abs_le α, neg_abs_le ν]
  have hD_pos : 0 < D := by linarith
  have hDp2_eq : (((n + 2 * (m + 1) : ℕ) : ℝ) + α + ν) = D + 2 := by
    dsimp only [D]; push_cast; ring
  have hDp2_pos : 0 < D + 2 := by linarith
  rw [nnrrD_def, nnrrA_eq_partial_fraction α ν n (m + 1) (hDp2_eq ▸ hDp2_pos.ne'),
    nnrrA_eq_partial_fraction α ν n m hD_pos.ne', hDp2_eq]
  have hnum_id :
      ((n + (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + ν) * D -
        N * (m : ℝ) * ((m : ℝ) + ν) * (D + 2) =
      ((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * D + N * (2 * (m : ℝ) + ν + 1) * D -
        2 * N * (m : ℝ) * ((m : ℝ) + ν) := by
    have h1 : ((n + (m + 1) : ℕ) : ℝ) = N + 1 := by dsimp only [N]; push_cast; ring
    have h2 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [h1, h2]; ring
  have hdecomp :
      (((n + (m + 1) : ℕ) : ℝ) * ((n : ℝ) + α) +
          ((n + (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + ν) / (D + 2)) -
        (N * ((n : ℝ) + α) + N * (m : ℝ) * ((m : ℝ) + ν) / D) =
      ((n : ℝ) + α) +
        (((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * D + N * (2 * (m : ℝ) + ν + 1) * D -
          2 * N * (m : ℝ) * ((m : ℝ) + ν)) / (D * (D + 2)) := by
    have h1 : ((n + (m + 1) : ℕ) : ℝ) = N + 1 := by dsimp only [N]; push_cast; ring
    rw [← hnum_id, h1]; field_simp [hD_pos.ne', hDp2_pos.ne']; ring
  rw [hdecomp]
  have hp1 : |(n : ℝ) + α| ≤ 2 * N :=
    abs_add_shift_le (Nat.cast_nonneg _) hn_le (by linarith [abs_nonneg ν])
  have hD_le : D ≤ 3 * N := by
    have hm2 : ((n + 2 * m : ℕ) : ℝ) ≤ 2 * N := by
      calc ((n + 2 * m : ℕ) : ℝ) ≤ ((2 * (n + m) : ℕ) : ℝ) := by exact_mod_cast (by omega)
        _ = 2 * N := by dsimp only [N]; push_cast; ring
    dsimp only [D]; linarith [le_abs_self α, le_abs_self ν]
  have hm1 : (m : ℝ) + 1 ≤ 2 * N := by linarith
  have hm1v : |(m : ℝ) + 1 + ν| ≤ 3 * N :=
    (abs_add_le ((m : ℝ) + 1) ν).trans (by
      rw [abs_of_nonneg (by positivity)]; linarith [abs_nonneg α, abs_nonneg ν])
  have h2mv : |2 * (m : ℝ) + ν + 1| ≤ 3 * N := by
    calc |2 * (m : ℝ) + ν + 1| = |(2 * (m : ℝ) + 1) + ν| := by ring_nf
      _ ≤ |2 * (m : ℝ) + 1| + |ν| := abs_add_le _ _
      _ = 2 * (m : ℝ) + 1 + |ν| := by rw [abs_of_nonneg (by positivity)]
      _ ≤ 3 * N := by linarith [abs_nonneg α, abs_nonneg ν]
  have hmv : |(m : ℝ) + ν| ≤ 2 * N :=
    abs_add_shift_le (Nat.cast_nonneg _) hm_le (by linarith [abs_nonneg α])
  have hden_pos : 0 < D * (D + 2) := by positivity
  have hden_ge : (N / 2) ^ 2 ≤ D * (D + 2) := by nlinarith
  have hnum_le :
      |((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * D + N * (2 * (m : ℝ) + ν + 1) * D -
        2 * N * (m : ℝ) * ((m : ℝ) + ν)| ≤ 54 * N ^ 3 := by
    calc _ ≤ |((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * D + N * (2 * (m : ℝ) + ν + 1) * D| +
          |2 * N * (m : ℝ) * ((m : ℝ) + ν)| := abs_sub _ _
      _ ≤ |((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * D| + |N * (2 * (m : ℝ) + ν + 1) * D| +
          |2 * N * (m : ℝ) * ((m : ℝ) + ν)| := add_le_add (abs_add_le _ _) le_rfl
      _ = ((m : ℝ) + 1) * |(m : ℝ) + 1 + ν| * D + N * |2 * (m : ℝ) + ν + 1| * D +
          2 * N * (m : ℝ) * |(m : ℝ) + ν| := by
        simp only [abs_mul, abs_of_pos hD_pos, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1),
          abs_of_nonneg (by positivity : 0 ≤ N), abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (m : ℝ)),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 * N) * (3 * N) * (3 * N) + N * (3 * N) * (3 * N) + 2 * N * N * (2 * N) := by gcongr
      _ ≤ 54 * N ^ 3 := by nlinarith [pow_nonneg (by linarith : 0 ≤ N) 3]
  have hp2 :
      |((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * D + N * (2 * (m : ℝ) + ν + 1) * D -
        2 * N * (m : ℝ) * ((m : ℝ) + ν)| / (D * (D + 2)) ≤ 216 * N := by
    rw [div_le_iff₀ hden_pos]
    calc _ ≤ 54 * N ^ 3 := hnum_le
      _ = 216 * N * (N / 2) ^ 2 := by ring
      _ ≤ 216 * N * (D * (D + 2)) := by gcongr
  calc |(n : ℝ) + α + (((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * D + N * (2 * (m : ℝ) + ν + 1) * D -
          2 * N * (m : ℝ) * ((m : ℝ) + ν)) / (D * (D + 2))|
      ≤ |(n : ℝ) + α| +
          |((m : ℝ) + 1) * ((m : ℝ) + 1 + ν) * D + N * (2 * (m : ℝ) + ν + 1) * D -
            2 * N * (m : ℝ) * ((m : ℝ) + ν)| / (D * (D + 2)) := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_div, abs_of_pos hden_pos]
    _ ≤ 2 * N + 216 * N := add_le_add hp1 hp2
    _ = 218 * N := by ring

end NNRRAsymptotics

/-! ### 2. Empirical Zero Measure and Stieltjes Transform (Lines 668–677) -/

section EmpiricalMeasure

/-- Scaled `j`-th zero `x_{j, \vec{n}} = p_{j, \vec{n}} / (n₁ + n₂)` of `P_{n₁, n₂}`. -/
def scaledTypeIIZero (α ν : ℝ) (n₁ n₂ : ℕ) (j : Fin (n₁ + n₂)) : ℝ :=
  typeIIZero α ν n₁ n₂ j / ((n₁ + n₂ : ℕ) : ℝ)

/-- Definitional expansion of `scaledTypeIIZero`. -/
theorem scaledTypeIIZero_def (α ν : ℝ) (n₁ n₂ : ℕ) (j : Fin (n₁ + n₂)) :
    scaledTypeIIZero α ν n₁ n₂ j = typeIIZero α ν n₁ n₂ j / ((n₁ + n₂ : ℕ) : ℝ) := by
  rfl

/-- Empirical zero distribution `μ_{n₁, n₂} = (n₁ + n₂)⁻¹ ∑_j δ_{x_{j, \vec{n}}}` of the scaled
type II zeros (defaulting to `δ_0` when `n₁ + n₂ = 0`). -/
def typeIIEmpiricalMeasure (α ν : ℝ) (n₁ n₂ : ℕ) : Measure ℝ :=
  if 1 ≤ n₁ + n₂ then
    (((n₁ + n₂ : ℕ) : ℝ≥0∞)⁻¹) •
      ∑ j : Fin (n₁ + n₂), Measure.dirac (scaledTypeIIZero α ν n₁ n₂ j)
  else Measure.dirac 0

/-- Definitional expansion of `typeIIEmpiricalMeasure`. -/
theorem typeIIEmpiricalMeasure_def (α ν : ℝ) (n₁ n₂ : ℕ) :
    typeIIEmpiricalMeasure α ν n₁ n₂ =
      if 1 ≤ n₁ + n₂ then
        (((n₁ + n₂ : ℕ) : ℝ≥0∞)⁻¹) •
          ∑ j : Fin (n₁ + n₂), Measure.dirac (scaledTypeIIZero α ν n₁ n₂ j)
      else Measure.dirac 0 := by
  rfl

/-- `typeIIEmpiricalMeasure α ν n₁ n₂` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_typeIIEmpiricalMeasure (α ν : ℝ) (n₁ n₂ : ℕ) :
    IsProbabilityMeasure (typeIIEmpiricalMeasure α ν n₁ n₂) := by
  constructor
  rw [typeIIEmpiricalMeasure_def]
  split_ifs with hN
  · have hne0 : (((n₁ + n₂ : ℕ) : ℝ≥0∞) ≠ 0) := Nat.cast_ne_zero.mpr (by omega)
    have hnetop : (((n₁ + n₂ : ℕ) : ℝ≥0∞) ≠ ⊤) := ENNReal.natCast_ne_top _
    rw [smul_apply, smul_eq_mul, ← Measure.sum_fintype,
      Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact ENNReal.inv_mul_cancel hne0 hnetop
  · simp

/-- `typeIIEmpiricalMeasure α ν n₁ n₂` packaged as a `ProbabilityMeasure ℝ`. -/
def typeIIEmpiricalProbMeasure (α ν : ℝ) (n₁ n₂ : ℕ) : ProbabilityMeasure ℝ :=
  ⟨typeIIEmpiricalMeasure α ν n₁ n₂, inferInstance⟩

/-- Definitional expansion of `typeIIEmpiricalProbMeasure`. -/
theorem typeIIEmpiricalProbMeasure_def (α ν : ℝ) (n₁ n₂ : ℕ) :
    typeIIEmpiricalProbMeasure α ν n₁ n₂ =
      ⟨typeIIEmpiricalMeasure α ν n₁ n₂, inferInstance⟩ := by
  rfl

/-- Coercion of `typeIIEmpiricalProbMeasure` to `Measure ℝ`. -/
@[simp]
theorem coe_typeIIEmpiricalProbMeasure (α ν : ℝ) (n₁ n₂ : ℕ) :
    (typeIIEmpiricalProbMeasure α ν n₁ n₂ : Measure ℝ) = typeIIEmpiricalMeasure α ν n₁ n₂ := by
  rfl

/-- Uniform compact interval bound: every scaled zero lies in `[0, 4 + max 0 (2 * α + 2)]`. -/
theorem scaledTypeIIZero_mem_Icc_uniform {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n₁ n₂ : ℕ} (hN : 1 ≤ n₁ + n₂) (j : Fin (n₁ + n₂)) :
    scaledTypeIIZero α ν n₁ n₂ j ∈ Set.Icc (0 : ℝ) (4 + max 0 (2 * α + 2)) := by
  have hNpos : (0 : ℝ) < ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast hN
  rw [scaledTypeIIZero_def, Set.mem_Icc]
  refine ⟨div_nonneg (typeIIZero_pos hα hαν n₁ n₂ j).le hNpos.le, ?_⟩
  rw [div_le_iff₀ hNpos]
  have hle := typeIIZero_le hα hαν hN j
  have hmax : 2 * α + 2 ≤ max 0 (2 * α + 2) * ((n₁ + n₂ : ℕ) : ℝ) :=
    (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) hN1)
  linarith

/-- For any `ε > 0`, eventually all scaled type II zeros lie in `[0, 4 + ε]` when
`N k = (nSeq k).1 + (nSeq k).2 → ∞`. -/
theorem eventually_scaledTypeIIZero_mem_Icc {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (nSeq : ℕ → ℕ × ℕ) (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ j : Fin ((nSeq k).1 + (nSeq k).2),
      scaledTypeIIZero α ν (nSeq k).1 (nSeq k).2 j ∈ Set.Icc (0 : ℝ) (4 + ε) := by
  let u : ℕ → ℝ := fun k ↦
    let N := (nSeq k).1 + (nSeq k).2
    if h : 1 ≤ N then typeIIZero α ν (nSeq k).1 (nSeq k).2 ⟨N - 1, by omega⟩ / (N : ℝ) else 0
  have hlimsup : Filter.limsup u atTop ≤ 4 :=
    tendsto_limsup_largest_typeIIZero_div_le hα hαν nSeq hN
  have hbdd : IsBoundedUnder (· ≤ ·) atTop u := by
    refine ⟨4 + max 0 (2 * α + 2), eventually_map.mpr (Eventually.of_forall fun k ↦ ?_)⟩
    dsimp only [u]; split_ifs with hk
    · exact (scaledTypeIIZero_mem_Icc_uniform hα hαν hk _).2
    · linarith [le_max_left (0 : ℝ) (2 * α + 2)]
  have hult : ∀ᶠ k in atTop, u k < 4 + ε :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hlimsup (by linarith)) hbdd
  have hk1 : ∀ᶠ k in atTop, 1 ≤ (nSeq k).1 + (nSeq k).2 := hN (eventually_ge_atTop 1)
  filter_upwards [hk1, hult] with k hN1 huk j
  have hNpos : (0 : ℝ) < (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) := by exact_mod_cast hN1
  refine ⟨div_nonneg (typeIIZero_pos hα hαν _ _ j).le hNpos.le, ?_⟩
  have hj_le : j ≤ ⟨(nSeq k).1 + (nSeq k).2 - 1, by omega⟩ :=
    Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt j.isLt)
  have hmono := (strictMono_typeIIZero hα hαν (nSeq k).1 (nSeq k).2).monotone hj_le
  have htop_lt : typeIIZero α ν (nSeq k).1 (nSeq k).2 ⟨(nSeq k).1 + (nSeq k).2 - 1, by omega⟩ /
      (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) < 4 + ε := by simpa [u, hN1] using huk
  exact (div_le_div_of_nonneg_right hmono hNpos.le).trans htop_lt.le

/-- For any `ε > 0`, eventually `typeIIEmpiricalMeasure α ν (nSeq k).1 (nSeq k).2` is supported on
`[0, 4 + ε]`. -/
theorem eventually_typeIIEmpiricalMeasure_compl_Icc_eq_zero {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      typeIIEmpiricalMeasure α ν (nSeq k).1 (nSeq k).2 (Set.Icc (0 : ℝ) (4 + ε))ᶜ = 0 := by
  have hk1 : ∀ᶠ k in atTop, 1 ≤ (nSeq k).1 + (nSeq k).2 := hN (eventually_ge_atTop 1)
  filter_upwards [hk1, eventually_scaledTypeIIZero_mem_Icc hα hαν nSeq hN hε] with k hN1 hmem
  rw [typeIIEmpiricalMeasure_def, ite_eq_left_iff.mpr (fun h ↦ absurd hN1 h), smul_apply,
    smul_eq_mul, ← Measure.sum_fintype, Measure.sum_apply _ measurableSet_Icc.compl, tsum_fintype]
  have hsum0 : ∑ j : Fin ((nSeq k).1 + (nSeq k).2),
      Measure.dirac (scaledTypeIIZero α ν (nSeq k).1 (nSeq k).2 j)
        (Set.Icc (0 : ℝ) (4 + ε))ᶜ = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; simp [hmem j]
  rw [hsum0, mul_zero]

/-- Eventually `typeIIEmpiricalMeasure α ν (nSeq k).1 (nSeq k).2` assigns zero mass outside
`[0, 5]`. -/
theorem eventually_typeIIEmpiricalMeasure_Icc_zero_five_compl_eq_zero {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop) :
    ∀ᶠ k in atTop,
      typeIIEmpiricalMeasure α ν (nSeq k).1 (nSeq k).2 (Set.Icc (0 : ℝ) 5)ᶜ = 0 := by
  simpa [show (4 + 1 : ℝ) = 5 by norm_num] using
    eventually_typeIIEmpiricalMeasure_compl_Icc_eq_zero hα hαν nSeq hN one_pos

/-- The family of all empirical zero measures `{typeIIEmpiricalMeasure α ν (nSeq k).1 (nSeq k).2}`
is tight on `ℝ`. -/
theorem isTightMeasureSet_range_typeIIEmpiricalMeasure {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (nSeq : ℕ → ℕ × ℕ) :
    IsTightMeasureSet (Set.range fun k ↦ typeIIEmpiricalMeasure α ν (nSeq k).1 (nSeq k).2) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  refine ⟨Set.Icc (0 : ℝ) (4 + max 0 (2 * α + 2)), isCompact_Icc, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [typeIIEmpiricalMeasure_def]
  split_ifs with hk
  · rw [smul_apply, smul_eq_mul, ← Measure.sum_fintype,
      Measure.sum_apply _ measurableSet_Icc.compl, tsum_fintype]
    have hsum0 : ∑ j : Fin ((nSeq k).1 + (nSeq k).2),
        Measure.dirac (scaledTypeIIZero α ν (nSeq k).1 (nSeq k).2 j)
          (Set.Icc (0 : ℝ) (4 + max 0 (2 * α + 2)))ᶜ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
        simp [scaledTypeIIZero_mem_Icc_uniform hα hαν hk j]
    rw [hsum0, mul_zero]; exact zero_le
  · have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (4 + max 0 (2 * α + 2)) :=
      ⟨le_rfl, by linarith [le_max_left (0 : ℝ) (2 * α + 2)]⟩
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; simp [h0mem]

private lemma integral_finset_sum_dirac {ι : Type*} (s : Finset ι) (x : ι → ℝ) (f : ℝ → ℂ) :
    ∫ y, f y ∂(∑ j ∈ s, Measure.dirac (x j)) = ∑ j ∈ s, f (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf1 : Integrable f (Measure.dirac (x a)) := integrable_dirac (by norm_num)
    have hf2 : Integrable f (∑ j ∈ s, Measure.dirac (x j)) := by
      clear ih ha
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact (integrable_dirac (by norm_num)).add_measure iht
    rw [Finset.sum_insert ha, integral_add_measure hf1 hf2, integral_dirac, ih,
      Finset.sum_insert ha]

private lemma hasDerivAt_finset_prod_linear {ι : Type*} (s : Finset ι) (a : ι → ℂ) (z : ℂ)
    (hz : ∀ j ∈ s, z - a j ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ ∏ j ∈ s, (w - a j))
      ((∏ j ∈ s, (z - a j)) * ∑ j ∈ s, (z - a j)⁻¹) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const z (1 : ℂ)
  | @insert i s hi ih =>
    have hzi : z - a i ≠ 0 := hz i (Finset.mem_insert_self i s)
    have h1 : HasDerivAt (fun w : ℂ ↦ w - a i) 1 z := by
      simpa using (hasDerivAt_id z).sub_const (a i)
    have hprod := h1.mul (ih fun j hj ↦ hz j (Finset.mem_insert_of_mem hj))
    have hfun : (fun w : ℂ ↦ ∏ j ∈ insert i s, (w - a j)) =
        (fun w : ℂ ↦ w - a i) * (fun w : ℂ ↦ ∏ j ∈ s, (w - a j)) :=
      funext fun _ ↦ Finset.prod_insert hi
    rw [hfun]
    refine hprod.congr_deriv ?_
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    field_simp [hzi]

/-- Factored complex evaluation of the scaled polynomial `P_{n₁, n₂}((n₁ + n₂) w)`. -/
theorem typeIIPoly_map_eval_eq_prod {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n₁ n₂ : ℕ} (hN : 1 ≤ n₁ + n₂) (w : ℂ) :
    ((typeIIPoly α ν n₁ n₂).map Complex.ofRealHom).eval (((n₁ + n₂ : ℕ) : ℂ) * w) =
      ((typeIINormConst α ν n₁ n₂ : ℂ)⁻¹ * (((n₁ + n₂ : ℕ) : ℂ) ^ (n₁ + n₂))) *
        ∏ j : Fin (n₁ + n₂), (w - (scaledTypeIIZero α ν n₁ n₂ j : ℂ)) := by
  have hP := (splits_typeIIMonicPoly hα hαν n₁ n₂).eq_prod_roots_of_monic
    (typeIIMonicPoly_monic hαν n₁ n₂)
  have htofin : (typeIIMonicPoly α ν n₁ n₂).roots.toFinset =
      Finset.univ.image (typeIIZero α ν n₁ n₂) := by
    ext x
    rw [Multiset.mem_toFinset, mem_roots_typeIIMonicPoly_iff_exists_typeIIZero hα hαν n₁ n₂,
      Finset.mem_image]
    simp
  have hroots_eq : (typeIIMonicPoly α ν n₁ n₂).roots =
      (Finset.univ.image (typeIIZero α ν n₁ n₂)).val := by
    rw [← htofin, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots_typeIIMonicPoly hα hαν n₁ n₂)]
  have hprod_fin :
      (typeIIMonicPoly α ν n₁ n₂).map Complex.ofRealHom =
        ∏ j : Fin (n₁ + n₂), (Polynomial.X - Polynomial.C (typeIIZero α ν n₁ n₂ j : ℂ)) := by
    conv_lhs => rw [hP, hroots_eq]
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    change (Multiset.map (fun r : ℝ ↦ (Polynomial.X - Polynomial.C r).map Complex.ofRealHom)
      (Finset.univ.image (typeIIZero α ν n₁ n₂)).val).prod = _
    have hmap_lin : (fun r : ℝ ↦ (Polynomial.X - Polynomial.C r).map Complex.ofRealHom) =
        fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : ℂ) := by
      ext r; simp [Complex.ofRealHom_eq_coe]
    rw [hmap_lin]
    change ∏ r ∈ Finset.univ.image (typeIIZero α ν n₁ n₂),
      (Polynomial.X - Polynomial.C (r : ℂ)) = _
    exact Finset.prod_image fun a _ b _ hab ↦
      (strictMono_typeIIZero hα hαν n₁ n₂).injective hab
  have hnc : (typeIINormConst α ν n₁ n₂ : ℂ) ≠ 0 := by
    exact_mod_cast typeIINormConst_ne_zero hαν n₁ n₂
  have hpoly_rel :
      ((typeIIPoly α ν n₁ n₂).map Complex.ofRealHom).eval (((n₁ + n₂ : ℕ) : ℂ) * w) =
        (typeIINormConst α ν n₁ n₂ : ℂ)⁻¹ *
          ((typeIIMonicPoly α ν n₁ n₂).map Complex.ofRealHom).eval (((n₁ + n₂ : ℕ) : ℂ) * w) := by
    have hmap := congrArg (Polynomial.eval (((n₁ + n₂ : ℕ) : ℂ) * w) ∘
      Polynomial.map Complex.ofRealHom) (typeIIMonicPoly_def α ν n₁ n₂)
    simp only [Function.comp_apply, Polynomial.map_mul, Polynomial.map_C,
      Complex.ofRealHom_eq_coe, Polynomial.eval_mul, Polynomial.eval_C] at hmap
    exact eq_inv_mul_iff_mul_eq₀ hnc |>.mpr hmap.symm
  rw [hpoly_rel, hprod_fin, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hN0 : (((n₁ + n₂ : ℕ) : ℂ) ≠ 0) := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ j : Fin (n₁ + n₂),
      (((n₁ + n₂ : ℕ) : ℂ) * w - (typeIIZero α ν n₁ n₂ j : ℂ)) =
        ((n₁ + n₂ : ℕ) : ℂ) * (w - (scaledTypeIIZero α ν n₁ n₂ j : ℂ)) := fun j ↦ by
    rw [scaledTypeIIZero_def, Complex.ofReal_div, Complex.ofReal_natCast]; field_simp [hN0]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **Exact Stieltjes log-derivative identity (line 671)**: for `-1 < α`, `-1 < α + ν`,
`1 ≤ n₁ + n₂`, and `z : ℂ` outside the scaled zeros `{x_{j, \vec{n}}}`,
`resolventTransform (typeIIEmpiricalMeasure α ν n₁ n₂) z = -((N : ℂ)⁻¹ * (P̃'(z) / P̃(z)))` where
`P̃(w) = P_{n₁, n₂}(N w)`. -/
theorem resolventTransform_typeIIEmpiricalMeasure {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n₁ n₂ : ℕ} (hN : 1 ≤ n₁ + n₂) {z : ℂ}
    (hz : z ∉ Finset.image (fun j : Fin (n₁ + n₂) ↦ (scaledTypeIIZero α ν n₁ n₂ j : ℂ))
      Finset.univ) :
    resolventTransform (typeIIEmpiricalMeasure α ν n₁ n₂) z =
      -((((n₁ + n₂ : ℕ) : ℂ)⁻¹) *
        deriv (fun w : ℂ ↦
          ((typeIIPoly α ν n₁ n₂).map Complex.ofRealHom).eval (((n₁ + n₂ : ℕ) : ℂ) * w)) z /
        ((typeIIPoly α ν n₁ n₂).map Complex.ofRealHom).eval (((n₁ + n₂ : ℕ) : ℂ) * z)) := by
  have hz_j : ∀ j : Fin (n₁ + n₂), z - (scaledTypeIIZero α ν n₁ n₂ j : ℂ) ≠ 0 := fun j hj ↦
    hz (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (sub_eq_zero.mp hj).symm⟩)
  set c : ℂ := (typeIINormConst α ν n₁ n₂ : ℂ)⁻¹ * (((n₁ + n₂ : ℕ) : ℂ) ^ (n₁ + n₂))
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero (by exact_mod_cast typeIINormConst_ne_zero hαν n₁ n₂))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
  have hfun : (fun w : ℂ ↦
      ((typeIIPoly α ν n₁ n₂).map Complex.ofRealHom).eval (((n₁ + n₂ : ℕ) : ℂ) * w)) =
      fun w : ℂ ↦ c * ∏ j : Fin (n₁ + n₂), (w - (scaledTypeIIZero α ν n₁ n₂ j : ℂ)) :=
    funext (typeIIPoly_map_eval_eq_prod hα hαν hN)
  have hprod_ne : (∏ j : Fin (n₁ + n₂), (z - (scaledTypeIIZero α ν n₁ n₂ j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hz_j j
  have hderiv : deriv (fun w : ℂ ↦
      ((typeIIPoly α ν n₁ n₂).map Complex.ofRealHom).eval (((n₁ + n₂ : ℕ) : ℂ) * w)) z =
      c * ((∏ j : Fin (n₁ + n₂), (z - (scaledTypeIIZero α ν n₁ n₂ j : ℂ))) *
        ∑ j : Fin (n₁ + n₂), (z - (scaledTypeIIZero α ν n₁ n₂ j : ℂ))⁻¹) := by
    rw [hfun]
    exact ((hasDerivAt_finset_prod_linear Finset.univ
      (fun j ↦ (scaledTypeIIZero α ν n₁ n₂ j : ℂ)) z fun j _ ↦ hz_j j).const_mul c).deriv
  have heval_z :
      ((typeIIPoly α ν n₁ n₂).map Complex.ofRealHom).eval (((n₁ + n₂ : ℕ) : ℂ) * z) =
        c * ∏ j : Fin (n₁ + n₂), (z - (scaledTypeIIZero α ν n₁ n₂ j : ℂ)) :=
    typeIIPoly_map_eval_eq_prod hα hαν hN z
  rw [hderiv, heval_z]
  have hsum : -(∑ j : Fin (n₁ + n₂), (z - (scaledTypeIIZero α ν n₁ n₂ j : ℂ))⁻¹) =
      ∑ j : Fin (n₁ + n₂), ((scaledTypeIIZero α ν n₁ n₂ j : ℂ) - z)⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← inv_neg, neg_sub]
  have hrhs : -((((n₁ + n₂ : ℕ) : ℂ)⁻¹) *
      (c * ((∏ j : Fin (n₁ + n₂), (z - (scaledTypeIIZero α ν n₁ n₂ j : ℂ))) *
        ∑ j : Fin (n₁ + n₂), (z - (scaledTypeIIZero α ν n₁ n₂ j : ℂ))⁻¹)) /
      (c * ∏ j : Fin (n₁ + n₂), (z - (scaledTypeIIZero α ν n₁ n₂ j : ℂ)))) =
      (((n₁ + n₂ : ℕ) : ℂ)⁻¹) *
        ∑ j : Fin (n₁ + n₂), ((scaledTypeIIZero α ν n₁ n₂ j : ℂ) - z)⁻¹ := by
    calc -((((n₁ + n₂ : ℕ) : ℂ)⁻¹) *
          (c * ((∏ j : Fin (n₁ + n₂), (z - (scaledTypeIIZero α ν n₁ n₂ j : ℂ))) *
            ∑ j : Fin (n₁ + n₂), (z - (scaledTypeIIZero α ν n₁ n₂ j : ℂ))⁻¹)) /
          (c * ∏ j : Fin (n₁ + n₂), (z - (scaledTypeIIZero α ν n₁ n₂ j : ℂ))))
        = (((n₁ + n₂ : ℕ) : ℂ)⁻¹) *
            (-(∑ j : Fin (n₁ + n₂), (z - (scaledTypeIIZero α ν n₁ n₂ j : ℂ))⁻¹)) := by
          field_simp [hc, hprod_ne]
      _ = _ := by rw [hsum]
  rw [hrhs, resolventTransform_apply, typeIIEmpiricalMeasure_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hN h), integral_smul_measure, integral_finset_sum_dirac,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun j _ ↦ by simp [resolvent, Ring.inverse_eq_inv'])

end EmpiricalMeasure

end Papers.arxiv_2211_04858

end
