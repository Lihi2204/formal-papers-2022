module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Das, Atanu Manna, "On the
   improvements of Hardy and Copson inequalities", arXiv:2209.02612,
   https://arxiv.org/abs/2209.02612, DOI: https://doi.org/10.1007/s13398-023-01426-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.CopsonInequality

import Mathlib.Analysis.MeanInequalities

/-!
# Discrete Copson Inequalities and Potential Improvement at `c = 3 / 2`

This module formalizes Section 1 and all of Section 3 of
Bikram Das and Atanu Manna, *On the improvements of Hardy and Copson inequalities*
(`arXiv:2209.02612`), built on top of `PaperLib.Analysis.SequenceSpace.CopsonInequality`:

* **Triangular sums and Copson partial sums**: `triangularSum n = n(n + 1)/2` and
  `copsonPartialSum a n = ∑_{k=1}^n k a_k`.
* **Section 1 Copson inequalities**: infinite-series Copson inequality (`1 < c ≤ p`, positive
  weights `q_n > 0`) and its linear-weight gradient specialization (`p = 2`, `q_n = n`,
  `1 < c ≤ 2`).
* **Improved Copson inequality (`1 < c ≤ 2`)**: finite-horizon remainder identity, finite-horizon
  and finitely supported (`C_c(ℕ₀)`) inequalities, uniform linear-weight domination
  `|copsonWeight c n| ≤ C * (n / triangularSum n ^ c)` (handling the sign change of
  `copsonWeight c n` when `1 < c < 5 / 4`), absolute summability under finite gradient energy, and
  the general infinite-series inequality for arbitrary sequences `{a_n}`.
* **Critical-exponent improvement (`c = 3 / 2`) and optimality**: strict monotonicity of
  `S_n^{2-c} / n` (`3 / 2 ≤ c`), lower bounds on `3 / 2 ≤ c` and `1 < c ≤ 3 / 2`, strict two-step
  pointwise improvement over `(1 / 16) * (n / (S_n √S_n))` at `c = 3 / 2`, strict infinite-series
  improvement on both `C_c(ℕ₀)` and general nonzero energy-finite sequences, optimality of
  `copsonWeight (3 / 2)` on `C_c(ℕ₀)`, and a non-finitely-supported unit-impulse witness.

## Main declarations

* `Papers.arxiv_2209_02612.triangularSum`, `Papers.arxiv_2209_02612.triangularSum_def`,
  `Papers.arxiv_2209_02612.triangularSum_zero`, `Papers.arxiv_2209_02612.triangularSum_one`,
  `Papers.arxiv_2209_02612.triangularSum_pos`.
* `Papers.arxiv_2209_02612.copsonPartialSum`, `Papers.arxiv_2209_02612.copsonPartialSum_def`,
  `Papers.arxiv_2209_02612.copsonPartialSum_zero`,
  `Papers.arxiv_2209_02612.copsonPartialSum_succ`.
* `Papers.arxiv_2209_02612.copson_inequality_series`,
  `Papers.arxiv_2209_02612.copson_linear_weight_series`.
* `Papers.arxiv_2209_02612.copson_improved_remainder_identity`,
  `Papers.arxiv_2209_02612.copson_improved_finset`,
  `Papers.arxiv_2209_02612.copson_improved_finsupp`,
  `Papers.arxiv_2209_02612.abs_copsonWeight_le_linear_weight`,
  `Papers.arxiv_2209_02612.summable_copsonWeight_of_summable_energy`,
  `Papers.arxiv_2209_02612.copson_improved_tsum`.
* `Papers.arxiv_2209_02612.copson_ratio_strictAnti`,
  `Papers.arxiv_2209_02612.copson_weight_gt_of_ge_three_halves`,
  `Papers.arxiv_2209_02612.copson_lower_bound_le_three_halves`,
  `Papers.arxiv_2209_02612.copson_weight_gt_three_halves`,
  `Papers.arxiv_2209_02612.copson_improved_three_halves_finsupp`,
  `Papers.arxiv_2209_02612.copson_improved_three_halves_tsum`,
  `Papers.arxiv_2209_02612.copson_three_halves_optimal`,
  `Papers.arxiv_2209_02612.copson_improved_witness_unit`.

## Source correspondence

* `main.tex` (`arXiv:2209.02612`):
  - Section 1, `\label{COPI}` (ll. 171–177): `Papers.arxiv_2209_02612.copson_inequality_series`.
  - Section 1, `\label{COPIQNEQN}` (ll. 226–232):
  `Papers.arxiv_2209_02612.copson_linear_weight_series`.
  - Section 3, Theorem 3.1 (`\label{ineqimvd}`, ll. 423–464):
    `Papers.arxiv_2209_02612.copson_improved_remainder_identity`,
    `Papers.arxiv_2209_02612.copson_improved_finset`,
    `Papers.arxiv_2209_02612.copson_improved_finsupp`,
    `Papers.arxiv_2209_02612.abs_copsonWeight_le_linear_weight`,
    `Papers.arxiv_2209_02612.summable_copsonWeight_of_summable_energy`,
    `Papers.arxiv_2209_02612.copson_improved_tsum`.
  - Section 3, Lemma 3.2 (`\label{COPIML1}`, ll. 468–485):
    `Papers.arxiv_2209_02612.copson_ratio_strictAnti` (proved for all `3 / 2 ≤ c`; `c ≤ 2` is not
    needed).
  - Section 3, Lemma 3.3 (`\label{COPIML2}`, ll. 487–502):
    `Papers.arxiv_2209_02612.copson_weight_gt_of_ge_three_halves` (proved for all `3 / 2 ≤ c`).
  - Section 3, Lemma 3.4 (`\label{COPIML3}`, ll. 504–521):
    `Papers.arxiv_2209_02612.copson_lower_bound_le_three_halves` (phrasing
    `SequenceSpace.copson_lower_bound_of_le_three_halves` in terms of `triangularSum`).
  - Section 3, Lemma 3.5 (`\label{COPIML4}`, ll. 523–531):
    `Papers.arxiv_2209_02612.copson_weight_gt_three_halves`.
  - Section 3, `\label{IMCOP}` (ll. 532–535):
    `Papers.arxiv_2209_02612.copson_improved_three_halves_finsupp`,
    `Papers.arxiv_2209_02612.copson_improved_three_halves_tsum`.
  - Section 3, Optimality (`\label{COPREM}`, ll. 536–568):
    `Papers.arxiv_2209_02612.copson_three_halves_optimal`.

## Formalization Notes

* In `\label{COPMAINREI}` (`main.tex`, ll. 459–460), the residual sum writes the `n = 1` summand
  with `(n / (n - 1)) ^ (1 / 4)`; since `A_0 = 0` and `1 - n τ_n / √n = 0` at `n = 1`, that term
  vanishes identically and the residual sum starts at `n = 2` (as in `\label{COPREM}`, l. 538).
* In Theorem 3.1 (`\label{ineqimvd}`, ll. 424–431), `V_n = copsonWeight c n` is negative for large
  `n` when `1 < c < 5 / 4`; for general (non-finitely-supported) sequences, the infinite-series
  inequality assumes summability of the right-hand gradient energy, which gives absolute
  summability of `∑ V_n |A_n|^2` via `abs_copsonWeight_le_linear_weight` and
  `copson_inequality_linear_weight`.
* In the optimality proof (ll. 542–557), the modified cutoff `γ^N_n` has endpoint jumps at `n = N`
  and `n = N^2 + 1` and line 556 reverses the monotonicity of `(2n / (n + 1))^(1/4)`;
  `copsonWeight_optimal` instead uses the unweighted logarithmic cutoff.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2209_02612

open SequenceSpace

private lemma sum_Icc_one_eq_sum_range_ci {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) :=
  (Finset.sum_bij (fun n _ ↦ n + 1)
    (fun _ hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun n hn ↦ ⟨n - 1, by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_Icc] at hn; omega⟩)
    (fun _ _ ↦ rfl)).symm

/-! ### Triangular sums and linear Copson partial sums -/

section TriangularAndPartialSums

/-- The `n`-th triangular number `S_n = n (n + 1) / 2` in `ℝ`. -/
noncomputable def triangularSum (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + 1) / 2

/-- Definitional formula for `triangularSum n`. -/
theorem triangularSum_def (n : ℕ) : triangularSum n = (n : ℝ) * ((n : ℝ) + 1) / 2 :=
  (rfl)

/-- `triangularSum 0 = 0`. -/
@[simp]
theorem triangularSum_zero : triangularSum 0 = 0 := by
  norm_num [triangularSum]

/-- `triangularSum 1 = 1`. -/
@[simp]
theorem triangularSum_one : triangularSum 1 = 1 := by
  norm_num [triangularSum]

/-- `triangularSum n` is strictly positive whenever `1 ≤ n`. -/
theorem triangularSum_pos {n : ℕ} (hn : 1 ≤ n) : 0 < triangularSum n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rw [triangularSum_def]
  positivity

private lemma triangularSum_succ_eq (n : ℕ) :
    triangularSum (n + 1) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  rw [triangularSum_def]
  push_cast
  ring

private lemma triangularSum_cast_succ (n : ℕ) :
    triangularSum (n + 1) = (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) := by
  rw [triangularSum_def]

/-- Linear-weight partial sum `A_n = ∑_{k=1}^n k a_k` of a sequence `a : ℕ → 𝕜`. -/
noncomputable def copsonPartialSum {𝕜 : Type*} [Semiring 𝕜] (a : ℕ → 𝕜) (n : ℕ) : 𝕜 :=
  ∑ k ∈ Finset.Icc 1 n, (k : 𝕜) * a k

/-- Definitional formula for `copsonPartialSum a n`. -/
theorem copsonPartialSum_def {𝕜 : Type*} [Semiring 𝕜] (a : ℕ → 𝕜) (n : ℕ) :
    copsonPartialSum a n = ∑ k ∈ Finset.Icc 1 n, (k : 𝕜) * a k :=
  (rfl)

/-- `copsonPartialSum a 0 = 0`. -/
@[simp]
theorem copsonPartialSum_zero {𝕜 : Type*} [Semiring 𝕜] (a : ℕ → 𝕜) :
    copsonPartialSum a 0 = 0 := by
  simp [copsonPartialSum]

/-- Successor recurrence `copsonPartialSum a (n + 1) = copsonPartialSum a n + (n + 1) * a (n + 1)`.
-/
@[simp]
theorem copsonPartialSum_succ {𝕜 : Type*} [Semiring 𝕜] (a : ℕ → 𝕜) (n : ℕ) :
    copsonPartialSum a (n + 1) = copsonPartialSum a n + ((n : 𝕜) + 1) * a (n + 1) := by
  simp only [copsonPartialSum]
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), add_comm, Nat.cast_succ]

end TriangularAndPartialSums

/-! ### Section 1: Discrete Copson inequalities -/

section SectionOne

/-- **Infinite-series discrete Copson inequality** over `[RCLike 𝕜]`: for `1 < c ≤ p` and positive
weights `q_n > 0` (`n ≥ 1`), under summability of the right-hand series, the left-hand series is
summable and bounded by `(p / (c - 1))^p` times the right-hand series. -/
theorem copson_inequality_series {𝕜 : Type*} [RCLike 𝕜] {c p : ℝ} (hc1 : 1 < c) (hcp : c ≤ p)
    {q : ℕ → ℝ} (hq : ∀ n ≥ 1, 0 < q n) {a : ℕ → 𝕜}
    (hsum : Summable fun n : ℕ ↦
      q (n + 1) * (∑ k ∈ Finset.Icc 1 (n + 1), q k) ^ (p - c) * ‖a (n + 1)‖ ^ p) :
    Summable (fun n : ℕ ↦
      q (n + 1) * (∑ k ∈ Finset.Icc 1 (n + 1), q k) ^ (-c) *
        ‖∑ k ∈ Finset.Icc 1 (n + 1), (q k : 𝕜) * a k‖ ^ p) ∧
      ∑' n : ℕ, q (n + 1) * (∑ k ∈ Finset.Icc 1 (n + 1), q k) ^ (-c) *
          ‖∑ k ∈ Finset.Icc 1 (n + 1), (q k : 𝕜) * a k‖ ^ p ≤
        (p / (c - 1)) ^ p * ∑' n : ℕ,
          q (n + 1) * (∑ k ∈ Finset.Icc 1 (n + 1), q k) ^ (p - c) * ‖a (n + 1)‖ ^ p :=
  ⟨summable_copson_of_summable hc1 hcp hq hsum, copson_inequality_tsum hc1 hcp hq hsum⟩

/-- **Linear-weight discrete Copson inequality** (`p = 2`, `q_n = n`, `S_n = triangularSum n`,
`1 < c ≤ 2`) for any `A : ℕ → 𝕜` with `A 0 = 0` and finite weighted gradient energy, giving both
summability of the left-hand series and the sharp factor `(c - 1)^2 / 4`. -/
theorem copson_linear_weight_series {𝕜 : Type*} [RCLike 𝕜] {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 2)
    {A : ℕ → 𝕜} (hA0 : A 0 = 0)
    (hsum : Summable fun n : ℕ ↦
      triangularSum (n + 1) ^ (2 - c) * ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) :
    Summable (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) / triangularSum (n + 1) ^ c) * ‖A (n + 1)‖ ^ 2) ∧
      ((c - 1) ^ 2 / 4) * ∑' n : ℕ,
          (((n + 1 : ℕ) : ℝ) / triangularSum (n + 1) ^ c) * ‖A (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ,
          triangularSum (n + 1) ^ (2 - c) * ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
  have hsum' : Summable fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) ^ (2 - c) *
        ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
    simpa only [triangularSum_cast_succ] using hsum
  have htsum := copson_inequality_linear_weight hc1 hc2 hA0 hsum'
  have hc_pos : 0 < (c - 1) ^ 2 / 4 := by positivity
  have hnonneg_lhs : ∀ n : ℕ,
      0 ≤ (((n + 1 : ℕ) : ℝ) / triangularSum (n + 1) ^ c) * ‖A (n + 1)‖ ^ 2 := by
    intro n
    have hSn : 0 ≤ triangularSum (n + 1) := (triangularSum_pos (by omega)).le
    positivity
  have hnonneg_rhs : ∀ n : ℕ,
      0 ≤ triangularSum (n + 1) ^ (2 - c) * ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hSn : 0 ≤ triangularSum (n + 1) := (triangularSum_pos (by omega)).le
    positivity
  have hsum_lhs : Summable fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) / triangularSum (n + 1) ^ c) * ‖A (n + 1)‖ ^ 2 := by
    refine summable_of_sum_range_le
      (c := (∑' n : ℕ, triangularSum (n + 1) ^ (2 - c) *
        ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) / ((c - 1) ^ 2 / 4))
      hnonneg_lhs fun N ↦ ?_
    rw [le_div_iff₀ hc_pos, mul_comm]
    have hfin := copson_inequality_linear_weight_finset hc1 hc2 hA0 N
    have hlhs_eq : ∑ n ∈ Finset.Icc 1 N,
        ((n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ c) * ‖A n‖ ^ 2 =
        ∑ n ∈ Finset.range N,
          (((n + 1 : ℕ) : ℝ) / triangularSum (n + 1) ^ c) * ‖A (n + 1)‖ ^ 2 := by
      rw [sum_Icc_one_eq_sum_range_ci]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [triangularSum_cast_succ]
    have hrhs_eq : ∑ n ∈ Finset.Icc 1 N,
        ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) * ‖A n - A (n - 1)‖ ^ 2 / (n : ℝ) =
        ∑ n ∈ Finset.range N,
          triangularSum (n + 1) ^ (2 - c) * ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
      rw [sum_Icc_one_eq_sum_range_ci]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [triangularSum_cast_succ, Nat.add_sub_cancel]
    rw [hlhs_eq, hrhs_eq] at hfin
    exact hfin.trans (hsum.sum_le_tsum (Finset.range N) fun k _ ↦ hnonneg_rhs k)
  refine ⟨hsum_lhs, ?_⟩
  simpa only [triangularSum_cast_succ] using htsum

end SectionOne

/-! ### Section 3: Remainder identity, potential bounds, and general improved Copson inequality -/

section ImprovedCopsonSectionThree

/-- **Finite-horizon improved Copson remainder identity** for any `c : ℝ` and `A : ℕ → 𝕜` with
`A 0 = 0`, expressed via `triangularSum` and `copsonWeight`. -/
theorem copson_improved_remainder_identity {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) {A : ℕ → 𝕜}
    (hA0 : A 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
        triangularSum n ^ (2 - c) * ‖A n - A (n - 1)‖ ^ 2 / (n : ℝ) -
        ∑ n ∈ Finset.Icc 1 N, copsonWeight c n * ‖A n‖ ^ 2 =
      ∑ n ∈ Finset.Icc 2 N,
        (triangularSum n ^ (2 - c) / (n : ℝ)) *
          ‖(Real.sqrt (Real.sqrt ((n - 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) : 𝕜) * A n -
            (Real.sqrt (Real.sqrt (n : ℝ) / Real.sqrt ((n - 1 : ℕ) : ℝ)) : 𝕜) * A (n - 1)‖ ^ 2 +
        (if N = 0 then 0 else
          ((Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) / Real.sqrt (N : ℝ)) *
            (triangularSum (N + 1) ^ (2 - c) / ((N + 1 : ℕ) : ℝ)) * ‖A N‖ ^ 2) := by
  simpa only [triangularSum_def, Nat.cast_add, Nat.cast_one] using
    discrete_copson_eq c hA0 N

/-- **Finite-horizon improved Copson inequality** for any `c : ℝ` and `A : ℕ → 𝕜` with
`A 0 = 0`. -/
theorem copson_improved_finset {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) {A : ℕ → 𝕜} (hA0 : A 0 = 0)
    (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, copsonWeight c n * ‖A n‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N,
        triangularSum n ^ (2 - c) * ‖A n - A (n - 1)‖ ^ 2 / (n : ℝ) := by
  simpa only [triangularSum_def] using discrete_copson_improved_finset c hA0 N

/-- **Improved Copson inequality on `C_c(ℕ₀)`** for any `c : ℝ` and finitely supported
`A : ℕ →₀ 𝕜` with `A 0 = 0`. -/
theorem copson_improved_finsupp {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) {A : ℕ →₀ 𝕜} (hA0 : A 0 = 0) :
    ∑' n : ℕ, copsonWeight c (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ,
        triangularSum (n + 1) ^ (2 - c) * ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
  simpa only [triangularSum_cast_succ] using discrete_copson_improved_finsupp c hA0

private lemma sqrt_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    0 ≤ 1 - t / 2 - Real.sqrt (1 - t) ∧ 1 - t / 2 - Real.sqrt (1 - t) ≤ t ^ 2 / 2 := by
  have hupper : Real.sqrt (1 - t) ≤ 1 - t / 2 :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hsq : 1 - t - (1 - t / 2 - t ^ 2 / 2) ^ 2 = t ^ 2 * (3 - 2 * t - t ^ 2) / 4 := by ring
  have h3 : 0 ≤ 3 - 2 * t - t ^ 2 := by nlinarith
  have hrem : 0 ≤ t ^ 2 * (3 - 2 * t - t ^ 2) / 4 :=
    div_nonneg (mul_nonneg (sq_nonneg t) h3) (by norm_num)
  have hlower : 1 - t / 2 - t ^ 2 / 2 ≤ Real.sqrt (1 - t) :=
    Real.le_sqrt_of_sq_le (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma sqrt_one_add_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    0 ≤ 1 + t / 2 - Real.sqrt (1 + t) ∧ 1 + t / 2 - Real.sqrt (1 + t) ≤ t ^ 2 / 2 := by
  have hupper : Real.sqrt (1 + t) ≤ 1 + t / 2 :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hsq : 1 + t - (1 + t / 2 - t ^ 2 / 2) ^ 2 = t ^ 2 * (3 + 2 * t - t ^ 2) / 4 := by ring
  have h3 : 0 ≤ 3 + 2 * t - t ^ 2 := by nlinarith
  have hrem : 0 ≤ t ^ 2 * (3 + 2 * t - t ^ 2) / 4 :=
    div_nonneg (mul_nonneg (sq_nonneg t) h3) (by norm_num)
  have hlower : 1 + t / 2 - t ^ 2 / 2 ≤ Real.sqrt (1 + t) :=
    Real.le_sqrt_of_sq_le (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma one_add_rpow_le_one_add_mul {u r : ℝ} (hu : 0 ≤ u) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + u) ^ r ≤ 1 + r * u := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · simp
  · rcases hr1.eq_or_lt with rfl | hr_lt
    · simp
    · have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := r) (w₂ := 1 - r)
        (p₁ := 1 + u) (p₂ := 1) hr_pos.le (by linarith) (by linarith) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one] at h
      exact h.trans_eq (by ring)

private lemma copsonStepRatio_bounds {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 2) {n : ℕ} (hn : 2 ≤ n) :
    let x : ℕ → ℝ := fun k ↦ triangularSum k ^ (2 - c) / (k : ℝ)
    |x n - x (n + 1)| ≤ x n / (n : ℝ) ∧ x (n + 1) ≤ 2 * x n := by
  intro x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hSn_pos : 0 < triangularSum n := triangularSum_pos (by omega)
  have hx_pos : 0 < x n := div_pos (Real.rpow_pos_of_pos hSn_pos _) hn_pos
  have hratio_S : triangularSum (n + 1) / triangularSum n = 1 + 2 / (n : ℝ) := by
    rw [triangularSum_succ_eq, triangularSum_def]
    field_simp [hn_pos.ne', hn1_pos.ne']
  have hratio_x : x (n + 1) / x n =
      ((n : ℝ) / ((n : ℝ) + 1)) * (1 + 2 / (n : ℝ)) ^ (2 - c) := by
    dsimp [x]
    rw [← hratio_S, Real.div_rpow (triangularSum_pos (by omega)).le hSn_pos.le]
    push_cast
    field_simp [hn_pos.ne', hn1_pos.ne', (Real.rpow_pos_of_pos hSn_pos (2 - c)).ne']
  have hpow_ge1 : 1 ≤ (1 + 2 / (n : ℝ)) ^ (2 - c) :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by linarith)
  have hpow_le : (1 + 2 / (n : ℝ)) ^ (2 - c) ≤ 1 + 2 / (n : ℝ) := by
    have hbern := one_add_rpow_le_one_add_mul (by positivity : 0 ≤ 2 / (n : ℝ))
      (by linarith : 0 ≤ 2 - c) (by linarith : 2 - c ≤ 1)
    have hmul : (2 - c) * (2 / (n : ℝ)) ≤ 1 * (2 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hx_lower : 1 - 1 / (n : ℝ) ≤ x (n + 1) / x n := by
    have h1 : (n : ℝ) / ((n : ℝ) + 1) ≤ x (n + 1) / x n := by
      rw [hratio_x]
      exact le_mul_of_one_le_right (div_nonneg hn_pos.le hn1_pos.le) hpow_ge1
    have h2 : 1 - 1 / (n : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
      rw [sub_le_iff_le_add]
      have hid : 1 - 1 / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by
        field_simp [hn1_pos.ne']; ring
      have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
        one_div_le_one_div_of_le hn_pos (by linarith)
      linarith
    exact h2.trans h1
  have hx_upper : x (n + 1) / x n ≤ 1 + 1 / (n : ℝ) := by
    have h1 : x (n + 1) / x n ≤ ((n : ℝ) / ((n : ℝ) + 1)) * (1 + 2 / (n : ℝ)) := by
      rw [hratio_x]
      exact mul_le_mul_of_nonneg_left hpow_le (div_nonneg hn_pos.le hn1_pos.le)
    have h2 : ((n : ℝ) / ((n : ℝ) + 1)) * (1 + 2 / (n : ℝ)) = 1 + 1 / ((n : ℝ) + 1) := by
      field_simp [hn_pos.ne', hn1_pos.ne']; ring
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le hn_pos (by linarith)
    linarith
  have hmul_lo : x n * (1 - 1 / (n : ℝ)) ≤ x (n + 1) := by
    have := mul_le_mul_of_nonneg_left hx_lower hx_pos.le
    rwa [mul_div_cancel₀ _ hx_pos.ne'] at this
  have hmul_hi : x (n + 1) ≤ x n * (1 + 1 / (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hx_upper hx_pos.le
    rwa [mul_div_cancel₀ _ hx_pos.ne'] at this
  have habs : |x n - x (n + 1)| ≤ x n / (n : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [show x n * (1 / (n : ℝ)) = x n / (n : ℝ) by ring]
  have h2le : 1 + 1 / (n : ℝ) ≤ 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith [one_div_le_one_div_of_le zero_lt_one hn1]
  have hx2 : x (n + 1) ≤ 2 * x n :=
    hmul_hi.trans (by nlinarith [hx_pos.le])
  exact ⟨habs, hx2⟩

/-- **Uniform linear-weight domination of `copsonWeight`**: for `1 < c ≤ 2`, there exists `C > 0`
such that `|copsonWeight c n| ≤ C * (n / triangularSum n ^ c)` for all `n ≥ 1`. -/
theorem abs_copsonWeight_le_linear_weight {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 2) :
    ∃ C > 0, ∀ n ≥ 1, |copsonWeight c n| ≤ C * ((n : ℝ) / triangularSum n ^ c) := by
  refine ⟨2, by norm_num, fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [copsonWeight_eq c le_rfl]
    simp only [Nat.cast_one, one_mul, one_div, inv_one, sub_self, Real.sqrt_zero, mul_zero,
      sub_zero]
    have h3_le : (3 : ℝ) ^ (2 - c) ≤ 3 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (by linarith : 2 - c ≤ 1)
      simpa using h
    have h3_ge : 1 ≤ (3 : ℝ) ^ (2 - c) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hsq_ge : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hsq_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
    have h2 : ((1 : ℝ) + 1) * (1 + 2) / 2 = 3 := by norm_num
    have h3 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h1, h2, h3, Real.one_rpow, div_one]
    have h3_pos : (0 : ℝ) ≤ (3 : ℝ) ^ (2 - c) / 2 := by positivity
    have hlo : -1 ≤ 1 + (3 : ℝ) ^ (2 - c) / 2 - (3 : ℝ) ^ (2 - c) / 2 * Real.sqrt 2 := by
      nlinarith
    have hhi : 1 + (3 : ℝ) ^ (2 - c) / 2 - (3 : ℝ) ^ (2 - c) / 2 * Real.sqrt 2 ≤ 1 := by
      nlinarith
    rw [triangularSum_one, Real.one_rpow, inv_one, abs_le]
    constructor <;> linarith
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    have ht0 : 0 ≤ 1 / (n : ℝ) := by positivity
    have ht1 : 1 / (n : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
    have hs1 := sqrt_one_sub_bounds ht0 ht1
    have hs2 := sqrt_one_add_bounds ht0 ht1
    let x : ℕ → ℝ := fun k ↦ triangularSum k ^ (2 - c) / (k : ℝ)
    have hx_nonneg : ∀ k, 0 ≤ x k := fun k ↦
      div_nonneg (Real.rpow_nonneg (by rw [triangularSum_def]; positivity) _) (Nat.cast_nonneg k)
    have hxb := copsonStepRatio_bounds hc1 hc2 hn2
    have hdecomp : copsonWeight c n =
        (x n - x (n + 1)) / (2 * (n : ℝ)) +
          x n * (1 - 1 / (n : ℝ) / 2 - Real.sqrt (1 - 1 / (n : ℝ))) +
          x (n + 1) * (1 + 1 / (n : ℝ) / 2 - Real.sqrt (1 + 1 / (n : ℝ))) := by
      rw [copsonWeight_eq c hn]
      have hx1 : x n = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - c) / (n : ℝ) := by
        dsimp [x]; rw [triangularSum_def]
      have hx2 : x (n + 1) = (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ (2 - c) / ((n : ℝ) + 1) := by
        dsimp [x]; rw [triangularSum_succ_eq]; push_cast; rfl
      rw [← hx1, ← hx2]
      ring
    have habs_le : |copsonWeight c n| ≤
        |x n - x (n + 1)| / (2 * (n : ℝ)) +
          x n * (1 - 1 / (n : ℝ) / 2 - Real.sqrt (1 - 1 / (n : ℝ))) +
          x (n + 1) * (1 + 1 / (n : ℝ) / 2 - Real.sqrt (1 + 1 / (n : ℝ))) := by
      rw [hdecomp]
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ((abs_add_le _ _).trans ?_) ?_
      · refine add_le_add ?_ ?_
        · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]
        · rw [abs_mul, abs_of_nonneg (hx_nonneg n), abs_of_nonneg hs1.1]
      · rw [abs_mul, abs_of_nonneg (hx_nonneg (n + 1)), abs_of_nonneg hs2.1]
    have hterm1 : |x n - x (n + 1)| / (2 * (n : ℝ)) ≤ x n / (2 * (n : ℝ) ^ 2) := by
      have h1 := div_le_div_of_nonneg_right hxb.1 (by positivity : 0 ≤ 2 * (n : ℝ))
      exact h1.trans_eq (by ring)
    have hterm2 : x n * (1 - 1 / (n : ℝ) / 2 - Real.sqrt (1 - 1 / (n : ℝ))) ≤
        x n / (2 * (n : ℝ) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hs1.2 (hx_nonneg n)
      exact h1.trans_eq (by ring)
    have hterm3 : x (n + 1) * (1 + 1 / (n : ℝ) / 2 - Real.sqrt (1 + 1 / (n : ℝ))) ≤
        x n / (n : ℝ) ^ 2 := by
      have h1 : x (n + 1) * (1 + 1 / (n : ℝ) / 2 - Real.sqrt (1 + 1 / (n : ℝ))) ≤
          (2 * x n) * ((1 / (n : ℝ)) ^ 2 / 2) :=
        mul_le_mul hxb.2 hs2.2 hs2.1 (mul_nonneg (by norm_num) (hx_nonneg n))
      exact h1.trans_eq (by ring)
    have hcomp : x n / (n : ℝ) ^ 2 ≤ (n : ℝ) / triangularSum n ^ c := by
      have hSn_pos : 0 < triangularSum n := triangularSum_pos hn
      have hSn_le : triangularSum n ≤ (n : ℝ) ^ 2 := by
        rw [triangularSum_def]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have hSn_sq : triangularSum n ^ 2 ≤ (n : ℝ) ^ 4 :=
        (pow_le_pow_left₀ hSn_pos.le hSn_le 2).trans_eq (by ring)
      have hprod : triangularSum n ^ (2 - c) * triangularSum n ^ c = triangularSum n ^ 2 := by
        rw [← Real.rpow_add hSn_pos, show (2 - c) + c = (2 : ℝ) by ring, Real.rpow_two]
      have hle : triangularSum n ^ (2 - c) * triangularSum n ^ c ≤ (n : ℝ) ^ 4 := by
        rw [hprod]; exact hSn_sq
      have hdiv := div_le_div_of_nonneg_right hle
        (mul_nonneg (pow_nonneg hn_pos.le 3) (Real.rpow_nonneg hSn_pos.le c))
      have hlhs : triangularSum n ^ (2 - c) * triangularSum n ^ c /
          ((n : ℝ) ^ 3 * triangularSum n ^ c) = x n / (n : ℝ) ^ 2 := by
        dsimp [x]
        field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hSn_pos c).ne']
      have hrhs : (n : ℝ) ^ 4 / ((n : ℝ) ^ 3 * triangularSum n ^ c) =
          (n : ℝ) / triangularSum n ^ c := by
        field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hSn_pos c).ne']
      rwa [hlhs, hrhs] at hdiv
    have hsum2 :
        |x n - x (n + 1)| / (2 * (n : ℝ)) +
            x n * (1 - 1 / (n : ℝ) / 2 - Real.sqrt (1 - 1 / (n : ℝ))) +
            x (n + 1) * (1 + 1 / (n : ℝ) / 2 - Real.sqrt (1 + 1 / (n : ℝ))) ≤
          2 * (x n / (n : ℝ) ^ 2) := by
      calc _ ≤ x n / (2 * (n : ℝ) ^ 2) + x n / (2 * (n : ℝ) ^ 2) + x n / (n : ℝ) ^ 2 := by
              linarith [hterm1, hterm2, hterm3]
        _ = 2 * (x n / (n : ℝ) ^ 2) := by ring
    exact habs_le.trans (hsum2.trans (mul_le_mul_of_nonneg_left hcomp (by norm_num)))

/-- **Absolute summability of the improved Copson potential series**: for `1 < c ≤ 2` and any
`A : ℕ → 𝕜` with `A 0 = 0`, finite weighted gradient energy implies summability of
`n ↦ copsonWeight c (n + 1) * ‖A (n + 1)‖^2`. -/
theorem summable_copsonWeight_of_summable_energy {𝕜 : Type*} [RCLike 𝕜] {c : ℝ}
    (hc1 : 1 < c) (hc2 : c ≤ 2) {A : ℕ → 𝕜} (hA0 : A 0 = 0)
    (hsum : Summable fun n : ℕ ↦
      triangularSum (n + 1) ^ (2 - c) * ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) :
    Summable fun n : ℕ ↦ copsonWeight c (n + 1) * ‖A (n + 1)‖ ^ 2 := by
  have hsum_lin := (copson_linear_weight_series hc1 hc2 hA0 hsum).1
  obtain ⟨C, hC_pos, hC⟩ := abs_copsonWeight_le_linear_weight hc1 hc2
  refine Summable.of_norm_bounded (hsum_lin.mul_left C) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖A (n + 1)‖)]
  have hCn := mul_le_mul_of_nonneg_right (hC (n + 1) (by omega)) (sq_nonneg ‖A (n + 1)‖)
  exact hCn.trans_eq (by ring)

/-- **General improved discrete Copson inequality**: for `1 < c ≤ 2` and any sequence
`a : ℕ → 𝕜` with `A n = copsonPartialSum a n` and finite weighted gradient energy,
`∑' n, copsonWeight c (n + 1) * ‖A (n + 1)‖^2 ≤ ∑' n, S_{n+1}^{2-c} * ‖A (n+1) - A n‖^2 / (n+1)`.
-/
theorem copson_improved_tsum {𝕜 : Type*} [RCLike 𝕜] {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 2)
    (a : ℕ → 𝕜)
    (hsum : Summable fun n : ℕ ↦
      triangularSum (n + 1) ^ (2 - c) *
        ‖copsonPartialSum a (n + 1) - copsonPartialSum a n‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) :
    ∑' n : ℕ, copsonWeight c (n + 1) * ‖copsonPartialSum a (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ,
        triangularSum (n + 1) ^ (2 - c) *
          ‖copsonPartialSum a (n + 1) - copsonPartialSum a n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
  have hsum_w := summable_copsonWeight_of_summable_energy hc1 hc2 (copsonPartialSum_zero a) hsum
  refine hsum_w.tsum_le_of_sum_range_le fun N ↦ ?_
  have hfin := copson_improved_finset c (copsonPartialSum_zero a) N
  have hlhs_eq : ∑ n ∈ Finset.Icc 1 N, copsonWeight c n * ‖copsonPartialSum a n‖ ^ 2 =
      ∑ n ∈ Finset.range N, copsonWeight c (n + 1) * ‖copsonPartialSum a (n + 1)‖ ^ 2 :=
    sum_Icc_one_eq_sum_range_ci _ N
  have hrhs_eq : ∑ n ∈ Finset.Icc 1 N,
      triangularSum n ^ (2 - c) *
        ‖copsonPartialSum a n - copsonPartialSum a (n - 1)‖ ^ 2 / (n : ℝ) =
      ∑ n ∈ Finset.range N,
        triangularSum (n + 1) ^ (2 - c) *
          ‖copsonPartialSum a (n + 1) - copsonPartialSum a n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
    rw [sum_Icc_one_eq_sum_range_ci]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [Nat.add_sub_cancel]
  rw [hlhs_eq, hrhs_eq] at hfin
  refine hfin.trans (hsum.sum_le_tsum (Finset.range N) fun k _ ↦ ?_)
  have hSk : 0 ≤ triangularSum (k + 1) := (triangularSum_pos (by omega)).le
  positivity

end ImprovedCopsonSectionThree

/-! ### Section 3 (continued): Monotonicity, `c = 3 / 2` improvement, and optimality -/

section CriticalExponent

/-- Strict monotonicity of `triangularSum n ^ (2 - c) / n` for `3 / 2 ≤ c` and `n ≥ 1`. -/
theorem copson_ratio_strictAnti {c : ℝ} (hc1 : 3 / 2 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    triangularSum (n + 1) ^ (2 - c) / ((n : ℝ) + 1) <
      triangularSum n ^ (2 - c) / (n : ℝ) := by
  rw [triangularSum_succ_eq, triangularSum_def]
  exact copson_weight_div_strictAnti hc1 hn

/-- Pointwise quadratic lower bound for `copsonWeight c n` when `3 / 2 ≤ c` and `n ≥ 1`:
`(1 / (8 * n^2)) * (S_n^{2-c} / n + S_{n+1}^{2-c} / (n + 1)) < copsonWeight c n`. -/
theorem copson_weight_gt_of_ge_three_halves {c : ℝ} (hc1 : 3 / 2 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (8 * (n : ℝ) ^ 2)) *
        (triangularSum n ^ (2 - c) / (n : ℝ) +
          triangularSum (n + 1) ^ (2 - c) / ((n : ℝ) + 1)) <
      copsonWeight c n := by
  rw [triangularSum_def, triangularSum_succ_eq]
  exact copsonWeight_gt_of_ge_three_halves hc1 hn

/-- Pointwise lower comparison for `1 < c ≤ 3 / 2` and `n ≥ 1`:
`((c - 1)^2 / 4) * (n / S_n^c) < (1 / (8 * n^2)) * (S_n^{2-c} / n + S_{n+1}^{2-c} / (n + 1))`.
-/
theorem copson_lower_bound_le_three_halves {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) {n : ℕ}
    (hn : 1 ≤ n) :
    ((c - 1) ^ 2 / 4) * ((n : ℝ) / triangularSum n ^ c) <
      (1 / (8 * (n : ℝ) ^ 2)) *
        (triangularSum n ^ (2 - c) / (n : ℝ) +
          triangularSum (n + 1) ^ (2 - c) / ((n : ℝ) + 1)) := by
  rw [triangularSum_def, triangularSum_succ_eq]
  exact copson_lower_bound_of_le_three_halves hc1 hc2 hn

/-- Two-step strict lower bound at the critical exponent `c = 3 / 2`:
`(1 / 16) * (n / (S_n √S_n)) < (1 / (8 * n^2)) * (√S_n / n + √S_{n+1} / (n + 1))`
and `(1 / (8 * n^2)) * (√S_n / n + √S_{n+1} / (n + 1)) < copsonWeight (3/2) n`. -/
theorem copson_weight_gt_three_halves {n : ℕ} (hn : 1 ≤ n) :
    (1 / 16 : ℝ) * ((n : ℝ) / (triangularSum n * Real.sqrt (triangularSum n))) <
      (1 / (8 * (n : ℝ) ^ 2)) *
        (Real.sqrt (triangularSum n) / (n : ℝ) +
          Real.sqrt (triangularSum (n + 1)) / ((n : ℝ) + 1)) ∧
      (1 / (8 * (n : ℝ) ^ 2)) *
        (Real.sqrt (triangularSum n) / (n : ℝ) +
          Real.sqrt (triangularSum (n + 1)) / ((n : ℝ) + 1)) <
        copsonWeight (3 / 2) n := by
  rw [triangularSum_def, triangularSum_succ_eq]
  exact copsonWeight_gt_three_halves hn

/-- **Strict improvement of Copson's inequality at `c = 3 / 2` on `C_c(ℕ₀)`**: for every non-null
finitely supported `A : ℕ →₀ 𝕜` with `A 0 = 0`, the classical `c = 3 / 2` linear-weight lower
bound is strictly smaller than the improved `copsonWeight (3 / 2)` potential sum. -/
theorem copson_improved_three_halves_finsupp {𝕜 : Type*} [RCLike 𝕜] {A : ℕ →₀ 𝕜} (hA0 : A 0 = 0)
    (hA_ne : A ≠ 0) :
    ((1 / 16 : ℝ) * ∑' n : ℕ,
        (((n + 1 : ℕ) : ℝ) / (triangularSum (n + 1) * Real.sqrt (triangularSum (n + 1)))) *
          ‖A (n + 1)‖ ^ 2 <
        ∑' n : ℕ, copsonWeight (3 / 2) (n + 1) * ‖A (n + 1)‖ ^ 2) ∧
      ∑' n : ℕ, copsonWeight (3 / 2) (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, Real.sqrt (triangularSum (n + 1)) *
          ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
  simpa only [triangularSum_cast_succ] using discrete_copson_improved_lt hA0 hA_ne

/-- **General strict improvement of Copson's inequality at `c = 3 / 2`**: for any sequence
`a : ℕ → 𝕜` with `A n = copsonPartialSum a n`, finite `c = 3 / 2` weighted gradient energy, and
`∃ n ≥ 1, copsonPartialSum a n ≠ 0`, the improved `copsonWeight (3 / 2)` potential series strictly
exceeds the classical `c = 3 / 2` linear-weight sum and is bounded by the weighted gradient energy.
-/
theorem copson_improved_three_halves_tsum {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜)
    (hsum : Summable fun n : ℕ ↦
      Real.sqrt (triangularSum (n + 1)) *
        ‖copsonPartialSum a (n + 1) - copsonPartialSum a n‖ ^ 2 / ((n + 1 : ℕ) : ℝ))
    (hne : ∃ n ≥ 1, copsonPartialSum a n ≠ 0) :
    ((1 / 16 : ℝ) * ∑' n : ℕ,
        (((n + 1 : ℕ) : ℝ) / (triangularSum (n + 1) * Real.sqrt (triangularSum (n + 1)))) *
          ‖copsonPartialSum a (n + 1)‖ ^ 2 <
        ∑' n : ℕ, copsonWeight (3 / 2) (n + 1) * ‖copsonPartialSum a (n + 1)‖ ^ 2) ∧
      ∑' n : ℕ, copsonWeight (3 / 2) (n + 1) * ‖copsonPartialSum a (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, Real.sqrt (triangularSum (n + 1)) *
          ‖copsonPartialSum a (n + 1) - copsonPartialSum a n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
  have hsqrt_rpow : ∀ n : ℕ,
      Real.sqrt (triangularSum (n + 1)) = triangularSum (n + 1) ^ (2 - (3 : ℝ) / 2) := fun n ↦ by
    rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hsum_rpow : Summable fun n : ℕ ↦
      triangularSum (n + 1) ^ (2 - (3 : ℝ) / 2) *
        ‖copsonPartialSum a (n + 1) - copsonPartialSum a n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
    simpa only [hsqrt_rpow] using hsum
  have htsum_le := copson_improved_tsum (c := 3 / 2) (by norm_num) (by norm_num) a hsum_rpow
  simp_rw [← hsqrt_rpow] at htsum_le
  have hsum_w : Summable fun n : ℕ ↦
      copsonWeight (3 / 2) (n + 1) * ‖copsonPartialSum a (n + 1)‖ ^ 2 :=
    summable_copsonWeight_of_summable_energy (by norm_num) (by norm_num)
      (copsonPartialSum_zero a) hsum_rpow
  have hpt : ∀ n : ℕ,
      (1 / 16 : ℝ) *
          ((((n + 1 : ℕ) : ℝ) / (triangularSum (n + 1) * Real.sqrt (triangularSum (n + 1)))) *
            ‖copsonPartialSum a (n + 1)‖ ^ 2) ≤
        copsonWeight (3 / 2) (n + 1) * ‖copsonPartialSum a (n + 1)‖ ^ 2 := fun n ↦ by
    have hgt := (copson_weight_gt_three_halves (n := n + 1) (by omega)).1.trans
      (copson_weight_gt_three_halves (n := n + 1) (by omega)).2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hgt.le (sq_nonneg _)
  have hsum_lhs : Summable fun n : ℕ ↦
      (1 / 16 : ℝ) *
        ((((n + 1 : ℕ) : ℝ) / (triangularSum (n + 1) * Real.sqrt (triangularSum (n + 1)))) *
          ‖copsonPartialSum a (n + 1)‖ ^ 2) :=
    hsum_w.of_nonneg_of_le (fun n ↦ by
      have hSn : 0 ≤ triangularSum (n + 1) := (triangularSum_pos (by omega)).le
      positivity) hpt
  obtain ⟨k₀, hk₀, hAne⟩ := hne
  have hk₀_lt :
      (1 / 16 : ℝ) *
          ((((k₀ - 1 + 1 : ℕ) : ℝ) /
              (triangularSum (k₀ - 1 + 1) * Real.sqrt (triangularSum (k₀ - 1 + 1)))) *
            ‖copsonPartialSum a (k₀ - 1 + 1)‖ ^ 2) <
        copsonWeight (3 / 2) (k₀ - 1 + 1) * ‖copsonPartialSum a (k₀ - 1 + 1)‖ ^ 2 := by
    rw [Nat.sub_add_cancel hk₀, ← mul_assoc]
    have hgt := (copson_weight_gt_three_halves hk₀).1.trans
      (copson_weight_gt_three_halves hk₀).2
    exact mul_lt_mul_of_pos_right hgt (sq_pos_of_pos (norm_pos_iff.2 hAne))
  refine ⟨?_, htsum_le⟩
  rw [← tsum_mul_left]
  exact hsum_lhs.tsum_lt_tsum hpt hk₀_lt hsum_w

/-- **Optimality of `copsonWeight (3 / 2)` on `C_c(ℕ₀)`**: any weight sequence `Vtilde` dominating
`copsonWeight (3 / 2)` on `ℕ ≥ 1` and satisfying the `c = 3 / 2` improved Copson inequality on all
`A ∈ C_c(ℕ₀)` with `A 0 = 0` coincides with `copsonWeight (3 / 2)` on `ℕ ≥ 1`. -/
theorem copson_three_halves_optimal {𝕜 : Type*} [RCLike 𝕜] {Vtilde : ℕ → ℝ}
    (hV_le : ∀ n ≥ 1, copsonWeight (3 / 2) n ≤ Vtilde n)
    (hineq : ∀ A : ℕ →₀ 𝕜, A 0 = 0 →
      ∑' n : ℕ, Vtilde (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, Real.sqrt (triangularSum (n + 1)) *
          ‖A (n + 1) - A n‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) :
    ∀ n ≥ 1, Vtilde n = copsonWeight (3 / 2) n := by
  refine copsonWeight_optimal (𝕜 := 𝕜) hV_le fun A hA0 ↦ ?_
  simpa only [triangularSum_cast_succ] using hineq A hA0

/-- Concrete non-finitely-supported witness on the unit impulse
`a k = if k = 1 then 1 else 0` (`copsonPartialSum a n = 1` for all `n ≥ 1`), showing
`1 / 16 < copsonWeight (3 / 2) 1 ≤ 1` and `∑' n, copsonWeight (3 / 2) (n + 1) ≤ 1`. -/
theorem copson_improved_witness_unit :
    (∀ n ≥ 1, copsonPartialSum (fun k : ℕ ↦ if k = 1 then (1 : ℝ) else 0) n = 1) ∧
      (1 / 16 : ℝ) < copsonWeight (3 / 2) 1 ∧
      copsonWeight (3 / 2) 1 ≤ 1 ∧
      Summable (fun n : ℕ ↦ copsonWeight (3 / 2) (n + 1)) ∧
      ∑' n : ℕ, copsonWeight (3 / 2) (n + 1) ≤ 1 := by
  let a : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
  have hA : ∀ n ≥ 1, copsonPartialSum a n = 1 := fun n hn ↦ by
    rw [copsonPartialSum_def]
    have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨le_rfl, hn⟩
    rw [Finset.sum_eq_single 1]
    · simp [a]
    · intro k _ hk1
      simp [a, hk1]
    · intro habs
      exact absurd h1_mem habs
  have hdiff_zero : ∀ n : ℕ, n ≠ 0 →
      Real.sqrt (triangularSum (n + 1)) *
        ‖copsonPartialSum a (n + 1) - copsonPartialSum a n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) = 0 :=
    fun n hn0 ↦ by
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [hA (n + 1) (by omega), hA n hn1, sub_self, norm_zero, zero_pow (by norm_num),
        mul_zero, zero_div]
  have hsum_energy : Summable fun n : ℕ ↦
      Real.sqrt (triangularSum (n + 1)) *
        ‖copsonPartialSum a (n + 1) - copsonPartialSum a n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦
      hdiff_zero n (by simpa using hn)
  have htsum_energy : ∑' n : ℕ, Real.sqrt (triangularSum (n + 1)) *
      ‖copsonPartialSum a (n + 1) - copsonPartialSum a n‖ ^ 2 / ((n + 1 : ℕ) : ℝ) = 1 := by
    rw [tsum_eq_single 0 (fun n hn ↦ hdiff_zero n hn)]
    rw [zero_add, triangularSum_one, Real.sqrt_one, one_mul, hA 1 le_rfl, copsonPartialSum_zero]
    norm_num
  have hnormA : ∀ n : ℕ, ‖copsonPartialSum a (n + 1)‖ ^ 2 = 1 := fun n ↦ by
    rw [hA (n + 1) (by omega)]; norm_num
  have hsqrt_rpow : ∀ n : ℕ,
      Real.sqrt (triangularSum (n + 1)) = triangularSum (n + 1) ^ (2 - (3 : ℝ) / 2) := fun n ↦ by
    rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hsum_wA : Summable fun n : ℕ ↦
      copsonWeight (3 / 2) (n + 1) * ‖copsonPartialSum a (n + 1)‖ ^ 2 :=
    summable_copsonWeight_of_summable_energy (by norm_num) (by norm_num)
      (copsonPartialSum_zero a) (by simpa only [hsqrt_rpow] using hsum_energy)
  have hsum_w : Summable fun n : ℕ ↦ copsonWeight (3 / 2) (n + 1) := by
    simpa only [hnormA, mul_one] using hsum_wA
  have himp := (copson_improved_three_halves_tsum a hsum_energy
    ⟨1, le_rfl, by rw [hA 1 le_rfl]; norm_num⟩).2
  have htsum_w : ∑' n : ℕ, copsonWeight (3 / 2) (n + 1) ≤ 1 := by
    simpa only [hnormA, mul_one, htsum_energy] using himp
  have hw1_gt : (1 / 16 : ℝ) < copsonWeight (3 / 2) 1 := by
    have hgt := (copson_weight_gt_three_halves (n := 1) le_rfl).1.trans
      (copson_weight_gt_three_halves (n := 1) le_rfl).2
    simpa only [Nat.cast_one, triangularSum_one, Real.sqrt_one, mul_one, div_one] using hgt
  have hw_nonneg : ∀ n : ℕ, 0 ≤ copsonWeight (3 / 2) (n + 1) := fun n ↦ by
    have hgt := (copson_weight_gt_three_halves (n := n + 1) (by omega)).1.trans
      (copson_weight_gt_three_halves (n := n + 1) (by omega)).2
    have hSn : 0 < triangularSum (n + 1) := triangularSum_pos (by omega)
    have hpos : 0 < (1 / 16 : ℝ) * (((n + 1 : ℕ) : ℝ) /
        (triangularSum (n + 1) * Real.sqrt (triangularSum (n + 1)))) := by positivity
    exact (hpos.trans hgt).le
  have hw1_le : copsonWeight (3 / 2) 1 ≤ 1 :=
    (hsum_w.le_tsum 0 fun k _ ↦ hw_nonneg k).trans htsum_w
  exact ⟨hA, hw1_gt, hw1_le, hsum_w, htsum_w⟩

end CriticalExponent

end Papers.arxiv_2209_02612
