module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Paweł Siedlecki, Mario Ullrich,
   and Henryk Woźniakowski, "Exponential tractability of L_2-approximation with function values",
   arXiv:2205.04141 (v2), https://arxiv.org/abs/2205.04141 (Adv. Comput. Math. 49, 18 (2023),
   DOI 10.1007/s10444-023-10021-7). Original paper copyright (c) 2022-2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaTail

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Stretched-Exponential Tail Series, Integral Bounds, and Threshold Estimates

This module establishes the quantitative stretched-exponential tail inequalities and threshold
estimates on $(0, \infty)$ and $\mathbb{N}$ underlying exponential tractability of
$L_2$-approximation from standard information, proved under standard Lean axioms on top of
`PaperLib.Analysis.SpecialFunctions.IncompleteGammaTail`:

1. Summability and series-integral tail comparison for
   $k \mapsto k^{1/2} \exp\bigl(-(k / A)^{1 / B}\bigr)$ above $A (B / 2)^B$.
2. Incomplete-Gamma tail upper bounds for
   $\int_n^\infty t^{1/2} \exp\bigl(-(t / A)^{1 / B}\bigr)\,\mathrm{d}t$ above
   $A \max(3 B / 2, 1)^B$.
3. Exponential-power trade-off inequalities for $n^u \exp\bigl(-(n / A)^{1 / B}\bigr)$ on positive
   integers.
4. Combined tail-series bounds, unified $B_0 = \max(B / 2, 1)$ decay estimates, and explicit
   $\varepsilon$-threshold constant absorption yielding the constant
   $3 b A \bigl(\ln(36 A) (1 + B^3)\bigr)^B (1 + \ln \varepsilon^{-1})^B$.

## Main declarations

* `Papers.arxiv_2205_04141.summable_nat_sqrt_mul_exp_neg_div_rpow`,
  `Papers.arxiv_2205_04141.summable_nat_add_sqrt_mul_exp_neg_div_rpow`:
  summability of $k \mapsto \sqrt{k}\,\exp(-(k / A)^{1 / B})$ and its natural-number shifts.
* `Papers.arxiv_2205_04141.tsum_add_one_rpow_one_half_mul_exp_le_integral`,
  `Papers.arxiv_2205_04141.tsum_nat_add_one_rpow_one_half_mul_exp_le_integral`,
  `Papers.arxiv_2205_04141.tsum_nat_add_one_sqrt_mul_exp_le_integral`:
  real-shifted, natural-number `rpow`, and `Real.sqrt` forms of the series-integral comparison above
  $A (B / 2)^B$.
* `Papers.arxiv_2205_04141.integral_Ioi_rpow_one_half_mul_exp_le`,
  `Papers.arxiv_2205_04141.integral_Ioi_nat_rpow_one_half_mul_exp_le`:
  explicit stretched-exponential tail integral upper bounds above $A \max(3 B / 2, 1)^B$ for real
  and natural lower limits.
* `Papers.arxiv_2205_04141.rpow_mul_exp_neg_div_rpow_le`,
  `Papers.arxiv_2205_04141.nat_rpow_mul_exp_neg_div_rpow_le`:
  real and natural-number forms of the exponential-power absorption inequality (recalling
  `Real.rpow_mul_exp_neg_div_rpow_le`).
* `Papers.arxiv_2205_04141.two_mul_exp_one_mul_tsum_sqrt_mul_exp_le`:
  combined tail-series bound multiplying by $2 \mathrm{e} \le 6$ above
  $A \max(3 B / 2, 1)^B + 1$.
* `Papers.arxiv_2205_04141.inv_nat_mul_tail_bound_le_unified_exp`:
  unified $B_0 = \max(B / 2, 1)$ exponential upper bound across both regimes $B \le 2$ and $B > 2$.
* `Papers.arxiv_2205_04141.unified_exp_le_eps_of_ge`,
  `Papers.arxiv_2205_04141.nat_ceil_bound_le_three_mul_const`,
  `Papers.arxiv_2205_04141.exists_nat_unified_exp_le_eps`,
  `Papers.arxiv_2205_04141.exists_nat_inv_mul_two_exp_tsum_le_eps`:
  $\varepsilon$-threshold sufficiency, ceiling constant absorption into
  $3 b A \bigl(\ln(36 A)(1 + B^3)\bigr)^B (1 + \ln \varepsilon^{-1})^B$, and combined witness
  existence.

## Source correspondence

* `20230202-std-exp-tract.tex`:
  - Lemma 8 (`\label{series-leq-integral}`, Section 4):
    `Papers.arxiv_2205_04141.tsum_add_one_rpow_one_half_mul_exp_le_integral`,
    `Papers.arxiv_2205_04141.tsum_nat_add_one_rpow_one_half_mul_exp_le_integral`,
    `Papers.arxiv_2205_04141.tsum_nat_add_one_sqrt_mul_exp_le_integral`.
  - Lemma 9 (`\label{integral-leq-exp}`, Section 4):
    `Papers.arxiv_2205_04141.integral_Ioi_rpow_one_half_mul_exp_le`,
    `Papers.arxiv_2205_04141.integral_Ioi_nat_rpow_one_half_mul_exp_le`.
  - Lemma 10 (`\label{nuexp-leq-exp}`, Section 4):
    `Papers.arxiv_2205_04141.rpow_mul_exp_neg_div_rpow_le` (recalling
    `Real.rpow_mul_exp_neg_div_rpow_le` from
    `PaperLib.Analysis.SpecialFunctions.IncompleteGammaTail`) and
    `Papers.arxiv_2205_04141.nat_rpow_mul_exp_neg_div_rpow_le`.
  - Proof of Theorem 4 (`\label{thm:main1}`, Section 3, tail-series, $B_0 = \max(B / 2, 1)$
    unification, and $R \le \ln(36 A) B_0^2$ constant absorption):
    `Papers.arxiv_2205_04141.two_mul_exp_one_mul_tsum_sqrt_mul_exp_le`,
    `Papers.arxiv_2205_04141.inv_nat_mul_tail_bound_le_unified_exp`,
    `Papers.arxiv_2205_04141.unified_exp_le_eps_of_ge`,
    `Papers.arxiv_2205_04141.nat_ceil_bound_le_three_mul_const`,
    `Papers.arxiv_2205_04141.exists_nat_unified_exp_le_eps`,
    `Papers.arxiv_2205_04141.exists_nat_inv_mul_two_exp_tsum_le_eps`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_04141

open MeasureTheory Set

/-! ### Square-root stretched-exponential summability and series-integral comparison -/

/-- For all `A, B > 0`, the sequence `k ↦ √k * exp (-((k / A) ^ (1 / B)))` is summable over `ℕ`. -/
theorem summable_nat_sqrt_mul_exp_neg_div_rpow {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Summable (fun k : ℕ ↦ Real.sqrt k * Real.exp (-(((k : ℝ) / A) ^ (1 / B)))) := by
  simpa only [Real.sqrt_eq_rpow] using
    Real.summable_nat_rpow_mul_exp_neg_div_rpow (by positivity : (0 : ℝ) ≤ 1 / 2) hA hB

/-- For all `A, B > 0` and `n : ℕ`, the shifted sequence
`k ↦ √(n + k) * exp (-(((n + k) / A) ^ (1 / B)))` is summable over `ℕ`. -/
theorem summable_nat_add_sqrt_mul_exp_neg_div_rpow {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (n : ℕ) :
    Summable (fun k : ℕ ↦ Real.sqrt (n + k : ℕ) *
      Real.exp (-((((n + k : ℕ) : ℝ) / A) ^ (1 / B)))) := by
  simpa only [Real.sqrt_eq_rpow] using
    Real.summable_nat_add_rpow_mul_exp_neg_div_rpow (by positivity : (0 : ℝ) ≤ 1 / 2) hA hB n

/-- For all `A, B > 0` and real `n ≥ A * (B / 2) ^ B`, the shifted series
`∑' k : ℕ, (n + 1 + k) ^ (1 / 2) * exp (-(((n + 1 + k) / A) ^ (1 / B)))` is bounded above by the
tail integral `∫ t in (n, ∞), t ^ (1 / 2) * exp (-((t / A) ^ (1 / B)))`. -/
theorem tsum_add_one_rpow_one_half_mul_exp_le_integral {A B n : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hn : A * (B / 2) ^ B ≤ n) :
    ∑' k : ℕ, (n + 1 + (k : ℝ)) ^ (1 / 2 : ℝ) *
        Real.exp (-(((n + 1 + (k : ℝ)) / A) ^ (1 / B))) ≤
      ∫ t in Set.Ioi n, t ^ (1 / 2 : ℝ) * Real.exp (-((t / A) ^ (1 / B))) := by
  have hn' : A * ((1 / 2 : ℝ) * B) ^ B ≤ n := by
    simpa only [one_div_mul_eq_div] using hn
  exact Real.tsum_add_one_rpow_mul_exp_neg_div_rpow_le_integral (by norm_num) hA hB hn'

/-- For all `A, B > 0` and `n : ℕ` satisfying `A * (B / 2) ^ B ≤ (n : ℝ)`,
`∑' k : ℕ, (n + 1 + k) ^ (1 / 2) * exp (-(((n + 1 + k) / A) ^ (1 / B)))` is bounded above by
`∫ t in (n, ∞), t ^ (1 / 2) * exp (-((t / A) ^ (1 / B)))`. -/
theorem tsum_nat_add_one_rpow_one_half_mul_exp_le_integral {A B : ℝ} {n : ℕ} (hA : 0 < A)
    (hB : 0 < B) (hn : A * (B / 2) ^ B ≤ (n : ℝ)) :
    ∑' k : ℕ, ((n + 1 + k : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-((((n + 1 + k : ℕ) : ℝ) / A) ^ (1 / B))) ≤
      ∫ t in Set.Ioi (n : ℝ), t ^ (1 / 2 : ℝ) * Real.exp (-((t / A) ^ (1 / B))) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    tsum_add_one_rpow_one_half_mul_exp_le_integral hA hB hn

/-- Square-root formulation of `tsum_nat_add_one_rpow_one_half_mul_exp_le_integral`: for all
`A, B > 0` and `n : ℕ` with `A * (B / 2) ^ B ≤ (n : ℝ)`,
`∑' k : ℕ, √(n + 1 + k) * exp (-(((n + 1 + k) / A) ^ (1 / B)))` is bounded above by
`∫ t in (n, ∞), t ^ (1 / 2) * exp (-((t / A) ^ (1 / B)))`. -/
theorem tsum_nat_add_one_sqrt_mul_exp_le_integral {A B : ℝ} {n : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hn : A * (B / 2) ^ B ≤ (n : ℝ)) :
    ∑' k : ℕ, Real.sqrt (n + 1 + k : ℕ) *
        Real.exp (-((((n + 1 + k : ℕ) : ℝ) / A) ^ (1 / B))) ≤
      ∫ t in Set.Ioi (n : ℝ), t ^ (1 / 2 : ℝ) * Real.exp (-((t / A) ^ (1 / B))) := by
  simpa only [Real.sqrt_eq_rpow] using
    tsum_nat_add_one_rpow_one_half_mul_exp_le_integral hA hB hn

/-! ### Stretched-exponential tail integral upper bounds -/

/-- For all `A, B > 0` and real `n ≥ A * max (3 * B / 2) 1 ^ B`, the tail integral
`∫ t in (n, ∞), t ^ (1 / 2) * exp (-((t / A) ^ (1 / B)))` is bounded above by
`A ^ (1 / B) * B * max (3 * B / 2) 1 * n ^ (3 / 2 - 1 / B) * exp (-((n / A) ^ (1 / B)))`. -/
theorem integral_Ioi_rpow_one_half_mul_exp_le {A B n : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hn : A * max (3 * B / 2) 1 ^ B ≤ n) :
    ∫ t in Set.Ioi n, t ^ (1 / 2 : ℝ) * Real.exp (-((t / A) ^ (1 / B))) ≤
      A ^ (1 / B) * B * max (3 * B / 2) 1 * n ^ (3 / 2 - 1 / B) *
        Real.exp (-((n / A) ^ (1 / B))) := by
  have h1 : ((1 / 2 : ℝ) + 1) * B = 3 * B / 2 := by ring
  have h2 : (1 / 2 : ℝ) + 1 - 1 / B = 3 / 2 - 1 / B := by ring
  have hn' : A * max (((1 / 2 : ℝ) + 1) * B) 1 ^ B ≤ n := by rwa [h1]
  simpa only [h1, h2] using
    Real.integral_Ioi_rpow_mul_exp_neg_div_rpow_le (1 / 2 : ℝ) hA hB hn'

/-- Natural-number specialization of `integral_Ioi_rpow_one_half_mul_exp_le`: for all `A, B > 0`
and `n : ℕ` with `A * max (3 * B / 2) 1 ^ B ≤ (n : ℝ)`,
`∫ t in (n, ∞), t ^ (1 / 2) * exp (-((t / A) ^ (1 / B)))` is bounded above by
`A ^ (1 / B) * B * max (3 * B / 2) 1 * n ^ (3 / 2 - 1 / B) * exp (-((n / A) ^ (1 / B)))`. -/
theorem integral_Ioi_nat_rpow_one_half_mul_exp_le {A B : ℝ} {n : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hn : A * max (3 * B / 2) 1 ^ B ≤ (n : ℝ)) :
    ∫ t in Set.Ioi (n : ℝ), t ^ (1 / 2 : ℝ) * Real.exp (-((t / A) ^ (1 / B))) ≤
      A ^ (1 / B) * B * max (3 * B / 2) 1 * (n : ℝ) ^ (3 / 2 - 1 / B) *
        Real.exp (-(((n : ℝ) / A) ^ (1 / B))) :=
  integral_Ioi_rpow_one_half_mul_exp_le hA hB hn

/-! ### Exponential-power absorption -/

/-- Exponential-power trade-off: for all `A, B, n, δ, u > 0`,
`n ^ u * exp (-((n / A) ^ (1 / B)))` is bounded above by
`A ^ u * δ ^ (-(u * B)) * exp ((u * B * δ - 1) * (n / A) ^ (1 / B))`. -/
theorem rpow_mul_exp_neg_div_rpow_le {A B n δ u : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hn : 0 < n) (hδ : 0 < δ) (hu : 0 < u) :
    n ^ u * Real.exp (-((n / A) ^ (1 / B))) ≤
      A ^ u * δ ^ (-(u * B)) * Real.exp ((u * B * δ - 1) * (n / A) ^ (1 / B)) :=
  Real.rpow_mul_exp_neg_div_rpow_le hA hB hn hδ hu

/-- Natural-number exponential-power trade-off: for all `A, B, δ, u > 0` and `n : ℕ` with `0 < n`,
`(n : ℝ) ^ u * exp (-(((n : ℝ) / A) ^ (1 / B)))` is bounded above by
`A ^ u * δ ^ (-u * B) * exp ((u * B * δ - 1) * ((n : ℝ) / A) ^ (1 / B))`. -/
theorem nat_rpow_mul_exp_neg_div_rpow_le {A B δ u : ℝ} {n : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hn : 0 < n) (hδ : 0 < δ) (hu : 0 < u) :
    (n : ℝ) ^ u * Real.exp (-(((n : ℝ) / A) ^ (1 / B))) ≤
      A ^ u * δ ^ (-u * B) * Real.exp ((u * B * δ - 1) * ((n : ℝ) / A) ^ (1 / B)) := by
  simpa only [neg_mul] using rpow_mul_exp_neg_div_rpow_le hA hB (Nat.cast_pos.2 hn) hδ hu

/-! ### Combined tail-series, unified `max (B / 2) 1` decay, and constant-absorption estimates -/

/-- For all `A, B > 0` and `n : ℕ` satisfying `A * max (3 * B / 2) 1 ^ B + 1 ≤ (n : ℝ)`,
`2 * exp 1 * ∑' k : ℕ, √(n + k) * exp (-(((n + k) / A) ^ (1 / B)))` is bounded above by
`6 * A ^ (1 / B) * B * max (3 * B / 2) 1 * (n - 1) ^ (3 / 2 - 1 / B) *`
`exp (-(((n - 1) / A) ^ (1 / B)))`. -/
theorem two_mul_exp_one_mul_tsum_sqrt_mul_exp_le {A B : ℝ} {n : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hn : A * max (3 * B / 2) 1 ^ B + 1 ≤ (n : ℝ)) :
    2 * Real.exp 1 *
        ∑' k : ℕ, Real.sqrt (n + k : ℕ) * Real.exp (-((((n + k : ℕ) : ℝ) / A) ^ (1 / B))) ≤
      6 * A ^ (1 / B) * B * max (3 * B / 2) 1 * ((n - 1 : ℕ) : ℝ) ^ (3 / 2 - 1 / B) *
        Real.exp (-((((n - 1 : ℕ) : ℝ) / A) ^ (1 / B))) := by
  set M : ℝ := max (3 * B / 2) 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hAMB_pos : 0 < A * M ^ B := mul_pos hA (Real.rpow_pos_of_pos hM_pos B)
  have hn1_lt : (1 : ℝ) < (n : ℝ) := by linarith
  have hn1 : 1 ≤ n := (Nat.one_lt_cast.1 hn1_lt).le
  set m : ℕ := n - 1
  have hm_succ : m + 1 = n := Nat.sub_add_cancel hn1
  have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by simp [m, Nat.cast_sub hn1]
  have hm_ge_M : A * M ^ B ≤ (m : ℝ) := by linarith
  have hB2_le_M : B / 2 ≤ M := (by linarith : B / 2 ≤ 3 * B / 2).trans (le_max_left _ _)
  have hm_ge_B2 : A * (B / 2) ^ B ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hB2_le_M hB.le) hA.le).trans
      hm_ge_M
  have hshift :
      (∑' k : ℕ, Real.sqrt (n + k : ℕ) * Real.exp (-((((n + k : ℕ) : ℝ) / A) ^ (1 / B)))) =
        ∑' k : ℕ, Real.sqrt (m + 1 + k : ℕ) *
          Real.exp (-((((m + 1 + k : ℕ) : ℝ) / A) ^ (1 / B))) := by
    simp only [hm_succ]
  have htail :
      ∑' k : ℕ, Real.sqrt (n + k : ℕ) * Real.exp (-((((n + k : ℕ) : ℝ) / A) ^ (1 / B))) ≤
        A ^ (1 / B) * B * M * (m : ℝ) ^ (3 / 2 - 1 / B) *
          Real.exp (-(((m : ℝ) / A) ^ (1 / B))) := by
    rw [hshift]
    exact (tsum_nat_add_one_sqrt_mul_exp_le_integral hA hB hm_ge_B2).trans
      (integral_Ioi_nat_rpow_one_half_mul_exp_le hA hB hm_ge_M)
  have h2e : 2 * Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
  have hsum_nonneg :
      0 ≤ ∑' k : ℕ, Real.sqrt (n + k : ℕ) * Real.exp (-((((n + k : ℕ) : ℝ) / A) ^ (1 / B))) :=
    tsum_nonneg fun _ ↦ by positivity
  have hmul := mul_le_mul h2e htail hsum_nonneg (by positivity)
  exact hmul.trans_eq (by ring)

/-- Unified `B₀ = max (B / 2) 1` upper bound on the `n⁻¹`-weighted stretched-exponential tail
across all `1 ≤ A`, `0 < B`, and `n : ℕ` with `A * max (3 * B / 2) 1 ^ B + 1 ≤ (n : ℝ)`:
`(n : ℝ)⁻¹ * (6 * A ^ (1 / B) * B * max (3 * B / 2) 1 * (n - 1) ^ (3 / 2 - 1 / B) *`
`exp (-(((n - 1) / A) ^ (1 / B))))` is at most
`36 * A ^ (1 / 2) * max (B / 2) 1 ^ (max (B / 2) 1 + 1) *`
`exp (-(1 / max (B / 2) 1) * (((n - 1) / A) ^ (1 / B)))`. -/
theorem inv_nat_mul_tail_bound_le_unified_exp {A B : ℝ} {n : ℕ} (hA : 1 ≤ A) (hB : 0 < B)
    (hn : A * max (3 * B / 2) 1 ^ B + 1 ≤ (n : ℝ)) :
    (n : ℝ)⁻¹ *
        (6 * A ^ (1 / B) * B * max (3 * B / 2) 1 * ((n - 1 : ℕ) : ℝ) ^ (3 / 2 - 1 / B) *
          Real.exp (-((((n - 1 : ℕ) : ℝ) / A) ^ (1 / B)))) ≤
      36 * A ^ (1 / 2 : ℝ) * max (B / 2) 1 ^ (max (B / 2) 1 + 1) *
        Real.exp (-(1 / max (B / 2) 1) * (((n - 1 : ℕ) : ℝ) / A) ^ (1 / B)) := by
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  set M : ℝ := max (3 * B / 2) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hAMB_ge_A : A ≤ A * M ^ B :=
    le_mul_of_one_le_right hA_pos.le (Real.one_le_rpow hM1 hB.le)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by linarith
  have hn1 : 1 ≤ n := by
    have hn2_nat : 2 ≤ n := by exact_mod_cast hn2
    omega
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_eq : m = (n : ℝ) - 1 := by simp [m, Nat.cast_sub hn1]
  have hm_ge_A : A ≤ m := by linarith
  have hm_pos : 0 < m := hA_pos.trans_le hm_ge_A
  have hm_le_n : m ≤ (n : ℝ) := by linarith
  have hstep1 :
      (n : ℝ)⁻¹ *
          (6 * A ^ (1 / B) * B * M * m ^ (3 / 2 - 1 / B) * Real.exp (-((m / A) ^ (1 / B)))) ≤
        6 * A ^ (1 / B) * B * M * m ^ (1 / 2 - 1 / B) * Real.exp (-((m / A) ^ (1 / B))) := by
    have hinv : (n : ℝ)⁻¹ ≤ m⁻¹ := inv_anti₀ hm_pos hm_le_n
    have hm_pow : m⁻¹ * m ^ (3 / 2 - 1 / B) = m ^ (1 / 2 - 1 / B) := by
      rw [← Real.rpow_neg_one m, ← Real.rpow_add hm_pos]
      congr 1
      ring
    have hfac_nonneg :
        0 ≤ 6 * A ^ (1 / B) * B * M * m ^ (3 / 2 - 1 / B) * Real.exp (-((m / A) ^ (1 / B))) := by
      positivity
    calc
      (n : ℝ)⁻¹ *
          (6 * A ^ (1 / B) * B * M * m ^ (3 / 2 - 1 / B) * Real.exp (-((m / A) ^ (1 / B))))
        ≤ m⁻¹ *
          (6 * A ^ (1 / B) * B * M * m ^ (3 / 2 - 1 / B) * Real.exp (-((m / A) ^ (1 / B)))) :=
        mul_le_mul_of_nonneg_right hinv hfac_nonneg
      _ = 6 * A ^ (1 / B) * B * M * (m⁻¹ * m ^ (3 / 2 - 1 / B)) *
          Real.exp (-((m / A) ^ (1 / B))) := by ring
      _ = 6 * A ^ (1 / B) * B * M * m ^ (1 / 2 - 1 / B) *
          Real.exp (-((m / A) ^ (1 / B))) := by rw [hm_pow]
  refine hstep1.trans ?_
  rcases le_or_gt B 2 with hB2 | hB2
  · have hB0 : max (B / 2) 1 = 1 := max_eq_right (by linarith)
    rw [hB0, Real.one_rpow, mul_one, div_self one_ne_zero, neg_one_mul]
    have hexp_nonpos : 1 / 2 - 1 / B ≤ 0 := by
      have hdiv : (1 : ℝ) / 2 ≤ 1 / B := one_div_le_one_div_of_le hB hB2
      linarith
    have hm_rpow : m ^ (1 / 2 - 1 / B) ≤ A ^ (1 / 2 - 1 / B) :=
      Real.rpow_le_rpow_of_nonpos hA_pos hm_ge_A hexp_nonpos
    have hA_comb : A ^ (1 / B) * A ^ (1 / 2 - 1 / B) = A ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hA_pos]
      congr 1
      ring
    have hM_le : M ≤ 3 := max_le (by linarith) (by norm_num)
    have h6BM : 6 * B * M ≤ 36 := by nlinarith
    calc
      6 * A ^ (1 / B) * B * M * m ^ (1 / 2 - 1 / B) * Real.exp (-((m / A) ^ (1 / B)))
        ≤ 6 * A ^ (1 / B) * B * M * A ^ (1 / 2 - 1 / B) * Real.exp (-((m / A) ^ (1 / B))) := by
          gcongr
      _ = (6 * B * M) * (A ^ (1 / B) * A ^ (1 / 2 - 1 / B)) *
          Real.exp (-((m / A) ^ (1 / B))) := by ring
      _ = (6 * B * M) * A ^ (1 / 2 : ℝ) * Real.exp (-((m / A) ^ (1 / B))) := by rw [hA_comb]
      _ ≤ 36 * A ^ (1 / 2 : ℝ) * Real.exp (-((m / A) ^ (1 / B))) := by gcongr
  · have hB0 : max (B / 2) 1 = B / 2 := max_eq_left (by linarith)
    have hM_eq : M = 3 * B / 2 := max_eq_left (by linarith)
    rw [hB0, hM_eq]
    set u : ℝ := 1 / 2 - 1 / B
    have hu : 0 < u := by
      have hdiv : 1 / B < (1 : ℝ) / 2 := one_div_lt_one_div_of_lt zero_lt_two hB2
      dsimp only [u]
      linarith
    set δ : ℝ := 2 / B
    have hδ : 0 < δ := by positivity
    have habs := rpow_mul_exp_neg_div_rpow_le hA_pos hB hm_pos hδ hu
    have hfac_nonneg : 0 ≤ 6 * A ^ (1 / B) * B * (3 * B / 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left habs hfac_nonneg
    have hlhs :
        6 * A ^ (1 / B) * B * (3 * B / 2) *
            (m ^ u * Real.exp (-((m / A) ^ (1 / B)))) =
          6 * A ^ (1 / B) * B * (3 * B / 2) * m ^ u * Real.exp (-((m / A) ^ (1 / B))) := by ring
    rw [hlhs] at hmul
    refine hmul.trans_eq ?_
    have hA_comb : A ^ (1 / B) * A ^ u = A ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hA_pos]
      dsimp only [u]
      congr 1
      ring
    have huB : u * B = B / 2 - 1 := by
      dsimp only [u]
      field_simp [hB.ne']
    have hδ_pow : δ ^ (-(u * B)) = (B / 2) ^ (B / 2 - 1) := by
      rw [huB, show δ = (B / 2)⁻¹ from (inv_div B 2).symm, Real.inv_rpow (by positivity),
        Real.rpow_neg (by positivity), inv_inv]
    have hB_comb : 6 * B * (3 * B / 2) * (B / 2) ^ (B / 2 - 1) =
        36 * (B / 2) ^ (B / 2 + 1) := by
      have hsq : 6 * B * (3 * B / 2) = 36 * (B / 2) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      rw [hsq, mul_assoc, ← Real.rpow_add (by positivity)]
      congr 2
      ring
    have hexp_coeff : u * B * δ - 1 = -(1 / (B / 2)) := by
      dsimp only [u, δ]
      field_simp [hB.ne']
      ring
    calc
      6 * A ^ (1 / B) * B * (3 * B / 2) *
          (A ^ u * δ ^ (-(u * B)) * Real.exp ((u * B * δ - 1) * (m / A) ^ (1 / B)))
        = (6 * B * (3 * B / 2) * δ ^ (-(u * B))) * (A ^ (1 / B) * A ^ u) *
            Real.exp ((u * B * δ - 1) * (m / A) ^ (1 / B)) := by ring
      _ = 36 * (B / 2) ^ (B / 2 + 1) * A ^ (1 / 2 : ℝ) *
            Real.exp (-(1 / (B / 2)) * (m / A) ^ (1 / B)) := by
          rw [hδ_pow, hB_comb, hA_comb, hexp_coeff]
      _ = 36 * A ^ (1 / 2 : ℝ) * (B / 2) ^ (B / 2 + 1) *
            Real.exp (-(1 / (B / 2)) * (m / A) ^ (1 / B)) := by ring

private lemma three_lt_log_thirty_six : (3 : ℝ) < Real.log 36 := by
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp2 : Real.exp 1 * Real.exp 1 < 9 := by nlinarith
  have hexp3 : Real.exp 3 < 36 := by
    have h3 : (3 : ℝ) = 1 + 1 + 1 := by norm_num
    rw [h3, Real.exp_add, Real.exp_add]
    nlinarith
  rw [← Real.log_exp 3]
  exact Real.log_lt_log (Real.exp_pos 3) hexp3

/-- For `1 ≤ A`, `0 < B`, and `0 < ε < 1`, if `n : ℕ` satisfies
`A * max (B / 2) 1 ^ B * (log (36 * A ^ (1 / 2) * max (B / 2) 1 ^ (max (B / 2) 1 + 1) * ε⁻¹)) ^ B`
`+ 1 ≤ (n : ℝ)`, then the unified exponential bound is at most `ε`. -/
theorem unified_exp_le_eps_of_ge {A B ε : ℝ} {n : ℕ} (hA : 1 ≤ A) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε < 1)
    (hn : A * max (B / 2) 1 ^ B *
        (Real.log (36 * A ^ (1 / 2 : ℝ) * max (B / 2) 1 ^ (max (B / 2) 1 + 1) * ε⁻¹)) ^ B + 1 ≤
      (n : ℝ)) :
    36 * A ^ (1 / 2 : ℝ) * max (B / 2) 1 ^ (max (B / 2) 1 + 1) *
        Real.exp (-(1 / max (B / 2) 1) * (((n - 1 : ℕ) : ℝ) / A) ^ (1 / B)) ≤ ε := by
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  set B₀ : ℝ := max (B / 2) 1
  have hB₀1 : 1 ≤ B₀ := le_max_right _ _
  have hB₀_pos : 0 < B₀ := zero_lt_one.trans_le hB₀1
  set K : ℝ := 36 * A ^ (1 / 2 : ℝ) * B₀ ^ (B₀ + 1)
  have hK36 : 36 ≤ K := by
    have hA12 : 1 ≤ A ^ (1 / 2 : ℝ) := Real.one_le_rpow hA (by norm_num)
    have hB₀pow : 1 ≤ B₀ ^ (B₀ + 1) := Real.one_le_rpow hB₀1 (by linarith)
    have hprod : 1 ≤ A ^ (1 / 2 : ℝ) * B₀ ^ (B₀ + 1) :=
      one_le_mul_of_one_le_of_one_le hA12 hB₀pow
    dsimp only [K]
    nlinarith
  have hK_pos : 0 < K := by linarith
  have hε_inv : 1 < ε⁻¹ := (one_lt_inv₀ hε).2 hε1
  have hKε : 36 < K * ε⁻¹ := by nlinarith
  have hlog_gt3 : 3 < Real.log (K * ε⁻¹) :=
    three_lt_log_thirty_six.trans (Real.log_lt_log (by norm_num) hKε)
  have hlog_pos : 0 < Real.log (K * ε⁻¹) := by linarith
  have hterm_ge1 : 1 ≤ A * B₀ ^ B * (Real.log (K * ε⁻¹)) ^ B := by
    have h1 : 1 ≤ B₀ ^ B := Real.one_le_rpow hB₀1 hB.le
    have h2 : 1 ≤ (Real.log (K * ε⁻¹)) ^ B := Real.one_le_rpow (by linarith) hB.le
    have h12 : 1 ≤ B₀ ^ B * (Real.log (K * ε⁻¹)) ^ B := one_le_mul_of_one_le_of_one_le h1 h2
    nlinarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by linarith
  have hn1 : 1 ≤ n := by
    have hn2_nat : 2 ≤ n := by exact_mod_cast hn2
    omega
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_eq : m = (n : ℝ) - 1 := by simp [m, Nat.cast_sub hn1]
  have hm_ge : A * (B₀ * Real.log (K * ε⁻¹)) ^ B ≤ m := by
    rw [Real.mul_rpow hB₀_pos.le hlog_pos.le, ← mul_assoc]
    linarith
  have hmA : (B₀ * Real.log (K * ε⁻¹)) ^ B ≤ m / A := (le_div_iff₀' hA_pos).2 hm_ge
  have hm_rpow : B₀ * Real.log (K * ε⁻¹) ≤ (m / A) ^ (1 / B) := by
    have hlhs : ((B₀ * Real.log (K * ε⁻¹)) ^ B) ^ (1 / B) = B₀ * Real.log (K * ε⁻¹) := by
      rw [← Real.rpow_mul (mul_pos hB₀_pos hlog_pos).le, mul_one_div_cancel hB.ne', Real.rpow_one]
    rw [← hlhs]
    exact Real.rpow_le_rpow (by positivity) hmA (one_div_pos.2 hB).le
  have hexp_arg : -(1 / B₀) * (m / A) ^ (1 / B) ≤ -Real.log (K * ε⁻¹) := by
    have hdiv : Real.log (K * ε⁻¹) ≤ (1 / B₀) * (m / A) ^ (1 / B) := by
      rw [one_div_mul_eq_div, le_div_iff₀' hB₀_pos]
      exact hm_rpow
    linarith
  have hexp_le : Real.exp (-(1 / B₀) * (m / A) ^ (1 / B)) ≤ (K * ε⁻¹)⁻¹ := by
    calc
      Real.exp (-(1 / B₀) * (m / A) ^ (1 / B))
        ≤ Real.exp (-Real.log (K * ε⁻¹)) := Real.exp_le_exp.2 hexp_arg
      _ = (K * ε⁻¹)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log (mul_pos hK_pos (inv_pos.2 hε))]
  calc
    K * Real.exp (-(1 / B₀) * (m / A) ^ (1 / B))
      ≤ K * (K * ε⁻¹)⁻¹ := mul_le_mul_of_nonneg_left hexp_le hK_pos.le
    _ = ε := by field_simp [hK_pos.ne', hε.ne']

private lemma max_div_two_one_cube_le {B : ℝ} (hB : 0 < B) :
    max (B / 2) 1 ^ 3 ≤ 1 + B ^ 3 := by
  rcases le_total (B / 2) 1 with h | h
  · rw [max_eq_right h]
    have hB3 : 0 < B ^ 3 := by positivity
    linarith
  · rw [max_eq_left h]
    have hB3 : 0 < B ^ 3 := by positivity
    nlinarith

private lemma max_div_two_one_mul_log_le {A B ε : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε < 1) :
    max (B / 2) 1 *
        Real.log (36 * A ^ (1 / 2 : ℝ) * max (B / 2) 1 ^ (max (B / 2) 1 + 1) * ε⁻¹) ≤
      Real.log (36 * A) * (1 + B ^ 3) * (1 + Real.log ε⁻¹) := by
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  set B₀ : ℝ := max (B / 2) 1
  have hB₀1 : 1 ≤ B₀ := le_max_right _ _
  have hB₀_pos : 0 < B₀ := zero_lt_one.trans_le hB₀1
  have hA12_pos : 0 < A ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hA_pos _
  have hB₀pow_pos : 0 < B₀ ^ (B₀ + 1) := Real.rpow_pos_of_pos hB₀_pos _
  have hε_inv_gt1 : 1 < ε⁻¹ := (one_lt_inv₀ hε).2 hε1
  have hε_inv_pos : 0 < ε⁻¹ := zero_lt_one.trans hε_inv_gt1
  have hlog_split :
      Real.log (36 * A ^ (1 / 2 : ℝ) * B₀ ^ (B₀ + 1) * ε⁻¹) =
        (Real.log 36 + (1 / 2 : ℝ) * Real.log A + (B₀ + 1) * Real.log B₀) + Real.log ε⁻¹ := by
    rw [Real.log_mul (by positivity) hε_inv_pos.ne',
      Real.log_mul (by positivity) hB₀pow_pos.ne',
      Real.log_mul (by norm_num) hA12_pos.ne',
      Real.log_rpow hA_pos, Real.log_rpow hB₀_pos]
  set R : ℝ := Real.log 36 + (1 / 2 : ℝ) * Real.log A + (B₀ + 1) * Real.log B₀
  have hlog36 : 3 < Real.log 36 := three_lt_log_thirty_six
  have hlogA_nonneg : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlogB₀_nonneg : 0 ≤ Real.log B₀ := Real.log_nonneg hB₀1
  have hR_ge1 : 1 ≤ R := by
    have hterm : 0 ≤ (B₀ + 1) * Real.log B₀ := mul_nonneg (by linarith) hlogB₀_nonneg
    dsimp only [R]
    linarith
  have hlog_eps_nonneg : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg hε_inv_gt1.le
  have hR_eps : R + Real.log ε⁻¹ ≤ R * (1 + Real.log ε⁻¹) := by nlinarith
  have hlog36A : Real.log 36 + Real.log A = Real.log (36 * A) :=
    (Real.log_mul (by norm_num) hA_pos.ne').symm
  have hlog36A_gt3 : 3 < Real.log (36 * A) := by linarith
  have hB₀_log : (B₀ + 1) * Real.log B₀ ≤ B₀ ^ 2 - 1 := by
    have hsub : Real.log B₀ ≤ B₀ - 1 := Real.log_le_sub_one_of_pos hB₀_pos
    have hmul := mul_le_mul_of_nonneg_left hsub (by linarith : 0 ≤ B₀ + 1)
    linarith
  have hB₀_sq_ge1 : 0 ≤ B₀ ^ 2 - 1 := by nlinarith
  have hR_le : R ≤ Real.log (36 * A) * B₀ ^ 2 := by
    have h1 : R ≤ Real.log (36 * A) + (B₀ ^ 2 - 1) := by
      dsimp only [R]
      linarith
    nlinarith
  have hB₀_R : B₀ * R ≤ Real.log (36 * A) * (1 + B ^ 3) := by
    have hcube : B₀ ^ 3 ≤ 1 + B ^ 3 := max_div_two_one_cube_le hB
    calc
      B₀ * R ≤ B₀ * (Real.log (36 * A) * B₀ ^ 2) :=
        mul_le_mul_of_nonneg_left hR_le hB₀_pos.le
      _ = Real.log (36 * A) * B₀ ^ 3 := by ring
      _ ≤ Real.log (36 * A) * (1 + B ^ 3) :=
        mul_le_mul_of_nonneg_left hcube (by linarith)
  rw [hlog_split]
  calc
    B₀ * (R + Real.log ε⁻¹)
      ≤ B₀ * (R * (1 + Real.log ε⁻¹)) := mul_le_mul_of_nonneg_left hR_eps hB₀_pos.le
    _ = (B₀ * R) * (1 + Real.log ε⁻¹) := by ring
    _ ≤ Real.log (36 * A) * (1 + B ^ 3) * (1 + Real.log ε⁻¹) :=
      mul_le_mul_of_nonneg_right hB₀_R (by linarith)

/-- Constant-absorption ceiling inequality: for all `1 ≤ A`, `0 < B`, `0 < ε < 1`, and `b : ℕ`,
multiplying `b` by the ceiling of the maximum of the `ε`-threshold and the tail-comparison
threshold `A * max (3 * B / 2) 1 ^ B + 1` is bounded above by
`3 * b * A * (log (36 * A) * (1 + B ^ 3)) ^ B * (1 + log ε⁻¹) ^ B`. -/
theorem nat_ceil_bound_le_three_mul_const {A B ε : ℝ} (b : ℕ) (hA : 1 ≤ A) (hB : 0 < B)
    (hε : 0 < ε) (hε1 : ε < 1) :
    ((b *
        ⌈max
          (A * max (B / 2) 1 ^ B *
              (Real.log (36 * A ^ (1 / 2 : ℝ) *
                max (B / 2) 1 ^ (max (B / 2) 1 + 1) * ε⁻¹)) ^ B + 1)
          (A * max (3 * B / 2) 1 ^ B + 1)⌉₊ : ℕ) : ℝ) ≤
      3 * (b : ℝ) * A * (Real.log (36 * A) * (1 + B ^ 3)) ^ B * (1 + Real.log ε⁻¹) ^ B := by
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  set B₀ : ℝ := max (B / 2) 1
  have hB₀1 : 1 ≤ B₀ := le_max_right _ _
  have hB₀_pos : 0 < B₀ := zero_lt_one.trans_le hB₀1
  set K : ℝ := 36 * A ^ (1 / 2 : ℝ) * B₀ ^ (B₀ + 1)
  have hK36 : 36 ≤ K := by
    have hA12 : 1 ≤ A ^ (1 / 2 : ℝ) := Real.one_le_rpow hA (by norm_num)
    have hB₀pow : 1 ≤ B₀ ^ (B₀ + 1) := Real.one_le_rpow hB₀1 (by linarith)
    have hprod : 1 ≤ A ^ (1 / 2 : ℝ) * B₀ ^ (B₀ + 1) :=
      one_le_mul_of_one_le_of_one_le hA12 hB₀pow
    dsimp only [K]
    nlinarith
  have hε_inv : 1 < ε⁻¹ := (one_lt_inv₀ hε).2 hε1
  have hKε : 36 < K * ε⁻¹ := by nlinarith
  have hlog_gt3 : 3 < Real.log (K * ε⁻¹) :=
    three_lt_log_thirty_six.trans (Real.log_lt_log (by norm_num) hKε)
  have hlog_pos : 0 < Real.log (K * ε⁻¹) := by linarith
  set Y₁ : ℝ := A * B₀ ^ B * (Real.log (K * ε⁻¹)) ^ B
  set Y₂ : ℝ := A * max (3 * B / 2) 1 ^ B
  have hY₁_ge1 : 1 ≤ Y₁ := by
    have h1 : 1 ≤ B₀ ^ B := Real.one_le_rpow hB₀1 hB.le
    have h2 : 1 ≤ (Real.log (K * ε⁻¹)) ^ B := Real.one_le_rpow (by linarith) hB.le
    have h12 : 1 ≤ B₀ ^ B * (Real.log (K * ε⁻¹)) ^ B := one_le_mul_of_one_le_of_one_le h1 h2
    dsimp only [Y₁]
    nlinarith
  have hY₂_ge1 : 1 ≤ Y₂ := by
    have h1 : 1 ≤ max (3 * B / 2) 1 ^ B := Real.one_le_rpow (le_max_right _ _) hB.le
    dsimp only [Y₂]
    nlinarith
  set L : ℝ := Real.log (36 * A) * (1 + B ^ 3) * (1 + Real.log ε⁻¹)
  have hlog36A_gt3 : 3 < Real.log (36 * A) := by
    have hlog36 : 3 < Real.log 36 := three_lt_log_thirty_six
    have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
    have hmul : Real.log (36 * A) = Real.log 36 + Real.log A :=
      Real.log_mul (by norm_num) hA_pos.ne'
    linarith
  have hlog_eps_nonneg : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg hε_inv.le
  have hY₁_le : Y₁ ≤ A * L ^ B := by
    have hbase : B₀ * Real.log (K * ε⁻¹) ≤ L := max_div_two_one_mul_log_le hA hB hε hε1
    have hrpow : (B₀ * Real.log (K * ε⁻¹)) ^ B ≤ L ^ B :=
      Real.rpow_le_rpow (by positivity) hbase hB.le
    calc
      Y₁ = A * (B₀ * Real.log (K * ε⁻¹)) ^ B := by
        dsimp only [Y₁]
        rw [Real.mul_rpow hB₀_pos.le hlog_pos.le, mul_assoc]
      _ ≤ A * L ^ B := mul_le_mul_of_nonneg_left hrpow hA_pos.le
  have hY₂_le : Y₂ ≤ A * L ^ B := by
    have hM_le_3B₀ : max (3 * B / 2) 1 ≤ 3 * B₀ := by
      have hB2 : B / 2 ≤ B₀ := le_max_left _ _
      exact max_le (by linarith) (by linarith)
    have hB₀_le_cube : B₀ ≤ 1 + B ^ 3 := by
      have h1 : B₀ ≤ B₀ ^ 3 := by nlinarith [sq_nonneg B₀]
      exact h1.trans (max_div_two_one_cube_le hB)
    have hbase : max (3 * B / 2) 1 ≤ L := by
      have hprod : 3 * B₀ ≤ Real.log (36 * A) * (1 + B ^ 3) := by nlinarith
      have h1 : Real.log (36 * A) * (1 + B ^ 3) ≤ L := by
        dsimp only [L]
        nlinarith
      exact (hM_le_3B₀.trans hprod).trans h1
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hB.le) hA_pos.le
  set x : ℝ := max (Y₁ + 1) (Y₂ + 1)
  have hx_nonneg : 0 ≤ x := by
    have : 0 ≤ Y₁ + 1 := by linarith
    exact this.trans (le_max_left _ _)
  have hceil_lt : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_nonneg).le
  have hx_bound : x + 1 ≤ 3 * A * L ^ B := by
    rcases le_total (Y₁ + 1) (Y₂ + 1) with hmax | hmax
    · rw [show x = Y₂ + 1 from max_eq_right hmax]
      linarith
    · rw [show x = Y₁ + 1 from max_eq_left hmax]
      linarith
  have hceil_bound : (⌈x⌉₊ : ℝ) ≤ 3 * A * L ^ B := hceil_lt.trans hx_bound
  have hL_rpow : L ^ B = (Real.log (36 * A) * (1 + B ^ 3)) ^ B * (1 + Real.log ε⁻¹) ^ B := by
    dsimp only [L]
    exact Real.mul_rpow (by positivity) (by positivity)
  rw [Nat.cast_mul]
  calc
    (b : ℝ) * (⌈x⌉₊ : ℝ)
      ≤ (b : ℝ) * (3 * A * L ^ B) := mul_le_mul_of_nonneg_left hceil_bound (Nat.cast_nonneg b)
    _ = 3 * (b : ℝ) * A * (Real.log (36 * A) * (1 + B ^ 3)) ^ B * (1 + Real.log ε⁻¹) ^ B := by
      rw [hL_rpow]
      ring

/-- Combined threshold and constant-absorption existence theorem: for all `1 ≤ A`, `0 < B`,
`0 < ε < 1`, and `b : ℕ` with `1 ≤ b`, there exists `n : ℕ` with `2 ≤ n` and `2 ≤ b * n` such
that `A * max (3 * B / 2) 1 ^ B + 1 ≤ (n : ℝ)`, the unified `max (B / 2) 1` exponential upper bound
is at most `ε`, and `b * n ≤ 3 * b * A * (log (36 * A) * (1 + B ^ 3)) ^ B * (1 + log ε⁻¹) ^ B`. -/
theorem exists_nat_unified_exp_le_eps {A B ε : ℝ} {b : ℕ} (hA : 1 ≤ A) (hB : 0 < B)
    (hε : 0 < ε) (hε1 : ε < 1) (hb : 1 ≤ b) :
    ∃ n : ℕ, 2 ≤ n ∧ 2 ≤ b * n ∧
      A * max (3 * B / 2) 1 ^ B + 1 ≤ (n : ℝ) ∧
      36 * A ^ (1 / 2 : ℝ) * max (B / 2) 1 ^ (max (B / 2) 1 + 1) *
          Real.exp (-(1 / max (B / 2) 1) * (((n - 1 : ℕ) : ℝ) / A) ^ (1 / B)) ≤ ε ∧
      ((b * n : ℕ) : ℝ) ≤
        3 * (b : ℝ) * A * (Real.log (36 * A) * (1 + B ^ 3)) ^ B * (1 + Real.log ε⁻¹) ^ B := by
  let x₁ : ℝ := A * max (B / 2) 1 ^ B *
    (Real.log (36 * A ^ (1 / 2 : ℝ) * max (B / 2) 1 ^ (max (B / 2) 1 + 1) * ε⁻¹)) ^ B + 1
  let x₂ : ℝ := A * max (3 * B / 2) 1 ^ B + 1
  let n : ℕ := ⌈max x₁ x₂⌉₊
  have hx₁ : x₁ ≤ (n : ℝ) := (le_max_left x₁ x₂).trans (Nat.le_ceil _)
  have hx₂ : x₂ ≤ (n : ℝ) := (le_max_right x₁ x₂).trans (Nat.le_ceil _)
  have hM1 : 1 ≤ max (3 * B / 2) 1 ^ B := Real.one_le_rpow (le_max_right _ _) hB.le
  have hx₂_ge2 : (2 : ℝ) ≤ x₂ := by
    dsimp only [x₂]
    nlinarith
  have hn2 : 2 ≤ n := by exact_mod_cast hx₂_ge2.trans hx₂
  have hbn2 : 2 ≤ b * n := hn2.trans (Nat.le_mul_of_pos_left n hb)
  exact ⟨n, hn2, hbn2, hx₂, unified_exp_le_eps_of_ge hA hB hε hε1 hx₁,
    nat_ceil_bound_le_three_mul_const b hA hB hε hε1⟩

/-- End-to-end stretched-exponential tail-series threshold witness: for all `1 ≤ A`, `0 < B`,
`0 < ε < 1`, and `b : ℕ` with `1 ≤ b`, there exists `n : ℕ` with `2 ≤ n` and `2 ≤ b * n` such
that `(n : ℝ)⁻¹ * (2 * exp 1 * ∑' k : ℕ, √(n + k) * exp (-(((n + k) / A) ^ (1 / B)))) ≤ ε` and
`b * n ≤ 3 * b * A * (log (36 * A) * (1 + B ^ 3)) ^ B * (1 + log ε⁻¹) ^ B`. -/
theorem exists_nat_inv_mul_two_exp_tsum_le_eps {A B ε : ℝ} {b : ℕ} (hA : 1 ≤ A) (hB : 0 < B)
    (hε : 0 < ε) (hε1 : ε < 1) (hb : 1 ≤ b) :
    ∃ n : ℕ, 2 ≤ n ∧ 2 ≤ b * n ∧
      (n : ℝ)⁻¹ * (2 * Real.exp 1 *
          ∑' k : ℕ, Real.sqrt (n + k : ℕ) *
            Real.exp (-((((n + k : ℕ) : ℝ) / A) ^ (1 / B)))) ≤ ε ∧
      ((b * n : ℕ) : ℝ) ≤
        3 * (b : ℝ) * A * (Real.log (36 * A) * (1 + B ^ 3)) ^ B * (1 + Real.log ε⁻¹) ^ B := by
  obtain ⟨n, hn2, hbn2, hn_ge, hunif, hbn_le⟩ := exists_nat_unified_exp_le_eps hA hB hε hε1 hb
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  have htsum := two_mul_exp_one_mul_tsum_sqrt_mul_exp_le hA_pos hB hn_ge
  have hinv_tsum := mul_le_mul_of_nonneg_left htsum (inv_nonneg.2 (Nat.cast_nonneg n))
  have hchain := (hinv_tsum.trans (inv_nat_mul_tail_bound_le_unified_exp hA hB hn_ge)).trans hunif
  exact ⟨n, hn2, hbn2, hchain, hbn_le⟩

end Papers.arxiv_2205_04141

end
