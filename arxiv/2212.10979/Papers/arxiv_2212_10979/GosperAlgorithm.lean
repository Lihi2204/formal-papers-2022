module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Teimoori Faal, "On Gosper-Karaji
   algebraic Identities", arXiv:2212.10979, https://arxiv.org/abs/2212.10979. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.GosperSummation.Defs

import Mathlib.Analysis.Polynomial.Basic

/-!
# Gosper's Decision Algorithm and Hypergeometric Sequences

This module formalizes Sections 2.1–2.4 (*Gosper Decision Algorithm*, lines 248–358) of Hossein
Teimoori Faal, *On Gosper-Karaji algebraic Identities* (`arXiv:2212.10979`,
`GosperKarajiDec2022.tex`), connecting the paper's presentation to
`PaperLib.Algebra.GosperSummation.Defs` (Lemma 2.4 and Theorem 2.5 in lines 362–404 live in
`Papers.arxiv_2212_10979.GosperCorrectness`):

1. **Hypergeometric sequences (`ℝ`) (Section 2.1, Eq. (5))**: equivalence between
   `Seq.IsHypergeometricFrom t 1` and the existence of real polynomials `p, q : ℝ[X]` (`q ≠ 0`)
   satisfying `t (n + 1) / t n = p(n) / q(n)` for all `n ≥ 1`
   (`isHypergeometric_real_iff_from_one`).
2. **Concrete hypergeometric examples (Section 2.2, Examples 2.1–2.2)**:
   - Factorial sequence `t_n = n!` (`ex21_factorial_ratio`, `ex21_factorial_hasRationalRatio`,
     `ex21_factorial_isHypergeometric`).
   - Binomial coefficients `t_n = \binom{n}{k}` in `n` (`ex22_choose_in_n_ratio`,
     `ex22_choose_in_n_hasRationalRatio`, `ex22_choose_in_n_isHypergeometric`) and on the finite
     support `0 ≤ k < n` in `k` (`ex22_choose_in_k_ratio`, `ex22_choose_in_k_rec`,
     `ex22_not_isHypergeometric_choose_in_k`).
3. **Remark 2.3 and Erratum 4 (Section 2.3, `a_{n,k} = n^k`)**: verification that `k ↦ (n : ℝ) ^ k`
   is hypergeometric for `n ≥ 1` (`ex23_pow_in_k_hasRationalRatio`,
   `ex23_pow_in_k_isHypergeometric`, `ex23_pow_in_k_isHypergeometric_from_one`, with `n = 0`
   boundary `ex23_pow_in_k_not_isHypergeometric_zero`), refutation of Remark 2.3's claim that
   `n ↦ n^k` is not hypergeometric in `n` (`erratum4_pow_in_n_hasRationalRatio`,
   `erratum4_pow_in_n_isHypergeometric`, `erratum4_sq_in_n_counterexample`), and a genuine
   non-hypergeometric contrast witness `n ↦ 2 ^ (n ^ 2)` (`not_isHypergeometric_two_pow_sq`).
4. **Creative telescoping and difference closure (Section 2.4, Eq. (6))**: telescoping sum
   identities (`sec2_creative_telescoping_succ`, `sec2_creative_telescoping_prev_of_zero`,
   `sec2_creative_telescoping_prev_shifted`), the ratio identity Eq. (6)
   (`sec2_ratio_diff_sub_prev`), and closure under backward and forward differences for
   hypergeometric sequences not eventually constant (`sec2_hypergeometric_diff_sub_prev`,
   `sec2_hypergeometric_diff_succ`).

## Main declarations

- **Hypergeometric sequences**: `Papers.arxiv_2212_10979.isHypergeometric_real_iff_from_one`
- **Examples 2.1–2.2**: `Papers.arxiv_2212_10979.ex21_factorial_ratio`,
  `Papers.arxiv_2212_10979.ex21_factorial_hasRationalRatio`,
  `Papers.arxiv_2212_10979.ex21_factorial_isHypergeometric`,
  `Papers.arxiv_2212_10979.ex22_choose_in_n_ratio`,
  `Papers.arxiv_2212_10979.ex22_choose_in_n_hasRationalRatio`,
  `Papers.arxiv_2212_10979.ex22_choose_in_n_isHypergeometric`,
  `Papers.arxiv_2212_10979.ex22_choose_in_k_ratio`,
  `Papers.arxiv_2212_10979.ex22_choose_in_k_rec`,
  `Papers.arxiv_2212_10979.ex22_not_isHypergeometric_choose_in_k`
- **Remark 2.3 and Erratum 4**: `Papers.arxiv_2212_10979.ex23_pow_in_k_hasRationalRatio`,
  `Papers.arxiv_2212_10979.ex23_pow_in_k_isHypergeometric`,
  `Papers.arxiv_2212_10979.ex23_pow_in_k_isHypergeometric_from_one`,
  `Papers.arxiv_2212_10979.ex23_pow_in_k_not_isHypergeometric_zero`,
  `Papers.arxiv_2212_10979.erratum4_pow_in_n_hasRationalRatio`,
  `Papers.arxiv_2212_10979.erratum4_pow_in_n_isHypergeometric`,
  `Papers.arxiv_2212_10979.erratum4_sq_in_n_counterexample`,
  `Papers.arxiv_2212_10979.not_isHypergeometric_two_pow_sq`
- **Creative telescoping and differences**:
  `Papers.arxiv_2212_10979.sec2_creative_telescoping_succ`,
  `Papers.arxiv_2212_10979.sec2_creative_telescoping_prev_of_zero`,
  `Papers.arxiv_2212_10979.sec2_creative_telescoping_prev_shifted`,
  `Papers.arxiv_2212_10979.sec2_ratio_diff_sub_prev`,
  `Papers.arxiv_2212_10979.sec2_hypergeometric_diff_sub_prev`,
  `Papers.arxiv_2212_10979.sec2_hypergeometric_diff_succ`

## Source correspondence

- `GosperKarajiDec2022.tex`, Section 2 (lines 248–358; Lemma 2.4
  and Theorem 2.5 in lines 362–404 live in `Papers.arxiv_2212_10979.GosperCorrectness`):
  - Section 2.1 — Eq. (5) / definition (lines 250–261): `isHypergeometric_real_iff_from_one`
  - Section 2.2 — Example 2.1 (lines 263–271): `ex21_factorial_ratio`,
    `ex21_factorial_hasRationalRatio`, `ex21_factorial_isHypergeometric`
  - Section 2.2 — Example 2.2 (lines 273–294): `ex22_choose_in_n_ratio`,
    `ex22_choose_in_n_hasRationalRatio`, `ex22_choose_in_n_isHypergeometric`,
    `ex22_choose_in_k_ratio`, `ex22_choose_in_k_rec`, `ex22_not_isHypergeometric_choose_in_k`
  - Section 2.3 — Remark 2.3 (lines 296–309): `ex23_pow_in_k_hasRationalRatio`,
    `ex23_pow_in_k_isHypergeometric`, `ex23_pow_in_k_isHypergeometric_from_one`,
    `ex23_pow_in_k_not_isHypergeometric_zero`, `erratum4_pow_in_n_hasRationalRatio`,
    `erratum4_pow_in_n_isHypergeometric`, `erratum4_sq_in_n_counterexample`,
    `not_isHypergeometric_two_pow_sq`
  - Section 2.4 — Creative telescoping and Eq. (6) (lines 310–358):
    `sec2_creative_telescoping_succ`, `sec2_creative_telescoping_prev_of_zero`,
    `sec2_creative_telescoping_prev_shifted`, `sec2_ratio_diff_sub_prev`,
    `sec2_hypergeometric_diff_sub_prev`, `sec2_hypergeometric_diff_succ`

## Formalization Notes

- Example 2.2 (lines 292–293) and lines 312–358 formalization notes:
  - As a finite-support sequence in `k`, `\binom{n}{k}` satisfies
    `(k + 1) \binom{n}{k+1} = (n - k) \binom{n}{k}` for all `k` (`ex22_choose_in_k_rec`) and has
    rational ratio `(n - k) / (k + 1)` on `0 ≤ k < n` (`ex22_choose_in_k_ratio`), while vanishing
    for `k > n` (`ex22_not_isHypergeometric_choose_in_k`).
  - Lines 312–315 state informally that a hypergeometric sequence `f_k` admits a hypergeometric
    antidifference `F_n`, whereas Gosper's algorithm decides whether one exists (e.g. `1 / n` has
    none, proved in `PaperLib.Algebra.GosperSummation.Algorithm` via
    `Seq.not_exists_hypergeometric_antidifference_inv_nat`); lines 315–353 mix forward differences
    `f_k = F_{k+1} - F_k` with the backward-difference telescoping sum
    `\sum_{k=1}^n ((F_k - F_0) - (F_{k-1} - F_0)) = F_n` (valid when `F_0 = 0`) and the
    backward-difference ratio identity Eq. (6). Both `n ↦ F n - F (n - 1)` and
    `n ↦ F (n + 1) - F n` preserve hypergeometricity when `F` is not eventually constant
    (`sec2_hypergeometric_diff_sub_prev`, `sec2_hypergeometric_diff_succ`).
- Erratum 4 (Remark 2.3, lines 296–309): Remark 2.3 claims that `a_{n,k} = n^k` is hypergeometric in
  `k` (true for `n ≥ 1`, false at `n = 0` where `0^k = 0` for `k ≥ 1`) and *not* hypergeometric in
  `n`. In fact, for every `k : ℕ` (in particular `k = 2`), `(n + 1)^k / n^k = (X + 1)^k / X^k` on
  `n ≥ 1`, so `n ↦ n^k` is hypergeometric in `n` (`erratum4_pow_in_n_hasRationalRatio`,
  `erratum4_pow_in_n_isHypergeometric`, `erratum4_sq_in_n_counterexample`), in contrast to
  sequences such as `2 ^ (n ^ 2)` (`not_isHypergeometric_two_pow_sq`).
- Erratum 5 (Theorem 2.5, lines 384–404) is formalized alongside Lemma 2.4 in
  `Papers.arxiv_2212_10979.GosperCorrectness`.
-/

public section

namespace Papers.arxiv_2212_10979

open PaperLib
open scoped Polynomial RatFunc Topology

/-! ### 1. Hypergeometric Sequence Characterization -/

/-- A sequence `t : ℕ → ℝ` is hypergeometric from index `1` if and only if there exist real
polynomials `p, q : ℝ[X]` with `q ≠ 0` such that `t n ≠ 0`, `q.eval (n : ℝ) ≠ 0`, and
`t (n + 1) / t n = p.eval (n : ℝ) / q.eval (n : ℝ)` for all `n ≥ 1`. -/
theorem isHypergeometric_real_iff_from_one (t : ℕ → ℝ) :
    Seq.IsHypergeometricFrom t 1 ↔
      ∃ p q : ℝ[X], q ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n →
        t n ≠ 0 ∧ q.eval (n : ℝ) ≠ 0 ∧ t (n + 1) / t n = p.eval (n : ℝ) / q.eval (n : ℝ) := by
  rw [Seq.isHypergeometricFrom_iff]
  constructor
  · rintro ⟨r, hr⟩
    rw [Seq.hasRationalRatioFrom_iff] at hr
    obtain ⟨p, q, hq, _, h⟩ := hr
    exact ⟨p, q, hq, h⟩
  · rintro ⟨p, q, hq, h⟩
    refine ⟨algebraMap ℝ[X] ℝ⟮X⟯ p / algebraMap ℝ[X] ℝ⟮X⟯ q, ?_⟩
    rw [Seq.hasRationalRatioFrom_iff]
    exact ⟨p, q, hq, rfl, h⟩

/-! ### 2. Factorial and Binomial Examples -/

/-- Adjacent factorial ratio `((n + 1)! : ℝ) / (n! : ℝ) = n + 1` for all `n : ℕ`. -/
theorem ex21_factorial_ratio (n : ℕ) :
    ((n + 1).factorial : ℝ) / (n.factorial : ℝ) = (n : ℝ) + 1 := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    mul_div_cancel_right₀ _ hn]

/-- Rational-ratio certificate for `n ↦ (n! : ℝ)` from index `1` with ratio `X + 1`. -/
theorem ex21_factorial_hasRationalRatio :
    Seq.HasRationalRatioFrom (fun n : ℕ ↦ (n.factorial : ℝ)) 1 (RatFunc.X + 1) := by
  have hrat : (RatFunc.X + 1 : ℝ⟮X⟯) =
      algebraMap ℝ[X] ℝ⟮X⟯ (Polynomial.X + 1) / algebraMap ℝ[X] ℝ⟮X⟯ 1 := by
    simp
  rw [hrat, Seq.hasRationalRatioFrom_iff]
  refine ⟨Polynomial.X + 1, 1, one_ne_zero, rfl, fun n _ ↦ ?_⟩
  refine ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), by simp, ?_⟩
  simpa using ex21_factorial_ratio n

/-- The factorial sequence `n ↦ (n! : ℝ)` is hypergeometric. -/
theorem ex21_factorial_isHypergeometric :
    Seq.IsHypergeometric (fun n : ℕ ↦ (n.factorial : ℝ)) :=
  ex21_factorial_hasRationalRatio.isHypergeometric

/-- For `k ≤ n`, `\binom{n + 1}{k} / \binom{n}{k} = (n + 1) / (n + 1 - k)` in `ℝ`. -/
theorem ex22_choose_in_n_ratio {k n : ℕ} (hkn : k ≤ n) :
    ((Nat.choose (n + 1) k : ℕ) : ℝ) / ((Nat.choose n k : ℕ) : ℝ) =
      ((n : ℝ) + 1) / ((n : ℝ) + 1 - (k : ℝ)) := by
  have hnat : Nat.choose (n + 1) k * (n + 1 - k) = (n + 1) * Nat.choose n k := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (hkn.trans (Nat.le_succ n))
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    have hfac : (n + 1 - k).factorial = (n + 1 - k) * (n - k).factorial := by
      rw [hsub, Nat.factorial_succ]
    have hmul : (Nat.choose (n + 1) k * (n + 1 - k)) * (k.factorial * (n - k).factorial) =
        ((n + 1) * Nat.choose n k) * (k.factorial * (n - k).factorial) := by
      calc (Nat.choose (n + 1) k * (n + 1 - k)) * (k.factorial * (n - k).factorial)
          = Nat.choose (n + 1) k * k.factorial * ((n + 1 - k) * (n - k).factorial) := by ring
        _ = Nat.choose (n + 1) k * k.factorial * (n + 1 - k).factorial := by rw [← hfac]
        _ = (n + 1).factorial := h2
        _ = (n + 1) * n.factorial := Nat.factorial_succ n
        _ = (n + 1) * (Nat.choose n k * k.factorial * (n - k).factorial) := by rw [← h1]
        _ = ((n + 1) * Nat.choose n k) * (k.factorial * (n - k).factorial) := by ring
    exact Nat.mul_right_cancel
      (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))) hmul
  have hchoose_ne : ((Nat.choose n k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hden_ne : (n : ℝ) + 1 - (k : ℝ) ≠ 0 := by
    have hle : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    linarith
  have hreal := congrArg (Nat.cast (R := ℝ)) hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add,
    Nat.cast_one] at hreal
  exact (div_eq_div_iff hchoose_ne hden_ne).mpr hreal

/-- For `1 ≤ k`, `n ↦ \binom{n}{k}` has rational ratio `(X + 1) / (X + 1 - k)` from index `k`. -/
theorem ex22_choose_in_n_hasRationalRatio {k : ℕ} (hk : 1 ≤ k) :
    Seq.HasRationalRatioFrom (fun n : ℕ ↦ (Nat.choose n k : ℝ)) k
      (algebraMap ℝ[X] ℝ⟮X⟯ (Polynomial.X + 1) /
        algebraMap ℝ[X] ℝ⟮X⟯ (Polynomial.X + 1 - Polynomial.C (k : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have hq0 : (Polynomial.X + 1 - Polynomial.C ((m + 1 : ℕ) : ℝ)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : ℝ[X] ↦ f.coeff 1) h0
    simp at hc
  rw [Seq.hasRationalRatioFrom_iff]
  refine ⟨Polynomial.X + 1, Polynomial.X + 1 - Polynomial.C ((m + 1 : ℕ) : ℝ), hq0, rfl,
    fun n hn ↦ ?_⟩
  have hkn_real : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hden_ne : (Polynomial.X + 1 - Polynomial.C ((m + 1 : ℕ) : ℝ)).eval (n : ℝ) ≠ 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C]
    linarith
  refine ⟨Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne', hden_ne, ?_⟩
  simpa [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C] using ex22_choose_in_n_ratio hn

/-- For every `k : ℕ`, the binomial sequence `n ↦ \binom{n}{k}` is hypergeometric in `n`. -/
theorem ex22_choose_in_n_isHypergeometric (k : ℕ) :
    Seq.IsHypergeometric (fun n : ℕ ↦ (Nat.choose n k : ℝ)) := by
  rcases k with _ | k
  · simpa using Seq.IsHypergeometric.const (one_ne_zero (α := ℝ))
  · exact (ex22_choose_in_n_hasRationalRatio (Nat.succ_pos k)).isHypergeometric

private lemma choose_succ_right_mul_nat (n k : ℕ) :
    Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := by
  by_cases hkn : k < n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkn.le
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_of_lt hkn)
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hfac_n : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
      rw [hsub, Nat.factorial_succ]
    have hfac_k : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hmul : (Nat.choose n (k + 1) * (k + 1)) * (k.factorial * (n - (k + 1)).factorial) =
        (Nat.choose n k * (n - k)) * (k.factorial * (n - (k + 1)).factorial) := by
      calc (Nat.choose n (k + 1) * (k + 1)) * (k.factorial * (n - (k + 1)).factorial)
          = Nat.choose n (k + 1) * ((k + 1) * k.factorial) * (n - (k + 1)).factorial := by ring
        _ = Nat.choose n (k + 1) * (k + 1).factorial * (n - (k + 1)).factorial := by
              rw [← hfac_k]
        _ = n.factorial := h2
        _ = Nat.choose n k * k.factorial * (n - k).factorial := h1.symm
        _ = Nat.choose n k * k.factorial * ((n - k) * (n - (k + 1)).factorial) := by rw [hfac_n]
        _ = (Nat.choose n k * (n - k)) * (k.factorial * (n - (k + 1)).factorial) := by ring
    exact Nat.mul_right_cancel
      (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - (k + 1)))) hmul
  · have hnk : n ≤ k := Nat.le_of_not_lt hkn
    rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1), Nat.sub_eq_zero_of_le hnk, zero_mul,
      mul_zero]

/-- On the finite nonvanishing range `k < n`, `\binom{n}{k + 1} / \binom{n}{k} = (n - k) / (k + 1)`
in `ℝ`. -/
theorem ex22_choose_in_k_ratio {n k : ℕ} (hkn : k < n) :
    ((Nat.choose n (k + 1) : ℕ) : ℝ) / ((Nat.choose n k : ℕ) : ℝ) =
      ((n : ℝ) - (k : ℝ)) / ((k : ℝ) + 1) := by
  have hnat := choose_succ_right_mul_nat n k
  have hreal := congrArg (Nat.cast (R := ℝ)) hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkn.le, Nat.cast_add, Nat.cast_one] at hreal
  have hchoose_ne : ((Nat.choose n k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkn.le).ne'
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  exact (div_eq_div_iff hchoose_ne hk1_ne).mpr (by linarith)

/-- Global cleared-denominator recurrence `((k : ℝ) + 1) * \binom{n}{k + 1} =
(n - k) * \binom{n}{k}` for all `n, k : ℕ`, extending the ratio identity across `n ≤ k`. -/
theorem ex22_choose_in_k_rec (n k : ℕ) :
    ((k : ℝ) + 1) * ((Nat.choose n (k + 1) : ℕ) : ℝ) =
      ((n : ℝ) - (k : ℝ)) * ((Nat.choose n k : ℕ) : ℝ) := by
  by_cases hkn : k < n
  · have h := congrArg (Nat.cast (R := ℝ)) (choose_succ_right_mul_nat n k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkn.le, Nat.cast_add, Nat.cast_one] at h
    linarith
  · have hnk : n ≤ k := Nat.le_of_not_lt hkn
    by_cases hlt : n < k
    · simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    · have heq : k = n := by omega
      subst heq
      simp

/-- Because `\binom{n}{k} = 0` for all `k > n` (`Nat.choose_eq_zero_of_lt`), the full infinite
sequence `k ↦ (\binom{n}{k} : ℝ)` is eventually zero and hence does not satisfy the eventual
nonvanishing requirement of `Seq.IsHypergeometric`. -/
theorem ex22_not_isHypergeometric_choose_in_k (n : ℕ) :
    ¬ Seq.IsHypergeometric (fun k : ℕ ↦ (Nat.choose n k : ℝ)) := by
  rw [Seq.isHypergeometric_iff]
  rintro ⟨k₀, hk₀⟩
  rw [Seq.isHypergeometricFrom_iff] at hk₀
  obtain ⟨r, hr⟩ := hk₀
  have h0 : ((Nat.choose n (max k₀ (n + 1)) : ℕ) : ℝ) = 0 := by
    simp [Nat.choose_eq_zero_of_lt (by omega : n < max k₀ (n + 1))]
  exact hr.ne_zero_of_le (le_max_left k₀ (n + 1)) h0

/-! ### 3. Remark 2.3 and Erratum 4 (`a_{n,k} = n^k`) -/

/-- For `1 ≤ n`, `k ↦ (n : ℝ) ^ k` has rational ratio `RatFunc.C (n : ℝ)` from index `0`. -/
theorem ex23_pow_in_k_hasRationalRatio {n : ℕ} (hn : 1 ≤ n) :
    Seq.HasRationalRatioFrom (fun k : ℕ ↦ (n : ℝ) ^ k) 0 (RatFunc.C (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : RatFunc.C (n : ℝ) =
      algebraMap ℝ[X] ℝ⟮X⟯ (Polynomial.C (n : ℝ)) / algebraMap ℝ[X] ℝ⟮X⟯ 1 := by
    simp
  rw [hrat]
  refine Seq.hasRationalRatioFrom_of_rec
    (fun k _ ↦ pow_ne_zero k hn_ne)
    (fun _ _ ↦ by simp)
    (fun k _ ↦ ?_)
  simp [pow_succ, mul_comm]

/-- For `1 ≤ n`, `k ↦ (n : ℝ) ^ k` is hypergeometric from index `0`. -/
theorem ex23_pow_in_k_isHypergeometric {n : ℕ} (hn : 1 ≤ n) :
    Seq.IsHypergeometricFrom (fun k : ℕ ↦ (n : ℝ) ^ k) 0 :=
  (ex23_pow_in_k_hasRationalRatio hn).isHypergeometricFrom

/-- For `1 ≤ n`, `k ↦ (n : ℝ) ^ k` is hypergeometric from index `1`. -/
theorem ex23_pow_in_k_isHypergeometric_from_one {n : ℕ} (hn : 1 ≤ n) :
    Seq.IsHypergeometricFrom (fun k : ℕ ↦ (n : ℝ) ^ k) 1 :=
  (ex23_pow_in_k_isHypergeometric hn).mono (Nat.zero_le 1)

/-- Boundary case `n = 0`: `k ↦ (0 : ℝ) ^ k` vanishes for all `k ≥ 1`, so it is not
hypergeometric. -/
theorem ex23_pow_in_k_not_isHypergeometric_zero :
    ¬ Seq.IsHypergeometric (fun k : ℕ ↦ (0 : ℝ) ^ k) := by
  rw [Seq.isHypergeometric_iff]
  rintro ⟨k₀, hk₀⟩
  rw [Seq.isHypergeometricFrom_iff] at hk₀
  obtain ⟨r, hr⟩ := hk₀
  have h0 : (0 : ℝ) ^ max k₀ 1 = 0 := zero_pow (by omega)
  exact hr.ne_zero_of_le (le_max_left k₀ 1) h0

/-- For every `k : ℕ`, `n ↦ (n : ℝ) ^ k` has rational ratio `(X + 1)^k / X^k` from index `1`. -/
theorem erratum4_pow_in_n_hasRationalRatio (k : ℕ) :
    Seq.HasRationalRatioFrom (fun n : ℕ ↦ (n : ℝ) ^ k) 1
      (algebraMap ℝ[X] ℝ⟮X⟯ ((Polynomial.X + 1) ^ k) /
        algebraMap ℝ[X] ℝ⟮X⟯ (Polynomial.X ^ k)) := by
  refine Seq.hasRationalRatioFrom_of_rec
    (fun n hn ↦ pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega)))
    (fun n hn ↦ by simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)])
    (fun n _ ↦ ?_)
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Counterexample family refuting Remark 2.3: for every `k : ℕ`, `n ↦ (n : ℝ) ^ k` is
hypergeometric in `n`. -/
theorem erratum4_pow_in_n_isHypergeometric (k : ℕ) :
    Seq.IsHypergeometric (fun n : ℕ ↦ (n : ℝ) ^ k) :=
  (erratum4_pow_in_n_hasRationalRatio k).isHypergeometric

/-- Explicit `k = 2` counterexample to Remark 2.3: `n ↦ (n : ℝ) ^ 2` is hypergeometric in `n` from
index `1`. -/
theorem erratum4_sq_in_n_counterexample :
    Seq.IsHypergeometricFrom (fun n : ℕ ↦ (n : ℝ) ^ 2) 1 :=
  (erratum4_pow_in_n_hasRationalRatio 2).isHypergeometricFrom

/-- Genuine non-hypergeometric sequence contrasting with `n ↦ n ^ k`: `n ↦ 2 ^ (n ^ 2)` has ratio
`2 ^ (2 * n + 1) = 2 * 4 ^ n`, which grows strictly faster than any rational function `p(n) / q(n)`
as `n → ∞`. -/
theorem not_isHypergeometric_two_pow_sq :
    ¬ Seq.IsHypergeometric (fun n : ℕ ↦ (2 : ℝ) ^ (n ^ 2)) := by
  rw [Seq.isHypergeometric_iff]
  rintro ⟨k₀, hk₀⟩
  rw [Seq.isHypergeometricFrom_iff] at hk₀
  obtain ⟨r, hr⟩ := hk₀
  rw [Seq.hasRationalRatioFrom_iff] at hr
  obtain ⟨p, q, _, _, h⟩ := hr
  have hratio_evt : ∀ᶠ n : ℕ in Filter.atTop,
      p.eval (n : ℝ) / q.eval (n : ℝ) = 2 * (4 : ℝ) ^ n := by
    rw [Filter.eventually_atTop]
    refine ⟨k₀, fun n hn ↦ ?_⟩
    obtain ⟨_, _, heq⟩ := h n hn
    rw [← heq]
    have hpow : (2 : ℝ) ^ ((n + 1) ^ 2) = (2 : ℝ) ^ (n ^ 2) * (2 * (4 : ℝ) ^ n) := by
      have hexp : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      have h2 : (2 : ℝ) ^ (2 * n + 1) = 2 * (4 : ℝ) ^ n := by
        rw [pow_add, pow_one, pow_mul]
        norm_num
        ring
      rw [hexp, pow_add, h2]
    rw [hpow, mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]
  have hequiv : (fun n : ℕ ↦ p.eval (n : ℝ) / q.eval (n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ p.natDegree := by
    have hdiv := (Polynomial.isEquivalent_atTop_div p q).isBigO.comp_tendsto
      tendsto_natCast_atTop_atTop
    have hpow : (fun n : ℕ ↦ p.leadingCoeff / q.leadingCoeff *
        (n : ℝ) ^ ((p.natDegree : ℤ) - q.natDegree)) =O[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ p.natDegree := by
      refine Asymptotics.IsBigO.of_bound |p.leadingCoeff / q.leadingCoeff| ?_
      rw [Filter.eventually_atTop]
      refine ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hzpow : (n : ℝ) ^ ((p.natDegree : ℤ) - q.natDegree) ≤ (n : ℝ) ^ (p.natDegree : ℤ) :=
        zpow_le_zpow_right₀ hn_one (by omega)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (zpow_pos hn_pos _),
        abs_of_pos (pow_pos hn_pos _)]
      exact mul_le_mul_of_nonneg_left (by simpa [zpow_natCast] using hzpow) (abs_nonneg _)
    exact hdiv.trans hpow
  have hlittle : (fun n : ℕ ↦ p.eval (n : ℝ) / q.eval (n : ℝ)) =o[Filter.atTop]
      fun n : ℕ ↦ (4 : ℝ) ^ n :=
    hequiv.trans_isLittleO (isLittleO_pow_const_const_pow_of_one_lt p.natDegree (by norm_num))
  have htend0 : Filter.Tendsto
      (fun n : ℕ ↦ (p.eval (n : ℝ) / q.eval (n : ℝ)) / (4 : ℝ) ^ n) Filter.atTop (𝓝 0) :=
    hlittle.tendsto_div_nhds_zero
  have htend2 : Filter.Tendsto
      (fun n : ℕ ↦ (p.eval (n : ℝ) / q.eval (n : ℝ)) / (4 : ℝ) ^ n) Filter.atTop (𝓝 2) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hratio_evt] with n hn
    rw [hn, mul_div_cancel_right₀ _ (pow_ne_zero n (by norm_num : (4 : ℝ) ≠ 0))]
  have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique htend2 htend0
  norm_num at h20

/-! ### 4. Creative Telescoping and Difference Closure -/

/-- Forward-difference creative telescoping over `{1, ..., n}` in an additive commutative group:
`∑_{k=1}^n (F (k + 1) - F k) = F (n + 1) - F 1`. -/
theorem sec2_creative_telescoping_succ {G : Type*} [AddCommGroup G] (F : ℕ → G) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (F (k + 1) - F k)) = F (n + 1) - F 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
    abel

/-- Backward-difference creative telescoping over `{1, ..., n}` when `F 0 = 0`:
`∑_{k=1}^n (F k - F (k - 1)) = F n`. -/
theorem sec2_creative_telescoping_prev_of_zero {G : Type*} [AddCommGroup G] {F : ℕ → G}
    (hF0 : F 0 = 0) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (F k - F (k - 1))) = F n := by
  induction n with
  | zero => simp [hF0]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, Nat.add_sub_cancel]
    abel

/-- Shifted backward-difference telescoping identity:
`∑_{k=1}^n ((F k - F 0) - (F (k - 1) - F 0)) = F n - F 0`. -/
theorem sec2_creative_telescoping_prev_shifted {G : Type*} [AddCommGroup G] (F : ℕ → G) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ((F k - F 0) - (F (k - 1) - F 0))) = F n - F 0 := by
  simpa using sec2_creative_telescoping_prev_of_zero (F := fun k ↦ F k - F 0) (sub_self (F 0)) n

/-- Algebraic ratio identity for backward differences (Eq. (6)): whenever `F n ≠ 0` and
`F n ≠ F (n - 1)`, `(F (n + 1) - F n) / (F n - F (n - 1)) = (F (n + 1) / F n - 1) /
(1 - F (n - 1) / F n)`. -/
theorem sec2_ratio_diff_sub_prev {K : Type*} [Field K] (F : ℕ → K) {n : ℕ}
    (hFn : F n ≠ 0) (hne : F n ≠ F (n - 1)) :
    (F (n + 1) - F n) / (F n - F (n - 1)) =
      (F (n + 1) / F n - 1) / (1 - F (n - 1) / F n) := by
  have hsub : F n - F (n - 1) ≠ 0 := sub_ne_zero.mpr hne
  have hden : 1 - F (n - 1) / F n ≠ 0 := by
    intro h0
    apply hsub
    have hdiv : F (n - 1) / F n = 1 := (sub_eq_zero.mp h0).symm
    exact sub_eq_zero.mpr ((div_eq_one_iff_eq hFn).mp hdiv).symm
  field_simp [hFn, hsub, hden]

/-- If `F : ℕ → ℝ` is hypergeometric and not eventually constant, then its backward difference
`n ↦ F n - F (n - 1)` is hypergeometric. -/
theorem sec2_hypergeometric_diff_sub_prev {F : ℕ → ℝ} (hF : Seq.IsHypergeometric F)
    (hne : ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → F (n + 1) = F n) :
    Seq.IsHypergeometric (fun n ↦ F n - F (n - 1)) :=
  hF.diff_sub_prev_of_not_eventually_eq hne

/-- If `F : ℕ → ℝ` is hypergeometric and not eventually constant, then its forward difference
`n ↦ F (n + 1) - F n` is hypergeometric. -/
theorem sec2_hypergeometric_diff_succ {F : ℕ → ℝ} (hF : Seq.IsHypergeometric F)
    (hne : ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → F (n + 1) = F n) :
    Seq.IsHypergeometric (fun n ↦ F (n + 1) - F n) :=
  (sec2_hypergeometric_diff_sub_prev hF hne).shift 1

end Papers.arxiv_2212_10979

end
