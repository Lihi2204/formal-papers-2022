module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "Tur\'an
   Inequalities for Infinite Product Generating Functions", arXiv:2207.09409,
   https://arxiv.org/abs/2207.09409, DOI: https://doi.org/10.1007/s11139-023-00763-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09409.AssocPoly
public import Papers.arxiv_2207_09409.AsymptoticEstimates
public import Papers.arxiv_2207_09409.BasicFormulas
public import Papers.arxiv_2207_09409.Defs
public import Papers.arxiv_2207_09409.GeneratingAndRecords
public import Papers.arxiv_2207_09409.PropositionBounds
public import Papers.arxiv_2207_09409.TheoremOneTwoModZeroOne

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Main Theorems: Theorem 1.2(iii), Unified Theorem 1.2, and Repaired Theorem 1.1

Unconditional asymptotic Turán inequality for $n \equiv 2 \pmod{3}$ (`theorem1_2_mod_three_eq_two`),
unified Theorem 1.2 (`theorem1_2`, `r ^ (-(k : ℤ))`, `shiftedGenSeries`, and log-concavity /
log-convexity variants), repaired Theorem 1.1 residue-class dichotomy for $n \ge 6$ and $x > 0$,
divisor-sum (`sigmaSeq`) specializations at $x = 1$, and the $x = 0$ counterexample to the
published statement of Theorem 1.1 for Bernhard Heim and Markus Neuhauser, *Turán Inequalities for
Infinite Product Generating Functions* (`arXiv:2207.09409`).

## Main declarations

* Explicit Theorem 1.2(iii) and unified Theorem 1.2 (unconditional for `MemClassD g`):
  `theorem1_2_mod_three_eq_two`, `theorem1_2`, plus `r ^ (-(k : ℤ))`, `shiftedGenSeries`, and
  `IsStrictLogConcaveAt` / `IsStrictLogConvexAt` forms (combining with
  `theorem1_2_mod_three_eq_zero` and `theorem1_2_mod_three_eq_one` from
  `TheoremOneTwoModZeroOne.lean`).
* Repaired Theorem 1.1 dichotomy (`x > 0`), `IsLogConcaveAt` forms, and `sigmaSeq` at `x = 1`:
  `turan_eventually_nonneg_iff_mod_three_eq_zero`,
  `turan_eventually_nonneg_iff_mod_three_eq_zero_of_ne_two`,
  `eventually_isLogConcaveAt_eval_assocPoly_iff_mod_three_eq_zero`,
  `eventually_isLogConcaveAt_eval_assocPoly_iff_mod_three_eq_zero_of_ne_two`,
  `sigmaSeq_turan_eventually_nonneg_iff_mod_three_eq_zero`,
  `eventually_isLogConcaveAt_weightedPartitionCount_iff_mod_three_eq_zero`.
* Theorem 1.1 `x = 0` erratum counterexamples:
  `turanPoly_at_zero_nonneg_all`, `exists_counterexample_turan_at_zero`,
  `not_turan_eventually_nonneg_iff_at_zero`.

## Source correspondence

* `HN_Turan_19072022.tex` (`arXiv:2207.09409`):
  Section 1 Theorem 1.1 (`\label{th:1}`, `lines 292-312`), Theorem 1.2 (`lines 317-360`),
  and Section 4.2.3 Proof of Theorem 1.2(iii) (`lines 747-825`).

## Formalization Notes

See `README.md#formalization-notes`:
1. The upper bounds of Proposition 4.1 fail on `MemClassD` without `HasStrongDomination`;
   Theorem 1.2 is proved here unconditionally for all `MemClassD g` using the universal bounds
   from `PropositionBounds.lean` and sharp small-$n$ bounds.
2. Theorem 1.1 as printed includes $x = 0$, where $\Delta_n^{g_d}(0) = 0 \ge 0$ for all $g, n, d$;
   Theorem 1.1 holds strictly for $x > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_09409

open Finset Combinatorics
open scoped BigOperators

/-! ### 1. Theorem 1.2(iii) (`n ≡ 2 mod 3`) and Unified Variants -/

/-- **Theorem 1.2(iii)** (unconditional for all $g \in \mathbb{D}$): for $n \ge 8$ with
$n \equiv 2 \pmod{3}$, $0 < x < 2 - \frac{12}{n + 4}$, $0 < r < R$, and
$P_k^{g_1}(x) \le r^{-k}$ for all $k$, we have $\Delta_n^{g_d}(x) < 0$ for all
$d \ge d_0(n, x)$. -/
theorem theorem1_2_mod_three_eq_two {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < (logGenSeries (g 1)).radius)
    {n d : ℕ} {x : ℝ} (hx0 : 0 < x) (hx_hi : x < 2 - 12 / ((n : ℝ) + 4))
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    (hn : 8 ≤ n) (hmod : n % 3 = 2) (hd : dZeroModTwo n x r ≤ (d : ℝ)) :
    (turanPoly (g d) n).eval x < 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 2 := ⟨(n - 2) / 3, by omega⟩
  have hm2 : 2 ≤ m := by omega
  obtain ⟨hr1, _⟩ := radius_lt_one_and_mul_le_one hg hr0 hrR hr_bound
  have hxr3 : x * r ^ 3 ≤ 4 / 9 := mul_cube_le_four_ninths hg hr0 hx0.le hr_bound
  obtain ⟨hd36, heps_pos, heps_lt, hQ_le⟩ :=
    dZeroModTwo_bounds hg hr0 hrR hx0 hr_bound hm2 hx_hi hd
  let eps : ℝ := (m : ℝ) / ((m : ℝ) + 1) * (1 / x + 1 / 2) - 1
  change 0 < eps at heps_pos
  change eps < 1 / x - 1 / 2 at heps_lt
  change 3 / eps * (m : ℝ) ^ m / (x ^ (m + 1) * r ^ (3 * m + 2)) ≤ (9 / 8 : ℝ) ^ (d - 1) at hQ_le
  let A : ℝ := (2 * (3 : ℝ) ^ m) ^ (d - 1) / (m.factorial : ℝ) * x ^ (m + 1)
  have hA_pos : 0 < A := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hlo_m : (4 * (3 : ℝ) ^ (m - 1)) ^ (d - 1) / ((m - 1).factorial : ℝ) *
      (x ^ m + x ^ (m + 1) / 2) < (assocPoly (g d) (3 * m + 1)).eval x := by
    have hlt := lt_eval_assocPoly_of_mod_three_eq_one hg (n := 3 * m + 1) (by omega : 1 ≤ d)
      (by omega) (by omega) hx0
    have hm1' : (3 * m + 1 - 4) / 3 = m - 1 := by omega
    have hm0 : m - 1 + 1 = m := by omega
    have hm1 : m - 1 + 2 = m + 1 := by omega
    rwa [hm1', hm0, hm1] at hlt
  have hlo_p : (3 : ℝ) ^ ((d - 1) * (m + 1)) / ((m + 1).factorial : ℝ) * x ^ (m + 1) <
      (assocPoly (g d) (3 * m + 3)).eval x := by
    simpa [show (3 * m + 3) / 3 = m + 1 by omega] using
      lt_eval_assocPoly_of_mod_three_eq_zero hg (n := 3 * m + 3) (by omega : 1 ≤ d)
        (by omega) (by omega) hx0
  have hlo_eq : ((4 * (3 : ℝ) ^ (m - 1)) ^ (d - 1) / ((m - 1).factorial : ℝ) *
        (x ^ m + x ^ (m + 1) / 2)) *
      ((3 : ℝ) ^ ((d - 1) * (m + 1)) / ((m + 1).factorial : ℝ) * x ^ (m + 1)) =
      A ^ 2 * (1 + eps) := by
    have hm_fac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.factorial_succ]
      push_cast; rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
    have hmp1_fac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_m1_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_m_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hc : (4 * (3 : ℝ) ^ (m - 1)) ^ (d - 1) * (3 : ℝ) ^ ((d - 1) * (m + 1)) =
        ((2 * (3 : ℝ) ^ m) ^ (d - 1)) ^ 2 := by
      have h3m : (3 : ℝ) ^ (m - 1) * (3 : ℝ) ^ (m + 1) = (3 : ℝ) ^ m * (3 : ℝ) ^ m := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc (4 * (3 : ℝ) ^ (m - 1)) ^ (d - 1) * (3 : ℝ) ^ ((d - 1) * (m + 1))
          = (4 * (3 : ℝ) ^ (m - 1)) ^ (d - 1) * ((3 : ℝ) ^ (m + 1)) ^ (d - 1) := by
            rw [mul_comm (d - 1) (m + 1), pow_mul]
        _ = (4 * (3 : ℝ) ^ (m - 1) * (3 : ℝ) ^ (m + 1)) ^ (d - 1) := by rw [← mul_pow]
        _ = ((2 * (3 : ℝ) ^ m) * (2 * (3 : ℝ) ^ m)) ^ (d - 1) := by
            rw [mul_assoc 4, h3m]; congr 1; ring
        _ = ((2 * (3 : ℝ) ^ m) ^ (d - 1)) ^ 2 := by
            rw [← sq, ← pow_mul, mul_comm 2 (d - 1), pow_mul]
    have hx_eps : (m : ℝ) * (x ^ m + x ^ (m + 1) / 2) / ((m : ℝ) + 1) =
        x ^ (m + 1) * (1 + eps) := by
      dsimp only [eps]; rw [pow_succ x m]; field_simp [hx0.ne']; ring
    rw [hmp1_fac]
    calc _ = ((4 * (3 : ℝ) ^ (m - 1)) ^ (d - 1) * (3 : ℝ) ^ ((d - 1) * (m + 1))) /
          (((m - 1).factorial : ℝ) * (m.factorial : ℝ)) *
          ((x ^ m + x ^ (m + 1) / 2) / ((m : ℝ) + 1) * x ^ (m + 1)) := by
          field_simp [hfac_m1_ne, hfac_m_ne]
      _ = ((2 * (3 : ℝ) ^ m) ^ (d - 1)) ^ 2 / (m.factorial : ℝ) ^ 2 *
          ((m : ℝ) * (x ^ m + x ^ (m + 1) / 2) / ((m : ℝ) + 1) * x ^ (m + 1)) := by
          rw [hc, hm_fac]; field_simp [hm_pos.ne']
      _ = A ^ 2 * (1 + eps) := by rw [hx_eps]; dsimp only [A]; ring
  have hlo_prod : A ^ 2 * (1 + eps) <
      (assocPoly (g d) (3 * m + 1)).eval x * (assocPoly (g d) (3 * m + 3)).eval x := by
    have h := mul_lt_mul'' hlo_m hlo_p (by positivity) (by positivity); linarith only [h, hlo_eq]
  have h16_eq : (16 * (3 : ℝ) ^ (m - 2)) ^ (d - 1) =
      (2 * (3 : ℝ) ^ m) ^ (d - 1) * (8 / 9 : ℝ) ^ (d - 1) := by
    rw [← mul_pow]; congr 1
    have h3 : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm2, pow_add]
      norm_num; ring
    rw [h3]; ring
  have h89_inv : (8 / 9 : ℝ) ^ (d - 1) * (9 / 8 : ℝ) ^ (d - 1) = 1 := by rw [← mul_pow]; norm_num
  have hQ_eps : (m : ℝ) ^ m / (x ^ (m + 1) * r ^ (3 * m + 2)) * (8 / 9 : ℝ) ^ (d - 1) ≤
      eps / 3 := by
    have h1 := mul_le_mul_of_nonneg_right hQ_le (show 0 ≤ (8 / 9 : ℝ) ^ (d - 1) by positivity)
    rw [mul_comm ((9 / 8 : ℝ) ^ (d - 1)), h89_inv] at h1
    have h2 : (3 / eps * (m : ℝ) ^ m / (x ^ (m + 1) * r ^ (3 * m + 2)) * (8 / 9 : ℝ) ^ (d - 1)) *
        (eps / 3) ≤ 1 * (eps / 3) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hcalc : (3 / eps * (m : ℝ) ^ m / (x ^ (m + 1) * r ^ (3 * m + 2)) * (8 / 9 : ℝ) ^ (d - 1)) *
        (eps / 3) = (m : ℝ) ^ m / (x ^ (m + 1) * r ^ (3 * m + 2)) * (8 / 9 : ℝ) ^ (d - 1) := by
      field_simp [heps_pos.ne']
    linarith only [h2, hcalc]
  have hp_sq_lt : (assocPoly (g d) (3 * m + 2)).eval x ^ 2 < A ^ 2 * (1 + eps) := by
    by_cases heps3 : eps ≤ 3
    · have hxr_pow : x ^ (m + 1) * r ^ (3 * m + 2) ≤ (4 / 9 : ℝ) ^ m := by
        have hr_le1 : r ≤ 1 := hr1.le
        have hpow_le : (x * r ^ 3) ^ m ≤ (4 / 9 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hxr3 m
        calc x ^ (m + 1) * r ^ (3 * m + 2) = (x * r ^ 3) ^ m * ((x * r) * r) := by
              rw [mul_pow, ← pow_mul r 3 m, pow_succ x m, pow_add r (3 * m) 2]; ring
          _ ≤ (4 / 9 : ℝ) ^ m * (1 * 1) := by gcongr
          _ = (4 / 9 : ℝ) ^ m := by ring
      have hlog8 : 8 * (m : ℝ) * Real.log (9 / 4 * (m : ℝ)) ≤ ((d - 1 : ℕ) : ℝ) := by
        have heps_ge1 : 1 ≤ 3 / eps := (one_le_div heps_pos).mpr heps3
        have hpow_98 : (9 / 4 * (m : ℝ)) ^ m ≤ (9 / 8 : ℝ) ^ (d - 1) := by
          calc (9 / 4 * (m : ℝ)) ^ m = 1 * (m : ℝ) ^ m / (4 / 9 : ℝ) ^ m := by
                rw [show (9 / 4 * (m : ℝ)) = (m : ℝ) / (4 / 9 : ℝ) by ring, div_pow, one_mul]
            _ ≤ 3 / eps * (m : ℝ) ^ m / (x ^ (m + 1) * r ^ (3 * m + 2)) :=
                div_le_div₀ (by positivity) (by gcongr) (by positivity) hxr_pow
            _ ≤ (9 / 8 : ℝ) ^ (d - 1) := hQ_le
        have hlog_pow := Real.log_le_log (by positivity) hpow_98
        rw [Real.log_pow, Real.log_pow] at hlog_pow
        have hlog98 : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
        have h1 : (m : ℝ) * Real.log (9 / 4 * (m : ℝ)) ≤ ((d - 1 : ℕ) : ℝ) * (1 / 8 : ℝ) :=
          hlog_pow.trans (mul_le_mul_of_nonneg_left hlog98 (Nat.cast_nonneg _))
        linarith only [h1]
      have hfac := factor_le_four_thirds_of_eight_mul_log (by omega : 1 ≤ d)
        (by omega : 2 ≤ 3 * m + 2) (by omega : 3 * m + 2 ≤ 4 * m) hm2 hlog8
      have himp := eval_assocPoly_le_improve_universal hg (by omega : 1 ≤ d)
        (by omega : 8 ≤ 3 * m + 2) (by omega) hx0.le
      rw [show (3 * m + 2 - 2) / 3 = m by omega, h16_eq] at himp
      have hrem : (1 + ((((3 * m + 2 : ℕ) : ℝ) - 1) / ((3 * m + 2 : ℕ) : ℝ)) ^ (d - 1)) ^
          ((3 * m + 2) / 2) * ((2 * (3 : ℝ) ^ m) ^ (d - 1) * (8 / 9 : ℝ) ^ (d - 1)) *
          (assocPoly (g 1) (3 * m + 2)).eval x ≤ A * (2 / 9 * eps) := by
        have hfac_m : (m.factorial : ℝ) / (m : ℝ) ^ m ≤ 1 / 2 := by
          have := factorial_le_half_pow_of_two_le hm2
          exact (div_le_iff₀ (by positivity)).mpr (by linarith only [this])
        have hterm : ((m : ℝ) ^ m / (x ^ (m + 1) * r ^ (3 * m + 2)) * (8 / 9 : ℝ) ^ (d - 1)) *
            ((m.factorial : ℝ) / (m : ℝ) ^ m) ≤ eps / 3 * (1 / 2) :=
          mul_le_mul hQ_eps hfac_m (by positivity) (by positivity)
        have heq_rhs : (2 * (3 : ℝ) ^ m) ^ (d - 1) * (8 / 9 : ℝ) ^ (d - 1) * r⁻¹ ^ (3 * m + 2) =
            A * ((m : ℝ) ^ m / (x ^ (m + 1) * r ^ (3 * m + 2)) * (8 / 9 : ℝ) ^ (d - 1) *
              ((m.factorial : ℝ) / (m : ℝ) ^ m)) := by
          dsimp only [A]; rw [inv_pow]; field_simp [hx0.ne', hr0.ne', hm_pos.ne']
        have hr1_nn := eval_assocPoly_classD_nn hg le_rfl (3 * m + 2) hx0.le
        calc _ ≤ 4 / 3 * ((2 * (3 : ℝ) ^ m) ^ (d - 1) * (8 / 9 : ℝ) ^ (d - 1)) *
              (assocPoly (g 1) (3 * m + 2)).eval x := by gcongr
          _ ≤ 4 / 3 * ((2 * (3 : ℝ) ^ m) ^ (d - 1) * (8 / 9 : ℝ) ^ (d - 1) *
              r⁻¹ ^ (3 * m + 2)) := by
              rw [mul_assoc (4 / 3 : ℝ)]; gcongr; exact hr_bound (3 * m + 2)
          _ = 4 / 3 * A * ((m : ℝ) ^ m / (x ^ (m + 1) * r ^ (3 * m + 2)) * (8 / 9 : ℝ) ^ (d - 1) *
                ((m.factorial : ℝ) / (m : ℝ) ^ m)) := by rw [heq_rhs]; ring
          _ ≤ 4 / 3 * A * (eps / 3 * (1 / 2)) := by gcongr
          _ = A * (2 / 9 * eps) := by ring
      have hp_le : (assocPoly (g d) (3 * m + 2)).eval x ≤ A * (1 + 2 / 9 * eps) := by
        linarith only [himp, hrem]
      have hp_sq := pow_le_pow_left₀ (eval_assocPoly_classD_nn hg (by omega : 1 ≤ d) (3 * m + 2)
        hx0.le) hp_le 2
      have h29 : (1 + 2 / 9 * eps) ^ 2 < 1 + eps := by nlinarith only [heps_pos, heps3]
      calc (assocPoly (g d) (3 * m + 2)).eval x ^ 2 ≤ A ^ 2 * (1 + 2 / 9 * eps) ^ 2 := by
            rwa [mul_pow] at hp_sq
        _ < A ^ 2 * (1 + eps) := mul_lt_mul_of_pos_left h29 (sq_pos_of_pos hA_pos)
    · push Not at heps3
      have hx27 : x < 2 / 7 := by
        have hinv : 7 / 2 < 1 / x := by linarith only [heps3, heps_lt]
        rw [lt_div_iff₀ hx0] at hinv; linarith only [hinv]
      have hr_pow_le1 : r ^ (3 * m + 2) ≤ 1 := pow_le_one₀ hr0.le hr1.le
      have hmx_gt1 : 7 < (m : ℝ) / x := by
        rw [lt_div_iff₀ hx0]; nlinarith only [hx0, hx27, hm_ge2]
      have heps_inv' : 3 * x ≤ 3 / eps := by
        rw [show 3 * x = 3 / (1 / x) by field_simp [hx0.ne']]
        gcongr; linarith only [heps_lt]
      have hQ_mx : 3 * ((m : ℝ) / x) ^ m ≤ (9 / 8 : ℝ) ^ (d - 1) := by
        calc 3 * ((m : ℝ) / x) ^ m = (3 * x) * (m : ℝ) ^ m / (x ^ (m + 1) * 1) := by
              rw [div_pow, pow_succ x m]; field_simp [hx0.ne']
          _ ≤ 3 / eps * (m : ℝ) ^ m / (x ^ (m + 1) * r ^ (3 * m + 2)) :=
              div_le_div₀ (by positivity) (by gcongr) (by positivity)
                (mul_le_mul_of_nonneg_left hr_pow_le1 (by positivity))
          _ ≤ (9 / 8 : ℝ) ^ (d - 1) := hQ_le
      have hmx_inv : ((m : ℝ) / x) ^ m * (8 / 9 : ℝ) ^ (d - 1) ≤ 1 / 3 := by
        have h1_rhs : (9 / 8 : ℝ) ^ (d - 1) * (8 / 9 : ℝ) ^ (d - 1) = 1 := by
          rw [mul_comm, h89_inv]
        have h1 := (mul_le_mul_of_nonneg_right hQ_mx (by positivity)).trans_eq h1_rhs
        linarith only [h1]
      have hmxr_inv : (m : ℝ) ^ m / (x ^ m * r ^ (3 * m + 2)) * (8 / 9 : ℝ) ^ (d - 1) ≤ 1 / 3 := by
        have hQ_mxr : 3 * (m : ℝ) ^ m / (x ^ m * r ^ (3 * m + 2)) ≤ (9 / 8 : ℝ) ^ (d - 1) := by
          calc 3 * (m : ℝ) ^ m / (x ^ m * r ^ (3 * m + 2))
              = (3 * x) * (m : ℝ) ^ m / (x ^ (m + 1) * r ^ (3 * m + 2)) := by
                rw [pow_succ x m]; field_simp [hx0.ne', hr0.ne']
            _ ≤ 3 / eps * (m : ℝ) ^ m / (x ^ (m + 1) * r ^ (3 * m + 2)) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right heps_inv' (by positivity))
                  (by positivity)
            _ ≤ (9 / 8 : ℝ) ^ (d - 1) := hQ_le
        have h1_rhs : (9 / 8 : ℝ) ^ (d - 1) * (8 / 9 : ℝ) ^ (d - 1) = 1 := by
          rw [mul_comm, h89_inv]
        have h1 := (mul_le_mul_of_nonneg_right hQ_mxr (by positivity)).trans_eq h1_rhs
        have hrew : 3 * (m : ℝ) ^ m / (x ^ m * r ^ (3 * m + 2)) * (8 / 9 : ℝ) ^ (d - 1) =
            3 * ((m : ℝ) ^ m / (x ^ m * r ^ (3 * m + 2)) * (8 / 9 : ℝ) ^ (d - 1)) := by ring
        linarith only [h1, hrew]
      have hlog_mx : ((3 * m + 2 : ℕ) : ℝ) * (2 * Real.log ((m : ℝ) / x)) ≤ (d : ℝ) - 1 := by
        have hpow_le : ((m : ℝ) / x) ^ m ≤ (9 / 8 : ℝ) ^ (d - 1) := by
          have h0 : (0 : ℝ) ≤ ((m : ℝ) / x) ^ m := by positivity
          have h1 : ((m : ℝ) / x) ^ m ≤ 3 * ((m : ℝ) / x) ^ m := by linarith only [h0]
          exact h1.trans hQ_mx
        have hlog_pow := Real.log_le_log (by positivity) hpow_le
        rw [Real.log_pow, Real.log_pow] at hlog_pow
        have hlog98 : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
          linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
        have h1 : (m : ℝ) * Real.log ((m : ℝ) / x) ≤ ((d - 1 : ℕ) : ℝ) * (1 / 8 : ℝ) :=
          hlog_pow.trans (mul_le_mul_of_nonneg_left hlog98 (Nat.cast_nonneg _))
        have hnn : 0 ≤ Real.log ((m : ℝ) / x) := Real.log_nonneg (by linarith only [hmx_gt1])
        have hn_le : ((3 * m + 2 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by
          exact_mod_cast (by omega : 3 * m + 2 ≤ 4 * m)
        have hpred : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        rw [← hpred]
        calc ((3 * m + 2 : ℕ) : ℝ) * (2 * Real.log ((m : ℝ) / x))
            ≤ (4 * (m : ℝ)) * (2 * Real.log ((m : ℝ) / x)) := by gcongr
          _ = 8 * ((m : ℝ) * Real.log ((m : ℝ) / x)) := by ring
          _ ≤ 8 * (((d - 1 : ℕ) : ℝ) * (1 / 8 : ℝ)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = ((d - 1 : ℕ) : ℝ) := by ring
      have hu_half : 2 * (m : ℝ) / ((m : ℝ) / x) ^ 2 ≤ 1 / 2 := by
        rw [div_pow, div_div_eq_mul_div]
        have hx2 : x ^ 2 ≤ (2 / 7 : ℝ) ^ 2 := pow_le_pow_left₀ hx0.le hx27.le 2
        calc 2 * (m : ℝ) * x ^ 2 / (m : ℝ) ^ 2 = 2 * x ^ 2 / (m : ℝ) := by
              field_simp [hm_pos.ne']
          _ ≤ 2 * (2 / 7 : ℝ) ^ 2 / 2 := by gcongr
          _ ≤ 1 / 2 := by norm_num
      have hpow_sub : (1 + ((((3 * m + 2 : ℕ) : ℝ) - 1) / ((3 * m + 2 : ℕ) : ℝ)) ^ (d - 1)) ^
          ((3 * m + 2) / 2) - 1 ≤ 4 * x ^ 2 / (m : ℝ) := by
        have h1 := one_add_pred_div_pow_half_sub_one_le (by omega : 1 ≤ d)
          (by omega : 2 ≤ 3 * m + 2) (by positivity) hm_pos hlog_mx
          (by exact_mod_cast (by omega : 3 * m + 2 ≤ 4 * m)) hu_half
        rw [div_pow (m : ℝ) x 2, div_div_eq_mul_div] at h1
        exact h1.trans_eq (by field_simp [hm_pos.ne'])
      have hdecomp := eval_assocPoly_le_psiSeq_add_decomp_mod_two hg (by omega : 1 ≤ d)
        (by omega : 8 ≤ 3 * m + 2) (by omega) hx0.le
      have hpsi_d := eval_assocPoly_psiSeq_le_improve (by omega : 1 ≤ d)
        (by omega : 8 ≤ 3 * m + 2) (by omega) hx0.le
      have hid_bnd := eval_assocPoly_psiSeq_one_le_mul_pow (by omega : 1 ≤ 3 * m + 2) hx0.le
        hx27.le
      rw [show (3 * m + 2 - 2) / 3 = m by omega, h16_eq] at hdecomp
      rw [show (3 * m + 2 - 2) / 3 = m by omega, h16_eq] at hpsi_d
      let B1 : ℝ := (2 * (3 : ℝ) ^ m) ^ (d - 1) * (8 / 9 : ℝ) ^ (d - 1) *
        (x * (5 / 4 : ℝ) ^ (3 * m + 2))
      let B2 : ℝ := (4 * x ^ 2 / (m : ℝ)) * ((2 * (3 : ℝ) ^ m) ^ (d - 1) *
        (8 / 9 : ℝ) ^ (d - 1)) * r⁻¹ ^ (3 * m + 2)
      have hp_b12 : (assocPoly (g d) (3 * m + 2)).eval x ≤ A + B1 + B2 := by
        have h1 : (assocPoly (psiSeq d) (3 * m + 2)).eval x ≤ A + B1 := by
          dsimp only [A, B1]
          calc (assocPoly (psiSeq d) (3 * m + 2)).eval x
              ≤ (2 * (3 : ℝ) ^ m) ^ (d - 1) / (m.factorial : ℝ) * x ^ (m + 1) +
                  (2 * (3 : ℝ) ^ m) ^ (d - 1) * (8 / 9 : ℝ) ^ (d - 1) *
                    (assocPoly (psiSeq 1) (3 * m + 2)).eval x := hpsi_d
            _ ≤ (2 * (3 : ℝ) ^ m) ^ (d - 1) / (m.factorial : ℝ) * x ^ (m + 1) +
                  (2 * (3 : ℝ) ^ m) ^ (d - 1) * (8 / 9 : ℝ) ^ (d - 1) *
                    (x * (5 / 4 : ℝ) ^ (3 * m + 2)) := by gcongr
        have h2 : ((1 + ((((3 * m + 2 : ℕ) : ℝ) - 1) / ((3 * m + 2 : ℕ) : ℝ)) ^ (d - 1)) ^
            ((3 * m + 2) / 2) - 1) * ((2 * (3 : ℝ) ^ m) ^ (d - 1) * (8 / 9 : ℝ) ^ (d - 1)) *
            (assocPoly (g 1) (3 * m + 2)).eval x ≤ B2 := by
          dsimp only [B2]
          have hg1_nn := eval_assocPoly_classD_nn hg le_rfl (3 * m + 2) hx0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_right hpow_sub (by positivity))
            (hr_bound (3 * m + 2)) hg1_nn (by positivity)
        dsimp only [A] at h1 ⊢; linarith only [h1, h2, hdecomp]
      have hB1_eq : B1 = A * ((m.factorial : ℝ) / (m : ℝ) ^ m *
          (((m : ℝ) / x) ^ m * (8 / 9 : ℝ) ^ (d - 1)) * (5 / 4 : ℝ) ^ (3 * m + 2)) := by
        dsimp only [A, B1]
        rw [div_pow, pow_succ x m]
        field_simp [hx0.ne', hm_pos.ne']
        ring
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0.ne', one_pow, mul_one]
      have hB2_eq : B2 = A * (4 * x / (m : ℝ) * ((m.factorial : ℝ) / (m : ℝ) ^ m) *
          ((m : ℝ) ^ m / (x ^ m * r ^ (3 * m + 2)) * (8 / 9 : ℝ) ^ (d - 1))) := by
        dsimp only [A, B2]; rw [inv_pow, pow_succ x m]; field_simp [hx0.ne', hr0.ne', hm_pos.ne']
      have hb_lt : B1 + B2 < A := by
        rcases eq_or_lt_of_le hm2 with rfl | hm3
        · have heps2 : eps * x ≤ 2 / 3 := by
            have heq : eps * x = 2 / 3 - 2 / 3 * x := by
              dsimp only [eps]; field_simp [hx0.ne']; ring
            linarith only [hx0, heq]
          have hmx2 : ((2 : ℝ) / x) ^ 2 * (8 / 9 : ℝ) ^ (d - 1) ≤ 2 / 9 := by
            have h1 : ((2 : ℝ) / x) ^ 2 * (8 / 9 : ℝ) ^ (d - 1) ≤
                (2 : ℝ) ^ 2 / (x ^ 3 * r ^ 8) * (8 / 9 : ℝ) ^ (d - 1) * x := by
              have hle1 : (1 : ℝ) ≤ 1 / r ^ 8 :=
                (one_le_div (pow_pos hr0 8)).mpr (pow_le_one₀ hr0.le hr1.le)
              calc ((2 : ℝ) / x) ^ 2 * (8 / 9 : ℝ) ^ (d - 1)
                  = (2 : ℝ) ^ 2 / x ^ 3 * (8 / 9 : ℝ) ^ (d - 1) * x * 1 := by
                    rw [div_pow]; field_simp [hx0.ne']
                _ ≤ (2 : ℝ) ^ 2 / x ^ 3 * (8 / 9 : ℝ) ^ (d - 1) * x * (1 / r ^ 8) := by gcongr
                _ = (2 : ℝ) ^ 2 / (x ^ 3 * r ^ 8) * (8 / 9 : ℝ) ^ (d - 1) * x := by ring
            have h2 := mul_le_mul_of_nonneg_right (by simpa using hQ_eps) hx0.le
            have h2' : (2 : ℝ) ^ 2 / (x ^ 3 * r ^ 8) * (8 / 9 : ℝ) ^ (d - 1) * x ≤ eps * x / 3 := by
              have hrew : (2 : ℝ) ^ 2 / (x ^ 3 * r ^ 8) * (8 / 9 : ℝ) ^ (d - 1) * x =
                  ((2 : ℕ) : ℝ) ^ 2 / (x ^ (2 + 1) * r ^ (3 * 2 + 2)) * (8 / 9 : ℝ) ^ (d - 1) *
                    x := by norm_num
              linarith only [h2, hrew]
            linarith only [h1, h2', heps2]
          have hB1_le : B1 ≤ A * ((5 / 4 : ℝ) ^ 8 / 9) := by
            rw [hB1_eq, show (3 * 2 + 2 : ℕ) = 8 by decide,
              show (((2 : ℕ).factorial : ℝ) / ((2 : ℕ) : ℝ) ^ 2) = 1 / 2 by norm_num]
            have h1 : 1 / 2 * ((((2 : ℕ) : ℝ) / x) ^ 2 * (8 / 9 : ℝ) ^ (d - 1)) * (5 / 4 : ℝ) ^ 8 ≤
                1 / 2 * (2 / 9) * (5 / 4 : ℝ) ^ 8 := by
              have hmx2' : (((2 : ℕ) : ℝ) / x) ^ 2 * (8 / 9 : ℝ) ^ (d - 1) ≤ 2 / 9 := by
                simpa using hmx2
              gcongr
            calc A * (1 / 2 * ((((2 : ℕ) : ℝ) / x) ^ 2 * (8 / 9 : ℝ) ^ (d - 1)) *
                  (5 / 4 : ℝ) ^ 8)
                ≤ A * (1 / 2 * (2 / 9) * (5 / 4 : ℝ) ^ 8) := by gcongr
              _ = A * ((5 / 4 : ℝ) ^ 8 / 9) := by ring
          have hB2_le : B2 ≤ A * (2 / 21) := by
            rw [hB2_eq, show (3 * 2 + 2 : ℕ) = 8 by decide,
              show (((2 : ℕ).factorial : ℝ) / ((2 : ℕ) : ℝ) ^ 2) = 1 / 2 by norm_num]
            have hmxr2 : ((2 : ℕ) : ℝ) ^ 2 / (x ^ 2 * r ^ 8) * (8 / 9 : ℝ) ^ (d - 1) ≤ 1 / 3 := by
              simpa using hmxr_inv
            have h1 : 4 * x / ((2 : ℕ) : ℝ) * (1 / 2) *
                (((2 : ℕ) : ℝ) ^ 2 / (x ^ 2 * r ^ 8) * (8 / 9 : ℝ) ^ (d - 1)) ≤
                4 * (2 / 7) / 2 * (1 / 2) * (1 / 3) :=
              mul_le_mul (by norm_num; linarith only [hx27]) hmxr2 (by positivity) (by positivity)
            calc A * (4 * x / ((2 : ℕ) : ℝ) * (1 / 2) *
                  (((2 : ℕ) : ℝ) ^ 2 / (x ^ 2 * r ^ 8) * (8 / 9 : ℝ) ^ (d - 1)))
                ≤ A * (4 * (2 / 7) / 2 * (1 / 2) * (1 / 3)) := by gcongr
              _ = A * (2 / 21) := by ring
          have hsum_lt : (5 / 4 : ℝ) ^ 8 / 9 + 2 / 21 < 1 := by norm_num
          nlinarith only [hB1_le, hB2_le, hsum_lt, hA_pos]
        · have hm3 : 3 ≤ m := by omega
          have hfac_m := factorial_le_two_ninths_mul_half_pow hm3
          have hpow54 : (1 / 2 : ℝ) ^ (m - 3) * (5 / 4 : ℝ) ^ (3 * m + 2) ≤ (5 / 4 : ℝ) ^ 11 := by
            rw [show 3 * m + 2 = 3 * (m - 3) + 11 by omega, pow_add, ← mul_assoc,
              mul_comm ((1 / 2 : ℝ) ^ (m - 3)), mul_assoc]
            have h128 : (1 / 2 : ℝ) ^ (m - 3) * (5 / 4 : ℝ) ^ (3 * (m - 3)) ≤ 1 := by
              rw [pow_mul (5 / 4 : ℝ) 3 (m - 3), ← mul_pow]
              exact pow_le_one₀ (by positivity) (by norm_num)
            nlinarith only [h128, show 0 ≤ (5 / 4 : ℝ) ^ 11 by positivity]
          have hB1_le : B1 ≤ A * (2 / 9 * (5 / 4 : ℝ) ^ 11 / 3) := by
            rw [hB1_eq]
            have h1 : (m.factorial : ℝ) / (m : ℝ) ^ m *
                (((m : ℝ) / x) ^ m * (8 / 9 : ℝ) ^ (d - 1)) * (5 / 4 : ℝ) ^ (3 * m + 2) ≤
                (2 / 9 * (1 / 2 : ℝ) ^ (m - 3)) * (1 / 3) * (5 / 4 : ℝ) ^ (3 * m + 2) := by
              gcongr
            have h2 : (2 / 9 * (1 / 2 : ℝ) ^ (m - 3)) * (1 / 3) * (5 / 4 : ℝ) ^ (3 * m + 2) =
                2 / 9 * ((1 / 2 : ℝ) ^ (m - 3) * (5 / 4 : ℝ) ^ (3 * m + 2)) / 3 := by ring
            have h3 : 2 / 9 * ((1 / 2 : ℝ) ^ (m - 3) * (5 / 4 : ℝ) ^ (3 * m + 2)) / 3 ≤
                2 / 9 * (5 / 4 : ℝ) ^ 11 / 3 := by gcongr
            exact mul_le_mul_of_nonneg_left (h1.trans (h2 ▸ h3)) hA_pos.le
          have hB2_le : B2 ≤ A * (16 / 567) := by
            rw [hB2_eq]
            have hm3R : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
            have hfac_29 : (m.factorial : ℝ) / (m : ℝ) ^ m ≤ 2 / 9 :=
              hfac_m.trans (by
                have hle1 : (1 / 2 : ℝ) ^ (m - 3) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
                linarith only [hle1])
            have h1 : 4 * x / (m : ℝ) * ((m.factorial : ℝ) / (m : ℝ) ^ m) *
                ((m : ℝ) ^ m / (x ^ m * r ^ (3 * m + 2)) * (8 / 9 : ℝ) ^ (d - 1)) ≤
                4 * (2 / 7) / 3 * (2 / 9) * (1 / 3) := by gcongr
            exact mul_le_mul_of_nonneg_left (h1.trans_eq (by ring)) hA_pos.le
          have hsum_lt : 2 / 9 * (5 / 4 : ℝ) ^ 11 / 3 + 16 / 567 < 1 := by norm_num
          nlinarith only [hB1_le, hB2_le, hsum_lt, hA_pos]
      have hp_lt2A : (assocPoly (g d) (3 * m + 2)).eval x < 2 * A := by
        linarith only [hp_b12, hb_lt]
      have hp_sq := pow_lt_pow_left₀ hp_lt2A (eval_assocPoly_classD_nn hg (by omega : 1 ≤ d)
        (3 * m + 2) hx0.le) (by decide : 2 ≠ 0)
      have h4_lt : (2 * A) ^ 2 < A ^ 2 * (1 + eps) := by
        rw [mul_pow]; nlinarith only [heps3, sq_pos_of_pos hA_pos]
      exact hp_sq.trans h4_lt
  rw [eval_turanPoly_of_one_le (g d) (by omega : 1 ≤ 3 * m + 2)]
  simp only [show 3 * m + 2 - 1 = 3 * m + 1 by omega, show 3 * m + 2 + 1 = 3 * m + 3 by omega]
  linarith only [hlo_prod, hp_sq_lt]

/-- **Theorem 1.2** (unified, unconditional for all $g \in \mathbb{D}$): for every $n \ge 3$ with
$n \ne 5$, $x > 0$, and $0 < r < R$ satisfying $P_k^{g_1}(x) \le r^{-k}$ for all $k$:
(i) if $n \equiv 0 \pmod{3}$, then $\Delta_n^{g_d}(x) > 0$ for all $d \ge d_0(n, x)$;
(ii) if $n \equiv 1 \pmod{3}$, then $\Delta_n^{g_d}(x) < 0$ for all $d \ge d_0(n, x)$;
(iii) if $n \equiv 2 \pmod{3}$ and $x < 2 - \frac{12}{n + 4}$, then $\Delta_n^{g_d}(x) < 0$
for all $d \ge d_0(n, x)$. -/
theorem theorem1_2 {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < (logGenSeries (g 1)).radius)
    {x : ℝ} (hx : 0 < x)
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    {n d : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≠ 5) :
    (n % 3 = 0 → dZeroModZero n x r ≤ (d : ℝ) → 0 < (turanPoly (g d) n).eval x) ∧
    (n % 3 = 1 → dZeroModOne n x r ≤ (d : ℝ) → (turanPoly (g d) n).eval x < 0) ∧
    (n % 3 = 2 → x < 2 - 12 / ((n : ℝ) + 4) → dZeroModTwo n x r ≤ (d : ℝ) →
      (turanPoly (g d) n).eval x < 0) :=
  ⟨fun h0 hd ↦ theorem1_2_mod_three_eq_zero hg hr0 hrR hx hr_bound hn3 h0 hd,
   fun h1 hd ↦ theorem1_2_mod_three_eq_one hg hr0 hrR hx hr_bound (by omega) h1 hd,
   fun h2 hx_hi hd ↦ theorem1_2_mod_three_eq_two hg hr0 hrR hx hx_hi hr_bound (by omega) h2 hd⟩

private lemma inv_pow_of_zpow {g1 : ℕ → ℝ} {x r : ℝ}
    (h : ∀ k : ℕ, (assocPoly g1 k).eval x ≤ r ^ (-(k : ℤ)))
    (k : ℕ) : (assocPoly g1 k).eval x ≤ r⁻¹ ^ k := by
  simpa only [zpow_neg, zpow_natCast, inv_pow] using h k

/-- `r ^ (-(k : ℤ))` binder variant of **Theorem 1.2(i)**. -/
theorem theorem1_2_mod_three_eq_zero_zpow {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < (logGenSeries (g 1)).radius)
    {x : ℝ} (hx : 0 < x)
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r ^ (-(k : ℤ)))
    {n d : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0) (hd : dZeroModZero n x r ≤ (d : ℝ)) :
    0 < (turanPoly (g d) n).eval x :=
  theorem1_2_mod_three_eq_zero hg hr0 hrR hx (inv_pow_of_zpow hr_bound) hn hmod hd

/-- `r ^ (-(k : ℤ))` binder variant of **Theorem 1.2(ii)**. -/
theorem theorem1_2_mod_three_eq_one_zpow {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < (logGenSeries (g 1)).radius)
    {x : ℝ} (hx : 0 < x)
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r ^ (-(k : ℤ)))
    {n d : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1) (hd : dZeroModOne n x r ≤ (d : ℝ)) :
    (turanPoly (g d) n).eval x < 0 :=
  theorem1_2_mod_three_eq_one hg hr0 hrR hx (inv_pow_of_zpow hr_bound) hn hmod hd

/-- `r ^ (-(k : ℤ))` binder variant of **Theorem 1.2(iii)**. -/
theorem theorem1_2_mod_three_eq_two_zpow {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < (logGenSeries (g 1)).radius)
    {n d : ℕ} {x : ℝ} (hx0 : 0 < x) (hx_hi : x < 2 - 12 / ((n : ℝ) + 4))
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r ^ (-(k : ℤ)))
    (hn : 8 ≤ n) (hmod : n % 3 = 2) (hd : dZeroModTwo n x r ≤ (d : ℝ)) :
    (turanPoly (g d) n).eval x < 0 :=
  theorem1_2_mod_three_eq_two hg hr0 hrR hx0 hx_hi (inv_pow_of_zpow hr_bound) hn hmod hd

/-- `r ^ (-(k : ℤ))` binder variant of unified **Theorem 1.2**. -/
theorem theorem1_2_zpow {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < (logGenSeries (g 1)).radius)
    {x : ℝ} (hx : 0 < x)
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r ^ (-(k : ℤ)))
    {n d : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≠ 5) :
    (n % 3 = 0 → dZeroModZero n x r ≤ (d : ℝ) → 0 < (turanPoly (g d) n).eval x) ∧
    (n % 3 = 1 → dZeroModOne n x r ≤ (d : ℝ) → (turanPoly (g d) n).eval x < 0) ∧
    (n % 3 = 2 → x < 2 - 12 / ((n : ℝ) + 4) → dZeroModTwo n x r ≤ (d : ℝ) →
      (turanPoly (g d) n).eval x < 0) :=
  theorem1_2 hg hr0 hrR hx (inv_pow_of_zpow hr_bound) hn3 hn5

/-- `shiftedGenSeries` radius variant of unified **Theorem 1.2**. -/
theorem theorem1_2_shiftedGenSeries {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < (shiftedGenSeries (g 1)).radius)
    {x : ℝ} (hx : 0 < x)
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    {n d : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≠ 5) :
    (n % 3 = 0 → dZeroModZero n x r ≤ (d : ℝ) → 0 < (turanPoly (g d) n).eval x) ∧
    (n % 3 = 1 → dZeroModOne n x r ≤ (d : ℝ) → (turanPoly (g d) n).eval x < 0) ∧
    (n % 3 = 2 → x < 2 - 12 / ((n : ℝ) + 4) → dZeroModTwo n x r ≤ (d : ℝ) →
      (turanPoly (g d) n).eval x < 0) :=
  theorem1_2 hg hr0 ((radius_logGenSeries_eq_shiftedGenSeries (g 1)).symm ▸ hrR) hx hr_bound
    hn3 hn5

/-- Strict log-concavity form of **Theorem 1.2(i)**. -/
theorem isStrictLogConcaveAt_eval_assocPoly_of_mod_three_eq_zero {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < (logGenSeries (g 1)).radius)
    {x : ℝ} (hx : 0 < x)
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    {n d : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0) (hd : dZeroModZero n x r ≤ (d : ℝ)) :
    IsStrictLogConcaveAt (fun k ↦ (assocPoly (g d) k).eval x) n := by
  rw [← logConcaveDiscr_pos_iff, ← eval_turanPoly_eq_logConcaveDiscr]
  exact theorem1_2_mod_three_eq_zero hg hr0 hrR hx hr_bound hn hmod hd

/-- Strict log-convexity form of **Theorem 1.2(ii)**. -/
theorem isStrictLogConvexAt_eval_assocPoly_of_mod_three_eq_one {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < (logGenSeries (g 1)).radius)
    {x : ℝ} (hx : 0 < x)
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    {n d : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1) (hd : dZeroModOne n x r ≤ (d : ℝ)) :
    IsStrictLogConvexAt (fun k ↦ (assocPoly (g d) k).eval x) n :=
  (isStrictLogConvexAt_eval_assocPoly_iff (g d) x n).mpr
    (theorem1_2_mod_three_eq_one hg hr0 hrR hx hr_bound hn hmod hd)

/-- Strict log-convexity form of **Theorem 1.2(iii)**. -/
theorem isStrictLogConvexAt_eval_assocPoly_of_mod_three_eq_two {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < (logGenSeries (g 1)).radius)
    {n d : ℕ} {x : ℝ} (hx0 : 0 < x) (hx_hi : x < 2 - 12 / ((n : ℝ) + 4))
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    (hn : 8 ≤ n) (hmod : n % 3 = 2) (hd : dZeroModTwo n x r ≤ (d : ℝ)) :
    IsStrictLogConvexAt (fun k ↦ (assocPoly (g d) k).eval x) n :=
  (isStrictLogConvexAt_eval_assocPoly_iff (g d) x n).mpr
    (theorem1_2_mod_three_eq_two hg hr0 hrR hx0 hx_hi hr_bound hn hmod hd)

/-! ### 2. Repaired Theorem 1.1, `sigmaSeq` at `x = 1`, and the `x = 0` Erratum Counterexample -/

/-- **Repaired Theorem 1.1(a)** (`x > 0`): for any $g \in \mathbb{D}$, $n \ge 6$, and
$0 < x < 2 - \frac{12}{n + 4}$, we have $\Delta_n^{g_d}(x) \ge 0$ for all sufficiently large $d$
if and only if $n \equiv 0 \pmod{3}$. -/
theorem turan_eventually_nonneg_iff_mod_three_eq_zero {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {n : ℕ} (hn : 6 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx_hi : x < 2 - 12 / ((n : ℝ) + 4)) :
    (∀ᶠ d in Filter.atTop, 0 ≤ (turanPoly (g d) n).eval x) ↔ n % 3 = 0 := by
  obtain ⟨r, hr0, hrR, hr_bound⟩ := exists_radius_inv_pow_bound_assocPoly hg x
  constructor
  · intro hev
    by_contra hne0
    have hneg : ∀ᶠ d in Filter.atTop, (turanPoly (g d) n).eval x < 0 := by
      rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with h1 | h2
      · obtain ⟨D, hD⟩ := exists_nat_ge (dZeroModOne n x r)
        exact Filter.eventually_atTop.mpr ⟨D, fun d hd ↦
          theorem1_2_mod_three_eq_one hg hr0 hrR hx0 hr_bound (by omega) h1
            (hD.trans (by exact_mod_cast hd))⟩
      · obtain ⟨D, hD⟩ := exists_nat_ge (dZeroModTwo n x r)
        exact Filter.eventually_atTop.mpr ⟨D, fun d hd ↦
          theorem1_2_mod_three_eq_two hg hr0 hrR hx0 hx_hi hr_bound (by omega) h2
            (hD.trans (by exact_mod_cast hd))⟩
    obtain ⟨d, hnn, hlt⟩ := (hev.and hneg).exists
    linarith
  · intro h0
    obtain ⟨D, hD⟩ := exists_nat_ge (dZeroModZero n x r)
    exact Filter.eventually_atTop.mpr ⟨D, fun d hd ↦
      (theorem1_2_mod_three_eq_zero hg hr0 hrR hx0 hr_bound (by omega) h0
        (hD.trans (by exact_mod_cast hd))).le⟩

/-- **Repaired Theorem 1.1(b)** (`x > 0`): for any $g \in \mathbb{D}$, $n \ge 6$ with
$n \not\equiv 2 \pmod{3}$, and $x > 0$, we have $\Delta_n^{g_d}(x) \ge 0$ for all sufficiently
large $d$ if and only if $n \equiv 0 \pmod{3}$. -/
theorem turan_eventually_nonneg_iff_mod_three_eq_zero_of_ne_two {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 ≠ 2) {x : ℝ} (hx : 0 < x) :
    (∀ᶠ d in Filter.atTop, 0 ≤ (turanPoly (g d) n).eval x) ↔ n % 3 = 0 := by
  obtain ⟨r, hr0, hrR, hr_bound⟩ := exists_radius_inv_pow_bound_assocPoly hg x
  constructor
  · intro hev
    by_contra hne0
    have h1 : n % 3 = 1 := by omega
    obtain ⟨D, hD⟩ := exists_nat_ge (dZeroModOne n x r)
    have hneg : ∀ᶠ d in Filter.atTop, (turanPoly (g d) n).eval x < 0 :=
      Filter.eventually_atTop.mpr ⟨D, fun d hd ↦
        theorem1_2_mod_three_eq_one hg hr0 hrR hx hr_bound (by omega) h1
          (hD.trans (by exact_mod_cast hd))⟩
    obtain ⟨d, hnn, hlt⟩ := (hev.and hneg).exists
    linarith
  · intro h0
    obtain ⟨D, hD⟩ := exists_nat_ge (dZeroModZero n x r)
    exact Filter.eventually_atTop.mpr ⟨D, fun d hd ↦
      (theorem1_2_mod_three_eq_zero hg hr0 hrR hx hr_bound (by omega) h0
        (hD.trans (by exact_mod_cast hd))).le⟩

/-- `IsLogConcaveAt` form of **Repaired Theorem 1.1(a)** (`x > 0`). -/
theorem eventually_isLogConcaveAt_eval_assocPoly_iff_mod_three_eq_zero {g : ℕ → ℕ → ℝ}
    (hg : MemClassD g) {n : ℕ} (hn : 6 ≤ n) {x : ℝ} (hx0 : 0 < x)
    (hx_hi : x < 2 - 12 / ((n : ℝ) + 4)) :
    (∀ᶠ d in Filter.atTop, IsLogConcaveAt (fun k ↦ (assocPoly (g d) k).eval x) n) ↔
      n % 3 = 0 := by
  simp_rw [isLogConcaveAt_eval_assocPoly_iff _ x (by omega : 1 ≤ n)]
  exact turan_eventually_nonneg_iff_mod_three_eq_zero hg hn hx0 hx_hi

/-- `IsLogConcaveAt` form of **Repaired Theorem 1.1(b)** (`x > 0`). -/
theorem eventually_isLogConcaveAt_eval_assocPoly_iff_mod_three_eq_zero_of_ne_two {g : ℕ → ℕ → ℝ}
    (hg : MemClassD g) {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 ≠ 2) {x : ℝ} (hx : 0 < x) :
    (∀ᶠ d in Filter.atTop, IsLogConcaveAt (fun k ↦ (assocPoly (g d) k).eval x) n) ↔
      n % 3 = 0 := by
  simp_rw [isLogConcaveAt_eval_assocPoly_iff _ x (by omega : 1 ≤ n)]
  exact turan_eventually_nonneg_iff_mod_three_eq_zero_of_ne_two hg hn hmod hx

private lemma prod_map_psiSeq_div_local {d : ℕ} (hd : 1 ≤ d) {M : List ℕ}
    (hpos : ∀ m ∈ M, 1 ≤ m) :
    (M.map fun m : ℕ ↦ psiSeq d m / (m : ℝ)).prod = ((M.prod : ℕ) : ℝ) ^ (d - 1) := by
  induction M with
  | nil => simp
  | cons a L ih =>
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    have hdiv : psiSeq d a / (a : ℝ) = (a : ℝ) ^ (d - 1) := by
      rw [psiSeq_apply]
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
      exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, mul_pow, hdiv,
      ih fun m hm ↦ hpos m (List.mem_cons_of_mem a hm)]

private lemma exists_sigmaSeq_eight_const :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 1 ≤ d →
      (assocPoly (sigmaSeq d) 8).eval 1 ≤
        1 / 2 * (18 : ℝ) ^ (d - 1) + 25 / 24 * (16 : ℝ) ^ (d - 1) + C * (15 : ℝ) ^ (d - 1) := by
  let C1 : ℝ := ∑ k ∈ Finset.Icc 1 8, (#(posCompositionsOfLength k 8) : ℝ) / (k.factorial : ℝ)
  let C : ℝ := C1 + 15 * (assocPoly (sigmaSeq 1) 8).eval 1
  have hC_nn : 0 ≤ C :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (mul_nonneg (by norm_num) (eval_assocPoly_classD_nn memClassD_sigmaSeq le_rfl 8 zero_le_one))
  refine ⟨C, hC_nn, fun d hd ↦ ?_⟩
  have hdecomp := eval_assocPoly_le_psiSeq_add_decomp_mod_two memClassD_sigmaSeq hd
    (by decide : 8 ≤ 8) rfl zero_le_one
  norm_num at hdecomp
  have hrem_le : ((1 + (7 / 8 : ℝ) ^ (d - 1)) ^ 4 - 1) * (16 : ℝ) ^ (d - 1) *
      (assocPoly (sigmaSeq 1) 8).eval 1 ≤
      15 * (assocPoly (sigmaSeq 1) 8).eval 1 * (15 : ℝ) ^ (d - 1) := by
    set t : ℝ := (7 / 8 : ℝ) ^ (d - 1)
    have h78_nn : 0 ≤ t := by positivity
    have h78_le1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpoly : (1 + t) ^ 4 - 1 ≤ 15 * t :=
      calc (1 + t) ^ 4 - 1 = t * (4 + 6 * t + 4 * t ^ 2 + t ^ 3) := by ring
        _ ≤ t * (4 + 6 * 1 + 4 * 1 ^ 2 + 1 ^ 3) := by gcongr
        _ = 15 * t := by ring
    have h14 : t * (16 : ℝ) ^ (d - 1) ≤ (15 : ℝ) ^ (d - 1) := by
      dsimp only [t]; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by norm_num) (d - 1)
    have hs1_nn := eval_assocPoly_classD_nn memClassD_sigmaSeq le_rfl 8 zero_le_one
    calc ((1 + t) ^ 4 - 1) * (16 : ℝ) ^ (d - 1) * (assocPoly (sigmaSeq 1) 8).eval 1
        ≤ (15 * t) * (16 : ℝ) ^ (d - 1) * (assocPoly (sigmaSeq 1) 8).eval 1 := by gcongr
      _ = 15 * (assocPoly (sigmaSeq 1) 8).eval 1 * (t * (16 : ℝ) ^ (d - 1)) := by ring
      _ ≤ 15 * (assocPoly (sigmaSeq 1) 8).eval 1 * (15 : ℝ) ^ (d - 1) := by gcongr
  have hpsi8 : (assocPoly (psiSeq d) 8).eval 1 ≤
      1 / 2 * (18 : ℝ) ^ (d - 1) + 25 / 24 * (16 : ℝ) ^ (d - 1) + C1 * (15 : ℝ) ^ (d - 1) := by
    rw [eval_assocPoly_eq_sum_Icc_posCompositionsOfLength (psiSeq d) (by decide : 1 ≤ 8) 1]
    have hterm : ∀ k : ℕ, 1 / (k.factorial : ℝ) * (∑ M ∈ posCompositionsOfLength k 8,
        (M.map fun m : ℕ ↦ psiSeq d m / (m : ℝ)).prod) * (1 : ℝ) ^ k ≤
        (#((posCompositionsOfLength k 8).filter fun M ↦ M.prod = 18) : ℝ) / (k.factorial : ℝ) *
          (18 : ℝ) ^ (d - 1) +
        (#((posCompositionsOfLength k 8).filter fun M ↦ M.prod = 16) : ℝ) / (k.factorial : ℝ) *
          (16 : ℝ) ^ (d - 1) +
        (#(posCompositionsOfLength k 8) : ℝ) / (k.factorial : ℝ) * (15 : ℝ) ^ (d - 1) := by
      intro k
      have hM_le : ∀ M ∈ posCompositionsOfLength k 8,
          (M.map fun m : ℕ ↦ psiSeq d m / (m : ℝ)).prod ≤
            (if M.prod = 18 then (18 : ℝ) ^ (d - 1) else 0) +
            (if M.prod = 16 then (16 : ℝ) ^ (d - 1) else 0) + (15 : ℝ) ^ (d - 1) := by
        intro M hM
        have hM' := mem_posCompositionsOfLength_iff.mp hM
        rw [prod_map_psiSeq_div_local hd hM'.2.1]
        by_cases h18 : M.prod = 18
        · simp [h18]
        · by_cases h16 : M.prod = 16
          · simp [h16]
          · simp only [h18, h16, ↓reduceIte, zero_add, add_zero]
            have h15 := prod_le_fifteen_of_mem_posCompositions_eight
              (mem_posCompositions_iff.mpr hM'.2) h18 h16
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h15) (d - 1)
      have hsum_M := (Finset.sum_le_sum hM_le).trans_eq (by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.sum_const,
          nsmul_eq_mul])
      have hfac : (0 : ℝ) ≤ 1 / (k.factorial : ℝ) := by positivity
      calc 1 / (k.factorial : ℝ) * (∑ M ∈ posCompositionsOfLength k 8,
            (M.map fun m : ℕ ↦ psiSeq d m / (m : ℝ)).prod) * (1 : ℝ) ^ k
          = 1 / (k.factorial : ℝ) * ∑ M ∈ posCompositionsOfLength k 8,
              (M.map fun m : ℕ ↦ psiSeq d m / (m : ℝ)).prod := by simp
        _ ≤ 1 / (k.factorial : ℝ) *
              ((#((posCompositionsOfLength k 8).filter fun M ↦ M.prod = 18) : ℝ) *
                  (18 : ℝ) ^ (d - 1) +
                (#((posCompositionsOfLength k 8).filter fun M ↦ M.prod = 16) : ℝ) *
                  (16 : ℝ) ^ (d - 1) +
                (#(posCompositionsOfLength k 8) : ℝ) * (15 : ℝ) ^ (d - 1)) := by gcongr
        _ = _ := by ring
    have hw18 : ∑ k ∈ Finset.Icc 1 8,
        (#((posCompositionsOfLength k 8).filter fun M ↦ M.prod = 18) : ℝ) / (k.factorial : ℝ) =
        1 / 2 := by simpa using congrArg ((↑) : ℚ → ℝ) sum_weighted_card_eight_prod_eighteen
    have hw16 : ∑ k ∈ Finset.Icc 1 8,
        (#((posCompositionsOfLength k 8).filter fun M ↦ M.prod = 16) : ℝ) / (k.factorial : ℝ) =
        25 / 24 := by simpa using congrArg ((↑) : ℚ → ℝ) sum_weighted_card_eight_prod_sixteen
    calc ∑ k ∈ Finset.Icc 1 8, 1 / (k.factorial : ℝ) * (∑ M ∈ posCompositionsOfLength k 8,
          (M.map fun m : ℕ ↦ psiSeq d m / (m : ℝ)).prod) * (1 : ℝ) ^ k
        ≤ ∑ k ∈ Finset.Icc 1 8,
            ((#((posCompositionsOfLength k 8).filter fun M ↦ M.prod = 18) : ℝ) /
                (k.factorial : ℝ) * (18 : ℝ) ^ (d - 1) +
              (#((posCompositionsOfLength k 8).filter fun M ↦ M.prod = 16) : ℝ) /
                (k.factorial : ℝ) * (16 : ℝ) ^ (d - 1) +
              (#(posCompositionsOfLength k 8) : ℝ) / (k.factorial : ℝ) * (15 : ℝ) ^ (d - 1)) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (∑ k ∈ Finset.Icc 1 8,
            (#((posCompositionsOfLength k 8).filter fun M ↦ M.prod = 18) : ℝ) /
              (k.factorial : ℝ)) * (18 : ℝ) ^ (d - 1) +
          (∑ k ∈ Finset.Icc 1 8,
            (#((posCompositionsOfLength k 8).filter fun M ↦ M.prod = 16) : ℝ) /
              (k.factorial : ℝ)) * (16 : ℝ) ^ (d - 1) +
          C1 * (15 : ℝ) ^ (d - 1) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, C1]
      _ = 1 / 2 * (18 : ℝ) ^ (d - 1) + 25 / 24 * (16 : ℝ) ^ (d - 1) +
            C1 * (15 : ℝ) ^ (d - 1) := by rw [hw18, hw16]
  dsimp only [C]; linarith

private lemma sigmaSeq_turan_eight_eventually_neg :
    ∀ᶠ d in Filter.atTop, (turanPoly (sigmaSeq d) 8).eval 1 < 0 := by
  obtain ⟨C, hC_nn, h8_all⟩ := exists_sigmaSeq_eight_const
  let C' : ℝ := (25 / 24) ^ 2 + 37 / 12 * C + C ^ 2
  have hC'_pos : 0 < max C' 1 := lt_of_lt_of_le zero_lt_one (le_max_right C' 1)
  have htend : Filter.Tendsto (fun d : ℕ ↦ (15 / 16 : ℝ) ^ (d - 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun d hd ↦ by omega⟩)
  have hev_small : ∀ᶠ d in Filter.atTop, (15 / 16 : ℝ) ^ (d - 1) < 11 / (24 * max C' 1) :=
    htend.eventually (gt_mem_nhds (by positivity))
  filter_upwards [Filter.eventually_ge_atTop 1, hev_small] with d hd hsmall
  have h7 : 3 / 2 * (12 : ℝ) ^ (d - 1) < (assocPoly (sigmaSeq d) 7).eval 1 := by
    have h := lt_eval_assocPoly_of_mod_three_eq_one memClassD_sigmaSeq hd (by decide : 4 ≤ 7) rfl
      zero_lt_one
    norm_num [Nat.factorial] at h; linarith
  have h9 : 1 / 6 * (27 : ℝ) ^ (d - 1) + (24 : ℝ) ^ (d - 1) ≤
      (assocPoly (sigmaSeq d) 9).eval 1 := by
    have hmono : (assocPoly (psiSeq d) 9).eval 1 ≤ (assocPoly (sigmaSeq d) 9).eval 1 :=
      eval_assocPoly_mono (fun m hm _ ↦ ⟨by rw [psiSeq_apply]; positivity,
        by simpa [psiSeq_apply] using memClassD_sigmaSeq.pow_le hd hm⟩) zero_le_one
    rw [eval_assocPoly_eq_sum_Icc_posCompositionsOfLength (psiSeq d) (by decide : 1 ≤ 9) 1] at hmono
    have h3 : (1 / ((3 : ℕ).factorial : ℝ)) * (∑ M ∈ posCompositionsOfLength 3 9,
        (M.map fun m : ℕ ↦ psiSeq d m / (m : ℝ)).prod) * (1 : ℝ) ^ 3 ≤
        (assocPoly (sigmaSeq d) 9).eval 1 :=
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun M hM ↦ by
          rw [prod_map_psiSeq_div_local hd (mem_posCompositionsOfLength_iff.mp hM).2.1]
          positivity))
        (by positivity)) (by decide : (3 : ℕ) ∈ Finset.Icc 1 9)).trans hmono
    let S9 : Finset (List ℕ) :=
      {[3, 3, 3], [4, 3, 2], [4, 2, 3], [3, 4, 2], [3, 2, 4], [2, 4, 3], [2, 3, 4]}
    have hsub : S9 ⊆ posCompositionsOfLength 3 9 := by
      intro M hM
      simp only [S9, Finset.mem_insert, Finset.mem_singleton] at hM
      rw [mem_posCompositionsOfLength_iff]
      rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hsum9 : (27 : ℝ) ^ (d - 1) + 6 * (24 : ℝ) ^ (d - 1) ≤
        ∑ M ∈ posCompositionsOfLength 3 9, (M.map fun m : ℕ ↦ psiSeq d m / (m : ℝ)).prod := by
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun M hM _ ↦ by
        rw [prod_map_psiSeq_div_local hd (mem_posCompositionsOfLength_iff.mp hM).2.1]; positivity)
      have hev_S9 : ∑ M ∈ S9, (M.map fun m : ℕ ↦ psiSeq d m / (m : ℝ)).prod =
          (27 : ℝ) ^ (d - 1) + 6 * (24 : ℝ) ^ (d - 1) := by
        have hp9 : ∀ M ∈ S9, (M.map fun m : ℕ ↦ psiSeq d m / (m : ℝ)).prod =
            ((M.prod : ℕ) : ℝ) ^ (d - 1) := fun M hM ↦
          prod_map_psiSeq_div_local hd (mem_posCompositionsOfLength_iff.mp (hsub hM)).2.1
        rw [Finset.sum_congr rfl hp9]
        dsimp only [S9]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num; ring
      exact hev_S9.symm.le
    calc 1 / 6 * (27 : ℝ) ^ (d - 1) + (24 : ℝ) ^ (d - 1)
        = 1 / 6 * ((27 : ℝ) ^ (d - 1) + 6 * (24 : ℝ) ^ (d - 1)) := by ring
      _ ≤ 1 / 6 * ∑ M ∈ posCompositionsOfLength 3 9,
            (M.map fun m : ℕ ↦ psiSeq d m / (m : ℝ)).prod := by gcongr
      _ ≤ (assocPoly (sigmaSeq d) 9).eval 1 := by
          rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num, one_pow, mul_one] at h3; exact h3
  have h8 := h8_all d hd
  have h8_nn := eval_assocPoly_classD_nn memClassD_sigmaSeq hd 8 zero_le_one
  have h8_sq : (assocPoly (sigmaSeq d) 8).eval 1 ^ 2 ≤
      1 / 4 * (324 : ℝ) ^ (d - 1) + 25 / 24 * (288 : ℝ) ^ (d - 1) + C' * (270 : ℝ) ^ (d - 1) := by
    have h324 : ((18 : ℝ) ^ (d - 1)) ^ 2 = (324 : ℝ) ^ (d - 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h288 : (18 : ℝ) ^ (d - 1) * (16 : ℝ) ^ (d - 1) = (288 : ℝ) ^ (d - 1) := by
      rw [← mul_pow]; norm_num
    have h270 : (18 : ℝ) ^ (d - 1) * (15 : ℝ) ^ (d - 1) = (270 : ℝ) ^ (d - 1) := by
      rw [← mul_pow]; norm_num
    have h256 : ((16 : ℝ) ^ (d - 1)) ^ 2 ≤ (270 : ℝ) ^ (d - 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have h240 : (16 : ℝ) ^ (d - 1) * (15 : ℝ) ^ (d - 1) ≤ (270 : ℝ) ^ (d - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have h225 : ((15 : ℝ) ^ (d - 1)) ^ 2 ≤ (270 : ℝ) ^ (d - 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have hsq := pow_le_pow_left₀ h8_nn h8 2
    calc (assocPoly (sigmaSeq d) 8).eval 1 ^ 2
        ≤ (1 / 2 * (18 : ℝ) ^ (d - 1) + 25 / 24 * (16 : ℝ) ^ (d - 1) +
            C * (15 : ℝ) ^ (d - 1)) ^ 2 := hsq
      _ = 1 / 4 * ((18 : ℝ) ^ (d - 1)) ^ 2 + 25 / 24 * ((18 : ℝ) ^ (d - 1) * (16 : ℝ) ^ (d - 1)) +
            ((25 / 24) ^ 2 * ((16 : ℝ) ^ (d - 1)) ^ 2 +
              C * ((18 : ℝ) ^ (d - 1) * (15 : ℝ) ^ (d - 1)) +
              25 / 12 * C * ((16 : ℝ) ^ (d - 1) * (15 : ℝ) ^ (d - 1)) +
              C ^ 2 * ((15 : ℝ) ^ (d - 1)) ^ 2) := by
          ring
      _ ≤ 1 / 4 * (324 : ℝ) ^ (d - 1) + 25 / 24 * (288 : ℝ) ^ (d - 1) +
            ((25 / 24) ^ 2 * (270 : ℝ) ^ (d - 1) + C * (270 : ℝ) ^ (d - 1) +
            25 / 12 * C * (270 : ℝ) ^ (d - 1) + C ^ 2 * (270 : ℝ) ^ (d - 1)) := by
          rw [h324, h288, h270]; gcongr
      _ = 1 / 4 * (324 : ℝ) ^ (d - 1) + 25 / 24 * (288 : ℝ) ^ (d - 1) +
            C' * (270 : ℝ) ^ (d - 1) := by
          dsimp only [C']; ring
  have h79 : 1 / 4 * (324 : ℝ) ^ (d - 1) + 3 / 2 * (288 : ℝ) ^ (d - 1) <
      (assocPoly (sigmaSeq d) 7).eval 1 * (assocPoly (sigmaSeq d) 9).eval 1 := by
    have hmul := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 3 / 2 * (12 : ℝ) ^ (d - 1) by positivity)
    have h9_pos : 0 < (assocPoly (sigmaSeq d) 9).eval 1 :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / 6 * (27 : ℝ) ^ (d - 1) + (24 : ℝ) ^ (d - 1)) h9
    have hmul2 := mul_lt_mul_of_pos_right h7 h9_pos
    have hid : 3 / 2 * (12 : ℝ) ^ (d - 1) * (1 / 6 * (27 : ℝ) ^ (d - 1) + (24 : ℝ) ^ (d - 1)) =
        1 / 4 * (324 : ℝ) ^ (d - 1) + 3 / 2 * (288 : ℝ) ^ (d - 1) := by
      have h1227 : (12 : ℝ) ^ (d - 1) * (27 : ℝ) ^ (d - 1) = (324 : ℝ) ^ (d - 1) := by
        rw [← mul_pow]; norm_num
      have h1224 : (12 : ℝ) ^ (d - 1) * (24 : ℝ) ^ (d - 1) = (288 : ℝ) ^ (d - 1) := by
        rw [← mul_pow]; norm_num
      linear_combination 1 / 4 * h1227 + 3 / 2 * h1224
    linarith only [hmul, hmul2, hid]
  have hmain_neg : C' * (270 : ℝ) ^ (d - 1) - 11 / 24 * (288 : ℝ) ^ (d - 1) < 0 := by
    have h270_eq : (270 : ℝ) ^ (d - 1) = (288 : ℝ) ^ (d - 1) * (15 / 16 : ℝ) ^ (d - 1) := by
      rw [← mul_pow]; congr 1; norm_num
    have hC'_le : C' * (15 / 16 : ℝ) ^ (d - 1) < 11 / 24 := by
      have hle : C' * (15 / 16 : ℝ) ^ (d - 1) ≤ max C' 1 * (15 / 16 : ℝ) ^ (d - 1) :=
        mul_le_mul_of_nonneg_right (le_max_left C' 1) (by positivity)
      have hlt : max C' 1 * (15 / 16 : ℝ) ^ (d - 1) < max C' 1 * (11 / (24 * max C' 1)) :=
        mul_lt_mul_of_pos_left hsmall hC'_pos
      have heq : max C' 1 * (11 / (24 * max C' 1)) = 11 / 24 := by field_simp [hC'_pos.ne']
      linarith
    have h288_pos : 0 < (288 : ℝ) ^ (d - 1) := by positivity
    rw [h270_eq]
    nlinarith
  rw [eval_turanPoly_of_one_le (sigmaSeq d) (by decide : 1 ≤ 8)]
  simp only [Nat.reduceSub, Nat.reduceAdd]
  linarith

/-- **Section 1 & [HN22] Theorems 1.2–1.3 (`sigmaSeq` at `x = 1`)**: for every $n \ge 6$,
$\Delta_n^{\sigma_d}(1) \ge 0$ holds for all sufficiently large $d$ if and only if
$n \equiv 0 \pmod{3}$ (including the boundary $n = 8$, where $2 - \frac{12}{8 + 4} = 1$). -/
theorem sigmaSeq_turan_eventually_nonneg_iff_mod_three_eq_zero {n : ℕ} (hn : 6 ≤ n) :
    (∀ᶠ d in Filter.atTop, 0 ≤ (turanPoly (sigmaSeq d) n).eval 1) ↔ n % 3 = 0 := by
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exact turan_eventually_nonneg_iff_mod_three_eq_zero_of_ne_two memClassD_sigmaSeq hn
      (by omega) zero_lt_one
  · exact turan_eventually_nonneg_iff_mod_three_eq_zero_of_ne_two memClassD_sigmaSeq hn
      (by omega) zero_lt_one
  · by_cases hn8 : n = 8
    · subst hn8
      refine ⟨fun hev ↦ ?_, fun h0 ↦ by norm_num at h0⟩
      obtain ⟨d, hnn, hlt⟩ := (hev.and sigmaSeq_turan_eight_eventually_neg).exists
      linarith
    · have hn11 : 11 ≤ n := by omega
      have hx1 : (1 : ℝ) < 2 - 12 / ((n : ℝ) + 4) := by
        have hnR : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn11
        have hpos : (0 : ℝ) < (n : ℝ) + 4 := by positivity
        rw [lt_sub_iff_add_lt, show (1 : ℝ) + 12 / ((n : ℝ) + 4) < 2 ↔ 12 / ((n : ℝ) + 4) < 1 by
          constructor <;> intro h <;> linarith]
        rw [div_lt_one hpos]; linarith
      exact turan_eventually_nonneg_iff_mod_three_eq_zero memClassD_sigmaSeq hn zero_lt_one hx1

/-- Weighted-partition log-concavity form of **Section 1 & [HN22] Theorems 1.2–1.3**: for every
$n \ge 6$, $k \mapsto \mathrm{weightedPartitionCount}(\cdot^{d - 1}, k)$ is eventually
log-concave at $n$ if and only if $n \equiv 0 \pmod{3}$. -/
theorem eventually_isLogConcaveAt_weightedPartitionCount_iff_mod_three_eq_zero
    {n : ℕ} (hn : 6 ≤ n) :
    (∀ᶠ d in Filter.atTop,
      IsLogConcaveAt (Combinatorics.weightedPartitionCount fun k ↦ k ^ (d - 1)) n) ↔
      n % 3 = 0 := by
  have hequiv : (∀ᶠ d in Filter.atTop,
      IsLogConcaveAt (Combinatorics.weightedPartitionCount fun k ↦ k ^ (d - 1)) n) ↔
      (∀ᶠ d in Filter.atTop, 0 ≤ (turanPoly (sigmaSeq d) n).eval 1) := by
    refine Filter.eventually_congr ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    rw [← isLogConcaveAt_natCast_iff (R := ℝ), ← isLogConcaveAt_eval_assocPoly_iff (sigmaSeq d) 1
      (by omega : 1 ≤ n)]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩ <;>
      simpa only [eval_assocPoly_sigmaSeq_at_one hd] using h2
  exact hequiv.trans (sigmaSeq_turan_eventually_nonneg_iff_mod_three_eq_zero hn)

/-- **Theorem 1.1 `x = 0` erratum (universal identity)**: for every double sequence `g` and all
`n d : ℕ`, $\Delta_n^{g_d}(0) = 0 \ge 0$. -/
theorem turanPoly_at_zero_nonneg_all (g : ℕ → ℕ → ℝ) (n d : ℕ) :
    0 ≤ (turanPoly (g d) n).eval 0 := by
  simp

/-- **Theorem 1.1 `x = 0` erratum (concrete counterexample)**: at `g = psiSeq`, `n = 7`
($6 \le 7$, $7 \not\equiv 0 \pmod{3}$, $7 \not\equiv 2 \pmod{3}$), and `x = 0`, we have
$\Delta_7^{\psi_d}(0) \ge 0$ for all `d`. -/
theorem exists_counterexample_turan_at_zero :
    ∃ (g : ℕ → ℕ → ℝ) (n : ℕ) (x : ℝ),
      MemClassD g ∧ 6 ≤ n ∧ n % 3 ≠ 0 ∧ n % 3 ≠ 2 ∧ 0 ≤ x ∧ x < 2 - 12 / ((n : ℝ) + 4) ∧
      (∀ d : ℕ, 0 ≤ (turanPoly (g d) n).eval x) :=
  ⟨psiSeq, 7, 0, memClassD_psiSeq, by decide, by decide, by decide, le_rfl, by norm_num,
    fun d ↦ by simp⟩

/-- **Theorem 1.1 `x = 0` erratum (disproof of the printed `0 ≤ x` statement)**: including `x = 0`
in Theorem 1.1 makes the equivalence false. -/
theorem not_turan_eventually_nonneg_iff_at_zero :
    ¬ (∀ (g : ℕ → ℕ → ℝ), MemClassD g → ∀ n : ℕ, 6 ≤ n → ∀ x : ℝ,
      0 ≤ x → x < 2 - 12 / ((n : ℝ) + 4) →
      ((∀ᶠ d in Filter.atTop, 0 ≤ (turanPoly (g d) n).eval x) ↔ n % 3 = 0)) := by
  intro h
  obtain ⟨g, n, x, hg, hn, hne0, _, hx0, hx_hi, hall⟩ := exists_counterexample_turan_at_zero
  exact hne0 ((h g hg n hn x hx0 hx_hi).mp (Filter.Eventually.of_forall hall))

end Papers.arxiv_2207_09409
