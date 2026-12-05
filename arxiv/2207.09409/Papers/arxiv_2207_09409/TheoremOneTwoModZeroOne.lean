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
public import Papers.arxiv_2207_09409.PropositionBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 1.2 Cases $n \equiv 0 \pmod{3}$ and $n \equiv 1 \pmod{3}$

Unconditional asymptotic Turán inequalities for parts (i) and (ii) of Theorem 1.2 over all
double sequences $g \in \mathbb{D}$ (`MemClassD g`), including the small-$n$ cases $n = 3$ and
$n = 4$, for Bernhard Heim and Markus Neuhauser, *Turán Inequalities for Infinite Product
Generating Functions* (`arXiv:2207.09409`).

## Main declarations

* `Papers.arxiv_2207_09409.theorem1_2_mod_three_eq_zero`:
  for $n \ge 3$ with $n \equiv 0 \pmod{3}$ and $x > 0$, $\Delta_n^{g_d}(x) > 0$ for all
  $d \ge d_0(n, x)$.
* `Papers.arxiv_2207_09409.theorem1_2_mod_three_eq_one`:
  for $n \ge 4$ with $n \equiv 1 \pmod{3}$ and $x > 0$, $\Delta_n^{g_d}(x) < 0$ for all
  $d \ge d_0(n, x)$.

## Source correspondence

* `HN_Turan_19072022.tex` (`arXiv:2207.09409`):
  Section 1 Theorem 1.2(i)–(ii) (`lines 317-345`) and Section 4.2.1–4.2.2 (`lines 673-746`).

## Formalization Notes

See `README.md#formalization-notes`: both parts are proved here unconditionally for all
`MemClassD g` without requiring `HasStrongDomination`.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_09409

open Finset Combinatorics
open scoped BigOperators

private lemma theorem1_2_mod_three_eq_zero_three {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r x : ℝ} (hr0 : 0 < r) (hx : 0 < x)
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    {d : ℕ} (hd : dZeroModZero 3 x r ≤ (d : ℝ)) :
    0 < (turanPoly (g d) 3).eval x := by
  obtain ⟨_, hexp_pow, _⟩ := dZeroModZero_bounds hg hr0 hx hr_bound le_rfl (by simpa using hd)
  have hxr3 : x * r ^ 3 ≤ 4 / 9 := mul_cube_le_four_ninths hg hr0 hx.le hr_bound
  have harg_ge : (9 / 4 : ℝ) ≤ 1 / (x * r ^ 3) := by rw [le_div_iff₀ (by positivity)]; linarith
  simp only [Nat.cast_one, one_div, mul_one] at hexp_pow
  have hd15 : 15 ≤ d := by
    have hsq : (9 / 4 : ℝ) ^ 2 ≤ ((x * r ^ 3)⁻¹) ^ 2 := by
      simpa only [one_div] using pow_le_pow_left₀ (by norm_num) harg_ge 2
    have hlt : 13 < d - 1 := by
      by_contra hle; push Not at hle
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9 / 8) hle,
        show (9 / 8 : ℝ) ^ 13 < (9 / 4 : ℝ) ^ 2 by norm_num]
    omega
  have hlower3 : (3 : ℝ) ^ (d - 1) * x < (assocPoly (g d) 3).eval x := by
    simpa using lt_eval_assocPoly_of_mod_three_eq_zero hg (by omega) le_rfl (by decide) hx
  have hlower_sq : (8 : ℝ) ^ (d - 1) * r⁻¹ ^ 6 < (assocPoly (g d) 3).eval x ^ 2 := by
    have h1 : (8 : ℝ) ^ (d - 1) * ((x * r ^ 3)⁻¹) ^ 2 ≤ (9 : ℝ) ^ (d - 1) :=
      calc (8 : ℝ) ^ (d - 1) * ((x * r ^ 3)⁻¹) ^ 2
          ≤ (8 : ℝ) ^ (d - 1) * (9 / 8 : ℝ) ^ (d - 1) := by gcongr
        _ = (9 : ℝ) ^ (d - 1) := by rw [← mul_pow]; norm_num
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
    have hlhs : (8 : ℝ) ^ (d - 1) * ((x * r ^ 3)⁻¹) ^ 2 * x ^ 2 = (8 : ℝ) ^ (d - 1) * r⁻¹ ^ 6 := by
      rw [inv_pow]; field_simp [hx.ne', hr0.ne']
    have hsq := pow_lt_pow_left₀ hlower3 (by positivity) (by decide : 2 ≠ 0)
    have h39 : ((3 : ℝ) ^ (d - 1) * x) ^ 2 = (9 : ℝ) ^ (d - 1) * x ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm (d - 1) 2, pow_mul]; norm_num
    linarith
  have hp2 := eval_assocPoly_two_le_decomp hg (by omega : 1 ≤ d) hx.le
  have hp4 : (assocPoly (g d) 4).eval x ≤
      (4 : ℝ) ^ (d - 1) * (assocPoly (psiSeq 1) 4).eval x +
        (3 : ℝ) ^ (d - 1) * (assocPoly (g 1) 4).eval x := by
    have h1 := eval_assocPoly_four_le_decomp hg (by omega : 3 ≤ d) hx.le
    have h2 := eval_assocPoly_psiSeq_le_of_mod_three_eq_one (by omega : 1 ≤ d) le_rfl rfl hx.le
    simp only [Nat.sub_self, Nat.zero_div, pow_zero, mul_one] at h2; linarith
  have hid24 : (assocPoly (psiSeq 1) 2).eval x * (assocPoly (psiSeq 1) 4).eval x ≤
      97 / 100 * r⁻¹ ^ 6 := by
    by_cases hx65 : x ≤ 6 / 5
    · exact (psiSeq_one_two_mul_four_le_small hx.le hx65).trans (by
        gcongr; exact (eval_assocPoly_psiSeq_one_le_eval_one hg 6 hx.le).trans (hr_bound 6))
    · have hpsi3_nn := eval_assocPoly_psiSeq_nn 1 3 hx.le
      calc (assocPoly (psiSeq 1) 2).eval x * (assocPoly (psiSeq 1) 4).eval x
          ≤ 97 / 100 * (assocPoly (psiSeq 1) 3).eval x ^ 2 :=
            psiSeq_one_two_mul_four_le_large (by linarith)
        _ ≤ 97 / 100 * (r⁻¹ ^ 3) ^ 2 := by
            gcongr; exact (eval_assocPoly_psiSeq_one_le_eval_one hg 3 hx.le).trans (hr_bound 3)
        _ = 97 / 100 * r⁻¹ ^ 6 := by ring
  have hid2 : (assocPoly (psiSeq 1) 2).eval x ≤ r⁻¹ ^ 2 :=
    (eval_assocPoly_psiSeq_one_le_eval_one hg 2 hx.le).trans (hr_bound 2)
  have hid4 : (assocPoly (psiSeq 1) 4).eval x ≤ r⁻¹ ^ 4 :=
    (eval_assocPoly_psiSeq_one_le_eval_one hg 4 hx.le).trans (hr_bound 4)
  have hid2_nn := eval_assocPoly_psiSeq_nn 1 2 hx.le
  have hid4_nn := eval_assocPoly_psiSeq_nn 1 4 hx.le
  have hg12_nn := eval_assocPoly_classD_nn hg le_rfl 2 hx.le
  have hg14_nn := eval_assocPoly_classD_nn hg le_rfl 4 hx.le
  have h14 : 14 ≤ d - 1 := by omega
  have h34 : (3 / 4 : ℝ) ^ (d - 1) ≤ (3 / 4 : ℝ) ^ 14 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h14
  have h12 : (1 / 2 : ℝ) ^ (d - 1) ≤ (1 / 2 : ℝ) ^ 14 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h14
  have h38 : (3 / 8 : ℝ) ^ (d - 1) ≤ (3 / 8 : ℝ) ^ 14 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h14
  have h24 : (2 : ℝ) ^ (d - 1) * (4 : ℝ) ^ (d - 1) = (8 : ℝ) ^ (d - 1) := by
    rw [← mul_pow]; norm_num
  have h23 : (2 : ℝ) ^ (d - 1) * (3 : ℝ) ^ (d - 1) = (8 : ℝ) ^ (d - 1) * (3 / 4 : ℝ) ^ (d - 1) := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have h14' : (4 : ℝ) ^ (d - 1) = (8 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ (d - 1) := by
    rw [← mul_pow]; norm_num
  have h13 : (3 : ℝ) ^ (d - 1) = (8 : ℝ) ^ (d - 1) * (3 / 8 : ℝ) ^ (d - 1) := by
    rw [← mul_pow]; norm_num
  have hprod_le : (assocPoly (g d) 2).eval x * (assocPoly (g d) 4).eval x ≤
      (8 : ℝ) ^ (d - 1) * (97 / 100 + (3 / 4 : ℝ) ^ 14 + (1 / 2 : ℝ) ^ 14 + (3 / 8 : ℝ) ^ 14) *
        r⁻¹ ^ 6 := by
    have hmul := mul_le_mul hp2 hp4 (eval_assocPoly_classD_nn hg (by omega : 1 ≤ d) 4 hx.le)
      (by positivity)
    have h1 : (2 : ℝ) ^ (d - 1) * (assocPoly (psiSeq 1) 2).eval x *
        ((4 : ℝ) ^ (d - 1) * (assocPoly (psiSeq 1) 4).eval x) ≤
        (8 : ℝ) ^ (d - 1) * (97 / 100 * r⁻¹ ^ 6) := by
      calc _ = (8 : ℝ) ^ (d - 1) *
              ((assocPoly (psiSeq 1) 2).eval x * (assocPoly (psiSeq 1) 4).eval x) := by
              rw [← h24]; ring
        _ ≤ _ := by gcongr
    have h2 : (2 : ℝ) ^ (d - 1) * (assocPoly (psiSeq 1) 2).eval x *
        ((3 : ℝ) ^ (d - 1) * (assocPoly (g 1) 4).eval x) ≤
        (8 : ℝ) ^ (d - 1) * ((3 / 4 : ℝ) ^ 14 * r⁻¹ ^ 6) := by
      calc (2 : ℝ) ^ (d - 1) * (assocPoly (psiSeq 1) 2).eval x *
              ((3 : ℝ) ^ (d - 1) * (assocPoly (g 1) 4).eval x)
          = ((2 : ℝ) ^ (d - 1) * (3 : ℝ) ^ (d - 1)) *
              ((assocPoly (psiSeq 1) 2).eval x * (assocPoly (g 1) 4).eval x) := by ring
        _ = (8 : ℝ) ^ (d - 1) * ((3 / 4 : ℝ) ^ (d - 1) *
              ((assocPoly (psiSeq 1) 2).eval x * (assocPoly (g 1) 4).eval x)) := by
              rw [h23]; ring
        _ ≤ (8 : ℝ) ^ (d - 1) * ((3 / 4 : ℝ) ^ 14 * (r⁻¹ ^ 2 * r⁻¹ ^ 4)) := by
              gcongr; exact hr_bound 4
        _ = _ := by ring
    have h3 : (assocPoly (g 1) 2).eval x * ((4 : ℝ) ^ (d - 1) * (assocPoly (psiSeq 1) 4).eval x) ≤
        (8 : ℝ) ^ (d - 1) * ((1 / 2 : ℝ) ^ 14 * r⁻¹ ^ 6) := by
      calc _ = (8 : ℝ) ^ (d - 1) * ((1 / 2 : ℝ) ^ (d - 1) *
              ((assocPoly (g 1) 2).eval x * (assocPoly (psiSeq 1) 4).eval x)) := by
              rw [h14']; ring
        _ ≤ (8 : ℝ) ^ (d - 1) * ((1 / 2 : ℝ) ^ 14 * (r⁻¹ ^ 2 * r⁻¹ ^ 4)) := by
              gcongr; exact hr_bound 2
        _ = _ := by ring
    have h4 : (assocPoly (g 1) 2).eval x * ((3 : ℝ) ^ (d - 1) * (assocPoly (g 1) 4).eval x) ≤
        (8 : ℝ) ^ (d - 1) * ((3 / 8 : ℝ) ^ 14 * r⁻¹ ^ 6) := by
      calc _ = (8 : ℝ) ^ (d - 1) * ((3 / 8 : ℝ) ^ (d - 1) *
              ((assocPoly (g 1) 2).eval x * (assocPoly (g 1) 4).eval x)) := by
              rw [h13]; ring
        _ ≤ (8 : ℝ) ^ (d - 1) * ((3 / 8 : ℝ) ^ 14 * (r⁻¹ ^ 2 * r⁻¹ ^ 4)) := by
              gcongr
              · exact hr_bound 2
              · exact hr_bound 4
        _ = _ := by ring
    linarith
  have hlt_main : (assocPoly (g d) 2).eval x * (assocPoly (g d) 4).eval x <
      (8 : ℝ) ^ (d - 1) * r⁻¹ ^ 6 := by
    have hc : (97 / 100 + (3 / 4 : ℝ) ^ 14 + (1 / 2 : ℝ) ^ 14 + (3 / 8 : ℝ) ^ 14 : ℝ) < 1 := by
      norm_num
    have h8r : 0 < (8 : ℝ) ^ (d - 1) * r⁻¹ ^ 6 := by positivity
    nlinarith
  rw [eval_turanPoly_of_one_le (g d) (by decide : 1 ≤ 3)]
  simp only [Nat.reduceSub, Nat.reduceAdd]; linarith

/-- **Theorem 1.2(i)** (unconditional for all $g \in \mathbb{D}$): for $n \ge 3$ with
$n \equiv 0 \pmod{3}$, $x > 0$, $0 < r < R$, and $P_k^{g_1}(x) \le r^{-k}$ for all $k$, we have
$\Delta_n^{g_d}(x) > 0$ for all $d \ge d_0(n, x)$. -/
theorem theorem1_2_mod_three_eq_zero {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r : ℝ} (hr0 : 0 < r) (_hrR : ENNReal.ofReal r < (logGenSeries (g 1)).radius)
    {x : ℝ} (hx : 0 < x) (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    {n d : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0) (hd : dZeroModZero n x r ≤ (d : ℝ)) :
    0 < (turanPoly (g d) n).eval x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
  have hm1 : 1 ≤ m := by omega
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · exact theorem1_2_mod_three_eq_zero_three hg hr0 hx hr_bound hd
  obtain ⟨hd2, hexp_d, hlog_m⟩ := dZeroModZero_bounds hg hr0 hx hr_bound hm1 hd
  have hm2_R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
  have hlog8 : 8 * (m : ℝ) * Real.log (9 / 4 * (m : ℝ)) ≤ ((d - 1 : ℕ) : ℝ) := by
    have : 0 ≤ Real.log (9 / 4 * (m : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hpm_le : (assocPoly (g d) (3 * m - 1)).eval x ≤
      4 / 3 * (2 * (3 : ℝ) ^ (m - 1)) ^ (d - 1) * r⁻¹ ^ (3 * m - 1) := by
    have h := eval_assocPoly_le_four_thirds_maxPartProduct hg (by omega : 1 ≤ d)
      (by omega : 2 ≤ 3 * m - 1) (by omega) hm2 hx.le (hr_bound (3 * m - 1)) hlog8
    rw [maxPartProduct_of_mod_three_eq_two (by omega) (by omega),
      show (3 * m - 1 - 2) / 3 = m - 1 by omega] at h
    push_cast at h; exact h
  have hpp_le : (assocPoly (g d) (3 * m + 1)).eval x ≤
      4 / 3 * (4 * (3 : ℝ) ^ (m - 1)) ^ (d - 1) * r⁻¹ ^ (3 * m + 1) := by
    have h := eval_assocPoly_le_four_thirds_maxPartProduct hg (by omega : 1 ≤ d)
      (by omega : 2 ≤ 3 * m + 1) (by omega) hm2 hx.le (hr_bound (3 * m + 1)) hlog8
    rw [maxPartProduct_of_mod_three_eq_one (by omega) (by omega),
      show (3 * m + 1 - 4) / 3 = m - 1 by omega] at h
    push_cast at h; exact h
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hprod_base : (2 * (3 : ℝ) ^ (m - 1)) ^ (d - 1) * (4 * (3 : ℝ) ^ (m - 1)) ^ (d - 1) =
      (8 * (3 : ℝ) ^ (2 * (m - 1))) ^ (d - 1) := by
    rw [← mul_pow]; congr 1
    rw [show 2 * (3 : ℝ) ^ (m - 1) * (4 * (3 : ℝ) ^ (m - 1)) =
      8 * ((3 : ℝ) ^ (m - 1) * (3 : ℝ) ^ (m - 1)) by ring, ← pow_add, two_mul]
  have h89_eq : (8 * (3 : ℝ) ^ (2 * (m - 1))) ^ (d - 1) * (9 / 8 : ℝ) ^ (d - 1) =
      (3 : ℝ) ^ (2 * ((d - 1) * m)) := by
    rw [← mul_pow, show 8 * (3 : ℝ) ^ (2 * (m - 1)) * (9 / 8 : ℝ) =
      (3 : ℝ) ^ 2 * (3 : ℝ) ^ (2 * (m - 1)) by ring, ← pow_add,
      show 2 + 2 * (m - 1) = 2 * m by omega, ← pow_mul]
    congr 1; ring
  have hxr_eq : r⁻¹ ^ (3 * m - 1) * r⁻¹ ^ (3 * m + 1) =
      ((m : ℝ) / (x * r ^ 3)) ^ (2 * m) * x ^ (2 * m) / (m : ℝ) ^ (2 * m) := by
    rw [← pow_add, show 3 * m - 1 + (3 * m + 1) = 6 * m by omega, inv_pow, div_pow, mul_pow,
      ← pow_mul r 3 (2 * m), show 3 * (2 * m) = 6 * m by ring]
    field_simp [hx.ne', hr0.ne', hm_pos.ne']
  have hupper_prod : (assocPoly (g d) (3 * m - 1)).eval x * (assocPoly (g d) (3 * m + 1)).eval x ≤
      16 / 9 * (3 : ℝ) ^ (2 * ((d - 1) * m)) * x ^ (2 * m) / (m : ℝ) ^ (2 * m) :=
    calc (assocPoly (g d) (3 * m - 1)).eval x * (assocPoly (g d) (3 * m + 1)).eval x
        ≤ (4 / 3 * (2 * (3 : ℝ) ^ (m - 1)) ^ (d - 1) * r⁻¹ ^ (3 * m - 1)) *
            (4 / 3 * (4 * (3 : ℝ) ^ (m - 1)) ^ (d - 1) * r⁻¹ ^ (3 * m + 1)) :=
          mul_le_mul hpm_le hpp_le (eval_assocPoly_classD_nn hg (by omega : 1 ≤ d) _ hx.le)
            (by positivity)
      _ = 16 / 9 * ((8 * (3 : ℝ) ^ (2 * (m - 1))) ^ (d - 1) *
            (r⁻¹ ^ (3 * m - 1) * r⁻¹ ^ (3 * m + 1))) := by rw [← hprod_base]; ring
      _ = 16 / 9 * ((8 * (3 : ℝ) ^ (2 * (m - 1))) ^ (d - 1) * ((m : ℝ) / (x * r ^ 3)) ^ (2 * m)) *
            x ^ (2 * m) / (m : ℝ) ^ (2 * m) := by rw [hxr_eq]; ring
      _ ≤ 16 / 9 * ((8 * (3 : ℝ) ^ (2 * (m - 1))) ^ (d - 1) * (9 / 8 : ℝ) ^ (d - 1)) *
            x ^ (2 * m) / (m : ℝ) ^ (2 * m) := by gcongr
      _ = 16 / 9 * (3 : ℝ) ^ (2 * ((d - 1) * m)) * x ^ (2 * m) / (m : ℝ) ^ (2 * m) := by
          rw [h89_eq]
  have hfac_bnd : 4 * (m.factorial : ℝ) ^ 2 ≤ (m : ℝ) ^ (2 * m) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) (factorial_le_half_pow_of_two_le hm2) 2
    rw [div_pow, ← pow_mul, mul_comm m 2] at hsq; linarith
  have hlower_mid : (3 : ℝ) ^ ((d - 1) * m) / (m.factorial : ℝ) * x ^ m <
      (assocPoly (g d) (3 * m)).eval x := by
    simpa [Nat.mul_div_right m (by decide : 0 < 3)] using
      lt_eval_assocPoly_of_mod_three_eq_zero hg (by omega : 1 ≤ d) hn hmod hx
  have hlower_sq : (3 : ℝ) ^ (2 * ((d - 1) * m)) * x ^ (2 * m) / (m.factorial : ℝ) ^ 2 <
      (assocPoly (g d) (3 * m)).eval x ^ 2 := by
    have hsq := pow_lt_pow_left₀ hlower_mid (by positivity) (by decide : 2 ≠ 0)
    have hpow : ((3 : ℝ) ^ ((d - 1) * m) / (m.factorial : ℝ) * x ^ m) ^ 2 =
        (3 : ℝ) ^ (2 * ((d - 1) * m)) * x ^ (2 * m) / (m.factorial : ℝ) ^ 2 := by
      rw [mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm ((d - 1) * m) 2, mul_comm m 2]; ring
    linarith
  have hcmp : 16 / 9 * (3 : ℝ) ^ (2 * ((d - 1) * m)) * x ^ (2 * m) / (m : ℝ) ^ (2 * m) <
      (3 : ℝ) ^ (2 * ((d - 1) * m)) * x ^ (2 * m) / (m.factorial : ℝ) ^ 2 := by
    have hdiv_lt : 16 / 9 / (m : ℝ) ^ (2 * m) < 1 / (m.factorial : ℝ) ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [show (0 : ℝ) < (m.factorial : ℝ) ^ 2 by positivity]
    have h := mul_lt_mul_of_pos_left hdiv_lt
      (by positivity : 0 < (3 : ℝ) ^ (2 * ((d - 1) * m)) * x ^ (2 * m))
    linarith [show (3 : ℝ) ^ (2 * ((d - 1) * m)) * x ^ (2 * m) * (16 / 9 / (m : ℝ) ^ (2 * m)) =
        16 / 9 * (3 : ℝ) ^ (2 * ((d - 1) * m)) * x ^ (2 * m) / (m : ℝ) ^ (2 * m) by ring,
      show (3 : ℝ) ^ (2 * ((d - 1) * m)) * x ^ (2 * m) * (1 / (m.factorial : ℝ) ^ 2) =
        (3 : ℝ) ^ (2 * ((d - 1) * m)) * x ^ (2 * m) / (m.factorial : ℝ) ^ 2 by ring]
  rw [eval_turanPoly_of_one_le (g d) (by omega : 1 ≤ 3 * m)]; linarith

private lemma theorem1_2_mod_three_eq_one_four {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < (logGenSeries (g 1)).radius)
    {x : ℝ} (hx : 0 < x) (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    {d : ℕ} (hd : dZeroModOne 4 x r ≤ (d : ℝ)) :
    (turanPoly (g d) 4).eval x < 0 := by
  obtain ⟨hr1, _⟩ := radius_lt_one_and_mul_le_one hg hr0 hrR hr_bound
  have hxr3 : x * r ^ 3 ≤ 4 / 9 := mul_cube_le_four_ninths hg hr0 hx.le hr_bound
  obtain ⟨_, hexp_pow, _, _⟩ := dZeroModOne_bounds hg hr0 hx hr_bound le_rfl (by simpa using hd)
  simp only [Nat.cast_one, Nat.reduceMul, Nat.reduceAdd] at hexp_pow
  have harg_ge : (9 / 4 : ℝ) ≤ 1 / (x * r ^ 3) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hd20 : 20 ≤ d := by
    have hpow : (9 / 4 : ℝ) ^ 8 ≤ (9 / 8 : ℝ) ^ (3 * (d - 1)) :=
      (pow_le_pow_left₀ (by norm_num) harg_ge 8).trans hexp_pow
    have hlt : 55 < 3 * (d - 1) := by
      by_contra hle; push Not at hle
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9 / 8) hle,
        show (9 / 8 : ℝ) ^ 55 < (9 / 4 : ℝ) ^ 8 by norm_num]
    omega
  have hlo3 : (3 : ℝ) ^ (d - 1) * x < (assocPoly (g d) 3).eval x := by
    simpa using lt_eval_assocPoly_of_mod_three_eq_zero hg (by omega : 1 ≤ d) (n := 3) (by decide)
      rfl hx
  have hlo5 : (6 : ℝ) ^ (d - 1) * x ^ 2 < (assocPoly (g d) 5).eval x := by
    have h := lt_eval_assocPoly_of_mod_three_eq_two hg (by omega : 1 ≤ d) (n := 5) (by decide)
      rfl hx
    norm_num at h; exact h
  have hlo_prod : (4 : ℝ) ^ (2 * (d - 1)) * ((9 / 8 : ℝ) ^ (d - 1) * x ^ 3) <
      (assocPoly (g d) 3).eval x * (assocPoly (g d) 5).eval x := by
    have hmul := mul_lt_mul'' hlo3 hlo5 (by positivity) (by positivity)
    have h416 : (4 : ℝ) ^ (2 * (d - 1)) = (16 : ℝ) ^ (d - 1) := by rw [pow_mul]; norm_num
    have h36 : (3 : ℝ) ^ (d - 1) * (6 : ℝ) ^ (d - 1) =
        (16 : ℝ) ^ (d - 1) * (9 / 8 : ℝ) ^ (d - 1) := by rw [← mul_pow, ← mul_pow]; norm_num
    have hlhs : ((3 : ℝ) ^ (d - 1) * x) * ((6 : ℝ) ^ (d - 1) * x ^ 2) =
        (4 : ℝ) ^ (2 * (d - 1)) * ((9 / 8 : ℝ) ^ (d - 1) * x ^ 3) := by
      calc ((3 : ℝ) ^ (d - 1) * x) * ((6 : ℝ) ^ (d - 1) * x ^ 2)
          = ((3 : ℝ) ^ (d - 1) * (6 : ℝ) ^ (d - 1)) * x ^ 3 := by ring
        _ = ((16 : ℝ) ^ (d - 1) * (9 / 8 : ℝ) ^ (d - 1)) * x ^ 3 := by rw [h36]
        _ = (4 : ℝ) ^ (2 * (d - 1)) * ((9 / 8 : ℝ) ^ (d - 1) * x ^ 3) := by rw [h416]; ring
    linarith
  have hp4_decomp : (assocPoly (g d) 4).eval x ≤
      (assocPoly (psiSeq d) 4).eval x + (4 : ℝ) ^ (d - 1) * (3 / 4 : ℝ) ^ (d - 1) * r⁻¹ ^ 4 := by
    have h1 := eval_assocPoly_four_le_decomp hg (by omega : 3 ≤ d) hx.le
    have h34 : (3 : ℝ) ^ (d - 1) = (4 : ℝ) ^ (d - 1) * (3 / 4 : ℝ) ^ (d - 1) := by
      rw [← mul_pow]; norm_num
    have h2 := mul_le_mul_of_nonneg_left (hr_bound 4) (show 0 ≤ (3 : ℝ) ^ (d - 1) by positivity)
    rw [h34] at h1 h2; linarith
  have h34_pow : (3 / 4 : ℝ) ^ (d - 1) ≤ 5 / 1000 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 19 ≤ d - 1)).trans (by norm_num)
  have hp4_sq : (assocPoly (g d) 4).eval x ^ 2 <
      (4 : ℝ) ^ (2 * (d - 1)) * ((9 / 8 : ℝ) ^ (d - 1) * x ^ 3) := by
    have hN_cube : x * r⁻¹ ^ 24 ≤ ((9 / 8 : ℝ) ^ (d - 1) * x ^ 3) ^ 3 := by
      have h1 : 1 ≤ (9 / 8 : ℝ) ^ (3 * (d - 1)) * (x * r ^ 3) ^ 8 := by
        rw [div_pow, one_pow] at hexp_pow
        exact (div_le_iff₀ (by positivity)).mp hexp_pow |>.trans_eq (by ring)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ x * r⁻¹ ^ 24 by positivity)
      have hid : x * r⁻¹ ^ 24 * ((9 / 8 : ℝ) ^ (3 * (d - 1)) * (x * r ^ 3) ^ 8) =
          ((9 / 8 : ℝ) ^ (d - 1) * x ^ 3) ^ 3 := by
        rw [inv_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (d - 1) 3]
        field_simp [hx.ne', hr0.ne']
      linarith
    by_cases hx1 : 1 ≤ x
    · have hp4_psi : (assocPoly (psiSeq d) 4).eval x ≤
          (4 : ℝ) ^ (d - 1) * (assocPoly (psiSeq 1) 4).eval x := by
        simpa using eval_assocPoly_psiSeq_le_of_mod_three_eq_one (by omega : 1 ≤ d) le_rfl rfl hx.le
      have hp4_6 : (assocPoly (g d) 4).eval x ^ 6 < (4 : ℝ) ^ (6 * (d - 1)) * (x * r⁻¹ ^ 24) := by
        have hlt_c : ∃ c : ℝ, 0 ≤ c ∧ c ^ 6 < x ∧
            (assocPoly (g d) 4).eval x ≤ (4 : ℝ) ^ (d - 1) * (c * r⁻¹ ^ 4) := by
          by_cases hx21 : x ≤ 21 / 20
          · refine ⟨985 / 1000, by norm_num,
              by linarith [show (985 / 1000 : ℝ) ^ 6 < 1 by norm_num], ?_⟩
            have hp6 : (assocPoly (psiSeq 1) 6).eval x ≤ r⁻¹ ^ 6 :=
              (eval_assocPoly_psiSeq_one_le_eval_one hg 6 hx.le).trans (hr_bound 6)
            have hid4_cube : (assocPoly (psiSeq 1) 4).eval x ^ 3 ≤ (98 / 100 * r⁻¹ ^ 4) ^ 3 :=
              calc (assocPoly (psiSeq 1) 4).eval x ^ 3
                  ≤ (98 / 100 : ℝ) ^ 3 * (assocPoly (psiSeq 1) 6).eval x ^ 2 :=
                    psiSeq_one_four_cube_le hx1 hx21
                _ ≤ (98 / 100 : ℝ) ^ 3 * (r⁻¹ ^ 6) ^ 2 := by
                    have := eval_assocPoly_psiSeq_nn 1 6 hx.le; gcongr
                _ = (98 / 100 * r⁻¹ ^ 4) ^ 3 := by ring
            have hid4_le : (assocPoly (psiSeq 1) 4).eval x ≤ 98 / 100 * r⁻¹ ^ 4 :=
              (pow_le_pow_iff_left₀ (eval_assocPoly_psiSeq_nn 1 4 hx.le) (by positivity)
                (by decide : 3 ≠ 0)).mp hid4_cube
            calc (assocPoly (g d) 4).eval x
                ≤ (assocPoly (psiSeq d) 4).eval x +
                    (4 : ℝ) ^ (d - 1) * (3 / 4 : ℝ) ^ (d - 1) * r⁻¹ ^ 4 := hp4_decomp
              _ ≤ (4 : ℝ) ^ (d - 1) * (assocPoly (psiSeq 1) 4).eval x +
                    (4 : ℝ) ^ (d - 1) * (5 / 1000) * r⁻¹ ^ 4 := by gcongr
              _ ≤ (4 : ℝ) ^ (d - 1) * (98 / 100 * r⁻¹ ^ 4) +
                    (4 : ℝ) ^ (d - 1) * (5 / 1000) * r⁻¹ ^ 4 := by gcongr
              _ = (4 : ℝ) ^ (d - 1) * (985 / 1000 * r⁻¹ ^ 4) := by ring
          · refine ⟨1005 / 1000, by norm_num,
              by linarith [show (1005 / 1000 : ℝ) ^ 6 < 21 / 20 by norm_num], ?_⟩
            have hid4_le : (assocPoly (psiSeq 1) 4).eval x ≤ r⁻¹ ^ 4 :=
              (eval_assocPoly_psiSeq_one_le_eval_one hg 4 hx.le).trans (hr_bound 4)
            calc (assocPoly (g d) 4).eval x
                ≤ (assocPoly (psiSeq d) 4).eval x +
                    (4 : ℝ) ^ (d - 1) * (3 / 4 : ℝ) ^ (d - 1) * r⁻¹ ^ 4 := hp4_decomp
              _ ≤ (4 : ℝ) ^ (d - 1) * r⁻¹ ^ 4 + (4 : ℝ) ^ (d - 1) * (5 / 1000) * r⁻¹ ^ 4 := by
                  gcongr; exact hp4_psi.trans (mul_le_mul_of_nonneg_left hid4_le (by positivity))
              _ = (4 : ℝ) ^ (d - 1) * (1005 / 1000 * r⁻¹ ^ 4) := by ring
        obtain ⟨c, hc0, hcx, hp4_bnd⟩ := hlt_c
        calc (assocPoly (g d) 4).eval x ^ 6
            ≤ ((4 : ℝ) ^ (d - 1) * (c * r⁻¹ ^ 4)) ^ 6 :=
              pow_le_pow_left₀ (eval_assocPoly_classD_nn hg (by omega : 1 ≤ d) 4 hx.le) hp4_bnd 6
          _ = (4 : ℝ) ^ (6 * (d - 1)) * r⁻¹ ^ 24 * c ^ 6 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (d - 1) 6]; ring
          _ < (4 : ℝ) ^ (6 * (d - 1)) * r⁻¹ ^ 24 * x :=
              mul_lt_mul_of_pos_left hcx (by positivity)
          _ = (4 : ℝ) ^ (6 * (d - 1)) * (x * r⁻¹ ^ 24) := by ring
      have hp4_cube : ((assocPoly (g d) 4).eval x ^ 2) ^ 3 <
          ((4 : ℝ) ^ (2 * (d - 1)) * ((9 / 8 : ℝ) ^ (d - 1) * x ^ 3)) ^ 3 :=
        calc ((assocPoly (g d) 4).eval x ^ 2) ^ 3 = (assocPoly (g d) 4).eval x ^ 6 := by ring
          _ < (4 : ℝ) ^ (6 * (d - 1)) * (x * r⁻¹ ^ 24) := hp4_6
          _ ≤ (4 : ℝ) ^ (6 * (d - 1)) * ((9 / 8 : ℝ) ^ (d - 1) * x ^ 3) ^ 3 := by gcongr
          _ = ((4 : ℝ) ^ (2 * (d - 1)) * ((9 / 8 : ℝ) ^ (d - 1) * x ^ 3)) ^ 3 := by
              have h4 : (4 : ℝ) ^ (6 * (d - 1)) = ((4 : ℝ) ^ (2 * (d - 1))) ^ 3 := by
                rw [← pow_mul]; congr 1; ring
              rw [h4, ← mul_pow]
      exact (pow_lt_pow_iff_left₀ (sq_nonneg _) (by positivity) (by decide : 3 ≠ 0)).mp hp4_cube
    · push Not at hx1
      let N : ℝ := (9 / 8 : ℝ) ^ (d - 1) * x ^ 3
      let A : ℝ := 151 / 100 * x
      let B : ℝ := (3 / 4 : ℝ) ^ (d - 1) * r⁻¹ ^ 4
      have hA_sq : A ^ 2 ≤ 16 / 25 * N := by
        have hr_pow : r⁻¹ ^ 15 ≤ r⁻¹ ^ 24 :=
          pow_le_pow_right₀ (one_le_inv₀ hr0 |>.mpr hr1.le) (by decide : 15 ≤ 24)
        have hA6 : (A ^ 2) ^ 3 ≤ (16 / 25 * N) ^ 3 :=
          calc (A ^ 2) ^ 3 = (151 / 100 : ℝ) ^ 6 * (x * r ^ 3) ^ 5 * (x * r⁻¹ ^ 15) := by
                dsimp only [A]; rw [inv_pow]; field_simp [hr0.ne']
            _ ≤ (151 / 100 : ℝ) ^ 6 * (4 / 9 : ℝ) ^ 5 * (x * r⁻¹ ^ 24) := by gcongr
            _ ≤ (4 / 5 : ℝ) ^ 6 * N ^ 3 := mul_le_mul (by norm_num) hN_cube (by positivity)
                (by positivity)
            _ = (16 / 25 * N) ^ 3 := by ring
        exact (pow_le_pow_iff_left₀ (sq_nonneg A) (by positivity) (by decide : 3 ≠ 0)).mp hA6
      have hB_sq : B ^ 2 ≤ 1 / 100 * N := by
        have hN_pow8 : r⁻¹ ^ 72 ≤ (9 / 8 : ℝ) ^ (d - 1) * N ^ 8 := by
          have h1 : r⁻¹ ^ 72 = ((x * r ^ 3)⁻¹ ^ 8) ^ 3 * x ^ 24 := by
            rw [inv_pow]; field_simp [hx.ne', hr0.ne']
          have h2 : ((x * r ^ 3)⁻¹ ^ 8) ^ 3 ≤ (9 / 8 : ℝ) ^ (9 * (d - 1)) := by
            rw [show 9 * (d - 1) = 3 * (d - 1) * 3 by ring, pow_mul _ (3 * (d - 1)) 3]
            exact pow_le_pow_left₀ (by positivity) (by simpa only [one_div] using hexp_pow) 3
          calc r⁻¹ ^ 72 = ((x * r ^ 3)⁻¹ ^ 8) ^ 3 * x ^ 24 := h1
            _ ≤ (9 / 8 : ℝ) ^ (9 * (d - 1)) * x ^ 24 := by gcongr
            _ = (9 / 8 : ℝ) ^ (d - 1) * N ^ 8 := by
                dsimp only [N]
                rw [mul_pow, ← pow_mul (9 / 8 : ℝ), ← pow_mul x 3 8,
                  show 9 * (d - 1) = (d - 1) + (d - 1) * 8 by ring, pow_add]; ring
        have hr_pow : r⁻¹ ^ 64 ≤ r⁻¹ ^ 72 :=
          pow_le_pow_right₀ (one_le_inv₀ hr0 |>.mpr hr1.le) (by decide : 64 ≤ 72)
        have h50 : ((3 / 4 : ℝ) ^ 16 * (9 / 8 : ℝ)) ^ (d - 1) ≤ (1 / 100 : ℝ) ^ 8 :=
          (pow_le_pow_left₀ (by positivity) (by norm_num : (3 / 4 : ℝ) ^ 16 * (9 / 8 : ℝ) ≤ 1 / 80)
            (d - 1)).trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (by omega : 10 ≤ d - 1)).trans (by norm_num))
        have hB8_eq : (B ^ 2) ^ 8 = (3 / 4 : ℝ) ^ (16 * (d - 1)) * r⁻¹ ^ 64 := by
          dsimp only [B]
          rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
            show (d - 1) * (2 * 8) = 16 * (d - 1) by ring]
        have h34_eq : (3 / 4 : ℝ) ^ (16 * (d - 1)) * ((9 / 8 : ℝ) ^ (d - 1) * N ^ 8) =
            ((3 / 4 : ℝ) ^ 16 * (9 / 8 : ℝ)) ^ (d - 1) * N ^ 8 := by
          rw [← mul_assoc, pow_mul (3 / 4 : ℝ) 16 (d - 1),
            ← mul_pow ((3 / 4 : ℝ) ^ 16) (9 / 8 : ℝ) (d - 1)]
        have hB8 : (B ^ 2) ^ 8 ≤ (1 / 100 * N) ^ 8 :=
          calc (B ^ 2) ^ 8 = (3 / 4 : ℝ) ^ (16 * (d - 1)) * r⁻¹ ^ 64 := hB8_eq
            _ ≤ (3 / 4 : ℝ) ^ (16 * (d - 1)) * ((9 / 8 : ℝ) ^ (d - 1) * N ^ 8) := by
                gcongr; exact hr_pow.trans hN_pow8
            _ = ((3 / 4 : ℝ) ^ 16 * (9 / 8 : ℝ)) ^ (d - 1) * N ^ 8 := h34_eq
            _ ≤ (1 / 100 : ℝ) ^ 8 * N ^ 8 := by gcongr
            _ = (1 / 100 * N) ^ 8 := (mul_pow _ _ 8).symm
        exact (pow_le_pow_iff_left₀ (sq_nonneg B) (by positivity) (by decide : 8 ≠ 0)).mp hB8
      have hp4_ab : (assocPoly (g d) 4).eval x ≤ (4 : ℝ) ^ (d - 1) * (A + B) := by
        have hpsi := eval_assocPoly_four_psiSeq_small_x hd20 hx hx1.le
        dsimp only [A, B]; linarith
      have hab_sq : (A + B) ^ 2 < N := by
        have hN_pos : 0 < N := by positivity
        have hsep : (A + B) ^ 2 ≤ 6 / 5 * A ^ 2 + 6 * B ^ 2 := by nlinarith [sq_nonneg (A - 5 * B)]
        linarith
      have hp4_sq_ab : (assocPoly (g d) 4).eval x ^ 2 ≤ (4 : ℝ) ^ (2 * (d - 1)) * (A + B) ^ 2 := by
        have h := pow_le_pow_left₀ (eval_assocPoly_classD_nn hg (by omega : 1 ≤ d) 4 hx.le) hp4_ab 2
        rwa [mul_pow, ← pow_mul, mul_comm (d - 1) 2] at h
      linarith [mul_lt_mul_of_pos_left hab_sq (by positivity : 0 < (4 : ℝ) ^ (2 * (d - 1)))]
  rw [eval_turanPoly_of_one_le (g d) (by decide : 1 ≤ 4)]
  simp only [Nat.reduceSub, Nat.reduceAdd]; linarith

private lemma theorem1_2_mod_three_eq_one_ge_case {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r x : ℝ} (hr0 : 0 < r) (hx : 0 < x) (hx125 : 1 / 125 ≤ x)
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    {d m : ℕ} (hd2 : 2 ≤ d) (hm2 : 2 ≤ m)
    (hlog_m : 16 / 3 * ((3 * m + 1 : ℕ) : ℝ) * Real.log (9 / 4 * (m : ℝ)) ≤
      ((d - 1 : ℕ) : ℝ))
    (hfac6_le : (m.factorial : ℝ) ^ 6 ≤ (m : ℝ) ^ (6 * m) / 64)
    {M : ℝ} (hM_pos : 0 < M) (hmax : (maxPartProduct (3 * m + 1) : ℝ) ^ (d - 1) = M) :
    (assocPoly (g d) (3 * m + 1)).eval x ^ 6 * (m.factorial : ℝ) ^ 6 <
      M ^ 6 * (m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hlogA : ((3 * m + 1 : ℕ) : ℝ) * (2 * Real.log ((9 / 4 * (m : ℝ)) ^ ((5 : ℝ) / 2))) ≤
      (d : ℝ) - 1 := by
    have hnn : 0 ≤ Real.log (9 / 4 * (m : ℝ)) := Real.log_nonneg (by linarith)
    have hpred : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [Real.log_rpow (by positivity), ← hpred]
    calc ((3 * m + 1 : ℕ) : ℝ) * (2 * ((5 : ℝ) / 2 * Real.log (9 / 4 * (m : ℝ))))
        = 5 * ((3 * m + 1 : ℕ) : ℝ) * Real.log (9 / 4 * (m : ℝ)) := by ring
      _ ≤ 16 / 3 * ((3 * m + 1 : ℕ) : ℝ) * Real.log (9 / 4 * (m : ℝ)) := by
          nlinarith [mul_nonneg (show 0 ≤ ((3 * m + 1 : ℕ) : ℝ) by positivity) hnn]
      _ ≤ ((d - 1 : ℕ) : ℝ) := hlog_m
  have hA_sq : ((9 / 4 * (m : ℝ)) ^ ((5 : ℝ) / 2)) ^ 2 = (9 / 4 * (m : ℝ)) ^ 5 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
  have hE : ((3 * m + 1 : ℕ) : ℝ) / 2 / ((9 / 4 * (m : ℝ)) ^ ((5 : ℝ) / 2)) ^ 2 ≤ 1 / 400 := by
    rw [hA_sq]
    have hn_le : ((3 * m + 1 : ℕ) : ℝ) ≤ 7 / 2 * (m : ℝ) := by push_cast; linarith
    have hm4 : (16 : ℝ) ≤ (m : ℝ) ^ 4 :=
      (by norm_num : (16 : ℝ) = 2 ^ 4).symm ▸ pow_le_pow_left₀ (by norm_num) hm_ge2 4
    calc ((3 * m + 1 : ℕ) : ℝ) / 2 / (9 / 4 * (m : ℝ)) ^ 5
        ≤ (7 / 2 * (m : ℝ)) / 2 / ((9 / 4 : ℝ) ^ 5 * (m : ℝ) ^ 5) := by rw [mul_pow]; gcongr
      _ = 7 / (4 * (9 / 4 : ℝ) ^ 5 * (m : ℝ) ^ 4) := by field_simp; ring
      _ ≤ 7 / (4 * (9 / 4 : ℝ) ^ 5 * 16) := by gcongr
      _ ≤ 1 / 400 := by norm_num
  have hexp400 : Real.exp (1 / 400 : ℝ) ≤ 101 / 100 := by
    have h := Real.add_one_le_exp (-(1 / 400 : ℝ))
    rw [Real.exp_neg] at h
    have h1 : Real.exp (1 / 400 : ℝ) ≤ (1 - (1 / 400 : ℝ))⁻¹ :=
      (le_inv_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
    exact h1.trans (by norm_num)
  have hfac := (((one_add_pred_div_pow_half_le_exp (by omega : 1 ≤ d) (by omega : 2 ≤ 3 * m + 1)
    (by positivity) hlogA).2).trans (Real.exp_le_exp.mpr hE)).trans hexp400
  have hp_le : (assocPoly (g d) (3 * m + 1)).eval x ≤ 101 / 100 * M * r⁻¹ ^ (3 * m + 1) := by
    have h1 := eval_assocPoly_le_one_add_pow_half_mul_maxPartProduct hg (by omega : 1 ≤ d)
      (by omega : 1 ≤ 3 * m + 1) hx.le
    rw [hmax] at h1
    have hg1_nn := eval_assocPoly_classD_nn hg le_rfl (3 * m + 1) hx.le
    have hM_nn : 0 ≤ M := by rw [← hmax]; positivity
    calc (assocPoly (g d) (3 * m + 1)).eval x ≤ _ := h1
      _ ≤ 101 / 100 * M * (assocPoly (g 1) (3 * m + 1)).eval x := by gcongr
      _ ≤ 101 / 100 * M * r⁻¹ ^ (3 * m + 1) := by gcongr; exact hr_bound (3 * m + 1)
  have hm2_le : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hnum : (101 / 100 : ℝ) ^ 6 * ((m : ℝ) ^ (6 * m) / 64) <
      (m : ℝ) ^ (2 * (3 * m + 1)) * x :=
    calc (101 / 100 : ℝ) ^ 6 * ((m : ℝ) ^ (6 * m) / 64)
        = (m : ℝ) ^ (6 * m) * ((101 / 100 : ℝ) ^ 6 / 64) := by ring
      _ < (m : ℝ) ^ (6 * m) * (4 * (1 / 125 : ℝ)) :=
          mul_lt_mul_of_pos_left (by norm_num) (by positivity)
      _ ≤ (m : ℝ) ^ (6 * m) * ((m : ℝ) ^ 2 * x) := by gcongr
      _ = (m : ℝ) ^ (2 * (3 * m + 1)) * x := by
          rw [show 2 * (3 * m + 1) = 6 * m + 2 by ring, pow_add]; ring
  have hp6 := pow_le_pow_left₀
    (eval_assocPoly_classD_nn hg (by omega : 1 ≤ d) (3 * m + 1) hx.le) hp_le 6
  calc (assocPoly (g d) (3 * m + 1)).eval x ^ 6 * (m.factorial : ℝ) ^ 6
      ≤ (101 / 100 * M * r⁻¹ ^ (3 * m + 1)) ^ 6 * ((m : ℝ) ^ (6 * m) / 64) :=
        mul_le_mul hp6 hfac6_le (by positivity) (by positivity)
    _ = M ^ 6 * r⁻¹ ^ (6 * (3 * m + 1)) * ((101 / 100 : ℝ) ^ 6 * ((m : ℝ) ^ (6 * m) / 64)) := by
        rw [mul_pow, mul_pow, ← pow_mul r⁻¹ (3 * m + 1) 6, mul_comm (3 * m + 1) 6]; ring
    _ < M ^ 6 * r⁻¹ ^ (6 * (3 * m + 1)) * ((m : ℝ) ^ (2 * (3 * m + 1)) * x) :=
        mul_lt_mul_of_pos_left hnum (by positivity)
    _ = M ^ 6 * (m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1)) := by ring

private lemma theorem1_2_mod_three_eq_one_lt_case {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : 0 < x) (hx125 : x < 1 / 125)
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    {d m : ℕ} (hd2 : 2 ≤ d) (hm2 : 2 ≤ m)
    (hlog_xr : 16 / 3 * ((3 * m + 1 : ℕ) : ℝ) * Real.log ((m : ℝ) / (x * r ^ 3)) ≤
      ((d - 1 : ℕ) : ℝ))
    (hfac6_le : (m.factorial : ℝ) ^ 6 ≤ (m : ℝ) ^ (6 * m) / 64)
    {M : ℝ} (hM_pos : 0 < M) (hmax : (maxPartProduct (3 * m + 1) : ℝ) ^ (d - 1) = M) :
    (assocPoly (g d) (3 * m + 1)).eval x ^ 6 * (m.factorial : ℝ) ^ 6 <
      M ^ 6 * (m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1)) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hmx_gt : 125 < (m : ℝ) / x := by rw [lt_div_iff₀ hx]; nlinarith
  have hmx_le : (m : ℝ) / x ≤ (m : ℝ) / (x * r ^ 3) :=
    calc (m : ℝ) / x = (m : ℝ) / (x * 1) := by ring
      _ ≤ (m : ℝ) / (x * r ^ 3) := by gcongr; exact pow_le_one₀ hr0.le hr1.le
  have hlogA : ((3 * m + 1 : ℕ) : ℝ) * (2 * Real.log (((m : ℝ) / x) ^ ((5 : ℝ) / 2))) ≤
      (d : ℝ) - 1 := by
    have hnn : 0 ≤ Real.log ((m : ℝ) / x) := Real.log_nonneg (by linarith)
    have hn_pos : (0 : ℝ) ≤ ((3 * m + 1 : ℕ) : ℝ) := by positivity
    have hpred : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [Real.log_rpow (by positivity), ← hpred]
    calc ((3 * m + 1 : ℕ) : ℝ) * (2 * ((5 : ℝ) / 2 * Real.log ((m : ℝ) / x)))
        = 5 * (((3 * m + 1 : ℕ) : ℝ) * Real.log ((m : ℝ) / x)) := by ring
      _ ≤ 16 / 3 * (((3 * m + 1 : ℕ) : ℝ) * Real.log ((m : ℝ) / x)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hn_pos hnn)
      _ ≤ 16 / 3 * (((3 * m + 1 : ℕ) : ℝ) * Real.log ((m : ℝ) / (x * r ^ 3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.log_le_log (by positivity) hmx_le) hn_pos) (by positivity)
      _ = 16 / 3 * ((3 * m + 1 : ℕ) : ℝ) * Real.log ((m : ℝ) / (x * r ^ 3)) := by ring
      _ ≤ ((d - 1 : ℕ) : ℝ) := hlog_xr
  have hA_sq : (((m : ℝ) / x) ^ ((5 : ℝ) / 2)) ^ 2 = ((m : ℝ) / x) ^ 5 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
  have hu_half : 2 * (m : ℝ) / (((m : ℝ) / x) ^ ((5 : ℝ) / 2)) ^ 2 ≤ 1 / 2 := by
    rw [hA_sq, div_pow, div_div_eq_mul_div]
    have hx5 : x ^ 5 ≤ (1 / 125 : ℝ) ^ 5 := pow_le_pow_left₀ hx.le hx125.le 5
    have hm4 : (16 : ℝ) ≤ (m : ℝ) ^ 4 :=
      (by norm_num : (16 : ℝ) = 2 ^ 4).symm ▸ pow_le_pow_left₀ (by norm_num) hm_ge2 4
    calc 2 * (m : ℝ) * x ^ 5 / (m : ℝ) ^ 5 = 2 * x ^ 5 / (m : ℝ) ^ 4 := by
          field_simp [hm_pos.ne']
      _ ≤ 2 * (1 / 125 : ℝ) ^ 5 / 16 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have hpow_sub : (1 + ((((3 * m + 1 : ℕ) : ℝ) - 1) / ((3 * m + 1 : ℕ) : ℝ)) ^ (d - 1)) ^
      ((3 * m + 1) / 2) - 1 ≤ 4 * x ^ 5 / (m : ℝ) ^ 4 := by
    have h1 := one_add_pred_div_pow_half_sub_one_le (by omega : 1 ≤ d)
      (by omega : 2 ≤ 3 * m + 1) (by positivity) hm_pos hlogA (by push_cast; linarith) hu_half
    rw [hA_sq, div_pow (m : ℝ) x 5, div_div_eq_mul_div] at h1
    refine h1.trans_eq ?_
    calc 4 * (m : ℝ) * x ^ 5 / (m : ℝ) ^ 5
        = (m : ℝ) * (4 * x ^ 5) / ((m : ℝ) * (m : ℝ) ^ 4) := by
          rw [show (m : ℝ) ^ 5 = (m : ℝ) * (m : ℝ) ^ 4 by ring]; ring
      _ = 4 * x ^ 5 / (m : ℝ) ^ 4 := mul_div_mul_left _ _ hm_pos.ne'
  have hdecomp := eval_assocPoly_le_psiSeq_add_decomp hg (by omega : 1 ≤ d)
    (by omega : 1 ≤ 3 * m + 1) hx.le
  have hpsi_d := eval_assocPoly_psiSeq_le_of_mod_three_eq_one (by omega : 1 ≤ d)
    (by omega : 4 ≤ 3 * m + 1) (by omega) hx.le
  rw [show (3 * m + 1 - 4) / 3 = m - 1 by omega] at hpsi_d
  have hM_eq : (4 * (3 : ℝ) ^ (m - 1)) ^ (d - 1) = M := by
    rw [← hmax, maxPartProduct_of_mod_three_eq_one (by omega) (by omega),
      show (3 * m + 1 - 4) / 3 = m - 1 by omega]
    push_cast; rfl
  rw [hM_eq] at hpsi_d
  have hid_bnd := eval_assocPoly_psiSeq_one_le_mul_pow (by omega : 1 ≤ 3 * m + 1) hx.le
    (by linarith)
  let A : ℝ := x * (5 / 4 : ℝ) ^ (3 * m + 1)
  let B : ℝ := 4 * x ^ 5 / (m : ℝ) ^ 4 * r⁻¹ ^ (3 * m + 1)
  have hp_ab : (assocPoly (g d) (3 * m + 1)).eval x ≤ M * (A + B) := by
    rw [hmax] at hdecomp
    have h1 : (assocPoly (psiSeq d) (3 * m + 1)).eval x ≤ M * A :=
      hpsi_d.trans (mul_le_mul_of_nonneg_left hid_bnd hM_pos.le)
    have h2 : ((1 + ((((3 * m + 1 : ℕ) : ℝ) - 1) / ((3 * m + 1 : ℕ) : ℝ)) ^ (d - 1)) ^
        ((3 * m + 1) / 2) - 1) * M * (assocPoly (g 1) (3 * m + 1)).eval x ≤ M * B := by
      have hg1_nn := eval_assocPoly_classD_nn hg le_rfl (3 * m + 1) hx.le
      calc _ = M * (((1 + ((((3 * m + 1 : ℕ) : ℝ) - 1) / ((3 * m + 1 : ℕ) : ℝ)) ^ (d - 1)) ^
            ((3 * m + 1) / 2) - 1) * (assocPoly (g 1) (3 * m + 1)).eval x) := by ring
        _ ≤ M * ((4 * x ^ 5 / (m : ℝ) ^ 4) * r⁻¹ ^ (3 * m + 1)) := by
            gcongr; exact hr_bound (3 * m + 1)
        _ = M * B := rfl
    linarith
  have hr_ge1 : 1 ≤ r⁻¹ ^ (6 * (3 * m + 1)) := one_le_pow₀ (one_le_inv₀ hr0 |>.mpr hr1.le)
  have hm2_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have hm_scale : (m : ℝ) ^ (6 * m) * x ≤
      (m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1)) := by
    have h1 : (m : ℝ) ^ (6 * m) * x * 1 ≤
        (m : ℝ) ^ (6 * m) * x * ((m : ℝ) ^ 2 * r⁻¹ ^ (6 * (3 * m + 1))) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hm2_ge1 hr_ge1) (by positivity)
    linarith [show (m : ℝ) ^ (6 * m) * x * ((m : ℝ) ^ 2 * r⁻¹ ^ (6 * (3 * m + 1))) =
        (m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1)) by
      rw [show 2 * (3 * m + 1) = 6 * m + 2 by ring, pow_add]; ring]
  have hA_raw : 32 * A ^ 6 * (m.factorial : ℝ) ^ 6 <
      1 / 2 * ((m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1))) := by
    have hfac6 : (m.factorial : ℝ) ^ 6 ≤ 64 * (m : ℝ) ^ (6 * m) * (1 / 64 : ℝ) ^ m := by
      have h := pow_le_pow_left₀ (by positivity) (factorial_le_two_mul_half_pow hm1) 6
      have heq : ((m.factorial : ℝ) / (m : ℝ) ^ m) ^ 6 * (m : ℝ) ^ (6 * m) =
          (m.factorial : ℝ) ^ 6 := by rw [div_pow, ← pow_mul, mul_comm m 6]; field_simp
      calc (m.factorial : ℝ) ^ 6 = ((m.factorial : ℝ) / (m : ℝ) ^ m) ^ 6 * (m : ℝ) ^ (6 * m) :=
            heq.symm
        _ ≤ (2 * (1 / 2 : ℝ) ^ m) ^ 6 * (m : ℝ) ^ (6 * m) := by gcongr
        _ = 64 * (m : ℝ) ^ (6 * m) * (1 / 64 : ℝ) ^ m := by
            rw [mul_pow, ← pow_mul, mul_comm m 6, pow_mul]; norm_num; ring
    have h54_pow : (5 / 4 : ℝ) ^ (6 * (3 * m + 1)) * (1 / 64 : ℝ) ^ m ≤ (5 / 4 : ℝ) ^ 6 := by
      have h18 : (5 / 4 : ℝ) ^ (18 * m) * (1 / 64 : ℝ) ^ m ≤ 1 := by
        rw [pow_mul (5 / 4 : ℝ) 18 m, ← mul_pow]
        exact pow_le_one₀ (by positivity) (by norm_num)
      calc (5 / 4 : ℝ) ^ (6 * (3 * m + 1)) * (1 / 64 : ℝ) ^ m
          = (5 / 4 : ℝ) ^ 6 * ((5 / 4 : ℝ) ^ (18 * m) * (1 / 64 : ℝ) ^ m) := by
            rw [show 6 * (3 * m + 1) = 6 + 18 * m by ring, pow_add]; ring
        _ ≤ (5 / 4 : ℝ) ^ 6 * 1 := by gcongr
        _ = (5 / 4 : ℝ) ^ 6 := mul_one _
    have hx5 : x ^ 5 ≤ (1 / 125 : ℝ) ^ 5 := pow_le_pow_left₀ hx.le hx125.le 5
    have hA6_eq : A ^ 6 = x * x ^ 5 * (5 / 4 : ℝ) ^ (6 * (3 * m + 1)) := by
      dsimp only [A]; rw [mul_pow, ← pow_mul, mul_comm (3 * m + 1) 6]; ring
    calc 32 * A ^ 6 * (m.factorial : ℝ) ^ 6
        ≤ 32 * (x * x ^ 5 * (5 / 4 : ℝ) ^ (6 * (3 * m + 1))) *
            (64 * (m : ℝ) ^ (6 * m) * (1 / 64 : ℝ) ^ m) := by rw [hA6_eq]; gcongr
      _ = (m : ℝ) ^ (6 * m) * x * (32 * 64 * x ^ 5 *
            ((5 / 4 : ℝ) ^ (6 * (3 * m + 1)) * (1 / 64 : ℝ) ^ m)) := by ring
      _ ≤ (m : ℝ) ^ (6 * m) * x * (32 * 64 * (1 / 125 : ℝ) ^ 5 * (5 / 4 : ℝ) ^ 6) := by gcongr
      _ < (m : ℝ) ^ (6 * m) * x * (1 / 2) :=
          mul_lt_mul_of_pos_left (by norm_num) (by positivity)
      _ ≤ 1 / 2 * ((m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1))) := by linarith
  have hB_raw : 32 * B ^ 6 * (m.factorial : ℝ) ^ 6 <
      1 / 2 * ((m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1))) := by
    have hx29 : x ^ 29 ≤ 1 := pow_le_one₀ hx.le (by linarith)
    have hm24 : (2 : ℝ) ^ 24 ≤ (m : ℝ) ^ 24 := pow_le_pow_left₀ (by norm_num) hm_ge2 24
    have hB6_eq : B ^ 6 = 4 ^ 6 * x * x ^ 29 / (m : ℝ) ^ 24 * r⁻¹ ^ (6 * (3 * m + 1)) := by
      dsimp only [B]
      rw [mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul (m : ℝ) 4 6,
        ← pow_mul r⁻¹ (3 * m + 1) 6, mul_comm (3 * m + 1) 6]
      ring
    have hbx : 32 * 4 ^ 6 / 64 * x ^ 29 / (m : ℝ) ^ 24 ≤ 32 * 4 ^ 6 / 64 / 2 ^ 24 := by
      calc 32 * 4 ^ 6 / 64 * x ^ 29 / (m : ℝ) ^ 24
          ≤ 32 * 4 ^ 6 / 64 * 1 / (m : ℝ) ^ 24 := by gcongr
        _ ≤ 32 * 4 ^ 6 / 64 / 2 ^ 24 := by rw [mul_one]; gcongr
    calc 32 * B ^ 6 * (m.factorial : ℝ) ^ 6
        ≤ 32 * (4 ^ 6 * x * x ^ 29 / (m : ℝ) ^ 24 * r⁻¹ ^ (6 * (3 * m + 1))) *
            ((m : ℝ) ^ (6 * m) / 64) := by rw [hB6_eq]; gcongr
      _ = (m : ℝ) ^ (6 * m) * x * r⁻¹ ^ (6 * (3 * m + 1)) *
            (32 * 4 ^ 6 / 64 * x ^ 29 / (m : ℝ) ^ 24) := by ring
      _ ≤ (m : ℝ) ^ (6 * m) * x * r⁻¹ ^ (6 * (3 * m + 1)) * (32 * 4 ^ 6 / 64 / 2 ^ 24) := by
          gcongr
      _ < (m : ℝ) ^ (6 * m) * x * r⁻¹ ^ (6 * (3 * m + 1)) * (1 / 2) :=
          mul_lt_mul_of_pos_left (by norm_num) (by positivity)
      _ ≤ 1 / 2 * ((m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1))) := by
          have hle := le_mul_of_one_le_right (by positivity :
            0 ≤ (m : ℝ) ^ (6 * m) * x * r⁻¹ ^ (6 * (3 * m + 1)) * (1 / 2)) hm2_ge1
          linarith [show (m : ℝ) ^ (6 * m) * x * r⁻¹ ^ (6 * (3 * m + 1)) * (1 / 2) *
              (m : ℝ) ^ 2 = 1 / 2 * ((m : ℝ) ^ (2 * (3 * m + 1)) * x *
              r⁻¹ ^ (6 * (3 * m + 1))) by
            rw [show 2 * (3 * m + 1) = 6 * m + 2 by ring, pow_add]; ring]
  have hp6 := pow_le_pow_left₀
    (eval_assocPoly_classD_nn hg (by omega : 1 ≤ d) (3 * m + 1) hx.le) hp_ab 6
  have h32 : (A + B) ^ 6 ≤ 32 * (A ^ 6 + B ^ 6) := pow_six_add_le A B
  have hAB_lt : 32 * A ^ 6 * (m.factorial : ℝ) ^ 6 + 32 * B ^ 6 * (m.factorial : ℝ) ^ 6 <
      (m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1)) := by
    have hsum := add_lt_add hA_raw hB_raw
    linarith
  have hM6_pos : 0 < M ^ 6 := by positivity
  calc (assocPoly (g d) (3 * m + 1)).eval x ^ 6 * (m.factorial : ℝ) ^ 6
      ≤ (M * (A + B)) ^ 6 * (m.factorial : ℝ) ^ 6 := by gcongr
    _ = M ^ 6 * (A + B) ^ 6 * (m.factorial : ℝ) ^ 6 := by rw [mul_pow]
    _ ≤ M ^ 6 * (32 * (A ^ 6 + B ^ 6)) * (m.factorial : ℝ) ^ 6 := by gcongr
    _ = M ^ 6 * (32 * A ^ 6 * (m.factorial : ℝ) ^ 6 +
          32 * B ^ 6 * (m.factorial : ℝ) ^ 6) := by
        rw [mul_assoc (M ^ 6), mul_add 32, add_mul]
    _ < M ^ 6 * ((m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1))) :=
        mul_lt_mul_of_pos_left hAB_lt hM6_pos
    _ = M ^ 6 * (m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1)) := by
        simp only [mul_assoc]

/-- **Theorem 1.2(ii)** (unconditional for all $g \in \mathbb{D}$): for $n \ge 4$ with
$n \equiv 1 \pmod{3}$, $x > 0$, $0 < r < R$, and $P_k^{g_1}(x) \le r^{-k}$ for all $k$, we have
$\Delta_n^{g_d}(x) < 0$ for all $d \ge d_0(n, x)$. -/
theorem theorem1_2_mod_three_eq_one {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < (logGenSeries (g 1)).radius)
    {x : ℝ} (hx : 0 < x) (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    {n d : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1) (hd : dZeroModOne n x r ≤ (d : ℝ)) :
    (turanPoly (g d) n).eval x < 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 1 := ⟨(n - 1) / 3, by omega⟩
  have hm1 : 1 ≤ m := by omega
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · exact theorem1_2_mod_three_eq_one_four hg hr0 hrR hx hr_bound hd
  obtain ⟨hr1, _⟩ := radius_lt_one_and_mul_le_one hg hr0 hrR hr_bound
  obtain ⟨hd2, hexp_pow, hlog_xr, hlog_m⟩ := dZeroModOne_bounds hg hr0 hx hr_bound hm1 hd
  let M : ℝ := (4 * (3 : ℝ) ^ (m - 1)) ^ (d - 1)
  have hM_pos : 0 < M := by positivity
  have hlo_m : (3 : ℝ) ^ ((d - 1) * m) / (m.factorial : ℝ) * x ^ m <
      (assocPoly (g d) (3 * m)).eval x := by
    simpa [Nat.mul_div_right m (by decide : 0 < 3)] using
      lt_eval_assocPoly_of_mod_three_eq_zero hg (by omega : 1 ≤ d) (n := 3 * m) (by omega)
        (by omega) hx
  have hlo_p : (2 * (3 : ℝ) ^ m) ^ (d - 1) / (m.factorial : ℝ) * x ^ (m + 1) <
      (assocPoly (g d) (3 * m + 2)).eval x := by
    simpa [show (3 * m + 2 - 2) / 3 = m by omega] using
      lt_eval_assocPoly_of_mod_three_eq_two hg (by omega : 1 ≤ d) (n := 3 * m + 2) (by omega)
        (by omega) hx
  have hlo_eq : ((3 : ℝ) ^ ((d - 1) * m) / (m.factorial : ℝ) * x ^ m) *
      ((2 * (3 : ℝ) ^ m) ^ (d - 1) / (m.factorial : ℝ) * x ^ (m + 1)) =
      M ^ 2 * (9 / 8 : ℝ) ^ (d - 1) / (m.factorial : ℝ) ^ 2 * x ^ (2 * m + 1) := by
    have h3m : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
    have hc : (3 : ℝ) ^ ((d - 1) * m) * (2 * (3 : ℝ) ^ m) ^ (d - 1) =
        M ^ 2 * (9 / 8 : ℝ) ^ (d - 1) := by
      rw [mul_comm (d - 1) m, pow_mul (3 : ℝ) m (d - 1)]; dsimp only [M]
      rw [← mul_pow, ← pow_mul, mul_comm (d - 1) 2, pow_mul, ← mul_pow, h3m]; congr 1; ring
    have hx_pow : x ^ m * x ^ (m + 1) = x ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega
    calc _ = ((3 : ℝ) ^ ((d - 1) * m) * (2 * (3 : ℝ) ^ m) ^ (d - 1)) /
          (m.factorial : ℝ) ^ 2 * (x ^ m * x ^ (m + 1)) := by ring
      _ = M ^ 2 * (9 / 8 : ℝ) ^ (d - 1) / (m.factorial : ℝ) ^ 2 * x ^ (2 * m + 1) := by
          rw [hc, hx_pow]
  have hlo_prod : M ^ 2 * (9 / 8 : ℝ) ^ (d - 1) / (m.factorial : ℝ) ^ 2 * x ^ (2 * m + 1) <
      (assocPoly (g d) (3 * m)).eval x * (assocPoly (g d) (3 * m + 2)).eval x := by
    have h := mul_lt_mul'' hlo_m hlo_p (by positivity) (by positivity); linarith
  have hcube_lo : M ^ 6 * (m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1)) /
      (m.factorial : ℝ) ^ 6 ≤
      (M ^ 2 * (9 / 8 : ℝ) ^ (d - 1) / (m.factorial : ℝ) ^ 2 * x ^ (2 * m + 1)) ^ 3 := by
    have hxr_eq : ((m : ℝ) / (x * r ^ 3)) ^ (2 * (3 * m + 1)) * x ^ (6 * m + 2) =
        (m : ℝ) ^ (2 * (3 * m + 1)) * r⁻¹ ^ (6 * (3 * m + 1)) := by
      rw [div_pow, mul_pow, ← pow_mul r 3 (2 * (3 * m + 1)), inv_pow,
        show 2 * (3 * m + 1) = 6 * m + 2 by ring, show 3 * (6 * m + 2) = 6 * (3 * m + 1) by ring]
      field_simp [hx.ne', hr0.ne']
    have hmul : (m : ℝ) ^ (2 * (3 * m + 1)) * r⁻¹ ^ (6 * (3 * m + 1)) ≤
        (9 / 8 : ℝ) ^ (3 * (d - 1)) * x ^ (6 * m + 2) := by rw [← hxr_eq]; gcongr
    have h98_3 : (9 / 8 : ℝ) ^ (3 * (d - 1)) = ((9 / 8 : ℝ) ^ (d - 1)) ^ 3 := by
      rw [mul_comm 3, pow_mul]
    have hx_3 : x ^ (6 * m + 2) * x = (x ^ (2 * m + 1)) ^ 3 := by
      rw [← pow_succ, ← pow_mul]; congr 1; ring
    calc M ^ 6 * (m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1)) /
          (m.factorial : ℝ) ^ 6
        = M ^ 6 * ((m : ℝ) ^ (2 * (3 * m + 1)) * r⁻¹ ^ (6 * (3 * m + 1))) * x /
            (m.factorial : ℝ) ^ 6 := by ring
      _ ≤ M ^ 6 * ((9 / 8 : ℝ) ^ (3 * (d - 1)) * x ^ (6 * m + 2)) * x /
            (m.factorial : ℝ) ^ 6 := by gcongr
      _ = (M ^ 2 * (9 / 8 : ℝ) ^ (d - 1) / (m.factorial : ℝ) ^ 2 * x ^ (2 * m + 1)) ^ 3 := by
          rw [h98_3]; linear_combination (M ^ 6 * ((9 / 8 : ℝ) ^ (d - 1)) ^ 3 /
            (m.factorial : ℝ) ^ 6) * hx_3
  have hmax : (maxPartProduct (3 * m + 1) : ℝ) ^ (d - 1) = M := by
    rw [maxPartProduct_of_mod_three_eq_one (by omega) (by omega),
      show (3 * m + 1 - 4) / 3 = m - 1 by omega]; push_cast; rfl
  have hfac6_le : (m.factorial : ℝ) ^ 6 ≤ (m : ℝ) ^ (6 * m) / 64 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (factorial_le_half_pow_of_two_le hm2) 6
    rw [div_pow, ← pow_mul, mul_comm m 6] at h; linarith
  have hmain_six : (assocPoly (g d) (3 * m + 1)).eval x ^ 6 * (m.factorial : ℝ) ^ 6 <
      M ^ 6 * (m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1)) := by
    by_cases hx125 : 1 / 125 ≤ x
    · exact theorem1_2_mod_three_eq_one_ge_case hg hr0 hx hx125 hr_bound hd2 hm2 hlog_m
        hfac6_le hM_pos hmax
    · push Not at hx125
      exact theorem1_2_mod_three_eq_one_lt_case hg hr0 hr1 hx hx125 hr_bound hd2 hm2 hlog_xr
        hfac6_le hM_pos hmax
  have hsq_lt : (assocPoly (g d) (3 * m + 1)).eval x ^ 2 <
      M ^ 2 * (9 / 8 : ℝ) ^ (d - 1) / (m.factorial : ℝ) ^ 2 * x ^ (2 * m + 1) := by
    have hdiv : (assocPoly (g d) (3 * m + 1)).eval x ^ 6 <
        M ^ 6 * (m : ℝ) ^ (2 * (3 * m + 1)) * x * r⁻¹ ^ (6 * (3 * m + 1)) /
          (m.factorial : ℝ) ^ 6 := (lt_div_iff₀ (by positivity)).mpr hmain_six
    have h6 : ((assocPoly (g d) (3 * m + 1)).eval x ^ 2) ^ 3 <
        (M ^ 2 * (9 / 8 : ℝ) ^ (d - 1) / (m.factorial : ℝ) ^ 2 * x ^ (2 * m + 1)) ^ 3 :=
      (show ((assocPoly (g d) (3 * m + 1)).eval x ^ 2) ^ 3 =
        (assocPoly (g d) (3 * m + 1)).eval x ^ 6 by ring) ▸ hdiv.trans_le hcube_lo
    exact (pow_lt_pow_iff_left₀ (sq_nonneg _) (by positivity) (by decide : 3 ≠ 0)).mp h6
  rw [eval_turanPoly_of_one_le (g d) (by omega : 1 ≤ 3 * m + 1)]
  simp only [show 3 * m + 1 - 1 = 3 * m by omega, show 3 * m + 1 + 1 = 3 * m + 2 by omega]
  linarith

end Papers.arxiv_2207_09409
