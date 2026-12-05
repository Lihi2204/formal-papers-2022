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
public import Papers.arxiv_2207_09409.BasicFormulas
public import Papers.arxiv_2207_09409.Defs
public import Papers.arxiv_2207_09409.GeneratingAndRecords
public import Papers.arxiv_2207_09409.PropositionBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic Estimates and Threshold Extraction for Theorem 1.2

Quantitative polynomial bounds, factorial estimates, logarithmic/exponential inequalities, and
threshold extractions from `dZeroModZero`, `dZeroModOne`, and `dZeroModTwo` for Bernhard Heim
and Markus Neuhauser, *Turán Inequalities for Infinite Product Generating Functions*
(`arXiv:2207.09409`).

## Main declarations

* `Papers.arxiv_2207_09409.mul_cube_le_four_ninths`,
  `Papers.arxiv_2207_09409.radius_lt_one_and_mul_le_one`,
  `Papers.arxiv_2207_09409.eval_assocPoly_psiSeq_one_le_mul_pow`.
* `Papers.arxiv_2207_09409.eval_assocPoly_two_le_decomp`,
  `Papers.arxiv_2207_09409.eval_assocPoly_four_le_decomp`,
  `Papers.arxiv_2207_09409.eval_assocPoly_four_psiSeq_small_x`,
  `Papers.arxiv_2207_09409.eval_assocPoly_le_four_thirds_maxPartProduct`.
* `Papers.arxiv_2207_09409.dZeroModZero_bounds`,
  `Papers.arxiv_2207_09409.dZeroModOne_bounds`,
  `Papers.arxiv_2207_09409.dZeroModTwo_bounds`.

## Source correspondence

* `HN_Turan_19072022.tex` (`arXiv:2207.09409`):
  Section 1 Theorem 1.2 (`lines 317-360`) and Section 4.2 Proof of Theorem 1.1 (`lines 671-825`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_09409

open Finset Combinatorics
open scoped BigOperators

/-! ### 1. Explicit `psiSeq 1` formulas, algebraic bounds, and `x * r ^ 3 ≤ 4 / 9` -/

private lemma nat_cast_pred {d : ℕ} (hd : 1 ≤ d) : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
  rw [Nat.cast_sub hd, Nat.cast_one]

private lemma sum_Icc_one_succ_local (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), f k = (∑ k ∈ Finset.Icc 1 n, f k) + f (n + 1) :=
  Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) f

private lemma eval_assocPoly_psiSeq_one_two (x : ℝ) :
    (assocPoly (psiSeq 1) 2).eval x = x ^ 2 / 2 + x := by
  rw [eval_assocPoly_two (isNormalizedArithFun_psiSeq 1)]; simp [psiSeq_apply]; ring

private lemma eval_assocPoly_psiSeq_one_three (x : ℝ) :
    (assocPoly (psiSeq 1) 3).eval x = x ^ 3 / 6 + x ^ 2 + x := by
  rw [eval_assocPoly_three (isNormalizedArithFun_psiSeq 1)]; simp [psiSeq_apply]; ring

private lemma eval_assocPoly_psiSeq_one_four (x : ℝ) :
    (assocPoly (psiSeq 1) 4).eval x = x ^ 4 / 24 + x ^ 3 / 2 + 3 / 2 * x ^ 2 + x := by
  rw [eval_assocPoly_four (isNormalizedArithFun_psiSeq 1)]; simp [psiSeq_apply]; ring

private lemma eval_assocPoly_psiSeq_one_five (x : ℝ) :
    (assocPoly (psiSeq 1) 5).eval x =
      x ^ 5 / 120 + x ^ 4 / 6 + x ^ 3 + 2 * x ^ 2 + x := by
  rw [eval_assocPoly_succ]
  simp only [sum_Icc_one_succ_local, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
    Nat.reduceSub, eval_assocPoly_zero, eval_assocPoly_one (isNormalizedArithFun_psiSeq 1),
    eval_assocPoly_psiSeq_one_two, eval_assocPoly_psiSeq_one_three,
    eval_assocPoly_psiSeq_one_four, psiSeq_apply]
  norm_num; ring

private lemma eval_assocPoly_psiSeq_one_six (x : ℝ) :
    (assocPoly (psiSeq 1) 6).eval x =
      x ^ 6 / 720 + x ^ 5 / 24 + 5 / 12 * x ^ 4 + 5 / 3 * x ^ 3 + 5 / 2 * x ^ 2 + x := by
  rw [eval_assocPoly_succ]
  simp only [sum_Icc_one_succ_local, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
    Nat.reduceSub, eval_assocPoly_zero, eval_assocPoly_one (isNormalizedArithFun_psiSeq 1),
    eval_assocPoly_psiSeq_one_two, eval_assocPoly_psiSeq_one_three,
    eval_assocPoly_psiSeq_one_four, eval_assocPoly_psiSeq_one_five, psiSeq_apply]
  norm_num; ring

/-- Coefficientwise monotonicity $P_k^{\psi_1}(x) \le P_k^{g_1}(x)$ for $g \in \mathbb{D}$ and
$x \ge 0$. -/
theorem eval_assocPoly_psiSeq_one_le_eval_one {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (psiSeq 1) k).eval x ≤ (assocPoly (g 1) k).eval x :=
  eval_assocPoly_mono (fun m hm1 _ ↦ ⟨by rw [psiSeq_apply]; positivity, by
    simpa [psiSeq_apply] using hg.natCast_le_one hm1⟩) hx

/-- Crucial small-parameter bound $x r^3 \le \frac{4}{9}$ from $P_6^{g_1}(x) \le r^{-6}$. -/
theorem mul_cube_le_four_ninths {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r x : ℝ} (hr0 : 0 < r) (hx : 0 ≤ x)
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k) :
    x * r ^ 3 ≤ 4 / 9 := by
  have hp6 : (assocPoly (psiSeq 1) 6).eval x ≤ r⁻¹ ^ 6 :=
    (eval_assocPoly_psiSeq_one_le_eval_one hg 6 hx).trans (hr_bound 6)
  have hsos : 16 * (assocPoly (psiSeq 1) 6).eval x - 81 * x ^ 2 =
      x * (x ^ 5 / 45 + 2 / 3 * x ^ 4 + 20 / 3 * x ^ 3 +
        80 / 3 * (x - 123 / 160) ^ 2 + 77 / 320) := by
    rw [eval_assocPoly_psiSeq_one_six]; ring
  have hnonneg : 0 ≤ 16 * (assocPoly (psiSeq 1) 6).eval x - 81 * x ^ 2 := by rw [hsos]; positivity
  have hsq : (x * r ^ 3) ^ 2 ≤ (4 / 9 : ℝ) ^ 2 := by
    calc (x * r ^ 3) ^ 2 = x ^ 2 * r ^ 6 := by ring
      _ ≤ (16 / 81 * (assocPoly (psiSeq 1) 6).eval x) * r ^ 6 := by gcongr; linarith
      _ ≤ (16 / 81 * r⁻¹ ^ 6) * r ^ 6 := by gcongr
      _ = (4 / 9 : ℝ) ^ 2 := by field_simp [hr0.ne']; ring
  nlinarith [mul_nonneg hx (pow_nonneg hr0.le 3)]

/-- From $0 < r < R \le 1$ and $P_1^{g_1}(x) = x \le r^{-1}$, obtain $r < 1$ and $x r \le 1$. -/
theorem radius_lt_one_and_mul_le_one {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r x : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < (logGenSeries (g 1)).radius)
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k) :
    r < 1 ∧ x * r ≤ 1 := by
  have hr1 : r < 1 := ENNReal.ofReal_lt_one.mp (hrR.trans_le hg.radius_logGenSeries_one_le_one)
  have hx1 : x ≤ r⁻¹ := by
    simpa [eval_assocPoly_one (hg.isNormalizedArithFun le_rfl)] using hr_bound 1
  exact ⟨hr1, (mul_le_mul_of_nonneg_right hx1 hr0.le).trans_eq (inv_mul_cancel₀ hr0.ne')⟩

/-- Small-$x$ ($0 \le x \le \frac{6}{5}$) bound $P_2^{\psi_1}(x) P_4^{\psi_1}(x) \le
\frac{97}{100} P_6^{\psi_1}(x)$. -/
theorem psiSeq_one_two_mul_four_le_small {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 6 / 5) :
    (assocPoly (psiSeq 1) 2).eval x * (assocPoly (psiSeq 1) 4).eval x ≤
      97 / 100 * (assocPoly (psiSeq 1) 6).eval x := by
  let u : ℝ := 6 / 5 - x
  have hu : 0 ≤ u := sub_nonneg.mpr hx1
  have hid : (6 / 5 : ℝ) ^ 6 * (97 / 100 * (assocPoly (psiSeq 1) 6).eval x -
      (assocPoly (psiSeq 1) 2).eval x * (assocPoly (psiSeq 1) 4).eval x) =
      227157 / 1953125 * x ^ 6 + 1235589 / 156250 * u * x ^ 5 + 63159 / 3125 * u ^ 2 * x ^ 4 +
      11991 / 625 * u ^ 3 * x ^ 3 + 984 / 125 * u ^ 4 * x ^ 2 + 291 / 250 * u ^ 5 * x := by
    rw [eval_assocPoly_psiSeq_one_two, eval_assocPoly_psiSeq_one_four,
      eval_assocPoly_psiSeq_one_six]; dsimp only [u]; ring
  have hpos : 0 ≤ (6 / 5 : ℝ) ^ 6 * (97 / 100 * (assocPoly (psiSeq 1) 6).eval x -
      (assocPoly (psiSeq 1) 2).eval x * (assocPoly (psiSeq 1) 4).eval x) := by
    rw [hid]; positivity
  linarith

/-- Large-$x$ ($x \ge \frac{6}{5}$) bound $P_2^{\psi_1}(x) P_4^{\psi_1}(x) \le
\frac{97}{100} P_3^{\psi_1}(x)^2$. -/
theorem psiSeq_one_two_mul_four_le_large {x : ℝ} (hx : 6 / 5 ≤ x) :
    (assocPoly (psiSeq 1) 2).eval x * (assocPoly (psiSeq 1) 4).eval x ≤
      97 / 100 * (assocPoly (psiSeq 1) 3).eval x ^ 2 := by
  let t : ℝ := x - 6 / 5
  have ht : 0 ≤ t := sub_nonneg.mpr hx
  have hid : 97 / 100 * (assocPoly (psiSeq 1) 3).eval x ^ 2 -
      (assocPoly (psiSeq 1) 2).eval x * (assocPoly (psiSeq 1) 4).eval x =
      15633 / 390625 + 30303 / 78125 * t + 10821 / 12500 * t ^ 2 + 1019 / 1250 * t ^ 3 +
      137 / 375 * t ^ 4 + 227 / 3000 * t ^ 5 + 11 / 1800 * t ^ 6 := by
    rw [eval_assocPoly_psiSeq_one_two, eval_assocPoly_psiSeq_one_three,
      eval_assocPoly_psiSeq_one_four]; dsimp only [t]; ring
  have hpos : 0 ≤ 97 / 100 * (assocPoly (psiSeq 1) 3).eval x ^ 2 -
      (assocPoly (psiSeq 1) 2).eval x * (assocPoly (psiSeq 1) 4).eval x := by rw [hid]; positivity
  linarith

/-- Near-$1$ bound $P_4^{\psi_1}(x)^3 \le (0.98)^3 P_6^{\psi_1}(x)^2$ on $1 \le x \le 21/20$. -/
theorem psiSeq_one_four_cube_le {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 21 / 20) :
    (assocPoly (psiSeq 1) 4).eval x ^ 3 ≤
      (98 / 100 : ℝ) ^ 3 * (assocPoly (psiSeq 1) 6).eval x ^ 2 := by
  let t : ℝ := x - 1
  have ht0 : 0 ≤ t := sub_nonneg.mpr hx1
  have ht1 : t ≤ 1 / 20 := by dsimp only [t]; linarith
  let tail : ℝ :=
    56245902973 / 2700000000 * t + 419238680267 / 3600000000 * t ^ 2 +
    394366774943 / 1620000000 * t ^ 3 + 401149316441 / 1440000000 * t ^ 4 +
    88749030883 / 450000000 * t ^ 5 + 492410103727 / 5400000000 * t ^ 6 +
    4227442001 / 150000000 * t ^ 7 + 8407455841 / 1440000000 * t ^ 8 +
    1290840023 / 1620000000 * t ^ 9 + 739164721 / 10800000000 * t ^ 10 +
    3007351 / 900000000 * t ^ 11 + 4569851 / 64800000000 * t ^ 12
  have hid : (98 / 100 : ℝ) ^ 3 * (assocPoly (psiSeq 1) 6).eval x ^ 2 -
      (assocPoly (psiSeq 1) 4).eval x ^ 3 = 107173609549 / 64800000000 - tail := by
    rw [eval_assocPoly_psiSeq_one_four, eval_assocPoly_psiSeq_one_six]; dsimp only [tail, t]; ring
  have htail : tail ≤ 107173609549 / 64800000000 := by
    have hpow : tail ≤
        56245902973 / 2700000000 * (1 / 20 : ℝ) + 419238680267 / 3600000000 * (1 / 20) ^ 2 +
        394366774943 / 1620000000 * (1 / 20) ^ 3 + 401149316441 / 1440000000 * (1 / 20) ^ 4 +
        88749030883 / 450000000 * (1 / 20) ^ 5 + 492410103727 / 5400000000 * (1 / 20) ^ 6 +
        4227442001 / 150000000 * (1 / 20) ^ 7 + 8407455841 / 1440000000 * (1 / 20) ^ 8 +
        1290840023 / 1620000000 * (1 / 20) ^ 9 + 739164721 / 10800000000 * (1 / 20) ^ 10 +
        3007351 / 900000000 * (1 / 20) ^ 11 + 4569851 / 64800000000 * (1 / 20) ^ 12 := by
      dsimp only [tail]; gcongr
    exact hpow.trans (by norm_num)
  linarith

private lemma eval_assocPoly_psiSeq_one_mono_x (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ (assocPoly (psiSeq 1) m).eval x ∧
      (assocPoly (psiSeq 1) m).eval x ≤ (assocPoly (psiSeq 1) m).eval y := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [eval_assocPoly_succ, eval_assocPoly_succ]
      have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 (m + 1),
          psiSeq 1 k * (assocPoly (psiSeq 1) (m + 1 - k)).eval x :=
        Finset.sum_nonneg fun k hk ↦ mul_nonneg (by rw [psiSeq_apply]; positivity)
          (ih (m + 1 - k) (by have := (Finset.mem_Icc.mp hk).1; omega)).1
      refine ⟨mul_nonneg (by positivity) hnn, mul_le_mul (div_le_div_of_nonneg_right hxy
        (by positivity)) (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (ih (m + 1 - k) (by have := (Finset.mem_Icc.mp hk).1; omega)).2
          (by rw [psiSeq_apply]; positivity)) hnn (div_nonneg (hx.trans hxy) (by positivity))⟩

private lemma sum_range_mul_geom_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), (j : ℝ) * q ^ j ≤ q / (1 - q) ^ 2 := by
  have hid : ∀ n : ℕ, (1 - q) ^ 2 * ∑ j ∈ Finset.range (n + 1), (j : ℝ) * q ^ j =
      q - ((n : ℝ) + 1) * q ^ (n + 1) + (n : ℝ) * q ^ (n + 2) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; rw [pow_succ _ (n + 1), pow_succ _ (n + 2)]; ring
  have hdiff : 0 ≤ q ^ (N + 1) * ((N : ℝ) * (1 - q) + 1) := by positivity
  rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hq1)), mul_comm, hid N]
  have hfac : ((N : ℝ) + 1) * q ^ (N + 1) - (N : ℝ) * q ^ (N + 2) =
      q ^ (N + 1) * ((N : ℝ) * (1 - q) + 1) := by rw [pow_succ _ (N + 1)]; ring
  linarith

/-- Uniform linear-in-`x` bound $P_k^{\psi_1}(x) \le x (5/4)^k$ for $k \ge 1$ and
$0 \le x \le 2/7$. -/
theorem eval_assocPoly_psiSeq_one_le_mul_pow {k : ℕ} (hk : 1 ≤ k)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 / 7) :
    (assocPoly (psiSeq 1) k).eval x ≤ x * (5 / 4 : ℝ) ^ k := by
  have hstep : ∀ n : ℕ, (assocPoly (psiSeq 1) (n + 1)).eval (2 / 7 : ℝ) =
      (2 / 7 : ℝ) / ((n : ℝ) + 1) * ∑ j ∈ Finset.Icc 1 (n + 1),
        (j : ℝ) * (assocPoly (psiSeq 1) (n + 1 - j)).eval (2 / 7 : ℝ) := fun n ↦ by
    rw [eval_assocPoly_succ]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [psiSeq_apply]
  have h1 : (assocPoly (psiSeq 1) 1).eval (2 / 7 : ℝ) = 2 / 7 := by
    rw [eval_assocPoly_one (isNormalizedArithFun_psiSeq 1)]
  have h2 : (assocPoly (psiSeq 1) 2).eval (2 / 7 : ℝ) = 16 / 49 := by
    rw [eval_assocPoly_psiSeq_one_two]; norm_num
  have h3 : (assocPoly (psiSeq 1) 3).eval (2 / 7 : ℝ) = 382 / 1029 := by
    rw [eval_assocPoly_psiSeq_one_three]; norm_num
  have h4 : (assocPoly (psiSeq 1) 4).eval (2 / 7 : ℝ) = 3026 / 7203 := by
    rw [eval_assocPoly_psiSeq_one_four]; norm_num
  have h5 : (assocPoly (psiSeq 1) 5).eval (2 / 7 : ℝ) = 119354 / 252105 := by
    rw [eval_assocPoly_psiSeq_one_five]; norm_num
  have h6 : (assocPoly (psiSeq 1) 6).eval (2 / 7 : ℝ) = 2814004 / 5294205 := by
    rw [eval_assocPoly_psiSeq_one_six]; norm_num
  have h7 : (assocPoly (psiSeq 1) 7).eval (2 / 7 : ℝ) ≤ (2 / 7 : ℝ) * (5 / 4) ^ 7 := by
    rw [hstep 6]
    simp only [sum_Icc_one_succ_local, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, h4, h5, h6]; norm_num
  have h27 : ∀ m : ℕ, 1 ≤ m → (assocPoly (psiSeq 1) m).eval (2 / 7 : ℝ) ≤
      (2 / 7 : ℝ) * (5 / 4) ^ m := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ 8 ≤ m) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | hm8
      · rw [h1]; norm_num
      · rw [h2]; norm_num
      · rw [h3]; norm_num
      · rw [h4]; norm_num
      · rw [h5]; norm_num
      · rw [h6]; norm_num
      · exact h7
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
        rw [hstep n, sum_Icc_one_succ_local, Nat.sub_self, eval_assocPoly_zero, mul_one]
        have hsum_le : ∑ j ∈ Finset.Icc 1 n,
            (j : ℝ) * (assocPoly (psiSeq 1) (n + 1 - j)).eval (2 / 7 : ℝ) ≤
            (2 / 7 : ℝ) * (5 / 4 : ℝ) ^ (n + 1) *
              ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (4 / 5 : ℝ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          have hih := ih (n + 1 - j) (by omega) (by omega)
          have hpow : (5 / 4 : ℝ) ^ (n + 1 - j) = (5 / 4 : ℝ) ^ (n + 1) * (4 / 5 : ℝ) ^ j := by
            rw [show (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ by norm_num, inv_pow,
              ← pow_sub₀ _ (by norm_num) (by omega)]
          calc (j : ℝ) * (assocPoly (psiSeq 1) (n + 1 - j)).eval (2 / 7 : ℝ)
              ≤ (j : ℝ) * ((2 / 7 : ℝ) * (5 / 4 : ℝ) ^ (n + 1 - j)) := by gcongr
            _ = (2 / 7 : ℝ) * (5 / 4 : ℝ) ^ (n + 1) * ((j : ℝ) * (4 / 5 : ℝ) ^ j) := by
                rw [hpow]; ring
        have hgeom : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (4 / 5 : ℝ) ^ j ≤ 20 := by
          have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := fun j hj ↦
            Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
            (by linarith [sum_range_mul_geom_le (4 / 5 : ℝ) (by norm_num) (by norm_num) n])
        have h45 : (4 / 5 : ℝ) ^ (n + 1) ≤ (4 / 5 : ℝ) ^ 8 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm8
        have hn8 : (8 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hm8
        have hinv : ((5 / 4 : ℝ) ^ (n + 1))⁻¹ = (4 / 5 : ℝ) ^ (n + 1) := by
          rw [← inv_pow]; norm_num
        push_cast
        calc (2 / 7 : ℝ) / ((n : ℝ) + 1) * ((∑ j ∈ Finset.Icc 1 n,
              (j : ℝ) * (assocPoly (psiSeq 1) (n + 1 - j)).eval (2 / 7 : ℝ)) + ((n : ℝ) + 1))
            ≤ (2 / 7 : ℝ) / ((n : ℝ) + 1) *
                ((2 / 7 : ℝ) * (5 / 4 : ℝ) ^ (n + 1) * 20 + ((n : ℝ) + 1)) := by
              have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              gcongr; exact hsum_le.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
          _ = (2 / 7 : ℝ) * (5 / 4 : ℝ) ^ (n + 1) *
                ((4 / 5 : ℝ) ^ (n + 1) + 40 / 7 / ((n : ℝ) + 1)) := by
              field_simp; rw [← hinv]; field_simp; ring
          _ ≤ (2 / 7 : ℝ) * (5 / 4 : ℝ) ^ (n + 1) * ((4 / 5 : ℝ) ^ 8 + 40 / 7 / 8) := by gcongr
          _ ≤ (2 / 7 : ℝ) * (5 / 4 : ℝ) ^ (n + 1) := by
              have : (4 / 5 : ℝ) ^ 8 + 40 / 7 / 8 ≤ 1 := by norm_num
              nlinarith [pow_pos (by norm_num : (0 : ℝ) < 5 / 4) (n + 1)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsum : ∑ j ∈ Finset.Icc 1 (m + 1), psiSeq 1 j * (assocPoly (psiSeq 1) (m + 1 - j)).eval x ≤
      ∑ j ∈ Finset.Icc 1 (m + 1), psiSeq 1 j * (assocPoly (psiSeq 1) (m + 1 - j)).eval (2 / 7) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (eval_assocPoly_psiSeq_one_mono_x _ hx0 hx).2 (by rw [psiSeq_apply]; positivity)
  have heq27 : (assocPoly (psiSeq 1) (m + 1)).eval (2 / 7 : ℝ) =
      (2 / 7 : ℝ) / ((m : ℝ) + 1) * ∑ j ∈ Finset.Icc 1 (m + 1),
        psiSeq 1 j * (assocPoly (psiSeq 1) (m + 1 - j)).eval (2 / 7 : ℝ) := by
    rw [eval_assocPoly_succ]
  rw [eval_assocPoly_succ]
  calc x / ((m : ℝ) + 1) * ∑ j ∈ Finset.Icc 1 (m + 1),
        psiSeq 1 j * (assocPoly (psiSeq 1) (m + 1 - j)).eval x
      ≤ x / ((m : ℝ) + 1) * ∑ j ∈ Finset.Icc 1 (m + 1),
          psiSeq 1 j * (assocPoly (psiSeq 1) (m + 1 - j)).eval (2 / 7 : ℝ) := by gcongr
    _ = (7 / 2 : ℝ) * x * (assocPoly (psiSeq 1) (m + 1)).eval (2 / 7 : ℝ) := by rw [heq27]; ring
    _ ≤ (7 / 2 : ℝ) * x * ((2 / 7 : ℝ) * (5 / 4 : ℝ) ^ (m + 1)) := by
        gcongr; exact h27 (m + 1) (Nat.succ_pos m)
    _ = x * (5 / 4 : ℝ) ^ (m + 1) := by ring

private lemma factorial_div_pow_step {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1) ≤
      1 / 2 * ((m.factorial : ℝ) / (m : ℝ) ^ m) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpow : (2 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ m := by
    have hnonneg : (-2 : ℝ) ≤ 1 / (m : ℝ) := by
      linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]
    have h1 := one_add_mul_le_pow hnonneg m
    have hm1 : (m : ℝ) * (1 / (m : ℝ)) = 1 := mul_one_div_cancel hm0.ne'
    linarith
  have hstep : ((m : ℝ) / ((m : ℝ) + 1)) ^ m ≤ 1 / 2 := by
    have hinv : ((1 + 1 / (m : ℝ)) ^ m)⁻¹ = ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by
      rw [← inv_pow]; congr 1; field_simp
    rw [← hinv]; simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hpow
  rw [Nat.factorial_succ, pow_succ]; push_cast
  calc ((m : ℝ) + 1) * (m.factorial : ℝ) / (((m : ℝ) + 1) ^ m * ((m : ℝ) + 1))
      = ((m.factorial : ℝ) / (m : ℝ) ^ m) * ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by
        rw [div_pow]; field_simp
    _ ≤ ((m.factorial : ℝ) / (m : ℝ) ^ m) * (1 / 2) := by gcongr
    _ = 1 / 2 * ((m.factorial : ℝ) / (m : ℝ) ^ m) := by ring

/-- Factorial bound $m! / m^m \le 2 (1/2)^m$ for $m \ge 1$. -/
theorem factorial_le_two_mul_half_pow {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) / (m : ℝ) ^ m ≤ 2 * (1 / 2 : ℝ) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc ((m + 1).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)
        ≤ 1 / 2 * ((m.factorial : ℝ) / (m : ℝ) ^ m) := factorial_div_pow_step hm
      _ ≤ 1 / 2 * (2 * (1 / 2 : ℝ) ^ m) := by gcongr
      _ = 2 * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

/-- Factorial bound $m! \le m^m / 2$ for $m \ge 2$. -/
theorem factorial_le_half_pow_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    (m.factorial : ℝ) ≤ (m : ℝ) ^ m / 2 := by
  have hm0 : (0 : ℝ) < (m : ℝ) ^ m := by positivity
  have h1 := factorial_le_two_mul_half_pow (by omega : 1 ≤ m)
  have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have h4 := (div_le_iff₀ hm0).mp (show (m.factorial : ℝ) / (m : ℝ) ^ m ≤ 1 / 2 by linarith)
  linarith

/-- Refined factorial bound $m! / m^m \le \frac{2}{9} (1/2)^{m - 3}$ for $m \ge 3$. -/
theorem factorial_le_two_ninths_mul_half_pow {m : ℕ} (hm : 3 ≤ m) :
    (m.factorial : ℝ) / (m : ℝ) ^ m ≤ 2 / 9 * (1 / 2 : ℝ) ^ (m - 3) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ]
    calc ((m + 1).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)
        ≤ 1 / 2 * ((m.factorial : ℝ) / (m : ℝ) ^ m) := factorial_div_pow_step (by omega)
      _ ≤ 1 / 2 * (2 / 9 * (1 / 2 : ℝ) ^ (m - 3)) := by gcongr
      _ = 2 / 9 * ((1 / 2 : ℝ) ^ (m - 3) * (1 / 2)) := by ring

/-! ### 2. Sharpness bounds for $P_2^{g_d}, P_4^{g_d}$ and exponential/logarithmic estimates -/

/-- Decomposition upper bound for $P_2^{g_d}(x)$ for all $g \in \mathbb{D}$, $d \ge 1$,
$x \ge 0$. -/
theorem eval_assocPoly_two_le_decomp {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (g d) 2).eval x ≤
      (2 : ℝ) ^ (d - 1) * (assocPoly (psiSeq 1) 2).eval x + (assocPoly (g 1) 2).eval x := by
  rw [eval_assocPoly_two (hg.isNormalizedArithFun hd),
    eval_assocPoly_two (isNormalizedArithFun_psiSeq 1),
    eval_assocPoly_two (hg.isNormalizedArithFun le_rfl)]
  have hg2 := hg.le_pow_add hd (by decide : 1 ≤ 2)
  have h2pow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
  simp only [Nat.cast_ofNat, psiSeq_apply, pow_one] at hg2 ⊢; norm_num at hg2
  have hx2 : x ^ 2 ≤ (2 : ℝ) ^ (d - 1) * x ^ 2 := le_mul_of_one_le_left (sq_nonneg x) h2ge1
  nlinarith [mul_le_mul_of_nonneg_left hg2 (show 0 ≤ x / 2 by positivity)]

private lemma two_pow_add_one_le_three_pow_pred {d : ℕ} (hd : 3 ≤ d) :
    (2 : ℝ) ^ d + 1 ≤ (3 : ℝ) ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (d - 1) := by positivity
    rw [show d + 1 - 1 = (d - 1) + 1 by omega, pow_succ', pow_succ']; linarith

/-- Decomposition upper bound for $P_4^{g_d}(x)$ for all $g \in \mathbb{D}$, $d \ge 3$,
$x \ge 0$. -/
theorem eval_assocPoly_four_le_decomp {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (g d) 4).eval x ≤
      (assocPoly (psiSeq d) 4).eval x + (3 : ℝ) ^ (d - 1) * (assocPoly (g 1) 4).eval x := by
  rw [eval_assocPoly_four (hg.isNormalizedArithFun (by omega)),
    eval_assocPoly_four (isNormalizedArithFun_psiSeq d),
    eval_assocPoly_four (hg.isNormalizedArithFun le_rfl)]
  have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
  have hg12_2 : (2 : ℝ) ≤ g 1 2 := by simpa using hg.natCast_le_one (n := 2) (by decide)
  have hg13_nn : 0 ≤ g 1 3 := hg.nonneg le_rfl (by decide)
  have hg2_sub : g d 2 - (2 : ℝ) ^ d ≤ g 1 2 := by
    have h := hg.sub_pow_le (by omega : 1 ≤ d) (by decide : 1 ≤ 2); norm_num at h; linarith
  have hg3_sub : g d 3 - (3 : ℝ) ^ d ≤ g 1 3 * (2 : ℝ) ^ (d - 1) := by
    have h := hg.sub_pow_le (by omega : 1 ≤ d) (by decide : 1 ≤ 3); norm_num at h; linarith
  have hg4_sub : g d 4 - (4 : ℝ) ^ d ≤ g 1 4 * (3 : ℝ) ^ (d - 1) := by
    have h := hg.sub_pow_le (by omega : 1 ≤ d) (by decide : 1 ≤ 4); norm_num at h; linarith
  have h23 : (2 : ℝ) ^ (d - 1) ≤ (3 : ℝ) ^ (d - 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (d - 1)
  have hsq_diff : g d 2 ^ 2 - ((2 : ℝ) ^ d) ^ 2 ≤ (3 : ℝ) ^ (d - 1) * g 1 2 ^ 2 := by
    have hsum : g d 2 + (2 : ℝ) ^ d ≤ 2 * (2 : ℝ) ^ d + g 1 2 := by linarith
    have h2mul : 2 * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ d * g 1 2 := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
      nlinarith
    calc g d 2 ^ 2 - ((2 : ℝ) ^ d) ^ 2 = (g d 2 - (2 : ℝ) ^ d) * (g d 2 + (2 : ℝ) ^ d) := by ring
      _ ≤ g 1 2 * (2 * (2 : ℝ) ^ d + g 1 2) := mul_le_mul hg2_sub hsum
          (add_nonneg (hg.nonneg (by omega) (by decide)) (by positivity)) (by linarith)
      _ ≤ g 1 2 * ((2 : ℝ) ^ d * g 1 2 + g 1 2) := by gcongr
      _ = ((2 : ℝ) ^ d + 1) * g 1 2 ^ 2 := by ring
      _ ≤ (3 : ℝ) ^ (d - 1) * g 1 2 ^ 2 := by gcongr; exact two_pow_add_one_le_three_pow_pred hd
  have h2_lin : g d 2 - (2 : ℝ) ^ d ≤ (3 : ℝ) ^ (d - 1) * g 1 2 := by nlinarith
  have h3_lin : g d 3 - (3 : ℝ) ^ d ≤ (3 : ℝ) ^ (d - 1) * g 1 3 := by
    nlinarith [mul_le_mul_of_nonneg_left h23 hg13_nn]
  have hcomb :
      x ^ 3 + 6 * g d 2 * x ^ 2 + (8 * g d 3 + 3 * g d 2 ^ 2) * x + 6 * g d 4 ≤
        (x ^ 3 + 6 * psiSeq d 2 * x ^ 2 + (8 * psiSeq d 3 + 3 * psiSeq d 2 ^ 2) * x +
          6 * psiSeq d 4) + (3 : ℝ) ^ (d - 1) *
          (x ^ 3 + 6 * g 1 2 * x ^ 2 + (8 * g 1 3 + 3 * g 1 2 ^ 2) * x + 6 * g 1 4) := by
    simp only [psiSeq_apply, Nat.cast_ofNat]
    nlinarith [mul_nonneg (show 0 ≤ (3 : ℝ) ^ (d - 1) by positivity) (pow_nonneg hx 3),
      mul_le_mul_of_nonneg_right h2_lin (sq_nonneg x),
      mul_le_mul_of_nonneg_right h3_lin hx, mul_le_mul_of_nonneg_right hsq_diff hx]
  have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ x / 24 by positivity)
  linarith

/-- Tight small-$x$ upper bound $P_4^{\psi_d}(x) \le 4^{d - 1} (1.51 x)$ for $d \ge 20$ and
$0 < x \le 1$. -/
theorem eval_assocPoly_four_psiSeq_small_x {d : ℕ} (hd : 20 ≤ d)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (assocPoly (psiSeq d) 4).eval x ≤ (4 : ℝ) ^ (d - 1) * (151 / 100 * x) := by
  rw [eval_assocPoly_four (isNormalizedArithFun_psiSeq d)]
  simp only [psiSeq_apply, Nat.cast_ofNat]
  have h4d : (4 : ℝ) ^ d = 4 * (4 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
  have h2sq : ((2 : ℝ) ^ d) ^ 2 = 4 * (4 : ℝ) ^ (d - 1) := by
    rw [← pow_mul, mul_comm d 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, h4d]
  have h3d : (3 : ℝ) ^ d ≤ 3 * (4 : ℝ) ^ (d - 1) * (3 / 4 : ℝ) ^ 19 := by
    have hpow : (3 / 4 : ℝ) ^ (d - 1) ≤ (3 / 4 : ℝ) ^ 19 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc (3 : ℝ) ^ d = 3 * (4 * (3 / 4 : ℝ)) ^ (d - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
          norm_num
      _ = 3 * (4 : ℝ) ^ (d - 1) * (3 / 4 : ℝ) ^ (d - 1) := by rw [mul_pow]; ring
      _ ≤ 3 * (4 : ℝ) ^ (d - 1) * (3 / 4 : ℝ) ^ 19 := by gcongr
  have h2d : (2 : ℝ) ^ d ≤ 2 * (4 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ 19 := by
    have hpow : (1 / 2 : ℝ) ^ (d - 1) ≤ (1 / 2 : ℝ) ^ 19 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc (2 : ℝ) ^ d = 2 * (4 * (1 / 2 : ℝ)) ^ (d - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
          norm_num
      _ = 2 * (4 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ (d - 1) := by rw [mul_pow]; ring
      _ ≤ 2 * (4 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ 19 := by gcongr
  have h1d : (1 : ℝ) ≤ (4 : ℝ) ^ (d - 1) * (1 / 4 : ℝ) ^ 19 := by
    have hpow : (1 / 4 : ℝ) ^ (d - 1) ≤ (1 / 4 : ℝ) ^ 19 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hid : (4 : ℝ) ^ (d - 1) * (1 / 4 : ℝ) ^ (d - 1) = 1 := by rw [← mul_pow]; norm_num
    nlinarith [show (0 : ℝ) < (4 : ℝ) ^ (d - 1) by positivity]
  have hx3 : x ^ 3 ≤ 1 := pow_le_one₀ hx0.le hx1
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
  have hsum : x ^ 3 + 6 * (2 : ℝ) ^ d * x ^ 2 +
      (8 * (3 : ℝ) ^ d + 3 * ((2 : ℝ) ^ d) ^ 2) * x + 6 * (4 : ℝ) ^ d ≤
      (4 : ℝ) ^ (d - 1) * (24 * (151 / 100)) := by
    have h1 : x ^ 3 ≤ (4 : ℝ) ^ (d - 1) * (1 / 4 : ℝ) ^ 19 := hx3.trans h1d
    have h2 : 6 * (2 : ℝ) ^ d * x ^ 2 ≤ 6 * (2 * (4 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ 19) * 1 := by
      gcongr
    have h3 : (8 * (3 : ℝ) ^ d + 3 * ((2 : ℝ) ^ d) ^ 2) * x ≤
        (8 * (3 * (4 : ℝ) ^ (d - 1) * (3 / 4 : ℝ) ^ 19) + 3 * (4 * (4 : ℝ) ^ (d - 1))) * 1 := by
      gcongr; exact h2sq.le
    have hc : (1 / 4 : ℝ) ^ 19 + 12 * (1 / 2 : ℝ) ^ 19 + 24 * (3 / 4 : ℝ) ^ 19 + 36 ≤
        24 * (151 / 100) := by norm_num
    nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ (d - 1) by positivity]
  calc x / 24 * (x ^ 3 + 6 * (2 : ℝ) ^ d * x ^ 2 +
        (8 * (3 : ℝ) ^ d + 3 * ((2 : ℝ) ^ d) ^ 2) * x + 6 * (4 : ℝ) ^ d)
      ≤ x / 24 * ((4 : ℝ) ^ (d - 1) * (24 * (151 / 100))) := by gcongr
    _ = (4 : ℝ) ^ (d - 1) * (151 / 100 * x) := by ring

private lemma log_nine_eighths_pos : 0 < Real.log (9 / 8 : ℝ) := Real.log_pos (by norm_num)

private lemma log_nine_eighths_le : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]

/-- Exponential bound for the universal decomposition factor `(1 + ((k - 1)/k)^(d - 1))^(k / 2)`. -/
theorem one_add_pred_div_pow_half_le_exp {d k : ℕ} {A : ℝ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    (hA : 0 < A) (hlog : (k : ℝ) * (2 * Real.log A) ≤ (d : ℝ) - 1) :
    (((k : ℝ) - 1) / (k : ℝ)) ^ (d - 1) ≤ 1 / A ^ 2 ∧
      (1 + (((k : ℝ) - 1) / (k : ℝ)) ^ (d - 1)) ^ (k / 2) ≤ Real.exp ((k : ℝ) / 2 / A ^ 2) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hlog_sub : Real.log (((k : ℝ) - 1) / (k : ℝ)) ≤ -(1 / (k : ℝ)) := by
    have := Real.log_le_sub_one_of_pos (div_pos hkm1 hk0)
    have hid : ((k : ℝ) - 1) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by field_simp; ring
    linarith
  have hlog_step : ((d - 1 : ℕ) : ℝ) * Real.log (((k : ℝ) - 1) / (k : ℝ)) ≤
      -(2 * Real.log A) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_sub (Nat.cast_nonneg (d - 1))
    have h2 : -((k : ℝ) * (2 * Real.log A)) * (1 / (k : ℝ)) = -(2 * Real.log A) := by field_simp
    have h3 : ((d - 1 : ℕ) : ℝ) * -(1 / (k : ℝ)) ≤
        -((k : ℝ) * (2 * Real.log A)) * (1 / (k : ℝ)) := by
      rw [nat_cast_pred hd]; nlinarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
    linarith
  have hdecay : (((k : ℝ) - 1) / (k : ℝ)) ^ (d - 1) ≤ 1 / A ^ 2 := by
    calc (((k : ℝ) - 1) / (k : ℝ)) ^ (d - 1)
        = Real.exp (((d - 1 : ℕ) : ℝ) * Real.log (((k : ℝ) - 1) / (k : ℝ))) := by
          rw [Real.exp_nat_mul, Real.exp_log (div_pos hkm1 hk0)]
      _ ≤ Real.exp (-(((2 : ℕ) : ℝ) * Real.log A)) := by simpa using Real.exp_le_exp.mpr hlog_step
      _ = 1 / A ^ 2 := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hA, one_div]
  have hk2_div : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
    have hcast : 2 * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.mul_div_le k 2
    linarith
  have hexp_le : ((k / 2 : ℕ) : ℝ) * (((k : ℝ) - 1) / (k : ℝ)) ^ (d - 1) ≤
      (k : ℝ) / 2 / A ^ 2 :=
    calc ((k / 2 : ℕ) : ℝ) * (((k : ℝ) - 1) / (k : ℝ)) ^ (d - 1)
        ≤ ((k : ℝ) / 2) * (1 / A ^ 2) := mul_le_mul hk2_div hdecay (by positivity) (by positivity)
      _ = (k : ℝ) / 2 / A ^ 2 := by ring
  refine ⟨hdecay, ?_⟩
  calc (1 + (((k : ℝ) - 1) / (k : ℝ)) ^ (d - 1)) ^ (k / 2)
      ≤ (Real.exp ((((k : ℝ) - 1) / (k : ℝ)) ^ (d - 1))) ^ (k / 2) :=
        pow_le_pow_left₀ (by linarith [show 0 ≤ (((k : ℝ) - 1) / (k : ℝ)) ^ (d - 1) by positivity])
          (by linarith [Real.add_one_le_exp ((((k : ℝ) - 1) / (k : ℝ)) ^ (d - 1))]) _
    _ = Real.exp (((k / 2 : ℕ) : ℝ) * (((k : ℝ) - 1) / (k : ℝ)) ^ (d - 1)) := by
        rw [← Real.exp_nat_mul]
    _ ≤ Real.exp ((k : ℝ) / 2 / A ^ 2) := Real.exp_le_exp.mpr hexp_le

private lemma exp_one_fifth_lt_four_thirds : Real.exp (1 / 5 : ℝ) < 4 / 3 := by
  have hpow : Real.exp (1 / 5 : ℝ) ^ 5 < (4 / 3 : ℝ) ^ 5 := by
    rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num]
    linarith [Real.exp_one_lt_d9, show (2.7182818286 : ℝ) < (4 / 3 : ℝ) ^ 5 by norm_num]
  by_contra hge; push Not at hge; linarith [pow_le_pow_left₀ (by norm_num) hge 5]

private lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  rw [Real.exp_neg] at h1
  have h1u : 0 < 1 - u := by linarith
  have hle : Real.exp u ≤ (1 - u)⁻¹ := (le_inv_comm₀ (Real.exp_pos u) h1u).mpr h1
  have hid : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
  have hdiv : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ h1u]; nlinarith
  linarith

private lemma exp_one_400_le : Real.exp (1 / 400 : ℝ) ≤ 101 / 100 := by
  linarith [exp_sub_one_le_two_mul (by norm_num : (0 : ℝ) ≤ 1 / 400) (by norm_num)]

/-- Linear excess bound `(1 + ((k - 1)/k)^(d - 1))^(k / 2) - 1 ≤ 4 * M / A^2`. -/
theorem one_add_pred_div_pow_half_sub_one_le {d k : ℕ} {A M : ℝ}
    (hd : 1 ≤ d) (hk : 2 ≤ k) (hA : 0 < A) (_hM : 0 < M)
    (hlog : (k : ℝ) * (2 * Real.log A) ≤ (d : ℝ) - 1)
    (hkM : (k : ℝ) ≤ 4 * M) (hu : 2 * M / A ^ 2 ≤ 1 / 2) :
    (1 + (((k : ℝ) - 1) / (k : ℝ)) ^ (d - 1)) ^ (k / 2) - 1 ≤ 4 * M / A ^ 2 := by
  let q : ℝ := (((k : ℝ) - 1) / (k : ℝ)) ^ (d - 1)
  have hq : q ≤ 1 / A ^ 2 := (one_add_pred_div_pow_half_le_exp hd hk hA hlog).1
  have hq0 : 0 ≤ q := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    exact pow_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg k)) _
  have hk2 : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
    have : 2 * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.mul_div_le k 2
    linarith
  have hkq : ((k / 2 : ℕ) : ℝ) * q ≤ 2 * M / A ^ 2 :=
    calc ((k / 2 : ℕ) : ℝ) * q ≤ (4 * M / 2) * (1 / A ^ 2) :=
          mul_le_mul (hk2.trans (by linarith)) hq hq0 (by positivity)
      _ = 2 * M / A ^ 2 := by ring
  have hexp : (1 + q) ^ (k / 2) ≤ Real.exp (2 * M / A ^ 2) :=
    calc (1 + q) ^ (k / 2) ≤ (Real.exp q) ^ (k / 2) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp q]) _
      _ = Real.exp (((k / 2 : ℕ) : ℝ) * q) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (2 * M / A ^ 2) := Real.exp_le_exp.mpr hkq
  have h2 := exp_sub_one_le_two_mul (by positivity : 0 ≤ 2 * M / A ^ 2) hu
  linarith [show 2 * (2 * M / A ^ 2) = 4 * M / A ^ 2 by ring]

/-- Nonnegativity of `P_k^{g_d}(x)` for `g ∈ MemClassD`, `1 ≤ d`, `0 ≤ x`. -/
theorem eval_assocPoly_classD_nn {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d : ℕ}
    (hd : 1 ≤ d) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (assocPoly (g d) k).eval x :=
  eval_assocPoly_nonneg (fun _ h _ ↦ hg.nonneg hd h) hx

/-- Nonnegativity of `P_k^{ψ_d}(x)` for `0 ≤ x`. -/
theorem eval_assocPoly_psiSeq_nn (d k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (assocPoly (psiSeq d) k).eval x :=
  eval_assocPoly_nonneg (fun _ _ _ ↦ by rw [psiSeq_apply]; positivity) hx

/-- Sixth-power convexity inequality `(a + b)^6 ≤ 32 * (a^6 + b^6)`. -/
theorem pow_six_add_le (a b : ℝ) : (a + b) ^ 6 ≤ 32 * (a ^ 6 + b ^ 6) := by
  have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h3 : (a ^ 2 + b ^ 2) ^ 3 ≤ 4 * (a ^ 6 + b ^ 6) := by
    have hsq : 0 ≤ 3 * (a ^ 2 + b ^ 2) * (a ^ 2 - b ^ 2) ^ 2 := by positivity
    linarith
  calc (a + b) ^ 6 = ((a + b) ^ 2) ^ 3 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) h2 3
    _ = 8 * (a ^ 2 + b ^ 2) ^ 3 := by ring
    _ ≤ 32 * (a ^ 6 + b ^ 6) := by linarith

/-- Universal factor bound `(1 + ((k - 1)/k)^(d - 1))^(k / 2) ≤ 4 / 3` under
`8 m log(9m/4) ≤ d - 1`. -/
theorem factor_le_four_thirds_of_eight_mul_log {d k m : ℕ} (hd : 1 ≤ d) (hk2 : 2 ≤ k)
    (hk4m : k ≤ 4 * m) (hm : 2 ≤ m)
    (hlog_m : 8 * (m : ℝ) * Real.log (9 / 4 * (m : ℝ)) ≤ ((d - 1 : ℕ) : ℝ)) :
    (1 + (((k : ℝ) - 1) / (k : ℝ)) ^ (d - 1)) ^ (k / 2) ≤ 4 / 3 := by
  have hk_cast : (k : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hk4m
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog94_nn : 0 ≤ Real.log (9 / 4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have hlog_clean : (k : ℝ) * (2 * Real.log (9 / 4 * (m : ℝ))) ≤ (d : ℝ) - 1 := by
    rw [← nat_cast_pred hd]
    calc (k : ℝ) * (2 * Real.log (9 / 4 * (m : ℝ)))
        ≤ (4 * (m : ℝ)) * (2 * Real.log (9 / 4 * (m : ℝ))) := by gcongr
      _ = 8 * (m : ℝ) * Real.log (9 / 4 * (m : ℝ)) := by ring
      _ ≤ ((d - 1 : ℕ) : ℝ) := hlog_m
  have hE : (k : ℝ) / 2 / (9 / 4 * (m : ℝ)) ^ 2 ≤ 1 / 5 :=
    calc (k : ℝ) / 2 / (9 / 4 * (m : ℝ)) ^ 2
        ≤ (4 * (m : ℝ)) / 2 / (9 / 4 * (m : ℝ)) ^ 2 := by gcongr
      _ = 2 / ((9 / 4 : ℝ) ^ 2 * (m : ℝ)) := by field_simp; ring
      _ ≤ 2 / ((9 / 4 : ℝ) ^ 2 * 2) := by gcongr
      _ ≤ 1 / 5 := by norm_num
  exact (((one_add_pred_div_pow_half_le_exp hd hk2 (by positivity) hlog_clean).2).trans
    (Real.exp_le_exp.mpr hE)).trans exp_one_fifth_lt_four_thirds.le

/-- Asymptotic `4/3`-times-`maxPartProduct` upper bound for any `g ∈ MemClassD` under `8 m log(9m/4)
≤ d - 1`. -/
theorem eval_assocPoly_le_four_thirds_maxPartProduct {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {d k m : ℕ} (hd : 1 ≤ d) (hk2 : 2 ≤ k) (hk4m : k ≤ 4 * m) (hm : 2 ≤ m)
    {r x : ℝ} (hx : 0 ≤ x) (hrk : (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    (hlog : 8 * (m : ℝ) * Real.log (9 / 4 * (m : ℝ)) ≤ ((d - 1 : ℕ) : ℝ)) :
    (assocPoly (g d) k).eval x ≤ 4 / 3 * (maxPartProduct k : ℝ) ^ (d - 1) * r⁻¹ ^ k := by
  have h1 := eval_assocPoly_le_one_add_pow_half_mul_maxPartProduct hg hd (by omega : 1 ≤ k) hx
  have hfac := factor_le_four_thirds_of_eight_mul_log hd hk2 hk4m hm hlog
  have hg1_nn := eval_assocPoly_classD_nn hg le_rfl k hx
  calc (assocPoly (g d) k).eval x
      ≤ (1 + (((k : ℝ) - 1) / (k : ℝ)) ^ (d - 1)) ^ (k / 2) *
          (maxPartProduct k : ℝ) ^ (d - 1) * (assocPoly (g 1) k).eval x := h1
    _ ≤ 4 / 3 * (maxPartProduct k : ℝ) ^ (d - 1) * (assocPoly (g 1) k).eval x := by gcongr
    _ ≤ 4 / 3 * (maxPartProduct k : ℝ) ^ (d - 1) * r⁻¹ ^ k := by gcongr

private lemma dZero_log_extract {k1 k2 d : ℕ} {Q : ℝ} (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hQ : 1 < Q)
    (hd : 1 + (k1 : ℝ) / ((k2 : ℝ) * Real.log (9 / 8)) * Real.log Q ≤ (d : ℝ)) :
    2 ≤ d ∧ Q ^ k1 ≤ (9 / 8 : ℝ) ^ (k2 * (d - 1)) ∧
      8 * (k1 : ℝ) * Real.log Q ≤ (k2 : ℝ) * ((d - 1 : ℕ) : ℝ) := by
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ
  have hk1_pos : (0 : ℝ) < (k1 : ℝ) := by exact_mod_cast hk1
  have hk2_pos : (0 : ℝ) < (k2 : ℝ) := by exact_mod_cast hk2
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by
    have : 0 < (k1 : ℝ) / ((k2 : ℝ) * Real.log (9 / 8)) * Real.log Q :=
      mul_pos (div_pos hk1_pos (mul_pos hk2_pos log_nine_eighths_pos)) hlogQ
    linarith
  have hd2 : 2 ≤ d := by
    by_contra hlt; push Not at hlt
    exact absurd hd_gt1 (not_lt.mpr (by exact_mod_cast (by omega : d ≤ 1)))
  have hlog_d : (k1 : ℝ) * Real.log Q ≤ ((k2 * (d - 1) : ℕ) : ℝ) * Real.log (9 / 8) := by
    have h1 : (k1 : ℝ) / ((k2 : ℝ) * Real.log (9 / 8)) * Real.log Q ≤ (d : ℝ) - 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hk2_pos.le log_nine_eighths_pos.le)
    rw [← nat_cast_pred (by omega : 1 ≤ d)] at h2
    have hne : Real.log (9 / 8 : ℝ) ≠ 0 := log_nine_eighths_pos.ne'
    calc (k1 : ℝ) * Real.log Q
        = ((k1 : ℝ) / ((k2 : ℝ) * Real.log (9 / 8)) * Real.log Q) *
            ((k2 : ℝ) * Real.log (9 / 8)) := by field_simp [hk2_pos.ne']
      _ ≤ ((d - 1 : ℕ) : ℝ) * ((k2 : ℝ) * Real.log (9 / 8)) := h2
      _ = ((k2 * (d - 1) : ℕ) : ℝ) * Real.log (9 / 8) := by push_cast; ring
  have hexp_d : Q ^ k1 ≤ (9 / 8 : ℝ) ^ (k2 * (d - 1)) := by
    have hle := Real.exp_le_exp.mpr hlog_d
    rwa [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hQ),
      Real.exp_log (by norm_num : (0 : ℝ) < 9 / 8)] at hle
  have hlog8 : 8 * (k1 : ℝ) * Real.log Q ≤ (k2 : ℝ) * ((d - 1 : ℕ) : ℝ) := by
    have h1 : (k1 : ℝ) * Real.log Q ≤ (k2 : ℝ) * ((d - 1 : ℕ) : ℝ) * (1 / 8 : ℝ) :=
      calc (k1 : ℝ) * Real.log Q ≤ ((k2 * (d - 1) : ℕ) : ℝ) * Real.log (9 / 8) := hlog_d
        _ = (k2 : ℝ) * ((d - 1 : ℕ) : ℝ) * Real.log (9 / 8) := by push_cast; ring
        _ ≤ (k2 : ℝ) * ((d - 1 : ℕ) : ℝ) * (1 / 8 : ℝ) := by gcongr; exact log_nine_eighths_le
    linarith
  exact ⟨hd2, hexp_d, hlog8⟩

/-- Extracted bounds from `dZeroModZero (3 * m) x r ≤ d`. -/
theorem dZeroModZero_bounds {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r x : ℝ} (hr0 : 0 < r) (hx : 0 < x)
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    {m d : ℕ} (hm : 1 ≤ m) (hd : dZeroModZero (3 * m) x r ≤ (d : ℝ)) :
    2 ≤ d ∧ ((m : ℝ) / (x * r ^ 3)) ^ (2 * m) ≤ (9 / 8 : ℝ) ^ (d - 1) ∧
      16 * (m : ℝ) * Real.log (9 / 4 * (m : ℝ)) ≤ ((d - 1 : ℕ) : ℝ) := by
  have hxr3 : x * r ^ 3 ≤ 4 / 9 := mul_cube_le_four_ninths hg hr0 hx.le hr_bound
  have hxr3_pos : 0 < x * r ^ 3 := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_arg : 9 / 4 * (m : ℝ) ≤ (m : ℝ) / (x * r ^ 3) := by rw [le_div_iff₀ hxr3_pos]; nlinarith
  have hgt1 : 1 < (m : ℝ) / (x * r ^ 3) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlog_eq : Real.log (((3 * m : ℕ) : ℝ) / 3) - Real.log x - 3 * Real.log r =
      Real.log ((m : ℝ) / (x * r ^ 3)) := by
    rw [show (((3 * m : ℕ) : ℝ) / 3) = (m : ℝ) by push_cast; ring,
      Real.log_div hm_pos.ne' hxr3_pos.ne', Real.log_mul hx.ne' (pow_ne_zero 3 hr0.ne'),
      Real.log_pow]; ring
  rw [dZeroModZero_def, hlog_eq] at hd
  have hd_coe : 2 * ((3 * m : ℕ) : ℝ) / (3 * Real.log (9 / 8)) =
      ((2 * m : ℕ) : ℝ) / ((1 : ℕ) * Real.log (9 / 8)) := by
    push_cast; field_simp
  have hd' : 1 + ((2 * m : ℕ) : ℝ) / ((1 : ℕ) * Real.log (9 / 8)) *
      Real.log ((m : ℝ) / (x * r ^ 3)) ≤ (d : ℝ) := by
    rwa [← hd_coe]
  obtain ⟨hd2, hexp, hlog8⟩ := dZero_log_extract (by omega : 1 ≤ 2 * m) le_rfl hgt1 hd'
  simp only [one_mul, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hexp hlog8
  have hlog_m : 16 * (m : ℝ) * Real.log (9 / 4 * (m : ℝ)) ≤ ((d - 1 : ℕ) : ℝ) :=
    calc 16 * (m : ℝ) * Real.log (9 / 4 * (m : ℝ))
        ≤ 16 * (m : ℝ) * Real.log ((m : ℝ) / (x * r ^ 3)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hm_arg) (by positivity)
      _ ≤ ((d - 1 : ℕ) : ℝ) := by linarith
  exact ⟨hd2, hexp, hlog_m⟩

/-- Extracted bounds from `dZeroModOne (3 * m + 1) x r ≤ d`. -/
theorem dZeroModOne_bounds {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r x : ℝ} (hr0 : 0 < r) (hx : 0 < x)
    (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    {m d : ℕ} (hm : 1 ≤ m) (hd : dZeroModOne (3 * m + 1) x r ≤ (d : ℝ)) :
    2 ≤ d ∧ ((m : ℝ) / (x * r ^ 3)) ^ (2 * (3 * m + 1)) ≤ (9 / 8 : ℝ) ^ (3 * (d - 1)) ∧
      16 / 3 * ((3 * m + 1 : ℕ) : ℝ) * Real.log ((m : ℝ) / (x * r ^ 3)) ≤ ((d - 1 : ℕ) : ℝ) ∧
      16 / 3 * ((3 * m + 1 : ℕ) : ℝ) * Real.log (9 / 4 * (m : ℝ)) ≤ ((d - 1 : ℕ) : ℝ) := by
  have hxr3 : x * r ^ 3 ≤ 4 / 9 := mul_cube_le_four_ninths hg hr0 hx.le hr_bound
  have hxr3_pos : 0 < x * r ^ 3 := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_arg : 9 / 4 * (m : ℝ) ≤ (m : ℝ) / (x * r ^ 3) := by rw [le_div_iff₀ hxr3_pos]; nlinarith
  have hgt1 : 1 < (m : ℝ) / (x * r ^ 3) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlog_eq : Real.log ((((3 * m + 1 : ℕ) : ℝ) - 1) / 3) - Real.log x - 3 * Real.log r =
      Real.log ((m : ℝ) / (x * r ^ 3)) := by
    rw [show (((3 * m + 1 : ℕ) : ℝ) - 1) / 3 = (m : ℝ) by push_cast; ring,
      Real.log_div hm_pos.ne' hxr3_pos.ne', Real.log_mul hx.ne' (pow_ne_zero 3 hr0.ne'),
      Real.log_pow]; ring
  rw [dZeroModOne_def, hlog_eq] at hd
  have hd' : 1 + ((2 * (3 * m + 1) : ℕ) : ℝ) / ((3 : ℕ) * Real.log (9 / 8)) *
      Real.log ((m : ℝ) / (x * r ^ 3)) ≤ (d : ℝ) := by simpa [Nat.cast_mul, mul_div_assoc] using hd
  obtain ⟨hd2, hexp, hlog8⟩ :=
    dZero_log_extract (by omega : 1 ≤ 2 * (3 * m + 1)) (by decide : 1 ≤ 3) hgt1 hd'
  have hlog_xr : 16 / 3 * ((3 * m + 1 : ℕ) : ℝ) * Real.log ((m : ℝ) / (x * r ^ 3)) ≤
      ((d - 1 : ℕ) : ℝ) := by push_cast at hlog8 ⊢; linarith
  have hlog_m : 16 / 3 * ((3 * m + 1 : ℕ) : ℝ) * Real.log (9 / 4 * (m : ℝ)) ≤
      ((d - 1 : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hm_arg) (by positivity)).trans
      hlog_xr
  exact ⟨hd2, hexp, hlog_xr, hlog_m⟩

/-- Extracted bounds from `dZeroModTwo (3 * m + 2) x r ≤ d`. -/
theorem dZeroModTwo_bounds {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {r x : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < (logGenSeries (g 1)).radius)
    (hx0 : 0 < x) (hr_bound : ∀ k : ℕ, (assocPoly (g 1) k).eval x ≤ r⁻¹ ^ k)
    {m d : ℕ} (hm : 2 ≤ m) (hx_hi : x < 2 - 12 / (((3 * m + 2 : ℕ) : ℝ) + 4))
    (hd : dZeroModTwo (3 * m + 2) x r ≤ (d : ℝ)) :
    36 ≤ d ∧ 0 < (m : ℝ) / ((m : ℝ) + 1) * (1 / x + 1 / 2) - 1 ∧
      (m : ℝ) / ((m : ℝ) + 1) * (1 / x + 1 / 2) - 1 < 1 / x - 1 / 2 ∧
      3 / ((m : ℝ) / ((m : ℝ) + 1) * (1 / x + 1 / 2) - 1) * (m : ℝ) ^ m /
        (x ^ (m + 1) * r ^ (3 * m + 2)) ≤ (9 / 8 : ℝ) ^ (d - 1) := by
  obtain ⟨hr1, _⟩ := radius_lt_one_and_mul_le_one hg hr0 hrR hr_bound
  have hxr3 : x * r ^ 3 ≤ 4 / 9 := mul_cube_le_four_ninths hg hr0 hx0.le hr_bound
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let eps : ℝ := (m : ℝ) / ((m : ℝ) + 1) * (1 / x + 1 / 2) - 1
  have hx_lt : x < 2 * (m : ℝ) / ((m : ℝ) + 2) := by
    have heq : 2 - 12 / (((3 * m + 2 : ℕ) : ℝ) + 4) = 2 * (m : ℝ) / ((m : ℝ) + 2) := by
      push_cast; field_simp; ring
    linarith
  have heps_pos : 0 < eps := by
    have hnum : 0 < 2 * (m : ℝ) - x * ((m : ℝ) + 2) := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)).mp hx_lt; linarith
    have heq : eps = (2 * (m : ℝ) - x * ((m : ℝ) + 2)) / (2 * x * ((m : ℝ) + 1)) := by
      dsimp only [eps]; field_simp [hx0.ne']; ring
    rw [heq]; positivity
  have heps_lt : eps < 1 / x - 1 / 2 := by
    have hm_lt1 : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hinv : 0 < 1 / x + 1 / 2 := by positivity
    dsimp only [eps]; nlinarith [mul_lt_mul_of_pos_right hm_lt1 hinv]
  have heps_inv : 3 * x < 3 / eps := by
    rw [show 3 * x = 3 / (1 / x) by field_simp [hx0.ne']]
    exact div_lt_div_of_pos_left (by norm_num) heps_pos (by linarith)
  let Q : ℝ := 3 / eps * (m : ℝ) ^ m / (x ^ (m + 1) * r ^ (3 * m + 2))
  have hQ_gt : (243 / 4 : ℝ) < Q := by
    have hbase : (9 / 2 : ℝ) ≤ (m : ℝ) / (x * r ^ 3) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hpow : (81 / 4 : ℝ) ≤ ((m : ℝ) / (x * r ^ 3)) ^ m :=
      calc (81 / 4 : ℝ) = (9 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (9 / 2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
        _ ≤ ((m : ℝ) / (x * r ^ 3)) ^ m := pow_le_pow_left₀ (by norm_num) hbase m
    have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
    have heq : 3 * x * (m : ℝ) ^ m / (x ^ (m + 1) * r ^ (3 * m + 2)) =
        3 * ((m : ℝ) / (x * r ^ 3)) ^ m / r ^ 2 := by
      rw [div_pow, mul_pow, pow_succ x m, pow_add r (3 * m) 2, ← pow_mul r 3 m]
      field_simp [hx0.ne', hr0.ne']
    have hQ1 : 3 * ((m : ℝ) / (x * r ^ 3)) ^ m / r ^ 2 < Q := by
      rw [← heq]; dsimp only [Q]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right heps_inv (pow_pos hm_pos m))
        (by positivity)
    have hQ2 : (243 / 4 : ℝ) ≤ 3 * ((m : ℝ) / (x * r ^ 3)) ^ m / r ^ 2 := by
      calc (243 / 4 : ℝ) = 3 * (81 / 4 : ℝ) / 1 := by norm_num
        _ ≤ 3 * ((m : ℝ) / (x * r ^ 3)) ^ m / r ^ 2 := by gcongr
    linarith
  have harg_eq : (((3 * m + 2 : ℕ) : ℝ) - 2) / (3 * ((3 * m + 2 : ℕ) : ℝ) + 3) *
      (1 / x + 1 / 2) - 1 / 3 = eps / 3 := by
    dsimp only [eps]; push_cast; field_simp [hx0.ne']; ring
  have hlogQ : Real.log Q = Real.log 3 - Real.log eps + (m : ℝ) * Real.log (m : ℝ) -
      ((m + 1 : ℕ) : ℝ) * Real.log x - ((3 * m + 2 : ℕ) : ℝ) * Real.log r := by
    dsimp only [Q]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (pow_ne_zero m hm_pos.ne'),
      Real.log_mul (pow_ne_zero (m + 1) hx0.ne') (pow_ne_zero (3 * m + 2) hr0.ne'),
      Real.log_div (by norm_num) heps_pos.ne', Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  have hlog_eq : -Real.log (eps / 3) + (((3 * m + 2 : ℕ) : ℝ) - 2) / 3 *
      Real.log ((((3 * m + 2 : ℕ) : ℝ) - 2) / 3) - (((3 * m + 2 : ℕ) : ℝ) + 1) / 3 * Real.log x -
      ((3 * m + 2 : ℕ) : ℝ) * Real.log r = Real.log Q := by
    rw [show (((3 * m + 2 : ℕ) : ℝ) - 2) / 3 = (m : ℝ) by push_cast; ring,
      show (((3 * m + 2 : ℕ) : ℝ) + 1) / 3 = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.log_div heps_pos.ne' (by norm_num), hlogQ]; ring
  rw [dZeroModTwo_def, harg_eq, hlog_eq] at hd
  have hQ_gt1 : 1 < Q := by dsimp only [Q] at hQ_gt ⊢; linarith
  have hd' : 1 + ((1 : ℕ) : ℝ) / ((1 : ℕ) * Real.log (9 / 8)) * Real.log Q ≤ (d : ℝ) := by
    simpa only [Nat.cast_one, one_mul] using hd
  obtain ⟨_, hQ_le, _⟩ := dZero_log_extract le_rfl le_rfl hQ_gt1 hd'
  simp only [pow_one, one_mul] at hQ_le
  have hd36 : 36 ≤ d := by
    have hlt : (9 / 8 : ℝ) ^ 34 < (9 / 8 : ℝ) ^ (d - 1) := lt_of_lt_of_le (by norm_num)
      (hQ_gt.le.trans hQ_le)
    have h34 : 34 < d - 1 := by
      by_contra hle; push Not at hle
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9 / 8) hle]
    omega
  exact ⟨hd36, heps_pos, heps_lt, hQ_le⟩

end Papers.arxiv_2207_09409
