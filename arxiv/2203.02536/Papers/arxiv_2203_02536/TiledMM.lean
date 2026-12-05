module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley Smith, Aidan Goldfarb, Chen Ding,
   "Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication",
   arXiv:2203.02536, https://arxiv.org/abs/2203.02536. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02536.TiledMMTrace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Data Movement Distance for Tiled Matrix Multiplication (Theorem 3)

This module proves Theorem 3 (`main.tex:631-636`) of Wesley Smith, Aidan Goldfarb, and Chen Ding,
*Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication*
(`arXiv:2203.02536`, `main.tex` lines 620–637).

## Main results

* `tiledMM_dmd_bounds`: Theorem 3 (`main.tex:631-636`), proving
  `N^4 / D + N^3 * D < traceDmd (tiledMMTrace N D) < 2√3 * N^4 / D + √2 * N^3 * D`
  for all `N ≥ 4` and `D ∣ N` with `1 ≤ D ≤ N`.
* `tiledMM_sqrt_tile_bounds`: optimal-tile (`D = √N`) `Θ(N^{3.5})` specialization.
-/

public section

namespace Papers.arxiv_2203_02536

section TiledMM

private theorem tiledMM_lb_algebra {N D : ℕ} (hN : 4 ≤ N) (hD : 1 ≤ D) (hDN : D ≤ N) :
    (N : ℝ) ^ 4 / (D : ℝ) + (N : ℝ) ^ 3 * (D : ℝ) <
      ((N : ℝ) ^ 3 - (N : ℝ) ^ 2) * (D : ℝ) +
      (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) * Real.sqrt (2 * (D : ℝ)) +
      ((N : ℝ) ^ 3 / (D : ℝ) - (N : ℝ) ^ 2) * (N : ℝ) +
      (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) * Real.sqrt 3 +
      ((N : ℝ) ^ 3 / (D : ℝ) - (N : ℝ) ^ 2) * Real.sqrt ((N : ℝ) * (D : ℝ)) := by
  have hNR : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDNR : (D : ℝ) ≤ (N : ℝ) := by exact_mod_cast hDN
  have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsqrt3 : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  by_cases hD1 : D = 1
  · subst hD1
    have hsqrtN : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    simp only [Nat.cast_one, div_one, sub_self, mul_zero, zero_mul, add_zero, mul_one]
    have hN32 : (0 : ℝ) < (N : ℝ) ^ 3 - (N : ℝ) ^ 2 := by nlinarith
    have hterm : 2 * ((N : ℝ) ^ 3 - (N : ℝ) ^ 2) ≤
        ((N : ℝ) ^ 3 - (N : ℝ) ^ 2) * Real.sqrt (N : ℝ) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsqrtN hN32.le
    nlinarith
  · have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 ≤ D)
    have h1sub : (1 / 2 : ℝ) ≤ 1 - 1 / (D : ℝ) := by
      have : 1 / (D : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hDpos (by norm_num)]; linarith
      linarith
    have hsqrt2D : (2 : ℝ) ≤ Real.sqrt (2 * (D : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hlast_nonneg :
        0 ≤ ((N : ℝ) ^ 3 / (D : ℝ) - (N : ℝ) ^ 2) * Real.sqrt ((N : ℝ) * (D : ℝ)) := by
      have hge : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 / (D : ℝ) := by
        rw [le_div_iff₀ hDpos]; nlinarith
      exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hmul : ((N : ℝ) ^ 3 / (D : ℝ) - (N : ℝ) ^ 2) * (N : ℝ) =
        (N : ℝ) ^ 4 / (D : ℝ) - (N : ℝ) ^ 3 := by
      field_simp [hDpos.ne']
    rw [hmul]
    by_cases hD2eq : D = 2
    · subst hD2eq
      have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
      have h12 : (1 - 1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
      have hN2D : (N : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ 3 := by norm_num; nlinarith
      rw [h12]
      have ht1 : (N : ℝ) ^ 3 * (1 / 2) * 2 ≤
          (N : ℝ) ^ 3 * (1 / 2) * Real.sqrt (2 * ((2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt2D (by positivity)
      have ht2 : (N : ℝ) ^ 3 * (1 / 2) * 1.7 < (N : ℝ) ^ 3 * (1 / 2) * Real.sqrt 3 :=
        mul_lt_mul_of_pos_left hsqrt3 (by positivity)
      linarith
    · have hD3 : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 3 ≤ D)
      have h1sub3 : (2 / 3 : ℝ) ≤ 1 - 1 / (D : ℝ) := by
        have : 1 / (D : ℝ) ≤ 1 / 3 := by rw [div_le_div_iff₀ hDpos (by norm_num)]; linarith
        linarith
      have hsqrt2D3 : (2.4 : ℝ) < Real.sqrt (2 * (D : ℝ)) := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith
      have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
      have hN2D : (N : ℝ) ^ 2 * (D : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith
      have ht1 : (N : ℝ) ^ 3 * (2 / 3) * 2.4 <
          (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) * Real.sqrt (2 * (D : ℝ)) := by
        calc (N : ℝ) ^ 3 * (2 / 3) * 2.4
            ≤ (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) * 2.4 := by
              nlinarith
          _ < (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) * Real.sqrt (2 * (D : ℝ)) :=
              mul_lt_mul_of_pos_left hsqrt2D3 (mul_pos hN3_pos (by linarith))
      have ht2 : (N : ℝ) ^ 3 * (2 / 3) * 1.7 <
          (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) * Real.sqrt 3 := by
        calc (N : ℝ) ^ 3 * (2 / 3) * 1.7
            ≤ (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) * 1.7 := by nlinarith
          _ < (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) * Real.sqrt 3 :=
              mul_lt_mul_of_pos_left hsqrt3 (mul_pos hN3_pos (by linarith))
      linarith

/-- Auxiliary algebraic bound for the `N / D ≥ 3` case of Theorem 3's upper bound. -/
private theorem tiledMM_ub_q_ge_3 {N D : ℝ} (hD1 : 1 ≤ D) (h3DR : 3 * D ≤ N)
    (hsq2_lo : (1.414 : ℝ) < Real.sqrt 2) (hsq3_lo : (1.732 : ℝ) < Real.sqrt 3)
    (hsq3_hi : Real.sqrt 3 < (1.733 : ℝ)) (hB_le : Real.sqrt (D ^ 2 + 4 * D) ≤ D + 2)
    (hsqA_le : Real.sqrt (2 * D + 2) ≤ 0.25 * D + 2.25) :
    (N ^ 3 - N ^ 2) * Real.sqrt (D ^ 2 + 4 * D) +
    N ^ 3 * (1 - 1 / D) * (Real.sqrt (2 * D + 2) + Real.sqrt 3) +
    (N ^ 3 / D - N ^ 2) *
      (Real.sqrt 3 * N + Real.sqrt (min (3 * N ^ 2) (3 * N * D + 2 * D ^ 2))) <
    2 * Real.sqrt 3 * N ^ 4 / D + Real.sqrt 2 * N ^ 3 * D := by
  have hDpos : (0 : ℝ) < D := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hN3_pos : (0 : ℝ) < N ^ 3 := by positivity
  have h1sub_nn : 0 ≤ 1 - 1 / D := by
    rw [sub_nonneg, div_le_one hDpos]; exact hD1
  have hcross_nonneg : 0 ≤ N ^ 3 / D - N ^ 2 := by
    rw [sub_nonneg, le_div_iff₀ hDpos]
    have hDN : D ≤ N := by linarith
    have := mul_le_mul_of_nonneg_left hDN (sq_nonneg N)
    nlinarith
  have hC_cr : Real.sqrt (min (3 * N ^ 2) (3 * N * D + 2 * D ^ 2)) ≤ (1.11 : ℝ) * N := by
    have hineq : 3 * N * D + 2 * D ^ 2 ≤ ((1.11 : ℝ) * N) ^ 2 := by
      have h1 : 3 * N * D ≤ N ^ 2 := by nlinarith
      have h2 : 9 * D ^ 2 ≤ N ^ 2 := by nlinarith
      nlinarith
    calc _ ≤ Real.sqrt (3 * N * D + 2 * D ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ ≤ Real.sqrt (((1.11 : ℝ) * N) ^ 2) := Real.sqrt_le_sqrt hineq
      _ = (1.11 : ℝ) * N := Real.sqrt_sq (by positivity)
  have hCr_mul :
      (N ^ 3 / D - N ^ 2) *
        (Real.sqrt 3 * N + Real.sqrt (min (3 * N ^ 2) (3 * N * D + 2 * D ^ 2))) ≤
      (Real.sqrt 3 + 1.11) * N ^ 4 / D - (Real.sqrt 3 + 1.11) * N ^ 3 := by
    calc _ ≤ (N ^ 3 / D - N ^ 2) * (Real.sqrt 3 * N + (1.11 : ℝ) * N) :=
          mul_le_mul_of_nonneg_left (by linarith) hcross_nonneg
      _ = (Real.sqrt 3 + 1.11) * N ^ 4 / D - (Real.sqrt 3 + 1.11) * N ^ 3 := by
          field_simp [hDpos.ne']
  have hslack : (Real.sqrt 3 - 1.11) * 3 * N ^ 3 ≤ (Real.sqrt 3 - 1.11) * N ^ 4 / D := by
    rw [le_div_iff₀ hDpos]
    have hdiff : 0 < Real.sqrt 3 - (1.11 : ℝ) := by linarith
    have hN3D : 3 * N ^ 3 * D ≤ N ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_left h3DR hN3_pos.le
      linarith [show N ^ 3 * (3 * D) = 3 * N ^ 3 * D by ring,
                show N ^ 3 * N = N ^ 4 by ring]
    have hmul := mul_le_mul_of_nonneg_left hN3D hdiff.le
    linarith [show (Real.sqrt 3 - 1.11) * 3 * N ^ 3 * D =
        (Real.sqrt 3 - 1.11) * (3 * N ^ 3 * D) by ring]
  have hB_est : (N ^ 3 - N ^ 2) * Real.sqrt (D ^ 2 + 4 * D) ≤ N ^ 3 * (D + 2) := by
    have h1 : (N ^ 3 - N ^ 2) * Real.sqrt (D ^ 2 + 4 * D) ≤ N ^ 3 * Real.sqrt (D ^ 2 + 4 * D) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (Real.sqrt_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left hB_le hN3_pos.le)
  have hA_est : N ^ 3 * (1 - 1 / D) * (Real.sqrt (2 * D + 2) + Real.sqrt 3) ≤
      N ^ 3 * ((1 - 1 / D) * ((0.25 : ℝ) * D + 2.25 + 1.733)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) h1sub_nn) hN3_pos.le
  have hquad : (D + 2) + (1 - 1 / D) * ((0.25 : ℝ) * D + 2.25 + 1.733) <
      (4 * Real.sqrt 3 - 2.22) + Real.sqrt 2 * D := by
    have hq_rat : (D + 2) + (1 - 1 / D) * ((0.25 : ℝ) * D + 2.25 + 1.733) <
        (4 * 1.732 - 2.22) + 1.414 * D := by
      rw [← sub_pos]
      have hfrac : ((4 * 1.732 - 2.22) + 1.414 * D) -
          ((D + 2) + (1 - 1 / D) * ((0.25 : ℝ) * D + 2.25 + 1.733)) =
          (0.164 * D ^ 2 - 1.025 * D + 3.983) / D := by
        field_simp [hDpos.ne']; ring
      rw [hfrac]
      apply div_pos _ hDpos
      have hnn := sq_nonneg (D - 3.125)
      nlinarith
    have hmono : (4 * (1.732 : ℝ) - 2.22) + 1.414 * D <
        (4 * Real.sqrt 3 - 2.22) + Real.sqrt 2 * D := by
      have h1 := mul_lt_mul_of_pos_right hsq2_lo hDpos
      linarith
    linarith
  have hmul := mul_lt_mul_of_pos_left hquad hN3_pos
  have hexp : N ^ 3 * ((D + 2) + (1 - 1 / D) * ((0.25 : ℝ) * D + 2.25 + 1.733)) =
      N ^ 3 * (D + 2) + N ^ 3 * ((1 - 1 / D) * ((0.25 : ℝ) * D + 2.25 + 1.733)) := by ring
  have hexp2 : N ^ 3 * ((4 * Real.sqrt 3 - 2.22) + Real.sqrt 2 * D) =
      (Real.sqrt 3 + 1.11) * N ^ 3 + (Real.sqrt 3 - 1.11) * 3 * N ^ 3 +
        Real.sqrt 2 * N ^ 3 * D := by ring
  have hcombine :
      (Real.sqrt 3 + 1.11) * N ^ 4 / D + (Real.sqrt 3 - 1.11) * N ^ 4 / D =
      2 * Real.sqrt 3 * N ^ 4 / D := by ring
  linarith only [hB_est, hA_est, hCr_mul, hslack, hmul, hexp, hexp2, hcombine]

private theorem tiledMM_ub_algebra {N D : ℕ} (hN : 4 ≤ N) (hD : 1 ≤ D) (hdvd : D ∣ N) :
    ((N : ℝ) ^ 3 - (N : ℝ) ^ 2) * Real.sqrt ((D : ℝ) ^ 2 + 4 * (D : ℝ)) +
      (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) * (Real.sqrt (2 * (D : ℝ) + 2) + Real.sqrt 3) +
      ((N : ℝ) ^ 3 / (D : ℝ) - (N : ℝ) ^ 2) *
        (Real.sqrt (3 * (N : ℝ) ^ 2) +
          Real.sqrt (min (3 * (N : ℝ) ^ 2) (3 * (N : ℝ) * (D : ℝ) + 2 * (D : ℝ) ^ 2))) <
      2 * Real.sqrt 3 * (N : ℝ) ^ 4 / (D : ℝ) + Real.sqrt 2 * (N : ℝ) ^ 3 * (D : ℝ) := by
  have hNR : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDN : D ≤ N := Nat.le_of_dvd (by omega) hdvd
  have hDNR : (D : ℝ) ≤ (N : ℝ) := by exact_mod_cast hDN
  have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
  have hsq2_lo : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2_hi : Real.sqrt 2 < (1.415 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq3_lo : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3_hi : Real.sqrt 3 < (1.733 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3N2 : Real.sqrt (3 * (N : ℝ) ^ 2) = Real.sqrt 3 * (N : ℝ) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hNpos.le]
  have hB_le : Real.sqrt ((D : ℝ) ^ 2 + 4 * (D : ℝ)) ≤ (D : ℝ) + 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsqA_le : Real.sqrt (2 * (D : ℝ) + 2) ≤ (0.25 : ℝ) * (D : ℝ) + 2.25 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg ((0.25 : ℝ) * (D : ℝ) - 1.75)]
  have h1sub_nn : 0 ≤ 1 - 1 / (D : ℝ) := by
    have : 1 / (D : ℝ) ≤ 1 := by rw [div_le_one hDpos]; exact hDR
    linarith
  have hcross_nonneg : 0 ≤ (N : ℝ) ^ 3 / (D : ℝ) - (N : ℝ) ^ 2 := by
    rw [sub_nonneg, le_div_iff₀ hDpos]; nlinarith
  rw [h3N2]
  by_cases hD1 : D = 1
  · subst hD1
    have hsq5 : Real.sqrt ((1 : ℝ) ^ 2 + 4) < (2.3 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hC_cr : Real.sqrt (min (3 * (N : ℝ) ^ 2) (3 * (N : ℝ) + 2)) ≤
        Real.sqrt 3 * (N : ℝ) := by
      calc _ ≤ Real.sqrt (3 * (N : ℝ) ^ 2) := Real.sqrt_le_sqrt (min_le_left _ _)
        _ = Real.sqrt 3 * (N : ℝ) := h3N2
    simp only [Nat.cast_one, div_one, sub_self, mul_zero, zero_mul, add_zero, mul_one, one_pow]
    have hB_drop : ((N : ℝ) ^ 3 - (N : ℝ) ^ 2) * Real.sqrt (1 + 4) <
        (N : ℝ) ^ 3 * 2.3 := by
      have h1 : 0 < (N : ℝ) ^ 3 - (N : ℝ) ^ 2 := by nlinarith
      have hsq5' : Real.sqrt (1 + 4) < (2.3 : ℝ) := by simpa using hsq5
      nlinarith
    have hCr_mul : ((N : ℝ) ^ 3 - (N : ℝ) ^ 2) *
        (Real.sqrt 3 * (N : ℝ) +
          Real.sqrt (min (3 * (N : ℝ) ^ 2) (3 * (N : ℝ) + 2))) ≤
        2 * Real.sqrt 3 * (N : ℝ) ^ 4 - 2 * Real.sqrt 3 * (N : ℝ) ^ 3 := by
      have h1 : 0 ≤ (N : ℝ) ^ 3 - (N : ℝ) ^ 2 := by nlinarith
      calc _ ≤ ((N : ℝ) ^ 3 - (N : ℝ) ^ 2) * (Real.sqrt 3 * (N : ℝ) + Real.sqrt 3 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) h1
        _ = 2 * Real.sqrt 3 * (N : ℝ) ^ 4 - 2 * Real.sqrt 3 * (N : ℝ) ^ 3 := by ring
    have hslack : (N : ℝ) ^ 3 * 2.3 <
        2 * Real.sqrt 3 * (N : ℝ) ^ 3 + Real.sqrt 2 * (N : ℝ) ^ 3 := by
      have h1 : (N : ℝ) ^ 3 * 2.3 < (N : ℝ) ^ 3 * (2 * Real.sqrt 3 + Real.sqrt 2) :=
        mul_lt_mul_of_pos_left (by linarith only [hsq2_lo, hsq3_lo]) hN3_pos
      have h2 : (N : ℝ) ^ 3 * (2 * Real.sqrt 3 + Real.sqrt 2) =
          2 * Real.sqrt 3 * (N : ℝ) ^ 3 + Real.sqrt 2 * (N : ℝ) ^ 3 := by ring
      linarith only [h1, h2]
    have hsum_lt :
        ((N : ℝ) ^ 3 - (N : ℝ) ^ 2) * Real.sqrt (1 + 4) +
        ((N : ℝ) ^ 3 - (N : ℝ) ^ 2) *
          (Real.sqrt 3 * (N : ℝ) + Real.sqrt (min (3 * (N : ℝ) ^ 2) (3 * (N : ℝ) + 2))) <
        (N : ℝ) ^ 3 * 2.3 + (2 * Real.sqrt 3 * (N : ℝ) ^ 4 - 2 * Real.sqrt 3 * (N : ℝ) ^ 3) :=
      add_lt_add_of_lt_of_le hB_drop hCr_mul
    calc ((N : ℝ) ^ 3 - (N : ℝ) ^ 2) * Real.sqrt (1 + 4) +
          ((N : ℝ) ^ 3 - (N : ℝ) ^ 2) *
            (Real.sqrt 3 * (N : ℝ) + Real.sqrt (min (3 * (N : ℝ) ^ 2) (3 * (N : ℝ) + 2)))
        < (N : ℝ) ^ 3 * 2.3 + (2 * Real.sqrt 3 * (N : ℝ) ^ 4 - 2 * Real.sqrt 3 * (N : ℝ) ^ 3) :=
          hsum_lt
      _ < (2 * Real.sqrt 3 * (N : ℝ) ^ 3 + Real.sqrt 2 * (N : ℝ) ^ 3) +
            (2 * Real.sqrt 3 * (N : ℝ) ^ 4 - 2 * Real.sqrt 3 * (N : ℝ) ^ 3) := by
          linarith only [hslack]
      _ = 2 * Real.sqrt 3 * (N : ℝ) ^ 4 + Real.sqrt 2 * (N : ℝ) ^ 3 := by ring
  · rcases hdvd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      by_contra h0; have : q = 0 := by omega
      rw [this, mul_zero] at hq; omega
    by_cases hq1 : q = 1
    · subst hq1
      have hDN_eq : D = N := by omega
      subst hDN_eq
      have hzero : (D : ℝ) ^ 3 / (D : ℝ) - (D : ℝ) ^ 2 = 0 := by
        field_simp [hDpos.ne']; ring
      rw [hzero, zero_mul, add_zero]
      have h1sub_eq : (D : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) = (D : ℝ) ^ 3 - (D : ℝ) ^ 2 := by
        field_simp [hDpos.ne']
      rw [h1sub_eq]
      have htarget :
          2 * Real.sqrt 3 * (D : ℝ) ^ 4 / (D : ℝ) + Real.sqrt 2 * (D : ℝ) ^ 3 * (D : ℝ) =
          (D : ℝ) ^ 3 * (2 * Real.sqrt 3 + Real.sqrt 2 * (D : ℝ)) := by
        field_simp [hDpos.ne']
      rw [htarget]
      have hsqB : Real.sqrt ((D : ℝ) ^ 2 + 4 * (D : ℝ)) < (D : ℝ) + 2 := by
        rw [Real.sqrt_lt' (by linarith)]; nlinarith
      have hsub_pos : (0 : ℝ) < (D : ℝ) ^ 3 - (D : ℝ) ^ 2 := by nlinarith
      have hsum_lt :
          ((D : ℝ) ^ 3 - (D : ℝ) ^ 2) * Real.sqrt ((D : ℝ) ^ 2 + 4 * (D : ℝ)) +
          ((D : ℝ) ^ 3 - (D : ℝ) ^ 2) * (Real.sqrt (2 * (D : ℝ) + 2) + Real.sqrt 3) <
          (D : ℝ) ^ 2 * (((D : ℝ) - 1) *
            ((D : ℝ) + 2 + ((0.25 : ℝ) * (D : ℝ) + 2.25) + 1.733)) := by
        have h1 : ((D : ℝ) ^ 3 - (D : ℝ) ^ 2) *
            (Real.sqrt ((D : ℝ) ^ 2 + 4 * (D : ℝ)) +
              Real.sqrt (2 * (D : ℝ) + 2) + Real.sqrt 3) <
            ((D : ℝ) ^ 3 - (D : ℝ) ^ 2) *
              ((D : ℝ) + 2 + ((0.25 : ℝ) * (D : ℝ) + 2.25) + 1.733) :=
          mul_lt_mul_of_pos_left (by linarith) hsub_pos
        linarith
      have hineq : ((D : ℝ) - 1) * ((D : ℝ) + 2 + ((0.25 : ℝ) * (D : ℝ) + 2.25) + 1.733) <
          (D : ℝ) * (2 * Real.sqrt 3 + Real.sqrt 2 * (D : ℝ)) := by
        have hq' : ((D : ℝ) - 1) * ((D : ℝ) + 2 + ((0.25 : ℝ) * (D : ℝ) + 2.25) + 1.733) <
            (D : ℝ) * (2 * 1.732 + 1.414 * (D : ℝ)) := by
          nlinarith [sq_nonneg ((0.4 : ℝ) * (D : ℝ) - 1.6)]
        have hmono : (D : ℝ) * (2 * 1.732 + 1.414 * (D : ℝ)) <
            (D : ℝ) * (2 * Real.sqrt 3 + Real.sqrt 2 * (D : ℝ)) :=
          mul_lt_mul_of_pos_left (by nlinarith) hDpos
        linarith
      have hD2_pos : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
      have := mul_lt_mul_of_pos_left hineq hD2_pos
      linarith
    · by_cases hq2 : q = 2
      · subst hq2
        have hN_eq : (N : ℝ) = 2 * (D : ℝ) := by
          have : N = 2 * D := by omega
          exact_mod_cast this
        have hC_cr :
            Real.sqrt (min (3 * (N : ℝ) ^ 2) (3 * (N : ℝ) * (D : ℝ) + 2 * (D : ℝ) ^ 2)) ≤
              Real.sqrt 2 * (N : ℝ) := by
          have h8 : 3 * (N : ℝ) * (D : ℝ) + 2 * (D : ℝ) ^ 2 = 2 * (N : ℝ) ^ 2 := by
            rw [hN_eq]; ring
          calc _ ≤ Real.sqrt (3 * (N : ℝ) * (D : ℝ) + 2 * (D : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt (min_le_right _ _)
            _ = Real.sqrt (2 * (N : ℝ) ^ 2) := by rw [h8]
            _ = Real.sqrt 2 * (N : ℝ) := by
                rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hNpos.le]
        have hB_est : ((N : ℝ) ^ 3 - (N : ℝ) ^ 2) * Real.sqrt ((D : ℝ) ^ 2 + 4 * (D : ℝ)) ≤
            (N : ℝ) ^ 3 * ((1 - 1 / (2 * (D : ℝ))) * ((D : ℝ) + 2)) := by
          have h1 : (N : ℝ) ^ 3 - (N : ℝ) ^ 2 = (N : ℝ) ^ 3 * (1 - 1 / (2 * (D : ℝ))) := by
            rw [hN_eq]; field_simp [hDpos.ne']
          rw [h1, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hB_le (by
              have : 1 / (2 * (D : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
              linarith)) hN3_pos.le
        have hA_est : (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) *
            (Real.sqrt (2 * (D : ℝ) + 2) + Real.sqrt 3) ≤
            (N : ℝ) ^ 3 * ((1 - 1 / (D : ℝ)) * ((0.25 : ℝ) * (D : ℝ) + 2.25 + 1.733)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith) h1sub_nn) hN3_pos.le
        have hCr_est : ((N : ℝ) ^ 3 / (D : ℝ) - (N : ℝ) ^ 2) *
            (Real.sqrt 3 * (N : ℝ) +
              Real.sqrt (min (3 * (N : ℝ) ^ 2) (3 * (N : ℝ) * (D : ℝ) + 2 * (D : ℝ) ^ 2))) ≤
            (N : ℝ) ^ 3 * (1.733 + 1.415) := by
          have hcoeff : (N : ℝ) ^ 3 / (D : ℝ) - (N : ℝ) ^ 2 = (N : ℝ) ^ 2 := by
            rw [hN_eq]; field_simp [hDpos.ne']; ring
          rw [hcoeff]
          calc (N : ℝ) ^ 2 * (Real.sqrt 3 * (N : ℝ) + _)
              ≤ (N : ℝ) ^ 2 * (Real.sqrt 3 * (N : ℝ) + Real.sqrt 2 * (N : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = (N : ℝ) ^ 3 * (Real.sqrt 3 + Real.sqrt 2) := by ring
            _ ≤ (N : ℝ) ^ 3 * (1.733 + 1.415) :=
                mul_le_mul_of_nonneg_left (by linarith) hN3_pos.le
        have hrhs : 2 * Real.sqrt 3 * (N : ℝ) ^ 4 / (D : ℝ) + Real.sqrt 2 * (N : ℝ) ^ 3 * (D : ℝ) =
            (N : ℝ) ^ 3 * (4 * Real.sqrt 3 + Real.sqrt 2 * (D : ℝ)) := by
          have hND : (N : ℝ) ^ 4 / (D : ℝ) = 2 * (N : ℝ) ^ 3 := by
            rw [hN_eq]; field_simp [hDpos.ne']
          calc 2 * Real.sqrt 3 * (N : ℝ) ^ 4 / (D : ℝ) + Real.sqrt 2 * (N : ℝ) ^ 3 * (D : ℝ)
              = 2 * Real.sqrt 3 * ((N : ℝ) ^ 4 / (D : ℝ)) + Real.sqrt 2 * (N : ℝ) ^ 3 * (D : ℝ) :=
                by ring
            _ = 2 * Real.sqrt 3 * (2 * (N : ℝ) ^ 3) + Real.sqrt 2 * (N : ℝ) ^ 3 * (D : ℝ) := by
                rw [hND]
            _ = _ := by ring
        have hquad : (1 - 1 / (2 * (D : ℝ))) * ((D : ℝ) + 2) +
            (1 - 1 / (D : ℝ)) * ((0.25 : ℝ) * (D : ℝ) + 2.25 + 1.733) + (1.733 + 1.415) <
            4 * Real.sqrt 3 + Real.sqrt 2 * (D : ℝ) := by
          have h2Dpos : (0 : ℝ) < 2 * (D : ℝ) := by linarith
          have hq_rat : (1 - 1 / (2 * (D : ℝ))) * ((D : ℝ) + 2) +
              (1 - 1 / (D : ℝ)) * ((0.25 : ℝ) * (D : ℝ) + 2.25 + 1.733) + (1.733 + 1.415) <
              4 * 1.732 + 1.414 * (D : ℝ) := by
            rw [← sub_pos]
            have hfrac : (4 * 1.732 + 1.414 * (D : ℝ)) -
                ((1 - 1 / (2 * (D : ℝ))) * ((D : ℝ) + 2) +
                  (1 - 1 / (D : ℝ)) * ((0.25 : ℝ) * (D : ℝ) + 2.25 + 1.733) + (1.733 + 1.415)) =
                (0.328 * (D : ℝ) ^ 2 - 2.906 * (D : ℝ) + 9.966) / (2 * (D : ℝ)) := by
              field_simp [hDpos.ne']; ring
            rw [hfrac]
            apply div_pos _ h2Dpos
            have hsq : (D : ℝ) ^ 2 - 8.86 * (D : ℝ) + 19.6249 = ((D : ℝ) - 4.43) ^ 2 := by ring
            have hnn := sq_nonneg ((D : ℝ) - 4.43)
            linarith
          have hmono : 4 * (1.732 : ℝ) + 1.414 * (D : ℝ) <
              4 * Real.sqrt 3 + Real.sqrt 2 * (D : ℝ) := by
            have := mul_lt_mul_of_pos_right hsq2_lo hDpos
            linarith
          linarith
        have hmul := mul_lt_mul_of_pos_left hquad hN3_pos
        linarith
      · have hq3 : 3 ≤ q := by omega
        have h3DR : 3 * (D : ℝ) ≤ (N : ℝ) := by
          have : 3 * D ≤ N := by nlinarith
          exact_mod_cast this
        exact tiledMM_ub_q_ge_3 hDR h3DR hsq2_lo hsq3_lo hsq3_hi hB_le hsqA_le

/-- **Theorem 3 (Tiled Matrix Multiplication DMD, `main.tex:631-636`)**:
for every `N ≥ 4` and tile size `D ∣ N` with `1 ≤ D ≤ N`, the exact Data Movement Distance of
tiled `N × N` matrix multiplication satisfies
`N^4 / D + N^3 * D < traceDmd (tiledMMTrace N D) < 2√3 * N^4 / D + √2 * N^3 * D`. -/
theorem tiledMM_dmd_bounds {N D : ℕ} (hN : 4 ≤ N) (hD : 1 ≤ D) (hdvd : D ∣ N) :
    (N : ℝ) ^ 4 / (D : ℝ) + (N : ℝ) ^ 3 * (D : ℝ) < traceDmd (tiledMMTrace N D) ∧
    traceDmd (tiledMMTrace N D) <
      2 * Real.sqrt 3 * (N : ℝ) ^ 4 / (D : ℝ) + Real.sqrt 2 * (N : ℝ) ^ 3 * (D : ℝ) := by
  have hDpos : 0 < D := by omega
  have hNpos : 0 < N := by omega
  have hDN : D ≤ N := Nat.le_of_dvd hNpos hdvd
  set q := N / D
  have hqD : q * D = N := Nat.div_mul_cancel hdvd
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, zero_mul] at hqD
    omega
  rw [traceDmd_eq_sum_range]
  have hlen : (tiledMMTrace N D).length = 3 * N ^ 3 := tiledMMTrace_length N D
  rw [hlen]
  let f : ℕ → ℝ := fun t ↦
    match prevAccess (tiledMMTrace N D) t with
    | none => 0
    | some s => Real.sqrt (((tiledMMTrace N D).drop s |>.take (t - s + 1)).toFinset.card : ℝ)
  change (N : ℝ) ^ 4 / (D : ℝ) + (N : ℝ) ^ 3 * (D : ℝ) <
      ∑ t ∈ Finset.range (3 * N ^ 3), f t ∧
    ∑ t ∈ Finset.range (3 * N ^ 3), f t < _
  have hbij :
      ∑ t ∈ Finset.range (3 * N ^ 3), f t =
        ∑ jj ∈ Finset.range q, ∑ kk ∈ Finset.range q, ∑ i ∈ Finset.range N,
          ∑ jo ∈ Finset.range D, ∑ ko ∈ Finset.range D,
            (f (tiledPos N D jj kk i jo ko 0) + f (tiledPos N D jj kk i jo ko 1) +
              f (tiledPos N D jj kk i jo ko 2)) := by
    let dom := ((((Finset.range q ×ˢ Finset.range q) ×ˢ Finset.range N) ×ˢ Finset.range D) ×ˢ
      Finset.range D) ×ˢ Finset.range 3
    have hprod :
        ∑ p ∈ dom, f (tiledPos N D p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) =
        ∑ t ∈ Finset.range (3 * N ^ 3), f t := by
      refine Finset.sum_nbij
        (fun p ↦ tiledPos N D p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [dom, Finset.mem_product, Finset.mem_range] at hp ⊢
        exact tiledPos_lt hDpos hdvd hp.1.1.1.1.1 hp.1.1.1.1.2 hp.1.1.1.2 hp.1.1.2 hp.1.2 hp.2
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases p₁ with ⟨⟨⟨⟨⟨jj₁, kk₁⟩, i₁⟩, j₁⟩, k₁⟩, r₁⟩
        rcases p₂ with ⟨⟨⟨⟨⟨jj₂, kk₂⟩, i₂⟩, j₂⟩, k₂⟩, r₂⟩
        simp only [dom, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        dsimp only at heq
        have h1 := (tiledPos_lt_iff (jj₁ := jj₁) (jj₂ := jj₂)
          hp₁.1.1.1.1.2 hp₁.1.1.1.2 hp₁.1.1.2 hp₁.1.2 hp₁.2
          hp₂.1.1.1.1.2 hp₂.1.1.1.2 hp₂.1.1.2 hp₂.1.2 hp₂.2).not.mp (by omega)
        have h2 := (tiledPos_lt_iff (jj₁ := jj₂) (jj₂ := jj₁)
          hp₂.1.1.1.1.2 hp₂.1.1.1.2 hp₂.1.1.2 hp₂.1.2 hp₂.2
          hp₁.1.1.1.1.2 hp₁.1.1.1.2 hp₁.1.1.2 hp₁.1.2 hp₁.2).not.mp (by omega)
        push Not at h1 h2
        have hjj : jj₁ = jj₂ := by omega
        subst hjj
        have hkk : kk₁ = kk₂ := by have := (h1.2 rfl).1; have := (h2.2 rfl).1; omega
        subst hkk
        have hi : i₁ = i₂ := by
          have := ((h1.2 rfl).2 rfl).1; have := ((h2.2 rfl).2 rfl).1; omega
        subst hi
        have hj : j₁ = j₂ := by
          have := (((h1.2 rfl).2 rfl).2 rfl).1; have := (((h2.2 rfl).2 rfl).2 rfl).1; omega
        subst hj
        have hk : k₁ = k₂ := by
          have := ((((h1.2 rfl).2 rfl).2 rfl).2 rfl).1
          have := ((((h2.2 rfl).2 rfl).2 rfl).2 rfl).1; omega
        subst hk
        have hr : r₁ = r₂ := by
          have := ((((h1.2 rfl).2 rfl).2 rfl).2 rfl).2 rfl
          have := ((((h2.2 rfl).2 rfl).2 rfl).2 rfl).2 rfl; omega
        subst hr; rfl
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_range] at ht
        obtain ⟨jj, kk, i, jo, ko, r, hjj, hkk, hi, hjo, hko, hr, hteq⟩ :=
          tiledDecomp hDpos hdvd ht
        refine ⟨(((((jj, kk), i), jo), ko), r), ?_, hteq.symm⟩
        simp only [dom, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨⟨⟨hjj, hkk⟩, hi⟩, hjo⟩, hko⟩, hr⟩
      · intro _ _; rfl
    rw [← hprod]
    simp only [dom, Finset.sum_product]
    apply Finset.sum_congr rfl; intro jj _
    apply Finset.sum_congr rfl; intro kk _
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro jo _
    apply Finset.sum_congr rfl; intro ko _
    simp [Finset.sum_range_succ, add_assoc]
  rw [hbij]
  simp only [Finset.sum_add_distrib]
  have hqR : (q : ℝ) = (N : ℝ) / (D : ℝ) := by
    have hDR : (D : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hDR]; exact_mod_cast hqD
  have hsum_zero_ne : ∀ (M : ℕ) (_ : 0 < M) (c₀ c₁ : ℝ),
      (∑ x ∈ Finset.range M, if x = 0 then c₀ else c₁) = c₀ + ((M : ℝ) - 1) * c₁ := by
    intro M hM c₀ c₁
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hsum_ne_zero : ∀ (M : ℕ) (_ : 0 < M) (c₁ c₀ : ℝ),
      (∑ x ∈ Finset.range M, if x ≠ 0 then c₁ else c₀) = ((M : ℝ) - 1) * c₁ + c₀ := by
    intro M hM c₁ c₀
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    rw [Finset.sum_range_succ']
    simp
  -- 1. Bound B sum (r = 2)
  have hB_bounds :
      ((N : ℝ) ^ 3 - (N : ℝ) ^ 2) * (D : ℝ) ≤
        (∑ jj ∈ Finset.range q, ∑ kk ∈ Finset.range q, ∑ i ∈ Finset.range N,
          ∑ jo ∈ Finset.range D, ∑ ko ∈ Finset.range D, f (tiledPos N D jj kk i jo ko 2)) ∧
      (∑ jj ∈ Finset.range q, ∑ kk ∈ Finset.range q, ∑ i ∈ Finset.range N,
          ∑ jo ∈ Finset.range D, ∑ ko ∈ Finset.range D, f (tiledPos N D jj kk i jo ko 2)) ≤
        ((N : ℝ) ^ 3 - (N : ℝ) ^ 2) * Real.sqrt ((D : ℝ) ^ 2 + 4 * (D : ℝ)) := by
    have hlo_pt : ∀ jj ∈ Finset.range q, ∀ kk ∈ Finset.range q, ∀ i ∈ Finset.range N,
        ∀ jo ∈ Finset.range D, ∀ ko ∈ Finset.range D,
        (if i = 0 then (0 : ℝ) else (D : ℝ)) ≤ f (tiledPos N D jj kk i jo ko 2) ∧
        f (tiledPos N D jj kk i jo ko 2) ≤
          (if i = 0 then (0 : ℝ) else Real.sqrt ((D : ℝ) ^ 2 + 4 * (D : ℝ))) := by
      intro jj hjj kk hkk i hi jo hjo ko hko
      rw [Finset.mem_range] at hjj hkk hi hjo hko
      cases i with
      | zero =>
        simp [f, prevAccess_tiledB_zero hDpos hdvd hjj hkk hNpos hjo hko]
      | succ i' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, f,
          prevAccess_tiledB_succ hDpos hdvd hjj hkk hi hjo hko]
        have hbd := tiledB_rd_bounds hDpos hdvd hjj hkk hi hjo hko
        constructor
        · calc (D : ℝ) = Real.sqrt ((D : ℝ) * (D : ℝ)) := by
                rw [← sq, Real.sqrt_sq (Nat.cast_nonneg D)]
            _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt (by exact_mod_cast hbd.1)
        · apply Real.sqrt_le_sqrt
          have h2 : ((D * D + 4 * D : ℕ) : ℝ) = (D : ℝ) ^ 2 + 4 * (D : ℝ) := by push_cast; ring
          rw [← h2]; exact_mod_cast hbd.2
    have hcount_i : ∀ (c : ℝ),
        (∑ _jj ∈ Finset.range q, ∑ _kk ∈ Finset.range q, ∑ i ∈ Finset.range N,
          ∑ _jo ∈ Finset.range D, ∑ _ko ∈ Finset.range D, if i = 0 then (0 : ℝ) else c) =
        ((N : ℝ) ^ 3 - (N : ℝ) ^ 2) * c := by
      intro c
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
        hsum_zero_ne N hNpos 0 c, zero_add]
      rw [hqR]
      have hDR : (D : ℝ) ≠ 0 := by positivity
      field_simp [hDR]
    constructor
    · rw [← hcount_i (D : ℝ)]
      exact Finset.sum_le_sum fun jj hjj ↦ Finset.sum_le_sum fun kk hkk ↦
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun jo hjo ↦
          Finset.sum_le_sum fun ko hko ↦ (hlo_pt jj hjj kk hkk i hi jo hjo ko hko).1
    · rw [← hcount_i (Real.sqrt ((D : ℝ) ^ 2 + 4 * (D : ℝ)))]
      exact Finset.sum_le_sum fun jj hjj ↦ Finset.sum_le_sum fun kk hkk ↦
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun jo hjo ↦
          Finset.sum_le_sum fun ko hko ↦ (hlo_pt jj hjj kk hkk i hi jo hjo ko hko).2
  -- 2. Bound A sum (r = 1)
  have hA_bounds :
      (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) * Real.sqrt (2 * (D : ℝ)) +
        ((N : ℝ) ^ 3 / (D : ℝ) - (N : ℝ) ^ 2) * (N : ℝ) ≤
        (∑ jj ∈ Finset.range q, ∑ kk ∈ Finset.range q, ∑ i ∈ Finset.range N,
          ∑ jo ∈ Finset.range D, ∑ ko ∈ Finset.range D, f (tiledPos N D jj kk i jo ko 1)) ∧
      (∑ jj ∈ Finset.range q, ∑ kk ∈ Finset.range q, ∑ i ∈ Finset.range N,
          ∑ jo ∈ Finset.range D, ∑ ko ∈ Finset.range D, f (tiledPos N D jj kk i jo ko 1)) ≤
        (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) * Real.sqrt (2 * (D : ℝ) + 2) +
        ((N : ℝ) ^ 3 / (D : ℝ) - (N : ℝ) ^ 2) * Real.sqrt (3 * (N : ℝ) ^ 2) := by
    have hpt : ∀ jj ∈ Finset.range q, ∀ kk ∈ Finset.range q, ∀ i ∈ Finset.range N,
        ∀ jo ∈ Finset.range D, ∀ ko ∈ Finset.range D,
        (if jo ≠ 0 then Real.sqrt (2 * (D : ℝ))
         else if jj ≠ 0 then (N : ℝ) else 0) ≤ f (tiledPos N D jj kk i jo ko 1) ∧
        f (tiledPos N D jj kk i jo ko 1) ≤
        (if jo ≠ 0 then Real.sqrt (2 * (D : ℝ) + 2)
         else if jj ≠ 0 then Real.sqrt (3 * (N : ℝ) ^ 2) else 0) := by
      intro jj hjj kk hkk i hi jo hjo ko hko
      rw [Finset.mem_range] at hjj hkk hi hjo hko
      cases jo with
      | zero =>
        cases jj with
        | zero =>
          simp [f, prevAccess_tiledA_cold hDpos hdvd hkk hi hko]
        | succ jj' =>
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.succ_ne_zero, not_false_eq_true, f,
            prevAccess_tiledA_cross hDpos hdvd hjj hkk hi hko]
          have hbd := tiledA_cross_rd_bounds hDpos hdvd hjj hkk hi hko
          constructor
          · calc (N : ℝ) = Real.sqrt ((N : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg N)).symm
              _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt (by exact_mod_cast hbd.1)
          · exact Real.sqrt_le_sqrt (by exact_mod_cast hbd.2)
      | succ jo' =>
        simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, ↓reduceIte, f,
          prevAccess_tiledA_within hDpos hdvd hjj hkk hi hjo hko]
        have hbd := tiledA_within_rd_bounds hDpos hdvd hjj hkk hi hjo hko
        exact ⟨Real.sqrt_le_sqrt (by exact_mod_cast hbd.1),
          Real.sqrt_le_sqrt (by exact_mod_cast hbd.2)⟩
    have hsumA_tpl : ∀ (c₁ c₂ : ℝ),
        (∑ jj ∈ Finset.range q, ∑ _kk ∈ Finset.range q, ∑ _i ∈ Finset.range N,
          ∑ jo ∈ Finset.range D, ∑ _ko ∈ Finset.range D,
            if jo ≠ 0 then c₁ else if jj ≠ 0 then c₂ else 0) =
        (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) * c₁ + ((N : ℝ) ^ 3 / (D : ℝ) - (N : ℝ) ^ 2) * c₂ := by
      intro c₁ c₂
      have hinner : ∀ jj : ℕ,
          (∑ jo ∈ Finset.range D, ∑ _ko ∈ Finset.range D,
            if jo ≠ 0 then c₁ else if jj ≠ 0 then c₂ else 0) =
          (D : ℝ) * (((D : ℝ) - 1) * c₁ + if jj ≠ 0 then c₂ else 0) := by
        intro jj
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
          hsum_ne_zero D hDpos c₁]
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
        Finset.sum_add_distrib, hsum_ne_zero q hq_pos c₂ 0, add_zero]
      rw [hqR]
      have hDR : (D : ℝ) ≠ 0 := by positivity
      field_simp [hDR]
    constructor
    · rw [← hsumA_tpl (Real.sqrt (2 * (D : ℝ))) (N : ℝ)]
      exact Finset.sum_le_sum fun jj hjj ↦ Finset.sum_le_sum fun kk hkk ↦
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun jo hjo ↦
          Finset.sum_le_sum fun ko hko ↦ (hpt jj hjj kk hkk i hi jo hjo ko hko).1
    · rw [← hsumA_tpl (Real.sqrt (2 * (D : ℝ) + 2)) (Real.sqrt (3 * (N : ℝ) ^ 2))]
      exact Finset.sum_le_sum fun jj hjj ↦ Finset.sum_le_sum fun kk hkk ↦
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun jo hjo ↦
          Finset.sum_le_sum fun ko hko ↦ (hpt jj hjj kk hkk i hi jo hjo ko hko).2
  -- 3. Bound C sum (r = 0)
  have hC_bounds :
      (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) * Real.sqrt 3 +
        ((N : ℝ) ^ 3 / (D : ℝ) - (N : ℝ) ^ 2) * Real.sqrt ((N : ℝ) * (D : ℝ)) ≤
        (∑ jj ∈ Finset.range q, ∑ kk ∈ Finset.range q, ∑ i ∈ Finset.range N,
          ∑ jo ∈ Finset.range D, ∑ ko ∈ Finset.range D, f (tiledPos N D jj kk i jo ko 0)) ∧
      (∑ jj ∈ Finset.range q, ∑ kk ∈ Finset.range q, ∑ i ∈ Finset.range N,
          ∑ jo ∈ Finset.range D, ∑ ko ∈ Finset.range D, f (tiledPos N D jj kk i jo ko 0)) ≤
        (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) * Real.sqrt 3 +
        ((N : ℝ) ^ 3 / (D : ℝ) - (N : ℝ) ^ 2) *
          Real.sqrt (min (3 * (N : ℝ) ^ 2) (3 * (N : ℝ) * (D : ℝ) + 2 * (D : ℝ) ^ 2)) := by
    have hpt : ∀ jj ∈ Finset.range q, ∀ kk ∈ Finset.range q, ∀ i ∈ Finset.range N,
        ∀ jo ∈ Finset.range D, ∀ ko ∈ Finset.range D,
        (if ko ≠ 0 then Real.sqrt 3
         else if kk ≠ 0 then Real.sqrt ((N : ℝ) * (D : ℝ)) else 0) ≤
          f (tiledPos N D jj kk i jo ko 0) ∧
        f (tiledPos N D jj kk i jo ko 0) ≤
        (if ko ≠ 0 then Real.sqrt 3
         else if kk ≠ 0 then
           Real.sqrt (min (3 * (N : ℝ) ^ 2) (3 * (N : ℝ) * (D : ℝ) + 2 * (D : ℝ) ^ 2))
         else 0) := by
      intro jj hjj kk hkk i hi jo hjo ko hko
      rw [Finset.mem_range] at hjj hkk hi hjo hko
      cases ko with
      | zero =>
        cases kk with
        | zero =>
          simp [f, prevAccess_tiledC_cold hDpos hdvd hjj hi hjo]
        | succ kk' =>
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.succ_ne_zero, not_false_eq_true, f,
            prevAccess_tiledC_cross hDpos hdvd hjj hkk hi hjo]
          have hbd := tiledC_cross_rd_bounds hDpos hdvd hjj hkk hi hjo
          constructor
          · exact Real.sqrt_le_sqrt (by exact_mod_cast hbd.1)
          · apply Real.sqrt_le_sqrt
            have hcast : ((min (3 * N ^ 2) (3 * N * D + 2 * D ^ 2) : ℕ) : ℝ) =
                min (3 * (N : ℝ) ^ 2) (3 * (N : ℝ) * (D : ℝ) + 2 * (D : ℝ) ^ 2) := by
              push_cast [Nat.cast_min]; rfl
            rw [← hcast]; exact_mod_cast hbd.2
      | succ ko' =>
        simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, ↓reduceIte, f,
          prevAccess_tiledC_within hDpos hdvd hjj hkk hi hjo hko,
          tiledC_within_rd_eq hDpos hdvd hjj hkk hi hjo hko]
        exact ⟨by norm_num, by norm_num⟩
    have hsumC_tpl : ∀ (c₁ c₂ : ℝ),
        (∑ _jj ∈ Finset.range q, ∑ kk ∈ Finset.range q, ∑ _i ∈ Finset.range N,
          ∑ _jo ∈ Finset.range D, ∑ ko ∈ Finset.range D,
            if ko ≠ 0 then c₁ else if kk ≠ 0 then c₂ else 0) =
        (N : ℝ) ^ 3 * (1 - 1 / (D : ℝ)) * c₁ + ((N : ℝ) ^ 3 / (D : ℝ) - (N : ℝ) ^ 2) * c₂ := by
      intro c₁ c₂
      have hinner : ∀ kk : ℕ,
          (∑ ko ∈ Finset.range D, if ko ≠ 0 then c₁ else if kk ≠ 0 then c₂ else 0) =
          ((D : ℝ) - 1) * c₁ + if kk ≠ 0 then c₂ else 0 := fun kk ↦
        hsum_ne_zero D hDpos c₁ (if kk ≠ 0 then c₂ else 0)
      simp only [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
        Finset.sum_add_distrib, hsum_ne_zero q hq_pos c₂ 0, add_zero]
      rw [hqR]
      have hDR : (D : ℝ) ≠ 0 := by positivity
      field_simp [hDR]
    constructor
    · rw [← hsumC_tpl (Real.sqrt 3) (Real.sqrt ((N : ℝ) * (D : ℝ)))]
      exact Finset.sum_le_sum fun jj hjj ↦ Finset.sum_le_sum fun kk hkk ↦
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun jo hjo ↦
          Finset.sum_le_sum fun ko hko ↦ (hpt jj hjj kk hkk i hi jo hjo ko hko).1
    · rw [← hsumC_tpl (Real.sqrt 3)
        (Real.sqrt (min (3 * (N : ℝ) ^ 2) (3 * (N : ℝ) * (D : ℝ) + 2 * (D : ℝ) ^ 2)))]
      exact Finset.sum_le_sum fun jj hjj ↦ Finset.sum_le_sum fun kk hkk ↦
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun jo hjo ↦
          Finset.sum_le_sum fun ko hko ↦ (hpt jj hjj kk hkk i hi jo hjo ko hko).2
  have hlb := tiledMM_lb_algebra hN hD hDN
  have hub := tiledMM_ub_algebra hN hD hdvd
  constructor <;> linarith

/-- Non-vacuity and optimal-tile specialization of Theorem 3 (`D = √N` for `N = m^2`, `m ≥ 2`):
for `N = m^2` and `D = m`, tiled matrix multiplication achieves `Θ(N^{3.5})` DMD
(`2 * N^{3.5} < traceDmd < (2√3 + √2) * N^{3.5}`), asymptotically strictly improving on naive MM's
`Θ(N^4)`. -/
theorem tiledMM_sqrt_tile_bounds {m : ℕ} (hm : 2 ≤ m) :
    2 * ((m : ℝ) ^ 2) ^ (7 / 2 : ℝ) < traceDmd (tiledMMTrace (m ^ 2) m) ∧
    traceDmd (tiledMMTrace (m ^ 2) m) <
      (2 * Real.sqrt 3 + Real.sqrt 2) * ((m : ℝ) ^ 2) ^ (7 / 2 : ℝ) := by
  have hN : 4 ≤ m ^ 2 := by nlinarith
  have hD : 1 ≤ m := by omega
  have hdvd : m ∣ m ^ 2 := ⟨m, sq m⟩
  have hbd := tiledMM_dmd_bounds hN hD hdvd
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hrpow : ((m : ℝ) ^ 2) ^ (7 / 2 : ℝ) = (m : ℝ) ^ 7 := by
    rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm0.le]
    norm_num
  have h1 : ((m ^ 2 : ℕ) : ℝ) ^ 4 / (m : ℝ) + ((m ^ 2 : ℕ) : ℝ) ^ 3 * (m : ℝ) =
      2 * (m : ℝ) ^ 7 := by
    push_cast; field_simp [hm0.ne']; ring
  have h2 : 2 * Real.sqrt 3 * ((m ^ 2 : ℕ) : ℝ) ^ 4 / (m : ℝ) +
      Real.sqrt 2 * ((m ^ 2 : ℕ) : ℝ) ^ 3 * (m : ℝ) =
      (2 * Real.sqrt 3 + Real.sqrt 2) * (m : ℝ) ^ 7 := by
    push_cast; field_simp [hm0.ne']
  rw [hrpow]
  exact ⟨h1 ▸ hbd.1, h2 ▸ hbd.2⟩

end TiledMM

end Papers.arxiv_2203_02536
