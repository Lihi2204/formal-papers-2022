module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.ScalingBiasTerms

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scaling Bias Higher-Order Quotient Remainder Bounds

This module re-exports `ScalingBiasTerms` (along with `ScalingBiasNormBounds` and
`ScalingBiasHelpers`) and formalizes the pointwise higher-order quotient expansion remainder
estimate `bootstrap_P6_P7_bounds` supporting the asymptotic expansions of
$\mathbb{E}[\bar{c}^2]$, $\mathbb{E}[\bar{c}\,\delta_2]$, and
$\mathbb{E}[\bar{c}(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))]$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.bootstrap_P6_P7_bounds`:
  pointwise remainder bound for the higher-order quotient expansion terms `P6` and `P7`.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:est_cbar2}` (§7.2.5) and `\label{eqn:est_cbar_Fdiff}` (§7.2.7):
  higher-order quotient remainder estimate `bootstrap_P6_P7_bounds`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Higher-Order Quotient Remainder Bounds -/

/-- Remainder bound for the higher-order quotient expansion terms `P6` and `P7`. -/
lemma bootstrap_P6_P7_bounds {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    {B F0 E1 E2 e1 v2 ux C_F C_e C_v : ℝ}
    (hB : 0 < B) (hF0_B : B ≤ F0) (hE2_B : B ^ 2 ≤ E2) (hux0 : 0 ≤ ux)
    (hCF0 : 0 ≤ C_F) (hCe0 : 0 ≤ C_e) (hCv0 : 0 ≤ C_v)
    (he1_eq : e1 = E1 - F0) (hE2_eq : E2 = F0 ^ 2 + 2 * F0 * e1 + v2)
    (hF0_abs : |F0| ≤ C_F * (1 + ux ^ 4))
    (he1_le : |e1| ≤ C_e * (1 + ux ^ 2) * (bsNormMom 2 x + bsNormMom 4 x))
    (hv2_le : |v2| ≤ C_v * (1 + ux ^ 6) * (bsNormMom 2 x + bsNormMom 8 x)) :
    let C_E2 := 256 * C_F ^ 2 * C_e ^ 2 + 8 * C_v ^ 2
    |2 * e1 ^ 2 / F0 + e1 * v2 / F0 ^ 2| + |E1 * (E2 - F0 ^ 2) ^ 2 / (F0 ^ 2 * E2)| ≤
      (32 * B⁻¹ * C_e ^ 2 + 64 * (B ^ 2)⁻¹ * C_e * C_v +
          (B ^ 4)⁻¹ * (12 * C_F * C_E2 + 128 * C_e * C_E2)) *
        (1 + ux ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) := by
  intro C_E2
  have hF0_pos : 0 < F0 := hB.trans_le hF0_B
  have hE2_pos : 0 < E2 := (sq_pos_of_pos hB).trans_le hE2_B
  have h4 : bsNormMom 4 x ≤ bsNormMom 4 x + bsNormMom 32 x :=
    le_add_of_nonneg_right (bsNormMom_nonneg 32 x)
  have h8 : bsNormMom 8 x ≤ bsNormMom 4 x + bsNormMom 32 x :=
    bsNormMom_le_four_add_thirtytwo (by omega) (by omega) x
  have h16 : bsNormMom 16 x ≤ bsNormMom 4 x + bsNormMom 32 x :=
    bsNormMom_le_four_add_thirtytwo (by omega) (by omega) x
  have hbs24_sq : (bsNormMom 2 x + bsNormMom 4 x) ^ 2 ≤ 2 * (bsNormMom 4 x + bsNormMom 8 x) := by
    have h2 := bsNormMom_sq_le 2 x
    have h4sq := bsNormMom_sq_le 4 x
    nlinarith only [h2, h4sq, sq_nonneg (bsNormMom 2 x - bsNormMom 4 x)]
  have hbs28_sq : (bsNormMom 2 x + bsNormMom 8 x) ^ 2 ≤ 2 * (bsNormMom 4 x + bsNormMom 16 x) := by
    have h2 := bsNormMom_sq_le 2 x
    have h8sq := bsNormMom_sq_le 8 x
    nlinarith only [h2, h8sq, sq_nonneg (bsNormMom 2 x - bsNormMom 8 x)]
  have he1_sq_le : e1 ^ 2 ≤ 4 * C_e ^ 2 * (1 + ux ^ 4) * (bsNormMom 4 x + bsNormMom 8 x) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) he1_le 2
    rw [sq_abs, mul_pow, mul_pow] at h1
    have hux2 : (1 + ux ^ 2) ^ 2 ≤ 2 * (1 + ux ^ 4) := by nlinarith only [sq_nonneg (1 - ux ^ 2)]
    calc e1 ^ 2 ≤ C_e ^ 2 * (1 + ux ^ 2) ^ 2 * (bsNormMom 2 x + bsNormMom 4 x) ^ 2 := h1
      _ ≤ C_e ^ 2 * (2 * (1 + ux ^ 4)) * (2 * (bsNormMom 4 x + bsNormMom 8 x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hux2 (sq_nonneg C_e)) hbs24_sq
            (sq_nonneg _) (by positivity)
      _ = 4 * C_e ^ 2 * (1 + ux ^ 4) * (bsNormMom 4 x + bsNormMom 8 x) := by ring
  have hux4 : 1 + ux ^ 4 ≤ 2 * (1 + ux ^ 16) := by
    have := pow_le_one_add_pow_of_le hux0 (by omega : 4 ≤ 16)
    linarith only [this, pow_nonneg hux0 16]
  have ht1 : |2 * e1 ^ 2 / F0| ≤
      (32 * B⁻¹ * C_e ^ 2) * (1 + ux ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) := by
    rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_sq, abs_of_pos hF0_pos, div_eq_inv_mul]
    have hm := mul_le_mul (inv_anti₀ hB hF0_B) (mul_le_mul_of_nonneg_left he1_sq_le zero_le_two)
      (by positivity) (by positivity)
    have hcoef : 0 ≤ B⁻¹ * (2 * (4 * C_e ^ 2)) := by positivity
    have hmul_b := mul_le_mul (mul_le_mul_of_nonneg_left hux4 hcoef) (add_le_add h4 h8)
      (add_nonneg (bsNormMom_nonneg 4 x) (bsNormMom_nonneg 8 x)) (by positivity)
    calc F0⁻¹ * (2 * e1 ^ 2)
        ≤ B⁻¹ * (2 * (4 * C_e ^ 2 * (1 + ux ^ 4) * (bsNormMom 4 x + bsNormMom 8 x))) := hm
      _ = B⁻¹ * (2 * (4 * C_e ^ 2)) * (1 + ux ^ 4) * (bsNormMom 4 x + bsNormMom 8 x) := by ring
      _ ≤ B⁻¹ * (2 * (4 * C_e ^ 2)) * (2 * (1 + ux ^ 16)) *
            (2 * (bsNormMom 4 x + bsNormMom 32 x)) := hmul_b.trans_eq (by ring)
      _ = (32 * B⁻¹ * C_e ^ 2) * (1 + ux ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) := by ring
  have ht2 : |e1 * v2 / F0 ^ 2| ≤
      (64 * (B ^ 2)⁻¹ * C_e * C_v) * (1 + ux ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) := by
    rw [abs_div, abs_mul, abs_sq, div_eq_inv_mul]
    have hdiv := inv_anti₀ (sq_pos_of_pos hB) (pow_le_pow_left₀ hB.le hF0_B 2)
    have h26 := one_add_pow_mul_one_add_pow_le hux0 2 6
    rw [show (2 + 6 : ℕ) = 8 by rfl] at h26
    have hux8 : 1 + ux ^ 8 ≤ 2 * (1 + ux ^ 16) := by
      have := pow_le_one_add_pow_of_le hux0 (by omega : 8 ≤ 16)
      linarith only [this, pow_nonneg hux0 16]
    have hbs_prod : (bsNormMom 2 x + bsNormMom 4 x) * (bsNormMom 2 x + bsNormMom 8 x) ≤
        8 * (bsNormMom 4 x + bsNormMom 32 x) := by
      have hab : (bsNormMom 2 x + bsNormMom 4 x) * (bsNormMom 2 x + bsNormMom 8 x) ≤
          (bsNormMom 2 x + bsNormMom 4 x) ^ 2 + (bsNormMom 2 x + bsNormMom 8 x) ^ 2 := by
        nlinarith only [sq_nonneg ((bsNormMom 2 x + bsNormMom 4 x) -
          (bsNormMom 2 x + bsNormMom 8 x))]
      linarith only [hab, hbs24_sq, hbs28_sq, h4, h8, h16]
    have hstep := mul_le_mul hdiv
      (mul_le_mul he1_le hv2_le (abs_nonneg _)
        (mul_nonneg (mul_nonneg hCe0 (by positivity))
          (add_nonneg (bsNormMom_nonneg 2 x) (bsNormMom_nonneg 4 x))))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    calc (F0 ^ 2)⁻¹ * (|e1| * |v2|)
        ≤ (B ^ 2)⁻¹ * (C_e * C_v) * ((1 + ux ^ 2) * (1 + ux ^ 6)) *
            ((bsNormMom 2 x + bsNormMom 4 x) * (bsNormMom 2 x + bsNormMom 8 x)) :=
          hstep.trans_eq (by ring)
      _ ≤ (B ^ 2)⁻¹ * (C_e * C_v) * (8 * (1 + ux ^ 16)) *
            (8 * (bsNormMom 4 x + bsNormMom 32 x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [h26, hux8]) (by positivity))
            hbs_prod
            (mul_nonneg (add_nonneg (bsNormMom_nonneg 2 x) (bsNormMom_nonneg 4 x))
              (add_nonneg (bsNormMom_nonneg 2 x) (bsNormMom_nonneg 8 x)))
            (by positivity)
      _ = (64 * (B ^ 2)⁻¹ * C_e * C_v) * (1 + ux ^ 16) *
            (bsNormMom 4 x + bsNormMom 32 x) := by ring
  have hP6 : |2 * e1 ^ 2 / F0 + e1 * v2 / F0 ^ 2| ≤
      (32 * B⁻¹ * C_e ^ 2 + 64 * (B ^ 2)⁻¹ * C_e * C_v) *
        (1 + ux ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) :=
    ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
  have hE2_sq : |(E2 - F0 ^ 2) ^ 2| ≤
      C_E2 * (1 + ux ^ 12) * (bsNormMom 4 x + bsNormMom 8 x + bsNormMom 16 x) := by
    have hid : E2 - F0 ^ 2 = 2 * F0 * e1 + v2 := by linarith
    have hsq : (E2 - F0 ^ 2) ^ 2 ≤ 8 * F0 ^ 2 * e1 ^ 2 + 2 * v2 ^ 2 := by
      rw [hid]; nlinarith only [sq_nonneg (2 * F0 * e1 - v2)]
    have hF0_sq : F0 ^ 2 ≤ 2 * C_F ^ 2 * (1 + ux ^ 8) := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hF0_abs 2
      rw [sq_abs, mul_pow] at h
      have hux4' : (1 + ux ^ 4) ^ 2 ≤ 2 * (1 + ux ^ 8) := by nlinarith only [sq_nonneg (1 - ux ^ 4)]
      exact h.trans ((mul_le_mul_of_nonneg_left hux4' (sq_nonneg C_F)).trans_eq (by ring))
    have h84 := one_add_pow_mul_one_add_pow_le hux0 8 4
    have htA : 8 * F0 ^ 2 * e1 ^ 2 ≤
        256 * C_F ^ 2 * C_e ^ 2 * (1 + ux ^ 12) * (bsNormMom 4 x + bsNormMom 8 x) := by
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hF0_sq (by norm_num : (0 : ℝ) ≤ 8))
        he1_sq_le (sq_nonneg e1) (by positivity)
      calc 8 * F0 ^ 2 * e1 ^ 2
          ≤ 64 * C_F ^ 2 * C_e ^ 2 * ((1 + ux ^ 8) * (1 + ux ^ 4)) *
              (bsNormMom 4 x + bsNormMom 8 x) := hm.trans_eq (by ring)
        _ ≤ 64 * C_F ^ 2 * C_e ^ 2 * (4 * (1 + ux ^ 12)) * (bsNormMom 4 x + bsNormMom 8 x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h84 (by positivity))
              (add_nonneg (bsNormMom_nonneg 4 x) (bsNormMom_nonneg 8 x))
        _ = 256 * C_F ^ 2 * C_e ^ 2 * (1 + ux ^ 12) * (bsNormMom 4 x + bsNormMom 8 x) := by ring
    have hv2_sq : v2 ^ 2 ≤ 4 * C_v ^ 2 * (1 + ux ^ 12) * (bsNormMom 4 x + bsNormMom 16 x) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hv2_le 2
      rw [sq_abs, mul_pow, mul_pow] at h1
      have hux6 : (1 + ux ^ 6) ^ 2 ≤ 2 * (1 + ux ^ 12) := by nlinarith only [sq_nonneg (1 - ux ^ 6)]
      calc v2 ^ 2 ≤ C_v ^ 2 * (1 + ux ^ 6) ^ 2 * (bsNormMom 2 x + bsNormMom 8 x) ^ 2 := h1
        _ ≤ C_v ^ 2 * (2 * (1 + ux ^ 12)) * (2 * (bsNormMom 4 x + bsNormMom 16 x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hux6 (sq_nonneg C_v)) hbs28_sq
              (sq_nonneg _) (by positivity)
        _ = 4 * C_v ^ 2 * (1 + ux ^ 12) * (bsNormMom 4 x + bsNormMom 16 x) := by ring
    rw [abs_of_nonneg (sq_nonneg _)]
    have hb1 : bsNormMom 4 x + bsNormMom 8 x ≤ bsNormMom 4 x + bsNormMom 8 x + bsNormMom 16 x :=
      le_add_of_nonneg_right (bsNormMom_nonneg 16 x)
    have hb2 : bsNormMom 4 x + bsNormMom 16 x ≤ bsNormMom 4 x + bsNormMom 8 x + bsNormMom 16 x := by
      linarith [bsNormMom_nonneg (d := d) (n := n) 8 x]
    have hm1 := mul_le_mul_of_nonneg_left hb1
      (by positivity : 0 ≤ 256 * C_F ^ 2 * C_e ^ 2 * (1 + ux ^ 12))
    have hm2 := mul_le_mul_of_nonneg_left hb2 (by positivity : 0 ≤ 8 * C_v ^ 2 * (1 + ux ^ 12))
    dsimp [C_E2]; linarith only [hsq, htA, hv2_sq, hm1, hm2]
  have hP7 : |E1 * (E2 - F0 ^ 2) ^ 2 / (F0 ^ 2 * E2)| ≤
      ((B ^ 4)⁻¹ * (12 * C_F * C_E2 + 128 * C_e * C_E2)) *
        (1 + ux ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) := by
    have hden_ge : B ^ 4 ≤ F0 ^ 2 * E2 :=
      (show B ^ 4 = B ^ 2 * B ^ 2 by ring).symm ▸
        mul_le_mul (pow_le_pow_left₀ hB.le hF0_B 2) hE2_B (by positivity) (sq_nonneg _)
    rw [abs_div, abs_mul, abs_of_pos (mul_pos (sq_pos_of_pos hF0_pos) hE2_pos), div_eq_inv_mul]
    have hdiv := inv_anti₀ (pow_pos hB 4) hden_ge
    have hE1_le : |E1| ≤
        C_F * (1 + ux ^ 4) + C_e * (1 + ux ^ 2) * (bsNormMom 2 x + bsNormMom 4 x) := by
      rw [show E1 = F0 + e1 by linarith]
      exact (abs_add_le _ _).trans (add_le_add hF0_abs he1_le)
    have h412 := one_add_pow_mul_one_add_pow_le hux0 4 12
    have h212 := one_add_pow_mul_one_add_pow_le hux0 2 12
    rw [show (2 + 12 : ℕ) = 14 by rfl] at h212
    have hux14 : 1 + ux ^ 14 ≤ 2 * (1 + ux ^ 16) := by
      have := pow_le_one_add_pow_of_le hux0 (by omega : 14 ≤ 16)
      linarith only [this, pow_nonneg hux0 16]
    have hbs_sum : bsNormMom 4 x + bsNormMom 8 x + bsNormMom 16 x ≤
        3 * (bsNormMom 4 x + bsNormMom 32 x) := by linarith only [h4, h8, h16]
    have hbs_prod : (bsNormMom 2 x + bsNormMom 4 x) *
        (bsNormMom 4 x + bsNormMom 8 x + bsNormMom 16 x) ≤
        16 * (bsNormMom 4 x + bsNormMom 32 x) := by
      have hsq : (bsNormMom 2 x + bsNormMom 4 x) *
          (bsNormMom 4 x + bsNormMom 8 x + bsNormMom 16 x) ≤
          (bsNormMom 2 x + bsNormMom 4 x) ^ 2 +
            (bsNormMom 4 x + bsNormMom 8 x + bsNormMom 16 x) ^ 2 := by
        nlinarith only [sq_nonneg ((bsNormMom 2 x + bsNormMom 4 x) -
          (bsNormMom 4 x + bsNormMom 8 x + bsNormMom 16 x))]
      have hs2 : (bsNormMom 4 x + bsNormMom 8 x + bsNormMom 16 x) ^ 2 ≤
          3 * (bsNormMom 8 x + bsNormMom 16 x + bsNormMom 32 x) := by
        have hs4 := bsNormMom_sq_le 4 x
        have hs8 := bsNormMom_sq_le 8 x
        have hs16 := bsNormMom_sq_le 16 x
        nlinarith only [hs4, hs8, hs16, sq_nonneg (bsNormMom 4 x - bsNormMom 8 x),
          sq_nonneg (bsNormMom 8 x - bsNormMom 16 x),
          sq_nonneg (bsNormMom 16 x - bsNormMom 4 x)]
      linarith only [hsq, hbs24_sq, hs2, h4, h8, h16, bsNormMom_nonneg 4 x, bsNormMom_nonneg 32 x]
    have hm := mul_le_mul hE1_le hE2_sq (abs_nonneg _)
      (add_nonneg (mul_nonneg hCF0 (by positivity))
        (mul_nonneg (mul_nonneg hCe0 (by positivity))
          (add_nonneg (bsNormMom_nonneg 2 x) (bsNormMom_nonneg 4 x))))
    rw [add_mul] at hm
    have hA : C_F * (1 + ux ^ 4) *
        (C_E2 * (1 + ux ^ 12) * (bsNormMom 4 x + bsNormMom 8 x + bsNormMom 16 x)) ≤
        12 * C_F * C_E2 * (1 + ux ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) := by
      calc C_F * (1 + ux ^ 4) *
            (C_E2 * (1 + ux ^ 12) * (bsNormMom 4 x + bsNormMom 8 x + bsNormMom 16 x))
          = C_F * C_E2 * ((1 + ux ^ 4) * (1 + ux ^ 12)) *
              (bsNormMom 4 x + bsNormMom 8 x + bsNormMom 16 x) := by ring
        _ ≤ C_F * C_E2 * (4 * (1 + ux ^ 16)) * (3 * (bsNormMom 4 x + bsNormMom 32 x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h412 (by positivity)) hbs_sum
              (add_nonneg (add_nonneg (bsNormMom_nonneg 4 x) (bsNormMom_nonneg 8 x))
                (bsNormMom_nonneg 16 x))
              (by positivity)
        _ = 12 * C_F * C_E2 * (1 + ux ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) := by ring
    have hB2 : C_e * (1 + ux ^ 2) * (bsNormMom 2 x + bsNormMom 4 x) *
        (C_E2 * (1 + ux ^ 12) * (bsNormMom 4 x + bsNormMom 8 x + bsNormMom 16 x)) ≤
        128 * C_e * C_E2 * (1 + ux ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) := by
      calc C_e * (1 + ux ^ 2) * (bsNormMom 2 x + bsNormMom 4 x) *
            (C_E2 * (1 + ux ^ 12) * (bsNormMom 4 x + bsNormMom 8 x + bsNormMom 16 x))
          = C_e * C_E2 * ((1 + ux ^ 2) * (1 + ux ^ 12)) *
              ((bsNormMom 2 x + bsNormMom 4 x) *
                (bsNormMom 4 x + bsNormMom 8 x + bsNormMom 16 x)) := by ring
        _ ≤ C_e * C_E2 * (8 * (1 + ux ^ 16)) * (16 * (bsNormMom 4 x + bsNormMom 32 x)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (by linarith only [h212, hux14]) (by positivity))
              hbs_prod
              (mul_nonneg (add_nonneg (bsNormMom_nonneg 2 x) (bsNormMom_nonneg 4 x))
                (add_nonneg (add_nonneg (bsNormMom_nonneg 4 x) (bsNormMom_nonneg 8 x))
                  (bsNormMom_nonneg 16 x)))
              (by positivity)
        _ = 128 * C_e * C_E2 * (1 + ux ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) := by ring
    have hstep := mul_le_mul hdiv (hm.trans (add_le_add hA hB2)) (by positivity) (by positivity)
    exact hstep.trans_eq (by ring)
  exact (add_le_add hP6 hP7).trans_eq (by ring)

end Papers.arxiv_2208_07996
