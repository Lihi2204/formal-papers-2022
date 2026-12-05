module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jebalia, Abderrazek Karoui, "A
   Stable Jacobi polynomials based least squares regression estimator associated with an ANOVA
   decomposition model", arXiv:2208.02891, https://arxiv.org/abs/2208.02891. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02891.Defs
public import Papers.arxiv_2208_02891.WeightedSobolev

import Papers.arxiv_2208_02891.BesselSobolev1D
import Papers.arxiv_2208_02891.JacobiDyadicSobolev
import Papers.arxiv_2208_02891.JacobiEstimates
import Papers.arxiv_2208_02891.JacobiSobolevDecay
import TauCeti.Analysis.PSeries
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Multivariate `L²` Bessel–Sobolev Inequality (`arXiv:2208.02891`)

This module lifts the 1D weighted Sobolev-to-Jacobi coefficient bound from `JacobiDyadicSobolev`
(`tsum_rpow_norm_sq_jacobi_le`) to arbitrary dimension `d` for `α ≥ 0` and `r > 1/2`, yielding
`tsum_prod_rpow_norm_sq_jacobiCoeff_le`. This handles the boundary regime
`α + 1/2 - (s + d/2) = -1` (where `α > 1/2 ≥ 0`) in Theorem 3 (`\label{th:quality}`, Section 6).

## Main declarations

* `Papers.arxiv_2208_02891.tsum_prod_rpow_norm_sq_jacobiCoeff_le`: multivariate `L²`
  Bessel–Sobolev inequality for `α ≥ 0` and `r > 1/2`.
-/

public section

namespace Papers.arxiv_2208_02891

open scoped BigOperators Nat
open MeasureTheory Polynomial

noncomputable section

private lemma summable_jacobiFourier1D_weight_nat {α r : ℝ} (hα : -(1 / 2 : ℝ) ≤ α)
    (l : ℤ) :
    Summable (fun k : ℕ ↦ (1 + (k : ℝ)) ^ (2 * r) * ‖jacobiFourier1D α k l‖ ^ 2) := by
  have hα' : -1 < α := by linarith
  rcases eq_or_ne l 0 with rfl | hl_ne
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    rw [jacobiFourier1D_zero_right hα' k, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    simp
  · let m : ℕ := l.natAbs
    have hm_pos : 1 ≤ m := Int.natAbs_pos.mpr hl_ne
    let a : ℝ := Real.pi * (m : ℝ)
    have ha_pos : 0 < a := mul_pos Real.pi_pos (Nat.cast_pos.mpr hm_pos)
    have hnorm_symm : ∀ k : ℕ, ‖jacobiFourier1D α k l‖ = ‖jacobiFourier1D α k (m : ℤ)‖ := by
      intro k
      rcases le_or_gt 0 l with hl0 | hl0
      · have heq : (m : ℤ) = l := Int.natAbs_of_nonneg hl0
        rw [heq]
      · have heq : l = -((m : ℤ)) := by
          have := Int.ofNat_natAbs_of_nonpos hl0.le
          dsimp [m]; omega
        rw [heq, jacobiFourier1D_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    let C₀ : ℝ := Real.pi * 2 ^ (-(2 * α + 1))
    have hC₀_pos : 0 < C₀ := by positivity
    let b : ℕ → ℝ := fun k ↦
      C₀ * ((1 + (k : ℝ)) ^ (2 * r) * (2 * (k : ℝ) + 2 * α + 1) *
        (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) *
        (a ^ (2 * k) / Real.Gamma ((k : ℝ) + α + 3 / 2) ^ 2))
    have hb_pos : ∀ k : ℕ, 1 ≤ k → 0 < b k := fun k hk ↦ by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h2k : 0 < 2 * (k : ℝ) + 2 * α + 1 := by linarith
      have hG1 : 0 < Real.Gamma ((k : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hG2 : 0 < Real.Gamma ((k : ℝ) + 2 * α + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hG3 : 0 < Real.Gamma ((k : ℝ) + α + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
      dsimp [b]; positivity
    have hb_bound : ∀ k : ℕ, 1 ≤ k →
        (1 + (k : ℝ)) ^ (2 * r) * ‖jacobiFourier1D α k l‖ ^ 2 ≤ b k := by
      intro k hk
      rw [hnorm_symm k, jacobiFourier1D_def]
      have hx_pos : 0 < 2 * Real.pi * (m : ℝ) := by positivity
      have hid := integral_exp_mul_pTilde_mul_wAlpha hα k (Or.inl hk) hx_pos
      have hid' : ∫ y in (-1 : ℝ)..1,
          Complex.exp (Complex.I * ((2 * Real.pi * ((m : ℤ) : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
            (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ) =
          ∫ y in (-1 : ℝ)..1,
            Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
              (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ) := by rfl
      rw [hid', hid]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hG1 : 0 < Real.Gamma ((k : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hG2 : 0 < Real.Gamma ((k : ℝ) + 2 * α + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hG3 : 0 < Real.Gamma ((k : ℝ) + α + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hbes := abs_besselJ_le_abs_rpow_div_Gamma (μ := (k : ℝ) + α + 1 / 2)
        (by linarith) (2 * Real.pi * (m : ℝ))
      rw [abs_of_pos hx_pos,
        show (k : ℝ) + α + 1 / 2 + 1 = (k : ℝ) + α + 3 / 2 by ring] at hbes
      have hdiv_bes : |Real.besselJ ((k : ℝ) + α + 1 / 2) (2 * Real.pi * (m : ℝ))| /
            (2 * Real.pi * (m : ℝ)) ^ (α + 1 / 2) =
          (2 * Real.pi * (m : ℝ)) ^ (-(α + 1 / 2)) *
            |Real.besselJ ((k : ℝ) + α + 1 / 2) (2 * Real.pi * (m : ℝ))| := by
        rw [div_eq_inv_mul, ← Real.rpow_neg hx_pos.le]
      have hnorm_pt : ‖Complex.I ^ k * (Real.sqrt Real.pi : ℂ) *
            (Real.sqrt (2 * (k : ℝ) + 2 * α + 1) : ℂ) *
            (Real.sqrt (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) : ℂ) *
            ((Real.besselJ ((k : ℝ) + α + 1 / 2) (2 * Real.pi * (m : ℝ)) /
              (2 * Real.pi * (m : ℝ)) ^ (α + 1 / 2) : ℝ) : ℂ)‖ ≤
          Real.sqrt Real.pi * Real.sqrt (2 * (k : ℝ) + 2 * α + 1) *
            Real.sqrt (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) *
            ((2 * Real.pi * (m : ℝ)) ^ (-(α + 1 / 2)) *
              ((2 * Real.pi * (m : ℝ)) ^ ((k : ℝ) + α + 1 / 2) /
                (2 ^ ((k : ℝ) + α + 1 / 2) * Real.Gamma ((k : ℝ) + α + 3 / 2)))) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
          Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos hx_pos _), hdiv_bes]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hbes (Real.rpow_nonneg hx_pos.le _)) (by positivity)
      have hsimp : (2 * Real.pi * (m : ℝ)) ^ (-(α + 1 / 2)) *
            ((2 * Real.pi * (m : ℝ)) ^ ((k : ℝ) + α + 1 / 2) /
              (2 ^ ((k : ℝ) + α + 1 / 2) * Real.Gamma ((k : ℝ) + α + 3 / 2))) =
          2 ^ (-(α + 1 / 2)) * a ^ k / Real.Gamma ((k : ℝ) + α + 3 / 2) := by
        have hx_pow : (2 * Real.pi * (m : ℝ)) ^ (-(α + 1 / 2)) *
            (2 * Real.pi * (m : ℝ)) ^ ((k : ℝ) + α + 1 / 2) =
            (2 * Real.pi * (m : ℝ)) ^ (k : ℝ) := by
          rw [← Real.rpow_add hx_pos]; congr 1; ring
        have h2_pow : (2 : ℝ) ^ ((k : ℝ) + α + 1 / 2) =
            2 ^ (k : ℝ) * 2 ^ (α + 1 / 2) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        have hdiv : (2 * Real.pi * (m : ℝ)) ^ (k : ℝ) / 2 ^ (k : ℝ) = a ^ k := by
          rw [← Real.div_rpow hx_pos.le zero_le_two,
            show 2 * Real.pi * (m : ℝ) / 2 = a by dsimp [a]; ring, Real.rpow_natCast]
        have h2neg : (2 : ℝ) ^ (-(α + 1 / 2)) = (2 ^ (α + 1 / 2))⁻¹ :=
          Real.rpow_neg zero_le_two _
        calc (2 * Real.pi * (m : ℝ)) ^ (-(α + 1 / 2)) *
              ((2 * Real.pi * (m : ℝ)) ^ ((k : ℝ) + α + 1 / 2) /
                (2 ^ ((k : ℝ) + α + 1 / 2) * Real.Gamma ((k : ℝ) + α + 3 / 2)))
            = ((2 * Real.pi * (m : ℝ)) ^ (-(α + 1 / 2)) *
                (2 * Real.pi * (m : ℝ)) ^ ((k : ℝ) + α + 1 / 2)) /
                (2 ^ ((k : ℝ) + α + 1 / 2) * Real.Gamma ((k : ℝ) + α + 3 / 2)) := by ring
          _ = (2 * Real.pi * (m : ℝ)) ^ (k : ℝ) /
                (2 ^ (k : ℝ) * 2 ^ (α + 1 / 2) * Real.Gamma ((k : ℝ) + α + 3 / 2)) := by
              rw [hx_pow, h2_pow]
          _ = ((2 * Real.pi * (m : ℝ)) ^ (k : ℝ) / 2 ^ (k : ℝ)) *
                (2 ^ (α + 1 / 2))⁻¹ / Real.Gamma ((k : ℝ) + α + 3 / 2) := by ring
          _ = 2 ^ (-(α + 1 / 2)) * a ^ k / Real.Gamma ((k : ℝ) + α + 3 / 2) := by
              rw [hdiv, ← h2neg]; ring
      have hnorm_fin : ‖Complex.I ^ k * (Real.sqrt Real.pi : ℂ) *
            (Real.sqrt (2 * (k : ℝ) + 2 * α + 1) : ℂ) *
            (Real.sqrt (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) : ℂ) *
            ((Real.besselJ ((k : ℝ) + α + 1 / 2) (2 * Real.pi * (m : ℝ)) /
              (2 * Real.pi * (m : ℝ)) ^ (α + 1 / 2) : ℝ) : ℂ)‖ ≤
          Real.sqrt Real.pi * Real.sqrt (2 * (k : ℝ) + 2 * α + 1) *
            Real.sqrt (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) *
            (2 ^ (-(α + 1 / 2)) * a ^ k / Real.Gamma ((k : ℝ) + α + 3 / 2)) :=
        hnorm_pt.trans_eq (by rw [hsimp])
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_fin 2
      have hsq_rhs : (Real.sqrt Real.pi * Real.sqrt (2 * (k : ℝ) + 2 * α + 1) *
            Real.sqrt (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) *
            (2 ^ (-(α + 1 / 2)) * a ^ k / Real.Gamma ((k : ℝ) + α + 3 / 2))) ^ 2 =
          C₀ * ((2 * (k : ℝ) + 2 * α + 1) *
            (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) *
            (a ^ (2 * k) / Real.Gamma ((k : ℝ) + α + 3 / 2) ^ 2)) := by
        rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
          Real.sq_sqrt (by linarith), Real.sq_sqrt (div_nonneg hG2.le hG1.le),
          ← Real.rpow_natCast (2 ^ (-(α + 1 / 2))) 2, ← Real.rpow_mul zero_le_two,
          ← pow_mul, mul_comm k 2]
        have he2 : (-(α + 1 / 2)) * ((2 : ℕ) : ℝ) = -(2 * α + 1) := by push_cast; ring
        rw [he2]; dsimp [C₀]; ring
      calc (1 + (k : ℝ)) ^ (2 * r) *
            ‖Complex.I ^ k * (Real.sqrt Real.pi : ℂ) *
              (Real.sqrt (2 * (k : ℝ) + 2 * α + 1) : ℂ) *
              (Real.sqrt (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) : ℂ) *
              ((Real.besselJ ((k : ℝ) + α + 1 / 2) (2 * Real.pi * (m : ℝ)) /
                (2 * Real.pi * (m : ℝ)) ^ (α + 1 / 2) : ℝ) : ℂ)‖ ^ 2
          ≤ (1 + (k : ℝ)) ^ (2 * r) *
              (C₀ * ((2 * (k : ℝ) + 2 * α + 1) *
                (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) *
                (a ^ (2 * k) / Real.Gamma ((k : ℝ) + α + 3 / 2) ^ 2))) := by
            rw [← hsq_rhs]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = b k := by dsimp [b]; ring
    let B₀ : ℝ := 2 * (2 ^ (|2 * r| + 1) * (1 + 2 * |α|) * a ^ 2)
    let K₀ : ℕ := Nat.ceil (B₀ + |α|) + 1
    have hK₀_pos : 1 ≤ K₀ := by omega
    have hratio : ∀ k : ℕ, K₀ ≤ k → b (k + 1) ≤ (1 / 2 : ℝ) * b k := by
      intro k hk
      have hk_ge1 : 1 ≤ k := hK₀_pos.trans hk
      have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge1
      have hk_K : B₀ + |α| ≤ k :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (B₀ + |α|) ≤ k))
      have hk_bpos : 0 < b k := hb_pos k hk_ge1
      have hG1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      have hG2_ne : (k : ℝ) + 2 * α + 1 ≠ 0 := by linarith
      have hG3_ne : (k : ℝ) + α + 3 / 2 ≠ 0 := by linarith
      have hG1_step : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1) =
          ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) := by
        rw [show ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 by push_cast; ring,
          Real.Gamma_add_one hG1_ne]
      have hG2_step : Real.Gamma (((k + 1 : ℕ) : ℝ) + 2 * α + 1) =
          ((k : ℝ) + 2 * α + 1) * Real.Gamma ((k : ℝ) + 2 * α + 1) := by
        rw [show ((k + 1 : ℕ) : ℝ) + 2 * α + 1 = ((k : ℝ) + 2 * α + 1) + 1 by push_cast; ring,
          Real.Gamma_add_one hG2_ne]
      have hG3_step : Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 3 / 2) =
          ((k : ℝ) + α + 3 / 2) * Real.Gamma ((k : ℝ) + α + 3 / 2) := by
        rw [show ((k + 1 : ℕ) : ℝ) + α + 3 / 2 = ((k : ℝ) + α + 3 / 2) + 1 by push_cast; ring,
          Real.Gamma_add_one hG3_ne]
      have hpow_a : a ^ (2 * (k + 1)) = a ^ 2 * a ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]
      have hfac_r : (1 + ((k + 1 : ℕ) : ℝ)) ^ (2 * r) ≤
          2 ^ |2 * r| * (1 + (k : ℝ)) ^ (2 * r) := by
        have h1k : 0 < 1 + (k : ℝ) := by positivity
        have h2k : 0 < 1 + ((k + 1 : ℕ) : ℝ) := by positivity
        have hrat_le : (1 + ((k + 1 : ℕ) : ℝ)) / (1 + (k : ℝ)) ≤ 2 := by
          rw [div_le_iff₀ h1k]; push_cast; linarith
        have hrat_ge : (1 : ℝ) ≤ (1 + ((k + 1 : ℕ) : ℝ)) / (1 + (k : ℝ)) := by
          rw [one_le_div h1k]; push_cast; linarith
        have hr_le : ((1 + ((k + 1 : ℕ) : ℝ)) / (1 + (k : ℝ))) ^ (2 * r) ≤ 2 ^ |2 * r| := by
          calc ((1 + ((k + 1 : ℕ) : ℝ)) / (1 + (k : ℝ))) ^ (2 * r)
              ≤ ((1 + ((k + 1 : ℕ) : ℝ)) / (1 + (k : ℝ))) ^ |2 * r| :=
                Real.rpow_le_rpow_of_exponent_le hrat_ge (le_abs_self _)
            _ ≤ 2 ^ |2 * r| := Real.rpow_le_rpow (by positivity) hrat_le (abs_nonneg _)
        rw [Real.div_rpow h2k.le h1k.le, div_le_iff₀ (Real.rpow_pos_of_pos h1k _)] at hr_le
        exact hr_le
      have hfac_lin : 2 * ((k + 1 : ℕ) : ℝ) + 2 * α + 1 ≤ 2 * (2 * (k : ℝ) + 2 * α + 1) := by
        push_cast; linarith
      have hfac_gam : ((k : ℝ) + 2 * α + 1) / ((k : ℝ) + 1) ≤ 1 + 2 * |α| := by
        rw [div_le_iff₀ (by positivity)]
        have h2a : 2 * α ≤ 2 * |α| := by linarith [le_abs_self α]
        nlinarith [abs_nonneg α]
      have hfac_den : 2 * (2 ^ (|2 * r| + 1) * (1 + 2 * |α|) * a ^ 2) ≤
          ((k : ℝ) + α + 3 / 2) ^ 2 := by
        have hk_low : B₀ ≤ (k : ℝ) + α + 3 / 2 := by
          have : -|α| ≤ α := neg_abs_le α
          linarith
        have hk_ge1' : 1 ≤ (k : ℝ) + α + 3 / 2 := by linarith
        have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
        calc B₀ ≤ (k : ℝ) + α + 3 / 2 := hk_low
          _ ≤ ((k : ℝ) + α + 3 / 2) * ((k : ℝ) + α + 3 / 2) :=
              le_mul_of_one_le_right (by linarith) hk_ge1'
          _ = ((k : ℝ) + α + 3 / 2) ^ 2 := (sq _).symm
      have hG1_pos : 0 < Real.Gamma ((k : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hG2_pos : 0 < Real.Gamma ((k : ℝ) + 2 * α + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hG3_pos : 0 < Real.Gamma ((k : ℝ) + α + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hG3_p : 0 < (k : ℝ) + α + 3 / 2 := by linarith
      have hb_eq : b (k + 1) =
          (((1 + ((k + 1 : ℕ) : ℝ)) ^ (2 * r) / (1 + (k : ℝ)) ^ (2 * r)) *
            ((2 * ((k + 1 : ℕ) : ℝ) + 2 * α + 1) / (2 * (k : ℝ) + 2 * α + 1)) *
            (((k : ℝ) + 2 * α + 1) / ((k : ℝ) + 1)) *
            a ^ 2 / ((k : ℝ) + α + 3 / 2) ^ 2) * b k := by
        dsimp [b]
        rw [hG1_step, hG2_step, hG3_step, hpow_a, mul_pow ((k : ℝ) + α + 3 / 2)]
        have hrpow_ne : (1 + (k : ℝ)) ^ (2 * r) ≠ 0 :=
          (Real.rpow_pos_of_pos (by positivity) _).ne'
        have hlin_ne : 2 * (k : ℝ) + 2 * α + 1 ≠ 0 := by linarith
        have hr1 : ((1 + ((k + 1 : ℕ) : ℝ)) ^ (2 * r) / (1 + (k : ℝ)) ^ (2 * r)) *
            (1 + (k : ℝ)) ^ (2 * r) = (1 + ((k + 1 : ℕ) : ℝ)) ^ (2 * r) :=
          div_mul_cancel₀ _ hrpow_ne
        have hr2 : ((2 * ((k + 1 : ℕ) : ℝ) + 2 * α + 1) / (2 * (k : ℝ) + 2 * α + 1)) *
            (2 * (k : ℝ) + 2 * α + 1) = 2 * ((k + 1 : ℕ) : ℝ) + 2 * α + 1 :=
          div_mul_cancel₀ _ hlin_ne
        have hr3 : (((k : ℝ) + 2 * α + 1) / ((k : ℝ) + 1)) *
            (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) =
            ((k : ℝ) + 2 * α + 1) * Real.Gamma ((k : ℝ) + 2 * α + 1) /
              (((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1)) :=
          div_mul_div_comm _ _ _ _
        have hr4 : (a ^ 2 / ((k : ℝ) + α + 3 / 2) ^ 2) *
            (a ^ (2 * k) / Real.Gamma ((k : ℝ) + α + 3 / 2) ^ 2) =
            (a ^ 2 * a ^ (2 * k)) /
              (((k : ℝ) + α + 3 / 2) ^ 2 * Real.Gamma ((k : ℝ) + α + 3 / 2) ^ 2) :=
          div_mul_div_comm _ _ _ _
        calc C₀ * ((1 + ((k + 1 : ℕ) : ℝ)) ^ (2 * r) * (2 * ((k + 1 : ℕ) : ℝ) + 2 * α + 1) *
              (((k : ℝ) + 2 * α + 1) * Real.Gamma ((k : ℝ) + 2 * α + 1) /
                (((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1))) *
              ((a ^ 2 * a ^ (2 * k)) /
                (((k : ℝ) + α + 3 / 2) ^ 2 * Real.Gamma ((k : ℝ) + α + 3 / 2) ^ 2)))
            = C₀ * ((((1 + ((k + 1 : ℕ) : ℝ)) ^ (2 * r) / (1 + (k : ℝ)) ^ (2 * r)) *
                  (1 + (k : ℝ)) ^ (2 * r)) *
                (((2 * ((k + 1 : ℕ) : ℝ) + 2 * α + 1) / (2 * (k : ℝ) + 2 * α + 1)) *
                  (2 * (k : ℝ) + 2 * α + 1)) *
                ((((k : ℝ) + 2 * α + 1) / ((k : ℝ) + 1)) *
                  (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1))) *
                ((a ^ 2 / ((k : ℝ) + α + 3 / 2) ^ 2) *
                  (a ^ (2 * k) / Real.Gamma ((k : ℝ) + α + 3 / 2) ^ 2))) := by
              rw [hr1, hr2, hr3, hr4]
          _ = (((1 + ((k + 1 : ℕ) : ℝ)) ^ (2 * r) / (1 + (k : ℝ)) ^ (2 * r)) *
                ((2 * ((k + 1 : ℕ) : ℝ) + 2 * α + 1) / (2 * (k : ℝ) + 2 * α + 1)) *
                (((k : ℝ) + 2 * α + 1) / ((k : ℝ) + 1)) *
                a ^ 2 / ((k : ℝ) + α + 3 / 2) ^ 2) *
              (C₀ * ((1 + (k : ℝ)) ^ (2 * r) * (2 * (k : ℝ) + 2 * α + 1) *
                (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) *
                (a ^ (2 * k) / Real.Gamma ((k : ℝ) + α + 3 / 2) ^ 2))) := by ring
      have hcoef_le : ((1 + ((k + 1 : ℕ) : ℝ)) ^ (2 * r) / (1 + (k : ℝ)) ^ (2 * r)) *
            ((2 * ((k + 1 : ℕ) : ℝ) + 2 * α + 1) / (2 * (k : ℝ) + 2 * α + 1)) *
            (((k : ℝ) + 2 * α + 1) / ((k : ℝ) + 1)) *
            a ^ 2 / ((k : ℝ) + α + 3 / 2) ^ 2 ≤ 1 / 2 := by
        have h1 : (1 + ((k + 1 : ℕ) : ℝ)) ^ (2 * r) / (1 + (k : ℝ)) ^ (2 * r) ≤ 2 ^ |2 * r| := by
          rw [div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
          exact hfac_r
        have h2 : (2 * ((k + 1 : ℕ) : ℝ) + 2 * α + 1) / (2 * (k : ℝ) + 2 * α + 1) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; exact hfac_lin
        have hgam_nn : 0 ≤ ((k : ℝ) + 2 * α + 1) / ((k : ℝ) + 1) :=
          div_nonneg (by linarith) (by positivity)
        have hnum : ((1 + ((k + 1 : ℕ) : ℝ)) ^ (2 * r) / (1 + (k : ℝ)) ^ (2 * r)) *
              ((2 * ((k + 1 : ℕ) : ℝ) + 2 * α + 1) / (2 * (k : ℝ) + 2 * α + 1)) *
              (((k : ℝ) + 2 * α + 1) / ((k : ℝ) + 1)) * a ^ 2 ≤
            2 ^ (|2 * r| + 1) * (1 + 2 * |α|) * a ^ 2 := by
          have hpow2 : (2 : ℝ) ^ |2 * r| * 2 = (2 : ℝ) ^ (|2 * r| + 1) := by
            rw [Real.rpow_add two_pos, Real.rpow_one]
          calc ((1 + ((k + 1 : ℕ) : ℝ)) ^ (2 * r) / (1 + (k : ℝ)) ^ (2 * r)) *
                ((2 * ((k + 1 : ℕ) : ℝ) + 2 * α + 1) / (2 * (k : ℝ) + 2 * α + 1)) *
                (((k : ℝ) + 2 * α + 1) / ((k : ℝ) + 1)) * a ^ 2
              ≤ 2 ^ |2 * r| * 2 * (1 + 2 * |α|) * a ^ 2 := by
                gcongr
                exact div_nonneg (by push_cast; linarith) (by linarith)
            _ = 2 ^ (|2 * r| + 1) * (1 + 2 * |α|) * a ^ 2 := by rw [hpow2]
        rw [div_le_div_iff₀ (pow_pos hG3_p 2) two_pos]
        calc ((1 + ((k + 1 : ℕ) : ℝ)) ^ (2 * r) / (1 + (k : ℝ)) ^ (2 * r)) *
              ((2 * ((k + 1 : ℕ) : ℝ) + 2 * α + 1) / (2 * (k : ℝ) + 2 * α + 1)) *
              (((k : ℝ) + 2 * α + 1) / ((k : ℝ) + 1)) * a ^ 2 * 2
            ≤ (2 ^ (|2 * r| + 1) * (1 + 2 * |α|) * a ^ 2) * 2 := by gcongr
          _ = 1 * (2 * (2 ^ (|2 * r| + 1) * (1 + 2 * |α|) * a ^ 2)) := by ring
          _ ≤ 1 * ((k : ℝ) + α + 3 / 2) ^ 2 := by gcongr
      rw [hb_eq]
      exact mul_le_mul_of_nonneg_right hcoef_le hk_bpos.le
    have hb_geom : ∀ n : ℕ, b (K₀ + n) ≤ (1 / 2 : ℝ) ^ n * b K₀ := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
          rw [show K₀ + (n + 1) = (K₀ + n) + 1 by omega]
          calc b ((K₀ + n) + 1) ≤ (1 / 2 : ℝ) * b (K₀ + n) := hratio (K₀ + n) (by omega)
            _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * b K₀) :=
                mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = (1 / 2 : ℝ) ^ (n + 1) * b K₀ := by rw [pow_succ']; ring
    have hsum_shift : Summable (fun n : ℕ ↦ b (n + K₀)) := by
      refine (summable_geometric_two.mul_right (b K₀)).of_nonneg_of_le
        (fun n ↦ (hb_pos (n + K₀) (by omega)).le) fun n ↦ ?_
      rw [add_comm n K₀]; exact hb_geom n
    have hsum_b : Summable b := (summable_nat_add_iff K₀).mp hsum_shift
    have hsum_f_shift : Summable (fun k : ℕ ↦
        (1 + ((k + 1 : ℕ) : ℝ)) ^ (2 * r) * ‖jacobiFourier1D α (k + 1) l‖ ^ 2) :=
      ((summable_nat_add_iff 1).mpr hsum_b).of_nonneg_of_le
        (fun _ ↦ by positivity) fun k ↦ hb_bound (k + 1) (by omega)
    exact (summable_nat_add_iff 1).mp hsum_f_shift

private lemma trig_sobolev_1d_le {α r : ℝ} (hα : 0 ≤ α) (hr : 1 / 2 < r) :
    ∃ C₁ > 0, ∀ (s : Finset ℤ) (v : ℤ → ℂ),
      Summable (fun k : ℕ ↦
          (1 + (k : ℝ)) ^ (2 * r) * ‖∑ l ∈ s, v l * jacobiFourier1D α k l‖ ^ 2) ∧
        ∑' k : ℕ, (1 + (k : ℝ)) ^ (2 * r) * ‖∑ l ∈ s, v l * jacobiFourier1D α k l‖ ^ 2 ≤
          C₁ * ∑ l ∈ s, (1 + |(l : ℝ)|) ^ (2 * r) * ‖v l‖ ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := tsum_rpow_norm_sq_jacobi_le hα hr
  have hα' : -1 < α := by linarith
  have hα_half : -(1 / 2 : ℝ) ≤ α := by linarith
  refine ⟨C₁, hC₁_pos, fun s v ↦ ?_⟩
  have hsum_1d : Summable (fun k : ℕ ↦
      (1 + (k : ℝ)) ^ (2 * r) * ‖∑ l ∈ s, v l * jacobiFourier1D α k l‖ ^ 2) := by
    have hterm_le : ∀ k : ℕ, (1 + (k : ℝ)) ^ (2 * r) *
          ‖∑ l ∈ s, v l * jacobiFourier1D α k l‖ ^ 2 ≤
        (s.card : ℝ) * ∑ l ∈ s, ‖v l‖ ^ 2 *
          ((1 + (k : ℝ)) ^ (2 * r) * ‖jacobiFourier1D α k l‖ ^ 2) := fun k ↦ by
      have hsq : ‖∑ l ∈ s, v l * jacobiFourier1D α k l‖ ^ 2 ≤
          (s.card : ℝ) * ∑ l ∈ s, ‖v l‖ ^ 2 * ‖jacobiFourier1D α k l‖ ^ 2 := by
        have h1 : ‖∑ l ∈ s, v l * jacobiFourier1D α k l‖ ≤
            ∑ l ∈ s, ‖v l‖ * ‖jacobiFourier1D α k l‖ :=
          (norm_sum_le s _).trans_eq (Finset.sum_congr rfl fun l _ ↦ norm_mul _ _)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ))
          (fun l ↦ ‖v l‖ * ‖jacobiFourier1D α k l‖)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        refine h2.trans (hcs.trans_eq ?_)
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ mul_pow _ _ 2
      calc (1 + (k : ℝ)) ^ (2 * r) * ‖∑ l ∈ s, v l * jacobiFourier1D α k l‖ ^ 2
          ≤ (1 + (k : ℝ)) ^ (2 * r) *
              ((s.card : ℝ) * ∑ l ∈ s, ‖v l‖ ^ 2 * ‖jacobiFourier1D α k l‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (s.card : ℝ) * ∑ l ∈ s, ‖v l‖ ^ 2 *
              ((1 + (k : ℝ)) ^ (2 * r) * ‖jacobiFourier1D α k l‖ ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
    refine (Summable.mul_left (s.card : ℝ) (summable_sum fun l _ ↦
      (summable_jacobiFourier1D_weight_nat hα_half l).mul_left (‖v l‖ ^ 2))).of_nonneg_of_le
      (fun _ ↦ by positivity) hterm_le
  refine ⟨hsum_1d, ?_⟩
  let g : UnitAddCircle → ℂ := fun u ↦ ∑ l ∈ s, v l * fourier l u
  have hg_cont : Continuous g :=
    continuous_finsetSum s fun l _ ↦ continuous_const.mul (fourier l).continuous
  let gTilde : UnitAddTorus (Fin 1) → ℂ := fun x ↦ g (x 0)
  have hm_one : ∀ (l : ℤ) (x : UnitAddTorus (Fin 1)),
      UnitAddTorus.mFourier (fun _ : Fin 1 ↦ l) x = fourier l (x 0) := fun l x ↦ by
    dsimp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    rw [Fin.prod_univ_one]
  have hgT_eq : gTilde = fun x ↦ ∑ l ∈ s, v l * UnitAddTorus.mFourier (fun _ : Fin 1 ↦ l) x := by
    ext x
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hm_one l x]
  have hm_coeff : ∀ q p : Fin 1 → ℤ,
      torusFourierCoeff (UnitAddTorus.mFourier q) p = if q = p then 1 else 0 := fun q p ↦ by
    have h1 := UnitAddTorus.mFourierBasis_repr (UnitAddTorus.mFourierBasis q) p
    rw [UnitAddTorus.mFourierBasis.repr_apply_apply,
      orthonormal_iff_ite.mp UnitAddTorus.mFourierBasis.orthonormal p q] at h1
    rw [UnitAddTorus.coe_mFourierBasis] at h1
    have h2 : UnitAddTorus.mFourierCoeff (⇑(UnitAddTorus.mFourierLp 2 q)) p =
        UnitAddTorus.mFourierCoeff (⇑(UnitAddTorus.mFourier q)) p :=
      UnitAddTorus.mFourierCoeff_toLp (UnitAddTorus.mFourier q) p
    rw [torusFourierCoeff_def, ← h2, ← h1]
    simp only [eq_comm]
  have hcoeff_gT : ∀ p : Fin 1 → ℤ,
      torusFourierCoeff gTilde p = if p 0 ∈ s then v (p 0) else 0 := by
    intro p
    rw [torusFourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, hgT_eq]
    have hsm : (fun z : UnitAddTorus (Fin 1) ↦ UnitAddTorus.mFourier (-p) z •
        ∑ l ∈ s, v l * UnitAddTorus.mFourier (fun _ : Fin 1 ↦ l) z) =
        fun z ↦ ∑ l ∈ s, v l *
          (UnitAddTorus.mFourier (-p) z • UnitAddTorus.mFourier (fun _ : Fin 1 ↦ l) z) := by
      ext z; rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by simp; ring
    have hint : ∀ l ∈ s, Integrable (fun z : UnitAddTorus (Fin 1) ↦ v l *
        (UnitAddTorus.mFourier (-p) z • UnitAddTorus.mFourier (fun _ : Fin 1 ↦ l) z)) volume :=
      fun l _ ↦ (continuous_const.mul ((UnitAddTorus.mFourier (-p)).continuous.smul
        (UnitAddTorus.mFourier (fun _ : Fin 1 ↦ l)).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hsm, integral_finsetSum s hint]
    have hterm : ∀ l ∈ s, ∫ z : UnitAddTorus (Fin 1), v l *
        (UnitAddTorus.mFourier (-p) z • UnitAddTorus.mFourier (fun _ : Fin 1 ↦ l) z) =
        if l = p 0 then v l else 0 := fun l _ ↦ by
      rw [integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        ← torusFourierCoeff_def, hm_coeff]
      have hp_eq : (fun _ : Fin 1 ↦ l) = p ↔ l = p 0 := by
        constructor
        · intro h; exact congrFun h 0
        · intro h; ext i; rw [Fin.eq_zero i, h]
      simp [hp_eq]
    rw [Finset.sum_congr rfl hterm]
    by_cases hp : p 0 ∈ s
    · rw [Finset.sum_eq_single (p 0), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      · intro l _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      · intro hnot; exact absurd hp hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      refine Finset.sum_eq_zero fun l hl ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ hl) hp
  let s₁ : Finset (Fin 1 → ℤ) := s.image (fun l (_ : Fin 1) ↦ l)
  have hmem_sob : MemWeightedSobolev 1 r gTilde := by
    rw [memWeightedSobolev_iff]
    refine summable_of_ne_finset_zero (s := s₁) fun p hp ↦ ?_
    have hp0 : p 0 ∉ s := fun hmem ↦ by
      apply hp; rw [Finset.mem_image]
      exact ⟨p 0, hmem, funext fun i ↦ by rw [Fin.eq_zero i]⟩
    simp [hcoeff_gT p, hp0]
  have hsob_eq : sobolevNormSq 1 r gTilde =
      ∑ l ∈ s, (1 + |(l : ℝ)|) ^ (2 * r) * ‖v l‖ ^ 2 := by
    rw [sobolevNormSq_def, tsum_eq_sum (s := s₁) fun p hp ↦ by
      have hp0 : p 0 ∉ s := fun hmem ↦ by
        apply hp; rw [Finset.mem_image]
        exact ⟨p 0, hmem, funext fun i ↦ by rw [Fin.eq_zero i]⟩
      simp [hcoeff_gT p, hp0]]
    dsimp [s₁]
    rw [Finset.sum_image fun a _ b _ h ↦ congrFun h 0]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hcoeff_gT, ite_eq_left_iff.mpr fun h ↦ absurd hl h, sobolevWeight_def, Fin.prod_univ_one]
    have hbpos : 0 < 1 + |(l : ℝ)| := by positivity
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbpos.le]
    congr 2; push_cast; ring
  have hw_meas : Measurable (wAlpha α) := by
    simp_rw [show wAlpha α = _ from funext (wAlpha_def α)]; measurability
  have hint_g : ∀ k : ℕ,
      (∫ y in (-1 : ℝ)..1, g (y : UnitAddCircle) *
          (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)) =
        ∑ l ∈ s, v l * jacobiFourier1D α k l := fun k ↦ by
    have hrew : (fun y : ℝ ↦ g (y : UnitAddCircle) *
        (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)) =
        fun y : ℝ ↦ ∑ l ∈ s, v l *
          (Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
            (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)) := by
      ext y
      change (∑ l ∈ s, v l * fourier l (y : UnitAddCircle)) *
          (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ) = _
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [fourier_coe_apply, show (2 * ↑Real.pi * Complex.I * ↑l * ↑y / ↑(1 : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ) by push_cast; ring]
      ring
    have hint_l : ∀ l ∈ s, IntervalIntegrable (fun y : ℝ ↦ v l *
        (Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
          (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ))) volume (-1) 1 := by
      intro l _
      have hg0 := Polynomial.intervalIntegrable_jacobiWeight_mul hα' hα'
        (Continuous.continuousOn (by fun_prop : Continuous fun y : ℝ ↦ |(pTilde α k).eval y|))
      have hm0 : AEStronglyMeasurable (fun y : ℝ ↦ v l *
          (Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
            (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)))
          (volume.restrict (Set.uIoc (-1) 1)) := by
        have hm1 : Measurable (fun y : ℝ ↦ v l *
            (Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
              (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ))) :=
          Measurable.const_mul (((Measurable.mul (Complex.continuous_exp.measurable.comp
            (by fun_prop)) (by fun_prop)).mul (Complex.continuous_ofReal.measurable.comp
            hw_meas))) _
        exact hm1.aestronglyMeasurable
      have hdom := hg0.const_mul ‖v l‖
      refine hdom.mono_fun' hm0 ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
      have hy_oo : y ∈ Set.Ioo (-1 : ℝ) 1 ∨ y = 1 := by
        rcases eq_or_lt_of_le hy.2 with rfl | hlt
        · right; rfl
        · left; exact ⟨hy.1, hlt⟩
      have hexp : ‖Complex.exp (Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ))‖ = 1 := by
        rw [show Complex.I * ((2 * Real.pi * (l : ℝ) : ℝ) : ℂ) * (y : ℂ) =
            ((2 * Real.pi * (l : ℝ) * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hw_eq : |wAlpha α y| = (1 - y) ^ α * (1 + y) ^ α := by
        rcases hy_oo with hy0 | rfl
        · rw [wAlpha_eq_jacobiWeight hy0, Polynomial.jacobiWeight_def,
            abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hy0.2]) _)
              (Real.rpow_nonneg (by linarith [hy0.1.le]) _))]
        · by_cases hα0 : α = 0
          · subst hα0; simp [wAlpha_def]
          · simp [wAlpha_def, Real.zero_rpow hα0]
      rw [norm_mul, norm_mul, norm_mul, hexp, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, hw_eq]
      nlinarith [norm_nonneg (v l), abs_nonneg ((pTilde α k).eval y)]
    rw [hrew, intervalIntegral.integral_finsetSum hint_l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← jacobiFourier1D_def]
  have hmain := hC₁ g hg_cont hmem_sob
  change ∑' k : ℕ, (1 + (k : ℝ)) ^ (2 * r) *
      ‖∫ y in (-1 : ℝ)..1, g (y : UnitAddCircle) *
        (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖ ^ 2 ≤
      C₁ * sobolevNormSq 1 r gTilde at hmain
  simp_rw [hint_g] at hmain
  rwa [hsob_eq] at hmain

private def trigJacobiSum {d : ℕ} (α : ℝ) (s : Finset ℤ) (a : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℕ) : ℂ :=
  ∑ p ∈ Fintype.piFinset (fun _ : Fin d ↦ s), a p * ∏ j : Fin d, jacobiFourier1D α (k j) (p j)

private lemma trig_sobolev_nd_le {α r C₁ : ℝ} (hC₁_pos : 0 < C₁)
    (h1d : ∀ (s : Finset ℤ) (v : ℤ → ℂ),
      Summable (fun k : ℕ ↦
          (1 + (k : ℝ)) ^ (2 * r) * ‖∑ l ∈ s, v l * jacobiFourier1D α k l‖ ^ 2) ∧
        ∑' k : ℕ, (1 + (k : ℝ)) ^ (2 * r) * ‖∑ l ∈ s, v l * jacobiFourier1D α k l‖ ^ 2 ≤
          C₁ * ∑ l ∈ s, (1 + |(l : ℝ)|) ^ (2 * r) * ‖v l‖ ^ 2) :
    ∀ (d : ℕ) (s : Finset ℤ) (a : (Fin d → ℤ) → ℂ),
      Summable (fun k : Fin d → ℕ ↦
        (∏ j : Fin d, (1 + (k j : ℝ)) ^ (2 * r)) * ‖trigJacobiSum α s a k‖ ^ 2) ∧
        ∑' k : Fin d → ℕ,
            (∏ j : Fin d, (1 + (k j : ℝ)) ^ (2 * r)) * ‖trigJacobiSum α s a k‖ ^ 2 ≤
          C₁ ^ d * ∑ p ∈ Fintype.piFinset (fun _ : Fin d ↦ s),
            (∏ j : Fin d, (1 + |(p j : ℝ)|) ^ (2 * r)) * ‖a p‖ ^ 2
  | 0, s, a => by
      have hsum : Summable (fun k : Fin 0 → ℕ ↦
          (∏ j : Fin 0, (1 + (k j : ℝ)) ^ (2 * r)) * ‖trigJacobiSum α s a k‖ ^ 2) :=
        Summable.of_finite
      refine ⟨hsum, ?_⟩
      simp [trigJacobiSum, tsum_fintype]
  | d + 1, s, a => by
      classical
      let S_d : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d ↦ s)
      let e_int : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
      let e_nat : (Fin d → ℕ) × ℕ ≃ (Fin (d + 1) → ℕ) :=
        (Equiv.prodComm (Fin d → ℕ) ℕ).trans (Fin.consEquiv (fun _ ↦ ℕ))
      have hS_eq : Fintype.piFinset (fun _ : Fin (d + 1) ↦ s) =
          (s ×ˢ S_d).map e_int.toEmbedding := by
        ext p
        simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product,
          Equiv.coe_toEmbedding, S_d]
        constructor
        · intro hp
          refine ⟨(p 0, fun i ↦ p i.succ), ⟨hp 0, fun i ↦ hp i.succ⟩, ?_⟩
          ext j; cases j using Fin.cases with | zero => rfl | succ i => rfl
        · rintro ⟨⟨l, p'⟩, ⟨hl, hp'⟩, rfl⟩ j
          cases j using Fin.cases with
          | zero => simpa [e_int] using hl
          | succ i => simpa [e_int] using hp' i
      have hsplit_T : ∀ (k' : Fin d → ℕ) (k₀ : ℕ),
          trigJacobiSum α s a (e_nat (k', k₀)) =
            ∑ l ∈ s, trigJacobiSum α s (fun p' ↦ a (e_int (l, p'))) k' *
              jacobiFourier1D α k₀ l := fun k' k₀ ↦ by
        rw [trigJacobiSum, hS_eq, Finset.sum_map, Finset.sum_product]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [trigJacobiSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p' _ ↦ ?_
        have hprod : ∏ j : Fin (d + 1),
            jacobiFourier1D α (e_nat (k', k₀) j) (e_int (l, p') j) =
            (∏ i : Fin d, jacobiFourier1D α (k' i) (p' i)) * jacobiFourier1D α k₀ l := by
          rw [Fin.prod_univ_succ]; simp [e_nat, e_int, mul_comm]
        rw [Equiv.coe_toEmbedding, hprod]; ring
      let F : (Fin d → ℕ) × ℕ → ℝ := fun q ↦
        (∏ j : Fin (d + 1), (1 + (e_nat q j : ℝ)) ^ (2 * r)) *
          ‖trigJacobiSum α s a (e_nat q)‖ ^ 2
      have hF_eq : ∀ (k' : Fin d → ℕ) (k₀ : ℕ),
          F (k', k₀) = (∏ i : Fin d, (1 + (k' i : ℝ)) ^ (2 * r)) *
            ((1 + (k₀ : ℝ)) ^ (2 * r) *
              ‖∑ l ∈ s, trigJacobiSum α s (fun p' ↦ a (e_int (l, p'))) k' *
                jacobiFourier1D α k₀ l‖ ^ 2) := fun k' k₀ ↦ by
        dsimp [F]
        have hwp : ∏ j : Fin (d + 1), (1 + (e_nat (k', k₀) j : ℝ)) ^ (2 * r) =
            (1 + (k₀ : ℝ)) ^ (2 * r) * ∏ i : Fin d, (1 + (k' i : ℝ)) ^ (2 * r) := by
          rw [Fin.prod_univ_succ]; simp [e_nat]
        rw [hwp, hsplit_T k' k₀]; ring
      have hinner : ∀ k' : Fin d → ℕ,
          Summable (fun k₀ : ℕ ↦ F (k', k₀)) ∧
            ∑' k₀ : ℕ, F (k', k₀) ≤ C₁ * ∑ l ∈ s, (1 + |(l : ℝ)|) ^ (2 * r) *
              ((∏ i : Fin d, (1 + (k' i : ℝ)) ^ (2 * r)) *
                ‖trigJacobiSum α s (fun p' ↦ a (e_int (l, p'))) k'‖ ^ 2) := fun k' ↦ by
        obtain ⟨hs1, hb1⟩ := h1d s (fun l ↦ trigJacobiSum α s (fun p' ↦ a (e_int (l, p'))) k')
        have hsum_k : Summable (fun k₀ ↦ F (k', k₀)) := by
          simp_rw [hF_eq k']
          exact hs1.mul_left _
        refine ⟨hsum_k, ?_⟩
        have hts_eq : ∑' k₀ : ℕ, F (k', k₀) =
            (∏ i : Fin d, (1 + (k' i : ℝ)) ^ (2 * r)) *
              ∑' k₀ : ℕ, (1 + (k₀ : ℝ)) ^ (2 * r) *
                ‖∑ l ∈ s, trigJacobiSum α s (fun p' ↦ a (e_int (l, p'))) k' *
                  jacobiFourier1D α k₀ l‖ ^ 2 := by
          simp_rw [hF_eq k']; exact tsum_mul_left
        rw [hts_eq]
        calc (∏ i : Fin d, (1 + (k' i : ℝ)) ^ (2 * r)) *
              ∑' k₀ : ℕ, (1 + (k₀ : ℝ)) ^ (2 * r) *
                ‖∑ l ∈ s, trigJacobiSum α s (fun p' ↦ a (e_int (l, p'))) k' *
                  jacobiFourier1D α k₀ l‖ ^ 2
            ≤ (∏ i : Fin d, (1 + (k' i : ℝ)) ^ (2 * r)) *
                (C₁ * ∑ l ∈ s, (1 + |(l : ℝ)|) ^ (2 * r) *
                  ‖trigJacobiSum α s (fun p' ↦ a (e_int (l, p'))) k'‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hb1 (Finset.prod_nonneg fun _ _ ↦ by positivity)
          _ = C₁ * ∑ l ∈ s, (1 + |(l : ℝ)|) ^ (2 * r) *
                ((∏ i : Fin d, (1 + (k' i : ℝ)) ^ (2 * r)) *
                  ‖trigJacobiSum α s (fun p' ↦ a (e_int (l, p'))) k'‖ ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ ↦ by ring
      have ih_l := fun l : ℤ ↦ trig_sobolev_nd_le hC₁_pos h1d d s (fun p' ↦ a (e_int (l, p')))
      let G : (Fin d → ℕ) → ℝ := fun k' ↦ C₁ * ∑ l ∈ s, (1 + |(l : ℝ)|) ^ (2 * r) *
        ((∏ i : Fin d, (1 + (k' i : ℝ)) ^ (2 * r)) *
          ‖trigJacobiSum α s (fun p' ↦ a (e_int (l, p'))) k'‖ ^ 2)
      have hG_sum : Summable G :=
        Summable.mul_left C₁ (summable_sum fun l _ ↦ (ih_l l).1.mul_left _)
      have h_tsum_k'_sum : Summable (fun k' : Fin d → ℕ ↦ ∑' k₀ : ℕ, F (k', k₀)) :=
        hG_sum.of_nonneg_of_le (fun k' ↦ tsum_nonneg fun _ ↦ by dsimp [F]; positivity)
          fun k' ↦ (hinner k').2
      have hF_sum : Summable F :=
        (summable_prod_of_nonneg (fun q ↦ by dsimp [F]; positivity)).mpr
          ⟨fun k' ↦ (hinner k').1, h_tsum_k'_sum⟩
      have h_top_sum : Summable (fun k : Fin (d + 1) → ℕ ↦
          (∏ j : Fin (d + 1), (1 + (k j : ℝ)) ^ (2 * r)) * ‖trigJacobiSum α s a k‖ ^ 2) :=
        e_nat.summable_iff.mp hF_sum
      refine ⟨h_top_sum, ?_⟩
      rw [← e_nat.tsum_eq, show (fun q ↦ (∏ j, (1 + (e_nat q j : ℝ)) ^ (2 * r)) *
          ‖trigJacobiSum α s a (e_nat q)‖ ^ 2) = F from rfl,
        hF_sum.tsum_prod' (fun k' ↦ (hinner k').1)]
      have hstep1 : ∑' k' : Fin d → ℕ, ∑' k₀ : ℕ, F (k', k₀) ≤ ∑' k' : Fin d → ℕ, G k' :=
        h_tsum_k'_sum.tsum_le_tsum (fun k' ↦ (hinner k').2) hG_sum
      have hG_eq : ∑' k' : Fin d → ℕ, G k' =
          C₁ * ∑ l ∈ s, (1 + |(l : ℝ)|) ^ (2 * r) *
            ∑' k' : Fin d → ℕ, (∏ i : Fin d, (1 + (k' i : ℝ)) ^ (2 * r)) *
              ‖trigJacobiSum α s (fun p' ↦ a (e_int (l, p'))) k'‖ ^ 2 := by
        dsimp [G]
        rw [tsum_mul_left, Summable.tsum_finsetSum fun l _ ↦ (ih_l l).1.mul_left _]
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ tsum_mul_left
      refine hstep1.trans (hG_eq ▸ ?_)
      have hstep2 : C₁ * ∑ l ∈ s, (1 + |(l : ℝ)|) ^ (2 * r) *
            ∑' k' : Fin d → ℕ, (∏ i : Fin d, (1 + (k' i : ℝ)) ^ (2 * r)) *
              ‖trigJacobiSum α s (fun p' ↦ a (e_int (l, p'))) k'‖ ^ 2 ≤
          C₁ * ∑ l ∈ s, (1 + |(l : ℝ)|) ^ (2 * r) *
            (C₁ ^ d * ∑ p' ∈ S_d, (∏ i : Fin d, (1 + |(p' i : ℝ)|) ^ (2 * r)) *
              ‖a (e_int (l, p'))‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (ih_l l).2 (by positivity)) hC₁_pos.le
      refine hstep2.trans_eq ?_
      rw [hS_eq, Finset.sum_map, Finset.sum_product, pow_succ', mul_assoc C₁ (C₁ ^ d)]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p' _ ↦ ?_
      have hwp : ∏ j : Fin (d + 1), (1 + |(e_int (l, p') j : ℝ)|) ^ (2 * r) =
          (1 + |(l : ℝ)|) ^ (2 * r) * ∏ i : Fin d, (1 + |(p' i : ℝ)|) ^ (2 * r) := by
        rw [Fin.prod_univ_succ]; simp [e_int]
      rw [Equiv.coe_toEmbedding, hwp]; ring

/-- Multivariate `L²` Bessel–Sobolev inequality with summability for `α ≥ 0` and `r > 1/2`. -/
theorem summable_tsum_prod_rpow_norm_sq_jacobiCoeff_le (d : ℕ) {α r : ℝ} (hα : 0 ≤ α)
    (hr : 1 / 2 < r) :
    ∃ C > 0, ∀ (g : UnitAddTorus (Fin d) → ℂ), Continuous g → MemWeightedSobolev d r g →
      Summable (fun k : Fin d → ℕ ↦ (∏ j : Fin d, (1 + (k j : ℝ)) ^ (2 * r)) *
          ‖jacobiCoeff α (fun x ↦ g (torusEmbed d x)) k‖ ^ 2) ∧
      ∑' k : Fin d → ℕ, (∏ j : Fin d, (1 + (k j : ℝ)) ^ (2 * r)) *
          ‖jacobiCoeff α (fun x ↦ g (torusEmbed d x)) k‖ ^ 2 ≤
        C * sobolevNormSq d r g := by
  obtain ⟨C₁, hC₁_pos, h1d⟩ := trig_sobolev_1d_le hα hr
  refine ⟨C₁ ^ d, pow_pos hC₁_pos d, fun g hg_cont hg_sob ↦ ?_⟩
  have hα_lt : -1 < α := by linarith
  have hg_sum := summable_norm_torusFourierCoeff_of_memWeightedSobolev_gt_half hr hg_sob
  have hK : ∀ K : Finset (Fin d → ℕ),
      ∑ k ∈ K, (∏ j : Fin d, (1 + (k j : ℝ)) ^ (2 * r)) *
        ‖jacobiCoeff α (fun x ↦ g (torusEmbed d x)) k‖ ^ 2 ≤
      C₁ ^ d * sobolevNormSq d r g := by
    intro K
    let a : (Fin d → ℤ) → ℂ := torusFourierCoeff g
    let box : ℕ → Finset (Fin d → ℤ) :=
      fun M ↦ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M)
    have htend_k : ∀ k : Fin d → ℕ, Filter.Tendsto
        (fun M : ℕ ↦ (∏ j : Fin d, (1 + (k j : ℝ)) ^ (2 * r)) *
          ‖trigJacobiSum α (Finset.Icc (-(M : ℤ)) M) a k‖ ^ 2)
        Filter.atTop
        (nhds ((∏ j : Fin d, (1 + (k j : ℝ)) ^ (2 * r)) *
          ‖jacobiCoeff α (fun x ↦ g (torusEmbed d x)) k‖ ^ 2)) := by
      intro k
      let f_k : (Fin d → ℤ) → ℂ := fun p ↦ a p * ∏ j : Fin d, jacobiFourier1D α (k j) (p j)
      have hfk_sum : Summable f_k := by
        refine (hg_sum.mul_right ((Real.sqrt (hAlpha α 0)) ^ d)).of_norm_bounded fun p ↦ ?_
        dsimp [f_k, a]
        rw [norm_mul, norm_prod]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ∏ j : Fin d, ‖jacobiFourier1D α (k j) (p j)‖
            ≤ ∏ _j : Fin d, Real.sqrt (hAlpha α 0) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                fun j _ ↦ norm_jacobiFourier1D_le (by linarith) (k j) (p j)
          _ = (Real.sqrt (hAlpha α 0)) ^ d := by simp [Finset.prod_const]
      have htend_fin : Filter.Tendsto (fun S : Finset (Fin d → ℤ) ↦ ∑ p ∈ S, f_k p)
          Filter.atTop (nhds (∑' p : Fin d → ℤ, f_k p)) := hfk_sum.hasSum
      have htend_box : Filter.Tendsto box Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro S
        let M : ℕ := S.sup fun p ↦ Finset.univ.sup fun j ↦ (p j).natAbs
        refine ⟨M, fun N hN p hp ↦ ?_⟩
        simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
        intro j
        have habs : (p j).natAbs ≤ M :=
          (Finset.le_sup (f := fun j ↦ (p j).natAbs) (Finset.mem_univ j)).trans
            (Finset.le_sup (f := fun p ↦ Finset.univ.sup fun j ↦ (p j).natAbs) hp)
        have hz : ((p j).natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast habs.trans hN
        exact abs_le.mp ((Int.abs_eq_natAbs (p j)).le.trans hz)
      have htend_sum := htend_fin.comp htend_box
      rw [jacobiCoeff_eq_tsum_prod_jacobiFourier1D hα_lt hg_cont hg_sum k]
      have htend_norm : Filter.Tendsto
          (fun M : ℕ ↦ ‖trigJacobiSum α (Finset.Icc (-(M : ℤ)) M) a k‖ ^ 2)
          Filter.atTop (nhds (‖∑' p : Fin d → ℤ, f_k p‖ ^ 2)) :=
        (continuous_norm.pow 2).continuousAt.tendsto.comp htend_sum
      exact tendsto_const_nhds.mul htend_norm
    have htend_K : Filter.Tendsto (fun M : ℕ ↦ ∑ k ∈ K,
        (∏ j : Fin d, (1 + (k j : ℝ)) ^ (2 * r)) *
          ‖trigJacobiSum α (Finset.Icc (-(M : ℤ)) M) a k‖ ^ 2)
        Filter.atTop
        (nhds (∑ k ∈ K, (∏ j : Fin d, (1 + (k j : ℝ)) ^ (2 * r)) *
          ‖jacobiCoeff α (fun x ↦ g (torusEmbed d x)) k‖ ^ 2)) :=
      tendsto_finsetSum K fun k _ ↦ htend_k k
    have hM_bound : ∀ M : ℕ, ∑ k ∈ K, (∏ j : Fin d, (1 + (k j : ℝ)) ^ (2 * r)) *
          ‖trigJacobiSum α (Finset.Icc (-(M : ℤ)) M) a k‖ ^ 2 ≤
        C₁ ^ d * sobolevNormSq d r g := fun M ↦ by
      obtain ⟨hsum_M, hbd_M⟩ := trig_sobolev_nd_le hC₁_pos h1d d (Finset.Icc (-(M : ℤ)) M) a
      have hK_le : ∑ k ∈ K, (∏ j : Fin d, (1 + (k j : ℝ)) ^ (2 * r)) *
            ‖trigJacobiSum α (Finset.Icc (-(M : ℤ)) M) a k‖ ^ 2 ≤
          ∑' k : Fin d → ℕ, (∏ j : Fin d, (1 + (k j : ℝ)) ^ (2 * r)) *
            ‖trigJacobiSum α (Finset.Icc (-(M : ℤ)) M) a k‖ ^ 2 :=
        hsum_M.sum_le_tsum K fun _ _ ↦ by positivity
      have hrhs_le : ∑ p ∈ box M, (∏ j : Fin d, (1 + |(p j : ℝ)|) ^ (2 * r)) * ‖a p‖ ^ 2 ≤
          sobolevNormSq d r g := by
        rw [sobolevNormSq_def]
        have hterm_eq : ∑ p ∈ box M, (∏ j : Fin d, (1 + |(p j : ℝ)|) ^ (2 * r)) * ‖a p‖ ^ 2 =
            ∑ p ∈ box M, sobolevWeight d r p ^ 2 * ‖torusFourierCoeff g p‖ ^ 2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [sobolevWeight_def, ← Finset.prod_pow]
          congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hbpos : 0 < 1 + |(p j : ℝ)| := by positivity
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbpos.le]
          congr 1; push_cast; ring
        rw [hterm_eq]
        exact ((memWeightedSobolev_iff d r g).mp hg_sob).sum_le_tsum (box M)
          fun _ _ ↦ by positivity
      exact hK_le.trans (hbd_M.trans (mul_le_mul_of_nonneg_left hrhs_le (by positivity)))
    exact le_of_tendsto htend_K (Filter.Eventually.of_forall hM_bound)
  exact ⟨summable_of_sum_le (fun _ ↦ by positivity) hK,
    Real.tsum_le_of_sum_le (fun _ ↦ by positivity) hK⟩

/-- Multivariate `L²` Bessel–Sobolev inequality for `α ≥ 0` and `r > 1/2`. -/
theorem tsum_prod_rpow_norm_sq_jacobiCoeff_le (d : ℕ) {α r : ℝ} (hα : 0 ≤ α)
    (hr : 1 / 2 < r) :
    ∃ C > 0, ∀ (g : UnitAddTorus (Fin d) → ℂ), Continuous g → MemWeightedSobolev d r g →
      ∑' k : Fin d → ℕ, (∏ j : Fin d, (1 + (k j : ℝ)) ^ (2 * r)) *
          ‖jacobiCoeff α (fun x ↦ g (torusEmbed d x)) k‖ ^ 2 ≤
        C * sobolevNormSq d r g := by
  obtain ⟨C, hC_pos, hC⟩ := summable_tsum_prod_rpow_norm_sq_jacobiCoeff_le d hα hr
  exact ⟨C, hC_pos, fun g hg_cont hg_sob ↦ (hC g hg_cont hg_sob).2⟩

end

end Papers.arxiv_2208_02891
