module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "The Cauchy problem and continuation of periodic solutions for a generalized Camassa-Holm
   equation", arXiv:2202.07110, https://arxiv.org/abs/2202.07110, DOI:
   https://doi.org/10.1080/00036811.2022.2057304. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07110.FracAlgebra

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Fractional Sobolev Commutator and Helmholtz Derivative Estimates

This module establishes the supercritical fractional Sobolev (`1 / 2 < σ`) harmonic-analysis
estimates needed for $H^{s-1}$ (`s > 3 / 2`) energy uniqueness of nonlocal solutions `(6.0.5)`:
1. `exists_const_abs_inner_fracMul_derivL_le`: the Kato–Ponce-type convective commutator bound
   $|⟨w, a w_x⟩_{H^σ}| \le C ‖a‖_{H^{σ+1}} ‖w‖_{H^σ}^2$ for `1 / 2 < σ`.
2. `exists_const_norm_realMultiplierCLMOfLe_fracMul_derivL_le`: the regularized nonlocal derivative
   estimate $‖M_θ (A w_x)‖_{H^σ} \le C ‖A‖_{H^σ} ‖w‖_{H^σ}$ for multipliers with
   $|θ(k)| \le ⟨k⟩^{-1/2}$ (`1 / 2 < σ`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_07110

open Complex Filter MeasureTheory Metric Set Topology
open UnitAddTorus
open scoped ComplexConjugate ContDiff InnerProductSpace Interval Real

private lemma rpow_four_mul {x : ℝ} (hx : 0 ≤ x) (r : ℝ) :
    (4 * x) ^ r = 2 ^ (2 * r) * x ^ r := by
  rw [Real.mul_rpow (by norm_num) hx, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul zero_le_two]

private lemma rpow_nine_mul {x : ℝ} (hx : 0 ≤ x) (r : ℝ) :
    (9 * x) ^ r = 3 ^ (2 * r) * x ^ r := by
  rw [Real.mul_rpow (by norm_num) hx, show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num)]

private lemma norm_two_pi_I_int (m : ℤ) :
    ‖(2 : ℂ) * Real.pi * Complex.I * (m : ℂ)‖ = 2 * Real.pi * |(m : ℝ)| := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, Complex.norm_intCast, mul_one]

private lemma norm_neg_two_pi_I_int (m : ℤ) :
    ‖(-2 : ℂ) * Real.pi * Complex.I * (m : ℂ)‖ = 2 * Real.pi * |(m : ℝ)| := by
  have heq : (-2 : ℂ) * Real.pi * Complex.I * (m : ℂ) =
      -((2 : ℂ) * Real.pi * Complex.I * (m : ℂ)) := by ring
  rw [heq, norm_neg, norm_two_pi_I_int]

private lemma sq_sum_three_le (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

private lemma le_sqrt_add_one_sq {x : ℝ} (hx : 0 ≤ x) : x ≤ (Real.sqrt x + 1) ^ 2 := by
  have hr : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  calc x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx).symm
    _ ≤ Real.sqrt x ^ 2 + 2 * Real.sqrt x + 1 := by linarith
    _ = (Real.sqrt x + 1) ^ 2 := by ring

private lemma l2_young_conv_tsum_le {W : (Fin 1 → ℤ) → ℂ} {c : (Fin 1 → ℤ) → ℝ}
    {F : (Fin 1 → ℤ) × (Fin 1 → ℤ) → ℂ} {wNorm C : ℝ}
    (hW_l2 : Summable fun k ↦ ‖W k‖ ^ 2)
    (hW_sq : ∑' k, ‖W k‖ ^ 2 = wNorm ^ 2)
    (hwNorm : 0 ≤ wNorm)
    (hc_sum : Summable fun j ↦ |c j|)
    (hc_tsum : ∑' j, |c j| ≤ C)
    (hF_sum : Summable F)
    (hF_le : ∀ p : (Fin 1 → ℤ) × (Fin 1 → ℤ), ‖F p‖ ≤ ‖W p.1‖ * |c p.2 * ‖W (p.1 - p.2)‖|) :
    |(∑' p, F p).re| ≤ C * wNorm ^ 2 := by
  have hhy := discrete_young_l1_l2 hc_sum hW_l2
  have hcs := cs_summable_tsum_le hW_l2 hhy.2.1
  have hcs_sum : Summable fun n ↦ ‖W n‖ * ∑' j, |c j * ‖W (n - j)‖| :=
    hcs.1.congr fun n ↦
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _))
  have hprod_b : Summable fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦
      ‖W p.1‖ * |c p.2 * ‖W (p.1 - p.2)‖| :=
    (summable_prod_of_nonneg (fun _ ↦ by positivity)).2
      ⟨fun n ↦ (hhy.1 n).mul_left ‖W n‖, by simpa only [tsum_mul_left] using hcs_sum⟩
  have hrow_b : ∀ n, Summable fun j ↦ ‖W n‖ * |c j * ‖W (n - j)‖| := fun n ↦
    (hhy.1 n).mul_left ‖W n‖
  calc |(∑' p, F p).re|
      ≤ ‖∑' p, F p‖ := Complex.abs_re_le_norm _
    _ ≤ ∑' p, ‖F p‖ := norm_tsum_le_tsum_norm hF_sum.norm
    _ ≤ ∑' p, ‖W p.1‖ * |c p.2 * ‖W (p.1 - p.2)‖| :=
        hF_sum.norm.tsum_le_tsum hF_le hprod_b
    _ = ∑' n, ‖W n‖ * ∑' j, |c j * ‖W (n - j)‖| := by
        rw [hprod_b.tsum_prod' hrow_b]
        refine tsum_congr fun n ↦ by dsimp only; exact tsum_mul_left
    _ ≤ Real.sqrt (∑' n, ‖W n‖ ^ 2) *
          Real.sqrt (∑' n, (∑' j, |c j * ‖W (n - j)‖|) ^ 2) := by
        refine (hcs.2).trans_eq' ?_
        refine tsum_congr fun n ↦ abs_of_nonneg ?_
        exact mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _)
    _ ≤ wNorm * Real.sqrt ((∑' j, |c j|) ^ 2 * wNorm ^ 2) := by
        rw [hW_sq, Real.sqrt_sq hwNorm]
        gcongr; exact hhy.2.2.trans_eq (by rw [hW_sq])
    _ = (∑' j, |c j|) * wNorm ^ 2 := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (tsum_nonneg fun _ ↦ abs_nonneg _),
          Real.sqrt_sq hwNorm]; ring
    _ ≤ C * wNorm ^ 2 := by gcongr

private lemma commutator_multiplier_bound {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ C > 0, ∀ k j : Fin 1 → ℤ,
      |(k 0 : ℝ)| * torusBracketSq k ^ (-σ / 2) *
        |torusBracketSq (k + j) ^ (σ / 2) - torusBracketSq k ^ (σ / 2)| ≤
        C * torusBracketSq j ^ max (σ / 2) (1 / 2) := by
  let g : ℝ → ℝ := fun t ↦ (1 + t ^ 2) ^ (σ / 2)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (σ * t * (1 + t ^ 2) ^ ((σ - 2) / 2)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
    have hpos : 0 < 1 + t ^ 2 := by positivity
    convert (h1.rpow_const (Or.inl hpos.ne')) using 1
    rw [show σ / 2 - 1 = (σ - 2) / 2 by ring]; ring
  let C_A : ℝ := 2 ^ σ * (2 ^ σ + 1) + 2 ^ σ
  let C_A' : ℝ := max 1 (2 ^ (1 - σ)) * C_A
  let C_B : ℝ := |σ| * (3 / 2) * max ((1 / 4 : ℝ) ^ ((σ - 2) / 2)) ((9 / 4 : ℝ) ^ ((σ - 2) / 2))
  refine ⟨max C_A' C_B + 1, by positivity, fun k j ↦ ?_⟩
  have hbr_k : torusBracketSq k = 1 + (k 0 : ℝ) ^ 2 := by
    simp [torusBracketSq_apply]
  have hbr_kj : torusBracketSq (k + j) = 1 + ((k 0 : ℝ) + (j 0 : ℝ)) ^ 2 := by
    simp [torusBracketSq_apply]
  have hbr_j : torusBracketSq j = 1 + (j 0 : ℝ) ^ 2 := by
    simp [torusBracketSq_apply]
  have hk_le' : |(k 0 : ℝ)| ≤ torusBracketSq k ^ (1 / 2 : ℝ) := by
    have h1 : |(k 0 : ℝ)| ^ 2 ≤ torusBracketSq k := by
      rw [sq_abs, hbr_k]; linarith
    have hs := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_eq_rpow] at hs
  have hj_le' : |(j 0 : ℝ)| ≤ torusBracketSq j ^ (1 / 2 : ℝ) := by
    have h1 : |(j 0 : ℝ)| ^ 2 ≤ torusBracketSq j := by
      rw [sq_abs, hbr_j]; linarith
    have hs := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_eq_rpow] at hs
  by_cases hcase : |(k 0 : ℝ)| ≤ 2 * |(j 0 : ℝ)|
  · have hk_br_j : torusBracketSq k ≤ 4 * torusBracketSq j := by
      have hsq : (k 0 : ℝ) ^ 2 ≤ 4 * (j 0 : ℝ) ^ 2 := by
        calc (k 0 : ℝ) ^ 2 = |(k 0 : ℝ)| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * |(j 0 : ℝ)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcase 2
          _ = 4 * (j 0 : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      rw [hbr_k, hbr_j]; linarith
    have hdiff_br : |torusBracketSq (k + j) ^ (σ / 2) - torusBracketSq k ^ (σ / 2)| ≤
        C_A * torusBracketSq j ^ (σ / 2) := by
      have htri : |torusBracketSq (k + j) ^ (σ / 2) - torusBracketSq k ^ (σ / 2)| ≤
          torusBracketSq (k + j) ^ (σ / 2) + torusBracketSq k ^ (σ / 2) := by
        simpa only [abs_of_nonneg (torusBracketSq_rpow_nonneg _ _)] using
          abs_sub (torusBracketSq (k + j) ^ (σ / 2)) (torusBracketSq k ^ (σ / 2))
      have hsub := torusBracketSq_submul_rpow_half_real (by linarith : 0 ≤ σ) (k + j) j
      have heq_sub : (k + j) - j = k := add_sub_cancel_right k j
      rw [heq_sub] at hsub
      have h4pow : torusBracketSq k ^ (σ / 2) ≤ 2 ^ σ * torusBracketSq j ^ (σ / 2) := by
        have h1 := Real.rpow_le_rpow (torusBracketSq_pos k).le hk_br_j (by linarith : 0 ≤ σ / 2)
        rw [rpow_four_mul (torusBracketSq_pos j).le, show 2 * (σ / 2) = σ by ring] at h1
        exact h1
      calc |torusBracketSq (k + j) ^ (σ / 2) - torusBracketSq k ^ (σ / 2)|
          ≤ torusBracketSq (k + j) ^ (σ / 2) + torusBracketSq k ^ (σ / 2) := htri
        _ ≤ 2 ^ σ * (torusBracketSq j ^ (σ / 2) + torusBracketSq k ^ (σ / 2)) +
              torusBracketSq k ^ (σ / 2) := by linarith
        _ ≤ 2 ^ σ * (torusBracketSq j ^ (σ / 2) + 2 ^ σ * torusBracketSq j ^ (σ / 2)) +
              2 ^ σ * torusBracketSq j ^ (σ / 2) := by
            have h2p : 0 ≤ (2 : ℝ) ^ σ := Real.rpow_nonneg zero_le_two σ
            nlinarith
        _ = C_A * torusBracketSq j ^ (σ / 2) := by dsimp only [C_A]; ring
    have hfront : |(k 0 : ℝ)| * torusBracketSq k ^ (-σ / 2) * torusBracketSq j ^ (σ / 2) ≤
        max 1 (2 ^ (1 - σ)) * torusBracketSq j ^ max (σ / 2) (1 / 2) := by
      have hk_prod : |(k 0 : ℝ)| * torusBracketSq k ^ (-σ / 2) ≤
          torusBracketSq k ^ ((1 - σ) / 2) := by
        calc |(k 0 : ℝ)| * torusBracketSq k ^ (-σ / 2)
            ≤ torusBracketSq k ^ (1 / 2 : ℝ) * torusBracketSq k ^ (-σ / 2) :=
              mul_le_mul_of_nonneg_right hk_le' (torusBracketSq_rpow_nonneg _ _)
          _ = torusBracketSq k ^ ((1 - σ) / 2) := by
              rw [← torusBracketSq_rpow_add]; congr 1; ring
      by_cases h1σ : 1 ≤ σ
      · have hk1 : torusBracketSq k ^ ((1 - σ) / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (one_le_torusBracketSq k) (by linarith)
        have hj_max : torusBracketSq j ^ (σ / 2) ≤ torusBracketSq j ^ max (σ / 2) (1 / 2) :=
          torusBracketSq_rpow_le_rpow (le_max_left _ _) j
        calc |(k 0 : ℝ)| * torusBracketSq k ^ (-σ / 2) * torusBracketSq j ^ (σ / 2)
            ≤ 1 * torusBracketSq j ^ (σ / 2) :=
              mul_le_mul_of_nonneg_right (hk_prod.trans hk1) (torusBracketSq_rpow_nonneg _ _)
          _ ≤ max 1 (2 ^ (1 - σ)) * torusBracketSq j ^ max (σ / 2) (1 / 2) :=
              mul_le_mul (le_max_left _ _) hj_max (torusBracketSq_rpow_nonneg _ _) (by positivity)
      · have h1σ' : 0 ≤ (1 - σ) / 2 := by linarith
        have hk_j : torusBracketSq k ^ ((1 - σ) / 2) ≤
            2 ^ (1 - σ) * torusBracketSq j ^ ((1 - σ) / 2) := by
          have h1 := Real.rpow_le_rpow (torusBracketSq_pos k).le hk_br_j h1σ'
          rw [rpow_four_mul (torusBracketSq_pos j).le, show 2 * ((1 - σ) / 2) = 1 - σ by ring] at h1
          exact h1
        have hj_eq : torusBracketSq j ^ ((1 - σ) / 2) * torusBracketSq j ^ (σ / 2) =
            torusBracketSq j ^ (1 / 2 : ℝ) := by
          rw [← torusBracketSq_rpow_add]; congr 1; ring
        have hj_max : torusBracketSq j ^ (1 / 2 : ℝ) ≤ torusBracketSq j ^ max (σ / 2) (1 / 2) :=
          torusBracketSq_rpow_le_rpow (le_max_right _ _) j
        calc |(k 0 : ℝ)| * torusBracketSq k ^ (-σ / 2) * torusBracketSq j ^ (σ / 2)
            ≤ (2 ^ (1 - σ) * torusBracketSq j ^ ((1 - σ) / 2)) * torusBracketSq j ^ (σ / 2) :=
              mul_le_mul_of_nonneg_right (hk_prod.trans hk_j) (torusBracketSq_rpow_nonneg _ _)
          _ = 2 ^ (1 - σ) * torusBracketSq j ^ (1 / 2 : ℝ) := by rw [mul_assoc, hj_eq]
          _ ≤ max 1 (2 ^ (1 - σ)) * torusBracketSq j ^ max (σ / 2) (1 / 2) :=
              mul_le_mul (le_max_right _ _) hj_max (torusBracketSq_rpow_nonneg _ _) (by positivity)
    calc |(k 0 : ℝ)| * torusBracketSq k ^ (-σ / 2) *
          |torusBracketSq (k + j) ^ (σ / 2) - torusBracketSq k ^ (σ / 2)|
        ≤ (|(k 0 : ℝ)| * torusBracketSq k ^ (-σ / 2)) * (C_A * torusBracketSq j ^ (σ / 2)) :=
          mul_le_mul_of_nonneg_left hdiff_br
            (mul_nonneg (abs_nonneg _) (torusBracketSq_rpow_nonneg _ _))
      _ = C_A * (|(k 0 : ℝ)| * torusBracketSq k ^ (-σ / 2) * torusBracketSq j ^ (σ / 2)) := by
          ring
      _ ≤ C_A * (max 1 (2 ^ (1 - σ)) * torusBracketSq j ^ max (σ / 2) (1 / 2)) :=
          mul_le_mul_of_nonneg_left hfront (by dsimp only [C_A]; positivity)
      _ = C_A' * torusBracketSq j ^ max (σ / 2) (1 / 2) := by dsimp only [C_A']; ring
      _ ≤ (max C_A' C_B + 1) * torusBracketSq j ^ max (σ / 2) (1 / 2) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left C_A' C_B])
            (torusBracketSq_rpow_nonneg _ _)
  · push Not at hcase
    have hmvt : ∀ t ∈ uIcc (k 0 : ℝ) ((k 0 : ℝ) + (j 0 : ℝ)),
        ‖σ * t * (1 + t ^ 2) ^ ((σ - 2) / 2)‖ ≤ C_B * torusBracketSq k ^ ((σ - 1) / 2) := by
      intro t ht
      have hdist : |t - (k 0 : ℝ)| ≤ |(j 0 : ℝ)| := by
        rcases mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith)]; rw [le_abs]; left; linarith
        · rw [abs_of_nonpos (by linarith)]; rw [le_abs]; right; linarith
      have ht_lo : (1 / 2 : ℝ) * |(k 0 : ℝ)| ≤ |t| := by
        have htri : |(k 0 : ℝ)| ≤ |t| + |t - (k 0 : ℝ)| := by
          have h := abs_add_le t ((k 0 : ℝ) - t)
          rwa [add_sub_cancel, abs_sub_comm] at h
        linarith
      have ht_hi : |t| ≤ (3 / 2 : ℝ) * |(k 0 : ℝ)| := by
        have htri : |t| ≤ |(k 0 : ℝ)| + |t - (k 0 : ℝ)| := by
          simpa only [add_sub_cancel] using abs_add_le (k 0 : ℝ) (t - (k 0 : ℝ))
        linarith
      have hbr_lo : (1 / 4 : ℝ) * torusBracketSq k ≤ 1 + t ^ 2 := by
        have hsq : (1 / 4 : ℝ) * (k 0 : ℝ) ^ 2 ≤ t ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) ht_lo 2
          rwa [mul_pow, sq_abs, sq_abs, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at this
        rw [hbr_k]; linarith
      have hbr_hi : 1 + t ^ 2 ≤ (9 / 4 : ℝ) * torusBracketSq k := by
        have hsq : t ^ 2 ≤ (9 / 4 : ℝ) * (k 0 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) ht_hi 2
          rwa [mul_pow, sq_abs, sq_abs, show (3 / 2 : ℝ) ^ 2 = 9 / 4 by norm_num] at this
        rw [hbr_k]; linarith
      have hpow_bd : (1 + t ^ 2) ^ ((σ - 2) / 2) ≤
          max ((1 / 4 : ℝ) ^ ((σ - 2) / 2)) ((9 / 4 : ℝ) ^ ((σ - 2) / 2)) *
            torusBracketSq k ^ ((σ - 2) / 2) := by
        by_cases hσ2 : 0 ≤ (σ - 2) / 2
        · have h1 := Real.rpow_le_rpow (by positivity) hbr_hi hσ2
          rw [Real.mul_rpow (by norm_num) (torusBracketSq_pos k).le] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (torusBracketSq_rpow_nonneg _ _))
        · have h1 := Real.rpow_le_rpow_of_nonpos
            (mul_pos (by norm_num) (torusBracketSq_pos k)) hbr_lo (not_le.mp hσ2).le
          rw [Real.mul_rpow (by norm_num) (torusBracketSq_pos k).le] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (torusBracketSq_rpow_nonneg _ _))
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      calc |σ| * |t| * (1 + t ^ 2) ^ ((σ - 2) / 2)
          ≤ |σ| * ((3 / 2 : ℝ) * torusBracketSq k ^ (1 / 2 : ℝ)) *
              (max ((1 / 4 : ℝ) ^ ((σ - 2) / 2)) ((9 / 4 : ℝ) ^ ((σ - 2) / 2)) *
                torusBracketSq k ^ ((σ - 2) / 2)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left
                (ht_hi.trans (mul_le_mul_of_nonneg_left hk_le' (by norm_num))) (abs_nonneg _))
              hpow_bd (Real.rpow_nonneg (by positivity) _)
              (mul_nonneg (abs_nonneg _)
                (mul_nonneg (by norm_num) (torusBracketSq_rpow_nonneg _ _)))
        _ = C_B * (torusBracketSq k ^ (1 / 2 : ℝ) * torusBracketSq k ^ ((σ - 2) / 2)) := by
            dsimp only [C_B]; ring
        _ = C_B * torusBracketSq k ^ ((σ - 1) / 2) := by
            rw [← torusBracketSq_rpow_add]; congr 2; ring
    have hdiff_g : |torusBracketSq (k + j) ^ (σ / 2) - torusBracketSq k ^ (σ / 2)| ≤
        C_B * torusBracketSq k ^ ((σ - 1) / 2) * |(j 0 : ℝ)| := by
      have hm :=
        (convex_uIcc (k 0 : ℝ) ((k 0 : ℝ) + (j 0 : ℝ))).norm_image_sub_le_of_norm_deriv_le
          (fun t _ ↦ (hg_deriv t).differentiableAt)
          (fun t ht ↦ by rw [(hg_deriv t).deriv]; exact hmvt t ht)
          left_mem_uIcc right_mem_uIcc
      simpa only [g, Real.norm_eq_abs, hbr_kj, hbr_k, add_sub_cancel_left] using hm
    calc |(k 0 : ℝ)| * torusBracketSq k ^ (-σ / 2) *
          |torusBracketSq (k + j) ^ (σ / 2) - torusBracketSq k ^ (σ / 2)|
        ≤ |(k 0 : ℝ)| * torusBracketSq k ^ (-σ / 2) *
            (C_B * torusBracketSq k ^ ((σ - 1) / 2) * |(j 0 : ℝ)|) :=
          mul_le_mul_of_nonneg_left hdiff_g
            (mul_nonneg (abs_nonneg _) (torusBracketSq_rpow_nonneg _ _))
      _ ≤ torusBracketSq k ^ (1 / 2 : ℝ) * torusBracketSq k ^ (-σ / 2) *
            (C_B * torusBracketSq k ^ ((σ - 1) / 2) * |(j 0 : ℝ)|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hk_le' (torusBracketSq_rpow_nonneg _ _))
            (mul_nonneg (mul_nonneg (by dsimp only [C_B]; positivity)
              (torusBracketSq_rpow_nonneg _ _)) (abs_nonneg _))
      _ = C_B * ((torusBracketSq k ^ (1 / 2 : ℝ) * torusBracketSq k ^ (-σ / 2) *
            torusBracketSq k ^ ((σ - 1) / 2)) * |(j 0 : ℝ)|) := by ring
      _ = C_B * (1 * |(j 0 : ℝ)|) := by
          have hpow1 : torusBracketSq k ^ (1 / 2 : ℝ) * torusBracketSq k ^ (-σ / 2) *
              torusBracketSq k ^ ((σ - 1) / 2) = 1 := by
            rw [← torusBracketSq_rpow_add, ← torusBracketSq_rpow_add,
              show (1 / 2 : ℝ) + -σ / 2 + (σ - 1) / 2 = 0 by ring, Real.rpow_zero]
          rw [hpow1]
      _ ≤ C_B * torusBracketSq j ^ max (σ / 2) (1 / 2) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left
            (hj_le'.trans (torusBracketSq_rpow_le_rpow (le_max_right _ _) j))
            (by dsimp only [C_B]; positivity)
      _ ≤ (max C_A' C_B + 1) * torusBracketSq j ^ max (σ / 2) (1 / 2) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_right C_A' C_B])
            (torusBracketSq_rpow_nonneg _ _)

/-- Principal $H^\sigma$ convective energy commutator bound (`1 / 2 < σ`). -/
theorem exists_const_abs_inner_fracMul_derivL_le {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ C > 0, ∀ a w : RealFracSobolev (Fin 1) (σ + 1),
      |⟪RealFracSobolev.toLower (by linarith : σ ≤ σ + 1) w,
          fracMul hσ (RealFracSobolev.toLower (by linarith : σ ≤ σ + 1) a)
            (RealFracSobolev.derivL (by linarith : 0 ≤ σ) w)⟫_ℝ| ≤
        C * ‖a‖ * ‖RealFracSobolev.toLower (by linarith : σ ≤ σ + 1) w‖ ^ 2 := by
  obtain ⟨Cₘ, hCₘ, hmult⟩ := commutator_multiplier_bound hσ
  let S₁ : ℝ := Real.sqrt (∑' k : Fin 1 → ℤ, torusBracketSq k ^ (-σ))
  let r_exp : ℝ := (σ + 1) - 2 * max (σ / 2) (1 / 2)
  have hr_gt : 1 / 2 < r_exp := by
    dsimp only [r_exp]
    rcases le_total (σ / 2) (1 / 2) with hle | hle
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hle]; linarith
  let S₂ : ℝ := Real.sqrt (∑' k : Fin 1 → ℤ, torusBracketSq k ^ (-r_exp))
  refine ⟨Real.pi * S₁ + 2 * Real.pi * Cₘ * S₂ + 1, by positivity, fun a w ↦ ?_⟩
  let aσ := RealFracSobolev.toLower (by linarith : σ ≤ σ + 1) a
  let wσ := RealFracSobolev.toLower (by linarith : σ ≤ σ + 1) w
  let dw := RealFracSobolev.derivL (by linarith : 0 ≤ σ) w
  let ha := fun n ↦ mFourierCoeff a.toFracSobolev.val n
  let hw := fun n ↦ mFourierCoeff w.toFracSobolev.val n
  let W : (Fin 1 → ℤ) → ℂ := fun k ↦ ((torusBracketSq k ^ (σ / 2) : ℝ) : ℂ) * hw k
  have hW_l2 : Summable fun k ↦ ‖W k‖ ^ 2 := by
    refine (FracSobolev.hasSum_norm_sq wσ.toFracSobolev).summable.congr fun k ↦ ?_
    dsimp only [W, hw, wσ]
    rw [RealFracSobolev.toFracSobolev_toLower, FracSobolev.val_toLower, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (torusBracketSq_rpow_nonneg _ _), mul_pow,
      ← Real.rpow_two (torusBracketSq k ^ (σ / 2)),
      ← Real.rpow_mul (torusBracketSq_pos k).le, div_mul_cancel₀ _ two_ne_zero]
  have hW_norm_sq : ∑' k, ‖W k‖ ^ 2 = ‖wσ‖ ^ 2 := by
    rw [← RealFracSobolev.norm_toFracSobolev wσ, FracSobolev.norm_sq_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    dsimp only [W, hw, wσ]
    rw [RealFracSobolev.toFracSobolev_toLower, FracSobolev.val_toLower, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (torusBracketSq_rpow_nonneg _ _), mul_pow,
      ← Real.rpow_two (torusBracketSq k ^ (σ / 2)),
      ← Real.rpow_mul (torusBracketSq_pos k).le, div_mul_cancel₀ _ two_ne_zero]
  have ha1_b := summable_torusBracketSq_mul_norm_le (r := 1) (by linarith) a
  have haM_b := summable_torusBracketSq_mul_norm_le (r := 2 * max (σ / 2) (1 / 2))
    (by change 1 / 2 < r_exp; exact hr_gt) a
  let b_l1 : (Fin 1 → ℤ) → ℝ := fun j ↦ 2 * Real.pi * |(j 0 : ℝ)| * ‖ha j‖
  have hb_l1_le : ∀ j : Fin 1 → ℤ,
      b_l1 j ≤ 2 * Real.pi * (torusBracketSq j ^ (1 / 2 : ℝ) * ‖ha j‖) := fun j ↦ by
    have hj : |(j 0 : ℝ)| ≤ torusBracketSq j ^ (1 / 2 : ℝ) := by
      have h1 : |(j 0 : ℝ)| ^ 2 ≤ torusBracketSq j := by simp [torusBracketSq_apply, sq_abs]
      have hs := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_eq_rpow] at hs
    calc b_l1 j = 2 * Real.pi * (|(j 0 : ℝ)| * ‖ha j‖) := by dsimp only [b_l1]; ring
      _ ≤ 2 * Real.pi * (torusBracketSq j ^ (1 / 2 : ℝ) * ‖ha j‖) := by gcongr
  have hb_l1 : Summable b_l1 :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [b_l1]; positivity) hb_l1_le
      (ha1_b.1.mul_left (2 * Real.pi))
  have hb_l1_abs : Summable fun j ↦ |b_l1 j| :=
    hb_l1.congr fun j ↦ (abs_of_nonneg (by dsimp only [b_l1]; positivity)).symm
  have hb_l1_tsum : ∑' j, |b_l1 j| ≤ 2 * Real.pi * S₁ * ‖a‖ := by
    have h1 : ∀ j, |b_l1 j| ≤ 2 * Real.pi * (torusBracketSq j ^ (1 / 2 : ℝ) * ‖ha j‖) := fun j ↦ by
      rw [abs_of_nonneg (by dsimp only [b_l1]; positivity)]
      exact hb_l1_le j
    have h2 := hb_l1_abs.tsum_le_tsum h1 (ha1_b.1.mul_left (2 * Real.pi))
    rw [tsum_mul_left] at h2
    calc ∑' j, |b_l1 j| ≤ 2 * Real.pi *
          ∑' j, torusBracketSq j ^ ((1 : ℝ) / 2) * ‖ha j‖ := h2
      _ ≤ 2 * Real.pi * (S₁ * ‖a‖) := by
          gcongr; simpa only [show σ + 1 - 1 = σ by ring] using ha1_b.2
      _ = 2 * Real.pi * S₁ * ‖a‖ := by ring
  let c_l1 : (Fin 1 → ℤ) → ℝ := fun j ↦
    2 * Real.pi * Cₘ * torusBracketSq j ^ max (σ / 2) (1 / 2) * ‖ha j‖
  have hc_l1_nn : ∀ j, 0 ≤ c_l1 j := fun j ↦
    mul_nonneg (mul_nonneg (by positivity) (torusBracketSq_rpow_nonneg _ _)) (norm_nonneg _)
  have hc_l1 : Summable c_l1 := by
    refine (haM_b.1.mul_left (2 * Real.pi * Cₘ)).congr fun j ↦ ?_
    dsimp only [c_l1]
    rw [show 2 * max (σ / 2) (1 / 2) / 2 = max (σ / 2) (1 / 2) by ring]; ring
  have hc_l1_abs : Summable fun j ↦ |c_l1 j| :=
    hc_l1.congr fun j ↦ (abs_of_nonneg (hc_l1_nn j)).symm
  have hc_l1_tsum : ∑' j, |c_l1 j| ≤ 2 * Real.pi * Cₘ * S₂ * ‖a‖ := by
    have hc_eq : ∀ j, |c_l1 j| =
        2 * Real.pi * Cₘ * (torusBracketSq j ^ ((2 * max (σ / 2) (1 / 2)) / 2) * ‖ha j‖) :=
      fun j ↦ by
      rw [abs_of_nonneg (hc_l1_nn j)]
      dsimp only [c_l1]
      rw [show 2 * max (σ / 2) (1 / 2) / 2 = max (σ / 2) (1 / 2) by ring]
      ring
    have hts : ∑' j, |c_l1 j| = 2 * Real.pi * Cₘ *
        ∑' j, torusBracketSq j ^ ((2 * max (σ / 2) (1 / 2)) / 2) * ‖ha j‖ := by
      simp_rw [hc_eq, tsum_mul_left]
    rw [hts]
    calc 2 * Real.pi * Cₘ * _ ≤ 2 * Real.pi * Cₘ * (S₂ * ‖a‖) := by gcongr; exact haM_b.2
      _ = 2 * Real.pi * Cₘ * S₂ * ‖a‖ := by ring
  let F₁ : (Fin 1 → ℤ) × (Fin 1 → ℤ) → ℂ := fun p ↦
    conj (W p.1) * ha p.2 * (2 * Real.pi * Complex.I * ((p.1 - p.2) 0 : ℂ)) * W (p.1 - p.2)
  let F₂ : (Fin 1 → ℤ) × (Fin 1 → ℤ) → ℂ := fun p ↦
    conj (W p.1) * ha p.2 * (2 * Real.pi * Complex.I * ((p.1 - p.2) 0 : ℂ)) *
      (((torusBracketSq p.1 ^ (σ / 2) - torusBracketSq (p.1 - p.2) ^ (σ / 2) : ℝ)) : ℂ) *
      hw (p.1 - p.2)
  let F : (Fin 1 → ℤ) × (Fin 1 → ℤ) → ℂ := fun p ↦
    ((torusBracketSq p.1 ^ σ : ℝ) : ℂ) * conj (hw p.1) * ha p.2 *
      (2 * Real.pi * Complex.I * ((p.1 - p.2) 0 : ℂ)) * hw (p.1 - p.2)
  have hF_split : ∀ p, F p = F₁ p + F₂ p := fun p ↦ by
    dsimp only [F, F₁, F₂, W]
    rw [Complex.ofReal_sub, map_mul, Complex.conj_ofReal]
    have hpow : ((torusBracketSq p.1 ^ σ : ℝ) : ℂ) =
        ((torusBracketSq p.1 ^ (σ / 2) : ℝ) : ℂ) * ((torusBracketSq p.1 ^ (σ / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← torusBracketSq_rpow_add, add_halves]
    rw [hpow]; ring
  have ha0_l1 : Summable fun j ↦ |‖ha j‖| := by
    simpa only [abs_norm, zero_div, Real.rpow_zero, one_mul] using
      (summable_torusBracketSq_mul_norm_le (r := 0) (by linarith) a).1
  have hkw_l2 : Summable fun k ↦ (2 * Real.pi * |(k 0 : ℝ)| * ‖W k‖) ^ 2 := by
    have hw_s1 : Summable fun k ↦
        (2 * Real.pi * (torusBracketSq k ^ ((σ + 1) / 2) * ‖hw k‖)) ^ 2 := by
      refine ((FracSobolev.hasSum_norm_sq w.toFracSobolev).summable.mul_left
        ((2 * Real.pi) ^ 2)).congr fun k ↦ ?_
      dsimp only [hw]
      rw [mul_pow (2 * Real.pi), mul_pow (torusBracketSq k ^ ((σ + 1) / 2)) ‖hw k‖,
        ← Real.rpow_two (torusBracketSq k ^ ((σ + 1) / 2)),
        ← Real.rpow_mul (torusBracketSq_pos k).le, div_mul_cancel₀ _ two_ne_zero]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hw_s1
    have hk : |(k 0 : ℝ)| ≤ torusBracketSq k ^ (1 / 2 : ℝ) := by
      have h1' : |(k 0 : ℝ)| ^ 2 ≤ torusBracketSq k := by simp [torusBracketSq_apply, sq_abs]
      have hs := Real.sqrt_le_sqrt h1'
      rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_eq_rpow] at hs
    have hle : 2 * Real.pi * |(k 0 : ℝ)| * ‖W k‖ ≤
        2 * Real.pi * (torusBracketSq k ^ ((σ + 1) / 2) * ‖hw k‖) := by
      dsimp only [W]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (torusBracketSq_rpow_nonneg _ _)]
      have hnn_rhs : 0 ≤ torusBracketSq k ^ (σ / 2) * ‖hw k‖ :=
        mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _)
      calc 2 * Real.pi * |(k 0 : ℝ)| * (torusBracketSq k ^ (σ / 2) * ‖hw k‖)
          ≤ 2 * Real.pi * torusBracketSq k ^ (1 / 2 : ℝ) *
              (torusBracketSq k ^ (σ / 2) * ‖hw k‖) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk (by positivity)) hnn_rhs
        _ = 2 * Real.pi * ((torusBracketSq k ^ (1 / 2 : ℝ) * torusBracketSq k ^ (σ / 2)) *
              ‖hw k‖) := by ring
        _ = 2 * Real.pi * (torusBracketSq k ^ ((σ + 1) / 2) * ‖hw k‖) := by
            rw [← torusBracketSq_rpow_add]; congr 3; ring
    exact pow_le_pow_left₀ (by positivity) hle 2
  have hF1_norm : ∀ n j, ‖F₁ (n, j)‖ =
      ‖W n‖ * |‖ha j‖ * (2 * Real.pi * |((n - j) 0 : ℝ)| * ‖W (n - j)‖)| := fun n j ↦ by
    have hnn : 0 ≤ ‖ha j‖ * (2 * Real.pi * |((n - j) 0 : ℝ)| * ‖W (n - j)‖) := by positivity
    calc ‖F₁ (n, j)‖
        = ‖conj (W n)‖ * ‖ha j‖ * ‖(2 : ℂ) * Real.pi * Complex.I * ((n - j) 0 : ℂ)‖ *
            ‖W (n - j)‖ := by
          dsimp only [F₁]; rw [norm_mul, norm_mul, norm_mul]
      _ = ‖W n‖ * ‖ha j‖ * (2 * Real.pi * |((n - j) 0 : ℝ)|) * ‖W (n - j)‖ := by
          rw [Complex.norm_conj, norm_two_pi_I_int]
      _ = ‖W n‖ * |‖ha j‖ * (2 * Real.pi * |((n - j) 0 : ℝ)| * ‖W (n - j)‖)| := by
          rw [abs_of_nonneg hnn]; ring
  have hF1_sum : Summable F₁ := by
    have hy := discrete_young_l1_l2 ha0_l1 hkw_l2
    have hcs_n : Summable fun n ↦ ∑' j, ‖F₁ (n, j)‖ := by
      have hprod := cs_summable_tsum_le hW_l2 hy.2.1
      refine hprod.1.congr fun n ↦ ?_
      simp_rw [hF1_norm n, tsum_mul_left]
      exact abs_of_nonneg (mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _))
    have hrow : ∀ n, Summable fun j ↦ ‖F₁ (n, j)‖ := fun n ↦
      ((hy.1 n).mul_left ‖W n‖).congr fun j ↦ (hF1_norm n j).symm
    exact Summable.of_norm ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨hrow, hcs_n⟩)
  have hF2_norm_le : ∀ p : (Fin 1 → ℤ) × (Fin 1 → ℤ),
      ‖F₂ p‖ ≤ ‖W p.1‖ * |c_l1 p.2 * ‖W (p.1 - p.2)‖| := fun ⟨n, j⟩ ↦ by
    have hsub_W : ‖hw (n - j)‖ = torusBracketSq (n - j) ^ (-σ / 2) * ‖W (n - j)‖ := by
      dsimp only [W]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (torusBracketSq_rpow_nonneg _ _),
        ← mul_assoc, ← torusBracketSq_rpow_add, show -σ / 2 + σ / 2 = 0 by ring,
        Real.rpow_zero, one_mul]
    have hm := hmult (n - j) j
    rw [sub_add_cancel n j] at hm
    have hF2_eq : ‖F₂ (n, j)‖ =
        ‖W n‖ * ‖ha j‖ * (2 * Real.pi * |((n - j) 0 : ℝ)|) *
          |torusBracketSq n ^ (σ / 2) - torusBracketSq (n - j) ^ (σ / 2)| *
          (torusBracketSq (n - j) ^ (-σ / 2) * ‖W (n - j)‖) := by
      calc ‖F₂ (n, j)‖
          = ‖conj (W n)‖ * ‖ha j‖ * ‖(2 : ℂ) * Real.pi * Complex.I * ((n - j) 0 : ℂ)‖ *
              ‖((torusBracketSq n ^ (σ / 2) - torusBracketSq (n - j) ^ (σ / 2) : ℝ) : ℂ)‖ *
              ‖hw (n - j)‖ := by
            dsimp only [F₂]; rw [norm_mul, norm_mul, norm_mul, norm_mul]
        _ = _ := by
            rw [Complex.norm_conj, norm_two_pi_I_int, Complex.norm_real, Real.norm_eq_abs, hsub_W]
    have hnn : 0 ≤ c_l1 j * ‖W (n - j)‖ := mul_nonneg (hc_l1_nn j) (norm_nonneg _)
    rw [hF2_eq, abs_of_nonneg hnn]
    calc ‖W n‖ * ‖ha j‖ * (2 * Real.pi * |((n - j) 0 : ℝ)|) *
          |torusBracketSq n ^ (σ / 2) - torusBracketSq (n - j) ^ (σ / 2)| *
          (torusBracketSq (n - j) ^ (-σ / 2) * ‖W (n - j)‖)
        = ‖W n‖ * (2 * Real.pi * ‖ha j‖ *
            (|((n - j) 0 : ℝ)| * torusBracketSq (n - j) ^ (-σ / 2) *
              |torusBracketSq n ^ (σ / 2) - torusBracketSq (n - j) ^ (σ / 2)|)) *
            ‖W (n - j)‖ := by ring
      _ ≤ ‖W n‖ * (2 * Real.pi * ‖ha j‖ * (Cₘ * torusBracketSq j ^ max (σ / 2) (1 / 2))) *
            ‖W (n - j)‖ := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hm (by positivity)) (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖W n‖ * (c_l1 j * ‖W (n - j)‖) := by dsimp only [c_l1]; ring
  have hF2_sum : Summable F₂ := by
    have hy := discrete_young_l1_l2 hc_l1_abs hW_l2
    have hcs := cs_summable_tsum_le hW_l2 hy.2.1
    have hcs_sum : Summable fun n ↦ ‖W n‖ * ∑' j, |c_l1 j * ‖W (n - j)‖| :=
      hcs.1.congr fun n ↦
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _))
    have hprod : Summable fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦
        ‖W p.1‖ * |c_l1 p.2 * ‖W (p.1 - p.2)‖| :=
      (summable_prod_of_nonneg (fun _ ↦ by positivity)).2
        ⟨fun n ↦ (hy.1 n).mul_left ‖W n‖, by simpa only [tsum_mul_left] using hcs_sum⟩
    exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF2_norm_le hprod)
  have hF_sum : Summable F := (hF1_sum.add hF2_sum).congr fun p ↦ (hF_split p).symm
  have hrow_F : ∀ n, Summable fun j ↦ F (n, j) := fun n ↦
    hF_sum.comp_injective fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).2
  have hinner_eq : ⟪wσ, fracMul hσ aσ (RealFracSobolev.derivL (by linarith : 0 ≤ σ) w)⟫_ℝ =
      (∑' p, F₁ p).re + (∑' p, F₂ p).re := by
    rw [RealFracSobolev.inner_toFracSobolev]
    have hsum := FracSobolev.hasSum_inner wσ.toFracSobolev
      (fracMul hσ aσ (RealFracSobolev.derivL (by linarith : 0 ≤ σ) w)).toFracSobolev
    rw [← hsum.tsum_eq]
    have hterm_eq : (fun n : Fin 1 → ℤ ↦
        ((torusBracketSq n ^ σ : ℝ) : ℂ) *
          (conj (mFourierCoeff wσ.toFracSobolev.val n) *
            mFourierCoeff (fracMul hσ aσ dw).toFracSobolev.val n)) =
        fun n ↦ ∑' j : Fin 1 → ℤ, F (n, j) := by
      ext n
      rw [mFourierCoeff_fracMul]
      have haσ_eq : ∀ j, mFourierCoeff aσ.toFracSobolev.val j = ha j := fun j ↦ by
        dsimp only [aσ, ha]
        rw [RealFracSobolev.toFracSobolev_toLower, FracSobolev.val_toLower]
      have hwσ_eq : mFourierCoeff wσ.toFracSobolev.val n = hw n := by
        dsimp only [wσ, hw]
        rw [RealFracSobolev.toFracSobolev_toLower, FracSobolev.val_toLower]
      have hdw_eq : ∀ k, mFourierCoeff dw.toFracSobolev.val k =
          (2 * Real.pi * Complex.I * (k 0 : ℂ)) * hw k := fun k ↦ by
        dsimp only [dw, hw]
        rw [RealFracSobolev.mFourierCoeff_derivL]
      simp_rw [haσ_eq, hwσ_eq, hdw_eq, ← tsum_mul_left]
      refine tsum_congr fun j ↦ by dsimp only [F]; ring
    rw [hterm_eq, ← hF_sum.tsum_prod' hrow_F]
    have htsum_split : ∑' p, F p = ∑' p, F₁ p + ∑' p, F₂ p := by
      rw [← hF1_sum.tsum_add hF2_sum]; exact tsum_congr hF_split
    rw [htsum_split, Complex.add_re]
  -- Bound piece 1 via symmetrization `(n, j) ↦ (n - j, -j)`
  have hP1 : |(∑' p, F₁ p).re| ≤ Real.pi * S₁ * ‖a‖ * ‖wσ‖ ^ 2 := by
    let e : (Fin 1 → ℤ) × (Fin 1 → ℤ) ≃ (Fin 1 → ℤ) × (Fin 1 → ℤ) :=
      { toFun := fun p ↦ (p.1 - p.2, -p.2)
        invFun := fun p ↦ (p.1 - p.2, -p.2)
        left_inv := fun ⟨n, j⟩ ↦ by simp
        right_inv := fun ⟨n, j⟩ ↦ by simp }
    have hF1e_sum : Summable fun p ↦ F₁ (e p) := e.summable_iff.mpr hF1_sum
    have hF1c_sum : Summable fun p ↦ conj (F₁ (e p)) :=
      Complex.conjCLE.toContinuousLinearMap.summable hF1e_sum
    have hre_sym : 2 * (∑' p, F₁ p).re =
        (∑' p, (F₁ p + conj (F₁ (e p)))).re := by
      have he1 : ∑' p, F₁ p = ∑' p, F₁ (e p) := (e.tsum_eq F₁).symm
      have he2 : (∑' p, F₁ (e p)).re = (∑' p, conj (F₁ (e p))).re := by
        have hmap : conj (∑' p, F₁ (e p)) = ∑' p, conj (F₁ (e p)) := by
          simpa [Complex.conjCLE_apply] using
            (Complex.conjCLE : ℂ →L[ℝ] ℂ).map_tsum hF1e_sum
        rw [← Complex.conj_re, hmap]
      rw [hF1_sum.tsum_add hF1c_sum, Complex.add_re, ← he2, ← he1]; ring
    have hsym_pt : ∀ p : (Fin 1 → ℤ) × (Fin 1 → ℤ),
        F₁ p + conj (F₁ (e p)) =
          conj (W p.1) * ha p.2 * (-2 * Real.pi * Complex.I * (p.2 0 : ℂ)) * W (p.1 - p.2) :=
      fun ⟨n, j⟩ ↦ by
      have he1 : (e (n, j)).1 = n - j := rfl
      have he2 : (e (n, j)).2 = -j := rfl
      have heq_sub : (n - j) - (-j) = n := by abel
      have hha_neg : ha (-j) = conj (ha j) := by
        dsimp only [ha]
        rw [RealFracSobolev.val_toFracSobolev, UnitAddTorus.mFourierCoeff_ofRealLp_neg]
      dsimp only [F₁]
      rw [he1, he2, heq_sub, hha_neg]
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, map_ofNat, Pi.sub_apply, Int.cast_sub]
      ring
    have hle_p : ∀ p, ‖F₁ p + conj (F₁ (e p))‖ ≤ ‖W p.1‖ * |b_l1 p.2 * ‖W (p.1 - p.2)‖| :=
      fun ⟨n, j⟩ ↦ by
      have hnn : 0 ≤ b_l1 j * ‖W (n - j)‖ := by dsimp only [b_l1]; positivity
      calc ‖F₁ (n, j) + conj (F₁ (e (n, j)))‖
          = ‖conj (W n)‖ * ‖ha j‖ * ‖(-2 : ℂ) * Real.pi * Complex.I * (j 0 : ℂ)‖ *
              ‖W (n - j)‖ := by
            rw [hsym_pt (n, j), norm_mul, norm_mul, norm_mul]
        _ = ‖W n‖ * (b_l1 j * ‖W (n - j)‖) := by
            rw [Complex.norm_conj, norm_neg_two_pi_I_int]; dsimp only [b_l1]; ring
        _ = ‖W n‖ * |b_l1 j * ‖W (n - j)‖| := by rw [abs_of_nonneg hnn]
        _ ≤ ‖W (n, j).1‖ * |b_l1 (n, j).2 * ‖W ((n, j).1 - (n, j).2)‖| := le_rfl
    have hbd2 := l2_young_conv_tsum_le hW_l2 hW_norm_sq (norm_nonneg wσ)
      hb_l1_abs hb_l1_tsum (hF1_sum.add hF1c_sum) hle_p
    rw [← hre_sym] at hbd2
    have h2abs : |2 * (∑' p, F₁ p).re| = 2 * |(∑' p, F₁ p).re| := by
      rw [abs_mul, abs_of_pos two_pos]
    linarith [h2abs]
  -- Bound piece 2 via `hF2_norm_le`
  have hP2 : |(∑' p, F₂ p).re| ≤ 2 * Real.pi * Cₘ * S₂ * ‖a‖ * ‖wσ‖ ^ 2 :=
    l2_young_conv_tsum_le hW_l2 hW_norm_sq (norm_nonneg wσ)
      hc_l1_abs hc_l1_tsum hF2_sum hF2_norm_le
  rw [hinner_eq]
  calc |(∑' p, F₁ p).re + (∑' p, F₂ p).re|
      ≤ |(∑' p, F₁ p).re| + |(∑' p, F₂ p).re| := abs_add_le _ _
    _ ≤ Real.pi * S₁ * ‖a‖ * ‖wσ‖ ^ 2 + 2 * Real.pi * Cₘ * S₂ * ‖a‖ * ‖wσ‖ ^ 2 :=
        add_le_add hP1 hP2
    _ ≤ (Real.pi * S₁ + 2 * Real.pi * Cₘ * S₂ + 1) * ‖a‖ * ‖wσ‖ ^ 2 := by
        nlinarith [norm_nonneg a, sq_nonneg ‖wσ‖]

/-- Regularized $H^\sigma$ nonlocal derivative bound (`1 / 2 < σ`). -/
theorem exists_const_norm_realMultiplierCLMOfLe_fracMul_derivL_le {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ C > 0, ∀ (θ : (Fin 1 → ℤ) → ℂ) (hHerm : ∀ k, θ (-k) = star (θ k))
      (hθ : ∀ k, ‖θ k‖ ≤ torusBracketSq k ^ (-(1 / 2 : ℝ)))
      (A : RealFracSobolev (Fin 1) σ) (w : RealFracSobolev (Fin 1) (σ + 1)),
      ‖RealFracSobolev.realMultiplierCLMOfLe (C := 1) le_rfl θ hHerm
          (fun k ↦ (hθ k).trans ((Real.rpow_le_one_of_one_le_of_nonpos
            (one_le_torusBracketSq k) (by norm_num)).trans_eq (by simp)))
          (fracMul hσ A (RealFracSobolev.derivL (by linarith : 0 ≤ σ) w))‖ ≤
        C * ‖A‖ * ‖RealFracSobolev.toLower (by linarith : σ ≤ σ + 1) w‖ := by
  have hsum_1 : Summable fun k : Fin 1 → ℤ ↦ torusBracketSq k ^ (-1 : ℝ) :=
    summable_torusBracketSq_rpow_neg (d := Fin 1) (by norm_num)
  have hsum_σ : Summable fun k : Fin 1 → ℤ ↦ torusBracketSq k ^ (-σ) :=
    summable_torusBracketSq_rpow_neg (d := Fin 1) (by simpa using hσ)
  let S₁ : ℝ := Real.sqrt (∑' k : Fin 1 → ℤ, torusBracketSq k ^ (-1 : ℝ))
  let Sσ : ℝ := Real.sqrt (∑' k : Fin 1 → ℤ, torusBracketSq k ^ (-σ))
  let C₁ : ℝ := 2 * Real.pi * max (2 ^ (σ - 1)) (2 ^ (1 - σ))
  let C₂ : ℝ := 2 * Real.pi * (2 ^ (1 - σ) * 3 ^ (2 * σ - 1))
  let Ctot : ℝ := Real.sqrt (3 * (C₁ ^ 2 * (S₁ ^ 2 + Sσ ^ 2) + C₂ ^ 2 * Sσ ^ 2)) + 1
  have hCtot_pos : 0 < Ctot := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  refine ⟨Ctot, hCtot_pos, fun θ hHerm hθ A w ↦ ?_⟩
  let wσ := RealFracSobolev.toLower (by linarith : σ ≤ σ + 1) w
  let dw := RealFracSobolev.derivL (by linarith : 0 ≤ σ) w
  let ha := fun j ↦ mFourierCoeff A.toFracSobolev.val j
  let hw := fun k ↦ mFourierCoeff w.toFracSobolev.val k
  let U : (Fin 1 → ℤ) → ℝ := fun j ↦ torusBracketSq j ^ (σ / 2) * ‖ha j‖
  let V : (Fin 1 → ℤ) → ℝ := fun k ↦ torusBracketSq k ^ (σ / 2) * ‖hw k‖
  have hU_nn : ∀ j, 0 ≤ U j := fun j ↦
    mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _)
  have hV_nn : ∀ k, 0 ≤ V k := fun k ↦
    mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _)
  have hU_l2 : Summable fun j ↦ U j ^ 2 := by
    refine (FracSobolev.hasSum_norm_sq A.toFracSobolev).summable.congr fun j ↦ ?_
    dsimp only [U]
    rw [mul_pow, ← Real.rpow_two (torusBracketSq j ^ (σ / 2)),
      ← Real.rpow_mul (torusBracketSq_pos j).le, div_mul_cancel₀ _ two_ne_zero]
  have hV_l2 : Summable fun k ↦ V k ^ 2 := by
    refine (FracSobolev.hasSum_norm_sq wσ.toFracSobolev).summable.congr fun k ↦ ?_
    dsimp only [V, hw, wσ]
    rw [RealFracSobolev.toFracSobolev_toLower, FracSobolev.val_toLower, mul_pow,
      ← Real.rpow_two (torusBracketSq k ^ (σ / 2)),
      ← Real.rpow_mul (torusBracketSq_pos k).le, div_mul_cancel₀ _ two_ne_zero]
  have hU_sq : ∑' j, U j ^ 2 = ‖A‖ ^ 2 := by
    rw [← RealFracSobolev.norm_toFracSobolev A, FracSobolev.norm_sq_eq_tsum]
    refine tsum_congr fun j ↦ ?_
    dsimp only [U]
    rw [mul_pow, ← Real.rpow_two (torusBracketSq j ^ (σ / 2)),
      ← Real.rpow_mul (torusBracketSq_pos j).le, div_mul_cancel₀ _ two_ne_zero]
  have hV_sq : ∑' k, V k ^ 2 = ‖wσ‖ ^ 2 := by
    rw [← RealFracSobolev.norm_toFracSobolev wσ, FracSobolev.norm_sq_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    dsimp only [V, hw, wσ]
    rw [RealFracSobolev.toFracSobolev_toLower, FracSobolev.val_toLower, mul_pow,
      ← Real.rpow_two (torusBracketSq k ^ (σ / 2)),
      ← Real.rpow_mul (torusBracketSq_pos k).le, div_mul_cancel₀ _ two_ne_zero]
  have ha_sig := summable_torusBracketSq_mul_norm_le (r := 0) (by linarith) A
  have ha_one := summable_torusBracketSq_mul_norm_le (r := σ - 1) (by linarith) A
  let a_sig : (Fin 1 → ℤ) → ℝ := fun j ↦ torusBracketSq j ^ (-σ / 2) * U j
  have ha_sig_eq : ∀ j, |a_sig j| = ‖ha j‖ := fun j ↦ by
    dsimp only [a_sig, U]
    rw [abs_of_nonneg (mul_nonneg (torusBracketSq_rpow_nonneg _ _) (hU_nn j)),
      ← mul_assoc, ← torusBracketSq_rpow_add,
      show -σ / 2 + σ / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have ha_sig_sum : Summable fun j ↦ |a_sig j| := by
    refine ha_sig.1.congr fun j ↦ ?_
    rw [zero_div, Real.rpow_zero, one_mul, ha_sig_eq]
  have ha_sig_tsum : ∑' j, |a_sig j| ≤ Sσ * ‖A‖ := by
    simpa only [ha_sig_eq, zero_div, Real.rpow_zero, one_mul, sub_zero] using ha_sig.2
  let a_one : (Fin 1 → ℤ) → ℝ := fun j ↦ torusBracketSq j ^ (-(1 / 2 : ℝ)) * U j
  have ha_one_eq : ∀ j, |a_one j| = torusBracketSq j ^ ((σ - 1) / 2) * ‖ha j‖ := fun j ↦ by
    dsimp only [a_one, U]
    rw [abs_of_nonneg (mul_nonneg (torusBracketSq_rpow_nonneg _ _) (hU_nn j)),
      ← mul_assoc, ← torusBracketSq_rpow_add,
      show -(1 / 2 : ℝ) + σ / 2 = (σ - 1) / 2 by ring]
  have ha_one_sum : Summable fun j ↦ |a_one j| := ha_one.1.congr fun j ↦ (ha_one_eq j).symm
  have ha_one_tsum : ∑' j, |a_one j| ≤ S₁ * ‖A‖ := by
    have heq_s : ∑' k : Fin 1 → ℤ, torusBracketSq k ^ (-(σ - (σ - 1))) =
        ∑' k : Fin 1 → ℤ, torusBracketSq k ^ (-1 : ℝ) := by
      refine tsum_congr fun k ↦ by congr 1; ring
    simpa only [ha_one_eq, heq_s] using ha_one.2
  have hhy_sig := discrete_young_l1_l2 ha_sig_sum hV_l2
  have hhy_one := discrete_young_l1_l2 ha_one_sum hV_l2
  have hdw_l2 : Summable fun k ↦ ‖mFourierCoeff dw.toFracSobolev.val k‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (FracSobolev.hasSum_norm_sq dw.toFracSobolev).summable
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_torusBracketSq_rpow (by linarith) k)
  have hhy_dw := discrete_young_l1_l2 ha_sig_sum hdw_l2
  have hcs_UV : ∀ n, Summable (fun j ↦ U j * V (n - j)) ∧
      (∑' j, U j * V (n - j)) ≤ ‖A‖ * ‖wσ‖ := fun n ↦ by
    have hV_shift : Summable fun j ↦ V (n - j) ^ 2 :=
      (Equiv.subLeft n).summable_iff.2 hV_l2
    have hcs := cs_summable_tsum_le hU_l2 hV_shift
    have heq : (fun j ↦ |U j * V (n - j)|) = fun j ↦ U j * V (n - j) := by
      ext j; exact abs_of_nonneg (mul_nonneg (hU_nn j) (hV_nn (n - j)))
    have hV_sum : ∑' j, V (n - j) ^ 2 = ‖wσ‖ ^ 2 :=
      ((Equiv.subLeft n).tsum_eq (fun k ↦ V k ^ 2)).trans hV_sq
    rw [heq, hU_sq, hV_sum, Real.sqrt_sq (norm_nonneg A), Real.sqrt_sq (norm_nonneg wσ)] at hcs
    exact hcs
  let M_res := RealFracSobolev.realMultiplierCLMOfLe (C := 1) le_rfl θ hHerm
    (fun k ↦ (hθ k).trans ((Real.rpow_le_one_of_one_le_of_nonpos
      (one_le_torusBracketSq k) (by norm_num)).trans_eq (by simp)))
    (fracMul hσ A dw)
  have hterm_pt : ∀ n : Fin 1 → ℤ,
      torusBracketSq n ^ (σ / 2) * ‖mFourierCoeff M_res.toFracSobolev.val n‖ ≤
        C₁ * (∑' j, |a_one j * V (n - j)| + ∑' j, |a_sig j * V (n - j)|) +
          C₂ * (torusBracketSq n ^ (-σ / 2) * ‖A‖ * ‖wσ‖) := fun n ↦ by
    have hcoeff : mFourierCoeff M_res.toFracSobolev.val n =
        θ n * ∑' j, ha j * mFourierCoeff dw.toFracSobolev.val (n - j) := by
      dsimp only [M_res]
      rw [RealFracSobolev.mFourierCoeff_realMultiplierCLMOfLe, mFourierCoeff_fracMul]
    have hsum_j : Summable fun j ↦ ‖ha j * mFourierCoeff dw.toFracSobolev.val (n - j)‖ := by
      refine (hhy_dw.1 n).congr fun j ↦ ?_
      rw [abs_mul, abs_of_nonneg (norm_nonneg _), ha_sig_eq, norm_mul]
    have hnorm_c : torusBracketSq n ^ (σ / 2) * ‖mFourierCoeff M_res.toFracSobolev.val n‖ ≤
        torusBracketSq n ^ ((σ - 1) / 2) *
          ∑' j, ‖ha j‖ * ‖mFourierCoeff dw.toFracSobolev.val (n - j)‖ := by
      rw [hcoeff, norm_mul]
      calc torusBracketSq n ^ (σ / 2) *
            (‖θ n‖ * ‖∑' j, ha j * mFourierCoeff dw.toFracSobolev.val (n - j)‖)
          ≤ torusBracketSq n ^ (σ / 2) *
              (torusBracketSq n ^ (-(1 / 2 : ℝ)) *
                ∑' j, ‖ha j * mFourierCoeff dw.toFracSobolev.val (n - j)‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hθ n) (norm_tsum_le_tsum_norm hsum_j) (norm_nonneg _)
                (torusBracketSq_rpow_nonneg _ _))
              (torusBracketSq_rpow_nonneg _ _)
        _ = (torusBracketSq n ^ (σ / 2) * torusBracketSq n ^ (-(1 / 2 : ℝ))) *
              ∑' j, ‖ha j‖ * ‖mFourierCoeff dw.toFracSobolev.val (n - j)‖ := by
            simp_rw [norm_mul]; ring
        _ = torusBracketSq n ^ ((σ - 1) / 2) *
              ∑' j, ‖ha j‖ * ‖mFourierCoeff dw.toFracSobolev.val (n - j)‖ := by
            rw [← torusBracketSq_rpow_add]; congr 2; ring
    have hpt_j : ∀ j : Fin 1 → ℤ,
        torusBracketSq n ^ ((σ - 1) / 2) *
            (‖ha j‖ * ‖mFourierCoeff dw.toFracSobolev.val (n - j)‖) ≤
          C₁ * (|a_one j * V (n - j)| + |a_sig j * V (n - j)|) +
            C₂ * (torusBracketSq n ^ (-σ / 2) * (U j * V (n - j))) := fun j ↦ by
      have hdw_j : ‖mFourierCoeff dw.toFracSobolev.val (n - j)‖ ≤
          2 * Real.pi * torusBracketSq (n - j) ^ ((1 - σ) / 2) * V (n - j) := by
        have hknj : |((n - j) 0 : ℝ)| ≤ torusBracketSq (n - j) ^ (1 / 2 : ℝ) := by
          have h1' : |((n - j) 0 : ℝ)| ^ 2 ≤ torusBracketSq (n - j) := by
            simp [torusBracketSq_apply, sq_abs]
          have hs := Real.sqrt_le_sqrt h1'
          rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_eq_rpow] at hs
        have hpow_nj : torusBracketSq (n - j) ^ (1 / 2 : ℝ) =
            torusBracketSq (n - j) ^ ((1 - σ) / 2) * torusBracketSq (n - j) ^ (σ / 2) := by
          rw [← torusBracketSq_rpow_add]; congr 1; ring
        have hdw_norm : ‖mFourierCoeff dw.toFracSobolev.val (n - j)‖ =
            2 * Real.pi * |((n - j) 0 : ℝ)| * ‖mFourierCoeff w.toFracSobolev.val (n - j)‖ := by
          dsimp only [dw]
          rw [RealFracSobolev.mFourierCoeff_derivL, norm_mul, norm_two_pi_I_int]
        rw [hdw_norm]
        calc 2 * Real.pi * |((n - j) 0 : ℝ)| * ‖mFourierCoeff w.toFracSobolev.val (n - j)‖
            ≤ 2 * Real.pi * torusBracketSq (n - j) ^ (1 / 2 : ℝ) *
                ‖mFourierCoeff w.toFracSobolev.val (n - j)‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hknj (by positivity)) (norm_nonneg _)
          _ = 2 * Real.pi * torusBracketSq (n - j) ^ ((1 - σ) / 2) * V (n - j) := by
              rw [hpow_nj]; dsimp only [V, hw]; ring
      have hV_eq1 : |a_one j * V (n - j)| =
          torusBracketSq j ^ ((σ - 1) / 2) * ‖ha j‖ * V (n - j) := by
        rw [abs_mul, ha_one_eq, abs_of_nonneg (hV_nn (n - j))]
      have hV_eqs : |a_sig j * V (n - j)| = ‖ha j‖ * V (n - j) := by
        rw [abs_mul, ha_sig_eq, abs_of_nonneg (hV_nn (n - j))]
      have hstep1 : torusBracketSq n ^ ((σ - 1) / 2) *
            (‖ha j‖ * ‖mFourierCoeff dw.toFracSobolev.val (n - j)‖) ≤
          2 * Real.pi * (torusBracketSq n ^ ((σ - 1) / 2) * ‖ha j‖ *
            torusBracketSq (n - j) ^ ((1 - σ) / 2) * V (n - j)) := by
        calc torusBracketSq n ^ ((σ - 1) / 2) *
              (‖ha j‖ * ‖mFourierCoeff dw.toFracSobolev.val (n - j)‖)
            ≤ torusBracketSq n ^ ((σ - 1) / 2) *
                (‖ha j‖ * (2 * Real.pi * torusBracketSq (n - j) ^ ((1 - σ) / 2) * V (n - j))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hdw_j (norm_nonneg _))
                (torusBracketSq_rpow_nonneg _ _)
          _ = _ := by ring
      have hcore : torusBracketSq n ^ ((σ - 1) / 2) * ‖ha j‖ *
            torusBracketSq (n - j) ^ ((1 - σ) / 2) * V (n - j) ≤
          max (2 ^ (σ - 1)) (2 ^ (1 - σ)) * (|a_one j * V (n - j)| + |a_sig j * V (n - j)|) +
            (2 ^ (1 - σ) * 3 ^ (2 * σ - 1)) *
              (torusBracketSq n ^ (-σ / 2) * (U j * V (n - j))) := by
        by_cases h1σ : 1 ≤ σ
        · have hpeetre := torusBracketSq_submul_rpow_half_real (by linarith : 0 ≤ σ - 1) n j
          have hnj_le1 : torusBracketSq (n - j) ^ ((1 - σ) / 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (one_le_torusBracketSq _) (by linarith)
          have hnj_cancel :
              torusBracketSq (n - j) ^ ((σ - 1) / 2) *
                torusBracketSq (n - j) ^ ((1 - σ) / 2) = 1 := by
            rw [← torusBracketSq_rpow_add, show (σ - 1) / 2 + (1 - σ) / 2 = 0 by ring,
              Real.rpow_zero]
          calc torusBracketSq n ^ ((σ - 1) / 2) * ‖ha j‖ *
                torusBracketSq (n - j) ^ ((1 - σ) / 2) * V (n - j)
              ≤ 2 ^ (σ - 1) * (torusBracketSq j ^ ((σ - 1) / 2) +
                    torusBracketSq (n - j) ^ ((σ - 1) / 2)) * ‖ha j‖ *
                  torusBracketSq (n - j) ^ ((1 - σ) / 2) * V (n - j) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hpeetre (norm_nonneg _))
                    (torusBracketSq_rpow_nonneg _ _))
                  (hV_nn (n - j))
            _ = 2 ^ (σ - 1) * (torusBracketSq j ^ ((σ - 1) / 2) * ‖ha j‖ * V (n - j) *
                    torusBracketSq (n - j) ^ ((1 - σ) / 2) +
                  (torusBracketSq (n - j) ^ ((σ - 1) / 2) *
                      torusBracketSq (n - j) ^ ((1 - σ) / 2)) *
                    (‖ha j‖ * V (n - j))) := by ring
            _ ≤ 2 ^ (σ - 1) * (|a_one j * V (n - j)| * 1 + 1 * |a_sig j * V (n - j)|) := by
                rw [← hV_eq1, ← hV_eqs, hnj_cancel]
                exact mul_le_mul_of_nonneg_left
                  (add_le_add (mul_le_mul_of_nonneg_left hnj_le1 (abs_nonneg _)) le_rfl)
                  (by positivity)
            _ ≤ max (2 ^ (σ - 1)) (2 ^ (1 - σ)) *
                  (|a_one j * V (n - j)| + |a_sig j * V (n - j)|) := by
                rw [mul_one, one_mul]
                exact mul_le_mul_of_nonneg_right (le_max_left _ _)
                  (add_nonneg (abs_nonneg _) (abs_nonneg _))
            _ ≤ _ := le_add_of_nonneg_right
                (mul_nonneg (by positivity)
                  (mul_nonneg (torusBracketSq_rpow_nonneg _ _)
                    (mul_nonneg (hU_nn j) (hV_nn (n - j)))))
        · push Not at h1σ
          by_cases hcase : |((n - j) 0 : ℝ)| ≤ 2 * |(j 0 : ℝ)|
          · have hnj_br : torusBracketSq (n - j) ≤ 4 * torusBracketSq j := by
              have hsq : ((n - j) 0 : ℝ) ^ 2 ≤ 4 * (j 0 : ℝ) ^ 2 := by
                calc ((n - j) 0 : ℝ) ^ 2 = |((n - j) 0 : ℝ)| ^ 2 := (sq_abs _).symm
                  _ ≤ (2 * |(j 0 : ℝ)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcase 2
                  _ = 4 * (j 0 : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
              simp only [torusBracketSq_apply, Finset.univ_unique, Fin.default_eq_zero,
                Finset.sum_singleton]
              linarith
            have hn_br : torusBracketSq n ≤ 9 * torusBracketSq j := by
              have hn_abs : |(n 0 : ℝ)| ≤ 3 * |(j 0 : ℝ)| := by
                have htri : |(n 0 : ℝ)| ≤ |((n - j) 0 : ℝ)| + |(j 0 : ℝ)| := by
                  simpa only [Pi.sub_apply, Int.cast_sub, sub_add_cancel] using
                    abs_add_le (((n - j) 0 : ℝ)) ((j 0 : ℝ))
                linarith
              have hsq : (n 0 : ℝ) ^ 2 ≤ 9 * (j 0 : ℝ) ^ 2 := by
                calc (n 0 : ℝ) ^ 2 = |(n 0 : ℝ)| ^ 2 := (sq_abs _).symm
                  _ ≤ (3 * |(j 0 : ℝ)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hn_abs 2
                  _ = 9 * (j 0 : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
              simp only [torusBracketSq_apply, Finset.univ_unique, Fin.default_eq_zero,
                Finset.sum_singleton]
              linarith
            have hnj_pow : torusBracketSq (n - j) ^ ((1 - σ) / 2) ≤
                2 ^ (1 - σ) * torusBracketSq j ^ ((1 - σ) / 2) := by
              have h1 := Real.rpow_le_rpow (torusBracketSq_pos _).le hnj_br
                (by linarith : 0 ≤ (1 - σ) / 2)
              rw [rpow_four_mul (torusBracketSq_pos _).le,
                show 2 * ((1 - σ) / 2) = 1 - σ by ring] at h1
              exact h1
            have hj_pow : torusBracketSq j ^ ((1 - 2 * σ) / 2) ≤
                3 ^ (2 * σ - 1) * torusBracketSq n ^ ((1 - 2 * σ) / 2) := by
              have hr : 0 ≤ (2 * σ - 1) / 2 := by linarith
              have h1 := Real.rpow_le_rpow (torusBracketSq_pos _).le hn_br hr
              rw [rpow_nine_mul (torusBracketSq_pos _).le,
                show 2 * ((2 * σ - 1) / 2) = 2 * σ - 1 by ring] at h1
              have hjn : torusBracketSq j ^ ((1 - 2 * σ) / 2) *
                  torusBracketSq j ^ ((2 * σ - 1) / 2) = 1 := by
                rw [← torusBracketSq_rpow_add,
                  show (1 - 2 * σ) / 2 + (2 * σ - 1) / 2 = 0 by ring, Real.rpow_zero]
              have hnn : torusBracketSq n ^ ((1 - 2 * σ) / 2) *
                  torusBracketSq n ^ ((2 * σ - 1) / 2) = 1 := by
                rw [← torusBracketSq_rpow_add,
                  show (1 - 2 * σ) / 2 + (2 * σ - 1) / 2 = 0 by ring, Real.rpow_zero]
              have hrest_nn : 0 ≤ torusBracketSq n ^ ((1 - 2 * σ) / 2) *
                  torusBracketSq j ^ ((1 - 2 * σ) / 2) :=
                mul_nonneg (torusBracketSq_rpow_nonneg _ _) (torusBracketSq_rpow_nonneg _ _)
              calc torusBracketSq j ^ ((1 - 2 * σ) / 2)
                  = torusBracketSq n ^ ((2 * σ - 1) / 2) *
                      (torusBracketSq n ^ ((1 - 2 * σ) / 2) *
                        torusBracketSq j ^ ((1 - 2 * σ) / 2)) := by
                    calc torusBracketSq j ^ ((1 - 2 * σ) / 2)
                        = 1 * torusBracketSq j ^ ((1 - 2 * σ) / 2) := (one_mul _).symm
                      _ = (torusBracketSq n ^ ((2 * σ - 1) / 2) *
                            torusBracketSq n ^ ((1 - 2 * σ) / 2)) *
                            torusBracketSq j ^ ((1 - 2 * σ) / 2) := by
                          rw [mul_comm (torusBracketSq n ^ ((2 * σ - 1) / 2)), hnn]
                      _ = _ := by ring
                _ ≤ (3 ^ (2 * σ - 1) * torusBracketSq j ^ ((2 * σ - 1) / 2)) *
                      (torusBracketSq n ^ ((1 - 2 * σ) / 2) *
                        torusBracketSq j ^ ((1 - 2 * σ) / 2)) :=
                    mul_le_mul_of_nonneg_right h1 hrest_nn
                _ = 3 ^ (2 * σ - 1) * torusBracketSq n ^ ((1 - 2 * σ) / 2) *
                      (torusBracketSq j ^ ((1 - 2 * σ) / 2) *
                        torusBracketSq j ^ ((2 * σ - 1) / 2)) := by ring
                _ = 3 ^ (2 * σ - 1) * torusBracketSq n ^ ((1 - 2 * σ) / 2) := by
                    rw [hjn, mul_one]
            have hha_U : ‖ha j‖ = torusBracketSq j ^ (-σ / 2) * U j := by
              dsimp only [U]
              rw [← mul_assoc, ← torusBracketSq_rpow_add, show -σ / 2 + σ / 2 = 0 by ring,
                Real.rpow_zero, one_mul]
            calc torusBracketSq n ^ ((σ - 1) / 2) * ‖ha j‖ *
                  torusBracketSq (n - j) ^ ((1 - σ) / 2) * V (n - j)
                ≤ torusBracketSq n ^ ((σ - 1) / 2) * (torusBracketSq j ^ (-σ / 2) * U j) *
                    (2 ^ (1 - σ) * torusBracketSq j ^ ((1 - σ) / 2)) * V (n - j) := by
                  rw [hha_U]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hnj_pow
                      (mul_nonneg (torusBracketSq_rpow_nonneg _ _)
                        (mul_nonneg (torusBracketSq_rpow_nonneg _ _) (hU_nn j))))
                    (hV_nn (n - j))
              _ = 2 ^ (1 - σ) * torusBracketSq n ^ ((σ - 1) / 2) *
                    (torusBracketSq j ^ (-σ / 2) * torusBracketSq j ^ ((1 - σ) / 2)) *
                    (U j * V (n - j)) := by ring
              _ = 2 ^ (1 - σ) * torusBracketSq n ^ ((σ - 1) / 2) *
                    torusBracketSq j ^ ((1 - 2 * σ) / 2) * (U j * V (n - j)) := by
                  rw [← torusBracketSq_rpow_add,
                    show -σ / 2 + (1 - σ) / 2 = (1 - 2 * σ) / 2 by ring]
              _ ≤ 2 ^ (1 - σ) * torusBracketSq n ^ ((σ - 1) / 2) *
                    (3 ^ (2 * σ - 1) * torusBracketSq n ^ ((1 - 2 * σ) / 2)) *
                    (U j * V (n - j)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hj_pow
                      (mul_nonneg (by positivity) (torusBracketSq_rpow_nonneg _ _)))
                    (mul_nonneg (hU_nn j) (hV_nn (n - j)))
              _ = (2 ^ (1 - σ) * 3 ^ (2 * σ - 1)) *
                    ((torusBracketSq n ^ ((σ - 1) / 2) * torusBracketSq n ^ ((1 - 2 * σ) / 2)) *
                      (U j * V (n - j))) := by ring
              _ = (2 ^ (1 - σ) * 3 ^ (2 * σ - 1)) *
                    (torusBracketSq n ^ (-σ / 2) * (U j * V (n - j))) := by
                  rw [← torusBracketSq_rpow_add,
                    show (σ - 1) / 2 + (1 - 2 * σ) / 2 = -σ / 2 by ring]
              _ ≤ _ := le_add_of_nonneg_left
                  (mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
          · push Not at hcase
            have hnj_br : torusBracketSq (n - j) ≤ 4 * torusBracketSq n := by
              have hnj_abs : |((n - j) 0 : ℝ)| ≤ 2 * |(n 0 : ℝ)| := by
                have htri : |((n - j) 0 : ℝ)| ≤ |(n 0 : ℝ)| + |(j 0 : ℝ)| := by
                  simpa only [Pi.sub_apply, Int.cast_sub] using abs_sub (n 0 : ℝ) (j 0 : ℝ)
                linarith
              have hsq : ((n - j) 0 : ℝ) ^ 2 ≤ 4 * (n 0 : ℝ) ^ 2 := by
                calc ((n - j) 0 : ℝ) ^ 2 = |((n - j) 0 : ℝ)| ^ 2 := (sq_abs _).symm
                  _ ≤ (2 * |(n 0 : ℝ)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hnj_abs 2
                  _ = 4 * (n 0 : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
              simp only [torusBracketSq_apply, Finset.univ_unique, Fin.default_eq_zero,
                Finset.sum_singleton]
              linarith
            have hnj_pow : torusBracketSq (n - j) ^ ((1 - σ) / 2) ≤
                2 ^ (1 - σ) * torusBracketSq n ^ ((1 - σ) / 2) := by
              have h1 := Real.rpow_le_rpow (torusBracketSq_pos _).le hnj_br
                (by linarith : 0 ≤ (1 - σ) / 2)
              rw [rpow_four_mul (torusBracketSq_pos _).le,
                show 2 * ((1 - σ) / 2) = 1 - σ by ring] at h1
              exact h1
            have hn_cancel :
                torusBracketSq n ^ ((σ - 1) / 2) * torusBracketSq n ^ ((1 - σ) / 2) = 1 := by
              rw [← torusBracketSq_rpow_add,
                show (σ - 1) / 2 + (1 - σ) / 2 = 0 by ring, Real.rpow_zero]
            calc torusBracketSq n ^ ((σ - 1) / 2) * ‖ha j‖ *
                  torusBracketSq (n - j) ^ ((1 - σ) / 2) * V (n - j)
                ≤ torusBracketSq n ^ ((σ - 1) / 2) * ‖ha j‖ *
                    (2 ^ (1 - σ) * torusBracketSq n ^ ((1 - σ) / 2)) * V (n - j) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hnj_pow
                      (mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _)))
                    (hV_nn (n - j))
              _ = 2 ^ (1 - σ) *
                    (torusBracketSq n ^ ((σ - 1) / 2) * torusBracketSq n ^ ((1 - σ) / 2)) *
                    (‖ha j‖ * V (n - j)) := by ring
              _ = 2 ^ (1 - σ) * |a_sig j * V (n - j)| := by rw [hn_cancel, mul_one, hV_eqs]
              _ ≤ max (2 ^ (σ - 1)) (2 ^ (1 - σ)) *
                    (|a_one j * V (n - j)| + |a_sig j * V (n - j)|) :=
                  mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left (abs_nonneg _))
                    (abs_nonneg _) (by positivity)
              _ ≤ _ := le_add_of_nonneg_right
                  (mul_nonneg (by positivity)
                    (mul_nonneg (torusBracketSq_rpow_nonneg _ _)
                      (mul_nonneg (hU_nn j) (hV_nn (n - j)))))
      exact hstep1.trans (by
        have hm := mul_le_mul_of_nonneg_left hcore (by positivity : 0 ≤ 2 * Real.pi)
        dsimp only [C₁, C₂]; linarith)
    have hsum_lhs : Summable fun j ↦
        torusBracketSq n ^ ((σ - 1) / 2) *
          (‖ha j‖ * ‖mFourierCoeff dw.toFracSobolev.val (n - j)‖) :=
      (hsum_j.congr fun j ↦ norm_mul _ _).mul_left _
    have hsum_rhs : Summable fun j ↦
        C₁ * (|a_one j * V (n - j)| + |a_sig j * V (n - j)|) +
          C₂ * (torusBracketSq n ^ (-σ / 2) * (U j * V (n - j))) :=
      (((hhy_one.1 n).add (hhy_sig.1 n)).mul_left C₁).add
        (((hcs_UV n).1.mul_left (torusBracketSq n ^ (-σ / 2))).mul_left C₂)
    have hts := hsum_lhs.tsum_le_tsum hpt_j hsum_rhs
    rw [tsum_mul_left] at hts
    rw [Summable.tsum_add (((hhy_one.1 n).add (hhy_sig.1 n)).mul_left C₁)
        (((hcs_UV n).1.mul_left (torusBracketSq n ^ (-σ / 2))).mul_left C₂),
      tsum_mul_left, tsum_mul_left, tsum_mul_left,
      (hhy_one.1 n).tsum_add (hhy_sig.1 n)] at hts
    have hfin := hnorm_c.trans hts
    calc torusBracketSq n ^ (σ / 2) * ‖mFourierCoeff M_res.toFracSobolev.val n‖
        ≤ C₁ * (∑' j, |a_one j * V (n - j)| + ∑' j, |a_sig j * V (n - j)|) +
            C₂ * (torusBracketSq n ^ (-σ / 2) * ∑' j, U j * V (n - j)) := hfin
      _ ≤ C₁ * (∑' j, |a_one j * V (n - j)| + ∑' j, |a_sig j * V (n - j)|) +
            C₂ * (torusBracketSq n ^ (-σ / 2) * (‖A‖ * ‖wσ‖)) :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hcs_UV n).2 (torusBracketSq_rpow_nonneg _ _))
              (by dsimp only [C₂]; positivity))
      _ = _ := by ring
  -- Square and sum over `n`
  let Y₁ : (Fin 1 → ℤ) → ℝ := fun n ↦ ∑' j, |a_one j * V (n - j)|
  let Y₂ : (Fin 1 → ℤ) → ℝ := fun n ↦ ∑' j, |a_sig j * V (n - j)|
  let Y₃ : (Fin 1 → ℤ) → ℝ := fun n ↦ torusBracketSq n ^ (-σ / 2) * ‖A‖ * ‖wσ‖
  have hY₃_sum : Summable fun n ↦ Y₃ n ^ 2 := by
    refine (hsum_σ.mul_right (‖A‖ ^ 2 * ‖wσ‖ ^ 2)).congr fun n ↦ ?_
    dsimp only [Y₃]
    rw [mul_pow, mul_pow, ← Real.rpow_two (torusBracketSq n ^ (-σ / 2)),
      ← Real.rpow_mul (torusBracketSq_pos n).le, show (-σ / 2) * 2 = -σ by ring]
    ring
  have hY₃_tsum : ∑' n, Y₃ n ^ 2 = Sσ ^ 2 * ‖A‖ ^ 2 * ‖wσ‖ ^ 2 := by
    have heq : (fun n ↦ Y₃ n ^ 2) = fun n ↦ torusBracketSq n ^ (-σ) * (‖A‖ ^ 2 * ‖wσ‖ ^ 2) := by
      ext n; dsimp only [Y₃]
      rw [mul_pow, mul_pow, ← Real.rpow_two (torusBracketSq n ^ (-σ / 2)),
        ← Real.rpow_mul (torusBracketSq_pos n).le, show (-σ / 2) * 2 = -σ by ring]
      ring
    rw [heq, tsum_mul_right]
    have hSσ_sq : Sσ ^ 2 = ∑' k : Fin 1 → ℤ, torusBracketSq k ^ (-σ) :=
      Real.sq_sqrt (tsum_nonneg fun _ ↦ torusBracketSq_rpow_nonneg _ _)
    rw [← hSσ_sq]; ring
  have hY₁_tsum : ∑' n, Y₁ n ^ 2 ≤ S₁ ^ 2 * ‖A‖ ^ 2 * ‖wσ‖ ^ 2 := by
    refine hhy_one.2.2.trans ?_
    rw [hV_sq]
    have h1 : (∑' j, |a_one j|) ^ 2 ≤ (S₁ * ‖A‖) ^ 2 :=
      pow_le_pow_left₀ (tsum_nonneg fun _ ↦ abs_nonneg _) ha_one_tsum 2
    calc (∑' j, |a_one j|) ^ 2 * ‖wσ‖ ^ 2
        ≤ (S₁ * ‖A‖) ^ 2 * ‖wσ‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = _ := by ring
  have hY₂_tsum : ∑' n, Y₂ n ^ 2 ≤ Sσ ^ 2 * ‖A‖ ^ 2 * ‖wσ‖ ^ 2 := by
    refine hhy_sig.2.2.trans ?_
    rw [hV_sq]
    have h1 : (∑' j, |a_sig j|) ^ 2 ≤ (Sσ * ‖A‖) ^ 2 :=
      pow_le_pow_left₀ (tsum_nonneg fun _ ↦ abs_nonneg _) ha_sig_tsum 2
    calc (∑' j, |a_sig j|) ^ 2 * ‖wσ‖ ^ 2
        ≤ (Sσ * ‖A‖) ^ 2 * ‖wσ‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = _ := by ring
  have hpt_sq : ∀ n : Fin 1 → ℤ,
      torusBracketSq n ^ σ * ‖mFourierCoeff M_res.toFracSobolev.val n‖ ^ 2 ≤
        3 * (C₁ ^ 2 * Y₁ n ^ 2 + C₁ ^ 2 * Y₂ n ^ 2 + C₂ ^ 2 * Y₃ n ^ 2) := fun n ↦ by
    have h1 := pow_le_pow_left₀
      (mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _)) (hterm_pt n) 2
    rw [mul_pow, ← Real.rpow_two (torusBracketSq n ^ (σ / 2)),
      ← Real.rpow_mul (torusBracketSq_pos n).le, div_mul_cancel₀ _ two_ne_zero] at h1
    have h3 : (C₁ * Y₁ n + C₁ * Y₂ n + C₂ * Y₃ n) ^ 2 ≤
        3 * (C₁ ^ 2 * Y₁ n ^ 2 + C₁ ^ 2 * Y₂ n ^ 2 + C₂ ^ 2 * Y₃ n ^ 2) := by
      have hs := sq_sum_three_le (C₁ * Y₁ n) (C₁ * Y₂ n) (C₂ * Y₃ n)
      simpa only [mul_pow] using hs
    have h_eq : C₁ * (∑' j, |a_one j * V (n - j)| + ∑' j, |a_sig j * V (n - j)|) +
        C₂ * (torusBracketSq n ^ (-σ / 2) * ‖A‖ * ‖wσ‖) =
        C₁ * Y₁ n + C₁ * Y₂ n + C₂ * Y₃ n := by
      dsimp only [Y₁, Y₂, Y₃]; ring
    rw [h_eq] at h1
    exact h1.trans h3
  have hsum_rhs : Summable fun n ↦
      3 * (C₁ ^ 2 * Y₁ n ^ 2 + C₁ ^ 2 * Y₂ n ^ 2 + C₂ ^ 2 * Y₃ n ^ 2) :=
    (((hhy_one.2.1.mul_left (C₁ ^ 2)).add (hhy_sig.2.1.mul_left (C₁ ^ 2))).add
      (hY₃_sum.mul_left (C₂ ^ 2))).mul_left 3
  have hM_sq : ‖M_res‖ ^ 2 ≤ (Ctot * ‖A‖ * ‖wσ‖) ^ 2 := by
    rw [← RealFracSobolev.norm_toFracSobolev M_res, FracSobolev.norm_sq_eq_tsum]
    have hle := (FracSobolev.hasSum_norm_sq M_res.toFracSobolev).summable.tsum_le_tsum
      hpt_sq hsum_rhs
    rw [tsum_mul_left,
      ((hhy_one.2.1.mul_left (C₁ ^ 2)).add (hhy_sig.2.1.mul_left (C₁ ^ 2))).tsum_add
        (hY₃_sum.mul_left (C₂ ^ 2)),
      (hhy_one.2.1.mul_left (C₁ ^ 2)).tsum_add (hhy_sig.2.1.mul_left (C₁ ^ 2)),
      tsum_mul_left, tsum_mul_left, tsum_mul_left] at hle
    have hC_sq : 3 * (C₁ ^ 2 * (S₁ ^ 2 + Sσ ^ 2) + C₂ ^ 2 * Sσ ^ 2) ≤ Ctot ^ 2 := by
      have hS_nn : 0 ≤ S₁ ^ 2 + Sσ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hnonneg : 0 ≤ 3 * (C₁ ^ 2 * (S₁ ^ 2 + Sσ ^ 2) + C₂ ^ 2 * Sσ ^ 2) :=
        mul_nonneg (by norm_num)
          (add_nonneg (mul_nonneg (sq_nonneg _) hS_nn) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      exact le_sqrt_add_one_sq hnonneg
    calc ∑' n, torusBracketSq n ^ σ * ‖mFourierCoeff M_res.toFracSobolev.val n‖ ^ 2
        ≤ 3 * (C₁ ^ 2 * ∑' n, Y₁ n ^ 2 + C₁ ^ 2 * ∑' n, Y₂ n ^ 2 + C₂ ^ 2 * ∑' n, Y₃ n ^ 2) :=
          hle
      _ ≤ 3 * (C₁ ^ 2 * (S₁ ^ 2 * ‖A‖ ^ 2 * ‖wσ‖ ^ 2) +
            C₁ ^ 2 * (Sσ ^ 2 * ‖A‖ ^ 2 * ‖wσ‖ ^ 2) +
            C₂ ^ 2 * (Sσ ^ 2 * ‖A‖ ^ 2 * ‖wσ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add
              (add_le_add (mul_le_mul_of_nonneg_left hY₁_tsum (sq_nonneg _))
                (mul_le_mul_of_nonneg_left hY₂_tsum (sq_nonneg _)))
              (mul_le_mul_of_nonneg_left hY₃_tsum.le (sq_nonneg _)))
            (by norm_num)
      _ = (3 * (C₁ ^ 2 * (S₁ ^ 2 + Sσ ^ 2) + C₂ ^ 2 * Sσ ^ 2)) * ‖A‖ ^ 2 * ‖wσ‖ ^ 2 := by ring
      _ ≤ Ctot ^ 2 * ‖A‖ ^ 2 * ‖wσ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_sq (sq_nonneg _)) (sq_nonneg _)
      _ = (Ctot * ‖A‖ * ‖wσ‖) ^ 2 := by ring
  have hCtot_nn : 0 ≤ Ctot := add_nonneg (Real.sqrt_nonneg _) zero_le_one
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (mul_nonneg hCtot_nn (norm_nonneg A)) (norm_nonneg wσ)) hM_sq

end Papers.arxiv_2202_07110
