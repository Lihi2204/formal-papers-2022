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

public import Papers.arxiv_2208_07996.ShiftingTheoremPointwise

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shifting Debiasing Mean Squared Error Theorem: Expected Shift Second Moment

This module formalizes the $O(n^{-2}) + O(n^{-5/2})$ asymptotic bound for $\mathbb{E}[\bar{c}^2]$
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.est_expectedShiftC_sq`:
  upper bound $\mathbb{E}[\bar{c}^2] \le \frac{\sigma_2^2}{4n^2} + O(n^{-5/2})$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:I_est}` (§6.2.1): `est_expectedShiftC_sq`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 3: Asymptotic Estimates for Expected Shift and Bootstrap Fluctuation -/

private lemma integrable_emp_norm_pow_scaled {d n k : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (hk : k ≤ 8) :
    Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ((n : ℝ) ^ 4)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ k))
      (sampleLaw μ n) := by
  have hsum : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ k)
      (sampleLaw μ n) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_norm_eval_sub_sampleAvg_pow (hμ.integrable_norm_sub_xStar_pow hk) i le_rfl
  exact (hsum.const_mul (n : ℝ)⁻¹).const_mul ((n : ℝ) ^ 4)⁻¹

private lemma integral_A_sq_le {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {C_emp : ℝ}
    (he : |((n : ℝ) ^ 4)⁻¹ *
        ∫ x, (∑ i : Fin n, quadForm (hessianMatrix F (xStar μ)) (x i - sampleAvg x)) ^ 2
          ∂sampleLaw μ n -
        (Matrix.trace (moment2Matrix μ * hessianMatrix F (xStar μ))) ^ 2 / (n : ℝ) ^ 2| ≤
      C_emp / (n : ℝ) ^ 3) :
    ∫ x, ((2 * (n : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, quadForm (hessianMatrix F (xStar μ)) (x i - sampleAvg x)) ^ 2
        ∂sampleLaw μ n ≤
      (sigma2 F μ) ^ 2 / (4 * (n : ℝ) ^ 2) + C_emp / 4 / (n : ℝ) ^ 3 := by
  have hrew : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((2 * (n : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, quadForm (hessianMatrix F (xStar μ)) (x i - sampleAvg x)) ^ 2) =
      fun x ↦ (1 / 4 : ℝ) * (((n : ℝ) ^ 4)⁻¹ *
        (∑ i : Fin n, quadForm (hessianMatrix F (xStar μ)) (x i - sampleAvg x)) ^ 2) := by
    funext x
    ring
  rw [hrew, integral_const_mul]
  have htr : Matrix.trace (moment2Matrix μ * hessianMatrix F (xStar μ)) = sigma2 F μ :=
    (sigma2_eq_trace F μ).symm
  have he2 := (abs_le.mp he).2
  rw [htr] at he2
  have he' : ((n : ℝ) ^ 4)⁻¹ *
      ∫ x, (∑ i : Fin n, quadForm (hessianMatrix F (xStar μ)) (x i - sampleAvg x)) ^ 2
        ∂sampleLaw μ n ≤
      (sigma2 F μ) ^ 2 / (n : ℝ) ^ 2 + C_emp / (n : ℝ) ^ 3 := by
    linarith
  rw [integral_const_mul]
  calc (1 / 4 : ℝ) * (((n : ℝ) ^ 4)⁻¹ *
        ∫ x, (∑ i : Fin n, quadForm (hessianMatrix F (xStar μ)) (x i - sampleAvg x)) ^ 2
          ∂sampleLaw μ n)
      ≤ (1 / 4 : ℝ) * ((sigma2 F μ) ^ 2 / (n : ℝ) ^ 2 + C_emp / (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left he' (by norm_num)
    _ = (sigma2 F μ) ^ 2 / (4 * (n : ℝ) ^ 2) + C_emp / 4 / (n : ℝ) ^ 3 := by ring

private lemma integral_emp_mul_avg_even_scaled_le {d n a k p : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {C : ℝ} (hC : 0 ≤ C) (hp : 3 ≤ p + k)
    (h : ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ a) *
        ‖sampleAvg x - xStar μ‖ ^ (2 * k) ∂sampleLaw μ n ≤
      C / (n : ℝ) ^ (((2 * k : ℕ) : ℝ) / 2)) :
    ∫ x, ((n : ℝ) ^ p)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ a) *
        ‖sampleAvg x - xStar μ‖ ^ (2 * k)) ∂sampleLaw μ n ≤
      C / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [integral_const_mul]
  have h' : ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ a) *
      ‖sampleAvg x - xStar μ‖ ^ (2 * k) ∂sampleLaw μ n ≤ C / (n : ℝ) ^ k := by
    refine h.trans_eq ?_
    rw [show (((2 * k : ℕ) : ℝ) / 2) = (k : ℝ) by rw [Nat.cast_mul, Nat.cast_ofNat]; ring,
      Real.rpow_natCast]
  calc ((n : ℝ) ^ p)⁻¹ * _ ≤ ((n : ℝ) ^ p)⁻¹ * (C / (n : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left h' (by positivity)
    _ = C / (n : ℝ) ^ (p + k) := by
        rw [pow_add, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    _ ≤ C / (n : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left hC (pow_pos hn_pos 3) (pow_le_pow_right₀ hn1 hp)

private lemma integral_emp_norm_pow_scaled_le {d n k : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (hk : k ≤ 8) {Ck : ℝ} (hCk_0 : 0 ≤ Ck)
    (hk_bound : ∀ i : Fin n, ∫ x, ‖x i - sampleAvg x‖ ^ k ∂sampleLaw μ n ≤ Ck) :
    ∫ x, ((n : ℝ) ^ 4)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ k)
        ∂sampleLaw μ n ≤
      Ck / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [integral_const_mul, integral_const_mul]
  have hint : ∀ i : Fin n, Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖x i - sampleAvg x‖ ^ k)
      (sampleLaw μ n) := fun i ↦
    integrable_norm_eval_sub_sampleAvg_pow (hμ.integrable_norm_sub_xStar_pow hk) i le_rfl
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hsum_le : ∑ i : Fin n, ∫ x, ‖x i - sampleAvg x‖ ^ k ∂sampleLaw μ n ≤ (n : ℝ) * Ck := by
    calc ∑ i : Fin n, ∫ x, ‖x i - sampleAvg x‖ ^ k ∂sampleLaw μ n
        ≤ ∑ _i : Fin n, Ck := Finset.sum_le_sum fun i _ ↦ hk_bound i
      _ = (n : ℝ) * Ck := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have havg_le :
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, ‖x i - sampleAvg x‖ ^ k ∂sampleLaw μ n ≤ Ck :=
    (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
  calc ((n : ℝ) ^ 4)⁻¹ * _ ≤ ((n : ℝ) ^ 4)⁻¹ * Ck :=
        mul_le_mul_of_nonneg_left havg_le (by positivity)
    _ = Ck / (n : ℝ) ^ 4 := by ring
    _ ≤ Ck / (n : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_natCast (n : ℝ) 3]
        exact div_rpow_le_div_rpow_of_le hCk_0 hn (by norm_num)

private lemma part1_le {n : ℕ} (hn : 1 ≤ n) (s : ℝ) {C_emp I_A : ℝ} (hC_emp0 : 0 ≤ C_emp)
    (hA_sq_le : I_A ≤ s ^ 2 / (4 * (n : ℝ) ^ 2) + C_emp / 4 / (n : ℝ) ^ 3) :
    (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * I_A ≤
      s ^ 2 / (4 * (n : ℝ) ^ 2) + (s ^ 2 / 4 + C_emp / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hpow52_a : (n : ℝ) ^ (-(1 : ℝ) / 2) * (s ^ 2 / (4 * (n : ℝ) ^ 2)) =
      (s ^ 2 / 4) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
    have hrpow : (n : ℝ) ^ ((5 : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; congr 1; norm_num
    have hneg : (n : ℝ) ^ (-(1 : ℝ) / 2) = ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg hn_pos.le]
    rw [hrpow, hneg]; ring
  have hpow52_b : (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * (C_emp / 4 / (n : ℝ) ^ 3) ≤
      (C_emp / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
    have hneg1 : (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 := by
      rw [neg_div, Real.rpow_neg hn_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn1 (by norm_num))
    have hle1 : (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * (C_emp / 4 / (n : ℝ) ^ 3) ≤
        (C_emp / 2) / (n : ℝ) ^ 3 :=
      (mul_le_mul_of_nonneg_right (by linarith : 1 + (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2)
        (by positivity)).trans_eq (by ring)
    exact hle1.trans (div_pow_le_div_rpow_of_le (by positivity) hn (by norm_num))
  calc (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * I_A
      ≤ (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) *
          (s ^ 2 / (4 * (n : ℝ) ^ 2) + C_emp / 4 / (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hA_sq_le (by positivity)
    _ = s ^ 2 / (4 * (n : ℝ) ^ 2) +
          ((n : ℝ) ^ (-(1 : ℝ) / 2) * (s ^ 2 / (4 * (n : ℝ) ^ 2)) +
            (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * (C_emp / 4 / (n : ℝ) ^ 3)) := by ring
    _ ≤ s ^ 2 / (4 * (n : ℝ) ^ 2) +
          ((s ^ 2 / 4) / (n : ℝ) ^ ((5 : ℝ) / 2) + (C_emp / 2) / (n : ℝ) ^ ((5 : ℝ) / 2)) := by
        rw [hpow52_a]
        exact add_le_add le_rfl (add_le_add le_rfl hpow52_b)
    _ = s ^ 2 / (4 * (n : ℝ) ^ 2) +
          (s ^ 2 / 4 + C_emp / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) := by ring

private lemma part2_le {n : ℕ} (hn : 1 ≤ n) {K_err s_rem c_sum : ℝ} (hc : 0 ≤ c_sum)
    (hs : s_rem ≤ c_sum / (n : ℝ) ^ 3) :
    (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_err ^ 2) * s_rem ≤
      (2 * (5 * K_err ^ 2 * c_sum)) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1r : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by norm_num)
  have hrpow : (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 3 = ((n : ℝ) ^ ((5 : ℝ) / 2))⁻¹ := by
    have h3 : (n : ℝ) ^ 3 = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn_pos]; congr 1; norm_num
    have hpos1 : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    rw [h3]; field_simp [hpos1.ne']
  calc (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_err ^ 2) * s_rem
      ≤ (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_err ^ 2) * (c_sum / (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_err ^ 2) * (c_sum / (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    _ = (2 * (5 * K_err ^ 2 * c_sum)) * ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 3) := by ring
    _ = (2 * (5 * K_err ^ 2 * c_sum)) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
        rw [hrpow, ← div_eq_mul_inv]

/-- Asymptotic $O(n^{-5/2})$ upper bound on the second moment of the conditional expected shift
$\bar{c} = F(\bar{\mathbf{x}}) - \mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})]$:
$\mathbb{E}[\bar{c}^2] \le \frac{\sigma_2^2}{4 n^2} + C n^{-5/2}$ for all $n \ge 1$. -/
theorem est_expectedShiftC_sq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∫ x, (expectedShiftC F x) ^ 2 ∂sampleLaw μ n ≤
        (sigma2 F μ) ^ 2 / (4 * (n : ℝ) ^ 2) + C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  let H₀ := hessianMatrix F (xStar μ)
  let T₀ := thirdDerivTensor F (xStar μ)
  let CT₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |T₀ a b c|
  obtain ⟨C_lead, hC_lead0, hlead⟩ := abs_expectedShiftC_add_leading_le μ hF
  obtain ⟨C_emp, hC_emp0, hemp⟩ :=
    empirical_quadForm_sum_sq_approx μ hμ H₀ (hessianMatrix_symm hF (xStar μ))
  obtain ⟨C42, hC42_0, h42⟩ :=
    integral_empirical_pow_mul_sampleAvg_pow_le μ hμ (a := 4) (b := 2) (by omega) (by omega)
  obtain ⟨C44, hC44_0, h44⟩ :=
    integral_empirical_pow_mul_sampleAvg_pow_le μ hμ (a := 4) (b := 4) (by omega) (by omega)
  obtain ⟨C6, hC6_0, h6⟩ := moments_bound_upTo8 (k := 6) (by omega) (by omega) μ hμ
  obtain ⟨C62, hC62_0, h62⟩ :=
    integral_empirical_pow_mul_sampleAvg_pow_le μ hμ (a := 6) (b := 2) (by omega) (by omega)
  obtain ⟨C8, hC8_0, h8⟩ := moments_bound_upTo8 (k := 8) (by omega) (by omega) μ hμ
  let K_err : ℝ := max C_lead CT₀
  let C_rem : ℝ := 5 * K_err ^ 2 * (C42 + C44 + C6 + C62 + C8)
  have hC_rem0 : 0 ≤ C_rem := by dsimp [C_rem]; positivity
  let C : ℝ := (sigma2 F μ) ^ 2 / 4 + C_emp / 2 + 2 * C_rem
  refine ⟨C, by dsimp [C]; positivity, fun n hn ↦ ?_⟩
  let A : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x)
  let F1 : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) *
      ‖sampleAvg x - xStar μ‖ ^ 2)
  let F2 : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) *
      ‖sampleAvg x - xStar μ‖ ^ 4)
  let F3 : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    ((n : ℝ) ^ 4)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 6)
  let F4 : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    ((n : ℝ) ^ 4)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 6) *
      ‖sampleAvg x - xStar μ‖ ^ 2)
  let F5 : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    ((n : ℝ) ^ 4)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 8)
  have hF1_int : Integrable F1 (sampleLaw μ n) := (h42 n hn).1.const_mul _
  have hF2_int : Integrable F2 (sampleLaw μ n) := (h44 n hn).1.const_mul _
  have hF4_int : Integrable F4 (sampleLaw μ n) := (h62 n hn).1.const_mul _
  have hF3_int : Integrable F3 (sampleLaw μ n) :=
    integrable_emp_norm_pow_scaled μ hμ (by omega : 6 ≤ 8)
  have hF5_int : Integrable F5 (sampleLaw μ n) :=
    integrable_emp_norm_pow_scaled μ hμ (by omega : 8 ≤ 8)
  have hA_sq_int : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (A x) ^ 2)
      (sampleLaw μ n) := by
    have hrew : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (A x) ^ 2) =
        fun x ↦ ((2 * (n : ℝ) ^ 2)⁻¹) ^ 2 *
          (∑ i : Fin n, quadForm H₀ (x i - sampleAvg x)) ^ 2 := by
      funext x; dsimp [A]; rw [mul_pow]
    rw [hrew]
    exact (integrable_empirical_quadForm_sum_sq μ hμ H₀).const_mul _
  have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (expectedShiftC F x) ^ 2 ≤
        (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * (A x) ^ 2 +
          (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_err ^ 2) *
            (F1 x + F2 x + F3 x + F4 x + F5 x) :=
    expectedShiftC_sq_pointwise_le hn μ hC_lead0 hlead
  have hint_sumF : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      F1 x + F2 x + F3 x + F4 x + F5 x) (sampleLaw μ n) :=
    integrable_add_fn (integrable_add_fn (integrable_add_fn
      (integrable_add_fn hF1_int hF2_int) hF3_int) hF4_int) hF5_int
  have hint_rhs : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * (A x) ^ 2 +
        (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_err ^ 2) *
          (F1 x + F2 x + F3 x + F4 x + F5 x)) (sampleLaw μ n) :=
    integrable_add_fn (hA_sq_int.const_mul _) (hint_sumF.const_mul _)
  have hmono := integral_mono (integrable_expectedShiftC_sq hn μ hμ hF) hint_rhs hpt
  rw [integral_add_fn (hA_sq_int.const_mul _) (hint_sumF.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_add_fn (integrable_add_fn (integrable_add_fn
      (integrable_add_fn hF1_int hF2_int) hF3_int) hF4_int) hF5_int,
    integral_add_fn (integrable_add_fn (integrable_add_fn hF1_int hF2_int) hF3_int) hF4_int,
    integral_add_fn (integrable_add_fn hF1_int hF2_int) hF3_int,
    integral_add_fn hF1_int hF2_int] at hmono
  have hA_sq_le : ∫ x, (A x) ^ 2 ∂sampleLaw μ n ≤
      (sigma2 F μ) ^ 2 / (4 * (n : ℝ) ^ 2) + C_emp / 4 / (n : ℝ) ^ 3 :=
    integral_A_sq_le μ (hemp n hn)
  have hF1_le : ∫ x, F1 x ∂sampleLaw μ n ≤ C42 / (n : ℝ) ^ 3 :=
    integral_emp_mul_avg_even_scaled_le (k := 1) (p := 2) hn μ hC42_0 (by omega) (h42 n hn).2
  have hF2_le : ∫ x, F2 x ∂sampleLaw μ n ≤ C44 / (n : ℝ) ^ 3 :=
    integral_emp_mul_avg_even_scaled_le (k := 2) (p := 2) hn μ hC44_0 (by omega) (h44 n hn).2
  have hF3_le : ∫ x, F3 x ∂sampleLaw μ n ≤ C6 / (n : ℝ) ^ 3 :=
    integral_emp_norm_pow_scaled_le hn μ hμ (by omega : 6 ≤ 8) hC6_0 fun i ↦ (h6 n hn i).2.1
  have hF4_le : ∫ x, F4 x ∂sampleLaw μ n ≤ C62 / (n : ℝ) ^ 3 :=
    integral_emp_mul_avg_even_scaled_le (k := 1) (p := 4) hn μ hC62_0 (by omega) (h62 n hn).2
  have hF5_le : ∫ x, F5 x ∂sampleLaw μ n ≤ C8 / (n : ℝ) ^ 3 :=
    integral_emp_norm_pow_scaled_le hn μ hμ (by omega : 8 ≤ 8) hC8_0 fun i ↦ (h8 n hn i).2.1
  have hpart1 : (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * ∫ x, (A x) ^ 2 ∂sampleLaw μ n ≤
      (sigma2 F μ) ^ 2 / (4 * (n : ℝ) ^ 2) +
        ((sigma2 F μ) ^ 2 / 4 + C_emp / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) :=
    part1_le hn (sigma2 F μ) hC_emp0 hA_sq_le
  have hsumF : ∫ x, F1 x ∂sampleLaw μ n + ∫ x, F2 x ∂sampleLaw μ n +
      ∫ x, F3 x ∂sampleLaw μ n + ∫ x, F4 x ∂sampleLaw μ n + ∫ x, F5 x ∂sampleLaw μ n ≤
      (C42 + C44 + C6 + C62 + C8) / (n : ℝ) ^ 3 :=
    (add_le_add (add_le_add (add_le_add (add_le_add hF1_le hF2_le) hF3_le) hF4_le)
      hF5_le).trans_eq (by ring)
  have hpart2 : (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_err ^ 2) *
      (∫ x, F1 x ∂sampleLaw μ n + ∫ x, F2 x ∂sampleLaw μ n + ∫ x, F3 x ∂sampleLaw μ n +
        ∫ x, F4 x ∂sampleLaw μ n + ∫ x, F5 x ∂sampleLaw μ n) ≤
      (2 * C_rem) / (n : ℝ) ^ ((5 : ℝ) / 2) :=
    part2_le hn (by positivity) hsumF
  calc ∫ x, (expectedShiftC F x) ^ 2 ∂sampleLaw μ n
      ≤ (1 + (n : ℝ) ^ (-(1 : ℝ) / 2)) * ∫ x, (A x) ^ 2 ∂sampleLaw μ n +
          (1 + (n : ℝ) ^ ((1 : ℝ) / 2)) * (5 * K_err ^ 2) *
            (∫ x, F1 x ∂sampleLaw μ n + ∫ x, F2 x ∂sampleLaw μ n +
              ∫ x, F3 x ∂sampleLaw μ n + ∫ x, F4 x ∂sampleLaw μ n +
              ∫ x, F5 x ∂sampleLaw μ n) := hmono
    _ ≤ (sigma2 F μ) ^ 2 / (4 * (n : ℝ) ^ 2) +
          ((sigma2 F μ) ^ 2 / 4 + C_emp / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) +
          (2 * C_rem) / (n : ℝ) ^ ((5 : ℝ) / 2) := add_le_add hpart1 hpart2
    _ = (sigma2 F μ) ^ 2 / (4 * (n : ℝ) ^ 2) + C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
        dsimp only [C]; ring

end Papers.arxiv_2208_07996
