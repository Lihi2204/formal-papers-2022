module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00708.BooleanSliceMoments
public import Papers.arxiv_2205_00708.Defs

/-!
# Slice Regime Estimates and Variance Approximation (`e3.16`)

Develops the regime bounds under `\label{e3.15}` and `n ≥ (4κ)^{2d}` (`slice_tensorDelta_one_ge`,
`slice_tensorSigma_one_ge`, `slice_tensorDelta_zero_nonpos_and_abs_le`,
`slice_tensorOsc_le_delta_one_sq`), and proves the boolean-slice variance approximation
`boolPoly_slice_variance_sub_le` (`\label{e3.16}` in Theorem `t3.2` of `arXiv:2205.00708v3`),
using standard Lean axioms only.

## Main declarations

- `slice_tensorDelta_zero_nonpos_and_abs_le`: `δ₀ ≤ 0` and `|δ₀| ≤ (7 / 4) d² p^{2d-1} (1 - p) / n`.
- `slice_tensorDelta_one_ge`, `slice_tensorSigma_one_ge`: `(9 / 10) p^{2d-1} (1 - p) ≤ δ₁ ≤ Σ₁`.
- `slice_tensorOsc_le_delta_one_sq`: `osc(X) ≤ δ₁²`.
- `boolPoly_slice_variance_sub_le`: variance approximation `\label{e3.16}`.
-/

public section

namespace Papers.arxiv_2205_00708

open MeasureTheory ProbabilityTheory

/-! ## Elementary Regime Bounds and Correlation Estimates on the Slice -/

section SliceRegime

theorem tensorKappa_ge (d : ℕ) (hd : 1 ≤ d) : (720 : ℝ) * (d : ℝ) ^ 3 ≤ tensorKappa d := by
  rw [tensorKappa_def]
  have h18 : (18 : ℝ) ≤ (18 : ℝ) ^ d := by
    calc (18 : ℝ) = (18 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (18 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hfac : (2 : ℝ) ≤ (Nat.factorial (2 * d) : ℝ) := by
    exact_mod_cast (by
      calc 2 = Nat.factorial 2 := by decide
        _ ≤ Nat.factorial (2 * d) := Nat.factorial_le (by omega))
  calc (720 : ℝ) * (d : ℝ) ^ 3 = 20 * (d : ℝ) ^ 3 * 18 * 2 := by ring
    _ ≤ 20 * (d : ℝ) ^ 3 * (18 : ℝ) ^ d * (Nat.factorial (2 * d) : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h18 (by positivity)) hfac (by norm_num)
          (by positivity)

theorem regime_n_ge_four_kappa_sq {n d : ℕ} (hd : 1 ≤ d)
    (hn : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ)) :
    (4 * tensorKappa d) ^ 2 ≤ (n : ℝ) ∧ 20 * d ≤ n := by
  have hk_ge := tensorKappa_ge d hd
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd_r
  have h4k : (2880 : ℝ) ≤ 4 * tensorKappa d := by linarith
  have hn_ge : (4 * tensorKappa d) ^ 2 ≤ (n : ℝ) :=
    (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ 2 * d)).trans hn
  have h4kd : (2880 : ℝ) * (d : ℝ) ≤ 4 * tensorKappa d := by
    have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have : (d : ℝ) ≤ (d : ℝ) ^ 3 := by nlinarith
    linarith
  have hn_20d : (20 : ℝ) * (d : ℝ) ≤ (n : ℝ) := by nlinarith
  exact ⟨hn_ge, by exact_mod_cast hn_20d⟩

theorem regime_p_bounds {n k d : ℕ} (hd : 1 ≤ d)
    (hn : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ))
    (hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ))
    (hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ)))) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    1 ≤ k ∧ k ≤ n ∧ 2 * d ≤ n ∧ 0 < p ∧ p < 1 ∧
      2 * tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ)))) ≤ p ∧
      2 * tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ)))) ≤ 1 - p := by
  intro p
  obtain ⟨hn_sq, _⟩ := regime_n_ge_four_kappa_sq hd hn
  have hkap_pos : 0 < tensorKappa d := tensorKappa_pos hd
  have hk_ge := tensorKappa_ge d hd
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd_r
  have hkap720 : (720 : ℝ) ≤ tensorKappa d := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hneg_rpow : (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) =
      (n : ℝ) * (n : ℝ) ^ (-(1 / (2 * (d : ℝ)))) := by
    rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]
  have hk1 : 1 ≤ k := by
    have hr_1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) :=
      Real.one_le_rpow hn1 (by rw [sub_nonneg, div_le_one h2d_pos]; linarith)
    have : (1 : ℝ) ≤ (k : ℝ) := by nlinarith
    exact_mod_cast this
  have hk_le_n : k ≤ n := by
    have hr_pos : 0 < (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) := Real.rpow_pos_of_pos hn_pos _
    have : (k : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hp_low : 2 * tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ)))) ≤ p := by
    dsimp only [p]; rw [le_div_iff₀ hn_pos, mul_assoc, mul_comm _ (n : ℝ), ← hneg_rpow]
    exact hk_low
  have h1p_low : 2 * tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ)))) ≤ 1 - p := by
    dsimp only [p]; rw [one_sub_div hn_pos.ne', le_div_iff₀ hn_pos, mul_assoc, mul_comm _ (n : ℝ),
      ← hneg_rpow]; linarith
  exact ⟨hk1, hk_le_n, by omega, lt_of_lt_of_le (by positivity) hp_low,
    by have : 0 < 1 - p := lt_of_lt_of_le (by positivity) h1p_low; linarith, hp_low, h1p_low⟩

theorem regime_prod_p_one_sub_p_ge {n k d : ℕ} (hd : 1 ≤ d)
    (hn : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ))
    (hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ))
    (hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ)))) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ)))) ≤ p * (1 - p) ∧
      (2 * tensorKappa d) ^ (2 * d) / (n : ℝ) ≤ p ^ (2 * d - 1) * (1 - p) ∧
      (4 * tensorKappa d) ^ 2 ≤ (n : ℝ) ∧
      tensorKappa d ^ 2 ≤ (n : ℝ) * p ^ (2 * d) * (1 - p) ^ 2 := by
  intro p
  obtain ⟨_, _, _, hp_pos, hp_lt_one, hp_low, h1p_low⟩ := regime_p_bounds hd hn hk_low hk_high
  obtain ⟨hn_sq, _⟩ := regime_n_ge_four_kappa_sq hd hn
  have hkap_pos : 0 < tensorKappa d := tensorKappa_pos hd
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd_r
  have hkap720 : (720 : ℝ) ≤ tensorKappa d := by have := tensorKappa_ge d hd; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hp_min : 2 * tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ)))) ≤ min p (1 - p) :=
    le_min hp_low h1p_low
  have hmax_ge : (1 / 2 : ℝ) ≤ max p (1 - p) := by
    rcases le_total p (1 / 2) with h | h
    · exact le_trans (by linarith) (le_max_right p (1 - p))
    · exact le_trans h (le_max_left p (1 - p))
  have hprod_min_max : p * (1 - p) = min p (1 - p) * max p (1 - p) := by
    rcases le_total p (1 - p) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  have hp1p_ge : tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ)))) ≤ p * (1 - p) := by
    rw [hprod_min_max]
    calc tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ))))
        = (2 * tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ))))) * (1 / 2) := by ring
      _ ≤ min p (1 - p) * max p (1 - p) :=
          mul_le_mul hp_min hmax_ge (by positivity) (lt_min hp_pos (sub_pos.mpr hp_lt_one)).le
  have hn_pow_eq : ((n : ℝ) ^ (-(1 / (2 * (d : ℝ))))) ^ (2 * d) = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Nat.cast_mul, Nat.cast_ofNat,
      neg_mul, one_div_mul_cancel h2d_pos.ne', Real.rpow_neg_one]
  have hmin_pow : (2 * tensorKappa d) ^ (2 * d) / (n : ℝ) ≤ p ^ (2 * d - 1) * (1 - p) := by
    have h1 : (2 * tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ))))) ^ (2 * d) =
        (2 * tensorKappa d) ^ (2 * d) / (n : ℝ) := by rw [mul_pow, hn_pow_eq, div_eq_mul_inv]
    have h2 : (2 * tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ))))) ^ (2 * d - 1) ≤
        p ^ (2 * d - 1) := pow_le_pow_left₀ (by positivity) hp_low (2 * d - 1)
    have h3 : (2 * tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ))))) ^ (2 * d) =
        (2 * tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ))))) ^ (2 * d - 1) *
          (2 * tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ))))) := by
      conv_lhs => rw [show 2 * d = (2 * d - 1) + 1 by omega, pow_add, pow_one]
    rw [← h1, h3]; exact mul_le_mul h2 h1p_low (by positivity) (pow_nonneg hp_pos.le _)
  have hn_p2d_ge : tensorKappa d ^ 2 ≤ (n : ℝ) * p ^ (2 * d) * (1 - p) ^ 2 := by
    rcases le_or_gt p (1 / 2) with hp_half | hp_half
    · have hp2d : (2 * tensorKappa d) ^ (2 * d) / (n : ℝ) ≤ p ^ (2 * d) := by
        calc (2 * tensorKappa d) ^ (2 * d) / (n : ℝ)
            = (2 * tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ))))) ^ (2 * d) := by
              conv_rhs => rw [mul_pow, hn_pow_eq, ← div_eq_mul_inv]
          _ ≤ p ^ (2 * d) := pow_le_pow_left₀ (by positivity) hp_low (2 * d)
      have h1p2 : (1 / 4 : ℝ) ≤ (1 - p) ^ 2 := by nlinarith
      have hpow_ge : 4 * tensorKappa d ^ 2 ≤ (2 * tensorKappa d) ^ (2 * d) := by
        have : (2 * tensorKappa d) ^ 2 ≤ (2 * tensorKappa d) ^ (2 * d) :=
          pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ 2 * d)
        linarith [show (2 * tensorKappa d) ^ 2 = 4 * tensorKappa d ^ 2 by ring]
      calc tensorKappa d ^ 2 ≤ (2 * tensorKappa d) ^ (2 * d) * (1 / 4) := by linarith
        _ = (n : ℝ) * ((2 * tensorKappa d) ^ (2 * d) / (n : ℝ)) * (1 / 4) := by
            field_simp [hn_pos.ne']
        _ ≤ (n : ℝ) * p ^ (2 * d) * (1 - p) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp2d hn_pos.le) h1p2 (by positivity)
              (by positivity)
    · have hp_ge_half : (1 / 2 : ℝ) ≤ p := hp_half.le
      rcases eq_or_lt_of_le hd with rfl | hd2
      · have h1 : ((n : ℝ) ^ (-(1 / (2 * (1 : ℝ))))) ^ 2 = (n : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num; rw [Real.rpow_neg_one]
        have h1p2 : 4 * tensorKappa 1 ^ 2 / (n : ℝ) ≤ (1 - p) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) h1p_low 2
          rw [mul_pow, mul_pow, Nat.cast_one, h1] at hsq
          rw [div_eq_mul_inv]
          linarith [show (2 : ℝ) ^ 2 * tensorKappa 1 ^ 2 * (n : ℝ)⁻¹ =
              4 * tensorKappa 1 ^ 2 * (n : ℝ)⁻¹ by ring]
        have hp2 : (1 / 4 : ℝ) ≤ p ^ (2 * 1) := by nlinarith
        calc tensorKappa 1 ^ 2 = (n : ℝ) * (1 / 4) * (4 * tensorKappa 1 ^ 2 / (n : ℝ)) := by
              field_simp [hn_pos.ne']
          _ ≤ (n : ℝ) * p ^ (2 * 1) * (1 - p) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp2 hn_pos.le) h1p2 (by positivity)
                (by positivity)
      · have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
        have h1p2_low : 4 * tensorKappa d ^ 2 * (n : ℝ) ^ (-(1 / (d : ℝ))) ≤ (1 - p) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) h1p_low 2
          have hr_eq : ((n : ℝ) ^ (-(1 / (2 * (d : ℝ))))) ^ 2 = (n : ℝ) ^ (-(1 / (d : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
            congr 1; push_cast; field_simp [hd_pos.ne']
          rw [mul_pow, mul_pow, hr_eq] at hsq; linarith
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by nlinarith
        have hn_exp : (4 * tensorKappa d) ^ d ≤ (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
          have h1d : (1 / 2 : ℝ) ≤ 1 - 1 / (d : ℝ) := by
            have : (1 / (d : ℝ)) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hd_pos (by norm_num)]
              have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
              linarith
            linarith
          have h4k_d : (4 * tensorKappa d) ^ d =
            ((4 * tensorKappa d) ^ (2 * d : ℕ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; ring
          calc (4 * tensorKappa d) ^ d = ((4 * tensorKappa d) ^ (2 * d : ℕ)) ^ (1 / 2 : ℝ) := h4k_d
            _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hn (by norm_num)
            _ ≤ (n : ℝ) ^ (1 - 1 / (d : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 h1d
        have hn_split : (n : ℝ) * (n : ℝ) ^ (-(1 / (d : ℝ))) = (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
          rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]
        have hp2d_low : (1 / 4 : ℝ) ^ d ≤ p ^ (2 * d) := by
          rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
        have h4d_eq : (1 / 4 : ℝ) ^ d * (4 * tensorKappa d) ^ d = tensorKappa d ^ d := by
          rw [← mul_pow]; congr 1; ring
        have hkap_d : (1 : ℝ) ≤ tensorKappa d ^ d := one_le_pow₀ (by linarith)
        calc tensorKappa d ^ 2 ≤ 4 * tensorKappa d ^ 2 * tensorKappa d ^ d := by nlinarith
          _ = (1 / 4 : ℝ) ^ d * (4 * tensorKappa d) ^ d * (4 * tensorKappa d ^ 2) := by
              rw [h4d_eq]; ring
          _ ≤ (1 / 4 : ℝ) ^ d * ((n : ℝ) * (n : ℝ) ^ (-(1 / (d : ℝ)))) * (4 * tensorKappa d ^ 2)
            := by
              rw [hn_split]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hn_exp (by positivity)) (by positivity)
          _ = (n : ℝ) * (1 / 4 : ℝ) ^ d * (4 * tensorKappa d ^ 2 * (n : ℝ) ^ (-(1 / (d : ℝ)))) := by
              ring
          _ ≤ (n : ℝ) * p ^ (2 * d) * (1 - p) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp2d_low hn_pos.le) h1p2_low (by positivity)
                (by positivity)
  exact ⟨hp1p_ge, hmin_pow, hn_sq, hn_p2d_ge⟩

private lemma prod_sub_prod_le {d : ℕ} {a b : Fin d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ j, a j ≤ M) (hb : ∀ j, 0 ≤ b j) (hba : ∀ j, b j ≤ a j) :
    (∏ j : Fin d, a j) - (∏ j : Fin d, b j) ≤ M ^ (d - 1) * ∑ j : Fin d, (a j - b j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have ih' := ih (a := fun j ↦ a j.succ) (b := fun j ↦ b j.succ)
      (fun j ↦ ha j.succ) (fun j ↦ hb j.succ) (fun j ↦ hba j.succ)
    have hprod_b : ∏ j : Fin d, b j.succ ≤ M ^ d :=
      (Finset.prod_le_prod₀ (fun j _ ↦ hb j.succ)
        fun j _ ↦ (hba j.succ).trans (ha j.succ)).trans_eq (by simp)
    have hmul1 : ((∏ j : Fin d, a j.succ) - ∏ j : Fin d, b j.succ) * a 0 ≤
        (M ^ (d - 1) * ∑ j : Fin d, (a j.succ - b j.succ)) * M :=
      mul_le_mul ih' (ha 0) ((hb 0).trans (hba 0))
        (mul_nonneg (pow_nonneg hM _)
          (Finset.sum_nonneg fun (j : Fin d) _ ↦ sub_nonneg.mpr (hba j.succ)))
    have hmul2 : (∏ j : Fin d, b j.succ) * (a 0 - b 0) ≤ M ^ d * (a 0 - b 0) :=
      mul_le_mul_of_nonneg_right hprod_b (sub_nonneg.mpr (hba 0))
    have hid : a 0 * (∏ j : Fin d, a j.succ) - b 0 * (∏ j : Fin d, b j.succ) =
        ((∏ j : Fin d, a j.succ) - ∏ j : Fin d, b j.succ) * a 0 +
          (∏ j : Fin d, b j.succ) * (a 0 - b 0) := by ring
    rcases d with _ | d
    · simp
    · simp only [Nat.succ_sub_one] at hmul1 ⊢
      have hpow_eq' : M ^ d * M = M ^ (d + 1) := by rw [pow_succ]
      calc a 0 * (∏ j : Fin (d + 1), a j.succ) - b 0 * (∏ j : Fin (d + 1), b j.succ)
          ≤ (M ^ d * ∑ j : Fin (d + 1), (a j.succ - b j.succ)) * M +
              M ^ (d + 1) * (a 0 - b 0) := by rw [hid]; exact add_le_add hmul1 hmul2
        _ = M ^ (d + 1) * ((a 0 - b 0) + ∑ j : Fin (d + 1), (a j.succ - b j.succ)) := by
            rw [← hpow_eq']; ring

private lemma sliceProdMean_eq_prod {n k m : ℕ} (hm : m ≤ n) :
    sliceProdMean n k m = ∏ j : Fin m, ((k : ℝ) - (j.1 : ℝ)) / ((n : ℝ) - (j.1 : ℝ)) := by
  rw [sliceProdMean_def]
  have hgen : ∀ ℓ : ℕ, ℓ ≤ n →
      (k.descFactorial ℓ : ℝ) / (n.descFactorial ℓ : ℝ) =
        ∏ j : Fin ℓ, ((k : ℝ) - (j.1 : ℝ)) / ((n : ℝ) - (j.1 : ℝ)) := by
    intro ℓ hℓ
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
        Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      by_cases hℓk : ℓ ≤ k
      · have hk_eq : ((k - ℓ : ℕ) : ℝ) = (k : ℝ) - (ℓ : ℝ) := Nat.cast_sub hℓk
        have hn_eq : ((n - ℓ : ℕ) : ℝ) = (n : ℝ) - (ℓ : ℝ) := Nat.cast_sub (by omega)
        rw [mul_comm ((k - ℓ : ℕ) : ℝ) _, mul_comm ((n - ℓ : ℕ) : ℝ) _, ← div_mul_div_comm,
          ih (by omega), hk_eq, hn_eq]
      · have hklt : k < ℓ := Nat.lt_of_not_ge hℓk
        rw [Nat.descFactorial_of_lt hklt, Nat.cast_zero, mul_zero, zero_div]
        let j₀ : Fin ℓ := ⟨k, hklt⟩
        have hzero : ∏ j : Fin ℓ, ((k : ℝ) - (j.1 : ℝ)) / ((n : ℝ) - (j.1 : ℝ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [j₀])
        rw [hzero, zero_mul]
  exact hgen m hm

/-- Sharp bound on `δ₀` (`tensorDelta` at overlap `0`) on the boolean slice:
`δ₀ ≤ 0` and `|δ₀| ≤ (7 / 4) d^2 p^{2d-1} (1 - p) / n`. -/
theorem slice_tensorDelta_zero_nonpos_and_abs_le {n k d : ℕ} (hd : 1 ≤ d) (hk : k ≤ n)
    (h2d : 2 * d ≤ n) (hn_20d : 20 * d ≤ n) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    tensorDelta h2d 0 (Nat.zero_le d) (sliceBoolMeasure n k) (sliceTensor n k d) ≤ 0 ∧
      |tensorDelta h2d 0 (Nat.zero_le d) (sliceBoolMeasure n k) (sliceTensor n k d)| ≤
        (7 / 4 : ℝ) * (d : ℝ) ^ 2 * p ^ (2 * d - 1) * (1 - p) / (n : ℝ) := by
  intro p
  rw [slice_tensorDelta_eq hk h2d (Nat.zero_le d), Nat.sub_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk)
  by_cases hk_2d : 2 * d ≤ k
  · let r : ℕ → ℝ := fun j ↦ ((k : ℝ) - (j : ℝ)) / ((n : ℝ) - (j : ℝ))
    have hr_nn : ∀ j < 2 * d, 0 ≤ r j := fun j hj ↦
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : j ≤ k)))
        (sub_nonneg.mpr (by exact_mod_cast (by omega : j ≤ n)))
    have hr_le_p : ∀ j < 2 * d, r j ≤ p := fun j hj ↦ by
      have hn_j : (0 : ℝ) < (n : ℝ) - (j : ℝ) :=
        sub_pos.mpr (by exact_mod_cast (by omega : j < n))
      dsimp only [r, p]; rw [div_le_div_iff₀ hn_j hn_pos]
      have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hr_mono : ∀ j < d, r (j + d) ≤ r j := fun j hj ↦ by
      have hn1 : (0 : ℝ) < (n : ℝ) - ((j + d : ℕ) : ℝ) :=
        sub_pos.mpr (by exact_mod_cast (by omega : j + d < n))
      have hn2 : (0 : ℝ) < (n : ℝ) - (j : ℝ) :=
        sub_pos.mpr (by exact_mod_cast (by omega : j < n))
      dsimp only [r]; rw [div_le_div_iff₀ hn1 hn2, Nat.cast_add]
      have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have hsplit : sliceProdMean n k (2 * d) =
        (∏ j : Fin d, r j.1) * (∏ j : Fin d, r (j.1 + d)) := by
      rw [sliceProdMean_eq_prod h2d]
      let e : Fin d ⊕ Fin d ≃ Fin (2 * d) :=
        { toFun := Sum.elim (fun j ↦ ⟨j.1, by omega⟩) (fun j ↦ ⟨j.1 + d, by omega⟩)
          invFun := fun i ↦ if hi : i.1 < d then Sum.inl ⟨i.1, hi⟩
            else Sum.inr ⟨i.1 - d, by omega⟩
          left_inv := fun s ↦ by rcases s with j | j <;> simp [j.2, show ¬(j.1 + d < d) by omega]
          right_inv := fun i ↦ by
            by_cases hi : i.1 < d
            · simp [hi]
            · simp only [dite_eq_right hi, Sum.elim_inr]; ext; dsimp only; omega }
      calc (∏ j : Fin (2 * d), ((k : ℝ) - (j.1 : ℝ)) / ((n : ℝ) - (j.1 : ℝ)))
          = ∏ j : Fin (2 * d), r j.1 := rfl
        _ = ∏ s : Fin d ⊕ Fin d, r (e s).1 := (Equiv.prod_comp e (fun j : Fin (2 * d) ↦ r j.1)).symm
        _ = (∏ j : Fin d, r j.1) * (∏ j : Fin d, r (j.1 + d)) := by
            rw [Fintype.prod_sum_type]; rfl
    have hmean_d : sliceProdMean n k d = ∏ j : Fin d, r j.1 :=
      sliceProdMean_eq_prod (by omega : d ≤ n)
    have hprod_le : ∏ j : Fin d, r (j.1 + d) ≤ ∏ j : Fin d, r j.1 :=
      Finset.prod_le_prod₀ (fun j _ ↦ hr_nn _ (by omega)) fun j _ ↦ hr_mono j.1 j.2
    have hprod_nn : 0 ≤ ∏ j : Fin d, r j.1 := Finset.prod_nonneg fun j _ ↦ hr_nn _ (by omega)
    have hdel_nonpos : sliceProdMean n k (2 * d) - sliceProdMean n k d ^ 2 ≤ 0 := by
      rw [hsplit, hmean_d, sq]; nlinarith
    refine ⟨hdel_nonpos, ?_⟩
    rw [abs_of_nonpos hdel_nonpos, neg_sub, hsplit, hmean_d, sq, ← mul_sub]
    have hprod_d_le : ∏ j : Fin d, r j.1 ≤ p ^ d :=
      (Finset.prod_le_prod₀ (fun j _ ↦ hr_nn _ (by omega))
        fun j _ ↦ hr_le_p _ (by omega)).trans_eq (by simp)
    have hdiff_le := prod_sub_prod_le (a := fun j : Fin d ↦ r j.1)
      (b := fun j : Fin d ↦ r (j.1 + d)) hp0
      (fun j ↦ hr_le_p _ (by omega)) (fun j ↦ hr_nn _ (by omega)) (fun j ↦ hr_mono j.1 j.2)
    have hr_diff : ∀ j : Fin d, r j.1 - r (j.1 + d) ≤
        (7 / 4 : ℝ) * (d : ℝ) * (1 - p) / (n : ℝ) := fun j ↦ by
      have hn1 : (0 : ℝ) < (n : ℝ) - (j.1 : ℝ) :=
        sub_pos.mpr (by exact_mod_cast (by omega : j.1 < n))
      have hn2 : (0 : ℝ) < (n : ℝ) - ((j.1 + d : ℕ) : ℝ) :=
        sub_pos.mpr (by exact_mod_cast (by omega : j.1 + d < n))
      have hn2' : (0 : ℝ) < (n : ℝ) - ((j.1 : ℝ) + (d : ℝ)) := by rwa [Nat.cast_add] at hn2
      have hnum_eq : r j.1 - r (j.1 + d) = (d : ℝ) * (n : ℝ) * (1 - p) /
          (((n : ℝ) - (j.1 : ℝ)) * ((n : ℝ) - ((j.1 + d : ℕ) : ℝ))) := by
        dsimp only [r, p]; rw [Nat.cast_add]; field_simp [hn1.ne', hn2'.ne', hn_pos.ne']; ring
      have hn20 : 20 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_20d
      have hjd : ((j.1 + d : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : j.1 + d ≤ 2 * d)
      have hj1 : (j.1 : ℝ) ≤ ((j.1 + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right j.1 d
      have hden_ge : (16 / 25 : ℝ) * (n : ℝ) ^ 2 ≤
          ((n : ℝ) - (j.1 : ℝ)) * ((n : ℝ) - ((j.1 + d : ℕ) : ℝ)) := by
        have := mul_le_mul (by linarith : (4 / 5 : ℝ) * (n : ℝ) ≤ (n : ℝ) - (j.1 : ℝ))
          (by linarith : (4 / 5 : ℝ) * (n : ℝ) ≤ (n : ℝ) - ((j.1 + d : ℕ) : ℝ))
          (by positivity) (by positivity)
        linarith [show (4 / 5 : ℝ) * (n : ℝ) * ((4 / 5 : ℝ) * (n : ℝ)) =
            (16 / 25 : ℝ) * (n : ℝ) ^ 2 by ring]
      rw [hnum_eq]
      have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have hd0 : 0 ≤ (d : ℝ) * (1 - p) / (n : ℝ) := by positivity
      calc (d : ℝ) * (n : ℝ) * (1 - p) /
            (((n : ℝ) - (j.1 : ℝ)) * ((n : ℝ) - ((j.1 + d : ℕ) : ℝ)))
          ≤ (d : ℝ) * (n : ℝ) * (1 - p) / ((16 / 25 : ℝ) * (n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = (25 / 16 : ℝ) * ((d : ℝ) * (1 - p) / (n : ℝ)) := by field_simp [hn_pos.ne']
        _ ≤ (7 / 4 : ℝ) * (d : ℝ) * (1 - p) / (n : ℝ) := by
            linarith [show (7 / 4 : ℝ) * (d : ℝ) * (1 - p) / (n : ℝ) =
                (7 / 4 : ℝ) * ((d : ℝ) * (1 - p) / (n : ℝ)) by ring]
    have hsum_le : ∑ j : Fin d, (r j.1 - r (j.1 + d)) ≤
        (7 / 4 : ℝ) * (d : ℝ) ^ 2 * (1 - p) / (n : ℝ) := by
      calc ∑ j : Fin d, (r j.1 - r (j.1 + d))
          ≤ ∑ _j : Fin d, ((7 / 4 : ℝ) * (d : ℝ) * (1 - p) / (n : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ hr_diff j
        _ = (7 / 4 : ℝ) * (d : ℝ) ^ 2 * (1 - p) / (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc (∏ j : Fin d, r j.1) * ((∏ j : Fin d, r j.1) - ∏ j : Fin d, r (j.1 + d))
        ≤ p ^ d * (p ^ (d - 1) * ∑ j : Fin d, (r j.1 - r (j.1 + d))) :=
          mul_le_mul hprod_d_le hdiff_le (sub_nonneg.mpr hprod_le) (pow_nonneg hp0 d)
      _ ≤ p ^ d * (p ^ (d - 1) * ((7 / 4 : ℝ) * (d : ℝ) ^ 2 * (1 - p) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hp0 _))
            (pow_nonneg hp0 d)
      _ = (7 / 4 : ℝ) * (d : ℝ) ^ 2 * p ^ (2 * d - 1) * (1 - p) / (n : ℝ) := by
          have hp_pow : p ^ d * p ^ (d - 1) = p ^ (2 * d - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [← mul_assoc, hp_pow]; ring
  · have hklt : k < 2 * d := Nat.lt_of_not_ge hk_2d
    have hzero : sliceProdMean n k (2 * d) = 0 := by
      rw [sliceProdMean_def, Nat.descFactorial_of_lt hklt, Nat.cast_zero, zero_div]
    have hdel_nonpos : sliceProdMean n k (2 * d) - sliceProdMean n k d ^ 2 ≤ 0 := by
      rw [hzero, zero_sub]; exact neg_nonpos.mpr (sq_nonneg _)
    refine ⟨hdel_nonpos, ?_⟩
    rw [abs_of_nonpos hdel_nonpos, hzero, zero_sub, neg_neg]
    have hle_p := sliceProdMean_le_pow (n := n) (k := k) (m := d) hk (by omega)
    have hsq_le : sliceProdMean n k d ^ 2 ≤ p ^ (2 * d) := by
      simpa [← pow_mul, mul_comm d 2] using pow_le_pow_left₀ (sliceProdMean_nonneg n k d) hle_p 2
    have hp_eq : p ^ (2 * d) = p ^ (2 * d - 1) * p := by
      conv_lhs => rw [show 2 * d = (2 * d - 1) + 1 by omega, pow_add, pow_one]
    have h1p_ge : (9 / 10 : ℝ) ≤ 1 - p := by
      have hk_le_2d : (k : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hklt.le
      have hn20 : 20 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_20d
      have : p ≤ 1 / 10 := by dsimp only [p]; rw [div_le_iff₀ hn_pos]; linarith
      linarith
    have hk_bound : (k : ℝ) ≤ (7 / 4 : ℝ) * (d : ℝ) ^ 2 * (1 - p) := by
      rcases eq_or_lt_of_le hd with rfl | hd2
      · have hk_r : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
        nlinarith
      · have hk_le : (k : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hklt.le
        have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        nlinarith
    calc sliceProdMean n k d ^ 2
        ≤ p ^ (2 * d - 1) * p := by rw [← hp_eq]; exact hsq_le
      _ ≤ p ^ (2 * d - 1) * ((7 / 4 : ℝ) * (d : ℝ) ^ 2 * (1 - p) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk_bound hn_pos.le)
            (pow_nonneg hp0 _)
      _ = (7 / 4 : ℝ) * (d : ℝ) ^ 2 * p ^ (2 * d - 1) * (1 - p) / (n : ℝ) := by ring

/-- Lower bound on `δ₁` on the boolean slice in the regime `(e3.15)`:
`(9 / 10) * p^{2d-1} (1 - p) ≤ δ₁`. -/
theorem slice_tensorDelta_one_ge {n k d : ℕ} (hd : 1 ≤ d)
    (hn : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ))
    (hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ))
    (hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ)))) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    let h := (regime_p_bounds hd hn hk_low hk_high)
    (9 / 10 : ℝ) * p ^ (2 * d - 1) * (1 - p) ≤
      tensorDelta h.2.2.1 1 hd (sliceBoolMeasure n k) (sliceTensor n k d) := by
  intro p h
  obtain ⟨hk1, hk_le_n, h2d, hp_pos, _, _, _⟩ := h
  obtain ⟨hp1p, _, hn_sq, _⟩ := regime_prod_p_one_sub_p_ge hd hn hk_low hk_high
  have hdel := boolPoly_tensorDelta_sub_le hd hk1 hk_le_n h2d (s := 1) hd
  dsimp only at hdel; rw [pow_one] at hdel
  have h1 : p ^ (2 * d - 1) * (1 - p) - p ^ (2 * d - 1) * (12 * (d : ℝ) ^ 2 / (k : ℝ)) ≤
      tensorDelta h2d 1 hd (sliceBoolMeasure n k) (sliceTensor n k d) := by
    linarith [(abs_le.mp hdel).1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hkap_pos : 0 < tensorKappa d := tensorKappa_pos hd
  have hkap_ge := tensorKappa_ge d hd
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1p_k : 120 * (d : ℝ) ^ 2 ≤ (1 - p) * (k : ℝ) := by
    have hk_eq : (1 - p) * (k : ℝ) = (n : ℝ) * (p * (1 - p)) := by
      dsimp only [p]; field_simp [hn_pos.ne']
    have hn_exp : (n : ℝ) * (n : ℝ) ^ (-(1 / (2 * (d : ℝ)))) =
        (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) := by
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]
    have hsqrt_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) := by
      have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd_r
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by nlinarith
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      have : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ h2d_pos (by norm_num)]; linarith
      linarith
    have h4k_le : 4 * tensorKappa d ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have : 4 * tensorKappa d = ((4 * tensorKappa d) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [this]; exact Real.rpow_le_rpow (sq_nonneg _) hn_sq (by norm_num)
    have hprod_ge : 4 * tensorKappa d ^ 2 ≤ (n : ℝ) * (p * (1 - p)) := by
      calc 4 * tensorKappa d ^ 2 = tensorKappa d * (4 * tensorKappa d) := by ring
        _ ≤ tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (h4k_le.trans hsqrt_le) (tensorKappa_pos hd).le
        _ = (n : ℝ) * (tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ))))) := by
            rw [← hn_exp]; ring
        _ ≤ (n : ℝ) * (p * (1 - p)) := mul_le_mul_of_nonneg_left hp1p hn_pos.le
    have hd_le_kap : (d : ℝ) ≤ tensorKappa d := by
      have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      nlinarith
    have : 120 * (d : ℝ) ^ 2 ≤ 4 * tensorKappa d ^ 2 := by nlinarith
    linarith
  have h12 : 12 * (d : ℝ) ^ 2 / (k : ℝ) ≤ (1 / 10 : ℝ) * (1 - p) := by
    rw [div_le_iff₀ hk_pos]; linarith
  have hmul := mul_le_mul_of_nonneg_left h12 (pow_nonneg hp_pos.le (2 * d - 1))
  linarith

/-- Lower bound on `Σ₁ = δ₁ - δ₀` on the boolean slice in the regime `(e3.15)`:
`(9 / 10) * p^{2d-1} (1 - p) ≤ Σ₁`. -/
theorem slice_tensorSigma_one_ge {n k d : ℕ} (hd : 1 ≤ d)
    (hn : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ))
    (hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ))
    (hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ)))) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    let h := (regime_p_bounds hd hn hk_low hk_high)
    (9 / 10 : ℝ) * p ^ (2 * d - 1) * (1 - p) ≤
      tensorSigma h.2.2.1 1 hd (sliceBoolMeasure n k) (sliceTensor n k d) := by
  intro p h
  obtain ⟨_, hk_le_n, h2d, _, _, _, _⟩ := h
  obtain ⟨_, hn_20d⟩ := regime_n_ge_four_kappa_sq hd hn
  have hdel0 := (slice_tensorDelta_zero_nonpos_and_abs_le hd hk_le_n h2d hn_20d).1
  have hdel1 := slice_tensorDelta_one_ge hd hn hk_low hk_high
  rw [tensorSigma_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, pow_zero, pow_one, one_mul, neg_mul, mul_one]
  linarith

/-- Oscillation comparison `osc(X) ≤ δ₁²` in the regime `(e3.15)`. -/
theorem slice_tensorOsc_le_delta_one_sq {n k d : ℕ} (hd : 1 ≤ d)
    (hn : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ))
    (hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ))
    (hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ)))) :
    let h := (regime_p_bounds hd hn hk_low hk_high)
    tensorOsc hd h.2.2.1 (sliceBoolMeasure n k) (sliceTensor n k d) ≤
      tensorDelta h.2.2.1 1 hd (sliceBoolMeasure n k) (sliceTensor n k d) ^ 2 := by
  intro h
  obtain ⟨hk1, hk_le_n, h2d, hp_pos, _, _, _⟩ := h
  let p : ℝ := (k : ℝ) / (n : ℝ)
  have hosc := boolPoly_tensorOsc_le hd hk1 hk_le_n h2d
  dsimp only at hosc
  have hdel1 := slice_tensorDelta_one_ge hd hn hk_low hk_high
  dsimp only at hdel1
  have hdel1_sq : (81 / 100 : ℝ) * p ^ (4 * d - 2) * (1 - p) ^ 2 ≤
      tensorDelta h2d 1 hd (sliceBoolMeasure n k) (sliceTensor n k d) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hdel1 2
    have hpow : (p ^ (2 * d - 1)) ^ 2 = p ^ (4 * d - 2) := by rw [← pow_mul]; congr 1; omega
    calc (81 / 100 : ℝ) * p ^ (4 * d - 2) * (1 - p) ^ 2
        = ((9 / 10 : ℝ) * p ^ (2 * d - 1) * (1 - p)) ^ 2 := by rw [← hpow]; ring
      _ ≤ tensorDelta h2d 1 hd (sliceBoolMeasure n k) (sliceTensor n k d) ^ 2 := hsq
  obtain ⟨_, _, _, hn_p2d⟩ := regime_prod_p_one_sub_p_ge hd hn hk_low hk_high
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hkap_ge := tensorKappa_ge d hd
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h15_le : 15 * (d : ℝ) ^ 2 ≤ (81 / 100 : ℝ) * ((n : ℝ) * p ^ (2 * d) * (1 - p) ^ 2) := by
    have hd_le_kap : 720 * (d : ℝ) ≤ tensorKappa d := by
      have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      nlinarith
    have : 15 * (d : ℝ) ^ 2 ≤ (81 / 100 : ℝ) * tensorKappa d ^ 2 := by nlinarith
    linarith
  have hk_eq : (k : ℝ) = (n : ℝ) * p := by dsimp only [p]; field_simp [hn_pos.ne']
  have hp_pow : p ^ (2 * d - 1) * p ^ (2 * d - 1) = p ^ (4 * d - 2) := by
    rw [← pow_add]; congr 1; omega
  have hp_pow2 : p * p ^ (2 * d - 1) = p ^ (2 * d) := by
    conv_rhs => rw [show 2 * d = 1 + (2 * d - 1) by omega, pow_add, pow_one]
  have hosc_le : p ^ (2 * d - 1) * (15 * (d : ℝ) ^ 2 / (k : ℝ)) ≤
      (81 / 100 : ℝ) * p ^ (4 * d - 2) * (1 - p) ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hk_pos, hk_eq]
    calc p ^ (2 * d - 1) * (15 * (d : ℝ) ^ 2)
        ≤ p ^ (2 * d - 1) * ((81 / 100 : ℝ) * ((n : ℝ) * p ^ (2 * d) * (1 - p) ^ 2)) :=
          mul_le_mul_of_nonneg_left h15_le (pow_nonneg hp_pos.le _)
      _ = (81 / 100 : ℝ) * (p ^ (2 * d - 1) * p ^ (2 * d - 1)) * (1 - p) ^ 2 *
            ((n : ℝ) * p) := by rw [← hp_pow2]; ring
      _ = (81 / 100 : ℝ) * p ^ (4 * d - 2) * (1 - p) ^ 2 * ((n : ℝ) * p) := by rw [hp_pow]
  exact hosc.trans (hosc_le.trans hdel1_sq)

end SliceRegime

/-! ## Variance Approximation (`e3.16`) -/

section VarianceApproximation

private lemma prod_one_sub_ge_one_sub_sum' {m : ℕ} {f : ℕ → ℝ}
    (hf : ∀ u < m, 0 ≤ f u ∧ f u ≤ 1) :
    1 - ∑ u ∈ Finset.range m, f u ≤ ∏ u ∈ Finset.range m, (1 - f u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih fun u hu ↦ hf u (Nat.lt_succ_of_lt hu)
    obtain ⟨hm0, hm1⟩ := hf m (Nat.lt_succ_self m)
    have hprod_nn : 0 ≤ ∏ u ∈ Finset.range m, (1 - f u) :=
      Finset.prod_nonneg fun u hu ↦ sub_nonneg.mpr
        (hf u (Nat.lt_succ_of_lt (Finset.mem_range.mp hu))).2
    have hsum_nn : 0 ≤ ∑ u ∈ Finset.range m, f u :=
      Finset.sum_nonneg fun u hu ↦ (hf u (Nat.lt_succ_of_lt (Finset.mem_range.mp hu))).1
    rw [Finset.sum_range_succ, Finset.prod_range_succ]; nlinarith

private lemma sliceProdMean_ge_one_sub_sq_div {n k m : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ((k : ℝ) / (n : ℝ)) ^ m * (1 - (m : ℝ) ^ 2 / (k : ℝ)) ≤ sliceProdMean n k m := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hk1.trans hk)
  have hp_nn : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
  by_cases hmk : m ≤ k
  · rw [sliceProdMean_eq_prod (hmk.trans hk)]
    have hfac : ∀ j : Fin m,
        ((k : ℝ) / (n : ℝ)) * (1 - (j.1 : ℝ) / (k : ℝ)) ≤
          ((k : ℝ) - (j.1 : ℝ)) / ((n : ℝ) - (j.1 : ℝ)) := fun j ↦ by
      have hn_j : (0 : ℝ) < (n : ℝ) - (j.1 : ℝ) :=
        sub_pos.mpr (by exact_mod_cast j.2.trans_le (hmk.trans hk))
      rw [show ((k : ℝ) / (n : ℝ)) * (1 - (j.1 : ℝ) / (k : ℝ)) =
          ((k : ℝ) - (j.1 : ℝ)) / (n : ℝ) by field_simp [hn_pos.ne', hk_pos.ne']]
      exact div_le_div_of_nonneg_left
        (sub_nonneg.mpr (by exact_mod_cast (j.2.trans_le hmk).le))
        hn_j (by linarith [Nat.cast_nonneg (α := ℝ) j.1])
    have hprod_le :
        (∏ j : Fin m, ((k : ℝ) / (n : ℝ)) * (1 - (j.1 : ℝ) / (k : ℝ))) ≤
          ∏ j : Fin m, ((k : ℝ) - (j.1 : ℝ)) / ((n : ℝ) - (j.1 : ℝ)) :=
      Finset.prod_le_prod₀
        (fun j _ ↦ mul_nonneg hp_nn (sub_nonneg.mpr
          ((div_le_one hk_pos).mpr (by exact_mod_cast (j.2.trans_le hmk).le))))
        (fun j _ ↦ hfac j)
    have hprod_split :
        (∏ j : Fin m, ((k : ℝ) / (n : ℝ)) * (1 - (j.1 : ℝ) / (k : ℝ))) =
          ((k : ℝ) / (n : ℝ)) ^ m * ∏ j ∈ Finset.range m, (1 - (j : ℝ) / (k : ℝ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fin.prod_univ_eq_prod_range (fun j ↦ 1 - (j : ℝ) / (k : ℝ)) m]
    have hlow := prod_one_sub_ge_one_sub_sum' (m := m) (f := fun j ↦ (j : ℝ) / (k : ℝ))
      fun u hu ↦ ⟨by positivity, (div_le_one hk_pos).mpr (by exact_mod_cast (hu.trans_le hmk).le)⟩
    have hsum : ∑ u ∈ Finset.range m, (u : ℝ) / (k : ℝ) ≤ (m : ℝ) ^ 2 / (k : ℝ) := by
      calc ∑ u ∈ Finset.range m, (u : ℝ) / (k : ℝ)
          ≤ ∑ _u ∈ Finset.range m, (m : ℝ) / (k : ℝ) := Finset.sum_le_sum fun u hu ↦
            div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hu).le) hk_pos.le
        _ = (m : ℝ) ^ 2 / (k : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    calc ((k : ℝ) / (n : ℝ)) ^ m * (1 - (m : ℝ) ^ 2 / (k : ℝ))
        ≤ ((k : ℝ) / (n : ℝ)) ^ m * ∏ u ∈ Finset.range m, (1 - (u : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hp_nn m)
      _ = ∏ j : Fin m, ((k : ℝ) / (n : ℝ)) * (1 - (j.1 : ℝ) / (k : ℝ)) := hprod_split.symm
      _ ≤ ∏ j : Fin m, ((k : ℝ) - (j.1 : ℝ)) / ((n : ℝ) - (j.1 : ℝ)) := hprod_le
  · have hkm : k < m := Nat.lt_of_not_ge hmk
    have h1le : (1 : ℝ) ≤ (m : ℝ) ^ 2 / (k : ℝ) := by
      rw [one_le_div hk_pos]
      have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm.le
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp_nn m) (by linarith)).trans
      (sliceProdMean_nonneg n k m)

private lemma boolPoly_tensorDelta_sub_le_six {n k d s : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k)
    (hk : k ≤ n) (h2d : 2 * d ≤ n) (hs : s ≤ d) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    |tensorDelta h2d s hs (sliceBoolMeasure n k) (sliceTensor n k d) -
        p ^ (2 * d - s) * (1 - p ^ s)| ≤
      p ^ (2 * d - s) * (6 * (d : ℝ) ^ 2 / (k : ℝ)) := by
  intro p
  have hn1 : 1 ≤ n := hk1.trans hk
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn1)).mpr (by exact_mod_cast hk)
  rw [slice_tensorDelta_eq hk h2d hs]
  have h1 := sliceProdMean_ge_one_sub_sq_div (n := n) (m := 2 * d - s) hk1 hk
  have h1le := sliceProdMean_le_pow (n := n) (m := 2 * d - s) hk hn1
  have h2 := sliceProdMean_ge_one_sub_sq_div (n := n) (m := d) hk1 hk
  have h2le := sliceProdMean_le_pow (n := n) (m := d) hk hn1
  have hdif1 : |sliceProdMean n k (2 * d - s) - p ^ (2 * d - s)| ≤
      p ^ (2 * d - s) * (4 * (d : ℝ) ^ 2 / (k : ℝ)) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1le)]
    have hm_le : ((2 * d - s : ℕ) : ℝ) ^ 2 ≤ 4 * (d : ℝ) ^ 2 := by
      have : ((2 * d - s : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : 2 * d - s ≤ 2 * d)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hm_le (Nat.cast_nonneg k)) (pow_nonneg hp0 (2 * d - s))
    have h1' : p ^ (2 * d - s) - sliceProdMean n k (2 * d - s) ≤
        p ^ (2 * d - s) * (((2 * d - s : ℕ) : ℝ) ^ 2 / (k : ℝ)) := by
      dsimp only [p] at h1 ⊢; linarith
    exact h1'.trans (hmul.trans_eq (by ring))
  have hdif2 : |p ^ (2 * d) - sliceProdMean n k d ^ 2| ≤
      p ^ (2 * d - s) * (2 * (d : ℝ) ^ 2 / (k : ℝ)) := by
    have hsq : p ^ (2 * d) - sliceProdMean n k d ^ 2 =
        (p ^ d + sliceProdMean n k d) * (p ^ d - sliceProdMean n k d) := by
      rw [show 2 * d = d + d by omega, pow_add]; ring
    have hnn : 0 ≤ p ^ (2 * d) - sliceProdMean n k d ^ 2 := by
      rw [hsq]
      exact mul_nonneg (add_nonneg (pow_nonneg hp0 d) (sliceProdMean_nonneg n k d))
        (sub_nonneg.mpr h2le)
    rw [abs_of_nonneg hnn, hsq]
    have h2' : p ^ d - sliceProdMean n k d ≤ p ^ d * ((d : ℝ) ^ 2 / (k : ℝ)) := by
      dsimp only [p] at h2 ⊢; linarith
    have hp_pow : p ^ (2 * d) ≤ p ^ (2 * d - s) := by
      conv_lhs => rw [show 2 * d = (2 * d - s) + s by omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hp0 _) (pow_le_one₀ hp0 hp1)
    calc (p ^ d + sliceProdMean n k d) * (p ^ d - sliceProdMean n k d)
        ≤ (2 * p ^ d) * (p ^ d * ((d : ℝ) ^ 2 / (k : ℝ))) :=
          mul_le_mul (by linarith) h2' (sub_nonneg.mpr h2le) (by positivity)
      _ = p ^ (2 * d) * (2 * (d : ℝ) ^ 2 / (k : ℝ)) := by
          rw [show 2 * d = d + d by omega, pow_add]; ring
      _ ≤ p ^ (2 * d - s) * (2 * (d : ℝ) ^ 2 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hp_pow (by positivity)
  have hid : sliceProdMean n k (2 * d - s) - sliceProdMean n k d ^ 2 -
      p ^ (2 * d - s) * (1 - p ^ s) =
      (sliceProdMean n k (2 * d - s) - p ^ (2 * d - s)) +
        (p ^ (2 * d) - sliceProdMean n k d ^ 2) := by
    have hp2d : p ^ (2 * d - s) * p ^ s = p ^ (2 * d) := by
      rw [← pow_add, show 2 * d - s + s = 2 * d by omega]
    rw [mul_sub, mul_one, hp2d]; ring
  rw [hid]
  calc |(sliceProdMean n k (2 * d - s) - p ^ (2 * d - s)) + (p ^ (2 * d) - sliceProdMean n k d ^ 2)|
      ≤ |sliceProdMean n k (2 * d - s) - p ^ (2 * d - s)| +
          |p ^ (2 * d) - sliceProdMean n k d ^ 2| := abs_add_le _ _
    _ ≤ p ^ (2 * d - s) * (4 * (d : ℝ) ^ 2 / (k : ℝ)) +
          p ^ (2 * d - s) * (2 * (d : ℝ) ^ 2 / (k : ℝ)) := add_le_add hdif1 hdif2
    _ = p ^ (2 * d - s) * (6 * (d : ℝ) ^ 2 / (k : ℝ)) := by ring

private lemma boolPoly_tensorSigma_sub_le_six {n k d s : ℕ} (hd : 1 ≤ d) (hs1 : 1 ≤ s)
    (hs : s ≤ d) (hk1 : 1 ≤ k) (hk : k ≤ n) (h2d : 2 * d ≤ n) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    |tensorSigma h2d s hs (sliceBoolMeasure n k) (sliceTensor n k d) -
        p ^ (2 * d - s) * (1 - p) ^ s| ≤
      p ^ (2 * d - s) * (1 + p) ^ s * (6 * (d : ℝ) ^ 2 / (k : ℝ)) := by
  intro p
  have hid1 :
      (∑ t : Fin (s + 1), (Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ (s - t.1) *
        (p ^ (2 * d - t.1) * (1 - p ^ t.1))) = p ^ (2 * d - s) * (1 - p) ^ s := by
    have hsplit :
        (∑ t : Fin (s + 1), (Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ (s - t.1) *
          (p ^ (2 * d - t.1) * (1 - p ^ t.1))) =
        p ^ (2 * d - s) *
          (∑ t ∈ Finset.range (s + 1), (1 : ℝ) ^ t * (-p) ^ (s - t) * (Nat.choose s t : ℝ)) -
        p ^ (2 * d) *
          (∑ t ∈ Finset.range (s + 1),
            (1 : ℝ) ^ t * (-1 : ℝ) ^ (s - t) * (Nat.choose s t : ℝ)) := by
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hts : t.1 ≤ s := Nat.lt_succ_iff.mp t.2
      have hp_t : p ^ (2 * d - t.1) = p ^ (2 * d - s) * p ^ (s - t.1) := by
        rw [← pow_add, show (2 * d - s) + (s - t.1) = 2 * d - t.1 by omega]
      have hp_2d : p ^ (2 * d - t.1) * p ^ t.1 = p ^ (2 * d) := by
        rw [← pow_add, show (2 * d - t.1) + t.1 = 2 * d by omega]
      rw [mul_sub, mul_one, hp_2d, hp_t, neg_pow]; ring
    rw [hsplit, ← add_pow (1 : ℝ) (-p) s, ← add_pow (1 : ℝ) (-1 : ℝ) s, add_neg_cancel,
      zero_pow (by omega : s ≠ 0), mul_zero, sub_zero, ← sub_eq_add_neg]
  rw [tensorSigma_def, ← hid1, ← Finset.sum_sub_distrib]
  calc |∑ t : Fin (s + 1), ((Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ (s - t.1) *
          tensorDelta h2d t.1 (by omega) (sliceBoolMeasure n k) (sliceTensor n k d) -
        (Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ (s - t.1) * (p ^ (2 * d - t.1) * (1 - p ^ t.1)))|
      ≤ ∑ t : Fin (s + 1), |(Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ (s - t.1) *
          (tensorDelta h2d t.1 (by omega) (sliceBoolMeasure n k) (sliceTensor n k d) -
            p ^ (2 * d - t.1) * (1 - p ^ t.1))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun t _ ↦ ?_)
        rw [← mul_sub]
    _ ≤ ∑ t : Fin (s + 1), (Nat.choose s t.1 : ℝ) *
          (p ^ (2 * d - t.1) * (6 * (d : ℝ) ^ 2 / (k : ℝ))) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          show |(-1 : ℝ) ^ (s - t.1)| = 1 by rw [abs_pow, abs_neg, abs_one, one_pow], mul_one]
        exact mul_le_mul_of_nonneg_left
          (boolPoly_tensorDelta_sub_le_six hd hk1 hk h2d (by omega)) (Nat.cast_nonneg _)
    _ = p ^ (2 * d - s) *
          (∑ t ∈ Finset.range (s + 1), (1 : ℝ) ^ t * p ^ (s - t) * (Nat.choose s t : ℝ)) *
          (6 * (d : ℝ) ^ 2 / (k : ℝ)) := by
        rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hts : t.1 ≤ s := Nat.lt_succ_iff.mp t.2
        have hp_t : p ^ (2 * d - t.1) = p ^ (2 * d - s) * p ^ (s - t.1) := by
          rw [← pow_add, show (2 * d - s) + (s - t.1) = 2 * d - t.1 by omega]
        rw [hp_t, one_pow, one_mul]; ring
    _ = p ^ (2 * d - s) * (1 + p) ^ s * (6 * (d : ℝ) ^ 2 / (k : ℝ)) := by
        rw [← add_pow (1 : ℝ) p s]

theorem regime_variance_ratio_le_half {n k d : ℕ} (hd : 1 ≤ d)
    (hn : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ))
    (hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ))
    (hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ)))) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    6 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p) ^ d * (n : ℝ)) ≤ 1 / 2 := by
  intro p
  obtain ⟨_, _, h2d, hp_pos, hp_lt_one, _, h1p_low⟩ := regime_p_bounds hd hn hk_low hk_high
  have hkap_pos : 0 < tensorKappa d := tensorKappa_pos hd
  have hkap_ge := tensorKappa_ge d hd
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hden_ge : (1 / 2 : ℝ) * tensorKappa d ^ (2 * d) ≤ p * (1 - p) ^ d * (n : ℝ) := by
    rcases le_or_gt p (1 / 2) with hp_half | hp_half
    · have h1pd : (1 / 2 : ℝ) ^ d ≤ (1 - p) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
      have hn_ge_pow : (4 * tensorKappa d) ^ (2 * d - 1) ≤ (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) := by
        have h1 : (4 * tensorKappa d) ^ (2 * d - 1) =
            ((4 * tensorKappa d) ^ (2 * d : ℕ)) ^ ((2 * (d : ℝ) - 1) / (2 * (d : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; rw [Nat.cast_sub (by omega)]; push_cast; field_simp [h2d_pos.ne']
        rw [h1, show 1 - 1 / (2 * (d : ℝ)) = (2 * (d : ℝ) - 1) / (2 * (d : ℝ)) by
          field_simp [h2d_pos.ne']]
        exact Real.rpow_le_rpow (by positivity) hn (div_nonneg (by linarith) h2d_pos.le)
      have hpn : 2 * tensorKappa d * (4 * tensorKappa d) ^ (2 * d - 1) ≤ p * (n : ℝ) := by
        rw [show p * (n : ℝ) = (k : ℝ) by dsimp only [p]; field_simp [hn_pos.ne']]
        exact (mul_le_mul_of_nonneg_left hn_ge_pow (by positivity)).trans hk_low
      have h2d_pow : (1 / 2 : ℝ) ^ d * (2 * tensorKappa d * (4 * tensorKappa d) ^ (2 * d - 1)) =
          2 ^ (3 * d - 1) * tensorKappa d ^ (2 * d) := by
        have hpow_split : (4 : ℝ) ^ (2 * d - 1) = 2 ^ (4 * d - 2) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
        have hpow_k : tensorKappa d * tensorKappa d ^ (2 * d - 1) = tensorKappa d ^ (2 * d) := by
          conv_rhs => rw [show 2 * d = 1 + (2 * d - 1) by omega, pow_add, pow_one]
        have h2p : (2 : ℝ) * 2 ^ (4 * d - 2) = 2 ^ (4 * d - 1) := by
          conv_rhs => rw [show 4 * d - 1 = 1 + (4 * d - 2) by omega, pow_add, pow_one]
        have h2d' : (2 : ℝ) ^ (4 * d - 1) / 2 ^ d = 2 ^ (3 * d - 1) := by
          rw [div_eq_iff (pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)), ← pow_add]; congr 1; omega
        rw [mul_pow, hpow_split, one_div, inv_pow]
        calc (2 ^ d : ℝ)⁻¹ * (2 * tensorKappa d * (2 ^ (4 * d - 2) * tensorKappa d ^ (2 * d - 1)))
            = ((2 : ℝ) * 2 ^ (4 * d - 2) / 2 ^ d) * (tensorKappa d * tensorKappa d ^ (2 * d -
              1)) := by
              ring
          _ = 2 ^ (3 * d - 1) * tensorKappa d ^ (2 * d) := by rw [h2p, h2d', hpow_k]
      have h2_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 * d - 1) :=
        le_trans (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      calc (1 / 2 : ℝ) * tensorKappa d ^ (2 * d)
          ≤ 2 ^ (3 * d - 1) * tensorKappa d ^ (2 * d) :=
            mul_le_mul_of_nonneg_right h2_ge (by positivity)
        _ = (1 / 2 : ℝ) ^ d * (2 * tensorKappa d * (4 * tensorKappa d) ^ (2 * d - 1)) :=
            h2d_pow.symm
        _ ≤ (1 - p) ^ d * (p * (n : ℝ)) := mul_le_mul h1pd hpn (by positivity) (by positivity)
        _ = p * (1 - p) ^ d * (n : ℝ) := by ring
    · have hp_half' : (1 / 2 : ℝ) ≤ p := hp_half.le
      have h1pd : (2 * tensorKappa d) ^ d * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 - p) ^ d := by
        have hpow := pow_le_pow_left₀ (by positivity) h1p_low d
        have hd_ne : (d : ℝ) ≠ 0 := by linarith
        have hr_eq : ((n : ℝ) ^ (-(1 / (2 * (d : ℝ))))) ^ d = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; field_simp [hd_ne]
        rwa [mul_pow, hr_eq] at hpow
      have hn_half : (4 * tensorKappa d) ^ d ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (4 * tensorKappa d) ^ d = ((4 * tensorKappa d) ^ (2 * d : ℕ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
        rw [h1]; exact Real.rpow_le_rpow (by positivity) hn (by norm_num)
      have hn_split : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) =
              (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hn_pos]
        norm_num
      have h1 : (1 / 2 : ℝ) * (2 * tensorKappa d) ^ d * (4 * tensorKappa d) ^ d =
          (1 / 2 : ℝ) * 8 ^ d * tensorKappa d ^ (2 * d) := by
        have h24 : (2 : ℝ) ^ d * (4 : ℝ) ^ d = 8 ^ d := by rw [← mul_pow]; norm_num
        rw [mul_pow, mul_pow, show 2 * d = d + d by omega, pow_add]
        calc (1 / 2 : ℝ) * (2 ^ d * tensorKappa d ^ d) * (4 ^ d * tensorKappa d ^ d)
            = (1 / 2 : ℝ) * (2 ^ d * 4 ^ d) * (tensorKappa d ^ d * tensorKappa d ^ d) := by ring
          _ = (1 / 2 : ℝ) * 8 ^ d * (tensorKappa d ^ d * tensorKappa d ^ d) := by rw [h24]
      have h8 : (1 : ℝ) ≤ 8 ^ d := one_le_pow₀ (by norm_num)
      calc (1 / 2 : ℝ) * tensorKappa d ^ (2 * d)
          ≤ (1 / 2 : ℝ) * 8 ^ d * tensorKappa d ^ (2 * d) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (1 / 2 : ℝ) * ((2 * tensorKappa d) ^ d * (4 * tensorKappa d) ^ d) := by rw [← h1]; ring
        _ ≤ (1 / 2 : ℝ) * ((2 * tensorKappa d) ^ d * (n : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn_half (by positivity))
              (by norm_num)
        _ = (1 / 2 : ℝ) * ((2 * tensorKappa d) ^ d * (n : ℝ) ^ (-(1 / 2 : ℝ))) * (n : ℝ) := by
            rw [← hn_split]; ring
        _ ≤ p * (1 - p) ^ d * (n : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hp_half' h1pd (by positivity) hp_pos.le) hn_pos.le
  have hnum_le : 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d ≤ (1 / 2 : ℝ) * tensorKappa d ^ (2 * d) := by
    have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd_r
    have hpow2 : (2 : ℝ) ^ d ≤ tensorKappa d := by
      calc (2 : ℝ) ^ d ≤ (18 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
        _ ≤ tensorKappa d := by
            rw [tensorKappa_def]
            have h1 : (1 : ℝ) ≤ 20 * (d : ℝ) ^ 3 := by linarith
            have h2 : (1 : ℝ) ≤ (Nat.factorial (2 * d) : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
            have h18_nn : (0 : ℝ) ≤ (18 : ℝ) ^ d := by positivity
            calc (18 : ℝ) ^ d = 1 * (18 : ℝ) ^ d * 1 := by ring
              _ ≤ 20 * (d : ℝ) ^ 3 * (18 : ℝ) ^ d * (Nat.factorial (2 * d) : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right h1 h18_nn) h2 (by norm_num) (by positivity)
    have hkap_2d : tensorKappa d ^ 2 ≤ tensorKappa d ^ (2 * d) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have h12 : 24 * (d : ℝ) ^ 2 ≤ tensorKappa d := by
      have : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith
      linarith
    have hmul := mul_le_mul h12 hpow2 (by positivity) (by positivity)
    linarith [show tensorKappa d * tensorKappa d = tensorKappa d ^ 2 by ring]
  rw [div_le_iff₀ (by positivity)]; linarith

/-- Variance approximation on the boolean slice (`\label{e3.16}` in Theorem `t3.2`). -/
theorem boolPoly_slice_variance_sub_le {n k d : ℕ} (hd : 1 ≤ d)
    (hn : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ))
    (hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ))
    (hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))))
    (a : Finset (Fin n) → ℝ) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    let σSq : ℝ := variance (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) (sliceBoolMeasure n k)
    |σSq - ∑ s ∈ Finset.Icc 1 d, p ^ (2 * d - s) * (1 - p) ^ s * boolPolySeminorm n d s a ^ 2| ≤
      12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (1 - p) ^ d * (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ)) +
        12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p) ^ d) * (σSq / (n : ℝ)) := by
  intro p σSq
  obtain ⟨hk1, hk_le_n, h2d, hp_pos, hp_lt_one, _, _⟩ := regime_p_bounds hd hn hk_low hk_high
  obtain ⟨_, hn_20d⟩ := regime_n_ge_four_kappa_sq hd hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  let V : ℝ :=
    ∑ s ∈ Finset.Icc 1 d, p ^ (2 * d - s) * (1 - p) ^ s * boolPolySeminorm n d s a ^ 2
  have hV_fin : V =
      ∑ i : Fin d, p ^ (2 * d - (i.1 + 1)) * (1 - p) ^ (i.1 + 1) *
        boolPolySeminorm n d (i.1 + 1) a ^ 2 := by
    dsimp only [V]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦
      p ^ (2 * d - (i + 1)) * (1 - p) ^ (i + 1) * boolPolySeminorm n d (i + 1) a ^ 2) d]
    refine (Finset.sum_nbij' (fun i ↦ i + 1) (fun s ↦ s - 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
      (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
      (fun i _ ↦ by omega) (fun s hs ↦ by have := Finset.mem_Icc.mp hs; omega)
      (fun _ _ ↦ rfl)).symm
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun s _ ↦
    mul_nonneg (mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg h1p_pos.le _)) (sq_nonneg _)
  have hvar : σSq = tensorDelta h2d 0 (Nat.zero_le d) (sliceBoolMeasure n k) (sliceTensor n k d) *
        boolPolySeminorm n d 0 a ^ 2 +
      ∑ i : Fin d,
        tensorSigma h2d (i.1 + 1) (by omega) (sliceBoolMeasure n k) (sliceTensor n k d) *
          boolPolySeminorm n d (i.1 + 1) a ^ 2 := by
    dsimp only [σSq]
    rw [boolPoly_variance_eq hk_le_n h2d a, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    have hsig0 : tensorSigma h2d 0 (Nat.zero_le d) (sliceBoolMeasure n k) (sliceTensor n k d) =
        tensorDelta h2d 0 (Nat.zero_le d) (sliceBoolMeasure n k) (sliceTensor n k d) := by
      rw [tensorSigma_def]; simp
    rw [hsig0]
  have hdiff_eq : σSq - V =
      tensorDelta h2d 0 (Nat.zero_le d) (sliceBoolMeasure n k) (sliceTensor n k d) *
        boolPolySeminorm n d 0 a ^ 2 +
      ∑ i : Fin d,
        (tensorSigma h2d (i.1 + 1) (by omega) (sliceBoolMeasure n k) (sliceTensor n k d) -
          p ^ (2 * d - (i.1 + 1)) * (1 - p) ^ (i.1 + 1)) *
          boolPolySeminorm n d (i.1 + 1) a ^ 2 := by
    rw [hvar, hV_fin, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  let c₁ : ℝ := 6 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p) ^ d * (n : ℝ))
  have hc1_nn : 0 ≤ c₁ := by positivity
  have hc1_half : c₁ ≤ 1 / 2 := regime_variance_ratio_le_half hd hn hk_low hk_high
  have hdel0_abs : |tensorDelta h2d 0 (Nat.zero_le d) (sliceBoolMeasure n k) (sliceTensor n k d)| ≤
      2 * (d : ℝ) ^ 2 / (n : ℝ) := by
    have h0 := (slice_tensorDelta_zero_nonpos_and_abs_le hd hk_le_n h2d hn_20d).2
    have hp_le1 : p ^ (2 * d - 1) ≤ 1 := pow_le_one₀ hp_pos.le hp_lt_one.le
    have h1p_le1 : 1 - p ≤ 1 := by linarith
    calc |tensorDelta h2d 0 (Nat.zero_le d) (sliceBoolMeasure n k) (sliceTensor n k d)|
        ≤ (7 / 4 : ℝ) * (d : ℝ) ^ 2 * p ^ (2 * d - 1) * (1 - p) / (n : ℝ) := h0
      _ ≤ (7 / 4 : ℝ) * (d : ℝ) ^ 2 * 1 * 1 / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hp_le1 (by positivity))
            h1p_le1 h1p_pos.le (by positivity)) hn_pos.le
      _ ≤ 2 * (d : ℝ) ^ 2 / (n : ℝ) := by
          have : 0 ≤ (d : ℝ) ^ 2 / (n : ℝ) := by positivity
          linarith [show (7 / 4 : ℝ) * (d : ℝ) ^ 2 * 1 * 1 / (n : ℝ) =
              (7 / 4 : ℝ) * ((d : ℝ) ^ 2 / (n : ℝ)) by ring,
            show 2 * (d : ℝ) ^ 2 / (n : ℝ) = 2 * ((d : ℝ) ^ 2 / (n : ℝ)) by ring]
  have hsum_err :
      |∑ i : Fin d,
        (tensorSigma h2d (i.1 + 1) (by omega) (sliceBoolMeasure n k) (sliceTensor n k d) -
          p ^ (2 * d - (i.1 + 1)) * (1 - p) ^ (i.1 + 1)) *
          boolPolySeminorm n d (i.1 + 1) a ^ 2| ≤ c₁ * V := by
    calc |∑ i : Fin d,
            (tensorSigma h2d (i.1 + 1) (by omega) (sliceBoolMeasure n k) (sliceTensor n k d) -
              p ^ (2 * d - (i.1 + 1)) * (1 - p) ^ (i.1 + 1)) *
              boolPolySeminorm n d (i.1 + 1) a ^ 2|
        ≤ ∑ i : Fin d,
            |(tensorSigma h2d (i.1 + 1) (by omega) (sliceBoolMeasure n k) (sliceTensor n k d) -
              p ^ (2 * d - (i.1 + 1)) * (1 - p) ^ (i.1 + 1)) *
              boolPolySeminorm n d (i.1 + 1) a ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d,
            c₁ * (p ^ (2 * d - (i.1 + 1)) * (1 - p) ^ (i.1 + 1) *
              boolPolySeminorm n d (i.1 + 1) a ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          set s := i.1 + 1
          have hs1 : 1 ≤ s := by omega
          have hsd : s ≤ d := by omega
          rw [abs_mul, abs_of_nonneg (sq_nonneg (boolPolySeminorm n d s a))]
          have hsig := boolPoly_tensorSigma_sub_le_six hd hs1 hsd hk1 hk_le_n h2d
          dsimp only at hsig
          have h1p_s_le : (1 + p) ^ s / (1 - p) ^ s ≤ (2 / (1 - p)) ^ d := by
            rw [← div_pow]
            exact (pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right (by linarith) h1p_pos.le) s).trans
              (pow_le_pow_right₀ (by rw [one_le_div h1p_pos]; linarith) hsd)
          have hk_eq : (k : ℝ) = p * (n : ℝ) := by dsimp only [p]; field_simp [hn_pos.ne']
          have hrewrite :
              p ^ (2 * d - s) * (1 + p) ^ s * (6 * (d : ℝ) ^ 2 / (k : ℝ)) =
                (6 * (d : ℝ) ^ 2 / (p * (n : ℝ)) * ((1 + p) ^ s / (1 - p) ^ s)) *
                  (p ^ (2 * d - s) * (1 - p) ^ s) := by
            rw [hk_eq]; field_simp [hp_pos.ne', hn_pos.ne', h1p_pos.ne']
          have hratio : p ^ (2 * d - s) * (1 + p) ^ s * (6 * (d : ℝ) ^ 2 / (k : ℝ)) ≤
              c₁ * (p ^ (2 * d - s) * (1 - p) ^ s) := by
            rw [hrewrite]
            exact mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left h1p_s_le (by positivity)).trans_eq
                (by dsimp only [c₁]; rw [div_pow]; ring))
              (mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg h1p_pos.le _))
          exact (mul_le_mul_of_nonneg_right (hsig.trans hratio)
            (sq_nonneg (boolPolySeminorm n d s a))).trans_eq (by ring)
      _ = c₁ * V := by rw [← Finset.mul_sum, ← hV_fin]
  have htri : |σSq - V| ≤
      2 * (d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2 + c₁ * V := by
    rw [hdiff_eq]
    calc _ ≤ |tensorDelta h2d 0 (Nat.zero_le d) (sliceBoolMeasure n k) (sliceTensor n k d) *
                boolPolySeminorm n d 0 a ^ 2| +
              |∑ i : Fin d,
                (tensorSigma h2d (i.1 + 1) (by omega) (sliceBoolMeasure n k) (sliceTensor n k d) -
                  p ^ (2 * d - (i.1 + 1)) * (1 - p) ^ (i.1 + 1)) *
                  boolPolySeminorm n d (i.1 + 1) a ^ 2| := abs_add_le _ _
      _ ≤ 2 * (d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2 + c₁ * V := by
          refine add_le_add ?_ hsum_err
          rw [abs_mul, abs_of_nonneg (sq_nonneg (boolPolySeminorm n d 0 a))]
          exact mul_le_mul_of_nonneg_right hdel0_abs (sq_nonneg _)
  have hV_le : V ≤ 2 * σSq + 4 * (d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2 := by
    have hmul : c₁ * V ≤ (1 / 2 : ℝ) * V := mul_le_mul_of_nonneg_right hc1_half hV_nn
    have h4 : 4 * (d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2 =
        2 * (2 * (d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2) := by ring
    linarith [(abs_sub_le_iff.mp htri).2, h4]
  have hc1_V : c₁ * V ≤
      2 * c₁ * σSq + (4 * c₁) * ((d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hV_le hc1_nn
    linarith [show c₁ * (2 * σSq + 4 * (d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2) =
        2 * c₁ * σSq + (4 * c₁) * ((d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2) by ring]
  have h2d_ge : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  have h1p_d_le : (1 - p) ^ d ≤ 1 := pow_le_one₀ h1p_pos.le (by linarith)
  have hcoeff0 : (2 + 4 * c₁) * ((d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2) ≤
      12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (1 - p) ^ d * (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ)) := by
    have h4_le : 4 ≤ 12 * (2 : ℝ) ^ d / (1 - p) ^ d := by
      rw [le_div_iff₀ (pow_pos h1p_pos d)]; nlinarith
    have hnn : 0 ≤ (d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2 := by positivity
    calc (2 + 4 * c₁) * ((d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2)
        ≤ (12 * (2 : ℝ) ^ d / (1 - p) ^ d) *
            ((d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2) :=
          mul_le_mul_of_nonneg_right ((by linarith : 2 + 4 * c₁ ≤ 4).trans h4_le) hnn
      _ = 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (1 - p) ^ d *
            (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ)) := by ring
  calc |σSq - V|
      ≤ 2 * (d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2 + c₁ * V := htri
    _ ≤ (2 + 4 * c₁) * ((d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2) +
          2 * c₁ * σSq := by
        linarith [show 2 * (d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2 =
            2 * ((d : ℝ) ^ 2 / (n : ℝ) * boolPolySeminorm n d 0 a ^ 2) by ring]
    _ ≤ 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (1 - p) ^ d * (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ)) +
          12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p) ^ d) * (σSq / (n : ℝ)) := by
        rw [show 2 * c₁ * σSq =
            12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p) ^ d) * (σSq / (n : ℝ)) by
          dsimp only [c₁]; ring]
        linarith [hcoeff0]

end VarianceApproximation

end Papers.arxiv_2205_00708
