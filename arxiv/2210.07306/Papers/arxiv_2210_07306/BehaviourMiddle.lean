module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov and Alexey Slizkov,
   "Feynman checkers: number-theoretic properties", arXiv:2210.07306 (main.tex),
   https://arxiv.org/abs/2210.07306v1 (Reviews in Mathematical Physics, 2023,
   DOI: https://doi.org/10.1142/S0129055X23500228). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/

public import Papers.arxiv_2210_07306.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2210_07306.AsymptoticFormula
import Papers.arxiv_2210_07306.CheckersYoungBijection
import Papers.arxiv_2210_07306.NeighbourRelation

/-!
# Behaviour of Feynman Checkers and Young Diagrams Near the Angle Middle

This module formalizes Section 4, Theorem 4, Corollary 1, and Section 1, Theorem 2 of
Fedor Kuyanov and Alexey Slizkov, *"Feynman checkers: number-theoretic properties"*
(`arXiv:2210.07306v1`):

1. **Sign alternation near the angle middle (§4, Theorem 4)**:
   For any fixed nonzero integer `x ≠ 0`, all sufficiently large `t` with `Odd (x + t)` satisfy
   `Real.sign (tildeA1Std x t) = (-1) ^ (t / 4)`.
   - When `t % 4 = 3`, `Odd (x + t)` forces `Even x`, and the result follows from
     `tildeA1Std_sign_four_mul_add_three` (`NeighbourRelation`).
   - When `t % 4 ≠ 3`, `asymptotic_a1_proposition_eps1` (`AsymptoticFormula`) combines with the
     phase limit `thetaStd x t - (π / 4) * (t + 1) → 0` and the nonvanishing of
     `sin ((π / 4) * (t + 1))` for `t % 4 ∈ {0, 1, 2}`.
2. **Eventual nonvanishing (§4, Corollary 1)**:
   For any fixed `x ≠ 0`, eventually `Odd (x + t) → tildeA1Std x t ≠ 0`.
3. **Young diagram step-parity dominance near the diagonal (§1, Theorem 2)**:
   For any nonzero integer `d ≠ 0`, there exists `w₀ : ℕ` such that for all `w > w₀`,
   `oddStepCount w h > evenStepCount w h` (and equivalently for canonical
   `oddCornerYoungDiagrams` / `evenCornerYoungDiagrams` cardinalities, where `h = w + d`) holds if
   and only if `(2 * w + d) % 8 ∈ {1, 2, 3, 4}`.

## Main declarations

- `Papers.arxiv_2210_07306.tildeA1Std_sign_middle`
- `Papers.arxiv_2210_07306.tildeA1Std_sign_middle_int`
- `Papers.arxiv_2210_07306.tildeA1Std_ne_zero_eventually`
- `Papers.arxiv_2210_07306.tildeA1Std_ne_zero_eventually_int`
- `Papers.arxiv_2210_07306.oddStepCount_gt_evenStepCount_middle_iff`
- `Papers.arxiv_2210_07306.oddStepCount_gt_evenStepCount_middle_height_iff`
- `Papers.arxiv_2210_07306.card_oddCornerYoungDiagrams_gt_even_middle_iff`
- `Papers.arxiv_2210_07306.card_oddCornerYoungDiagrams_gt_even_middle_height_iff`

## Source correspondence

- §4, Theorem 4: `tildeA1Std_sign_middle`,
  `tildeA1Std_sign_middle_int`.
- §4, Corollary 1: `tildeA1Std_ne_zero_eventually`,
  `tildeA1Std_ne_zero_eventually_int`.
- §1, Theorem 2: `oddStepCount_gt_evenStepCount_middle_iff`,
  `oddStepCount_gt_evenStepCount_middle_height_iff`,
  `card_oddCornerYoungDiagrams_gt_even_middle_iff`,
  `card_oddCornerYoungDiagrams_gt_even_middle_height_iff`.

## Formalization Notes

- In §1, Theorem 2 (`\label{young-middle-theorem}`, `main.tex:72-74`), the source omits the
  hypothesis `d ≠ 0`: when `d = 0` (`h = w`), `oddStepCount w w > evenStepCount w w` holds iff
  `w % 4 = 1` (i.e. `(2 * w) % 8 = 2`), whereas `(2 * w) % 8 ∈ {1, 2, 3, 4}` also holds when
  `w ≡ 2 (mod 4)`, as refuted by `young_middle_d_zero_counterexample` in `NeighbourRelation`.
-/

public section

namespace Papers.arxiv_2210_07306

/-! ### Phase asymptotic `θ(x, t) - (π / 4)(t + 1) → 0` and nonvanishing away from `t ≡ 3` -/

private lemma one_div_sqrt_two_mul_one_sub_sq_bound {u : ℝ} (hu : u ^ 2 ≤ 1 / 4) :
    0 ≤ 1 / Real.sqrt (2 * (1 - u ^ 2)) - 1 / Real.sqrt 2 ∧
      1 / Real.sqrt (2 * (1 - u ^ 2)) - 1 / Real.sqrt 2 ≤ u ^ 2 := by
  have hu0 : 0 ≤ u ^ 2 := sq_nonneg u
  have h1u : 3 / 2 ≤ 2 * (1 - u ^ 2) := by linarith
  have h2u : 2 * (1 - u ^ 2) ≤ 2 := by linarith
  set a : ℝ := Real.sqrt 2
  set b : ℝ := Real.sqrt (2 * (1 - u ^ 2))
  have ha_sq : a ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = 2 * (1 - u ^ 2) := Real.sq_sqrt (by linarith)
  have ha_gt1 : 1 < a := by nlinarith [Real.sqrt_nonneg 2]
  have hb_gt1 : 1 < b := by nlinarith [Real.sqrt_nonneg (2 * (1 - u ^ 2))]
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have h_id : (a - b) * (a + b) = 2 * u ^ 2 := by
    calc (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      _ = 2 - 2 * (1 - u ^ 2) := by rw [ha_sq, hb_sq]
      _ = 2 * u ^ 2 := by ring
  have hdiff : 1 / b - 1 / a = 2 * u ^ 2 / (a * b * (a + b)) := by
    have hab_ne : a + b ≠ 0 := by linarith
    have hab_eq : a - b = 2 * u ^ 2 / (a + b) := (eq_div_iff hab_ne).mpr h_id
    calc 1 / b - 1 / a = (a - b) / (a * b) := by field_simp [ha_pos.ne', hb_pos.ne']
      _ = (2 * u ^ 2 / (a + b)) / (a * b) := by rw [hab_eq]
      _ = 2 * u ^ 2 / (a * b * (a + b)) := by rw [div_div, mul_comm (a + b) (a * b)]
  rw [hdiff]
  refine ⟨by positivity, ?_⟩
  have hden : 2 ≤ a * b * (a + b) := by nlinarith
  calc 2 * u ^ 2 / (a * b * (a + b)) ≤ 2 * u ^ 2 / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = u ^ 2 := by ring

private lemma one_div_sqrt_two_eq : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [div_eq_div_iff hpos.ne' two_ne_zero, one_mul, ← sq, Real.sq_sqrt two_pos.le]

private lemma arcsin_inv_sqrt_two : Real.arcsin (1 / Real.sqrt 2) = Real.pi / 4 := by
  rw [one_div_sqrt_two_eq, ← Real.sin_pi_div_four]
  exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma arcsin_inv_sqrt_two_mul_one_sub_sq_bound {u : ℝ} (hu : u ^ 2 ≤ 1 / 4) :
    0 ≤ Real.arcsin (1 / Real.sqrt (2 * (1 - u ^ 2))) - Real.pi / 4 ∧
      Real.arcsin (1 / Real.sqrt (2 * (1 - u ^ 2))) - Real.pi / 4 ≤ Real.pi * u ^ 2 := by
  set a : ℝ := 1 / Real.sqrt (2 * (1 - u ^ 2))
  set b : ℝ := 1 / Real.sqrt 2
  set y : ℝ := Real.arcsin a
  have hbound := one_div_sqrt_two_mul_one_sub_sq_bound hu
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have ha_ge_b : b ≤ a := by linarith [hbound.1]
  have ha_le_sin : a ≤ Real.sin (Real.pi / 3) := by
    rw [Real.sin_pi_div_three]
    have h1u : 3 / 2 ≤ 2 * (1 - u ^ 2) := by linarith
    have ha_sq : a ^ 2 = 1 / (2 * (1 - u ^ 2)) := by
      dsimp [a]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    have hr_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq_le : a ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
      rw [ha_sq, hr_sq, div_le_iff₀ (by linarith)]
      linarith
    have ha_nn : 0 ≤ a := by dsimp [a]; positivity
    have hr_nn : 0 ≤ Real.sqrt 3 / 2 := by positivity
    nlinarith [sq_nonneg (a - Real.sqrt 3 / 2)]
  have ha_le_one : a ≤ 1 := ha_le_sin.trans (Real.sin_le_one _)
  have ha_ge_neg_one : -1 ≤ a := by linarith [ha_ge_b, hb_pos]
  have hy_ge : Real.pi / 4 ≤ y := by
    rw [← arcsin_inv_sqrt_two]
    exact Real.arcsin_le_arcsin ha_ge_b
  have hy_le : y ≤ Real.pi / 3 := by
    have hpi3 := Real.arcsin_sin (x := Real.pi / 3) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
    calc y = Real.arcsin a := rfl
      _ ≤ Real.arcsin (Real.sin (Real.pi / 3)) := Real.arcsin_le_arcsin ha_le_sin
      _ = Real.pi / 3 := hpi3
  refine ⟨sub_nonneg.mpr hy_ge, ?_⟩
  have hsin_diff : a - b =
      2 * Real.sin ((y - Real.pi / 4) / 2) * Real.cos ((y + Real.pi / 4) / 2) := by
    have hsy : Real.sin y = a := Real.sin_arcsin ha_ge_neg_one ha_le_one
    have hsb : Real.sin (Real.pi / 4) = b := by
      rw [Real.sin_pi_div_four, ← one_div_sqrt_two_eq]
    rw [← hsy, ← hsb, Real.sin_sub_sin]
  have hsin_lo : (y - Real.pi / 4) / Real.pi ≤ Real.sin ((y - Real.pi / 4) / 2) := by
    have hmul := Real.mul_le_sin (x := (y - Real.pi / 4) / 2)
      (by linarith) (by linarith [Real.pi_pos])
    linarith [show 2 / Real.pi * ((y - Real.pi / 4) / 2) = (y - Real.pi / 4) / Real.pi by
      field_simp [Real.pi_ne_zero]]
  have hcos_lo : (1 : ℝ) / 2 ≤ Real.cos ((y + Real.pi / 4) / 2) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith)
  have hdiff_ge : (y - Real.pi / 4) / Real.pi ≤ a - b := by
    rw [hsin_diff]
    have hsin_nn : 0 ≤ (y - Real.pi / 4) / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
    nlinarith
  have hpi_le : y - Real.pi / 4 ≤ Real.pi * (a - b) := by
    linarith [(div_le_iff₀ Real.pi_pos).mp hdiff_ge]
  exact hpi_le.trans (mul_le_mul_of_nonneg_left hbound.2 Real.pi_pos.le)

private lemma tendsto_thetaStd_sub_linear (x : ℤ) :
    Filter.Tendsto (fun t : ℕ ↦ thetaStd (x : ℝ) (t : ℝ) - Real.pi / 4 * ((t : ℝ) + 1))
      Filter.atTop (nhds 0) := by
  have hdiv0 : Filter.Tendsto (fun t : ℕ ↦ (x : ℝ) / (t : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hterm2 : Filter.Tendsto
      (fun t : ℕ ↦ (x : ℝ) *
        Real.arcsin (((x : ℝ) / (t : ℝ)) / Real.sqrt (1 - ((x : ℝ) / (t : ℝ)) ^ 2)))
      Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto (fun t : ℕ ↦ Real.sqrt (1 - ((x : ℝ) / (t : ℝ)) ^ 2))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun t : ℕ ↦ 1 - ((x : ℝ) / (t : ℝ)) ^ 2) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub (hdiv0.pow 2)
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1
    have hquot : Filter.Tendsto
        (fun t : ℕ ↦ ((x : ℝ) / (t : ℝ)) / Real.sqrt (1 - ((x : ℝ) / (t : ℝ)) ^ 2))
        Filter.atTop (nhds 0) := by
      simpa [Pi.div_def] using hdiv0.div hden one_ne_zero
    have harc : Filter.Tendsto
        (fun t : ℕ ↦ Real.arcsin (((x : ℝ) / (t : ℝ)) / Real.sqrt (1 - ((x : ℝ) / (t : ℝ)) ^ 2)))
        Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, Real.arcsin_zero] using
        (Real.continuous_arcsin.tendsto 0).comp hquot
    simpa using tendsto_const_nhds.mul harc
  have hsq_le : ∀ {t : ℕ}, 2 * x.natAbs + 1 ≤ t → ((x : ℝ) / (t : ℝ)) ^ 2 ≤ 1 / 4 := by
    intro t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx_le : |(x : ℝ)| ≤ (x.natAbs : ℝ) := by simp
    have h2x : 2 * |(x : ℝ)| ≤ (t : ℝ) := by
      have ht_r : (2 * x.natAbs + 1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    have habs : |(x : ℝ) / (t : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos]
      linarith
    rw [← sq_abs]
    nlinarith [abs_nonneg ((x : ℝ) / (t : ℝ))]
  have hterm1 : Filter.Tendsto
      (fun t : ℕ ↦ (t : ℝ) *
        (Real.arcsin (1 / Real.sqrt (2 * (1 - ((x : ℝ) / (t : ℝ)) ^ 2))) - Real.pi / 4))
      Filter.atTop (nhds 0) := by
    have hhi : Filter.Tendsto (fun t : ℕ ↦ Real.pi * (x : ℝ) ^ 2 / (t : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (2 * x.natAbs + 1)] with t ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      exact mul_nonneg ht_pos.le (arcsin_inv_sqrt_two_mul_one_sub_sq_bound (hsq_le ht)).1
    · filter_upwards [Filter.eventually_ge_atTop (2 * x.natAbs + 1)] with t ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb := (arcsin_inv_sqrt_two_mul_one_sub_sq_bound (hsq_le ht)).2
      calc (t : ℝ) * (Real.arcsin (1 / Real.sqrt (2 * (1 - ((x : ℝ) / (t : ℝ)) ^ 2))) -
              Real.pi / 4)
          ≤ (t : ℝ) * (Real.pi * ((x : ℝ) / (t : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hb ht_pos.le
        _ = Real.pi * (x : ℝ) ^ 2 / (t : ℝ) := by field_simp [ht_pos.ne']
  have hsub : Filter.Tendsto
      (fun t : ℕ ↦ (t : ℝ) *
          (Real.arcsin (1 / Real.sqrt (2 * (1 - ((x : ℝ) / (t : ℝ)) ^ 2))) - Real.pi / 4) -
        (x : ℝ) *
          Real.arcsin (((x : ℝ) / (t : ℝ)) / Real.sqrt (1 - ((x : ℝ) / (t : ℝ)) ^ 2)))
      Filter.atTop (nhds 0) := by
    simpa using hterm1.sub hterm2
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change _ = theta (x : ℝ) (t : ℝ) 1 1 - Real.pi / 4 * ((t : ℝ) + 1)
  rw [theta_def]
  simp only [div_one, mul_one, one_mul, one_pow]
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  have hring : (t : ℝ) * ((x : ℝ) / (t : ℝ)) = (x : ℝ) := mul_div_cancel₀ _ ht_ne
  rw [h11, mul_sub]
  conv_rhs => rw [mul_sub, ← mul_assoc, hring]
  ring

private lemma sin_pi_div_four_mul_succ_eq (t : ℕ) :
    Real.sin (Real.pi / 4 * ((t : ℝ) + 1)) =
      (-1 : ℝ) ^ (t / 4) * Real.sin (Real.pi / 4 * (((t % 4 : ℕ) : ℝ) + 1)) := by
  have hsplit : (t : ℝ) = 4 * ((t / 4 : ℕ) : ℝ) + ((t % 4 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod t 4).symm
  have hang : Real.pi / 4 * ((t : ℝ) + 1) =
      Real.pi / 4 * (((t % 4 : ℕ) : ℝ) + 1) + ((t / 4 : ℕ) : ℝ) * Real.pi := by
    rw [hsplit]
    ring
  rw [hang, Real.sin_add_nat_mul_pi]

private lemma half_lt_sin_pi_div_four_mul_succ_mod_four {t : ℕ} (ht : t % 4 ≠ 3) :
    (1 : ℝ) / 2 < Real.sin (Real.pi / 4 * (((t % 4 : ℕ) : ℝ) + 1)) := by
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt two_pos.le, Real.sqrt_nonneg 2]
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2) with h | h | h <;> rw [h]
  · simp only [Nat.cast_zero, zero_add, mul_one, Real.sin_pi_div_four]
    linarith
  · simp only [Nat.cast_one]
    rw [show Real.pi / 4 * (1 + 1) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  · simp only [Nat.cast_ofNat]
    rw [show Real.pi / 4 * (2 + 1) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
    linarith

private lemma sign_neg_one_pow_mul_of_pos_local (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Real.sign ((-1 : ℝ) ^ n * r) = (-1 : ℝ) ^ n := by
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have h1 : (-1 : ℝ) ^ (q + q) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [h1, one_mul, Real.sign_of_pos hr]
  · have h1 : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [h1, neg_one_mul, Real.sign_neg, Real.sign_of_pos hr]

/-! ### Section 4, Theorem 4 & Corollary 1: Sign alternation and nonvanishing in the middle -/

/-- **Theorem 4** (`\label{oscillation-middle-theorem}`, `main.tex:289-295`): for each fixed
nonzero integer `x ≠ 0`, for all sufficiently large `t : ℕ` with `Odd (x + t)`,
`Real.sign (ã_1(x, t)) = (-1) ^ (t / 4)`. -/
theorem tildeA1Std_sign_middle {x : ℤ} (hx : x ≠ 0) :
    ∀ᶠ t : ℕ in Filter.atTop,
      Odd (x + (t : ℤ)) → Real.sign (tildeA1Std (x : ℝ) (t : ℝ)) = (-1 : ℝ) ^ (t / 4) := by
  obtain ⟨C₀, hC₀, C, hC, hasymp⟩ := asymptotic_a1_proposition_eps1 (by norm_num : (0 : ℝ) < 1 / 4)
  have htheta : ∀ᶠ t : ℕ in Filter.atTop,
      |thetaStd (x : ℝ) (t : ℝ) - Real.pi / 4 * ((t : ℝ) + 1)| < 1 / 4 := by
    have hb := (tendsto_thetaStd_sub_linear x).eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [hb] with t ht
    simpa [Real.dist_eq] using ht
  have hmod3 : ∀ᶠ t : ℕ in Filter.atTop,
      Odd (x + (t : ℤ)) → t % 4 = 3 →
        Real.sign (tildeA1Std (x : ℝ) (t : ℝ)) = (-1 : ℝ) ^ (t / 4) := by
    by_cases heven : Even x
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tildeA1Std_sign_four_mul_add_three heven hx)
      refine Filter.eventually_atTop.mpr ⟨4 * N + 3, fun t ht _ h3 ↦ ?_⟩
      have hn : N ≤ t / 4 := by omega
      have hteq : t = 4 * (t / 4) + 3 := by omega
      nth_rw 1 [hteq]
      exact hN (t / 4) hn
    · refine Filter.Eventually.of_forall fun t hodd h3 ↦ ?_
      exfalso
      rcases hodd with ⟨q, hq⟩
      exact heven ⟨q - 2 * (t / 4 : ℤ) - 1, by omega⟩
  have hsqrt_pi_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [htheta, hmod3, Filter.eventually_ge_atTop 1,
    Filter.eventually_gt_atTop (Nat.ceil (max (4 * |(x : ℝ)|)
      (max C₀ (4 * C / Real.sqrt (2 / Real.pi)))))] with t hth h3 ht1 ht_big hodd
  by_cases hmod : t % 4 = 3
  · exact h3 hodd hmod
  · have hmax_lt : max (4 * |(x : ℝ)|) (max C₀ (4 * C / Real.sqrt (2 / Real.pi))) < (t : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr ht_big)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have ht_4x : 4 * |(x : ℝ)| < (t : ℝ) := lt_of_le_of_lt (le_max_left _ _) hmax_lt
    have ht_C₀ : C₀ < (t : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hmax_lt
    have ht_C : 4 * C / Real.sqrt (2 / Real.pi) < (t : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hmax_lt
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hv_bound : |(x : ℝ)| / (t : ℝ) < 1 / Real.sqrt (1 + (1 : ℝ) ^ 2) - 1 / 4 := by
      have h12 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
      have h23 : 2 / 3 < 1 / Real.sqrt 2 :=
        (lt_div_iff₀ (Real.sqrt_pos.mpr two_pos)).mpr (by linarith)
      have hxt : |(x : ℝ)| / (t : ℝ) < 1 / 4 := (div_lt_iff₀ ht_pos).mpr (by linarith)
      rw [h12]
      linarith
    have hC₀_div : C₀ / 1 < (t : ℝ) := by simpa using ht_C₀
    have ha := hasymp zero_lt_one le_rfl hodd hv_bound hC₀_div
    simp only [one_pow, mul_one, show (1 : ℝ) + 1 = 2 by norm_num] at ha
    rw [Real.one_rpow, one_mul] at ha
    have hsin_diff : |Real.sin (thetaStd (x : ℝ) (t : ℝ)) -
        Real.sin (Real.pi / 4 * ((t : ℝ) + 1))| < 1 / 4 :=
      lt_of_le_of_lt (Real.abs_sin_sub_sin_le _ _) hth
    have hsin_prod : (1 : ℝ) / 4 <
        (-1 : ℝ) ^ (t / 4) * Real.sin (thetaStd (x : ℝ) (t : ℝ)) := by
      rw [sin_pi_div_four_mul_succ_eq] at hsin_diff
      set s : ℝ := (-1 : ℝ) ^ (t / 4)
      have hs_sq : s * s = 1 := by
        dsimp [s]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hs_abs : |s| = 1 := by simp [s]
      have hmul_abs : |s * Real.sin (thetaStd (x : ℝ) (t : ℝ)) -
          Real.sin (Real.pi / 4 * (((t % 4 : ℕ) : ℝ) + 1))| < 1 / 4 := by
        have heq : s * Real.sin (thetaStd (x : ℝ) (t : ℝ)) -
            Real.sin (Real.pi / 4 * (((t % 4 : ℕ) : ℝ) + 1)) =
            s * (Real.sin (thetaStd (x : ℝ) (t : ℝ)) -
              s * Real.sin (Real.pi / 4 * (((t % 4 : ℕ) : ℝ) + 1))) := by
          calc s * Real.sin (thetaStd (x : ℝ) (t : ℝ)) -
                Real.sin (Real.pi / 4 * (((t % 4 : ℕ) : ℝ) + 1))
              = s * Real.sin (thetaStd (x : ℝ) (t : ℝ)) -
                  (s * s) * Real.sin (Real.pi / 4 * (((t % 4 : ℕ) : ℝ) + 1)) := by
                rw [hs_sq, one_mul]
            _ = _ := by ring
        rw [heq, abs_mul, hs_abs, one_mul]
        exact hsin_diff
      linarith [abs_lt.mp hmul_abs, half_lt_sin_pi_div_four_mul_succ_mod_four hmod]
    have hdiff_pos : 0 < (t : ℝ) ^ 2 - 2 * (x : ℝ) ^ 2 := by
      have hx_sq : 16 * (x : ℝ) ^ 2 < (t : ℝ) ^ 2 := by
        have h1 : (4 * |(x : ℝ)|) ^ 2 < (t : ℝ) ^ 2 := by nlinarith [abs_nonneg (x : ℝ)]
        rw [mul_pow, sq_abs] at h1
        linarith
      nlinarith [sq_nonneg (x : ℝ)]
    have hrpow_ge :
        (t : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((t : ℝ) ^ 2 - 2 * (x : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) := by
      have ht_sq_rpow : ((t : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) = (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (t : ℝ) 2, ← Real.rpow_mul ht_pos.le]
        congr 1
        norm_num
      rw [← ht_sq_rpow]
      exact Real.rpow_le_rpow_of_nonpos hdiff_pos (by nlinarith [sq_nonneg (x : ℝ)]) (by norm_num)
    have hlead_ge : Real.sqrt (2 / Real.pi) / 4 * (t : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (-1 : ℝ) ^ (t / 4) *
          (Real.sqrt (2 / Real.pi) * ((t : ℝ) ^ 2 - 2 * (x : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) *
            Real.sin (theta (x : ℝ) (t : ℝ) 1 1)) := by
      have hpow_pos : 0 < ((t : ℝ) ^ 2 - 2 * (x : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_pos_of_pos hdiff_pos _
      have h1 : Real.sqrt (2 / Real.pi) * (t : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 4) ≤
          Real.sqrt (2 / Real.pi) * ((t : ℝ) ^ 2 - 2 * (x : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) *
            ((-1 : ℝ) ^ (t / 4) * Real.sin (thetaStd (x : ℝ) (t : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrpow_ge hsqrt_pi_pos.le) hsin_prod.le
          (by norm_num) (by positivity)
      calc Real.sqrt (2 / Real.pi) / 4 * (t : ℝ) ^ (-(1 / 2 : ℝ))
          = Real.sqrt (2 / Real.pi) * (t : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 4) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    have ha_mul : |(-1 : ℝ) ^ (t / 4) * tildeA1Std (x : ℝ) (t : ℝ) -
        (-1 : ℝ) ^ (t / 4) *
          (Real.sqrt (2 / Real.pi) * ((t : ℝ) ^ 2 - 2 * (x : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) *
            Real.sin (theta (x : ℝ) (t : ℝ) 1 1))| ≤ C / (t : ℝ) ^ (3 / 2 : ℝ) := by
      have habs_s : |(-1 : ℝ) ^ (t / 4)| = 1 := by simp
      rw [← mul_sub, abs_mul, habs_s, one_mul]
      exact ha
    have hmain_gt : C / (t : ℝ) ^ (3 / 2 : ℝ) <
        Real.sqrt (2 / Real.pi) / 4 * (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have ht32_pos : 0 < (t : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ht_pos _
      have hpow_rel : (t : ℝ) ^ (-(1 / 2 : ℝ)) = (t : ℝ) / (t : ℝ) ^ (3 / 2 : ℝ) := by
        rw [eq_div_iff ht32_pos.ne', ← Real.rpow_add ht_pos]
        norm_num [Real.rpow_one]
      rw [hpow_rel]
      have hnum : C < Real.sqrt (2 / Real.pi) / 4 * (t : ℝ) := by
        have hmul := (div_lt_iff₀ hsqrt_pi_pos).mp ht_C
        linarith
      calc C / (t : ℝ) ^ (3 / 2 : ℝ)
          < (Real.sqrt (2 / Real.pi) / 4 * (t : ℝ)) / (t : ℝ) ^ (3 / 2 : ℝ) :=
            div_lt_div_of_pos_right hnum ht32_pos
        _ = Real.sqrt (2 / Real.pi) / 4 * ((t : ℝ) / (t : ℝ) ^ (3 / 2 : ℝ)) := by ring
    have hprod_pos : 0 < (-1 : ℝ) ^ (t / 4) * tildeA1Std (x : ℝ) (t : ℝ) := by
      linarith [(abs_le.mp ha_mul).1]
    have hfactor : tildeA1Std (x : ℝ) (t : ℝ) =
        (-1 : ℝ) ^ (t / 4) * ((-1 : ℝ) ^ (t / 4) * tildeA1Std (x : ℝ) (t : ℝ)) := by
      have hsq : (-1 : ℝ) ^ (t / 4) * (-1 : ℝ) ^ (t / 4) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [← mul_assoc, hsq, one_mul]
    rw [hfactor]
    exact sign_neg_one_pow_mul_of_pos_local (t / 4) hprod_pos

/-- Integer-time version of **Theorem 4**: for each fixed
nonzero integer `x ≠ 0`, for all sufficiently large integers `t : ℤ` with `Odd (x + t)`,
`Real.sign (tildeA1Std x t) = (-1) ^ (t / 4)`. -/
theorem tildeA1Std_sign_middle_int {x : ℤ} (hx : x ≠ 0) :
    ∀ᶠ t : ℤ in Filter.atTop,
      Odd (x + t) → Real.sign (tildeA1Std (x : ℝ) (t : ℝ)) = (-1 : ℝ) ^ (t / 4) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tildeA1Std_sign_middle hx)
  refine Filter.eventually_atTop.mpr ⟨(N : ℤ), fun t ht hodd ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ t)
  have hn : N ≤ n := by omega
  have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := rfl
  have hdiv : ((n : ℤ) / 4 : ℤ) = ((n / 4 : ℕ) : ℤ) := rfl
  rw [hcast, hdiv, zpow_natCast]
  exact hN n hn hodd

/-- **Corollary 1** (`\label{a1-nonzero-corollary}`, `main.tex:338-341`): for each fixed nonzero
integer `x ≠ 0`, for all sufficiently large `t : ℕ` with `Odd (x + t)`, `ã_1(x, t) ≠ 0`. -/
theorem tildeA1Std_ne_zero_eventually {x : ℤ} (hx : x ≠ 0) :
    ∀ᶠ t : ℕ in Filter.atTop, Odd (x + (t : ℤ)) → tildeA1Std (x : ℝ) (t : ℝ) ≠ 0 := by
  filter_upwards [tildeA1Std_sign_middle hx] with t ht hodd hzero
  have hsign := ht hodd
  rw [hzero, Real.sign_zero] at hsign
  have hne : (-1 : ℝ) ^ (t / 4) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact hne hsign.symm

/-- Integer-time version of **Corollary 1**: for each fixed
nonzero integer `x ≠ 0`, for all sufficiently large `t : ℤ` with `Odd (x + t)`, `ã_1(x, t) ≠ 0`. -/
theorem tildeA1Std_ne_zero_eventually_int {x : ℤ} (hx : x ≠ 0) :
    ∀ᶠ t : ℤ in Filter.atTop, Odd (x + t) → tildeA1Std (x : ℝ) (t : ℝ) ≠ 0 := by
  filter_upwards [tildeA1Std_sign_middle_int hx] with t ht hodd hzero
  have hsign := ht hodd
  rw [hzero, Real.sign_zero] at hsign
  have hne : (-1 : ℝ) ^ (t / 4) ≠ 0 := zpow_ne_zero _ (by norm_num)
  exact hne hsign.symm

/-! ### Section 1, Theorem 2: Young diagrams of size `w × (w + d)` for large `w` -/

private lemma real_pos_iff_sign_eq_one_local {r : ℝ} : 0 < r ↔ Real.sign r = 1 := by
  refine ⟨Real.sign_of_pos, fun h ↦ ?_⟩
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [Real.sign_of_neg hn] at h; norm_num at h
  · rw [Real.sign_zero] at h; norm_num at h
  · exact hp

private lemma neg_one_pow_eq_one_iff_mod_eight {t : ℕ} :
    (-1 : ℝ) ^ (t / 4) = 1 ↔ t % 8 < 4 := by
  rcases Nat.even_or_odd (t / 4) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h1 : (-1 : ℝ) ^ (t / 4) = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
    rw [h1]
    exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  · have h1 : (-1 : ℝ) ^ (t / 4) = -1 := by rw [hk, pow_add, pow_mul]; norm_num
    rw [h1]
    exact ⟨fun h ↦ by norm_num at h, fun h ↦ by omega⟩

/-- **Theorem 2** (`\label{young-middle-theorem}`, `main.tex:71-74`, explicit height `h = w + d`
form with `d ≠ 0`): for every nonzero integer `d`, there exists `w₀ : ℕ` such that for all
`w, h : ℕ` with `w₀ < w` and `(h : ℤ) = (w : ℤ) + d`, `oddStepCount w h > evenStepCount w h`
holds if and only if `(2 * w + d) % 8 ∈ {1, 2, 3, 4}`. -/
theorem oddStepCount_gt_evenStepCount_middle_height_iff {d : ℤ} (hd : d ≠ 0) :
    ∃ w₀ : ℕ, ∀ {w h : ℕ}, w₀ < w → (h : ℤ) = (w : ℤ) + d →
      (oddStepCount w h > evenStepCount w h ↔
        (2 * (w : ℤ) + d) % 8 ∈ ({1, 2, 3, 4} : Finset ℤ)) := by
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (tildeA1Std_sign_middle hd)
  refine ⟨T₀ + d.natAbs + 1, fun {w h} hw hh ↦ ?_⟩
  have hw1 : 1 ≤ w := by omega
  have hh1 : 1 ≤ h := by omega
  let t : ℕ := h + w - 1
  have ht_ge : T₀ ≤ t := by dsimp [t]; omega
  have hodd : Odd (d + (t : ℤ)) := ⟨(w : ℤ) + d - 1, by dsimp [t]; omega⟩
  have hsign := hT₀ t ht_ge hodd
  have hdx : (h : ℤ) - (w : ℤ) = d := by omega
  have hdx_r : ((h : ℤ) : ℝ) - ((w : ℤ) : ℝ) = (d : ℝ) := by exact_mod_cast hdx
  have hiff := oddStepCount_gt_evenStepCount_iff_tildeA1_pos hw1 hh1
  change _ ↔ 0 < tildeA1Std _ _ at hiff
  rw [hiff, hdx_r]
  change 0 < tildeA1Std (d : ℝ) (t : ℝ) ↔ _
  rw [real_pos_iff_sign_eq_one_local, hsign, neg_one_pow_eq_one_iff_mod_eight]
  have ht_z : (t : ℤ) = 2 * (w : ℤ) + d - 1 := by dsimp [t]; omega
  have hmod_iff : t % 8 < 4 ↔ (2 * (w : ℤ) + d) % 8 ∈ ({1, 2, 3, 4} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact hmod_iff

/-- **Theorem 2** (`\label{young-middle-theorem}`, `main.tex:71-74`, with `d ≠ 0`): for every
nonzero integer `d`, there exists `w₀ : ℕ` such that for all `w > w₀`,
`oddStepCount w (w + d).toNat > evenStepCount w (w + d).toNat` holds if and only if
`(2 * w + d) % 8 ∈ {1, 2, 3, 4}`. -/
theorem oddStepCount_gt_evenStepCount_middle_iff {d : ℤ} (hd : d ≠ 0) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ < w →
      (oddStepCount w ((w : ℤ) + d).toNat > evenStepCount w ((w : ℤ) + d).toNat ↔
        (2 * (w : ℤ) + d) % 8 ∈ ({1, 2, 3, 4} : Finset ℤ)) := by
  obtain ⟨w₀, hw₀⟩ := oddStepCount_gt_evenStepCount_middle_height_iff hd
  refine ⟨max w₀ d.natAbs, fun w hw ↦ ?_⟩
  have hw_lt : w₀ < w := lt_of_le_of_lt (le_max_left _ _) hw
  have hd_le : (d.natAbs : ℤ) ≤ (w : ℤ) := by exact_mod_cast (le_max_right w₀ d.natAbs).trans hw.le
  have hh : ((((w : ℤ) + d).toNat : ℕ) : ℤ) = (w : ℤ) + d := Int.toNat_of_nonneg (by omega)
  exact hw₀ hw_lt hh

/-- Canonical `YoungDiagram` outer-corner version of
`oddStepCount_gt_evenStepCount_middle_height_iff` for explicit height `(h : ℤ) = (w : ℤ) + d`
(`d ≠ 0`). -/
theorem card_oddCornerYoungDiagrams_gt_even_middle_height_iff {d : ℤ} (hd : d ≠ 0) :
    ∃ w₀ : ℕ, ∀ {w h : ℕ}, w₀ < w → (h : ℤ) = (w : ℤ) + d →
      ((oddCornerYoungDiagrams w h).card > (evenCornerYoungDiagrams w h).card ↔
        (2 * (w : ℤ) + d) % 8 ∈ ({1, 2, 3, 4} : Finset ℤ)) := by
  obtain ⟨w₀, hw₀⟩ := oddStepCount_gt_evenStepCount_middle_height_iff hd
  refine ⟨max w₀ d.natAbs + 1, fun {w h} hw hh ↦ ?_⟩
  have hw_lt : w₀ < w := by omega
  have hw1 : 1 ≤ w := by omega
  have hh1 : 1 ≤ h := by omega
  rw [← oddStepCount_eq_card_oddCornerYoungDiagrams hw1 hh1,
    ← evenStepCount_eq_card_evenCornerYoungDiagrams hw1 hh1]
  exact hw₀ hw_lt hh

/-- Canonical `YoungDiagram` outer-corner version of `oddStepCount_gt_evenStepCount_middle_iff`
(`d ≠ 0`). -/
theorem card_oddCornerYoungDiagrams_gt_even_middle_iff {d : ℤ} (hd : d ≠ 0) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ < w →
      ((oddCornerYoungDiagrams w ((w : ℤ) + d).toNat).card >
          (evenCornerYoungDiagrams w ((w : ℤ) + d).toNat).card ↔
        (2 * (w : ℤ) + d) % 8 ∈ ({1, 2, 3, 4} : Finset ℤ)) := by
  obtain ⟨w₀, hw₀⟩ := card_oddCornerYoungDiagrams_gt_even_middle_height_iff hd
  refine ⟨max w₀ d.natAbs, fun w hw ↦ ?_⟩
  have hw_lt : w₀ < w := lt_of_le_of_lt (le_max_left _ _) hw
  have hd_le : (d.natAbs : ℤ) ≤ (w : ℤ) := by exact_mod_cast (le_max_right w₀ d.natAbs).trans hw.le
  have hh : ((((w : ℤ) + d).toNat : ℕ) : ℤ) = (w : ℤ) + d := Int.toNat_of_nonneg (by omega)
  exact hw₀ hw_lt hh

end Papers.arxiv_2210_07306
