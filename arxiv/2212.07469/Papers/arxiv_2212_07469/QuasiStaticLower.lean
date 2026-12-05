module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Sébastien Bubeck, Sinho
   Chewi, Yin Tat Lee, Felipe Suarez, Yi Zhang, "Learning threshold neurons via the "edge of
   stability"", arXiv:2212.07469 (v1), https://arxiv.org/abs/2212.07469v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2212_07469.Losses
public import Papers.arxiv_2212_07469.SingleNeuronBasic
public import Papers.arxiv_2212_07469.QuasiStatic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Single-Neuron Linear Network: Lower Quasi-Static Bound, Principle, and Bouncing-Phase Rates

Formalization under standard Lean axioms of `singleNeuron_quasi_static_lower`,
`singleNeuron_quasi_static`, `quasi_static_warmup_bound`, `bouncingPhaseScale`,
`bouncing_phase_upper_bound`, and `bouncing_phase_lower_bound` from `main_neurips.tex`,
`arXiv:2212.07469v1`, Section C.3.
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2212_07469

section Helpers

private lemma rpow_div_mul_cancel {x b : ℝ} (hx : 0 ≤ x) (hb : b ≠ 0) :
    (x ^ (1 / b)) ^ b = x := by rw [← Real.rpow_mul hx, one_div_mul_cancel hb, Real.rpow_one]
private lemma rpow_two_div_cancel {x b : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / b)) ^ 2 = x ^ (2 / b) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx]; congr 1; push_cast; ring
private lemma sq_le_mul_rpow {s C δ b : ℝ} (hδ : 0 ≤ δ) (h : |s| ≤ C * δ ^ (1 / b)) :
    s ^ 2 ≤ C ^ 2 * δ ^ (2 / b) := by
  have h1 := sq_abs s ▸ pow_le_pow_left₀ (abs_nonneg s) h 2
  rwa [mul_pow, rpow_two_div_cancel hδ] at h1
private lemma abs_rpow_b_le {s C δ b : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hb : 0 < b)
    (h : |s| ≤ C * δ ^ (1 / b)) : |s| ^ b ≤ C ^ b * δ := by
  have h1 := Real.rpow_le_rpow (abs_nonneg s) h hb.le
  rwa [Real.mul_rpow hC (Real.rpow_nonneg hδ _), rpow_div_mul_cancel hδ hb.ne'] at h1
private lemma pow_b_le_of_le_rpow {a x b : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hb : 0 < b)
    (h : a ≤ x ^ (1 / b)) : a ^ b ≤ x := by
  have h1 := Real.rpow_le_rpow ha h hb.le; rwa [rpow_div_mul_cancel hx hb.ne'] at h1
private lemma rpow_pow_comm {a p : ℝ} (ha : 0 ≤ a) (k : ℕ) : (a ^ p) ^ k = (a ^ k) ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast a k, ← Real.rpow_mul ha,
    ← Real.rpow_mul ha, mul_comm]
private lemma rpow_two_sub_eq {η p : ℝ} (hη : 0 < η) : η ^ (2 - p) = η ^ 2 * (1 / η ^ p) := by
  rw [← Real.rpow_two η, one_div, ← Real.rpow_neg hη.le, ← Real.rpow_add hη, sub_eq_add_neg]
private lemma sum_Ico_sub_eq (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (f t - f (t + 1)) = f a - f b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction n with | zero => simp | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a n), ih]; ring
private lemma sum_range_sub_eq (f : ℕ → ℝ) (t₀ n : ℕ) :
    ∑ j ∈ Finset.range n, (f (t₀ + j) - f (t₀ + j + 1)) = f t₀ - f (t₀ + n) := by
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]; ring
private lemma exists_dyadic_lt {a : ℝ} (ha : 0 < a) : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) < a :=
  let ⟨m, hm⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (1 / 2 : ℝ) < 1)
  ⟨m, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)).trans_lt hm⟩
private lemma find_dyadic_ge {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    a ≤ (1 / 2 : ℝ) ^ Nat.find (exists_dyadic_lt ha) := by
  rcases Nat.eq_zero_or_pos (Nat.find (exists_dyadic_lt ha)) with h0 | hk
  · rwa [h0, pow_zero]
  · exact le_of_not_gt fun hlt ↦ Nat.find_min (exists_dyadic_lt ha) (Nat.sub_lt hk zero_lt_one)
      (by rw [show Nat.find (exists_dyadic_lt ha) - 1 + 1 =
        Nat.find (exists_dyadic_lt ha) by omega]; exact hlt)
private lemma rpow_two_div_sub_one_eq (b : ℝ) (k : ℕ) :
    (1 / 2 : ℝ) ^ k / ((1 / 2 : ℝ) ^ k) ^ (2 / b) = ((2 : ℝ) ^ (2 / b - 1)) ^ k := by
  have h2 : (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [← Real.rpow_natCast (1 / 2 : ℝ), one_div, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two]
  rw [h2, ← Real.rpow_mul zero_le_two, ← Real.rpow_sub two_pos, ← Real.rpow_natCast _ k,
    ← Real.rpow_mul zero_le_two]; congr 1; ring
private lemma inv_mul_rpow_eq {a η b : ℝ} (ha : 0 < a) (hη : 0 < η) (hb0 : b ≠ 0)
    (hb1 : b - 1 ≠ 0) :
    (1 / (a * η ^ (b / (b - 1)))) ^ (2 / b - 1) = a ^ (1 - 2 / b) * η ^ (2 - b / (b - 1)) := by
  rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
    Real.mul_rpow ha.le (Real.rpow_nonneg hη.le _), ← Real.rpow_mul hη.le, one_div, mul_inv,
    ← Real.rpow_neg ha.le, ← Real.rpow_neg hη.le, neg_sub,
    show -(b / (b - 1) * (2 / b - 1)) = 2 - b / (b - 1) by field_simp [hb0, hb1]; ring]
private lemma exp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (x / 2) ≤ 1 + x := by
  have hbd := Real.exp_bound (abs_le.mpr ⟨by linarith, by linarith⟩ : |x / 2| ≤ 1) (n := 2)
    zero_lt_two
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hbd
  norm_num [Nat.factorial] at hbd; nlinarith only [(abs_le.mp hbd).2, hx0, hx1]
private lemma gdX_succ_eq_mul_secant {ℓ : ℝ → ℝ} (η x₀ y₀ : ℝ) (t : ℕ)
    (hxt : gdX ℓ η x₀ y₀ t ≠ 0) : gdX ℓ η x₀ y₀ (t + 1) = (1 - η * gdY ℓ η x₀ y₀ t ^ 2 *
      (deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) /
        (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t))) * gdX ℓ η x₀ y₀ t := by
  rw [gdX_succ, gdStepX_def]; field_simp [hxt]
private lemma abs_gdX_succ_ge_of_secant {ℓ : ℝ → ℝ} {η x₀ y₀ α : ℝ} {t : ℕ}
    (hxt : gdX ℓ η x₀ y₀ t ≠ 0) (hα : 1 + α ≤ η * gdY ℓ η x₀ y₀ t ^ 2 *
      (deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) / (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t))) :
    α * |gdX ℓ η x₀ y₀ t| ≤ |gdX ℓ η x₀ y₀ (t + 1)| := by
  rw [gdX_succ_eq_mul_secant (ℓ := ℓ) η x₀ y₀ t hxt, abs_mul]
  exact mul_le_mul_of_nonneg_right ((by linarith : α ≤ -(_)).trans (neg_le_abs _)) (abs_nonneg _)
private lemma gdY_succ_ge_of_sq_le {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) {η x₀ y₀ M2 : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hxy : |x₀| < y₀) {t : ℕ} (hδ_nn : 0 ≤ gdDelta ℓ η x₀ y₀ t)
    (hηs : η ^ 2 * (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ^ 2 ≤ M2) :
    (1 - M2 / 2) * gdY ℓ η x₀ y₀ t ≤ gdY ℓ η x₀ y₀ (t + 1) := by
  set x := gdX ℓ η x₀ y₀ t; set y := gdY ℓ η x₀ y₀ t; set s := x * y
  have hy := (gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy t).1
  have h1 := (le_abs_self (deriv ℓ s * s)).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (abs_deriv_le_abs_of_hasOriginRate hb s) (abs_nonneg s)))
  rw [← sq, sq_abs] at h1
  have h3 : η * (deriv ℓ s * x) ≤ η * (x ^ 2 * y) := mul_le_mul_of_nonneg_left
    (le_of_mul_le_mul_left (by rwa [show y * (deriv ℓ s * x) = deriv ℓ s * s by dsimp [s]; ring,
      show y * (x ^ 2 * y) = s ^ 2 by dsimp [s]; ring]) hy) hη₀.le
  have hηx2 : η * x ^ 2 ≤ M2 / 2 := by
    have hηy2 : 2 ≤ η * y ^ 2 := by have := gdDelta_def ℓ η x₀ y₀ t; linarith
    have hy0 : y ≠ 0 := hy.ne'
    rw [show η * x ^ 2 = (η ^ 2 * s ^ 2) / (η * y ^ 2) by
      dsimp [s]; field_simp [hη₀.ne', hy0]]
    exact (div_le_div_of_nonneg_right hηs (by linarith)).trans
      (div_le_div_of_nonneg_left ((by positivity : 0 ≤ η ^ 2 * s ^ 2).trans hηs) zero_lt_two hηy2)
  have := mul_le_mul_of_nonneg_right (by linarith : 1 - M2 / 2 ≤ 1 - η * x ^ 2) hy.le
  rw [gdY_succ, gdStepY_def]; linarith
private lemma gdDelta_sub_succ_ge {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) {η x₀ y₀ : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hxy : |x₀| < y₀) {t : ℕ} (hδ_nn : 0 ≤ gdDelta ℓ η x₀ y₀ t)
    (hηs : η ^ 2 * (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ^ 2 ≤ 1)
    (hr_lb : (1 / 2 : ℝ) ≤ deriv ℓ (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) /
      (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t)) :
    (1 / 2 : ℝ) * η ^ 2 * (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ^ 2 ≤
      gdDelta ℓ η x₀ y₀ t - gdDelta ℓ η x₀ y₀ (t + 1) := by
  set x := gdX ℓ η x₀ y₀ t; set y := gdY ℓ η x₀ y₀ t; set s := x * y
  have hy := (gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy t).1
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, div_zero] at hr_lb; linarith
  set r := deriv ℓ s / s
  have hηx2 : η * x ^ 2 ≤ 1 / 2 := by
    have hηy2 : η * y ^ 2 = 2 + gdDelta ℓ η x₀ y₀ t := by rw [gdDelta_def]; ring
    have hy0 : y ≠ 0 := hy.ne'
    rw [show η * x ^ 2 = (η ^ 2 * s ^ 2) / (η * y ^ 2) by
      dsimp [s]; field_simp [hη₀.ne', hy0], hηy2]
    exact (div_le_div_of_nonneg_right hηs (by linarith)).trans
      (div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith))
  have hmul : (1 / 2 : ℝ) ≤ r * (2 - r * (η * x ^ 2)) := by
    have hr1 := mul_le_mul (deriv_div_le_one_of_hasOriginRate hb s) hηx2
      (mul_nonneg hη₀.le (sq_nonneg x)) zero_le_one
    nlinarith only [hr_lb, (by dsimp [r]; linarith : 1 ≤ 2 - r * (η * x ^ 2))]
  rw [gdDelta_def, gdDelta_def, gdY_succ, gdStepY_def,
    show deriv ℓ s = r * s from (div_mul_cancel₀ _ hs0).symm]
  exact ((mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ η ^ 2 * s ^ 2)).trans_eq
    (by dsimp [s, x, y]; ring)).trans' (le_of_eq (by dsimp [s, x, y]; ring))
private lemma eta_sq_s_sq_le_of_K_le {b C K η δ s : ℝ} (hb1 : 1 < b) (hK : 0 < K) (hη₀ : 0 < η)
    (hKδ : K * η ^ (b / (b - 1)) ≤ δ) (hs : |s| ≤ C * δ ^ (1 / b)) :
    η ^ 2 * s ^ 2 ≤ C ^ 2 * K ^ (2 / b - 2) * δ ^ 2 := by
  have hb0 := one_pos.trans hb1; have hb_sub := sub_pos.mpr hb1
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hKδ
  have hη_sq : η ^ 2 ≤ K ^ (2 / b - 2) * δ ^ (2 - 2 / b) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hη₀.le _) ((le_div_iff₀' hK).mpr hKδ)
      (sub_nonneg.mpr ((div_le_iff₀ hb0).mpr (by linarith)) : (0 : ℝ) ≤ 2 - 2 / b)
    rwa [← Real.rpow_mul hη₀.le, show (b / (b - 1)) * (2 - 2 / b) = 2 by
        field_simp [hb0.ne', hb_sub.ne'], Real.rpow_two, Real.div_rpow hδ.le hK.le,
      div_eq_mul_inv, ← Real.rpow_neg hK.le, neg_sub, mul_comm] at h1
  exact (mul_le_mul hη_sq (sq_le_mul_rpow hδ.le hs) (sq_nonneg s) (by positivity)).trans_eq (by
    rw [show K ^ (2 / b - 2) * δ ^ (2 - 2 / b) * (C ^ 2 * δ ^ (2 / b)) =
      C ^ 2 * K ^ (2 / b - 2) * (δ ^ (2 - 2 / b) * δ ^ (2 / b)) by ring,
      ← Real.rpow_add hδ, sub_add_cancel, Real.rpow_two])
private lemma step_lower_growth {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b C_A3 M2 η x₀ y₀ : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) (hA3 : ∀ s ≠ 0, 1 - C_A3 * |s| ^ b ≤ deriv ℓ s / s)
    (hM2_le : M2 ≤ 2) (hη₀ : 0 < η) (hη₁ : η < 1) (hxy : |x₀| < y₀) {t : ℕ}
    (hs_ne : gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t ≠ 0) (hδ_pos : 0 < gdDelta ℓ η x₀ y₀ t)
    (hδ_half : gdDelta ℓ η x₀ y₀ t ≤ 1 / 2)
    (hηs : η ^ 2 * (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ^ 2 ≤ M2 * gdDelta ℓ η x₀ y₀ t)
    (hA3_s : C_A3 * |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ^ b ≤ (1 / 4 : ℝ) * gdDelta ℓ η x₀ y₀ t) :
    (1 + (3 / 8 : ℝ) * gdDelta ℓ η x₀ y₀ t) * (1 - (M2 / 2 : ℝ) * gdDelta ℓ η x₀ y₀ t) *
        |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ≤
      |gdX ℓ η x₀ y₀ (t + 1) * gdY ℓ η x₀ y₀ (t + 1)| := by
  set x := gdX ℓ η x₀ y₀ t; set y := gdY ℓ η x₀ y₀ t; set s := x * y; set δ := gdDelta ℓ η x₀ y₀ t
  have hy := (gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy t).1
  have hy' := (gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy (t + 1)).1
  have hy'_lb : (1 - M2 / 2 * δ) * y ≤ gdY ℓ η x₀ y₀ (t + 1) := by
    have h1 := gdY_succ_ge_of_sq_le hb hη₀ hη₁ hxy hδ_pos.le hηs; rwa [mul_div_right_comm] at h1
  have hηy2 : η * y ^ 2 = 2 + δ := by dsimp [δ, y]; rw [gdDelta_def]; ring
  have hδ_sq : δ ^ 2 ≤ (1 / 2 : ℝ) * δ := sq δ ▸ mul_le_mul_of_nonneg_right hδ_half hδ_pos.le
  have hmul := mul_le_mul_of_nonneg_left (by linarith [hA3 s hs_ne] :
    1 - (1 / 4 : ℝ) * δ ≤ deriv ℓ s / s) (by linarith : 0 ≤ 2 + δ)
  have hx'_lb := abs_gdX_succ_ge_of_secant (left_ne_zero_of_mul hs_ne) (by
    nlinarith only [hηy2, hmul, hδ_sq] : 1 + (1 + (3 / 8 : ℝ) * δ) ≤ η * y ^ 2 * (deriv ℓ s / s))
  have hfac_nn : 0 ≤ 1 - M2 / 2 * δ := by nlinarith only [hM2_le, hδ_half, hδ_pos]
  exact ((mul_le_mul hx'_lb hy'_lb (by positivity) (by positivity)).trans_eq
    (by rw [abs_mul, abs_of_pos hy'])).trans'
    (le_of_eq (by dsimp [s]; rw [abs_mul, abs_of_pos hy]; ring))
private lemma abs_prod_succ_le_two_mul {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) {η x₀ y₀ : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hxy : |x₀| < y₀) {u : ℕ} (hs_ne : gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u ≠ 0)
    (hδ_half : gdDelta ℓ η x₀ y₀ u ≤ 1 / 2) :
    |gdX ℓ η x₀ y₀ (u + 1) * gdY ℓ η x₀ y₀ (u + 1)| ≤
      2 * |gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u| := by
  set x := gdX ℓ η x₀ y₀ u; set y := gdY ℓ η x₀ y₀ u; set s := x * y
  have hy := gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy u
  have hy1 := (gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy (u + 1)).1
  have hηy2 : η * y ^ 2 = 2 + gdDelta ℓ η x₀ y₀ u := by dsimp [y]; rw [gdDelta_def]; ring
  have hfac : |1 - η * y ^ 2 * (deriv ℓ s / s)| ≤ 2 := by
    have h2a := mul_le_of_le_one_right (by positivity : 0 ≤ η * y ^ 2)
      (deriv_div_le_one_of_hasOriginRate hb s)
    have h2b := mul_nonneg (by positivity : 0 ≤ η * y ^ 2) (deriv_div_nonneg (ℓ := ℓ) s)
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos hy1, gdX_succ_eq_mul_secant (ℓ := ℓ) η x₀ y₀ u
    (left_ne_zero_of_mul hs_ne), abs_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hfac (abs_nonneg x)) hy.2.2.2.1
    (by positivity) (by positivity)).trans_eq (by dsimp [s]; rw [abs_mul, abs_of_pos hy.1]; ring)

end Helpers

section QuasiStaticLower

private lemma quasi_static_lower_step {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b C_A3 : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) (hC_A3 : 0 < C_A3)
    (hA3 : ∀ s ≠ 0, 1 - C_A3 * |s| ^ b ≤ deriv ℓ s / s)
    {C_ub K c δ_max η x₀ y₀ : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (hc_ub : (2 * c) ^ b ≤ 1 / (4 * C_A3))
    (hδ_half : δ_max ≤ 1 / 2) (hδ_A3 : C_A3 * C_ub ^ b * δ_max ≤ 1 / 8)
    (hδ_C2 : C_ub ^ 2 * δ_max ≤ 1 / 8) (hη₀ : 0 < η) (hη₁ : η < 1) (hxy : |x₀| < y₀) {t : ℕ}
    (hKδ_next : K * η ^ (b / (b - 1)) ≤ gdDelta ℓ η x₀ y₀ (t + 1))
    (hδ_max : gdDelta ℓ η x₀ y₀ t ≤ δ_max)
    (hs_ub : |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ≤ C_ub * gdDelta ℓ η x₀ y₀ t ^ (1 / b))
    (hs_lb : c * gdDelta ℓ η x₀ y₀ t ^ (1 / b) ≤ |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t|) :
    c * gdDelta ℓ η x₀ y₀ (t + 1) ^ (1 / b) ≤
      |gdX ℓ η x₀ y₀ (t + 1) * gdY ℓ η x₀ y₀ (t + 1)| := by
  have hb1 := (hasOriginRate_coe_iff.mp hb).1; have hb0 := one_pos.trans hb1
  set x := gdX ℓ η x₀ y₀ t; set y := gdY ℓ η x₀ y₀ t; set s := x * y
  set δ := gdDelta ℓ η x₀ y₀ t; set δ' := gdDelta ℓ η x₀ y₀ (t + 1)
  have hδ'_le := gdDelta_antitone (ℓ := ℓ) hη₀ hη₁ hxy (Nat.le_succ t)
  have hδ_pos : 0 < δ := (lt_of_lt_of_le (by positivity) hKδ_next).trans_le hδ'_le
  have hs_ne : s ≠ 0 := abs_pos.mp ((mul_pos hc (Real.rpow_pos_of_pos hδ_pos _)).trans_le hs_lb)
  have hC_ub : 0 < C_ub := by
    have := Real.rpow_pos_of_pos hδ_pos (1 / b); nlinarith only [hs_ub, abs_pos.mpr hs_ne, this]
  have hy := (gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy t).1
  have hy' := (gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy (t + 1)).1
  have hηs : η ^ 2 * s ^ 2 ≤ (1 / 8 : ℝ) * δ := by
    have hK2 : K ^ (2 / b - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK
      (sub_nonpos.mpr ((div_le_iff₀ hb0).mpr (by linarith)))
    have h1 := eta_sq_s_sq_le_of_K_le hb1 (by linarith) hη₀ (hKδ_next.trans hδ'_le) hs_ub
    have h2 : C_ub ^ 2 * K ^ (2 / b - 2) * δ ^ 2 ≤ C_ub ^ 2 * 1 * δ ^ 2 := by gcongr
    exact (h1.trans h2).trans (by nlinarith only [hδ_C2, hδ_max, hδ_pos, sq_nonneg C_ub])
  have hδ_pow : δ' ^ (1 / b) ≤ δ ^ (1 / b) := Real.rpow_le_rpow
    (lt_of_lt_of_le (by positivity) hKδ_next).le hδ'_le (div_nonneg zero_le_one hb0.le)
  by_cases hcase : |s| < 2 * c * δ ^ (1 / b)
  · have h2 : C_A3 * (2 * c) ^ b ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hc_ub hC_A3.le).trans_eq (by field_simp [hC_A3.ne'])
    have hm := mul_le_mul_of_nonneg_left (abs_rpow_b_le (by positivity) hδ_pos.le hb0 hcase.le)
      hC_A3.le
    have hgrow := step_lower_growth (M2 := 1 / 8) hb hA3 (by norm_num) hη₀ hη₁ hxy hs_ne hδ_pos
      (hδ_max.trans hδ_half) hηs (by nlinarith only [hm, h2, hδ_pos])
    have hδ_sq : δ ^ 2 ≤ (1 / 2 : ℝ) * δ :=
      sq δ ▸ mul_le_mul_of_nonneg_right (hδ_max.trans hδ_half) hδ_pos.le
    exact (mul_le_mul_of_nonneg_left hδ_pow hc.le).trans (hs_lb.trans ((le_mul_of_one_le_left
      (abs_nonneg s) (by nlinarith only [hδ_sq, hδ_pos])).trans hgrow))
  · push Not at hcase
    have hm := mul_le_mul_of_nonneg_left (abs_rpow_b_le hC_ub.le hδ_pos.le hb0 hs_ub) hC_A3.le
    have hm' := mul_le_mul_of_nonneg_left hδ_max (by positivity : 0 ≤ C_A3 * C_ub ^ b)
    have hA3_s : C_A3 * |s| ^ b ≤ 1 / 8 := by nlinarith only [hm, hm', hδ_A3]
    have hx'_lb := abs_gdX_succ_ge_of_secant (left_ne_zero_of_mul hs_ne) (by
      have hηy2 : η * y ^ 2 = 2 + δ := by dsimp [δ, y]; rw [gdDelta_def]; ring
      rw [hηy2]; nlinarith only [hδ_pos, hA3 s hs_ne, hA3_s] :
      1 + (3 / 4 : ℝ) ≤ η * y ^ 2 * (deriv ℓ s / s))
    have hy'_23 : (2 / 3 : ℝ) * y ≤ gdY ℓ η x₀ y₀ (t + 1) := by
      have h1 := gdY_succ_ge_of_sq_le hb hη₀ hη₁ hxy hδ_pos.le hηs
      exact (mul_le_mul_of_nonneg_right (by linarith [hδ_max.trans hδ_half] :
        (2 / 3 : ℝ) ≤ 1 - 1 / 8 * δ / 2) hy.le).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left hδ_pow hc.le).trans
      ((by linarith : c * δ ^ (1 / b) ≤ (1 / 2 : ℝ) * |s|).trans
        (((mul_le_mul hx'_lb hy'_23 (by positivity) (by positivity)).trans_eq
          (by rw [abs_mul, abs_of_pos hy'])).trans'
          (le_of_eq (by dsimp [s]; rw [abs_mul, abs_of_pos hy]; ring))))

private lemma quasi_static_core {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b C_A3 : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ))
    (hC_A3 : 0 < C_A3) (hA3 : ∀ s ≠ 0, 1 - C_A3 * |s| ^ b ≤ deriv ℓ s / s)
    {C_init : ℝ} (hC_init : 0 < C_init) :
    ∃ δ_max > 0, ∃ K > 0, ∃ C_ub > 0, ∃ η₀ ∈ Ioo (0 : ℝ) 1,
      ∀ {c : ℝ}, 0 < c → c ≤ (1 / (4 * C_A3)) ^ (1 / b) / 2 →
        ∀ {η x₀ y₀ : ℝ} {t₀ : ℕ}, 0 < η → η ≤ η₀ → |x₀| < y₀ →
          gdDelta ℓ η x₀ y₀ t₀ ≤ δ_max →
          c * gdDelta ℓ η x₀ y₀ t₀ ^ (1 / b) ≤ |gdX ℓ η x₀ y₀ t₀ * gdY ℓ η x₀ y₀ t₀| →
          |gdX ℓ η x₀ y₀ t₀ * gdY ℓ η x₀ y₀ t₀| ≤ C_init * gdDelta ℓ η x₀ y₀ t₀ ^ (1 / b) →
          ∀ t : ℕ, t₀ ≤ t → K * η ^ (b / (b - 1)) ≤ gdDelta ℓ η x₀ y₀ t →
            c * gdDelta ℓ η x₀ y₀ t ^ (1 / b) ≤ |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ∧
              |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ≤ C_ub * gdDelta ℓ η x₀ y₀ t ^ (1 / b) := by
  have hb0 := one_pos.trans (hasOriginRate_coe_iff.mp hb).1
  obtain ⟨C_qs, hC_qs, C', _, η_qs, hη_qs, δ_qs, hδ_qs, hupper⟩ :=
    quasi_static_upper_of_small_delta hb (Real.rpow_pos_of_pos hC_init b)
  set C_ub : ℝ := (2 * C_qs) ^ (1 / b); have hC_ub : 0 < C_ub := by positivity
  set K : ℝ := max C' 1
  set δ_max : ℝ := min δ_qs (min (1 / 2) (min (1 / (8 * C_A3 * C_ub ^ b)) (1 / (8 * C_ub ^ 2))))
  refine ⟨δ_max, lt_min hδ_qs (lt_min (by norm_num) (lt_min (by positivity) (by positivity))),
    K, by positivity, C_ub, hC_ub, η_qs, hη_qs, ?_⟩
  intro c hc hc_le η x₀ y₀ t₀ hη_pos hη_le hxy hδ₀_max hs₀_lb hs₀_ub t ht hKδ_t
  have hη_lt1 := hη_le.trans_lt hη_qs.2; have hanti := gdDelta_antitone (ℓ := ℓ) hη_pos hη_lt1 hxy
  have hδ₀_nn : 0 ≤ gdDelta ℓ η x₀ y₀ t₀ :=
    (by positivity : 0 ≤ K * η ^ (b / (b - 1))).trans (hKδ_t.trans (hanti ht))
  have hs₀_pow := (abs_rpow_b_le hC_init.le hδ₀_nn hb0 hs₀_ub).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity : 0 ≤ C' * η ^ (b / (b - 1)))) (by positivity))
  have hub_all : ∀ u : ℕ, t₀ ≤ u → K * η ^ (b / (b - 1)) ≤ gdDelta ℓ η x₀ y₀ u →
      |gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u| ≤ C_ub * gdDelta ℓ η x₀ y₀ u ^ (1 / b) :=
    fun u hu hKu ↦ by
      have hprev : u = t₀ ∨ 0 ≤ gdDelta ℓ η x₀ y₀ (u - 1) := (eq_or_lt_of_le hu).elim
        (Or.inl ·.symm) fun _ ↦ Or.inr
          ((by positivity : 0 ≤ K * η ^ (b / (b - 1))).trans (hKu.trans (hanti (by omega))))
      have hC'δ : C' * η ^ (b / (b - 1)) ≤ gdDelta ℓ η x₀ y₀ u :=
        (mul_le_mul_of_nonneg_right (le_max_left C' 1) (by positivity)).trans hKu
      have hbd' : |gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u| ^ b ≤ (2 * C_qs) * gdDelta ℓ η x₀ y₀ u :=
        (hupper hη_pos hη_le hxy hδ₀_nn (hδ₀_max.trans (min_le_left _ _)) hs₀_pow u hu hprev).trans
          ((mul_le_mul_of_nonneg_left (by linarith :
            gdDelta ℓ η x₀ y₀ u + C' * η ^ (b / (b - 1)) ≤ 2 * gdDelta ℓ η x₀ y₀ u)
            hC_qs.le).trans_eq (by ring))
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) b) hbd'
        (div_nonneg zero_le_one hb0.le)
      rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hb0.ne', Real.rpow_one,
        Real.mul_rpow (by positivity) ((by positivity : 0 ≤ K * η ^ (b / (b - 1))).trans hKu)]
        at h1
  have hc_ub : (2 * c) ^ b ≤ 1 / (4 * C_A3) :=
    pow_b_le_of_le_rpow (by positivity) (by positivity) hb0 (by linarith)
  have hδ_A3 : C_A3 * C_ub ^ b * δ_max ≤ 1 / 8 := (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    (by positivity)).trans_eq (by field_simp [hC_A3.ne', hC_ub.ne'])
  have hδ_C2 : C_ub ^ 2 * δ_max ≤ 1 / 8 := (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)).trans_eq
    (by field_simp [hC_ub.ne'])
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hlb_ind : ∀ m : ℕ, K * η ^ (b / (b - 1)) ≤ gdDelta ℓ η x₀ y₀ (t₀ + m) →
      c * gdDelta ℓ η x₀ y₀ (t₀ + m) ^ (1 / b) ≤
        |gdX ℓ η x₀ y₀ (t₀ + m) * gdY ℓ η x₀ y₀ (t₀ + m)| := fun m ↦ by
    induction m with
    | zero => intro _; rw [Nat.add_zero]; exact hs₀_lb
    | succ m ih =>
      intro hKm1; have hKm := hKm1.trans (hanti (by omega : t₀ + m ≤ t₀ + (m + 1)))
      rw [← Nat.add_assoc] at hKm1 ⊢
      exact quasi_static_lower_step hb hC_A3 hA3 (le_max_right _ _) hc hc_ub
        ((min_le_right _ _).trans (min_le_left _ _)) hδ_A3 hδ_C2 hη_pos hη_lt1 hxy hKm1
        ((hanti (Nat.le_add_right t₀ m)).trans hδ₀_max)
        (hub_all (t₀ + m) (Nat.le_add_right t₀ m) hKm) (ih hKm)
  exact ⟨hlb_ind k hKδ_t, hub_all (t₀ + k) ht hKδ_t⟩

/-- Lower quasi-static bound: under `(A1)`, `(A2)`, and `(A3)`,
given an initial upper constant `C_init > 0`, there exist `c₀, δ_max, K > 0` and `η₀ ∈ (0, 1)`
such that for any `c ∈ (0, c₀]`, if `δ_{t₀} ≤ δ_max` and `c δ_{t₀}^{1/β} ≤ |s_{t₀}| ≤ C_init
δ_{t₀}^{1/β}`, then `c δ_t^{1/β} ≤ |s_t|` for all `t ≥ t₀` with `δ_t ≥ K η^{β/(β-1)}`. -/
theorem singleNeuron_quasi_static_lower {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ))
    (hlow : HasLowerOriginRate ℓ b) {C_init : ℝ} (hC_init : 0 < C_init) :
    ∃ c₀ > 0, ∃ δ_max > 0, ∃ K > 0, ∃ η₀ ∈ Ioo (0 : ℝ) 1,
      ∀ {c : ℝ}, 0 < c → c ≤ c₀ →
        ∀ {η x₀ y₀ : ℝ} {t₀ : ℕ}, 0 < η → η ≤ η₀ → |x₀| < y₀ →
          gdDelta ℓ η x₀ y₀ t₀ ≤ δ_max →
          c * gdDelta ℓ η x₀ y₀ t₀ ^ (1 / b) ≤ |gdX ℓ η x₀ y₀ t₀ * gdY ℓ η x₀ y₀ t₀| →
          |gdX ℓ η x₀ y₀ t₀ * gdY ℓ η x₀ y₀ t₀| ≤ C_init * gdDelta ℓ η x₀ y₀ t₀ ^ (1 / b) →
          ∀ t : ℕ, t₀ ≤ t → K * η ^ (b / (b - 1)) ≤ gdDelta ℓ η x₀ y₀ t →
            c * gdDelta ℓ η x₀ y₀ t ^ (1 / b) ≤ |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| := by
  obtain ⟨_, C_A3, hC_A3, hA3⟩ := hasLowerOriginRate_iff.mp hlow
  obtain ⟨δ_max, hδ_max, K, hK, _, _, η₀, hη₀, hcore⟩ := quasi_static_core hb hC_A3 hA3 hC_init
  exact ⟨(1 / (4 * C_A3)) ^ (1 / b) / 2, half_pos (by positivity), δ_max, hδ_max, K, hK, η₀,
    hη₀, fun {c} hc hc_le {η x₀ y₀} {t₀} hη₀ hη₁ hxy hδ₀ hs_lb hs_ub t ht hKδ ↦
      (hcore hc hc_le hη₀ hη₁ hxy hδ₀ hs_lb hs_ub t ht hKδ).1⟩

/-- Full quasi-static principle: under `(A1)`, `(A2)`, and `(A3)`,
if `δ_{t₀} ≤ δ_max` and `c_init δ_{t₀}^{1/β} ≤ |x_{t₀} y_{t₀}| ≤ C_init δ_{t₀}^{1/β}`, then
`c δ_t^{1/β} ≤ |x_t y_t| ≤ C δ_t^{1/β}` holds for all `t ≥ t₀` with `δ_t ≥ K η^{β/(β-1)}`. -/
theorem singleNeuron_quasi_static {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ))
    (hlow : HasLowerOriginRate ℓ b) {c_init C_init : ℝ} (hc_init : 0 < c_init)
    (hC_init : c_init ≤ C_init) :
    ∃ δ_max > 0, ∃ K > 0, ∃ c > 0, ∃ C > 0, ∃ η₀ ∈ Ioo (0 : ℝ) 1,
      ∀ {η x₀ y₀ : ℝ} {t₀ : ℕ}, 0 < η → η ≤ η₀ → |x₀| < y₀ →
        gdDelta ℓ η x₀ y₀ t₀ ≤ δ_max →
        c_init * gdDelta ℓ η x₀ y₀ t₀ ^ (1 / b) ≤ |gdX ℓ η x₀ y₀ t₀ * gdY ℓ η x₀ y₀ t₀| →
        |gdX ℓ η x₀ y₀ t₀ * gdY ℓ η x₀ y₀ t₀| ≤ C_init * gdDelta ℓ η x₀ y₀ t₀ ^ (1 / b) →
        ∀ t : ℕ, t₀ ≤ t → K * η ^ (b / (b - 1)) ≤ gdDelta ℓ η x₀ y₀ t →
          c * gdDelta ℓ η x₀ y₀ t ^ (1 / b) ≤ |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ∧
            |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ≤ C * gdDelta ℓ η x₀ y₀ t ^ (1 / b) := by
  obtain ⟨_, C_A3, hC_A3, hA3⟩ := hasLowerOriginRate_iff.mp hlow
  obtain ⟨δ_max, hδ_max, K, hK, C_ub, hC_ub, η₀, hη₀, hcore⟩ :=
    quasi_static_core hb hC_A3 hA3 (lt_of_lt_of_le hc_init hC_init)
  set c₀ : ℝ := (1 / (4 * C_A3)) ^ (1 / b) / 2; have hc₀ : 0 < c₀ := by positivity
  refine ⟨δ_max, hδ_max, K, hK, min c_init c₀, lt_min hc_init hc₀, C_ub, hC_ub, η₀, hη₀,
    fun {η x₀ y₀} {t₀} hη_pos hη_le hxy hδ₀_max hs₀_lb hs₀_ub t ht hKδ_t ↦ ?_⟩
  have hδ₀_nn : 0 ≤ gdDelta ℓ η x₀ y₀ t₀ := (by positivity : 0 ≤ K * η ^ (b / (b - 1))).trans
    (hKδ_t.trans (gdDelta_antitone hη_pos (hη_le.trans_lt hη₀.2) hxy ht))
  exact hcore (lt_min hc_init hc₀) (min_le_right _ _) hη_pos hη_le hxy hδ₀_max
    ((mul_le_mul_of_nonneg_right (min_le_left c_init c₀) (Real.rpow_nonneg hδ₀_nn _)).trans
      hs₀_lb) hs₀_ub t ht hKδ_t

end QuasiStaticLower

section Warmup

private lemma warmup_one_step {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b C_A3 δ_max δ_lo : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) (hC_A3 : 0 < C_A3)
    (hA3 : ∀ s ≠ 0, 1 - C_A3 * |s| ^ b ≤ deriv ℓ s / s) (hδ_max_pos : 0 < δ_max)
    (hδ_half : δ_max ≤ 1 / 2) (hδ_lo : 0 < δ_lo) {η x₀ y₀ : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hxy : |x₀| < y₀) {u : ℕ}
    (hη_rt : η ^ 2 * (((1 / (4 * C_A3)) ^ (1 / b) / 2) ^ 2 * δ_max ^ (2 / b)) ≤ δ_lo / 32)
    (hδ_u_max : gdDelta ℓ η x₀ y₀ u ≤ δ_max) (hs_pos : 0 < |gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u|)
    (hδ_lo_u : δ_lo / 2 ≤ gdDelta ℓ η x₀ y₀ u) (hs_lt : |gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u| <
      ((1 / (4 * C_A3)) ^ (1 / b) / 2) * gdDelta ℓ η x₀ y₀ u ^ (1 / b)) :
    gdDelta ℓ η x₀ y₀ u - gdDelta ℓ η x₀ y₀ (u + 1) ≤
        2 * η ^ 2 * ((1 / (4 * C_A3)) ^ (1 / b) / 2) ^ 2 * δ_max ^ (2 / b) ∧
      (1 + δ_lo / 8) * |gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u| ≤
        |gdX ℓ η x₀ y₀ (u + 1) * gdY ℓ η x₀ y₀ (u + 1)| := by
  have hb0 := one_pos.trans (hasOriginRate_coe_iff.mp hb).1
  set c : ℝ := (1 / (4 * C_A3)) ^ (1 / b) / 2; have hc : 0 < c := by positivity
  set s := gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u; set δ := gdDelta ℓ η x₀ y₀ u
  have hδ_pos := lt_of_lt_of_le (half_pos hδ_lo) hδ_lo_u
  have hs_sq := sq_le_mul_rpow hδ_max_pos.le (hs_lt.le.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hδ_pos.le hδ_u_max (div_nonneg zero_le_one hb0.le)) hc.le))
  have h2 : C_A3 * c ^ b ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (pow_b_le_of_le_rpow hc.le
    (by positivity) hb0 (half_le_self (by positivity))) hC_A3.le).trans_eq
    (by field_simp [hC_A3.ne'])
  have hm := mul_le_mul_of_nonneg_left (abs_rpow_b_le hc.le hδ_pos.le hb0 hs_lt.le) hC_A3.le
  have hηs : η ^ 2 * s ^ 2 ≤ (1 / 16 : ℝ) * δ := by
    have := (mul_le_mul_of_nonneg_left hs_sq (sq_nonneg η)).trans
      (by nlinarith only [hη_rt] : η ^ 2 * (c ^ 2 * δ_max ^ (2 / b)) ≤ δ_lo / 32); linarith
  have hgrow := step_lower_growth (M2 := 1 / 16) hb hA3 (by norm_num) hη₀ hη₁ hxy
    (abs_pos.mp hs_pos) hδ_pos (hδ_u_max.trans hδ_half) hηs (by nlinarith only [hm, h2, hδ_pos])
  have hδ_sq : δ ^ 2 ≤ (1 / 2 : ℝ) * δ :=
    sq δ ▸ mul_le_mul_of_nonneg_right (hδ_u_max.trans hδ_half) hδ_pos.le
  refine ⟨?_, (mul_le_mul_of_nonneg_right (by nlinarith only [hδ_sq, hδ_lo_u] :
    1 + δ_lo / 8 ≤ (1 + (3 / 8 : ℝ) * δ) * (1 - (1 / 16 / 2 : ℝ) * δ)) (abs_nonneg s)).trans hgrow⟩
  linarith [gdDelta_succ_ge hb hη₀.le x₀ y₀ u,
    mul_le_mul_of_nonneg_left hs_sq (by positivity : 0 ≤ 2 * η ^ 2)]

private lemma warmup_delta_drop_geom {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b c δ_max q η x₀ y₀ : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) (hc : 0 < c) (hδ_max_pos : 0 < δ_max)
    (hq1 : 1 < q) (hη_pos : 0 < η) {t₀ m : ℕ}
    (hsteps : ∀ j < m, q * |gdX ℓ η x₀ y₀ (t₀ + j) * gdY ℓ η x₀ y₀ (t₀ + j)| ≤
      |gdX ℓ η x₀ y₀ (t₀ + j + 1) * gdY ℓ η x₀ y₀ (t₀ + j + 1)|)
    (hSm_le : |gdX ℓ η x₀ y₀ (t₀ + m) * gdY ℓ η x₀ y₀ (t₀ + m)| ≤ c * δ_max ^ (1 / b)) :
    gdDelta ℓ η x₀ y₀ t₀ - gdDelta ℓ η x₀ y₀ (t₀ + (m + 1)) ≤
      2 * η ^ 2 * c ^ 2 * δ_max ^ (2 / b) / (1 - (q⁻¹) ^ 2) := by
  let D := gdDelta ℓ η x₀ y₀; let S := fun u ↦ gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u
  have hq0 : 0 < q := one_pos.trans hq1
  set r : ℝ := q⁻¹
  have hr0 : 0 < r := inv_pos.mpr hq0
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hq1
  have hr2_pos : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith only [hr0, hr1])
  have hback : ∀ d ≤ m, q ^ d * |S (t₀ + (m - d))| ≤ |S (t₀ + m)| := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ihd =>
      intro hd
      have h1 := hsteps (m - (d + 1)) (by omega)
      rw [show t₀ + (m - (d + 1)) + 1 = t₀ + (m - d) by omega] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hq0.le d)
      exact ((by rw [pow_succ, mul_assoc] : q ^ (d + 1) * |S (t₀ + (m - (d + 1)))| =
        q ^ d * (q * |S (t₀ + (m - (d + 1)))|)) ▸ h2).trans (ihd (by omega))
  change D t₀ - D (t₀ + (m + 1)) ≤ 2 * η ^ 2 * c ^ 2 * δ_max ^ (2 / b) / (1 - r ^ 2)
  rw [← sum_range_sub_eq D t₀ (m + 1)]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      D (t₀ + j) - D (t₀ + j + 1) ≤
        (2 * η ^ 2 * c ^ 2 * δ_max ^ (2 / b)) * (r ^ 2) ^ (m - j) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hqj : q ^ (m - j) * |S (t₀ + j)| ≤ c * δ_max ^ (1 / b) := by
      have hb' := hback (m - j) (Nat.sub_le m j)
      rw [Nat.sub_sub_self hjm] at hb'
      exact hb'.trans hSm_le
    have hSj : |S (t₀ + j)| ≤ r ^ (m - j) * (c * δ_max ^ (1 / b)) := by
      have hmul := mul_le_mul_of_nonneg_left hqj (pow_nonneg hr0.le (m - j))
      rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow, one_mul] at hmul
    have hSj_sq : S (t₀ + j) ^ 2 ≤ (r ^ 2) ^ (m - j) * (c ^ 2 * δ_max ^ (2 / b)) := by
      have hsq := sq_abs (S (t₀ + j)) ▸ pow_le_pow_left₀ (abs_nonneg _) hSj 2
      rw [mul_pow (r ^ (m - j)), mul_pow c, pow_right_comm,
        rpow_two_div_cancel hδ_max_pos.le] at hsq
      exact hsq
    have hgd := gdDelta_succ_ge hb hη_pos.le x₀ y₀ (t₀ + j)
    have h2η := mul_le_mul_of_nonneg_left hSj_sq (by positivity : 0 ≤ 2 * η ^ 2)
    dsimp [D, S] at hgd ⊢; linarith only [hgd, h2η]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hrefl : ∑ j ∈ Finset.range (m + 1), (r ^ 2) ^ (m - j) =
      ∑ k ∈ Finset.range (m + 1), (r ^ 2) ^ k :=
    Finset.sum_range_reflect (fun k ↦ (r ^ 2) ^ k) (m + 1)
  rw [hrefl, geom_sum_eq (show r ^ 2 ≠ 1 by nlinarith only [hr0, hr1]),
    show ((r ^ 2) ^ (m + 1) - 1) / (r ^ 2 - 1) = (1 - (r ^ 2) ^ (m + 1)) / (1 - r ^ 2) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (by linarith only [pow_nonneg (sq_nonneg r) (m + 1)] : 1 - (r ^ 2) ^ (m + 1) ≤ 1)
    hr2_pos.le) (by positivity)).trans_eq (by ring)

/-- Warm-up bound (Remark 1 of Section C.3): under `(A1)`, `(A2)`, and `(A3)`, if
`δ_{t₀} ∈ [δ_lo, δ_max]` and `0 < |s_{t₀}| ≤ C_init δ_{t₀}^{1/β}`, then for small `η ≤ η₀`
(independent of `s_{t₀}`), `|s|` grows geometrically at rate `1 + δ_lo / 8` to reach `≥ c δ^{1/β}`
in `t' ≤ C_w (1 + max 0 (log (1/|s_{t₀}|)))` steps while `δ` remains `≥ δ_lo / 2`, and the
two-sided quasi-static bounds hold from `t₀ + t'` onward while `δ_t ≥ K η^{β/(β-1)}`. -/
theorem quasi_static_warmup_bound {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ))
    (hlow : HasLowerOriginRate ℓ b) {C_init : ℝ} (hC_init : 0 < C_init) :
    ∃ δ_max > 0, ∀ {δ_lo : ℝ}, 0 < δ_lo → δ_lo ≤ δ_max →
      ∃ K > 0, ∃ c > 0, ∃ C > 0, ∃ C_w > 0, ∃ η₀ ∈ Ioo (0 : ℝ) 1,
        ∀ {η x₀ y₀ : ℝ} {t₀ : ℕ}, 0 < η → η ≤ η₀ → |x₀| < y₀ →
          δ_lo ≤ gdDelta ℓ η x₀ y₀ t₀ → gdDelta ℓ η x₀ y₀ t₀ ≤ δ_max →
          0 < |gdX ℓ η x₀ y₀ t₀ * gdY ℓ η x₀ y₀ t₀| →
          |gdX ℓ η x₀ y₀ t₀ * gdY ℓ η x₀ y₀ t₀| ≤ C_init * gdDelta ℓ η x₀ y₀ t₀ ^ (1 / b) →
          ∃ t' : ℕ, (t' : ℝ) ≤
              C_w * (1 + max 0 (Real.log (1 / |gdX ℓ η x₀ y₀ t₀ * gdY ℓ η x₀ y₀ t₀|))) ∧
            δ_lo / 2 ≤ gdDelta ℓ η x₀ y₀ (t₀ + t') ∧
            (∀ j < t', |gdX ℓ η x₀ y₀ (t₀ + j) * gdY ℓ η x₀ y₀ (t₀ + j)| <
                c * gdDelta ℓ η x₀ y₀ (t₀ + j) ^ (1 / b) ∧
              (1 + δ_lo / 8) * |gdX ℓ η x₀ y₀ (t₀ + j) * gdY ℓ η x₀ y₀ (t₀ + j)| ≤
                |gdX ℓ η x₀ y₀ (t₀ + j + 1) * gdY ℓ η x₀ y₀ (t₀ + j + 1)|) ∧
            (∀ t ≥ t₀ + t', K * η ^ (b / (b - 1)) ≤ gdDelta ℓ η x₀ y₀ t →
              c * gdDelta ℓ η x₀ y₀ t ^ (1 / b) ≤ |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ∧
                |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ≤ C * gdDelta ℓ η x₀ y₀ t ^ (1 / b)) := by
  classical
  have hb0 := one_pos.trans (hasOriginRate_coe_iff.mp hb).1
  obtain ⟨_, C_A3, hC_A3, hA3⟩ := hasLowerOriginRate_iff.mp hlow
  set c : ℝ := (1 / (4 * C_A3)) ^ (1 / b) / 2; have hc : 0 < c := by positivity
  set C_top : ℝ := max C_init (2 * (2 : ℝ) ^ (1 / b) * c)
  obtain ⟨δ_raw, hδ_raw, K, hK, C_ub, hC_ub, η_core, hη_core, hcore⟩ :=
    quasi_static_core hb hC_A3 hA3 (lt_of_lt_of_le hC_init (le_max_left _ _))
  set δ_max : ℝ := min δ_raw (1 / 2)
  refine ⟨δ_max, lt_min hδ_raw (by norm_num), fun {δ_lo} hδ_lo hδ_lo_le ↦ ?_⟩
  have hδ_max_pos := lt_of_lt_of_le hδ_lo hδ_lo_le
  set M_up : ℝ := max 1 (c * δ_max ^ (1 / b)); have hM_up : 1 ≤ M_up := le_max_left _ _
  set C_w : ℝ := (16 / δ_lo) * (1 + Real.log M_up) + 1
  have hC_w : 1 < C_w := by
    have := Real.log_nonneg hM_up; have : 0 < (16 / δ_lo) * (1 + Real.log M_up) := by positivity
    dsimp [C_w]; linarith
  set q : ℝ := 1 + δ_lo / 8
  have hq1 : 1 < q := by dsimp [q]; linarith only [hδ_lo]
  have hq0 : 0 < q := one_pos.trans hq1
  set r : ℝ := q⁻¹
  have hr0 : 0 < r := inv_pos.mpr hq0
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hq1
  have hr2_pos : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith only [hr0, hr1])
  set η₀ : ℝ := min η_core (Real.sqrt (min (δ_lo / (32 * c ^ 2 * δ_max ^ (2 / b)))
    (δ_lo * (1 - r ^ 2) / (4 * c ^ 2 * δ_max ^ (2 / b)))))
  refine ⟨K, hK, c, hc, C_ub, hC_ub, C_w, by linarith only [hC_w], η₀,
    ⟨lt_min hη_core.1 (Real.sqrt_pos.mpr (lt_min (by positivity) (by positivity))),
      (min_le_left _ _).trans_lt hη_core.2⟩,
    fun {η x₀ y₀} {t₀} hη_pos hη_le hxy hδ₀_lo hδ₀_max hs₀_pos hs₀_ub ↦ ?_⟩
  let D := gdDelta ℓ η x₀ y₀; let S := fun u ↦ gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u
  change δ_lo ≤ D t₀ at hδ₀_lo; change D t₀ ≤ δ_max at hδ₀_max; change 0 < |S t₀| at hs₀_pos
  change |S t₀| ≤ C_init * D t₀ ^ (1 / b) at hs₀_ub
  have hη_lt1 := hη_le.trans_lt ((min_le_left _ _).trans_lt hη_core.2)
  have hanti := gdDelta_antitone (ℓ := ℓ) hη_pos hη_lt1 hxy
  have hη_sq : η ^ 2 ≤ min (δ_lo / (32 * c ^ 2 * δ_max ^ (2 / b)))
      (δ_lo * (1 - r ^ 2) / (4 * c ^ 2 * δ_max ^ (2 / b))) := by
    have h1 := pow_le_pow_left₀ hη_pos.le (hη_le.trans (min_le_right _ _)) 2
    rwa [Real.sq_sqrt (le_min (by positivity) (by positivity))] at h1
  have hη_rt : η ^ 2 * (c ^ 2 * δ_max ^ (2 / b)) ≤ δ_lo / 32 :=
    (mul_le_mul_of_nonneg_right (hη_sq.trans (min_le_left _ _)) (by positivity)).trans_eq
      (by field_simp [hc.ne', (Real.rpow_pos_of_pos hδ_max_pos (2 / b)).ne'])
  have hη_geom : 2 * η ^ 2 * c ^ 2 * δ_max ^ (2 / b) / (1 - r ^ 2) ≤ δ_lo / 2 := by
    have h1 := hη_sq.trans (min_le_right _ _)
    calc 2 * η ^ 2 * c ^ 2 * δ_max ^ (2 / b) / (1 - r ^ 2)
        ≤ 2 * (δ_lo * (1 - r ^ 2) / (4 * c ^ 2 * δ_max ^ (2 / b))) *
            c ^ 2 * δ_max ^ (2 / b) / (1 - r ^ 2) := by gcongr
      _ = δ_lo / 2 := by
          field_simp [hc.ne', (Real.rpow_pos_of_pos hδ_max_pos (2 / b)).ne', hr2_pos.ne']; ring
  set L : ℝ := 1 + max 0 (Real.log (1 / |S t₀|))
  have hL : 1 ≤ L := by have := le_max_left (0 : ℝ) (Real.log (1 / |S t₀|)); dsimp [L]; linarith
  set N_max : ℕ := Nat.floor (C_w * L)
  have hprefix : ∀ m : ℕ, (∀ j < m, |S (t₀ + j)| < c * D (t₀ + j) ^ (1 / b)) →
      δ_lo / 2 ≤ D (t₀ + m) ∧ q ^ m * |S t₀| ≤ |S (t₀ + m)| ∧
        (∀ j < m, D (t₀ + j) - D (t₀ + j + 1) ≤ 2 * η ^ 2 * c ^ 2 * δ_max ^ (2 / b) ∧
          q * |S (t₀ + j)| ≤ |S (t₀ + j + 1)|) := fun m ↦ by
    induction m with
    | zero =>
      intro _; rw [Nat.add_zero, pow_zero, one_mul]
      exact ⟨by linarith only [hδ₀_lo, hδ_lo], le_rfl, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
    | succ m ih =>
      intro hlt1
      obtain ⟨ih_δ, ih_grow, ih_steps⟩ := ih fun j hj ↦ hlt1 j (by omega)
      have hstep := warmup_one_step hb hC_A3 hA3 hδ_max_pos (min_le_right _ _) hδ_lo hη_pos hη_lt1
        hxy hη_rt ((hanti (Nat.le_add_right t₀ m)).trans hδ₀_max)
        (lt_of_lt_of_le (mul_pos (pow_pos hq0 _) hs₀_pos) ih_grow) ih_δ
        (hlt1 m (Nat.lt_succ_self m))
      change D (t₀ + m) - D (t₀ + m + 1) ≤ 2 * η ^ 2 * c ^ 2 * δ_max ^ (2 / b) ∧
        q * |S (t₀ + m)| ≤ |S (t₀ + m + 1)| at hstep
      have hSm_le : |S (t₀ + m)| ≤ c * δ_max ^ (1 / b) :=
        (hlt1 m (Nat.lt_succ_self m)).le.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (by linarith only [ih_δ, hδ_lo]) ((hanti (Nat.le_add_right t₀ m)).trans hδ₀_max)
          (div_nonneg zero_le_one hb0.le)) hc.le)
      have hsum_drop := warmup_delta_drop_geom hb hc hδ_max_pos hq1 hη_pos
        (fun j hj ↦ (ih_steps j hj).2) hSm_le
      have hδ_next : δ_lo / 2 ≤ D (t₀ + (m + 1)) := by linarith only [hsum_drop, hη_geom, hδ₀_lo]
      rw [← Nat.add_assoc] at hδ_next ⊢
      refine ⟨hδ_next, ?_, fun j hj ↦ ?_⟩
      · rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih_grow hq0.le).trans hstep.2
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl; exacts [ih_steps j hj', hstep]
  have hex : ∃ m ≤ N_max, c * D (t₀ + m) ^ (1 / b) ≤ |S (t₀ + m)| := by
    by_contra hall; push Not at hall
    obtain ⟨hδ_N, hgrow_N, _⟩ := hprefix N_max (fun j hj ↦ hall j hj.le)
    have hlog_lt : Real.log (M_up / |S t₀|) < (N_max : ℝ) * (δ_lo / 16) := by
      have h1 : Real.log (M_up / |S t₀|) ≤ (1 + Real.log M_up) * L := by
        rw [Real.log_div (by linarith only [hM_up]) hs₀_pos.ne']
        have hmax : max 0 (-Real.log |S t₀|) ≤ L - 1 := by
          dsimp [L]; rw [one_div, Real.log_inv]; linarith
        nlinarith only [Real.log_nonneg hM_up, hL, hmax, le_max_right (0 : ℝ) (-Real.log |S t₀|)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 / δ_lo)
      have h3 : (16 / δ_lo) * Real.log (M_up / |S t₀|) < (N_max : ℝ) := by
        dsimp [C_w] at *; linarith [Nat.sub_one_lt_floor (C_w * L), hL]
      nlinarith only [h3, hδ_lo, show Real.log (M_up / |S t₀|) =
        (δ_lo / 16) * ((16 / δ_lo) * Real.log (M_up / |S t₀|)) by field_simp [hδ_lo.ne']]
    have hexp_lt : M_up / |S t₀| < q ^ N_max := by
      rw [← Real.exp_log (div_pos (by linarith only [hM_up]) hs₀_pos)]
      refine (Real.exp_lt_exp.mpr hlog_lt).trans_le ?_
      rw [show (N_max : ℝ) * (δ_lo / 16) = (N_max : ℕ) * ((δ_lo / 8) / 2) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_half_le_one_add (by linarith only [hδ_lo])
        (by linarith only [hδ_lo_le, min_le_right δ_raw (1 / 2)])) _
    have hc_le_M : c * D (t₀ + N_max) ^ (1 / b) ≤ M_up := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith only [hδ_N, hδ_lo])
        ((hanti (Nat.le_add_right t₀ N_max)).trans hδ₀_max)
        (div_nonneg zero_le_one hb0.le)) hc.le).trans (le_max_right _ _)
    linarith only [lt_of_lt_of_le ((div_lt_iff₀ hs₀_pos).mp hexp_lt) hgrow_N,
      hall N_max le_rfl, hc_le_M]
  set t' : ℕ := Nat.find hex; have ht'_spec := Nat.find_spec hex
  have ht'_min : ∀ j < t', |S (t₀ + j)| < c * D (t₀ + j) ^ (1 / b) := fun j hj ↦ by
    by_contra hle; push Not at hle; exact Nat.find_min hex hj ⟨hj.le.trans ht'_spec.1, hle⟩
  obtain ⟨hδ_t', _, hsteps_t'⟩ := hprefix t' ht'_min
  have ht'_ub : |S (t₀ + t')| ≤ C_top * D (t₀ + t') ^ (1 / b) := by
    rcases eq_or_ne t' 0 with h0 | h0
    · rw [h0, Nat.add_zero]
      exact hs₀_ub.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith only [hδ₀_lo, hδ_lo]) _))
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
      obtain ⟨_, hgu, _⟩ := hprefix m (fun j hj ↦ ht'_min j (by omega))
      have hsucc := abs_prod_succ_le_two_mul hb hη_pos hη_lt1 hxy (abs_pos.mp
        (lt_of_lt_of_le (mul_pos (pow_pos hq0 _) hs₀_pos) hgu))
        (((hanti (Nat.le_add_right t₀ m)).trans hδ₀_max).trans (min_le_right _ _))
      have h1_drop : 2 * η ^ 2 * c ^ 2 * δ_max ^ (2 / b) ≤ δ_lo / 4 := by
        linarith only [hη_rt, hδ_lo]
      have hδ_t'1 : δ_lo / 2 ≤ D (t₀ + m + 1) := by rwa [show t₀ + m + 1 = t₀ + t' by omega]
      have h_pow_u : D (t₀ + m) ^ (1 / b) ≤ (2 : ℝ) ^ (1 / b) * D (t₀ + m + 1) ^ (1 / b) := by
        have h1 := Real.rpow_le_rpow ((by linarith only [hδ_lo] : 0 ≤ δ_lo / 2).trans
          (hδ_t'1.trans (hanti (Nat.le_succ _)))) (by linarith only [(hsteps_t' m (by omega)).1,
            h1_drop, hδ_t'1, hδ_lo] : D (t₀ + m) ≤
              2 * D (t₀ + m + 1)) (div_nonneg zero_le_one hb0.le)
        rwa [Real.mul_rpow zero_le_two (by linarith only [hδ_t'1, hδ_lo])] at h1
      rw [show t₀ + t' = t₀ + m + 1 by omega]
      exact (hsucc.trans (mul_le_mul_of_nonneg_left ((ht'_min m (by omega)).le.trans
        (mul_le_mul_of_nonneg_left h_pow_u hc.le)) zero_le_two)).trans ((le_of_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (by linarith only [hδ_t'1, hδ_lo]) _)))
  exact ⟨t', (by exact_mod_cast ht'_spec.1 : (t' : ℝ) ≤ N_max).trans (Nat.floor_le (by positivity)),
    hδ_t', fun j hj ↦ ⟨ht'_min j hj, (hsteps_t' j hj).2⟩, fun t ht hKδ_t ↦ hcore hc le_rfl hη_pos
      (hη_le.trans (min_le_left _ _)) hxy (((hanti (Nat.le_add_right t₀ t')).trans hδ₀_max).trans
      (min_le_left _ _)) ht'_spec.2 ht'_ub t ht hKδ_t⟩

end Warmup

section BouncingPhase

/-- Asymptotic iteration count scale of the bouncing phase as a function of $\beta > 1$ and
$\eta \in (0, 1)$: $1/\eta^2$ for $\beta > 2$, $\log(1/\eta)/\eta^2$ for $\beta = 2$, and
$1/\eta^{\beta/(\beta-1)}$ for $1 < \beta < 2$. -/
def bouncingPhaseScale (b η : ℝ) : ℝ :=
  if 2 < b then 1 / η ^ 2 else if b = 2 then Real.log (1 / η) / η ^ 2 else 1 / η ^ (b / (b - 1))
/-- Definitional unfolding of `bouncingPhaseScale`. -/
theorem bouncingPhaseScale_def (b η : ℝ) : bouncingPhaseScale b η = if 2 < b then 1 / η ^ 2
    else if b = 2 then Real.log (1 / η) / η ^ 2 else 1 / η ^ (b / (b - 1)) := by
  unfold bouncingPhaseScale; rfl
/-- Simplification of `bouncingPhaseScale` when `2 < b`. -/
@[simp] theorem bouncingPhaseScale_gt_two {b : ℝ} (hb : 2 < b) (η : ℝ) :
    bouncingPhaseScale b η = 1 / η ^ 2 := by rw [bouncingPhaseScale_def]; simp [hb]
/-- Simplification of `bouncingPhaseScale` when `b = 2`. -/
@[simp] theorem bouncingPhaseScale_two (η : ℝ) :
    bouncingPhaseScale 2 η = Real.log (1 / η) / η ^ 2 := by rw [bouncingPhaseScale_def]; simp
/-- Simplification of `bouncingPhaseScale` when `b < 2`. -/
@[simp] theorem bouncingPhaseScale_lt_two {b : ℝ} (hb : b < 2) (η : ℝ) :
    bouncingPhaseScale b η = 1 / η ^ (b / (b - 1)) := by
  rw [bouncingPhaseScale_def]; simp [not_lt.mpr hb.le, hb.ne]
/-- Positivity of `bouncingPhaseScale` for `0 < η < 1`. -/
theorem bouncingPhaseScale_pos {b η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    0 < bouncingPhaseScale b η := by
  rw [bouncingPhaseScale_def]; split_ifs
  exacts [by positivity,
    div_pos (Real.log_pos ((one_lt_div hη₀).mpr hη₁)) (sq_pos_of_ne_zero hη₀.ne'), by positivity]

/-- Upper bound on the bouncing phase duration (Remark 2 of Section C.3): if the two-sided
quasi-static bounds `c δ_t^{1/β} ≤ |s_t| ≤ C δ_t^{1/β}` and `K η^{β/(β-1)} ≤ δ_t ≤ δ_hi`
hold for `N` consecutive steps starting at `t₀`, then `N ≤ B_up * bouncingPhaseScale β η`. -/
theorem bouncing_phase_upper_bound {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) {c C K : ℝ} (hc : 0 < c) (hC : c ≤ C) (hK : 0 < K) :
    ∃ δ_hi > 0, ∃ B_up > 0, ∃ η₀ ∈ Ioo (0 : ℝ) 1,
      ∀ {η x₀ y₀ : ℝ} {t₀ N : ℕ}, 0 < η → η ≤ η₀ → |x₀| < y₀ →
        (∀ t : ℕ, t₀ ≤ t → t < t₀ + N →
          K * η ^ (b / (b - 1)) ≤ gdDelta ℓ η x₀ y₀ t ∧ gdDelta ℓ η x₀ y₀ t ≤ δ_hi ∧
          c * gdDelta ℓ η x₀ y₀ t ^ (1 / b) ≤ |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ∧
          |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ≤ C * gdDelta ℓ η x₀ y₀ t ^ (1 / b)) →
        (N : ℝ) ≤ B_up * bouncingPhaseScale b η := by
  classical
  have hb1 := (hasOriginRate_coe_iff.mp hb).1; have hb0 := one_pos.trans hb1
  have hb_sub := sub_pos.mpr hb1
  obtain ⟨ε₀, hε₀, hlin⟩ := exists_pos_linear_lower_bound_deriv (ℓ := ℓ)
  have hC_pos := lt_of_lt_of_le hc hC; have hlog2 := Real.log_pos one_lt_two
  set δ_hi : ℝ := min 1 ((ε₀ / (2 * C)) ^ b); have hδ_hi : 0 < δ_hi := by positivity
  set a_lo : ℝ := c ^ 2 / 2
  set C_log : ℝ := (1 + max 0 (Real.log (1 / K)) / Real.log 2 + b / (b - 1)) / Real.log 2
  have hC_log : 0 < C_log := by positivity
  set r : ℝ := (2 : ℝ) ^ (2 / b - 1); have hr_pos : 0 < r := by positivity
  set C_sum : ℝ :=
    if 2 < b then r / (1 - r) else if b = 2 then C_log else (r ^ 2 / (r - 1)) * K ^ (1 - 2 / b)
  have hC_sum : 0 < C_sum := by
    dsimp [C_sum]; split_ifs with hgt heq
    exacts [div_pos hr_pos (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (sub_neg.mpr ((div_lt_one hb0).mpr hgt)))), hC_log,
      mul_pos (div_pos (sq_pos_of_pos hr_pos) (sub_pos.mpr (Real.one_lt_rpow one_lt_two
        (sub_pos.mpr ((one_lt_div hb0).mpr (lt_of_le_of_ne (not_lt.mp hgt) heq))))))
        (by positivity)]
  set B_up : ℝ := C_log + (1 / a_lo) * C_sum
  set η₀ : ℝ := min (1 / 2) (1 / (C * δ_hi ^ (1 / b) + 1))
  refine ⟨δ_hi, hδ_hi, B_up, by positivity, η₀,
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩,
    fun {η x₀ y₀} {t₀ N} hη_pos hη_le hxy hwin ↦ ?_⟩
  let D := gdDelta ℓ η x₀ y₀; let P := fun u ↦ gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u
  change ∀ t : ℕ, t₀ ≤ t → t < t₀ + N → K * η ^ (b / (b - 1)) ≤ D t ∧ D t ≤ δ_hi ∧
    c * D t ^ (1 / b) ≤ |P t| ∧ |P t| ≤ C * D t ^ (1 / b) at hwin
  have hη_lt1 : η < 1 := (hη_le.trans (min_le_left _ _)).trans_lt (by norm_num)
  have hanti := gdDelta_antitone (ℓ := ℓ) hη_pos hη_lt1 hxy
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simpa using mul_nonneg (by positivity : 0 ≤ B_up) (bouncingPhaseScale_pos hη_pos hη_lt1).le
  have hstep_all : ∀ t : ℕ, t₀ ≤ t → t < t₀ + N →
      a_lo * η ^ 2 * D t ^ (2 / b) ≤ D t - D (t + 1) := fun t ht1 ht2 ↦ by
    obtain ⟨hKδ, hδ_hi_t, hsc, hsC⟩ := hwin t ht1 ht2
    have hδ_pos : 0 < D t := lt_of_lt_of_le (by positivity) hKδ
    have hδ_hi_pow := Real.rpow_le_rpow hδ_pos.le hδ_hi_t (div_nonneg zero_le_one hb0.le)
    have h1 : δ_hi ^ (1 / b) ≤ ε₀ / (2 * C) := (Real.rpow_le_rpow hδ_hi.le (min_le_right _ _)
      (div_nonneg zero_le_one hb0.le)).trans_eq (by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hb0.ne', Real.rpow_one])
    have hs_lt_ε : |P t| < ε₀ := by linarith [hsC.trans (mul_le_mul_of_nonneg_left
      (hδ_hi_pow.trans h1) hC_pos.le), show C * (ε₀ / (2 * C)) = ε₀ / 2 by field_simp [hC_pos.ne']]
    have hr_lb : (1 / 2 : ℝ) ≤ deriv ℓ (P t) / P t := by
      rw [← abs_of_nonneg (deriv_div_nonneg (ℓ := ℓ) (P t)), abs_div]
      exact (le_div_iff₀ ((mul_pos hc (by positivity)).trans_le hsc)).mpr (hlin _ hs_lt_ε)
    have hηs1 : η ^ 2 * P t ^ 2 ≤ 1 := by
      have h1' := (le_div_iff₀ (by positivity : 0 < C * δ_hi ^ (1 / b) + 1)).mp
        (hη_le.trans (min_le_right _ _))
      have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ η * |P t|) ((mul_le_mul_of_nonneg_left
        (hsC.trans (mul_le_mul_of_nonneg_left hδ_hi_pow hC_pos.le)) hη_pos.le).trans
        (by nlinarith only [h1', hη_pos] : η * (C * δ_hi ^ (1 / b)) ≤ 1)) 2
      rwa [mul_pow, sq_abs, one_pow] at h2
    have hsq : c ^ 2 * D t ^ (2 / b) ≤ P t ^ 2 := by
      have h3 := sq_abs (P t) ▸ pow_le_pow_left₀ (by positivity) hsc 2
      rwa [mul_pow, rpow_two_div_cancel hδ_pos.le] at h3
    exact ((mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (1 / 2 : ℝ) * η ^ 2)).trans'
      (le_of_eq (by dsimp [a_lo]; ring))).trans
      (gdDelta_sub_succ_ge hb hη_pos hη_lt1 hxy hδ_pos.le hηs1 hr_lb)
  have hex_hi := exists_dyadic_lt (by positivity : 0 < K * η ^ (b / (b - 1)))
  set K_max : ℕ := Nat.find hex_hi; have hK_lt := Nat.find_spec hex_hi
  have hK_le : K * η ^ (b / (b - 1)) ≤ (1 / 2 : ℝ) ^ K_max := find_dyadic_ge (by positivity)
    ((hwin t₀ le_rfl (by omega)).1.trans ((hwin t₀ le_rfl (by omega)).2.1.trans (min_le_left _ _)))
  set S : ℕ → Finset ℕ := fun k ↦ (Finset.Ico t₀ (t₀ + N)).filter fun t ↦
    (1 / 2 : ℝ) ^ (k + 1) < D t ∧ D t ≤ (1 / 2 : ℝ) ^ k
  have hcover : Finset.Ico t₀ (t₀ + N) ⊆ (Finset.range (K_max + 1)).biUnion S := fun t ht ↦ by
    rw [Finset.mem_Ico] at ht; obtain ⟨hKδ, hδ_hi_t, _, _⟩ := hwin t ht.1 ht.2
    have hex_t := exists_dyadic_lt (lt_of_lt_of_le (by positivity) hKδ)
    exact Finset.mem_biUnion.mpr ⟨Nat.find hex_t, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.find_min' hex_t (hK_lt.trans_le hKδ))), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ht,
      Nat.find_spec hex_t, find_dyadic_ge (lt_of_lt_of_le (by positivity) hKδ)
        (hδ_hi_t.trans (min_le_left _ _))⟩⟩
  have hS_card : ∀ k : ℕ, (S k).card ≤ 1 + (1 / a_lo) * (1 / η ^ 2) * r ^ (k + 1) := fun k ↦ by
    by_cases hne : (S k).Nonempty
    · set t_min := (S k).min' hne; set t_max := (S k).max' hne; set p : ℝ := (1 / 2 : ℝ) ^ (k + 1)
      have hsub : (S k).erase t_max ⊆ Finset.Ico t_min t_max := fun t ht ↦ Finset.mem_Ico.mpr
        ⟨(S k).min'_le t (Finset.mem_erase.mp ht).2,
          lt_of_le_of_ne ((S k).le_max' t (Finset.mem_erase.mp ht).2) (Finset.mem_erase.mp ht).1⟩
      have hsum_lb : (((S k).card : ℝ) - 1) * (a_lo * η ^ 2 * p ^ (2 / b)) ≤ D t_min - D t_max := by
        have hcard : (((S k).erase t_max).card : ℝ) = ((S k).card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem ((S k).max'_mem hne),
            Nat.cast_sub (Finset.card_pos.mpr hne), Nat.cast_one]
        rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
        refine (Finset.sum_le_sum fun t ht ↦ ?_).trans ((Finset.sum_le_sum_of_subset_of_nonneg
          hsub fun t _ _ ↦ sub_nonneg.mpr (hanti (Nat.le_succ t))).trans_eq
          (sum_Ico_sub_eq D ((S k).min'_le t_max ((S k).max'_mem hne))))
        have hm := Finset.mem_filter.mp (Finset.mem_erase.mp ht).2
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm.2.1.le
          (div_nonneg zero_le_two hb0.le)) (by positivity)).trans
          (hstep_all t (Finset.mem_Ico.mp hm.1).1 (Finset.mem_Ico.mp hm.1).2)
      have hdiff_ub : D t_min - D t_max ≤ p := by
        have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k / 2 := by rw [pow_succ]; ring
        dsimp [p]; linarith [(Finset.mem_filter.mp ((S k).min'_mem hne)).2.2,
          (Finset.mem_filter.mp ((S k).max'_mem hne)).2.1]
      have hdiv := (le_div_iff₀ (by positivity : 0 < a_lo * η ^ 2 * p ^ (2 / b))).mpr
        (hsum_lb.trans hdiff_ub)
      dsimp [p] at hdiv
      rw [show (1 / 2 : ℝ) ^ (k + 1) / (a_lo * η ^ 2 * ((1 / 2 : ℝ) ^ (k + 1)) ^ (2 / b)) =
        (1 / a_lo) * (1 / η ^ 2) *
          ((1 / 2 : ℝ) ^ (k + 1) / ((1 / 2 : ℝ) ^ (k + 1)) ^ (2 / b)) by ring,
        rpow_two_div_sub_one_eq] at hdiv; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hN_sum : (N : ℝ) ≤ (K_max + 1 : ℝ) +
      (1 / a_lo) * (1 / η ^ 2) * ∑ k ∈ Finset.range (K_max + 1), r ^ (k + 1) := by
    have hc0 : N ≤ ((Finset.range (K_max + 1)).biUnion S).card := by
      simpa [Nat.card_Ico] using Finset.card_le_card hcover
    refine ((by exact_mod_cast hc0.trans Finset.card_biUnion_le : (N : ℝ) ≤
      ∑ k ∈ Finset.range (K_max + 1), ((S k).card : ℝ)).trans
        (Finset.sum_le_sum fun k _ ↦ hS_card k)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, Nat.cast_add, Nat.cast_one]
  have hlog_η := Real.log_le_log zero_lt_two
    (by rw [le_div_iff₀ hη_pos]; linarith [hη_le.trans (min_le_left _ _)] : (2 : ℝ) ≤ 1 / η)
  have hlog_pos := hlog2.trans_le hlog_η
  have hKmax_log : (K_max + 1 : ℝ) ≤ C_log * Real.log (1 / η) := by
    have hlog_pow := Real.log_le_log (by positivity) hK_le
    rw [Real.log_pow, one_div, Real.log_inv,
      Real.log_mul hK.ne' (Real.rpow_pos_of_pos hη_pos _).ne', Real.log_rpow hη_pos] at hlog_pow
    have h1 : (K_max : ℝ) * Real.log 2 ≤
        max 0 (Real.log (1 / K)) + (b / (b - 1)) * Real.log (1 / η) := by
      rw [one_div, Real.log_inv, one_div, Real.log_inv]
      linarith [le_max_right (0 : ℝ) (-Real.log K)]
    have h2 := mul_le_mul_of_nonneg_left ((one_le_div hlog2).mpr hlog_η)
      (le_max_left (0 : ℝ) (Real.log (1 / K)))
    have heq : (C_log * Real.log 2) * Real.log (1 / η) = Real.log (1 / η) +
        max 0 (Real.log (1 / K)) * (Real.log (1 / η) / Real.log 2) +
        (b / (b - 1)) * Real.log (1 / η) := by dsimp [C_log]; field_simp [hlog2.ne']
    exact le_of_mul_le_mul_right ((by linarith : (K_max + 1 : ℝ) * Real.log 2 ≤
      (C_log * Real.log 2) * Real.log (1 / η)).trans_eq (by ring)) hlog2
  have hsum_r : ∑ k ∈ Finset.range (K_max + 1), r ^ (k + 1) ≤
      C_sum * (η ^ 2 * bouncingPhaseScale b η) := by
    have hr_sum_eq : ∑ k ∈ Finset.range (K_max + 1), r ^ (k + 1) =
        r * ∑ k ∈ Finset.range (K_max + 1), r ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    dsimp [C_sum]; split_ifs with hgt heq
    · have hr1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
        (sub_neg.mpr ((div_lt_one hb0).mpr hgt))
      rw [hr_sum_eq, geom_sum_eq hr1.ne, bouncingPhaseScale_gt_two hgt,
        show η ^ 2 * (1 / η ^ 2) = 1 by field_simp [hη_pos.ne'], mul_one,
        show (r ^ (K_max + 1) - 1) / (r - 1) = (1 - r ^ (K_max + 1)) / (1 - r) by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (by linarith [pow_nonneg hr_pos.le (K_max + 1)] : 1 - r ^ (K_max + 1) ≤ 1)
        (sub_pos.mpr hr1).le) hr_pos.le).trans_eq (by ring)
    · subst heq; have hr1 : r = 1 := by dsimp [r]; norm_num
      simp only [hr1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        bouncingPhaseScale_two, show η ^ 2 * (Real.log (1 / η) / η ^ 2) = Real.log (1 / η) by
          field_simp [hη_pos.ne']]
      exact_mod_cast hKmax_log
    · have hlt := lt_of_le_of_ne (not_lt.mp hgt) heq
      have hr1 := Real.one_lt_rpow one_lt_two (sub_pos.mpr ((one_lt_div hb0).mpr hlt))
      rw [hr_sum_eq, geom_sum_eq hr1.ne', bouncingPhaseScale_lt_two hlt]
      have h2_le : (2 : ℝ) ^ K_max ≤ 1 / (K * η ^ (b / (b - 1))) :=
        (le_div_iff₀ (by positivity)).mpr
          (by linarith [mul_le_mul_of_nonneg_left hK_le (pow_nonneg zero_le_two K_max),
            show (2 : ℝ) ^ K_max * (1 / 2 : ℝ) ^ K_max = 1 from
              (mul_pow _ _ _).symm.trans (by norm_num)])
      have hrK : r ^ K_max ≤ K ^ (1 - 2 / b) * η ^ (2 - b / (b - 1)) := by
        rw [rpow_pow_comm zero_le_two K_max]
        exact (Real.rpow_le_rpow (pow_nonneg zero_le_two K_max) h2_le
          (sub_nonneg.mpr ((one_lt_div hb0).mpr hlt).le)).trans_eq
          (inv_mul_rpow_eq hK hη_pos hb0.ne' hb_sub.ne')
      have hgeom : r * ((r ^ (K_max + 1) - 1) / (r - 1)) ≤ (r ^ 2 / (r - 1)) * r ^ K_max := by
        have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          ((sub_le_self (r ^ (K_max + 1)) zero_le_one).trans_eq (pow_succ' r K_max))
          (sub_pos.mpr hr1).le) hr_pos.le
        linarith [show r * (r * r ^ K_max / (r - 1)) = (r ^ 2 / (r - 1)) * r ^ K_max by ring]
      exact (hgeom.trans (mul_le_mul_of_nonneg_left hrK
        (div_nonneg (sq_nonneg r) (sub_pos.mpr hr1).le))).trans_eq
        (by rw [rpow_two_sub_eq hη_pos]; ring)
  have hKmax_sc : (K_max + 1 : ℝ) ≤ C_log * bouncingPhaseScale b η := by
    refine hKmax_log.trans (mul_le_mul_of_nonneg_left ?_ hC_log.le)
    have hlog_inv : Real.log (1 / η) ≤ 1 / η := by
      linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hη_pos)]
    rw [bouncingPhaseScale_def]; split_ifs with hgt heq
    · exact hlog_inv.trans (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_ne_zero hη_pos.ne')
        (by nlinarith only [hη_pos, hη_lt1]))
    · exact (le_div_iff₀ (sq_pos_of_ne_zero hη_pos.ne')).mpr
        (mul_le_of_le_one_right hlog_pos.le (by nlinarith only [hη_pos, hη_lt1]))
    · exact hlog_inv.trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
        ((Real.rpow_le_rpow_of_exponent_ge hη_pos hη_lt1.le ((one_le_div hb_sub).mpr
          (by linarith [lt_of_le_of_ne (not_lt.mp hgt) heq]))).trans_eq (Real.rpow_one η)))
  have hsum_div : (1 / a_lo) * (1 / η ^ 2) * ∑ k ∈ Finset.range (K_max + 1), r ^ (k + 1) ≤
      (1 / a_lo) * C_sum * bouncingPhaseScale b η :=
    (mul_le_mul_of_nonneg_left hsum_r (by positivity)).trans_eq (by field_simp [hη_pos.ne'])
  dsimp [B_up]; linarith

/-- Lower bound on the bouncing phase duration (Remark 2 of Section C.3): if `δ_{t₀} ∈ [δ_lo,
δ_hi]`, `δ_{t₀ + N} < K η^{β/(β-1)}`, and `|s_t| ≤ C δ_t^{1/β}` holds whenever
`K η^{β/(β-1)} ≤ δ_t` on `[t₀, t₀ + N)`, then `B_lo * bouncingPhaseScale β η ≤ N`. -/
theorem bouncing_phase_lower_bound {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) {C K : ℝ} (hC : 0 < C) (hK : 0 < K) :
    ∃ δ_hi > 0, ∀ {δ_lo : ℝ}, 0 < δ_lo → δ_lo ≤ δ_hi →
      ∃ B_lo > 0, ∃ η₀ ∈ Ioo (0 : ℝ) 1,
        ∀ {η x₀ y₀ : ℝ} {t₀ N : ℕ}, 0 < η → η ≤ η₀ → |x₀| < y₀ →
          δ_lo ≤ gdDelta ℓ η x₀ y₀ t₀ → gdDelta ℓ η x₀ y₀ t₀ ≤ δ_hi →
          gdDelta ℓ η x₀ y₀ (t₀ + N) < K * η ^ (b / (b - 1)) →
          (∀ t : ℕ, t₀ ≤ t → t < t₀ + N → K * η ^ (b / (b - 1)) ≤ gdDelta ℓ η x₀ y₀ t →
            |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ≤ C * gdDelta ℓ η x₀ y₀ t ^ (1 / b)) →
          B_lo * bouncingPhaseScale b η ≤ (N : ℝ) := by
  classical
  have hb1 := (hasOriginRate_coe_iff.mp hb).1; have hb0 := one_pos.trans hb1
  have hb_sub := sub_pos.mpr hb1
  set M_K : ℝ := max 1 (K ^ (2 / b - 2)); have hMK_pos : 0 < M_K := by positivity
  set δ_hi : ℝ := min (1 / 2) (1 / (12 * C ^ 2 * M_K))
  refine ⟨δ_hi, by positivity, fun {δ_lo} hδ_lo hδ_lo_le ↦ ?_⟩
  have hex_lo := exists_dyadic_lt (div_pos hδ_lo (by norm_num : (0 : ℝ) < 4))
  set k_lo : ℕ := Nat.find hex_lo
  have hk_lo_le : 2 * (1 / 2 : ℝ) ^ k_lo ≤ δ_lo := by
    have h1 := Nat.find_spec hex_lo; rw [pow_succ'] at h1; linarith
  have hk_lo_gt : δ_lo / 4 ≤ (1 / 2 : ℝ) ^ k_lo :=
    find_dyadic_ge (by positivity) (by linarith [hδ_lo_le.trans (min_le_left _ _)])
  set r : ℝ := (2 : ℝ) ^ (2 / b - 1); have hlog2 := Real.log_pos one_lt_two
  set B_lo : ℝ := if 2 < b then (1 / (18 * C ^ 2)) * r ^ k_lo else if b = 2 then
    1 / (18 * C ^ 2 * Real.log 2) else (1 / (18 * C ^ 2)) * (2 * K) ^ (1 - 2 / b)
  set η₀ : ℝ := min (1 / 4) (min (δ_lo / (4 * K)) ((δ_lo / (16 * K)) ^ ((b - 1) / b)))
  refine ⟨B_lo, by dsimp [B_lo]; split_ifs <;> positivity, η₀, ⟨lt_min (by norm_num)
    (lt_min (by positivity) (by positivity)), (min_le_left _ _).trans_lt (by norm_num)⟩,
    fun {η x₀ y₀} {t₀ N} hη_pos hη_le hxy hδ₀_lo hδ₀_hi hδN_lt hqs_ub ↦ ?_⟩
  let D := gdDelta ℓ η x₀ y₀
  change δ_lo ≤ D t₀ at hδ₀_lo; change D t₀ ≤ δ_hi at hδ₀_hi
  change D (t₀ + N) < K * η ^ (b / (b - 1)) at hδN_lt
  change ∀ t : ℕ, t₀ ≤ t → t < t₀ + N → K * η ^ (b / (b - 1)) ≤ D t →
    |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ≤ C * D t ^ (1 / b) at hqs_ub
  have hη_lt1 : η < 1 := hη_le.trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hanti := gdDelta_antitone (ℓ := ℓ) hη_pos hη_lt1 hxy
  have hKη_le : K * η ^ (b / (b - 1)) ≤ δ_lo / 16 := by
    have h1 := Real.rpow_le_rpow hη_pos.le
      (hη_le.trans ((min_le_right _ _).trans (min_le_right _ _))) (div_nonneg hb0.le hb_sub.le)
    rw [← Real.rpow_mul (by positivity),
      show ((b - 1) / b) * (b / (b - 1)) = 1 by field_simp [hb0.ne', hb_sub.ne'],
      Real.rpow_one] at h1
    exact (mul_le_mul_of_nonneg_left h1 hK.le).trans_eq (by field_simp [hK.ne'])
  have hstep_drop : ∀ t : ℕ, t₀ ≤ t → t < t₀ + N → K * η ^ (b / (b - 1)) ≤ D t →
      D t - D (t + 1) ≤ 2 * C ^ 2 * η ^ 2 * D t ^ (2 / b) ∧ (5 / 6 : ℝ) * D t ≤ D (t + 1) := by
    intro t ht1 ht2 hKδ; have hδ_pos : 0 < D t := lt_of_lt_of_le (by positivity) hKδ
    have hs_ub := hqs_ub t ht1 ht2 hKδ; have hsucc := gdDelta_succ_ge hb hη_pos.le x₀ y₀ t
    have h1 := mul_le_mul_of_nonneg_left
      (eta_sq_s_sq_le_of_K_le hb1 hK hη_pos hKδ hs_ub) zero_le_two
    have h2 : 2 * C ^ 2 * K ^ (2 / b - 2) * δ_hi ≤ 1 / 6 := calc
      2 * C ^ 2 * K ^ (2 / b - 2) * δ_hi ≤ 2 * C ^ 2 * M_K * (1 / (12 * C ^ 2 * M_K)) := by
        gcongr; exacts [le_max_right _ _, min_le_right _ _]
      _ = 1 / 6 := by field_simp [hC.ne', hMK_pos.ne']; ring
    have h3 : D t ^ 2 ≤ δ_hi * D t :=
      sq (D t) ▸ mul_le_mul_of_nonneg_right ((hanti ht1).trans hδ₀_hi) hδ_pos.le
    have h4 := ((mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ 2 * C ^ 2 * K ^ (2 / b - 2))).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right h2 hδ_pos.le)
    refine ⟨?_, by linarith⟩
    linarith [mul_le_mul_of_nonneg_left (sq_le_mul_rpow hδ_pos.le hs_ub)
      (by positivity : 0 ≤ 2 * η ^ 2)]
  have hex_hi := exists_dyadic_lt (by positivity : 0 < K * η ^ (b / (b - 1)))
  set k_hi : ℕ := Nat.find hex_hi; have hk_hi_lt := Nat.find_spec hex_hi
  have hk_lo_hi : k_lo + 2 ≤ k_hi := le_of_not_gt fun hlt ↦ by
    have h1 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (by omega : k_hi + 1 ≤ k_lo + 2)
    have h2 : (1 / 2 : ℝ) ^ (k_lo + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k_lo := by ring
    linarith [hKη_le, hk_lo_gt, hk_hi_lt]
  have hk_hi_le : K * η ^ (b / (b - 1)) ≤ (1 / 2 : ℝ) ^ k_hi :=
    find_dyadic_ge (by positivity) (hKη_le.trans (by linarith [hδ_lo_le.trans (min_le_left _ _)]))
  have hex_ab : ∀ k : ℕ, k ≤ k_hi →
      (∃ t ≥ t₀, D t ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) ∧ (∃ t ≥ t₀, D t ≤ (1 / 2 : ℝ) ^ k) :=
    fun k hk ↦ let hkp := hk_hi_le.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
      ⟨⟨t₀ + N, Nat.le_add_right t₀ N, hδN_lt.le.trans (hkp.trans
        (le_mul_of_one_le_left (by positivity) (by norm_num)))⟩,
        ⟨t₀ + N, Nat.le_add_right t₀ N, hδN_lt.le.trans hkp⟩⟩
  let t_a : ℕ → ℕ := fun k ↦ if hk : k ≤ k_hi then Nat.find (hex_ab k hk).1 else t₀ + N
  let t_b : ℕ → ℕ := fun k ↦ if hk : k ≤ k_hi then Nat.find (hex_ab k hk).2 else t₀ + N
  have hshell : ∀ k ∈ Finset.Icc k_lo k_hi, t₀ ≤ t_a k ∧ t_a k ≤ t_b k ∧ t_b k ≤ t₀ + N ∧
      D (t_a k) ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ k ∧
      (1 / (18 * C ^ 2)) * r ^ k / η ^ 2 ≤ ((t_b k - t_a k : ℕ) : ℝ) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; set p : ℝ := (1 / 2 : ℝ) ^ k; have hp_pos : 0 < p := by positivity
    have hK_p : K * η ^ (b / (b - 1)) ≤ p :=
      hk_hi_le.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk.2)
    have h2p_δ₀ : 2 * p ≤ D t₀ := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
      (by norm_num) hk.1) zero_le_two).trans (hk_lo_le.trans hδ₀_lo)
    simp only [t_a, t_b, hk.2, ↓reduceDIte]
    set a := Nat.find (hex_ab k hk.2).1; set b' := Nat.find (hex_ab k hk.2).2
    have hta_spec := Nat.find_spec (hex_ab k hk.2).1
    have htb_spec := Nat.find_spec (hex_ab k hk.2).2
    have hta_gt : t₀ < a := lt_of_le_of_ne hta_spec.1 fun h ↦ by linarith [hta_spec.2, h ▸ h2p_δ₀]
    have htb_le_N : b' ≤ t₀ + N := Nat.find_min' _ ⟨Nat.le_add_right t₀ N, hδN_lt.le.trans hK_p⟩
    have hta_le_tb : a ≤ b' := Nat.find_min' _ ⟨htb_spec.1,
      htb_spec.2.trans (le_mul_of_one_le_left hp_pos.le (by norm_num))⟩
    have hta_prev : (3 / 2 : ℝ) * p < D (a - 1) := lt_of_not_ge fun hle ↦
      Nat.find_min (hex_ab k hk.2).1 (Nat.sub_lt (by omega) zero_lt_one) ⟨by omega, hle⟩
    have hta_lb : (5 / 4 : ℝ) * p < D a := by
      have h56 := (hstep_drop (a - 1) (by omega) (by omega) (hK_p.trans (by linarith))).2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at h56; linarith
    have h32 : (3 / 2 : ℝ) ^ (2 / b) ≤ 9 / 4 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((div_le_iff₀ hb0).mpr (by linarith) : (2 : ℝ) / b ≤ 2)).trans_eq (by norm_num)
    have hsum_ub : D a - D b' ≤
        ((b' - a : ℕ) : ℝ) * ((9 / 2 : ℝ) * C ^ 2 * η ^ 2 * p ^ (2 / b)) := by
      rw [← sum_Ico_sub_eq D hta_le_tb, ← Nat.card_Ico, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun t ht ↦ ?_; rw [Finset.mem_Ico] at ht
      have ht_gt_p : p < D t := lt_of_not_ge fun hle ↦
        Nat.find_min (hex_ab k hk.2).2 ht.2 ⟨hta_spec.1.trans ht.1, hle⟩
      have hpow_le : D t ^ (2 / b) ≤ (9 / 4 : ℝ) * p ^ (2 / b) :=
        (Real.rpow_le_rpow (by linarith) ((hanti ht.1).trans hta_spec.2)
          (div_nonneg zero_le_two hb0.le)).trans ((Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2)
            hp_pos.le).symm ▸ (mul_le_mul_of_nonneg_right h32 (by positivity)))
      exact ((hstep_drop t (hta_spec.1.trans ht.1) (ht.2.trans_le htb_le_N)
        (hK_p.trans ht_gt_p.le)).1.trans (mul_le_mul_of_nonneg_left hpow_le
          (by positivity))).trans_eq (by ring)
    have hdiv_lb := (div_le_iff₀ (by positivity :
      0 < (9 / 2 : ℝ) * C ^ 2 * η ^ 2 * p ^ (2 / b))).mpr
      ((by linarith [htb_spec.2] : (1 / 4 : ℝ) * p ≤ _).trans hsum_ub)
    rw [show (1 / 4 : ℝ) * p / ((9 / 2 : ℝ) * C ^ 2 * η ^ 2 * p ^ (2 / b)) =
      (1 / (18 * C ^ 2)) * (p / p ^ (2 / b)) / η ^ 2 by ring, rpow_two_div_sub_one_eq] at hdiv_lb
    exact ⟨hta_spec.1, hta_le_tb, htb_le_N, hta_spec.2, hdiv_lb⟩
  have hdisj_lt : ∀ k₁ ∈ Finset.Icc k_lo k_hi, ∀ k₂ ∈ Finset.Icc k_lo k_hi, k₁ < k₂ →
      Disjoint (Finset.Ico (t_a k₁) (t_b k₁)) (Finset.Ico (t_a k₂) (t_b k₂)) := by
    intro k₁ hk₁ k₂ hk₂ hlt; rw [Finset.disjoint_left]; intro t ht₁ ht₂
    rw [Finset.mem_Ico] at ht₁ ht₂; have hk₁_m := Finset.mem_Icc.mp hk₁
    have h1 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hlt
    have h2 := (hanti ht₂.1).trans (hshell k₂ hk₂).2.2.2.1; rw [pow_succ'] at h1
    have htb_min : (1 / 2 : ℝ) ^ k₁ < D t := lt_of_not_ge fun hle ↦
      Nat.find_min (hex_ab k₁ hk₁_m.2).2 (by simpa [t_b, hk₁_m.2] using ht₁.2)
        ⟨(hshell k₁ hk₁).1.trans ht₁.1, hle⟩
    linarith [show 0 < (1 / 2 : ℝ) ^ k₁ by positivity]
  have hdisj : (Finset.Icc k_lo k_hi : Set ℕ).PairwiseDisjoint
      (fun k ↦ Finset.Ico (t_a k) (t_b k)) := fun k₁ hk₁ k₂ hk₂ hne ↦
    (lt_or_gt_of_ne hne).elim (hdisj_lt k₁ hk₁ k₂ hk₂) (fun h ↦ (hdisj_lt k₂ hk₂ k₁ hk₁ h).symm)
  have hsum_lb : ∑ k ∈ Finset.Icc k_lo k_hi, (1 / (18 * C ^ 2)) * r ^ k / η ^ 2 ≤ (N : ℝ) := by
    have hsub_u : (Finset.Icc k_lo k_hi).biUnion (fun k ↦ Finset.Ico (t_a k) (t_b k)) ⊆
        Finset.Ico t₀ (t₀ + N) := fun t ht ↦ by
      obtain ⟨k, hk, htk⟩ := Finset.mem_biUnion.mp ht
      have hs := hshell k hk; rw [Finset.mem_Ico] at htk ⊢; omega
    have hcard : ∑ k ∈ Finset.Icc k_lo k_hi, (t_b k - t_a k) ≤ N := by
      simpa [Nat.card_Ico, Finset.card_biUnion hdisj] using Finset.card_le_card hsub_u
    exact (Finset.sum_le_sum fun k hk ↦ (hshell k hk).2.2.2.2).trans (by exact_mod_cast hcard)
  dsimp [B_lo]; split_ifs with hgt heq
  · rw [bouncingPhaseScale_gt_two hgt]
    have h1 := Finset.single_le_sum (fun k _ ↦ by positivity : ∀ k ∈ Finset.Icc k_lo k_hi,
      0 ≤ (1 / (18 * C ^ 2)) * r ^ k / η ^ 2) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    linarith [h1.trans hsum_lb, show ((1 / (18 * C ^ 2)) * r ^ k_lo) * (1 / η ^ 2) =
      (1 / (18 * C ^ 2)) * r ^ k_lo / η ^ 2 by ring]
  · subst heq; rw [bouncingPhaseScale_two]
    have hr1 : r = 1 := by dsimp [r]; norm_num
    simp only [hr1, one_pow, mul_one, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_lb
    have hpow_div : (1 / 2 : ℝ) ^ (k_hi + 1 - k_lo) < η := by
      have h1 : (1 / 2 : ℝ) ^ (k_hi + 1) =
          (1 / 2 : ℝ) ^ (k_hi + 1 - k_lo) * (1 / 2 : ℝ) ^ k_lo := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hK_η : K * η ^ ((2 : ℝ) / (2 - 1)) ≤ (δ_lo / 4) * η := by
        rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two]
        exact ((mul_le_mul_of_nonneg_left (hη_le.trans ((min_le_right _ _).trans
          (min_le_left _ _))) (mul_pos hK hη_pos).le).trans' (le_of_eq (by ring))).trans_eq
          (by field_simp [hK.ne'])
      have hmul := mul_le_mul_of_nonneg_left hk_lo_gt (by positivity :
        0 ≤ (1 / 2 : ℝ) ^ (k_hi + 1 - k_lo))
      rw [mul_comm ((1 / 2 : ℝ) ^ (k_hi + 1 - k_lo)) _, ← h1] at hmul
      exact lt_of_mul_lt_mul_left (hmul.trans_lt (hk_hi_lt.trans_le hK_η))
        (div_pos hδ_lo (by norm_num)).le
    have hcard_lb : Real.log (1 / η) / Real.log 2 < ((k_hi + 1 - k_lo : ℕ) : ℝ) := by
      have h1 := Real.log_lt_log (by positivity) hpow_div
      rw [Real.log_pow, one_div, Real.log_inv] at h1
      rw [div_lt_iff₀ hlog2, one_div, Real.log_inv]; linarith
    exact ((mul_le_mul_of_nonneg_right hcard_lb.le (by positivity :
      0 ≤ 1 / (18 * C ^ 2) / η ^ 2)).trans' (le_of_eq (by ring))).trans hsum_lb
  · have hlt := lt_of_le_of_ne (not_lt.mp hgt) heq; rw [bouncingPhaseScale_lt_two hlt]
    have h1 := Finset.single_le_sum (fun k _ ↦ by positivity : ∀ k ∈ Finset.Icc k_lo k_hi,
      0 ≤ (1 / (18 * C ^ 2)) * r ^ k / η ^ 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have h2k_gt : 1 / (2 * K * η ^ (b / (b - 1))) < (2 : ℝ) ^ k_hi := (div_lt_iff₀
      (by positivity)).mpr <| by
        have h1_eq : (2 : ℝ) ^ k_hi * (1 / 2 : ℝ) ^ (k_hi + 1) = 1 / 2 := by
          rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
        linarith [mul_lt_mul_of_pos_left hk_hi_lt (pow_pos zero_lt_two k_hi)]
    have hrk_gt : (2 * K) ^ (1 - 2 / b) * η ^ (2 - b / (b - 1)) ≤ r ^ k_hi := by
      rw [rpow_pow_comm zero_le_two k_hi]
      exact (inv_mul_rpow_eq (by positivity : 0 < 2 * K) hη_pos hb0.ne' hb_sub.ne').symm.trans_le
        (Real.rpow_le_rpow (by positivity) (h2k_gt.le.trans_eq (by ring))
          (sub_nonneg.mpr ((one_lt_div hb0).mpr hlt).le))
    exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrk_gt
      (by positivity : 0 ≤ 1 / (18 * C ^ 2))) (sq_nonneg η)).trans'
      (le_of_eq (by rw [rpow_two_sub_eq hη_pos]; field_simp [hη_pos.ne']))).trans (h1.trans hsum_lb)

end BouncingPhase

end Papers.arxiv_2212_07469

end
end
