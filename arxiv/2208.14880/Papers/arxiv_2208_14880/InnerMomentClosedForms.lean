module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Beiner, Nancy Mae Eagles, William
   Verreault, Runyue Wang, "A counterexample to symmetry of $L^p$ norms of eigenfunctions",
   arXiv:2208.14880 (v1), https://arxiv.org/abs/2208.14880. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2208_14880.TorusIntegralReduction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Closed-Form Inner Moments and `[0, 1 / 6]` Moment Split (`p ≤ 4`)

This module derives exact closed-form evaluations for the reduced 3-torus inner angular moments
`Papers.arxiv_2208_14880.innerPosMoment`, `Papers.arxiv_2208_14880.innerTotalMoment`, and
`Papers.arxiv_2208_14880.innerNegMoment` for `p ≤ 4`, together with the exact `[0, 1 / 6]`
integrals of `innerTotalMoment p` and the `[0, 1 / 6]` / `[1 / 6, 1 / 2]` decompositions of
`∫ (-ψ)^p ∂counterexampleNegMeasure` for `p = 2, 3, 4`.

## Main declarations

* `Papers.arxiv_2208_14880.innerPosMoment_eq_zero_of_le`,
  `Papers.arxiv_2208_14880.innerPosMoment_eq_closedForm`,
  `Papers.arxiv_2208_14880.innerTotalMoment_eq_innerPolyP`,
  `Papers.arxiv_2208_14880.innerNegMoment_eq_sub`: exact closed-form evaluations of the inner
  moments for `p ≤ 4`.
* `Papers.arxiv_2208_14880.two_mul_integral_innerTotalMoment_two`,
  `Papers.arxiv_2208_14880.two_mul_integral_neg_innerTotalMoment_three`,
  `Papers.arxiv_2208_14880.two_mul_integral_innerTotalMoment_four`,
  `Papers.arxiv_2208_14880.integral_neg_pow_two_eq`,
  `Papers.arxiv_2208_14880.integral_neg_pow_three_eq`,
  `Papers.arxiv_2208_14880.integral_neg_pow_four_eq`: exact `[0, 1 / 6]` integrals and split
  negative-moment formulas for `p = 2, 3, 4`.

## Source correspondence

* `main.tex` (Section 3, `lem:estimates`): closed-form inner
  moments for `0 ≤ p ≤ 4` and exact `[0, 1 / 6]` reduction of the negative-part moments for
  `p = 2, 3, 4`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_14880

open Filter MeasureTheory Set TauCeti UnitAddTorus
open scoped Real Topology

/-! ### Closed-Form Inner Moment Evaluations (`p ≤ 4`) -/

section ClosedForms

private def cosPowAnti (k : ℕ) (θ : ℝ) : ℝ :=
  match k with
  | 0 => θ | 1 => Real.sin θ | 2 => θ / 2 + Real.cos θ * Real.sin θ / 2
  | 3 => 2 / 3 * Real.sin θ + Real.cos θ ^ 2 * Real.sin θ / 3
  | 4 => 3 / 8 * θ + 3 / 8 * Real.cos θ * Real.sin θ + Real.cos θ ^ 3 * Real.sin θ / 4 | _ => 0

private lemma hasDerivAt_cosPowAnti {k : ℕ} (hk : k ≤ 4) (θ : ℝ) :
    HasDerivAt (cosPowAnti k) (Real.cos θ ^ k) θ := by
  have hc := Real.hasDerivAt_cos θ; have hs := Real.hasDerivAt_sin θ
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rcases k with _ | _ | _ | _ | _ | k
  · exact ((hasDerivAt_id' θ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)
  · exact (hs.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  · refine (((hasDerivAt_id' θ).div_const 2).add ((hc.mul hs).div_const 2)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [neg_mul]; rw [← pow_two, hsin2]; ring
  · refine ((hs.const_mul (2 / 3)).add (((hc.pow 2).mul hs).div_const 3)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_neg]
    rw [show -(2 * Real.cos θ * Real.sin θ) * Real.sin θ =
      -2 * Real.cos θ * Real.sin θ ^ 2 by ring, hsin2]; ring
  · refine ((((hasDerivAt_id' θ).const_mul (3 / 8)).add ((hc.mul hs).const_mul (3 / 8))).add
      (((hc.pow 3).mul hs).div_const 4)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        simp only [cosPowAnti, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, mul_neg]
    rw [show (3 - 1 : ℕ) = 2 by rfl, show -Real.sin θ * Real.sin θ = -(Real.sin θ ^ 2) by ring,
      show -(3 * Real.cos θ ^ 2 * Real.sin θ) * Real.sin θ =
        -3 * Real.cos θ ^ 2 * Real.sin θ ^ 2 by ring, hsin2]; ring
  · omega

private def linCosPowAnti (p : ℕ) (a b t : ℝ) : ℝ :=
  match p with
  | 0 => cosPowAnti 0 t | 1 => a * cosPowAnti 1 t - b * cosPowAnti 0 t
  | 2 => a ^ 2 * cosPowAnti 2 t - 2 * a * b * cosPowAnti 1 t + b ^ 2 * cosPowAnti 0 t
  | 3 => a ^ 3 * cosPowAnti 3 t - 3 * a ^ 2 * b * cosPowAnti 2 t +
      3 * a * b ^ 2 * cosPowAnti 1 t - b ^ 3 * cosPowAnti 0 t
  | 4 => a ^ 4 * cosPowAnti 4 t - 4 * a ^ 3 * b * cosPowAnti 3 t +
      6 * a ^ 2 * b ^ 2 * cosPowAnti 2 t - 4 * a * b ^ 3 * cosPowAnti 1 t +
      b ^ 4 * cosPowAnti 0 t
  | _ => 0

private lemma integral_linear_cos_pow_zero_to {p : ℕ} (hp : p ≤ 4) (a b t : ℝ) :
    ∫ θ in (0 : ℝ)..t, (a * Real.cos θ - b) ^ p = linCosPowAnti p a b t := by
  have hd : ∀ θ : ℝ, HasDerivAt (linCosPowAnti p a b) ((a * Real.cos θ - b) ^ p) θ := fun θ ↦ by
    have d (k) (hk : k ≤ 4) := hasDerivAt_cosPowAnti hk θ
    have h0 := d 0 (by norm_num); have h1 := d 1 (by norm_num); have h2 := d 2 (by norm_num)
    have h3 := d 3 (by norm_num); have h4 := d 4 (by norm_num)
    rcases p with _ | _ | _ | _ | _ | p
    · exact (h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    · exact (((h1.const_mul a).sub (h0.const_mul b)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    · exact ((((h2.const_mul (a ^ 2)).sub (h1.const_mul (2 * a * b))).add
        (h0.const_mul (b ^ 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    · exact (((((h3.const_mul (a ^ 3)).sub (h2.const_mul (3 * a ^ 2 * b))).add
        (h1.const_mul (3 * a * b ^ 2))).sub (h0.const_mul (b ^ 3))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    · exact ((((((h4.const_mul (a ^ 4)).sub (h3.const_mul (4 * a ^ 3 * b))).add
        (h2.const_mul (6 * a ^ 2 * b ^ 2))).sub (h1.const_mul (4 * a * b ^ 3))).add
        (h0.const_mul (b ^ 4))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    · omega
  have h0 : linCosPowAnti p a b 0 = 0 := by
    rcases p with _ | _ | _ | _ | _ | p <;> simp [linCosPowAnti, cosPowAnti]
  have hint : IntervalIntegrable (fun θ ↦ (a * Real.cos θ - b) ^ p) volume 0 t :=
    (Continuous.pow ((continuous_const.mul Real.continuous_cos).sub continuous_const)
      p).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ) hint
  rwa [h0, sub_zero] at hftc

/-- Vanishing of `innerPosMoment p v` when `2 sin(π v) ≤ 1 - 2 sin(π v)^2`. -/
theorem innerPosMoment_eq_zero_of_le (p : ℕ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hle : 2 * Real.sin (π * v) ≤ 1 - 2 * Real.sin (π * v) ^ 2) : innerPosMoment p v = 0 := by
  rw [innerPosMoment_def]
  have hs_nn := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hv.1)
    (by nlinarith [Real.pi_pos, hv.2])
  have hzero : ∫ θ in (0 : ℝ)..π,
      (if 0 < 2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v) then
        (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v)) ^ p else 0) = 0 := by
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun θ _ ↦ ?_)
    rw [cos_two_pi_eq v]
    have h1 := mul_le_mul_of_nonneg_left (Real.cos_le_one θ)
      (by linarith : 0 ≤ 2 * Real.sin (π * v))
    simp [not_lt.2 (sub_nonpos.2 (by linarith : 2 * Real.sin (π * v) * Real.cos θ ≤
      1 - 2 * Real.sin (π * v) ^ 2))]
  rw [hzero, mul_zero]

/-- Exact closed form of `innerPosMoment p v` for `p ≤ 4` on `v ∈ [0, 1 / 2]` when
`1 - 2 sin(π v)^2 < 2 sin(π v)`. -/
theorem innerPosMoment_eq_closedForm {p : ℕ} (hp : p ≤ 4) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hlt : 1 - 2 * Real.sin (π * v) ^ 2 < 2 * Real.sin (π * v)) :
    innerPosMoment p v =
      (innerPolyP p (2 * Real.sin (π * v)) (1 - 2 * Real.sin (π * v) ^ 2) *
          Real.arccos ((1 - 2 * Real.sin (π * v) ^ 2) / (2 * Real.sin (π * v))) +
        innerPolyQ p (2 * Real.sin (π * v)) (1 - 2 * Real.sin (π * v) ^ 2) *
          Real.sin (Real.arccos ((1 - 2 * Real.sin (π * v) ^ 2) / (2 * Real.sin (π * v))))) /
        π := by
  set s := Real.sin (π * v); set a := 2 * s; set b := 1 - 2 * s ^ 2
  have hs_nn : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hv.1) (by nlinarith [Real.pi_pos, hv.2])
  have hs_le : s ≤ 1 := Real.sin_le_one (π * v)
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le hs_nn with h0 | hpos
    · exfalso; dsimp only [a, b] at hlt; rw [← h0] at hlt; linarith
    · dsimp only [a]; linarith
  have hlt1 : b / a < 1 := (div_lt_one ha_pos).2 hlt
  have hgt_neg1 : -1 < b / a := by rw [lt_div_iff₀ ha_pos]; dsimp only [a, b]; nlinarith
  set θ₀ := Real.arccos (b / a)
  have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.2 hlt1
  have hθ₀_lt_pi : θ₀ < π := Real.arccos_lt_pi.2 hgt_neg1
  have hcos_mul : a * Real.cos θ₀ = b := by
    rw [Real.cos_arccos hgt_neg1.le hlt1.le]; exact mul_div_cancel₀ b ha_pos.ne'
  let f : ℝ → ℝ := fun θ ↦ if 0 < a * Real.cos θ - Real.cos (2 * π * v) then
    (a * Real.cos θ - Real.cos (2 * π * v)) ^ p else 0
  have hf_sub (c d : ℝ) (hcd : c ≤ d) (hc : 0 ≤ c) (hd : d ≤ π) : IntervalIntegrable f volume c d :=
    (slice_integrable_pos p v).mono_set (by
      rw [Set.uIcc_of_le hcd, Set.uIcc_of_le Real.pi_pos.le]; exact Set.Icc_subset_Icc hc hd)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hf_sub 0 θ₀ hθ₀_pos.le le_rfl hθ₀_lt_pi.le)
    (hf_sub θ₀ π hθ₀_lt_pi.le hθ₀_pos.le le_rfl)).symm
  have hzero2 : ∫ θ in θ₀..π, f θ = 0 := by
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun θ hθ ↦ ?_)
    rw [Set.uIoc_of_le hθ₀_lt_pi.le] at hθ
    have hlt_cos := Real.strictAntiOn_cos ⟨hθ₀_pos.le, hθ₀_lt_pi.le⟩
      ⟨hθ₀_pos.le.trans hθ.1.le, hθ.2⟩ hθ.1
    have hmul := mul_lt_mul_of_pos_left hlt_cos ha_pos
    dsimp only [f]; rw [cos_two_pi_eq v]; simp [not_lt.2 (by linarith [hcos_mul] :
      a * Real.cos θ - (1 - 2 * Real.sin (π * v) ^ 2) ≤ 0)]
  have hcongr1 : ∫ θ in (0 : ℝ)..θ₀, f θ = ∫ θ in (0 : ℝ)..θ₀, (a * Real.cos θ - b) ^ p := by
    refine intervalIntegral.integral_congr_Ioo_of_le hθ₀_pos.le fun θ hθ ↦ ?_
    have hgt_cos := Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le.trans hθ₀_lt_pi.le⟩
      ⟨hθ₀_pos.le, hθ₀_lt_pi.le⟩ hθ.2
    have hmul := mul_lt_mul_of_pos_left hgt_cos ha_pos
    have hpos : 0 < a * Real.cos θ - (1 - 2 * Real.sin (π * v) ^ 2) := by linarith [hcos_mul]
    dsimp only [f]; rw [cos_two_pi_eq v]; simp only [hpos, ↓reduceIte]; rfl
  have heval : ∫ θ in (0 : ℝ)..θ₀, (a * Real.cos θ - b) ^ p =
      innerPolyP p a b * θ₀ + innerPolyQ p a b * Real.sin θ₀ := by
    rw [integral_linear_cos_pow_zero_to hp a b θ₀, ← hcos_mul]
    rcases p with _ | _ | _ | _ | _ | p <;>
      (simp only [linCosPowAnti, cosPowAnti, innerPolyP_def, innerPolyQ_def]; ring)
  rw [innerPosMoment_def]; change (1 / π) * ∫ θ in (0 : ℝ)..π, f θ = _
  rw [hsplit, hzero2, add_zero, hcongr1, heval]; ring

/-- Exact closed form of `innerTotalMoment p v` for `p ≤ 4`. -/
theorem innerTotalMoment_eq_innerPolyP {p : ℕ} (hp : p ≤ 4) (v : ℝ) :
    innerTotalMoment p v = innerPolyP p (2 * Real.sin (π * v)) (1 - 2 * Real.sin (π * v) ^ 2) := by
  rw [innerTotalMoment_def]
  set a := 2 * Real.sin (π * v); set b := 1 - 2 * Real.sin (π * v) ^ 2
  rw [intervalIntegral.integral_congr fun θ _ ↦ by rw [cos_two_pi_eq v]]
  have hpi : ∫ θ in (0 : ℝ)..π, (a * Real.cos θ - b) ^ p = π * innerPolyP p a b := by
    rw [integral_linear_cos_pow_zero_to hp a b π]
    rcases p with _ | _ | _ | _ | _ | p
    · simp [linCosPowAnti, cosPowAnti, innerPolyP_def]
    · simp [linCosPowAnti, cosPowAnti, innerPolyP_def, Real.sin_pi]; ring
    · simp [linCosPowAnti, cosPowAnti, innerPolyP_def, Real.sin_pi]; ring
    · simp [linCosPowAnti, cosPowAnti, innerPolyP_def, Real.sin_pi]; ring
    · simp [linCosPowAnti, cosPowAnti, innerPolyP_def, Real.sin_pi]; ring
    · omega
  rw [hpi, ← mul_assoc, one_div_mul_cancel Real.pi_ne_zero, one_mul]

/-- Relation between `innerNegMoment p`, `innerTotalMoment p`, and `innerPosMoment p` for
`1 ≤ p`. -/
theorem innerNegMoment_eq_sub {p : ℕ} (hp : 1 ≤ p) (v : ℝ) :
    innerNegMoment p v = if p % 2 = 0 then innerTotalMoment p v - innerPosMoment p v
      else innerPosMoment p v - innerTotalMoment p v := by
  have hp0 : p ≠ 0 := by omega
  rw [innerNegMoment_def, innerTotalMoment_def, innerPosMoment_def]
  have hneg_ite (s : ℝ) : (if s < 0 then (-s) ^ p else 0) =
      if p % 2 = 0 then s ^ p - (if 0 < s then s ^ p else 0)
      else (if 0 < s then s ^ p else 0) - s ^ p := by
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · simp only [hlt, not_lt.2 hlt.le, ↓reduceIte, sub_zero, zero_sub]
      split_ifs with hev
      · exact (Nat.even_iff.2 hev).neg_pow s
      · exact (Nat.not_even_iff_odd.1 fun h ↦ hev (Nat.even_iff.1 h)).neg_pow s
    · split_ifs <;> simp [hp0]
    · simp only [hgt, not_lt.2 hgt.le, ↓reduceIte, sub_self]; split_ifs <;> rfl
  split_ifs with heven
  · rw [← mul_sub, ← intervalIntegral.integral_sub (slice_integrable_total p v)
      (slice_integrable_pos p v)]
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by
      simpa [heven] using hneg_ite (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v))
  · rw [← mul_sub, ← intervalIntegral.integral_sub (slice_integrable_pos p v)
      (slice_integrable_total p v)]
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by
      simpa [heven] using hneg_ite (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v))

end ClosedForms

/-! ### Exact `[0, 1 / 6]` Total Moment Integrals and Split Neg-Moment Identities (`p = 2, 3, 4`) -/

section ExactZeroToSixth

private lemma int_cos_two_pi (k : ℕ) :
    IntervalIntegrable (fun v ↦ Real.cos (2 * (k : ℝ) * π * v)) volume 0 (1 / 6) :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (1 / 6)

private lemma integral_cos_two_mul_nat_pi_zero_sixth {k : ℕ} (hk : k ≠ 0) :
    ∫ v in (0 : ℝ)..(1 / 6), Real.cos (2 * (k : ℝ) * π * v) =
      Real.sin ((k : ℝ) * π / 3) / (2 * (k : ℝ) * π) := by
  have hc_ne : 2 * (k : ℝ) * π ≠ 0 := by positivity
  let G : ℝ → ℝ := fun v ↦ Real.sin (2 * (k : ℝ) * π * v) / (2 * (k : ℝ) * π)
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) (1 / 6),
      HasDerivAt G (Real.cos (2 * (k : ℝ) * π * v)) v := fun v _ ↦ by
    have hd := ((Real.hasDerivAt_sin (2 * (k : ℝ) * π * v)).comp v
      ((hasDerivAt_id' v).const_mul (2 * (k : ℝ) * π))).div_const (2 * (k : ℝ) * π)
    refine hd.congr_deriv ?_
    change Real.cos (2 * (k : ℝ) * π * v) * (2 * (k : ℝ) * π * 1) / (2 * (k : ℝ) * π) = _
    field_simp [hc_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (int_cos_two_pi k)]
  simp only [G, mul_zero, Real.sin_zero, zero_div, sub_zero]; congr 2; ring

private lemma cos_sq_eq (x : ℝ) : Real.cos x ^ 2 = 1 / 2 + 1 / 2 * Real.cos (2 * x) := by
  linarith [Real.cos_two_mul' x, Real.sin_sq_add_cos_sq x]

private lemma cos_cube_eq (x : ℝ) :
    Real.cos x ^ 3 = 3 / 4 * Real.cos x + 1 / 4 * Real.cos (3 * x) := by
  linarith [Real.cos_three_mul x]

private lemma cos_fourth_eq (x : ℝ) :
    Real.cos x ^ 4 = 3 / 8 + 1 / 2 * Real.cos (2 * x) + 1 / 8 * Real.cos (4 * x) := by
  have h1 := cos_sq_eq x; have h2 := cos_sq_eq (2 * x)
  rw [show 2 * (2 * x) = 4 * x by ring] at h2
  rw [show Real.cos x ^ 4 = (Real.cos x ^ 2) ^ 2 by ring, h1]; nlinarith

private lemma two_mul_integral_fourierCos_zero_sixth (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    2 * ∫ v in (0 : ℝ)..(1 / 6),
        ((((c₀ + c₁ * Real.cos (2 * π * v)) + c₂ * Real.cos (4 * π * v)) +
          c₃ * Real.cos (6 * π * v)) + c₄ * Real.cos (8 * π * v)) =
      c₀ / 3 + (c₁ / 2 + c₂ / 4 - c₄ / 8) * Real.sqrt 3 / π := by
  have hrew : (fun v : ℝ ↦ ((((c₀ + c₁ * Real.cos (2 * π * v)) + c₂ * Real.cos (4 * π * v)) +
        c₃ * Real.cos (6 * π * v)) + c₄ * Real.cos (8 * π * v))) = fun v ↦
      ((((c₀ + c₁ * Real.cos (2 * (1 : ℕ) * π * v)) + c₂ * Real.cos (2 * (2 : ℕ) * π * v)) +
        c₃ * Real.cos (2 * (3 : ℕ) * π * v)) + c₄ * Real.cos (2 * (4 : ℕ) * π * v)) := by
    ext v; norm_num
  have hi1 := (int_cos_two_pi 1).const_mul c₁; have hi2 := (int_cos_two_pi 2).const_mul c₂
  have hi3 := (int_cos_two_pi 3).const_mul c₃; have hi4 := (int_cos_two_pi 4).const_mul c₄
  have hs2 : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hs4 : Real.sin (4 * π / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * π / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  rw [hrew,
    intervalIntegral.integral_add (((intervalIntegrable_const.add hi1).add hi2).add hi3) hi4,
    intervalIntegral.integral_add ((intervalIntegrable_const.add hi1).add hi2) hi3,
    intervalIntegral.integral_add (intervalIntegrable_const.add hi1) hi2,
    intervalIntegral.integral_add intervalIntegrable_const hi1, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_two_mul_nat_pi_zero_sixth (by norm_num),
    integral_cos_two_mul_nat_pi_zero_sixth (by norm_num),
    integral_cos_two_mul_nat_pi_zero_sixth (by norm_num),
    integral_cos_two_mul_nat_pi_zero_sixth (by norm_num)]
  norm_num [Real.sin_pi_div_three, hs2, show (3 : ℝ) * π / 3 = π by ring, Real.sin_pi, hs4]; ring

private lemma two_sin_pi_sq (v : ℝ) :
    (2 * Real.sin (π * v)) ^ 2 = 2 - 2 * Real.cos (2 * π * v) := by rw [cos_two_pi_eq v]; ring

/-- Exact `[0, 1 / 6]` integral for `2 * ∫ innerTotalMoment 2`. -/
theorem two_mul_integral_innerTotalMoment_two :
    2 * ∫ v in (0 : ℝ)..(1 / 6), innerTotalMoment 2 v = 1 / 2 - 3 * Real.sqrt 3 / (8 * π) := by
  have heq : (fun v ↦ innerTotalMoment 2 v) = fun v ↦
      ((((3 / 2 : ℝ) + (-1) * Real.cos (2 * π * v)) + (1 / 2) * Real.cos (4 * π * v)) +
        0 * Real.cos (6 * π * v)) + 0 * Real.cos (8 * π * v) := by
    ext v; rw [innerTotalMoment_eq_innerPolyP (by norm_num)]
    change (2 * Real.sin (π * v)) ^ 2 / 2 + (1 - 2 * Real.sin (π * v) ^ 2) ^ 2 = _
    rw [← cos_two_pi_eq v, two_sin_pi_sq]
    have h2 := cos_sq_eq (2 * π * v)
    rw [show 2 * (2 * π * v) = 4 * π * v by ring] at h2; rw [h2]; ring
  rw [heq, two_mul_integral_fourierCos_zero_sixth]; ring

/-- Exact `[0, 1 / 6]` integral for `2 * ∫ (-innerTotalMoment 3)`. -/
theorem two_mul_integral_neg_innerTotalMoment_three :
    2 * ∫ v in (0 : ℝ)..(1 / 6), (-innerTotalMoment 3 v) = -1 / 2 + 3 * Real.sqrt 3 / (2 * π) := by
  have heq : (fun v ↦ -innerTotalMoment 3 v) = fun v ↦
      ((((-(3 / 2 : ℝ)) + (15 / 4) * Real.cos (2 * π * v)) +
        (-(3 / 2)) * Real.cos (4 * π * v)) + (1 / 4) * Real.cos (6 * π * v)) +
        0 * Real.cos (8 * π * v) := by
    ext v; rw [innerTotalMoment_eq_innerPolyP (by norm_num)]
    change -(-3 / 2 * (2 * Real.sin (π * v)) ^ 2 * (1 - 2 * Real.sin (π * v) ^ 2) -
        (1 - 2 * Real.sin (π * v) ^ 2) ^ 3) = _
    rw [← cos_two_pi_eq v, two_sin_pi_sq]
    have h2 := cos_sq_eq (2 * π * v); have h3 := cos_cube_eq (2 * π * v)
    rw [show 2 * (2 * π * v) = 4 * π * v by ring] at h2
    rw [show 3 * (2 * π * v) = 6 * π * v by ring] at h3; rw [h3]; linarith
  rw [heq, two_mul_integral_fourierCos_zero_sixth]; ring

/-- Exact `[0, 1 / 6]` integral for `2 * ∫ innerTotalMoment 4`. -/
theorem two_mul_integral_innerTotalMoment_four :
    2 * ∫ v in (0 : ℝ)..(1 / 6), innerTotalMoment 4 v = 15 / 8 - 173 * Real.sqrt 3 / (64 * π) := by
  have heq : (fun v ↦ innerTotalMoment 4 v) = fun v ↦
      ((((45 / 8 : ℝ) + (-(15 / 2)) * Real.cos (2 * π * v)) +
        (17 / 4) * Real.cos (4 * π * v)) + (-(3 / 2)) * Real.cos (6 * π * v)) +
        (1 / 8) * Real.cos (8 * π * v) := by
    ext v; rw [innerTotalMoment_eq_innerPolyP (by norm_num)]
    change 3 / 8 * (2 * Real.sin (π * v)) ^ 4 +
        3 * (2 * Real.sin (π * v)) ^ 2 * (1 - 2 * Real.sin (π * v) ^ 2) ^ 2 +
        (1 - 2 * Real.sin (π * v) ^ 2) ^ 4 = _
    rw [← cos_two_pi_eq v,
      show (2 * Real.sin (π * v)) ^ 4 = ((2 * Real.sin (π * v)) ^ 2) ^ 2 by ring, two_sin_pi_sq]
    have h2 := cos_sq_eq (2 * π * v); have h3 := cos_cube_eq (2 * π * v)
    have h4 := cos_fourth_eq (2 * π * v)
    rw [show 2 * (2 * π * v) = 4 * π * v by ring] at h2 h4
    rw [show 3 * (2 * π * v) = 6 * π * v by ring] at h3
    rw [show 4 * (2 * π * v) = 8 * π * v by ring] at h4; ring_nf at *; linarith
  rw [heq, two_mul_integral_fourierCos_zero_sixth]; ring

private lemma intervalIntegrable_innerNegMoment_zero_sixth (p : ℕ) :
    IntervalIntegrable (innerNegMoment p) volume 0 (1 / 6) := by
  let Ψ : ℝ → ℝ := fun x ↦ if x < 0 then (-x) ^ p else 0
  have hΨ_meas : Measurable Ψ :=
    (by fun_prop : Measurable fun x : ℝ ↦ (-x) ^ p).ite measurableSet_Iio measurable_const
  refine intervalIntegrable_of_measurable_bounded (C := (3 : ℝ) ^ p)
    (stronglyMeasurable_intervalIntegral_pi hΨ_meas).measurable (fun v ↦ ?_) 0 (1 / 6)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := π)
    (C := (3 : ℝ) ^ p) (f := fun θ ↦ Ψ (2 * Real.sin (π * v) * Real.cos θ - Real.cos (2 * π * v)))
    fun θ _ ↦ by
      rw [Real.norm_eq_abs]; dsimp only [Ψ]; split_ifs with h
      · have hnn := neg_nonneg.2 h.le; rw [abs_of_nonneg (pow_nonneg hnn p)]
        exact pow_le_pow_left₀ hnn (by linarith [(sin_cos_mem_Icc v θ).1]) p
      · rw [abs_zero]; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 Real.pi_pos.le), sub_zero] at hle
  calc 1 / π * |∫ θ in (0 : ℝ)..π, _| ≤ 1 / π * ((3 : ℝ) ^ p * π) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (3 : ℝ) ^ p := by field_simp [Real.pi_ne_zero]

private lemma intervalIntegrable_innerPosMoment_zero_sixth (p : ℕ) :
    IntervalIntegrable (innerPosMoment p) volume 0 (1 / 6) :=
  (intervalIntegrable_innerPosMoment p).mono_set (by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc le_rfl (by norm_num))

private lemma intervalIntegrable_innerTotalMoment_zero_sixth {p : ℕ} (hp : p ≤ 4) :
    IntervalIntegrable (innerTotalMoment p) volume 0 (1 / 6) := by
  rw [show innerTotalMoment p = fun v ↦
      innerPolyP p (2 * Real.sin (π * v)) (1 - 2 * Real.sin (π * v) ^ 2) from
    funext (innerTotalMoment_eq_innerPolyP hp)]
  rcases p with _ | _ | _ | _ | _ | p <;>
    (simp only [innerPolyP_def]; exact (by fun_prop : Continuous _).intervalIntegrable 0 (1 / 6))

private lemma integral_neg_pow_split {p : ℕ} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) :
    ∫ z, (-counterexamplePsi z) ^ (p : ℝ) ∂counterexampleNegMeasure =
      (if p % 2 = 0 then (2 * ∫ v in (0 : ℝ)..(1 / 6), innerTotalMoment p v) -
          (2 * ∫ v in (0 : ℝ)..(1 / 6), innerPosMoment p v)
      else (2 * ∫ v in (0 : ℝ)..(1 / 6), (-innerTotalMoment p v)) +
          (2 * ∫ v in (0 : ℝ)..(1 / 6), innerPosMoment p v)) +
        (2 * ∫ v in (1 / 6)..(1 / 2), innerNegMoment p v) := by
  rw [integral_neg_pow_eq p, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_innerNegMoment_zero_sixth p) (intervalIntegrable_innerNegMoment p)]
  have hi_tot := intervalIntegrable_innerTotalMoment_zero_sixth hp4
  have hi_pos := intervalIntegrable_innerPosMoment_zero_sixth p
  split_ifs with heven
  · rw [show ∫ v in (0 : ℝ)..(1 / 6), innerNegMoment p v = (∫ v in (0 : ℝ)..(1 / 6),
        innerTotalMoment p v) - ∫ v in (0 : ℝ)..(1 / 6), innerPosMoment p v by
      rw [show (fun v ↦ innerNegMoment p v) = fun v ↦ innerTotalMoment p v - innerPosMoment p v by
          ext v; rw [innerNegMoment_eq_sub hp1]; simp only [heven, ↓reduceIte],
        intervalIntegral.integral_sub hi_tot hi_pos]]; ring
  · have hi_neg : IntervalIntegrable (fun v ↦ -innerTotalMoment p v) volume 0 (1 / 6) := hi_tot.neg
    rw [show ∫ v in (0 : ℝ)..(1 / 6), innerNegMoment p v = (∫ v in (0 : ℝ)..(1 / 6),
        (-innerTotalMoment p v)) + ∫ v in (0 : ℝ)..(1 / 6), innerPosMoment p v by
      rw [show (fun v ↦ innerNegMoment p v) =
          fun v ↦ (-innerTotalMoment p v) + innerPosMoment p v by
          ext v; rw [innerNegMoment_eq_sub hp1]; simp only [heven, ↓reduceIte]; ring,
        intervalIntegral.integral_add hi_neg hi_pos]]; ring

/-- Exact decomposition of `∫ (-ψ)^2 ∂counterexampleNegMeasure` into `[0, 1 / 6]` and
`[1 / 6, 1 / 2]` parts. -/
theorem integral_neg_pow_two_eq :
    ∫ z, (-counterexamplePsi z) ^ (2 : ℝ) ∂counterexampleNegMeasure =
      (1 / 2 - 3 * Real.sqrt 3 / (8 * π)) - (2 * ∫ v in (0 : ℝ)..(1 / 6), innerPosMoment 2 v) +
        (2 * ∫ v in (1 / 6)..(1 / 2), innerNegMoment 2 v) := by
  have h := integral_neg_pow_split (p := 2) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.reduceMod, ↓reduceIte] at h
  rw [h, two_mul_integral_innerTotalMoment_two]

/-- Exact decomposition of `∫ (-ψ)^3 ∂counterexampleNegMeasure` into `[0, 1 / 6]` and
`[1 / 6, 1 / 2]` parts. -/
theorem integral_neg_pow_three_eq :
    ∫ z, (-counterexamplePsi z) ^ (3 : ℝ) ∂counterexampleNegMeasure =
      (-1 / 2 + 3 * Real.sqrt 3 / (2 * π)) + (2 * ∫ v in (0 : ℝ)..(1 / 6), innerPosMoment 3 v) +
        (2 * ∫ v in (1 / 6)..(1 / 2), innerNegMoment 3 v) := by
  have h := integral_neg_pow_split (p := 3) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.reduceMod, one_ne_zero, ↓reduceIte] at h
  rw [h, two_mul_integral_neg_innerTotalMoment_three]

/-- Exact decomposition of `∫ (-ψ)^4 ∂counterexampleNegMeasure` into `[0, 1 / 6]` and
`[1 / 6, 1 / 2]` parts. -/
theorem integral_neg_pow_four_eq :
    ∫ z, (-counterexamplePsi z) ^ (4 : ℝ) ∂counterexampleNegMeasure =
      (15 / 8 - 173 * Real.sqrt 3 / (64 * π)) - (2 * ∫ v in (0 : ℝ)..(1 / 6), innerPosMoment 4 v) +
        (2 * ∫ v in (1 / 6)..(1 / 2), innerNegMoment 4 v) := by
  have h := integral_neg_pow_split (p := 4) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.reduceMod, ↓reduceIte] at h
  rw [h, two_mul_integral_innerTotalMoment_four]

end ExactZeroToSixth

end Papers.arxiv_2208_14880
