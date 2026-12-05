module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Martila, Stefan Groote, "Evaluation
   of the Gauss integral", arXiv:2202.12394 (v1), https://arxiv.org/abs/2202.12394, DOI:
   https://doi.org/10.3390/stats5020032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12394.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2202_12394.ApproximationsGrid
import Papers.arxiv_2202_12394.BasicConcepts
import Papers.arxiv_2202_12394.LeadingOrderBounds

/-!
# Certified Approximation Bounds and Empirical Counterexamples (Sections 3–5 & Appendix A)

This module proves the uniform Section 3/4 error bound
$\lvert P(t) - P(1.01, 1.23345, t) \rvert < 0.00024$ (`gauss.tex` Eq. (12) and Eq. (18)),
together with certified point counterexamples for the rounded empirical thresholds in
Section 5 (`gauss.tex` lines 276 and 321) and Appendix A (`gauss.tex` line 424 at $N = 2$).

## Main declarations

- `Papers.«arxiv-2202.12394».abs_gaussProb_sub_gaussApprox2_lt`
- `Papers.«arxiv-2202.12394».not_abs_gaussProb_sub_gaussApproxHalfStep_le`
- `Papers.«arxiv-2202.12394».not_abs_gaussProb_sub_gaussApprox4_le`
- `Papers.«arxiv-2202.12394».not_abs_upperBoundaryDelta_two_one_lt`
-/

public section

namespace Papers.arxiv_2202_12394

open MeasureTheory ProbabilityTheory Real Set

/-! ### Auxiliary inequalities and derivatives for Eq. (12) / Eq. (18) -/

private lemma nat_div_le_real_div (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
    exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_le_nat_ceil_div {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h1 := Nat.div_add_mod (a + b - 1) b
  rw [Nat.mul_comm b] at h1
  have h2 := Nat.mod_lt (a + b - 1) hb
  exact_mod_cast (by omega : a ≤ (a + b - 1) / b * b)

private lemma nat_ceil_div_two_ge (a : ℕ) : (a : ℝ) / 2 ≤ (((a + 1) / 2 : ℕ) : ℝ) := by
  simpa using real_div_le_nat_ceil_div (a := a) (b := 2) zero_lt_two

private lemma k1_sq_eq : (1.01 : ℝ) ^ 2 = (eq14K1Num : ℝ) / eq14K1Den := by
  rw [eq14K1Num_def, eq14K1Den_def]; norm_num

private lemma k2_sq_eq : (1.23345 : ℝ) ^ 2 = (eq14K2Num : ℝ) / eq14K2Den := by
  rw [eq14K2Num_def, eq14K2Den_def]; norm_num

private lemma gaussApprox2_sq_pos {s : ℝ} (hs : 0 < s) :
    0 < 1 - (1 / 2 : ℝ) * (Real.exp (-(1.01 : ℝ) ^ 2 * s ^ 2 / 2) +
      Real.exp (-(1.23345 : ℝ) ^ 2 * s ^ 2 / 2)) := by
  have h1 : Real.exp (-(1.01 : ℝ) ^ 2 * s ^ 2 / 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hs])
  have h2 : Real.exp (-(1.23345 : ℝ) ^ 2 * s ^ 2 / 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hs])
  linarith

private lemma gaussApprox2_pos {s : ℝ} (hs : 0 < s) :
    0 < gaussApprox2 1.01 1.23345 s := by
  rw [gaussApprox2_def]
  exact Real.sqrt_pos.mpr (gaussApprox2_sq_pos hs)

private lemma hasDerivAt_gaussApprox2 {s : ℝ} (hs : 0 < s) :
    HasDerivAt (gaussApprox2 1.01 1.23345)
      (s * ((1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * s ^ 2 / 2) +
        (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * s ^ 2 / 2)) /
        (4 * gaussApprox2 1.01 1.23345 s)) s := by
  have hexp : ∀ c : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x ^ 2 / 2))
      (-(c * s) * Real.exp (-c * s ^ 2 / 2)) s := by
    intro c
    have hlin : HasDerivAt (fun x : ℝ ↦ -c * x ^ 2 / 2) (-(c * s)) s := by
      simpa using (((hasDerivAt_pow 2 s).const_mul (-c)).div_const 2).congr_deriv (by ring)
    exact hlin.exp.congr_deriv (by ring)
  have hrad : HasDerivAt (fun x : ℝ ↦ 1 - (1 / 2 : ℝ) *
      (Real.exp (-(1.01 : ℝ) ^ 2 * x ^ 2 / 2) + Real.exp (-(1.23345 : ℝ) ^ 2 * x ^ 2 / 2)))
      ((1 / 2 : ℝ) * s * ((1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * s ^ 2 / 2) +
        (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * s ^ 2 / 2))) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (((hexp ((1.01 : ℝ) ^ 2)).add
      (hexp ((1.23345 : ℝ) ^ 2))).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  have hsq := hrad.sqrt (gaussApprox2_sq_pos hs).ne'
  have hfn : gaussApprox2 1.01 1.23345 = fun x : ℝ ↦ Real.sqrt (1 - (1 / 2 : ℝ) *
      (Real.exp (-(1.01 : ℝ) ^ 2 * x ^ 2 / 2) +
        Real.exp (-(1.23345 : ℝ) ^ 2 * x ^ 2 / 2))) := by
    ext x; exact gaussApprox2_def 1.01 1.23345 x
  rw [hfn]
  exact hsq.congr_deriv (by ring)

private lemma antitoneOn_one_sub_exp_div_sq (c : ℝ) :
    AntitoneOn (fun s : ℝ ↦ (1 - Real.exp (-c * s ^ 2)) / s ^ 2) (Set.Ioi 0) := by
  have hderiv :
      ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-c * x ^ 2)) / x ^ 2)
        (2 * ((1 + c * s ^ 2) * Real.exp (-c * s ^ 2) - 1) / s ^ 3) s := by
    intro s hs
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hnum : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-c * x ^ 2))
        (2 * c * s * Real.exp (-c * s ^ 2)) s := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -c * x ^ 2) (-2 * c * s) s := by
        simpa using ((hasDerivAt_pow 2 s).const_mul (-c)).congr_deriv (by ring)
      exact ((hasDerivAt_const s (1 : ℝ)).sub hlin.exp).congr_deriv (by ring)
    have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    refine (hnum.div hden (pow_ne_zero 2 hs_pos.ne')).congr_deriv ?_
    field_simp [hs_pos.ne']
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  rw [interior_Ioi, mem_Ioi] at hs
  rw [(hderiv s hs).deriv]
  have hle : 1 + c * s ^ 2 ≤ Real.exp (c * s ^ 2) := by linarith [Real.add_one_le_exp (c * s ^ 2)]
  have hexp : (1 + c * s ^ 2) * Real.exp (-c * s ^ 2) ≤ 1 := by
    calc (1 + c * s ^ 2) * Real.exp (-c * s ^ 2)
        ≤ Real.exp (c * s ^ 2) * Real.exp (-c * s ^ 2) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show c * s ^ 2 + -c * s ^ 2 = 0 by ring, Real.exp_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private lemma monotoneOn_id_div_gaussApprox2 :
    MonotoneOn (fun s : ℝ ↦ s / gaussApprox2 1.01 1.23345 s) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := mem_Ioi.mp ha
  have hb_pos : 0 < b := mem_Ioi.mp hb
  have hAa := gaussApprox2_pos ha_pos
  have hAb := gaussApprox2_pos hb_pos
  have h1 := antitoneOn_one_sub_exp_div_sq ((1.01 : ℝ) ^ 2 / 2) ha hb hab
  have h2 := antitoneOn_one_sub_exp_div_sq ((1.23345 : ℝ) ^ 2 / 2) ha hb hab
  have hsq_le : gaussApprox2 1.01 1.23345 b ^ 2 / b ^ 2 ≤
      gaussApprox2 1.01 1.23345 a ^ 2 / a ^ 2 := by
    rw [gaussApprox2_def, gaussApprox2_def,
      Real.sq_sqrt (gaussApprox2_sq_pos hb_pos).le,
      Real.sq_sqrt (gaussApprox2_sq_pos ha_pos).le]
    have hB : (1 - (1 / 2 : ℝ) * (Real.exp (-(1.01 : ℝ) ^ 2 * b ^ 2 / 2) +
        Real.exp (-(1.23345 : ℝ) ^ 2 * b ^ 2 / 2))) / b ^ 2 =
        (1 / 2 : ℝ) * ((1 - Real.exp (-((1.01 : ℝ) ^ 2 / 2) * b ^ 2)) / b ^ 2 +
          (1 - Real.exp (-((1.23345 : ℝ) ^ 2 / 2) * b ^ 2)) / b ^ 2) := by ring
    have hA : (1 - (1 / 2 : ℝ) * (Real.exp (-(1.01 : ℝ) ^ 2 * a ^ 2 / 2) +
        Real.exp (-(1.23345 : ℝ) ^ 2 * a ^ 2 / 2))) / a ^ 2 =
        (1 / 2 : ℝ) * ((1 - Real.exp (-((1.01 : ℝ) ^ 2 / 2) * a ^ 2)) / a ^ 2 +
          (1 - Real.exp (-((1.23345 : ℝ) ^ 2 / 2) * a ^ 2)) / a ^ 2) := by ring
    rw [hB, hA]
    linarith
  have hratio_sq : (a / gaussApprox2 1.01 1.23345 a) ^ 2 ≤
      (b / gaussApprox2 1.01 1.23345 b) ^ 2 := by
    rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hAa 2) (pow_pos hAb 2)]
    rw [div_le_div_iff₀ (pow_pos hb_pos 2) (pow_pos ha_pos 2)] at hsq_le
    linarith
  have habs := sq_le_sq.mp hratio_sq
  rwa [abs_of_nonneg (div_nonneg ha_pos.le hAa.le),
    abs_of_nonneg (div_nonneg hb_pos.le hAb.le)] at habs

private lemma exp_k_bounds_of_approx {m : ℕ} (tNum tDen : ℕ) (hm : 0 < m) (htDen : 0 < tDen) :
    let t : ℝ := (tNum : ℝ) / tDen
    let e1 := eq14ExpNegBounds m (eq14K1Num * tNum * tNum) (2 * eq14K1Den * tDen * tDen)
    let e2 := eq14ExpNegBounds m (eq14K2Num * tNum * tNum) (2 * eq14K2Den * tDen * tDen)
    (e1.1 : ℝ) / eq14ScaleS ≤ Real.exp (-(1.01 : ℝ) ^ 2 * t ^ 2 / 2) ∧
      Real.exp (-(1.01 : ℝ) ^ 2 * t ^ 2 / 2) ≤ (e1.2 : ℝ) / eq14ScaleS ∧
      (e2.1 : ℝ) / eq14ScaleS ≤ Real.exp (-(1.23345 : ℝ) ^ 2 * t ^ 2 / 2) ∧
      Real.exp (-(1.23345 : ℝ) ^ 2 * t ^ 2 / 2) ≤ (e2.2 : ℝ) / eq14ScaleS := by
  intro t e1 e2
  have hu1 : -((eq14K1Num * tNum * tNum : ℕ) : ℝ) / (2 * eq14K1Den * tDen * tDen : ℕ) =
      -(1.01 : ℝ) ^ 2 * t ^ 2 / 2 := by dsimp [t]; rw [k1_sq_eq]; push_cast; ring
  have hu2 : -((eq14K2Num * tNum * tNum : ℕ) : ℝ) / (2 * eq14K2Den * tDen * tDen : ℕ) =
      -(1.23345 : ℝ) ^ 2 * t ^ 2 / 2 := by dsimp [t]; rw [k2_sq_eq]; push_cast; ring
  have hb1 := eq14ExpNegBounds_sound (p := eq14K1Num * tNum * tNum)
    (q := 2 * eq14K1Den * tDen * tDen) hm (by rw [eq14K1Den_def]; positivity)
  have hb2 := eq14ExpNegBounds_sound (p := eq14K2Num * tNum * tNum)
    (q := 2 * eq14K2Den * tDen * tDen) hm (by rw [eq14K2Den_def]; positivity)
  rw [← neg_div, hu1] at hb1
  rw [← neg_div, hu2] at hb2
  exact ⟨hb1.1, hb1.2, hb2.1, hb2.2⟩

private lemma sqrt_two_div_pi_eq :
    Real.sqrt (2 / Real.pi) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [eq_mul_inv_iff_mul_eq₀ hs.ne', ← Real.sqrt_mul (by positivity),
    show (2 / Real.pi) * (2 * Real.pi) = 2 ^ 2 by field_simp [Real.pi_pos.ne'],
    Real.sqrt_sq zero_le_two]

private lemma gaussProb_eq_sqrt_two_div_pi_mul_integral (t : ℝ) :
    gaussProb t = Real.sqrt (2 / Real.pi) * ∫ u in (0 : ℝ)..t, Real.exp (-u ^ 2 / 2) := by
  rw [gaussProb_eq_two_mul_integral_zero]
  have hcongr : (∫ x in (0 : ℝ)..t, stdNormalDensity x) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..t, Real.exp (-u ^ 2 / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ stdNormalDensity_apply x
  rw [hcongr, sqrt_two_div_pi_eq, mul_assoc]

/-! ### Certified interval soundness and uniform Eq. (12) / Eq. (18) bound -/

private lemma cast_sub_le_nat_sub (x y : ℕ) : (x : ℝ) - (y : ℝ) ≤ ((x - y : ℕ) : ℝ) := by
  by_cases h : y ≤ x
  · rw [Nat.cast_sub h]
  · have : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]; linarith

private lemma cast_sub_le_eq14AbsDiffNat (x y : ℕ) :
    (x : ℝ) - (y : ℝ) ≤ (eq14AbsDiffNat x y : ℝ) := by
  rw [eq14AbsDiffNat_def]
  split_ifs with h
  · rw [Nat.cast_sub h]
  · have : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast le_of_not_ge h
    rw [Nat.cast_sub (le_of_not_ge h)]; linarith

private lemma exp_neg_mul_sq_anti {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.exp (-c * v ^ 2 / 2) ≤ Real.exp (-c * u ^ 2 / 2) := by
  refine Real.exp_le_exp.mpr ?_
  have hsq : u ^ 2 ≤ v ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr huv) (add_nonneg (hu.trans huv) hu)]
  have hmul : -c * v ^ 2 ≤ -c * u ^ 2 := by
    simpa [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hsq hc)
  exact div_le_div_of_nonneg_right hmul zero_le_two

private lemma nat_div_scale_le (p q : ℕ) {y : ℝ} (h : (p : ℝ) / q ≤ y * eq14ScaleS) :
    ((p / q : ℕ) : ℝ) / eq14ScaleS ≤ y := by
  have hS : (0 : ℝ) < eq14ScaleS := by rw [eq14ScaleS_def]; positivity
  exact (div_le_div_of_nonneg_right ((nat_div_le_real_div p q).trans h) hS.le).trans_eq
    (mul_div_cancel_right₀ y hS.ne')

private lemma le_nat_ceil_scale (p q : ℕ) (hq : 0 < q) {y : ℝ} (h : y * eq14ScaleS ≤ (p : ℝ) / q) :
    y ≤ (((p + q - 1) / q : ℕ) : ℝ) / eq14ScaleS := by
  have hS : (0 : ℝ) < eq14ScaleS := by rw [eq14ScaleS_def]; positivity
  exact (mul_div_cancel_right₀ y hS.ne').symm.trans_le
    (div_le_div_of_nonneg_right (h.trans (real_div_le_nat_ceil_div hq)) hS.le)

private lemma scaled_floor_mul_le {num den e : ℕ} {c r : ℝ}
    (hc : 0 ≤ c) (hnum : (num : ℝ) / den ≤ c) (he : (e : ℝ) / eq14ScaleS ≤ r) :
    (((num * e) / den : ℕ) : ℝ) / eq14ScaleS ≤ c * r := by
  have hS : (0 : ℝ) < eq14ScaleS := by rw [eq14ScaleS_def]; positivity
  refine nat_div_scale_le (num * e) den ?_
  calc ((num * e : ℕ) : ℝ) / den = ((num : ℝ) / den) * e := by push_cast; ring
    _ ≤ c * (r * eq14ScaleS) := mul_le_mul hnum ((div_le_iff₀ hS).mp he) (by positivity) hc
    _ = (c * r) * eq14ScaleS := by ring

private lemma scaled_ceil_mul_ge {num den e : ℕ} {c r : ℝ} (hden : 0 < den)
    (hr : 0 ≤ r) (hnum : c ≤ (num : ℝ) / den) (he : r ≤ (e : ℝ) / eq14ScaleS) :
    c * r ≤ (((num * e + den - 1) / den : ℕ) : ℝ) / eq14ScaleS := by
  have hS : (0 : ℝ) < eq14ScaleS := by rw [eq14ScaleS_def]; positivity
  refine le_nat_ceil_scale (num * e) den hden ?_
  calc (c * r) * eq14ScaleS = c * (r * eq14ScaleS) := by ring
    _ ≤ ((num : ℝ) / den) * e :=
        mul_le_mul hnum ((le_div_iff₀ hS).mp he) (mul_nonneg hr hS.le) (by positivity)
    _ = ((num * e : ℕ) : ℝ) / den := by push_cast; ring

private lemma rad_lo_bound (t0 : ℝ) (lo hi rad s : ℕ)
    (hrad : rad = eq14ScaleS * eq14ScaleS - ((lo + hi + 1) / 2) * eq14ScaleS)
    (hlo : Real.exp (-(1.01 : ℝ) ^ 2 * t0 ^ 2 / 2) ≤ (lo : ℝ) / eq14ScaleS)
    (hhi : Real.exp (-(1.23345 : ℝ) ^ 2 * t0 ^ 2 / 2) ≤ (hi : ℝ) / eq14ScaleS)
    (hs : s * s ≤ rad) :
    (s : ℝ) / eq14ScaleS ≤ gaussApprox2 1.01 1.23345 t0 := by
  have hS_pos : (0 : ℝ) < (eq14ScaleS : ℝ) := by rw [eq14ScaleS_def]; positivity
  have hrad_le : (rad : ℝ) / (eq14ScaleS : ℝ) ^ 2 ≤
      1 - (1 / 2 : ℝ) * (Real.exp (-(1.01 : ℝ) ^ 2 * t0 ^ 2 / 2) +
        Real.exp (-(1.23345 : ℝ) ^ 2 * t0 ^ 2 / 2)) := by
    by_cases hsub : ((lo + hi + 1) / 2) * eq14ScaleS ≤ eq14ScaleS * eq14ScaleS
    · rw [hrad, Nat.cast_sub hsub]
      have hceil := div_le_div_of_nonneg_right (nat_ceil_div_two_ge (lo + hi)) hS_pos.le
      rw [show (((lo + hi : ℕ) : ℝ) / 2) / eq14ScaleS =
          ((lo : ℝ) + hi) / (2 * eq14ScaleS) by push_cast; ring] at hceil
      have hexp : (1 / 2 : ℝ) * (Real.exp (-(1.01 : ℝ) ^ 2 * t0 ^ 2 / 2) +
          Real.exp (-(1.23345 : ℝ) ^ 2 * t0 ^ 2 / 2)) ≤ ((lo : ℝ) + hi) / (2 * eq14ScaleS) := by
        have : (1 / 2 : ℝ) * ((lo : ℝ) / eq14ScaleS + (hi : ℝ) / eq14ScaleS) =
            ((lo : ℝ) + hi) / (2 * eq14ScaleS) := by ring
        linarith [hlo, hhi]
      have hcast : ((eq14ScaleS * eq14ScaleS : ℕ) -
          (((lo + hi + 1) / 2) * eq14ScaleS : ℕ) : ℝ) / (eq14ScaleS : ℝ) ^ 2 =
          1 - (((lo + hi + 1) / 2 : ℕ) : ℝ) / eq14ScaleS := by
        push_cast; field_simp [hS_pos.ne']
      linarith
    · rw [hrad, Nat.sub_eq_zero_of_le (le_of_not_ge hsub), Nat.cast_zero, zero_div]
      have he1 : Real.exp (-(1.01 : ℝ) ^ 2 * t0 ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t0])
      have he2 : Real.exp (-(1.23345 : ℝ) ^ 2 * t0 ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t0])
      linarith
  have hs_sq : ((s : ℝ) / eq14ScaleS) ^ 2 ≤ (rad : ℝ) / (eq14ScaleS : ℝ) ^ 2 := by
    rw [div_pow, show (s : ℝ) ^ 2 = ((s * s : ℕ) : ℝ) by push_cast; ring]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  rw [gaussApprox2_def]
  exact Real.le_sqrt_of_sq_le (hs_sq.trans hrad_le)

private lemma rad_hi_bound {t0 : ℝ} (ht0 : 0 < t0) (lo hi rad s : ℕ)
    (hrad : rad = eq14ScaleS * eq14ScaleS - ((lo + hi) / 2) * eq14ScaleS)
    (hlo : (lo : ℝ) / eq14ScaleS ≤ Real.exp (-(1.01 : ℝ) ^ 2 * t0 ^ 2 / 2))
    (hhi : (hi : ℝ) / eq14ScaleS ≤ Real.exp (-(1.23345 : ℝ) ^ 2 * t0 ^ 2 / 2))
    (hs : rad ≤ s * s) :
    gaussApprox2 1.01 1.23345 t0 ≤ (s : ℝ) / eq14ScaleS := by
  have hS_pos : (0 : ℝ) < (eq14ScaleS : ℝ) := by rw [eq14ScaleS_def]; positivity
  have hfl : (((lo + hi) / 2 : ℕ) : ℝ) ≤ ((lo : ℝ) + hi) / 2 := by
    simpa using nat_div_le_real_div (lo + hi) 2
  have hlt1 : (((lo + hi) / 2 : ℕ) : ℝ) < eq14ScaleS := by
    have hsum_lt : Real.exp (-(1.01 : ℝ) ^ 2 * t0 ^ 2 / 2) +
        Real.exp (-(1.23345 : ℝ) ^ 2 * t0 ^ 2 / 2) < 2 := by linarith [gaussApprox2_sq_pos ht0]
    have hhalf_lt : ((lo : ℝ) + hi) / (2 * eq14ScaleS) < 1 := by
      rw [show ((lo : ℝ) + hi) / (2 * eq14ScaleS) =
        ((lo : ℝ) / eq14ScaleS + (hi : ℝ) / eq14ScaleS) / 2 by ring]
      linarith
    rw [div_lt_iff₀ (by positivity)] at hhalf_lt
    exact hfl.trans_lt ((div_lt_iff₀ zero_lt_two).mpr (by linarith))
  have hsub : ((lo + hi) / 2) * eq14ScaleS ≤ eq14ScaleS * eq14ScaleS :=
    Nat.mul_le_mul_right eq14ScaleS (by exact_mod_cast hlt1.le)
  have hrad_ge : 1 - (1 / 2 : ℝ) * (Real.exp (-(1.01 : ℝ) ^ 2 * t0 ^ 2 / 2) +
      Real.exp (-(1.23345 : ℝ) ^ 2 * t0 ^ 2 / 2)) ≤ (rad : ℝ) / (eq14ScaleS : ℝ) ^ 2 := by
    rw [hrad, Nat.cast_sub hsub]
    have hfl_div := div_le_div_of_nonneg_right hfl hS_pos.le
    rw [show (((lo : ℝ) + hi) / 2) / eq14ScaleS =
        ((lo : ℝ) / eq14ScaleS + (hi : ℝ) / eq14ScaleS) / 2 by ring] at hfl_div
    have hcast : ((eq14ScaleS * eq14ScaleS : ℕ) -
        (((lo + hi) / 2) * eq14ScaleS : ℕ) : ℝ) / (eq14ScaleS : ℝ) ^ 2 =
        1 - (((lo + hi) / 2 : ℕ) : ℝ) / eq14ScaleS := by
      push_cast; field_simp [hS_pos.ne']
    linarith
  have hs_sq : (rad : ℝ) / (eq14ScaleS : ℝ) ^ 2 ≤ ((s : ℝ) / eq14ScaleS) ^ 2 := by
    rw [div_pow, show (s : ℝ) ^ 2 = ((s * s : ℕ) : ℝ) by push_cast; ring]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  rw [gaussApprox2_def]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hrad_ge.trans hs_sq⟩

private lemma errM_bound {x y : ℝ} (pLo pHi aLo aHi errM : ℕ)
    (hpLo : (pLo : ℝ) / eq14ScaleS ≤ x) (hpHi : x ≤ (pHi : ℝ) / eq14ScaleS)
    (haLo : (aLo : ℝ) / eq14ScaleS ≤ y) (haHi : y ≤ (aHi : ℝ) / eq14ScaleS)
    (herr : errM = max (pHi - aLo) (aHi - pLo)) :
    |x - y| ≤ (errM : ℝ) / eq14ScaleS := by
  have hS_pos : (0 : ℝ) < (eq14ScaleS : ℝ) := by rw [eq14ScaleS_def]; positivity
  rw [abs_sub_le_iff, herr]
  constructor
  · have h1 : ((pHi - aLo : ℕ) : ℝ) ≤ (max (pHi - aLo) (aHi - pLo) : ℕ) := by
      exact_mod_cast le_max_left (pHi - aLo) (aHi - pLo)
    exact (sub_le_sub hpHi haLo).trans ((sub_div (pHi : ℝ) aLo eq14ScaleS).symm ▸
      div_le_div_of_nonneg_right ((cast_sub_le_nat_sub pHi aLo).trans h1) hS_pos.le)
  · have h1 : ((aHi - pLo : ℕ) : ℝ) ≤ (max (pHi - aLo) (aHi - pLo) : ℕ) := by
      exact_mod_cast le_max_right (pHi - aLo) (aHi - pLo)
    exact (sub_le_sub haHi hpLo).trans ((sub_div (aHi : ℝ) pLo eq14ScaleS).symm ▸
      div_le_div_of_nonneg_right ((cast_sub_le_nat_sub aHi pLo).trans h1) hS_pos.le)

private lemma dPLo_bound {r : ℝ} (ebLo dPLo : ℕ)
    (hd : dPLo = (eq14CLoS * ebLo) / eq14ScaleS)
    (heb : (ebLo : ℝ) / eq14ScaleS ≤ Real.exp (-r ^ 2 / 2)) :
    (dPLo : ℝ) / eq14ScaleS ≤ Real.sqrt (2 / Real.pi) * Real.exp (-r ^ 2 / 2) := by
  have hc_lo : (eq14CLoS : ℝ) / eq14ScaleS < Real.sqrt (2 / Real.pi) := by
    rw [show (eq14CLoS : ℝ) / eq14ScaleS = 0.7978845608 by
      rw [eq14CLoS_def, eq14ScaleS_def]; norm_num]
    exact Real.sqrt_two_div_pi_gt
  rw [hd]
  exact scaled_floor_mul_le (Real.sqrt_nonneg _) hc_lo.le heb

private lemma dPHi_bound {r : ℝ} (eaHi dPHi : ℕ)
    (hd : dPHi = (eq14CHiS * eaHi + eq14ScaleS - 1) / eq14ScaleS)
    (hea : Real.exp (-r ^ 2 / 2) ≤ (eaHi : ℝ) / eq14ScaleS) :
    Real.sqrt (2 / Real.pi) * Real.exp (-r ^ 2 / 2) ≤ (dPHi : ℝ) / eq14ScaleS := by
  have hc_hi : Real.sqrt (2 / Real.pi) < (eq14CHiS : ℝ) / eq14ScaleS := by
    rw [show (eq14CHiS : ℝ) / eq14ScaleS = 0.7978845609 by
      rw [eq14CHiS_def, eq14ScaleS_def]; norm_num]
    exact Real.sqrt_two_div_pi_lt
  rw [hd]
  exact scaled_ceil_mul_ge (by rw [eq14ScaleS_def]; decide) (Real.exp_pos _).le hc_hi.le hea

private lemma ratioALo_bound (a aaHi ratioALo : ℕ) (ha : 0 < a) (haaHi : 0 < aaHi)
    (hrat : ratioALo = (a * eq14ScaleS * eq14ScaleS) / (10000 * aaHi))
    (happrox : gaussApprox2 1.01 1.23345 ((a : ℝ) / 10000) ≤ (aaHi : ℝ) / eq14ScaleS) :
    (ratioALo : ℝ) / eq14ScaleS ≤
      ((a : ℝ) / 10000) / gaussApprox2 1.01 1.23345 ((a : ℝ) / 10000) := by
  have hS_pos : (0 : ℝ) < (eq14ScaleS : ℝ) := by rw [eq14ScaleS_def]; positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) / 10000 := div_pos (Nat.cast_pos.mpr ha) (by norm_num)
  rw [hrat]
  refine nat_div_scale_le (a * eq14ScaleS * eq14ScaleS) (10000 * aaHi) ?_
  have hdiv := div_le_div_of_nonneg_left ha_pos.le (gaussApprox2_pos ha_pos) happrox
  rw [show ((a * eq14ScaleS * eq14ScaleS : ℕ) : ℝ) / (10000 * aaHi : ℕ) =
      (((a : ℝ) / 10000) / ((aaHi : ℝ) / eq14ScaleS)) * eq14ScaleS by
    push_cast; field_simp [hS_pos.ne', (Nat.cast_pos.mpr haaHi).ne']]
  exact mul_le_mul_of_nonneg_right hdiv hS_pos.le

private lemma ratioBHi_bound (b abLo ratioBHi : ℕ) (hb : 0 < b) (habLo : 0 < abLo)
    (hrat : ratioBHi = (b * eq14ScaleS * eq14ScaleS + 10000 * abLo - 1) / (10000 * abLo))
    (happrox : (abLo : ℝ) / eq14ScaleS ≤ gaussApprox2 1.01 1.23345 ((b : ℝ) / 10000)) :
    ((b : ℝ) / 10000) / gaussApprox2 1.01 1.23345 ((b : ℝ) / 10000) ≤
      (ratioBHi : ℝ) / eq14ScaleS := by
  have hS_pos : (0 : ℝ) < (eq14ScaleS : ℝ) := by rw [eq14ScaleS_def]; positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) / 10000 := div_pos (Nat.cast_pos.mpr hb) (by norm_num)
  have hab_pos : (0 : ℝ) < (abLo : ℝ) / eq14ScaleS := div_pos (Nat.cast_pos.mpr habLo) hS_pos
  rw [hrat]
  refine le_nat_ceil_scale (b * eq14ScaleS * eq14ScaleS) (10000 * abLo)
    (Nat.mul_pos (by decide) habLo) ?_
  have hdiv := div_le_div_of_nonneg_left hb_pos.le hab_pos happrox
  rw [show ((b * eq14ScaleS * eq14ScaleS : ℕ) : ℝ) / (10000 * abLo : ℕ) =
      (((b : ℝ) / 10000) / ((abLo : ℝ) / eq14ScaleS)) * eq14ScaleS by
    push_cast; field_simp [hS_pos.ne', (Nat.cast_pos.mpr habLo).ne']]
  exact mul_le_mul_of_nonneg_right hdiv hS_pos.le

private lemma sumKbLo_bound {r : ℝ} (e1Lo e2Lo sumKbLo : ℕ)
    (hsum : sumKbLo = (eq14K1Num * e1Lo) / eq14K1Den + (eq14K2Num * e2Lo) / eq14K2Den)
    (he1 : (e1Lo : ℝ) / eq14ScaleS ≤ Real.exp (-(1.01 : ℝ) ^ 2 * r ^ 2 / 2))
    (he2 : (e2Lo : ℝ) / eq14ScaleS ≤ Real.exp (-(1.23345 : ℝ) ^ 2 * r ^ 2 / 2)) :
    (sumKbLo : ℝ) / eq14ScaleS ≤
      (1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * r ^ 2 / 2) +
        (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * r ^ 2 / 2) := by
  have hk1 := scaled_floor_mul_le (by norm_num : (0 : ℝ) ≤ 1.01 ^ 2) k1_sq_eq.ge he1
  have hk2 := scaled_floor_mul_le (by norm_num : (0 : ℝ) ≤ 1.23345 ^ 2) k2_sq_eq.ge he2
  rw [hsum, Nat.cast_add, add_div]
  linarith

private lemma sumKaHi_bound {r : ℝ} (e1Hi e2Hi sumKaHi : ℕ)
    (hsum : sumKaHi = (eq14K1Num * e1Hi + eq14K1Den - 1) / eq14K1Den +
      (eq14K2Num * e2Hi + eq14K2Den - 1) / eq14K2Den)
    (he1 : Real.exp (-(1.01 : ℝ) ^ 2 * r ^ 2 / 2) ≤ (e1Hi : ℝ) / eq14ScaleS)
    (he2 : Real.exp (-(1.23345 : ℝ) ^ 2 * r ^ 2 / 2) ≤ (e2Hi : ℝ) / eq14ScaleS) :
    (1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * r ^ 2 / 2) +
        (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * r ^ 2 / 2) ≤
      (sumKaHi : ℝ) / eq14ScaleS := by
  have hk1 := scaled_ceil_mul_ge (by rw [eq14K1Den_def]; decide) (Real.exp_pos _).le k1_sq_eq.le he1
  have hk2 := scaled_ceil_mul_ge (by rw [eq14K2Den_def]; decide) (Real.exp_pos _).le k2_sq_eq.le he2
  rw [hsum, Nat.cast_add, add_div]
  linarith

private lemma dALo_bound {ra rb : ℝ} (hra : 0 < ra) (ratioALo sumKbLo dALo : ℕ)
    (hd : dALo = (ratioALo * sumKbLo) / (4 * eq14ScaleS))
    (hrat : (ratioALo : ℝ) / eq14ScaleS ≤ ra / gaussApprox2 1.01 1.23345 ra)
    (hsum : (sumKbLo : ℝ) / eq14ScaleS ≤
      (1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * rb ^ 2 / 2) +
        (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * rb ^ 2 / 2)) :
    (dALo : ℝ) / eq14ScaleS ≤
      (ra / gaussApprox2 1.01 1.23345 ra) *
        ((1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * rb ^ 2 / 2) +
          (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * rb ^ 2 / 2)) / 4 := by
  have hS_pos : (0 : ℝ) < (eq14ScaleS : ℝ) := by rw [eq14ScaleS_def]; positivity
  rw [hd]
  refine nat_div_scale_le (ratioALo * sumKbLo) (4 * eq14ScaleS) ?_
  have hmul : ((ratioALo : ℝ) / eq14ScaleS) * ((sumKbLo : ℝ) / eq14ScaleS) ≤
      (ra / gaussApprox2 1.01 1.23345 ra) *
        ((1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * rb ^ 2 / 2) +
          (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * rb ^ 2 / 2)) :=
    mul_le_mul hrat hsum (by positivity) (div_nonneg hra.le (gaussApprox2_pos hra).le)
  rw [show ((ratioALo * sumKbLo : ℕ) : ℝ) / (4 * eq14ScaleS : ℕ) =
      (((ratioALo : ℝ) / eq14ScaleS) * ((sumKbLo : ℝ) / eq14ScaleS) / 4) * eq14ScaleS by
    push_cast; field_simp [hS_pos.ne']]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul zero_le_four) hS_pos.le

private lemma dAHi_bound (ra rb : ℝ) (ratioBHi sumKaHi dAHi : ℕ)
    (hd : dAHi = (ratioBHi * sumKaHi + 4 * eq14ScaleS - 1) / (4 * eq14ScaleS))
    (hrat : rb / gaussApprox2 1.01 1.23345 rb ≤ (ratioBHi : ℝ) / eq14ScaleS)
    (hsum : (1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * ra ^ 2 / 2) +
        (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * ra ^ 2 / 2) ≤
      (sumKaHi : ℝ) / eq14ScaleS) :
    (rb / gaussApprox2 1.01 1.23345 rb) *
        ((1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * ra ^ 2 / 2) +
          (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * ra ^ 2 / 2)) / 4 ≤
      (dAHi : ℝ) / eq14ScaleS := by
  have hS_pos : (0 : ℝ) < (eq14ScaleS : ℝ) := by rw [eq14ScaleS_def]; positivity
  rw [hd]
  refine le_nat_ceil_scale (ratioBHi * sumKaHi) (4 * eq14ScaleS)
    (by rw [eq14ScaleS_def]; positivity) ?_
  have hmul : (rb / gaussApprox2 1.01 1.23345 rb) *
        ((1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * ra ^ 2 / 2) +
          (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * ra ^ 2 / 2)) ≤
      ((ratioBHi : ℝ) / eq14ScaleS) * ((sumKaHi : ℝ) / eq14ScaleS) := by gcongr
  rw [show ((ratioBHi * sumKaHi : ℕ) : ℝ) / (4 * eq14ScaleS : ℕ) =
      (((ratioBHi : ℝ) / eq14ScaleS) * ((sumKaHi : ℝ) / eq14ScaleS) / 4) * eq14ScaleS by
    push_cast; field_simp [hS_pos.ne']]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul zero_le_four) hS_pos.le

private noncomputable def approxDiff (x : ℝ) : ℝ :=
  gaussProb x - gaussApprox2 1.01 1.23345 x

private noncomputable def approxDiffDeriv (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.exp (-x ^ 2 / 2) -
    x * ((1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * x ^ 2 / 2) +
      (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * x ^ 2 / 2)) /
      (4 * gaussApprox2 1.01 1.23345 x)

private lemma hasDerivAt_approxDiff {s : ℝ} (hs : 0 < s) :
    HasDerivAt approxDiff (approxDiffDeriv s) s := by
  have hP : HasDerivAt gaussProb (Real.sqrt (2 / Real.pi) * Real.exp (-s ^ 2 / 2)) s := by
    refine (hasDerivAt_gaussProb s).congr_deriv ?_
    rw [stdNormalDensity_apply, sqrt_two_div_pi_eq]; ring
  exact hP.sub (hasDerivAt_gaussApprox2 hs)

private lemma abs_approxDiffDeriv_le {a_r b_r s : ℝ} (ha : 0 < a_r) (hs : s ∈ Set.Icc a_r b_r)
    (dPLo dPHi dALo dAHi derivBnd : ℕ)
    (hderiv : derivBnd = max (eq14AbsDiffNat dPHi dALo) (eq14AbsDiffNat dAHi dPLo))
    (hdPLo : (dPLo : ℝ) / eq14ScaleS ≤ Real.sqrt (2 / Real.pi) * Real.exp (-b_r ^ 2 / 2))
    (hdPHi : Real.sqrt (2 / Real.pi) * Real.exp (-a_r ^ 2 / 2) ≤ (dPHi : ℝ) / eq14ScaleS)
    (hdALo : (dALo : ℝ) / eq14ScaleS ≤
      (a_r / gaussApprox2 1.01 1.23345 a_r) *
        ((1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * b_r ^ 2 / 2) +
          (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * b_r ^ 2 / 2)) / 4)
    (hdAHi : (b_r / gaussApprox2 1.01 1.23345 b_r) *
        ((1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * a_r ^ 2 / 2) +
          (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * a_r ^ 2 / 2)) / 4 ≤
      (dAHi : ℝ) / eq14ScaleS) :
    |approxDiffDeriv s| ≤ (derivBnd : ℝ) / eq14ScaleS := by
  have hS_pos : (0 : ℝ) < (eq14ScaleS : ℝ) := by rw [eq14ScaleS_def]; positivity
  have hs_pos : 0 < s := ha.trans_le hs.1
  have hb_pos : 0 < b_r := hs_pos.trans_le hs.2
  have hP_lo : Real.sqrt (2 / Real.pi) * Real.exp (-b_r ^ 2 / 2) ≤
      Real.sqrt (2 / Real.pi) * Real.exp (-s ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by simpa using exp_neg_mul_sq_anti zero_le_one hs_pos.le hs.2)
      (Real.sqrt_nonneg _)
  have hP_hi : Real.sqrt (2 / Real.pi) * Real.exp (-s ^ 2 / 2) ≤
      Real.sqrt (2 / Real.pi) * Real.exp (-a_r ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by simpa using exp_neg_mul_sq_anti zero_le_one ha.le hs.1)
      (Real.sqrt_nonneg _)
  have hsum_lo : (1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * b_r ^ 2 / 2) +
      (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * b_r ^ 2 / 2) ≤
      (1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * s ^ 2 / 2) +
      (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * s ^ 2 / 2) :=
    add_le_add
      (mul_le_mul_of_nonneg_left (exp_neg_mul_sq_anti (by norm_num) hs_pos.le hs.2) (by norm_num))
      (mul_le_mul_of_nonneg_left (exp_neg_mul_sq_anti (by norm_num) hs_pos.le hs.2) (by norm_num))
  have hsum_hi : (1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * s ^ 2 / 2) +
      (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * s ^ 2 / 2) ≤
      (1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * a_r ^ 2 / 2) +
      (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * a_r ^ 2 / 2) :=
    add_le_add
      (mul_le_mul_of_nonneg_left (exp_neg_mul_sq_anti (by norm_num) ha.le hs.1) (by norm_num))
      (mul_le_mul_of_nonneg_left (exp_neg_mul_sq_anti (by norm_num) ha.le hs.1) (by norm_num))
  have hA_eq : s * ((1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * s ^ 2 / 2) +
      (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * s ^ 2 / 2)) /
      (4 * gaussApprox2 1.01 1.23345 s) =
      (s / gaussApprox2 1.01 1.23345 s) *
        ((1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * s ^ 2 / 2) +
          (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * s ^ 2 / 2)) / 4 := by ring
  have hA_lo : (dALo : ℝ) / eq14ScaleS ≤
      (s / gaussApprox2 1.01 1.23345 s) *
        ((1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * s ^ 2 / 2) +
          (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * s ^ 2 / 2)) / 4 :=
    hdALo.trans (div_le_div_of_nonneg_right
      (mul_le_mul (monotoneOn_id_div_gaussApprox2 ha hs_pos hs.1) hsum_lo (by positivity)
        (div_nonneg hs_pos.le (gaussApprox2_pos hs_pos).le)) (by norm_num))
  have hA_hi : (s / gaussApprox2 1.01 1.23345 s) *
        ((1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * s ^ 2 / 2) +
          (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * s ^ 2 / 2)) / 4 ≤
      (dAHi : ℝ) / eq14ScaleS :=
    (div_le_div_of_nonneg_right
      (mul_le_mul (monotoneOn_id_div_gaussApprox2 hs_pos hb_pos hs.2) hsum_hi (by positivity)
        (div_nonneg hb_pos.le (gaussApprox2_pos hb_pos).le)) (by norm_num)).trans hdAHi
  have h1 : (dPHi : ℝ) / eq14ScaleS - (dALo : ℝ) / eq14ScaleS ≤ (derivBnd : ℝ) / eq14ScaleS := by
    have hm : (eq14AbsDiffNat dPHi dALo : ℝ) ≤ derivBnd := by
      rw [hderiv]; exact_mod_cast le_max_left _ _
    rw [← sub_div]
    exact div_le_div_of_nonneg_right ((cast_sub_le_eq14AbsDiffNat dPHi dALo).trans hm) hS_pos.le
  have h2 : (dAHi : ℝ) / eq14ScaleS - (dPLo : ℝ) / eq14ScaleS ≤ (derivBnd : ℝ) / eq14ScaleS := by
    have hm : (eq14AbsDiffNat dAHi dPLo : ℝ) ≤ derivBnd := by
      rw [hderiv]; exact_mod_cast le_max_right _ _
    rw [← sub_div]
    exact div_le_div_of_nonneg_right ((cast_sub_le_eq14AbsDiffNat dAHi dPLo).trans hm) hS_pos.le
  rw [abs_le, approxDiffDeriv, hA_eq]
  constructor <;> linarith

private lemma mvt_abs_sub_le_of_le {f f' : ℝ → ℝ} {lo hi x y C : ℝ}
    (hxy : x ≤ y) (hx : x ∈ Set.Icc lo hi) (hy : y ∈ Set.Icc lo hi)
    (hderiv : ∀ s ∈ Set.Icc lo hi, HasDerivAt f (f' s) s)
    (hbnd : ∀ s ∈ Set.Icc lo hi, |f' s| ≤ C) :
    |f x - f y| ≤ C * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hcont : ContinuousOn f (Set.Icc x y) :=
      fun s hs ↦ (hderiv s ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
      fun s hs ↦ hderiv s ⟨hx.1.trans hs.1.le, hs.2.le.trans hy.2⟩
    have hc_bnd := hbnd c ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
    have heq' : f x - f y = -(f' c * (y - x)) := by
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope; linarith
    rw [heq', abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right hc_bnd (sub_pos.mpr hlt).le

private lemma mvt_abs_sub_le {f f' : ℝ → ℝ} {lo hi x y C : ℝ}
    (hx : x ∈ Set.Icc lo hi) (hy : y ∈ Set.Icc lo hi)
    (hderiv : ∀ s ∈ Set.Icc lo hi, HasDerivAt f (f' s) s)
    (hbnd : ∀ s ∈ Set.Icc lo hi, |f' s| ≤ C) :
    |f x - f y| ≤ C * |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact mvt_abs_sub_le_of_le h hx hy hderiv hbnd
  · rw [abs_sub_comm (f x) (f y), abs_of_nonneg (sub_nonneg.mpr h)]
    exact mvt_abs_sub_le_of_le h hy hx hderiv hbnd

private lemma abs_approxDiff_sub_mid_le {a b dPLo dPHi dALo dAHi derivBnd halfSpan : ℕ}
    (ha : 0 < a) (hab : a < b)
    (hderiv : derivBnd = max (eq14AbsDiffNat dPHi dALo) (eq14AbsDiffNat dAHi dPLo))
    (hhalfSpan : halfSpan = ((b - a) * derivBnd + 19999) / 20000)
    (hdPLo : (dPLo : ℝ) / eq14ScaleS ≤
      Real.sqrt (2 / Real.pi) * Real.exp (-((b : ℝ) / 10000) ^ 2 / 2))
    (hdPHi : Real.sqrt (2 / Real.pi) * Real.exp (-((a : ℝ) / 10000) ^ 2 / 2) ≤
      (dPHi : ℝ) / eq14ScaleS)
    (hdALo : (dALo : ℝ) / eq14ScaleS ≤
      (((a : ℝ) / 10000) / gaussApprox2 1.01 1.23345 ((a : ℝ) / 10000)) *
        ((1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * ((b : ℝ) / 10000) ^ 2 / 2) +
          (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * ((b : ℝ) / 10000) ^ 2 / 2)) / 4)
    (hdAHi : (((b : ℝ) / 10000) / gaussApprox2 1.01 1.23345 ((b : ℝ) / 10000)) *
        ((1.01 : ℝ) ^ 2 * Real.exp (-(1.01 : ℝ) ^ 2 * ((a : ℝ) / 10000) ^ 2 / 2) +
          (1.23345 : ℝ) ^ 2 * Real.exp (-(1.23345 : ℝ) ^ 2 * ((a : ℝ) / 10000) ^ 2 / 2)) / 4 ≤
      (dAHi : ℝ) / eq14ScaleS)
    {t : ℝ} (ht : t ∈ Set.Icc ((a : ℝ) / 10000) ((b : ℝ) / 10000)) :
    |approxDiff t - approxDiff (((a + b : ℕ) : ℝ) / 20000)| ≤ (halfSpan : ℝ) / eq14ScaleS := by
  have hS_pos : (0 : ℝ) < (eq14ScaleS : ℝ) := by rw [eq14ScaleS_def]; positivity
  have ha_r_pos : (0 : ℝ) < (a : ℝ) / 10000 := div_pos (Nat.cast_pos.mpr ha) (by norm_num)
  have hab_r : (a : ℝ) / 10000 < (b : ℝ) / 10000 := by gcongr
  have hm_eq : ((a + b : ℕ) : ℝ) / 20000 = ((a : ℝ) / 10000 + (b : ℝ) / 10000) / 2 := by
    push_cast; ring
  have hm_mem : ((a + b : ℕ) : ℝ) / 20000 ∈ Set.Icc ((a : ℝ) / 10000) ((b : ℝ) / 10000) :=
    ⟨by linarith, by linarith⟩
  have hdiff_t := mvt_abs_sub_le ht hm_mem
    (fun s hs ↦ hasDerivAt_approxDiff (ha_r_pos.trans_le hs.1))
    (fun s hs ↦ abs_approxDiffDeriv_le ha_r_pos hs dPLo dPHi dALo dAHi derivBnd
      hderiv hdPLo hdPHi hdALo hdAHi)
  have hdist : |t - ((a + b : ℕ) : ℝ) / 20000| ≤ ((b - a : ℕ) : ℝ) / 20000 := by
    rw [Nat.cast_sub hab.le]
    have : ((b : ℝ) / 10000 - (a : ℝ) / 10000) / 2 = (((b : ℝ) - a) / 20000) := by ring
    rw [← this, abs_le]
    constructor <;> linarith [ht.1, ht.2, hm_eq]
  rw [hhalfSpan, show ((b - a) * derivBnd + 19999) / 20000 =
    ((b - a) * derivBnd + 20000 - 1) / 20000 by omega]
  refine le_nat_ceil_scale ((b - a) * derivBnd) 20000 (by decide) ?_
  calc (|approxDiff t - approxDiff (((a + b : ℕ) : ℝ) / 20000)|) * eq14ScaleS
      ≤ (((derivBnd : ℝ) / eq14ScaleS) * (((b - a : ℕ) : ℝ) / 20000)) * eq14ScaleS := by
        gcongr
        exact hdiff_t.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
    _ = (((b - a) * derivBnd : ℕ) : ℝ) / 20000 := by
        push_cast; field_simp [hS_pos.ne']

private lemma eq14CheckWit_elim {a b amLo amHi aaHi abLo : ℕ}
    (hw : eq14CheckWit (a, b, amLo, amHi, aaHi, abLo) = true) (P : Prop)
    (h : ∀ (m mP mE : ℕ) (pm e1m e2m e1a e2a e1b e2b : ℕ × ℕ)
      (ebLo eaHi dPLo dPHi ratioALo ratioBHi sumKbLo sumKaHi dALo dAHi
        errM derivBnd halfSpan : ℕ),
      m = a + b → mP = eq14MP b → mE = eq14ME b →
      pm = eq14ProbBounds mP m 20000 →
      e1m = eq14ExpNegBounds mE (eq14K1Num * m * m) (2 * eq14K1Den * 20000 * 20000) →
      e2m = eq14ExpNegBounds mE (eq14K2Num * m * m) (2 * eq14K2Den * 20000 * 20000) →
      e1a = eq14ExpNegBounds mE (eq14K1Num * a * a) (2 * eq14K1Den * 10000 * 10000) →
      e2a = eq14ExpNegBounds mE (eq14K2Num * a * a) (2 * eq14K2Den * 10000 * 10000) →
      e1b = eq14ExpNegBounds mE (eq14K1Num * b * b) (2 * eq14K1Den * 10000 * 10000) →
      e2b = eq14ExpNegBounds mE (eq14K2Num * b * b) (2 * eq14K2Den * 10000 * 10000) →
      ebLo = (eq14ExpNegBounds mE (b * b) (2 * 10000 * 10000)).1 →
      eaHi = (eq14ExpNegBounds mE (a * a) (2 * 10000 * 10000)).2 →
      dPLo = (eq14CLoS * ebLo) / eq14ScaleS →
      dPHi = (eq14CHiS * eaHi + eq14ScaleS - 1) / eq14ScaleS →
      ratioALo = (a * eq14ScaleS * eq14ScaleS) / (10000 * aaHi) →
      ratioBHi = (b * eq14ScaleS * eq14ScaleS + 10000 * abLo - 1) / (10000 * abLo) →
      sumKbLo = (eq14K1Num * e1b.1) / eq14K1Den + (eq14K2Num * e2b.1) / eq14K2Den →
      sumKaHi = (eq14K1Num * e1a.2 + eq14K1Den - 1) / eq14K1Den +
        (eq14K2Num * e2a.2 + eq14K2Den - 1) / eq14K2Den →
      dALo = (ratioALo * sumKbLo) / (4 * eq14ScaleS) →
      dAHi = (ratioBHi * sumKaHi + 4 * eq14ScaleS - 1) / (4 * eq14ScaleS) →
      errM = max (pm.2 - amLo) (amHi - pm.1) →
      derivBnd = max (eq14AbsDiffNat dPHi dALo) (eq14AbsDiffNat dAHi dPLo) →
      halfSpan = ((b - a) * derivBnd + 19999) / 20000 →
      (0 < a ∧ a < b ∧ 0 < aaHi ∧ 0 < abLo) →
      (amLo * amLo ≤ eq14ScaleS * eq14ScaleS - ((e1m.2 + e2m.2 + 1) / 2) * eq14ScaleS ∧
       eq14ScaleS * eq14ScaleS - ((e1m.1 + e2m.1) / 2) * eq14ScaleS ≤ amHi * amHi ∧
       eq14ScaleS * eq14ScaleS - ((e1a.1 + e2a.1) / 2) * eq14ScaleS ≤ aaHi * aaHi ∧
       abLo * abLo ≤ eq14ScaleS * eq14ScaleS - ((e1b.2 + e2b.2 + 1) / 2) * eq14ScaleS) →
      errM + halfSpan < 2400000 → P) : P := by
  have hs := eq14CheckWit_spec hw
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl hs.1 hs.2.1 hs.2.2

private lemma checkWit_sound {w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (hw : eq14CheckWit w = true)
    {t : ℝ} (ht : t ∈ Set.Icc ((w.1 : ℝ) / 10000) ((w.2.1 : ℝ) / 10000)) :
    |gaussProb t - gaussApprox2 1.01 1.23345 t| < 0.00024 := by
  rcases w with ⟨a, b, amLo, amHi, aaHi, abLo⟩
  dsimp only at ht
  refine eq14CheckWit_elim hw _ ?_
  intro m mP mE pm e1m e2m e1a e2a e1b e2b
    ebLo eaHi dPLo dPHi ratioALo ratioBHi sumKbLo sumKaHi dALo dAHi
    errM derivBnd halfSpan
    hm_eq hmP_eq hmE_eq hpm_eq
    he1m_eq he2m_eq he1a_eq he2a_eq he1b_eq he2b_eq
    hebLo_eq heaHi_eq hdPLo_eq hdPHi_eq hratALo_eq hratBHi_eq
    hsumKb_eq hsumKa_eq hdALo_eq hdAHi_eq herrM_eq hderiv_eq hhalf_eq
    hpre hsq hw_lt
  obtain ⟨ha_pos, hab, haaHi_pos, habLo_pos⟩ := hpre
  obtain ⟨h_amLo, h_amHi, h_aaHi, h_abLo⟩ := hsq
  have hmP_pos : 0 < mP := hmP_eq ▸ eq14MP_pos b
  have hmE_pos : 0 < mE := hmE_eq ▸ eq14ME_pos b
  have hm_pos : 0 < m := hm_eq ▸ Nat.add_pos_left ha_pos b
  have hb_pos : 0 < b := ha_pos.trans hab
  have ha_r_pos : (0 : ℝ) < (a : ℝ) / 10000 := div_pos (Nat.cast_pos.mpr ha_pos) (by norm_num)
  have hm_r_pos : (0 : ℝ) < (m : ℝ) / 20000 := div_pos (Nat.cast_pos.mpr hm_pos) (by norm_num)
  have hm_cast : (m : ℝ) / ((20000 : ℕ) : ℝ) = (m : ℝ) / 20000 := by norm_num
  have ha_cast : (a : ℝ) / ((10000 : ℕ) : ℝ) = (a : ℝ) / 10000 := by norm_num
  have hb_cast : (b : ℝ) / ((10000 : ℕ) : ℝ) = (b : ℝ) / 10000 := by norm_num
  have hpm := eq14ProbBounds_sound (m := mP) (tNum := m) (tDen := 20000) hmP_pos hm_pos (by decide)
  rw [← hpm_eq, hm_cast] at hpm
  have hem := exp_k_bounds_of_approx m 20000 hmE_pos (by decide)
  dsimp only at hem; rw [← he1m_eq, ← he2m_eq, hm_cast] at hem
  have hea := exp_k_bounds_of_approx a 10000 hmE_pos (by decide)
  dsimp only at hea; rw [← he1a_eq, ← he2a_eq, ha_cast] at hea
  have heb := exp_k_bounds_of_approx b 10000 hmE_pos (by decide)
  dsimp only at heb; rw [← he1b_eq, ← he2b_eq, hb_cast] at heb
  have hamLo := rad_lo_bound ((m : ℝ) / 20000) e1m.2 e2m.2 _ amLo rfl hem.2.1 hem.2.2.2 h_amLo
  have hamHi := rad_hi_bound hm_r_pos e1m.1 e2m.1 _ amHi rfl hem.1 hem.2.2.1 h_amHi
  have haaHi := rad_hi_bound ha_r_pos e1a.1 e2a.1 _ aaHi rfl hea.1 hea.2.2.1 h_aaHi
  have habLo := rad_lo_bound ((b : ℝ) / 10000) e1b.2 e2b.2 _ abLo rfl heb.2.1 heb.2.2.2 h_abLo
  have heb_exp := eq14ExpNegBounds_sound (m := mE) (p := b * b) (q := 2 * 10000 * 10000)
    hmE_pos (by positivity)
  have hea_exp := eq14ExpNegBounds_sound (m := mE) (p := a * a) (q := 2 * 10000 * 10000)
    hmE_pos (by positivity)
  rw [← neg_div, show -((b * b : ℕ) : ℝ) / (2 * 10000 * 10000 : ℕ) =
    -((b : ℝ) / 10000) ^ 2 / 2 by push_cast; ring, ← hebLo_eq] at heb_exp
  rw [← neg_div, show -((a * a : ℕ) : ℝ) / (2 * 10000 * 10000 : ℕ) =
    -((a : ℝ) / 10000) ^ 2 / 2 by push_cast; ring, ← heaHi_eq] at hea_exp
  have hhalf := abs_approxDiff_sub_mid_le ha_pos hab hderiv_eq hhalf_eq
    (dPLo_bound ebLo dPLo hdPLo_eq heb_exp.1) (dPHi_bound eaHi dPHi hdPHi_eq hea_exp.2)
    (dALo_bound ha_r_pos ratioALo sumKbLo dALo hdALo_eq
      (ratioALo_bound a aaHi ratioALo ha_pos haaHi_pos hratALo_eq haaHi)
      (sumKbLo_bound e1b.1 e2b.1 sumKbLo hsumKb_eq heb.1 heb.2.2.1))
    (dAHi_bound _ _ ratioBHi sumKaHi dAHi hdAHi_eq
      (ratioBHi_bound b abLo ratioBHi hb_pos habLo_pos hratBHi_eq habLo)
      (sumKaHi_bound e1a.2 e2a.2 sumKaHi hsumKa_eq hea.2.1 hea.2.2.2)) ht
  rw [← hm_eq] at hhalf
  have herrM := errM_bound pm.1 pm.2 amLo amHi errM hpm.1 hpm.2 hamLo hamHi herrM_eq
  have hS_pos : (0 : ℝ) < (eq14ScaleS : ℝ) := by rw [eq14ScaleS_def]; positivity
  have hlt_nat : ((errM + halfSpan : ℕ) : ℝ) / eq14ScaleS < 0.00024 := by
    have hlt' : (errM : ℝ) + halfSpan < 2400000 := by exact_mod_cast hw_lt
    rw [Nat.cast_add, div_lt_iff₀ hS_pos]
    calc (errM : ℝ) + halfSpan < 2400000 := hlt'
      _ = 0.00024 * eq14ScaleS := by rw [eq14ScaleS_def]; norm_num
  have htri : |approxDiff t| ≤ |approxDiff t - approxDiff ((m : ℝ) / 20000)| +
      |approxDiff ((m : ℝ) / 20000)| := by
    simpa [sub_add_cancel] using abs_add_le (approxDiff t - approxDiff ((m : ℝ) / 20000))
      (approxDiff ((m : ℝ) / 20000))
  have hadd : ((halfSpan : ℝ) / eq14ScaleS) + ((errM : ℝ) / eq14ScaleS) =
      ((errM + halfSpan : ℕ) : ℝ) / eq14ScaleS := by rw [Nat.cast_add, add_div, add_comm]
  exact (htri.trans (add_le_add hhalf herrM)).trans_lt (hadd ▸ hlt_nat)

/-- Uniform Section 3/4 error bound (`gauss.tex` Eq. (12), line 162, and
Eq. (18), line 225): for all $t \ge 0$,
$|P(t) - P(1.01, 1.23345, t)| < 0.00024$. -/
theorem abs_gaussProb_sub_gaussApprox2_lt {t : ℝ} (ht : 0 ≤ t) :
    |gaussProb t - gaussApprox2 1.01 1.23345 t| < 0.00024 := by
  by_cases hsmall : t ≤ 2 / 10000
  · have hP_nn : 0 ≤ gaussProb t := gaussProb_nonneg ht
    have hP_lt : gaussProb t < 0.00024 := by
      have hint : (∫ x in (0 : ℝ)..t, Real.exp (-x ^ 2 / 2)) ≤ t :=
        (intervalIntegral.integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) 0 t)
          intervalIntegrable_const fun x _ ↦
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])).trans_eq (by simp)
      rw [gaussProb_eq_sqrt_two_div_pi_mul_integral]
      have hmul := mul_le_mul Real.sqrt_two_div_pi_lt.le (hint.trans hsmall)
        (intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le) (by norm_num)
      linarith
    have hA_nn : 0 ≤ gaussApprox2 1.01 1.23345 t := by
      rw [gaussApprox2_def]; exact Real.sqrt_nonneg _
    have hA_lt : gaussApprox2 1.01 1.23345 t < 0.00024 := by
      have he1 := Real.add_one_le_exp (-(1.01 : ℝ) ^ 2 * t ^ 2 / 2)
      have he2 := Real.add_one_le_exp (-(1.23345 : ℝ) ^ 2 * t ^ 2 / 2)
      have ht2 : t ^ 2 ≤ (2 / 10000 : ℝ) ^ 2 := by nlinarith
      rw [gaussApprox2_def]
      exact (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  · push Not at hsmall
    by_cases hmid : t ≤ 40000 / 10000
    · obtain ⟨w, hw_ok, hw_t⟩ := exists_eq14Wit_mem_Icc ⟨hsmall.le, hmid⟩
      exact checkWit_sound hw_ok hw_t
    · push Not at hmid
      have h4 : (4 : ℝ) ≤ t := by linarith
      have hexp1 : Real.exp (-1 : ℝ) ≤ 3 / 8 := by
        have h := Real.exp_neg_le_expNegTaylorPoly_odd 2 (zero_le_one : (0 : ℝ) ≤ 1)
        have hv : Real.expNegTaylorPoly (2 * 2 + 1) (1 : ℝ) = 3 / 8 := by
          simp [Real.expNegTaylorPoly_def, Finset.sum_range_succ]; norm_num
        linarith
      have hexp8 : Real.exp (-(4 : ℝ) ^ 2 / 2) ≤ (3 / 8 : ℝ) ^ 8 := by
        rw [show -(4 : ℝ) ^ 2 / 2 = (8 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hexp1 8
      have hPm4 : (0.99976 : ℝ) < lowerBoundPm 4 := by
        rw [lowerBoundPm_def]
        exact Real.lt_sqrt_of_sq_lt
          (by linarith [show (3 / 8 : ℝ) ^ 8 < 1 - (0.99976 : ℝ) ^ 2 by norm_num])
      have hPmt : lowerBoundPm 4 ≤ lowerBoundPm t := by
        rw [lowerBoundPm_def, lowerBoundPm_def]
        exact Real.sqrt_le_sqrt (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1)
      have hP_lo : (0.99976 : ℝ) < gaussProb t :=
        hPm4.trans (hPmt.trans_lt (lowerBoundPm_lt_gaussProb (by linarith)))
      have hP_hi : gaussProb t < 1 := gaussProb_lt_one t
      have hA_lo : (0.99976 : ℝ) < gaussApprox2 1.01 1.23345 t := by
        let kFn : ℕ → ℝ := fun n ↦ if n ≤ 1 then 1.01 else 1.23345
        have hk : ∀ n ∈ Finset.Icc 1 2, (1 : ℝ) ≤ kFn n := fun n _ ↦ by
          dsimp [kFn]; split_ifs <;> norm_num
        have hge := lowerBoundPm_le_gaussApprox (N := 2) (by decide) hk t
        rw [gaussApprox_two] at hge
        simp only [kFn, Nat.reduceLeDiff, ↓reduceIte, show ¬ (2 ≤ 1) by decide] at hge
        exact hPm4.trans_le (hPmt.trans hge)
      have hA_hi : gaussApprox2 1.01 1.23345 t < 1 := by
        rw [gaussApprox2_def]
        exact (Real.sqrt_lt' one_pos).mpr
          (by linarith [Real.exp_pos (-(1.01 : ℝ) ^ 2 * t ^ 2 / 2),
            Real.exp_pos (-(1.23345 : ℝ) ^ 2 * t ^ 2 / 2)])
      exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-! ### Certified point counterexamples for Section 5 and Appendix A rounded thresholds -/

private lemma lower_gaussProb_of_even_taylor (m : ℕ) {t v lo : ℝ} (ht : 0 < t) (hv0 : 0 ≤ v)
    (hv : v < Real.gaussianTailTaylorPoly (2 * m) t) (hmul : lo ≤ 0.7978845608 * v) :
    lo < gaussProb t := by
  have hp_int := Real.gaussianTailTaylorPoly_even_lt_integral m ht
  have hprod := mul_lt_mul'' Real.sqrt_two_div_pi_gt hv (by norm_num) hv0
  rw [gaussProb_eq_sqrt_two_div_pi_mul_integral]
  exact (hmul.trans_lt hprod).trans
    (mul_lt_mul_of_pos_left hp_int (Real.sqrt_pos.mpr (by positivity)))

private lemma expNegTaylorPoly_even_lt_neg_div (m : ℕ) {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    Real.expNegTaylorPoly (2 * m) (k ^ 2 * t ^ 2 / 2) < Real.exp (-k ^ 2 * t ^ 2 / 2) := by
  rw [show -k ^ 2 * t ^ 2 / 2 = -(k ^ 2 * t ^ 2 / 2) by ring]
  exact Real.expNegTaylorPoly_even_lt_exp_neg m (by positivity)

/-- Counterexample showing the Section 5 half-step residual exceeds `0.000015` at $t = 0.5325$
(`gauss.tex` line 276; actual discrepancy $\approx 0.00001586$). -/
theorem not_abs_gaussProb_sub_gaussApproxHalfStep_le :
    ¬ (|gaussProb 0.5325 - gaussApproxHalfStep 1.025187 1.1249 1.31336 0.5325| ≤ 0.000015) := by
  have hv : (0.5083696 : ℝ) < Real.gaussianTailTaylorPoly (2 * 4) 0.5325 := by
    simp only [Real.gaussianTailTaylorPoly_def, show 2 * 4 = 8 by norm_num,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hp : (0.4056202 : ℝ) < gaussProb 0.5325 :=
    lower_gaussProb_of_even_taylor 4 (by norm_num) (by norm_num) hv (by norm_num)
  have htay : 1 - (1 / 2 : ℝ) *
      Real.expNegTaylorPoly (2 * 4) ((1.025187 : ℝ) ^ 2 * 0.5325 ^ 2 / 2) -
      (1 / 4 : ℝ) * Real.expNegTaylorPoly (2 * 4) ((1.1249 : ℝ) ^ 2 * 0.5325 ^ 2 / 2) -
      (1 / 4 : ℝ) * Real.expNegTaylorPoly (2 * 4) ((1.31336 : ℝ) ^ 2 * 0.5325 ^ 2 / 2) <
      (0.4056045 : ℝ) ^ 2 := by
    simp only [Real.expNegTaylorPoly_def, show 2 * 4 = 8 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hhs : gaussApproxHalfStep 1.025187 1.1249 1.31336 0.5325 < 0.4056045 := by
    rw [gaussApproxHalfStep_def, gaussApproxHalfStepSq_def]
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    linarith [expNegTaylorPoly_even_lt_neg_div 4 (by norm_num : (0 : ℝ) < 1.025187)
        (by norm_num : (0 : ℝ) < 0.5325),
      expNegTaylorPoly_even_lt_neg_div 4 (by norm_num : (0 : ℝ) < 1.1249)
        (by norm_num : (0 : ℝ) < 0.5325),
      expNegTaylorPoly_even_lt_neg_div 4 (by norm_num : (0 : ℝ) < 1.31336)
        (by norm_num : (0 : ℝ) < 0.5325)]
  intro h
  linarith [(abs_le.mp h).2]

/-- Counterexample showing the Section 5 $N = 4$ residual exceeds `0.00001` at $t = 0.4010$
(`gauss.tex` line 321; actual discrepancy $\approx 0.00001034$). -/
theorem not_abs_gaussProb_sub_gaussApprox4_le :
    ¬ (|gaussProb 0.4010 - gaussApprox4 1.00725 1.04665 1.12192 1.3129 0.4010| ≤ 0.00001) := by
  have hv : (0.3905074 : ℝ) < Real.gaussianTailTaylorPoly (2 * 3) 0.4010 := by
    simp only [Real.gaussianTailTaylorPoly_def, show 2 * 3 = 6 by norm_num,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hp : (0.3115798 : ℝ) < gaussProb 0.4010 :=
    lower_gaussProb_of_even_taylor 3 (by norm_num) (by norm_num) hv (by norm_num)
  have htay : 1 - (1 / 4 : ℝ) *
      (Real.expNegTaylorPoly (2 * 3) ((1.00725 : ℝ) ^ 2 * 0.4010 ^ 2 / 2) +
       Real.expNegTaylorPoly (2 * 3) ((1.04665 : ℝ) ^ 2 * 0.4010 ^ 2 / 2) +
       Real.expNegTaylorPoly (2 * 3) ((1.12192 : ℝ) ^ 2 * 0.4010 ^ 2 / 2) +
       Real.expNegTaylorPoly (2 * 3) ((1.3129 : ℝ) ^ 2 * 0.4010 ^ 2 / 2)) <
      (0.3115696 : ℝ) ^ 2 := by
    simp only [Real.expNegTaylorPoly_def, show 2 * 3 = 6 by norm_num, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hp4 : gaussApprox4 1.00725 1.04665 1.12192 1.3129 0.4010 < 0.3115696 := by
    rw [gaussApprox4_def]
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    linarith [expNegTaylorPoly_even_lt_neg_div 3 (by norm_num : (0 : ℝ) < 1.00725)
        (by norm_num : (0 : ℝ) < 0.4010),
      expNegTaylorPoly_even_lt_neg_div 3 (by norm_num : (0 : ℝ) < 1.04665)
        (by norm_num : (0 : ℝ) < 0.4010),
      expNegTaylorPoly_even_lt_neg_div 3 (by norm_num : (0 : ℝ) < 1.12192)
        (by norm_num : (0 : ℝ) < 0.4010),
      expNegTaylorPoly_even_lt_neg_div 3 (by norm_num : (0 : ℝ) < 1.3129)
        (by norm_num : (0 : ℝ) < 0.4010)]
  intro h
  linarith [(abs_le.mp h).2]

/-- Counterexample showing the Appendix A empirical rule $|\Delta_p(N, 1)| < 0.09 / N$
(`gauss.tex` line 424) fails for $N = 2$ (where $\Delta_N(2, 1) \approx 0.0506 > 0.045$). -/
theorem not_abs_upperBoundaryDelta_two_one_lt :
    ¬ (|upperBoundaryDelta 2 1| < 0.09 / 2) := by
  have hp_int := Real.integral_lt_gaussianTailTaylorPoly_odd 3 zero_lt_one
  have hv : Real.gaussianTailTaylorPoly (2 * 3 + 1) 1 < 0.855625 := by
    simp only [Real.gaussianTailTaylorPoly_def, show 2 * 3 + 1 = 7 by norm_num,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hnn : 0 ≤ Real.gaussianTailTaylorPoly (2 * 3 + 1) 1 :=
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ (Real.exp_pos _).le).trans hp_int.le
  have hp_val : Real.sqrt (2 / Real.pi) * Real.gaussianTailTaylorPoly (2 * 3 + 1) 1 < 0.682690 :=
    (mul_lt_mul'' Real.sqrt_two_div_pi_lt hv (Real.sqrt_nonneg _) hnn).trans_le (by norm_num)
  have hp : gaussProb 1 < 0.682690 := by
    rw [gaussProb_eq_sqrt_two_div_pi_mul_integral]
    exact (mul_lt_mul_of_pos_left hp_int (Real.sqrt_pos.mpr (by positivity))).trans hp_val
  have hcos_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    rw [Real.cos_sq, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]; ring
  have hk1_sq : (1.170 : ℝ) ≤ (partitionKMax 2 1) ^ 2 := by
    have h2 : Real.sqrt 2 ≤ 1.415 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hinv : (Real.cos (Real.pi / 8) ^ 2)⁻¹ = 4 - 2 * Real.sqrt 2 := by
      rw [hcos_sq]; apply inv_eq_of_mul_eq_one_right
      linear_combination -(1 / 2 : ℝ) * Real.sq_sqrt zero_le_two
    rw [partitionKMax_def,
      show Real.pi * (1 : ℕ) / (4 * (2 : ℕ)) = Real.pi / 8 by push_cast; ring, inv_pow, hinv]
    linarith
  have hk2_sq : (partitionKMax 2 2) ^ 2 = 2 := by
    rw [partitionKMax_def,
      show Real.pi * (2 : ℕ) / (4 * (2 : ℕ)) = Real.pi / 4 by push_cast; ring,
      Real.cos_pi_div_four, inv_pow, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have he1 : Real.exp (-(partitionKMax 2 1) ^ 2 * (1 : ℝ) ^ 2 / 2) ≤
      Real.expNegTaylorPoly (2 * 3 + 1) 0.585 :=
    (Real.exp_le_exp.mpr (by linarith)).trans
      (Real.exp_neg_le_expNegTaylorPoly_odd 3 (by norm_num))
  have he2 : Real.exp (-(partitionKMax 2 2) ^ 2 * (1 : ℝ) ^ 2 / 2) ≤
      Real.expNegTaylorPoly (2 * 3 + 1) 1 := by
    rw [hk2_sq, show -(2 : ℝ) * 1 ^ 2 / 2 = -1 by ring]
    exact Real.exp_neg_le_expNegTaylorPoly_odd 3 (by norm_num)
  have htay : (0.7330 : ℝ) ^ 2 <
      1 - (1 / 2 : ℝ) * (Real.expNegTaylorPoly (2 * 3 + 1) 0.585 +
        Real.expNegTaylorPoly (2 * 3 + 1) 1) := by
    simp only [Real.expNegTaylorPoly_def, show 2 * 3 + 1 = 7 by norm_num,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hum : (0.7330 : ℝ) < extremalUpper 2 1 := by
    rw [extremalUpper_def, extremalUpperSq_def, gaussApproxSq_def,
      show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)]
    refine Real.lt_sqrt_of_sq_lt ?_
    norm_num at he1 he2 ⊢
    linarith
  rw [upperBoundaryDelta_def]
  intro h
  linarith [(abs_lt.mp h).2]

end Papers.arxiv_2202_12394
