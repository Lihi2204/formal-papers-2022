module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polona Durcik and Mario Stipčić,
   "Quantitative bounds for products of simplices in subsets of the unit cube",
   arXiv:2206.10004 (2022-06-20), https://arxiv.org/abs/2206.10004. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2206_10004.SimplexMeasure

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spherical Fourier Decay and Inverse-Distance Bounds

This module proves the two spherical-measure estimates used in the uniform-part analysis of
multilinear simplex counting forms:

1. **Van der Corput oscillatory decay on `S¹` and conditional circle measures**:
   Integration by parts and Jordan's inequality bound `∫ θ in 0..π, exp (-2π i R cos θ)` by
   `O((1 + R)^(-1/2))`, which lifts via rotational invariance and the cosine-sine circle
   parametrization to the Fourier transform of the uniform measure on `S¹ ⊆ ℝ²` and to the
   conditional circle measure `condSphereMeasure v lam ⟨d - 1, _⟩ x`.
2. **Kovač's inverse-distance expectation bound**:
   Using the Beta law of squared linear observables on `S^{m-1}` for `m ≥ 3` and the
   orthogonal-complement distance recurrence across `Fin.snoc`, we prove almost-everywhere
   positivity of `Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _)` and bound the
   expectation of its reciprocal under `simplexPrefixMeasure v lam (d - 1) _` by `O(‖η‖⁻¹)`.

## Main declarations

* `abs_integral_cexp_cos_le`: Van der Corput `O((1 + R)^(-1/2))` bound for
  `∫ θ in 0..π, exp (-2π i R cos θ)`.
* `norm_integral_cexp_uniformSphereMeasure_finTwo_le`: Fourier decay for
  `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))`.
* `norm_fourier_condCircleMeasure_le` and `norm_fourier_condCircleMeasure_le_inv_sqrt`: Fourier
  decay for the conditional circle measure `condSphereMeasure v lam ⟨d - 1, _⟩ x`.
* `lintegral_inv_sqrt_one_sub_sq_inner_uniformSphereMeasure_eq` and
  `lintegral_inv_sqrt_one_sub_sq_inner_uniformSphereMeasure_le`: spherical expectation formula and
  bound for `(1 - ⟪w, u⟫²)^(-1/2)` in dimension `m ≥ 3`.
* `infDist_span_snoc_eq`: orthogonal-complement distance recurrence under `Fin.snoc`.
* `ae_infDist_pos_simplexPrefixMeasure`: almost-everywhere positivity of distance to the prefix
  span when `η ≠ 0`.
* `lintegral_inv_dist_simplexPrefixMeasure_le`, `integrable_inv_dist_simplexPrefixMeasure`, and
  `integral_inv_dist_simplexPrefixMeasure_le`: Kovač's inverse-distance bound for
  `simplexPrefixMeasure v lam (d - 1) _`.

## Source correspondence

Formalizes the spherical Fourier decay and inverse-distance estimates in Section 5
(`\label{estFour}`–`\label{rotinv}`, lines 588–602) of `main.tex`
(Polona Durcik and Mario Stipčić,
*Quantitative bounds for products of simplices in subsets of the unit cube*, arXiv:2206.10004).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-! ### Van der Corput oscillatory decay and conditional circle Fourier bounds -/

section OscillatoryDecay

private lemma norm_cexp_neg_two_pi_mul_I_mul (t : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
  have heq : (-2 : ℂ) * Real.pi * Complex.I * (t : ℂ) =
      ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma cexp_neg_add_cexp_pos (t : ℝ) :
    Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) +
      Complex.exp (-2 * Real.pi * Complex.I * (-t : ℂ)) =
      ((2 * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) := by
  have h1 : (-2 : ℂ) * Real.pi * Complex.I * (t : ℂ) =
      (-(2 * Real.pi * (t : ℂ))) * Complex.I := by ring
  have h2 : (-2 : ℂ) * Real.pi * Complex.I * (-t : ℂ) =
      (2 * Real.pi * (t : ℂ)) * Complex.I := by ring
  rw [h1, h2, add_comm, ← Complex.two_cos]
  push_cast
  ring

private lemma integral_cexp_cos_eq_two_mul_real (R : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, Complex.exp (-2 * Real.pi * Complex.I * (R * Real.cos θ)) =
      ((2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos (2 * Real.pi * R * Real.cos θ) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun θ ↦ Complex.exp (-2 * Real.pi * Complex.I * (R * Real.cos θ))
  let g : ℝ → ℂ := fun θ ↦ Complex.exp (-2 * Real.pi * Complex.I * (-(R * Real.cos θ)))
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi, f θ =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) + (∫ θ in (Real.pi / 2)..Real.pi, f θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have hrefl : ∫ θ in (Real.pi / 2)..Real.pi, f θ = ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left g Real.pi
      (a := Real.pi / 2) (b := Real.pi)
    rw [sub_self, sub_half] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [f, g]
    rw [Real.cos_pi_sub]
    push_cast
    ring_nf
  have hsum_int :
      (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) + (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((2 * Real.cos (2 * Real.pi * R * Real.cos θ) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simpa [f, g, mul_assoc] using cexp_neg_add_cexp_pos (R * Real.cos θ)
  rw [hsplit, hrefl, hsum_int]
  simp_rw [Complex.ofReal_mul, Complex.ofReal_ofNat, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal]

private lemma abs_integral_cos_cos_ge_four {R : ℝ} (hR : 4 ≤ R) :
    |∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * Real.pi * R * Real.cos θ)| ≤
      (3 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ)) := by
  have hRpos : 0 < R := by linarith
  let δ : ℝ := R ^ (-(1 / 2 : ℝ))
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hRpos _
  have hδle : δ ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by norm_num [Real.rpow_neg]
    rw [← h4]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hR (by norm_num)
  have hδlt_pi2 : δ < Real.pi / 2 := by linarith [Real.two_le_pi]
  have hsin_pos : ∀ θ ∈ Set.uIcc δ (Real.pi / 2), 0 < Real.sin θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hδlt_pi2.le] at hθ
    exact Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hδpos hθ.1)
      (lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos]))
  have hsplit : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * Real.pi * R * Real.cos θ) =
      (∫ θ in (0 : ℝ)..δ, Real.cos (2 * Real.pi * R * Real.cos θ)) +
        (∫ θ in δ..(Real.pi / 2), Real.cos (2 * Real.pi * R * Real.cos θ)) := by
    have hc : Continuous fun θ : ℝ ↦ Real.cos (2 * Real.pi * R * Real.cos θ) := by fun_prop
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have hhead : |∫ θ in (0 : ℝ)..δ, Real.cos (2 * Real.pi * R * Real.cos θ)| ≤ δ := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ)
      (f := fun θ ↦ Real.cos (2 * Real.pi * R * Real.cos θ)) (C := 1) fun θ _ ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    simpa [Real.norm_eq_abs, abs_of_pos hδpos] using hbd
  let u : ℝ → ℝ := fun θ ↦ -(2 * Real.pi * R * Real.sin θ)⁻¹
  let u' : ℝ → ℝ := fun θ ↦ (2 * Real.pi * R)⁻¹ * (Real.cos θ / Real.sin θ ^ 2)
  let v : ℝ → ℝ := fun θ ↦ Real.sin (2 * Real.pi * R * Real.cos θ)
  let v' : ℝ → ℝ := fun θ ↦
    Real.cos (2 * Real.pi * R * Real.cos θ) * (-2 * Real.pi * R * Real.sin θ)
  have hu : ∀ θ ∈ Set.uIcc δ (Real.pi / 2), HasDerivAt u (u' θ) θ := by
    intro θ hθ
    have hsin0 : Real.sin θ ≠ 0 := (hsin_pos θ hθ).ne'
    have hinv : HasDerivAt (fun x ↦ (Real.sin x)⁻¹) (-Real.cos θ / Real.sin θ ^ 2) θ :=
      (Real.hasDerivAt_sin θ).inv hsin0
    convert hinv.const_mul (-(2 * Real.pi * R)⁻¹) using 1
    · ext x; dsimp only [u]; ring
    · dsimp only [u']; ring
  have hv : ∀ θ ∈ Set.uIcc δ (Real.pi / 2), HasDerivAt v (v' θ) θ := by
    intro θ _
    have hc : HasDerivAt (fun x ↦ 2 * Real.pi * R * Real.cos x)
        (2 * Real.pi * R * -Real.sin θ) θ :=
      (Real.hasDerivAt_cos θ).const_mul (2 * Real.pi * R)
    have hsin := (Real.hasDerivAt_sin (2 * Real.pi * R * Real.cos θ)).comp θ hc
    exact hsin.congr_deriv (by dsimp only [v']; ring)
  have hu'_cont : ContinuousOn u' (Set.uIcc δ (Real.pi / 2)) := by
    refine ContinuousOn.mul continuousOn_const ?_
    exact Real.continuous_cos.continuousOn.div ((Real.continuous_sin.pow 2).continuousOn)
      fun θ hθ ↦ pow_ne_zero 2 (hsin_pos θ hθ).ne'
  have hv'_cont : Continuous v' := by fun_prop
  have hibp : ∫ θ in δ..(Real.pi / 2), Real.cos (2 * Real.pi * R * Real.cos θ) =
      u (Real.pi / 2) * v (Real.pi / 2) - u δ * v δ - ∫ θ in δ..(Real.pi / 2), u' θ * v θ := by
    have hcongr : ∫ θ in δ..(Real.pi / 2), Real.cos (2 * Real.pi * R * Real.cos θ) =
        ∫ θ in δ..(Real.pi / 2), u θ * v' θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      have hsin0 : Real.sin θ ≠ 0 := (hsin_pos θ hθ).ne'
      have hden : 2 * Real.pi * R * Real.sin θ ≠ 0 := by positivity
      dsimp only [u, v']
      field_simp [hden]
    rw [hcongr]
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      hu'_cont.intervalIntegrable (hv'_cont.intervalIntegrable _ _)
  have hv_pi2 : v (Real.pi / 2) = 0 := by simp [v]
  have hrem_abs : |∫ θ in δ..(Real.pi / 2), u' θ * v θ| ≤
      (2 * Real.pi * R)⁻¹ * (Real.sin δ)⁻¹ := by
    have hmono : |∫ θ in δ..(Real.pi / 2), u' θ * v θ| ≤
        ∫ θ in δ..(Real.pi / 2), u' θ := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hδlt_pi2.le
        (Filter.Eventually.of_forall fun θ hθ ↦ ?_) (hu'_cont.intervalIntegrable (μ := volume))
      have hcos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hδpos, hθ.1, Real.pi_pos], hθ.2⟩
      have hu'0 : 0 ≤ u' θ := by
        dsimp only [u']
        exact mul_nonneg (by positivity) (div_nonneg hcos0 (sq_nonneg _))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu'0]
      exact mul_le_of_le_one_right hu'0 (Real.abs_sin_le_one _)
    have hint_u' : ∫ θ in δ..(Real.pi / 2), u' θ =
        (2 * Real.pi * R)⁻¹ * ((Real.sin δ)⁻¹ - 1) := by
      have hF : ∀ θ ∈ Set.uIcc δ (Real.pi / 2),
          HasDerivAt (fun x ↦ -(Real.sin x)⁻¹) (Real.cos θ / Real.sin θ ^ 2) θ := by
        intro θ hθ
        have hsin0 : Real.sin θ ≠ 0 := (hsin_pos θ hθ).ne'
        convert ((Real.hasDerivAt_sin θ).inv hsin0).neg using 1
        ring
      have hcont_div : ContinuousOn (fun θ ↦ Real.cos θ / Real.sin θ ^ 2)
          (Set.uIcc δ (Real.pi / 2)) :=
        Real.continuous_cos.continuousOn.div ((Real.continuous_sin.pow 2).continuousOn)
          fun θ hθ ↦ pow_ne_zero 2 (hsin_pos θ hθ).ne'
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont_div.intervalIntegrable
      simp only [u', intervalIntegral.integral_const_mul, hftc, Real.sin_pi_div_two, inv_one]
      ring
    rw [hint_u'] at hmono
    refine hmono.trans ?_
    have hle : (Real.sin δ)⁻¹ - 1 ≤ (Real.sin δ)⁻¹ := sub_le_self _ zero_le_one
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hbd_delta : |u δ * v δ| ≤ (2 * Real.pi * R * Real.sin δ)⁻¹ := by
    have hsinδ : 0 < Real.sin δ := hsin_pos δ Set.left_mem_uIcc
    have huδ : |u δ| = (2 * Real.pi * R * Real.sin δ)⁻¹ := by
      dsimp only [u]
      rw [abs_neg, abs_inv, abs_of_pos (by positivity)]
    rw [abs_mul, huδ]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have htail : |∫ θ in δ..(Real.pi / 2), Real.cos (2 * Real.pi * R * Real.cos θ)| ≤
      (Real.pi * R * Real.sin δ)⁻¹ := by
    rw [hibp, hv_pi2, mul_zero, zero_sub]
    calc |-(u δ * v δ) - ∫ θ in δ..(Real.pi / 2), u' θ * v θ|
        ≤ |-(u δ * v δ)| + |∫ θ in δ..(Real.pi / 2), u' θ * v θ| := abs_sub _ _
      _ = |u δ * v δ| + |∫ θ in δ..(Real.pi / 2), u' θ * v θ| := by rw [abs_neg]
      _ ≤ (2 * Real.pi * R * Real.sin δ)⁻¹ + (2 * Real.pi * R)⁻¹ * (Real.sin δ)⁻¹ :=
        add_le_add hbd_delta hrem_abs
      _ = (Real.pi * R * Real.sin δ)⁻¹ := by
        have hsinδ : Real.sin δ ≠ 0 := (hsin_pos δ Set.left_mem_uIcc).ne'
        field_simp [hsinδ, Real.pi_ne_zero, hRpos.ne']
        ring
  have hjordan : 2 / Real.pi * δ ≤ Real.sin δ :=
    Real.mul_le_sin hδpos.le (hδle.trans (by linarith [Real.two_le_pi]))
  have hsin_bd : (Real.pi * R * Real.sin δ)⁻¹ ≤ (1 / 2 : ℝ) * δ := by
    have hmul : 2 * R * δ ≤ Real.pi * R * Real.sin δ := by
      calc 2 * R * δ = Real.pi * R * (2 / Real.pi * δ) := by field_simp [Real.pi_ne_zero]
        _ ≤ Real.pi * R * Real.sin δ := by gcongr
    have hinv : (Real.pi * R * Real.sin δ)⁻¹ ≤ (2 * R * δ)⁻¹ :=
      inv_anti₀ (by positivity) hmul
    refine hinv.trans_eq ?_
    have hRδ : R * δ ^ 2 = 1 := by
      dsimp only [δ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
      norm_num [Real.rpow_neg_one, mul_inv_cancel₀ hRpos.ne']
    field_simp [hRpos.ne', hδpos.ne']
    nlinarith
  calc |∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * Real.pi * R * Real.cos θ)|
      ≤ |∫ θ in (0 : ℝ)..δ, Real.cos (2 * Real.pi * R * Real.cos θ)| +
          |∫ θ in δ..(Real.pi / 2), Real.cos (2 * Real.pi * R * Real.cos θ)| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ δ + (1 / 2 : ℝ) * δ := add_le_add hhead (htail.trans hsin_bd)
    _ = (3 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ)) := by dsimp [δ]; ring

/-- **Van der Corput oscillatory decay on `S¹`.** The integral of
`θ ↦ exp (-2π i R cos θ)` over `[0, π]` decays like `(1 + R)^(-1/2)` for `0 ≤ R`. -/
theorem abs_integral_cexp_cos_le :
    ∃ C > 0, ∀ R : ℝ, 0 ≤ R →
      ‖∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp (-2 * Real.pi * Complex.I * (R * Real.cos θ))‖ ≤
        C * (1 + R) ^ (-(1 / 2 : ℝ)) := by
  refine ⟨Real.pi * √5, by positivity, fun R hR ↦ ?_⟩
  by_cases hR4 : R < 4
  · have hnorm : ‖∫ θ in (0 : ℝ)..Real.pi,
        Complex.exp (-2 * Real.pi * Complex.I * (R * Real.cos θ))‖ ≤ Real.pi := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi)
        (f := fun θ ↦ Complex.exp (-2 * Real.pi * Complex.I * (R * Real.cos θ))) (C := 1)
        fun θ _ ↦ by simpa using (norm_cexp_neg_two_pi_mul_I_mul (R * Real.cos θ)).le
      simpa [abs_of_pos Real.pi_pos] using hbd
    have h1R_pos : 0 < 1 + R := by linarith
    have hsqrt : (1 + R) ^ (1 / 2 : ℝ) ≤ √5 := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (by linarith)
    have hinv : 1 ≤ √5 * (1 + R) ^ (-(1 / 2 : ℝ)) := by
      calc (1 : ℝ) = (1 + R) ^ (1 / 2 : ℝ) * (1 + R) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add h1R_pos]; norm_num
        _ ≤ √5 * (1 + R) ^ (-(1 / 2 : ℝ)) := by gcongr
    calc ‖∫ θ in (0 : ℝ)..Real.pi,
            Complex.exp (-2 * Real.pi * Complex.I * (R * Real.cos θ))‖
        ≤ Real.pi * 1 := by linarith
      _ ≤ Real.pi * (√5 * (1 + R) ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = Real.pi * √5 * (1 + R) ^ (-(1 / 2 : ℝ)) := by ring
  · have hR_ge : 4 ≤ R := not_lt.mp hR4
    have hRpos : 0 < R := by linarith
    have hmain := abs_integral_cos_cos_ge_four hR_ge
    rw [integral_cexp_cos_eq_two_mul_real, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos two_pos]
    have h1R_le : 1 + R ≤ 2 * R := by linarith
    have hrpow : R ^ (-(1 / 2 : ℝ)) ≤ √2 * (1 + R) ^ (-(1 / 2 : ℝ)) := by
      have h1 : (2 * R) ^ (-(1 / 2 : ℝ)) ≤ (1 + R) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) h1R_le (by norm_num)
      rw [Real.mul_rpow (by norm_num) hRpos.le] at h1
      have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (√2)⁻¹ := by
        rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
      rw [h2] at h1
      calc R ^ (-(1 / 2 : ℝ)) = √2 * ((√2)⁻¹ * R ^ (-(1 / 2 : ℝ))) := by
            field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
        _ ≤ √2 * (1 + R) ^ (-(1 / 2 : ℝ)) := by gcongr
    have hconst : 3 * √2 ≤ Real.pi * √5 := by
      have hsq : (3 * √2) ^ 2 ≤ (Real.pi * √5) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        nlinarith [Real.two_le_pi]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    calc 2 * |∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * Real.pi * R * Real.cos θ)|
        ≤ 2 * ((3 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = 3 * R ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ 3 * (√2 * (1 + R) ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = (3 * √2) * (1 + R) ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ (Real.pi * √5) * (1 + R) ^ (-(1 / 2 : ℝ)) := by gcongr

private lemma integral_cexp_uniformSphereMeasure_finTwo_eq (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        Complex.exp (-2 * Real.pi * Complex.I * (‖ξ‖ * Real.cos θ)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨f, hf⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval ξ
    ⟨0, by rw [hfin]; omega⟩
  let e₀ := finCongr hfin
  let f' : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    f.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e₀)
  have h0 : e₀.symm 0 = ⟨0, by rw [hfin]; omega⟩ := Fin.ext rfl
  have hf' : ∀ u, ⟪ξ, u⟫_ℝ = ‖ξ‖ * f' u 0 := fun u ↦ by
    have hval : f' u 0 = f u (e₀.symm 0) := rfl
    rw [hval, h0]
    exact hf u
  let fs : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Subtype.map f' fun x hx ↦ by simpa using hx
  have hfs_meas : Measurable fs := f'.continuous.measurable.subtype_map _
  have hmap_f : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).map fs =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) :=
    f'.map_uniformSphereMeasure
  let g : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ := fun u ↦
    Complex.exp (-2 * Real.pi * Complex.I * (‖ξ‖ * (u : EuclideanSpace ℝ (Fin 2)) 0))
  have hg_cont : Continuous g := by fun_prop
  have h1 : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, g u
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
    conv_rhs => rw [← hmap_f, integral_map hfs_meas.aemeasurable hg_cont.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp [g, fs, hf']
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcircle_meas : Measurable (TauCeti.circleSphereHomeomorph :
      AddCircle (2 * Real.pi) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    TauCeti.circleSphereHomeomorph.continuous.measurable
  have h2 : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, g u
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      ∫ t : AddCircle (2 * Real.pi), g (TauCeti.circleSphereHomeomorph t)
        ∂AddCircle.haarAddCircle := by
    rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
      integral_map hcircle_meas.aemeasurable hg_cont.aestronglyMeasurable]
  have h3 : ∫ t : AddCircle (2 * Real.pi), g (TauCeti.circleSphereHomeomorph t)
        ∂AddCircle.haarAddCircle =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-2 * Real.pi * Complex.I * (‖ξ‖ * Real.cos θ)) := by
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0]
    simp only [zero_add, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [g, TauCeti.circleSphereHomeomorph_coe]
  let φ : ℝ → ℂ := fun θ ↦ Complex.exp (-2 * Real.pi * Complex.I * (‖ξ‖ * Real.cos θ))
  have hφ_cont : Continuous φ := by fun_prop
  have h4 : ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, φ θ := by
    have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ =
        (∫ θ in (0 : ℝ)..Real.pi, φ θ) + (∫ θ in Real.pi..(2 * Real.pi), φ θ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hφ_cont.intervalIntegrable _ _) (hφ_cont.intervalIntegrable _ _)).symm
    have hrefl : ∫ θ in Real.pi..(2 * Real.pi), φ θ = ∫ θ in (0 : ℝ)..Real.pi, φ θ := by
      have hcomp := intervalIntegral.integral_comp_sub_left φ (2 * Real.pi)
        (a := Real.pi) (b := 2 * Real.pi)
      rw [sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [φ, Real.cos_two_pi_sub]
    rw [hsplit, hrefl, two_mul]
  rw [h1, h2, h3]
  change (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ = _
  rw [h4]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp only [φ]
  field_simp [hpi]

/-- **Fourier decay of the uniform circle measure on `S¹ ⊆ ℝ²`.** -/
theorem norm_integral_cexp_uniformSphereMeasure_finTwo_le :
    ∃ C > 0, ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ‖∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Complex.exp (-2 * Real.pi * Complex.I *
            ⟪ξ, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))‖ ≤
        C * (1 + ‖ξ‖) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := abs_integral_cexp_cos_le
  refine ⟨C₀ / Real.pi, div_pos hC₀ Real.pi_pos, fun ξ ↦ ?_⟩
  rw [integral_cexp_uniformSphereMeasure_finTwo_eq ξ, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc (Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp (-2 * Real.pi * Complex.I * (‖ξ‖ * Real.cos θ))‖
      ≤ (Real.pi)⁻¹ * (C₀ * (1 + ‖ξ‖) ^ (-(1 / 2 : ℝ))) := by
        gcongr; exact hbd ‖ξ‖ (norm_nonneg ξ)
    _ = (C₀ / Real.pi) * (1 + ‖ξ‖) ^ (-(1 / 2 : ℝ)) := by ring

/-- **Fourier decay of the conditional circle measure `condSphereMeasure`.**
For `1 ≤ d` and linearly independent `v`, the Fourier transform of the `(d - 1)`-th conditional
measure at a linearly independent prefix `x` decays as `(1 + lam * dist(ξ, span x))^(-1/2)`. -/
theorem norm_fourier_condCircleMeasure_le {d : ℕ} (hd : 1 ≤ d)
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : LinearIndependent ℝ v) :
    ∃ C > 0, ∀ lam > 0, ∀ x : Fin (d - 1) → EuclideanSpace ℝ (Fin (d + 1)),
      LinearIndependent ℝ x →
      ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
        ‖∫ y : EuclideanSpace ℝ (Fin (d + 1)),
            Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, y⟫_ℝ)
            ∂(condSphereMeasure v lam ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ x)‖ ≤
          C * (1 + lam * Metric.infDist ξ (Submodule.span ℝ (Set.range x) : Set _)) ^
            (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hS1⟩ := norm_integral_cexp_uniformSphereMeasure_finTwo_le
  let j : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  let κ : ℝ := ‖embedFinSucc d (v j)‖ * simplexStepRadius v j
  have hκ_pos : 0 < κ := mul_pos
    (norm_pos_iff.mpr ((linearIndependent_embedFinSucc hv).ne_zero j))
    (simplexStepRadius_pos hv j)
  let c₀ : ℝ := min 1 κ
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_one hκ_pos
  refine ⟨C₀ * c₀ ^ (-(1 / 2 : ℝ)), mul_pos hC₀ (Real.rpow_pos_of_pos hc₀_pos _),
    fun lam hlam x hx ξ ↦ ?_⟩
  have hm2 : 2 = d + 1 - j.1 := by dsimp [j]; omega
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1 - j.1)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hm2)
  let R₀ := simplexOrthoComp (Nat.le_succ_of_le j.2.le) x
  let Q : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    R₀.comp e.toLinearIsometry
  let U := Submodule.span ℝ (Set.range x)
  have hQ_range : LinearMap.range Q.toLinearMap = Uᗮ := by
    rw [show Q.toLinearMap = R₀.toLinearMap.comp e.toLinearMap from rfl, LinearMap.range_comp,
      show LinearMap.range e.toLinearMap = ⊤ from LinearEquiv.range e.toLinearEquiv,
      Submodule.map_top]
    exact range_simplexOrthoComp_eq_orthogonal (Nat.le_succ_of_le j.2.le) hx
  have hproj_mem : Uᗮ.starProjection ξ ∈ LinearMap.range Q.toLinearMap := by
    rw [hQ_range]; exact Submodule.starProjection_apply_mem _ _
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hproj_mem
  change Q u = Uᗮ.starProjection ξ at hu
  have hu_norm : ‖u‖ = Metric.infDist ξ (U : Set _) := by
    rw [← Q.norm_map, hu, ← U.dist_starProjection_eq_infDist ξ, dist_eq_norm,
      Submodule.starProjection_orthogonal_val]
  have hinner_Q : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪ξ, Q z⟫_ℝ = ⟪u, z⟫_ℝ := fun z ↦ by
    have hQmem : Q z ∈ Uᗮ := hQ_range ▸ LinearMap.mem_range_self _ z
    have hsplit : ξ = U.starProjection ξ + Uᗮ.starProjection ξ :=
      (U.starProjection_add_starProjection_orthogonal ξ).symm
    conv_lhs => rw [hsplit]
    rw [inner_add_left, ← hu, Q.inner_map_map,
      (Submodule.mem_orthogonal _ _).mp hQmem _ (Submodule.starProjection_apply_mem _ _),
      zero_add]
  let a : ℝ := lam * ‖embedFinSucc d (v j)‖
  let r : ℝ := simplexStepRadius v j
  let c : EuclideanSpace ℝ (Fin (d + 1)) := simplexCenter v j x
  let F : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - j.1))) 1 → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun z ↦ a • (c + r • R₀ (z : _))
  have hF_meas : Measurable F := by fun_prop
  let es : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - j.1))) 1 :=
    Subtype.map e fun z hz ↦ by simpa using hz
  have hes_meas : Measurable es := e.continuous.measurable.subtype_map _
  have hmap_e : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).map es =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1 - j.1))) :=
    e.map_uniformSphereMeasure
  let integrand : EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
    fun y ↦ Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, y⟫_ℝ)
  have hint_cont : Continuous integrand := by fun_prop
  have hrewrite : ∫ y : EuclideanSpace ℝ (Fin (d + 1)), integrand y
        ∂(condSphereMeasure v lam j x) =
      Complex.exp (-2 * Real.pi * Complex.I * (a * ⟪ξ, c⟫_ℝ)) *
        ∫ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Complex.exp (-2 * Real.pi * Complex.I *
            ⟪(a * r) • u, (z : EuclideanSpace ℝ (Fin 2))⟫_ℝ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
    have hmap1 := integral_map
      (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1 - j.1))))
      hF_meas.aemeasurable hint_cont.aestronglyMeasurable
    have hmap2 := integral_map
      (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
      hes_meas.aemeasurable
      (hint_cont.comp (by fun_prop : Continuous F)).aestronglyMeasurable
    rw [hmap_e] at hmap2
    rw [condSphereMeasure_def, hmap1]
    change ∫ z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - j.1))) 1, (integrand ∘ F) z
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1 - j.1))) = _
    rw [hmap2, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hFz : F (es z) = a • (c + r • Q (z : _)) := rfl
    simp only [Function.comp_apply, integrand, hFz, inner_smul_right, inner_add_right,
      hinner_Q (z : _), real_inner_smul_left]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphase : ‖Complex.exp (-2 * Real.pi * Complex.I * (a * ⟪ξ, c⟫_ℝ))‖ = 1 := by
    simpa using norm_cexp_neg_two_pi_mul_I_mul (a * ⟪ξ, c⟫_ℝ)
  rw [hrewrite, norm_mul, hphase, one_mul]
  have har_pos : 0 < a * r := mul_pos (mul_pos hlam
    (norm_pos_iff.mpr ((linearIndependent_embedFinSucc hv).ne_zero j)))
    (simplexStepRadius_pos hv j)
  have hnorm_ar : ‖(a * r) • u‖ = lam * κ * Metric.infDist ξ (U : Set _) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos har_pos, hu_norm]
    dsimp only [a, r, κ]
    ring
  have hdecay := hS1 ((a * r) • u)
  rw [hnorm_ar] at hdecay
  have hdist_nn : 0 ≤ Metric.infDist ξ (U : Set _) := Metric.infDist_nonneg
  have hcomp_base : c₀ * (1 + lam * Metric.infDist ξ (U : Set _)) ≤
      1 + lam * κ * Metric.infDist ξ (U : Set _) := by
    calc c₀ * (1 + lam * Metric.infDist ξ (U : Set _))
        = c₀ + c₀ * (lam * Metric.infDist ξ (U : Set _)) := by ring
      _ ≤ 1 + κ * (lam * Metric.infDist ξ (U : Set _)) :=
        add_le_add (min_le_left _ _)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg hlam.le hdist_nn))
      _ = 1 + lam * κ * Metric.infDist ξ (U : Set _) := by ring
  have hrpow_le : (1 + lam * κ * Metric.infDist ξ (U : Set _)) ^ (-(1 / 2 : ℝ)) ≤
      c₀ ^ (-(1 / 2 : ℝ)) * (1 + lam * Metric.infDist ξ (U : Set _)) ^ (-(1 / 2 : ℝ)) := by
    have hpos_lhs : 0 < c₀ * (1 + lam * Metric.infDist ξ (U : Set _)) :=
      mul_pos hc₀_pos (by linarith [mul_nonneg hlam.le hdist_nn])
    calc (1 + lam * κ * Metric.infDist ξ (U : Set _)) ^ (-(1 / 2 : ℝ))
        ≤ (c₀ * (1 + lam * Metric.infDist ξ (U : Set _))) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hpos_lhs hcomp_base (by norm_num)
      _ = c₀ ^ (-(1 / 2 : ℝ)) * (1 + lam * Metric.infDist ξ (U : Set _)) ^ (-(1 / 2 : ℝ)) :=
          Real.mul_rpow hc₀_pos.le (by linarith [mul_nonneg hlam.le hdist_nn])
  calc ‖∫ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Complex.exp (-2 * Real.pi * Complex.I * ⟪(a * r) • u, (z : _)⟫_ℝ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))‖
      ≤ C₀ * (1 + lam * κ * Metric.infDist ξ (U : Set _)) ^ (-(1 / 2 : ℝ)) := hdecay
    _ ≤ C₀ * (c₀ ^ (-(1 / 2 : ℝ)) *
          (1 + lam * Metric.infDist ξ (U : Set _)) ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = C₀ * c₀ ^ (-(1 / 2 : ℝ)) *
          (1 + lam * Metric.infDist ξ (U : Set _)) ^ (-(1 / 2 : ℝ)) := by ring

/-- **Homogeneous Fourier decay corollary for `condSphereMeasure`.**
When `0 < Metric.infDist ξ (Submodule.span ℝ (Set.range x) : Set _)`, the `1 + ...` in the
decay bound can be dropped. -/
theorem norm_fourier_condCircleMeasure_le_inv_sqrt {d : ℕ} (hd : 1 ≤ d)
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : LinearIndependent ℝ v) :
    ∃ C > 0, ∀ lam > 0, ∀ x : Fin (d - 1) → EuclideanSpace ℝ (Fin (d + 1)),
      LinearIndependent ℝ x →
      ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
        0 < Metric.infDist ξ (Submodule.span ℝ (Set.range x) : Set _) →
        ‖∫ y : EuclideanSpace ℝ (Fin (d + 1)),
            Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, y⟫_ℝ)
            ∂(condSphereMeasure v lam ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ x)‖ ≤
          C * (lam * Metric.infDist ξ (Submodule.span ℝ (Set.range x) : Set _)) ^
            (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := norm_fourier_condCircleMeasure_le hd hv
  refine ⟨C, hC, fun lam hlam x hx ξ hdist ↦ ?_⟩
  have h1 : (1 + lam * Metric.infDist ξ (Submodule.span ℝ (Set.range x) : Set _)) ^
      (-(1 / 2 : ℝ)) ≤
      (lam * Metric.infDist ξ (Submodule.span ℝ (Set.range x) : Set _)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hlam hdist) (by linarith) (by norm_num)
  exact (hbd lam hlam x hx ξ).trans (mul_le_mul_of_nonneg_left h1 hC.le)

end OscillatoryDecay

/-! ### Kovač's inverse-distance expectation bound -/

section InverseDistance

/-- Exact Beta formula for the spherical expectation of `(1 - ⟪w, u⟫²)^(-1/2)` in dimension
`m ≥ 3`. -/
theorem lintegral_inv_sqrt_one_sub_sq_inner_uniformSphereMeasure_eq {m : ℕ} (hm : 3 ≤ m)
    {w : EuclideanSpace ℝ (Fin m)} (hw : ‖w‖ = 1) :
    ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        (ENNReal.ofReal (Real.sqrt (1 - ⟪w, (u : EuclideanSpace ℝ (Fin m))⟫_ℝ ^ 2)))⁻¹
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) =
      ENNReal.ofReal (ProbabilityTheory.beta (1 / 2) (((m : ℝ) - 2) / 2) /
        ProbabilityTheory.beta (1 / 2) (((m : ℝ) - 1) / 2)) := by
  have hm2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_euclideanSpace_fin]; omega
  let β : ℝ := ((m : ℝ) - 1) / 2
  have hβ_ge : 1 ≤ β := by
    dsimp only [β]
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hβ_pos : 0 < β := by linarith
  let f : ℝ → ℝ≥0∞ := fun t ↦ (ENNReal.ofReal (Real.sqrt (1 - t)))⁻¹
  have hf : Measurable f := by fun_prop
  let φ : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → ℝ :=
    fun u ↦ ⟪w, (u : EuclideanSpace ℝ (Fin m))⟫_ℝ ^ 2
  have hφ : Measurable φ := by fun_prop
  have hmap : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).map φ =
      ProbabilityTheory.betaMeasure (1 / 2) β := by
    have h := TauCeti.Probability.map_sq_inner_uniformSphereMeasure hm2 w
    rw [finrank_euclideanSpace_fin] at h
    simpa [φ, β, hw] using h
  have h1 : ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        (ENNReal.ofReal (Real.sqrt (1 - ⟪w, (u : EuclideanSpace ℝ (Fin m))⟫_ℝ ^ 2)))⁻¹
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) =
      ∫⁻ t, f t ∂ProbabilityTheory.betaMeasure (1 / 2) β := by
    rw [← hmap, lintegral_map hf hφ]
  let g : ℝ → ℝ := fun t ↦ t ^ (0 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ))
  have hae : (fun t ↦ f t) =ᵐ[ProbabilityTheory.betaMeasure (1 / 2) β]
      fun t ↦ ENNReal.ofReal (g t) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 / 2) β] with t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hsqrt : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t
    dsimp only [f, g]
    rw [← ENNReal.ofReal_inv_of_pos hsqrt, Real.sqrt_eq_rpow, ← Real.rpow_neg h1t.le,
      Real.rpow_zero, one_mul]
  have hint : Integrable g (ProbabilityTheory.betaMeasure (1 / 2) β) :=
    (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff
      (by norm_num) hβ_pos).mpr ⟨by norm_num, by linarith⟩
  have hnn : 0 ≤ᵐ[ProbabilityTheory.betaMeasure (1 / 2) β] g := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 / 2) β] with t ht
    dsimp only [g]
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
  rw [h1, lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure
      (by norm_num) hβ_pos (by norm_num) (by linarith)]
  congr 2
  have hsub : β + (-(1 / 2 : ℝ)) = ((m : ℝ) - 2) / 2 := by dsimp only [β]; ring
  rw [add_zero, hsub]

/-- **One-step spherical expectation bound.** For `3 ≤ m`, there exists `C > 0` such that
`(1 - ⟪w, u⟫²)^(-1/2)` has `uniformSphereMeasure`-expectation at most `C` for every unit vector
`w : EuclideanSpace ℝ (Fin m)`. -/
theorem lintegral_inv_sqrt_one_sub_sq_inner_uniformSphereMeasure_le {m : ℕ} (hm : 3 ≤ m) :
    ∃ C > 0, ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ = 1 →
      ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          (ENNReal.ofReal (Real.sqrt (1 - ⟪w, (u : EuclideanSpace ℝ (Fin m))⟫_ℝ ^ 2)))⁻¹
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) ≤
        ENNReal.ofReal C := by
  have hm2 : 0 < ((m : ℝ) - 2) / 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm1 : 0 < ((m : ℝ) - 1) / 2 := by linarith
  refine ⟨ProbabilityTheory.beta (1 / 2) (((m : ℝ) - 2) / 2) /
      ProbabilityTheory.beta (1 / 2) (((m : ℝ) - 1) / 2),
    div_pos (ProbabilityTheory.beta_pos (by norm_num) hm2)
      (ProbabilityTheory.beta_pos (by norm_num) hm1), fun w hw ↦ ?_⟩
  exact (lintegral_inv_sqrt_one_sub_sq_inner_uniformSphereMeasure_eq hm hw).le

/-- **Orthogonal-complement distance recurrence under `Fin.snoc`.**
If `y = c + r • z` with `c ∈ span (Set.range x)`, `z ∈ (span (Set.range x))ᗮ`, `‖z‖ = 1`, and
`r ≠ 0`, then the distance from `η` to `span (Set.range (Fin.snoc x y))` shrinks by
`√(1 - ⟪‖q‖⁻¹ • q, z⟫²)`, where `q` is the orthogonal projection of `η` onto
`(span (Set.range x))ᗮ`. -/
theorem infDist_span_snoc_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (x : Fin m → E) (η : E)
    {c z y : E} {r : ℝ} (hc : c ∈ Submodule.span ℝ (Set.range x))
    (hz_orth : z ∈ (Submodule.span ℝ (Set.range x))ᗮ) (hz_norm : ‖z‖ = 1)
    (hr : r ≠ 0) (hy : y = c + r • z) :
    let q := (Submodule.span ℝ (Set.range x))ᗮ.starProjection η
    Metric.infDist η (Submodule.span ℝ (Set.range (Fin.snoc x y)) : Set E) =
      Metric.infDist η (Submodule.span ℝ (Set.range x) : Set E) *
        Real.sqrt (1 - ⟪‖q‖⁻¹ • q, z⟫_ℝ ^ 2) := by
  intro q
  let U := Submodule.span ℝ (Set.range x)
  let U' := Submodule.span ℝ (Set.range (Fin.snoc x y))
  have hrange_snoc : Set.range (Fin.snoc x y) = insert y (Set.range x) := by
    ext w
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last => exact Or.inl (by simp)
      | cast j => exact Or.inr ⟨j, by simp⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨Fin.last m, by simp⟩
      · exact ⟨j.castSucc, by simp⟩
  have hU'_eq : U' = U ⊔ (ℝ ∙ z) := by
    have h1 : U' = U ⊔ (ℝ ∙ y) := by
      dsimp only [U', U]
      rw [hrange_snoc, Submodule.span_insert, sup_comm]
    rw [h1]
    refine le_antisymm (sup_le le_sup_left (Submodule.span_le.mpr ?_))
      (sup_le le_sup_left (Submodule.span_le.mpr ?_))
    · intro w hw
      rw [Set.mem_singleton_iff.mp hw, hy]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hc)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)))
    · intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      have hz_expr : z = r⁻¹ • y + (-r⁻¹) • c := by
        rw [hy, smul_add, smul_smul, inv_mul_cancel₀ hr, one_smul, neg_smul]
        abel
      rw [hz_expr]
      exact Submodule.add_mem _
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)))
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ hc))
  have hproj_U' : U'.starProjection η = U.starProjection η + ⟪z, q⟫_ℝ • z := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
    · rw [hU'_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)))
    · rw [hU'_eq, Submodule.mem_sup] at hw
      obtain ⟨u, hu, v, hv, rfl⟩ := hw
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨a, rfl⟩ := hv
      have hdiff : η - (U.starProjection η + ⟪z, q⟫_ℝ • z) = q - ⟪z, q⟫_ℝ • z := by
        dsimp only [q]
        rw [Submodule.starProjection_orthogonal_val]
        abel
      have hqu : ⟪q, u⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp (Submodule.starProjection_apply_mem _ _) _ hu
      have hzu : ⟪z, u⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp hz_orth _ hu
      have hzz : ⟪z, z⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hz_norm, one_pow]
      rw [hdiff, inner_add_right, inner_sub_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hqu, hzu, hzz,
        real_inner_comm q z]
      ring
  have hdist_U : Metric.infDist η (U : Set E) = ‖q‖ := by
    rw [← U.dist_starProjection_eq_infDist η, dist_eq_norm,
      ← Submodule.starProjection_orthogonal_val]
  have hdist_U' : Metric.infDist η (U' : Set E) = ‖q - ⟪z, q⟫_ℝ • z‖ := by
    rw [← U'.dist_starProjection_eq_infDist η, dist_eq_norm, hproj_U']
    congr 1
    dsimp only [q]
    rw [Submodule.starProjection_orthogonal_val]
    abel
  rw [hdist_U, hdist_U']
  by_cases hq : q = 0
  · simp [hq]
  · have hq_norm : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    have hsq : ‖q - ⟪z, q⟫_ℝ • z‖ ^ 2 = ‖q‖ ^ 2 * (1 - ⟪‖q‖⁻¹ • q, z⟫_ℝ ^ 2) := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hz_norm, mul_one, Real.norm_eq_abs,
        sq_abs, real_inner_smul_left, real_inner_comm z q]
      field_simp [hq_norm]
      ring
    have hnonneg : 0 ≤ 1 - ⟪‖q‖⁻¹ • q, z⟫_ℝ ^ 2 := by
      have hcs : |⟪‖q‖⁻¹ • q, z⟫_ℝ| ≤ 1 := by
        calc |⟪‖q‖⁻¹ • q, z⟫_ℝ| ≤ ‖‖q‖⁻¹ • q‖ * ‖z‖ := abs_real_inner_le_norm _ _
          _ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              inv_mul_cancel₀ hq_norm, hz_norm, mul_one]
      have hsq_le : ⟪‖q‖⁻¹ • q, z⟫_ℝ ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg ⟪‖q‖⁻¹ • q, z⟫_ℝ]
      linarith
    calc ‖q - ⟪z, q⟫_ℝ • z‖ = Real.sqrt (‖q - ⟪z, q⟫_ℝ • z‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖q‖ ^ 2 * (1 - ⟪‖q‖⁻¹ • q, z⟫_ℝ ^ 2)) := by rw [hsq]
      _ = Real.sqrt (‖q‖ ^ 2) * Real.sqrt (1 - ⟪‖q‖⁻¹ • q, z⟫_ℝ ^ 2) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = ‖q‖ * Real.sqrt (1 - ⟪‖q‖⁻¹ • q, z⟫_ℝ ^ 2) := by
          rw [Real.sqrt_sq (norm_nonneg _)]

private lemma infEDist_span_range_eq_iInf_rat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (x : Fin m → E) (η : E) :
    Metric.infEDist η (Submodule.span ℝ (Set.range x) : Set E) =
      ⨅ c : Fin m → ℚ, edist η (∑ i : Fin m, (c i : ℝ) • x i) := by
  apply le_antisymm
  · refine le_iInf fun c ↦ Metric.infEDist_le_edist_of_mem ?_
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine le_infEDist.mpr fun w hw ↦ ?_
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨r, rfl⟩ := hw
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ_r : ℝ := (ε : ℝ)
    have hδ_r_pos : 0 < δ_r := hε
    have hδ_r_le : ENNReal.ofReal δ_r ≤ ε := by simp [δ_r]
    let S : ℝ := ∑ i : Fin m, ‖x i‖ + 1
    have hS : 0 < S := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) zero_lt_one
    let δ : ℝ := δ_r / S
    have hδ : 0 < δ := div_pos hδ_r_pos hS
    have hrat : ∀ i : Fin m, ∃ c : ℚ, |(c : ℝ) - r i| < δ := fun i ↦ by
      obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show r i - δ < r i + δ by linarith)
      exact ⟨c, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    choose c hc using hrat
    have hdist : dist (∑ i : Fin m, (c i : ℝ) • x i) (∑ i : Fin m, r i • x i) ≤ δ_r := by
      rw [dist_eq_norm, ← Finset.sum_sub_distrib]
      calc ‖∑ i : Fin m, ((c i : ℝ) • x i - r i • x i)‖
          ≤ ∑ i : Fin m, ‖((c i : ℝ) - r i) • x i‖ := by
            simpa [sub_smul] using norm_sum_le (Finset.univ : Finset (Fin m))
              fun i ↦ (c i : ℝ) • x i - r i • x i
        _ = ∑ i : Fin m, |(c i : ℝ) - r i| * ‖x i‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin m, δ * ‖x i‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (hc i).le (norm_nonneg _)
        _ = δ * ∑ i : Fin m, ‖x i‖ := by rw [← Finset.mul_sum]
        _ ≤ δ * S := by gcongr; linarith
        _ = δ_r := div_mul_cancel₀ _ hS.ne'
    calc ⨅ q : Fin m → ℚ, edist η (∑ i : Fin m, (q i : ℝ) • x i)
        ≤ edist η (∑ i : Fin m, (c i : ℝ) • x i) := iInf_le _ c
      _ ≤ edist η (∑ i : Fin m, r i • x i) +
            edist (∑ i : Fin m, r i • x i) (∑ i : Fin m, (c i : ℝ) • x i) :=
          edist_triangle _ _ _
      _ ≤ edist η (∑ i : Fin m, r i • x i) + ENNReal.ofReal δ_r := by
          gcongr
          rw [edist_comm, edist_dist]
          exact ENNReal.ofReal_le_ofReal hdist
      _ ≤ edist η (∑ i : Fin m, r i • x i) + ε := add_le_add_right hδ_r_le _

private lemma measurable_infDist_span_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (m : ℕ) (η : E) :
    Measurable fun x : Fin m → E ↦ Metric.infDist η (Submodule.span ℝ (Set.range x) : Set E) := by
  have hed : Measurable fun x : Fin m → E ↦
      Metric.infEDist η (Submodule.span ℝ (Set.range x) : Set E) := by
    simp_rw [infEDist_span_range_eq_iInf_rat]
    refine Measurable.iInf fun c ↦ ?_
    have hcont : Continuous fun x : Fin m → E ↦ ∑ i : Fin m, (c i : ℝ) • x i := by fun_prop
    exact (continuous_const.edist hcont).measurable
  exact ENNReal.measurable_toReal.comp hed

private lemma measurable_snoc_prod {d m : ℕ} :
    Measurable fun p : (Fin m → EuclideanSpace ℝ (Fin (d + 1))) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) p.1 p.2 := by
  refine Measurable.of_eval fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact measurable_snd
  | cast r => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply r).comp measurable_fst

private lemma measurable_snoc_left {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin (d + 1))) :
    Measurable (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x) :=
  measurable_snoc_prod.comp (measurable_const.prodMk measurable_id)

private lemma measurable_map_const_measure {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (ν : Measure β) [SFinite ν]
    {F : α × β → γ} (hF : Measurable F) : Measurable fun a ↦ ν.map (fun b ↦ F (a, b)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hFa : ∀ a, Measurable (fun b ↦ F (a, b)) := fun a ↦
    hF.comp (measurable_const.prodMk measurable_id)
  have hind : Measurable fun p : α × β ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (F p) :=
    (measurable_const.indicator hs).comp hF
  have hfun : (fun a ↦ (ν.map (fun b ↦ F (a, b))) s) =
      fun a ↦ ∫⁻ b, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (F (a, b)) ∂ν := by
    ext1 a
    rw [Measure.map_apply (hFa a) hs, ← lintegral_indicator_one (hFa a hs)]
    exact lintegral_congr fun b ↦ by by_cases hb : F (a, b) ∈ s <;> simp [hb]
  rw [hfun]
  exact hind.lintegral_prod_right'

private lemma measurable_condSphereMap {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (j : Fin d) :
    Measurable fun p : (Fin j.1 → EuclideanSpace ℝ (Fin (d + 1))) ×
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - j.1))) 1 ↦
      (lam * ‖embedFinSucc d (v j)‖) • (simplexCenter v j p.1 +
        simplexStepRadius v j • simplexOrthoComp (Nat.le_succ_of_le j.2.le) p.1 (p.2 : _)) :=
  (((measurable_simplexCenter v j).comp measurable_fst).add
    (((measurable_simplexOrthoComp_apply (Nat.le_succ_of_le j.2.le)).comp
      (measurable_fst.prodMk (continuous_subtype_val.measurable.comp measurable_snd))).const_smul
      (simplexStepRadius v j))).const_smul (lam * ‖embedFinSucc d (v j)‖)

private lemma measurable_condSphereMeasure_map_snoc {d m : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (hm : m < d) :
    Measurable fun x : Fin m → EuclideanSpace ℝ (Fin (d + 1)) ↦
      (condSphereMeasure v lam ⟨m, hm⟩ x).map
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x) := by
  have hpos : 0 < d + 1 - m := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin (d + 1 - m))) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hpos)
  have hΦ := measurable_condSphereMap v lam ⟨m, hm⟩
  have hF := measurable_snoc_prod.comp (measurable_fst.prodMk hΦ)
  have heq : (fun x : Fin m → EuclideanSpace ℝ (Fin (d + 1)) ↦
      (condSphereMeasure v lam ⟨m, hm⟩ x).map
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x)) =
      fun x ↦ (TauCeti.Probability.uniformSphereMeasure
        (EuclideanSpace ℝ (Fin (d + 1 - m)))).map
          (fun z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - m))) 1 ↦
            Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x
              ((lam * ‖embedFinSucc d (v ⟨m, hm⟩)‖) •
                (simplexCenter v ⟨m, hm⟩ x + simplexStepRadius v ⟨m, hm⟩ •
                  simplexOrthoComp (Nat.le_succ_of_le hm.le) x (z : _)))) := by
    ext1 x
    have hstep : Measurable fun z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - m))) 1 ↦
        (lam * ‖embedFinSucc d (v ⟨m, hm⟩)‖) •
          (simplexCenter v ⟨m, hm⟩ x + simplexStepRadius v ⟨m, hm⟩ •
            simplexOrthoComp (Nat.le_succ_of_le hm.le) x (z : _)) :=
      (measurable_const.add (((simplexOrthoComp (Nat.le_succ_of_le hm.le)
        x).continuous.measurable.comp continuous_subtype_val.measurable).const_smul
          (simplexStepRadius v ⟨m, hm⟩))).const_smul (lam * ‖embedFinSucc d (v ⟨m, hm⟩)‖)
    rw [condSphereMeasure_def, Measure.map_map (measurable_snoc_left x) hstep]; rfl
  rw [heq]
  exact measurable_map_const_measure (TauCeti.Probability.uniformSphereMeasure _) hF

private lemma condSphereMeasure_snoc_step_repr {d k : ℕ}
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : LinearIndependent ℝ v)
    {lam : ℝ} (hlam : 0 < lam) (hk : k < d)
    {x : Fin k → EuclideanSpace ℝ (Fin (d + 1))} (hx : LinearIndependent ℝ x)
    {η : EuclideanSpace ℝ (Fin (d + 1))}
    (hdist : 0 < Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _)) :
    ∃ w : EuclideanSpace ℝ (Fin (d + 1 - k)), ‖w‖ = 1 ∧
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - k))) 1,
        let y := (lam * ‖embedFinSucc d (v ⟨k, hk⟩)‖) • (simplexCenter v ⟨k, hk⟩ x +
          simplexStepRadius v ⟨k, hk⟩ •
            simplexOrthoComp (Nat.le_succ_of_le hk.le) x (u : _))
        Metric.infDist η (Submodule.span ℝ (Set.range (Fin.snoc x y)) : Set _) =
          Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _) *
            Real.sqrt (1 - ⟪w, (u : EuclideanSpace ℝ (Fin (d + 1 - k)))⟫_ℝ ^ 2) := by
  let j : Fin d := ⟨k, hk⟩
  let Q := simplexOrthoComp (Nat.le_succ_of_le j.2.le) x
  let U := Submodule.span ℝ (Set.range x)
  let q := Uᗮ.starProjection η
  have hq_ne : q ≠ 0 := by
    intro h0
    have hzero : Metric.infDist η (U : Set _) = 0 := by
      rw [← U.dist_starProjection_eq_infDist η, dist_eq_norm,
        ← Submodule.starProjection_orthogonal_val]
      simp [q] at h0
      simp [h0]
    exact hdist.ne' hzero
  have hQ_range : LinearMap.range Q.toLinearMap = Uᗮ :=
    range_simplexOrthoComp_eq_orthogonal (Nat.le_succ_of_le j.2.le) hx
  have hmem : ‖q‖⁻¹ • q ∈ LinearMap.range Q.toLinearMap := by
    rw [hQ_range]
    exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hmem
  change Q w = ‖q‖⁻¹ • q at hw
  refine ⟨w, ?_, fun u ↦ ?_⟩
  · rw [← Q.norm_map, hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq_ne)]
  · let c := (lam * ‖embedFinSucc d (v j)‖) • simplexCenter v j x
    let r := lam * ‖embedFinSucc d (v j)‖ * simplexStepRadius v j
    let uVec : EuclideanSpace ℝ (Fin (d + 1 - k)) := (u : _)
    let z := Q uVec
    have hc : c ∈ U := by
      dsimp only [c]
      rw [simplexCenter_def]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
    have hz_orth : z ∈ Uᗮ := by
      rw [← hQ_range]
      exact LinearMap.mem_range_self _ uVec
    have hz_norm : ‖z‖ = 1 := by
      rw [Q.norm_map]
      exact mem_sphere_zero_iff_norm.mp u.2
    have hr : r ≠ 0 := mul_ne_zero
      (mul_ne_zero hlam.ne' (norm_ne_zero_iff.mpr ((linearIndependent_embedFinSucc hv).ne_zero j)))
      (simplexStepRadius_pos hv j).ne'
    have hy : (lam * ‖embedFinSucc d (v j)‖) • (simplexCenter v j x +
        simplexStepRadius v j • Q uVec) = c + r • z := by
      dsimp only [c, r, z]
      rw [smul_add, smul_smul]
    have hrec := infDist_span_snoc_eq x η hc hz_orth hz_norm hr hy
    dsimp only
    rw [hrec, ← hw, Q.inner_map_map]

/-- **Almost-everywhere positivity of distance to the prefix span.**
For `k ≤ d`, `0 < lam`, `LinearIndependent ℝ v`, and `η ≠ 0`, almost every prefix `x` under
`simplexPrefixMeasure v lam k hk` satisfies `0 < Metric.infDist η (span (Set.range x) : Set _)`. -/
theorem ae_infDist_pos_simplexPrefixMeasure {d : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin d)}
    (hv : LinearIndependent ℝ v) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hk : k ≤ d)
    {η : EuclideanSpace ℝ (Fin (d + 1))} (hη : η ≠ 0) :
    ∀ᵐ x ∂simplexPrefixMeasure v lam k hk,
      0 < Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _) := by
  induction k with
  | zero =>
    rw [simplexPrefixMeasure_zero]
    filter_upwards with x
    have hbot : Submodule.span ℝ (Set.range x) = ⊥ := by
      rw [Set.range_eq_empty, Submodule.span_empty]
    simpa [hbot] using norm_pos_iff.mpr hη
  | succ k ih =>
    have hk_lt : k < d := hk
    have hk_le : k ≤ d := Nat.le_of_lt hk
    rw [simplexPrefixMeasure_succ]
    let S : Set (Fin (k + 1) → EuclideanSpace ℝ (Fin (d + 1))) :=
      {y | 0 < Metric.infDist η (Submodule.span ℝ (Set.range y) : Set _)}
    have hS : MeasurableSet S :=
      measurableSet_lt measurable_const (measurable_infDist_span_range (k + 1) η)
    have hκ_meas : Measurable fun x : Fin k → EuclideanSpace ℝ (Fin (d + 1)) ↦
        (condSphereMeasure v lam ⟨k, hk_lt⟩ x).map
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x) :=
      measurable_condSphereMeasure_map_snoc v lam hk_lt
    have hmeas_c : AEMeasurable (fun x : Fin k → EuclideanSpace ℝ (Fin (d + 1)) ↦
        ((condSphereMeasure v lam ⟨k, hk_lt⟩ x).map
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x)) Sᶜ)
        (simplexPrefixMeasure v lam k hk_le) :=
      ((Measure.measurable_coe hS.compl).comp hκ_meas).aemeasurable
    rw [ae_iff]
    change ((simplexPrefixMeasure v lam k hk_le).bind fun x ↦
        (condSphereMeasure v lam ⟨k, hk_lt⟩ x).map
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x)) Sᶜ = 0
    rw [Measure.bind_apply hS.compl hκ_meas.aemeasurable, lintegral_eq_zero_iff' hmeas_c]
    filter_upwards [ih hk_le, ae_linearIndependent_simplexPrefixMeasure hv hlam k hk_le] with
      x hx_dist hx_li
    obtain ⟨w, hw_norm, hstep⟩ := condSphereMeasure_snoc_step_repr hv hlam hk_lt hx_li hx_dist
    have hm2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1 - k))) := by
      rw [finrank_euclideanSpace_fin]; omega
    have hmap_sq : (TauCeti.Probability.uniformSphereMeasure
        (EuclideanSpace ℝ (Fin (d + 1 - k)))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - k))) 1 ↦
          ⟪w, (u : EuclideanSpace ℝ (Fin (d + 1 - k)))⟫_ℝ ^ 2) =
        ProbabilityTheory.betaMeasure (1 / 2) (((d + 1 - k : ℕ) - 1 : ℝ) / 2) := by
      have h := TauCeti.Probability.map_sq_inner_uniformSphereMeasure hm2 w
      rw [finrank_euclideanSpace_fin] at h
      simpa [hw_norm] using h
    let g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - k))) 1 → EuclideanSpace ℝ (Fin (d + 1)) :=
      fun u ↦ (lam * ‖embedFinSucc d (v ⟨k, hk_lt⟩)‖) • (simplexCenter v ⟨k, hk_lt⟩ x +
        simplexStepRadius v ⟨k, hk_lt⟩ •
          simplexOrthoComp (Nat.le_succ_of_le hk_lt.le) x (u : _))
    have hg_meas : Measurable g := by fun_prop
    rw [condSphereMeasure_def, Measure.map_map (measurable_snoc_left x) hg_meas,
      Measure.map_apply ((measurable_snoc_left x).comp hg_meas) hS.compl]
    have hsq_meas : Measurable fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - k))) 1 ↦
        ⟪w, (u : EuclideanSpace ℝ (Fin (d + 1 - k)))⟫_ℝ ^ 2 :=
      ((continuous_const.inner continuous_subtype_val).pow 2).measurable
    have hae_lt : ∀ᵐ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - k))) 1
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1 - k))),
        ⟪w, (u : EuclideanSpace ℝ (Fin (d + 1 - k)))⟫_ℝ ^ 2 < 1 := by
      have hmem := TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 / 2)
        (((d + 1 - k : ℕ) - 1 : ℝ) / 2)
      rw [← hmap_sq] at hmem
      exact (ae_of_ae_map hsq_meas.aemeasurable hmem).mono fun u hu ↦ hu.2
    refine measure_mono_null (fun u hu ↦ ?_) (ae_iff.mp hae_lt)
    simp only [Set.mem_preimage, Set.mem_compl_iff, S, Set.mem_ofPred_eq, not_lt,
      Function.comp_apply] at hu
    have hval := hstep u
    change Metric.infDist η (Submodule.span ℝ (Set.range (Fin.snoc x (g u))) : Set _) = _ at hval
    rw [hval] at hu
    have hsqrt_le : Real.sqrt (1 - ⟪w, (u : EuclideanSpace ℝ (Fin (d + 1 - k)))⟫_ℝ ^ 2) ≤ 0 :=
      nonpos_of_mul_nonpos_right hu hx_dist
    have hsqrt_eq : 1 - ⟪w, (u : EuclideanSpace ℝ (Fin (d + 1 - k)))⟫_ℝ ^ 2 ≤ 0 :=
      Real.sqrt_eq_zero'.mp (le_antisymm hsqrt_le (Real.sqrt_nonneg _))
    rw [sub_nonpos] at hsqrt_eq
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] using hsqrt_eq

private lemma lintegral_inv_dist_simplexPrefixMeasure_prefix_le (d k : ℕ) (hk : k ≤ d - 1) :
    ∃ C > 0, ∀ (v : Fin d → EuclideanSpace ℝ (Fin d)), LinearIndependent ℝ v →
      ∀ lam > 0, ∀ η : EuclideanSpace ℝ (Fin (d + 1)), η ≠ 0 →
        ∫⁻ x : Fin k → EuclideanSpace ℝ (Fin (d + 1)),
            (ENNReal.ofReal (Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _)))⁻¹
            ∂simplexPrefixMeasure v lam k (hk.trans (Nat.sub_le d 1)) ≤
          ENNReal.ofReal (C * ‖η‖⁻¹) := by
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, fun v _ lam _ η hη ↦ ?_⟩
    rw [simplexPrefixMeasure_zero, lintegral_dirac]
    have hbot : Submodule.span ℝ
        (Set.range (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin (d + 1)))) = ⊥ := by
      rw [Set.range_eq_empty, Submodule.span_empty]
    simp only [hbot, Submodule.bot_coe, Metric.infDist_singleton, dist_zero_right, one_mul]
    rw [ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hη)]
  | succ k ih =>
    obtain ⟨C₀, hC₀, ih_bd⟩ := ih (Nat.le_of_lt hk)
    have hm3 : 3 ≤ d + 1 - k := by omega
    obtain ⟨C₁, hC₁, hstep_bd⟩ := lintegral_inv_sqrt_one_sub_sq_inner_uniformSphereMeasure_le hm3
    refine ⟨C₀ * C₁, mul_pos hC₀ hC₁, fun v hv lam hlam η hη ↦ ?_⟩
    have hk_lt : k < d := by omega
    have hk_le : k ≤ d := Nat.le_of_lt hk_lt
    let κ := fun x : Fin k → EuclideanSpace ℝ (Fin (d + 1)) ↦
      (condSphereMeasure v lam ⟨k, hk_lt⟩ x).map
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) x)
    have hκ_meas : Measurable κ := measurable_condSphereMeasure_map_snoc v lam hk_lt
    let f : (Fin (k + 1) → EuclideanSpace ℝ (Fin (d + 1))) → ℝ≥0∞ := fun y ↦
      (ENNReal.ofReal (Metric.infDist η (Submodule.span ℝ (Set.range y) : Set _)))⁻¹
    have hf_meas : Measurable f :=
      (ENNReal.measurable_ofReal.comp (measurable_infDist_span_range (k + 1) η)).inv
    have hbind : ∫⁻ y, f y ∂simplexPrefixMeasure v lam (k + 1) (hk.trans (Nat.sub_le d 1)) =
        ∫⁻ x, ∫⁻ y, f y ∂κ x ∂simplexPrefixMeasure v lam k hk_le := by
      rw [simplexPrefixMeasure_succ]
      exact Measure.lintegral_bind hκ_meas.aemeasurable hf_meas.aemeasurable
    have hinner : ∀ᵐ x ∂simplexPrefixMeasure v lam k hk_le,
        ∫⁻ y, f y ∂κ x ≤
          (ENNReal.ofReal (Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _)))⁻¹ *
            ENNReal.ofReal C₁ := by
      filter_upwards [ae_infDist_pos_simplexPrefixMeasure hv hlam k hk_le hη,
        ae_linearIndependent_simplexPrefixMeasure hv hlam k hk_le] with x hx_dist hx_li
      obtain ⟨w, hw_norm, hstep⟩ := condSphereMeasure_snoc_step_repr hv hlam hk_lt hx_li hx_dist
      let g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - k))) 1 →
          EuclideanSpace ℝ (Fin (d + 1)) :=
        fun u ↦ (lam * ‖embedFinSucc d (v ⟨k, hk_lt⟩)‖) • (simplexCenter v ⟨k, hk_lt⟩ x +
          simplexStepRadius v ⟨k, hk_lt⟩ •
            simplexOrthoComp (Nat.le_succ_of_le hk_lt.le) x (u : _))
      have hg_meas : Measurable g := by fun_prop
      have hκ_eq : κ x = (TauCeti.Probability.uniformSphereMeasure
          (EuclideanSpace ℝ (Fin (d + 1 - k)))).map (Fin.snoc x ∘ g) := by
        dsimp only [κ]
        rw [condSphereMeasure_def, Measure.map_map (measurable_snoc_left x) hg_meas]
      rw [hκ_eq, lintegral_map hf_meas ((measurable_snoc_left x).comp hg_meas)]
      have hcongr : (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - k))) 1 ↦
          f ((Fin.snoc x ∘ g) u)) =
          fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 - k))) 1 ↦
            (ENNReal.ofReal (Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _)))⁻¹ *
              (ENNReal.ofReal (Real.sqrt
                (1 - ⟪w, (u : EuclideanSpace ℝ (Fin (d + 1 - k)))⟫_ℝ ^ 2)))⁻¹ := by
        ext1 u
        dsimp only [f, Function.comp_apply]
        have hval := hstep u
        change Metric.infDist η (Submodule.span ℝ (Set.range (Fin.snoc x (g u))) : Set _) = _
          at hval
        rw [hval, ENNReal.ofReal_mul hx_dist.le,
          ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hx_dist).ne')
            (Or.inl ENNReal.ofReal_ne_top)]
      rw [hcongr, lintegral_const_mul _ (by fun_prop)]
      gcongr
      exact hstep_bd w hw_norm
    have hmeas_lhs : Measurable fun x : Fin k → EuclideanSpace ℝ (Fin (d + 1)) ↦
        (ENNReal.ofReal (Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _)))⁻¹ :=
      (ENNReal.measurable_ofReal.comp (measurable_infDist_span_range k η)).inv
    calc ∫⁻ y, f y ∂simplexPrefixMeasure v lam (k + 1) (hk.trans (Nat.sub_le d 1))
        = ∫⁻ x, ∫⁻ y, f y ∂κ x ∂simplexPrefixMeasure v lam k hk_le := hbind
      _ ≤ ∫⁻ x, (ENNReal.ofReal (Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _)))⁻¹ *
            ENNReal.ofReal C₁ ∂simplexPrefixMeasure v lam k hk_le := lintegral_mono_ae hinner
      _ = (∫⁻ x, (ENNReal.ofReal (Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _)))⁻¹
            ∂simplexPrefixMeasure v lam k hk_le) * ENNReal.ofReal C₁ := by
          rw [lintegral_mul_const (ENNReal.ofReal C₁) hmeas_lhs]
      _ ≤ ENNReal.ofReal (C₀ * ‖η‖⁻¹) * ENNReal.ofReal C₁ := by
          gcongr
          exact ih_bd v hv lam hlam η hη
      _ = ENNReal.ofReal (C₀ * C₁ * ‖η‖⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/-- **Kovač's inverse-distance expectation bound (extended Lebesgue integral form).**
For `1 ≤ d` and linearly independent `v`, there exists `C > 0` (depending only on `d`) such that
for every `lam > 0` and every `η ≠ 0` in `ℝ^{d+1}`, the expected reciprocal distance from `η` to
`span {x₁, …, x_{d-1}}` under `simplexPrefixMeasure v lam (d - 1) _` is at most `C * ‖η‖⁻¹`. -/
theorem lintegral_inv_dist_simplexPrefixMeasure_le {d : ℕ} (hd : 1 ≤ d)
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : LinearIndependent ℝ v) :
    ∃ C > 0, ∀ lam > 0, ∀ η : EuclideanSpace ℝ (Fin (d + 1)), η ≠ 0 →
      ∫⁻ x : Fin (d - 1) → EuclideanSpace ℝ (Fin (d + 1)),
          (ENNReal.ofReal (Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _)))⁻¹
          ∂simplexPrefixMeasure v lam (d - 1) (Nat.sub_le d 1) ≤
        ENNReal.ofReal (C * ‖η‖⁻¹) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd)
  obtain ⟨C, hC, hbd⟩ := lintegral_inv_dist_simplexPrefixMeasure_prefix_le (d' + 1) d' le_rfl
  exact ⟨C, hC, fun lam hlam η hη ↦ hbd v hv lam hlam η hη⟩

/-- **Integrability of the reciprocal distance to the prefix span.**
For `1 ≤ d`, `LinearIndependent ℝ v`, `lam > 0`, and `η ≠ 0`, the function
`x ↦ (Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _))⁻¹` is integrable with respect to
`simplexPrefixMeasure v lam (d - 1) _`. -/
theorem integrable_inv_dist_simplexPrefixMeasure {d : ℕ} (hd : 1 ≤ d)
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : LinearIndependent ℝ v)
    {lam : ℝ} (hlam : 0 < lam) {η : EuclideanSpace ℝ (Fin (d + 1))} (hη : η ≠ 0) :
    Integrable (fun x : Fin (d - 1) → EuclideanSpace ℝ (Fin (d + 1)) ↦
        (Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _))⁻¹)
      (simplexPrefixMeasure v lam (d - 1) (Nat.sub_le d 1)) := by
  obtain ⟨C, _, hbd⟩ := lintegral_inv_dist_simplexPrefixMeasure_le hd hv
  have hmeas : Measurable fun x : Fin (d - 1) → EuclideanSpace ℝ (Fin (d + 1)) ↦
      (Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _))⁻¹ :=
    (measurable_infDist_span_range (d - 1) η).inv
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∀ x : Fin (d - 1) → EuclideanSpace ℝ (Fin (d + 1)),
      ‖(Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _))⁻¹‖ₑ ≤
        (ENNReal.ofReal (Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _)))⁻¹ := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr Metric.infDist_nonneg)]
    by_cases h0 : 0 < Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _)
    · rw [ENNReal.ofReal_inv_of_pos h0]
    · have heq : Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _) = 0 :=
        le_antisymm (not_lt.mp h0) Metric.infDist_nonneg
      simp [heq]
  exact (lintegral_mono hle).trans_lt ((hbd lam hlam η hη).trans_lt ENNReal.ofReal_lt_top)

/-- **Kovač's inverse-distance expectation bound (Bochner integral form).**
For `1 ≤ d` and linearly independent `v`, there exists `C > 0` (depending only on `d`) such that
for every `lam > 0` and every `η ≠ 0` in `ℝ^{d+1}`,
`∫ x, (Metric.infDist η (span (Set.range x) : Set _))⁻¹ ∂simplexPrefixMeasure v lam (d - 1) _`
is at most `C * ‖η‖⁻¹`. -/
theorem integral_inv_dist_simplexPrefixMeasure_le {d : ℕ} (hd : 1 ≤ d)
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : LinearIndependent ℝ v) :
    ∃ C > 0, ∀ lam > 0, ∀ η : EuclideanSpace ℝ (Fin (d + 1)), η ≠ 0 →
      ∫ x : Fin (d - 1) → EuclideanSpace ℝ (Fin (d + 1)),
          (Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _))⁻¹
          ∂simplexPrefixMeasure v lam (d - 1) (Nat.sub_le d 1) ≤
        C * ‖η‖⁻¹ := by
  obtain ⟨C, hC, hbd⟩ := lintegral_inv_dist_simplexPrefixMeasure_le hd hv
  refine ⟨C, hC, fun lam hlam η hη ↦ ?_⟩
  have hnn : 0 ≤ᵐ[simplexPrefixMeasure v lam (d - 1) (Nat.sub_le d 1)]
      fun x : Fin (d - 1) → EuclideanSpace ℝ (Fin (d + 1)) ↦
        (Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _))⁻¹ :=
    Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr Metric.infDist_nonneg
  have hint := integrable_inv_dist_simplexPrefixMeasure hd hv hlam hη
  have hlint : ∫⁻ x, ENNReal.ofReal
        ((Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _))⁻¹)
        ∂simplexPrefixMeasure v lam (d - 1) (Nat.sub_le d 1) ≤
      ENNReal.ofReal (C * ‖η‖⁻¹) := by
    refine (lintegral_mono fun x ↦ ?_).trans (hbd lam hlam η hη)
    by_cases h0 : 0 < Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _)
    · rw [ENNReal.ofReal_inv_of_pos h0]
    · have heq : Metric.infDist η (Submodule.span ℝ (Set.range x) : Set _) = 0 :=
        le_antisymm (not_lt.mp h0) Metric.infDist_nonneg
      simp [heq]
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC.le (inv_nonneg.mpr (norm_nonneg η))))

end InverseDistance

end Papers.arxiv_2206_10004
