module

/- Source paper attribution (adapted work):
   Adapted from: Jacques Peyrière, "Explicit fixed points of the smoothing
   transformation", arXiv:2209.08872 (v1), https://arxiv.org/abs/2209.08872.
   Copyright (c) 2022 Jacques Peyrière, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2209_08872.BetaPowerODE
public import Papers.arxiv_2209_08872.Mandelbrot

/-!
# Explicit Fixed Points for Shifted Geometric Generating Functions

This module computes explicit fixed points of the beta-power smoothing transformation for shifted
geometric offspring laws `shiftedGeomOffspringMeasure s p` with shift `s ∈ {0, 1, 2}` and
probability-generating function `φ(x) = (1 - p) x^s / (1 - p x)`. For each shift we compute the
general-`α` parameters `(b, γ, β, u_∞, ω, Ω)` and then specialize `α` so that
`Ω(x) = ((1 - p) / (1 + p (x - 2)))^2`, yielding closed-form auxiliary Laplace transforms `u`,
Laplace transforms `g`, and explicit unit-mean fixed-point laws `ν = mandelbrotLaw κ μ b`.

In the unshifted geometric case (`s = 0`), the resulting law `invSqrtExpMeasure (1/2) (1/4) (1/4)`
is independent of `p ∈ [2/3, 1)`, showing that the mapping `(N, μ) ↦ ν` is not one-to-one. In the
`s = 2` specialization, we prove the repaired formulas for `Ω`, `u`, `g`, and `ν`, together with
counterexamples and the exact dilation relation for two statement discrepancies in the source
preprint.

## Main declarations

All public declarations live in namespace `Papers.arxiv_2209_08872`:

* `geomZero_mean_and_one_lt`, `geomZero_gamma_eq`, `geomZero_smoothingZeroAtom_eq`,
  `geomZero_smoothingUInf_eq`, `geomZero_smoothingOmega_eq`, `geomZero_smoothingCapOmega_eq`,
  `geomZero_spec_alpha_le_one_iff`, `geomZero_spec_smoothingCapOmega_eq`,
  `geomZero_spec_isProbabilityMeasure`, `geomZero_spec_nonnegLaplace`, `geomZero_spec_fixedPoint`,
  `geomZero_mandelbrotLaw_not_injective`: geometric offspring (`s = 0`) general parameters,
  specialized explicit fixed point, and non-injectivity of `(N, μ) ↦ ν`.
* `geomOne_mean_and_one_lt`, `geomOne_gamma_eq`, `geomOne_smoothingZeroAtom_eq`,
  `geomOne_smoothingUInf_eq`, `geomOne_smoothingOmega_eq`, `geomOne_smoothingCapOmega_eq`,
  `geomOne_spec_alpha_le_one_iff`, `geomOne_spec_smoothingCapOmega_eq`,
  `geomOne_spec_isProbabilityMeasure`, `geomOne_spec_nonnegLaplace`, `geomOne_spec_fixedPoint`:
  shifted geometric offspring (`s = 1`) general parameters and specialized explicit fixed point.
* `geomTwo_mean_and_one_lt`, `geomTwo_gamma_eq`, `geomTwo_smoothingZeroAtom_eq`,
  `geomTwo_smoothingUInf_eq`, `geomTwo_smoothingOmega_eq`, `geomTwo_smoothingCapOmega_eq`,
  `geomTwo_spec_params`, `geomTwo_spec_smoothingCapOmega_eq`,
  `geomTwo_spec_capOmega_printed_counterexample`, `geomTwo_spec_isProbabilityMeasure`,
  `geomTwo_spec_nonnegLaplace`, `geomTwo_spec_fixedPoint`, `geomTwo_spec_printed_dilation`,
  `geomTwo_spec_printed_law_counterexample`: shifted geometric offspring (`s = 2`) general
  parameters, repaired explicit fixed point, and counterexamples plus scale-dilation analysis for
  the printed specialization formulas.

## Source correspondence

* `main.tex`, lines 226–228 and 284–300 (`arXiv:2209.08872v1`):
  unshifted geometric offspring (`s = 0`), specialized fixed point
  `invSqrtExpMeasure (1/2) (1/4) (1/4)`, and non-injectivity of `(N, μ) ↦ ν`.
* `main.tex`, lines 302–318 (`arXiv:2209.08872v1`):
  shifted geometric offspring (`s = 1`) and specialized fixed point.
* `main.tex`, lines 320–346 (`arXiv:2209.08872v1`):
  shifted geometric offspring (`s = 2`) general parameters, repaired specialized formulas, and
  comparison with the printed specialized formulas.

## Formalization notes

* `main.tex`, line 336 (`arXiv:2209.08872v1`): for the specialized
  shifted geometric case (`s = 2`, `α = -2 p (1 - p) / (2 p^2 - 4 p + 1)`, `1/2 < p < 1`), the
  printed denominator in `Ω(x) = ((1 - p) / (1 - p (x - 2)))^2` has a sign slip and should read
  `1 + p (x - 2)`. The true formula is proved in `geomTwo_spec_smoothingCapOmega_eq`, and
  `geomTwo_spec_capOmega_printed_counterexample` documents the discrepancy at `p = 3/4` for both
  `x = 1` and `x = 5/6 ∈ (u_∞, 1)`.
* `main.tex`, lines 337–345 (`arXiv:2209.08872v1`): when inverting
  `b (1 - u) Ω(u) = t` for `b = (2 - p) / (1 - p)`, the printed formulas for `u(t)`, `g(t)`, and
  `ν` omit the factor `4 p` inside the radical (`√(t / (2 - p) + 1)` rather than
  `√(4 p t / (2 - p) + 1)`). The repaired formulas for the unit-mean law `mandelbrotLaw κ μ b`
  are established in `geomTwo_spec_fixedPoint`. As shown in `geomTwo_spec_printed_dilation`, the
  printed measure `ν_printed` is the `(4 p)⁻¹`-dilation of `mandelbrotLaw κ μ b`, so it remains a
  fixed point of `smoothingTransform κ μ b` but has mean `1 / (4 p)` and right Laplace derivative
  `-(1 / (4 p))` at `0`; `geomTwo_spec_printed_law_counterexample` records the concrete
  discrepancy at `p = 3/4` (mean `1/3 ≠ 1`, right derivative `-1/3 ≠ -1`, and failure of
  `b (1 - u(1)) Ω(u(1)) = 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08872

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Interval

/-! ### Private analytic and algebraic helpers -/

section Helpers

/-- Evaluates `smoothingCapOmega κ b α x` when `smoothingOmega κ b α` takes the affine-reciprocal
form `τ ↦ -A / (B * τ + C)` on `[x, 1]`. -/
private lemma smoothingCapOmega_eq_rpow_of_omega_eq {κ : Measure ℕ} {b α A B C x : ℝ}
    (hB : 0 < B) (hx1 : x ≤ 1) (hBxC : 0 < B * x + C)
    (hω : ∀ τ ∈ [[1, x]], smoothingOmega κ b α τ = -A / (B * τ + C)) :
    smoothingCapOmega κ b α x = ((B * x + C) / (B + C)) ^ (-(A / B)) := by
  have hBC : 0 < B + C := by nlinarith
  have hpos : ∀ τ ∈ [[1, x]], 0 < B * τ + C := fun τ hτ ↦ by
    rw [uIcc_of_ge hx1] at hτ
    nlinarith [hτ.1]
  have hd : ∀ τ ∈ [[1, x]],
      HasDerivAt (fun s : ℝ ↦ -(A / B) * Real.log (B * s + C)) (-A / (B * τ + C)) τ := by
    intro τ hτ
    have hne : B * τ + C ≠ 0 := (hpos τ hτ).ne'
    have hlin : HasDerivAt (fun s : ℝ ↦ B * s + C) B τ := by
      simpa using ((hasDerivAt_id τ).const_mul B).add_const C
    refine (((Real.hasDerivAt_log hne).comp τ hlin).const_mul (-(A / B))).congr_deriv ?_
    field_simp [hB.ne', hne]
  have hint : IntervalIntegrable (fun τ : ℝ ↦ -A / (B * τ + C)) volume 1 x := by
    refine ContinuousOn.intervalIntegrable fun τ hτ ↦ ?_
    have hne : B * τ + C ≠ 0 := (hpos τ hτ).ne'
    exact (continuousAt_const.div
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hne).continuousWithinAt
  have hEq : ∫ τ in (1 : ℝ)..x, smoothingOmega κ b α τ =
      ∫ τ in (1 : ℝ)..x, -A / (B * τ + C) :=
    intervalIntegral.integral_congr hω
  rw [smoothingCapOmega_def, hEq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint,
    mul_one, ← mul_sub, ← Real.log_div hBxC.ne' hBC.ne',
    Real.rpow_def_of_pos (div_pos hBxC hBC), mul_comm]

/-- Helper turning `(a / b) ^ (-2 : ℝ)` into `(b / a) ^ 2` for `a > 0`, `b > 0`. -/
private lemma div_rpow_neg_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ (-2 : ℝ) = (b / a) ^ 2 := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (div_pos ha hb).le,
    Real.rpow_natCast, ← inv_pow, inv_div]

/-- Common algebraic core for the specialized examples (`s = 0, 1, 2`): for `u(R) =
(2 * p - 1) / p + 2 * (1 - p) / (p * (1 + R))` with `R > 1`, verifies `u(R) ∈ ((2p - 1)/p, 1)`
and `(1 - u(R)) * ((1 - p) / (1 + p * (u(R) - 2)))^2 = (1 - p) / (4 * p) * (R^2 - 1)`. -/
private lemma geomSpec_quad_identity {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hR : 1 < R) :
    let u : ℝ := (2 * p - 1) / p + 2 * (1 - p) / (p * (1 + R))
    u ∈ Ioo ((2 * p - 1) / p) 1 ∧
      (1 - u) * ((1 - p) / (1 + p * (u - 2))) ^ 2 = (1 - p) / (4 * p) * (R ^ 2 - 1) := by
  intro u
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hR1 : 0 < 1 + R := by linarith
  have h1u : 1 - u = (1 - p) * (R - 1) / (p * (1 + R)) := by
    dsimp only [u]; field_simp [hp0.ne', hR1.ne']; ring
  have hden : 1 + p * (u - 2) = 2 * (1 - p) / (1 + R) := by
    dsimp only [u]; field_simp [hp0.ne', hR1.ne']; ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp only [u]
    linarith [div_pos (mul_pos two_pos h1p) (mul_pos hp0 hR1)]
  · have hpos : 0 < 1 - u := by
      rw [h1u]
      exact div_pos (mul_pos h1p (sub_pos.mpr hR)) (mul_pos hp0 hR1)
    linarith
  · rw [h1u, hden]
    field_simp [hp0.ne', h1p.ne', hR1.ne']
    ring

/-- Specialized candidate transform `u_cand t = (2p - 1)/p + 2(1 - p)/(p(1 + √(k t + 1)))`
satisfies `u_cand 0 = 1`, `u_cand t ∈ ((2p - 1)/p, 1)`, and the implicit equation
`b (1 - u_cand t) ((1 - p) / (1 + p (u_cand t - 2)))^2 = t` when `b (1 - p) k = 4 p`. -/
private lemma geomSpec_candidate_implicit {p b k : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hk : 0 < k)
    (hbk : b * (1 - p) * k = 4 * p) :
    let u_cand : ℝ → ℝ := fun t ↦ (2 * p - 1) / p + 2 * (1 - p) / (p * (1 + Real.sqrt (k * t + 1)))
    u_cand 0 = 1 ∧
      ∀ t > 0, u_cand t ∈ Ioo ((2 * p - 1) / p) 1 ∧
        b * (1 - u_cand t) * ((1 - p) / (1 + p * (u_cand t - 2))) ^ 2 = t := by
  intro u_cand
  refine ⟨?_, fun t ht ↦ ?_⟩
  · dsimp only [u_cand]
    rw [mul_zero, zero_add, Real.sqrt_one]
    field_simp [hp0.ne']
    ring
  · have hkt : 0 < k * t := mul_pos hk ht
    have hR : 1 < Real.sqrt (k * t + 1) := by
      have hlt : Real.sqrt 1 < Real.sqrt (k * t + 1) :=
        Real.sqrt_lt_sqrt zero_le_one (by linarith)
      rwa [Real.sqrt_one] at hlt
    obtain ⟨hmem, hquad⟩ := geomSpec_quad_identity hp0 hp1 hR
    refine ⟨hmem, ?_⟩
    rw [mul_assoc, hquad, Real.sq_sqrt (by linarith : 0 ≤ k * t + 1), add_sub_cancel_right]
    calc b * ((1 - p) / (4 * p) * (k * t))
        = (b * (1 - p) * k) / (4 * p) * t := by ring
      _ = (4 * p) / (4 * p) * t := by rw [hbk]
      _ = t := by rw [div_self (by positivity : 4 * p ≠ 0), one_mul]

/-- Unified specialization driver for `shiftedGeomOffspringMeasure s p` when
`u_∞ = (2p - 1)/p` and `Ω(x) = ((1 - p)/(1 + p(x - 2)))^2`. -/
private lemma geomSpec_fixedPoint_driver {s : ℕ} {p b α k : ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hp : 1 / 2 ≤ p) (hp1 : p < 1)
    (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂(shiftedGeomOffspringMeasure s p)) (hb1 : 1 < b)
    (hαb : 1 / b < α) (hα1 : α ≤ 1) (hk : 0 < k) (hbk : b * (1 - p) * k = 4 * p)
    (hu_inf : smoothingUInf (shiftedGeomOffspringMeasure s p) α = (2 * p - 1) / p)
    (hOm : ∀ x ∈ Ioc ((2 * p - 1) / p) 1,
      smoothingCapOmega (shiftedGeomOffspringMeasure s p) b α x =
        ((1 - p) / (1 + p * (x - 2))) ^ 2)
    (hν_supp : ν (Iio 0) = 0)
    (hlap : ∀ t ≥ 0, nonnegLaplace ν t =
      TauCeti.Probability.pgf id (shiftedGeomOffspringMeasure s p)
        ((2 * p - 1) / p + 2 * (1 - p) / (p * (1 + Real.sqrt (k * t + 1))))) :
    let κ : Measure ℕ := shiftedGeomOffspringMeasure s p
    let μ : Measure ℝ := betaPowerWeightMeasure b α (1 - 1 / (α * b - 1))
    ν = mandelbrotLaw κ μ b ∧
      ∫ x, x ∂ν = 1 ∧
      smoothingTransform κ μ b ν = ν ∧
      (∀ t ≥ 0, smoothingAuxU μ b ν t =
        (2 * p - 1) / p + 2 * (1 - p) / (p * (1 + Real.sqrt (k * t + 1)))) ∧
      ∀ (ν' : Measure ℝ) [IsProbabilityMeasure ν'], ν' (Iio 0) = 0 → Integrable id ν' →
        ∫ x, x ∂ν' = 1 → smoothingTransform κ μ b ν' = ν' → ν' = ν := by
  intro κ μ
  have hp0 : 0 < p := by linarith
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hα0 : 0 < α := (div_pos one_pos hb0).trans hαb
  have _ : IsProbabilityMeasure κ := isProbabilityMeasure_shiftedGeomOffspringMeasure hp0.le hp1
  have hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ :=
    integrable_sq_shiftedGeomOffspringMeasure hp0.le hp1
  have hm := betaPowerWeightMeasure_moments_of_gamma_eq hb1 hαb hα1 rfl
  have _ : IsProbabilityMeasure μ := hm.2.1
  have hμ_supp : μ (Iio 0) = 0 := betaPowerWeightMeasure_Iio_zero _ _ _
  have hμ_sq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    integrable_sq_betaPowerWeightMeasure hb0 hα0 hα1 hm.1
  have href_supp : mandelbrotLaw κ μ b (Iio 0) = 0 :=
    mandelbrotLaw_Iio_zero hN2 hb_eq hb1 hμ_supp hμ_sq_int hm.2.2.1 hm.2.2.2
  have href_int : Integrable id (mandelbrotLaw κ μ b) :=
    integrable_id_mandelbrotLaw hN2 hb_eq hb1 hμ_sq_int hm.2.2.1 hm.2.2.2
  have href_mean : ∫ y, y ∂(mandelbrotLaw κ μ b) = 1 :=
    integral_id_mandelbrotLaw hN2 hb_eq hb1 hμ_sq_int hm.2.2.1 hm.2.2.2
  have href_fix : smoothingTransform κ μ b (mandelbrotLaw κ μ b) = mandelbrotLaw κ μ b :=
    smoothingTransform_mandelbrotLaw hN2 hb_eq hb1 hμ_sq_int hm.2.2.1 hm.2.2.2
  let u_cand : ℝ → ℝ := fun t ↦ (2 * p - 1) / p + 2 * (1 - p) / (p * (1 + Real.sqrt (k * t + 1)))
  obtain ⟨hu0, himp⟩ := geomSpec_candidate_implicit hp0 hp1 hk hbk
  have hu_imp : ∀ t > 0, u_cand t ∈ Ioo (smoothingUInf κ α) 1 ∧
      b * (1 - u_cand t) * smoothingCapOmega κ b α (u_cand t) = t := fun t ht ↦ by
    obtain ⟨hmem, heq⟩ := himp t ht
    refine ⟨hu_inf.symm ▸ hmem, ?_⟩
    rw [hOm (u_cand t) (Ioo_subset_Ioc_self hmem)]
    exact heq
  obtain ⟨hu_eq, hν_eq, hν_fix⟩ :=
    eq_of_betaPower_laplace_recipe hN2 hb_eq hb1 hαb hα1 rfl href_supp href_int href_mean href_fix
      u_cand ν hν_supp hu0 hu_imp hlap
  refine ⟨hν_eq, ?_, hν_fix, fun t ht ↦ ?_, fun ν' _ hν' hint' hmean' hfix' ↦ ?_⟩
  · rw [hν_eq]; exact href_mean
  · rw [hν_eq]; exact hu_eq t ht
  · exact unique_unitMean_smoothingFixedPoint_betaPower hN2 hb_eq hb1 hαb hα1 rfl hν'
      (hν_eq ▸ href_supp) hint' (hν_eq ▸ href_int) hmean' (hν_eq ▸ href_mean) hfix' hν_fix

/-- Bounds `u_cand t ∈ [0, 1]` and simplifies `1 - p * u_cand t` for `1 / 2 ≤ p < 1`, `k > 0`,
`t ≥ 0`. -/
private lemma geomSpec_candidate_Icc_and_den {p k t : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1)
    (hk : 0 < k) (ht : 0 ≤ t) :
    let u : ℝ := (2 * p - 1) / p + 2 * (1 - p) / (p * (1 + Real.sqrt (k * t + 1)))
    u ∈ Icc (0 : ℝ) 1 ∧
      1 - p * u = 2 * (1 - p) * Real.sqrt (k * t + 1) / (1 + Real.sqrt (k * t + 1)) := by
  intro u
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hkt : 0 ≤ k * t := mul_nonneg hk.le ht
  have hR_ge : 1 ≤ Real.sqrt (k * t + 1) := by
    have hle : Real.sqrt 1 ≤ Real.sqrt (k * t + 1) := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_one] at hle
  have hR1 : 0 < 1 + Real.sqrt (k * t + 1) := by linarith
  have h1u : 1 - u = (1 - p) * (Real.sqrt (k * t + 1) - 1) / (p * (1 + Real.sqrt (k * t + 1))) := by
    dsimp [u]; field_simp [hp0.ne', hR1.ne']; ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp [u]
    exact add_nonneg (div_nonneg (by linarith) hp0.le) (by positivity)
  · have hnonneg : 0 ≤ 1 - u := by
      rw [h1u]
      exact div_nonneg (mul_nonneg h1p.le (sub_nonneg.mpr hR_ge)) (mul_pos hp0 hR1).le
    linarith
  · dsimp [u]; field_simp [hp0.ne', hR1.ne']; ring

end Helpers

/-! ### 1. Geometric offspring (`s = 0`): `φ(x) = (1 - p) / (1 - p x)` -/

section GeomZero

/-- For `1 / 2 < p < 1`, the geometric offspring law `shiftedGeomOffspringMeasure 0 p` has mean
`p / (1 - p) > 1`. -/
theorem geomZero_mean_and_one_lt {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    ∫ n : ℕ, (n : ℝ) ∂(shiftedGeomOffspringMeasure 0 p) = p / (1 - p) ∧ 1 < p / (1 - p) := by
  have hp0 : 0 ≤ p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  refine ⟨by simpa using integral_natCast_shiftedGeomOffspringMeasure (s := 0) hp0 hp1, ?_⟩
  rw [one_lt_div h1p]
  linarith

/-- For `p < 1`, the beta-power exponent `1 - 1 / (α * b - 1)` for `b = p / (1 - p)` simplifies to
`1 - (1 - p) / (α * p + p - 1)`. -/
theorem geomZero_gamma_eq {p α : ℝ} (hp1 : p < 1) :
    1 - 1 / (α * (p / (1 - p)) - 1) = 1 - (1 - p) / (α * p + p - 1) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hab1 : α * (p / (1 - p)) - 1 = (α * p + p - 1) / (1 - p) := by
    field_simp [h1p.ne']; ring
  rw [hab1, one_div_div]

/-- For `1 / 2 < p < 1` and `(1 - p) / p < α ≤ 1`, the zero-atom fixed point of
`shiftedGeomOffspringMeasure 0 p` is `(1 - p) / (α * p)`. -/
theorem geomZero_smoothingZeroAtom_eq {p α : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hα : (1 - p) / p < α) (hα1 : α ≤ 1) :
    smoothingZeroAtom (shiftedGeomOffspringMeasure 0 p) α = (1 - p) / (α * p) := by
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hα0 : 0 < α := (div_pos h1p hp0).trans hα
  have hαp : 1 - p < α * p := (div_lt_iff₀ hp0).mp hα
  have _ : IsProbabilityMeasure (shiftedGeomOffspringMeasure 0 p) :=
    isProbabilityMeasure_shiftedGeomOffspringMeasure hp0.le hp1
  have hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) (shiftedGeomOffspringMeasure 0 p) :=
    integrable_natCast_shiftedGeomOffspringMeasure hp0.le hp1
  obtain ⟨hmean, _⟩ := geomZero_mean_and_one_lt hp hp1
  have hαb : 1 < α * ∫ n : ℕ, (n : ℝ) ∂(shiftedGeomOffspringMeasure 0 p) := by
    rw [hmean, ← mul_div_assoc, one_lt_div h1p]; exact hαp
  symm
  refine eq_smoothingZeroAtom_of_mem_Ico hN1 ⟨hα0.le, hα1⟩ hαb
    ⟨div_nonneg h1p.le (mul_pos hα0 hp0).le, (div_lt_one (mul_pos hα0 hp0)).mpr hαp⟩ ?_
  have harg : α * ((1 - p) / (α * p)) + 1 - α = (1 - α * p) / p := by
    field_simp [hα0.ne', hp0.ne']; ring
  have hmem : (1 - α * p) / p ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by nlinarith) hp0.le, (div_le_one hp0).mpr (by linarith)⟩
  rw [harg, pgf_shiftedGeomOffspringMeasure_of_mem_Icc hp0.le hp1 hmem, pow_zero, mul_one]
  field_simp [hp0.ne', hα0.ne']
  ring

/-- For `1 / 2 < p < 1` and `(1 - p) / p < α ≤ 1`, the asymptotic limit `smoothingUInf` of
`shiftedGeomOffspringMeasure 0 p` is `(1 - α * p) / p`. -/
theorem geomZero_smoothingUInf_eq {p α : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hα : (1 - p) / p < α) (hα1 : α ≤ 1) :
    smoothingUInf (shiftedGeomOffspringMeasure 0 p) α = (1 - α * p) / p := by
  have hp0 : 0 < p := by linarith
  have hα0 : 0 < α := (div_pos (sub_pos.mpr hp1) hp0).trans hα
  rw [smoothingUInf_def, geomZero_smoothingZeroAtom_eq hp hp1 hα hα1]
  field_simp [hp0.ne', hα0.ne']
  ring

/-- For `1 / 2 < p < 1`, `(1 - p) / p < α ≤ 1`, and `x ∈ ((1 - α * p) / p, 1]`, the integrand
function `smoothingOmega` for `shiftedGeomOffspringMeasure 0 p` equals
`-(α * p ^ 2) / ((α * p + p * x - 1) * (1 - p))`. -/
theorem geomZero_smoothingOmega_eq {p α x : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hα : (1 - p) / p < α) (hα1 : α ≤ 1) (hx : x ∈ Ioc ((1 - α * p) / p) 1) :
    smoothingOmega (shiftedGeomOffspringMeasure 0 p) (p / (1 - p)) α x =
      -(α * p ^ 2) / ((α * p + p * x - 1) * (1 - p)) := by
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hαp : 1 - p < α * p := (div_lt_iff₀ hp0).mp hα
  have hlin : 0 < α * p + p * x - 1 := by
    have := (div_lt_iff₀ hp0).mp hx.1; linarith
  rcases eq_or_ne x 1 with rfl | hx1
  · rw [smoothingOmega_one, integral_mul_sub_one_shiftedGeomOffspringMeasure hp0.le hp1]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    have hab : α * (p / (1 - p)) - 1 = (α * p + p - 1) / (1 - p) := by
      field_simp [h1p.ne']; ring
    rw [hab, mul_one]
    have hlin1 : α * p + p - 1 ≠ 0 := by linarith
    field_simp [h1p.ne', hlin1]
  · have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hx0 : 0 ≤ x := (div_nonneg (by nlinarith) hp0.le).trans hx.1.le
    have hpx : 0 < 1 - p * x := by nlinarith
    rw [smoothingOmega_of_ne_one _ _ _ hx1,
      pgf_shiftedGeomOffspringMeasure_of_mem_Icc hp0.le hp1 ⟨hx0, hx.2⟩, pow_zero, mul_one]
    have hden_eq : α * ((1 - p) / (1 - p * x)) - x + 1 - α =
        -(1 - x) * (α * p + p * x - 1) / (1 - p * x) := by
      field_simp [hpx.ne']; ring
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt.ne'
    have hden_ne : -(1 - x) * (α * p + p * x - 1) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr h1x) hlin.ne'
    rw [hden_eq, div_div_eq_mul_div,
      show α * (p / (1 - p)) - 1 = (α * p + p - 1) / (1 - p) by field_simp [h1p.ne']; ring]
    rw [div_mul_eq_mul_div, div_div, div_add_div _ _ (mul_ne_zero h1p.ne' hden_ne) h1x,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h1p.ne' hden_ne) h1x)
        (mul_ne_zero hlin.ne' h1p.ne')]
    ring

/-- For `1 / 2 < p < 1`, `(1 - p) / p < α ≤ 1`, and `x ∈ ((1 - α * p) / p, 1]`, the integrating
factor `smoothingCapOmega` for `shiftedGeomOffspringMeasure 0 p` equals
`((α * p + p * x - 1) / (α * p + p - 1)) ^ (-(α * p / (1 - p)))`. -/
theorem geomZero_smoothingCapOmega_eq {p α x : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hα : (1 - p) / p < α) (hα1 : α ≤ 1) (hx : x ∈ Ioc ((1 - α * p) / p) 1) :
    smoothingCapOmega (shiftedGeomOffspringMeasure 0 p) (p / (1 - p)) α x =
      ((α * p + p * x - 1) / (α * p + p - 1)) ^ (-(α * p / (1 - p))) := by
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlin : 0 < p * x + (α * p - 1) := by
    have := (div_lt_iff₀ hp0).mp hx.1; linarith
  have hcap := smoothingCapOmega_eq_rpow_of_omega_eq (κ := shiftedGeomOffspringMeasure 0 p)
    (b := p / (1 - p)) (α := α) (A := α * p ^ 2 / (1 - p)) (B := p) (C := α * p - 1)
    hp0 hx.2 hlin fun τ hτ ↦ by
      rw [uIcc_of_ge hx.2] at hτ
      rw [geomZero_smoothingOmega_eq hp hp1 hα hα1 ⟨hx.1.trans_le hτ.1, hτ.2⟩,
        show α * p + p * τ - 1 = p * τ + (α * p - 1) by ring]
      have hτlin : p * τ + (α * p - 1) ≠ 0 := by nlinarith [hτ.1]
      field_simp [h1p.ne', hτlin]
  have harg : (p * x + (α * p - 1)) / (p + (α * p - 1)) =
      (α * p + p * x - 1) / (α * p + p - 1) := by ring
  have hexp : -(α * p ^ 2 / (1 - p) / p) = -(α * p / (1 - p)) := by
    field_simp [hp0.ne', h1p.ne']
  rwa [harg, hexp] at hcap

/-- For `0 < p`, the specialized parameter `2 * (1 - p) / p` lies in `(-∞, 1]` if and only if
`2 / 3 ≤ p`. -/
theorem geomZero_spec_alpha_le_one_iff {p : ℝ} (hp0 : 0 < p) :
    2 * (1 - p) / p ≤ 1 ↔ 2 / 3 ≤ p := by
  rw [div_le_one hp0]
  constructor <;> intro h <;> linarith

/-- In the specialized geometric case `α = 2 * (1 - p) / p` (`2 / 3 ≤ p < 1`),
`smoothingCapOmega` simplifies to `((1 - p) / (1 + p * (x - 2))) ^ 2` on `((2p - 1) / p, 1]`. -/
theorem geomZero_spec_smoothingCapOmega_eq {p x : ℝ} (hp : 2 / 3 ≤ p) (hp1 : p < 1)
    (hx : x ∈ Ioc ((2 * p - 1) / p) 1) :
    smoothingCapOmega (shiftedGeomOffspringMeasure 0 p) (p / (1 - p)) (2 * (1 - p) / p) x =
      ((1 - p) / (1 + p * (x - 2))) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hα : (1 - p) / p < 2 * (1 - p) / p :=
    div_lt_div_of_pos_right (by linarith) hp0
  have hα1 : 2 * (1 - p) / p ≤ 1 := (geomZero_spec_alpha_le_one_iff hp0).mpr hp
  have hu : (1 - 2 * (1 - p) / p * p) / p = (2 * p - 1) / p := by
    field_simp [hp0.ne']; ring
  rw [geomZero_smoothingCapOmega_eq (by linarith) hp1 hα hα1 (hu.symm ▸ hx)]
  have hnum : 2 * (1 - p) / p * p + p * x - 1 = 1 + p * (x - 2) := by
    field_simp [hp0.ne']; ring
  have hden : 2 * (1 - p) / p * p + p - 1 = 1 - p := by
    field_simp [hp0.ne']; ring
  have hexp : -(2 * (1 - p) / p * p / (1 - p)) = (-2 : ℝ) := by
    field_simp [hp0.ne', h1p.ne']
  have hpos : 0 < 1 + p * (x - 2) := by
    have := (div_lt_iff₀ hp0).mp hx.1; linarith
  rw [hnum, hden, hexp, div_rpow_neg_two hpos h1p]

/-- `invSqrtExpMeasure (1 / 2) (1 / 4) (1 / 4)` is a probability measure on `ℝ`. -/
theorem geomZero_spec_isProbabilityMeasure :
    IsProbabilityMeasure (invSqrtExpMeasure (1 / 2) (1 / 4) (1 / 4)) := by
  refine isProbabilityMeasure_invSqrtExpMeasure (by norm_num) (by norm_num) (by norm_num) ?_
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- Laplace transform of `invSqrtExpMeasure (1 / 2) (1 / 4) (1 / 4)` on `[0, ∞)`. -/
theorem geomZero_spec_nonnegLaplace {t : ℝ} (ht : 0 ≤ t) :
    nonnegLaplace (invSqrtExpMeasure (1 / 2) (1 / 4) (1 / 4)) t =
      1 / 2 + 1 / (2 * Real.sqrt (4 * t + 1)) := by
  rw [nonnegLaplace_def, integral_exp_neg_mul_invSqrtExpMeasure (by norm_num) (by norm_num)
    (by norm_num) ht]
  have hsq : Real.sqrt (4 * t + 1) = 2 * Real.sqrt (t + 1 / 4) := by
    rw [show 4 * t + 1 = 2 ^ 2 * (t + 1 / 4) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  rw [hsq]
  have hs : Real.sqrt (t + 1 / 4) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [hs]
  ring

/-- Specialized explicit fixed point for geometric offspring (`s = 0`, `2 / 3 ≤ p < 1`,
`α = 2 * (1 - p) / p`): `invSqrtExpMeasure (1 / 2) (1 / 4) (1 / 4)` equals `mandelbrotLaw κ μ b`,
has unit mean, is the unique unit-mean fixed point of `smoothingTransform κ μ b` on `[0, ∞)`, and
satisfies the explicit formulas for `smoothingAuxU` and `nonnegLaplace`. -/
theorem geomZero_spec_fixedPoint {p : ℝ} (hp : 2 / 3 ≤ p) (hp1 : p < 1) :
    let κ : Measure ℕ := shiftedGeomOffspringMeasure 0 p
    let b : ℝ := p / (1 - p)
    let α : ℝ := 2 * (1 - p) / p
    let γ : ℝ := 1 - 1 / (α * b - 1)
    let μ : Measure ℝ := betaPowerWeightMeasure b α γ
    let ν : Measure ℝ := invSqrtExpMeasure (1 / 2) (1 / 4) (1 / 4)
    ν = mandelbrotLaw κ μ b ∧
      ∫ s, s ∂ν = 1 ∧
      smoothingTransform κ μ b ν = ν ∧
      (∀ t ≥ 0, smoothingAuxU μ b ν t =
        (2 * p - 1) / p + 2 * (1 - p) / (p * (Real.sqrt (4 * t + 1) + 1))) ∧
      (∀ t ≥ 0, nonnegLaplace ν t = 1 / 2 + 1 / (2 * Real.sqrt (4 * t + 1))) ∧
      ∀ (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀], ν₀ (Iio 0) = 0 → Integrable id ν₀ →
        ∫ s, s ∂ν₀ = 1 → smoothingTransform κ μ b ν₀ = ν₀ → ν₀ = ν := by
  intro κ b α γ μ ν
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have _ : IsProbabilityMeasure ν := geomZero_spec_isProbabilityMeasure
  obtain ⟨hmean, hb1⟩ := geomZero_mean_and_one_lt (by linarith) hp1
  have hα_gt : (1 - p) / p < α := div_lt_div_of_pos_right (by linarith) hp0
  have hαb : 1 / b < α := by
    have hb_inv : 1 / b = (1 - p) / p := by dsimp [b]; rw [one_div_div]
    rwa [hb_inv]
  have hα1 : α ≤ 1 := (geomZero_spec_alpha_le_one_iff hp0).mpr hp
  have hu_inf : smoothingUInf κ α = (2 * p - 1) / p := by
    rw [geomZero_smoothingUInf_eq (by linarith) hp1 hα_gt hα1]
    dsimp [α]; field_simp [hp0.ne']; ring
  have hbk : b * (1 - p) * 4 = 4 * p := by dsimp [b]; field_simp [h1p.ne']
  have hres := geomSpec_fixedPoint_driver (s := 0) (ν := ν) (by linarith) hp1 hmean.symm hb1
    hαb hα1 (by norm_num : (0 : ℝ) < 4) hbk hu_inf
    (fun x hx ↦ geomZero_spec_smoothingCapOmega_eq hp hp1 hx) (invSqrtExpMeasure_Iio_zero _ _ _)
    (fun t ht ↦ by
      rw [geomZero_spec_nonnegLaplace ht]
      obtain ⟨hu_Icc, hden⟩ :=
        geomSpec_candidate_Icc_and_den (by linarith) hp1 (by norm_num : (0 : ℝ) < 4) ht
      rw [pgf_shiftedGeomOffspringMeasure_of_mem_Icc hp0.le hp1 hu_Icc, pow_zero, mul_one, hden]
      have hR_pos : 0 < Real.sqrt (4 * t + 1) := Real.sqrt_pos.mpr (by linarith)
      have hR1 : 0 < 1 + Real.sqrt (4 * t + 1) := by linarith
      field_simp [h1p.ne', hR_pos.ne', hR1.ne']
      ring)
  refine ⟨hres.1, hres.2.1, hres.2.2.1, fun t ht ↦ ?_,
    fun t ht ↦ geomZero_spec_nonnegLaplace ht, hres.2.2.2.2⟩
  rw [hres.2.2.2.1 t ht, add_comm 1 (Real.sqrt (4 * t + 1))]

/-- Non-injectivity of `(N, μ) ↦ mandelbrotLaw κ μ b`: the two distinct admissible parameter pairs
arising from `p₁ = 2 / 3` and `p₂ = 3 / 4` in the unshifted geometric family satisfy all standing
assumptions with `κ₁ ≠ κ₂` and `μ₁ ≠ μ₂`, yet induce the same law
`invSqrtExpMeasure (1 / 2) (1 / 4) (1 / 4)`. -/
theorem geomZero_mandelbrotLaw_not_injective :
    let p₁ : ℝ := 2 / 3
    let p₂ : ℝ := 3 / 4
    let κ₁ : Measure ℕ := shiftedGeomOffspringMeasure 0 p₁
    let κ₂ : Measure ℕ := shiftedGeomOffspringMeasure 0 p₂
    let b₁ : ℝ := p₁ / (1 - p₁)
    let b₂ : ℝ := p₂ / (1 - p₂)
    let α₁ : ℝ := 2 * (1 - p₁) / p₁
    let α₂ : ℝ := 2 * (1 - p₂) / p₂
    let μ₁ : Measure ℝ := betaPowerWeightMeasure b₁ α₁ (1 - 1 / (α₁ * b₁ - 1))
    let μ₂ : Measure ℝ := betaPowerWeightMeasure b₂ α₂ (1 - 1 / (α₂ * b₂ - 1))
    IsProbabilityMeasure κ₁ ∧ Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ₁ ∧
      ∫ n : ℕ, (n : ℝ) ∂κ₁ = b₁ ∧ 1 < b₁ ∧
      IsProbabilityMeasure μ₁ ∧ μ₁ (Iio 0) = 0 ∧ Integrable (fun x : ℝ ↦ x ^ 2) μ₁ ∧
      ∫ x, x ∂μ₁ = 1 ∧ ∫ x, x ^ 2 ∂μ₁ < b₁ ∧
      IsProbabilityMeasure κ₂ ∧ Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ₂ ∧
      ∫ n : ℕ, (n : ℝ) ∂κ₂ = b₂ ∧ 1 < b₂ ∧
      IsProbabilityMeasure μ₂ ∧ μ₂ (Iio 0) = 0 ∧ Integrable (fun x : ℝ ↦ x ^ 2) μ₂ ∧
      ∫ x, x ∂μ₂ = 1 ∧ ∫ x, x ^ 2 ∂μ₂ < b₂ ∧
      κ₁ ≠ κ₂ ∧ μ₁ ≠ μ₂ ∧
      mandelbrotLaw κ₁ μ₁ b₁ = mandelbrotLaw κ₂ μ₂ b₂ := by
  intro p₁ p₂ κ₁ κ₂ b₁ b₂ α₁ α₂ μ₁ μ₂
  have hm₁ := betaPowerWeightMeasure_moments_of_gamma_eq (b := b₁) (α := α₁)
    (by norm_num [b₁, p₁]) (by norm_num [b₁, α₁, p₁]) (by norm_num [α₁, p₁]) rfl
  have hm₂ := betaPowerWeightMeasure_moments_of_gamma_eq (b := b₂) (α := α₂)
    (by norm_num [b₂, p₂]) (by norm_num [b₂, α₂, p₂]) (by norm_num [α₂, p₂]) rfl
  obtain ⟨hmean₁, hb₁⟩ := geomZero_mean_and_one_lt (p := p₁) (by norm_num [p₁]) (by norm_num [p₁])
  obtain ⟨hmean₂, hb₂⟩ := geomZero_mean_and_one_lt (p := p₂) (by norm_num [p₂]) (by norm_num [p₂])
  have hlaw₁ := (geomZero_spec_fixedPoint (p := p₁) (by norm_num [p₁]) (by norm_num [p₁])).1
  have hlaw₂ := (geomZero_spec_fixedPoint (p := p₂) (by norm_num [p₂]) (by norm_num [p₂])).1
  have hκ_ne : κ₁ ≠ κ₂ := fun h ↦ by
    have heq : p₁ / (1 - p₁) = p₂ / (1 - p₂) := by
      calc p₁ / (1 - p₁) = ∫ n : ℕ, (n : ℝ) ∂κ₁ := hmean₁.symm
        _ = ∫ n : ℕ, (n : ℝ) ∂κ₂ := by rw [h]
        _ = p₂ / (1 - p₂) := hmean₂
    norm_num [p₁, p₂] at heq
  have hμ_ne : μ₁ ≠ μ₂ := fun h ↦ by
    have h1 : μ₁.real ({0}ᶜ) = α₁ := betaPowerWeightMeasure_real_compl_zero
      (by norm_num [b₁, p₁]) (by norm_num [α₁, p₁]) (by norm_num [α₁, p₁]) hm₁.1
    have h2 : μ₂.real ({0}ᶜ) = α₂ := betaPowerWeightMeasure_real_compl_zero
      (by norm_num [b₂, p₂]) (by norm_num [α₂, p₂]) (by norm_num [α₂, p₂]) hm₂.1
    rw [h] at h1
    have : α₁ = α₂ := h1.symm.trans h2
    norm_num [α₁, α₂, p₁, p₂] at this
  exact ⟨isProbabilityMeasure_shiftedGeomOffspringMeasure (by norm_num [p₁]) (by norm_num [p₁]),
    integrable_sq_shiftedGeomOffspringMeasure (by norm_num [p₁]) (by norm_num [p₁]),
    hmean₁, hb₁, hm₁.2.1, betaPowerWeightMeasure_Iio_zero _ _ _,
    integrable_sq_betaPowerWeightMeasure (by norm_num [b₁, p₁]) (by norm_num [α₁, p₁])
      (by norm_num [α₁, p₁]) hm₁.1, hm₁.2.2.1, hm₁.2.2.2,
    isProbabilityMeasure_shiftedGeomOffspringMeasure (by norm_num [p₂]) (by norm_num [p₂]),
    integrable_sq_shiftedGeomOffspringMeasure (by norm_num [p₂]) (by norm_num [p₂]),
    hmean₂, hb₂, hm₂.2.1, betaPowerWeightMeasure_Iio_zero _ _ _,
    integrable_sq_betaPowerWeightMeasure (by norm_num [b₂, p₂]) (by norm_num [α₂, p₂])
      (by norm_num [α₂, p₂]) hm₂.1, hm₂.2.2.1, hm₂.2.2.2,
    hκ_ne, hμ_ne, hlaw₁.symm.trans hlaw₂⟩

end GeomZero

/-! ### 2. Shifted geometric offspring (`s = 1`): `φ(x) = (1 - p) x / (1 - p x)` -/

section GeomOne

/-- For `0 < p < 1`, the shifted geometric offspring law `shiftedGeomOffspringMeasure 1 p` has mean
`1 + p / (1 - p) > 1`. -/
theorem geomOne_mean_and_one_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ n : ℕ, (n : ℝ) ∂(shiftedGeomOffspringMeasure 1 p) = 1 + p / (1 - p) ∧
      1 < 1 + p / (1 - p) := by
  refine ⟨by simpa using integral_natCast_shiftedGeomOffspringMeasure (s := 1) hp0.le hp1, ?_⟩
  linarith [div_pos hp0 (sub_pos.mpr hp1)]

/-- For `p < 1`, the beta-power exponent `1 - 1 / (α * b - 1)` for `b = 1 + p / (1 - p)`
simplifies to `1 - (1 - p) / (α - 1 + p)`. -/
theorem geomOne_gamma_eq {p α : ℝ} (hp1 : p < 1) :
    1 - 1 / (α * (1 + p / (1 - p)) - 1) = 1 - (1 - p) / (α - 1 + p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hab1 : α * (1 + p / (1 - p)) - 1 = (α - 1 + p) / (1 - p) := by
    field_simp [h1p.ne']; ring
  rw [hab1, one_div_div]

/-- For `0 < p < 1` and `1 - p < α ≤ 1`, the zero-atom fixed point of
`shiftedGeomOffspringMeasure 1 p` is `(1 - p) * (1 - α) / (p * α)`. -/
theorem geomOne_smoothingZeroAtom_eq {p α : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 1 - p < α) (hα1 : α ≤ 1) :
    smoothingZeroAtom (shiftedGeomOffspringMeasure 1 p) α = (1 - p) * (1 - α) / (p * α) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hα0 : 0 < α := by linarith
  have _ : IsProbabilityMeasure (shiftedGeomOffspringMeasure 1 p) :=
    isProbabilityMeasure_shiftedGeomOffspringMeasure hp0.le hp1
  have hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) (shiftedGeomOffspringMeasure 1 p) :=
    integrable_natCast_shiftedGeomOffspringMeasure hp0.le hp1
  obtain ⟨hmean, _⟩ := geomOne_mean_and_one_lt hp0 hp1
  have hαb : 1 < α * ∫ n : ℕ, (n : ℝ) ∂(shiftedGeomOffspringMeasure 1 p) := by
    rw [hmean, show 1 + p / (1 - p) = 1 / (1 - p) by field_simp [h1p.ne']; ring,
      mul_one_div, one_lt_div h1p]
    exact hα
  symm
  refine eq_smoothingZeroAtom_of_mem_Ico hN1 ⟨hα0.le, hα1⟩ hαb
    ⟨div_nonneg (mul_nonneg h1p.le (sub_nonneg.mpr hα1)) (mul_pos hp0 hα0).le,
      (div_lt_one (mul_pos hp0 hα0)).mpr (by nlinarith)⟩ ?_
  have harg : α * ((1 - p) * (1 - α) / (p * α)) + 1 - α = (1 - α) / p := by
    field_simp [hp0.ne', hα0.ne']; ring
  have hmem : (1 - α) / p ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hα1) hp0.le, (div_le_one hp0).mpr (by linarith)⟩
  rw [harg, pgf_shiftedGeomOffspringMeasure_of_mem_Icc hp0.le hp1 hmem, pow_one]
  field_simp [hp0.ne', hα0.ne']
  ring

/-- For `0 < p < 1` and `1 - p < α ≤ 1`, the asymptotic limit `smoothingUInf` of
`shiftedGeomOffspringMeasure 1 p` is `(1 - α) / p`. -/
theorem geomOne_smoothingUInf_eq {p α : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 1 - p < α) (hα1 : α ≤ 1) :
    smoothingUInf (shiftedGeomOffspringMeasure 1 p) α = (1 - α) / p := by
  have hα0 : 0 < α := by linarith
  rw [smoothingUInf_def, geomOne_smoothingZeroAtom_eq hp0 hp1 hα hα1]
  field_simp [hp0.ne', hα0.ne']
  ring

/-- For `0 < p < 1`, `1 - p < α ≤ 1`, and `x ∈ ((1 - α) / p, 1]`, the integrand function
`smoothingOmega` for `shiftedGeomOffspringMeasure 1 p` equals
`-(α * p) / ((p * x + α - 1) * (1 - p))`. -/
theorem geomOne_smoothingOmega_eq {p α x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 1 - p < α) (hα1 : α ≤ 1) (hx : x ∈ Ioc ((1 - α) / p) 1) :
    smoothingOmega (shiftedGeomOffspringMeasure 1 p) (1 + p / (1 - p)) α x =
      -(α * p) / ((p * x + α - 1) * (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlin : 0 < p * x + α - 1 := by
    have := (div_lt_iff₀ hp0).mp hx.1; linarith
  rcases eq_or_ne x 1 with rfl | hx1
  · rw [smoothingOmega_one, integral_mul_sub_one_shiftedGeomOffspringMeasure hp0.le hp1]
    have hab : α * (1 + p / (1 - p)) - 1 = (p + α - 1) / (1 - p) := by
      field_simp [h1p.ne']; ring
    simp only [Nat.cast_one, sub_self, mul_zero, mul_one, zero_add]
    rw [hab]
    have hlin1 : p + α - 1 ≠ 0 := by linarith
    field_simp [h1p.ne', hlin1]
    ring
  · have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hx0 : 0 ≤ x := (div_nonneg (sub_nonneg.mpr hα1) hp0.le).trans hx.1.le
    have hpx : 0 < 1 - p * x := by nlinarith
    rw [smoothingOmega_of_ne_one _ _ _ hx1,
      pgf_shiftedGeomOffspringMeasure_of_mem_Icc hp0.le hp1 ⟨hx0, hx.2⟩, pow_one]
    have hden_eq : α * ((1 - p) * x / (1 - p * x)) - x + 1 - α =
        -(1 - x) * (p * x + α - 1) / (1 - p * x) := by
      field_simp [hpx.ne']; ring
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt.ne'
    rw [hden_eq, div_div_eq_mul_div,
      show α * (1 + p / (1 - p)) - 1 = (p + α - 1) / (1 - p) by field_simp [h1p.ne']; ring]
    field_simp [h1p.ne', h1x, hlin.ne', hpx.ne']
    ring

/-- For `0 < p < 1`, `1 - p < α ≤ 1`, and `x ∈ ((1 - α) / p, 1]`, the integrating factor
`smoothingCapOmega` for `shiftedGeomOffspringMeasure 1 p` equals
`((p * x + α - 1) / (p + α - 1)) ^ (-(α / (1 - p)))`. -/
theorem geomOne_smoothingCapOmega_eq {p α x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 1 - p < α) (hα1 : α ≤ 1) (hx : x ∈ Ioc ((1 - α) / p) 1) :
    smoothingCapOmega (shiftedGeomOffspringMeasure 1 p) (1 + p / (1 - p)) α x =
      ((p * x + α - 1) / (p + α - 1)) ^ (-(α / (1 - p))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlin : 0 < p * x + (α - 1) := by
    have := (div_lt_iff₀ hp0).mp hx.1; linarith
  have hcap := smoothingCapOmega_eq_rpow_of_omega_eq (κ := shiftedGeomOffspringMeasure 1 p)
    (b := 1 + p / (1 - p)) (α := α) (A := α * p / (1 - p)) (B := p) (C := α - 1)
    hp0 hx.2 hlin fun τ hτ ↦ by
      rw [uIcc_of_ge hx.2] at hτ
      rw [geomOne_smoothingOmega_eq hp0 hp1 hα hα1 ⟨hx.1.trans_le hτ.1, hτ.2⟩,
        show p * τ + α - 1 = p * τ + (α - 1) by ring]
      have hτlin : p * τ + (α - 1) ≠ 0 := by nlinarith [hτ.1]
      field_simp [h1p.ne', hτlin]
  have harg : (p * x + (α - 1)) / (p + (α - 1)) = (p * x + α - 1) / (p + α - 1) := by ring
  have hexp : -(α * p / (1 - p) / p) = -(α / (1 - p)) := by
    field_simp [hp0.ne', h1p.ne']
  rwa [harg, hexp] at hcap

/-- The specialized parameter `2 * (1 - p)` lies in `(-∞, 1]` if and only if `1 / 2 ≤ p`. -/
theorem geomOne_spec_alpha_le_one_iff (p : ℝ) : 2 * (1 - p) ≤ 1 ↔ 1 / 2 ≤ p := by
  constructor <;> intro h <;> linarith

/-- In the specialized shifted geometric case `s = 1`, `α = 2 * (1 - p)` (`1 / 2 ≤ p < 1`),
`smoothingCapOmega` simplifies to `((1 - p) / (1 + p * (x - 2))) ^ 2` on `((2p - 1) / p, 1]`. -/
theorem geomOne_spec_smoothingCapOmega_eq {p x : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1)
    (hx : x ∈ Ioc ((2 * p - 1) / p) 1) :
    smoothingCapOmega (shiftedGeomOffspringMeasure 1 p) (1 + p / (1 - p)) (2 * (1 - p)) x =
      ((1 - p) / (1 + p * (x - 2))) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hα : 1 - p < 2 * (1 - p) := by linarith
  have hα1 : 2 * (1 - p) ≤ 1 := (geomOne_spec_alpha_le_one_iff p).mpr hp
  have hu : (1 - 2 * (1 - p)) / p = (2 * p - 1) / p := by ring
  rw [geomOne_smoothingCapOmega_eq hp0 hp1 hα hα1 (hu.symm ▸ hx)]
  have hnum : p * x + 2 * (1 - p) - 1 = 1 + p * (x - 2) := by ring
  have hden : p + 2 * (1 - p) - 1 = 1 - p := by ring
  have hexp : -(2 * (1 - p) / (1 - p)) = (-2 : ℝ) := by field_simp [h1p.ne']
  have hpos : 0 < 1 + p * (x - 2) := by
    have := (div_lt_iff₀ hp0).mp hx.1; linarith
  rw [hnum, hden, hexp, div_rpow_neg_two hpos h1p]

private lemma rpow_three_halves_eq_mul_sqrt {p : ℝ} (hp0 : 0 < p) :
    p ^ (3 / 2 : ℝ) = p * Real.sqrt p := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- For `1 / 2 ≤ p < 1`, the inverse-square-root exponential mixture
`invSqrtExpMeasure ((2p - 1)/(2p)) (1/(4 p^(3/2))) (1/(4p))` is a probability measure. -/
theorem geomOne_spec_isProbabilityMeasure {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) :
    IsProbabilityMeasure
      (invSqrtExpMeasure ((2 * p - 1) / (2 * p)) (1 / (4 * p ^ (3 / 2 : ℝ))) (1 / (4 * p))) := by
  have hp0 : 0 < p := by linarith
  refine isProbabilityMeasure_invSqrtExpMeasure (div_nonneg (by linarith) (by linarith))
    (by positivity) (by positivity) ?_
  rw [rpow_three_halves_eq_mul_sqrt hp0, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two]
  have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  field_simp [hp0.ne', hsp]
  ring

/-- Laplace transform of `invSqrtExpMeasure ((2p - 1)/(2p)) (1/(4 p^(3/2))) (1/(4p))` on
`[0, ∞)`. -/
theorem geomOne_spec_nonnegLaplace {p t : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) (ht : 0 ≤ t) :
    nonnegLaplace
      (invSqrtExpMeasure ((2 * p - 1) / (2 * p)) (1 / (4 * p ^ (3 / 2 : ℝ))) (1 / (4 * p))) t =
      (2 * p - 1) / (2 * p) + 1 / (2 * p * Real.sqrt (4 * p * t + 1)) := by
  have hp0 : 0 < p := by linarith
  rw [nonnegLaplace_def, integral_exp_neg_mul_invSqrtExpMeasure
    (div_nonneg (by linarith) (by linarith)) (by positivity) (by positivity) ht,
    rpow_three_halves_eq_mul_sqrt hp0]
  have hsq : Real.sqrt (t + 1 / (4 * p)) = Real.sqrt (4 * p * t + 1) / (2 * Real.sqrt p) := by
    rw [show t + 1 / (4 * p) = (4 * p * t + 1) / (2 ^ 2 * p) by field_simp [hp0.ne']; ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  rw [hsq]
  have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  have hsR : Real.sqrt (4 * p * t + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hp0.ne', hsp, hsR]
  ring

/-- Specialized explicit fixed point for shifted geometric offspring (`s = 1`, `1 / 2 ≤ p < 1`,
`α = 2 * (1 - p)`): `invSqrtExpMeasure ((2p - 1)/(2p)) (1/(4 p^(3/2))) (1/(4p))` is a probability
measure equal to `mandelbrotLaw κ μ b`, has unit mean, is the unique unit-mean fixed point of
`smoothingTransform κ μ b` on `[0, ∞)`, and satisfies the explicit formulas for `smoothingAuxU`
and `nonnegLaplace`. -/
theorem geomOne_spec_fixedPoint {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) :
    let κ : Measure ℕ := shiftedGeomOffspringMeasure 1 p
    let b : ℝ := 1 + p / (1 - p)
    let α : ℝ := 2 * (1 - p)
    let γ : ℝ := 1 - 1 / (α * b - 1)
    let μ : Measure ℝ := betaPowerWeightMeasure b α γ
    let ν : Measure ℝ :=
      invSqrtExpMeasure ((2 * p - 1) / (2 * p)) (1 / (4 * p ^ (3 / 2 : ℝ))) (1 / (4 * p))
    IsProbabilityMeasure ν ∧
      ν = mandelbrotLaw κ μ b ∧
      ∫ s, s ∂ν = 1 ∧
      smoothingTransform κ μ b ν = ν ∧
      (∀ t ≥ 0, smoothingAuxU μ b ν t =
        (2 * p - 1) / p + 2 * (1 - p) / (p * (Real.sqrt (4 * p * t + 1) + 1))) ∧
      (∀ t ≥ 0, nonnegLaplace ν t =
        (2 * p - 1) / (2 * p) + 1 / (2 * p * Real.sqrt (4 * p * t + 1))) ∧
      ∀ (ν₁ : Measure ℝ) [IsProbabilityMeasure ν₁], ν₁ (Iio 0) = 0 → Integrable id ν₁ →
        ∫ s, s ∂ν₁ = 1 → smoothingTransform κ μ b ν₁ = ν₁ → ν₁ = ν := by
  intro κ b α γ μ ν
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hν_prob : IsProbabilityMeasure ν := geomOne_spec_isProbabilityMeasure hp hp1
  obtain ⟨hmean, hb1⟩ := geomOne_mean_and_one_lt hp0 hp1
  have hα_gt : 1 - p < α := by dsimp [α]; linarith
  have hαb : 1 / b < α := by
    rwa [show 1 / b = 1 - p by dsimp [b]; field_simp [h1p.ne']; ring]
  have hα1 : α ≤ 1 := (geomOne_spec_alpha_le_one_iff p).mpr hp
  have hu_inf : smoothingUInf κ α = (2 * p - 1) / p := by
    rw [geomOne_smoothingUInf_eq hp0 hp1 hα_gt hα1]; dsimp [α]; ring
  have hbk : b * (1 - p) * (4 * p) = 4 * p := by dsimp [b]; field_simp [h1p.ne']; ring
  have hres := geomSpec_fixedPoint_driver (s := 1) (ν := ν) hp hp1 hmean.symm hb1
    hαb hα1 (by positivity : 0 < 4 * p) hbk hu_inf
    (fun x hx ↦ geomOne_spec_smoothingCapOmega_eq hp hp1 hx) (invSqrtExpMeasure_Iio_zero _ _ _)
    (fun t ht ↦ by
      rw [geomOne_spec_nonnegLaplace hp hp1 ht]
      obtain ⟨hu_Icc, hden⟩ :=
        geomSpec_candidate_Icc_and_den hp hp1 (by positivity : 0 < 4 * p) ht
      rw [pgf_shiftedGeomOffspringMeasure_of_mem_Icc hp0.le hp1 hu_Icc, pow_one, hden]
      have hR_pos : 0 < Real.sqrt (4 * p * t + 1) := Real.sqrt_pos.mpr (by positivity)
      have hR1 : 0 < 1 + Real.sqrt (4 * p * t + 1) := by linarith
      field_simp [hp0.ne', h1p.ne', hR_pos.ne', hR1.ne']
      ring)
  refine ⟨hν_prob, hres.1, hres.2.1, hres.2.2.1, fun t ht ↦ ?_,
    fun t ht ↦ geomOne_spec_nonnegLaplace hp hp1 ht, hres.2.2.2.2⟩
  rw [hres.2.2.2.1 t ht, add_comm 1 (Real.sqrt (4 * p * t + 1))]

end GeomOne

/-! ### 3. Shifted geometric offspring (`s = 2`): `φ(x) = (1 - p) x^2 / (1 - p x)` -/

section GeomTwo

/-- For `0 < p < 1`, the shifted geometric offspring law `shiftedGeomOffspringMeasure 2 p` has mean
`2 + p / (1 - p) > 1`. -/
theorem geomTwo_mean_and_one_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ n : ℕ, (n : ℝ) ∂(shiftedGeomOffspringMeasure 2 p) = 2 + p / (1 - p) ∧
      1 < 2 + p / (1 - p) := by
  refine ⟨by simpa using integral_natCast_shiftedGeomOffspringMeasure (s := 2) hp0.le hp1, ?_⟩
  linarith [div_pos hp0 (sub_pos.mpr hp1)]

/-- For `p < 1`, the beta-power exponent `1 - 1 / (α * b - 1)` for `b = 2 + p / (1 - p)`
simplifies to `1 + (1 - p) / (α * p - 2 * α - p + 1)`. -/
theorem geomTwo_gamma_eq {p α : ℝ} (hp1 : p < 1) :
    1 - 1 / (α * (2 + p / (1 - p)) - 1) = 1 + (1 - p) / (α * p - 2 * α - p + 1) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hab1 : α * (2 + p / (1 - p)) - 1 = -(α * p - 2 * α - p + 1) / (1 - p) := by
    field_simp [h1p.ne']; ring
  rw [hab1, one_div_div, div_neg, sub_neg_eq_add]

private lemma geomTwo_alpha_bounds {p α : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 1 - 1 / (2 - p) < α) :
    0 < α ∧ 0 < α + p - α * p ∧ 0 < 2 * α + p - α * p - 1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h2p : 0 < 2 - p := by linarith
  have h1 : (1 - p) / (2 - p) < α := by
    rwa [show 1 - 1 / (2 - p) = (1 - p) / (2 - p) by field_simp [h2p.ne']; ring] at hα
  have hα0 : 0 < α := (div_pos h1p h2p).trans h1
  have hlin : 0 < 2 * α + p - α * p - 1 := by
    have := (div_lt_iff₀ h2p).mp h1; linarith
  exact ⟨hα0, by nlinarith, hlin⟩

/-- For `0 < p < 1` and `1 - 1 / (2 - p) < α ≤ 1`, the zero-atom fixed point of
`shiftedGeomOffspringMeasure 2 p` is `(1 - p) * (1 - α) ^ 2 / (α * (α + p - α * p))`. -/
theorem geomTwo_smoothingZeroAtom_eq {p α : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 1 - 1 / (2 - p) < α) (hα1 : α ≤ 1) :
    smoothingZeroAtom (shiftedGeomOffspringMeasure 2 p) α =
      (1 - p) * (1 - α) ^ 2 / (α * (α + p - α * p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  obtain ⟨hα0, hB, hBC⟩ := geomTwo_alpha_bounds hp0 hp1 hα
  have _ : IsProbabilityMeasure (shiftedGeomOffspringMeasure 2 p) :=
    isProbabilityMeasure_shiftedGeomOffspringMeasure hp0.le hp1
  have hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) (shiftedGeomOffspringMeasure 2 p) :=
    integrable_natCast_shiftedGeomOffspringMeasure hp0.le hp1
  obtain ⟨hmean, _⟩ := geomTwo_mean_and_one_lt hp0 hp1
  have hαb : 1 < α * ∫ n : ℕ, (n : ℝ) ∂(shiftedGeomOffspringMeasure 2 p) := by
    rw [hmean, show 2 + p / (1 - p) = (2 - p) / (1 - p) by field_simp [h1p.ne']; ring,
      ← mul_div_assoc, one_lt_div h1p]
    linarith
  symm
  refine eq_smoothingZeroAtom_of_mem_Ico hN1 ⟨hα0.le, hα1⟩ hαb
    ⟨div_nonneg (mul_nonneg h1p.le (sq_nonneg _)) (mul_pos hα0 hB).le,
      (div_lt_one (mul_pos hα0 hB)).mpr (by nlinarith)⟩ ?_
  have harg : α * ((1 - p) * (1 - α) ^ 2 / (α * (α + p - α * p))) + 1 - α =
      (1 - α) / (α + p - α * p) := by
    field_simp [hα0.ne', hB.ne']; ring
  have hmem : (1 - α) / (α + p - α * p) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hα1) hB.le, (div_le_one hB).mpr (by linarith)⟩
  rw [harg, pgf_shiftedGeomOffspringMeasure_of_mem_Icc hp0.le hp1 hmem]
  have hden : 1 - p * ((1 - α) / (α + p - α * p)) = α / (α + p - α * p) := by
    rw [eq_div_iff hB.ne', sub_mul, one_mul, mul_div_assoc', div_mul_cancel₀ _ hB.ne']
    ring
  rw [hden]
  field_simp [hα0.ne', hB.ne']

/-- For `0 < p < 1` and `1 - 1 / (2 - p) < α ≤ 1`, the asymptotic limit `smoothingUInf` of
`shiftedGeomOffspringMeasure 2 p` is `(1 - α) / (α + p - α * p)`. -/
theorem geomTwo_smoothingUInf_eq {p α : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 1 - 1 / (2 - p) < α) (hα1 : α ≤ 1) :
    smoothingUInf (shiftedGeomOffspringMeasure 2 p) α = (1 - α) / (α + p - α * p) := by
  obtain ⟨hα0, hB, _⟩ := geomTwo_alpha_bounds hp0 hp1 hα
  rw [smoothingUInf_def, geomTwo_smoothingZeroAtom_eq hp0 hp1 hα hα1]
  field_simp [hα0.ne', hB.ne']
  ring

/-- For `0 < p < 1`, `1 - 1 / (2 - p) < α ≤ 1`, and `x ∈ ((1 - α) / (α + p - α * p), 1]`, the
integrand function `smoothingOmega` for `shiftedGeomOffspringMeasure 2 p` equals
`-α / (((α + p - α * p) * x + α - 1) * (1 - p))`. -/
theorem geomTwo_smoothingOmega_eq {p α x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 1 - 1 / (2 - p) < α) (hα1 : α ≤ 1) (hx : x ∈ Ioc ((1 - α) / (α + p - α * p)) 1) :
    smoothingOmega (shiftedGeomOffspringMeasure 2 p) (2 + p / (1 - p)) α x =
      -α / (((α + p - α * p) * x + α - 1) * (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  obtain ⟨_, hB, hBC⟩ := geomTwo_alpha_bounds hp0 hp1 hα
  have hlin : 0 < (α + p - α * p) * x + α - 1 := by
    have := (div_lt_iff₀ hB).mp hx.1; linarith
  rcases eq_or_ne x 1 with rfl | hx1
  · rw [smoothingOmega_one, integral_mul_sub_one_shiftedGeomOffspringMeasure hp0.le hp1]
    have hab : α * (2 + p / (1 - p)) - 1 = (2 * α + p - α * p - 1) / (1 - p) := by
      field_simp [h1p.ne']; ring
    simp only [Nat.cast_ofNat]
    rw [hab, mul_one, show α + p - α * p + α - 1 = 2 * α + p - α * p - 1 by ring]
    field_simp [h1p.ne', hBC.ne']
    ring
  · have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hx0 : 0 ≤ x := (div_nonneg (sub_nonneg.mpr hα1) hB.le).trans hx.1.le
    have hpx : 0 < 1 - p * x := by nlinarith
    rw [smoothingOmega_of_ne_one _ _ _ hx1,
      pgf_shiftedGeomOffspringMeasure_of_mem_Icc hp0.le hp1 ⟨hx0, hx.2⟩]
    have hden_eq : α * ((1 - p) * x ^ 2 / (1 - p * x)) - x + 1 - α =
        -(1 - x) * ((α + p - α * p) * x + α - 1) / (1 - p * x) := by
      field_simp [hpx.ne']; ring
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt.ne'
    have hden_ne : -(1 - x) * ((α + p - α * p) * x + α - 1) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr h1x) hlin.ne'
    rw [hden_eq, div_div_eq_mul_div,
      show α * (2 + p / (1 - p)) - 1 = (2 * α + p - α * p - 1) / (1 - p) by
        field_simp [h1p.ne']; ring]
    rw [div_mul_eq_mul_div, div_div, div_add_div _ _ (mul_ne_zero h1p.ne' hden_ne) h1x,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h1p.ne' hden_ne) h1x)
        (mul_ne_zero hlin.ne' h1p.ne')]
    ring

/-- For `0 < p < 1`, `1 - 1 / (2 - p) < α ≤ 1`, and `x ∈ ((1 - α) / (α + p - α * p), 1]`, the
integrating factor `smoothingCapOmega` for `shiftedGeomOffspringMeasure 2 p` equals
`(((α + p - α * p) * x + α - 1) / (2 * α + p - α * p - 1)) ^ (-α / ((1 - p) * (α + p - α * p)))`.
-/
theorem geomTwo_smoothingCapOmega_eq {p α x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 1 - 1 / (2 - p) < α) (hα1 : α ≤ 1) (hx : x ∈ Ioc ((1 - α) / (α + p - α * p)) 1) :
    smoothingCapOmega (shiftedGeomOffspringMeasure 2 p) (2 + p / (1 - p)) α x =
      (((α + p - α * p) * x + α - 1) / (2 * α + p - α * p - 1)) ^
        (-α / ((1 - p) * (α + p - α * p))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  obtain ⟨_, hB, _⟩ := geomTwo_alpha_bounds hp0 hp1 hα
  have hlin : 0 < (α + p - α * p) * x + (α - 1) := by
    have := (div_lt_iff₀ hB).mp hx.1; linarith
  have hcap := smoothingCapOmega_eq_rpow_of_omega_eq (κ := shiftedGeomOffspringMeasure 2 p)
    (b := 2 + p / (1 - p)) (α := α) (A := α / (1 - p)) (B := α + p - α * p) (C := α - 1)
    hB hx.2 hlin fun τ hτ ↦ by
      rw [uIcc_of_ge hx.2] at hτ
      rw [geomTwo_smoothingOmega_eq hp0 hp1 hα hα1 ⟨hx.1.trans_le hτ.1, hτ.2⟩,
        show (α + p - α * p) * τ + α - 1 = (α + p - α * p) * τ + (α - 1) by ring]
      have hτlin : (α + p - α * p) * τ + (α - 1) ≠ 0 := by nlinarith [hτ.1]
      field_simp [h1p.ne', hτlin]
  have harg : ((α + p - α * p) * x + (α - 1)) / (α + p - α * p + (α - 1)) =
      ((α + p - α * p) * x + α - 1) / (2 * α + p - α * p - 1) := by ring
  have hexp : -(α / (1 - p) / (α + p - α * p)) = -α / ((1 - p) * (α + p - α * p)) := by
    field_simp [h1p.ne', hB.ne']
  rwa [harg, hexp] at hcap

/-- Algebraic helper identities for `α = -2 p (1 - p) / D` where `D = 2 p ^ 2 - 4 p + 1 ≠ 0`. -/
private lemma geomTwo_spec_alg {p : ℝ} (hp0 : p ≠ 0) (h1p : 1 - p ≠ 0) (h2p : 2 - p ≠ 0)
    (hD : 2 * p ^ 2 - 4 * p + 1 ≠ 0) :
    let D : ℝ := 2 * p ^ 2 - 4 * p + 1
    let α : ℝ := -(2 * p * (1 - p)) / D
    α - (1 - 1 / (2 - p)) = -(1 - p) / ((2 - p) * D) ∧
      1 - α = (1 - 2 * p) / D ∧
      α * (2 + p / (1 - p)) - 1 = -1 / D ∧
      α + p - α * p = -p / D ∧
      2 * α + p - α * p - 1 = -(1 - p) / D ∧
      (1 - α) / (α + p - α * p) = (2 * p - 1) / p ∧
      -α / ((1 - p) * (α + p - α * p)) = -2 := by
  intro D α
  have hαD : α * D = -(2 * p * (1 - p)) := div_mul_cancel₀ _ hD
  have h1 : α - (1 - 1 / (2 - p)) = -(1 - p) / ((2 - p) * D) := by
    rw [eq_div_iff (mul_ne_zero h2p hD)]
    have h2 : (1 - 1 / (2 - p)) * (2 - p) = 1 - p := by field_simp [h2p]; ring
    calc (α - (1 - 1 / (2 - p))) * ((2 - p) * D)
        = (2 - p) * (α * D) - (1 - 1 / (2 - p)) * (2 - p) * D := by ring
      _ = (2 - p) * (-(2 * p * (1 - p))) - (1 - p) * D := by rw [hαD, h2]
      _ = -(1 - p) := by dsimp [D]; ring
  have h2 : 1 - α = (1 - 2 * p) / D := by
    rw [eq_div_iff hD]
    calc (1 - α) * D = D - α * D := by ring
      _ = 1 - 2 * p := by rw [hαD]; dsimp [D]; ring
  have h3 : α * (2 + p / (1 - p)) - 1 = -1 / D := by
    rw [eq_div_iff hD]
    have hb : (2 + p / (1 - p)) * (1 - p) = 2 - p := by field_simp [h1p]; ring
    have hαb : α * (2 + p / (1 - p)) * D = -2 * p * (2 - p) := by
      calc α * (2 + p / (1 - p)) * D = (α * D) * (2 + p / (1 - p)) := by ring
        _ = -2 * p * ((2 + p / (1 - p)) * (1 - p)) := by rw [hαD]; ring
        _ = -2 * p * (2 - p) := by rw [hb]
    calc (α * (2 + p / (1 - p)) - 1) * D = α * (2 + p / (1 - p)) * D - D := by ring
      _ = -1 := by rw [hαb]; dsimp [D]; ring
  have h4 : α + p - α * p = -p / D := by
    rw [eq_div_iff hD]
    calc (α + p - α * p) * D = (1 - p) * (α * D) + p * D := by ring
      _ = -p := by rw [hαD]; dsimp [D]; ring
  have h5 : 2 * α + p - α * p - 1 = -(1 - p) / D := by
    rw [eq_div_iff hD]
    calc (2 * α + p - α * p - 1) * D = (2 - p) * (α * D) + (p - 1) * D := by ring
      _ = -(1 - p) := by rw [hαD]; dsimp [D]; ring
  have h6 : (1 - α) / (α + p - α * p) = (2 * p - 1) / p := by
    rw [h2, h4, div_div_div_cancel_right₀ hD, div_eq_div_iff (neg_ne_zero.mpr hp0) hp0]
    ring
  have h7 : -α / ((1 - p) * (α + p - α * p)) = -2 := by
    rw [h4, div_eq_iff (mul_ne_zero h1p (div_ne_zero (neg_ne_zero.mpr hp0) hD))]
    dsimp [α]; ring
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- For `1 / 2 < p < 1`, the specialized parameter `α = -(2 * p * (1 - p)) / (2 * p^2 - 4 * p + 1)`
satisfies `1 - 1 / (2 - p) < α ≤ 1` and `1 - 1 / (α * (2 + p / (1 - p)) - 1) = 2 * (1 - p) ^ 2`.
-/
theorem geomTwo_spec_params {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    let b : ℝ := 2 + p / (1 - p)
    let α : ℝ := -(2 * p * (1 - p)) / (2 * p ^ 2 - 4 * p + 1)
    1 - 1 / (2 - p) < α ∧ α ≤ 1 ∧ 1 - 1 / (α * b - 1) = 2 * (1 - p) ^ 2 := by
  intro b α
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h2p : 0 < 2 - p := by linarith
  have hD : 2 * p ^ 2 - 4 * p + 1 < 0 := by nlinarith
  obtain ⟨hdiff1, hdiff2, hab1, _, _, _, _⟩ :=
    geomTwo_spec_alg hp0.ne' h1p.ne' h2p.ne' hD.ne
  have hα_lt : 1 - 1 / (2 - p) < α := by
    have hpos : 0 < -(1 - p) / ((2 - p) * (2 * p ^ 2 - 4 * p + 1)) :=
      div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg h2p hD)
    linarith
  have hα_le : α ≤ 1 := by
    have hpos : 0 < (1 - 2 * p) / (2 * p ^ 2 - 4 * p + 1) :=
      div_pos_of_neg_of_neg (by linarith) hD
    linarith
  have hγ : 1 - 1 / (α * b - 1) = 2 * (1 - p) ^ 2 := by
    rw [hab1, one_div_div]; ring
  exact ⟨hα_lt, hα_le, hγ⟩

/-- In the specialized shifted geometric case `s = 2`, `α = -2p(1 - p)/(2p^2 - 4p + 1)`
(`1 / 2 < p < 1`), `smoothingCapOmega` equals `((1 - p) / (1 + p * (x - 2))) ^ 2` on
`((2p - 1) / p, 1]`. -/
theorem geomTwo_spec_smoothingCapOmega_eq {p x : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hx : x ∈ Ioc ((2 * p - 1) / p) 1) :
    smoothingCapOmega (shiftedGeomOffspringMeasure 2 p) (2 + p / (1 - p))
        (-(2 * p * (1 - p)) / (2 * p ^ 2 - 4 * p + 1)) x =
      ((1 - p) / (1 + p * (x - 2))) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h2p : 0 < 2 - p := by linarith
  have hD : 2 * p ^ 2 - 4 * p + 1 < 0 := by nlinarith
  let α : ℝ := -(2 * p * (1 - p)) / (2 * p ^ 2 - 4 * p + 1)
  obtain ⟨hα, hα1, _⟩ := geomTwo_spec_params hp hp1
  obtain ⟨_, h1α, _, hB, hBC, hu, hexp⟩ := geomTwo_spec_alg hp0.ne' h1p.ne' h2p.ne' hD.ne
  rw [geomTwo_smoothingCapOmega_eq hp0 hp1 hα hα1 (hu.symm ▸ hx)]
  have hnum : (α + p - α * p) * x + α - 1 = -(1 + p * (x - 2)) / (2 * p ^ 2 - 4 * p + 1) := by
    calc (α + p - α * p) * x + α - 1 = (α + p - α * p) * x - (1 - α) := by ring
      _ = (-p / (2 * p ^ 2 - 4 * p + 1)) * x - (1 - 2 * p) / (2 * p ^ 2 - 4 * p + 1) := by
          rw [hB, h1α]
      _ = -(1 + p * (x - 2)) / (2 * p ^ 2 - 4 * p + 1) := by ring
  have harg : ((α + p - α * p) * x + α - 1) / (2 * α + p - α * p - 1) =
      (1 + p * (x - 2)) / (1 - p) := by
    rw [hnum, hBC, div_div_div_cancel_right₀ hD.ne, neg_div_neg_eq]
  have hpos : 0 < 1 + p * (x - 2) := by
    have := (div_lt_iff₀ hp0).mp hx.1; linarith
  rw [harg, hexp, div_rpow_neg_two hpos h1p]

/-- Counterexample at `p = 3 / 4` to the printed denominator `1 - p * (x - 2)` in the `s = 2`
specialized `Ω` formula: all standing and local assumptions hold, yet at `x = 1` the true value is
`1 ≠ ((1 - p) / (1 - p * (1 - 2))) ^ 2`, and at `x = 5 / 6 ∈ (u_∞, 1)` the true value is
`4 ≠ ((1 - p) / (1 - p * (5 / 6 - 2))) ^ 2`. -/
theorem geomTwo_spec_capOmega_printed_counterexample :
    let p : ℝ := 3 / 4
    let κ : Measure ℕ := shiftedGeomOffspringMeasure 2 p
    let b : ℝ := 2 + p / (1 - p)
    let α : ℝ := -(2 * p * (1 - p)) / (2 * p ^ 2 - 4 * p + 1)
    let γ : ℝ := 1 - 1 / (α * b - 1)
    let μ : Measure ℝ := betaPowerWeightMeasure b α γ
    IsProbabilityMeasure κ ∧
      Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ ∧
      ∫ n : ℕ, (n : ℝ) ∂κ = b ∧
      1 < b ∧
      (1 / 2 < p ∧ p < 1) ∧
      (1 - 1 / (2 - p) < α ∧ α ≤ 1) ∧
      IsProbabilityMeasure μ ∧
      μ (Iio 0) = 0 ∧
      Integrable (fun x : ℝ ↦ x ^ 2) μ ∧
      ∫ x, x ∂μ = 1 ∧
      ∫ x, x ^ 2 ∂μ < b ∧
      μ.real ({0}ᶜ) = α ∧
      smoothingCapOmega κ b α 1 = 1 ∧
      smoothingCapOmega κ b α 1 ≠ ((1 - p) / (1 - p * (1 - 2))) ^ 2 ∧
      (5 / 6 : ℝ) ∈ Ioo (smoothingUInf κ α) 1 ∧
      smoothingCapOmega κ b α (5 / 6) = 4 ∧
      smoothingCapOmega κ b α (5 / 6) ≠ ((1 - p) / (1 - p * (5 / 6 - 2))) ^ 2 := by
  intro p κ b α γ μ
  have hp : 1 / 2 < p := by norm_num [p]
  have hp1 : p < 1 := by norm_num [p]
  obtain ⟨hmean, hb1⟩ := geomTwo_mean_and_one_lt (by norm_num [p]) hp1
  obtain ⟨hα, hα1, _⟩ := geomTwo_spec_params hp hp1
  have hαb : 1 / b < α := by norm_num [b, α, p]
  have hm := betaPowerWeightMeasure_moments_of_gamma_eq hb1 hαb hα1 rfl
  have hμ_compl : μ.real ({0}ᶜ) = α := betaPowerWeightMeasure_real_compl_zero
    (by norm_num [b, p]) (by norm_num [α, p]) hα1 hm.1
  have hu_inf : smoothingUInf κ α = 2 / 3 := by
    rw [geomTwo_smoothingUInf_eq (by norm_num [p]) hp1 hα hα1]
    norm_num [α, p]
  have h56_mem : (5 / 6 : ℝ) ∈ Ioo (smoothingUInf κ α) 1 := by
    rw [hu_inf]; constructor <;> norm_num
  have hOm1 : smoothingCapOmega κ b α 1 = 1 := smoothingCapOmega_one κ b α
  have hOm56 : smoothingCapOmega κ b α (5 / 6) = 4 := by
    rw [geomTwo_spec_smoothingCapOmega_eq hp hp1 (by norm_num [p] : (5 / 6 : ℝ) ∈ Ioc _ 1)]
    norm_num [p]
  refine ⟨isProbabilityMeasure_shiftedGeomOffspringMeasure (by norm_num [p]) hp1,
    integrable_sq_shiftedGeomOffspringMeasure (by norm_num [p]) hp1, hmean, hb1, ⟨hp, hp1⟩,
    ⟨hα, hα1⟩, hm.2.1, betaPowerWeightMeasure_Iio_zero _ _ _,
    integrable_sq_betaPowerWeightMeasure (by norm_num [b, p]) (by norm_num [α, p]) hα1 hm.1,
    hm.2.2.1, hm.2.2.2, hμ_compl, hOm1, ?_, h56_mem, hOm56, ?_⟩
  · rw [hOm1]; norm_num [p]
  · rw [hOm56]; norm_num [p]

/-- For `1 / 2 < p < 1`, the repaired `invSqrtErfcMeasure` for the specialized shifted geometric
case (`s = 2`) is a probability measure. -/
theorem geomTwo_spec_isProbabilityMeasure {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    IsProbabilityMeasure
      (invSqrtErfcMeasure
        ((2 * p - 1) ^ 2 / (2 * p ^ 2))
        ((2 * p - 1) * (3 - 2 * p) / (2 * p ^ 2))
        ((2 - p) * (1 - p) ^ 2 / (2 * p ^ 3))
        ((2 - p) / (4 * p))) := by
  have hp0 : 0 < p := by linarith
  have h2p : 0 < 2 - p := by linarith
  refine isProbabilityMeasure_invSqrtErfcMeasure (by positivity) (by positivity) (fun s _ ↦ ?_) ?_
  · have hc₁ : 0 ≤ (2 * p - 1) * (3 - 2 * p) / (2 * p ^ 2) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hc₂ : 0 ≤ (2 - p) * (1 - p) ^ 2 / (2 * p ^ 3) := by positivity
    have herfc : 0 ≤ TauCeti.Real.erfc (Real.sqrt ((2 - p) / (4 * p) * s)) :=
      (TauCeti.Real.erfc_pos _).le
    positivity
  · field_simp [hp0.ne', h2p.ne']
    ring

/-- Laplace transform of the repaired `invSqrtErfcMeasure` in the specialized shifted geometric
case (`s = 2`) on `[0, ∞)`. -/
theorem geomTwo_spec_nonnegLaplace {p t : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (ht : 0 ≤ t) :
    nonnegLaplace
      (invSqrtErfcMeasure
        ((2 * p - 1) ^ 2 / (2 * p ^ 2))
        ((2 * p - 1) * (3 - 2 * p) / (2 * p ^ 2))
        ((2 - p) * (1 - p) ^ 2 / (2 * p ^ 3))
        ((2 - p) / (4 * p))) t =
      (2 * p - 1) ^ 2 / (2 * p ^ 2) +
        1 / (2 * p ^ 2 * Real.sqrt (4 * p * t / (2 - p) + 1)) -
        2 * (1 - p) ^ 2 / (p ^ 2 * (1 + Real.sqrt (4 * p * t / (2 - p) + 1))) := by
  have hp0 : 0 < p := by linarith
  have h2p : 0 < 2 - p := by linarith
  rw [nonnegLaplace_def, integral_exp_neg_mul_invSqrtErfcMeasure (by positivity) (by positivity)
    (fun s _ ↦ by
      have hc₁ : 0 ≤ (2 * p - 1) * (3 - 2 * p) / (2 * p ^ 2) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      have hc₂ : 0 ≤ (2 - p) * (1 - p) ^ 2 / (2 * p ^ 3) := by positivity
      have herfc : 0 ≤ TauCeti.Real.erfc (Real.sqrt ((2 - p) / (4 * p) * s)) :=
        (TauCeti.Real.erfc_pos _).le
      positivity) ht]
  have harg : t / ((2 - p) / (4 * p)) + 1 = 4 * p * t / (2 - p) + 1 := by
    field_simp [hp0.ne', h2p.ne']
  rw [harg]
  have hR_pos : 0 < Real.sqrt (4 * p * t / (2 - p) + 1) :=
    Real.sqrt_pos.mpr (by positivity)
  have hR1 : 0 < 1 + Real.sqrt (4 * p * t / (2 - p) + 1) := by linarith
  field_simp [hp0.ne', h2p.ne', hR_pos.ne', hR1.ne']
  ring

/-- Repaired specialized explicit fixed point for shifted geometric offspring (`s = 2`,
`1 / 2 < p < 1`, `α = -2p(1 - p) / (2p^2 - 4p + 1)`): the repaired `invSqrtErfcMeasure` is a
probability measure equal to `mandelbrotLaw κ μ b`, has unit mean, is the unique unit-mean fixed
point of `smoothingTransform κ μ b` on `[0, ∞)`, and satisfies the repaired formulas for
`smoothingAuxU` and `nonnegLaplace`. -/
theorem geomTwo_spec_fixedPoint {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    let κ : Measure ℕ := shiftedGeomOffspringMeasure 2 p
    let b : ℝ := 2 + p / (1 - p)
    let α : ℝ := -(2 * p * (1 - p)) / (2 * p ^ 2 - 4 * p + 1)
    let γ : ℝ := 1 - 1 / (α * b - 1)
    let μ : Measure ℝ := betaPowerWeightMeasure b α γ
    let ν : Measure ℝ :=
      invSqrtErfcMeasure
        ((2 * p - 1) ^ 2 / (2 * p ^ 2))
        ((2 * p - 1) * (3 - 2 * p) / (2 * p ^ 2))
        ((2 - p) * (1 - p) ^ 2 / (2 * p ^ 3))
        ((2 - p) / (4 * p))
    IsProbabilityMeasure ν ∧
      ν = mandelbrotLaw κ μ b ∧
      ∫ s, s ∂ν = 1 ∧
      smoothingTransform κ μ b ν = ν ∧
      (∀ t ≥ 0, smoothingAuxU μ b ν t =
        (2 * p - 1) / p + 2 * (1 - p) / (p * (1 + Real.sqrt (4 * p * t / (2 - p) + 1)))) ∧
      (∀ t ≥ 0, nonnegLaplace ν t =
        (2 * p - 1) ^ 2 / (2 * p ^ 2) +
          1 / (2 * p ^ 2 * Real.sqrt (4 * p * t / (2 - p) + 1)) -
          2 * (1 - p) ^ 2 / (p ^ 2 * (1 + Real.sqrt (4 * p * t / (2 - p) + 1)))) ∧
      ∀ (ν₂ : Measure ℝ) [IsProbabilityMeasure ν₂], ν₂ (Iio 0) = 0 → Integrable id ν₂ →
        ∫ s, s ∂ν₂ = 1 → smoothingTransform κ μ b ν₂ = ν₂ → ν₂ = ν := by
  intro κ b α γ μ ν
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h2p : 0 < 2 - p := by linarith
  have hD : 2 * p ^ 2 - 4 * p + 1 < 0 := by nlinarith
  have hν_prob : IsProbabilityMeasure ν := geomTwo_spec_isProbabilityMeasure hp hp1
  obtain ⟨hmean, hb1⟩ := geomTwo_mean_and_one_lt hp0 hp1
  obtain ⟨hα, hα1, _⟩ := geomTwo_spec_params hp hp1
  have hαb : 1 / b < α := by
    rwa [show 1 / b = 1 - 1 / (2 - p) by dsimp [b]; field_simp [h1p.ne', h2p.ne']; ring]
  have hu_inf : smoothingUInf κ α = (2 * p - 1) / p := by
    rw [geomTwo_smoothingUInf_eq hp0 hp1 hα hα1]
    exact (geomTwo_spec_alg hp0.ne' h1p.ne' h2p.ne' hD.ne).2.2.2.2.2.1
  have hbk : b * (1 - p) * (4 * p / (2 - p)) = 4 * p := by
    dsimp [b]; field_simp [h1p.ne', h2p.ne']; ring
  have hres := geomSpec_fixedPoint_driver (s := 2) (ν := ν) hp.le hp1 hmean.symm hb1
    hαb hα1 (by positivity : 0 < 4 * p / (2 - p)) hbk hu_inf
    (fun x hx ↦ geomTwo_spec_smoothingCapOmega_eq hp hp1 hx)
    (invSqrtErfcMeasure_Iio_zero _ _ _ _) (fun t ht ↦ by
      rw [geomTwo_spec_nonnegLaplace hp hp1 ht]
      obtain ⟨hu_Icc, hden⟩ :=
        geomSpec_candidate_Icc_and_den hp.le hp1 (by positivity : 0 < 4 * p / (2 - p)) ht
      rw [pgf_shiftedGeomOffspringMeasure_of_mem_Icc hp0.le hp1 hu_Icc, hden,
        show 4 * p / (2 - p) * t = 4 * p * t / (2 - p) by ring]
      have hR_pos : 0 < Real.sqrt (4 * p * t / (2 - p) + 1) :=
        Real.sqrt_pos.mpr (by positivity)
      have hR1 : 0 < 1 + Real.sqrt (4 * p * t / (2 - p) + 1) := by linarith
      field_simp [hp0.ne', h1p.ne', hR_pos.ne', hR1.ne']
      ring)
  refine ⟨hν_prob, hres.1, hres.2.1, hres.2.2.1, fun t ht ↦ ?_,
    fun t ht ↦ geomTwo_spec_nonnegLaplace hp hp1 ht, hres.2.2.2.2⟩
  rw [hres.2.2.2.1 t ht, show 4 * p / (2 - p) * t = 4 * p * t / (2 - p) by ring]

/-- Scale-dilation relation for the printed `s = 2` specialized law (`1 / 2 < p < 1`): the printed
`invSqrtErfcMeasure` equals the `(4 * p)⁻¹`-dilation of `mandelbrotLaw κ μ b`, hence is still a
fixed point of `smoothingTransform κ μ b`, has expectation `1 / (4 * p)`, and has right Laplace
derivative `-(1 / (4 * p))` at `0`. -/
theorem geomTwo_spec_printed_dilation {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    let κ : Measure ℕ := shiftedGeomOffspringMeasure 2 p
    let b : ℝ := 2 + p / (1 - p)
    let α : ℝ := -(2 * p * (1 - p)) / (2 * p ^ 2 - 4 * p + 1)
    let γ : ℝ := 1 - 1 / (α * b - 1)
    let μ : Measure ℝ := betaPowerWeightMeasure b α γ
    let ν_printed : Measure ℝ :=
      invSqrtErfcMeasure
        ((2 * p - 1) ^ 2 / (2 * p ^ 2))
        ((2 * p - 1) * (3 - 2 * p) / (2 * p ^ 2))
        (2 * (2 - p) * (1 - p) ^ 2 / p ^ 2)
        (2 - p)
    IsProbabilityMeasure ν_printed ∧
      ν_printed = (mandelbrotLaw κ μ b).map ((1 / (4 * p)) * ·) ∧
      smoothingTransform κ μ b ν_printed = ν_printed ∧
      ∫ s, s ∂ν_printed = 1 / (4 * p) ∧
      derivWithin (nonnegLaplace ν_printed) (Ici 0) 0 = -(1 / (4 * p)) := by
  intro κ b α γ μ ν_printed
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h2p : 0 < 2 - p := by linarith
  have hc_pos : 0 < 1 / (4 * p) := by positivity
  have hpos_dens : ∀ s > 0,
      0 ≤ (2 * p - 1) * (3 - 2 * p) / (2 * p ^ 2) *
          Real.sqrt ((2 - p) / (Real.pi * s)) * Real.exp (-((2 - p) * s)) +
        2 * (2 - p) * (1 - p) ^ 2 / p ^ 2 * TauCeti.Real.erfc (Real.sqrt ((2 - p) * s)) := by
    intro s _
    have hc₁ : 0 ≤ (2 * p - 1) * (3 - 2 * p) / (2 * p ^ 2) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hc₂ : 0 ≤ 2 * (2 - p) * (1 - p) ^ 2 / p ^ 2 := by positivity
    have herfc : 0 ≤ TauCeti.Real.erfc (Real.sqrt ((2 - p) * s)) :=
      (TauCeti.Real.erfc_pos _).le
    positivity
  have hpr_prob : IsProbabilityMeasure ν_printed := by
    refine isProbabilityMeasure_invSqrtErfcMeasure (by positivity) h2p hpos_dens ?_
    field_simp [hp0.ne', h2p.ne']; ring
  obtain ⟨hν_prob, hν_eq, _, hν_fix, _, _, _⟩ := geomTwo_spec_fixedPoint hp hp1
  have _ : IsProbabilityMeasure κ := isProbabilityMeasure_shiftedGeomOffspringMeasure hp0.le hp1
  obtain ⟨hmean, hb1⟩ := geomTwo_mean_and_one_lt hp0 hp1
  obtain ⟨hα, hα1, _⟩ := geomTwo_spec_params hp hp1
  have hαb : 1 / b < α := by
    rwa [show 1 / b = 1 - 1 / (2 - p) by dsimp [b]; field_simp [h1p.ne', h2p.ne']; ring]
  have hm := betaPowerWeightMeasure_moments_of_gamma_eq hb1 hαb hα1 rfl
  have _ : IsProbabilityMeasure μ := hm.2.1
  have hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ :=
    integrable_sq_shiftedGeomOffspringMeasure hp0.le hp1
  have hμ_sq : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    integrable_sq_betaPowerWeightMeasure (zero_lt_one.trans hb1)
      ((div_pos one_pos (zero_lt_one.trans hb1)).trans hαb) hα1 hm.1
  have hml_supp : mandelbrotLaw κ μ b (Iio 0) = 0 :=
    mandelbrotLaw_Iio_zero hN2 hmean.symm hb1 (betaPowerWeightMeasure_Iio_zero _ _ _)
      hμ_sq hm.2.2.1 hm.2.2.2
  have hml_int : Integrable id (mandelbrotLaw κ μ b) :=
    integrable_id_mandelbrotLaw hN2 hmean.symm hb1 hμ_sq hm.2.2.1 hm.2.2.2
  have hml_mean : ∫ x, x ∂(mandelbrotLaw κ μ b) = 1 :=
    integral_id_mandelbrotLaw hN2 hmean.symm hb1 hμ_sq hm.2.2.1 hm.2.2.2
  have hmap_prob : IsProbabilityMeasure ((mandelbrotLaw κ μ b).map ((1 / (4 * p)) * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr inferInstance
  have hmap_supp : ((mandelbrotLaw κ μ b).map ((1 / (4 * p)) * ·)) (Iio 0) = 0 := by
    rw [Measure.map_apply (measurable_const_mul _) measurableSet_Iio]
    have hpre : ((1 / (4 * p)) * ·) ⁻¹' Iio (0 : ℝ) = Iio 0 := by
      ext x
      simp only [mem_preimage, mem_Iio]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc_pos h⟩
    rwa [hpre]
  have hlap_eq : ∀ t ≥ 0,
      nonnegLaplace ν_printed t =
        nonnegLaplace ((mandelbrotLaw κ μ b).map ((1 / (4 * p)) * ·)) t := fun t ht ↦ by
    rw [nonnegLaplace_map_mul_left, ← hν_eq,
      geomTwo_spec_nonnegLaplace hp hp1 (mul_nonneg hc_pos.le ht),
      nonnegLaplace_def, integral_exp_neg_mul_invSqrtErfcMeasure (by positivity) h2p hpos_dens ht]
    have harg : 4 * p * (1 / (4 * p) * t) / (2 - p) + 1 = t / (2 - p) + 1 := by
      field_simp [hp0.ne', h2p.ne']
    rw [harg]
    have hR_pos : 0 < Real.sqrt (t / (2 - p) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hR1 : 0 < 1 + Real.sqrt (t / (2 - p) + 1) := by linarith
    field_simp [hp0.ne', h2p.ne', hR_pos.ne', hR1.ne']
    ring
  have hdil : ν_printed = (mandelbrotLaw κ μ b).map ((1 / (4 * p)) * ·) :=
    eq_of_nonnegLaplace_eq (invSqrtErfcMeasure_Iio_zero _ _ _ _) hmap_supp hlap_eq
  have hfix_pr : smoothingTransform κ μ b ν_printed = ν_printed := by
    rw [hdil, smoothingTransform_map_mul_left, ← hν_eq, hν_fix]
  have hmean_pr : ∫ s, s ∂ν_printed = 1 / (4 * p) := by
    rw [hdil, integral_map (measurable_const_mul _).aemeasurable (by fun_prop),
      integral_const_mul, hml_mean, mul_one]
  have hderiv_pr : derivWithin (nonnegLaplace ν_printed) (Ici 0) 0 = -(1 / (4 * p)) := by
    have hd0 : HasDerivWithinAt (nonnegLaplace (mandelbrotLaw κ μ b)) (-1) (Ici 0)
        (1 / (4 * p) * 0) := by
      simpa only [mul_zero] using hasDerivWithinAt_nonnegLaplace_zero hml_supp hml_int hml_mean
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ 1 / (4 * p) * t) (1 / (4 * p)) (Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 / (4 * p))).hasDerivWithinAt (s := Ici 0)
    have hmaps : MapsTo (fun t : ℝ ↦ 1 / (4 * p) * t) (Ici 0) (Ici 0) :=
      fun t ht ↦ mul_nonneg hc_pos.le ht
    have hcomp : HasDerivWithinAt
        (fun t : ℝ ↦ nonnegLaplace (mandelbrotLaw κ μ b) (1 / (4 * p) * t))
        ((-1) * (1 / (4 * p))) (Ici 0) 0 := hd0.comp (0 : ℝ) hlin hmaps
    have hcongr : HasDerivWithinAt (nonnegLaplace ν_printed) (-(1 / (4 * p))) (Ici 0) 0 := by
      refine (hcomp.congr (fun t _ ↦ ?_) ?_).congr_deriv (by ring)
      · rw [hdil, nonnegLaplace_map_mul_left]
      · rw [hdil, nonnegLaplace_map_mul_left]
    exact hcongr.derivWithin (uniqueDiffWithinAt_Ici 0)
  exact ⟨hpr_prob, hdil, hfix_pr, hmean_pr, hderiv_pr⟩

/-- Counterexample at `p = 3 / 4` to the printed `u(t)`, `g(t)`, and `ν` formulas in the `s = 2`
specialization: all standing and local assumptions hold, yet at `t = 1` the printed `u_printed 1`
satisfies `b * (1 - u_printed 1) * Ω(u_printed 1) = 1 / 3 ≠ 1`, and the printed law `ν_printed`
has mean `1 / 3 ≠ 1`, right Laplace derivative `-1 / 3 ≠ -1` at `0`, and differs from
`mandelbrotLaw κ μ b`. -/
theorem geomTwo_spec_printed_law_counterexample :
    let p : ℝ := 3 / 4
    let κ : Measure ℕ := shiftedGeomOffspringMeasure 2 p
    let b : ℝ := 2 + p / (1 - p)
    let α : ℝ := -(2 * p * (1 - p)) / (2 * p ^ 2 - 4 * p + 1)
    let γ : ℝ := 1 - 1 / (α * b - 1)
    let μ : Measure ℝ := betaPowerWeightMeasure b α γ
    let u_printed : ℝ → ℝ :=
      fun t ↦ (2 * p - 1) / p + 2 * (1 - p) / (p * (1 + Real.sqrt (t / (2 - p) + 1)))
    let ν_printed : Measure ℝ :=
      invSqrtErfcMeasure
        ((2 * p - 1) ^ 2 / (2 * p ^ 2))
        ((2 * p - 1) * (3 - 2 * p) / (2 * p ^ 2))
        (2 * (2 - p) * (1 - p) ^ 2 / p ^ 2)
        (2 - p)
    IsProbabilityMeasure κ ∧
      Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ ∧
      ∫ n : ℕ, (n : ℝ) ∂κ = b ∧
      1 < b ∧
      (1 / 2 < p ∧ p < 1) ∧
      (1 - 1 / (2 - p) < α ∧ α ≤ 1) ∧
      IsProbabilityMeasure μ ∧
      μ (Iio 0) = 0 ∧
      Integrable (fun x : ℝ ↦ x ^ 2) μ ∧
      ∫ x, x ∂μ = 1 ∧
      ∫ x, x ^ 2 ∂μ < b ∧
      μ.real ({0}ᶜ) = α ∧
      u_printed 1 ∈ Ioo (smoothingUInf κ α) 1 ∧
      b * (1 - u_printed 1) * smoothingCapOmega κ b α (u_printed 1) = 1 / 3 ∧
      b * (1 - u_printed 1) * smoothingCapOmega κ b α (u_printed 1) ≠ 1 ∧
      ∫ s, s ∂ν_printed = 1 / 3 ∧
      ∫ s, s ∂ν_printed ≠ 1 ∧
      derivWithin (nonnegLaplace ν_printed) (Ici 0) 0 = -1 / 3 ∧
      derivWithin (nonnegLaplace ν_printed) (Ici 0) 0 ≠ -1 ∧
      ν_printed ≠ mandelbrotLaw κ μ b := by
  intro p κ b α γ μ u_printed ν_printed
  have hp : 1 / 2 < p := by norm_num [p]
  have hp1 : p < 1 := by norm_num [p]
  obtain ⟨hmean, hb1⟩ := geomTwo_mean_and_one_lt (by norm_num [p]) hp1
  obtain ⟨hα, hα1, _⟩ := geomTwo_spec_params hp hp1
  have hαb : 1 / b < α := by norm_num [b, α, p]
  have hm := betaPowerWeightMeasure_moments_of_gamma_eq hb1 hαb hα1 rfl
  have _ : IsProbabilityMeasure κ := isProbabilityMeasure_shiftedGeomOffspringMeasure
    (by norm_num [p]) hp1
  have _ : IsProbabilityMeasure μ := hm.2.1
  have hμ_compl : μ.real ({0}ᶜ) = α := betaPowerWeightMeasure_real_compl_zero
    (by norm_num [b, p]) (by norm_num [α, p]) hα1 hm.1
  have hu_inf : smoothingUInf κ α = (2 * p - 1) / p := by
    rw [geomTwo_smoothingUInf_eq (by norm_num [p]) hp1 hα hα1]; norm_num [α, p]
  have hR : 1 < Real.sqrt ((1 : ℝ) / (2 - p) + 1) := by
    have hlt : Real.sqrt 1 < Real.sqrt ((1 : ℝ) / (2 - p) + 1) :=
      Real.sqrt_lt_sqrt zero_le_one (by norm_num [p])
    rwa [Real.sqrt_one] at hlt
  obtain ⟨hu_mem, hquad⟩ := geomSpec_quad_identity (by norm_num [p] : 0 < p) hp1 hR
  have himp_val : b * (1 - u_printed 1) * smoothingCapOmega κ b α (u_printed 1) = 1 / 3 := by
    rw [geomTwo_spec_smoothingCapOmega_eq hp hp1 (Ioo_subset_Ioc_self hu_mem), mul_assoc, hquad,
      Real.sq_sqrt (by norm_num [p] : (0 : ℝ) ≤ 1 / (2 - p) + 1)]
    norm_num [b, p]
  obtain ⟨_, _, _, hmean_pr, hderiv_pr⟩ := geomTwo_spec_printed_dilation hp hp1
  have hmean_val : ∫ s, s ∂ν_printed = 1 / 3 := by rw [hmean_pr]; norm_num [p]
  have hderiv_val : derivWithin (nonnegLaplace ν_printed) (Ici 0) 0 = -1 / 3 := by
    rw [hderiv_pr]; norm_num [p]
  have hml_mean : ∫ s, s ∂(mandelbrotLaw κ μ b) = 1 :=
    integral_id_mandelbrotLaw (integrable_sq_shiftedGeomOffspringMeasure (by norm_num [p]) hp1)
      hmean.symm hb1
      (integrable_sq_betaPowerWeightMeasure (by norm_num [b, p]) (by norm_num [α, p]) hα1 hm.1)
      hm.2.2.1 hm.2.2.2
  have hne_law : ν_printed ≠ mandelbrotLaw κ μ b := fun h ↦ by
    have : (1 / 3 : ℝ) = 1 := by rw [← hmean_val, h, hml_mean]
    norm_num at this
  refine ⟨inferInstance, integrable_sq_shiftedGeomOffspringMeasure (by norm_num [p]) hp1,
    hmean, hb1, ⟨hp, hp1⟩, ⟨hα, hα1⟩, hm.2.1, betaPowerWeightMeasure_Iio_zero _ _ _,
    integrable_sq_betaPowerWeightMeasure (by norm_num [b, p]) (by norm_num [α, p]) hα1 hm.1,
    hm.2.2.1, hm.2.2.2, hμ_compl, hu_inf.symm ▸ hu_mem, himp_val, by rw [himp_val]; norm_num,
    hmean_val, by rw [hmean_val]; norm_num, hderiv_val, by rw [hderiv_val]; norm_num, hne_law⟩

end GeomTwo

end Papers.arxiv_2209_08872

end

end
