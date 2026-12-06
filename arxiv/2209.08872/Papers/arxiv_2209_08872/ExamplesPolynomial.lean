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

import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Explicit Fixed Points for Polynomial Generating Functions

This module formalizes the three polynomial-generating-function families of explicit fixed points
of the smoothing transformation on `[0, ∞)` with beta-power weights `betaPowerWeightMeasure b α γ`:

1. **Constant offspring** `φ(x) = x ^ (n + 1)` (`n ≥ 1`, `α = 1`, `b = n + 1`, `γ = 1 - 1 / n`),
   whose unique unit-mean fixed point on `[0, ∞)` is `Γ((n + 1) / n, (n + 1) / n)`.
2. **Binary `{0, 2}` offspring** `φ(x) = 1 - ρ + ρ x ^ 2` (`0 < ρ ≤ 1`, `1 / (2 ρ) < α ≤ 1`,
   `b = 2 ρ`, `γ = 1 - 1 / (2 α ρ - 1)`), whose unique unit-mean fixed point on `[0, ∞)` is an
   explicit affine-exponential mixture with an atom at `0`.
3. **Two-point `{1, n + 1}` offspring** `φ(x) = (1 - ρ) x + ρ x ^ (n + 1)` (`n ≥ 1`, `0 < ρ ≤ 1`,
   `α = 1`, `b = ρ n + 1`, `γ = (ρ n - 1) / (ρ n)`), whose unique unit-mean fixed point on
   `[0, ∞)` is the `(1 - ρ, ρ)` barycenter of `Γ(1 / n, (ρ n + 1) / n)` and
   `Γ((n + 1) / n, (ρ n + 1) / n)`.

## Main declarations

All public declarations live in namespace `Papers.arxiv_2209_08872`:

* **Constant offspring (`φ(x) = x ^ (n + 1)`, `α = 1`)**: `constOffspring_pgf`,
  `constOffspring_integral_natCast`, `constOffspring_smoothingZeroAtom`,
  `constOffspring_smoothingUInf`, `constOffspring_one_sub_mul_smoothingCapOmega`,
  `constOffspring_gammaPDFReal`, `constOffspring_gammaMeasure_eq_mandelbrotLaw`,
  `constOffspring_smoothingTransform_gammaMeasure`, `constOffspring_integral_id_gammaMeasure`,
  `constOffspring_smoothingAuxU`, `constOffspring_nonnegLaplace`,
  `constOffspring_eq_gammaMeasure_of_fixedPoint`.
* **Binary `{0, 2}` offspring (`φ(x) = 1 - ρ + ρ x ^ 2`, `1 / (2 ρ) < α ≤ 1`)**:
  `zeroTwoOffspring_pgf`, `zeroTwoOffspring_integral_natCast`,
  `zeroTwoOffspring_smoothingZeroAtom`, `zeroTwoOffspring_smoothingZeroAtom_eq_div`,
  `zeroTwoOffspring_smoothingUInf`, `zeroTwoOffspring_smoothingOmega`,
  `zeroTwoOffspring_smoothingCapOmega`,
  `zeroTwoOffspring_smoothingCapOmega_printed_counterexample`,
  `zeroTwoOffspringLaw`, `zeroTwoOffspring_density_eq`,
  `zeroTwoOffspring_isProbabilityMeasure`, `zeroTwoOffspring_nonnegLaplace`,
  `zeroTwoOffspring_eq_mandelbrotLaw`, `zeroTwoOffspring_smoothingTransform`,
  `zeroTwoOffspring_integral_id`, `zeroTwoOffspring_smoothingAuxU`,
  `zeroTwoOffspring_eq_of_fixedPoint`.
* **Two-point `{1, n + 1}` offspring (`φ(x) = (1 - ρ) x + ρ x ^ (n + 1)`, `α = 1`)**:
  `oneSuccOffspring_gamma_eq`, `oneSuccOffspring_pgf`,
  `oneSuccOffspring_integral_natCast`, `oneSuccOffspring_one_lt_integral_natCast`,
  `oneSuccOffspring_smoothingZeroAtom`, `oneSuccOffspring_smoothingUInf`,
  `oneSuccOffspring_one_sub_mul_smoothingCapOmega`,
  `oneSuccOffspring_one_sub_mul_smoothingCapOmega_eq_div`,
  `oneSuccOffspringLaw`, `oneSuccOffspring_isProbabilityMeasure`,
  `oneSuccOffspring_nonnegLaplace`, `oneSuccOffspring_eq_mandelbrotLaw`,
  `oneSuccOffspring_smoothingTransform`, `oneSuccOffspring_integral_id`,
  `oneSuccOffspring_smoothingAuxU`, `oneSuccOffspring_eq_of_fixedPoint`.

## Source correspondence

* `main.tex`, lines 230–250: `constOffspring_pgf`,
  `constOffspring_integral_natCast`, `constOffspring_smoothingZeroAtom`,
  `constOffspring_smoothingUInf`, `constOffspring_one_sub_mul_smoothingCapOmega`,
  `constOffspring_gammaPDFReal`, `constOffspring_gammaMeasure_eq_mandelbrotLaw`,
  `constOffspring_smoothingTransform_gammaMeasure`, `constOffspring_integral_id_gammaMeasure`,
  `constOffspring_smoothingAuxU`, `constOffspring_nonnegLaplace`,
  `constOffspring_eq_gammaMeasure_of_fixedPoint`.
* `main.tex`, lines 253–269: `zeroTwoOffspring_pgf`,
  `zeroTwoOffspring_integral_natCast`, `zeroTwoOffspring_smoothingZeroAtom`,
  `zeroTwoOffspring_smoothingZeroAtom_eq_div`, `zeroTwoOffspring_smoothingUInf`,
  `zeroTwoOffspring_smoothingOmega`, `zeroTwoOffspring_smoothingCapOmega`,
  `zeroTwoOffspring_smoothingCapOmega_printed_counterexample`, `zeroTwoOffspringLaw`,
  `zeroTwoOffspring_density_eq`, `zeroTwoOffspring_isProbabilityMeasure`,
  `zeroTwoOffspring_nonnegLaplace`, `zeroTwoOffspring_eq_mandelbrotLaw`,
  `zeroTwoOffspring_smoothingTransform`, `zeroTwoOffspring_integral_id`,
  `zeroTwoOffspring_smoothingAuxU`, `zeroTwoOffspring_eq_of_fixedPoint`.
* `main.tex`, lines 271–283: `oneSuccOffspring_gamma_eq`,
  `oneSuccOffspring_pgf`, `oneSuccOffspring_integral_natCast`,
  `oneSuccOffspring_one_lt_integral_natCast`, `oneSuccOffspring_smoothingZeroAtom`,
  `oneSuccOffspring_smoothingUInf`, `oneSuccOffspring_one_sub_mul_smoothingCapOmega`,
  `oneSuccOffspring_one_sub_mul_smoothingCapOmega_eq_div`, `oneSuccOffspringLaw`,
  `oneSuccOffspring_isProbabilityMeasure`, `oneSuccOffspring_nonnegLaplace`,
  `oneSuccOffspring_eq_mandelbrotLaw`, `oneSuccOffspring_smoothingTransform`,
  `oneSuccOffspring_integral_id`, `oneSuccOffspring_smoothingAuxU`,
  `oneSuccOffspring_eq_of_fixedPoint`.

## Formalization notes

* `main.tex`, line 258 (`arXiv:2209.08872v1`): for
  `φ(x) = 1 - ρ + ρ x ^ 2`, the displayed formula `Ω(x) = (2 α ρ - 1) / (α ρ x + α - 1)` omits
  the factor `ρ` in the constant term `α ρ - 1` of the denominator (whereas `ω(x)` on line 256 and
  the resulting `u(t)`, `g(t)`, and `ν` on lines 259–267 correspond to the denominator
  `α ρ x + α ρ - 1`). Theorem `zeroTwoOffspring_smoothingCapOmega` proves the repaired identity
  `Ω(x) = (2 α ρ - 1) / (α ρ x + α ρ - 1)` on `((1 - α ρ) / (α ρ), 1]`, and
  `zeroTwoOffspring_smoothingCapOmega_printed_counterexample` verifies at `ρ = 3 / 4`, `α = 1`
  under all standing and local assumptions that the printed expression disagrees with `Ω(x)` both
  at `x = 1` (`1` versus `2 / 3`) and at the interior point `x = 1 / 2` (`4` versus `4 / 3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08872

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Interval

/-! ### Shared private helpers for beta-power Mandelbrot verification -/

private def betaPowerRecipeConclusion (κ : Measure ℕ) (μ : Measure ℝ) (b : ℝ)
    (u_cand : ℝ → ℝ) (ν_cand : Measure ℝ) : Prop :=
  ν_cand = mandelbrotLaw κ μ b ∧ smoothingTransform κ μ b ν_cand = ν_cand ∧
    Integrable id ν_cand ∧ ∫ s, s ∂ν_cand = 1 ∧
    (∀ t ≥ 0, smoothingAuxU μ b ν_cand t = u_cand t) ∧
    ∀ (ν' : Measure ℝ) [IsProbabilityMeasure ν'],
      ν' (Iio 0) = 0 → Integrable id ν' → ∫ y, y ∂ν' = 1 →
      smoothingTransform κ μ b ν' = ν' → ν' = ν_cand

private lemma betaPower_mandelbrot_recipe {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) κ) {b α γ : ℝ}
    (hb_eq : b = ∫ k : ℕ, (k : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1)
    (hγ : γ = 1 - 1 / (α * b - 1))
    (u_cand : ℝ → ℝ) (ν_cand : Measure ℝ) [IsProbabilityMeasure ν_cand]
    (hν_cand : ν_cand (Iio 0) = 0) (hu0 : u_cand 0 = 1)
    (hu_imp : ∀ t > 0, u_cand t ∈ Ioo (smoothingUInf κ α) 1 ∧
      b * (1 - u_cand t) * smoothingCapOmega κ b α (u_cand t) = t)
    (hlap : ∀ t ≥ 0, nonnegLaplace ν_cand t = TauCeti.Probability.pgf id κ (u_cand t)) :
    betaPowerRecipeConclusion κ (betaPowerWeightMeasure b α γ) b u_cand ν_cand := by
  let μ := betaPowerWeightMeasure b α γ
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hα0 : 0 < α := (div_pos one_pos hb0).trans hαb
  obtain ⟨hγ_lt, hμ_prob, hW1, hW2⟩ := betaPowerWeightMeasure_moments_of_gamma_eq hb1 hαb hα1 hγ
  have hW2_int := integrable_sq_betaPowerWeightMeasure hb0 hα0 hα1 hγ_lt
  have hμ_supp := betaPowerWeightMeasure_Iio_zero b α γ
  have hν_ref_Iio := mandelbrotLaw_Iio_zero hN2 hb_eq hb1 hμ_supp hW2_int hW1 hW2
  have hint_ref := integrable_id_mandelbrotLaw hN2 hb_eq hb1 hW2_int hW1 hW2
  have hmean_ref := integral_id_mandelbrotLaw hN2 hb_eq hb1 hW2_int hW1 hW2
  have hfix_ref := smoothingTransform_mandelbrotLaw hN2 hb_eq hb1 hW2_int hW1 hW2
  obtain ⟨hu_eq, hν_eq, hfix_cand⟩ := eq_of_betaPower_laplace_recipe hN2 hb_eq hb1 hαb hα1 hγ
    hν_ref_Iio hint_ref hmean_ref hfix_ref u_cand ν_cand hν_cand hu0 hu_imp hlap
  have hint_cand : Integrable id ν_cand := hν_eq.symm ▸ hint_ref
  have hmean_cand : ∫ s, s ∂ν_cand = 1 := by rw [hν_eq]; exact hmean_ref
  refine ⟨hν_eq, hfix_cand, hint_cand, hmean_cand, fun t ht ↦ by rw [hν_eq]; exact hu_eq t ht,
    fun ν' _ hν' hint' hmean' hfix' ↦ unique_unitMean_smoothingFixedPoint_betaPower hN2 hb_eq
      hb1 hαb hα1 hγ hν' hν_cand hint' hint_cand hmean' hmean_cand hfix' hfix_cand⟩

private lemma one_sub_mul_geom_sum (n : ℕ) (x : ℝ) :
    (1 - x) * ∑ k ∈ Finset.range n, x ^ k = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma rpow_inv_nat_pow_succ {n : ℕ} (hn : 1 ≤ n) {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    ((1 + (n : ℝ) * t / b) ^ (-(1 / (n : ℝ)))) ^ (n + 1) =
      (1 + (n : ℝ) * t / b) ^ (-(((n : ℝ) + 1) / (n : ℝ))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul (by positivity), Nat.cast_add, Nat.cast_one]
  congr 1; field_simp [hn0.ne']

private lemma rpow_inv_nat_implicit_aux {n : ℕ} (hn : 1 ≤ n) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    let u := (1 + (n : ℝ) * t / b) ^ (-(1 / (n : ℝ)))
    u ∈ Ioo (0 : ℝ) 1 ∧ b * ((1 - u ^ n) / ((n : ℝ) * u ^ n)) = t := by
  intro u
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let A : ℝ := 1 + (n : ℝ) * t / b
  have hA1 : 1 < A := by dsimp [A]; linarith [div_pos (mul_pos hn0 ht) hb]
  have hA0 : 0 < A := zero_lt_one.trans hA1
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hA0 _
  have hu_lt1 : u < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hA1 (neg_neg_of_pos (div_pos one_pos hn0))
  have hun : u ^ n = A⁻¹ := by
    dsimp [u]
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hA0.le,
      show -(1 / (n : ℝ)) * (n : ℝ) = -1 by field_simp [hn0.ne'], Real.rpow_neg_one]
  refine ⟨⟨hu_pos, hu_lt1⟩, ?_⟩
  have hA_sub : A - 1 = (n : ℝ) * t / b := by dsimp [A]; ring
  calc b * ((1 - u ^ n) / ((n : ℝ) * u ^ n))
      = b * ((1 - A⁻¹) / ((n : ℝ) * A⁻¹)) := by rw [hun]
    _ = b * ((A - 1) / (n : ℝ)) := by field_simp [hA0.ne', hn0.ne']
    _ = t := by rw [hA_sub]; field_simp [hb.ne', hn0.ne']

/-! ### 1. Constant offspring `φ(x) = x ^ (n + 1)` with `α = 1` -/

section ConstOffspring

/-- The probability-generating function of the constant offspring law `δ_{n + 1}` is
`x ↦ x ^ (n + 1)`. -/
theorem constOffspring_pgf (n : ℕ) (x : ℝ) :
    TauCeti.Probability.pgf id (Measure.dirac (n + 1)) x = x ^ (n + 1) :=
  pgf_dirac (n + 1) x

/-- The expectation of the constant offspring law `δ_{n + 1}` is `(n : ℝ) + 1`. -/
theorem constOffspring_integral_natCast (n : ℕ) :
    ∫ k : ℕ, (k : ℝ) ∂(Measure.dirac (n + 1)) = (n : ℝ) + 1 := by simp

/-- For `n ≥ 1` and `α = 1`, the canonical zero-atom fixed point of `δ_{n + 1}` is `0`. -/
theorem constOffspring_smoothingZeroAtom {n : ℕ} (hn : 1 ≤ n) :
    smoothingZeroAtom (Measure.dirac (n + 1)) 1 = 0 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hN1 : Integrable (fun k : ℕ ↦ (k : ℝ)) (Measure.dirac (n + 1)) := integrable_dirac (by simp)
  have hαb : 1 < (1 : ℝ) * ∫ k : ℕ, (k : ℝ) ∂(Measure.dirac (n + 1)) := by
    rw [constOffspring_integral_natCast]; linarith
  refine (eq_smoothingZeroAtom_of_mem_Ico hN1 ⟨zero_le_one, le_rfl⟩ hαb
    ⟨le_rfl, zero_lt_one⟩ ?_).symm
  rw [constOffspring_pgf]; ring_nf

/-- For `n ≥ 1` and `α = 1`, `smoothingUInf (Measure.dirac (n + 1)) 1` vanishes. -/
theorem constOffspring_smoothingUInf {n : ℕ} (hn : 1 ≤ n) :
    smoothingUInf (Measure.dirac (n + 1)) 1 = 0 := by
  rw [smoothingUInf_def, constOffspring_smoothingZeroAtom hn]; ring

private lemma constOffspring_smoothingCapOmega_eq_sum {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioc 0 1) :
    smoothingCapOmega (Measure.dirac (n + 1)) ((n : ℝ) + 1) 1 x =
      (∑ k ∈ Finset.range n, x ^ k) / ((n : ℝ) * x ^ n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · simp [hn0.ne']
  · let F : ℝ → ℝ := fun τ ↦ Real.log ((∑ k ∈ Finset.range n, τ ^ k) / ((n : ℝ) * τ ^ n))
    have hsum_pos : ∀ {τ : ℝ}, 0 ≤ τ → 0 < ∑ k ∈ Finset.range n, τ ^ k := fun {τ} hτ ↦ by
      have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hge : (1 : ℝ) ≤ ∑ k ∈ Finset.range n, τ ^ k := by
        simpa using Finset.single_le_sum (f := fun k : ℕ ↦ τ ^ k) (fun k _ ↦ pow_nonneg hτ k) h0
      linarith
    have hF_cont : ContinuousOn F (Icc x 1) := by
      refine ContinuousOn.log ?_ fun τ hτ ↦ (div_pos (hsum_pos (hx.1.trans_le hτ.1).le)
        (mul_pos hn0 (pow_pos (hx.1.trans_le hτ.1) n))).ne'
      exact (Continuous.continuousOn (by fun_prop)).div
        (Continuous.continuousOn (by fun_prop)) fun τ hτ ↦
          mul_ne_zero hn0.ne' (pow_ne_zero n (hx.1.trans_le hτ.1).ne')
    have hF_eq_Ioo : ∀ y ∈ Ioo (0 : ℝ) 1,
        F y = Real.log (1 - y ^ n) - Real.log (n : ℝ) -
          (n : ℝ) * Real.log y - Real.log (1 - y) := by
      intro y hy
      have h1yn : 0 < 1 - y ^ n := sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))
      have h1y : 0 < 1 - y := sub_pos.mpr hy.2
      have hyn : 0 < y ^ n := pow_pos hy.1 n
      have hgeom : ∑ k ∈ Finset.range n, y ^ k = (1 - y ^ n) / (1 - y) := by
        rw [eq_div_iff h1y.ne', mul_comm, one_sub_mul_geom_sum]
      dsimp [F]
      rw [hgeom, div_div, Real.log_div h1yn.ne' (mul_pos h1y (mul_pos hn0 hyn)).ne',
        Real.log_mul h1y.ne' (mul_pos hn0 hyn).ne', Real.log_mul hn0.ne' hyn.ne', Real.log_pow]
      ring
    have hF_deriv : ∀ τ ∈ Ioo x 1,
        HasDerivAt F (smoothingOmega (Measure.dirac (n + 1)) ((n : ℝ) + 1) 1 τ) τ := by
      intro τ hτ
      have hτ0 : 0 < τ := hx.1.trans hτ.1
      have h1τn : 1 - τ ^ n ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hτ0.le hτ.2 (by omega))).ne'
      have h1τ : 1 - τ ≠ 0 := (sub_pos.mpr hτ.2).ne'
      have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y ^ n))
          (-(n : ℝ) * τ ^ (n - 1) / (1 - τ ^ n)) τ := by
        have hp : HasDerivAt (fun y : ℝ ↦ 1 - y ^ n) (-(n : ℝ) * τ ^ (n - 1)) τ := by
          simpa using (hasDerivAt_pow n τ).const_sub 1
        refine ((Real.hasDerivAt_log h1τn).comp τ hp).congr_deriv ?_; ring
      have hd2 : HasDerivAt (fun y : ℝ ↦ (n : ℝ) * Real.log y) ((n : ℝ) * τ⁻¹) τ :=
        (Real.hasDerivAt_log hτ0.ne').const_mul (n : ℝ)
      have hd3 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - τ)) τ := by
        have hp : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) τ := by
          simpa using (hasDerivAt_id τ).const_sub 1
        refine ((Real.hasDerivAt_log h1τ).comp τ hp).congr_deriv ?_; ring
      have hg := ((hd1.sub_const (Real.log (n : ℝ))).sub hd2).sub hd3
      have hcongr : F =ᶠ[𝓝 τ] fun y ↦
          Real.log (1 - y ^ n) - Real.log (n : ℝ) - (n : ℝ) * Real.log y - Real.log (1 - y) := by
        filter_upwards [Ioo_mem_nhds hτ0 hτ.2] with y hy using hF_eq_Ioo y hy
      refine (hg.congr_of_eventuallyEq hcongr).congr_deriv ?_
      rw [smoothingOmega_of_ne_one _ _ _ hτ.2.ne, constOffspring_pgf]
      have hpow_pred : τ * τ ^ (n - 1) = τ ^ n := by
        rcases n with _ | m; · omega
        · simp [pow_succ']
      rw [show (1 : ℝ) * τ ^ (n + 1) - τ + 1 - 1 = -τ * (1 - τ ^ n) by rw [pow_succ']; ring]
      field_simp [hτ0.ne', h1τn, h1τ]
      linear_combination -(n : ℝ) * (1 - τ) * hpow_pred
    have hN2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (Measure.dirac (n + 1)) :=
      integrable_dirac (by simp)
    have hb1 : 1 < (n : ℝ) + 1 := by linarith
    have hαb : 1 / ((n : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; exact hb1
    have hx_Ioc : x ∈ Ioc (smoothingUInf (Measure.dirac (n + 1)) 1) 1 := by
      rwa [constOffspring_smoothingUInf hn]
    have hint := (intervalIntegrable_smoothingOmega hN2
      (constOffspring_integral_natCast n).symm hb1 hαb le_rfl hx_Ioc).symm
    have hint_val :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx_lt.le hF_cont hF_deriv hint
    have hF1 : F 1 = 0 := by simp [F, hn0.ne']
    rw [smoothingCapOmega_def, intervalIntegral.integral_symm, hint_val, hF1, zero_sub, neg_neg]
    exact Real.exp_log (div_pos (hsum_pos hx.1.le) (mul_pos hn0 (pow_pos hx.1 n)))

/-- For constant offspring `δ_{n + 1}` (`n ≥ 1`) with `α = 1` and `x ∈ (0, 1]`,
`(1 - x) * Ω(x) = (1 - x ^ n) / (n * x ^ n)`. -/
theorem constOffspring_one_sub_mul_smoothingCapOmega {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioc 0 1) :
    (1 - x) * smoothingCapOmega (Measure.dirac (n + 1)) ((n : ℝ) + 1) 1 x =
      (1 - x ^ n) / ((n : ℝ) * x ^ n) := by
  rw [constOffspring_smoothingCapOmega_eq_sum hn hx, mul_div_assoc', one_sub_mul_geom_sum]

/-- Explicit real density on `(0, ∞)` of `Γ((n + 1) / n, (n + 1) / n)` for `n ≥ 1`. -/
theorem constOffspring_gammaPDFReal {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    gammaPDFReal (((n : ℝ) + 1) / (n : ℝ)) (((n : ℝ) + 1) / (n : ℝ)) s =
      (Real.Gamma (((n : ℝ) + 1) / (n : ℝ)))⁻¹ *
        (((n : ℝ) + 1) / (n : ℝ)) ^ (((n : ℝ) + 1) / (n : ℝ)) *
        s ^ (1 / (n : ℝ)) * Real.exp (-(((n : ℝ) + 1) * s / (n : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).ne'
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hs.le,
    show ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) by field_simp [hn0]; ring,
    show -((((n : ℝ) + 1) / (n : ℝ)) * s) = -(((n : ℝ) + 1) * s / (n : ℝ)) by ring]
  ring

private lemma constOffspring_recipe_bundle {n : ℕ} (hn : 1 ≤ n) :
    betaPowerRecipeConclusion (Measure.dirac (n + 1))
      (betaPowerWeightMeasure ((n : ℝ) + 1) 1 (1 - 1 / (n : ℝ))) ((n : ℝ) + 1)
      (fun t : ℝ ↦ (1 + (n : ℝ) * t / ((n : ℝ) + 1)) ^ (-(1 / (n : ℝ))))
      (gammaMeasure (((n : ℝ) + 1) / (n : ℝ)) (((n : ℝ) + 1) / (n : ℝ))) := by
  let b := (n : ℝ) + 1
  let a := ((n : ℝ) + 1) / (n : ℝ)
  let u := fun t : ℝ ↦ (1 + (n : ℝ) * t / ((n : ℝ) + 1)) ^ (-(1 / (n : ℝ)))
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hb1 : 1 < b := by dsimp [b]; linarith
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have ha : 0 < a := by dsimp [a]; positivity
  have : IsProbabilityMeasure (gammaMeasure a a) := isProbabilityMeasure_gammaMeasure ha ha
  have hN2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (Measure.dirac (n + 1)) :=
    integrable_dirac (by simp)
  have hαb : 1 / b < 1 := by rw [div_lt_one hb0]; exact hb1
  have hγ : 1 - 1 / (n : ℝ) = 1 - 1 / (1 * b - 1) := by dsimp [b]; ring
  refine betaPower_mandelbrot_recipe hN2 (constOffspring_integral_natCast n).symm hb1 hαb le_rfl
    hγ u (gammaMeasure a a) (gammaMeasure_Iio_zero a a) (by simp [u]) (fun t ht ↦ ?_)
    (fun t ht ↦ ?_)
  · obtain ⟨hu_Ioo, himp⟩ := rpow_inv_nat_implicit_aux hn hb0 ht
    rw [constOffspring_smoothingUInf hn]
    exact ⟨hu_Ioo, by rw [mul_assoc, constOffspring_one_sub_mul_smoothingCapOmega hn
      (Ioo_subset_Ioc_self hu_Ioo)]; exact himp⟩
  · rw [nonnegLaplace_def, integral_exp_neg_mul_gammaMeasure ha ha ht, constOffspring_pgf,
      rpow_inv_nat_pow_succ hn hb0 ht]
    congr 1; dsimp [a, b]; field_simp

/-- For constant offspring `δ_{n + 1}` (`n ≥ 1`) and beta-power weight parameter `α = 1`,
`γ = 1 - 1 / n`, the Mandelbrot cascade limit law equals `Γ((n + 1) / n, (n + 1) / n)`. -/
theorem constOffspring_gammaMeasure_eq_mandelbrotLaw {n : ℕ} (hn : 1 ≤ n) :
    gammaMeasure (((n : ℝ) + 1) / (n : ℝ)) (((n : ℝ) + 1) / (n : ℝ)) =
      mandelbrotLaw (Measure.dirac (n + 1))
        (betaPowerWeightMeasure ((n : ℝ) + 1) 1 (1 - 1 / (n : ℝ))) ((n : ℝ) + 1) :=
  (constOffspring_recipe_bundle hn).1

/-- For `n ≥ 1`, `Γ((n + 1) / n, (n + 1) / n)` is a fixed point of the smoothing transformation
with offspring law `δ_{n + 1}` and beta-power weight measure at `α = 1`, `γ = 1 - 1 / n`. -/
theorem constOffspring_smoothingTransform_gammaMeasure {n : ℕ} (hn : 1 ≤ n) :
    smoothingTransform (Measure.dirac (n + 1))
      (betaPowerWeightMeasure ((n : ℝ) + 1) 1 (1 - 1 / (n : ℝ))) ((n : ℝ) + 1)
      (gammaMeasure (((n : ℝ) + 1) / (n : ℝ)) (((n : ℝ) + 1) / (n : ℝ))) =
      gammaMeasure (((n : ℝ) + 1) / (n : ℝ)) (((n : ℝ) + 1) / (n : ℝ)) :=
  (constOffspring_recipe_bundle hn).2.1

/-- For `n ≥ 1`, `Γ((n + 1) / n, (n + 1) / n)` has unit expectation. -/
theorem constOffspring_integral_id_gammaMeasure {n : ℕ} (hn : 1 ≤ n) :
    ∫ s, s ∂(gammaMeasure (((n : ℝ) + 1) / (n : ℝ)) (((n : ℝ) + 1) / (n : ℝ))) = 1 :=
  (constOffspring_recipe_bundle hn).2.2.2.1

/-- Explicit formula `(1 + n * t / (n + 1)) ^ (-(1 / n))` for `smoothingAuxU` of
`Γ((n + 1) / n, (n + 1) / n)` when `n ≥ 1` and `t ≥ 0`. -/
theorem constOffspring_smoothingAuxU {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    smoothingAuxU (betaPowerWeightMeasure ((n : ℝ) + 1) 1 (1 - 1 / (n : ℝ))) ((n : ℝ) + 1)
      (gammaMeasure (((n : ℝ) + 1) / (n : ℝ)) (((n : ℝ) + 1) / (n : ℝ))) t =
      (1 + (n : ℝ) * t / ((n : ℝ) + 1)) ^ (-(1 / (n : ℝ))) :=
  (constOffspring_recipe_bundle hn).2.2.2.2.1 t ht

/-- Explicit Laplace transform `(1 + n * t / (n + 1)) ^ (-((n + 1) / n))` of
`Γ((n + 1) / n, (n + 1) / n)` for `n ≥ 1` and `t ≥ 0`. -/
theorem constOffspring_nonnegLaplace {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    nonnegLaplace (gammaMeasure (((n : ℝ) + 1) / (n : ℝ)) (((n : ℝ) + 1) / (n : ℝ))) t =
      (1 + (n : ℝ) * t / ((n : ℝ) + 1)) ^ (-(((n : ℝ) + 1) / (n : ℝ))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have ha : 0 < ((n : ℝ) + 1) / (n : ℝ) := by positivity
  rw [nonnegLaplace_def, integral_exp_neg_mul_gammaMeasure ha ha ht]
  congr 1; field_simp [hn0.ne', (show (0 : ℝ) < (n : ℝ) + 1 by positivity).ne']

/-- Uniqueness of `Γ((n + 1) / n, (n + 1) / n)` among probability measures on `[0, ∞)` of unit
mean fixed by the constant-offspring beta-power smoothing transformation (`n ≥ 1`, `α = 1`). -/
theorem constOffspring_eq_gammaMeasure_of_fixedPoint {n : ℕ} (hn : 1 ≤ n)
    {ν' : Measure ℝ} [IsProbabilityMeasure ν'] (hν' : ν' (Iio 0) = 0)
    (hint' : Integrable id ν') (hmean' : ∫ y, y ∂ν' = 1)
    (hfix' : smoothingTransform (Measure.dirac (n + 1))
      (betaPowerWeightMeasure ((n : ℝ) + 1) 1 (1 - 1 / (n : ℝ))) ((n : ℝ) + 1) ν' = ν') :
    ν' = gammaMeasure (((n : ℝ) + 1) / (n : ℝ)) (((n : ℝ) + 1) / (n : ℝ)) :=
  (constOffspring_recipe_bundle hn).2.2.2.2.2 ν' hν' hint' hmean' hfix'

end ConstOffspring

/-! ### 2. Binary `{0, 2}` offspring `φ(x) = 1 - ρ + ρ x ^ 2` -/

section ZeroTwoOffspring

private lemma zeroTwoOffspring_params {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαb : 1 / (2 * ρ) < α) (hα1 : α ≤ 1) :
    0 < α ∧ 1 < 2 * ρ ∧ 0 < 2 * α * ρ - 1 ∧ 0 ≤ 1 - α * ρ ∧
      0 ≤ α ^ 2 * ρ - 2 * α * ρ + 1 := by
  have hb0 : 0 < 2 * ρ := by positivity
  have hα0 : 0 < α := (div_pos one_pos hb0).trans hαb
  have h2αρ : 1 < 2 * α * ρ := by linarith [(div_lt_iff₀ hb0).mp hαb]
  have hnum : 0 ≤ α ^ 2 * ρ - 2 * α * ρ + 1 := by
    rw [show α ^ 2 * ρ - 2 * α * ρ + 1 = ρ * (α - 1) ^ 2 + (1 - ρ) by ring]
    nlinarith [sq_nonneg (α - 1), hρ0, hρ1]
  exact ⟨hα0, by nlinarith, sub_pos.mpr h2αρ, by nlinarith, hnum⟩

/-- For `0 < ρ ≤ 1`, the probability-generating function of `twoPointOffspringMeasure 0 2 ρ` is
`x ↦ 1 - ρ + ρ * x ^ 2`. -/
theorem zeroTwoOffspring_pgf {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (x : ℝ) :
    TauCeti.Probability.pgf id (twoPointOffspringMeasure 0 2 ρ) x = 1 - ρ + ρ * x ^ 2 := by
  rw [pgf_twoPointOffspringMeasure hρ0.le hρ1]; ring

/-- For `0 < ρ ≤ 1`, the expectation of `twoPointOffspringMeasure 0 2 ρ` is `2 * ρ`. -/
theorem zeroTwoOffspring_integral_natCast {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∫ n : ℕ, (n : ℝ) ∂(twoPointOffspringMeasure 0 2 ρ) = 2 * ρ := by
  rw [integral_natCast_twoPointOffspringMeasure hρ0.le hρ1]; norm_num; ring

/-- Zero-atom mass `β = 1 - (2 * α * ρ - 1) / (ρ * α ^ 2)` for binary `{0, 2}` offspring with
`0 < ρ ≤ 1` and `1 / (2 * ρ) < α ≤ 1`. -/
theorem zeroTwoOffspring_smoothingZeroAtom {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαb : 1 / (2 * ρ) < α) (hα1 : α ≤ 1) :
    smoothingZeroAtom (twoPointOffspringMeasure 0 2 ρ) α =
      1 - (2 * α * ρ - 1) / (ρ * α ^ 2) := by
  obtain ⟨hα0, _, hab1, _, hnum⟩ := zeroTwoOffspring_params hρ0 hρ1 hαb hα1
  have : IsProbabilityMeasure (twoPointOffspringMeasure 0 2 ρ) :=
    isProbabilityMeasure_twoPointOffspringMeasure hρ0.le hρ1
  have hN1 := integrable_natCast_twoPointOffspringMeasure 0 2 ρ
  have hαb' : 1 < α * ∫ n : ℕ, (n : ℝ) ∂(twoPointOffspringMeasure 0 2 ρ) := by
    rw [zeroTwoOffspring_integral_natCast hρ0 hρ1]; linarith
  let β : ℝ := 1 - (2 * α * ρ - 1) / (ρ * α ^ 2)
  have hβ_eq : β = (α ^ 2 * ρ - 2 * α * ρ + 1) / (ρ * α ^ 2) := by
    dsimp [β]; field_simp [hρ0.ne', hα0.ne']; ring
  have hβ_Ico : β ∈ Ico (0 : ℝ) 1 := ⟨by rw [hβ_eq]; exact div_nonneg hnum (by positivity),
    by dsimp [β]; linarith [div_pos hab1 (by positivity : 0 < ρ * α ^ 2)]⟩
  refine (eq_smoothingZeroAtom_of_mem_Ico hN1 ⟨hα0.le, hα1⟩ hαb' hβ_Ico ?_).symm
  rw [zeroTwoOffspring_pgf hρ0 hρ1, hβ_eq]; field_simp [hρ0.ne', hα0.ne']; ring

/-- Rational single-fraction form `(α ^ 2 * ρ - 2 * α * ρ + 1) / (ρ * α ^ 2)` of
`smoothingZeroAtom (twoPointOffspringMeasure 0 2 ρ) α`. -/
theorem zeroTwoOffspring_smoothingZeroAtom_eq_div {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαb : 1 / (2 * ρ) < α) (hα1 : α ≤ 1) :
    smoothingZeroAtom (twoPointOffspringMeasure 0 2 ρ) α =
      (α ^ 2 * ρ - 2 * α * ρ + 1) / (ρ * α ^ 2) := by
  obtain ⟨hα0, _, _, _, _⟩ := zeroTwoOffspring_params hρ0 hρ1 hαb hα1
  rw [zeroTwoOffspring_smoothingZeroAtom hρ0 hρ1 hαb hα1]; field_simp [hρ0.ne', hα0.ne']; ring

/-- Asymptotic auxiliary limit `smoothingUInf (twoPointOffspringMeasure 0 2 ρ) α =
(1 - α * ρ) / (α * ρ)` for `0 < ρ ≤ 1` and `1 / (2 * ρ) < α ≤ 1`. -/
theorem zeroTwoOffspring_smoothingUInf {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαb : 1 / (2 * ρ) < α) (hα1 : α ≤ 1) :
    smoothingUInf (twoPointOffspringMeasure 0 2 ρ) α = (1 - α * ρ) / (α * ρ) := by
  obtain ⟨hα0, _, _, _, _⟩ := zeroTwoOffspring_params hρ0 hρ1 hαb hα1
  rw [smoothingUInf_def, zeroTwoOffspring_smoothingZeroAtom_eq_div hρ0 hρ1 hαb hα1]
  field_simp [hρ0.ne', hα0.ne']; ring

/-- Explicit formula `ω(x) = -(α * ρ) / (α * ρ * x + α * ρ - 1)` for `smoothingOmega` of
`twoPointOffspringMeasure 0 2 ρ` on `((1 - α * ρ) / (α * ρ), 1]`. -/
theorem zeroTwoOffspring_smoothingOmega {ρ α x : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαb : 1 / (2 * ρ) < α) (hα1 : α ≤ 1)
    (hx : x ∈ Ioc ((1 - α * ρ) / (α * ρ)) 1) :
    smoothingOmega (twoPointOffspringMeasure 0 2 ρ) (2 * ρ) α x =
      -(α * ρ) / (α * ρ * x + α * ρ - 1) := by
  obtain ⟨hα0, _, hab1, _, _⟩ := zeroTwoOffspring_params hρ0 hρ1 hαb hα1
  have hden_pos : 0 < α * ρ * x + α * ρ - 1 := by
    linarith [(div_lt_iff₀ (mul_pos hα0 hρ0)).mp hx.1]
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · rw [smoothingOmega_one, integral_mul_sub_one_twoPointOffspringMeasure hρ0.le hρ1,
      show α * ρ * 1 + α * ρ - 1 = 2 * α * ρ - 1 by ring]
    norm_num; field_simp [hab1.ne']
  · rw [smoothingOmega_of_ne_one _ _ _ hx_lt.ne, zeroTwoOffspring_pgf hρ0 hρ1,
      show α * (1 - ρ + ρ * x ^ 2) - x + 1 - α = -(1 - x) * (α * ρ * x + α * ρ - 1) by ring]
    set Y := 1 - x
    set E := α * ρ * x + α * ρ - 1
    have h1x : 0 < Y := sub_pos.mpr hx_lt
    field_simp; dsimp [Y, E]; ring

/-- Repaired explicit formula `Ω(x) = (2 * α * ρ - 1) / (α * ρ * x + α * ρ - 1)` for
`smoothingCapOmega` of `twoPointOffspringMeasure 0 2 ρ` on `((1 - α * ρ) / (α * ρ), 1]`. -/
theorem zeroTwoOffspring_smoothingCapOmega {ρ α x : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαb : 1 / (2 * ρ) < α) (hα1 : α ≤ 1)
    (hx : x ∈ Ioc ((1 - α * ρ) / (α * ρ)) 1) :
    smoothingCapOmega (twoPointOffspringMeasure 0 2 ρ) (2 * ρ) α x =
      (2 * α * ρ - 1) / (α * ρ * x + α * ρ - 1) := by
  obtain ⟨hα0, _, hab1, _, _⟩ := zeroTwoOffspring_params hρ0 hρ1 hαb hα1
  have hden_pos_of : ∀ {τ : ℝ}, (1 - α * ρ) / (α * ρ) < τ → 0 < α * ρ * τ + α * ρ - 1 :=
    fun hτ ↦ by linarith [(div_lt_iff₀ (mul_pos hα0 hρ0)).mp hτ]
  let F : ℝ → ℝ := fun τ ↦ -Real.log (α * ρ * τ + α * ρ - 1)
  have hsub_Ioc : ∀ τ ∈ [[(1 : ℝ), x]], τ ∈ Ioc ((1 - α * ρ) / (α * ρ)) 1 := fun τ hτ ↦ by
    rw [uIcc_of_ge hx.2] at hτ; exact ⟨hx.1.trans_le hτ.1, hτ.2⟩
  have hd : ∀ τ ∈ [[(1 : ℝ), x]],
      HasDerivAt F (smoothingOmega (twoPointOffspringMeasure 0 2 ρ) (2 * ρ) α τ) τ := by
    intro τ hτ
    have hτ_Ioc := hsub_Ioc τ hτ
    have hpos := hden_pos_of hτ_Ioc.1
    have hlin : HasDerivAt (fun s : ℝ ↦ α * ρ * s + α * ρ - 1) (α * ρ) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (α * ρ)).add_const (α * ρ - 1)
    refine (((Real.hasDerivAt_log hpos.ne').comp τ hlin).neg).congr_deriv ?_
    rw [zeroTwoOffspring_smoothingOmega hρ0 hρ1 hαb hα1 hτ_Ioc]; ring
  have : IsProbabilityMeasure (twoPointOffspringMeasure 0 2 ρ) :=
    isProbabilityMeasure_twoPointOffspringMeasure hρ0.le hρ1
  have hint : IntervalIntegrable
      (smoothingOmega (twoPointOffspringMeasure 0 2 ρ) (2 * ρ) α) volume 1 x := by
    refine intervalIntegrable_smoothingOmega (integrable_sq_twoPointOffspringMeasure 0 2 ρ)
      (zeroTwoOffspring_integral_natCast hρ0 hρ1).symm (by nlinarith [hα0, hα1, hab1]) hαb hα1 ?_
    rwa [zeroTwoOffspring_smoothingUInf hρ0 hρ1 hαb hα1]
  rw [smoothingCapOmega_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp [F]
  have hx_pos := hden_pos_of hx.1
  rw [show α * ρ * 1 + α * ρ - 1 = 2 * α * ρ - 1 by ring, neg_sub_neg,
    ← Real.log_div hab1.ne' hx_pos.ne', Real.exp_log (div_pos hab1 hx_pos)]

/-- Concrete counterexample at `ρ = 3 / 4`, `α = 1` satisfying all standing and local hypotheses
of the binary `{0, 2}` offspring regime, showing that `smoothingCapOmega` disagrees with the
expression `(2 * α * ρ - 1) / (α * ρ * x + α - 1)` (which omits `ρ` in `α * ρ - 1`) both at the
boundary point `x = 1` (`1` versus `2 / 3`) and at the interior point `x = 1 / 2` (`4` versus
`4 / 3`). -/
theorem zeroTwoOffspring_smoothingCapOmega_printed_counterexample :
    let ρ : ℝ := 3 / 4
    let α : ℝ := 1
    let κ : Measure ℕ := twoPointOffspringMeasure 0 2 ρ
    let b : ℝ := 2 * ρ
    let γ : ℝ := 1 - 1 / (2 * α * ρ - 1)
    let μ : Measure ℝ := betaPowerWeightMeasure b α γ
    IsProbabilityMeasure κ ∧ Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ ∧
      ∫ n : ℕ, (n : ℝ) ∂κ = b ∧ 1 < b ∧ (0 < ρ ∧ ρ ≤ 1) ∧ (1 / (2 * ρ) < α ∧ α ≤ 1) ∧
      IsProbabilityMeasure μ ∧ μ (Iio 0) = 0 ∧ Integrable (fun x : ℝ ↦ x ^ 2) μ ∧
      ∫ x, x ∂μ = 1 ∧ ∫ x, x ^ 2 ∂μ < b ∧ μ.real ({0}ᶜ) = α ∧
      smoothingCapOmega κ b α 1 = 1 ∧
      (2 * α * ρ - 1) / (α * ρ * 1 + α - 1) = 2 / 3 ∧
      smoothingCapOmega κ b α 1 ≠ (2 * α * ρ - 1) / (α * ρ * 1 + α - 1) ∧
      (1 / 2 : ℝ) ∈ Ioo (smoothingUInf κ α) 1 ∧
      smoothingCapOmega κ b α (1 / 2) = 4 ∧
      (2 * α * ρ - 1) / (α * ρ * (1 / 2) + α - 1) = 4 / 3 ∧
      smoothingCapOmega κ b α (1 / 2) ≠ (2 * α * ρ - 1) / (α * ρ * (1 / 2) + α - 1) := by
  intro ρ α κ b γ μ
  have hρ0 : 0 < ρ := by norm_num [ρ]
  have hρ1 : ρ ≤ 1 := by norm_num [ρ]
  have hαb : 1 / (2 * ρ) < α := by norm_num [ρ, α]
  have hα1 : α ≤ 1 := by norm_num [α]
  have hb1 : 1 < b := by norm_num [b, ρ]
  have hκ_prob : IsProbabilityMeasure κ := isProbabilityMeasure_twoPointOffspringMeasure hρ0.le hρ1
  have hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ := integrable_sq_twoPointOffspringMeasure 0 2 ρ
  have hb_eq : ∫ n : ℕ, (n : ℝ) ∂κ = b := zeroTwoOffspring_integral_natCast hρ0 hρ1
  obtain ⟨hγ_lt, hμ_prob, hW1, hW2⟩ := betaPowerWeightMeasure_moments_of_gamma_eq hb1
    (by norm_num [b, ρ, α] : 1 / b < α) hα1 (show γ = 1 - 1 / (α * b - 1) by dsimp [γ, b]; ring)
  have hμ_sq : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    integrable_sq_betaPowerWeightMeasure (zero_lt_one.trans hb1) (by norm_num [α]) hα1 hγ_lt
  have hμ_compl : μ.real ({0}ᶜ) = α :=
    betaPowerWeightMeasure_real_compl_zero (zero_lt_one.trans hb1) (by norm_num [α]) hα1 hγ_lt
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (smoothingUInf κ α) 1 := by
    rw [zeroTwoOffspring_smoothingUInf hρ0 hρ1 hαb hα1]; constructor <;> norm_num [ρ, α]
  have hOm1 : smoothingCapOmega κ b α 1 = 1 := smoothingCapOmega_one κ b α
  have hpr1 : (2 * α * ρ - 1) / (α * ρ * 1 + α - 1) = 2 / 3 := by norm_num [ρ, α]
  have hOm_half : smoothingCapOmega κ b α (1 / 2) = 4 := by
    rw [zeroTwoOffspring_smoothingCapOmega hρ0 hρ1 hαb hα1 (by constructor <;> norm_num [ρ, α])]
    norm_num [ρ, α]
  have hpr_half : (2 * α * ρ - 1) / (α * ρ * (1 / 2) + α - 1) = 4 / 3 := by norm_num [ρ, α]
  refine ⟨hκ_prob, hN2, hb_eq, hb1, ⟨hρ0, hρ1⟩, ⟨hαb, hα1⟩, hμ_prob,
    betaPowerWeightMeasure_Iio_zero b α γ, hμ_sq, hW1, hW2, hμ_compl, hOm1, hpr1, ?_,
    hhalf_mem, hOm_half, hpr_half, ?_⟩
  · rw [hOm1, hpr1]; norm_num
  · rw [hOm_half, hpr_half]; norm_num

/-- Explicit fixed-point probability distribution on `[0, ∞)` for binary `{0, 2}` offspring
`φ(x) = 1 - ρ + ρ x ^ 2` with beta-power weight parameter `α`, defined as an affine-exponential
mixture with atom `(α ^ 2 * ρ - 2 * α * ρ + 1) / (ρ * α ^ 2)` at `0` and exponential rate
`4 * ρ - 2 / α`. -/
noncomputable def zeroTwoOffspringLaw (ρ α : ℝ) : Measure ℝ :=
  affineExpMeasure
    ((α ^ 2 * ρ - 2 * α * ρ + 1) / (ρ * α ^ 2))
    (4 * (2 * α * ρ - 1) ^ 2 * (α * (1 - α * ρ)) / (ρ * α ^ 4))
    (4 * (2 * α * ρ - 1) ^ 4 / (ρ * α ^ 4))
    (4 * ρ - 2 / α)

/-- Defining formula for `zeroTwoOffspringLaw`. -/
theorem zeroTwoOffspringLaw_def (ρ α : ℝ) :
    zeroTwoOffspringLaw ρ α =
      affineExpMeasure
        ((α ^ 2 * ρ - 2 * α * ρ + 1) / (ρ * α ^ 2))
        (4 * (2 * α * ρ - 1) ^ 2 * (α * (1 - α * ρ)) / (ρ * α ^ 4))
        (4 * (2 * α * ρ - 1) ^ 4 / (ρ * α ^ 4))
        (4 * ρ - 2 / α) := (rfl)

@[simp]
theorem zeroTwoOffspringLaw_Iio_zero (ρ α : ℝ) :
    zeroTwoOffspringLaw ρ α (Iio 0) = 0 := by
  rw [zeroTwoOffspringLaw_def]; exact affineExpMeasure_Iio_zero _ _ _ _

/-- Algebraic equivalence between the `affineExpMeasure` kernel of `zeroTwoOffspringLaw ρ α` and
the factored density `4 * (2 * α * ρ - 1) ^ 2 * ((2 * α * ρ - 1) ^ 2 * s + α * (1 - α * ρ)) /
(ρ * α ^ 4) * exp (-4 * s * ρ + 2 * s / α)`. -/
theorem zeroTwoOffspring_density_eq (ρ α s : ℝ) :
    (4 * (2 * α * ρ - 1) ^ 2 * (α * (1 - α * ρ)) / (ρ * α ^ 4) +
        4 * (2 * α * ρ - 1) ^ 4 / (ρ * α ^ 4) * s) *
      Real.exp (-((4 * ρ - 2 / α) * s)) =
      4 * (2 * α * ρ - 1) ^ 2 * ((2 * α * ρ - 1) ^ 2 * s + α * (1 - α * ρ)) / (ρ * α ^ 4) *
        Real.exp (-4 * s * ρ + 2 * s / α) := by
  rw [show 4 * (2 * α * ρ - 1) ^ 2 * (α * (1 - α * ρ)) / (ρ * α ^ 4) +
      4 * (2 * α * ρ - 1) ^ 4 / (ρ * α ^ 4) * s =
      4 * (2 * α * ρ - 1) ^ 2 * ((2 * α * ρ - 1) ^ 2 * s + α * (1 - α * ρ)) / (ρ * α ^ 4) by ring,
    show -((4 * ρ - 2 / α) * s) = -4 * s * ρ + 2 * s / α by ring]

private lemma zeroTwoOffspring_affineExp_hyps {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαb : 1 / (2 * ρ) < α) (hα1 : α ≤ 1) :
    let c₀ := (α ^ 2 * ρ - 2 * α * ρ + 1) / (ρ * α ^ 2)
    let c₁ := 4 * (2 * α * ρ - 1) ^ 2 * (α * (1 - α * ρ)) / (ρ * α ^ 4)
    let c₂ := 4 * (2 * α * ρ - 1) ^ 4 / (ρ * α ^ 4)
    let lam := 4 * ρ - 2 / α
    0 ≤ c₀ ∧ 0 < lam ∧ (∀ s > 0, 0 ≤ c₁ + c₂ * s) ∧ c₀ + c₁ / lam + c₂ / lam ^ 2 = 1 := by
  intro c₀ c₁ c₂ lam
  obtain ⟨hα0, _, hab1, h1αρ, hnum⟩ := zeroTwoOffspring_params hρ0 hρ1 hαb hα1
  have hc₀ : 0 ≤ c₀ := div_nonneg hnum (by positivity)
  have hlam_eq : lam = 2 * (2 * α * ρ - 1) / α := by dsimp [lam]; field_simp [hα0.ne']; ring
  have hlam : 0 < lam := by rw [hlam_eq]; positivity
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  refine ⟨hc₀, hlam, fun s hs ↦ by positivity, ?_⟩
  dsimp [c₀, c₁, c₂]; rw [hlam_eq]; field_simp [hρ0.ne', hα0.ne', hab1.ne']; ring

/-- For `0 < ρ ≤ 1` and `1 / (2 * ρ) < α ≤ 1`, `zeroTwoOffspringLaw ρ α` is a probability
measure. -/
theorem zeroTwoOffspring_isProbabilityMeasure {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαb : 1 / (2 * ρ) < α) (hα1 : α ≤ 1) :
    IsProbabilityMeasure (zeroTwoOffspringLaw ρ α) := by
  obtain ⟨hc₀, hlam, hpos, hmass⟩ := zeroTwoOffspring_affineExp_hyps hρ0 hρ1 hαb hα1
  rw [zeroTwoOffspringLaw_def]; exact isProbabilityMeasure_affineExpMeasure hc₀ hlam hpos hmass

/-- Explicit Laplace transform of `zeroTwoOffspringLaw ρ α` on `[0, ∞)` for `0 < ρ ≤ 1` and
`1 / (2 * ρ) < α ≤ 1`. -/
theorem zeroTwoOffspring_nonnegLaplace {ρ α t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαb : 1 / (2 * ρ) < α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    nonnegLaplace (zeroTwoOffspringLaw ρ α) t =
      (α ^ 2 * ρ - 2 * α * ρ + 1) / (α ^ 2 * ρ) +
        4 * (1 - α * ρ) * (2 * α * ρ - 1) ^ 2 / (ρ * α ^ 2 * (4 * α * ρ + α * t - 2)) +
        4 * (2 * α * ρ - 1) ^ 4 / (ρ * α ^ 2 * (4 * α * ρ + α * t - 2) ^ 2) := by
  obtain ⟨hα0, _, hab1, _, _⟩ := zeroTwoOffspring_params hρ0 hρ1 hαb hα1
  obtain ⟨hc₀, hlam, hpos, _⟩ := zeroTwoOffspring_affineExp_hyps hρ0 hρ1 hαb hα1
  rw [nonnegLaplace_def, zeroTwoOffspringLaw_def,
    integral_exp_neg_mul_affineExpMeasure hc₀ hlam hpos ht]
  have hD_pos : 0 < 4 * α * ρ + α * t - 2 := by
    rw [show 4 * α * ρ + α * t - 2 = 2 * (2 * α * ρ - 1) + α * t by ring]; positivity
  rw [show t + (4 * ρ - 2 / α) = (4 * α * ρ + α * t - 2) / α by field_simp [hα0.ne']; ring]
  field_simp

private lemma zeroTwoOffspring_recipe_bundle {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαb : 1 / (2 * ρ) < α) (hα1 : α ≤ 1) :
    betaPowerRecipeConclusion (twoPointOffspringMeasure 0 2 ρ)
      (betaPowerWeightMeasure (2 * ρ) α (1 - 1 / (2 * α * ρ - 1))) (2 * ρ)
      (fun t : ℝ ↦
        (1 - α * ρ) / (α * ρ) + 2 * (2 * α * ρ - 1) ^ 2 / (α * ρ * (4 * α * ρ + α * t - 2)))
      (zeroTwoOffspringLaw ρ α) := by
  let κ := twoPointOffspringMeasure 0 2 ρ
  let b := 2 * ρ
  let ν := zeroTwoOffspringLaw ρ α
  let u := fun t : ℝ ↦
    (1 - α * ρ) / (α * ρ) + 2 * (2 * α * ρ - 1) ^ 2 / (α * ρ * (4 * α * ρ + α * t - 2))
  obtain ⟨hα0, hb1, hab1, _, _⟩ := zeroTwoOffspring_params hρ0 hρ1 hαb hα1
  have : IsProbabilityMeasure κ := isProbabilityMeasure_twoPointOffspringMeasure hρ0.le hρ1
  have : IsProbabilityMeasure ν := zeroTwoOffspring_isProbabilityMeasure hρ0 hρ1 hαb hα1
  have hN2 := integrable_sq_twoPointOffspringMeasure 0 2 ρ
  have hγ : 1 - 1 / (2 * α * ρ - 1) = 1 - 1 / (α * b - 1) := by dsimp [b]; ring
  refine betaPower_mandelbrot_recipe hN2 (zeroTwoOffspring_integral_natCast hρ0 hρ1).symm hb1
    hαb hα1 hγ u ν (zeroTwoOffspringLaw_Iio_zero ρ α) ?_ (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · dsimp [u]
    rw [show 4 * α * ρ + α * 0 - 2 = 2 * (2 * α * ρ - 1) by ring]; field_simp; ring
  · have hD_pos : 0 < 4 * α * ρ + α * t - 2 := by
      rw [show 4 * α * ρ + α * t - 2 = 2 * (2 * α * ρ - 1) + α * t by ring]; positivity
    have hu_gt : (1 - α * ρ) / (α * ρ) < u t := by
      dsimp [u]
      linarith [show 0 < 2 * (2 * α * ρ - 1) ^ 2 / (α * ρ * (4 * α * ρ + α * t - 2)) by positivity]
    have h1u : 1 - u t = (2 * α * ρ - 1) * t / (ρ * (4 * α * ρ + α * t - 2)) := by
      dsimp [u]; set D := 4 * α * ρ + α * t - 2; field_simp; dsimp [D]; ring
    have hu_lt1 : u t < 1 := sub_pos.mp (by rw [h1u]; positivity)
    rw [zeroTwoOffspring_smoothingUInf hρ0 hρ1 hαb hα1]
    refine ⟨⟨hu_gt, hu_lt1⟩, ?_⟩
    rw [zeroTwoOffspring_smoothingCapOmega hρ0 hρ1 hαb hα1 ⟨hu_gt, hu_lt1.le⟩, h1u]
    have hden_u :
        α * ρ * u t + α * ρ - 1 = 2 * (2 * α * ρ - 1) ^ 2 / (4 * α * ρ + α * t - 2) := by
      dsimp [u]; set D := 4 * α * ρ + α * t - 2; field_simp; dsimp [D]; ring
    rw [hden_u]; set D := 4 * α * ρ + α * t - 2; set A := 2 * α * ρ - 1; field_simp
  · have hD_pos : 0 < 4 * α * ρ + α * t - 2 := by
      rw [show 4 * α * ρ + α * t - 2 = 2 * (2 * α * ρ - 1) + α * t by ring]; positivity
    rw [zeroTwoOffspring_nonnegLaplace hρ0 hρ1 hαb hα1 ht, zeroTwoOffspring_pgf hρ0 hρ1]
    dsimp [u]; set D := 4 * α * ρ + α * t - 2; field_simp; dsimp [D]; ring

/-- For `0 < ρ ≤ 1` and `1 / (2 * ρ) < α ≤ 1`, `zeroTwoOffspringLaw ρ α` equals the Mandelbrot
cascade limit law `mandelbrotLaw (twoPointOffspringMeasure 0 2 ρ) μ (2 * ρ)`. -/
theorem zeroTwoOffspring_eq_mandelbrotLaw {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαb : 1 / (2 * ρ) < α) (hα1 : α ≤ 1) :
    zeroTwoOffspringLaw ρ α =
      mandelbrotLaw (twoPointOffspringMeasure 0 2 ρ)
        (betaPowerWeightMeasure (2 * ρ) α (1 - 1 / (2 * α * ρ - 1))) (2 * ρ) :=
  (zeroTwoOffspring_recipe_bundle hρ0 hρ1 hαb hα1).1

/-- For `0 < ρ ≤ 1` and `1 / (2 * ρ) < α ≤ 1`, `zeroTwoOffspringLaw ρ α` is a fixed point of the
smoothing transformation with offspring `twoPointOffspringMeasure 0 2 ρ` and beta-power weights. -/
theorem zeroTwoOffspring_smoothingTransform {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαb : 1 / (2 * ρ) < α) (hα1 : α ≤ 1) :
    smoothingTransform (twoPointOffspringMeasure 0 2 ρ)
      (betaPowerWeightMeasure (2 * ρ) α (1 - 1 / (2 * α * ρ - 1))) (2 * ρ)
      (zeroTwoOffspringLaw ρ α) = zeroTwoOffspringLaw ρ α :=
  (zeroTwoOffspring_recipe_bundle hρ0 hρ1 hαb hα1).2.1

/-- For `0 < ρ ≤ 1` and `1 / (2 * ρ) < α ≤ 1`, `zeroTwoOffspringLaw ρ α` has unit expectation. -/
theorem zeroTwoOffspring_integral_id {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαb : 1 / (2 * ρ) < α) (hα1 : α ≤ 1) :
    ∫ s, s ∂(zeroTwoOffspringLaw ρ α) = 1 :=
  (zeroTwoOffspring_recipe_bundle hρ0 hρ1 hαb hα1).2.2.2.1

/-- Explicit formula for `smoothingAuxU` of `zeroTwoOffspringLaw ρ α` on `[0, ∞)` when
`0 < ρ ≤ 1` and `1 / (2 * ρ) < α ≤ 1`. -/
theorem zeroTwoOffspring_smoothingAuxU {ρ α t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαb : 1 / (2 * ρ) < α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    smoothingAuxU (betaPowerWeightMeasure (2 * ρ) α (1 - 1 / (2 * α * ρ - 1))) (2 * ρ)
      (zeroTwoOffspringLaw ρ α) t =
      (1 - α * ρ) / (α * ρ) + 2 * (2 * α * ρ - 1) ^ 2 / (α * ρ * (4 * α * ρ + α * t - 2)) :=
  (zeroTwoOffspring_recipe_bundle hρ0 hρ1 hαb hα1).2.2.2.2.1 t ht

/-- Uniqueness of `zeroTwoOffspringLaw ρ α` among probability measures on `[0, ∞)` of unit mean
fixed by the binary `{0, 2}` offspring beta-power smoothing transformation (`0 < ρ ≤ 1`,
`1 / (2 * ρ) < α ≤ 1`). -/
theorem zeroTwoOffspring_eq_of_fixedPoint {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαb : 1 / (2 * ρ) < α) (hα1 : α ≤ 1)
    {ν' : Measure ℝ} [IsProbabilityMeasure ν'] (hν' : ν' (Iio 0) = 0)
    (hint' : Integrable id ν') (hmean' : ∫ y, y ∂ν' = 1)
    (hfix' : smoothingTransform (twoPointOffspringMeasure 0 2 ρ)
      (betaPowerWeightMeasure (2 * ρ) α (1 - 1 / (2 * α * ρ - 1))) (2 * ρ) ν' = ν') :
    ν' = zeroTwoOffspringLaw ρ α :=
  (zeroTwoOffspring_recipe_bundle hρ0 hρ1 hαb hα1).2.2.2.2.2 ν' hν' hint' hmean' hfix'

end ZeroTwoOffspring

/-! ### 3. Two-point `{1, n + 1}` offspring `φ(x) = (1 - ρ) x + ρ x ^ (n + 1)` with `α = 1` -/

section OneSuccOffspring

/-- Equivalence between `(ρ * n - 1) / (ρ * n)` and the canonical unit-mean beta-power exponent
`1 - 1 / (1 * (ρ * n + 1) - 1)` when `n ≥ 1` and `0 < ρ`. -/
theorem oneSuccOffspring_gamma_eq {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ) :
    (ρ * (n : ℝ) - 1) / (ρ * (n : ℝ)) = 1 - 1 / (1 * (ρ * (n : ℝ) + 1) - 1) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [one_mul, add_sub_cancel_right]; field_simp [(mul_pos hρ0 hn0).ne']

/-- For `0 < ρ ≤ 1`, the probability-generating function of `twoPointOffspringMeasure 1 (n + 1) ρ`
is `x ↦ (1 - ρ) * x + ρ * x ^ (n + 1)`. -/
theorem oneSuccOffspring_pgf {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (x : ℝ) :
    TauCeti.Probability.pgf id (twoPointOffspringMeasure 1 (n + 1) ρ) x =
      (1 - ρ) * x + ρ * x ^ (n + 1) := by
  rw [pgf_twoPointOffspringMeasure hρ0.le hρ1, pow_one]

/-- For `0 < ρ ≤ 1`, the expectation of `twoPointOffspringMeasure 1 (n + 1) ρ` is
`ρ * (n : ℝ) + 1`. -/
theorem oneSuccOffspring_integral_natCast {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∫ k : ℕ, (k : ℝ) ∂(twoPointOffspringMeasure 1 (n + 1) ρ) = ρ * (n : ℝ) + 1 := by
  rw [integral_natCast_twoPointOffspringMeasure hρ0.le hρ1]; push_cast; ring

/-- For `n ≥ 1` and `0 < ρ ≤ 1`, the expectation of `twoPointOffspringMeasure 1 (n + 1) ρ` strictly
exceeds `1`. -/
theorem oneSuccOffspring_one_lt_integral_natCast {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    1 < ∫ k : ℕ, (k : ℝ) ∂(twoPointOffspringMeasure 1 (n + 1) ρ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [oneSuccOffspring_integral_natCast hρ0 hρ1]; linarith [mul_pos hρ0 hn0]

/-- For `n ≥ 1`, `0 < ρ ≤ 1`, and `α = 1`, the canonical zero-atom fixed point of
`twoPointOffspringMeasure 1 (n + 1) ρ` vanishes. -/
theorem oneSuccOffspring_smoothingZeroAtom {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    smoothingZeroAtom (twoPointOffspringMeasure 1 (n + 1) ρ) 1 = 0 := by
  have : IsProbabilityMeasure (twoPointOffspringMeasure 1 (n + 1) ρ) :=
    isProbabilityMeasure_twoPointOffspringMeasure hρ0.le hρ1
  have hN1 := integrable_natCast_twoPointOffspringMeasure 1 (n + 1) ρ
  have hαb : 1 < (1 : ℝ) * ∫ k : ℕ, (k : ℝ) ∂(twoPointOffspringMeasure 1 (n + 1) ρ) := by
    rw [one_mul]; exact oneSuccOffspring_one_lt_integral_natCast hn hρ0 hρ1
  refine (eq_smoothingZeroAtom_of_mem_Ico hN1 ⟨zero_le_one, le_rfl⟩ hαb
    ⟨le_rfl, zero_lt_one⟩ ?_).symm
  rw [oneSuccOffspring_pgf hρ0 hρ1]; ring_nf

/-- For `n ≥ 1`, `0 < ρ ≤ 1`, and `α = 1`, `smoothingUInf (twoPointOffspringMeasure 1 (n + 1) ρ) 1`
vanishes. -/
theorem oneSuccOffspring_smoothingUInf {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    smoothingUInf (twoPointOffspringMeasure 1 (n + 1) ρ) 1 = 0 := by
  rw [smoothingUInf_def, oneSuccOffspring_smoothingZeroAtom hn hρ0 hρ1]; ring

private lemma oneSuccOffspring_smoothingOmega_eq_const {n : ℕ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (τ : ℝ) :
    smoothingOmega (twoPointOffspringMeasure 1 (n + 1) ρ) (ρ * (n : ℝ) + 1) 1 τ =
      smoothingOmega (Measure.dirac (n + 1)) ((n : ℝ) + 1) 1 τ := by
  by_cases hτ : τ = 1
  · subst hτ
    rw [smoothingOmega_one, smoothingOmega_one,
      integral_mul_sub_one_twoPointOffspringMeasure hρ0.le hρ1, integral_dirac]
    push_cast
    rw [show (1 - ρ) * (1 * (1 - 1)) + ρ * (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1)) =
        ρ * (((n : ℝ) + 1) * (n : ℝ)) by ring,
      show 2 * (1 * (ρ * (n : ℝ) + 1) - 1) = ρ * (2 * (n : ℝ)) by ring,
      show 2 * (1 * ((n : ℝ) + 1) - 1) = 2 * (n : ℝ) by ring,
      show ((n : ℝ) + 1 - 1) = (n : ℝ) by ring,
      neg_one_mul, neg_one_mul, neg_div, neg_div, mul_div_mul_left _ _ hρ0.ne']
  · rw [smoothingOmega_of_ne_one _ _ _ hτ, smoothingOmega_of_ne_one _ _ _ hτ,
      oneSuccOffspring_pgf hρ0 hρ1, constOffspring_pgf]
    congr 1
    rw [show 1 * (ρ * (n : ℝ) + 1) - 1 = ρ * (n : ℝ) by ring,
      show 1 * ((1 - ρ) * τ + ρ * τ ^ (n + 1)) - τ + 1 - 1 =
        ρ * (1 * τ ^ (n + 1) - τ + 1 - 1) by ring,
      mul_div_mul_left _ _ hρ0.ne']
    ring

/-- For `twoPointOffspringMeasure 1 (n + 1) ρ` (`n ≥ 1`, `0 < ρ ≤ 1`, `α = 1`) and `x ∈ (0, 1]`,
`(1 - x) * Ω(x) = (1 - x ^ n) / (n * x ^ n)`. -/
theorem oneSuccOffspring_one_sub_mul_smoothingCapOmega_eq_div {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    (1 - x) * smoothingCapOmega (twoPointOffspringMeasure 1 (n + 1) ρ) (ρ * (n : ℝ) + 1) 1 x =
      (1 - x ^ n) / ((n : ℝ) * x ^ n) := by
  have hOm : smoothingCapOmega (twoPointOffspringMeasure 1 (n + 1) ρ) (ρ * (n : ℝ) + 1) 1 x =
      smoothingCapOmega (Measure.dirac (n + 1)) ((n : ℝ) + 1) 1 x := by
    simp only [smoothingCapOmega_def, oneSuccOffspring_smoothingOmega_eq_const hρ0 hρ1]
  rw [hOm]; exact constOffspring_one_sub_mul_smoothingCapOmega hn hx

/-- Negative-real-power form `(1 - x) * Ω(x) = (x ^ (-n) - 1) / n` on `(0, 1]` for
`twoPointOffspringMeasure 1 (n + 1) ρ` (`n ≥ 1`, `0 < ρ ≤ 1`, `α = 1`). -/
theorem oneSuccOffspring_one_sub_mul_smoothingCapOmega {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    (1 - x) * smoothingCapOmega (twoPointOffspringMeasure 1 (n + 1) ρ) (ρ * (n : ℝ) + 1) 1 x =
      (x ^ (-(n : ℝ)) - 1) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).ne'
  rw [oneSuccOffspring_one_sub_mul_smoothingCapOmega_eq_div hn hρ0 hρ1 hx,
    Real.rpow_neg hx.1.le, Real.rpow_natCast]
  field_simp [hn0, pow_ne_zero n hx.1.ne']

/-- Gamma barycenter fixed-point law
`(1 - ρ) • Γ(1 / n, (ρ * n + 1) / n) + ρ • Γ((n + 1) / n, (ρ * n + 1) / n)` on `[0, ∞)` for
offspring `twoPointOffspringMeasure 1 (n + 1) ρ` with `α = 1`. -/
noncomputable def oneSuccOffspringLaw (n : ℕ) (ρ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - ρ) • gammaMeasure (1 / (n : ℝ)) ((ρ * (n : ℝ) + 1) / (n : ℝ)) +
    ENNReal.ofReal ρ • gammaMeasure (((n : ℝ) + 1) / (n : ℝ)) ((ρ * (n : ℝ) + 1) / (n : ℝ))

/-- Defining formula for `oneSuccOffspringLaw`. -/
theorem oneSuccOffspringLaw_def (n : ℕ) (ρ : ℝ) :
    oneSuccOffspringLaw n ρ =
      ENNReal.ofReal (1 - ρ) • gammaMeasure (1 / (n : ℝ)) ((ρ * (n : ℝ) + 1) / (n : ℝ)) +
        ENNReal.ofReal ρ •
          gammaMeasure (((n : ℝ) + 1) / (n : ℝ)) ((ρ * (n : ℝ) + 1) / (n : ℝ)) := (rfl)

@[simp]
theorem oneSuccOffspringLaw_Iio_zero (n : ℕ) (ρ : ℝ) :
    oneSuccOffspringLaw n ρ (Iio 0) = 0 := by
  rw [oneSuccOffspringLaw_def, add_apply, smul_apply, smul_apply,
    gammaMeasure_Iio_zero, gammaMeasure_Iio_zero, smul_zero, smul_zero, add_zero]

/-- For `n ≥ 1` and `0 < ρ ≤ 1`, `oneSuccOffspringLaw n ρ` is a probability measure. -/
theorem oneSuccOffspring_isProbabilityMeasure {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    IsProbabilityMeasure (oneSuccOffspringLaw n ρ) where
  measure_univ := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have ha₁ : 0 < 1 / (n : ℝ) := by positivity
    have ha₂ : 0 < ((n : ℝ) + 1) / (n : ℝ) := by positivity
    have hr : 0 < (ρ * (n : ℝ) + 1) / (n : ℝ) := by positivity
    have _ := isProbabilityMeasure_gammaMeasure ha₁ hr
    have _ := isProbabilityMeasure_gammaMeasure ha₂ hr
    rw [oneSuccOffspringLaw_def, add_apply, smul_apply, smul_apply,
      measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hρ1) hρ0.le, sub_add_cancel, ENNReal.ofReal_one]

/-- Explicit Laplace transform of the Gamma barycenter `oneSuccOffspringLaw n ρ` on `[0, ∞)` for
`n ≥ 1` and `0 < ρ ≤ 1`. -/
theorem oneSuccOffspring_nonnegLaplace {n : ℕ} (hn : 1 ≤ n) {ρ t : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (ht : 0 ≤ t) :
    nonnegLaplace (oneSuccOffspringLaw n ρ) t =
      (1 - ρ) * (1 + (n : ℝ) * t / (ρ * (n : ℝ) + 1)) ^ (-(1 / (n : ℝ))) +
        ρ * (1 + (n : ℝ) * t / (ρ * (n : ℝ) + 1)) ^ (-(((n : ℝ) + 1) / (n : ℝ))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hb0 : 0 < ρ * (n : ℝ) + 1 := by positivity
  have ha₁ : 0 < 1 / (n : ℝ) := by positivity
  have ha₂ : 0 < ((n : ℝ) + 1) / (n : ℝ) := by positivity
  have hr : 0 < (ρ * (n : ℝ) + 1) / (n : ℝ) := by positivity
  have hi₁ := (integrable_exp_neg_mul_gammaMeasure ha₁ hr ht).smul_measure
    (c := ENNReal.ofReal (1 - ρ)) ENNReal.ofReal_ne_top
  have hi₂ := (integrable_exp_neg_mul_gammaMeasure ha₂ hr ht).smul_measure
    (c := ENNReal.ofReal ρ) ENNReal.ofReal_ne_top
  rw [oneSuccOffspringLaw_def, nonnegLaplace_add hi₁ hi₂, nonnegLaplace_smul, nonnegLaplace_smul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hρ1), ENNReal.toReal_ofReal hρ0.le,
    nonnegLaplace_def, nonnegLaplace_def,
    integral_exp_neg_mul_gammaMeasure ha₁ hr ht, integral_exp_neg_mul_gammaMeasure ha₂ hr ht]
  have harg : 1 + t / ((ρ * (n : ℝ) + 1) / (n : ℝ)) = 1 + (n : ℝ) * t / (ρ * (n : ℝ) + 1) := by
    field_simp [hn0.ne', hb0.ne']
  rw [harg]

private lemma oneSuccOffspring_recipe_bundle {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    betaPowerRecipeConclusion (twoPointOffspringMeasure 1 (n + 1) ρ)
      (betaPowerWeightMeasure (ρ * (n : ℝ) + 1) 1 ((ρ * (n : ℝ) - 1) / (ρ * (n : ℝ))))
      (ρ * (n : ℝ) + 1)
      (fun t : ℝ ↦ (1 + (n : ℝ) * t / (ρ * (n : ℝ) + 1)) ^ (-(1 / (n : ℝ))))
      (oneSuccOffspringLaw n ρ) := by
  let b := ρ * (n : ℝ) + 1
  let u := fun t : ℝ ↦ (1 + (n : ℝ) * t / (ρ * (n : ℝ) + 1)) ^ (-(1 / (n : ℝ)))
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hb1 : 1 < b := by dsimp [b]; linarith [mul_pos hρ0 hn0]
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have : IsProbabilityMeasure (twoPointOffspringMeasure 1 (n + 1) ρ) :=
    isProbabilityMeasure_twoPointOffspringMeasure hρ0.le hρ1
  have : IsProbabilityMeasure (oneSuccOffspringLaw n ρ) :=
    oneSuccOffspring_isProbabilityMeasure hn hρ0 hρ1
  have hαb : 1 / b < 1 := by rw [div_lt_one hb0]; exact hb1
  refine betaPower_mandelbrot_recipe (integrable_sq_twoPointOffspringMeasure 1 (n + 1) ρ)
    (oneSuccOffspring_integral_natCast hρ0 hρ1).symm hb1 hαb le_rfl
    (oneSuccOffspring_gamma_eq hn hρ0) u (oneSuccOffspringLaw n ρ)
    (oneSuccOffspringLaw_Iio_zero n ρ) (by simp [u]) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨hu_Ioo, himp⟩ := rpow_inv_nat_implicit_aux hn hb0 ht
    rw [oneSuccOffspring_smoothingUInf hn hρ0 hρ1]
    exact ⟨hu_Ioo, by rw [mul_assoc, oneSuccOffspring_one_sub_mul_smoothingCapOmega_eq_div
      hn hρ0 hρ1 (Ioo_subset_Ioc_self hu_Ioo)]; exact himp⟩
  · rw [oneSuccOffspring_nonnegLaplace hn hρ0 hρ1 ht, oneSuccOffspring_pgf hρ0 hρ1]
    dsimp [u]; rw [rpow_inv_nat_pow_succ hn hb0 ht]

/-- For `n ≥ 1` and `0 < ρ ≤ 1`, the Gamma barycenter `oneSuccOffspringLaw n ρ` coincides with the
Mandelbrot cascade limit law for `twoPointOffspringMeasure 1 (n + 1) ρ` and `α = 1`. -/
theorem oneSuccOffspring_eq_mandelbrotLaw {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    oneSuccOffspringLaw n ρ =
      mandelbrotLaw (twoPointOffspringMeasure 1 (n + 1) ρ)
        (betaPowerWeightMeasure (ρ * (n : ℝ) + 1) 1 ((ρ * (n : ℝ) - 1) / (ρ * (n : ℝ))))
        (ρ * (n : ℝ) + 1) :=
  (oneSuccOffspring_recipe_bundle hn hρ0 hρ1).1

/-- For `n ≥ 1` and `0 < ρ ≤ 1`, `oneSuccOffspringLaw n ρ` is a fixed point of the smoothing
transformation with offspring `twoPointOffspringMeasure 1 (n + 1) ρ` and beta-power weights at
`α = 1`. -/
theorem oneSuccOffspring_smoothingTransform {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    smoothingTransform (twoPointOffspringMeasure 1 (n + 1) ρ)
      (betaPowerWeightMeasure (ρ * (n : ℝ) + 1) 1 ((ρ * (n : ℝ) - 1) / (ρ * (n : ℝ))))
      (ρ * (n : ℝ) + 1) (oneSuccOffspringLaw n ρ) = oneSuccOffspringLaw n ρ :=
  (oneSuccOffspring_recipe_bundle hn hρ0 hρ1).2.1

/-- For `n ≥ 1` and `0 < ρ ≤ 1`, `oneSuccOffspringLaw n ρ` has unit expectation. -/
theorem oneSuccOffspring_integral_id {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∫ s, s ∂(oneSuccOffspringLaw n ρ) = 1 :=
  (oneSuccOffspring_recipe_bundle hn hρ0 hρ1).2.2.2.1

/-- Explicit formula `(1 + n * t / (ρ * n + 1)) ^ (-(1 / n))` for `smoothingAuxU` of
`oneSuccOffspringLaw n ρ` when `n ≥ 1`, `0 < ρ ≤ 1`, and `t ≥ 0`. -/
theorem oneSuccOffspring_smoothingAuxU {n : ℕ} (hn : 1 ≤ n) {ρ t : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (ht : 0 ≤ t) :
    smoothingAuxU
      (betaPowerWeightMeasure (ρ * (n : ℝ) + 1) 1 ((ρ * (n : ℝ) - 1) / (ρ * (n : ℝ))))
      (ρ * (n : ℝ) + 1) (oneSuccOffspringLaw n ρ) t =
      (1 + (n : ℝ) * t / (ρ * (n : ℝ) + 1)) ^ (-(1 / (n : ℝ))) :=
  (oneSuccOffspring_recipe_bundle hn hρ0 hρ1).2.2.2.2.1 t ht

/-- Uniqueness of `oneSuccOffspringLaw n ρ` among probability measures on `[0, ∞)` of unit mean
fixed by the `{1, n + 1}` two-point offspring beta-power smoothing transformation (`n ≥ 1`,
`0 < ρ ≤ 1`, `α = 1`). -/
theorem oneSuccOffspring_eq_of_fixedPoint {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {ν' : Measure ℝ} [IsProbabilityMeasure ν'] (hν' : ν' (Iio 0) = 0)
    (hint' : Integrable id ν') (hmean' : ∫ y, y ∂ν' = 1)
    (hfix' : smoothingTransform (twoPointOffspringMeasure 1 (n + 1) ρ)
      (betaPowerWeightMeasure (ρ * (n : ℝ) + 1) 1 ((ρ * (n : ℝ) - 1) / (ρ * (n : ℝ))))
      (ρ * (n : ℝ) + 1) ν' = ν') :
    ν' = oneSuccOffspringLaw n ρ :=
  (oneSuccOffspring_recipe_bundle hn hρ0 hρ1).2.2.2.2.2 ν' hν' hint' hmean' hfix'

end OneSuccOffspring

end Papers.arxiv_2209_08872

end

end
