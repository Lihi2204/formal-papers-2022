module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Onorati, Brunero Liseo, "A Random
   Number Generator for the Kolmogorov Distribution", arXiv:2208.13598 (v1),
   https://arxiv.org/abs/2208.13598. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BridgeSupremum

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Kolmogorov Distribution Series Representations, Proposal Terms, and Convergence Helpers

Base definitions and reusable analytic tools for `Papers.«arxiv-2208.13598»`, built on the
canonical carrier `ProbabilityTheory.kolmogorovSmirnovCdf` from
`PaperLib.Probability.BrownianMotion.BridgeSupremum`:

1. **Smirnov's two CDF representations (`kolmogorovCDF₁`, `kolmogorovCDF₂`)** and the proof of
   their equality with `ProbabilityTheory.kolmogorovSmirnovCdf` via Mathlib's two-variable Jacobi
   theta functional equation (`jacobiTheta₂_functional_equation`).
2. **Derivative and proposal-ratio summands** (`derivSeriesTerm₁`, `derivSeriesTerm₂`,
   `kolmogorovPDF₁`, `kolmogorovPDF₂`, `kolmogorovPDF`, `invGammaUpperTerm`, `invGammaLowerTerm`,
   `gammaUpperTerm`, `gammaLowerTerm`).
3. **Analytic infrastructure**: exponential-Gaussian summability, decay limits at `+∞` and `0⁺`,
   Leibniz alternating-series tail bounds for `k² exp(-2 k² x²)`, uniform limit-interchange
   lemmas (`tendsto_tsum_of_tendstoUniformlyOn_Ici`, `tendsto_tsum_of_tendstoUniformlyOn_Ioc`),
   and termwise derivatives (`hasDerivAt_kolmogorovTerm₁`, `hasDerivAt_kolmogorovTerm₂`).

## Main declarations

* `kolmogorovCDF₁`, `kolmogorovCDF₁_def`, `kolmogorovCDF₂`, `kolmogorovCDF₂_def`,
  `kolmogorovCDF₁_eq_kolmogorovSmirnovCdf`, `kolmogorovCDF₁_eq_kolmogorovCDF₂`,
  `kolmogorovCDF₂_eq_kolmogorovSmirnovCdf`.
* `derivSeriesTerm₁`, `derivSeriesTerm₁_def`, `derivSeriesTerm₂`, `derivSeriesTerm₂_def`,
  `kolmogorovPDF₁`, `kolmogorovPDF₁_def`, `kolmogorovPDF₂`, `kolmogorovPDF₂_def`, `kolmogorovPDF`,
  `kolmogorovPDF_def`, `invGammaUpperTerm`, `invGammaUpperTerm_def`, `invGammaLowerTerm`,
  `invGammaLowerTerm_def`, `gammaUpperTerm`, `gammaUpperTerm_def`, `gammaLowerTerm`,
  `gammaLowerTerm_def`.
* `summable_pow_mul_exp_neg_sq`, `summable_odd_pow_mul_exp_neg_sq`,
  `tendsto_rpow_mul_exp_neg_sq_add_mul_atTop`, `tendsto_rpow_mul_exp_neg_sq_add_div_atTop`,
  `tendsto_rpow_mul_exp_neg_div_sq_add_div_nhdsGT`,
  `tendsto_rpow_mul_exp_neg_div_sq_add_mul_nhdsGT`, `strictAntiOn_sq_mul_exp_neg_sq`,
  `alternating_leibniz_tail_bound`, `tendstoUniformlyOn_of_tail_bound`,
  `tendsto_tsum_of_tendstoUniformlyOn_Ici`, `tendsto_tsum_of_tendstoUniformlyOn_Ioc`,
  `hasDerivAt_kolmogorovTerm₁`, `hasDerivAt_kolmogorovTerm₂`.

## Source correspondence

* `main.tex`:
  * Section 1 (`\label{sec1}`): Smirnov CDFs $\Lambda_1, \Lambda_2$ and theta transformation.
  * Section 2 (`\label{sec2}`): Eqs. (1)–(2) and densities $\lambda_1, \lambda_2$.
  * Section 3 (`\label{sec3}`): Inverse-Gamma and Gamma ratio series terms.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2208_13598

/-! ### 1. Smirnov's Dual CDF Representations and Theta Transformation -/

/-- Smirnov's first representation of the Kolmogorov CDF for `x > 0` (totalized to `0` for
`x ≤ 0`): `1 - 2 * ∑' k : ℕ, (-1) ^ k * exp (-2 * (k + 1) ^ 2 * x ^ 2)`. -/
noncomputable def kolmogorovCDF₁ (x : ℝ) : ℝ :=
  if 0 < x then
    1 - 2 * ∑' k : ℕ, (-1 : ℝ) ^ k * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)
  else 0

/-- Unfolding lemma for `kolmogorovCDF₁`. -/
theorem kolmogorovCDF₁_def (x : ℝ) :
    kolmogorovCDF₁ x =
      if 0 < x then
        1 - 2 * ∑' k : ℕ, (-1 : ℝ) ^ k * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)
      else 0 := by rw [kolmogorovCDF₁]

/-- On `(0, ∞)`, `kolmogorovCDF₁` equals `1 - 2 * ∑' k : ℕ, (-1) ^ k * exp (-2(k+1)²x²)`. -/
@[simp, grind =]
theorem kolmogorovCDF₁_of_pos {x : ℝ} (hx : 0 < x) :
    kolmogorovCDF₁ x =
      1 - 2 * ∑' k : ℕ, (-1 : ℝ) ^ k * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2) := by
  rw [kolmogorovCDF₁_def, ite_eq_left hx]

/-- On `(-∞, 0]`, `kolmogorovCDF₁` is `0`. -/
@[simp, grind =]
theorem kolmogorovCDF₁_of_nonpos {x : ℝ} (hx : x ≤ 0) : kolmogorovCDF₁ x = 0 := by
  rw [kolmogorovCDF₁_def, ite_eq_right (not_lt.mpr hx)]

/-- Smirnov's second representation of the Kolmogorov CDF for `x > 0` (totalized to `0` for
`x ≤ 0`): `(√(2π) / x) * ∑' k : ℕ, exp (-((2k + 1)² π²) / (8 x²))`. -/
noncomputable def kolmogorovCDF₂ (x : ℝ) : ℝ :=
  if 0 < x then
    (√(2 * Real.pi) / x) *
      ∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2))
  else 0

/-- Unfolding lemma for `kolmogorovCDF₂`. -/
theorem kolmogorovCDF₂_def (x : ℝ) :
    kolmogorovCDF₂ x =
      if 0 < x then
        (√(2 * Real.pi) / x) *
          ∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2))
      else 0 := by rw [kolmogorovCDF₂]

/-- On `(0, ∞)`, `kolmogorovCDF₂` takes its series form. -/
@[simp, grind =]
theorem kolmogorovCDF₂_of_pos {x : ℝ} (hx : 0 < x) :
    kolmogorovCDF₂ x =
      (√(2 * Real.pi) / x) *
        ∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
  rw [kolmogorovCDF₂_def, ite_eq_left hx]

/-- On `(-∞, 0]`, `kolmogorovCDF₂` is `0`. -/
@[simp, grind =]
theorem kolmogorovCDF₂_of_nonpos {x : ℝ} (hx : x ≤ 0) : kolmogorovCDF₂ x = 0 := by
  rw [kolmogorovCDF₂_def, ite_eq_right (not_lt.mpr hx)]

/-- `kolmogorovCDF₁` agrees identically with `ProbabilityTheory.kolmogorovSmirnovCdf`. -/
theorem kolmogorovCDF₁_eq_kolmogorovSmirnovCdf (x : ℝ) :
    kolmogorovCDF₁ x = kolmogorovSmirnovCdf x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [kolmogorovCDF₁_of_nonpos hx, kolmogorovSmirnovCdf_of_nonpos hx]
  · rw [kolmogorovCDF₁_of_pos hx, kolmogorovSmirnovCdf_eq_one_add_two_tsum hx]
    have hneg : (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)) =
        -(∑' k : ℕ, (-1 : ℝ) ^ k * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)) := by
      rw [← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      rw [pow_succ', neg_one_mul, neg_mul]
    rw [hneg]
    ring

/-- Polynomial-times-Gaussian summability over `(k + 1) : ℕ` for `c > 0`. -/
theorem summable_pow_mul_exp_neg_sq (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ p * Real.exp (-c * ((k : ℝ) + 1) ^ 2) := by
  have hnorm : ‖Real.exp (-c)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos (-c)).le, Real.exp_lt_one_iff]
    linarith
  have h1 : Summable fun n : ℕ ↦ (n : ℝ) ^ p * Real.exp (-c) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one p hnorm
  refine (h1.comp_injective Nat.succ_injective).of_nonneg_of_le (fun _ ↦ by positivity)
    fun k ↦ ?_
  dsimp only [Function.comp_apply]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hsq : ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  rw [← Real.exp_nat_mul]
  push_cast
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (by positivity) p)
  nlinarith

/-- Polynomial-times-Gaussian summability over odd integers `2k + 1` for `c > 0`. -/
theorem summable_odd_pow_mul_exp_neg_sq (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ ↦ (2 * (k : ℝ) + 1) ^ p * Real.exp (-c * (2 * (k : ℝ) + 1) ^ 2) := by
  have hbase := summable_pow_mul_exp_neg_sq p hc
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := mul_right_injective₀ two_ne_zero
  refine (hbase.comp_injective hinj).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  push_cast
  ring_nf

private lemma cexp_int_mul_pi_I (n : ℤ) :
    Complex.exp ((n : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ n := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- **Theta-function transformation identity**: for all `x : ℝ`,
`kolmogorovCDF₁ x = kolmogorovCDF₂ x`. Proved via `jacobiTheta₂_functional_equation`. -/
theorem kolmogorovCDF₁_eq_kolmogorovCDF₂ (x : ℝ) : kolmogorovCDF₁ x = kolmogorovCDF₂ x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [kolmogorovCDF₁_of_nonpos hx, kolmogorovCDF₂_of_nonpos hx]
  rw [kolmogorovCDF₁_eq_kolmogorovSmirnovCdf, kolmogorovSmirnovCdf_of_pos hx,
    kolmogorovCDF₂_of_pos hx]
  let τ : ℂ := ((2 * x ^ 2 / Real.pi : ℝ) : ℂ) * Complex.I
  have hfe := jacobiTheta₂_functional_equation (1 / 2 : ℂ) τ
  have hLHS : jacobiTheta₂ (1 / 2 : ℂ) τ =
      ((∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-2 * (n : ℝ) ^ 2 * x ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [jacobiTheta₂_term, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg,
      Complex.ofReal_one, ← cexp_int_mul_pi_I n, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [τ]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    calc 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 / 2) +
          Real.pi * Complex.I * (n : ℂ) ^ 2 * (2 * (x : ℂ) ^ 2 / Real.pi * Complex.I)
        = (n : ℂ) * ((Real.pi : ℂ) * Complex.I) +
            2 * (n : ℂ) ^ 2 * (x : ℂ) ^ 2 * (Complex.I * Complex.I) * (Real.pi / Real.pi) := by
          ring
      _ = (n : ℂ) * ((Real.pi : ℂ) * Complex.I) + (-2 * (n : ℂ) ^ 2 * (x : ℂ) ^ 2) := by
          rw [Complex.I_mul_I, div_self hpi]; ring
  have hnegIτ : -Complex.I * τ = ((2 * x ^ 2 / Real.pi : ℝ) : ℂ) := by
    simp only [τ]
    calc -Complex.I * (((2 * x ^ 2 / Real.pi : ℝ) : ℂ) * Complex.I)
        = -(Complex.I * Complex.I) * ((2 * x ^ 2 / Real.pi : ℝ) : ℂ) := by ring
      _ = ((2 * x ^ 2 / Real.pi : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
  have hpos_r : (0 : ℝ) < 2 * x ^ 2 / Real.pi := by positivity
  have hsqrt : 1 / (-Complex.I * τ) ^ (1 / 2 : ℂ) = ((√(Real.pi / 2) / x : ℝ) : ℂ) := by
    have hc : ((2 * x ^ 2 / Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
        ((√(2 * x ^ 2 / Real.pi) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hpos_r.le,
        ← Real.sqrt_eq_rpow]
    have hsqrt_eq : (√(2 * x ^ 2 / Real.pi))⁻¹ = √(Real.pi / 2) / x := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq hx.le]
      field_simp [hx.ne', Real.sqrt_ne_zero'.mpr Real.pi_pos, Real.sqrt_ne_zero'.mpr two_pos]
    rw [hnegIτ, hc, one_div, ← Complex.ofReal_inv, hsqrt_eq]
  have hexp_term : ∀ n : ℤ,
      Complex.exp (-Real.pi * Complex.I * (1 / 2 : ℂ) ^ 2 / τ) *
        jacobiTheta₂_term n ((1 / 2 : ℂ) / τ) (-1 / τ) =
      ((Real.exp (-((2 * (n : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) : ℝ) : ℂ) := fun n ↦ by
    rw [jacobiTheta₂_term, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    simp only [τ]
    have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hx_c, hpi_c, Complex.I_ne_zero]
    ring
  have hodd :
      Summable fun k : ℕ ↦ Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
    refine (summable_odd_pow_mul_exp_neg_sq 0 (c := Real.pi ^ 2 / (8 * x ^ 2))
      (by positivity)).congr fun k ↦ ?_
    simp only [pow_zero, one_mul]
    congr 1
    ring
  have hRHS_eq :
      Complex.exp (-Real.pi * Complex.I * (1 / 2 : ℂ) ^ 2 / τ) *
        jacobiTheta₂ ((1 / 2 : ℂ) / τ) (-1 / τ) =
      ((2 * ∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) : ℝ) :
        ℂ) := by
    rw [jacobiTheta₂, ← tsum_mul_left]
    have htsum_c :
        (∑' n : ℤ, Complex.exp (-Real.pi * Complex.I * (1 / 2 : ℂ) ^ 2 / τ) *
          jacobiTheta₂_term n ((1 / 2 : ℂ) / τ) (-1 / τ)) =
        ((∑' n : ℤ, Real.exp (-((2 * (n : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) : ℝ) :
          ℂ) := by
      rw [Complex.ofReal_tsum]
      exact tsum_congr hexp_term
    rw [htsum_c]
    congr 1
    let g : ℤ → ℝ := fun n ↦
      Real.exp (-((2 * (n : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2))
    have hg_pos : (fun k : ℕ ↦ g ((k : ℤ) + 1)) =
        fun k : ℕ ↦ Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
      ext k; simp only [g]; congr 2; push_cast; ring
    have hg_neg : (fun k : ℕ ↦ g (-((k : ℤ) + 1))) =
        fun k : ℕ ↦
          Real.exp (-((2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
      ext k; simp only [g]; congr 2; push_cast; ring
    have hg0 : g 0 = Real.exp (-((2 * ((0 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
      simp only [g]; congr 2; norm_num
    have hsum_pos : Summable (fun k : ℕ ↦ g ((k : ℤ) + 1)) := by simpa [hg_pos] using hodd
    have hsum_neg : Summable (fun k : ℕ ↦ g (-((k : ℤ) + 1))) := by
      rw [hg_neg]
      exact ((summable_nat_add_iff 1).mpr hodd).congr fun k ↦ by push_cast; rfl
    rw [tsum_of_add_one_of_neg_add_one hsum_pos hsum_neg, hg_pos, hg_neg, hg0,
      add_assoc, ← hodd.tsum_eq_zero_add, two_mul]
  rw [hLHS, mul_assoc, hsqrt, hRHS_eq, ← Complex.ofReal_mul] at hfe
  have hreal := Complex.ofReal_injective hfe
  rw [hreal]
  have h2sqrt : √(Real.pi / 2) / x * 2 = √(2 * Real.pi) / x := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by positivity)
    field_simp [hx.ne', Real.sqrt_ne_zero'.mpr two_pos]
    nlinarith [hsq2]
  calc (√(Real.pi / 2) / x) *
        (2 * ∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)))
      = (√(Real.pi / 2) / x * 2) *
          ∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by ring
    _ = _ := by rw [h2sqrt]

/-- `kolmogorovCDF₂` agrees identically with `ProbabilityTheory.kolmogorovSmirnovCdf`. -/
theorem kolmogorovCDF₂_eq_kolmogorovSmirnovCdf (x : ℝ) :
    kolmogorovCDF₂ x = kolmogorovSmirnovCdf x :=
  (kolmogorovCDF₁_eq_kolmogorovCDF₂ x).symm.trans (kolmogorovCDF₁_eq_kolmogorovSmirnovCdf x)

/-! ### 2. Series Term Definitions for Kolmogorov PDF and Proposal Ratios -/

/-- The `k`-th term (`k ≥ 1`) in Section 2 Proposition 1:
`h_k(x) = (-1)^k * 4 * k² * x * exp (-2 * k² * x²)`. -/
noncomputable def derivSeriesTerm₁ (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * 4 * (k : ℝ) ^ 2 * x * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2)

/-- Unfolding lemma for `derivSeriesTerm₁`. -/
theorem derivSeriesTerm₁_def (k : ℕ) (x : ℝ) :
    derivSeriesTerm₁ k x =
      (-1 : ℝ) ^ k * 4 * (k : ℝ) ^ 2 * x * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2) := by
  rw [derivSeriesTerm₁]

/-- The `k`-th term (`k ≥ 1`) in Section 2 Proposition 2:
`h_k(x) = ((2k - 1)² π² / (4 x³)) * exp (-((2k - 1)² π²) / (8 x²))`. -/
noncomputable def derivSeriesTerm₂ (k : ℕ) (x : ℝ) : ℝ :=
  (2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 3) *
    Real.exp (-((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2))

/-- Unfolding lemma for `derivSeriesTerm₂`. -/
theorem derivSeriesTerm₂_def (k : ℕ) (x : ℝ) :
    derivSeriesTerm₂ k x =
      (2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 3) *
        Real.exp (-((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
  rw [derivSeriesTerm₂]

/-- First representation of the Kolmogorov probability density function (`x > 0`), totalized to
`0` for `x ≤ 0`: `λ₁(x) = 8 x ∑_{k=1}^∞ (-1)^{k-1} k² exp(-2 k² x²)`. -/
noncomputable def kolmogorovPDF₁ (x : ℝ) : ℝ :=
  if 0 < x then
    8 * x * ∑' k : ℕ, (-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)
  else 0

/-- Unfolding lemma for `kolmogorovPDF₁`. -/
theorem kolmogorovPDF₁_def (x : ℝ) :
    kolmogorovPDF₁ x =
      if 0 < x then
        8 * x *
          ∑' k : ℕ, (-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)
      else 0 := by rw [kolmogorovPDF₁]

/-- On `(0, ∞)`, `kolmogorovPDF₁` equals its series formula. -/
@[simp, grind =]
theorem kolmogorovPDF₁_of_pos {x : ℝ} (hx : 0 < x) :
    kolmogorovPDF₁ x =
      8 * x *
        ∑' k : ℕ, (-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2) := by
  rw [kolmogorovPDF₁_def, ite_eq_left hx]

/-- On `(-∞, 0]`, `kolmogorovPDF₁` is `0`. -/
@[simp, grind =]
theorem kolmogorovPDF₁_of_nonpos {x : ℝ} (hx : x ≤ 0) : kolmogorovPDF₁ x = 0 := by
  rw [kolmogorovPDF₁_def, ite_eq_right (not_lt.mpr hx)]

/-- Second representation of the Kolmogorov probability density function (`x > 0`), totalized to
`0` for `x ≤ 0`:
`λ₂(x) = (√(2π) / x²) ∑_{k=1}^∞ ((2k - 1)² π² / (4 x²) - 1) exp(-((2k - 1)² π²) / (8 x²))`. -/
noncomputable def kolmogorovPDF₂ (x : ℝ) : ℝ :=
  if 0 < x then
    (√(2 * Real.pi) / x ^ 2) *
      ∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2))
  else 0

/-- Unfolding lemma for `kolmogorovPDF₂`. -/
theorem kolmogorovPDF₂_def (x : ℝ) :
    kolmogorovPDF₂ x =
      if 0 < x then
        (√(2 * Real.pi) / x ^ 2) *
          ∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
            Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2))
      else 0 := by rw [kolmogorovPDF₂]

/-- On `(0, ∞)`, `kolmogorovPDF₂` takes its series formula. -/
@[simp, grind =]
theorem kolmogorovPDF₂_of_pos {x : ℝ} (hx : 0 < x) :
    kolmogorovPDF₂ x =
      (√(2 * Real.pi) / x ^ 2) *
        ∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
  rw [kolmogorovPDF₂_def, ite_eq_left hx]

/-- On `(-∞, 0]`, `kolmogorovPDF₂` is `0`. -/
@[simp, grind =]
theorem kolmogorovPDF₂_of_nonpos {x : ℝ} (hx : x ≤ 0) : kolmogorovPDF₂ x = 0 := by
  rw [kolmogorovPDF₂_def, ite_eq_right (not_lt.mpr hx)]

/-- The canonical Kolmogorov density on `ℝ` (`kolmogorovPDF₁`). -/
noncomputable def kolmogorovPDF (x : ℝ) : ℝ := kolmogorovPDF₁ x

/-- Unfolding lemma for `kolmogorovPDF`. -/
theorem kolmogorovPDF_def (x : ℝ) : kolmogorovPDF x = kolmogorovPDF₁ x := by rw [kolmogorovPDF]

/-- On `(-∞, 0]`, `kolmogorovPDF` is `0`. -/
@[simp, grind =]
theorem kolmogorovPDF_of_nonpos {x : ℝ} (hx : x ≤ 0) : kolmogorovPDF x = 0 :=
  kolmogorovPDF₁_of_nonpos hx

/-- `k`-th summand (`k ≥ 1`) in Proposition 3 (Inverse-Gamma upper tail):
`(-1)^{k-1} k² x^{α + 2} exp(-2 k² x² + β / x)`. -/
noncomputable def invGammaUpperTerm (α β : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k - 1) * (k : ℝ) ^ 2 * x ^ (α + 2) * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2 + β / x)

/-- Unfolding lemma for `invGammaUpperTerm`. -/
theorem invGammaUpperTerm_def (α β : ℝ) (k : ℕ) (x : ℝ) :
    invGammaUpperTerm α β k x =
      (-1 : ℝ) ^ (k - 1) * (k : ℝ) ^ 2 * x ^ (α + 2) *
        Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2 + β / x) := by rw [invGammaUpperTerm]

/-- `k`-th summand (`k ≥ 1`) in Proposition 4 (Inverse-Gamma lower tail):
`((2k - 1)² π² / (4 x²) - 1) x^{α - 1} exp(-((2k - 1)² π²) / (8 x²) + β / x)`. -/
noncomputable def invGammaLowerTerm (α β : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) * x ^ (α - 1) *
    Real.exp (-((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2) + β / x)

/-- Unfolding lemma for `invGammaLowerTerm`. -/
theorem invGammaLowerTerm_def (α β : ℝ) (k : ℕ) (x : ℝ) :
    invGammaLowerTerm α β k x =
      ((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) * x ^ (α - 1) *
        Real.exp (-((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2) + β / x) := by
  rw [invGammaLowerTerm]

/-- `k`-th summand (`k ≥ 1`) in Proposition 5 / 3.2.1 (Gamma upper tail):
`(-1)^{k-1} k² x^{2 - α} exp(-2 k² x² + β x)`. -/
noncomputable def gammaUpperTerm (α β : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k - 1) * (k : ℝ) ^ 2 * x ^ (2 - α) * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2 + β * x)

/-- Unfolding lemma for `gammaUpperTerm`. -/
theorem gammaUpperTerm_def (α β : ℝ) (k : ℕ) (x : ℝ) :
    gammaUpperTerm α β k x =
      (-1 : ℝ) ^ (k - 1) * (k : ℝ) ^ 2 * x ^ (2 - α) *
        Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2 + β * x) := by rw [gammaUpperTerm]

/-- `k`-th summand (`k ≥ 1`) in Proposition 6 / 3.2.2 (Gamma lower tail):
`((2k - 1)² π² / (4 x²) - 1) x^{-α - 1} exp(-((2k - 1)² π²) / (8 x²) + β x)`. -/
noncomputable def gammaLowerTerm (α β : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) * x ^ (-α - 1) *
    Real.exp (-((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2) + β * x)

/-- Unfolding lemma for `gammaLowerTerm`. -/
theorem gammaLowerTerm_def (α β : ℝ) (k : ℕ) (x : ℝ) :
    gammaLowerTerm α β k x =
      ((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) * x ^ (-α - 1) *
        Real.exp (-((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2) + β * x) := by
  rw [gammaLowerTerm]

/-! ### 3. Exponential Decay Limits, Leibniz Tail Bounds, and Uniform Convergence Helpers -/

/-- `x^a * exp(-c * x² + b * x) → 0` as `x → +∞` for any `a, b : ℝ` and `c > 0`. -/
theorem tendsto_rpow_mul_exp_neg_sq_add_mul_atTop (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x ^ a * Real.exp (-c * x ^ 2 + b * x)) atTop (𝓝 0) := by
  have hlog_dom :
      ∀ᶠ x : ℝ in atTop,
        ‖x ^ a * Real.exp (-c * x ^ 2 + b * x)‖ ≤ Real.exp (x * (|a| + b - c * x)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le a) (Real.exp_pos _).le),
      Real.rpow_def_of_pos hx_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hlog_le : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)
    have ha_le : Real.log x * a ≤ x * |a| := by
      calc Real.log x * a ≤ Real.log x * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) hlog_nn
        _ ≤ x * |a| := mul_le_mul_of_nonneg_right hlog_le (abs_nonneg a)
    linarith [show x * (|a| + b - c * x) = x * |a| + (-c * x ^ 2 + b * x) by ring]
  have hexp_lim : Tendsto (fun x : ℝ ↦ Real.exp (x * (|a| + b - c * x))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hlin : Tendsto (fun x : ℝ ↦ |a| + b - c * x) atTop atBot := by
      rw [show (fun x : ℝ ↦ |a| + b - c * x) = fun x ↦ -(c * x + -(|a| + b)) by ext x; ring]
      exact tendsto_neg_atTop_atBot.comp
        (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hc))
    exact tendsto_id.atTop_mul_atBot₀ hlin
  exact squeeze_zero_norm' hlog_dom hexp_lim

/-- `x^a * exp(-c * x² + b / x) → 0` as `x → +∞` for any `a, b : ℝ` and `c > 0`. -/
theorem tendsto_rpow_mul_exp_neg_sq_add_div_atTop (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x ^ a * Real.exp (-c * x ^ 2 + b / x)) atTop (𝓝 0) := by
  have hle :
      ∀ᶠ x : ℝ in atTop,
        ‖x ^ a * Real.exp (-c * x ^ 2 + b / x)‖ ≤
          Real.exp |b| * (x ^ a * Real.exp (-c * x ^ 2 + 0 * x)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le a) (Real.exp_pos _).le)]
    calc x ^ a * Real.exp (-c * x ^ 2 + b / x)
        ≤ x ^ a * Real.exp (-c * x ^ 2 + |b|) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hx_pos.le a)
          have hdiv : b / x ≤ |b| := by
            rw [div_le_iff₀ hx_pos]
            calc b ≤ |b| := le_abs_self b
              _ = |b| * 1 := (mul_one _).symm
              _ ≤ |b| * x := mul_le_mul_of_nonneg_left hx (abs_nonneg b)
          linarith
      _ = Real.exp |b| * (x ^ a * Real.exp (-c * x ^ 2 + 0 * x)) := by
          rw [Real.exp_add]; ring_nf
  refine squeeze_zero_norm' hle ?_
  simpa using (tendsto_rpow_mul_exp_neg_sq_add_mul_atTop a 0 hc).const_mul (Real.exp |b|)

/-- `x^a * exp(-c / x² + b / x) → 0` as `x → 0⁺` for any `a, b : ℝ` and `c > 0`. -/
theorem tendsto_rpow_mul_exp_neg_div_sq_add_div_nhdsGT (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x ^ a * Real.exp (-c / x ^ 2 + b / x)) (𝓝[>] 0) (𝓝 0) := by
  have hsub := (tendsto_rpow_mul_exp_neg_sq_add_mul_atTop (-a) b hc).comp
    tendsto_inv_nhdsGT_zero
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp only [Function.comp_apply]
  rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]
  congr 2; ring

/-- `x^a * exp(-c / x² + b * x) → 0` as `x → 0⁺` for any `a, b : ℝ` and `c > 0`. -/
theorem tendsto_rpow_mul_exp_neg_div_sq_add_mul_nhdsGT (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x ^ a * Real.exp (-c / x ^ 2 + b * x)) (𝓝[>] 0) (𝓝 0) := by
  have hsub := (tendsto_rpow_mul_exp_neg_sq_add_div_atTop (-a) b hc).comp
    tendsto_inv_nhdsGT_zero
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp only [Function.comp_apply]
  rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv, div_inv_eq_mul]
  congr 2; ring

/-- For `x > 0`, `u ↦ u² exp(-2 u² x²)` is strictly decreasing on `[1 / (x √2), ∞)`. -/
theorem strictAntiOn_sq_mul_exp_neg_sq {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (fun u : ℝ ↦ u ^ 2 * Real.exp (-2 * u ^ 2 * x ^ 2))
      (Ici (1 / (x * √2))) := by
  have hderiv : ∀ u ∈ Ici (1 / (x * √2)),
      HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.exp (-2 * t ^ 2 * x ^ 2))
        (2 * u * (1 - 2 * u ^ 2 * x ^ 2) * Real.exp (-2 * u ^ 2 * x ^ 2)) u := fun u _ ↦ by
    have hp1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    have hexp_arg : HasDerivAt (fun t : ℝ ↦ -2 * t ^ 2 * x ^ 2) (-4 * u * x ^ 2) u := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      convert (hsq.const_mul (-2)).mul_const (x ^ 2) using 1
      ring
    convert hp1.mul (hexp_arg.exp) using 1
    ring_nf
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
  · fun_prop
  · intro u hu
    have hu_int : u ∈ interior (Ici (1 / (x * √2))) := hu
    rw [interior_Ici] at hu
    have hu_pos : 1 / (x * √2) < u := hu
    have h1_lt : 1 < 2 * u ^ 2 * x ^ 2 := by
      have hpos_d : 0 < x * √2 := mul_pos hx (Real.sqrt_pos.mpr two_pos)
      have hmul : 1 < u * (x * √2) := (div_lt_iff₀ hpos_d).mp hu_pos
      have hsq := sq_lt_sq' (by linarith) hmul
      rw [one_pow, mul_pow, mul_pow, Real.sq_sqrt two_pos.le] at hsq
      linarith
    have hu0 : 0 < u := lt_trans (by positivity) hu_pos
    rw [(hderiv u (interior_subset hu_int)).deriv]
    have hfac : 1 - 2 * u ^ 2 * x ^ 2 < 0 := by linarith
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hfac) (Real.exp_pos _)

/-- **Leibniz tail bound for `k² exp(-2 k² x²)`**: for `x₀ > 0` and any `c : ℝ → ℝ` nonnegative on
`[x₀, ∞)`, there is `N : ℕ` such that for all `n ≥ N` and `x ≥ x₀`, the alternating series tail
is bounded by `c x * (n + 1)² * exp(-2 * (n + 1)² * x²)`. -/
theorem alternating_leibniz_tail_bound {c : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hc : ∀ x ≥ x₀, 0 ≤ c x) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ≥ x₀,
      |∑' k : ℕ, (-1 : ℝ) ^ k *
          (c x * ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)) -
        ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k *
          (c x * ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2))| ≤
        c x * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * ((n : ℝ) + 1) ^ 2 * x ^ 2) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x₀ * √2))
  refine ⟨N, fun n hn x hx ↦ ?_⟩
  let a : ℕ → ℝ := fun k ↦ c x * ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hN_le : 1 / (x * √2) ≤ (N : ℝ) + 1 := by
    have h1 : 1 / (x * √2) ≤ 1 / (x₀ * √2) :=
      one_div_le_one_div_of_le (mul_pos hx₀ (Real.sqrt_pos.mpr two_pos))
        (mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg 2))
    linarith
  have ha_anti : Antitone (fun m : ℕ ↦ a (m + N)) := by
    intro m₁ m₂ hm
    dsimp only [a]
    have hmono := (strictAntiOn_sq_mul_exp_neg_sq hx_pos).antitoneOn
    have hm1 : 1 / (x * √2) ≤ ((m₁ + N : ℕ) : ℝ) + 1 := by
      have : (N : ℝ) ≤ ((m₁ + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N m₁
      linarith
    have hm2 : 1 / (x * √2) ≤ ((m₂ + N : ℕ) : ℝ) + 1 := by
      have : (N : ℝ) ≤ ((m₂ + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N m₂
      linarith
    have hle : ((m₁ + N : ℕ) : ℝ) + 1 ≤ ((m₂ + N : ℕ) : ℝ) + 1 := by
      have : m₁ + N ≤ m₂ + N := Nat.add_le_add_right hm N
      exact_mod_cast Nat.add_le_add_right this 1
    have hsub := hmono hm1 hm2 hle
    push_cast at hsub ⊢
    rw [mul_assoc (c x), mul_assoc (c x)]
    exact mul_le_mul_of_nonneg_left hsub (hc x hx)
  have ha_sum : Summable (fun m : ℕ ↦ a (m + N)) := by
    have hbase := (summable_pow_mul_exp_neg_sq 2 (c := 2 * x ^ 2) (by positivity)).mul_left (c x)
    refine ((summable_nat_add_iff N).mpr hbase).congr fun m ↦ ?_
    dsimp only [a]
    push_cast
    ring_nf
  have hsum_full : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * a k) := by
    have hbase := (summable_pow_mul_exp_neg_sq 2 (c := 2 * x ^ 2) (by positivity)).mul_left (c x)
    refine hbase.of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (mul_nonneg (mul_nonneg (hc x hx) (by positivity)) (Real.exp_pos _).le)]
    exact le_of_eq (by ring_nf)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsplit_tsum :
      (∑' k : ℕ, (-1 : ℝ) ^ k * a k) =
        (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k) +
          (-1 : ℝ) ^ N * ∑' j : ℕ, (-1 : ℝ) ^ j * a (j + N) := by
    rw [← hsum_full.sum_add_tsum_nat_add N]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [pow_add]; ring
  have hsplit_fin :
      (∑ k ∈ Finset.range (m + N), (-1 : ℝ) ^ k * a k) =
        (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k) +
          (-1 : ℝ) ^ N * ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * a (j + N) := by
    rw [add_comm m N, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_comm N j, pow_add]; ring
  rw [hsplit_tsum, hsplit_fin, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul]
  simpa [a] using alternating_series_error_bound (fun j ↦ a (j + N)) ha_anti ha_sum m

/-- Deduce `TendstoUniformlyOn` from an eventually uniform tail bound `B n → 0`. -/
theorem tendstoUniformlyOn_of_tail_bound {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {s : Set ℝ} {B : ℕ → ℝ}
    (hB : Tendsto B atTop (𝓝 0)) (hbd : ∀ᶠ n in atTop, ∀ x ∈ s, |F n x - g x| ≤ B n) :
    TendstoUniformlyOn F g atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hbd, hB.eventually (gt_mem_nhds hε)] with n hn hBn x hx
  rw [Real.dist_eq, abs_sub_comm]
  exact (hn x hx).trans_lt hBn

/-- Moore–Osgood limit interchange at `+∞` for uniformly convergent series on `[x₀, ∞)`. -/
theorem tendsto_tsum_of_tendstoUniformlyOn_Ici {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {x₀ : ℝ}
    (hunif : TendstoUniformlyOn (fun n x ↦ ∑ k ∈ Finset.range n, f k x) g atTop (Ici x₀))
    (hlim : ∀ k : ℕ, Tendsto (f k) atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 0) := by
  have hunif_filter :
      TendstoUniformlyOnFilter (fun n x ↦ ∑ k ∈ Finset.range n, f k x) g atTop atTop :=
    hunif.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr (Ici_mem_atTop x₀))
  refine hunif_filter.tendsto_of_eventually_tendsto (L := fun _ ↦ 0)
    (Eventually.of_forall fun n ↦ ?_) tendsto_const_nhds
  simpa using tendsto_finsetSum (Finset.range n) fun k _ ↦ hlim k

/-- Moore–Osgood limit interchange at `0⁺` for uniformly convergent series on `(0, x₀]`. -/
theorem tendsto_tsum_of_tendstoUniformlyOn_Ioc {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {x₀ : ℝ}
    (hx₀ : 0 < x₀)
    (hunif : TendstoUniformlyOn (fun n x ↦ ∑ k ∈ Finset.range n, f k x) g atTop (Ioc 0 x₀))
    (hlim : ∀ k : ℕ, Tendsto (f k) (𝓝[>] 0) (𝓝 0)) :
    Tendsto g (𝓝[>] 0) (𝓝 0) := by
  have hmem : Ioc 0 x₀ ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hx₀
  have hunif_filter :
      TendstoUniformlyOnFilter (fun n x ↦ ∑ k ∈ Finset.range n, f k x) g atTop (𝓝[>] 0) :=
    hunif.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr hmem)
  refine hunif_filter.tendsto_of_eventually_tendsto (L := fun _ ↦ 0)
    (Eventually.of_forall fun n ↦ ?_) tendsto_const_nhds
  simpa using tendsto_finsetSum (Finset.range n) fun k _ ↦ hlim k

/-- **Eq. (1)** of Section 2: termwise derivative of `(-1)^{k-1} exp(-2 k² x²)`. -/
theorem hasDerivAt_kolmogorovTerm₁ (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ (k - 1) * Real.exp (-2 * (k : ℝ) ^ 2 * y ^ 2))
      (derivSeriesTerm₁ k x) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ -2 * (k : ℝ) ^ 2 * y ^ 2) (-4 * (k : ℝ) ^ 2 * x) x := by
    convert ((hasDerivAt_pow 2 x).const_mul (-2 * (k : ℝ) ^ 2)) using 1
    ring
  convert harg.exp.const_mul ((-1 : ℝ) ^ (k - 1)) using 1
  rw [derivSeriesTerm₁_def]
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- **Eq. (2)** of Section 2: termwise derivative of `exp(-(2k - 1)² π² / (8 x²))` for `x ≠ 0`. -/
theorem hasDerivAt_kolmogorovTerm₂ (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (8 * y ^ 2)))
      (derivSeriesTerm₂ k x) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (-2 : ℤ)) ((-2 : ℤ) * x ^ (-3 : ℤ)) x :=
    hasDerivAt_zpow (-2) x (Or.inl hx)
  have hexp := (hpow.const_mul (-((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2) / 8)).exp
  have hfn :
      (fun y : ℝ ↦ Real.exp (-((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2) / 8 * y ^ (-2 : ℤ))) =
        fun y : ℝ ↦ Real.exp (-((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (8 * y ^ 2)) := by
    ext y; congr 1; rw [zpow_neg, zpow_two]; ring
  rw [hfn] at hexp
  convert hexp using 1
  rw [derivSeriesTerm₂_def, show (-2 : ℤ) * x ^ (-3 : ℤ) = (-2 : ℝ) * (x ^ 3)⁻¹ by
    rw [zpow_neg]; norm_cast, zpow_neg, zpow_two]
  ring_nf

end Papers.arxiv_2208_13598
