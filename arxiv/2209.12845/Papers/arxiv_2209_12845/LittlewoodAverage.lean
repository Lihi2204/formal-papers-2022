module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Washington, "Sums of Powers of
   Primes II", arXiv:2209.12845, https://arxiv.org/abs/2209.12845, DOI:
   https://doi.org/10.1007/s11139-024-00917-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2209_12845.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFiniteHeight
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import Papers.arxiv_2209_12845.ExplicitFormula
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Smoothed Average of $\psi_k(u) - u^{k+1}/(k+1)$ (`Lemma \ref{Lemma6}`)

This module formalizes `Lemma \ref{Lemma6}` (`main.tex:258–265`) of Lawrence C. Washington,
*"Sums of Powers of Primes II"* (`arXiv:2209.12845`), expressing the logarithmic-interval average
$$\frac{1}{(e^{\delta} - e^{-\delta}) x} \int_{e^{-\delta} x}^{e^{\delta} x}
  \left(\psi_k(u) - \frac{u^{k+1}}{k+1}\right) du$$
under the Riemann Hypothesis uniformly for $x \ge 4$ and $\frac{1}{2x} \le \delta \le \frac{1}{2}$
as the oscillatory zero sum
$$-2 x^{k + 1/2} \sum_{\gamma > 0} \frac{\sin(\gamma \delta)}{\gamma \delta}
  \frac{\sin(\gamma \log x)}{\gamma} + O_k(x^{k + 1/2})$$
for $k \ge -1/2$ (`lemma6_smoothed_psiPow`), together with the general $k > -1$ form
with remainder $O_k(x^{k + 1/2} + 1)$ (`lemma6_smoothed_psiPow_general`) and the exact
constant-$s=0$-residue form for $-1 < k < 0$ (`exists_bound_smoothed_psiPow_sub_residue_const`).

## Main declarations

- `Papers.arxiv_2209_12845.exists_bound_smoothed_psiPow_sub_residue_const`: uniform RH smoothed
  average formula for $-1 < k < 0$ with the exact $s = 0$ residue constant $-(\zeta'/\zeta)(-k)$
  separated and remainder $O_k(x^{k + 1/2})$.
- `Papers.arxiv_2209_12845.lemma6_smoothed_psiPow_general`: uniform RH explicit average formula
  for $\psi_k(u) - u^{k+1}/(k+1)$ on $[e^{-\delta} x, e^{\delta} x]$ with remainder
  $O_k(x^{k + 1/2} + 1)$ for all $k > -1$.
- `Papers.arxiv_2209_12845.lemma6_smoothed_psiPow`: uniform RH explicit average formula for
  $\psi_k(u) - u^{k+1}/(k+1)$ on $[e^{-\delta} x, e^{\delta} x]$ (`Lemma \ref{Lemma6}`) for
  $k \ge -1/2$.

## Source correspondence

- `main.tex` (lines 258–265, `Lemma \ref{Lemma6}`):
  `lemma6_smoothed_psiPow`, `lemma6_smoothed_psiPow_general`,
  `exists_bound_smoothed_psiPow_sub_residue_const`.

## Formalization notes

See `Papers/arxiv_2209_12845/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2209_12845/Errata.lean` (`not_lemma6_bound_of_logDeriv_ne_zero`,
`counterexample_lemma6_neg_three_quarters`) for why the $s = 0$ residue contribution
$-(\zeta'/\zeta)(-k)$ is $O(1)$ rather than $O(x^{k + 1/2})$ when $-1 < k < -1/2$.
-/

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2209_12845

@[expose] public section

/-! ### 1. Elementary Exponential and Hyperbolic Bounds on `(0, 1/2]` -/

private lemma exp_sub_exp_neg_ge_two_mul {δ : ℝ} (hδ : 0 ≤ δ) :
    2 * δ ≤ Real.exp δ - Real.exp (-δ) := by
  have hsum := Real.sum_le_exp_of_nonneg hδ 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hsum
  have hpos : 0 < 1 + δ + δ ^ 2 / 2 := by positivity
  have hinv : Real.exp (-δ) ≤ (1 + δ + δ ^ 2 / 2)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos hsum
  have hrecip : (1 + δ + δ ^ 2 / 2)⁻¹ ≤ 1 - δ + δ ^ 2 / 2 := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    have hprod : (1 + δ + δ ^ 2 / 2) * (1 - δ + δ ^ 2 / 2) = 1 + δ ^ 4 / 4 := by ring
    linarith [show 0 ≤ δ ^ 4 / 4 by positivity]
  linarith

private lemma abs_exp_mul_sub_exp_neg_mul_le (α : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    |Real.exp (δ * α) - Real.exp (-(δ * α))| ≤ 2 * |α| * Real.exp (|α| / 2) * δ := by
  have hsub_le : -(δ * |α|) ≤ δ * |α| := by nlinarith [abs_nonneg α]
  have ha_lo : -(δ * |α|) ≤ δ * α := by
    have h1 : -|α| ≤ α := neg_abs_le α
    nlinarith
  have ha_hi : δ * α ≤ δ * |α| := mul_le_mul_of_nonneg_left (le_abs_self α) hδ0
  have hna_lo : -(δ * |α|) ≤ -(δ * α) := by linarith
  have hna_hi : -(δ * α) ≤ δ * |α| := by linarith
  have hderiv : ∀ t ∈ Set.Icc (-(δ * |α|)) (δ * |α|),
      HasDerivWithinAt Real.exp (Real.exp t) (Set.Icc (-(δ * |α|)) (δ * |α|)) t :=
    fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (-(δ * |α|)) (δ * |α|),
      ‖Real.exp t‖ ≤ Real.exp (|α| / 2) := by
    intro t ht
    rw [Real.norm_of_nonneg (Real.exp_pos t).le]
    refine Real.exp_le_exp.mpr (ht.2.trans ?_)
    nlinarith [abs_nonneg α]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc _ _) ⟨ha_lo, ha_hi⟩ ⟨hna_lo, hna_hi⟩
  rw [Real.norm_eq_abs, abs_sub_comm] at hmvt
  have hdist : ‖-(δ * α) - δ * α‖ = 2 * |α| * δ := by
    rw [Real.norm_eq_abs, show -(δ * α) - δ * α = -(2 * α * δ) by ring, abs_neg, abs_mul,
      abs_mul, abs_of_pos two_pos, abs_of_nonneg hδ0]
  rw [hdist] at hmvt
  linarith [show Real.exp (|α| / 2) * (2 * |α| * δ) = 2 * |α| * Real.exp (|α| / 2) * δ by ring]

private lemma abs_exp_mul_add_exp_neg_mul_sub_two_le (α : ℝ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    |Real.exp (δ * α) + Real.exp (-(δ * α)) - 2| ≤ α ^ 2 * Real.exp (|α| / 2) * δ ^ 2 := by
  have hsq : Real.exp (δ * α) + Real.exp (-(δ * α)) - 2 =
      (Real.exp (δ * (α / 2)) - Real.exp (-(δ * (α / 2)))) ^ 2 := by
    have h1 : Real.exp (δ * α) = Real.exp (δ * (α / 2)) * Real.exp (δ * (α / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(δ * α)) = Real.exp (-(δ * (α / 2))) * Real.exp (-(δ * (α / 2))) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (δ * (α / 2)) * Real.exp (-(δ * (α / 2))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h1, h2]; linarith
  rw [hsq, abs_pow]
  have hlin := abs_exp_mul_sub_exp_neg_mul_le (α / 2) hδ0 hδ1
  have habs_half : |α / 2| = |α| / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  rw [habs_half] at hlin
  have hlin' : |Real.exp (δ * (α / 2)) - Real.exp (-(δ * (α / 2)))| ≤
      |α| * Real.exp (|α| / 4) * δ := by
    have harg : |α| / 2 / 2 = |α| / 4 := by ring
    linarith [show 2 * (|α| / 2) * Real.exp (|α| / 2 / 2) * δ =
      |α| * Real.exp (|α| / 4) * δ by rw [harg]; ring]
  have hexp_sq : Real.exp (|α| / 4) ^ 2 = Real.exp (|α| / 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc |Real.exp (δ * (α / 2)) - Real.exp (-(δ * (α / 2)))| ^ 2
      ≤ (|α| * Real.exp (|α| / 4) * δ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hlin' 2
    _ = |α| ^ 2 * Real.exp (|α| / 4) ^ 2 * δ ^ 2 := by ring
    _ = α ^ 2 * Real.exp (|α| / 2) * δ ^ 2 := by rw [sq_abs, hexp_sq]

private lemma exp_sub_exp_neg_sub_two_mul_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    Real.exp δ - Real.exp (-δ) - 2 * δ ≤ Real.exp (1 / 2) * δ ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) δ,
      HasDerivWithinAt f (Real.exp t + Real.exp (-t) - 2) (Set.Icc (0 : ℝ) δ) t := by
    intro t _
    have hd1 := Real.hasDerivAt_exp t
    have hd2 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have hd3 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have hd : HasDerivAt f (Real.exp t + Real.exp (-t) - 2) t := by
      convert (hd1.sub hd2).sub hd3 using 1
      · ext x; simp [f, sub_eq_add_neg, add_assoc]
      · ring
    exact hd.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) δ,
      ‖Real.exp t + Real.exp (-t) - 2‖ ≤ Real.exp (1 / 2) * δ := by
    intro t ht
    have ht1 : t ≤ 1 / 2 := ht.2.trans hδ1
    have h1 := abs_exp_mul_add_exp_neg_mul_sub_two_le 1 ht.1 ht1
    simp only [mul_one, one_pow, abs_one, one_mul] at h1
    rw [Real.norm_eq_abs]
    have htsq : t ^ 2 ≤ δ := (by nlinarith [ht.1] : t ^ 2 ≤ t).trans ht.2
    exact h1.trans (mul_le_mul_of_nonneg_left htsq (Real.exp_pos _).le)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc 0 δ) ⟨le_rfl, hδ0⟩ ⟨hδ0, le_rfl⟩
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg hδ0] at hmvt
  exact (le_abs_self _).trans (hmvt.trans (by nlinarith [Real.exp_pos (1 / 2)]))

private lemma abs_exp_cosh_ratio_sub_inv_le (α : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    |(Real.exp (δ * α) + Real.exp (-(δ * α))) / (Real.exp δ - Real.exp (-δ)) - δ⁻¹| ≤
      (α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) / 2 := by
  have hsinh_ge : 2 * δ ≤ Real.exp δ - Real.exp (-δ) := exp_sub_exp_neg_ge_two_mul hδ0.le
  have hsinh_pos : 0 < Real.exp δ - Real.exp (-δ) := by linarith
  have hdiff_eq : (Real.exp (δ * α) + Real.exp (-(δ * α))) / (Real.exp δ - Real.exp (-δ)) - δ⁻¹ =
      ((Real.exp (δ * α) + Real.exp (-(δ * α)) - 2) * δ -
        (Real.exp δ - Real.exp (-δ) - 2 * δ)) / ((Real.exp δ - Real.exp (-δ)) * δ) := by
    field_simp [hsinh_pos.ne', hδ0.ne']; ring
  rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hsinh_pos hδ0)]
  have hnum1 := abs_exp_mul_add_exp_neg_mul_sub_two_le α hδ0.le hδ1
  have hnum2_nn : 0 ≤ Real.exp δ - Real.exp (-δ) - 2 * δ := by linarith
  have hnum2_le := exp_sub_exp_neg_sub_two_mul_le hδ0.le hδ1
  have hnum : |(Real.exp (δ * α) + Real.exp (-(δ * α)) - 2) * δ -
      (Real.exp δ - Real.exp (-δ) - 2 * δ)| ≤
      (α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) * δ ^ 2 := by
    calc |(Real.exp (δ * α) + Real.exp (-(δ * α)) - 2) * δ -
            (Real.exp δ - Real.exp (-δ) - 2 * δ)|
        ≤ |(Real.exp (δ * α) + Real.exp (-(δ * α)) - 2) * δ| +
            |Real.exp δ - Real.exp (-δ) - 2 * δ| := abs_sub _ _
      _ ≤ (α ^ 2 * Real.exp (|α| / 2) * δ ^ 2) * δ + Real.exp (1 / 2) * δ ^ 2 := by
          rw [abs_mul, abs_of_pos hδ0, abs_of_nonneg hnum2_nn]
          exact add_le_add (mul_le_mul_of_nonneg_right hnum1 hδ0.le) hnum2_le
      _ ≤ (α ^ 2 * Real.exp (|α| / 2) * δ ^ 2) * 1 + Real.exp (1 / 2) * δ ^ 2 := by
          have : δ ≤ 1 := by linarith
          gcongr
      _ = (α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) * δ ^ 2 := by ring
  have hden : 2 * δ ^ 2 ≤ (Real.exp δ - Real.exp (-δ)) * δ := by nlinarith
  calc |(Real.exp (δ * α) + Real.exp (-(δ * α)) - 2) * δ -
          (Real.exp δ - Real.exp (-δ) - 2 * δ)| / ((Real.exp δ - Real.exp (-δ)) * δ)
      ≤ ((α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) * δ ^ 2) / (2 * δ ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) / 2 := by
        field_simp [hδ0.ne']

/-! ### 2. Pointwise Zero-Term Approximation on the Critical Line -/

private lemma exp_complex_sub_exp_neg_eq (δ α γ : ℝ) :
    Complex.exp ((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)) -
      Complex.exp (-((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I))) =
    (((Real.exp (δ * α) - Real.exp (-(δ * α))) * Real.cos (γ * δ) : ℝ) : ℂ) +
      (((Real.exp (δ * α) + Real.exp (-(δ * α))) * Real.sin (γ * δ) : ℝ) : ℂ) * I := by
  have h1 : (δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I) =
      ((δ * α : ℝ) : ℂ) + ((γ * δ : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1, show -(((δ * α : ℝ) : ℂ) + ((γ * δ : ℝ) : ℂ) * I) =
    ((-(δ * α) : ℝ) : ℂ) + ((-(γ * δ) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_add_mul_I, Complex.exp_add_mul_I, ← Complex.ofReal_exp,
    ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma norm_zero_factor_sub_approx_le (α γ δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ‖(((Real.exp δ - Real.exp (-δ)) : ℝ) : ℂ)⁻¹ *
        (Complex.exp ((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)) -
          Complex.exp (-((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)))) -
      ((Real.sin (γ * δ) / δ : ℝ) : ℂ) * I‖ ≤
      |α| * Real.exp (|α| / 2) + (α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) / 2 := by
  have hsinh_ge : 2 * δ ≤ Real.exp δ - Real.exp (-δ) := exp_sub_exp_neg_ge_two_mul hδ0.le
  have hsinh_pos : 0 < Real.exp δ - Real.exp (-δ) := by linarith
  rw [exp_complex_sub_exp_neg_eq]
  set s := Real.exp δ - Real.exp (-δ)
  have hsplit : ((s : ℂ)⁻¹) *
      ((((Real.exp (δ * α) - Real.exp (-(δ * α))) * Real.cos (γ * δ) : ℝ) : ℂ) +
        (((Real.exp (δ * α) + Real.exp (-(δ * α))) * Real.sin (γ * δ) : ℝ) : ℂ) * I) -
      ((Real.sin (γ * δ) / δ : ℝ) : ℂ) * I =
    ((((Real.exp (δ * α) - Real.exp (-(δ * α))) / s * Real.cos (γ * δ) : ℝ) : ℂ)) +
      ((((Real.exp (δ * α) + Real.exp (-(δ * α))) / s - δ⁻¹) * Real.sin (γ * δ) : ℝ) : ℂ) * I := by
    rw [← Complex.ofReal_inv]
    push_cast; ring
  rw [hsplit]
  have hre_bd : |((Real.exp (δ * α) - Real.exp (-(δ * α))) / s * Real.cos (γ * δ))| ≤
      |α| * Real.exp (|α| / 2) := by
    rw [abs_mul, abs_div, abs_of_pos hsinh_pos]
    have h1 := abs_exp_mul_sub_exp_neg_mul_le α hδ0.le hδ1
    have hcos : |Real.cos (γ * δ)| ≤ 1 := Real.abs_cos_le_one _
    calc |Real.exp (δ * α) - Real.exp (-(δ * α))| / s * |Real.cos (γ * δ)|
        ≤ (2 * |α| * Real.exp (|α| / 2) * δ) / (2 * δ) * 1 := by
          gcongr
      _ = |α| * Real.exp (|α| / 2) := by field_simp [hδ0.ne']
  have him_bd : |((Real.exp (δ * α) + Real.exp (-(δ * α))) / s - δ⁻¹) * Real.sin (γ * δ)| ≤
      (α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) / 2 := by
    rw [abs_mul]
    have h1 := abs_exp_cosh_ratio_sub_inv_le α hδ0 hδ1
    have hsin : |Real.sin (γ * δ)| ≤ 1 := Real.abs_sin_le_one _
    calc |(Real.exp (δ * α) + Real.exp (-(δ * α))) / s - δ⁻¹| * |Real.sin (γ * δ)|
        ≤ ((α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) / 2) * 1 := by gcongr
      _ = (α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) / 2 := mul_one _
  calc ‖(((Real.exp (δ * α) - Real.exp (-(δ * α))) / s * Real.cos (γ * δ) : ℝ) : ℂ) +
          ((((Real.exp (δ * α) + Real.exp (-(δ * α))) / s - δ⁻¹) * Real.sin (γ * δ) : ℝ) : ℂ) * I‖
      ≤ ‖(((Real.exp (δ * α) - Real.exp (-(δ * α))) / s * Real.cos (γ * δ) : ℝ) : ℂ)‖ +
          ‖((((Real.exp (δ * α) + Real.exp (-(δ * α))) / s - δ⁻¹) *
            Real.sin (γ * δ) : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ = |(Real.exp (δ * α) - Real.exp (-(δ * α))) / s * Real.cos (γ * δ)| +
          |((Real.exp (δ * α) + Real.exp (-(δ * α))) / s - δ⁻¹) * Real.sin (γ * δ)| := by
        simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul]
    _ ≤ |α| * Real.exp (|α| / 2) + (α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) / 2 :=
        add_le_add hre_bd him_bd

private lemma abs_re_zero_term_sub_sin_prod_le {k x δ : ℝ} (hx : 4 ≤ x)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {ρ : ℂ} (hρ_re : ρ.re = 1 / 2) (hρ_im : 1 ≤ ρ.im) :
    let α : ℝ := k + 3 / 2
    let C₀ : ℝ := |α| * Real.exp (|α| / 2) +
      (α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) / 2 +
      (2 * |α| + 1 + |α * (α - 1)|)
    |((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
        ((x : ℂ) ^ (ρ + (k : ℂ) + 1) *
          (Complex.exp ((δ : ℂ) * (ρ + (k : ℂ) + 1)) -
            Complex.exp (-((δ : ℂ) * (ρ + (k : ℂ) + 1)))) /
          ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))).re -
      x ^ (k + 1 / 2 : ℝ) *
        ((Real.sin (ρ.im * δ) / (ρ.im * δ)) * (Real.sin (ρ.im * Real.log x) / ρ.im))| ≤
      C₀ * x ^ (k + 1 / 2 : ℝ) / ρ.im ^ 2 := by
  intro α C₀
  set γ : ℝ := ρ.im
  have hx_pos : 0 < x := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hρ_eq : ρ = (1 / 2 : ℂ) + (γ : ℂ) * I := by
    apply Complex.ext <;> simp [hρ_re, γ]
  have hρk1_eq : ρ + (k : ℂ) + 1 = (α : ℂ) + (γ : ℂ) * I := by
    rw [hρ_eq]; dsimp only [α]; push_cast; ring
  have hρk_eq : ρ + (k : ℂ) = ((α - 1 : ℝ) : ℂ) + (γ : ℂ) * I := by
    rw [hρ_eq]; dsimp only [α]; push_cast; ring
  have hcpow_split : (x : ℂ) ^ (ρ + (k : ℂ) + 1) =
      ((x ^ (k + 3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) := by
    rw [hρk1_eq, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
      ← Complex.ofReal_log hx_pos.le, Real.rpow_def_of_pos hx_pos, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1; dsimp only [α]; push_cast; ring
  have hx_pow_div : x⁻¹ * x ^ (k + 3 / 2 : ℝ) = x ^ (k + 1 / 2 : ℝ) := by
    have h1 : x ^ (k + 3 / 2 : ℝ) = x * x ^ (k + 1 / 2 : ℝ) := by
      have : x ^ (k + 3 / 2 : ℝ) = x ^ (1 + (k + 1 / 2)) := by congr 1; ring
      rw [this, Real.rpow_add hx_pos, Real.rpow_one]
    rw [h1]; field_simp [hx_pos.ne']
  set Z₁ : ℂ := (((Real.exp δ - Real.exp (-δ)) : ℝ) : ℂ)⁻¹ *
    (Complex.exp ((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)) -
      Complex.exp (-((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I))))
  set Z₁₀ : ℂ := ((Real.sin (γ * δ) / δ : ℝ) : ℂ) * I
  set D : ℂ := (((α - 1 : ℝ) : ℂ) + (γ : ℂ) * I) * ((α : ℂ) + (γ : ℂ) * I)
  set D₀ : ℂ := -((γ ^ 2 : ℝ) : ℂ)
  have hD_ne : D ≠ 0 := by
    intro hD
    rcases mul_eq_zero.mp hD with h1 | h2
    · have := congrArg Complex.im h1; simp at this; linarith
    · have := congrArg Complex.im h2; simp at this; linarith
  have hD₀_ne : D₀ ≠ 0 := by
    simp only [D₀, ne_eq, neg_eq_zero, Complex.ofReal_eq_zero]
    positivity
  have hD_norm_ge : γ ^ 2 ≤ ‖D‖ := by
    have h1 : γ ≤ ‖((α - 1 : ℝ) : ℂ) + (γ : ℂ) * I‖ := by
      simpa [abs_of_pos hγ_pos] using Complex.abs_im_le_norm (((α - 1 : ℝ) : ℂ) + (γ : ℂ) * I)
    have h2 : γ ≤ ‖(α : ℂ) + (γ : ℂ) * I‖ := by
      simpa [abs_of_pos hγ_pos] using Complex.abs_im_le_norm ((α : ℂ) + (γ : ℂ) * I)
    rw [norm_mul, sq]
    exact mul_le_mul h1 h2 hγ_pos.le (norm_nonneg _)
  have hD_diff : ‖D - D₀‖ ≤ (2 * |α| + 1 + |α * (α - 1)|) * γ := by
    have hdiff_eq : D - D₀ =
        ((((2 * α - 1) * γ : ℝ) : ℂ) * I) + ((α * (α - 1) : ℝ) : ℂ) := by
      dsimp only [D, D₀]; push_cast; ring_nf; rw [I_sq]; ring
    rw [hdiff_eq]
    calc ‖(((2 * α - 1) * γ : ℝ) : ℂ) * I + ((α * (α - 1) : ℝ) : ℂ)‖
        ≤ ‖(((2 * α - 1) * γ : ℝ) : ℂ) * I‖ + ‖((α * (α - 1) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |2 * α - 1| * γ + |α * (α - 1)| := by
          rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hγ_pos]
      _ ≤ (2 * |α| + 1) * γ + |α * (α - 1)| * γ := by
          have h2a : |2 * α - 1| ≤ 2 * |α| + 1 := by
            calc |2 * α - 1| ≤ |2 * α| + |1| := abs_sub _ _
              _ = 2 * |α| + 1 := by rw [abs_mul, abs_of_pos two_pos, abs_one]
          have h1γ : |α * (α - 1)| ≤ |α * (α - 1)| * γ :=
            le_mul_of_one_le_right (abs_nonneg _) hρ_im
          linarith [mul_le_mul_of_nonneg_right h2a hγ_pos.le]
      _ = (2 * |α| + 1 + |α * (α - 1)|) * γ := by ring
  have hZ₁₀_norm : ‖Z₁₀‖ ≤ γ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_div,
      abs_of_pos hδ0]
    have hsin_le : |Real.sin (γ * δ)| ≤ γ * δ :=
      (Real.abs_sin_le_abs (x := γ * δ)).trans_eq (abs_of_pos (mul_pos hγ_pos hδ0))
    calc |Real.sin (γ * δ)| / δ ≤ (γ * δ) / δ := div_le_div_of_nonneg_right hsin_le hδ0.le
      _ = γ := mul_div_cancel_right₀ γ hδ0.ne'
  have hZ₁_diff := norm_zero_factor_sub_approx_le α γ δ hδ0 hδ1
  have hquot_diff : ‖Z₁ / D - Z₁₀ / D₀‖ ≤ C₀ / γ ^ 2 := by
    have hdecomp : Z₁ / D - Z₁₀ / D₀ = (Z₁ - Z₁₀) / D + Z₁₀ * (D⁻¹ - D₀⁻¹) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
    have hinv_diff : D⁻¹ - D₀⁻¹ = (D₀ - D) / (D * D₀) := by
      field_simp [hD_ne, hD₀_ne]
    rw [hdecomp, hinv_diff]
    have hterm1 : ‖(Z₁ - Z₁₀) / D‖ ≤
        (|α| * Real.exp (|α| / 2) + (α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) / 2) /
          γ ^ 2 := by
      rw [norm_div]
      exact div_le_div₀ (by positivity) hZ₁_diff (sq_pos_of_pos hγ_pos) hD_norm_ge
    have hterm2 : ‖Z₁₀ * ((D₀ - D) / (D * D₀))‖ ≤ (2 * |α| + 1 + |α * (α - 1)|) / γ ^ 2 := by
      have hD₀_norm : ‖D₀‖ = γ ^ 2 := by simp [D₀]
      have hDD₀_norm : ‖D * D₀‖ = ‖D‖ * γ ^ 2 := by rw [norm_mul, hD₀_norm]
      rw [norm_mul, norm_div, norm_sub_rev, hDD₀_norm]
      calc ‖Z₁₀‖ * (‖D - D₀‖ / (‖D‖ * γ ^ 2))
          ≤ γ * (((2 * |α| + 1 + |α * (α - 1)|) * γ) / (γ ^ 2 * γ ^ 2)) := by
            gcongr
        _ = (2 * |α| + 1 + |α * (α - 1)|) / γ ^ 2 := by field_simp [hγ_pos.ne']
    calc ‖(Z₁ - Z₁₀) / D + Z₁₀ * ((D₀ - D) / (D * D₀))‖
        ≤ ‖(Z₁ - Z₁₀) / D‖ + ‖Z₁₀ * ((D₀ - D) / (D * D₀))‖ := norm_add_le _ _
      _ ≤ (|α| * Real.exp (|α| / 2) + (α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) / 2) /
            γ ^ 2 + (2 * |α| + 1 + |α * (α - 1)|) / γ ^ 2 := add_le_add hterm1 hterm2
      _ = C₀ / γ ^ 2 := by dsimp only [C₀]; ring
  have hmain_re :
      (Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) * (Z₁₀ / D₀)).re =
        (Real.sin (γ * δ) / (γ * δ)) * (Real.sin (γ * Real.log x) / γ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp only [Z₁₀, D₀]
    have hquot : ((Real.sin (γ * δ) / δ : ℝ) : ℂ) * I / -((γ ^ 2 : ℝ) : ℂ) =
        ((-(Real.sin (γ * δ) / (δ * γ ^ 2)) : ℝ) : ℂ) * I := by
      push_cast; field_simp [hγ_pos.ne', hδ0.ne']
    rw [hquot]
    have hmul : ((((Real.cos (γ * Real.log x) : ℝ) : ℂ) +
          ((Real.sin (γ * Real.log x) : ℝ) : ℂ) * I) *
          (((-(Real.sin (γ * δ) / (δ * γ ^ 2)) : ℝ) : ℂ) * I)) =
        (((Real.sin (γ * δ) / (δ * γ ^ 2)) * Real.sin (γ * Real.log x) : ℝ) : ℂ) +
          ((-(Real.cos (γ * Real.log x) * (Real.sin (γ * δ) / (δ * γ ^ 2))) : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp <;> ring
    rw [hmul]
    simp only [add_re, ofReal_re, ofReal_im, mul_re, I_re, I_im, mul_zero]
    field_simp [hγ_pos.ne', hδ0.ne']; ring
  have hlhs_eq : ((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
      ((x : ℂ) ^ (ρ + (k : ℂ) + 1) *
        (Complex.exp ((δ : ℂ) * (ρ + (k : ℂ) + 1)) -
          Complex.exp (-((δ : ℂ) * (ρ + (k : ℂ) + 1)))) /
        ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))).re =
      x ^ (k + 1 / 2 : ℝ) *
        (Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) * (Z₁ / D)).re := by
    rw [mul_inv, mul_comm ((Real.exp δ - Real.exp (-δ))⁻¹) x⁻¹, hcpow_split, hρk1_eq, hρk_eq]
    have hre_pull : (((((x ^ (k + 3 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I)) *
        (Complex.exp ((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)) -
          Complex.exp (-((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)))) / D)).re =
      x ^ (k + 3 / 2 : ℝ) * ((Real.exp δ - Real.exp (-δ)) *
        (Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) * (Z₁ / D)).re) := by
      have hsinh_ne : Real.exp δ - Real.exp (-δ) ≠ 0 :=
        (by linarith [exp_sub_exp_neg_ge_two_mul hδ0.le] : 0 < Real.exp δ - Real.exp (-δ)).ne'
      have hsinh_c : (((Real.exp δ - Real.exp (-δ) : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hsinh_ne
      dsimp only [Z₁]
      rw [← Complex.ofReal_inv]
      have h1 : (((x ^ (k + 3 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I)) *
          (Complex.exp ((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)) -
            Complex.exp (-((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)))) / D =
        ((x ^ (k + 3 / 2 : ℝ) * (Real.exp δ - Real.exp (-δ)) : ℝ) : ℂ) *
          (Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) *
            ((((Real.exp δ - Real.exp (-δ))⁻¹ : ℝ) : ℂ) *
              (Complex.exp ((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)) -
                Complex.exp (-((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)))) / D)) := by
        rw [Complex.ofReal_mul (x ^ (k + 3 / 2 : ℝ)), Complex.ofReal_inv]
        calc (((x ^ (k + 3 / 2 : ℝ) : ℝ) : ℂ) *
                Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I)) *
              (Complex.exp ((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)) -
                Complex.exp (-((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)))) / D
            = ((x ^ (k + 3 / 2 : ℝ) : ℝ) : ℂ) *
                (((Real.exp δ - Real.exp (-δ) : ℝ) : ℂ) *
                  (((Real.exp δ - Real.exp (-δ) : ℝ) : ℂ)⁻¹ *
                    (Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) *
                      (Complex.exp ((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)) -
                        Complex.exp (-((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)))) / D))) := by
              rw [← mul_assoc (((Real.exp δ - Real.exp (-δ) : ℝ) : ℂ)),
                mul_inv_cancel₀ hsinh_c, one_mul]; ring
          _ = (((x ^ (k + 3 / 2 : ℝ) : ℝ) : ℂ) * ((Real.exp δ - Real.exp (-δ) : ℝ) : ℂ)) *
                (Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) *
                  ((((Real.exp δ - Real.exp (-δ) : ℝ) : ℂ)⁻¹) *
                    (Complex.exp ((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)) -
                      Complex.exp (-((δ : ℂ) * ((α : ℂ) + (γ : ℂ) * I)))) / D)) := by ring
      rw [h1, Complex.re_ofReal_mul]
      ring
    rw [hre_pull]
    have hsinh_ne : Real.exp δ - Real.exp (-δ) ≠ 0 :=
      (by linarith [exp_sub_exp_neg_ge_two_mul hδ0.le] : 0 < Real.exp δ - Real.exp (-δ)).ne'
    calc x⁻¹ * (Real.exp δ - Real.exp (-δ))⁻¹ *
          (x ^ (k + 3 / 2 : ℝ) * ((Real.exp δ - Real.exp (-δ)) *
            (Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) * (Z₁ / D)).re))
        = (x⁻¹ * x ^ (k + 3 / 2 : ℝ)) *
            ((Real.exp δ - Real.exp (-δ))⁻¹ * (Real.exp δ - Real.exp (-δ))) *
            (Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) * (Z₁ / D)).re := by ring
      _ = x ^ (k + 1 / 2 : ℝ) *
            (Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) * (Z₁ / D)).re := by
          rw [hx_pow_div, inv_mul_cancel₀ hsinh_ne, mul_one]
  rw [hlhs_eq, ← hmain_re, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
  have hre_sub : |(Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) * (Z₁ / D)).re -
      (Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) * (Z₁₀ / D₀)).re| ≤ C₀ / γ ^ 2 := by
    rw [← Complex.sub_re, ← mul_sub]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hquot_diff
  calc x ^ (k + 1 / 2 : ℝ) *
        |(Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) * (Z₁ / D)).re -
          (Complex.exp (((γ * Real.log x : ℝ) : ℂ) * I) * (Z₁₀ / D₀)).re|
      ≤ x ^ (k + 1 / 2 : ℝ) * (C₀ / γ ^ 2) :=
        mul_le_mul_of_nonneg_left hre_sub (Real.rpow_nonneg hx_pos.le _)
    _ = C₀ * x ^ (k + 1 / 2 : ℝ) / γ ^ 2 := by ring

/-! ### 3. Residue Difference Bound at $s = 0$ and $s = -1$ -/

private lemma meromorphicAt_riemannZeta_any (s : ℂ) : MeromorphicAt riemannZeta s := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] s] fun z ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
    by_cases hs : s = 1
    · subst hs; filter_upwards [self_mem_nhdsWithin] with z hz; exact riemannZeta_eq_inv_sub_mul hz
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
  exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
    (differentiable_riemannZeta₁.analyticAt s).meromorphicAt).congr hgerm.symm

private lemma riemannZeta_ne_zero_of_re_le_zero_of_ne_neg_two_mul {w : ℂ}
    (hre : w.re ≤ 0) (hne : ∀ n : ℕ, w ≠ -2 * (n + 1)) : riemannZeta w ≠ 0 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [riemannZeta_zero]; norm_num
  have hfe := riemannZeta_one_sub (s := 1 - w)
    (fun n h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun h ↦ hw0 (sub_eq_self.mp h))
  rw [sub_sub_cancel] at hfe; rw [hfe]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_)
    (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  · rw [Complex.cpow_def_of_ne_zero
      (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
    exact Complex.exp_ne_zero _
  · exact Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  · rw [show (Real.pi : ℂ) * (1 - w) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * w / 2 by ring,
      Complex.cos_pi_div_two_sub, ne_eq, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hpiw : (Real.pi : ℂ) * w = (Real.pi : ℂ) * (2 * (k : ℂ)) := by linear_combination 2 * hk
    have hwk : w = 2 * (k : ℂ) := mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hpiw
    have hk_le : k ≤ 0 := by
      have := congrArg Complex.re hwk; simp at this
      exact Int.le_of_lt_add_one (by exact_mod_cast (by linarith : (k : ℝ) < 1))
    rcases eq_or_lt_of_le hk_le with rfl | hk_neg
    · exact hw0 (by simpa using hwk)
    · refine hne ((-k - 1).toNat) ?_
      have hcast : (((-k - 1).toNat : ℕ) : ℂ) = -(k : ℂ) - 1 := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hwk, hcast]; ring

private lemma meromorphicOrderAt_riemannZeta_neg_two_mul_succ (m : ℕ) :
    meromorphicOrderAt riemannZeta (-((2 * (m + 1) : ℕ) : ℂ)) = 1 := by
  let w₀ : ℂ := -((2 * (m + 1) : ℕ) : ℂ)
  have hw₀1 : w₀ ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp [w₀] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hζ_an : AnalyticAt ℂ riemannZeta w₀ := analyticOn_riemannZeta w₀ hw₀1
  rw [hζ_an.meromorphicOrderAt_eq]
  have hfe_eq : riemannZeta =ᶠ[𝓝 w₀] fun w : ℂ ↦
      2 * (2 * (Real.pi : ℂ)) ^ (w - 1) * Complex.sin ((Real.pi : ℂ) * w / 2) *
        Complex.Gamma (1 - w) * riemannZeta (1 - w) := by
    filter_upwards [((isOpen_lt Complex.continuous_re
      (continuous_const (y := (0 : ℝ)))).inter isOpen_ne).mem_nhds
      ⟨by simp [w₀]; linarith [Nat.cast_nonneg (α := ℝ) m], hw₀1⟩] with w hw
    have hwre : w.re < 0 := hw.1
    have h1 := riemannZeta_one_sub (s := 1 - w)
      (fun n h ↦ by
        have := congrArg Complex.re h; simp at this
        linarith [hwre, Nat.cast_nonneg (α := ℝ) n])
      (fun h ↦ by have : w = 0 := sub_eq_self.mp h; rw [this, zero_re] at hwre; linarith)
    rw [sub_sub_cancel, show -(1 - w) = w - 1 by ring,
      show (Real.pi : ℂ) * (1 - w) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * w / 2 by ring,
      Complex.cos_pi_div_two_sub] at h1; rw [h1]; ring
  have hsin0 : Complex.sin ((Real.pi : ℂ) * w₀ / 2) = 0 := by
    rw [show (Real.pi : ℂ) * w₀ / 2 = -(((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) by
      dsimp [w₀]; push_cast; ring, Complex.sin_neg, Complex.sin_nat_mul_pi, neg_zero]
  have hζ_w₀ : riemannZeta w₀ = 0 := by rw [hfe_eq.eq_of_nhds, hsin0]; ring
  have hderiv_ne : deriv riemannZeta w₀ ≠ 0 := by
    rw [Filter.EventuallyEq.deriv_eq hfe_eq]
    let p : ℂ → ℂ := fun w ↦ 2 * (2 * (Real.pi : ℂ)) ^ (w - 1) *
      Complex.Gamma (1 - w) * riemannZeta (1 - w)
    have hp_diff : DifferentiableAt ℂ p w₀ :=
      ((((((hasDerivAt_id' w₀).sub_const 1).const_cpow
        (Or.inl (mul_ne_zero two_ne_zero
          (ofReal_ne_zero.mpr Real.pi_ne_zero)))).differentiableAt.const_mul _).mul
        ((Complex.differentiableAt_Gamma _ fun r hr ↦ by
          have := congrArg Complex.re hr; simp [w₀] at this
          linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) r]).comp
          w₀ ((hasDerivAt_id' w₀).const_sub 1).differentiableAt)).mul
        ((differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp [w₀] at this
          linarith [Nat.cast_nonneg (α := ℝ) m]).comp
          w₀ ((hasDerivAt_id' w₀).const_sub 1).differentiableAt))
    rw [show (fun w : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (w - 1) *
        Complex.sin ((Real.pi : ℂ) * w / 2) * Complex.Gamma (1 - w) * riemannZeta (1 - w)) =
        fun w ↦ p w * Complex.sin ((Real.pi : ℂ) * w / 2) by ext w; dsimp [p]; ring,
      deriv_fun_mul hp_diff (by fun_prop), hsin0, mul_zero, zero_add]
    have hp_ne : p w₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by
      rw [Complex.cpow_def_of_ne_zero
        (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _))
        (Complex.Gamma_ne_zero_of_re_pos (by simp [w₀]; linarith [Nat.cast_nonneg (α := ℝ) m])))
      (riemannZeta_ne_zero_of_one_le_re (by simp [w₀]; linarith [Nat.cast_nonneg (α := ℝ) m]))
    have hdsin : deriv (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w / 2)) w₀ ≠ 0 := by
      have hd := (Complex.hasDerivAt_sin _).comp w₀
        (by simpa using ((hasDerivAt_id' w₀).const_mul (Real.pi : ℂ)).div_const 2 :
          HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * w / 2) ((Real.pi : ℂ) / 2) w₀)
      change deriv (Complex.sin ∘ fun w : ℂ ↦ (Real.pi : ℂ) * w / 2) w₀ ≠ 0
      rw [hd.deriv, show (Real.pi : ℂ) * w₀ / 2 = -(((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) by
        dsimp [w₀]; push_cast; ring, Complex.cos_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
      exact mul_ne_zero (ofReal_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
        (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero)
    exact mul_ne_zero hp_ne hdsin
  rw [hζ_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hζ_w₀ hderiv_ne]; rfl

private lemma exists_single_residue_formula {k : ℝ} (hk : -1 < k) {s₀ : ℂ}
    (hs₀ : s₀ = 0 ∨ s₀ = -1) :
    ∃ A B : ℝ, (A ≠ 0 → s₀ = 0 → 2 ≤ k) ∧
      (riemannZeta (s₀ - (k : ℂ)) ≠ 0 →
        A = 0 ∧ B = (-logDeriv riemannZeta (s₀ - (k : ℂ)) *
          (if s₀ = 0 then (1 : ℂ) else -1)⁻¹).re) ∧
      ∀ {y : ℝ}, 0 < y →
        (TauCeti.Contour.residue
          (fun s : ℂ ↦ -logDeriv riemannZeta (s - (k : ℂ)) * (y : ℂ) ^ (s + 1) / (s * (s + 1)))
          s₀).re = A * (y ^ (s₀.re + 1) * Real.log y) + B * y ^ (s₀.re + 1) := by
  let c₀ : ℂ := if s₀ = 0 then 1 else -1
  have hc₀_ne : c₀ ≠ 0 := by rcases hs₀ with rfl | rfl <;> simp [c₀]
  have hden_split : ∀ s : ℂ, s * (s + 1) = (s - s₀) * (if s₀ = 0 then s + 1 else s) := by
    intro s
    rcases hs₀ with rfl | rfl
    · simp
    · simp; ring
  have hoth0 : (if s₀ = 0 then s₀ + 1 else s₀) = c₀ := by rcases hs₀ with rfl | rfl <;> simp [c₀]
  have hoth_an : AnalyticAt ℂ (fun s : ℂ ↦ (if s₀ = 0 then s + 1 else s)⁻¹) s₀ := by
    split_ifs with h0
    · exact (analyticAt_id.add analyticAt_const).inv (by rw [h0]; norm_num)
    · exact analyticAt_id.inv h0
  have hsk1 : s₀ - (k : ℂ) ≠ 1 := by
    intro h; have hre := congrArg Complex.re h
    rcases hs₀ with rfl | rfl <;> simp at hre <;> linarith
  by_cases hζ0 : riemannZeta (s₀ - (k : ℂ)) = 0
  · have hex_n : ∃ n : ℕ, s₀ - (k : ℂ) = -2 * (n + 1) := by
      by_contra hno; push Not at hno
      rcases hs₀ with rfl | rfl
      · by_cases hk0 : 0 ≤ k
        · exact riemannZeta_ne_zero_of_re_le_zero_of_ne_neg_two_mul
            (by simp; linarith) hno hζ0
        · push Not at hk0
          have hne0 : riemannZeta ((0 : ℂ) - (k : ℂ)) ≠ 0 := by
            rw [zero_sub, ← Complex.ofReal_neg]
            exact riemannZeta_ne_zero_of_real_mem_Ioo (by linarith) (by linarith)
          exact hne0 hζ0
      · exact riemannZeta_ne_zero_of_re_le_zero_of_ne_neg_two_mul
          (by simp; linarith) hno hζ0
    obtain ⟨n, hn⟩ := hex_n
    obtain ⟨g, hg_an, hg0, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
      (n := 1) (meromorphicAt_riemannZeta_any (s₀ - (k : ℂ)))
      (by rw [show s₀ - (k : ℂ) = -((2 * (n + 1) : ℕ) : ℂ) by rw [hn]; push_cast; ring]
          exact_mod_cast meromorphicOrderAt_riemannZeta_neg_two_mul_succ n)
    have hlogg_an : AnalyticAt ℂ (logDeriv g) (s₀ - (k : ℂ)) :=
      AnalyticAt.logDeriv hg_an hg0
    let H : ℝ → ℂ → ℂ := fun y s ↦
      (-1 - (s - s₀) * logDeriv g (s - (k : ℂ))) *
        ((y : ℂ) ^ (s + 1) * (if s₀ = 0 then s + 1 else s)⁻¹)
    have hH_an : ∀ y : ℝ, 0 < y → AnalyticAt ℂ (H y) s₀ := fun y hy ↦
      (analyticAt_const.sub ((analyticAt_id.sub analyticAt_const).mul
        (hlogg_an.comp_of_eq ((differentiable_id.sub_const (k : ℂ)).analyticAt s₀) rfl))).mul
        ((((differentiable_id.add_const (1 : ℂ)).const_cpow
          (Or.inl (ofReal_ne_zero.mpr hy.ne'))).analyticAt s₀).mul hoth_an)
    let A₀ : ℂ := -c₀⁻¹
    let B₀ : ℂ := c₀⁻¹ ^ 2 - logDeriv g (s₀ - (k : ℂ)) * c₀⁻¹
    refine ⟨A₀.re, B₀.re, fun _ h0 ↦ ?_, fun hne ↦ (hne hζ0).elim, fun {y} hy ↦ ?_⟩
    · subst h0
      have hre' : -k = -(2 * ((n : ℝ) + 1)) := by
        have := congrArg Complex.re hn
        simpa using this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · have hcongr : (fun s : ℂ ↦
          -logDeriv riemannZeta (s - (k : ℂ)) * (y : ℂ) ^ (s + 1) / (s * (s + 1))) =ᶠ[𝓝[≠] s₀]
          fun s ↦ H y s / (s - s₀) ^ 2 := by
        have ht0 : Tendsto (fun s : ℂ ↦ s - (k : ℂ)) (𝓝[≠] s₀) (𝓝 (s₀ - (k : ℂ))) :=
          ((continuous_id.sub continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        have hmap : Tendsto (fun s : ℂ ↦ s - (k : ℂ)) (𝓝[≠] s₀) (𝓝[≠] (s₀ - (k : ℂ))) :=
          tendsto_nhdsWithin_iff.mpr ⟨ht0, by
            filter_upwards [self_mem_nhdsWithin] with
              s (hs : s ≠ s₀) (h : s - (k : ℂ) = s₀ - (k : ℂ))
            exact hs (by linear_combination h)⟩
        have hne_other : ∀ᶠ s in 𝓝[≠] s₀, (if s₀ = 0 then s + 1 else s) ≠ 0 := by
          refine nhdsWithin_le_nhds (ContinuousAt.eventually_ne (by split_ifs <;> fun_prop) ?_)
          rw [hoth0]; exact hc₀_ne
        filter_upwards [self_mem_nhdsWithin, hmap.eventually hgerm, hne_other] with
          s (hs : s ≠ s₀) hgz hoth
        have hsub : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
        dsimp only [H]
        rw [show logDeriv riemannZeta (s - (k : ℂ)) =
            (1 : ℂ) * (s - (k : ℂ) - (s₀ - (k : ℂ)))⁻¹ + logDeriv g (s - (k : ℂ)) by
              simpa using hgz,
          hden_split s, show s - (k : ℂ) - (s₀ - (k : ℂ)) = s - s₀ by ring]
        field_simp [hsub, hoth]; ring
      rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
        TauCeti.Contour.residue_div_sub_pow_of_analyticAt (hH_an y hy) 1, iteratedDeriv_one]
      simp only [Nat.factorial_one, Nat.cast_one, div_one]
      let f₁ : ℂ → ℂ := fun s ↦ -1 - (s - s₀) * logDeriv g (s - (k : ℂ))
      let f₂ : ℂ → ℂ := fun s ↦ (y : ℂ) ^ (s + 1)
      let f₃ : ℂ → ℂ := fun s ↦ (if s₀ = 0 then s + 1 else s)⁻¹
      have hdf₁ : HasDerivAt f₁ (-logDeriv g (s₀ - (k : ℂ))) s₀ := by
        have hd1 : HasDerivAt (fun _ : ℂ ↦ (-1 : ℂ)) 0 s₀ := hasDerivAt_const s₀ (-1)
        have hd2 : HasDerivAt (fun s : ℂ ↦ (s - s₀) * logDeriv g (s - (k : ℂ)))
            (logDeriv g (s₀ - (k : ℂ))) s₀ := by
          have h0 := ((hasDerivAt_id' s₀).sub_const s₀).mul (hlogg_an.comp_of_eq
            ((differentiable_id.sub_const (k : ℂ)).analyticAt s₀) rfl).differentiableAt.hasDerivAt
          rw [one_mul, sub_self, zero_mul, add_zero] at h0; exact h0
        have hsub12 := hd1.sub hd2; rw [zero_sub] at hsub12; exact hsub12
      have hdf₂ : HasDerivAt f₂ ((y : ℂ) ^ (s₀ + 1) * Complex.log (y : ℂ)) s₀ := by
        simpa [f₂] using ((hasDerivAt_id' s₀).add_const (1 : ℂ)).const_cpow
          (Or.inl (ofReal_ne_zero.mpr hy.ne'))
      have hf₃0 : f₃ s₀ = c₀⁻¹ := by rcases hs₀ with rfl | rfl <;> simp [f₃, c₀]
      have hdf₃ : HasDerivAt f₃ (-(c₀⁻¹ ^ 2)) s₀ := by
        rcases hs₀ with rfl | rfl
        · have hf₃_eq : f₃ = (fun x : ℂ ↦ x + 1)⁻¹ := by ext s; simp [f₃]
          have h1 := ((hasDerivAt_id' (0 : ℂ)).add_const (1 : ℂ)).inv (by norm_num)
          rw [hf₃_eq]; convert h1 using 1; simp [c₀]
        · have hf₃_eq : f₃ = (fun x : ℂ ↦ x)⁻¹ := by ext s; simp [f₃]
          have h1 := (hasDerivAt_id' (-1 : ℂ)).inv (by norm_num)
          rw [hf₃_eq]; convert h1 using 1; simp [c₀]
      have hd_prod : HasDerivAt (H y)
          (-logDeriv g (s₀ - (k : ℂ)) * (f₂ * f₃) s₀ +
            f₁ s₀ * (((y : ℂ) ^ (s₀ + 1) * Complex.log (y : ℂ)) * f₃ s₀ +
              f₂ s₀ * -(c₀⁻¹ ^ 2))) s₀ :=
        hdf₁.mul (hdf₂.mul hdf₃)
      have hderiv_val : deriv (H y) s₀ =
          A₀ * ((y : ℂ) ^ (s₀ + 1) * Complex.log (y : ℂ)) + B₀ * (y : ℂ) ^ (s₀ + 1) := by
        rw [hd_prod.deriv, Pi.mul_apply, show f₁ s₀ = -1 by simp [f₁], hf₃0]
        dsimp only [f₂, A₀, B₀]; ring
      rw [hderiv_val, ← Complex.ofReal_log hy.le]
      have hcpow_real : (y : ℂ) ^ (s₀ + 1) = ((y ^ (s₀.re + 1) : ℝ) : ℂ) := by
        rcases hs₀ with rfl | rfl <;> simp [Real.rpow_one, Real.rpow_zero]
      rw [hcpow_real, ← Complex.ofReal_mul]
      simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  · have hlog_an := AnalyticAt.logDeriv
      (analyticOn_riemannZeta _ hsk1) hζ0
    let H : ℝ → ℂ → ℂ := fun y s ↦
      -logDeriv riemannZeta (s - (k : ℂ)) *
        ((y : ℂ) ^ (s + 1) * (if s₀ = 0 then s + 1 else s)⁻¹)
    have hH_an : ∀ y : ℝ, 0 < y → AnalyticAt ℂ (H y) s₀ := fun y hy ↦
      (hlog_an.comp_of_eq ((differentiable_id.sub_const (k : ℂ)).analyticAt s₀) rfl).neg.mul
        ((((differentiable_id.add_const (1 : ℂ)).const_cpow
          (Or.inl (ofReal_ne_zero.mpr hy.ne'))).analyticAt s₀).mul hoth_an)
    let B₀ : ℂ := -logDeriv riemannZeta (s₀ - (k : ℂ)) * c₀⁻¹
    refine ⟨0, B₀.re, fun hA _ ↦ (hA rfl).elim, fun _ ↦ ⟨rfl, rfl⟩, fun {y} hy ↦ ?_⟩
    have hcongr : (fun s : ℂ ↦
        -logDeriv riemannZeta (s - (k : ℂ)) * (y : ℂ) ^ (s + 1) / (s * (s + 1))) =ᶠ[𝓝[≠] s₀]
        fun s ↦ H y s / (s - s₀) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ s₀)
      have hsub : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
      dsimp only [H]; rw [hden_split s]; field_simp [hsub]
    rw [TauCeti.Contour.residue_congr_nhdsNE hcongr]
    have hres := TauCeti.Contour.residue_div_sub_pow_of_analyticAt (hH_an y hy) 0
    simp only [Nat.factorial_zero, Nat.cast_one, iteratedDeriv_zero] at hres
    have hres' : TauCeti.Contour.residue (fun s : ℂ ↦ H y s / (s - s₀)) s₀ = H y s₀ := by
      simpa using hres
    rw [hres']
    have hHy_eq : H y s₀ = B₀ * (y : ℂ) ^ (s₀ + 1) := by
      dsimp only [H, B₀]; rw [hoth0]; ring
    have hcpow_real : (y : ℂ) ^ (s₀ + 1) = ((y ^ (s₀.re + 1) : ℝ) : ℂ) := by
      rcases hs₀ with rfl | rfl <;> simp [Real.rpow_one, Real.rpow_zero]
    rw [hHy_eq, hcpow_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring

private lemma exists_residueTerm_formula {k : ℝ} (hk : -1 < k) :
    ∃ A₀ B₀ A₁ B₁ : ℝ, (A₀ ≠ 0 → 2 ≤ k) ∧
      (k < 0 → A₀ = 0 ∧ A₁ = 0 ∧ B₀ = (-logDeriv riemannZeta ((-k : ℝ) : ℂ)).re) ∧
      ∀ {y : ℝ}, 0 < y →
        residueTerm k y = A₀ * (y * Real.log y) + B₀ * y + (A₁ * Real.log y + B₁) := by
  obtain ⟨A₀, B₀, hA₀, hnz0, hres0⟩ := exists_single_residue_formula hk (Or.inl rfl)
  obtain ⟨A₁, B₁, _, hnz1, hres1⟩ := exists_single_residue_formula hk (Or.inr rfl)
  refine ⟨A₀, B₀, A₁, B₁, fun h ↦ hA₀ h rfl, fun hk1 ↦ ?_, fun {y} hy ↦ ?_⟩
  · have hζ0 : riemannZeta ((0 : ℂ) - (k : ℂ)) ≠ 0 := by
      rw [zero_sub, ← Complex.ofReal_neg]
      exact riemannZeta_ne_zero_of_real_mem_Ioo (by linarith) (by linarith)
    have hζ1 : riemannZeta ((-1 : ℂ) - (k : ℂ)) ≠ 0 := by
      refine riemannZeta_ne_zero_of_re_le_zero_of_ne_neg_two_mul (by simp; linarith) fun n hn ↦ ?_
      have hre := congrArg Complex.re hn
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨h0A, h0B⟩ := hnz0 hζ0
    obtain ⟨h1A, _⟩ := hnz1 hζ1
    refine ⟨h0A, h1A, ?_⟩
    rw [h0B]; simp [Complex.ofReal_neg]
  · change (TauCeti.Contour.residue
        (fun s : ℂ ↦ -logDeriv riemannZeta (s - (k : ℂ)) * (y : ℂ) ^ (s + 1) / (s * (s + 1))) 0 +
      TauCeti.Contour.residue
        (fun s : ℂ ↦ -logDeriv riemannZeta (s - (k : ℂ)) * (y : ℂ) ^ (s + 1) / (s * (s + 1)))
        (-1)).re = _
    rw [Complex.add_re, hres0 hy, hres1 hy]
    simp only [Complex.zero_re, zero_add, Complex.neg_re, Complex.one_re, neg_add_cancel,
      Real.rpow_one, Real.rpow_zero, one_mul, mul_one]

private lemma residueTerm_diff_div_eq_of_Ioo {k x δ : ℝ} (hk0 : -1 < k) (hk1 : k < 0)
    (hx : 0 < x) (hδ : 0 < δ) :
    (residueTerm k (Real.exp δ * x) - residueTerm k (Real.exp (-δ) * x)) /
      ((Real.exp δ - Real.exp (-δ)) * x) = (-logDeriv riemannZeta ((-k : ℝ) : ℂ)).re := by
  obtain ⟨A₀, B₀, A₁, B₁, _, hneg, hres⟩ := exists_residueTerm_formula hk0
  obtain ⟨hA₀, hA₁, hB₀⟩ := hneg hk1
  have hsinh_pos : 0 < Real.exp δ - Real.exp (-δ) := by
    linarith [exp_sub_exp_neg_ge_two_mul hδ.le]
  rw [hres (mul_pos (Real.exp_pos _) hx), hres (mul_pos (Real.exp_pos _) hx), hA₀, hA₁]
  have hdiff : 0 * (Real.exp δ * x * Real.log (Real.exp δ * x)) + B₀ * (Real.exp δ * x) +
      (0 * Real.log (Real.exp δ * x) + B₁) -
      (0 * (Real.exp (-δ) * x * Real.log (Real.exp (-δ) * x)) + B₀ * (Real.exp (-δ) * x) +
        (0 * Real.log (Real.exp (-δ) * x) + B₁)) = B₀ * ((Real.exp δ - Real.exp (-δ)) * x) := by
    ring
  rw [hdiff, mul_div_cancel_right₀ _ (mul_pos hsinh_pos hx).ne', hB₀]

private lemma abs_residueTerm_diff_div_le_general {k : ℝ} (hk : -1 < k) :
    ∃ C_res : ℝ, 0 < C_res ∧ ∀ {x δ : ℝ}, 4 ≤ x → 1 / (2 * x) ≤ δ → δ ≤ 1 / 2 →
      |(residueTerm k (Real.exp δ * x) - residueTerm k (Real.exp (-δ) * x)) /
        ((Real.exp δ - Real.exp (-δ)) * x)| ≤ C_res * (x ^ (k + 1 / 2 : ℝ) + 1) := by
  obtain ⟨A₀, B₀, A₁, B₁, hA₀, _, hres⟩ := exists_residueTerm_formula hk
  refine ⟨|B₀| + 3 * |A₀| + |A₁| + |B₁| + 1, by positivity, fun {x δ} hx hδ_lo hδ_hi ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hsinh_ge : 2 * δ ≤ Real.exp δ - Real.exp (-δ) := exp_sub_exp_neg_ge_two_mul hδ_pos.le
  have hsinh_pos : 0 < Real.exp δ - Real.exp (-δ) := by linarith
  have hdiff_eq : residueTerm k (Real.exp δ * x) - residueTerm k (Real.exp (-δ) * x) =
      A₀ * ((Real.exp δ - Real.exp (-δ)) * x * Real.log x +
        δ * (Real.exp δ + Real.exp (-δ)) * x) +
      B₀ * ((Real.exp δ - Real.exp (-δ)) * x) +
      A₁ * (2 * δ) := by
    rw [hres (mul_pos (Real.exp_pos _) hx_pos), hres (mul_pos (Real.exp_pos _) hx_pos),
      Real.log_mul (Real.exp_pos _).ne' hx_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' hx_pos.ne', Real.log_exp, Real.log_exp]
    ring
  have hden_ne : (Real.exp δ - Real.exp (-δ)) * x ≠ 0 := (mul_pos hsinh_pos hx_pos).ne'
  rw [hdiff_eq, add_div, add_div, mul_div_cancel_right₀ _ hden_ne]
  have hB₀_bd : |B₀| ≤ |B₀| * (x ^ (k + 1 / 2 : ℝ) + 1) :=
    le_mul_of_one_le_right (abs_nonneg _)
      (by linarith [Real.rpow_nonneg hx_pos.le (k + 1 / 2 : ℝ)])
  have hA₁_bd : |A₁ * (2 * δ) / ((Real.exp δ - Real.exp (-δ)) * x)| ≤
      |A₁| * (x ^ (k + 1 / 2 : ℝ) + 1) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hsinh_pos hx_pos),
      abs_of_pos (mul_pos two_pos hδ_pos)]
    have hquot1 : |A₁| * (2 * δ) / ((Real.exp δ - Real.exp (-δ)) * x) ≤ |A₁| := by
      rw [div_le_iff₀ (mul_pos hsinh_pos hx_pos)]
      have h2x : 2 * δ ≤ (Real.exp δ - Real.exp (-δ)) * x := by nlinarith
      nlinarith [abs_nonneg A₁]
    exact hquot1.trans (le_mul_of_one_le_right (abs_nonneg _)
      (by linarith [Real.rpow_nonneg hx_pos.le (k + 1 / 2 : ℝ)]))
  have hA₀_bd : |A₀ * ((Real.exp δ - Real.exp (-δ)) * x * Real.log x +
      δ * (Real.exp δ + Real.exp (-δ)) * x) / ((Real.exp δ - Real.exp (-δ)) * x)| ≤
      3 * |A₀| * (x ^ (k + 1 / 2 : ℝ) + 1) := by
    by_cases hA : A₀ = 0
    · simp [hA]
    · have hk2 : 2 ≤ k := hA₀ hA
      have hlog_le : Real.log x ≤ x ^ (k + 1 / 2 : ℝ) :=
        (Real.log_le_self hx_pos.le).trans
          ((Real.rpow_one x).symm.trans_le
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
      have hexp_sum_le : Real.exp δ + Real.exp (-δ) ≤ 4 := by
        have h1 : Real.exp δ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-δ) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_zero] at h2
        linarith [Real.exp_one_lt_d9]
      have hratio_le : |δ * (Real.exp δ + Real.exp (-δ)) * x /
          ((Real.exp δ - Real.exp (-δ)) * x)| ≤ 2 := by
        rw [abs_div, abs_of_pos (mul_pos hsinh_pos hx_pos),
          abs_of_pos (mul_pos (mul_pos hδ_pos (by positivity)) hx_pos),
          div_le_iff₀ (mul_pos hsinh_pos hx_pos)]
        have h4 : δ * (Real.exp δ + Real.exp (-δ)) ≤ 4 * δ := by nlinarith
        nlinarith
      have hquot_eq : ((Real.exp δ - Real.exp (-δ)) * x * Real.log x +
          δ * (Real.exp δ + Real.exp (-δ)) * x) / ((Real.exp δ - Real.exp (-δ)) * x) =
          Real.log x + δ * (Real.exp δ + Real.exp (-δ)) * x /
            ((Real.exp δ - Real.exp (-δ)) * x) := by
        field_simp [hden_ne]
      rw [mul_div_assoc, abs_mul, hquot_eq]
      have h2_le : (2 : ℝ) ≤ 2 * x ^ (k + 1 / 2 : ℝ) := by
        have : 1 ≤ x ^ (k + 1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by linarith)
        linarith
      calc |A₀| * |Real.log x + δ * (Real.exp δ + Real.exp (-δ)) * x /
              ((Real.exp δ - Real.exp (-δ)) * x)|
          ≤ |A₀| * (|Real.log x| + |δ * (Real.exp δ + Real.exp (-δ)) * x /
              ((Real.exp δ - Real.exp (-δ)) * x)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _ ≤ |A₀| * (x ^ (k + 1 / 2 : ℝ) + 2 * x ^ (k + 1 / 2 : ℝ)) := by
            rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
            exact mul_le_mul_of_nonneg_left (add_le_add hlog_le (hratio_le.trans h2_le))
              (abs_nonneg _)
        _ ≤ 3 * |A₀| * (x ^ (k + 1 / 2 : ℝ) + 1) := by nlinarith [abs_nonneg A₀]
  calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 3 * |A₀| * (x ^ (k + 1 / 2 : ℝ) + 1) + |B₀| * (x ^ (k + 1 / 2 : ℝ) + 1) +
          |A₁| * (x ^ (k + 1 / 2 : ℝ) + 1) :=
        add_le_add (add_le_add hA₀_bd hB₀_bd) hA₁_bd
    _ ≤ (|B₀| + 3 * |A₀| + |A₁| + |B₁| + 1) * (x ^ (k + 1 / 2 : ℝ) + 1) := by
        have : 0 ≤ x ^ (k + 1 / 2 : ℝ) + 1 := by positivity
        nlinarith [abs_nonneg B₁]

/-! ### 4. Proof of `Lemma \ref{Lemma6}` (`main.tex:258–265`) -/

private lemma one_le_upperHalfZetaZero_im (i : Complex.UpperHalfZetaZeroIdx) :
    1 ≤ (Complex.zetaZeroVal i.1).im := by
  have hge : 13 ≤ Complex.zetaZeroPosOrd 0 := by
    by_contra hlt; push Not at hlt
    have hstrip := Complex.zetaZeroVal_mem_criticalStrip (Complex.upperHalfZetaZeroEquivNat 0).1
    have hξ := Complex.zetaEntireCompletion_zetaZeroVal (Complex.upperHalfZetaZeroEquivNat 0).1
    have hne0 := Complex.zetaZeroVal_ne_zero (Complex.upperHalfZetaZeroEquivNat 0).1
    have hne1 : Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat 0).1 ≠ 1 :=
      fun h ↦ by simp [h] at hstrip
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hne0 hne1] at hξ
    have hcomp0 : completedRiemannZeta
        (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat 0).1) = 0 :=
      (mul_eq_zero.mp hξ).resolve_left (mul_ne_zero hne0 (sub_ne_zero.mpr hne1))
    have hζ : riemannZeta (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat 0).1) = 0 := by
      rw [riemannZeta_def_of_ne_zero hne0, hcomp0, zero_div]
    have him0 : (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat 0).1).im =
        Complex.zetaZeroPosOrd 0 := rfl
    have habs : |(Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat 0).1).im| ≤ 9019 := by
      rw [him0, abs_of_pos (Complex.zetaZeroPosOrd_pos 0)]; linarith
    have h13 := (ExplicitPrimeAbundancy.riemannHypothesis_9019 hζ hstrip.1 habs).2
    rw [him0, abs_of_pos (Complex.zetaZeroPosOrd_pos 0)] at h13
    linarith
  have hidx := Complex.zetaZeroPosOrd_mono (Nat.zero_le (Complex.upperHalfZetaZeroEquivNat.symm i))
  have heq : Complex.zetaZeroPosOrd (Complex.upperHalfZetaZeroEquivNat.symm i) =
      (Complex.zetaZeroVal i.1).im := by
    rw [Complex.zetaZeroPosOrd_def, Equiv.apply_symm_apply]
  linarith

private noncomputable def explicitFormulaRem (k y : ℝ) : ℝ :=
  (∫ t in (2 : ℝ)..y, psiPow k t) -
    (y ^ (k + 2) / ((k + 1) * (k + 2)) -
      (∑' i : Complex.UpperHalfZetaZeroIdx,
        2 * ((y : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
          ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
            (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) +
      residueTerm k y)

private lemma summable_upperHalf_inv_norm_sq :
    Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦ ‖Complex.zetaZeroVal i.1‖⁻¹ ^ 2) := by
  simpa only [Function.comp_def, inv_pow] using
    Complex.summable_zetaZeroVal_inv_norm_sq.comp_injective
      (Subtype.val_injective : Function.Injective (fun i : Complex.UpperHalfZetaZeroIdx ↦ i.1))

private lemma summable_upperHalf_inv_im_sq (hRH : RiemannHypothesis) :
    Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦ 1 / (Complex.zetaZeroVal i.1).im ^ 2) := by
  refine (summable_upperHalf_inv_norm_sq.mul_left 2).of_nonneg_of_le
    (fun _ ↦ by positivity) fun i ↦ ?_
  set ρ := Complex.zetaZeroVal i.1
  have hρ_re : ρ.re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH i.1
  have him_pos : 0 < ρ.im := i.2
  have him_ge : 1 ≤ ρ.im := one_le_upperHalfZetaZero_im i
  have hnorm_sq : ‖ρ‖ ^ 2 = (1 / 2 : ℝ) ^ 2 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hρ_re]; ring
  have hle : ‖ρ‖ ^ 2 ≤ 2 * ρ.im ^ 2 := by nlinarith
  have hinv := inv_anti₀ (sq_pos_of_pos (norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i.1))) hle
  rw [one_div, inv_pow]
  have h2 : (2 * ρ.im ^ 2)⁻¹ = (1 / 2 : ℝ) * (ρ.im ^ 2)⁻¹ := by ring
  linarith

private lemma norm_upperHalf_zeroTerm_le (hRH : RiemannHypothesis) {k y : ℝ} (hy : 0 < y)
    (i : Complex.UpperHalfZetaZeroIdx) :
    ‖2 * ((y : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
      ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
        (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re‖ ≤
      2 * ((1 + |k|) * (1 + |k + 1|)) * (y ^ (k + 3 / 2 : ℝ) + y) *
        ‖Complex.zetaZeroVal i.1‖⁻¹ ^ 2 := by
  set ρ := Complex.zetaZeroVal i.1
  set K_den : ℝ := (1 + |k|) * (1 + |k + 1|)
  have hρ_re : ρ.re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH i.1
  have hρ_im : 1 ≤ ρ.im := one_le_upperHalfZetaZero_im i
  have hρ_ne : ρ ≠ 0 := Complex.zetaZeroVal_ne_zero i.1
  have hnum : ‖(y : ℂ) ^ (ρ + (k : ℂ) + 1)‖ ≤ y ^ (k + 3 / 2 : ℝ) + y := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have hre_eq : (ρ + (k : ℂ) + 1).re = k + 3 / 2 := by simp [hρ_re]; ring
    rw [hre_eq]
    exact le_add_of_nonneg_right hy.le
  have hden1 : ‖ρ‖ ≤ (1 + |k|) * ‖ρ + (k : ℂ)‖ := by
    have h1 : ‖ρ‖ ≤ ‖ρ + (k : ℂ)‖ + |k| := by
      calc ‖ρ‖ = ‖(ρ + (k : ℂ)) - (k : ℂ)‖ := by ring_nf
        _ ≤ ‖ρ + (k : ℂ)‖ + ‖(k : ℂ)‖ := norm_sub_le _ _
        _ = ‖ρ + (k : ℂ)‖ + |k| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : 1 ≤ ‖ρ + (k : ℂ)‖ := by
      have him : (ρ + (k : ℂ)).im = ρ.im := by simp
      exact le_trans hρ_im (him ▸ (le_abs_self _).trans (Complex.abs_im_le_norm _))
    nlinarith [abs_nonneg k]
  have hden2 : ‖ρ‖ ≤ (1 + |k + 1|) * ‖ρ + (k : ℂ) + 1‖ := by
    have h1 : ‖ρ‖ ≤ ‖ρ + (k : ℂ) + 1‖ + |k + 1| := by
      calc ‖ρ‖ = ‖(ρ + (k : ℂ) + 1) - ((k + 1 : ℝ) : ℂ)‖ := by push_cast; ring_nf
        _ ≤ ‖ρ + (k : ℂ) + 1‖ + ‖((k + 1 : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = ‖ρ + (k : ℂ) + 1‖ + |k + 1| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : 1 ≤ ‖ρ + (k : ℂ) + 1‖ := by
      have him : (ρ + (k : ℂ) + 1).im = ρ.im := by simp
      exact le_trans hρ_im (him ▸ (le_abs_self _).trans (Complex.abs_im_le_norm _))
    nlinarith [abs_nonneg (k + 1)]
  have hden_prod : ‖ρ‖ ^ 2 ≤ K_den * ‖(ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1)‖ := by
    rw [norm_mul, sq]
    calc ‖ρ‖ * ‖ρ‖ ≤ ((1 + |k|) * ‖ρ + (k : ℂ)‖) * ((1 + |k + 1|) * ‖ρ + (k : ℂ) + 1‖) :=
          mul_le_mul hden1 hden2 (norm_nonneg _) (by positivity)
      _ = K_den * (‖ρ + (k : ℂ)‖ * ‖ρ + (k : ℂ) + 1‖) := by dsimp only [K_den]; ring
  have hden_pos : 0 < ‖(ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1)‖ := by
    have : 0 < ‖ρ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hρ_ne)
    nlinarith [show 0 < K_den by dsimp only [K_den]; positivity]
  have hinv_le : ‖(ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1)‖⁻¹ ≤ K_den * ‖ρ‖⁻¹ ^ 2 := by
    have hρ2_pos : 0 < ‖ρ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hρ_ne)
    rw [inv_pow, ← one_div, ← one_div, mul_one_div]
    exact (div_le_div_iff₀ hden_pos hρ2_pos).mpr (by linarith [hden_prod])
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  calc 2 * |((y : ℂ) ^ (ρ + (k : ℂ) + 1) / ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))).re|
      ≤ 2 * ‖(y : ℂ) ^ (ρ + (k : ℂ) + 1) / ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))‖ := by
        gcongr; exact Complex.abs_re_le_norm _
    _ = 2 * (‖(y : ℂ) ^ (ρ + (k : ℂ) + 1)‖ *
          ‖(ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1)‖⁻¹) := by rw [norm_div, div_eq_mul_inv]
    _ ≤ 2 * ((y ^ (k + 3 / 2 : ℝ) + y) * (K_den * ‖ρ‖⁻¹ ^ 2)) := by gcongr
    _ = 2 * K_den * (y ^ (k + 3 / 2 : ℝ) + y) * ‖ρ‖⁻¹ ^ 2 := by ring

private lemma summable_upperHalf_zeroTerm (hRH : RiemannHypothesis) {k y : ℝ} (hy : 0 < y) :
    Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
      2 * ((y : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
        ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
          (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) :=
  (summable_upperHalf_inv_norm_sq.mul_left
    (2 * ((1 + |k|) * (1 + |k + 1|)) * (y ^ (k + 3 / 2 : ℝ) + y))).of_norm_bounded
      (norm_upperHalf_zeroTerm_le hRH hy)

private lemma abs_explicitFormulaRem_le (hRH : RiemannHypothesis) {k : ℝ} (hk : -1 < k) :
    ∃ M₃ : ℝ, 0 < M₃ ∧ ∀ {y : ℝ}, 2 ≤ y → |explicitFormulaRem k y| ≤ M₃ * y ^ (k - 1) := by
  have hk1_pos : 0 < k + 1 := by linarith
  have hk2_pos : 0 < k + 2 := by linarith
  obtain ⟨C_err3, h_err3⟩ := (lemma3_explicit_formula_integral_psiPow hRH hk).bound
  obtain ⟨X₃, hX₃⟩ := Filter.eventually_atTop.mp h_err3
  let T₃ : ℝ := max 2 X₃
  have hT₃_ge2 : 2 ≤ T₃ := le_max_left 2 X₃
  let S₂ : ℝ := ∑' i : Complex.UpperHalfZetaZeroIdx, ‖Complex.zetaZeroVal i.1‖⁻¹ ^ 2
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ sq_nonneg _
  let K_den : ℝ := (1 + |k|) * (1 + |k + 1|)
  obtain ⟨A₀, B₀, A₁, B₁, _, _, hres⟩ := exists_residueTerm_formula hk
  let C_res_pt : ℝ := |A₀| * (T₃ * Real.log T₃) + |B₀| * T₃ + |A₁| * Real.log T₃ + |B₁|
  let C_int : ℝ := psiPow k T₃ * T₃ + T₃ ^ (k + 2) / ((k + 1) * (k + 2)) +
    2 * K_den * S₂ * (T₃ ^ (k + 3 / 2 : ℝ) + T₃) + C_res_pt
  let pow_min : ℝ := min ((2 : ℝ) ^ (k - 1)) (T₃ ^ (k - 1))
  have hpow_min_pos : 0 < pow_min :=
    lt_min (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨max (max C_err3 1) (max C_int 0 / pow_min), by positivity, fun {y} hy ↦ ?_⟩
  rcases le_or_gt y T₃ with hy_le | hy_gt
  · have hy_pos : 0 < y := by linarith
    have hint_bd : |∫ t in (2 : ℝ)..y, psiPow k t| ≤ psiPow k T₃ * T₃ := by
      have hpt : ∀ t ∈ Set.uIoc (2 : ℝ) y, ‖psiPow k t‖ ≤ psiPow k T₃ := by
        intro t ht
        rw [Set.uIoc_of_le hy, Set.mem_Ioc] at ht
        rw [Real.norm_of_nonneg (psiPow_nonneg k t)]
        exact psiPow_mono_right k (ht.2.trans hy_le)
      calc |∫ t in (2 : ℝ)..y, psiPow k t|
          ≤ psiPow k T₃ * |y - 2| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ ≤ psiPow k T₃ * T₃ := by
            rw [abs_of_nonneg (by linarith)]
            exact mul_le_mul_of_nonneg_left (by linarith) (psiPow_nonneg k T₃)
    have hpoly_bd : |y ^ (k + 2) / ((k + 1) * (k + 2))| ≤
        T₃ ^ (k + 2) / ((k + 1) * (k + 2)) := by
      rw [abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hy_pos.le hy_le hk2_pos.le)
        (by positivity)
    have hzero_bd : |∑' i : Complex.UpperHalfZetaZeroIdx,
        2 * ((y : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
          ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
            (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re| ≤
        2 * K_den * S₂ * (T₃ ^ (k + 3 / 2 : ℝ) + T₃) := by
      have hsum_dom := summable_upperHalf_inv_norm_sq.mul_left
        (2 * K_den * (y ^ (k + 3 / 2 : ℝ) + y))
      have hy_rpow_le : y ^ (k + 3 / 2 : ℝ) ≤ T₃ ^ (k + 3 / 2 : ℝ) :=
        Real.rpow_le_rpow hy_pos.le hy_le (by linarith)
      calc |∑' i : Complex.UpperHalfZetaZeroIdx,
            2 * ((y : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
              ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
                (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re|
          ≤ ∑' i : Complex.UpperHalfZetaZeroIdx,
              ‖2 * ((y : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
                ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
                  (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re‖ :=
            norm_tsum_le_tsum_norm (summable_upperHalf_zeroTerm hRH hy_pos).norm
        _ ≤ ∑' i : Complex.UpperHalfZetaZeroIdx,
              2 * K_den * (y ^ (k + 3 / 2 : ℝ) + y) * ‖Complex.zetaZeroVal i.1‖⁻¹ ^ 2 :=
            Summable.tsum_le_tsum (norm_upperHalf_zeroTerm_le hRH hy_pos)
              (summable_upperHalf_zeroTerm hRH hy_pos).norm hsum_dom
        _ = 2 * K_den * (y ^ (k + 3 / 2 : ℝ) + y) * S₂ := by rw [tsum_mul_left]
        _ ≤ 2 * K_den * (T₃ ^ (k + 3 / 2 : ℝ) + T₃) * S₂ := by gcongr
        _ = 2 * K_den * S₂ * (T₃ ^ (k + 3 / 2 : ℝ) + T₃) := by ring
    have hres_bd : |residueTerm k y| ≤ C_res_pt := by
      rw [hres hy_pos]
      have hlogy : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
      have hlogy_le : Real.log y ≤ Real.log T₃ := Real.log_le_log hy_pos hy_le
      dsimp only [C_res_pt]
      calc |A₀ * (y * Real.log y) + B₀ * y + (A₁ * Real.log y + B₁)|
          ≤ |A₀ * (y * Real.log y)| + |B₀ * y| + (|A₁ * Real.log y| + |B₁|) :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
        _ = |A₀| * (y * Real.log y) + |B₀| * y + (|A₁| * Real.log y + |B₁|) := by
            simp only [abs_mul, abs_of_pos hy_pos, abs_of_nonneg hlogy]
        _ ≤ |A₀| * (T₃ * Real.log T₃) + |B₀| * T₃ + (|A₁| * Real.log T₃ + |B₁|) := by gcongr
        _ = |A₀| * (T₃ * Real.log T₃) + |B₀| * T₃ + |A₁| * Real.log T₃ + |B₁| := by ring
    have hrem_le : |explicitFormulaRem k y| ≤ C_int := by
      dsimp only [explicitFormulaRem, C_int]
      have h1 := abs_sub (∫ t in (2 : ℝ)..y, psiPow k t)
        (y ^ (k + 2) / ((k + 1) * (k + 2)) -
          (∑' i : Complex.UpperHalfZetaZeroIdx,
            2 * ((y : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
              ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
                (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) +
          residueTerm k y)
      have h2 := abs_add_le
        (y ^ (k + 2) / ((k + 1) * (k + 2)) -
          ∑' i : Complex.UpperHalfZetaZeroIdx,
            2 * ((y : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
              ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
                (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re)
        (residueTerm k y)
      have h3 := abs_sub (y ^ (k + 2) / ((k + 1) * (k + 2)))
        (∑' i : Complex.UpperHalfZetaZeroIdx,
          2 * ((y : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
            ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
              (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re)
      linarith
    have hpow_ge : pow_min ≤ y ^ (k - 1) := by
      rcases le_or_gt 0 (k - 1) with hk1_nn | hk1_neg
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow two_pos.le hy hk1_nn)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hy_pos hy_le hk1_neg.le)
    calc |explicitFormulaRem k y| ≤ max C_int 0 := hrem_le.trans (le_max_left _ _)
      _ = (max C_int 0 / pow_min) * pow_min := by field_simp [hpow_min_pos.ne']
      _ ≤ max (max C_err3 1) (max C_int 0 / pow_min) * y ^ (k - 1) := by
          gcongr; exact le_max_right _ _
  · have hX₃_le : X₃ ≤ y := (le_max_right 2 X₃).trans hy_gt.le
    have hb := hX₃ y hX₃_le
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))

private lemma abs_part1_zeroTerm_le (hRH : RiemannHypothesis) {k x δ : ℝ} (hx : 4 ≤ x)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (i : Complex.UpperHalfZetaZeroIdx) :
    let α : ℝ := k + 3 / 2
    let C₀ : ℝ := |α| * Real.exp (|α| / 2) +
      (α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) / 2 +
      (2 * |α| + 1 + |α * (α - 1)|)
    let γ := (Complex.zetaZeroVal i.1).im
    ‖-((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
        (2 * (((Real.exp δ * x : ℝ) : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
          ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
            (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re -
         2 * (((Real.exp (-δ) * x : ℝ) : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
          ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
            (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) -
      (-2 * x ^ (k + 1 / 2 : ℝ) *
        ((Real.sin (γ * δ) / (γ * δ)) * (Real.sin (γ * Real.log x) / γ)))‖ ≤
      2 * C₀ * x ^ (k + 1 / 2 : ℝ) * (1 / γ ^ 2) := by
  intro α C₀ γ
  set ρ : ℂ := Complex.zetaZeroVal i.1
  have hx_pos : 0 < x := by linarith
  have hρ_re : ρ.re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH i.1
  have hρ_im : 1 ≤ ρ.im := one_le_upperHalfZetaZero_im i
  have hcpow₂ : ((Real.exp δ * x : ℝ) : ℂ) ^ (ρ + (k : ℂ) + 1) =
      (x : ℂ) ^ (ρ + (k : ℂ) + 1) * Complex.exp ((δ : ℂ) * (ρ + (k : ℂ) + 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
      ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hx_pos.le,
      Real.log_mul (Real.exp_pos _).ne' hx_pos.ne', Real.log_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hcpow₁ : ((Real.exp (-δ) * x : ℝ) : ℂ) ^ (ρ + (k : ℂ) + 1) =
      (x : ℂ) ^ (ρ + (k : ℂ) + 1) * Complex.exp (-((δ : ℂ) * (ρ + (k : ℂ) + 1))) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
      ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hx_pos.le,
      Real.log_mul (Real.exp_pos _).ne' hx_pos.ne', Real.log_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  change ‖-((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
      (2 * (((Real.exp δ * x : ℝ) : ℂ) ^ (ρ + (k : ℂ) + 1) /
        ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))).re -
       2 * (((Real.exp (-δ) * x : ℝ) : ℂ) ^ (ρ + (k : ℂ) + 1) /
        ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))).re) -
    (-2 * x ^ (k + 1 / 2 : ℝ) *
      ((Real.sin (ρ.im * δ) / (ρ.im * δ)) * (Real.sin (ρ.im * Real.log x) / ρ.im)))‖ ≤ _
  have hterm_eq :
      -((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
        (2 * (((Real.exp δ * x : ℝ) : ℂ) ^ (ρ + (k : ℂ) + 1) /
          ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))).re -
         2 * (((Real.exp (-δ) * x : ℝ) : ℂ) ^ (ρ + (k : ℂ) + 1) /
          ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))).re) -
      (-2 * x ^ (k + 1 / 2 : ℝ) *
        ((Real.sin (ρ.im * δ) / (ρ.im * δ)) * (Real.sin (ρ.im * Real.log x) / ρ.im))) =
    -2 * (((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
      ((x : ℂ) ^ (ρ + (k : ℂ) + 1) *
        (Complex.exp ((δ : ℂ) * (ρ + (k : ℂ) + 1)) -
          Complex.exp (-((δ : ℂ) * (ρ + (k : ℂ) + 1)))) /
        ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))).re -
      x ^ (k + 1 / 2 : ℝ) *
        ((Real.sin (ρ.im * δ) / (ρ.im * δ)) * (Real.sin (ρ.im * Real.log x) / ρ.im))) := by
    rw [hcpow₂, hcpow₁]
    set z₁ := (x : ℂ) ^ (ρ + (k : ℂ) + 1) *
      Complex.exp ((δ : ℂ) * (ρ + (k : ℂ) + 1)) / ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))
    set z₂ := (x : ℂ) ^ (ρ + (k : ℂ) + 1) *
      Complex.exp (-((δ : ℂ) * (ρ + (k : ℂ) + 1))) / ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))
    have hdiff_re : 2 * z₁.re - 2 * z₂.re =
        2 * ((x : ℂ) ^ (ρ + (k : ℂ) + 1) *
          (Complex.exp ((δ : ℂ) * (ρ + (k : ℂ) + 1)) -
            Complex.exp (-((δ : ℂ) * (ρ + (k : ℂ) + 1)))) /
          ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))).re := by
      rw [← mul_sub, ← Complex.sub_re]
      congr 2
      dsimp only [z₁, z₂]
      ring
    rw [hdiff_re]
    ring
  rw [hterm_eq, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos two_pos]
  have hpt := abs_re_zero_term_sub_sin_prod_le (k := k) hx hδ0 hδ1 hρ_re hρ_im
  calc 2 * |((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          ((x : ℂ) ^ (ρ + (k : ℂ) + 1) *
            (Complex.exp ((δ : ℂ) * (ρ + (k : ℂ) + 1)) -
              Complex.exp (-((δ : ℂ) * (ρ + (k : ℂ) + 1)))) /
            ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))).re -
          x ^ (k + 1 / 2 : ℝ) *
            ((Real.sin (ρ.im * δ) / (ρ.im * δ)) * (Real.sin (ρ.im * Real.log x) / ρ.im))|
      ≤ 2 * (C₀ * x ^ (k + 1 / 2 : ℝ) / ρ.im ^ 2) := mul_le_mul_of_nonneg_left hpt two_pos.le
    _ = 2 * C₀ * x ^ (k + 1 / 2 : ℝ) * (1 / γ ^ 2) := by dsimp only [γ, ρ]; ring

private lemma abs_part3_rem_diff_le {k M₃ x δ : ℝ} (hM₃_pos : 0 < M₃)
    (hM₃ : ∀ {y : ℝ}, 2 ≤ y → |explicitFormulaRem k y| ≤ M₃ * y ^ (k - 1))
    (hx : 4 ≤ x) (hδ_lo : 1 / (2 * x) ≤ δ) (hδ_hi : δ ≤ 1 / 2) :
    |((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
      (explicitFormulaRem k (Real.exp δ * x) - explicitFormulaRem k (Real.exp (-δ) * x))| ≤
      2 * M₃ * max ((1 / 2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ (k - 1)) * x ^ (k + 1 / 2 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hsinh_ge : 2 * δ ≤ Real.exp δ - Real.exp (-δ) := exp_sub_exp_neg_ge_two_mul hδ_pos.le
  have hsinh_pos : 0 < Real.exp δ - Real.exp (-δ) := by linarith
  have hden_ge_one : 1 ≤ (Real.exp δ - Real.exp (-δ)) * x := by
    have : 1 ≤ 2 * δ * x := by
      have h1 := mul_le_mul_of_nonneg_right hδ_lo (by positivity : 0 ≤ 2 * x)
      linarith [show 1 / (2 * x) * (2 * x) = 1 by field_simp [hx_pos.ne']]
    nlinarith
  have he1 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have hexp_half_gt_half : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
    simpa [one_div] using inv_strictAnti₀ (Real.exp_pos (1 / 2 : ℝ)) he1
  have hc₁_lo : (1 / 2 : ℝ) ≤ Real.exp (-δ) := by
    have : Real.exp (-1 / 2 : ℝ) ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hc₂_lo : (1 / 2 : ℝ) ≤ Real.exp δ := by linarith [Real.one_le_exp hδ_pos.le]
  have hc₂_hi : Real.exp δ ≤ 2 := by
    have : Real.exp δ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hδ_hi
    linarith
  have hc₁_hi : Real.exp (-δ) ≤ 2 := by
    have : Real.exp (-δ) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hy₁_ge2 : 2 ≤ Real.exp (-δ) * x := by nlinarith
  have hy₂_ge2 : 2 ≤ Real.exp δ * x := by nlinarith
  have hpow_bd : ∀ {c : ℝ}, 1 / 2 ≤ c → c ≤ 2 →
      (c * x) ^ (k - 1) ≤
        max ((1 / 2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ (k - 1)) * x ^ (k + 1 / 2 : ℝ) := by
    intro c hc_lo hc_hi
    have hc_pos : 0 < c := by linarith
    rw [Real.mul_rpow hc_pos.le hx_pos.le]
    have hc_rpow : c ^ (k - 1) ≤ max ((1 / 2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ (k - 1)) := by
      rcases le_or_gt 0 (k - 1) with hk1_nn | hk1_neg
      · exact (le_max_right _ _).trans' (Real.rpow_le_rpow hc_pos.le hc_hi hk1_nn)
      · exact (le_max_left _ _).trans'
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hc_lo hk1_neg.le)
    have hx_rpow : x ^ (k - 1) ≤ x ^ (k + 1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact mul_le_mul hc_rpow hx_rpow (Real.rpow_nonneg hx_pos.le _)
      (le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _))
  rw [abs_mul, abs_inv, abs_of_pos (mul_pos hsinh_pos hx_pos)]
  have hinv_le1 : ((Real.exp δ - Real.exp (-δ)) * x)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hden_ge_one
  calc ((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          |explicitFormulaRem k (Real.exp δ * x) - explicitFormulaRem k (Real.exp (-δ) * x)|
      ≤ 1 * (|explicitFormulaRem k (Real.exp δ * x)| +
          |explicitFormulaRem k (Real.exp (-δ) * x)|) :=
        mul_le_mul hinv_le1 (abs_sub _ _) (abs_nonneg _) zero_le_one
    _ ≤ M₃ * (Real.exp δ * x) ^ (k - 1) + M₃ * (Real.exp (-δ) * x) ^ (k - 1) := by
        rw [one_mul]; exact add_le_add (hM₃ hy₂_ge2) (hM₃ hy₁_ge2)
    _ ≤ M₃ * (max ((1 / 2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ (k - 1)) * x ^ (k + 1 / 2 : ℝ)) +
          M₃ * (max ((1 / 2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ (k - 1)) * x ^ (k + 1 / 2 : ℝ)) := by
        gcongr
        · exact hpow_bd hc₂_lo hc₂_hi
        · exact hpow_bd hc₁_lo hc₁_hi
    _ = 2 * M₃ * max ((1 / 2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ (k - 1)) * x ^ (k + 1 / 2 : ℝ) := by ring

private lemma abs_part1_tsum_le (hRH : RiemannHypothesis) {k x δ : ℝ} (hx : 4 ≤ x)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let α : ℝ := k + 3 / 2
    let C₀ : ℝ := |α| * Real.exp (|α| / 2) +
      (α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) / 2 +
      (2 * |α| + 1 + |α * (α - 1)|)
    let S_im2 : ℝ := ∑' i : Complex.UpperHalfZetaZeroIdx, 1 / (Complex.zetaZeroVal i.1).im ^ 2
    |∑' i : Complex.UpperHalfZetaZeroIdx,
      (-((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          (2 * (((Real.exp δ * x : ℝ) : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
            ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
              (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re -
           2 * (((Real.exp (-δ) * x : ℝ) : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
            ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
              (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) -
        (-2 * x ^ (k + 1 / 2 : ℝ) *
          ((Real.sin ((Complex.zetaZeroVal i.1).im * δ) /
            ((Complex.zetaZeroVal i.1).im * δ)) *
           (Real.sin ((Complex.zetaZeroVal i.1).im * Real.log x) /
             (Complex.zetaZeroVal i.1).im))))| ≤
      2 * C₀ * S_im2 * x ^ (k + 1 / 2 : ℝ) := by
  intro α C₀ S_im2
  have hpt := abs_part1_zeroTerm_le hRH (k := k) hx hδ0 hδ1
  have hsum_dom := (summable_upperHalf_inv_im_sq hRH).mul_left (2 * C₀ * x ^ (k + 1 / 2 : ℝ))
  have hsum_norm := hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
  rw [← Real.norm_eq_abs]
  calc _ ≤ _ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ _ := Summable.tsum_le_tsum hpt hsum_norm hsum_dom
    _ = 2 * C₀ * S_im2 * x ^ (k + 1 / 2 : ℝ) := by rw [tsum_mul_left]; ring

private lemma smoothed_psiPow_sub_residue_bound (hRH : RiemannHypothesis) {k : ℝ} (hk : -1 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x δ : ℝ}, 4 ≤ x → 1 / (2 * x) ≤ δ → δ ≤ 1 / 2 →
      |((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x), (psiPow k u - u ^ (k + 1) / (k + 1))) -
        (-2 * x ^ (k + 1 / 2 : ℝ) *
          ∑' i : Complex.UpperHalfZetaZeroIdx,
            let γ := (Complex.zetaZeroVal i.1).im
            (Real.sin (γ * δ) / (γ * δ)) * (Real.sin (γ * Real.log x) / γ)) -
        (residueTerm k (Real.exp δ * x) - residueTerm k (Real.exp (-δ) * x)) /
          ((Real.exp δ - Real.exp (-δ)) * x)| ≤
        C * x ^ (k + 1 / 2 : ℝ) := by
  have hk1_pos : 0 < k + 1 := by linarith
  have hk2_pos : 0 < k + 2 := by linarith
  obtain ⟨M₃, hM₃_pos, hM₃⟩ := abs_explicitFormulaRem_le hRH hk
  have hsum_inv_im2 := summable_upperHalf_inv_im_sq hRH
  let S_im2 : ℝ := ∑' i : Complex.UpperHalfZetaZeroIdx, 1 / (Complex.zetaZeroVal i.1).im ^ 2
  have hS_im2_nn : 0 ≤ S_im2 := tsum_nonneg fun _ ↦ by positivity
  let α : ℝ := k + 3 / 2
  let C_zero : ℝ := |α| * Real.exp (|α| / 2) +
    (α ^ 2 * Real.exp (|α| / 2) + Real.exp (1 / 2)) / 2 +
    (2 * |α| + 1 + |α * (α - 1)|)
  let C_rem3 : ℝ := 2 * M₃ * max ((1 / 2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ (k - 1))
  refine ⟨2 * C_zero * S_im2 + C_rem3 + 1, by positivity, fun {x δ} hx hδ_lo hδ_hi ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hint_sub : (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
      (psiPow k u - u ^ (k + 1) / (k + 1))) =
      ((∫ t in (2 : ℝ)..(Real.exp δ * x), psiPow k t) -
        (∫ t in (2 : ℝ)..(Real.exp (-δ) * x), psiPow k t)) -
      ((Real.exp δ * x) ^ (k + 2) / ((k + 1) * (k + 2)) -
        (Real.exp (-δ) * x) ^ (k + 2) / ((k + 1) * (k + 2))) := by
    have hi_psi_y₁ : IntervalIntegrable (psiPow k) volume 2 (Real.exp (-δ) * x) :=
      (psiPow_mono_right k).intervalIntegrable
    have hi_psi_mid : IntervalIntegrable (psiPow k) volume (Real.exp (-δ) * x) (Real.exp δ * x) :=
      (psiPow_mono_right k).intervalIntegrable
    have hi_pow_mid : IntervalIntegrable (fun u : ℝ ↦ u ^ (k + 1) / (k + 1)) volume
        (Real.exp (-δ) * x) (Real.exp δ * x) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < k + 1)).div_const _
    rw [intervalIntegral.integral_sub hi_psi_mid hi_pow_mid,
      ← intervalIntegral.integral_add_adjacent_intervals hi_psi_y₁ hi_psi_mid,
      intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith : -1 < k + 1)),
      show k + 1 + 1 = k + 2 by ring]
    field_simp [hk1_pos.ne', hk2_pos.ne']; ring
  let f_exact : Complex.UpperHalfZetaZeroIdx → ℝ := fun i ↦
    2 * (((Real.exp δ * x : ℝ) : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
      ((Complex.zetaZeroVal i.1 + (k : ℂ)) * (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re -
    2 * (((Real.exp (-δ) * x : ℝ) : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
      ((Complex.zetaZeroVal i.1 + (k : ℂ)) * (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re
  let f_main : Complex.UpperHalfZetaZeroIdx → ℝ := fun i ↦
    let γ := (Complex.zetaZeroVal i.1).im
    (Real.sin (γ * δ) / (γ * δ)) * (Real.sin (γ * Real.log x) / γ)
  have hsum_main : Summable f_main := by
    refine (hsum_inv_im2.mul_left δ⁻¹).of_norm_bounded fun i ↦ ?_
    dsimp only [f_main]; set γ := (Complex.zetaZeroVal i.1).im
    have hγ_pos : 0 < γ := i.2
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_of_pos (mul_pos hγ_pos hδ_pos),
      abs_of_pos hγ_pos]
    calc |Real.sin (γ * δ)| / (γ * δ) * (|Real.sin (γ * Real.log x)| / γ)
        ≤ (1 / (γ * δ)) * (1 / γ) := by gcongr <;> exact Real.abs_sin_le_one _
      _ = δ⁻¹ * (1 / γ ^ 2) := by field_simp [hγ_pos.ne', hδ_pos.ne']
  have hsum_y₂ := summable_upperHalf_zeroTerm hRH (k := k) (by positivity : 0 < Real.exp δ * x)
  have hsum_y₁ := summable_upperHalf_zeroTerm hRH (k := k) (by positivity : 0 < Real.exp (-δ) * x)
  have hsum_exact : Summable f_exact := hsum_y₂.sub hsum_y₁
  have hdecomp_total :
      ((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x), (psiPow k u - u ^ (k + 1) / (k + 1))) -
        (-2 * x ^ (k + 1 / 2 : ℝ) * ∑' i, f_main i) -
        (residueTerm k (Real.exp δ * x) - residueTerm k (Real.exp (-δ) * x)) /
          ((Real.exp δ - Real.exp (-δ)) * x) =
      (∑' i : Complex.UpperHalfZetaZeroIdx,
        (-((Real.exp δ - Real.exp (-δ)) * x)⁻¹ * f_exact i -
          (-2 * x ^ (k + 1 / 2 : ℝ) * f_main i))) +
      ((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
        (explicitFormulaRem k (Real.exp δ * x) - explicitFormulaRem k (Real.exp (-δ) * x)) := by
    have htsum_eq :
        (∑' i : Complex.UpperHalfZetaZeroIdx,
          (-((Real.exp δ - Real.exp (-δ)) * x)⁻¹ * f_exact i -
            (-2 * x ^ (k + 1 / 2 : ℝ) * f_main i))) =
        -((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          ((∑' i : Complex.UpperHalfZetaZeroIdx,
              2 * (((Real.exp δ * x : ℝ) : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
                ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
                  (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) -
            (∑' i : Complex.UpperHalfZetaZeroIdx,
              2 * (((Real.exp (-δ) * x : ℝ) : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
                ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
                  (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re)) -
          (-2 * x ^ (k + 1 / 2 : ℝ) * ∑' i, f_main i) := by
      rw [Summable.tsum_sub (hsum_exact.mul_left (-((Real.exp δ - Real.exp (-δ)) * x)⁻¹))
        (hsum_main.mul_left (-2 * x ^ (k + 1 / 2 : ℝ))), tsum_mul_left, tsum_mul_left]
      congr 2; exact hsum_y₂.tsum_sub hsum_y₁
    rw [htsum_eq, hint_sub]
    dsimp only [explicitFormulaRem]
    ring
  have hpart1_bd := abs_part1_tsum_le hRH (k := k) hx hδ_pos hδ_hi
  have hpart3_bd := abs_part3_rem_diff_le hM₃_pos hM₃ hx hδ_lo hδ_hi
  rw [hdecomp_total]
  have hx_pow_nn : 0 ≤ x ^ (k + 1 / 2 : ℝ) := Real.rpow_nonneg hx_pos.le _
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * C_zero * S_im2 * x ^ (k + 1 / 2 : ℝ) + C_rem3 * x ^ (k + 1 / 2 : ℝ) :=
        add_le_add hpart1_bd hpart3_bd
    _ ≤ (2 * C_zero * S_im2 + C_rem3 + 1) * x ^ (k + 1 / 2 : ℝ) := by nlinarith

/-- **Exact constant-$s=0$-residue smoothed average formula for $-1 < k < 0$**: assuming the
Riemann Hypothesis and $-1 < k < 0$, the $s = 0$ residue contributes the exact constant
$-(\zeta'/\zeta)(-k)$ while the $s = -1$ residue cancels, leaving a remainder of size
$O_k(x^{k + 1/2})$ uniformly for $x \ge 4$ and $\frac{1}{2x} \le \delta \le \frac{1}{2}$. -/
theorem exists_bound_smoothed_psiPow_sub_residue_const (hRH : RiemannHypothesis) {k : ℝ}
    (hk0 : -1 < k) (hk1 : k < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x δ : ℝ}, 4 ≤ x → 1 / (2 * x) ≤ δ → δ ≤ 1 / 2 →
      |((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x), (psiPow k u - u ^ (k + 1) / (k + 1))) -
        (-2 * x ^ (k + 1 / 2 : ℝ) *
          ∑' i : Complex.UpperHalfZetaZeroIdx,
            let γ := (Complex.zetaZeroVal i.1).im
            (Real.sin (γ * δ) / (γ * δ)) * (Real.sin (γ * Real.log x) / γ)) -
        (-logDeriv riemannZeta ((-k : ℝ) : ℂ)).re| ≤
        C * x ^ (k + 1 / 2 : ℝ) := by
  obtain ⟨C, hC_pos, hbd⟩ := smoothed_psiPow_sub_residue_bound hRH hk0
  refine ⟨C, hC_pos, fun {x δ} hx hδ_lo hδ_hi ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  rw [← residueTerm_diff_div_eq_of_Ioo hk0 hk1 hx_pos hδ_pos]
  exact hbd hx hδ_lo hδ_hi

/-- **General smoothed average formula for $\psi_k(u) - u^{k+1}/(k+1)$ for all $k > -1$**:
assuming the Riemann Hypothesis and $k > -1$, there exists a constant $C > 0$ depending only on $k$
such that uniformly for all $x \ge 4$ and $\frac{1}{2x} \le \delta \le \frac{1}{2}$,
$$\left|\frac{1}{(e^{\delta} - e^{-\delta}) x} \int_{e^{-\delta} x}^{e^{\delta} x}
  \left(\psi_k(u) - \frac{u^{k+1}}{k+1}\right) du -
  \left(-2 x^{k + 1/2} \sum_{\gamma > 0} \frac{\sin(\gamma \delta)}{\gamma \delta}
    \frac{\sin(\gamma \log x)}{\gamma}\right)\right| \le C (x^{k + 1/2} + 1).$$ -/
theorem lemma6_smoothed_psiPow_general (hRH : RiemannHypothesis) {k : ℝ} (hk : -1 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x δ : ℝ}, 4 ≤ x → 1 / (2 * x) ≤ δ → δ ≤ 1 / 2 →
      |((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x), (psiPow k u - u ^ (k + 1) / (k + 1))) -
        (-2 * x ^ (k + 1 / 2 : ℝ) *
          ∑' i : Complex.UpperHalfZetaZeroIdx,
            let γ := (Complex.zetaZeroVal i.1).im
            (Real.sin (γ * δ) / (γ * δ)) * (Real.sin (γ * Real.log x) / γ))| ≤
        C * (x ^ (k + 1 / 2 : ℝ) + 1) := by
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ := smoothed_psiPow_sub_residue_bound hRH hk
  obtain ⟨C_res, hC_res_pos, hC_res⟩ := abs_residueTerm_diff_div_le_general hk
  refine ⟨C₁ + C_res, by positivity, fun {x δ} hx hδ_lo hδ_hi ↦ ?_⟩
  have htri : ∀ a b : ℝ, |a| ≤ |a - b| + |b| := fun a b ↦ by
    simpa only [sub_add_cancel] using abs_add_le (a - b) b
  exact (htri _ _).trans
    ((add_le_add (hbd₁ hx hδ_lo hδ_hi) (hC_res hx hδ_lo hδ_hi)).trans (by nlinarith))

/-- **Smoothed average formula for $\psi_k(u) - u^{k+1}/(k+1)$ (`Lemma \ref{Lemma6}`,
`main.tex:258–265`)**: assuming the Riemann Hypothesis and $k \ge -1/2$, there exists a constant
$C > 0$ depending only on $k$ such that uniformly for all $x \ge 4$ and
$\frac{1}{2x} \le \delta \le \frac{1}{2}$,
$$\left|\frac{1}{(e^{\delta} - e^{-\delta}) x} \int_{e^{-\delta} x}^{e^{\delta} x}
  \left(\psi_k(u) - \frac{u^{k+1}}{k+1}\right) du -
  \left(-2 x^{k + 1/2} \sum_{\gamma > 0} \frac{\sin(\gamma \delta)}{\gamma \delta}
    \frac{\sin(\gamma \log x)}{\gamma}\right)\right| \le C x^{k + 1/2}.$$ -/
theorem lemma6_smoothed_psiPow (hRH : RiemannHypothesis) {k : ℝ} (hk : -(1 / 2 : ℝ) ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x δ : ℝ}, 4 ≤ x → 1 / (2 * x) ≤ δ → δ ≤ 1 / 2 →
      |((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x), (psiPow k u - u ^ (k + 1) / (k + 1))) -
        (-2 * x ^ (k + 1 / 2 : ℝ) *
          ∑' i : Complex.UpperHalfZetaZeroIdx,
            let γ := (Complex.zetaZeroVal i.1).im
            (Real.sin (γ * δ) / (γ * δ)) * (Real.sin (γ * Real.log x) / γ))| ≤
        C * x ^ (k + 1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hgen⟩ := lemma6_smoothed_psiPow_general hRH (by linarith : -1 < k)
  refine ⟨2 * C₀, by positivity, fun {x δ} hx hδ_lo hδ_hi ↦ ?_⟩
  have h1_le : (1 : ℝ) ≤ x ^ (k + 1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by linarith)
  exact (hgen hx hδ_lo hδ_hi).trans (by nlinarith)

/-- Zero-axiom `_of_rh` companion alias of `lemma6_smoothed_psiPow_general` (`0`-axiom under an
explicit `RiemannHypothesis` binder). -/
theorem lemma6_smoothed_psiPow_general_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : -1 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x δ : ℝ}, 4 ≤ x → 1 / (2 * x) ≤ δ → δ ≤ 1 / 2 →
      |((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
            (psiPow k u - u ^ (k + 1) / (k + 1))) -
        (-2 * x ^ (k + 1 / 2 : ℝ) *
          ∑' i : Complex.UpperHalfZetaZeroIdx,
            let γ := (Complex.zetaZeroVal i.1).im
            (Real.sin (γ * δ) / (γ * δ)) * (Real.sin (γ * Real.log x) / γ))| ≤
        C * (x ^ (k + 1 / 2 : ℝ) + 1) :=
  lemma6_smoothed_psiPow_general hRH hk

/-- Zero-axiom `_of_rh` companion alias of `lemma6_smoothed_psiPow` (`0`-axiom under an explicit
`RiemannHypothesis` binder). -/
theorem lemma6_smoothed_psiPow_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : -(1 / 2 : ℝ) ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x δ : ℝ}, 4 ≤ x → 1 / (2 * x) ≤ δ → δ ≤ 1 / 2 →
      |((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
            (psiPow k u - u ^ (k + 1) / (k + 1))) -
        (-2 * x ^ (k + 1 / 2 : ℝ) *
          ∑' i : Complex.UpperHalfZetaZeroIdx,
            let γ := (Complex.zetaZeroVal i.1).im
            (Real.sin (γ * δ) / (γ * δ)) * (Real.sin (γ * Real.log x) / γ))| ≤
        C * x ^ (k + 1 / 2 : ℝ) :=
  lemma6_smoothed_psiPow hRH hk

end

end Papers.arxiv_2209_12845
