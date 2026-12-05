module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camosso Simone, "The half-form
   $\sqrt{dx}$", arXiv:2205.15017 (v1), https://arxiv.org/abs/2205.15017. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2205_15017.CorrectedIntegral

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Relation Between $\sqrt{dx}$ and the Riemann–Liouville Half-Integral

Formalizes the comparison between the corrected half-form integral
$\prescript{}{\gamma}{\int_{[a,b]}} 1\,\sqrt{dx}$ and the left-sided Riemann–Liouville
fractional integral $D_{[a,b]}^{-1/2} f = \frac{1}{\Gamma(1/2)} \int_a^b (b - t)^{-1/2} f(t)\,dt$,
together with the Euler Beta integral formula on $[0, x]$, from Section VI of S. Camosso,
*The half-form $\sqrt{dx}$* (`arXiv:2205.15017v1`).

## Main declarations

- `Papers.«arxiv-2205.15017».halfRiemannLiouville_eq_integral`: explicit integral formula
  $D_{[a,b]}^{-1/2} f = \frac{1}{\Gamma(1/2)} \int_{(a, b)} (b - t)^{-1/2} f(t)\,dt$ via
  `MeasureTheory.riemannLiouvilleIntegral`.
- `Papers.«arxiv-2205.15017».halfRiemannLiouville_one`: evaluation
  $D_{[a,b]}^{-1/2} 1 = \frac{2}{\Gamma(1/2)} \sqrt{b - a}$ for $a \le b$.
- `Papers.«arxiv-2205.15017».beta_intervalIntegral`: scaled Euler Beta integral
  $\int_0^x (x - y)^d y^b\,dy = \frac{\Gamma(d + 1)\Gamma(b + 1)}{\Gamma(b + d + 2)} x^{b + d + 1}$
  for $x > 0$ and $d, b > -1$.
- `Papers.«arxiv-2205.15017».correctedHalfIntegral_one_eq_halfRiemannLiouville`: comparison identity
  $\prescript{}{\gamma}{\int_{[a,b]}} 1\,\sqrt{dx} = \frac{\Gamma(1/2)}{2} D_{[a,b]}^{-1/2} 1$
  for all $a \le b$.

## Source correspondence

* `main.tex` (`arXiv:2205.15017v1`):
  - Eq. (18) (`\label{fractional_calculus1}`, lines 245–248): `halfRiemannLiouville_eq_integral`.
  - Eq. (19) (`\label{fractional_calculus2}`, lines 252–255): `halfRiemannLiouville_one`.
  - Eq. (20) (`\label{fractional_calculus3}`, lines 259–262): `beta_intervalIntegral`.
  - Eq. (21) (`\label{fractional_calculus2mod}`, lines 266–269):
    `correctedHalfIntegral_one_eq_halfRiemannLiouville`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2205_15017

/-- Explicit integral formula for the Riemann–Liouville fractional integral of order $1/2$ on
$[a, b]$:
$D_{[a,b]}^{-1/2} f = \frac{1}{\Gamma(1/2)} \int_{(a, b)} (b - t)^{-1/2} f(t)\,dt$. -/
theorem halfRiemannLiouville_eq_integral (f : ℝ → ℝ) (a b : ℝ) :
    MeasureTheory.riemannLiouvilleIntegral (1 / 2) a f b =
      (1 / Real.Gamma (1 / 2)) * ∫ t in Ioo a b, (b - t) ^ (-(1 / 2 : ℝ)) * f t := by
  rw [MeasureTheory.riemannLiouvilleIntegral_def]
  have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hexp, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  ring

/-- Evaluation of the Riemann–Liouville fractional integral of order $1/2$ on the constant
function $1$: $D_{[a,b]}^{-1/2} 1 = \frac{2}{\Gamma(1/2)} \sqrt{b - a}$ for all $a \le b$. -/
theorem halfRiemannLiouville_one {a b : ℝ} (hab : a ≤ b) :
    MeasureTheory.riemannLiouvilleIntegral (1 / 2) a (fun _ ↦ (1 : ℝ)) b =
      (2 / Real.Gamma (1 / 2)) * Real.sqrt (b - a) := by
  rw [MeasureTheory.riemannLiouvilleIntegral_const (by norm_num : (0 : ℝ) < 1 / 2) hab (1 : ℝ)]
  have hgam : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) :=
    Real.Gamma_add_one (by norm_num)
  rw [smul_eq_mul, mul_one, hgam, ← Real.sqrt_eq_rpow]
  ring

/-- Scaled Euler Beta integral on $[0, x]$:
$\int_0^x (x - y)^d y^b\,dy = \frac{\Gamma(d + 1)\Gamma(b + 1)}{\Gamma(b + d + 2)} x^{b + d + 1}$
for $x > 0$, $d > -1$, and $b > -1$. -/
theorem beta_intervalIntegral {x d b : ℝ} (hx : 0 < x) (hd : -1 < d) (hb : -1 < b) :
    ∫ y in (0 : ℝ)..x, (x - y) ^ d * y ^ b =
      (Real.Gamma (d + 1) * Real.Gamma (b + 1) / Real.Gamma (b + d + 2)) * x ^ (b + d + 1) := by
  have hd1 : 0 < d + 1 := by linarith
  have hgam_ne : Real.Gamma (d + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hd1)
  have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow hd1 hb hx
  rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
  have hlhs :
      (∫ t in Ioo (0 : ℝ) x, ((x - t) ^ (d + 1 - 1) / Real.Gamma (d + 1)) • (t - 0) ^ b) =
        (Real.Gamma (d + 1))⁻¹ * ∫ y in (0 : ℝ)..x, (x - y) ^ d * y ^ b := by
    rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul, add_sub_cancel_right, sub_zero]
    ring
  rw [hlhs, sub_zero, show d + 1 + b + 1 = b + d + 2 by ring,
    show d + 1 + b = b + d + 1 by ring] at hrl
  have hmul := congrArg (fun z ↦ Real.Gamma (d + 1) * z) hrl
  rw [← mul_assoc, mul_inv_cancel₀ hgam_ne, one_mul] at hmul
  calc
    ∫ y in (0 : ℝ)..x, (x - y) ^ d * y ^ b
        = Real.Gamma (d + 1) * (Real.Gamma (b + 1) / Real.Gamma (b + d + 2) * x ^ (b + d + 1)) :=
          hmul
    _ = (Real.Gamma (d + 1) * Real.Gamma (b + 1) / Real.Gamma (b + d + 2)) * x ^ (b + d + 1) := by
          ring

/-- Comparison identity between the corrected half-form integral and the Riemann–Liouville
fractional integral of order $1/2$:
$\prescript{}{\gamma}{\int_{[a,b]}} 1\,\sqrt{dx} = \frac{\Gamma(1/2)}{2} D_{[a,b]}^{-1/2} 1$
for all $a \le b$. -/
theorem correctedHalfIntegral_one_eq_halfRiemannLiouville {a b : ℝ} (hab : a ≤ b) :
    correctedHalfIntegral (fun _ ↦ 1) a b =
      (Real.Gamma (1 / 2) / 2) *
        MeasureTheory.riemannLiouvilleIntegral (1 / 2) a (fun _ ↦ (1 : ℝ)) b := by
  have hgam_ne : Real.Gamma (1 / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2))
  rw [correctedHalfIntegral_one hab, halfRiemannLiouville_one hab]
  field_simp [hgam_ne]

end Papers.arxiv_2205_15017
