module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C. Bronski, Lingyun Ding, Richard M.
   McLaughlin, "Correlation function of a random scalar field evolving with a rapidly
   fluctuating Gaussian process", arXiv:2202.11223v1, https://arxiv.org/abs/2202.11223. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.Asymptotics
public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.Basic
public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.DufresneMoments
public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.Kernel
public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.NegativeMoments
public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.Recurrence
public import Papers.arxiv_2202_11223.RandomStrainFlow
public import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Exponential Brownian Functional Moments and Scalar Intermittency in Random Strain Flow

This module formalizes the second half of Section 6.2 (`MomentClosure.tex` lines 645–711) of
Jared C. Bronski, Lingyun Ding, and Richard M. McLaughlin, *"Correlation function of a random
scalar field evolving with a rapidly fluctuating Gaussian process"* (`arXiv:2202.11223v1`), proved
under standard Lean axioms (using `ProbabilityTheory.dufresne_complex_moment_expBrownianFunctional`
from `PaperLib.Probability.BrownianMotion.ExponentialFunctional.DufresneMoments`).

## Main declarations

- `Papers.arxiv_2202_11223.strainOriginScalar`,
  `Papers.arxiv_2202_11223.strainPathwiseSol_origin_eq_strainOriginScalar`,
  `Papers.arxiv_2202_11223.integral_strainPathwiseSol_origin`: origin scalar random variable
  $X_t = g (4 \pi A_{g^2 t})^{-1/2}$, Brownian scaling bridge from the general-$\kappa$ pathwise
  line-source kernel at $(x, x_0) = (0, 0)$, and exact expectation consistency with
  `strainMeanLineSol κ g 0 t`.
- `Papers.arxiv_2202_11223.strain_neg_moment_recurrence`,
  `Papers.arxiv_2202_11223.strain_dufresne_complex_moment`,
  `Papers.arxiv_2202_11223.strain_dufresneKernel_of_ne_neg_one`,
  `Papers.arxiv_2202_11223.strain_dufresneKernel_neg_one`,
  `Papers.arxiv_2202_11223.strain_inv_moment_eq_coth_integral`,
  `Papers.arxiv_2202_11223.integral_strainOriginScalar`: Lemmas 6.1–6.3 of Section 6.2 and exact
  mean $\mathbb{E}[X_t] = (4 \pi t)^{-1/2}$.
- `Papers.arxiv_2202_11223.strain_inv_moment_three_term_isBigO`,
  `Papers.arxiv_2202_11223.sq_strainOriginScalar_three_term_isBigO`,
  `Papers.arxiv_2202_11223.variance_strainOriginScalar_four_term_isBigO`: $\mathcal{O}(t^{-7/2})$
  asymptotic expansions for $\mathbb{E}[A_t^{-1}]$, $\mathbb{E}[X_t^2]$, and $\mathrm{Var}[X_t]$.
- `Papers.arxiv_2202_11223.printed_pos_moment_asymptotic_false_at_two`,
  `Papers.arxiv_2202_11223.repaired_neg_moment_asymptotic_inv`,
  `Papers.arxiv_2202_11223.rpow_strainOriginScalar_asymptotic_inv`: canonical Wiener-space
  counterexample to the printed positive-exponent moment display at $n = 2$, repaired general
  negative-moment asymptotic $\mathbb{E}[A_t^{-n}]$, and leading-order expansion of
  $\mathbb{E}[X_t^n]$ for all real $n > 0$.
- `Papers.arxiv_2202_11223.normalizedCentralMoment`,
  `Papers.arxiv_2202_11223.tendsto_normalizedCentralMoment_strainOriginScalar_div`,
  `Papers.arxiv_2202_11223.isEquivalent_normalizedCentralMoment_strainOriginScalar`,
  `Papers.arxiv_2202_11223.tendsto_normalizedCentralMoment_strainOriginScalar_atTop`,
  `Papers.arxiv_2202_11223.wienerSpace_strainOriginScalar_intermittency_witness`: exact long-time
  asymptotic law $\sim (2\pi)^{(n-2)/4} g^{n/2 - 1} \Gamma(n/2) t^{(n-2)/4}$ and divergence to
  $+\infty$ of all normalized central moments ($n \ge 3$), establishing scalar intermittency.

## Source correspondence

- Section 6.2, origin scalar and Lemmas 6.1–6.3 (`MomentClosure.tex` lines 645–678):
  `strainOriginScalar`, `strain_neg_moment_recurrence`, `strain_dufresne_complex_moment`,
  `strain_inv_moment_eq_coth_integral`, `integral_strainOriginScalar`.
- Section 6.2, second-moment and variance expansions (`MomentClosure.tex` lines 679–695):
  `strain_inv_moment_three_term_isBigO`, `sq_strainOriginScalar_three_term_isBigO`,
  `variance_strainOriginScalar_four_term_isBigO`.
- Section 6.2, higher moments and intermittency (`MomentClosure.tex` lines 697–710):
  `repaired_neg_moment_asymptotic_inv`, `rpow_strainOriginScalar_asymptotic_inv`,
  `normalizedCentralMoment`, `tendsto_normalizedCentralMoment_strainOriginScalar_div`,
  `tendsto_normalizedCentralMoment_strainOriginScalar_atTop`.
  Note: prose line 709 writes $\mathrm{var}(E_t)^{n/2}$ in the denominator for
  $\mathrm{Var}(X_t)^{n/2}$; `normalizedCentralMoment` formalizes the standard normalized central
  moment with denominator $(\mathrm{Var}[X_t])^{n/2}$.

## Formalization Notes

- Section 6.2 (`MomentClosure.tex` lines 698–702, `arXiv:2202.11223v1`): the long-time moment
  expansion derived from Lemma 6.1 is printed with positive exponent $\mathbb{E}[A_t^n] =
  \frac{\Gamma(n)}{\sqrt{\pi} 2^{1/2 - n}} t^{-1/2} + \mathcal{O}(t^{-1})$ ($\frac{n}{2} \in
  \mathbb{Z}^+$), omitting the minus sign in the exponent of $\mathbb{E}[A_t^{-n}]$. At $n = 2$
  ($\frac{n}{2} = 1 \in \mathbb{Z}^+$), `printed_pos_moment_asymptotic_false_at_two` disproves the
  printed relation on canonical Wiener space `(gluedWienerProcess, stdWienerInfinitePi)` since
  $\sqrt{t}\,\mathbb{E}[A_t^2] \to +\infty$, while `repaired_neg_moment_asymptotic_inv` proves the
  repaired expansion for $\mathbb{E}[A_t^{-n}]$ for all real $n > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11223

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Origin Scalar Process $X_t$ and Brownian Scaling Identification -/

/-- Normalized ($\kappa = 1$) random-strain origin scalar field
$X_t(\omega) = g \bigl(4 \pi A_{g^2 t}^{(0)}(\omega)\bigr)^{-1/2}$ (`MomentClosure.tex` line
647). -/
def strainOriginScalar {Ω : Type*} (g : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  g * (4 * Real.pi * expBrownianFunctional 0 B (Real.toNNReal (g ^ 2 * (t : ℝ))) ω) ^
    (-1 / 2 : ℝ)

theorem strainOriginScalar_def {Ω : Type*} (g : ℝ) (B : ℝ≥0 → Ω → ℝ) :
    strainOriginScalar g B = fun (t : ℝ≥0) ω ↦
      g * (4 * Real.pi * expBrownianFunctional 0 B (Real.toNNReal (g ^ 2 * (t : ℝ))) ω) ^
        (-1 / 2 : ℝ) := by rfl

@[simp, grind =]
theorem strainOriginScalar_apply {Ω : Type*} (g : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    strainOriginScalar g B t ω =
      g * (4 * Real.pi * expBrownianFunctional 0 B (Real.toNNReal (g ^ 2 * (t : ℝ))) ω) ^
        (-1 / 2 : ℝ) := by rfl

/-- Factored form $X_t(\omega) = \frac{g}{2\sqrt{\pi}} (A_{g^2 t}^{(0)}(\omega))^{-1/2}$. -/
theorem strainOriginScalar_eq_mul_rpow {Ω : Type*} (g : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    strainOriginScalar g B t ω =
      (g / (2 * Real.sqrt Real.pi)) *
        (expBrownianFunctional 0 B (Real.toNNReal (g ^ 2 * (t : ℝ))) ω) ^ (-1 / 2 : ℝ) := by
  have hA : 0 ≤ expBrownianFunctional 0 B (Real.toNNReal (g ^ 2 * (t : ℝ))) ω :=
    expBrownianFunctional_nonneg 0 B _ ω
  have h4pi : (4 * Real.pi) ^ (-1 / 2 : ℝ) = 1 / (2 * Real.sqrt Real.pi) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, show 4 * Real.pi = (2 : ℝ) ^ 2 * Real.pi by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two, one_div]
  rw [strainOriginScalar_apply, Real.mul_rpow (by positivity) hA, h4pi]
  ring

/-- Pointwise Brownian-scaling identity linking the general-$\kappa$ pathwise origin field
$T(0, t) = (4 \kappa \pi \int_0^t e^{-2 g B_s}\,\mathrm{d}s)^{-1/2}$ (`MomentClosure.tex` line 645)
to $\kappa^{-1/2} X_t(\tilde{B})$ for the rescaled Brownian motion
$\tilde{B}_u = -g B_{g^{-2} u}$. -/
theorem strainPathwiseSol_origin_eq_strainOriginScalar {Ω : Type*} {κ g : ℝ}
    (hκ : 0 < κ) (hg : 0 < g) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    strainPathwiseSol κ g 0 (fun s ↦ B s.toNNReal ω) 0 (t : ℝ) =
      (1 / Real.sqrt κ) *
        strainOriginScalar g (fun u ω' ↦ -g * B ((g⁻¹ ^ 2).toNNReal * u) ω') t ω := by
  let B' : ℝ≥0 → Ω → ℝ := fun u ω' ↦ -g * B ((g⁻¹ ^ 2).toNNReal * u) ω'
  have hscale := integral_exp_neg_two_mul_eq_expBrownianFunctional hg.ne' B t ω
  have ht_nn : (g ^ 2).toNNReal * t = Real.toNNReal (g ^ 2 * (t : ℝ)) := by
    rw [Real.toNNReal_mul (sq_nonneg g), Real.toNNReal_coe]
  rw [strainPathwiseSol_origin, strainPathClock_apply, hscale, ht_nn,
    strainOriginScalar_eq_mul_rpow]
  let A : ℝ := expBrownianFunctional 0 B' (Real.toNNReal (g ^ 2 * (t : ℝ))) ω
  have hA_nonneg : 0 ≤ A := expBrownianFunctional_nonneg 0 B' _ ω
  change 1 / Real.sqrt (4 * κ * Real.pi * (g⁻¹ ^ 2 * A)) =
    1 / Real.sqrt κ * (g / (2 * Real.sqrt Real.pi) * A ^ (-1 / 2 : ℝ))
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · rw [← hA0, Real.zero_rpow (by norm_num)]
    simp
  · have hprod : 4 * κ * Real.pi * (g⁻¹ ^ 2 * A) =
        (2 * g⁻¹) ^ 2 * (κ * (Real.pi * A)) := by ring
    have h2g_pos : 0 ≤ 2 * g⁻¹ := by positivity
    have hArpow : A ^ (-1 / 2 : ℝ) = 1 / Real.sqrt A := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hA_nonneg,
        ← Real.sqrt_eq_rpow, one_div]
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2g_pos,
      Real.sqrt_mul hκ.le, Real.sqrt_mul Real.pi_pos.le, hArpow]
    have hsκ : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
    field_simp [hg.ne', hsκ, hspi, hsA]

/-- **General-$\kappa$ Brownian Scaling Mean Consistency**: for any standard Brownian motion
`IsBrownianReal B P`, $\kappa > 0$, $g > 0$, and $t > 0$, the expected pathwise origin field
$\mathbb{E}\bigl[(4 \kappa \pi \int_0^t e^{-2 g B_s}\,\mathrm{d}s)^{-1/2}\bigr]$ equals
`strainMeanLineSol κ g 0 t` $= \frac{1}{2\sqrt{\pi \kappa t}}$. -/
theorem integral_strainPathwiseSol_origin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {κ g : ℝ} (hκ : 0 < κ) (hg : 0 < g)
    {t : ℝ≥0} (ht : 0 < t) :
    (∫ ω, (1 / Real.sqrt
        (4 * κ * Real.pi * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-2 * g * B s.toNNReal ω))) ∂P) =
      strainMeanLineSol κ g 0 (t : ℝ) ∧
    strainMeanLineSol κ g 0 (t : ℝ) = 1 / (2 * Real.sqrt (Real.pi * κ * (t : ℝ))) := by
  refine ⟨?_, strainMeanLineSol_zero_left κ g (t : ℝ)⟩
  let B' : ℝ≥0 → Ω → ℝ := fun u ω' ↦ -g * B ((g⁻¹ ^ 2).toNNReal * u) ω'
  have hB' : IsBrownianReal B' P := hB.neg_scale hg.ne'
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hgt_pos : 0 < Real.toNNReal (g ^ 2 * (t : ℝ)) :=
    Real.toNNReal_pos.mpr (mul_pos (sq_pos_of_pos hg) htR)
  have hfn : (fun ω ↦ 1 / Real.sqrt
        (4 * κ * Real.pi * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-2 * g * B s.toNNReal ω))) =
      fun ω ↦ (g / (2 * Real.sqrt κ * Real.sqrt Real.pi)) *
        (expBrownianFunctional 0 B' (Real.toNNReal (g ^ 2 * (t : ℝ))) ω) ^ (-1 / 2 : ℝ) := by
    ext ω
    have h1 := strainPathwiseSol_origin_eq_strainOriginScalar hκ hg B t ω
    rw [strainPathwiseSol_origin, strainPathClock_apply] at h1
    rw [h1, strainOriginScalar_eq_mul_rpow]
    ring
  rw [hfn, integral_const_mul, hB'.integral_inv_sqrt_expBrownianFunctional hgt_pos,
    Real.coe_toNNReal _ (mul_pos (sq_pos_of_pos hg) htR).le, strainMeanLineSol_zero_left,
    Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg.le,
    show Real.pi * κ * (t : ℝ) = Real.pi * (κ * (t : ℝ)) by ring,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul hκ.le]
  have hsκ : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hst : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr htR).ne'
  field_simp [hg.ne', hsκ, hspi, hst]

/-! ### 2. Lemmas 6.1–6.3 and Exact Mean of $X_t$ -/

/-- **Lemma 6.1 (`MomentClosure.tex` lines 648–653)**: negative-moment
differential recurrence
$\mathbb{E}[(A_t^{(\mu)})^{-(m+1)}] = 2(m - \mu)\mathbb{E}[(A_t^{(\mu)})^{-m}] -
\frac{1}{m}\frac{\partial}{\partial t}\mathbb{E}[(A_t^{(\mu)})^{-m}]$
for $m > 0$, $t > 0$, and every real drift $\mu \in \mathbb{R}$ (in particular whenever
$2 m - \mu \ge 0$), proved under standard Lean axioms alone. -/
theorem strain_neg_moment_recurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {m : ℝ} (hm : 0 < m)
    {t : ℝ} (ht : 0 < t) :
    ∫ ω, (expBrownianFunctional μ B t.toNNReal ω) ^ (-(m + 1)) ∂P =
      2 * (m - μ) * (∫ ω, (expBrownianFunctional μ B t.toNNReal ω) ^ (-m) ∂P) -
        (1 / m) *
          deriv (fun s : ℝ ↦ ∫ ω, (expBrownianFunctional μ B s.toNNReal ω) ^ (-m) ∂P) t :=
  hB.neg_moment_recurrence_expBrownianFunctional μ hm ht

/-- **Lemma 6.2 (`MomentClosure.tex` lines 655–667)**: Dufresne's
integral representation of complex moments $\mathbb{E}[(2 A_t^{(\mu)})^r]$ for $t > 0$ and
$\mathrm{Re}(r) > -3/2$ (`-3 / 2 < r.re`). -/
theorem strain_dufresne_complex_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t)
    {r : ℂ} (hr : -3 / 2 < r.re) :
    (∫ ω, ((2 * expBrownianFunctional μ B t ω : ℝ) : ℂ) ^ r ∂P) =
      (Complex.exp (-((μ : ℂ) ^ 2 * ((t : ℝ) : ℂ)) / 2) /
        ((Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3) : ℝ) : ℂ)) *
        ∫ y in Ioi (0 : ℝ),
          (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * ((t : ℝ) : ℂ))) *
            dufresneKernel μ r y :=
  hB.dufresne_complex_moment_eq μ ht hr

/-- Explicit Gauss hypergeometric formula for `dufresneKernel μ r y` when $r \neq -1$
(`MomentClosure.tex` line 663). -/
theorem strain_dufresneKernel_of_ne_neg_one (μ : ℝ) {r : ℂ} (hr : r ≠ -1) (y : ℝ) :
    dufresneKernel μ r y =
      (Complex.Gamma (r + 1) / Complex.Gamma (2 * r + 2)) *
        Complex.exp (-((μ : ℂ) * y)) *
        ((1 - Real.exp (-2 * y) : ℝ) : ℂ) ^ (1 + 2 * r) *
        ordinaryHypergeometric ((μ : ℂ) + 2 * r + 1) (1 + r) (2 + 2 * r)
          ((1 - Real.exp (-2 * y) : ℝ) : ℂ) :=
  dufresneKernel_of_ne_neg_one μ hr y

/-- Removable-pole evaluation $\varphi_\mu(-1, y) = \cosh((\mu - 1) y) / \sinh(y)$
(`MomentClosure.tex` line 664). -/
theorem strain_dufresneKernel_neg_one (μ y : ℝ) :
    dufresneKernel μ (-1) y = Complex.cosh (((μ - 1 : ℝ) : ℂ) * y) / Complex.sinh y :=
  dufresneKernel_neg_one μ y

/-- **Lemma 6.3 (`MomentClosure.tex` lines 669–676)**: Donati-Martin et al.
hyperbolic-cotangent integral formula $\mathbb{E}[A_t^{-1}] = \int_0^\infty k e^{-k^2 t / 2}
\coth(\frac{\pi}{2} k)\,\mathrm{d}k$ for $t > 0$. -/
theorem strain_inv_moment_eq_coth_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) :
    ∫ ω, (expBrownianFunctional 0 B t ω)⁻¹ ∂P =
      ∫ k in Ioi (0 : ℝ), k * Real.exp (-k ^ 2 * (t : ℝ) / 2) * Real.coth (Real.pi / 2 * k) :=
  hB.integral_inv_expBrownianFunctional_eq_coth_integral ht

/-- Bougerol inverse-square-root moment $\mathbb{E}[A_t^{-1/2}] = t^{-1/2}$ (`MomentClosure.tex`
line 678). -/
theorem strain_inv_sqrt_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) :
    ∫ ω, (expBrownianFunctional 0 B t ω) ^ (-1 / 2 : ℝ) ∂P = (t : ℝ) ^ (-1 / 2 : ℝ) := by
  rw [hB.integral_inv_sqrt_expBrownianFunctional ht,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (NNReal.coe_nonneg t),
    ← Real.sqrt_eq_rpow, one_div]

/-- **Exact Mean of $X_t$ (`MomentClosure.tex` line 678)**: for `IsBrownianReal B P`, $g > 0$, and
$t > 0$, $\mathbb{E}[X_t] = (4 \pi t)^{-1/2} = \mathrm{strainMeanLineSol}\,1\,g\,0\,t$. -/
theorem integral_strainOriginScalar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {g : ℝ} (hg : 0 < g)
    {t : ℝ≥0} (ht : 0 < t) :
    ∫ ω, strainOriginScalar g B t ω ∂P = (4 * Real.pi * (t : ℝ)) ^ (-1 / 2 : ℝ) ∧
      (4 * Real.pi * (t : ℝ)) ^ (-1 / 2 : ℝ) = strainMeanLineSol 1 g 0 (t : ℝ) := by
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hgt_pos : 0 < Real.toNNReal (g ^ 2 * (t : ℝ)) :=
    Real.toNNReal_pos.mpr (mul_pos (sq_pos_of_pos hg) htR)
  have h4pi : (4 * Real.pi * (t : ℝ)) ^ (-1 / 2 : ℝ) =
      1 / (2 * Real.sqrt (Real.pi * 1 * (t : ℝ))) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, show 4 * Real.pi * (t : ℝ) = (2 : ℝ) ^ 2 * (Real.pi * 1 * (t : ℝ)) by
        ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two, one_div]
  refine ⟨?_, h4pi.trans (strainMeanLineSol_zero_left 1 g (t : ℝ)).symm⟩
  have hfn : strainOriginScalar g B t = fun ω ↦
      (g / (2 * Real.sqrt Real.pi)) *
        (expBrownianFunctional 0 B (Real.toNNReal (g ^ 2 * (t : ℝ))) ω) ^ (-1 / 2 : ℝ) := by
    ext ω; exact strainOriginScalar_eq_mul_rpow g B t ω
  rw [hfn, integral_const_mul, hB.integral_inv_sqrt_expBrownianFunctional hgt_pos,
    Real.coe_toNNReal _ (mul_pos (sq_pos_of_pos hg) htR).le, h4pi,
    Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg.le, mul_one,
    Real.sqrt_mul Real.pi_pos.le]
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hst : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr htR).ne'
  field_simp [hg.ne', hspi, hst]

/-! ### 3. Three-Term Asymptotics of $\mathbb{E}[A_t^{-1}]$, $\mathbb{E}[X_t^2]$, and
$\mathrm{Var}[X_t]$ -/

/-- **Three-term $\mathcal{O}(t^{-7/2})$ asymptotic expansion of $\mathbb{E}[A_t^{-1}]$**
(`MomentClosure.tex` line 681). -/
theorem strain_inv_moment_three_term_isBigO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    (fun t : ℝ ↦ (∫ ω, (expBrownianFunctional 0 B t.toNNReal ω)⁻¹ ∂P) -
      (Real.sqrt (2 / (Real.pi * t)) +
        (Real.pi ^ (3 / 2 : ℝ) / (6 * Real.sqrt 2)) * t ^ (-3 / 2 : ℝ) -
        (Real.pi ^ (7 / 2 : ℝ) / (120 * Real.sqrt 2)) * t ^ (-5 / 2 : ℝ)))
      =O[atTop] fun t : ℝ ↦ t ^ (-7 / 2 : ℝ) :=
  hB.inv_expBrownianFunctional_three_term_isBigO

/-- Pointwise identity $(X_t(\omega))^2 = \frac{g^2}{4\pi} (A_{g^2 t}^{(0)}(\omega))^{-1}$. -/
theorem sq_strainOriginScalar_eq {Ω : Type*} (g : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (strainOriginScalar g B t ω) ^ 2 =
      (g ^ 2 / (4 * Real.pi)) *
        (expBrownianFunctional 0 B (Real.toNNReal (g ^ 2 * (t : ℝ))) ω)⁻¹ := by
  let A : ℝ := expBrownianFunctional 0 B (Real.toNNReal (g ^ 2 * (t : ℝ))) ω
  have hA : 0 ≤ A := expBrownianFunctional_nonneg 0 B _ ω
  rw [strainOriginScalar_eq_mul_rpow]
  change (g / (2 * Real.sqrt Real.pi) * A ^ (-1 / 2 : ℝ)) ^ 2 = g ^ 2 / (4 * Real.pi) * A⁻¹
  have hAsq : (A ^ (-1 / 2 : ℝ)) ^ 2 = A⁻¹ := by
    rw [← Real.rpow_natCast (A ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hA]
    norm_num [Real.rpow_neg_one]
  have hpisq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  calc (g / (2 * Real.sqrt Real.pi) * A ^ (-1 / 2 : ℝ)) ^ 2
      = g ^ 2 / (4 * Real.sqrt Real.pi ^ 2) * (A ^ (-1 / 2 : ℝ)) ^ 2 := by ring
    _ = (g ^ 2 / (4 * Real.pi)) * A⁻¹ := by rw [hpisq, hAsq]

private lemma sq_strainOriginScalar_three_term_algebra {g t : ℝ} (hg : 0 < g) (ht : 0 < t) :
    (g ^ 2 / (4 * Real.pi)) *
        (Real.sqrt (2 / (Real.pi * (g ^ 2 * t))) +
          (Real.pi ^ (3 / 2 : ℝ) / (6 * Real.sqrt 2)) * (g ^ 2 * t) ^ (-3 / 2 : ℝ) -
          (Real.pi ^ (7 / 2 : ℝ) / (120 * Real.sqrt 2)) * (g ^ 2 * t) ^ (-5 / 2 : ℝ)) =
      g / (2 * Real.sqrt 2 * Real.pi ^ (3 / 2 : ℝ) * Real.sqrt t) +
        Real.sqrt (Real.pi / 2) / (24 * g * t ^ (3 / 2 : ℝ)) -
        Real.pi ^ (5 / 2 : ℝ) / (480 * Real.sqrt 2 * g ^ 3 * t ^ (5 / 2 : ℝ)) := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hpi52 : Real.pi ^ (5 / 2 : ℝ) = Real.pi ^ 2 * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hpi72 : Real.pi ^ (7 / 2 : ℝ) = Real.pi ^ 3 * Real.sqrt Real.pi := by
    rw [show (7 / 2 : ℝ) = (3 : ℕ) + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  have ht1 : Real.sqrt (2 / (Real.pi * (g ^ 2 * t))) =
      Real.sqrt 2 / (Real.sqrt Real.pi * g * Real.sqrt t) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg.le]
    ring
  have ht2 : (g ^ 2 * t) ^ (-3 / 2 : ℝ) = 1 / (g ^ 3 * t ^ (3 / 2 : ℝ)) := by
    rw [Real.mul_rpow (sq_nonneg g) ht.le, ← Real.rpow_natCast g 2, ← Real.rpow_mul hg.le,
      show ((2 : ℕ) : ℝ) * (-3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hg.le, Real.rpow_natCast,
      show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg ht.le]
    field_simp [hg.ne', (Real.rpow_pos_of_pos ht (3 / 2)).ne']
  have ht3 : (g ^ 2 * t) ^ (-5 / 2 : ℝ) = 1 / (g ^ 5 * t ^ (5 / 2 : ℝ)) := by
    rw [Real.mul_rpow (sq_nonneg g) ht.le, ← Real.rpow_natCast g 2, ← Real.rpow_mul hg.le,
      show ((2 : ℕ) : ℝ) * (-5 / 2 : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hg.le, Real.rpow_natCast,
      show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by ring, Real.rpow_neg ht.le]
    field_simp [hg.ne', (Real.rpow_pos_of_pos ht (5 / 2)).ne']
  have hpidiv : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / Real.sqrt 2 :=
    Real.sqrt_div Real.pi_pos.le 2
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [ht1, ht2, ht3, hpi32, hpi52, hpi72, hpidiv]
  have ht32_ne : t ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have ht52_ne : t ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  generalize Real.sqrt 2 = s2 at hs2 hs2_sq ⊢
  generalize Real.sqrt Real.pi = spi at hspi ⊢
  generalize Real.sqrt t = st at hst ⊢
  generalize t ^ (3 / 2 : ℝ) = t32 at ht32_ne ⊢
  generalize t ^ (5 / 2 : ℝ) = t52 at ht52_ne ⊢
  field_simp [hg.ne', Real.pi_pos.ne', hs2, hspi, hst, ht32_ne, ht52_ne]
  rw [hs2_sq]
  ring

/-- **Three-Term $\mathcal{O}(t^{-7/2})$ Asymptotic Expansion of $\mathbb{E}[X_t^2]$**
(`MomentClosure.tex` line 687). -/
theorem sq_strainOriginScalar_three_term_isBigO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {g : ℝ} (hg : 0 < g) :
    (fun t : ℝ ↦ (∫ ω, (strainOriginScalar g B t.toNNReal ω) ^ 2 ∂P) -
      (g / (2 * Real.sqrt 2 * Real.pi ^ (3 / 2 : ℝ) * Real.sqrt t) +
        Real.sqrt (Real.pi / 2) / (24 * g * t ^ (3 / 2 : ℝ)) -
        Real.pi ^ (5 / 2 : ℝ) / (480 * Real.sqrt 2 * g ^ 3 * t ^ (5 / 2 : ℝ))))
      =O[atTop] fun t : ℝ ↦ t ^ (-7 / 2 : ℝ) := by
  let C₀ : ℝ := (Real.pi ^ 6 / 192) * Real.sqrt (2 / Real.pi)
  refine IsBigO.of_bound ((g ^ 2 / (4 * Real.pi)) * C₀ * (g ^ 2) ^ (-7 / 2 : ℝ)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hgt : 0 < g ^ 2 * t := mul_pos (sq_pos_of_pos hg) ht
  have hgt_nn : 0 < Real.toNNReal (g ^ 2 * t) := Real.toNNReal_pos.mpr hgt
  have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  have hgt_coe : (Real.toNNReal (g ^ 2 * t) : ℝ) = g ^ 2 * t := Real.coe_toNNReal _ hgt.le
  have hint_eq : (∫ ω, (strainOriginScalar g B t.toNNReal ω) ^ 2 ∂P) =
      (g ^ 2 / (4 * Real.pi)) *
        ∫ ω, (expBrownianFunctional 0 B (Real.toNNReal (g ^ 2 * t)) ω)⁻¹ ∂P := by
    have hfn : (fun ω ↦ (strainOriginScalar g B t.toNNReal ω) ^ 2) =
        fun ω ↦ (g ^ 2 / (4 * Real.pi)) *
          (expBrownianFunctional 0 B (Real.toNNReal (g ^ 2 * t)) ω)⁻¹ := by
      ext ω
      simpa [ht_coe] using sq_strainOriginScalar_eq g B t.toNNReal ω
    rw [hfn, integral_const_mul]
  have hbd := hB.inv_expBrownianFunctional_three_term_asymptotic hgt_nn
  rw [hgt_coe] at hbd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), hint_eq,
    ← sq_strainOriginScalar_three_term_algebra hg ht, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < g ^ 2 / (4 * Real.pi))]
  have hm := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ g ^ 2 / (4 * Real.pi))
  have hrhs_eq : (g ^ 2 * t) ^ (-7 / 2 : ℝ) = (g ^ 2) ^ (-7 / 2 : ℝ) * t ^ (-7 / 2 : ℝ) :=
    Real.mul_rpow (sq_nonneg g) ht.le
  rw [hrhs_eq] at hm
  exact hm.trans_eq (by dsimp [C₀]; ring)

/-- All-order $L^p$ integrability (`MemLp`) of `strainOriginScalar g B t` for $g > 0$, $t > 0$,
and finite $p \neq \infty$. -/
theorem memLp_strainOriginScalar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {g : ℝ} (hg : 0 < g) {t : ℝ≥0} (ht : 0 < t)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (strainOriginScalar g B t) p P := by
  have _ := hB.isGaussianProcess.isProbabilityMeasure
  let τ : ℝ≥0 := Real.toNNReal (g ^ 2 * (t : ℝ))
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (mul_pos (sq_pos_of_pos hg) (NNReal.coe_pos.mpr ht))
  have hae_meas : AEStronglyMeasurable (strainOriginScalar g B t) P := by
    have hm : AEMeasurable (strainOriginScalar g B t) P := by
      rw [strainOriginScalar_def]
      exact (((hB.aemeasurable_expBrownianFunctional 0 τ).const_mul (4 * Real.pi)).pow_const
        (-1 / 2 : ℝ)).const_mul g
    exact hm.aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr hae_meas
  · refine (integrable_norm_rpow_iff hae_meas hp0 hp).mp ?_
    let q : ℝ := p.toReal
    have hint := hB.integrable_rpow_expBrownianFunctional 0 hτ (-q / 2)
    have hcongr : (fun ω ↦ ‖strainOriginScalar g B t ω‖ ^ q) =
        fun ω ↦ (g / (2 * Real.sqrt Real.pi)) ^ q *
          (expBrownianFunctional 0 B τ ω) ^ (-q / 2) := by
      ext ω
      let A : ℝ := expBrownianFunctional 0 B τ ω
      have hA : 0 ≤ A := expBrownianFunctional_nonneg 0 B τ ω
      rw [strainOriginScalar_eq_mul_rpow, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg hA _)), Real.mul_rpow (by positivity) (Real.rpow_nonneg hA _),
        ← Real.rpow_mul hA, show (-1 / 2 : ℝ) * q = -q / 2 by ring]
    rw [hcongr]
    exact hint.const_mul _

/-- **Four-Term $\mathcal{O}(t^{-7/2})$ Asymptotic Expansion of $\mathrm{Var}[X_t]$**
(`MomentClosure.tex` line 693). -/
theorem variance_strainOriginScalar_four_term_isBigO {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {g : ℝ} (hg : 0 < g) :
    (fun t : ℝ ↦ Var[strainOriginScalar g B t.toNNReal; P] -
      (g / (2 * Real.sqrt 2 * Real.pi ^ (3 / 2 : ℝ) * Real.sqrt t) -
        1 / (4 * Real.pi * t) +
        Real.sqrt (Real.pi / 2) / (24 * g * t ^ (3 / 2 : ℝ)) -
        Real.pi ^ (5 / 2 : ℝ) / (480 * Real.sqrt 2 * g ^ 3 * t ^ (5 / 2 : ℝ))))
      =O[atTop] fun t : ℝ ↦ t ^ (-7 / 2 : ℝ) := by
  have _ := hB.isGaussianProcess.isProbabilityMeasure
  refine (sq_strainOriginScalar_three_term_isBigO hB hg).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht_nn : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  have hmem : MemLp (strainOriginScalar g B t.toNNReal) 2 P :=
    memLp_strainOriginScalar hB hg ht_nn ENNReal.ofNat_ne_top
  rw [variance_eq_sub hmem, Pi.pow_def, (integral_strainOriginScalar hB hg ht_nn).1, ht_coe]
  have hmean_sq : ((4 * Real.pi * t) ^ (-1 / 2 : ℝ)) ^ 2 = 1 / (4 * Real.pi * t) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  rw [hmean_sq]
  ring

private lemma isBigO_rpow_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun t : ℝ ↦ t ^ a) =O[atTop] fun t : ℝ ↦ t ^ b := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0 a),
    Real.norm_of_nonneg (Real.rpow_nonneg ht0 b), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le ht hab

private lemma isBigO_sqrt_rpow_half :
    (fun t : ℝ ↦ Real.sqrt t) =O[atTop] fun t : ℝ ↦ t ^ (1 / 2 : ℝ) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg t),
    Real.norm_of_nonneg (Real.rpow_nonneg ht _), Real.sqrt_eq_rpow, one_mul]

/-- Leading-order limit $\lim_{t \to \infty} \sqrt{t}\,\mathrm{Var}[X_t] =
\frac{g}{2 \sqrt{2} \pi^{3/2}} = g (2\pi)^{-3/2}$. -/
theorem tendsto_sqrt_mul_variance_strainOriginScalar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {g : ℝ} (hg : 0 < g) :
    Tendsto (fun t : ℝ ↦ Real.sqrt t * Var[strainOriginScalar g B t.toNNReal; P])
      atTop (𝓝 (g / (2 * Real.sqrt 2 * Real.pi ^ (3 / 2 : ℝ)))) := by
  let V₀ : ℝ := g / (2 * Real.sqrt 2 * Real.pi ^ (3 / 2 : ℝ))
  have hO4 := variance_strainOriginScalar_four_term_isBigO hB hg
  have hsub_O : (fun t : ℝ ↦ Var[strainOriginScalar g B t.toNNReal; P] - V₀ / Real.sqrt t)
      =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
    have hrem1 : (fun t : ℝ ↦ -(1 / (4 * Real.pi * t)) +
        Real.sqrt (Real.pi / 2) / (24 * g * t ^ (3 / 2 : ℝ)) -
        Real.pi ^ (5 / 2 : ℝ) / (480 * Real.sqrt 2 * g ^ 3 * t ^ (5 / 2 : ℝ)))
        =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
      have ht1 : (fun t : ℝ ↦ -(1 / (4 * Real.pi * t))) =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
        refine IsBigO.of_bound (1 / (4 * Real.pi)) ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
          Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Real.rpow_neg_one]
        exact le_of_eq (by field_simp [ht.ne'])
      have ht2 : (fun t : ℝ ↦ Real.sqrt (Real.pi / 2) / (24 * g * t ^ (3 / 2 : ℝ)))
          =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
        refine (IsBigO.of_bound (Real.sqrt (Real.pi / 2) / (24 * g)) ?_).trans
          (isBigO_rpow_of_le (by norm_num : (-3 / 2 : ℝ) ≤ -1))
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
          show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg ht.le]
        exact le_of_eq (by field_simp [(Real.rpow_pos_of_pos ht (3 / 2)).ne'])
      have ht3 : (fun t : ℝ ↦ Real.pi ^ (5 / 2 : ℝ) /
            (480 * Real.sqrt 2 * g ^ 3 * t ^ (5 / 2 : ℝ)))
          =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
        refine (IsBigO.of_bound (Real.pi ^ (5 / 2 : ℝ) / (480 * Real.sqrt 2 * g ^ 3)) ?_).trans
          (isBigO_rpow_of_le (by norm_num : (-5 / 2 : ℝ) ≤ -1))
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
          show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by ring, Real.rpow_neg ht.le]
        exact le_of_eq (by field_simp [(Real.rpow_pos_of_pos ht (5 / 2)).ne'])
      exact (ht1.add ht2).sub ht3
    have hO4' : (fun t : ℝ ↦ Var[strainOriginScalar g B t.toNNReal; P] -
        (V₀ / Real.sqrt t - 1 / (4 * Real.pi * t) +
          Real.sqrt (Real.pi / 2) / (24 * g * t ^ (3 / 2 : ℝ)) -
          Real.pi ^ (5 / 2 : ℝ) / (480 * Real.sqrt 2 * g ^ 3 * t ^ (5 / 2 : ℝ))))
        =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
      refine (hO4.trans (isBigO_rpow_of_le (by norm_num : (-7 / 2 : ℝ) ≤ -1))).congr' ?_
        EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      dsimp [V₀]; ring
    refine (hO4'.add hrem1).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    ring
  have hmul_O : (fun t : ℝ ↦ Real.sqrt t *
      (Var[strainOriginScalar g B t.toNNReal; P] - V₀ / Real.sqrt t))
      =O[atTop] fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) := by
    refine (isBigO_sqrt_rpow_half.mul hsub_O).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht]; norm_num
  have hlim0 : Tendsto (fun t : ℝ ↦ Real.sqrt t *
      (Var[strainOriginScalar g B t.toNNReal; P] - V₀ / Real.sqrt t)) atTop (𝓝 0) :=
    hmul_O.trans_tendsto
      (by simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have hlim := hlim0.add (tendsto_const_nhds (x := V₀))
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp [hst]
  ring

/-! ### 4. Erratum #3 Counterexample, Repaired Higher Moments, and Scalar Intermittency -/

/-- **Counterexample to Printed Positive-Exponent Moment Expansion (`MomentClosure.tex` line
700)**: on canonical Wiener space `(gluedWienerProcess, stdWienerInfinitePi)`, at $n = 2$
($n / 2 = 1 \in \mathbb{Z}^+$), the printed relation
$\mathbb{E}[A_t^2] = \frac{\Gamma(2)}{\sqrt{\pi} 2^{1/2 - 2}} t^{-1/2} + \mathcal{O}(t^{-1})$ is
false, proved under standard Lean axioms alone. -/
theorem printed_pos_moment_asymptotic_false_at_two :
    (∃ k : ℕ, 0 < k ∧ (2 : ℝ) = 2 * (k : ℝ)) ∧
    ¬ ((fun t : ℝ ↦
        (∫ ω, (expBrownianFunctional 0 gluedWienerProcess t.toNNReal ω) ^ (2 : ℕ)
          ∂stdWienerInfinitePi) -
        (Real.Gamma 2 / (Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 2 - (2 : ℝ)))) *
          t ^ (-1 / 2 : ℝ))
      =O[atTop] fun t : ℝ ↦ t⁻¹) := by
  refine ⟨⟨1, zero_lt_one, by norm_num⟩, ?_⟩
  intro hO
  let C₂ : ℝ := Real.Gamma 2 / (Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 2 - (2 : ℝ)))
  have hmul : (fun t : ℝ ↦ Real.sqrt t *
      ((∫ ω, (expBrownianFunctional 0 gluedWienerProcess t.toNNReal ω) ^ (2 : ℕ)
          ∂stdWienerInfinitePi) - C₂ * t ^ (-1 / 2 : ℝ)))
      =O[atTop] fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) := by
    refine (isBigO_sqrt_rpow_half.mul hO).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; norm_num
  have hlim0 := hmul.trans_tendsto
    (by simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have hlimC : Tendsto (fun t : ℝ ↦ Real.sqrt t *
      ∫ ω, (expBrownianFunctional 0 gluedWienerProcess t.toNNReal ω) ^ (2 : ℕ)
        ∂stdWienerInfinitePi) atTop (𝓝 C₂) := by
    have h := hlim0.add (tendsto_const_nhds (x := C₂))
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hrt : Real.sqrt t * t ^ (-1 / 2 : ℝ) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]; norm_num
    rw [mul_sub, show Real.sqrt t * (C₂ * t ^ (-1 / 2 : ℝ)) = C₂ * (Real.sqrt t * t ^ (-1 / 2 : ℝ))
      by ring, hrt, mul_one, sub_add_cancel]
  have hlim_nn : Tendsto (fun t : ℝ≥0 ↦ Real.sqrt (t : ℝ) *
      ∫ ω, (expBrownianFunctional 0 gluedWienerProcess t ω) ^ (2 : ℕ)
        ∂stdWienerInfinitePi) atTop (𝓝 C₂) := by
    have hcomp := hlimC.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    simpa [Function.comp_def] using hcomp
  exact not_tendsto_nhds_of_tendsto_atTop
    isBrownianReal_gluedWienerProcess.tendsto_sqrt_mul_integral_sq_expBrownianFunctional_atTop
    C₂ hlim_nn

/-- **Repaired Negative-Moment Expansion (`MomentClosure.tex` lines 700–703)**: for every real
$n > 0$ (and in particular whenever $n / 2 \in \mathbb{Z}^+$),
$\mathbb{E}[(A_t^{(0)})^{-n}] - \frac{\Gamma(n)}{\sqrt{\pi} 2^{1/2 - n}} t^{-1/2} =
\mathcal{O}(t^{-3/2})$ (and hence $\mathcal{O}(t^{-1})$) as $t \to \infty$. -/
theorem repaired_neg_moment_asymptotic_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {n : ℝ} (hn : 0 < n) :
    (fun t : ℝ ↦ (∫ ω, (expBrownianFunctional 0 B t.toNNReal ω) ^ (-n) ∂P) -
      (Real.Gamma n / (Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 2 - n))) * t ^ (-1 / 2 : ℝ))
      =O[atTop] fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) :=
  hB.neg_moment_expBrownianFunctional_asymptotic hn

/-- $\mathcal{O}(t^{-1})$ form of the repaired negative-moment expansion (`MomentClosure.tex`
lines 700–703). -/
theorem repaired_neg_moment_asymptotic_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {n : ℝ} (hn : 0 < n) :
    (fun t : ℝ ↦ (∫ ω, (expBrownianFunctional 0 B t.toNNReal ω) ^ (-n) ∂P) -
      (Real.Gamma n / (Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 2 - n))) * t ^ (-1 / 2 : ℝ))
      =O[atTop] fun t : ℝ ↦ t⁻¹ :=
  hB.neg_moment_expBrownianFunctional_isBigO_inv hn

/-- Pointwise power identity $(X_t(\omega))^n = g^n (4\pi)^{-n/2} (A_{g^2 t}^{(0)}(\omega))^{-n/2}$
for $g > 0$ and $n > 0$. -/
theorem rpow_strainOriginScalar_eq {Ω : Type*} {g : ℝ} (hg : 0 < g) {n : ℝ} (_hn : 0 < n)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (strainOriginScalar g B t ω) ^ n =
      g ^ n * (4 * Real.pi) ^ (-n / 2) *
        (expBrownianFunctional 0 B (Real.toNNReal (g ^ 2 * (t : ℝ))) ω) ^ (-n / 2) := by
  let A : ℝ := expBrownianFunctional 0 B (Real.toNNReal (g ^ 2 * (t : ℝ))) ω
  have hA : 0 ≤ A := expBrownianFunctional_nonneg 0 B _ ω
  rw [strainOriginScalar_apply,
    Real.mul_rpow hg.le (Real.rpow_nonneg (mul_nonneg (by positivity) hA) _),
    ← Real.rpow_mul (mul_nonneg (by positivity) hA),
    show (-1 / 2 : ℝ) * n = -n / 2 by ring,
    Real.mul_rpow (by positivity) hA]
  ring

private lemma leading_rpow_strainOriginScalar_eq {g n t : ℝ} (hg : 0 < g) (ht : 0 < t) :
    g ^ n * (4 * Real.pi) ^ (-n / 2) *
        ((Real.Gamma (n / 2) / (Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 2 - n / 2))) *
          (g ^ 2 * t) ^ (-1 / 2 : ℝ)) =
      (2 * Real.pi) ^ (-n / 2 - 1 / 2) * g ^ (n - 1) * Real.Gamma (n / 2) *
        t ^ (-1 / 2 : ℝ) := by
  have hg_pow : g ^ n * (g ^ 2 * t) ^ (-1 / 2 : ℝ) = g ^ (n - 1) * t ^ (-1 / 2 : ℝ) := by
    rw [Real.mul_rpow (sq_nonneg g) ht.le, ← Real.rpow_natCast g 2, ← Real.rpow_mul hg.le,
      show ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -1 by norm_num, ← mul_assoc,
      ← Real.rpow_add hg, show n + -1 = n - 1 by ring]
  have h4pi : (4 * Real.pi) ^ (-n / 2) = (2 : ℝ) ^ (-n / 2) * (2 * Real.pi) ^ (-n / 2) := by
    rw [show (4 * Real.pi : ℝ) = 2 * (2 * Real.pi) by ring,
      Real.mul_rpow zero_le_two (by positivity)]
  have h2den : Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 2 - n / 2) =
      (2 * Real.pi) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-n / 2) := by
    rw [show (1 / 2 - n / 2 : ℝ) = 1 / 2 + (-n / 2) by ring, Real.rpow_add two_pos,
      Real.mul_rpow zero_le_two Real.pi_pos.le, Real.sqrt_eq_rpow]
    ring
  have h2pi_div : (2 * Real.pi) ^ (-n / 2) / (2 * Real.pi) ^ (1 / 2 : ℝ) =
      (2 * Real.pi) ^ (-n / 2 - 1 / 2) := by
    rw [← Real.rpow_sub (by positivity)]
  have h2_ne : (2 : ℝ) ^ (-n / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have h2pi_ne : (2 * Real.pi) ^ (1 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  calc g ^ n * (4 * Real.pi) ^ (-n / 2) *
          ((Real.Gamma (n / 2) / (Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 2 - n / 2))) *
            (g ^ 2 * t) ^ (-1 / 2 : ℝ))
      = ((4 * Real.pi) ^ (-n / 2) / (Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 2 - n / 2))) *
          Real.Gamma (n / 2) * (g ^ n * (g ^ 2 * t) ^ (-1 / 2 : ℝ)) := by ring
    _ = ((2 * Real.pi) ^ (-n / 2) / (2 * Real.pi) ^ (1 / 2 : ℝ)) *
          Real.Gamma (n / 2) * (g ^ (n - 1) * t ^ (-1 / 2 : ℝ)) := by
          rw [h4pi, h2den, hg_pow]
          congr 2
          field_simp [h2_ne, h2pi_ne]
    _ = (2 * Real.pi) ^ (-n / 2 - 1 / 2) * g ^ (n - 1) * Real.Gamma (n / 2) *
          t ^ (-1 / 2 : ℝ) := by
          rw [h2pi_div]; ring

/-- **Sharp $\mathcal{O}(t^{-3/2})$ Moment Expansion of $\mathbb{E}[X_t^n]$** for all real $n > 0$
(`MomentClosure.tex` line 706). -/
theorem rpow_strainOriginScalar_asymptotic_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {g : ℝ} (hg : 0 < g) {n : ℝ} (hn : 0 < n) :
    (fun t : ℝ ↦ (∫ ω, (strainOriginScalar g B t.toNNReal ω) ^ n ∂P) -
      (2 * Real.pi) ^ (-n / 2 - 1 / 2) * g ^ (n - 1) * Real.Gamma (n / 2) *
        t ^ (-1 / 2 : ℝ))
      =O[atTop] fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) := by
  have hA_asymp := hB.neg_moment_expBrownianFunctional_asymptotic (half_pos hn)
  have hscale_tendsto : Tendsto (fun t : ℝ ↦ g ^ 2 * t) atTop atTop :=
    tendsto_id.const_mul_atTop (sq_pos_of_pos hg)
  have hcomp := (hA_asymp.comp_tendsto hscale_tendsto).const_mul_left
    (g ^ n * (4 * Real.pi) ^ (-n / 2))
  have hrhs : (fun t : ℝ ↦ (g ^ 2 * t) ^ (-3 / 2 : ℝ)) =O[atTop]
      fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) := by
    refine IsBigO.of_bound ((g ^ 2) ^ (-3 / 2 : ℝ)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.mul_rpow (sq_nonneg g) ht.le,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg g) _)
        (Real.rpow_nonneg ht.le _)),
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  refine (hcomp.trans hrhs).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_def]
  have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  have hint_eq : (∫ ω, (strainOriginScalar g B t.toNNReal ω) ^ n ∂P) =
      g ^ n * (4 * Real.pi) ^ (-n / 2) *
        ∫ ω, (expBrownianFunctional 0 B (Real.toNNReal (g ^ 2 * t)) ω) ^ (-n / 2) ∂P := by
    have hfn : (fun ω ↦ (strainOriginScalar g B t.toNNReal ω) ^ n) =
        fun ω ↦ (g ^ n * (4 * Real.pi) ^ (-n / 2)) *
          (expBrownianFunctional 0 B (Real.toNNReal (g ^ 2 * t)) ω) ^ (-n / 2) := by
      ext ω
      simpa [ht_coe] using rpow_strainOriginScalar_eq hg hn B t.toNNReal ω
    rw [hfn, integral_const_mul]
  rw [show -(n / 2) = -n / 2 by ring, hint_eq, mul_sub, leading_rpow_strainOriginScalar_eq hg ht]

/-- **$\mathcal{O}(t^{-1})$ Moment Expansion of $\mathbb{E}[X_t^n]$** (`MomentClosure.tex` line
706). -/
theorem rpow_strainOriginScalar_asymptotic_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {g : ℝ} (hg : 0 < g) {n : ℝ} (hn : 0 < n) :
    (fun t : ℝ ↦ (∫ ω, (strainOriginScalar g B t.toNNReal ω) ^ n ∂P) -
      (2 * Real.pi) ^ (-n / 2 - 1 / 2) * g ^ (n - 1) * Real.Gamma (n / 2) *
        t ^ (-1 / 2 : ℝ))
      =O[atTop] fun t : ℝ ↦ t⁻¹ := by
  refine (rpow_strainOriginScalar_asymptotic_rpow hB hg hn).trans
    ((isBigO_rpow_of_le (by norm_num : (-3 / 2 : ℝ) ≤ -1)).congr' EventuallyEq.rfl ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  rw [Real.rpow_neg_one]

/-- Leading-order limit $\lim_{t \to \infty} \sqrt{t}\,\mathbb{E}[X_t^n] =
(2\pi)^{-n/2 - 1/2} g^{n - 1} \Gamma(n / 2)$ for all real $n > 0$. -/
theorem tendsto_sqrt_mul_rpow_strainOriginScalar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {g : ℝ} (hg : 0 < g) {n : ℝ} (hn : 0 < n) :
    Tendsto (fun t : ℝ ↦ Real.sqrt t * ∫ ω, (strainOriginScalar g B t.toNNReal ω) ^ n ∂P)
      atTop (𝓝 ((2 * Real.pi) ^ (-n / 2 - 1 / 2) * g ^ (n - 1) * Real.Gamma (n / 2))) := by
  let L : ℝ := (2 * Real.pi) ^ (-n / 2 - 1 / 2) * g ^ (n - 1) * Real.Gamma (n / 2)
  have hmul : (fun t : ℝ ↦ Real.sqrt t *
      ((∫ ω, (strainOriginScalar g B t.toNNReal ω) ^ n ∂P) - L * t ^ (-1 / 2 : ℝ)))
      =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
    refine (isBigO_sqrt_rpow_half.mul (rpow_strainOriginScalar_asymptotic_rpow hB hg hn)).congr'
      EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht]; norm_num
  have hlim0 := hmul.trans_tendsto
    (by simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1))
  have hlim := hlim0.add (tendsto_const_nhds (x := L))
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hrt : Real.sqrt t * t ^ (-1 / 2 : ℝ) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]; norm_num
  rw [mul_sub, show Real.sqrt t * (L * t ^ (-1 / 2 : ℝ)) = L * (Real.sqrt t * t ^ (-1 / 2 : ℝ)) by
    ring, hrt, mul_one, sub_add_cancel]

/-! ### 5. Normalized Central Moments and Scalar Intermittency ($n \ge 3$) -/

/-- Normalized $n$-th central moment
$\mathcal{M}_n(X) = \frac{\mathbb{E}[(X - \mathbb{E}[X])^n]}{(\mathrm{Var}[X])^{n / 2}}$
(skewness at $n = 3$, kurtosis/flatness at $n = 4$; `MomentClosure.tex` line 709). -/
def normalizedCentralMoment {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (n : ℕ) : ℝ :=
  (∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ n ∂P) / (Var[X; P]) ^ ((n : ℝ) / 2)

theorem normalizedCentralMoment_def {Ω : Type*} [MeasurableSpace Ω] :
    normalizedCentralMoment (Ω := Ω) = fun X P (n : ℕ) ↦
      (∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ n ∂P) / (Var[X; P]) ^ ((n : ℝ) / 2) := by rfl

@[simp, grind =]
theorem normalizedCentralMoment_apply {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (n : ℕ) :
    normalizedCentralMoment X P n =
      (∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ n ∂P) / (Var[X; P]) ^ ((n : ℝ) / 2) := by rfl

private lemma tendsto_sqrt_mul_centralMoment_strainOriginScalar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {g : ℝ} (hg : 0 < g)
    {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun t : ℝ ↦ Real.sqrt t *
      ∫ ω, (strainOriginScalar g B t.toNNReal ω -
        ∫ ω', strainOriginScalar g B t.toNNReal ω' ∂P) ^ n ∂P)
      atTop (𝓝 ((2 * Real.pi) ^ (-(n : ℝ) / 2 - 1 / 2) * g ^ ((n : ℝ) - 1) *
        Real.Gamma ((n : ℝ) / 2))) := by
  have _ := hB.isGaussianProcess.isProbabilityMeasure
  let μ : ℝ → ℝ := fun t ↦ ∫ ω', strainOriginScalar g B t.toNNReal ω' ∂P
  have hμ_lim0 : Tendsto μ atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun t : ℝ ↦ (4 * Real.pi) ^ (-1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ))
        atTop (𝓝 0) := by
      simpa [mul_zero, neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
          ((4 * Real.pi) ^ (-1 / 2 : ℝ))
    refine hpow0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp [μ]
    rw [(integral_strainOriginScalar hB hg (Real.toNNReal_pos.mpr ht)).1,
      Real.coe_toNNReal t ht.le, Real.mul_rpow (by positivity) ht.le]
  have hpow_int : ∀ {t : ℝ}, 0 < t → ∀ k : ℕ,
      Integrable (fun ω ↦ (strainOriginScalar g B t.toNNReal ω) ^ k) P := by
    intro t ht k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hm := memLp_strainOriginScalar hB hg (Real.toNNReal_pos.mpr ht)
        (p := (k : ℝ≥0∞)) (ENNReal.natCast_ne_top k)
      have hnorm := hm.integrable_norm_rpow (Nat.cast_ne_zero.mpr hk0) (ENNReal.natCast_ne_top k)
      refine hnorm.mono' (hm.aestronglyMeasurable.pow k) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [ENNReal.toReal_natCast, Real.rpow_natCast, norm_pow]
  have hexpand_ev : (fun t : ℝ ↦ Real.sqrt t *
      ∫ ω, (strainOriginScalar g B t.toNNReal ω - μ t) ^ n ∂P) =ᶠ[atTop]
      fun t : ℝ ↦
        (Real.sqrt t * ∫ ω, (strainOriginScalar g B t.toNNReal ω) ^ n ∂P) +
          ∑ k ∈ Finset.range n,
            (n.choose k : ℝ) * ((-μ t) ^ (n - k) *
              (Real.sqrt t * ∫ ω, (strainOriginScalar g B t.toNNReal ω) ^ k ∂P)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hbin : (fun ω ↦ (strainOriginScalar g B t.toNNReal ω - μ t) ^ n) =
        fun ω ↦ ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-μ t) ^ (n - k)) *
            (strainOriginScalar g B t.toNNReal ω) ^ k := by
      ext ω
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hbin, integral_finsetSum _ (fun k _ ↦ (hpow_int ht k).const_mul _),
      Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero]
    simp_rw [one_mul]
    rw [mul_add, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    ring
  have hlead : Tendsto (fun t : ℝ ↦ Real.sqrt t *
      ∫ ω, (strainOriginScalar g B t.toNNReal ω) ^ n ∂P)
      atTop (𝓝 ((2 * Real.pi) ^ (-(n : ℝ) / 2 - 1 / 2) * g ^ ((n : ℝ) - 1) *
        Real.Gamma ((n : ℝ) / 2))) := by
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    refine (tendsto_sqrt_mul_rpow_strainOriginScalar hB hg hn_pos).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact Real.rpow_natCast _ n
  have hlower : Tendsto (fun t : ℝ ↦ ∑ k ∈ Finset.range n,
      (n.choose k : ℝ) * ((-μ t) ^ (n - k) *
        (Real.sqrt t * ∫ ω, (strainOriginScalar g B t.toNNReal ω) ^ k ∂P)))
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _k ∈ Finset.range n, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hnk_ne : n - k ≠ 0 := by omega
    rcases eq_or_ne k 0 with rfl | hk0
    · have h0 : Tendsto (fun t : ℝ ↦ (-1 : ℝ) ^ n * (4 * Real.pi) ^ (-(n : ℝ) / 2) *
          t ^ (1 / 2 - (n : ℝ) / 2)) atTop (𝓝 0) := by
        have hexp_neg : 0 < (n : ℝ) / 2 - 1 / 2 := by
          have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hr := (tendsto_rpow_neg_atTop hexp_neg).const_mul
          ((-1 : ℝ) ^ n * (4 * Real.pi) ^ (-(n : ℝ) / 2))
        simpa [mul_zero, show -((n : ℝ) / 2 - 1 / 2) = 1 / 2 - (n : ℝ) / 2 by ring] using hr
      have hterm0 : Tendsto (fun t : ℝ ↦ (-μ t) ^ n *
          (Real.sqrt t * ∫ _ω, (1 : ℝ) ∂P)) atTop (𝓝 0) := by
        refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [integral_const, probReal_univ, one_smul, mul_one]
        dsimp [μ]
        rw [(integral_strainOriginScalar hB hg (Real.toNNReal_pos.mpr ht)).1,
          Real.coe_toNNReal t ht.le, neg_eq_neg_one_mul ((4 * Real.pi * t) ^ (-1 / 2 : ℝ)),
          mul_pow, ← Real.rpow_natCast ((4 * Real.pi * t) ^ (-1 / 2 : ℝ)) n,
          ← Real.rpow_mul (by positivity), show (-1 / 2 : ℝ) * (n : ℝ) = -(n : ℝ) / 2 by ring,
          Real.mul_rpow (by positivity) ht.le, Real.sqrt_eq_rpow]
        have hcomb : t ^ (-(n : ℝ) / 2) * t ^ (1 / 2 : ℝ) = t ^ (1 / 2 - (n : ℝ) / 2) := by
          rw [← Real.rpow_add ht]; congr 1; ring
        rw [← hcomb]; ring
      simpa using hterm0.const_mul (n.choose 0 : ℝ)
    · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hmom_k : Tendsto (fun t : ℝ ↦ Real.sqrt t *
          ∫ ω, (strainOriginScalar g B t.toNNReal ω) ^ k ∂P)
          atTop (𝓝 ((2 * Real.pi) ^ (-(k : ℝ) / 2 - 1 / 2) * g ^ ((k : ℝ) - 1) *
            Real.Gamma ((k : ℝ) / 2))) := by
        refine (tendsto_sqrt_mul_rpow_strainOriginScalar hB hg hk_pos).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ Real.rpow_natCast _ k)
      have hμ_pow0 : Tendsto (fun t : ℝ ↦ (-μ t) ^ (n - k)) atTop (𝓝 0) := by
        have hp := hμ_lim0.neg.pow (n - k)
        simpa [zero_pow hnk_ne] using hp
      simpa using (hμ_pow0.mul hmom_k).const_mul (n.choose k : ℝ)
  have hsum := hlead.add hlower
  rw [add_zero] at hsum
  exact hsum.congr' hexpand_ev.symm

/-- **Exact Long-Time Asymptotic Law of Normalized Central Moments (`MomentClosure.tex` line
709)**: for `IsBrownianReal B P`, $g > 0$, and every integer $n \ge 3$,
$$\lim_{t \to \infty} \frac{\mathcal{M}_n(X_t)}{(2\pi)^{(n-2)/4} g^{n/2 - 1}
\Gamma(n/2)\,t^{(n-2)/4}} = 1.$$ -/
theorem tendsto_normalizedCentralMoment_strainOriginScalar_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {g : ℝ} (hg : 0 < g)
    {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun t : ℝ ↦
        normalizedCentralMoment (strainOriginScalar g B t.toNNReal) P n /
          ((2 * Real.pi) ^ (((n : ℝ) - 2) / 4) * g ^ ((n : ℝ) / 2 - 1) *
            Real.Gamma ((n : ℝ) / 2) * t ^ (((n : ℝ) - 2) / 4)))
      atTop (𝓝 1) := by
  let N₀ : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2 - 1 / 2) * g ^ ((n : ℝ) - 1) *
    Real.Gamma ((n : ℝ) / 2)
  let V₀ : ℝ := g / (2 * Real.sqrt 2 * Real.pi ^ (3 / 2 : ℝ))
  let Cₙ : ℝ := (2 * Real.pi) ^ (((n : ℝ) - 2) / 4) * g ^ ((n : ℝ) / 2 - 1) *
    Real.Gamma ((n : ℝ) / 2)
  have hV₀_pos : 0 < V₀ := by dsimp [V₀]; positivity
  have hCₙ_pos : 0 < Cₙ := by
    dsimp [Cₙ]
    have hn2_pos : 0 < (n : ℝ) / 2 := by
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      linarith
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos hg _)) (Real.Gamma_pos_of_pos hn2_pos)
  have hnum := tendsto_sqrt_mul_centralMoment_strainOriginScalar hB hg hn
  have hvar := tendsto_sqrt_mul_variance_strainOriginScalar hB hg
  have hden : Tendsto (fun t : ℝ ↦
      (Real.sqrt t * Var[strainOriginScalar g B t.toNNReal; P]) ^ ((n : ℝ) / 2))
      atTop (𝓝 (V₀ ^ ((n : ℝ) / 2))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hV₀_pos.ne')).tendsto.comp hvar
  have hV₀_pow_pos : 0 < V₀ ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hV₀_pos _
  have hquot := (hnum.div hden hV₀_pow_pos.ne').div_const Cₙ
  have hV₀_eq : V₀ = g * (2 * Real.pi) ^ (-3 / 2 : ℝ) := by
    dsimp [V₀]
    have h2pi32 : (2 * Real.pi) ^ (-3 / 2 : ℝ) =
        1 / (2 * Real.sqrt 2 * Real.pi ^ (3 / 2 : ℝ)) := by
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
        Real.mul_rpow zero_le_two Real.pi_pos.le,
        show (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add two_pos, Real.rpow_one,
            Real.sqrt_eq_rpow],
        one_div]
    rw [h2pi32]
    ring
  have hconst_one : N₀ / V₀ ^ ((n : ℝ) / 2) / Cₙ = 1 := by
    dsimp [N₀, Cₙ]
    rw [hV₀_eq, Real.mul_rpow hg.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi),
      show (-3 / 2 : ℝ) * ((n : ℝ) / 2) = -3 * (n : ℝ) / 4 by ring]
    have h2pi : (2 * Real.pi) ^ (-(n : ℝ) / 2 - 1 / 2) =
        (2 * Real.pi) ^ (-3 * (n : ℝ) / 4) * (2 * Real.pi) ^ (((n : ℝ) - 2) / 4) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; ring
    have hgpow : g ^ ((n : ℝ) - 1) = g ^ ((n : ℝ) / 2) * g ^ ((n : ℝ) / 2 - 1) := by
      rw [← Real.rpow_add hg]
      congr 1; ring
    rw [h2pi, hgpow]
    have h1 : (2 * Real.pi) ^ (-3 * (n : ℝ) / 4) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have h2 : (2 * Real.pi) ^ (((n : ℝ) - 2) / 4) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have h3 : g ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
    have h4 : g ^ ((n : ℝ) / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
    have h5 : Real.Gamma ((n : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        linarith)).ne'
    field_simp [h1, h2, h3, h4, h5]
  rw [hconst_one] at hquot
  refine hquot.congr' ?_
  have hvar_pos : ∀ᶠ t : ℝ in atTop, 0 < Var[strainOriginScalar g B t.toNNReal; P] := by
    have hev := hvar.eventually (Ioi_mem_nhds hV₀_pos)
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with t hvt ht
    exact pos_of_mul_pos_right hvt (Real.sqrt_pos.mpr ht).le
  filter_upwards [hvar_pos, eventually_gt_atTop (0 : ℝ)] with t hvp ht
  simp only [Pi.div_apply, normalizedCentralMoment_apply]
  rw [Real.mul_rpow (Real.sqrt_nonneg t) hvp.le, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le,
    show (1 / 2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) / 4 by ring]
  have htp : t ^ (1 / 2 : ℝ) = t ^ ((n : ℝ) / 4) / t ^ (((n : ℝ) - 2) / 4) := by
    rw [← Real.rpow_sub ht]
    congr 1; ring
  rw [htp]
  have ht1 : t ^ ((n : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have ht2 : t ^ (((n : ℝ) - 2) / 4) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hvp_ne : Var[strainOriginScalar g B t.toNNReal; P] ^ ((n : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hvp _).ne'
  field_simp [ht1, ht2, hvp_ne, hCₙ_pos.ne']
  dsimp [Cₙ]
  rw [show ((n : ℝ) - 2) / 2 = (n : ℝ) / 2 - 1 by ring]
  ring

/-- `Asymptotics.IsEquivalent` formulation of the normalized central moment asymptotic law for all
$n \ge 3$ (`MomentClosure.tex` line 709). -/
theorem isEquivalent_normalizedCentralMoment_strainOriginScalar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {g : ℝ} (hg : 0 < g)
    {n : ℕ} (hn : 3 ≤ n) :
    (fun t : ℝ ↦ normalizedCentralMoment (strainOriginScalar g B t.toNNReal) P n)
      ~[atTop]
      fun t : ℝ ↦ (2 * Real.pi) ^ (((n : ℝ) - 2) / 4) * g ^ ((n : ℝ) / 2 - 1) *
        Real.Gamma ((n : ℝ) / 2) * t ^ (((n : ℝ) - 2) / 4) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
    (tendsto_normalizedCentralMoment_strainOriginScalar_div hB hg hn)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hn2_pos : 0 < (n : ℝ) / 2 := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    linarith
  exact (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos hg _)) (Real.Gamma_pos_of_pos hn2_pos))
    (Real.rpow_pos_of_pos ht _)).ne'

/-- **Divergence of All Normalized Central Moments for $n \ge 3$ (`MomentClosure.tex` line 709,
Scalar Intermittency)**: for `IsBrownianReal B P`, $g > 0$, and every integer $n \ge 3$,
$\mathcal{M}_n(X_t) \to +\infty$ as $t \to \infty$. -/
theorem tendsto_normalizedCentralMoment_strainOriginScalar_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {g : ℝ} (hg : 0 < g)
    {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun t : ℝ ↦ normalizedCentralMoment (strainOriginScalar g B t.toNNReal) P n)
      atTop atTop := by
  let Cₙ : ℝ := (2 * Real.pi) ^ (((n : ℝ) - 2) / 4) * g ^ ((n : ℝ) / 2 - 1) *
    Real.Gamma ((n : ℝ) / 2)
  have hCₙ_pos : 0 < Cₙ := by
    dsimp [Cₙ]
    have hn2_pos : 0 < (n : ℝ) / 2 := by
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      linarith
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos hg _)) (Real.Gamma_pos_of_pos hn2_pos)
  have hexp_pos : 0 < ((n : ℝ) - 2) / 4 := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrhs_atTop : Tendsto (fun t : ℝ ↦ Cₙ * t ^ (((n : ℝ) - 2) / 4)) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).const_mul_atTop hCₙ_pos
  have hlim1 := tendsto_normalizedCentralMoment_strainOriginScalar_div hB hg hn
  have hge_half : ∀ᶠ t : ℝ in atTop,
      (1 / 2 : ℝ) * (Cₙ * t ^ (((n : ℝ) - 2) / 4)) ≤
        normalizedCentralMoment (strainOriginScalar g B t.toNNReal) P n := by
    have hev := hlim1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with t hgt ht
    have hden_pos : 0 < Cₙ * t ^ (((n : ℝ) - 2) / 4) :=
      mul_pos hCₙ_pos (Real.rpow_pos_of_pos ht _)
    exact (lt_div_iff₀ hden_pos).mp hgt |>.le
  exact tendsto_atTop_mono' atTop hge_half (hrhs_atTop.const_mul_atTop (by norm_num))

/-- **Unconditional Wiener-Space Scalar Intermittency Witness**: on canonical Wiener space
`(gluedWienerProcess, stdWienerInfinitePi)`, for every $g > 0$:
1. the mean satisfies $\mathbb{E}[X_1] = (4\pi)^{-1/2}$,
2. skewness ($n = 3$) grows as $(2\pi)^{1/4} g^{1/2} \Gamma(3/2) t^{1/4} \to +\infty$,
3. kurtosis ($n = 4$) grows as $(2\pi)^{1/2} g t^{1/2} \to +\infty$, and
4. every normalized central moment of order $n \ge 3$ diverges to $+\infty$. -/
theorem wienerSpace_strainOriginScalar_intermittency_witness {g : ℝ} (hg : 0 < g) :
    (∫ ω, strainOriginScalar g gluedWienerProcess 1 ω ∂stdWienerInfinitePi =
        (4 * Real.pi) ^ (-1 / 2 : ℝ)) ∧
      ((fun t : ℝ ↦
          normalizedCentralMoment (strainOriginScalar g gluedWienerProcess t.toNNReal)
            stdWienerInfinitePi 3)
        ~[atTop]
        fun t : ℝ ↦ (2 * Real.pi) ^ (1 / 4 : ℝ) * g ^ (1 / 2 : ℝ) *
          Real.Gamma (3 / 2 : ℝ) * t ^ (1 / 4 : ℝ)) ∧
      ((fun t : ℝ ↦
          normalizedCentralMoment (strainOriginScalar g gluedWienerProcess t.toNNReal)
            stdWienerInfinitePi 4)
        ~[atTop]
        fun t : ℝ ↦ (2 * Real.pi) ^ (1 / 2 : ℝ) * g * t ^ (1 / 2 : ℝ)) ∧
      (∀ n : ℕ, 3 ≤ n →
        Tendsto (fun t : ℝ ↦
            normalizedCentralMoment (strainOriginScalar g gluedWienerProcess t.toNNReal)
              stdWienerInfinitePi n)
          atTop atTop) := by
  have hB := isBrownianReal_gluedWienerProcess
  refine ⟨?_, ?_, ?_,
    fun n hn ↦ tendsto_normalizedCentralMoment_strainOriginScalar_atTop hB hg hn⟩
  · simpa using (integral_strainOriginScalar hB hg zero_lt_one).1
  · have h3 := isEquivalent_normalizedCentralMoment_strainOriginScalar hB hg
      (by norm_num : 3 ≤ 3)
    exact h3.trans (Filter.EventuallyEq.isEquivalent (Filter.Eventually.of_forall fun t ↦ by
      norm_num))
  · have h4 := isEquivalent_normalizedCentralMoment_strainOriginScalar hB hg
      (by norm_num : 3 ≤ 4)
    refine h4.trans (Filter.EventuallyEq.isEquivalent (Filter.Eventually.of_forall fun t ↦ ?_))
    have hg1 : g ^ (((4 : ℕ) : ℝ) / 2 - 1) = g := by
      rw [show ((4 : ℕ) : ℝ) / 2 - 1 = 1 by norm_num, Real.rpow_one]
    have hgam : Real.Gamma (((4 : ℕ) : ℝ) / 2) = 1 := by
      rw [show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num, Real.Gamma_two]
    rw [hg1, hgam, show (((4 : ℕ) : ℝ) - 2) / 4 = (1 / 2 : ℝ) by norm_num]
    ring

end Papers.arxiv_2202_11223
