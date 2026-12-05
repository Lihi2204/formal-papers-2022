module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Mitchell, Abbie Natkin, Paige
   Robertson, Marika Sullivan, Xuechen Yu, Chenxin Zhu, "Decomposition and conformal mapping
   techniques for the quadrature of nearly singular integrals", arXiv:2210.09954,
   https://arxiv.org/abs/2210.09954, DOI: https://doi.org/10.1007/s10543-023-00984-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09954.GaussLegendreRule
public import Papers.arxiv_2210_09954.EllipticConformal
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Aperiodic Quadrature with Nonreal Singularities: Decomposition and Conformal Maps

Formalization in Lean with standard Lean axioms of Section 4 (`\label{sec:apc}`, Equations
(20)–(37)) and Section 5.2 (Equations `\label{eq:firstg}`–`\label{eq:lastg}`) of William Mitchell,
Abbie Natkin, Paige Robertson, Marika Sullivan, Xuechen Yu, and Chenxin Zhu, *Decomposition and
conformal mapping techniques for the quadrature of nearly singular integrals* (`arXiv:2210.09954`).

## Main declarations

* `Papers.arxiv_2210_09954.aperiodicComplexDelta`,
  `Papers.arxiv_2210_09954.aperiodicSubdivQuad`,
  `Papers.arxiv_2210_09954.aperiodicComplexDelta_mem_Ioo`,
  `Papers.arxiv_2210_09954.aperiodicComplexDelta_quartic`,
  `Papers.arxiv_2210_09954.equal_ellipse_of_aperiodicComplexDelta`,
  `Papers.arxiv_2210_09954.abs_integral_sub_aperiodicSubdivQuad_le`:
  optimal subdivision point $\delta \in (-1, 1)$, quartic characterizing equation, equal Bernstein
  ellipse parameters for $t^*$ and $w^*$, and composite Gauss–Legendre error bound.
* `Papers.arxiv_2210_09954.erratum2_ellipse_counterexample`:
  counterexample at $A = 2/3, B = 1/3$ showing the denominator typo $a^2(\delta + 1)^2$ in
  Equation (21) yields a sum strictly less than $1$.
* `Papers.arxiv_2210_09954.transformedGaussLegendre`,
  `Papers.arxiv_2210_09954.norm_integral_sub_transformedGaussLegendre_le`:
  conformal change-of-variables Gauss–Legendre quadrature rule and Bernstein-ellipse error bound.
* `Papers.arxiv_2210_09954.sinhMap`, `Papers.arxiv_2210_09954.sinhSingularity`,
  `Papers.arxiv_2210_09954.sinhMap_satisfies_bvp`,
  `Papers.arxiv_2210_09954.sinhMapComplex_singularity`:
  hyperbolic sine map solving $x'(t) = k\sqrt{(x - A)^2 + B^2}$ and its singularity $t^*$.
* `Papers.arxiv_2210_09954.ellipticComplexC`, `Papers.arxiv_2210_09954.ellipticComplexM`,
  `Papers.arxiv_2210_09954.ellipticComplexMap`, `Papers.arxiv_2210_09954.ellipticComplexRho`:
  Tee–Hale elliptic sine conformal map and enlarged Bernstein ellipse parameter $\rho > 1$.
* `Papers.arxiv_2210_09954.jafariVarzanehMap`,
  `Papers.arxiv_2210_09954.jafariVarzanehSingularity`,
  `Papers.arxiv_2210_09954.iteratedSinhMap`, `Papers.arxiv_2210_09954.iteratedSinhSingularity`:
  Jafari-Varzaneh and iterated sinh transformations with exact preimage singularities $t^*$.
* `Papers.arxiv_2210_09954.aperiodicComplexBench1`,
  `Papers.arxiv_2210_09954.aperiodicComplexBench2`,
  `Papers.arxiv_2210_09954.aperiodicComplexBench3`,
  `Papers.arxiv_2210_09954.aperiodicComplexBench4`,
  `Papers.arxiv_2210_09954.cosh_sub_two_thirds_sub_cos_eps_eq_zero`:
  nonreal aperiodic benchmark integrands $g_1, g_2, g_3, g_4$ and branch-point locations.

## Source correspondence

`template.tex`:
* Section 4.1 (`\label{sec:apc}`, Eqs. (20)–(23), lines 292–316): `aperiodicComplexDelta`,
  `aperiodicSubdivQuad`, `integral_neg_one_one_eq_subdiv`, `aperiodicComplexDelta_mem_Ioo`,
  `aperiodicComplexDelta_quartic`, `equal_ellipse_of_aperiodicComplexDelta`,
  `abs_integral_sub_aperiodicSubdivQuad_le`.
* Section 4.2.1 (Eqs. (24)–(27), lines 318–340): `transformedGaussLegendre`,
  `norm_integral_sub_transformedGaussLegendre_le`, `sinhMap`, `sinhMapComplex`, `sinhMapDeriv`,
  `sinhSingularity`, `sinhMap_satisfies_bvp`, `sinhMapComplex_singularity`.
* Section 4.2.2 (Eqs. (28)–(33), lines 343–360): `ellipticComplexC`, `ellipticComplexM`,
  `ellipticComplexMap`, `ellipticComplexMapDeriv`, `ellipticComplexRho`,
  `hasDerivAt_ellipticComplexMap`, `one_lt_ellipticComplexRho`.
* Section 4.2.3 (Eqs. (34)–(35) `\label{eq:sinhmapsing}`, lines 361–373): `jafariVarzanehAlpha`,
  `jafariVarzanehMap`, `jafariVarzanehMapComplex`, `jafariVarzanehSingularity`,
  `jafariVarzanehMapComplex_singularity`.
* Section 4.2.4 (Eqs. (36)–(37) `\label{eq:sinhsinhtstar}`, lines 374–386): `iteratedSinhLine`,
  `iteratedSinhLineComplex`, `iteratedSinhMap`, `iteratedSinhMapComplex`,
  `iteratedSinhSingularity`, `iteratedSinhMapComplex_singularity`.
* Section 5.2 (Eqs. `\label{eq:firstg}`–`\label{eq:lastg}`, lines 498–505):
  `aperiodicComplexBench1`, `aperiodicComplexBench2`, `aperiodicComplexBench3`,
  `aperiodicComplexBench4`, `cosh_sub_two_thirds_sub_cos_eps_eq_zero`.

## Formalization Notes

* Equation (21) (line 302) writes $(2A - \delta - 1)^2 / (a^2(\delta + 1)^2)$ in the first term
  of the right-hand side instead of $(2A - \delta - 1)^2 / (a^2(1 - \delta)^2)$. Formalized in
  `erratum2_ellipse_counterexample` and repaired in `equal_ellipse_of_aperiodicComplexDelta`.
-/

public section

namespace Papers.arxiv_2210_09954

/-! ### 1. Section 4.1: Interval Decomposition for Nonreal Singularities -/

/-- Optimal interval decomposition point $\delta \in (-1, 1)$ for a singularity at $A \pm Bi$
($B > 0$) (Equation (23) `\label{eq:apdelta}`). -/
noncomputable def aperiodicComplexDelta (A B : ℝ) : ℝ :=
  Real.sign A *
    (|A| - (Real.sqrt 2 / 2) *
      Real.sqrt (A ^ 2 - 1 - B ^ 2 + Real.sqrt (-4 * A ^ 2 + (1 + A ^ 2 + B ^ 2) ^ 2)))

/-- Definitional unfolding of `aperiodicComplexDelta`. -/
theorem aperiodicComplexDelta_def (A B : ℝ) :
    aperiodicComplexDelta A B =
      Real.sign A *
        (|A| - (Real.sqrt 2 / 2) *
          Real.sqrt (A ^ 2 - 1 - B ^ 2 + Real.sqrt (-4 * A ^ 2 + (1 + A ^ 2 + B ^ 2) ^ 2))) := by
  rfl

@[simp]
theorem aperiodicComplexDelta_zero_left (B : ℝ) : aperiodicComplexDelta 0 B = 0 := by
  simp [aperiodicComplexDelta_def]

/-- Composite Gauss–Legendre quadrature splitting $[-1, 1]$ at $\delta = \delta(A, B)$ with
$n_1$ nodes on $[-1, \delta]$ and $n_2$ nodes on $[\delta, 1]$ (Equation (20)). -/
noncomputable def aperiodicSubdivQuad (f : ℝ → ℝ) (A B : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  let δ := aperiodicComplexDelta A B
  ((δ + 1) / 2) * gaussLegendreQuadReal (fun t ↦ f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) n₁ +
    ((1 - δ) / 2) * gaussLegendreQuadReal (fun w ↦ f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) n₂

/-- Definitional unfolding of `aperiodicSubdivQuad`. -/
theorem aperiodicSubdivQuad_def (f : ℝ → ℝ) (A B : ℝ) (n₁ n₂ : ℕ) :
    aperiodicSubdivQuad f A B n₁ n₂ =
      let δ := aperiodicComplexDelta A B
      ((δ + 1) / 2) * gaussLegendreQuadReal (fun t ↦ f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) n₁ +
        ((1 - δ) / 2) * gaussLegendreQuadReal (fun w ↦ f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) n₂ := by
  rfl

/-- Exact splitting of $\int_{-1}^1 f(x)\,dx$ into rescaled integrals over $[-1, \delta]$ and
$[\delta, 1]$ for $\delta \in (-1, 1)$ (Equation (20) `\label{eq:glchop}`). -/
theorem integral_neg_one_one_eq_subdiv {f : ℝ → ℝ} (hf : Continuous f)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) :
    (∫ x in (-1 : ℝ)..1, f x) =
      ((δ + 1) / 2) * (∫ t in (-1 : ℝ)..1, f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) +
        ((1 - δ) / 2) * (∫ w in (-1 : ℝ)..1, f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) := by
  have h1 : (δ + 1) / 2 ≠ 0 := by linarith [hδ.1]
  have h2 : (1 - δ) / 2 ≠ 0 := by linarith [hδ.2]
  have hint₁ :
      (∫ t in (-1 : ℝ)..1, f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) =
        ((δ + 1) / 2)⁻¹ * ∫ x in (-1 : ℝ)..δ, f x := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (a := (-1 : ℝ)) (b := 1) (c := (δ + 1) / 2) (d := (δ - 1) / 2) f h1
    convert hcomp using 2
    · ext t; ring
    · ring
  have hint₂ :
      (∫ w in (-1 : ℝ)..1, f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) =
        ((1 - δ) / 2)⁻¹ * ∫ x in δ..1, f x := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (a := (-1 : ℝ)) (b := 1) (c := (1 - δ) / 2) (d := (1 + δ) / 2) f h2
    convert hcomp using 2
    · ext w; ring
    · ring
  rw [hint₁, hint₂, mul_inv_cancel_left₀ h1, mul_inv_cancel_left₀ h2,
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-1) δ) (hf.intervalIntegrable δ 1)]

private lemma sign_sq_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sign x ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [Real.sign_of_neg hlt]; norm_num
  · rw [Real.sign_of_pos hgt]; norm_num

private lemma abs_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [Real.sign_of_neg hlt]; norm_num
  · rw [Real.sign_of_pos hgt]; norm_num

private lemma sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

private lemma delta_shift_props {A B : ℝ} (hA : A ≠ 0) (hB : 0 < B) :
    let R := Real.sqrt (-4 * A ^ 2 + (1 + A ^ 2 + B ^ 2) ^ 2)
    let s := (Real.sqrt 2 / 2) * Real.sqrt (A ^ 2 - 1 - B ^ 2 + R)
    0 < s ∧ s < |A| ∧ A ^ 2 - s ^ 2 < 1 ∧
      s ^ 4 - s ^ 2 * (A ^ 2 - 1 - B ^ 2) = A ^ 2 * B ^ 2 := by
  intro R s
  have hB2 : 0 < B ^ 2 := sq_pos_of_pos hB
  have hA2 : 0 < A ^ 2 := sq_pos_of_ne_zero hA
  have hD_eq₁ :
      -4 * A ^ 2 + (1 + A ^ 2 + B ^ 2) ^ 2 = (A ^ 2 - 1 - B ^ 2) ^ 2 + 4 * A ^ 2 * B ^ 2 := by
    ring
  have hD_eq₂ :
      -4 * A ^ 2 + (1 + A ^ 2 + B ^ 2) ^ 2 = (A ^ 2 + B ^ 2 - 1) ^ 2 + 4 * B ^ 2 := by
    ring
  have hD_pos : 0 < -4 * A ^ 2 + (1 + A ^ 2 + B ^ 2) ^ 2 := by rw [hD_eq₂]; positivity
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = -4 * A ^ 2 + (1 + A ^ 2 + B ^ 2) ^ 2 := Real.sq_sqrt hD_pos.le
  have hR_gt_abs₁ : |A ^ 2 - 1 - B ^ 2| < R := by
    have hpos : 0 < 4 * A ^ 2 * B ^ 2 := by positivity
    have h1 : |A ^ 2 - 1 - B ^ 2| ^ 2 < R ^ 2 := by rw [sq_abs, hR_sq, hD_eq₁]; linarith
    nlinarith [abs_nonneg (A ^ 2 - 1 - B ^ 2)]
  have hu_pos : 0 < A ^ 2 - 1 - B ^ 2 + R := by linarith [neg_abs_le (A ^ 2 - 1 - B ^ 2)]
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_sq : s ^ 2 = (A ^ 2 - 1 - B ^ 2 + R) / 2 := by
    dsimp only [s]
    rw [mul_pow, Real.sq_sqrt hu_pos.le, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hR_lt_sum : R < 1 + A ^ 2 + B ^ 2 := by
    have h1 : R ^ 2 < (1 + A ^ 2 + B ^ 2) ^ 2 := by linarith
    nlinarith
  have hs_sq_lt : s ^ 2 < A ^ 2 := by linarith
  have hs_lt_abs : s < |A| := by
    have h1 : s ^ 2 < |A| ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg A]
  have hR_gt_abs₂ : |A ^ 2 + B ^ 2 - 1| < R := by
    have hpos : 0 < 4 * B ^ 2 := by positivity
    have h1 : |A ^ 2 + B ^ 2 - 1| ^ 2 < R ^ 2 := by rw [sq_abs, hR_sq, hD_eq₂]; linarith
    nlinarith [abs_nonneg (A ^ 2 + B ^ 2 - 1)]
  have hsub_lt : A ^ 2 - s ^ 2 < 1 := by linarith [le_abs_self (A ^ 2 + B ^ 2 - 1)]
  have hquart : s ^ 4 - s ^ 2 * (A ^ 2 - 1 - B ^ 2) = A ^ 2 * B ^ 2 := by
    have hlin : 2 * s ^ 2 - (A ^ 2 - 1 - B ^ 2) = R := by linarith
    have hsq : (2 * s ^ 2 - (A ^ 2 - 1 - B ^ 2)) ^ 2 = R ^ 2 := by rw [hlin]
    rw [hR_sq, hD_eq₁] at hsq; linarith
  exact ⟨hs_pos, hs_lt_abs, hsub_lt, hquart⟩

/-- For every $A \in \mathbb{R}$ and $B > 0$, $\delta(A, B) \in (-1, 1)$. -/
theorem aperiodicComplexDelta_mem_Ioo (A : ℝ) {B : ℝ} (hB : 0 < B) :
    aperiodicComplexDelta A B ∈ Set.Ioo (-1 : ℝ) 1 := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · obtain ⟨hs_pos, hs_lt_abs, hsub_lt, _⟩ := delta_shift_props hA hB
    set s := (Real.sqrt 2 / 2) *
      Real.sqrt (A ^ 2 - 1 - B ^ 2 + Real.sqrt (-4 * A ^ 2 + (1 + A ^ 2 + B ^ 2) ^ 2))
    have hdiff_pos : 0 < |A| - s := sub_pos.mpr hs_lt_abs
    have hdiff_lt : |A| - s < 1 := by
      have hsq : (|A| - s) ^ 2 < 1 := by
        have h1 : (|A| - s) ^ 2 < (|A| - s) * (|A| + s) := by nlinarith
        have h2 : (|A| - s) * (|A| + s) = A ^ 2 - s ^ 2 := by rw [← sq_abs A]; ring
        linarith
      nlinarith
    have habs_lt : |aperiodicComplexDelta A B| < 1 := by
      rw [aperiodicComplexDelta_def, abs_mul, abs_sign_of_ne_zero hA, one_mul,
        abs_of_pos hdiff_pos]
      exact hdiff_lt
    exact abs_lt.mp habs_lt

/-- Quartic polynomial equation (22) satisfied by $\delta = \delta(A, B)$ for $B > 0$. -/
theorem aperiodicComplexDelta_quartic (A : ℝ) {B : ℝ} (hB : 0 < B) :
    let δ := aperiodicComplexDelta A B
    2 * δ * (2 * A - δ + 1) ^ 2 * (A - δ) + 4 * δ * B ^ 2 * (2 * A - δ) =
      2 * (δ + 1) ^ 2 * (2 * A - δ) * (A - δ) ∧
    (A - δ) ^ 2 * (δ ^ 2 - 2 * A * δ + 1) = δ * B ^ 2 * (2 * A - δ) := by
  intro δ
  suffices hred : (A - δ) ^ 2 * (δ ^ 2 - 2 * A * δ + 1) = δ * B ^ 2 * (2 * A - δ) by
    refine ⟨?_, hred⟩
    have halg :
        (2 * δ * (2 * A - δ + 1) ^ 2 * (A - δ) + 4 * δ * B ^ 2 * (2 * A - δ)) -
          2 * (δ + 1) ^ 2 * (2 * A - δ) * (A - δ) =
        4 * (δ * B ^ 2 * (2 * A - δ) - (A - δ) ^ 2 * (δ ^ 2 - 2 * A * δ + 1)) := by ring
    linarith
  rcases eq_or_ne A 0 with rfl | hA
  · simp [δ]
  · obtain ⟨_, _, _, hquart⟩ := delta_shift_props hA hB
    set s := (Real.sqrt 2 / 2) *
      Real.sqrt (A ^ 2 - 1 - B ^ 2 + Real.sqrt (-4 * A ^ 2 + (1 + A ^ 2 + B ^ 2) ^ 2))
    have hσ2 : Real.sign A ^ 2 = 1 := sign_sq_of_ne_zero hA
    have hσA : Real.sign A * |A| = A := sign_mul_abs A
    have hδ_eq : δ = A - Real.sign A * s := by
      dsimp only [δ]; rw [aperiodicComplexDelta_def, mul_sub, hσA]
    have h1 : (A - δ) ^ 2 = s ^ 2 := by
      rw [hδ_eq]
      calc (A - (A - Real.sign A * s)) ^ 2 = Real.sign A ^ 2 * s ^ 2 := by ring
        _ = s ^ 2 := by rw [hσ2, one_mul]
    have h2 : δ ^ 2 - 2 * A * δ + 1 = s ^ 2 - A ^ 2 + 1 := by
      rw [hδ_eq]
      calc (A - Real.sign A * s) ^ 2 - 2 * A * (A - Real.sign A * s) + 1
          = Real.sign A ^ 2 * s ^ 2 - A ^ 2 + 1 := by ring
        _ = s ^ 2 - A ^ 2 + 1 := by rw [hσ2, one_mul]
    have h3 : δ * (2 * A - δ) = A ^ 2 - s ^ 2 := by
      rw [hδ_eq]
      calc (A - Real.sign A * s) * (2 * A - (A - Real.sign A * s))
          = A ^ 2 - Real.sign A ^ 2 * s ^ 2 := by ring
        _ = A ^ 2 - s ^ 2 := by rw [hσ2, one_mul]
    calc (A - δ) ^ 2 * (δ ^ 2 - 2 * A * δ + 1)
        = s ^ 2 * (s ^ 2 - A ^ 2 + 1) := by rw [h1, h2]
      _ = s ^ 4 - s ^ 2 * (A ^ 2 - 1 - B ^ 2) - s ^ 2 * B ^ 2 := by ring
      _ = (A ^ 2 - s ^ 2) * B ^ 2 := by linarith
      _ = δ * B ^ 2 * (2 * A - δ) := by rw [← h3]; ring

private lemma aperiodicComplexDelta_sign_bounds {A B : ℝ} (hA : A ≠ 0) (hB : 0 < B) :
    let δ := aperiodicComplexDelta A B
    0 < δ * (2 * A - δ) ∧ 0 < δ * (A - δ) := by
  intro δ
  obtain ⟨hs_pos, hs_lt_abs, _, _⟩ := delta_shift_props hA hB
  set s := (Real.sqrt 2 / 2) *
    Real.sqrt (A ^ 2 - 1 - B ^ 2 + Real.sqrt (-4 * A ^ 2 + (1 + A ^ 2 + B ^ 2) ^ 2))
  have hσ2 : Real.sign A ^ 2 = 1 := sign_sq_of_ne_zero hA
  have hσA : Real.sign A * |A| = A := sign_mul_abs A
  have hδ_eq : δ = A - Real.sign A * s := by
    dsimp only [δ]; rw [aperiodicComplexDelta_def, mul_sub, hσA]
  have h1 : δ * (2 * A - δ) = A ^ 2 - s ^ 2 := by
    rw [hδ_eq]
    calc (A - Real.sign A * s) * (2 * A - (A - Real.sign A * s))
        = A ^ 2 - Real.sign A ^ 2 * s ^ 2 := by ring
      _ = A ^ 2 - s ^ 2 := by rw [hσ2, one_mul]
  have h2 : δ * (A - δ) = (|A| - s) * s := by
    rw [hδ_eq]
    calc (A - Real.sign A * s) * (A - (A - Real.sign A * s))
        = (Real.sign A * |A| - Real.sign A * s) * (Real.sign A * s) := by rw [hσA]; ring
      _ = Real.sign A ^ 2 * (|A| - s) * s := by ring
      _ = (|A| - s) * s := by rw [hσ2]; ring
  rw [h1, h2]
  have hAsq : s ^ 2 < A ^ 2 := by rw [← sq_abs A]; nlinarith
  exact ⟨sub_pos.mpr hAsq, mul_pos (sub_pos.mpr hs_lt_abs) hs_pos⟩

/-- **Erratum 2 counterexample**: at $A = 2/3, B = 1/3$, the printed right-hand side of
Equation (21) with $a^2(\delta + 1)^2$ instead of $a^2(1 - \delta)^2$ in the first denominator is
strictly less than $1$. -/
theorem erratum2_ellipse_counterexample :
    let A : ℝ := 2 / 3
    let B : ℝ := 1 / 3
    let δ := aperiodicComplexDelta A B
    let aSq := (2 * A - δ) / δ
    (2 * A - δ - 1) ^ 2 / (aSq * (δ + 1) ^ 2) + (2 * B) ^ 2 / ((aSq - 1) * (1 - δ) ^ 2) < 1 := by
  intro A B δ aSq
  have hA : A ≠ 0 := by norm_num [A]
  have hB : 0 < B := by norm_num [B]
  have hδ_mem := aperiodicComplexDelta_mem_Ioo A hB
  obtain ⟨hprod₁, hprod₂⟩ := aperiodicComplexDelta_sign_bounds hA hB
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    rw [aperiodicComplexDelta_def, Real.sign_of_pos (by norm_num [A] : 0 < A), one_mul]
    obtain ⟨_, hs_lt, _, _⟩ := delta_shift_props hA hB
    exact sub_pos.mpr hs_lt
  have h2A_sub_pos : 0 < 2 * A - δ := by
    change 0 < δ * (2 * A - δ) at hprod₁; nlinarith
  have haSq_pos : 0 < aSq := div_pos h2A_sub_pos hδ_pos
  have hnum_ne : 2 * A - δ - 1 ≠ 0 := by
    intro hzero
    have hδ_eq : δ = 1 / 3 := by dsimp only [A] at hzero; linarith
    have hq := (aperiodicComplexDelta_quartic A hB).2
    change (A - δ) ^ 2 * (δ ^ 2 - 2 * A * δ + 1) = δ * B ^ 2 * (2 * A - δ) at hq
    rw [hδ_eq] at hq; norm_num [A, B] at hq
  have h1m_pos : 0 < 1 - δ := sub_pos.mpr hδ_mem.2
  have h1p_pos : 0 < δ + 1 := by linarith [hδ_mem.1]
  have hstrict :
      (2 * A - δ - 1) ^ 2 / (aSq * (δ + 1) ^ 2) <
        (2 * A - δ - 1) ^ 2 / (aSq * (1 - δ) ^ 2) :=
    div_lt_div_of_pos_left (sq_pos_of_ne_zero hnum_ne)
      (mul_pos haSq_pos (sq_pos_of_pos h1m_pos))
      (mul_lt_mul_of_pos_left (by nlinarith) haSq_pos)
  have hrep :
      (2 * A - δ - 1) ^ 2 / (aSq * (1 - δ) ^ 2) + (2 * B) ^ 2 / ((aSq - 1) * (1 - δ) ^ 2) = 1 := by
    have hq := (aperiodicComplexDelta_quartic A hB).1
    change 2 * δ * (2 * A - δ + 1) ^ 2 * (A - δ) + 4 * δ * B ^ 2 * (2 * A - δ) =
      2 * (δ + 1) ^ 2 * (2 * A - δ) * (A - δ) at hq
    change 0 < δ * (A - δ) at hprod₂
    have hAs_ne : A - δ ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod₂; exact lt_irrefl 0 hprod₂
    dsimp only [aSq]
    rw [show (2 * A - δ) / δ - 1 = 2 * (A - δ) / δ by field_simp [hδ_pos.ne']; ring]
    field_simp [hδ_pos.ne', h2A_sub_pos.ne', hAs_ne, h1m_pos.ne']
    have hid :
        δ * (2 * A - δ - 1) ^ 2 * (2 * (A - δ)) + 4 * B ^ 2 * (δ * (2 * A - δ)) -
          2 * (1 - δ) ^ 2 * ((2 * A - δ) * (A - δ)) =
        2 * δ * (2 * A - δ + 1) ^ 2 * (A - δ) + 4 * δ * B ^ 2 * (2 * A - δ) -
          2 * (δ + 1) ^ 2 * (2 * A - δ) * (A - δ) := by ring
    linarith
  linarith

private lemma bernsteinParam_eq_of_ellipse_eq {z : ℂ} {a : ℝ} (ha : 1 < a)
    (hell : (z.re / a) ^ 2 + (z.im / Real.sqrt (a ^ 2 - 1)) ^ 2 = 1) :
    bernsteinParam z = a + Real.sqrt (a ^ 2 - 1) := by
  have ha2_sub : 0 < a ^ 2 - 1 := by nlinarith
  have hb_pos : 0 < Real.sqrt (a ^ 2 - 1) := Real.sqrt_pos.mpr ha2_sub
  set ρ := a + Real.sqrt (a ^ 2 - 1)
  have hρ : 1 < ρ := by dsimp only [ρ]; linarith
  have hρ_inv : ρ⁻¹ = a - Real.sqrt (a ^ 2 - 1) := by
    have hmul : ρ * (a - Real.sqrt (a ^ 2 - 1)) = 1 := by
      dsimp only [ρ]
      calc (a + Real.sqrt (a ^ 2 - 1)) * (a - Real.sqrt (a ^ 2 - 1))
          = a ^ 2 - Real.sqrt (a ^ 2 - 1) ^ 2 := by ring
        _ = 1 := by rw [Real.sq_sqrt ha2_sub.le]; ring
    exact inv_eq_of_mul_eq_one_right hmul
  have hsemiMaj : Complex.bernsteinSemiMajor ρ = a := by
    rw [Complex.bernsteinSemiMajor_def, hρ_inv]; dsimp only [ρ]; ring
  have hsemiMin : Complex.bernsteinSemiMinor ρ = Real.sqrt (a ^ 2 - 1) := by
    rw [Complex.bernsteinSemiMinor_def, hρ_inv]; dsimp only [ρ]; ring
  have hz_not_seg : z ∉ realUnitSegment := by
    rw [mem_realUnitSegment_iff]
    rintro ⟨him, hre₁, hre₂⟩
    rw [him, zero_div, zero_pow two_ne_zero, add_zero] at hell
    have ha_pos : 0 < a := zero_lt_one.trans ha
    rcases sq_eq_one_iff.mp hell with h1 | h1
    · have := (div_eq_one_iff_eq ha_pos.ne').mp h1; linarith
    · have := (div_eq_iff ha_pos.ne').mp h1; linarith
  have hz_not_ell : z ∉ Complex.bernsteinEllipse ρ := by
    rw [Complex.mem_bernsteinEllipse_iff hρ, hsemiMaj, hsemiMin]; linarith
  have hle : ρ ≤ bernsteinParam z :=
    (notMem_bernsteinEllipse_iff_le_bernsteinParam hz_not_seg hρ).mp hz_not_ell
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) hle
  have hρ' : 1 < ρ + ε := by linarith
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρ'_pos : 0 < ρ + ε := by linarith
  have hinv_diff : ρ⁻¹ - (ρ + ε)⁻¹ < ε := by
    have hsub : ρ⁻¹ - (ρ + ε)⁻¹ = ε / (ρ * (ρ + ε)) := by
      field_simp [hρ_pos.ne', hρ'_pos.ne']; ring
    have hgt1 : 1 < ρ * (ρ + ε) := by nlinarith
    rw [hsub, div_lt_iff₀ (mul_pos hρ_pos hρ'_pos)]; nlinarith
  have ha' : a < Complex.bernsteinSemiMajor (ρ + ε) := by
    rw [← hsemiMaj, Complex.bernsteinSemiMajor_def, Complex.bernsteinSemiMajor_def]; linarith
  have hb' : Real.sqrt (a ^ 2 - 1) < Complex.bernsteinSemiMinor (ρ + ε) := by
    have hinv_lt : (ρ + ε)⁻¹ < ρ⁻¹ := (inv_lt_inv₀ hρ'_pos hρ_pos).mpr (by linarith)
    rw [← hsemiMin, Complex.bernsteinSemiMinor_def, Complex.bernsteinSemiMinor_def]; linarith
  have hz_in : z ∈ Complex.bernsteinEllipse (ρ + ε) := by
    rw [Complex.mem_bernsteinEllipse_iff hρ']
    have ha'_pos : 0 < Complex.bernsteinSemiMajor (ρ + ε) := by linarith
    have hb'_pos : 0 < Complex.bernsteinSemiMinor (ρ + ε) := by linarith
    have h1 : (z.re / Complex.bernsteinSemiMajor (ρ + ε)) ^ 2 ≤ (z.re / a) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (zero_lt_one.trans ha))
        (by nlinarith)
    have h2 : (z.im / Complex.bernsteinSemiMinor (ρ + ε)) ^ 2 ≤
        (z.im / Real.sqrt (a ^ 2 - 1)) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hb_pos) (by nlinarith)
    rcases eq_or_ne z.re 0 with hre0 | hre0
    · have him_ne : z.im ≠ 0 := fun him0 ↦
        hz_not_seg (mem_realUnitSegment_iff.mpr ⟨him0, by simp [hre0]⟩)
      have h2_lt : (z.im / Complex.bernsteinSemiMinor (ρ + ε)) ^ 2 <
          (z.im / Real.sqrt (a ^ 2 - 1)) ^ 2 := by
        rw [div_pow, div_pow]
        exact div_lt_div_of_pos_left (sq_pos_of_ne_zero him_ne) (sq_pos_of_pos hb_pos)
          (by nlinarith)
      linarith
    · have h1_lt : (z.re / Complex.bernsteinSemiMajor (ρ + ε)) ^ 2 < (z.re / a) ^ 2 := by
        rw [div_pow, div_pow]
        exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hre0)
          (sq_pos_of_pos (zero_lt_one.trans ha)) (by nlinarith)
      linarith
  exact (mem_bernsteinEllipse_iff_bernsteinParam_lt hz_not_seg hρ').mp hz_in

/-- Repaired Equation (21) and equal Bernstein ellipse parameters for $A \ne 0$, $B > 0$:
$t^* = (2A - \delta + 1 + 2Bi)/(1 + \delta)$ and $w^* = (2A - \delta - 1 + 2Bi)/(1 - \delta)$
satisfy the repaired ellipse equations with $a^2 = (2A - \delta)/\delta > 1$ and
`bernsteinParam tStar = bernsteinParam wStar`. -/
theorem equal_ellipse_of_aperiodicComplexDelta {A B : ℝ} (hA : A ≠ 0) (hB : 0 < B) :
    let δ := aperiodicComplexDelta A B
    let aSq := (2 * A - δ) / δ
    let tStar : ℂ := ((2 * A - δ + 1 : ℝ) + 2 * B * Complex.I) / (1 + δ)
    let wStar : ℂ := ((2 * A - δ - 1 : ℝ) + 2 * B * Complex.I) / (1 - δ)
    1 < aSq ∧
      (2 * A - δ + 1) ^ 2 / (aSq * (δ + 1) ^ 2) + (2 * B) ^ 2 / ((aSq - 1) * (δ + 1) ^ 2) = 1 ∧
      (2 * A - δ - 1) ^ 2 / (aSq * (1 - δ) ^ 2) + (2 * B) ^ 2 / ((aSq - 1) * (1 - δ) ^ 2) = 1 ∧
      bernsteinParam tStar = bernsteinParam wStar := by
  intro δ aSq tStar wStar
  have hδ_mem := aperiodicComplexDelta_mem_Ioo A hB
  obtain ⟨hprod₁, hprod₂⟩ := aperiodicComplexDelta_sign_bounds hA hB
  change 0 < δ * (2 * A - δ) at hprod₁
  change 0 < δ * (A - δ) at hprod₂
  have hδ_ne : δ ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod₁; exact lt_irrefl 0 hprod₁
  have hAs_ne : A - δ ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod₂; exact lt_irrefl 0 hprod₂
  have h2A_ne : 2 * A - δ ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod₁; exact lt_irrefl 0 hprod₁
  have haSq_sub : aSq - 1 = 2 * (A - δ) / δ := by dsimp only [aSq]; field_simp [hδ_ne]; ring
  have haSq_gt : 1 < aSq := by
    have hpos : 0 < aSq - 1 := by
      rw [haSq_sub, div_pos_iff]
      rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
      · right; exact ⟨by nlinarith, hδ_neg⟩
      · left; exact ⟨by nlinarith, hδ_pos⟩
    linarith
  have h1p_ne : δ + 1 ≠ 0 := by linarith [hδ_mem.1]
  have h1m_ne : 1 - δ ≠ 0 := by linarith [hδ_mem.2]
  have hq := (aperiodicComplexDelta_quartic A hB).1
  change 2 * δ * (2 * A - δ + 1) ^ 2 * (A - δ) + 4 * δ * B ^ 2 * (2 * A - δ) =
    2 * (δ + 1) ^ 2 * (2 * A - δ) * (A - δ) at hq
  have hell₁ :
      (2 * A - δ + 1) ^ 2 / (aSq * (δ + 1) ^ 2) + (2 * B) ^ 2 / ((aSq - 1) * (δ + 1) ^ 2) = 1 := by
    dsimp only [aSq]; rw [haSq_sub]; field_simp [hδ_ne, h2A_ne, hAs_ne, h1p_ne]; linarith
  have hell₂ :
      (2 * A - δ - 1) ^ 2 / (aSq * (1 - δ) ^ 2) + (2 * B) ^ 2 / ((aSq - 1) * (1 - δ) ^ 2) = 1 := by
    dsimp only [aSq]; rw [haSq_sub]; field_simp [hδ_ne, h2A_ne, hAs_ne, h1m_ne]
    have hid :
        δ * (2 * A - δ - 1) ^ 2 * (2 * (A - δ)) + 4 * B ^ 2 * (δ * (2 * A - δ)) -
          2 * (1 - δ) ^ 2 * ((2 * A - δ) * (A - δ)) =
        2 * δ * (2 * A - δ + 1) ^ 2 * (A - δ) + 4 * δ * B ^ 2 * (2 * A - δ) -
          2 * (δ + 1) ^ 2 * (2 * A - δ) * (A - δ) := by ring
    linarith
  set a := Real.sqrt aSq
  have ha : 1 < a := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one haSq_gt
  have ha_sq : a ^ 2 = aSq := Real.sq_sqrt (by linarith)
  have ht_re : tStar.re = (2 * A - δ + 1) / (δ + 1) := by
    dsimp only [tStar]
    rw [show (1 + (δ : ℂ)) = ((δ + 1 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]; simp
  have ht_im : tStar.im = (2 * B) / (δ + 1) := by
    dsimp only [tStar]
    rw [show (1 + (δ : ℂ)) = ((δ + 1 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]; simp
  have hw_re : wStar.re = (2 * A - δ - 1) / (1 - δ) := by
    dsimp only [wStar]
    rw [show (1 - (δ : ℂ)) = ((1 - δ : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]; simp
  have hw_im : wStar.im = (2 * B) / (1 - δ) := by
    dsimp only [wStar]
    rw [show (1 - (δ : ℂ)) = ((1 - δ : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]; simp
  have ht_ell : (tStar.re / a) ^ 2 + (tStar.im / Real.sqrt (a ^ 2 - 1)) ^ 2 = 1 := by
    rw [ht_re, ht_im, div_pow, div_pow, div_pow, div_pow, ha_sq, Real.sq_sqrt (by linarith),
      div_div, div_div, mul_comm ((δ + 1) ^ 2) aSq, mul_comm ((δ + 1) ^ 2) (aSq - 1)]
    exact hell₁
  have hw_ell : (wStar.re / a) ^ 2 + (wStar.im / Real.sqrt (a ^ 2 - 1)) ^ 2 = 1 := by
    rw [hw_re, hw_im, div_pow, div_pow, div_pow, div_pow, ha_sq, Real.sq_sqrt (by linarith),
      div_div, div_div, mul_comm ((1 - δ) ^ 2) aSq, mul_comm ((1 - δ) ^ 2) (aSq - 1)]
    exact hell₂
  refine ⟨haSq_gt, hell₁, hell₂, ?_⟩
  rw [bernsteinParam_eq_of_ellipse_eq ha ht_ell, bernsteinParam_eq_of_ellipse_eq ha hw_ell]

/-- Combined geometric Gauss–Legendre error bound for `aperiodicSubdivQuad` when the two rescaled
integrands extend analytically to Bernstein ellipses of parameters $\rho_1, \rho_2 > 1$. -/
theorem abs_integral_sub_aperiodicSubdivQuad_le {f : ℝ → ℝ} {F : ℂ → ℂ} {A B ρ₁ ρ₂ M₁ M₂ : ℝ}
    (hf : Continuous f) (hF : ∀ x : ℝ, F x = f x) (hB : 0 < B)
    (hρ₁ : 1 < ρ₁) (hρ₂ : 1 < ρ₂)
    (hF₁ : DifferentiableOn ℂ
      (fun t ↦ F (((aperiodicComplexDelta A B - 1) / 2 : ℝ) +
        ((aperiodicComplexDelta A B + 1) / 2 : ℝ) * t)) (Complex.bernsteinEllipse ρ₁))
    (hF₂ : DifferentiableOn ℂ
      (fun w ↦ F (((1 + aperiodicComplexDelta A B) / 2 : ℝ) +
        ((1 - aperiodicComplexDelta A B) / 2 : ℝ) * w)) (Complex.bernsteinEllipse ρ₂))
    (hM₁ : ∀ t ∈ Complex.bernsteinEllipse ρ₁,
      ‖F (((aperiodicComplexDelta A B - 1) / 2 : ℝ) +
        ((aperiodicComplexDelta A B + 1) / 2 : ℝ) * t)‖ < M₁)
    (hM₂ : ∀ w ∈ Complex.bernsteinEllipse ρ₂,
      ‖F (((1 + aperiodicComplexDelta A B) / 2 : ℝ) +
        ((1 - aperiodicComplexDelta A B) / 2 : ℝ) * w)‖ < M₂)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    |(∫ x in (-1 : ℝ)..1, f x) - aperiodicSubdivQuad f A B n₁ n₂| ≤
      ((aperiodicComplexDelta A B + 1) / 2) * (gaussLegendreConst ρ₁ * M₁ / ρ₁ ^ (2 * n₁)) +
        ((1 - aperiodicComplexDelta A B) / 2) * (gaussLegendreConst ρ₂ * M₂ / ρ₂ ^ (2 * n₂)) := by
  set δ := aperiodicComplexDelta A B
  have hδ := aperiodicComplexDelta_mem_Ioo A hB
  have hb₁ := norm_integral_sub_gaussLegendreQuad_le hρ₁ hF₁ hM₁ hn₁
  have hb₂ := norm_integral_sub_gaussLegendreQuad_le hρ₂ hF₂ hM₂ hn₂
  have hreal_err : ∀ (a b : ℝ) (n : ℕ),
      ‖(∫ t in (-1 : ℝ)..1, F ((a : ℂ) + (b : ℂ) * t)) -
          gaussLegendreQuad (fun t ↦ F ((a : ℂ) + (b : ℂ) * t)) n‖ =
        |(∫ t in (-1 : ℝ)..1, f (a + b * t)) -
          gaussLegendreQuadReal (fun t ↦ f (a + b * t)) n| := by
    intro a b n
    have hint : (∫ t in (-1 : ℝ)..1, F ((a : ℂ) + (b : ℂ) * t)) =
        Complex.ofReal (∫ t in (-1 : ℝ)..1, f (a + b * t)) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      exact_mod_cast hF (a + b * t)
    have hq : gaussLegendreQuad (fun t ↦ F ((a : ℂ) + (b : ℂ) * t)) n =
        Complex.ofReal (gaussLegendreQuadReal (fun t ↦ f (a + b * t)) n) := by
      rw [gaussLegendreQuad_def, gaussLegendreQuadReal_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_mul]; congr 1
      exact_mod_cast hF (a + b * gaussLegendreNode n j)
    rw [hint, hq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hreal_err ((δ - 1) / 2) ((δ + 1) / 2) n₁] at hb₁
  rw [hreal_err ((1 + δ) / 2) ((1 - δ) / 2) n₂] at hb₂
  have hc₁ : 0 ≤ (δ + 1) / 2 := by linarith [hδ.1]
  have hc₂ : 0 ≤ (1 - δ) / 2 := by linarith [hδ.2]
  rw [integral_neg_one_one_eq_subdiv hf hδ, aperiodicSubdivQuad_def]; dsimp only
  calc
    |(((δ + 1) / 2) * (∫ t in (-1 : ℝ)..1, f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) +
          ((1 - δ) / 2) * (∫ w in (-1 : ℝ)..1, f ((1 + δ) / 2 + ((1 - δ) / 2) * w))) -
        (((δ + 1) / 2) * gaussLegendreQuadReal
            (fun t ↦ f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) n₁ +
          ((1 - δ) / 2) * gaussLegendreQuadReal
            (fun w ↦ f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) n₂)|
      = |((δ + 1) / 2) * ((∫ t in (-1 : ℝ)..1, f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) -
            gaussLegendreQuadReal (fun t ↦ f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) n₁) +
          ((1 - δ) / 2) * ((∫ w in (-1 : ℝ)..1, f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) -
            gaussLegendreQuadReal (fun w ↦ f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) n₂)| := by ring_nf
    _ ≤ |((δ + 1) / 2) * ((∫ t in (-1 : ℝ)..1, f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) -
            gaussLegendreQuadReal (fun t ↦ f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) n₁)| +
          |((1 - δ) / 2) * ((∫ w in (-1 : ℝ)..1, f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) -
            gaussLegendreQuadReal (fun w ↦ f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) n₂)| :=
        abs_add_le _ _
    _ = ((δ + 1) / 2) * |(∫ t in (-1 : ℝ)..1, f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) -
            gaussLegendreQuadReal (fun t ↦ f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) n₁| +
          ((1 - δ) / 2) * |(∫ w in (-1 : ℝ)..1, f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) -
            gaussLegendreQuadReal (fun w ↦ f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) n₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
    _ ≤ ((δ + 1) / 2) * (gaussLegendreConst ρ₁ * M₁ / ρ₁ ^ (2 * n₁)) +
          ((1 - δ) / 2) * (gaussLegendreConst ρ₂ * M₂ / ρ₂ ^ (2 * n₂)) := by gcongr

/-! ### 2. Section 4.2: Conformal Change of Variables for Gauss–Legendre Quadrature -/

/-- Transformed $n$-point Gauss–Legendre quadrature $\sum_{j=0}^{n-1} f(x(t_j)) x'(t_j) w_j$ on
$[-1, 1]$ under a change of variable $x = x(t)$ (Equation (24) `\label{eq:GLtransform11}`). -/
noncomputable def transformedGaussLegendre (f x x' : ℂ → ℂ) (n : ℕ) : ℂ :=
  gaussLegendreQuad (fun t ↦ f (x t) * x' t) n

/-- Definitional unfolding of `transformedGaussLegendre`. -/
theorem transformedGaussLegendre_def (f x x' : ℂ → ℂ) (n : ℕ) :
    transformedGaussLegendre f x x' n = gaussLegendreQuad (fun t ↦ f (x t) * x' t) n := by
  rfl

@[simp]
theorem transformedGaussLegendre_zero_right (f x x' : ℂ → ℂ) :
    transformedGaussLegendre f x x' 0 = 0 := by
  simp [transformedGaussLegendre_def]

/-- Geometric convergence of transformed Gauss–Legendre quadrature when $x([-1, 1]) \subseteq
[-1, 1]$, $x(\pm 1) = \pm 1$, and $t \mapsto f(x(t)) x'(t)$ is analytic and bounded by $M$ on
`Complex.bernsteinEllipse ρ` ($\rho > 1$). -/
theorem norm_integral_sub_transformedGaussLegendre_le {f x x' : ℂ → ℂ}
    {xReal xDerivReal : ℝ → ℝ} {ρ M : ℝ}
    (hx_cont : ContinuousOn xReal (Set.Icc (-1 : ℝ) 1))
    (hx_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt xReal (xDerivReal t) t)
    (hx'_cont : ContinuousOn xDerivReal (Set.Icc (-1 : ℝ) 1))
    (hx_neg_one : xReal (-1) = -1) (hx_one : xReal 1 = 1)
    (hx_maps : ∀ t ∈ Set.Icc (-1 : ℝ) 1, xReal t ∈ Set.Icc (-1 : ℝ) 1)
    (hx_agree : ∀ t ∈ Set.Icc (-1 : ℝ) 1, x t = xReal t ∧ x' t = xDerivReal t)
    (hf_cont : ContinuousOn f (Complex.ofReal '' Set.Icc (-1 : ℝ) 1))
    (hρ : 1 < ρ)
    (hg_diff : DifferentiableOn ℂ (fun t ↦ f (x t) * x' t) (Complex.bernsteinEllipse ρ))
    (hM : ∀ t ∈ Complex.bernsteinEllipse ρ, ‖f (x t) * x' t‖ < M)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ z in (-1 : ℝ)..1, f z) - transformedGaussLegendre f x x' n‖ ≤
      gaussLegendreConst ρ * M / ρ ^ (2 * n) := by
  have hcov :
      (∫ z in (-1 : ℝ)..1, f z) = ∫ t in (-1 : ℝ)..1, f (x t) * x' t := by
    have huIcc : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := Set.uIcc_of_le (by norm_num)
    have hmin_max : Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1) = Set.Ioo (-1 : ℝ) 1 := by
      rw [min_eq_left (by norm_num), max_eq_right (by norm_num)]
    have hf_uIcc : ContinuousOn (fun u : ℝ ↦ f (u : ℂ)) (Set.uIcc (-1 : ℝ) 1) := by
      refine hf_cont.comp Complex.continuous_ofReal.continuousOn fun u hu ↦ ?_
      rw [huIcc] at hu
      exact ⟨u, hu, rfl⟩
    have hf_comp : ContinuousOn (fun u : ℝ ↦ f (u : ℂ)) (xReal '' Set.uIcc (-1 : ℝ) 1) := by
      refine hf_uIcc.mono ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [huIcc] at ht ⊢
      exact hx_maps t ht
    have hx_cont' : ContinuousOn xReal (Set.uIcc (-1 : ℝ) 1) := by rwa [huIcc]
    have hx'_cont' : ContinuousOn xDerivReal (Set.uIcc (-1 : ℝ) 1) := by rwa [huIcc]
    have hderiv_open :
        ∀ t ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1),
          HasDerivWithinAt xReal (xDerivReal t) (Set.Ioi t) t := by
      intro t ht; rw [hmin_max] at ht; exact (hx_deriv t ht).hasDerivWithinAt
    have hcov_re := intervalIntegral.integral_comp_mul_deriv''
      (a := (-1 : ℝ)) (b := 1) (f := xReal) (f' := xDerivReal)
      (g := fun u : ℝ ↦ (f (u : ℂ)).re)
      hx_cont' hderiv_open hx'_cont' (Complex.continuous_re.comp_continuousOn hf_comp)
    have hcov_im := intervalIntegral.integral_comp_mul_deriv''
      (a := (-1 : ℝ)) (b := 1) (f := xReal) (f' := xDerivReal)
      (g := fun u : ℝ ↦ (f (u : ℂ)).im)
      hx_cont' hderiv_open hx'_cont' (Complex.continuous_im.comp_continuousOn hf_comp)
    rw [hx_neg_one, hx_one] at hcov_re hcov_im
    have hint₁ : IntervalIntegrable (fun u : ℝ ↦ f (u : ℂ)) MeasureTheory.volume (-1) 1 :=
      hf_uIcc.intervalIntegrable
    have hint₂ : IntervalIntegrable (fun t : ℝ ↦ f (x t) * x' t) MeasureTheory.volume (-1) 1 := by
      have hcont₂ :
          ContinuousOn (fun t : ℝ ↦ f (xReal t : ℂ) * (xDerivReal t : ℂ))
            (Set.uIcc (-1 : ℝ) 1) :=
        (hf_comp.comp hx_cont' (Set.mapsTo_image xReal _)).mul
          (Complex.continuous_ofReal.continuousOn.comp hx'_cont' (Set.mapsTo_univ _ _))
      refine hcont₂.intervalIntegrable.congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le (by norm_num)] at ht
      obtain ⟨hxt, hx't⟩ := hx_agree t (Set.Ioc_subset_Icc_self ht)
      simp [hxt, hx't]
    apply Complex.ext
    · have h1 : (∫ z in (-1 : ℝ)..1, (f ↑z).re) = (∫ z in (-1 : ℝ)..1, f ↑z).re :=
        Complex.reCLM.intervalIntegral_comp_comm hint₁
      have h2 : (∫ t in (-1 : ℝ)..1, (f (x ↑t) * x' ↑t).re) =
          (∫ t in (-1 : ℝ)..1, f (x ↑t) * x' ↑t).re :=
        Complex.reCLM.intervalIntegral_comp_comm hint₂
      rw [← h1, ← h2, ← hcov_re]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [huIcc] at ht
      obtain ⟨hxt, hx't⟩ := hx_agree t ht
      rw [hxt, hx't]; simp [mul_comm]
    · have h1 : (∫ z in (-1 : ℝ)..1, (f ↑z).im) = (∫ z in (-1 : ℝ)..1, f ↑z).im :=
        Complex.imCLM.intervalIntegral_comp_comm hint₁
      have h2 : (∫ t in (-1 : ℝ)..1, (f (x ↑t) * x' ↑t).im) =
          (∫ t in (-1 : ℝ)..1, f (x ↑t) * x' ↑t).im :=
        Complex.imCLM.intervalIntegral_comp_comm hint₂
      rw [← h1, ← h2, ← hcov_im]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [huIcc] at ht
      obtain ⟨hxt, hx't⟩ := hx_agree t ht
      rw [hxt, hx't]; simp [mul_comm]
  rw [hcov, transformedGaussLegendre_def]
  exact norm_integral_sub_gaussLegendreQuad_le hρ hg_diff hM hn

/-! ### 3. Section 4.2.1: Hyperbolic Sine Map -/

/-- Hyperbolic sine conformal transformation (Equation (26)) for a singularity at $A \pm Bi$. -/
noncomputable def sinhMap (A B t : ℝ) : ℝ :=
  A + B * Real.sinh
    (((1 - t) / 2) * Real.arsinh ((-1 - A) / B) + ((1 + t) / 2) * Real.arsinh ((1 - A) / B))

/-- Definitional unfolding of `sinhMap`. -/
theorem sinhMap_def (A B t : ℝ) :
    sinhMap A B t =
      A + B * Real.sinh
        (((1 - t) / 2) * Real.arsinh ((-1 - A) / B) +
          ((1 + t) / 2) * Real.arsinh ((1 - A) / B)) := by
  rfl

/-- Complex extension of `sinhMap` to $\mathbb{C}$. -/
noncomputable def sinhMapComplex (A B : ℝ) (t : ℂ) : ℂ :=
  A + B * Complex.sinh
    (((1 - t) / 2) * Real.arsinh ((-1 - A) / B) + ((1 + t) / 2) * Real.arsinh ((1 - A) / B))

/-- Definitional unfolding of `sinhMapComplex`. -/
theorem sinhMapComplex_def (A B : ℝ) (t : ℂ) :
    sinhMapComplex A B t =
      A + B * Complex.sinh
        (((1 - t) / 2) * Real.arsinh ((-1 - A) / B) +
          ((1 + t) / 2) * Real.arsinh ((1 - A) / B)) := by
  rfl

/-- Derivative $x'(t)$ of the hyperbolic sine map `sinhMap A B`. -/
noncomputable def sinhMapDeriv (A B t : ℝ) : ℝ :=
  B * ((Real.arsinh ((1 - A) / B) - Real.arsinh ((-1 - A) / B)) / 2) *
    Real.cosh
      (((1 - t) / 2) * Real.arsinh ((-1 - A) / B) + ((1 + t) / 2) * Real.arsinh ((1 - A) / B))

/-- Definitional unfolding of `sinhMapDeriv`. -/
theorem sinhMapDeriv_def (A B t : ℝ) :
    sinhMapDeriv A B t =
      B * ((Real.arsinh ((1 - A) / B) - Real.arsinh ((-1 - A) / B)) / 2) *
        Real.cosh
          (((1 - t) / 2) * Real.arsinh ((-1 - A) / B) +
            ((1 + t) / 2) * Real.arsinh ((1 - A) / B)) := by
  rfl

/-- Preimage singularity $t^*$ satisfying $x(t^*) = A + Bi$ under `sinhMapComplex`
(Equation (27)). -/
noncomputable def sinhSingularity (A B : ℝ) : ℂ :=
  1 + (Complex.I * Real.pi - 2 * Real.arsinh ((1 - A) / B)) /
    (Real.arsinh ((1 - A) / B) + Real.arsinh ((1 + A) / B))

/-- Definitional unfolding of `sinhSingularity`. -/
theorem sinhSingularity_def (A B : ℝ) :
    sinhSingularity A B =
      1 + (Complex.I * Real.pi - 2 * Real.arsinh ((1 - A) / B)) /
        (Real.arsinh ((1 - A) / B) + Real.arsinh ((1 + A) / B)) := by
  rfl

/-- Left endpoint condition $x(-1) = -1$ for `sinhMap` ($B \ne 0$). -/
theorem sinhMap_neg_one (A : ℝ) {B : ℝ} (hB : B ≠ 0) : sinhMap A B (-1) = -1 := by
  rw [sinhMap_def]
  have harg :
      ((1 - (-1 : ℝ)) / 2) * Real.arsinh ((-1 - A) / B) +
        ((1 + (-1 : ℝ)) / 2) * Real.arsinh ((1 - A) / B) =
      Real.arsinh ((-1 - A) / B) := by ring
  rw [harg, Real.sinh_arsinh, mul_div_cancel₀ _ hB]; ring

/-- Right endpoint condition $x(1) = 1$ for `sinhMap` ($B \ne 0$). -/
theorem sinhMap_one (A : ℝ) {B : ℝ} (hB : B ≠ 0) : sinhMap A B 1 = 1 := by
  rw [sinhMap_def]
  have harg :
      ((1 - (1 : ℝ)) / 2) * Real.arsinh ((-1 - A) / B) +
        ((1 + (1 : ℝ)) / 2) * Real.arsinh ((1 - A) / B) =
      Real.arsinh ((1 - A) / B) := by ring
  rw [harg, Real.sinh_arsinh, mul_div_cancel₀ _ hB]; ring

/-- Derivative of `sinhMap A B` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_sinhMap (A B t : ℝ) :
    HasDerivAt (sinhMap A B) (sinhMapDeriv A B t) t := by
  set α₁ := Real.arsinh ((-1 - A) / B)
  set α₂ := Real.arsinh ((1 - A) / B)
  have hlin :
      HasDerivAt (fun s : ℝ ↦ ((1 - s) / 2) * α₁ + ((1 + s) / 2) * α₂)
        ((α₂ - α₁) / 2) t := by
    have h0 : HasDerivAt (fun s : ℝ ↦ ((α₂ - α₁) / 2) * s + (α₁ + α₂) / 2)
        ((α₂ - α₁) / 2) t := by
      simpa using ((hasDerivAt_id t).const_mul ((α₂ - α₁) / 2)).add_const ((α₁ + α₂) / 2)
    have heq :
        (fun s : ℝ ↦ ((1 - s) / 2) * α₁ + ((1 + s) / 2) * α₂) =
          fun s : ℝ ↦ ((α₂ - α₁) / 2) * s + (α₁ + α₂) / 2 := by
      ext s; ring
    rwa [heq]
  have hcomp :
      HasDerivAt (fun s : ℝ ↦ A + B * Real.sinh (((1 - s) / 2) * α₁ + ((1 + s) / 2) * α₂))
        (B * (Real.cosh (((1 - t) / 2) * α₁ + ((1 + t) / 2) * α₂) * ((α₂ - α₁) / 2))) t :=
    (((Real.hasDerivAt_sinh _).comp t hlin).const_mul B).const_add A
  have hfun :
      sinhMap A B =
        fun s : ℝ ↦ A + B * Real.sinh (((1 - s) / 2) * α₁ + ((1 + s) / 2) * α₂) :=
    funext (sinhMap_def A B)
  rw [hfun, sinhMapDeriv_def]
  convert hcomp using 1; ring

/-- For $B > 0$, `sinhMap A B` solves the boundary value problem
$x'(t) = k \sqrt{(x(t) - A)^2 + B^2}$ (Equation (25)). -/
theorem sinhMap_satisfies_bvp (A : ℝ) {B : ℝ} (hB : 0 < B) (t : ℝ) :
    let k := (Real.arsinh ((1 - A) / B) - Real.arsinh ((-1 - A) / B)) / 2
    sinhMapDeriv A B t = k * Real.sqrt ((sinhMap A B t - A) ^ 2 + B ^ 2) := by
  intro k
  rw [sinhMapDeriv_def, sinhMap_def]
  set θ := ((1 - t) / 2) * Real.arsinh ((-1 - A) / B) + ((1 + t) / 2) * Real.arsinh ((1 - A) / B)
  have hsq : (A + B * Real.sinh θ - A) ^ 2 + B ^ 2 = (B * Real.cosh θ) ^ 2 := by
    calc (A + B * Real.sinh θ - A) ^ 2 + B ^ 2
        = B ^ 2 * (1 + Real.sinh θ ^ 2) := by ring
      _ = B ^ 2 * Real.cosh θ ^ 2 := by rw [← Real.cosh_sq']
      _ = (B * Real.cosh θ) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (mul_nonneg hB.le (Real.cosh_pos θ).le)]
  dsimp only [k]; ring

private lemma arsinh_sub_add_arsinh_add_pos (A : ℝ) {B : ℝ} (hB : 0 < B) :
    0 < Real.arsinh ((1 - A) / B) + Real.arsinh ((1 + A) / B) := by
  have hlt : -((1 + A) / B) < (1 - A) / B := by
    rw [← neg_div]; exact div_lt_div_of_pos_right (by linarith) hB
  have hmono := Real.arsinh_strictMono hlt
  rw [Real.arsinh_neg] at hmono; linarith

private lemma complexSinh_pi_div_two_mul_I :
    Complex.sinh ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
  rw [Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one, one_mul]

/-- For $B > 0$, `sinhMapComplex A B` maps `sinhSingularity A B` to $A + Bi$ (Equation (27)). -/
theorem sinhMapComplex_singularity (A : ℝ) {B : ℝ} (hB : 0 < B) :
    sinhMapComplex A B (sinhSingularity A B) = A + B * Complex.I := by
  rw [sinhMapComplex_def, sinhSingularity_def]
  have hD_pos := arsinh_sub_add_arsinh_add_pos A hB
  set α₁ : ℂ := ↑(Real.arsinh ((1 + A) / B))
  set α₂ : ℂ := ↑(Real.arsinh ((1 - A) / B))
  have hD_ne : α₂ + α₁ ≠ 0 := by
    rw [show α₂ + α₁ = ((Real.arsinh ((1 - A) / B) + Real.arsinh ((1 + A) / B) : ℝ) : ℂ) by
      dsimp only [α₁, α₂]; push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hD_pos.ne'
  have hodd : (Real.arsinh ((-1 - A) / B) : ℂ) = -α₁ := by
    rw [show (-1 - A) / B = -((1 + A) / B) by ring, Real.arsinh_neg, Complex.ofReal_neg]
  rw [hodd]
  change (A : ℂ) + B * Complex.sinh
    (((1 - (1 + (Complex.I * Real.pi - 2 * α₂) / (α₂ + α₁))) / 2) * (-α₁) +
      ((1 + (1 + (Complex.I * Real.pi - 2 * α₂) / (α₂ + α₁))) / 2) * α₂) = A + B * Complex.I
  have harg :
      ((1 - (1 + (Complex.I * Real.pi - 2 * α₂) / (α₂ + α₁))) / 2) * (-α₁) +
        ((1 + (1 + (Complex.I * Real.pi - 2 * α₂) / (α₂ + α₁))) / 2) * α₂ =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp [hD_ne]; ring
  rw [harg, complexSinh_pi_div_two_mul_I]

/-! ### 4. Section 4.2.2: Tee–Hale Elliptic Sine Conformal Map -/

/-- Parameter $c \in (-1, 1)$ in Tee and Hale's elliptic sine map (Equation (28)). -/
noncomputable def ellipticComplexC (A B : ℝ) : ℝ :=
  (Real.sign A / Real.sqrt 2) *
    Real.sqrt (A ^ 2 + B ^ 2 + 1 - Real.sqrt ((A ^ 2 + B ^ 2 + 1) ^ 2 - 4 * A ^ 2))

/-- Definitional unfolding of `ellipticComplexC`. -/
theorem ellipticComplexC_def (A B : ℝ) :
    ellipticComplexC A B =
      (Real.sign A / Real.sqrt 2) *
        Real.sqrt (A ^ 2 + B ^ 2 + 1 - Real.sqrt ((A ^ 2 + B ^ 2 + 1) ^ 2 - 4 * A ^ 2)) := by
  rfl

/-- Elliptic parameter $m \in (0, 1)$ in Tee and Hale's elliptic sine map (Equation (29)). -/
noncomputable def ellipticComplexM (A B : ℝ) : ℝ :=
  (-B + Real.sqrt (B ^ 2 + 1 - ellipticComplexC A B ^ 2)) ^ 4 / (1 - ellipticComplexC A B ^ 2) ^ 2

/-- Definitional unfolding of `ellipticComplexM`. -/
theorem ellipticComplexM_def (A B : ℝ) :
    ellipticComplexM A B =
      (-B + Real.sqrt (B ^ 2 + 1 - ellipticComplexC A B ^ 2)) ^ 4 /
        (1 - ellipticComplexC A B ^ 2) ^ 2 := by
  rfl

/-- Tee and Hale's elliptic sine conformal map $x(t)$ on $[-1, 1]$ (Equation (31)). -/
noncomputable def ellipticComplexMap (A B t : ℝ) : ℝ :=
  let c := ellipticComplexC A B
  let m := ellipticComplexM A B
  let h := schwarzMapReal m t
  c / m ^ (1 / 4 : ℝ) -
    ((1 - m ^ (1 / 2 : ℝ)) / (2 * m ^ (1 / 4 : ℝ))) * ((1 - c) / (h - 1) + (1 + c) / (h + 1))

/-- Definitional unfolding of `ellipticComplexMap`. -/
theorem ellipticComplexMap_def (A B t : ℝ) :
    ellipticComplexMap A B t =
      let c := ellipticComplexC A B
      let m := ellipticComplexM A B
      let h := schwarzMapReal m t
      c / m ^ (1 / 4 : ℝ) -
        ((1 - m ^ (1 / 2 : ℝ)) / (2 * m ^ (1 / 4 : ℝ))) *
          ((1 - c) / (h - 1) + (1 + c) / (h + 1)) := by
  rfl

/-- Derivative $x'(t)$ of Tee and Hale's elliptic sine map on $(-1, 1)$. -/
noncomputable def ellipticComplexMapDeriv (A B t : ℝ) : ℝ :=
  let c := ellipticComplexC A B
  let m := ellipticComplexM A B
  let h := schwarzMapReal m t
  ((1 - m ^ (1 / 2 : ℝ)) / (2 * m ^ (1 / 4 : ℝ))) *
    ((1 - c) / (h - 1) ^ 2 + (1 + c) / (h + 1) ^ 2) * schwarzMapDerivReal m t

/-- Definitional unfolding of `ellipticComplexMapDeriv`. -/
theorem ellipticComplexMapDeriv_def (A B t : ℝ) :
    ellipticComplexMapDeriv A B t =
      let c := ellipticComplexC A B
      let m := ellipticComplexM A B
      let h := schwarzMapReal m t
      ((1 - m ^ (1 / 2 : ℝ)) / (2 * m ^ (1 / 4 : ℝ))) *
        ((1 - c) / (h - 1) ^ 2 + (1 + c) / (h + 1) ^ 2) * schwarzMapDerivReal m t := by
  rfl

/-- Enlarged Bernstein ellipse parameter $\rho = \exp\bigl(\frac{\pi K(1 - m)}{4 K(m)}\bigr)$
for Tee and Hale's elliptic sine map (Equation (32)). -/
noncomputable def ellipticComplexRho (A B : ℝ) : ℝ :=
  schwarzRho (ellipticComplexM A B)

/-- Definitional unfolding of `ellipticComplexRho`. -/
theorem ellipticComplexRho_def (A B : ℝ) :
    ellipticComplexRho A B = schwarzRho (ellipticComplexM A B) := by
  rfl

/-- For every $A \in \mathbb{R}$ and $B > 0$, `ellipticComplexC A B ^ 2 < 1`. -/
theorem ellipticComplexC_sq_lt_one (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ellipticComplexC A B ^ 2 < 1 := by
  rcases eq_or_ne A 0 with rfl | hA
  · rw [ellipticComplexC_def, Real.sign_zero]; norm_num
  · have hB2 : 0 < B ^ 2 := sq_pos_of_pos hB
    have hD_eq : (A ^ 2 + B ^ 2 + 1) ^ 2 - 4 * A ^ 2 = (A ^ 2 + B ^ 2 - 1) ^ 2 + 4 * B ^ 2 := by
      ring
    have hD_pos : 0 < (A ^ 2 + B ^ 2 + 1) ^ 2 - 4 * A ^ 2 := by rw [hD_eq]; positivity
    set R := Real.sqrt ((A ^ 2 + B ^ 2 + 1) ^ 2 - 4 * A ^ 2)
    have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
    have hR_sq : R ^ 2 = (A ^ 2 + B ^ 2 + 1) ^ 2 - 4 * A ^ 2 := Real.sq_sqrt hD_pos.le
    have hR_le : R ≤ A ^ 2 + B ^ 2 + 1 := by
      have : R ^ 2 ≤ (A ^ 2 + B ^ 2 + 1) ^ 2 := by linarith [sq_nonneg A]
      nlinarith
    have hR_gt : |A ^ 2 + B ^ 2 - 1| < R := by
      have hpos : 0 < 4 * B ^ 2 := by positivity
      have h1 : |A ^ 2 + B ^ 2 - 1| ^ 2 < R ^ 2 := by rw [sq_abs, hR_sq, hD_eq]; linarith
      nlinarith [abs_nonneg (A ^ 2 + B ^ 2 - 1)]
    have hc_sq : ellipticComplexC A B ^ 2 = (A ^ 2 + B ^ 2 + 1 - R) / 2 := by
      rw [ellipticComplexC_def, mul_pow, div_pow, sign_sq_of_ne_zero hA,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (sub_nonneg.mpr hR_le)]
      ring
    rw [hc_sq]
    linarith [le_abs_self (A ^ 2 + B ^ 2 - 1)]

/-- For every $A \in \mathbb{R}$ and $B > 0$, $0 < m(A, B) < 1$. -/
theorem ellipticComplexM_mem_Ioo (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ellipticComplexM A B ∈ Set.Ioo (0 : ℝ) 1 := by
  have hc2 := ellipticComplexC_sq_lt_one A hB
  set c := ellipticComplexC A B
  have h1c_pos : 0 < 1 - c ^ 2 := sub_pos.mpr hc2
  have hB2 : 0 < B ^ 2 := sq_pos_of_pos hB
  have hrad_gt : B ^ 2 < B ^ 2 + 1 - c ^ 2 := by linarith
  have hrad_pos : 0 < B ^ 2 + 1 - c ^ 2 := by linarith
  set s := Real.sqrt (B ^ 2 + 1 - c ^ 2)
  have hs_sq : s ^ 2 = B ^ 2 + 1 - c ^ 2 := Real.sq_sqrt hrad_pos.le
  have hs_gt_B : B < s := by
    rw [← Real.sqrt_sq hB.le]; exact Real.sqrt_lt_sqrt (sq_nonneg B) hrad_gt
  have hw_pos : 0 < -B + s := by linarith
  have hm_pos : 0 < ellipticComplexM A B := by rw [ellipticComplexM_def]; positivity
  have hprod : (-B + s) * (s + B) = 1 - c ^ 2 := by
    calc (-B + s) * (s + B) = s ^ 2 - B ^ 2 := by ring
      _ = 1 - c ^ 2 := by linarith
  have hs_gt_1c : Real.sqrt (1 - c ^ 2) < s + B := by
    have hlt : Real.sqrt (1 - c ^ 2) < s := Real.sqrt_lt_sqrt h1c_pos.le (by linarith)
    linarith
  have hw_lt : -B + s < Real.sqrt (1 - c ^ 2) := by
    have hsqrt_pos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr h1c_pos
    nlinarith [Real.sq_sqrt h1c_pos.le]
  have hm_lt : ellipticComplexM A B < 1 := by
    rw [ellipticComplexM_def, div_lt_one (sq_pos_of_pos h1c_pos)]
    have hw2_lt : (-B + s) ^ 2 < 1 - c ^ 2 := by
      have hsq : (-B + s) ^ 2 < Real.sqrt (1 - c ^ 2) ^ 2 :=
        sq_lt_sq.mpr (by
          rw [abs_of_pos hw_pos, abs_of_pos (Real.sqrt_pos.mpr h1c_pos)]; exact hw_lt)
      rwa [Real.sq_sqrt h1c_pos.le] at hsq
    nlinarith [sq_nonneg ((-B + s) ^ 2)]
  exact ⟨hm_pos, hm_lt⟩

/-- Left endpoint condition $x(-1) = -1$ for Tee and Hale's elliptic sine map ($B > 0$). -/
theorem ellipticComplexMap_neg_one (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ellipticComplexMap A B (-1) = -1 := by
  have hm := ellipticComplexM_mem_Ioo A hB
  rw [ellipticComplexMap_def]; dsimp only
  rw [schwarzMapReal_neg_one hm.1.le hm.2]
  set c := ellipticComplexC A B
  set m := ellipticComplexM A B
  set r := m ^ (1 / 4 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hm.1 _
  have hr_lt : r < 1 := Real.rpow_lt_one hm.1.le hm.2 (by norm_num)
  have hm_half : m ^ (1 / 2 : ℝ) = r ^ 2 := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm.1.le]; norm_num
  rw [hm_half]
  field_simp [hr_pos.ne', (by linarith : -r - 1 ≠ 0), (by linarith : -r + 1 ≠ 0)]
  ring

/-- Right endpoint condition $x(1) = 1$ for Tee and Hale's elliptic sine map ($B > 0$). -/
theorem ellipticComplexMap_one (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ellipticComplexMap A B 1 = 1 := by
  have hm := ellipticComplexM_mem_Ioo A hB
  rw [ellipticComplexMap_def]; dsimp only
  rw [schwarzMapReal_one hm.1.le hm.2]
  set c := ellipticComplexC A B
  set m := ellipticComplexM A B
  set r := m ^ (1 / 4 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hm.1 _
  have hr_lt : r < 1 := Real.rpow_lt_one hm.1.le hm.2 (by norm_num)
  have hm_half : m ^ (1 / 2 : ℝ) = r ^ 2 := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm.1.le]; norm_num
  rw [hm_half]
  field_simp [hr_pos.ne', (by linarith : r - 1 ≠ 0), (by linarith : r + 1 ≠ 0)]
  ring

/-- Derivative of Tee and Hale's elliptic sine map on $(-1, 1)$ for $B > 0$. -/
theorem hasDerivAt_ellipticComplexMap (A : ℝ) {B : ℝ} (hB : 0 < B)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (ellipticComplexMap A B) (ellipticComplexMapDeriv A B t) t := by
  have hm := ellipticComplexM_mem_Ioo A hB
  set c := ellipticComplexC A B
  set m := ellipticComplexM A B
  set α := (1 - m ^ (1 / 2 : ℝ)) / (2 * m ^ (1 / 4 : ℝ))
  have hh_abs : |schwarzMapReal m t| < 1 :=
    abs_schwarzMapReal_lt_one hm.1.le hm.2 ⟨ht.1.le, ht.2.le⟩
  have hh_sub_ne : schwarzMapReal m t - 1 ≠ 0 := by linarith [(abs_lt.mp hh_abs).2]
  have hh_add_ne : schwarzMapReal m t + 1 ≠ 0 := by linarith [(abs_lt.mp hh_abs).1]
  have hh_deriv := hasDerivAt_schwarzMapReal hm.1.le hm.2 ht
  have hd₁ :
      HasDerivAt (fun s : ℝ ↦ (1 - c) / (schwarzMapReal m s - 1))
        (-(1 - c) * schwarzMapDerivReal m t / (schwarzMapReal m t - 1) ^ 2) t := by
    convert ((hh_deriv.sub_const 1).inv hh_sub_ne).const_mul (1 - c) using 1
    · ext s; simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]; ring
  have hd₂ :
      HasDerivAt (fun s : ℝ ↦ (1 + c) / (schwarzMapReal m s + 1))
        (-(1 + c) * schwarzMapDerivReal m t / (schwarzMapReal m t + 1) ^ 2) t := by
    convert ((hh_deriv.add_const 1).inv hh_add_ne).const_mul (1 + c) using 1
    · ext s; simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]; ring
  have hcomp :
      HasDerivAt (fun s : ℝ ↦ c / m ^ (1 / 4 : ℝ) -
          α * ((1 - c) / (schwarzMapReal m s - 1) + (1 + c) / (schwarzMapReal m s + 1)))
        (-(α * (-(1 - c) * schwarzMapDerivReal m t / (schwarzMapReal m t - 1) ^ 2 +
          -(1 + c) * schwarzMapDerivReal m t / (schwarzMapReal m t + 1) ^ 2))) t :=
    ((hd₁.add hd₂).const_mul α).const_sub (c / m ^ (1 / 4 : ℝ))
  have hfun :
      ellipticComplexMap A B = fun s : ℝ ↦ c / m ^ (1 / 4 : ℝ) -
        α * ((1 - c) / (schwarzMapReal m s - 1) + (1 + c) / (schwarzMapReal m s + 1)) :=
    funext (ellipticComplexMap_def A B)
  rw [hfun, ellipticComplexMapDeriv_def]
  convert hcomp using 1
  dsimp only [α, c, m]; ring

/-- For every $A \in \mathbb{R}$ and $B > 0$, `1 < ellipticComplexRho A B`. -/
theorem one_lt_ellipticComplexRho (A : ℝ) {B : ℝ} (hB : 0 < B) :
    1 < ellipticComplexRho A B := by
  have hm := ellipticComplexM_mem_Ioo A hB
  rw [ellipticComplexRho_def]
  exact one_lt_schwarzRho hm.1 hm.2

/-! ### 5. Section 4.2.3: Jafari-Varzaneh and Hosseini's Mapping -/

/-- Parameter $\alpha = \frac{1}{2}\mathrm{arsinh}\bigl(\frac{1 - A}{B}\bigr) +
\frac{1}{2}\mathrm{arsinh}\bigl(\frac{1 + A}{B}\bigr)$ in Jafari-Varzaneh's map. -/
noncomputable def jafariVarzanehAlpha (A B : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.arsinh ((1 - A) / B) + (1 / 2 : ℝ) * Real.arsinh ((1 + A) / B)

/-- Definitional unfolding of `jafariVarzanehAlpha`. -/
theorem jafariVarzanehAlpha_def (A B : ℝ) :
    jafariVarzanehAlpha A B =
      (1 / 2 : ℝ) * Real.arsinh ((1 - A) / B) + (1 / 2 : ℝ) * Real.arsinh ((1 + A) / B) := by
  rfl

/-- Jafari-Varzaneh and Hosseini's composite conformal transformation (Equation (34)). -/
noncomputable def jafariVarzanehMap (A B L t : ℝ) : ℝ :=
  let α := jafariVarzanehAlpha A B
  A + B * Real.sinh (Real.arsinh ((1 - A) / B) - α +
    ((2 * α * L + Real.pi) / 2) * Real.tan (t * Real.arctan (2 * α / (2 * α * L + Real.pi))))

/-- Definitional unfolding of `jafariVarzanehMap`. -/
theorem jafariVarzanehMap_def (A B L t : ℝ) :
    jafariVarzanehMap A B L t =
      let α := jafariVarzanehAlpha A B
      A + B * Real.sinh (Real.arsinh ((1 - A) / B) - α +
        ((2 * α * L + Real.pi) / 2) *
          Real.tan (t * Real.arctan (2 * α / (2 * α * L + Real.pi)))) := by
  rfl

/-- Complex extension of Jafari-Varzaneh and Hosseini's transformation to $\mathbb{C}$. -/
noncomputable def jafariVarzanehMapComplex (A B L : ℝ) (t : ℂ) : ℂ :=
  let α := jafariVarzanehAlpha A B
  A + B * Complex.sinh (Real.arsinh ((1 - A) / B) - α +
    ((2 * α * L + Real.pi) / 2) * Complex.tan (t * Real.arctan (2 * α / (2 * α * L + Real.pi))))

/-- Definitional unfolding of `jafariVarzanehMapComplex`. -/
theorem jafariVarzanehMapComplex_def (A B L : ℝ) (t : ℂ) :
    jafariVarzanehMapComplex A B L t =
      let α := jafariVarzanehAlpha A B
      A + B * Complex.sinh (Real.arsinh ((1 - A) / B) - α +
        ((2 * α * L + Real.pi) / 2) *
          Complex.tan (t * Real.arctan (2 * α / (2 * α * L + Real.pi)))) := by
  rfl

/-- Preimage singularity $t^*$ satisfying $x(t^*) = A + Bi$ under Jafari-Varzaneh's map
(Equation (35) `\label{eq:sinhmapsing}`). -/
noncomputable def jafariVarzanehSingularity (A B L : ℝ) : ℂ :=
  let α := jafariVarzanehAlpha A B
  Complex.arctan ((2 * α - 2 * Real.arsinh ((1 - A) / B) + Complex.I * Real.pi) /
    (2 * α * L + Real.pi)) /
    Real.arctan (2 * α / (2 * α * L + Real.pi))

/-- Definitional unfolding of `jafariVarzanehSingularity`. -/
theorem jafariVarzanehSingularity_def (A B L : ℝ) :
    jafariVarzanehSingularity A B L =
      let α := jafariVarzanehAlpha A B
      Complex.arctan ((2 * α - 2 * Real.arsinh ((1 - A) / B) + Complex.I * Real.pi) /
        (2 * α * L + Real.pi)) /
        Real.arctan (2 * α / (2 * α * L + Real.pi)) := by
  rfl

private lemma jafariVarzanehAlpha_pos (A : ℝ) {B : ℝ} (hB : 0 < B) :
    0 < jafariVarzanehAlpha A B := by
  have h := arsinh_sub_add_arsinh_add_pos A hB
  rw [jafariVarzanehAlpha_def]; linarith

/-- Left endpoint condition $x(-1) = -1$ for Jafari-Varzaneh's map ($B > 0, L > 0$). -/
theorem jafariVarzanehMap_neg_one (A : ℝ) {B L : ℝ} (hB : 0 < B) (hL : 0 < L) :
    jafariVarzanehMap A B L (-1) = -1 := by
  have hα := jafariVarzanehAlpha_pos A hB
  have hden : 2 * jafariVarzanehAlpha A B * L + Real.pi ≠ 0 := by
    have := Real.pi_pos; positivity
  rw [jafariVarzanehMap_def]; dsimp only
  rw [neg_one_mul, Real.tan_neg, Real.tan_arctan]
  have harg :
      Real.arsinh ((1 - A) / B) - jafariVarzanehAlpha A B +
        ((2 * jafariVarzanehAlpha A B * L + Real.pi) / 2) *
          -(2 * jafariVarzanehAlpha A B / (2 * jafariVarzanehAlpha A B * L + Real.pi)) =
      Real.arsinh ((-1 - A) / B) := by
    have h1 :
        Real.arsinh ((1 - A) / B) - jafariVarzanehAlpha A B +
          ((2 * jafariVarzanehAlpha A B * L + Real.pi) / 2) *
            -(2 * jafariVarzanehAlpha A B / (2 * jafariVarzanehAlpha A B * L + Real.pi)) =
        Real.arsinh ((1 - A) / B) - 2 * jafariVarzanehAlpha A B := by field_simp [hden]; ring
    rw [h1, jafariVarzanehAlpha_def, show (-1 - A) / B = -((1 + A) / B) by ring, Real.arsinh_neg]
    ring
  rw [harg, Real.sinh_arsinh, mul_div_cancel₀ _ hB.ne']; ring

/-- Right endpoint condition $x(1) = 1$ for Jafari-Varzaneh's map ($B > 0, L > 0$). -/
theorem jafariVarzanehMap_one (A : ℝ) {B L : ℝ} (hB : 0 < B) (hL : 0 < L) :
    jafariVarzanehMap A B L 1 = 1 := by
  have hα := jafariVarzanehAlpha_pos A hB
  have hden : 2 * jafariVarzanehAlpha A B * L + Real.pi ≠ 0 := by
    have := Real.pi_pos; positivity
  rw [jafariVarzanehMap_def]; dsimp only
  rw [one_mul, Real.tan_arctan]
  have harg :
      Real.arsinh ((1 - A) / B) - jafariVarzanehAlpha A B +
        ((2 * jafariVarzanehAlpha A B * L + Real.pi) / 2) *
          (2 * jafariVarzanehAlpha A B / (2 * jafariVarzanehAlpha A B * L + Real.pi)) =
      Real.arsinh ((1 - A) / B) := by field_simp [hden]; ring
  rw [harg, Real.sinh_arsinh, mul_div_cancel₀ _ hB.ne']; ring

/-- For $B > 0$ and $L > 0$, `jafariVarzanehMapComplex A B L` maps
`jafariVarzanehSingularity A B L` to $A + Bi$ (Equation (35)). -/
theorem jafariVarzanehMapComplex_singularity (A : ℝ) {B L : ℝ} (hB : 0 < B) (hL : 0 < L) :
    jafariVarzanehMapComplex A B L (jafariVarzanehSingularity A B L) = A + B * Complex.I := by
  have hα := jafariVarzanehAlpha_pos A hB
  have hpi := Real.pi_pos
  have hden_pos : 0 < 2 * jafariVarzanehAlpha A B * L + Real.pi := by positivity
  have hden_ne : ((2 * jafariVarzanehAlpha A B * L + Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hatan_pos : 0 < Real.arctan (2 * jafariVarzanehAlpha A B /
      (2 * jafariVarzanehAlpha A B * L + Real.pi)) :=
    Real.arctan_pos.mpr (div_pos (by positivity) hden_pos)
  have hatan_ne :
      ((Real.arctan (2 * jafariVarzanehAlpha A B /
        (2 * jafariVarzanehAlpha A B * L + Real.pi)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hatan_pos.ne'
  set α := jafariVarzanehAlpha A B
  set s₂ : ℂ := ↑(Real.arsinh ((1 - A) / B))
  set w : ℂ := (2 * α - 2 * s₂ + Complex.I * Real.pi) / (2 * α * L + Real.pi)
  have hw_im : w.im = Real.pi / (2 * α * L + Real.pi) := by
    dsimp only [w, s₂]
    rw [show ((2 * (α : ℂ) * L + Real.pi)) = ((2 * α * L + Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.div_ofReal_im]
    simp
  have hw_im_lt : w.im < 1 := by
    rw [hw_im, div_lt_one hden_pos]; linarith [mul_pos (mul_pos two_pos hα) hL]
  have hw_ne_I : w ≠ Complex.I := fun h ↦ by rw [h, Complex.I_im] at hw_im_lt; linarith
  have hw_ne_neg_I : w ≠ -Complex.I := fun h ↦ by
    have : 0 < w.im := by rw [hw_im]; positivity
    rw [h, Complex.neg_im, Complex.I_im] at this; linarith
  rw [jafariVarzanehMapComplex_def, jafariVarzanehSingularity_def]; dsimp only
  change (A : ℂ) + B * Complex.sinh
    (s₂ - α + ((2 * α * L + Real.pi) / 2) *
      Complex.tan ((Complex.arctan w / _) * _)) = A + B * Complex.I
  rw [div_mul_cancel₀ _ hatan_ne, Complex.tan_arctan hw_ne_I hw_ne_neg_I]
  have harg :
      s₂ - α + ((2 * α * L + Real.pi) / 2) * w = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    set D : ℂ := 2 * (α : ℂ) * L + Real.pi
    have hD : D ≠ 0 := by dsimp only [D]; exact_mod_cast hden_pos.ne'
    apply mul_right_cancel₀ hD
    have hwD : w * D = 2 * (α : ℂ) - 2 * s₂ + Complex.I * Real.pi := by
      dsimp only [w, D]; exact div_mul_cancel₀ _ hD
    calc
      (s₂ - (α : ℂ) + (D / 2) * w) * D
          = (s₂ - (α : ℂ)) * D + (D / 2) * (w * D) := by ring
      _ = (s₂ - (α : ℂ)) * D + (D / 2) * (2 * (α : ℂ) - 2 * s₂ + Complex.I * Real.pi) := by
            rw [hwD]
      _ = (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * D := by
            dsimp only [D]; push_cast; ring
  rw [harg, complexSinh_pi_div_two_mul_I]

/-! ### 6. Section 4.2.4: Elliott and Johnston's Iterated Sinh Map -/

/-- Affine inner function $\ell(t)$ in Elliott and Johnston's iterated sinh map (Equation (36)). -/
noncomputable def iteratedSinhLine (A B t : ℝ) : ℝ :=
  ((t + 1) / 2) * Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 - A) / B)) +
    ((t - 1) / 2) * Real.arsinh ((2 / Real.pi) * Real.arsinh ((A + 1) / B))

/-- Definitional unfolding of `iteratedSinhLine`. -/
theorem iteratedSinhLine_def (A B t : ℝ) :
    iteratedSinhLine A B t =
      ((t + 1) / 2) * Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 - A) / B)) +
        ((t - 1) / 2) * Real.arsinh ((2 / Real.pi) * Real.arsinh ((A + 1) / B)) := by
  rfl

/-- Complex extension of `iteratedSinhLine` to $\mathbb{C}$. -/
noncomputable def iteratedSinhLineComplex (A B : ℝ) (t : ℂ) : ℂ :=
  ((t + 1) / 2) * Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 - A) / B)) +
    ((t - 1) / 2) * Real.arsinh ((2 / Real.pi) * Real.arsinh ((A + 1) / B))

/-- Definitional unfolding of `iteratedSinhLineComplex`. -/
theorem iteratedSinhLineComplex_def (A B : ℝ) (t : ℂ) :
    iteratedSinhLineComplex A B t =
      ((t + 1) / 2) * Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 - A) / B)) +
        ((t - 1) / 2) * Real.arsinh ((2 / Real.pi) * Real.arsinh ((A + 1) / B)) := by
  rfl

/-- Elliott and Johnston's iterated sinh transformation
$x(t) = A + B \sinh\bigl(\frac{\pi}{2} \sinh(\ell(t))\bigr)$ (Equation (36)). -/
noncomputable def iteratedSinhMap (A B t : ℝ) : ℝ :=
  A + B * Real.sinh ((Real.pi / 2) * Real.sinh (iteratedSinhLine A B t))

/-- Definitional unfolding of `iteratedSinhMap`. -/
theorem iteratedSinhMap_def (A B t : ℝ) :
    iteratedSinhMap A B t =
      A + B * Real.sinh ((Real.pi / 2) * Real.sinh (iteratedSinhLine A B t)) := by
  rfl

/-- Complex extension of `iteratedSinhMap` to $\mathbb{C}$. -/
noncomputable def iteratedSinhMapComplex (A B : ℝ) (t : ℂ) : ℂ :=
  A + B * Complex.sinh ((Real.pi / 2) * Complex.sinh (iteratedSinhLineComplex A B t))

/-- Definitional unfolding of `iteratedSinhMapComplex`. -/
theorem iteratedSinhMapComplex_def (A B : ℝ) (t : ℂ) :
    iteratedSinhMapComplex A B t =
      A + B * Complex.sinh ((Real.pi / 2) * Complex.sinh (iteratedSinhLineComplex A B t)) := by
  rfl

/-- Preimage singularity $t^*$ satisfying $x(t^*) = A + Bi$ under the iterated sinh map
(Equation (37) `\label{eq:sinhsinhtstar}`). -/
noncomputable def iteratedSinhSingularity (A B : ℝ) : ℂ :=
  1 + (Complex.I * Real.pi - 2 * Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 - A) / B))) /
    (Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 - A) / B)) +
      Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 + A) / B)))

/-- Definitional unfolding of `iteratedSinhSingularity`. -/
theorem iteratedSinhSingularity_def (A B : ℝ) :
    iteratedSinhSingularity A B =
      1 + (Complex.I * Real.pi - 2 * Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 - A) / B))) /
        (Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 - A) / B)) +
          Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 + A) / B))) := by
  rfl

/-- Left endpoint condition $x(-1) = -1$ for the iterated sinh map ($B \ne 0$). -/
theorem iteratedSinhMap_neg_one (A : ℝ) {B : ℝ} (hB : B ≠ 0) :
    iteratedSinhMap A B (-1) = -1 := by
  rw [iteratedSinhMap_def, iteratedSinhLine_def]
  have hl :
      ((-1 + 1) / 2) * Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 - A) / B)) +
        ((-1 - 1) / 2) * Real.arsinh ((2 / Real.pi) * Real.arsinh ((A + 1) / B)) =
      -Real.arsinh ((2 / Real.pi) * Real.arsinh ((A + 1) / B)) := by ring
  rw [hl, Real.sinh_neg, Real.sinh_arsinh, mul_neg,
    show (Real.pi / 2) * ((2 / Real.pi) * Real.arsinh ((A + 1) / B)) =
      Real.arsinh ((A + 1) / B) by field_simp [Real.pi_ne_zero],
    Real.sinh_neg, Real.sinh_arsinh]
  field_simp [hB]; ring

/-- Right endpoint condition $x(1) = 1$ for the iterated sinh map ($B \ne 0$). -/
theorem iteratedSinhMap_one (A : ℝ) {B : ℝ} (hB : B ≠ 0) :
    iteratedSinhMap A B 1 = 1 := by
  rw [iteratedSinhMap_def, iteratedSinhLine_def]
  have hl :
      ((1 + 1) / 2) * Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 - A) / B)) +
        ((1 - 1) / 2) * Real.arsinh ((2 / Real.pi) * Real.arsinh ((A + 1) / B)) =
      Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 - A) / B)) := by ring
  rw [hl, Real.sinh_arsinh,
    show (Real.pi / 2) * ((2 / Real.pi) * Real.arsinh ((1 - A) / B)) =
      Real.arsinh ((1 - A) / B) by field_simp [Real.pi_ne_zero],
    Real.sinh_arsinh, mul_div_cancel₀ _ hB]; ring

/-- For $B > 0$, `iteratedSinhMapComplex A B` maps `iteratedSinhSingularity A B` to $A + Bi$
(Equation (37)). -/
theorem iteratedSinhMapComplex_singularity (A : ℝ) {B : ℝ} (hB : 0 < B) :
    iteratedSinhMapComplex A B (iteratedSinhSingularity A B) = A + B * Complex.I := by
  have hsum := arsinh_sub_add_arsinh_add_pos A hB
  have hpi := Real.pi_pos
  have hlt :
      -((2 / Real.pi) * Real.arsinh ((1 + A) / B)) < (2 / Real.pi) * Real.arsinh ((1 - A) / B) := by
    have : 0 < (2 / Real.pi) * (Real.arsinh ((1 - A) / B) + Real.arsinh ((1 + A) / B)) :=
      by positivity
    linarith
  have hβ_pos :
      0 < Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 - A) / B)) +
        Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 + A) / B)) := by
    have hmono := Real.arsinh_strictMono hlt
    rw [Real.arsinh_neg] at hmono; linarith
  set β₁ : ℂ := ↑(Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 - A) / B)))
  set β₂ : ℂ := ↑(Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 + A) / B)))
  have hβ_ne : β₁ + β₂ ≠ 0 := by
    rw [show β₁ + β₂ =
      ((Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 - A) / B)) +
        Real.arsinh ((2 / Real.pi) * Real.arsinh ((1 + A) / B)) : ℝ) : ℂ) by
      dsimp only [β₁, β₂]; push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hβ_pos.ne'
  rw [iteratedSinhMapComplex_def, iteratedSinhLineComplex_def, iteratedSinhSingularity_def]
  rw [show (A + 1) / B = (1 + A) / B by ring]
  change (A : ℂ) + B * Complex.sinh ((Real.pi / 2) * Complex.sinh
    (((1 + (Complex.I * Real.pi - 2 * β₁) / (β₁ + β₂) + 1) / 2) * β₁ +
      ((1 + (Complex.I * Real.pi - 2 * β₁) / (β₁ + β₂) - 1) / 2) * β₂)) = A + B * Complex.I
  have hl :
      ((1 + (Complex.I * Real.pi - 2 * β₁) / (β₁ + β₂) + 1) / 2) * β₁ +
        ((1 + (Complex.I * Real.pi - 2 * β₁) / (β₁ + β₂) - 1) / 2) * β₂ =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp [hβ_ne]; ring
  rw [hl, complexSinh_pi_div_two_mul_I]
  have harg₂ :
      ((Real.pi : ℂ) / 2) * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg₂, complexSinh_pi_div_two_mul_I]

/-! ### 7. Section 5.2: Nonreal Aperiodic Benchmark Integrands -/

/-- Benchmark integrand $g_1(x; \varepsilon) = -\log(\cosh(x - 2/3) - \cos\varepsilon) +
(\cosh(x - 2/3) - \cos\varepsilon)^{3/10}$ (Equation `\label{eq:firstg}`). -/
noncomputable def aperiodicComplexBench1 (ε x : ℝ) : ℝ :=
  -Real.log (Real.cosh (x - 2 / 3) - Real.cos ε) +
    (Real.cosh (x - 2 / 3) - Real.cos ε) ^ (3 / 10 : ℝ)

/-- Definitional unfolding of `aperiodicComplexBench1`. -/
theorem aperiodicComplexBench1_def (ε x : ℝ) :
    aperiodicComplexBench1 ε x =
      -Real.log (Real.cosh (x - 2 / 3) - Real.cos ε) +
        (Real.cosh (x - 2 / 3) - Real.cos ε) ^ (3 / 10 : ℝ) := by
  rfl

/-- Benchmark integrand $g_2(x; \varepsilon) = (\cosh(x - 2/3) - \cos\varepsilon)^{-1/2}$. -/
noncomputable def aperiodicComplexBench2 (ε x : ℝ) : ℝ :=
  1 / Real.sqrt (Real.cosh (x - 2 / 3) - Real.cos ε)

/-- Definitional unfolding of `aperiodicComplexBench2`. -/
theorem aperiodicComplexBench2_def (ε x : ℝ) :
    aperiodicComplexBench2 ε x = 1 / Real.sqrt (Real.cosh (x - 2 / 3) - Real.cos ε) := by
  rfl

/-- Benchmark integrand $g_3(x; \varepsilon) = \cos^2(6\pi x) /
\sqrt{\cosh(x - 2/3) - \cos\varepsilon}$. -/
noncomputable def aperiodicComplexBench3 (ε x : ℝ) : ℝ :=
  Real.cos (6 * Real.pi * x) ^ 2 / Real.sqrt (Real.cosh (x - 2 / 3) - Real.cos ε)

/-- Definitional unfolding of `aperiodicComplexBench3`. -/
theorem aperiodicComplexBench3_def (ε x : ℝ) :
    aperiodicComplexBench3 ε x =
      Real.cos (6 * Real.pi * x) ^ 2 / Real.sqrt (Real.cosh (x - 2 / 3) - Real.cos ε) := by
  rfl

/-- Benchmark integrand $g_4(x; \varepsilon) =
\sqrt{\cosh(x + 2/3) - \cos 1} / \sqrt{\cosh(x - 2/3) - \cos\varepsilon}$
(Equation `\label{eq:lastg}`). -/
noncomputable def aperiodicComplexBench4 (ε x : ℝ) : ℝ :=
  Real.sqrt (Real.cosh (x + 2 / 3) - Real.cos 1) /
    Real.sqrt (Real.cosh (x - 2 / 3) - Real.cos ε)

/-- Definitional unfolding of `aperiodicComplexBench4`. -/
theorem aperiodicComplexBench4_def (ε x : ℝ) :
    aperiodicComplexBench4 ε x =
      Real.sqrt (Real.cosh (x + 2 / 3) - Real.cos 1) /
        Real.sqrt (Real.cosh (x - 2 / 3) - Real.cos ε) := by
  rfl

/-- For $\varepsilon \in (0, \pi)$ and every $x \in \mathbb{R}$,
$\cosh(x - 2/3) - \cos\varepsilon > 0$. -/
theorem cosh_sub_two_thirds_sub_cos_eps_pos {ε : ℝ} (hε₀ : 0 < ε) (hεπ : ε < Real.pi) (x : ℝ) :
    0 < Real.cosh (x - 2 / 3) - Real.cos ε := by
  have hcosh : 1 ≤ Real.cosh (x - 2 / 3) := Real.one_le_cosh _
  have hcos_le : Real.cos ε ≤ 1 := Real.cos_le_one ε
  have hcos_ne : Real.cos ε ≠ 1 := by
    intro h1
    have hsc := Real.sin_sq_add_cos_sq ε
    rw [h1, one_pow] at hsc
    have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε₀ hεπ
    nlinarith
  linarith [lt_of_le_of_ne hcos_le hcos_ne]

/-- Branch-point vanishing identities $\cosh((2/3 \pm \varepsilon i) - 2/3) - \cos\varepsilon = 0$
and $\cosh((-2/3 \pm i) + 2/3) - \cos 1 = 0$ for the benchmark integrands $g_1, \dots, g_4$. -/
theorem cosh_sub_two_thirds_sub_cos_eps_eq_zero (ε : ℝ) :
    Complex.cosh (((2 / 3 : ℂ) + (ε : ℂ) * Complex.I) - 2 / 3) - Complex.cos (ε : ℂ) = 0 ∧
      Complex.cosh (((2 / 3 : ℂ) - (ε : ℂ) * Complex.I) - 2 / 3) - Complex.cos (ε : ℂ) = 0 ∧
      Complex.cosh (((-2 / 3 : ℂ) + Complex.I) + 2 / 3) - Complex.cos 1 = 0 ∧
      Complex.cosh (((-2 / 3 : ℂ) - Complex.I) + 2 / 3) - Complex.cos 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left, Complex.cosh_mul_I, sub_self]
  · rw [sub_sub_cancel_left, Complex.cosh_neg, Complex.cosh_mul_I, sub_self]
  · have h : ((-2 / 3 : ℂ) + Complex.I) + 2 / 3 = 1 * Complex.I := by ring
    rw [h, Complex.cosh_mul_I, sub_self]
  · have h : ((-2 / 3 : ℂ) - Complex.I) + 2 / 3 = -(1 * Complex.I) := by ring
    rw [h, Complex.cosh_neg, Complex.cosh_mul_I, sub_self]

end Papers.arxiv_2210_09954

end
