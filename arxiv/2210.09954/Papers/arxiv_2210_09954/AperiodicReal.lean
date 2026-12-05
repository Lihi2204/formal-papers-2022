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

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2210_09954.EllipticConformal
public import Papers.arxiv_2210_09954.GaussLegendreRule

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Aperiodic Quadrature Methods for Real Exterior Singularities

Formalization in Lean with standard Lean axioms of Section 5 and Section 5.3
of William Mitchell, Abbie Natkin, Paige Robertson, Marika Sullivan, Xuechen Yu, and Chenxin Zhu,
*Decomposition and conformal mapping techniques for the quadrature of nearly singular integrals*
(`arXiv:2210.09954`).

## Main declarations

* `Papers.arxiv_2210_09954.aperiodicRealDelta`,
  `Papers.arxiv_2210_09954.aperiodicRealSubdivQuad`,
  `Papers.arxiv_2210_09954.aperiodicRealDelta_rescaled_singularity`,
  `Papers.arxiv_2210_09954.abs_integral_sub_aperiodicRealSubdivQuad_le`: Section 5.1 optimal
  real-line subdivision point $\delta = \mathrm{sgn}(A)(|A| - \sqrt{A^2 - 1})$ and
  combined Gauss–Legendre error bound.
* `Papers.arxiv_2210_09954.quadraticMap`, `Papers.arxiv_2210_09954.quadraticMapDeriv`,
  `Papers.arxiv_2210_09954.quadraticSingularity`, `Papers.arxiv_2210_09954.quadraticRho`:
  Section 5.2.1 quadratic conformal mapping, endpoint and monotonicity properties, critical
  singularity location, and enlarged Bernstein ellipse parameter.
* `Papers.arxiv_2210_09954.exponentialMap`, `Papers.arxiv_2210_09954.exponentialMapComplex`,
  `Papers.arxiv_2210_09954.exponentialMapDeriv`,
  `Papers.arxiv_2210_09954.exponentialBranchRho`: Section 5.2.2 exponential transformation,
  boundary-value ODE verification, entire singularity avoidance, and branch-cut ellipse parameter.
* `Papers.arxiv_2210_09954.ellipticRealC1`, `Papers.arxiv_2210_09954.ellipticRealC2`,
  `Papers.arxiv_2210_09954.ellipticRealM`, `Papers.arxiv_2210_09954.ellipticRealMapPaper`,
  `Papers.arxiv_2210_09954.ellipticRealMapDerivPaper`,
  `Papers.arxiv_2210_09954.ellipticRealRho`,
  `Papers.arxiv_2210_09954.erratum3_ellipticReal_neg_A_counterexample`,
  `Papers.arxiv_2210_09954.ellipticRealMapRepaired`: Section 5.2.3 Jacobi elliptic sine mapping,
  counterexample at $A = -4/3$ for $A < -1$ (Erratum 3), and signed reflection repair.
* `Papers.arxiv_2210_09954.aperiodicRealBench1`, `Papers.arxiv_2210_09954.aperiodicRealBench2`,
  `Papers.arxiv_2210_09954.aperiodicRealBench3`, `Papers.arxiv_2210_09954.aperiodicRealBench4`,
  `Papers.arxiv_2210_09954.one_add_eps_sub_eq_zero`: Section 5.3 real aperiodic benchmark
  integrands $h_1, \dots, h_4$.

## Source correspondence

`template.tex`:
* Section 5.1 (`\label{sec:arsub}`, Eq. (38), lines 402–412): `aperiodicRealDelta`,
  `aperiodicRealSubdivQuad`, `aperiodicRealDelta_mem_Ioo`,
  `aperiodicRealDelta_rescaled_singularity`, `abs_integral_sub_aperiodicRealSubdivQuad_le`.
* Section 5.2.1 (Eqs. (39)–(40), lines 421–431): `quadraticMap`, `quadraticMapDeriv`,
  `quadraticSingularity`, `quadraticRho`, `quadraticMap_neg_one`, `quadraticMap_one`,
  `hasDerivAt_quadraticMap`, `strictMonoOn_quadraticMap`, `quadraticMapDeriv_singularity`,
  `quadraticMap_singularity`, `bernsteinParam_quadraticSingularity`.
* Section 5.2.2 (Eqs. (41)–(42), lines 432–442): `exponentialMap`, `exponentialMapComplex`,
  `exponentialMapDeriv`, `exponentialBranchRho`, `exponentialMap_neg_one`, `exponentialMap_one`,
  `hasDerivAt_exponentialMap`, `exponentialMap_satisfies_bvp`,
  `exponentialMapComplex_sub_ne_zero`, `bernsteinParam_pure_imag_eq_exponentialBranchRho`.
* Section 5.2.3 (Eqs. (43)–(48), lines 443–455): `ellipticRealC1`, `ellipticRealC2`,
  `ellipticRealM`, `ellipticRealMapPaper`, `ellipticRealMapDerivPaper`, `ellipticRealRho`,
  `ellipticRealM_mem_Ioo`, `ellipticRealMapPaper_neg_one`, `ellipticRealMapPaper_one`,
  `hasDerivAt_ellipticRealMapPaper`, `erratum3_ellipticReal_neg_A_counterexample`,
  `ellipticRealMapRepaired`.
* Section 5.3 (Eqs. `\label{eq:firsth}`–`\label{eq:lasth}`, lines 524–530):
  `aperiodicRealBench1`, `aperiodicRealBench2`, `aperiodicRealBench3`, `aperiodicRealBench4`,
  `one_add_eps_sub_eq_zero`.

## Formalization Notes

* **Erratum 3** (`Section 5.2.3`, Eq. (47), line 452): Because $c_1$, $c_2$, and $m$ in
  Eqs. (43)–(45) depend only on $|A|$, the formula in Eq. (47) is even in $A$ and maps the
  critical branch point $h = 1$ to $|A| > 0$ rather than $A$ whenever $A < -1$ (for instance at
  $A = -4/3$, where it maps $h = 1$ to $4/3 \ne -4/3$). Multiplying Eq. (47) by
  $\mathrm{sgn}(A)$ and evaluating at $\mathrm{sgn}(A)\,t$ restores $x(\pm 1) = \pm 1$
  and places the critical branch point at $A$ for every $|A| > 1$.
-/

public section

namespace Papers.arxiv_2210_09954

private lemma one_lt_sq_of_one_lt_abs {A : ℝ} (hA : 1 < |A|) : 1 < A ^ 2 := by
  nlinarith [sq_abs A]

private lemma sign_mul_abs_eq (A : ℝ) : Real.sign A * |A| = A := by
  rcases lt_trichotomy A 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

private lemma sign_sq_eq_one {A : ℝ} (hA : A ≠ 0) : Real.sign A ^ 2 = 1 := by
  rcases lt_trichotomy A 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt]; norm_num
  · exact False.elim (hA rfl)
  · rw [Real.sign_of_pos hgt]; norm_num

private lemma abs_sub_sqrt_mem_Ioo {A : ℝ} (hA : 1 < |A|) :
    |A| - Real.sqrt (A ^ 2 - 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hsq1 : 1 < A ^ 2 := one_lt_sq_of_one_lt_abs hA
  have hsq : Real.sqrt (A ^ 2 - 1) ^ 2 = A ^ 2 - 1 := Real.sq_sqrt (by linarith)
  have hsqrt_nn : 0 ≤ Real.sqrt (A ^ 2 - 1) := Real.sqrt_nonneg _
  have habs_sq : |A| ^ 2 = A ^ 2 := sq_abs A
  refine ⟨by by_contra hle; push Not at hle; nlinarith, ?_⟩
  by_contra hge; push Not at hge
  have h2 : Real.sqrt (A ^ 2 - 1) ^ 2 ≤ (|A| - 1) ^ 2 :=
    pow_le_pow_left₀ hsqrt_nn (by linarith) 2
  have h3 : A ^ 2 - 1 ≤ |A| ^ 2 - 2 * |A| + 1 := by linarith [h2, hsq]
  linarith [h3, habs_sq, hA]

/-! ### 1. Section 5.1: Real-Line Singularity Subdivision -/

/-- Optimal real-line subdivision breakpoint $\delta = \mathrm{sgn}(A)(|A| - \sqrt{A^2 - 1})$
for an exterior real singularity $A$ with $|A| > 1$ (Section 5.1, Eq. (38)). -/
noncomputable def aperiodicRealDelta (A : ℝ) : ℝ :=
  Real.sign A * (|A| - Real.sqrt (A ^ 2 - 1))

/-- Definitional unfolding of `aperiodicRealDelta`. -/
theorem aperiodicRealDelta_def (A : ℝ) :
    aperiodicRealDelta A = Real.sign A * (|A| - Real.sqrt (A ^ 2 - 1)) := by
  simp only [aperiodicRealDelta]

/-- For $|A| > 1$, the subdivision breakpoint $\delta$ lies strictly inside $(-1, 1)$. -/
theorem aperiodicRealDelta_mem_Ioo {A : ℝ} (hA : 1 < |A|) :
    aperiodicRealDelta A ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hm := abs_sub_sqrt_mem_Ioo hA
  have hne : A ≠ 0 := abs_pos.mp (zero_lt_one.trans hA)
  rw [aperiodicRealDelta_def]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [Real.sign_of_neg hneg]; exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  · rw [Real.sign_of_pos hpos]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

/-- Section 5.1 rescaled singularity $(2A - \delta + 1)/(1 + \delta) = A + \sqrt{A^2 - 1}$ and
enlarged Bernstein ellipse parameter for $A > 1$ (line 412). -/
theorem aperiodicRealDelta_rescaled_singularity {A : ℝ} (hA : 1 < A) :
    let δ := aperiodicRealDelta A
    (2 * A - δ + 1) / (1 + δ) = A + Real.sqrt (A ^ 2 - 1) ∧
      bernsteinParam (((2 * A - δ + 1) / (1 + δ) : ℝ) : ℂ) =
        A + Real.sqrt (A ^ 2 - 1) + Real.sqrt ((A + Real.sqrt (A ^ 2 - 1)) ^ 2 - 1) := by
  intro δ
  have hA_abs : 1 < |A| := by rwa [abs_of_pos (zero_lt_one.trans hA)]
  have hden : 1 + δ ≠ 0 := by linarith [(aperiodicRealDelta_mem_Ioo hA_abs).1]
  have hsq : Real.sqrt (A ^ 2 - 1) ^ 2 = A ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hδ_eq : δ = A - Real.sqrt (A ^ 2 - 1) := by
    dsimp only [δ]
    rw [aperiodicRealDelta_def, Real.sign_of_pos (zero_lt_one.trans hA),
      abs_of_pos (zero_lt_one.trans hA), one_mul]
  have hleft : (2 * A - δ + 1) / (1 + δ) = A + Real.sqrt (A ^ 2 - 1) := by
    rw [div_eq_iff hden, hδ_eq]
    linear_combination hsq
  have hgt1 : 1 < A + Real.sqrt (A ^ 2 - 1) := by linarith [Real.sqrt_nonneg (A ^ 2 - 1)]
  have habs_gt1 : 1 < |A + Real.sqrt (A ^ 2 - 1)| := by
    rwa [abs_of_pos (zero_lt_one.trans hgt1)]
  refine ⟨hleft, ?_⟩
  rw [hleft, bernsteinParam_ofReal habs_gt1, abs_of_pos (zero_lt_one.trans hgt1)]

/-- Real-line subdivision quadrature approximation splitting $[-1, 1]$ at
$\delta = \text{aperiodicRealDelta } A$ and applying $n_1$- and $n_2$-point Gauss–Legendre
quadrature on $[-1, \delta]$ and $[\delta, 1]$ (Section 5.1, Eq. (24) with Eq. (38)). -/
noncomputable def aperiodicRealSubdivQuad (f : ℝ → ℝ) (A : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  ((aperiodicRealDelta A + 1) / 2) *
    gaussLegendreQuadReal (fun t ↦ f ((aperiodicRealDelta A - 1) / 2 +
      ((aperiodicRealDelta A + 1) / 2) * t)) n₁ +
  ((1 - aperiodicRealDelta A) / 2) *
    gaussLegendreQuadReal (fun w ↦ f ((1 + aperiodicRealDelta A) / 2 +
      ((1 - aperiodicRealDelta A) / 2) * w)) n₂

/-- Definitional unfolding of `aperiodicRealSubdivQuad`. -/
theorem aperiodicRealSubdivQuad_def (f : ℝ → ℝ) (A : ℝ) (n₁ n₂ : ℕ) :
    aperiodicRealSubdivQuad f A n₁ n₂ =
      ((aperiodicRealDelta A + 1) / 2) *
        gaussLegendreQuadReal (fun t ↦ f ((aperiodicRealDelta A - 1) / 2 +
          ((aperiodicRealDelta A + 1) / 2) * t)) n₁ +
      ((1 - aperiodicRealDelta A) / 2) *
        gaussLegendreQuadReal (fun w ↦ f ((1 + aperiodicRealDelta A) / 2 +
          ((1 - aperiodicRealDelta A) / 2) * w)) n₂ := by
  simp only [aperiodicRealSubdivQuad]

private lemma integral_eq_subdiv_of_mem_Ioo {f : ℝ → ℝ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1)
    (hf : IntervalIntegrable f MeasureTheory.volume (-1) 1) :
    ∫ x in (-1 : ℝ)..1, f x =
      ((δ + 1) / 2) * (∫ t in (-1 : ℝ)..1, f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) +
        ((1 - δ) / 2) * (∫ w in (-1 : ℝ)..1, f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) := by
  have hc1 : (δ + 1) / 2 ≠ 0 := by linarith [hδ.1]
  have hc2 : (1 - δ) / 2 ≠ 0 := by linarith [hδ.2]
  have h1 : ((δ + 1) / 2) * (∫ t in (-1 : ℝ)..1, f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) =
      ∫ x in (-1 : ℝ)..δ, f x := by
    have hsub := intervalIntegral.integral_comp_mul_add f hc1 ((δ - 1) / 2) (a := -1) (b := 1)
    have hfn : (fun t : ℝ ↦ f (((δ + 1) / 2) * t + (δ - 1) / 2)) =
        (fun t : ℝ ↦ f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) := by ext t; ring_nf
    rw [hfn, show ((δ + 1) / 2) * (-1 : ℝ) + (δ - 1) / 2 = -1 by ring,
      show ((δ + 1) / 2) * (1 : ℝ) + (δ - 1) / 2 = δ by ring, smul_eq_mul] at hsub
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hc1, one_mul]
  have h2 : ((1 - δ) / 2) * (∫ w in (-1 : ℝ)..1, f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) =
      ∫ x in δ..1, f x := by
    have hsub := intervalIntegral.integral_comp_mul_add f hc2 ((1 + δ) / 2) (a := -1) (b := 1)
    have hfn : (fun w : ℝ ↦ f (((1 - δ) / 2) * w + (1 + δ) / 2)) =
        (fun w : ℝ ↦ f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) := by ext w; ring_nf
    rw [hfn, show ((1 - δ) / 2) * (-1 : ℝ) + (1 + δ) / 2 = δ by ring,
      show ((1 - δ) / 2) * (1 : ℝ) + (1 + δ) / 2 = 1 by ring, smul_eq_mul] at hsub
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hc2, one_mul]
  have hu : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := Set.uIcc_of_le (by norm_num)
  have hu1 : Set.uIcc (-1 : ℝ) δ = Set.Icc (-1 : ℝ) δ := Set.uIcc_of_le hδ.1.le
  have hu2 : Set.uIcc δ 1 = Set.Icc δ 1 := Set.uIcc_of_le hδ.2.le
  rw [h1, h2]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (by rw [hu, hu1]; exact Set.Icc_subset_Icc_right hδ.2.le))
    (hf.mono_set (by rw [hu, hu2]; exact Set.Icc_subset_Icc_left hδ.1.le))).symm

private lemma abs_real_integral_sub_gaussLegendreQuadReal_le {g : ℝ → ℝ} {G : ℂ → ℂ}
    {ρ M : ℝ} (hρ : 1 < ρ) (hG_real : ∀ x : ℝ, G x = (g x : ℂ))
    (hG : DifferentiableOn ℂ G (Complex.bernsteinEllipse ρ))
    (hM : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖G z‖ < M) {n : ℕ} (hn : 1 ≤ n) :
    |(∫ x in (-1 : ℝ)..1, g x) - gaussLegendreQuadReal g n| ≤
      gaussLegendreConst ρ * M / ρ ^ (2 * n) := by
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := by
    have h1 : ContinuousOn (fun x : ℝ ↦ (G (x : ℂ)).re) (Set.Icc (-1 : ℝ) 1) :=
      Complex.continuous_re.comp_continuousOn
        (hG.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx ↦
          Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨x, hx, rfl⟩)
    exact h1.congr fun x _ ↦ by dsimp only; rw [hG_real x, Complex.ofReal_re]
  have hg_int : IntervalIntegrable g MeasureTheory.volume (-1) 1 :=
    hg_cont.intervalIntegrable_of_Icc (by norm_num)
  have hint : (∫ x in (-1 : ℝ)..1, G x) = ((∫ x in (-1 : ℝ)..1, g x : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr fun x _ ↦ hG_real x]
    simpa using Complex.ofRealCLM.intervalIntegral_comp_comm hg_int
  have hquad : gaussLegendreQuad G n = ((gaussLegendreQuadReal g n : ℝ) : ℂ) := by
    rw [gaussLegendreQuad_def, gaussLegendreQuadReal_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hG_real, Complex.ofReal_mul]
  have hnorm := norm_integral_sub_gaussLegendreQuad_le hρ hG hM hn
  rw [hint, hquad, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact hnorm

/-- Combined Gauss–Legendre error bound for real-line subdivision at
$\delta = \text{aperiodicRealDelta } A$ when both affine-rescaled integrands extend holomorphically
and boundedly to `Complex.bernsteinEllipse ρ`. -/
theorem abs_integral_sub_aperiodicRealSubdivQuad_le {f : ℝ → ℝ} {F₁ F₂ : ℂ → ℂ}
    {A ρ M₁ M₂ : ℝ} (hA : 1 < |A|) (hρ : 1 < ρ)
    (hf_int : IntervalIntegrable f MeasureTheory.volume (-1) 1)
    (hF₁_real : ∀ t : ℝ,
      F₁ t = (f ((aperiodicRealDelta A - 1) / 2 + ((aperiodicRealDelta A + 1) / 2) * t) : ℂ))
    (hF₂_real : ∀ w : ℝ,
      F₂ w = (f ((1 + aperiodicRealDelta A) / 2 + ((1 - aperiodicRealDelta A) / 2) * w) : ℂ))
    (hF₁ : DifferentiableOn ℂ F₁ (Complex.bernsteinEllipse ρ))
    (hF₂ : DifferentiableOn ℂ F₂ (Complex.bernsteinEllipse ρ))
    (hM₁ : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F₁ z‖ < M₁)
    (hM₂ : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F₂ z‖ < M₂)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    |(∫ x in (-1 : ℝ)..1, f x) - aperiodicRealSubdivQuad f A n₁ n₂| ≤
      ((aperiodicRealDelta A + 1) / 2) * (gaussLegendreConst ρ * M₁ / ρ ^ (2 * n₁)) +
        ((1 - aperiodicRealDelta A) / 2) * (gaussLegendreConst ρ * M₂ / ρ ^ (2 * n₂)) := by
  set δ := aperiodicRealDelta A
  have hδ : δ ∈ Set.Ioo (-1 : ℝ) 1 := aperiodicRealDelta_mem_Ioo hA
  have hc1_pos : 0 < (δ + 1) / 2 := by linarith [hδ.1]
  have hc2_pos : 0 < (1 - δ) / 2 := by linarith [hδ.2]
  have hb1 := abs_real_integral_sub_gaussLegendreQuadReal_le hρ hF₁_real hF₁ hM₁ hn₁
  have hb2 := abs_real_integral_sub_gaussLegendreQuadReal_le hρ hF₂_real hF₂ hM₂ hn₂
  rw [integral_eq_subdiv_of_mem_Ioo hδ hf_int, aperiodicRealSubdivQuad_def]
  calc |((δ + 1) / 2) * (∫ t in (-1 : ℝ)..1, f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) +
          ((1 - δ) / 2) * (∫ w in (-1 : ℝ)..1, f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) -
        (((δ + 1) / 2) * gaussLegendreQuadReal (fun t ↦ f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) n₁ +
          ((1 - δ) / 2) * gaussLegendreQuadReal (fun w ↦ f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) n₂)|
      = |((δ + 1) / 2) * ((∫ t in (-1 : ℝ)..1, f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) -
            gaussLegendreQuadReal (fun t ↦ f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) n₁) +
          ((1 - δ) / 2) * ((∫ w in (-1 : ℝ)..1, f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) -
            gaussLegendreQuadReal (fun w ↦ f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) n₂)| := by
          congr 1; ring
    _ ≤ ((δ + 1) / 2) * |(∫ t in (-1 : ℝ)..1, f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) -
            gaussLegendreQuadReal (fun t ↦ f ((δ - 1) / 2 + ((δ + 1) / 2) * t)) n₁| +
          ((1 - δ) / 2) * |(∫ w in (-1 : ℝ)..1, f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) -
            gaussLegendreQuadReal (fun w ↦ f ((1 + δ) / 2 + ((1 - δ) / 2) * w)) n₂| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_pos hc1_pos, abs_of_pos hc2_pos]
    _ ≤ ((δ + 1) / 2) * (gaussLegendreConst ρ * M₁ / ρ ^ (2 * n₁)) +
          ((1 - δ) / 2) * (gaussLegendreConst ρ * M₂ / ρ ^ (2 * n₂)) :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 hc1_pos.le)
            (mul_le_mul_of_nonneg_left hb2 hc2_pos.le)

/-! ### 2. Section 5.2.1: Quadratic Transformation -/

/-- Quadratic transformation $x(t) = -\frac{1}{2}\mathrm{sgn}(A)(|A| - \sqrt{A^2 - 1})
(t^2 - 1) + t$ for an exterior real singularity $A$ with $|A| > 1$ (Section 5.2.1, Eq. (39)). -/
noncomputable def quadraticMap (A t : ℝ) : ℝ :=
  (-1 / 2 : ℝ) * Real.sign A * (|A| - Real.sqrt (A ^ 2 - 1)) * (t ^ 2 - 1) + t

/-- Definitional unfolding of `quadraticMap`. -/
theorem quadraticMap_def (A t : ℝ) :
    quadraticMap A t =
      (-1 / 2 : ℝ) * Real.sign A * (|A| - Real.sqrt (A ^ 2 - 1)) * (t ^ 2 - 1) + t := by
  simp only [quadraticMap]

/-- Derivative $x'(t) = -\mathrm{sgn}(A)(|A| - \sqrt{A^2 - 1})t + 1$ of `quadraticMap`. -/
noncomputable def quadraticMapDeriv (A t : ℝ) : ℝ :=
  -Real.sign A * (|A| - Real.sqrt (A ^ 2 - 1)) * t + 1

/-- Definitional unfolding of `quadraticMapDeriv`. -/
theorem quadraticMapDeriv_def (A t : ℝ) :
    quadraticMapDeriv A t = -Real.sign A * (|A| - Real.sqrt (A ^ 2 - 1)) * t + 1 := by
  simp only [quadraticMapDeriv]

/-- Critical preimage $t^* = \mathrm{sgn}(A)(|A| + \sqrt{A^2 - 1})$ satisfying
$x(t^*) = A$ and $x'(t^*) = 0$. -/
noncomputable def quadraticSingularity (A : ℝ) : ℝ :=
  Real.sign A * (|A| + Real.sqrt (A ^ 2 - 1))

/-- Definitional unfolding of `quadraticSingularity`. -/
theorem quadraticSingularity_def (A : ℝ) :
    quadraticSingularity A = Real.sign A * (|A| + Real.sqrt (A ^ 2 - 1)) := by
  simp only [quadraticSingularity]

/-- Enlarged Bernstein ellipse parameter
$\rho = |A| + \sqrt{A^2 - 1} + \sqrt{(|A| + \sqrt{A^2 - 1})^2 - 1}$ for `quadraticMap`
(Section 5.2.1, Eq. (40)). -/
noncomputable def quadraticRho (A : ℝ) : ℝ :=
  |A| + Real.sqrt (A ^ 2 - 1) + Real.sqrt ((|A| + Real.sqrt (A ^ 2 - 1)) ^ 2 - 1)

/-- Definitional unfolding of `quadraticRho`. -/
theorem quadraticRho_def (A : ℝ) :
    quadraticRho A =
      |A| + Real.sqrt (A ^ 2 - 1) + Real.sqrt ((|A| + Real.sqrt (A ^ 2 - 1)) ^ 2 - 1) := by
  simp only [quadraticRho]

/-- Left endpoint condition $x(-1) = -1$ for `quadraticMap`. -/
@[simp]
theorem quadraticMap_neg_one (A : ℝ) : quadraticMap A (-1) = -1 := by
  rw [quadraticMap_def]; norm_num

/-- Right endpoint condition $x(1) = 1$ for `quadraticMap`. -/
@[simp]
theorem quadraticMap_one (A : ℝ) : quadraticMap A 1 = 1 := by
  rw [quadraticMap_def]; norm_num

/-- Derivative of `quadraticMap A` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_quadraticMap (A t : ℝ) :
    HasDerivAt (quadraticMap A) (quadraticMapDeriv A t) t := by
  have hfun : quadraticMap A = fun x : ℝ ↦
      (-1 / 2 : ℝ) * Real.sign A * (|A| - Real.sqrt (A ^ 2 - 1)) * (x ^ 2 - 1) + x :=
    funext (quadraticMap_def A)
  have hd : HasDerivAt (fun x : ℝ ↦
      (-1 / 2 : ℝ) * Real.sign A * (|A| - Real.sqrt (A ^ 2 - 1)) * (x ^ 2 - 1) + x)
      (((-1 / 2 : ℝ) * Real.sign A * (|A| - Real.sqrt (A ^ 2 - 1))) *
        ((2 : ℕ) * t ^ (2 - 1)) + 1) t :=
    (((hasDerivAt_pow 2 t).sub_const 1).const_mul _).add (hasDerivAt_id t)
  rw [hfun, quadraticMapDeriv_def]
  convert hd using 1
  ring

/-- For $|A| > 1$, `quadraticMapDeriv A t` is strictly positive on $[-1, 1]$. -/
theorem quadraticMapDeriv_pos_on_Icc {A t : ℝ} (hA : 1 < |A|) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 < quadraticMapDeriv A t := by
  have hm := abs_sub_sqrt_mem_Ioo hA
  have habs_t : |t| ≤ 1 := abs_le.mpr ht
  have habs_sign : |Real.sign A| ≤ 1 := by
    rcases lt_trichotomy A 0 with hlt | rfl | hgt
    · rw [Real.sign_of_neg hlt]; norm_num
    · simp
    · rw [Real.sign_of_pos hgt]; norm_num
  have hprod : |Real.sign A * (|A| - Real.sqrt (A ^ 2 - 1)) * t| < 1 := by
    rw [abs_mul, abs_mul, abs_of_pos hm.1]
    have h1 : |Real.sign A| * (|A| - Real.sqrt (A ^ 2 - 1)) ≤
        1 * (|A| - Real.sqrt (A ^ 2 - 1)) :=
      mul_le_mul_of_nonneg_right habs_sign hm.1.le
    have h2 : |Real.sign A| * (|A| - Real.sqrt (A ^ 2 - 1)) * |t| ≤
        |Real.sign A| * (|A| - Real.sqrt (A ^ 2 - 1)) * 1 :=
      mul_le_mul_of_nonneg_left habs_t (mul_nonneg (abs_nonneg _) hm.1.le)
    linarith [hm.2]
  rw [quadraticMapDeriv_def]
  linarith [(abs_lt.mp hprod).2]

/-- For $|A| > 1$, `quadraticMap A` is strictly increasing on $[-1, 1]$. -/
theorem strictMonoOn_quadraticMap {A : ℝ} (hA : 1 < |A|) :
    StrictMonoOn (quadraticMap A) (Set.Icc (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1) ?_ fun t ht ↦ ?_
  · rw [show quadraticMap A = fun x : ℝ ↦
        (-1 / 2 : ℝ) * Real.sign A * (|A| - Real.sqrt (A ^ 2 - 1)) * (x ^ 2 - 1) + x from
      funext (quadraticMap_def A)]
    fun_prop
  · rw [interior_Icc] at ht
    rw [(hasDerivAt_quadraticMap A t).deriv]
    exact quadraticMapDeriv_pos_on_Icc hA (Set.Ioo_subset_Icc_self ht)

/-- Critical-point condition $x'(t^*) = 0$ at $t^* = \text{quadraticSingularity } A$ for
$|A| > 1$. -/
theorem quadraticMapDeriv_singularity {A : ℝ} (hA : 1 < |A|) :
    quadraticMapDeriv A (quadraticSingularity A) = 0 := by
  have hne : A ≠ 0 := abs_pos.mp (zero_lt_one.trans hA)
  have hs2 : Real.sign A ^ 2 = 1 := sign_sq_eq_one hne
  have hsq : Real.sqrt (A ^ 2 - 1) ^ 2 = A ^ 2 - 1 :=
    Real.sq_sqrt (by linarith [one_lt_sq_of_one_lt_abs hA])
  have ha2 : |A| ^ 2 = A ^ 2 := sq_abs A
  rw [quadraticMapDeriv_def, quadraticSingularity_def]
  set s := Real.sign A
  set r := Real.sqrt (A ^ 2 - 1)
  calc -s * (|A| - r) * (s * (|A| + r)) + 1
      = -s ^ 2 * (|A| ^ 2 - r ^ 2) + 1 := by ring
    _ = -1 * (A ^ 2 - (A ^ 2 - 1)) + 1 := by rw [hs2, ha2, hsq]
    _ = 0 := by ring

/-- Singularity mapping condition $x(t^*) = A$ at $t^* = \text{quadraticSingularity } A$ for
$|A| > 1$. -/
theorem quadraticMap_singularity {A : ℝ} (hA : 1 < |A|) :
    quadraticMap A (quadraticSingularity A) = A := by
  have hne : A ≠ 0 := abs_pos.mp (zero_lt_one.trans hA)
  have hs2 : Real.sign A ^ 2 = 1 := sign_sq_eq_one hne
  have hsq : Real.sqrt (A ^ 2 - 1) ^ 2 = A ^ 2 - 1 :=
    Real.sq_sqrt (by linarith [one_lt_sq_of_one_lt_abs hA])
  have ha2 : |A| ^ 2 = A ^ 2 := sq_abs A
  have habs : Real.sign A * |A| = A := sign_mul_abs_eq A
  rw [quadraticMap_def, quadraticSingularity_def]
  set s := Real.sign A
  set r := Real.sqrt (A ^ 2 - 1)
  have htsq : (s * (|A| + r)) ^ 2 - 1 = 2 * r * (|A| + r) := by
    calc (s * (|A| + r)) ^ 2 - 1
        = s ^ 2 * (|A| ^ 2 + 2 * |A| * r + r ^ 2) - 1 := by ring
      _ = 1 * (A ^ 2 + 2 * |A| * r + (A ^ 2 - 1)) - 1 := by rw [hs2, ha2, hsq]
      _ = 2 * (r ^ 2 + |A| * r) := by linarith [hsq]
      _ = 2 * r * (|A| + r) := by ring
  calc (-1 / 2 : ℝ) * s * (|A| - r) * ((s * (|A| + r)) ^ 2 - 1) + s * (|A| + r)
      = (-1 / 2 : ℝ) * s * (|A| - r) * (2 * r * (|A| + r)) + s * (|A| + r) := by rw [htsq]
    _ = -s * r * (|A| ^ 2 - r ^ 2) + s * |A| + s * r := by ring
    _ = -s * r * (A ^ 2 - (A ^ 2 - 1)) + A + s * r := by rw [ha2, hsq, habs]
    _ = A := by ring

/-- The Bernstein ellipse parameter of `quadraticSingularity A` equals `quadraticRho A` and
strictly exceeds $1$ for $|A| > 1$. -/
theorem bernsteinParam_quadraticSingularity {A : ℝ} (hA : 1 < |A|) :
    bernsteinParam (quadraticSingularity A : ℂ) = quadraticRho A ∧ 1 < quadraticRho A := by
  have hne : A ≠ 0 := abs_pos.mp (zero_lt_one.trans hA)
  have habs_sign : |Real.sign A| = 1 := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · rw [Real.sign_of_pos hpos]; norm_num
  have hpos : 0 < |A| + Real.sqrt (A ^ 2 - 1) := by linarith [Real.sqrt_nonneg (A ^ 2 - 1)]
  have habs_ts : |quadraticSingularity A| = |A| + Real.sqrt (A ^ 2 - 1) := by
    rw [quadraticSingularity_def, abs_mul, habs_sign, one_mul, abs_of_pos hpos]
  have htsq : quadraticSingularity A ^ 2 = (|A| + Real.sqrt (A ^ 2 - 1)) ^ 2 := by
    rw [quadraticSingularity_def, mul_pow, sign_sq_eq_one hne, one_mul]
  have hgt1 : 1 < |quadraticSingularity A| := by
    rw [habs_ts]; linarith [Real.sqrt_nonneg (A ^ 2 - 1)]
  refine ⟨?_, ?_⟩
  · rw [bernsteinParam_ofReal hgt1, habs_ts, htsq, quadraticRho_def]
  · rw [quadraticRho_def]; linarith [Real.sqrt_nonneg ((|A| + Real.sqrt (A ^ 2 - 1)) ^ 2 - 1)]

/-! ### 3. Section 5.2.2: Exponential Transformation -/

/-- Exponential transformation $x(t) = A + (1 - A)\exp\bigl(\frac{1 - t}{2}\log\frac{A + 1}{A - 1}
\bigr)$ for an exterior real singularity $A$ with $|A| > 1$ (Section 5.2.2, Eq. (42)). -/
noncomputable def exponentialMap (A t : ℝ) : ℝ :=
  A + (1 - A) * Real.exp (((1 - t) / 2) * Real.log ((A + 1) / (A - 1)))

/-- Definitional unfolding of `exponentialMap`. -/
theorem exponentialMap_def (A t : ℝ) :
    exponentialMap A t =
      A + (1 - A) * Real.exp (((1 - t) / 2) * Real.log ((A + 1) / (A - 1))) := by
  simp only [exponentialMap]

/-- Complex-analytic extension of `exponentialMap A` to $t \in \mathbb{C}$. -/
noncomputable def exponentialMapComplex (A : ℝ) (t : ℂ) : ℂ :=
  (A : ℂ) + ((1 - A : ℝ) : ℂ) *
    Complex.exp (((1 - t) / 2) * (Real.log ((A + 1) / (A - 1)) : ℂ))

/-- Definitional unfolding of `exponentialMapComplex`. -/
theorem exponentialMapComplex_def (A : ℝ) (t : ℂ) :
    exponentialMapComplex A t =
      (A : ℂ) + ((1 - A : ℝ) : ℂ) *
        Complex.exp (((1 - t) / 2) * (Real.log ((A + 1) / (A - 1)) : ℂ)) := by
  simp only [exponentialMapComplex]

/-- Derivative $x'(t) = \frac{A - 1}{2}\log\bigl(\frac{A + 1}{A - 1}\bigr)
\exp\bigl(\frac{1 - t}{2}\log\frac{A + 1}{A - 1}\bigr)$ of `exponentialMap`. -/
noncomputable def exponentialMapDeriv (A t : ℝ) : ℝ :=
  ((A - 1) / 2) * Real.log ((A + 1) / (A - 1)) *
    Real.exp (((1 - t) / 2) * Real.log ((A + 1) / (A - 1)))

/-- Definitional unfolding of `exponentialMapDeriv`. -/
theorem exponentialMapDeriv_def (A t : ℝ) :
    exponentialMapDeriv A t =
      ((A - 1) / 2) * Real.log ((A + 1) / (A - 1)) *
        Real.exp (((1 - t) / 2) * Real.log ((A + 1) / (A - 1))) := by
  simp only [exponentialMapDeriv]

/-- Enlarged Bernstein ellipse parameter $\rho = s + \sqrt{1 + s^2}$ with
$s = 2\pi / |\log((A + 1)/(A - 1))|$ when $f$ has a branch cut from $A$ to $\infty$
(Section 5.2.2, line 442). -/
noncomputable def exponentialBranchRho (A : ℝ) : ℝ :=
  2 * Real.pi / |Real.log ((A + 1) / (A - 1))| +
    Real.sqrt (1 + (2 * Real.pi / |Real.log ((A + 1) / (A - 1))|) ^ 2)

/-- Definitional unfolding of `exponentialBranchRho`. -/
theorem exponentialBranchRho_def (A : ℝ) :
    exponentialBranchRho A =
      2 * Real.pi / |Real.log ((A + 1) / (A - 1))| +
        Real.sqrt (1 + (2 * Real.pi / |Real.log ((A + 1) / (A - 1))|) ^ 2) := by
  simp only [exponentialBranchRho]

private lemma ratio_pos_of_one_lt_abs {A : ℝ} (hA : 1 < |A|) : 0 < (A + 1) / (A - 1) := by
  rcases lt_abs.mp hA with hgt | hlt
  · exact div_pos (by linarith) (by linarith)
  · exact div_pos_of_neg_of_neg (by linarith) (by linarith)

/-- Along $\mathbb{R}$, `exponentialMapComplex A` restricts to `exponentialMap A`. -/
theorem exponentialMapComplex_ofReal (A t : ℝ) :
    exponentialMapComplex A (t : ℂ) = (exponentialMap A t : ℂ) := by
  rw [exponentialMapComplex_def, exponentialMap_def]
  push_cast
  congr 2

/-- Left endpoint condition $x(-1) = -1$ for `exponentialMap` when $|A| > 1$. -/
theorem exponentialMap_neg_one {A : ℝ} (hA : 1 < |A|) : exponentialMap A (-1) = -1 := by
  have hpos := ratio_pos_of_one_lt_abs hA
  have hsub : A - 1 ≠ 0 := by rcases lt_abs.mp hA with hgt | hlt <;> linarith
  rw [exponentialMap_def,
    show ((1 - (-1 : ℝ)) / 2) * Real.log ((A + 1) / (A - 1)) = Real.log ((A + 1) / (A - 1)) by ring,
    Real.exp_log hpos]
  field_simp [hsub]
  ring

/-- Right endpoint condition $x(1) = 1$ for `exponentialMap`. -/
@[simp]
theorem exponentialMap_one (A : ℝ) : exponentialMap A 1 = 1 := by
  rw [exponentialMap_def]; norm_num

/-- Derivative of `exponentialMap A` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_exponentialMap (A t : ℝ) :
    HasDerivAt (exponentialMap A) (exponentialMapDeriv A t) t := by
  set L := Real.log ((A + 1) / (A - 1))
  have hfun : exponentialMap A = fun x : ℝ ↦ A + (1 - A) * Real.exp (((1 - x) / 2) * L) :=
    funext (exponentialMap_def A)
  have hlin : HasDerivAt (fun x : ℝ ↦ ((1 - x) / 2) * L) (((0 - 1) / 2) * L) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const 2).mul_const L
  have hfull : HasDerivAt (fun x : ℝ ↦ A + (1 - A) * Real.exp (((1 - x) / 2) * L))
      ((1 - A) * (Real.exp (((1 - t) / 2) * L) * (((0 - 1) / 2) * L))) t :=
    (((Real.hasDerivAt_exp _).comp t hlin).const_mul (1 - A)).const_add A
  rw [hfun, exponentialMapDeriv_def]
  convert hfull using 1
  dsimp only [L]; ring

/-- Boundary-value ODE $x'(t) = \frac{1}{2}\bigl|\log\frac{A + 1}{A - 1}\bigr| |x(t) - A|$
satisfied by `exponentialMap` for $|A| > 1$ (Section 5.2.2, Eq. (41)). -/
theorem exponentialMap_satisfies_bvp {A : ℝ} (hA : 1 < |A|) (t : ℝ) :
    exponentialMapDeriv A t =
      ((1 / 2 : ℝ) * |Real.log ((A + 1) / (A - 1))|) * |exponentialMap A t - A| := by
  have hexp_pos : 0 < Real.exp (((1 - t) / 2) * Real.log ((A + 1) / (A - 1))) := Real.exp_pos _
  have habs_sub : |exponentialMap A t - A| =
      |A - 1| * Real.exp (((1 - t) / 2) * Real.log ((A + 1) / (A - 1))) := by
    rw [exponentialMap_def, show A + (1 - A) * Real.exp (((1 - t) / 2) *
      Real.log ((A + 1) / (A - 1))) - A =
      -(A - 1) * Real.exp (((1 - t) / 2) * Real.log ((A + 1) / (A - 1))) by ring,
      abs_mul, abs_neg, abs_of_pos hexp_pos]
  rw [exponentialMapDeriv_def, habs_sub]
  rcases lt_abs.mp hA with hgt | hlt
  · have hlog_pos : 0 < Real.log ((A + 1) / (A - 1)) :=
      Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
    rw [abs_of_pos hlog_pos, abs_of_pos (by linarith : 0 < A - 1)]; ring
  · have hlog_neg : Real.log ((A + 1) / (A - 1)) < 0 :=
      Real.log_neg (ratio_pos_of_one_lt_abs hA) (by rw [div_lt_one_of_neg (by linarith)]; linarith)
    rw [abs_of_neg hlog_neg, abs_of_neg (by linarith : A - 1 < 0)]; ring

/-- For $|A| > 1$, `exponentialMapComplex A t` never hits the singularity $A \in \mathbb{C}$. -/
theorem exponentialMapComplex_sub_ne_zero {A : ℝ} (hA : 1 < |A|) (t : ℂ) :
    exponentialMapComplex A t - (A : ℂ) ≠ 0 := by
  have h1A : ((1 - A : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by rcases lt_abs.mp hA with hgt | hlt <;> linarith : 1 - A ≠ 0)
  rw [exponentialMapComplex_def, add_sub_cancel_left]
  exact mul_ne_zero h1A (Complex.exp_ne_zero _)

/-- The Bernstein ellipse parameter at the branch-cut singularity
$t^* = i \cdot 2\pi / |\log((A + 1)/(A - 1))|$ equals `exponentialBranchRho A` and exceeds $1$. -/
theorem bernsteinParam_pure_imag_eq_exponentialBranchRho {A : ℝ} (hA : 1 < |A|) :
    bernsteinParam (Complex.I * ((2 * Real.pi / |Real.log ((A + 1) / (A - 1))| : ℝ) : ℂ)) =
      exponentialBranchRho A ∧ 1 < exponentialBranchRho A := by
  have hne1 : (A + 1) / (A - 1) ≠ 1 := by
    intro heq
    have hsub : A - 1 ≠ 0 := by rcases lt_abs.mp hA with hgt | hlt <;> linarith
    rw [div_eq_one_iff_eq hsub] at heq; linarith
  have hlog : 0 < |Real.log ((A + 1) / (A - 1))| :=
    abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one (ratio_pos_of_one_lt_abs hA) hne1)
  have hs_pos : 0 < 2 * Real.pi / |Real.log ((A + 1) / (A - 1))| := by
    have hpi := Real.pi_pos; positivity
  refine ⟨?_, ?_⟩
  · rw [mul_comm Complex.I, bernsteinParam_mul_I hs_pos, exponentialBranchRho_def]
    ring_nf
  · rw [exponentialBranchRho_def]
    have h1 : 1 < 1 + (2 * Real.pi / |Real.log ((A + 1) / (A - 1))|) ^ 2 := by
      linarith [sq_pos_of_pos hs_pos]
    have hsqrt : 1 < Real.sqrt (1 + (2 * Real.pi / |Real.log ((A + 1) / (A - 1))|) ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + (2 * Real.pi / |Real.log ((A + 1) / (A - 1))|) ^ 2) :=
          Real.sqrt_lt_sqrt zero_le_one h1
    linarith

/-! ### 4. Section 5.2.3: Elliptic Sine Map and Erratum 3 -/

/-- Auxiliary polynomial $c_1(A) = 17 - 80 A^2 + 64 A^4$ (Section 5.2.3, Eq. (43)). -/
noncomputable def ellipticRealC1 (A : ℝ) : ℝ :=
  17 - 80 * A ^ 2 + 64 * A ^ 4

/-- Definitional unfolding of `ellipticRealC1`. -/
theorem ellipticRealC1_def (A : ℝ) :
    ellipticRealC1 A = 17 - 80 * A ^ 2 + 64 * A ^ 4 := by
  simp only [ellipticRealC1]

/-- Auxiliary radical expression $c_2(A) = (4 A^2 - 3)|A|\sqrt{A^2 - 1}$
(Section 5.2.3, Eq. (44)). -/
noncomputable def ellipticRealC2 (A : ℝ) : ℝ :=
  (4 * A ^ 2 - 3) * |A| * Real.sqrt (A ^ 2 - 1)

/-- Definitional unfolding of `ellipticRealC2`. -/
theorem ellipticRealC2_def (A : ℝ) :
    ellipticRealC2 A = (4 * A ^ 2 - 3) * |A| * Real.sqrt (A ^ 2 - 1) := by
  simp only [ellipticRealC2]

/-- Elliptic parameter $m(A) = c_1 + 16 c_2 - 4\sqrt{2}\sqrt{(A^2 - 1)(8 + c_1(4A^2 - 1)) +
c_1 c_2}$ for the real-singularity elliptic sine map (Section 5.2.3, Eq. (45)). -/
noncomputable def ellipticRealM (A : ℝ) : ℝ :=
  ellipticRealC1 A + 16 * ellipticRealC2 A -
    4 * Real.sqrt 2 *
      Real.sqrt ((A ^ 2 - 1) * (8 + ellipticRealC1 A * (4 * A ^ 2 - 1)) +
        ellipticRealC1 A * ellipticRealC2 A)

/-- Definitional unfolding of `ellipticRealM`. -/
theorem ellipticRealM_def (A : ℝ) :
    ellipticRealM A =
      ellipticRealC1 A + 16 * ellipticRealC2 A -
        4 * Real.sqrt 2 *
          Real.sqrt ((A ^ 2 - 1) * (8 + ellipticRealC1 A * (4 * A ^ 2 - 1)) +
            ellipticRealC1 A * ellipticRealC2 A) := by
  simp only [ellipticRealM]

/-- Paper's Jacobi elliptic sine transformation for real exterior singularities
(Section 5.2.3, Eq. (47)). -/
noncomputable def ellipticRealMapPaper (A t : ℝ) : ℝ :=
  (schwarzMapReal (ellipticRealM A) t +
    2 * Real.sqrt (ellipticRealM A) *
      (1 + schwarzMapReal (ellipticRealM A) t + schwarzMapReal (ellipticRealM A) t ^ 2) +
    ellipticRealM A * schwarzMapReal (ellipticRealM A) t) /
  ((1 + schwarzMapReal (ellipticRealM A) t) ^ 2 *
    (1 + Real.sqrt (ellipticRealM A)) * ellipticRealM A ^ (1 / 4 : ℝ))

/-- Definitional unfolding of `ellipticRealMapPaper`. -/
theorem ellipticRealMapPaper_def (A t : ℝ) :
    ellipticRealMapPaper A t =
      (schwarzMapReal (ellipticRealM A) t +
        2 * Real.sqrt (ellipticRealM A) *
          (1 + schwarzMapReal (ellipticRealM A) t + schwarzMapReal (ellipticRealM A) t ^ 2) +
        ellipticRealM A * schwarzMapReal (ellipticRealM A) t) /
      ((1 + schwarzMapReal (ellipticRealM A) t) ^ 2 *
        (1 + Real.sqrt (ellipticRealM A)) * ellipticRealM A ^ (1 / 4 : ℝ)) := by
  simp only [ellipticRealMapPaper]

/-- Derivative formula for `ellipticRealMapPaper` (Section 5.2.3, Eq. (48)). -/
noncomputable def ellipticRealMapDerivPaper (A t : ℝ) : ℝ :=
  -schwarzMapDerivReal (ellipticRealM A) t *
    ((schwarzMapReal (ellipticRealM A) t - 1) * (1 - Real.sqrt (ellipticRealM A)) ^ 2) /
  ((1 + schwarzMapReal (ellipticRealM A) t) ^ 3 *
    (1 + Real.sqrt (ellipticRealM A)) * ellipticRealM A ^ (1 / 4 : ℝ))

/-- Definitional unfolding of `ellipticRealMapDerivPaper`. -/
theorem ellipticRealMapDerivPaper_def (A t : ℝ) :
    ellipticRealMapDerivPaper A t =
      -schwarzMapDerivReal (ellipticRealM A) t *
        ((schwarzMapReal (ellipticRealM A) t - 1) * (1 - Real.sqrt (ellipticRealM A)) ^ 2) /
      ((1 + schwarzMapReal (ellipticRealM A) t) ^ 3 *
        (1 + Real.sqrt (ellipticRealM A)) * ellipticRealM A ^ (1 / 4 : ℝ)) := by
  simp only [ellipticRealMapDerivPaper]

/-- Enlarged Bernstein ellipse parameter $\rho = \exp\bigl(\frac{1}{4}\pi K(1 - m) / K(m)\bigr)$
for `ellipticRealMapPaper` (Section 5.2.3, line 455). -/
noncomputable def ellipticRealRho (A : ℝ) : ℝ :=
  Real.exp ((1 / 4 : ℝ) * Real.pi * ellipticKParam (1 - ellipticRealM A) /
    ellipticKParam (ellipticRealM A))

/-- Definitional unfolding of `ellipticRealRho`. -/
theorem ellipticRealRho_def (A : ℝ) :
    ellipticRealRho A =
      Real.exp ((1 / 4 : ℝ) * Real.pi * ellipticKParam (1 - ellipticRealM A) /
        ellipticKParam (ellipticRealM A)) := by
  simp only [ellipticRealRho]

private lemma ellipticReal_quad_parts {A : ℝ} (hA : 1 < |A|) :
    let c1 := ellipticRealC1 A
    let c2 := ellipticRealC2 A
    let R := (A ^ 2 - 1) * (8 + c1 * (4 * A ^ 2 - 1)) + c1 * c2
    1 < c1 ∧ 0 < c2 ∧ 0 < R ∧ (c1 + 16 * c2) ^ 2 - (4 * Real.sqrt 2 * Real.sqrt R) ^ 2 = 1 := by
  intro c1 c2 R
  have hsq1 : 1 < A ^ 2 := one_lt_sq_of_one_lt_abs hA
  have hsq : Real.sqrt (A ^ 2 - 1) ^ 2 = A ^ 2 - 1 := Real.sq_sqrt (by linarith)
  have ha2 : |A| ^ 2 = A ^ 2 := sq_abs A
  have hc1 : 1 < c1 := by
    dsimp only [c1]; rw [ellipticRealC1_def]
    have hid : 17 - 80 * A ^ 2 + 64 * A ^ 4 =
        64 * (A ^ 2 - 1) ^ 2 + 48 * (A ^ 2 - 1) + 1 := by ring
    rw [hid]; nlinarith [sq_pos_of_pos (sub_pos.mpr hsq1)]
  have hc2 : 0 < c2 := by
    dsimp only [c2]; rw [ellipticRealC2_def]
    have : 0 < 4 * A ^ 2 - 3 := by linarith
    have : 0 < |A| := zero_lt_one.trans hA
    have : 0 < Real.sqrt (A ^ 2 - 1) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hR : 0 < R := by
    dsimp only [R]
    have : 0 < A ^ 2 - 1 := by linarith
    have : 0 < 4 * A ^ 2 - 1 := by linarith
    positivity
  have hB2 : (4 * Real.sqrt 2 * Real.sqrt R) ^ 2 = 32 * R := by
    calc (4 * Real.sqrt 2 * Real.sqrt R) ^ 2
        = 16 * Real.sqrt 2 ^ 2 * Real.sqrt R ^ 2 := by ring
      _ = 32 * R := by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hR.le]; ring
  refine ⟨hc1, hc2, hR, ?_⟩
  rw [hB2]
  dsimp only [R, c1, c2]; rw [ellipticRealC1_def, ellipticRealC2_def]
  set r := Real.sqrt (A ^ 2 - 1)
  have hc2_sq : ((4 * A ^ 2 - 3) * |A| * r) ^ 2 =
      (4 * A ^ 2 - 3) ^ 2 * A ^ 2 * (A ^ 2 - 1) := by
    calc ((4 * A ^ 2 - 3) * |A| * r) ^ 2
        = (4 * A ^ 2 - 3) ^ 2 * |A| ^ 2 * r ^ 2 := by ring
      _ = (4 * A ^ 2 - 3) ^ 2 * A ^ 2 * (A ^ 2 - 1) := by rw [ha2, hsq]
  linear_combination 256 * hc2_sq

/-- For every $|A| > 1$, the parameter $m = \text{ellipticRealM } A$ lies strictly inside
$(0, 1)$. -/
theorem ellipticRealM_mem_Ioo {A : ℝ} (hA : 1 < |A|) :
    ellipticRealM A ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hc1, hc2, hR, hid⟩ := ellipticReal_quad_parts hA
  set c1 := ellipticRealC1 A
  set c2 := ellipticRealC2 A
  set B := 4 * Real.sqrt 2 *
    Real.sqrt ((A ^ 2 - 1) * (8 + c1 * (4 * A ^ 2 - 1)) + c1 * c2)
  have hB : 0 < B := by
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have : 0 < Real.sqrt ((A ^ 2 - 1) * (8 + c1 * (4 * A ^ 2 - 1)) + c1 * c2) :=
      Real.sqrt_pos.mpr hR
    positivity
  have hsum_gt1 : 1 < c1 + 16 * c2 + B := by linarith
  have hprod : (c1 + 16 * c2 - B) * (c1 + 16 * c2 + B) = 1 := by linarith [hid]
  rw [ellipticRealM_def]
  change c1 + 16 * c2 - B ∈ Set.Ioo (0 : ℝ) 1
  exact ⟨by nlinarith, by nlinarith⟩

private lemma rpow_quarter_sq {m : ℝ} (hm : 0 ≤ m) : (m ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hm, Real.sqrt_eq_rpow]; norm_num

private lemma rpow_quarter_pow_four {m : ℝ} (hm : 0 ≤ m) : (m ^ (1 / 4 : ℝ)) ^ 4 = m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hm]; norm_num

/-- Left endpoint condition $x(-1) = -1$ for `ellipticRealMapPaper` when $|A| > 1$. -/
theorem ellipticRealMapPaper_neg_one {A : ℝ} (hA : 1 < |A|) :
    ellipticRealMapPaper A (-1) = -1 := by
  have hm := ellipticRealM_mem_Ioo hA
  set m := ellipticRealM A
  set q := m ^ (1 / 4 : ℝ)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hm.1 _
  have hq_lt1 : q < 1 := Real.rpow_lt_one hm.1.le hm.2 (by norm_num)
  have hsqm : Real.sqrt m = q ^ 2 := (rpow_quarter_sq hm.1.le).symm
  have hm4 : q ^ 4 = m := rpow_quarter_pow_four hm.1.le
  rw [ellipticRealMapPaper_def, schwarzMapReal_neg_one hm.1.le hm.2]
  have hden : (1 + -q) ^ 2 * (1 + Real.sqrt m) * q ≠ 0 := by
    have : 0 < 1 + -q := by linarith
    have : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    positivity
  rw [div_eq_iff hden, hsqm]
  linear_combination q * hm4

/-- Right endpoint condition $x(1) = 1$ for `ellipticRealMapPaper` when $|A| > 1$. -/
theorem ellipticRealMapPaper_one {A : ℝ} (hA : 1 < |A|) :
    ellipticRealMapPaper A 1 = 1 := by
  have hm := ellipticRealM_mem_Ioo hA
  set m := ellipticRealM A
  set q := m ^ (1 / 4 : ℝ)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hm.1 _
  have hsqm : Real.sqrt m = q ^ 2 := (rpow_quarter_sq hm.1.le).symm
  have hm4 : q ^ 4 = m := rpow_quarter_pow_four hm.1.le
  rw [ellipticRealMapPaper_def, schwarzMapReal_one hm.1.le hm.2]
  have hden : (1 + q) ^ 2 * (1 + Real.sqrt m) * q ≠ 0 := by
    have : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _; positivity
  rw [div_eq_iff hden, hsqm]
  linear_combination -q * hm4

/-- Derivative of `ellipticRealMapPaper A` on $(-1, 1)$ for $|A| > 1$ (Section 5.2.3, Eq. (48)). -/
theorem hasDerivAt_ellipticRealMapPaper {A t : ℝ} (hA : 1 < |A|) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (ellipticRealMapPaper A) (ellipticRealMapDerivPaper A t) t := by
  have hm := ellipticRealM_mem_Ioo hA
  set m := ellipticRealM A
  have hsqm : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.1.le
  set c := (1 + Real.sqrt m) * m ^ (1 / 4 : ℝ)
  have hc_pos : 0 < c := by
    have : 0 < m ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hm.1 _
    have : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    positivity
  have hh_abs : |schwarzMapReal m t| < 1 :=
    abs_schwarzMapReal_lt_one hm.1.le hm.2 (Set.Ioo_subset_Icc_self ht)
  have h1h_pos : 0 < 1 + schwarzMapReal m t := by linarith [(abs_lt.mp hh_abs).1]
  let rat : ℝ → ℝ := fun u ↦ (u + 2 * Real.sqrt m * (1 + u + u ^ 2) + m * u) / ((1 + u) ^ 2 * c)
  have hrat_deriv : ∀ u : ℝ, 1 + u ≠ 0 →
      HasDerivAt rat (-((u - 1) * (1 - Real.sqrt m) ^ 2) / ((1 + u) ^ 3 * c)) u := by
    intro u hu
    have hnum : HasDerivAt (fun x : ℝ ↦ x + 2 * Real.sqrt m * (1 + x + x ^ 2) + m * x)
        (1 + 2 * Real.sqrt m * (0 + 1 + 2 * u ^ 1) + m * 1) u :=
      ((hasDerivAt_id u).add
        ((((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).add (hasDerivAt_pow 2 u)).const_mul
          (2 * Real.sqrt m))).add ((hasDerivAt_id u).const_mul m)
    have hden : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2 * c)
        ((2 * (1 + u) ^ 1 * (0 + 1)) * c) u :=
      (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).pow 2).mul_const c
    convert hnum.div hden (mul_ne_zero (pow_ne_zero 2 hu) hc_pos.ne') using 1
    field_simp [hu, hc_pos.ne']
    linear_combination (1 - u) * hsqm
  have hcomp := (hrat_deriv (schwarzMapReal m t) h1h_pos.ne').comp t
    (hasDerivAt_schwarzMapReal hm.1.le hm.2 ht)
  have hfun : ellipticRealMapPaper A = rat ∘ schwarzMapReal m := by
    ext x; rw [Function.comp_apply, ellipticRealMapPaper_def]; dsimp only [rat, c, m]; ring
  rw [hfun, ellipticRealMapDerivPaper_def]
  convert hcomp using 1
  dsimp only [c, m]; ring

/-- At the critical branch point $h = 1$, the rational map in Eq. (47) evaluates to $|A|$
for every $|A| > 1$. -/
theorem ellipticRealCriticalValue_eq_abs {A : ℝ} (hA : 1 < |A|) :
    let m := ellipticRealM A
    (1 + 2 * Real.sqrt m * (1 + 1 + 1) + m * 1) /
      ((1 + 1) ^ 2 * (1 + Real.sqrt m) * m ^ (1 / 4 : ℝ)) = |A| := by
  intro m
  have hm := ellipticRealM_mem_Ioo hA
  set q := m ^ (1 / 4 : ℝ)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hm.1 _
  have hq2 : q ^ 2 = Real.sqrt m := rpow_quarter_sq hm.1.le
  have hq4 : q ^ 4 = m := rpow_quarter_pow_four hm.1.le
  have hsq_A : Real.sqrt (A ^ 2 - 1) ^ 2 = A ^ 2 - 1 :=
    Real.sq_sqrt (by linarith [one_lt_sq_of_one_lt_abs hA])
  have ha2 : |A| ^ 2 = A ^ 2 := sq_abs A
  obtain ⟨_, _, _, hid⟩ := ellipticReal_quad_parts hA
  set c1 := ellipticRealC1 A
  set c2 := ellipticRealC2 A
  set B := 4 * Real.sqrt 2 *
    Real.sqrt ((A ^ 2 - 1) * (8 + c1 * (4 * A ^ 2 - 1)) + c1 * c2)
  have hm_eq : m = c1 + 16 * c2 - B := ellipticRealM_def A
  have hm_inv : m * (c1 + 16 * c2 + B) = 1 := by rw [hm_eq]; linear_combination hid
  have hm_sum : m + m⁻¹ = 2 * (c1 + 16 * c2) := by
    have hinv_eq : m⁻¹ = c1 + 16 * c2 + B := inv_eq_of_mul_eq_one_right hm_inv
    linarith [hm_eq, hinv_eq]
  set u := q ^ 2 + (q ^ 2)⁻¹
  have hu_sq : u ^ 2 = 2 * (c1 + 16 * c2 + 1) := by
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have h1 : u ^ 2 = q ^ 4 + (q ^ 4)⁻¹ + 2 := by dsimp only [u]; field_simp [hq_ne]; ring
    rw [h1, hq4]; linarith [hm_sum]
  set u0 := 8 * A ^ 2 - 6 + 8 * |A| * Real.sqrt (A ^ 2 - 1)
  have hu0_pos : 0 < u0 := by
    have : 1 < A ^ 2 := one_lt_sq_of_one_lt_abs hA
    have : 0 < |A| * Real.sqrt (A ^ 2 - 1) := by positivity
    dsimp only [u0]; linarith
  have hu0_sq : u0 ^ 2 = 2 * (c1 + 16 * c2 + 1) := by
    dsimp only [u0, c1, c2]; rw [ellipticRealC1_def, ellipticRealC2_def]
    set r := Real.sqrt (A ^ 2 - 1)
    have hterm : (8 * |A| * r) ^ 2 = 64 * A ^ 2 * (A ^ 2 - 1) := by
      calc (8 * |A| * r) ^ 2 = 64 * |A| ^ 2 * r ^ 2 := by ring
        _ = 64 * A ^ 2 * (A ^ 2 - 1) := by rw [ha2, hsq_A]
    linear_combination hterm
  have hu_eq : u = u0 := (sq_eq_sq₀ (by positivity) hu0_pos.le).mp (hu_sq.trans hu0_sq.symm)
  set v := 2 * (|A| + Real.sqrt (A ^ 2 - 1))
  have hv_pos : 0 < v := by
    have : 0 ≤ Real.sqrt (A ^ 2 - 1) := Real.sqrt_nonneg _; dsimp only [v]; linarith
  have hqv : q + q⁻¹ = v := by
    refine (sq_eq_sq₀ (by positivity) hv_pos.le).mp ?_
    have hq_ne : q ≠ 0 := hq_pos.ne'
    calc (q + q⁻¹) ^ 2 = u + 2 := by dsimp only [u]; field_simp [hq_ne]; ring
      _ = u0 + 2 := by rw [hu_eq]
      _ = v ^ 2 := by dsimp only [u0, v]; linear_combination -4 * ha2 - 4 * hsq_A
  have hden_ne : (1 + 1) ^ 2 * (1 + Real.sqrt m) * q ≠ 0 := by
    have : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _; positivity
  change (1 + 2 * Real.sqrt m * (1 + 1 + 1) + m * 1) /
      ((1 + 1) ^ 2 * (1 + Real.sqrt m) * q) = |A|
  rw [div_eq_iff hden_ne, ← hq2, ← hq4]
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have h1 : 1 + 2 * q ^ 2 * (1 + 1 + 1) + q ^ 4 * 1 = q ^ 2 * (u + 6) := by
    dsimp only [u]; field_simp [hq_ne]; ring
  have h2 : (1 + 1) ^ 2 * (1 + q ^ 2) * q = 4 * q ^ 2 * (q + q⁻¹) := by
    field_simp [hq_ne]; ring
  rw [h1, h2, hu_eq, hqv]
  dsimp only [u0, v]
  linear_combination -8 * q ^ 2 * ha2

/-- **Erratum 3 counterexample ($A = -4/3 < -1$)**: Eq. (47) `ellipticRealMapPaper (-4 / 3)` is
identical to `ellipticRealMapPaper (4 / 3)` and maps the critical branch point $h = 1$ to
$4/3 \ne -4/3$. -/
theorem erratum3_ellipticReal_neg_A_counterexample :
    let A : ℝ := -4 / 3
    let m := ellipticRealM A
    1 < |A| ∧
      (∀ t : ℝ, ellipticRealMapPaper A t = ellipticRealMapPaper (4 / 3) t) ∧
      (1 + 2 * Real.sqrt m * (1 + 1 + 1) + m * 1) /
        ((1 + 1) ^ 2 * (1 + Real.sqrt m) * m ^ (1 / 4 : ℝ)) = 4 / 3 ∧
      (4 / 3 : ℝ) ≠ A := by
  intro A m
  have hA : 1 < |A| := by dsimp only [A]; norm_num
  have hcrit := ellipticRealCriticalValue_eq_abs hA
  dsimp only at hcrit
  have habs : |A| = 4 / 3 := by dsimp only [A]; norm_num
  rw [habs] at hcrit
  refine ⟨hA, fun t ↦ ?_, hcrit, by dsimp only [A]; norm_num⟩
  have hm_eq : ellipticRealM A = ellipticRealM (4 / 3) := by
    rw [ellipticRealM_def, ellipticRealM_def, ellipticRealC1_def, ellipticRealC1_def,
      ellipticRealC2_def, ellipticRealC2_def]
    dsimp only [A]; norm_num
  rw [ellipticRealMapPaper_def, ellipticRealMapPaper_def, hm_eq]

/-- Signed reflection repair of Eq. (47): $x_{\mathrm{rep}}(A, t) = \mathrm{sgn}(A)\,
x_{\mathrm{paper}}(A, \mathrm{sgn}(A)\,t)$, restoring $x_{\mathrm{rep}}(\pm 1) = \pm 1$ and
placing the critical branch point at $A$ for all $|A| > 1$. -/
noncomputable def ellipticRealMapRepaired (A t : ℝ) : ℝ :=
  Real.sign A * ellipticRealMapPaper A (Real.sign A * t)

/-- For $A > 1$, `ellipticRealMapRepaired` coincides with Eq. (47) `ellipticRealMapPaper`. -/
theorem ellipticRealMapRepaired_eq_of_one_lt {A : ℝ} (hA : 1 < A) (t : ℝ) :
    ellipticRealMapRepaired A t = ellipticRealMapPaper A t := by
  rw [ellipticRealMapRepaired, Real.sign_of_pos (zero_lt_one.trans hA), one_mul, one_mul]

/-- Left endpoint condition $x_{\mathrm{rep}}(-1) = -1$ for all $|A| > 1$. -/
theorem ellipticRealMapRepaired_neg_one {A : ℝ} (hA : 1 < |A|) :
    ellipticRealMapRepaired A (-1) = -1 := by
  have hne : A ≠ 0 := abs_pos.mp (zero_lt_one.trans hA)
  rw [ellipticRealMapRepaired]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [Real.sign_of_neg hneg, show (-1 : ℝ) * -1 = 1 by ring, ellipticRealMapPaper_one hA]; ring
  · rw [Real.sign_of_pos hpos, one_mul, one_mul, ellipticRealMapPaper_neg_one hA]

/-- Right endpoint condition $x_{\mathrm{rep}}(1) = 1$ for all $|A| > 1$. -/
theorem ellipticRealMapRepaired_one {A : ℝ} (hA : 1 < |A|) :
    ellipticRealMapRepaired A 1 = 1 := by
  have hne : A ≠ 0 := abs_pos.mp (zero_lt_one.trans hA)
  rw [ellipticRealMapRepaired]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [Real.sign_of_neg hneg, show (-1 : ℝ) * 1 = -1 by ring, ellipticRealMapPaper_neg_one hA]
    ring
  · rw [Real.sign_of_pos hpos, one_mul, one_mul, ellipticRealMapPaper_one hA]

/-- For all $|A| > 1$, the repaired critical branch value at $h = 1$ equals $A$. -/
theorem ellipticRealRepairedCriticalValue_eq {A : ℝ} (hA : 1 < |A|) :
    let m := ellipticRealM A
    Real.sign A * ((1 + 2 * Real.sqrt m * (1 + 1 + 1) + m * 1) /
      ((1 + 1) ^ 2 * (1 + Real.sqrt m) * m ^ (1 / 4 : ℝ))) = A := by
  intro m
  have hcrit := ellipticRealCriticalValue_eq_abs hA
  dsimp only at hcrit; dsimp only [m]
  rw [hcrit, sign_mul_abs_eq]

/-! ### 5. Section 5.3: Real Aperiodic Benchmark Integrands -/

/-- Benchmark integrand $h_1(x; \varepsilon) = -\log(1 + \varepsilon - x) +
(1 + \varepsilon - x)^{3/10}$ on $[-1, 1]$ (Section 5.3, Eq. `\label{eq:firsth}`). -/
noncomputable def aperiodicRealBench1 (eps x : ℝ) : ℝ :=
  -Real.log (1 + eps - x) + (1 + eps - x) ^ (3 / 10 : ℝ)

/-- Benchmark integrand $h_2(x; \varepsilon) = (1 + \varepsilon - x)^{-1/2}$ on $[-1, 1]$
(Section 5.3). -/
noncomputable def aperiodicRealBench2 (eps x : ℝ) : ℝ :=
  1 / Real.sqrt (1 + eps - x)

/-- Benchmark integrand $h_3(x; \varepsilon) = \cos^2(6\pi x) / \sqrt{1 + \varepsilon - x}$ on
$[-1, 1]$ (Section 5.3). -/
noncomputable def aperiodicRealBench3 (eps x : ℝ) : ℝ :=
  Real.cos (6 * Real.pi * x) ^ 2 / Real.sqrt (1 + eps - x)

/-- Benchmark integrand $h_4(x; \varepsilon) = \sqrt{\cosh(x + 2/3) - \cos 1} /
\sqrt{1 + \varepsilon - x}$ on $[-1, 1]$ (Section 5.3, Eq. `\label{eq:lasth}`). -/
noncomputable def aperiodicRealBench4 (eps x : ℝ) : ℝ :=
  Real.sqrt (Real.cosh (x + 2 / 3) - Real.cos 1) / Real.sqrt (1 + eps - x)

/-- Vanishing of the denominator argument $1 + \varepsilon - x$ at the exterior singularity
$x = 1 + \varepsilon$. -/
theorem one_add_eps_sub_eq_zero (eps : ℝ) : 1 + eps - (1 + eps) = 0 := by ring

/-- For $\varepsilon > 0$, all four Section 5.3 benchmark integrands are continuous on $[-1, 1]$
and have strictly positive radicands throughout $[-1, 1]$. -/
theorem continuousOn_aperiodicRealBenches {eps : ℝ} (heps : 0 < eps) :
    ContinuousOn (aperiodicRealBench1 eps) (Set.Icc (-1 : ℝ) 1) ∧
      ContinuousOn (aperiodicRealBench2 eps) (Set.Icc (-1 : ℝ) 1) ∧
      ContinuousOn (aperiodicRealBench3 eps) (Set.Icc (-1 : ℝ) 1) ∧
      ContinuousOn (aperiodicRealBench4 eps) (Set.Icc (-1 : ℝ) 1) := by
  have hsub : Continuous fun x : ℝ ↦ 1 + eps - x := by fun_prop
  have hpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 + eps - x ≠ 0 := fun x hx ↦
    (by linarith [hx.2] : 0 < 1 + eps - x).ne'
  have hsqrt_ne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Real.sqrt (1 + eps - x) ≠ 0 := fun x hx ↦
    (Real.sqrt_pos.mpr (by linarith [hx.2] : 0 < 1 + eps - x)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hsub.continuousOn.log hpos).neg.add
      (hsub.continuousOn.rpow_const fun x hx ↦ Or.inl (hpos x hx))
  · exact continuousOn_const.div hsub.sqrt.continuousOn hsqrt_ne
  · exact (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (6 * Real.pi * x) ^ 2).continuousOn.div
      hsub.sqrt.continuousOn hsqrt_ne
  · exact (by fun_prop : Continuous fun x : ℝ ↦
      Real.sqrt (Real.cosh (x + 2 / 3) - Real.cos 1)).continuousOn.div
      hsub.sqrt.continuousOn hsqrt_ne

end Papers.arxiv_2210_09954

end
