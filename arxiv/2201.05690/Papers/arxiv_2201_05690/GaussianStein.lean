module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florent Benaych-Georges, "A short proof of Ledoit-Péché's RIE formula for covariance matrices",
arXiv:2201.05690 (submitted 2022-01-14), https://arxiv.org/abs/2201.05690.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Stein Integration-by-Parts Formula for Real Gaussian Random Vectors

This module formalizes Appendix 2.2 (`lines 628–644`) of Florent Benaych-Georges,
*A short proof of Ledoit-Péché's RIE formula for covariance matrices*, `arXiv:2201.05690v5`.

## Main declarations

* Polynomial-growth `MemLp` and `Integrable` lemmas for `C^1` functions `f` with polynomially
  bounded Fréchet derivative: `norm_le_of_norm_fderiv_le_poly`, `memLp_norm_pow_of_isGaussian`,
  `memLp_of_contDiff_fderiv_poly_growth`, `integrable_of_contDiff_fderiv_poly_growth`,
  `memLp_eval_smul_of_contDiff_fderiv_poly_growth`,
  `integrable_eval_smul_of_contDiff_fderiv_poly_growth`,
  `memLp_fderiv_apply_of_contDiff_fderiv_poly_growth`,
  `integrable_fderiv_apply_of_contDiff_fderiv_poly_growth`.
* Standard Gaussian integration by parts:
  `integral_eval_smul_eq_integral_partial_stdGaussian`,
  `integral_eval_mul_eq_integral_partial_stdGaussian`.
* Proposition  (`main.tex:629`):
  `integral_eval_smul_eq_sum_cov_smul_integral_partial_multivariateGaussian`,
  `integral_eval_mul_eq_sum_cov_integral_partial_multivariateGaussian`,
  `integral_eval_mul_eq_sum_cov_integral_partial_gaussian`,
  `integral_eval_mul_eq_sum_cov_integral_partial_complex_gaussian`.
* Corollary  (`main.tex:633–644`):
  `integral_dotProduct_matrix_mulVec_gaussian`,
  `integral_dotProduct_matrix_mulVec_complex_gaussian`.
* Non-vacuity witness: `stein_fin_two_nondiag_witness`.

## Source correspondence

* `main.tex`, Proposition  (`line 629`):
  `integral_eval_mul_eq_sum_cov_integral_partial_multivariateGaussian` and
  `integral_eval_mul_eq_sum_cov_integral_partial_gaussian`.
* `main.tex`, Corollary  (`lines 633–644`):
  `integral_dotProduct_matrix_mulVec_gaussian` and
  `integral_dotProduct_matrix_mulVec_complex_gaussian`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_05690

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator
  RealInnerProductSpace

/-- The real normed algebra structure on `Matrix n n ℂ` induced by the `ℓ²` operator norm. -/
scoped instance instL2OpNormedAlgebraRealMatrixComplex
    (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) :=
  Matrix.l2OpNormedAlgebraReal

section PolynomialGrowth

/-- Mean-value polynomial growth bound: if `f : V → E` is differentiable on a real normed space
`V` and `‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m)` everywhere, then
`‖f x‖ ≤ ‖f 0‖ + C * (‖x‖ + ‖x‖ ^ (m + 1))`. -/
theorem norm_le_of_norm_fderiv_le_poly {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V → E} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m)) (x : V) :
    ‖f x‖ ≤ ‖f 0‖ + C * (‖x‖ + ‖x‖ ^ (m + 1)) := by
  have h0_pos : 0 < 1 + ‖(0 : V)‖ ^ m := by positivity
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg (fderiv ℝ f 0)).trans (hbound 0))
    h0_pos
  have hmv : ‖f x - f 0‖ ≤ C * (1 + ‖x‖ ^ m) * ‖x - 0‖ := by
    refine (convex_closedBall (0 : V) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hf y) (fun y hy ↦ ?_) (by simp) (by simp)
    have hy_norm : ‖y‖ ≤ ‖x‖ := by simpa [mem_closedBall_zero_iff] using hy
    exact (hbound y).trans (by gcongr)
  calc ‖f x‖ = ‖(f x - f 0) + f 0‖ := by simp
    _ ≤ ‖f x - f 0‖ + ‖f 0‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖x‖ ^ m) * ‖x - 0‖ + ‖f 0‖ := by gcongr
    _ = ‖f 0‖ + C * (‖x‖ + ‖x‖ ^ (m + 1)) := by rw [sub_zero, pow_succ]; ring

/-- Every power `‖x‖ ^ k` lies in `L^p` for all finite `p` under a Gaussian measure on a
second-countable Banach space. -/
theorem memLp_norm_pow_of_isGaussian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [IsGaussian μ] (k : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun x : V ↦ ‖x‖ ^ k) p μ := by
  rcases k with _ | k
  · simpa using (memLp_const (1 : ℝ) (p := p) (μ := μ))
  · let r : ℝ≥0∞ := ((k + 1 : ℕ) : ℝ≥0∞)
    have hr0 : r ≠ 0 := by simp [r]
    have hr_top : r ≠ ∞ := ENNReal.natCast_ne_top (k + 1)
    have hid := (IsGaussian.memLp_id μ (p * r) (ENNReal.mul_ne_top hp hr_top)).norm_rpow_div r
    have hpow : (fun x : V ↦ ‖id x‖ ^ r.toReal) = fun x : V ↦ ‖x‖ ^ (k + 1) := by
      ext x
      rw [show r.toReal = ((k + 1 : ℕ) : ℝ) from ENNReal.toReal_natCast (k + 1),
        Real.rpow_natCast, id_eq]
    rwa [hpow, ENNReal.mul_div_cancel_right hr0 hr_top] at hid

private lemma nonneg_of_fderiv_poly_bound {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V → E} {C : ℝ} {m : ℕ}
    (hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m)) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((norm_nonneg (fderiv ℝ f 0)).trans (hbound 0)) (by positivity)

private lemma memLp_of_continuous_norm_le_poly {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsGaussian μ]
    {φ : EuclideanSpace ℝ (Fin d) → E} (hφ : Continuous φ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (k₁ k₂ : ℕ)
    (hle : ∀ x, ‖φ x‖ ≤ A + B * (‖x‖ + ‖x‖ ^ k₁ + ‖x‖ ^ k₂))
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp φ p μ := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ A + B * (‖x‖ + ‖x‖ ^ k₁ + ‖x‖ ^ k₂)
  have h1 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) p μ := by
    simpa using memLp_norm_pow_of_isGaussian (μ := μ) 1 hp
  have hg : MemLp g p μ := (memLp_const A).add
    (((h1.add (memLp_norm_pow_of_isGaussian (μ := μ) k₁ hp)).add
      (memLp_norm_pow_of_isGaussian (μ := μ) k₂ hp)).const_smul B)
  refine hg.of_le hφ.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hg_nn : 0 ≤ g x := by dsimp [g]; positivity
  simpa only [g, Real.norm_of_nonneg hg_nn] using hle x

/-- A `C^1` function on `EuclideanSpace ℝ (Fin d)` whose Fréchet derivative has polynomial growth
lies in `L^p` for every finite `p` under any Gaussian measure. -/
theorem memLp_of_contDiff_fderiv_poly_growth {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsGaussian μ]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m))
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp f p μ := by
  obtain ⟨C, m, hbound⟩ := hfg
  have hC := nonneg_of_fderiv_poly_bound hbound
  refine memLp_of_continuous_norm_le_poly hf.continuous (norm_nonneg (f 0)) hC 1 (m + 1)
    (fun x ↦ ?_) hp
  have hle := norm_le_of_norm_fderiv_le_poly (hf.differentiable one_ne_zero) hbound x
  linarith [mul_nonneg hC (norm_nonneg x)]

/-- A `C^1` function on `EuclideanSpace ℝ (Fin d)` with polynomial-growth derivative is
integrable under any Gaussian measure. -/
theorem integrable_of_contDiff_fderiv_poly_growth {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsGaussian μ]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m)) :
    Integrable f μ :=
  memLp_one_iff_integrable.1 (memLp_of_contDiff_fderiv_poly_growth hf hfg ENNReal.one_ne_top)

/-- Multiplication of a `C^1` polynomial-growth function by a coordinate projection `x ↦ x i₀`
lies in `L^p` for every finite `p` under any Gaussian measure. -/
theorem memLp_eval_smul_of_contDiff_fderiv_poly_growth {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsGaussian μ]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m))
    (i₀ : Fin d) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun x ↦ x i₀ • f x) p μ := by
  obtain ⟨C, m, hbound⟩ := hfg
  have hC := nonneg_of_fderiv_poly_bound hbound
  refine memLp_of_continuous_norm_le_poly ((EuclideanSpace.proj i₀).continuous.smul hf.continuous)
    le_rfl (add_nonneg (norm_nonneg (f 0)) hC) 2 (m + 2) (fun x ↦ ?_) hp
  have hxi : |x i₀| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i₀
  have hfx := norm_le_of_norm_fderiv_le_poly (hf.differentiable one_ne_zero) hbound x
  change ‖x i₀ • f x‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  calc |x i₀| * ‖f x‖
      ≤ ‖x‖ * (‖f 0‖ + C * (‖x‖ + ‖x‖ ^ (m + 1))) :=
        mul_le_mul hxi hfx (norm_nonneg _) (norm_nonneg _)
    _ = ‖f 0‖ * ‖x‖ + C * (‖x‖ ^ 2 + ‖x‖ ^ (m + 2)) := by rw [pow_succ ‖x‖ (m + 1)]; ring
    _ ≤ 0 + (‖f 0‖ + C) * (‖x‖ + ‖x‖ ^ 2 + ‖x‖ ^ (m + 2)) := by
        nlinarith [norm_nonneg x, sq_nonneg ‖x‖, pow_nonneg (norm_nonneg x) (m + 2),
          norm_nonneg (f 0)]

/-- Multiplication of a `C^1` polynomial-growth function by `x ↦ x i₀` is integrable under any
Gaussian measure. -/
theorem integrable_eval_smul_of_contDiff_fderiv_poly_growth {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsGaussian μ] {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m)) (i₀ : Fin d) :
    Integrable (fun x ↦ x i₀ • f x) μ :=
  memLp_one_iff_integrable.1
    (memLp_eval_smul_of_contDiff_fderiv_poly_growth hf hfg i₀ ENNReal.one_ne_top)

/-- Directional derivative `x ↦ fderiv ℝ f x v` of a `C^1` function with polynomial-growth
derivative lies in `L^p` for every finite `p` under any Gaussian measure. -/
theorem memLp_fderiv_apply_of_contDiff_fderiv_poly_growth {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsGaussian μ] {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m))
    (v : EuclideanSpace ℝ (Fin d)) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun x ↦ fderiv ℝ f x v) p μ := by
  obtain ⟨C, m, hbound⟩ := hfg
  have hC := nonneg_of_fderiv_poly_bound hbound
  refine memLp_of_continuous_norm_le_poly
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (mul_nonneg hC (norm_nonneg v)) (mul_nonneg hC (norm_nonneg v)) m 1 (fun x ↦ ?_) hp
  calc ‖fderiv ℝ f x v‖ ≤ ‖fderiv ℝ f x‖ * ‖v‖ := (fderiv ℝ f x).le_opNorm v
    _ ≤ C * (1 + ‖x‖ ^ m) * ‖v‖ := by gcongr; exact hbound x
    _ ≤ C * ‖v‖ + C * ‖v‖ * (‖x‖ + ‖x‖ ^ m + ‖x‖ ^ 1) := by
        have hnv : 0 ≤ C * ‖v‖ := mul_nonneg hC (norm_nonneg v)
        nlinarith [norm_nonneg x, pow_one ‖x‖]

/-- Directional derivative `x ↦ fderiv ℝ f x v` of a `C^1` function with polynomial-growth
derivative is integrable under any Gaussian measure. -/
theorem integrable_fderiv_apply_of_contDiff_fderiv_poly_growth {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsGaussian μ] {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m))
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ fderiv ℝ f x v) μ :=
  memLp_one_iff_integrable.1
    (memLp_fderiv_apply_of_contDiff_fderiv_poly_growth hf hfg v ENNReal.one_ne_top)

/-- Pullback integrability of `ω ↦ f (X ω)` under `HasLaw X μ P`. -/
theorem integrable_comp_of_contDiff_fderiv_poly_growth {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsGaussian μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X μ P)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m)) :
    Integrable (fun ω ↦ f (X ω)) P :=
  hX.integrable_comp (integrable_of_contDiff_fderiv_poly_growth hf hfg)

/-- Pullback integrability of `ω ↦ X ω i₀ • f (X ω)` under `HasLaw X μ P`. -/
theorem integrable_eval_smul_comp_of_contDiff_fderiv_poly_growth {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsGaussian μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X μ P)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m)) (i₀ : Fin d) :
    Integrable (fun ω ↦ X ω i₀ • f (X ω)) P :=
  hX.integrable_comp (integrable_eval_smul_of_contDiff_fderiv_poly_growth hf hfg i₀)

/-- Pullback integrability of `ω ↦ fderiv ℝ f (X ω) v` under `HasLaw X μ P`. -/
theorem integrable_fderiv_apply_comp_of_contDiff_fderiv_poly_growth {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsGaussian μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X μ P)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m))
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ fderiv ℝ f (X ω) v) P :=
  hX.integrable_comp (integrable_fderiv_apply_of_contDiff_fderiv_poly_growth hf hfg v)

end PolynomialGrowth

section StandardGaussianIBP

private lemma toLp_update_eq_add_smul {d : ℕ} (x : Fin d → ℝ) (i₀ : Fin d) (t : ℝ) :
    WithLp.toLp 2 (Function.update x i₀ t) =
      WithLp.toLp 2 (Function.update x i₀ 0) + t • EuclideanSpace.single i₀ (1 : ℝ) := by
  ext j
  by_cases hj : j = i₀
  · subst hj; simp
  · simp [hj]

private lemma hasDerivAt_toLp_update {d : ℕ} (x : Fin d → ℝ) (i₀ : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (Function.update x i₀ s))
      (EuclideanSpace.single i₀ (1 : ℝ)) t := by
  have hfun : (fun s : ℝ ↦ WithLp.toLp 2 (Function.update x i₀ s)) =
      fun s : ℝ ↦ WithLp.toLp 2 (Function.update x i₀ 0) +
        s • EuclideanSpace.single i₀ (1 : ℝ) :=
    funext (toLp_update_eq_add_smul x i₀)
  rw [hfun]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i₀ (1 : ℝ))).const_add
    (WithLp.toLp 2 (Function.update x i₀ 0))

/-- **Standard Gaussian integration by parts** for Banach-space-valued `C^1` functions with
polynomially growing Fréchet derivative. -/
theorem integral_eval_smul_eq_integral_partial_stdGaussian {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m)) (i₀ : Fin d) :
    ∫ x, x i₀ • f x ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ x, fderiv ℝ f x (EuclideanSpace.single i₀ 1)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let γ : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
  have hmap : γ.map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    map_pi_eq_stdGaussian
  have htoLp_meas : AEMeasurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) γ :=
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable
  let g₁ : EuclideanSpace ℝ (Fin d) → E := fun x ↦ x i₀ • f x
  let g₂ : EuclideanSpace ℝ (Fin d) → E := fun x ↦ fderiv ℝ f x (EuclideanSpace.single i₀ 1)
  have hg₁ : Integrable g₁ (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_eval_smul_of_contDiff_fderiv_poly_growth hf hfg i₀
  have hg₂ : Integrable g₂ (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_fderiv_apply_of_contDiff_fderiv_poly_growth hf hfg (EuclideanSpace.single i₀ 1)
  have hh₁ : Integrable (fun x ↦ g₁ (WithLp.toLp 2 x)) γ :=
    (hmap.symm ▸ hg₁).comp_aemeasurable htoLp_meas
  have hh₂ : Integrable (fun x ↦ g₂ (WithLp.toLp 2 x)) γ :=
    (hmap.symm ▸ hg₂).comp_aemeasurable htoLp_meas
  have hae₁ : ∀ᵐ x ∂γ, Integrable (fun t ↦ g₁ (WithLp.toLp 2 (Function.update x i₀ t)))
      (gaussianReal 0 1) :=
    (TauCeti.ae_memLp_pi_update (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) i₀
      (memLp_one_iff_integrable.2 hh₁)).mono fun _ hx ↦ memLp_one_iff_integrable.1 hx
  have hae₂ : ∀ᵐ x ∂γ, Integrable (fun t ↦ g₂ (WithLp.toLp 2 (Function.update x i₀ t)))
      (gaussianReal 0 1) :=
    (TauCeti.ae_memLp_pi_update (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) i₀
      (memLp_one_iff_integrable.2 hh₂)).mono fun _ hx ↦ memLp_one_iff_integrable.1 hx
  have h1d : ∀ᵐ x ∂γ,
      ∫ t, g₁ (WithLp.toLp 2 (Function.update x i₀ t)) ∂(gaussianReal 0 1) =
        ∫ t, g₂ (WithLp.toLp 2 (Function.update x i₀ t)) ∂(gaussianReal 0 1) := by
    filter_upwards [hae₁, hae₂] with x hx₁ hx₂
    let φ : ℝ → E := fun t ↦ f (WithLp.toLp 2 (Function.update x i₀ t))
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        (fderiv ℝ f (WithLp.toLp 2 (Function.update x i₀ t)) (EuclideanSpace.single i₀ 1)) t :=
      fun t ↦ (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_toLp_update x i₀ t)
    have hd_eq : deriv φ = fun t ↦ g₂ (WithLp.toLp 2 (Function.update x i₀ t)) :=
      funext fun t ↦ (hφ_deriv t).deriv
    have h1_eq : (fun t : ℝ ↦ (t - 0) • φ t) =
        fun t ↦ g₁ (WithLp.toLp 2 (Function.update x i₀ t)) := by
      ext t; simp [g₁, φ]
    have hbibp := TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal
      (μ := 0) (v := 1) φ (fun t ↦ (hφ_deriv t).differentiableAt)
      (by simpa only [h1_eq] using hx₁) (by simpa only [hd_eq] using hx₂)
    simpa only [h1_eq, hd_eq, NNReal.coe_one, one_smul] using hbibp
  rw [← hmap, integral_map htoLp_meas (hmap.symm ▸ hg₁.aestronglyMeasurable),
    integral_map htoLp_meas (hmap.symm ▸ hg₂.aestronglyMeasurable),
    ← TauCeti.integral_integral_update_pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) i₀ hh₁,
    ← TauCeti.integral_integral_update_pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) i₀ hh₂]
  exact integral_congr_ae h1d

/-- **Standard Gaussian integration by parts** for real-valued `C^1` functions with polynomially
growing Fréchet derivative. -/
theorem integral_eval_mul_eq_integral_partial_stdGaussian {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m)) (i₀ : Fin d) :
    ∫ x, x i₀ * f x ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ x, fderiv ℝ f x (EuclideanSpace.single i₀ 1)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simpa only [smul_eq_mul] using
    integral_eval_smul_eq_integral_partial_stdGaussian hf hfg i₀

end StandardGaussianIBP

section MultivariateGaussianIBP

private lemma euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ k : Fin d, v k • EuclideanSpace.single k (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

private lemma toEuclideanCLM_single_eq_sum {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) B (EuclideanSpace.single j (1 : ℝ)) =
      ∑ k : Fin d, B k j • EuclideanSpace.single k (1 : ℝ) := by
  rw [euclideanSpace_eq_sum_single (Matrix.toEuclideanCLM (𝕜 := ℝ) B (EuclideanSpace.single j 1))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp

/-- **Multivariate Gaussian integration by parts** (`Proposition `) for
Banach-space-valued `C^1` functions with polynomially growing derivative under
`multivariateGaussian 0 S`. -/
theorem integral_eval_smul_eq_sum_cov_smul_integral_partial_multivariateGaussian {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m)) (i₀ : Fin d) :
    ∫ x, x i₀ • f x ∂(multivariateGaussian 0 S) =
      ∑ k : Fin d, S i₀ k •
        ∫ x, fderiv ℝ f x (EuclideanSpace.single k 1) ∂(multivariateGaussian 0 S) := by
  let B : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) B
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map A = multivariateGaussian 0 S :=
    (TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S).symm
  let g : EuclideanSpace ℝ (Fin d) → E := f ∘ A
  have hg_cd : ContDiff ℝ 1 g := hf.comp A.contDiff
  have hg_fderiv : ∀ z, fderiv ℝ g z = (fderiv ℝ f (A z)).comp A := fun z ↦ by
    simpa only [A.fderiv] using
      fderiv_comp z (hf.differentiable one_ne_zero (A z)) A.differentiableAt
  have hg_poly : ∃ (C' : ℝ) (m' : ℕ), ∀ z, ‖fderiv ℝ g z‖ ≤ C' * (1 + ‖z‖ ^ m') := by
    obtain ⟨C, m, hbound⟩ := hfg
    have hC := nonneg_of_fderiv_poly_bound hbound
    refine ⟨C * ‖A‖ * max 1 (‖A‖ ^ m), m, fun z ↦ ?_⟩
    rw [hg_fderiv z]
    have hAz : ‖A z‖ ≤ ‖A‖ * ‖z‖ := A.le_opNorm z
    have hpow : 1 + ‖A z‖ ^ m ≤ max 1 (‖A‖ ^ m) * (1 + ‖z‖ ^ m) := by
      have h1 : (1 : ℝ) ≤ max 1 (‖A‖ ^ m) := le_max_left _ _
      have h2 : ‖A‖ ^ m ≤ max 1 (‖A‖ ^ m) := le_max_right _ _
      calc 1 + ‖A z‖ ^ m ≤ 1 + (‖A‖ * ‖z‖) ^ m := by gcongr
        _ = 1 + ‖A‖ ^ m * ‖z‖ ^ m := by rw [mul_pow]
        _ ≤ max 1 (‖A‖ ^ m) * 1 + max 1 (‖A‖ ^ m) * ‖z‖ ^ m := by gcongr; simp [h1]
        _ = max 1 (‖A‖ ^ m) * (1 + ‖z‖ ^ m) := by ring
    calc ‖(fderiv ℝ f (A z)).comp A‖
        ≤ ‖fderiv ℝ f (A z)‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C * (1 + ‖A z‖ ^ m)) * ‖A‖ := by gcongr; exact hbound (A z)
      _ ≤ (C * (max 1 (‖A‖ ^ m) * (1 + ‖z‖ ^ m))) * ‖A‖ := by gcongr
      _ = C * ‖A‖ * max 1 (‖A‖ ^ m) * (1 + ‖z‖ ^ m) := by ring
  have hint_main : Integrable (fun x ↦ x i₀ • f x) (multivariateGaussian 0 S) :=
    integrable_eval_smul_of_contDiff_fderiv_poly_growth hf hfg i₀
  have hint_k : ∀ k : Fin d,
      Integrable (fun x ↦ fderiv ℝ f x (EuclideanSpace.single k 1)) (multivariateGaussian 0 S) :=
    fun k ↦ integrable_fderiv_apply_of_contDiff_fderiv_poly_growth hf hfg
      (EuclideanSpace.single k 1)
  have hint_g_j : ∀ j : Fin d,
      Integrable (fun z ↦ z j • g z) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    fun j ↦ integrable_eval_smul_of_contDiff_fderiv_poly_growth hg_cd hg_poly j
  have hint_k_std : ∀ k : Fin d,
      Integrable (fun z ↦ fderiv ℝ f (A z) (EuclideanSpace.single k 1))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun k ↦
    (hmap.symm ▸ hint_k k).comp_aemeasurable A.continuous.aemeasurable
  have hLHS :
      ∫ x, x i₀ • f x ∂(multivariateGaussian 0 S) =
        ∑ j : Fin d, B i₀ j • ∫ z, z j • g z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [← hmap, integral_map A.continuous.aemeasurable (hmap.symm ▸ hint_main.aestronglyMeasurable)]
    have hfun : (fun z ↦ (A z) i₀ • f (A z)) = fun z ↦ ∑ j : Fin d, B i₀ j • (z j • g z) := by
      ext z
      rw [Matrix.toEuclideanCLM_apply_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul]; rfl
    rw [hfun, integral_finsetSum Finset.univ (f := fun j z ↦ B i₀ j • (z j • g z))
      (fun j _ ↦ (hint_g_j j).smul (B i₀ j))]
    refine Finset.sum_congr rfl fun j _ ↦ integral_smul _ _
  have hIBP : ∀ j : Fin d,
      ∫ z, z j • g z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
        ∑ k : Fin d, B k j •
          ∫ z, fderiv ℝ f (A z) (EuclideanSpace.single k 1)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    intro j
    rw [integral_eval_smul_eq_integral_partial_stdGaussian hg_cd hg_poly j]
    have hderiv_exp : (fun z ↦ fderiv ℝ g z (EuclideanSpace.single j 1)) =
        fun z ↦ ∑ k : Fin d, B k j • fderiv ℝ f (A z) (EuclideanSpace.single k 1) := by
      ext z
      rw [hg_fderiv z, ContinuousLinearMap.comp_apply, toEuclideanCLM_single_eq_sum B j, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
    rw [hderiv_exp, integral_finsetSum Finset.univ
      (f := fun k z ↦ B k j • fderiv ℝ f (A z) (EuclideanSpace.single k 1))
      (fun k _ ↦ (hint_k_std k).smul (B k j))]
    exact Finset.sum_congr rfl fun k _ ↦ integral_smul _ _
  have hBBt : ∀ k : Fin d, ∑ j : Fin d, B i₀ j * B k j = S i₀ k := fun k ↦ by
    simpa [B, Matrix.mul_apply, Matrix.transpose_apply] using
      congrFun (congrFun hS.sqrt_mul_transpose_sqrt i₀) k
  rw [hLHS]
  simp_rw [hIBP, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul, hBBt k, ← hmap,
    integral_map A.continuous.aemeasurable (hmap.symm ▸ (hint_k k).aestronglyMeasurable)]

/-- **Proposition ** (`main.tex:629`): multivariate Gaussian integration by
parts for `f : EuclideanSpace ℝ (Fin d) → ℝ` under `multivariateGaussian 0 S`. -/
theorem integral_eval_mul_eq_sum_cov_integral_partial_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m)) (i₀ : Fin d) :
    ∫ x, x i₀ * f x ∂(multivariateGaussian 0 S) =
      ∑ k : Fin d, S i₀ k *
        ∫ x, fderiv ℝ f x (EuclideanSpace.single k 1) ∂(multivariateGaussian 0 S) := by
  simpa only [smul_eq_mul] using
    integral_eval_smul_eq_sum_cov_smul_integral_partial_multivariateGaussian hS hf hfg i₀

/-- **Proposition  (`HasLaw`, Banach-valued)**: for any random vector `X`
with law `multivariateGaussian 0 S`,
`∫ ω, X ω i₀ • f (X ω) ∂P = ∑ k, S i₀ k • ∫ ω, ∂_k f(X ω) ∂P`. -/
theorem integral_eval_smul_eq_sum_cov_smul_integral_partial_gaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X (multivariateGaussian 0 S) P)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m)) (i₀ : Fin d) :
    ∫ ω, X ω i₀ • f (X ω) ∂P =
      ∑ k : Fin d, S i₀ k • ∫ ω, fderiv ℝ f (X ω) (EuclideanSpace.single k 1) ∂P := by
  have hint_main := integrable_eval_smul_of_contDiff_fderiv_poly_growth
    (μ := multivariateGaussian 0 S) hf hfg i₀
  have hint_k : ∀ k : Fin d,
      Integrable (fun x ↦ fderiv ℝ f x (EuclideanSpace.single k 1)) (multivariateGaussian 0 S) :=
    fun k ↦ integrable_fderiv_apply_of_contDiff_fderiv_poly_growth hf hfg
      (EuclideanSpace.single k 1)
  rw [show ∫ ω, X ω i₀ • f (X ω) ∂P = ∫ x, x i₀ • f x ∂(multivariateGaussian 0 S) from
    hX.integral_comp hint_main.aestronglyMeasurable]
  simp_rw [show ∀ k, ∫ ω, fderiv ℝ f (X ω) (EuclideanSpace.single k 1) ∂P =
      ∫ x, fderiv ℝ f x (EuclideanSpace.single k 1) ∂(multivariateGaussian 0 S) from
    fun k ↦ hX.integral_comp (hint_k k).aestronglyMeasurable]
  exact integral_eval_smul_eq_sum_cov_smul_integral_partial_multivariateGaussian hS hf hfg i₀

/-- **Proposition  (`HasLaw`, real-valued)** (`main.tex:629`):
`∫ ω, X ω i₀ * f (X ω) ∂P = ∑ k, S i₀ k * ∫ ω, fderiv ℝ f (X ω) (EuclideanSpace.single k 1) ∂P`. -/
theorem integral_eval_mul_eq_sum_cov_integral_partial_gaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X (multivariateGaussian 0 S) P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m)) (i₀ : Fin d) :
    ∫ ω, X ω i₀ * f (X ω) ∂P =
      ∑ k : Fin d, S i₀ k * ∫ ω, fderiv ℝ f (X ω) (EuclideanSpace.single k 1) ∂P := by
  simpa only [smul_eq_mul] using
    integral_eval_smul_eq_sum_cov_smul_integral_partial_gaussian hS hX hf hfg i₀

/-- **Proposition  (`HasLaw`, complex-valued)**:
`∫ ω, (X ω i₀ : ℂ) * f (X ω) ∂P = ∑ k, (S i₀ k : ℂ) * ∫ ω, fderiv ℝ f (X ω) (e_k) ∂P`. -/
theorem integral_eval_mul_eq_sum_cov_integral_partial_complex_gaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X (multivariateGaussian 0 S) P)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ 1 f)
    (hfg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ m)) (i₀ : Fin d) :
    ∫ ω, (X ω i₀ : ℂ) * f (X ω) ∂P =
      ∑ k : Fin d, (S i₀ k : ℂ) * ∫ ω, fderiv ℝ f (X ω) (EuclideanSpace.single k 1) ∂P := by
  simpa only [Complex.real_smul] using
    integral_eval_smul_eq_sum_cov_smul_integral_partial_gaussian hS hX hf hfg i₀

end MultivariateGaussianIBP

section MatrixQuadraticCorollary

private lemma integrable_fderiv_real_mulVec_of_poly {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X (multivariateGaussian 0 S) P)
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hF : ContDiff ℝ 1 F)
    (hFg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖ ^ m)) (k : Fin d) :
    Integrable (fun ω ↦
      (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) *ᵥ (X ω).ofLp) P := by
  obtain ⟨C, m, hbound⟩ := hFg
  have hC := nonneg_of_fderiv_poly_bound hbound
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S
  let φ : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) := fun x ↦
    (fderiv ℝ F x (EuclideanSpace.single k 1)) *ᵥ x.ofLp
  have hcont_fd : Continuous (fun x ↦ fderiv ℝ F x (EuclideanSpace.single k 1)) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcont_φ : Continuous φ := continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
    (((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous).comp hcont_fd).mul
      (EuclideanSpace.proj j).continuous
  refine hX.integrable_comp (memLp_one_iff_integrable.1 <|
    memLp_of_continuous_norm_le_poly hcont_φ le_rfl (mul_nonneg (Nat.cast_nonneg d) hC)
      1 (m + 1) (fun x ↦ ?_) ENNReal.one_ne_top)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hek : ‖EuclideanSpace.single k (1 : ℝ)‖ ≤ 1 := by simp
  dsimp [φ, Matrix.mulVec, dotProduct]
  calc ‖∑ j : Fin d, (fderiv ℝ F x (EuclideanSpace.single k 1)) i j * x j‖
      ≤ ∑ j : Fin d, ‖(fderiv ℝ F x (EuclideanSpace.single k 1)) i j * x j‖ := norm_sum_le _ _
    _ = ∑ j : Fin d, ‖(fderiv ℝ F x (EuclideanSpace.single k 1)) i j‖ * |x j| := by
        simp only [norm_mul, Real.norm_eq_abs]
    _ ≤ ∑ _j : Fin d, (C * (1 + ‖x‖ ^ m)) * ‖x‖ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_
          (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j)
          (abs_nonneg _) (by positivity)
        calc ‖(fderiv ℝ F x (EuclideanSpace.single k 1)) i j‖
            ≤ ‖fderiv ℝ F x (EuclideanSpace.single k 1)‖ := Matrix.norm_apply_le_l2_opNorm _ i j
          _ ≤ ‖fderiv ℝ F x‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ := (fderiv ℝ F x).le_opNorm _
          _ ≤ C * (1 + ‖x‖ ^ m) * 1 := by gcongr; exact hbound x
          _ = C * (1 + ‖x‖ ^ m) := mul_one _
    _ ≤ 0 + (d : ℝ) * C * (‖x‖ + ‖x‖ ^ 1 + ‖x‖ ^ (m + 1)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [pow_succ ‖x‖ m]
        nlinarith [mul_nonneg (Nat.cast_nonneg d) hC, norm_nonneg x]

private lemma integrable_eval_mul_fderiv_real_entry_of_poly {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X (multivariateGaussian 0 S) P)
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hF : ContDiff ℝ 1 F)
    (hFg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖ ^ m))
    (k i j : Fin d) :
    Integrable (fun ω ↦ X ω j * (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) i j) P := by
  obtain ⟨C, m, hbound⟩ := hFg
  have hC := nonneg_of_fderiv_poly_bound hbound
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    x j * (fderiv ℝ F x (EuclideanSpace.single k 1)) i j
  have hcont_ψ : Continuous ψ := (EuclideanSpace.proj j).continuous.mul
    (((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous).comp
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  refine hX.integrable_comp (memLp_one_iff_integrable.1 <|
    memLp_of_continuous_norm_le_poly hcont_ψ le_rfl hC 1 (m + 1) (fun x ↦ ?_) ENNReal.one_ne_top)
  have hek : ‖EuclideanSpace.single k (1 : ℝ)‖ ≤ 1 := by simp
  dsimp only [ψ]
  rw [norm_mul]
  calc ‖x j‖ * ‖(fderiv ℝ F x (EuclideanSpace.single k 1)) i j‖
      ≤ ‖x‖ * ‖fderiv ℝ F x (EuclideanSpace.single k 1)‖ :=
        mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j)
          (Matrix.norm_apply_le_l2_opNorm _ i j) (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖x‖ * (‖fderiv ℝ F x‖ * ‖EuclideanSpace.single k (1 : ℝ)‖) := by
        gcongr; exact (fderiv ℝ F x).le_opNorm _
    _ ≤ ‖x‖ * (C * (1 + ‖x‖ ^ m) * 1) := by gcongr; exact hbound x
    _ ≤ 0 + C * (‖x‖ + ‖x‖ ^ 1 + ‖x‖ ^ (m + 1)) := by
        rw [pow_succ ‖x‖ m]; nlinarith [norm_nonneg x]

private lemma fderiv_real_proj_mul_entry_apply {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : ContDiff ℝ 1 F) (i j : Fin d) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y j * F y i j) x v =
      v j * F x i j + x j * (fderiv ℝ F x v) i j := by
  let uCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  let eCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ F y i j)
      (eCLM.comp (fderiv ℝ F x)) x :=
    eCLM.hasFDerivAt.comp x (hF.differentiable one_ne_zero x).hasFDerivAt
  have hprod : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y j * F y i j)
      (uCLM x • (eCLM.comp (fderiv ℝ F x)) + (F x i j) • uCLM) x :=
    uCLM.hasFDerivAt.mul hv
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, uCLM, eCLM,
    EuclideanSpace.coe_proj, LinearMap.coe_toContinuousLinearMap',
    Matrix.entryLinearMap_apply, smul_eq_mul]
  ring

private lemma real_proj_mul_entry_contDiff_poly {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : ContDiff ℝ 1 F)
    (hFg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖ ^ m))
    (i j : Fin d) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ x j * F x i j) ∧
      ∃ (C' : ℝ) (m' : ℕ), ∀ x,
        ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y j * F y i j) x‖ ≤
          C' * (1 + ‖x‖ ^ m') := by
  let uCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  let eCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  refine ⟨by simpa [uCLM, eCLM] using uCLM.contDiff.mul (eCLM.contDiff.comp hF), ?_⟩
  obtain ⟨C, m, hbound⟩ := hFg
  have hC := nonneg_of_fderiv_poly_bound hbound
  have hF_poly := fun x ↦ norm_le_of_norm_fderiv_le_poly (hF.differentiable one_ne_zero) hbound x
  refine ⟨‖F 0‖ + 4 * C, m + 1, fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun v ↦ ?_⟩
  rw [fderiv_real_proj_mul_entry_apply hF i j x v]
  have hvj : |v j| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  have hxj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have h1 : ‖x‖ ≤ 1 + ‖x‖ ^ (m + 1) := by
    rcases le_total ‖x‖ 1 with hx1 | hx1
    · linarith [pow_nonneg (norm_nonneg x) (m + 1)]
    · have : ‖x‖ ^ 1 ≤ ‖x‖ ^ (m + 1) := pow_le_pow_right₀ hx1 (by omega)
      linarith [pow_one ‖x‖]
  have hone : 1 ≤ 1 + ‖x‖ ^ (m + 1) := by linarith [pow_nonneg (norm_nonneg x) (m + 1)]
  have hFx_norm : |F x i j| ≤ (‖F 0‖ + 2 * C) * (1 + ‖x‖ ^ (m + 1)) := by
    calc |F x i j| = ‖F x i j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖F x‖ := Matrix.norm_apply_le_l2_opNorm _ i j
      _ ≤ ‖F 0‖ + C * (‖x‖ + ‖x‖ ^ (m + 1)) := hF_poly x
      _ ≤ (‖F 0‖ + 2 * C) * (1 + ‖x‖ ^ (m + 1)) := by
          nlinarith [norm_nonneg (F 0), pow_nonneg (norm_nonneg x) (m + 1)]
  have hdx_norm : |x j| * |((fderiv ℝ F x v) i j)| ≤ (2 * C) * (1 + ‖x‖ ^ (m + 1)) * ‖v‖ := by
    calc |x j| * |((fderiv ℝ F x v) i j)|
        = |x j| * ‖(fderiv ℝ F x v) i j‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖x‖ * ‖fderiv ℝ F x v‖ :=
          mul_le_mul hxj (Matrix.norm_apply_le_l2_opNorm _ i j) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖x‖ * (‖fderiv ℝ F x‖ * ‖v‖) := by gcongr; exact (fderiv ℝ F x).le_opNorm v
      _ ≤ ‖x‖ * (C * (1 + ‖x‖ ^ m) * ‖v‖) := by gcongr; exact hbound x
      _ = C * (‖x‖ + ‖x‖ ^ (m + 1)) * ‖v‖ := by rw [pow_succ]; ring
      _ ≤ (2 * C) * (1 + ‖x‖ ^ (m + 1)) * ‖v‖ := by
          have h2C : C * (‖x‖ + ‖x‖ ^ (m + 1)) ≤ (2 * C) * (1 + ‖x‖ ^ (m + 1)) := by
            nlinarith [pow_nonneg (norm_nonneg x) (m + 1)]
          exact mul_le_mul_of_nonneg_right h2C (norm_nonneg v)
  calc ‖v j * F x i j + x j * (fderiv ℝ F x v) i j‖
      ≤ |v j| * |F x i j| + |x j| * |((fderiv ℝ F x v) i j)| := by
        simpa only [Real.norm_eq_abs, abs_mul] using
          norm_add_le (v j * F x i j) (x j * (fderiv ℝ F x v) i j)
    _ ≤ ‖v‖ * ((‖F 0‖ + 2 * C) * (1 + ‖x‖ ^ (m + 1))) +
          (2 * C) * (1 + ‖x‖ ^ (m + 1)) * ‖v‖ := by gcongr
    _ = (‖F 0‖ + 4 * C) * (1 + ‖x‖ ^ (m + 1)) * ‖v‖ := by ring

/-- **Corollary ** (`main.tex:633–644`, `ℝ`-valued): for `X ~ N(0, S)` and
`F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ` `C^1` with polynomially growing
Fréchet derivative,
`E[Xᵀ F(X) X] = Tr(S E[F(X)]) + ∑ k, (S *ᵥ E[(∂_k F)(X) *ᵥ X]) k`. -/
theorem integral_dotProduct_matrix_mulVec_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X (multivariateGaussian 0 S) P)
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hF : ContDiff ℝ 1 F)
    (hFg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖ ^ m)) :
    ∫ ω, (X ω).ofLp ⬝ᵥ F (X ω) *ᵥ (X ω).ofLp ∂P =
      (S * ∫ ω, F (X ω) ∂P).trace +
        ∑ k : Fin d,
          (S *ᵥ ∫ ω, (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) *ᵥ (X ω).ofLp ∂P) k := by
  have hS_sym : ∀ i k : Fin d, S i k = S k i := fun i k ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian.eq k) i
  have hg_props := fun i j ↦ real_proj_mul_entry_contDiff_poly hF hFg i j
  have hquad_exp : ∀ x : EuclideanSpace ℝ (Fin d),
      x.ofLp ⬝ᵥ F x *ᵥ x.ofLp = ∑ i : Fin d, ∑ j : Fin d, x i * (x j * F x i j) := by
    intro x
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_ij : ∀ i j : Fin d, Integrable (fun ω ↦ X ω i * (X ω j * F (X ω) i j)) P :=
    fun i j ↦ by
      simpa only [smul_eq_mul] using integrable_eval_smul_comp_of_contDiff_fderiv_poly_growth hX
        (hg_props i j).1 (hg_props i j).2 i
  have hF_int : Integrable (fun ω ↦ F (X ω)) P :=
    integrable_comp_of_contDiff_fderiv_poly_growth hX hF hFg
  have hF_ij_int : ∀ i j : Fin d, Integrable (fun ω ↦ F (X ω) i j) P := fun i j ↦
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.integrable_comp hF_int
  have hd_mulVec_int := fun k ↦ integrable_fderiv_real_mulVec_of_poly hX hF hFg k
  have hd_ij_int := fun k i j ↦ integrable_eval_mul_fderiv_real_entry_of_poly hX hF hFg k i j
  have hLHS :
      ∫ ω, (X ω).ofLp ⬝ᵥ F (X ω) *ᵥ (X ω).ofLp ∂P =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, S i k *
          ∫ ω, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y j * F y i j) (X ω)
            (EuclideanSpace.single k 1) ∂P := by
    simp_rw [hquad_exp]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    exact Finset.sum_congr rfl fun j _ ↦
      integral_eval_mul_eq_sum_cov_integral_partial_gaussian hS hX
        (hg_props i j).1 (hg_props i j).2 i
  have hsplit : ∀ i j k : Fin d,
      ∫ ω, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y j * F y i j) (X ω)
          (EuclideanSpace.single k 1) ∂P =
        ∫ ω, (if j = k then (1 : ℝ) else 0) * F (X ω) i j ∂P +
          ∫ ω, X ω j * (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) i j ∂P := by
    intro i j k
    have hfun : (fun ω ↦ fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y j * F y i j) (X ω)
          (EuclideanSpace.single k 1)) =
        fun ω ↦ (if j = k then (1 : ℝ) else 0) * F (X ω) i j +
          X ω j * (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) i j := by
      ext ω
      rw [fderiv_real_proj_mul_entry_apply hF i j (X ω) (EuclideanSpace.single k 1)]
      simp
    rw [hfun]
    exact integral_add ((hF_ij_int i j).const_mul _) (hd_ij_int k i j)
  have hterm1 :
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          S i k * ∫ ω, (if j = k then (1 : ℝ) else 0) * F (X ω) i j ∂P =
        (S * ∫ ω, F (X ω) ∂P).trace := by
    have hinner : ∀ i k : Fin d,
        ∑ j : Fin d, S i k * ∫ ω, (if j = k then (1 : ℝ) else 0) * F (X ω) i j ∂P =
          S i k * (∫ ω, F (X ω) ∂P) i k := by
      intro i k
      rw [← Finset.mul_sum]
      congr 1
      have hsum_k : ∑ j : Fin d, (∫ ω, (if j = k then (1 : ℝ) else 0) * F (X ω) i j ∂P) =
          ∫ ω, F (X ω) i k ∂P :=
        (Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (by simp)).trans (by simp)
      rw [hsum_k]
      simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply] using
        (Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap.integral_comp_comm hF_int
    calc ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            S i k * ∫ ω, (if j = k then (1 : ℝ) else 0) * F (X ω) i j ∂P
        = ∑ i : Fin d, ∑ k : Fin d, S i k * (∫ ω, F (X ω) ∂P) i k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ hinner i k
      _ = ∑ k : Fin d, ∑ i : Fin d, S k i * (∫ ω, F (X ω) ∂P) i k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [hS_sym i k]
      _ = (S * ∫ ω, F (X ω) ∂P).trace := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hterm2 :
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          S i k * ∫ ω, X ω j * (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) i j ∂P =
        ∑ k : Fin d,
          (S *ᵥ ∫ ω, (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) *ᵥ (X ω).ofLp ∂P) k := by
    calc ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            S i k * ∫ ω, X ω j * (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) i j ∂P
        = ∑ k : Fin d, ∑ i : Fin d, S k i *
            ∑ j : Fin d, ∫ ω, X ω j * (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) i j ∂P := by
          rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum, hS_sym i k]
      _ = ∑ k : Fin d, (S *ᵥ ∫ ω, (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) *ᵥ
            (X ω).ofLp ∂P) k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ congrArg (S k i * ·) ?_
          rw [← integral_finsetSum Finset.univ fun j _ ↦ hd_ij_int k i j]
          have hmv : (fun ω ↦ ∑ j : Fin d, X ω j *
                (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) i j) =
              fun ω ↦ ((fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) *ᵥ (X ω).ofLp) i := by
            ext ω; simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          rw [hmv]
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).integral_comp_comm
            (hd_mulVec_int k)
  rw [hLHS]
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  rw [hterm1, hterm2]

private def matrixMapReCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.map Complex.re
      map_add' := fun _ _ ↦ by ext _ _; simp
      map_smul' := fun _ _ ↦ by ext _ _; simp }

private def matrixMapImCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.map Complex.im
      map_add' := fun _ _ ↦ by ext _ _; simp
      map_smul' := fun _ _ ↦ by ext _ _; simp }

private def vecMapReCLM (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ Complex.reCLM.comp (ContinuousLinearMap.proj i)

private def vecMapImCLM (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ Complex.imCLM.comp (ContinuousLinearMap.proj i)

private lemma integrable_fderiv_complex_mulVec_of_poly {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X (multivariateGaussian 0 S) P)
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℂ} (hF : ContDiff ℝ 1 F)
    (hFg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖ ^ m)) (k : Fin d) :
    Integrable (fun ω ↦
      (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) *ᵥ (fun i ↦ (X ω i : ℂ))) P := by
  obtain ⟨C, m, hbound⟩ := hFg
  have hC := nonneg_of_fderiv_poly_bound hbound
  let φ : EuclideanSpace ℝ (Fin d) → (Fin d → ℂ) := fun x ↦
    (fderiv ℝ F x (EuclideanSpace.single k 1)) *ᵥ (fun i ↦ (x i : ℂ))
  have hcont_fd : Continuous (fun x ↦ fderiv ℝ F x (EuclideanSpace.single k 1)) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcont_φ : Continuous φ := continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
    (((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.continuous).comp hcont_fd).mul
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous)
  refine hX.integrable_comp (memLp_one_iff_integrable.1 <|
    memLp_of_continuous_norm_le_poly hcont_φ le_rfl (mul_nonneg (Nat.cast_nonneg d) hC)
      1 (m + 1) (fun x ↦ ?_) ENNReal.one_ne_top)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hek : ‖EuclideanSpace.single k (1 : ℝ)‖ ≤ 1 := by simp
  dsimp [φ, Matrix.mulVec, dotProduct]
  calc ‖∑ j : Fin d, (fderiv ℝ F x (EuclideanSpace.single k 1)) i j * (x j : ℂ)‖
      ≤ ∑ j : Fin d, ‖(fderiv ℝ F x (EuclideanSpace.single k 1)) i j * (x j : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ j : Fin d, ‖(fderiv ℝ F x (EuclideanSpace.single k 1)) i j‖ * |x j| := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ _j : Fin d, (C * (1 + ‖x‖ ^ m)) * ‖x‖ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_
          (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j)
          (abs_nonneg _) (by positivity)
        calc ‖(fderiv ℝ F x (EuclideanSpace.single k 1)) i j‖
            ≤ ‖fderiv ℝ F x (EuclideanSpace.single k 1)‖ := Matrix.norm_apply_le_l2_opNorm _ i j
          _ ≤ ‖fderiv ℝ F x‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ := (fderiv ℝ F x).le_opNorm _
          _ ≤ C * (1 + ‖x‖ ^ m) * 1 := by gcongr; exact hbound x
          _ = C * (1 + ‖x‖ ^ m) := mul_one _
    _ ≤ 0 + (d : ℝ) * C * (‖x‖ + ‖x‖ ^ 1 + ‖x‖ ^ (m + 1)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [pow_succ ‖x‖ m]
        nlinarith [mul_nonneg (Nat.cast_nonneg d) hC, norm_nonneg x]

private lemma integrable_dotProduct_matrix_mulVec_of_poly {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X (multivariateGaussian 0 S) P)
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hF : ContDiff ℝ 1 F)
    (hFg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖ ^ m)) :
    Integrable (fun ω ↦ (X ω).ofLp ⬝ᵥ F (X ω) *ᵥ (X ω).ofLp) P := by
  have hg := fun i j ↦ real_proj_mul_entry_contDiff_poly hF hFg i j
  have hquad : (fun ω ↦ (X ω).ofLp ⬝ᵥ F (X ω) *ᵥ (X ω).ofLp) =
      fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, X ω i * (X ω j * F (X ω) i j) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  simpa only [smul_eq_mul] using
    integrable_eval_smul_comp_of_contDiff_fderiv_poly_growth hX (hg i j).1 (hg i j).2 i

/-- **Corollary ** (`main.tex:633–644`, `ℂ`-valued): for `X ~ N(0, S)` and
`F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℂ` `C^1` with polynomially growing
Fréchet derivative,
`E[Xᵀ F(X) X] = Tr(S E[F(X)]) + ∑ k, (S *ᵥ E[(∂_k F)(X) *ᵥ X]) k`. -/
theorem integral_dotProduct_matrix_mulVec_complex_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X (multivariateGaussian 0 S) P)
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℂ} (hF : ContDiff ℝ 1 F)
    (hFg : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖ ^ m)) :
    ∫ ω, (fun i ↦ (X ω i : ℂ)) ⬝ᵥ F (X ω) *ᵥ (fun i ↦ (X ω i : ℂ)) ∂P =
      (S.map Complex.ofReal * ∫ ω, F (X ω) ∂P).trace +
        ∑ k : Fin d,
          (S.map Complex.ofReal *ᵥ
            ∫ ω, (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) *ᵥ
              (fun i ↦ (X ω i : ℂ)) ∂P) k := by
  let reMat := matrixMapReCLM d
  let imMat := matrixMapImCLM d
  let Fre : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun x ↦ reMat (F x)
  let Fim : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun x ↦ imMat (F x)
  have hFre_cd : ContDiff ℝ 1 Fre := reMat.contDiff.comp hF
  have hFim_cd : ContDiff ℝ 1 Fim := imMat.contDiff.comp hF
  obtain ⟨C, m, hbound⟩ := hFg
  have hpoly_map : ∀ (L : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℝ),
      ∃ (C' : ℝ) (m' : ℕ), ∀ x, ‖fderiv ℝ (fun y ↦ L (F y)) x‖ ≤ C' * (1 + ‖x‖ ^ m') :=
    fun L ↦ ⟨‖L‖ * C, m, fun x ↦ by
      have hfd : fderiv ℝ (fun y ↦ L (F y)) x = L.comp (fderiv ℝ F x) :=
        (L.hasFDerivAt.comp x (hF.differentiable one_ne_zero x).hasFDerivAt).fderiv
      rw [hfd]
      calc ‖L.comp (fderiv ℝ F x)‖ ≤ ‖L‖ * ‖fderiv ℝ F x‖ := L.opNorm_comp_le _
        _ ≤ ‖L‖ * (C * (1 + ‖x‖ ^ m)) := by gcongr; exact hbound x
        _ = ‖L‖ * C * (1 + ‖x‖ ^ m) := by ring⟩
  have hFre_poly := hpoly_map reMat
  have hFim_poly := hpoly_map imMat
  have hF_int : Integrable (fun ω ↦ F (X ω)) P :=
    integrable_comp_of_contDiff_fderiv_poly_growth hX hF ⟨C, m, hbound⟩
  have hq_re_int := integrable_dotProduct_matrix_mulVec_of_poly hX hFre_cd hFre_poly
  have hq_im_int := integrable_dotProduct_matrix_mulVec_of_poly hX hFim_cd hFim_poly
  have hd_int := fun k ↦ integrable_fderiv_complex_mulVec_of_poly hX hF ⟨C, m, hbound⟩ k
  have hLHS :
      ∫ ω, (fun i ↦ (X ω i : ℂ)) ⬝ᵥ F (X ω) *ᵥ (fun i ↦ (X ω i : ℂ)) ∂P =
        ((∫ ω, (X ω).ofLp ⬝ᵥ Fre (X ω) *ᵥ (X ω).ofLp ∂P : ℝ) : ℂ) +
          Complex.I * ((∫ ω, (X ω).ofLp ⬝ᵥ Fim (X ω) *ᵥ (X ω).ofLp ∂P : ℝ) : ℂ) := by
    have hdecomp :
        (fun ω ↦ (fun i ↦ (X ω i : ℂ)) ⬝ᵥ F (X ω) *ᵥ (fun i ↦ (X ω i : ℂ))) =
          fun ω ↦ (((X ω).ofLp ⬝ᵥ Fre (X ω) *ᵥ (X ω).ofLp : ℝ) : ℂ) +
            Complex.I * (((X ω).ofLp ⬝ᵥ Fim (X ω) *ᵥ (X ω).ofLp : ℝ) : ℂ) := by
      ext ω
      simp only [dotProduct, Matrix.mulVec, Fre, Fim, reMat, imMat, matrixMapReCLM,
        matrixMapImCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsplit : F (X ω) i j =
          ((F (X ω) i j).re : ℂ) + Complex.I * ((F (X ω) i j).im : ℂ) := by
        simpa [mul_comm] using (Complex.re_add_im (F (X ω) i j)).symm
      conv_lhs => rw [hsplit]
      ring
    have hre_ofReal : ∫ ω, (((X ω).ofLp ⬝ᵥ Fre (X ω) *ᵥ (X ω).ofLp : ℝ) : ℂ) ∂P =
        ((∫ ω, (X ω).ofLp ⬝ᵥ Fre (X ω) *ᵥ (X ω).ofLp ∂P : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hq_re_int
    have him_ofReal : ∫ ω, (((X ω).ofLp ⬝ᵥ Fim (X ω) *ᵥ (X ω).ofLp : ℝ) : ℂ) ∂P =
        ((∫ ω, (X ω).ofLp ⬝ᵥ Fim (X ω) *ᵥ (X ω).ofLp ∂P : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hq_im_int
    rw [hdecomp,
      integral_add (f := fun ω ↦ (((X ω).ofLp ⬝ᵥ Fre (X ω) *ᵥ (X ω).ofLp : ℝ) : ℂ))
        (g := fun ω ↦ Complex.I * (((X ω).ofLp ⬝ᵥ Fim (X ω) *ᵥ (X ω).ofLp : ℝ) : ℂ))
        hq_re_int.ofReal (hq_im_int.ofReal.const_mul Complex.I),
      integral_const_mul, hre_ofReal, him_ofReal]
  have htr :
      (S.map Complex.ofReal * ∫ ω, F (X ω) ∂P).trace =
        (((S * ∫ ω, Fre (X ω) ∂P).trace : ℝ) : ℂ) +
          Complex.I * (((S * ∫ ω, Fim (X ω) ∂P).trace : ℝ) : ℂ) := by
    have hre_int : ∫ ω, Fre (X ω) ∂P = reMat (∫ ω, F (X ω) ∂P) :=
      reMat.integral_comp_comm hF_int
    have him_int : ∫ ω, Fim (X ω) ∂P = imMat (∫ ω, F (X ω) ∂P) :=
      imMat.integral_comp_comm hF_int
    rw [hre_int, him_int]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, reMat, imMat, matrixMapReCLM,
      matrixMapImCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsplit : (∫ ω, F (X ω) ∂P) j i =
        (((∫ ω, F (X ω) ∂P) j i).re : ℂ) + Complex.I * (((∫ ω, F (X ω) ∂P) j i).im : ℂ) := by
      simpa [mul_comm] using (Complex.re_add_im ((∫ ω, F (X ω) ∂P) j i)).symm
    conv_lhs => rw [hsplit]
    ring
  have hder :
      ∑ k : Fin d,
          (S.map Complex.ofReal *ᵥ
            ∫ ω, (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) *ᵥ
              (fun i ↦ (X ω i : ℂ)) ∂P) k =
        (∑ k : Fin d,
            ((S *ᵥ ∫ ω, (fderiv ℝ Fre (X ω) (EuclideanSpace.single k 1)) *ᵥ
              (X ω).ofLp ∂P) k : ℂ)) +
          Complex.I * ∑ k : Fin d,
            ((S *ᵥ ∫ ω, (fderiv ℝ Fim (X ω) (EuclideanSpace.single k 1)) *ᵥ
              (X ω).ofLp ∂P) k : ℂ) := by
    have hre_vec : ∀ k : Fin d,
        vecMapReCLM d (∫ ω, (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) *ᵥ
            (fun i ↦ (X ω i : ℂ)) ∂P) =
          ∫ ω, (fderiv ℝ Fre (X ω) (EuclideanSpace.single k 1)) *ᵥ (X ω).ofLp ∂P := by
      intro k
      rw [← (vecMapReCLM d).integral_comp_comm (hd_int k)]
      congr 1; ext ω i
      have hfd : fderiv ℝ Fre (X ω) = reMat.comp (fderiv ℝ F (X ω)) :=
        (reMat.hasFDerivAt.comp (X ω) (hF.differentiable one_ne_zero (X ω)).hasFDerivAt).fderiv
      simp [vecMapReCLM, hfd, Matrix.mulVec, dotProduct, reMat, matrixMapReCLM]
    have him_vec : ∀ k : Fin d,
        vecMapImCLM d (∫ ω, (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) *ᵥ
            (fun i ↦ (X ω i : ℂ)) ∂P) =
          ∫ ω, (fderiv ℝ Fim (X ω) (EuclideanSpace.single k 1)) *ᵥ (X ω).ofLp ∂P := by
      intro k
      rw [← (vecMapImCLM d).integral_comp_comm (hd_int k)]
      congr 1; ext ω i
      have hfd : fderiv ℝ Fim (X ω) = imMat.comp (fderiv ℝ F (X ω)) :=
        (imMat.hasFDerivAt.comp (X ω) (hF.differentiable one_ne_zero (X ω)).hasFDerivAt).fderiv
      simp [vecMapImCLM, hfd, Matrix.mulVec, dotProduct, imMat, matrixMapImCLM]
    simp_rw [← hre_vec, ← him_vec]
    simp only [Matrix.mulVec, dotProduct, vecMapReCLM, vecMapImCLM, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    set z : ℂ := (∫ ω, (fderiv ℝ F (X ω) (EuclideanSpace.single k 1)) *ᵥ
      (fun j ↦ (X ω j : ℂ)) ∂P) i
    have hsplit : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
      simpa [mul_comm] using (Complex.re_add_im z).symm
    conv_lhs => rw [hsplit]
    ring
  rw [hLHS, htr, hder,
    integral_dotProduct_matrix_mulVec_gaussian hS hX hFre_cd hFre_poly,
    integral_dotProduct_matrix_mulVec_gaussian hS hX hFim_cd hFim_poly]
  push_cast
  ring

end MatrixQuadraticCorollary

section NonVacuity

private lemma posDef_fin_two_nondiag :
    (Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1)).PosDef := by
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1)
  change S.PosDef
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  · have hsum : star v ⬝ᵥ S *ᵥ v = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, S,
        Matrix.of_apply]
      norm_num; ring
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hv (funext fun i ↦ by fin_cases i <;> simp [hcon])
    rw [hsum]
    rcases hne with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]

private lemma map_neg_multivariateGaussian {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin d) ↦ -x) =
      multivariateGaussian 0 S := by
  let negIso : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ -x, invFun := fun x ↦ -x, left_inv := neg_neg, right_inv := neg_neg,
      map_add' := neg_add, map_smul' := fun r x ↦ (smul_neg r x).symm, norm_map' := norm_neg }
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map A = multivariateGaussian 0 S :=
    (TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S).symm
  have hcomm : (fun x : EuclideanSpace ℝ (Fin d) ↦ -x) ∘ A = A ∘ negIso := by
    ext x i; simp [negIso]
  rw [← hmap, Measure.map_map continuous_neg.measurable A.continuous.measurable,
    hcomm, ← Measure.map_map A.continuous.measurable negIso.continuous.measurable,
    stdGaussian_map negIso]

private lemma integral_eq_zero_of_odd_multivariateGaussian {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hodd : ∀ x, φ (-x) = -φ x) (hmeas : AEStronglyMeasurable φ (multivariateGaussian 0 S)) :
    ∫ x, φ x ∂(multivariateGaussian 0 S) = 0 := by
  have hneg : ∫ x, φ x ∂(multivariateGaussian 0 S) =
      -∫ x, φ x ∂(multivariateGaussian 0 S) := by
    calc ∫ x, φ x ∂(multivariateGaussian 0 S)
        = ∫ x, φ x ∂((multivariateGaussian 0 S).map fun y ↦ -y) := by
          rw [map_neg_multivariateGaussian]
      _ = ∫ x, φ (-x) ∂(multivariateGaussian 0 S) :=
          integral_map continuous_neg.aemeasurable
            ((map_neg_multivariateGaussian S).symm ▸ hmeas)
      _ = ∫ x, -φ x ∂(multivariateGaussian 0 S) :=
          integral_congr_ae (.of_forall fun x ↦ hodd x)
      _ = -∫ x, φ x ∂(multivariateGaussian 0 S) := integral_neg _
  linarith

private lemma witness_scalar_contDiff :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 0 * x 1 + x 1 + 1) := by
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  exact (((e0.contDiff.pow 2).add (e0.contDiff.mul e1.contDiff)).add e1.contDiff).add
    contDiff_const

private lemma witness_scalar_fderiv (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 0 * y 1 + y 1 + 1) x =
      (2 * x 0 + x 1) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (x 0 + 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) e0 x := e0.hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) e1 x := e1.hasFDerivAt
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 0 * y 1 + y 1 + 1)
      (((2 • x 0 ^ (2 - 1)) • e0 + (x 0 • e1 + x 1 • e0) + e1) + 0) x :=
    ((((h0.pow 2).add (h0.mul h1)).add h1).add (hasFDerivAt_const _ x))
  rw [hfd.fderiv]
  ext v; simp [e0, e1, smul_eq_mul]; ring

private lemma witness_scalar_poly_bound :
    ∃ (C : ℝ) (m : ℕ), ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 0 * y 1 + y 1 + 1) x‖ ≤
        C * (1 + ‖x‖ ^ m) := by
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have he0 : ‖e0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa only [e0, EuclideanSpace.coe_proj, Real.norm_eq_abs, one_mul] using
      PiLp.norm_apply_le v 0
  have he1 : ‖e1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa only [e1, EuclideanSpace.coe_proj, Real.norm_eq_abs, one_mul] using
      PiLp.norm_apply_le v 1
  refine ⟨4, 1, fun x ↦ ?_⟩
  rw [witness_scalar_fderiv x, pow_one]
  have hx0 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
  have hx1 : ‖x 1‖ ≤ ‖x‖ := PiLp.norm_apply_le x 1
  have h201 : ‖2 * x 0 + x 1‖ ≤ 3 * ‖x‖ := by
    calc ‖2 * x 0 + x 1‖ ≤ ‖2 * x 0‖ + ‖x 1‖ := norm_add_le _ _
      _ = 2 * ‖x 0‖ + ‖x 1‖ := by rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ 3 * ‖x‖ := by linarith
  have hx01 : ‖x 0 + 1‖ ≤ ‖x‖ + 1 :=
    (norm_add_le _ _).trans (by simpa [norm_one] using hx0)
  change ‖(2 * x 0 + x 1) • e0 + (x 0 + 1) • e1‖ ≤ 4 * (1 + ‖x‖)
  calc ‖(2 * x 0 + x 1) • e0 + (x 0 + 1) • e1‖
      ≤ ‖(2 * x 0 + x 1) • e0‖ + ‖(x 0 + 1) • e1‖ := norm_add_le _ _
    _ ≤ ‖2 * x 0 + x 1‖ * 1 + ‖x 0 + 1‖ * 1 := by
          rw [norm_smul, norm_smul]
          gcongr
    _ ≤ 4 * (1 + ‖x‖) := by linarith [norm_nonneg x]

private lemma stein_fin_two_scalar_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + x 0 * x 1 + x 1 + 1
    S.PosDef ∧ S 0 1 ≠ 0 ∧
      ∫ x, x 0 * f x ∂(multivariateGaussian 0 S) = 1 ∧
      (∑ k : Fin 2, S 0 k *
        ∫ x, fderiv ℝ f x (EuclideanSpace.single k 1) ∂(multivariateGaussian 0 S)) = 1 := by
  intro S f
  have hS_pd : S.PosDef := posDef_fin_two_nondiag
  have hS_psd : S.PosSemidef := hS_pd.posSemidef
  have hS01 : S 0 1 ≠ 0 := by simp [S]
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S
  have hm_proj : ∀ i : Fin 2, ∀ p ≠ ∞,
      MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) p μ := fun i p hp ↦ by
    simpa only [smul_eq_mul, mul_one] using
      memLp_eval_smul_of_contDiff_fderiv_poly_growth (E := ℝ) (μ := μ)
        (f := fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) contDiff_const
        ⟨0, 0, fun _ ↦ by simp⟩ i hp
  have h_eval_mean : ∀ i : Fin 2, ∫ x : EuclideanSpace ℝ (Fin 2), x i ∂μ = 0 := fun i ↦ by
    simpa only [μ, PiLp.zero_apply] using
      TauCeti.Probability.integral_eval_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) S i
  have h_x0_x1 : ∫ x : EuclideanSpace ℝ (Fin 2), x 0 * x 1 ∂μ = 1 := by
    have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
      hS_psd 0 1
    rw [covariance_eq_sub (hm_proj 0 2 (by simp)) (hm_proj 1 2 (by simp)),
      h_eval_mean 0, h_eval_mean 1] at hcov
    simpa [S] using hcov
  have hf_LHS : ∫ x, x 0 * f x ∂μ = 1 := by
    let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let e1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 * (x 0 ^ 2 + x 0 * x 1 + 1)
    have hφ_cont : Continuous φ :=
      e0.continuous.mul (((e0.continuous.pow 2).add (e0.continuous.mul e1.continuous)).add
        continuous_const)
    have hφ_zero : ∫ x, φ x ∂μ = 0 := integral_eq_zero_of_odd_multivariateGaussian S
      (fun x ↦ by
        change (-x).ofLp 0 * ((-x).ofLp 0 ^ 2 + (-x).ofLp 0 * (-x).ofLp 1 + 1) =
          -(x.ofLp 0 * (x.ofLp 0 ^ 2 + x.ofLp 0 * x.ofLp 1 + 1))
        simp only [WithLp.ofLp_neg, Pi.neg_apply]
        ring)
      hφ_cont.aestronglyMeasurable
    have hx01_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1) μ :=
      (hm_proj 0 2 (by simp)).integrable_mul (hm_proj 1 2 (by simp))
    have hmain : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * f x) μ := by
      simpa only [smul_eq_mul] using
        integrable_eval_smul_of_contDiff_fderiv_poly_growth witness_scalar_contDiff
          witness_scalar_poly_bound (μ := μ) 0
    have hφ_int : Integrable φ μ := by
      convert hmain.sub hx01_int using 1; ext x; simp only [Pi.sub_apply, f, φ]; ring
    have hsplit : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * f x) =
        fun x ↦ φ x + x 0 * x 1 := by ext x; simp only [f, φ]; ring
    rw [hsplit, integral_add hφ_int hx01_int, hφ_zero, zero_add, h_x0_x1]
  have hf_RHS :
      (∑ k : Fin 2, S 0 k * ∫ x, fderiv ℝ f x (EuclideanSpace.single k 1) ∂μ) = 1 := by
    have hstein := integral_eval_mul_eq_sum_cov_integral_partial_gaussian
      hS_psd (HasLaw.id (μ := μ)) witness_scalar_contDiff witness_scalar_poly_bound 0
    exact hstein.symm.trans hf_LHS
  exact ⟨hS_pd, hS01, hf_LHS, hf_RHS⟩

private lemma stein_fin_two_matrix_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1)
    let F : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
      (x 0 ^ 2) • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) +
        Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∨ j = 1 then (1 : ℝ) else 0)
    ∫ x, x.ofLp ⬝ᵥ F x *ᵥ x.ofLp ∂(multivariateGaussian 0 S) = 17 ∧
      (S * ∫ x, F x ∂(multivariateGaussian 0 S)).trace +
        ∑ k : Fin 2,
          (S *ᵥ ∫ x, (fderiv ℝ F x (EuclideanSpace.single k 1)) *ᵥ x.ofLp
            ∂(multivariateGaussian 0 S)) k = 17 := by
  intro S F
  have hS_psd : S.PosSemidef := posDef_fin_two_nondiag.posSemidef
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hm_proj : ∀ i : Fin 2, ∀ p ≠ ∞,
      MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) p μ := fun i p hp ↦ by
    simpa only [smul_eq_mul, mul_one] using
      memLp_eval_smul_of_contDiff_fderiv_poly_growth (E := ℝ) (μ := μ)
        (f := fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) contDiff_const
        ⟨0, 0, fun _ ↦ by simp⟩ i hp
  have h_eval_mean : ∀ i : Fin 2, ∫ x : EuclideanSpace ℝ (Fin 2), x i ∂μ = 0 := fun i ↦ by
    simpa only [μ, PiLp.zero_apply] using
      TauCeti.Probability.integral_eval_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) S i
  have h_law : ∀ i : Fin 2, MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) μ
      (gaussianReal 0 (2 : ℝ≥0)) := fun i ↦ by
    have hSii : (S i i).toNNReal = 2 := by fin_cases i <;> simp [S]
    simpa only [μ, PiLp.zero_apply, hSii] using
      measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
        hS_psd (i := i)
  have h_sq : ∀ i : Fin 2, ∫ x : EuclideanSpace ℝ (Fin 2), x i ^ 2 ∂μ = 2 := fun i ↦ by
    have hcomp := (h_law i).hasLaw.integral_comp (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)
    change ∫ x : EuclideanSpace ℝ (Fin 2), x i ^ 2 ∂μ = ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 2 at hcomp
    rw [hcomp]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 2
  have h_x0_four : ∫ x : EuclideanSpace ℝ (Fin 2), x 0 ^ 4 ∂μ = 12 := by
    have hcomp := (h_law 0).hasLaw.integral_comp (f := fun y : ℝ ↦ y ^ 4) (by fun_prop)
    change ∫ x : EuclideanSpace ℝ (Fin 2), x 0 ^ 4 ∂μ = ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 2 at hcomp
    rw [hcomp]
    have h := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 2
    norm_num at h
    exact h
  have h_x0_x1 : ∫ x : EuclideanSpace ℝ (Fin 2), x 0 * x 1 ∂μ = 1 := by
    have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
      hS_psd 0 1
    rw [covariance_eq_sub (hm_proj 0 2 (by simp)) (hm_proj 1 2 (by simp)),
      h_eval_mean 0, h_eval_mean 1] at hcov
    simpa [S] using hcov
  have he0_norm : ‖e0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa only [e0, EuclideanSpace.coe_proj, Real.norm_eq_abs, one_mul] using
      PiLp.norm_apply_le v 0
  let E₀₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  let C₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∨ j = 1 then (1 : ℝ) else 0)
  have hF_cd : ContDiff ℝ 1 F :=
    ((e0.contDiff.pow 2).smul contDiff_const).add contDiff_const
  have hF_fd : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ F x = ((2 * x 0) • e0).smulRight E₀₀ := fun x ↦ by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
        ((2 * x 0) • e0) x :=
      ((e0.hasFDerivAt (x := x)).pow 2).congr_fderiv (by ext v; simp [e0, two_mul])
    exact ((h0.smul_const E₀₀).add_const C₀).fderiv
  have hF_poly : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖ ^ m) := by
    refine ⟨2 * ‖E₀₀‖, 1, fun x ↦ ?_⟩
    rw [hF_fd x, ContinuousLinearMap.norm_smulRight_apply, norm_smul, pow_one]
    have h2x : ‖2 * x 0‖ ≤ 2 * ‖x‖ := by
      rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
      linarith [PiLp.norm_apply_le x 0]
    have h1 : ‖2 * x 0‖ * ‖e0‖ ≤ 2 * (1 + ‖x‖) := by
      have h := mul_le_mul h2x he0_norm (norm_nonneg _) (by positivity)
      linarith [norm_nonneg x]
    calc ‖2 * x 0‖ * ‖e0‖ * ‖E₀₀‖
        ≤ 2 * (1 + ‖x‖) * ‖E₀₀‖ := by gcongr
      _ = 2 * ‖E₀₀‖ * (1 + ‖x‖) := by ring
  have hF_LHS : ∫ x, x.ofLp ⬝ᵥ F x *ᵥ x.ofLp ∂μ = 17 := by
    have hpoly : ∀ x : EuclideanSpace ℝ (Fin 2),
        x.ofLp ⬝ᵥ F x *ᵥ x.ofLp = x 0 ^ 4 + x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 := fun x ↦ by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, F, Matrix.add_apply,
        Matrix.smul_apply, Matrix.single_apply, Matrix.of_apply, smul_eq_mul]
      norm_num; ring
    have h4 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 4) μ := by
      refine ((hm_proj 0 4 (by simp)).integrable_norm_pow (by norm_num)).congr
        (.of_forall fun x ↦ ?_)
      simp only [Real.norm_eq_abs]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    have h20 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2) μ :=
      (hm_proj 0 2 (by simp)).integrable_sq
    have h21 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2) μ :=
      (hm_proj 1 2 (by simp)).integrable_sq
    have h01 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1) μ :=
      (hm_proj 0 2 (by simp)).integrable_mul (hm_proj 1 2 (by simp))
    simp_rw [hpoly]
    have hint1 : ∫ x, x 0 ^ 4 + x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 ∂μ =
        (∫ x, x 0 ^ 4 + x 0 ^ 2 + x 0 * x 1 ∂μ) + ∫ x, x 1 ^ 2 ∂μ :=
      integral_add ((h4.add h20).add h01) h21
    have hint2 : ∫ x, x 0 ^ 4 + x 0 ^ 2 + x 0 * x 1 ∂μ =
        (∫ x, x 0 ^ 4 + x 0 ^ 2 ∂μ) + ∫ x, x 0 * x 1 ∂μ :=
      integral_add (h4.add h20) h01
    have hint3 : ∫ x, x 0 ^ 4 + x 0 ^ 2 ∂μ =
        (∫ x, x 0 ^ 4 ∂μ) + ∫ x, x 0 ^ 2 ∂μ :=
      integral_add h4 h20
    rw [hint1, hint2, hint3, h_x0_four, h_sq 0, h_x0_x1, h_sq 1]
    norm_num
  have hF_RHS :
      (S * ∫ x, F x ∂μ).trace +
        ∑ k : Fin 2,
          (S *ᵥ ∫ x, (fderiv ℝ F x (EuclideanSpace.single k 1)) *ᵥ x.ofLp ∂μ) k = 17 := by
    have hcor := integral_dotProduct_matrix_mulVec_gaussian
      hS_psd (HasLaw.id (μ := μ)) hF_cd hF_poly
    exact hcor.symm.trans hF_LHS
  exact ⟨hF_LHS, hF_RHS⟩

/-- **Non-vacuity witness** in dimension `d = 2` with non-diagonal positive-definite covariance
`S = !![2, 1; 1, 2]`, quadratic scalar test `f(x) = x₀² + x₀ x₁ + x₁ + 1` (both sides evaluate
to `1`), and non-constant matrix test `F(x) = !![x₀² + 1, 1; 0, 1]` (both sides evaluate to `17`,
with trace term `9` and derivative term `8`). -/
theorem stein_fin_two_nondiag_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + x 0 * x 1 + x 1 + 1
    let F : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
      (x 0 ^ 2) • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) +
        Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∨ j = 1 then (1 : ℝ) else 0)
    S.PosDef ∧ S 0 1 ≠ 0 ∧
      ∫ x, x 0 * f x ∂(multivariateGaussian 0 S) = 1 ∧
      (∑ k : Fin 2, S 0 k *
        ∫ x, fderiv ℝ f x (EuclideanSpace.single k 1) ∂(multivariateGaussian 0 S)) = 1 ∧
      ∫ x, x.ofLp ⬝ᵥ F x *ᵥ x.ofLp ∂(multivariateGaussian 0 S) = 17 ∧
      (S * ∫ x, F x ∂(multivariateGaussian 0 S)).trace +
        ∑ k : Fin 2,
          (S *ᵥ ∫ x, (fderiv ℝ F x (EuclideanSpace.single k 1)) *ᵥ x.ofLp
            ∂(multivariateGaussian 0 S)) k = 17 :=
  ⟨stein_fin_two_scalar_witness.1, stein_fin_two_scalar_witness.2.1,
    stein_fin_two_scalar_witness.2.2.1, stein_fin_two_scalar_witness.2.2.2,
    stein_fin_two_matrix_witness.1, stein_fin_two_matrix_witness.2⟩

end NonVacuity

end Papers.arxiv_2201_05690
