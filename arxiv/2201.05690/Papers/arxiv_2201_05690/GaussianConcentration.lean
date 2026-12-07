module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florent Benaych-Georges, "A short proof of Ledoit-Péché's RIE formula for covariance matrices",
arXiv:2201.05690 (submitted 2022-01-14), https://arxiv.org/abs/2201.05690.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.LogSobolev.Gaussian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Poincare
import TauCeti.Probability.Moments.Variance

/-!
# Gaussian Poincaré and Lipschitz Concentration Inequalities

This module formalizes Appendix 2.3 (`lines 646–651`, Proposition ,
equations  and ) of Florent Benaych-Georges, *A short proof of
Ledoit-Péché's RIE formula for covariance matrices*, `arXiv:2201.05690v5`, under standard Lean
axioms:

1. **Euclidean gradient norm identity**: for any `L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ`,
   `‖L‖ ^ 2 = ∑ i : Fin d, (L (EuclideanSpace.single i 1)) ^ 2` via Riesz representation
   `InnerProductSpace.toDual`, together with the corresponding Hilbert–Schmidt sum identity for
   `ℝ`-linear maps into `ℂ`.
2. **Full `C¹` Gaussian Poincaré inequality**: combining
   `TauCeti.Probability.variance_le_sum_integral_fderiv_sq_pi` on bounded compactly supported `C¹`
   functions with `TauCeti.exists_contDiff_hasCompactSupport_approximation` (`m = 1`, `k = 1`,
   `p = 2`) and `L²` continuity of variance and energy, we establish
   `Var(f(X)) ≤ E ‖∇f(X)‖²` for every `C¹` function `f` with `f(X), ‖fderiv ℝ f (X)‖ ∈ L²`,
   together with its coordinate-sum form and complex-valued `L²` Poincaré inequality.
3. **Lipschitz Gaussian tail concentration**: transferring
   `ProbabilityTheory.hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith` along
   `HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin d))) P` yields sub-Gaussianity of `f(X) - E f(X)`
   and, via exponential Markov (`s = t / k²`), the two-sided tail bound
   `P(|f(X) - E f(X)| ≥ t) ≤ 2 exp (-t² / (2 k²))` for `0 < k` and `0 < t`, plus the exact
   zero-tail statement at `k = 0`.
4. **Non-vacuity witnesses**: concrete `d = 2` verifications on `f(x) = x₀² + x₁` (with exact
   values `Var(f) = 3 ≤ 5 = E ‖∇f‖²`) and `g(x) = ‖x‖` (`1`-Lipschitz).

## Main declarations

* `Papers.arxiv_2201_05690.norm_fderiv_sq_eq_sum_partial_sq`
* `Papers.arxiv_2201_05690.sum_norm_apply_single_sq_complex`
* `Papers.arxiv_2201_05690.variance_le_integral_fderiv_sq_stdGaussian`
* `Papers.arxiv_2201_05690.variance_le_sum_integral_partial_sq_stdGaussian`
* `Papers.arxiv_2201_05690.variance_comp_le_integral_fderiv_sq_gaussian`
* `Papers.arxiv_2201_05690.variance_comp_le_sum_integral_partial_sq_gaussian`
* `Papers.arxiv_2201_05690.integral_norm_sub_mean_sq_complex_stdGaussian`
* `Papers.arxiv_2201_05690.integral_norm_sub_mean_sq_complex_gaussian`
* `Papers.arxiv_2201_05690.hasSubgaussianMGF_sub_integral_of_lipschitzWith_gaussian`
* `Papers.arxiv_2201_05690.measureReal_abs_sub_integral_ge_le_of_lipschitzWith_gaussian`
* `Papers.arxiv_2201_05690.measureReal_abs_sub_integral_ge_eq_zero_of_lipschitz_zero_gaussian`
  (zero-Lipschitz degenerate tail)
* `Papers.arxiv_2201_05690.proposition_gaussian_concentration`
* `Papers.arxiv_2201_05690.poincare_fin_two_witness`
* `Papers.arxiv_2201_05690.lipschitz_concentration_fin_two_witness`

## Source correspondence

* `main.tex` (`arXiv:2201.05690v5`, lines 646–651):
  * Proposition , equation :
    `variance_le_integral_fderiv_sq_stdGaussian`, `variance_comp_le_integral_fderiv_sq_gaussian`,
    `variance_comp_le_sum_integral_partial_sq_gaussian`.
  * Proposition , equation  and sub-Gaussian remark:
    `hasSubgaussianMGF_sub_integral_of_lipschitzWith_gaussian`,
    `measureReal_abs_sub_integral_ge_le_of_lipschitzWith_gaussian`,
    `proposition_gaussian_concentration`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_05690

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Euclidean gradient norm and coordinate partial derivatives -/

section GradientNorm

/-- For a continuous linear functional `L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ`, the squared
operator norm equals the sum of squared directional values along the standard orthonormal basis
vectors `EuclideanSpace.single i 1`. -/
theorem norm_fderiv_sq_eq_sum_partial_sq {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i : Fin d, (L (EuclideanSpace.single i 1)) ^ 2 := by
  let v : EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm L
  have hv_norm : ‖v‖ = ‖L‖ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.norm_map L
  have hcoord (i : Fin d) : L (EuclideanSpace.single i 1) = v i := by
    have hdual : L (EuclideanSpace.single i 1) = ⟪v, EuclideanSpace.single i (1 : ℝ)⟫ := by
      simp [v]
    rw [hdual, EuclideanSpace.inner_single_right]
    simp
  simp_rw [hcoord, ← hv_norm, EuclideanSpace.real_norm_sq_eq]

/-- For a real-linear continuous map `L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ`, the sum of squared
norms along the standard basis equals the sum of squared operator norms of its real and imaginary
parts. -/
theorem sum_norm_apply_single_sq_complex {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) :
    ∑ i : Fin d, ‖L (EuclideanSpace.single i 1)‖ ^ 2 =
      ‖Complex.reCLM.comp L‖ ^ 2 + ‖Complex.imCLM.comp L‖ ^ 2 := by
  have hpt (i : Fin d) :
      ‖L (EuclideanSpace.single i 1)‖ ^ 2 =
        (Complex.reCLM.comp L (EuclideanSpace.single i 1)) ^ 2 +
          (Complex.imCLM.comp L (EuclideanSpace.single i 1)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, ← norm_fderiv_sq_eq_sum_partial_sq]

end GradientNorm

/-! ### 2. Full `C¹` Gaussian Poincaré inequality -/

section RealPoincare

private lemma integrable_partial_sq_of_memLp_norm_fderiv {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ) (i : Fin d) :
    Integrable (fun x ↦ (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) μ := by
  have hcont : Continuous fun x ↦ (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2 :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
  refine hdf.integrable_sq.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (fderiv ℝ f x (EuclideanSpace.single i 1))]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have hle := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
  have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) i (1 : ℝ)
  simpa only [Real.norm_eq_abs, hsingle, mul_one] using hle

private lemma variance_le_integral_fderiv_sq_stdGaussian_of_hasCompactSupport {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    variance f (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let γpi : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let F : (Fin d → ℝ) → ℝ := fun x ↦ f (WithLp.toLp 2 x)
  have hF : ContDiff ℝ 1 F := hf.comp PiLp.contDiff_toLp
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨B, hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  have hFb : ∃ A', ∀ x : Fin d → ℝ, |F x| ≤ A' :=
    ⟨A, fun x ↦ by simpa only [F, Real.norm_eq_abs] using hA (WithLp.toLp 2 x)⟩
  have hderiv_eq (x : Fin d → ℝ) (i : Fin d) :
      fderiv ℝ F x (Pi.single i 1) =
        fderiv ℝ f (WithLp.toLp 2 x) (EuclideanSpace.single i 1) := by
    have hcomp : HasFDerivAt F ((fderiv ℝ f (WithLp.toLp 2 x)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap) x :=
      (hf.differentiable one_ne_zero (WithLp.toLp 2 x)).hasFDerivAt.comp x
        (PiLp.hasFDerivAt_toLp 2 x)
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have hDb : ∃ B', ∀ (x : Fin d → ℝ) (i : Fin d), |fderiv ℝ F x (Pi.single i 1)| ≤ B' := by
    refine ⟨B, fun x i ↦ ?_⟩
    rw [hderiv_eq x i]
    have hle := (fderiv ℝ f (WithLp.toLp 2 x)).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) i (1 : ℝ)
    rw [Real.norm_eq_abs, hsingle, mul_one] at hle
    exact hle.trans (hB (WithLp.toLp 2 x))
  have hpi := TauCeti.Probability.variance_le_sum_integral_fderiv_sq_pi hF hFb hDb
  have hm : AEMeasurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) γpi :=
    (WithLp.measurable_toLp 2 _).aemeasurable
  have hvar : variance F γpi = variance f (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [← map_pi_eq_stdGaussian, variance_map hf.continuous.aemeasurable hm]
    rfl
  have hint_eq (i : Fin d) :
      ∫ x, fderiv ℝ F x (Pi.single i 1) ^ 2 ∂γpi =
        ∫ y, (fderiv ℝ f y (EuclideanSpace.single i 1)) ^ 2 ∂
          stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    simp_rw [hderiv_eq]
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        (fderiv ℝ f y (EuclideanSpace.single i 1)) ^ 2 :=
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
    rw [← map_pi_eq_stdGaussian, integral_map hm hcont.aestronglyMeasurable]
  have hdf : MemLp (fun y ↦ ‖fderiv ℝ f y‖) 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (hf.continuous_fderiv one_ne_zero).norm.memLp_of_hasCompactSupport (hc.fderiv ℝ).norm
  have hint_sum :
      (∑ i : Fin d, ∫ y, (fderiv ℝ f y (EuclideanSpace.single i 1)) ^ 2 ∂
          stdGaussian (EuclideanSpace ℝ (Fin d))) =
        ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_partial_sq_of_memLp_norm_fderiv hf hdf i]
    exact integral_congr_ae (.of_forall fun y ↦
      (norm_fderiv_sq_eq_sum_partial_sq (fderiv ℝ f y)).symm)
  rw [hvar] at hpi
  change variance f (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ∑ i : Fin d, ∫ x, fderiv ℝ F x (Pi.single i 1) ^ 2 ∂γpi at hpi
  simp_rw [hint_eq] at hpi
  exact hpi.trans_eq hint_sum

/-- **Gaussian Poincaré inequality for `C¹` functions under `stdGaussian`**:
for any `C¹` function `f : EuclideanSpace ℝ (Fin d) → ℝ` with `f` and `‖fderiv ℝ f‖` in `L²`,
`Var(f) ≤ ∫ ‖fderiv ℝ f‖²`. -/
theorem variance_le_integral_fderiv_sq_stdGaussian {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfL : MemLp f 2 (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    variance f (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hmem : ∀ i ≤ 1, MemLp (iteratedFDeriv ℝ i f) 2 μ := by
    intro i hi
    interval_cases i
    · exact hfL.congr_norm (hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
        (.of_forall fun x ↦ norm_iteratedFDeriv_zero.symm)
    · exact hdf.congr_norm (hf.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
        (.of_forall fun x ↦ by simp only [norm_norm, norm_iteratedFDeriv_one])
  obtain ⟨g, hg, hgL, hlim⟩ := TauCeti.exists_contDiff_hasCompactSupport_approximation
    (μ := μ) ENNReal.ofNat_ne_top (m := 1) hf 1 le_rfl hmem
  have hvalue : Tendsto (fun n ↦ eLpNorm (g n - f) 2 μ) atTop (𝓝 0) :=
    (hlim 0 zero_le_one).congr fun n ↦ eLpNorm_congr_norm_ae
      (((hg n).1.continuous_iteratedFDeriv (by simp)).sub
        (hf.continuous_iteratedFDeriv (by simp))).aestronglyMeasurable
      ((hg n).1.continuous.sub hf.continuous).aestronglyMeasurable
      (.of_forall fun x ↦ by
        simp only [iteratedFDeriv_zero_eq_comp, Pi.sub_apply, Function.comp_apply, ← map_sub,
          LinearIsometryEquiv.norm_map])
  have hgL₂ (n : ℕ) : MemLp (g n) 2 μ :=
    (hgL n 0 zero_le_one).congr_norm (hg n).1.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ norm_iteratedFDeriv_zero)
  have hvar := tendsto_variance_of_tendsto_eLpNorm_sub hfL hgL₂ hvalue
  have henergy := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmem 1 le_rfl)
    (fun n ↦ hgL n 1 le_rfl) (hlim 1 le_rfl)
  simp only [norm_iteratedFDeriv_one] at henergy
  exact le_of_tendsto_of_tendsto' hvar henergy fun n ↦
    variance_le_integral_fderiv_sq_stdGaussian_of_hasCompactSupport (hg n).1 (hg n).2

/-- **Coordinate-gradient form of the `C¹` Gaussian Poincaré inequality under `stdGaussian`**:
`variance f (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ ∑ i, ∫ (∂ᵢ f)²`. -/
theorem variance_le_sum_integral_partial_sq_stdGaussian {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfL : MemLp f 2 (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    variance f (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ∑ i : Fin d, ∫ x, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2 ∂
        stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  refine (variance_le_integral_fderiv_sq_stdGaussian hf hfL hdf).trans_eq ?_
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_partial_sq_of_memLp_norm_fderiv hf hdf i]
  exact integral_congr_ae (.of_forall fun x ↦ norm_fderiv_sq_eq_sum_partial_sq (fderiv ℝ f x))

private lemma memLp_of_hasLaw_aestronglyMeasurable {Ω E F : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [MeasurableSpace E] {μ : Measure E} {X : Ω → E}
    (hX : HasLaw X μ P) [NormedAddCommGroup F] {g : E → F}
    (hg : AEStronglyMeasurable g μ) (hgL : MemLp (fun ω ↦ g (X ω)) 2 P) : MemLp g 2 μ := by
  rw [← hX.map_eq]
  exact (memLp_map_measure_iff (hX.map_eq.symm ▸ hg) hX.aemeasurable).mpr hgL

private lemma integral_comp_eq_of_hasLaw {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace E] {μ : Measure E} {X : Ω → E} (hX : HasLaw X μ P)
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : AEStronglyMeasurable g μ) :
    ∫ ω, g (X ω) ∂P = ∫ x, g x ∂μ := by
  simpa only [Function.comp_def] using hX.integral_comp hg

private lemma variance_comp_eq_of_hasLaw {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace E] {μ : Measure E} {X : Ω → E} (hX : HasLaw X μ P) {g : E → ℝ}
    (hg : AEMeasurable g μ) : variance (fun ω ↦ g (X ω)) P = variance g μ := by
  rw [← hX.map_eq, variance_map (hX.map_eq.symm ▸ hg) hX.aemeasurable]
  rfl

/-- **Gaussian Poincaré inequality for a standard Gaussian vector**:
if `X` has law `stdGaussian (EuclideanSpace ℝ (Fin d))` under `P` and `f` is `C¹` with
`f ∘ X` and `‖fderiv ℝ f ∘ X‖` in `L²(P)`, then `Var(f(X)) ≤ E ‖∇f(X)‖²`. -/
theorem variance_comp_le_integral_fderiv_sq_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfL : MemLp (fun ω ↦ f (X ω)) 2 P)
    (hdf : MemLp (fun ω ↦ ‖fderiv ℝ f (X ω)‖) 2 P) :
    variance (fun ω ↦ f (X ω)) P ≤ ∫ ω, ‖fderiv ℝ f (X ω)‖ ^ 2 ∂P := by
  have hfL' := memLp_of_hasLaw_aestronglyMeasurable hX hf.continuous.aestronglyMeasurable hfL
  have hdf' := memLp_of_hasLaw_aestronglyMeasurable hX
    (hf.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable hdf
  rw [variance_comp_eq_of_hasLaw hX hf.continuous.aemeasurable,
    integral_comp_eq_of_hasLaw hX (g := fun x ↦ ‖fderiv ℝ f x‖ ^ 2)
      ((hf.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable]
  exact variance_le_integral_fderiv_sq_stdGaussian hf hfL' hdf'

/-- **Coordinate-gradient sum form of the `C¹` Gaussian Poincaré inequality**:
`Var(f(X)) ≤ ∑ i : Fin d, E[(fderiv ℝ f (X) (EuclideanSpace.single i 1)) ^ 2]`. -/
theorem variance_comp_le_sum_integral_partial_sq_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfL : MemLp (fun ω ↦ f (X ω)) 2 P)
    (hdf : MemLp (fun ω ↦ ‖fderiv ℝ f (X ω)‖) 2 P) :
    variance (fun ω ↦ f (X ω)) P ≤
      ∑ i : Fin d, ∫ ω, (fderiv ℝ f (X ω) (EuclideanSpace.single i 1)) ^ 2 ∂P := by
  have hfL' := memLp_of_hasLaw_aestronglyMeasurable hX hf.continuous.aestronglyMeasurable hfL
  have hdf' := memLp_of_hasLaw_aestronglyMeasurable hX
    (hf.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable hdf
  rw [variance_comp_eq_of_hasLaw hX hf.continuous.aemeasurable]
  have hint (i : Fin d) :
      ∫ ω, (fderiv ℝ f (X ω) (EuclideanSpace.single i 1)) ^ 2 ∂P =
        ∫ x, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2 ∂
          stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    integral_comp_eq_of_hasLaw hX
      (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2).aestronglyMeasurable
  simp_rw [hint]
  exact variance_le_sum_integral_partial_sq_stdGaussian hf hfL' hdf'

end RealPoincare

/-! ### 3. Complex-valued `L²` Gaussian Poincaré inequality -/

section ComplexPoincare

/-- **Complex-valued `L²` Gaussian Poincaré inequality under `stdGaussian`**:
for `f : EuclideanSpace ℝ (Fin d) → ℂ` with `ContDiff ℝ 1 f`, `f ∈ L²`, and `‖fderiv ℝ f‖ ∈ L²`,
`∫ ‖f - ∫ f‖² ≤ ∑ i, ∫ ‖fderiv ℝ f · (eᵢ)‖²`. -/
theorem integral_norm_sub_mean_sq_complex_stdGaussian {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ 1 f)
    (hfL : MemLp f 2 (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ x, ‖f x - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂
        stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      ∑ i : Fin d, ∫ x, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2 ∂
        stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let fRe : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (f x).re
  let fIm : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (f x).im
  have hfRe : ContDiff ℝ 1 fRe := Complex.reCLM.contDiff.comp hf
  have hfIm : ContDiff ℝ 1 fIm := Complex.imCLM.contDiff.comp hf
  have hfReL : MemLp fRe 2 μ := Complex.reCLM.comp_memLp' hfL
  have hfImL : MemLp fIm 2 μ := Complex.imCLM.comp_memLp' hfL
  have hderiv_re (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ fRe x = Complex.reCLM.comp (fderiv ℝ f x) :=
    (Complex.reCLM.hasFDerivAt.comp x (hf.differentiable one_ne_zero x).hasFDerivAt).fderiv
  have hderiv_im (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ fIm x = Complex.imCLM.comp (fderiv ℝ f x) :=
    (Complex.imCLM.hasFDerivAt.comp x (hf.differentiable one_ne_zero x).hasFDerivAt).fderiv
  have hdfRe : MemLp (fun x ↦ ‖fderiv ℝ fRe x‖) 2 μ := by
    refine hdf.mono' (hfRe.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), hderiv_re]
    exact (Complex.reCLM.opNorm_comp_le _).trans_eq (by simp)
  have hdfIm : MemLp (fun x ↦ ‖fderiv ℝ fIm x‖) 2 μ := by
    refine hdf.mono' (hfIm.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), hderiv_im]
    exact (Complex.imCLM.opNorm_comp_le _).trans_eq (by simp)
  have hf_int : Integrable f μ := hfL.integrable one_le_two
  have hm_re : (∫ y, f y ∂μ).re = ∫ y, fRe y ∂μ :=
    (Complex.reCLM.integral_comp_comm hf_int).symm
  have hm_im : (∫ y, f y ∂μ).im = ∫ y, fIm y ∂μ :=
    (Complex.imCLM.integral_comp_comm hf_int).symm
  have hsplit_lhs (x : EuclideanSpace ℝ (Fin d)) :
      ‖f x - ∫ y, f y ∂μ‖ ^ 2 =
        (fRe x - ∫ y, fRe y ∂μ) ^ 2 + (fIm x - ∫ y, fIm y ∂μ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hm_re, hm_im, fRe, fIm]
    ring
  have hint_re : Integrable (fun x ↦ (fRe x - ∫ y, fRe y ∂μ) ^ 2) μ :=
    (hfReL.sub (memLp_const _)).integrable_sq
  have hint_im : Integrable (fun x ↦ (fIm x - ∫ y, fIm y ∂μ) ^ 2) μ :=
    (hfImL.sub (memLp_const _)).integrable_sq
  have hlhs :
      ∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ = variance fRe μ + variance fIm μ := by
    simp_rw [hsplit_lhs]
    rw [integral_add hint_re hint_im, variance_eq_integral hfReL.aemeasurable,
      variance_eq_integral hfImL.aemeasurable]
  have hp_re := variance_le_sum_integral_partial_sq_stdGaussian hfRe hfReL hdfRe
  have hp_im := variance_le_sum_integral_partial_sq_stdGaussian hfIm hfImL hdfIm
  have hsplit_rhs (i : Fin d) :
      ∫ x, (fderiv ℝ fRe x (EuclideanSpace.single i 1)) ^ 2 ∂μ +
          ∫ x, (fderiv ℝ fIm x (EuclideanSpace.single i 1)) ^ 2 ∂μ =
        ∫ x, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2 ∂μ := by
    rw [← integral_add (integrable_partial_sq_of_memLp_norm_fderiv hfRe hdfRe i)
      (integrable_partial_sq_of_memLp_norm_fderiv hfIm hdfIm i)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hderiv_re, hderiv_im, Complex.sq_norm, Complex.normSq_apply]
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  calc
    ∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ
        = variance fRe μ + variance fIm μ := hlhs
    _ ≤ (∑ i : Fin d, ∫ x, (fderiv ℝ fRe x (EuclideanSpace.single i 1)) ^ 2 ∂μ) +
          (∑ i : Fin d, ∫ x, (fderiv ℝ fIm x (EuclideanSpace.single i 1)) ^ 2 ∂μ) :=
        add_le_add hp_re hp_im
    _ = ∑ i : Fin d,
          (∫ x, (fderiv ℝ fRe x (EuclideanSpace.single i 1)) ^ 2 ∂μ +
            ∫ x, (fderiv ℝ fIm x (EuclideanSpace.single i 1)) ^ 2 ∂μ) :=
        Finset.sum_add_distrib.symm
    _ = ∑ i : Fin d, ∫ x, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2 ∂μ := by
        simp_rw [hsplit_rhs]

/-- **Complex-valued `L²` Gaussian Poincaré inequality for a standard Gaussian vector**:
if `HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin d))) P` and `f : EuclideanSpace ℝ (Fin d) → ℂ`
is `C¹` with `f ∘ X` and `‖fderiv ℝ f ∘ X‖` in `L²(P)`, then
`E ‖f(X) - E f(X)‖² ≤ ∑ i, E ‖fderiv ℝ f (X) (eᵢ)‖²`. -/
theorem integral_norm_sub_mean_sq_complex_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ 1 f)
    (hfL : MemLp (fun ω ↦ f (X ω)) 2 P)
    (hdf : MemLp (fun ω ↦ ‖fderiv ℝ f (X ω)‖) 2 P) :
    ∫ ω, ‖f (X ω) - ∫ ω', f (X ω') ∂P‖ ^ 2 ∂P ≤
      ∑ i : Fin d, ∫ ω, ‖fderiv ℝ f (X ω) (EuclideanSpace.single i 1)‖ ^ 2 ∂P := by
  have hfL' := memLp_of_hasLaw_aestronglyMeasurable hX hf.continuous.aestronglyMeasurable hfL
  have hdf' := memLp_of_hasLaw_aestronglyMeasurable hX
    (hf.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable hdf
  have hmean := integral_comp_eq_of_hasLaw hX hf.continuous.aestronglyMeasurable
  have hlhs :
      ∫ ω, ‖f (X ω) - ∫ ω', f (X ω') ∂P‖ ^ 2 ∂P =
        ∫ x, ‖f x - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂
          stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    rw [hmean]
    exact integral_comp_eq_of_hasLaw hX
      ((hf.continuous.sub continuous_const).norm.pow 2).aestronglyMeasurable
  have hrhs (i : Fin d) :
      ∫ ω, ‖fderiv ℝ f (X ω) (EuclideanSpace.single i 1)‖ ^ 2 ∂P =
        ∫ x, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2 ∂
          stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    integral_comp_eq_of_hasLaw hX
      (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2
        ).aestronglyMeasurable
  rw [hlhs]
  simp_rw [hrhs]
  exact integral_norm_sub_mean_sq_complex_stdGaussian hf hfL' hdf'

end ComplexPoincare

/-! ### 4. Lipschitz Gaussian concentration and Proposition  -/

section LipschitzConcentration

/-- **Sub-Gaussian MGF of centered Lipschitz functions of a standard Gaussian vector**
(Proposition ): if `X` has law `stdGaussian (EuclideanSpace ℝ (Fin d))` under
`P` and `f` is `k`-Lipschitz, then `f(X) - E f(X)` has sub-Gaussian MGF with variance proxy
`k ^ 2`. -/
theorem hasSubgaussianMGF_sub_integral_of_lipschitzWith_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin d))) P) {k : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith k f) :
    HasSubgaussianMGF (fun ω ↦ f (X ω) - ∫ ω', f (X ω') ∂P) (k ^ 2) P := by
  have hstd := hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith
    (E := EuclideanSpace ℝ (Fin d)) hf
  have hmean := integral_comp_eq_of_hasLaw hX hf.continuous.aestronglyMeasurable
  rw [← hX.map_eq] at hstd
  have hcomp := HasSubgaussianMGF.of_map hX.aemeasurable hstd
  simpa only [Function.comp_def, hX.map_eq, hmean] using hcomp

/-- **Sharp two-sided Lipschitz Gaussian tail concentration**:
if `X` has law `stdGaussian (EuclideanSpace ℝ (Fin d))` under `P`, `0 < k`, `f` is
`k`-Lipschitz, and `0 < t`, then
`P.real {ω | t ≤ |f (X ω) - ∫ ω', f (X ω') ∂P|} ≤ 2 * exp (-t² / (2 k²))`. -/
theorem measureReal_abs_sub_integral_ge_le_of_lipschitzWith_gaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin d))) P) {k : ℝ≥0} (hk : 0 < k)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith k f) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |f (X ω) - ∫ ω', f (X ω') ∂P|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (k : ℝ) ^ 2)) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ f (X ω) - ∫ ω', f (X ω') ∂P
  have hsub := hasSubgaussianMGF_sub_integral_of_lipschitzWith_gaussian hX hf
  let s : ℝ := t / (k : ℝ) ^ 2
  have hs : 0 ≤ s := div_nonneg ht.le (sq_nonneg _)
  have hk0 : (k : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hk).ne'
  have hone {W : Ω → ℝ} (hW : HasSubgaussianMGF W (k ^ 2) P) :
      P.real {ω | t ≤ W ω} ≤ Real.exp (-t ^ 2 / (2 * (k : ℝ) ^ 2)) := by
    have hmarkov := measure_ge_le_exp_mul_mgf t hs (hW.integrable_exp_mul s)
    have hmul : Real.exp (-s * t) * mgf W P s ≤
        Real.exp (-s * t) * Real.exp (↑(k ^ 2) * s ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (hW.mgf_le s) (Real.exp_pos _).le
    refine hmarkov.trans (hmul.trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    simp only [NNReal.coe_pow, s]
    field_simp
    ring
  have hset : {ω | t ≤ |Z ω|} ⊆ {ω | t ≤ Z ω} ∪ {ω | t ≤ (-Z) ω} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, le_abs'] at hω
    exact hω.elim (fun _ ↦ Or.inr (by simp only [Set.mem_ofPred_eq, Pi.neg_apply]; linarith))
      Or.inl
  calc
    P.real {ω | t ≤ |Z ω|}
        ≤ P.real ({ω | t ≤ Z ω} ∪ {ω | t ≤ (-Z) ω}) := measureReal_mono hset
    _ ≤ P.real {ω | t ≤ Z ω} + P.real {ω | t ≤ (-Z) ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (k : ℝ) ^ 2)) + Real.exp (-t ^ 2 / (2 * (k : ℝ) ^ 2)) :=
        add_le_add (hone hsub) (hone hsub.neg)
    _ = 2 * Real.exp (-t ^ 2 / (2 * (k : ℝ) ^ 2)) := by ring

/-- **Degenerate `k = 0` case of Gaussian Lipschitz concentration**: a `0`-Lipschitz function
is constant, so for every `0 < t` the deviation probability is `0`. -/
theorem measureReal_abs_sub_integral_ge_eq_zero_of_lipschitz_zero_gaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith 0 f) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |f (X ω) - ∫ ω', f (X ω') ∂P|} = 0 := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hconst (x : EuclideanSpace ℝ (Fin d)) : f x = f 0 :=
    dist_eq_zero.mp (le_antisymm (by simpa using hf.dist_le_mul x 0) dist_nonneg)
  have hmean : ∫ ω', f (X ω') ∂P = f 0 := by
    simp_rw [hconst]
    simp [integral_const]
  have hempty : {ω | t ≤ |f (X ω) - ∫ ω', f (X ω') ∂P|} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rw [hmean, hconst (X ω), sub_self, abs_zero]
    exact ht
  rw [hempty, measureReal_empty]

/-- **Bundled Proposition  (Gaussian Poincaré and Lipschitz concentration)**:
for any standard real Gaussian vector `X` (`HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin d))) P`):
1. every `C¹` function `f` with `f(X), ‖fderiv ℝ f (X)‖ ∈ L²(P)` satisfies
   `Var(f(X)) ≤ E ‖∇f(X)‖²`;
2. every `k`-Lipschitz function `f` has `f(X) - E f(X)` sub-Gaussian with
   variance proxy `k²`, and for `0 < k` and `0 < t` satisfies
   `P(|f(X) - E f(X)| ≥ t) ≤ 2 exp (-t² / (2 k²))`. -/
theorem proposition_gaussian_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 f →
        MemLp (fun ω ↦ f (X ω)) 2 P → MemLp (fun ω ↦ ‖fderiv ℝ f (X ω)‖) 2 P →
          variance (fun ω ↦ f (X ω)) P ≤ ∫ ω, ‖fderiv ℝ f (X ω)‖ ^ 2 ∂P) ∧
      (∀ (k : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ), LipschitzWith k f →
        HasSubgaussianMGF (fun ω ↦ f (X ω) - ∫ ω', f (X ω') ∂P) (k ^ 2) P ∧
          (0 < k → ∀ t : ℝ, 0 < t →
            P.real {ω | t ≤ |f (X ω) - ∫ ω', f (X ω') ∂P|} ≤
              2 * Real.exp (-t ^ 2 / (2 * (k : ℝ) ^ 2)))) :=
  ⟨fun _ hf hfL hdf ↦ variance_comp_le_integral_fderiv_sq_gaussian hX hf hfL hdf,
    fun _ _ hf ↦
      ⟨hasSubgaussianMGF_sub_integral_of_lipschitzWith_gaussian hX hf,
        fun hk _ ht ↦
          measureReal_abs_sub_integral_ge_le_of_lipschitzWith_gaussian hX hk hf ht⟩⟩

end LipschitzConcentration

/-! ### 5. Non-vacuity witnesses (`d = 2`) -/

section NonVacuity

private lemma memLp_eval_pi_gaussianReal {d : ℕ} (i : Fin d) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun x : Fin d → ℝ ↦ x i) p (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) p hp).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i)

/-- **Non-vacuity witness for Gaussian Poincaré (, `d = 2`)**:
for `f(x) = x₀² + x₁` under `stdGaussian (EuclideanSpace ℝ (Fin 2))`, all `C¹` and `L²`
hypotheses hold, `Var(f) = 3`, `E ‖∇f‖² = 5`, and `Var(f) ≤ E ‖∇f‖²`. -/
theorem poincare_fin_two_witness :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + x 1
    ContDiff ℝ 1 f ∧
      MemLp f 2 μ ∧
      MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ ∧
      variance f μ = 3 ∧
      ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ = 5 ∧
      variance f μ ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  intro μ f
  let γpi : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let e0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0
  let e1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 1
  have hf : ContDiff ℝ 1 f := (e0.contDiff.pow 2).add e1.contDiff
  have hx0_mem4 : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) 4 μ :=
    e0.comp_memLp' (IsGaussian.memLp_id μ 4 (by norm_num))
  have hx0_sq_mem2 : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm
      (e0.continuous.pow 2).aestronglyMeasurable).mpr ?_
    refine (hx0_mem4.integrable_norm_pow (by norm_num)).congr (.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.pow_apply, e0, EuclideanSpace.coe_proj]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, sq_abs, ← pow_mul]
  have hfL : MemLp f 2 μ :=
    hx0_sq_mem2.add (e1.comp_memLp' IsGaussian.memLp_two_id)
  have hfderiv (x : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ f x = (2 * x 0) • e0 + e1 := by
    have h0sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2) ((2 * x 0) • e0) x :=
      ((e0.hasFDerivAt (x := x)).pow 2).congr_fderiv (by
        ext v
        simp [e0, two_mul])
    exact (h0sq.add (e1.hasFDerivAt (x := x))).fderiv
  have hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ := by
    have hbd : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * ‖x 0‖ + 1) 2 μ :=
      ((hx0_mem4.mono_exponent (by norm_num)).norm.const_mul 2).add (memLp_const 1)
    refine hbd.mono' (hf.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), hfderiv x]
    calc
      ‖(2 * x 0) • e0 + e1‖ ≤ ‖(2 * x 0) • e0‖ + ‖e1‖ := norm_add_le _ _
      _ ≤ |2 * x 0| * 1 + 1 := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
                fun v ↦ by simpa [e0] using PiLp.norm_apply_le v 0) (abs_nonneg _))
              (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
                fun v ↦ by simpa [e1] using PiLp.norm_apply_le v 1)
      _ = 2 * ‖x 0‖ + 1 := by rw [abs_mul, abs_of_pos two_pos, Real.norm_eq_abs, mul_one]
  have hm : AEMeasurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) γpi :=
    (WithLp.measurable_toLp 2 _).aemeasurable
  have hμ_map : μ = γpi.map (WithLp.toLp 2) := map_pi_eq_stdGaussian.symm
  have hvar : variance f μ = 3 := by
    have hvar_map : variance f μ = variance (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1) γpi := by
      rw [hμ_map, variance_map hf.continuous.aemeasurable hm]
      rfl
    have hmp0 := measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0
    have hmp1 := measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 1
    have hmem_pi0 : MemLp (fun x : Fin 2 → ℝ ↦ x 0 ^ 2) 2 γpi := by
      rw [hμ_map] at hx0_sq_mem2
      exact (memLp_map_measure_iff
        (e0.continuous.pow 2).aestronglyMeasurable hm).mp hx0_sq_mem2
    have hmem_pi1 : MemLp (fun x : Fin 2 → ℝ ↦ x 1) 2 γpi :=
      memLp_eval_pi_gaussianReal 1 (by simp)
    have hind : IndepFun (fun x : Fin 2 → ℝ ↦ x 0 ^ 2) (fun x : Fin 2 → ℝ ↦ x 1) γpi := by
      have hi : iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) γpi :=
        iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
      exact (hi.indepFun (by decide : (0 : Fin 2) ≠ 1)).comp (measurable_id.pow_const 2)
        measurable_id
    have hv0 : variance (fun x : Fin 2 → ℝ ↦ x 0 ^ 2) γpi = 2 := by
      have hm2 : MemLp (fun t : ℝ ↦ t ^ 2) 2 (gaussianReal 0 1) := by
        refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
        refine ((memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp)).integrable_norm_pow
          (by norm_num)).congr (.of_forall fun t ↦ ?_)
        simp only [Real.norm_eq_abs, id_eq]
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, sq_abs, ← pow_mul]
      have hcomp : variance (fun x : Fin 2 → ℝ ↦ x 0 ^ 2) γpi =
          variance (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
        dsimp only [γpi]
        exact hmp0.variance_fun_comp (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
      rw [hcomp, variance_eq_sub hm2]
      have h2 := TauCeti.Probability.integral_sq_gaussianReal 0 1
      have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
      simp only [sub_zero, NNReal.coe_one, zero_pow two_ne_zero, add_zero,
        one_pow, mul_one] at h2 h4
      change ∫ t, (t ^ 2) ^ 2 ∂gaussianReal 0 1 - (∫ t, t ^ 2 ∂gaussianReal 0 1) ^ 2 = 2
      have hpow : (fun t : ℝ ↦ (t ^ 2) ^ 2) = fun t : ℝ ↦ t ^ 4 := funext fun t ↦ by ring
      rw [hpow, h4, h2]
      norm_num
    have hv1 : variance (fun x : Fin 2 → ℝ ↦ x 1) γpi = 1 := by
      have hcomp : variance (fun x : Fin 2 → ℝ ↦ x 1) γpi = variance id (gaussianReal 0 1) := by
        dsimp only [γpi]
        exact hmp1.variance_fun_comp (f := id) measurable_id.aemeasurable
      rw [hcomp]
      simp [variance_id_gaussianReal]
    rw [hvar_map, hind.variance_fun_add hmem_pi0 hmem_pi1, hv0, hv1]
    norm_num
  have henergy : ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ = 5 := by
    have hnorm (x : EuclideanSpace ℝ (Fin 2)) : ‖fderiv ℝ f x‖ ^ 2 = 4 * x 0 ^ 2 + 1 := by
      rw [norm_fderiv_sq_eq_sum_partial_sq, Fin.sum_univ_two, hfderiv x]
      simp [e0, e1]
      ring
    have hmap_sq : ∫ x, x 0 ^ 2 ∂μ = 1 := by
      rw [hμ_map, integral_map (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2) hm
        (e0.continuous.pow 2).aestronglyMeasurable]
      have hmp0 := measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0
      have hint0 := hmp0.hasLaw.integral_comp (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
      change ∫ x : Fin 2 → ℝ, x 0 ^ 2 ∂γpi = 1
      dsimp only [γpi]
      rw [show (fun x : Fin 2 → ℝ ↦ x 0 ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ Function.eval 0 from rfl,
        hint0]
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    simp_rw [hnorm]
    rw [integral_add ((hx0_sq_mem2.integrable one_le_two).const_mul 4) (integrable_const 1),
      integral_const_mul, hmap_sq, integral_const, probReal_univ, smul_eq_mul, mul_one]
    norm_num
  exact ⟨hf, hfL, hdf, hvar, henergy, variance_le_integral_fderiv_sq_stdGaussian hf hfL hdf⟩

/-- **Non-vacuity witness for Gaussian Lipschitz concentration (, `d = 2`)**:
`g(x) = ‖x‖` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin 2)` with `0 < (1 : ℝ≥0)`, has sub-Gaussian
MGF around its mean under `stdGaussian`, satisfies `P(|‖X‖ - E ‖X‖| ≥ t) ≤ 2 exp (-t² / 2)` for
all `t > 0`, and yields a strictly nontrivial bound `< 1` at `t = 2`. -/
theorem lipschitz_concentration_fin_two_witness :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
    LipschitzWith 1 g ∧
      (0 : ℝ≥0) < 1 ∧
      HasSubgaussianMGF (fun x ↦ g x - ∫ y, g y ∂μ) (1 ^ 2) μ ∧
      (∀ t : ℝ, 0 < t →
        μ.real {x | t ≤ |g x - ∫ y, g y ∂μ|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (1 : ℝ) ^ 2))) ∧
      2 * Real.exp (-(2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) < 1 := by
  intro μ g
  have hg : LipschitzWith 1 g :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, g] using
        abs_norm_sub_norm_le x y
  have hid : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) μ μ := HasLaw.id
  have hnontriv : 2 * Real.exp (-(2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) < 1 := by
    have hexp : Real.exp 2 > 2 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    norm_num
    rw [Real.exp_neg 2, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 2)]
    exact hexp
  exact ⟨hg, one_pos,
    hasSubgaussianMGF_sub_integral_of_lipschitzWith_gaussian hid hg,
    fun t ht ↦ measureReal_abs_sub_integral_ge_le_of_lipschitzWith_gaussian hid one_pos hg ht,
    hnontriv⟩

end NonVacuity

end

end Papers.arxiv_2201_05690
