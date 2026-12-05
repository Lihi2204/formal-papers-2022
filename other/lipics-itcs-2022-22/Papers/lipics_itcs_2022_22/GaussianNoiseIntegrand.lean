module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2022_22.Norms
public import Papers.lipics_itcs_2022_22.BerryEsseen
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.Invariance
import CslibFrontier.Foundations.Probability.InvarianceSums
import CslibFrontier.Foundations.Probability.Gaussian.Correlated
import CslibFrontier.Foundations.Probability.Gaussian.Quadrant
import CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv
import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Gaussian Noise Integrand and Discrete-to-Gaussian Comparison

This module provides the Gaussian noise integrand `s ↦ (2 Φ((s - θ) / √q) - 1)²` and proves:
1. Its exact evaluation against `gaussianQuadrant` under a standard Gaussian input;
2. The maximization of `gaussianQuadrant p α α - α²` at `α = 1 / 2` (yielding `(2/π) arcsin p`);
3. Discrete-to-Gaussian replacement for regular Rademacher sums in both the smooth regime
   (`q ≥ 1 / 2`, via 3rd-derivative invariance) and the large-variance regime (`p ≥ 1 / 2`, via
   total variation and Berry–Esseen).

## Main definitions

* `Papers.lipics_itcs_2022_22.sgn`: the `{±1}`-valued sign function (`sgn x = 1` for `0 ≤ x`).
* `Papers.lipics_itcs_2022_22.gaussNoiseIntegrand`: `s ↦ (2 Φ((s - θ) / √q) - 1)²`.

## Main results

* `Papers.lipics_itcs_2022_22.integral_gaussNoiseIntegrand_sub_le`: upper bound
  `∫ z, gaussNoiseIntegrand (1 - p) θ (√p * z) - (2 Φ(-θ) - 1)² ≤ (2/π) arcsin p`.
* `Papers.lipics_itcs_2022_22.integral_gaussNoiseIntegrand_zero`: exact Sheppard evaluation at
  `θ = 0`.
* `Papers.lipics_itcs_2022_22.abs_expect_gaussNoiseIntegrand_sub_of_q_ge_half` and
  `Papers.lipics_itcs_2022_22.abs_expect_gaussNoiseIntegrand_sub_of_p_ge_half`: Rademacher to
  Gaussian replacement bounds.
-/

public section

namespace Papers.lipics_itcs_2022_22

open Finset MeasureTheory ProbabilityTheory Real
open Cslib.BitString
open scoped BigOperators NNReal ENNReal Topology

/-! ### Sign function and Gaussian Noise Integrand -/

/-- The `{±1}`-valued sign function, breaking ties at `0` to `+1`. -/
noncomputable def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- `sgn x` equals `1` when `0 ≤ x`. -/
theorem sgn_of_nonneg {x : ℝ} (hx : 0 ≤ x) : sgn x = 1 := by simp [sgn, hx]

/-- `sgn x` equals `-1` when `x < 0`. -/
theorem sgn_of_neg {x : ℝ} (hx : x < 0) : sgn x = -1 := by simp [sgn, not_le.mpr hx]

/-- `sgn x` always has square `1`. -/
theorem sgn_sq (x : ℝ) : sgn x ^ 2 = 1 := by
  unfold sgn; split_ifs <;> norm_num

/-- `sgn x` always has absolute value `1`. -/
theorem abs_sgn (x : ℝ) : |sgn x| = 1 := by
  unfold sgn; split_ifs <;> norm_num

/-- For `x ≠ 0`, `sgn (-x) = -sgn x`. -/
theorem sgn_neg_of_ne_zero {x : ℝ} (hx : x ≠ 0) : sgn (-x) = -sgn x := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [sgn_of_nonneg (by linarith), sgn_of_neg h]; ring
  · rw [sgn_of_neg (by linarith), sgn_of_nonneg h.le]

/-- The conditional squared mean `(2 Φ((s - θ) / √q) - 1)²` arising in coin conditioning of
regular linear threshold functions. -/
noncomputable def gaussNoiseIntegrand (q θ s : ℝ) : ℝ :=
  (2 * cdf (gaussianReal 0 1) ((s - θ) / √q) - 1) ^ 2

/-- Unfolding identity for `gaussNoiseIntegrand`. -/
theorem gaussNoiseIntegrand_eq (q θ s : ℝ) :
    gaussNoiseIntegrand q θ s = (2 * cdf (gaussianReal 0 1) ((s - θ) / √q) - 1) ^ 2 := by
  rfl

private noncomputable abbrev Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
private noncomputable abbrev φ : ℝ → ℝ := gaussianPDFReal 0 1

/-- `|2 Φ(x) - 1| ≤ 1` for all `x : ℝ`. -/
theorem abs_two_mul_cdf_std_sub_one_le (x : ℝ) :
    |2 * cdf (gaussianReal 0 1) x - 1| ≤ 1 := by
  have h0 : 0 ≤ cdf (gaussianReal 0 1) x := cdf_nonneg _ _
  have h1 : cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one _ _
  rw [abs_le]; constructor <;> linarith

/-- `gaussNoiseIntegrand q θ s` is always in `[0, 1]`. -/
theorem gaussNoiseIntegrand_mem_Icc (q θ s : ℝ) :
    0 ≤ gaussNoiseIntegrand q θ s ∧ gaussNoiseIntegrand q θ s ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  unfold gaussNoiseIntegrand
  have h := abs_le.mp (abs_two_mul_cdf_std_sub_one_le ((s - θ) / √q))
  nlinarith

/-! ### Gaussian Quadrant Maximization and Exact Correlated Identity -/

/-- `gaussianQuadrant p α α - α ^ 2` is maximized at `α = 1 / 2` for `p ∈ (0, 1)`. -/
private lemma gaussianQuadrant_diag_sub_sq_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    gaussianQuadrant p α α - α ^ 2 ≤ arcsin p / (2 * π) := by
  have hpabs : |p| < 1 := abs_lt.mpr ⟨by linarith, hp1⟩
  have hpabs_le : |p| ≤ 1 := hpabs.le
  set F : ℝ → ℝ := fun t => gaussianQuadrant p t t - t ^ 2
  have hFcont : Continuous F :=
    (continuous_gaussianQuadrant hpabs_le).comp (continuous_id.prodMk continuous_id) |>.sub
      (continuous_pow 2)
  have h1mp_pos : 0 < 1 - p := by linarith
  have h1mp2_pos : 0 < 1 - p ^ 2 := by nlinarith
  have hc_lt : (1 - p) / √(1 - p ^ 2) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr h1mp2_pos)]
    have hsq : (1 - p) ^ 2 < 1 - p ^ 2 := by nlinarith
    exact (Real.lt_sqrt h1mp_pos.le).mpr hsq
  have hc_pos : 0 < (1 - p) / √(1 - p ^ 2) := div_pos h1mp_pos (Real.sqrt_pos.mpr h1mp2_pos)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (2 * (Φ (((1 - p) / √(1 - p ^ 2)) * gaussianQuantile t) - t)) t := by
    intro t ht
    have hf1 := hasFDerivAt_gaussianQuadrant hpabs ht ht
    have hdiag : HasDerivAt (fun x : ℝ => (x, x)) (1, 1) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_id t)
    have hcomp : HasDerivAt (fun x : ℝ => gaussianQuadrant p x x) _ t :=
      (HasFDerivAt.comp (g := Function.uncurry (gaussianQuadrant p))
        (f := fun x : ℝ => (x, x)) t hf1 hdiag.hasFDerivAt).hasDerivAt
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hsub := hcomp.sub hsq
    refine hsub.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, FunLike.coe_add, FunLike.coe_smul,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_one]
    have harg : (gaussianQuantile t - p * gaussianQuantile t) / √(1 - p ^ 2) =
        (1 - p) / √(1 - p ^ 2) * gaussianQuantile t := by ring
    rw [harg]
    ring
  have hmono : MonotoneOn F (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hFcont.continuousOn ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ⟨ht.1, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
      rw [(hderiv t ht01).deriv]
      have hq_neg : gaussianQuantile t < 0 := by
        rw [← gaussianQuantile_half]
        exact strictMonoOn_gaussianQuantile ht01 (by norm_num) (by linarith [ht.2])
      have harg_gt : gaussianQuantile t < (1 - p) / √(1 - p ^ 2) * gaussianQuantile t := by
        nlinarith
      have hΦ_gt : t < Φ ((1 - p) / √(1 - p ^ 2) * gaussianQuantile t) := by
        calc t = Φ (gaussianQuantile t) := (cdf_gaussianQuantile ht01).symm
          _ < Φ ((1 - p) / √(1 - p ^ 2) * gaussianQuantile t) :=
              strictMono_cdf_gaussianReal 0 one_ne_zero harg_gt
      linarith
  have hanti : AntitoneOn F (Set.Icc (1 / 2) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1) hFcont.continuousOn ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ⟨by linarith [ht.1], ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      rw [(hderiv t ht01).deriv]
      have hq_pos : 0 < gaussianQuantile t := by
        rw [← gaussianQuantile_half]
        exact strictMonoOn_gaussianQuantile (by norm_num) ht01 (by linarith [ht.1])
      have harg_lt : (1 - p) / √(1 - p ^ 2) * gaussianQuantile t < gaussianQuantile t := by
        nlinarith
      have hΦ_lt : Φ ((1 - p) / √(1 - p ^ 2) * gaussianQuantile t) < t := by
        calc Φ ((1 - p) / √(1 - p ^ 2) * gaussianQuantile t)
            < Φ (gaussianQuantile t) := strictMono_cdf_gaussianReal 0 one_ne_zero harg_lt
          _ = t := cdf_gaussianQuantile ht01
      linarith
  have hFhalf : F (1 / 2) = arcsin p / (2 * π) := by
    simp only [F, gaussianQuadrant_half_half hpabs_le, Real.arccos_eq_pi_div_two_sub_arcsin]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [← hFhalf]
  rcases le_total α (1 / 2) with h | h
  · exact hmono ⟨hα0, h⟩ ⟨by norm_num, le_rfl⟩ h
  · exact hanti ⟨le_rfl, by norm_num⟩ ⟨h, hα1⟩ h

private lemma integral_prod_fst_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Integrable f μ) :
    ∫ p : α × β, f p.1 ∂μ.prod ν = ∫ a, f a ∂μ := by
  rw [integral_prod _ (hf.comp_fst ν)]
  simp [probReal_univ]

private lemma integral_prod_snd_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : β → ℝ} (hg : Integrable g ν) :
    ∫ p : α × β, g p.2 ∂μ.prod ν = ∫ b, g b ∂ν := by
  rw [integral_prod _ (hg.comp_snd μ)]
  simp [probReal_univ]

/-- Exact correlated-Gaussian evaluation of `∫ z, gaussNoiseIntegrand (1 - p) θ (√p * z)`. -/
private lemma integral_gaussNoiseIntegrand_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (θ : ℝ) :
    ∫ z, gaussNoiseIntegrand (1 - p) θ (√p * z) ∂gaussianReal 0 1 =
      4 * gaussianQuadrant p (Φ (-θ)) (Φ (-θ)) - 4 * Φ (-θ) + 1 := by
  set μ := gaussianReal 0 1
  set q := 1 - p
  have hq : 0 < q := by linarith
  have hpabs : |p| ≤ 1 := abs_le.mpr ⟨by linarith, hp1.le⟩
  let L : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (√p • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      √q • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    (√p • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      √q • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hL_apply (w : ℝ × (ℝ × ℝ)) :
      L w = (√p * w.1 + √q * w.2.1, √p * w.1 + √q * w.2.2) := by
    simp [L]
  let P3 : Measure (ℝ × (ℝ × ℝ)) := μ.prod (μ.prod μ)
  have hG_law : P3.map L = correlatedGaussian p := by
    have : IsGaussian (P3.map L) := inferInstance
    have hmean0 : ∫ x, x ∂μ = 0 := integral_id_gaussianReal
    have hvar1 : ∫ x, x ^ 2 ∂μ = 1 := by
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal] at hv
      exact_mod_cast hv
    have hmem2 : MemLp id 2 μ := memLp_id_gaussianReal (2 : ℝ≥0)
    have hint1 : Integrable (fun x : ℝ => x) μ := hmem2.integrable one_le_two
    have hint2 : Integrable (fun x : ℝ => x ^ 2) μ := hmem2.integrable_sq
    have hfst : ∫ x, x.1 ∂P3.map L = 0 := by
      rw [integral_map (by fun_prop) (by fun_prop)]
      simp only [hL_apply]
      have h1 : Integrable (fun w : ℝ × (ℝ × ℝ) => √p * w.1) P3 :=
        (hint1.const_mul √p).comp_fst (μ.prod μ)
      have h2 : Integrable (fun w : ℝ × (ℝ × ℝ) => √q * w.2.1) P3 :=
        ((hint1.const_mul √q).comp_fst μ).comp_snd μ
      rw [integral_add h1 h2,
        integral_prod_fst_prob μ (μ.prod μ) (hint1.const_mul √p),
        integral_const_mul, hmean0, mul_zero,
        integral_prod_snd_prob μ (μ.prod μ) ((hint1.const_mul √q).comp_fst μ),
        integral_prod_fst_prob μ μ (hint1.const_mul √q),
        integral_const_mul, hmean0, mul_zero, add_zero]
    have hsnd : ∫ x, x.2 ∂P3.map L = 0 := by
      rw [integral_map (by fun_prop) (by fun_prop)]
      simp only [hL_apply]
      have h1 : Integrable (fun w : ℝ × (ℝ × ℝ) => √p * w.1) P3 :=
        (hint1.const_mul √p).comp_fst (μ.prod μ)
      have h2 : Integrable (fun w : ℝ × (ℝ × ℝ) => √q * w.2.2) P3 :=
        ((hint1.const_mul √q).comp_snd μ).comp_snd μ
      rw [integral_add h1 h2,
        integral_prod_fst_prob μ (μ.prod μ) (hint1.const_mul √p),
        integral_const_mul, hmean0, mul_zero,
        integral_prod_snd_prob μ (μ.prod μ) ((hint1.const_mul √q).comp_snd μ),
        integral_prod_snd_prob μ μ (hint1.const_mul √q),
        integral_const_mul, hmean0, mul_zero, add_zero]
    have h11 : ∫ x, x.1 ^ 2 ∂P3.map L = 1 := by
      rw [integral_map (by fun_prop) (by fun_prop)]
      have hsq : (fun w : ℝ × (ℝ × ℝ) => (L w).1 ^ 2) =
          fun w => (p * w.1 ^ 2 + 2 * √p * √q * (w.1 * w.2.1)) + q * w.2.1 ^ 2 := funext fun w => by
        rw [hL_apply]; ring_nf; rw [Real.sq_sqrt hp0.le, Real.sq_sqrt hq.le]; ring
      rw [hsq]
      have hiA : Integrable (fun w : ℝ × (ℝ × ℝ) => p * w.1 ^ 2) P3 :=
        (hint2.const_mul p).comp_fst (μ.prod μ)
      have hiB : Integrable (fun w : ℝ × (ℝ × ℝ) => 2 * √p * √q * (w.1 * w.2.1)) P3 :=
        (hint1.mul_prod (hint1.comp_fst μ)).const_mul _
      have hiC : Integrable (fun w : ℝ × (ℝ × ℝ) => q * w.2.1 ^ 2) P3 :=
        ((hint2.const_mul q).comp_fst μ).comp_snd μ
      have hiAB : Integrable (fun w : ℝ × (ℝ × ℝ) =>
          p * w.1 ^ 2 + 2 * √p * √q * (w.1 * w.2.1)) P3 := hiA.add hiB
      rw [integral_add hiAB hiC, integral_add hiA hiB]
      have hA : ∫ w : ℝ × (ℝ × ℝ), p * w.1 ^ 2 ∂P3 = p := by
        rw [integral_prod_fst_prob μ (μ.prod μ) (hint2.const_mul p),
          integral_const_mul, hvar1, mul_one]
      have hB : ∫ w : ℝ × (ℝ × ℝ), 2 * √p * √q * (w.1 * w.2.1) ∂P3 = 0 := by
        rw [integral_const_mul, integral_prod_mul (f := fun x : ℝ => x)
          (g := fun u : ℝ × ℝ => u.1), hmean0, zero_mul, mul_zero]
      have hC : ∫ w : ℝ × (ℝ × ℝ), q * w.2.1 ^ 2 ∂P3 = q := by
        rw [integral_prod_snd_prob μ (μ.prod μ) ((hint2.const_mul q).comp_fst μ),
          integral_prod_fst_prob μ μ (hint2.const_mul q), integral_const_mul, hvar1, mul_one]
      rw [hA, hB, hC]; linarith
    have h22 : ∫ x, x.2 ^ 2 ∂P3.map L = 1 := by
      rw [integral_map (by fun_prop) (by fun_prop)]
      have hsq : (fun w : ℝ × (ℝ × ℝ) => (L w).2 ^ 2) =
          fun w => (p * w.1 ^ 2 + 2 * √p * √q * (w.1 * w.2.2)) + q * w.2.2 ^ 2 := funext fun w => by
        rw [hL_apply]; ring_nf; rw [Real.sq_sqrt hp0.le, Real.sq_sqrt hq.le]; ring
      rw [hsq]
      have hiA : Integrable (fun w : ℝ × (ℝ × ℝ) => p * w.1 ^ 2) P3 :=
        (hint2.const_mul p).comp_fst (μ.prod μ)
      have hiB : Integrable (fun w : ℝ × (ℝ × ℝ) => 2 * √p * √q * (w.1 * w.2.2)) P3 :=
        (hint1.mul_prod (hint1.comp_snd μ)).const_mul _
      have hiC : Integrable (fun w : ℝ × (ℝ × ℝ) => q * w.2.2 ^ 2) P3 :=
        ((hint2.const_mul q).comp_snd μ).comp_snd μ
      have hiAB : Integrable (fun w : ℝ × (ℝ × ℝ) =>
          p * w.1 ^ 2 + 2 * √p * √q * (w.1 * w.2.2)) P3 := hiA.add hiB
      rw [integral_add hiAB hiC, integral_add hiA hiB]
      have hA : ∫ w : ℝ × (ℝ × ℝ), p * w.1 ^ 2 ∂P3 = p := by
        rw [integral_prod_fst_prob μ (μ.prod μ) (hint2.const_mul p),
          integral_const_mul, hvar1, mul_one]
      have hB : ∫ w : ℝ × (ℝ × ℝ), 2 * √p * √q * (w.1 * w.2.2) ∂P3 = 0 := by
        rw [integral_const_mul, integral_prod_mul (f := fun x : ℝ => x)
          (g := fun u : ℝ × ℝ => u.2), hmean0, zero_mul, mul_zero]
      have hC : ∫ w : ℝ × (ℝ × ℝ), q * w.2.2 ^ 2 ∂P3 = q := by
        rw [integral_prod_snd_prob μ (μ.prod μ) ((hint2.const_mul q).comp_snd μ),
          integral_prod_snd_prob μ μ (hint2.const_mul q), integral_const_mul, hvar1, mul_one]
      rw [hA, hB, hC]; linarith
    have h12 : ∫ x, x.1 * x.2 ∂P3.map L = p := by
      rw [integral_map (by fun_prop) (by fun_prop)]
      have hmul : (fun w : ℝ × (ℝ × ℝ) => (L w).1 * (L w).2) =
          fun w => ((p * w.1 ^ 2 + √p * √q * (w.1 * w.2.2)) + √p * √q * (w.1 * w.2.1)) +
            q * (w.2.1 * w.2.2) := funext fun w => by
        rw [hL_apply]; ring_nf; rw [Real.sq_sqrt hp0.le, Real.sq_sqrt hq.le]; ring
      rw [hmul]
      have hiA : Integrable (fun w : ℝ × (ℝ × ℝ) => p * w.1 ^ 2) P3 :=
        (hint2.const_mul p).comp_fst (μ.prod μ)
      have hiB : Integrable (fun w : ℝ × (ℝ × ℝ) => √p * √q * (w.1 * w.2.2)) P3 :=
        (hint1.mul_prod (hint1.comp_snd μ)).const_mul _
      have hiC : Integrable (fun w : ℝ × (ℝ × ℝ) => √p * √q * (w.1 * w.2.1)) P3 :=
        (hint1.mul_prod (hint1.comp_fst μ)).const_mul _
      have hiD : Integrable (fun w : ℝ × (ℝ × ℝ) => q * (w.2.1 * w.2.2)) P3 :=
        ((hint1.mul_prod hint1).const_mul q).comp_snd μ
      have hiAB : Integrable (fun w : ℝ × (ℝ × ℝ) =>
          p * w.1 ^ 2 + √p * √q * (w.1 * w.2.2)) P3 := hiA.add hiB
      have hiABC : Integrable (fun w : ℝ × (ℝ × ℝ) =>
          (p * w.1 ^ 2 + √p * √q * (w.1 * w.2.2)) + √p * √q * (w.1 * w.2.1)) P3 := hiAB.add hiC
      rw [integral_add hiABC hiD, integral_add hiAB hiC, integral_add hiA hiB]
      have hA : ∫ w : ℝ × (ℝ × ℝ), p * w.1 ^ 2 ∂P3 = p := by
        rw [integral_prod_fst_prob μ (μ.prod μ) (hint2.const_mul p),
          integral_const_mul, hvar1, mul_one]
      have hB : ∫ w : ℝ × (ℝ × ℝ), √p * √q * (w.1 * w.2.2) ∂P3 = 0 := by
        rw [integral_const_mul, integral_prod_mul (f := fun x : ℝ => x)
          (g := fun u : ℝ × ℝ => u.2), hmean0, zero_mul, mul_zero]
      have hC : ∫ w : ℝ × (ℝ × ℝ), √p * √q * (w.1 * w.2.1) ∂P3 = 0 := by
        rw [integral_const_mul, integral_prod_mul (f := fun x : ℝ => x)
          (g := fun u : ℝ × ℝ => u.1), hmean0, zero_mul, mul_zero]
      have hD : ∫ w : ℝ × (ℝ × ℝ), q * (w.2.1 * w.2.2) ∂P3 = 0 := by
        rw [integral_prod_snd_prob μ (μ.prod μ) ((hint1.mul_prod hint1).const_mul q),
          integral_const_mul, integral_prod_mul (f := fun x : ℝ => x) (g := fun y : ℝ => y),
          hmean0, zero_mul, mul_zero]
      rw [hA, hB, hC, hD]; ring
    exact eq_correlatedGaussian hpabs hfst hsnd h11 h22 h12
  let g : ℝ → ℝ := fun x => sgn (x - θ)
  have hgm : Measurable g := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le measurable_const (measurable_id.sub measurable_const)
  have hg_int_P3 : Integrable (fun w : ℝ × (ℝ × ℝ) => g (L w).1 * g (L w).2) P3 :=
    Integrable.of_bound
      (((hgm.comp (measurable_fst.comp L.continuous.measurable)).mul
        (hgm.comp (measurable_snd.comp L.continuous.measurable))).aestronglyMeasurable) 1
      (ae_of_all _ fun w => by simp [g, Real.norm_eq_abs, abs_sgn])
  have hLHS : ∫ w, g (L w).1 * g (L w).2 ∂P3 =
      ∫ z, gaussNoiseIntegrand q θ (√p * z) ∂μ := by
    rw [integral_prod _ hg_int_P3]
    congr 1; ext z
    have hinner : ∫ u : ℝ × ℝ, g (√p * z + √q * u.1) * g (√p * z + √q * u.2) ∂μ.prod μ =
        (∫ y, g (√p * z + √q * y) ∂μ) * (∫ y, g (√p * z + √q * y) ∂μ) :=
      integral_prod_mul (f := fun y => g (√p * z + √q * y)) (g := fun y => g (√p * z + √q * y))
    simp only [hL_apply]
    rw [hinner, ← sq]
    unfold gaussNoiseIntegrand
    congr 1
    have h1 : ∀ y : ℝ, g (√p * z + √q * y) =
        2 * ({y : ℝ | -y ≤ (√p * z - θ) / √q}.indicator (1 : ℝ → ℝ) y) - 1 := fun y => by
      have hiff : 0 ≤ √p * z + √q * y - θ ↔ -y ≤ (√p * z - θ) / √q := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hq)]; constructor <;> intro h <;> linarith
      simp only [g, sgn, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, hiff]
      split_ifs <;> norm_num
    simp_rw [h1]
    have hmS : MeasurableSet {y : ℝ | -y ≤ (√p * z - θ) / √q} :=
      measurableSet_le measurable_neg measurable_const
    have hI2 : Integrable (fun y : ℝ => 2 * {y : ℝ | -y ≤ (√p * z - θ) / √q}.indicator
        (1 : ℝ → ℝ) y) μ := ((integrable_const (1 : ℝ)).indicator hmS).const_mul 2
    rw [integral_sub hI2 (integrable_const 1),
      integral_const_mul, integral_indicator_one hmS, integral_const, probReal_univ, one_smul]
    have hneg : μ.real {y : ℝ | -y ≤ (√p * z - θ) / √q} = Φ ((√p * z - θ) / √q) := by
      have hmap := gaussianReal_zero_map_neg (1 : ℝ≥0)
      have hmI : MeasurableSet (Set.Iic ((√p * z - θ) / √q)) := measurableSet_Iic
      have hpre : (fun y : ℝ => -y) ⁻¹' Set.Iic ((√p * z - θ) / √q) =
          {y : ℝ | -y ≤ (√p * z - θ) / √q} := rfl
      rw [← hpre, ← map_measureReal_apply measurable_neg hmI, hmap]
      exact (cdf_eq_real _ _).symm
    rw [hneg]
  have hRHS : ∫ w, g (L w).1 * g (L w).2 ∂P3 =
      4 * gaussianQuadrant p (Φ (-θ)) (Φ (-θ)) - 4 * Φ (-θ) + 1 := by
    have hmap_int : ∫ w, g (L w).1 * g (L w).2 ∂P3 =
        ∫ x, g x.1 * g x.2 ∂correlatedGaussian p := by
      rw [← hG_law]
      exact (integral_map (f := fun x : ℝ × ℝ => g x.1 * g x.2)
        L.continuous.measurable.aemeasurable
        (((hgm.comp measurable_fst).mul (hgm.comp measurable_snd)).aestronglyMeasurable)).symm
    rw [hmap_int]
    let A : Set (ℝ × ℝ) := {x | θ ≤ x.1}
    let B : Set (ℝ × ℝ) := {x | θ ≤ x.2}
    have hAm : MeasurableSet A := measurableSet_le measurable_const measurable_fst
    have hBm : MeasurableSet B := measurableSet_le measurable_const measurable_snd
    have hpt : (fun x : ℝ × ℝ => g x.1 * g x.2) =
        fun x => ((4 * (A ∩ B).indicator (1 : ℝ × ℝ → ℝ) x -
          2 * A.indicator (1 : ℝ × ℝ → ℝ) x) -
          2 * B.indicator (1 : ℝ × ℝ → ℝ) x) + 1 := funext fun x => by
      simp only [g, sgn, A, B, Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.one_apply]
      by_cases h1 : θ ≤ x.1 <;> by_cases h2 : θ ≤ x.2
      · simp [h1, h2, show 0 ≤ x.1 - θ by linarith, show 0 ≤ x.2 - θ by linarith]; norm_num
      · simp [h1, h2, show 0 ≤ x.1 - θ by linarith, show ¬ 0 ≤ x.2 - θ by linarith]; norm_num
      · simp [h1, h2, show ¬ 0 ≤ x.1 - θ by linarith, show 0 ≤ x.2 - θ by linarith]; norm_num
      · simp [h1, h2, show ¬ 0 ≤ x.1 - θ by linarith, show ¬ 0 ≤ x.2 - θ by linarith]
    rw [hpt]
    have hiAB : Integrable (fun x => 4 * (A ∩ B).indicator (1 : ℝ × ℝ → ℝ) x)
        (correlatedGaussian p) := ((integrable_const 1).indicator (hAm.inter hBm)).const_mul 4
    have hiA : Integrable (fun x => 2 * A.indicator (1 : ℝ × ℝ → ℝ) x) (correlatedGaussian p) :=
      ((integrable_const 1).indicator hAm).const_mul 2
    have hiB : Integrable (fun x => 2 * B.indicator (1 : ℝ × ℝ → ℝ) x) (correlatedGaussian p) :=
      ((integrable_const 1).indicator hBm).const_mul 2
    have hiABA : Integrable (fun x =>
        4 * (A ∩ B).indicator (1 : ℝ × ℝ → ℝ) x - 2 * A.indicator (1 : ℝ × ℝ → ℝ) x)
        (correlatedGaussian p) := hiAB.sub hiA
    have hiABAB : Integrable (fun x =>
        (4 * (A ∩ B).indicator (1 : ℝ × ℝ → ℝ) x - 2 * A.indicator (1 : ℝ × ℝ → ℝ) x) -
          2 * B.indicator (1 : ℝ × ℝ → ℝ) x) (correlatedGaussian p) := hiABA.sub hiB
    rw [integral_add hiABAB (integrable_const 1),
      integral_sub hiABA hiB, integral_sub hiAB hiA,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator_one (hAm.inter hBm), integral_indicator_one hAm,
      integral_indicator_one hBm, integral_const, probReal_univ, one_smul]
    have hAB_val : (correlatedGaussian p).real (A ∩ B) =
        gaussianQuadrant p (Φ (-θ)) (Φ (-θ)) := by
      rw [gaussianQuadrant_def]
      have hneg := correlatedGaussian_map_neg hpabs
      have hset : {x : ℝ × ℝ | Φ x.1 ≤ Φ (-θ) ∧ Φ x.2 ≤ Φ (-θ)} =
          {x : ℝ × ℝ | x.1 ≤ -θ ∧ x.2 ≤ -θ} := by
        ext x; simp only [Set.mem_ofPred_eq,
          (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le]
      have hm_neg : MeasurableSet {x : ℝ × ℝ | x.1 ≤ -θ ∧ x.2 ≤ -θ} :=
        (measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_le measurable_snd measurable_const)
      rw [hset]
      conv_rhs => rw [← hneg]
      rw [map_measureReal_apply measurable_neg hm_neg]
      congr 1; ext x
      simp only [A, B, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Prod.fst_neg,
        Prod.snd_neg, neg_le_neg_iff]
    have hm_ge : MeasurableSet {y : ℝ | θ ≤ y} := measurableSet_le measurable_const measurable_id
    have hA_val : (correlatedGaussian p).real A = Φ (-θ) := by
      have h1 : (correlatedGaussian p).real A = (gaussianReal 0 1).real {y : ℝ | θ ≤ y} := by
        rw [← correlatedGaussian_map_fst p, map_measureReal_apply measurable_fst hm_ge]
        rfl
      rw [h1]
      have hpre : (fun y : ℝ => -y) ⁻¹' Set.Iic (-θ) = {y : ℝ | θ ≤ y} := by
        ext y; simp
      rw [← hpre, ← map_measureReal_apply measurable_neg measurableSet_Iic,
        gaussianReal_zero_map_neg 1, ← cdf_eq_real]
    have hB_val : (correlatedGaussian p).real B = Φ (-θ) := by
      have h1 : (correlatedGaussian p).real B = (gaussianReal 0 1).real {y : ℝ | θ ≤ y} := by
        rw [← correlatedGaussian_map_snd hpabs, map_measureReal_apply measurable_snd hm_ge]
        rfl
      rw [h1]
      have hpre : (fun y : ℝ => -y) ⁻¹' Set.Iic (-θ) = {y : ℝ | θ ≤ y} := by
        ext y; simp
      rw [← hpre, ← map_measureReal_apply measurable_neg measurableSet_Iic,
        gaussianReal_zero_map_neg 1, ← cdf_eq_real]
    rw [hAB_val, hA_val, hB_val]; ring
  rw [← hLHS, hRHS]

/-- Upper bound for shifted Gaussian noise stability: for `p ∈ (0, 1)` and any `θ : ℝ`,
`∫ z, gaussNoiseIntegrand (1 - p) θ (√p * z) - (2 Φ(-θ) - 1)² ≤ (2/π) arcsin p`. -/
theorem integral_gaussNoiseIntegrand_sub_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (θ : ℝ) :
    ∫ z, gaussNoiseIntegrand (1 - p) θ (√p * z) ∂gaussianReal 0 1 -
        (2 * cdf (gaussianReal 0 1) (-θ) - 1) ^ 2 ≤
      2 / π * arcsin p := by
  rw [integral_gaussNoiseIntegrand_eq hp0 hp1 θ]
  have hq := gaussianQuadrant_diag_sub_sq_le hp0 hp1 (α := Φ (-θ))
    (cdf_nonneg (gaussianReal 0 1) (-θ)) (cdf_le_one (gaussianReal 0 1) (-θ))
  have hid : 4 * gaussianQuadrant p (Φ (-θ)) (Φ (-θ)) - 4 * Φ (-θ) + 1 - (2 * Φ (-θ) - 1) ^ 2 =
      4 * (gaussianQuadrant p (Φ (-θ)) (Φ (-θ)) - Φ (-θ) ^ 2) := by ring
  calc 4 * gaussianQuadrant p (Φ (-θ)) (Φ (-θ)) - 4 * Φ (-θ) + 1 - (2 * Φ (-θ) - 1) ^ 2
      = 4 * (gaussianQuadrant p (Φ (-θ)) (Φ (-θ)) - Φ (-θ) ^ 2) := hid
    _ ≤ 4 * (arcsin p / (2 * π)) := by linarith
    _ = 2 / π * arcsin p := by ring

/-- Exact Sheppard evaluation at `θ = 0`: for `p ∈ (0, 1)`,
`∫ z, gaussNoiseIntegrand (1 - p) 0 (√p * z) = (2/π) arcsin p`. -/
theorem integral_gaussNoiseIntegrand_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ z, gaussNoiseIntegrand (1 - p) 0 (√p * z) ∂gaussianReal 0 1 = 2 / π * arcsin p := by
  rw [integral_gaussNoiseIntegrand_eq hp0 hp1 0, neg_zero]
  have hΦ0 : Φ 0 = 1 / 2 := by
    simpa [Φ] using cdf_gaussianReal_zero_zero (v := 1) one_ne_zero
  have hpabs : |p| ≤ 1 := abs_le.mpr ⟨by linarith, hp1.le⟩
  rw [hΦ0, gaussianQuadrant_half_half hpabs, Real.arccos_eq_pi_div_two_sub_arcsin]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ### Smoothness and Total-Variation Estimates for `gaussNoiseIntegrand` -/

private lemma abs_mul_exp_neg_half_sq_le (y : ℝ) : |y| * exp (-(y ^ 2 / 2)) ≤ 1 := by
  have hexp : 1 + y ^ 2 / 2 ≤ exp (y ^ 2 / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (y ^ 2 / 2)
  have hpos : 0 < exp (y ^ 2 / 2) := exp_pos _
  rw [exp_neg, ← div_eq_mul_inv, div_le_one hpos]
  nlinarith [sq_abs y, sq_nonneg (|y| - 1)]

private lemma sq_mul_exp_neg_half_sq_le (y : ℝ) : y ^ 2 * exp (-(y ^ 2 / 2)) ≤ 2 := by
  have hexp : 1 + y ^ 2 / 2 ≤ exp (y ^ 2 / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (y ^ 2 / 2)
  have hpos : 0 < exp (y ^ 2 / 2) := exp_pos _
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
  linarith

private lemma gaussianPDFReal_std_le_one (y : ℝ) : φ y ≤ 1 := by
  have h := gaussianPDFReal_le 0 1 y
  have hsq : (1 : ℝ) ≤ √(2 * π * (1 : ℝ≥0)) := by
    rw [NNReal.coe_one, mul_one]
    exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  exact h.trans (inv_le_one_of_one_le₀ hsq)

private lemma hasDerivAt_stdPhi (y : ℝ) : HasDerivAt Φ (φ y) y :=
  hasDerivAt_cdf_gaussianReal 0 one_ne_zero y

private lemma hasDerivAt_stdPdf (y : ℝ) : HasDerivAt φ (-y * φ y) y := by
  have hfun : φ = fun x : ℝ => (√(2 * π))⁻¹ * exp (-(x ^ 2 / 2)) := by
    ext x; simp [φ, gaussianPDFReal, div_eq_mul_inv, mul_comm, mul_left_comm]
  rw [hfun]
  have hd : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-y) y := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
    exact h1.neg
  have h1 := (hd.exp).const_mul (√(2 * π))⁻¹
  convert h1 using 1
  ring

private lemma contDiff_gaussNoiseIntegrand (q θ : ℝ) :
    ContDiff ℝ 3 (gaussNoiseIntegrand q θ) := by
  unfold gaussNoiseIntegrand
  have hΦ : ContDiff ℝ 3 Φ := (contDiff_cdf_gaussianReal 0 one_ne_zero).of_le (by simp)
  have hlin : ContDiff ℝ 3 (fun s : ℝ => (s - θ) / √q) :=
    (contDiff_id.sub contDiff_const).div_const _
  exact ((contDiff_const.mul (hΦ.comp hlin)).sub contDiff_const).pow 2

private lemma abs_iteratedDeriv_three_gaussNoiseIntegrand_le {q : ℝ} (hq : 0 < q) (θ s : ℝ) :
    |iteratedDeriv 3 (gaussNoiseIntegrand q θ) s| ≤ 36 / (√q) ^ 3 := by
  set c := (√q)⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hq)
  let u : ℝ → ℝ := fun x => 2 * Φ (c * (x - θ)) - 1
  let d1 : ℝ → ℝ := fun x => 4 * c * u x * φ (c * (x - θ))
  let d2 : ℝ → ℝ := fun x =>
    4 * c ^ 2 * (2 * φ (c * (x - θ)) ^ 2 - c * (x - θ) * u x * φ (c * (x - θ)))
  let d3 : ℝ → ℝ := fun x =>
    4 * c ^ 3 * (-6 * (c * (x - θ)) * φ (c * (x - θ)) ^ 2 +
      ((c * (x - θ)) ^ 2 - 1) * u x * φ (c * (x - θ)))
  have hlin (x : ℝ) : HasDerivAt (fun t : ℝ => c * (t - θ)) c x := by
    simpa using ((hasDerivAt_id x).sub_const θ).const_mul c
  have hu (x : ℝ) : HasDerivAt u (2 * c * φ (c * (x - θ))) x :=
    ((((hasDerivAt_stdPhi (c * (x - θ))).comp x (hlin x)).const_mul 2).sub_const 1).congr_deriv
      (by ring)
  have hφ (x : ℝ) : HasDerivAt (fun t => φ (c * (t - θ)))
      (-c * (c * (x - θ)) * φ (c * (x - θ))) x := by
    have h1 := HasDerivAt.comp (h₂ := φ) (h := fun t => c * (t - θ)) x
      (hasDerivAt_stdPdf (c * (x - θ))) (hlin x)
    exact h1.congr_deriv (by ring)
  have h0eq : gaussNoiseIntegrand q θ = fun x => u x ^ 2 := by
    ext x; simp [gaussNoiseIntegrand, u, c, div_eq_inv_mul]
  have hd1 (x : ℝ) : HasDerivAt (gaussNoiseIntegrand q θ) (d1 x) x := by
    rw [h0eq]
    exact ((hu x).pow 2).congr_deriv (by simp only [d1]; norm_num; ring)
  have hd2 (x : ℝ) : HasDerivAt d1 (d2 x) x :=
    (((hu x).const_mul (4 * c)).mul (hφ x)).congr_deriv (by simp only [d2]; ring)
  have hd3 (x : ℝ) : HasDerivAt d2 (d3 x) x := by
    have hA : HasDerivAt (fun t => 2 * φ (c * (t - θ)) ^ 2)
        (2 * (2 * φ (c * (x - θ)) * (-c * (c * (x - θ)) * φ (c * (x - θ))))) x :=
      (((hφ x).pow 2).const_mul 2).congr_deriv (by norm_num)
    have hB : HasDerivAt (fun t => c * (t - θ) * u t * φ (c * (t - θ)))
        ((c * u x + c * (x - θ) * (2 * c * φ (c * (x - θ)))) * φ (c * (x - θ)) +
          c * (x - θ) * u x * (-c * (c * (x - θ)) * φ (c * (x - θ)))) x :=
      (((hlin x).mul (hu x)).mul (hφ x))
    exact ((hA.sub hB).const_mul (4 * c ^ 2)).congr_deriv (by simp only [d3]; ring)
  have hiter3 : iteratedDeriv 3 (gaussNoiseIntegrand q θ) s = d3 s := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (gaussNoiseIntegrand q θ) = d1 := funext fun x => (hd1 x).deriv
    have h2 : deriv d1 = d2 := funext fun x => (hd2 x).deriv
    rw [h1, h2]
    exact (hd3 s).deriv
  rw [hiter3]
  set y := c * (s - θ)
  have hφ_eq : φ y = (√(2 * π))⁻¹ * exp (-(y ^ 2 / 2)) := by
    simp [φ, gaussianPDFReal, div_eq_mul_inv, mul_comm, mul_left_comm]
  have hinv_le : (√(2 * π))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
  have hφ_le1 : φ y ≤ 1 := gaussianPDFReal_std_le_one y
  have hφ_nn : 0 ≤ φ y := gaussianPDFReal_nonneg _ _ _
  have hyφ : |y| * φ y ≤ 1 := by
    rw [hφ_eq, ← mul_assoc, mul_comm |y|, mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hinv_le).trans (abs_mul_exp_neg_half_sq_le y)
  have hy2φ : y ^ 2 * φ y ≤ 2 := by
    rw [hφ_eq, ← mul_assoc, mul_comm (y ^ 2), mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hinv_le).trans (sq_mul_exp_neg_half_sq_le y)
  have hu_le : |u s| ≤ 1 := abs_two_mul_cdf_std_sub_one_le y
  have hterm1 : |(-6 : ℝ) * y * φ y ^ 2| ≤ 6 := by
    have : |(-6 : ℝ) * y * φ y ^ 2| = 6 * (|y| * φ y) * φ y := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6),
        abs_of_nonneg (sq_nonneg (φ y)), sq]; ring
    rw [this]
    nlinarith
  have hterm2 : |(y ^ 2 - 1) * u s * φ y| ≤ 3 := by
    calc |(y ^ 2 - 1) * u s * φ y|
        = |y ^ 2 - 1| * |u s| * φ y := by
            rw [abs_mul, abs_mul, abs_of_nonneg hφ_nn]
      _ ≤ (y ^ 2 + 1) * 1 * φ y := by
            have hab : |y ^ 2 - 1| ≤ y ^ 2 + 1 := by
              calc |y ^ 2 - 1| ≤ |y ^ 2| + |1| := abs_sub _ _
                _ = y ^ 2 + 1 := by simp [abs_of_nonneg (sq_nonneg y)]
            gcongr
      _ = y ^ 2 * φ y + φ y := by ring
      _ ≤ 3 := by linarith
  have hsum : |-6 * y * φ y ^ 2 + (y ^ 2 - 1) * u s * φ y| ≤ 9 :=
    (abs_add_le _ _).trans (by linarith)
  have hd3_le : |d3 s| ≤ 4 * c ^ 3 * 9 := by
    simp only [d3, abs_mul, abs_of_pos (show 0 < 4 * c ^ 3 by positivity)]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hce : 4 * c ^ 3 * 9 = 36 / (√q) ^ 3 := by
    simp only [c, inv_pow, div_eq_mul_inv]; ring
  linarith

/-! ### Discrete-to-Gaussian Replacement for `gaussNoiseIntegrand` -/

private lemma integral_abs_cube_gaussianReal_std_le_two :
    ∫ x, |x| ^ 3 ∂gaussianReal 0 1 ≤ 2 := by
  have hmem3 : MemLp id 3 (gaussianReal 0 1) := memLp_id_gaussianReal (3 : ℝ≥0)
  have hint_g : Integrable (fun x : ℝ => |x| ^ 3) (gaussianReal 0 1) := by
    have := hmem3.integrable_norm_rpow (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by simp)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp [Real.norm_eq_abs]
  have hint_vol : Integrable (fun x : ℝ => |x| ^ 3 * φ x) volume := by
    have h := (integrable_gaussianReal_iff_integrable_mul_gaussianPDFReal (μ := 0) (v := 1)
      (g := fun x : ℝ => |x| ^ 3) one_ne_zero).1 hint_g
    refine h.congr (ae_of_all _ fun x => ?_)
    simp [φ, mul_comm]
  have heq : ∫ x, |x| ^ 3 ∂gaussianReal 0 1 = ∫ x, |x| ^ 3 * φ x := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1; ext x; simp [φ, smul_eq_mul, mul_comm]
  rw [heq]
  have hsplit : ∫ x, |x| ^ 3 * φ x =
      (∫ x in Set.Iic (0 : ℝ), |x| ^ 3 * φ x) + (∫ x in Set.Ioi (0 : ℝ), |x| ^ 3 * φ x) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_vol.integrableOn hint_vol.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have heven : ∫ x in Set.Iic (0 : ℝ), |x| ^ 3 * φ x = ∫ x in Set.Ioi (0 : ℝ), |x| ^ 3 * φ x := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => |x| ^ 3 * φ x)
    rw [neg_zero] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    have hφe : φ (-x) = φ x := by simp [φ, gaussianPDFReal]
    rw [abs_neg, hφe]
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), |x| ^ 3 * φ x = 2 * φ 0 := by
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), |x| ^ 3 * φ x =
        ∫ x in Set.Ioi (0 : ℝ), x ^ 3 * φ x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        rw [abs_of_pos hx.out]
    rw [hcongr]
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -(t ^ 2 + 2) * φ t) (x ^ 3 * φ x) x := fun x _ => by
      have hd1 : HasDerivAt (fun t : ℝ => -(t ^ 2 + 2)) (-2 * x) x := by
        have := ((hasDerivAt_pow 2 x).add_const 2).neg
        convert this using 1; ring
      convert hd1.mul (hasDerivAt_stdPdf x) using 1; ring
    have htend : Filter.Tendsto (fun x : ℝ => -(x ^ 2 + 2) * φ x) Filter.atTop (𝓝 0) := by
      have hdom : ∀ᶠ x : ℝ in Filter.atTop, ‖-(x ^ 2 + 2) * φ x‖ ≤ 24 / x := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        have hexp : x ^ 3 / 8 ≤ exp (x ^ 2 / 2) := by
          have h1 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h1
          have hx4 : x ^ 3 ≤ x ^ 4 := by nlinarith
          nlinarith
        have hφ_le : φ x ≤ 8 / x ^ 3 := by
          have hφe : φ x = (√(2 * π))⁻¹ * (exp (x ^ 2 / 2))⁻¹ := by
            simp [φ, gaussianPDFReal, exp_neg, div_eq_mul_inv, mul_comm, mul_left_comm]
          rw [hφe]
          have hinv1 : (√(2 * π))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
          have hinv2 : (exp (x ^ 2 / 2))⁻¹ ≤ 8 / x ^ 3 := by
            rw [inv_le_comm₀ (exp_pos _) (by positivity)]
            simpa [div_eq_mul_inv] using hexp
          exact (mul_le_of_le_one_left (by positivity) hinv1).trans hinv2
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity),
          abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        calc (x ^ 2 + 2) * φ x ≤ (3 * x ^ 2) * (8 / x ^ 3) :=
              mul_le_mul (by nlinarith) hφ_le (gaussianPDFReal_nonneg _ _ _) (by positivity)
          _ = 24 / x := by field_simp; ring
      exact squeeze_zero_norm' hdom (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (hint_vol.integrableOn.congr_fun (fun x hx => by simp [abs_of_pos hx.out]) measurableSet_Ioi)
      htend
    simpa using hftc
  rw [hsplit, heven, hIoi]
  have hφ0 : φ 0 ≤ 1 / 2 := by
    have h := gaussianPDFReal_le 0 1 0
    have hsq : (2 : ℝ) ≤ √(2 * π * (1 : ℝ≥0)) := by
      rw [NNReal.coe_one, mul_one]
      exact (Real.le_sqrt (by norm_num) (by linarith [Real.pi_gt_three])).mpr
        (by linarith [Real.pi_gt_three])
    exact h.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) hsq)
  linarith

/-- For `q ≥ 1 / 2`, third-derivative invariance replaces a regular Rademacher sum by a Gaussian
inside `gaussNoiseIntegrand q θ` with error `≤ 54 · ε · ∑ a_i²`. -/
theorem abs_expect_gaussNoiseIntegrand_sub_of_q_ge_half {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : ι → ℝ) {ε q : ℝ} (ha_inf : ∀ i, |a i| ≤ ε)
    (hq : 1 / 2 ≤ q) (θ : ℝ) :
    let p := ∑ i, a i ^ 2
    |𝔼 x : ι → Bool, gaussNoiseIntegrand q θ (∑ i, a i * signVal (x i)) -
        ∫ z, gaussNoiseIntegrand q θ (√p * z) ∂gaussianReal 0 1| ≤ 54 * ε * p := by
  intro p
  have hq0 : 0 < q := by linarith
  have hp0 : 0 ≤ p := sum_nonneg fun _ _ => sq_nonneg _
  let μ : ι → Measure ℝ := fun i => rademacher.map (a i * ·)
  let ν : ι → Measure ℝ := fun i => (gaussianReal 0 1).map (a i * ·)
  have hPμ : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul (a i)).aemeasurable).2 inferInstance
  have hPν : ∀ i, IsProbabilityMeasure (ν i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul (a i)).aemeasurable).2 inferInstance
  have hμ3 : ∀ i, MemLp id 3 (μ i) := fun i => by
    have h := hasInvarianceMoments_rademacher.memLp_four.mono_exponent
      (by norm_num : (3 : ℝ≥0∞) ≤ 4)
    have hcomp : MemLp (fun s : ℝ => a i * s) 3 rademacher := h.const_mul (a i)
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (measurable_const_mul (a i)).aemeasurable).mpr hcomp
  have hν3 : ∀ i, MemLp id 3 (ν i) := fun i => by
    have h : MemLp id 3 (gaussianReal 0 1) := memLp_id_gaussianReal (3 : ℝ≥0)
    have hcomp : MemLp (fun s : ℝ => a i * s) 3 (gaussianReal 0 1) := h.const_mul (a i)
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (measurable_const_mul (a i)).aemeasurable).mpr hcomp
  have hμ1 : ∀ i, ∫ s, s ∂μ i = 0 := fun i => by
    rw [integral_map (f := fun s : ℝ => s) (measurable_const_mul (a i)).aemeasurable
      measurable_id.aestronglyMeasurable, integral_rademacher]; ring
  have hν1 : ∀ i, ∫ s, s ∂ν i = 0 := fun i => by
    rw [integral_map (f := fun s : ℝ => s) (measurable_const_mul (a i)).aemeasurable
      measurable_id.aestronglyMeasurable, integral_const_mul,
      integral_id_gaussianReal, mul_zero]
  have hμ2 : ∀ i, ∫ s, s ^ 2 ∂μ i = a i ^ 2 := fun i => by
    rw [integral_map (f := fun s : ℝ => s ^ 2) (measurable_const_mul (a i)).aemeasurable
      (by fun_prop), integral_rademacher]; ring
  have hν2 : ∀ i, ∫ s, s ^ 2 ∂ν i = a i ^ 2 := fun i => by
    rw [integral_map (f := fun s : ℝ => s ^ 2) (measurable_const_mul (a i)).aemeasurable
      (by fun_prop)]
    simp_rw [mul_pow]
    rw [integral_const_mul]
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal] at hv
    have hv' : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by exact_mod_cast hv
    rw [hv', mul_one]
  have hC : ∀ y, |iteratedDeriv 3 (gaussNoiseIntegrand q θ) y| ≤ 36 / (√q) ^ 3 :=
    abs_iteratedDeriv_three_gaussNoiseIntegrand_le hq0 θ
  have hinv := abs_integral_comp_sum_sub_le μ ν hμ3 hν3 (fun i => by rw [hμ1, hν1])
    (fun i => by rw [hμ2, hν2]) (contDiff_gaussNoiseIntegrand q θ) hC
  have hsum_cont : Continuous (fun z : ι → ℝ => ∑ i, z i) := by fun_prop
  have hLHS_eq : ∫ z, gaussNoiseIntegrand q θ (∑ i, z i) ∂Measure.pi μ =
      𝔼 x : ι → Bool, gaussNoiseIntegrand q θ (∑ i, a i * signVal (x i)) := by
    have hmap : Measure.pi μ =
        (Measure.pi fun _ : ι => rademacher).map (fun z i => a i * z i) :=
      (Measure.pi_map_pi fun i => (measurable_const_mul (a i)).aemeasurable).symm
    rw [hmap, integral_map (f := fun z : ι → ℝ => gaussNoiseIntegrand q θ (∑ i, z i))
      (Measurable.of_eval fun i => (measurable_pi_apply i).const_mul (a i)).aemeasurable
      (((contDiff_gaussNoiseIntegrand q θ).continuous.comp hsum_cont).aestronglyMeasurable)]
    exact integral_pi_rademacher (fun z => gaussNoiseIntegrand q θ (∑ i, a i * z i))
  have hRHS_eq : ∫ z, gaussNoiseIntegrand q θ (∑ i, z i) ∂Measure.pi ν =
      ∫ z, gaussNoiseIntegrand q θ (√p * z) ∂gaussianReal 0 1 := by
    have hmap : Measure.pi ν =
        (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun z i => a i * z i) :=
      (Measure.pi_map_pi fun i => (measurable_const_mul (a i)).aemeasurable).symm
    have hdot_m : Measurable (fun z : ι → ℝ => a ⬝ᵥ z) := by
      have : (fun z : ι → ℝ => a ⬝ᵥ z) = fun z => ∑ i, a i * z i := funext fun _ => rfl
      rw [this]
      exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
    have hlin_law : (Measure.pi fun _ : ι => gaussianReal 0 1).map
        (fun z : ι → ℝ => ∑ i, a i * z i) = (gaussianReal 0 1).map (√p * ·) := by
      have hdot : (fun z : ι → ℝ => ∑ i, a i * z i) = fun z => a ⬝ᵥ z := funext fun _ => rfl
      rw [hdot]
      have h1 := correlatedGaussianPi_map_dotProduct (ι := ι) 1 a
      have h2 := congrArg (Measure.map Prod.fst) h1
      have hm1 : Measurable (fun q : (ι → ℝ) × (ι → ℝ) => (a ⬝ᵥ q.1, a ⬝ᵥ q.2)) :=
        (hdot_m.comp measurable_fst).prodMk (hdot_m.comp measurable_snd)
      have hm2 : Measurable (fun q : ℝ × ℝ => (√(a ⬝ᵥ a) * q.1, √(a ⬝ᵥ a) * q.2)) :=
        (measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)
      rw [Measure.map_map measurable_fst hm1, Measure.map_map measurable_fst hm2] at h2
      have hLHS2 : (correlatedGaussianPi ι 1).map (Prod.fst ∘ fun q => (a ⬝ᵥ q.1, a ⬝ᵥ q.2)) =
          (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun z => a ⬝ᵥ z) := by
        rw [← (measurePreserving_fst_correlatedGaussianPi (ι := ι) 1).map_eq,
          Measure.map_map hdot_m measurable_fst]
        rfl
      have hRHS2 : (correlatedGaussian 1).map
            (Prod.fst ∘ fun q : ℝ × ℝ => (√(a ⬝ᵥ a) * q.1, √(a ⬝ᵥ a) * q.2)) =
          (gaussianReal 0 1).map (√(a ⬝ᵥ a) * ·) := by
        rw [← correlatedGaussian_map_fst 1,
          Measure.map_map (measurable_const_mul _) measurable_fst]
        rfl
      rw [hLHS2, hRHS2] at h2
      simpa [dotProduct, sq, p] using h2
    rw [hmap, integral_map (f := fun z : ι → ℝ => gaussNoiseIntegrand q θ (∑ i, z i))
      (Measurable.of_eval fun i => (measurable_pi_apply i).const_mul (a i)).aemeasurable
      (((contDiff_gaussNoiseIntegrand q θ).continuous.comp hsum_cont).aestronglyMeasurable)]
    have hcont : Continuous (gaussNoiseIntegrand q θ) :=
      (contDiff_gaussNoiseIntegrand q θ).continuous
    have hm_lin : Measurable (fun z : ι → ℝ => ∑ i, a i * z i) := hdot_m
    rw [← integral_map (f := gaussNoiseIntegrand q θ) hm_lin.aemeasurable
      hcont.aestronglyMeasurable, hlin_law,
      integral_map (f := gaussNoiseIntegrand q θ) (measurable_const_mul _).aemeasurable
      hcont.aestronglyMeasurable]
  rw [hLHS_eq, hRHS_eq] at hinv
  refine hinv.trans ?_
  have hmom_rad (i : ι) : ∫ s, |s| ^ 3 ∂μ i = |a i| ^ 3 := by
    rw [integral_map (f := fun s : ℝ => |s| ^ 3) (measurable_const_mul (a i)).aemeasurable
      (by fun_prop), integral_rademacher]
    simp only [abs_mul, abs_one, abs_neg, mul_one]; ring
  have hmom_gauss (i : ι) : ∫ s, |s| ^ 3 ∂ν i ≤ 2 * |a i| ^ 3 := by
    rw [integral_map (f := fun s : ℝ => |s| ^ 3) (measurable_const_mul (a i)).aemeasurable
      (by fun_prop)]
    simp_rw [abs_mul, mul_pow]
    rw [integral_const_mul]
    calc |a i| ^ 3 * ∫ x, |x| ^ 3 ∂gaussianReal 0 1 ≤ |a i| ^ 3 * 2 :=
          mul_le_mul_of_nonneg_left integral_abs_cube_gaussianReal_std_le_two (by positivity)
      _ = 2 * |a i| ^ 3 := by ring
  have hsum_mom : ∑ i, (∫ s, |s| ^ 3 ∂μ i + ∫ s, |s| ^ 3 ∂ν i) ≤ 3 * ε * p := by
    calc ∑ i, (∫ s, |s| ^ 3 ∂μ i + ∫ s, |s| ^ 3 ∂ν i)
        ≤ ∑ i, (|a i| ^ 3 + 2 * |a i| ^ 3) :=
          sum_le_sum fun i _ => add_le_add (hmom_rad i).le (hmom_gauss i)
      _ = 3 * ∑ i, |a i| * a i ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
          rw [← sq_abs (a i)]; ring
      _ ≤ 3 * ∑ i, ε * a i ^ 2 := by
          gcongr with i
          exact ha_inf i
      _ = 3 * ε * p := by rw [← mul_sum]; ring
  have hq_cube : 1 / (√q) ^ 3 ≤ 3 := by
    have hq3 : (1 / 3 : ℝ) ≤ (√q) ^ 3 := by
      have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq0
      have h1 : (√q) ^ 2 = q := Real.sq_sqrt hq0.le
      have h2 : (1 / 9 : ℝ) ≤ (√q) ^ 6 := by
        have : (√q) ^ 6 = ((√q) ^ 2) ^ 3 := by ring
        rw [this, h1]
        have : (1 / 2 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq 3
        linarith
      nlinarith [sq_nonneg ((√q) ^ 3 - 1 / 3)]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hcoeff : 36 / (√q) ^ 3 / 6 ≤ 18 := by
    have : 36 / (√q) ^ 3 / 6 = 6 * (1 / (√q) ^ 3) := by ring
    rw [this]; linarith
  calc 36 / (√q) ^ 3 / 6 * ∑ i, (∫ s, |s| ^ 3 ∂μ i + ∫ s, |s| ^ 3 ∂ν i)
      ≤ 18 * (3 * ε * p) :=
        mul_le_mul hcoeff hsum_mom
          (sum_nonneg fun _ _ => add_nonneg (integral_nonneg fun _ => by positivity)
            (integral_nonneg fun _ => by positivity)) (by norm_num)
    _ = 54 * ε * p := by ring

/-- Pointwise integral identity expressing `h x = gaussNoiseIntegrand q θ x` via its monotone
halves on `(-∞, θ]` and `[θ, ∞)`. -/
private lemma gaussNoiseIntegrand_eq_integral_halves {q : ℝ} (hq : 0 < q) (θ x : ℝ) :
    gaussNoiseIntegrand q θ x =
      (∫ t in Set.Iic θ,
        (-(4 / √q * (2 * Φ ((t - θ) / √q) - 1) * φ ((t - θ) / √q))) *
          (if x ≤ t then (1 : ℝ) else 0)) +
      (∫ t in Set.Ioi θ,
        (4 / √q * (2 * Φ ((t - θ) / √q) - 1) * φ ((t - θ) / √q)) *
          (if t ≤ x then (1 : ℝ) else 0)) := by
  let h := gaussNoiseIntegrand q θ
  let h' : ℝ → ℝ := fun t => 4 / √q * (2 * Φ ((t - θ) / √q) - 1) * φ ((t - θ) / √q)
  change h x = (∫ t in Set.Iic θ, (-h' t) * (if x ≤ t then (1 : ℝ) else 0)) +
      (∫ t in Set.Ioi θ, h' t * (if t ≤ x then (1 : ℝ) else 0))
  have hsq : 0 < √q := Real.sqrt_pos.mpr hq
  have hderiv (t : ℝ) : HasDerivAt h (h' t) t := by
    have hlin : HasDerivAt (fun s => (s - θ) / √q) (1 / √q) t := by
      simpa using ((hasDerivAt_id t).sub_const θ).div_const (√q)
    have hΦ : HasDerivAt (fun s => 2 * Φ ((s - θ) / √q) - 1)
        (2 * (φ ((t - θ) / √q) * (1 / √q))) t :=
      (((hasDerivAt_stdPhi ((t - θ) / √q)).comp t hlin).const_mul 2).sub_const 1
    exact (hΦ.pow 2).congr_deriv (by simp only [h']; norm_num; ring)
  have hcont : Continuous h' := by
    have hlin : Continuous (fun t : ℝ => (t - θ) / √q) :=
      (continuous_id.sub continuous_const).div_const _
    exact ((continuous_const.mul
      ((continuous_const.mul ((continuous_cdf_gaussianReal 0 one_ne_zero).comp hlin)).sub
        continuous_const)).mul ((continuous_gaussianPDFReal 0 1).comp hlin))
  have hθ : h θ = 0 := by
    have hΦ0 : Φ 0 = 1 / 2 := by
      simpa [Φ] using cdf_gaussianReal_zero_zero (v := 1) one_ne_zero
    simp [h, gaussNoiseIntegrand, hΦ0]
  by_cases hx : x ≤ θ
  · have h2 : ∫ t in Set.Ioi θ, h' t * (if t ≤ x then (1 : ℝ) else 0) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have hnt : ¬ t ≤ x := not_le.mpr (lt_of_le_of_lt hx ht)
      simp [hnt]
    rw [h2, add_zero]
    have h1 : ∫ t in Set.Iic θ, (-h' t) * (if x ≤ t then (1 : ℝ) else 0) =
        ∫ t in Set.Ioc x θ, -h' t := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hae : ∀ᵐ t : ℝ, t ≠ x := by
        simp [ae_iff, measure_singleton]
      filter_upwards [hae] with t htx
      by_cases h1 : t ≤ θ <;> by_cases h2 : x ≤ t
      · have h2' : x < t := lt_of_le_of_ne h2 (Ne.symm htx)
        simp [Set.indicator, h1, h2, h2']
      · simp [Set.indicator, h1, h2, not_lt.mpr (le_of_not_ge h2)]
      · simp [Set.indicator, h1]
      · simp [Set.indicator, h1]
    rw [h1, ← intervalIntegral.integral_of_le hx]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := θ)
      (f := fun t => -h t) (f' := fun t => -h' t)
      (fun t _ => (hderiv t).neg) (hcont.neg.intervalIntegrable _ _)
    rw [hftc, hθ]; ring
  · push Not at hx
    have h1 : ∫ t in Set.Iic θ, (-h' t) * (if x ≤ t then (1 : ℝ) else 0) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have hnt : ¬ x ≤ t := not_le.mpr (lt_of_le_of_lt ht hx)
      simp [hnt]
    rw [h1, zero_add]
    have h2 : ∫ t in Set.Ioi θ, h' t * (if t ≤ x then (1 : ℝ) else 0) =
        ∫ t in Set.Ioc θ x, h' t := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      by_cases h1 : θ < t <;> by_cases h2 : t ≤ x <;> simp [Set.indicator, h1, h2]
    rw [h2, ← intervalIntegral.integral_of_le hx.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := θ) (b := x)
      (f := h) (f' := h') (fun t _ => hderiv t) (hcont.intervalIntegrable _ _)
    rw [hftc, hθ]; ring

/-- For `∑ a_i² ≥ 1 / 2`, total-variation integration by parts plus `berryEsseen_rademacher`
replaces the Rademacher sum by a Gaussian inside `gaussNoiseIntegrand q θ` with error `≤ 30 ε`. -/
theorem abs_expect_gaussNoiseIntegrand_sub_of_p_ge_half {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : ι → ℝ) {ε q : ℝ} (hε : 0 ≤ ε) (ha_inf : ∀ i, |a i| ≤ ε)
    (hp : 1 / 2 ≤ ∑ i, a i ^ 2) (hq : 0 < q) (θ : ℝ) :
    let p := ∑ i, a i ^ 2
    |𝔼 x : ι → Bool, gaussNoiseIntegrand q θ (∑ i, a i * signVal (x i)) -
        ∫ z, gaussNoiseIntegrand q θ (√p * z) ∂gaussianReal 0 1| ≤ 30 * ε := by
  intro p
  have hp_pos : 0 < p := by linarith
  have hsqq : 0 < √q := Real.sqrt_pos.mpr hq
  have hsqp : 0 < √p := Real.sqrt_pos.mpr hp_pos
  have ha_norm : ellPNorm 2 a = √p := ellPNorm_two a
  have ha_pos : 0 < ellPNorm 2 a := by rwa [ha_norm]
  let h := gaussNoiseIntegrand q θ
  let h' : ℝ → ℝ := fun t => 4 / √q * (2 * Φ ((t - θ) / √q) - 1) * φ ((t - θ) / √q)
  have hΦ0 : Φ 0 = 1 / 2 := by
    simpa [Φ] using cdf_gaussianReal_zero_zero (v := 1) one_ne_zero
  have hderiv (t : ℝ) : HasDerivAt h (h' t) t := by
    have hlin : HasDerivAt (fun s => (s - θ) / √q) (1 / √q) t := by
      simpa using ((hasDerivAt_id t).sub_const θ).div_const (√q)
    have hΦ : HasDerivAt (fun s => 2 * Φ ((s - θ) / √q) - 1)
        (2 * (φ ((t - θ) / √q) * (1 / √q))) t :=
      (((hasDerivAt_stdPhi ((t - θ) / √q)).comp t hlin).const_mul 2).sub_const 1
    exact (hΦ.pow 2).congr_deriv (by simp only [h']; norm_num; ring)
  have hcont : Continuous h' := by
    have hlin : Continuous (fun t : ℝ => (t - θ) / √q) :=
      (continuous_id.sub continuous_const).div_const _
    exact ((continuous_const.mul
      ((continuous_const.mul ((continuous_cdf_gaussianReal 0 one_ne_zero).comp hlin)).sub
        continuous_const)).mul ((continuous_gaussianPDFReal 0 1).comp hlin))
  have hh'_int : Integrable h' volume := by
    have hφ_int : Integrable (fun t => φ ((t - θ) / √q)) volume := by
      have h1 := (integrable_gaussianPDFReal 0 1).comp_div hsqq.ne'
      simpa [sub_div] using h1.comp_sub_right θ
    refine (hφ_int.const_mul (4 / √q)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    have h1 := abs_two_mul_cdf_std_sub_one_le ((t - θ) / √q)
    have h2 : 0 ≤ φ ((t - θ) / √q) := gaussianPDFReal_nonneg _ _ _
    simp only [h', Real.norm_eq_abs, abs_mul,
      abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 4) hsqq), abs_of_nonneg h2]
    have h4 : 0 ≤ 4 / √q := by positivity
    calc 4 / √q * |2 * Φ ((t - θ) / √q) - 1| * φ ((t - θ) / √q)
        ≤ 4 / √q * 1 * φ ((t - θ) / √q) := by gcongr
      _ = 4 / √q * φ ((t - θ) / √q) := by ring
  have hh'_nonneg_Ioi : ∀ t ∈ Set.Ioi θ, 0 ≤ h' t := fun t ht => by
    have h1 : 0 ≤ (t - θ) / √q := div_nonneg (by linarith [ht.out]) hsqq.le
    have h2 : (1 / 2 : ℝ) ≤ Φ ((t - θ) / √q) := by
      calc (1 / 2 : ℝ) = Φ 0 := hΦ0.symm
        _ ≤ Φ ((t - θ) / √q) := (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone h1
    have h3 : 0 ≤ φ ((t - θ) / √q) := gaussianPDFReal_nonneg _ _ _
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) h3
  have hh'_nonpos_Iic : ∀ t ∈ Set.Iic θ, 0 ≤ -h' t := fun t ht => by
    have h1 : (t - θ) / √q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.out]) hsqq.le
    have h2 : Φ ((t - θ) / √q) ≤ 1 / 2 := by
      calc Φ ((t - θ) / √q) ≤ Φ 0 := (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone h1
        _ = 1 / 2 := hΦ0
    have h3 : 0 ≤ φ ((t - θ) / √q) := gaussianPDFReal_nonneg _ _ _
    have h4 : h' t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) h3
    linarith
  have htot_Iic : ∫ t in Set.Iic θ, -h' t = 1 := by
    have hlim : Filter.Tendsto (fun t => -h t) Filter.atBot (𝓝 (-1)) := by
      have hdiv : Filter.Tendsto (fun t => (t - θ) / √q) Filter.atBot Filter.atBot :=
        (Filter.tendsto_id.atBot_add tendsto_const_nhds).atBot_div_const hsqq
      have hΦ0' : Filter.Tendsto (fun t => Φ ((t - θ) / √q)) Filter.atBot (𝓝 0) :=
        (tendsto_cdf_atBot (gaussianReal 0 1)).comp hdiv
      have hsq1 : Filter.Tendsto (fun t => -((2 * Φ ((t - θ) / √q) - 1) ^ 2))
          Filter.atBot (𝓝 (-((2 * (0 : ℝ) - 1) ^ 2))) :=
        (((hΦ0'.const_mul 2).sub_const 1).pow 2).neg
      simpa [h, gaussNoiseIntegrand] using hsq1
    have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (a := θ)
      (f := fun t => -h t) (f' := fun t => -h' t)
      (fun t _ => (hderiv t).neg) hh'_int.neg.integrableOn hlim
    have hθ0 : h θ = 0 := by simp [h, gaussNoiseIntegrand, hΦ0]
    rw [hftc, hθ0]; ring
  have htot_Ioi : ∫ t in Set.Ioi θ, h' t = 1 := by
    have hlim : Filter.Tendsto h Filter.atTop (𝓝 1) := by
      have hdiv : Filter.Tendsto (fun t => (t - θ) / √q) Filter.atTop Filter.atTop :=
        (Filter.tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hsqq
      have hΦ1 : Filter.Tendsto (fun t => Φ ((t - θ) / √q)) Filter.atTop (𝓝 1) :=
        (tendsto_cdf_atTop (gaussianReal 0 1)).comp hdiv
      have hsq1 : Filter.Tendsto (fun t => (2 * Φ ((t - θ) / √q) - 1) ^ 2)
          Filter.atTop (𝓝 ((2 * (1 : ℝ) - 1) ^ 2)) :=
        ((hΦ1.const_mul 2).sub_const 1).pow 2
      have h1eq : (2 * (1 : ℝ) - 1) ^ 2 = 1 := by norm_num
      rw [h1eq] at hsq1
      exact hsq1
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := θ) (f := h) (f' := h')
      (fun t _ => hderiv t) hh'_int.integrableOn hlim
    have hθ0 : h θ = 0 := by simp [h, gaussNoiseIntegrand, hΦ0]
    rw [hftc, hθ0]; ring
  let S : (ι → Bool) → ℝ := fun x => ∑ i, a i * signVal (x i)
  let F_S : ℝ → ℝ := fun t => (dens {x : ι → Bool | S x ≤ t} : ℝ)
  let G_S : ℝ → ℝ := fun t => (dens {x : ι → Bool | t ≤ S x} : ℝ)
  have hF_eq_exp (t : ℝ) : F_S t = 𝔼 x : ι → Bool, (if S x ≤ t then (1 : ℝ) else 0) :=
    (Fintype.expect_boole (fun x : ι → Bool => S x ≤ t)).symm
  have hG_eq_exp (t : ℝ) : G_S t = 𝔼 x : ι → Bool, (if t ≤ S x then (1 : ℝ) else 0) :=
    (Fintype.expect_boole (fun x : ι → Bool => t ≤ S x)).symm
  have hS_symm (t : ℝ) : G_S t = F_S (-t) := by
    rw [hG_eq_exp, hF_eq_exp, ← Fintype.expect_comp_not]
    refine Finset.expect_congr rfl fun x _ => ?_
    have hneg : S (fun i => !x i) = -S x := by
      simp only [S, signVal_not, mul_neg, Finset.sum_neg_distrib]
    rw [hneg]
    by_cases h1 : S x ≤ -t
    · simp [h1, show t ≤ -S x by linarith]
    · simp [h1, show ¬ t ≤ -S x by linarith]
  have hDisc : 𝔼 x : ι → Bool, h (S x) =
      (∫ t in Set.Iic θ, (-h' t) * F_S t) + (∫ t in Set.Ioi θ, h' t * G_S t) := by
    have hpt (x : ι → Bool) := gaussNoiseIntegrand_eq_integral_halves hq θ (S x)
    dsimp only [h]
    simp_rw [hpt, Finset.expect_add_distrib]
    congr 1
    · simp only [Fintype.expect_eq_sum_div_card]
      have hi1 (x : ι → Bool) : IntegrableOn
          (fun t => (-h' t) * (if S x ≤ t then (1 : ℝ) else 0)) (Set.Iic θ) :=
        hh'_int.neg.abs.integrableOn.mono'
          (hcont.neg.aestronglyMeasurable.mul (Measurable.ite
            (measurableSet_le measurable_const measurable_id) measurable_const
            measurable_const).aestronglyMeasurable)
          (ae_of_all _ fun t => by
            simp only [Real.norm_eq_abs, Pi.neg_apply]
            split_ifs <;> simp)
      change (∑ x, ∫ t in Set.Iic θ, (-h' t) * (if S x ≤ t then (1 : ℝ) else 0)) /
          (Fintype.card (ι → Bool) : ℝ) = ∫ t in Set.Iic θ, (-h' t) * F_S t
      rw [← integral_finsetSum _ (fun x _ => hi1 x), ← integral_div]
      refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
      rw [hF_eq_exp, Fintype.expect_eq_sum_div_card, mul_div_assoc', mul_sum]
    · simp only [Fintype.expect_eq_sum_div_card]
      have hi2 (x : ι → Bool) : IntegrableOn
          (fun t => h' t * (if t ≤ S x then (1 : ℝ) else 0)) (Set.Ioi θ) :=
        hh'_int.abs.integrableOn.mono'
          (hcont.aestronglyMeasurable.mul (Measurable.ite
            (measurableSet_le measurable_id measurable_const) measurable_const
            measurable_const).aestronglyMeasurable)
          (ae_of_all _ fun t => by
            simp only [Real.norm_eq_abs]
            split_ifs <;> simp)
      change (∑ x, ∫ t in Set.Ioi θ, h' t * (if t ≤ S x then (1 : ℝ) else 0)) /
          (Fintype.card (ι → Bool) : ℝ) = ∫ t in Set.Ioi θ, h' t * G_S t
      rw [← integral_finsetSum _ (fun x _ => hi2 x), ← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [hG_eq_exp, Fintype.expect_eq_sum_div_card, mul_div_assoc', mul_sum]
  have hGauss : ∫ z, h (√p * z) ∂gaussianReal 0 1 =
      (∫ t in Set.Iic θ, (-h' t) * Φ (t / √p)) +
        (∫ t in Set.Ioi θ, h' t * Φ (-t / √p)) := by
    set μ := gaussianReal 0 1
    have hpt (z : ℝ) := gaussNoiseIntegrand_eq_integral_halves hq θ (√p * z)
    dsimp only [h]
    simp_rw [hpt]
    have hm_prod1 : Integrable (fun q : ℝ × ℝ =>
        (-h' q.2) * (if √p * q.1 ≤ q.2 then (1 : ℝ) else 0))
        (μ.prod (volume.restrict (Set.Iic θ))) := by
      have hmeas : Measurable (fun q : ℝ × ℝ =>
          (-h' q.2) * (if √p * q.1 ≤ q.2 then (1 : ℝ) else 0)) :=
        (hcont.neg.measurable.comp measurable_snd).mul
          (Measurable.ite (measurableSet_le (measurable_const.mul measurable_fst) measurable_snd)
            measurable_const measurable_const)
      exact (hh'_int.neg.abs.integrableOn.comp_snd μ).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun q => by split_ifs <;> simp [Real.norm_eq_abs])
    have hm_prod2 : Integrable (fun q : ℝ × ℝ =>
        h' q.2 * (if q.2 ≤ √p * q.1 then (1 : ℝ) else 0))
        (μ.prod (volume.restrict (Set.Ioi θ))) := by
      have hmeas : Measurable (fun q : ℝ × ℝ =>
          h' q.2 * (if q.2 ≤ √p * q.1 then (1 : ℝ) else 0)) :=
        (hcont.measurable.comp measurable_snd).mul
          (Measurable.ite (measurableSet_le measurable_snd (measurable_const.mul measurable_fst))
            measurable_const measurable_const)
      exact (hh'_int.abs.integrableOn.comp_snd μ).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun q => by split_ifs <;> simp [Real.norm_eq_abs])
    rw [integral_add hm_prod1.integral_prod_left hm_prod2.integral_prod_left]
    congr 1
    · rw [integral_integral_swap hm_prod1]
      refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
      dsimp only []
      rw [integral_const_mul]
      congr 1
      have hset : (fun z : ℝ => if √p * z ≤ t then (1 : ℝ) else 0) =
          (Set.Iic (t / √p)).indicator (1 : ℝ → ℝ) := by
        ext z
        simp only [Set.indicator, Set.mem_Iic, Pi.one_apply, le_div_iff₀' hsqp]
      rw [hset, integral_indicator_one measurableSet_Iic, ← cdf_eq_real]
    · rw [integral_integral_swap hm_prod2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      dsimp only []
      rw [integral_const_mul]
      congr 1
      have hset : (fun z : ℝ => if t ≤ √p * z then (1 : ℝ) else 0) =
          {z : ℝ | -z ≤ -t / √p}.indicator (1 : ℝ → ℝ) := by
        ext z
        simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
        have hiff : t ≤ √p * z ↔ -z ≤ -t / √p := by
          rw [le_div_iff₀ hsqp]; constructor <;> intro h <;> linarith
        simp [hiff]
      have hmS : MeasurableSet {z : ℝ | -z ≤ -t / √p} :=
        measurableSet_le measurable_neg measurable_const
      rw [hset, integral_indicator_one hmS]
      have hpre : (fun z : ℝ => -z) ⁻¹' Set.Iic (-t / √p) = {z : ℝ | -z ≤ -t / √p} := rfl
      rw [← hpre, ← map_measureReal_apply measurable_neg measurableSet_Iic,
        gaussianReal_zero_map_neg 1, ← cdf_eq_real]
  have hbe_bound : 10 * (ellPNorm 3 a ^ 3 / ellPNorm 2 a ^ 3) ≤ 15 * ε := by
    rw [ellPNorm_three_pow_three, ha_norm]
    have h3 : ∑ i, |a i| ^ 3 ≤ ε * p := by
      calc ∑ i, |a i| ^ 3 = ∑ i, |a i| * a i ^ 2 := by
            refine sum_congr rfl fun i _ => ?_; rw [← sq_abs (a i)]; ring
        _ ≤ ∑ i, ε * a i ^ 2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha_inf i)
            (sq_nonneg _)
        _ = ε * p := by rw [← mul_sum]
    have hsqp_ge : 2 / 3 ≤ √p := by
      have : (2 / 3 : ℝ) ^ 2 ≤ p := by linarith
      exact (Real.le_sqrt (by norm_num) hp_pos.le).mpr this
    have hdiv : (∑ i, |a i| ^ 3) / (√p) ^ 3 ≤ ε / √p := by
      rw [div_le_div_iff₀ (by positivity) hsqp]
      calc (∑ i, |a i| ^ 3) * √p ≤ (ε * p) * √p := mul_le_mul_of_nonneg_right h3 hsqp.le
        _ = ε * (√p) ^ 3 := by
            have : (√p) ^ 3 = p * √p := by rw [pow_succ, Real.sq_sqrt hp_pos.le]
            rw [this]; ring
    have hinv : ε / √p ≤ (3 / 2) * ε := by
      rw [div_le_iff₀ hsqp]; nlinarith
    linarith
  have hbe (t : ℝ) : |F_S t - Φ (t / √p)| ≤ 15 * ε := by
    have h1 := berryEsseen_rademacher a ha_pos t
    rw [ha_norm] at h1
    exact h1.trans (by simpa [ha_norm] using hbe_bound)
  have hF_meas : Measurable F_S := by
    have hmono : Monotone F_S := fun s t hst => by
      simp only [F_S]
      have hsub : univ.filter (fun x : ι → Bool => S x ≤ s) ⊆
          univ.filter (fun x : ι → Bool => S x ≤ t) := by
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact hx.trans hst
      exact_mod_cast Finset.dens_le_dens hsub
    exact hmono.measurable
  have hG_meas : Measurable G_S := by
    have hanti : Antitone G_S := fun s t hst => by
      simp only [G_S]
      have hsub : univ.filter (fun x : ι → Bool => t ≤ S x) ⊆
          univ.filter (fun x : ι → Bool => s ≤ S x) := by
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact hst.trans hx
      exact_mod_cast Finset.dens_le_dens hsub
    exact hanti.measurable
  have hIic_diff : |(∫ t in Set.Iic θ, (-h' t) * F_S t) -
      (∫ t in Set.Iic θ, (-h' t) * Φ (t / √p))| ≤ 15 * ε := by
    have hiA : IntegrableOn (fun t => (-h' t) * F_S t) (Set.Iic θ) :=
      hh'_int.neg.abs.integrableOn.mono'
        (hcont.neg.aestronglyMeasurable.mul hF_meas.aestronglyMeasurable)
        (ae_of_all _ fun t => by
          have h0 : 0 ≤ F_S t := by simp only [F_S]; positivity
          have h1 : F_S t ≤ 1 := by
            simp only [F_S]; exact_mod_cast Finset.dens_le_one
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, Pi.neg_apply]
          exact mul_le_of_le_one_right (abs_nonneg _) h1)
    have hiB : IntegrableOn (fun t => (-h' t) * Φ (t / √p)) (Set.Iic θ) :=
      hh'_int.neg.abs.integrableOn.mono'
        (hcont.neg.aestronglyMeasurable.mul
          ((continuous_cdf_gaussianReal 0 one_ne_zero).comp
            (continuous_id.div_const _)).aestronglyMeasurable)
        (ae_of_all _ fun t => by
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_nonneg _ _), Pi.neg_apply]
          exact mul_le_of_le_one_right (abs_nonneg _) (cdf_le_one _ _))
    rw [← integral_sub hiA hiB]
    calc |∫ t in Set.Iic θ, ((-h' t) * F_S t - (-h' t) * Φ (t / √p))|
        ≤ ∫ t in Set.Iic θ, |(-h' t) * F_S t - (-h' t) * Φ (t / √p)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Iic θ, (-h' t) * (15 * ε) := by
          refine setIntegral_mono_on (hiA.sub hiB).abs (hh'_int.neg.integrableOn.mul_const _)
            measurableSet_Iic fun t ht => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hh'_nonpos_Iic t ht)]
          exact mul_le_mul_of_nonneg_left (hbe t) (hh'_nonpos_Iic t ht)
      _ = (∫ t in Set.Iic θ, -h' t) * (15 * ε) := integral_mul_const _ _
      _ = 15 * ε := by rw [htot_Iic, one_mul]
  have hIoi_diff : |(∫ t in Set.Ioi θ, h' t * G_S t) -
      (∫ t in Set.Ioi θ, h' t * Φ (-t / √p))| ≤ 15 * ε := by
    have hiA : IntegrableOn (fun t => h' t * G_S t) (Set.Ioi θ) :=
      hh'_int.abs.integrableOn.mono' (hcont.aestronglyMeasurable.mul hG_meas.aestronglyMeasurable)
        (ae_of_all _ fun t => by
          have h0 : 0 ≤ G_S t := by simp only [G_S]; positivity
          have h1 : G_S t ≤ 1 := by
            simp only [G_S]; exact_mod_cast Finset.dens_le_one
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
          exact mul_le_of_le_one_right (abs_nonneg _) h1)
    have hiB : IntegrableOn (fun t => h' t * Φ (-t / √p)) (Set.Ioi θ) :=
      hh'_int.abs.integrableOn.mono'
        (hcont.aestronglyMeasurable.mul
          ((continuous_cdf_gaussianReal 0 one_ne_zero).comp
            (continuous_neg.div_const _)).aestronglyMeasurable)
        (ae_of_all _ fun t => by
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_nonneg _ _)]
          exact mul_le_of_le_one_right (abs_nonneg _) (cdf_le_one _ _))
    rw [← integral_sub hiA hiB]
    calc |∫ t in Set.Ioi θ, (h' t * G_S t - h' t * Φ (-t / √p))|
        ≤ ∫ t in Set.Ioi θ, |h' t * G_S t - h' t * Φ (-t / √p)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioi θ, h' t * (15 * ε) := by
          refine setIntegral_mono_on (hiA.sub hiB).abs (hh'_int.integrableOn.mul_const _)
            measurableSet_Ioi fun t ht => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hh'_nonneg_Ioi t ht), hS_symm t]
          exact mul_le_mul_of_nonneg_left (hbe (-t)) (hh'_nonneg_Ioi t ht)
      _ = (∫ t in Set.Ioi θ, h' t) * (15 * ε) := integral_mul_const _ _
      _ = 15 * ε := by rw [htot_Ioi, one_mul]
  rw [hDisc, hGauss]
  have hsplit :
      ((∫ t in Set.Iic θ, (-h' t) * F_S t) + (∫ t in Set.Ioi θ, h' t * G_S t)) -
      ((∫ t in Set.Iic θ, (-h' t) * Φ (t / √p)) + (∫ t in Set.Ioi θ, h' t * Φ (-t / √p))) =
      ((∫ t in Set.Iic θ, (-h' t) * F_S t) - (∫ t in Set.Iic θ, (-h' t) * Φ (t / √p))) +
      ((∫ t in Set.Ioi θ, h' t * G_S t) - (∫ t in Set.Ioi θ, h' t * Φ (-t / √p))) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end Papers.lipics_itcs_2022_22
