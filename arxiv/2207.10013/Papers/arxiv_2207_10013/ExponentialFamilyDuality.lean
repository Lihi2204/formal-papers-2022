module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Tallman, Mike West, "On Entropic
   Tilting and Predictive Conditioning", arXiv:2207.10013 (v1),
   https://arxiv.org/abs/2207.10013. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Papers.arxiv_2207_10013.ExponentialFamily
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Exponential Family Duality, Local Inversion, and Relaxed Entropic Tilting

This module formalizes Sections 3.1, 3.3–3.6, and 1.7 of Tallman and West, *On Entropic Tilting
and Predictive Conditioning* (`arXiv:2207.10013v1`), on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

- `scoreMean_injOn_of_isMinimalScore`: injectivity of the expected score map $\tau \mapsto
  E_{f_\tau}[s(y)]$ on the interior natural parameter domain under `IsMinimalScore`
  (`ET.tex` §3.1).
- `hasFDerivAt_scoreMean`, `continuousOn_scoreCovMatrix`, `hasStrictFDerivAt_scoreMean`:
  Fréchet differentiability $\nabla_\tau E_{f_\tau}[s(y)] = V_{f_\tau}(s(y))$ (`eq:Vsytau`),
  continuity of the score covariance matrix, and strict differentiability (`ET.tex` §3.3).
- `scoreCumulantConjugate`, `scoreCumulantConjugate_eq_toReal_fenchelConjugate`,
  `scoreCumulantConjugate_scoreMean_eq`, `hasFDerivAt_scoreCumulantConjugate_of_localInverse`,
  `exists_localInverse_scoreMean_and_conjugate`: Fenchel conjugate / KL metric $\kappa(s)$,
  local inverse $\tau(s)$ with Jacobian $\partial\tau/\partial s' = V_{f_\tau}(s(y))^{-1}$,
  and gradient duality $\nabla_s \kappa(s) = \tau(s)$ (`eq:taueqderivks`, `ET.tex` §3.4).
- `posDef_inv_scoreCovMatrix_of_isMinimalScore`,
  `hasFDerivAt_fderiv_scoreCumulantConjugate_of_localInverse`, `convexOn_scoreCumulantConjugate`:
  positive definiteness of the Hessian $\nabla^2_s \kappa(s) = V_{f_\tau}(s(y))^{-1}$
  (`eq:taueq2ndderivks`) and global convexity of $\kappa$ (`ET.tex` §3.5).
- `scoreMean_taylor_one`, `localInverse_scoreMean_taylor_one`, `scoreCumulantConjugate_taylor_two`,
  `scoreCumulantConjugate_scoreMean_taylor_two`: first- and second-order Taylor approximations
  around the baseline $s_0 = E_p[s(y)]$ (`ET.tex` §3.6).
- `scoreCumulantConjugate_ray_mono_Icc`, `scoreCumulantConjugate_ray_mono`,
  `scoreCumulantConjugate_ray_strictMono`, `ret_klDiv_scoreTiltedMeasure_le`,
  `ret_scoreCumulantConjugate_lt`, `ret_klDiv_scoreTiltedMeasure_le_oneDim`: ray monotonicity
  and Relaxed Entropic Tilting (RET) optimality (`ET.tex` §1.7).

## Source correspondence

- `ET.tex` §1.7 (lines 138–159) and §3.1, §3.3–§3.6
  (lines 283–362).

## Formalization notes

- Section 1.7 (`ET.tex:149-150`) claims $\kappa(s_1) > \kappa(s) > \kappa(s_0) = 0$ for all
  elementwise ordered targets $s_1 > s > s_0$; `ret_klDiv_scoreTiltedMeasure_le`,
  `ret_scoreCumulantConjugate_lt`, and `ret_klDiv_scoreTiltedMeasure_le_oneDim` formalize the
  exact sufficient conditions ($\tau \ge 0$ coordinatewise in general dimension, and unconditionally
  in one dimension).
- Section 3.6 (`ET.tex:361`) omits the factor $1/2$ in the quadratic approximation
  $\kappa(s) \approx \frac{1}{2}(s - s_0)' V^{-1} (s - s_0) = \frac{1}{2}\tau' V \tau$;
  `scoreCumulantConjugate_taylor_two` and `scoreCumulantConjugate_scoreMean_taylor_two` establish
  the exact second-order expansions with factor $1/2$.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory Asymptotics

namespace Papers.arxiv_2207_10013

section InjectivityAndSecondDerivative

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

private lemma scoreCumulant_add_inner_scoreMean_le {p : Measure Ω}
    {score : Ω → EuclideanSpace ℝ ι} {τ₀ τ : EuclideanSpace ℝ ι}
    (hτ₀ : τ₀ ∈ interior (tiltedIntegrableExpSet p score))
    (hτ : τ ∈ tiltedIntegrableExpSet p score) :
    scoreCumulant p score τ₀ + ⟪scoreMean p score τ₀, τ - τ₀⟫_ℝ ≤ scoreCumulant p score τ := by
  have hconv := convexOn_scoreCumulant p score
  have hline : HasDerivAt (fun t : ℝ ↦ τ₀ + t • (τ - τ₀)) (τ - τ₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (τ - τ₀)).const_add τ₀
  have hcomp : HasDerivAt (fun t : ℝ ↦ scoreCumulant p score (τ₀ + t • (τ - τ₀)))
      ⟪scoreMean p score τ₀, τ - τ₀⟫_ℝ 0 := by
    convert HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hasFDerivAt_scoreCumulant hτ₀)
      hline using 1 <;> rfl
  have htender : Tendsto (fun t : ℝ ↦
      (scoreCumulant p score (τ₀ + t • (τ - τ₀)) - scoreCumulant p score τ₀) / t)
      (𝓝[>] 0) (𝓝 ⟪scoreMean p score τ₀, τ - τ₀⟫_ℝ) := by
    simpa [slope_def_module, smul_eq_mul, inv_mul_eq_div] using hcomp.tendsto_slope_zero_right
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (scoreCumulant p score (τ₀ + t • (τ - τ₀)) - scoreCumulant p score τ₀) / t ≤
        scoreCumulant p score τ - scoreCumulant p score τ₀ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : τ₀ + t • (τ - τ₀) = (1 - t) • τ₀ + t • τ := by module
    have hcle := hconv.2 (interior_subset hτ₀) hτ (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hcle
    rw [hcomb, div_le_iff₀ ht.1]
    nlinarith
  have hlim := le_of_tendsto htender hle_ev
  linarith

/-- Injectivity of the expected score map $\tau \mapsto E_{f_\tau}[s(y)]$ on the interior
natural parameter domain under `IsMinimalScore` (`ET.tex` §3.1). -/
theorem scoreMean_injOn_of_isMinimalScore {p : Measure Ω} [SigmaFinite p]
    {score : Ω → EuclideanSpace ℝ ι} (hmin : IsMinimalScore p score) :
    Set.InjOn (scoreMean p score) (interior (tiltedIntegrableExpSet p score)) := by
  intro τ₁ hτ₁ τ₂ hτ₂ heq
  by_contra hne
  have h12 := scoreCumulant_add_inner_scoreMean_le hτ₁ (interior_subset hτ₂)
  have h21 := scoreCumulant_add_inner_scoreMean_le hτ₂ (interior_subset hτ₁)
  rw [← heq, ← neg_sub τ₂ τ₁, inner_neg_right] at h21
  have hlin : scoreCumulant p score τ₂ =
      scoreCumulant p score τ₁ + ⟪scoreMean p score τ₁, τ₂ - τ₁⟫_ℝ := by linarith
  have hstrict := (strictConvexOn_scoreCumulant_of_isMinimalScore hmin).2
    (interior_subset hτ₁) (interior_subset hτ₂) hne
    (half_pos zero_lt_one) (half_pos zero_lt_one) (add_halves (1 : ℝ))
  simp only [smul_eq_mul] at hstrict
  have hmid : (1 / 2 : ℝ) • τ₁ + (1 / 2 : ℝ) • τ₂ = τ₁ + (1 / 2 : ℝ) • (τ₂ - τ₁) := by module
  have hmid_mem : (1 / 2 : ℝ) • τ₁ + (1 / 2 : ℝ) • τ₂ ∈ tiltedIntegrableExpSet p score :=
    (convex_tiltedIntegrableExpSet p score) (interior_subset hτ₁) (interior_subset hτ₂)
      (by positivity) (by positivity) (add_halves (1 : ℝ))
  have hmid_ge := scoreCumulant_add_inner_scoreMean_le hτ₁ hmid_mem
  rw [hmid, add_sub_cancel_left, inner_smul_right] at hmid_ge
  rw [hmid] at hstrict
  linarith

private lemma norm_innerSL_le_self (x : EuclideanSpace ℝ ι) : ‖innerSL ℝ x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ by
    simpa [innerSL_apply_apply] using abs_real_inner_le_norm x v

private lemma continuous_innerSL_smulRight :
    Continuous (fun s : EuclideanSpace ℝ ι ↦ (innerSL ℝ s).smulRight s) :=
  (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ ι)
    (EuclideanSpace ℝ ι)).isBoundedBilinearMap.continuous.comp
    ((innerSL ℝ).continuous.prodMk continuous_id)

private lemma norm_innerSL_smulRight_le (s : EuclideanSpace ℝ ι) :
    ‖(innerSL ℝ s).smulRight s‖ ≤ ‖s‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
    Real.norm_eq_abs, sq]
  calc |⟪s, v⟫_ℝ| * ‖s‖
    _ ≤ (‖s‖ * ‖v‖) * ‖s‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖s‖ * ‖s‖ * ‖v‖ := by ring

private lemma integrable_exp_smul_score_of_mem_interior {p : Measure Ω}
    {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}
    (hτ : τ ∈ interior (tiltedIntegrableExpSet p score)) :
    Integrable (fun y ↦ Real.exp ⟪τ, score y⟫_ℝ • score y) p := by
  have hmeas := aemeasurable_score_of_mem_interior hτ
  refine (integrable_norm_pow_mul_exp_of_mem_interior hτ 1).mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · exact (((innerSL ℝ τ).continuous.measurable.comp_aemeasurable hmeas).exp.smul
      hmeas).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, pow_one, mul_comm]

private lemma integrable_exp_smul_innerSL_smulRight {p : Measure Ω}
    {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}
    (hτ : τ ∈ interior (tiltedIntegrableExpSet p score)) :
    Integrable (fun y ↦ Real.exp ⟪τ, score y⟫_ℝ • (innerSL ℝ (score y)).smulRight (score y)) p := by
  have hmeas := aemeasurable_score_of_mem_interior hτ
  refine (integrable_norm_pow_mul_exp_of_mem_interior hτ 2).mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · exact ((((innerSL ℝ τ).continuous.measurable.comp_aemeasurable hmeas).exp).smul
      ((continuous_innerSL_smulRight (ι := ι)).measurable.comp_aemeasurable
        hmeas)).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp ⟪τ, score y⟫_ℝ * ‖(innerSL ℝ (score y)).smulRight (score y)‖
      _ ≤ Real.exp ⟪τ, score y⟫_ℝ * ‖score y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (norm_innerSL_smulRight_le _) (Real.exp_pos _).le
      _ = ‖score y‖ ^ 2 * Real.exp ⟪τ, score y⟫_ℝ := by ring

private lemma hasFDerivAt_integral_exp_inner_smul_score {p : Measure Ω}
    {score : Ω → EuclideanSpace ℝ ι} {τ₀ : EuclideanSpace ℝ ι}
    (hτ₀ : τ₀ ∈ interior (tiltedIntegrableExpSet p score)) :
    HasFDerivAt (fun τ ↦ ∫ y, Real.exp ⟪τ, score y⟫_ℝ • score y ∂p)
      (∫ y, Real.exp ⟪τ₀, score y⟫_ℝ • (innerSL ℝ (score y)).smulRight (score y) ∂p) τ₀ := by
  obtain ⟨δ, hδ, G, hG, hbound⟩ := exists_dominated_norm_pow_mul_exp_of_mem_interior hτ₀ 2
  have hmeas := aemeasurable_score_of_mem_interior hτ₀
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun τ y ↦ Real.exp ⟪τ, score y⟫_ℝ • score y)
    (F' := fun τ y ↦ Real.exp ⟪τ, score y⟫_ℝ • (innerSL ℝ (score y)).smulRight (score y))
    (Metric.ball_mem_nhds τ₀ hδ) ?_ (integrable_exp_smul_score_of_mem_interior hτ₀)
    (integrable_exp_smul_innerSL_smulRight hτ₀).1 ?_ hG ?_
  · filter_upwards [isOpen_interior.mem_nhds hτ₀] with τ _
    exact (((innerSL ℝ τ).continuous.measurable.comp_aemeasurable hmeas).exp.smul
      hmeas).aestronglyMeasurable
  · refine ae_of_all _ fun y τ hτ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp ⟪τ, score y⟫_ℝ * ‖(innerSL ℝ (score y)).smulRight (score y)‖
      _ ≤ Real.exp ⟪τ, score y⟫_ℝ * ‖score y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (norm_innerSL_smulRight_le _) (Real.exp_pos _).le
      _ = ‖score y‖ ^ 2 * Real.exp ⟪τ, score y⟫_ℝ := by ring
      _ ≤ G y := hbound y τ hτ
  · refine ae_of_all _ fun y τ _ ↦ ?_
    have hexp : HasFDerivAt (fun η ↦ Real.exp ⟪η, score y⟫_ℝ)
        (Real.exp ⟪τ, score y⟫_ℝ • innerSL ℝ (score y)) τ := by
      have hd := HasDerivAt.comp_hasFDerivAt τ (Real.hasDerivAt_exp ⟪score y, τ⟫_ℝ)
        (innerSL ℝ (score y)).hasFDerivAt
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm (score y)] using hd
    convert hexp.smul_const (score y) using 1
    ext v
    simp [ContinuousLinearMap.smulRight_apply, smul_smul]

/-- Fréchet derivative of the expected score vector (`eq:Vsytau`, `ET.tex` §3.3):
$\nabla_\tau E_{f_\tau}[s(y)] = V_{f_\tau}(s(y))$. -/
theorem hasFDerivAt_scoreMean [DecidableEq ι] {p : Measure Ω} {score : Ω → EuclideanSpace ℝ ι}
    {τ₀ : EuclideanSpace ℝ ι} (hτ₀ : τ₀ ∈ interior (tiltedIntegrableExpSet p score)) :
    HasFDerivAt (scoreMean p score)
      (scoreCovMatrix p score τ₀).toEuclideanLin.toContinuousLinearMap τ₀ := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hm0 : scoreMean (0 : Measure Ω) score = fun _ ↦ 0 := by
      ext τ; simp [scoreMean_def, scoreTiltedMeasure_def]
    have hc0 : scoreCovMatrix (0 : Measure Ω) score τ₀ = 0 := by
      ext i j; simp [scoreCovMatrix_def, TauCeti.covMatrix_apply, scoreTiltedMeasure_def]
    rw [hm0, hc0, map_zero, map_zero]
    exact hasFDerivAt_const (0 : EuclideanSpace ℝ ι) τ₀
  have : NeZero p := ⟨hp⟩
  have hτ₀_mem : τ₀ ∈ tiltedIntegrableExpSet p score := interior_subset hτ₀
  have hprob : IsProbabilityMeasure (scoreTiltedMeasure p score τ₀) :=
    isProbabilityMeasure_scoreTiltedMeasure hτ₀_mem
  have hZ_pos : 0 < ∫ y, Real.exp ⟪τ₀, score y⟫_ℝ ∂p :=
    integral_exp_pos ((mem_tiltedIntegrableExpSet_iff p score τ₀).1 hτ₀_mem)
  have hdZ_inv : HasFDerivAt (fun τ ↦ (∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p)⁻¹)
      (-((∫ y, Real.exp ⟪τ₀, score y⟫_ℝ ∂p) ^ 2)⁻¹ •
        ∫ y, Real.exp ⟪τ₀, score y⟫_ℝ • innerSL ℝ (score y) ∂p) τ₀ :=
    HasDerivAt.comp_hasFDerivAt τ₀ (hasDerivAt_inv hZ_pos.ne')
      (hasFDerivAt_integral_exp_inner hτ₀)
  have hdN := hasFDerivAt_integral_exp_inner_smul_score hτ₀
  have hsm_eq : scoreMean p score = fun τ ↦
      (∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p)⁻¹ • ∫ y, Real.exp ⟪τ, score y⟫_ℝ • score y ∂p := by
    funext τ
    rw [scoreMean_def, scoreTiltedMeasure_def, integral_tilted, ← MeasureTheory.integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [div_eq_inv_mul, mul_smul]
  rw [hsm_eq]
  convert HasFDerivAt.smul hdZ_inv hdN using 1
  ext v i
  have hmeas := aemeasurable_score_of_mem_interior hτ₀
  have hint_Z' : Integrable (fun y ↦ Real.exp ⟪τ₀, score y⟫_ℝ • innerSL ℝ (score y)) p := by
    refine (integrable_norm_pow_mul_exp_of_mem_interior hτ₀ 1).mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · exact (((innerSL ℝ τ₀).continuous.measurable.comp_aemeasurable hmeas).exp.smul
        ((innerSL ℝ (E := EuclideanSpace ℝ ι)).continuous.measurable.comp_aemeasurable
          hmeas)).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, pow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_innerSL_le_self _) (Real.exp_pos _).le
  have hint_N' := integrable_exp_smul_innerSL_smulRight hτ₀
  have hint_N0 := integrable_exp_smul_score_of_mem_interior hτ₀
  have hint_N'_v : Integrable
      (fun y ↦ (Real.exp ⟪τ₀, score y⟫_ℝ * ⟪score y, v⟫_ℝ) • score y) p := by
    simpa [ContinuousLinearMap.smulRight_apply, smul_smul] using hint_N'.apply_continuousLinearMap v
  have hproj_comm : ∀ g : Ω → EuclideanSpace ℝ ι, Integrable g p →
      (∫ y, g y ∂p) i = ∫ y, g y i ∂p := fun g hg ↦ by
    simpa [EuclideanSpace.coe_proj] using ((EuclideanSpace.proj i).integral_comp_comm hg).symm
  simp only [add_apply, smul_apply, ContinuousLinearMap.integral_apply hint_Z' v,
    ContinuousLinearMap.integral_apply hint_N' v, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, smul_smul]
  rw [hproj_comm _ hint_N0, hproj_comm _ hint_N'_v]
  set Z := ∫ y, Real.exp ⟪τ₀, score y⟫_ℝ ∂p
  have hlp : MemLp score 2 (scoreTiltedMeasure p score τ₀) := memLp_score_scoreTiltedMeasure hτ₀ 2
  have hcoord_lp (k : ι) : MemLp (fun y ↦ score y k) 2 (scoreTiltedMeasure p score τ₀) := by
    simpa only [EuclideanSpace.coe_proj] using
      hlp.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hcov_eq (j : ι) : scoreCovMatrix p score τ₀ i j =
      Z⁻¹ * (∫ y, Real.exp ⟪τ₀, score y⟫_ℝ * (score y i * score y j) ∂p) -
        (Z⁻¹ * ∫ y, Real.exp ⟪τ₀, score y⟫_ℝ * score y i ∂p) *
          (Z⁻¹ * ∫ y, Real.exp ⟪τ₀, score y⟫_ℝ * score y j ∂p) := by
    rw [scoreCovMatrix_apply hτ₀ i j, covariance_eq_sub (hcoord_lp i) (hcoord_lp j)]
    simp only [scoreTiltedMeasure_def, integral_tilted, smul_eq_mul, div_eq_inv_mul,
      integral_const_mul, mul_assoc, Pi.mul_apply]
    dsimp only [Z]
  have hinner_expand (y : Ω) : ⟪score y, v⟫_ℝ = ∑ j : ι, score y j * v j := by
    simp [PiLp.inner_apply, mul_comm]
  have h1_sum : ∫ y, Real.exp ⟪τ₀, score y⟫_ℝ * ⟪score y, v⟫_ℝ * score y i ∂p =
      ∑ j : ι, (∫ y, Real.exp ⟪τ₀, score y⟫_ℝ * (score y i * score y j) ∂p) * v j := by
    have hfun : (fun y ↦ Real.exp ⟪τ₀, score y⟫_ℝ * ⟪score y, v⟫_ℝ * score y i) =
        fun y ↦ ∑ j : ι, (Real.exp ⟪τ₀, score y⟫_ℝ * (score y i * score y j)) * v j := by
      ext y; rw [hinner_expand y, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun, MeasureTheory.integral_finsetSum _ fun j _ ↦ ?_]
    · simp_rw [integral_mul_const]
    · have hij : Integrable (fun y ↦ score y i * score y j) (scoreTiltedMeasure p score τ₀) :=
        (hcoord_lp i).integrable_mul (hcoord_lp j)
      rw [scoreTiltedMeasure_def,
        integrable_tilted_iff ((mem_tiltedIntegrableExpSet_iff p score τ₀).1 hτ₀_mem)] at hij
      exact (hij.mul_const (v j)).congr (ae_of_all _ fun y ↦ by simp [smul_eq_mul])
  have h2_sum : ∫ y, Real.exp ⟪τ₀, score y⟫_ℝ * ⟪score y, v⟫_ℝ ∂p =
      ∑ j : ι, (∫ y, Real.exp ⟪τ₀, score y⟫_ℝ * score y j ∂p) * v j := by
    have hfun : (fun y ↦ Real.exp ⟪τ₀, score y⟫_ℝ * ⟪score y, v⟫_ℝ) =
        fun y ↦ ∑ j : ι, (Real.exp ⟪τ₀, score y⟫_ℝ * score y j) * v j := by
      ext y; rw [hinner_expand y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun, MeasureTheory.integral_finsetSum _ fun j _ ↦ ?_]
    · simp_rw [integral_mul_const]
    · have hj : Integrable (fun y ↦ score y j) (scoreTiltedMeasure p score τ₀) :=
        (hcoord_lp j).integrable one_le_two
      rw [scoreTiltedMeasure_def,
        integrable_tilted_iff ((mem_tiltedIntegrableExpSet_iff p score τ₀).1 hτ₀_mem)] at hj
      exact (hj.mul_const (v j)).congr (ae_of_all _ fun y ↦ by simp [smul_eq_mul])
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [h1_sum, h2_sum]
  simp only [LinearMap.coe_toContinuousLinearMap']
  change ∑ j : ι, scoreCovMatrix p score τ₀ i j * v.ofLp j = _
  simp only [hcov_eq, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congr_arg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ ↦ by field_simp [hZ_pos.ne'])
    (Finset.sum_congr rfl fun j _ ↦ by field_simp [hZ_pos.ne'])

/-- Continuity of the tilted score covariance matrix $\tau \mapsto V_{f_\tau}(s(y))$ on
`interior (tiltedIntegrableExpSet p score)` (`ET.tex` §3.3). -/
theorem continuousOn_scoreCovMatrix {p : Measure Ω} {score : Ω → EuclideanSpace ℝ ι} :
    ContinuousOn (scoreCovMatrix p score) (interior (tiltedIntegrableExpSet p score)) := by
  intro τ₀ hτ₀
  refine ContinuousAt.continuousWithinAt ?_
  rcases eq_or_ne p 0 with rfl | hp
  · have hc0 : scoreCovMatrix (0 : Measure Ω) score = fun _ ↦ 0 := by
      ext τ i j; simp [scoreCovMatrix_def, TauCeti.covMatrix_apply, scoreTiltedMeasure_def]
    rw [hc0]
    exact continuousAt_const
  have : NeZero p := ⟨hp⟩
  have hmeas := aemeasurable_score_of_mem_interior hτ₀
  obtain ⟨δ₀, hδ₀, G₀, hG₀, hb₀⟩ := exists_dominated_norm_pow_mul_exp_of_mem_interior hτ₀ 0
  obtain ⟨δ₁, hδ₁, G₁, hG₁, hb₁⟩ := exists_dominated_norm_pow_mul_exp_of_mem_interior hτ₀ 1
  obtain ⟨δ₂, hδ₂, G₂, hG₂, hb₂⟩ := exists_dominated_norm_pow_mul_exp_of_mem_interior hτ₀ 2
  have hcont_Z : ContinuousAt (fun τ ↦ ∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p) τ₀ := by
    refine continuousAt_of_dominated (bound := G₀) ?_ ?_ hG₀ (ae_of_all _ fun _ ↦ by fun_prop)
    · filter_upwards [isOpen_interior.mem_nhds hτ₀] with τ _
      exact ((innerSL ℝ τ).continuous.measurable.comp_aemeasurable hmeas).exp.aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds τ₀ hδ₀] with τ hτ
      refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa using hb₀ y τ hτ
  have hcont_m1 (i : ι) :
      ContinuousAt (fun τ ↦ ∫ y, Real.exp ⟪τ, score y⟫_ℝ * score y i ∂p) τ₀ := by
    refine continuousAt_of_dominated (bound := G₁) ?_ ?_ hG₁ (ae_of_all _ fun _ ↦ by fun_prop)
    · filter_upwards [isOpen_interior.mem_nhds hτ₀] with τ _
      have hi : AEMeasurable (fun y ↦ score y i) p :=
        (EuclideanSpace.proj i).continuous.measurable.comp_aemeasurable hmeas
      exact (((innerSL ℝ τ).continuous.measurable.comp_aemeasurable hmeas).exp.mul
        hi).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds τ₀ hδ₁] with τ hτ
      refine ae_of_all _ fun y ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      calc Real.exp ⟪τ, score y⟫_ℝ * |score y i|
        _ ≤ Real.exp ⟪τ, score y⟫_ℝ * ‖score y‖ :=
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (score y) i) (Real.exp_pos _).le
        _ = ‖score y‖ ^ 1 * Real.exp ⟪τ, score y⟫_ℝ := by ring
        _ ≤ G₁ y := hb₁ y τ hτ
  have hcont_m2 (i j : ι) :
      ContinuousAt (fun τ ↦ ∫ y, Real.exp ⟪τ, score y⟫_ℝ * (score y i * score y j) ∂p) τ₀ := by
    refine continuousAt_of_dominated (bound := G₂) ?_ ?_ hG₂ (ae_of_all _ fun _ ↦ by fun_prop)
    · filter_upwards [isOpen_interior.mem_nhds hτ₀] with τ _
      have hi : AEMeasurable (fun y ↦ score y i) p :=
        (EuclideanSpace.proj i).continuous.measurable.comp_aemeasurable hmeas
      have hj : AEMeasurable (fun y ↦ score y j) p :=
        (EuclideanSpace.proj j).continuous.measurable.comp_aemeasurable hmeas
      exact (((innerSL ℝ τ).continuous.measurable.comp_aemeasurable hmeas).exp.mul
        (hi.mul hj)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds τ₀ hδ₂] with τ hτ
      refine ae_of_all _ fun y ↦ ?_
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have hcoord_sq : |score y i| * |score y j| ≤ ‖score y‖ ^ 2 := by
        rw [sq]
        exact mul_le_mul (PiLp.norm_apply_le (score y) i) (PiLp.norm_apply_le (score y) j)
          (abs_nonneg _) (norm_nonneg _)
      calc Real.exp ⟪τ, score y⟫_ℝ * (|score y i| * |score y j|)
        _ ≤ Real.exp ⟪τ, score y⟫_ℝ * ‖score y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hcoord_sq (Real.exp_pos _).le
        _ = ‖score y‖ ^ 2 * Real.exp ⟪τ, score y⟫_ℝ := by ring
        _ ≤ G₂ y := hb₂ y τ hτ
  have hZ0_pos : 0 < ∫ y, Real.exp ⟪τ₀, score y⟫_ℝ ∂p :=
    integral_exp_pos ((mem_tiltedIntegrableExpSet_iff p score τ₀).1 (interior_subset hτ₀))
  refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_
  have hev : (fun τ ↦ scoreCovMatrix p score τ i j) =ᶠ[𝓝 τ₀] fun τ ↦
      (∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p)⁻¹ *
        (∫ y, Real.exp ⟪τ, score y⟫_ℝ * (score y i * score y j) ∂p) -
      ((∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p)⁻¹ * ∫ y, Real.exp ⟪τ, score y⟫_ℝ * score y i ∂p) *
        ((∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p)⁻¹ * ∫ y, Real.exp ⟪τ, score y⟫_ℝ * score y j ∂p) := by
    filter_upwards [isOpen_interior.mem_nhds hτ₀] with τ hτ
    have : IsProbabilityMeasure (scoreTiltedMeasure p score τ) :=
      isProbabilityMeasure_scoreTiltedMeasure (interior_subset hτ)
    have hlp : MemLp score 2 (scoreTiltedMeasure p score τ) := memLp_score_scoreTiltedMeasure hτ 2
    have hcoord_lp (k : ι) : MemLp (fun y ↦ score y k) 2 (scoreTiltedMeasure p score τ) := by
      simpa only [EuclideanSpace.coe_proj] using
        hlp.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
    rw [scoreCovMatrix_apply hτ i j, covariance_eq_sub (hcoord_lp i) (hcoord_lp j)]
    simp only [scoreTiltedMeasure_def, integral_tilted, smul_eq_mul, div_eq_inv_mul,
      integral_const_mul, mul_assoc, Pi.mul_apply]
  refine ContinuousAt.congr ?_ hev.symm
  exact ((hcont_Z.inv₀ hZ0_pos.ne').mul (hcont_m2 i j)).sub
    (((hcont_Z.inv₀ hZ0_pos.ne').mul (hcont_m1 i)).mul
      ((hcont_Z.inv₀ hZ0_pos.ne').mul (hcont_m1 j)))

/-- Strict Fréchet differentiability of the expected score vector on
`interior (tiltedIntegrableExpSet p score)` (`ET.tex` §3.3). -/
theorem hasStrictFDerivAt_scoreMean [DecidableEq ι] {p : Measure Ω}
    {score : Ω → EuclideanSpace ℝ ι} {τ₀ : EuclideanSpace ℝ ι}
    (hτ₀ : τ₀ ∈ interior (tiltedIntegrableExpSet p score)) :
    HasStrictFDerivAt (scoreMean p score)
      (scoreCovMatrix p score τ₀).toEuclideanLin.toContinuousLinearMap τ₀ := by
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (f := scoreMean p score)
    (f' := fun τ ↦ (scoreCovMatrix p score τ).toEuclideanLin.toContinuousLinearMap) ?_ ?_
  · filter_upwards [isOpen_interior.mem_nhds hτ₀] with τ hτ
    exact hasFDerivAt_scoreMean hτ
  · let toCLM : Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
      LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap
    exact toCLM.continuous_of_finiteDimensional.continuousAt.comp
      (continuousOn_scoreCovMatrix.continuousAt (isOpen_interior.mem_nhds hτ₀))

end InjectivityAndSecondDerivative

section LocalInverseAndDuality

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

/-- Fenchel conjugate / minimized KL divergence metric (`ET.tex` §1.3, §3.4):
$\kappa(s) = \sup_{\tau \in \mathrm{dom}(c)} (\langle \tau, s \rangle - c(\tau))$. -/
@[expose] noncomputable def scoreCumulantConjugate (p : Measure Ω)
    (score : Ω → EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι) : ℝ :=
  sSup {r : ℝ | ∃ τ ∈ tiltedIntegrableExpSet p score, r = ⟪τ, s⟫_ℝ - scoreCumulant p score τ}

/-- Definitional expansion of `scoreCumulantConjugate`. -/
theorem scoreCumulantConjugate_def (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι)
    (s : EuclideanSpace ℝ ι) :
    scoreCumulantConjugate p score s =
      sSup {r : ℝ | ∃ τ ∈ tiltedIntegrableExpSet p score, r = ⟪τ, s⟫_ℝ - scoreCumulant p score τ} :=
  rfl

/-- Bridge between `scoreCumulantConjugate` and `TauCeti.fenchelConjugate` on `EReal`. -/
theorem scoreCumulantConjugate_eq_toReal_fenchelConjugate {p : Measure Ω} [IsFiniteMeasure p]
    (score : Ω → EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι) :
    scoreCumulantConjugate p score s =
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
        (fun τ ↦ by classical exact
          if τ ∈ tiltedIntegrableExpSet p score then (scoreCumulant p score τ : EReal) else ⊤)
        s).toReal := by
  classical
  set S : Set ℝ :=
    {r : ℝ | ∃ τ ∈ tiltedIntegrableExpSet p score, r = ⟪τ, s⟫_ℝ - scoreCumulant p score τ}
  set F : EReal :=
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
      (fun τ ↦ if τ ∈ tiltedIntegrableExpSet p score then (scoreCumulant p score τ : EReal) else ⊤)
      s
  have hS_ne : S.Nonempty := ⟨⟪(0 : EuclideanSpace ℝ ι), s⟫_ℝ - scoreCumulant p score 0,
    0, zero_mem_tiltedIntegrableExpSet, rfl⟩
  have hterm : ∀ τ : EuclideanSpace ℝ ι,
      ((innerₗ (EuclideanSpace ℝ ι) τ s : EReal) -
        if τ ∈ tiltedIntegrableExpSet p score then (scoreCumulant p score τ : EReal) else ⊤) =
        if τ ∈ tiltedIntegrableExpSet p score then
          ((⟪τ, s⟫_ℝ - scoreCumulant p score τ : ℝ) : EReal)
        else ⊥ := fun τ ↦ by
    simp only [innerₗ_apply_apply]
    split_ifs with hτ
    · rw [← EReal.coe_sub]
    · simp
  have hF_eq : F = ⨆ τ : EuclideanSpace ℝ ι,
      if τ ∈ tiltedIntegrableExpSet p score then
        ((⟪τ, s⟫_ℝ - scoreCumulant p score τ : ℝ) : EReal)
      else ⊥ := by
    simp only [F, TauCeti.fenchelConjugate_apply, hterm]
  have hF_ne_bot : F ≠ ⊥ := by
    have h0 : ((⟪(0 : EuclideanSpace ℝ ι), s⟫_ℝ - scoreCumulant p score 0 : ℝ) : EReal) ≤ F := by
      rw [hF_eq]; refine le_iSup_of_le (0 : EuclideanSpace ℝ ι) ?_; simp
    exact fun hbot ↦ by rw [hbot] at h0; exact EReal.coe_ne_bot _ (le_bot_iff.mp h0)
  by_cases hbdd : BddAbove S
  · obtain ⟨M, hM⟩ := hbdd
    have hF_ne_top : F ≠ ⊤ := by
      have hle : F ≤ (M : EReal) := by
        rw [hF_eq]; refine iSup_le fun τ ↦ ?_
        split_ifs with hτ
        · exact EReal.coe_le_coe_iff.mpr (hM ⟨τ, hτ, rfl⟩)
        · exact bot_le
      exact fun htop ↦ by rw [htop] at hle; exact EReal.coe_ne_top _ (top_le_iff.mp hle)
    rw [scoreCumulantConjugate_def, ← EReal.coe_eq_coe_iff, EReal.coe_toReal hF_ne_top hF_ne_bot]
    refine le_antisymm ?_ ?_
    · rw [← EReal.coe_toReal hF_ne_top hF_ne_bot, EReal.coe_le_coe_iff]
      refine csSup_le hS_ne fun r ⟨τ, hτ, hr⟩ ↦ ?_
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hF_ne_top hF_ne_bot, hr, hF_eq]
      refine le_iSup_of_le τ ?_; simp [hτ]
    · rw [hF_eq]; refine iSup_le fun τ ↦ ?_
      split_ifs with hτ
      · exact EReal.coe_le_coe_iff.mpr (le_csSup ⟨M, hM⟩ ⟨τ, hτ, rfl⟩)
      · exact bot_le
  · have hF_top : F = ⊤ := by
      refine eq_top_iff.mpr (le_of_forall_lt fun x hx ↦ ?_)
      by_cases hbot : x = (⊥ : EReal)
      · subst hbot; exact bot_lt_iff_ne_bot.mpr hF_ne_bot
      obtain ⟨r, ⟨τ, hτ, rfl⟩, hr⟩ := not_bddAbove_iff.mp hbdd x.toReal
      rw [← EReal.coe_toReal hx.ne hbot, hF_eq]
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hr) (le_iSup_of_le τ ?_)
      simp [hτ]
    rw [scoreCumulantConjugate_def, Real.sSup_of_not_bddAbove hbdd, hF_top, EReal.toReal_top]

/-- Nonnegativity of `scoreCumulantConjugate` for any probability baseline $p$. -/
theorem scoreCumulantConjugate_nonneg {p : Measure Ω} [IsProbabilityMeasure p]
    (score : Ω → EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι) :
    0 ≤ scoreCumulantConjugate p score s := by
  set S : Set ℝ :=
    {r : ℝ | ∃ τ ∈ tiltedIntegrableExpSet p score, r = ⟪τ, s⟫_ℝ - scoreCumulant p score τ}
  by_cases hbdd : BddAbove S
  · rw [scoreCumulantConjugate_def]
    exact le_csSup hbdd ⟨0, zero_mem_tiltedIntegrableExpSet, by simp⟩
  · rw [scoreCumulantConjugate_def, Real.sSup_of_not_bddAbove hbdd]

private lemma inner_sub_scoreCumulant_le_at_scoreMean {p : Measure Ω} [IsProbabilityMeasure p]
    {score : Ω → EuclideanSpace ℝ ι} {τ η : EuclideanSpace ℝ ι}
    (hτ : τ ∈ tiltedIntegrableExpSet p score)
    (hint : Integrable score (scoreTiltedMeasure p score τ))
    (hη : η ∈ tiltedIntegrableExpSet p score) :
    ⟪η, scoreMean p score τ⟫_ℝ - scoreCumulant p score η ≤
      ⟪τ, scoreMean p score τ⟫_ℝ - scoreCumulant p score τ := by
  have _ : IsProbabilityMeasure (scoreTiltedMeasure p score τ) :=
    isProbabilityMeasure_scoreTiltedMeasure hτ
  have hi_inner : Integrable (fun y ↦ ⟪η - τ, score y⟫_ℝ) (scoreTiltedMeasure p score τ) :=
    (innerSL ℝ (η - τ)).integrable_comp hint
  have hint_lhs : Integrable
      (fun y ↦ ⟪η - τ, score y⟫_ℝ - (scoreCumulant p score η - scoreCumulant p score τ) + 1)
      (scoreTiltedMeasure p score τ) :=
    (hi_inner.sub (integrable_const _)).add (integrable_const _)
  have hrhs_eq : (fun y ↦ Real.exp (⟪η - τ, score y⟫_ℝ -
      (scoreCumulant p score η - scoreCumulant p score τ))) =
      fun y ↦ Real.exp (scoreCumulant p score τ - scoreCumulant p score η) *
        Real.exp ⟪η - τ, score y⟫_ℝ := by
    ext y; rw [← Real.exp_add]; congr 1; ring
  have hint_exp_diff : Integrable (fun y ↦ Real.exp ⟪η - τ, score y⟫_ℝ)
      (scoreTiltedMeasure p score τ) := by
    rw [scoreTiltedMeasure_def,
      integrable_tilted_iff ((mem_tiltedIntegrableExpSet_iff p score τ).1 hτ)]
    refine ((mem_tiltedIntegrableExpSet_iff p score η).1 hη).congr (ae_of_all _ fun y ↦ ?_)
    simp only [smul_eq_mul, ← Real.exp_add, inner_sub_left]
    congr 1; ring
  have hint_rhs : Integrable (fun y ↦ Real.exp (⟪η - τ, score y⟫_ℝ -
      (scoreCumulant p score η - scoreCumulant p score τ)))
      (scoreTiltedMeasure p score τ) := by
    rw [hrhs_eq]; exact hint_exp_diff.const_mul _
  have hle_int := integral_mono hint_lhs hint_rhs (fun y ↦ Real.add_one_le_exp _)
  have hcomm := (innerSL ℝ (η - τ)).integral_comp_comm hint
  simp only [innerSL_apply_apply, ← scoreMean_def] at hcomm
  have hsub_int : ∫ y, (⟪η - τ, score y⟫_ℝ -
      (scoreCumulant p score η - scoreCumulant p score τ)) ∂(scoreTiltedMeasure p score τ) =
      ⟪η - τ, scoreMean p score τ⟫_ℝ - (scoreCumulant p score η - scoreCumulant p score τ) := by
    rw [integral_sub hi_inner (integrable_const _), hcomm, integral_const, probReal_univ, one_smul]
  have hlhs_val : ∫ y, (⟪η - τ, score y⟫_ℝ -
      (scoreCumulant p score η - scoreCumulant p score τ) + 1) ∂(scoreTiltedMeasure p score τ) =
      ⟪η - τ, scoreMean p score τ⟫_ℝ - (scoreCumulant p score η - scoreCumulant p score τ) + 1 := by
    rw [integral_add
      (f := fun y ↦ ⟪η - τ, score y⟫_ℝ - (scoreCumulant p score η - scoreCumulant p score τ))
      (g := fun _ ↦ (1 : ℝ)) (hi_inner.sub (integrable_const _)) (integrable_const _),
      hsub_int, integral_const, probReal_univ, one_smul]
  have hrhs_val : ∫ y, Real.exp (⟪η - τ, score y⟫_ℝ -
      (scoreCumulant p score η - scoreCumulant p score τ)) ∂(scoreTiltedMeasure p score τ) = 1 := by
    rw [hrhs_eq, integral_const_mul, scoreTiltedMeasure_def, integral_tilted]
    have hcomb : ∫ y, (Real.exp ⟪τ, score y⟫_ℝ / ∫ z, Real.exp ⟪τ, score z⟫_ℝ ∂p) •
        Real.exp ⟪η - τ, score y⟫_ℝ ∂p =
        (∫ z, Real.exp ⟪τ, score z⟫_ℝ ∂p)⁻¹ * ∫ y, Real.exp ⟪η, score y⟫_ℝ ∂p := by
      have hfun : (fun y ↦ (Real.exp ⟪τ, score y⟫_ℝ / ∫ z, Real.exp ⟪τ, score z⟫_ℝ ∂p) •
          Real.exp ⟪η - τ, score y⟫_ℝ) =
          fun y ↦ (∫ z, Real.exp ⟪τ, score z⟫_ℝ ∂p)⁻¹ * Real.exp ⟪η, score y⟫_ℝ := by
        ext y; rw [smul_eq_mul, div_eq_inv_mul, mul_assoc, ← Real.exp_add, inner_sub_left]
        congr 2; ring
      rw [hfun, integral_const_mul]
    rw [hcomb, ← exp_scoreCumulant hτ, ← exp_scoreCumulant hη, ← Real.exp_neg,
      ← Real.exp_add, ← Real.exp_add]
    have hzero : scoreCumulant p score τ - scoreCumulant p score η +
        (-scoreCumulant p score τ + scoreCumulant p score η) = 0 := by ring
    rw [hzero, Real.exp_zero]
  rw [hlhs_val, hrhs_val, inner_sub_left] at hle_int
  linarith

/-- Exact evaluation of `scoreCumulantConjugate` at an attainable expected score
$s = E_{f_\tau}[s(y)]$ (`ET.tex` §1.3, §3.4):
$\kappa(E_{f_\tau}[s(y)]) = \langle \tau, E_{f_\tau}[s(y)] \rangle - c(\tau)$. -/
theorem scoreCumulantConjugate_scoreMean_eq {p : Measure Ω} [IsProbabilityMeasure p]
    {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}
    (hτ : τ ∈ tiltedIntegrableExpSet p score)
    (hint : Integrable score (scoreTiltedMeasure p score τ)) :
    scoreCumulantConjugate p score (scoreMean p score τ) =
      ⟪τ, scoreMean p score τ⟫_ℝ - scoreCumulant p score τ := by
  rw [scoreCumulantConjugate_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨⟪τ, scoreMean p score τ⟫_ℝ - scoreCumulant p score τ, τ, hτ, rfl⟩ ?_
    rintro r ⟨η, hη, rfl⟩
    exact inner_sub_scoreCumulant_le_at_scoreMean hτ hint hη
  · refine le_csSup ⟨⟪τ, scoreMean p score τ⟫_ℝ - scoreCumulant p score τ, ?_⟩ ⟨τ, hτ, rfl⟩
    rintro r ⟨η, hη, rfl⟩
    exact inner_sub_scoreCumulant_le_at_scoreMean hτ hint hη

/-- Specialization of `scoreCumulantConjugate_scoreMean_eq` to interior tilting parameters. -/
theorem scoreCumulantConjugate_scoreMean_eq_of_mem_interior {p : Measure Ω}
    [IsProbabilityMeasure p] {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}
    (hτ : τ ∈ interior (tiltedIntegrableExpSet p score)) :
    scoreCumulantConjugate p score (scoreMean p score τ) =
      ⟪τ, scoreMean p score τ⟫_ℝ - scoreCumulant p score τ := by
  have _ : IsProbabilityMeasure (scoreTiltedMeasure p score τ) :=
    isProbabilityMeasure_scoreTiltedMeasure (interior_subset hτ)
  exact scoreCumulantConjugate_scoreMean_eq (interior_subset hτ)
    ((memLp_score_scoreTiltedMeasure hτ 1).integrable le_rfl)

/-- At the baseline score $s_0 = E_{f_0}[s(y)]$, `scoreCumulantConjugate` vanishes
(`ET.tex` §1.3). -/
@[simp]
theorem scoreCumulantConjugate_scoreMean_zero {p : Measure Ω} [IsProbabilityMeasure p]
    {score : Ω → EuclideanSpace ℝ ι} (hint : Integrable score p) :
    scoreCumulantConjugate p score (scoreMean p score 0) = 0 := by
  have _ : IsProbabilityMeasure (scoreTiltedMeasure p score 0) :=
    isProbabilityMeasure_scoreTiltedMeasure zero_mem_tiltedIntegrableExpSet
  have hint0 : Integrable score (scoreTiltedMeasure p score 0) := by
    rwa [scoreTiltedMeasure_zero]
  rw [scoreCumulantConjugate_scoreMean_eq zero_mem_tiltedIntegrableExpSet hint0]
  simp

/-- Gradient duality identity (`eq:taueqderivks`, `ET.tex` §3.4):
on any open neighborhood $U$ carrying a differentiable local inverse $\tau_{\mathrm{inv}}$ of
$\tau \mapsto E_{f_\tau}[s(y)]$, $\nabla_s \kappa(s') = \tau_{\mathrm{inv}}(s')$. -/
theorem hasFDerivAt_scoreCumulantConjugate_of_localInverse {p : Measure Ω}
    [IsProbabilityMeasure p] {score : Ω → EuclideanSpace ℝ ι}
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) {s' : EuclideanSpace ℝ ι} (hs' : s' ∈ U)
    {τInv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hτInv_mem : ∀ s ∈ U, τInv s ∈ interior (tiltedIntegrableExpSet p score))
    (hτInv_inv : ∀ s ∈ U, scoreMean p score (τInv s) = s)
    (hτInv_diff : DifferentiableAt ℝ τInv s') :
    HasFDerivAt (scoreCumulantConjugate p score) (innerSL ℝ (τInv s')) s' := by
  have hev : scoreCumulantConjugate p score =ᶠ[𝓝 s']
      fun s ↦ ⟪τInv s, s⟫_ℝ - scoreCumulant p score (τInv s) := by
    filter_upwards [hU.mem_nhds hs'] with s hs
    have hmean_s : scoreMean p score (τInv s) = s := hτInv_inv s hs
    rw [← hmean_s, scoreCumulantConjugate_scoreMean_eq_of_mem_interior (hτInv_mem s hs), hmean_s]
  have hd_τ : HasFDerivAt τInv (fderiv ℝ τInv s') s' := hτInv_diff.hasFDerivAt
  have hd_inner : HasFDerivAt (fun s ↦ ⟪τInv s, s⟫_ℝ)
      ((fderivInnerCLM ℝ (τInv s', s')).comp
        ((fderiv ℝ τInv s').prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)))) s' :=
    HasFDerivAt.inner (𝕜 := ℝ) hd_τ (hasFDerivAt_id s')
  have hd_cum : HasFDerivAt (fun s ↦ scoreCumulant p score (τInv s))
      ((innerSL ℝ s').comp (fderiv ℝ τInv s')) s' := by
    have hc := hasFDerivAt_scoreCumulant (hτInv_mem s' hs')
    rw [hτInv_inv s' hs'] at hc
    exact HasFDerivAt.comp s' hc hd_τ
  refine (hd_inner.sub hd_cum).congr_of_eventuallyEq hev |>.congr_fderiv ?_
  ext v
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply]
  rw [real_inner_comm (fderiv ℝ τInv s' v) s']
  ring

private noncomputable def unitMatrixToEuclideanCLE [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsUnit M) : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := M.toEuclideanLin
      invFun := M⁻¹.toEuclideanLin
      left_inv := fun x ↦ by
        ext i
        dsimp [Matrix.toEuclideanLin]
        rw [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
          Matrix.one_mulVec]
      right_inv := fun x ↦ by
        ext i
        dsimp [Matrix.toEuclideanLin]
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
          Matrix.one_mulVec] }

private lemma unitMatrixToEuclideanCLE_toCLM [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : IsUnit M) :
    (unitMatrixToEuclideanCLE hM : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) =
      M.toEuclideanLin.toContinuousLinearMap :=
  rfl

private lemma unitMatrixToEuclideanCLE_symm_toCLM [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsUnit M) :
    ((unitMatrixToEuclideanCLE hM).symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) =
      M⁻¹.toEuclideanLin.toContinuousLinearMap :=
  rfl

/-- Local inverse theorem and gradient duality (`ET.tex` §3.4, `eq:taueqderivks`):
under `IsMinimalScore` at $\tau_0 \in \mathrm{int}(\mathrm{dom}(c))$, the expected score map
admits a local smooth inverse $\tau_{\mathrm{inv}}$ on an open neighborhood $U$ of
$s_0 = E_{f_{\tau_0}}[s(y)]$ with $\partial\tau_{\mathrm{inv}}/\partial s' =
V_{f_{\tau_{\mathrm{inv}}(s')}}(s(y))^{-1}$ and $\nabla_s \kappa(s') = \tau_{\mathrm{inv}}(s')$. -/
theorem exists_localInverse_scoreMean_and_conjugate {p : Measure Ω} [IsProbabilityMeasure p]
    [DecidableEq ι] {score : Ω → EuclideanSpace ℝ ι} (hmin : IsMinimalScore p score)
    {τ₀ : EuclideanSpace ℝ ι} (hτ₀ : τ₀ ∈ interior (tiltedIntegrableExpSet p score)) :
    ∃ (U V : Set (EuclideanSpace ℝ ι)) (τInv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      IsOpen U ∧ scoreMean p score τ₀ ∈ U ∧
      IsOpen V ∧ τ₀ ∈ V ∧
      (∀ τ ∈ V, scoreMean p score τ ∈ U ∧ τInv (scoreMean p score τ) = τ) ∧
      (∀ s' ∈ U, τInv s' ∈ interior (tiltedIntegrableExpSet p score) ∧
        scoreMean p score (τInv s') = s') ∧
      (∀ s' ∈ U, HasFDerivAt τInv
        (scoreCovMatrix p score (τInv s'))⁻¹.toEuclideanLin.toContinuousLinearMap s') ∧
      (∀ s' ∈ U, HasFDerivAt (scoreCumulantConjugate p score) (innerSL ℝ (τInv s')) s') := by
  let e₀ := unitMatrixToEuclideanCLE ((posDef_scoreCovMatrix_iff_isMinimalScore hτ₀).2 hmin).isUnit
  have hd₀ : HasStrictFDerivAt (scoreMean p score)
      (e₀ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) τ₀ := by
    rw [unitMatrixToEuclideanCLE_toCLM]
    exact hasStrictFDerivAt_scoreMean hτ₀
  let φ := hd₀.toOpenPartialHomeomorph (scoreMean p score)
  let U : Set (EuclideanSpace ℝ ι) :=
    φ.target ∩ φ.symm ⁻¹' interior (tiltedIntegrableExpSet p score)
  let τInv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := φ.symm
  let V : Set (EuclideanSpace ℝ ι) :=
    interior (tiltedIntegrableExpSet p score) ∩ φ.source ∩ scoreMean p score ⁻¹' U
  have hU_open : IsOpen U :=
    φ.continuousOn_symm.isOpen_inter_preimage φ.open_target isOpen_interior
  have hs₀_target : scoreMean p score τ₀ ∈ φ.target :=
    hd₀.image_mem_toOpenPartialHomeomorph_target
  have hτ₀_source : τ₀ ∈ φ.source :=
    hd₀.mem_toOpenPartialHomeomorph_source
  have hφ_coe : (φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = scoreMean p score :=
    hd₀.toOpenPartialHomeomorph_coe
  have hτInv_s₀ : τInv (scoreMean p score τ₀) = τ₀ := by
    have h1 : φ.symm (φ τ₀) = τ₀ := φ.left_inv hτ₀_source
    rwa [hφ_coe] at h1
  have hs₀_U : scoreMean p score τ₀ ∈ U := ⟨hs₀_target, by simp [τInv, hτInv_s₀, hτ₀]⟩
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro τ hτ
    exact inter_mem ((isOpen_interior.inter φ.open_source).mem_nhds hτ.1)
      ((hasFDerivAt_scoreMean hτ.1.1).continuousAt.preimage_mem_nhds (hU_open.mem_nhds hτ.2))
  have hτ₀_V : τ₀ ∈ V := ⟨⟨hτ₀, hτ₀_source⟩, hs₀_U⟩
  have hU_right : ∀ s' ∈ U, τInv s' ∈ interior (tiltedIntegrableExpSet p score) ∧
      scoreMean p score (τInv s') = s' := fun s' hs' ↦ by
    refine ⟨hs'.2, ?_⟩
    have h1 : φ (φ.symm s') = s' := φ.right_inv hs'.1
    rwa [hφ_coe] at h1
  have hU_deriv : ∀ s' ∈ U, HasFDerivAt τInv
      (scoreCovMatrix p score (τInv s'))⁻¹.toEuclideanLin.toContinuousLinearMap s' := by
    intro s' hs'
    obtain ⟨hτ'_mem, hτ'_mean⟩ := hU_right s' hs'
    let e' := unitMatrixToEuclideanCLE
      ((posDef_scoreCovMatrix_iff_isMinimalScore hτ'_mem).2 hmin).isUnit
    have hd' : HasStrictFDerivAt (scoreMean p score)
        (e' : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (τInv s') := by
      rw [unitMatrixToEuclideanCLE_toCLM]
      exact hasStrictFDerivAt_scoreMean hτ'_mem
    have hleft_ev : ∀ᶠ x in 𝓝 (τInv s'), τInv (scoreMean p score x) = x := by
      filter_upwards [φ.open_source.mem_nhds (φ.map_target hs'.1)] with x hx
      have h1 : φ.symm (φ x) = x := φ.left_inv hx
      rwa [hφ_coe] at h1
    have hinv_strict := hd'.to_local_left_inverse hleft_ev
    rw [hτ'_mean, unitMatrixToEuclideanCLE_symm_toCLM] at hinv_strict
    exact hinv_strict.hasFDerivAt
  refine ⟨U, V, τInv, hU_open, hs₀_U, hV_open, hτ₀_V, ?_, hU_right, hU_deriv, ?_⟩
  · intro τ hτ
    refine ⟨hτ.2, ?_⟩
    have h1 : φ.symm (φ τ) = τ := φ.left_inv hτ.1.2
    rwa [hφ_coe] at h1
  · intro s' hs'
    exact hasFDerivAt_scoreCumulantConjugate_of_localInverse hU_open hs'
      (fun s hs ↦ (hU_right s hs).1) (fun s hs ↦ (hU_right s hs).2)
      (hU_deriv s' hs').differentiableAt

end LocalInverseAndDuality

section ConvexityOfConjugate

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

/-- Positive definiteness of the inverse score covariance matrix $V_{f_\tau}(s(y))^{-1}$
(`ET.tex` §3.5). -/
theorem posDef_inv_scoreCovMatrix_of_isMinimalScore {p : Measure Ω} [IsFiniteMeasure p]
    [DecidableEq ι] {score : Ω → EuclideanSpace ℝ ι} (hmin : IsMinimalScore p score)
    {τ : EuclideanSpace ℝ ι} (hτ : τ ∈ interior (tiltedIntegrableExpSet p score)) :
    (scoreCovMatrix p score τ)⁻¹.PosDef :=
  ((posDef_scoreCovMatrix_iff_isMinimalScore hτ).2 hmin).inv

/-- Second derivative identity for the Fenchel conjugate / KL metric (`eq:taueq2ndderivks`,
`ET.tex` §3.5): $\nabla^2_s \kappa(s') = V_{f_{\tau_{\mathrm{inv}}(s')}}(s(y))^{-1}$. -/
theorem hasFDerivAt_fderiv_scoreCumulantConjugate_of_localInverse {p : Measure Ω}
    [IsProbabilityMeasure p] [DecidableEq ι] {score : Ω → EuclideanSpace ℝ ι}
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) {s' : EuclideanSpace ℝ ι} (hs' : s' ∈ U)
    {τInv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hτInv_mem : ∀ s ∈ U, τInv s ∈ interior (tiltedIntegrableExpSet p score))
    (hτInv_inv : ∀ s ∈ U, scoreMean p score (τInv s) = s)
    (hτInv_diff : ∀ s ∈ U, DifferentiableAt ℝ τInv s)
    (hτInv_deriv : HasFDerivAt τInv
      (scoreCovMatrix p score (τInv s'))⁻¹.toEuclideanLin.toContinuousLinearMap s') :
    HasFDerivAt (fderiv ℝ (scoreCumulantConjugate p score))
      ((innerSL ℝ (E := EuclideanSpace ℝ ι)).comp
        (scoreCovMatrix p score (τInv s'))⁻¹.toEuclideanLin.toContinuousLinearMap) s' := by
  have hev : fderiv ℝ (scoreCumulantConjugate p score) =ᶠ[𝓝 s'] fun s ↦ innerSL ℝ (τInv s) := by
    filter_upwards [hU.mem_nhds hs'] with s hs
    exact (hasFDerivAt_scoreCumulantConjugate_of_localInverse hU hs hτInv_mem hτInv_inv
      (hτInv_diff s hs)).fderiv
  exact (HasFDerivAt.comp s' (innerSL ℝ (E := EuclideanSpace ℝ ι)).hasFDerivAt
    hτInv_deriv).congr_of_eventuallyEq hev

/-- Global convexity of `scoreCumulantConjugate` on its effective domain (`ET.tex` §3.5). -/
theorem convexOn_scoreCumulantConjugate {p : Measure Ω} [IsFiniteMeasure p]
    (score : Ω → EuclideanSpace ℝ ι) :
    ConvexOn ℝ
      {s : EuclideanSpace ℝ ι | BddAbove
        {r : ℝ | ∃ τ ∈ tiltedIntegrableExpSet p score,
          r = ⟪τ, s⟫_ℝ - scoreCumulant p score τ}}
      (scoreCumulantConjugate p score) := by
  classical
  let f : EuclideanSpace ℝ ι → EReal := fun τ ↦
    if τ ∈ tiltedIntegrableExpSet p score then (scoreCumulant p score τ : EReal) else ⊤
  let fStar : EuclideanSpace ℝ ι → EReal :=
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) f
  have hepi : Convex ℝ {q : EuclideanSpace ℝ ι × ℝ | fStar q.1 ≤ (q.2 : EReal)} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) f
  have hbot : ∀ s : EuclideanSpace ℝ ι, fStar s ≠ ⊥ := fun s ↦ by
    refine TauCeti.fenchelConjugate_ne_bot (B := innerₗ (EuclideanSpace ℝ ι)) (f := f)
      (x := 0) ?_ s
    simp [f]
  have hconv_toReal := TauCeti.convexOn_toReal hepi hbot
  have hdom_eq : {s : EuclideanSpace ℝ ι | fStar s ≠ ⊤} =
      {s : EuclideanSpace ℝ ι | BddAbove
        {r : ℝ | ∃ τ ∈ tiltedIntegrableExpSet p score,
          r = ⟪τ, s⟫_ℝ - scoreCumulant p score τ}} := by
    ext s
    simp only [Set.mem_ofPred_eq, ne_eq]
    set S : Set ℝ :=
      {r : ℝ | ∃ τ ∈ tiltedIntegrableExpSet p score, r = ⟪τ, s⟫_ℝ - scoreCumulant p score τ}
    have hterm : ∀ τ : EuclideanSpace ℝ ι,
        ((innerₗ (EuclideanSpace ℝ ι) τ s : EReal) - f τ) =
          if τ ∈ tiltedIntegrableExpSet p score then
            ((⟪τ, s⟫_ℝ - scoreCumulant p score τ : ℝ) : EReal)
          else ⊥ := fun τ ↦ by
      simp only [f, innerₗ_apply_apply]
      split_ifs with hτ
      · rw [← EReal.coe_sub]
      · simp
    have hF_eq : fStar s = ⨆ τ : EuclideanSpace ℝ ι,
        if τ ∈ tiltedIntegrableExpSet p score then
          ((⟪τ, s⟫_ℝ - scoreCumulant p score τ : ℝ) : EReal)
        else ⊥ := by
      simp only [fStar, TauCeti.fenchelConjugate_apply, hterm]
    constructor
    · intro hne_top
      by_contra hnbdd
      apply hne_top
      refine eq_top_iff.mpr (le_of_forall_lt fun x hx ↦ ?_)
      by_cases hbot_x : x = (⊥ : EReal)
      · subst hbot_x; exact bot_lt_iff_ne_bot.mpr (hbot s)
      obtain ⟨r, ⟨τ, hτ, rfl⟩, hr⟩ := not_bddAbove_iff.mp hnbdd x.toReal
      rw [← EReal.coe_toReal hx.ne hbot_x, hF_eq]
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hr) (le_iSup_of_le τ ?_)
      simp [hτ]
    · rintro ⟨M, hM⟩ htop
      have hle : fStar s ≤ (M : EReal) := by
        rw [hF_eq]; refine iSup_le fun τ ↦ ?_
        split_ifs with hτ
        · exact EReal.coe_le_coe_iff.mpr (hM ⟨τ, hτ, rfl⟩)
        · exact bot_le
      rw [htop] at hle; exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  have hfun_eq : (fun s ↦ (fStar s).toReal) = scoreCumulantConjugate p score := by
    ext s; exact (scoreCumulantConjugate_eq_toReal_fenchelConjugate score s).symm
  rwa [hdom_eq, hfun_eq] at hconv_toReal

end ConvexityOfConjugate

section SmallPerturbations

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

/-- First-order Taylor approximation of $s(\tau) = E_{f_\tau}[s(y)]$ around $\tau = 0$
(`ET.tex` §3.6): $s(\tau) - s_0 - V \tau = o(\|\tau\|)$. -/
theorem scoreMean_taylor_one {p : Measure Ω} [DecidableEq ι]
    {score : Ω → EuclideanSpace ℝ ι}
    (h0 : (0 : EuclideanSpace ℝ ι) ∈ interior (tiltedIntegrableExpSet p score)) :
    (fun τ ↦ scoreMean p score τ - scoreMean p score 0 -
      (scoreCovMatrix p score 0).toEuclideanLin τ) =o[𝓝 0] fun τ ↦ ‖τ‖ := by
  have hd := Asymptotics.isLittleO_norm_right.mpr (hasFDerivAt_scoreMean h0).isLittleO
  simpa only [sub_zero, LinearMap.coe_toContinuousLinearMap'] using hd

/-- First-order Taylor approximation of the local inverse $\tau(s_0 + \varepsilon)$ around
$\varepsilon = 0$ (`ET.tex` §3.6):
$\tau(s_0 + \varepsilon) - \Lambda \varepsilon = o(\|\varepsilon\|)$, where $\Lambda = V^{-1}$. -/
theorem localInverse_scoreMean_taylor_one {p : Measure Ω} [DecidableEq ι]
    {score : Ω → EuclideanSpace ℝ ι}
    {τInv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hτInv0 : τInv (scoreMean p score 0) = 0)
    (hτInv_deriv0 : HasFDerivAt τInv
      (scoreCovMatrix p score 0)⁻¹.toEuclideanLin.toContinuousLinearMap
      (scoreMean p score 0)) :
    (fun ε ↦ τInv (scoreMean p score 0 + ε) -
      (scoreCovMatrix p score 0)⁻¹.toEuclideanLin ε) =o[𝓝 0] fun ε ↦ ‖ε‖ := by
  have hshift : HasFDerivAt (fun ε ↦ scoreMean p score 0 + ε)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) 0 := by
    simpa using (hasFDerivAt_id (0 : EuclideanSpace ℝ ι)).const_add (scoreMean p score 0)
  have hcomp := Asymptotics.isLittleO_norm_right.mpr
    (HasFDerivAt.comp (0 : EuclideanSpace ℝ ι) (by simpa using hτInv_deriv0) hshift).isLittleO
  simpa [Function.comp_def, hτInv0, LinearMap.coe_toContinuousLinearMap'] using hcomp

private lemma inner_toEuclideanLin_symm [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪M.toEuclideanLin x, y⟫_ℝ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  rw [hM.eq] at hadj
  rw [← LinearMap.adjoint_inner_right, ← hadj]

private lemma hasFDerivAt_half_quad [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ⟪z, M.toEuclideanLin z⟫_ℝ)
      (innerSL ℝ (M.toEuclideanLin x)) x := by
  have hd_lin : HasFDerivAt (fun z ↦ M.toEuclideanLin z) M.toEuclideanLin.toContinuousLinearMap x :=
    M.toEuclideanLin.toContinuousLinearMap.hasFDerivAt
  have hd_inner : HasFDerivAt (fun z ↦ ⟪z, M.toEuclideanLin z⟫_ℝ)
      ((fderivInnerCLM ℝ (x, M.toEuclideanLin x)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod
          M.toEuclideanLin.toContinuousLinearMap)) x :=
    HasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_id x) hd_lin
  convert hd_inner.const_mul (1 / 2 : ℝ) using 1
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap']
  rw [inner_toEuclideanLin_symm hM x v, real_inner_comm v (M.toEuclideanLin x)]
  ring

private lemma isLittleO_sq_of_hasFDerivAt_isLittleO_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {φ' : E → E →L[ℝ] ℝ} (hφ0 : φ 0 = 0)
    (hder : ∀ᶠ x in 𝓝 (0 : E), HasFDerivAt φ (φ' x) x)
    (ho : φ' =o[𝓝 (0 : E)] fun x ↦ ‖x‖) :
    φ =o[𝓝 (0 : E)] fun x ↦ ‖x‖ ^ 2 := by
  rw [Asymptotics.isLittleO_iff] at ho ⊢
  intro c hc
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hder
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp (ho hc)
  refine Metric.mem_nhds_iff.mpr ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ε hε ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hε
  have hε_r₁ : ‖ε‖ < r₁ := lt_of_lt_of_le hε (min_le_left _ _)
  have hε_r₂ : ‖ε‖ < r₂ := lt_of_lt_of_le hε (min_le_right _ _)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := φ) (f' := φ') (s := Metric.closedBall 0 ‖ε‖) (C := c * ‖ε‖)
    (fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hx_r₁ : x ∈ Metric.ball (0 : E) r₁ := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hx hε_r₁
      exact (hball₁ hx_r₁).hasFDerivWithinAt)
    (fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hx_r₂ : x ∈ Metric.ball (0 : E) r₂ := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hx hε_r₂
      have h1 : ‖φ' x‖ ≤ c * ‖x‖ := by simpa using hball₂ hx_r₂
      exact h1.trans (mul_le_mul_of_nonneg_left hx hc.le))
    (convex_closedBall 0 ‖ε‖)
    (Metric.mem_closedBall_self (norm_nonneg ε))
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
  rw [hφ0, sub_zero, sub_zero] at hmvt
  simpa [Real.norm_of_nonneg (sq_nonneg _), sq, mul_assoc] using hmvt

/-- Second-order Taylor expansion of the KL metric $\kappa(s_0 + \varepsilon)$ around the baseline
$s_0 = E_p[s(y)]$ (`ET.tex` §3.6, eq. 361 with exact factor $1/2$):
$\kappa(s_0 + \varepsilon) - \frac{1}{2} \langle \varepsilon, \Lambda \varepsilon \rangle =
o(\|\varepsilon\|^2)$, where $\Lambda = V^{-1}$. -/
theorem scoreCumulantConjugate_taylor_two {p : Measure Ω} [IsProbabilityMeasure p]
    [DecidableEq ι] {score : Ω → EuclideanSpace ℝ ι} (hmin : IsMinimalScore p score)
    (h0 : (0 : EuclideanSpace ℝ ι) ∈ interior (tiltedIntegrableExpSet p score)) :
    (fun ε ↦ scoreCumulantConjugate p score (scoreMean p score 0 + ε) -
      (1 / 2 : ℝ) * ⟪ε, (scoreCovMatrix p score 0)⁻¹.toEuclideanLin ε⟫_ℝ) =o[𝓝 0]
      fun ε ↦ ‖ε‖ ^ 2 := by
  obtain ⟨U, _, τInv, hU_open, hs₀_U, _, hτ₀_V, hV_left, _, hU_deriv, hU_conj⟩ :=
    exists_localInverse_scoreMean_and_conjugate hmin h0
  have hτInv0 : τInv (scoreMean p score 0) = 0 := (hV_left 0 hτ₀_V).2
  have hτInv_deriv0 : HasFDerivAt τInv
      (scoreCovMatrix p score 0)⁻¹.toEuclideanLin.toContinuousLinearMap
      (scoreMean p score 0) := by
    simpa [hτInv0] using hU_deriv (scoreMean p score 0) hs₀_U
  let Λ : Matrix ι ι ℝ := (scoreCovMatrix p score 0)⁻¹
  have hΛ_herm : Λ.IsHermitian :=
    ((posDef_scoreCovMatrix_iff_isMinimalScore h0).2 hmin).inv.isHermitian
  refine isLittleO_sq_of_hasFDerivAt_isLittleO_norm
    (φ' := fun ε ↦ innerSL ℝ (τInv (scoreMean p score 0 + ε) - Λ.toEuclideanLin ε)) ?_ ?_ ?_
  · have _ : IsProbabilityMeasure (scoreTiltedMeasure p score 0) :=
      isProbabilityMeasure_scoreTiltedMeasure zero_mem_tiltedIntegrableExpSet
    have hint0 : Integrable score p := by
      simpa [scoreTiltedMeasure_zero] using (memLp_score_scoreTiltedMeasure h0 1).integrable le_rfl
    simp [scoreCumulantConjugate_scoreMean_zero hint0]
  · have hshift_cont : Continuous (fun ε : EuclideanSpace ℝ ι ↦ scoreMean p score 0 + ε) :=
      continuous_const.add continuous_id
    filter_upwards [hshift_cont.continuousAt.preimage_mem_nhds
      (by simpa using hU_open.mem_nhds hs₀_U)] with ε hεU
    have hshift : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ scoreMean p score 0 + x)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) ε := by
      simpa using (hasFDerivAt_id ε).const_add (scoreMean p score 0)
    have hd1 : HasFDerivAt (fun x ↦ scoreCumulantConjugate p score (scoreMean p score 0 + x))
        (innerSL ℝ (τInv (scoreMean p score 0 + ε))) ε := by
      simpa [Function.comp_def] using HasFDerivAt.comp ε (hU_conj _ hεU) hshift
    convert hd1.sub (hasFDerivAt_half_quad hΛ_herm ε) using 1
    ext v; simp [innerSL_apply_apply]
  · exact (Asymptotics.isBigO_of_le (𝓝 0) (fun ε ↦
        norm_innerSL_le_self (τInv (scoreMean p score 0 + ε) - Λ.toEuclideanLin ε))).trans_isLittleO
      (localInverse_scoreMean_taylor_one hτInv0 hτInv_deriv0)

/-- Second-order Taylor expansion of $\kappa(E_{f_\tau}[s(y)])$ in the natural parameter $\tau$
around $\tau = 0$ (`ET.tex` §3.6, eq. 361 with exact factor $1/2$):
$\kappa(s(\tau)) - \frac{1}{2} \langle \tau, V \tau \rangle = o(\|\tau\|^2)$. -/
theorem scoreCumulantConjugate_scoreMean_taylor_two {p : Measure Ω} [IsProbabilityMeasure p]
    [DecidableEq ι] {score : Ω → EuclideanSpace ℝ ι}
    (h0 : (0 : EuclideanSpace ℝ ι) ∈ interior (tiltedIntegrableExpSet p score)) :
    (fun τ ↦ scoreCumulantConjugate p score (scoreMean p score τ) -
      (1 / 2 : ℝ) * ⟪τ, (scoreCovMatrix p score 0).toEuclideanLin τ⟫_ℝ) =o[𝓝 0]
      fun τ ↦ ‖τ‖ ^ 2 := by
  let V : Matrix ι ι ℝ := scoreCovMatrix p score 0
  let ψ : EuclideanSpace ℝ ι → ℝ := fun τ ↦
    ⟪τ, scoreMean p score τ⟫_ℝ - scoreCumulant p score τ -
      (1 / 2 : ℝ) * ⟪τ, V.toEuclideanLin τ⟫_ℝ
  have hev_eq : ψ =ᶠ[𝓝 0] fun τ ↦ scoreCumulantConjugate p score (scoreMean p score τ) -
      (1 / 2 : ℝ) * ⟪τ, V.toEuclideanLin τ⟫_ℝ := by
    filter_upwards [isOpen_interior.mem_nhds h0] with τ hτ
    simp only [ψ, scoreCumulantConjugate_scoreMean_eq_of_mem_interior hτ]
  refine Asymptotics.IsLittleO.congr' ?_ hev_eq EventuallyEq.rfl
  let toCLM : Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  have hcont_V : ContinuousAt
      (fun τ ↦ (scoreCovMatrix p score τ - V).toEuclideanLin.toContinuousLinearMap) 0 :=
    toCLM.continuous_of_finiteDimensional.continuousAt.comp
      ((continuousOn_scoreCovMatrix.continuousAt (isOpen_interior.mem_nhds h0)).sub
        continuousAt_const)
  refine isLittleO_sq_of_hasFDerivAt_isLittleO_norm
    (φ' := fun τ ↦ innerSL ℝ ((scoreCovMatrix p score τ - V).toEuclideanLin τ)) (by simp [ψ]) ?_ ?_
  · filter_upwards [isOpen_interior.mem_nhds h0] with τ hτ
    have hd_inner : HasFDerivAt (fun x ↦ ⟪x, scoreMean p score x⟫_ℝ)
        ((fderivInnerCLM ℝ (τ, scoreMean p score τ)).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod
            (scoreCovMatrix p score τ).toEuclideanLin.toContinuousLinearMap)) τ :=
      HasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_id τ) (hasFDerivAt_scoreMean hτ)
    have hV_herm : V.IsHermitian := TauCeti.isHermitian_covMatrix _
    convert (hd_inner.sub (hasFDerivAt_scoreCumulant hτ)).sub
      (hasFDerivAt_half_quad hV_herm τ) using 1
    ext v
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply,
      LinearMap.coe_toContinuousLinearMap']
    have hsymm : ⟪τ, (scoreCovMatrix p score τ).toEuclideanLin v⟫_ℝ =
        ⟪(scoreCovMatrix p score τ).toEuclideanLin τ, v⟫_ℝ :=
      inner_toEuclideanLin_symm (TauCeti.isHermitian_covMatrix _) τ v
    rw [real_inner_comm v (scoreMean p score τ), add_sub_cancel_right, hsymm,
      map_sub, LinearMap.sub_apply, inner_sub_left]
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hlim := hcont_V.tendsto
    have hV0 : (scoreCovMatrix p score 0 - V).toEuclideanLin.toContinuousLinearMap = 0 := by
      simp [V]
    rw [hV0] at hlim
    filter_upwards [Metric.tendsto_nhds.mp hlim c hc] with τ hτ
    rw [dist_zero_right] at hτ
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_innerSL_le_self _).trans
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hτ.le (norm_nonneg _)))

end SmallPerturbations

section RelaxedEntropicTilting

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

/-- Effective domain of `scoreCumulantConjugate p score`: the set of target score vectors $s$
where $\sup_{\tau \in \mathrm{dom}(c)} (\langle \tau, s \rangle - c(\tau)) < \infty$. -/
def scoreCumulantConjugateDomain (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι) :
    Set (EuclideanSpace ℝ ι) :=
  {s : EuclideanSpace ℝ ι | BddAbove
    {r : ℝ | ∃ τ ∈ tiltedIntegrableExpSet p score, r = ⟪τ, s⟫_ℝ - scoreCumulant p score τ}}

/-- Definitional characterization of `scoreCumulantConjugateDomain`. -/
theorem mem_scoreCumulantConjugateDomain_iff (p : Measure Ω)
    (score : Ω → EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι) :
    s ∈ scoreCumulantConjugateDomain p score ↔
      BddAbove {r : ℝ | ∃ τ ∈ tiltedIntegrableExpSet p score,
        r = ⟪τ, s⟫_ℝ - scoreCumulant p score τ} :=
  Iff.rfl

private lemma scoreMean_zero_mem_scoreCumulantConjugateDomain {p : Measure Ω}
    [IsProbabilityMeasure p] {score : Ω → EuclideanSpace ℝ ι} (hint : Integrable score p) :
    scoreMean p score 0 ∈ scoreCumulantConjugateDomain p score := by
  have _ : IsProbabilityMeasure (scoreTiltedMeasure p score 0) :=
    isProbabilityMeasure_scoreTiltedMeasure zero_mem_tiltedIntegrableExpSet
  have hint0 : Integrable score (scoreTiltedMeasure p score 0) := by rwa [scoreTiltedMeasure_zero]
  refine ⟨0, ?_⟩
  rintro r ⟨τ, hτ, rfl⟩
  simpa using inner_sub_scoreCumulant_le_at_scoreMean zero_mem_tiltedIntegrableExpSet hint0 hτ

/-- Ray monotonicity of `scoreCumulantConjugate` along rays emanating from the baseline expected
score $s_0 = E_p[s(y)]$ within the effective domain (`ET.tex` §1.7). -/
theorem scoreCumulantConjugate_ray_mono {p : Measure Ω} [IsProbabilityMeasure p]
    {score : Ω → EuclideanSpace ℝ ι} (hint : Integrable score p)
    {s : EuclideanSpace ℝ ι} :
    MonotoneOn
      (fun t : ℝ ↦ scoreCumulantConjugate p score
        (scoreMean p score 0 + t • (s - scoreMean p score 0)))
      (Set.Ici (0 : ℝ) ∩ {t : ℝ | scoreMean p score 0 + t • (s - scoreMean p score 0) ∈
        scoreCumulantConjugateDomain p score}) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  set s₀ := scoreMean p score 0
  have hs₀_dom := scoreMean_zero_mem_scoreCumulantConjugateDomain hint
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t₂ from ht₂.1) with rfl | ht₂_pos
  · rw [le_antisymm hle ht₁.1]
  · set a : ℝ := t₁ / t₂
    have ha0 : 0 ≤ a := div_nonneg ht₁.1 ht₂_pos.le
    have ha1 : a ≤ 1 := (div_le_one ht₂_pos).mpr hle
    have hcomb : s₀ + t₁ • (s - s₀) = (1 - a) • s₀ + a • (s₀ + t₂ • (s - s₀)) := by
      have ha_mul : a * t₂ = t₁ := div_mul_cancel₀ t₁ ht₂_pos.ne'
      calc s₀ + t₁ • (s - s₀) = s₀ + (a * t₂) • (s - s₀) := by rw [ha_mul]
        _ = (1 - a) • s₀ + a • (s₀ + t₂ • (s - s₀)) := by module
    rw [hcomb]
    have hconv := (convexOn_scoreCumulantConjugate score).2 hs₀_dom ht₂.2
      (sub_nonneg.mpr ha1) ha0 (sub_add_cancel 1 a)
    simp only [smul_eq_mul, s₀, scoreCumulantConjugate_scoreMean_zero hint, mul_zero,
      zero_add] at hconv
    exact hconv.trans (mul_le_of_le_one_left
      (scoreCumulantConjugate_nonneg score (scoreMean p score 0 + t₂ • (s - scoreMean p score 0)))
      ha1)

/-- Ray monotonicity on the unit segment $[0, 1]$ for every $s$ in
`scoreCumulantConjugateDomain p score` (`ET.tex` §1.7). -/
theorem scoreCumulantConjugate_ray_mono_Icc {p : Measure Ω} [IsProbabilityMeasure p]
    {score : Ω → EuclideanSpace ℝ ι} (hint : Integrable score p)
    {s : EuclideanSpace ℝ ι} (hs : s ∈ scoreCumulantConjugateDomain p score) :
    MonotoneOn
      (fun t : ℝ ↦ scoreCumulantConjugate p score
        (scoreMean p score 0 + t • (s - scoreMean p score 0)))
      (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have hs₀_dom := scoreMean_zero_mem_scoreCumulantConjugateDomain hint
  refine scoreCumulantConjugate_ray_mono hint ⟨ht₁.1, ?_⟩ ⟨ht₂.1, ?_⟩ hle
  · change scoreMean p score 0 + t₁ • (s - scoreMean p score 0) ∈
      scoreCumulantConjugateDomain p score
    have hcomb : scoreMean p score 0 + t₁ • (s - scoreMean p score 0) =
        (1 - t₁) • scoreMean p score 0 + t₁ • s := by module
    rw [hcomb]
    exact (convexOn_scoreCumulantConjugate score).1 hs₀_dom hs
      (sub_nonneg.mpr ht₁.2) ht₁.1 (sub_add_cancel 1 t₁)
  · change scoreMean p score 0 + t₂ • (s - scoreMean p score 0) ∈
      scoreCumulantConjugateDomain p score
    have hcomb : scoreMean p score 0 + t₂ • (s - scoreMean p score 0) =
        (1 - t₂) • scoreMean p score 0 + t₂ • s := by module
    rw [hcomb]
    exact (convexOn_scoreCumulantConjugate score).1 hs₀_dom hs
      (sub_nonneg.mpr ht₂.2) ht₂.1 (sub_add_cancel 1 t₂)

/-- Strict ray monotonicity for $t \ge 1$ when $0 < \kappa(s)$ (`ET.tex` §1.7). -/
theorem scoreCumulantConjugate_ray_strictMono {p : Measure Ω} [IsProbabilityMeasure p]
    {score : Ω → EuclideanSpace ℝ ι} (hint : Integrable score p)
    {s : EuclideanSpace ℝ ι} (hs_pos : 0 < scoreCumulantConjugate p score s) :
    StrictMonoOn
      (fun t : ℝ ↦ scoreCumulantConjugate p score
        (scoreMean p score 0 + t • (s - scoreMean p score 0)))
      (Set.Ici (1 : ℝ) ∩ {t : ℝ | scoreMean p score 0 + t • (s - scoreMean p score 0) ∈
        scoreCumulantConjugateDomain p score}) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  set s₀ := scoreMean p score 0
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le zero_lt_one (le_trans ht₁.1 hlt.le)
  have hs₀_dom := scoreMean_zero_mem_scoreCumulantConjugateDomain hint
  have hφt₂_pos : 0 < scoreCumulantConjugate p score (s₀ + t₂ • (s - s₀)) := by
    have h1 : s = (1 - 1 / t₂) • s₀ + (1 / t₂) • (s₀ + t₂ • (s - s₀)) := by
      have hm : (1 / t₂) * t₂ = 1 := one_div_mul_cancel ht₂_pos.ne'
      calc s = s₀ + (1 : ℝ) • (s - s₀) := by module
        _ = s₀ + ((1 / t₂) * t₂) • (s - s₀) := by rw [hm]
        _ = (1 - 1 / t₂) • s₀ + (1 / t₂) • (s₀ + t₂ • (s - s₀)) := by module
    have hinv_le : 1 / t₂ ≤ 1 := by
      rw [one_div]; exact inv_le_one_of_one_le₀ (le_trans ht₁.1 hlt.le)
    have hle1 : scoreCumulantConjugate p score s ≤
        (1 / t₂) * scoreCumulantConjugate p score (s₀ + t₂ • (s - s₀)) := by
      have hconv := (convexOn_scoreCumulantConjugate score).2 hs₀_dom ht₂.2
        (sub_nonneg.mpr hinv_le) (one_div_nonneg.mpr ht₂_pos.le) (sub_add_cancel 1 (1 / t₂))
      rw [← h1] at hconv
      simpa [s₀, scoreCumulantConjugate_scoreMean_zero hint] using hconv
    by_contra hle0
    push Not at hle0
    have : (1 / t₂) * scoreCumulantConjugate p score (s₀ + t₂ • (s - s₀)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr ht₂_pos.le) hle0
    linarith
  set a : ℝ := t₁ / t₂
  have ha0 : 0 ≤ a := div_nonneg (le_trans zero_le_one ht₁.1) ht₂_pos.le
  have ha1 : a < 1 := (div_lt_one ht₂_pos).mpr hlt
  have hcomb : s₀ + t₁ • (s - s₀) = (1 - a) • s₀ + a • (s₀ + t₂ • (s - s₀)) := by
    have ha_mul : a * t₂ = t₁ := div_mul_cancel₀ t₁ ht₂_pos.ne'
    calc s₀ + t₁ • (s - s₀) = s₀ + (a * t₂) • (s - s₀) := by rw [ha_mul]
      _ = (1 - a) • s₀ + a • (s₀ + t₂ • (s - s₀)) := by module
  rw [hcomb]
  have hconv := (convexOn_scoreCumulantConjugate score).2 hs₀_dom ht₂.2
    (sub_nonneg.mpr ha1.le) ha0 (sub_add_cancel 1 a)
  simp only [smul_eq_mul, s₀, scoreCumulantConjugate_scoreMean_zero hint, mul_zero,
    zero_add] at hconv
  exact lt_of_le_of_lt hconv (mul_lt_of_lt_one_left hφt₂_pos ha1)

/-- Global Relaxed Entropic Tilting (RET) optimality for nonnegative tilting parameters
(`ET.tex` §1.7): when $\tau_j \ge 0$ for all $j$, the tilted distribution $f_\tau$ minimizes
$\mathrm{KL}_{p \mid g}$ over all probability measures $g$ satisfying the inequality moment
constraints $E_g[s_j(y)] \ge E_{f_\tau}[s_j(y)]$ for all $j$. -/
theorem ret_klDiv_scoreTiltedMeasure_le {p g : Measure Ω}
    [IsProbabilityMeasure p] [IsProbabilityMeasure g]
    {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}
    (hτ : τ ∈ tiltedIntegrableExpSet p score)
    (hτ_nonneg : ∀ j : ι, 0 ≤ τ j)
    (hint_f : Integrable score (scoreTiltedMeasure p score τ))
    (hint_g : Integrable score g)
    (hmoment : ∀ j : ι, scoreMean p score τ j ≤ (∫ y, score y ∂g) j) :
    klDiv (scoreTiltedMeasure p score τ) p ≤ klDiv g p := by
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    ((innerSL ℝ τ).integrable_comp hint_g)
    ((mem_tiltedIntegrableExpSet_iff p score τ).1 hτ)
  simp only [innerSL_apply_apply] at hdv
  have hcomm : ∫ y, ⟪τ, score y⟫_ℝ ∂g = ⟪τ, ∫ y, score y ∂g⟫_ℝ := by
    simpa using (innerSL ℝ τ).integral_comp_comm hint_g
  have hinner_le : ⟪τ, scoreMean p score τ⟫_ℝ ≤ ⟪τ, ∫ y, score y ∂g⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_comm (scoreMean p score τ j), mul_comm ((∫ y, score y ∂g) j)]
    exact mul_le_mul_of_nonneg_left (hmoment j) (hτ_nonneg j)
  rw [klDiv_scoreTiltedMeasure hτ hint_f]
  refine le_trans ?_ hdv
  rw [hcomm, ← scoreCumulant_def]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_right hinner_le _)

/-- Strict RET dominance (`ET.tex` §1.7): when $\tau \ge 0$ coordinatewise and $\tau \ne 0$,
any target $s_1$ in the effective domain strictly dominating $E_{f_\tau}[s(y)]$ in every
coordinate satisfies $\kappa(E_{f_\tau}[s(y)]) < \kappa(s_1)$. -/
theorem ret_scoreCumulantConjugate_lt {p : Measure Ω} [IsProbabilityMeasure p]
    {score : Ω → EuclideanSpace ℝ ι}
    {τ : EuclideanSpace ℝ ι}
    (hτ : τ ∈ tiltedIntegrableExpSet p score)
    (hint_f : Integrable score (scoreTiltedMeasure p score τ))
    (hτ_nonneg : ∀ j : ι, 0 ≤ τ j)
    (hτ_ne : τ ≠ 0)
    {s₁ : EuclideanSpace ℝ ι}
    (hs₁_dom : s₁ ∈ scoreCumulantConjugateDomain p score)
    (hgt : ∀ j : ι, scoreMean p score τ j < s₁ j) :
    scoreCumulantConjugate p score (scoreMean p score τ) < scoreCumulantConjugate p score s₁ := by
  rw [scoreCumulantConjugate_scoreMean_eq hτ hint_f]
  have hinner_lt : ⟪τ, scoreMean p score τ⟫_ℝ < ⟪τ, s₁⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, τ j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hτ_ne (by ext j; exact hall j)
    have hj₀_pos : 0 < τ j₀ := lt_of_le_of_ne (hτ_nonneg j₀) (Ne.symm hj₀)
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · rw [mul_comm (scoreMean p score τ j), mul_comm (s₁ j)]
      exact mul_le_mul_of_nonneg_left (hgt j).le (hτ_nonneg j)
    · rw [mul_comm (scoreMean p score τ j₀), mul_comm (s₁ j₀)]
      exact mul_lt_mul_of_pos_left (hgt j₀) hj₀_pos
  have hle_sup : ⟪τ, s₁⟫_ℝ - scoreCumulant p score τ ≤ scoreCumulantConjugate p score s₁ := by
    rw [scoreCumulantConjugate_def]; exact le_csSup hs₁_dom ⟨τ, hτ, rfl⟩
  linarith

/-- One-dimensional unconditional RET optimality (`ET.tex` §1.7): for a scalar score
($\iota = \mathrm{Fin}\,1$), any tilting parameter $\tau$ raising the expected score above the
baseline ($E_p[s_0(y)] < E_{f_\tau}[s_0(y)]$) automatically satisfies $\tau_0 > 0$ and minimizes
$\mathrm{KL}_{p \mid g}$ over all probability measures $g$ with
$E_g[s_0(y)] \ge E_{f_\tau}[s_0(y)]$. -/
theorem ret_klDiv_scoreTiltedMeasure_le_oneDim {p g : Measure Ω}
    [IsProbabilityMeasure p] [IsProbabilityMeasure g]
    {score : Ω → EuclideanSpace ℝ (Fin 1)} {τ : EuclideanSpace ℝ (Fin 1)}
    (hτ : τ ∈ tiltedIntegrableExpSet p score)
    (hint_p : Integrable score p)
    (hint_f : Integrable score (scoreTiltedMeasure p score τ))
    (hint_g : Integrable score g)
    (hgt : scoreMean p score 0 0 < scoreMean p score τ 0)
    (hmoment : scoreMean p score τ 0 ≤ (∫ y, score y ∂g) 0) :
    0 < τ 0 ∧ klDiv (scoreTiltedMeasure p score τ) p ≤ klDiv g p := by
  have h1 : 0 ≤ ⟪τ, scoreMean p score τ⟫_ℝ - scoreCumulant p score τ := by
    rw [← scoreCumulantConjugate_scoreMean_eq hτ hint_f]
    exact scoreCumulantConjugate_nonneg score _
  have h2 : ⟪τ, scoreMean p score 0⟫_ℝ - scoreCumulant p score τ ≤ 0 := by
    have _ : IsProbabilityMeasure (scoreTiltedMeasure p score 0) :=
      isProbabilityMeasure_scoreTiltedMeasure zero_mem_tiltedIntegrableExpSet
    have hint0 : Integrable score (scoreTiltedMeasure p score 0) := by rwa [scoreTiltedMeasure_zero]
    simpa using inner_sub_scoreCumulant_le_at_scoreMean zero_mem_tiltedIntegrableExpSet hint0 hτ
  have hinner_nonneg : 0 ≤ ⟪τ, scoreMean p score τ - scoreMean p score 0⟫_ℝ := by
    rw [inner_sub_right]; linarith
  have hprod_nonneg : 0 ≤ τ 0 * (scoreMean p score τ 0 - scoreMean p score 0 0) := by
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hinner_nonneg
  have hτ0_pos : 0 < τ 0 := by
    by_contra hle0
    push Not at hle0
    have hdiff_pos : 0 < scoreMean p score τ 0 - scoreMean p score 0 0 := sub_pos.mpr hgt
    have hprod_nonpos : τ 0 * (scoreMean p score τ 0 - scoreMean p score 0 0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle0 hdiff_pos.le
    have hτ0_eq : τ 0 = 0 := (mul_eq_zero.mp (le_antisymm hprod_nonpos hprod_nonneg)).resolve_right
      hdiff_pos.ne'
    have hτ_eq0 : τ = 0 := by
      ext j; rw [Fin.fin_one_eq_zero j, hτ0_eq]; rfl
    rw [hτ_eq0] at hgt
    exact lt_irrefl _ hgt
  refine ⟨hτ0_pos, ret_klDiv_scoreTiltedMeasure_le hτ ?_ hint_f hint_g ?_⟩
  · intro j; rw [Fin.fin_one_eq_zero j]; exact hτ0_pos.le
  · intro j; rw [Fin.fin_one_eq_zero j]; exact hmoment

end RelaxedEntropicTilting

end Papers.arxiv_2207_10013
