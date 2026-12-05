module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Akhavan, Evgenii Chzhen, Massimiliano
   Pontil, Alexandre B. Tsybakov, "A gradient estimator via L1-randomization for online
   zero-order optimization with two point feedback", arXiv:2205.13910,
   https://arxiv.org/abs/2205.13910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2205_13910.Defs
public import Papers.arxiv_2205_13910.DualAveraging
public import Papers.arxiv_2205_13910.L1Geometry
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2205_13910.CausalRegret
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Independence.InfinitePi

/-!
# Adaptive Regret Bounds for $\ell_1$-Randomized Online Dual Averaging

Formalization of the adaptive meta-regret inequality (`eq:meta_ad`), Theorem 3 (`no-noise-ad`),
Theorem 4 (`noisy-reg-ad`), and the Section 7 (`sec:exps`) simplex benchmark and joint
intended-domain non-vacuity witness of `arXiv:2205.13910`.

## Main declarations

- `da_adaptive_expected_regret_le_canceling_paper`, `da_adaptive_expected_regret_le_canceling`,
  `da_adaptive_expected_regret_le_noisy_paper`, `da_adaptive_expected_regret_le_noisy`:
  common adaptive meta-regret inequality (`eq:meta_ad`).
- `thm_no_noise_ad`: Theorem 3 (`no-noise-ad`).
- `noisyAdH`, `noisyAdH_def`, `thm_noisy_reg_ad`: Theorem 4 (`noisy-reg-ad`).
- `numericalIllustrationCenter`, `numericalIllustrationLoss`,
  `convexOn_numericalIllustrationLoss`, `isLpLipschitz_numericalIllustrationLoss`,
  `secExps_simplex_nonvacuity`: Section 7 (`sec:exps`) simplex objective and joint intended-domain
  non-vacuity witness for Theorems 3 and 4.

## Source correspondence

- `neurips_submission.tex` (`arXiv:2205.13910`):
  Section 5 (Theorems `\ref{no-noise-ad}`, `\ref{noisy-reg-ad}`),
  Section 7, Appendix C (, `\eqref{eq:meta_ad}`).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Topology Pointwise

namespace Papers.arxiv_2205_13910

public section

variable {d : ℕ}

/-! ### Common Adaptive Meta-Regret Inequality (`eq:meta_ad`) -/

private theorem integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hS_nn : ∀ ω, 0 ≤ S ω) (hS_int : Integrable S P) :
    Integrable (fun ω ↦ Real.sqrt (S ω)) P ∧
      ∫ ω, Real.sqrt (S ω) ∂P ≤ Real.sqrt (∫ ω, S ω ∂P) := by
  have hsqrt_aesm : AEStronglyMeasurable (fun ω ↦ Real.sqrt (S ω)) P :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hS_int.aestronglyMeasurable
  have hsq_eq : (fun ω ↦ Real.sqrt (S ω) ^ 2) = S :=
    funext fun ω ↦ Real.sq_sqrt (hS_nn ω)
  have hsqrt_mem : MemLp (fun ω ↦ Real.sqrt (S ω)) 2 P := by
    rw [memLp_two_iff_integrable_sq hsqrt_aesm, hsq_eq]
    exact hS_int
  refine ⟨hsqrt_mem.integrable one_le_two, ?_⟩
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_const (1 : ℝ)) hsqrt_mem
  have h1 : ∫ _ : Ω, (1 : ℝ) ^ 2 ∂P = 1 := by simp
  simp only [one_mul, h1, hsq_eq] at hcs
  have hint_nn : 0 ≤ ∫ ω, Real.sqrt (S ω) ∂P := integral_nonneg fun ω ↦ Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hint_nn]
  exact Real.sqrt_le_sqrt hcs

private theorem da_adaptive_expected_regret_core {pStar q : ℝ≥0∞}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R L C : ℝ} (hC : 0 ≤ C) (hR0 : 0 < R)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (h : ℕ → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ' ξ'' : ℕ → Ω → ℝ}
    (T : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hda : ∀ ω, ∑ t ∈ Finset.range T,
        ⟪daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t,
          daIter Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t - x⟫ ≤
      C * R * Real.sqrt (∑ t ∈ Finset.range T,
        Convex.lpNorm pStar (daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
          (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2))
    (hinner_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
      ⟪daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
          (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t,
        daIter Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
          (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t - x⟫) P)
    (hsmooth : ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      ∫ ω, (∑ t ∈ Finset.range T,
          ⟪daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
              (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t,
            daIter Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
              (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t - x⟫) ∂P +
        L * bSeq q d * ∑ t ∈ Finset.range T, h t)
    (hnorm_int : ∀ t, Integrable (fun ω ↦ Convex.lpNorm pStar
      (daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
        (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2) P) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      C * R * Real.sqrt (∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar
          (daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P) +
        L * bSeq q d * ∑ t ∈ Finset.range T, h t := by
  let S : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range T,
    Convex.lpNorm pStar (daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
      (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_int : Integrable S P := integrable_finsetSum _ fun t _ ↦ hnorm_int t
  obtain ⟨hsqrt_int, hsqrt_le⟩ := integral_sqrt_le_sqrt_integral hS_nn hS_int
  have hmono := integral_mono hinner_int (hsqrt_int.const_mul (C * R)) hda
  rw [integral_const_mul] at hmono
  have hS_sum : ∫ ω, S ω ∂P = ∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar
      (daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
        (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P :=
    integral_finsetSum _ fun t _ ↦ hnorm_int t
  rw [hS_sum] at hsqrt_le
  have hCR_nn : 0 ≤ C * R := mul_nonneg hC hR0.le
  linarith [mul_le_mul_of_nonneg_left hsqrt_le hCR_nn]

/-- Common adaptive meta-regret inequality (`eq:meta_ad`) under canceling noise with the paper's
explicit constant `2√2.75 + 3.5√8`. -/
theorem da_adaptive_expected_regret_le_canceling_paper (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 < R)
    {L : ℝ} (hL : 0 ≤ L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    (h : ℕ → ℝ) (hh : ∀ t, 0 < h t)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ_eq : ∀ t, ξ' t =ᵐ[P] ξ'' t)
    (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      (2 * Real.sqrt (11 / 4) + (7 / 2) * Real.sqrt 8) * R *
          Real.sqrt (∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar
            (daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
              (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P) +
        L * bSeq q d * ∑ t ∈ Finset.range T, h t := by
  have hs := da_expected_regret_smoothing_le_canceling hd hΘ_cp hΘ_conv hV_lsc hV hL hf_conv hf_lip
    (adaptiveStepRule pStar R) (measurable_adaptiveStepRule pStar R) h hh hζ_meas hζ_law hζ_indep
    hξ_eq T hx
  exact da_adaptive_expected_regret_core (C := 2 * Real.sqrt (11 / 4) + (7 / 2) * Real.sqrt 8)
    (by positivity) hR0 h T (fun ω ↦ da_adaptive_regret_le_paper hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV hR
      hR0 f h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) T hx)
    hs.2.1 hs.2.2 fun t ↦ (expected_daGrad_lpNorm_sq_le_canceling hd hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV
      hL hf_lip (adaptiveStepRule pStar R) (measurable_adaptiveStepRule pStar R) h hh hζ_meas
      hζ_law hζ_indep hξ_eq t).1

/-- Sharper adaptive meta-regret inequality (`eq:meta_ad`) under canceling noise with constant
`8.3`. -/
theorem da_adaptive_expected_regret_le_canceling (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 < R)
    {L : ℝ} (hL : 0 ≤ L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    (h : ℕ → ℝ) (hh : ∀ t, 0 < h t)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ_eq : ∀ t, ξ' t =ᵐ[P] ξ'' t)
    (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      8.3 * R * Real.sqrt (∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar
            (daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
              (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P) +
        L * bSeq q d * ∑ t ∈ Finset.range T, h t := by
  have hs := da_expected_regret_smoothing_le_canceling hd hΘ_cp hΘ_conv hV_lsc hV hL hf_conv hf_lip
    (adaptiveStepRule pStar R) (measurable_adaptiveStepRule pStar R) h hh hζ_meas hζ_law hζ_indep
    hξ_eq T hx
  exact da_adaptive_expected_regret_core (C := 8.3) (by norm_num) hR0 h T
    (fun ω ↦ da_adaptive_regret_le hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV hR hR0 f h
      (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) T hx)
    hs.2.1 hs.2.2 fun t ↦ (expected_daGrad_lpNorm_sq_le_canceling hd hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV
      hL hf_lip (adaptiveStepRule pStar R) (measurable_adaptiveStepRule pStar R) h hh hζ_meas
      hζ_law hζ_indep hξ_eq t).1

/-- Common adaptive meta-regret inequality (`eq:meta_ad`) under adversarial noise with the paper's
explicit constant `2√2.75 + 3.5√8`. -/
theorem da_adaptive_expected_regret_le_noisy_paper (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 < R)
    {L : ℝ} (hL : 0 ≤ L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    (h : ℕ → ℝ) (hh : ∀ t, 0 < h t)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ''_meas : ∀ t, Measurable (ξ'' t))
    (hξ'_mem : ∀ t, MemLp (ξ' t) 2 P) (hξ''_mem : ∀ t, MemLp (ξ'' t) 2 P)
    (hnoise_indep : IndepFun (fun ω (t : ℕ) ↦ ζ t ω)
      (fun ω (t : ℕ) ↦ (ξ' t ω, ξ'' t ω)) P)
    (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      (2 * Real.sqrt (11 / 4) + (7 / 2) * Real.sqrt 8) * R *
          Real.sqrt (∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar
            (daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
              (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P) +
        L * bSeq q d * ∑ t ∈ Finset.range T, h t := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hs := da_expected_regret_smoothing_le_noisy hd hΘ_cp hΘ_conv hV_lsc hV hL hf_conv hf_lip
    (adaptiveStepRule pStar R) (measurable_adaptiveStepRule pStar R) h hh hζ_meas hζ_law hζ_indep
    hξ'_meas hξ''_meas hξ'_mem hξ''_mem hnoise_indep T hx
  exact da_adaptive_expected_regret_core (C := 2 * Real.sqrt (11 / 4) + (7 / 2) * Real.sqrt 8)
    (by positivity) hR0 h T (fun ω ↦ da_adaptive_regret_le_paper hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV hR
      hR0 f h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) T hx)
    hs.2.1 hs.2.2 fun t ↦ integrable_daGrad_lpNorm_sq_noisy hd_pos hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV hL
      hf_lip (adaptiveStepRule pStar R) (measurable_adaptiveStepRule pStar R) h hh hζ_meas hζ_law
      hξ'_meas hξ''_meas hξ'_mem hξ''_mem t

/-- Sharper adaptive meta-regret inequality (`eq:meta_ad`) under adversarial noise with constant
`8.3`. -/
theorem da_adaptive_expected_regret_le_noisy (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 < R)
    {L : ℝ} (hL : 0 ≤ L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    (h : ℕ → ℝ) (hh : ∀ t, 0 < h t)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ''_meas : ∀ t, Measurable (ξ'' t))
    (hξ'_mem : ∀ t, MemLp (ξ' t) 2 P) (hξ''_mem : ∀ t, MemLp (ξ'' t) 2 P)
    (hnoise_indep : IndepFun (fun ω (t : ℕ) ↦ ζ t ω)
      (fun ω (t : ℕ) ↦ (ξ' t ω, ξ'' t ω)) P)
    (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      8.3 * R * Real.sqrt (∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar
            (daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
              (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P) +
        L * bSeq q d * ∑ t ∈ Finset.range T, h t := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hs := da_expected_regret_smoothing_le_noisy hd hΘ_cp hΘ_conv hV_lsc hV hL hf_conv hf_lip
    (adaptiveStepRule pStar R) (measurable_adaptiveStepRule pStar R) h hh hζ_meas hζ_law hζ_indep
    hξ'_meas hξ''_meas hξ'_mem hξ''_mem hnoise_indep T hx
  exact da_adaptive_expected_regret_core (C := 8.3) (by norm_num) hR0 h T
    (fun ω ↦ da_adaptive_regret_le hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV hR hR0 f h
      (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) T hx)
    hs.2.1 hs.2.2 fun t ↦ integrable_daGrad_lpNorm_sq_noisy hd_pos hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV hL
      hf_lip (adaptiveStepRule pStar R) (measurable_adaptiveStepRule pStar R) h hh hζ_meas hζ_law
      hξ'_meas hξ''_meas hξ'_mem hξ''_mem t

/-! ### Discrete Sum Bounds for Theorems 3 and 4 -/

private theorem sum_inv_sqrt_succ_le (T : ℕ) :
    ∑ t ∈ Finset.range T, (Real.sqrt ((t : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt T := by
  have hterm : ∀ t : ℕ, (Real.sqrt ((t : ℝ) + 1))⁻¹ ≤
      2 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt (t : ℝ)) := fun t ↦ by
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
    have hs1 : 0 < Real.sqrt ((t : ℝ) + 1) := Real.sqrt_pos.mpr ht1
    have hprod_sq : (2 * Real.sqrt t * Real.sqrt ((t : ℝ) + 1)) ^ 2 ≤ (2 * (t : ℝ) + 1) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ht0, Real.sq_sqrt ht1.le]
      nlinarith
    have hprod_le : 2 * Real.sqrt t * Real.sqrt ((t : ℝ) + 1) ≤ 2 * (t : ℝ) + 1 := by
      have h1 : 0 ≤ 2 * Real.sqrt t * Real.sqrt ((t : ℝ) + 1) := by positivity
      have h2 : 0 ≤ 2 * (t : ℝ) + 1 := by linarith
      exact (pow_le_pow_iff_left₀ h1 h2 (by decide : 2 ≠ 0)).mp hprod_sq
    rw [Nat.cast_add, Nat.cast_one, inv_eq_one_div, div_le_iff₀ hs1]
    have hsq1 : Real.sqrt ((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1) = (t : ℝ) + 1 :=
      Real.mul_self_sqrt ht1.le
    nlinarith
  calc ∑ t ∈ Finset.range T, (Real.sqrt ((t : ℝ) + 1))⁻¹
      ≤ ∑ t ∈ Finset.range T, 2 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt (t : ℝ)) :=
        Finset.sum_le_sum fun t _ ↦ hterm t
    _ = 2 * ∑ t ∈ Finset.range T, (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt (t : ℝ)) := by
        rw [Finset.mul_sum]
    _ = 2 * (Real.sqrt T - Real.sqrt 0) := by
        rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.sqrt (k : ℝ)) T]; simp
    _ = 2 * Real.sqrt T := by simp

private theorem sum_succ_rpow_half_le (T : ℕ) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (T : ℝ) ^ (3 / 2 : ℝ) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    have hterm : ∀ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (T : ℝ) ^ (1 / 2 : ℝ) :=
      fun t ht ↦ Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Finset.mem_range.mp ht) (by norm_num)
    calc ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (1 / 2 : ℝ)
        ≤ ∑ _t ∈ Finset.range T, (T : ℝ) ^ (1 / 2 : ℝ) := Finset.sum_le_sum hterm
      _ = (T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) := by
          simp [Real.rpow_one]
      _ = (T : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add hT_pos]; norm_num

private theorem sum_succ_rpow_neg_quarter_le (T : ℕ) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (-(1 / 4 : ℝ)) ≤
      (4 / 3 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) := by
  have hterm : ∀ t : ℕ, ((t : ℝ) + 1) ^ (-(1 / 4 : ℝ)) ≤
      (4 / 3 : ℝ) * (((t + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) - (t : ℝ) ^ (3 / 4 : ℝ)) := fun t ↦ by
    have hx0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hx1 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
    let a : ℝ := ((t : ℝ) + 1) ^ (1 / 4 : ℝ)
    let b : ℝ := (t : ℝ) ^ (1 / 4 : ℝ)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hx1 _
    have hb_nn : 0 ≤ b := Real.rpow_nonneg hx0 _
    have ha4 : a ^ 4 = (t : ℝ) + 1 := by
      dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx1.le]
      norm_num
    have hb4 : b ^ 4 = (t : ℝ) := by
      dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
      norm_num
    have ha3 : ((t + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = a ^ 3 := by
      dsimp [a]; rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_natCast, ← Real.rpow_mul hx1.le]
      norm_num
    have hb3 : (t : ℝ) ^ (3 / 4 : ℝ) = b ^ 3 := by
      dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
    have hneg : ((t : ℝ) + 1) ^ (-(1 / 4 : ℝ)) = a⁻¹ := by
      dsimp [a]; rw [Real.rpow_neg hx1.le]
    have hpow4 : (4 * a * b ^ 3) ^ 4 ≤ (4 * (t : ℝ) + 1) ^ 4 := by
      have h1 : (4 * a * b ^ 3) ^ 4 = 256 * ((t : ℝ) + 1) * (t : ℝ) ^ 3 := by
        calc (4 * a * b ^ 3) ^ 4 = 256 * a ^ 4 * (b ^ 4) ^ 3 := by ring
          _ = 256 * ((t : ℝ) + 1) * (t : ℝ) ^ 3 := by rw [ha4, hb4]
      have h2 : (4 * (t : ℝ) + 1) ^ 4 - 256 * ((t : ℝ) + 1) * (t : ℝ) ^ 3 =
          96 * (t : ℝ) ^ 2 + 16 * (t : ℝ) + 1 := by ring
      nlinarith [sq_nonneg (t : ℝ)]
    have h4ab3 : 4 * a * b ^ 3 ≤ 4 * (t : ℝ) + 1 :=
      (pow_le_pow_iff_left₀ (by positivity) (by linarith) (by decide : 4 ≠ 0)).mp hpow4
    rw [hneg, ha3, hb3, inv_eq_one_div, div_le_iff₀ ha_pos]
    have hmid : a * ((4 / 3 : ℝ) * (a ^ 3 - b ^ 3)) = (4 / 3 : ℝ) * (a ^ 4 - a * b ^ 3) := by ring
    linarith [ha4]
  calc ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (-(1 / 4 : ℝ))
      ≤ ∑ t ∈ Finset.range T,
          (4 / 3 : ℝ) * (((t + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) - (t : ℝ) ^ (3 / 4 : ℝ)) :=
        Finset.sum_le_sum fun t _ ↦ hterm t
    _ = (4 / 3 : ℝ) *
          ∑ t ∈ Finset.range T, (((t + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) - (t : ℝ) ^ (3 / 4 : ℝ)) := by
        rw [Finset.mul_sum]
    _ = (4 / 3 : ℝ) * ((T : ℝ) ^ (3 / 4 : ℝ) - (0 : ℝ) ^ (3 / 4 : ℝ)) := by
        rw [Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (3 / 4 : ℝ)) T]; simp
    _ = (4 / 3 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.zero_rpow (by norm_num), sub_zero]

/-! ### Theorem 3: Canceling-Noise Adaptive Regret (`no-noise-ad`) -/

private theorem adaptive_canceling_var_const_le :
    8.3 * (Real.sqrt 12 * (1 + Real.sqrt 2)) + (7 / 100 : ℝ) ≤ 110.6 := by
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs12 : Real.sqrt 12 ≤ 7 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have h12_nn : 0 ≤ Real.sqrt 12 := Real.sqrt_nonneg _
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  nlinarith

/-- Theorem 3 (`no-noise-ad`): adaptive regret bound under canceling noise for any horizon
`T : ℕ`. -/
theorem thm_no_noise_ad (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 < R)
    {L : ℝ} (hL : 0 < L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    (T : ℕ) {h : ℕ → ℝ} (hh_pos : ∀ t, 0 < h t)
    (hh_le : ∀ t, h t ≤ (7 * R / (200 * bSeq q d * Real.sqrt ((t : ℝ) + 1))) *
      (d : ℝ) ^ (1 / 2 + (min q 2)⁻¹.toReal - p⁻¹.toReal))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ_eq : ∀ t, ξ' t =ᵐ[P] ξ'' t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      110.6 * R * L * Real.sqrt ((T : ℝ) *
        (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hb_pos : 0 < bSeq q d := bSeq_pos hd
  let E : ℝ := 1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal
  let S : ℝ := Real.sqrt ((T : ℝ) * (d : ℝ) ^ E)
  have hdE_nn : 0 ≤ (d : ℝ) ^ E := Real.rpow_nonneg hd_pos.le E
  have hdE_half_sq : ((d : ℝ) ^ (1 / 2 + (min q 2)⁻¹.toReal - p⁻¹.toReal)) ^ 2 =
      (d : ℝ) ^ E := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
    congr 1; dsimp [E]; ring
  have hS_eq : Real.sqrt T * (d : ℝ) ^ (1 / 2 + (min q 2)⁻¹.toReal - p⁻¹.toReal) = S := by
    dsimp [S]
    rw [Real.sqrt_mul (Nat.cast_nonneg T), ← hdE_half_sq,
      Real.sqrt_sq (Real.rpow_nonneg hd_pos.le _)]
  have hmeta := da_adaptive_expected_regret_le_canceling hd hpq hΘ_cp hΘ_conv hV_lsc hV hR hR0
    hL.le hf_conv hf_lip h hh_pos hζ_meas hζ_law hζ_indep hξ_eq T hx
  have hsum_var : ∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar (daGrad Θ V f
      (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2
      ∂P ≤ (Real.sqrt 12 * (1 + Real.sqrt 2) * L * S) ^ 2 := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
      (expected_daGrad_lpNorm_sq_le_canceling hd hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV hL.le hf_lip
        (adaptiveStepRule pStar R) (measurable_adaptiveStepRule pStar R) h hh_pos hζ_meas hζ_law
        hζ_indep hξ_eq t).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hsq : (Real.sqrt 12 * (1 + Real.sqrt 2) * L * S) ^ 2 =
        (T : ℝ) * (12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 * (d : ℝ) ^ E) := by
      simp_rw [mul_pow]
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg T) hdE_nn)]
      ring
    rw [hsq]; exact h1
  have hvar_term : 8.3 * R * Real.sqrt (∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar
      (daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
        (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P) ≤
      8.3 * (Real.sqrt 12 * (1 + Real.sqrt 2)) * R * L * S := by
    have hsq_le : Real.sqrt (∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar
        (daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
          (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P) ≤
        Real.sqrt 12 * (1 + Real.sqrt 2) * L * S := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 12 * (1 + Real.sqrt 2) * L * S)]
      exact Real.sqrt_le_sqrt hsum_var
    exact (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq (by ring)
  have hbias_term : L * bSeq q d * ∑ t ∈ Finset.range T, h t ≤ (7 / 100 : ℝ) * R * L * S := by
    have hsum_h : ∑ t ∈ Finset.range T, h t ≤
        (7 * R / (200 * bSeq q d)) * (d : ℝ) ^ (1 / 2 + (min q 2)⁻¹.toReal - p⁻¹.toReal) *
          ∑ t ∈ Finset.range T, (Real.sqrt ((t : ℝ) + 1))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ (hh_le t).trans_eq ?_
      ring
    have hsum_inv := mul_le_mul_of_nonneg_left (sum_inv_sqrt_succ_le T)
      (show 0 ≤ (7 * R / (200 * bSeq q d)) *
        (d : ℝ) ^ (1 / 2 + (min q 2)⁻¹.toReal - p⁻¹.toReal) by positivity)
    have hcomb := hsum_h.trans hsum_inv
    calc L * bSeq q d * ∑ t ∈ Finset.range T, h t
        ≤ L * bSeq q d * ((7 * R / (200 * bSeq q d)) *
            (d : ℝ) ^ (1 / 2 + (min q 2)⁻¹.toReal - p⁻¹.toReal) * (2 * Real.sqrt T)) :=
          mul_le_mul_of_nonneg_left hcomb (mul_nonneg hL.le hb_pos.le)
      _ = (7 / 100 : ℝ) * R * L *
            (Real.sqrt T * (d : ℝ) ^ (1 / 2 + (min q 2)⁻¹.toReal - p⁻¹.toReal)) := by
          field_simp [hb_pos.ne']; ring
      _ = (7 / 100 : ℝ) * R * L * S := by rw [hS_eq]
  have hRLS_nn : 0 ≤ R * L * S := mul_nonneg (mul_nonneg hR0.le hL.le) (Real.sqrt_nonneg _)
  have hfinal := mul_le_mul_of_nonneg_right adaptive_canceling_var_const_le hRLS_nn
  change _ ≤ 8.3 * R * Real.sqrt _ + L * bSeq q d * ∑ t ∈ Finset.range T, h t at hmeta
  change _ ≤ 110.6 * R * L * S
  linarith

/-! ### Theorem 4: Adversarial-Noise Adaptive Regret (`noisy-reg-ad`) -/

/-- The adaptive smoothing parameter $h_t$ of Theorem 4 (`noisy-reg-ad`) at round `t : ℕ`
(corresponding to $t_{\mathrm{paper}} = t + 1 \ge 1$):
$h_t = \left(6.65 \sqrt{6} \cdot \frac{R}{\mathrm{b}_q(d)}\right)^{1/2}
(t + 1)^{-1/4} d^{1 - 1/(2p)}$. -/
noncomputable def noisyAdH (p q : ℝ≥0∞) (d : ℕ) (R : ℝ) (t : ℕ) : ℝ :=
  ((133 / 20 : ℝ) * Real.sqrt 6 * R / bSeq q d) ^ (1 / 2 : ℝ) *
    ((t : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)

theorem noisyAdH_def (p q : ℝ≥0∞) (d : ℕ) (R : ℝ) (t : ℕ) :
    noisyAdH p q d R t = ((133 / 20 : ℝ) * Real.sqrt 6 * R / bSeq q d) ^ (1 / 2 : ℝ) *
      ((t : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2) := by
  rfl

private theorem noisyAdH_pos (hd : 3 ≤ d) (p : ℝ≥0∞) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {R : ℝ} (hR0 : 0 < R) (t : ℕ) : 0 < noisyAdH p q d R t := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hb_pos : 0 < bSeq q d := bSeq_pos hd
  rw [noisyAdH_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _)) (Real.rpow_pos_of_pos hd_pos _)

private theorem adaptive_noisy_const_bounds :
    let c₀ : ℝ := (133 / 20 : ℝ) * Real.sqrt 6
    8.3 / Real.sqrt c₀ ≤ 5.9 ∧ (4 / 3 : ℝ) * Real.sqrt c₀ ≤ 5.9 := by
  intro c₀
  have hc₀_lo : 9 ≤ c₀ := by
    have h6_lo : (2 : ℝ) ≤ Real.sqrt 6 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    dsimp [c₀]; linarith
  have hc₀_hi : c₀ ≤ (404 / 100 : ℝ) ^ 2 := by
    have h6_hi : Real.sqrt 6 ≤ 245 / 100 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 245 / 100)]; exact Real.sqrt_le_sqrt (by norm_num)
    dsimp [c₀]; linarith
  have hs_lo : 3 ≤ Real.sqrt c₀ := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by linarith : (3 : ℝ) ^ 2 ≤ c₀)
  have hs_hi : Real.sqrt c₀ ≤ 404 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 404 / 100)]; exact Real.sqrt_le_sqrt hc₀_hi
  refine ⟨?_, by linarith⟩
  have hdiv : (8.3 : ℝ) / Real.sqrt c₀ ≤ 8.3 / 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_lo
  linarith

/-- Theorem 4 (`noisy-reg-ad`): adaptive regret bound under adversarial noise for any horizon
`T : ℕ`. -/
theorem thm_noisy_reg_ad (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 < R)
    {L : ℝ} (hL : 0 < L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ''_meas : ∀ t, Measurable (ξ'' t))
    (hξ'_mem : ∀ t, MemLp (ξ' t) 2 P) (hξ''_mem : ∀ t, MemLp (ξ'' t) 2 P)
    (hnoise_indep : IndepFun (fun ω (t : ℕ) ↦ ζ t ω)
      (fun ω (t : ℕ) ↦ (ξ' t ω, ξ'' t ω)) P)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : ∀ t, ∫ ω, ξ' t ω ^ 2 ∂P ≤ σ ^ 2)
    (hσ'' : ∀ t, ∫ ω, ξ'' t ω ^ 2 ∂P ≤ σ ^ 2)
    (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (adaptiveStepRule pStar R) (noisyAdH p q d R)
            (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      110.6 * R * L * Real.sqrt ((T : ℝ) *
          (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)) +
        5.9 * Real.sqrt R * (σ + L) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hb_pos : 0 < bSeq q d := bSeq_pos hd
  let h : ℕ → ℝ := noisyAdH p q d R
  have hh_pos : ∀ t, 0 < h t := fun t ↦ noisyAdH_pos hd p hR0 t
  have hmeta := da_adaptive_expected_regret_le_noisy hd hpq hΘ_cp hΘ_conv hV_lsc hV hR hR0 hL.le
    hf_conv hf_lip h hh_pos hζ_meas hζ_law hζ_indep hξ'_meas hξ''_meas hξ'_mem hξ''_mem
    hnoise_indep T hx
  let E : ℝ := 1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal
  let A : ℝ := (T : ℝ) * (12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 * (d : ℝ) ^ E)
  let B : ℝ := ∑ t ∈ Finset.range T, (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * σ ^ 2 / h t ^ 2
  have hA_nn : 0 ≤ A := mul_nonneg (Nat.cast_nonneg T)
    (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg L)) (Real.rpow_nonneg hd_pos.le E))
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun t _ ↦
    div_nonneg (mul_nonneg (Real.rpow_nonneg hd_pos.le _) (sq_nonneg σ)) (sq_nonneg _)
  have hvar_sum : ∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar
      (daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω)
        (fun k ↦ ξ'' k ω) t) ^ 2 ∂P ≤ A + B := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
      (expected_daGrad_lpNorm_sq_le_noisy hd hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV hL.le hf_lip
        (adaptiveStepRule pStar R) (measurable_adaptiveStepRule pStar R) h hh_pos hζ_meas hζ_law
        hζ_indep hξ'_meas hξ''_meas hξ'_mem hξ''_mem hnoise_indep hσ' hσ'' t).2
    simpa [A, B, E, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      using h1
  have hsqrt_split : Real.sqrt (A + B) ≤ Real.sqrt A + Real.sqrt B := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt A + Real.sqrt B)]
    refine Real.sqrt_le_sqrt ?_
    rw [add_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
    linarith [mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]
  have hvar_split : 8.3 * R * Real.sqrt (∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar
      (daGrad Θ V f (adaptiveStepRule pStar R) h (fun k ↦ ζ k ω)
        (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P) ≤
      8.3 * R * Real.sqrt A + 8.3 * R * Real.sqrt B := by
    have h2 := mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hvar_sum).trans hsqrt_split) (by positivity : 0 ≤ 8.3 * R)
    linarith
  have hL_term : 8.3 * R * Real.sqrt A ≤
      110.6 * R * L * Real.sqrt ((T : ℝ) * (d : ℝ) ^ E) := by
    have hS_sq : (Real.sqrt 12 * (1 + Real.sqrt 2) * L * Real.sqrt ((T : ℝ) * (d : ℝ) ^ E)) ^ 2 =
        A := by
      dsimp [A]; simp_rw [mul_pow]
      rw [Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg T) (Real.rpow_nonneg hd_pos.le E))]
      ring
    have hsqrtA : Real.sqrt A =
        Real.sqrt 12 * (1 + Real.sqrt 2) * L * Real.sqrt ((T : ℝ) * (d : ℝ) ^ E) := by
      rw [← hS_sq, Real.sqrt_sq (by positivity)]
    rw [hsqrtA]
    have hconst : 8.3 * (Real.sqrt 12 * (1 + Real.sqrt 2)) ≤ 110.6 := by
      linarith [adaptive_canceling_var_const_le]
    have hRLS_nn : 0 ≤ R * L * Real.sqrt ((T : ℝ) * (d : ℝ) ^ E) :=
      mul_nonneg (mul_nonneg hR0.le hL.le) (Real.sqrt_nonneg _)
    calc 8.3 * R * (Real.sqrt 12 * (1 + Real.sqrt 2) * L * Real.sqrt ((T : ℝ) * (d : ℝ) ^ E))
        = (8.3 * (Real.sqrt 12 * (1 + Real.sqrt 2))) *
            (R * L * Real.sqrt ((T : ℝ) * (d : ℝ) ^ E)) := by ring
      _ ≤ 110.6 * (R * L * Real.sqrt ((T : ℝ) * (d : ℝ) ^ E)) :=
          mul_le_mul_of_nonneg_right hconst hRLS_nn
      _ = 110.6 * R * L * Real.sqrt ((T : ℝ) * (d : ℝ) ^ E) := by ring
  let c₀ : ℝ := (133 / 20 : ℝ) * Real.sqrt 6
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let U : ℝ := Real.sqrt R * (T : ℝ) ^ (3 / 4 : ℝ) *
    Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)
  have hU_nn : 0 ≤ U := by
    dsimp [U]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg R)
      (Real.rpow_nonneg (Nat.cast_nonneg T) _)) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hd_pos.le _)
  have hc_bounds := adaptive_noisy_const_bounds
  have hfac := sqrt_bSeq_mul_rpow_le_regretRateFactor (p := p) (q := q) hd
  have hU_le_rf : U ≤ Real.sqrt R * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by
    dsimp [U]
    have hpre : 0 ≤ Real.sqrt R * (T : ℝ) ^ (3 / 4 : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg R) (Real.rpow_nonneg (Nat.cast_nonneg T) _)
    have hmul := mul_le_mul_of_nonneg_left hfac hpre
    linarith [show Real.sqrt R * (T : ℝ) ^ (3 / 4 : ℝ) *
        (Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) =
        Real.sqrt R * (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (bSeq q d) *
          (d : ℝ) ^ (1 - p⁻¹.toReal / 2) by ring]
  have hh_sq : ∀ t : ℕ, h t ^ 2 =
      (c₀ * R / bSeq q d) * ((t : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
        (d : ℝ) ^ (2 - p⁻¹.toReal) := fun t ↦ by
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    dsimp [h]; rw [noisyAdH_def]
    simp_rw [mul_pow]
    have hcR : (((c₀ * R / bSeq q d) ^ (1 / 2 : ℝ)) ^ 2) = c₀ * R / bSeq q d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have ht2 : (((t : ℝ) + 1) ^ (-(1 / 4 : ℝ))) ^ 2 = ((t : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht1.le]; norm_num
    have hd2 : ((d : ℝ) ^ (1 - p⁻¹.toReal / 2)) ^ 2 = (d : ℝ) ^ (2 - p⁻¹.toReal) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; push_cast; ring
    dsimp [c₀] at hcR ⊢; rw [hcR, ht2, hd2]
  have hσ_term : 8.3 * R * Real.sqrt B ≤
      5.9 * Real.sqrt R * σ * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by
    have hterm_eq : ∀ t : ℕ, (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * σ ^ 2 / h t ^ 2 =
        (bSeq q d * (d : ℝ) ^ (2 - p⁻¹.toReal) / (c₀ * R)) * σ ^ 2 *
          ((t : ℝ) + 1) ^ (1 / 2 : ℝ) := fun t ↦ by
      have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hd_sub : (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) =
          (d : ℝ) ^ (2 - p⁻¹.toReal) * (d : ℝ) ^ (2 - p⁻¹.toReal) := by
        rw [← Real.rpow_add hd_pos]; congr 1; ring
      have ht_inv : (((t : ℝ) + 1) ^ (-(1 / 2 : ℝ)))⁻¹ = ((t : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_neg ht1.le, inv_inv]
      rw [hh_sq t, hd_sub, div_eq_mul_inv]
      simp_rw [mul_inv]
      rw [ht_inv]
      have hd2_ne : (d : ℝ) ^ (2 - p⁻¹.toReal) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
      have ht12_ne : ((t : ℝ) + 1) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht1 _).ne'
      field_simp [hc₀_pos.ne', hR0.ne', hb_pos.ne', hd2_ne, ht12_ne]
    have hB_le : B ≤ (bSeq q d * (d : ℝ) ^ (2 - p⁻¹.toReal) / (c₀ * R)) * σ ^ 2 *
        (T : ℝ) ^ (3 / 2 : ℝ) := by
      dsimp [B]
      simp_rw [hterm_eq, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_succ_rpow_half_le T)
        (mul_nonneg (div_nonneg (mul_nonneg hb_pos.le (Real.rpow_nonneg hd_pos.le _))
          (mul_nonneg hc₀_pos.le hR0.le)) (sq_nonneg σ))
    have hR_bound_sq : (8.3 * R) ^ 2 * B ≤ (5.9 * σ * U) ^ 2 := by
      have h1 : (8.3 * R) ^ 2 * B ≤ (8.3 * R) ^ 2 *
          ((bSeq q d * (d : ℝ) ^ (2 - p⁻¹.toReal) / (c₀ * R)) * σ ^ 2 *
            (T : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hB_le (sq_nonneg _)
      have hd_sq : ((d : ℝ) ^ (1 - p⁻¹.toReal / 2)) ^ 2 = (d : ℝ) ^ (2 - p⁻¹.toReal) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; push_cast; ring
      have hT_sq : ((T : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (T : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg T)]; norm_num
      have hU_sq : U ^ 2 = R * (T : ℝ) ^ (3 / 2 : ℝ) * bSeq q d * (d : ℝ) ^ (2 - p⁻¹.toReal) := by
        dsimp [U]; simp_rw [mul_pow]
        rw [Real.sq_sqrt hR0.le, Real.sq_sqrt hb_pos.le, hT_sq, hd_sq]
      have hc1 : (8.3 : ℝ) ^ 2 / c₀ ≤ 5.9 ^ 2 := by
        have hle : 8.3 / Real.sqrt c₀ ≤ 5.9 := hc_bounds.1
        have hsq := pow_le_pow_left₀ (by positivity) hle 2
        rwa [div_pow, Real.sq_sqrt hc₀_pos.le] at hsq
      have hR_eq : (8.3 * R) ^ 2 *
          ((bSeq q d * (d : ℝ) ^ (2 - p⁻¹.toReal) / (c₀ * R)) * σ ^ 2 *
            (T : ℝ) ^ (3 / 2 : ℝ)) =
          ((8.3 : ℝ) ^ 2 / c₀) * (σ ^ 2 * U ^ 2) := by
        rw [hU_sq]; field_simp [hc₀_pos.ne', hR0.ne']
      rw [hR_eq] at h1
      calc (8.3 * R) ^ 2 * B ≤ ((8.3 : ℝ) ^ 2 / c₀) * (σ ^ 2 * U ^ 2) := h1
        _ ≤ 5.9 ^ 2 * (σ ^ 2 * U ^ 2) :=
          mul_le_mul_of_nonneg_right hc1 (mul_nonneg (sq_nonneg σ) (sq_nonneg U))
        _ = (5.9 * σ * U) ^ 2 := by ring
    have hsqrt_le : 8.3 * R * Real.sqrt B ≤ 5.9 * σ * U := by
      have hLHS_nn : 0 ≤ 8.3 * R * Real.sqrt B := by positivity
      have hRHS_nn : 0 ≤ 5.9 * σ * U := by positivity
      rw [← Real.sqrt_sq hLHS_nn, ← Real.sqrt_sq hRHS_nn, mul_pow, Real.sq_sqrt hB_nn]
      exact Real.sqrt_le_sqrt hR_bound_sq
    calc 8.3 * R * Real.sqrt B ≤ 5.9 * σ * U := hsqrt_le
      _ ≤ 5.9 * σ * (Real.sqrt R * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d) :=
          mul_le_mul_of_nonneg_left hU_le_rf (by positivity)
      _ = 5.9 * Real.sqrt R * σ * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by ring
  have hbias_term : L * bSeq q d * ∑ t ∈ Finset.range T, h t ≤
      5.9 * Real.sqrt R * L * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by
    have hcoef_eq : L * bSeq q d *
        (((c₀ * R / bSeq q d) ^ (1 / 2 : ℝ)) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) =
        L * Real.sqrt c₀ * Real.sqrt R * Real.sqrt (bSeq q d) *
          (d : ℝ) ^ (1 - p⁻¹.toReal / 2) := by
      have h_sq : (((c₀ * R / bSeq q d) ^ (1 / 2 : ℝ))) ^ 2 = c₀ * R / bSeq q d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hsplit : (c₀ * R / bSeq q d) ^ (1 / 2 : ℝ) =
          Real.sqrt c₀ * Real.sqrt R / Real.sqrt (bSeq q d) := by
        have h1 : (Real.sqrt c₀ * Real.sqrt R / Real.sqrt (bSeq q d)) ^ 2 =
            c₀ * R / bSeq q d := by
          rw [div_pow, mul_pow, Real.sq_sqrt hc₀_pos.le, Real.sq_sqrt hR0.le,
            Real.sq_sqrt hb_pos.le]
        exact (sq_eq_sq₀ (Real.rpow_nonneg (by positivity) _) (by positivity)).mp
          (h_sq.trans h1.symm)
      rw [hsplit]
      field_simp [(Real.sqrt_pos.mpr hb_pos).ne']
      rw [Real.sq_sqrt hb_pos.le]
    have hsum_h : L * bSeq q d * ∑ t ∈ Finset.range T, h t ≤
        ((4 / 3 : ℝ) * Real.sqrt c₀) * L * U := by
      have hfactor : ∑ t ∈ Finset.range T, h t =
          (((c₀ * R / bSeq q d) ^ (1 / 2 : ℝ)) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) *
            ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
        dsimp [h]; simp_rw [noisyAdH_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_; ring
      have hmul : (((c₀ * R / bSeq q d) ^ (1 / 2 : ℝ)) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) *
            ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ (-(1 / 4 : ℝ)) ≤
          (((c₀ * R / bSeq q d) ^ (1 / 2 : ℝ)) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) *
            ((4 / 3 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_succ_rpow_neg_quarter_le T) (by positivity)
      calc L * bSeq q d * ∑ t ∈ Finset.range T, h t
          ≤ L * bSeq q d * ((((c₀ * R / bSeq q d) ^ (1 / 2 : ℝ)) *
              (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) * ((4 / 3 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hfactor ▸ hmul) (mul_nonneg hL.le hb_pos.le)
        _ = (L * bSeq q d * (((c₀ * R / bSeq q d) ^ (1 / 2 : ℝ)) *
              (d : ℝ) ^ (1 - p⁻¹.toReal / 2))) * ((4 / 3 : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ)) := by
            ring
        _ = ((4 / 3 : ℝ) * Real.sqrt c₀) * L * U := by
            rw [hcoef_eq]; dsimp [U]; ring
    have hconst_le : ((4 / 3 : ℝ) * Real.sqrt c₀) * L * U ≤ 5.9 * L * U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_bounds.2 hL.le) hU_nn
    calc L * bSeq q d * ∑ t ∈ Finset.range T, h t
        ≤ ((4 / 3 : ℝ) * Real.sqrt c₀) * L * U := hsum_h
      _ ≤ 5.9 * L * U := hconst_le
      _ ≤ 5.9 * L * (Real.sqrt R * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d) :=
          mul_le_mul_of_nonneg_left hU_le_rf (by positivity)
      _ = 5.9 * Real.sqrt R * L * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by ring
  have hcombine : 5.9 * Real.sqrt R * σ * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d +
      5.9 * Real.sqrt R * L * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d =
      5.9 * Real.sqrt R * (σ + L) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by
    ring
  linarith

/-! ### Section 7 (`sec:exps`) Objective and Intended-Domain Non-Vacuity Witness -/

/-- The normalized exponential weight vector $c \in \mathbb{R}^d$ with
$c_j = \exp(j + 1) / \sum_{i=1}^d \exp(i)$ from Section 7 (`sec:exps`) of `arXiv:2205.13910`. -/
noncomputable def numericalIllustrationCenter (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦
    Real.exp ((j : ℕ) + 1 : ℝ) / ∑ i : Fin d, Real.exp ((i : ℕ) + 1 : ℝ))

theorem numericalIllustrationCenter_def (d : ℕ) :
    numericalIllustrationCenter d = WithLp.toLp 2 (fun j : Fin d ↦
      Real.exp ((j : ℕ) + 1 : ℝ) / ∑ i : Fin d, Real.exp ((i : ℕ) + 1 : ℝ)) := by
  rfl

/-- The test objective function $f(x) = \|x - c\|_2 + \|x - 0.1 c\|_1$ from Section 7
(`sec:exps`) of `arXiv:2205.13910`. -/
noncomputable def numericalIllustrationLoss (c x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x - c‖ + Convex.lpNorm 1 (x - (1 / 10 : ℝ) • c)

theorem numericalIllustrationLoss_def (c x : EuclideanSpace ℝ (Fin d)) :
    numericalIllustrationLoss c x = ‖x - c‖ + Convex.lpNorm 1 (x - (1 / 10 : ℝ) • c) := by
  rfl

/-- Convexity on $\mathbb{R}^d$ of `numericalIllustrationLoss c`. -/
theorem convexOn_numericalIllustrationLoss (c : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (numericalIllustrationLoss c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    calc (a • x + b • y) - c = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  have h2 : (a • x + b • y) - (1 / 10 : ℝ) • c =
      a • (x - (1 / 10 : ℝ) • c) + b • (y - (1 / 10 : ℝ) • c) := by
    calc (a • x + b • y) - (1 / 10 : ℝ) • c
        = (a • x + b • y) - (a + b) • ((1 / 10 : ℝ) • c) := by rw [hab, one_smul]
      _ = a • (x - (1 / 10 : ℝ) • c) + b • (y - (1 / 10 : ℝ) • c) := by
          rw [add_smul, smul_sub, smul_sub]; abel
  have hn1 : ‖(a • x + b • y) - c‖ ≤ a * ‖x - c‖ + b * ‖y - c‖ := by
    rw [h1]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hn2 : Convex.lpNorm 1 ((a • x + b • y) - (1 / 10 : ℝ) • c) ≤
      a * Convex.lpNorm 1 (x - (1 / 10 : ℝ) • c) +
        b * Convex.lpNorm 1 (y - (1 / 10 : ℝ) • c) := by
    rw [h2]
    exact (Convex.lpNorm_add_le le_rfl _ _).trans (by
      rw [Convex.lpNorm_smul le_rfl, Convex.lpNorm_smul le_rfl,
        abs_of_nonneg ha, abs_of_nonneg hb])
  dsimp only [numericalIllustrationLoss, smul_eq_mul]
  linarith

/-- $2$-Lipschitz continuity with respect to the $\ell_1$-norm of `numericalIllustrationLoss c`. -/
theorem isLpLipschitz_numericalIllustrationLoss (c : EuclideanSpace ℝ (Fin d)) :
    IsLpLipschitz 1 2 (numericalIllustrationLoss c) := by
  rw [isLpLipschitz_iff]
  intro x y
  have h2_le_1 : ‖x - y‖ ≤ Convex.lpNorm 1 (x - y) := by
    rw [← Convex.lpNorm_two_eq]
    exact Convex.lpNorm_le_of_le le_rfl (by norm_num : (1 : ℝ≥0∞) ≤ 2) (x - y)
  have hnorm_diff : |‖x - c‖ - ‖y - c‖| ≤ ‖x - y‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - c) (y - c)
  have hlp_diff :
      |Convex.lpNorm 1 (x - (1 / 10 : ℝ) • c) - Convex.lpNorm 1 (y - (1 / 10 : ℝ) • c)| ≤
        Convex.lpNorm 1 (x - y) := by
    have ha : Convex.lpNorm 1 (x - (1 / 10 : ℝ) • c) -
          Convex.lpNorm 1 (y - (1 / 10 : ℝ) • c) ≤
        Convex.lpNorm 1 (x - y) := by
      have hsum := Convex.lpNorm_add_le le_rfl (x - y) (y - (1 / 10 : ℝ) • c)
      rw [show (x - y) + (y - (1 / 10 : ℝ) • c) = x - (1 / 10 : ℝ) • c by abel] at hsum
      linarith
    have hb : Convex.lpNorm 1 (y - (1 / 10 : ℝ) • c) -
          Convex.lpNorm 1 (x - (1 / 10 : ℝ) • c) ≤
        Convex.lpNorm 1 (x - y) := by
      have hsum := Convex.lpNorm_add_le le_rfl (y - x) (x - (1 / 10 : ℝ) • c)
      rw [show (y - x) + (x - (1 / 10 : ℝ) • c) = y - (1 / 10 : ℝ) • c by abel,
        Convex.lpNorm_sub_comm 1 y x] at hsum
      linarith
    exact abs_sub_le_iff.mpr ⟨ha, hb⟩
  dsimp only [numericalIllustrationLoss]
  calc |‖x - c‖ + Convex.lpNorm 1 (x - (1 / 10 : ℝ) • c) -
          (‖y - c‖ + Convex.lpNorm 1 (y - (1 / 10 : ℝ) • c))|
      = |(‖x - c‖ - ‖y - c‖) +
          (Convex.lpNorm 1 (x - (1 / 10 : ℝ) • c) -
            Convex.lpNorm 1 (y - (1 / 10 : ℝ) • c))| := by
          congr 1; ring
    _ ≤ |‖x - c‖ - ‖y - c‖| +
          |Convex.lpNorm 1 (x - (1 / 10 : ℝ) • c) -
            Convex.lpNorm 1 (y - (1 / 10 : ℝ) • c)| := abs_add_le _ _
    _ ≤ ‖x - y‖ + Convex.lpNorm 1 (x - y) := add_le_add hnorm_diff hlp_diff
    _ ≤ 2 * Convex.lpNorm 1 (x - y) := by linarith

/-- Joint intended-domain non-vacuity witness for Theorems 3 and 4 on the probability simplex
`Convex.probSimplex (Fin d)` with `Convex.negEntropy` and the Section 7 (`sec:exps`) benchmark
objective, constructed via `Measure.infinitePi` of i.i.d. uniform $\ell_1$-sphere random
directions. -/
theorem secExps_simplex_nonvacuity (hd : 3 ≤ d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → Ω → ℝ)
      (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ),
      0 < R ∧
      (∀ u ∈ Convex.probSimplex (Fin d), ∀ v ∈ Convex.probSimplex (Fin d),
        Convex.negEntropy u - Convex.negEntropy v ≤ R ^ 2) ∧
      (∀ t, ConvexOn ℝ Set.univ (f t)) ∧
      (∀ t, IsLpLipschitz 1 2 (f t)) ∧
      (∀ t, Measurable (ζ t)) ∧
      (∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) ∧
      iIndepFun ζ P ∧
      (∀ t, ξ' t =ᵐ[P] ξ'' t) ∧
      (∀ t, Measurable (ξ' t)) ∧
      (∀ t, Measurable (ξ'' t)) ∧
      (∀ t, MemLp (ξ' t) 2 P) ∧
      (∀ t, MemLp (ξ'' t) 2 P) ∧
      IndepFun (fun ω (t : ℕ) ↦ ζ t ω) (fun ω (t : ℕ) ↦ (ξ' t ω, ξ'' t ω)) P ∧
      (∀ t, ∫ ω, ξ' t ω ^ 2 ∂P ≤ (1 : ℝ) ^ 2) ∧
      (∀ t, ∫ ω, ξ'' t ω ^ 2 ∂P ≤ (1 : ℝ) ^ 2) ∧
      (∀ T : ℕ, ∀ x ∈ Convex.probSimplex (Fin d), ∀ h : ℕ → ℝ, (∀ t, 0 < h t) →
        (∀ t, h t ≤ (7 * R / (200 * bSeq 1 d * Real.sqrt ((t : ℝ) + 1))) *
          (d : ℝ) ^ (1 / 2 + (min (1 : ℝ≥0∞) 2)⁻¹.toReal - (1 : ℝ≥0∞)⁻¹.toReal)) →
        ∫ ω, (∑ t ∈ Finset.range T,
            (f t (daIter (Convex.probSimplex (Fin d)) Convex.negEntropy f (adaptiveStepRule ⊤ R) h
                (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
          110.6 * R * 2 * Real.sqrt ((T : ℝ) *
            (d : ℝ) ^ (1 + 2 * (min (1 : ℝ≥0∞) 2)⁻¹.toReal - 2 * (1 : ℝ≥0∞)⁻¹.toReal))) ∧
      (∀ T : ℕ, ∀ x ∈ Convex.probSimplex (Fin d),
        ∫ ω, (∑ t ∈ Finset.range T,
            (f t (daIter (Convex.probSimplex (Fin d)) Convex.negEntropy f (adaptiveStepRule ⊤ R)
                (noisyAdH 1 1 d R) (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω)
                (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
          110.6 * R * 2 * Real.sqrt ((T : ℝ) *
              (d : ℝ) ^ (1 + 2 * (min (1 : ℝ≥0∞) 2)⁻¹.toReal - 2 * (1 : ℝ≥0∞)⁻¹.toReal)) +
            5.9 * Real.sqrt R * (1 + 2) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor 1 1 d) := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  let _ : IsProbabilityMeasure (uniformL1SphereMeasure d) :=
    isProbabilityMeasure_uniformL1SphereMeasure hd_pos
  let Ω := ℕ → EuclideanSpace ℝ (Fin d)
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ uniformL1SphereMeasure d
  let ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ ω t
  let ξ' : ℕ → Ω → ℝ := fun _ _ ↦ 0
  let ξ'' : ℕ → Ω → ℝ := fun _ _ ↦ 0
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦
    numericalIllustrationLoss (numericalIllustrationCenter d)
  let R : ℝ := Real.sqrt (Real.log d)
  have hlog_pos : 0 < Real.log d := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hd)
  have hR0 : 0 < R := Real.sqrt_pos.mpr hlog_pos
  have hR : ∀ u ∈ Convex.probSimplex (Fin d), ∀ v ∈ Convex.probSimplex (Fin d),
      Convex.negEntropy u - Convex.negEntropy v ≤ R ^ 2 :=
    fun u hu v hv ↦ by
      rw [show R ^ 2 = Real.log d from Real.sq_sqrt hlog_pos.le]
      exact negEntropy_sub_le_log hd_pos hu hv
  have hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t) :=
    fun _ ↦ convexOn_numericalIllustrationLoss _
  have hf_lip : ∀ t, IsLpLipschitz 1 2 (f t) :=
    fun _ ↦ isLpLipschitz_numericalIllustrationLoss _
  have hζ_meas : ∀ t, Measurable (ζ t) := fun t ↦ measurable_pi_apply t
  have hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P := fun t ↦
    ⟨(hζ_meas t).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ uniformL1SphereMeasure d) t⟩
  have hζ_indep : iIndepFun ζ P := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hξ_eq : ∀ t, ξ' t =ᵐ[P] ξ'' t := fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  have hξ_meas : ∀ t, Measurable (ξ' t) := fun _ ↦ measurable_const
  have hξ_mem : ∀ t, MemLp (ξ' t) 2 P := fun _ ↦ memLp_const (0 : ℝ)
  have hnoise_indep :
      IndepFun (fun ω (t : ℕ) ↦ ζ t ω) (fun ω (t : ℕ) ↦ (ξ' t ω, ξ'' t ω)) P := by
    change IndepFun (fun ω (t : ℕ) ↦ ζ t ω) (fun _ ↦ (fun _ : ℕ ↦ ((0 : ℝ), (0 : ℝ)))) P
    exact indepFun_const_right _ _
  have hσ_le : ∀ t, ∫ ω, ξ' t ω ^ 2 ∂P ≤ (1 : ℝ) ^ 2 := fun _ ↦ by
    dsimp [ξ']; simp
  refine ⟨Ω, inferInstance, P, inferInstance, ζ, ξ', ξ'', f, R, hR0, hR, hf_conv, hf_lip,
    hζ_meas, hζ_law, hζ_indep, hξ_eq, hξ_meas, hξ_meas, hξ_mem, hξ_mem, hnoise_indep,
    hσ_le, hσ_le, fun T x hx h hh_pos hh_le ↦ ?_, fun T x hx ↦ ?_⟩
  · exact thm_no_noise_ad hd ENNReal.HolderConjugate.one_top
      (Convex.isCompact_probSimplex (Fin d)) (Convex.convex_probSimplex (Fin d))
      (Convex.continuous_negEntropy (Fin d)).continuousOn.lowerSemicontinuousOn
      (isOneStronglyConvexOn_negEntropy d) hR hR0 (by norm_num : (0 : ℝ) < 2) hf_conv hf_lip T
      hh_pos hh_le hζ_meas hζ_law hζ_indep hξ_eq hx
  · exact thm_noisy_reg_ad hd ENNReal.HolderConjugate.one_top
      (Convex.isCompact_probSimplex (Fin d)) (Convex.convex_probSimplex (Fin d))
      (Convex.continuous_negEntropy (Fin d)).continuousOn.lowerSemicontinuousOn
      (isOneStronglyConvexOn_negEntropy d) hR hR0 (by norm_num : (0 : ℝ) < 2) hf_conv hf_lip
      hζ_meas hζ_law hζ_indep hξ_meas hξ_meas hξ_mem hξ_mem hnoise_indep
      zero_le_one hσ_le hσ_le T hx

end

end Papers.arxiv_2205_13910
