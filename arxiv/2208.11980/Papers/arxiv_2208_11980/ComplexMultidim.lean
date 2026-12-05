module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Falconi, Augusto Ferrante, Mattia
   Zorzi, "Mean-square consistency of the $f$-truncated $\text{M}^2$-periodogram",
   arXiv:2208.11980, https://arxiv.org/abs/2208.11980. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11980.SampleEstimators

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Probability.Independence.Integration

/-!
# Complex Multidimensional Linear Random Fields and Uniform Mean-Square Consistency

Formalizes Section 3 complex-valued multidimensional linear random fields driven by circular
complex Gaussian white noise, fourth-moment circular Isserlis--Wick variance bounds for the
unbiased and biased sample autocovariance estimators, and Theorem 4 (uniform mean-square
consistency of both the unbiased and biased $f$-truncated $\mathrm{M}^2$-periodograms over
$\mathbb{T}^d$) from Lucia Falconi, Augusto Ferrante, and Mattia Zorzi, *Mean-square consistency
of the $f$-truncated $\mathrm{M}^2$-periodogram* (`arXiv:2208.11980`).

## Main declarations

- `Papers.«arxiv-2208.11980».complexLinearField`,
  `Papers.«arxiv-2208.11980».complexLinearField_def`,
  `Papers.«arxiv-2208.11980».complexLinearField_apply`.
- `Papers.«arxiv-2208.11980».complexLinearField_memLp_four`,
  `Papers.«arxiv-2208.11980».complexLinearField_memLp_two`,
  `Papers.«arxiv-2208.11980».integral_complexLinearField_eq_zero`,
  `Papers.«arxiv-2208.11980».complexProcessCov_complexLinearField`.
- `Papers.«arxiv-2208.11980».integral_complexUnbiasedSampleCov`,
  `Papers.«arxiv-2208.11980».integral_complexBiasedSampleCov`.
- `Papers.«arxiv-2208.11980».integral_norm_sq_complexUnbiasedSampleCov_le`,
  `Papers.«arxiv-2208.11980».integral_norm_sq_sub_complexUnbiasedSampleCov_le`,
  `Papers.«arxiv-2208.11980».integral_norm_sq_sub_complexBiasedSampleCov_le`.
- `Papers.«arxiv-2208.11980».th_cons_complex_unbias`,
  `Papers.«arxiv-2208.11980».th_cons_complex_bias`.

## Source correspondence

- `consistency.tex` (`arXiv:2208.11980`,
  Section `\label{sec:multidim}`, Theorem 4 and Footnote 2, lines 668–688):
  - Complex linear field `y(t) = ∑_{σ ∈ ℤ^d} M(σ) e(t - σ)` (line 676): `complexLinearField`,
    $L^4$/$L^2$ integrability (`complexLinearField_memLp_four`, `complexLinearField_memLp_two`),
    zero mean (`integral_complexLinearField_eq_zero`), and stationarity
    `𝔼[y(t + k) y(t)*] = R_k` (`complexProcessCov_complexLinearField`).
  - Unbiased and biased sample autocovariance expectations and fourth-moment circular Wick
    variance bounds (`integral_complexUnbiasedSampleCov`, `integral_complexBiasedSampleCov`,
    `integral_norm_sq_complexUnbiasedSampleCov_le`,
    `integral_norm_sq_sub_complexUnbiasedSampleCov_le`,
    `integral_norm_sq_sub_complexBiasedSampleCov_le`).
  - Theorem 4 (lines 669–688): uniform mean-square consistency over $\mathbb{T}^d$ of the
    $f$-truncated $\mathrm{M}^2$-periodogram built from unbiased (`th_cons_complex_unbias`) and
    biased (`th_cons_complex_bias`) sample autocovariances under circular complex Gaussian white
    noise (`IsCircularGaussianWhiteNoiseField`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

namespace Papers.arxiv_2208_11980

/-! ### 1. Complex Linear Random Field, Integrability, and Stationarity -/

section ComplexLinearField

/-- Multidimensional complex linear random field `y(t) = ∑_{σ ∈ ℤ^d} M(σ) e(t - σ)` driven by a
`p`-dimensional complex noise field `e`. -/
@[expose] noncomputable def complexLinearField {d m p : ℕ} {Ω : Type*}
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ) (e : (Fin d → ℤ) → Ω → Fin p → ℂ)
    (t : Fin d → ℤ) (ω : Ω) : Fin m → ℂ :=
  fun q ↦ ∑' σ : Fin d → ℤ, (M σ *ᵥ e (t - σ) ω) q

/-- Definitional unfolding of `complexLinearField`. -/
theorem complexLinearField_def {d m p : ℕ} {Ω : Type*}
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ) (e : (Fin d → ℤ) → Ω → Fin p → ℂ)
    (t : Fin d → ℤ) (ω : Ω) :
    complexLinearField M e t ω = fun q ↦ ∑' σ : Fin d → ℤ, (M σ *ᵥ e (t - σ) ω) q := rfl

/-- Entrywise evaluation of `complexLinearField`. -/
@[simp, grind =]
theorem complexLinearField_apply {d m p : ℕ} {Ω : Type*}
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ) (e : (Fin d → ℤ) → Ω → Fin p → ℂ)
    (t : Fin d → ℤ) (ω : Ω) (q : Fin m) :
    complexLinearField M e t ω q = ∑' σ : Fin d → ℤ, (M σ *ᵥ e (t - σ) ω) q := rfl

section MomentHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d m p : ℕ}

private lemma eLpNorm_noise_four_le [IsProbabilityMeasure P]
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} {M4 : ℝ}
    (he : IsCircularWhiteNoiseL4 P e M4) (s : Fin d → ℤ) (i : Fin p) :
    eLpNorm (fun ω ↦ e s ω i) 4 P ≤ ENNReal.ofReal (max 1 M4) := by
  let B : ℝ := max 1 M4
  have hB1 : 1 ≤ B := le_max_left 1 M4
  have hBM : M4 ≤ B := le_max_right 1 M4
  have hBnn : 0 ≤ B := zero_le_one.trans hB1
  have hpow : eLpNorm (fun ω ↦ e s ω i) 4 P ^ (4 : ℝ) ≤ ENNReal.ofReal B ^ (4 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (he.2.1 s i).aestronglyMeasurable,
      ← ENNReal.rpow_mul, ENNReal.toReal_ofNat, show ((1 : ℝ) / 4) * 4 = 1 by norm_num,
      ENNReal.rpow_one]
    have hint : Integrable (fun ω ↦ ‖e s ω i‖ ^ 4) P := (he.2.1 s i).integrable_norm_pow'
    have heq := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)
    have hlint : ∫⁻ ω, ‖e s ω i‖ₑ ^ (4 : ℝ) ∂P = ENNReal.ofReal (∫ ω, ‖e s ω i‖ ^ 4 ∂P) := by
      rw [heq]; congr 1 with ω
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]; norm_cast
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg hBnn (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ((he.2.2.2.2.2 s i).trans (hBM.trans ?_))
    have hB2 : B ≤ B ^ 2 := by nlinarith
    have hB4 : B ^ 2 ≤ B ^ 4 := by nlinarith [sq_nonneg B]
    have hcast : B ^ 4 = B ^ (4 : ℝ) := by norm_cast
    exact (hB2.trans hB4).trans_eq hcast
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have hfin := ENNReal.rpow_le_rpow hpow (inv_nonneg.mpr h4pos.le)
  simpa only [ENNReal.rpow_rpow_inv h4pos.ne'] using hfin

private lemma memLp_linear_term
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} {M4 : ℝ} (he : IsCircularWhiteNoiseL4 P e M4)
    (t σ : Fin d → ℤ) (q : Fin m) :
    MemLp (fun ω ↦ (M σ *ᵥ e (t - σ) ω) q) 4 P := by
  have hrew : (fun ω ↦ (M σ *ᵥ e (t - σ) ω) q) =
      fun ω ↦ ∑ i : Fin p, M σ q i * e (t - σ) ω i := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [hrew]
  exact memLp_finsetSum Finset.univ fun i _ ↦ (he.2.1 (t - σ) i).const_mul (M σ q i)

private lemma eLpNorm_linear_term_le [IsProbabilityMeasure P]
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} {M4 : ℝ}
    (he : IsCircularWhiteNoiseL4 P e M4) (t σ : Fin d → ℤ) (q : Fin m) :
    eLpNorm (fun ω ↦ (M σ *ᵥ e (t - σ) ω) q) 4 P ≤
      ENNReal.ofReal ((p : ℝ) * max 1 M4 * ‖M σ‖) := by
  have hrew : (fun ω ↦ (M σ *ᵥ e (t - σ) ω) q) =
      ∑ i : Fin p, fun ω ↦ M σ q i * e (t - σ) ω i := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [hrew]
  refine (eLpNorm_sum_le (ε' := ℂ) (p := 4) (by norm_num)).trans ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin p)),
      eLpNorm (fun ω ↦ M σ q i * e (t - σ) ω i) 4 P ≤
        ENNReal.ofReal (max 1 M4 * ‖M σ‖) := fun i _ ↦ by
    change eLpNorm (M σ q i • fun ω ↦ e (t - σ) ω i) 4 P ≤ _
    rw [eLpNorm_const_smul, eNorm_eq_nnNorm]
    have hMle : (‖M σ q i‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal ‖M σ‖ := by
      rw [← eNorm_eq_nnNorm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Matrix.norm_apply_le_frobenius_norm (M σ) q i)
    calc (‖M σ q i‖₊ : ℝ≥0∞) * eLpNorm (fun ω ↦ e (t - σ) ω i) 4 P
        ≤ ENNReal.ofReal ‖M σ‖ * ENNReal.ofReal (max 1 M4) :=
          mul_le_mul' hMle (eLpNorm_noise_four_le he (t - σ) i)
      _ = ENNReal.ofReal (max 1 M4 * ‖M σ‖) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg p), mul_assoc]

private lemma lintegral_enorm_le_of_integrable {α : Type*}
    [NormedAddCommGroup α] {f : Ω → α} {g : Ω → ℝ} {c : ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hpt : ∀ ω, ‖f ω‖ ≤ g ω) (hint : ∫ ω, g ω ∂P = c) :
    ∫⁻ ω, ‖f ω‖ₑ ∂P ≤ ENNReal.ofReal c := by
  simp_rw [← ofReal_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal hf.norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((integral_mono hf.norm hg hpt).trans_eq hint)

private lemma lintegral_enorm_linear_term_le [IsProbabilityMeasure P]
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} {M4 : ℝ}
    (he : IsCircularWhiteNoiseL4 P e M4) (t σ : Fin d → ℤ) (q : Fin m) :
    ∫⁻ ω, ‖(M σ *ᵥ e (t - σ) ω) q‖ₑ ∂P ≤ ENNReal.ofReal (2 * (p : ℝ) * ‖M σ‖) := by
  have hi (i : Fin p) : Integrable (fun ω ↦ ‖M σ‖ * (1 + ‖e (t - σ) ω i‖ ^ 2)) P :=
    ((integrable_const (1 : ℝ)).add
      ((he.2.1 (t - σ) i).mono_exponent (p := 2) (by norm_num)).integrable_norm_pow').const_mul _
  refine lintegral_enorm_le_of_integrable
    ((memLp_linear_term M he t σ q).integrable (by norm_num))
    (integrable_finsetSum Finset.univ fun i _ ↦ hi i) (fun ω ↦ ?_) ?_
  · simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul]
    have h2 : ‖e (t - σ) ω i‖ ≤ 1 + ‖e (t - σ) ω i‖ ^ 2 := by
      nlinarith [sq_nonneg (‖e (t - σ) ω i‖ - 1)]
    exact mul_le_mul (Matrix.norm_apply_le_frobenius_norm (M σ) q i) h2
      (norm_nonneg _) (norm_nonneg _)
  · rw [integral_finsetSum Finset.univ fun i _ ↦ hi i]
    have hterm (i : Fin p) : ∫ ω, ‖M σ‖ * (1 + ‖e (t - σ) ω i‖ ^ 2) ∂P = 2 * ‖M σ‖ := by
      rw [integral_const_mul,
        integral_add (integrable_const _)
          (((he.2.1 (t - σ) i).mono_exponent (p := 2) (by norm_num)).integrable_norm_pow'),
        integral_const, probReal_univ, one_smul, he.2.2.2.1 (t - σ) i]; ring
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma ae_summable_norm_linear_term [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} {M4 : ℝ}
    (he : IsCircularWhiteNoiseL4 P e M4) (t : Fin d → ℤ) (q : Fin m) :
    ∀ᵐ ω ∂P, Summable fun σ : Fin d → ℤ ↦ ‖(M σ *ᵥ e (t - σ) ω) q‖ := by
  have hmeas : ∀ σ : Fin d → ℤ, AEMeasurable (fun ω ↦ ‖(M σ *ᵥ e (t - σ) ω) q‖ₑ) P :=
    fun σ ↦ (memLp_linear_term M he t σ q).aestronglyMeasurable.eNorm
  have htsum_ne_top : ∫⁻ ω, ∑' σ : Fin d → ℤ, ‖(M σ *ᵥ e (t - σ) ω) q‖ₑ ∂P ≠ ⊤ := by
    rw [lintegral_tsum hmeas]
    have hsum_real : Summable fun σ : Fin d → ℤ ↦ 2 * (p : ℝ) * ‖M σ‖ :=
      (isBIBOStable_iff.mp hM).mul_left (2 * (p : ℝ))
    have hle : ∑' σ : Fin d → ℤ, ∫⁻ ω, ‖(M σ *ᵥ e (t - σ) ω) q‖ₑ ∂P ≤
        ENNReal.ofReal (∑' σ : Fin d → ℤ, 2 * (p : ℝ) * ‖M σ‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
      exact tsum_le_tsum fun σ ↦ lintegral_enorm_linear_term_le M he t σ q
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) htsum_ne_top] with ω hω
  exact tsum_eNorm_ne_top_iff_summable_norm.mp hω.ne

private lemma lintegral_enorm_mul_linear_term_le [IsProbabilityMeasure P]
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} {M4 : ℝ}
    (he : IsCircularWhiteNoiseL4 P e M4) (t₁ t₂ σ₁ σ₂ : Fin d → ℤ) (q z : Fin m) :
    ∫⁻ ω, ‖(M σ₁ *ᵥ e (t₁ - σ₁) ω) q * conj ((M σ₂ *ᵥ e (t₂ - σ₂) ω) z)‖ₑ ∂P ≤
      ENNReal.ofReal ((p : ℝ) ^ 2 * ‖M σ₁‖ * ‖M σ₂‖) := by
  have hint_i (s : Fin d → ℤ) (i : Fin p) : Integrable (fun ω ↦ ‖e s ω i‖ ^ 2) P :=
    ((he.2.1 s i).mono_exponent (p := 2) (by norm_num)).integrable_norm_pow'
  have hij (i j : Fin p) : Integrable (fun ω ↦
      ‖M σ₁‖ * ‖M σ₂‖ * ((‖e (t₁ - σ₁) ω i‖ ^ 2 + ‖e (t₂ - σ₂) ω j‖ ^ 2) / 2)) P :=
    (((hint_i _ i).add (hint_i _ j)).div_const 2).const_mul _
  have hint_lhs : Integrable (fun ω ↦
      (M σ₁ *ᵥ e (t₁ - σ₁) ω) q * conj ((M σ₂ *ᵥ e (t₂ - σ₂) ω) z)) P :=
    ((memLp_linear_term M he t₁ σ₁ q).mono_exponent (p := 2) (by norm_num)).integrable_mul
      (Complex.conjCLE.toContinuousLinearMap.comp_memLp'
        ((memLp_linear_term M he t₂ σ₂ z).mono_exponent (p := 2) (by norm_num)))
  refine lintegral_enorm_le_of_integrable hint_lhs
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hij i j)
    (fun ω ↦ ?_) ?_
  · rw [norm_mul, RCLike.norm_conj]
    simp only [Matrix.mulVec, dotProduct]
    refine (mul_le_mul (norm_sum_le _ _) (norm_sum_le _ _)
      (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, norm_mul]
    have h3 : ‖e (t₁ - σ₁) ω i‖ * ‖e (t₂ - σ₂) ω j‖ ≤
        (‖e (t₁ - σ₁) ω i‖ ^ 2 + ‖e (t₂ - σ₂) ω j‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖e (t₁ - σ₁) ω i‖ - ‖e (t₂ - σ₂) ω j‖)]
    calc (‖M σ₁ q i‖ * ‖e (t₁ - σ₁) ω i‖) * (‖M σ₂ z j‖ * ‖e (t₂ - σ₂) ω j‖)
        = (‖M σ₁ q i‖ * ‖M σ₂ z j‖) * (‖e (t₁ - σ₁) ω i‖ * ‖e (t₂ - σ₂) ω j‖) := by ring
      _ ≤ (‖M σ₁‖ * ‖M σ₂‖) *
            ((‖e (t₁ - σ₁) ω i‖ ^ 2 + ‖e (t₂ - σ₂) ω j‖ ^ 2) / 2) :=
          mul_le_mul (mul_le_mul (Matrix.norm_apply_le_frobenius_norm _ q i)
            (Matrix.norm_apply_le_frobenius_norm _ z j) (norm_nonneg _) (norm_nonneg _)) h3
            (by positivity) (by positivity)
  · rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hij i j]
    have hterm (i : Fin p) : ∫ ω, ∑ j : Fin p, ‖M σ₁‖ * ‖M σ₂‖ *
        ((‖e (t₁ - σ₁) ω i‖ ^ 2 + ‖e (t₂ - σ₂) ω j‖ ^ 2) / 2) ∂P =
        (p : ℝ) * (‖M σ₁‖ * ‖M σ₂‖) := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hij i j]
      have hj (j : Fin p) : ∫ ω, ‖M σ₁‖ * ‖M σ₂‖ *
          ((‖e (t₁ - σ₁) ω i‖ ^ 2 + ‖e (t₂ - σ₂) ω j‖ ^ 2) / 2) ∂P = ‖M σ₁‖ * ‖M σ₂‖ := by
        rw [integral_const_mul, integral_div, integral_add (hint_i _ i) (hint_i _ j),
          he.2.2.2.1 _ i, he.2.2.2.1 _ j]; ring
      simp [hj, Finset.sum_const, nsmul_eq_mul]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma integral_mul_conj_linear_term [IsProbabilityMeasure P]
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} {M4 : ℝ}
    (he : IsCircularWhiteNoiseL4 P e M4) (t k σ₁ σ₂ : Fin d → ℤ) (q z : Fin m) :
    ∫ ω, (M σ₁ *ᵥ e (t + k - σ₁) ω) q * conj ((M σ₂ *ᵥ e (t - σ₂) ω) z) ∂P =
      if σ₁ = σ₂ + k then (M (σ₂ + k) * (M σ₂)ᴴ) q z else 0 := by
  have hexp (ω : Ω) :
      (M σ₁ *ᵥ e (t + k - σ₁) ω) q * conj ((M σ₂ *ᵥ e (t - σ₂) ω) z) =
        ∑ i : Fin p, ∑ j : Fin p,
          (M σ₁ q i * conj (M σ₂ z j)) *
            (e (t + k - σ₁) ω i * conj (e (t - σ₂) ω j)) := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_ij (i j : Fin p) :
      Integrable (fun ω ↦ (M σ₁ q i * conj (M σ₂ z j)) *
        (e (t + k - σ₁) ω i * conj (e (t - σ₂) ω j))) P := by
    have hm1 : MemLp (fun ω ↦ e (t + k - σ₁) ω i) 2 P :=
      (he.2.1 (t + k - σ₁) i).mono_exponent (p := 2) (by norm_num)
    have hm2 : MemLp (fun ω ↦ conj (e (t - σ₂) ω j)) 2 P :=
      Complex.conjCLE.toContinuousLinearMap.comp_memLp'
        ((he.2.1 (t - σ₂) j).mono_exponent (p := 2) (by norm_num))
    exact (hm1.integrable_mul hm2).const_mul _
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ
    (f := fun i : Fin p ↦ fun ω ↦ ∑ j : Fin p,
      (M σ₁ q i * conj (M σ₂ z j)) * (e (t + k - σ₁) ω i * conj (e (t - σ₂) ω j)))
    fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  simp_rw [integral_finsetSum Finset.univ
    (f := fun j : Fin p ↦ fun ω ↦
      (M σ₁ q _ * conj (M σ₂ z j)) * (e (t + k - σ₁) ω _ * conj (e (t - σ₂) ω j)))
    fun j _ ↦ hint_ij _ j, integral_const_mul]
  have h2pt (i j : Fin p) :
      ∫ ω, e (t + k - σ₁) ω i * conj (e (t - σ₂) ω j) ∂P =
        if σ₁ = σ₂ + k ∧ i = j then 1 else 0 := by
    by_cases h1_eq : (t + k - σ₁, i) = (t - σ₂, j)
    · obtain ⟨ht_eq, hij⟩ := Prod.mk.inj h1_eq
      subst hij
      have hab_eq : σ₁ = σ₂ + k := by
        have hsub := congrArg (fun x ↦ x + σ₁ + σ₂ - t) ht_eq
        abel_nf at hsub ⊢; exact hsub.symm
      simp only [hab_eq, and_self, ↓reduceIte]
      have hpt : ∀ ω, e (t + k - (σ₂ + k)) ω i * conj (e (t - σ₂) ω i) =
          Complex.ofRealCLM (‖e (t - σ₂) ω i‖ ^ 2) := fun ω ↦ by
        rw [show t + k - (σ₂ + k) = t - σ₂ by abel, Complex.mul_conj',
          ← Complex.ofReal_pow]; rfl
      have hint2 : Integrable (fun ω ↦ ‖e (t - σ₂) ω i‖ ^ 2) P :=
        ((he.2.1 (t - σ₂) i).mono_exponent (p := 2) (by norm_num)).integrable_norm_pow'
      rw [integral_congr_ae (ae_of_all _ hpt), Complex.ofRealCLM.integral_comp_comm hint2,
        Complex.ofRealCLM_apply, he.2.2.2.1 (t - σ₂) i, Complex.ofReal_one]
    · have hnot : ¬ (σ₁ = σ₂ + k ∧ i = j) := by
        rintro ⟨hab_eq, hij⟩; apply h1_eq; refine Prod.ext ?_ hij; rw [hab_eq]; abel_nf
      simp only [hnot, ↓reduceIte]
      have hcomp := (he.1.indepFun h1_eq).comp (φ := id) (ψ := conj)
        measurable_id continuous_star.measurable
      have hm1 := (he.2.1 (t + k - σ₁) i).aestronglyMeasurable
      have hm2 := (Complex.conjCLE.toContinuousLinearMap.comp_memLp'
        (he.2.1 (t - σ₂) j)).aestronglyMeasurable
      have hmul := hcomp.integral_fun_mul_eq_mul_integral hm1 hm2
      change ∫ ω, e (t + k - σ₁) ω i * conj (e (t - σ₂) ω j) ∂P =
        (∫ ω, e (t + k - σ₁) ω i ∂P) * (∫ ω, conj (e (t - σ₂) ω j) ∂P) at hmul
      rw [hmul, he.2.2.1 _ i, zero_mul]
  simp_rw [h2pt]
  by_cases hab_eq : σ₁ = σ₂ + k
  · simp [hab_eq, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · simp [hab_eq]

private lemma tsum_prod_ite_add_eq {d m p : ℕ}
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ) (k : Fin d → ℤ) (q z : Fin m) :
    (∑' ab : (Fin d → ℤ) × (Fin d → ℤ),
      if ab.1 = ab.2 + k then (M (ab.2 + k) * (M ab.2)ᴴ) q z else 0) =
      ∑' σ : Fin d → ℤ, (M (σ + k) * (M σ)ᴴ) q z := by
  refine tsum_eq_tsum_of_ne_zero_bij
    (f := fun ab : (Fin d → ℤ) × (Fin d → ℤ) ↦
      if ab.1 = ab.2 + k then (M (ab.2 + k) * (M ab.2)ᴴ) q z else 0)
    (g := fun σ : Fin d → ℤ ↦ (M (σ + k) * (M σ)ᴴ) q z)
    (fun σ ↦ (σ.1 + k, σ.1)) (fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).2) ?_
    (fun _ ↦ by simp)
  rintro ⟨a, b⟩ hab
  by_cases h : a = b + k
  · exact ⟨⟨b, by simpa [h] using hab⟩, Prod.ext h.symm rfl⟩
  · simp [h] at hab

end MomentHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d m p : ℕ}

/-- Every coordinate `ω ↦ complexLinearField M e t ω q` belongs to `L⁴(P)` under BIBO stability
of `M` and fourth-moment white noise `e`. -/
theorem complexLinearField_memLp_four [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} {M4 : ℝ}
    (he : IsCircularWhiteNoiseL4 P e M4) (t : Fin d → ℤ) (q : Fin m) :
    MemLp (fun ω ↦ complexLinearField M e t ω q) 4 P := by
  let F : (Fin d → ℤ) → Lp ℂ 4 P :=
    fun σ ↦ (memLp_linear_term M he t σ q).toLp (fun ω ↦ (M σ *ᵥ e (t - σ) ω) q)
  have hF_enorm : ∑' σ : Fin d → ℤ, ‖F σ‖ₑ ≠ ∞ := by
    have hsum : Summable fun σ : Fin d → ℤ ↦ (p : ℝ) * max 1 M4 * ‖M σ‖ :=
      (isBIBOStable_iff.mp hM).mul_left ((p : ℝ) * max 1 M4)
    have hle : ∑' σ : Fin d → ℤ, ‖F σ‖ₑ ≤
        ENNReal.ofReal (∑' σ : Fin d → ℤ, (p : ℝ) * max 1 M4 * ‖M σ‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
      refine tsum_le_tsum fun σ ↦ ?_
      rw [Lp.eNorm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_linear_term M he t σ q))]
      exact eLpNorm_linear_term_le M he t σ q
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have h1 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hcoe := MeasureTheory.Lp.coeFn_tsum (f := F) hF_enorm
  have hae_term : ∀ᵐ ω ∂P, ∀ σ : Fin d → ℤ, F σ ω = (M σ *ᵥ e (t - σ) ω) q :=
    ae_all_iff.mpr fun σ ↦ MemLp.coeFn_toLp _
  have hae_eq : (⇑(∑' σ : Fin d → ℤ, F σ) : Ω → ℂ) =ᵐ[P]
      fun ω ↦ complexLinearField M e t ω q := by
    filter_upwards [hcoe, hae_term] with ω h1ω h2ω
    rw [h1ω, complexLinearField_apply]
    exact tsum_congr fun σ ↦ h2ω σ
  exact (Lp.memLp (∑' σ : Fin d → ℤ, F σ)).ae_eq hae_eq

/-- Every coordinate `ω ↦ complexLinearField M e t ω q` belongs to `L²(P)`. -/
theorem complexLinearField_memLp_two [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} {M4 : ℝ}
    (he : IsCircularWhiteNoiseL4 P e M4) (t : Fin d → ℤ) (q : Fin m) :
    MemLp (fun ω ↦ complexLinearField M e t ω q) 2 P :=
  (complexLinearField_memLp_four hM he t q).mono_exponent (by norm_num)

/-- Zero-mean property `𝔼[y_q(t)] = 0` of a complex linear random field. -/
theorem integral_complexLinearField_eq_zero [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} {M4 : ℝ}
    (he : IsCircularWhiteNoiseL4 P e M4) (t : Fin d → ℤ) (q : Fin m) :
    ∫ ω, complexLinearField M e t ω q ∂P = 0 := by
  have htsum_ne : ∑' σ : Fin d → ℤ, ∫⁻ ω, ‖(M σ *ᵥ e (t - σ) ω) q‖ₑ ∂P ≠ ⊤ := by
    have hsum_real : Summable fun σ : Fin d → ℤ ↦ 2 * (p : ℝ) * ‖M σ‖ :=
      (isBIBOStable_iff.mp hM).mul_left (2 * (p : ℝ))
    have hle : ∑' σ : Fin d → ℤ, ∫⁻ ω, ‖(M σ *ᵥ e (t - σ) ω) q‖ₑ ∂P ≤
        ENNReal.ofReal (∑' σ : Fin d → ℤ, 2 * (p : ℝ) * ‖M σ‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
      exact tsum_le_tsum fun σ ↦ lintegral_enorm_linear_term_le M he t σ q
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [show (fun ω ↦ complexLinearField M e t ω q) =
      fun ω ↦ ∑' σ : Fin d → ℤ, (M σ *ᵥ e (t - σ) ω) q from rfl,
    integral_tsum (fun σ ↦ (memLp_linear_term M he t σ q).aestronglyMeasurable) htsum_ne]
  have hzero (σ : Fin d → ℤ) : ∫ ω, (M σ *ᵥ e (t - σ) ω) q ∂P = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum Finset.univ (fun i _ ↦
      ((he.2.1 (t - σ) i).integrable (by norm_num)).const_mul (M σ q i))]
    simp [integral_const_mul, he.2.2.1]
  simp [hzero]

/-- Second-order stationarity of `complexLinearField`: `𝔼[y(t + k) y(t)*] = R_k` for all `t, k`. -/
theorem complexProcessCov_complexLinearField [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} {M4 : ℝ}
    (he : IsCircularWhiteNoiseL4 P e M4) (t k : Fin d → ℤ) :
    complexProcessCov P (complexLinearField M e) t k = complexCovLag M k := by
  ext q z
  simp only [complexProcessCov_apply, complexCovLag_apply]
  let g : (Fin d → ℤ) × (Fin d → ℤ) → Ω → ℂ := fun ab ω ↦
    (M ab.1 *ᵥ e (t + k - ab.1) ω) q * conj ((M ab.2 *ᵥ e (t - ab.2) ω) z)
  have hmeas : ∀ ab : (Fin d → ℤ) × (Fin d → ℤ), AEStronglyMeasurable (g ab) P := fun ab ↦
    (memLp_linear_term M he (t + k) ab.1 q).aestronglyMeasurable.mul
      (Complex.conjCLE.toContinuousLinearMap.comp_memLp'
        (memLp_linear_term M he t ab.2 z)).aestronglyMeasurable
  have h1 := isBIBOStable_iff.mp hM
  have hprod_norm : Summable fun ab : (Fin d → ℤ) × (Fin d → ℤ) ↦ ‖M ab.1‖ * ‖M ab.2‖ :=
    h1.mul_of_nonneg h1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hsum_norm : Summable fun ab : (Fin d → ℤ) × (Fin d → ℤ) ↦
      (p : ℝ) ^ 2 * ‖M ab.1‖ * ‖M ab.2‖ := by
    simpa only [mul_assoc] using hprod_norm.mul_left ((p : ℝ) ^ 2)
  have htsum_ne : ∑' ab : (Fin d → ℤ) × (Fin d → ℤ), ∫⁻ ω, ‖g ab ω‖ₑ ∂P ≠ ⊤ := by
    have hle : ∑' ab : (Fin d → ℤ) × (Fin d → ℤ), ∫⁻ ω, ‖g ab ω‖ₑ ∂P ≤
        ENNReal.ofReal (∑' ab : (Fin d → ℤ) × (Fin d → ℤ), (p : ℝ) ^ 2 * ‖M ab.1‖ * ‖M ab.2‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_norm]
      exact tsum_le_tsum fun ab : (Fin d → ℤ) × (Fin d → ℤ) ↦
        lintegral_enorm_mul_linear_term_le M he (t + k) t ab.1 ab.2 q z
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hae_prod : (fun ω ↦ complexLinearField M e (t + k) ω q *
      conj (complexLinearField M e t ω z)) =ᵐ[P]
      fun ω ↦ ∑' ab : (Fin d → ℤ) × (Fin d → ℤ), g ab ω := by
    filter_upwards [ae_summable_norm_linear_term hM he (t + k) q,
      ae_summable_norm_linear_term hM he t z] with ω h1ω h2ω
    simp only [complexLinearField_apply]
    have hconj_tsum : conj (∑' σ : Fin d → ℤ, (M σ *ᵥ e (t - σ) ω) z) =
        ∑' σ : Fin d → ℤ, conj ((M σ *ᵥ e (t - σ) ω) z) :=
      Complex.conjCLE.map_tsum
    rw [hconj_tsum]
    have h2ω' : Summable fun σ : Fin d → ℤ ↦ ‖conj ((M σ *ᵥ e (t - σ) ω) z)‖ := by
      simpa only [RCLike.norm_conj] using h2ω
    exact _root_.tsum_mul_tsum_of_summable_norm h1ω h2ω'
  rw [integral_congr_ae hae_prod, integral_tsum hmeas htsum_ne]
  simp_rw [show ∀ ab : (Fin d → ℤ) × (Fin d → ℤ),
      ∫ ω, g ab ω ∂P = if ab.1 = ab.2 + k then (M (ab.2 + k) * (M ab.2)ᴴ) q z else 0 from
    fun ab ↦ integral_mul_conj_linear_term M he t k ab.1 ab.2 q z]
  exact tsum_prod_ite_add_eq M k q z

end ComplexLinearField

/-! ### 2. Sample Autocovariance Expectations, Circular Wick Variance Bounds, and Theorem 4 -/

section SampleCovHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d m p : ℕ}

private noncomputable def matrixEntryCLM {m : ℕ} (q z : Fin m) :
    Matrix (Fin m) (Fin m) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A q z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ (Matrix.norm_apply_le_frobenius_norm A q z).trans_eq (one_mul _).symm

private lemma norm_mul_conjTranspose_apply_le {m p : ℕ}
    (A B : Matrix (Fin m) (Fin p) ℂ) (q z : Fin m) :
    ‖(A * Bᴴ) q z‖ ≤ ‖A‖ * ‖B‖ :=
  (Matrix.norm_apply_le_frobenius_norm _ q z).trans
    ((frobenius_norm_mul_le _ _).trans_eq (by rw [frobenius_norm_conjTranspose]))

private lemma frobenius_norm_sq_eq_sum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖A‖ ^ 2 = ∑ q : Fin m, ∑ z : Fin m, ‖A q z‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq]

private lemma frobenius_norm_le_sum_norm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖A‖ ≤ ∑ q : Fin m, ∑ z : Fin m, ‖A q z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum]
  have h1 (q : Fin m) : ∑ z : Fin m, ‖A q z‖ ^ 2 ≤ (∑ z : Fin m, ‖A q z‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  calc ∑ q : Fin m, ∑ z : Fin m, ‖A q z‖ ^ 2
      ≤ ∑ q : Fin m, (∑ z : Fin m, ‖A q z‖) ^ 2 := Finset.sum_le_sum fun q _ ↦ h1 q
    _ ≤ (∑ q : Fin m, ∑ z : Fin m, ‖A q z‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private lemma memLp_norm_matrix_of_entries
    (A : Ω → Matrix (Fin m) (Fin m) ℂ) (hA : ∀ q z, MemLp (fun ω ↦ A ω q z) 2 P) :
    MemLp (fun ω ↦ ‖A ω‖) 2 P := by
  have hnorm_eq : (fun ω ↦ ‖A ω‖) =
      fun ω ↦ Real.sqrt (∑ q : Fin m, ∑ z : Fin m, ‖A ω q z‖ ^ 2) :=
    funext fun ω ↦ by rw [← frobenius_norm_sq_eq_sum, Real.sqrt_sq (norm_nonneg _)]
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖A ω‖) P := by
    rw [hnorm_eq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun q _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun z _ ↦
          (hA q z).norm.aestronglyMeasurable.pow 2)
  have hsum : MemLp (fun ω ↦ ∑ q : Fin m, ∑ z : Fin m, ‖A ω q z‖) 2 P :=
    memLp_finsetSum Finset.univ fun q _ ↦ memLp_finsetSum Finset.univ fun z _ ↦ (hA q z).norm
  refine hsum.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact frobenius_norm_le_sum_norm (A ω)

private lemma memLp_linearField_mul_conj [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e)
    (t k : Fin d → ℤ) (q z : Fin m) :
    MemLp (fun ω ↦ complexLinearField M e (t + k) ω q *
      conj (complexLinearField M e t ω z)) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have h1 := complexLinearField_memLp_four hM he.isCircularWhiteNoiseL4 (t + k) q
  have h2 := Complex.conjCLE.toContinuousLinearMap.comp_memLp'
    (complexLinearField_memLp_four hM he.isCircularWhiteNoiseL4 t z)
  exact h1.fun_mul h2

private lemma memLp_complexUnbiasedSampleCov_entry [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e)
    (N : ℕ) (k : Fin d → ℤ) (q z : Fin m) :
    MemLp (fun ω ↦ complexUnbiasedSampleCov (complexLinearField M e) N k ω q z) 2 P := by
  simp_rw [complexUnbiasedSampleCov_apply]
  exact (memLp_finsetSum (xiSet d N k) fun t _ ↦
    memLp_linearField_mul_conj hM he t k q z).const_mul _

private lemma memLp_complexBiasedSampleCov_entry [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e)
    (N : ℕ) (k : Fin d → ℤ) (q z : Fin m) :
    MemLp (fun ω ↦ complexBiasedSampleCov (complexLinearField M e) N k ω q z) 2 P := by
  simp_rw [complexBiasedSampleCov_apply]
  exact (memLp_finsetSum (xiSet d N k) fun t _ ↦
    memLp_linearField_mul_conj hM he t k q z).const_mul _

private lemma memLp_norm_sub_complexUnbiasedSampleCov [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e)
    (N : ℕ) (k : Fin d → ℤ) :
    MemLp (fun ω ↦ ‖complexCovLag M k -
      complexUnbiasedSampleCov (complexLinearField M e) N k ω‖) 2 P :=
  memLp_norm_matrix_of_entries _ fun q z ↦
    (memLp_const (complexCovLag M k q z)).sub
      (memLp_complexUnbiasedSampleCov_entry hM he N k q z)

private lemma memLp_norm_sub_complexBiasedSampleCov [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e)
    (N : ℕ) (k : Fin d → ℤ) :
    MemLp (fun ω ↦ ‖complexCovLag M k -
      complexBiasedSampleCov (complexLinearField M e) N k ω‖) 2 P :=
  memLp_norm_matrix_of_entries _ fun q z ↦
    (memLp_const (complexCovLag M k q z)).sub
      (memLp_complexBiasedSampleCov_entry hM he N k q z)

private abbrev QuadIdx (d : ℕ) :=
  (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ)

private noncomputable def quadLinearTerm {d m p : ℕ} {Ω : Type*}
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ) (e : (Fin d → ℤ) → Ω → Fin p → ℂ)
    (t₁ t₂ k : Fin d → ℤ) (q z : Fin m) (σ : QuadIdx d) (ω : Ω) : ℂ :=
  (M σ.1 *ᵥ e (t₁ + k - σ.1) ω) q *
    conj ((M σ.2.1 *ᵥ e (t₁ - σ.2.1) ω) z) *
    conj ((M σ.2.2.1 *ᵥ e (t₂ + k - σ.2.2.1) ω) q) *
    (M σ.2.2.2 *ᵥ e (t₂ - σ.2.2.2) ω) z

private lemma four_mul_le_pow_four_div_four {a b c d' : ℝ} :
    a * b * c * d' ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d' ^ 4) / 4 := by
  have h1 : 0 ≤ (a ^ 2 - b ^ 2) ^ 2 + (c ^ 2 - d' ^ 2) ^ 2 + 2 * (a * b - c * d') ^ 2 := by
    positivity
  linarith [show a ^ 4 + b ^ 4 + c ^ 4 + d' ^ 4 - 4 * (a * b * c * d') =
    (a ^ 2 - b ^ 2) ^ 2 + (c ^ 2 - d' ^ 2) ^ 2 + 2 * (a * b - c * d') ^ 2 by ring]

private lemma finset_sum_mul4 {ι R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R]
    (a b c d' : ι → R) :
    (∑ i : ι, a i) * (∑ j : ι, b j) * (∑ h : ι, c h) * (∑ l : ι, d' l) =
      ∑ i : ι, ∑ j : ι, ∑ h : ι, ∑ l : ι, a i * b j * c h * d' l := by
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc (∑ l : ι, ∑ h : ι, ∑ j : ι, a i * b j * c h * d' l)
      = ∑ h : ι, ∑ l : ι, ∑ j : ι, a i * b j * c h * d' l := Finset.sum_comm
    _ = ∑ h : ι, ∑ j : ι, ∑ l : ι, a i * b j * c h * d' l :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : ι, ∑ h : ι, ∑ l : ι, a i * b j * c h * d' l := Finset.sum_comm

private lemma integral_sum4 {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ι → ι → ι → ι → Ω → E)
    (hg : ∀ i j h l, Integrable (g i j h l) P) :
    ∫ ω, (∑ i : ι, ∑ j : ι, ∑ h : ι, ∑ l : ι, g i j h l ω) ∂P =
      ∑ i : ι, ∑ j : ι, ∑ h : ι, ∑ l : ι, ∫ ω, g i j h l ω ∂P := by
  have hi1 (i j h) : Integrable (fun ω ↦ ∑ l, g i j h l ω) P :=
    integrable_finsetSum Finset.univ fun l _ ↦ hg i j h l
  have hi2 (i j) : Integrable (fun ω ↦ ∑ h, ∑ l, g i j h l ω) P :=
    integrable_finsetSum Finset.univ fun h _ ↦ hi1 i j h
  have hi3 (i) : Integrable (fun ω ↦ ∑ j, ∑ h, ∑ l, g i j h l ω) P :=
    integrable_finsetSum Finset.univ fun j _ ↦ hi2 i j
  rw [integral_finsetSum Finset.univ fun i _ ↦ hi3 i]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hi2 _ j,
    integral_finsetSum Finset.univ fun h _ ↦ hi1 _ _ h,
    integral_finsetSum Finset.univ fun l _ ↦ hg _ _ _ l]

private lemma integrable_quadLinearTerm [IsProbabilityMeasure P]
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e)
    (t₁ t₂ k : Fin d → ℤ) (q z : Fin m) (σ : QuadIdx d) :
    Integrable (quadLinearTerm M e t₁ t₂ k q z σ) P := by
  have h4 := he.isCircularWhiteNoiseL4
  have h1 := memLp_linear_term M h4 (t₁ + k) σ.1 q
  have h2 := Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_linear_term M h4 t₁ σ.2.1 z)
  have h3 := Complex.conjCLE.toContinuousLinearMap.comp_memLp'
    (memLp_linear_term M h4 (t₂ + k) σ.2.2.1 q)
  have h4' := memLp_linear_term M h4 t₂ σ.2.2.2 z
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have h12 : MemLp (fun ω ↦ (M σ.1 *ᵥ e (t₁ + k - σ.1) ω) q *
      conj ((M σ.2.1 *ᵥ e (t₁ - σ.2.1) ω) z)) 2 P := h1.fun_mul h2
  have h34 : MemLp (fun ω ↦ conj ((M σ.2.2.1 *ᵥ e (t₂ + k - σ.2.2.1) ω) q) *
      (M σ.2.2.2 *ᵥ e (t₂ - σ.2.2.2) ω) z) 2 P := h3.fun_mul h4'
  have : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hall : MemLp (quadLinearTerm M e t₁ t₂ k q z σ) 1 P :=
    (h12.fun_mul (r := 1) h34).ae_eq (ae_of_all _ fun _ ↦ by dsimp [quadLinearTerm]; ring)
  exact hall.integrable le_rfl

private lemma lintegral_enorm_quadLinearTerm_le [IsProbabilityMeasure P]
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e)
    (t₁ t₂ k : Fin d → ℤ) (q z : Fin m) (σ : QuadIdx d) :
    ∫⁻ ω, ‖quadLinearTerm M e t₁ t₂ k q z σ ω‖ₑ ∂P ≤
      ENNReal.ofReal (2 * (p : ℝ) ^ 4 * (‖M σ.1‖ * ‖M σ.2.1‖ * ‖M σ.2.2.1‖ * ‖M σ.2.2.2‖)) := by
  let Mprod : ℝ := ‖M σ.1‖ * ‖M σ.2.1‖ * ‖M σ.2.2.1‖ * ‖M σ.2.2.2‖
  let g4 (s : Fin d → ℤ) (r : Fin p) (ω : Ω) : ℝ := ‖e s ω r‖ ^ 4
  let term (i j h l : Fin p) (ω : Ω) : ℝ :=
    Mprod * ((g4 (t₁ + k - σ.1) i ω + g4 (t₁ - σ.2.1) j ω +
      g4 (t₂ + k - σ.2.2.1) h ω + g4 (t₂ - σ.2.2.2) l ω) / 4)
  have hint_g4 (s : Fin d → ℤ) (r : Fin p) : Integrable (g4 s r) P :=
    (he.memLp_four s r).integrable_norm_pow'
  have hint_term (i j h l : Fin p) : Integrable (term i j h l) P :=
    (((((hint_g4 _ i).add (hint_g4 _ j)).add (hint_g4 _ h)).add
      (hint_g4 _ l)).div_const 4).const_mul Mprod
  refine lintegral_enorm_le_of_integrable (integrable_quadLinearTerm M he t₁ t₂ k q z σ)
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun h _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
        hint_term i j h l) (fun ω ↦ ?_) ?_
  · simp only [quadLinearTerm, term, norm_mul, RCLike.norm_conj, Matrix.mulVec, dotProduct]
    have hmul : (‖∑ i : Fin p, M σ.1 q i * e (t₁ + k - σ.1) ω i‖ *
        ‖∑ j : Fin p, M σ.2.1 z j * e (t₁ - σ.2.1) ω j‖ *
        ‖∑ h : Fin p, M σ.2.2.1 q h * e (t₂ + k - σ.2.2.1) ω h‖ *
        ‖∑ l : Fin p, M σ.2.2.2 z l * e (t₂ - σ.2.2.2) ω l‖) ≤
        (∑ i : Fin p, ‖M σ.1 q i * e (t₁ + k - σ.1) ω i‖) *
        (∑ j : Fin p, ‖M σ.2.1 z j * e (t₁ - σ.2.1) ω j‖) *
        (∑ h : Fin p, ‖M σ.2.2.1 q h * e (t₂ + k - σ.2.2.1) ω h‖) *
        (∑ l : Fin p, ‖M σ.2.2.2 z l * e (t₂ - σ.2.2.2) ω l‖) := by
      gcongr <;> exact norm_sum_le _ _
    refine hmul.trans ?_
    rw [finset_sum_mul4]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    simp only [norm_mul]
    have hmprod : ‖M σ.1 q i‖ * ‖M σ.2.1 z j‖ * ‖M σ.2.2.1 q h‖ * ‖M σ.2.2.2 z l‖ ≤ Mprod := by
      dsimp [Mprod]
      gcongr <;> exact Matrix.norm_apply_le_frobenius_norm _ _ _
    calc ‖M σ.1 q i‖ * ‖e (t₁ + k - σ.1) ω i‖ *
          (‖M σ.2.1 z j‖ * ‖e (t₁ - σ.2.1) ω j‖) *
          (‖M σ.2.2.1 q h‖ * ‖e (t₂ + k - σ.2.2.1) ω h‖) *
          (‖M σ.2.2.2 z l‖ * ‖e (t₂ - σ.2.2.2) ω l‖)
        = (‖M σ.1 q i‖ * ‖M σ.2.1 z j‖ * ‖M σ.2.2.1 q h‖ * ‖M σ.2.2.2 z l‖) *
            (‖e (t₁ + k - σ.1) ω i‖ * ‖e (t₁ - σ.2.1) ω j‖ *
              ‖e (t₂ + k - σ.2.2.1) ω h‖ * ‖e (t₂ - σ.2.2.2) ω l‖) := by ring
      _ ≤ Mprod * ((g4 (t₁ + k - σ.1) i ω + g4 (t₁ - σ.2.1) j ω +
            g4 (t₂ + k - σ.2.2.1) h ω + g4 (t₂ - σ.2.2.2) l ω) / 4) :=
          mul_le_mul hmprod four_mul_le_pow_four_div_four (by positivity) (by positivity)
  · have heval (i j h l : Fin p) : ∫ ω, term i j h l ω ∂P = 2 * Mprod := by
      have h12 : Integrable (fun ω ↦ g4 (t₁ + k - σ.1) i ω + g4 (t₁ - σ.2.1) j ω) P :=
        (hint_g4 _ i).add (hint_g4 _ j)
      have h123 : Integrable (fun ω ↦
          g4 (t₁ + k - σ.1) i ω + g4 (t₁ - σ.2.1) j ω + g4 (t₂ + k - σ.2.2.1) h ω) P :=
        h12.add (hint_g4 _ h)
      dsimp [term]
      rw [integral_const_mul, integral_div, integral_add h123 (hint_g4 _ l),
        integral_add h12 (hint_g4 _ h), integral_add (hint_g4 _ i) (hint_g4 _ j)]
      simp only [g4, he.integral_norm_pow_four_eq_two]; ring
    rw [integral_sum4 term hint_term]
    simp only [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Mprod]
    ring

private lemma summable_quad_norm {d m p : ℕ}
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M) :
    Summable fun σ : QuadIdx d ↦ ‖M σ.1‖ * ‖M σ.2.1‖ * ‖M σ.2.2.1‖ * ‖M σ.2.2.2‖ := by
  have h1 := isBIBOStable_iff.mp hM
  have h2 := h1.mul_of_nonneg h1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have h3 := h1.mul_of_nonneg h2 (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity)
  have h4 := h1.mul_of_nonneg h3 (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity)
  exact h4.congr fun σ ↦ by ring

private lemma tsum_quad_norm {d m p : ℕ}
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M) :
    (∑' σ : QuadIdx d, ‖M σ.1‖ * ‖M σ.2.1‖ * ‖M σ.2.2.1‖ * ‖M σ.2.2.2‖) =
      (∑' s : Fin d → ℤ, ‖M s‖) ^ 4 := by
  have h1 := isBIBOStable_iff.mp hM
  have h2 := h1.mul_of_nonneg h1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have h3 := h1.mul_of_nonneg h2 (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity)
  have h4 := h1.mul_of_nonneg h3 (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity)
  calc (∑' σ : QuadIdx d, ‖M σ.1‖ * ‖M σ.2.1‖ * ‖M σ.2.2.1‖ * ‖M σ.2.2.2‖)
      = ∑' σ : QuadIdx d, ‖M σ.1‖ * (‖M σ.2.1‖ * (‖M σ.2.2.1‖ * ‖M σ.2.2.2‖)) :=
          tsum_congr fun σ ↦ by ring
    _ = (∑' s, ‖M s‖) * ∑' τ : (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ),
          ‖M τ.1‖ * (‖M τ.2.1‖ * ‖M τ.2.2‖) := (h1.tsum_mul_tsum h3 h4).symm
    _ = (∑' s, ‖M s‖) * ((∑' s, ‖M s‖) * ∑' ρ : (Fin d → ℤ) × (Fin d → ℤ),
          ‖M ρ.1‖ * ‖M ρ.2‖) := by rw [(h1.tsum_mul_tsum h2 h3).symm]
    _ = (∑' s, ‖M s‖) * ((∑' s, ‖M s‖) * ((∑' s, ‖M s‖) * (∑' s, ‖M s‖))) := by
          rw [(h1.tsum_mul_tsum h1 h2).symm]
    _ = (∑' s : Fin d → ℤ, ‖M s‖) ^ 4 := by ring

private lemma ae_prod_quadLinearTerm [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e)
    (t₁ t₂ k : Fin d → ℤ) (q z : Fin m) :
    (fun ω ↦ (complexLinearField M e (t₁ + k) ω q *
        conj (complexLinearField M e t₁ ω z)) *
      (conj (complexLinearField M e (t₂ + k) ω q) *
        complexLinearField M e t₂ ω z)) =ᵐ[P]
      fun ω ↦ ∑' σ : QuadIdx d, quadLinearTerm M e t₁ t₂ k q z σ ω := by
  have h4 := he.isCircularWhiteNoiseL4
  filter_upwards [ae_summable_norm_linear_term hM h4 (t₁ + k) q,
    ae_summable_norm_linear_term hM h4 t₁ z,
    ae_summable_norm_linear_term hM h4 (t₂ + k) q,
    ae_summable_norm_linear_term hM h4 t₂ z] with ω hs1 hs2 hs3 hs4
  have hs2' : Summable fun σ : Fin d → ℤ ↦ ‖conj ((M σ *ᵥ e (t₁ - σ) ω) z)‖ := by
    simpa only [RCLike.norm_conj] using hs2
  have hs3' : Summable fun σ : Fin d → ℤ ↦ ‖conj ((M σ *ᵥ e (t₂ + k - σ) ω) q)‖ := by
    simpa only [RCLike.norm_conj] using hs3
  have hs34_norm : Summable fun ρ : (Fin d → ℤ) × (Fin d → ℤ) ↦
      ‖conj ((M ρ.1 *ᵥ e (t₂ + k - ρ.1) ω) q) * (M ρ.2 *ᵥ e (t₂ - ρ.2) ω) z‖ := by
    simp_rw [norm_mul]
    exact hs3'.mul_of_nonneg hs4 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hs234_norm : Summable fun τ : (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ) ↦
      ‖conj ((M τ.1 *ᵥ e (t₁ - τ.1) ω) z) *
        (conj ((M τ.2.1 *ᵥ e (t₂ + k - τ.2.1) ω) q) *
          (M τ.2.2 *ᵥ e (t₂ - τ.2.2) ω) z)‖ := by
    rw [show (fun τ : (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ) ↦
        ‖conj ((M τ.1 *ᵥ e (t₁ - τ.1) ω) z) *
          (conj ((M τ.2.1 *ᵥ e (t₂ + k - τ.2.1) ω) q) *
            (M τ.2.2 *ᵥ e (t₂ - τ.2.2) ω) z)‖) =
        fun τ ↦ ‖conj ((M τ.1 *ᵥ e (t₁ - τ.1) ω) z)‖ *
          ‖conj ((M τ.2.1 *ᵥ e (t₂ + k - τ.2.1) ω) q) *
            (M τ.2.2 *ᵥ e (t₂ - τ.2.2) ω) z‖ from funext fun _ ↦ norm_mul _ _]
    exact hs2'.mul_of_nonneg hs34_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  simp only [complexLinearField_apply]
  have hconj1 : conj (∑' σ : Fin d → ℤ, (M σ *ᵥ e (t₁ - σ) ω) z) =
      ∑' σ : Fin d → ℤ, conj ((M σ *ᵥ e (t₁ - σ) ω) z) := Complex.conjCLE.map_tsum
  have hconj2 : conj (∑' σ : Fin d → ℤ, (M σ *ᵥ e (t₂ + k - σ) ω) q) =
      ∑' σ : Fin d → ℤ, conj ((M σ *ᵥ e (t₂ + k - σ) ω) q) := Complex.conjCLE.map_tsum
  rw [hconj1, hconj2,
    _root_.tsum_mul_tsum_of_summable_norm hs3' hs4, mul_assoc,
    _root_.tsum_mul_tsum_of_summable_norm hs2' hs34_norm,
    _root_.tsum_mul_tsum_of_summable_norm hs1 hs234_norm]
  exact tsum_congr fun σ ↦ by simp only [quadLinearTerm, mul_assoc]

private lemma integral_quadLinearTerm [IsProbabilityMeasure P]
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e)
    (t₁ t₂ k : Fin d → ℤ) (q z : Fin m) (σ : QuadIdx d) :
    ∫ ω, quadLinearTerm M e t₁ t₂ k q z σ ω ∂P =
      (if σ.1 = σ.2.1 + k ∧ σ.2.2.1 = σ.2.2.2 + k then
        (M (σ.2.1 + k) * (M σ.2.1)ᴴ) q z *
          conj ((M (σ.2.2.2 + k) * (M σ.2.2.2)ᴴ) q z) else 0) +
      (if σ.2.2.1 = σ.1 + (t₂ - t₁) ∧ σ.2.2.2 = σ.2.1 + (t₂ - t₁) then
        (M σ.1 * (M σ.2.2.1)ᴴ) q q *
          conj ((M σ.2.1 * (M σ.2.2.2)ᴴ) z z) else 0) := by
  let coeff (i j h l : Fin p) : ℂ :=
    M σ.1 q i * conj (M σ.2.1 z j) * conj (M σ.2.2.1 q h) * M σ.2.2.2 z l
  let eprod (i j h l : Fin p) (ω : Ω) : ℂ :=
    e (t₁ + k - σ.1) ω i * conj (e (t₁ - σ.2.1) ω j) *
      conj (e (t₂ + k - σ.2.2.1) ω h) * e (t₂ - σ.2.2.2) ω l
  have hexp (ω : Ω) : quadLinearTerm M e t₁ t₂ k q z σ ω =
      ∑ i : Fin p, ∑ j : Fin p, ∑ h : Fin p, ∑ l : Fin p, coeff i j h l * eprod i j h l ω := by
    simp only [quadLinearTerm, coeff, eprod, Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [finset_sum_mul4]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hint_e (i j h l : Fin p) : Integrable (eprod i j h l) P := by
    have m1 := he.memLp_four (t₁ + k - σ.1) i
    have m2 := Complex.conjCLE.toContinuousLinearMap.comp_memLp' (he.memLp_four (t₁ - σ.2.1) j)
    have m3 := Complex.conjCLE.toContinuousLinearMap.comp_memLp'
      (he.memLp_four (t₂ + k - σ.2.2.1) h)
    have m4 := he.memLp_four (t₂ - σ.2.2.2) l
    have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    have m12 : MemLp (fun ω ↦ e (t₁ + k - σ.1) ω i * conj (e (t₁ - σ.2.1) ω j)) 2 P :=
      m1.fun_mul m2
    have m34 : MemLp (fun ω ↦ conj (e (t₂ + k - σ.2.2.1) ω h) * e (t₂ - σ.2.2.2) ω l) 2 P :=
      m3.fun_mul m4
    have : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
    have m1234 : MemLp (eprod i j h l) 1 P := by
      simpa only [eprod, mul_assoc] using m12.fun_mul m34
    exact m1234.integrable le_rfl
  simp_rw [hexp]
  rw [integral_sum4 (fun i j h l ω ↦ coeff i j h l * eprod i j h l ω)
    fun i j h l ↦ (hint_e i j h l).const_mul _]
  have hint_wick (i j h l : Fin p) :
      ∫ ω, coeff i j h l * eprod i j h l ω ∂P =
        coeff i j h l *
          ((if (t₁ + k - σ.1, i) = (t₁ - σ.2.1, j) then 1 else 0) *
            (if (t₂ + k - σ.2.2.1, h) = (t₂ - σ.2.2.2, l) then 1 else 0) +
          (if (t₁ + k - σ.1, i) = (t₂ + k - σ.2.2.1, h) then 1 else 0) *
            (if (t₁ - σ.2.1, j) = (t₂ - σ.2.2.2, l) then 1 else 0)) := by
    rw [integral_const_mul]
    exact congrArg (coeff i j h l * ·)
      (he.integral_mul_conj_mul_conj_mul
        (t₁ + k - σ.1, i) (t₁ - σ.2.1, j) (t₂ + k - σ.2.2.1, h) (t₂ - σ.2.2.2, l))
  simp_rw [hint_wick]
  have hpair1 (i j : Fin p) :
      ((t₁ + k - σ.1, i) = (t₁ - σ.2.1, j)) ↔ (σ.1 = σ.2.1 + k ∧ i = j) := by
    simp only [Prod.mk.injEq, and_congr_left_iff]
    refine fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]; abel_nf⟩
    have hsub := congrArg (fun x ↦ x + σ.1 + σ.2.1 - t₁) h
    abel_nf at hsub ⊢; exact hsub.symm
  have hpair2 (h l : Fin p) :
      ((t₂ + k - σ.2.2.1, h) = (t₂ - σ.2.2.2, l)) ↔ (σ.2.2.1 = σ.2.2.2 + k ∧ h = l) := by
    simp only [Prod.mk.injEq, and_congr_left_iff]
    refine fun _ ↦ ⟨fun h' ↦ ?_, fun h' ↦ by rw [h']; abel_nf⟩
    have hsub := congrArg (fun x ↦ x + σ.2.2.1 + σ.2.2.2 - t₂) h'
    abel_nf at hsub ⊢; exact hsub.symm
  have hpair3 (i h : Fin p) :
      ((t₁ + k - σ.1, i) = (t₂ + k - σ.2.2.1, h)) ↔
        (σ.2.2.1 = σ.1 + (t₂ - t₁) ∧ i = h) := by
    simp only [Prod.mk.injEq, and_congr_left_iff]
    refine fun _ ↦ ⟨fun h' ↦ ?_, fun h' ↦ by rw [h']; abel_nf⟩
    have hsub := congrArg (fun x ↦ x + σ.1 + σ.2.2.1 - t₁ - k) h'
    abel_nf at hsub ⊢; exact hsub
  have hpair4 (j l : Fin p) :
      ((t₁ - σ.2.1, j) = (t₂ - σ.2.2.2, l)) ↔
        (σ.2.2.2 = σ.2.1 + (t₂ - t₁) ∧ j = l) := by
    simp only [Prod.mk.injEq, and_congr_left_iff]
    refine fun _ ↦ ⟨fun h' ↦ ?_, fun h' ↦ by rw [h']; abel_nf⟩
    have hsub := congrArg (fun x ↦ x + σ.2.1 + σ.2.2.2 - t₁) h'
    abel_nf at hsub ⊢; exact hsub
  simp_rw [hpair1, hpair2, hpair3, hpair4, mul_add, Finset.sum_add_distrib]
  congr 1
  · by_cases hA : σ.1 = σ.2.1 + k ∧ σ.2.2.1 = σ.2.2.2 + k
    · simp only [coeff, hA.1, hA.2, true_and, ↓reduceIte, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ]
      have hlhs : (∑ i : Fin p, ∑ j : Fin p, ∑ x : Fin p,
            if i = j then M (σ.2.1 + k) q i * conj (M σ.2.1 z j) *
              conj (M (σ.2.2.2 + k) q x) * M σ.2.2.2 z x else 0) =
          ∑ x : Fin p, ∑ i : Fin p, M (σ.2.1 + k) q i * conj (M σ.2.1 z i) *
            conj (M (σ.2.2.2 + k) q x) * M σ.2.2.2 z x :=
        (Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]; simp).trans Finset.sum_comm
      rw [hlhs]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        map_sum, map_mul, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA]
      by_cases hA1 : σ.1 = σ.2.1 + k
      · simp [hA1, show σ.2.2.1 ≠ σ.2.2.2 + k from fun h ↦ hA ⟨hA1, h⟩]
      · simp [hA1]
  · by_cases hB : σ.2.2.1 = σ.1 + (t₂ - t₁) ∧ σ.2.2.2 = σ.2.1 + (t₂ - t₁)
    · simp only [coeff, hB.1, hB.2, true_and, ↓reduceIte, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ]
      rw [Finset.sum_comm]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        map_sum, map_mul, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hB]
      by_cases hB1 : σ.2.2.1 = σ.1 + (t₂ - t₁)
      · have hB2 : σ.2.2.2 ≠ σ.2.1 + (t₂ - t₁) := fun h ↦ hB ⟨hB1, h⟩
        simp [hB1, hB2]
      · simp [hB1]

attribute [irreducible] quadLinearTerm

private lemma tsum_quad_contraction1 {d m p : ℕ}
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    (k : Fin d → ℤ) (q z : Fin m) :
    (∑' σ : QuadIdx d,
      if σ.1 = σ.2.1 + k ∧ σ.2.2.1 = σ.2.2.2 + k then
        (M (σ.2.1 + k) * (M σ.2.1)ᴴ) q z *
          conj ((M (σ.2.2.2 + k) * (M σ.2.2.2)ᴴ) q z) else 0) =
      complexCovLag M k q z * conj (complexCovLag M k q z) := by
  let f (s : Fin d → ℤ) : ℂ := (M (s + k) * (M s)ᴴ) q z
  have hf_norm : Summable fun s : Fin d → ℤ ↦ ‖f s‖ := by
    have h1 := isBIBOStable_iff.mp hM
    refine ((h1.comp_injective (add_left_injective k)).mul_right
      (∑' u : Fin d → ℤ, ‖M u‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    exact (norm_mul_conjTranspose_apply_le _ _ q z).trans
      (mul_le_mul_of_nonneg_left (h1.le_tsum s fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
  have hf_conj_norm : Summable fun s : Fin d → ℤ ↦ ‖conj (f s)‖ := by
    simpa only [RCLike.norm_conj] using hf_norm
  have hbij :
      (∑' σ : QuadIdx d,
        if σ.1 = σ.2.1 + k ∧ σ.2.2.1 = σ.2.2.2 + k then f σ.2.1 * conj (f σ.2.2.2) else 0) =
        ∑' ab : (Fin d → ℤ) × (Fin d → ℤ), f ab.1 * conj (f ab.2) := by
    refine tsum_eq_tsum_of_ne_zero_bij
      (f := fun σ : QuadIdx d ↦
        if σ.1 = σ.2.1 + k ∧ σ.2.2.1 = σ.2.2.2 + k then f σ.2.1 * conj (f σ.2.2.2) else 0)
      (g := fun ab : (Fin d → ℤ) × (Fin d → ℤ) ↦ f ab.1 * conj (f ab.2))
      (fun ab ↦ (ab.1.1 + k, ab.1.1, ab.1.2 + k, ab.1.2))
      (fun a b h ↦ by
        have h' := Prod.mk.inj h
        exact Subtype.ext (Prod.ext (Prod.mk.inj h'.2).1 (Prod.mk.inj (Prod.mk.inj h'.2).2).2))
      ?_ (fun _ ↦ by simp)
    rintro ⟨s₁, s₂, s₃, s₄⟩ hne
    by_cases hcond : s₁ = s₂ + k ∧ s₃ = s₄ + k
    · refine ⟨⟨(s₂, s₄), by simpa [hcond] using hne⟩, ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [hcond.1, hcond.2]
    · simp [hcond] at hne
  rw [hbij, ← _root_.tsum_mul_tsum_of_summable_norm hf_norm hf_conj_norm]
  congr 1
  exact Complex.conjCLE.map_tsum.symm

private lemma sum_finset_ite_unique_le {α : Type*} (S : Finset α)
    {P : α → Prop} [DecidablePred P] (huniq : ∀ x y, P x → P y → x = y)
    {c : ℝ} (hc : 0 ≤ c) :
    (∑ x ∈ S, if P x then c else 0) ≤ c := by
  classical
  by_cases hex : ∃ x ∈ S, P x
  · rcases hex with ⟨x₀, hx₀S, hx₀P⟩
    rw [Finset.sum_eq_single x₀]
    · simp [hx₀P]
    · intro x _ hne
      exact ite_eq_right_iff.mpr fun hP ↦ absurd (huniq x x₀ hP hx₀P) hne
    · intro hnot; exact absurd hx₀S hnot
  · push Not at hex
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hex x hx),
      Finset.sum_const_zero]
    exact hc

private lemma sum_xiSet_tsum_quad_contraction2_norm_le {d m p : ℕ}
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    (N : ℕ) (k t₁ : Fin d → ℤ) (q z : Fin m) :
    ‖∑ t₂ ∈ xiSet d N k, ∑' σ : QuadIdx d,
        if σ.2.2.1 = σ.1 + (t₂ - t₁) ∧ σ.2.2.2 = σ.2.1 + (t₂ - t₁) then
          (M σ.1 * (M σ.2.2.1)ᴴ) q q *
            conj ((M σ.2.1 * (M σ.2.2.2)ᴴ) z z) else 0‖ ≤
      (∑' s : Fin d → ℤ, ‖M s‖) ^ 4 := by
  let term2 (t₂ : Fin d → ℤ) (σ : QuadIdx d) : ℂ :=
    if σ.2.2.1 = σ.1 + (t₂ - t₁) ∧ σ.2.2.2 = σ.2.1 + (t₂ - t₁) then
      (M σ.1 * (M σ.2.2.1)ᴴ) q q * conj ((M σ.2.1 * (M σ.2.2.2)ᴴ) z z) else 0
  let bound2 (t₂ : Fin d → ℤ) (σ : QuadIdx d) : ℝ :=
    if σ.2.2.1 = σ.1 + (t₂ - t₁) ∧ σ.2.2.2 = σ.2.1 + (t₂ - t₁) then
      ‖M σ.1‖ * ‖M σ.2.1‖ * ‖M σ.2.2.1‖ * ‖M σ.2.2.2‖ else 0
  have hnorm_le (t₂ : Fin d → ℤ) (σ : QuadIdx d) : ‖term2 t₂ σ‖ ≤ bound2 t₂ σ := by
    dsimp [term2, bound2]
    split_ifs with hcond
    · rw [norm_mul, RCLike.norm_conj]
      calc ‖(M σ.1 * (M σ.2.2.1)ᴴ) q q‖ * ‖(M σ.2.1 * (M σ.2.2.2)ᴴ) z z‖
          ≤ (‖M σ.1‖ * ‖M σ.2.2.1‖) * (‖M σ.2.1‖ * ‖M σ.2.2.2‖) :=
            mul_le_mul (norm_mul_conjTranspose_apply_le _ _ q q)
              (norm_mul_conjTranspose_apply_le _ _ z z) (norm_nonneg _) (by positivity)
        _ = ‖M σ.1‖ * ‖M σ.2.1‖ * ‖M σ.2.2.1‖ * ‖M σ.2.2.2‖ := by ring
    · simp
  have hsum_b (t₂ : Fin d → ℤ) : Summable (bound2 t₂) :=
    (summable_quad_norm hM).of_nonneg_of_le (fun σ ↦ by dsimp [bound2]; split_ifs <;> positivity)
      fun σ ↦ by dsimp [bound2]; split_ifs <;> [exact le_rfl; positivity]
  have hsum_t (t₂ : Fin d → ℤ) : Summable (term2 t₂) :=
    ((hsum_b t₂).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hnorm_le t₂)).of_norm
  have hinner (σ : QuadIdx d) :
      (∑ t₂ ∈ xiSet d N k, bound2 t₂ σ) ≤ ‖M σ.1‖ * ‖M σ.2.1‖ * ‖M σ.2.2.1‖ * ‖M σ.2.2.2‖ := by
    refine sum_finset_ite_unique_le (xiSet d N k) (fun a b ha hb ↦ ?_) (by positivity)
    exact sub_left_inj.mp (add_left_cancel (ha.1.symm.trans hb.1))
  have hswap : (∑ t₂ ∈ xiSet d N k, ∑' σ : QuadIdx d, bound2 t₂ σ) =
      ∑' σ : QuadIdx d, ∑ t₂ ∈ xiSet d N k, bound2 t₂ σ :=
    (Summable.tsum_finsetSum fun t₂ _ ↦ hsum_b t₂).symm
  have hsum_outer : Summable fun σ : QuadIdx d ↦ ∑ t₂ ∈ xiSet d N k, bound2 t₂ σ :=
    summable_sum fun t₂ _ ↦ hsum_b t₂
  calc ‖∑ t₂ ∈ xiSet d N k, ∑' σ : QuadIdx d, term2 t₂ σ‖
      ≤ ∑ t₂ ∈ xiSet d N k, ‖∑' σ : QuadIdx d, term2 t₂ σ‖ := norm_sum_le _ _
    _ ≤ ∑ t₂ ∈ xiSet d N k, ∑' σ : QuadIdx d, bound2 t₂ σ :=
        Finset.sum_le_sum fun t₂ _ ↦ (norm_tsum_le_tsum_norm (hsum_t t₂).norm).trans
          ((hsum_t t₂).norm.tsum_le_tsum (hnorm_le t₂) (hsum_b t₂))
    _ = ∑' σ : QuadIdx d, ∑ t₂ ∈ xiSet d N k, bound2 t₂ σ := hswap
    _ ≤ ∑' σ : QuadIdx d, ‖M σ.1‖ * ‖M σ.2.1‖ * ‖M σ.2.2.1‖ * ‖M σ.2.2.2‖ :=
        hsum_outer.tsum_le_tsum hinner (summable_quad_norm hM)
    _ = (∑' s : Fin d → ℤ, ‖M s‖) ^ 4 := tsum_quad_norm hM

private lemma summable_quad_contraction1 {d m p : ℕ}
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    (k : Fin d → ℤ) (q z : Fin m) :
    Summable fun σ : QuadIdx d ↦
      if σ.1 = σ.2.1 + k ∧ σ.2.2.1 = σ.2.2.2 + k then
        (M (σ.2.1 + k) * (M σ.2.1)ᴴ) q z *
          conj ((M (σ.2.2.2 + k) * (M σ.2.2.2)ᴴ) q z) else 0 := by
  refine ((summable_quad_norm hM).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun σ ↦ ?_).of_norm
  split_ifs with hcond
  · rw [norm_mul, RCLike.norm_conj, hcond.1, hcond.2]
    calc ‖(M (σ.2.1 + k) * (M σ.2.1)ᴴ) q z‖ * ‖(M (σ.2.2.2 + k) * (M σ.2.2.2)ᴴ) q z‖
        ≤ (‖M (σ.2.1 + k)‖ * ‖M σ.2.1‖) * (‖M (σ.2.2.2 + k)‖ * ‖M σ.2.2.2‖) :=
          mul_le_mul (norm_mul_conjTranspose_apply_le _ _ q z)
            (norm_mul_conjTranspose_apply_le _ _ q z) (norm_nonneg _) (by positivity)
      _ = ‖M (σ.2.1 + k)‖ * ‖M σ.2.1‖ * ‖M (σ.2.2.2 + k)‖ * ‖M σ.2.2.2‖ := by ring
  · rw [norm_zero]; positivity

private lemma summable_quad_contraction2 {d m p : ℕ}
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    (t₁ t₂ : Fin d → ℤ) (q z : Fin m) :
    Summable fun σ : QuadIdx d ↦
      if σ.2.2.1 = σ.1 + (t₂ - t₁) ∧ σ.2.2.2 = σ.2.1 + (t₂ - t₁) then
        (M σ.1 * (M σ.2.2.1)ᴴ) q q * conj ((M σ.2.1 * (M σ.2.2.2)ᴴ) z z) else 0 := by
  refine ((summable_quad_norm hM).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun σ ↦ ?_).of_norm
  split_ifs with hcond
  · rw [norm_mul, RCLike.norm_conj]
    calc ‖(M σ.1 * (M σ.2.2.1)ᴴ) q q‖ * ‖(M σ.2.1 * (M σ.2.2.2)ᴴ) z z‖
        ≤ (‖M σ.1‖ * ‖M σ.2.2.1‖) * (‖M σ.2.1‖ * ‖M σ.2.2.2‖) :=
          mul_le_mul (norm_mul_conjTranspose_apply_le _ _ q q)
            (norm_mul_conjTranspose_apply_le _ _ z z) (norm_nonneg _) (by positivity)
      _ = ‖M σ.1‖ * ‖M σ.2.1‖ * ‖M σ.2.2.1‖ * ‖M σ.2.2.2‖ := by ring
  · rw [norm_zero]; positivity

private lemma integral_quad_linearField_pair [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e)
    (t₁ t₂ k : Fin d → ℤ) (q z : Fin m) :
    ∫ ω, (complexLinearField M e (t₁ + k) ω q *
        conj (complexLinearField M e t₁ ω z)) *
      (conj (complexLinearField M e (t₂ + k) ω q) *
        complexLinearField M e t₂ ω z) ∂P =
      complexCovLag M k q z * conj (complexCovLag M k q z) +
        ∑' σ : QuadIdx d,
          if σ.2.2.1 = σ.1 + (t₂ - t₁) ∧ σ.2.2.2 = σ.2.1 + (t₂ - t₁) then
            (M σ.1 * (M σ.2.2.1)ᴴ) q q *
              conj ((M σ.2.1 * (M σ.2.2.2)ᴴ) z z) else 0 := by
  let g : QuadIdx d → Ω → ℂ := quadLinearTerm M e t₁ t₂ k q z
  have htsum_ne : ∑' σ : QuadIdx d, ∫⁻ ω, ‖g σ ω‖ₑ ∂P ≠ ⊤ := by
    have hsum_real : Summable fun σ : QuadIdx d ↦
        2 * (p : ℝ) ^ 4 * (‖M σ.1‖ * ‖M σ.2.1‖ * ‖M σ.2.2.1‖ * ‖M σ.2.2.2‖) :=
      (summable_quad_norm hM).mul_left (2 * (p : ℝ) ^ 4)
    have hle : ∑' σ : QuadIdx d, ∫⁻ ω, ‖g σ ω‖ₑ ∂P ≤
        ENNReal.ofReal (∑' σ : QuadIdx d,
          2 * (p : ℝ) ^ 4 * (‖M σ.1‖ * ‖M σ.2.1‖ * ‖M σ.2.2.1‖ * ‖M σ.2.2.2‖)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
      exact tsum_le_tsum fun σ ↦ lintegral_enorm_quadLinearTerm_le M he t₁ t₂ k q z σ
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [integral_congr_ae (ae_prod_quadLinearTerm hM he t₁ t₂ k q z),
    integral_tsum (f := g)
      (fun σ ↦ (integrable_quadLinearTerm M he t₁ t₂ k q z σ).aestronglyMeasurable) htsum_ne]
  simp_rw [g, integral_quadLinearTerm M he t₁ t₂ k q z]
  rw [(summable_quad_contraction1 hM k q z).tsum_add (summable_quad_contraction2 hM t₁ t₂ q z),
    tsum_quad_contraction1 hM k q z]

private lemma integral_norm_sq_complexUnbiasedSampleCov_entry_le [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e)
    {N : ℕ} {k : Fin d → ℤ} (hk : 0 < lagCount d N k) (q z : Fin m) :
    ∫ ω, ‖complexUnbiasedSampleCov (complexLinearField M e) N k ω q z‖ ^ 2 ∂P ≤
      ‖complexCovLag M k q z‖ ^ 2 +
        ((∑' s : Fin d → ℤ, ‖M s‖) ^ 4) / (lagCount d N k : ℝ) := by
  have hNk_pos : (0 : ℝ) < (lagCount d N k : ℝ) := Nat.cast_pos.mpr hk
  have hNk_ne : (lagCount d N k : ℝ) ≠ 0 := hNk_pos.ne'
  have hNkC_ne : (lagCount d N k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hint_entry : Integrable (fun ω ↦
      ‖complexUnbiasedSampleCov (complexLinearField M e) N k ω q z‖ ^ 2) P :=
    (memLp_complexUnbiasedSampleCov_entry hM he N k q z).integrable_norm_pow'
  have hpt_sq (ω : Ω) :
      Complex.ofRealCLM (‖complexUnbiasedSampleCov (complexLinearField M e) N k ω q z‖ ^ 2) =
        ((lagCount d N k : ℂ)⁻¹ * (lagCount d N k : ℂ)⁻¹) *
          ∑ t₁ ∈ xiSet d N k, ∑ t₂ ∈ xiSet d N k,
            (complexLinearField M e (t₁ + k) ω q * conj (complexLinearField M e t₁ ω z)) *
              (conj (complexLinearField M e (t₂ + k) ω q) *
                complexLinearField M e t₂ ω z) := by
    rw [Complex.ofRealCLM_apply, Complex.ofReal_pow, ← Complex.mul_conj',
      complexUnbiasedSampleCov_apply]
    simp only [map_mul, map_inv₀, Complex.conj_natCast, map_sum, starRingEnd_self_apply]
    calc ((lagCount d N k : ℂ)⁻¹ * ∑ t ∈ xiSet d N k,
            complexLinearField M e (t + k) ω q * conj (complexLinearField M e t ω z)) *
          ((lagCount d N k : ℂ)⁻¹ * ∑ t ∈ xiSet d N k,
            conj (complexLinearField M e (t + k) ω q) * complexLinearField M e t ω z)
        = ((lagCount d N k : ℂ)⁻¹ * (lagCount d N k : ℂ)⁻¹) *
            ((∑ t ∈ xiSet d N k,
                complexLinearField M e (t + k) ω q * conj (complexLinearField M e t ω z)) *
              (∑ t ∈ xiSet d N k,
                conj (complexLinearField M e (t + k) ω q) * complexLinearField M e t ω z)) := by
          ring
      _ = _ := by rw [Finset.sum_mul_sum]
  have hint_pair (t₁ t₂ : Fin d → ℤ) :
      Integrable (fun ω ↦
        (complexLinearField M e (t₁ + k) ω q * conj (complexLinearField M e t₁ ω z)) *
          (conj (complexLinearField M e (t₂ + k) ω q) *
            complexLinearField M e t₂ ω z)) P := by
    have : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
    have m1 := memLp_linearField_mul_conj hM he t₁ k q z
    have m2 : MemLp (fun ω ↦
        conj (complexLinearField M e (t₂ + k) ω q) * complexLinearField M e t₂ ω z) 2 P := by
      have hconj_eq : (fun ω ↦
          conj (complexLinearField M e (t₂ + k) ω q) * complexLinearField M e t₂ ω z) =
          fun ω ↦ conj (complexLinearField M e (t₂ + k) ω q *
            conj (complexLinearField M e t₂ ω z)) := by ext ω; simp
      rw [hconj_eq]
      exact Complex.conjCLE.toContinuousLinearMap.comp_memLp'
        (memLp_linearField_mul_conj hM he t₂ k q z)
    have hmul : MemLp (fun ω ↦
        (complexLinearField M e (t₁ + k) ω q * conj (complexLinearField M e t₁ ω z)) *
          (conj (complexLinearField M e (t₂ + k) ω q) *
            complexLinearField M e t₂ ω z)) 1 P := m1.fun_mul m2
    exact hmul.integrable le_rfl
  have hint_c : Complex.ofRealCLM
      (∫ ω, ‖complexUnbiasedSampleCov (complexLinearField M e) N k ω q z‖ ^ 2 ∂P) =
      ((lagCount d N k : ℂ)⁻¹ * (lagCount d N k : ℂ)⁻¹) *
        ∑ t₁ ∈ xiSet d N k, ∑ t₂ ∈ xiSet d N k,
          ∫ ω, (complexLinearField M e (t₁ + k) ω q * conj (complexLinearField M e t₁ ω z)) *
            (conj (complexLinearField M e (t₂ + k) ω q) *
              complexLinearField M e t₂ ω z) ∂P := by
    rw [← Complex.ofRealCLM.integral_comp_comm hint_entry,
      integral_congr_ae (ae_of_all _ hpt_sq), integral_const_mul,
      integral_finsetSum (xiSet d N k)
        (f := fun t₁ : Fin d → ℤ ↦ fun ω ↦ ∑ t₂ ∈ xiSet d N k,
          (complexLinearField M e (t₁ + k) ω q * conj (complexLinearField M e t₁ ω z)) *
            (conj (complexLinearField M e (t₂ + k) ω q) * complexLinearField M e t₂ ω z))
        fun t₁ _ ↦ integrable_finsetSum (xiSet d N k) fun t₂ _ ↦ hint_pair t₁ t₂]
    refine congrArg _ (Finset.sum_congr rfl fun t₁ _ ↦ ?_)
    exact integral_finsetSum (xiSet d N k)
      (f := fun t₂ : Fin d → ℤ ↦ fun ω ↦
        (complexLinearField M e (t₁ + k) ω q * conj (complexLinearField M e t₁ ω z)) *
          (conj (complexLinearField M e (t₂ + k) ω q) * complexLinearField M e t₂ ω z))
      fun t₂ _ ↦ hint_pair t₁ t₂
  simp_rw [integral_quad_linearField_pair hM he _ _ k q z, Finset.sum_add_distrib] at hint_c
  have hconst_sum :
      (∑ _t₁ ∈ xiSet d N k, ∑ _t₂ ∈ xiSet d N k,
        complexCovLag M k q z * conj (complexCovLag M k q z)) =
      ((lagCount d N k : ℂ) * (lagCount d N k : ℂ)) *
        (complexCovLag M k q z * conj (complexCovLag M k q z)) := by
    simp [lagCount_def, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [hconst_sum, mul_add] at hint_c
  have hcancel : ((lagCount d N k : ℂ)⁻¹ * (lagCount d N k : ℂ)⁻¹) *
      (((lagCount d N k : ℂ) * (lagCount d N k : ℂ)) *
        (complexCovLag M k q z * conj (complexCovLag M k q z))) =
      (‖complexCovLag M k q z‖ ^ 2 : ℝ) := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
    field_simp [hNkC_ne]
  rw [hcancel] at hint_c
  have hreal := congrArg Complex.re hint_c
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.add_re] at hreal
  rw [hreal]
  gcongr
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, norm_inv, RCLike.norm_natCast]
  have hsum1 : ‖∑ t₁ ∈ xiSet d N k, ∑ t₂ ∈ xiSet d N k,
      ∑' σ : QuadIdx d,
        if σ.2.2.1 = σ.1 + (t₂ - t₁) ∧ σ.2.2.2 = σ.2.1 + (t₂ - t₁) then
          (M σ.1 * (M σ.2.2.1)ᴴ) q q *
            conj ((M σ.2.1 * (M σ.2.2.2)ᴴ) z z) else 0‖ ≤
      (lagCount d N k : ℝ) * (∑' s : Fin d → ℤ, ‖M s‖) ^ 4 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t₁ _ ↦
      sum_xiSet_tsum_quad_contraction2_norm_le hM N k t₁ q z).trans_eq ?_)
    simp [lagCount_def, Finset.sum_const, nsmul_eq_mul]
  calc (lagCount d N k : ℝ)⁻¹ * (lagCount d N k : ℝ)⁻¹ *
        ‖∑ t₁ ∈ xiSet d N k, ∑ t₂ ∈ xiSet d N k,
          ∑' σ : QuadIdx d,
            if σ.2.2.1 = σ.1 + (t₂ - t₁) ∧ σ.2.2.2 = σ.2.1 + (t₂ - t₁) then
              (M σ.1 * (M σ.2.2.1)ᴴ) q q *
                conj ((M σ.2.1 * (M σ.2.2.2)ᴴ) z z) else 0‖
      ≤ (lagCount d N k : ℝ)⁻¹ * (lagCount d N k : ℝ)⁻¹ *
          ((lagCount d N k : ℝ) * (∑' s : Fin d → ℤ, ‖M s‖) ^ 4) :=
        mul_le_mul_of_nonneg_left hsum1 (by positivity)
    _ = (∑' s : Fin d → ℤ, ‖M s‖) ^ 4 / (lagCount d N k : ℝ) := by
        field_simp [hNk_ne]

private lemma frobenius_norm_sq_sub {m : ℕ} (R Rhat : Matrix (Fin m) (Fin m) ℂ) :
    ‖R - Rhat‖ ^ 2 =
      ‖R‖ ^ 2 - 2 * (∑ q : Fin m, ∑ z : Fin m, (R q z * conj (Rhat q z)).re) + ‖Rhat‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
  have hpt (q z : Fin m) :
      ‖R q z - Rhat q z‖ ^ 2 =
        ‖R q z‖ ^ 2 - 2 * (R q z * conj (Rhat q z)).re + ‖Rhat q z‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp only [Matrix.sub_apply, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]

private lemma frobenius_norm_sq_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    ‖A + B‖ ^ 2 =
      ‖A‖ ^ 2 + 2 * (∑ q : Fin m, ∑ z : Fin m, (A q z * conj (B q z)).re) + ‖B‖ ^ 2 := by
  have h := frobenius_norm_sq_sub A (-B)
  simp only [sub_neg_eq_add, Matrix.neg_apply, map_neg, mul_neg, Complex.neg_re,
    Finset.sum_neg_distrib, norm_neg] at h
  linarith

private lemma integral_matrix_entry_of_entries
    (A : Ω → Matrix (Fin m) (Fin m) ℂ) (hA : ∀ q z, Integrable (fun ω ↦ A ω q z) P)
    (q z : Fin m) :
    (∫ ω, A ω ∂P) q z = ∫ ω, A ω q z ∂P := by
  have hint : @Integrable (Matrix (Fin m) (Fin m) ℂ)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm Ω _ A P := by
    have hdecomp : A = fun ω ↦
        ∑ r : Fin m, ∑ c : Fin m, A ω r c • Matrix.single r c (1 : ℂ) := by
      ext ω r c; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    rw [hdecomp]
    exact integrable_finsetSum Finset.univ fun r _ ↦ integrable_finsetSum Finset.univ fun c _ ↦
      (hA r c).smul_const (Matrix.single r c (1 : ℂ))
  exact ((matrixEntryCLM q z).integral_comp_comm hint).symm

private lemma integral_cross_re_eq
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Ω → Matrix (Fin m) (Fin m) ℂ)
    (hBe : ∀ q z, Integrable (fun ω ↦ B ω q z) P) :
    ∫ ω, 2 * ∑ q : Fin m, ∑ z : Fin m, (A q z * conj (B ω q z)).re ∂P =
      2 * ∑ q : Fin m, ∑ z : Fin m, (A q z * conj (∫ ω, B ω q z ∂P)).re := by
  have hint_re (q z : Fin m) : Integrable (fun ω ↦ (A q z * conj (B ω q z)).re) P :=
    ((Complex.conjCLE.toContinuousLinearMap.integrable_comp (hBe q z)).const_mul (A q z)).re
  rw [integral_const_mul, integral_finsetSum Finset.univ
    (f := fun q : Fin m ↦ fun ω ↦ ∑ z : Fin m, (A q z * conj (B ω q z)).re)
    fun q _ ↦ integrable_finsetSum Finset.univ fun z _ ↦ hint_re q z]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun q _ ↦ ?_)
  rw [integral_finsetSum Finset.univ
    (f := fun z : Fin m ↦ fun ω ↦ (A q z * conj (B ω q z)).re) fun z _ ↦ hint_re q z]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hcom : ∫ ω, (A q z * conj (B ω q z)).re ∂P =
      Complex.reCLM (∫ ω, A q z * conj (B ω q z) ∂P) :=
    Complex.reCLM.integral_comp_comm
      ((Complex.conjCLE.toContinuousLinearMap.integrable_comp (hBe q z)).const_mul (A q z))
  exact hcom.trans (by rw [integral_const_mul, integral_conj, Complex.reCLM_apply])

end SampleCovHelpers

section ComplexConsistency
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d m p : ℕ}

/-- Unbiasedness of `complexUnbiasedSampleCov` for a complex linear field whenever
`0 < lagCount d N k`. -/
theorem integral_complexUnbiasedSampleCov [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e)
    {N : ℕ} {k : Fin d → ℤ} (hk : 0 < lagCount d N k) :
    ∫ ω, complexUnbiasedSampleCov (complexLinearField M e) N k ω ∂P = complexCovLag M k := by
  ext q z
  rw [integral_matrix_entry_of_entries _ fun q' z' ↦
    (memLp_complexUnbiasedSampleCov_entry hM he N k q' z').integrable (by norm_num)]
  simp_rw [complexUnbiasedSampleCov_apply]
  rw [integral_const_mul, integral_finsetSum (xiSet d N k)
    (f := fun t : Fin d → ℤ ↦ fun ω ↦
      complexLinearField M e (t + k) ω q * conj (complexLinearField M e t ω z))
    fun t _ ↦ (memLp_linearField_mul_conj hM he t k q z).integrable (by norm_num)]
  have hterm (t : Fin d → ℤ) :
      ∫ ω, complexLinearField M e (t + k) ω q * conj (complexLinearField M e t ω z) ∂P =
        complexCovLag M k q z := by
    have hcov := complexProcessCov_complexLinearField hM he.isCircularWhiteNoiseL4 t k
    simpa only [complexProcessCov_apply] using congrFun (congrFun hcov q) z
  simp_rw [hterm]
  rw [Finset.sum_const, ← lagCount_def, nsmul_eq_mul]
  have hne : (lagCount d N k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hne]

/-- Exact finite-sample expectation of `complexBiasedSampleCov` for a complex linear field:
`𝔼[Rhat^{biased}_{N,k}] = (lagCount d N k / N ^ d) • R_k`. -/
theorem integral_complexBiasedSampleCov [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e)
    {N : ℕ} (k : Fin d → ℤ) :
    ∫ ω, complexBiasedSampleCov (complexLinearField M e) N k ω ∂P =
      ((lagCount d N k : ℂ) / (N : ℂ) ^ d) • complexCovLag M k := by
  by_cases hk : 0 < lagCount d N k
  · simp_rw [complexBiasedSampleCov_eq_smul_unbiased (complexLinearField M e) hk]
    rw [integral_smul, integral_complexUnbiasedSampleCov hM he hk]
  · have hk0 : lagCount d N k = 0 := Nat.eq_zero_of_not_pos hk
    have hxi : xiSet d N k = ∅ := Finset.card_eq_zero.mp (by rw [← lagCount_def, hk0])
    simp [complexBiasedSampleCov_def, hxi, hk0]

/-- Fourth-moment circular Isserlis--Wick second-moment bound for the complex unbiased sample
autocovariance matrix: `𝔼‖Rhat_{N,k}‖² ≤ ‖R_k‖² + C / lagCount d N k`. -/
theorem integral_norm_sq_complexUnbiasedSampleCov_le [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e) :
    ∃ C ≥ 0, ∀ N k, 0 < lagCount d N k →
      ∫ ω, ‖complexUnbiasedSampleCov (complexLinearField M e) N k ω‖ ^ 2 ∂P ≤
        ‖complexCovLag M k‖ ^ 2 + C / (lagCount d N k : ℝ) := by
  refine ⟨(m : ℝ) ^ 2 * (∑' s : Fin d → ℤ, ‖M s‖) ^ 4, by positivity, fun N k hk ↦ ?_⟩
  let y := complexLinearField M e
  have hint_entry (q z : Fin m) :
      Integrable (fun ω ↦ ‖complexUnbiasedSampleCov y N k ω q z‖ ^ 2) P :=
    (memLp_complexUnbiasedSampleCov_entry hM he N k q z).integrable_norm_pow'
  have hlhs : (fun ω ↦ ‖complexUnbiasedSampleCov y N k ω‖ ^ 2) =
      fun ω ↦ ∑ q : Fin m, ∑ z : Fin m, ‖complexUnbiasedSampleCov y N k ω q z‖ ^ 2 :=
    funext fun ω ↦ frobenius_norm_sq_eq_sum _
  rw [hlhs, frobenius_norm_sq_eq_sum (complexCovLag M k), integral_finsetSum Finset.univ
    (f := fun q : Fin m ↦ fun ω ↦ ∑ z : Fin m, ‖complexUnbiasedSampleCov y N k ω q z‖ ^ 2)
    fun q _ ↦ integrable_finsetSum Finset.univ fun z _ ↦ hint_entry q z]
  have hrow (q : Fin m) :
      ∫ ω, (∑ z : Fin m, ‖complexUnbiasedSampleCov y N k ω q z‖ ^ 2) ∂P =
        ∑ z : Fin m, ∫ ω, ‖complexUnbiasedSampleCov y N k ω q z‖ ^ 2 ∂P :=
    integral_finsetSum Finset.univ
      (f := fun z : Fin m ↦ fun ω ↦ ‖complexUnbiasedSampleCov y N k ω q z‖ ^ 2)
      fun z _ ↦ hint_entry q z
  simp_rw [hrow]
  calc ∑ q : Fin m, ∑ z : Fin m, ∫ ω, ‖complexUnbiasedSampleCov y N k ω q z‖ ^ 2 ∂P
      ≤ ∑ q : Fin m, ∑ z : Fin m,
          (‖complexCovLag M k q z‖ ^ 2 +
            (∑' s : Fin d → ℤ, ‖M s‖) ^ 4 / (lagCount d N k : ℝ)) :=
        Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun z _ ↦
          integral_norm_sq_complexUnbiasedSampleCov_entry_le hM he hk q z
    _ = (∑ q : Fin m, ∑ z : Fin m, ‖complexCovLag M k q z‖ ^ 2) +
          (m : ℝ) ^ 2 * (∑' s : Fin d → ℤ, ‖M s‖) ^ 4 / (lagCount d N k : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-- Mean-square error bound for the complex unbiased sample autocovariance matrix:
`𝔼‖R_k - Rhat^{unbiased}_{N,k}‖² ≤ C / lagCount d N k`. -/
theorem integral_norm_sq_sub_complexUnbiasedSampleCov_le [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e) :
    ∃ C ≥ 0, ∀ N k, 0 < lagCount d N k →
      ∫ ω, ‖complexCovLag M k -
        complexUnbiasedSampleCov (complexLinearField M e) N k ω‖ ^ 2 ∂P ≤
        C / (lagCount d N k : ℝ) := by
  rcases integral_norm_sq_complexUnbiasedSampleCov_le hM he with ⟨C, hC0, hC⟩
  refine ⟨C, hC0, fun N k hk ↦ ?_⟩
  let R := complexCovLag M k
  let Rhat := complexUnbiasedSampleCov (complexLinearField M e) N k
  have hint_e (q z : Fin m) : Integrable (fun ω ↦ Rhat ω q z) P :=
    (memLp_complexUnbiasedSampleCov_entry hM he N k q z).integrable (by norm_num)
  have hint_norm : Integrable (fun ω ↦ ‖Rhat ω‖ ^ 2) P := by
    have hrew : (fun ω ↦ ‖Rhat ω‖ ^ 2) = fun ω ↦ ∑ q : Fin m, ∑ z : Fin m, ‖Rhat ω q z‖ ^ 2 :=
      funext fun ω ↦ frobenius_norm_sq_eq_sum _
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun q _ ↦ integrable_finsetSum Finset.univ fun z _ ↦
      (memLp_complexUnbiasedSampleCov_entry hM he N k q z).integrable_norm_pow'
  have hint_cross : Integrable
      (fun ω ↦ 2 * ∑ q : Fin m, ∑ z : Fin m, (R q z * conj (Rhat ω q z)).re) P :=
    (integrable_finsetSum Finset.univ fun q _ ↦ integrable_finsetSum Finset.univ fun z _ ↦
      ((Complex.conjCLE.toContinuousLinearMap.integrable_comp (hint_e q z)).const_mul
        (R q z)).re).const_mul 2
  have hmean_e (q z : Fin m) : ∫ ω, Rhat ω q z ∂P = R q z := by
    rw [← integral_matrix_entry_of_entries Rhat hint_e q z]
    exact congrFun (congrFun (integral_complexUnbiasedSampleCov hM he hk) q) z
  have hcross_eq :
      ∫ ω, 2 * ∑ q : Fin m, ∑ z : Fin m, (R q z * conj (Rhat ω q z)).re ∂P = 2 * ‖R‖ ^ 2 := by
    rw [integral_cross_re_eq R Rhat hint_e, frobenius_norm_sq_eq_sum R]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_)
    rw [hmean_e q z, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsub_eq : (fun ω ↦ ‖R - Rhat ω‖ ^ 2) = fun ω ↦
      ‖R‖ ^ 2 - 2 * (∑ q : Fin m, ∑ z : Fin m, (R q z * conj (Rhat ω q z)).re) + ‖Rhat ω‖ ^ 2 :=
    funext fun ω ↦ frobenius_norm_sq_sub R (Rhat ω)
  rw [hsub_eq,
    integral_add (f := fun ω ↦ ‖R‖ ^ 2 - 2 * ∑ q : Fin m, ∑ z : Fin m,
      (R q z * conj (Rhat ω q z)).re) (g := fun ω ↦ ‖Rhat ω‖ ^ 2)
      ((integrable_const _).sub hint_cross) hint_norm,
    integral_sub (f := fun _ ↦ ‖R‖ ^ 2)
      (g := fun ω ↦ 2 * ∑ q : Fin m, ∑ z : Fin m, (R q z * conj (Rhat ω q z)).re)
      (integrable_const _) hint_cross,
    integral_const, probReal_univ, one_smul, hcross_eq]
  linarith [hC N k hk]

/-- Mean-square error bound for the complex biased sample autocovariance matrix:
`𝔼‖R_k - Rhat^{biased}_{N,k}‖² ≤ (1 - lagCount d N k / N ^ d)² * ‖R_k‖² + C / N ^ d`. -/
theorem integral_norm_sq_sub_complexBiasedSampleCov_le [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e) :
    ∃ C ≥ 0, ∀ N k, 0 < N →
      ∫ ω, ‖complexCovLag M k -
        complexBiasedSampleCov (complexLinearField M e) N k ω‖ ^ 2 ∂P ≤
        (1 - (lagCount d N k : ℝ) / (N : ℝ) ^ d) ^ 2 * ‖complexCovLag M k‖ ^ 2 +
          C / (N : ℝ) ^ d := by
  rcases integral_norm_sq_sub_complexUnbiasedSampleCov_le hM he with ⟨C, hC0, hC⟩
  refine ⟨C, hC0, fun N k hN ↦ ?_⟩
  let R := complexCovLag M k
  by_cases hk : 0 < lagCount d N k
  · let α : ℝ := (lagCount d N k : ℝ) / (N : ℝ) ^ d
    have hα0 : 0 ≤ α := by positivity
    have hα1 : α ≤ 1 := by
      have hle : (lagCount d N k : ℝ) ≤ (N : ℝ) ^ d := by exact_mod_cast lagCount_le_pow d N k
      exact div_le_one_of_le₀ hle (by positivity)
    let RhatU := complexUnbiasedSampleCov (complexLinearField M e) N k
    let A : Matrix (Fin m) (Fin m) ℂ := (1 - α) • R
    let B : Ω → Matrix (Fin m) (Fin m) ℂ := fun ω ↦ α • (R - RhatU ω)
    have hsplit (ω : Ω) : R - complexBiasedSampleCov (complexLinearField M e) N k ω = A + B ω := by
      rw [complexBiasedSampleCov_eq_smul_unbiased (complexLinearField M e) hk]
      have hsmul_eq : ((lagCount d N k : ℂ) / (N : ℂ) ^ d) • RhatU ω = α • RhatU ω := by
        ext q z
        simp only [α, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        push_cast; rfl
      rw [hsmul_eq]; dsimp [A, B]; rw [sub_smul, one_smul, smul_sub]; abel
    have hint_U (q z : Fin m) : Integrable (fun ω ↦ RhatU ω q z) P :=
      (memLp_complexUnbiasedSampleCov_entry hM he N k q z).integrable (by norm_num)
    have hint_Be (q z : Fin m) : Integrable (fun ω ↦ B ω q z) P := by
      have hBe : (fun ω ↦ B ω q z) = fun ω ↦ (α : ℂ) * (R q z - RhatU ω q z) := by
        ext ω; simp [B, Complex.real_smul]
      rw [hBe]
      exact ((integrable_const (R q z)).sub (hint_U q z)).const_mul (α : ℂ)
    have hB_ezero (q z : Fin m) : ∫ ω, B ω q z ∂P = 0 := by
      have hBe : (fun ω ↦ B ω q z) = fun ω ↦ (α : ℂ) * (R q z - RhatU ω q z) := by
        ext ω; simp [B, Complex.real_smul]
      have hmean_e : ∫ ω, RhatU ω q z ∂P = R q z := by
        rw [← integral_matrix_entry_of_entries RhatU hint_U q z]
        exact congrFun (congrFun (integral_complexUnbiasedSampleCov hM he hk) q) z
      rw [hBe, integral_const_mul, integral_sub (integrable_const (R q z)) (hint_U q z),
        integral_const, probReal_univ, one_smul, hmean_e, sub_self, mul_zero]
    have hint_cross : Integrable
        (fun ω ↦ 2 * ∑ q : Fin m, ∑ z : Fin m, (A q z * conj (B ω q z)).re) P :=
      (integrable_finsetSum Finset.univ fun q _ ↦ integrable_finsetSum Finset.univ fun z _ ↦
        ((Complex.conjCLE.toContinuousLinearMap.integrable_comp (hint_Be q z)).const_mul
          (A q z)).re).const_mul 2
    have hcross : ∫ ω, 2 * ∑ q : Fin m, ∑ z : Fin m, (A q z * conj (B ω q z)).re ∂P = 0 := by
      rw [integral_cross_re_eq A B hint_Be]
      simp only [hB_ezero, map_zero, mul_zero, Complex.zero_re, Finset.sum_const_zero]
    have hA_norm : ‖A‖ ^ 2 = (1 - α) ^ 2 * ‖R‖ ^ 2 := by
      dsimp [A]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hB_norm (ω : Ω) : ‖B ω‖ ^ 2 = α ^ 2 * ‖R - RhatU ω‖ ^ 2 := by
      dsimp [B]; rw [norm_smul, mul_pow, Real.norm_of_nonneg hα0]
    have hint_Bnorm : Integrable (fun ω ↦ ‖B ω‖ ^ 2) P := by
      rw [show (fun ω ↦ ‖B ω‖ ^ 2) = fun ω ↦ α ^ 2 * ‖R - RhatU ω‖ ^ 2 from funext hB_norm]
      exact (memLp_norm_sub_complexUnbiasedSampleCov hM he N k).integrable_sq.const_mul _
    have hadd_eq : (fun ω ↦ ‖R - complexBiasedSampleCov (complexLinearField M e) N k ω‖ ^ 2) =
        fun ω ↦ ‖A‖ ^ 2 + 2 * (∑ q : Fin m, ∑ z : Fin m, (A q z * conj (B ω q z)).re) + ‖B ω‖ ^ 2 :=
      funext fun ω ↦ by rw [hsplit ω, frobenius_norm_sq_add]
    rw [hadd_eq,
      integral_add (f := fun ω ↦ ‖A‖ ^ 2 + 2 * ∑ q : Fin m, ∑ z : Fin m,
        (A q z * conj (B ω q z)).re) (g := fun ω ↦ ‖B ω‖ ^ 2)
        ((integrable_const _).add hint_cross) hint_Bnorm,
      integral_add (f := fun _ ↦ ‖A‖ ^ 2)
        (g := fun ω ↦ 2 * ∑ q : Fin m, ∑ z : Fin m, (A q z * conj (B ω q z)).re)
        (integrable_const _) hint_cross,
      integral_const, probReal_univ, one_smul, hcross, add_zero, hA_norm,
      show (fun ω ↦ ‖B ω‖ ^ 2) = fun ω ↦ α ^ 2 * ‖R - RhatU ω‖ ^ 2 from funext hB_norm,
      integral_const_mul]
    have hvar_le : α ^ 2 * ∫ ω, ‖R - RhatU ω‖ ^ 2 ∂P ≤ C / (N : ℝ) ^ d := by
      have h1 := mul_le_mul_of_nonneg_left (hC N k hk) (sq_nonneg α)
      have h2 := mul_le_mul_of_nonneg_right (show α ^ 2 ≤ α by nlinarith)
        (show 0 ≤ C / (lagCount d N k : ℝ) by positivity)
      have h3 : α * (C / (lagCount d N k : ℝ)) = C / (N : ℝ) ^ d := by
        have hne : (lagCount d N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        dsimp [α]; field_simp [hne]
      exact h1.trans (h2.trans_eq h3)
    linarith
  · have hk0 : lagCount d N k = 0 := Nat.eq_zero_of_not_pos hk
    have hxi : xiSet d N k = ∅ := Finset.card_eq_zero.mp (by rw [← lagCount_def, hk0])
    have hzero (ω : Ω) : complexBiasedSampleCov (complexLinearField M e) N k ω = 0 := by
      simp [complexBiasedSampleCov_def, hxi]
    simp_rw [hzero, sub_zero]
    rw [integral_const, probReal_univ, one_smul, hk0, Nat.cast_zero, zero_div, sub_zero,
      one_pow, one_mul]
    exact le_add_of_nonneg_right (by positivity)

/-- Theorem 4 (`arXiv:2208.11980`, unbiased complex case): for a `d`-dimensional (`0 < d`)
complex linear random field driven by circular complex Gaussian white noise with BIBO-stable
impulse response `M` and an admissible truncation sequence `f`, the unbiased $f$-truncated
$\mathrm{M}^2$-periodogram `complexUnbiasedPeriodogram (complexLinearField M e) (f N) N θ`
converges in mean square to `complexSpectrum M θ` uniformly over `θ ∈ torusCube d`. -/
theorem th_cons_complex_unbias [IsProbabilityMeasure P] {d m p : ℕ} (hd : 0 < d)
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e)
    {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f) :
    TendstoUniformlyOn (fun N θ ↦ ∫ ω, ‖complexSpectrum M θ -
      complexUnbiasedPeriodogram (complexLinearField M e) (f N) N θ ω‖ ^ 2 ∂P)
      0 atTop (torusCube d) := by
  simp_rw [complexSpectrum_def, complexUnbiasedPeriodogram_def]
  obtain ⟨C, hC0, hC⟩ := integral_norm_sq_sub_complexUnbiasedSampleCov_le hM he
  exact tendsto_unbiased_mse_of_lag_bound hd hf hM.summable_complexCovLag
    (fun N k _ ↦ memLp_norm_sub_complexUnbiasedSampleCov hM he N k)
    ⟨C, hC0, fun N k hk hlt ↦ hC N k (lagCount_pos hk hlt)⟩

/-- Theorem 4 (`arXiv:2208.11980`, biased complex case): for a `d`-dimensional (`0 < d`)
complex linear random field driven by circular complex Gaussian white noise with BIBO-stable
impulse response `M` and an admissible truncation sequence `f`, the biased $f$-truncated
$\mathrm{M}^2$-periodogram `complexBiasedPeriodogram (complexLinearField M e) (f N) N θ`
converges in mean square to `complexSpectrum M θ` uniformly over `θ ∈ torusCube d`. -/
theorem th_cons_complex_bias [IsProbabilityMeasure P] {d m p : ℕ} (hd : 0 < d)
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℂ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℂ} (he : IsCircularGaussianWhiteNoiseField P e)
    {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f) :
    TendstoUniformlyOn (fun N θ ↦ ∫ ω, ‖complexSpectrum M θ -
      complexBiasedPeriodogram (complexLinearField M e) (f N) N θ ω‖ ^ 2 ∂P)
      0 atTop (torusCube d) := by
  simp_rw [complexSpectrum_def, complexBiasedPeriodogram_def]
  obtain ⟨C, hC0, hC⟩ := integral_norm_sq_sub_complexBiasedSampleCov_le hM he
  exact tendsto_biased_mse_of_lag_bound hd hf hM.summable_complexCovLag
    (fun N k _ ↦ memLp_norm_sub_complexBiasedSampleCov hM he N k)
    ⟨C, hC0, fun N k hN _ _ ↦ hC N k hN⟩

end ComplexConsistency
end Papers.arxiv_2208_11980
