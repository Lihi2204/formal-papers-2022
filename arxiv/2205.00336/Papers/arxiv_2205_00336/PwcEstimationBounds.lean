module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00336.Defs
public import Papers.arxiv_2205_00336.MaximalAndMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2205_00336.ApproximationBounds
import Papers.arxiv_2205_00336.ConcentrationAndRademacher
import Papers.arxiv_2205_00336.ExtendedStein
import Papers.arxiv_2205_00336.OracleAndLowerBound
import Papers.arxiv_2205_00336.OracleAndRisk
import Papers.arxiv_2205_00336.PwcPenaltyBounds
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Finite-Sample Estimation and Excess-Risk Bounds for Biased Risk Minimization

Establishes the complete finite-$n$ estimation-error and compound excess-risk bounds for empirical
minimization of the smoothed biased risk $\hat{R}_0(d; h)$ (`biasedRisk`) over $\mathcal{C}_{0,n}$
(`classC0`) and $\mathcal{D}_{0,n}$ (`classD0`) in `arXiv:2205.00336`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_00336.pwc_c0_estimation_error_le`: finite-sample $L^1$ estimation-error
  bound comparing `seqRisk P θ X dhat` against any measurable comparator `c ω ∈ classC0`.
- `Papers.arxiv_2205_00336.pwc_c0_excess_risk_le_of_b_h`,
  `Papers.arxiv_2205_00336.pwc_d0_excess_risk_le_of_b_h`: finite-sample excess-risk bounds over
  `classC0` and `classD0` for arbitrary $b \ge 0$, $h > 0$, and $n \ge 3$.
- `Papers.arxiv_2205_00336.pwc_c0_excess_risk_le_of_h_bounds`,
  `Papers.arxiv_2205_00336.pwc_d0_excess_risk_le_of_h_bounds`,
  `Papers.arxiv_2205_00336.pwc_c0_abs_excess_risk_le_of_h_bounds`,
  `Papers.arxiv_2205_00336.pwc_d0_abs_excess_risk_le_of_h_bounds`: one-sided and two-sided
  $n^{-1/3} (C_n + \sqrt{\log n})^2$ regret bounds under $b_n = \sqrt{(8/3)\sigma^2 \log n}$ and
  $c_1 \sigma n^{-1/6} \le h_n \le c_2 \sigma n^{-1/6}$.
- `Papers.arxiv_2205_00336.pwc_c0_abs_excess_risk_le_of_isBiasedC0Minimizer`,
  `Papers.arxiv_2205_00336.pwc_d0_abs_excess_risk_le_of_isBiasedD0Minimizer`: exact-ERM
  specializations (`ε = 0`) for `IsBiasedC0Minimizer` and `IsBiasedD0Minimizer`.

## Source correspondence

Corresponds to `paper.tex` (`\ref{thrm-pwc-rate}`,
`\ref{corollary-pwc-rate}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_00336

/-! ### 1. Pointwise Stein–Stieltjes Decomposition and Uniform `classC0` Envelope -/

section PointwiseEstimationEnvelope

private lemma inv_sqrt_nat_eq_rpow (n : ℕ) : (√(n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg n)]

private lemma stieltjesPenalty_mixtureDensity_eq_avg {a : ℝ} (ha : 0 < a) {n : ℕ}
    (θ : Fin n → ℝ) {d : ℝ → ℝ} (hd : BoundedVariationOn d Set.univ) :
    stieltjesPenalty (mixtureDensity a θ) d =
      (n : ℝ)⁻¹ * ∑ i : Fin n, stieltjesPenalty (fun t ↦ phiSigma a (t - θ i)) d := by
  have hvm_int : ∀ i : Fin n, hd.vectorMeasure.Integrable (fun t ↦ phiSigma a (t - θ i)) :=
    fun i ↦ Integrable.of_bound
      ((continuous_phiSigma a).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (√(2 * π * a ^ 2))⁻¹
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (phiSigma_nonneg _ _)]
        exact phiSigma_le_inv_sqrt ha _)
  rw [stieltjesPenalty_of_boundedVariationOn _ hd,
    show mixtureDensity a θ = fun t ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, phiSigma a (t - θ i) from
      funext fun t ↦ by rw [mixtureDensity_apply, smul_eq_mul],
    VectorMeasure.integral_fun_smul, smul_eq_mul,
    VectorMeasure.integral_finsetSum Finset.univ fun i _ ↦ hvm_int i]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (stieltjesPenalty_of_boundedVariationOn _ hd).symm

private lemma oracleLoss_sub_biasedRisk_eq {σ h : ℝ} (hσ : 0 < σ) {n : ℕ}
    (θ x : Fin n → ℝ) {d : ℝ → ℝ} (hd : BoundedVariationOn d Set.univ) :
    oracleLoss θ d x - biasedRisk σ h d x =
      -((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) ^ 2 - σ ^ 2) -
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) * θ i) +
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ((x i - θ i) * d (x i) - ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ))) +
        2 * σ ^ 2 *
          (stieltjesPenalty (mixtureDensity σ θ) d - stieltjesPenalty (kdeEst h x) d) := by
  have hstein : (n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ) =
      σ ^ 2 * stieltjesPenalty (mixtureDensity σ θ) d := by
    simp_rw [extended_stein_lemma_gaussianReal _ hσ hd, ← Finset.mul_sum]
    rw [stieltjesPenalty_mixtureDensity_eq_avg hσ θ hd]
    ring
  have hdiff : ∑ i : Fin n, (θ i - d (x i)) ^ 2 - ∑ i : Fin n, (x i - d (x i)) ^ 2 =
      2 * ∑ i : Fin n, (x i - θ i) * d (x i) -
        2 * ∑ i : Fin n, (x i - θ i) * θ i -
        ∑ i : Fin n, (x i - θ i) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [oracleLoss_def, biasedRisk_def, Finset.sum_sub_distrib, mul_sub ((n : ℝ)⁻¹), hstein]
  have hlin : (n : ℝ)⁻¹ * ∑ i : Fin n, (θ i - d (x i)) ^ 2 -
      (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - d (x i)) ^ 2 =
      (n : ℝ)⁻¹ * (∑ i : Fin n, (θ i - d (x i)) ^ 2 - ∑ i : Fin n, (x i - d (x i)) ^ 2) := by
    ring
  linarith [hlin, congrArg ((n : ℝ)⁻¹ * ·) hdiff]

private lemma bddAbove_unitBVClass_weighted_emp {n : ℕ} (hn : 0 < n) (σ : ℝ)
    (θ x : Fin n → ℝ) :
    BddAbove ((fun v : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((x i - θ i) * v (x i) -
        ∫ y, (y - θ i) * v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass) := by
  refine ⟨(n : ℝ)⁻¹ * ∑ i : Fin n,
      (|x i - θ i| + ∫ y, |y - θ i| ∂gaussianReal (θ i) (sigmaSq σ)), ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv_mem := mem_unitBVClass_iff.mp hv
  have hv_meas : Measurable v :=
    measurable_of_boundedVariationOn (ne_top_of_le_ne_top ENNReal.one_ne_top hv_mem.2)
  dsimp only
  rw [abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hint_abs : Integrable (fun y ↦ |y - θ i|) (gaussianReal (θ i) (sigmaSq σ)) :=
    (((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const (θ i))).abs
  have hint_v : Integrable (fun y ↦ (y - θ i) * v y) (gaussianReal (θ i) (sigmaSq σ)) :=
    hint_abs.mono' (((measurable_id.sub_const (θ i)).mul hv_meas).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hv_mem.1 y))
  have h1 : |(x i - θ i) * v (x i)| ≤ |x i - θ i| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hv_mem.1 (x i))
  have h2 : |∫ y, (y - θ i) * v y ∂gaussianReal (θ i) (sigmaSq σ)| ≤
      ∫ y, |y - θ i| ∂gaussianReal (θ i) (sigmaSq σ) :=
    abs_integral_le_integral_abs.trans (integral_mono hint_v.abs hint_abs fun y ↦ by
      dsimp only; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hv_mem.1 y))
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma bddAbove_classC0_penalty_err {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) {n : ℕ}
    (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) (θ x : Fin n → ℝ) :
    BddAbove ((fun d : ℝ → ℝ ↦
      |stieltjesPenalty (mixtureDensity √(σ ^ 2 + h ^ 2) θ) d -
        stieltjesPenalty (kdeEst h x) d|) '' classC0 hn b x) := by
  let v := √(σ ^ 2 + h ^ 2)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  refine ⟨((√(2 * π * v ^ 2))⁻¹ + (√(2 * π * h ^ 2))⁻¹) * lambdaBound hn b x, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  have hd_bv := boundedVariationOn_of_mem_classC0 hd
  have hvar : (eVariationOn d Set.univ).toReal ≤ lambdaBound hn b x := by
    simpa [ENNReal.toReal_ofReal (lambdaBound_nonneg hn hb x)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_classC0_iff.mp hd).2
  have hmix_bd : ∀ t, |mixtureDensity v θ t| ≤ (√(2 * π * v ^ 2))⁻¹ := fun t ↦ by
    rw [abs_of_nonneg (mixtureDensity_pos hv_pos hn θ t).le, mixtureDensity_apply]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ phiSigma_le_inv_sqrt hv_pos _)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_pos.mpr hn).ne']
  have h1 := (stieltjesPenalty_abs_le hd_bv hmix_bd).trans
    (mul_le_mul_of_nonneg_left hvar (by positivity))
  have h2 := (stieltjesPenalty_abs_le hd_bv (kdeEst_abs_le hn hh x)).trans
    (mul_le_mul_of_nonneg_left hvar (by positivity))
  dsimp only
  exact (abs_sub _ _).trans (by linarith)

private lemma weighted_emp_le_of_mem_classC0 {Ω : Type*} {n : ℕ} (hn : 0 < n)
    {σ b C_n : ℝ} (hb : 0 ≤ b) (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    (X : Fin n → Ω → ℝ) (ω : Ω) {d : ℝ → ℝ}
    (hd : d ∈ classC0 hn b (fun i ↦ X i ω)) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω - θ i) * d (X i ω) -
        ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ))| ≤
      noiseEnvelope hn b C_n θ X ω * |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i)| +
        2 * noiseEnvelope hn b C_n θ X ω *
          sSup ((fun v : ℝ → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n,
            ((X i ω - θ i) * v (X i ω) -
              ∫ y, (y - θ i) * v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass) := by
  let x : Fin n → ℝ := fun i ↦ X i ω
  let M := noiseEnvelope hn b C_n θ X ω
  obtain ⟨w, hw, hd_eq⟩ := exists_halfUnitBVClass_of_mem_classC0 hn hb hd
  have hw_unit : w ∈ unitBVClass := halfUnitBVClass_subset_unitBVClass hw
  have hw_meas : Measurable w := measurable_of_boundedVariationOn (bddVar_of_halfUnitBV hw)
  let c₀ := (sampleMin hn x + sampleMax hn x) / 2
  let lam := lambdaBound hn b x
  have hlam_nn : 0 ≤ lam := lambdaBound_nonneg hn hb x
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty_pwl hn) x
  obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty_pwl hn) x
  change sampleMin hn x = x i₁ at hi₁
  change sampleMax hn x = x i₂ at hi₂
  have hmin_ge : -(M - b) ≤ sampleMin hn x := by
    rw [hi₁]; dsimp only [M, x]; rw [noiseEnvelope_def]
    have h1 := Finset.le_sup' (fun j ↦ |X j ω - θ j|) (Finset.mem_univ i₁)
    linarith [(abs_le.mp h1).1, (abs_le.mp (hθ i₁)).1]
  have hmax_le : sampleMax hn x ≤ M - b := by
    rw [hi₂]; dsimp only [M, x]; rw [noiseEnvelope_def]
    have h1 := Finset.le_sup' (fun j ↦ |X j ω - θ j|) (Finset.mem_univ i₂)
    linarith [(abs_le.mp h1).2, (abs_le.mp (hθ i₂)).2]
  have hc₀_le : |c₀| ≤ M := by
    rw [abs_le]; dsimp only [c₀]
    exact ⟨by linarith [sampleMin_le_sampleMax hn x], by linarith [sampleMin_le_sampleMax hn x]⟩
  have hlam_le : lam ≤ 2 * M := by
    dsimp only [lam]; rw [lambdaBound_def]; linarith
  have hint_term : ∀ i : Fin n,
      ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ) =
        lam * ∫ y, (y - θ i) * w y ∂gaussianReal (θ i) (sigmaSq σ) := fun i ↦ by
    let ν := gaussianReal (θ i) (sigmaSq σ)
    have hint1 : Integrable (fun y ↦ y - θ i) ν :=
      ((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const (θ i))
    have hmean0 : ∫ y, (y - θ i) ∂ν = 0 := by
      dsimp only [ν]
      have hid_int : Integrable (fun y : ℝ ↦ y) (gaussianReal (θ i) (sigmaSq σ)) :=
        (memLp_id_gaussianReal 1).integrable le_rfl
      rw [integral_sub hid_int (integrable_const (θ i)), integral_id_gaussianReal, integral_const,
        probReal_univ, smul_eq_mul, one_mul, sub_self]
    have hint_w : Integrable (fun y ↦ (y - θ i) * w y) ν :=
      hint1.abs.mono' (((measurable_id.sub_const (θ i)).mul hw_meas).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) ((mem_unitBVClass_iff.mp hw_unit).1 y))
    have hfun : (fun y ↦ (y - θ i) * d y) =
        fun y ↦ c₀ * (y - θ i) + lam * ((y - θ i) * w y) := funext fun y ↦ by
      rw [hd_eq y]; dsimp only [c₀, lam, x]; ring
    rw [hfun, integral_add (hint1.const_mul c₀) (hint_w.const_mul lam), integral_const_mul,
      integral_const_mul, hmean0, mul_zero, zero_add]
  have hsum_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω - θ i) * d (X i ω) -
        ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ)) =
      c₀ * ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i)) +
        lam * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω - θ i) * w (X i ω) -
          ∫ y, (y - θ i) * w y ∂gaussianReal (θ i) (sigmaSq σ))) := by
    have hsum_inner : ∑ i : Fin n, ((X i ω - θ i) * d (X i ω) -
          ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ)) =
        c₀ * ∑ i : Fin n, (X i ω - θ i) +
          lam * ∑ i : Fin n, ((X i ω - θ i) * w (X i ω) -
            ∫ y, (y - θ i) * w y ∂gaussianReal (θ i) (sigmaSq σ)) := by
      simp_rw [hint_term, hd_eq]
      dsimp only [c₀, lam, x]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_inner]; ring
  have hw_le : |(n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω - θ i) * w (X i ω) -
        ∫ y, (y - θ i) * w y ∂gaussianReal (θ i) (sigmaSq σ))| ≤
      sSup ((fun v : ℝ → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω - θ i) * v (X i ω) -
        ∫ y, (y - θ i) * v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass) :=
    le_csSup (bddAbove_unitBVClass_weighted_emp hn σ θ x) ⟨w, hw_unit, rfl⟩
  have hM_nn : 0 ≤ M := noiseEnvelope_nonneg hn hb θ hθ X ω
  rw [hsum_eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hc₀_le (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg hlam_nn]
    exact mul_le_mul hlam_le hw_le (abs_nonneg _) (by positivity)

private lemma abs_oracleLoss_sub_biasedRisk_le_envelope {Ω : Type*}
    {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) {n : ℕ} (hn : 0 < n) {b C_n : ℝ} (hb : 0 ≤ b)
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) (X : Fin n → Ω → ℝ) (ω : Ω) {d : ℝ → ℝ}
    (hd : d ∈ classC0 hn b (fun i ↦ X i ω)) :
    |oracleLoss θ d (fun i ↦ X i ω) - biasedRisk σ h d (fun i ↦ X i ω)| ≤
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i) ^ 2 - σ ^ 2| +
        2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i) * θ i| +
        2 * (noiseEnvelope hn b C_n θ X ω * |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i)|) +
        4 * (noiseEnvelope hn b C_n θ X ω *
          sSup ((fun v : ℝ → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n,
            ((X i ω - θ i) * v (X i ω) -
              ∫ y, (y - θ i) * v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)) +
        5 * (h ^ 2 / σ) * noiseEnvelope hn b C_n θ X ω +
        2 * σ ^ 2 * sSup ((fun d' : ℝ → ℝ ↦
          |stieltjesPenalty (mixtureDensity √(σ ^ 2 + h ^ 2) θ) d' -
            stieltjesPenalty (kdeEst h (fun i ↦ X i ω)) d'|) ''
          classC0 hn b (fun i ↦ X i ω)) := by
  let x : Fin n → ℝ := fun i ↦ X i ω
  let M := noiseEnvelope hn b C_n θ X ω
  have hM_nn : 0 ≤ M := noiseEnvelope_nonneg hn hb θ hθ X ω
  have hd_bv := boundedVariationOn_of_mem_classC0 hd
  have hd_bd : ∀ t, |d t| ≤ M := fun t ↦ by
    rw [show M = Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |x i - θ i|) + C_n + b
      from noiseEnvelope_def hn b C_n θ X ω]
    exact abs_apply_le_noiseEnvelope_of_mem_classC0 hn θ hθ hd t
  have hpen_str := structural_penalty_err_le hσ hh hn θ hd_bd hd_bv
  have hpi2 : 2 ≤ √(2 * π) := Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
  have hstr_scaled : 2 * σ ^ 2 * (M * (5 / √(2 * π)) * h ^ 2 / σ ^ 3) ≤
      5 * (h ^ 2 / σ) * M := by
    have hdiv : 5 / √(2 * π) ≤ 5 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) two_pos hpi2
    calc 2 * σ ^ 2 * (M * (5 / √(2 * π)) * h ^ 2 / σ ^ 3)
        = (2 * (5 / √(2 * π))) * ((h ^ 2 / σ) * M) := by field_simp [hσ.ne']
      _ ≤ (2 * (5 / 2)) * ((h ^ 2 / σ) * M) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv two_pos.le) (by positivity)
      _ = 5 * (h ^ 2 / σ) * M := by ring
  have hpen_rnd : |stieltjesPenalty (mixtureDensity √(σ ^ 2 + h ^ 2) θ) d -
        stieltjesPenalty (kdeEst h x) d| ≤
      sSup ((fun d' : ℝ → ℝ ↦
        |stieltjesPenalty (mixtureDensity √(σ ^ 2 + h ^ 2) θ) d' -
          stieltjesPenalty (kdeEst h x) d'|) '' classC0 hn b x) :=
    le_csSup (bddAbove_classC0_penalty_err hσ hh hn hb θ x) ⟨d, hd, rfl⟩
  have hpen_tot : 2 * σ ^ 2 * |stieltjesPenalty (mixtureDensity σ θ) d -
        stieltjesPenalty (kdeEst h x) d| ≤
      5 * (h ^ 2 / σ) * M +
        2 * σ ^ 2 * sSup ((fun d' : ℝ → ℝ ↦
          |stieltjesPenalty (mixtureDensity √(σ ^ 2 + h ^ 2) θ) d' -
            stieltjesPenalty (kdeEst h x) d'|) '' classC0 hn b x) := by
    have htri : |stieltjesPenalty (mixtureDensity σ θ) d - stieltjesPenalty (kdeEst h x) d| ≤
        |stieltjesPenalty (mixtureDensity σ θ) d -
            stieltjesPenalty (mixtureDensity √(σ ^ 2 + h ^ 2) θ) d| +
          |stieltjesPenalty (mixtureDensity √(σ ^ 2 + h ^ 2) θ) d -
            stieltjesPenalty (kdeEst h x) d| :=
      abs_sub_le _ _ _
    have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hpen_str hpen_rnd))
      (by positivity : 0 ≤ 2 * σ ^ 2)
    linarith [hstr_scaled]
  have hw_emp := weighted_emp_le_of_mem_classC0 hn (σ := σ) hb θ hθ X ω hd
  rw [oracleLoss_sub_biasedRisk_eq hσ θ x hd_bv]
  have htri_all :
      |-((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) ^ 2 - σ ^ 2) -
          2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) * θ i) +
          2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ((x i - θ i) * d (x i) -
              ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ))) +
          2 * σ ^ 2 *
            (stieltjesPenalty (mixtureDensity σ θ) d - stieltjesPenalty (kdeEst h x) d)| ≤
        |(n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) ^ 2 - σ ^ 2| +
          2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) * θ i| +
          2 * |(n : ℝ)⁻¹ * ∑ i : Fin n,
            ((x i - θ i) * d (x i) -
              ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ))| +
          2 * σ ^ 2 * |stieltjesPenalty (mixtureDensity σ θ) d -
            stieltjesPenalty (kdeEst h x) d| := by
    set u1 := (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) ^ 2 - σ ^ 2
    set u2 := (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) * θ i
    set u3 := (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((x i - θ i) * d (x i) - ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ))
    set u4 := stieltjesPenalty (mixtureDensity σ θ) d - stieltjesPenalty (kdeEst h x) d
    have h2u2 : |2 * u2| = 2 * |u2| := by rw [abs_mul, abs_of_pos two_pos]
    have h2u3 : |2 * u3| = 2 * |u3| := by rw [abs_mul, abs_of_pos two_pos]
    have h4u4 : |2 * σ ^ 2 * u4| = 2 * σ ^ 2 * |u4| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * σ ^ 2)]
    have h12 : |-u1 - 2 * u2| ≤ |u1| + 2 * |u2| := by
      rw [show -u1 - 2 * u2 = -(u1 + 2 * u2) by ring, abs_neg]
      linarith [abs_add_le u1 (2 * u2), h2u2]
    have h123 : |-u1 - 2 * u2 + 2 * u3| ≤ |u1| + 2 * |u2| + 2 * |u3| := by
      linarith [abs_add_le (-u1 - 2 * u2) (2 * u3), h12, h2u3]
    linarith [abs_add_le (-u1 - 2 * u2 + 2 * u3) (2 * σ ^ 2 * u4), h123, h4u4]
  linarith [htri_all, hw_emp, hpen_tot]

end PointwiseEstimationEnvelope

/-! ### 2. $L^1$ Estimation-Error Engine over `classC0` (`pwc_c0_estimation_error_le`) -/

section EstimationError

private lemma memLp_sub_gaussian_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m σ : ℝ} (hX : HasLaw X (gaussianReal m (sigmaSq σ)) P) :
    MemLp (fun ω ↦ X ω - m) 2 P := by
  have hsub : HasLaw (fun ω ↦ X ω - m) (gaussianReal 0 (sigmaSq σ)) P := by
    simpa only [sub_self] using gaussianReal_sub_const hX m
  exact hsub.memLp (memLp_id_gaussianReal 2)

private lemma memLp_finset_sum_two {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite-sample $L^1$ estimation-error bound over `classC0`: if `dhat ω, c ω ∈ classC0` satisfy
`biasedRisk σ h (dhat ω) X ≤ biasedRisk σ h (c ω) X + ε` pointwise, then the expected oracle-loss
difference against `c` is bounded by explicit $n^{-1/2} L^2$ and $(h^2 / \sigma + \sigma^2 /
(h \sqrt{n})) L$ terms. -/
theorem pwc_c0_estimation_error_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) {n : ℕ} (hn : 0 < n) {b C_n ε : ℝ} (hb : 0 ≤ b)
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat c : Ω → ℝ → ℝ}
    (hdhat_mem : ∀ ω, dhat ω ∈ classC0 hn b (fun i ↦ X i ω))
    (hc_mem : ∀ ω, c ω ∈ classC0 hn b (fun i ↦ X i ω))
    (hopt : ∀ ω,
      biasedRisk σ h (dhat ω) (fun i ↦ X i ω) ≤ biasedRisk σ h (c ω) (fun i ↦ X i ω) + ε)
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P)
    (hc_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (c ω) (fun i ↦ X i ω)) P) :
    let L := C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)
    seqRisk P θ X dhat - ∫ ω, oracleLoss θ (c ω) (fun i ↦ X i ω) ∂P ≤
      ε + 2260 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 +
        2240 * (h ^ 2 / σ + σ ^ 2 / (h * √(n : ℝ))) * L := by
  intro L
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hCn_nn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, hn⟩)).trans (hθ ⟨0, hn⟩)
  have h2n : (2 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * n)
  have hlog2n_nn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hsqrt_ge1 : 1 ≤ √(Real.log (2 * (n : ℝ)) + 1) := Real.le_sqrt_of_sq_le (by linarith)
  have hσ_le_L : σ ≤ L := by dsimp [L]; nlinarith
  have hCn_le_L : C_n ≤ L := by
    dsimp [L]; linarith [show 0 ≤ σ * √(Real.log (2 * (n : ℝ)) + 1) by positivity]
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  have hrpow_nn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  let M : Ω → ℝ := noiseEnvelope hn b C_n θ X
  have hM_nn : ∀ ω, 0 ≤ M ω := noiseEnvelope_nonneg hn hb θ hθ X
  have hM_lp : MemLp M 2 P := memLp_noiseEnvelope_two hn θ hlaw
  have hM_sqrt : √(∫ ω, (M ω) ^ 2 ∂P) ≤ 2 * L :=
    (noiseEnvelope_moment_bounds hσ hn hb θ hθ hlaw).1
  have hsub_lp : ∀ i : Fin n, MemLp (fun ω ↦ X i ω - θ i) 2 P := fun i ↦
    memLp_sub_gaussian_two (hlaw i)
  let E₁ : Ω → ℝ := fun ω ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i) ^ 2 - σ ^ 2|
  let E₂ : Ω → ℝ := fun ω ↦ 2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i) * θ i|
  let Zbar : Ω → ℝ := fun ω ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i)|
  let E₃ : Ω → ℝ := fun ω ↦ 2 * (M ω * Zbar ω)
  let Wbv : Ω → ℝ := fun ω ↦ sSup ((fun v : ℝ → ℝ ↦
    |(n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω - θ i) * v (X i ω) -
      ∫ y, (y - θ i) * v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)
  let E₄ : Ω → ℝ := fun ω ↦ 4 * (M ω * Wbv ω)
  let E₅ : Ω → ℝ := fun ω ↦ 5 * (h ^ 2 / σ) * M ω
  let Rpen : Ω → ℝ := fun ω ↦ sSup ((fun d' : ℝ → ℝ ↦
    |stieltjesPenalty (mixtureDensity √(σ ^ 2 + h ^ 2) θ) d' -
      stieltjesPenalty (kdeEst h (fun i ↦ X i ω)) d'|) '' classC0 hn b (fun i ↦ X i ω))
  let E₆ : Ω → ℝ := fun ω ↦ 2 * σ ^ 2 * Rpen ω
  let Env : Ω → ℝ := fun ω ↦ E₁ ω + E₂ ω + E₃ ω + E₄ ω + E₅ ω + E₆ ω
  have hE₁_int : Integrable E₁ P :=
    (((integrable_finsetSum Finset.univ fun i _ ↦ (hsub_lp i).integrable_sq).const_mul
      (n : ℝ)⁻¹).sub (integrable_const (σ ^ 2))).abs
  have hE₂_int : Integrable E₂ P :=
    (((integrable_finsetSum Finset.univ fun i _ ↦
      ((hsub_lp i).integrable one_le_two).mul_const (θ i)).const_mul (n : ℝ)⁻¹).abs).const_mul 2
  have hZraw_lp : MemLp (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i)) 2 P :=
    (memLp_finset_sum_two fun i _ ↦ hsub_lp i).const_mul (n : ℝ)⁻¹
  have hZbar_lp : MemLp Zbar 2 P := hZraw_lp.abs
  have hE₃_int : Integrable E₃ P := (hM_lp.integrable_mul hZbar_lp).const_mul 2
  have hWbv_nn : ∀ ω, 0 ≤ Wbv ω :=
    fun _ ↦ Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hWbv_sq_int : Integrable (fun ω ↦ (Wbv ω) ^ 2) P :=
    integrable_sup_unitBVClass_weighted_sq hn θ hindep hlaw
  have hWbv_lp : MemLp Wbv 2 P := (memLp_two_iff_integrable_sq (by
    rw [show Wbv = fun ω ↦ √((Wbv ω) ^ 2) from
      funext fun ω ↦ (Real.sqrt_sq (hWbv_nn ω)).symm]
    exact continuous_sqrt.comp_aestronglyMeasurable hWbv_sq_int.aestronglyMeasurable)).mpr
    hWbv_sq_int
  have hE₄_int : Integrable E₄ P := (hM_lp.integrable_mul hWbv_lp).const_mul 4
  have hE₅_int : Integrable E₅ P := (hM_lp.integrable one_le_two).const_mul (5 * (h ^ 2 / σ))
  have hE₆_int : Integrable E₆ P :=
    (integrable_sup_classC0_penalty_err hσ hh hn hb θ hindep hlaw).const_mul (2 * σ ^ 2)
  have hEnv_int : Integrable Env P :=
    ((((hE₁_int.add hE₂_int).add hE₃_int).add hE₄_int).add hE₅_int).add hE₆_int
  have hdhat_int : Integrable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P :=
    integrable_oracleLoss_of_mem_classC0 hn θ hθ hlaw hdhat_mem hdhat_meas
  have hc_int : Integrable (fun ω ↦ oracleLoss θ (c ω) (fun i ↦ X i ω)) P :=
    integrable_oracleLoss_of_mem_classC0 hn θ hθ hlaw hc_mem hc_meas
  have hpt : ∀ ω, oracleLoss θ (dhat ω) (fun i ↦ X i ω) -
      oracleLoss θ (c ω) (fun i ↦ X i ω) ≤ ε + 2 * Env ω := fun ω ↦ by
    have h1 : oracleLoss θ (dhat ω) (fun i ↦ X i ω) - biasedRisk σ h (dhat ω) (fun i ↦ X i ω) ≤
        Env ω := (le_abs_self _).trans
      (abs_oracleLoss_sub_biasedRisk_le_envelope hσ hh hn hb θ hθ X ω (hdhat_mem ω))
    have h2 : biasedRisk σ h (c ω) (fun i ↦ X i ω) - oracleLoss θ (c ω) (fun i ↦ X i ω) ≤
        Env ω := by
      have habs : |biasedRisk σ h (c ω) (fun i ↦ X i ω) -
          oracleLoss θ (c ω) (fun i ↦ X i ω)| =
          |oracleLoss θ (c ω) (fun i ↦ X i ω) - biasedRisk σ h (c ω) (fun i ↦ X i ω)| :=
        abs_sub_comm _ _
      exact (le_abs_self _).trans (habs.trans_le
        (abs_oracleLoss_sub_biasedRisk_le_envelope hσ hh hn hb θ hθ X ω (hc_mem ω)))
    linarith [hopt ω]
  have hint_E₁ : ∫ ω, E₁ ω ∂P ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by
    have h1 := integral_abs_inv_mul_sum_sq_sub_le hn θ hindep hlaw
    have hrt2 : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hrew : σ ^ 2 * √(2 / (n : ℝ)) = √2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * σ ^ 2 := by
      rw [Real.sqrt_div zero_le_two, div_eq_mul_inv, inv_sqrt_nat_eq_rpow]
      ring
    have hσ2 : σ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hσ.le hσ_le_L 2
    exact h1.trans (hrew.trans_le (mul_le_mul
      (mul_le_mul_of_nonneg_right hrt2 hrpow_nn) hσ2 (sq_nonneg σ) (by positivity)))
  have hint_E₂ : ∫ ω, E₂ ω ∂P ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by
    rw [show E₂ = fun ω ↦ 2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i) * θ i| from rfl,
      integral_const_mul]
    have h1 := integral_abs_inv_mul_sum_sub_mul_theta_le hσ.le hn θ hθ hindep hlaw
    have hrew : 2 * (σ * C_n / √(n : ℝ)) = 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (σ * C_n) := by
      rw [div_eq_mul_inv, inv_sqrt_nat_eq_rpow]; ring
    have hprod : σ * C_n ≤ L ^ 2 := by
      rw [sq]; exact mul_le_mul hσ_le_L hCn_le_L hCn_nn hL_nn
    exact (mul_le_mul_of_nonneg_left h1 two_pos.le).trans
      (hrew.trans_le (mul_le_mul_of_nonneg_left hprod (by positivity)))
  have hint_E₃ : ∫ ω, E₃ ω ∂P ≤ 4 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by
    rw [show E₃ = fun ω ↦ 2 * (M ω * Zbar ω) from rfl, integral_const_mul]
    have hcs := integral_mul_le_sqrt_mul_sqrt_pwl hM_nn (fun _ ↦ abs_nonneg _) hM_lp hZbar_lp
    have hZ_sq : ∫ ω, (Zbar ω) ^ 2 ∂P = σ ^ 2 / (n : ℝ) := by
      rw [show (fun ω ↦ (Zbar ω) ^ 2) = fun ω ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i)) ^ 2
        from funext fun ω ↦ sq_abs _]
      exact integral_inv_mul_sum_sub_sq_eq hn θ hindep hlaw
    have hZ_sqrt : √(∫ ω, (Zbar ω) ^ 2 ∂P) = σ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [hZ_sq, Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le, div_eq_mul_inv,
        inv_sqrt_nat_eq_rpow]
    have hprod : √(∫ ω, (M ω) ^ 2 ∂P) * √(∫ ω, (Zbar ω) ^ 2 ∂P) ≤
        2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by
      rw [hZ_sqrt]
      calc √(∫ ω, (M ω) ^ 2 ∂P) * (σ * (n : ℝ) ^ (-(1 / 2 : ℝ)))
          ≤ (2 * L) * (L * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul hM_sqrt (mul_le_mul_of_nonneg_right hσ_le_L hrpow_nn)
              (by positivity) (by positivity)
        _ = 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by ring
    linarith [hcs, hprod]
  have hint_E₄ : ∫ ω, E₄ ω ∂P ≤ 1120 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by
    rw [show E₄ = fun ω ↦ 4 * (M ω * Wbv ω) from rfl, integral_const_mul]
    have hcs := integral_mul_le_sqrt_mul_sqrt_pwl hM_nn hWbv_nn hM_lp hWbv_lp
    have hW_sq_le : ∫ ω, (Wbv ω) ^ 2 ∂P ≤ (140 * σ) ^ 2 / (n : ℝ) :=
      (integral_sup_unitBVClass_weighted_sq_le hn θ hindep hlaw).trans
        (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg σ]) (Nat.cast_nonneg n))
    have hW_sqrt : √(∫ ω, (Wbv ω) ^ 2 ∂P) ≤ 140 * σ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      refine (Real.sqrt_le_sqrt hW_sq_le).trans_eq ?_
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity), div_eq_mul_inv,
        inv_sqrt_nat_eq_rpow]
    have hprod : √(∫ ω, (M ω) ^ 2 ∂P) * √(∫ ω, (Wbv ω) ^ 2 ∂P) ≤
        280 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by
      calc √(∫ ω, (M ω) ^ 2 ∂P) * √(∫ ω, (Wbv ω) ^ 2 ∂P)
          ≤ (2 * L) * (140 * L * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul hM_sqrt
              (hW_sqrt.trans (mul_le_mul_of_nonneg_right (by linarith) hrpow_nn))
              (Real.sqrt_nonneg _) (by positivity)
        _ = 280 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by ring
    linarith [hcs, hprod]
  have hint_E₅ : ∫ ω, E₅ ω ∂P ≤ 10 * (h ^ 2 / σ) * L := by
    rw [show E₅ = fun ω ↦ (5 * (h ^ 2 / σ)) * M ω from rfl, integral_const_mul]
    have hM1 : ∫ ω, M ω ∂P ≤ 2 * L := by
      have hcs := integral_mul_le_sqrt_mul_sqrt_pwl (fun _ ↦ zero_le_one) hM_nn
        (memLp_const 1) hM_lp
      have h1_sq : √(∫ _ : Ω, (1 : ℝ) ^ 2 ∂P) = 1 := by simp
      rw [h1_sq, one_mul] at hcs
      simpa only [one_mul] using hcs.trans hM_sqrt
    exact (mul_le_mul_of_nonneg_left hM1 (by positivity)).trans_eq (by ring)
  have hint_E₆ : ∫ ω, E₆ ω ∂P ≤ 1120 * (σ ^ 2 / (h * √(n : ℝ))) * L := by
    rw [show E₆ = fun ω ↦ (2 * σ ^ 2) * Rpen ω from rfl, integral_const_mul]
    have h1 := integral_sup_classC0_penalty_err_le hσ hh hn hb θ hθ hindep hlaw
    have hlog_le : C_n + b + σ * √(Real.log (2 * (n : ℝ))) ≤ L := by
      dsimp only [L]
      gcongr
      linarith
    have h2 : ∫ ω, Rpen ω ∂P ≤ 560 * (h * √(n : ℝ))⁻¹ * L :=
      h1.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    calc 2 * σ ^ 2 * ∫ ω, Rpen ω ∂P
        ≤ 2 * σ ^ 2 * (560 * (h * √(n : ℝ))⁻¹ * L) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1120 * (σ ^ 2 / (h * √(n : ℝ))) * L := by ring
  have hint_Env : ∫ ω, Env ω ∂P ≤
      1128 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 +
        1120 * (h ^ 2 / σ + σ ^ 2 / (h * √(n : ℝ))) * L := by
    have hsplit : ∫ ω, Env ω ∂P =
        ∫ ω, E₁ ω ∂P + ∫ ω, E₂ ω ∂P + ∫ ω, E₃ ω ∂P +
          ∫ ω, E₄ ω ∂P + ∫ ω, E₅ ω ∂P + ∫ ω, E₆ ω ∂P := by
      have h12 : Integrable (fun ω ↦ E₁ ω + E₂ ω) P := hE₁_int.add hE₂_int
      have h123 : Integrable (fun ω ↦ E₁ ω + E₂ ω + E₃ ω) P := h12.add hE₃_int
      have h1234 : Integrable (fun ω ↦ E₁ ω + E₂ ω + E₃ ω + E₄ ω) P := h123.add hE₄_int
      have h12345 : Integrable (fun ω ↦ E₁ ω + E₂ ω + E₃ ω + E₄ ω + E₅ ω) P := h1234.add hE₅_int
      dsimp only [Env]
      rw [integral_add h12345 hE₆_int, integral_add h1234 hE₅_int,
        integral_add h123 hE₄_int, integral_add h12 hE₃_int, integral_add hE₁_int hE₂_int]
    rw [hsplit]
    have hh_nn : 0 ≤ (h ^ 2 / σ) * L := by positivity
    have hhn_nn : 0 ≤ (σ ^ 2 / (h * √(n : ℝ))) * L := by positivity
    linarith [hint_E₁, hint_E₂, hint_E₃, hint_E₄, hint_E₅, hint_E₆]
  rw [seqRisk_def, ← integral_sub hdhat_int hc_int]
  calc ∫ ω, (oracleLoss θ (dhat ω) (fun i ↦ X i ω) -
          oracleLoss θ (c ω) (fun i ↦ X i ω)) ∂P
      ≤ ∫ ω, (ε + 2 * Env ω) ∂P :=
        integral_mono (hdhat_int.sub hc_int) ((integrable_const ε).add (hEnv_int.const_mul 2)) hpt
    _ = ε + 2 * ∫ ω, Env ω ∂P := by
        rw [integral_add (integrable_const ε) (hEnv_int.const_mul 2), integral_const,
          probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    _ ≤ ε + 2260 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 +
          2240 * (h ^ 2 / σ + σ ^ 2 / (h * √(n : ℝ))) * L := by
        have hnn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by positivity
        linarith [hint_Env]

end EstimationError

/-! ### 3. Excess-Risk Bounds over `classC0` and `classD0` -/

section ExcessRiskAndRates

private lemma integrable_oracleLoss_oracleEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    Integrable (fun ω ↦ oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) P := by
  obtain ⟨Mo, _, hMo⟩ := oracleEst_abs_le_const hσ hn θ
  have hterm : ∀ i : Fin n, Integrable (fun ω ↦ (θ i - oracleEst σ θ (X i ω)) ^ 2) P := fun i ↦
    (MemLp.of_bound ((measurable_const.sub
      (continuous_oracleEst_pwl hσ hn θ).measurable).comp_aemeasurable
      (hlaw i).aemeasurable).aestronglyMeasurable
      (|θ i| + Mo) (ae_of_all _ fun ω ↦ by
        dsimp only [Function.comp_def, Pi.sub_apply]; rw [Real.norm_eq_abs]
        linarith [abs_sub (θ i) (oracleEst σ θ (X i ω)), hMo (X i ω)])).integrable_sq
  simp_rw [oracleLoss_def]
  exact (integrable_finsetSum Finset.univ fun i _ ↦ hterm i).const_mul (n : ℝ)⁻¹

private lemma approx_poly_le_sixteen_sq {σ b C_n : ℝ} (hσ : 0 < σ) (hb : 0 ≤ b)
    (hCn : 0 ≤ C_n) {n : ℕ} (hn : 1 ≤ n) :
    5 * σ ^ 2 * Real.log (n : ℝ) + 4 * σ * (4 * C_n + b) * √(Real.log (n : ℝ)) +
      (b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2) ≤
      16 * (C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlog_le : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) + 1 := by
    have hle2 : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  let S := σ * √(Real.log (2 * (n : ℝ)) + 1)
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hsig_sqrt : σ * √(Real.log (n : ℝ)) ≤ S :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le) hσ.le
  have hsig_sq : σ ^ 2 * Real.log (n : ℝ) ≤ S ^ 2 := by
    dsimp only [S]
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    exact mul_le_mul_of_nonneg_left hlog_le (sq_nonneg σ)
  have hmid : 4 * σ * (4 * C_n + b) * √(Real.log (n : ℝ)) ≤
      4 * (4 * C_n + b) * S := by
    calc 4 * σ * (4 * C_n + b) * √(Real.log (n : ℝ))
        = 4 * (4 * C_n + b) * (σ * √(Real.log (n : ℝ))) := by ring
      _ ≤ 4 * (4 * C_n + b) * S :=
          mul_le_mul_of_nonneg_left hsig_sqrt (by positivity)
  nlinarith [hsig_sq, hmid, mul_nonneg hCn hb, mul_nonneg hCn hS_nn, mul_nonneg hb hS_nn,
    sq_nonneg C_n, sq_nonneg b, sq_nonneg S]

private lemma pwc_excess_risk_le_of_clip_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) {n : ℕ} (hn : 3 ≤ n) {b C_n ε : ℝ} (hb : 0 ≤ b)
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ}
    (hdhat_mem : ∀ ω, dhat ω ∈ classC0 (by omega : 0 < n) b (fun i ↦ X i ω))
    (hdhat_comp : ∀ ω, ∀ d ∈ classD0 (by omega : 0 < n) b (fun i ↦ X i ω),
      biasedRisk σ h (dhat ω) (fun i ↦ X i ω) ≤ biasedRisk σ h d (fun i ↦ X i ω) + ε)
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P) :
    let L := C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)
    seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ) ≤
      ε + 2260 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 +
        2240 * (h ^ 2 / σ + σ ^ 2 / (h * √(n : ℝ))) * L +
        96 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) * L ^ 2 := by
  classical
  intro L
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hn0 : 0 < n := by omega
  have hCn_nn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, hn0⟩)).trans (hθ ⟨0, hn0⟩)
  let a : Ω → ℝ := fun ω ↦ sampleMin hn0 (fun i ↦ X i ω) - b
  let B : Ω → ℝ := fun ω ↦ sampleMax hn0 (fun i ↦ X i ω) + b
  let E_good : Set Ω := {ω | oracleEst σ θ ∈ classD1 σ hn0 b (fun i ↦ X i ω)}
  let c : Ω → ℝ → ℝ := fun ω ↦
    if oracleEst σ θ ∈ classD1 σ hn0 b (fun i ↦ X i ω) then oracleEst σ θ
    else if oracleLoss θ (fun _ ↦ a ω) (fun i ↦ X i ω) ≤
        oracleLoss θ (fun _ ↦ B ω) (fun i ↦ X i ω) then
      fun _ ↦ a ω
    else fun _ ↦ B ω
  have hc_mem_D0 : ∀ ω, c ω ∈ classD0 hn0 b (fun i ↦ X i ω) := fun ω ↦ by
    have hle_mm := sampleMin_le_sampleMax hn0 (fun i ↦ X i ω)
    dsimp only [c]
    split_ifs with h1 _
    · exact classD1_subset_classD0 σ hn0 b _ h1
    · exact mem_classD0_iff.mpr ⟨fun _ ↦ ⟨le_rfl, by dsimp [a, B]; linarith⟩, monotone_const⟩
    · exact mem_classD0_iff.mpr ⟨fun _ ↦ ⟨by dsimp [a, B]; linarith, le_rfl⟩, monotone_const⟩
  have hc_mem_C0 : ∀ ω, c ω ∈ classC0 hn0 b (fun i ↦ X i ω) :=
    fun ω ↦ classD0_subset_classC0 hn0 b _ (hc_mem_D0 ω)
  have hX_vec : AEMeasurable (fun ω (i : Fin n) ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable
  have ha_meas : AEMeasurable a P :=
    ((measurable_sampleMin hn0).comp_aemeasurable hX_vec).sub_const b
  have hB_meas : AEMeasurable B P :=
    ((measurable_sampleMax hn0).comp_aemeasurable hX_vec).add_const b
  have hloss_const_meas : ∀ {r : Ω → ℝ}, AEMeasurable r P →
      AEMeasurable (fun ω ↦ oracleLoss θ (fun _ ↦ r ω) (fun i ↦ X i ω)) P :=
    fun {r} hr ↦ by
      rw [funext fun ω ↦ oracleLoss_def θ (fun _ ↦ r ω) (fun i ↦ X i ω)]
      exact (by fun_prop : Continuous fun y : ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (θ i - y) ^ 2)
        |>.measurable.comp_aemeasurable hr
  have horacle_int := integrable_oracleLoss_oracleEst hσ hn0 θ hlaw
  have hE_null : NullMeasurableSet E_good P :=
    nullMeasurableSet_oracleEst_mem_classD1 hσ hn0 b θ fun i ↦ (hlaw i).aemeasurable
  have hc_loss_eq : (fun ω ↦ oracleLoss θ (c ω) (fun i ↦ X i ω)) =
      fun ω ↦ E_good.indicator (fun ω' ↦ oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω')) ω +
        E_goodᶜ.indicator (fun ω' ↦
          min (oracleLoss θ (fun _ ↦ a ω') (fun i ↦ X i ω'))
              (oracleLoss θ (fun _ ↦ B ω') (fun i ↦ X i ω'))) ω := by
    ext ω
    by_cases hω : ω ∈ E_good
    · have hmem : oracleEst σ θ ∈ classD1 σ hn0 b (fun i ↦ X i ω) := hω
      have hnotc : ω ∉ E_goodᶜ := fun hc ↦ hc hω
      dsimp only [c]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn, indicator_of_mem hω,
        indicator_of_notMem hnotc, add_zero]
    · have hnot : oracleEst σ θ ∉ classD1 σ hn0 b (fun i ↦ X i ω) := hω
      have hmemc : ω ∈ E_goodᶜ := hω
      dsimp only [c]
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot, indicator_of_notMem hω,
        indicator_of_mem hmemc, zero_add]
      split_ifs with hle
      · exact (min_eq_left hle).symm
      · exact (min_eq_right (le_of_not_ge hle)).symm
  have hc_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (c ω) (fun i ↦ X i ω)) P := by
    rw [hc_loss_eq]
    exact (horacle_int.aestronglyMeasurable.indicator₀ hE_null).add
      (((hloss_const_meas ha_meas).min
        (hloss_const_meas hB_meas)).aestronglyMeasurable.indicator₀ hE_null.compl)
  have hest := pwc_c0_estimation_error_le hσ hh hn0 hb θ hθ hindep hlaw hdhat_mem hc_mem_C0
    (fun ω ↦ hdhat_comp ω (c ω) (hc_mem_D0 ω)) hdhat_meas hc_meas
  have hc_int : Integrable (fun ω ↦ oracleLoss θ (c ω) (fun i ↦ X i ω)) P :=
    integrable_oracleLoss_of_mem_classC0 hn0 θ hθ hlaw hc_mem_C0 hc_meas
  have h_lo : ∀ ω, sampleMin hn0 θ < sampleMin hn0 (fun i ↦ X i ω) - b →
      oracleLoss θ (c ω) (fun i ↦ X i ω) ≤
        oracleLoss θ (fun _ ↦ sampleMin hn0 (fun i ↦ X i ω) - b) (fun i ↦ X i ω) :=
    fun ω hlt ↦ by
      have hnot : oracleEst σ θ ∉ classD1 σ hn0 b (fun i ↦ X i ω) := fun hm ↦
        hlt.not_ge ((oracleEst_mem_classD1_iff hσ hn0).mp hm).1
      dsimp only [c]; rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot]
      split_ifs with hle
      · exact le_rfl
      · exact le_of_not_ge hle
  have h_hi : ∀ ω, sampleMax hn0 (fun i ↦ X i ω) + b < sampleMax hn0 θ →
      oracleLoss θ (c ω) (fun i ↦ X i ω) ≤
        oracleLoss θ (fun _ ↦ sampleMax hn0 (fun i ↦ X i ω) + b) (fun i ↦ X i ω) :=
    fun ω hlt ↦ by
      have hnot : oracleEst σ θ ∉ classD1 σ hn0 b (fun i ↦ X i ω) := fun hm ↦
        hlt.not_ge ((oracleEst_mem_classD1_iff hσ hn0).mp hm).2
      dsimp only [c]; rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot]
      split_ifs with hle
      · exact hle
      · exact le_rfl
  have hdiff_eq : (∫ ω, oracleLoss θ (c ω) (fun i ↦ X i ω) ∂P) -
        seqRiskFixed P θ X (oracleEst σ θ) =
      ∫ ω in E_goodᶜ, (oracleLoss θ (c ω) (fun i ↦ X i ω) -
        oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) ∂P := by
    rw [seqRiskFixed_def, ← integral_sub hc_int horacle_int,
      ← integral_indicator₀ hE_null.compl]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ E_good
    · have hmem : oracleEst σ θ ∈ classD1 σ hn0 b (fun i ↦ X i ω) := hω
      have hnotc : ω ∉ E_goodᶜ := fun hc ↦ hc hω
      rw [indicator_of_notMem hnotc]
      dsimp only [c]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn, sub_self]
    · have hmemc : ω ∈ E_goodᶜ := hω
      rw [indicator_of_mem hmemc]
  have hclip := setIntegral_oracleLoss_sub_oracleEst_le_of_clip hσ hn hb θ hθ hindep hlaw h_lo h_hi
  have hprob := measureReal_oracleEst_notMem_classD1_le hσ hn0 θ hlaw hb
  have hpoly := approx_poly_le_sixteen_sq hσ hb hCn_nn (by omega : 1 ≤ n)
  have happrox : (∫ ω, oracleLoss θ (c ω) (fun i ↦ X i ω) ∂P) -
        seqRiskFixed P θ X (oracleEst σ θ) ≤
      96 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) * L ^ 2 := by
    rw [hdiff_eq]
    calc ∫ ω in E_goodᶜ, (oracleLoss θ (c ω) (fun i ↦ X i ω) -
            oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) ∂P
        ≤ (5 * σ ^ 2 * Real.log (n : ℝ) + 4 * σ * (4 * C_n + b) * √(Real.log (n : ℝ)) +
            (b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2)) * P.real E_goodᶜ := hclip
      _ ≤ (16 * L ^ 2) * (6 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2))) :=
          mul_le_mul hpoly hprob measureReal_nonneg (by positivity)
      _ = 96 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) * L ^ 2 := by ring
  linarith [hest, happrox]

/-- Finite-sample compound excess-risk upper bound for $\varepsilon$-minimizers of `biasedRisk`
over `classC0` (`\ref{corollary-pwc-rate}`) for arbitrary $b \ge 0$, $h > 0$, and $n \ge 3$. -/
theorem pwc_c0_excess_risk_le_of_b_h {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) {n : ℕ} (hn : 3 ≤ n) {b C_n ε : ℝ} (hb : 0 ≤ b)
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ}
    (hdhat_mem : ∀ ω, dhat ω ∈ classC0 (by omega : 0 < n) b (fun i ↦ X i ω))
    (hdhat_opt : ∀ ω, ∀ d ∈ classC0 (by omega : 0 < n) b (fun i ↦ X i ω),
      biasedRisk σ h (dhat ω) (fun i ↦ X i ω) ≤ biasedRisk σ h d (fun i ↦ X i ω) + ε)
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P) :
    let L := C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)
    seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ) ≤
      ε + 2260 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 +
        2240 * (h ^ 2 / σ + σ ^ 2 / (h * √(n : ℝ))) * L +
        96 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) * L ^ 2 :=
  pwc_excess_risk_le_of_clip_core hσ hh hn hb θ hθ hindep hlaw hdhat_mem
    (fun ω d hd ↦ hdhat_opt ω d (classD0_subset_classC0 (by omega : 0 < n) b _ hd)) hdhat_meas

/-- Finite-sample compound excess-risk upper bound for $\varepsilon$-minimizers of `biasedRisk`
over `classD0` (`\ref{thrm-pwc-rate}`) for arbitrary $b \ge 0$, $h > 0$, and $n \ge 3$. -/
theorem pwc_d0_excess_risk_le_of_b_h {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) {n : ℕ} (hn : 3 ≤ n) {b C_n ε : ℝ} (hb : 0 ≤ b)
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ}
    (hdhat_mem : ∀ ω, dhat ω ∈ classD0 (by omega : 0 < n) b (fun i ↦ X i ω))
    (hdhat_opt : ∀ ω, ∀ d ∈ classD0 (by omega : 0 < n) b (fun i ↦ X i ω),
      biasedRisk σ h (dhat ω) (fun i ↦ X i ω) ≤ biasedRisk σ h d (fun i ↦ X i ω) + ε)
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P) :
    let L := C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)
    seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ) ≤
      ε + 2260 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 +
        2240 * (h ^ 2 / σ + σ ^ 2 / (h * √(n : ℝ))) * L +
        96 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) * L ^ 2 :=
  pwc_excess_risk_le_of_clip_core hσ hh hn hb θ hθ hindep hlaw
    (fun ω ↦ classD0_subset_classC0 (by omega : 0 < n) b _ (hdhat_mem ω)) hdhat_opt hdhat_meas

private lemma log_gt_one_of_three_le' {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp 1 < (n : ℝ) :=
    lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)) hn3
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp

private lemma max_one_sq_eq {σ : ℝ} (hσ : 0 < σ) : (max 1 σ) ^ 2 = max 1 (σ ^ 2) := by
  rcases le_or_gt σ 1 with hle | hgt
  · have hsq : σ ^ 2 ≤ 1 := by nlinarith
    rw [max_eq_left hle, max_eq_left hsq, one_pow]
  · have hsq : 1 ≤ σ ^ 2 := by nlinarith
    rw [max_eq_right hgt.le, max_eq_right hsq]

private lemma scale_L_le_of_pwc_b {σ C_n : ℝ} (hσ : 0 < σ) (hCn : 0 ≤ C_n) {n : ℕ}
    (hn : 3 ≤ n) :
    let b := √((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))
    let L := C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)
    L ≤ 4 * max 1 σ * (C_n + √(Real.log (n : ℝ))) ∧
      L ^ 2 ≤ 16 * max 1 (σ ^ 2) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by
  intro b L
  have hlog1 : 1 < Real.log (n : ℝ) := log_gt_one_of_three_le' hn
  have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hlog2n : Real.log (2 * (n : ℝ)) + 1 ≤ 4 * Real.log (n : ℝ) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have hsqrt2n : √(Real.log (2 * (n : ℝ)) + 1) ≤ 2 * √(Real.log (n : ℝ)) := by
    refine (Real.sqrt_le_sqrt hlog2n).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
  have hb_le : b ≤ 2 * σ * √(Real.log (n : ℝ)) := by
    dsimp only [b]
    have hle : (8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ) ≤
        (2 * σ * √(Real.log (n : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ Real.log (n : ℝ))]
      nlinarith [sq_nonneg σ]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  have h1_le_max : 1 ≤ max 1 σ := le_max_left 1 σ
  have hσ_le_max : σ ≤ max 1 σ := le_max_right 1 σ
  have hL_le : L ≤ 4 * max 1 σ * (C_n + √(Real.log (n : ℝ))) := by
    have hL1 : L ≤ C_n + 4 * σ * √(Real.log (n : ℝ)) := by
      dsimp only [L]
      linarith [hb_le, mul_le_mul_of_nonneg_left hsqrt2n hσ.le]
    have hCn_le : C_n ≤ 4 * max 1 σ * C_n := by nlinarith
    have hsig_le : 4 * σ * √(Real.log (n : ℝ)) ≤ 4 * max 1 σ * √(Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith
  have hL_nn : 0 ≤ L := by
    dsimp only [L, b]; positivity
  refine ⟨hL_le, ?_⟩
  calc L ^ 2 ≤ (4 * max 1 σ * (C_n + √(Real.log (n : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ hL_nn hL_le 2
    _ = 16 * (max 1 σ) ^ 2 * (C_n + √(Real.log (n : ℝ))) ^ 2 := by ring
    _ = 16 * max 1 (σ ^ 2) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by rw [max_one_sq_eq hσ]

private lemma pwc_rate_algebra {σ h c₁ c₂ C_n : ℝ} (hσ : 0 < σ) (hc₁_pos : 0 < c₁)
    (hc₂_pos : 0 < c₂) (hCn : 0 ≤ C_n) {n : ℕ} (hn : 3 ≤ n)
    (hc₁ : c₁ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ h)
    (hc₂ : h ≤ c₂ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ))) :
    let b := √((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))
    let L := C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)
    let R := (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2) *
      (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C_n + √(Real.log (n : ℝ))) ^ 2
    0 < h ∧
      2260 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 +
        2240 * (h ^ 2 / σ + σ ^ 2 / (h * √(n : ℝ))) * L +
        96 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) * L ^ 2 ≤ 47000 * R ∧
      11200 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 ≤ 180000 * R := by
  intro b L R
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hc₁
  have hlog1 : 1 < Real.log (n : ℝ) := log_gt_one_of_three_le' hn
  have hsqrt1 : 1 ≤ C_n + √(Real.log (n : ℝ)) := by
    have : 1 < √(Real.log (n : ℝ)) := Real.lt_sqrt_of_sq_lt (by simpa using hlog1)
    linarith
  obtain ⟨hL_le, hL2_le⟩ := scale_L_le_of_pwc_b hσ hCn hn
  have hrpow_half_le : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hrpow_third_nn : 0 ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hn_pos.le _
  have hexp_eq : (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hrad_nn : 0 ≤ (8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ) := by positivity
    dsimp only [b]
    rw [Real.sq_sqrt hrad_nn,
      show -((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ)) / (2 * σ ^ 2) =
        (-(4 / 3 : ℝ)) * Real.log (n : ℝ) by field_simp [hσ.ne']; ring,
      mul_comm (-(4 / 3 : ℝ)) (Real.log (n : ℝ)), Real.exp_mul, Real.exp_log hn_pos]
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    congr 1; ring
  have hh2_le : h ^ 2 / σ ≤ c₂ ^ 2 * σ * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hsq : h ^ 2 ≤ c₂ ^ 2 * σ ^ 2 * ((n : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2 :=
      (pow_le_pow_left₀ hh_pos.le hc₂ 2).trans_eq (by ring)
    have hrp2 : ((n : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2 = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
      congr 1; norm_num
    rw [hrp2] at hsq
    exact (div_le_div_of_nonneg_right hsq hσ.le).trans_eq (by field_simp [hσ.ne'])
  have hhn_le : σ ^ 2 / (h * √(n : ℝ)) ≤ c₁⁻¹ * σ * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hlb : c₁ * σ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ h * √(n : ℝ) := by
      calc c₁ * σ * (n : ℝ) ^ (1 / 3 : ℝ)
          = (c₁ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ))) * √(n : ℝ) := by
            rw [Real.sqrt_eq_rpow, mul_assoc (c₁ * σ), ← Real.rpow_add hn_pos]
            congr 2; norm_num
        _ ≤ h * √(n : ℝ) := mul_le_mul_of_nonneg_right hc₁ (Real.sqrt_nonneg _)
    have hinv := inv_anti₀ (by positivity : 0 < c₁ * σ * (n : ℝ) ^ (1 / 3 : ℝ)) hlb
    calc σ ^ 2 / (h * √(n : ℝ))
        = σ ^ 2 * (h * √(n : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ σ ^ 2 * (c₁ * σ * (n : ℝ) ^ (1 / 3 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (sq_nonneg σ)
      _ = c₁⁻¹ * σ * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by field_simp [hc₁_pos.ne', hσ.ne']
      _ = c₁⁻¹ * σ * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [← Real.rpow_neg hn_pos.le]
  let Q := max 1 (σ ^ 2) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C_n + √(Real.log (n : ℝ))) ^ 2
  have hQ_nn : 0 ≤ Q := by dsimp [Q]; positivity
  have h1_le_c : 1 ≤ 1 + c₂ ^ 2 + c₁⁻¹ := by
    have : 0 ≤ c₂ ^ 2 + c₁⁻¹ := by positivity
    linarith
  have hc_le_c : c₂ ^ 2 + c₁⁻¹ ≤ 1 + c₂ ^ 2 + c₁⁻¹ := by linarith
  have hterm1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 ≤ 16 * R := by
    calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2
        ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) *
            (16 * max 1 (σ ^ 2) * (C_n + √(Real.log (n : ℝ))) ^ 2) :=
          mul_le_mul hrpow_half_le hL2_le (sq_nonneg L) hrpow_third_nn
      _ = 16 * (1 * Q) := by dsimp [Q]; ring
      _ ≤ 16 * ((1 + c₂ ^ 2 + c₁⁻¹) * Q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le_c hQ_nn) (by norm_num)
      _ = 16 * R := by dsimp [R, Q]; ring
  have hterm3 : (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) * L ^ 2 ≤ 16 * R := by
    rw [hexp_eq]
    calc (n : ℝ) ^ (-(1 / 3 : ℝ)) * L ^ 2
        ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) *
            (16 * max 1 (σ ^ 2) * (C_n + √(Real.log (n : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left hL2_le hrpow_third_nn
      _ = 16 * (1 * Q) := by dsimp [Q]; ring
      _ ≤ 16 * ((1 + c₂ ^ 2 + c₁⁻¹) * Q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le_c hQ_nn) (by norm_num)
      _ = 16 * R := by dsimp [R, Q]; ring
  have hterm2 : (h ^ 2 / σ + σ ^ 2 / (h * √(n : ℝ))) * L ≤ 4 * R := by
    have hbw : h ^ 2 / σ + σ ^ 2 / (h * √(n : ℝ)) ≤
        (c₂ ^ 2 + c₁⁻¹) * σ * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by linarith [hh2_le, hhn_le]
    have hL_nn : 0 ≤ L := by dsimp [L, b]; positivity
    have hsig_max : σ * max 1 σ ≤ max 1 (σ ^ 2) := by
      rw [← max_one_sq_eq hσ, sq]
      exact mul_le_mul_of_nonneg_right (le_max_right 1 σ) (by positivity)
    have hlin_sq : C_n + √(Real.log (n : ℝ)) ≤ (C_n + √(Real.log (n : ℝ))) ^ 2 := by
      nlinarith [hsqrt1]
    calc (h ^ 2 / σ + σ ^ 2 / (h * √(n : ℝ))) * L
        ≤ ((c₂ ^ 2 + c₁⁻¹) * σ * (n : ℝ) ^ (-(1 / 3 : ℝ))) *
            (4 * max 1 σ * (C_n + √(Real.log (n : ℝ)))) :=
          mul_le_mul hbw hL_le hL_nn (by positivity)
      _ = 4 * (c₂ ^ 2 + c₁⁻¹) * (n : ℝ) ^ (-(1 / 3 : ℝ)) *
            ((σ * max 1 σ) * (C_n + √(Real.log (n : ℝ)))) := by ring
      _ ≤ 4 * (c₂ ^ 2 + c₁⁻¹) * (n : ℝ) ^ (-(1 / 3 : ℝ)) *
            (max 1 (σ ^ 2) * (C_n + √(Real.log (n : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsig_max hlin_sq (by linarith) (by positivity)) (by positivity)
      _ = 4 * ((c₂ ^ 2 + c₁⁻¹) * Q) := by dsimp [Q]; ring
      _ ≤ 4 * ((1 + c₂ ^ 2 + c₁⁻¹) * Q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_le_c hQ_nn) (by norm_num)
      _ = 4 * R := by dsimp [R, Q]; ring
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  exact ⟨hh_pos, by linarith [hterm1, hterm2, hterm3, hR_nn], by linarith [hterm1, hR_nn]⟩

/-- Excess-risk rate bound over `classC0` (`\ref{corollary-pwc-rate}`) for
$b_n = \sqrt{(8/3)\sigma^2 \log n}$ and $c_1 \sigma n^{-1/6} \le h_n \le c_2 \sigma n^{-1/6}$. -/
theorem pwc_c0_excess_risk_le_of_h_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ h c₁ c₂ : ℝ} (hσ : 0 < σ) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) {n : ℕ} (hn : 3 ≤ n)
    {C_n ε : ℝ} (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    (hc₁ : c₁ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ h)
    (hc₂ : h ≤ c₂ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)))
    {dhat : Ω → ℝ → ℝ}
    (hdhat_mem : ∀ ω, dhat ω ∈ classC0 (by omega : 0 < n)
      (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X i ω))
    (hdhat_opt : ∀ ω, ∀ d ∈ classC0 (by omega : 0 < n)
        (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X i ω),
      biasedRisk σ h (dhat ω) (fun i ↦ X i ω) ≤ biasedRisk σ h d (fun i ↦ X i ω) + ε)
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P) :
    seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ) ≤
      ε + 47000 * (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2) *
        (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by
  have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, by omega⟩)).trans (hθ ⟨0, by omega⟩)
  obtain ⟨hh_pos, hub, _⟩ := pwc_rate_algebra hσ hc₁_pos hc₂_pos hCn hn hc₁ hc₂
  have hmain := pwc_c0_excess_risk_le_of_b_h hσ hh_pos hn (Real.sqrt_nonneg _) θ hθ hindep hlaw
    hdhat_mem hdhat_opt hdhat_meas
  dsimp only at hmain
  linarith [hmain, hub]

/-- Excess-risk rate bound over `classD0` (`\ref{thrm-pwc-rate}`) for
$b_n = \sqrt{(8/3)\sigma^2 \log n}$ and $c_1 \sigma n^{-1/6} \le h_n \le c_2 \sigma n^{-1/6}$. -/
theorem pwc_d0_excess_risk_le_of_h_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ h c₁ c₂ : ℝ} (hσ : 0 < σ) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) {n : ℕ} (hn : 3 ≤ n)
    {C_n ε : ℝ} (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    (hc₁ : c₁ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ h)
    (hc₂ : h ≤ c₂ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)))
    {dhat : Ω → ℝ → ℝ}
    (hdhat_mem : ∀ ω, dhat ω ∈ classD0 (by omega : 0 < n)
      (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X i ω))
    (hdhat_opt : ∀ ω, ∀ d ∈ classD0 (by omega : 0 < n)
        (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X i ω),
      biasedRisk σ h (dhat ω) (fun i ↦ X i ω) ≤ biasedRisk σ h d (fun i ↦ X i ω) + ε)
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P) :
    seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ) ≤
      ε + 47000 * (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2) *
        (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by
  have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, by omega⟩)).trans (hθ ⟨0, by omega⟩)
  obtain ⟨hh_pos, hub, _⟩ := pwc_rate_algebra hσ hc₁_pos hc₂_pos hCn hn hc₁ hc₂
  have hmain := pwc_d0_excess_risk_le_of_b_h hσ hh_pos hn (Real.sqrt_nonneg _) θ hθ hindep hlaw
    hdhat_mem hdhat_opt hdhat_meas
  dsimp only at hmain
  linarith [hmain, hub]

/-- Two-sided excess-risk rate bound over `classC0` (`\ref{corollary-pwc-rate}`) combining
`pwc_c0_excess_risk_le_of_h_bounds` with the universal lower bound
`seqRisk_sub_oracleEst_lower_bound_of_mem_classC0`. -/
theorem pwc_c0_abs_excess_risk_le_of_h_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ h c₁ c₂ : ℝ} (hσ : 0 < σ) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) {n : ℕ} (hn : 3 ≤ n)
    {C_n ε : ℝ} (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    (hc₁ : c₁ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ h)
    (hc₂ : h ≤ c₂ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)))
    {dhat : Ω → ℝ → ℝ}
    (hdhat_mem : ∀ ω, dhat ω ∈ classC0 (by omega : 0 < n)
      (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X i ω))
    (hdhat_opt : ∀ ω, ∀ d ∈ classC0 (by omega : 0 < n)
        (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X i ω),
      biasedRisk σ h (dhat ω) (fun i ↦ X i ω) ≤ biasedRisk σ h d (fun i ↦ X i ω) + ε)
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P) :
    |seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ)| ≤
      ε + 180000 * (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2) *
        (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨ω₀, -⟩ := nonempty_of_measure_ne_zero (μ := P) (s := Set.univ) (by simp)
  have hε_nn : 0 ≤ ε := by linarith [hdhat_opt ω₀ (dhat ω₀) (hdhat_mem ω₀)]
  have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, by omega⟩)).trans (hθ ⟨0, by omega⟩)
  obtain ⟨_, _, hlb_alg⟩ := pwc_rate_algebra hσ hc₁_pos hc₂_pos hCn hn hc₁ hc₂
  have hub := pwc_c0_excess_risk_le_of_h_bounds hσ hc₁_pos hc₂_pos hn θ hθ hindep hlaw
    hc₁ hc₂ hdhat_mem hdhat_opt hdhat_meas
  have hlb := seqRisk_sub_oracleEst_lower_bound_of_mem_classC0 hσ (by omega : 0 < n)
    (Real.sqrt_nonneg _) θ hθ hindep hlaw hdhat_mem hdhat_meas
  have hR_nn : 0 ≤ (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2) *
      (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by positivity
  rw [abs_le]
  exact ⟨by linarith [hlb, hlb_alg, hε_nn], by linarith [hub, hR_nn]⟩

/-- Two-sided excess-risk rate bound over `classD0` (`\ref{thrm-pwc-rate}`) combining
`pwc_d0_excess_risk_le_of_h_bounds` with `seqRisk_sub_oracleEst_lower_bound_of_mem_classC0`. -/
theorem pwc_d0_abs_excess_risk_le_of_h_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ h c₁ c₂ : ℝ} (hσ : 0 < σ) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) {n : ℕ} (hn : 3 ≤ n)
    {C_n ε : ℝ} (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    (hc₁ : c₁ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ h)
    (hc₂ : h ≤ c₂ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)))
    {dhat : Ω → ℝ → ℝ}
    (hdhat_mem : ∀ ω, dhat ω ∈ classD0 (by omega : 0 < n)
      (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X i ω))
    (hdhat_opt : ∀ ω, ∀ d ∈ classD0 (by omega : 0 < n)
        (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X i ω),
      biasedRisk σ h (dhat ω) (fun i ↦ X i ω) ≤ biasedRisk σ h d (fun i ↦ X i ω) + ε)
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P) :
    |seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ)| ≤
      ε + 180000 * (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2) *
        (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨ω₀, -⟩ := nonempty_of_measure_ne_zero (μ := P) (s := Set.univ) (by simp)
  have hε_nn : 0 ≤ ε := by linarith [hdhat_opt ω₀ (dhat ω₀) (hdhat_mem ω₀)]
  have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, by omega⟩)).trans (hθ ⟨0, by omega⟩)
  obtain ⟨_, _, hlb_alg⟩ := pwc_rate_algebra hσ hc₁_pos hc₂_pos hCn hn hc₁ hc₂
  have hub := pwc_d0_excess_risk_le_of_h_bounds hσ hc₁_pos hc₂_pos hn θ hθ hindep hlaw
    hc₁ hc₂ hdhat_mem hdhat_opt hdhat_meas
  have hlb := seqRisk_sub_oracleEst_lower_bound_of_mem_classC0 hσ (by omega : 0 < n)
    (Real.sqrt_nonneg _) θ hθ hindep hlaw
    (fun ω ↦ classD0_subset_classC0 (by omega : 0 < n) _ _ (hdhat_mem ω)) hdhat_meas
  have hR_nn : 0 ≤ (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2) *
      (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by positivity
  rw [abs_le]
  exact ⟨by linarith [hlb, hlb_alg, hε_nn], by linarith [hub, hR_nn]⟩

/-- Exact-ERM two-sided excess-risk bound for `IsBiasedC0Minimizer` (`\ref{corollary-pwc-rate}`). -/
theorem pwc_c0_abs_excess_risk_le_of_isBiasedC0Minimizer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {σ h c₁ c₂ : ℝ} (hσ : 0 < σ) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂)
    {n : ℕ} (hn : 3 ≤ n) {C_n : ℝ} (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    (hc₁ : c₁ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ h)
    (hc₂ : h ≤ c₂ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)))
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, IsBiasedC0Minimizer σ h (by omega : 0 < n)
      (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X i ω) (dhat ω))
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P) :
    |seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ)| ≤
      180000 * (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2) *
        (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by
  simpa only [zero_add] using pwc_c0_abs_excess_risk_le_of_h_bounds (ε := 0) hσ hc₁_pos hc₂_pos
    hn θ hθ hindep hlaw hc₁ hc₂ (fun ω ↦ (hdhat ω).1)
    (fun ω d hd ↦ by simpa only [add_zero] using (hdhat ω).2 d hd) hdhat_meas

/-- Exact-ERM two-sided excess-risk bound for `IsBiasedD0Minimizer` (`\ref{thrm-pwc-rate}`). -/
theorem pwc_d0_abs_excess_risk_le_of_isBiasedD0Minimizer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {σ h c₁ c₂ : ℝ} (hσ : 0 < σ) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂)
    {n : ℕ} (hn : 3 ≤ n) {C_n : ℝ} (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    (hc₁ : c₁ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ h)
    (hc₂ : h ≤ c₂ * σ * (n : ℝ) ^ (-(1 / 6 : ℝ)))
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, IsBiasedD0Minimizer σ h (by omega : 0 < n)
      (√((8 / 3 : ℝ) * σ ^ 2 * Real.log (n : ℝ))) (fun i ↦ X i ω) (dhat ω))
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P) :
    |seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ)| ≤
      180000 * (1 + c₂ ^ 2 + c₁⁻¹) * max 1 (σ ^ 2) *
        (n : ℝ) ^ (-(1 / 3 : ℝ)) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by
  simpa only [zero_add] using pwc_d0_abs_excess_risk_le_of_h_bounds (ε := 0) hσ hc₁_pos hc₂_pos
    hn θ hθ hindep hlaw hc₁ hc₂ (fun ω ↦ (hdhat ω).1)
    (fun ω d hd ↦ by simpa only [add_zero] using (hdhat ω).2 d hd) hdhat_meas

end ExcessRiskAndRates

end Papers.arxiv_2205_00336
