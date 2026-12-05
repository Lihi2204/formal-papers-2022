module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyong Zhang, Boyu Chen, Jianfeng Feng,
   Wenlian Lu, "On a framework of data assimilation for neuronal networks", arXiv:2206.02986,
   https://arxiv.org/abs/2206.02986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2206_02986.AsymptoticConsistency

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Asymptotic Normality of Hierarchical Maximum Likelihood Estimation

Formalization of the centered score-variance limit under Hellinger misspecification and the
repaired central limit theorem / Slutsky asymptotic normality for the hierarchical maximum
likelihood hyperparameter estimator (`\label{S3_Appendix}`) from Zhang, Chen, Feng, and Lu
("On a framework of data assimilation for neuronal networks", `arXiv:2206.02986v1`), proved under
standard Lean axioms.

## Main declarations

- `score_variance_tendsto`: convergence of the centered score variance under $p_j^{\mathrm{true}}$
  to the limiting Fisher information $K_\infty$.
- `empiricalSeqNegLogLik`: sequential empirical negative log-likelihood
  $L_{n, m_n}(\omega, h) = -\frac{1}{n} \sum_{i=0}^{n-1} \log p_{m_n}(h, Y_{n,i}(\omega))$.
- `mleHyperparam_asymptotic_normal`: standardized asymptotic normality
  $\sqrt{n K_\infty}(\hat{h}_n - \tilde{h}) \xrightarrow{d} \mathcal{N}(0, 1)$ along
  $m_n \to \infty$ with $\sqrt{n}\,\varepsilon(m_n) \to 0$.
- `mleHyperparam_asymptotic_normal_invFisher`: unstandardized asymptotic normality
  $\sqrt{n}(\hat{h}_n - \tilde{h}) \xrightarrow{d} \mathcal{N}(0, K_\infty^{-1})$.

## Source correspondence

- `On_a_framework_of_data_assimilation_for_neuronal_networks.tex`:
  `\label{Thm:1}` and `\label{S3_Appendix}` (Lyapunov/Lindeberg–Feller CLT and Slutsky ratio step).

## Formalization notes

1. **Signed rescaled error and $\sqrt{n}\,\varepsilon(m_n) \to 0$ rate (`\label{S3_Appendix}`)**:
   the source display writes $\sqrt{N}|\hat{h} - \tilde{h}|$ with an absolute value (which cannot
   converge to a centered Gaussian law since it is nonnegative) and omits the Hellinger bias rate
   $\sqrt{n}\,\varepsilon(m_n) \to 0$
   (`GaussianLocationModel.s3_asymptotic_normality_abs_and_rate_counterexample`). Removing the
   spurious absolute value and assuming $\sqrt{n}\,\varepsilon(m_n) \to 0$ yields both
   $\sqrt{n K_\infty}(\hat{h}_n - \tilde{h}) \xrightarrow{d} \mathcal{N}(0, 1)$ and
   $\sqrt{n}(\hat{h}_n - \tilde{h}) \xrightarrow{d} \mathcal{N}(0, K_\infty^{-1})$.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_02986

/-! ### Section 1: Score Variance Convergence and Sequential WLLN Transfer -/

section ScoreVarianceAndHelpers

private lemma integrable_of_int_one {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Y → ℝ} (hf : ∫ y, f y ∂ν = 1) : Integrable f ν :=
  Integrable.of_integral_ne_zero (by rw [hf]; exact one_ne_zero)

private lemma isProbabilityMeasure_withDensity_of_int_one {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {q : Y → ℝ} (hq_nn : ∀ y, 0 ≤ q y) (hq_int_one : ∫ y, q y ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity (fun y ↦ ENNReal.ofReal (q y))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_int_one hq_int_one)
      (Eventually.of_forall hq_nn), hq_int_one, ENNReal.ofReal_one]

private lemma tendsto_seq_avg_sub_ge
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (qSeq : ℕ → Y → ℝ) (hq_meas : ∀ n, Measurable (qSeq n)) (hq_nn : ∀ n y, 0 ≤ qSeq n y)
    (hq_int_one : ∀ n, ∫ y, qSeq n y ∂ν = 1)
    (Yobs : (n : ℕ) → Fin n → Ω n → Y)
    (hY_meas : ∀ n i, Measurable (Yobs n i)) (hY_indep : ∀ n, iIndepFun (Yobs n) (P n))
    (hY_law : ∀ n i, Measure.map (Yobs n i) (P n) =
      ν.withDensity (fun y ↦ ENNReal.ofReal (qSeq n y)))
    (g : ℕ → Y → ℝ) (c : ℕ → ℝ) (hg_meas : ∀ n, Measurable (g n))
    (hg2_int : ∀ n, Integrable (fun y ↦ g n y ^ 2 * qSeq n y) ν)
    {ε : ℕ → ℝ} {K C : ℝ}
    (hg2_le : ∀ n, ∫ y, g n y ^ 2 * qSeq n y ∂ν ≤ K)
    (hg_mean : ∀ n, |(∫ y, g n y * qSeq n y ∂ν) - c n| ≤ C * ε n)
    (hε : Tendsto ε atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (g n (Yobs n i ω) - c n)|}) atTop (𝓝 0) := by
  let μQ : ℕ → Measure Y := fun j ↦ ν.withDensity (fun y ↦ ENNReal.ofReal (qSeq j y))
  have : ∀ j, IsProbabilityMeasure (μQ j) :=
    fun j ↦ isProbabilityMeasure_withDensity_of_int_one (hq_nn j) (hq_int_one j)
  let P₂ : (n j : ℕ) → Measure (Fin n → Y) := fun n j ↦ Measure.pi (fun _ : Fin n ↦ μQ j)
  have hpi := (tendsto_withDensity_avg_sub_ge (P := P₂) qSeq hq_meas hq_nn
    (fun _ _ i v ↦ v i) (fun _ _ i ↦ measurable_pi_apply i)
    (fun _ _ ↦ iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun n j i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μQ j) i).map_eq)
    g c hg_meas hg2_int hg2_le hg_mean hε hη).comp (tendsto_id.prodMk tendsto_id)
  refine hpi.congr fun n ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  let Φ : Ω n → (Fin n → Y) := fun ω i ↦ Yobs n i ω
  have hΦ : Measurable Φ := Measurable.of_eval (hY_meas n)
  have hmap : (P n).map Φ = P₂ n n :=
    ((iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hY_meas n i).aemeasurable)).mp (hY_indep n)).trans
      (congrArg Measure.pi (funext (hY_law n)))
  let S : Set (Fin n → Y) := {v | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (g n (v i) - c n)|}
  have hS : MeasurableSet S :=
    (continuous_abs.measurable.comp
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        ((hg_meas n).comp (measurable_pi_apply i)).sub_const _).const_mul _)) measurableSet_Ici
  rw [Measure.real_def, Measure.real_def, ← hmap, Measure.map_apply hΦ hS]
  rfl

private lemma tendsto_seq_nonneg_avg_sub_ge
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (qSeq : ℕ → Y → ℝ) (pLim : Y → ℝ)
    (hq_meas : ∀ n, Measurable (qSeq n)) (hpLim_meas : Measurable pLim)
    (hq_nn : ∀ n y, 0 ≤ qSeq n y) (hpLim_nn : ∀ y, 0 ≤ pLim y)
    (hq_int_one : ∀ n, ∫ y, qSeq n y ∂ν = 1) (hpLim_int_one : ∫ y, pLim y ∂ν = 1)
    (Yobs : (n : ℕ) → Fin n → Ω n → Y)
    (hY_meas : ∀ n i, Measurable (Yobs n i)) (hY_indep : ∀ n, iIndepFun (Yobs n) (P n))
    (hY_law : ∀ n i, Measure.map (Yobs n i) (P n) =
      ν.withDensity (fun y ↦ ENNReal.ofReal (qSeq n y)))
    (H : Y → ℝ) (hH_meas : Measurable H) (hH_nn : ∀ y, 0 ≤ H y)
    (hH_int : ∀ n, Integrable (fun y ↦ H y * qSeq n y) ν)
    (hH_lim_int : Integrable (fun y ↦ H y * pLim y) ν)
    (hH_tendsto : Tendsto (fun n ↦ ∫ y, H y * qSeq n y ∂ν) atTop (𝓝 (∫ y, H y * pLim y ∂ν)))
    {ε : ℕ → ℝ} (hHell : ∀ n, densityHellingerDist ν (qSeq n) pLim ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, H (Yobs n i ω) - ∫ y, H y * pLim y ∂ν|})
      atTop (𝓝 0) := by
  let μQ : ℕ → Measure Y := fun j ↦ ν.withDensity (fun y ↦ ENNReal.ofReal (qSeq j y))
  have : ∀ j, IsProbabilityMeasure (μQ j) :=
    fun j ↦ isProbabilityMeasure_withDensity_of_int_one (hq_nn j) (hq_int_one j)
  let P₂ : (n j : ℕ) → Measure (Fin n → Y) := fun n j ↦ Measure.pi (fun _ : Fin n ↦ μQ j)
  have hpi := (tendsto_withDensity_nonneg_avg_sub_ge (P := P₂) qSeq pLim hq_meas hpLim_meas
    hq_nn hpLim_nn hq_int_one hpLim_int_one (fun _ _ i v ↦ v i)
    (fun _ _ i ↦ measurable_pi_apply i) (fun _ _ ↦ iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun n j i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μQ j) i).map_eq)
    H hH_meas hH_nn hH_int hH_lim_int hH_tendsto hHell hε hη).comp (tendsto_id.prodMk tendsto_id)
  refine hpi.congr fun n ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  let Φ : Ω n → (Fin n → Y) := fun ω i ↦ Yobs n i ω
  have hΦ : Measurable Φ := Measurable.of_eval (hY_meas n)
  have hmap : (P n).map Φ = P₂ n n :=
    ((iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hY_meas n i).aemeasurable)).mp (hY_indep n)).trans
      (congrArg Measure.pi (funext (hY_law n)))
  let S : Set (Fin n → Y) :=
    {v | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, H (v i) - ∫ y, H y * pLim y ∂ν|}
  have hS : MeasurableSet S :=
    (continuous_abs.measurable.comp
      (((Finset.measurable_sum Finset.univ fun i _ ↦
        hH_meas.comp (measurable_pi_apply i)).const_mul _).sub_const _)) measurableSet_Ici
  rw [Measure.real_def, Measure.real_def, ← hmap, Measure.map_apply hΦ hS]
  rfl

/-- **Centered score variance convergence under Hellinger misspecification**:
when the model Fisher information converges to $K_\infty$, fourth score moments are uniformly
bounded by $K$, and $d_{\mathrm{H}}(p_j(\tilde{h}), p_j^{\mathrm{true}}) \le 2\varepsilon_j \to 0$,
the variance of $\partial_h \log p_j(\tilde{h}, \cdot)$ under $p_j^{\mathrm{true}}$ converges to
$K_\infty$. -/
theorem score_variance_tendsto
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (p : ℕ → ℝ → Y → ℝ) (pTrue : ℕ → Y → ℝ)
    {s : Set ℝ} (hs : IsOpen s) (hTrue : ℝ) (hhTrue : hTrue ∈ s) (K KInf : ℝ)
    (hp_meas : ∀ j, ∀ h ∈ s, Measurable (p j h)) (hpTrue_meas : ∀ j, Measurable (pTrue j))
    (hp_diff : ∀ j y, DifferentiableAt ℝ (fun h ↦ p j h y) hTrue)
    (hp_pos : ∀ j y, 0 < p j hTrue y) (hpTrue_pos : ∀ j y, 0 < pTrue j y)
    (hp_int_one : ∀ j, ∫ y, p j hTrue y ∂ν = 1) (hpTrue_int_one : ∀ j, ∫ y, pTrue j y ∂ν = 1)
    (hp_score_sq_int : ∀ j, Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * p j hTrue y) ν)
    (hq_score_sq_int : ∀ j, Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * pTrue j y) ν)
    (hp_score_four_int : ∀ j, Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 4 * p j hTrue y) ν)
    (hq_score_four_int : ∀ j, Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 4 * pTrue j y) ν)
    (hp_score_four_le : ∀ j,
      ∫ y, (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 4 * p j hTrue y ∂ν ≤ K)
    (hq_score_four_le : ∀ j,
      ∫ y, (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 4 * pTrue j y ∂ν ≤ K)
    (hFisher_tendsto : Tendsto
      (fun j ↦ ∫ y, (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * p j hTrue y ∂ν)
      atTop (𝓝 KInf))
    (ε : ℕ → ℝ) (hHell_le : ∀ j, densityHellingerDist ν (p j hTrue) (pTrue j) ≤ 2 * ε j)
    (hHell_tendsto : Tendsto ε atTop (𝓝 0))
    (hμScore_lim : Tendsto
      (fun j ↦ ∫ y, deriv (fun t ↦ Real.log (p j t y)) hTrue * pTrue j y ∂ν) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ y, (deriv (fun t ↦ Real.log (p j t y)) hTrue -
      ∫ z, deriv (fun t ↦ Real.log (p j t z)) hTrue * pTrue j z ∂ν) ^ 2 * pTrue j y ∂ν)
      atTop (𝓝 KInf) := by
  let score : ℕ → Y → ℝ := fun j y ↦ deriv (fun t ↦ Real.log (p j t y)) hTrue
  let μScore : ℕ → ℝ := fun j ↦ ∫ y, score j y * pTrue j y ∂ν
  have hp_int : ∀ j, Integrable (p j hTrue) ν :=
    fun j ↦ integrable_of_int_one (hp_int_one j)
  have hq_int : ∀ j, Integrable (pTrue j) ν :=
    fun j ↦ integrable_of_int_one (hpTrue_int_one j)
  have hscore_meas : ∀ j, Measurable (score j) := fun j ↦
    measurable_log_deriv_loc hs hhTrue (p j) (hp_meas j) (hp_diff j)
      (fun y ↦ (hp_pos j y).ne')
  have hC_lim : Tendsto (fun j ↦ 4 * √(2 * K) * ε j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hHell_tendsto.const_mul (4 * √(2 * K))
  have hdiff_tendsto : Tendsto (fun j ↦
      ∫ y, score j y ^ 2 * pTrue j y ∂ν - ∫ y, score j y ^ 2 * p j hTrue y ∂ν)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j ↦ ?_) hC_lim
    rw [Real.norm_eq_abs, ← integral_sub (hq_score_sq_int j) (hp_score_sq_int j),
      show (fun y ↦ score j y ^ 2 * pTrue j y - score j y ^ 2 * p j hTrue y) =
        fun y ↦ score j y ^ 2 * (pTrue j y - p j hTrue y) from funext fun y ↦ by ring]
    have hb := abs_integral_mul_sub_le_two_mul_hellingerDist
      (hpTrue_meas j) (hp_meas j hTrue hhTrue)
      (fun y ↦ (hpTrue_pos j y).le) (fun y ↦ (hp_pos j y).le) (hq_int j) (hp_int j)
      ((hscore_meas j).pow_const 2) (by simpa only [← pow_mul] using hq_score_four_int j)
      (by simpa only [← pow_mul] using hp_score_four_int j)
    rw [densityHellingerDist_comm] at hb
    exact hellinger_transfer_ring
      (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hpTrue_pos j y).le)
      (by simpa only [← pow_mul] using hq_score_four_le j)
      (by simpa only [← pow_mul] using hp_score_four_le j)
      (densityHellingerDist_nonneg ν (p j hTrue) (pTrue j)) (hHell_le j) hb
  have hsq_true_tendsto : Tendsto (fun j ↦ ∫ y, score j y ^ 2 * pTrue j y ∂ν)
      atTop (𝓝 KInf) := by
    have h1 := hdiff_tendsto.add hFisher_tendsto
    rw [zero_add] at h1
    exact h1.congr fun j ↦ sub_add_cancel _ _
  have hvar_eq : ∀ j, ∫ y, (score j y - μScore j) ^ 2 * pTrue j y ∂ν =
      ∫ y, score j y ^ 2 * pTrue j y ∂ν - μScore j ^ 2 := fun j ↦ by
    have hsq_int : Integrable (fun y ↦ score j y ^ 2 * pTrue j y) ν := hq_score_sq_int j
    have h1 := integrable_mul_of_sq_mul (hscore_meas j) (hpTrue_meas j)
      (fun y ↦ (hpTrue_pos j y).le) (hq_int j) hsq_int
    have h2 : Integrable (fun y ↦ (2 * μScore j) * (score j y * pTrue j y)) ν := h1.const_mul _
    have h3 : Integrable (fun y ↦ μScore j ^ 2 * pTrue j y) ν := (hq_int j).const_mul _
    have hdiff_int : Integrable (fun y ↦ score j y ^ 2 * pTrue j y -
        (2 * μScore j) * (score j y * pTrue j y)) ν := hsq_int.sub h2
    have hexp : (fun y ↦ (score j y - μScore j) ^ 2 * pTrue j y) =
        fun y ↦ (score j y ^ 2 * pTrue j y -
          (2 * μScore j) * (score j y * pTrue j y)) + μScore j ^ 2 * pTrue j y :=
      funext fun y ↦ by ring
    rw [hexp, integral_add hdiff_int h3, integral_sub hsq_int h2,
      integral_const_mul, integral_const_mul, hpTrue_int_one j]
    dsimp only [μScore]; ring
  have hlim := hsq_true_tendsto.sub (hμScore_lim.pow 2)
  rw [zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hlim
  exact hlim.congr fun j ↦ (hvar_eq j).symm

end ScoreVarianceAndHelpers

/-! ### Section 2: Repaired Asymptotic Normality (`\label{S3_Appendix}`) -/

section LocalMleNormality

/-- Sequential empirical negative log-likelihood along $m : \mathbb{N} \to \mathbb{N}$:
$L_{n, m_n}(\omega, h) = -\frac{1}{n} \sum_{i=0}^{n-1} \log p_{m_n}(h, Y_{n,i}(\omega))$. -/
noncomputable def empiricalSeqNegLogLik {Y : Type*} (p : ℕ → ℝ → Y → ℝ) (m : ℕ → ℕ)
    {Ω : ℕ → Type*} (Yobs : (n : ℕ) → Fin n → Ω n → Y) (n : ℕ) (ω : Ω n) (h : ℝ) : ℝ :=
  -(n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (p (m n) h (Yobs n i ω))

/-- Definitional unfolding of `empiricalSeqNegLogLik`. -/
theorem empiricalSeqNegLogLik_def {Y : Type*} (p : ℕ → ℝ → Y → ℝ) (m : ℕ → ℕ)
    {Ω : ℕ → Type*} (Yobs : (n : ℕ) → Fin n → Ω n → Y) (n : ℕ) (ω : Ω n) (h : ℝ) :
    empiricalSeqNegLogLik p m Yobs n ω h =
      -(n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (p (m n) h (Yobs n i ω)) := by rfl

/-- Pointwise evaluation of `empiricalSeqNegLogLik`. -/
@[simp, grind =]
theorem empiricalSeqNegLogLik_apply {Y : Type*} (p : ℕ → ℝ → Y → ℝ) (m : ℕ → ℕ)
    {Ω : ℕ → Type*} (Yobs : (n : ℕ) → Fin n → Ω n → Y) (n : ℕ) (ω : Ω n) (h : ℝ) :
    empiricalSeqNegLogLik p m Yobs n ω h =
      -(n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (p (m n) h (Yobs n i ω)) := by rfl

/-- **Repaired Theorem 1 (Standardized asymptotic normality of local MLE, `\label{S3_Appendix}`)**:
along a parameter dimension sequence $m_n \to \infty$ satisfying $\sqrt{n}\,\varepsilon(m_n) \to 0$,
under regularity conditions `(R1)`–`(R4)` (including `(R3)`'s fourth-moment score bound and the
repaired $L^2$ second-log-derivative bound) and local root identifiability, the standardized
estimation error $\sqrt{n K_\infty}(\hat{h}_n - \tilde{h})$ converges in distribution to
$\mathcal{N}(0, 1)$. -/
theorem mleHyperparam_asymptotic_normal
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (p : ℕ → ℝ → Y → ℝ) (pTrue : ℕ → Y → ℝ) (pLim : Y → ℝ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (Yobs : (n : ℕ) → Fin n → Ω n → Y)
    (hY_meas : ∀ n i, Measurable (Yobs n i)) (hY_indep : ∀ n, iIndepFun (Yobs n) (P n))
    (hY_law : ∀ n i,
      Measure.map (Yobs n i) (P n) = ν.withDensity (fun y ↦ ENNReal.ofReal (pTrue (m n) y)))
    -- (R1) Smoothness, positivity, and unit normalization on `(hTrue - r₀, hTrue + r₀)`
    (hTrue r₀ : ℝ)
    (hp_meas : ∀ j, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), Measurable (p j h))
    (hpTrue_meas : ∀ j, Measurable (pTrue j)) (hpLim_meas : Measurable pLim)
    (hp_smooth : ∀ j y, ContDiffOn ℝ 3 (fun h ↦ p j h y) (Ioo (hTrue - r₀) (hTrue + r₀)))
    (hp_pos : ∀ j, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y, 0 < p j h y)
    (hpTrue_pos : ∀ j y, 0 < pTrue j y) (hpLim_nn : ∀ y, 0 ≤ pLim y)
    (hp_int_one : ∀ j, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∫ y, p j h y ∂ν = 1)
    (hpTrue_int_one : ∀ j, ∫ y, pTrue j y ∂ν = 1) (hpLim_int_one : ∫ y, pLim y ∂ν = 1)
    -- (R2) Integrable dominating envelopes `fDom`, `gDom` and first-moment envelope `H`
    (fDom gDom : ℕ → Y → ℝ)
    (hfDom_int : ∀ j, Integrable (fDom j) ν) (hgDom_int : ∀ j, Integrable (gDom j) ν)
    (hfDom_bound : ∀ j, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y,
      |deriv (fun t ↦ p j t y) h| ≤ fDom j y)
    (hgDom_bound : ∀ j, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y,
      |iteratedDeriv 2 (fun t ↦ p j t y) h| ≤ gDom j y)
    (H : Y → ℝ) (hH_meas : Measurable H)
    (hH_bound : ∀ j, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y,
      |iteratedDeriv 3 (fun t ↦ Real.log (p j t y)) h| ≤ H y)
    (hH_int : ∀ j, Integrable (fun y ↦ H y * pTrue j y) ν)
    (hH_lim_int : Integrable (fun y ↦ H y * pLim y) ν)
    (hH_tendsto : Tendsto (fun j ↦ ∫ y, H y * pTrue j y ∂ν) atTop (𝓝 (∫ y, H y * pLim y ∂ν)))
    -- (R3) Uniform Fisher information, fourth-moment, and second log-derivative $L^2$ bounds
    (k K KInf : ℝ) (hk : 0 < k)
    (hp_score_sq_int : ∀ j, Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * p j hTrue y) ν)
    (hq_score_sq_int : ∀ j, Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * pTrue j y) ν)
    (hp_score_sq_mem : ∀ j,
      (∫ y, (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * p j hTrue y ∂ν) ∈ Icc k K)
    (hq_score_sq_mem : ∀ j,
      (∫ y, (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * pTrue j y ∂ν) ∈ Icc k K)
    (hp_score_four_int : ∀ j, Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 4 * p j hTrue y) ν)
    (hq_score_four_int : ∀ j, Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 4 * pTrue j y) ν)
    (hp_score_four_le : ∀ j,
      ∫ y, (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 4 * p j hTrue y ∂ν ≤ K)
    (hq_score_four_le : ∀ j,
      ∫ y, (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 4 * pTrue j y ∂ν ≤ K)
    (hp_d2log_sq_int : ∀ j, Integrable
      (fun y ↦ (iteratedDeriv 2 (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * p j hTrue y) ν)
    (hq_d2log_sq_int : ∀ j, Integrable
      (fun y ↦ (iteratedDeriv 2 (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * pTrue j y) ν)
    (hp_d2log_sq_le : ∀ j,
      ∫ y, (iteratedDeriv 2 (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * p j hTrue y ∂ν ≤ K)
    (hq_d2log_sq_le : ∀ j,
      ∫ y, (iteratedDeriv 2 (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * pTrue j y ∂ν ≤ K)
    (hFisher_tendsto : Tendsto
      (fun j ↦ ∫ y, (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * p j hTrue y ∂ν)
      atTop (𝓝 KInf))
    -- (R4) Hellinger convergence to `pLim` and rate `√n * ε (m n) → 0`
    (ε : ℕ → ℝ)
    (hHell_model : ∀ j, densityHellingerDist ν (p j hTrue) pLim ≤ ε j)
    (hHell_true : ∀ j, densityHellingerDist ν (pTrue j) pLim ≤ ε j)
    (hHell_tendsto : Tendsto ε atTop (𝓝 0))
    (hSqrtEps : Tendsto (fun n : ℕ ↦ √(n : ℝ) * ε (m n)) atTop (𝓝 0))
    -- Local root / identifiability condition
    (hHat : (n : ℕ) → Ω n → ℝ) (hhHat_aem : ∀ n, AEMeasurable (hHat n) (P n))
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_r₀ : δ < r₀)
    (hδ_KInf : δ < KInf / ((∫ y, H y * pLim y ∂ν) + 1))
    (hLocalRoot : Tendsto (fun n : ℕ ↦ (P n).real
      {ω | ¬ (deriv (empiricalSeqNegLogLik p m Yobs n ω) (hHat n ω) = 0 ∧
        |hHat n ω - hTrue| ≤ δ)}) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √((n : ℝ) * KInf) * (hHat n ω - hTrue))
      atTop (fun x : ℝ ↦ x) P (gaussianReal 0 1) := by
  have hr₀ : 0 < r₀ := hδ_pos.trans hδ_r₀
  let s := Ioo (hTrue - r₀) (hTrue + r₀)
  have hhTrue : hTrue ∈ s := ⟨by linarith, by linarith⟩
  let score : ℕ → Y → ℝ := fun j y ↦ deriv (fun t ↦ Real.log (p j t y)) hTrue
  let d2log : ℕ → Y → ℝ := fun j y ↦ iteratedDeriv 2 (fun t ↦ Real.log (p j t y)) hTrue
  let fisherM : ℕ → ℝ := fun j ↦ ∫ y, score j y ^ 2 * p j hTrue y ∂ν
  let μH : ℝ := ∫ y, H y * pLim y ∂ν
  let μScore : ℕ → ℝ := fun j ↦ ∫ y, score j y * pTrue j y ∂ν
  have hH_nn : ∀ y, 0 ≤ H y := fun y ↦ (abs_nonneg _).trans (hH_bound 0 hTrue hhTrue y)
  have hμH_nn : 0 ≤ μH := integral_nonneg fun y ↦ mul_nonneg (hH_nn y) (hpLim_nn y)
  have hp_int : ∀ j, Integrable (p j hTrue) ν :=
    fun j ↦ integrable_of_int_one (hp_int_one j hTrue hhTrue)
  have hq_int : ∀ j, Integrable (pTrue j) ν :=
    fun j ↦ integrable_of_int_one (hpTrue_int_one j)
  have hpLim_int : Integrable pLim ν := integrable_of_int_one hpLim_int_one
  have hKInf : 0 < KInf :=
    hk.trans_le (ge_of_tendsto hFisher_tendsto (Eventually.of_forall fun j ↦ (hp_score_sq_mem j).1))
  have hp_cd2 : ∀ j y, ContDiffOn ℝ 2 (fun h ↦ p j h y) s :=
    fun j y ↦ (hp_smooth j y).of_le (by norm_num)
  have hp_diff : ∀ j y, ∀ t ∈ s, DifferentiableAt ℝ (fun u ↦ p j u y) t :=
    fun j y t ht ↦ ((hp_cd2 j y).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
  have hp_deriv_zero : ∀ j, ∫ y, deriv (fun t ↦ p j t y) hTrue ∂ν = 0 := fun j ↦
    (integral_deriv_eq_zero_of_dominated (p j) (hp_meas j) (hp_diff j) (hp_int_one j)
      (hfDom_int j) (hfDom_bound j) hTrue hhTrue).2
  have hp_d2_both : ∀ j, Integrable (fun y ↦ iteratedDeriv 2 (fun t ↦ p j t y) hTrue) ν ∧
      ∫ y, iteratedDeriv 2 (fun t ↦ p j t y) hTrue ∂ν = 0 := fun j ↦
    integral_secondDeriv_eq_zero_of_dominated (p j) (hp_meas j) (hp_cd2 j) (hp_int_one j)
      (hfDom_int j) (hgDom_int j) (hfDom_bound j) (hgDom_bound j) hTrue hhTrue
  have hHell_le : ∀ j, densityHellingerDist ν (p j hTrue) (pTrue j) ≤ 2 * ε j := fun j ↦
    densityHellingerDist_le_two_mul ν (fun y ↦ (hp_pos j hTrue hhTrue y).le)
      (fun y ↦ (hpTrue_pos j y).le) hpLim_nn (hp_int j) (hq_int j) hpLim_int
      (hHell_model j) (hHell_true j)
  have hscore_meas : ∀ j, Measurable (score j) := fun j ↦
    measurable_log_deriv_loc isOpen_Ioo hhTrue (p j) (hp_meas j)
      (fun y ↦ hp_diff j y hTrue hhTrue) (fun y ↦ (hp_pos j hTrue hhTrue y).ne')
  have hd2log_meas : ∀ j, Measurable (d2log j) := fun j ↦
    measurable_log_secondDeriv_loc isOpen_Ioo hhTrue (p j) (hp_meas j) (hp_cd2 j)
      (fun y ↦ (hp_pos j hTrue hhTrue y).ne')
  have habs_μScore : ∀ j, |μScore j| ≤ 4 * √(2 * K) * ε j := fun j ↦
    abs_integral_score_mul_true_density_le (p j) (pTrue j) isOpen_Ioo hTrue hhTrue K (ε j)
      (hp_meas j) (hpTrue_meas j) (fun y ↦ (hp_pos j hTrue hhTrue y).le)
      (fun y ↦ (hpTrue_pos j y).le) (hp_int j) (hq_int j)
      (fun y ↦ hp_diff j y hTrue hhTrue) (fun y ↦ (hp_pos j hTrue hhTrue y).ne')
      (hp_deriv_zero j) (hp_score_sq_int j) (hq_score_sq_int j)
      (hp_score_sq_mem j).2 (hq_score_sq_mem j).2 (hHell_le j)
  have hμScore_lim : Tendsto μScore atTop (𝓝 0) :=
    squeeze_zero_norm (fun j ↦ (Real.norm_eq_abs _).symm ▸ habs_μScore j)
      (by simpa only [mul_zero] using hHell_tendsto.const_mul (4 * √(2 * K)))
  let vScore : ℕ → ℝ := fun j ↦ ∫ y, (score j y - μScore j) ^ 2 * pTrue j y ∂ν
  have hvScore_lim := score_variance_tendsto p pTrue isOpen_Ioo hTrue hhTrue K KInf
    hp_meas hpTrue_meas (fun j y ↦ hp_diff j y hTrue hhTrue) (fun j y ↦ hp_pos j hTrue hhTrue y)
    hpTrue_pos (fun j ↦ hp_int_one j hTrue hhTrue) hpTrue_int_one hp_score_sq_int hq_score_sq_int
    hp_score_four_int hq_score_four_int hp_score_four_le hq_score_four_le
    hFisher_tendsto ε hHell_le hHell_tendsto hμScore_lim
  let X : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦ if hj : j < n then
    (√((n : ℝ) * KInf))⁻¹ * (score (m n) (Yobs n ⟨j, hj⟩ ω) - μScore (m n)) else 0
  have hX_meas : ∀ n, ∀ j < n, AEStronglyMeasurable (X n j) (P n) := fun n j hj ↦ by
    have hX_eq : X n j = fun ω ↦
        (√((n : ℝ) * KInf))⁻¹ * (score (m n) (Yobs n ⟨j, hj⟩ ω) - μScore (m n)) :=
      funext fun ω ↦ by simp [X, hj]
    rw [hX_eq]
    exact (((hscore_meas (m n)).comp (hY_meas n ⟨j, hj⟩)).sub_const _).const_mul _
      |>.aestronglyMeasurable
  have hX_sub4 : ∀ n,
      Integrable (fun y ↦ (score (m n) y - μScore (m n)) ^ 4 * pTrue (m n) y) ν ∧
      ∫ y, (score (m n) y - μScore (m n)) ^ 4 * pTrue (m n) y ∂ν ≤
        8 * (K + μScore (m n) ^ 4) := fun n ↦ by
    have hdom : Integrable
        (fun y ↦ 8 * (score (m n) y ^ 4 * pTrue (m n) y + μScore (m n) ^ 4 * pTrue (m n) y))
        ν := ((hq_score_four_int (m n)).add ((hq_int (m n)).const_mul _)).const_mul 8
    have hpt : ∀ y, (score (m n) y - μScore (m n)) ^ 4 * pTrue (m n) y ≤
        8 * (score (m n) y ^ 4 * pTrue (m n) y + μScore (m n) ^ 4 * pTrue (m n) y) := fun y ↦ by
      have hp_nn : 0 ≤ pTrue (m n) y := (hpTrue_pos (m n) y).le
      set a := score (m n) y; set b := μScore (m n)
      have h4 : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
        nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a - b), sq_nonneg (a + b)]
      nlinarith
    have hint : Integrable (fun y ↦ (score (m n) y - μScore (m n)) ^ 4 * pTrue (m n) y) ν := by
      refine hdom.mono'
        ((((hscore_meas (m n)).sub_const _).pow_const 4).mul
          (hpTrue_meas (m n))).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      have hp_nn : 0 ≤ pTrue (m n) y := (hpTrue_pos (m n) y).le
      have hsq : (score (m n) y - μScore (m n)) ^ 4 =
          ((score (m n) y - μScore (m n)) ^ 2) ^ 2 := by ring
      rw [Real.norm_eq_abs, abs_mul, hsq, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hp_nn, ← hsq]
      exact hpt y
    have hmono := integral_mono hint hdom hpt
    have heval : ∫ y, 8 * (score (m n) y ^ 4 * pTrue (m n) y +
        μScore (m n) ^ 4 * pTrue (m n) y) ∂ν =
        8 * (∫ y, score (m n) y ^ 4 * pTrue (m n) y ∂ν + μScore (m n) ^ 4) := by
      rw [integral_const_mul, integral_add (hq_score_four_int (m n))
        ((hq_int (m n)).const_mul _), integral_const_mul, hpTrue_int_one (m n), mul_one]
    exact ⟨hint, by linarith [hq_score_four_le (m n)]⟩
  have hpow4 : ∀ n j (hj : j < n), (fun ω ↦ |X n j ω| ^ (2 + (2 : ℝ))) = fun ω ↦
      ((n : ℝ) * KInf)⁻¹ ^ 2 * (score (m n) (Yobs n ⟨j, hj⟩ ω) - μScore (m n)) ^ 4 := by
    intro n j hj; ext ω
    have h4abs : |X n j ω| ^ (4 : ℕ) = X n j ω ^ 4 := by
      calc |X n j ω| ^ (4 : ℕ) = (|X n j ω| ^ 2) ^ 2 := by ring
        _ = (X n j ω ^ 2) ^ 2 := by rw [sq_abs]
        _ = X n j ω ^ 4 := by ring
    rw [show (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, h4abs]
    simp only [X, hj, ↓reduceDIte, mul_pow, inv_pow]
    rw [show √((n : ℝ) * KInf) ^ 4 = (√((n : ℝ) * KInf) ^ 2) ^ 2 from by ring,
      Real.sq_sqrt (by positivity)]
    ring
  have hX_int4 : ∀ n, ∀ j < n, Integrable (fun ω ↦ |X n j ω| ^ (2 + (2 : ℝ))) (P n) := by
    intro n j hj; rw [hpow4 n j hj]
    exact (integrable_comp_withDensity (hY_meas n ⟨j, hj⟩) (hY_law n ⟨j, hj⟩) (hpTrue_meas (m n))
      (fun y ↦ (hpTrue_pos (m n) y).le) (((hscore_meas (m n)).sub_const _).pow_const 4)
      (hX_sub4 n).1).const_mul _
  have hX_lyap : Tendsto
      (fun n ↦ ∑ j ∈ Finset.range n, ∫ ω, |X n j ω| ^ (2 + (2 : ℝ)) ∂(P n)) atTop (𝓝 0) := by
    have h_up : Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * (8 * KInf⁻¹ ^ 2 * (K + μScore (m n) ^ 4))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 8 * KInf⁻¹ ^ 2 * (K + μScore (m n) ^ 4))
          atTop (𝓝 (8 * KInf⁻¹ ^ 2 * (K + 0 ^ 4))) :=
        (tendsto_const_nhds.add ((hμScore_lim.comp hm).pow 4)).const_mul (8 * KInf⁻¹ ^ 2)
      simpa only [Function.comp_apply, zero_mul] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul h1
    refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) (fun n ↦ ?_) h_up
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hterm : ∀ j ∈ Finset.range n, ∫ ω, |X n j ω| ^ (2 + (2 : ℝ)) ∂(P n) ≤
        ((n : ℝ) * KInf)⁻¹ ^ 2 * (8 * (K + μScore (m n) ^ 4)) := fun j hj ↦ by
      have hj_lt : j < n := Finset.mem_range.mp hj
      rw [hpow4 n j hj_lt, integral_const_mul, integral_comp_withDensity (hY_meas n ⟨j, hj_lt⟩)
        (hY_law n ⟨j, hj_lt⟩) (hpTrue_meas (m n)) (fun y ↦ (hpTrue_pos (m n) y).le)
        (((hscore_meas (m n)).sub_const _).pow_const 4)]
      exact mul_le_mul_of_nonneg_left (hX_sub4 n).2 (sq_nonneg _)
    calc ∑ j ∈ Finset.range n, ∫ ω, |X n j ω| ^ (2 + (2 : ℝ)) ∂(P n)
        ≤ ∑ _j ∈ Finset.range n, ((n : ℝ) * KInf)⁻¹ ^ 2 * (8 * (K + μScore (m n) ^ 4)) :=
          Finset.sum_le_sum hterm
      _ = (n : ℝ)⁻¹ * (8 * KInf⁻¹ ^ 2 * (K + μScore (m n) ^ 4)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hnR_pos.ne', hKInf.ne']
  have hX_indep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n) := fun n ↦ by
    let ι : (Finset.range n) → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have heq : (Finset.range n).restrict (X n) = fun (j : Finset.range n) ω ↦
        (√((n : ℝ) * KInf))⁻¹ * (score (m n) (Yobs n (ι j) ω) - μScore (m n)) :=
      funext fun j ↦ funext fun ω ↦ by simp [X, Finset.mem_range.mp j.2, ι]
    rw [heq]
    exact ((hY_indep n).precomp (fun a b h ↦ Subtype.ext (Fin.mk.inj h))).comp
      (fun _ y ↦ (√((n : ℝ) * KInf))⁻¹ * (score (m n) y - μScore (m n)))
      (fun _ ↦ ((hscore_meas (m n)).sub_const _).const_mul _)
  have hX_mean : ∀ n, ∀ j < n, ∫ ω, X n j ω ∂(P n) = 0 := fun n j hj ↦ by
    have hcomp : Integrable (fun ω ↦ score (m n) (Yobs n ⟨j, hj⟩ ω)) (P n) :=
      integrable_comp_withDensity (hY_meas n ⟨j, hj⟩) (hY_law n ⟨j, hj⟩) (hpTrue_meas (m n))
        (fun y ↦ (hpTrue_pos (m n) y).le) (hscore_meas (m n))
        (integrable_mul_of_sq_mul (hscore_meas (m n)) (hpTrue_meas (m n))
          (fun y ↦ (hpTrue_pos (m n) y).le) (hq_int (m n)) (hq_score_sq_int (m n)))
    have hX_eq : X n j = fun ω ↦
        (√((n : ℝ) * KInf))⁻¹ * (score (m n) (Yobs n ⟨j, hj⟩ ω) - μScore (m n)) :=
      funext fun ω ↦ by simp [X, hj]
    rw [hX_eq, integral_const_mul, integral_sub hcomp (integrable_const _),
      integral_const, probReal_univ, one_smul, integral_comp_withDensity (hY_meas n ⟨j, hj⟩)
        (hY_law n ⟨j, hj⟩) (hpTrue_meas (m n)) (fun y ↦ (hpTrue_pos (m n) y).le)
        (hscore_meas (m n)), sub_self, mul_zero]
  have hX_var : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ ω, X n j ω ^ 2 ∂(P n))
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    have h_v : Tendsto (fun n ↦ KInf⁻¹ * vScore (m n)) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
      have h1 := (hvScore_lim.comp hm).const_mul KInf⁻¹
      rwa [inv_mul_cancel₀ hKInf.ne', ← NNReal.coe_one] at h1
    refine h_v.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
    dsimp only
    have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hterm : ∀ j ∈ Finset.range n,
        ∫ ω, X n j ω ^ 2 ∂(P n) = (n : ℝ)⁻¹ * (KInf⁻¹ * vScore (m n)) := fun j hj ↦ by
      have hj_lt : j < n := Finset.mem_range.mp hj
      have heq : (fun ω ↦ X n j ω ^ 2) = fun ω ↦
          ((n : ℝ) * KInf)⁻¹ * (score (m n) (Yobs n ⟨j, hj_lt⟩ ω) - μScore (m n)) ^ 2 := by
        ext ω; simp only [X, hj_lt, ↓reduceDIte, mul_pow, inv_pow]
        rw [Real.sq_sqrt (by positivity)]
      rw [heq, integral_const_mul, integral_comp_withDensity (hY_meas n ⟨j, hj_lt⟩)
        (hY_law n ⟨j, hj_lt⟩) (hpTrue_meas (m n)) (fun y ↦ (hpTrue_pos (m n) y).le)
        (((hscore_meas (m n)).sub_const _).pow_const 2)]
      dsimp only [vScore]; field_simp [hnR_pos.ne', hKInf.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hnR_pos.ne', one_mul]
  have hclt : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range n, X n j ω)
      atTop (fun x : ℝ ↦ x) P (gaussianReal 0 1) :=
    tendstoInDistribution_sum_of_lyapunov (by norm_num) hX_meas hX_int4 hX_lyap
      hX_indep hX_mean hX_var (by simp)
  let A : (n : ℕ) → Ω n → ℝ := fun n ω ↦ -(n : ℝ)⁻¹ * ∑ i : Fin n, score (m n) (Yobs n i ω)
  let B : (n : ℕ) → Ω n → ℝ := fun n ω ↦ -(n : ℝ)⁻¹ * ∑ i : Fin n, d2log (m n) (Yobs n i ω)
  let C : (n : ℕ) → Ω n → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, H (Yobs n i ω)
  let W : (n : ℕ) → Ω n → ℝ := fun n ω ↦ -√((n : ℝ) / KInf) * A n ω
  have hW_aem : ∀ n, AEMeasurable (W n) (P n) := fun n ↦
    ((Finset.measurable_sum Finset.univ fun i _ ↦
      (hscore_meas (m n)).comp (hY_meas n i)).const_mul _).const_mul _ |>.aemeasurable
  have hW_clt : TendstoInDistribution W atTop (fun x : ℝ ↦ x) P (gaussianReal 0 1) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt hW_aem fun η hη ↦ ?_
    have h_bias_lim : Tendsto (fun n : ℕ ↦ (4 * √(2 * K) / √KInf) * (√(n : ℝ) * ε (m n)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hSqrtEps.const_mul (4 * √(2 * K) / √KInf)
    refine tendsto_const_nhds.congr'
      (((eventually_ge_atTop 1).and (h_bias_lim.eventually (gt_mem_nhds hη))).mono
        fun n ⟨hn1, hbias⟩ ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsqrt_K_pos : 0 < √KInf := Real.sqrt_pos.mpr hKInf
    have h_lt : ∀ ω, dist (W n ω) (∑ j ∈ Finset.range n, X n j ω) < η := fun ω ↦ by
      have hdiff_id : W n ω - ∑ j ∈ Finset.range n, X n j ω =
          √(n : ℝ) * μScore (m n) / √KInf := by
        have hsum_X : ∑ j ∈ Finset.range n, X n j ω = (√((n : ℝ) * KInf))⁻¹ *
            ∑ i : Fin n, (score (m n) (Yobs n i ω) - μScore (m n)) := by
          rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [X, i.isLt]
        rw [hsum_X]
        simp only [W, A, Real.sqrt_div hn_pos.le, Real.sqrt_mul hn_pos.le,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hsq_n : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        field_simp [hn_pos.ne', hsqrt_n_pos.ne', hsqrt_K_pos.ne']
        rw [hsq_n]; ring
      rw [Real.dist_eq, hdiff_id, abs_div, abs_of_pos hsqrt_K_pos, abs_mul, abs_of_pos hsqrt_n_pos]
      have h_le : √(n : ℝ) * |μScore (m n)| / √KInf ≤
          (4 * √(2 * K) / √KInf) * (√(n : ℝ) * ε (m n)) := by
        calc √(n : ℝ) * |μScore (m n)| / √KInf
            ≤ √(n : ℝ) * (4 * √(2 * K) * ε (m n)) / √KInf := by gcongr; exact habs_μScore (m n)
          _ = (4 * √(2 * K) / √KInf) * (√(n : ℝ) * ε (m n)) := by ring
      exact h_le.trans_lt hbias
    dsimp only
    rw [Set.eq_empty_of_forall_notMem
      (s := {ω | η ≤ dist (W n ω) (∑ j ∈ Finset.range n, X n j ω)})
      fun ω hge ↦ not_lt_of_ge hge (h_lt ω), measureReal_empty]
  let S : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    if hHat n ω = hTrue then B n ω else -A n ω / (hHat n ω - hTrue)
  have hS_aem : ∀ n, AEMeasurable (S n) (P n) := fun n ↦ by
    have hB_meas : Measurable (B n) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (hd2log_meas (m n)).comp (hY_meas n i)).const_mul _
    have hA_meas : Measurable (A n) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (hscore_meas (m n)).comp (hY_meas n i)).const_mul _
    let h' : Ω n → ℝ := (hhHat_aem n).mk (hHat n)
    have hh'_meas : Measurable h' := (hhHat_aem n).measurable_mk
    have hS'_meas : Measurable
        (fun ω ↦ if h' ω = hTrue then B n ω else -A n ω / (h' ω - hTrue)) :=
      Measurable.ite (hh'_meas (measurableSet_singleton hTrue)) hB_meas
        (hA_meas.neg.div (hh'_meas.sub_const hTrue))
    refine hS'_meas.aemeasurable.congr ((hhHat_aem n).ae_eq_mk.symm.mono fun ω hω ↦ ?_)
    simp only [S, h', hω]
  let E : (n : ℕ) → Set (Ω n) := fun n ↦
    {ω | deriv (empiricalSeqNegLogLik p m Yobs n ω) (hHat n ω) = 0 ∧ |hHat n ω - hTrue| ≤ δ}
  have hEc_lim : Tendsto (fun n ↦ (P n).real (E n)ᶜ) atTop (𝓝 0) :=
    hLocalRoot
  have hB_lim : ∀ {η : ℝ}, 0 < η →
      Tendsto (fun n ↦ (P n).real {ω | η ≤ |B n ω - KInf|}) atTop (𝓝 0) := fun {η} hη ↦ by
    have hZB_lim := tendsto_seq_avg_sub_ge (P := P) (fun n ↦ pTrue (m n))
      (fun n ↦ hpTrue_meas (m n)) (fun n y ↦ (hpTrue_pos (m n) y).le)
      (fun n ↦ hpTrue_int_one (m n)) Yobs
      hY_meas hY_indep hY_law (fun n y ↦ -d2log (m n) y) (fun n ↦ fisherM (m n))
      (fun n ↦ (hd2log_meas (m n)).neg) (fun n ↦ by simpa [d2log] using hq_d2log_sq_int (m n))
      (fun n ↦ by simpa [d2log] using hq_d2log_sq_le (m n))
      (fun n ↦ by
        simp_rw [neg_mul, integral_neg, ← neg_add', abs_neg]
        exact abs_integral_secondDeriv_log_add_fisherInfo_le (p (m n)) (pTrue (m n))
          isOpen_Ioo hTrue hhTrue K (ε (m n)) (hp_meas (m n)) (hpTrue_meas (m n))
          (fun y ↦ (hp_pos (m n) hTrue hhTrue y).le) (fun y ↦ (hpTrue_pos (m n) y).le)
          (hp_int (m n)) (hq_int (m n)) (hp_cd2 (m n))
          (fun y ↦ (hp_pos (m n) hTrue hhTrue y).ne') (hp_d2_both (m n)).1 (hp_d2_both (m n)).2
          (hp_score_sq_int (m n)) (hp_d2log_sq_int (m n)) (hq_d2log_sq_int (m n))
          (hp_d2log_sq_le (m n)) (hq_d2log_sq_le (m n)) (hHell_le (m n)))
      (hHell_tendsto.comp hm) (half_pos hη)
    have hF_ev : ∀ᶠ n in atTop, |fisherM (m n) - KInf| ≤ η / 2 :=
      (Metric.tendsto_nhds.mp (hFisher_tendsto.comp hm) (η / 2) (half_pos hη)).mono
        fun n (h : dist (fisherM (m n)) KInf < η / 2) ↦ (Real.dist_eq _ _ ▸ h).le
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hZB_lim
    filter_upwards [eventually_ge_atTop 1, hF_ev] with n hn1 hF
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hB_id : (n : ℝ)⁻¹ * ∑ i : Fin n, (-d2log (m n) (Yobs n i ω) - fisherM (m n)) =
        B n ω - fisherM (m n) := by
      simp only [B, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, Finset.sum_neg_distrib]
      field_simp [hn_pos.ne']
    rw [hB_id]; linarith [abs_sub_le (B n ω) (fisherM (m n)) KInf]
  have hC_lim : Tendsto (fun n ↦ (P n).real {ω | 1 ≤ |C n ω - μH|}) atTop (𝓝 0) :=
    tendsto_seq_nonneg_avg_sub_ge (P := P) (fun n ↦ pTrue (m n)) pLim
      (fun n ↦ hpTrue_meas (m n)) hpLim_meas (fun n y ↦ (hpTrue_pos (m n) y).le) hpLim_nn
      (fun n ↦ hpTrue_int_one (m n)) hpLim_int_one Yobs hY_meas hY_indep hY_law
      H hH_meas hH_nn (fun n ↦ hH_int (m n)) hH_lim_int (hH_tendsto.comp hm)
      (fun n ↦ hHell_true (m n)) (hHell_tendsto.comp hm) zero_lt_one
  have hA_lim : ∀ {η : ℝ}, 0 < η →
      Tendsto (fun n ↦ (P n).real {ω | η ≤ |A n ω|}) atTop (𝓝 0) := fun {η} hη ↦ by
    have hZA := tendsto_seq_avg_sub_ge (P := P) (fun n ↦ pTrue (m n))
      (fun n ↦ hpTrue_meas (m n)) (fun n y ↦ (hpTrue_pos (m n) y).le)
      (fun n ↦ hpTrue_int_one (m n)) Yobs
      hY_meas hY_indep hY_law (fun n y ↦ -score (m n) y) (fun _ ↦ 0)
      (fun n ↦ (hscore_meas (m n)).neg) (fun n ↦ by simpa [score] using hq_score_sq_int (m n))
      (fun n ↦ by simpa [score] using (hq_score_sq_mem (m n)).2)
      (fun n ↦ by
        simp_rw [neg_mul, integral_neg, sub_zero, abs_neg]
        exact habs_μScore (m n))
      (hHell_tendsto.comp hm) hη
    refine hZA.congr fun n ↦ ?_
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, sub_zero, A, Finset.sum_neg_distrib, mul_neg, neg_mul]
  have hhHat_lim : ∀ {η : ℝ}, 0 < η →
      Tendsto (fun n ↦ (P n).real {ω | η ≤ |hHat n ω - hTrue|}) atTop (𝓝 0) := fun {η} hη ↦ by
    have hδ_mul : δ * (μH + 1) < KInf := (lt_div_iff₀ (by linarith)).mp hδ_KInf
    let κ₀ : ℝ := (KInf - δ * (μH + 1)) / 2
    have hκ₀_pos : 0 < κ₀ := by dsimp [κ₀]; linarith
    have h_sum : Tendsto (fun n ↦ (P n).real (E n)ᶜ +
        ((P n).real {ω | (KInf / 2) * η ≤ |A n ω|} +
        ((P n).real {ω | κ₀ ≤ |B n ω - KInf|} +
         (P n).real {ω | 1 ≤ |C n ω - μH|}))) atTop (𝓝 0) := by
      simpa only [add_zero] using
        hEc_lim.add ((hA_lim (mul_pos (half_pos hKInf) hη)).add ((hB_lim hκ₀_pos).add hC_lim))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_sum
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let G₀ : Set (Ω n) := (E n)ᶜ
    let G₁ : Set (Ω n) := {ω | (KInf / 2) * η ≤ |A n ω|}
    let G₂ : Set (Ω n) := {ω | κ₀ ≤ |B n ω - KInf|}
    let G₃ : Set (Ω n) := {ω | 1 ≤ |C n ω - μH|}
    have hsub : {ω | η ≤ |hHat n ω - hTrue|} ⊆ G₀ ∪ (G₁ ∪ (G₂ ∪ G₃)) := by
      intro ω hω
      by_cases hE : ω ∈ E n
      · refine Or.inr ?_
        by_contra hnot
        simp only [E, G₁, G₂, G₃, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le]
          at hE hω hnot
        rcases hE with ⟨hroot, hδ_le⟩
        rcases hnot with ⟨hA_lt, hB_lt, hC_lt⟩
        have hroot' : deriv (fun h ↦ -(n : ℝ)⁻¹ * ∑ i : Fin n,
            Real.log (p (m n) h (Yobs n i ω))) (hHat n ω) = 0 := by
          rwa [funext (empiricalSeqNegLogLik_def p m Yobs n ω)] at hroot
        have htay := empirical_score_taylor_bound (p (m n)) (hp_smooth (m n)) (hp_pos (m n)) H
          (hH_bound (m n)) (fun i ↦ Yobs n i ω) hδ_r₀ hroot' hδ_le
        have hA_eq : -(n : ℝ)⁻¹ * ∑ i : Fin n,
            deriv (fun t ↦ Real.log (p (m n) t (Yobs n i ω))) hTrue = A n ω := rfl
        have hB_eq : -(n : ℝ)⁻¹ * ∑ i : Fin n,
            iteratedDeriv 2 (fun t ↦ Real.log (p (m n) t (Yobs n i ω))) hTrue = B n ω := rfl
        have hC_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, H (Yobs n i ω) = C n ω := rfl
        rw [hA_eq, hB_eq, hC_eq] at htay
        have hB_ge : KInf - κ₀ ≤ B n ω := by linarith [(abs_lt.mp hB_lt).1]
        have hC_le : C n ω ≤ μH + 1 := by linarith [(abs_lt.mp hC_lt).2]
        have hC_nn : 0 ≤ C n ω := mul_nonneg (inv_nonneg.mpr hn_pos.le)
          (Finset.sum_nonneg fun i _ ↦ hH_nn _)
        have h_slope_ge : KInf / 2 ≤ B n ω - (1 / 2) * δ * C n ω := by
          have h1 : (1 / 2) * δ * C n ω ≤ (1 / 2) * δ * (μH + 1) := by gcongr
          dsimp [κ₀] at hB_ge; linarith
        have h_tri : |hHat n ω - hTrue| * B n ω - |A n ω| ≤
            |A n ω + (hHat n ω - hTrue) * B n ω| := by
          have hB_pos : 0 ≤ B n ω := by
            linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hδ_pos.le) hC_nn]
          have h1 := abs_sub_abs_le_abs_sub ((hHat n ω - hTrue) * B n ω) (-A n ω)
          rwa [abs_mul, abs_of_nonneg hB_pos, abs_neg, sub_neg_eq_add, add_comm] at h1
        have h_rem_le : (1 / 2) * |hHat n ω - hTrue| ^ 2 * C n ω ≤
            (1 / 2) * δ * C n ω * |hHat n ω - hTrue| := by
          calc (1 / 2) * |hHat n ω - hTrue| ^ 2 * C n ω
              = (1 / 2) * |hHat n ω - hTrue| * |hHat n ω - hTrue| * C n ω := by ring
            _ ≤ (1 / 2) * δ * |hHat n ω - hTrue| * C n ω := by gcongr
            _ = (1 / 2) * δ * C n ω * |hHat n ω - hTrue| := by ring
        have h_low : (KInf / 2) * |hHat n ω - hTrue| ≤ |A n ω| := by
          have h1 : (KInf / 2) * |hHat n ω - hTrue| ≤
              |hHat n ω - hTrue| * B n ω - (1 / 2) * δ * C n ω * |hHat n ω - hTrue| := by
            nlinarith [abs_nonneg (hHat n ω - hTrue)]
          linarith
        linarith [(mul_le_mul_of_nonneg_left hω (half_pos hKInf).le).trans h_low]
      · exact Or.inl hE
    linarith [measureReal_mono (μ := P n) hsub,
      measureReal_union_le (μ := P n) G₀ (G₁ ∪ (G₂ ∪ G₃)),
      measureReal_union_le (μ := P n) G₁ (G₂ ∪ G₃),
      measureReal_union_le (μ := P n) G₂ G₃]
  have hS_lim : ∀ {η : ℝ}, 0 < η →
      Tendsto (fun n ↦ (P n).real {ω | η ≤ |S n ω - KInf|}) atTop (𝓝 0) := fun {η} hη ↦ by
    have h_sum : Tendsto (fun n ↦ (P n).real (E n)ᶜ + ((P n).real {ω | η / 2 ≤ |B n ω - KInf|} +
        ((P n).real {ω | 1 ≤ |C n ω - μH|} +
         (P n).real {ω | η / (2 * (μH + 1)) ≤ |hHat n ω - hTrue|}))) atTop (𝓝 0) := by
      simpa only [add_zero] using
        hEc_lim.add ((hB_lim (half_pos hη)).add (hC_lim.add (hhHat_lim (div_pos hη (by linarith)))))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_sum
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let F₀ : Set (Ω n) := (E n)ᶜ
    let F₁ : Set (Ω n) := {ω | η / 2 ≤ |B n ω - KInf|}
    let F₂ : Set (Ω n) := {ω | 1 ≤ |C n ω - μH|}
    let F₃ : Set (Ω n) := {ω | η / (2 * (μH + 1)) ≤ |hHat n ω - hTrue|}
    have hsub : {ω | η ≤ |S n ω - KInf|} ⊆ F₀ ∪ (F₁ ∪ (F₂ ∪ F₃)) := by
      intro ω hω
      by_cases hE : ω ∈ E n
      · refine Or.inr ?_
        by_contra hnot
        simp only [E, F₁, F₂, F₃, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hE hω hnot
        rcases hE with ⟨hroot, hδ_le⟩
        rcases hnot with ⟨hB_lt, hC_lt, hh_lt⟩
        have hroot' : deriv (fun h ↦ -(n : ℝ)⁻¹ * ∑ i : Fin n,
            Real.log (p (m n) h (Yobs n i ω))) (hHat n ω) = 0 := by
          rwa [funext (empiricalSeqNegLogLik_def p m Yobs n ω)] at hroot
        have hC_nn : 0 ≤ C n ω := mul_nonneg (inv_nonneg.mpr hn_pos.le)
          (Finset.sum_nonneg fun i _ ↦ hH_nn _)
        have hSB_le : |S n ω - B n ω| ≤ (1 / 2) * |hHat n ω - hTrue| * C n ω := by
          by_cases h_eq : hHat n ω = hTrue
          · simp only [S, h_eq, ↓reduceIte, sub_self, abs_zero]; positivity
          · have htay := empirical_score_taylor_bound (p (m n)) (hp_smooth (m n))
              (hp_pos (m n)) H (hH_bound (m n)) (fun i ↦ Yobs n i ω) hδ_r₀ hroot' hδ_le
            have hA_eq : -(n : ℝ)⁻¹ * ∑ i : Fin n,
                deriv (fun t ↦ Real.log (p (m n) t (Yobs n i ω))) hTrue = A n ω := rfl
            have hB_eq : -(n : ℝ)⁻¹ * ∑ i : Fin n,
                iteratedDeriv 2 (fun t ↦ Real.log (p (m n) t (Yobs n i ω))) hTrue = B n ω := rfl
            have hC_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, H (Yobs n i ω) = C n ω := rfl
            rw [hA_eq, hB_eq, hC_eq] at htay
            have hsub_ne : hHat n ω - hTrue ≠ 0 := sub_ne_zero.mpr h_eq
            have h_div_eq : S n ω - B n ω =
                -(A n ω + (hHat n ω - hTrue) * B n ω) / (hHat n ω - hTrue) := by
              simp only [S, h_eq, ↓reduceIte]; field_simp [hsub_ne]; ring
            rw [h_div_eq, abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr hsub_ne)]
            calc |A n ω + (hHat n ω - hTrue) * B n ω|
                ≤ (1 / 2) * |hHat n ω - hTrue| ^ 2 * C n ω := htay
              _ = (1 / 2) * |hHat n ω - hTrue| * C n ω * |hHat n ω - hTrue| := by ring
        have hC_le : C n ω ≤ μH + 1 := by linarith [(abs_lt.mp hC_lt).2]
        have h_rem_lt : (1 / 2 : ℝ) * |hHat n ω - hTrue| * C n ω < η / 2 := by
          calc (1 / 2 : ℝ) * |hHat n ω - hTrue| * C n ω
              ≤ (1 / 2 : ℝ) * |hHat n ω - hTrue| * (μH + 1) := by gcongr
            _ < (1 / 2 : ℝ) * (η / (2 * (μH + 1))) * (μH + 1) := by gcongr
            _ = η / 4 := by field_simp [(by linarith : μH + 1 ≠ 0)]; ring
            _ < η / 2 := by linarith
        linarith [abs_sub_le (S n ω) (B n ω) KInf]
      · exact Or.inl hE
    linarith [measureReal_mono (μ := P n) hsub,
      measureReal_union_le (μ := P n) F₀ (F₁ ∪ (F₂ ∪ F₃)),
      measureReal_union_le (μ := P n) F₁ (F₂ ∪ F₃),
      measureReal_union_le (μ := P n) F₂ F₃]
  have hS_div_lim : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ (P n).real {ω | η ≤ |S n ω / KInf - 1|}) atTop (𝓝 0) := fun η hη ↦ by
    refine (hS_lim (mul_pos hη hKInf)).congr fun n ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    rw [show S n ω / KInf - 1 = (S n ω - KInf) / KInf by field_simp [hKInf.ne'],
      abs_div, abs_of_pos hKInf, le_div_iff₀ hKInf]
  have hQuot_clt : TendstoInDistribution (fun n ω ↦ W n ω / (S n ω / KInf))
      atTop (fun x : ℝ ↦ x) P (gaussianReal 0 1) := by
    simpa only [div_one] using hW_clt.div_of_tendsto_measure_abs_sub_ge one_ne_zero
      (fun n ↦ (hS_aem n).div_const KInf) hS_div_lim
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hQuot_clt
    (fun n ↦ ((hhHat_aem n).sub_const hTrue).const_mul _) fun η hη ↦ ?_
  have h_sum : Tendsto (fun n ↦ (P n).real (E n)ᶜ + (P n).real {ω | KInf / 2 ≤ |S n ω - KInf|})
      atTop (𝓝 0) := by
    simpa only [add_zero] using hEc_lim.add (hS_lim (half_pos hKInf))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_sum
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_K_pos : 0 < √KInf := Real.sqrt_pos.mpr hKInf
  have hsub : {ω | η ≤ dist (√((n : ℝ) * KInf) * (hHat n ω - hTrue)) (W n ω / (S n ω / KInf))} ⊆
      (E n)ᶜ ∪ {ω | KInf / 2 ≤ |S n ω - KInf|} := by
    intro ω hω
    by_cases hE : ω ∈ E n
    · refine Or.inr ?_
      by_contra hS_lt
      simp only [E, Set.mem_ofPred_eq, not_le] at hE hω hS_lt
      rcases hE with ⟨hroot, _⟩
      have hroot' : deriv (fun h ↦ -(n : ℝ)⁻¹ * ∑ i : Fin n,
          Real.log (p (m n) h (Yobs n i ω))) (hHat n ω) = 0 := by
        rwa [funext (empiricalSeqNegLogLik_def p m Yobs n ω)] at hroot
      have hS_pos : 0 < S n ω := by linarith [(abs_lt.mp hS_lt).1]
      have h_eq : W n ω / (S n ω / KInf) = √((n : ℝ) * KInf) * (hHat n ω - hTrue) := by
        by_cases h_zero : hHat n ω = hTrue
        · have hA0 : A n ω = 0 := by
            have hd_i : ∀ i : Fin n,
                DifferentiableAt ℝ (fun h ↦ Real.log (p (m n) h (Yobs n i ω))) hTrue :=
              fun i ↦ (hp_diff (m n) (Yobs n i ω) hTrue hhTrue).log
                (hp_pos (m n) hTrue hhTrue _).ne'
            have hA_eq : deriv (fun h ↦ -(n : ℝ)⁻¹ * ∑ i : Fin n,
                Real.log (p (m n) h (Yobs n i ω))) hTrue = A n ω := by
              rw [deriv_const_mul _ (DifferentiableAt.fun_sum fun i _ ↦ hd_i i),
                deriv_fun_sum fun i _ ↦ hd_i i]
            rw [← hA_eq, ← h_zero, hroot']
          simp [W, hA0, h_zero]
        · have hsub_ne : hHat n ω - hTrue ≠ 0 := sub_ne_zero.mpr h_zero
          have hS_eq : -A n ω / (hHat n ω - hTrue) = S n ω := by simp [S, h_zero]
          have hA_eq : -A n ω = S n ω * (hHat n ω - hTrue) := (div_eq_iff hsub_ne).mp hS_eq
          have hmul_eq : W n ω = √((n : ℝ) / KInf) * S n ω * (hHat n ω - hTrue) := by
            dsimp only [W]
            linarith [congrArg (√((n : ℝ) / KInf) * ·) hA_eq]
          rw [hmul_eq, Real.sqrt_div hn_pos.le, Real.sqrt_mul hn_pos.le]
          have hsq_K : √KInf ^ 2 = KInf := Real.sq_sqrt hKInf.le
          field_simp [hS_pos.ne', hKInf.ne', hsqrt_K_pos.ne']
          rw [hsq_K]
      rw [h_eq, dist_self] at hω
      exact not_le_of_gt hη hω
    · exact Or.inl hE
  exact (measureReal_mono (μ := P n) hsub).trans (measureReal_union_le _ _)

/-- **Repaired Theorem 1 (Unstandardized asymptotic normality with variance $K_\infty^{-1}$)**:
under the hypotheses of `mleHyperparam_asymptotic_normal`, $\sqrt{n}(\hat{h}_n - \tilde{h})$
converges in distribution to $\mathcal{N}(0, K_\infty^{-1})$ (`\label{S3_Appendix}`). -/
theorem mleHyperparam_asymptotic_normal_invFisher
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (p : ℕ → ℝ → Y → ℝ) (pTrue : ℕ → Y → ℝ) (pLim : Y → ℝ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (Yobs : (n : ℕ) → Fin n → Ω n → Y)
    (hY_meas : ∀ n i, Measurable (Yobs n i)) (hY_indep : ∀ n, iIndepFun (Yobs n) (P n))
    (hY_law : ∀ n i,
      Measure.map (Yobs n i) (P n) = ν.withDensity (fun y ↦ ENNReal.ofReal (pTrue (m n) y)))
    (hTrue r₀ : ℝ)
    (hp_meas : ∀ j, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), Measurable (p j h))
    (hpTrue_meas : ∀ j, Measurable (pTrue j)) (hpLim_meas : Measurable pLim)
    (hp_smooth : ∀ j y, ContDiffOn ℝ 3 (fun h ↦ p j h y) (Ioo (hTrue - r₀) (hTrue + r₀)))
    (hp_pos : ∀ j, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y, 0 < p j h y)
    (hpTrue_pos : ∀ j y, 0 < pTrue j y) (hpLim_nn : ∀ y, 0 ≤ pLim y)
    (hp_int_one : ∀ j, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∫ y, p j h y ∂ν = 1)
    (hpTrue_int_one : ∀ j, ∫ y, pTrue j y ∂ν = 1) (hpLim_int_one : ∫ y, pLim y ∂ν = 1)
    (fDom gDom : ℕ → Y → ℝ)
    (hfDom_int : ∀ j, Integrable (fDom j) ν) (hgDom_int : ∀ j, Integrable (gDom j) ν)
    (hfDom_bound : ∀ j, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y,
      |deriv (fun t ↦ p j t y) h| ≤ fDom j y)
    (hgDom_bound : ∀ j, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y,
      |iteratedDeriv 2 (fun t ↦ p j t y) h| ≤ gDom j y)
    (H : Y → ℝ) (hH_meas : Measurable H)
    (hH_bound : ∀ j, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y,
      |iteratedDeriv 3 (fun t ↦ Real.log (p j t y)) h| ≤ H y)
    (hH_int : ∀ j, Integrable (fun y ↦ H y * pTrue j y) ν)
    (hH_lim_int : Integrable (fun y ↦ H y * pLim y) ν)
    (hH_tendsto : Tendsto (fun j ↦ ∫ y, H y * pTrue j y ∂ν) atTop (𝓝 (∫ y, H y * pLim y ∂ν)))
    (k K KInf : ℝ) (hk : 0 < k)
    (hp_score_sq_int : ∀ j, Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * p j hTrue y) ν)
    (hq_score_sq_int : ∀ j, Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * pTrue j y) ν)
    (hp_score_sq_mem : ∀ j,
      (∫ y, (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * p j hTrue y ∂ν) ∈ Icc k K)
    (hq_score_sq_mem : ∀ j,
      (∫ y, (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * pTrue j y ∂ν) ∈ Icc k K)
    (hp_score_four_int : ∀ j, Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 4 * p j hTrue y) ν)
    (hq_score_four_int : ∀ j, Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 4 * pTrue j y) ν)
    (hp_score_four_le : ∀ j,
      ∫ y, (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 4 * p j hTrue y ∂ν ≤ K)
    (hq_score_four_le : ∀ j,
      ∫ y, (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 4 * pTrue j y ∂ν ≤ K)
    (hp_d2log_sq_int : ∀ j, Integrable
      (fun y ↦ (iteratedDeriv 2 (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * p j hTrue y) ν)
    (hq_d2log_sq_int : ∀ j, Integrable
      (fun y ↦ (iteratedDeriv 2 (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * pTrue j y) ν)
    (hp_d2log_sq_le : ∀ j,
      ∫ y, (iteratedDeriv 2 (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * p j hTrue y ∂ν ≤ K)
    (hq_d2log_sq_le : ∀ j,
      ∫ y, (iteratedDeriv 2 (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * pTrue j y ∂ν ≤ K)
    (hFisher_tendsto : Tendsto
      (fun j ↦ ∫ y, (deriv (fun t ↦ Real.log (p j t y)) hTrue) ^ 2 * p j hTrue y ∂ν)
      atTop (𝓝 KInf))
    (ε : ℕ → ℝ)
    (hHell_model : ∀ j, densityHellingerDist ν (p j hTrue) pLim ≤ ε j)
    (hHell_true : ∀ j, densityHellingerDist ν (pTrue j) pLim ≤ ε j)
    (hHell_tendsto : Tendsto ε atTop (𝓝 0))
    (hSqrtEps : Tendsto (fun n : ℕ ↦ √(n : ℝ) * ε (m n)) atTop (𝓝 0))
    (hHat : (n : ℕ) → Ω n → ℝ) (hhHat_aem : ∀ n, AEMeasurable (hHat n) (P n))
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_r₀ : δ < r₀)
    (hδ_KInf : δ < KInf / ((∫ y, H y * pLim y ∂ν) + 1))
    (hLocalRoot : Tendsto (fun n : ℕ ↦ (P n).real
      {ω | ¬ (deriv (empiricalSeqNegLogLik p m Yobs n ω) (hHat n ω) = 0 ∧
        |hHat n ω - hTrue| ≤ δ)}) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (hHat n ω - hTrue))
      atTop (fun x : ℝ ↦ x) P (gaussianReal 0 (Real.toNNReal KInf⁻¹)) := by
  have hKInf : 0 < KInf :=
    hk.trans_le (ge_of_tendsto hFisher_tendsto (Eventually.of_forall fun j ↦ (hp_score_sq_mem j).1))
  have hsqrt_pos : 0 < √KInf := Real.sqrt_pos.mpr hKInf
  have hstd := mleHyperparam_asymptotic_normal p pTrue pLim m hm Yobs hY_meas hY_indep hY_law
    hTrue r₀ hp_meas hpTrue_meas hpLim_meas hp_smooth hp_pos hpTrue_pos hpLim_nn
    hp_int_one hpTrue_int_one hpLim_int_one fDom gDom hfDom_int hgDom_int hfDom_bound hgDom_bound
    H hH_meas hH_bound hH_int hH_lim_int hH_tendsto k K KInf hk hp_score_sq_int hq_score_sq_int
    hp_score_sq_mem hq_score_sq_mem hp_score_four_int hq_score_four_int hp_score_four_le
    hq_score_four_le hp_d2log_sq_int hq_d2log_sq_int hp_d2log_sq_le hq_d2log_sq_le hFisher_tendsto
    ε hHell_model hHell_true hHell_tendsto hSqrtEps hHat hhHat_aem δ hδ_pos hδ_r₀ hδ_KInf
    hLocalRoot
  have hdiv := hstd.div_of_tendsto_measure_abs_sub_ge (s := fun _ _ ↦ √KInf) hsqrt_pos.ne'
    (fun _ ↦ aemeasurable_const) fun η hη ↦ by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [Set.eq_empty_of_forall_notMem (s := {ω : Ω n | η ≤ |√KInf - √KInf|})
        (fun _ hge ↦ by simp only [Set.mem_ofPred_eq, sub_self, abs_zero] at hge; linarith),
        measureReal_empty]
  have hfn_eq : (fun (n : ℕ) (ω : Ω n) ↦ √(n : ℝ) * (hHat n ω - hTrue)) =
      fun (n : ℕ) (ω : Ω n) ↦ (√((n : ℝ) * KInf) * (hHat n ω - hTrue)) / √KInf := by
    ext n ω
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    field_simp [hsqrt_pos.ne']
  rw [hfn_eq]
  refine ⟨hdiv.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hmap_eq : (gaussianReal 0 1).map (fun x : ℝ ↦ x / √KInf) =
      (gaussianReal 0 (Real.toNNReal KInf⁻¹)).map (fun x : ℝ ↦ x) := by
    rw [Measure.map_id', gaussianReal_map_div_const, zero_div]
    congr 1
    ext
    simp [Real.sq_sqrt hKInf.le, max_eq_left (inv_nonneg.mpr hKInf.le)]
  have hpm_eq :
      (⟨(gaussianReal 0 1).map (fun x : ℝ ↦ x / √KInf), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (Real.toNNReal KInf⁻¹)).map (fun x : ℝ ↦ x), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap_eq
  exact hpm_eq ▸ hdiv.tendsto

end LocalMleNormality

end Papers.arxiv_2206_02986

end
