module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyan Wang, Wanchun Liu, Xiangyun Zhou,
   "Splitting Receiver with Joint Envelope and Coherent Detection", arXiv:2203.00909 (v1),
   https://arxiv.org/abs/2203.00909. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00909.EntropyDecomposition
public import Papers.arxiv_2203_00909.RayleighNoisyEntropy
public import Papers.arxiv_2203_00909.OptimalSplittingRatio

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Exact Asymptotic Mutual Information (Proposition 1 & Appendix B Eq. (B.2))

This module proves the exact high-SNR asymptotic behavior of the canonical measure-theoretic
splitting-receiver mutual information `splittingMutualInfoBits` for Proposition 1 (Equation (7),
line 224) and Appendix B (Equation (B.2), line 423) of Yanyan Wang, Wanchun Liu, and Xiangyun
Zhou, *"Splitting Receiver with Joint Envelope and Coherent Detection"* (`arXiv:2203.00909v1`):

1. **Measurability, Tail-Mass, and Auxiliary Helpers**:
   - `stronglyMeasurable_envCondEntropy1D_comp` and `stronglyMeasurable_jointCondEntropy3D_comp`.
2. **Exact Appendix B Eq. (B.2) Upper Bound at $\rho = 0$**:
   - `splittingMutualInfoBits_zero_eq_rayleighNoisyEntropy`: exact decomposition of
     `splittingMutualInfoBits 0 P h σ_A_sq σ_cov_sq σ_rec_sq` via `rayleighNoisyEntropy`.
   - `eventually_splittingMutualInfoBits_zero_lt_edMutualInfoUpperBound` and
     `eventually_splittingMutualInfoBits_zero_le_edMutualInfoUpperBound`: asymptotic upper bound
     $\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2)|_{\rho = 0} <
     \mathcal{I}_{\mathrm{ED}}^{\mathrm{ub}}(P)$ as $P \to \infty$ whenever $\tilde{h} \neq 0$.
   - `splittingMutualInfoBits_nonneg`,
     `edMutualInfoUpperBound_lt_splittingMutualInfoBits_zero_small_power`, and
     `eventually_splittingMutualInfoBits_zero_lt_one`.
3. **Exact Proposition 1 Asymptotic Tightness (Equation (7), line 224)**:
   - `tendstoUniformlyOn_splittingMutualInfoBits_sub_highSNRMutualInfo`: uniform convergence of
     $\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2) - \mathcal{I}_{\mathrm{high}}(\rho)$ to $0$ as
     $P \to \infty$ over every compact subinterval $\rho \in [\delta, 1]$ with $0 < \delta \le 1$.
   - `tendsto_splittingMutualInfoBits_sub_highSNRMutualInfo_atTop`: pointwise convergence to $0$
     as $P \to \infty$ for every $\rho \in (0, 1]$.
All results are proved under standard Lean axioms.
-/

public section

open Complex Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2203_00909

/-! ### 1. Measurability, Tail-Mass, and Auxiliary Algebraic Helpers -/

/-- Strong measurability of $z \mapsto \mathrm{envCondEntropy1D}(\rho, v_{\mathrm{post}}, v_r,
c\|z\|)$ on $\mathbb{C}$. -/
theorem stronglyMeasurable_envCondEntropy1D_comp (ρ v_post v_r c : ℝ) :
    StronglyMeasurable (fun z : ℂ ↦ envCondEntropy1D ρ v_post v_r (c * ‖z‖)) := by
  let f : (ℂ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    gaussianPDFReal 0 (v_post / 2).toNNReal p.2.1 *
      gaussianPDFReal 0 (v_post / 2).toNNReal p.2.2 *
      gaussianPDFReal (Real.sqrt (1 - ρ) * envShift (c * ‖p.1.1‖) p.2.1 p.2.2)
        v_r.toNNReal p.1.2
  have hf : Continuous f := by
    simp only [f, gaussianPDFReal_def, envShift_def]
    fun_prop
  have hd_eq :
      (fun p : ℂ × ℝ ↦ envCondDensity1D ρ v_post v_r (c * ‖p.1‖) p.2) =
        fun p : ℂ × ℝ ↦ ∫ e : ℝ × ℝ, f (p, e) ∂(volume.prod volume) := by
    ext p
    rw [envCondDensity1D_def, Measure.volume_eq_prod]
  have hd : StronglyMeasurable (fun p : ℂ × ℝ ↦ envCondDensity1D ρ v_post v_r (c * ‖p.1‖) p.2) := by
    rw [hd_eq]
    exact hf.stronglyMeasurable.integral_prod_right'
  have hlog : StronglyMeasurable (fun p : ℂ × ℝ ↦
      envCondDensity1D ρ v_post v_r (c * ‖p.1‖) p.2 *
        Real.log (envCondDensity1D ρ v_post v_r (c * ‖p.1‖) p.2)) :=
    Real.continuous_mul_log.comp_stronglyMeasurable hd
  have hent_eq :
      (fun z : ℂ ↦ envCondEntropy1D ρ v_post v_r (c * ‖z‖)) =
        fun z : ℂ ↦ -(∫ y : ℝ, envCondDensity1D ρ v_post v_r (c * ‖z‖) y *
          Real.log (envCondDensity1D ρ v_post v_r (c * ‖z‖) y)) := by
    ext z
    exact envCondEntropy1D_def ρ v_post v_r (c * ‖z‖)
  rw [hent_eq]
  exact continuous_neg.comp_stronglyMeasurable hlog.integral_prod_right'

/-- Strong measurability of $x \mapsto \mathrm{jointCondEntropy3D}(\rho, v_A, v_c, v_r, c\|x\|)$
on $\mathbb{C}$. -/
theorem stronglyMeasurable_jointCondEntropy3D_comp (ρ v_A v_c v_r c : ℝ) :
    StronglyMeasurable (fun x : ℂ ↦ jointCondEntropy3D ρ v_A v_c v_r (c * ‖x‖)) := by
  let f : (ℂ × (ℝ × ℝ × ℝ)) × (ℝ × ℝ) → ℝ := fun p ↦
    gaussianPDFReal 0 (v_A / 2).toNNReal p.2.1 *
      gaussianPDFReal 0 (v_A / 2).toNNReal p.2.2 *
      (gaussianPDFReal (Real.sqrt ρ * p.2.1) (v_c / 2).toNNReal p.1.2.1 *
        gaussianPDFReal (Real.sqrt ρ * p.2.2) (v_c / 2).toNNReal p.1.2.2.1 *
        gaussianPDFReal
          (Real.sqrt (1 - ρ) * (Real.sqrt ((c * ‖p.1.1‖ + p.2.1) ^ 2 + p.2.2 ^ 2) - c * ‖p.1.1‖))
          v_r.toNNReal p.1.2.2.2)
  have hf : Continuous f := by
    simp only [f, gaussianPDFReal_def]
    fun_prop
  have hd_eq :
      (fun p : ℂ × (ℝ × ℝ × ℝ) ↦ jointCondDensity3D ρ v_A v_c v_r (c * ‖p.1‖) p.2) =
        fun p : ℂ × (ℝ × ℝ × ℝ) ↦ ∫ w : ℝ × ℝ, f (p, w) ∂(volume.prod volume) := by
    ext p
    rw [jointCondDensity3D_def, Measure.volume_eq_prod]
  have hd : StronglyMeasurable
      (fun p : ℂ × (ℝ × ℝ × ℝ) ↦ jointCondDensity3D ρ v_A v_c v_r (c * ‖p.1‖) p.2) := by
    rw [hd_eq]
    exact hf.stronglyMeasurable.integral_prod_right'
  have hlog : StronglyMeasurable (fun p : ℂ × (ℝ × ℝ × ℝ) ↦
      jointCondDensity3D ρ v_A v_c v_r (c * ‖p.1‖) p.2 *
        Real.log (jointCondDensity3D ρ v_A v_c v_r (c * ‖p.1‖) p.2)) :=
    Real.continuous_mul_log.comp_stronglyMeasurable hd
  have hent_eq :
      (fun x : ℂ ↦ jointCondEntropy3D ρ v_A v_c v_r (c * ‖x‖)) =
        fun x : ℂ ↦ -(∫ u : ℝ × ℝ × ℝ, jointCondDensity3D ρ v_A v_c v_r (c * ‖x‖) u *
          Real.log (jointCondDensity3D ρ v_A v_c v_r (c * ‖x‖) u)) := by
    ext x
    exact jointCondEntropy3D_def ρ v_A v_c v_r (c * ‖x‖)
  rw [hent_eq]
  exact continuous_neg.comp_stronglyMeasurable hlog.integral_prod_right'

private lemma exists_closedBall_complexGaussianPDF_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∫ z in Metric.closedBall (0 : ℂ) r₀, complexGaussianPDF 0 1 z < ε := by
  let S : ℕ → Set ℂ := fun n ↦ Metric.closedBall (0 : ℂ) (1 / ((n : ℝ) + 1))
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun _ ↦ Metric.isClosed_closedBall.measurableSet
  have hg_int : Integrable (complexGaussianPDF 0 1) volume :=
    integrable_complexGaussianPDF 0 zero_lt_one
  have hlim : Tendsto (fun n : ℕ ↦ ∫ z in S n, complexGaussianPDF 0 1 z) atTop (𝓝 0) := by
    have hrew : (fun n : ℕ ↦ ∫ z in S n, complexGaussianPDF 0 1 z) =
        fun n : ℕ ↦ ∫ z : ℂ, (S n).indicator (complexGaussianPDF 0 1) z := by
      ext n
      exact (integral_indicator (hS_meas n)).symm
    rw [hrew, show (0 : ℝ) = ∫ _z : ℂ, (0 : ℝ) from (integral_zero _ _).symm]
    refine tendsto_integral_filter_of_dominated_convergence (complexGaussianPDF 0 1)
      (Eventually.of_forall fun n ↦ hg_int.aestronglyMeasurable.indicator (hS_meas n))
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ ?_)
      hg_int ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun w _ ↦
        complexGaussianPDF_nonneg 0 zero_le_one w) z)]
      exact indicator_le_self' (fun w _ ↦ complexGaussianPDF_nonneg 0 zero_le_one w) z
    · have hae : ∀ᵐ z : ℂ, z ≠ 0 := by
        rw [ae_iff]
        simp only [ne_eq, not_not]
        exact measure_singleton (0 : ℂ)
      filter_upwards [hae] with z hz
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      obtain ⟨N, hN⟩ := exists_nat_gt (‖z‖⁻¹)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      apply indicator_of_notMem
      simp only [S, Metric.mem_closedBall, dist_zero_right, not_le]
      have hn1 : ‖z‖⁻¹ < (n : ℝ) + 1 := by
        have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      rw [one_div, inv_lt_comm₀ (by positivity) hzn]
      exact hn1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨1 / ((N : ℝ) + 1), by positivity, ?_⟩
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (hS_meas N)
    fun z _ ↦ complexGaussianPDF_nonneg 0 zero_le_one z)] at hN'
  exact hN'

private lemma integral_complexGaussianPDF_mul_sub_const_lt
    {f : ℂ → ℝ} {c B r₀ η : ℝ}
    (hf_meas : StronglyMeasurable f)
    (hf_bd : ∀ z : ℂ, |f z| ≤ B)
    (hc_bd : |c| ≤ B)
    (hη : 0 < η)
    (hball : (2 * B) * ∫ z in Metric.closedBall (0 : ℂ) r₀, complexGaussianPDF 0 1 z < η / 2)
    (hfar : ∀ z : ℂ, r₀ < ‖z‖ → |f z - c| < η / 2) :
    |(∫ z : ℂ, complexGaussianPDF 0 1 z * f z) - c| < η := by
  have hg_int : Integrable (complexGaussianPDF 0 1) volume :=
    integrable_complexGaussianPDF 0 zero_lt_one
  have hg_one : ∫ z : ℂ, complexGaussianPDF 0 1 z = 1 :=
    integral_complexGaussianPDF_eq_one 0 zero_lt_one
  have hsub_int : Integrable (fun z : ℂ ↦ complexGaussianPDF 0 1 z * (f z - c)) volume := by
    refine (hg_int.const_mul (2 * B)).mono'
      ((continuous_complexGaussianPDF 0 1).aestronglyMeasurable.mul
        (hf_meas.sub stronglyMeasurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (complexGaussianPDF_nonneg 0 zero_le_one z)]
    have hdiff : |f z - c| ≤ 2 * B := by linarith [abs_sub (f z) c, hf_bd z]
    linarith [mul_le_mul_of_nonneg_left hdiff (complexGaussianPDF_nonneg 0 zero_le_one z)]
  have heq : (∫ z : ℂ, complexGaussianPDF 0 1 z * f z) - c =
      ∫ z : ℂ, complexGaussianPDF 0 1 z * (f z - c) := by
    have hf_int : Integrable (fun z : ℂ ↦ complexGaussianPDF 0 1 z * f z) volume := by
      refine (hg_int.const_mul B).mono'
        ((continuous_complexGaussianPDF 0 1).aestronglyMeasurable.mul
          hf_meas.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (complexGaussianPDF_nonneg 0 zero_le_one z)]
      linarith [mul_le_mul_of_nonneg_left (hf_bd z) (complexGaussianPDF_nonneg 0 zero_le_one z)]
    have hc_int : Integrable (fun z : ℂ ↦ complexGaussianPDF 0 1 z * c) volume :=
      hg_int.mul_const c
    have hrew : (fun z : ℂ ↦ complexGaussianPDF 0 1 z * (f z - c)) =
        fun z : ℂ ↦ complexGaussianPDF 0 1 z * f z - complexGaussianPDF 0 1 z * c := by
      ext z; ring
    rw [hrew, integral_sub hf_int hc_int, integral_mul_const, hg_one, one_mul]
  let S := Metric.closedBall (0 : ℂ) r₀
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  rw [heq, ← integral_add_compl hS hsub_int]
  have h1 : |∫ z in S, complexGaussianPDF 0 1 z * (f z - c)| < η / 2 := by
    calc
      |∫ z in S, complexGaussianPDF 0 1 z * (f z - c)|
        ≤ ∫ z in S, |complexGaussianPDF 0 1 z * (f z - c)| := abs_integral_le_integral_abs
      _ ≤ ∫ z in S, (2 * B) * complexGaussianPDF 0 1 z := by
          refine setIntegral_mono_on hsub_int.abs.integrableOn (hg_int.const_mul _).integrableOn hS
            fun z _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (complexGaussianPDF_nonneg 0 zero_le_one z)]
          have hdiff : |f z - c| ≤ 2 * B := by linarith [abs_sub (f z) c, hf_bd z]
          linarith [mul_le_mul_of_nonneg_left hdiff (complexGaussianPDF_nonneg 0 zero_le_one z)]
      _ = (2 * B) * ∫ z in S, complexGaussianPDF 0 1 z := integral_const_mul _ _
      _ < η / 2 := hball
  have h2 : |∫ z in Sᶜ, complexGaussianPDF 0 1 z * (f z - c)| ≤ η / 2 := by
    calc
      |∫ z in Sᶜ, complexGaussianPDF 0 1 z * (f z - c)|
        ≤ ∫ z in Sᶜ, |complexGaussianPDF 0 1 z * (f z - c)| := abs_integral_le_integral_abs
      _ ≤ ∫ z in Sᶜ, (η / 2) * complexGaussianPDF 0 1 z := by
          refine setIntegral_mono_on hsub_int.abs.integrableOn (hg_int.const_mul _).integrableOn
            hS.compl fun z hz ↦ ?_
          simp only [S, mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
          rw [abs_mul, abs_of_nonneg (complexGaussianPDF_nonneg 0 zero_le_one z)]
          linarith [mul_le_mul_of_nonneg_left (hfar z hz).le
            (complexGaussianPDF_nonneg 0 zero_le_one z)]
      _ = (η / 2) * ∫ z in Sᶜ, complexGaussianPDF 0 1 z := integral_const_mul _ _
      _ ≤ (η / 2) * ∫ z : ℂ, complexGaussianPDF 0 1 z := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_le_integral hg_int (Eventually.of_forall fun z ↦
            complexGaussianPDF_nonneg 0 zero_le_one z)
      _ = η / 2 := by rw [hg_one, mul_one]
  linarith [abs_add_le (∫ z in S, complexGaussianPDF 0 1 z * (f z - c))
    (∫ z in Sᶜ, complexGaussianPDF 0 1 z * (f z - c))]

/-! ### 2. Exact Appendix B Eq. (B.2) Upper Bound at `ρ = 0` -/

/-- **Exact decomposition of `splittingMutualInfoBits` at $\rho = 0$**:
expressing $\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2)|_{\rho = 0}$ via
`splittingMutualInfoBits_eq_entropy_decomposition`, `jointCondEntropy3D_zero`, and
`envCondEntropy1D_zero_eq_rayleighNoisyEntropy`. -/
theorem splittingMutualInfoBits_zero_eq_rayleighNoisyEntropy
    {P : ℝ} (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hP : 0 ≤ P) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    let vV := P * ‖h‖ ^ 2 + σ_A_sq
    splittingMutualInfoBits 0 P h σ_A_sq σ_cov_sq σ_rec_sq =
      (2⁻¹ * Real.log vV + rayleighNoisyEntropy (σ_rec_sq / vV) -
        ∫ x : ℂ, complexGaussianPDF 0 1 x *
          envCondEntropy1D 0 σ_A_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖)) / Real.log 2 := by
  intro vV
  have hvV : 0 < vV := by dsimp only [vV]; positivity
  have hdecomp := splittingMutualInfoBits_eq_entropy_decomposition
    (ρ := 0) (P := P) h ⟨le_rfl, zero_le_one⟩ hP hA hcov hrec
  dsimp only at hdecomp
  have hvY₁ : 0 * (P * ‖h‖ ^ 2 + σ_A_sq) + σ_cov_sq = σ_cov_sq := by ring
  have hvPost : (P * ‖h‖ ^ 2 + σ_A_sq) * σ_cov_sq / (0 * (P * ‖h‖ ^ 2 + σ_A_sq) + σ_cov_sq) =
      vV := by
    rw [hvY₁]
    dsimp only [vV]
    field_simp [hcov.ne']
  have hrad : Real.sqrt 0 * (P * ‖h‖ ^ 2 + σ_A_sq) /
      Real.sqrt (0 * (P * ‖h‖ ^ 2 + σ_A_sq) + σ_cov_sq) = 0 := by simp
  have hg_int : Integrable (complexGaussianPDF 0 1) volume :=
    integrable_complexGaussianPDF 0 zero_lt_one
  have hg_one : ∫ z : ℂ, complexGaussianPDF 0 1 z = 1 :=
    integral_complexGaussianPDF_eq_one 0 zero_lt_one
  have hint1 :
      (∫ z : ℂ, complexGaussianPDF 0 1 z * envCondEntropy1D 0 vV σ_rec_sq 0) =
        2⁻¹ * Real.log vV + rayleighNoisyEntropy (σ_rec_sq / vV) := by
    rw [integral_mul_const, hg_one, one_mul,
      envCondEntropy1D_zero_eq_rayleighNoisyEntropy hvV hrec]
  obtain ⟨B, _, hB⟩ := exists_abs_envCondEntropy1D_le hA hrec
  have hent_int : Integrable (fun x : ℂ ↦
      complexGaussianPDF 0 1 x *
        envCondEntropy1D 0 σ_A_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖)) volume := by
    refine (hg_int.const_mul B).mono'
      ((continuous_complexGaussianPDF 0 1).aestronglyMeasurable.mul
        (stronglyMeasurable_envCondEntropy1D_comp 0 σ_A_sq σ_rec_sq
          (Real.sqrt P * ‖h‖)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (complexGaussianPDF_nonneg 0 zero_le_one x)]
    linarith [mul_le_mul_of_nonneg_left
      (hB 0 ⟨le_rfl, zero_le_one⟩ σ_A_sq ⟨hA, le_rfl⟩ (Real.sqrt P * ‖h‖ * ‖x‖) (by positivity))
      (complexGaussianPDF_nonneg 0 zero_le_one x)]
  have hint2 :
      (∫ x : ℂ, complexGaussianPDF 0 1 x *
        jointCondEntropy3D 0 σ_A_sq σ_cov_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖)) =
      Real.log (Real.pi * Real.exp 1 * σ_cov_sq) +
        ∫ x : ℂ, complexGaussianPDF 0 1 x *
          envCondEntropy1D 0 σ_A_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖) := by
    have hrew :
        (fun x : ℂ ↦ complexGaussianPDF 0 1 x *
          jointCondEntropy3D 0 σ_A_sq σ_cov_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖)) =
        fun x : ℂ ↦
          complexGaussianPDF 0 1 x * Real.log (Real.pi * Real.exp 1 * σ_cov_sq) +
          complexGaussianPDF 0 1 x *
            envCondEntropy1D 0 σ_A_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖) := by
      ext x
      rw [jointCondEntropy3D_zero hA hcov hrec (by positivity)]
      ring
    rw [hrew, integral_add (hg_int.mul_const _) hent_int, integral_mul_const, hg_one, one_mul]
  rw [hvPost, hrad, hvY₁] at hdecomp
  simp only [zero_mul] at hdecomp
  rw [hint1, hint2] at hdecomp
  rw [hdecomp]
  ring

private lemma edMutualInfoUpperBound_eq_sub_logs
    {P h_sq σ_A_sq : ℝ} (hP : 0 < P) (hh : 0 < h_sq) (hA : 0 < σ_A_sq) :
    edMutualInfoUpperBound P h_sq σ_A_sq =
      (2⁻¹ * Real.log (P * h_sq) + (1 - 2⁻¹ * Real.log 2) -
        2⁻¹ * Real.log (Real.pi * Real.exp 1 * σ_A_sq)) / Real.log 2 := by
  rw [edMutualInfoUpperBound_def]
  simp only [Real.logb]
  have h1 : Real.log (P * h_sq / σ_A_sq) = Real.log (P * h_sq) - Real.log σ_A_sq :=
    Real.log_div (mul_pos hP hh).ne' hA.ne'
  have h2 : Real.log (Real.exp 1 / (2 * Real.pi)) = 1 - (Real.log 2 + Real.log Real.pi) := by
    rw [Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_mul two_ne_zero Real.pi_pos.ne']
  have h3 : Real.log (Real.pi * Real.exp 1 * σ_A_sq) =
      Real.log Real.pi + 1 + Real.log σ_A_sq := by
    rw [Real.log_mul (by positivity) hA.ne',
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [h1, h2, h3]
  ring

/-- **Asymptotic strict upper bound at $\rho = 0$ (Appendix B, Equation (B.2), line 423)**:
for $\tilde{h} \neq 0$ and positive noise variances $\sigma_{\mathrm{A}}^2, \sigma_{\mathrm{cov}}^2,
\sigma_{\mathrm{rec}}^2 > 0$, for all sufficiently large transmit powers $P$,
$\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2)|_{\rho = 0} <
\mathcal{I}_{\mathrm{ED}}^{\mathrm{ub}}(P)$. -/
theorem eventually_splittingMutualInfoBits_zero_lt_edMutualInfoUpperBound
    {h : ℂ} (hh : h ≠ 0) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    ∀ᶠ P : ℝ in atTop,
      splittingMutualInfoBits 0 P h σ_A_sq σ_cov_sq σ_rec_sq <
        edMutualInfoUpperBound P (‖h‖ ^ 2) σ_A_sq := by
  have hh_norm : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hh_sq : 0 < ‖h‖ ^ 2 := sq_pos_of_pos hh_norm
  let L_ed := limEnvCondEntropy1D 0 σ_A_sq σ_rec_sq
  have hL_gt : 2⁻¹ * Real.log (Real.pi * Real.exp 1 * σ_A_sq) < L_ed := by
    dsimp only [L_ed]
    rw [limEnvCondEntropy1D_def, sub_zero, one_mul]
    have hlt : Real.pi * Real.exp 1 * σ_A_sq <
        2 * Real.pi * Real.exp 1 * (σ_A_sq / 2 + σ_rec_sq) := by
      have hpe : 0 < Real.pi * Real.exp 1 := mul_pos Real.pi_pos (Real.exp_pos 1)
      have h1 : σ_A_sq < 2 * (σ_A_sq / 2 + σ_rec_sq) := by linarith
      nlinarith
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) hlt) (by norm_num)
  set Δ := L_ed - 2⁻¹ * Real.log (Real.pi * Real.exp 1 * σ_A_sq)
  have hΔ : 0 < Δ := sub_pos.mpr hL_gt
  obtain ⟨B₀, hB₀, hB₀_bd⟩ := exists_abs_envCondEntropy1D_le hA hrec
  let B := max B₀ |L_ed|
  have hB : 0 < B := lt_of_lt_of_le hB₀ (le_max_left _ _)
  obtain ⟨r₀, hr₀, hball⟩ := exists_closedBall_complexGaussianPDF_lt
    (ε := (Δ / 4) / (2 * B)) (by positivity)
  have hball' : (2 * B) * ∫ z in Metric.closedBall (0 : ℂ) r₀, complexGaussianPDF 0 1 z <
      (Δ / 2) / 2 := by
    have hmul := mul_lt_mul_of_pos_left hball (by positivity : 0 < 2 * B)
    rwa [mul_div_cancel₀ _ (by positivity : 2 * B ≠ 0),
      show Δ / 4 = (Δ / 2) / 2 by ring] at hmul
  obtain ⟨R₀, _, hR₀⟩ := uniform_tendsto_envCondEntropy1D hA le_rfl hrec (Δ / 4) (by positivity)
  have hint_ev :
      ∀ᶠ P : ℝ in atTop,
        |(∫ x : ℂ, complexGaussianPDF 0 1 x *
          envCondEntropy1D 0 σ_A_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖)) - L_ed| < Δ / 2 := by
    have hP_rad : ∀ᶠ P : ℝ in atTop, R₀ ≤ Real.sqrt P * ‖h‖ * r₀ := by
      have ht : Tendsto (fun P : ℝ ↦ Real.sqrt P * (‖h‖ * r₀)) atTop atTop :=
        Real.tendsto_sqrt_atTop.atTop_mul_const (mul_pos hh_norm hr₀)
      filter_upwards [ht.eventually_ge_atTop R₀] with P hP
      linarith [show Real.sqrt P * ‖h‖ * r₀ = Real.sqrt P * (‖h‖ * r₀) by ring]
    filter_upwards [eventually_gt_atTop (0 : ℝ), hP_rad] with P hP hPR
    refine integral_complexGaussianPDF_mul_sub_const_lt
      (stronglyMeasurable_envCondEntropy1D_comp 0 σ_A_sq σ_rec_sq (Real.sqrt P * ‖h‖))
      (fun x ↦ le_trans (hB₀_bd 0 ⟨le_rfl, zero_le_one⟩ σ_A_sq ⟨hA, le_rfl⟩
        (Real.sqrt P * ‖h‖ * ‖x‖) (by positivity)) (le_max_left _ _))
      (le_max_right B₀ |L_ed|)
      (half_pos hΔ) hball' (fun x hx ↦ ?_)
    have hr_ge : R₀ ≤ Real.sqrt P * ‖h‖ * ‖x‖ := by
      nlinarith [Real.sqrt_nonneg P]
    have h1 := hR₀ (Real.sqrt P * ‖h‖ * ‖x‖) hr_ge 0 ⟨le_rfl, zero_le_one⟩ σ_A_sq ⟨le_rfl, le_rfl⟩
    dsimp only [L_ed]
    linarith
  have hnoise_tendsto :
      Tendsto (fun P : ℝ ↦ σ_rec_sq / (P * ‖h‖ ^ 2 + σ_A_sq)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop σ_A_sq (tendsto_id.atTop_mul_const hh_sq)), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    exact div_pos hrec (by positivity)
  have hray_ev :
      ∀ᶠ P : ℝ in atTop,
        rayleighNoisyEntropy (σ_rec_sq / (P * ‖h‖ ^ 2 + σ_A_sq)) < 1 - 2⁻¹ * Real.log 2 :=
    hnoise_tendsto.eventually eventually_rayleighNoisyEntropy_lt
  have hlog_ev :
      ∀ᶠ P : ℝ in atTop,
        2⁻¹ * Real.log (1 + σ_A_sq / (P * ‖h‖ ^ 2)) < Δ / 2 := by
    have hdiv : Tendsto (fun P : ℝ ↦ σ_A_sq / (P * ‖h‖ ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hh_sq)
    have h1 : Tendsto (fun P : ℝ ↦ 1 + σ_A_sq / (P * ‖h‖ ^ 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hdiv
    have hlog : Tendsto (fun P : ℝ ↦ 2⁻¹ * Real.log (1 + σ_A_sq / (P * ‖h‖ ^ 2))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul (h1.log one_ne_zero)
    exact hlog.eventually (gt_mem_nhds (half_pos hΔ))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hint_ev, hray_ev, hlog_ev]
    with P hP hint hray hlog
  rw [splittingMutualInfoBits_zero_eq_rayleighNoisyEntropy h hP.le hA hcov hrec,
    edMutualInfoUpperBound_eq_sub_logs hP hh_sq hA]
  have hPh : 0 < P * ‖h‖ ^ 2 := mul_pos hP hh_sq
  have hlog_vV :
      Real.log (P * ‖h‖ ^ 2 + σ_A_sq) =
        Real.log (P * ‖h‖ ^ 2) + Real.log (1 + σ_A_sq / (P * ‖h‖ ^ 2)) := by
    have hfac : P * ‖h‖ ^ 2 + σ_A_sq = (P * ‖h‖ ^ 2) * (1 + σ_A_sq / (P * ‖h‖ ^ 2)) := by
      field_simp [hPh.ne']
    rw [hfac, Real.log_mul hPh.ne' (by positivity)]
  have hint_gt : 2⁻¹ * Real.log (Real.pi * Real.exp 1 * σ_A_sq) + Δ / 2 <
      ∫ x : ℂ, complexGaussianPDF 0 1 x *
        envCondEntropy1D 0 σ_A_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖) := by
    have habs := (abs_lt.mp hint).1
    have hΔ_eq : 2⁻¹ * Real.log (Real.pi * Real.exp 1 * σ_A_sq) + Δ = L_ed := by
      dsimp only [Δ]; ring
    linarith
  have hnum_lt :
      2⁻¹ * Real.log (P * ‖h‖ ^ 2 + σ_A_sq) +
          rayleighNoisyEntropy (σ_rec_sq / (P * ‖h‖ ^ 2 + σ_A_sq)) -
          ∫ x : ℂ, complexGaussianPDF 0 1 x *
            envCondEntropy1D 0 σ_A_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖) <
        2⁻¹ * Real.log (P * ‖h‖ ^ 2) + (1 - 2⁻¹ * Real.log 2) -
          2⁻¹ * Real.log (Real.pi * Real.exp 1 * σ_A_sq) := by
    rw [hlog_vV]
    linarith
  exact div_lt_div_of_pos_right hnum_lt (Real.log_pos one_lt_two)

/-- **Asymptotic non-strict upper bound at $\rho = 0$ (Appendix B, Equation (B.2), line 423)**:
for $\tilde{h} \neq 0$ and positive noise variances, eventually as $P \to \infty$,
$\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2)|_{\rho = 0} \le
\mathcal{I}_{\mathrm{ED}}^{\mathrm{ub}}(P)$. -/
theorem eventually_splittingMutualInfoBits_zero_le_edMutualInfoUpperBound
    {h : ℂ} (hh : h ≠ 0) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    ∀ᶠ P : ℝ in atTop,
      splittingMutualInfoBits 0 P h σ_A_sq σ_cov_sq σ_rec_sq ≤
        edMutualInfoUpperBound P (‖h‖ ^ 2) σ_A_sq := by
  filter_upwards [eventually_splittingMutualInfoBits_zero_lt_edMutualInfoUpperBound hh hA hcov hrec]
    with P hP
  exact hP.le

/-- Nonnegativity of `splittingMutualInfoBits` for all parameters. -/
theorem splittingMutualInfoBits_nonneg (ρ P : ℝ) (h : ℂ) (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    0 ≤ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq := by
  rw [splittingMutualInfoBits_def]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos one_lt_two).le

/-- **Small-power counterexample showing Eq. (B.2) is strictly an asymptotic high-SNR bound**:
at $P = 1$, $\tilde{h} = 1$, and unit noise variances,
$\mathcal{I}_{\mathrm{ED}}^{\mathrm{ub}}(1) = \frac{1}{2}\log_2(e / (2\pi)) < 0 \le
\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2)|_{\rho = 0}$. -/
theorem edMutualInfoUpperBound_lt_splittingMutualInfoBits_zero_small_power :
    edMutualInfoUpperBound 1 (‖(1 : ℂ)‖ ^ 2) 1 <
      splittingMutualInfoBits 0 1 1 1 1 1 := by
  have hub_neg : edMutualInfoUpperBound 1 (‖(1 : ℂ)‖ ^ 2) 1 < 0 := by
    rw [edMutualInfoUpperBound_def]
    simp only [norm_one, one_pow, mul_one, div_one, Real.logb_one, mul_zero, zero_add]
    have hlt1 : Real.exp 1 / (2 * Real.pi) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [Real.exp_one_lt_d9, Real.pi_gt_three]
    have hlog_neg : Real.logb 2 (Real.exp 1 / (2 * Real.pi)) < 0 :=
      Real.logb_neg one_lt_two (by positivity) hlt1
    linarith
  exact lt_of_lt_of_le hub_neg (splittingMutualInfoBits_nonneg 0 1 1 1 1 1)

/-- **Asymptotic strict dominance of CD ($\rho = 1$) over ED ($\rho = 0$)**:
for $\tilde{h} \neq 0$ and positive noise variances, for all sufficiently large $P$,
$\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2)|_{\rho = 0} <
\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2)|_{\rho = 1}$. -/
theorem eventually_splittingMutualInfoBits_zero_lt_one
    {h : ℂ} (hh : h ≠ 0) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    ∀ᶠ P : ℝ in atTop,
      splittingMutualInfoBits 0 P h σ_A_sq σ_cov_sq σ_rec_sq <
        splittingMutualInfoBits 1 P h σ_A_sq σ_cov_sq σ_rec_sq := by
  have hh_sq : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_splittingMutualInfoBits_zero_lt_edMutualInfoUpperBound hh hA hcov hrec,
    eventually_edMutualInfoUpperBound_lt_cdMutualInfo hh_sq hA hcov] with P hP h0 h1
  rw [splittingMutualInfoBits_one_eq_cdMutualInfo hP hA hcov]
  exact lt_trans h0 h1

/-! ### 3. Exact Proposition 1 Asymptotic Tightness (Equation (7), line 224) -/

private lemma limit_term_sub_highSNRMutualInfo
    {P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ}
    (hP : 0 < P) (hh : 0 < h_sq) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    let vV := P * h_sq + σ_A_sq
    let vY₁ := ρ * vV + σ_cov_sq
    let vPost := vV * σ_cov_sq / vY₁
    (Real.log (Real.pi * Real.exp 1 * vY₁) + limEnvCondEntropy1D ρ vPost σ_rec_sq -
        limCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq) / Real.log 2 -
      highSNRMutualInfo P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ =
    (2 * Real.log 2)⁻¹ *
      (Real.log (P * h_sq / vV) + Real.log (1 + σ_cov_sq / (ρ * vV)) +
        Real.log (1 + 2 * σ_rec_sq * (ρ * σ_A_sq + σ_cov_sq) /
          (σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq))) := by
  intro vV vY₁ vPost
  have h1mρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hPh : 0 < P * h_sq := mul_pos hP hh
  have hvV : 0 < vV := add_pos hPh hA
  have hvY₁ : 0 < vY₁ := by dsimp only [vY₁]; positivity
  have hvPost : 0 < vPost := by dsimp only [vPost]; positivity
  have hden1 : 0 < ρ * σ_A_sq + σ_cov_sq := by positivity
  have hden2 : 0 < 2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
      2 * σ_rec_sq * σ_cov_sq := by positivity
  have hden2' : 0 < 2 * ρ * σ_A_sq * σ_rec_sq + (1 - ρ) * σ_cov_sq * σ_A_sq +
      2 * σ_cov_sq * σ_rec_sq := by linarith
  have hnum_hi : 0 < σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq := by
    have h1 : 0 ≤ σ_cov_sq * (1 - ρ) * vV := by positivity
    have h2 : 0 < 2 * ρ * σ_rec_sq * P * h_sq := by positivity
    linarith
  have hnum_lim : 0 < (1 - ρ) * vV * σ_cov_sq + 2 * σ_rec_sq * vY₁ := by
    have h1 : 0 ≤ (1 - ρ) * vV * σ_cov_sq := by positivity
    have h2 : 0 < 2 * σ_rec_sq * vY₁ := by positivity
    linarith
  have hpi_e : 0 < Real.pi * Real.exp 1 := mul_pos Real.pi_pos (Real.exp_pos 1)
  have hlog1 : Real.log (Real.pi * Real.exp 1 * vY₁) =
      2⁻¹ * Real.log ((Real.pi * Real.exp 1 * vY₁) ^ 2) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  have hA1 : 2 * Real.pi * Real.exp 1 * ((1 - ρ) * (vPost / 2) + σ_rec_sq) =
      Real.pi * Real.exp 1 * ((1 - ρ) * vV * σ_cov_sq + 2 * σ_rec_sq * vY₁) / vY₁ := by
    dsimp only [vPost]
    field_simp [hvY₁.ne']
  have hA1_pos : 0 < 2 * Real.pi * Real.exp 1 * ((1 - ρ) * (vPost / 2) + σ_rec_sq) := by
    rw [hA1]; positivity
  have hprod_eq :
      (Real.pi * Real.exp 1 * vY₁) ^ 2 *
          (2 * Real.pi * Real.exp 1 * ((1 - ρ) * (vPost / 2) + σ_rec_sq)) =
        Real.pi ^ 3 * Real.exp 3 * vY₁ * ((1 - ρ) * vV * σ_cov_sq + 2 * σ_rec_sq * vY₁) := by
    rw [hA1]
    have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    field_simp [hvY₁.ne']
    nlinarith [hexp3]
  have hcomb_lim :
      Real.log (Real.pi * Real.exp 1 * vY₁) + limEnvCondEntropy1D ρ vPost σ_rec_sq -
          limCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq =
        2⁻¹ * (Real.log (vY₁ / (ρ * σ_A_sq + σ_cov_sq)) +
          Real.log (((1 - ρ) * vV * σ_cov_sq + 2 * σ_rec_sq * vY₁) /
            (2 * ρ * σ_A_sq * σ_rec_sq + (1 - ρ) * σ_cov_sq * σ_A_sq +
              2 * σ_cov_sq * σ_rec_sq))) := by
    rw [hlog1, limEnvCondEntropy1D_def, limCondEntropy3D_def]
    have hsum :
        2⁻¹ * Real.log ((Real.pi * Real.exp 1 * vY₁) ^ 2) +
            2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((1 - ρ) * (vPost / 2) + σ_rec_sq)) -
            2⁻¹ * Real.log (Real.pi ^ 3 * Real.exp 3 * (ρ * σ_A_sq + σ_cov_sq) *
              (2 * ρ * σ_A_sq * σ_rec_sq + (1 - ρ) * σ_cov_sq * σ_A_sq +
                2 * σ_cov_sq * σ_rec_sq)) =
          2⁻¹ * (Real.log ((Real.pi * Real.exp 1 * vY₁) ^ 2 *
              (2 * Real.pi * Real.exp 1 * ((1 - ρ) * (vPost / 2) + σ_rec_sq))) -
            Real.log (Real.pi ^ 3 * Real.exp 3 * (ρ * σ_A_sq + σ_cov_sq) *
              (2 * ρ * σ_A_sq * σ_rec_sq + (1 - ρ) * σ_cov_sq * σ_A_sq +
                2 * σ_cov_sq * σ_rec_sq))) := by
      rw [Real.log_mul (by positivity) hA1_pos.ne']
      ring
    rw [hsum, hprod_eq, ← Real.log_div (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    congr 2
    field_simp [Real.pi_pos.ne', (Real.exp_pos 3).ne', hden1.ne', hden2'.ne']
  rw [hcomb_lim, highSNRMutualInfo_def]
  simp only [Real.logb]
  have hdiff1 :
      Real.log (vY₁ / (ρ * σ_A_sq + σ_cov_sq)) -
          Real.log (ρ * vV ^ 2 / (P * h_sq * (ρ * σ_A_sq + σ_cov_sq))) =
        Real.log (P * h_sq / vV) + Real.log (1 + σ_cov_sq / (ρ * vV)) := by
    rw [← Real.log_div (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    dsimp only [vY₁]
    field_simp [hPh.ne', hvV.ne', hρ0.ne', hden1.ne']
  have hdiff2 :
      Real.log (((1 - ρ) * vV * σ_cov_sq + 2 * σ_rec_sq * vY₁) /
            (2 * ρ * σ_A_sq * σ_rec_sq + (1 - ρ) * σ_cov_sq * σ_A_sq +
              2 * σ_cov_sq * σ_rec_sq)) -
          Real.log ((σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq) /
            (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
              2 * σ_rec_sq * σ_cov_sq)) =
        Real.log (1 + 2 * σ_rec_sq * (ρ * σ_A_sq + σ_cov_sq) /
          (σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    have hden_eq : 2 * ρ * σ_A_sq * σ_rec_sq + (1 - ρ) * σ_cov_sq * σ_A_sq +
        2 * σ_cov_sq * σ_rec_sq =
        2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
        2 * σ_rec_sq * σ_cov_sq := by ring
    rw [hden_eq]
    dsimp only [vY₁, vV]
    field_simp [hden2.ne', hnum_hi.ne']
    ring
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  calc
    2⁻¹ * (Real.log (vY₁ / (ρ * σ_A_sq + σ_cov_sq)) +
          Real.log (((1 - ρ) * vV * σ_cov_sq + 2 * σ_rec_sq * vY₁) /
            (2 * ρ * σ_A_sq * σ_rec_sq + (1 - ρ) * σ_cov_sq * σ_A_sq +
              2 * σ_cov_sq * σ_rec_sq))) / Real.log 2 -
        (2⁻¹ * (Real.log (ρ * vV ^ 2 / (P * h_sq * (ρ * σ_A_sq + σ_cov_sq))) / Real.log 2) +
          2⁻¹ * (Real.log ((σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq) /
            (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
              2 * σ_rec_sq * σ_cov_sq)) / Real.log 2))
      = (2 * Real.log 2)⁻¹ *
          ((Real.log (vY₁ / (ρ * σ_A_sq + σ_cov_sq)) -
              Real.log (ρ * vV ^ 2 / (P * h_sq * (ρ * σ_A_sq + σ_cov_sq)))) +
            (Real.log (((1 - ρ) * vV * σ_cov_sq + 2 * σ_rec_sq * vY₁) /
                (2 * ρ * σ_A_sq * σ_rec_sq + (1 - ρ) * σ_cov_sq * σ_A_sq +
                  2 * σ_cov_sq * σ_rec_sq)) -
              Real.log ((σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq) /
                (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
                  2 * σ_rec_sq * σ_cov_sq)))) := by
          ring_nf
    _ = (2 * Real.log 2)⁻¹ *
          (Real.log (P * h_sq / vV) + Real.log (1 + σ_cov_sq / (ρ * vV)) +
            Real.log (1 + 2 * σ_rec_sq * (ρ * σ_A_sq + σ_cov_sq) /
              (σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq))) := by
          rw [hdiff1, hdiff2]

private lemma eventually_uniform_D1_lt
    {h : ℂ} (hh : h ≠ 0) {σ_A_sq σ_cov_sq σ_rec_sq δ ε : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∀ᶠ P : ℝ in atTop, ∀ ρ ∈ Icc δ 1,
      let vV := P * ‖h‖ ^ 2 + σ_A_sq
      let vY₁ := ρ * vV + σ_cov_sq
      let vPost := vV * σ_cov_sq / vY₁
      let radScale := Real.sqrt ρ * vV / Real.sqrt vY₁
      |(∫ z : ℂ, complexGaussianPDF 0 1 z *
          envCondEntropy1D ρ vPost σ_rec_sq (radScale * ‖z‖)) -
        limEnvCondEntropy1D ρ vPost σ_rec_sq| < ε := by
  have hh_norm : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hh_sq : 0 < ‖h‖ ^ 2 := sq_pos_of_pos hh_norm
  let vMin := σ_A_sq * σ_cov_sq / (σ_A_sq + σ_cov_sq)
  let vMax := σ_cov_sq / δ
  have hvMin : 0 < vMin := by dsimp only [vMin]; positivity
  have hvMax : 0 < vMax := by dsimp only [vMax]; positivity
  have hvLe : vMin ≤ vMax := by
    dsimp only [vMin, vMax]
    rw [div_le_div_iff₀ (add_pos hA hcov) hδ]
    nlinarith [mul_pos hA hcov, sq_pos_of_pos hcov]
  obtain ⟨B₀, hB₀, hB₀_bd⟩ := exists_abs_envCondEntropy1D_le hvMax hrec
  obtain ⟨R₁, hR₁0, hR₁⟩ := uniform_tendsto_envCondEntropy1D hvMin hvLe hrec 1 zero_lt_one
  let B := B₀ + 1
  have hB : 0 < B := by dsimp only [B]; linarith
  obtain ⟨r₀, hr₀, hball⟩ := exists_closedBall_complexGaussianPDF_lt
    (ε := (ε / 2) / (2 * B)) (by positivity)
  have hball' : (2 * B) * ∫ z in Metric.closedBall (0 : ℂ) r₀, complexGaussianPDF 0 1 z <
      ε / 2 := by
    have hmul := mul_lt_mul_of_pos_left hball (by positivity : 0 < 2 * B)
    rwa [mul_div_cancel₀ _ (by positivity : 2 * B ≠ 0)] at hmul
  obtain ⟨R₀, _, hR₀⟩ := uniform_tendsto_envCondEntropy1D hvMin hvLe hrec (ε / 2) (half_pos hε)
  have hP_cov : ∀ᶠ P : ℝ in atTop, σ_cov_sq ≤ P * ‖h‖ ^ 2 + σ_A_sq :=
    (tendsto_atTop_add_const_right atTop σ_A_sq
      (tendsto_id.atTop_mul_const hh_sq)).eventually_ge_atTop σ_cov_sq
  have hP_rad : ∀ᶠ P : ℝ in atTop,
      R₀ ≤ Real.sqrt P * (Real.sqrt δ * ‖h‖ / Real.sqrt 2 * r₀) := by
    have hc : 0 < Real.sqrt δ * ‖h‖ / Real.sqrt 2 * r₀ := by positivity
    exact (Real.tendsto_sqrt_atTop.atTop_mul_const hc).eventually_ge_atTop R₀
  filter_upwards [eventually_gt_atTop (0 : ℝ), hP_cov, hP_rad] with P hP hPcov hPrad ρ hρ
  dsimp only
  set vV := P * ‖h‖ ^ 2 + σ_A_sq
  set vY₁ := ρ * vV + σ_cov_sq
  set vPost := vV * σ_cov_sq / vY₁
  set radScale := Real.sqrt ρ * vV / Real.sqrt vY₁
  have hρ0 : 0 < ρ := lt_of_lt_of_le hδ hρ.1
  have hρ01 : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ0.le, hρ.2⟩
  have hvV : 0 < vV := by dsimp only [vV]; positivity
  have hvY₁ : 0 < vY₁ := by dsimp only [vY₁]; positivity
  have hvPost_mem : vPost ∈ Icc vMin vMax := by
    refine ⟨?_, ?_⟩
    · dsimp only [vMin, vPost]
      rw [div_le_div_iff₀ (add_pos hA hcov) hvY₁, show vY₁ = ρ * vV + σ_cov_sq from rfl]
      have h1 : σ_A_sq ≤ vV := by dsimp only [vV]; linarith [mul_pos hP hh_sq]
      have hnum_le : σ_A_sq * (ρ * vV + σ_cov_sq) ≤ vV * (σ_A_sq + σ_cov_sq) := by
        nlinarith [mul_pos hA hvV, hρ.2]
      calc
        σ_A_sq * σ_cov_sq * (ρ * vV + σ_cov_sq)
          = σ_cov_sq * (σ_A_sq * (ρ * vV + σ_cov_sq)) := by ring
        _ ≤ σ_cov_sq * (vV * (σ_A_sq + σ_cov_sq)) :=
          mul_le_mul_of_nonneg_left hnum_le hcov.le
        _ = vV * σ_cov_sq * (σ_A_sq + σ_cov_sq) := by ring
    · dsimp only [vMax, vPost]
      rw [div_le_div_iff₀ hvY₁ hδ, show vY₁ = ρ * vV + σ_cov_sq from rfl]
      nlinarith [mul_pos hcov hvV, sq_pos_of_pos hcov, hρ.1]
  have hvPost_pos : 0 < vPost := lt_of_lt_of_le hvMin hvPost_mem.1
  have hlim_bd : |limEnvCondEntropy1D ρ vPost σ_rec_sq| ≤ B := by
    have h1 := hR₁ R₁ le_rfl ρ hρ01 vPost hvPost_mem
    have h2 := hB₀_bd ρ hρ01 vPost ⟨hvPost_pos, hvPost_mem.2⟩ R₁ hR₁0
    have htri := abs_sub (envCondEntropy1D ρ vPost σ_rec_sq R₁)
      (envCondEntropy1D ρ vPost σ_rec_sq R₁ - limEnvCondEntropy1D ρ vPost σ_rec_sq)
    simp only [sub_sub_cancel] at htri
    dsimp only [B]
    linarith
  have hrad_ge : Real.sqrt P * (Real.sqrt δ * ‖h‖ / Real.sqrt 2) ≤ radScale := by
    have hvY₁_le : vY₁ ≤ 2 * vV := by
      dsimp only [vY₁]
      nlinarith [hρ.2]
    have hsqrt_le : Real.sqrt vY₁ ≤ Real.sqrt 2 * Real.sqrt vV := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt hvY₁_le
    have hsqrt_vV_ge : Real.sqrt P * ‖h‖ ≤ Real.sqrt vV := by
      rw [← Real.sqrt_sq hh_norm.le, ← Real.sqrt_mul hP.le]
      exact Real.sqrt_le_sqrt (by dsimp only [vV]; linarith)
    have hsqrt_ρ_ge : Real.sqrt δ ≤ Real.sqrt ρ := Real.sqrt_le_sqrt hρ.1
    have hvV_div : Real.sqrt vV / Real.sqrt 2 ≤ vV / Real.sqrt vY₁ := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_pos.mpr hvY₁)]
      calc
        Real.sqrt vV * Real.sqrt vY₁
          ≤ Real.sqrt vV * (Real.sqrt 2 * Real.sqrt vV) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg vV)
        _ = (Real.sqrt vV * Real.sqrt vV) * Real.sqrt 2 := by ring
        _ = vV * Real.sqrt 2 := by rw [Real.mul_self_sqrt hvV.le]
    have hmul1 : Real.sqrt δ * (Real.sqrt P * ‖h‖ / Real.sqrt 2) ≤
        Real.sqrt ρ * (vV / Real.sqrt vY₁) := by
      refine mul_le_mul hsqrt_ρ_ge ?_ (by positivity) (Real.sqrt_nonneg ρ)
      exact le_trans (div_le_div_of_nonneg_right hsqrt_vV_ge (Real.sqrt_nonneg 2)) hvV_div
    have hrew1 : Real.sqrt P * (Real.sqrt δ * ‖h‖ / Real.sqrt 2) =
        Real.sqrt δ * (Real.sqrt P * ‖h‖ / Real.sqrt 2) := by ring
    have hrew2 : Real.sqrt ρ * (vV / Real.sqrt vY₁) = radScale := by
      dsimp only [radScale]; ring
    linarith
  refine integral_complexGaussianPDF_mul_sub_const_lt
    (stronglyMeasurable_envCondEntropy1D_comp ρ vPost σ_rec_sq radScale)
    (fun z ↦ le_trans (hB₀_bd ρ hρ01 vPost ⟨hvPost_pos, hvPost_mem.2⟩ (radScale * ‖z‖)
      (by positivity)) (by dsimp only [B]; linarith))
    hlim_bd hε hball' (fun z hz ↦ ?_)
  have hr_ge : R₀ ≤ radScale * ‖z‖ := by
    calc
      R₀ ≤ Real.sqrt P * (Real.sqrt δ * ‖h‖ / Real.sqrt 2 * r₀) := hPrad
      _ = (Real.sqrt P * (Real.sqrt δ * ‖h‖ / Real.sqrt 2)) * r₀ := by ring
      _ ≤ radScale * ‖z‖ := mul_le_mul hrad_ge hz.le hr₀.le (by positivity)
  exact hR₀ (radScale * ‖z‖) hr_ge ρ hρ01 vPost hvPost_mem

private lemma eventually_uniform_D2_lt
    {h : ℂ} (hh : h ≠ 0) {σ_A_sq σ_cov_sq σ_rec_sq ε : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) (hε : 0 < ε) :
    ∀ᶠ P : ℝ in atTop, ∀ ρ ∈ Icc (0 : ℝ) 1,
      |(∫ x : ℂ, complexGaussianPDF 0 1 x *
          jointCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖)) -
        limCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq| < ε := by
  have hh_norm : 0 < ‖h‖ := norm_pos_iff.mpr hh
  obtain ⟨B₀, hB₀, hB₀_bd⟩ := exists_abs_jointCondEntropy3D_le hA hcov hrec
  obtain ⟨R₁, hR₁0, hR₁⟩ := uniform_tendsto_jointCondEntropy3D hA hcov hrec 1 zero_lt_one
  let B := B₀ + 1
  have hB : 0 < B := by dsimp only [B]; linarith
  obtain ⟨r₀, hr₀, hball⟩ := exists_closedBall_complexGaussianPDF_lt
    (ε := (ε / 2) / (2 * B)) (by positivity)
  have hball' : (2 * B) * ∫ z in Metric.closedBall (0 : ℂ) r₀, complexGaussianPDF 0 1 z <
      ε / 2 := by
    have hmul := mul_lt_mul_of_pos_left hball (by positivity : 0 < 2 * B)
    rwa [mul_div_cancel₀ _ (by positivity : 2 * B ≠ 0)] at hmul
  obtain ⟨R₀, _, hR₀⟩ := uniform_tendsto_jointCondEntropy3D hA hcov hrec (ε / 2) (half_pos hε)
  have hP_rad : ∀ᶠ P : ℝ in atTop, R₀ ≤ Real.sqrt P * ‖h‖ * r₀ := by
    have ht : Tendsto (fun P : ℝ ↦ Real.sqrt P * (‖h‖ * r₀)) atTop atTop :=
      Real.tendsto_sqrt_atTop.atTop_mul_const (mul_pos hh_norm hr₀)
    filter_upwards [ht.eventually_ge_atTop R₀] with P hP
    linarith [show Real.sqrt P * ‖h‖ * r₀ = Real.sqrt P * (‖h‖ * r₀) by ring]
  filter_upwards [eventually_gt_atTop (0 : ℝ), hP_rad] with P hP hPrad ρ hρ
  have hlim_bd : |limCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq| ≤ B := by
    have h1 := hR₁ R₁ le_rfl ρ hρ
    have h2 := hB₀_bd ρ hρ R₁ hR₁0
    have htri := abs_sub (jointCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq R₁)
      (jointCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq R₁ -
        limCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq)
    simp only [sub_sub_cancel] at htri
    dsimp only [B]
    linarith
  refine integral_complexGaussianPDF_mul_sub_const_lt
    (stronglyMeasurable_jointCondEntropy3D_comp ρ σ_A_sq σ_cov_sq σ_rec_sq (Real.sqrt P * ‖h‖))
    (fun x ↦ le_trans (hB₀_bd ρ hρ (Real.sqrt P * ‖h‖ * ‖x‖) (by positivity))
      (by dsimp only [B]; linarith))
    hlim_bd hε hball' (fun x hx ↦ ?_)
  have hr_ge : R₀ ≤ Real.sqrt P * ‖h‖ * ‖x‖ := by
    nlinarith [Real.sqrt_nonneg P]
  exact hR₀ (Real.sqrt P * ‖h‖ * ‖x‖) hr_ge ρ hρ

private lemma eventually_uniform_D3_lt
    {h_sq σ_A_sq σ_cov_sq σ_rec_sq δ ε : ℝ}
    (hh : 0 < h_sq) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ P : ℝ in atTop, ∀ ρ ∈ Icc δ 1,
      let vV := P * h_sq + σ_A_sq
      |(2 * Real.log 2)⁻¹ *
        (Real.log (P * h_sq / vV) + Real.log (1 + σ_cov_sq / (ρ * vV)) +
          Real.log (1 + 2 * σ_rec_sq * (ρ * σ_A_sq + σ_cov_sq) /
            (σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq)))| < ε := by
  have hc_pos : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  set η := (2 * Real.log 2) * ε / 3
  have hη : 0 < η := by positivity
  have ht1 : ∀ᶠ P : ℝ in atTop, |Real.log (P * h_sq / (P * h_sq + σ_A_sq))| < η := by
    have hdiv : Tendsto (fun P : ℝ ↦ σ_A_sq / (P * h_sq)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hh)
    have hadd : Tendsto (fun P : ℝ ↦ 1 + σ_A_sq / (P * h_sq)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hdiv
    have h1 : Tendsto (fun P : ℝ ↦ (1 + σ_A_sq / (P * h_sq))⁻¹) atTop (𝓝 1) := by
      simpa using hadd.inv₀ one_ne_zero
    have hlog : Tendsto (fun P : ℝ ↦ Real.log ((1 + σ_A_sq / (P * h_sq))⁻¹)) atTop (𝓝 0) := by
      simpa using h1.log one_ne_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlog.eventually (Metric.ball_mem_nhds 0 hη)] with P hP hdist
    have hPh : 0 < P * h_sq := mul_pos hP hh
    have heq : P * h_sq / (P * h_sq + σ_A_sq) = (1 + σ_A_sq / (P * h_sq))⁻¹ := by
      field_simp [hPh.ne']
    rw [heq]
    simpa [Metric.mem_ball, Real.dist_eq] using hdist
  have ht2 : ∀ᶠ P : ℝ in atTop, Real.log (1 + σ_cov_sq / (δ * (P * h_sq + σ_A_sq))) < η := by
    have hdiv : Tendsto (fun P : ℝ ↦ σ_cov_sq / (δ * (P * h_sq + σ_A_sq))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_atTop_add_const_right atTop σ_A_sq
          (tendsto_id.atTop_mul_const hh)).const_mul_atTop hδ)
    have hadd : Tendsto (fun P : ℝ ↦ 1 + σ_cov_sq / (δ * (P * h_sq + σ_A_sq))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hdiv
    have hlog : Tendsto (fun P : ℝ ↦ Real.log (1 + σ_cov_sq / (δ * (P * h_sq + σ_A_sq))))
        atTop (𝓝 0) := by
      simpa using hadd.log one_ne_zero
    exact hlog.eventually (gt_mem_nhds hη)
  have ht3 : ∀ᶠ P : ℝ in atTop,
      Real.log (1 + (σ_A_sq + σ_cov_sq) / (δ * (P * h_sq))) < η := by
    have hdiv : Tendsto (fun P : ℝ ↦ (σ_A_sq + σ_cov_sq) / (δ * (P * h_sq))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_id.atTop_mul_const hh).const_mul_atTop hδ)
    have hadd : Tendsto (fun P : ℝ ↦ 1 + (σ_A_sq + σ_cov_sq) / (δ * (P * h_sq))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hdiv
    have hlog : Tendsto (fun P : ℝ ↦ Real.log (1 + (σ_A_sq + σ_cov_sq) / (δ * (P * h_sq))))
        atTop (𝓝 0) := by
      simpa using hadd.log one_ne_zero
    exact hlog.eventually (gt_mem_nhds hη)
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht1, ht2, ht3] with P hP h1 h2 h3 ρ hρ
  dsimp only
  set vV := P * h_sq + σ_A_sq
  have hPh : 0 < P * h_sq := mul_pos hP hh
  have hvV : 0 < vV := add_pos hPh hA
  have hρ0 : 0 < ρ := lt_of_lt_of_le hδ hρ.1
  have h1mρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have h2_bd : |Real.log (1 + σ_cov_sq / (ρ * vV))| < η := by
    have hnn : 0 ≤ Real.log (1 + σ_cov_sq / (ρ * vV)) :=
      Real.log_nonneg (by linarith [div_nonneg hcov.le (mul_nonneg hρ0.le hvV.le)])
    rw [abs_of_nonneg hnn]
    have hle : σ_cov_sq / (ρ * vV) ≤ σ_cov_sq / (δ * vV) :=
      div_le_div_of_nonneg_left hcov.le (mul_pos hδ hvV) (mul_le_mul_of_nonneg_right hρ.1 hvV.le)
    exact lt_of_le_of_lt (Real.log_le_log (by positivity) (by linarith)) h2
  have h3_bd :
      |Real.log (1 + 2 * σ_rec_sq * (ρ * σ_A_sq + σ_cov_sq) /
        (σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq))| < η := by
    have hden_pos : 0 < σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq := by
      have ha : 0 ≤ σ_cov_sq * (1 - ρ) * vV := by positivity
      have hb : 0 < 2 * ρ * σ_rec_sq * P * h_sq := by positivity
      linarith
    have hfrac_nn : 0 ≤ 2 * σ_rec_sq * (ρ * σ_A_sq + σ_cov_sq) /
        (σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq) := by positivity
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    have hfrac_le :
        2 * σ_rec_sq * (ρ * σ_A_sq + σ_cov_sq) /
            (σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq) ≤
          (σ_A_sq + σ_cov_sq) / (δ * (P * h_sq)) := by
      rw [div_le_div_iff₀ hden_pos (mul_pos hδ hPh)]
      have hnum_le : ρ * σ_A_sq + σ_cov_sq ≤ σ_A_sq + σ_cov_sq := by nlinarith [hρ.2]
      have hden_ge : 2 * δ * σ_rec_sq * (P * h_sq) ≤
          σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq := by
        have ha : 0 ≤ σ_cov_sq * (1 - ρ) * vV := by positivity
        nlinarith [hρ.1, mul_pos hrec hPh]
      calc
        2 * σ_rec_sq * (ρ * σ_A_sq + σ_cov_sq) * (δ * (P * h_sq))
          = (ρ * σ_A_sq + σ_cov_sq) * (2 * δ * σ_rec_sq * (P * h_sq)) := by ring
        _ ≤ (σ_A_sq + σ_cov_sq) * (σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq) :=
          mul_le_mul hnum_le hden_ge (by positivity) (by positivity)
    exact lt_of_le_of_lt (Real.log_le_log (by positivity) (by linarith)) h3
  rw [abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
  have hsum_abs :
      |Real.log (P * h_sq / vV) + Real.log (1 + σ_cov_sq / (ρ * vV)) +
        Real.log (1 + 2 * σ_rec_sq * (ρ * σ_A_sq + σ_cov_sq) /
          (σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq))| < 3 * η := by
    have htri1 := abs_add_le
      (Real.log (P * h_sq / vV) + Real.log (1 + σ_cov_sq / (ρ * vV)))
      (Real.log (1 + 2 * σ_rec_sq * (ρ * σ_A_sq + σ_cov_sq) /
        (σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * h_sq)))
    have htri2 := abs_add_le (Real.log (P * h_sq / vV)) (Real.log (1 + σ_cov_sq / (ρ * vV)))
    linarith
  have hmul := mul_lt_mul_of_pos_left hsum_abs (inv_pos.mpr hc_pos)
  have hrhs : (2 * Real.log 2)⁻¹ * (3 * η) = ε := by
    dsimp only [η]
    field_simp [hc_pos.ne']
  linarith

/-- **Exact Proposition 1 uniform asymptotic tightness (Equation (7), line 224)**:
for $\tilde{h} \neq 0$, positive noise variances, and any $0 < \delta \le 1$, the difference
$\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2) - \mathcal{I}_{\mathrm{high}}(\rho)$ converges to $0$
uniformly for $\rho \in [\delta, 1]$ as $P \to \infty$. -/
theorem tendstoUniformlyOn_splittingMutualInfoBits_sub_highSNRMutualInfo
    {h : ℂ} (hh : h ≠ 0) {σ_A_sq σ_cov_sq σ_rec_sq δ : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    TendstoUniformlyOn
      (fun P ρ ↦ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq -
        highSNRMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq σ_rec_sq ρ)
      (fun _ ↦ 0) atTop (Icc δ 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hh_sq : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hD1 := eventually_uniform_D1_lt hh hA hcov hrec hδ hδ1 (ε := Real.log 2 * ε / 3)
    (by positivity)
  have hD2 := eventually_uniform_D2_lt hh hA hcov hrec (ε := Real.log 2 * ε / 3) (by positivity)
  have hD3 := eventually_uniform_D3_lt hh_sq hA hcov hrec hδ (ε := ε / 3) (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hD1, hD2, hD3] with P hP h1 h2 h3 ρ hρ
  rw [Real.dist_eq, zero_sub, abs_neg]
  have hρ0 : 0 < ρ := lt_of_lt_of_le hδ hρ.1
  have hρ01 : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ0.le, hρ.2⟩
  have hdecomp := splittingMutualInfoBits_eq_entropy_decomposition h hρ01 hP.le hA hcov hrec
  have hlim3 := limit_term_sub_highSNRMutualInfo hP hh_sq hA hcov hrec hρ0 hρ.2
  dsimp only at hdecomp hlim3
  set vV := P * ‖h‖ ^ 2 + σ_A_sq
  set vY₁ := ρ * vV + σ_cov_sq
  set vPost := vV * σ_cov_sq / vY₁
  set radScale := Real.sqrt ρ * vV / Real.sqrt vY₁
  set D₁ := (∫ z : ℂ, complexGaussianPDF 0 1 z *
      envCondEntropy1D ρ vPost σ_rec_sq (radScale * ‖z‖)) -
    limEnvCondEntropy1D ρ vPost σ_rec_sq
  set D₂ := (∫ x : ℂ, complexGaussianPDF 0 1 x *
      jointCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖)) -
    limCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq
  set D₃ := (2 * Real.log 2)⁻¹ *
    (Real.log (P * ‖h‖ ^ 2 / vV) + Real.log (1 + σ_cov_sq / (ρ * vV)) +
      Real.log (1 + 2 * σ_rec_sq * (ρ * σ_A_sq + σ_cov_sq) /
        (σ_cov_sq * (1 - ρ) * vV + 2 * ρ * σ_rec_sq * P * ‖h‖ ^ 2)))
  have hsplit :
      splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq -
          highSNRMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq σ_rec_sq ρ =
        (D₁ - D₂) / Real.log 2 + D₃ := by
    rw [hdecomp, ← hlim3]
    dsimp only [D₁, D₂]
    ring
  rw [hsplit]
  have h1' : |D₁| < Real.log 2 * ε / 3 := h1 ρ hρ
  have h2' : |D₂| < Real.log 2 * ε / 3 := h2 ρ hρ01
  have h3' : |D₃| < ε / 3 := h3 ρ hρ
  have h12 : |(D₁ - D₂) / Real.log 2| < 2 * ε / 3 := by
    rw [abs_div, abs_of_pos hlog2, div_lt_iff₀ hlog2]
    have htri := abs_sub D₁ D₂
    linarith
  linarith [abs_add_le ((D₁ - D₂) / Real.log 2) D₃]

/-- **Pointwise Proposition 1 asymptotic tightness (Equation (7), line 224)**:
for every $\rho \in (0, 1]$, $\tilde{h} \neq 0$, and positive noise variances,
$\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2) - \mathcal{I}_{\mathrm{high}}(\rho) \to 0$ as
$P \to \infty$. -/
theorem tendsto_splittingMutualInfoBits_sub_highSNRMutualInfo_atTop
    {h : ℂ} (hh : h ≠ 0) {σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    Tendsto
      (fun P : ℝ ↦ splittingMutualInfoBits ρ P h σ_A_sq σ_cov_sq σ_rec_sq -
        highSNRMutualInfo P (‖h‖ ^ 2) σ_A_sq σ_cov_sq σ_rec_sq ρ)
      atTop (𝓝 0) :=
  (tendstoUniformlyOn_splittingMutualInfoBits_sub_highSNRMutualInfo
    hh hA hcov hrec hρ.1 hρ.2).tendsto_at ⟨le_rfl, hρ.2⟩

end Papers.arxiv_2203_00909
