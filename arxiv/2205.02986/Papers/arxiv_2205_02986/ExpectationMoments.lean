module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Reese Pathak, Martin J.
   Wainwright, "Optimally tackling covariate shift in RKHS-based nonparametric regression",
   arXiv:2205.02986, https://arxiv.org/abs/2205.02986, DOI: https://doi.org/10.1214/23-aos2268.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02986.BoundedUpper
public import Papers.arxiv_2205_02986.ReweightedKRR
import Mathlib.Probability.Independence.Integration

/-!
# Sample-Measure Moments, KRR Decomposition, and Critical Thresholds

This module establishes the sample-measure moment, measurability, decomposition, and fixed-point
prerequisites for the Appendix E expectation bounds in Ma, Pathak, and Wainwright under standard
Lean axioms:

1. **Sub-Gaussian noise moments and conditional orthogonality**
   (`integrable_sq_coord_sampleMeasure`, `integrable_pow_four_coord_sampleMeasure`,
   `integral_pi_norm_add_sum_smul_sq_eq`).
2. **Joint measurability, bias-variance decomposition, and Bochner integrability**
   (`measurable_l2ErrorSq_unweightedKRR`, `unweightedKRR_bias_variance_decomp`,
   `integrable_l2ErrorSq_unweightedKRR`, `measurable_l2ErrorSq_reweightedKRR`,
   `l2ErrorSq_reweightedKRR_le_sq_noise`, `integrable_l2ErrorSq_reweightedKRR`).
3. **Hilbert-basis spectral helpers and canonical critical threshold existence**
   (`targetCovOp_eq_covOp`, `cfcSqrt_targetCovOp_basis`, `criticalThreshold`,
   `exists_criticalThreshold_bounded`).
-/

public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-! ### 1. Sample-Measure Moment Integrability and Conditional Noise Expectations -/

/-- Strong measurability under pointwise continuity at every image point. -/
theorem stronglyMeasurable_comp_continuousAt_eb {α β γ : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] [TopologicalSpace.PseudoMetrizableSpace γ]
    {f : α → β} (hf : StronglyMeasurable f) {g : β → γ} (hg : ∀ a, ContinuousAt g (f a)) :
    StronglyMeasurable (fun a ↦ g (f a)) := by
  refine stronglyMeasurable_of_tendsto atTop (f := fun k a ↦ ((hf.approx k).map g) a)
    (fun k ↦ ((hf.approx k).map g).stronglyMeasurable) ?_
  rw [tendsto_pi_nhds]
  exact fun a ↦ (hg a).tendsto.comp (hf.tendsto_approx a)

/-- Joint `sampleMeasure` integrability and `σ ^ 2` bound for squared noise coordinates under
`IsSubgaussianNoiseKernel`. -/
theorem integrable_sq_coord_sampleMeasure {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w]
    {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ) {n : ℕ} (i : Fin n) :
    Integrable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦ (xw.2 i) ^ 2) (sampleMeasure P κ_w n) ∧
      ∫ xw : (Fin n → X) × (Fin n → ℝ), (xw.2 i) ^ 2 ∂(sampleMeasure P κ_w n) ≤ σ ^ 2 := by
  set μs := sampleMeasure P κ_w n
  have hmeas : Measurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦ (xw.2 i) ^ 2) :=
    ((measurable_pi_apply i).comp measurable_snd).pow_const 2
  have hcoord_sq (x : Fin n → X) :
      ∫ w : Fin n → ℝ, (w i) ^ 2 ∂(Measure.pi fun j : Fin n ↦ κ_w (x j)) =
        ∫ t : ℝ, t ^ 2 ∂(κ_w (x i)) := by
    have hmp := measurePreserving_eval (fun j : Fin n ↦ κ_w (x j)) i
    have hint_id : Integrable (fun t : ℝ ↦ t ^ 2) (κ_w (x i)) := by
      simpa using (hw.memLp_id (x i) 2).integrable_sq
    conv_rhs => rw [← hmp.map_eq]
    rw [← hmp.map_eq] at hint_id
    exact (integral_map hmp.measurable.aemeasurable hint_id.aestronglyMeasurable).symm
  have hcoord_int (x : Fin n → X) :
      Integrable (fun w : Fin n → ℝ ↦ (w i) ^ 2)
        (Measure.pi fun j : Fin n ↦ κ_w (x j)) :=
    ((hw.hasSubgaussianMGF_coord x i).memLp 2).integrable_sq
  have hfin : HasFiniteIntegral (fun xw : (Fin n → X) × (Fin n → ℝ) ↦ (xw.2 i) ^ 2) μs := by
    rw [hasFiniteIntegral_def]
    have heq : (fun xw : (Fin n → X) × (Fin n → ℝ) ↦ ‖(xw.2 i) ^ 2‖ₑ) =
        fun xw ↦ ENNReal.ofReal ((xw.2 i) ^ 2) := by
      ext xw; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [heq]; dsimp only [μs]
    rw [sampleMeasure_def, Measure.lintegral_compProd hmeas.ennreal_ofReal]
    have hinner (x : Fin n → X) :
        ∫⁻ w, ENNReal.ofReal ((w i) ^ 2) ∂noiseSampleKernel κ_w n x ≤ ENNReal.ofReal (σ ^ 2) := by
      rw [noiseSampleKernel_apply,
        ← ofReal_integral_eq_lintegral_ofReal (hcoord_int x)
          (Eventually.of_forall fun _ ↦ sq_nonneg _),
        hcoord_sq x]
      exact ENNReal.ofReal_le_ofReal (hw.integral_sq_le (x i))
    exact (lintegral_mono hinner).trans_lt (by simp)
  have hint : Integrable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦ (xw.2 i) ^ 2) μs :=
    ⟨hmeas.aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_sampleMeasure P κ_w n hint]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x ↦
    integral_nonneg fun _ ↦ sq_nonneg _) (integrable_const (σ ^ 2))
    (Eventually.of_forall fun x ↦ ?_)).trans_eq (by simp)
  dsimp only
  rw [hcoord_sq x]
  exact hw.integral_sq_le (x i)

/-- Joint `sampleMeasure` integrability and `48 * σ ^ 4` bound for fourth powers of noise
coordinates under `IsSubgaussianNoiseKernel`. -/
theorem integrable_pow_four_coord_sampleMeasure {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w]
    {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ) {n : ℕ} (i : Fin n) :
    Integrable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦ (xw.2 i) ^ 4) (sampleMeasure P κ_w n) ∧
      ∫ xw : (Fin n → X) × (Fin n → ℝ), (xw.2 i) ^ 4 ∂(sampleMeasure P κ_w n) ≤
        48 * σ ^ 4 := by
  set μs := sampleMeasure P κ_w n
  have hmeas : Measurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦ (xw.2 i) ^ 4) :=
    ((measurable_pi_apply i).comp measurable_snd).pow_const 4
  have h4_eq (t : ℝ) : ‖t‖ ^ 4 = t ^ 4 := by
    rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hcoord_pow (x : Fin n → X) :
      ∫ w : Fin n → ℝ, (w i) ^ 4 ∂(Measure.pi fun j : Fin n ↦ κ_w (x j)) =
        ∫ t : ℝ, t ^ 4 ∂(κ_w (x i)) := by
    have hmp := measurePreserving_eval (fun j : Fin n ↦ κ_w (x j)) i
    have hint_id : Integrable (fun t : ℝ ↦ t ^ 4) (κ_w (x i)) := by
      simpa only [h4_eq, id_eq] using ((hw.memLp_id (x i) 4).integrable_norm_pow (by decide))
    conv_rhs => rw [← hmp.map_eq]
    rw [← hmp.map_eq] at hint_id
    exact (integral_map hmp.measurable.aemeasurable hint_id.aestronglyMeasurable).symm
  have hcoord_int (x : Fin n → X) :
      Integrable (fun w : Fin n → ℝ ↦ (w i) ^ 4)
        (Measure.pi fun j : Fin n ↦ κ_w (x j)) := by
    simpa only [h4_eq] using
      ((hw.hasSubgaussianMGF_coord x i).memLp 4).integrable_norm_pow (by decide)
  have hfin : HasFiniteIntegral (fun xw : (Fin n → X) × (Fin n → ℝ) ↦ (xw.2 i) ^ 4) μs := by
    rw [hasFiniteIntegral_def]
    have heq : (fun xw : (Fin n → X) × (Fin n → ℝ) ↦ ‖(xw.2 i) ^ 4‖ₑ) =
        fun xw ↦ ENNReal.ofReal ((xw.2 i) ^ 4) := by
      ext xw; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Even.pow_nonneg (by decide) _)]
    rw [heq]; dsimp only [μs]
    rw [sampleMeasure_def, Measure.lintegral_compProd hmeas.ennreal_ofReal]
    have hinner (x : Fin n → X) :
        ∫⁻ w, ENNReal.ofReal ((w i) ^ 4) ∂noiseSampleKernel κ_w n x ≤
          ENNReal.ofReal (48 * σ ^ 4) := by
      rw [noiseSampleKernel_apply,
        ← ofReal_integral_eq_lintegral_ofReal (hcoord_int x)
          (Eventually.of_forall fun _ ↦ Even.pow_nonneg (by decide) _),
        hcoord_pow x]
      exact ENNReal.ofReal_le_ofReal (hw.integral_pow_four_le (x i))
    exact (lintegral_mono hinner).trans_lt (by
      simp only [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)
  have hint : Integrable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦ (xw.2 i) ^ 4) μs :=
    ⟨hmeas.aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_sampleMeasure P κ_w n hint]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x ↦
    integral_nonneg fun _ ↦ Even.pow_nonneg (by decide) _) (integrable_const (48 * σ ^ 4))
    (Eventually.of_forall fun x ↦ ?_)).trans_eq (by simp)
  dsimp only
  rw [hcoord_pow x]
  exact hw.integral_pow_four_le (x i)

/-- Exact conditional noise expectation of `‖b + ∑ i, w i • u i‖ ^ 2` under
`Measure.pi (fun i ↦ κ_w (x i))` when `IsSubgaussianNoiseKernel κ_w σ`. -/
theorem integral_pi_norm_add_sum_smul_sq_eq {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace X] {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ}
    (hw : IsSubgaussianNoiseKernel κ_w σ) {n : ℕ} (x : Fin n → X) (b : H) (u : Fin n → H) :
    ∫ w : Fin n → ℝ, ‖b + ∑ i : Fin n, w i • u i‖ ^ 2
        ∂(Measure.pi fun i : Fin n ↦ κ_w (x i)) =
      ‖b‖ ^ 2 + ∑ i : Fin n, (∫ t : ℝ, t ^ 2 ∂(κ_w (x i))) * ‖u i‖ ^ 2 := by
  set ν := Measure.pi fun i : Fin n ↦ κ_w (x i)
  have hint_w (i : Fin n) : Integrable (fun w : Fin n → ℝ ↦ w i) ν :=
    (hw.hasSubgaussianMGF_coord x i).integrable
  have hmean_w (i : Fin n) : ∫ w : Fin n → ℝ, w i ∂ν = 0 := by
    have hmp := measurePreserving_eval (fun j : Fin n ↦ κ_w (x j)) i
    have hid : Integrable (fun t : ℝ ↦ t) (κ_w (x i)) := (hw.subgaussian (x i)).integrable
    have hmap : ∫ w : Fin n → ℝ, w i ∂ν = ∫ t : ℝ, t ∂(κ_w (x i)) := by
      conv_rhs => rw [← hmp.map_eq]
      rw [← hmp.map_eq] at hid
      exact (integral_map hmp.measurable.aemeasurable hid.aestronglyMeasurable).symm
    exact hmap.trans (hw.integral_eq_zero (x i))
  have hint_pair (i j : Fin n) : Integrable (fun w : Fin n → ℝ ↦ w i * w j) ν := by
    have hi2 : MemLp (fun w : Fin n → ℝ ↦ w i) 2 ν := by
      simpa using (hw.hasSubgaussianMGF_coord x i).memLp 2
    have hj2 : MemLp (fun w : Fin n → ℝ ↦ w j) 2 ν := by
      simpa using (hw.hasSubgaussianMGF_coord x j).memLp 2
    exact hi2.integrable_mul hj2
  have hcov (i j : Fin n) :
      ∫ w : Fin n → ℝ, w i * w j ∂ν = if i = j then ∫ t : ℝ, t ^ 2 ∂(κ_w (x i)) else 0 := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, ← sq]
      have hmp := measurePreserving_eval (fun k : Fin n ↦ κ_w (x k)) i
      have hid : Integrable (fun t : ℝ ↦ t ^ 2) (κ_w (x i)) := by
        simpa using (hw.memLp_id (x i) 2).integrable_sq
      conv_rhs => rw [← hmp.map_eq]
      rw [← hmp.map_eq] at hid
      exact (integral_map hmp.measurable.aemeasurable hid.aestronglyMeasurable).symm
    · simp only [hij, ↓reduceIte]
      have hmul : ∫ w : Fin n → ℝ, w i * w j ∂ν =
          (∫ w : Fin n → ℝ, w i ∂ν) * ∫ w : Fin n → ℝ, w j ∂ν :=
        IndepFun.integral_mul_eq_mul_integral ((hw.iIndepFun_coord x).indepFun hij)
          (hint_w i).aestronglyMeasurable (hint_w j).aestronglyMeasurable
      rw [hmul, hmean_w i, zero_mul]
  have hexpand (w : Fin n → ℝ) :
      ‖b + ∑ i : Fin n, w i • u i‖ ^ 2 =
        ‖b‖ ^ 2 + (∑ i : Fin n, (2 * ⟪b, u i⟫_ℝ) * w i) +
          ∑ i : Fin n, ∑ j : Fin n, ⟪u i, u j⟫_ℝ * (w i * w j) := by
    rw [norm_add_sq_real, inner_sum, Finset.mul_sum,
      ← real_inner_self_eq_norm_sq (∑ i : Fin n, w i • u i), sum_inner]
    have hquad : ∑ i : Fin n, ⟪w i • u i, ∑ j : Fin n, w j • u j⟫_ℝ =
        ∑ i : Fin n, ∑ j : Fin n, ⟪u i, u j⟫_ℝ * (w i * w j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [hquad]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right]; ring
  simp_rw [hexpand]
  have hint1 : Integrable (fun w : Fin n → ℝ ↦ ∑ i : Fin n, (2 * ⟪b, u i⟫_ℝ) * w i) ν :=
    integrable_finsetSum _ fun i _ ↦ (hint_w i).const_mul _
  have hint01 : Integrable (fun w : Fin n → ℝ ↦
      ‖b‖ ^ 2 + ∑ i : Fin n, (2 * ⟪b, u i⟫_ℝ) * w i) ν :=
    (integrable_const _).add hint1
  have hint2 : Integrable
      (fun w : Fin n → ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, ⟪u i, u j⟫_ℝ * (w i * w j)) ν :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint_pair i j).const_mul _
  rw [integral_add hint01 hint2,
    integral_add (integrable_const _) hint1, integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_finsetSum _ fun i _ ↦ (hint_w i).const_mul _]
  have hcross : ∑ i : Fin n, ∫ w : Fin n → ℝ, (2 * ⟪b, u i⟫_ℝ) * w i ∂ν = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hmean_w i, mul_zero]
  rw [hcross, add_zero,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint_pair i j).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint_pair i j).const_mul _]
  simp_rw [integral_const_mul, hcov]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp [mul_comm]

/-! ### 2. Measurability, Bias-Variance Identity, and Integrability of KRR Errors -/

private lemma empiricalResolvent_eq_posAddSmulEquiv_eb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ]
    {n : ℕ} (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    RKHS.empiricalResolvent H x hlam =
      posAddSmulEquiv (RKHS.empiricalCovOp H x) (RKHS.isPositive_empiricalCovOp H x) hlam := by
  ext f; rw [RKHS.empiricalResolvent_apply, posAddSmulEquiv_apply]

private lemma weightedEmpiricalResolvent_eq_posAddSmulEquiv_eb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ]
    {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    RKHS.weightedEmpiricalResolvent H w hw x hlam =
      posAddSmulEquiv (RKHS.weightedEmpiricalCovOp H w x)
        (RKHS.isPositive_weightedEmpiricalCovOp H w hw x) hlam := by
  ext f; rw [RKHS.weightedEmpiricalResolvent_apply, posAddSmulEquiv_apply]

/-- Joint measurability of `l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam)
f_star`. -/
theorem measurable_l2ErrorSq_unweightedKRR {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    (f_star : H) {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Measurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
      l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star) := by
  let rankOneMap : H → (H →L[ℝ] H) := fun k ↦ ContinuousLinearMap.smulRight (innerSL ℝ k) k
  have hro_cont : Continuous rankOneMap :=
    (ContinuousLinearMap.smulRightL ℝ H H).continuous₂.comp
      ((innerSL ℝ (E := H)).continuous.prodMk continuous_id)
  have hker_eq (z : X) :
      (RKHS.kerFun H z).comp (RKHS.eval H z) = rankOneMap (RKHS.kerFun H z 1) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    dsimp [rankOneMap]; simp only [RKHS.eval_apply]
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
    conv_lhs => rw [show v z = (v z) • (1 : ℝ) by simp]
    exact (RKHS.kerFun H z).map_smul (v z) 1
  have hS_sm : StronglyMeasurable
      (fun x : Fin n → X ↦ RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) := by
    have heq : (fun x : Fin n → X ↦ RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) =
        fun x ↦ ((n : ℝ)⁻¹ • ∑ i : Fin n, rankOneMap (RKHS.kerFun H (x i) 1)) +
          lam • (1 : H →L[ℝ] H) := by
      refine funext fun x ↦ ?_
      rw [RKHS.empiricalCovOp_def]; simp_rw [hker_eq]
    rw [heq]
    exact ((Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      hro_cont.comp_stronglyMeasurable
        (hM.stronglyMeasurable_kerFun_one.comp_measurable
          (measurable_pi_apply i))).const_smul (n : ℝ)⁻¹).add stronglyMeasurable_const
  have hR_sm : StronglyMeasurable
      (fun x : Fin n → X ↦ (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap) := by
    have heq : (fun x : Fin n → X ↦
        (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap) =
        fun x ↦ Ring.inverse (RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) := by
      refine funext fun x ↦ ?_
      rw [empiricalResolvent_eq_posAddSmulEquiv_eb x hlam, posAddSmulEquiv_symm_eq_ringInverse]
    rw [heq]
    refine stronglyMeasurable_comp_continuousAt_eb hS_sm fun x ↦ ?_
    have hunit_coe :
        ((RKHS.empiricalResolvent H x hlam).toUnit : H →L[ℝ] H) =
          RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change (RKHS.empiricalResolvent H x hlam) v = _
      rw [RKHS.empiricalResolvent_apply, add_apply, smul_apply, one_apply_eq_self]
    rw [← hunit_coe]
    exact NormedRing.inverse_continuousAt (RKHS.empiricalResolvent H x hlam).toUnit
  have hrhs_sm : StronglyMeasurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
      RKHS.empiricalRHS H xw.1 (obsResponse f_star xw.1 xw.2)) := by
    have heq : (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
        RKHS.empiricalRHS H xw.1 (obsResponse f_star xw.1 xw.2)) =
        fun xw ↦ (n : ℝ)⁻¹ • ∑ i : Fin n,
          (obsResponse f_star xw.1 xw.2 i) • RKHS.kerFun H (xw.1 i) 1 := by
      refine funext fun xw ↦ ?_
      rw [RKHS.empiricalRHS_def]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [show obsResponse f_star xw.1 xw.2 i =
        (obsResponse f_star xw.1 xw.2 i) • (1 : ℝ) by simp]
      exact (RKHS.kerFun H (xw.1 i)).map_smul _ 1
    rw [heq]
    refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹
    have hy_meas : Measurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
        obsResponse f_star xw.1 xw.2 i) := by
      simp only [obsResponse_apply]
      exact ((hM.measurable_apply f_star).comp ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_pi_apply i).comp measurable_snd)
    exact hy_meas.stronglyMeasurable.smul
      (hM.stronglyMeasurable_kerFun_one.comp_measurable
        ((measurable_pi_apply i).comp measurable_fst))
  have hkrr_sm : StronglyMeasurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
      unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) := by
    have heq : (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
        unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) =
        fun xw ↦ (RKHS.empiricalResolvent H xw.1 hlam).symm.toContinuousLinearMap
          (RKHS.empiricalRHS H xw.1 (obsResponse f_star xw.1 xw.2)) := by
      refine funext fun xw ↦ ?_
      rw [unweightedKRR_eq_krrEstimator, RKHS.krrEstimator_eq_empiricalResolvent_symm]; rfl
    rw [heq]
    exact isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      ((hR_sm.comp_measurable measurable_fst).prodMk hrhs_sm)
  exact ((hM.continuous_l2ErrorSq_left f_star).comp_stronglyMeasurable hkrr_sm).measurable

private lemma cfcSqrt_targetCovOp_conj_nuclearENorm_lt_top' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {T : H →L[ℝ] H} (hT : 0 ≤ T) :
    (CFC.sqrt hM.targetCovOp ∘L T ∘L CFC.sqrt hM.targetCovOp).nuclearENorm < ⊤ := by
  set S : H →L[ℝ] H := CFC.sqrt hM.targetCovOp
  have hS_adj : S.adjoint = S := adjoint_cfcSqrt hM.targetCovOp
  have hSTS_nn : 0 ≤ S ∘L T ∘L S := by
    simpa only [hS_adj, comp_zero, zero_comp] using conj_le_conj_of_le hT S
  have hT_le : T ≤ ‖T‖ • (1 : H →L[ℝ] H) :=
    (opNorm_le_iff_le_smul_one_of_nonneg hT (norm_nonneg T)).mp le_rfl
  have hS1S : S ∘L (1 : H →L[ℝ] H) ∘L S = hM.targetCovOp := by
    rw [show (1 : H →L[ℝ] H) ∘L S = S from ContinuousLinearMap.ext fun _ ↦ rfl]
    exact cfcSqrt_comp_cfcSqrt hM.nonneg_targetCovOp
  have hSTS_le : S ∘L T ∘L S ≤ ‖T‖ • hM.targetCovOp := by
    calc S ∘L T ∘L S ≤ S ∘L (‖T‖ • (1 : H →L[ℝ] H)) ∘L S := by
          simpa only [hS_adj] using conj_le_conj_of_le hT_le S
      _ = ‖T‖ • hM.targetCovOp := by rw [smul_comp, comp_smul, hS1S]
  have htop : (‖T‖ • hM.targetCovOp).nuclearENorm < ⊤ := by
    rw [nuclearENorm_smul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hM.nuclearENorm_targetCovOp_lt_top
  exact (operatorTrace_le_of_le hSTS_nn hSTS_le htop).1

/-- Operator-trace monotonicity under `CFC.sqrt hM.targetCovOp` conjugation for `empiricalCovOp`. -/
theorem operatorTrace_conj_empirical_le_of_le_eb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {n : ℕ} (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam)
    {T : H →L[ℝ] H} (hT : 0 ≤ T)
    (hle : let R_hat := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
      R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat ≤ T) :
    let R_hat := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
    (CFC.sqrt hM.targetCovOp ∘L (R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat) ∘L
      CFC.sqrt hM.targetCovOp).operatorTrace ≤
        (CFC.sqrt hM.targetCovOp ∘L T ∘L CFC.sqrt hM.targetCovOp).operatorTrace := by
  intro R_hat
  set S : H →L[ℝ] H := CFC.sqrt hM.targetCovOp
  have hS_adj : S.adjoint = S := adjoint_cfcSqrt hM.targetCovOp
  have hR_sa : IsSelfAdjoint R_hat := by
    dsimp [R_hat]
    rw [empiricalResolvent_eq_posAddSmulEquiv_eb x hlam]
    exact isSelfAdjoint_posAddSmulEquiv_symm _ (RKHS.isPositive_empiricalCovOp H x) hlam
  have hK_nn : 0 ≤ R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat := by
    simpa only [hR_sa.adjoint_eq, comp_zero, zero_comp] using
      conj_le_conj_of_le (nonneg_iff_isPositive.mpr (RKHS.isPositive_empiricalCovOp H x)) R_hat
  have hSKS_nn : 0 ≤ S ∘L (R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat) ∘L S := by
    simpa only [hS_adj, comp_zero, zero_comp] using conj_le_conj_of_le hK_nn S
  have hSKS_le : S ∘L (R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat) ∘L S ≤ S ∘L T ∘L S := by
    simpa only [hS_adj] using conj_le_conj_of_le hle S
  exact (operatorTrace_le_of_le hSKS_nn hSKS_le
    (cfcSqrt_targetCovOp_conj_nuclearENorm_lt_top' hM hT)).2

/-- Orthogonal bias-variance decomposition for `unweightedKRR` in $L^2(Q)$. -/
theorem unweightedKRR_bias_variance_decomp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    (f_star : H) {n : ℕ} (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    let R_hat : H →L[ℝ] H := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
    ∃ (b_vec : H) (u : Fin n → H),
      ‖b_vec‖ ^ 2 = lam ^ 2 * ⟪hM.targetCovOp (R_hat f_star), R_hat f_star⟫_ℝ ∧
      ∑ i : Fin n, ‖u i‖ ^ 2 =
        (n : ℝ)⁻¹ * (CFC.sqrt hM.targetCovOp ∘L
          (R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat) ∘L
            CFC.sqrt hM.targetCovOp).operatorTrace ∧
      ∀ w : Fin n → ℝ,
        l2ErrorSq Q (unweightedKRR H x (obsResponse f_star x w) hlam) f_star =
          ‖b_vec + ∑ i : Fin n, w i • u i‖ ^ 2 := by
  intro R_hat
  set S : H →L[ℝ] H := CFC.sqrt hM.targetCovOp
  have hS_adj : S.adjoint = S := adjoint_cfcSqrt hM.targetCovOp
  have hR_sa : IsSelfAdjoint R_hat := by
    dsimp [R_hat]
    rw [empiricalResolvent_eq_posAddSmulEquiv_eb x hlam]
    exact isSelfAdjoint_posAddSmulEquiv_symm _ (RKHS.isPositive_empiricalCovOp H x) hlam
  let b_vec : H := -(lam • S (R_hat f_star))
  let u : Fin n → H := fun i ↦ (n : ℝ)⁻¹ • S (R_hat (RKHS.kerFun H (x i) 1))
  refine ⟨b_vec, u, ?_, ?_, fun w ↦ ?_⟩
  · dsimp [b_vec]
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hM.norm_cfcSqrt_targetCovOp_sq, ← hM.inner_targetCovOp_self]
  · set K_sa : H →L[ℝ] H := R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat
    have hK_nn : 0 ≤ K_sa := by
      simpa only [K_sa, hR_sa.adjoint_eq, comp_zero, zero_comp] using
        conj_le_conj_of_le (nonneg_iff_isPositive.mpr (RKHS.isPositive_empiricalCovOp H x)) R_hat
    have hSKS_tc : (S ∘L K_sa ∘L S).nuclearENorm < ⊤ :=
      cfcSqrt_targetCovOp_conj_nuclearENorm_lt_top' hM hK_nn
    have hmem : (S ∘L K_sa ∘L S) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
      rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
    have hsum_swap : HasSum (fun j ↦ ∑ i : Fin n, ⟪hM.basis j, u i⟫_ℝ ^ 2)
        (∑ i : Fin n, ‖u i‖ ^ 2) :=
      hasSum_sum fun i _ ↦ by
        simpa only [real_inner_comm (u i), ← sq, real_inner_self_eq_norm_sq] using
          hM.basis.hasSum_inner_mul_inner (u i) (u i)
    have hdiag (j : {k : ℕ // 0 < μ k}) :
        (∑ i : Fin n, ⟪hM.basis j, u i⟫_ℝ ^ 2) =
          (n : ℝ)⁻¹ * ⟪hM.basis j, (S ∘L K_sa ∘L S) (hM.basis j)⟫_ℝ := by
      have hcoord (i : Fin n) :
          ⟪hM.basis j, u i⟫_ℝ = (n : ℝ)⁻¹ * ((R_hat (S (hM.basis j))) (x i)) := by
        dsimp [u]; rw [real_inner_smul_right]; congr 1
        rw [← adjoint_inner_left, hS_adj, ← adjoint_inner_left, hR_sa.adjoint_eq,
          real_inner_comm, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
      have hinner_emp (v : H) :
          ⟪RKHS.empiricalCovOp H x v, v⟫_ℝ = (n : ℝ)⁻¹ * ∑ i : Fin n, (v (x i)) ^ 2 := by
        rw [RKHS.empiricalCovOp_apply, real_inner_smul_left, sum_inner]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, sq]
      simp_rw [hcoord, mul_pow]
      rw [← Finset.mul_sum, show ((n : ℝ)⁻¹) ^ 2 *
          (∑ i : Fin n, (R_hat (S (hM.basis j)) (x i)) ^ 2) =
          (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, (R_hat (S (hM.basis j)) (x i)) ^ 2) by ring,
        ← hinner_emp]
      congr 1; dsimp [K_sa]
      rw [← adjoint_inner_left, hR_sa.adjoint_eq, ← adjoint_inner_left, hS_adj, real_inner_comm]
    rw [← hsum_swap.tsum_eq]; simp_rw [hdiag]
    rw [tsum_mul_left, tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem hM.basis]
  · have hdiff : unweightedKRR H x (obsResponse f_star x w) hlam - f_star =
        -(lam • R_hat f_star) +
          ∑ i : Fin n, w i • ((n : ℝ)⁻¹ • R_hat (RKHS.kerFun H (x i) 1)) := by
      rw [unweightedKRR_eq_krrEstimator, RKHS.krrEstimator_eq_empiricalResolvent_symm]
      have hrhs : RKHS.empiricalRHS H x (obsResponse f_star x w) =
          (RKHS.empiricalResolvent H x hlam) f_star - lam • f_star +
            ∑ i : Fin n, w i • ((n : ℝ)⁻¹ • RKHS.kerFun H (x i) 1) := by
        rw [RKHS.empiricalRHS_def, RKHS.empiricalResolvent_apply]
        have hsplit : ∑ i : Fin n, RKHS.kerFun H (x i) (obsResponse f_star x w i) =
            (∑ i : Fin n, RKHS.kerFun H (x i) (f_star (x i))) +
              ∑ i : Fin n, w i • RKHS.kerFun H (x i) 1 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [obsResponse_apply, map_add]; congr 1
          conv_lhs => rw [show w i = (w i) • (1 : ℝ) by simp]
          exact (RKHS.kerFun H (x i)).map_smul (w i) 1
        rw [hsplit, smul_add, ← RKHS.empiricalCovOp_apply, Finset.smul_sum,
          show (∑ i : Fin n, (n : ℝ)⁻¹ • w i • RKHS.kerFun H (x i) 1) =
            ∑ i : Fin n, w i • ((n : ℝ)⁻¹ • RKHS.kerFun H (x i) 1) from
              Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _]
        abel
      rw [hrhs, map_add, map_sub, (RKHS.empiricalResolvent H x hlam).symm_apply_apply,
        map_smul, map_sum]
      change f_star - lam • R_hat f_star +
        (∑ i : Fin n, R_hat (w i • ((n : ℝ)⁻¹ • RKHS.kerFun H (x i) 1))) - f_star = _
      simp only [map_smul]; abel
    rw [← hM.norm_cfcSqrt_targetCovOp_sub_sq, hdiff]
    congr 2
    simp only [b_vec, u, S, map_add, map_neg, map_smul, map_sum]

/-- Uniform Bochner integrability of `l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse ...) hlam)
f_star` under `sampleMeasure P κ_w n` for any `MercerRKHS` with `κ`-bounded kernel and
sub-Gaussian noise. -/
theorem integrable_l2ErrorSq_unweightedKRR {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (f_star : H) {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
      l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
      (sampleMeasure P κ_w n) := by
  set μs := sampleMeasure P κ_w n
  have hmeas := measurable_l2ErrorSq_unweightedKRR hM f_star (n := n) hlam
  have hS1S : CFC.sqrt hM.targetCovOp ∘L (1 : H →L[ℝ] H) ∘L CFC.sqrt hM.targetCovOp =
      hM.targetCovOp := by
    rw [show (1 : H →L[ℝ] H) ∘L CFC.sqrt hM.targetCovOp = CFC.sqrt hM.targetCovOp from
      ContinuousLinearMap.ext fun _ ↦ rfl]
    exact cfcSqrt_comp_cfcSqrt hM.nonneg_targetCovOp
  have h1_nn : (0 : H →L[ℝ] H) ≤ 1 := by
    rw [nonneg_iff_isPositive, isPositive_def']
    exact ⟨IsSelfAdjoint.one _, fun v ↦ by simp [reApplyInnerSelf_apply]⟩
  have hdom : Integrable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
      2 * (κ ^ 2 * ‖f_star‖ ^ 2) +
        2 * (κ ^ 2 / (4 * n * lam)) * ∑ i : Fin n, (xw.2 i) ^ 2) μs :=
    (integrable_const _).add
      ((integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_sq_coord_sampleMeasure P hw i).1).const_mul _)
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun xw ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (l2ErrorSq_nonneg Q _ f_star)]
  obtain ⟨b_vec, u, hb_eq, hu_eq, hl2_eq⟩ := unweightedKRR_bias_variance_decomp hM f_star xw.1 hlam
  rw [hl2_eq xw.2]
  have hb_glob : ‖b_vec‖ ^ 2 ≤ κ ^ 2 * ‖f_star‖ ^ 2 := by
    set R_hat := (RKHS.empiricalResolvent H xw.1 hlam).symm.toContinuousLinearMap
    have hR_norm : ‖R_hat‖ ≤ lam⁻¹ := RKHS.opNorm_empiricalResolvent_symm_le H xw.1 hlam
    have hR_f : lam ^ 2 * ‖R_hat f_star‖ ^ 2 ≤ ‖f_star‖ ^ 2 := by
      have h1 : ‖R_hat f_star‖ ≤ lam⁻¹ * ‖f_star‖ :=
        (R_hat.le_opNorm f_star).trans (mul_le_mul_of_nonneg_right hR_norm (norm_nonneg _))
      calc lam ^ 2 * ‖R_hat f_star‖ ^ 2
          ≤ lam ^ 2 * (lam⁻¹ * ‖f_star‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _)
        _ = ‖f_star‖ ^ 2 := by field_simp [hlam.ne']
    have htarget : ⟪hM.targetCovOp (R_hat f_star), R_hat f_star⟫_ℝ ≤
        κ ^ 2 * ‖R_hat f_star‖ ^ 2 := by
      rw [hM.inner_targetCovOp_self, l2ErrorSq_zero_right]
      have hint_sq : Integrable (fun z ↦ (R_hat f_star z) ^ 2) Q :=
        hM.integrable_sq_apply (R_hat f_star)
      refine (integral_mono hint_sq (integrable_const (κ ^ 2 * ‖R_hat f_star‖ ^ 2))
        fun z ↦ ?_).trans_eq (by simp)
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hκ.abs_apply_le _ z) 2
    rw [hb_eq]
    calc lam ^ 2 * ⟪hM.targetCovOp (R_hat f_star), R_hat f_star⟫_ℝ
        ≤ lam ^ 2 * (κ ^ 2 * ‖R_hat f_star‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htarget (sq_nonneg _)
      _ = κ ^ 2 * (lam ^ 2 * ‖R_hat f_star‖ ^ 2) := by ring
      _ ≤ κ ^ 2 * ‖f_star‖ ^ 2 := mul_le_mul_of_nonneg_left hR_f (sq_nonneg _)
  have hu_glob : ∑ i : Fin n, ‖u i‖ ^ 2 ≤ κ ^ 2 / (4 * n * lam) := by
    have hT_nn : 0 ≤ (4 * lam)⁻¹ • (1 : H →L[ℝ] H) := smul_nonneg (by positivity) h1_nn
    have hinv4 := posAddSmulEquiv_symm_comp_self_comp_symm_le_inv_four_mul
      (RKHS.empiricalCovOp H xw.1) (RKHS.isPositive_empiricalCovOp H xw.1) hlam
    rw [← empiricalResolvent_eq_posAddSmulEquiv_eb xw.1 hlam] at hinv4
    have htr_le := operatorTrace_conj_empirical_le_of_le_eb hM xw.1 hlam hT_nn hinv4
    rw [smul_comp, comp_smul, hS1S, operatorTrace_smul, hM.operatorTrace_targetCovOp] at htr_le
    set R_hat := (RKHS.empiricalResolvent H xw.1 hlam).symm.toContinuousLinearMap
    have htr_κ : (CFC.sqrt hM.targetCovOp ∘L (R_hat ∘L RKHS.empiricalCovOp H xw.1 ∘L R_hat) ∘L
        CFC.sqrt hM.targetCovOp).operatorTrace ≤ (4 * lam)⁻¹ * κ ^ 2 :=
      htr_le.trans (mul_le_mul_of_nonneg_left
        (hM.tsum_eigenvalues_le_sq_of_isKappaBoundedKernel hκ) (by positivity))
    rw [hu_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * ((4 * lam)⁻¹ * κ ^ 2) :=
            mul_le_mul_of_nonneg_left htr_κ (by positivity)
        _ = κ ^ 2 / (4 * (n : ℝ) * lam) := by ring
  have hsum_sq : ‖∑ i : Fin n, xw.2 i • u i‖ ^ 2 ≤
      (∑ i : Fin n, ‖u i‖ ^ 2) * ∑ i : Fin n, (xw.2 i) ^ 2 := by
    calc ‖∑ i : Fin n, xw.2 i • u i‖ ^ 2
        ≤ (∑ i : Fin n, ‖xw.2 i • u i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ i : Fin n, |xw.2 i| * ‖u i‖) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (∑ i : Fin n, |xw.2 i| ^ 2) * (∑ i : Fin n, ‖u i‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |xw.2 i|) (fun i ↦ ‖u i‖)
      _ = (∑ i : Fin n, ‖u i‖ ^ 2) * ∑ i : Fin n, (xw.2 i) ^ 2 := by
          simp_rw [sq_abs]; ring
  have htri : ‖b_vec + ∑ i : Fin n, xw.2 i • u i‖ ^ 2 ≤
      2 * ‖b_vec‖ ^ 2 + 2 * ‖∑ i : Fin n, xw.2 i • u i‖ ^ 2 := by
    have h0 : 0 ≤ ‖b_vec - ∑ i : Fin n, xw.2 i • u i‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at h0; rw [norm_add_sq_real]; linarith
  have hsum_nn : 0 ≤ ∑ i : Fin n, (xw.2 i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hu_glob hsum_nn]

/-- Joint measurability of `l2ErrorSq Q (reweightedKRR H ρ hρ hτ xw.1 (obsResponse f_star xw.1
xw.2) hlam) f_star`. -/
theorem measurable_l2ErrorSq_reweightedKRR {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {ρ : X → ℝ} (hρ_meas : Measurable ρ) (hρ : ∀ z, 0 ≤ ρ z) {τ : ℝ} (hτ : 0 ≤ τ)
    (f_star : H) {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Measurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
      l2ErrorSq Q (reweightedKRR H ρ hρ hτ xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star) := by
  let wfn : (Fin n → X) → (Fin n → ℝ) := fun x i ↦ truncatedLR ρ τ (x i)
  have hwfn_nn (x : Fin n → X) (i : Fin n) : 0 ≤ wfn x i := truncatedLR_nonneg (hρ (x i)) hτ
  have hwfn_meas (i : Fin n) : Measurable (fun x : Fin n → X ↦ wfn x i) :=
    (measurable_truncatedLR hρ_meas τ).comp (measurable_pi_apply i)
  let rankOneMap : H → (H →L[ℝ] H) := fun k ↦ ContinuousLinearMap.smulRight (innerSL ℝ k) k
  have hro_cont : Continuous rankOneMap :=
    (ContinuousLinearMap.smulRightL ℝ H H).continuous₂.comp
      ((innerSL ℝ (E := H)).continuous.prodMk continuous_id)
  have hker_eq (z : X) :
      (RKHS.kerFun H z).comp (RKHS.eval H z) = rankOneMap (RKHS.kerFun H z 1) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    dsimp [rankOneMap]; simp only [RKHS.eval_apply]
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
    conv_lhs => rw [show v z = (v z) • (1 : ℝ) by simp]
    exact (RKHS.kerFun H z).map_smul (v z) 1
  have hS_sm : StronglyMeasurable
      (fun x : Fin n → X ↦ RKHS.weightedEmpiricalCovOp H (wfn x) x + lam • (1 : H →L[ℝ] H)) := by
    have heq : (fun x : Fin n → X ↦
        RKHS.weightedEmpiricalCovOp H (wfn x) x + lam • (1 : H →L[ℝ] H)) =
        fun x ↦ ((n : ℝ)⁻¹ • ∑ i : Fin n, wfn x i • rankOneMap (RKHS.kerFun H (x i) 1)) +
          lam • (1 : H →L[ℝ] H) := by
      refine funext fun x ↦ ?_
      rw [RKHS.weightedEmpiricalCovOp_def]; simp_rw [hker_eq]
    rw [heq]
    exact ((Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hwfn_meas i).stronglyMeasurable.smul (hro_cont.comp_stronglyMeasurable
        (hM.stronglyMeasurable_kerFun_one.comp_measurable
          (measurable_pi_apply i)))).const_smul (n : ℝ)⁻¹).add stronglyMeasurable_const
  have hR_sm : StronglyMeasurable (fun x : Fin n → X ↦
      (RKHS.weightedEmpiricalResolvent H (wfn x) (hwfn_nn x) x
        hlam).symm.toContinuousLinearMap) := by
    have heq : (fun x : Fin n → X ↦
        (RKHS.weightedEmpiricalResolvent H (wfn x) (hwfn_nn x) x hlam).symm.toContinuousLinearMap) =
        fun x ↦ Ring.inverse (RKHS.weightedEmpiricalCovOp H (wfn x) x + lam • (1 : H →L[ℝ] H)) := by
      refine funext fun x ↦ ?_
      rw [weightedEmpiricalResolvent_eq_posAddSmulEquiv_eb (wfn x) (hwfn_nn x) x hlam,
        posAddSmulEquiv_symm_eq_ringInverse]
    rw [heq]
    refine stronglyMeasurable_comp_continuousAt_eb hS_sm fun x ↦ ?_
    have hunit_coe :
        ((RKHS.weightedEmpiricalResolvent H (wfn x) (hwfn_nn x) x hlam).toUnit : H →L[ℝ] H) =
          RKHS.weightedEmpiricalCovOp H (wfn x) x + lam • (1 : H →L[ℝ] H) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change (RKHS.weightedEmpiricalResolvent H (wfn x) (hwfn_nn x) x hlam) v = _
      rw [RKHS.weightedEmpiricalResolvent_apply, add_apply, smul_apply, one_apply_eq_self]
    rw [← hunit_coe]
    exact NormedRing.inverse_continuousAt
      (RKHS.weightedEmpiricalResolvent H (wfn x) (hwfn_nn x) x hlam).toUnit
  have hrhs_sm : StronglyMeasurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
      RKHS.weightedEmpiricalRHS H (wfn xw.1) xw.1 (obsResponse f_star xw.1 xw.2)) := by
    have heq : (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
        RKHS.weightedEmpiricalRHS H (wfn xw.1) xw.1 (obsResponse f_star xw.1 xw.2)) =
        fun xw ↦ (n : ℝ)⁻¹ • ∑ i : Fin n,
          (wfn xw.1 i * obsResponse f_star xw.1 xw.2 i) • RKHS.kerFun H (xw.1 i) 1 := by
      refine funext fun xw ↦ ?_
      rw [RKHS.weightedEmpiricalRHS_def]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [show obsResponse f_star xw.1 xw.2 i =
        (obsResponse f_star xw.1 xw.2 i) • (1 : ℝ) by simp]
      rw [(RKHS.kerFun H (xw.1 i)).map_smul _ 1, smul_smul]
    rw [heq]
    refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹
    have hy_meas : Measurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
        wfn xw.1 i * obsResponse f_star xw.1 xw.2 i) := by
      simp only [obsResponse_apply]
      exact ((hwfn_meas i).comp measurable_fst).mul
        (((hM.measurable_apply f_star).comp ((measurable_pi_apply i).comp measurable_fst)).add
          ((measurable_pi_apply i).comp measurable_snd))
    exact hy_meas.stronglyMeasurable.smul
      (hM.stronglyMeasurable_kerFun_one.comp_measurable
        ((measurable_pi_apply i).comp measurable_fst))
  have hkrr_sm : StronglyMeasurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
      reweightedKRR H ρ hρ hτ xw.1 (obsResponse f_star xw.1 xw.2) hlam) := by
    have heq : (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
        reweightedKRR H ρ hρ hτ xw.1 (obsResponse f_star xw.1 xw.2) hlam) =
        fun xw ↦
          (RKHS.weightedEmpiricalResolvent H (wfn xw.1) (hwfn_nn xw.1) xw.1
            hlam).symm.toContinuousLinearMap
            (RKHS.weightedEmpiricalRHS H (wfn xw.1) xw.1 (obsResponse f_star xw.1 xw.2)) := by
      refine funext fun xw ↦ ?_
      rw [reweightedKRR_def, RKHS.weightedKrrEstimator_def]; rfl
    rw [heq]
    exact isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      ((hR_sm.comp_measurable measurable_fst).prodMk hrhs_sm)
  exact ((hM.continuous_l2ErrorSq_left f_star).comp_stronglyMeasurable hkrr_sm).measurable

/-- Deterministic pointwise upper bound on `l2ErrorSq Q (reweightedKRR ...) f_star` in terms of
`‖f_star‖ ^ 2` and the sample sum of squared noises `∑ i, (w i) ^ 2`. -/
theorem l2ErrorSq_reweightedKRR_le_sq_noise {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} [IsProbabilityMeasure Q]
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    (ρ : X → ℝ) (hρ : ∀ z, 0 ≤ ρ z) {τ : ℝ} (hτ : 0 ≤ τ)
    (f_star : H) {n : ℕ} (x : Fin n → X) (w : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    l2ErrorSq Q (reweightedKRR H ρ hρ hτ x (obsResponse f_star x w) hlam) f_star ≤
      4 * κ ^ 2 * ‖f_star‖ ^ 2 +
        (2 * κ ^ 2 * (n : ℝ)⁻¹ * τ / lam) * ∑ i : Fin n, (w i) ^ 2 := by
  set fhat := reweightedKRR H ρ hρ hτ x (obsResponse f_star x w) hlam
  have hopt := RKHS.mul_norm_sq_weightedKrrEstimator_le H (fun i ↦ truncatedLR ρ τ (x i))
    (fun i ↦ truncatedLR_nonneg (hρ (x i)) hτ) x (obsResponse f_star x w) hlam f_star
  rw [← reweightedKRR_def H ρ hρ hτ x (obsResponse f_star x w) hlam] at hopt
  change lam * ‖fhat‖ ^ 2 ≤ _ at hopt
  have hloss_le : ∑ i : Fin n, truncatedLR ρ τ (x i) *
      ‖f_star (x i) - obsResponse f_star x w i‖ ^ 2 ≤ τ * ∑ i : Fin n, (w i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [obsResponse_apply, sub_add_cancel_left, norm_neg, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (truncatedLR_le_level ρ τ (x i)) (sq_nonneg _)
  have hmul_le : lam * ‖fhat‖ ^ 2 ≤
      lam * ‖f_star‖ ^ 2 + (n : ℝ)⁻¹ * τ * ∑ i : Fin n, (w i) ^ 2 := by
    have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) *
        ‖f_star (x i) - obsResponse f_star x w i‖ ^ 2 ≤ (n : ℝ)⁻¹ * (τ * ∑ i : Fin n, (w i) ^ 2) :=
      mul_le_mul_of_nonneg_left hloss_le (by positivity)
    linarith
  have hfhat_sq : ‖fhat‖ ^ 2 ≤ ‖f_star‖ ^ 2 + ((n : ℝ)⁻¹ * τ / lam) * ∑ i : Fin n, (w i) ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hmul_le hlam.le
    rw [mul_div_cancel_left₀ _ hlam.ne'] at hdiv
    refine hdiv.trans_eq ?_
    field_simp [hlam.ne']
  have hl2_dom : l2ErrorSq Q fhat f_star ≤ κ ^ 2 * ‖fhat - f_star‖ ^ 2 := by
    have hsub : (fhat : X → ℝ) - (f_star : X → ℝ) = ⇑(fhat - f_star) := funext fun z ↦ by
      change fhat z - f_star z = (fhat - f_star) z
      rw [← RKHS.eval_apply, ← RKHS.eval_apply, ← RKHS.eval_apply, map_sub]
    rw [l2ErrorSq_eq_zero_right_sub, hsub, l2ErrorSq_zero_right]
    refine (integral_mono (hM.integrable_sq_apply _)
      (integrable_const (κ ^ 2 * ‖fhat - f_star‖ ^ 2)) fun z ↦ ?_).trans_eq (by simp)
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hκ.abs_apply_le _ z) 2
  have hnorm_sub : ‖fhat - f_star‖ ^ 2 ≤ 2 * ‖fhat‖ ^ 2 + 2 * ‖f_star‖ ^ 2 := by
    have h0 : 0 ≤ ‖fhat + f_star‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at h0; rw [norm_sub_sq_real]; linarith
  calc l2ErrorSq Q fhat f_star
      ≤ κ ^ 2 * ‖fhat - f_star‖ ^ 2 := hl2_dom
    _ ≤ κ ^ 2 * (2 * ‖fhat‖ ^ 2 + 2 * ‖f_star‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sub (sq_nonneg _)
    _ ≤ κ ^ 2 * (2 * (‖f_star‖ ^ 2 + ((n : ℝ)⁻¹ * τ / lam) * ∑ i : Fin n, (w i) ^ 2) +
          2 * ‖f_star‖ ^ 2) := by
        gcongr
    _ = 4 * κ ^ 2 * ‖f_star‖ ^ 2 + (2 * κ ^ 2 * (n : ℝ)⁻¹ * τ / lam) * ∑ i : Fin n, (w i) ^ 2 := by
        ring

/-- Uniform Bochner integrability of `l2ErrorSq Q (reweightedKRR ...) f_star` under
`sampleMeasure P κ_w n` for any `MercerRKHS` with `κ`-bounded kernel and sub-Gaussian noise. -/
theorem integrable_l2ErrorSq_reweightedKRR {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    {ρ : X → ℝ} (hρ_meas : Measurable ρ) (hρ : ∀ z, 0 ≤ ρ z) {τ : ℝ} (hτ : 0 ≤ τ)
    (f_star : H) {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
      l2ErrorSq Q (reweightedKRR H ρ hρ hτ xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
      (sampleMeasure P κ_w n) := by
  set μs := sampleMeasure P κ_w n
  have hmeas := measurable_l2ErrorSq_reweightedKRR hM hρ_meas hρ hτ f_star (n := n) hlam
  have hdom : Integrable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
      4 * κ ^ 2 * ‖f_star‖ ^ 2 +
        (2 * κ ^ 2 * (n : ℝ)⁻¹ * τ / lam) * ∑ i : Fin n, (xw.2 i) ^ 2) μs :=
    (integrable_const _).add
      ((integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_sq_coord_sampleMeasure P hw i).1).const_mul _)
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun xw ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (l2ErrorSq_nonneg Q _ f_star)]
  exact l2ErrorSq_reweightedKRR_le_sq_noise hM hκ ρ hρ hτ f_star xw.1 xw.2 hlam

/-! ### 3. Mercer Covariance Identity, Square-Root Basis Action, and Critical Threshold -/

/-- Under a `κ`-bounded `MercerRKHS H Q μ φ`, `hM.targetCovOp` coincides with `RKHS.covOp H Q`. -/
theorem MercerRKHS.targetCovOp_eq_covOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} [IsProbabilityMeasure Q] {μ : ℕ → ℝ} {φ : ℕ → X → ℝ}
    (hM : MercerRKHS H Q μ φ) {κ : ℝ} (hκ : IsKappaBoundedKernel H κ) :
    hM.targetCovOp = RKHS.covOp H Q := by
  have hint_cov := hM.integrable_rankOne_kerFun_of_isKappaBoundedKernel (P := Q) hκ
  set Δ : H →L[ℝ] H := hM.targetCovOp - RKHS.covOp H Q
  have hΔ_sa : IsSelfAdjoint Δ :=
    hM.isSelfAdjoint_targetCovOp.sub (RKHS.isSelfAdjoint_covOp H hint_cov)
  have hΔ_quad (v : H) : ⟪Δ v, v⟫_ℝ = 0 := by
    rw [sub_apply, inner_sub_left, hM.inner_targetCovOp_self, l2ErrorSq_zero_right,
      RKHS.inner_covOp_eq_integral H hint_cov]
    have heq : (fun x : X ↦ (v x) ^ 2) = fun x : X ↦ ⟪v x, v x⟫_ℝ := funext fun x ↦ by
      simp [sq]
    rw [heq, sub_self]
  have hΔ_zero : Δ = 0 := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    have hp := hΔ_quad (u + v)
    have hm := hΔ_quad (u - v)
    have hsym : ⟪Δ v, u⟫_ℝ = ⟪Δ u, v⟫_ℝ := by
      rw [real_inner_comm u (Δ v)]
      exact (isSelfAdjoint_iff_isSymmetric.mp hΔ_sa u v).symm
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hΔ_quad u, hΔ_quad v,
      hsym] at hp
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hΔ_quad u, hΔ_quad v,
      hsym] at hm
    simp only [zero_apply, inner_zero_left, zero_add, add_zero] at hp hm ⊢
    linarith
  exact sub_eq_zero.mp hΔ_zero

/-- Action of `CFC.sqrt hM.targetCovOp` on each Mercer basis element `hM.basis j`. -/
theorem MercerRKHS.cfcSqrt_targetCovOp_basis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    (j : {j : ℕ // 0 < μ j}) :
    CFC.sqrt hM.targetCovOp (hM.basis j) = Real.sqrt (μ j.1) • hM.basis j := by
  let d : lp (fun _ : {j : ℕ // 0 < μ j} ↦ ℝ) ∞ :=
    ⟨fun k ↦ Real.sqrt (μ k.1), memℓp_infty ⟨Real.sqrt (μ 0), by
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hM.mercer_eigenvalues.le_zero k.1)⟩⟩
  let S : H →L[ℝ] H :=
    hM.basis.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((lp.diagonalCLM (p := (2 : ℝ≥0∞)) d).comp
        hM.basis.repr.toLinearIsometry.toContinuousLinearMap)
  have hS_coord (x : H) (k : {j : ℕ // 0 < μ j}) :
      hM.basis.repr (S x) k = Real.sqrt (μ k.1) * hM.basis.repr x k := by
    simp [S, d]
  have hS_diag (k : {j : ℕ // 0 < μ j}) : S (hM.basis k) = Real.sqrt (μ k.1) • hM.basis k := by
    classical
    apply hM.basis.repr.injective
    ext i
    rw [hS_coord (hM.basis k) i, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      hM.basis.repr_self]
    by_cases hik : i = k
    · subst hik; simp
    · simp [lp.single_apply, Pi.single_eq_of_ne hik]
  have hS_nn : 0 ≤ S := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ
      rw [← hM.basis.repr.inner_map_map (S x) y, ← hM.basis.repr.inner_map_map x (S y),
        lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun i ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, hS_coord]; ring
    · rw [reApplyInnerSelf_apply, RCLike.re_to_real, ← hM.basis.repr.inner_map_map (S x) x,
        lp.inner_eq_tsum]
      refine tsum_nonneg fun i ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, hS_coord]
      nlinarith [Real.sqrt_nonneg (μ i.1), sq_nonneg (hM.basis.repr x i)]
  have hS_sq : S ∘L S = hM.targetCovOp := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    apply hM.basis.repr.injective
    ext i
    rw [comp_apply, hS_coord, hS_coord, hM.targetCovOp_repr_apply, ← mul_assoc,
      Real.mul_self_sqrt i.2.le]
  have hS_eq : S = CFC.sqrt hM.targetCovOp :=
    (eq_cfcSqrt_iff hM.nonneg_targetCovOp).mpr ⟨hS_nn, hS_sq⟩
  rw [← hS_eq, hS_diag j]

/-- Canonical critical threshold `sInf {δ > 0 | A * criticalDim μ δ ≤ δ ^ 2}`. -/
def criticalThreshold (μ : ℕ → ℝ) (A : ℝ) : ℝ :=
  sInf {δ : ℝ | 0 < δ ∧ A * (RKHS.criticalDim μ δ : ℝ) ≤ δ ^ 2}

/-- Definitional formula for `criticalThreshold`. -/
theorem criticalThreshold_def (μ : ℕ → ℝ) (A : ℝ) :
    criticalThreshold μ A =
      sInf {δ : ℝ | 0 < δ ∧ A * (RKHS.criticalDim μ δ : ℝ) ≤ δ ^ 2} := by rfl

/-- Fixed-point threshold existence and optimal-comparison inequality for any Mercer eigenvalue
sequence `μ` and positive scale `A > 0`, using right-continuity and antitonicity of
`RKHS.criticalDim μ`. -/
theorem exists_criticalThreshold_bounded {μ : ℕ → ℝ} (hμ : RKHS.IsMercerEigenvalueSeq μ)
    {A : ℝ} (hA : 0 < A) :
    let δ_n := criticalThreshold μ A
    0 < δ_n ∧
      A * (RKHS.criticalDim μ δ_n : ℝ) ≤ δ_n ^ 2 ∧
      ∀ {c δ : ℝ}, 0 < c → 0 < δ →
        δ_n ^ 2 ≤ max 1 c * (δ ^ 2 + (A / c) * (RKHS.criticalDim μ δ : ℝ)) := by
  intro δ_n
  set S : Set ℝ := {δ : ℝ | 0 < δ ∧ A * (RKHS.criticalDim μ δ : ℝ) ≤ δ ^ 2}
  have hS_ne : S.Nonempty := by
    let δ₀ : ℝ := Real.sqrt (A * (RKHS.criticalDim μ 1 : ℝ)) + 1
    have hδ₀_ge1 : 1 ≤ δ₀ := by
      dsimp [δ₀]; linarith [Real.sqrt_nonneg (A * (RKHS.criticalDim μ 1 : ℝ))]
    have hδ₀_pos : 0 < δ₀ := by linarith
    have hd_le : RKHS.criticalDim μ δ₀ ≤ RKHS.criticalDim μ 1 :=
      RKHS.antitoneOn_criticalDim hμ zero_lt_one hδ₀_pos hδ₀_ge1
    refine ⟨δ₀, hδ₀_pos, ?_⟩
    have h1 : A * (RKHS.criticalDim μ δ₀ : ℝ) ≤ A * (RKHS.criticalDim μ 1 : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hd_le) hA.le
    have h2 : A * (RKHS.criticalDim μ 1 : ℝ) =
        (Real.sqrt (A * (RKHS.criticalDim μ 1 : ℝ))) ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm
    have h3 : (Real.sqrt (A * (RKHS.criticalDim μ 1 : ℝ))) ^ 2 ≤ δ₀ ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [δ₀]; linarith) 2
    exact h1.trans (h2.trans_le h3)
  have hS_lo : ∀ δ ∈ S, Real.sqrt A ≤ δ := fun δ ⟨hδ, hle⟩ ↦ by
    have hd1 : (1 : ℝ) ≤ (RKHS.criticalDim μ δ : ℝ) := by
      exact_mod_cast RKHS.one_le_criticalDim hμ hδ
    have hA_le : A ≤ δ ^ 2 := le_trans (le_mul_of_one_le_right hA.le hd1) hle
    exact (Real.sqrt_le_sqrt hA_le).trans_eq (Real.sqrt_sq hδ.le)
  have hbdd : BddBelow S := ⟨Real.sqrt A, hS_lo⟩
  have hδ_ge : Real.sqrt A ≤ δ_n := le_csInf hS_ne hS_lo
  have hδ_pos : 0 < δ_n := lt_of_lt_of_le (Real.sqrt_pos.mpr hA) hδ_ge
  set d := RKHS.criticalDim μ δ_n
  have hd1 : 1 ≤ d := RKHS.one_le_criticalDim hμ hδ_pos
  have hη : ∃ η : ℝ, 0 < η ∧
      ∀ δ' : ℝ, δ_n ≤ δ' → δ' < δ_n + η → RKHS.criticalDim μ δ' = d := by
    rcases eq_or_lt_of_le hd1 with hd_eq | hd_gt
    · refine ⟨1, zero_lt_one, fun δ' hlo _ ↦ ?_⟩
      have hδ' : 0 < δ' := lt_of_lt_of_le hδ_pos hlo
      have h1 : 1 ≤ RKHS.criticalDim μ δ' := RKHS.one_le_criticalDim hμ hδ'
      have h2 : RKHS.criticalDim μ δ' ≤ d := RKHS.antitoneOn_criticalDim hμ hδ_pos hδ' hlo
      omega
    · have hlt : δ_n ^ 2 < μ (d - 2) :=
        RKHS.lt_eigenvalue_of_lt_criticalDim_sub_one μ δ_n (by omega)
      have hsqrt_gt : δ_n < Real.sqrt (μ (d - 2)) := by
        rw [← Real.sqrt_sq hδ_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
      refine ⟨Real.sqrt (μ (d - 2)) - δ_n, sub_pos.mpr hsqrt_gt, fun δ' hlo hhi ↦ ?_⟩
      have hδ' : 0 < δ' := lt_of_lt_of_le hδ_pos hlo
      have hle_d : RKHS.criticalDim μ δ' ≤ d := RKHS.antitoneOn_criticalDim hμ hδ_pos hδ' hlo
      have hge_d : d ≤ RKHS.criticalDim μ δ' := by
        by_contra hlt_d; push Not at hlt_d
        have hd'1 : 1 ≤ RKHS.criticalDim μ δ' := RKHS.one_le_criticalDim hμ hδ'
        have hμ_le := (hμ.antitone (by omega : RKHS.criticalDim μ δ' - 1 ≤ d - 2)).trans
          (RKHS.eigenvalue_criticalDim_sub_one_le hμ hδ')
        have hδ'_sq : δ' ^ 2 < μ (d - 2) := by
          have h1 : δ' < Real.sqrt (μ (d - 2)) := by linarith
          calc δ' ^ 2 < (Real.sqrt (μ (d - 2))) ^ 2 :=
                pow_lt_pow_left₀ h1 hδ'.le two_ne_zero
            _ = μ (d - 2) := Real.sq_sqrt (hμ.nonneg _)
        linarith
      exact le_antisymm hle_d hge_d
  obtain ⟨η, hη_pos, hη_eq⟩ := hη
  have hfixed_le : A * (d : ℝ) ≤ δ_n ^ 2 := by
    have hseq : ∀ k : ℕ, A * (d : ℝ) ≤ (δ_n + min (η / 2) (1 / (k + 1 : ℝ))) ^ 2 := fun k ↦ by
      set ε := min (η / 2) (1 / (k + 1 : ℝ))
      have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
      have hε_lt : ε < η := (min_le_left _ _).trans_lt (by linarith)
      obtain ⟨δ, hδ_mem, hδ_lt⟩ := (csInf_lt_iff hbdd hS_ne).mp (by linarith : δ_n < δ_n + ε)
      have hδ_ge' : δ_n ≤ δ := csInf_le hbdd hδ_mem
      have hcd : RKHS.criticalDim μ δ = d := hη_eq δ hδ_ge' (hδ_lt.trans (by linarith))
      have hsq_le : δ ^ 2 ≤ (δ_n + ε) ^ 2 := pow_le_pow_left₀ hδ_mem.1.le hδ_lt.le 2
      have hle1 : A * (d : ℝ) ≤ δ ^ 2 := by simpa only [hcd] using hδ_mem.2
      exact hle1.trans hsq_le
    have htend_ε : Tendsto (fun k : ℕ ↦ min (η / 2) (1 / (k + 1 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.min (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) |>.trans_eq
        (by rw [min_eq_right (by linarith)])
    have htend : Tendsto (fun k : ℕ ↦ (δ_n + min (η / 2) (1 / (k + 1 : ℝ))) ^ 2) atTop
        (𝓝 (δ_n ^ 2)) := by
      simpa using (tendsto_const_nhds.add htend_ε).pow 2
    exact ge_of_tendsto htend (Eventually.of_forall hseq)
  refine ⟨hδ_pos, hfixed_le, fun {c δ} hc hδ ↦ ?_⟩
  rcases le_or_gt δ_n δ with hle | hlt
  · have h1 : δ_n ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hδ_pos.le hle 2
    have h2 : δ ^ 2 ≤ δ ^ 2 + (A / c) * (RKHS.criticalDim μ δ : ℝ) := by
      have hnn : 0 ≤ (A / c) * (RKHS.criticalDim μ δ : ℝ) := by positivity
      linarith
    calc δ_n ^ 2 ≤ 1 * (δ ^ 2 + (A / c) * (RKHS.criticalDim μ δ : ℝ)) := by linarith
      _ ≤ max 1 c * (δ ^ 2 + (A / c) * (RKHS.criticalDim μ δ : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left 1 c) (by positivity)
  · have hupper : δ_n ^ 2 ≤ A * (RKHS.criticalDim μ δ : ℝ) := by
      have hseq : ∀ k : ℕ, (δ_n - min ((δ_n - δ) / 2) (1 / (k + 1 : ℝ))) ^ 2 ≤
          A * (RKHS.criticalDim μ δ : ℝ) := fun k ↦ by
        set ε := min ((δ_n - δ) / 2) (1 / (k + 1 : ℝ))
        have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
        have hε_lt : ε < δ_n - δ := (min_le_left _ _).trans_lt (by linarith)
        set δ' := δ_n - ε
        have hδ'_lt : δ' < δ_n := by dsimp [δ']; linarith
        have hδ_le_δ' : δ ≤ δ' := by dsimp [δ']; linarith
        have hδ'_pos : 0 < δ' := lt_of_lt_of_le hδ hδ_le_δ'
        have hnotS : δ' ∉ S := fun hmem ↦ hδ'_lt.not_ge (csInf_le hbdd hmem)
        have hgt : δ' ^ 2 < A * (RKHS.criticalDim μ δ' : ℝ) := by
          by_contra hle; push Not at hle; exact hnotS ⟨hδ'_pos, hle⟩
        have hcd : RKHS.criticalDim μ δ' ≤ RKHS.criticalDim μ δ :=
          RKHS.antitoneOn_criticalDim hμ hδ hδ'_pos hδ_le_δ'
        exact hgt.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcd) hA.le)
      have htend_ε :
          Tendsto (fun k : ℕ ↦ min ((δ_n - δ) / 2) (1 / (k + 1 : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.min (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) |>.trans_eq
          (by rw [min_eq_right (by linarith)])
      have htend : Tendsto (fun k : ℕ ↦ (δ_n - min ((δ_n - δ) / 2) (1 / (k + 1 : ℝ))) ^ 2)
          atTop (𝓝 (δ_n ^ 2)) := by
        simpa using (tendsto_const_nhds.sub htend_ε).pow 2
      exact le_of_tendsto htend (Eventually.of_forall hseq)
    have hmul : A * (RKHS.criticalDim μ δ : ℝ) ≤
        c * (δ ^ 2 + (A / c) * (RKHS.criticalDim μ δ : ℝ)) := by
      have hcd : A * (RKHS.criticalDim μ δ : ℝ) =
          c * ((A / c) * (RKHS.criticalDim μ δ : ℝ)) := by
        field_simp [hc.ne']
      rw [hcd]; exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg δ]) hc.le
    exact hupper.trans (hmul.trans (mul_le_mul_of_nonneg_right (le_max_right 1 c) (by positivity)))

end

end Papers.arxiv_2205_02986
