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

public import Papers.arxiv_2205_02986.ExpectationMoments
import Papers.arxiv_2205_02986.LowerBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Expectation Bounds for Unweighted Kernel Ridge Regression under Bounded Covariate Shift

This module formalizes the bounded-likelihood-ratio expectation theorem and regular-kernel
corollary from
Appendix E of Ma, Pathak, and Wainwright under standard Lean axioms, together with counterexamples
and repairs for the source discrepancies:

1. **Bounded-LR expectation theorem (`unweightedKRR_bounded_exp`,
   `unweightedKRR_bounded_exp_of_three_le`, `unweightedKRR_bounded_exp_thirtytwo`)**: establishing
   `Integrable` and the exact `519 / 256` bound for `n ≥ 2` under `64 * κ ^ 2 * log n / n ≤ lam`
   (and already under `32 * κ ^ 2 * log n / n ≤ lam` via the sharper bias coefficient `1` and
   variance resolvent bound `(4 * lam)⁻¹ • 1`), plus the `n = 1` counterexample
   `not_unweightedKRR_bounded_exp_n_eq_one` showing the necessity of `2 ≤ n`.
2. **Regular-kernel corollary (`not_corKRR_bounded_exp_lambda_eq_delta_sq`,
   `unweightedKRR_bounded_exp_cor`, `unweightedKRR_bounded_exp_cor_of_fixedPoint`)**: refuting the
   literal typo `lam = δ_n ^ 2` (`CovariateShift.tex:3465`, missing division by `B`), and proving
   the repaired corollary with `lam = δ_n ^ 2 / B` both at the canonical `criticalThreshold` and
   at any fixed-point solution `δ_n > 0`.
-/

public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-! ### 1. Bounded-LR Expectation Theorem and `n = 1` Counterexample -/

private lemma half_le_log_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [Real.log_two_gt_d9, Real.log_le_log zero_lt_two h2n]

private lemma loewner_le_iff_forall_inner_eb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    A ≤ B ↔ ∀ v : H, ⟪A v, v⟫_ℝ ≤ ⟪B v, v⟫_ℝ := by
  rw [ContinuousLinearMap.le_def, isPositive_def']
  simp only [hB.sub hA, true_and, reApplyInnerSelf_apply, RCLike.re_to_real, sub_apply,
    inner_sub_left, sub_nonneg]

private lemma empiricalResolvent_eq_posAddSmulEquiv_bd {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ]
    {n : ℕ} (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    RKHS.empiricalResolvent H x hlam =
      posAddSmulEquiv (RKHS.empiricalCovOp H x) (RKHS.isPositive_empiricalCovOp H x) hlam := by
  ext f; rw [RKHS.empiricalResolvent_apply, posAddSmulEquiv_apply]

private lemma cfcSqrt_targetCovOp_conj_nuclearENorm_lt_top_bd {H : Type*} [NormedAddCommGroup H]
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

private lemma operatorTrace_conj_empirical_le_of_le_bd {H : Type*} [NormedAddCommGroup H]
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
    dsimp [R_hat]; rw [empiricalResolvent_eq_posAddSmulEquiv_bd x hlam]
    exact isSelfAdjoint_posAddSmulEquiv_symm _ (RKHS.isPositive_empiricalCovOp H x) hlam
  have hK_nn : 0 ≤ R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat := by
    simpa only [hR_sa.adjoint_eq, comp_zero, zero_comp] using
      conj_le_conj_of_le (nonneg_iff_isPositive.mpr (RKHS.isPositive_empiricalCovOp H x)) R_hat
  have hSKS_nn : 0 ≤ S ∘L (R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat) ∘L S := by
    simpa only [hS_adj, comp_zero, zero_comp] using conj_le_conj_of_le hK_nn S
  have hSKS_le : S ∘L (R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat) ∘L S ≤ S ∘L T ∘L S := by
    simpa only [hS_adj] using conj_le_conj_of_le hle S
  exact (operatorTrace_le_of_le hSKS_nn hSKS_le
    (cfcSqrt_targetCovOp_conj_nuclearENorm_lt_top_bd hM hT)).2

private lemma unweightedKRR_bounded_exp_core {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {B : ℝ} (hLR : IsBoundedLR P Q ρ B)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (f_star : H) {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (hn_lam : 32 * κ ^ 2 * Real.log n / n ≤ lam) :
    Integrable (fun xw ↦ l2ErrorSq Q
        (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
        (sampleMeasure P κ_w n) ∧
      ∫ xw, l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star
          ∂(sampleMeasure P κ_w n) ≤
        (519 / 256 : ℝ) * (lam * B * ‖f_star‖ ^ 2 +
          (σ ^ 2 * B / n) * ∑' j : ℕ, μ j / (μ j + lam * B) + (1 / 2 : ℝ) * (σ ^ 2 / n)) := by
  have hint := integrable_l2ErrorSq_unweightedKRR (P := P) (n := n) hM hκ hw f_star hlam
  refine ⟨hint, ?_⟩
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hLR.one_le_bound
  have hκ_pos : 0 < κ := hκ.kappa_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn
  have h10 : 10 * κ ^ 2 ≤ (n : ℝ) * lam := by
    have h1 := (div_le_iff₀ hn_pos).mp hn_lam
    nlinarith [sq_pos_of_pos hκ_pos]
  set Pn := Measure.pi fun _ : Fin n ↦ P
  set E : Set (Fin n → X) := {x | goodEventBounded H P lam x}
  have hE_meas : MeasurableSet E := measurableSet_goodEventBounded hM P lam n
  have hcov_lo : B⁻¹ • hM.targetCovOp ≤ RKHS.covOp H P :=
    targetCovOp_le_covOp_of_isBoundedLR hLR hM hκ
  have hcM_pos : (B⁻¹ • hM.targetCovOp).IsPositive :=
    nonneg_iff_isPositive.mp (smul_nonneg (inv_nonneg.mpr hB_pos.le) hM.nonneg_targetCovOp)
  set S_sum : ℝ := ∑' j : ℕ, μ j / (μ j + lam * B)
  have hS_nn : 0 ≤ S_sum := tsum_nonneg fun j ↦
    div_nonneg (hM.mercer_eigenvalues.nonneg j)
      (add_nonneg (hM.mercer_eigenvalues.nonneg j) (mul_pos hlam hB_pos).le)
  have hS1S : CFC.sqrt hM.targetCovOp ∘L (1 : H →L[ℝ] H) ∘L CFC.sqrt hM.targetCovOp =
      hM.targetCovOp := by
    rw [show (1 : H →L[ℝ] H) ∘L CFC.sqrt hM.targetCovOp = CFC.sqrt hM.targetCovOp from
      ContinuousLinearMap.ext fun _ ↦ rfl]
    exact cfcSqrt_comp_cfcSqrt hM.nonneg_targetCovOp
  have h1_nn : (0 : H →L[ℝ] H) ≤ 1 := by
    rw [nonneg_iff_isPositive, isPositive_def']
    exact ⟨IsSelfAdjoint.one _, fun v ↦ by simp [reApplyInnerSelf_apply]⟩
  let g : (Fin n → X) → ℝ := fun x ↦
    ∫ w : Fin n → ℝ, l2ErrorSq Q (unweightedKRR H x (obsResponse f_star x w) hlam) f_star
      ∂(Measure.pi fun i : Fin n ↦ κ_w (x i))
  have hg_int : Integrable g Pn := by
    have hcomp := Measure.integrable_compProd_iff (μ := Pn) (κ := noiseSampleKernel κ_w n)
      (f := fun xw : (Fin n → X) × (Fin n → ℝ) ↦
        l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
      ((measurable_l2ErrorSq_unweightedKRR hM f_star hlam).aestronglyMeasurable)
    have hint_cp : Integrable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
        l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
        (Pn ⊗ₘ noiseSampleKernel κ_w n) := by rwa [← sampleMeasure_def]
    refine (hcomp.mp hint_cp).2.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp [g]; rw [noiseSampleKernel_apply]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    exact abs_of_nonneg (l2ErrorSq_nonneg _ _ _)
  have houter : ∫ xw, l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star
      ∂(sampleMeasure P κ_w n) = ∫ x, g x ∂Pn := integral_sampleMeasure P κ_w n hint
  have hg_le (x : Fin n → X) :
      let R_hat := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
      g x ≤ lam ^ 2 * ⟪hM.targetCovOp (R_hat f_star), R_hat f_star⟫_ℝ +
        (σ ^ 2 / n) * (CFC.sqrt hM.targetCovOp ∘L (R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat) ∘L
          CFC.sqrt hM.targetCovOp).operatorTrace := by
    intro R_hat
    obtain ⟨b_vec, u, hb_eq, hu_eq, hl2_eq⟩ := unweightedKRR_bias_variance_decomp hM f_star x hlam
    dsimp [g]; simp_rw [hl2_eq]
    rw [integral_pi_norm_add_sum_smul_sq_eq hw x b_vec u, hb_eq]
    refine add_le_add le_rfl ?_
    have hsum_le : ∑ i : Fin n, (∫ t : ℝ, t ^ 2 ∂(κ_w (x i))) * ‖u i‖ ^ 2 ≤
        σ ^ 2 * ∑ i : Fin n, ‖u i‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hw.integral_sq_le (x i)) (sq_nonneg _)
    exact hsum_le.trans_eq (by rw [hu_eq]; ring)
  have hbias_good {x : Fin n → X} (hx : x ∈ E) :
      let R_hat := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
      lam ^ 2 * ⟪hM.targetCovOp (R_hat f_star), R_hat f_star⟫_ℝ ≤ lam * B * ‖f_star‖ ^ 2 := by
    intro R_hat
    set g0 : H := R_hat f_star
    set S_hat : H →L[ℝ] H := RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)
    have hShat_g : S_hat g0 = f_star := by
      have h1 := (RKHS.empiricalResolvent H x hlam).apply_symm_apply f_star
      rw [RKHS.empiricalResolvent_apply] at h1
      simpa [S_hat, g0, R_hat, add_apply, smul_apply, one_apply_eq_self] using h1
    have hquad1 : lam * (2 * ⟪S_hat g0, g0⟫_ℝ - lam * ‖g0‖ ^ 2) ≤ ‖f_star‖ ^ 2 := by
      have h0 : 0 ≤ ‖f_star - lam • g0‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, show ⟪f_star, g0⟫_ℝ = ⟪S_hat g0, g0⟫_ℝ by rw [hShat_g]] at h0
      nlinarith
    have hint_cov := hM.integrable_rankOne_kerFun_of_isKappaBoundedKernel (P := P) hκ
    have hsa_lhs : IsSelfAdjoint ((2 : ℝ)⁻¹ • (RKHS.covOp H P + lam • (1 : H →L[ℝ] H))) :=
      IsSelfAdjoint.smul (IsSelfAdjoint.all _) ((RKHS.isSelfAdjoint_covOp H hint_cov).add
        (IsSelfAdjoint.smul (IsSelfAdjoint.all lam) (IsSelfAdjoint.one _)))
    have hsa_rhs : IsSelfAdjoint S_hat :=
      (RKHS.isSelfAdjoint_empiricalCovOp H x).add
        (IsSelfAdjoint.smul (IsSelfAdjoint.all lam) (IsSelfAdjoint.one _))
    have hgood :=
      (loewner_le_iff_forall_inner_eb hsa_lhs hsa_rhs).mp ((goodEventBounded_def _ _ _ _).mp hx) g0
    simp only [smul_apply, add_apply, one_apply_eq_self, real_inner_smul_left, inner_add_left,
      real_inner_self_eq_norm_sq] at hgood
    have hcov_g : B⁻¹ * ⟪hM.targetCovOp g0, g0⟫_ℝ ≤ ⟪RKHS.covOp H P g0, g0⟫_ℝ := by
      have h := (loewner_le_iff_forall_inner_eb
        (IsSelfAdjoint.smul (IsSelfAdjoint.all _) hM.isSelfAdjoint_targetCovOp)
        (RKHS.isSelfAdjoint_covOp H hint_cov)).mp hcov_lo g0
      rwa [smul_apply, real_inner_smul_left] at h
    have hShat_inner : ⟪S_hat g0, g0⟫_ℝ = ⟪RKHS.empiricalCovOp H x g0, g0⟫_ℝ + lam * ‖g0‖ ^ 2 := by
      dsimp only [S_hat]
      rw [add_apply, smul_apply, one_apply_eq_self, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hquad4 : lam * (B⁻¹ * ⟪hM.targetCovOp g0, g0⟫_ℝ) ≤ ‖f_star‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (by linarith) hlam.le).trans hquad1
    calc lam ^ 2 * ⟪hM.targetCovOp g0, g0⟫_ℝ
        = (lam * B) * (lam * (B⁻¹ * ⟪hM.targetCovOp g0, g0⟫_ℝ)) := by field_simp [hB_pos.ne']
      _ ≤ lam * B * ‖f_star‖ ^ 2 := (mul_le_mul_of_nonneg_left hquad4 (by positivity)).trans_eq
          (by ring)
  have hvar_good {x : Fin n → X} (hx : x ∈ E) :
      let R_hat := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
      (CFC.sqrt hM.targetCovOp ∘L (R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat) ∘L
        CFC.sqrt hM.targetCovOp).operatorTrace ≤ 2 * B * S_sum := by
    intro R_hat
    set E_cov : H →L[ℝ] H := RKHS.empiricalCovOp H x
    have hE_pos : E_cov.IsPositive := RKHS.isPositive_empiricalCovOp H x
    have hR_eq : R_hat = (E_cov.posAddSmulEquiv hE_pos hlam).symm.toContinuousLinearMap := by
      dsimp [R_hat]; rw [empiricalResolvent_eq_posAddSmulEquiv_bd x hlam]
    have hR_sa : IsSelfAdjoint R_hat := by
      rw [hR_eq]; exact isSelfAdjoint_posAddSmulEquiv_symm E_cov hE_pos hlam
    have hRER_le_R : R_hat ∘L E_cov ∘L R_hat ≤ R_hat := by
      have hE_le : E_cov ≤ E_cov + lam • (1 : H →L[ℝ] H) := by
        simpa only [add_zero] using add_le_add_right (smul_nonneg hlam.le h1_nn) E_cov
      calc R_hat ∘L E_cov ∘L R_hat ≤ R_hat ∘L (E_cov + lam • (1 : H →L[ℝ] H)) ∘L R_hat := by
            simpa only [hR_sa.adjoint_eq] using conj_le_conj_of_le hE_le R_hat
        _ = R_hat := ContinuousLinearMap.ext fun v ↦ by
            change R_hat ((E_cov + lam • (1 : H →L[ℝ] H)) (R_hat v)) = R_hat v
            rw [add_apply, smul_apply, one_apply_eq_self, ← RKHS.empiricalResolvent_apply H x hlam]
            exact (RKHS.empiricalResolvent H x hlam).symm_apply_apply (R_hat v)
    let S_B : H →L[ℝ] H := B⁻¹ • hM.targetCovOp + lam • (1 : H →L[ℝ] H)
    let R_B : H →L[ℝ] H :=
      ((B⁻¹ • hM.targetCovOp).posAddSmulEquiv hcM_pos hlam).symm.toContinuousLinearMap
    have hSB_unit : IsUnit S_B := by
      have heq : (((B⁻¹ • hM.targetCovOp).posAddSmulEquiv hcM_pos hlam).toUnit : H →L[ℝ] H) =
          S_B := ContinuousLinearMap.ext fun v ↦ by
        dsimp only [S_B]; change ((B⁻¹ • hM.targetCovOp).posAddSmulEquiv hcM_pos hlam) v = _
        rw [posAddSmulEquiv_apply, add_apply, smul_apply, smul_apply, one_apply_eq_self]
      rw [← heq]; exact Units.isUnit _
    have hhalf_SB_sp : IsStrictlyPositive ((2 : ℝ)⁻¹ • S_B) := by
      rw [show (2 : ℝ)⁻¹ • S_B = ((2 : ℝ)⁻¹ * B⁻¹) • hM.targetCovOp +
          ((2 : ℝ)⁻¹ * lam) • (1 : H →L[ℝ] H) by dsimp [S_B]; rw [smul_add, smul_smul, smul_smul]]
      exact isStrictlyPositive_posAddSmulEquiv _
        (nonneg_iff_isPositive.mp (smul_nonneg (by positivity) hM.nonneg_targetCovOp))
        (by positivity)
    have hlo_SB : (2 : ℝ)⁻¹ • S_B ≤ E_cov + lam • (1 : H →L[ℝ] H) := by
      refine le_trans ?_ ((goodEventBounded_def _ _ _ _).mp hx)
      rw [← sub_nonneg, ← smul_sub]
      refine smul_nonneg (by norm_num) ?_
      dsimp only [S_B]; rw [add_sub_add_right_eq_sub, sub_nonneg]; exact hcov_lo
    have hR_le_2RB : R_hat ≤ (2 : ℝ) • R_B := by
      have hinv_le := ringInverse_le_ringInverse_of_le hhalf_SB_sp
        (isStrictlyPositive_posAddSmulEquiv E_cov hE_pos hlam) hlo_SB
      rw [ringInverse_pos_smul (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) hSB_unit,
        show ((2 : ℝ)⁻¹)⁻¹ = (2 : ℝ) by norm_num,
        show Ring.inverse (E_cov + lam • (1 : H →L[ℝ] H)) = R_hat by
          rw [hR_eq, posAddSmulEquiv_symm_eq_ringInverse],
        (posAddSmulEquiv_symm_eq_ringInverse _ hcM_pos hlam).symm] at hinv_le
      exact hinv_le
    have htr_le := operatorTrace_conj_empirical_le_of_le_bd hM x hlam
      (smul_nonneg (by norm_num) (isPositive_posAddSmulEquiv_symm _ hcM_pos hlam))
      (hRER_le_R.trans hR_le_2RB)
    rw [smul_comp, comp_smul, operatorTrace_smul,
      hM.operatorTrace_targetCovOp_resolvent (inv_pos.mpr hB_pos) hlam hcM_pos] at htr_le
    have htsum_eq : (∑' j : ℕ, μ j / (B⁻¹ * μ j + lam)) = B * S_sum := by
      simp_rw [show ∀ j : ℕ, μ j / (B⁻¹ * μ j + lam) = B * (μ j / (μ j + lam * B)) from
        fun j ↦ by field_simp [hB_pos.ne']]; exact tsum_mul_left
    linarith [htr_le, htsum_eq]
  have hglob_bias (x : Fin n → X) :
      let R_hat := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
      lam ^ 2 * ⟪hM.targetCovOp (R_hat f_star), R_hat f_star⟫_ℝ ≤ κ ^ 2 * ‖f_star‖ ^ 2 := by
    intro R_hat
    have h1 : ‖R_hat f_star‖ ≤ lam⁻¹ * ‖f_star‖ :=
      (R_hat.le_opNorm f_star).trans (mul_le_mul_of_nonneg_right
        (RKHS.opNorm_empiricalResolvent_symm_le H x hlam) (norm_nonneg _))
    have hR_f : lam ^ 2 * ‖R_hat f_star‖ ^ 2 ≤ ‖f_star‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _)).trans_eq
        (by field_simp [hlam.ne'])
    have htarget : ⟪hM.targetCovOp (R_hat f_star), R_hat f_star⟫_ℝ ≤
        κ ^ 2 * ‖R_hat f_star‖ ^ 2 := by
      rw [hM.inner_targetCovOp_self, l2ErrorSq_zero_right]
      refine (integral_mono (hM.integrable_sq_apply _)
        (integrable_const (κ ^ 2 * ‖R_hat f_star‖ ^ 2)) fun z ↦ ?_).trans_eq (by simp)
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hκ.abs_apply_le _ z) 2
    nlinarith [sq_nonneg lam, sq_nonneg κ]
  have hglob_var (x : Fin n → X) :
      let R_hat := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
      (CFC.sqrt hM.targetCovOp ∘L (R_hat ∘L RKHS.empiricalCovOp H x ∘L R_hat) ∘L
        CFC.sqrt hM.targetCovOp).operatorTrace ≤ κ ^ 2 / (4 * lam) := by
    intro R_hat
    have hinv4 := posAddSmulEquiv_symm_comp_self_comp_symm_le_inv_four_mul
      (RKHS.empiricalCovOp H x) (RKHS.isPositive_empiricalCovOp H x) hlam
    rw [← empiricalResolvent_eq_posAddSmulEquiv_bd x hlam] at hinv4
    have htr_le := operatorTrace_conj_empirical_le_of_le_bd hM x hlam
      (smul_nonneg (by positivity) h1_nn) hinv4
    rw [smul_comp, comp_smul, hS1S, operatorTrace_smul, hM.operatorTrace_targetCovOp] at htr_le
    exact (htr_le.trans (mul_le_mul_of_nonneg_left
      (hM.tsum_eigenvalues_le_sq_of_isKappaBoundedKernel hκ) (by positivity))).trans_eq (by ring)
  set C_good := lam * B * ‖f_star‖ ^ 2 + 2 * (σ ^ 2 * B / n) * S_sum
  set C_bad := κ ^ 2 * ‖f_star‖ ^ 2 + (σ ^ 2 / n) * (κ ^ 2 / (4 * lam))
  have hgood_int : ∫ x in E, g x ∂Pn ≤ C_good := by
    have hPnE_le : Pn.real E ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    calc ∫ x in E, g x ∂Pn ≤ ∫ _ in E, C_good ∂Pn :=
          setIntegral_mono_on hg_int.integrableOn integrableOn_const hE_meas fun x hx ↦
            ((hg_le x).trans (add_le_add (hbias_good hx)
              (mul_le_mul_of_nonneg_left (hvar_good hx) (by positivity)))).trans_eq
              (by dsimp [C_good]; ring)
      _ = C_good * Pn.real E := by simp [smul_eq_mul, mul_comm]
      _ ≤ C_good := (mul_le_mul_of_nonneg_left hPnE_le (by positivity)).trans_eq (mul_one _)
  have hbad_int : ∫ x in Eᶜ, g x ∂Pn ≤ C_bad * Pn.real Eᶜ := by
    calc ∫ x in Eᶜ, g x ∂Pn ≤ ∫ _ in Eᶜ, C_bad ∂Pn :=
          setIntegral_mono_on hg_int.integrableOn integrableOn_const hE_meas.compl fun x _ ↦
            (hg_le x).trans (add_le_add (hglob_bias x)
              (mul_le_mul_of_nonneg_left (hglob_var x) (by positivity)))
      _ = C_bad * Pn.real Eᶜ := by simp [smul_eq_mul, mul_comm]
  have hprod_le : (κ ^ 2 / lam) * Pn.real Eᶜ ≤ 7 / 64 := by
    have hmul := (div_le_iff₀ hn_pos).mp hn_lam
    have hkl : κ ^ 2 / lam ≤ (n : ℝ) / (32 * Real.log (n : ℝ)) := by
      rw [div_le_div_iff₀ hlam (by positivity)]; linarith
    have hexp_le : Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) ≤ 1 / (n : ℝ) ^ 2 := by
      calc Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2))
          ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by
            rw [neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]; linarith)
        _ = 1 / (n : ℝ) ^ 2 := by
            rw [Real.exp_neg, show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by
              norm_num, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
    calc (κ ^ 2 / lam) * Pn.real Eᶜ
        ≤ 28 * (κ ^ 2 / lam) ^ 2 * Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) :=
          (mul_le_mul_of_nonneg_left (measureReal_goodEventBounded_ge hM hκ hlam h10).1
            (by positivity)).trans_eq (by ring)
      _ ≤ 28 * ((n : ℝ) / (32 * Real.log (n : ℝ))) ^ 2 * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkl 2)
            (by norm_num)) hexp_le (Real.exp_nonneg _) (by positivity)
      _ = (7 / 256 : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
          field_simp [hn_pos.ne', (by linarith : 0 < Real.log (n : ℝ)).ne']; ring
      _ ≤ (7 / 256 : ℝ) / (1 / 2 : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (pow_le_pow_left₀ (by norm_num) hlog_half 2)
      _ = 7 / 64 := by norm_num
  have hbad_le : C_bad * Pn.real Eᶜ ≤
      (7 / 64 : ℝ) * lam * B * ‖f_star‖ ^ 2 + (7 / 256 : ℝ) * (σ ^ 2 / n) := by
    rw [show C_bad * Pn.real Eᶜ = lam * ((κ ^ 2 / lam) * Pn.real Eᶜ) * ‖f_star‖ ^ 2 +
        (1 / 4 : ℝ) * (σ ^ 2 / n) * ((κ ^ 2 / lam) * Pn.real Eᶜ) by
      dsimp [C_bad]; field_simp [hlam.ne', hn_pos.ne']]
    have ht1 : lam * ((κ ^ 2 / lam) * Pn.real Eᶜ) * ‖f_star‖ ^ 2 ≤
        (7 / 64 : ℝ) * lam * B * ‖f_star‖ ^ 2 := by
      have h1 : lam * ((κ ^ 2 / lam) * Pn.real Eᶜ) * ‖f_star‖ ^ 2 ≤
          ((7 / 64 : ℝ) * lam * ‖f_star‖ ^ 2) * 1 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le hlam.le)
          (sq_nonneg _)).trans_eq (by ring)
      exact h1.trans ((mul_le_mul_of_nonneg_left hLR.one_le_bound (by positivity)).trans_eq
        (by ring))
    exact add_le_add ht1 ((mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (by ring))
  rw [houter, (integral_add_compl hE_meas hg_int).symm]
  have hnn1 : 0 ≤ lam * B * ‖f_star‖ ^ 2 := by positivity
  have hnn2 : 0 ≤ (σ ^ 2 * B / n) * S_sum := by positivity
  have hnn3 : 0 ≤ σ ^ 2 / n := by positivity
  dsimp [C_good] at hgood_int; linarith

/-- Expectation bound for unweighted kernel ridge regression under a uniformly `B`-bounded
likelihood ratio: for `2 ≤ n` and
`64 * κ ^ 2 * log n / n ≤ lam`, the squared $L^2(Q)$ error is integrable and has expectation at
most `(519 / 256) * (lam * B * ‖f_star‖ ^ 2 + (σ ^ 2 * B / n) * ∑' j, μ j / (μ j + lam * B) +
σ ^ 2 / n)`. -/
theorem unweightedKRR_bounded_exp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {B : ℝ} (hLR : IsBoundedLR P Q ρ B)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (f_star : H) {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (hn_lam : 64 * κ ^ 2 * Real.log n / n ≤ lam) :
    Integrable (fun xw ↦ l2ErrorSq Q
        (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
        (sampleMeasure P κ_w n) ∧
      ∫ xw, l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star
          ∂(sampleMeasure P κ_w n) ≤
        (519 / 256 : ℝ) * (lam * B * ‖f_star‖ ^ 2 +
          (σ ^ 2 * B / n) * ∑' j : ℕ, μ j / (μ j + lam * B) + σ ^ 2 / n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hn_lam32 : 32 * κ ^ 2 * Real.log n / n ≤ lam :=
    le_trans (div_le_div_of_nonneg_right (by
      have hnn : 0 ≤ κ ^ 2 * Real.log (n : ℝ) := by positivity
      linarith) hn_pos.le) hn_lam
  obtain ⟨hint, hle⟩ := unweightedKRR_bounded_exp_core hLR hM hκ hw f_star hn hlam hn_lam32
  refine ⟨hint, hle.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  have hsnn : 0 ≤ σ ^ 2 / (n : ℝ) := by positivity
  linarith

/-- Constant `c₁ = 32, c₂ = 519 / 256` variant of `unweightedKRR_bounded_exp` for `3 ≤ n`. -/
theorem unweightedKRR_bounded_exp_of_three_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {B : ℝ} (hLR : IsBoundedLR P Q ρ B)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (f_star : H) {n : ℕ} (hn : 3 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (hn_lam : 32 * κ ^ 2 * Real.log n / n ≤ lam) :
    Integrable (fun xw ↦ l2ErrorSq Q
        (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
        (sampleMeasure P κ_w n) ∧
      ∫ xw, l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star
          ∂(sampleMeasure P κ_w n) ≤
        (519 / 256 : ℝ) * (lam * B * ‖f_star‖ ^ 2 +
          (σ ^ 2 * B / n) * ∑' j : ℕ, μ j / (μ j + lam * B) + σ ^ 2 / n) := by
  obtain ⟨hint, hle⟩ :=
    unweightedKRR_bounded_exp_core hLR hM hκ hw f_star (by omega) hlam hn_lam
  refine ⟨hint, hle.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  have hsnn : 0 ≤ σ ^ 2 / (n : ℝ) := by positivity
  linarith

/-- Constant `c₁ = 32, c₂ = 135 / 64` variant of `unweightedKRR_bounded_exp` valid for all
`2 ≤ n`. -/
theorem unweightedKRR_bounded_exp_thirtytwo {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {B : ℝ} (hLR : IsBoundedLR P Q ρ B)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (f_star : H) {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (hn_lam : 32 * κ ^ 2 * Real.log n / n ≤ lam) :
    Integrable (fun xw ↦ l2ErrorSq Q
        (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
        (sampleMeasure P κ_w n) ∧
      ∫ xw, l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star
          ∂(sampleMeasure P κ_w n) ≤
        (135 / 64 : ℝ) * (lam * B * ‖f_star‖ ^ 2 +
          (σ ^ 2 * B / n) * ∑' j : ℕ, μ j / (μ j + lam * B) + σ ^ 2 / n) := by
  obtain ⟨hint, hle⟩ := unweightedKRR_bounded_exp_core hLR hM hκ hw f_star hn hlam hn_lam
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hLR.one_le_bound
  have hS_nn : 0 ≤ ∑' j : ℕ, μ j / (μ j + lam * B) := tsum_nonneg fun j ↦
    div_nonneg (hM.mercer_eigenvalues.nonneg j)
      (add_nonneg (hM.mercer_eigenvalues.nonneg j) (mul_pos hlam hB_pos).le)
  refine ⟨hint, hle.trans ?_⟩
  have hnn_sum : 0 ≤ lam * B * ‖f_star‖ ^ 2 + (σ ^ 2 * B / n) * ∑' j, μ j / (μ j + lam * B) +
      σ ^ 2 / n := by positivity
  have hnn_half : (1 / 2 : ℝ) * (σ ^ 2 / n) ≤ σ ^ 2 / n := by
    have hsnn : 0 ≤ σ ^ 2 / (n : ℝ) := by positivity
    linarith
  calc (519 / 256 : ℝ) * (lam * B * ‖f_star‖ ^ 2 +
          (σ ^ 2 * B / n) * ∑' j : ℕ, μ j / (μ j + lam * B) + (1 / 2 : ℝ) * (σ ^ 2 / n))
      ≤ (519 / 256 : ℝ) * (lam * B * ‖f_star‖ ^ 2 +
          (σ ^ 2 * B / n) * ∑' j : ℕ, μ j / (μ j + lam * B) + σ ^ 2 / n) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    _ ≤ (135 / 64 : ℝ) * (lam * B * ‖f_star‖ ^ 2 +
          (σ ^ 2 * B / n) * ∑' j : ℕ, μ j / (μ j + lam * B) + σ ^ 2 / n) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnn_sum

private def nOneTargetWeight (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ (m + 1)

private def nOneEigenval (j : ℕ) : ℝ := if j = 0 then 1 / 2 else 0

private def nOneEigenfun (j m : ℕ) : ℝ :=
  if m = j then Real.sqrt (2 ^ (j + 1)) else 0

/-- Counterexample showing `n = 1` violates Theorem 6 (`CovariateShift.tex:3428-3444`): because
`Real.log 1 = 0`, any `lam > 0` satisfies `c₁ * κ ^ 2 * Real.log 1 / 1 ≤ lam`, yet for a
rank-one Mercer RKHS on `(ℕ, (1/2)^(m+1))` with `P = Q`, `κ = σ = 1`, and large `‖f_star‖`,
taking `lam = 1 / (c₂ * ‖f_star‖ ^ 2)` violates the bound for every `c₁` and every `c₂ > 0`. -/
theorem not_unweightedKRR_bounded_exp_n_eq_one (c₁ c₂ : ℝ) (hc₂ : 0 < c₂) :
    ∃ (X : Type) (_ : MeasurableSpace X) (P Q : Measure X)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (ρ : X → ℝ) (B : ℝ) (μ : ℕ → ℝ) (φ : ℕ → X → ℝ)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H X ℝ) (_ : MercerRKHS H Q μ φ) (κ : ℝ) (κ_w : Kernel X ℝ)
      (_ : IsMarkovKernel κ_w) (σ : ℝ) (f_star : H) (lam : ℝ) (hlam : 0 < lam),
      IsBoundedLR P Q ρ B ∧
      IsKappaBoundedKernel H κ ∧
      IsSubgaussianNoiseKernel κ_w σ ∧
      c₁ * κ ^ 2 * Real.log (1 : ℕ) / (1 : ℕ) ≤ lam ∧
      Integrable (fun xw ↦ l2ErrorSq Q
        (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
        (sampleMeasure P κ_w 1) ∧
      c₂ * (lam * B * ‖f_star‖ ^ 2 +
          (σ ^ 2 * B / (1 : ℕ)) * ∑' j : ℕ, μ j / (μ j + lam * B) + σ ^ 2 / (1 : ℕ)) <
        ∫ xw, l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star
          ∂(sampleMeasure P κ_w 1) := by
  let Q : Measure ℕ := Measure.count.withDensity (fun m ↦ ENNReal.ofReal (nOneTargetWeight m))
  have hQ_nn (m : ℕ) : 0 ≤ nOneTargetWeight m := by dsimp [nOneTargetWeight]; positivity
  have hQ_hasSum : HasSum nOneTargetWeight 1 := by
    have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ((hgeom.mul_left (1 / 2 : ℝ)).congr_fun fun m ↦ ?_).trans_eq (by norm_num)
    dsimp [nOneTargetWeight]; ring
  have hprobQ : IsProbabilityMeasure Q := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      ← ENNReal.ofReal_tsum_of_nonneg hQ_nn hQ_hasSum.summable, hQ_hasSum.tsum_eq,
      ENNReal.ofReal_one]⟩
  let _ : IsProbabilityMeasure Q := hprobQ
  have hLR : IsBoundedLR Q Q (fun _ ↦ 1) 1 :=
    ⟨⟨measurable_const, fun _ ↦ zero_le_one, by simp⟩, le_rfl, fun _ ↦ le_rfl⟩
  have hμ : RKHS.IsMercerEigenvalueSeq nOneEigenval := by
    rw [RKHS.isMercerEigenvalueSeq_def]
    refine ⟨fun k ↦ by dsimp [nOneEigenval]; split_ifs <;> norm_num,
      fun a b hab ↦ by
        dsimp [nOneEigenval]
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp_all,
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        simp [nOneEigenval, Finset.notMem_singleton.mp hk]⟩
  have hQ_singleton (j : ℕ) : Q.real {j} = (1 / 2 : ℝ) ^ (j + 1) := by
    rw [measureReal_def, withDensity_apply _ (measurableSet_singleton j), lintegral_singleton]
    simp only [Measure.count_singleton, mul_one, nOneTargetWeight]
    exact ENNReal.toReal_ofReal (by positivity)
  have hφ_ind (j : ℕ) : (fun m : ℕ ↦ (nOneEigenfun j m) ^ 2) =
      ({j} : Set ℕ).indicator (fun _ ↦ (2 : ℝ) ^ (j + 1)) := by
    ext m; by_cases hmj : m = j
    · subst hmj; simp [nOneEigenfun, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ (m + 1))]
    · simp [nOneEigenfun, hmj]
  have hφ_sq_int (j : ℕ) : Integrable (fun m ↦ (nOneEigenfun j m) ^ 2) Q := by
    rw [hφ_ind j]
    exact (integrable_indicator_iff (measurableSet_singleton j)).mpr integrableOn_const
  have hφ_ortho (j k : ℕ) :
      ∫ m, nOneEigenfun j m * nOneEigenfun k m ∂Q = if j = k then 1 else 0 := by
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have heq_sq : (fun m : ℕ ↦ nOneEigenfun j m * nOneEigenfun j m) =
          ({j} : Set ℕ).indicator (fun _ ↦ (2 : ℝ) ^ (j + 1)) := by
        simpa only [sq] using hφ_ind j
      rw [heq_sq, integral_indicator (measurableSet_singleton j), setIntegral_const,
        smul_eq_mul, hQ_singleton j, ← mul_pow]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
      have hzero : (fun m : ℕ ↦ nOneEigenfun j m * nOneEigenfun k m) = 0 := by
        ext m; by_cases hmj : m = j
        · subst hmj; simp [nOneEigenfun, hjk]
        · simp [nOneEigenfun, hmj]
      simp [hzero]
  have hpt_sum (m : ℕ) : Summable (fun j : ℕ ↦ nOneEigenval j * (nOneEigenfun j m) ^ 2) :=
    summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
      simp [nOneEigenval, Finset.notMem_singleton.mp hj]
  let S : MercerSystem Q nOneEigenval nOneEigenfun :=
    ⟨hμ, fun _ ↦ measurable_of_countable _, hφ_sq_int, hφ_ortho, hpt_sum⟩
  let H := MercerSpace S
  let hM : MercerRKHS H Q nOneEigenval nOneEigenfun := mercerRKHSMercerSpace S
  have hκ : IsKappaBoundedKernel H 1 := by
    refine ⟨zero_lt_one, fun m ↦ ?_⟩
    rw [hM.kernel_apply_one_eq_tsum m m,
      tsum_eq_single 0 (fun j hj ↦ by simp [nOneEigenval, hj])]
    by_cases hm0 : m = 0
    · subst hm0; simp only [nOneEigenval, nOneEigenfun, ↓reduceIte, zero_add, pow_one, one_pow]
      rw [show (1 / 2 : ℝ) * Real.sqrt 2 * Real.sqrt 2 =
          (1 / 2 : ℝ) * (Real.sqrt 2 * Real.sqrt 2) by ring, Real.mul_self_sqrt zero_le_two]
      norm_num
    · simp [nOneEigenval, nOneEigenfun, hm0]
  let κ_w : Kernel ℕ ℝ := Kernel.const ℕ (gaussianReal 0 1)
  have hw : IsSubgaussianNoiseKernel κ_w 1 := by
    simpa using isSubgaussianNoiseKernel_const_gaussianReal zero_le_one
  let R : ℝ := Real.sqrt (16 * (1 + 2 * c₂) + 16)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 16 * (1 + 2 * c₂) + 16 := Real.sq_sqrt (by positivity)
  have hθ_ell : RKHS.InMercerEllipsoid nOneEigenval (Real.sqrt 2 * R)
      (fun j ↦ if j = 0 then R else 0) := by
    refine RKHS.InMercerEllipsoid.of_support_lt 1 (by positivity)
      (fun k hk ↦ by simp [show k ≠ 0 by omega])
      (fun k hk hk0 ↦ by rcases Nat.lt_one_iff.mp hk with rfl; simp [nOneEigenval] at hk0) ?_
    simp only [Finset.sum_range_one, ↓reduceIte, nOneEigenval, one_div, div_inv_eq_mul]
    rw [mul_pow, Real.sq_sqrt zero_le_two]; linarith
  let f_star : H := S.mkFn (fun j ↦ if j = 0 then R else 0) hθ_ell
  have hf_norm : ‖f_star‖ ^ 2 = 2 * R ^ 2 := by
    rw [S.norm_mkFn_sq, RKHS.mercerNormSqSeq_def, tsum_eq_single 0 (fun j hj ↦ by simp [hj])]
    simp [nOneEigenval]; ring
  let lam : ℝ := 1 / (c₂ * (2 * R ^ 2))
  have hlam : 0 < lam := by positivity
  have hint := integrable_l2ErrorSq_unweightedKRR (P := Q) hM hκ hw f_star (n := 1) hlam
  refine ⟨ℕ, inferInstance, Q, Q, hprobQ, hprobQ, fun _ ↦ 1, 1, nOneEigenval, nOneEigenfun,
    H, inferInstance, inferInstance, inferInstance, inferInstance, hM, 1, κ_w, inferInstance, 1,
    f_star, lam, hlam, hLR, hκ, hw, by simp [hlam.le], hint, ?_⟩
  have htsum_le : (∑' j : ℕ, nOneEigenval j / (nOneEigenval j + lam * 1)) ≤ 1 := by
    rw [tsum_eq_single 0 (fun j hj ↦ by simp [nOneEigenval, hj])]
    exact div_le_one_of_le₀ (by dsimp [nOneEigenval]; linarith)
      (by dsimp [nOneEigenval]; positivity)
  have hrhs_le : c₂ * (lam * 1 * ‖f_star‖ ^ 2 +
      ((1 : ℝ) ^ 2 * 1 / (1 : ℕ)) * (∑' j : ℕ, nOneEigenval j / (nOneEigenval j + lam * 1)) +
      (1 : ℝ) ^ 2 / (1 : ℕ)) ≤ 1 + 2 * c₂ := by
    rw [hf_norm, show lam * 1 * (2 * R ^ 2) = 1 / c₂ by dsimp [lam]; field_simp [hc₂.ne']]
    have hmul := mul_le_mul_of_nonneg_left (show 1 / c₂ +
      ((1 : ℝ) ^ 2 * 1 / (1 : ℕ)) * (∑' j : ℕ, nOneEigenval j / (nOneEigenval j + lam * 1)) +
      (1 : ℝ) ^ 2 / (1 : ℕ) ≤ 1 / c₂ + 2 by
        have htsum' : (∑' j : ℕ, nOneEigenval j / (nOneEigenval j + lam)) ≤ 1 := by
          simpa only [mul_one] using htsum_le
        simp only [Nat.cast_one, one_pow, mul_one, div_one]; linarith) hc₂.le
    refine hmul.trans_eq (by field_simp [hc₂.ne'])
  let μs := sampleMeasure Q κ_w 1
  let A : Set ((Fin 1 → ℕ) × (Fin 1 → ℝ)) := {xw | xw.1 0 = 1}
  have hA_meas : MeasurableSet A :=
    (measurableSet_singleton 1).preimage ((measurable_pi_apply 0).comp measurable_fst)
  have hA_prob : μs.real A = 1 / 4 := by
    have hmap : μs A = Q {1} := by
      rw [show μs A = μs (Prod.fst ⁻¹' ((fun x : Fin 1 → ℕ ↦ x 0) ⁻¹' {1})) from rfl,
        ← Measure.fst_apply ((measurableSet_singleton 1).preimage (measurable_pi_apply 0)),
        sampleMeasure_fst]
      exact (measurePreserving_eval (fun _ : Fin 1 ↦ Q) 0).measure_preimage
        (measurableSet_singleton (1 : ℕ)).nullMeasurableSet
    rw [measureReal_def, hmap, ← measureReal_def, hQ_singleton 1]; norm_num
  have hA_val : ∀ xw ∈ A,
      l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star = R ^ 2 := by
    intro xw hx0
    have hker0 : RKHS.kerFun H (xw.1 0) 1 = 0 := by
      apply hM.basis.repr.injective; ext ⟨j, hj⟩
      have hj0 : j = 0 := by
        by_contra hne; dsimp [nOneEigenval] at hj; simp [hne] at hj
      subst hj0
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, hM.basis.repr_apply_apply,
        real_inner_comm (RKHS.kerFun H (xw.1 0) 1) _, RKHS.kerFun_inner, RCLike.inner_apply,
        conj_trivial, mul_one, hM.basis_eval, show xw.1 0 = 1 from hx0]
      simp [nOneEigenfun]
    have hker_eval (c : ℝ) : RKHS.kerFun H (xw.1 0) c = 0 := by
      rw [show c = c • (1 : ℝ) by simp, map_smul, hker0, smul_zero]
    have hkrr0 : unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam = 0 := by
      rw [unweightedKRR_eq_krrEstimator]
      symm; refine RKHS.eq_krrEstimator_of_normal_eq H _ _ hlam ?_
      rw [RKHS.empiricalCovOp_apply, RKHS.empiricalRHS_def]
      simp [hker_eval]
    rw [hkrr0, l2ErrorSq_comm, show l2ErrorSq Q f_star (0 : H) = l2ErrorSq Q f_star 0 from by
        simp [l2ErrorSq_def], hM.l2ErrorSq_zero_eq_l2NormSqSeq, RKHS.l2NormSqSeq_def,
      S.mercerCoord_mkFn, tsum_eq_single 0 (fun j hj ↦ by simp [hj])]
    simp
  have hint_A : R ^ 2 / 4 ≤ ∫ xw, l2ErrorSq Q
      (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star ∂μs := by
    calc R ^ 2 / 4 = R ^ 2 * μs.real A := by rw [hA_prob]; ring
      _ = ∫ _ in A, R ^ 2 ∂μs := by simp [smul_eq_mul, mul_comm]
      _ = ∫ xw in A, l2ErrorSq Q
            (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star ∂μs :=
          setIntegral_congr_fun hA_meas fun xw hxw ↦ (hA_val xw hxw).symm
      _ ≤ ∫ xw, l2ErrorSq Q
            (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star ∂μs :=
          setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ l2ErrorSq_nonneg Q _ _)
  linarith

/-! ### 2. Regular-Kernel Corollary and Typo Counterexample -/

/-- Counterexample refuting the literal typo `lam = δ_n ^ 2` in Corollary 3
(`CovariateShift.tex:3452-3467`, line 3465, missing division by `B`): for EVERY `C > 0, c > 0`,
taking the rank-one Mercer RKHS with `μ 0 = 1`, `μ_{≥1} = 0` (`IsRegularEigenvalues μ 1`),
`κ = σ = 1`, `f_star = φ_0` (`‖f_star‖ = 1`), `δ_n ^ 2 = ε < 1` (`criticalDim μ δ_n = 2`), and
`B = n * ε / (2 * c * log n)` large enough (`2 / B ≤ ε`, `1 ≤ B`), setting `lam = δ_n ^ 2`
forces expected $L^2(Q)$ error at least `1 / 8` while `C * sInf ... ≤ 1 / 16`. -/
theorem not_corKRR_bounded_exp_lambda_eq_delta_sq (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ (X : Type) (_ : MeasurableSpace X) (P Q : Measure X)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (ρ : X → ℝ) (B : ℝ) (μ : ℕ → ℝ) (φ : ℕ → X → ℝ)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H X ℝ) (_ : MercerRKHS H Q μ φ) (κ : ℝ) (κ_w : Kernel X ℝ)
      (_ : IsMarkovKernel κ_w) (σ : ℝ) (f_star : H) (n : ℕ) (δ_n lam : ℝ) (hlam : 0 < lam),
      1 ≤ B ∧
      2 ≤ n ∧
      IsBoundedLR P Q ρ B ∧
      RKHS.IsRegularEigenvalues μ 1 ∧
      IsKappaBoundedKernel H κ ∧
      IsSubgaussianNoiseKernel κ_w σ ∧
      κ ^ 2 ≤ σ ^ 2 ∧
      ‖f_star‖ = 1 ∧
      0 < δ_n ∧
      δ_n ^ 2 = c * σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) * Real.log n / n ∧
      lam = δ_n ^ 2 ∧
      Integrable (fun xw ↦ l2ErrorSq Q
        (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
        (sampleMeasure P κ_w n) ∧
      C * sInf ((fun δ : ℝ ↦
          δ ^ 2 + σ ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) * Real.log n / n) '' Set.Ioi 0) <
        ∫ xw, l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star
          ∂(sampleMeasure P κ_w n) := by
  let μ : ℕ → ℝ := fun k ↦ if k < 1 then (1 : ℝ) else 0
  have hreg : RKHS.IsRegularEigenvalues μ 1 := RKHS.isRegularEigenvalues_finRank_one zero_lt_one
  have hμ : RKHS.IsMercerEigenvalueSeq μ := hreg.isMercer
  let S := lowerBoundMercerSystem hμ
  let H := MercerSpace S
  let hM : MercerRKHS H lowerBoundTarget μ lowerBoundEigenfun := mercerRKHSMercerSpace S
  have hκ : IsKappaBoundedKernel H 1 := by
    refine ⟨zero_lt_one, fun x ↦ ?_⟩
    rw [hM.kernel_apply_one_eq_tsum x x,
      tsum_eq_single 0 (fun j hj ↦ by simp [μ, hj])]
    simp only [μ, zero_lt_one, ↓reduceIte, one_mul, one_pow]
    have hbd : |lowerBoundEigenfun 0 x| ≤ 1 :=
      (isEigenfunBounded_iff lowerBoundEigenfun).mp isEigenfunBounded_lowerBoundEigenfun 0 x
    rw [← sq, ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hbd 2).trans_eq (one_pow 2)
  let j₀ : {j : ℕ // 0 < μ j} := ⟨0, by simp [μ]⟩
  let f_star : H := hM.basis j₀
  have hf_norm : ‖f_star‖ = 1 := hM.basis.orthonormal.1 j₀
  let ε : ℝ := min (1 / 2) (1 / (16 * C * (1 + 1 / c)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_rhs : C * (1 + 1 / c) * ε ≤ 1 / 16 := by
    have hle : ε ≤ 1 / (16 * C * (1 + 1 / c)) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp [hC.ne', hc.ne'])
  let M_req : ℝ := max 1 (2 / ε)
  have hM_req_pos : 0 < M_req := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let m_nat : ℕ := Nat.ceil (4 * c * M_req / ε) + 2
  let n : ℕ := m_nat ^ 2
  have hn_ge2 : 2 ≤ n := by
    have hm2 : 2 ≤ m_nat := by omega
    have : 4 ≤ m_nat ^ 2 := by nlinarith
    dsimp [n]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_real : 4 * c * M_req / ε ≤ (m_nat : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 * c * M_req / ε) ≤ m_nat))
  have hlog_le : Real.log (n : ℝ) ≤ 2 * (m_nat : ℝ) := by
    have hm_pos : (0 : ℝ) < (m_nat : ℝ) := by exact_mod_cast (by omega : 0 < m_nat)
    rw [show (n : ℝ) = (m_nat : ℝ) ^ 2 by exact_mod_cast rfl, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos hm_pos]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [half_le_log_of_two_le hn_ge2]
  let B : ℝ := (n : ℝ) * ε / (2 * c * Real.log (n : ℝ))
  have hB_ge_M : M_req ≤ B := by
    have hn_eq : (n : ℝ) = (m_nat : ℝ) ^ 2 := by exact_mod_cast rfl
    refine (le_div_iff₀ (by positivity)).mpr ?_
    calc M_req * (2 * c * Real.log (n : ℝ))
        ≤ M_req * (2 * c * (2 * (m_nat : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by positivity))
            hM_req_pos.le
      _ = (4 * c * M_req / ε) * ((m_nat : ℝ) * ε) := by field_simp [hε_pos.ne']; ring
      _ ≤ (m_nat : ℝ) * ((m_nat : ℝ) * ε) :=
          mul_le_mul_of_nonneg_right hm_real (by positivity)
      _ = (n : ℝ) * ε := by rw [hn_eq]; ring
  have hB_ge1 : 1 ≤ B := (le_max_left _ _).trans hB_ge_M
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  have hB_inv : 1 / B ≤ ε / 2 := by
    have hmul := (div_le_iff₀ hε_pos).mp ((le_max_right _ _).trans hB_ge_M)
    rw [div_le_div_iff₀ hB_pos zero_lt_two]; linarith
  have hprobP : IsProbabilityMeasure (lowerBoundSource B) :=
    isProbabilityMeasure_lowerBoundSource hB_ge1
  let _ : IsProbabilityMeasure (lowerBoundSource B) := hprobP
  have hLR : IsBoundedLR (lowerBoundSource B) lowerBoundTarget (lowerBoundLR B) B :=
    isBoundedLR_lowerBound hB_ge1
  let κ_w : Kernel (ℕ → ℝ) ℝ := Kernel.const (ℕ → ℝ) (gaussianReal 0 1)
  have hw : IsSubgaussianNoiseKernel κ_w 1 := by
    simpa using isSubgaussianNoiseKernel_const_gaussianReal zero_le_one
  let δ_n : ℝ := Real.sqrt ε
  have hδ_pos : 0 < δ_n := Real.sqrt_pos.mpr hε_pos
  have hδ_sq : δ_n ^ 2 = ε := Real.sq_sqrt hε_pos.le
  have hcd : RKHS.criticalDim μ δ_n = 2 := by
    classical
    have hex : ∃ k : ℕ, μ k ≤ δ_n ^ 2 := ⟨1, by simp [μ, hδ_sq, hε_pos.le]⟩
    rw [RKHS.criticalDim_eq_find_add_one hex]
    have hfind : Nat.find hex = 1 := by
      refine le_antisymm (Nat.find_min' hex (by simp [μ, hδ_sq, hε_pos.le])) ?_
      by_contra hlt
      have hspec := Nat.find_spec hex
      rw [show Nat.find hex = 0 by omega] at hspec
      simp only [μ, zero_lt_one, ↓reduceIte, hδ_sq] at hspec; linarith
    omega
  have hfixed : δ_n ^ 2 = c * (1 : ℝ) ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) *
      Real.log n / n := by
    rw [hδ_sq, hcd]; push_cast; dsimp [B]; field_simp [hc.ne', hlog_pos.ne', hn_pos.ne']
  have hlam : 0 < ε := hε_pos
  have hint :=
    integrable_l2ErrorSq_unweightedKRR (P := lowerBoundSource B) hM hκ hw f_star (n := n) hlam
  refine ⟨ℕ → ℝ, inferInstance, lowerBoundSource B, lowerBoundTarget, hprobP, inferInstance,
    lowerBoundLR B, B, μ, lowerBoundEigenfun, H, inferInstance, inferInstance, inferInstance,
    inferInstance, hM, 1, κ_w, inferInstance, 1, f_star, n, δ_n, ε, hlam,
    hB_ge1, hn_ge2, hLR, hreg, hκ, hw, le_rfl, hf_norm, hδ_pos, hfixed, hδ_sq.symm, hint, ?_⟩
  have hlhs_le : C * sInf ((fun δ : ℝ ↦
      δ ^ 2 + (1 : ℝ) ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) * Real.log n / n) '' Set.Ioi 0) ≤
      1 / 16 := by
    have hbdd : BddBelow ((fun δ : ℝ ↦
        δ ^ 2 + (1 : ℝ) ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) * Real.log n / n) '' Set.Ioi 0) :=
      ⟨0, by rintro _ ⟨δ, _, rfl⟩; positivity⟩
    have hsInf_le : sInf ((fun δ : ℝ ↦
        δ ^ 2 + (1 : ℝ) ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) * Real.log n / n) '' Set.Ioi 0) ≤
        (1 + 1 / c) * ε :=
      (csInf_le hbdd ⟨δ_n, hδ_pos, rfl⟩).trans_eq (by
        dsimp only; rw [hδ_sq, hcd]; push_cast; dsimp [B]
        field_simp [hc.ne', hlog_pos.ne', hn_pos.ne'])
    exact (mul_le_mul_of_nonneg_left hsInf_le hC.le).trans (by linarith [hε_rhs])
  have hker_eq (z : ℕ → ℝ) : RKHS.kerFun H z 1 = (f_star z) • f_star := by
    apply hM.basis.repr.injective; ext ⟨j, hj⟩
    have hj0 : j = 0 := by by_contra hne; dsimp [μ] at hj; simp [hne] at hj
    subst hj0
    have hsub : (⟨0, hj⟩ : {j : ℕ // 0 < μ j}) = j₀ := rfl
    rw [hsub, hM.basis.repr_apply_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      hM.basis.repr_apply_apply, real_inner_comm (RKHS.kerFun H z 1) (hM.basis j₀),
      RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one,
      real_inner_self_eq_norm_sq, hf_norm, one_pow, mul_one]
  have htarget_f : ⟪hM.targetCovOp f_star, f_star⟫_ℝ = 1 := by
    rw [hM.targetCovOp_basis, show μ j₀.1 = 1 by simp [μ, j₀], one_smul,
      real_inner_self_eq_norm_sq, hf_norm, one_pow]
  have hf_l2_Q : l2ErrorSq lowerBoundTarget f_star 0 = 1 := by
    rwa [← hM.inner_targetCovOp_self]
  let a_emp : (Fin n → (ℕ → ℝ)) → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (f_star (x i)) ^ 2
  have ha_nn (x : Fin n → (ℕ → ℝ)) : 0 ≤ a_emp x :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have ha_meas : Measurable a_emp :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hM.measurable_apply f_star).comp (measurable_pi_apply i)).pow_const 2).const_mul _
  have hres_f (x : Fin n → (ℕ → ℝ)) :
      (RKHS.empiricalResolvent H x hlam).symm f_star = (a_emp x + ε)⁻¹ • f_star := by
    have hpos : 0 < a_emp x + ε := by linarith [ha_nn x]
    have happly : (RKHS.empiricalResolvent H x hlam) f_star = (a_emp x + ε) • f_star := by
      rw [RKHS.empiricalResolvent_apply, RKHS.empiricalCovOp_apply]
      have hsum : ∑ i : Fin n, RKHS.kerFun H (x i) (f_star (x i)) =
          (∑ i : Fin n, (f_star (x i)) ^ 2) • f_star := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => rw [show f_star (x i) = (f_star (x i)) • (1 : ℝ) by simp]
        rw [(RKHS.kerFun H (x i)).map_smul _ 1, hker_eq (x i), smul_smul, sq]
      rw [hsum, smul_smul, ← add_smul]
    have h1 := congrArg (RKHS.empiricalResolvent H x hlam).symm happly
    rw [(RKHS.empiricalResolvent H x hlam).symm_apply_apply, map_smul] at h1
    have h2 := congrArg (fun v : H ↦ (a_emp x + ε)⁻¹ • v) h1.symm
    rwa [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at h2
  set Pn := Measure.pi fun _ : Fin n ↦ lowerBoundSource B
  have h1_int : Integrable (fun z : ℕ → ℝ ↦ (f_star z) ^ 2) (lowerBoundSource B) :=
    (l2ErrorSq_lowerBoundSource_eq hM hB_ge1 f_star 0).2.congr
      (Eventually.of_forall fun z ↦ by simp)
  have hcoord (i : Fin n) : Integrable (fun x : Fin n → (ℕ → ℝ) ↦ (f_star (x i)) ^ 2) Pn :=
    Integrable.of_bound
      (((hM.measurable_apply f_star).comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable
      1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have habs : |f_star (x i)| ≤ 1 := by
          simpa only [hf_norm, one_mul] using hκ.abs_apply_le f_star (x i)
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2))
  have hPn_int : Integrable a_emp Pn :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hcoord i).const_mul _
  have hPn_exp : ∫ x, a_emp x ∂Pn = 1 / B := by
    have hcoord_val (i : Fin n) : ∫ x, (f_star (x i)) ^ 2 ∂Pn = 1 / B := by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ lowerBoundSource B) i
      have hmap : ∫ x, (f_star (x i)) ^ 2 ∂Pn = ∫ z, (f_star z) ^ 2 ∂(lowerBoundSource B) := by
        have h1' := h1_int; conv_rhs => rw [← hmp.map_eq]
        rw [← hmp.map_eq] at h1'
        exact (integral_map hmp.measurable.aemeasurable h1'.aestronglyMeasurable).symm
      rw [hmap]
      have hl2 := (l2ErrorSq_lowerBoundSource_eq hM hB_ge1 f_star 0).1
      have hcoe0 : (⇑(0 : H) : (ℕ → ℝ) → ℝ) = 0 := by ext z; simp
      rw [hcoe0, l2ErrorSq_zero_right, hf_l2_Q, mul_one] at hl2
      exact hl2
    dsimp only [a_emp]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hcoord i]
    simp_rw [hcoord_val]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  let G : Set (Fin n → (ℕ → ℝ)) := {x | a_emp x ≤ ε}
  have hG_meas : MeasurableSet G := measurableSet_le ha_meas measurable_const
  have hG_prob : (1 / 2 : ℝ) ≤ Pn.real G := by
    have hmarkov : ε * Pn.real Gᶜ ≤ 1 / B := by
      calc ε * Pn.real Gᶜ
          = ∫ _ in Gᶜ, ε ∂Pn := by simp [smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Gᶜ, a_emp x ∂Pn :=
            setIntegral_mono_on integrableOn_const hPn_int.integrableOn hG_meas.compl
              fun x hx ↦ le_of_lt (not_le.mp hx)
        _ ≤ ∫ x, a_emp x ∂Pn := setIntegral_le_integral hPn_int (Eventually.of_forall ha_nn)
        _ = 1 / B := hPn_exp
    have hadd : Pn.real G + Pn.real Gᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hG_meas.compl, Set.union_compl_self,
        probReal_univ]
    nlinarith [hB_inv]
  let g : (Fin n → (ℕ → ℝ)) → ℝ := fun x ↦
    ∫ w : Fin n → ℝ, l2ErrorSq lowerBoundTarget
      (unweightedKRR H x (obsResponse f_star x w) hlam) f_star
      ∂(Measure.pi fun i : Fin n ↦ κ_w (x i))
  have hg_int : Integrable g Pn := by
    have hcomp := Measure.integrable_compProd_iff (μ := Pn) (κ := noiseSampleKernel κ_w n)
      (f := fun xw : (Fin n → (ℕ → ℝ)) × (Fin n → ℝ) ↦
        l2ErrorSq lowerBoundTarget
          (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
      ((measurable_l2ErrorSq_unweightedKRR hM f_star hlam).aestronglyMeasurable)
    have hint_cp : Integrable (fun xw : (Fin n → (ℕ → ℝ)) × (Fin n → ℝ) ↦
        l2ErrorSq lowerBoundTarget (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam)
          f_star) (Pn ⊗ₘ noiseSampleKernel κ_w n) := by rwa [← sampleMeasure_def]
    refine (hcomp.mp hint_cp).2.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp [g]; rw [noiseSampleKernel_apply]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    exact abs_of_nonneg (l2ErrorSq_nonneg _ _ _)
  have hg_on_G : ∀ x ∈ G, (1 / 4 : ℝ) ≤ g x := fun x hx ↦ by
    obtain ⟨b_vec, u, hb_eq, _, hl2_eq⟩ := unweightedKRR_bias_variance_decomp hM f_star x hlam
    dsimp [g]; simp_rw [hl2_eq]
    rw [integral_pi_norm_add_sum_smul_sq_eq hw x b_vec u, hb_eq]
    have hvar_nn : 0 ≤ ∑ i : Fin n, (∫ t : ℝ, t ^ 2 ∂(κ_w (x i))) * ‖u i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
    have hbias_eq : ε ^ 2 *
        ⟪hM.targetCovOp ((RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap f_star),
          (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap f_star⟫_ℝ =
        (ε / (a_emp x + ε)) ^ 2 := by
      change ε ^ 2 * ⟪hM.targetCovOp ((RKHS.empiricalResolvent H x hlam).symm f_star),
        (RKHS.empiricalResolvent H x hlam).symm f_star⟫_ℝ = _
      rw [hres_f x, map_smul, real_inner_smul_left, real_inner_smul_right, htarget_f]; ring
    have hdiv : (1 / 2 : ℝ) ≤ ε / (a_emp x + ε) := by
      have ha_le : a_emp x ≤ ε := hx
      rw [div_le_div_iff₀ zero_lt_two (by linarith [ha_nn x])]; linarith
    have hbias_ge : (1 / 4 : ℝ) ≤ (ε / (a_emp x + ε)) ^ 2 :=
      (by norm_num : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2).trans_le
        (pow_le_pow_left₀ (by norm_num) hdiv 2)
    rw [hbias_eq]
    linarith
  have houter : (1 / 8 : ℝ) ≤ ∫ xw, l2ErrorSq lowerBoundTarget
      (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star
      ∂(sampleMeasure (lowerBoundSource B) κ_w n) := by
    rw [integral_sampleMeasure (lowerBoundSource B) κ_w n hint]
    calc (1 / 8 : ℝ) ≤ (1 / 4 : ℝ) * Pn.real G := by linarith [hG_prob]
      _ = ∫ _ in G, (1 / 4 : ℝ) ∂Pn := by simp [smul_eq_mul, mul_comm]
      _ ≤ ∫ x in G, g x ∂Pn :=
          setIntegral_mono_on integrableOn_const hg_int.integrableOn hG_meas hg_on_G
      _ ≤ ∫ x, g x ∂Pn :=
          setIntegral_le_integral hg_int (Eventually.of_forall fun _ ↦
            integral_nonneg fun _ ↦ l2ErrorSq_nonneg lowerBoundTarget _ _)
  linarith

private lemma unweightedKRR_bounded_exp_regular_of_threshold {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {B : ℝ} (hLR : IsBoundedLR P Q ρ B)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {c_reg : ℝ} (hreg : RKHS.IsRegularEigenvalues μ c_reg)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (hσ : κ ^ 2 ≤ σ ^ 2) {f_star : H} (hf_star : ‖f_star‖ ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    {δ_n lam : ℝ} (hδ_pos : 0 < δ_n)
    (hcrit : (32 * σ ^ 2 * B * Real.log n / n) * (RKHS.criticalDim μ δ_n : ℝ) ≤ δ_n ^ 2)
    (hlam : 0 < lam) (hlam_eq : lam = δ_n ^ 2 / B) :
    Integrable (fun xw ↦ l2ErrorSq Q
        (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
        (sampleMeasure P κ_w n) ∧
      ∫ xw, l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star
          ∂(sampleMeasure P κ_w n) ≤
        (135 / 64 : ℝ) * (2 + c_reg) * δ_n ^ 2 := by
  have hB_ge1 : 1 ≤ B := hLR.one_le_bound
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlamB : lam * B = δ_n ^ 2 := by rw [hlam_eq, div_mul_cancel₀ _ hB_pos.ne']
  have hd1 : (1 : ℝ) ≤ (RKHS.criticalDim μ δ_n : ℝ) := by
    exact_mod_cast RKHS.one_le_criticalDim hM.mercer_eigenvalues hδ_pos
  have hn_lam : 32 * κ ^ 2 * Real.log n / n ≤ lam := by
    rw [hlam_eq, le_div_iff₀ hB_pos]
    have hκ_le : 32 * κ ^ 2 * Real.log n / n * B ≤ 32 * σ ^ 2 * B * Real.log n / n := by
      rw [show 32 * κ ^ 2 * Real.log (n : ℝ) / (n : ℝ) * B =
          (32 * Real.log (n : ℝ) * B / (n : ℝ)) * κ ^ 2 by ring,
        show 32 * σ ^ 2 * B * Real.log (n : ℝ) / (n : ℝ) =
          (32 * Real.log (n : ℝ) * B / (n : ℝ)) * σ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hσ (by positivity)
    exact hκ_le.trans ((le_mul_of_one_le_right (by positivity) hd1).trans hcrit)
  obtain ⟨hint, hexp⟩ :=
    unweightedKRR_bounded_exp_thirtytwo hLR hM hκ hw f_star hn hlam hn_lam
  refine ⟨hint, hexp.trans ?_⟩
  have hf_sq : ‖f_star‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f_star]
  have htsum : (∑' j : ℕ, μ j / (μ j + lam * B)) ≤
      (1 + c_reg) * (RKHS.criticalDim μ δ_n : ℝ) := by
    rw [hlamB]; exact RKHS.tsum_eigenvalue_div_add_le_of_regular hreg hδ_pos
  have hbase_le : σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) * Real.log n / n ≤ δ_n ^ 2 / 32 := by
    linarith [show 32 * (σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) * Real.log n / n) =
      (32 * σ ^ 2 * B * Real.log n / n) * (RKHS.criticalDim μ δ_n : ℝ) by ring]
  have hterm1 : lam * B * ‖f_star‖ ^ 2 ≤ δ_n ^ 2 := by
    rw [hlamB]; exact (mul_le_mul_of_nonneg_left hf_sq (sq_nonneg _)).trans_eq (mul_one _)
  have h2log : 1 ≤ 2 * Real.log (n : ℝ) := by linarith
  have hterm2 : (σ ^ 2 * B / n) * (∑' j : ℕ, μ j / (μ j + lam * B)) ≤
      (1 + c_reg) / 16 * δ_n ^ 2 := by
    have hc_nn : 0 ≤ 1 + c_reg := by linarith [hreg.const_pos]
    have hlog_mul : σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) / n ≤
        2 * (σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) * Real.log n / n) := by
      calc σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) / n
          = (σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) / n) * 1 := (mul_one _).symm
        _ ≤ (σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) / n) * (2 * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h2log (by positivity)
        _ = 2 * (σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) * Real.log n / n) := by ring
    calc (σ ^ 2 * B / n) * (∑' j : ℕ, μ j / (μ j + lam * B))
        ≤ (σ ^ 2 * B / n) * ((1 + c_reg) * (RKHS.criticalDim μ δ_n : ℝ)) :=
          mul_le_mul_of_nonneg_left htsum (by positivity)
      _ = (1 + c_reg) * (σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) / n) := by ring
      _ ≤ (1 + c_reg) * (2 * (δ_n ^ 2 / 32)) :=
          mul_le_mul_of_nonneg_left (hlog_mul.trans (by linarith)) hc_nn
      _ = (1 + c_reg) / 16 * δ_n ^ 2 := by ring
  have hterm3 : σ ^ 2 / n ≤ (1 / 16 : ℝ) * δ_n ^ 2 := by
    have hprod : 1 ≤ B * (RKHS.criticalDim μ δ_n : ℝ) * (2 * Real.log (n : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB_ge1 hd1) h2log
    have h1 : σ ^ 2 / n ≤ 2 * (σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) * Real.log n / n) := by
      calc σ ^ 2 / n = (σ ^ 2 / n) * 1 := (mul_one _).symm
        _ ≤ (σ ^ 2 / n) * (B * (RKHS.criticalDim μ δ_n : ℝ) * (2 * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 2 * (σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) * Real.log n / n) := by ring
    linarith
  have hinner : lam * B * ‖f_star‖ ^ 2 + (σ ^ 2 * B / n) * (∑' j, μ j / (μ j + lam * B)) +
      σ ^ 2 / n ≤ (2 + c_reg) * δ_n ^ 2 := by
    nlinarith [hreg.const_pos, sq_nonneg δ_n]
  exact (mul_le_mul_of_nonneg_left hinner (by norm_num)).trans_eq (by ring)

/-- Repaired regular-kernel expectation corollary at the canonical critical threshold
`δ_n = criticalThreshold μ (32 * σ ^ 2 * B * log n / n)` and repaired regularization
`lam = δ_n ^ 2 / B`: for `2 ≤ n`, `κ ^ 2 ≤ σ ^ 2`, `‖f_star‖ ≤ 1`, and
`RKHS.IsRegularEigenvalues μ c_reg`, the expected squared $L^2(Q)$ error is bounded by
`(135 / 2) * (2 + c_reg) * sInf_{δ > 0} {δ ^ 2 + σ ^ 2 * B * d(δ) * log n / n}`. -/
theorem unweightedKRR_bounded_exp_cor {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {B : ℝ} (hLR : IsBoundedLR P Q ρ B)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {c_reg : ℝ} (hreg : RKHS.IsRegularEigenvalues μ c_reg)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (hσ : κ ^ 2 ≤ σ ^ 2) {f_star : H} (hf_star : ‖f_star‖ ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    let δ_n : ℝ := criticalThreshold μ (32 * σ ^ 2 * B * Real.log n / n)
    let lam : ℝ := δ_n ^ 2 / B
    ∃ hlam : 0 < lam,
      Integrable (fun xw ↦ l2ErrorSq Q
          (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
          (sampleMeasure P κ_w n) ∧
        ∫ xw, l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star
            ∂(sampleMeasure P κ_w n) ≤
          (135 / 2 : ℝ) * (2 + c_reg) *
            sInf ((fun δ : ℝ ↦
              δ ^ 2 + σ ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) * Real.log n / n) '' Set.Ioi 0) := by
  intro δ_n lam
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hLR.one_le_bound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [half_le_log_of_two_le hn]
  have hσ_sq_pos : 0 < σ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hκ.kappa_pos) hσ
  set A : ℝ := 32 * σ ^ 2 * B * Real.log n / n
  have hA_pos : 0 < A := by positivity
  obtain ⟨hδ_pos, hfixed_le, hcomp⟩ :=
    exists_criticalThreshold_bounded hM.mercer_eigenvalues hA_pos
  have hlam : 0 < lam := div_pos (sq_pos_of_pos hδ_pos) hB_pos
  obtain ⟨hint, hexp⟩ := unweightedKRR_bounded_exp_regular_of_threshold hLR hM hreg hκ hw hσ
    hf_star hn hδ_pos hfixed_le hlam rfl
  refine ⟨hlam, hint, ?_⟩
  have hsInf_ge : δ_n ^ 2 / 32 ≤ sInf ((fun δ : ℝ ↦
      δ ^ 2 + σ ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) * Real.log n / n) '' Set.Ioi 0) := by
    refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨δ, hδ, rfl⟩
    have h1 := hcomp (c := 32) (by norm_num) hδ
    rw [max_eq_right (by norm_num : (1 : ℝ) ≤ 32), show A / 32 * (RKHS.criticalDim μ δ : ℝ) =
      σ ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) * Real.log n / n by dsimp only [A]; ring] at h1
    linarith
  have hc_pos : 0 < 2 + c_reg := by linarith [hreg.const_pos]
  calc ∫ xw, l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star
          ∂(sampleMeasure P κ_w n)
      ≤ (135 / 2 : ℝ) * (2 + c_reg) * (δ_n ^ 2 / 32) := by linarith [hexp]
    _ ≤ (135 / 2 : ℝ) * (2 + c_reg) * sInf ((fun δ : ℝ ↦
          δ ^ 2 + σ ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) * Real.log n / n) '' Set.Ioi 0) :=
        mul_le_mul_of_nonneg_left hsInf_ge (by positivity)

/-- Fixed-point form of Corollary 3 (`CovariateShift.tex:3452-3467`): for any
`32 ≤ c`, any `δ_n > 0` satisfying `δ_n ^ 2 = c * σ ^ 2 * B * d(δ_n) * log n / n`, and repaired
regularization `lam = δ_n ^ 2 / B`, the expected squared $L^2(Q)$ error is at most
`(135 / 64) * (2 + c_reg) * c * sInf_{δ > 0} {δ ^ 2 + σ ^ 2 * B * d(δ) * log n / n}`. -/
theorem unweightedKRR_bounded_exp_cor_of_fixedPoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {B : ℝ} (hLR : IsBoundedLR P Q ρ B)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {c_reg : ℝ} (hreg : RKHS.IsRegularEigenvalues μ c_reg)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (hσ : κ ^ 2 ≤ σ ^ 2) {f_star : H} (hf_star : ‖f_star‖ ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    {c δ_n lam : ℝ} (hc : 32 ≤ c) (hδ_pos : 0 < δ_n)
    (hfixed : δ_n ^ 2 = c * σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) * Real.log n / n)
    (hlam : 0 < lam) (hlam_eq : lam = δ_n ^ 2 / B) :
    Integrable (fun xw ↦ l2ErrorSq Q
        (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
        (sampleMeasure P κ_w n) ∧
      ∫ xw, l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star
          ∂(sampleMeasure P κ_w n) ≤
        (135 / 64 : ℝ) * (2 + c_reg) * c *
          sInf ((fun δ : ℝ ↦
            δ ^ 2 + σ ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) * Real.log n / n) '' Set.Ioi 0) := by
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hLR.one_le_bound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [half_le_log_of_two_le hn]
  have hc_pos_r : 0 < c := by linarith
  have hcrit : (32 * σ ^ 2 * B * Real.log n / n) * (RKHS.criticalDim μ δ_n : ℝ) ≤ δ_n ^ 2 := by
    rw [hfixed, show (32 * σ ^ 2 * B * Real.log (n : ℝ) / (n : ℝ)) *
        (RKHS.criticalDim μ δ_n : ℝ) =
        32 * (σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) * Real.log (n : ℝ) / (n : ℝ)) by ring,
      show c * σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) * Real.log (n : ℝ) / (n : ℝ) =
        c * (σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) * Real.log (n : ℝ) / (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  obtain ⟨hint, hexp⟩ := unweightedKRR_bounded_exp_regular_of_threshold hLR hM hreg hκ hw hσ
    hf_star hn hδ_pos hcrit hlam hlam_eq
  refine ⟨hint, ?_⟩
  have hsInf_ge : δ_n ^ 2 / c ≤ sInf ((fun δ : ℝ ↦
      δ ^ 2 + σ ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) * Real.log n / n) '' Set.Ioi 0) := by
    refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨δ, hδ, rfl⟩
    rcases le_or_gt δ_n δ with hle | hlt
    · have h1 : δ_n ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hδ_pos.le hle 2
      have h2 : δ_n ^ 2 / c ≤ δ ^ 2 := by rw [div_le_iff₀ hc_pos_r]; nlinarith [sq_nonneg δ]
      linarith [show 0 ≤ σ ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) * Real.log n / n by positivity]
    · have hcd : RKHS.criticalDim μ δ_n ≤ RKHS.criticalDim μ δ :=
        RKHS.antitoneOn_criticalDim hM.mercer_eigenvalues hδ hδ_pos hlt.le
      have h1 : δ_n ^ 2 / c = σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) * Real.log n / n := by
        rw [hfixed]; field_simp [hc_pos_r.ne']
      have h2 : σ ^ 2 * B * (RKHS.criticalDim μ δ_n : ℝ) * Real.log n / n ≤
          σ ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) * Real.log n / n := by gcongr
      linarith [sq_nonneg δ]
  have hc_pos : 0 < 2 + c_reg := by linarith [hreg.const_pos]
  calc ∫ xw, l2ErrorSq Q (unweightedKRR H xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star
          ∂(sampleMeasure P κ_w n)
      ≤ (135 / 64 : ℝ) * (2 + c_reg) * c * (δ_n ^ 2 / c) := by
        exact hexp.trans_eq (by field_simp [hc_pos_r.ne'])
    _ ≤ (135 / 64 : ℝ) * (2 + c_reg) * c * sInf ((fun δ : ℝ ↦
          δ ^ 2 + σ ^ 2 * B * (RKHS.criticalDim μ δ : ℝ) * Real.log n / n) '' Set.Ioi 0) :=
        mul_le_mul_of_nonneg_left hsInf_ge (by positivity)

end

end Papers.arxiv_2205_02986
