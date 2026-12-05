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

public import Papers.arxiv_2205_02986.ConstrainedModel

/-!
# Two-Sided Empirical Covariance Concentration for Constrained ERM

This module formalizes the two-sided empirical-to-population covariance equivalence event
`goodEventErm`, its dimension-free operator Bernstein concentration
`measureReal_goodEventErm_ge`, and the specialized quadratic-form upper and lower bounds
(`constrainedGoodCovEvent`, `constrainedGoodCovEvent_empirical_sq_le`,
`constrainedGoodCovEvent_le_empirical_sq`) used in Appendix B of Ma, Pathak, and Wainwright under
standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-! ### 1. Two-Sided Empirical Covariance Event -/

/-- Two-sided regularized empirical-to-population operator equivalence event
$\frac{1}{2}(\Sigma_P + \lambda I) \preceq \widehat{\Sigma}_P + \lambda I \preceq
\frac{3}{2}(\Sigma_P + \lambda I)$ on the RKHS `H`. -/
def goodEventErm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (P : Measure X) (lam : ℝ) {n : ℕ} (x : Fin n → X) : Prop :=
  (2 : ℝ)⁻¹ • (RKHS.covOp H P + lam • (1 : H →L[ℝ] H)) ≤
      RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H) ∧
    RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H) ≤
      (3 / 2 : ℝ) • (RKHS.covOp H P + lam • (1 : H →L[ℝ] H))

/-- Definitional characterization of `goodEventErm`. -/
theorem goodEventErm_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (P : Measure X) (lam : ℝ) {n : ℕ} (x : Fin n → X) :
    goodEventErm H P lam x ↔
      (2 : ℝ)⁻¹ • (RKHS.covOp H P + lam • (1 : H →L[ℝ] H)) ≤
          RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H) ∧
        RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H) ≤
          (3 / 2 : ℝ) • (RKHS.covOp H P + lam • (1 : H →L[ℝ] H)) :=
  Iff.rfl

private lemma isSelfAdjoint_covOp_uncond' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (P : Measure X) : IsSelfAdjoint (RKHS.covOp H P) := by
  by_cases hint : Integrable (fun x : X ↦ (RKHS.kerFun H x).comp (RKHS.eval H x)) P
  · exact RKHS.isSelfAdjoint_covOp H hint
  · rw [RKHS.covOp_def, integral_undef hint]; exact IsSelfAdjoint.zero _

private lemma inner_empiricalCovOp_add_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ]
    {n : ℕ} (x : Fin n → X) (lam : ℝ) (u : H) :
    ⟪(RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) u, u⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (u (x i)) ^ 2 + lam * ‖u‖ ^ 2 := by
  rw [add_apply, smul_apply, one_apply_eq_self, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, RKHS.empiricalCovOp_apply, real_inner_smul_left, sum_inner]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, sq]

private lemma loewner_le_iff_forall_inner' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    A ≤ B ↔ ∀ v : H, ⟪A v, v⟫_ℝ ≤ ⟪B v, v⟫_ℝ := by
  rw [ContinuousLinearMap.le_def, isPositive_def']
  simp only [hB.sub hA, true_and, reApplyInnerSelf_apply, RCLike.re_to_real, sub_apply,
    inner_sub_left, sub_nonneg]

/-- Measurability of the two-sided covariance event `{x : Fin n → X | goodEventErm H P lam x}` for
any Mercer RKHS `H`. -/
theorem measurableSet_goodEventErm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    (P : Measure X) (lam : ℝ) (n : ℕ) :
    MeasurableSet {x : Fin n → X | goodEventErm H P lam x} := by
  have _ : TopologicalSpace.SeparableSpace H := hM.separableSpace
  let d : ℕ → H := TopologicalSpace.denseSeq H
  have hd_dense : DenseRange d := TopologicalSpace.denseRange_denseSeq H
  let C : H →L[ℝ] H := (3 / 2 : ℝ) • (RKHS.covOp H P + lam • (1 : H →L[ℝ] H))
  have hC_sa : IsSelfAdjoint C := IsSelfAdjoint.smul (IsSelfAdjoint.all _)
    ((isSelfAdjoint_covOp_uncond' P).add (IsSelfAdjoint.smul (IsSelfAdjoint.all _)
      (IsSelfAdjoint.one _)))
  have hB_sa (x : Fin n → X) :
      IsSelfAdjoint (RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) :=
    (RKHS.isSelfAdjoint_empiricalCovOp H x).add
      (IsSelfAdjoint.smul (IsSelfAdjoint.all _) (IsSelfAdjoint.one _))
  have hupper : {x : Fin n → X | RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H) ≤ C} =
      ⋂ k : ℕ, {x : Fin n → X |
        (n : ℝ)⁻¹ * (∑ i : Fin n, (d k (x i)) ^ 2) + lam * ‖d k‖ ^ 2 ≤ ⟪C (d k), d k⟫_ℝ} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [loewner_le_iff_forall_inner' (hB_sa x) hC_sa]
    refine ⟨fun hx k ↦ (inner_empiricalCovOp_add_smul x lam (d k)) ▸ hx (d k), fun hx v ↦ ?_⟩
    let S : Set H := {u : H |
      ⟪(RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) u, u⟫_ℝ ≤ ⟪C u, u⟫_ℝ}
    have hS_closed : IsClosed S := isClosed_le
      (continuous_inner.comp
        ((RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)).continuous.prodMk continuous_id))
      (continuous_inner.comp (C.continuous.prodMk continuous_id))
    have hrange : Set.range d ⊆ S := by
      rintro _ ⟨k, rfl⟩; change _ ≤ ⟪C (d k), d k⟫_ℝ
      rw [inner_empiricalCovOp_add_smul]; exact hx k
    exact (hd_dense.closure_eq ▸ closure_minimal hrange hS_closed) (Set.mem_univ v)
  have heq : {x : Fin n → X | goodEventErm H P lam x} =
      {x : Fin n → X | goodEventBounded H P lam x} ∩
        {x : Fin n → X | RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H) ≤ C} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, goodEventErm_def, goodEventBounded_def,
      C]
  rw [heq]; refine (measurableSet_goodEventBounded hM P lam n).inter ?_; rw [hupper]
  refine MeasurableSet.iInter fun k ↦ measurableSet_le
    ((measurable_const.mul ?_).add measurable_const) measurable_const
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((hM.measurable_apply (d k)).comp (measurable_pi_apply i)).pow_const 2

private lemma positive_nuclearENorm_and_trace_le_of_finset' {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ι ℝ H) {M : H →L[ℝ] H} (hM_nn : 0 ≤ M) {C : ℝ}
    (hsum_le : ∀ F : Finset ι, ∑ i ∈ F, ⟪b i, M (b i)⟫_ℝ ≤ C) :
    M.nuclearENorm < ⊤ ∧ M.operatorTrace ≤ C := by
  have hterm_eq (i : ι) : ‖CFC.sqrt M (b i)‖ ^ 2 = ⟪b i, M (b i)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_apply_eq_inner_cfcSqrt hM_nn]
  have hsum_sq : Summable (fun i : ι ↦ ‖CFC.sqrt M (b i)‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) fun F ↦ by simpa only [hterm_eq] using hsum_le F
  have hsqrt_hs : (CFC.sqrt M).IsHilbertSchmidt := by
    rw [isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
      hilbertSchmidtEnergy_ne_top_iff_summable _ b]; exact hsum_sq
  have hMtc : M.nuclearENorm < ⊤ := by
    rw [← cfcSqrt_comp_cfcSqrt hM_nn]; exact hsqrt_hs.nuclearENorm_comp_lt_top hsqrt_hs
  have hmem :
      M ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  refine ⟨hMtc, ?_⟩
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem b]
  exact (show Summable fun i : ι ↦ ⟪b i, M (b i)⟫_ℝ by
    simpa only [hterm_eq] using hsum_sq).tsum_le_of_sum_le hsum_le

/-- Dimension-free concentration of the two-sided covariance event `goodEventErm H P lam` under
`10 * κ ^ 2 ≤ (n : ℝ) * lam`, proved via `opNorm_invSqrt_conj_sub_le_iff` and
`operator_bernstein`. -/
theorem measureReal_goodEventErm_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P]
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn_lam : 10 * κ ^ 2 ≤ (n : ℝ) * lam) :
    (Measure.pi fun _ : Fin n ↦ P).real {x | goodEventErm H P lam x}ᶜ ≤
        28 * (κ ^ 2 / lam) * Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) ∧
      1 - 28 * (κ ^ 2 / lam) * Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) ≤
        (Measure.pi fun _ : Fin n ↦ P).real {x | goodEventErm H P lam x} := by
  have _ : TopologicalSpace.SeparableSpace H := hM.separableSpace
  have hκ_pos : 0 < κ := hκ.kappa_pos
  have hn_pos : 0 < n := by
    by_contra hle; have hn0 := Nat.eq_zero_of_not_pos hle
    subst hn0; simp at hn_lam; nlinarith [sq_pos_of_pos hκ_pos]
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let covP : H →L[ℝ] H := RKHS.covOp H P
  have hint_F := hM.integrable_rankOne_kerFun_of_isKappaBoundedKernel (P := P) hκ
  have hcov_pos : covP.IsPositive := RKHS.isPositive_covOp H hint_F
  have hcov_nn : 0 ≤ covP := nonneg_iff_isPositive.mpr hcov_pos
  let S_P : H →L[ℝ] H := covP + lam • (1 : H →L[ℝ] H)
  have hSP_sp : IsStrictlyPositive S_P := isStrictlyPositive_posAddSmulEquiv covP hcov_pos hlam
  have hSP_lo : lam • (1 : H →L[ℝ] H) ≤ S_P := by
    simpa only [zero_add] using add_le_add_left hcov_nn (lam • (1 : H →L[ℝ] H))
  let W : H →L[ℝ] H := invSqrt S_P
  have hW_sa : IsSelfAdjoint W := isSelfAdjoint_invSqrt S_P
  let R : ℝ := κ ^ 2 / lam; have hR_pos : 0 < R := by dsimp [R]; positivity
  let L : ℝ := 2 * κ ^ 2 / lam; have hL_pos : 0 < L := by dsimp [L]; positivity
  let u : X → H := fun z ↦ W (RKHS.kerFun H z 1)
  have hu_sq (z : X) : ‖u z‖ ^ 2 ≤ R := by
    have h1 : ‖u z‖ ≤ (Real.sqrt lam)⁻¹ * κ := (W.le_opNorm _).trans
      (mul_le_mul (opNorm_invSqrt_le hlam hSP_lo) (hκ.norm_kerFun_one_le z) (norm_nonneg _)
        (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    calc ‖u z‖ ^ 2 ≤ ((Real.sqrt lam)⁻¹ * κ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = R := by rw [mul_pow, inv_pow, Real.sq_sqrt hlam.le]; dsimp [R]; ring
  let conjW : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
    (ContinuousLinearMap.compL ℝ H H H W).comp ((ContinuousLinearMap.compL ℝ H H H).flip W)
  let A : X → H →L[ℝ] H := fun z ↦ conjW ((RKHS.kerFun H z).comp (RKHS.eval H z))
  have hA_apply (z : X) (v : H) : A z v = ⟪u z, v⟫_ℝ • u z := by
    dsimp only [A, conjW]; simp only [comp_apply, compL_apply, flip_apply, RKHS.eval_apply]
    have heval : (W v) z = ⟪u z, v⟫_ℝ := calc
      (W v) z = ⟪RKHS.kerFun H z 1, W v⟫_ℝ := by
        rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
      _ = ⟪u z, v⟫_ℝ := by rw [← adjoint_inner_left, hW_sa.adjoint_eq]
    have hsmul : RKHS.kerFun H z ((W v) z) = ((W v) z) • RKHS.kerFun H z 1 := by
      conv_lhs => rw [show (W v) z = ((W v) z) • (1 : ℝ) by simp]
      exact (RKHS.kerFun H z).map_smul ((W v) z) 1
    rw [hsmul, map_smul, heval]
  have hA_sa (z : X) : IsSelfAdjoint (A z) := by
    rw [isSelfAdjoint_iff_isSymmetric]; intro v w; change ⟪A z v, w⟫_ℝ = ⟪v, A z w⟫_ℝ
    rw [hA_apply, hA_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm v (u z)]
    ring
  have hA_norm (z : X) : ‖A z‖ ≤ R := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖u z‖) fun v ↦ ?_).trans (hu_sq z)
    rw [hA_apply, norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (u z) v) (norm_nonneg (u z)),
      show (‖u z‖ * ‖v‖) * ‖u z‖ = ‖u z‖ ^ 2 * ‖v‖ by ring]
  have hA_sm : StronglyMeasurable A := by
    let rankOneMap : H → (H →L[ℝ] H) := fun k ↦ ContinuousLinearMap.smulRight (innerSL ℝ k) k
    have hcont : Continuous (fun k : H ↦ conjW (rankOneMap k)) :=
      conjW.continuous.comp ((ContinuousLinearMap.smulRightL ℝ H H).continuous₂.comp
        ((innerSL ℝ (E := H)).continuous.prodMk continuous_id))
    have heq : A = fun z ↦ conjW (rankOneMap (RKHS.kerFun H z 1)) := by
      ext z v; rw [hA_apply]; dsimp only [conjW, rankOneMap]
      simp only [comp_apply, compL_apply, flip_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply]
      rw [← adjoint_inner_left, hW_sa.adjoint_eq, map_smul]
    rw [heq]; exact hcont.comp_stronglyMeasurable hM.stronglyMeasurable_kerFun_one
  have hA_int : Integrable A P := conjW.integrable_comp hint_F
  let M₀ : H →L[ℝ] H := W ∘L covP ∘L W
  have hA_mean : ∫ z, A z ∂P = M₀ := by
    dsimp only [A, M₀]; rw [conjW.integral_comp_comm hint_F, ← RKHS.covOp_def]; rfl
  have hM₀_sa : IsSelfAdjoint M₀ := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, hW_sa.adjoint_eq,
      hcov_pos.isSelfAdjoint.adjoint_eq, comp_assoc]
  have hM₀_nn : 0 ≤ M₀ := by
    simpa only [M₀, hW_sa.adjoint_eq, comp_zero, zero_comp] using conj_le_conj_of_le hcov_nn W
  have h1_nn : (0 : H →L[ℝ] H) ≤ 1 := by
    rw [nonneg_iff_isPositive, isPositive_def']
    exact ⟨IsSelfAdjoint.one _, fun v ↦ by simp [reApplyInnerSelf_apply]⟩
  have hM₀_norm : ‖M₀‖ ≤ 1 := by
    have hle : covP ≤ S_P := by
      simpa only [add_zero] using add_le_add_right (smul_nonneg hlam.le h1_nn) covP
    have h1 : M₀ ≤ W ∘L S_P ∘L W := by simpa only [hW_sa.adjoint_eq] using conj_le_conj_of_le hle W
    exact (opNorm_le_iff_le_smul_one_of_nonneg hM₀_nn zero_le_one).mpr
      (by rw [one_smul]; exact h1.trans_eq (invSqrt_comp_self_comp_invSqrt hSP_sp))
  let quadCLM (v : H) : (H →L[ℝ] H) →L[ℝ] ℝ :=
    (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ H v)
  have hquad_apply (v : H) (T : H →L[ℝ] H) : quadCLM v T = ⟪v, T v⟫_ℝ := rfl
  have hM₀_tc : M₀.nuclearENorm < ⊤ ∧ M₀.operatorTrace ≤ R := by
    refine positive_nuclearENorm_and_trace_le_of_finset' hM.basis hM₀_nn fun F ↦ ?_
    have hterm (j : {k : ℕ // 0 < μ k}) :
        ⟪hM.basis j, M₀ (hM.basis j)⟫_ℝ = ∫ z, ⟪hM.basis j, u z⟫_ℝ ^ 2 ∂P := by
      rw [← hA_mean, ← hquad_apply (hM.basis j), ← (quadCLM (hM.basis j)).integral_comp_comm hA_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [hquad_apply, hA_apply, real_inner_smul_right, real_inner_comm (u z) (hM.basis j), sq]
    have hsum_int : ∀ j ∈ F, Integrable (fun z ↦ ⟪hM.basis j, u z⟫_ℝ ^ 2) P := fun j _ ↦
      Integrable.of_bound ((((innerSL ℝ (hM.basis j)).continuous.comp_stronglyMeasurable
        (W.continuous.comp_stronglyMeasurable
          hM.stronglyMeasurable_kerFun_one)).measurable.pow_const 2).aestronglyMeasurable)
        R (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans ?_
          rw [hM.basis.orthonormal.norm_eq_one j, one_mul]; exact hu_sq z)
    simp_rw [hterm]; rw [← integral_finsetSum F hsum_int]
    refine (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (integrable_const R) (Filter.Eventually.of_forall fun z ↦ ?_)).trans_eq (by simp)
    dsimp only
    rw [show (∑ j ∈ F, ⟪hM.basis j, u z⟫_ℝ ^ 2) = ∑ j ∈ F, ‖⟪hM.basis j, u z⟫_ℝ‖ ^ 2 from
      Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]]
    exact (hM.basis.orthonormal.sum_inner_products_le (x := u z) (s := F)).trans (hu_sq z)
  let V : H →L[ℝ] H := R • M₀
  have hV_pos : 0 ≤ V := smul_nonneg hR_pos.le hM₀_nn
  have hV_tc : V.nuclearENorm < ⊤ := by
    rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hM₀_tc.1
  have hV_norm : ‖V‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
    exact mul_le_of_le_one_right hR_pos.le hM₀_norm
  have hV_trace : V.operatorTrace ≤ R ^ 2 := by
    rw [operatorTrace_smul, sq]; exact mul_le_mul_of_nonneg_left hM₀_tc.2 hR_pos.le
  let Z₀ : X → H →L[ℝ] H := fun z ↦ A z - M₀
  have hZ₀_sm : StronglyMeasurable Z₀ := hA_sm.sub stronglyMeasurable_const
  have hZ₀_sa (z : X) : IsSelfAdjoint (Z₀ z) := (hA_sa z).sub hM₀_sa
  have hZ₀_bdd (z : X) : ‖Z₀ z‖ ≤ L := by
    have hM₀_le_R : ‖M₀‖ ≤ R := by
      rw [← hA_mean]; exact (norm_integral_le_integral_norm A).trans
        ((integral_mono hA_int.norm (integrable_const R) hA_norm).trans_eq (by simp))
    calc ‖A z - M₀‖ ≤ ‖A z‖ + ‖M₀‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (hA_norm z) hM₀_le_R
      _ = L := by dsimp [R, L]; ring
  let Pn := Measure.pi fun _ : Fin n ↦ P
  let Z : Fin n → (Fin n → X) → H →L[ℝ] H := fun i x ↦ Z₀ (x i)
  have hZ_ind : iIndepFun Z Pn := iIndepFun_pi fun _ ↦ hZ₀_sm.measurable.aemeasurable
  have hZ_meas (i : Fin n) : AEStronglyMeasurable (Z i) Pn :=
    (hZ₀_sm.comp_measurable (measurable_pi_apply i)).aestronglyMeasurable
  have hmp (i : Fin n) : MeasurePreserving (Function.eval i) Pn P :=
    measurePreserving_eval (fun _ : Fin n ↦ P) i
  have hZ_mean (i : Fin n) : ∫ x, Z i x ∂Pn = 0 := by
    have hmap := integral_map (μ := Pn) (measurable_pi_apply i).aemeasurable (f := Z₀)
      (by rw [(hmp i).map_eq]; exact hZ₀_sm.aestronglyMeasurable)
    rw [(hmp i).map_eq] at hmap
    rw [← hmap, integral_sub hA_int (integrable_const M₀), hA_mean, integral_const,
      probReal_univ, one_smul, sub_self]
  have hZ₀_sq_int : Integrable (fun z ↦ Z₀ z ∘L Z₀ z) P := by
    refine Integrable.of_bound
      (((ContinuousLinearMap.compL ℝ H H H).continuous₂.comp_stronglyMeasurable
        (hZ₀_sm.prodMk hZ₀_sm)).aestronglyMeasurable) (L ^ 2)
      (Filter.Eventually.of_forall fun z ↦ (opNorm_comp_le _ _).trans ?_)
    rw [sq]; exact mul_le_mul (hZ₀_bdd z) (hZ₀_bdd z) (norm_nonneg _) hL_pos.le
  have hZ_var_eq (i : Fin n) : ∫ x, (Z i x ∘L Z i x) ∂Pn = ∫ z, (Z₀ z ∘L Z₀ z) ∂P := by
    have hmap := integral_map (μ := Pn) (measurable_pi_apply i).aemeasurable
      (f := fun z ↦ Z₀ z ∘L Z₀ z) (by rw [(hmp i).map_eq]; exact hZ₀_sq_int.aestronglyMeasurable)
    rw [(hmp i).map_eq] at hmap; exact hmap.symm
  have hZ₀_var_sa : IsSelfAdjoint (∫ z, (Z₀ z ∘L Z₀ z) ∂P) := by
    let adjLI : (H →L[ℝ] H) →ₗᵢ[ℝ] (H →L[ℝ] H) :=
      { toLinearMap := { toFun := ContinuousLinearMap.adjoint
                         map_add' := map_add ContinuousLinearMap.adjoint
                         map_smul' := fun c T ↦ by simp }
        norm_map' := ContinuousLinearMap.adjoint.norm_map }
    rw [isSelfAdjoint_iff']
    change adjLI.toContinuousLinearMap (∫ z, (Z₀ z ∘L Z₀ z) ∂P) = _
    rw [← adjLI.toContinuousLinearMap.integral_comp_comm hZ₀_sq_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      change (Z₀ z ∘L Z₀ z).adjoint = Z₀ z ∘L Z₀ z; rw [adjoint_comp, (hZ₀_sa z).adjoint_eq])
  have hZ₀_var_nn : 0 ≤ ∫ z, (Z₀ z ∘L Z₀ z) ∂P := by
    rw [nonneg_iff_isPositive, isPositive_def']; refine ⟨hZ₀_var_sa, fun v ↦ ?_⟩
    rw [reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm, ← hquad_apply v,
      ← (quadCLM v).integral_comp_comm hZ₀_sq_int]
    refine integral_nonneg fun z ↦ ?_; dsimp only [Function.comp_apply]
    rw [hquad_apply, comp_apply, ← (hZ₀_sa z).adjoint_eq, adjoint_inner_right,
      (hZ₀_sa z).adjoint_eq, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hZ₀_var_le : (∫ z, (Z₀ z ∘L Z₀ z) ∂P) ≤ V := by
    have hV_sa : IsSelfAdjoint V := IsSelfAdjoint.smul (IsSelfAdjoint.all R) hM₀_sa
    rw [loewner_le_iff_forall_inner' hZ₀_var_sa hV_sa]; intro v
    rw [real_inner_comm v ((∫ z, (Z₀ z ∘L Z₀ z) ∂P) v), ← hquad_apply v,
      ← (quadCLM v).integral_comp_comm hZ₀_sq_int]
    have hquad_Z₀ (z : X) :
        quadCLM v (Z₀ z ∘L Z₀ z) = ‖A z v‖ ^ 2 - 2 * ⟪A z v, M₀ v⟫_ℝ + ‖M₀ v‖ ^ 2 := by
      rw [hquad_apply, comp_apply, ← (hZ₀_sa z).adjoint_eq, adjoint_inner_right,
        (hZ₀_sa z).adjoint_eq, real_inner_self_eq_norm_sq]
      dsimp [Z₀]; rw [sub_apply, norm_sub_sq_real]
    have hAv_sq (z : X) : ‖A z v‖ ^ 2 ≤ R * quadCLM v (A z) := by
      rw [hquad_apply, hA_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm v (u z)]
      nlinarith [hu_sq z, sq_nonneg ⟪u z, v⟫_ℝ]
    have hint_Av_sq : Integrable (fun z ↦ ‖A z v‖ ^ 2) P := by
      refine Integrable.of_bound
        ((((ContinuousLinearMap.apply ℝ H v).continuous.comp_stronglyMeasurable
          hA_sm).norm.measurable.pow_const 2).aestronglyMeasurable)
        ((R * ‖v‖) ^ 2) (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((A z).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hA_norm z) (norm_nonneg v))) 2
    let linMv : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ (M₀ v)).comp (ContinuousLinearMap.apply ℝ H v)
    have h1 : (fun z ↦ ⟪A z v, M₀ v⟫_ℝ) = fun z ↦ linMv (A z) := funext fun _ ↦ real_inner_comm _ _
    have hlin_int : Integrable (fun z ↦ 2 * ⟪A z v, M₀ v⟫_ℝ) P := by
      rw [show (fun z ↦ 2 * ⟪A z v, M₀ v⟫_ℝ) = fun z ↦ 2 * linMv (A z) from
        funext fun z ↦ congrArg (2 * ·) (congrFun h1 z)]
      exact (linMv.integrable_comp hA_int).const_mul 2
    have hlin_val : ∫ z, 2 * ⟪A z v, M₀ v⟫_ℝ ∂P = 2 * ‖M₀ v‖ ^ 2 := by
      rw [integral_const_mul, h1, linMv.integral_comp_comm hA_int, hA_mean]
      dsimp [linMv]; rw [real_inner_self_eq_norm_sq]
    have hdiff_int : Integrable (fun z ↦ ‖A z v‖ ^ 2 - 2 * ⟪A z v, M₀ v⟫_ℝ) P :=
      hint_Av_sq.sub hlin_int
    have hsub_eq : ∫ z, (quadCLM v ∘ fun z ↦ Z₀ z ∘L Z₀ z) z ∂P =
        (∫ z, ‖A z v‖ ^ 2 ∂P) - ‖M₀ v‖ ^ 2 := by
      simp_rw [Function.comp_apply, hquad_Z₀]
      rw [integral_add hdiff_int (integrable_const _), integral_sub hint_Av_sq hlin_int, hlin_val,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    calc ∫ z, (quadCLM v ∘ fun z ↦ Z₀ z ∘L Z₀ z) z ∂P
        = (∫ z, ‖A z v‖ ^ 2 ∂P) - ‖M₀ v‖ ^ 2 := hsub_eq
      _ ≤ ∫ z, ‖A z v‖ ^ 2 ∂P := sub_le_self _ (sq_nonneg _)
      _ ≤ ∫ z, R * quadCLM v (A z) ∂P :=
          integral_mono hint_Av_sq (((quadCLM v).integrable_comp hA_int).const_mul R) hAv_sq
      _ = R * quadCLM v M₀ := by
          rw [integral_const_mul, (quadCLM v).integral_comp_comm hA_int, hA_mean]
      _ = ⟪V v, v⟫_ℝ := by
          dsimp [V]; rw [hquad_apply, smul_apply, real_inner_smul_left, real_inner_comm]
  have hthresh : Real.sqrt (R / (n : ℝ)) + L / (3 * (n : ℝ)) ≤ 1 / 2 := by
    have hu_le : R / (n : ℝ) ≤ 1 / 10 := by
      dsimp [R]; rw [div_div, div_le_iff₀ (by positivity)]; linarith
    have hsqrt_le : Real.sqrt (R / (n : ℝ)) ≤ 1 / 3 :=
      (Real.sqrt_le_sqrt (hu_le.trans (by norm_num : (1 / 10 : ℝ) ≤ (1 / 3) ^ 2))).trans_eq
        (Real.sqrt_sq (by norm_num))
    have hL_le : L / (3 * (n : ℝ)) ≤ 1 / 15 := by
      rw [show L / (3 * (n : ℝ)) = (2 / 3) * (R / (n : ℝ)) by dsimp [L, R]; ring]; linarith
    linarith
  have hbern := operator_bernstein hn_pos hZ_ind hZ_meas hL_pos hR_pos
    (fun i ↦ Filter.Eventually.of_forall fun x ↦ hZ₀_sa (x i)) hZ_mean
    (fun i ↦ Filter.Eventually.of_forall fun x ↦ hZ₀_bdd (x i))
    hV_pos hV_tc (fun i ↦ (hZ_var_eq i).trans_le hZ₀_var_le)
    (fun i ↦ by
      rw [hZ_var_eq]
      exact (norm_le_norm_of_nonneg_le hZ₀_var_nn hZ₀_var_le).trans hV_norm)
    hthresh
  have hsub_compl :
      {x : Fin n → X | goodEventErm H P lam x}ᶜ ⊆
        {x : Fin n → X | (1 / 2 : ℝ) ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i x‖} := by
    intro x hx; by_contra hlt; simp only [Set.mem_ofPred_eq, not_le] at hlt
    have havg : (n : ℝ)⁻¹ • ∑ i : Fin n, Z i x =
        W ∘L ((RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) - S_P) ∘L W := by
      have hsum_Z : ∑ i : Fin n, Z i x =
          W ∘L ((∑ i : Fin n, (RKHS.kerFun H (x i)).comp (RKHS.eval H (x i))) -
            (n : ℝ) • covP) ∘L W := by
        dsimp [Z, Z₀, A]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← map_sum conjW]
        dsimp [conjW, M₀]
        rw [← Nat.cast_smul_eq_nsmul ℝ,
          show (n : ℝ) • (W ∘L covP ∘L W) = W ∘L ((n : ℝ) • covP) ∘L W by
            simp only [comp_smul, smul_comp],
          ← comp_sub, ← sub_comp]
      rw [hsum_Z, ← comp_smul, ← smul_comp, smul_sub, ← RKHS.empiricalCovOp_def,
        inv_smul_smul₀ hn_real.ne']
      congr 2; dsimp [S_P]; abel
    have hB_sa : IsSelfAdjoint (RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) :=
      (RKHS.isSelfAdjoint_empiricalCovOp H x).add
        (IsSelfAdjoint.smul (IsSelfAdjoint.all lam) (IsSelfAdjoint.one _))
    have hgood :=
      (opNorm_invSqrt_conj_sub_le_iff hSP_sp hB_sa (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
        (by dsimp [W] at havg; rw [← havg]; exact hlt.le)
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hgood
    exact hx hgood
  have hcompl_le : Pn.real {x | goodEventErm H P lam x}ᶜ ≤
      28 * (κ ^ 2 / lam) * Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) := by
    refine (measureReal_mono hsub_compl).trans (hbern.trans ?_)
    have hpref : 28 * V.operatorTrace / R ≤ 28 * R := by
      rw [div_le_iff₀ hR_pos]; nlinarith [hV_trace]
    have hexp_le :
        Real.exp (-((n : ℝ) * (1 / 2) ^ 2 / 2) / (R + L * (1 / 2) / 3)) ≤
          Real.exp (-(n : ℝ) * lam / (16 * κ ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show R + L * (1 / 2) / 3 = (4 / 3) * (κ ^ 2 / lam) by dsimp [R, L]; ring,
        show -((n : ℝ) * (1 / 2) ^ 2 / 2) / ((4 / 3) * (κ ^ 2 / lam)) =
          -(3 / 32) * ((n : ℝ) * lam / κ ^ 2) by field_simp [hκ_pos.ne', hlam.ne']; ring,
        show -(n : ℝ) * lam / (16 * κ ^ 2) = -(1 / 16) * ((n : ℝ) * lam / κ ^ 2) by ring]
      have hpos_ratio : 0 ≤ (n : ℝ) * lam / κ ^ 2 := by positivity
      linarith
    exact mul_le_mul hpref hexp_le (Real.exp_nonneg _) (by positivity)
  refine ⟨hcompl_le, ?_⟩
  linarith [probReal_compl_eq_one_sub (μ := Pn) (measurableSet_goodEventErm hM P lam n)]

/-- Specialized two-sided empirical covariance event for `(constrainedMercerSystem n,
constrainedSource B)` at `lam = 160 * log n / n`. -/
def constrainedGoodCovEvent (B : ℝ) (n : ℕ) : Set (Fin n → (ℕ → ℝ)) :=
  {x | goodEventErm (MercerSpace (constrainedMercerSystem n)) (constrainedSource B)
    (160 * Real.log n / n) x}

/-- Definitional characterization of `constrainedGoodCovEvent`. -/
theorem constrainedGoodCovEvent_def (B : ℝ) (n : ℕ) :
    constrainedGoodCovEvent B n =
      {x | goodEventErm (MercerSpace (constrainedMercerSystem n)) (constrainedSource B)
        (160 * Real.log n / n) x} := by rfl

/-- Measurability of `constrainedGoodCovEvent B n`. -/
theorem measurableSet_constrainedGoodCovEvent (B : ℝ) (n : ℕ) :
    MeasurableSet (constrainedGoodCovEvent B n) :=
  measurableSet_goodEventErm (mercerRKHS_mercerSpace (constrainedMercerSystem n))
    (constrainedSource B) (160 * Real.log n / n) n

/-- Failure probability bound `(Measure.pi ...).real (constrainedGoodCovEvent B n)ᶜ ≤ 1 / n` for
`1 ≤ B` and `2 ≤ n`. -/
theorem measureReal_constrainedGoodCovEvent_compl_le {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (hn : 2 ≤ n) :
    (Measure.pi fun _ : Fin n ↦ constrainedSource B).real (constrainedGoodCovEvent B n)ᶜ ≤
      1 / (n : ℝ) := by
  have _ : IsProbabilityMeasure (constrainedSource B) := isProbabilityMeasure_constrainedSource hB
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2_le_n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hhalf_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    simpa using Real.log_le_log (Real.exp_pos _) hexp_half
  have hhalf_log : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    hhalf_log2.trans (Real.log_le_log zero_lt_two h2_le_n)
  let lam : ℝ := 160 * Real.log (n : ℝ) / (n : ℝ)
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hn_lam : 10 * (Real.sqrt 2) ^ 2 ≤ (n : ℝ) * lam := by
    rw [Real.sq_sqrt zero_le_two]; dsimp [lam]; rw [mul_div_cancel₀ _ hn_pos.ne']; linarith
  have hmain := (measureReal_goodEventErm_ge (P := constrainedSource B)
    (mercerRKHS_mercerSpace (constrainedMercerSystem n))
    (isKappaBoundedKernel_constrained n) hlam hn_lam).1
  rw [Real.sq_sqrt zero_le_two] at hmain
  have hexp : Real.exp (-(n : ℝ) * lam / (16 * 2)) = 1 / (n : ℝ) ^ 5 := by
    have harg : -(n : ℝ) * lam / (16 * 2) = -((5 : ℕ) * Real.log (n : ℝ)) := by
      dsimp [lam]; field_simp [hn_pos.ne']; ring
    rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
  have hpref : 28 * (2 / lam) ≤ (7 / 10 : ℝ) * (n : ℝ) := by
    have h1 : 28 * (2 / lam) = 7 * (n : ℝ) / (20 * Real.log (n : ℝ)) := by
      dsimp [lam]; field_simp [hn_pos.ne', (by linarith : 0 < Real.log (n : ℝ)).ne']; ring
    rw [h1, div_le_iff₀ (by positivity)]; nlinarith
  have hbound : 28 * (2 / lam) * Real.exp (-(n : ℝ) * lam / (16 * 2)) ≤ 1 / (n : ℝ) := by
    rw [hexp]
    calc 28 * (2 / lam) * (1 / (n : ℝ) ^ 5)
        ≤ ((7 / 10 : ℝ) * (n : ℝ)) * (1 / (n : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_right hpref (by positivity)
      _ ≤ (1 * (n : ℝ)) * (1 / (n : ℝ) ^ 5) := by gcongr; norm_num
      _ = (n : ℝ) / (n : ℝ) ^ 5 := by ring
      _ ≤ 1 / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hn_pos]
          have h2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
          nlinarith [sq (n : ℝ)]
  exact hmain.trans hbound

private lemma constrainedGoodCovEvent_quad_bounds {B : ℝ} (hB : 1 ≤ B) {n : ℕ}
    {x : Fin n → ℕ → ℝ} (hx : x ∈ constrainedGoodCovEvent B n)
    {f : MercerSpace (constrainedMercerSystem n)} (hf : ‖f‖ ≤ 2) :
    let Q := (1 / B) *
        (mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f 0) ^ 2 +
      ∑ j ∈ Finset.Ico 1 n,
        (mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f j) ^ 2
    let lam := 160 * Real.log (n : ℝ) / (n : ℝ)
    (2 : ℝ)⁻¹ * (Q + lam * ‖f‖ ^ 2) ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (f (x i)) ^ 2 + lam * ‖f‖ ^ 2 ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, (f (x i)) ^ 2 + lam * ‖f‖ ^ 2 ≤
        (3 / 2 : ℝ) * (Q + lam * ‖f‖ ^ 2) ∧
      0 ≤ lam ∧ ‖f‖ ^ 2 ≤ 4 := by
  have _ : IsProbabilityMeasure (constrainedSource B) := isProbabilityMeasure_constrainedSource hB
  let H := MercerSpace (constrainedMercerSystem n)
  let P := constrainedSource B
  let lam : ℝ := 160 * Real.log (n : ℝ) / (n : ℝ)
  have hlam_nn : 0 ≤ lam := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [lam]
    · have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg this
      dsimp [lam]; positivity
  have hint_cov := (mercerRKHS_mercerSpace
    (constrainedMercerSystem n)).integrable_rankOne_kerFun_of_isKappaBoundedKernel
    (P := P) (isKappaBoundedKernel_constrained n)
  have hS_sa : IsSelfAdjoint (RKHS.covOp H P + lam • (1 : H →L[ℝ] H)) :=
    (RKHS.isSelfAdjoint_covOp H hint_cov).add (IsSelfAdjoint.smul (IsSelfAdjoint.all _)
      (IsSelfAdjoint.one _))
  have hB_sa : IsSelfAdjoint (RKHS.empiricalCovOp H x + lam • (1 : H →L[ℝ] H)) :=
    (RKHS.isSelfAdjoint_empiricalCovOp H x).add
      (IsSelfAdjoint.smul (IsSelfAdjoint.all _) (IsSelfAdjoint.one _))
  have hlo := (loewner_le_iff_forall_inner' (IsSelfAdjoint.smul (IsSelfAdjoint.all _) hS_sa)
    hB_sa).mp hx.1 f
  have hhi := (loewner_le_iff_forall_inner' hB_sa
    (IsSelfAdjoint.smul (IsSelfAdjoint.all _) hS_sa)).mp hx.2 f
  rw [smul_apply, real_inner_smul_left, inner_empiricalCovOp_add_smul] at hlo hhi
  simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hlo hhi
  rw [inner_covOp_constrainedSource hB f] at hlo hhi
  exact ⟨hlo, hhi, hlam_nn, by nlinarith [norm_nonneg f]⟩

/-- Upper empirical quadratic-form bound on `constrainedGoodCovEvent B n` for RKHS functions
`‖f‖ ≤ 2`. -/
theorem constrainedGoodCovEvent_empirical_sq_le {B : ℝ} (hB : 1 ≤ B) {n : ℕ}
    {x : Fin n → ℕ → ℝ} (hx : x ∈ constrainedGoodCovEvent B n)
    {f : MercerSpace (constrainedMercerSystem n)} (hf : ‖f‖ ≤ 2) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (f (x i)) ^ 2 ≤
      (3 / 2 : ℝ) * ((1 / B) *
          (mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f 0) ^ 2 +
        ∑ j ∈ Finset.Ico 1 n,
          (mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f j) ^ 2) +
        2 * (160 * Real.log (n : ℝ) / (n : ℝ)) := by
  obtain ⟨_, hhi, hlam_nn, hf_sq⟩ := constrainedGoodCovEvent_quad_bounds hB hx hf; nlinarith

/-- Lower empirical quadratic-form bound on `constrainedGoodCovEvent B n` for RKHS functions
`‖f‖ ≤ 2`. -/
theorem constrainedGoodCovEvent_le_empirical_sq {B : ℝ} (hB : 1 ≤ B) {n : ℕ}
    {x : Fin n → ℕ → ℝ} (hx : x ∈ constrainedGoodCovEvent B n)
    {f : MercerSpace (constrainedMercerSystem n)} (hf : ‖f‖ ≤ 2) :
    (1 / 2 : ℝ) * ((1 / B) *
          (mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f 0) ^ 2 +
        ∑ j ∈ Finset.Ico 1 n,
          (mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f j) ^ 2) -
        2 * (160 * Real.log (n : ℝ) / (n : ℝ)) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (f (x i)) ^ 2 := by
  obtain ⟨hlo, _, hlam_nn, hf_sq⟩ := constrainedGoodCovEvent_quad_bounds hB hx hf; nlinarith

end

end Papers.arxiv_2205_02986
