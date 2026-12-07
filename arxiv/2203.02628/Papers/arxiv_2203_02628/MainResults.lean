module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, John Paul Clarke, Siva Theja
   Maguluri, "Target Network and Truncation Overcome The Deadly Triad in $Q$-Learning",
   arXiv:2203.02628 (v2), https://arxiv.org/abs/2203.02628. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2203_02628.MainTheorem
public import Papers.arxiv_2203_02628.Examples
public import Papers.arxiv_2203_02628.RelatedLiterature
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import Mathlib.Tactic

/-!
# Complete-Basis Sample Complexity, TPBE Fixed Points, and Joint Instantiations

Proposition 4.1, Appendix D.1 TPBE fixed-point existence
via Brouwer's fixed-point theorem, and joint instantiations on Baird's MDP and Chen's
incomplete-basis MDP for `arXiv:2203.02628v2`, under standard Lean axioms.

## Main declarations and source correspondence
* Section 4.2, Proposition 4.1: `rescaledUntruncStepOp`,
  `alg2InnerIter_eq_smul_rescaled`, `alg2_inner_complete_basis_expect_bound`,
  `alg2_complete_basis_finite_sample_bound`, `prop_alg2_complete_basis_sample_complexity`.
* Appendix D.1: `continuous_truncProjBellmanOp`,
  `exists_fixedPoint_truncProjBellmanOp`.
* Sections 4.2–4.3 & Appendix A: `baird_joint_instantiation`,
  `chenExample_incomplete_basis_instantiation`.
-/
public section
open scoped BigOperators Matrix Topology
noncomputable section
namespace Papers.arxiv_2203_02628
open ProbabilityTheory
local notation "E" d:max => EuclideanSpace ℝ (Fin d)
variable {S A : Type*}
local notation "Y_tr" => S × A × S
/-! ### Part 1: Proposition 4.1 — Complete-Basis Untruncated Target-Network QLFA -/
section
variable [Fintype S] [Fintype A] [Nonempty A]
/-- Rescaled untruncated inner-loop SA operator $M^{-1} F_{\mathrm{TN}}(M\theta, y)$. -/
def rescaledUntruncStepOp {d : ℕ} (R : S × A → ℝ) (γ : ℝ) (Φ : Matrix (S × A) (Fin d) ℝ)
    (θHat θ : E d) (y : Y_tr) : E d := (1 + γ * ‖linApprox Φ θHat‖)⁻¹ •
  untruncInnerStepOp R γ Φ θHat ((1 + γ * ‖linApprox Φ θHat‖) • θ) y
/-- Function-level defining equation for `rescaledUntruncStepOp`. -/
theorem rescaledUntruncStepOp_def {d : ℕ} (R : S × A → ℝ) (γ : ℝ)
    (Φ : Matrix (S × A) (Fin d) ℝ) (θHat : E d) :
    rescaledUntruncStepOp R γ Φ θHat = fun θ y ↦ (1 + γ * ‖linApprox Φ θHat‖)⁻¹ •
      untruncInnerStepOp R γ Φ θHat ((1 + γ * ‖linApprox Φ θHat‖) • θ) y := by rfl
/-- Evaluation equation for `rescaledUntruncStepOp`. -/
@[simp, grind =] theorem rescaledUntruncStepOp_apply {d : ℕ} (R : S × A → ℝ) (γ : ℝ)
    (Φ : Matrix (S × A) (Fin d) ℝ) (θHat θ : E d) (y : Y_tr) :
    rescaledUntruncStepOp R γ Φ θHat θ y = (1 + γ * ‖linApprox Φ θHat‖)⁻¹ •
      untruncInnerStepOp R γ Φ θHat ((1 + γ * ‖linApprox Φ θHat‖) • θ) y := by rfl
/-- Homogeneous rescaling identity relating `alg2InnerIter` to `markovSAIter`. -/
theorem alg2InnerIter_eq_smul_rescaled {d : ℕ} (R : S × A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (Φ : Matrix (S × A) (Fin d) ℝ) (θHat : E d) (α : ℝ) (k : ℕ) (h : Fin k → Y_tr) :
    alg2InnerIter R γ Φ θHat (fun _ ↦ α) 0 k h = (1 + γ * ‖linApprox Φ θHat‖) •
      markovSAIter (rescaledUntruncStepOp R γ Φ θHat) α 0 k h := by
  rw [alg2InnerIter_const_eq_markovSAIter]; induction k with
  | zero => simp [markovSAIter_zero]
  | succ k ih => rw [markovSAIter_succ, markovSAIter_succ, ih (Fin.init h),
      rescaledUntruncStepOp_apply, smul_add, smul_smul, smul_smul, mul_right_comm,
      mul_inv_cancel₀ (by positivity), one_mul]
private lemma mul_le_one' {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans hb₁
private lemma one_sub_rpow_le_inv' {x m u : ℝ} (hx : 0 ≤ 1 - x) (hm : 0 ≤ m) (hu : 0 < u)
    (hMm : Real.log u ≤ x * m) : (1 - x) ^ m ≤ 1 / u :=
  ((Real.rpow_le_rpow hx (Real.one_sub_le_exp_neg x) hm).trans_eq (Real.exp_mul _ _).symm).trans
    ((Real.exp_le_exp.mpr (by linarith only [hMm] : -x * m ≤ -Real.log u)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log hu, one_div]))
private lemma norm_rescaledUntruncStepOp_sub_le {d : ℕ} (R : S × A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsNormalizedFeature Φ) (θHat θ₁ θ₂ : E d) (y : Y_tr) :
    ‖rescaledUntruncStepOp R γ Φ θHat θ₁ y - rescaledUntruncStepOp R γ Φ θHat θ₂ y‖ ≤
      1 * ‖θ₁ - θ₂‖ := by
  let v := featureVec Φ (y.1, y.2.1); have hfv := norm_featureVec_le_one hΦ (y.1, y.2.1)
  have hd : rescaledUntruncStepOp R γ Φ θHat θ₁ y - rescaledUntruncStepOp R γ Φ θHat θ₂ y =
      (inner ℝ v (θ₂ - θ₁)) • v := by
    simp only [rescaledUntruncStepOp_apply, untruncInnerStepOp_apply, ← sub_smul, v,
      linApprox_apply_eq_inner, inner_smul_right, inner_sub_right, smul_smul]
    congr 1; field_simp [(by positivity : 1 + γ * ‖linApprox Φ θHat‖ ≠ 0)]; ring
  rw [hd, norm_smul, Real.norm_eq_abs, one_mul, norm_sub_rev]
  exact (mul_le_mul (abs_real_inner_le_norm _ _) hfv (norm_nonneg _) (by positivity)).trans
    (by rw [mul_one]; exact mul_le_of_le_one_left (norm_nonneg _) hfv)
private lemma norm_rescaledUntruncStepOp_zero_le {d : ℕ} {R : S × A → ℝ} (hR : IsBoundedReward R)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsNormalizedFeature Φ)
    (θHat : E d) (y : Y_tr) : ‖rescaledUntruncStepOp R γ Φ θHat 0 y‖ ≤ 1 := by
  have hM : 0 < 1 + γ * ‖linApprox Φ θHat‖ := by positivity
  rw [rescaledUntruncStepOp_apply, smul_zero, untruncInnerStepOp_apply, linApprox_zero,
    Pi.zero_apply, sub_zero, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr hM)]
  exact mul_le_one' ((inv_mul_le_one₀ hM).mpr ((abs_add_le _ _).trans (add_le_add
    (hR.abs_le_one _) (by rw [abs_mul, abs_of_nonneg hγ₀]
                          exact mul_le_mul_of_nonneg_left (abs_maxActionQ_le _ _) hγ₀))))
    (norm_nonneg _) (norm_featureVec_le_one hΦ _)
private lemma meanSAOperator_rescaled_eq {d : ℕ} {P : A → Matrix S S ℝ} (hP : IsMDPTransition P)
    (R : S × A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (Φ : Matrix (S × A) (Fin d) ℝ) (μ : S → ℝ)
    (π_b : Matrix S A ℝ) (θHat θ : E d) :
    meanSAOperator (tripleInitialDist P π_b μ) (rescaledUntruncStepOp R γ Φ θHat) θ =
      -gramOp Φ μ π_b θ + (1 + γ * ‖linApprox Φ θHat‖)⁻¹ •
        gramRhs Φ μ π_b (bellmanOp P R γ (linApprox Φ θHat)) := by
  set M := 1 + γ * ‖linApprox Φ θHat‖
  have h1 : meanSAOperator (tripleInitialDist P π_b μ) (rescaledUntruncStepOp R γ Φ θHat) θ =
      M⁻¹ • meanSAOperator (tripleInitialDist P π_b μ) (untruncInnerStepOp R γ Φ θHat) (M • θ)
      := by
    simp only [meanSAOperator_apply, rescaledUntruncStepOp_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm ..
  rw [h1, meanSAOperator_untruncInnerStepOp hP, smul_add, smul_neg, WithLp.ofLp_injective 2
    (by simp [gramOp_ofLp, Matrix.mulVec_smul] : (gramOp Φ μ π_b (M • θ)).ofLp =
      (M • gramOp Φ μ π_b θ).ofLp), smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
end
private lemma saWeight_pos_and_sum' [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
    {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ} (hP : IsMDPTransition P)
    (hMC : IsBehaviorPolicyMC P π_b) : (∀ sa, 0 < saStationaryWeight (stationaryDist P π_b hP
      hMC) π_b sa) ∧ ∑ sa, saStationaryWeight (stationaryDist P π_b hP hMC) π_b sa = 1 :=
  ⟨fun sa ↦ saStationaryWeight_pos (stationaryDist_pos hP hMC) hMC.pos sa,
    (isProbDist_saStationaryWeight (isProbDist_stationaryDist hP hMC)
      hMC.isStochasticMatrix).sum_eq_one⟩
/-- Finite-sample inner-loop $\ell_\infty$-error bound for complete-basis untruncated QLFA. -/
theorem alg2_inner_complete_basis_expect_bound [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [Nonempty A] {d : ℕ} [NeZero d] (hd : d = Fintype.card S * Fintype.card A)
    {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ} {Φ : Matrix (S × A) (Fin d) ℝ}
    {π_b : Matrix S A ℝ} (hP : IsMDPTransition P) (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ)
    (hRank : HasFullColumnRank Φ) (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b)
    {ν_init : Y_tr → ℝ} (hν_init : IsProbDist ν_init) (θHat : E d) {α : ℝ} (hα_pos : 0 < α)
    (hStep : α * ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ) ≤
      lambdaMin Φ (stationaryDist P π_b hP hMC) π_b / 130)
    {k : ℕ} (hk : stateMixingTime P π_b hP hMC α + 1 ≤ k) :
    let μ := stationaryDist P π_b hP hMC; let lamMin := lambdaMin Φ μ π_b
    let t_α := stateMixingTime P π_b hP hMC α
    markovHistoryExpect (tripleTransitionMatrix P π_b) ν_init k (fun h ↦ ‖linApprox Φ
      (alg2InnerIter R γ Φ θHat (fun _ ↦ α) 0 k h) - bellmanOp P R γ (linApprox Φ θHat)‖) ≤
      (2 * (1 - lamMin * α) ^ (((k - (t_α + 1) : ℕ) : ℝ) / 2) / √lamMin +
        24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / lamMin) * (1 + γ * ‖linApprox Φ θHat‖) := by
  classical
  intro μ lamMin t_α; rcases saWeight_pos_and_sum' hP hMC with ⟨hW, hsum⟩
  let P_tr := tripleTransitionMatrix P π_b; set M := 1 + γ * ‖linApprox Φ θHat‖
  have hP_tr := isStochasticMatrix_tripleTransitionMatrix hP hMC.isStochasticMatrix
  have hLp : 0 < lamMin := lambdaMin_pos hRank hW; have hsL := Real.sqrt_pos.mpr hLp
  have hLl : lamMin ≤ 1 := lambdaMin_le_one hΦ (fun sa ↦ (hW sa).le) hsum
  have hMp : 0 < M := by positivity
  set θStar : E d := M⁻¹ • projectedBellmanOp P R γ Φ μ π_b θHat
  have hG2 : gramOp Φ μ π_b θStar =
      M⁻¹ • gramRhs Φ μ π_b (bellmanOp P R γ (linApprox Φ θHat)) := by
    rw [show gramOp Φ μ π_b θStar = M⁻¹ • gramOp Φ μ π_b (projectedBellmanOp P R γ Φ μ π_b θHat)
      from WithLp.ofLp_injective 2 (by simp [θStar, gramOp_ofLp, Matrix.mulVec_smul]),
      projectedBellmanOp_def, gramOp_projParam hRank hW]
  have hMSE := markovSA_mse_bound_of_mixing_horizon hP_tr (isProbDist_tripleStationaryDist hP hMC)
    hν_init 0 zero_lt_one zero_lt_one (norm_rescaledUntruncStepOp_sub_le R hγ₀ hΦ θHat)
    (norm_rescaledUntruncStepOp_zero_le hR hγ₀ hΦ θHat) hLp (by rw [tripleStationaryDist_def,
      meanSAOperator_rescaled_eq hP R hγ₀, hG2, neg_add_cancel]) (fun θ ↦ by
      rw [tripleStationaryDist_def, meanSAOperator_rescaled_eq hP R hγ₀, ← hG2, show -gramOp Φ μ
        π_b θ + gramOp Φ μ π_b θStar = -gramOp Φ μ π_b (θ - θStar) from WithLp.ofLp_injective 2
        (by simp [gramOp_ofLp, Matrix.mulVec_sub]; abel_nf), inner_neg_right, neg_mul]
      exact neg_le_neg (lambdaMin_mul_norm_sq_le_inner Φ μ π_b _)) (Nat.le_add_left 1 t_α)
    (maxTvDist_tripleTransitionMatrix_stateMixingTime_succ_le hP hMC hα_pos) hα_pos
    (le_max_right 1 1) (by simpa only [max_self, one_pow, mul_one] using hStep) hk
  have hBell : ‖bellmanOp P R γ (linApprox Φ θHat)‖ ≤ M := by
    have h0 := norm_bellmanOp_sub_le (R := R) hP hγ₀ (linApprox Φ θHat) 0
    rw [show bellmanOp P R γ 0 = R from by ext; simp, sub_zero] at h0
    linarith only [sub_add_cancel (bellmanOp P R γ (linApprox Φ θHat)) R ▸ norm_add_le _ R,
      h0, norm_le_one_of_isBoundedReward hR]
  have hθStar : ‖θStar‖ ≤ 1 / √lamMin := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMp), projectedBellmanOp_def]
    exact ((mul_le_mul_of_nonneg_left ((norm_projParam_le hRank hW hsum _).trans
      (div_le_div_of_nonneg_right hBell hsL.le)) (by positivity)).trans_eq
      (by dsimp only [lamMin, μ]; rw [← mul_div_assoc, inv_mul_cancel₀ hMp.ne']))
  have hsq2 : (‖θStar‖ + 1) ^ 2 ≤ 4 / lamMin := (pow_le_pow_left₀ (by positivity)
    ((add_le_add hθStar ((one_le_div hsL).mpr (Real.sqrt_le_one.mpr hLl))).trans_eq (by ring) :
      _ ≤ 2 / √lamMin) 2).trans_eq (by rw [div_pow, Real.sq_sqrt hLp.le]; norm_num)
  have h1m : 0 ≤ 1 - lamMin * α := by
    nlinarith only [hLl, hα_pos, hStep,
      le_mul_of_one_le_right hα_pos.le (Nat.one_le_cast.mpr (Nat.le_add_left 1 t_α))]
  let T1 := 2 * (1 - lamMin * α) ^ (((k - (t_α + 1) : ℕ) : ℝ) / 2) / √lamMin
  let T2 := 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / lamMin
  have hT1 : (‖0 - θStar‖ + 1) ^ 2 * (1 - lamMin * α) ^ (k - (t_α + 1)) ≤ T1 ^ 2 := by
    rw [zero_sub, norm_neg]; exact (mul_le_mul_of_nonneg_right hsq2 (pow_nonneg h1m _)).trans_eq
      (by dsimp [T1]; rw [div_pow, mul_pow, Real.sq_sqrt hLp.le, ← Real.rpow_natCast
        ((1 - lamMin * α) ^ _) 2, ← Real.rpow_mul h1m]; norm_num [Nat.cast_ofNat]; ring)
  have hT2 : 130 * (1 * ‖θStar‖ + 1) ^ 2 * (α * ((t_α + 1 : ℕ) : ℝ) / lamMin) ≤ T2 ^ 2 := by
    rw [one_mul]; exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hsq2
      (by norm_num)).trans ((mul_div_assoc (130 : ℝ) 4 lamMin).symm.trans_le
        (div_le_div_of_nonneg_right (by norm_num : (130 : ℝ) * 4 ≤ 24 ^ 2) hLp.le)))
      (by positivity)).trans_eq (by dsimp [T2]; rw [div_pow, mul_pow,
        Real.sq_sqrt (by positivity)]; field_simp [hLp.ne'])
  have hT1_nn : 0 ≤ T1 := div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg h1m _)) hsL.le
  have hT2_nn : 0 ≤ T2 := by positivity
  simp only [norm_zero, zero_add] at hMSE
  have hSq := (markovHistoryExpect_le_sqrt_sq hP_tr hν_init k (fun h ↦ ‖markovSAIter
    (rescaledUntruncStepOp R γ Φ θHat) α 0 k h - θStar‖)).trans ((Real.sqrt_le_sqrt (hMSE.trans
    ((add_le_add hT1 hT2).trans (by nlinarith only [mul_nonneg hT1_nn hT2_nn] :
      T1 ^ 2 + T2 ^ 2 ≤ (T1 + T2) ^ 2)))).trans_eq (Real.sqrt_sq (add_nonneg hT1_nn hT2_nn)))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hSq hMp.le).trans_eq (mul_comm _ _))
  rw [← markovHistoryExpect_const_mul]; refine markovHistoryExpect_mono hP_tr hν_init fun h ↦ ?_
  rw [alg2InnerIter_eq_smul_rescaled R hγ₀ Φ θHat α k h, ←
    linApprox_projectedBellmanOp_of_surjective hRank hW (surjective_linApprox_of_card_eq hd hRank)
    θHat, show projectedBellmanOp P R γ Φ μ π_b θHat = M • θStar from by
      dsimp [θStar]; rw [smul_smul, mul_inv_cancel₀ hMp.ne', one_smul],
    linApprox_smul, linApprox_smul, ← smul_sub, ← linApprox_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos hMp]
  exact mul_le_mul_of_nonneg_left (norm_linApprox_le_norm hΦ _) hMp.le
/-- Outer-loop finite-sample $\ell_\infty$-error bound for complete-basis untruncated QLFA. -/
theorem alg2_complete_basis_finite_sample_bound [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [Nonempty A] {d : ℕ} [NeZero d] (hd : d = Fintype.card S * Fintype.card A)
    {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ} {Φ : Matrix (S × A) (Fin d) ℝ}
    {π_b : Matrix S A ℝ} {μ₀ : S → ℝ} (hP : IsMDPTransition P) (hR : IsBoundedReward R)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hRank : HasFullColumnRank Φ) (hΦ : IsNormalizedFeature Φ)
    (hMC : IsBehaviorPolicyMC P π_b) (hμ₀ : IsProbDist μ₀) {α : ℝ} (hα_pos : 0 < α)
    (hStep : α * ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ) ≤
      lambdaMin Φ (stationaryDist P π_b hP hMC) π_b / 130)
    {K : ℕ} (hK : stateMixingTime P π_b hP hMC α + 1 ≤ K)
    (hδ : 2 * (1 - lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * α) ^
        (((K - (stateMixingTime P π_b hP hMC α + 1) : ℕ) : ℝ) / 2) /
        √(lambdaMin Φ (stationaryDist P π_b hP hMC) π_b) +
      24 * √(α * ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ)) /
        lambdaMin Φ (stationaryDist P π_b hP hMC) π_b ≤ (1 - γ) / 2) (T : ℕ) :
    let μ := stationaryDist P π_b hP hMC; let lamMin := lambdaMin Φ μ π_b
    let t_α := stateMixingTime P π_b hP hMC α
    let δ_K := 2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / √lamMin +
      24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / lamMin
    markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀) (K * T)
        (fun h ↦ ‖linApprox Φ (alg2TargetIter R γ Φ (fun _ ↦ α) 0 K T h) -
          optimalQ P R γ hP hγ₀ hγ₁‖) ≤
      ((1 + γ) / 2) ^ T * ‖optimalQ P R γ hP hγ₀ hγ₁‖ + 2 * δ_K / (1 - γ) ^ 2 := by
  classical
  intro μ lamMin t_α δ_K; let P_tr := tripleTransitionMatrix P π_b
  let ν₀ := tripleInitialDist P π_b μ₀; let Qstar := optimalQ P R γ hP hγ₀ hγ₁
  let θ_t (t : ℕ) := alg2TargetIter R γ Φ (fun _ ↦ α) 0 K t
  let hP_tr := isStochasticMatrix_tripleTransitionMatrix hP hMC.isStochasticMatrix
  let hν₀ := isProbDist_tripleInitialDist hP hMC.isStochasticMatrix hμ₀
  let Q_t (t : ℕ) (h : Fin (K * t) → Y_tr) := linApprox Φ (θ_t t h)
  let E_err (t : ℕ) := markovHistoryExpect P_tr ν₀ (K * t) (fun h ↦ ‖Q_t t h - Qstar‖)
  rcases saWeight_pos_and_sum' hP hMC with ⟨hW, hsum⟩
  have h1m : 0 ≤ 1 - lamMin * α := by
    nlinarith only [lambdaMin_le_one hΦ (fun s ↦ (hW s).le) hsum, hα_pos, hStep,
      le_mul_of_one_le_right hα_pos.le (Nat.one_le_cast.mpr (Nat.le_add_left 1 t_α))]
  have hδ_nn : 0 ≤ δ_K := add_nonneg (div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg h1m _))
    (Real.sqrt_nonneg _)) (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (lambdaMin_pos hRank hW).le)
  change E_err T ≤ ((1 + γ) / 2) ^ T * ‖Qstar‖ + 2 * δ_K / (1 - γ) ^ 2; induction T with
  | zero => dsimp [E_err, Q_t, θ_t]; rw [markovHistoryExpect_zero hν₀]
            simp only [alg2TargetIter_zero, linApprox_zero, zero_sub, norm_neg, pow_zero, one_mul]
            exact le_add_of_nonneg_right (div_nonneg (mul_nonneg zero_le_two hδ_nn) (sq_nonneg _))
  | succ t ih =>
    let inErr (h₀ : Fin (K * t) → Y_tr) (h₁ : Fin K → Y_tr) := ‖linApprox Φ
      (alg2InnerIter R γ Φ (θ_t t h₀) (fun _ ↦ α) 0 K h₁) - bellmanOp P R γ (Q_t t h₀)‖
    have hinner : markovHistoryExpect P_tr ν₀ (K * t + K) (fun h ↦
        inErr (takePrefix h) (dropPrefix h)) ≤ δ_K * γ * E_err t + δ_K / (1 - γ) := by
      rw [markovHistoryExpect_split P_tr ν₀ (K * t) K inErr]
      refine (markovChainExpect_mono hP_tr hν₀ (k := K * t) (g₂ := fun h₀ _ ↦ δ_K * γ *
        ‖Q_t t h₀ - Qstar‖ + δ_K / (1 - γ)) fun h₀ y_n ↦ ?_).trans_eq (by rw [←
          markovHistoryExpect_apply, markovHistoryExpect_add, markovHistoryExpect_const_mul,
          markovHistoryExpect_const hP_tr hν₀])
      have htri : 1 + γ * ‖Q_t t h₀‖ ≤ γ * ‖Q_t t h₀ - Qstar‖ + 1 / (1 - γ) := by
        linarith only [mul_le_mul_of_nonneg_left (sub_add_cancel (Q_t t h₀) Qstar ▸
          norm_add_le _ Qstar) hγ₀, mul_le_mul_of_nonneg_left
          (norm_optimalQ_le_truncRadius hP hR hγ₀ hγ₁) hγ₀, one_add_mul_truncRadius hγ₁,
          truncRadius_def γ]
      exact (alg2_inner_complete_basis_expect_bound hd hP hR hγ₀ hRank hΦ hMC (isProbDist_single
        y_n) (θ_t t h₀) hα_pos hStep hK).trans ((mul_le_mul_of_nonneg_left htri hδ_nn).trans_eq
        (by ring))
    have hm : E_err (t + 1) ≤ markovHistoryExpect P_tr ν₀ (K * t + K)
        (fun h ↦ inErr (takePrefix h) (dropPrefix h)) + γ * E_err t := by
      refine (markovHistoryExpect_mono hP_tr hν₀ (φ₂ := fun h ↦
          inErr (takePrefix h) (dropPrefix h) + γ * ‖Q_t t (takePrefix h) - Qstar‖) fun h ↦ ?_
        ).trans_eq (by rw [markovHistoryExpect_add, markovHistoryExpect_const_mul,
          markovHistoryExpect_takePrefix hP_tr ν₀ (K * t) K (fun h₀ ↦ ‖Q_t t h₀ - Qstar‖)])
      have hQeq : bellmanOp P R γ Qstar = Qstar := bellmanOp_optimalQ hP hγ₀ hγ₁
      have h1 := norm_sub_le_norm_sub_add_norm_sub (Q_t (t + 1) h)
        (bellmanOp P R γ (Q_t t (takePrefix h))) Qstar
      nth_rw 2 [← hQeq] at h1; simpa only [Q_t, θ_t, alg2TargetIter_succ, inErr] using
        h1.trans (add_le_add le_rfl (norm_bellmanOp_sub_le hP hγ₀ _ _))
    have he_nn : 0 ≤ E_err t := (markovHistoryExpect_const hP_tr hν₀ 0 (K * t)).symm.trans_le
      (markovHistoryExpect_mono hP_tr hν₀ fun _ ↦ norm_nonneg _)
    have hc := mul_le_mul_of_nonneg_right (by dsimp [δ_K] at hδ ⊢; nlinarith only [hγ₀, hγ₁, hδ] :
      δ_K * γ + γ ≤ (1 + γ) / 2) he_nn
    refine (by linarith only [hm, hinner, hc, add_mul (δ_K * γ) γ (E_err t)] :
        E_err (t + 1) ≤ ((1 + γ) / 2) * E_err t + δ_K / (1 - γ)).trans
      ((add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) le_rfl).trans_eq
        (by rw [pow_succ' ((1 + γ) / 2) t]; field_simp [(sub_pos.mpr hγ₁).ne']; ring))
private lemma log_div_le_mul' {A B x : ℝ} (hA : 0 < A) (hB : 0 < B) (hx₀ : 0 < x) (hx₁ : x ≤ 1) :
    Real.log (A / (B * x)) ≤ (max (Real.log (A / B)) 0 + 1) * (1 + Real.log (1 / x)) := by
  rw [← div_div, show A / B / x = (A / B) * (1 / x) by ring, Real.log_mul (div_pos hA hB).ne'
    (one_div_pos.mpr hx₀).ne']; nlinarith only [le_max_left (Real.log (A / B)) 0,
      le_max_right (Real.log (A / B)) 0, Real.log_nonneg ((one_le_div hx₀).mpr hx₁)]
private lemma complete_basis_sc_of_mixing_bound {lamMin γ C ρ : ℝ} (hLam₀ : 0 < lamMin)
    (hLam₁ : lamMin ≤ 1) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hC : 1 ≤ C) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (t_fn : ℝ → ℕ)
    (ht_le : ∀ {α : ℝ}, 0 < α → t_fn α ≤ Nat.ceil (Real.log (C / α) / Real.log (1 / ρ))) :
    ∃ C_sc > (0 : ℝ), ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ α : ℝ, ∃ K T : ℕ,
      let δ := 2 * (1 - lamMin * α) ^ (((K - (t_fn α + 1) : ℕ) : ℝ) / 2) / √lamMin +
        24 * √(α * ((t_fn α + 1 : ℕ) : ℝ)) / lamMin
      0 < α ∧ α ≤ lamMin * (1 - γ) ^ 2 / 130 ∧ t_fn α + 1 ≤ K ∧
        α * ((t_fn α + 1 : ℕ) : ℝ) ≤ lamMin / 130 ∧ δ ≤ (1 - γ) / 2 ∧
        ((1 + γ) / 2) ^ T * (1 / (1 - γ)) + 2 * δ / (1 - γ) ^ 2 < ε ∧
        ((K * T : ℕ) : ℝ) ≤ C_sc * (1 + Real.log (1 / min ε 1)) ^ 3 / (min ε 1) ^ 2 := by
  let g := 1 - γ; have hg0 : 0 < g := sub_pos.mpr hγ₁; have hg1 : g < 1 := by linarith
  have hsL := Real.sqrt_pos.mpr hLam₀; let r := 1 / Real.log (1 / ρ)
  have hr0 : 0 < r := div_pos one_pos (Real.log_pos (one_lt_one_div hρ.1 hρ.2))
  let c := lamMin ^ 2 * g ^ 4 / (147456 * (1 + r)); have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := (div_lt_one (by positivity)).mpr <| by
    have h4 := pow_le_one₀ (n := 4) hg0.le hg1.le
    nlinarith only [mul_le_one' (pow_le_one₀ (n := 2) hLam₀.le hLam₁) (by positivity) h4, hr0]
  let CL := 2 * (max (Real.log (C / c)) 0 + 1) * r + 2
  let CM := max (Real.log (32 / (√lamMin * g ^ 2))) 0 + 1
  let CT := 2 / g * (max (Real.log (4 / g)) 0 + 1) + 1
  let CK := (1 + r) * CL + 1 + 2 / (lamMin * c) * CL * CM
  refine ⟨CK * CT, by positivity, fun ε hε ↦ ?_⟩
  let e := min ε 1; have he0 : 0 < e := lt_min hε one_pos; have he1 : e ≤ 1 := min_le_right ε 1
  have he2 : e ^ 2 ≤ 1 := pow_le_one₀ (n := 2) he0.le he1
  let a := c * e ^ 2; let L := Real.log (C / a) * r + 2; let α := a / L
  let M := Real.log (32 / (√lamMin * g ^ 2 * e))
  let T := Nat.ceil (2 * Real.log (4 / (g * e)) / g)
  let K := t_fn α + 1 + Nat.ceil (2 * M / (lamMin * α))
  let δ := 2 * (1 - lamMin * α) ^ (((K - (t_fn α + 1) : ℕ) : ℝ) / 2) / √lamMin +
    24 * √(α * ((t_fn α + 1 : ℕ) : ℝ)) / lamMin
  have ha0 : 0 < a := mul_pos hc0 (sq_pos_of_pos he0)
  have ha1 : a < 1 := (mul_le_of_le_one_right hc0.le he2).trans_lt hc1
  have hL2 : 2 ≤ L := by
    have := mul_pos (Real.log_pos ((one_lt_div ha0).mpr (ha1.trans_le hC))) hr0
    dsimp [L]; linarith
  have hL0 : 0 < L := by linarith
  have hα0 : 0 < α := div_pos ha0 hL0
  have hα_le : α ≤ lamMin * g ^ 2 / 130 := (div_le_self ha0.le (by linarith : 1 ≤ L)).trans <|
    (mul_le_of_le_one_right hc0.le he2).trans <| by
      dsimp [c]; refine div_le_div₀ (by positivity) ?_ (by norm_num) (by nlinarith [hr0])
      nlinarith only [mul_le_one' hLam₁ (by positivity) (pow_le_one₀ (n := 2) hg0.le hg1.le),
        mul_nonneg hLam₀.le (sq_nonneg g)]
  have hM0 : 0 < M := Real.log_pos ((one_lt_div (by positivity)).mpr <| by
    linarith only [mul_le_one' (mul_le_one' (Real.sqrt_le_one.mpr hLam₁) (by positivity)
      (pow_le_one₀ (n := 2) hg0.le hg1.le)) he0.le he1])
  have hmix_le : ((t_fn α + 1 : ℕ) : ℝ) ≤ (1 + r) * L := by
    have hlt := (Nat.cast_le (α := ℝ).mpr (ht_le hα0)).trans (Nat.ceil_lt_add_one (div_nonneg
      (Real.log_nonneg ((one_le_div hα0).mpr (((div_le_self ha0.le (by linarith : 1 ≤ L)).trans_lt
        ha1).trans_le hC).le)) (Real.log_pos (one_lt_one_div hρ.1 hρ.2)).le)).le
    have hlog_eq : Real.log (C / α) / Real.log (1 / ρ) + 2 = L + Real.log L * r := by
      rw [show C / α = (C / a) * L by dsimp [α]; field_simp,
        Real.log_mul (div_pos (one_pos.trans_le hC) ha0).ne' hL0.ne']; dsimp [L, r]; ring
    push_cast; nlinarith only [hlt, hlog_eq, Real.log_le_sub_one_of_pos hL0, hr0]
  have hprod : α * ((t_fn α + 1 : ℕ) : ℝ) ≤ (lamMin * g ^ 2 * e / 384) ^ 2 :=
    (mul_le_mul_of_nonneg_left hmix_le hα0.le).trans_eq <| by dsimp [α, a, c]; field_simp; ring
  have hStep : α * ((t_fn α + 1 : ℕ) : ℝ) ≤ lamMin / 130 := hprod.trans <| by
    have hlm := mul_le_one' (mul_le_one' hLam₁ (by positivity)
      (pow_le_one₀ (n := 4) hg0.le hg1.le)) (by positivity) he2
    rw [div_pow, div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hlm, hLam₀]
  have h1m : 0 ≤ 1 - lamMin * α := by
    nlinarith only [hLam₁, hα0, hStep,
      le_mul_of_one_le_right hα0.le (Nat.one_le_cast.mpr (Nat.le_add_left 1 (t_fn α)))]
  have hδ8 : δ ≤ g ^ 2 * e / 8 := by
    have hlog : M ≤ (lamMin * α) * (((K - (t_fn α + 1) : ℕ) : ℝ) / 2) := by
      have hm := mul_le_mul_of_nonneg_left (Nat.le_ceil (2 * M / (lamMin * α)))
        (mul_pos hLam₀ hα0).le; rw [mul_div_cancel₀ _ (mul_pos hLam₀ hα0).ne'] at hm
      dsimp [K]; rw [Nat.add_sub_cancel_left]; linarith
    have hδ1 : 2 * (1 - lamMin * α) ^ (((K - (t_fn α + 1) : ℕ) : ℝ) / 2) / √lamMin ≤
        g ^ 2 * e / 16 := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (one_sub_rpow_le_inv' (x := lamMin * α) h1m (by positivity) (by positivity) hlog)
      zero_le_two) hsL.le).trans_eq (by field_simp [hsL.ne']; ring)
    have hδ2 : 24 * √(α * ((t_fn α + 1 : ℕ) : ℝ)) / lamMin ≤ g ^ 2 * e / 16 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hprod).trans_eq
        (Real.sqrt_sq (by positivity))) (by norm_num)) hLam₀.le).trans_eq
        (by field_simp [hLam₀.ne']; ring)
    exact (add_le_add hδ1 hδ2).trans_eq (by ring)
  have hBound : ((1 + γ) / 2) ^ T * (1 / g) + 2 * δ / g ^ 2 < ε := by
    have hp := one_sub_rpow_le_inv' (x := g / 2) (u := 4 / (g * e)) (by dsimp [g]; linarith)
      (Nat.cast_nonneg T) (by positivity)
      (by linarith [(div_le_iff₀ hg0).mp (Nat.le_ceil (2 * Real.log (4 / (g * e)) / g))])
    rw [show 1 - g / 2 = (1 + γ) / 2 by dsimp [g]; ring, Real.rpow_natCast, one_div,
      inv_div] at hp
    have hE1 : ((1 + γ) / 2) ^ T * (1 / g) ≤ e / 4 :=
      (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq (by field_simp [hg0.ne'])
    have hδE : 2 * δ / g ^ 2 ≤ e / 4 := (div_le_iff₀ (sq_pos_of_pos hg0)).mpr (by linarith [hδ8])
    dsimp [e] at hE1 hδE; linarith only [hE1, hδE, he0, min_le_left ε 1]
  let Le := 1 + Real.log (1 / e)
  have hLe1 : 1 ≤ Le := le_add_of_nonneg_right (Real.log_nonneg ((one_le_div he0).mpr he1))
  have hL_le : L ≤ CL * Le := by
    have hl := log_div_le_mul' (one_pos.trans_le hC) hc0 (sq_pos_of_pos he0) he2
    rw [← one_div_pow, Real.log_pow, Nat.cast_ofNat] at hl; dsimp [L, a, CL]
    nlinarith only [hl, hr0, hLe1, le_max_right (Real.log (C / c)) 0,
      Real.log_nonneg ((one_le_div he0).mpr he1)]
  have hK_le : (K : ℝ) ≤ CK * (Le ^ 2 / e ^ 2) := by
    rw [← mul_div_assoc]; refine (le_div_iff₀ (sq_pos_of_pos he0)).mpr ?_
    have h1 : (K : ℝ) ≤ (1 + r) * L + 1 + 2 * M / (lamMin * α) := by
      dsimp [K]; push_cast at hmix_le ⊢
      linarith only [hmix_le, (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * M / (lamMin * α))).le]
    have hCL0 : 0 ≤ CL := by dsimp [CL]; positivity
    have heq : 2 * M / (lamMin * α) * e ^ 2 = 2 / (lamMin * c) * (L * M) := by
      dsimp [α, a]; field_simp [hLam₀.ne', hc0.ne', he0.ne', hL0.ne']
    have hL_Le2 : L ≤ CL * Le ^ 2 := hL_le.trans (mul_le_mul_of_nonneg_left (by nlinarith [hLe1])
      hCL0)
    have hK1 : ((1 + r) * L + 1) * e ^ 2 ≤ ((1 + r) * CL + 1) * Le ^ 2 :=
      (mul_le_of_le_one_right (by positivity) he2).trans (by nlinarith only [hL_Le2, hLe1, hr0])
    have hLM : L * M ≤ (CL * CM) * Le ^ 2 := (mul_le_mul hL_le (log_div_le_mul' (by positivity)
      (by positivity) he0 he1) hM0.le (by positivity)).trans_eq (by ring)
    have hk1 := mul_le_mul_of_nonneg_right h1 (sq_pos_of_pos he0).le
    have h2c : 0 ≤ 2 / (lamMin * c) := by positivity
    dsimp [CK]; nlinarith only [hk1, heq, hK1, hLM, h2c]
  have hT_le : (T : ℝ) ≤ CT * Le := by
    have hcl := (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg
      ((one_le_div (by positivity)).mpr (by nlinarith only [hg1, he0, he1] : g * e ≤ 4))))
      hg0.le)).le.trans_eq (by ring : 2 * Real.log (4 / (g * e)) / g + 1 =
        2 / g * Real.log (4 / (g * e)) + 1)
    have hl := mul_le_mul_of_nonneg_left (log_div_le_mul' (by norm_num : (0 : ℝ) < 4) hg0 he0 he1)
      (by positivity : 0 ≤ 2 / g); dsimp [CT]; nlinarith only [hcl, hl, hLe1]
  refine ⟨α, K, T, hα0, hα_le, Nat.le_add_right _ _, hStep, ?_, hBound, ?_⟩
  · have hge1 := mul_le_one' hg1.le he0.le he1; dsimp [g] at hδ8 hg0 ⊢
    nlinarith only [hδ8, hge1, hg0]
  · rw [Nat.cast_mul]; exact (mul_le_mul hK_le hT_le (Nat.cast_nonneg T) (by positivity)).trans_eq
      (by dsimp [Le, e]; ring)
/-- Geometric-mixing sample complexity bound for untruncated target-network QLFA under a complete
basis. -/
theorem alg2_complete_basis_sample_complexity_of_mixing [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [Nonempty A] {d : ℕ} [NeZero d] (hd : d = Fintype.card S * Fintype.card A)
    {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ} {Φ : Matrix (S × A) (Fin d) ℝ}
    {π_b : Matrix S A ℝ} {μ₀ : S → ℝ} (hP : IsMDPTransition P) (hR : IsBoundedReward R)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hRank : HasFullColumnRank Φ) (hΦ : IsNormalizedFeature Φ)
    (hMC : IsBehaviorPolicyMC P π_b) (hμ₀ : IsProbDist μ₀) {C ρ : ℝ} (hC : 1 ≤ C)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hGeom : ∀ k : ℕ,
      (inducedStateMatrix P π_b).maxTvDist (stationaryDist P π_b hP hMC) k ≤ C * ρ ^ k) :
    ∃ C_sc > (0 : ℝ), ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ α : ℝ, ∃ K T : ℕ,
      let μ := stationaryDist P π_b hP hMC; let lamMin := lambdaMin Φ μ π_b
      (0 < α ∧ α ≤ lamMin * (1 - γ) ^ 2 / 130) ∧ stateMixingTime P π_b hP hMC α + 1 ≤ K ∧
        markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀) (K * T)
          (fun h ↦ ‖linApprox Φ (alg2TargetIter R γ Φ (fun _ ↦ α) 0 K T h) -
            optimalQ P R γ hP hγ₀.le hγ₁‖) < ε ∧
        ((K * T : ℕ) : ℝ) ≤ C_sc * (1 + Real.log (1 / min ε 1)) ^ 3 / (min ε 1) ^ 2 := by
  rcases saWeight_pos_and_sum' hP hMC with ⟨hW, hsum⟩
  obtain ⟨C_sc, hC_sc, hmain⟩ := complete_basis_sc_of_mixing_bound (lambdaMin_pos hRank hW)
    (lambdaMin_le_one hΦ (fun sa ↦ (hW sa).le) hsum) hγ₀ hγ₁ hC hρ (stateMixingTime P π_b hP hMC)
    (fun hα ↦ by rw [stateMixingTime_def]; exact mixingTime_le_ceil_log (by linarith) hρ hα hGeom)
  refine ⟨C_sc, hC_sc, fun ε hε ↦ ?_⟩
  obtain ⟨α, K, T, hα_pos, hα_le, hK, hStep, hδ, hBound, hKT⟩ := hmain hε
  have hle := alg2_complete_basis_finite_sample_bound hd hP hR hγ₀.le hγ₁ hRank hΦ hMC hμ₀
    hα_pos hStep hK hδ T
  have hQ := mul_le_mul_of_nonneg_left ((norm_optimalQ_le_truncRadius hP hR hγ₀.le hγ₁).trans_eq
    (truncRadius_def γ)) (pow_nonneg (by linarith : 0 ≤ (1 + γ) / 2) T)
  exact ⟨α, K, T, ⟨hα_pos, hα_le⟩, hK, hle.trans_lt (by dsimp only at hle; linarith only [hQ,
    hBound]), hKT⟩
/-- Unconditional $\tilde{\mathcal{O}}(\varepsilon^{-2})$ sample complexity of complete-basis
untruncated target-network $Q$-learning. -/
theorem prop_alg2_complete_basis_sample_complexity [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [Nonempty A] {d : ℕ} [NeZero d] (hd : d = Fintype.card S * Fintype.card A)
    {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ} {Φ : Matrix (S × A) (Fin d) ℝ}
    {π_b : Matrix S A ℝ} {μ₀ : S → ℝ} (hP : IsMDPTransition P) (hR : IsBoundedReward R)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hRank : HasFullColumnRank Φ) (hΦ : IsNormalizedFeature Φ)
    (hMC : IsBehaviorPolicyMC P π_b) (hμ₀ : IsProbDist μ₀) :
    ∃ C_sc > (0 : ℝ), ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ α : ℝ, ∃ K T : ℕ,
      let μ := stationaryDist P π_b hP hMC; let lamMin := lambdaMin Φ μ π_b
      (0 < α ∧ α ≤ lamMin * (1 - γ) ^ 2 / 130) ∧ stateMixingTime P π_b hP hMC α + 1 ≤ K ∧
        markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀) (K * T)
          (fun h ↦ ‖linApprox Φ (alg2TargetIter R γ Φ (fun _ ↦ α) 0 K T h) -
            optimalQ P R γ hP hγ₀.le hγ₁‖) < ε ∧
        ((K * T : ℕ) : ℝ) ≤ C_sc * (1 + Real.log (1 / min ε 1)) ^ 3 / (min ε 1) ^ 2 := by
  obtain ⟨C₀, _, ρ, hρ, hGeom⟩ := exists_geometric_mixing_of_isBehaviorPolicyMC hP hMC
  exact alg2_complete_basis_sample_complexity_of_mixing hd hP hR hγ₀ hγ₁ hRank hΦ hMC hμ₀
    (le_max_right C₀ 1) hρ fun k ↦ (hGeom k).trans (mul_le_mul_of_nonneg_right
      (le_max_left C₀ 1) (pow_nonneg hρ.1.le k))
/-! ### Part 2: Appendix D.1 TPBE Fixed-Point Existence -/
/-- Continuity of the truncated projected Bellman operator on `S × A → ℝ`. -/
theorem continuous_truncProjBellmanOp [Fintype S] [Fintype A] [Nonempty A] {d : ℕ}
    (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ) (Φ : Matrix (S × A) (Fin d) ℝ)
    (μ : S → ℝ) (π_b : Matrix S A ℝ) : Continuous (truncProjBellmanOp P R γ Φ μ π_b) := by
  rw [show truncProjBellmanOp P R γ Φ μ π_b = fun Q ↦ vecTrunc (truncRadius γ) (projW Φ μ π_b
      (bellmanOp P R γ Q)) from funext (truncProjBellmanOp_def P R γ Φ μ π_b)]
  refine (continuous_pi fun sa ↦ ?_).comp ((continuous_pi fun sa ↦ ?_).comp
    (continuous_pi fun sa ↦ ?_))
  · simpa only [vecTrunc_apply, scalarTrunc_def] using
      continuous_const.max (continuous_const.min (continuous_apply sa))
  · simp only [projW_def, linApprox_apply, projParam_ofLp, Matrix.mulVec, dotProduct,
      gramRhs_ofLp]
    exact continuous_finsetSum _ fun _ _ ↦ continuous_const.mul <| continuous_finsetSum _ fun _ _
      ↦ continuous_const.mul <| continuous_finsetSum _ fun _ _ ↦
        continuous_const.mul (continuous_apply _)
  · simp only [bellmanOp_apply]; exact continuous_const.add <| continuous_const.mul <|
      continuous_finsetSum _ fun s' _ ↦ continuous_const.mul (LipschitzWith.of_dist_le_mul
        (K := 1) fun Q₁ Q₂ ↦ by
          simpa [Real.dist_eq, dist_eq_norm] using abs_maxActionQ_sub_le Q₁ Q₂ s').continuous
/-- Existence of a solution in $B_r$ to the truncated projected Bellman equation (TPBE). -/
theorem exists_fixedPoint_truncProjBellmanOp [Fintype S] [Fintype A] [Nonempty A]
    {d : ℕ} (P : A → Matrix S S ℝ) (R : S × A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Φ : Matrix (S × A) (Fin d) ℝ) (μ : S → ℝ) (π_b : Matrix S A ℝ) :
    ∃ Q ∈ linfBall (truncRadius γ), truncProjBellmanOp P R γ Φ μ π_b Q = Q := by
  have hr : 0 ≤ truncRadius γ := zero_le_one.trans (one_le_truncRadius hγ₀ hγ₁)
  obtain ⟨Q, hQ⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : S × A → ℝ) hr
    ⟨fun Q ↦ ⟨truncProjBellmanOp P R γ Φ μ π_b Q.1, Metric.mem_closedBall.mpr <|
      (dist_zero_right _).trans_le (by rw [truncProjBellmanOp_def]; exact norm_vecTrunc_le hr _)⟩,
      ((continuous_truncProjBellmanOp P R γ Φ μ π_b).comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨Q.1, mem_linfBall_iff.mpr (mem_closedBall_zero_iff.mp Q.2), congr_arg Subtype.val hQ⟩
/-! ### Part 3: Joint Non-Vacuity Instantiations on Genuine Domain Objects -/
/-- Joint non-vacuity instantiation on Baird's normalized 7-state, 2-action, 14-feature MDP. -/
theorem baird_joint_instantiation :
    let γ : ℝ := 4 / 5
    let μ := stationaryDist bairdP bairdPi isMDPTransition_bairdP isBehaviorPolicyMC_baird
    let lamMin := lambdaMin bairdNormPhi μ bairdPi
    let α : ℝ := lambdaMin bairdNormPhi bairdMu bairdPi * (1 - γ) ^ 2 / 130
    let t_α := stateMixingTime bairdP bairdPi isMDPTransition_bairdP isBehaviorPolicyMC_baird α
    IsMDPTransition bairdP ∧ IsBoundedReward bairdR ∧ HasFullColumnRank bairdNormPhi ∧
      IsNormalizedFeature bairdNormPhi ∧ IsBehaviorPolicyMC bairdP bairdPi ∧ IsProbDist bairdMu ∧
      (14 : ℕ) = Fintype.card (Fin 7) * Fintype.card (Fin 2) ∧ (0 < α ∧ α ≤ lamMin * (1 - γ) ^ 2
        / 130) ∧ t_α + 1 ≤ 2 ∧ markovHistoryExpect (tripleTransitionMatrix bairdP bairdPi)
          (tripleInitialDist bairdP bairdPi bairdMu) (2 * 1) (fun h ↦ ‖alg1TruncQ bairdR γ
            bairdNormPhi (fun _ ↦ α) 0 2 1 h - optimalQ bairdP bairdR γ isMDPTransition_bairdP
            (by norm_num) (by norm_num)‖) ≤ γ ^ 1 * ‖optimalQ bairdP bairdR γ
              isMDPTransition_bairdP (by norm_num) (by norm_num)‖ + 2 * (1 - lamMin * α) ^
            (((2 - (t_α + 1) : ℕ) : ℝ) / 2) / (√lamMin * (1 - γ) ^ 2) + 24 * √(α *
            ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ) ^ 2) + approxError bairdP bairdR γ
            bairdNormPhi μ bairdPi / (1 - γ) ∧ (∃ C_sc > (0 : ℝ), ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ α' : ℝ,
          ∃ K' T' : ℕ, (0 < α' ∧ α' ≤ lamMin * (1 - γ) ^ 2 / 130) ∧ stateMixingTime bairdP bairdPi
            isMDPTransition_bairdP isBehaviorPolicyMC_baird α' + 1 ≤ K' ∧ markovHistoryExpect
            (tripleTransitionMatrix bairdP bairdPi) (tripleInitialDist bairdP bairdPi bairdMu)
            (K' * T') (fun h ↦ ‖linApprox bairdNormPhi (alg2TargetIter bairdR γ bairdNormPhi
              (fun _ ↦ α') 0 K' T' h) - optimalQ bairdP bairdR γ isMDPTransition_bairdP
              (by norm_num) (by norm_num)‖) < ε ∧ ((K' * T' : ℕ) : ℝ) ≤ C_sc * (1 + Real.log
            (1 / min ε 1)) ^ 3 / (min ε 1) ^ 2) := by
  intro γ μ lamMin α t_α; have hP := isMDPTransition_bairdP; have hMC := isBehaviorPolicyMC_baird
  have hα : 0 < α ∧ α ≤ lamMin * (1 - γ) ^ 2 / 130 := by
    have := lambdaMin_pos hasFullColumnRank_bairdNormPhi (saWeight_pos_and_sum' hP hMC).1
    dsimp [α, lamMin]; rw [← stationaryDist_baird]; exact ⟨by positivity, le_rfl⟩
  have hK := Nat.succ_le_succ (stateMixingTime_baird_le_one hα.1.le)
  exact ⟨hP, isBoundedReward_bairdR, hasFullColumnRank_bairdNormPhi,
    isNormalizedFeature_bairdNormPhi, hMC, isProbDist_bairdMu, by decide, hα, hK,
    thm_main_zero_init hP isBoundedReward_bairdR (by norm_num) (by norm_num)
      hasFullColumnRank_bairdNormPhi isNormalizedFeature_bairdNormPhi hMC isProbDist_bairdMu
      hα.1 hα.2 hK 1, prop_alg2_complete_basis_sample_complexity (by decide) hP
      isBoundedReward_bairdR (by norm_num) (by norm_num) hasFullColumnRank_bairdNormPhi
      isNormalizedFeature_bairdNormPhi hMC isProbDist_bairdMu⟩
private lemma maxActionQ_fin_two' {S : Type*} (Q : S × Fin 2 → ℝ) (s : S) :
    maxActionQ Q s = max (Q (s, 0)) (Q (s, 1)) := le_antisymm (maxActionQ_le_iff.mpr fun a ↦ by
      fin_cases a <;> simp) (max_le (apply_le_maxActionQ Q s 0) (apply_le_maxActionQ Q s 1))
/-- Joint non-vacuity instantiation on the normalized two-state incomplete-basis MDP at
$\gamma = 6 / 7$. -/
theorem chenExample_incomplete_basis_instantiation :
    let R_n : Fin 2 × Fin 2 → ℝ := (1 / 4 : ℝ) • chenExampleR
    let Φ_n : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ := (1 / 4 : ℝ) • chenExamplePhi
    let γ : ℝ := 6 / 7
    let μ := stationaryDist chenExampleP chenExamplePi isMDPTransition_chenExampleP
      isBehaviorPolicyMC_chenExample
    let lamMin := lambdaMin Φ_n μ chenExamplePi
    let α : ℝ := lamMin * (1 - γ) ^ 2 / 130
    let t_α := stateMixingTime chenExampleP chenExamplePi isMDPTransition_chenExampleP
      isBehaviorPolicyMC_chenExample α
    let Qstar := optimalQ chenExampleP R_n γ isMDPTransition_chenExampleP
      (by norm_num) (by norm_num)
    IsMDPTransition chenExampleP ∧ IsBoundedReward R_n ∧ HasFullColumnRank Φ_n ∧
      IsNormalizedFeature Φ_n ∧ IsBehaviorPolicyMC chenExampleP chenExamplePi ∧
      IsProbDist chenExampleMu ∧ Qstar ∉ featureSubspace Φ_n ∧ (¬ ∃ θ : EuclideanSpace ℝ (Fin 1),
        projectedBellmanOp chenExampleP R_n γ Φ_n μ chenExamplePi θ = θ) ∧
      0 < approxError chenExampleP R_n γ Φ_n μ chenExamplePi ∧ (0 < α ∧ α ≤ lamMin * (1 - γ) ^ 2 /
        130) ∧ t_α + 1 ≤ 2 ∧ ∀ T : ℕ, markovHistoryExpect (tripleTransitionMatrix chenExampleP
          chenExamplePi) (tripleInitialDist chenExampleP chenExamplePi chenExampleMu) (2 * T)
          (fun h ↦ ‖alg1TruncQ R_n γ Φ_n (fun _ ↦ α) 0 2 T h - Qstar‖) ≤ γ ^ T * ‖Qstar‖ + 2 *
          (1 - lamMin * α) ^ (((2 - (t_α + 1) : ℕ) : ℝ) / 2) / (√lamMin * (1 - γ) ^ 2) + 24 *
          √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ) ^ 2) + approxError chenExampleP R_n γ
          Φ_n μ chenExamplePi / (1 - γ) := by
  intro R_n Φ_n γ μ lamMin α t_α Qstar
  have hP := isMDPTransition_chenExampleP; have hMC := isBehaviorPolicyMC_chenExample
  have hR_n : IsBoundedReward R_n := isBoundedReward_iff.mpr fun ⟨s, a⟩ ↦ by
    fin_cases s <;> fin_cases a <;> norm_num [R_n, chenExampleR_apply]
  have hRank_n : HasFullColumnRank Φ_n := (hasFullColumnRank_iff_injective_mulVec _).mpr fun _ _
    h ↦ by ext i; fin_cases i; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Φ_n] using
      congr_fun h (0, 0)
  have hNorm_n : IsNormalizedFeature Φ_n := isNormalizedFeature_iff.mpr fun ⟨s, a⟩ ↦ by
    fin_cases s <;> fin_cases a <;> norm_num [Fin.sum_univ_one, Φ_n, chenExamplePhi_apply]
  have hProb_mu : IsProbDist chenExampleMu := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by
    rw [Fin.sum_univ_two]; norm_num⟩
  have hα_pos : 0 < α := div_pos (mul_pos (lambdaMin_pos hRank_n
    (saWeight_pos_and_sum' hP hMC).1) (by norm_num)) (by norm_num)
  have hK : t_α + 1 ≤ 2 := Nat.succ_le_succ <| by
    dsimp only [t_α]; rw [stateMixingTime_def, stationaryDist_chenExample]
    refine Matrix.mixingTime_le_of_le (t := 1) ?_; rw [Matrix.maxTvDist_eq_sup']
    exact Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ by
      rw [show ((inducedStateMatrix chenExampleP chenExamplePi) ^ 1) s = chenExampleMu from by
        ext; simp [inducedStateMatrix_chenExample], tvDistVec_self]; exact hα_pos.le
  let Q₀ : Fin 2 × Fin 2 → ℝ := fun ⟨s, a⟩ ↦
    if s = 0 then (if a = 0 then 163 / 28 else 13 / 2) else (if a = 0 then 85 / 14 else 7)
  have hQstar : Qstar = Q₀ := (eq_optimalQ_of_bellmanOp_eq hP (by norm_num) (by norm_num) (by
    ext ⟨s, a⟩; fin_cases s <;> fin_cases a <;>
      simp [bellmanOp_apply, maxActionQ_fin_two', R_n, Q₀, γ] <;> norm_num)).symm
  have hNotMem : Qstar ∉ featureSubspace Φ_n := by
    rw [hQstar, mem_featureSubspace_iff]; rintro ⟨θ, hθ⟩
    have h01 := congr_fun hθ (0, 1); have h11 := congr_fun hθ (1, 1)
    simp only [linApprox_apply, Fin.sum_univ_one, Φ_n, Matrix.smul_apply,
      chenExamplePhi_apply_zero, smul_eq_mul, Q₀] at h01 h11; norm_num at h01 h11; linarith
  have hNoFP : ¬ ∃ θ : EuclideanSpace ℝ (Fin 1),
      projectedBellmanOp chenExampleP R_n γ Φ_n μ chenExamplePi θ = θ := fun ⟨θ, hθ⟩ ↦ by
    have hEq := congr_arg (fun v ↦ (gramOp Φ_n chenExampleMu chenExamplePi v).ofLp 0) hθ
    rw [show μ = chenExampleMu from stationaryDist_chenExample, projectedBellmanOp_def,
      gramOp_projParam hRank_n fun sa ↦ by rw [saStationaryWeight_chenExample]; norm_num] at hEq
    simp only [gramRhs_ofLp, gramOp_ofLp, Matrix.mulVec, dotProduct, gramMatrix_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, saStationaryWeight_chenExample,
      bellmanOp_apply, maxActionQ_fin_two', linApprox_apply, Φ_n, R_n, γ, Matrix.smul_apply,
      chenExamplePhi_apply_zero, chenExampleR_apply, chenExampleP_apply, smul_eq_mul,
      Pi.smul_apply, one_ne_zero, zero_ne_one, ↓reduceIte, mul_one, max_def] at hEq
    split_ifs at hEq <;> linarith
  have hApprox_pos : 0 < approxError chenExampleP R_n γ Φ_n μ chenExamplePi := lt_of_le_of_ne
    (approxError_nonneg hP hR_n (by norm_num) (by norm_num)) (Ne.symm fun happ ↦ by
      have hB : bellmanOp chenExampleP R_n γ Qstar = Qstar :=
        bellmanOp_optimalQ hP (by norm_num) (by norm_num)
      have heq := eq_of_sub_eq_zero (norm_eq_zero.mp (le_antisymm (by
        simpa [happ, hB] using norm_truncProjBellmanOp_sub_bellmanOp_le_approxError (γ := γ)
          (Φ := Φ_n) (μ := μ) (π_b := chenExamplePi) hP hR_n (by norm_num) (by norm_num)
          (norm_optimalQ_le_truncRadius hP hR_n (by norm_num) (by norm_num))) (norm_nonneg _)))
      have h00 := congr_fun heq (0, 0); have h01 := congr_fun heq (0, 1)
      rw [truncProjBellmanOp_def, hB, projW_def, truncRadius_def, vecTrunc_apply, scalarTrunc_def,
        hQstar, linApprox_apply, Fin.sum_univ_one] at h00 h01
      simp only [Q₀, Φ_n, Matrix.smul_apply, chenExamplePhi_apply_zero, smul_eq_mul, γ,
        one_ne_zero, ↓reduceIte, mul_one, max_def, min_def] at h00 h01
      norm_num at h00 h01; split_ifs at h00 <;> split_ifs at h01 <;> linarith)
  exact ⟨hP, hR_n, hRank_n, hNorm_n, hMC, hProb_mu, hNotMem, hNoFP, hApprox_pos, ⟨hα_pos, le_rfl⟩,
    hK, fun T ↦ thm_main_zero_init hP hR_n (by norm_num) (by norm_num) hRank_n hNorm_n hMC
      hProb_mu hα_pos le_rfl hK T⟩
end Papers.arxiv_2203_02628
end
