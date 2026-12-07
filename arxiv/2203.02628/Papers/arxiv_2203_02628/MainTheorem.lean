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
public import Papers.arxiv_2203_02628.AlgorithmsAndOuterLoop
import Mathlib.Tactic

/-!
# Inner-Loop Guarantees, Main Finite-Sample Bound, and Sample Complexity

Inner-loop MSE/$\ell_\infty$ bounds, Theorem 3.1
(, Eq. ), sample complexity, and sharp
$(1 - \gamma)^{-5}$ lower bound for *Target Network and Truncation Overcome the Deadly Triad in
$Q$-learning* (`arXiv:2203.02628v2`, Zaiwei Chen, John-Paul Clarke, Siva Theja Maguluri), under
standard Lean axioms.
-/
public section
open scoped BigOperators Matrix Topology
noncomputable section
namespace Papers.arxiv_2203_02628
open ProbabilityTheory
local notation "E" d:max => EuclideanSpace ℝ (Fin d)
variable {S A : Type*}
local notation "Y_tr" => S × A × S

/-! ### Part 1: Inner-Loop Analysis -/

theorem norm_innerLoopStepOp_sub_le [Fintype A] [Nonempty A] {d : ℕ} (R : S × A → ℝ) (γ : ℝ)
    {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsNormalizedFeature Φ) (θHat θ₁ θ₂ : E d) (y : Y_tr) :
    ‖innerLoopStepOp R γ Φ θHat θ₁ y - innerLoopStepOp R γ Φ θHat θ₂ y‖ ≤ 1 * ‖θ₁ - θ₂‖ := by
  have hdiff : innerLoopStepOp R γ Φ θHat θ₁ y - innerLoopStepOp R γ Φ θHat θ₂ y =
      (inner ℝ (featureVec Φ (y.1, y.2.1)) (θ₂ - θ₁)) • featureVec Φ (y.1, y.2.1) := by
    simp only [innerLoopStepOp_apply, ← sub_smul, linApprox_apply_eq_inner, inner_sub_right]
    congr 1; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs, one_mul]
  have hfv := norm_featureVec_le_one hΦ (y.1, y.2.1)
  exact (mul_le_mul (abs_real_inner_le_norm _ _) hfv (norm_nonneg _) (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfv (norm_nonneg _))
      zero_le_one).trans_eq (by rw [one_mul, mul_one, norm_sub_rev]))

theorem norm_innerLoopStepOp_zero_le [Fintype A] [Nonempty A] {d : ℕ} {R : S × A → ℝ}
    (hR : IsBoundedReward R) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Φ : Matrix (S × A) (Fin d) ℝ}
    (hΦ : IsNormalizedFeature Φ) (θHat : E d) (y : Y_tr) :
    ‖innerLoopStepOp R γ Φ θHat 0 y‖ ≤ truncRadius γ := by
  rw [innerLoopStepOp_apply, linApprox_zero, Pi.zero_apply, sub_zero, norm_smul, Real.norm_eq_abs]
  have hmax : |maxActionQ (vecTrunc (truncRadius γ) (linApprox Φ θHat)) y.2.2| ≤
      truncRadius γ := by
    rw [maxActionQ_vecTrunc_eq]; exact abs_scalarTrunc_le (truncRadius_nonneg hγ₁) _
  have hfac : |R (y.1, y.2.1) +
      γ * maxActionQ (vecTrunc (truncRadius γ) (linApprox Φ θHat)) y.2.2| ≤ truncRadius γ :=
    (abs_add_le _ _).trans <| (add_le_add (hR.abs_le_one _) (by
      rw [abs_mul, abs_of_nonneg hγ₀]; exact mul_le_mul_of_nonneg_left hmax hγ₀)).trans_eq
      (one_add_mul_truncRadius hγ₁)
  exact (mul_le_mul hfac (norm_featureVec_le_one hΦ _) (norm_nonneg _)
    (truncRadius_nonneg hγ₁)).trans_eq (mul_one _)

/-- Stationary inner-loop fixed point $\theta^* = (\Phi^\top D \Phi)^{-1} \Phi^\top D
\mathcal{H}(\lceil \Phi \hat{\theta} \rceil_r)$. -/
def innerTargetStar [Fintype S] [Fintype A] [Nonempty A] {d : ℕ} (P : A → Matrix S S ℝ)
    (R : S × A → ℝ) (γ : ℝ) (Φ : Matrix (S × A) (Fin d) ℝ) (μ : S → ℝ) (π_b : Matrix S A ℝ)
    (θHat : E d) : E d :=
  projParam Φ μ π_b (bellmanOp P R γ (vecTrunc (truncRadius γ) (linApprox Φ θHat)))

theorem innerTargetStar_def [Fintype S] [Fintype A] [Nonempty A] {d : ℕ}
    (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ) (Φ : Matrix (S × A) (Fin d) ℝ)
    (μ : S → ℝ) (π_b : Matrix S A ℝ) (θHat : E d) :
    innerTargetStar P R γ Φ μ π_b θHat =
      projParam Φ μ π_b (bellmanOp P R γ (vecTrunc (truncRadius γ) (linApprox Φ θHat))) := by
  rfl

private theorem gramOp_sub [Fintype S] [Fintype A] {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ)
    (μ : S → ℝ) (π_b : Matrix S A ℝ) (θ₁ θ₂ : E d) :
    gramOp Φ μ π_b (θ₁ - θ₂) = gramOp Φ μ π_b θ₁ - gramOp Φ μ π_b θ₂ :=
  WithLp.ofLp_injective 2 (by simp only [gramOp_ofLp, WithLp.ofLp_sub, Matrix.mulVec_sub])

theorem meanSAOperator_innerLoopStepOp_eq_zero [Fintype S] [Fintype A] [Nonempty A] {d : ℕ}
    {P : A → Matrix S S ℝ} (hP : IsMDPTransition P) (R : S × A → ℝ) (γ : ℝ)
    {Φ : Matrix (S × A) (Fin d) ℝ} (hRank : HasFullColumnRank Φ) {μ : S → ℝ}
    {π_b : Matrix S A ℝ} (hW : ∀ sa, 0 < saStationaryWeight μ π_b sa) (θHat : E d) :
    meanSAOperator (tripleInitialDist P π_b μ) (innerLoopStepOp R γ Φ θHat)
      (innerTargetStar P R γ Φ μ π_b θHat) = 0 := by
  rw [innerTargetStar_def, meanSAOperator_innerLoopStepOp hP, gramOp_projParam hRank hW,
    neg_add_cancel]

theorem inner_sub_meanSAOperator_innerLoopStepOp_le [Fintype S] [Fintype A] [Nonempty A] {d : ℕ}
    {P : A → Matrix S S ℝ} (hP : IsMDPTransition P) (R : S × A → ℝ) (γ : ℝ)
    {Φ : Matrix (S × A) (Fin d) ℝ} (hRank : HasFullColumnRank Φ) {μ : S → ℝ}
    {π_b : Matrix S A ℝ} (hW : ∀ sa, 0 < saStationaryWeight μ π_b sa) (θHat θ : E d) :
    inner ℝ (θ - innerTargetStar P R γ Φ μ π_b θHat)
        (meanSAOperator (tripleInitialDist P π_b μ) (innerLoopStepOp R γ Φ θHat) θ) ≤
      -lambdaMin Φ μ π_b * ‖θ - innerTargetStar P R γ Φ μ π_b θHat‖ ^ 2 := by
  have hmean : meanSAOperator (tripleInitialDist P π_b μ) (innerLoopStepOp R γ Φ θHat) θ =
      -gramOp Φ μ π_b (θ - innerTargetStar P R γ Φ μ π_b θHat) := by
    rw [meanSAOperator_innerLoopStepOp hP, innerTargetStar_def, ← gramOp_projParam hRank hW,
      gramOp_sub]; abel
  rw [hmean, inner_neg_right, neg_mul]
  exact neg_le_neg (lambdaMin_mul_norm_sq_le_inner Φ μ π_b _)

private lemma saWeight_pos_and_sum [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
    {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ} (hP : IsMDPTransition P)
    (hMC : IsBehaviorPolicyMC P π_b) :
    (∀ sa, 0 < saStationaryWeight (stationaryDist P π_b hP hMC) π_b sa) ∧
      ∑ sa : S × A, saStationaryWeight (stationaryDist P π_b hP hMC) π_b sa = 1 :=
  ⟨fun sa ↦ saStationaryWeight_pos (stationaryDist_pos hP hMC) hMC.pos sa,
    (isProbDist_saStationaryWeight (isProbDist_stationaryDist hP hMC)
      hMC.isStochasticMatrix).sum_eq_one⟩

private lemma one_sub_lamMin_mul_nonneg [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
    {d : ℕ} [NeZero d] {P : A → Matrix S S ℝ} {γ α : ℝ} {Φ : Matrix (S × A) (Fin d) ℝ}
    {π_b : Matrix S A ℝ} (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hRank : HasFullColumnRank Φ) (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b)
    (hα_le : α ≤ lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * (1 - γ) ^ 2 / 130) :
    0 ≤ 1 - lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * α := by
  rcases saWeight_pos_and_sum hP hMC with ⟨hW, hsum⟩
  have hLam_pos := lambdaMin_pos hRank hW
  have hLam_le := lambdaMin_le_one hΦ (fun sa ↦ (hW sa).le) hsum
  have hsq1 : (1 - γ) ^ 2 ≤ 1 := pow_le_one₀ (n := 2) (sub_pos.mpr hγ₁).le (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hsq1 hLam_pos.le]

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

private lemma sum_geom_reflect_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (T : ℕ) :
    ∑ i ∈ Finset.range T, γ ^ (T - 1 - i) ≤ 1 / (1 - γ) := by
  rw [Finset.sum_range_reflect (fun j ↦ γ ^ j) T, le_div_iff₀' (sub_pos.mpr hγ₁)]
  have hid : (1 - γ) * ∑ j ∈ Finset.range T, γ ^ j = 1 - γ ^ T := by
    induction T with | zero => simp | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  linarith [pow_nonneg hγ₀ T]

private lemma one_sub_rpow_le_of_mul_ge {x m M : ℝ} (hx₀ : 0 ≤ 1 - x) (hm : 0 ≤ m)
    (hMm : M ≤ x * m) : (1 - x) ^ m ≤ Real.exp (-M) := by
  calc (1 - x) ^ m ≤ Real.exp (-x) ^ m := Real.rpow_le_rpow hx₀ (Real.one_sub_le_exp_neg x) hm
    _ = Real.exp (-x * m) := (Real.exp_mul (-x) m).symm
    _ ≤ Real.exp (-M) := Real.exp_le_exp.mpr (by linarith)

private lemma log_eq_neg_log_one_div (x : ℝ) : Real.log x = -Real.log (1 / x) := by
  rw [one_div, Real.log_inv, neg_neg]

private lemma norm_truncProjBellmanOp_sub_le [Fintype S] [Fintype A] [Nonempty A] {d : ℕ}
    {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ} {Φ : Matrix (S × A) (Fin d) ℝ} {μ : S → ℝ}
    {π_b : Matrix S A ℝ} (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ) (hRank : HasFullColumnRank Φ)
    (hΦ : IsNormalizedFeature Φ) (hW : ∀ sa, 0 < saStationaryWeight μ π_b sa)
    (hsum : ∑ sa : S × A, saStationaryWeight μ π_b sa = 1) (Q₁ Q₂ : S × A → ℝ) :
    ‖truncProjBellmanOp P R γ Φ μ π_b Q₁ - truncProjBellmanOp P R γ Φ μ π_b Q₂‖ ≤
      (γ / √(lambdaMin Φ μ π_b)) * ‖Q₁ - Q₂‖ := by
  have hlin : projParam Φ μ π_b (bellmanOp P R γ Q₁) - projParam Φ μ π_b (bellmanOp P R γ Q₂) =
      projParam Φ μ π_b (bellmanOp P R γ Q₁ - bellmanOp P R γ Q₂) :=
    WithLp.ofLp_injective 2 <| by
      simp only [WithLp.ofLp_sub, projParam_ofLp, gramRhs_sub, Matrix.mulVec_sub]
  rw [truncProjBellmanOp_def, truncProjBellmanOp_def]
  refine (norm_vecTrunc_sub_vecTrunc_le (truncRadius γ) _ _).trans ?_
  rw [projW_def, projW_def, ← linApprox_sub, hlin]
  refine (norm_linApprox_le_norm hΦ _).trans ((norm_projParam_le hRank hW hsum _).trans ?_)
  exact (div_le_div_of_nonneg_right (norm_bellmanOp_sub_le (R := R) hP hγ₀ Q₁ Q₂)
    (Real.sqrt_nonneg _)).trans_eq (div_mul_eq_mul_div _ _ _).symm

section MainBody
variable [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [Nonempty A] {d : ℕ} [NeZero d]

theorem alg4Inner_mse_bound_eq144 {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    {Φ : Matrix (S × A) (Fin d) ℝ} {π_b : Matrix S A ℝ} (hP : IsMDPTransition P)
    (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hRank : HasFullColumnRank Φ)
    (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b) {ν_init : Y_tr → ℝ}
    (hν_init : IsProbDist ν_init) (θHat : E d) {α : ℝ} (hα_pos : 0 < α)
    (hStep : α * ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ) ≤
      lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * (1 - γ) ^ 2 / 130)
    {k : ℕ} (hk : stateMixingTime P π_b hP hMC α + 1 ≤ k) :
    let μ := stationaryDist P π_b hP hMC; let t_α := stateMixingTime P π_b hP hMC α
    let θStar := innerTargetStar P R γ Φ μ π_b θHat
    markovHistoryExpect (tripleTransitionMatrix P π_b) ν_init k
        (fun h ↦ ‖alg4InnerIter R γ Φ θHat (fun _ ↦ α) 0 k h - θStar‖ ^ 2) ≤
      (‖θStar‖ + 1) ^ 2 * (1 - lambdaMin Φ μ π_b * α) ^ (k - (t_α + 1)) +
        (130 / (1 - γ) ^ 2) * ((1 - γ) * ‖θStar‖ + 1) ^ 2 *
          (α * ((t_α + 1 : ℕ) : ℝ) / lambdaMin Φ μ π_b) := by
  classical
  intro μ t_α θStar
  have hW := (saWeight_pos_and_sum hP hMC).1
  have hLmax : max (1 : ℝ) (truncRadius γ) = truncRadius γ :=
    max_eq_right (one_le_truncRadius hγ₀ hγ₁)
  have hStep' : α * ((t_α + 1 : ℕ) : ℝ) ≤
      lambdaMin Φ μ π_b / (130 * max (1 : ℝ) (truncRadius γ) ^ 2) := by
    rw [hLmax, truncRadius_def, one_div, inv_pow, ← div_eq_mul_inv, div_div_eq_mul_div]
    exact hStep
  have hBound := markovSA_mse_bound_of_mixing_horizon
    (isStochasticMatrix_tripleTransitionMatrix hP hMC.isStochasticMatrix)
    (isProbDist_tripleStationaryDist hP hMC) hν_init 0 zero_lt_one (truncRadius_pos hγ₁)
    (norm_innerLoopStepOp_sub_le R γ hΦ θHat) (norm_innerLoopStepOp_zero_le hR hγ₀ hγ₁ hΦ θHat)
    (lambdaMin_pos hRank hW)
    (by
      rw [tripleStationaryDist_def]
      exact meanSAOperator_innerLoopStepOp_eq_zero hP R γ hRank hW θHat)
    (fun θ ↦ by
      rw [tripleStationaryDist_def]
      exact inner_sub_meanSAOperator_innerLoopStepOp_le hP R γ hRank hW θHat θ)
    (Nat.le_add_left 1 t_α)
    (maxTvDist_tripleTransitionMatrix_stateMixingTime_succ_le hP hMC hα_pos)
    hα_pos ((one_le_truncRadius hγ₀ hγ₁).trans_eq hLmax.symm) hStep' hk
  simp only [alg4InnerIter_const_eq_markovSAIter]
  refine hBound.trans_eq ?_
  dsimp only [μ, θStar]; rw [norm_zero, zero_add, zero_sub, norm_neg, one_mul, truncRadius_def]
  field_simp [(sub_pos.mpr hγ₁).ne', (lambdaMin_pos hRank hW).ne']

theorem alg4Inner_mse_bound_eq21 {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    {Φ : Matrix (S × A) (Fin d) ℝ} {π_b : Matrix S A ℝ} (hP : IsMDPTransition P)
    (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hRank : HasFullColumnRank Φ)
    (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b) {ν_init : Y_tr → ℝ}
    (hν_init : IsProbDist ν_init) (θHat : E d) {α : ℝ} (hα_pos : 0 < α)
    (hStep : α * ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ) ≤
      lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * (1 - γ) ^ 2 / 130)
    {k : ℕ} (hk : stateMixingTime P π_b hP hMC α + 1 ≤ k) :
    let μ := stationaryDist P π_b hP hMC; let lamMin := lambdaMin Φ μ π_b
    let t_α := stateMixingTime P π_b hP hMC α
    markovHistoryExpect (tripleTransitionMatrix P π_b) ν_init k
        (fun h ↦ ‖alg4InnerIter R γ Φ θHat (fun _ ↦ α) 0 k h -
          innerTargetStar P R γ Φ μ π_b θHat‖ ^ 2) ≤
      (4 / (lamMin * (1 - γ) ^ 2)) * (1 - lamMin * α) ^ (k - (t_α + 1)) +
        (520 / (lamMin ^ 2 * (1 - γ) ^ 2)) * (α * ((t_α + 1 : ℕ) : ℝ)) := by
  intro μ lamMin t_α
  rcases saWeight_pos_and_sum hP hMC with ⟨hW, hsum⟩
  have hLam_pos : 0 < lamMin := lambdaMin_pos hRank hW; have hγ_pos := sub_pos.mpr hγ₁
  have hsqrt_pos : 0 < √lamMin := Real.sqrt_pos.mpr hLam_pos
  have hsqrt_le : √lamMin ≤ 1 := Real.sqrt_le_one.mpr
    (lambdaMin_le_one hΦ (fun sa ↦ (hW sa).le) hsum)
  have hθ : ‖innerTargetStar P R γ Φ μ π_b θHat‖ ≤ 1 / (√lamMin * (1 - γ)) := by
    rw [innerTargetStar_def]
    exact norm_projParam_bellmanOp_vecTrunc_le hP hR hγ₀ hγ₁ hRank hW hsum _
  have h1m : 0 ≤ 1 - lamMin * α := one_sub_lamMin_mul_nonneg hP hγ₀ hγ₁ hRank hΦ hMC
    ((le_mul_of_one_le_right hα_pos.le (Nat.one_le_cast.mpr (Nat.le_add_left 1 t_α))).trans hStep)
  have h1_le := (one_le_div (mul_pos hsqrt_pos hγ_pos)).mpr <|
    (mul_le_mul hsqrt_le (by linarith) hγ_pos.le zero_le_one).trans_eq (one_mul 1)
  have hsq1 : (‖innerTargetStar P R γ Φ μ π_b θHat‖ + 1) ^ 2 ≤ 4 / (lamMin * (1 - γ) ^ 2) :=
    (pow_le_pow_left₀ (by positivity) ((add_le_add hθ h1_le).trans_eq (by ring) :
      _ ≤ 2 / (√lamMin * (1 - γ))) 2).trans_eq
      (by rw [div_pow, mul_pow, Real.sq_sqrt hLam_pos.le]; norm_num)
  have hmul : (1 - γ) * ‖innerTargetStar P R γ Φ μ π_b θHat‖ ≤ 1 / √lamMin :=
    (mul_le_mul_of_nonneg_left hθ hγ_pos.le).trans_eq (by field_simp [hγ_pos.ne', hsqrt_pos.ne'])
  have hsq2 : ((1 - γ) * ‖innerTargetStar P R γ Φ μ π_b θHat‖ + 1) ^ 2 ≤ 4 / lamMin :=
    (pow_le_pow_left₀ (by positivity) ((add_le_add hmul
      ((one_le_div hsqrt_pos).mpr hsqrt_le)).trans_eq (by ring) : _ ≤ 2 / √lamMin) 2).trans_eq
      (by rw [div_pow, Real.sq_sqrt hLam_pos.le]; norm_num)
  refine (alg4Inner_mse_bound_eq144 hP hR hγ₀ hγ₁ hRank hΦ hMC hν_init θHat hα_pos hStep
    hk).trans (add_le_add (mul_le_mul_of_nonneg_right hsq1 (pow_nonneg h1m _)) ?_)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 (by positivity))
    (by positivity)).trans_eq
    (by dsimp only [lamMin, t_α]; field_simp [hLam_pos.ne', hγ_pos.ne']; ring)

theorem alg4Inner_linf_expect_bound {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    {Φ : Matrix (S × A) (Fin d) ℝ} {π_b : Matrix S A ℝ} (hP : IsMDPTransition P)
    (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hRank : HasFullColumnRank Φ)
    (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b) {ν_init : Y_tr → ℝ}
    (hν_init : IsProbDist ν_init) (θHat : E d) {α : ℝ} (hα_pos : 0 < α)
    (hStep : α * ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ) ≤
      lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * (1 - γ) ^ 2 / 130)
    {k : ℕ} (hk : stateMixingTime P π_b hP hMC α + 1 ≤ k) :
    let μ := stationaryDist P π_b hP hMC; let lamMin := lambdaMin Φ μ π_b
    let t_α := stateMixingTime P π_b hP hMC α
    markovHistoryExpect (tripleTransitionMatrix P π_b) ν_init k
        (fun h ↦ ‖linApprox Φ (alg4InnerIter R γ Φ θHat (fun _ ↦ α) 0 k h) -
          projW Φ μ π_b (bellmanOp P R γ (vecTrunc (truncRadius γ) (linApprox Φ θHat)))‖) ≤
      2 * (1 - lamMin * α) ^ (((k - (t_α + 1) : ℕ) : ℝ) / 2) / (√lamMin * (1 - γ)) +
        24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ)) := by
  intro μ lamMin t_α
  have hP_tr := isStochasticMatrix_tripleTransitionMatrix hP hMC.isStochasticMatrix
  have hLam_pos : 0 < lamMin := lambdaMin_pos hRank (saWeight_pos_and_sum hP hMC).1
  have hγ_pos := sub_pos.mpr hγ₁
  have h1m : 0 ≤ 1 - lamMin * α := one_sub_lamMin_mul_nonneg hP hγ₀ hγ₁ hRank hΦ hMC
    ((le_mul_of_one_le_right hα_pos.le (Nat.one_le_cast.mpr (Nat.le_add_left 1 t_α))).trans hStep)
  have hmono : markovHistoryExpect (tripleTransitionMatrix P π_b) ν_init k
      (fun h ↦ ‖linApprox Φ (alg4InnerIter R γ Φ θHat (fun _ ↦ α) 0 k h) -
        projW Φ μ π_b (bellmanOp P R γ (vecTrunc (truncRadius γ) (linApprox Φ θHat)))‖) ≤
      markovHistoryExpect (tripleTransitionMatrix P π_b) ν_init k (fun h ↦
        ‖alg4InnerIter R γ Φ θHat (fun _ ↦ α) 0 k h - innerTargetStar P R γ Φ μ π_b θHat‖) :=
    markovHistoryExpect_mono hP_tr hν_init fun h ↦ by
      rw [projW_def, ← innerTargetStar_def, ← linApprox_sub]; exact norm_linApprox_le_norm hΦ _
  refine ((hmono.trans (markovHistoryExpect_le_sqrt_sq hP_tr hν_init k _)).trans
    (Real.sqrt_le_sqrt (alg4Inner_mse_bound_eq21 hP hR hγ₀ hγ₁ hRank hΦ hMC hν_init θHat
      hα_pos hStep hk))).trans ((sqrt_add_le_add_sqrt (by positivity)
      (by positivity)).trans (add_le_add ?_ ?_))
  · have hA : (4 / (lamMin * (1 - γ) ^ 2)) * (1 - lamMin * α) ^ (k - (t_α + 1)) =
        (2 / (√lamMin * (1 - γ))) ^ 2 *
          ((1 - lamMin * α) ^ (((k - (t_α + 1) : ℕ) : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((1 - lamMin * α) ^ (((k - (t_α + 1) : ℕ) : ℝ) / 2)) 2,
        ← Real.rpow_mul h1m, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast,
        div_pow, mul_pow, Real.sq_sqrt hLam_pos.le]; norm_num
    rw [hA, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_sq (Real.rpow_nonneg h1m _)]; ring_nf; rfl
  · have hB : (520 / (lamMin ^ 2 * (1 - γ) ^ 2)) * (α * ((t_α + 1 : ℕ) : ℝ)) ≤
        (24 / (lamMin * (1 - γ))) ^ 2 * (α * ((t_α + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by rw [div_pow, mul_pow]; gcongr; norm_num) (by positivity)
    exact (Real.sqrt_le_sqrt hB).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring)

/-! ### Part 2: Main Finite-Sample Bound (`Theorem 3.1`) -/

private lemma alg1TruncQ_step_expect_le {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    {Φ : Matrix (S × A) (Fin d) ℝ} {π_b : Matrix S A ℝ} {μ₀ : S → ℝ} (hP : IsMDPTransition P)
    (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hRank : HasFullColumnRank Φ)
    (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b) (hμ₀ : IsProbDist μ₀)
    {α : ℝ} (hα_pos : 0 < α)
    (hStep : α * ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ) ≤
      lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * (1 - γ) ^ 2 / 130)
    {K : ℕ} (hK : stateMixingTime P π_b hP hMC α + 1 ≤ K) (θHat₀ : E d) (i : ℕ) :
    let μ := stationaryDist P π_b hP hMC; let lamMin := lambdaMin Φ μ π_b
    let t_α := stateMixingTime P π_b hP hMC α
    markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀)
        (K * (i + 1)) (fun h ↦ ‖alg1TruncQ R γ Φ (fun _ ↦ α) θHat₀ K (i + 1) h -
          truncProjBellmanOp P R γ Φ μ π_b
            (alg1TruncQ R γ Φ (fun _ ↦ α) θHat₀ K i (takePrefix h))‖) ≤
      2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / (√lamMin * (1 - γ)) +
        24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ)) := by
  classical
  intro μ lamMin t_α
  let P_tr := tripleTransitionMatrix P π_b; let ν₀ := tripleInitialDist P π_b μ₀
  let hP_tr := isStochasticMatrix_tripleTransitionMatrix hP hMC.isStochasticMatrix
  let hν₀ := isProbDist_tripleInitialDist hP hMC.isStochasticMatrix hμ₀
  let innerB := 2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) /
      (√lamMin * (1 - γ)) + 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ))
  refine (markovHistoryExpect_mono hP_tr hν₀ (φ₂ := fun h ↦
      ‖linApprox Φ (alg4InnerIter R γ Φ (alg1TargetIter R γ Φ (fun _ ↦ α) θHat₀ K i
        (takePrefix h)) (fun _ ↦ α) 0 K (dropPrefix h)) - projW Φ μ π_b (bellmanOp P R γ
        (vecTrunc (truncRadius γ) (linApprox Φ (alg1TargetIter R γ Φ (fun _ ↦ α) θHat₀ K i
        (takePrefix h)))))‖) fun h ↦ by
    rw [← alg1TruncQ_def R γ Φ (fun _ ↦ α) θHat₀ K i (takePrefix h)]
    exact norm_alg1TruncQ_succ_sub_truncProjBellmanOp_le P R γ Φ μ π_b _ θHat₀ K i h).trans ?_
  rw [markovHistoryExpect_split P_tr ν₀ (K * i) K (fun h₀ h₁ ↦
    ‖linApprox Φ (alg4InnerIter R γ Φ (alg1TargetIter R γ Φ (fun _ ↦ α) θHat₀ K i h₀)
      (fun _ ↦ α) 0 K h₁) - projW Φ μ π_b (bellmanOp P R γ (vecTrunc (truncRadius γ)
      (linApprox Φ (alg1TargetIter R γ Φ (fun _ ↦ α) θHat₀ K i h₀))))‖)]
  exact (markovChainExpect_mono hP_tr hν₀ (k := K * i) (g₂ := fun _ _ ↦ innerB) fun h₀ y_n ↦
    alg4Inner_linf_expect_bound hP hR hγ₀ hγ₁ hRank hΦ hMC (isProbDist_single y_n)
      (alg1TargetIter R γ Φ (fun _ ↦ α) θHat₀ K i h₀) hα_pos hStep hK).trans_eq
    (markovChainExpect_const hP_tr hν₀ innerB (K * i))

private lemma sum_geom_step_expect_le {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    {Φ : Matrix (S × A) (Fin d) ℝ} {π_b : Matrix S A ℝ} {μ₀ : S → ℝ} (hP : IsMDPTransition P)
    (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hRank : HasFullColumnRank Φ)
    (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b) (hμ₀ : IsProbDist μ₀)
    {α : ℝ} (hα_pos : 0 < α)
    (hStep : α * ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ) ≤
      lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * (1 - γ) ^ 2 / 130)
    {K : ℕ} (hK : stateMixingTime P π_b hP hMC α + 1 ≤ K) (θHat₀ : E d) (T : ℕ) :
    let μ := stationaryDist P π_b hP hMC; let lamMin := lambdaMin Φ μ π_b
    let t_α := stateMixingTime P π_b hP hMC α
    ∑ i ∈ Finset.range T, γ ^ (T - 1 - i) *
      markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀)
        (K * (i + 1)) (fun h ↦ ‖alg1TruncQ R γ Φ (fun _ ↦ α) θHat₀ K (i + 1) h -
          truncProjBellmanOp P R γ Φ μ π_b
            (alg1TruncQ R γ Φ (fun _ ↦ α) θHat₀ K i (takePrefix h))‖) ≤
      2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / (√lamMin * (1 - γ) ^ 2) +
        24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ) ^ 2) := by
  intro μ lamMin t_α
  have hLam_pos : 0 < lamMin := lambdaMin_pos hRank (saWeight_pos_and_sum hP hMC).1
  have hγ_pos := sub_pos.mpr hγ₁
  let innerB := 2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) /
      (√lamMin * (1 - γ)) + 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ))
  have h1m : 0 ≤ 1 - lamMin * α := one_sub_lamMin_mul_nonneg hP hγ₀ hγ₁ hRank hΦ hMC
    ((le_mul_of_one_le_right hα_pos.le (Nat.one_le_cast.mpr (Nat.le_add_left 1 t_α))).trans hStep)
  have hinner_nn : 0 ≤ innerB := add_nonneg
    (div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg h1m _)) (by positivity))
    (by positivity)
  have h1 : ∑ i ∈ Finset.range T, γ ^ (T - 1 - i) *
      markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀)
        (K * (i + 1)) (fun h ↦ ‖alg1TruncQ R γ Φ (fun _ ↦ α) θHat₀ K (i + 1) h -
          truncProjBellmanOp P R γ Φ μ π_b
            (alg1TruncQ R γ Φ (fun _ ↦ α) θHat₀ K i (takePrefix h))‖) ≤
      (1 / (1 - γ)) * innerB :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (alg1TruncQ_step_expect_le hP hR hγ₀ hγ₁ hRank hΦ hMC hμ₀ hα_pos hStep hK θHat₀ i)
      (pow_nonneg hγ₀ _)).trans <| by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_geom_reflect_le hγ₀ hγ₁ T) hinner_nn
  exact h1.trans_eq (by
    dsimp [innerB]; field_simp [hγ_pos.ne', (Real.sqrt_pos.mpr hLam_pos).ne', hLam_pos.ne'])

private lemma thm_main_large_mixing_time_bound {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    {Φ : Matrix (S × A) (Fin d) ℝ} {π_b : Matrix S A ℝ} {μ₀ : S → ℝ} (hP : IsMDPTransition P)
    (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hRank : HasFullColumnRank Φ)
    (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b) (hμ₀ : IsProbDist μ₀)
    {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * (1 - γ) ^ 2 / 130)
    (θHat₀ : E d) (K T : ℕ)
    (hcond : ¬ α * ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ) ≤
      lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * (1 - γ) ^ 2 / 130) :
    let μ := stationaryDist P π_b hP hMC; let lamMin := lambdaMin Φ μ π_b
    let t_α := stateMixingTime P π_b hP hMC α
    markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀) (K * T)
        (fun h ↦ ‖alg1TruncQ R γ Φ (fun _ ↦ α) θHat₀ K T h - optimalQ P R γ hP hγ₀ hγ₁‖) ≤
      γ ^ T * ‖vecTrunc (truncRadius γ) (linApprox Φ θHat₀) - optimalQ P R γ hP hγ₀ hγ₁‖ +
        2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / (√lamMin * (1 - γ) ^ 2) +
        24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ) ^ 2) := by
  intro μ lamMin t_α
  rcases saWeight_pos_and_sum hP hMC with ⟨hW, hsum⟩
  have hLam_pos : 0 < lamMin := lambdaMin_pos hRank hW; have hγ_pos := sub_pos.mpr hγ₁
  have hLam_le : lamMin ≤ 1 := lambdaMin_le_one hΦ (fun sa ↦ (hW sa).le) hsum
  have h1m : 0 ≤ 1 - lamMin * α := one_sub_lamMin_mul_nonneg hP hγ₀ hγ₁ hRank hΦ hMC hα_le
  push Not at hcond
  have hpw : ∀ h : Fin (K * T) → Y_tr,
      ‖alg1TruncQ R γ Φ (fun _ ↦ α) θHat₀ K T h - optimalQ P R γ hP hγ₀ hγ₁‖ ≤
        2 / (1 - γ) := fun h ↦ (norm_sub_le _ _).trans <|
    (add_le_add (alg1TruncQ_def R γ Φ _ θHat₀ K T h ▸ norm_vecTrunc_le
      (truncRadius_nonneg hγ₁) _) (norm_optimalQ_le_truncRadius hP hR hγ₀ hγ₁)).trans_eq
      (by rw [truncRadius_def]; ring)
  have hE3 : 2 / (1 - γ) ≤ 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ) ^ 2) := by
    have hlam_sq : lamMin ^ 2 ≤ lamMin := by nlinarith
    have h4 : 4 * lamMin ^ 2 * (1 - γ) ^ 2 ≤ 4 * lamMin * (1 - γ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hsq : (2 * lamMin * (1 - γ)) ^ 2 ≤ (24 * √(α * ((t_α + 1 : ℕ) : ℝ))) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ α * ((t_α + 1 : ℕ) : ℝ))]
      nlinarith [sq_nonneg (1 - γ), h4]
    rw [div_le_div_iff₀ hγ_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_right ((abs_le_of_sq_le_sq' hsq (by positivity)).2)
      hγ_pos.le).trans_eq' (by ring)
  refine (markovHistoryExpect_le_of_pointwise
    (isStochasticMatrix_tripleTransitionMatrix hP hMC.isStochasticMatrix)
    (isProbDist_tripleInitialDist hP hMC.isStochasticMatrix hμ₀) hpw).trans ?_
  linarith [hE3, div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg h1m
    (((K - (t_α + 1) : ℕ) : ℝ) / 2))) (by positivity : 0 ≤ √lamMin * (1 - γ) ^ 2),
    show 0 ≤ γ ^ T * ‖vecTrunc (truncRadius γ) (linApprox Φ θHat₀) -
      optimalQ P R γ hP hγ₀ hγ₁‖ from by positivity]

/-- Main finite-sample $\ell_\infty$ convergence bound for target-network and truncated
$Q$-learning with constant inner-loop stepsize. -/
theorem thm_main_finite_sample_bound {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    {Φ : Matrix (S × A) (Fin d) ℝ} {π_b : Matrix S A ℝ} {μ₀ : S → ℝ} (hP : IsMDPTransition P)
    (hR : IsBoundedReward R) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hRank : HasFullColumnRank Φ)
    (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b) (hμ₀ : IsProbDist μ₀)
    {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * (1 - γ) ^ 2 / 130)
    {K : ℕ} (hK : stateMixingTime P π_b hP hMC α + 1 ≤ K) (θHat₀ : E d) (T : ℕ) :
    let μ := stationaryDist P π_b hP hMC; let lamMin := lambdaMin Φ μ π_b
    let t_α := stateMixingTime P π_b hP hMC α
    markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀) (K * T)
        (fun h ↦ ‖alg1TruncQ R γ Φ (fun _ ↦ α) θHat₀ K T h - optimalQ P R γ hP hγ₀.le hγ₁‖) ≤
      γ ^ T * ‖vecTrunc (truncRadius γ) (linApprox Φ θHat₀) - optimalQ P R γ hP hγ₀.le hγ₁‖ +
        2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / (√lamMin * (1 - γ) ^ 2) +
        24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ) ^ 2) +
        approxError P R γ Φ μ π_b / (1 - γ) := by
  classical
  intro μ lamMin t_α
  by_cases hcond : α * ((t_α + 1 : ℕ) : ℝ) ≤ lamMin * (1 - γ) ^ 2 / 130
  · have houter := prop_outer_loop hP hR hMC.isStochasticMatrix hμ₀ hγ₀.le hγ₁ Φ μ
      (fun _ ↦ α) θHat₀ K T
    have hsum := sum_geom_step_expect_le hP hR hγ₀.le hγ₁ hRank hΦ hMC hμ₀ hα_pos hcond hK
      θHat₀ T
    linarith
  · have h := thm_main_large_mixing_time_bound hP hR hγ₀.le hγ₁ hRank hΦ hMC hμ₀ hα_pos hα_le
      θHat₀ K T hcond
    have happ := div_nonneg (approxError_nonneg hP hR hγ₀.le hγ₁ (Φ := Φ) (μ := μ)
      (π_b := π_b)) (sub_pos.mpr hγ₁).le
    linarith

/-- Finite-sample guarantee specialized to zero initialization $\hat{\theta}_0 = 0$. -/
theorem thm_main_zero_init {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    {Φ : Matrix (S × A) (Fin d) ℝ} {π_b : Matrix S A ℝ} {μ₀ : S → ℝ} (hP : IsMDPTransition P)
    (hR : IsBoundedReward R) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hRank : HasFullColumnRank Φ)
    (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b) (hμ₀ : IsProbDist μ₀)
    {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * (1 - γ) ^ 2 / 130)
    {K : ℕ} (hK : stateMixingTime P π_b hP hMC α + 1 ≤ K) (T : ℕ) :
    let μ := stationaryDist P π_b hP hMC; let lamMin := lambdaMin Φ μ π_b
    let t_α := stateMixingTime P π_b hP hMC α
    markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀) (K * T)
        (fun h ↦ ‖alg1TruncQ R γ Φ (fun _ ↦ α) 0 K T h - optimalQ P R γ hP hγ₀.le hγ₁‖) ≤
      γ ^ T * ‖optimalQ P R γ hP hγ₀.le hγ₁‖ +
        2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / (√lamMin * (1 - γ) ^ 2) +
        24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ) ^ 2) +
        approxError P R γ Φ μ π_b / (1 - γ) := by
  have hzero : vecTrunc (truncRadius γ) (linApprox Φ (0 : E d)) = 0 := by
    rw [linApprox_zero, vecTrunc_eq_self_iff (truncRadius_nonneg hγ₁), norm_zero]
    exact truncRadius_nonneg hγ₁
  have h := thm_main_finite_sample_bound hP hR hγ₀ hγ₁ hRank hΦ hMC hμ₀ hα_pos hα_le hK 0 T
  rwa [hzero, zero_sub, norm_neg] at h

/-- Convergence to $Q^*$ without approximation error when $\Phi \theta$ is surjective. -/
theorem thm_main_of_surjective {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    {Φ : Matrix (S × A) (Fin d) ℝ} {π_b : Matrix S A ℝ} {μ₀ : S → ℝ} (hP : IsMDPTransition P)
    (hR : IsBoundedReward R) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hRank : HasFullColumnRank Φ)
    (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b) (hμ₀ : IsProbDist μ₀)
    (hSurj : Function.Surjective (linApprox Φ)) {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * (1 - γ) ^ 2 / 130)
    {K : ℕ} (hK : stateMixingTime P π_b hP hMC α + 1 ≤ K) (θHat₀ : E d) (T : ℕ) :
    let lamMin := lambdaMin Φ (stationaryDist P π_b hP hMC) π_b
    let t_α := stateMixingTime P π_b hP hMC α
    markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀) (K * T)
        (fun h ↦
          ‖alg1TruncQ R γ Φ (fun _ ↦ α) θHat₀ K T h - optimalQ P R γ hP hγ₀.le hγ₁‖) ≤
      γ ^ T * ‖vecTrunc (truncRadius γ) (linApprox Φ θHat₀) - optimalQ P R γ hP hγ₀.le hγ₁‖ +
        2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / (√lamMin * (1 - γ) ^ 2) +
        24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ) ^ 2) := by
  have h := thm_main_finite_sample_bound hP hR hγ₀ hγ₁ hRank hΦ hMC hμ₀ hα_pos hα_le hK θHat₀ T
  dsimp only at h ⊢
  rwa [approxError_eq_zero_of_surjective hP hR hγ₀.le hγ₁ hRank
    (saWeight_pos_and_sum hP hMC).1 hSurj, zero_div, add_zero] at h

/-- Convergence to $Q^*$ for arbitrary $\hat{\theta}_0$ and $T \ge 0$ under Bellman completeness
on the $\ell_\infty$-ball $B_r$. See `thm_main_zero_init_of_bellman_complete_bound` and
`thm_main_zero_init_of_bellman_complete_converges` for $\mathcal{W}$-completeness from
$\hat{\theta}_0 = 0$, and `SubspaceApproxCounterexample.lean` for counterexamples when
$\hat{\theta}_0 \ne 0$ or on `truncProjBellmanOp` (`triadMDP`). -/
theorem thm_main_of_bellman_complete {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    {Φ : Matrix (S × A) (Fin d) ℝ} {π_b : Matrix S A ℝ} {μ₀ : S → ℝ} (hP : IsMDPTransition P)
    (hR : IsBoundedReward R) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hRank : HasFullColumnRank Φ)
    (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b) (hμ₀ : IsProbDist μ₀)
    (hComp : ∀ Q ∈ linfBall (truncRadius γ), bellmanOp P R γ Q ∈ featureSubspace Φ)
    {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * (1 - γ) ^ 2 / 130)
    {K : ℕ} (hK : stateMixingTime P π_b hP hMC α + 1 ≤ K) (θHat₀ : E d) (T : ℕ) :
    let μ := stationaryDist P π_b hP hMC
    let lamMin := lambdaMin Φ μ π_b; let t_α := stateMixingTime P π_b hP hMC α
    markovHistoryExpect (tripleTransitionMatrix P π_b)
        (tripleInitialDist P π_b μ₀) (K * T) (fun h ↦
          ‖alg1TruncQ R γ Φ (fun _ ↦ α) θHat₀ K T h - optimalQ P R γ hP hγ₀.le hγ₁‖) ≤
      γ ^ T * ‖vecTrunc (truncRadius γ) (linApprox Φ θHat₀) - optimalQ P R γ hP hγ₀.le hγ₁‖ +
        2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / (√lamMin * (1 - γ) ^ 2) +
        24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ) ^ 2) := by
  have h := thm_main_finite_sample_bound hP hR hγ₀ hγ₁ hRank hΦ hMC hμ₀ hα_pos hα_le hK θHat₀ T
  dsimp only at h ⊢
  rwa [approxError_eq_zero_of_bellman_complete hP hR hγ₀.le hγ₁ hRank
    (saWeight_pos_and_sum hP hMC).1 hComp, zero_div, add_zero] at h

/-- Finite-horizon bound for all $T \ge 0$ at zero initialization $\hat{\theta}_0 = 0$ under
$\mathcal{W}$-completeness ($\mathcal{H}(\mathcal{W}) \subseteq \mathcal{W}$) via concentration
around the unclipped deterministic Bellman iterates $\mathcal{H}^t(0) \in \mathcal{W} \cap B_r$.
-/
theorem thm_main_zero_init_of_bellman_complete_bound {P : A → Matrix S S ℝ} {R : S × A → ℝ}
    {γ : ℝ} {Φ : Matrix (S × A) (Fin d) ℝ} {π_b : Matrix S A ℝ} {μ₀ : S → ℝ}
    (hP : IsMDPTransition P) (hR : IsBoundedReward R) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hRank : HasFullColumnRank Φ) (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b)
    (hμ₀ : IsProbDist μ₀) (hComp : ∀ Q ∈ featureSubspace Φ, bellmanOp P R γ Q ∈ featureSubspace Φ)
    {α : ℝ} (hα_pos : 0 < α)
    (hStep : α * ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ) ≤
      lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * (1 - γ) ^ 2 / 130)
    {K : ℕ} (hK : stateMixingTime P π_b hP hMC α + 1 ≤ K) (T : ℕ) :
    let μ := stationaryDist P π_b hP hMC
    let lamMin := lambdaMin Φ μ π_b; let t_α := stateMixingTime P π_b hP hMC α
    markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀) (K * T)
        (fun h ↦ ‖alg1TruncQ R γ Φ (fun _ ↦ α) 0 K T h - optimalQ P R γ hP hγ₀.le hγ₁‖) ≤
      γ ^ T * ‖optimalQ P R γ hP hγ₀.le hγ₁‖ +
        (∑ i ∈ Finset.range T, (γ / √lamMin) ^ i) *
          (2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / (√lamMin * (1 - γ)) +
            24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ))) := by
  classical
  intro μ lamMin t_α
  rcases saWeight_pos_and_sum hP hMC with ⟨hW, hsum⟩
  let P_tr := tripleTransitionMatrix P π_b; let ν₀ := tripleInitialDist P π_b μ₀
  let hP_tr := isStochasticMatrix_tripleTransitionMatrix hP hMC.isStochasticMatrix
  let hν₀ := isProbDist_tripleInitialDist hP hMC.isStochasticMatrix hμ₀
  let Qstar := optimalQ P R γ hP hγ₀.le hγ₁
  let Qdet (t : ℕ) : S × A → ℝ := (bellmanOp P R γ)^[t] 0
  have hQdet_mem : ∀ t : ℕ, Qdet t ∈ featureSubspace Φ := by
    intro t; induction t with
    | zero => exact mem_featureSubspace_iff.mpr ⟨0, linApprox_zero Φ⟩
    | succ t ih =>
      rw [show Qdet (t + 1) = bellmanOp P R γ (Qdet t) from
        Function.iterate_succ_apply' _ t 0]
      exact hComp (Qdet t) ih
  have hQdet_norm : ∀ t : ℕ, ‖Qdet t‖ ≤ truncRadius γ := by
    intro t; induction t with
    | zero => simp [Qdet, truncRadius_nonneg hγ₁]
    | succ t ih =>
      rw [show Qdet (t + 1) = bellmanOp P R γ (Qdet t) from
        Function.iterate_succ_apply' _ t 0]
      exact norm_bellmanOp_le_truncRadius hP hR hγ₀.le hγ₁ ih
  have hTP_Qdet : ∀ t : ℕ, truncProjBellmanOp P R γ Φ μ π_b (Qdet t) = Qdet (t + 1) := fun t ↦ by
    have hs : bellmanOp P R γ (Qdet t) = Qdet (t + 1) :=
      (Function.iterate_succ_apply' _ t 0).symm
    rw [truncProjBellmanOp_def, hs, projW_eq_self_of_mem hRank hW (hQdet_mem (t + 1)),
      (vecTrunc_eq_self_iff (truncRadius_nonneg hγ₁)).mpr (hQdet_norm (t + 1))]
  have hQdet_dist : ∀ t : ℕ, ‖Qdet t - Qstar‖ ≤ γ ^ t * ‖Qstar‖ := by
    intro t; induction t with
    | zero => simp [Qdet]
    | succ t ih =>
      have hs : Qdet (t + 1) - Qstar = bellmanOp P R γ (Qdet t) - bellmanOp P R γ Qstar := by
        rw [show Qdet (t + 1) = bellmanOp P R γ (Qdet t) from
          Function.iterate_succ_apply' _ t 0, bellmanOp_optimalQ hP hγ₀.le hγ₁]
      rw [hs, pow_succ']
      exact (norm_bellmanOp_sub_le (R := R) hP hγ₀.le _ _).trans
        ((mul_le_mul_of_nonneg_left ih hγ₀.le).trans_eq (mul_assoc _ _ _).symm)
  let κ : ℝ := γ / √lamMin
  have hκ_nn : 0 ≤ κ := div_nonneg hγ₀.le (Real.sqrt_nonneg _)
  let D_err (t : ℕ) := markovHistoryExpect P_tr ν₀ (K * t)
    (fun h ↦ ‖alg1TruncQ R γ Φ (fun _ ↦ α) 0 K t h - Qdet t‖)
  let δ_err (i : ℕ) := markovHistoryExpect P_tr ν₀ (K * (i + 1)) (fun h ↦
    ‖alg1TruncQ R γ Φ (fun _ ↦ α) 0 K (i + 1) h - truncProjBellmanOp P R γ Φ μ π_b
      (alg1TruncQ R γ Φ (fun _ ↦ α) 0 K i (takePrefix h))‖)
  have hD : ∀ t : ℕ, D_err t ≤ ∑ i ∈ Finset.range t, κ ^ (t - 1 - i) * δ_err i := by
    intro t; induction t with
    | zero =>
      dsimp [D_err]; rw [markovHistoryExpect_zero hν₀]
      simp [Qdet, alg1TruncQ_zero, vecTrunc_eq_self_iff (truncRadius_nonneg hγ₁),
        truncRadius_nonneg hγ₁]
    | succ t ih =>
      have hstep : D_err (t + 1) ≤ κ * D_err t + δ_err t := by
        refine (markovHistoryExpect_mono hP_tr hν₀ (k := K * t + K) (φ₂ := fun h ↦
          κ * ‖alg1TruncQ R γ Φ (fun _ ↦ α) 0 K t (takePrefix h) - Qdet t‖ +
          ‖alg1TruncQ R γ Φ (fun _ ↦ α) 0 K (t + 1) h - truncProjBellmanOp P R γ Φ μ π_b
            (alg1TruncQ R γ Φ (fun _ ↦ α) 0 K t (takePrefix h))‖) fun h ↦ ?_).trans_eq ?_
        · let Qp := alg1TruncQ R γ Φ (fun _ ↦ α) 0 K t (takePrefix h)
          let Qn := alg1TruncQ R γ Φ (fun _ ↦ α) 0 K (t + 1) h
          rw [← hTP_Qdet t]
          exact ((norm_sub_le_norm_sub_add_norm_sub Qn (truncProjBellmanOp P R γ Φ μ π_b Qp)
            (truncProjBellmanOp P R γ Φ μ π_b (Qdet t))).trans (add_le_add le_rfl
              (norm_truncProjBellmanOp_sub_le (R := R) hP hγ₀.le hRank hΦ hW hsum Qp
                (Qdet t)))).trans_eq (add_comm _ _)
        · dsimp [D_err, δ_err, P_tr, ν₀]
          rw [markovHistoryExpect_add, markovHistoryExpect_const_mul,
            markovHistoryExpect_takePrefix hP_tr (tripleInitialDist P π_b μ₀) (K * t) K
              (fun h₀ ↦ ‖alg1TruncQ R γ Φ (fun _ ↦ α) 0 K t h₀ - Qdet t‖)]
          rfl
      have hsum_δ : ∑ i ∈ Finset.range (t + 1), κ ^ (t - i) * δ_err i =
          κ * (∑ i ∈ Finset.range t, κ ^ (t - 1 - i) * δ_err i) + δ_err t := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_; have := Finset.mem_range.mp hi
        rw [show t - i = (t - 1 - i) + 1 by omega, pow_succ', mul_assoc]
      simp only [Nat.add_sub_cancel]
      have hmul := mul_le_mul_of_nonneg_left ih hκ_nn
      linarith
  let innerB := 2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) /
      (√lamMin * (1 - γ)) + 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ))
  have hsum_le : ∑ i ∈ Finset.range T, κ ^ (T - 1 - i) * δ_err i ≤
      (∑ i ∈ Finset.range T, κ ^ i) * innerB := by
    calc ∑ i ∈ Finset.range T, κ ^ (T - 1 - i) * δ_err i
        ≤ ∑ i ∈ Finset.range T, κ ^ (T - 1 - i) * innerB := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (alg1TruncQ_step_expect_le hP hR hγ₀.le hγ₁ hRank hΦ hMC hμ₀
            hα_pos hStep hK 0 i) (pow_nonneg hκ_nn _)
      _ = (∑ i ∈ Finset.range T, κ ^ (T - 1 - i)) * innerB := (Finset.sum_mul _ _ _).symm
      _ = (∑ i ∈ Finset.range T, κ ^ i) * innerB := by
          rw [Finset.sum_range_reflect (fun j ↦ κ ^ j) T]
  have hfinal : markovHistoryExpect P_tr ν₀ (K * T)
      (fun h ↦ ‖alg1TruncQ R γ Φ (fun _ ↦ α) 0 K T h - Qstar‖) ≤ D_err T + γ ^ T * ‖Qstar‖ := by
    refine (markovHistoryExpect_mono hP_tr hν₀ (φ₂ := fun h ↦
      ‖alg1TruncQ R γ Φ (fun _ ↦ α) 0 K T h - Qdet T‖ + γ ^ T * ‖Qstar‖) fun h ↦
      (norm_sub_le_norm_sub_add_norm_sub (alg1TruncQ R γ Φ (fun _ ↦ α) 0 K T h)
        (Qdet T) Qstar).trans (add_le_add le_rfl (hQdet_dist T))).trans_eq ?_
    dsimp [D_err, P_tr, ν₀]
    rw [markovHistoryExpect_add, markovHistoryExpect_const hP_tr hν₀ _ (K * T)]
  exact hfinal.trans
    ((add_le_add ((hD T).trans hsum_le) le_rfl).trans_eq (add_comm _ _))

/-- Asymptotic convergence to $Q^*$ from zero initialization $\hat{\theta}_0 = 0$ under
$\mathcal{W}$-completeness ($\mathcal{H}(\mathcal{W}) \subseteq \mathcal{W}$), taking
$T \to \infty$, then $\alpha \to 0$, then $K \to \infty$. -/
theorem thm_main_zero_init_of_bellman_complete_converges {P : A → Matrix S S ℝ}
    {R : S × A → ℝ} {γ : ℝ} {Φ : Matrix (S × A) (Fin d) ℝ} {π_b : Matrix S A ℝ} {μ₀ : S → ℝ}
    (hP : IsMDPTransition P) (hR : IsBoundedReward R) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hRank : HasFullColumnRank Φ) (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b)
    (hμ₀ : IsProbDist μ₀) (hComp : ∀ Q ∈ featureSubspace Φ, bellmanOp P R γ Q ∈ featureSubspace Φ) :
    ∀ ε > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ α₀ > 0, ∀ α ∈ Set.Ioo (0 : ℝ) α₀,
      α ≤ lambdaMin Φ (stationaryDist P π_b hP hMC) π_b * (1 - γ) ^ 2 / 130 ∧
      ∃ K₀ : ℕ, ∀ K ≥ K₀, stateMixingTime P π_b hP hMC α + 1 ≤ K ∧
        markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀) (K * T)
          (fun h ↦ ‖alg1TruncQ R γ Φ (fun _ ↦ α) 0 K T h - optimalQ P R γ hP hγ₀.le hγ₁‖) < ε := by
  intro ε hε
  rcases saWeight_pos_and_sum hP hMC with ⟨hW, hsum⟩
  let μ := stationaryDist P π_b hP hMC; let lamMin := lambdaMin Φ μ π_b
  let Qstar := optimalQ P R γ hP hγ₀.le hγ₁
  have hLam_pos : 0 < lamMin := lambdaMin_pos hRank hW
  have hLam_le : lamMin ≤ 1 := lambdaMin_le_one hΦ (fun sa ↦ (hW sa).le) hsum
  have hγ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hsqrt_pos : 0 < √lamMin := Real.sqrt_pos.mpr hLam_pos
  obtain ⟨C, hC, ρ, hρ, hMix⟩ := exists_stateMixingTime_log_bound hP hMC
  have hlogρ : 0 < Real.log (1 / ρ) := Real.log_pos (one_lt_one_div hρ.1 hρ.2)
  let B_Q : ℝ := max 1 ‖Qstar‖
  have hBQ_pos : 0 < B_Q := lt_of_lt_of_le one_pos (le_max_left 1 _)
  obtain ⟨T₀, hT₀⟩ := exists_pow_lt_of_lt_one (div_pos (div_pos hε two_pos) hBQ_pos) hγ₁
  refine ⟨T₀, fun T hT ↦ ?_⟩
  let M : ℝ := 1 + ∑ i ∈ Finset.range T, (γ / √lamMin) ^ i
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range T, (γ / √lamMin) ^ i :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (div_nonneg hγ₀.le hsqrt_pos.le) _
  have hM_ge1 : 1 ≤ M := le_add_of_nonneg_right hsum_nn
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM_ge1
  let stepLim : ℝ := lamMin * (1 - γ) ^ 2 / 130
  have hstepLim_pos : 0 < stepLim := by positivity
  let target : ℝ := min stepLim ((ε * lamMin * (1 - γ) / (96 * M)) ^ 2)
  have htarget_pos : 0 < target := lt_min hstepLim_pos (by positivity)
  let L : ℝ := 2 * √C / Real.log (1 / ρ) + 2
  have hL_pos : 0 < L := by positivity
  let α₀ : ℝ := min (min 1 stepLim) ((target / L) ^ 2)
  refine ⟨α₀, lt_min (lt_min one_pos hstepLim_pos) (by positivity), fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := hα.1
  have hα_lt_1 : α < 1 := hα.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hα_le : α ≤ stepLim := (hα.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hα_lt_sq : α < (target / L) ^ 2 := hα.2.trans_le (min_le_right _ _)
  have hsqrtα_lt : √α < target / L := by
    rw [← Real.sqrt_sq (div_pos htarget_pos hL_pos).le]
    exact Real.sqrt_lt_sqrt hα_pos.le hα_lt_sq
  let t_α := stateMixingTime P π_b hP hMC α
  have hmix_bound : α * ((t_α + 1 : ℕ) : ℝ) ≤ L * √α := by
    have hlog_le : Real.log (C / α) ≤ 2 * √(C / α) := by
      have hsq : C / α = √(C / α) ^ 2 := (Real.sq_sqrt (div_pos hC hα_pos).le).symm
      nth_rw 1 [hsq]; rw [Real.log_pow, Nat.cast_ofNat]
      have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hC hα_pos))
      linarith
    let u : ℝ := 2 * √(C / α) / Real.log (1 / ρ)
    have hu_nn : 0 ≤ u := by positivity
    have hceil_le : (t_α : ℝ) ≤ u + 1 := by
      have h1 : (t_α : ℝ) ≤ (Nat.ceil u : ℝ) := by
        exact_mod_cast (hMix hα_pos).trans
          (Nat.ceil_mono (div_le_div_of_nonneg_right hlog_le hlogρ.le))
      exact h1.trans (Nat.ceil_lt_add_one hu_nn).le
    have ht1 : ((t_α + 1 : ℕ) : ℝ) ≤ u + 2 := by push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_left ht1 hα_pos.le
    have hαu : α * u = (2 * √C / Real.log (1 / ρ)) * √α := by
      dsimp [u]; rw [Real.sqrt_div hC.le α]
      have hsqα : √α * √α = α := Real.mul_self_sqrt hα_pos.le
      field_simp [hlogρ.ne', (Real.sqrt_pos.mpr hα_pos).ne']; nlinarith
    have h2α : 2 * α ≤ 2 * √α := by
      have hle1 : √α ≤ 1 := Real.sqrt_le_one.mpr hα_lt_1.le
      nlinarith [Real.mul_self_sqrt hα_pos.le, Real.sqrt_nonneg α, hle1]
    dsimp [L]; nlinarith [hαu, h2α]
  have hmix_lt_target : α * ((t_α + 1 : ℕ) : ℝ) < target :=
    hmix_bound.trans_lt ((mul_lt_mul_of_pos_left hsqrtα_lt hL_pos).trans_eq
      (mul_div_cancel₀ _ hL_pos.ne'))
  have hStep : α * ((t_α + 1 : ℕ) : ℝ) ≤ stepLim :=
    (hmix_lt_target.le).trans (min_le_left _ _)
  have hE3_lt : M * (24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ))) < ε / 4 := by
    have hsq_lt : α * ((t_α + 1 : ℕ) : ℝ) < (ε * lamMin * (1 - γ) / (96 * M)) ^ 2 :=
      hmix_lt_target.trans_le (min_le_right _ _)
    have hsqrt_lt : √(α * ((t_α + 1 : ℕ) : ℝ)) < ε * lamMin * (1 - γ) / (96 * M) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε * lamMin * (1 - γ) / (96 * M))]
      exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
    have hquot_lt : 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ)) < ε / (4 * M) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hm := mul_lt_mul_of_pos_left hsqrt_lt (by positivity : 0 < 24 * (4 * M))
      calc 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) * (4 * M)
          = (24 * (4 * M)) * √(α * ((t_α + 1 : ℕ) : ℝ)) := by ring
        _ < (24 * (4 * M)) * (ε * lamMin * (1 - γ) / (96 * M)) := hm
        _ = ε * (lamMin * (1 - γ)) := by field_simp [hM_pos.ne']; ring
    calc M * (24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ)))
        < M * (ε / (4 * M)) := mul_lt_mul_of_pos_left hquot_lt hM_pos
      _ = ε / 4 := by field_simp [hM_pos.ne']
  have h1m_pos : 0 < 1 - lamMin * α := by
    have hsq1 : (1 - γ) ^ 2 ≤ 1 := pow_le_one₀ (n := 2) hγ_pos.le (by linarith)
    have hα_le' : α ≤ lamMin * (1 - γ) ^ 2 / 130 := hα_le
    have h1 : lamMin * α ≤ 1 / 130 := by
      nlinarith [mul_le_mul hLam_le hsq1 (sq_nonneg _) zero_le_one]
    linarith
  have h1m_lt : 1 - lamMin * α < 1 := by nlinarith [mul_pos hLam_pos hα_pos]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < ε * √lamMin * (1 - γ) / (8 * M)) h1m_lt
  refine ⟨hα_le, (t_α + 1) + 2 * n, fun K hK_ge ↦ ?_⟩
  have hK : t_α + 1 ≤ K := by omega
  have hE1_lt : γ ^ T * ‖Qstar‖ < ε / 2 := by
    have hpow : γ ^ T ≤ γ ^ T₀ := pow_le_pow_of_le_one hγ₀.le hγ₁.le hT
    calc γ ^ T * ‖Qstar‖ ≤ γ ^ T₀ * B_Q := mul_le_mul hpow (le_max_right 1 _) (norm_nonneg _)
          (pow_nonneg hγ₀.le T₀)
      _ < ((ε / 2) / B_Q) * B_Q := mul_lt_mul_of_pos_right hT₀ hBQ_pos
      _ = ε / 2 := div_mul_cancel₀ (ε / 2) hBQ_pos.ne'
  have hE2_lt : M * (2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) /
      (√lamMin * (1 - γ))) < ε / 4 := by
    have hexp_le : (n : ℝ) ≤ ((K - (t_α + 1) : ℕ) : ℝ) / 2 := by
      have hle : 2 * n ≤ K - (t_α + 1) := by omega
      have hle' : ((2 * n : ℕ) : ℝ) ≤ ((K - (t_α + 1) : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at hle'; linarith
    have hrpow : (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) ≤ (1 - lamMin * α) ^ n := by
      rw [← Real.rpow_natCast (1 - lamMin * α) n]
      exact Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_lt.le hexp_le
    have hlt : (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) <
        ε * √lamMin * (1 - γ) / (8 * M) := hrpow.trans_lt hn
    have hquot_lt : 2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) /
        (√lamMin * (1 - γ)) < ε / (4 * M) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hm := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * (4 * M))
      calc 2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) * (4 * M)
          = (2 * (4 * M)) * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) := by ring
        _ < (2 * (4 * M)) * (ε * √lamMin * (1 - γ) / (8 * M)) := hm
        _ = ε * (√lamMin * (1 - γ)) := by field_simp [hM_pos.ne']; ring
    calc M * (2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / (√lamMin * (1 - γ)))
        < M * (ε / (4 * M)) := mul_lt_mul_of_pos_left hquot_lt hM_pos
      _ = ε / 4 := by field_simp [hM_pos.ne']
  have hbound := thm_main_zero_init_of_bellman_complete_bound hP hR hγ₀ hγ₁ hRank hΦ hMC hμ₀ hComp
    hα_pos hStep hK T
  dsimp only at hbound
  have hinner_nn : 0 ≤ 2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) /
      (√lamMin * (1 - γ)) + 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ)) :=
    add_nonneg (div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg h1m_pos.le _)) (by positivity))
      (by positivity)
  have hsum_le_M : ∑ i ∈ Finset.range T, (γ / √lamMin) ^ i ≤ M := le_add_of_nonneg_left zero_le_one
  have hMmul : (∑ i ∈ Finset.range T, (γ / √lamMin) ^ i) *
      (2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / (√lamMin * (1 - γ)) +
        24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ))) ≤
      M * (2 * (1 - lamMin * α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / (√lamMin * (1 - γ)) +
        24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (lamMin * (1 - γ))) :=
    mul_le_mul_of_nonneg_right hsum_le_M hinner_nn
  refine ⟨hK, hbound.trans_lt (by rw [mul_add] at hMmul; linarith)⟩


/-! ### Part 3: Sample Complexity and Sharp $(1 - \gamma)^{-5}$ Lower Bound -/

/-- Explicit sample complexity construction achieving error $\varepsilon +
\mathcal{E}_{\mathrm{approx}} / (1 - \gamma)$ under geometric total-variation mixing. -/
theorem thm_main_sample_complexity {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    {Φ : Matrix (S × A) (Fin d) ℝ} {π_b : Matrix S A ℝ} {μ₀ : S → ℝ} (hP : IsMDPTransition P)
    (hR : IsBoundedReward R) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hRank : HasFullColumnRank Φ)
    (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b) (hμ₀ : IsProbDist μ₀)
    {C ρ : ℝ} (hC : 1 ≤ C) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hGeom : ∀ k : ℕ, (inducedStateMatrix P π_b).maxTvDist (stationaryDist P π_b hP hMC) k ≤
      C * ρ ^ k) {ε : ℝ} (hε : 0 < ε) :
    let ε₁ := min ε 1; let r₁ρ := 1 / Real.log (1 / ρ)
    let μ := stationaryDist P π_b hP hMC; let lamMin := lambdaMin Φ μ π_b
    let a := lamMin ^ 2 * (1 - γ) ^ 4 * ε₁ ^ 2 / (5184 * (1 + r₁ρ))
    let L := max 1 (Real.log (C / a) * r₁ρ + 2)
    let M_log := Real.log (6 / (√lamMin * (1 - γ) ^ 2 * ε₁)); let α := a / L
    let K := stateMixingTime P π_b hP hMC α + 1 + Nat.ceil (2 * M_log / (lamMin * α))
    let T := Nat.ceil (Real.log (3 / ((1 - γ) * ε₁)) / (1 - γ))
    (0 < α ∧ α ≤ lamMin * (1 - γ) ^ 2 / 130) ∧ stateMixingTime P π_b hP hMC α + 1 ≤ K ∧
      markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀) (K * T)
          (fun h ↦ ‖alg1TruncQ R γ Φ (fun _ ↦ α) 0 K T h - optimalQ P R γ hP hγ₀.le hγ₁‖) ≤
        ε + approxError P R γ Φ μ π_b / (1 - γ) ∧
      (K : ℝ) ≤ (1 + r₁ρ) * L + 1 +
        (10368 * (1 + r₁ρ) * L * M_log) / (lamMin ^ 3 * (1 - γ) ^ 4 * ε₁ ^ 2) ∧
      (T : ℝ) ≤ Real.log (3 / ((1 - γ) * ε₁)) / (1 - γ) + 1 ∧
      ((K * T : ℕ) : ℝ) ≤ (((1 + r₁ρ) * L + 1) +
        (10368 * (1 + r₁ρ) * L * M_log) / (lamMin ^ 3 * (1 - γ) ^ 4 * ε₁ ^ 2)) *
          (Real.log (3 / ((1 - γ) * ε₁)) / (1 - γ) + 1) := by
  intro ε₁ r₁ρ μ lamMin a L M_log α K T
  rcases saWeight_pos_and_sum hP hMC with ⟨hW, hsum⟩
  have hLam_pos : 0 < lamMin := lambdaMin_pos hRank hW
  have hLam_le : lamMin ≤ 1 := lambdaMin_le_one hΦ (fun sa ↦ (hW sa).le) hsum
  have hγ_pos := sub_pos.mpr hγ₁; have hγ_lt : 1 - γ < 1 := by linarith
  have hε₁_pos : 0 < ε₁ := lt_min hε one_pos; have hε₁_le1 : ε₁ ≤ 1 := min_le_right ε 1
  have hr₁ρ_pos : 0 < r₁ρ := div_pos one_pos (Real.log_pos (one_lt_one_div hρ.1 hρ.2))
  have ha_pos : 0 < a := by positivity
  have hL_ge1 : 1 ≤ L := le_max_left 1 _; have hL_pos : 0 < L := lt_of_lt_of_le one_pos hL_ge1
  have hα_pos : 0 < α := div_pos ha_pos hL_pos
  have hα_le_a : α ≤ a := div_le_self ha_pos.le hL_ge1
  have h1mγ_sq : (1 - γ) ^ 2 ≤ 1 := pow_le_one₀ (n := 2) hγ_pos.le hγ_lt.le
  have ha_lt_one : a < 1 := (div_lt_one (by positivity)).mpr <| by
    have h1 := pow_le_one₀ (n := 2) hLam_pos.le hLam_le
    have h2 := pow_le_one₀ (n := 4) hγ_pos.le hγ_lt.le
    nlinarith [mul_le_mul h1 h2 (by positivity) zero_le_one]
  have hα_le : α ≤ lamMin * (1 - γ) ^ 2 / 130 := by
    have ha2 : a ≤ lamMin ^ 2 * (1 - γ) ^ 4 * ε₁ ^ 2 / 5184 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    have hsub : lamMin * (1 - γ) ^ 2 * ε₁ ^ 2 ≤ 1 := by
      nlinarith [mul_le_mul hLam_le h1mγ_sq (by positivity) zero_le_one]
    have hnum : lamMin ^ 2 * (1 - γ) ^ 4 * ε₁ ^ 2 ≤ lamMin * (1 - γ) ^ 2 :=
      (by ring : lamMin ^ 2 * (1 - γ) ^ 4 * ε₁ ^ 2 =
        (lamMin * (1 - γ) ^ 2) * (lamMin * (1 - γ) ^ 2 * ε₁ ^ 2)) ▸
        (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (mul_one _)
    exact hα_le_a.trans (ha2.trans ((div_le_div_of_nonneg_right hnum (by norm_num)).trans
      (by gcongr; norm_num)))
  have hK : stateMixingTime P π_b hP hMC α + 1 ≤ K := Nat.le_add_right _ _
  have hM_pos : 0 < M_log := Real.log_pos ((one_lt_div (by positivity)).mpr <| by
    have := mul_le_mul (Real.sqrt_le_one.mpr hLam_le) h1mγ_sq (by positivity) zero_le_one
    nlinarith)
  have hT_log_pos : 0 < Real.log (3 / ((1 - γ) * ε₁)) / (1 - γ) :=
    div_pos (Real.log_pos ((one_lt_div (by positivity)).mpr (by nlinarith))) hγ_pos
  have hmix_le : ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ) ≤ (1 + r₁ρ) * L := by
    have hceil := mixingTime_le_ceil_log (lt_of_lt_of_le one_pos hC) hρ hα_pos hGeom
    have hlog_nn : 0 ≤ Real.log (C / α) / Real.log (1 / ρ) := div_nonneg
      (Real.log_pos ((one_lt_div hα_pos).mpr ((hα_le_a.trans_lt ha_lt_one).trans_le hC))).le
      (Real.log_pos (one_lt_one_div hρ.1 hρ.2)).le
    have hlt := (Nat.cast_le (α := ℝ).mpr hceil).trans (Nat.ceil_lt_add_one hlog_nn).le
    rw [← stateMixingTime_def] at hlt
    have hlog_eq : Real.log (C / α) / Real.log (1 / ρ) + 2 =
        (Real.log (C / a) * r₁ρ + 2) + Real.log L * r₁ρ := by
      rw [show C / α = (C / a) * L by dsimp [α]; field_simp [ha_pos.ne', hL_pos.ne'],
        Real.log_mul (div_pos (lt_of_lt_of_le one_pos hC) ha_pos).ne' hL_pos.ne']
      dsimp [r₁ρ]; ring
    have h1 : ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ) ≤
        (Real.log (C / a) * r₁ρ + 2) + Real.log L * r₁ρ := by push_cast; linarith
    exact h1.trans ((add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_right
      ((Real.log_le_sub_one_of_pos hL_pos).trans (sub_le_self L zero_le_one))
      hr₁ρ_pos.le)).trans_eq (by ring))
  have hK_le : (K : ℝ) ≤ (1 + r₁ρ) * L + 1 +
      (10368 * (1 + r₁ρ) * L * M_log) / (lamMin ^ 3 * (1 - γ) ^ 4 * ε₁ ^ 2) := by
    have hceil_K := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * M_log / (lamMin * α))).le
    have hdiv_eq : 2 * M_log / (lamMin * α) = (10368 * (1 + r₁ρ) * L * M_log) /
        (lamMin ^ 3 * (1 - γ) ^ 4 * ε₁ ^ 2) := by
      dsimp [α, a]; field_simp [hLam_pos.ne', hγ_pos.ne', hε₁_pos.ne', hL_pos.ne']; ring
    have hKcast : (K : ℝ) = ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ) +
        (Nat.ceil (2 * M_log / (lamMin * α)) : ℝ) := by dsimp [K]; push_cast; ring
    linarith [hKcast, hmix_le, hceil_K, hdiv_eq]
  have hT_le : (T : ℝ) ≤ Real.log (3 / ((1 - γ) * ε₁)) / (1 - γ) + 1 :=
    (Nat.ceil_lt_add_one hT_log_pos.le).le
  have hKT_le : ((K * T : ℕ) : ℝ) ≤ (((1 + r₁ρ) * L + 1) +
      (10368 * (1 + r₁ρ) * L * M_log) / (lamMin ^ 3 * (1 - γ) ^ 4 * ε₁ ^ 2)) *
        (Real.log (3 / ((1 - γ) * ε₁)) / (1 - γ) + 1) := by
    rw [Nat.cast_mul]; exact mul_le_mul hK_le hT_le (Nat.cast_nonneg T) (by positivity)
  have hE1 : γ ^ T * ‖optimalQ P R γ hP hγ₀.le hγ₁‖ ≤ ε₁ / 3 := by
    have hmul := (div_le_iff₀' hγ_pos).mp
      (Nat.le_ceil (Real.log (3 / ((1 - γ) * ε₁)) / (1 - γ)))
    have hγT : γ ^ T ≤ (1 - γ) * ε₁ / 3 := by
      calc γ ^ T = (1 - (1 - γ)) ^ (T : ℝ) := by rw [sub_sub_cancel, Real.rpow_natCast]
        _ ≤ Real.exp (-Real.log (3 / ((1 - γ) * ε₁))) :=
          one_sub_rpow_le_of_mul_ge (by linarith) (Nat.cast_nonneg T) hmul
        _ = (1 - γ) * ε₁ / 3 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    exact (mul_le_mul hγT ((norm_optimalQ_le_truncRadius hP hR hγ₀.le hγ₁).trans_eq
      (truncRadius_def γ)) (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hγ_pos.ne'])
  have hE2 : 2 * (1 - lamMin * α) ^ (((K - (stateMixingTime P π_b hP hMC α + 1) : ℕ) : ℝ) / 2) /
      (√lamMin * (1 - γ) ^ 2) ≤ ε₁ / 3 := by
    have h1m : 0 ≤ 1 - lamMin * α := one_sub_lamMin_mul_nonneg hP hγ₀.le hγ₁ hRank hΦ hMC hα_le
    let m : ℝ := ((K - (stateMixingTime P π_b hP hMC α + 1) : ℕ) : ℝ) / 2
    have hceil : 2 * M_log / (lamMin * α) ≤
        ((K - (stateMixingTime P π_b hP hMC α + 1) : ℕ) : ℝ) := by
      rw [show K - (stateMixingTime P π_b hP hMC α + 1) =
        Nat.ceil (2 * M_log / (lamMin * α)) by dsimp [K]; omega]
      exact Nat.le_ceil _
    have hm_ge : M_log ≤ (lamMin * α) * m := by
      rw [mul_div_assoc] at hceil
      have h1 := mul_le_mul_of_nonneg_left (by dsimp [m]; linarith : M_log / (lamMin * α) ≤ m)
        (mul_pos hLam_pos hα_pos).le
      rwa [mul_div_cancel₀ _ (mul_pos hLam_pos hα_pos).ne'] at h1
    have hpow : (1 - lamMin * α) ^ m ≤ √lamMin * (1 - γ) ^ 2 * ε₁ / 6 :=
      (one_sub_rpow_le_of_mul_ge h1m (by positivity) hm_ge).trans_eq <| by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two)
      (by positivity)).trans_eq
      (by field_simp [(Real.sqrt_pos.mpr hLam_pos).ne', hγ_pos.ne']; ring)
  have hE3 : 24 * √(α * ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ)) /
      (lamMin * (1 - γ) ^ 2) ≤ ε₁ / 3 := by
    have hprod : α * ((stateMixingTime P π_b hP hMC α + 1 : ℕ) : ℝ) ≤
        (lamMin * (1 - γ) ^ 2 * ε₁ / 72) ^ 2 :=
      (mul_le_mul_of_nonneg_left hmix_le hα_pos.le).trans_eq <| by
        dsimp [α, a]; field_simp [hL_pos.ne']; ring
    have hsq := (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
      (by positivity)).trans_eq (by field_simp [hLam_pos.ne', hγ_pos.ne']; ring)
  exact ⟨⟨hα_pos, hα_le⟩, hK,
    (thm_main_zero_init hP hR hγ₀ hγ₁ hRank hΦ hMC hμ₀ hα_pos hα_le hK T).trans
      (by linarith [hE1, hE2, hE3, min_le_left ε 1]), hK_le, hT_le, hKT_le⟩

/-- Unconditional sample complexity corollary deriving $(C, \rho)$ from `IsBehaviorPolicyMC`. -/
theorem thm_main_sample_complexity_of_isBehaviorPolicyMC {P : A → Matrix S S ℝ} {R : S × A → ℝ}
    {γ : ℝ} {Φ : Matrix (S × A) (Fin d) ℝ} {π_b : Matrix S A ℝ} {μ₀ : S → ℝ}
    (hP : IsMDPTransition P) (hR : IsBoundedReward R) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hRank : HasFullColumnRank Φ) (hΦ : IsNormalizedFeature Φ) (hMC : IsBehaviorPolicyMC P π_b)
    (hμ₀ : IsProbDist μ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (1 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ α : ℝ, ∃ K T : ℕ,
      let ε₁ := min ε 1; let r₁ρ := 1 / Real.log (1 / ρ)
      let μ := stationaryDist P π_b hP hMC; let lamMin := lambdaMin Φ μ π_b
      let a := lamMin ^ 2 * (1 - γ) ^ 4 * ε₁ ^ 2 / (5184 * (1 + r₁ρ))
      let L := max 1 (Real.log (C / a) * r₁ρ + 2)
      let M_log := Real.log (6 / (√lamMin * (1 - γ) ^ 2 * ε₁))
      (0 < α ∧ α ≤ lamMin * (1 - γ) ^ 2 / 130) ∧ stateMixingTime P π_b hP hMC α + 1 ≤ K ∧
        markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀) (K * T)
            (fun h ↦ ‖alg1TruncQ R γ Φ (fun _ ↦ α) 0 K T h - optimalQ P R γ hP hγ₀.le hγ₁‖) ≤
          ε + approxError P R γ Φ μ π_b / (1 - γ) ∧
        (K : ℝ) ≤ (1 + r₁ρ) * L + 1 +
          (10368 * (1 + r₁ρ) * L * M_log) / (lamMin ^ 3 * (1 - γ) ^ 4 * ε₁ ^ 2) ∧
        (T : ℝ) ≤ Real.log (3 / ((1 - γ) * ε₁)) / (1 - γ) + 1 ∧
        ((K * T : ℕ) : ℝ) ≤ (((1 + r₁ρ) * L + 1) +
          (10368 * (1 + r₁ρ) * L * M_log) / (lamMin ^ 3 * (1 - γ) ^ 4 * ε₁ ^ 2)) *
            (Real.log (3 / ((1 - γ) * ε₁)) / (1 - γ) + 1) := by
  obtain ⟨C₀, _, ρ, hρ, hGeom⟩ := exists_geometric_mixing_of_isBehaviorPolicyMC hP hMC
  refine ⟨max C₀ 1, le_max_right C₀ 1, ρ, hρ, _, _, _,
    thm_main_sample_complexity hP hR hγ₀ hγ₁ hRank hΦ hMC hμ₀ (le_max_right C₀ 1) hρ (fun k ↦
      (hGeom k).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (pow_nonneg hρ.1.le k))) hε⟩

end MainBody

/-- Lower bound on `K`, `T`, and total samples `K * T` implied by the finite-sample bound when
$\lambda_{\min} = 1$ and $\|\hat{Q}_0 - Q^*\|_\infty = (1 - \gamma)^{-1}$, establishing
$(1 - \gamma)^{-5}$ dependence of `K * T`. -/
theorem thm_main_bound_sample_complexity_lower {γ ε α : ℝ} {t_α K T : ℕ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (1 - γ))
    (hα_pos : 0 < α) (hα_le : α ≤ (1 - γ) ^ 2 / 130) (hK : t_α + 1 ≤ K)
    (hBound : γ ^ T * (1 / (1 - γ)) +
        2 * (1 - α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / (1 - γ) ^ 2 +
        24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (1 - γ) ^ 2 ≤ ε) :
    Real.log (1 / ((1 - γ) * ε)) / Real.log (1 / γ) ≤ (T : ℝ) ∧
      (γ / (1 - γ)) * Real.log (1 / ((1 - γ) * ε)) ≤ (T : ℝ) ∧
      (576 / ((1 - γ) ^ 4 * ε ^ 2)) * Real.log (2 / ((1 - γ) ^ 2 * ε)) ≤ (K : ℝ) ∧
      (576 * γ / ((1 - γ) ^ 5 * ε ^ 2)) * Real.log (2 / ((1 - γ) ^ 2 * ε)) *
        Real.log (1 / ((1 - γ) * ε)) ≤ ((K * T : ℕ) : ℝ) := by
  rcases hγ with ⟨hγ₀, hγ₁⟩; have hγ_pos := sub_pos.mpr hγ₁
  have h1mγ_sq : (1 - γ) ^ 2 ≤ 1 := pow_le_one₀ (n := 2) hγ_pos.le (by linarith)
  have h1mα_pos : 0 < 1 - α := by linarith
  have hE1_nn : 0 ≤ γ ^ T * (1 / (1 - γ)) := by positivity
  have hE2_nn : 0 ≤ 2 * (1 - α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / (1 - γ) ^ 2 :=
    div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg h1mα_pos.le _)) (sq_nonneg _)
  have hE3_nn : 0 ≤ 24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (1 - γ) ^ 2 := by positivity
  have hlogγ_pos := Real.log_pos (one_lt_one_div hγ₀ hγ₁)
  have hlog1_nn : 0 ≤ Real.log (1 / ((1 - γ) * ε)) := Real.log_nonneg <|
    (one_le_div (mul_pos hγ_pos hε_pos)).mpr
      ((mul_le_mul_of_nonneg_left hε_le hγ_pos.le).trans_eq (mul_one_div_cancel hγ_pos.ne'))
  have hlog2_nn : 0 ≤ Real.log (2 / ((1 - γ) ^ 2 * ε)) := Real.log_nonneg <|
    (one_le_div (by positivity)).mpr <| by
      have h1 := (mul_le_mul_of_nonneg_left hε_le (sq_nonneg (1 - γ))).trans_eq
        (by field_simp [hγ_pos.ne'] : (1 - γ) ^ 2 * (1 / (1 - γ)) = 1 - γ)
      linarith
  have hT1 : Real.log (1 / ((1 - γ) * ε)) / Real.log (1 / γ) ≤ (T : ℝ) := by
    have h1 : γ ^ T ≤ (1 - γ) * ε := by
      have hE1 : γ ^ T * (1 / (1 - γ)) ≤ ε := by linarith
      rw [mul_one_div, div_le_iff₀ hγ_pos] at hE1; linarith
    have hlog := Real.log_le_log (pow_pos hγ₀ T) h1
    rw [Real.log_pow, log_eq_neg_log_one_div γ, log_eq_neg_log_one_div ((1 - γ) * ε)] at hlog
    exact (div_le_iff₀ hlogγ_pos).mpr (by linarith)
  have hT2 : (γ / (1 - γ)) * Real.log (1 / ((1 - γ) * ε)) ≤ (T : ℝ) := by
    have hlog_le := (Real.log_le_sub_one_of_pos (one_div_pos.mpr hγ₀)).trans_eq
      (by field_simp [hγ₀.ne'] : 1 / γ - 1 = (1 - γ) / γ)
    have hinv : γ / (1 - γ) ≤ 1 / Real.log (1 / γ) := by
      rw [div_le_div_iff₀ hγ_pos hlogγ_pos, one_mul]
      exact (mul_le_mul_of_nonneg_left hlog_le hγ₀.le).trans_eq (mul_div_cancel₀ _ hγ₀.ne')
    exact (mul_le_mul_of_nonneg_right hinv hlog1_nn).trans <|
      by rw [mul_comm, ← div_eq_mul_one_div]; exact hT1
  have hα_upper : α ≤ (1 - γ) ^ 4 * ε ^ 2 / 576 := by
    have hsq := Real.sqrt_le_sqrt (le_mul_of_one_le_right hα_pos.le
      (Nat.one_le_cast.mpr (Nat.le_add_left 1 t_α)))
    have h24 : 24 * √α ≤ (1 - γ) ^ 2 * ε := by
      have := (div_le_iff₀ (sq_pos_of_pos hγ_pos)).mp (by linarith :
        24 * √(α * ((t_α + 1 : ℕ) : ℝ)) / (1 - γ) ^ 2 ≤ ε)
      linarith [mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 24)]
    have hpow := pow_le_pow_left₀ (by positivity) (by linarith : √α ≤ (1 - γ) ^ 2 * ε / 24) 2
    rw [Real.sq_sqrt hα_pos.le, div_pow, mul_pow, ← pow_mul] at hpow
    exact hpow.trans_eq (by norm_num)
  have hK_lb : (576 / ((1 - γ) ^ 4 * ε ^ 2)) * Real.log (2 / ((1 - γ) ^ 2 * ε)) ≤ (K : ℝ) := by
    have hpow : (1 - α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) ≤ (1 - γ) ^ 2 * ε / 2 := by
      have := (div_le_iff₀ (sq_pos_of_pos hγ_pos)).mp (by linarith :
        2 * (1 - α) ^ (((K - (t_α + 1) : ℕ) : ℝ) / 2) / (1 - γ) ^ 2 ≤ ε)
      linarith
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos h1mα_pos _) hpow
    rw [Real.log_rpow h1mα_pos, log_eq_neg_log_one_div (1 - α),
      show Real.log ((1 - γ) ^ 2 * ε / 2) = -Real.log (2 / ((1 - γ) ^ 2 * ε)) by
        rw [← inv_div, Real.log_inv]] at hlog
    have hlog_inv : Real.log (1 / (1 - α)) ≤ 2 * α := by
      refine (Real.log_le_sub_one_of_pos (one_div_pos.mpr h1mα_pos)).trans ?_
      rw [show (1 : ℝ) / (1 - α) - 1 = α / (1 - α) by field_simp [h1mα_pos.ne']; ring,
        div_le_iff₀ h1mα_pos]; nlinarith
    have hmul : Real.log (2 / ((1 - γ) ^ 2 * ε)) ≤ ((K - (t_α + 1) : ℕ) : ℝ) * α := by
      have := mul_le_mul_of_nonneg_left hlog_inv
        (by positivity : 0 ≤ (((K - (t_α + 1) : ℕ) : ℝ) / 2))
      linarith
    have hinv_α : 576 / ((1 - γ) ^ 4 * ε ^ 2) ≤ 1 / α := by
      rw [div_le_div_iff₀ (by positivity) hα_pos, one_mul]; linarith
    calc (576 / ((1 - γ) ^ 4 * ε ^ 2)) * Real.log (2 / ((1 - γ) ^ 2 * ε))
        ≤ (1 / α) * (((K - (t_α + 1) : ℕ) : ℝ) * α) :=
          mul_le_mul hinv_α hmul hlog2_nn (by positivity)
      _ = ((K - (t_α + 1) : ℕ) : ℝ) := by field_simp [hα_pos.ne']
      _ ≤ (K : ℝ) := by rw [Nat.cast_sub hK]; linarith
  refine ⟨hT1, hT2, hK_lb, ?_⟩
  rw [Nat.cast_mul]
  exact (mul_le_mul hK_lb hT2 (by positivity) (Nat.cast_nonneg K)).trans_eq'
    (by field_simp [hγ_pos.ne', hε_pos.ne'])

end Papers.arxiv_2203_02628
end
