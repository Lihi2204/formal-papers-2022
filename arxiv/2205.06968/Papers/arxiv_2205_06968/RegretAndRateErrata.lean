module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenting Liu, Jinlong Lei, Peng Yi, Yiguang
   Hong, "No-regret learning for repeated non-cooperative games with lossy bandits",
   arXiv:2205.06968 (v1), https://arxiv.org/abs/2205.06968. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06968.BiasAndDriftErrata

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Formal Disproofs for Regret Jensen Reversal and Literal `√N` Regret Bounds

Public `0-sorry`, standard-Lean-axioms disproofs of two regret discrepancies in
`arXiv:2205.06968v1` on genuine `IsConcaveLipschitzGame` and `isLossyBanditNoise_canonical`
instances satisfying all standing and local hypotheses:

* `theorem1_proof_jensen_reversal_counterexample`: refutes the Proof of Theorem 1 step
  (`0514_auto_bandit.tex:1551`) invoking Jensen's inequality in reverse (`𝔼[max] ≤ max 𝔼`),
  giving `pseudoRegret = 1/8 < 3/8 = 𝔼[cumRegret]` (and the same strict gap for linearized
  gradient regret).
* `theorem1_and_corollary1_literal_sqrtN_counterexample`: refutes both the literal `√N` Theorem 1
  regret bound (`\label{regret}`, `0514_auto_bandit.tex:820-826`) and the literal `√N`
  Corollary 1 polynomial regret bound (`\label{no-regret}`, `0514_auto_bandit.tex:857-864`,
  both `pseudoRegret` and `𝔼[cumRegret]`).
-/

public section

namespace Papers.arxiv_2205_06968

open Filter MeasureTheory GameTheory Optimization
open TauCeti.Probability (uniformSphereMeasure uniformBallMeasure integral_id_uniformBallMeasure)
open scoped Topology InnerProductSpace Asymptotics

/-! ### 1. Shared 1D Euclidean, Quadratic Concavity, and Integral Helpers -/

section SharedErrataHelpers

private lemma e1_norm_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma e1_inner_eq (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  simp [PiLp.inner_apply, mul_comm]

private lemma e1_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext j; obtain rfl : j = 0 := Subsingleton.elim j 0; exact h

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [left; right] <;> rfl

private lemma concaveOn_const_add_inner_sub_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} (hS : Convex ℝ S) (C : ℝ) (v : E) {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ S (fun y : E ↦ C + ⟪v, y⟫_ℝ - c * ‖y‖ ^ 2) := by
  refine ⟨hS, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hnorm_id :
      a * ‖x‖ ^ 2 + (1 - a) * ‖y‖ ^ 2 - ‖a • x + (1 - a) • y‖ ^ 2 =
        a * (1 - a) * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    ring
  have hlin_id : ⟪v, a • x + (1 - a) • y⟫_ℝ = a * ⟪v, x⟫_ℝ + (1 - a) * ⟪v, y⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hdiff :
      (C + ⟪v, a • x + (1 - a) • y⟫_ℝ - c * ‖a • x + (1 - a) • y‖ ^ 2) -
        (a • (C + ⟪v, x⟫_ℝ - c * ‖x‖ ^ 2) + (1 - a) • (C + ⟪v, y⟫_ℝ - c * ‖y‖ ^ 2)) =
        c * (a * (1 - a) * ‖x - y‖ ^ 2) := by
    dsimp only [smul_eq_mul]; rw [hlin_id]
    have hns : ‖a • x + (1 - a) • y‖ ^ 2 =
        a * ‖x‖ ^ 2 + (1 - a) * ‖y‖ ^ 2 - a * (1 - a) * ‖x - y‖ ^ 2 := by linarith
    rw [hns]; ring
  have hnn : 0 ≤ c * (a * (1 - a) * ‖x - y‖ ^ 2) := by positivity
  linarith

private lemma hasGradientAt_const_add_inner_sub_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C c : ℝ) (v y : E) :
    HasGradientAt (fun z : E ↦ C + ⟪v, z⟫_ℝ - c * ‖z‖ ^ 2) (v - (2 * c) • y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun z : E ↦ C + ⟪v, z⟫_ℝ) (innerSL ℝ v) y :=
    ((innerSL ℝ v).hasFDerivAt).const_add C
  have h2 : HasFDerivAt (fun z : E ↦ c * ‖z‖ ^ 2) (c • (2 • innerSL ℝ y)) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul c
  convert h1.sub h2 using 1
  ext w
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left,
    real_inner_smul_left]
  ring

private lemma abs_max_zero_sub_max_zero_le (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · simp [max_eq_right hu, max_eq_right hv]
  · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu]
    linarith [le_abs_self (u - v)]
  · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv]
    linarith [neg_le_abs (u - v)]
  · simp [max_eq_left hu, max_eq_left hv]

end SharedErrataHelpers

/-! ### 2. Erratum 3: Proof of Theorem 1 Jensen-Reversal Counterexample -/

section JensenReversalErratum

private noncomputable def errJenA : ActionSets (fun _ : Fin 2 ↦ 1) :=
  fun _ ↦ Metric.closedBall 0 1

private noncomputable def errJenU : UtilityFn (fun _ : Fin 2 ↦ 1) :=
  fun i x ↦ if i = 0 then x 0 0 * x 1 0 else -(1 / 2 : ℝ) * (x 1 0) ^ 2

private lemma errJen_partialGrad0 (a : ProfileSpace (fun _ : Fin 2 ↦ 1)) :
    partialGrad errJenU 0 a = WithLp.toLp 2 (fun _ ↦ a 1 0) := by
  rw [partialGrad_apply]
  have hfun : (fun y : ActionSpace (fun _ : Fin 2 ↦ 1) 0 ↦
      errJenU 0 (Function.update (WithLp.ofLp a) 0 y)) =
      fun y ↦ 0 + ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ a 1 0), y⟫_ℝ - (0 : ℝ) * ‖y‖ ^ 2 := by
    ext y; simp [errJenU, e1_inner_eq, mul_comm]
  rw [hfun, (hasGradientAt_const_add_inner_sub_mul_norm_sq 0 (0 : ℝ) _ (a 0)).gradient]
  apply e1_ext; simp

private lemma errJen_partialGrad1 (a : ProfileSpace (fun _ : Fin 2 ↦ 1)) :
    partialGrad errJenU 1 a = -a 1 := by
  rw [partialGrad_apply]
  have hfun : (fun y : ActionSpace (fun _ : Fin 2 ↦ 1) 1 ↦
      errJenU 1 (Function.update (WithLp.ofLp a) 1 y)) =
      fun y ↦ 0 + ⟪(0 : ActionSpace (fun _ : Fin 2 ↦ 1) 1), y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    ext y; simp [errJenU, show (1 : Fin 2) ≠ 0 by decide, e1_norm_eq, sq_abs]
  rw [hfun, (hasGradientAt_const_add_inner_sub_mul_norm_sq 0 (1 / 2 : ℝ) 0 (a 1)).gradient]
  apply e1_ext; norm_num [smul_eq_mul]

private lemma errJen_isGame :
    IsConcaveLipschitzGame errJenA (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) errJenU := by
  refine ⟨fun _ ↦ Nat.one_pos, fun _ ↦ zero_lt_one,
    fun _ ↦ Metric.ball_subset_closedBall, fun _ ↦ isCompact_closedBall 0 1,
    fun _ ↦ convex_closedBall 0 1, fun i ↦ ?_, fun i x _ ↦ ?_, fun i x _ ↦ ?_,
    fun _ ↦ zero_le_one, fun i a a' _ _ ↦ ?_⟩
  · refine Continuous.continuousOn ?_
    have hm0 : Continuous (fun x : ∀ j, ActionSpace (fun _ : Fin 2 ↦ 1) j ↦ x 0 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_apply 0)
    have hm1 : Continuous (fun x : ∀ j, ActionSpace (fun _ : Fin 2 ↦ 1) j ↦ x 1 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_apply 1)
    rcases fin2_cases i with rfl | rfl
    · change Continuous (fun x : ∀ j, ActionSpace (fun _ : Fin 2 ↦ 1) j ↦ x 0 0 * x 1 0)
      exact hm0.mul hm1
    · change Continuous
        (fun x : ∀ j, ActionSpace (fun _ : Fin 2 ↦ 1) j ↦ -(1 / 2 : ℝ) * (x 1 0) ^ 2)
      exact continuous_const.mul (hm1.pow 2)
  · rcases fin2_cases i with rfl | rfl
    · have hfun : (fun y ↦ errJenU 0 (Function.update x 0 y)) =
          fun y ↦ 0 + ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ x 1 0), y⟫_ℝ - (0 : ℝ) * ‖y‖ ^ 2 := by
        ext y; simp [errJenU, e1_inner_eq, mul_comm]
      rw [hfun]
      exact concaveOn_const_add_inner_sub_mul_norm_sq (convex_closedBall 0 1) 0 _ le_rfl
    · have hfun : (fun y ↦ errJenU 1 (Function.update x 1 y)) =
          fun y ↦ 0 + ⟪(0 : ActionSpace (fun _ : Fin 2 ↦ 1) 1), y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
        ext y; simp [errJenU, show (1 : Fin 2) ≠ 0 by decide, e1_norm_eq, sq_abs]
      rw [hfun]
      exact concaveOn_const_add_inner_sub_mul_norm_sq (convex_closedBall 0 1) 0 _ (by norm_num)
  · rcases fin2_cases i with rfl | rfl
    · have hfun : (fun y ↦ errJenU 0 (Function.update x 0 y)) =
          fun y ↦ 0 + ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ x 1 0), y⟫_ℝ - (0 : ℝ) * ‖y‖ ^ 2 := by
        ext y; simp [errJenU, e1_inner_eq, mul_comm]
      rw [hfun]
      exact (hasGradientAt_const_add_inner_sub_mul_norm_sq 0 (0 : ℝ) _ _).differentiableAt
    · have hfun : (fun y ↦ errJenU 1 (Function.update x 1 y)) =
          fun y ↦ 0 + ⟪(0 : ActionSpace (fun _ : Fin 2 ↦ 1) 1), y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
        ext y; simp [errJenU, show (1 : Fin 2) ≠ 0 by decide, e1_norm_eq, sq_abs]
      rw [hfun]
      exact (hasGradientAt_const_add_inner_sub_mul_norm_sq 0 (1 / 2 : ℝ) 0 _).differentiableAt
  · rcases fin2_cases i with rfl | rfl
    · rw [errJen_partialGrad0, errJen_partialGrad0, one_mul,
        show (WithLp.toLp 2 (fun _ : Fin 1 ↦ a 1 0) -
          WithLp.toLp 2 (fun _ : Fin 1 ↦ a' 1 0)) = a 1 - a' 1 from e1_ext (by simp)]
      exact PiLp.norm_apply_le (a - a') 1
    · rw [errJen_partialGrad1, errJen_partialGrad1, neg_sub_neg, norm_sub_rev, one_mul]
      exact PiLp.norm_apply_le (a - a') 1

private lemma errJen_traj_two {ω : LossyBanditSampleSpace (fun _ : Fin 2 ↦ 1)}
    (hI0 : canonicalISeq (d := fun _ : Fin 2 ↦ 1) 0 1 ω = 1)
    (hI1 : canonicalISeq (d := fun _ : Fin 2 ↦ 1) 1 1 ω = 1) :
    let traj := ogdLbTrajectory errJenA (fun _ ↦ 0) (fun _ ↦ 1) errJenU (fun _ _ _ ↦ 1)
      (fun _ ↦ 1 / 2) (fun _ ↦ 0) canonicalLamSeq canonicalISeq
    let lam1 : ℝ := (canonicalLamSeq (d := fun _ : Fin 2 ↦ 1) 1 1 ω :
      ActionSpace (fun _ : Fin 2 ↦ 1) 1) 0
    traj 2 ω 0 = WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ) * lam1) ∧
      traj 2 ω 1 = WithLp.toLp 2 (fun _ ↦ -(1 / 4 : ℝ) * lam1) := by
  intro traj lam1
  let lam0 : ℝ := (canonicalLamSeq (d := fun _ : Fin 2 ↦ 1) 0 1 ω :
    ActionSpace (fun _ : Fin 2 ↦ 1) 0) 0
  have hlam0_abs : |lam0| = 1 := by
    rw [← e1_norm_eq]; exact norm_eq_of_mem_sphere (canonicalLamSeq 0 1 ω)
  have hlam0_sq : lam0 ^ 2 = 1 := (sq_abs lam0).symm.trans (by rw [hlam0_abs, one_pow])
  have hlam1_abs : |lam1| = 1 := by
    rw [← e1_norm_eq]; exact norm_eq_of_mem_sphere (canonicalLamSeq 1 1 ω)
  have hlam1_sq : lam1 ^ 2 = 1 := (sq_abs lam1).symm.trans (by rw [hlam1_abs, one_pow])
  have happ (j : Fin 2) : appliedAction (d := fun _ : Fin 2 ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
      (1 / 2) 0 (canonicalLamSeq · 1 ω) j =
      (1 / 2 : ℝ) • (canonicalLamSeq j 1 ω : ActionSpace (fun _ : Fin 2 ↦ 1) j) := by
    rw [appliedAction_eq_shrunkAction_add]; simp [shrunkAction_apply]
  have hg0 : spsaGradEst (d := fun _ : Fin 2 ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) errJenU (1 / 2) 0
      (canonicalLamSeq · 1 ω) 0 = WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ) * lam1) := by
    apply e1_ext
    simp only [spsaGradEst_apply, errJenU, ↓reduceIte, happ, PiLp.smul_apply, smul_eq_mul]
    calc (((1 : ℕ) : ℝ) / (1 / 2 : ℝ) * ((1 / 2 * lam0) * (1 / 2 * lam1))) * lam0
        = (1 / 2 : ℝ) * lam0 ^ 2 * lam1 := by ring
      _ = (1 / 2 : ℝ) * lam1 := by rw [hlam0_sq, mul_one]
  have hg1 : spsaGradEst (d := fun _ : Fin 2 ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) errJenU (1 / 2) 0
      (canonicalLamSeq · 1 ω) 1 = WithLp.toLp 2 (fun _ ↦ -(1 / 4 : ℝ) * lam1) := by
    apply e1_ext
    simp only [spsaGradEst_apply, errJenU, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, happ,
      PiLp.smul_apply, smul_eq_mul]
    calc (((1 : ℕ) : ℝ) / (1 / 2 : ℝ) * (-(1 / 2 : ℝ) * (1 / 2 * lam1) ^ 2)) * lam1
        = -(1 / 4 : ℝ) * lam1 ^ 2 * lam1 := by ring
      _ = -(1 / 4 : ℝ) * lam1 := by rw [hlam1_sq, mul_one]
  have hmem0 : WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ) * lam1) ∈ errJenA 0 := by
    rw [errJenA, Metric.mem_closedBall, dist_zero_right, e1_norm_eq, abs_mul,
      abs_of_nonneg (by norm_num), hlam1_abs]
    norm_num
  have hmem1 : WithLp.toLp 2 (fun _ : Fin 1 ↦ -(1 / 4 : ℝ) * lam1) ∈ errJenA 1 := by
    rw [errJenA, Metric.mem_closedBall, dist_zero_right, e1_norm_eq, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num), hlam1_abs]
    norm_num
  have hstep : ∀ i : Fin 2, traj 2 ω i = if canonicalISeq i 1 ω = 1 then projActionSet (errJenA i)
      (0 + (1 : ℝ) • spsaGradEst (fun _ ↦ 0) (fun _ ↦ 1) errJenU (1 / 2) 0
        (canonicalLamSeq · 1 ω) i) else 0 := fun i ↦ by
    dsimp only [traj]
    rw [ogdLbTrajectory_succ_of_pos errJenA (fun _ ↦ 0) (fun _ ↦ 1) errJenU (fun _ _ _ ↦ 1)
      (fun _ ↦ 1 / 2) (fun _ ↦ 0) canonicalLamSeq canonicalISeq (k := 1) le_rfl,
      ogdLbTrajectory_one, ogdLbStep_apply]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hstep 0, ite_eq_left_iff.mpr (by rw [hI0]; norm_num), zero_add, one_smul, hg0,
      projActionSet_eq_hilbertProjection (errJen_isGame.nonempty 0) (errJen_isGame.isComplete 0)
        (errJen_isGame.convex 0),
      hilbertProjection_eq_self (errJen_isGame.nonempty 0) (errJen_isGame.isComplete 0)
        (errJen_isGame.convex 0) hmem0]
  · rw [hstep 1, ite_eq_left_iff.mpr (by rw [hI1]; norm_num), zero_add, one_smul, hg1,
      projActionSet_eq_hilbertProjection (errJen_isGame.nonempty 1) (errJen_isGame.isComplete 1)
        (errJen_isGame.convex 1),
      hilbertProjection_eq_self (errJen_isGame.nonempty 1) (errJen_isGame.isComplete 1)
        (errJen_isGame.convex 1) hmem1]

/-- **Refutation of the Proof of Theorem 1 Jensen-reversal claim (`0514_auto_bandit.tex:1551`)**:
on a 2-player, 1D bilinear/quadratic concave Lipschitz game (`A_i = [-1, 1]`, `u_0(x) = x_0 x_1`,
`u_1(x) = -x_1^2 / 2`) starting at `(0, 0)` with `p = (1, 1)`, `γ = 1`, `δ = 1 / 2`, `K = 2`,
both `pseudoRegret = 1 / 8 < 3 / 8 = 𝔼[cumRegret]` and `max_{a'} 𝔼[∑ ⟪g_0, a' - a_0⟫] = 1 / 8
< 3 / 8 = 𝔼[max_{a'} ∑ ⟪g_0, a' - a_0⟫]`, directly refuting the reversal `𝔼[max] ≤ max 𝔼`. -/
theorem theorem1_proof_jensen_reversal_counterexample :
    let A : ActionSets (fun _ : Fin 2 ↦ 1) := fun _ ↦ Metric.closedBall 0 1
    let c : ∀ i, ActionSpace (fun _ : Fin 2 ↦ 1) i := fun _ ↦ 0
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let L : Fin 2 → ℝ := fun _ ↦ 1
    let p : Fin 2 → ℝ := fun _ ↦ 1
    let u : UtilityFn (fun _ : Fin 2 ↦ 1) :=
      fun i x ↦ if i = 0 then x 0 0 * x 1 0 else -(1 / 2 : ℝ) * (x 1 0) ^ 2
    let a₁ : LossyBanditSampleSpace (fun _ : Fin 2 ↦ 1) → ProfileSpace (fun _ : Fin 2 ↦ 1) :=
      fun _ ↦ 0
    let γ_seq : Fin 2 → ℕ → LossyBanditSampleSpace (fun _ : Fin 2 ↦ 1) → ℝ := fun _ _ _ ↦ 1
    let δ_seq : ℕ → ℝ := fun _ ↦ 1 / 2
    let ℙ := lossyBanditMeasure (fun _ : Fin 2 ↦ 1) p
    let traj := ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq
    let linPseudo := sSup ((fun a' ↦ ∑ k ∈ Finset.Icc 1 2,
      ∫ ω, ⟪partialGrad u 0 (traj k ω), a' - traj k ω 0⟫_ℝ ∂ℙ) '' A 0)
    let expLinMax := ∫ ω, sSup ((fun a' ↦ ∑ k ∈ Finset.Icc 1 2,
      ⟪partialGrad u 0 (traj k ω), a' - traj k ω 0⟫_ℝ) '' A 0) ∂ℙ
    IsConcaveLipschitzGame A c r L u ∧
      IsLossyBanditNoise ℙ A p a₁ canonicalLamSeq canonicalISeq ∧
      IsChannelAdaptedStep a₁ canonicalLamSeq canonicalISeq ℙ γ_seq ∧
      (0 < δ_seq 1 ∧ ∀ j, δ_seq 1 < r j) ∧
      pseudoRegret A u ℙ traj 0 2 = 1 / 8 ∧
      ∫ ω, cumRegret A u (fun k ↦ traj k ω) 0 2 ∂ℙ = 3 / 8 ∧
      linPseudo = 1 / 8 ∧ expLinMax = 3 / 8 ∧
      pseudoRegret A u ℙ traj 0 2 < ∫ ω, cumRegret A u (fun k ↦ traj k ω) 0 2 ∂ℙ ∧
      linPseudo < expLinMax := by
  intro A c r L p u a₁ γ_seq δ_seq ℙ traj linPseudo expLinMax
  have hmem0 : (0 : ProfileSpace (fun _ : Fin 2 ↦ 1)) ∈ piLpStrategySet errJenA := by
    rw [mem_piLpStrategySet_iff]; intro i; simp [errJenA]
  have hnoise := isLossyBanditNoise_canonical (A := errJenA) (d := fun _ : Fin 2 ↦ 1) (p := p)
    (fun _ ↦ Nat.one_pos) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hmem0
  have := hnoise.isProbabilityMeasure
  have hadapt : IsChannelAdaptedStep a₁ canonicalLamSeq canonicalISeq ℙ γ_seq :=
    isChannelAdaptedStep_of_deterministic a₁ canonicalLamSeq canonicalISeq ℙ (fun _ _ ↦ 1)
  have hae0 := ae_canonicalISeq_eq_one (A := errJenA) (fun _ ↦ Nat.one_pos) hmem0 0 1 le_rfl
  have hae1 := ae_canonicalISeq_eq_one (A := errJenA) (fun _ ↦ Nat.one_pos) hmem0 1 1 le_rfl
  have hsum2_u (ω : LossyBanditSampleSpace (fun _ : Fin 2 ↦ 1)) (a' : ActionSpace _ 0) :
      (∑ k ∈ Finset.Icc 1 2, (errJenU 0 (Function.update (traj k ω).ofLp 0 a') -
        errJenU 0 (traj k ω).ofLp)) =
        a' 0 * (traj 2 ω 1 0) - (traj 2 ω 0 0) * (traj 2 ω 1 0) := by
    rw [Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton]
    simp only [traj, ogdLbTrajectory_one, a₁, PiLp.zero_apply, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), errJenU, ↓reduceIte, mul_zero,
      sub_self, zero_add]
  have hsum2_g (ω : LossyBanditSampleSpace (fun _ : Fin 2 ↦ 1)) (a' : ActionSpace _ 0) :
      (∑ k ∈ Finset.Icc 1 2, ⟪partialGrad errJenU 0 (traj k ω), a' - traj k ω 0⟫_ℝ) =
        a' 0 * (traj 2 ω 1 0) - (traj 2 ω 0 0) * (traj 2 ω 1 0) := by
    rw [Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton,
      errJen_partialGrad0, errJen_partialGrad0]
    simp only [traj, ogdLbTrajectory_one, a₁, PiLp.zero_apply, e1_inner_eq, PiLp.sub_apply,
      zero_mul, zero_add]
    ring
  have hae_expr : ∀ᵐ ω ∂ℙ, ∀ a' : ActionSpace (fun _ : Fin 2 ↦ 1) 0,
      a' 0 * (traj 2 ω 1 0) - (traj 2 ω 0 0) * (traj 2 ω 1 0) =
        -(1 / 4 : ℝ) * (canonicalLamSeq (d := fun _ : Fin 2 ↦ 1) 1 1 ω :
          ActionSpace (fun _ : Fin 2 ↦ 1) 1) 0 * a' 0 + 1 / 8 := by
    filter_upwards [hae0, hae1] with ω hI0 hI1 a'
    obtain ⟨ht0, ht1⟩ := errJen_traj_two hI0 hI1
    have hlam1_abs : |(canonicalLamSeq (d := fun _ : Fin 2 ↦ 1) 1 1 ω :
        ActionSpace (fun _ : Fin 2 ↦ 1) 1) 0| = 1 := by
      rw [← e1_norm_eq]; exact norm_eq_of_mem_sphere (canonicalLamSeq 1 1 ω)
    have hlam1_sq : ((canonicalLamSeq (d := fun _ : Fin 2 ↦ 1) 1 1 ω :
        ActionSpace (fun _ : Fin 2 ↦ 1) 1) 0) ^ 2 = 1 :=
      (sq_abs _).symm.trans (by rw [hlam1_abs, one_pow])
    have ht0' : traj 2 ω 0 = WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ) *
        (canonicalLamSeq (d := fun _ : Fin 2 ↦ 1) 1 1 ω :
          ActionSpace (fun _ : Fin 2 ↦ 1) 1) 0) := ht0
    have ht1' : traj 2 ω 1 = WithLp.toLp 2 (fun _ ↦ -(1 / 4 : ℝ) *
        (canonicalLamSeq (d := fun _ : Fin 2 ↦ 1) 1 1 ω :
          ActionSpace (fun _ : Fin 2 ↦ 1) 1) 0) := ht1
    rw [ht0', ht1']; dsimp only
    set lam1 : ℝ := (canonicalLamSeq (d := fun _ : Fin 2 ↦ 1) 1 1 ω :
      ActionSpace (fun _ : Fin 2 ↦ 1) 1) 0
    change lam1 ^ 2 = 1 at hlam1_sq
    calc a' 0 * (-(1 / 4 : ℝ) * lam1) - ((1 / 2 : ℝ) * lam1) * (-(1 / 4 : ℝ) * lam1)
        = -(1 / 4 : ℝ) * lam1 * a' 0 + (1 / 8 : ℝ) * lam1 ^ 2 := by ring
      _ = _ := by rw [hlam1_sq, mul_one]
  have hint_const (a' : ActionSpace (fun _ : Fin 2 ↦ 1) 0) :
      ∫ ω, (a' 0 * (traj 2 ω 1 0) - (traj 2 ω 0 0) * (traj 2 ω 1 0)) ∂ℙ = 1 / 8 := by
    have hlam_zero : ∫ ω, (canonicalLamSeq (d := fun _ : Fin 2 ↦ 1) 1 1 ω :
        ActionSpace (fun _ : Fin 2 ↦ 1) 1) 0 ∂ℙ = 0 :=
      integral_canonicalLam_zero_coord (A := errJenA) (fun _ ↦ Nat.one_pos) p
        (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hmem0 1 1 le_rfl rfl
    rw [integral_congr_ae (hae_expr.mono fun ω hω ↦ hω a')]
    have hint_l : Integrable (fun ω ↦ (canonicalLamSeq (d := fun _ : Fin 2 ↦ 1) 1 1 ω :
        ActionSpace (fun _ : Fin 2 ↦ 1) 1) 0) ℙ :=
      Integrable.of_bound
        ((EuclideanSpace.proj (0 : Fin 1) :
          ActionSpace (fun _ : Fin 2 ↦ 1) 1 →L[ℝ] ℝ).continuous.measurable.comp
          (continuous_subtype_val.measurable.comp
            (hnoise.measurable_lam 1 le_rfl))).aestronglyMeasurable
        1 (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, ← e1_norm_eq]
          exact (norm_eq_of_mem_sphere (canonicalLamSeq (d := fun _ : Fin 2 ↦ 1) 1 1 ω)).le)
    have hmul : (fun ω ↦ -(1 / 4 : ℝ) * (canonicalLamSeq (d := fun _ : Fin 2 ↦ 1) 1 1 ω :
          ActionSpace (fun _ : Fin 2 ↦ 1) 1) 0 * a' 0) =
        fun ω ↦ (-(1 / 4 : ℝ) * a' 0) * (canonicalLamSeq (d := fun _ : Fin 2 ↦ 1) 1 1 ω :
          ActionSpace (fun _ : Fin 2 ↦ 1) 1) 0 := by
      ext ω; ring
    rw [integral_add (by rw [hmul]; exact hint_l.const_mul _) (integrable_const _), hmul,
      integral_const_mul, hlam_zero, mul_zero, zero_add, integral_const, probReal_univ, one_smul]
  have hint_diff (a' : ActionSpace _ 0) (ha' : a' ∈ errJenA 0) (k : ℕ) :
      Integrable (fun ω ↦ errJenU 0 (Function.update (traj k ω).ofLp 0 a') -
        errJenU 0 (traj k ω).ofLp) ℙ := by
    have hm := ogdLbTrajectory_mem_piLpStrategySet errJen_isGame γ_seq δ_seq hnoise.a₁_mem
      canonicalLamSeq canonicalISeq k
    have hδp : ∀ s, 1 ≤ s → s < k → 0 < δ_seq s := fun _ _ _ ↦ by norm_num [δ_seq]
    have hδr : ∀ s, 1 ≤ s → s < k → ∀ j, δ_seq s < r j := fun _ _ _ _ ↦ by norm_num [δ_seq, r]
    have htm := (stronglyMeasurable_ogdLbTrajectory errJen_isGame hnoise hadapt
      hδp hδr (k := k)).measurable.mono ((ogdLbFiltration a₁ canonicalLamSeq canonicalISeq).le k)
      le_rfl
    have hp0 : Measurable (fun ω ↦ errJenU 0 (Function.update (traj k ω).ofLp 0 a')) := by
      simp only [errJenU, ↓reduceIte, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      exact measurable_const.mul ((EuclideanSpace.proj (0 : Fin 1) :
        ActionSpace (fun _ : Fin 2 ↦ 1) 1 →L[ℝ] ℝ).continuous.measurable.comp
        ((PiLp.continuous_apply 2 (ActionSpace _) 1).measurable.comp htm))
    have hp1 : Measurable (fun ω ↦ errJenU 0 (traj k ω).ofLp) := by
      simp only [errJenU, ↓reduceIte]
      exact ((EuclideanSpace.proj (0 : Fin 1) :
        ActionSpace (fun _ : Fin 2 ↦ 1) 0 →L[ℝ] ℝ).continuous.measurable.comp
        ((PiLp.continuous_apply 2 (ActionSpace _) 0).measurable.comp htm)).mul
        ((EuclideanSpace.proj (0 : Fin 1) :
          ActionSpace (fun _ : Fin 2 ↦ 1) 1 →L[ℝ] ℝ).continuous.measurable.comp
          ((PiLp.continuous_apply 2 (ActionSpace _) 1).measurable.comp htm))
    refine Integrable.of_bound (hp0.sub hp1).aestronglyMeasurable 2 (.of_forall fun ω ↦ ?_)
    have hk0 : |(traj k ω 0) 0| ≤ 1 := by
      rw [← e1_norm_eq, ← dist_zero_right]
      exact Metric.mem_closedBall.mp ((mem_piLpStrategySet_iff.mp (hm ω)) 0)
    have hk1 : |(traj k ω 1) 0| ≤ 1 := by
      rw [← e1_norm_eq, ← dist_zero_right]
      exact Metric.mem_closedBall.mp ((mem_piLpStrategySet_iff.mp (hm ω)) 1)
    have ha0 : |a' 0| ≤ 1 := by
      rw [← e1_norm_eq, ← dist_zero_right]; exact Metric.mem_closedBall.mp ha'
    simp only [Real.norm_eq_abs, errJenU, ↓reduceIte, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    calc |a' 0 * traj k ω 1 0 - traj k ω 0 0 * traj k ω 1 0|
        ≤ |a' 0 * traj k ω 1 0| + |traj k ω 0 0 * traj k ω 1 0| := abs_sub _ _
      _ = |a' 0| * |traj k ω 1 0| + |traj k ω 0 0| * |traj k ω 1 0| := by
          rw [abs_mul, abs_mul]
      _ ≤ 2 := by
          have h1 : |a' 0| * |traj k ω 1 0| ≤ 1 * |traj k ω 1 0| :=
            mul_le_mul_of_nonneg_right ha0 (abs_nonneg _)
          have h2 : |traj k ω 0 0| * |traj k ω 1 0| ≤ 1 * |traj k ω 1 0| :=
            mul_le_mul_of_nonneg_right hk0 (abs_nonneg _)
          linarith
  have hint_gdiff (a' : ActionSpace _ 0) (ha' : a' ∈ errJenA 0) (k : ℕ) :
      Integrable (fun ω ↦ ⟪partialGrad errJenU 0 (traj k ω), a' - traj k ω 0⟫_ℝ) ℙ := by
    have heq : (fun ω ↦ ⟪partialGrad errJenU 0 (traj k ω), a' - traj k ω 0⟫_ℝ) =
        fun ω ↦ errJenU 0 (Function.update (traj k ω).ofLp 0 a') -
          errJenU 0 (traj k ω).ofLp := funext fun ω ↦ by
      rw [errJen_partialGrad0, e1_inner_eq, PiLp.sub_apply]
      simp only [errJenU, ↓reduceIte, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      ring
    rw [heq]; exact hint_diff a' ha' k
  have hpseudo_val : pseudoRegret errJenA errJenU ℙ traj 0 2 = 1 / 8 := by
    rw [pseudoRegret_apply, Set.image_congr (g := fun _ ↦ (1 / 8 : ℝ)) fun a' ha' ↦ ?_,
      (errJen_isGame.nonempty 0).image_const, csSup_singleton]
    rw [← integral_finsetSum _ fun k _ ↦ hint_diff a' ha' k]
    simp_rw [hsum2_u]; exact hint_const a'
  have hlinPseudo_val : linPseudo = 1 / 8 := by
    dsimp only [linPseudo]
    change sSup ((fun a' ↦ ∑ k ∈ Finset.Icc 1 2,
      ∫ ω, ⟪partialGrad errJenU 0 (traj k ω), a' - traj k ω 0⟫_ℝ ∂ℙ) '' errJenA 0) = 1 / 8
    rw [Set.image_congr (g := fun _ ↦ (1 / 8 : ℝ)) fun a' ha' ↦ ?_,
      (errJen_isGame.nonempty 0).image_const, csSup_singleton]
    rw [← integral_finsetSum _ fun k _ ↦ hint_gdiff a' ha' k]
    simp_rw [hsum2_g]; exact hint_const a'
  have hae_sup : ∀ᵐ ω ∂ℙ, sSup ((fun a' : ActionSpace (fun _ : Fin 2 ↦ 1) 0 ↦ -(1 / 4 : ℝ) *
      (canonicalLamSeq (d := fun _ : Fin 2 ↦ 1) 1 1 ω : ActionSpace (fun _ : Fin 2 ↦ 1) 1) 0 *
        a' 0 + 1 / 8) '' errJenA 0) = 3 / 8 := by
    refine .of_forall fun ω ↦ ?_
    set l1 := (canonicalLamSeq (d := fun _ : Fin 2 ↦ 1) 1 1 ω :
      ActionSpace (fun _ : Fin 2 ↦ 1) 1) 0
    have hl1_abs : |l1| = 1 := by rw [← e1_norm_eq]; exact norm_eq_of_mem_sphere _
    have hl1_sq : l1 ^ 2 = 1 := (sq_abs l1).symm.trans (by rw [hl1_abs, one_pow])
    have hw_mem : WithLp.toLp 2 (fun _ : Fin 1 ↦ -l1) ∈ errJenA 0 := by
      rw [errJenA, Metric.mem_closedBall, dist_zero_right, e1_norm_eq, abs_neg, hl1_abs]
    have hbd : ∀ y ∈ (fun a' : ActionSpace _ 0 ↦
        -(1 / 4 : ℝ) * l1 * a' 0 + 1 / 8) '' errJenA 0, y ≤ 3 / 8 := by
      rintro _ ⟨a', ha', rfl⟩
      have ha0 : |a' 0| ≤ 1 := by
        rw [← e1_norm_eq, ← dist_zero_right]; exact Metric.mem_closedBall.mp ha'
      have hmul_le : |-(1 / 4 : ℝ) * l1 * a' 0| ≤ 1 / 4 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num), hl1_abs, mul_one]
        linarith
      linarith [(le_abs_self _).trans hmul_le]
    refine le_antisymm (csSup_le ⟨_, WithLp.toLp 2 (fun _ ↦ -l1), hw_mem, rfl⟩ hbd)
      ((le_csSup ⟨3 / 8, hbd⟩ ⟨WithLp.toLp 2 (fun _ ↦ -l1), hw_mem, rfl⟩).trans_eq' ?_)
    calc -(1 / 4 : ℝ) * l1 * (WithLp.toLp 2 (fun _ : Fin 1 ↦ -l1)) 0 + 1 / 8
        = (1 / 4 : ℝ) * l1 ^ 2 + 1 / 8 := by simp; ring
      _ = 3 / 8 := by rw [hl1_sq]; norm_num
  have hcum_val : ∫ ω, cumRegret errJenA errJenU (fun k ↦ traj k ω) 0 2 ∂ℙ = 3 / 8 := by
    have hcongr : (fun ω ↦ cumRegret errJenA errJenU (fun k ↦ traj k ω) 0 2) =ᵐ[ℙ]
        fun _ ↦ (3 / 8 : ℝ) := by
      filter_upwards [hae_expr, hae_sup] with ω hω hs
      rw [cumRegret_apply]
      simpa only [hsum2_u, hω] using hs
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  have hexpLin_val : expLinMax = 3 / 8 := by
    dsimp only [expLinMax]
    change ∫ ω, sSup ((fun a' ↦ ∑ k ∈ Finset.Icc 1 2,
      ⟪partialGrad errJenU 0 (traj k ω), a' - traj k ω 0⟫_ℝ) '' errJenA 0) ∂ℙ = 3 / 8
    have hcongr : (fun ω ↦ sSup ((fun a' ↦ ∑ k ∈ Finset.Icc 1 2,
        ⟪partialGrad errJenU 0 (traj k ω), a' - traj k ω 0⟫_ℝ) '' errJenA 0)) =ᵐ[ℙ]
        fun _ ↦ (3 / 8 : ℝ) := by
      filter_upwards [hae_expr, hae_sup] with ω hω hs
      simpa only [hsum2_g, hω] using hs
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  have hpv : pseudoRegret A u ℙ traj 0 2 = 1 / 8 := hpseudo_val
  have hcv : ∫ ω, cumRegret A u (fun k ↦ traj k ω) 0 2 ∂ℙ = 3 / 8 := hcum_val
  exact ⟨errJen_isGame, hnoise, hadapt, ⟨by norm_num [δ_seq], fun _ ↦ by norm_num [δ_seq, r]⟩,
    hpv, hcv, hlinPseudo_val, hexpLin_val, by linarith, by linarith⟩

end JensenReversalErratum

/-! ### 3. Erratum 4: Theorem 1 & Corollary 1 Literal `√N` Counterexample -/

section SqrtNRegretErratum

private noncomputable def errRegA : ActionSets (fun _ : Fin 2 ↦ 1) :=
  fun i ↦ if i = 0 then Metric.closedBall 0 1 else Metric.closedBall 0 10

private noncomputable def errRegL : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0

private noncomputable def errRegU : UtilityFn (fun _ : Fin 2 ↦ 1) :=
  fun i x ↦ if i = 0 then max 0 (x 1 0 - 71 / 8) * x 0 0 else 0

private noncomputable def errRegInit : ProfileSpace (fun _ : Fin 2 ↦ 1) :=
  WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun _ ↦ if i = 0 then (-1 : ℝ) else 10))

private lemma errReg_partialGrad0 (a : ProfileSpace (fun _ : Fin 2 ↦ 1)) :
    partialGrad errRegU 0 a = WithLp.toLp 2 (fun _ ↦ max 0 (a 1 0 - 71 / 8)) := by
  rw [partialGrad_apply]
  have hfun : (fun y : ActionSpace (fun _ : Fin 2 ↦ 1) 0 ↦
      errRegU 0 (Function.update (WithLp.ofLp a) 0 y)) =
      fun y ↦ 0 + ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ max 0 (a 1 0 - 71 / 8)), y⟫_ℝ -
        (0 : ℝ) * ‖y‖ ^ 2 := by
    ext y; simp [errRegU, e1_inner_eq]
  rw [hfun, (hasGradientAt_const_add_inner_sub_mul_norm_sq 0 (0 : ℝ) _ (a 0)).gradient]
  apply e1_ext; simp

private lemma errReg_partialGrad1 (a : ProfileSpace (fun _ : Fin 2 ↦ 1)) :
    partialGrad errRegU 1 a = 0 := by
  rw [partialGrad_apply]
  have hfun : (fun y : ActionSpace (fun _ : Fin 2 ↦ 1) 1 ↦
      errRegU 1 (Function.update (WithLp.ofLp a) 1 y)) =
      fun _ ↦ (0 : ℝ) := by
    ext y; simp [errRegU, show (1 : Fin 2) ≠ 0 by decide]
  rw [hfun]; simp

private lemma errReg_isGame :
    IsConcaveLipschitzGame errRegA (fun _ ↦ 0) (fun _ ↦ 1) errRegL errRegU := by
  refine ⟨fun _ ↦ Nat.one_pos, fun _ ↦ zero_lt_one, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ ?_, fun i x _ ↦ ?_, fun i x _ ↦ ?_, fun i ↦ ?_, fun i a a' _ _ ↦ ?_⟩
  · rcases fin2_cases i with rfl | rfl <;>
      exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  · rcases fin2_cases i with rfl | rfl <;> simp only [errRegA, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide] <;> exact isCompact_closedBall 0 _
  · rcases fin2_cases i with rfl | rfl <;> simp only [errRegA, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide] <;> exact convex_closedBall 0 _
  · refine Continuous.continuousOn ?_
    rcases fin2_cases i with rfl | rfl
    · have hm0 : Continuous (fun x : ∀ j, ActionSpace (fun _ : Fin 2 ↦ 1) j ↦ x 0 0) :=
        (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_apply 0)
      have hm1 : Continuous (fun x : ∀ j, ActionSpace (fun _ : Fin 2 ↦ 1) j ↦ x 1 0) :=
        (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_apply 1)
      change Continuous (fun x : ∀ j, ActionSpace (fun _ : Fin 2 ↦ 1) j ↦
        max 0 (x 1 0 - 71 / 8) * x 0 0)
      exact (continuous_const.max (hm1.sub continuous_const)).mul hm0
    · change Continuous (fun _ : ∀ j, ActionSpace (fun _ : Fin 2 ↦ 1) j ↦ (0 : ℝ))
      exact continuous_const
  · rcases fin2_cases i with rfl | rfl
    · have hconv : Convex ℝ (errRegA 0) := by
        simp only [errRegA, ↓reduceIte]; exact convex_closedBall 0 1
      have hfun : (fun y ↦ errRegU 0 (Function.update x 0 y)) =
          fun y ↦ 0 + ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ max 0 (x 1 0 - 71 / 8)), y⟫_ℝ -
            (0 : ℝ) * ‖y‖ ^ 2 := by
        ext y; simp [errRegU, e1_inner_eq]
      rw [hfun]
      exact concaveOn_const_add_inner_sub_mul_norm_sq hconv 0 _ le_rfl
    · have hconv : Convex ℝ (errRegA 1) := by
        simp only [errRegA, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        exact convex_closedBall 0 10
      have hfun : (fun y ↦ errRegU 1 (Function.update x 1 y)) =
          fun y ↦ 0 + ⟪(0 : ActionSpace (fun _ : Fin 2 ↦ 1) 1), y⟫_ℝ - (0 : ℝ) * ‖y‖ ^ 2 := by
        ext y; simp [errRegU, show (1 : Fin 2) ≠ 0 by decide]
      rw [hfun]
      exact concaveOn_const_add_inner_sub_mul_norm_sq hconv 0 _ le_rfl
  · rcases fin2_cases i with rfl | rfl
    · have hfun : (fun y ↦ errRegU 0 (Function.update x 0 y)) =
          fun y ↦ 0 + ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ max 0 (x 1 0 - 71 / 8)), y⟫_ℝ -
            (0 : ℝ) * ‖y‖ ^ 2 := by
        ext y; simp [errRegU, e1_inner_eq]
      rw [hfun]
      exact (hasGradientAt_const_add_inner_sub_mul_norm_sq 0 (0 : ℝ) _ _).differentiableAt
    · have hfun : (fun y ↦ errRegU 1 (Function.update x 1 y)) = fun _ ↦ (0 : ℝ) := by
        ext y; simp [errRegU, show (1 : Fin 2) ≠ 0 by decide]
      rw [hfun]; exact differentiableAt_const _
  · rcases fin2_cases i with rfl | rfl <;> norm_num [errRegL]
  · rcases fin2_cases i with rfl | rfl
    · rw [errReg_partialGrad0, errReg_partialGrad0]
      simp only [errRegL, ↓reduceIte, one_mul]
      rw [show (WithLp.toLp 2 (fun _ : Fin 1 ↦ max 0 (a 1 0 - 71 / 8)) -
          WithLp.toLp 2 (fun _ : Fin 1 ↦ max 0 (a' 1 0 - 71 / 8))) =
          WithLp.toLp 2 (fun _ : Fin 1 ↦ max 0 (a 1 0 - 71 / 8) - max 0 (a' 1 0 - 71 / 8))
          from e1_ext (by simp), e1_norm_eq]
      change |max 0 (a 1 0 - 71 / 8) - max 0 (a' 1 0 - 71 / 8)| ≤ ‖a - a'‖
      have h1 : |a 1 0 - a' 1 0| ≤ ‖a - a'‖ := by
        calc |a 1 0 - a' 1 0| = |(a 1 - a' 1) 0| := rfl
          _ = ‖a 1 - a' 1‖ := (e1_norm_eq _).symm
          _ ≤ ‖a - a'‖ := PiLp.norm_apply_le (a - a') 1
      exact (abs_max_zero_sub_max_zero_le _ _).trans
        (by simpa [sub_sub_sub_cancel_right] using h1)
    · rw [errReg_partialGrad1, errReg_partialGrad1, sub_self, norm_zero, errRegL]
      simp

private lemma errReg_utilityBound0 : utilityBound errRegA errRegU 0 ≤ 9 / 8 := by
  rw [utilityBound_apply, Nat.cast_one, one_mul]
  have hmem : errRegInit.ofLp ∈ Set.pi Set.univ errRegA := fun i _ ↦ by
    rcases fin2_cases i with rfl | rfl
    · simp [errRegA, errRegInit, e1_norm_eq]
    · simp [errRegA, errRegInit, e1_norm_eq]
  refine csSup_le ⟨|errRegU 0 errRegInit.ofLp|, errRegInit.ofLp, hmem, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : |x 0 0| ≤ 1 := by
    have := hx 0 trivial
    simpa [errRegA, Metric.mem_closedBall, dist_zero_right, e1_norm_eq] using this
  have hx1 : |x 1 0| ≤ 10 := by
    have := hx 1 trivial
    simpa [errRegA, Metric.mem_closedBall, dist_zero_right, e1_norm_eq] using this
  have hm : max 0 (x 1 0 - 71 / 8) ≤ 9 / 8 :=
    max_le (by norm_num) (by linarith [(le_abs_self _).trans hx1])
  simp only [errRegU, ↓reduceIte, abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) _)]
  nlinarith [le_max_left (0 : ℝ) (x 1 0 - 71 / 8), abs_nonneg (x 0 0)]

private lemma errReg_traj_const
    (γ_seq : Fin 2 → ℕ → LossyBanditSampleSpace (fun _ : Fin 2 ↦ 1) → ℝ)
    (δ_seq : ℕ → ℝ) (hδ : ∀ k, δ_seq k = (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 4 : ℝ)))
    {k : ℕ} (hk1 : 1 ≤ k) (hk256 : k ≤ 256)
    (ω : LossyBanditSampleSpace (fun _ : Fin 2 ↦ 1)) :
    ogdLbTrajectory errRegA (fun _ ↦ 0) (fun _ ↦ 1) errRegU γ_seq δ_seq
      (fun _ ↦ errRegInit) canonicalLamSeq canonicalISeq k ω = errRegInit := by
  induction k, hk1 using Nat.le_induction with
  | base => simp [ogdLbTrajectory_one]
  | succ m hm ih =>
    have hprev := ih (by omega)
    rw [ogdLbTrajectory_succ_of_pos _ _ _ _ _ _ _ _ _ hm, hprev]
    have hm_le : (m : ℝ) ≤ (256 : ℝ) := by exact_mod_cast (by omega : m ≤ 256)
    have h14_le : (1 / 4 : ℝ) ≤ (m : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have h256 : (256 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 4 := by
        calc (256 : ℝ) ^ (-(1 / 4 : ℝ))
            = ((4 : ℝ) ^ (4 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by norm_num
          _ = (4 : ℝ) ^ (-1 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ = 1 / 4 := by rw [Real.rpow_neg_one, one_div]
      have hr := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (m : ℝ)) hm_le
        (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      rw [h256] at hr
      exact hr
    have hδm : 1 / 8 ≤ δ_seq m := by rw [hδ m]; linarith
    have happ1 (lam : ∀ j, UnitSphere (fun _ : Fin 2 ↦ 1) j) :
        appliedAction (fun _ ↦ 0) (fun _ ↦ 1) (δ_seq m) errRegInit lam 1 0 ≤ 71 / 8 := by
      rw [appliedAction_eq_shrunkAction_add, PiLp.add_apply, shrunkAction_apply]
      have hl1 : (lam 1 : ActionSpace (fun _ : Fin 2 ↦ 1) 1) 0 ≤ 1 := by
        have : |(lam 1 : ActionSpace (fun _ : Fin 2 ↦ 1) 1) 0| = 1 := by
          rw [← e1_norm_eq]; exact norm_eq_of_mem_sphere (lam 1)
        exact (le_abs_self _).trans this.le
      simp only [errRegInit, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, PiLp.sub_apply,
        sub_zero, inv_one, one_mul, PiLp.smul_apply, smul_eq_mul]
      nlinarith
    have hg0 : spsaGradEst (fun _ ↦ 0) (fun _ ↦ 1) errRegU (δ_seq m) errRegInit
        (canonicalLamSeq · m ω) 0 = 0 := by
      rw [spsaGradEst_apply]
      have hu0 : errRegU 0 (WithLp.ofLp (appliedAction (fun _ ↦ 0) (fun _ ↦ 1) (δ_seq m)
          errRegInit (canonicalLamSeq · m ω))) = 0 := by
        simp only [errRegU, ↓reduceIte, max_eq_left (sub_nonpos.mpr (happ1 _)), zero_mul]
      rw [hu0, mul_zero, zero_smul]
    have hg1 : spsaGradEst (fun _ ↦ 0) (fun _ ↦ 1) errRegU (δ_seq m) errRegInit
        (canonicalLamSeq · m ω) 1 = 0 := by
      rw [spsaGradEst_apply]; simp [errRegU, show (1 : Fin 2) ≠ 0 by decide]
    have hmem (i : Fin 2) : errRegInit i ∈ errRegA i := by
      rcases fin2_cases i with rfl | rfl
      · simp [errRegA, errRegInit, e1_norm_eq]
      · simp [errRegA, errRegInit, e1_norm_eq]
    ext i j
    rcases fin2_cases i with rfl | rfl
    · rw [ogdLbStep_apply, hg0, smul_zero, add_zero,
        projActionSet_eq_hilbertProjection (errReg_isGame.nonempty 0) (errReg_isGame.isComplete 0)
          (errReg_isGame.convex 0),
        hilbertProjection_eq_self (errReg_isGame.nonempty 0) (errReg_isGame.isComplete 0)
          (errReg_isGame.convex 0) (hmem 0), ite_id]
    · rw [ogdLbStep_apply, hg1, smul_zero, add_zero,
        projActionSet_eq_hilbertProjection (errReg_isGame.nonempty 1) (errReg_isGame.isComplete 1)
          (errReg_isGame.convex 1),
        hilbertProjection_eq_self (errReg_isGame.nonempty 1) (errReg_isGame.isComplete 1)
          (errReg_isGame.convex 1) (hmem 1), ite_id]

/-- **Refutation of the literal `√N` Theorem 1 and Corollary 1 regret bounds (`\label{regret}`,
`0514_auto_bandit.tex:820-826, 857-864`)**: on a 2-player, 1D concave
Lipschitz game (`A_0 = [-1, 1]`, `A_1 = [-10, 10]`, `c = (0, 0)`, `r = (1, 1)`, `L = (1, 0)`,
`u_0(x) = max 0 (x_1 - 71/8) * x_0`, `u_1 = 0`) starting at `(-1, 10)` with `p = (1, 1)`,
`b = 3/4`, `c = 1/4`, `δ_1 = 1/2`, `K = 256`, all standing and schedule hypotheses hold while
`pseudoRegret = 𝔼[cumRegret] = 576 > 477 > RHS_{Cor 1}(√2) ≥ RHS_{Thm 1}(√2)`. -/
theorem theorem1_and_corollary1_literal_sqrtN_counterexample :
    let A : ActionSets (fun _ : Fin 2 ↦ 1) :=
      fun i ↦ if i = 0 then Metric.closedBall 0 1 else Metric.closedBall 0 10
    let c₀ : ∀ i, ActionSpace (fun _ : Fin 2 ↦ 1) i := fun _ ↦ 0
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let L : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let p : Fin 2 → ℝ := fun _ ↦ 1
    let u : UtilityFn (fun _ : Fin 2 ↦ 1) :=
      fun i x ↦ if i = 0 then max 0 (x 1 0 - 71 / 8) * x 0 0 else 0
    let aInit : ProfileSpace (fun _ : Fin 2 ↦ 1) :=
      WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun _ ↦ if i = 0 then (-1 : ℝ) else 10))
    let a₁ : LossyBanditSampleSpace (fun _ : Fin 2 ↦ 1) → ProfileSpace (fun _ : Fin 2 ↦ 1) :=
      fun _ ↦ aInit
    let b : ℝ := 3 / 4
    let c_exp : ℝ := 1 / 4
    let δ₁ : ℝ := 1 / 2
    let γ_base : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-b)
    let γ_seq : Fin 2 → ℕ → LossyBanditSampleSpace (fun _ : Fin 2 ↦ 1) → ℝ :=
      fun i k _ ↦ 1 / ((k : ℝ) ^ b * p i)
    let δ_seq : ℕ → ℝ := fun k ↦ δ₁ * (k : ℝ) ^ (-c_exp)
    let ℙ := lossyBanditMeasure (fun _ : Fin 2 ↦ 1) p
    let traj := ogdLbTrajectory A c₀ r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq
    let thm1LitRhs : ℝ → ℝ := fun w ↦
      (p 0) ^ (w - 1) * (actionDiam A 0) ^ 2 / (2 * γ_base 256) +
        ∑ k ∈ Finset.Icc 1 256, actionDiam A 0 * L 0 * Real.sqrt (2 : ℝ) * δ_seq k +
        ∑ k ∈ Finset.Icc 1 256, ((p 0) ^ (w - 1) / (2 * γ_base k)) *
          ((utilityBound A u 0) ^ 2 / (δ_seq k) ^ 2) * ∫ ω, (γ_seq 0 k ω) ^ 2 ∂ℙ
    let cor1LitRhs : ℝ :=
      (actionDiam A 0) ^ 2 / 2 * (256 : ℝ) ^ b +
        actionDiam A 0 * L 0 * Real.sqrt (2 : ℝ) * δ₁ / (1 - c_exp) * (256 : ℝ) ^ (1 - c_exp) +
        (utilityBound A u 0) ^ 2 / (2 * (p 0) ^ 2 * δ₁ ^ 2 * (1 - b + 2 * c_exp)) *
          (256 : ℝ) ^ (1 - b + 2 * c_exp) +
        actionDiam A 0 * L 0 * Real.sqrt (2 : ℝ) * δ₁ +
        (utilityBound A u 0) ^ 2 / (2 * (p 0) ^ 2 * δ₁ ^ 2)
    IsConcaveLipschitzGame A c₀ r L u ∧
      IsLossyBanditNoise ℙ A p a₁ canonicalLamSeq canonicalISeq ∧
      (0 < b ∧ b < 1 ∧ 0 < c_exp ∧ c_exp < b / 2 ∧ 0 < δ₁ ∧ ∀ j, δ₁ < r j) ∧
      pseudoRegret A u ℙ traj 0 256 = 576 ∧
      ∫ ω, cumRegret A u (fun k ↦ traj k ω) 0 256 ∂ℙ = 576 ∧
      (∀ w : ℝ, thm1LitRhs w ≤ cor1LitRhs) ∧
      cor1LitRhs < 477 ∧
      (∀ w : ℝ, ¬ (pseudoRegret A u ℙ traj 0 256 ≤ thm1LitRhs w) ∧
        ¬ (∫ ω, cumRegret A u (fun k ↦ traj k ω) 0 256 ∂ℙ ≤ thm1LitRhs w)) ∧
      ¬ (pseudoRegret A u ℙ traj 0 256 ≤ cor1LitRhs) ∧
      ¬ (∫ ω, cumRegret A u (fun k ↦ traj k ω) 0 256 ∂ℙ ≤ cor1LitRhs) := by
  intro A c₀ r L p u aInit a₁ b c_exp δ₁ γ_base γ_seq δ_seq ℙ traj thm1LitRhs cor1LitRhs
  have hmem : errRegInit ∈ piLpStrategySet errRegA := by
    rw [mem_piLpStrategySet_iff]; intro i
    rcases fin2_cases i with rfl | rfl <;> simp [errRegA, errRegInit, e1_norm_eq]
  have hnoise := isLossyBanditNoise_canonical (A := errRegA) (d := fun _ : Fin 2 ↦ 1) (p := p)
    (fun _ ↦ Nat.one_pos) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hmem
  have := hnoise.isProbabilityMeasure
  have htraj_eq : ∀ k ∈ Finset.Icc 1 256, ∀ ω, traj k ω = errRegInit := fun k hk ω ↦
    errReg_traj_const γ_seq δ_seq (fun _ ↦ rfl) (Finset.mem_Icc.mp hk).1
      (Finset.mem_Icc.mp hk).2 ω
  have hsup_val : sSup ((fun a' : ActionSpace _ 0 ↦ ∑ k ∈ Finset.Icc 1 256,
      (errRegU 0 (Function.update errRegInit.ofLp 0 a') - errRegU 0 errRegInit.ofLp)) ''
      errRegA 0) = 576 := by
    have hdiff_eq (a' : ActionSpace _ 0) :
        (errRegU 0 (Function.update errRegInit.ofLp 0 a') - errRegU 0 errRegInit.ofLp) =
          (9 / 8 : ℝ) * (a' 0 + 1) := by
      simp only [errRegU, ↓reduceIte, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), errRegInit,
        show (1 : Fin 2) ≠ 0 by decide]
      norm_num; ring
    have hw_mem : WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ errRegA 0 := by
      simp [errRegA, e1_norm_eq]
    have hbd : ∀ y ∈ (fun a' : ActionSpace _ 0 ↦ ∑ k ∈ Finset.Icc 1 256,
        (errRegU 0 (Function.update errRegInit.ofLp 0 a') - errRegU 0 errRegInit.ofLp)) ''
        errRegA 0, y ≤ 576 := by
      rintro _ ⟨a', ha', rfl⟩
      simp_rw [hdiff_eq]
      have ha0 : a' 0 ≤ 1 := by
        have h : |a' 0| ≤ 1 := by
          rw [← e1_norm_eq, ← dist_zero_right]; exact Metric.mem_closedBall.mp ha'
        exact (le_abs_self _).trans h
      rw [Finset.sum_const, Nat.card_Icc]
      norm_num; linarith
    refine le_antisymm (csSup_le ⟨_, WithLp.toLp 2 (fun _ ↦ 1), hw_mem, rfl⟩ hbd)
      ((le_csSup ⟨576, hbd⟩ ⟨WithLp.toLp 2 (fun _ ↦ 1), hw_mem, rfl⟩).trans_eq' ?_)
    simp_rw [hdiff_eq]
    rw [Finset.sum_const, Nat.card_Icc]
    norm_num
  have hpseudo : pseudoRegret A u ℙ traj 0 256 = 576 := by
    rw [pseudoRegret_apply]
    have himg : (fun a' : ActionSpace _ 0 ↦ ∑ k ∈ (Finset.Icc 1 256 : Finset ℕ),
        ∫ ω, (u 0 (Function.update (traj k ω).ofLp 0 a') - u 0 (traj k ω).ofLp) ∂ℙ) '' A 0 =
        (fun a' : ActionSpace _ 0 ↦ ∑ k ∈ (Finset.Icc 1 256 : Finset ℕ),
          (errRegU 0 (Function.update errRegInit.ofLp 0 a') - errRegU 0 errRegInit.ofLp)) ''
          errRegA 0 := by
      change _ '' errRegA 0 = _
      refine Set.image_congr fun a' _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      have hconst : (fun ω ↦ u 0 (Function.update (traj k ω).ofLp 0 a') - u 0 (traj k ω).ofLp) =
          fun _ ↦ errRegU 0 (Function.update errRegInit.ofLp 0 a') - errRegU 0 errRegInit.ofLp :=
        funext fun ω ↦ by rw [htraj_eq k hk ω]; rfl
      rw [hconst, integral_const, probReal_univ, one_smul]
    rw [himg, hsup_val]
  have hcum : ∫ ω, cumRegret A u (fun k ↦ traj k ω) 0 256 ∂ℙ = 576 := by
    have hconst : (fun ω ↦ cumRegret A u (fun k ↦ traj k ω) 0 256) = fun _ ↦ (576 : ℝ) :=
      funext fun ω ↦ by
        rw [cumRegret_apply]
        have himg : (fun a' : ActionSpace _ 0 ↦ ∑ k ∈ (Finset.Icc 1 256 : Finset ℕ),
            (u 0 (Function.update (traj k ω).ofLp 0 a') - u 0 (traj k ω).ofLp)) '' A 0 =
            (fun a' : ActionSpace _ 0 ↦ ∑ k ∈ (Finset.Icc 1 256 : Finset ℕ),
              (errRegU 0 (Function.update errRegInit.ofLp 0 a') - errRegU 0 errRegInit.ofLp)) ''
              errRegA 0 := by
          change _ '' errRegA 0 = _
          exact Set.image_congr fun a' _ ↦ Finset.sum_congr rfl fun k hk ↦ by
            rw [htraj_eq k hk ω]; rfl
        rw [himg, hsup_val]
    rw [hconst, integral_const, probReal_univ, one_smul]
  have h256_34 : (256 : ℝ) ^ (3 / 4 : ℝ) = 64 := by
    calc (256 : ℝ) ^ (3 / 4 : ℝ) = ((4 : ℝ) ^ (4 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by norm_num
      _ = (4 : ℝ) ^ (3 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ = 64 := by norm_num
  have hthm_le_cor (w : ℝ) : thm1LitRhs w ≤ cor1LitRhs := by
    dsimp only [thm1LitRhs, cor1LitRhs]
    have h_init : (p 0) ^ (w - 1) * (actionDiam A 0) ^ 2 / (2 * γ_base 256) =
        (actionDiam A 0) ^ 2 / 2 * (256 : ℝ) ^ b := by
      dsimp only [p, γ_base]
      rw [Real.one_rpow, one_mul, Real.rpow_neg (by norm_num), div_eq_mul_inv, mul_inv, inv_inv]
      ring
    have h_bias : ∑ k ∈ (Finset.Icc 1 256 : Finset ℕ),
          actionDiam A 0 * L 0 * Real.sqrt (2 : ℝ) * δ_seq k ≤
        actionDiam A 0 * L 0 * Real.sqrt (2 : ℝ) * δ₁ +
          actionDiam A 0 * L 0 * Real.sqrt (2 : ℝ) * δ₁ / (1 - c_exp) *
            (256 : ℝ) ^ (1 - c_exp) := by
      have hfac : ∑ k ∈ (Finset.Icc 1 256 : Finset ℕ),
            actionDiam A 0 * L 0 * Real.sqrt 2 * δ_seq k =
          actionDiam A 0 * L 0 * Real.sqrt 2 *
            ∑ k ∈ (Finset.Icc 1 256 : Finset ℕ), δ₁ * (k : ℝ) ^ (-c_exp) := by
        simp_rw [δ_seq, ← Finset.mul_sum]
      rw [hfac]
      have hsum := sum_Icc_mul_rpow_neg_le (c := c_exp) (δ₁ := δ₁) (by norm_num [c_exp])
        (by norm_num [c_exp]) (by norm_num [δ₁]) (by norm_num : 1 ≤ 256)
      have hnn : 0 ≤ actionDiam A 0 * L 0 * Real.sqrt 2 := by
        have := actionDiam_nonneg A 0; have := errReg_isGame.lipschitz_nonneg 0; positivity
      exact (mul_le_mul_of_nonneg_left hsum hnn).trans_eq (by ring)
    have h_var_eq : ∑ k ∈ (Finset.Icc 1 256 : Finset ℕ), ((p 0) ^ (w - 1) / (2 * γ_base k)) *
          ((utilityBound A u 0) ^ 2 / (δ_seq k) ^ 2) * ∫ ω, (γ_seq 0 k ω) ^ 2 ∂ℙ =
        ((utilityBound A u 0) ^ 2 / (2 * (p 0) ^ 2)) *
          ∑ k ∈ (Finset.Icc 1 256 : Finset ℕ), (k : ℝ) ^ (-b) / (δ₁ * (k : ℝ) ^ (-c_exp)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_pos : 0 < (k : ℝ) := by have := (Finset.mem_Icc.mp hk).1; positivity
      simp_rw [γ_seq, integral_const, probReal_univ, one_smul, δ_seq, γ_base]
      have hp0 : p 0 = 1 := rfl
      rw [hp0, Real.one_rpow, one_pow, mul_one, Real.rpow_neg hk_pos.le]
      field_simp [(Real.rpow_pos_of_pos hk_pos b).ne']
    have h_var : ∑ k ∈ (Finset.Icc 1 256 : Finset ℕ), ((p 0) ^ (w - 1) / (2 * γ_base k)) *
          ((utilityBound A u 0) ^ 2 / (δ_seq k) ^ 2) * ∫ ω, (γ_seq 0 k ω) ^ 2 ∂ℙ ≤
        (utilityBound A u 0) ^ 2 / (2 * (p 0) ^ 2 * δ₁ ^ 2) + (utilityBound A u 0) ^ 2 /
          (2 * (p 0) ^ 2 * δ₁ ^ 2 * (1 - b + 2 * c_exp)) * (256 : ℝ) ^ (1 - b + 2 * c_exp) := by
      rw [h_var_eq]
      have hsum := sum_Icc_rpow_neg_div_sq_le (b := b) (c := c_exp) (δ₁ := δ₁) (by norm_num [b])
        (by norm_num [c_exp]) (by norm_num [b, c_exp]) (by norm_num [δ₁]) (by norm_num : 1 ≤ 256)
      have hnn : 0 ≤ (utilityBound A u 0) ^ 2 / (2 * (p 0) ^ 2) := by positivity
      refine (mul_le_mul_of_nonneg_left hsum hnn).trans_eq ?_
      have hp0 : p 0 = 1 := rfl
      have hδ1v : δ₁ = 1 / 2 := rfl
      have hcbv : 1 - b + 2 * c_exp = 3 / 4 := by norm_num [b, c_exp]
      rw [hp0, hδ1v, hcbv]; ring
    exact (add_le_add (add_le_add h_init.le h_bias) h_var).trans_eq (by ring)
  have hcor_lt : cor1LitRhs < 477 := by
    dsimp only [cor1LitRhs]
    have hB0 : actionDiam A 0 ≤ 2 := by
      simpa [A, errRegA, actionDiam_apply] using Metric.diam_closedBall
        (x := (0 : ActionSpace (fun _ : Fin 2 ↦ 1) 0)) (by norm_num : (0 : ℝ) ≤ 1)
    have hB0_sq : (actionDiam A 0) ^ 2 ≤ 4 := by nlinarith [actionDiam_nonneg A 0]
    have hG0 : utilityBound A u 0 ≤ 9 / 8 := errReg_utilityBound0
    have hG0_sq : (utilityBound A u 0) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by
      nlinarith [utilityBound_nonneg A u 0]
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hexp1 : (256 : ℝ) ^ b = 64 := h256_34
    have hexp2 : (256 : ℝ) ^ (1 - c_exp) = 64 := by
      rw [show 1 - c_exp = 3 / 4 by norm_num [c_exp]]; exact h256_34
    have hexp3 : (256 : ℝ) ^ (1 - b + 2 * c_exp) = 64 := by
      rw [show 1 - b + 2 * c_exp = 3 / 4 by norm_num [b, c_exp]]; exact h256_34
    rw [hexp1, hexp2, hexp3]
    dsimp only [L, p, b, c_exp, δ₁]
    simp only [↓reduceIte, mul_one]
    have hs_bias : actionDiam A 0 * Real.sqrt 2 * (1 / 2) / (1 - 1 / 4) * 64 ≤
        2 * (3 / 2) * (1 / 2) / (1 - 1 / 4) * 64 := by
      have := actionDiam_nonneg A 0; have := Real.sqrt_nonneg 2; gcongr
    have hs_bias2 : actionDiam A 0 * Real.sqrt 2 * (1 / 2) ≤ 2 * (3 / 2) * (1 / 2) := by
      have := actionDiam_nonneg A 0; have := Real.sqrt_nonneg 2; gcongr
    have h_var1 : (utilityBound A u 0) ^ 2 / (2 * (1 : ℝ) ^ 2 * (1 / 2) ^ 2 *
        (1 - 3 / 4 + 2 * (1 / 4))) * 64 ≤ 216 := by
      have hden : (2 : ℝ) * (1 : ℝ) ^ 2 * (1 / 2) ^ 2 * (1 - 3 / 4 + 2 * (1 / 4)) = 3 / 8 := by
        norm_num
      rw [hden]; nlinarith
    have h_var2 : (utilityBound A u 0) ^ 2 / (2 * (1 : ℝ) ^ 2 * (1 / 2) ^ 2) ≤ 27 / 8 := by
      have hden : (2 : ℝ) * (1 : ℝ) ^ 2 * (1 / 2) ^ 2 = 1 / 2 := by norm_num
      rw [hden]; nlinarith
    linarith
  refine ⟨errReg_isGame, hnoise, ⟨by norm_num [b], by norm_num [b], by norm_num [c_exp],
    by norm_num [b, c_exp], by norm_num [δ₁], fun _ ↦ by norm_num [δ₁, r]⟩,
    hpseudo, hcum, hthm_le_cor, hcor_lt,
    fun w ↦ ⟨by linarith [hthm_le_cor w], by linarith [hthm_le_cor w]⟩,
    by linarith, by linarith⟩

end SqrtNRegretErratum

end Papers.arxiv_2205_06968
