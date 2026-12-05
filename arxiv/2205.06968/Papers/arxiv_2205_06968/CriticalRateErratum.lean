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
# Formal Disproof of the Critical `β = 1/6` Mean-Squared Rate in Theorem 3

Public `0-sorry`, standard-Lean-axioms disproof of the un-corrected `O(k ^ (-1/3))` convergence
rate at critical strong monotonicity `β = 1/6` (`\label{the2}`, `0514_auto_bandit.tex:1019, 1724`)
on a genuine 1-player, 1D `(1/6)`-strongly monotone concave Lipschitz game and
`isLossyBanditNoise_canonical` probability space (`A_0 = [-2, 2]`, `c_0 = 0`, `r_0 = 2`,
`u_0(x) = 1/3 - ‖x‖^2 / 12`, `γ_k = 1/k`, `δ_k = (1/2) k^(-1/3)`), proving
`k ^ (1/3) * 𝔼[‖â_k - a*‖²] → +∞` (`theorem3_critical_beta_counterexample`).
-/

public section

namespace Papers.arxiv_2205_06968

open Filter MeasureTheory GameTheory Optimization
open TauCeti.Probability (uniformSphereMeasure uniformBallMeasure ae_mem_ball_uniformBallMeasure
  memLp_id_uniformBallMeasure integral_id_uniformBallMeasure)
open scoped Topology InnerProductSpace Asymptotics

/-! ### 1. Local 1D Euclidean, Quadratic, and Spherical Ball Helpers -/

section CriticalRateHelpers

private lemma e1_norm_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma e1_inner_eq (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  simp [PiLp.inner_apply, mul_comm]

private lemma e1_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext j; obtain rfl : j = 0 := Subsingleton.elim j 0; exact h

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

end CriticalRateHelpers

/-! ### 2. Critical `β = 1/6` Game Setup, Exact Unclipped Recurrence, and Divergence -/

section CriticalBetaErratum

private noncomputable def errCritA : ActionSets (fun _ : Fin 1 ↦ 1) :=
  fun _ ↦ Metric.closedBall 0 2

private noncomputable def errCritU : UtilityFn (fun _ : Fin 1 ↦ 1) :=
  fun _ x ↦ (1 / 3 : ℝ) - (1 / 12 : ℝ) * ‖x 0‖ ^ 2

private noncomputable def errCritγ :
    Fin 1 → ℕ → LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1) → ℝ :=
  fun _ k _ ↦ 1 / (k : ℝ)

private noncomputable def errCritδ : ℕ → ℝ :=
  fun k ↦ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ))

private noncomputable def errCritTraj :
    ℕ → LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1) → ProfileSpace (fun _ : Fin 1 ↦ 1) :=
  ogdLbTrajectory errCritA (fun _ ↦ 0) (fun _ ↦ 2) errCritU errCritγ errCritδ (fun _ ↦ 0)
    canonicalLamSeq canonicalISeq

private noncomputable def errCritApplied :
    ℕ → LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1) → ProfileSpace (fun _ : Fin 1 ↦ 1) :=
  ogdLbApplied errCritA (fun _ ↦ 0) (fun _ ↦ 2) errCritU errCritγ errCritδ (fun _ ↦ 0)
    canonicalLamSeq canonicalISeq

private lemma errCrit_partialGrad (a : ProfileSpace (fun _ : Fin 1 ↦ 1)) :
    partialGrad errCritU 0 a = -(1 / 6 : ℝ) • a 0 := by
  rw [partialGrad_apply]
  have hfun : (fun y ↦ errCritU 0 (Function.update (WithLp.ofLp a) 0 y)) =
      fun y ↦ (1 / 3 : ℝ) + ⟪(0 : ActionSpace (fun _ : Fin 1 ↦ 1) 0), y⟫_ℝ -
        (1 / 12 : ℝ) * ‖y‖ ^ 2 := by
    ext y; simp [errCritU]
  rw [hfun, (hasGradientAt_const_add_inner_sub_mul_norm_sq (1 / 3) (1 / 12 : ℝ) 0 (a 0)).gradient]
  apply e1_ext; norm_num [smul_eq_mul]

private lemma errCrit_isGame :
    IsConcaveLipschitzGame errCritA (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 1 / 6) errCritU := by
  refine ⟨fun _ ↦ Nat.one_pos, fun _ ↦ by norm_num,
    fun _ ↦ Metric.ball_subset_closedBall, fun _ ↦ isCompact_closedBall 0 2,
    fun _ ↦ convex_closedBall 0 2, fun i ↦ ?_, fun i x _ ↦ ?_, fun i x _ ↦ ?_,
    fun _ ↦ by norm_num, fun i a a' _ _ ↦ ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    exact (continuous_const.sub (continuous_const.mul
      ((continuous_apply (0 : Fin 1)).norm.pow 2))).continuousOn
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    have hfun : (fun y ↦ errCritU 0 (Function.update x 0 y)) =
        fun y ↦ (1 / 3 : ℝ) + ⟪(0 : ActionSpace (fun _ : Fin 1 ↦ 1) 0), y⟫_ℝ -
          (1 / 12 : ℝ) * ‖y‖ ^ 2 := by
      ext y; simp [errCritU]
    rw [hfun]
    exact concaveOn_const_add_inner_sub_mul_norm_sq (convex_closedBall 0 2) (1 / 3) _ (by norm_num)
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    have hfun : (fun y ↦ errCritU 0 (Function.update x 0 y)) =
        fun y ↦ (1 / 3 : ℝ) + ⟪(0 : ActionSpace (fun _ : Fin 1 ↦ 1) 0), y⟫_ℝ -
          (1 / 12 : ℝ) * ‖y‖ ^ 2 := by
      ext y; simp [errCritU]
    rw [hfun]
    exact (hasGradientAt_const_add_inner_sub_mul_norm_sq (1 / 3) (1 / 12 : ℝ) 0 _).differentiableAt
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [errCrit_partialGrad, errCrit_partialGrad, ← smul_sub, norm_smul, norm_neg,
      Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (a - a') 0) (by norm_num)

private lemma errCrit_isStrong : IsStronglyMonotoneGame errCritA (1 / 6) errCritU := by
  rw [isStronglyMonotoneGame_iff_inner_le]
  intro a _ a' _
  rw [PiLp.inner_apply, Fin.sum_univ_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
  simp only [PiLp.sub_apply, pseudoGrad_apply, errCrit_partialGrad, ← smul_sub,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

private lemma errCrit_unique_ne :
    IsNashEquilibriumOn errCritA errCritU (WithLp.ofLp (0 : ProfileSpace (fun _ : Fin 1 ↦ 1))) ∧
      ∀ aStar : ProfileSpace (fun _ : Fin 1 ↦ 1),
        IsNashEquilibriumOn errCritA errCritU (WithLp.ofLp aStar) → aStar = 0 := by
  have h0 : IsNashEquilibriumOn errCritA errCritU
      (WithLp.ofLp (0 : ProfileSpace (fun _ : Fin 1 ↦ 1))) := by
    rw [isNashEquilibriumOn_iff_variationalInequality errCrit_isGame]
    refine ⟨mem_piLpStrategySet_iff.mpr fun _ ↦ by simp [errCritA], fun a _ ↦ ?_⟩
    rw [Fin.sum_univ_one, errCrit_partialGrad]; simp
  obtain ⟨aU, _, huniq⟩ := existsUnique_nashEquilibrium_of_strictlyMonotone errCrit_isGame
    (errCrit_isStrong.isStrictlyMonotoneGame (by norm_num))
  exact ⟨h0, fun aStar haStar ↦ (huniq aStar haStar).trans (huniq 0 h0).symm⟩

private lemma errCrit_delta_pos {k : ℕ} (hk : 1 ≤ k) : 0 < errCritδ k := by
  dsimp only [errCritδ]; positivity

private lemma errCrit_delta_le_half {k : ℕ} (hk : 1 ≤ k) : errCritδ k ≤ 1 / 2 := by
  dsimp only [errCritδ]
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr := Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (by norm_num : -(1 / 3 : ℝ) ≤ 0)
  rw [Real.one_rpow] at hr
  linarith

private lemma errCrit_no_clip {k : ℕ} (hk : 1 ≤ k) {a : ActionSpace (fun _ : Fin 1 ↦ 1) 0}
    (ha : a ∈ errCritA 0) (lam : ∀ j, UnitSphere (fun _ : Fin 1 ↦ 1) j) :
    a + (1 / (k : ℝ)) • spsaGradEst (fun _ ↦ 0) (fun _ ↦ 2) errCritU (errCritδ k)
      (WithLp.toLp 2 (fun _ ↦ a)) lam 0 ∈ errCritA 0 := by
  rw [errCritA, Metric.mem_closedBall, dist_zero_right, e1_norm_eq] at ha ⊢
  set x := a 0
  set l := (lam 0 : ActionSpace (fun _ : Fin 1 ↦ 1) 0) 0
  set δ := errCritδ k
  have hδ0 : 0 < δ := errCrit_delta_pos hk
  have hδhalf : δ ≤ 1 / 2 := errCrit_delta_le_half hk
  have hl_abs : |l| = 1 := by rw [← e1_norm_eq]; exact norm_eq_of_mem_sphere (lam 0)
  have hl_sq : l ^ 2 = 1 := (sq_abs l).symm.trans (by rw [hl_abs, one_pow])
  set s := l * x
  have hs_abs : |s| ≤ 2 := by rw [abs_mul, hl_abs, one_mul]; exact ha
  obtain ⟨hs_lo, hs_hi⟩ := abs_le.mp hs_abs
  set w := (1 - δ / 2) * s + δ
  have h1d0 : 0 ≤ 1 - δ / 2 := by linarith
  have hw_hi : w ≤ 2 := by dsimp only [w]; nlinarith
  have hw_lo : -2 ≤ w := by dsimp only [w]; nlinarith
  have h4w : 0 ≤ 4 - w ^ 2 := by nlinarith
  have h4w_le : 4 - w ^ 2 ≤ 4 * (2 - s) := by
    have hid : 4 - w ^ 2 = (1 - δ / 2) * (2 - s) * (2 + w) := by dsimp [w]; ring
    rw [hid]
    have h2w : 2 + w ≤ 4 := by linarith
    have h2w0 : 0 ≤ 2 + w := by linarith
    have h1d1 : 1 - δ / 2 ≤ 1 := by linarith
    have h2s : 0 ≤ 2 - s := by linarith
    have hmul : (1 - δ / 2) * (2 + w) ≤ 4 := by
      simpa using mul_le_mul h1d1 h2w h2w0 zero_le_one
    calc (1 - δ / 2) * (2 - s) * (2 + w)
        = ((1 - δ / 2) * (2 + w)) * (2 - s) := by ring
      _ ≤ 4 * (2 - s) := mul_le_mul_of_nonneg_right hmul h2s
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hk23 : (1 / (k : ℝ)) / (3 * δ) ≤ 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hr := Real.rpow_le_rpow_of_nonpos zero_lt_one hk1 (by norm_num : -(2 / 3 : ℝ) ≤ 0)
    rw [Real.one_rpow] at hr
    have heq : (1 / (k : ℝ)) / (3 * δ) = (2 / 3 : ℝ) * (k : ℝ) ^ (-(2 / 3 : ℝ)) := by
      dsimp only [δ, errCritδ]
      rw [show -(2 / 3 : ℝ) = -1 + (1 / 3 : ℝ) by norm_num, Real.rpow_add hk_pos,
        Real.rpow_neg_one, Real.rpow_neg hk_pos.le]
      field_simp [hk_pos.ne', (Real.rpow_pos_of_pos hk_pos (1 / 3)).ne']
    rw [heq]; linarith
  have hz_sq : ((1 - (2 : ℝ)⁻¹ * δ) * x + δ * l) ^ 2 = w ^ 2 := by
    have hid : l * ((1 - (2 : ℝ)⁻¹ * δ) * x + δ * l) = (1 - δ / 2) * (l * x) + δ * l ^ 2 := by
      ring
    calc ((1 - (2 : ℝ)⁻¹ * δ) * x + δ * l) ^ 2
        = 1 * ((1 - (2 : ℝ)⁻¹ * δ) * x + δ * l) ^ 2 := (one_mul _).symm
      _ = (l * ((1 - (2 : ℝ)⁻¹ * δ) * x + δ * l)) ^ 2 := by rw [mul_pow, hl_sq, one_mul]
      _ = w ^ 2 := by rw [hid, hl_sq, mul_one]
  have hstep_id : l * (a + (1 / (k : ℝ)) • spsaGradEst (fun _ ↦ 0) (fun _ ↦ 2) errCritU δ
      (WithLp.toLp 2 (fun _ ↦ a)) lam 0) 0 = s + (1 / (k : ℝ)) * ((4 - w ^ 2) / (12 * δ)) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, spsaGradEst_apply,
      errCritU, appliedAction_apply, perturbDir_apply, sub_zero, e1_norm_eq, sq_abs, Nat.cast_one]
    have hzx : (a.ofLp 0 + δ * (l - 2⁻¹ * a.ofLp 0)) ^ 2 = w ^ 2 := by
      rw [show a.ofLp 0 + δ * (l - 2⁻¹ * a.ofLp 0) = (1 - 2⁻¹ * δ) * x + δ * l by
        dsimp [x]; ring, hz_sq]
    change l * (x + 1 / (k : ℝ) * (1 / δ *
        (1 / 3 - 1 / 12 * (a.ofLp 0 + δ * (l - 2⁻¹ * a.ofLp 0)) ^ 2) * l)) = _
    rw [hzx]
    calc l * (x + 1 / (k : ℝ) * (1 / δ * (1 / 3 - 1 / 12 * w ^ 2) * l))
        = l * x + 1 / (k : ℝ) * ((4 - w ^ 2) / (12 * δ)) * l ^ 2 := by ring
      _ = s + (1 / (k : ℝ)) * ((4 - w ^ 2) / (12 * δ)) := by rw [hl_sq, mul_one]
  have hl_hi : s + (1 / (k : ℝ)) * ((4 - w ^ 2) / (12 * δ)) ≤ 2 := by
    have h1 : (1 / (k : ℝ)) * ((4 - w ^ 2) / (12 * δ)) ≤
        ((1 / (k : ℝ)) / (3 * δ)) * (2 - s) := by
      have : (1 / (k : ℝ)) * ((4 - w ^ 2) / (12 * δ)) ≤
          (1 / (k : ℝ)) * (4 * (2 - s) / (12 * δ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4w_le (by positivity))
          (by positivity)
      exact this.trans_eq (by ring)
    nlinarith [show 0 ≤ 2 - s by linarith]
  have hl_lo : -2 ≤ s + (1 / (k : ℝ)) * ((4 - w ^ 2) / (12 * δ)) := by
    have : 0 ≤ (1 / (k : ℝ)) * ((4 - w ^ 2) / (12 * δ)) := by positivity
    linarith
  have habs_mul : |l * (a + (1 / (k : ℝ)) • spsaGradEst (fun _ ↦ 0) (fun _ ↦ 2) errCritU δ
      (WithLp.toLp 2 (fun _ ↦ a)) lam 0) 0| ≤ 2 := by
    rw [hstep_id, abs_le]; exact ⟨hl_lo, hl_hi⟩
  simpa [abs_mul, hl_abs] using habs_mul

private lemma errCrit_integral_spsa (a : ProfileSpace (fun _ : Fin 1 ↦ 1))
    (ha : a ∈ piLpStrategySet errCritA) {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ < 2) :
    ∫ lam : (∀ j, UnitSphere (fun _ : Fin 1 ↦ 1) j),
        spsaGradEst (fun _ ↦ 0) (fun _ ↦ 2) errCritU δ a lam 0
        ∂(Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace (fun _ : Fin 1 ↦ 1) j)) =
      (-(1 / 6 : ℝ) * (1 - δ / 2)) • a 0 := by
  have := errCrit_isGame.isProbabilityMeasure_uniformSphere
  rw [integral_spsaGradEst_eq_integral_partialGrad errCrit_isGame ha hδ0 (fun _ ↦ hδr) 0]
  have hpg : ∀ (w : ActionSpace (fun _ : Fin 1 ↦ 1) 0)
      (lam : ∀ j, UnitSphere (fun _ : Fin 1 ↦ 1) j),
      partialGrad errCritU 0 (WithLp.toLp 2 (Function.update (fun j ↦ shrunkAction
        (fun _ ↦ 0) (fun _ ↦ 2) δ a j + δ • (lam j : ActionSpace (fun _ : Fin 1 ↦ 1) j)) 0
        (shrunkAction (fun _ ↦ 0) (fun _ ↦ 2) δ a 0 + δ • w))) =
        -(1 / 6 : ℝ) • (shrunkAction (fun _ ↦ 0) (fun _ ↦ 2) δ a 0 + δ • w) := fun w lam ↦ by
    rw [errCrit_partialGrad]; simp
  simp_rw [hpg, integral_const, probReal_univ, one_smul]
  have hint_id : Integrable (fun w : ActionSpace (fun _ : Fin 1 ↦ 1) 0 ↦ w)
      (uniformBallMeasure (0 : ActionSpace (fun _ : Fin 1 ↦ 1) 0) 1) :=
    (memLp_id_uniformBallMeasure 0 1 1).integrable le_rfl
  have hsm : Integrable (fun w : ActionSpace (fun _ : Fin 1 ↦ 1) 0 ↦
      (-(1 / 6 : ℝ) * δ) • w) (uniformBallMeasure (0 : ActionSpace (fun _ : Fin 1 ↦ 1) 0) 1) :=
    hint_id.smul (-(1 / 6 : ℝ) * δ)
  have hlin : (fun w : ActionSpace (fun _ : Fin 1 ↦ 1) 0 ↦
      -(1 / 6 : ℝ) • (shrunkAction (fun _ ↦ 0) (fun _ ↦ 2) δ a 0 + δ • w)) =
      fun w ↦ (-(1 / 6 : ℝ) • shrunkAction (fun _ ↦ 0) (fun _ ↦ 2) δ a 0) +
        (-(1 / 6 : ℝ) * δ) • w := funext fun w ↦ by rw [smul_add, smul_smul]
  have := TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure
    (E := ActionSpace (fun _ : Fin 1 ↦ 1) 0) (c := 0) (r := 1) zero_le_one
  rw [hlin, integral_add (integrable_const _) hsm, integral_const, probReal_univ,
    one_smul, integral_smul, integral_id_uniformBallMeasure 0 zero_le_one, smul_zero, add_zero]
  apply e1_ext; norm_num [shrunkAction_apply, smul_eq_mul]; ring

private lemma errCrit_noise_and_adapt :
    let ℙ := lossyBanditMeasure (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1)
    IsLossyBanditNoise ℙ errCritA (fun _ ↦ 1) (fun _ ↦ 0) canonicalLamSeq canonicalISeq ∧
      IsChannelAdaptedStep (fun _ ↦ 0) canonicalLamSeq canonicalISeq ℙ errCritγ := by
  intro ℙ
  have hmem0 : (0 : ProfileSpace (fun _ : Fin 1 ↦ 1)) ∈ piLpStrategySet errCritA :=
    mem_piLpStrategySet_iff.mpr fun _ ↦ by simp [errCritA]
  have hnoise := isLossyBanditNoise_canonical (A := errCritA) (d := fun _ : Fin 1 ↦ 1)
    (p := fun _ ↦ 1) (fun _ ↦ Nat.one_pos) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hmem0
  have := hnoise.isProbabilityMeasure
  exact ⟨hnoise, isChannelAdaptedStep_of_deterministic _ _ _ ℙ (fun _ m ↦ 1 / (m : ℝ))⟩

private lemma errCrit_cross_integral (k : ℕ) (hk : 1 ≤ k) :
    let ℙ := lossyBanditMeasure (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1)
    ∫ ω, (errCritTraj k ω 0) 0 * (spsaGradEst (fun _ ↦ 0) (fun _ ↦ 2) errCritU (errCritδ k)
        (errCritTraj k ω) (canonicalLamSeq · k ω) 0) 0 ∂ℙ =
      -(1 / 6 : ℝ) * (1 - errCritδ k / 2) * ∫ ω, ((errCritTraj k ω 0) 0) ^ 2 ∂ℙ := by
  intro ℙ
  obtain ⟨hnoise, hadapt⟩ := errCrit_noise_and_adapt
  have := hnoise.isProbabilityMeasure
  have hδ0 : ∀ s, 1 ≤ s → s ≤ k → 0 < errCritδ s := fun s hs _ ↦ errCrit_delta_pos hs
  have hδr : ∀ s, 1 ≤ s → s ≤ k → ∀ j : Fin 1, errCritδ s < 2 := fun s hs _ _ ↦
    lt_of_le_of_lt (errCrit_delta_le_half hs) (by norm_num)
  let ℱ := ogdLbFiltration (fun _ : LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1) ↦
    (0 : ProfileSpace (fun _ : Fin 1 ↦ 1))) canonicalLamSeq canonicalISeq
  let e0 : ActionSpace (fun _ : Fin 1 ↦ 1) 0 := WithLp.toLp 2 (fun _ ↦ 1)
  let ghat : LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1) → ActionSpace (fun _ : Fin 1 ↦ 1) 0 :=
    fun ω ↦ spsaGradEst (fun _ ↦ 0) (fun _ ↦ 2) errCritU (errCritδ k) (errCritTraj k ω)
      (canonicalLamSeq · k ω) 0
  let v : LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1) → ActionSpace (fun _ : Fin 1 ↦ 1) 0 :=
    fun ω ↦ (errCritTraj k ω 0) 0 • e0
  have hg_int : Integrable ghat ℙ :=
    integrable_spsaGradEst errCrit_isGame hnoise hadapt hk hδ0 hδr 0
  have hv_sm : StronglyMeasurable[ℱ k] v := by
    have ht_sm := stronglyMeasurable_ogdLbTrajectory errCrit_isGame hnoise hadapt
      (fun s hs h ↦ hδ0 s hs h.le) (fun s hs h ↦ hδr s hs h.le) (k := k)
    exact ((EuclideanSpace.proj (0 : Fin 1) :
      ActionSpace (fun _ : Fin 1 ↦ 1) 0 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
      ((PiLp.continuous_apply 2 (ActionSpace _) 0).comp_stronglyMeasurable ht_sm)).smul
      stronglyMeasurable_const
  have hv_bd : ∀ ω, ‖v ω‖ ≤ 2 := fun ω ↦ by
    have hmem := ogdLbTrajectory_mem_piLpStrategySet errCrit_isGame errCritγ errCritδ hnoise.a₁_mem
      canonicalLamSeq canonicalISeq k ω
    have hx : |(errCritTraj k ω 0) 0| ≤ 2 := by
      rw [← e1_norm_eq, ← dist_zero_right]
      exact Metric.mem_closedBall.mp ((mem_piLpStrategySet_iff.mp hmem) 0)
    rw [norm_smul, Real.norm_eq_abs, show ‖e0‖ = 1 by rw [e1_norm_eq]; norm_num [e0], mul_one]
    exact hx
  have hinner_int : Integrable (fun ω ↦ ⟪ghat ω, v ω⟫_ℝ) ℙ := by
    refine Integrable.mono' (hg_int.norm.const_mul 2)
      (hg_int.aestronglyMeasurable.inner (hv_sm.mono (ℱ.le k)).aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hv_bd ω)
      (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hid (ω : LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1)) :
      (errCritTraj k ω 0) 0 * (ghat ω) 0 = ⟪ghat ω, v ω⟫_ℝ := by
    have he0 : e0 0 = 1 := rfl
    dsimp only [v]
    rw [e1_inner_eq, PiLp.smul_apply, smul_eq_mul, he0, mul_one, mul_comm]
  change ∫ ω, (errCritTraj k ω 0) 0 * (ghat ω) 0 ∂ℙ = _
  simp_rw [hid]
  rw [← integral_condExp (ℱ.le k)]
  have hpull := condExp_bilin_of_stronglyMeasurable_right (B := innerSL ℝ) (μ := ℙ) (m := ℱ k)
    hv_sm hinner_int hg_int
  have hce := condExp_spsaGradEst_ae_eq_integral errCrit_isGame hnoise hadapt hk hδ0 hδr 0
  have hae : ℙ[fun ω ↦ ⟪ghat ω, v ω⟫_ℝ | ℱ k] =ᵐ[ℙ]
      fun ω ↦ (-(1 / 6 : ℝ) * (1 - errCritδ k / 2)) * ((errCritTraj k ω 0) 0) ^ 2 := by
    filter_upwards [hpull, hce] with ω hp hce_ω
    change ℙ[fun ω' ↦ ⟪ghat ω', v ω'⟫_ℝ | ℱ k] ω = _ at hp
    rw [hp]
    have hce' : ℙ[ghat | ℱ k] ω =
        (-(1 / 6 : ℝ) * (1 - errCritδ k / 2)) • errCritTraj k ω 0 := by
      refine hce_ω.trans (errCrit_integral_spsa (errCritTraj k ω)
        (ogdLbTrajectory_mem_piLpStrategySet errCrit_isGame errCritγ errCritδ hnoise.a₁_mem
          canonicalLamSeq canonicalISeq k ω)
        (errCrit_delta_pos hk) (lt_of_le_of_lt (errCrit_delta_le_half hk) (by norm_num)))
    have he0 : e0 0 = 1 := rfl
    rw [hce', innerSL_apply_apply, real_inner_smul_left, e1_inner_eq]
    dsimp only [v]; rw [PiLp.smul_apply, smul_eq_mul, he0, mul_one]; ring
  rw [integral_congr_ae hae, integral_const_mul]

private lemma errCrit_grad_sq_lower {k : ℕ} (hk : 1 ≤ k)
    (ω : LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1)) :
    ((spsaGradEst (fun _ ↦ 0) (fun _ ↦ 2) errCritU (errCritδ k) (errCritTraj k ω)
        (canonicalLamSeq · k ω) 0) 0) ^ 2 ≥
      (4 / 81 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) * (1 - (4 / 9 : ℝ) * ((errCritTraj k ω 0) 0) ^ 2) := by
  set a := (errCritTraj k ω 0) 0
  set l := (canonicalLamSeq 0 k ω : ActionSpace (fun _ : Fin 1 ↦ 1) 0) 0
  set δ := errCritδ k
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hδ0 : 0 < δ := errCrit_delta_pos hk
  have hδhalf : δ ≤ 1 / 2 := errCrit_delta_le_half hk
  have hinv_sq : ((1 : ℝ) / δ) ^ 2 = 4 * (k : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp only [δ, errCritδ]
    have h13 : ((k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = (k : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le]; norm_num
    rw [div_pow, one_pow, mul_pow, h13, Real.rpow_neg hk_pos.le]
    field_simp [(Real.rpow_pos_of_pos hk_pos (2 / 3)).ne']; norm_num
  by_cases ha_le : |a| ≤ 3 / 2
  · have hl_abs : |l| = 1 := by rw [← e1_norm_eq]; exact norm_eq_of_mem_sphere _
    have hl_sq : l ^ 2 = 1 := (sq_abs l).symm.trans (by rw [hl_abs, one_pow])
    set z := (1 - (2 : ℝ)⁻¹ * δ) * a + δ * l
    have hz_abs : |z| ≤ 13 / 8 := by
      have h1d : 0 ≤ 1 - (2 : ℝ)⁻¹ * δ := by linarith
      calc |z| ≤ |(1 - (2 : ℝ)⁻¹ * δ) * a| + |δ * l| := abs_add_le _ _
        _ = (1 - (2 : ℝ)⁻¹ * δ) * |a| + δ := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1d, abs_of_pos hδ0, hl_abs, mul_one]
        _ ≤ (1 - (2 : ℝ)⁻¹ * δ) * (3 / 2) + δ := by nlinarith
        _ = 3 / 2 + δ / 4 := by ring
        _ ≤ 13 / 8 := by linarith
    have hz_sq : z ^ 2 ≤ 169 / 64 := by
      have := pow_le_pow_left₀ (abs_nonneg z) hz_abs 2
      rw [sq_abs] at this; norm_num at this; exact this
    have hu_ge : (1 / 9 : ℝ) ≤ (1 / 3 : ℝ) - (1 / 12 : ℝ) * z ^ 2 := by linarith
    have hu_sq : (1 / 81 : ℝ) ≤ ((1 / 3 : ℝ) - (1 / 12 : ℝ) * z ^ 2) ^ 2 := by nlinarith
    have hg_sq : ((spsaGradEst (fun _ ↦ 0) (fun _ ↦ 2) errCritU δ (errCritTraj k ω)
        (canonicalLamSeq · k ω) 0) 0) ^ 2 =
        ((1 / δ) ^ 2) * ((1 / 3 : ℝ) - (1 / 12 : ℝ) * z ^ 2) ^ 2 := by
      simp only [spsaGradEst_apply, errCritU, appliedAction_apply, perturbDir_apply,
        sub_zero, e1_norm_eq, sq_abs, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, Nat.cast_one]
      have hz_eq : a + δ * (l - (2 : ℝ)⁻¹ * a) = z := by dsimp [z]; ring
      change ((1 : ℝ) / δ * (1 / 3 - 1 / 12 * (a + δ * (l - 2⁻¹ * a)) ^ 2) * l) ^ 2 = _
      rw [hz_eq]
      calc (1 / δ * (1 / 3 - 1 / 12 * z ^ 2) * l) ^ 2
          = (1 / δ) ^ 2 * (1 / 3 - 1 / 12 * z ^ 2) ^ 2 * l ^ 2 := by ring
        _ = (1 / δ) ^ 2 * (1 / 3 - 1 / 12 * z ^ 2) ^ 2 := by rw [hl_sq, mul_one]
    rw [hg_sq, hinv_sq]
    have hfac : 1 - (4 / 9 : ℝ) * a ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
    have h481 : (4 / 81 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) ≤
        4 * (k : ℝ) ^ (2 / 3 : ℝ) * ((1 / 3 : ℝ) - (1 / 12 : ℝ) * z ^ 2) ^ 2 := by
      nlinarith [Real.rpow_nonneg hk_pos.le (2 / 3 : ℝ)]
    nlinarith [Real.rpow_nonneg hk_pos.le (2 / 3 : ℝ)]
  · push Not at ha_le
    have ha_sq : (9 / 4 : ℝ) < a ^ 2 := by
      rw [← sq_abs a]; nlinarith [abs_nonneg a]
    have hrhs : (4 / 81 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) * (1 - (4 / 9 : ℝ) * a ^ 2) ≤ 0 := by
      have : 1 - (4 / 9 : ℝ) * a ^ 2 ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
    exact hrhs.trans (sq_nonneg _)

private lemma errCrit_recurrence (k : ℕ) (hk : 1 ≤ k) :
    let ℙ := lossyBanditMeasure (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1)
    let x_seq : ℕ → ℝ := fun m ↦ ∫ ω, ((errCritTraj m ω 0) 0) ^ 2 ∂ℙ
    0 ≤ x_seq k ∧ x_seq k ≤ 4 ∧
      (1 - (1 / 3 : ℝ) / (k : ℝ)) * x_seq k + (4 / 81 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ)) ≤
        x_seq (k + 1) := by
  intro ℙ x_seq
  obtain ⟨hnoise, hadapt⟩ := errCrit_noise_and_adapt
  have := hnoise.isProbabilityMeasure
  have hδ0 : ∀ s, 1 ≤ s → s ≤ k + 1 → 0 < errCritδ s := fun s hs _ ↦ errCrit_delta_pos hs
  have hδr : ∀ s, 1 ≤ s → s ≤ k + 1 → ∀ j : Fin 1, errCritδ s < 2 := fun s hs _ _ ↦
    lt_of_le_of_lt (errCrit_delta_le_half hs) (by norm_num)
  let X : ℕ → LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1) → ℝ := fun m ω ↦ (errCritTraj m ω 0) 0
  let ghat : LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1) → ActionSpace (fun _ : Fin 1 ↦ 1) 0 :=
    fun ω ↦ spsaGradEst (fun _ ↦ 0) (fun _ ↦ 2) errCritU (errCritδ k) (errCritTraj k ω)
      (canonicalLamSeq · k ω) 0
  let G : LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1) → ℝ := fun ω ↦ (ghat ω) 0
  have hX_meas (m : ℕ) (hm : m ≤ k + 1) : Measurable (X m) := by
    have htm := (stronglyMeasurable_ogdLbTrajectory errCrit_isGame hnoise hadapt
      (fun s hs h ↦ hδ0 s hs (by omega)) (fun s hs h ↦ hδr s hs (by omega))
      (k := m)).measurable.mono ((ogdLbFiltration _ canonicalLamSeq canonicalISeq).le m) le_rfl
    exact (EuclideanSpace.proj (0 : Fin 1) :
      ActionSpace (fun _ : Fin 1 ↦ 1) 0 →L[ℝ] ℝ).continuous.measurable.comp
      ((PiLp.continuous_apply 2 (ActionSpace _) 0).measurable.comp htm)
  have hX_bd (m : ℕ) (ω) : |X m ω| ≤ 2 := by
    rw [← e1_norm_eq, ← dist_zero_right]
    exact Metric.mem_closedBall.mp ((mem_piLpStrategySet_iff.mp
      (ogdLbTrajectory_mem_piLpStrategySet errCrit_isGame errCritγ errCritδ hnoise.a₁_mem
        canonicalLamSeq canonicalISeq m ω)) 0)
  have hX_int (m : ℕ) (hm : m ≤ k + 1) : Integrable (fun ω ↦ (X m ω) ^ 2) ℙ :=
    Integrable.of_bound ((hX_meas m hm).pow_const 2).aestronglyMeasurable 4 (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (X m ω)]
      nlinarith [abs_nonneg (X m ω), hX_bd m ω])
  have hxk_nn : 0 ≤ x_seq k := integral_nonneg fun _ ↦ sq_nonneg _
  have hxk_le4 : x_seq k ≤ 4 := by
    refine (integral_mono_ae (hX_int k (by omega)) (integrable_const 4)
      (.of_forall fun ω ↦ ?_)).trans_eq (by simp [probReal_univ])
    dsimp only; rw [← sq_abs (X k ω)]; nlinarith [abs_nonneg (X k ω), hX_bd k ω]
  have hg_L2 := memLp_spsaGradEst errCrit_isGame hnoise hadapt hk
    (fun s hs h ↦ hδ0 s hs (by omega)) (fun s hs h ↦ hδr s hs (by omega)) 0
  have hG_aesm : AEStronglyMeasurable G ℙ := (EuclideanSpace.proj (0 : Fin 1) :
    ActionSpace (fun _ : Fin 1 ↦ 1) 0 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
    hg_L2.aestronglyMeasurable
  have hG_bd (ω) : |G ω| ≤ utilityBound errCritA errCritU 0 / errCritδ k := by
    rw [← e1_norm_eq]
    exact norm_spsaGradEst_le errCrit_isGame (errCrit_delta_pos hk)
      (fun _ ↦ lt_of_le_of_lt (errCrit_delta_le_half hk) (by norm_num))
      (ogdLbTrajectory_mem_piLpStrategySet errCrit_isGame errCritγ errCritδ hnoise.a₁_mem
        canonicalLamSeq canonicalISeq k ω) _ 0
  have hG_sq_int : Integrable (fun ω ↦ (G ω) ^ 2) ℙ :=
    Integrable.of_bound (hG_aesm.pow 2)
      ((utilityBound errCritA errCritU 0 / errCritδ k) ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (G ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hG_bd ω) 2)
  have hXG_int : Integrable (fun ω ↦ X k ω * G ω) ℙ :=
    Integrable.of_bound ((hX_meas k (by omega)).aestronglyMeasurable.mul hG_aesm)
      (2 * (utilityBound errCritA errCritU 0 / errCritδ k)) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hX_bd k ω) (hG_bd ω) (abs_nonneg _) (by positivity))
  have hmem0 : (0 : ProfileSpace (fun _ : Fin 1 ↦ 1)) ∈ piLpStrategySet errCritA :=
    mem_piLpStrategySet_iff.mpr fun _ ↦ by simp [errCritA]
  have hae_I := ae_canonicalISeq_eq_one (A := errCritA) (fun _ ↦ Nat.one_pos) hmem0 0 k hk
  have hae_step : ∀ᵐ ω ∂ℙ, (X (k + 1) ω) ^ 2 =
      ((X k ω) ^ 2 + (2 / (k : ℝ)) * (X k ω * G ω)) + (1 / (k : ℝ)) ^ 2 * (G ω) ^ 2 := by
    filter_upwards [hae_I] with ω hI
    have hmem_k : errCritTraj k ω 0 ∈ errCritA 0 := (mem_piLpStrategySet_iff.mp
      (ogdLbTrajectory_mem_piLpStrategySet errCrit_isGame errCritγ errCritδ hnoise.a₁_mem
        canonicalLamSeq canonicalISeq k ω)) 0
    have hnc := errCrit_no_clip hk hmem_k (canonicalLamSeq · k ω)
    have hto : WithLp.toLp 2 (fun _ : Fin 1 ↦ errCritTraj k ω 0) = errCritTraj k ω := by
      ext i j; obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
    rw [hto] at hnc
    have hnext : errCritTraj (k + 1) ω 0 =
        errCritTraj k ω 0 + (1 / (k : ℝ)) • ghat ω := by
      dsimp only [errCritTraj]
      rw [ogdLbTrajectory_succ_of_pos _ _ _ _ _ _ _ _ _ hk, ogdLbStep_apply,
        ite_eq_left_iff.mpr (by rw [hI]; norm_num),
        projActionSet_eq_hilbertProjection (errCrit_isGame.nonempty 0) (errCrit_isGame.isComplete 0)
          (errCrit_isGame.convex 0)]
      exact hilbertProjection_eq_self (errCrit_isGame.nonempty 0) (errCrit_isGame.isComplete 0)
        (errCrit_isGame.convex 0) hnc
    have hnext_c : X (k + 1) ω = X k ω + (1 / (k : ℝ)) * G ω := by
      dsimp only [X, G]; rw [hnext]; rfl
    rw [hnext_c]; ring
  have hsum_int : Integrable
      (fun ω ↦ ((X k ω) ^ 2 + (2 / (k : ℝ)) * (X k ω * G ω)) + (1 / (k : ℝ)) ^ 2 * (G ω) ^ 2)
      ℙ := ((hX_int k (by omega)).add (hXG_int.const_mul _)).add (hG_sq_int.const_mul _)
  have hx_eq : x_seq (k + 1) =
      x_seq k + (2 / (k : ℝ)) * ∫ ω, X k ω * G ω ∂ℙ + (1 / (k : ℝ)) ^ 2 * ∫ ω, (G ω) ^ 2 ∂ℙ := by
    change ∫ ω, (X (k + 1) ω) ^ 2 ∂ℙ = _
    have hadd1 : ∫ ω, ((X k ω) ^ 2 + (2 / (k : ℝ)) * (X k ω * G ω)) +
        (1 / (k : ℝ)) ^ 2 * (G ω) ^ 2 ∂ℙ =
        ∫ ω, ((X k ω) ^ 2 + (2 / (k : ℝ)) * (X k ω * G ω)) ∂ℙ +
          ∫ ω, (1 / (k : ℝ)) ^ 2 * (G ω) ^ 2 ∂ℙ :=
      integral_add ((hX_int k (by omega)).add (hXG_int.const_mul (2 / (k : ℝ))))
        (hG_sq_int.const_mul ((1 / (k : ℝ)) ^ 2))
    have hadd2 : ∫ ω, ((X k ω) ^ 2 + (2 / (k : ℝ)) * (X k ω * G ω)) ∂ℙ =
        ∫ ω, (X k ω) ^ 2 ∂ℙ + ∫ ω, (2 / (k : ℝ)) * (X k ω * G ω) ∂ℙ :=
      integral_add (hX_int k (by omega)) (hXG_int.const_mul (2 / (k : ℝ)))
    rw [integral_congr_ae hae_step, hadd1, hadd2, integral_const_mul, integral_const_mul]
  have hcross := errCrit_cross_integral k hk
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hcross_val : (2 / (k : ℝ)) * ∫ ω, X k ω * G ω ∂ℙ =
      -((1 / 3 : ℝ) / (k : ℝ)) * x_seq k + (1 / 12 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ)) * x_seq k := by
    change (2 / (k : ℝ)) * (∫ ω, (errCritTraj k ω 0) 0 * (spsaGradEst (fun _ ↦ 0) (fun _ ↦ 2)
      errCritU (errCritδ k) (errCritTraj k ω) (canonicalLamSeq · k ω) 0) 0 ∂ℙ) = _
    rw [hcross]
    have hpow : (1 / (k : ℝ)) * errCritδ k = (1 / 2 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ)) := by
      dsimp only [errCritδ]
      rw [one_div, ← Real.rpow_neg_one (k : ℝ), ← mul_assoc, mul_comm ((k : ℝ) ^ (-1 : ℝ)) (1 / 2),
        mul_assoc, ← Real.rpow_add hk_pos, show (-1 : ℝ) + -(1 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num]
    calc (2 / (k : ℝ)) * (-(1 / 6 : ℝ) * (1 - errCritδ k / 2) * x_seq k)
        = -((1 / 3 : ℝ) / (k : ℝ)) * x_seq k +
          (1 / 6 : ℝ) * ((1 / (k : ℝ)) * errCritδ k) * x_seq k := by ring
      _ = -((1 / 3 : ℝ) / (k : ℝ)) * x_seq k +
          (1 / 12 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ)) * x_seq k := by rw [hpow]; ring
  have hlb_int : Integrable (fun ω ↦ (4 / 81 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) *
      (1 - (4 / 9 : ℝ) * (X k ω) ^ 2)) ℙ :=
    ((integrable_const 1).sub ((hX_int k (by omega)).const_mul (4 / 9 : ℝ))).const_mul _
  have hG_lb := integral_mono_ae hlb_int hG_sq_int (.of_forall fun ω ↦ errCrit_grad_sq_lower hk ω)
  have hG_lb_val : (4 / 81 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ)) -
      (16 / 729 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ)) * x_seq k ≤
      (1 / (k : ℝ)) ^ 2 * ∫ ω, (G ω) ^ 2 ∂ℙ := by
    have hmul := mul_le_mul_of_nonneg_left hG_lb (by positivity : 0 ≤ (1 / (k : ℝ)) ^ 2)
    rw [integral_const_mul, integral_sub (integrable_const 1) ((hX_int k (by omega)).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul] at hmul
    have hpow : (1 / (k : ℝ)) ^ 2 * (k : ℝ) ^ (2 / 3 : ℝ) = (k : ℝ) ^ (-(4 / 3 : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_neg hk_pos.le,
        ← Real.rpow_add hk_pos]
      congr 1; norm_num
    refine le_trans (le_of_eq ?_) hmul
    change (4 / 81 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ)) -
        (16 / 729 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ)) * x_seq k =
      (1 / (k : ℝ)) ^ 2 * ((4 / 81 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) * (1 - 4 / 9 * x_seq k))
    calc (4 / 81 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ)) -
          (16 / 729 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ)) * x_seq k
        = (4 / 81 : ℝ) * ((1 / (k : ℝ)) ^ 2 * (k : ℝ) ^ (2 / 3 : ℝ)) * (1 - 4 / 9 * x_seq k) := by
            rw [hpow]; ring
      _ = _ := by ring
  have hrem_nn : 0 ≤ ((1 / 12 : ℝ) - 16 / 729) * (k : ℝ) ^ (-(4 / 3 : ℝ)) * x_seq k := by
    have : 0 ≤ (k : ℝ) ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg hk_pos.le _
    nlinarith
  refine ⟨hxk_nn, hxk_le4, ?_⟩
  linarith

private lemma errCrit_one_add_rpow_ineq {k : ℕ} (hk : 1 ≤ k) :
    1 - (2 / 3 : ℝ) / (k : ℝ) ^ 2 ≤
      (1 + 1 / (k : ℝ)) ^ (1 / 3 : ℝ) * (1 - (1 / 3 : ℝ) / (k : ℝ)) := by
  set t := 1 / (k : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
  set v := (2 / 3 : ℝ) * t ^ 2
  have hv0 : 0 ≤ v := by positivity
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hv1 : v ≤ 2 / 3 := by dsimp only [v]; nlinarith
  have h1v0 : 0 ≤ 1 - v := by linarith
  have hcub_le : (1 - v) ^ (3 : ℕ) ≤ 1 - v := by
    have hsq : (1 - v) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hpoly_le : 1 - v ≤ (1 + t) * (1 - t / 3) ^ (3 : ℕ) := by
    have hdiff : (1 + t) * (1 - t / 3) ^ (3 : ℕ) - (1 - v) = (8 - t) * t ^ 3 / 27 := by
      dsimp [v]; ring
    have : 0 ≤ (8 - t) * t ^ 3 / 27 := by nlinarith [pow_nonneg ht0 3]
    linarith
  have hr := Real.rpow_le_rpow (pow_nonneg h1v0 3) (hcub_le.trans hpoly_le)
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hL : ((1 - v) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = 1 - v := by
    rw [← Real.rpow_natCast (1 - v) 3, ← Real.rpow_mul h1v0]; norm_num
  have hR : ((1 + t) * (1 - t / 3) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) =
      (1 + t) ^ (1 / 3 : ℝ) * (1 - t / 3) := by
    have h1t3 : 0 ≤ 1 - t / 3 := by linarith
    rw [Real.mul_rpow (by linarith) (pow_nonneg h1t3 3), ← Real.rpow_natCast (1 - t / 3) 3,
      ← Real.rpow_mul h1t3]
    norm_num
  rw [hL, hR] at hr
  refine le_trans (le_of_eq (by dsimp only [v, t]; ring)) (hr.trans_eq (by dsimp only [t]; ring))

private lemma errCrit_step_y (k : ℕ) (hk : 1 ≤ k) :
    let ℙ := lossyBanditMeasure (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1)
    let y : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (1 / 3 : ℝ) * ∫ ω, ((errCritTraj m ω 0) 0) ^ 2 ∂ℙ
    (4 / 81 : ℝ) / (k : ℝ) - (8 / 3 : ℝ) * (k : ℝ) ^ (-(5 / 3 : ℝ)) ≤ y (k + 1) - y k := by
  intro ℙ y
  obtain ⟨hx_nn, hx_le4, hrec⟩ := errCrit_recurrence k hk
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hk1_pos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hrec (Real.rpow_nonneg hk1_pos.le (1 / 3 : ℝ))
  have hk1_split : ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) =
      (k : ℝ) ^ (1 / 3 : ℝ) * (1 + 1 / (k : ℝ)) ^ (1 / 3 : ℝ) := by
    have hbase : ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + 1 / (k : ℝ)) := by
      push_cast; field_simp [hk_pos.ne']
    rw [hbase, Real.mul_rpow hk_pos.le (by positivity)]
  have hterm1 : y k - (8 / 3 : ℝ) * (k : ℝ) ^ (-(5 / 3 : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * ((1 - (1 / 3 : ℝ) / (k : ℝ)) *
        ∫ ω, ((errCritTraj k ω 0) 0) ^ 2 ∂ℙ) := by
    rw [hk1_split]
    have h1 := mul_le_mul_of_nonneg_right (errCrit_one_add_rpow_ineq hk)
      (mul_nonneg (Real.rpow_nonneg hk_pos.le (1 / 3 : ℝ)) hx_nn)
    have hpow : (k : ℝ) ^ (1 / 3 : ℝ) / (k : ℝ) ^ 2 = (k : ℝ) ^ (-(5 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_neg hk_pos.le,
        ← Real.rpow_add hk_pos]
      congr 1; norm_num
    have h2 : (8 / 3 : ℝ) * (k : ℝ) ^ (-(5 / 3 : ℝ)) ≥
        (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) / (k : ℝ) ^ 2 *
          ∫ ω, ((errCritTraj k ω 0) 0) ^ 2 ∂ℙ := by
      rw [mul_div_assoc, hpow]
      have : 0 ≤ (k : ℝ) ^ (-(5 / 3 : ℝ)) := Real.rpow_nonneg hk_pos.le _
      nlinarith
    have hid : y k - (2 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) / (k : ℝ) ^ 2 *
          ∫ ω, ((errCritTraj k ω 0) 0) ^ 2 ∂ℙ =
        (1 - (2 / 3 : ℝ) / (k : ℝ) ^ 2) *
          ((k : ℝ) ^ (1 / 3 : ℝ) * ∫ ω, ((errCritTraj k ω 0) 0) ^ 2 ∂ℙ) := by
      dsimp only [y]; ring
    exact le_trans (by linarith) (h1.trans_eq (by ring))
  have hterm2 : (4 / 81 : ℝ) / (k : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * ((4 / 81 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ))) := by
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hr := Real.rpow_le_rpow hk_pos.le hk_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hpow : (k : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ)) = 1 / (k : ℝ) := by
      rw [← Real.rpow_add hk_pos, show (1 / 3 : ℝ) + -(4 / 3 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, one_div]
    calc (4 / 81 : ℝ) / (k : ℝ)
        = (k : ℝ) ^ (1 / 3 : ℝ) * ((4 / 81 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ))) := by
            rw [mul_left_comm, hpow]; ring
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * ((4 / 81 : ℝ) * (k : ℝ) ^ (-(4 / 3 : ℝ))) := by
            gcongr
  change _ ≤ y (k + 1) - y k
  dsimp only [y] at hmul ⊢
  rw [mul_add] at hmul
  linarith

private lemma tendsto_sum_Icc_inv_atTop :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hnb : ¬ ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 : ℝ) / (k : ℝ) ≤ M := by
    intro hle
    exact Real.not_summable_one_div_natCast
      (summable_of_sum_range_le (fun _ ↦ by positivity) hle)
  push Not at hnb
  obtain ⟨n₀, hn₀⟩ := hnb
  have hsplit : ∀ d : ℕ, ∑ k ∈ Finset.range (d + 1), (1 : ℝ) / (k : ℝ) =
      ∑ k ∈ Finset.Icc 1 d, (1 : ℝ) / (k : ℝ) := by
    intro d
    induction d with
    | zero => simp
    | succ s ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]
  refine ⟨n₀, fun m hm ↦ ?_⟩
  have hsub : ∑ k ∈ Finset.range n₀, (1 : ℝ) / (k : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
    rw [← hsplit m]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ ↦ by positivity
  linarith

private lemma errCrit_diverge :
    let ℙ := lossyBanditMeasure (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1)
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 / 3 : ℝ) * ∫ ω, ‖errCritApplied k ω - 0‖ ^ 2 ∂ℙ)
      atTop atTop := by
  intro ℙ
  obtain ⟨hnoise, hadapt⟩ := errCrit_noise_and_adapt
  have := hnoise.isProbabilityMeasure
  let y : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (1 / 3 : ℝ) * ∫ ω, ((errCritTraj m ω 0) 0) ^ 2 ∂ℙ
  have hy_rec (m : ℕ) :
      y 1 + (4 / 81 : ℝ) * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) -
        (8 / 3 : ℝ) * ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ (-(5 / 3 : ℝ)) ≤ y (m + 1) := by
    induction m with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have hs := errCrit_step_y (d + 1) (by omega)
      change (4 / 81 : ℝ) / ((d + 1 : ℕ) : ℝ) -
        (8 / 3 : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ)) ≤ y (d + 2) - y (d + 1) at hs
      have hdiv : (4 / 81 : ℝ) * (1 / ((d + 1 : ℕ) : ℝ)) = (4 / 81 : ℝ) / ((d + 1 : ℕ) : ℝ) := by
        ring
      change _ ≤ y (d + 2)
      rw [mul_add, mul_add, hdiv]
      linarith
  have h53_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(5 / 3 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  let C₅ : ℝ := (8 / 3 : ℝ) * ∑' k : ℕ, (k : ℝ) ^ (-(5 / 3 : ℝ))
  have hy_lb (m : ℕ) :
      (4 / 81 : ℝ) * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) - C₅ ≤ y (m + 1) := by
    have hsum_le := h53_sum.sum_le_tsum (Finset.Icc 1 m) fun _ _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hy1_nn : 0 ≤ y 1 := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (integral_nonneg fun _ ↦ sq_nonneg _)
    have hC := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 8 / 3)
    dsimp only [C₅]
    linarith [hy_rec m]
  have hy_tend : Tendsto y atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have ht : Tendsto (fun m : ℕ ↦
        (4 / 81 : ℝ) * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) - C₅) atTop atTop :=
      (tendsto_sum_Icc_inv_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono hy_lb ht
  have happ_lb (k : ℕ) (hk : 1 ≤ k) :
      (9 / 32 : ℝ) * y k - 1 / 4 ≤
        (k : ℝ) ^ (1 / 3 : ℝ) * ∫ ω, ‖errCritApplied k ω - 0‖ ^ 2 ∂ℙ := by
    have hk_pos : 0 < (k : ℝ) := by positivity
    have hδ_pos := errCrit_delta_pos hk
    have hδ_half := errCrit_delta_le_half hk
    have h1d : 3 / 4 ≤ 1 - errCritδ k / 2 := by linarith
    have hpw (ω : LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1)) :
        (9 / 32 : ℝ) * ((errCritTraj k ω 0) 0) ^ 2 - (errCritδ k) ^ 2 ≤
          ‖errCritApplied k ω - 0‖ ^ 2 := by
      set a := (errCritTraj k ω 0) 0
      set l := (canonicalLamSeq 0 k ω : ActionSpace (fun _ : Fin 1 ↦ 1) 0) 0
      have hl_abs : |l| = 1 := by rw [← e1_norm_eq]; exact norm_eq_of_mem_sphere _
      have hl_sq : l ^ 2 = 1 := (sq_abs l).symm.trans (by rw [hl_abs, one_pow])
      have hnorm : ‖errCritApplied k ω - 0‖ ^ 2 =
          ((1 - errCritδ k / 2) * a + errCritδ k * l) ^ 2 := by
        rw [sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, e1_norm_eq, sq_abs]
        simp only [errCritApplied, ogdLbApplied_apply, appliedAction_apply, perturbDir_apply,
          PiLp.sub_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change ((a + errCritδ k * (l - 2⁻¹ * a)) ^ 2) = _
        congr 1; ring
      have hsq_id : (1 / 2 : ℝ) * ((1 - errCritδ k / 2) * a) ^ 2 - (errCritδ k) ^ 2 ≤
          ((1 - errCritδ k / 2) * a + errCritδ k * l) ^ 2 := by
        have hnn : 0 ≤ ((1 - errCritδ k / 2) * a + 2 * (errCritδ k * l)) ^ 2 := sq_nonneg _
        have hdl : (errCritδ k * l) ^ 2 = (errCritδ k) ^ 2 := by
          calc (errCritδ k * l) ^ 2 = (errCritδ k) ^ 2 * l ^ 2 := by ring
            _ = (errCritδ k) ^ 2 := by rw [hl_sq, mul_one]
        nlinarith [hdl]
      have h932 : (9 / 32 : ℝ) * a ^ 2 ≤ (1 / 2 : ℝ) * ((1 - errCritδ k / 2) * a) ^ 2 := by
        have h916 : (9 / 16 : ℝ) ≤ (1 - errCritδ k / 2) ^ 2 := by nlinarith
        nlinarith [sq_nonneg a]
      linarith
    have htm := (stronglyMeasurable_ogdLbTrajectory errCrit_isGame hnoise hadapt
      (fun s hs _ ↦ errCrit_delta_pos hs)
      (fun s hs _ _ ↦ lt_of_le_of_lt (errCrit_delta_le_half hs) (by norm_num))
      (k := k)).measurable.mono ((ogdLbFiltration _ canonicalLamSeq canonicalISeq).le k) le_rfl
    have hxm : Measurable (fun ω ↦ (errCritTraj k ω 0) 0) := (EuclideanSpace.proj (0 : Fin 1) :
      ActionSpace (fun _ : Fin 1 ↦ 1) 0 →L[ℝ] ℝ).continuous.measurable.comp
      ((PiLp.continuous_apply 2 (ActionSpace _) 0).measurable.comp htm)
    have hX_bd (ω) : |(errCritTraj k ω 0) 0| ≤ 2 := by
      rw [← e1_norm_eq, ← dist_zero_right]
      exact Metric.mem_closedBall.mp ((mem_piLpStrategySet_iff.mp
        (ogdLbTrajectory_mem_piLpStrategySet errCrit_isGame errCritγ errCritδ hnoise.a₁_mem
          canonicalLamSeq canonicalISeq k ω)) 0)
    have hx_int : Integrable (fun ω ↦ ((errCritTraj k ω 0) 0) ^ 2) ℙ :=
      Integrable.of_bound (hxm.pow_const 2).aestronglyMeasurable 4 (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs ((errCritTraj k ω 0) 0)]
        nlinarith [abs_nonneg ((errCritTraj k ω 0) 0), hX_bd ω])
    have happ_m : Measurable (fun ω ↦ ‖errCritApplied k ω - 0‖ ^ 2) := by
      have hm_app : Measurable (errCritApplied k) := by
        refine (PiLp.continuous_toLp 2 (ActionSpace (fun _ : Fin 1 ↦ 1))).measurable.comp
          (measurable_pi_iff.mpr fun j ↦ ?_)
        obtain rfl : j = 0 := Subsingleton.elim j 0
        have hm0 := (PiLp.continuous_apply 2 (ActionSpace _) 0).measurable.comp htm
        have hlam0 := continuous_subtype_val.measurable.comp (hnoise.measurable_lam 0 hk)
        have happ0 : (fun ω ↦ (errCritApplied k ω) 0) = fun ω ↦ errCritTraj k ω 0 +
            errCritδ k • ((canonicalLamSeq 0 k ω : ActionSpace (fun _ : Fin 1 ↦ 1) 0) -
              (2 : ℝ)⁻¹ • (errCritTraj k ω 0 - 0)) := funext fun ω ↦ by
          rw [errCritApplied, ogdLbApplied_apply, appliedAction_eq_shrunkAction_add,
            shrunkAction_apply]
          dsimp only [errCritTraj]
          module
        change Measurable fun ω ↦ (errCritApplied k ω) 0
        rw [happ0]
        exact hm0.add ((hlam0.sub ((hm0.sub (measurable_const : Measurable fun _ ↦
          (0 : ActionSpace (fun _ : Fin 1 ↦ 1) 0))).const_smul (2 : ℝ)⁻¹)).const_smul
          (errCritδ k))
      exact ((hm_app.sub (measurable_const : Measurable fun _ ↦
        (0 : ProfileSpace (fun _ : Fin 1 ↦ 1)))).norm.pow_const 2)
    have happ_int : Integrable (fun ω ↦ ‖errCritApplied k ω - 0‖ ^ 2) ℙ :=
      Integrable.of_bound happ_m.aestronglyMeasurable 4 (.of_forall fun ω ↦ by
        have hm := errCrit_isGame.appliedAction_mem_piLpStrategySet
          (ogdLbTrajectory_mem_piLpStrategySet errCrit_isGame errCritγ errCritδ hnoise.a₁_mem
            canonicalLamSeq canonicalISeq k ω) hδ_pos (fun _ ↦ lt_of_le_of_lt hδ_half
              (by norm_num)) (canonicalLamSeq · k ω)
        have hm' : errCritApplied k ω ∈ piLpStrategySet errCritA := by
          rw [errCritApplied, ogdLbApplied_apply]; exact hm
        have ha_n : ‖errCritApplied k ω‖ ≤ 2 := by
          rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
          have h0 := Metric.mem_closedBall.mp ((mem_piLpStrategySet_iff.mp hm') 0)
          rw [dist_zero_right] at h0
          calc Real.sqrt (‖errCritApplied k ω 0‖ ^ 2) = ‖errCritApplied k ω 0‖ :=
              Real.sqrt_sq (norm_nonneg _)
            _ ≤ 2 := h0
        rw [Real.norm_of_nonneg (sq_nonneg _), sub_zero]
        nlinarith [norm_nonneg (errCritApplied k ω)])
    have hint_lb := integral_mono
      (f := fun ω ↦ (9 / 32 : ℝ) * ((errCritTraj k ω 0) 0) ^ 2 - (errCritδ k) ^ 2)
      ((hx_int.const_mul (9 / 32 : ℝ)).sub (integrable_const _)) happ_int hpw
    rw [integral_sub (hx_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_lb
    have hmul := mul_le_mul_of_nonneg_left hint_lb (Real.rpow_nonneg hk_pos.le (1 / 3 : ℝ))
    have hkr_le : (k : ℝ) ^ (1 / 3 : ℝ) * (errCritδ k) ^ 2 ≤ 1 / 4 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hr : (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
        simpa [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hk1
          (by norm_num : -(1 / 3 : ℝ) ≤ 0)
      have hpow : (k : ℝ) ^ (1 / 3 : ℝ) * (errCritδ k) ^ 2 =
          (1 / 4 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
        dsimp only [errCritδ]
        rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
          mul_left_comm, ← Real.rpow_add hk_pos]
        norm_num
      rw [hpow]; linarith
    dsimp only [y]
    linarith
  exact (tendsto_atTop_mono' atTop (eventually_ge_atTop 1 |>.mono happ_lb))
    ((hy_tend.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds)

/-- **Refutation of the un-corrected `O(k ^ (-1/3))` rate at critical strong monotonicity
`β = 1/6` in Theorem 3 (`\label{the2}`, `0514_auto_bandit.tex:1019, 1724`)**: on the 1-player, 1D
`(1/6)`-strongly monotone concave Lipschitz game (`A_0 = [-2, 2]`, `c_0 = 0`, `r_0 = 2`,
`u_0(x) = 1/3 - ‖x‖^2 / 12`, `L_0 = 1/6`) starting at `a_1 = 0` with `p_0 = 1`, `γ_k = 1/k`,
`δ_k = (1/2) k^(-1/3)`, every standing and local hypothesis holds (`0` is the unique Nash
equilibrium), while `k^(1/3) 𝔼[‖â_k - 0‖²] → +∞`, directly refuting `=O[atTop] (k ^ (-1/3))`
(repaired to `O(k ^ (-1/3) log k)` in `theorem3_mean_squared_rate_critical`). -/
theorem theorem3_critical_beta_counterexample :
    let A : ActionSets (fun _ : Fin 1 ↦ 1) := fun _ ↦ Metric.closedBall 0 2
    let c : ∀ i, ActionSpace (fun _ : Fin 1 ↦ 1) i := fun _ ↦ 0
    let r : Fin 1 → ℝ := fun _ ↦ 2
    let L : Fin 1 → ℝ := fun _ ↦ 1 / 6
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let β : ℝ := 1 / 6
    let u : UtilityFn (fun _ : Fin 1 ↦ 1) :=
      fun _ x ↦ (1 / 3 : ℝ) - (1 / 12 : ℝ) * ‖x 0‖ ^ 2
    let a₁ : LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1) → ProfileSpace (fun _ : Fin 1 ↦ 1) :=
      fun _ ↦ 0
    let γ_seq : Fin 1 → ℕ → LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1) → ℝ :=
      fun _ k _ ↦ 1 / (k : ℝ)
    let δ_seq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 3 : ℝ))
    let ℙ := lossyBanditMeasure (fun _ : Fin 1 ↦ 1) p
    let applied := ogdLbApplied A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq
    IsConcaveLipschitzGame A c r L u ∧
      IsStronglyMonotoneGame A β u ∧
      IsLossyBanditNoise ℙ A p a₁ canonicalLamSeq canonicalISeq ∧
      IsChannelAdaptedStep a₁ canonicalLamSeq canonicalISeq ℙ γ_seq ∧
      (0 < δ_seq 1 ∧ ∀ j, δ_seq 1 < r j) ∧
      (IsNashEquilibriumOn A u (WithLp.ofLp (0 : ProfileSpace (fun _ : Fin 1 ↦ 1))) ∧
        ∀ aStar : ProfileSpace (fun _ : Fin 1 ↦ 1),
          IsNashEquilibriumOn A u (WithLp.ofLp aStar) → aStar = 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 / 3 : ℝ) * ∫ ω, ‖applied k ω - 0‖ ^ 2 ∂ℙ)
        atTop atTop ∧
      ¬ ((fun k : ℕ ↦ ∫ ω, ‖applied k ω - 0‖ ^ 2 ∂ℙ) =O[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (-2 * min β (1 / 6)))) := by
  intro A c r L p β u a₁ γ_seq δ_seq ℙ applied
  have hmem0 : (0 : ProfileSpace (fun _ : Fin 1 ↦ 1)) ∈ piLpStrategySet errCritA :=
    mem_piLpStrategySet_iff.mpr fun _ ↦ by simp [errCritA]
  have hnoise := isLossyBanditNoise_canonical (A := errCritA) (d := fun _ : Fin 1 ↦ 1)
    (p := p) (fun _ ↦ Nat.one_pos) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hmem0
  have := hnoise.isProbabilityMeasure
  have hadapt : IsChannelAdaptedStep a₁ canonicalLamSeq canonicalISeq ℙ γ_seq :=
    isChannelAdaptedStep_of_deterministic _ _ _ ℙ (fun _ m ↦ 1 / (m : ℝ))
  have hdiv : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 / 3 : ℝ) * ∫ ω, ‖applied k ω - 0‖ ^ 2 ∂ℙ)
      atTop atTop := errCrit_diverge
  refine ⟨errCrit_isGame, errCrit_isStrong, hnoise, hadapt,
    ⟨by norm_num [δ_seq], fun _ ↦ by norm_num [δ_seq, r]⟩, errCrit_unique_ne, hdiv,
    fun hbigO ↦ ?_⟩
  rw [min_self, show (-2 : ℝ) * (1 / 6 : ℝ) = -(1 / 3 : ℝ) by norm_num] at hbigO
  obtain ⟨C, hC⟩ := hbigO.bound
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hC
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hdiv.eventually_ge_atTop (C + 1))
  let K := max 1 (max K₁ K₂)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < (K : ℝ) := by positivity
  have hK_rpow : 0 < (K : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hK_pos _
  have hbo := hK₁ K ((le_max_left _ _).trans (le_max_right _ _))
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hK_pos.le _)] at hbo
  have hmul := mul_le_mul_of_nonneg_left hbo hK_rpow.le
  have hid : (K : ℝ) ^ (1 / 3 : ℝ) * (K : ℝ) ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hK_pos, add_neg_cancel, Real.rpow_zero]
  have hgt := hK₂ K ((le_max_right _ _).trans (le_max_right _ _))
  have halg : (K : ℝ) ^ (1 / 3 : ℝ) * (C * (K : ℝ) ^ (-(1 / 3 : ℝ))) = C := by
    rw [mul_left_comm, hid, mul_one]
  linarith

end CriticalBetaErratum

end Papers.arxiv_2205_06968
