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

public import Papers.arxiv_2205_06968.NoiseSpaceAndWitnesses

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Formal Disproofs for SPSA Bias and Monotone Drift Bounds

Public `0-sorry`, standard-Lean-axioms disproofs of two literal `√N` discrepancies in
`arXiv:2205.06968v1` on genuine `IsConcaveLipschitzGame` and `isLossyBanditNoise_canonical`
instances satisfying all standing and local hypotheses:

* `spsaBias_literal_sqrtN_counterexample`: refutes `‖ζ_{i,k}‖ ≤ L_i √N δ_k` (`\label{spsa}`,
  `\eqref{bik}`, `0514_auto_bandit.tex:1115`) due to omitting the safety-ball pivot shift
  `B_j / r_j`.
* `lemma6_literal_sqrtN_counterexample`: refutes the literal `√N` drift inequality
  (`\label{lemma-convergence}`, `0514_auto_bandit.tex:1144-1160`) on a 2-player strictly
  monotone concave game.
-/

public section

namespace Papers.arxiv_2205_06968

open Filter MeasureTheory GameTheory Optimization
open TauCeti.Probability (uniformSphereMeasure uniformBallMeasure ae_mem_ball_uniformBallMeasure
  integral_coe_uniformSphereMeasure)
open scoped Topology InnerProductSpace

/-! ### 1. Shared 1D Euclidean, Measure, and Canonical Noise Helpers -/

section ErrataHelpers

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

private lemma integral_id_unitBall (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    ∫ w : E, w ∂uniformBallMeasure (0 : E) 1 = 0 :=
  TauCeti.Probability.integral_id_uniformBallMeasure 0 zero_le_one

private lemma integrable_id_unitBall (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    Integrable (fun w : E ↦ w) (uniformBallMeasure (0 : E) 1) :=
  (TauCeti.Probability.memLp_id_uniformBallMeasure 0 1 1).integrable le_rfl

/-- Under unit update probability `p = fun _ ↦ 1`, `canonicalISeq i k` equals `1` almost
surely for every player `i` and stage `k ≥ 1`. -/
theorem ae_canonicalISeq_eq_one {N : ℕ} {d : Fin N → ℕ} {A : ActionSets d}
    (hd : ∀ i, 0 < d i) {a₀ : ProfileSpace d} (ha₀ : a₀ ∈ piLpStrategySet A)
    (i : Fin N) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᵐ ω ∂lossyBanditMeasure d (fun _ ↦ 1), canonicalISeq i k ω = 1 := by
  have hnoise := isLossyBanditNoise_canonical (p := fun _ ↦ 1) hd (fun _ ↦ zero_lt_one)
    (fun _ ↦ le_rfl) ha₀
  have := hnoise.isProbabilityMeasure
  have hI_int : Integrable (canonicalISeq i k) (lossyBanditMeasure d (fun _ ↦ 1)) :=
    Integrable.of_bound (hnoise.measurable_I i hk).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        rcases hnoise.I_eq_zero_or_one i hk ω with h | h <;> rw [h] <;> norm_num)
  have hint : Integrable (fun ω ↦ 1 - canonicalISeq i k ω) (lossyBanditMeasure d (fun _ ↦ 1)) :=
    (integrable_const 1).sub hI_int
  have hnn : 0 ≤ᵐ[lossyBanditMeasure d (fun _ ↦ 1)] fun ω ↦ 1 - canonicalISeq i k ω :=
    .of_forall fun ω ↦ by
      dsimp only
      rcases hnoise.I_eq_zero_or_one i hk ω with h | h <;> rw [h] <;> norm_num
  have hzero : ∫ ω, (1 - canonicalISeq i k ω) ∂lossyBanditMeasure d (fun _ ↦ 1) = 0 := by
    rw [integral_sub (integrable_const 1) hI_int, integral_const, probReal_univ, one_smul,
      hnoise.integral_I i hk, sub_self]
  exact ((integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero).mono fun ω hω ↦
    (sub_eq_zero.mp hω).symm

/-- For any 1-dimensional player `i`, coordinate `0` of `canonicalLamSeq i k` has zero mean under
`lossyBanditMeasure d p`. -/
theorem integral_canonicalLam_zero_coord {N : ℕ} {d : Fin N → ℕ} {A : ActionSets d}
    (hd : ∀ i, 0 < d i) (p : Fin N → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    {a₀ : ProfileSpace d} (ha₀ : a₀ ∈ piLpStrategySet A) (i : Fin N) (k : ℕ) (hk : 1 ≤ k)
    (hi : d i = 1) :
    ∫ ω, (canonicalLamSeq i k ω : ActionSpace d i) ⟨0, hi ▸ Nat.zero_lt_one⟩
      ∂lossyBanditMeasure d p = 0 := by
  have hnoise := isLossyBanditNoise_canonical hd hp0 hp1 ha₀
  have hmap := (hnoise.hasLaw_lam i hk).map_eq
  have hint_vec : ∫ ω, (canonicalLamSeq i k ω : ActionSpace d i) ∂lossyBanditMeasure d p = 0 := by
    calc ∫ ω, (canonicalLamSeq i k ω : ActionSpace d i) ∂lossyBanditMeasure d p
        = ∫ u : UnitSphere d i, (u : ActionSpace d i)
            ∂(Measure.map (canonicalLamSeq i k) (lossyBanditMeasure d p)) :=
          (integral_map (hnoise.measurable_lam i hk).aemeasurable
            continuous_subtype_val.aestronglyMeasurable).symm
      _ = ∫ u : UnitSphere d i, (u : ActionSpace d i) ∂uniformSphereMeasure (ActionSpace d i) := by
          rw [hmap]
      _ = 0 := integral_coe_uniformSphereMeasure
  let f : ActionSpace d i →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hi ▸ Nat.zero_lt_one⟩
  have hint_full : Integrable (fun ω ↦ (canonicalLamSeq i k ω : ActionSpace d i))
      (lossyBanditMeasure d p) := by
    have := hnoise.isProbabilityMeasure
    exact Integrable.of_bound (continuous_subtype_val.measurable.comp
      (hnoise.measurable_lam i hk)).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      rw [norm_eq_of_mem_sphere])
  have hcomm := congrArg f hint_vec
  rw [← f.integral_comp_comm hint_full, map_zero] at hcomm
  exact hcomm

end ErrataHelpers

/-! ### 2. Erratum 1: Lemma 5 Literal `√N` Bias Bound Refutation -/

/-- **Refutation of the literal `√N` bias bound (`\label{spsa}`, `\eqref{bik}`,
`0514_auto_bandit.tex:1115`)**: on a 1-player, 1D concave Lipschitz game (`A_0 = [-2, 2]`,
`c_0 = 0`, `r_0 = 1`, `u_0(x) = -x^2 / 2`, `L_0 = 1`) starting at `a_1 = 2` with `δ_1 = 1 / 2`,
all standing hypotheses hold while `‖ζ_{0,1}‖ = 1 > 1 / 2 = L_0 √1 δ_1` almost surely (repaired
by `norm_spsaBias_le` using `pivotLipFactor`). -/
theorem spsaBias_literal_sqrtN_counterexample :
    let A : ActionSets (fun _ : Fin 1 ↦ 1) := fun _ ↦ Metric.closedBall 0 2
    let c : ∀ i, ActionSpace (fun _ : Fin 1 ↦ 1) i := fun _ ↦ 0
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let L : Fin 1 → ℝ := fun _ ↦ 1
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let u : UtilityFn (fun _ : Fin 1 ↦ 1) := fun _ x ↦ -(1 / 2 : ℝ) * ‖x 0‖ ^ 2
    let aInit : ProfileSpace (fun _ : Fin 1 ↦ 1) :=
      WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ 2))
    let a₁ : LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1) → ProfileSpace (fun _ : Fin 1 ↦ 1) :=
      fun _ ↦ aInit
    let γ_seq : Fin 1 → ℕ → LossyBanditSampleSpace (fun _ : Fin 1 ↦ 1) → ℝ := fun _ _ _ ↦ 1
    let δ_seq : ℕ → ℝ := fun _ ↦ 1 / 2
    let ℙ := lossyBanditMeasure (fun _ : Fin 1 ↦ 1) p
    IsConcaveLipschitzGame A c r L u ∧
      IsLossyBanditNoise ℙ A p a₁ canonicalLamSeq canonicalISeq ∧
      IsChannelAdaptedStep a₁ canonicalLamSeq canonicalISeq ℙ γ_seq ∧
      (0 < δ_seq 1 ∧ ∀ j, δ_seq 1 < r j) ∧
      ¬ (∀ᵐ ω ∂ℙ, ‖spsaBias A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq ℙ 0 1 ω‖ ≤
        L 0 * Real.sqrt (1 : ℝ) * δ_seq 1) := by
  intro A c r L p u aInit a₁ γ_seq δ_seq ℙ
  have haInit_mem : aInit ∈ piLpStrategySet A := by
    rw [mem_piLpStrategySet_iff]; intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖aInit 0‖ = 2 := by
      rw [e1_norm_eq]; norm_num [aInit]
    exact hnorm.le
  have hu_upd (x : ∀ j, ActionSpace (fun _ : Fin 1 ↦ 1) j)
      (y : ActionSpace (fun _ : Fin 1 ↦ 1) 0) :
      u 0 (Function.update x 0 y) =
        0 + ⟪(0 : ActionSpace (fun _ : Fin 1 ↦ 1) 0), y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    simp [u]
  have hg0 (a : ProfileSpace (fun _ : Fin 1 ↦ 1)) : partialGrad u 0 a = -a 0 := by
    rw [partialGrad_apply]
    have hfun : (fun y ↦ u 0 (Function.update (WithLp.ofLp a) 0 y)) =
        fun y ↦ 0 + ⟪(0 : ActionSpace (fun _ : Fin 1 ↦ 1) 0), y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2 :=
      funext (hu_upd (WithLp.ofLp a))
    rw [hfun, (hasGradientAt_const_add_inner_sub_mul_norm_sq 0 (1 / 2 : ℝ) 0 (a 0)).gradient]
    simp
  have hgame : IsConcaveLipschitzGame A c r L u := by
    refine ⟨fun _ ↦ Nat.one_pos, fun _ ↦ zero_lt_one, fun _ ↦
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)),
      fun _ ↦ isCompact_closedBall 0 2, fun _ ↦ convex_closedBall 0 2, fun i ↦ ?_,
      fun i x _ ↦ ?_, fun i x _ ↦ ?_, fun _ ↦ zero_le_one, fun i a a' _ _ ↦ ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      exact ((continuous_apply (0 : Fin 1)).norm.pow 2 |>.const_mul (-(1 / 2 : ℝ))).continuousOn
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [show (fun y ↦ u 0 (Function.update x 0 y)) =
        fun y ↦ 0 + ⟪(0 : ActionSpace (fun _ : Fin 1 ↦ 1) 0), y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2 from
        funext (hu_upd x)]
      exact concaveOn_const_add_inner_sub_mul_norm_sq (convex_closedBall 0 2) 0 _ (by norm_num)
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [show (fun y ↦ u 0 (Function.update x 0 y)) =
        fun y ↦ 0 + ⟪(0 : ActionSpace (fun _ : Fin 1 ↦ 1) 0), y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2 from
        funext (hu_upd x)]
      exact (hasGradientAt_const_add_inner_sub_mul_norm_sq 0 (1 / 2 : ℝ) 0 _).differentiableAt
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [hg0, hg0, neg_sub_neg, norm_sub_rev]
      dsimp only [L]; rw [one_mul]
      exact PiLp.norm_apply_le (a - a') 0
  have hnoise := isLossyBanditNoise_canonical (d := fun _ : Fin 1 ↦ 1) (p := p)
    (fun _ ↦ Nat.one_pos) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) haInit_mem
  have := hnoise.isProbabilityMeasure
  have := hgame.isProbabilityMeasure_uniformSphere
  have hadapt : IsChannelAdaptedStep a₁ canonicalLamSeq canonicalISeq ℙ γ_seq :=
    isChannelAdaptedStep_of_deterministic a₁ canonicalLamSeq canonicalISeq ℙ (fun _ _ ↦ 1)
  have hδ0 : ∀ s, 1 ≤ s → s ≤ 1 → 0 < δ_seq s := fun _ _ _ ↦ by norm_num [δ_seq]
  have hδr : ∀ s, 1 ≤ s → s ≤ 1 → ∀ j, δ_seq s < r j := fun _ _ _ _ ↦ by norm_num [δ_seq, r]
  refine ⟨hgame, hnoise, hadapt, ⟨by norm_num [δ_seq], fun _ ↦ by norm_num [δ_seq, r]⟩,
    fun hbd ↦ ?_⟩
  have hce := condExp_spsaGradEst_ae_eq_integral hgame hnoise hadapt le_rfl hδ0 hδr 0
  obtain ⟨ω, hle, hce_ω⟩ := (hbd.and hce).exists
  rw [spsaBias_apply, hce_ω] at hle
  simp only [ogdLbTrajectory_one, a₁] at hle
  have hint_stokes := integral_spsaGradEst_eq_integral_partialGrad hgame haInit_mem
    (by norm_num [δ_seq] : 0 < δ_seq 1) (fun _ ↦ by norm_num [δ_seq, r] : ∀ j, δ_seq 1 < r j) 0
  have hint_eval :
      ∫ w : ActionSpace (fun _ : Fin 1 ↦ 1) 0,
        ∫ lam : (∀ j, UnitSphere (fun _ : Fin 1 ↦ 1) j),
          partialGrad u 0 (WithLp.toLp 2 (Function.update (fun j ↦ shrunkAction c r (δ_seq 1)
            aInit j + δ_seq 1 • (lam j : ActionSpace (fun _ : Fin 1 ↦ 1) j)) 0
            (shrunkAction c r (δ_seq 1) aInit 0 + δ_seq 1 • w)))
          ∂(Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace (fun _ : Fin 1 ↦ 1) j))
        ∂(uniformBallMeasure (0 : ActionSpace (fun _ : Fin 1 ↦ 1) 0) 1) =
      -shrunkAction c r (δ_seq 1) aInit 0 := by
    have := TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure
      (E := ActionSpace (fun _ : Fin 1 ↦ 1) 0) (c := 0) (r := 1) zero_le_one
    have : ∀ (w : ActionSpace (fun _ : Fin 1 ↦ 1) 0)
        (lam : ∀ j, UnitSphere (fun _ : Fin 1 ↦ 1) j),
        partialGrad u 0 (WithLp.toLp 2 (Function.update (fun j ↦ shrunkAction c r (δ_seq 1)
          aInit j + δ_seq 1 • (lam j : ActionSpace (fun _ : Fin 1 ↦ 1) j)) 0
          (shrunkAction c r (δ_seq 1) aInit 0 + δ_seq 1 • w))) =
          -(shrunkAction c r (δ_seq 1) aInit 0 + δ_seq 1 • w) := fun w lam ↦ by
      rw [hg0]; simp
    simp_rw [this, integral_const, probReal_univ, one_smul]
    have hsm_w : Integrable (fun w : ActionSpace (fun _ : Fin 1 ↦ 1) 0 ↦ δ_seq 1 • w)
        (uniformBallMeasure (0 : ActionSpace (fun _ : Fin 1 ↦ 1) 0) 1) :=
      (integrable_id_unitBall _).smul (δ_seq 1)
    rw [integral_neg, integral_add (integrable_const _) hsm_w,
      integral_const, probReal_univ, one_smul, integral_smul, integral_id_unitBall,
      smul_zero, add_zero]
  rw [hint_stokes, hint_eval, hg0] at hle
  have hdiff : -shrunkAction c r (δ_seq 1) aInit 0 - (-aInit 0) = (1 / 2 : ℝ) • aInit 0 := by
    ext j; obtain rfl : j = 0 := Subsingleton.elim j 0
    norm_num [shrunkAction_apply, c, r, δ_seq, aInit]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)] at hle
  have haNorm : ‖aInit 0‖ = 2 := by rw [e1_norm_eq]; norm_num [aInit]
  rw [haNorm] at hle
  norm_num [L, δ_seq] at hle

/-! ### 3. Erratum 2: Lemma 6 Literal `√N` Drift Inequality Refutation -/

/-- **Refutation of the literal `√N` drift inequality (`\label{lemma-convergence}`,
`0514_auto_bandit.tex:1144-1160`)**: on a 2-player, 1D strongly (hence strictly) monotone
concave game (`A_0 = [-2, 2]`, `A_1 = [-1000, 1000]`, `c = (0, 0)`, `r = (1, 1)`,
`u_0(x) = -x_0^2 + x_0 x_1 / 10`, `u_1(x) = -x_1^2 / 100`) starting at `a_1 = (-1, 1000)` with
comparator `a' = (1, 1000)`, `δ_1 = 1 / 2`, `γ_1 = 10^(-8)`, `p = (1, 1)`, `w = 1`, all standing
and local hypotheses hold (`|γ̃_{i,1}| = 0`), while no valid constant `C` satisfies the literal
`√2` conditional drift inequality almost surely. -/
theorem lemma6_literal_sqrtN_counterexample :
    let A : ActionSets (fun _ : Fin 2 ↦ 1) :=
      fun i ↦ if i = 0 then Metric.closedBall 0 2 else Metric.closedBall 0 1000
    let c : ∀ i, ActionSpace (fun _ : Fin 2 ↦ 1) i := fun _ ↦ 0
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let L : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 1 / 50
    let p : Fin 2 → ℝ := fun _ ↦ 1
    let u : UtilityFn (fun _ : Fin 2 ↦ 1) := fun i x ↦
      if i = 0 then -(x 0 0) ^ 2 + (1 / 10 : ℝ) * (x 0 0 * x 1 0) else -(1 / 100 : ℝ) * (x 1 0) ^ 2
    let aInit : ProfileSpace (fun _ : Fin 2 ↦ 1) :=
      WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun _ ↦ if i = 0 then (-1 : ℝ) else 1000))
    let aPrime : ProfileSpace (fun _ : Fin 2 ↦ 1) :=
      WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun _ ↦ if i = 0 then (1 : ℝ) else 1000))
    let a₁ : LossyBanditSampleSpace (fun _ : Fin 2 ↦ 1) → ProfileSpace (fun _ : Fin 2 ↦ 1) :=
      fun _ ↦ aInit
    let γ_base : ℕ → ℝ := fun _ ↦ (1 : ℝ) / 10 ^ 8
    let γ_seq : Fin 2 → ℕ → LossyBanditSampleSpace (fun _ : Fin 2 ↦ 1) → ℝ := fun _ k _ ↦ γ_base k
    let δ_seq : ℕ → ℝ := fun _ ↦ 1 / 2
    let ℙ := lossyBanditMeasure (fun _ : Fin 2 ↦ 1) p
    let w : ℝ := 1
    IsConcaveLipschitzGame A c r L u ∧
      IsStrictlyMonotoneGame A u ∧
      IsLossyBanditNoise ℙ A p a₁ canonicalLamSeq canonicalISeq ∧
      IsChannelAdaptedStep a₁ canonicalLamSeq canonicalISeq ℙ γ_seq ∧
      aPrime ∈ piLpStrategySet A ∧
      0 < δ_seq 1 ∧ (∀ j, δ_seq 1 < r j) ∧
      ¬ (∃ C : Fin 2 → ℝ,
        (∀ i, ∀ a ∈ piLpStrategySet A, |⟪partialGrad u i a, a i - aPrime i⟫_ℝ| ≤ C i) ∧
        ℙ[fun ω ↦ weightedSqDist p w
            (ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 2 ω) aPrime |
          ogdLbFiltration a₁ canonicalLamSeq canonicalISeq 1] ≤ᵐ[ℙ] fun ω ↦
          weightedSqDist p w
            (ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 1 ω) aPrime +
          γ_base 1 * ⟪pseudoGrad u aPrime,
            ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 1 ω - aPrime⟫_ℝ +
          ∑ i : Fin 2, actionDiam A i * L i * Real.sqrt (2 : ℝ) * γ_base 1 * δ_seq 1 +
          ∑ i : Fin 2, (C i + actionDiam A i * L i * Real.sqrt (2 : ℝ) * δ_seq 1) *
            (p i) ^ (w - 1) * ℙ[fun ω' ↦ |γ_seq i 1 ω' - γ_base 1 * (p i) ^ (-w)| |
              ogdLbFiltration a₁ canonicalLamSeq canonicalISeq 1] ω +
          ∑ i : Fin 2, ((p i) ^ (w - 1) * (utilityBound A u i) ^ 2 / (2 * (δ_seq 1) ^ 2)) *
            ℙ[fun ω' ↦ (γ_seq i 1 ω') ^ 2 |
              ogdLbFiltration a₁ canonicalLamSeq canonicalISeq 1] ω) := by
  intro A c r L p u aInit aPrime a₁ γ_base γ_seq δ_seq ℙ w
  have haInit_mem : aInit ∈ piLpStrategySet A := by
    rw [mem_piLpStrategySet_iff]; intro i; rcases fin2_cases i with rfl | rfl
    · rw [show A 0 = Metric.closedBall 0 2 from rfl, Metric.mem_closedBall, dist_zero_right,
        e1_norm_eq]
      norm_num [aInit]
    · rw [show A 1 = Metric.closedBall 0 1000 from rfl, Metric.mem_closedBall, dist_zero_right,
        e1_norm_eq]
      norm_num [aInit]
  have haPrime_mem : aPrime ∈ piLpStrategySet A := by
    rw [mem_piLpStrategySet_iff]; intro i; rcases fin2_cases i with rfl | rfl
    · rw [show A 0 = Metric.closedBall 0 2 from rfl, Metric.mem_closedBall, dist_zero_right,
        e1_norm_eq]
      norm_num [aPrime]
    · rw [show A 1 = Metric.closedBall 0 1000 from rfl, Metric.mem_closedBall, dist_zero_right,
        e1_norm_eq]
      norm_num [aPrime]
  have hu0_upd (x : ∀ j, ActionSpace (fun _ : Fin 2 ↦ 1) j)
      (y : ActionSpace (fun _ : Fin 2 ↦ 1) 0) :
      u 0 (Function.update x 0 y) =
        0 + ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 10 : ℝ) * x 1 0), y⟫_ℝ - (1 : ℝ) * ‖y‖ ^ 2 := by
    simp only [u, ↓reduceIte, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, e1_inner_eq, e1_norm_eq,
      sq_abs, one_mul]
    change -(y 0) ^ 2 + (1 / 10 : ℝ) * (y 0 * x 1 0) = (1 / 10 : ℝ) * x 1 0 * y 0 - (y 0) ^ 2
    ring
  have hu1_upd (x : ∀ j, ActionSpace (fun _ : Fin 2 ↦ 1) j)
      (y : ActionSpace (fun _ : Fin 2 ↦ 1) 1) :
      u 1 (Function.update x 1 y) =
        0 + ⟪(0 : ActionSpace (fun _ : Fin 2 ↦ 1) 1), y⟫_ℝ - (1 / 100 : ℝ) * ‖y‖ ^ 2 := by
    simp only [u, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Function.update_self, zero_add,
      inner_zero_left, e1_norm_eq, sq_abs]
    ring
  have hg0 (a : ProfileSpace (fun _ : Fin 2 ↦ 1)) :
      partialGrad u 0 a = WithLp.toLp 2 (fun _ ↦ -2 * a 0 0 + (1 / 10 : ℝ) * a 1 0) := by
    rw [partialGrad_apply]
    have hfun : (fun y ↦ u 0 (Function.update (WithLp.ofLp a) 0 y)) =
        fun y ↦ 0 + ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 10 : ℝ) * a 1 0), y⟫_ℝ -
          (1 : ℝ) * ‖y‖ ^ 2 :=
      funext (hu0_upd (WithLp.ofLp a))
    rw [hfun, (hasGradientAt_const_add_inner_sub_mul_norm_sq 0 (1 : ℝ) _ (a 0)).gradient]
    apply e1_ext; simp [smul_eq_mul]; ring
  have hg1 (a : ProfileSpace (fun _ : Fin 2 ↦ 1)) :
      partialGrad u 1 a = WithLp.toLp 2 (fun _ ↦ -(1 / 50 : ℝ) * a 1 0) := by
    rw [partialGrad_apply]
    have hfun : (fun y ↦ u 1 (Function.update (WithLp.ofLp a) 1 y)) =
        fun y ↦ 0 + ⟪(0 : ActionSpace (fun _ : Fin 2 ↦ 1) 1), y⟫_ℝ - (1 / 100 : ℝ) * ‖y‖ ^ 2 :=
      funext (hu1_upd (WithLp.ofLp a))
    rw [hfun, (hasGradientAt_const_add_inner_sub_mul_norm_sq 0 (1 / 100 : ℝ) 0 (a 1)).gradient]
    apply e1_ext; norm_num
  have hgame : IsConcaveLipschitzGame A c r L u := by
    refine ⟨fun _ ↦ Nat.one_pos, fun _ ↦ zero_lt_one, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
      fun i ↦ ?_, fun i x _ ↦ ?_, fun i x _ ↦ ?_, fun i ↦ ?_, fun i a a' _ _ ↦ ?_⟩
    · rcases fin2_cases i with rfl | rfl <;>
        exact Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by norm_num))
    · rcases fin2_cases i with rfl | rfl <;> exact isCompact_closedBall 0 _
    · rcases fin2_cases i with rfl | rfl <;> exact convex_closedBall 0 _
    · rcases fin2_cases i with rfl | rfl
      · refine Continuous.continuousOn ?_
        have hm0 : Continuous (fun x : ∀ j, ActionSpace (fun _ : Fin 2 ↦ 1) j ↦ x 0 0) :=
          (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_apply 0)
        have hm1 : Continuous (fun x : ∀ j, ActionSpace (fun _ : Fin 2 ↦ 1) j ↦ x 1 0) :=
          (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_apply 1)
        dsimp only [u]; simp only [↓reduceIte]
        exact (continuous_neg.comp (hm0.pow 2)).add (continuous_const.mul (hm0.mul hm1))
      · refine Continuous.continuousOn ?_
        have hm1 : Continuous (fun x : ∀ j, ActionSpace (fun _ : Fin 2 ↦ 1) j ↦ x 1 0) :=
          (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_apply 1)
        dsimp only [u]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        exact continuous_const.mul (hm1.pow 2)
    · have hconv : Convex ℝ (A i) := by
        rcases fin2_cases i with rfl | rfl <;> exact convex_closedBall 0 _
      rcases fin2_cases i with rfl | rfl
      · rw [show (fun y ↦ u 0 (Function.update x 0 y)) = fun y ↦ 0 +
          ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 10 : ℝ) * x 1 0), y⟫_ℝ - (1 : ℝ) * ‖y‖ ^ 2 from
          funext (hu0_upd x)]
        exact concaveOn_const_add_inner_sub_mul_norm_sq hconv 0 _ zero_le_one
      · rw [show (fun y ↦ u 1 (Function.update x 1 y)) = fun y ↦ 0 +
          ⟪(0 : ActionSpace (fun _ : Fin 2 ↦ 1) 1), y⟫_ℝ - (1 / 100 : ℝ) * ‖y‖ ^ 2 from
          funext (hu1_upd x)]
        exact concaveOn_const_add_inner_sub_mul_norm_sq hconv 0 _ (by norm_num)
    · rcases fin2_cases i with rfl | rfl
      · rw [show (fun y ↦ u 0 (Function.update x 0 y)) = fun y ↦ 0 +
          ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 10 : ℝ) * x 1 0), y⟫_ℝ - (1 : ℝ) * ‖y‖ ^ 2 from
          funext (hu0_upd x)]
        exact (hasGradientAt_const_add_inner_sub_mul_norm_sq 0 (1 : ℝ) _ _).differentiableAt
      · rw [show (fun y ↦ u 1 (Function.update x 1 y)) = fun y ↦ 0 +
          ⟪(0 : ActionSpace (fun _ : Fin 2 ↦ 1) 1), y⟫_ℝ - (1 / 100 : ℝ) * ‖y‖ ^ 2 from
          funext (hu1_upd x)]
        exact (hasGradientAt_const_add_inner_sub_mul_norm_sq 0 (1 / 100 : ℝ) 0 _).differentiableAt
    · rcases fin2_cases i with rfl | rfl <;> norm_num [L]
    · rcases fin2_cases i with rfl | rfl
      · rw [hg0, hg0]; dsimp only [L, ↓reduceIte]
        have h0 : |a 0 0 - a' 0 0| ≤ ‖a - a'‖ := by
          calc |a 0 0 - a' 0 0| = |(a 0 - a' 0) 0| := rfl
            _ = ‖a 0 - a' 0‖ := (e1_norm_eq _).symm
            _ ≤ ‖a - a'‖ := PiLp.norm_apply_le (a - a') 0
        have h1 : |a 1 0 - a' 1 0| ≤ ‖a - a'‖ := by
          calc |a 1 0 - a' 1 0| = |(a 1 - a' 1) 0| := rfl
            _ = ‖a 1 - a' 1‖ := (e1_norm_eq _).symm
            _ ≤ ‖a - a'‖ := PiLp.norm_apply_le (a - a') 1
        rw [show (WithLp.toLp 2 (fun _ : Fin 1 ↦ -2 * a 0 0 + (1 / 10 : ℝ) * a 1 0) -
          WithLp.toLp 2 (fun _ : Fin 1 ↦ -2 * a' 0 0 + (1 / 10 : ℝ) * a' 1 0)) =
          WithLp.toLp 2 (fun _ : Fin 1 ↦ -2 * (a 0 0 - a' 0 0) + (1 / 10 : ℝ) * (a 1 0 - a' 1 0))
          from e1_ext (by simp; ring), e1_norm_eq]
        change |-2 * (a 0 0 - a' 0 0) + (1 / 10 : ℝ) * (a 1 0 - a' 1 0)| ≤ 3 * ‖a - a'‖
        calc |-2 * (a 0 0 - a' 0 0) + (1 / 10 : ℝ) * (a 1 0 - a' 1 0)|
            ≤ |-2 * (a 0 0 - a' 0 0)| + |(1 / 10 : ℝ) * (a 1 0 - a' 1 0)| := abs_add_le _ _
          _ = 2 * |a 0 0 - a' 0 0| + (1 / 10 : ℝ) * |a 1 0 - a' 1 0| := by
              rw [abs_mul, abs_mul]; norm_num
          _ ≤ 3 * ‖a - a'‖ := by linarith [norm_nonneg (a - a')]
      · rw [hg1, hg1]; dsimp only [L]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        have h1 : |a 1 0 - a' 1 0| ≤ ‖a - a'‖ := by
          calc |a 1 0 - a' 1 0| = |(a 1 - a' 1) 0| := rfl
            _ = ‖a 1 - a' 1‖ := (e1_norm_eq _).symm
            _ ≤ ‖a - a'‖ := PiLp.norm_apply_le (a - a') 1
        rw [show (WithLp.toLp 2 (fun _ : Fin 1 ↦ -(1 / 50 : ℝ) * a 1 0) -
          WithLp.toLp 2 (fun _ : Fin 1 ↦ -(1 / 50 : ℝ) * a' 1 0)) =
          WithLp.toLp 2 (fun _ : Fin 1 ↦ -(1 / 50 : ℝ) * (a 1 0 - a' 1 0))
          from e1_ext (by simp; ring), e1_norm_eq]
        change |-(1 / 50 : ℝ) * (a 1 0 - a' 1 0)| ≤ (1 / 50 : ℝ) * ‖a - a'‖
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hmono : IsStrictlyMonotoneGame A u := by
    rw [isStrictlyMonotoneGame_iff_inner_lt_zero]
    intro a _ a' _ hne
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, pseudoGrad_apply, hg0, hg1, e1_inner_eq]
    set dx0 := a 0 0 - a' 0 0; set dx1 := a 1 0 - a' 1 0
    have hneq : dx0 ≠ 0 ∨ dx1 ≠ 0 := by
      by_contra h0; push Not at h0
      refine hne (by ext i j; obtain rfl : j = 0 := Subsingleton.elim j 0
                     rcases fin2_cases i with rfl | rfl <;> exact sub_eq_zero.mp (by tauto))
    have hsum_id : (-2 * a 0 0 + (1 / 10 : ℝ) * a 1 0 - (-2 * a' 0 0 + (1 / 10 : ℝ) * a' 1 0)) *
        dx0 + (-(1 / 50 : ℝ) * a 1 0 - -(1 / 50 : ℝ) * a' 1 0) * dx1 =
        -((3 / 2 : ℝ) * dx0 ^ 2 + (1 / 2 : ℝ) * (dx0 - (1 / 10 : ℝ) * dx1) ^ 2 +
          (3 / 200 : ℝ) * dx1 ^ 2) := by dsimp [dx0, dx1]; ring
    change (-2 * a 0 0 + (1 / 10 : ℝ) * a 1 0 - (-2 * a' 0 0 + (1 / 10 : ℝ) * a' 1 0)) * dx0 +
      (-(1 / 50 : ℝ) * a 1 0 - -(1 / 50 : ℝ) * a' 1 0) * dx1 < 0
    rw [hsum_id, neg_lt_zero]
    rcases hneq with h0 | h1
    · positivity
    · have : 0 < (3 / 200 : ℝ) * dx1 ^ 2 := by positivity
      linarith [sq_nonneg dx0, sq_nonneg (dx0 - (1 / 10 : ℝ) * dx1)]
  have hnoise := isLossyBanditNoise_canonical (d := fun _ : Fin 2 ↦ 1) (p := p)
    (fun _ ↦ Nat.one_pos) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) haInit_mem
  have := hnoise.isProbabilityMeasure
  have hadapt : IsChannelAdaptedStep a₁ canonicalLamSeq canonicalISeq ℙ γ_seq :=
    isChannelAdaptedStep_of_deterministic a₁ canonicalLamSeq canonicalISeq ℙ (fun _ k ↦ γ_base k)
  refine ⟨hgame, hmono, hnoise, hadapt, haPrime_mem, by norm_num [δ_seq],
    fun _ ↦ by norm_num [δ_seq, r], ?_⟩
  rintro ⟨C, _, hle_ae⟩
  have hae_I0 := ae_canonicalISeq_eq_one (A := A) (fun _ ↦ Nat.one_pos) haInit_mem 0 1 le_rfl
  have hB0 : actionDiam A 0 ≤ 4 := by
    rw [actionDiam_apply]; exact (Metric.diam_closedBall (by norm_num)).trans_eq (by norm_num)
  have hB1 : actionDiam A 1 ≤ 2000 := by
    rw [actionDiam_apply]; exact (Metric.diam_closedBall (by norm_num)).trans_eq (by norm_num)
  have hG0 : utilityBound A u 0 ≤ 204 := by
    rw [utilityBound_apply, Nat.cast_one, one_mul]
    refine csSup_le ⟨|u 0 aInit.ofLp|, aInit.ofLp,
      fun j _ ↦ (mem_piLpStrategySet_iff.mp haInit_mem) j, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : |x 0 0| ≤ 2 := by
      have := hx 0 trivial; simpa [A, Metric.mem_closedBall, dist_zero_right, e1_norm_eq] using this
    have hx1 : |x 1 0| ≤ 1000 := by
      have := hx 1 trivial; simpa [A, Metric.mem_closedBall, dist_zero_right, e1_norm_eq] using this
    simp only [u, ↓reduceIte]
    have hmul : |(1 / 10 : ℝ) * (x 0 0 * x 1 0)| ≤ 200 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      nlinarith [abs_nonneg (x 0 0), abs_nonneg (x 1 0)]
    have hsq : |-(x 0 0) ^ 2| ≤ 4 := by
      rw [abs_neg, abs_pow]; nlinarith [abs_nonneg (x 0 0)]
    exact (abs_add_le _ _).trans (by linarith)
  have hG1 : utilityBound A u 1 ≤ 10000 := by
    rw [utilityBound_apply, Nat.cast_one, one_mul]
    refine csSup_le ⟨|u 1 aInit.ofLp|, aInit.ofLp,
      fun j _ ↦ (mem_piLpStrategySet_iff.mp haInit_mem) j, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : |x 1 0| ≤ 1000 := by
      have := hx 1 trivial; simpa [A, Metric.mem_closedBall, dist_zero_right, e1_norm_eq] using this
    simp only [u, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, abs_mul, abs_neg, abs_pow,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    nlinarith [abs_nonneg (x 1 0)]
  have hδ0 : ∀ s, 1 ≤ s → s ≤ 1 → 0 < δ_seq s := fun _ _ _ ↦ by norm_num [δ_seq]
  have hδr : ∀ s, 1 ≤ s → s ≤ 1 → ∀ j, δ_seq s < r j := fun _ _ _ _ ↦ by norm_num [δ_seq, r]
  have hg_int_val : ∫ ω, spsaGradEst c r u (δ_seq 1) aInit (canonicalLamSeq · 1 ω) 0 ∂ℙ =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ 51) := by
    rw [← integral_condExp ((ogdLbFiltration a₁ canonicalLamSeq canonicalISeq).le 1)]
    have hce := condExp_spsaGradEst_ae_eq_integral hgame hnoise hadapt le_rfl hδ0 hδr 0
    simp only [ogdLbTrajectory_one] at hce
    rw [integral_congr_ae hce, integral_const, probReal_univ, one_smul,
      integral_spsaGradEst_eq_integral_partialGrad hgame haInit_mem (by norm_num [δ_seq])
        (fun _ ↦ by norm_num [δ_seq, r]) 0]
    have hpg : ∀ (w : ActionSpace (fun _ : Fin 2 ↦ 1) 0)
        (lam : ∀ j, UnitSphere (fun _ : Fin 2 ↦ 1) j),
        partialGrad u 0 (WithLp.toLp 2 (Function.update (fun j ↦ shrunkAction c r (δ_seq 1)
          aInit j + δ_seq 1 • (lam j : ActionSpace (fun _ : Fin 2 ↦ 1) j)) 0
          (shrunkAction c r (δ_seq 1) aInit 0 + δ_seq 1 • w))) =
          WithLp.toLp 2 (fun _ : Fin 1 ↦ 51) + (-1 : ℝ) • w +
            (1 / 20 : ℝ) • (lam 1 : ActionSpace (fun _ : Fin 2 ↦ 1) 1) := fun w lam ↦ by
      rw [hg0]; apply e1_ext; simp [δ_seq, aInit, r, c]; ring
    simp_rw [hpg]
    have hlam_int (w : ActionSpace (fun _ : Fin 2 ↦ 1) 0) :
        ∫ lam : (∀ j, UnitSphere (fun _ : Fin 2 ↦ 1) j),
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ (51 : ℝ)) + (-1 : ℝ) • w +
            (1 / 20 : ℝ) • (lam 1 : ActionSpace (fun _ : Fin 2 ↦ 1) 1))
          ∂(Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace (fun _ : Fin 2 ↦ 1) j)) =
          WithLp.toLp 2 (fun _ : Fin 1 ↦ 51) + (-1 : ℝ) • w := by
      have := hgame.isProbabilityMeasure_uniformSphere
      have hint1 : Integrable (fun lam : ∀ j, UnitSphere (fun _ : Fin 2 ↦ 1) j ↦
          (lam 1 : ActionSpace (fun _ : Fin 2 ↦ 1) 1))
          (Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace (fun _ : Fin 2 ↦ 1) j)) :=
        Integrable.of_bound ((continuous_subtype_val.comp (continuous_apply 1)).measurable
          |>.aestronglyMeasurable) 1 (.of_forall fun lam ↦ by rw [norm_eq_of_mem_sphere])
      have hint2 : Integrable (fun lam : ∀ j, UnitSphere (fun _ : Fin 2 ↦ 1) j ↦
          (1 / 20 : ℝ) • (lam 1 : ActionSpace (fun _ : Fin 2 ↦ 1) 1))
          (Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace (fun _ : Fin 2 ↦ 1) j)) :=
        hint1.smul (1 / 20 : ℝ)
      rw [integral_add (integrable_const _) hint2, integral_const,
        probReal_univ, one_smul, integral_smul]
      have hmp := measurePreserving_eval
        (fun j ↦ uniformSphereMeasure (ActionSpace (fun _ : Fin 2 ↦ 1) j)) 1
      have hzero_lam : ∫ lam : ∀ j, UnitSphere (fun _ : Fin 2 ↦ 1) j,
          (lam 1 : ActionSpace (fun _ : Fin 2 ↦ 1) 1)
          ∂(Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace (fun _ : Fin 2 ↦ 1) j)) = 0 := by
        have him : ∫ u : UnitSphere (fun _ : Fin 2 ↦ 1) 1, (u : ActionSpace (fun _ : Fin 2 ↦ 1) 1)
            ∂(Measure.map (Function.eval 1)
              (Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace (fun _ : Fin 2 ↦ 1) j))) =
            ∫ lam : ∀ j, UnitSphere (fun _ : Fin 2 ↦ 1) j,
              (lam 1 : ActionSpace (fun _ : Fin 2 ↦ 1) 1)
              ∂(Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace (fun _ : Fin 2 ↦ 1) j)) :=
          integral_map
            (μ := Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace (fun _ : Fin 2 ↦ 1) j))
            (φ := (Function.eval 1 :
              (∀ j : Fin 2, UnitSphere (fun _ : Fin 2 ↦ 1) j) →
                UnitSphere (fun _ : Fin 2 ↦ 1) 1))
            (f := fun u : UnitSphere (fun _ : Fin 2 ↦ 1) 1 ↦
              (u : ActionSpace (fun _ : Fin 2 ↦ 1) 1))
            (continuous_apply 1).measurable.aemeasurable
            continuous_subtype_val.aestronglyMeasurable
        rw [hmp.map_eq, integral_coe_uniformSphereMeasure] at him
        exact him.symm
      rw [hzero_lam, smul_zero, add_zero]
    simp_rw [hlam_int]
    have hneg_w : Integrable (fun w : ActionSpace (fun _ : Fin 2 ↦ 1) 0 ↦ (-1 : ℝ) • w)
        (uniformBallMeasure (0 : ActionSpace (fun _ : Fin 2 ↦ 1) 0) 1) :=
      (integrable_id_unitBall _).smul (-1 : ℝ)
    have := TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure
      (E := ActionSpace (fun _ : Fin 2 ↦ 1) 0) (c := 0) (r := 1) zero_le_one
    rw [integral_add (integrable_const _) hneg_w,
      integral_const, probReal_univ, one_smul, integral_smul, integral_id_unitBall,
      smul_zero, add_zero]
  have hD2_lb : 2 - 102 * γ_base 1 ≤ ∫ ω, weightedSqDist p w
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 2 ω) aPrime ∂ℙ := by
    have hae_step : ∀ᵐ ω ∂ℙ, 2 - 2 * γ_base 1 *
        (spsaGradEst c r u (δ_seq 1) aInit (canonicalLamSeq · 1 ω) 0) 0 ≤
        weightedSqDist p w
          (ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 2 ω) aPrime := by
      filter_upwards [hae_I0] with ω hI0
      have hbd := norm_spsaGradEst_le hgame (by norm_num [δ_seq] : 0 < δ_seq 1)
        (fun _ ↦ by norm_num [δ_seq, r] : ∀ j, δ_seq 1 < r j) haInit_mem (canonicalLamSeq · 1 ω) 0
      dsimp only [δ_seq] at hbd
      have hnorm : ‖aInit 0 + γ_base 1 • spsaGradEst c r u (δ_seq 1) aInit
          (canonicalLamSeq · 1 ω) 0‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by norm_num [γ_base]),
          show ‖aInit 0‖ = 1 by rw [e1_norm_eq]; norm_num [aInit]]
        have hbd' : ‖spsaGradEst c r u (δ_seq 1) aInit (canonicalLamSeq · 1 ω) 0‖ ≤ 408 := by
          nlinarith
        dsimp only [γ_base]
        nlinarith
      have hmem0 : aInit 0 + γ_base 1 • spsaGradEst c r u (δ_seq 1) aInit
          (canonicalLamSeq · 1 ω) 0 ∈ A 0 := by
        simpa [A, Metric.mem_closedBall, dist_zero_right] using hnorm
      have hcoord0 : ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 2 ω 0 =
          aInit 0 + γ_base 1 • spsaGradEst c r u (δ_seq 1) aInit (canonicalLamSeq · 1 ω) 0 := by
        rw [ogdLbTrajectory_succ_of_pos A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq le_rfl,
          ogdLbTrajectory_one, ogdLbStep_apply, ite_eq_left_iff.mpr (by rw [hI0]; norm_num),
          projActionSet_eq_hilbertProjection (hgame.nonempty 0) (hgame.isComplete 0)
            (hgame.convex 0), hilbertProjection_eq_self (hgame.nonempty 0) (hgame.isComplete 0)
            (hgame.convex 0) hmem0]
      have hD0_ge : 2 - 2 * γ_base 1 * (spsaGradEst c r u (δ_seq 1) aInit
          (canonicalLamSeq · 1 ω) 0) 0 ≤ playerSqDist
          (ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 2 ω) aPrime 0 := by
        set g := (spsaGradEst c r u (δ_seq 1) aInit (canonicalLamSeq · 1 ω) 0) 0
        rw [playerSqDist_apply, hcoord0, e1_norm_eq, sq_abs]
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, aInit, aPrime,
          ↓reduceIte]
        change 2 - 2 * γ_base 1 * g ≤ 1 / 2 * (-1 + γ_base 1 * g - 1) ^ 2
        have hid : 1 / 2 * (-1 + γ_base 1 * g - 1) ^ 2 =
            (2 - 2 * γ_base 1 * g) + 1 / 2 * (γ_base 1 * g) ^ 2 := by ring
        have hnn : 0 ≤ 1 / 2 * (γ_base 1 * g) ^ 2 := by positivity
        linarith
      have hW_ge : playerSqDist
          (ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 2 ω) aPrime 0 ≤
          weightedSqDist p w
            (ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 2 ω) aPrime := by
        rw [weightedSqDist_apply, Fin.sum_univ_two]
        simp only [p, w, sub_self, Real.rpow_zero, one_mul]
        linarith [playerSqDist_nonneg
          (ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 2 ω) aPrime 1]
      exact hD0_ge.trans hW_ge
    have hg_int0 : Integrable (fun ω ↦ spsaGradEst c r u (δ_seq 1) aInit
        (canonicalLamSeq · 1 ω) 0) ℙ := by
      simpa [ogdLbTrajectory_one, a₁] using
        integrable_spsaGradEst hgame hnoise hadapt le_rfl hδ0 hδr 0
    have hint_g : Integrable (fun ω ↦ 2 - 2 * γ_base 1 *
        (spsaGradEst c r u (δ_seq 1) aInit (canonicalLamSeq · 1 ω) 0) 0) ℙ :=
      (integrable_const 2).sub (((EuclideanSpace.proj (0 : Fin 1) :
        ActionSpace (fun _ : Fin 2 ↦ 1) 0 →L[ℝ] ℝ).integrable_comp hg_int0).const_mul
        (2 * γ_base 1))
    have hint_D2 : Integrable (fun ω ↦ weightedSqDist p w
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 2 ω) aPrime) ℙ := by
      have hm2 : Measurable
          (ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 2) :=
        (stronglyMeasurable_ogdLbTrajectory hgame hnoise hadapt
          (fun s hs _ ↦ by norm_num [δ_seq])
          (fun s hs _ _ ↦ by norm_num [δ_seq, r])).measurable.mono
          ((ogdLbFiltration a₁ canonicalLamSeq canonicalISeq).le 2) le_rfl
      have hm_w : Measurable (fun ω ↦ weightedSqDist p w
          (ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 2 ω) aPrime) := by
        simp only [weightedSqDist_apply, playerSqDist_apply]
        exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
          (((((PiLp.continuous_apply 2 (ActionSpace (fun _ : Fin 2 ↦ 1)) i).measurable.comp
            hm2).sub measurable_const).norm.pow_const 2).const_mul (1 / 2 : ℝ))
      refine Integrable.of_bound hm_w.aestronglyMeasurable
        ((1 / 2 : ℝ) * (actionDiam A 0) ^ 2 + (1 / 2 : ℝ) * (actionDiam A 1) ^ 2)
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (weightedSqDist_nonneg (fun _ ↦ zero_le_one) w _ _),
        weightedSqDist_apply, Fin.sum_univ_two]
      simp only [w, sub_self, Real.rpow_zero, one_mul, playerSqDist_apply]
      have ha2 := ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem
        canonicalLamSeq canonicalISeq 2 ω
      have d0 := hgame.norm_sub_le_actionDiam ((mem_piLpStrategySet_iff.mp ha2) 0)
        ((mem_piLpStrategySet_iff.mp haPrime_mem) 0)
      have d1 := hgame.norm_sub_le_actionDiam ((mem_piLpStrategySet_iff.mp ha2) 1)
        ((mem_piLpStrategySet_iff.mp haPrime_mem) 1)
      gcongr
    have hmon := integral_mono_ae hint_g hint_D2 hae_step
    have hproj_int : Integrable (fun ω ↦ (spsaGradEst c r u (δ_seq 1) aInit
        (canonicalLamSeq · 1 ω) 0) 0) ℙ :=
      (EuclideanSpace.proj (0 : Fin 1) :
        ActionSpace (fun _ : Fin 2 ↦ 1) 0 →L[ℝ] ℝ).integrable_comp hg_int0
    have hg_coord : ∫ ω, (spsaGradEst c r u (δ_seq 1) aInit (canonicalLamSeq · 1 ω) 0) 0 ∂ℙ =
        51 := by
      have hc := (EuclideanSpace.proj (0 : Fin 1) :
        ActionSpace (fun _ : Fin 2 ↦ 1) 0 →L[ℝ] ℝ).integral_comp_comm hg_int0
      change ∫ ω, (spsaGradEst c r u (δ_seq 1) aInit (canonicalLamSeq · 1 ω) 0) 0 ∂ℙ =
        (∫ ω, spsaGradEst c r u (δ_seq 1) aInit (canonicalLamSeq · 1 ω) 0 ∂ℙ) 0 at hc
      rw [hc, hg_int_val]
    rw [integral_sub (integrable_const 2) (hproj_int.const_mul (2 * γ_base 1)),
      integral_const, probReal_univ, one_smul, integral_const_mul, hg_coord] at hmon
    linarith
  have hRHS_eq : ∀ᵐ ω ∂ℙ, (weightedSqDist p w
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 1 ω) aPrime +
      γ_base 1 * ⟪pseudoGrad u aPrime,
        ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 1 ω - aPrime⟫_ℝ +
      ∑ i : Fin 2, actionDiam A i * L i * Real.sqrt (2 : ℝ) * γ_base 1 * δ_seq 1 +
      ∑ i : Fin 2, (C i + actionDiam A i * L i * Real.sqrt (2 : ℝ) * δ_seq 1) *
        (p i) ^ (w - 1) * ℙ[fun ω' ↦ |γ_seq i 1 ω' - γ_base 1 * (p i) ^ (-w)| |
          ogdLbFiltration a₁ canonicalLamSeq canonicalISeq 1] ω +
      ∑ i : Fin 2, ((p i) ^ (w - 1) * (utilityBound A u i) ^ 2 / (2 * (δ_seq 1) ^ 2)) *
        ℙ[fun ω' ↦ (γ_seq i 1 ω') ^ 2 |
          ogdLbFiltration a₁ canonicalLamSeq canonicalISeq 1] ω) ≤
      2 - 196 * γ_base 1 + (4 * 3 * Real.sqrt 2 * (1 / 2) + 2000 * (1 / 50) * Real.sqrt 2 *
        (1 / 2)) * γ_base 1 + (204 ^ 2 / (2 * (1 / 2) ^ 2) + 10000 ^ 2 / (2 * (1 / 2) ^ 2)) *
        (γ_base 1) ^ 2 := by
    refine .of_forall fun ω ↦ ?_
    have hce0 (i : Fin 2) : ℙ[fun ω' ↦ |γ_seq i 1 ω' - γ_base 1 * (p i) ^ (-w)| |
        ogdLbFiltration a₁ canonicalLamSeq canonicalISeq 1] ω = 0 := by
      rw [show (fun ω' ↦ |γ_seq i 1 ω' - γ_base 1 * (p i) ^ (-w)|) =
          fun _ : LossyBanditSampleSpace (fun _ : Fin 2 ↦ 1) ↦ (0 : ℝ) from funext fun _ ↦
        by simp [γ_seq, p], condExp_const ((ogdLbFiltration a₁ canonicalLamSeq canonicalISeq).le 1)]
    have hce2 (i : Fin 2) : ℙ[fun ω' ↦ (γ_seq i 1 ω') ^ 2 |
        ogdLbFiltration a₁ canonicalLamSeq canonicalISeq 1] ω = (γ_base 1) ^ 2 := by
      rw [show (fun ω' ↦ (γ_seq i 1 ω') ^ 2) = fun _ ↦ (γ_base 1) ^ 2 from rfl,
        condExp_const ((ogdLbFiltration a₁ canonicalLamSeq canonicalISeq).le 1) _]
    have hD1 : weightedSqDist p w aInit aPrime = 2 := by
      rw [weightedSqDist_apply, Fin.sum_univ_two]
      simp only [p, w, sub_self, Real.rpow_zero, one_mul, playerSqDist_apply, aInit, aPrime,
        e1_norm_eq]
      norm_num
    have hpg : ⟪pseudoGrad u aPrime, aInit - aPrime⟫_ℝ = -196 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, pseudoGrad_apply, hg0, hg1, e1_inner_eq, aInit, aPrime,
        ↓reduceIte]
      norm_num
    simp_rw [ogdLbTrajectory_one, hce0, hce2, mul_zero, Finset.sum_const_zero, add_zero,
      Fin.sum_univ_two]
    dsimp only [a₁, p, w]
    rw [sub_self, Real.rpow_zero, one_mul, one_mul, hD1, hpg]
    have hL0 : L 0 = 3 := rfl
    have hL1 : L 1 = 1 / 50 := rfl
    have hδ : δ_seq 1 = 1 / 2 := rfl
    have hγnn : 0 ≤ γ_base 1 := by norm_num [γ_base]
    have hs1 : actionDiam A 0 * L 0 * Real.sqrt 2 * γ_base 1 * δ_seq 1 +
        actionDiam A 1 * L 1 * Real.sqrt 2 * γ_base 1 * δ_seq 1 ≤
        (4 * 3 * Real.sqrt 2 * (1 / 2) + 2000 * (1 / 50) * Real.sqrt 2 * (1 / 2)) * γ_base 1 := by
      rw [hL0, hL1, hδ]
      have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith [actionDiam_nonneg A 0, actionDiam_nonneg A 1]
    have hs2 : (utilityBound A u 0) ^ 2 / (2 * (δ_seq 1) ^ 2) * (γ_base 1) ^ 2 +
        (utilityBound A u 1) ^ 2 / (2 * (δ_seq 1) ^ 2) * (γ_base 1) ^ 2 ≤
        (204 ^ 2 / (2 * (1 / 2) ^ 2) + 10000 ^ 2 / (2 * (1 / 2) ^ 2)) * (γ_base 1) ^ 2 := by
      rw [hδ]
      have g0n := utilityBound_nonneg A u 0
      have g1n := utilityBound_nonneg A u 1
      have q0 : (utilityBound A u 0) ^ 2 ≤ 204 ^ 2 := by nlinarith
      have q1 : (utilityBound A u 1) ^ 2 ≤ 10000 ^ 2 := by nlinarith
      have hb0 : (utilityBound A u 0) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2) * (γ_base 1) ^ 2 ≤
          204 ^ 2 / (2 * (1 / 2 : ℝ) ^ 2) * (γ_base 1) ^ 2 := by gcongr
      have hb1 : (utilityBound A u 1) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2) * (γ_base 1) ^ 2 ≤
          10000 ^ 2 / (2 * (1 / 2 : ℝ) ^ 2) * (γ_base 1) ^ 2 := by gcongr
      linarith
    linarith
  have hRHS_bd : ∫ ω, ℙ[fun ω' ↦ weightedSqDist p w
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ canonicalLamSeq canonicalISeq 2 ω') aPrime |
      ogdLbFiltration a₁ canonicalLamSeq canonicalISeq 1] ω ∂ℙ ≤
      2 - 196 * γ_base 1 + (4 * 3 * Real.sqrt 2 * (1 / 2) + 2000 * (1 / 50) * Real.sqrt 2 *
        (1 / 2)) * γ_base 1 + (204 ^ 2 / (2 * (1 / 2) ^ 2) + 10000 ^ 2 / (2 * (1 / 2) ^ 2)) *
        (γ_base 1) ^ 2 := by
    refine (integral_mono_ae integrable_condExp (integrable_const _)
      (hle_ae.trans hRHS_eq)).trans_eq (by simp [probReal_univ])
  rw [integral_condExp ((ogdLbFiltration a₁ canonicalLamSeq canonicalISeq).le 1)] at hRHS_bd
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  dsimp only [γ_base] at hD2_lb hRHS_bd
  nlinarith

end Papers.arxiv_2205_06968
