module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.ScalingBiasBounds

/-!
# Pointwise Bootstrap Taylor Remainder Bound for Scaling Bias

Pointwise bootstrap Taylor remainder estimate `expectedScaleC_pointwise_bound` for
$\bar{c} - M - B_2$, under standard Lean axioms (`arXiv:2208.07996v2`, §7.2.5, §7.2.7).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

private lemma expectedScaleC_rem_split {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hF0_ne : F (sampleAvg x) ≠ 0)
    (hE2_ne :
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) ≠ 0) :
    let xbar := sampleAvg x; let F0 := F xbar
    let E1 := bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))
    let E2 := bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)
    let Δ : (Fin n → Fin n) → ℝ := fun k₀ ↦ F (bootstrapMean x k₀) - F0
    let e1 := bootstrapSingleExpect Δ; let v2 := bootstrapSingleExpect (fun k₀ ↦ (Δ k₀) ^ 2)
    let rF := fun k₀ ↦ Δ k₀ - (bsTaylorL F x k₀ + bsTaylorQ F x k₀ + bsTaylorT3 F x k₀)
    let r2 := fun k₀ ↦ bsTaylorT3 F x k₀ + rF k₀
    let rA := -(2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
      (quadForm (scalingMatrixA F xbar) (x i - xbar) -
        quadForm (scalingMatrixA F (xStar μ)) (x i - xbar) -
        thirdForm (scalingTensorB F (xStar μ)) (x i - xbar) (x i - xbar) (xbar - xStar μ))
    e1 = E1 - F0 ∧ E2 = F0 ^ 2 + 2 * F0 * e1 + v2 ∧
    expectedScaleC F x - scaleLeadM μ F x - scaleSecondCB μ F x =
      rA + (-bootstrapSingleExpect (bsTaylorT3 F x)) + (-bootstrapSingleExpect rF) +
        (-(F0)⁻¹ * bootstrapSingleExpect (fun k₀ ↦ 2 * bsTaylorL F x k₀ * bsTaylorQ F x k₀)) +
        (-(F0)⁻¹ * bootstrapSingleExpect (fun k₀ ↦ 2 * bsTaylorL F x k₀ * r2 k₀)) +
        (-(F0)⁻¹ * bootstrapSingleExpect (fun k₀ ↦ (bsTaylorQ F x k₀ + r2 k₀) ^ 2)) +
        (-(2 * e1 ^ 2 / F0 + e1 * v2 / F0 ^ 2)) + (E1 * (E2 - F0 ^ 2) ^ 2 / (F0 ^ 2 * E2)) := by
  intro xbar F0 E1 E2 Δ e1 v2 rF r2 rA
  have he1_eq : e1 = E1 - F0 := by
    dsimp [e1, E1, Δ]; rw [bootstrapSingleExpect_sub, bootstrapSingleExpect_const hn]
  have hE2_eq : E2 = F0 ^ 2 + 2 * F0 * e1 + v2 := by
    dsimp [E2, e1, v2]
    rw [show (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) = fun k₀ ↦
        (F0 ^ 2 + 2 * F0 * Δ k₀) + (Δ k₀) ^ 2 from funext fun k₀ ↦ by dsimp [Δ]; ring,
      bootstrapSingleExpect_add, bootstrapSingleExpect_add,
      bootstrapSingleExpect_const hn, bootstrapSingleExpect_const_mul]
  refine ⟨he1_eq, hE2_eq, ?_⟩
  obtain ⟨hL0, hQ_eq, hL_sq_eq, _, _⟩ := bootstrap_taylor_moments hn F x
  have he1_exp : e1 = bootstrapSingleExpect (bsTaylorQ F x) +
      bootstrapSingleExpect (bsTaylorT3 F x) + bootstrapSingleExpect rF := by
    dsimp [e1]
    rw [show Δ = fun k₀ ↦ (bsTaylorL F x k₀ + bsTaylorQ F x k₀) + (bsTaylorT3 F x k₀ + rF k₀)
      from funext fun k₀ ↦ by dsimp [rF]; ring, bootstrapSingleExpect_add,
      bootstrapSingleExpect_add, bootstrapSingleExpect_add, hL0, zero_add]; ring
  have hv2_exp : v2 = bootstrapSingleExpect (fun k₀ ↦ (bsTaylorL F x k₀) ^ 2) +
      bootstrapSingleExpect (fun k₀ ↦ 2 * bsTaylorL F x k₀ * bsTaylorQ F x k₀) +
      bootstrapSingleExpect (fun k₀ ↦ 2 * bsTaylorL F x k₀ * r2 k₀) +
      bootstrapSingleExpect (fun k₀ ↦ (bsTaylorQ F x k₀ + r2 k₀) ^ 2) := by
    dsimp [v2]
    rw [show (fun k₀ : Fin n → Fin n ↦ (Δ k₀) ^ 2) = fun k₀ ↦
        (((bsTaylorL F x k₀) ^ 2 + 2 * bsTaylorL F x k₀ * bsTaylorQ F x k₀) +
          2 * bsTaylorL F x k₀ * r2 k₀) + (bsTaylorQ F x k₀ + r2 k₀) ^ 2 from funext fun k₀ ↦ by
      rw [show Δ k₀ = bsTaylorL F x k₀ + (bsTaylorQ F x k₀ + r2 k₀) by dsimp [r2, rF]; ring]; ring,
      bootstrapSingleExpect_add, bootstrapSingleExpect_add, bootstrapSingleExpect_add]
  have hlead : (-bootstrapSingleExpect (bsTaylorQ F x) -
        bootstrapSingleExpect (fun k₀ ↦ (bsTaylorL F x k₀) ^ 2) / F0) -
      scaleLeadM μ F x - scaleSecondCB μ F x = rA := by
    rw [hQ_eq, hL_sq_eq]; dsimp [F0, rA, xbar]
    rw [← neg_mul, quadForm_scalingMatrixA_comb F x, scaleLeadM_apply, scaleSecondCB_apply]
    simp only [Finset.sum_sub_distrib]; ring
  rw [expectedScaleC_def, expectedScaleS_def, expectedScaleC_alg_split hF0_ne hE2_ne he1_eq hE2_eq,
    ← hlead, he1_exp, hv2_exp]; ring

private lemma expectedScaleC_rA_abs_le {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {C_A : ℝ}
    (hCA : ∀ y v : EuclideanSpace ℝ (Fin d),
      |quadForm (scalingMatrixA F y) v - quadForm (scalingMatrixA F (xStar μ)) v -
        thirdForm (scalingTensorB F (xStar μ)) v v (y - xStar μ)| ≤
        C_A * ‖v‖ ^ 2 * (‖y - xStar μ‖ ^ 2 + ‖y - xStar μ‖ ^ 4)) :
    |-(2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
      (quadForm (scalingMatrixA F (sampleAvg x)) (x i - sampleAvg x) -
        quadForm (scalingMatrixA F (xStar μ)) (x i - sampleAvg x) -
        thirdForm (scalingTensorB F (xStar μ)) (x i - sampleAvg x) (x i - sampleAvg x)
          (sampleAvg x - xStar μ))| ≤
      C_A * (2 * (n : ℝ))⁻¹ * ‖sampleAvg x - xStar μ‖ ^ 2 *
        (1 + ‖sampleAvg x - xStar μ‖ ^ 2) * empNormMom 2 x := by
  let xbar := sampleAvg x; let ux := ‖xbar - xStar μ‖
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (2 * (n : ℝ) ^ 2)⁻¹)]
  have hsum : |∑ i : Fin n, (quadForm (scalingMatrixA F xbar) (x i - xbar) -
      quadForm (scalingMatrixA F (xStar μ)) (x i - xbar) -
      thirdForm (scalingTensorB F (xStar μ)) (x i - xbar) (x i - xbar) (xbar - xStar μ))| ≤
      C_A * (ux ^ 2 + ux ^ 4) * ∑ i : Fin n, ‖x i - xbar‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      (hCA xbar (x i - xbar)).trans_eq (by dsimp [ux]; ring))
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  rw [empNormMom_apply]; dsimp [ux, xbar]; field_simp [hn_ne]

private lemma expectedScaleC_bsTaylorT3_abs_le {d n : ℕ} (hn : 1 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin d)) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {C_3 : ℝ} (hC30 : 0 ≤ C_3)
    (hC3 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |thirdDerivTensor F (sampleAvg x) a b c|) ≤
      C_3 * (1 + ‖sampleAvg x - x₀‖)) :
    |bootstrapSingleExpect (bsTaylorT3 F x)| ≤
      (C_3 / 3) * ((n : ℝ) ^ 2)⁻¹ * (1 + ‖sampleAvg x - x₀‖ ^ 5) * empNormMom 3 x := by
  let xbar := sampleAvg x; let ux := ‖xbar - x₀‖
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hux0 : 0 ≤ ux := norm_nonneg _
  obtain ⟨_, _, _, hT3_eq, _⟩ := bootstrap_taylor_moments hn F x
  rw [hT3_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (6 * (n : ℝ) ^ 3)⁻¹)]
  have hsum : |∑ i : Fin n, thirdForm (thirdDerivTensor F xbar) (x i - xbar) (x i - xbar)
      (x i - xbar)| ≤ C_3 * (1 + ux) * ∑ i : Fin n, ‖x i - xbar‖ ^ 3 := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact ((abs_thirdForm_le_sum_abs_mul_norm (thirdDerivTensor F xbar) _ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC3 (norm_nonneg _)) (norm_nonneg _))
        (norm_nonneg _))).trans_eq (by dsimp [ux, xbar]; ring)
  have hux15 : 1 + ux ≤ 2 * (1 + ux ^ 5) := by
    have := pow_le_one_add_pow_of_le hux0 (by omega : 1 ≤ 5)
    rw [pow_one] at this; linarith only [this, pow_nonneg hux0 5]
  refine ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hux15 hC30)
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 3)) (by positivity))).trans_eq ?_
  rw [empNormMom_apply]; dsimp [ux, xbar]; field_simp [hn_ne]; ring

private lemma expectedScaleC_rF_abs_le {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    {C_T ux : ℝ} (hCT0 : 0 ≤ C_T) (hux0 : 0 ≤ ux) (rF : (Fin n → Fin n) → ℝ)
    (hrF_pt : ∀ k₀ : Fin n → Fin n, |rF k₀| ≤ C_T * ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4) :
    |bootstrapSingleExpect rF| ≤ C_T * (1 + ux ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) := by
  have h2 : bootstrapSingleExpect (fun k₀ ↦ |rF k₀|) ≤ C_T * bsNormMom 4 x := by
    rw [bsNormMom_apply, ← bootstrapSingleExpect_const_mul]; exact bootstrapSingleExpect_mono hrF_pt
  have h4 : C_T * bsNormMom 4 x ≤ C_T * (1 + ux ^ 16) * bsNormMom 4 x :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCT0
      (le_add_of_nonneg_right (pow_nonneg hux0 16))) (bsNormMom_nonneg 4 x)
  exact ((abs_bootstrapSingleExpect_le rF).trans h2).trans
    (h4.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (bsNormMom_nonneg 32 x))
      (by positivity)))

private lemma expectedScaleC_P3_abs_le {d n : ℕ} (hn : 1 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin d)) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {B C_g C_H : ℝ}
    (hB : 0 < B) (hF0_B : B ≤ F (sampleAvg x)) (hCg0 : 0 ≤ C_g) (hCH0 : 0 ≤ C_H)
    (hCg : (∑ a : Fin d, |gradVec F (sampleAvg x) a|) ≤ C_g * (1 + ‖sampleAvg x - x₀‖ ^ 3))
    (hCH : (∑ a : Fin d, ∑ b : Fin d, |hessianMatrix F (sampleAvg x) a b|) ≤
      C_H * (1 + ‖sampleAvg x - x₀‖ ^ 2)) :
    |-(F (sampleAvg x))⁻¹ *
        bootstrapSingleExpect (fun k₀ ↦ 2 * bsTaylorL F x k₀ * bsTaylorQ F x k₀)| ≤
      (4 * B⁻¹ * C_g * C_H) * ((n : ℝ) ^ 2)⁻¹ * (1 + ‖sampleAvg x - x₀‖ ^ 5) * empNormMom 3 x := by
  let xbar := sampleAvg x; let ux := ‖xbar - x₀‖
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hux0 : 0 ≤ ux := norm_nonneg _
  obtain ⟨_, _, _, _, hLQ_eq⟩ := bootstrap_taylor_moments hn F x
  rw [abs_mul, abs_neg, abs_inv, abs_of_pos (hB.trans_le hF0_B), hLQ_eq, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) ^ 3)⁻¹)]
  have hsum : |∑ i : Fin n, ⟪gradVec F xbar, x i - xbar⟫_ℝ *
      quadForm (hessianMatrix F xbar) (x i - xbar)| ≤
      4 * C_g * C_H * (1 + ux ^ 5) * ∑ i : Fin n, ‖x i - xbar‖ ^ 3 := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hg := (abs_inner_le_sum_abs_mul_norm _ (x i - xbar)).trans
      (mul_le_mul_of_nonneg_right hCg (norm_nonneg _))
    have hh := (abs_quadForm_le_sum_abs_mul_norm_sq (hessianMatrix F xbar) (x i - xbar)).trans
      (mul_le_mul_of_nonneg_right hCH (sq_nonneg _))
    rw [abs_mul]
    calc |⟪gradVec F xbar, x i - xbar⟫_ℝ| * |quadForm (hessianMatrix F xbar) (x i - xbar)|
        ≤ C_g * C_H * ((1 + ux ^ 3) * (1 + ux ^ 2)) * ‖x i - xbar‖ ^ 3 :=
          (mul_le_mul hg hh (abs_nonneg _) (by positivity)).trans_eq (by dsimp [ux, xbar]; ring)
      _ ≤ 4 * C_g * C_H * (1 + ux ^ 5) * ‖x i - xbar‖ ^ 3 :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (one_add_pow_mul_one_add_pow_le hux0 3 2) (by positivity))
            (pow_nonneg (norm_nonneg _) 3)).trans_eq (by ring)
  refine (mul_le_mul (inv_anti₀ hB hF0_B) (mul_le_mul_of_nonneg_left hsum (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  rw [empNormMom_apply]; dsimp [ux, xbar]; field_simp [hn_ne]

private lemma scaleBias_factor_bound {d n a : ℕ} (ha4 : 4 ≤ a) (ha32 : a ≤ 32)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {K ux : ℝ} (hK : 0 ≤ K) (hux0 : 0 ≤ ux) :
    K * (1 + ux ^ 4) * (bsNormMom 4 x + bsNormMom a x) ≤
      4 * K * (1 + ux ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) := by
  have hux4 : 1 + ux ^ 4 ≤ 2 * (1 + ux ^ 16) := by
    have := pow_le_one_add_pow_of_le hux0 (by omega : 4 ≤ 16)
    linarith only [this, pow_nonneg hux0 16]
  have h4 : bsNormMom 4 x ≤ bsNormMom 4 x + bsNormMom 32 x :=
    le_add_of_nonneg_right (bsNormMom_nonneg 32 x)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hux4 hK)
    (add_le_add h4 (bsNormMom_le_four_add_thirtytwo ha4 ha32 x))
    (add_nonneg (bsNormMom_nonneg 4 x) (bsNormMom_nonneg a x)) (by positivity)).trans_eq (by ring)

private lemma expectedScaleC_P4_abs_le {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {B C_g : ℝ}
    (hB : 0 < B) (hF0_B : B ≤ F (sampleAvg x)) (hCg0 : 0 ≤ C_g)
    (C_r2 : ℝ) (hCr20 : 0 ≤ C_r2) {ux : ℝ} (hux0 : 0 ≤ ux) (r2 : (Fin n → Fin n) → ℝ)
    (h2Lr2_pt : ∀ k₀ : Fin n → Fin n, |2 * bsTaylorL F x k₀ * r2 k₀| ≤
      (8 * C_g * C_r2) * (1 + ux ^ 4) *
        (‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4 + ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 5)) :
    |-(F (sampleAvg x))⁻¹ * bootstrapSingleExpect (fun k₀ ↦ 2 * bsTaylorL F x k₀ * r2 k₀)| ≤
      (32 * B⁻¹ * C_g * C_r2) * (1 + ux ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) := by
  rw [abs_mul, abs_neg, abs_inv, abs_of_pos (hB.trans_le hF0_B)]
  have h1 := (abs_bootstrapSingleExpect_le _).trans (bootstrapSingleExpect_mono h2Lr2_pt)
  rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add] at h1
  have hstep : (F (sampleAvg x))⁻¹ *
      |bootstrapSingleExpect (fun k₀ ↦ 2 * bsTaylorL F x k₀ * r2 k₀)| ≤
      B⁻¹ * (8 * C_g * C_r2) * (1 + ux ^ 4) * (bsNormMom 4 x + bsNormMom 5 x) :=
    (mul_le_mul (inv_anti₀ hB hF0_B) h1 (by positivity) (by positivity)).trans_eq
      (by simp only [bsNormMom_apply]; ring)
  exact (hstep.trans (scaleBias_factor_bound (a := 5) (by omega) (by omega) x
    (by positivity : 0 ≤ B⁻¹ * (8 * C_g * C_r2)) hux0)).trans_eq (by ring)

private lemma expectedScaleC_P5_abs_le {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {B : ℝ}
    (hB : 0 < B) (hF0_B : B ≤ F (sampleAvg x)) {ux : ℝ} (hux0 : 0 ≤ ux)
    (C_Q2 : ℝ) (r2 : (Fin n → Fin n) → ℝ)
    (hQr2_sq_pt : ∀ k₀ : Fin n → Fin n, (bsTaylorQ F x k₀ + r2 k₀) ^ 2 ≤
      4 * C_Q2 ^ 2 * (1 + ux ^ 4) *
        (‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4 + ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 8)) :
    |-(F (sampleAvg x))⁻¹ * bootstrapSingleExpect (fun k₀ ↦ (bsTaylorQ F x k₀ + r2 k₀) ^ 2)| ≤
      (16 * B⁻¹ * C_Q2 ^ 2) * (1 + ux ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) := by
  rw [abs_mul, abs_neg, abs_inv, abs_of_pos (hB.trans_le hF0_B)]
  have hnn : 0 ≤ bootstrapSingleExpect (fun k₀ ↦ (bsTaylorQ F x k₀ + r2 k₀) ^ 2) := by
    rw [bootstrapSingleExpect_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [abs_of_nonneg hnn]
  have hm := bootstrapSingleExpect_mono hQr2_sq_pt
  rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add] at hm
  have hstep : (F (sampleAvg x))⁻¹ *
      bootstrapSingleExpect (fun k₀ ↦ (bsTaylorQ F x k₀ + r2 k₀) ^ 2) ≤
      B⁻¹ * (4 * C_Q2 ^ 2) * (1 + ux ^ 4) * (bsNormMom 4 x + bsNormMom 8 x) :=
    (mul_le_mul (inv_anti₀ hB hF0_B) hm hnn (by positivity)).trans_eq
      (by simp only [bsNormMom_apply]; ring)
  exact (hstep.trans (scaleBias_factor_bound (a := 8) (by omega) (by omega) x
    (by positivity : 0 ≤ B⁻¹ * (4 * C_Q2 ^ 2)) hux0)).trans_eq (by ring)

private lemma abs_eight_add_le (a b c d e f g h : ℝ) :
    |a + -b + -c + d + e + f + g + h| ≤ |a| + |b| + |c| + |d| + |e| + |f| + (|g| + |h|) := by
  linarith [abs_add_le (a + -b + -c + d + e + f + g) h, abs_add_le (a + -b + -c + d + e + f) g,
    abs_add_le (a + -b + -c + d + e) f, abs_add_le (a + -b + -c + d) e,
    abs_add_le (a + -b + -c) d, abs_add_le (a + -b) (-c), abs_add_le a (-b),
    abs_neg b, abs_neg c]

/-- Pointwise bootstrap Taylor remainder bound for `expectedScaleC F x - scaleLeadM μ F x -
scaleSecondCB μ F x`. -/
lemma expectedScaleC_pointwise_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hpos : HasPositiveLowerBound F) :
    ∃ C_A C_emp C_bs : ℝ, 0 ≤ C_A ∧ 0 ≤ C_emp ∧ 0 ≤ C_bs ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        |expectedScaleC F x - scaleLeadM μ F x - scaleSecondCB μ F x| ≤
          C_A * (2 * (n : ℝ))⁻¹ * ‖sampleAvg x - xStar μ‖ ^ 2 *
              (1 + ‖sampleAvg x - xStar μ‖ ^ 2) * empNormMom 2 x +
            C_emp * ((n : ℝ) ^ 2)⁻¹ * (1 + ‖sampleAvg x - xStar μ‖ ^ 5) * empNormMom 3 x +
            C_bs * (1 + ‖sampleAvg x - xStar μ‖ ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) := by
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  obtain ⟨C_F, hCF0, hCF⟩ := exists_abs_le_of_hasBoundedFourthDeriv hF (xStar μ)
  obtain ⟨C_T, hCT0, hCT⟩ := taylor_F_bound hF
  obtain ⟨C_A, hCA0, hCA⟩ := taylor_quadForm_scalingMatrixA_bound hF hpos (xStar μ)
  obtain ⟨C_g, hCg0, hCg⟩ := sum_abs_gradVec_le hF (xStar μ)
  obtain ⟨C_H, hCH0, hCH⟩ := sum_abs_hessianMatrix_le hF (xStar μ)
  obtain ⟨C_3, hC30, hC3⟩ := sum_abs_thirdDerivTensor_le hF (xStar μ)
  let C_r2 : ℝ := C_3 / 6 + C_T; let C_Q2 : ℝ := C_H / 2 + 4 * C_r2
  let C_Δ : ℝ := C_g + 4 * C_Q2; let C_v : ℝ := 4 * C_Δ ^ 2
  let C_E2 : ℝ := 256 * C_F ^ 2 * C_Q2 ^ 2 + 8 * C_v ^ 2
  let C_emp : ℝ := C_3 / 3 + 4 * B⁻¹ * C_g * C_H
  let C_bs : ℝ := C_T + 32 * B⁻¹ * C_g * C_r2 + 16 * B⁻¹ * C_Q2 ^ 2 + 32 * B⁻¹ * C_Q2 ^ 2 +
    64 * (B ^ 2)⁻¹ * C_Q2 * C_v + (B ^ 4)⁻¹ * (12 * C_F * C_E2 + 128 * C_Q2 * C_E2)
  refine ⟨C_A, C_emp, C_bs, hCA0, by dsimp [C_emp]; positivity,
    by dsimp [C_bs, C_r2, C_Q2, C_Δ, C_v, C_E2]; positivity, fun n hn x ↦ ?_⟩
  let xbar := sampleAvg x; let ux := ‖xbar - xStar μ‖
  have hux0 : 0 ≤ ux := norm_nonneg _
  let F0 := F xbar; let Δ : (Fin n → Fin n) → ℝ := fun k₀ ↦ F (bootstrapMean x k₀) - F0
  let E1 := bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))
  let E2 := bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)
  let e1 := bootstrapSingleExpect Δ; let v2 := bootstrapSingleExpect (fun k₀ ↦ (Δ k₀) ^ 2)
  have hF0_B : B ≤ F0 := hFB xbar
  have hE2_B : B ^ 2 ≤ E2 := bootstrapSingleExpect_F_sq_ge hn hB hFB x
  let rF := fun k₀ ↦ Δ k₀ - (bsTaylorL F x k₀ + bsTaylorQ F x k₀ + bsTaylorT3 F x k₀)
  let r2 := fun k₀ ↦ bsTaylorT3 F x k₀ + rF k₀
  obtain ⟨he1_eq, hE2_eq, hR_split0⟩ := expectedScaleC_rem_split hn μ F x
    (hB.trans_le hF0_B).ne' ((sq_pos_of_pos hB).trans_le hE2_B).ne'
  obtain ⟨hrF_pt, h2Lr2_pt, hQr2_sq_pt, he1_le, hv2_le⟩ := bootstrap_e1_v2_bounds hn hCg0 hCH0
    hC30 hCT0 (xStar μ) x (hCg xbar) (hCH xbar) (hC3 xbar) (hCT xbar)
  have hrA_le := expectedScaleC_rA_abs_le hn μ F x hCA
  have hT3_le := expectedScaleC_bsTaylorT3_abs_le hn (xStar μ) F x hC30 (hC3 xbar)
  have hrF_le := expectedScaleC_rF_abs_le x hCT0 hux0 rF hrF_pt
  have hP3_le := expectedScaleC_P3_abs_le hn (xStar μ) F x hB hF0_B hCg0 hCH0 (hCg xbar) (hCH xbar)
  have hP4_le := expectedScaleC_P4_abs_le F x hB hF0_B hCg0 C_r2 (by dsimp [C_r2]; positivity)
    hux0 r2 h2Lr2_pt
  have hP5_le := expectedScaleC_P5_abs_le F x hB hF0_B hux0 C_Q2 r2 hQr2_sq_pt
  have hP67' : |-(2 * e1 ^ 2 / F0 + e1 * v2 / F0 ^ 2)| +
      |E1 * (E2 - F0 ^ 2) ^ 2 / (F0 ^ 2 * E2)| ≤
      (32 * B⁻¹ * C_Q2 ^ 2 + 64 * (B ^ 2)⁻¹ * C_Q2 * C_v +
          (B ^ 4)⁻¹ * (12 * C_F * C_E2 + 128 * C_Q2 * C_E2)) *
        (1 + ux ^ 16) * (bsNormMom 4 x + bsNormMom 32 x) := by
    dsimp [C_E2, C_v, C_Δ, C_Q2, C_r2]; rw [abs_neg]
    exact bootstrap_P6_P7_bounds x hB hF0_B hE2_B hux0 hCF0
      (by positivity) (by positivity) he1_eq hE2_eq (hCF xbar) he1_le hv2_le
  rw [show expectedScaleC F x - scaleLeadM μ F x - scaleSecondCB μ F x = _ from hR_split0]
  exact (abs_eight_add_le _ _ _ _ _ _ _ _).trans
    ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hrA_le hT3_le)
      hrF_le) hP3_le) hP4_le) hP5_le) hP67').trans_eq
        (by dsimp [C_emp, C_bs, ux, xbar]; ring))

end Papers.arxiv_2208_07996
