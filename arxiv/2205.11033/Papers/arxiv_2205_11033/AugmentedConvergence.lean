module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, "Augmented Newton
   Method for Optimization: Global Linear Rate and Momentum Interpretation", arXiv:2205.11033
   (v1), https://arxiv.org/abs/2205.11033. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_11033.Convergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global Linear Convergence of Augmented Newton Method (Theorem 2) and Specializations

This module formalizes under standard Lean axioms the global linear Lyapunov convergence rate
and iterate convergence for the Augmented Newton Method (Theorem 2), specializations to
$L_2$-regularized Generalized Linear Models and Levenberg schemes, and a concrete non-vacuity
instantiation on the two-dimensional smoothed hyperbolic GLM from Section 4 of Md Sarowar Morshed,
*Augmented Newton Method for Optimization: Global Linear Rate and Momentum Interpretation*
(`arXiv:2205.11033v1`).

## Main declarations

- `Papers.arxiv_2205_11033.anmRateConst`, `Papers.arxiv_2205_11033.anmIter_lyapunovSeq_le`,
  `Papers.arxiv_2205_11033.tendsto_anmIter_lyapunovSeq`,
  `Papers.arxiv_2205_11033.tendsto_anmIter_optVal`,
  `Papers.arxiv_2205_11033.tendsto_anmIter_step_sub`, and
  `Papers.arxiv_2205_11033.tendsto_anmIter_of_posDef`: global linear Lyapunov rate
  $\mathcal{V}_{k+1}(\rho) \le (1 - \xi \mu / L)^k \mathcal{V}_1(\rho)$ and iterate convergence
  for ANM (Theorem 2).
- `Papers.arxiv_2205_11033.pnmIter_glmObjective_linear_rate`,
  `Papers.arxiv_2205_11033.anmIter_glmObjective_linear_rate`,
  `Papers.arxiv_2205_11033.levenbergIter_linear_rate`,
  `Papers.arxiv_2205_11033.augLevenbergIter_linear_rate`, and
  `Papers.arxiv_2205_11033.smoothedHyperbolicGLM2D_pnm_anm_convergence`: GLM and Levenberg
  convergence corollaries and concrete non-vacuity verification.

## Source correspondence

- Section 4, Theorem 2 (`\label{als:an:thm:2}`, Equations (58)–(63) `\label{als:an:58}`–
  `\label{als:an:63}`): `anmRateConst`, `anmIter_mem_levelPairSet`, `anmIter_lyapunovSeq_le`,
  `tendsto_anmIter_lyapunovSeq`, `tendsto_anmIter_optVal`, `tendsto_anmIter_step_sub`,
  `tendsto_anmIter_of_posDef`.
- Section 3.3 (`\label{als:an:sec:special}`, line 590) and Section 2.3:
  `pnmIter_glmObjective_linear_rate`, `anmIter_glmObjective_linear_rate`,
  `levenbergIter_linear_rate`, `augLevenbergIter_linear_rate`,
  `smoothedHyperbolicGLM2D_pnm_anm_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_11033

open Filter Topology
open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Global linear convergence of Augmented Newton Method (Theorem 2) -/

/-- Linear contraction factor $\theta = \xi \frac{\mu}{L}$ of the Augmented Newton Method
(Theorem 2). -/
noncomputable def anmRateConst {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (μ L ρ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  condConst f G L ρ x₁ x₀ * (μ / L)

/-- Definitional unfolding of `anmRateConst`. -/
theorem anmRateConst_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (μ L ρ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    anmRateConst f G μ L ρ x₀ x₁ = condConst f G L ρ x₁ x₀ * (μ / L) := rfl

/-- Bounds `0 ≤ anmRateConst f G μ L ρ x₀ x₁` and `anmRateConst f G μ L ρ x₀ x₁ < 1`. -/
theorem anmRateConst_nonneg_and_lt_one {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ x₁ : EuclideanSpace ℝ (Fin n)}
    (hH : ∀ z ∈ levelSet f G L ρ x₁ x₀, (hessianMatrix f z).PosSemidef)
    (hG : G.PosDef) (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : 0 < ρ) :
    0 ≤ anmRateConst f G μ L ρ x₀ x₁ ∧ anmRateConst f G μ L ρ x₀ x₁ < 1 := by
  have hL : 0 < L := hμ.trans_le hμL
  have hxi_nn := condConst_nonneg hH hG hρ
  have hxi_lt := condConst_lt_one hH hG hρ
  have hdiv_le : μ / L ≤ 1 := (div_le_one hL).mpr hμL
  rw [anmRateConst_def]
  exact ⟨by positivity, by nlinarith⟩

private lemma anmStep_segment_bound {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ x₁ x_prev x_k : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hG : G.PosDef) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₁ x₀) μ L)
    (hrange : IsGradInHessianRange f)
    (hstep : (hessianMatrix f x_k).PosDef ∨
      G.toEuclideanLin (x_k - x_prev) ∈ LinearMap.range (hessianMatrix f x_k).toEuclideanLin)
    (hx_k : x_k ∈ levelSet f G L ρ x₁ x₀) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hxt : x_k + t • (anmStep f G L ρ x_prev x_k - x_k) ∈ levelSet f G L ρ x₁ x₀) :
    f (x_k + t • (anmStep f G L ρ x_prev x_k - x_k)) - optVal f +
        (L / (2 * ρ)) * quadNormSq G ((x_k + t • (anmStep f G L ρ x_prev x_k - x_k)) - x_k) ≤
      (f x_k - optVal f + (L / (2 * ρ)) * quadNormSq G (x_k - x_prev)) -
        t * anmRateConst f G μ L ρ x₀ x₁ *
          (f x_k - optVal f + (L / (2 * ρ)) * quadNormSq G (x_k - x_prev)) := by
  have hL : 0 < L := hrel.L_pos
  have hH_all : ∀ z ∈ levelSet f G L ρ x₁ x₀, (hessianMatrix f z).PosSemidef :=
    fun z _ ↦ posSemidef_hessianMatrix hconv hdf (hdg z)
  have hH : (hessianMatrix f x_k).PosSemidef := hH_all x_k hx_k
  let H := hessianMatrix f x_k
  let K := regInvMatrix f G ρ x_k
  let g := gradient f x_k
  let v := x_k - x_prev
  let w := L⁻¹ • g - ρ⁻¹ • G.toEuclideanLin v
  have hstep_eq : anmStep f G L ρ x_prev x_k - x_k = -(K.toEuclideanLin w) := by
    rw [anmStep_def]; abel
  have hup := hrel.upper_bound hxt hx_k
  rw [add_sub_cancel_left] at hup ⊢
  rw [hstep_eq] at hup ⊢
  rw [real_inner_smul_right, inner_neg_right] at hup
  rw [quadNormSq_smul_right, quadNormSq_neg] at hup ⊢
  have hKt : Kᵀ = K := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, (isHermitian_regInvMatrix hG hρ hH).eq]
  have hKHK : quadNormSq H (K.toEuclideanLin w) =
      quadNormSq K w - ρ⁻¹ * quadNormSq (K * G * K) w := by
    rw [quadNormSq_toEuclideanLin, hKt, regInvMatrix_mul_hessianMatrix_mul_regInvMatrix hH hG hρ,
      quadNormSq_sub_left, quadNormSq_smul_left]
  rw [hKHK] at hup
  have hK_symm := isHermitian_regInvMatrix hG hρ hH
  have hKGK_symm : (K * G * K).IsHermitian := by
    have h := (hG.posSemidef.mul_mul_conjTranspose_same K).isHermitian
    rwa [(isHermitian_regInvMatrix hG hρ hH).eq] at h
  have hgw : ⟪g, K.toEuclideanLin w⟫_ℝ =
      L⁻¹ * quadNormSq K g - ρ⁻¹ * ⟪G.toEuclideanLin v, K.toEuclideanLin g⟫_ℝ := by
    dsimp only [w]
    rw [map_sub, map_smul, map_smul, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right,
      inner_toEuclideanLin_comm_of_isHermitian hK_symm g (G.toEuclideanLin v)]
    rfl
  have hKw : quadNormSq K w =
      (L⁻¹) ^ 2 * quadNormSq K g -
        2 * (L⁻¹ * ρ⁻¹) * ⟪G.toEuclideanLin v, K.toEuclideanLin g⟫_ℝ +
        (ρ⁻¹) ^ 2 * quadNormSq K (G.toEuclideanLin v) := by
    dsimp only [w]
    rw [sub_eq_add_neg, quadNormSq_add_of_isHermitian hK_symm, quadNormSq_smul_right,
      quadNormSq_neg, quadNormSq_smul_right, map_neg, map_smul, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right,
      inner_toEuclideanLin_comm_of_isHermitian hK_symm g (G.toEuclideanLin v)]
    ring
  have hKGKw : quadNormSq (K * G * K) w =
      (L⁻¹) ^ 2 * quadNormSq (K * G * K) g -
        2 * (L⁻¹ * ρ⁻¹) * ⟪G.toEuclideanLin v, (K * G * K).toEuclideanLin g⟫_ℝ +
        (ρ⁻¹) ^ 2 * quadNormSq (K * G * K) (G.toEuclideanLin v) := by
    dsimp only [w]
    rw [sub_eq_add_neg, quadNormSq_add_of_isHermitian hKGK_symm, quadNormSq_smul_right,
      quadNormSq_neg, quadNormSq_smul_right, map_neg, map_smul, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right,
      inner_toEuclideanLin_comm_of_isHermitian hKGK_symm g (G.toEuclideanLin v)]
    ring
  rw [hgw, hKw, hKGKw] at hup
  have hG_Kw : quadNormSq G (K.toEuclideanLin w) = quadNormSq (K * G * K) w := by
    rw [quadNormSq_toEuclideanLin, hKt]
  rw [hG_Kw]
  have ht_sq_le : t ^ 2 ≤ t := by
    rw [sq]
    exact mul_le_of_le_one_left ht0 ht1
  have hquad_comb_nn : 0 ≤ (L / 2) * (quadNormSq K w - ρ⁻¹ * quadNormSq (K * G * K) w) +
      (L / (2 * ρ)) * quadNormSq (K * G * K) w := by
    rw [← hKHK]
    have hq1 := quadNormSq_nonneg_of_posSemidef hH (K.toEuclideanLin w)
    have hKGK_psd : (K * G * K).PosSemidef := by
      have h1 := hG.posSemidef.mul_mul_conjTranspose_same K
      rwa [(isHermitian_regInvMatrix hG hρ hH).eq] at h1
    have hq2 := quadNormSq_nonneg_of_posSemidef hKGK_psd w
    positivity
  have hcancel_t1 :
      f x_k - optVal f +
        (t * -(L⁻¹ * quadNormSq K g - ρ⁻¹ * ⟪G.toEuclideanLin v, K.toEuclideanLin g⟫_ℝ) +
          (L / 2) * (t ^ 2 *
            (((L⁻¹) ^ 2 * quadNormSq K g -
              2 * (L⁻¹ * ρ⁻¹) * ⟪G.toEuclideanLin v, K.toEuclideanLin g⟫_ℝ +
              (ρ⁻¹) ^ 2 * quadNormSq K (G.toEuclideanLin v)) -
              ρ⁻¹ * ((L⁻¹) ^ 2 * quadNormSq (K * G * K) g -
                2 * (L⁻¹ * ρ⁻¹) * ⟪G.toEuclideanLin v, (K * G * K).toEuclideanLin g⟫_ℝ +
                (ρ⁻¹) ^ 2 * quadNormSq (K * G * K) (G.toEuclideanLin v)))) +
          (L / (2 * ρ)) * (t ^ 2 *
            ((L⁻¹) ^ 2 * quadNormSq (K * G * K) g -
              2 * (L⁻¹ * ρ⁻¹) * ⟪G.toEuclideanLin v, (K * G * K).toEuclideanLin g⟫_ℝ +
              (ρ⁻¹) ^ 2 * quadNormSq (K * G * K) (G.toEuclideanLin v)))) ≤
      f x_k - optVal f +
        t * (-(L⁻¹ * quadNormSq K g - ρ⁻¹ * ⟪G.toEuclideanLin v, K.toEuclideanLin g⟫_ℝ) +
          (L / 2) *
            (((L⁻¹) ^ 2 * quadNormSq K g -
              2 * (L⁻¹ * ρ⁻¹) * ⟪G.toEuclideanLin v, K.toEuclideanLin g⟫_ℝ +
              (ρ⁻¹) ^ 2 * quadNormSq K (G.toEuclideanLin v)) -
              ρ⁻¹ * ((L⁻¹) ^ 2 * quadNormSq (K * G * K) g -
                2 * (L⁻¹ * ρ⁻¹) * ⟪G.toEuclideanLin v, (K * G * K).toEuclideanLin g⟫_ℝ +
                (ρ⁻¹) ^ 2 * quadNormSq (K * G * K) (G.toEuclideanLin v))) +
          (L / (2 * ρ)) *
            ((L⁻¹) ^ 2 * quadNormSq (K * G * K) g -
              2 * (L⁻¹ * ρ⁻¹) * ⟪G.toEuclideanLin v, (K * G * K).toEuclideanLin g⟫_ℝ +
              (ρ⁻¹) ^ 2 * quadNormSq (K * G * K) (G.toEuclideanLin v))) := by
    have hmul_le := mul_le_mul_of_nonneg_right ht_sq_le hquad_comb_nn
    rw [hKw, hKGKw] at hmul_le
    linarith
  have hcancel_alg :
      -(L⁻¹ * quadNormSq K g - ρ⁻¹ * ⟪G.toEuclideanLin v, K.toEuclideanLin g⟫_ℝ) +
        (L / 2) *
          (((L⁻¹) ^ 2 * quadNormSq K g -
            2 * (L⁻¹ * ρ⁻¹) * ⟪G.toEuclideanLin v, K.toEuclideanLin g⟫_ℝ +
            (ρ⁻¹) ^ 2 * quadNormSq K (G.toEuclideanLin v)) -
            ρ⁻¹ * ((L⁻¹) ^ 2 * quadNormSq (K * G * K) g -
              2 * (L⁻¹ * ρ⁻¹) * ⟪G.toEuclideanLin v, (K * G * K).toEuclideanLin g⟫_ℝ +
              (ρ⁻¹) ^ 2 * quadNormSq (K * G * K) (G.toEuclideanLin v))) +
        (L / (2 * ρ)) *
          ((L⁻¹) ^ 2 * quadNormSq (K * G * K) g -
            2 * (L⁻¹ * ρ⁻¹) * ⟪G.toEuclideanLin v, (K * G * K).toEuclideanLin g⟫_ℝ +
            (ρ⁻¹) ^ 2 * quadNormSq (K * G * K) (G.toEuclideanLin v)) =
      -(1 / (2 * L)) * quadNormSq K g + (L / (2 * ρ ^ 2)) * quadNormSq K (G.toEuclideanLin v) := by
    field_simp [hL.ne', hρ.ne']; ring
  have hKv := quadNormSq_regInvMatrix_toEuclideanLin (v := v) hH hG hρ
  have hL_quad : (L / (2 * ρ ^ 2)) * quadNormSq K (G.toEuclideanLin v) =
      (L / (2 * ρ)) * quadNormSq G v - (L / (2 * ρ)) * quadNormSq (dualCurvMatrix f G ρ x_k) v := by
    rw [hKv]; field_simp [hρ.ne']
  have hgrad_bound :=
    quadNormSq_regInvMatrix_gradient_ge_condConst hconv hdf hdg hG hρ hrange hx_k
  have hsub_opt :=
    sub_optVal_le_half_inv_quadNormSq_pinv hconv hdf hdg hxStar hG hρ hrel hrange hx_k
  have hmu_pos := hrel.mu_pos
  have hpinv_ge : 2 * μ * (f x_k - optVal f) ≤ quadNormSq H.pinv g := by
    have hmul := mul_le_mul_of_nonneg_left hsub_opt (by positivity : 0 ≤ 2 * μ)
    have halg : 2 * μ * ((1 / (2 * μ)) * quadNormSq H.pinv g) = quadNormSq H.pinv g := by
      field_simp [hmu_pos.ne']
    linarith
  have hxi_nn := condConst_nonneg hH_all hG hρ
  have hgrad_dec : (condConst f G L ρ x₁ x₀ * (μ / L)) * (f x_k - optVal f) ≤
      (1 / (2 * L)) * quadNormSq K g := by
    have h1 : (1 / (2 * L)) * (condConst f G L ρ x₁ x₀ * quadNormSq H.pinv g) ≤
        (1 / (2 * L)) * quadNormSq K g :=
      mul_le_mul_of_nonneg_left hgrad_bound (by positivity)
    have h2 : (1 / (2 * L)) * (condConst f G L ρ x₁ x₀ * (2 * μ * (f x_k - optVal f))) ≤
        (1 / (2 * L)) * (condConst f G L ρ x₁ x₀ * quadNormSq H.pinv g) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpinv_ge hxi_nn) (by positivity)
    have halg : (1 / (2 * L)) * (condConst f G L ρ x₁ x₀ * (2 * μ * (f x_k - optVal f))) =
        (condConst f G L ρ x₁ x₀ * (μ / L)) * (f x_k - optVal f) := by
      field_simp [hL.ne']
    linarith
  let xSeq2 : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ if j = 0 then x_prev else x_k
  have hreg2 : IsAnmStepRegular f G xSeq2 := by
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hgt
    · simpa [xSeq2] using hstep
    · have hj0 : j ≠ 0 := by omega
      have hjm0 : j - 1 ≠ 0 := by omega
      simp [xSeq2, hj0, hjm0]
  have hdual_bound :=
    quadNormSq_dualCurvMatrix_sub_ge_condConstAt hconv hdf hdg hG hρ hreg2 le_rfl
  simp only [xSeq2, one_ne_zero, ↓reduceIte, Nat.sub_self] at hdual_bound
  have hdual_dec : (condConst f G L ρ x₁ x₀ * (μ / L)) * ((L / (2 * ρ)) * quadNormSq G v) ≤
      (L / (2 * ρ)) * quadNormSq (dualCurvMatrix f G ρ x_k) v := by
    have hdiv_le : μ / L ≤ 1 := (div_le_one hL).mpr hrel.mu_le_L
    have hqG_nn : 0 ≤ (L / (2 * ρ)) * quadNormSq G v :=
      mul_nonneg (by positivity) (quadNormSq_nonneg_of_posSemidef hG.posSemidef v)
    have h1 : (condConst f G L ρ x₁ x₀ * (μ / L)) * ((L / (2 * ρ)) * quadNormSq G v) ≤
        condConst f G L ρ x₁ x₀ * ((L / (2 * ρ)) * quadNormSq G v) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hxi_nn hdiv_le) hqG_nn
    have h2 : condConst f G L ρ x₁ x₀ * quadNormSq G v ≤
        quadNormSq (dualCurvMatrix f G ρ x_k) v :=
      (mul_le_mul_of_nonneg_right (condConst_le_condConstAt hH_all hG hρ hx_k)
        (quadNormSq_nonneg_of_posSemidef hG.posSemidef v)).trans hdual_bound
    have h3 : (L / (2 * ρ)) * (condConst f G L ρ x₁ x₀ * quadNormSq G v) ≤
        (L / (2 * ρ)) * quadNormSq (dualCurvMatrix f G ρ x_k) v :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have htot_dec :
      -(1 / (2 * L)) * quadNormSq K g + (L / (2 * ρ ^ 2)) * quadNormSq K (G.toEuclideanLin v) ≤
      (L / (2 * ρ)) * quadNormSq G v -
        anmRateConst f G μ L ρ x₀ x₁ *
          (f x_k - optVal f + (L / (2 * ρ)) * quadNormSq G v) := by
    rw [anmRateConst_def, hL_quad]; linarith
  have hmul_t := mul_le_mul_of_nonneg_left htot_dec ht0
  have hleft_t : f x_k - optVal f +
      t * ((L / (2 * ρ)) * quadNormSq G v) ≤
      f x_k - optVal f + (L / (2 * ρ)) * quadNormSq G v := by
    have hqG_nn : 0 ≤ (L / (2 * ρ)) * quadNormSq G v :=
      mul_nonneg (by positivity) (quadNormSq_nonneg_of_posSemidef hG.posSemidef v)
    have hmul1 : t * ((L / (2 * ρ)) * quadNormSq G v) ≤ 1 * ((L / (2 * ρ)) * quadNormSq G v) :=
      mul_le_mul_of_nonneg_right ht1 hqG_nn
    linarith
  have hup' : f (x_k + t • -(K.toEuclideanLin w)) - optVal f +
      (L / (2 * ρ)) * (t ^ 2 * quadNormSq (K * G * K) w) ≤
      f x_k - optVal f +
        (t * -(L⁻¹ * quadNormSq K g - ρ⁻¹ * ⟪G.toEuclideanLin v, K.toEuclideanLin g⟫_ℝ) +
          (L / 2) * (t ^ 2 *
            (((L⁻¹) ^ 2 * quadNormSq K g -
              2 * (L⁻¹ * ρ⁻¹) * ⟪G.toEuclideanLin v, K.toEuclideanLin g⟫_ℝ +
              (ρ⁻¹) ^ 2 * quadNormSq K (G.toEuclideanLin v)) -
              ρ⁻¹ * ((L⁻¹) ^ 2 * quadNormSq (K * G * K) g -
                2 * (L⁻¹ * ρ⁻¹) * ⟪G.toEuclideanLin v, (K * G * K).toEuclideanLin g⟫_ℝ +
                (ρ⁻¹) ^ 2 * quadNormSq (K * G * K) (G.toEuclideanLin v)))) +
          (L / (2 * ρ)) * (t ^ 2 *
            ((L⁻¹) ^ 2 * quadNormSq (K * G * K) g -
              2 * (L⁻¹ * ρ⁻¹) * ⟪G.toEuclideanLin v, (K * G * K).toEuclideanLin g⟫_ℝ +
              (ρ⁻¹) ^ 2 * quadNormSq (K * G * K) (G.toEuclideanLin v)))) := by
    rw [hKGKw]
    linarith
  have hmid :
      f x_k - optVal f +
          t * (-(1 / (2 * L)) * quadNormSq K g +
            (L / (2 * ρ ^ 2)) * quadNormSq K (G.toEuclideanLin v)) ≤
        f x_k - optVal f + L / (2 * ρ) * quadNormSq G v -
          t * anmRateConst f G μ L ρ x₀ x₁ * (f x_k - optVal f + L / (2 * ρ) * quadNormSq G v) := by
    linarith [hmul_t, hleft_t]
  rw [hcancel_alg] at hcancel_t1
  change f (x_k + t • -(K.toEuclideanLin w)) - optVal f +
      (L / (2 * ρ)) * (t ^ 2 * quadNormSq (K * G * K) w) ≤
    f x_k - optVal f + L / (2 * ρ) * quadNormSq G v -
      t * anmRateConst f G μ L ρ x₀ x₁ * (f x_k - optVal f + L / (2 * ρ) * quadNormSq G v)
  exact hup'.trans (hcancel_t1.trans hmid)

/-- Single-step level-pair invariance and Lyapunov contraction (Equations (58)–(63)) for `anmStep`
whenever `0 < condConst f G L ρ x₁ x₀`. -/
theorem anmStep_mem_levelPairSet_and_lyapunov_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ x₁ x_prev x_k : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hG : G.PosDef) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₁ x₀) μ L)
    (hrange : IsGradInHessianRange f) (hxi_pos : 0 < condConst f G L ρ x₁ x₀)
    (hstep : (hessianMatrix f x_k).PosDef ∨
      G.toEuclideanLin (x_k - x_prev) ∈ LinearMap.range (hessianMatrix f x_k).toEuclideanLin)
    (hpair : (x_k, x_prev) ∈ levelPairSet f G L ρ x₁ x₀) :
    (anmStep f G L ρ x_prev x_k, x_k) ∈ levelPairSet f G L ρ x₁ x₀ ∧
      f (anmStep f G L ρ x_prev x_k) - optVal f +
          (L / (2 * ρ)) * quadNormSq G (anmStep f G L ρ x_prev x_k - x_k) ≤
        (1 - anmRateConst f G μ L ρ x₀ x₁) *
          (f x_k - optVal f + (L / (2 * ρ)) * quadNormSq G (x_k - x_prev)) := by
  have hL : 0 < L := hrel.L_pos
  have hmu_pos := hrel.mu_pos
  have hx_k : x_k ∈ levelSet f G L ρ x₁ x₀ := fst_mem_levelSet_of_mem_levelPairSet hpair
  have hrate_pos : 0 < anmRateConst f G μ L ρ x₀ x₁ := by
    rw [anmRateConst_def]; positivity
  obtain ⟨xStar, hxMin⟩ := hxStar
  let d := anmStep f G L ρ x_prev x_k - x_k
  let E₁ : ℝ := f x₁ + (L / (2 * ρ)) * quadNormSq G (x₁ - x₀)
  have hpair_mem : (anmStep f G L ρ x_prev x_k, x_k) ∈ levelPairSet f G L ρ x₁ x₀ := by
    by_contra hnot
    rw [mem_levelPairSet_iff] at hpair hnot
    dsimp only at hpair hnot
    push Not at hnot
    let ψ : ℝ → ℝ :=
      fun t ↦ f (x_k + t • d) + (L / (2 * ρ)) * quadNormSq G ((x_k + t • d) - x_k)
    have hψ_eq :
        ∀ t : ℝ, ψ t = f (x_k + t • d) + (L / (2 * ρ)) * (t ^ 2 * quadNormSq G d) := by
      intro t; simp only [ψ, add_sub_cancel_left, quadNormSq_smul_right]
    have hψ_cont : Continuous ψ := by
      rw [funext hψ_eq]
      exact (hdf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).add
        (continuous_const.mul ((continuous_pow 2).mul continuous_const))
    let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ψ t ≤ E₁}
    have hψ0 : ψ 0 = f x_k := by simp [ψ]
    have hq_prev_nn : 0 ≤ (L / (2 * ρ)) * quadNormSq G (x_k - x_prev) :=
      mul_nonneg (by positivity) (quadNormSq_nonneg_of_posSemidef hG.posSemidef _)
    have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by linarith⟩⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
    let tStar : ℝ := sSup S
    have htStar_le1 : tStar ≤ 1 := csSup_le hS_ne fun _ ht ↦ ht.1.2
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hψ_cont continuous_const)
    have htStar_mem : tStar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have htStar_lt1 : tStar < 1 := by
      refine lt_of_le_of_ne htStar_le1 fun heq ↦ ?_
      have h1 := htStar_mem.2
      rw [heq] at h1
      have hψ1 : ψ 1 = f (anmStep f G L ρ x_prev x_k) +
          (L / (2 * ρ)) * quadNormSq G (anmStep f G L ρ x_prev x_k - x_k) := by
        simp only [ψ, d, one_smul, add_sub_cancel]
      linarith
    have hxtStar_mem : x_k + tStar • d ∈ levelSet f G L ρ x₁ x₀ :=
      ⟨x_k, by rw [mem_levelPairSet_iff]; exact htStar_mem.2⟩
    have hseg := anmStep_segment_bound hconv hdf hdg ⟨xStar, hxMin⟩ hG hρ hrel hrange hstep
      hx_k htStar_mem.1.1 htStar_mem.1.2 hxtStar_mem
    have hV_k_nn : 0 ≤ f x_k - optVal f + (L / (2 * ρ)) * quadNormSq G (x_k - x_prev) := by
      have := sub_nonneg.mpr (optVal_le_of_isMinOn hxMin x_k); linarith
    have hψtStar_le : ψ tStar ≤ f x_k + (L / (2 * ρ)) * quadNormSq G (x_k - x_prev) := by
      have h1 : 0 ≤ tStar * anmRateConst f G μ L ρ x₀ x₁ *
          (f x_k - optVal f + (L / (2 * ρ)) * quadNormSq G (x_k - x_prev)) :=
        mul_nonneg (mul_nonneg htStar_mem.1.1 hrate_pos.le) hV_k_nn
      dsimp only [ψ, d]
      linarith
    by_cases hstrict : f x_k + (L / (2 * ρ)) * quadNormSq G (x_k - x_prev) < E₁
    · have hψt_lt : ψ tStar < E₁ := hψtStar_le.trans_lt hstrict
      obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
        Metric.continuousAt_iff.mp (hψ_cont.continuousAt (x := tStar)) (E₁ - ψ tStar)
          (sub_pos.mpr hψt_lt)
      let t₂ := min 1 (tStar + δ / 2)
      have ht₂_gt : tStar < t₂ := lt_min htStar_lt1 (by linarith)
      have hdist : dist t₂ tStar < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂_gt)]
        have : t₂ ≤ tStar + δ / 2 := min_le_right _ _
        linarith
      have hψt₂ : ψ t₂ ≤ E₁ := by
        have habs := hδ_ball hdist
        rw [Real.dist_eq] at habs
        linarith [le_abs_self (ψ t₂ - ψ tStar)]
      have ht₂_mem : t₂ ∈ S := ⟨⟨htStar_mem.1.1.trans ht₂_gt.le, min_le_left _ _⟩, hψt₂⟩
      linarith [le_csSup hS_bdd ht₂_mem]
    · have hEqE₁ : f x_k + (L / (2 * ρ)) * quadNormSq G (x_k - x_prev) = E₁ :=
        le_antisymm hpair (not_lt.mp hstrict)
      by_cases ht0 : tStar = 0
      · have hderiv0 : HasDerivAt ψ ⟪gradient f x_k, d⟫_ℝ 0 := by
          rw [funext hψ_eq]
          have hline : HasDerivAt (fun s : ℝ ↦ x_k + s • d) d 0 :=
            (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x_k).congr_deriv (one_smul ℝ d)
          have hfd :=
            (hdf (x_k + (0 : ℝ) • d)).hasGradientAt.hasFDerivAt.comp_hasDerivAt 0 hline
          simp only [zero_smul, add_zero, InnerProductSpace.toDual_apply_apply] at hfd
          have hq2 : HasDerivAt (fun s : ℝ ↦ (L / (2 * ρ)) * (s ^ 2 * quadNormSq G d)) 0 0 := by
            have hp := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (quadNormSq G d)).const_mul
              (L / (2 * ρ))
            simpa using hp
          exact ((hfd.add hq2).congr_deriv (add_zero _)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ rfl)
        by_cases hneg : ⟪gradient f x_k, d⟫_ℝ < 0
        · have hloc : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
              t⁻¹ * (ψ t - ψ 0) < 0 := by
            simpa using (HasDerivAt.tendsto_slope_zero_right hderiv0).eventually (gt_mem_nhds hneg)
          obtain ⟨t₁, ⟨ht₁_pos, ht₁_lt1⟩, ht₁_quot⟩ :=
            (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) hloc).exists
          have hψt₁_lt : ψ t₁ < ψ 0 := by
            rw [inv_mul_eq_div, div_lt_iff₀ ht₁_pos] at ht₁_quot; linarith
          have ht₁_mem : t₁ ∈ S := ⟨⟨ht₁_pos.le, ht₁_lt1.le⟩, by linarith⟩
          linarith [le_csSup hS_bdd ht₁_mem]
        · have hge0 : 0 ≤ ⟪gradient f x_k, d⟫_ℝ := not_lt.mp hneg
          have hH_k := posSemidef_hessianMatrix hconv hdf (hdg x_k)
          have hK_pd := posDef_regInvMatrix hG hρ hH_k
          have hd_expand : ⟪gradient f x_k, d⟫_ℝ =
              -(L⁻¹ * quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k)) +
                ρ⁻¹ * ⟪G.toEuclideanLin (x_k - x_prev),
                  (regInvMatrix f G ρ x_k).toEuclideanLin (gradient f x_k)⟫_ℝ := by
            dsimp only [d]
            rw [anmStep_def, sub_sub_cancel_left, inner_neg_right, map_sub, map_smul, map_smul,
              inner_sub_right, real_inner_smul_right, real_inner_smul_right,
              inner_toEuclideanLin_comm_of_isHermitian (isHermitian_regInvMatrix hG hρ hH_k)
                (gradient f x_k) (G.toEuclideanLin (x_k - x_prev)),
              quadNormSq_def]
            ring
          by_cases hv0 : x_k - x_prev = 0
          · rw [hv0, map_zero, inner_zero_left, mul_zero, add_zero] at hd_expand
            have hg0 : gradient f x_k = 0 := by
              by_contra hg_ne
              have hq_pos := quadNormSq_pos_of_posDef hK_pd hg_ne
              have : 0 < L⁻¹ * quadNormSq (regInvMatrix f G ρ x_k) (gradient f x_k) := by
                positivity
              linarith
            have hstep_eq_xk : anmStep f G L ρ x_prev x_k = x_k := by
              simp [anmStep_def, hg0, hv0]
            rw [hstep_eq_xk, sub_self, quadNormSq_zero_right, mul_zero, add_zero] at hnot
            linarith
          · have hq_prev_pos : 0 < (L / (2 * ρ)) * quadNormSq G (x_k - x_prev) :=
              mul_pos (by positivity) (quadNormSq_pos_of_posDef hG hv0)
            have hfx_lt_E₁ : f x_k < E₁ := by linarith
            obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
              Metric.continuousAt_iff.mp (hψ_cont.continuousAt (x := 0)) (E₁ - ψ 0)
                (by rw [hψ0]; exact sub_pos.mpr hfx_lt_E₁)
            let t₂ := min 1 (δ / 2)
            have ht₂_pos : 0 < t₂ := lt_min zero_lt_one (half_pos hδ_pos)
            have hdist : dist t₂ 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_of_pos ht₂_pos]
              exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
            have hψt₂ : ψ t₂ ≤ E₁ := by
              have habs := hδ_ball hdist
              rw [Real.dist_eq] at habs
              linarith [le_abs_self (ψ t₂ - ψ 0)]
            have ht₂_mem : t₂ ∈ S := ⟨⟨ht₂_pos.le, min_le_left _ _⟩, hψt₂⟩
            linarith [le_csSup hS_bdd ht₂_mem]
      · have ht_pos : 0 < tStar := lt_of_le_of_ne htStar_mem.1.1 (Ne.symm ht0)
        by_cases hV0 : f x_k - optVal f + (L / (2 * ρ)) * quadNormSq G (x_k - x_prev) = 0
        · have hfx_opt : f x_k - optVal f = 0 := by
            have := sub_nonneg.mpr (optVal_le_of_isMinOn hxMin x_k); linarith
          have hq_prev0 : quadNormSq G (x_k - x_prev) = 0 := by
            have hdiv_pos : 0 < L / (2 * ρ) := by positivity
            have hmul0 : (L / (2 * ρ)) * quadNormSq G (x_k - x_prev) = 0 := by linarith
            exact (mul_eq_zero.mp hmul0).resolve_left hdiv_pos.ne'
          have hv0 : x_k - x_prev = 0 := (quadNormSq_eq_zero_iff_of_posDef hG).mp hq_prev0
          have hx_min : IsMinOn f Set.univ x_k := fun z _ ↦
            le_trans (by linarith [hfx_opt]) (optVal_le_of_isMinOn hxMin z)
          have hg0 : gradient f x_k = 0 := gradient_eq_zero_of_isMinOn hx_min (hdf x_k)
          have hstep_eq_xk : anmStep f G L ρ x_prev x_k = x_k := by
            simp [anmStep_def, hg0, hv0]
          rw [hstep_eq_xk, sub_self, quadNormSq_zero_right, mul_zero, add_zero] at hnot
          linarith
        · have hV_pos : 0 < f x_k - optVal f + (L / (2 * ρ)) * quadNormSq G (x_k - x_prev) :=
            lt_of_le_of_ne hV_k_nn (Ne.symm hV0)
          have hdec_pos : 0 < tStar * anmRateConst f G μ L ρ x₀ x₁ *
              (f x_k - optVal f + (L / (2 * ρ)) * quadNormSq G (x_k - x_prev)) := by
            positivity
          have hψt_lt : ψ tStar < E₁ := by
            dsimp only [ψ, d]
            linarith
          obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
            Metric.continuousAt_iff.mp (hψ_cont.continuousAt (x := tStar)) (E₁ - ψ tStar)
              (sub_pos.mpr hψt_lt)
          let t₂ := min 1 (tStar + δ / 2)
          have ht₂_gt : tStar < t₂ := lt_min htStar_lt1 (by linarith)
          have hdist : dist t₂ tStar < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂_gt)]
            have : t₂ ≤ tStar + δ / 2 := min_le_right _ _
            linarith
          have hψt₂ : ψ t₂ ≤ E₁ := by
            have habs := hδ_ball hdist
            rw [Real.dist_eq] at habs
            linarith [le_abs_self (ψ t₂ - ψ tStar)]
          have ht₂_mem : t₂ ∈ S := ⟨⟨ht_pos.le.trans ht₂_gt.le, min_le_left _ _⟩, hψt₂⟩
          linarith [le_csSup hS_bdd ht₂_mem]
  refine ⟨hpair_mem, ?_⟩
  have h1 := anmStep_segment_bound hconv hdf hdg ⟨xStar, hxMin⟩ hG hρ hrel hrange hstep hx_k
    zero_le_one le_rfl (by
      simpa only [one_smul, add_sub_cancel] using fst_mem_levelSet_of_mem_levelPairSet hpair_mem)
  rw [one_smul, add_sub_cancel, one_mul] at h1
  linarith

/-- Joint invariance of `levelPairSet f G L ρ x₁ x₀` along `anmIter` for all `k ≥ 1`. -/
theorem anmIter_mem_levelPairSet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ x₁ : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hG : G.PosDef) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₁ x₀) μ L)
    (hrange : IsGradInHessianRange f) (hxi_pos : 0 < condConst f G L ρ x₁ x₀)
    (hreg : IsAnmStepRegular f G (anmIter f G L ρ x₀ x₁)) {k : ℕ} (hk : 1 ≤ k) :
    (anmIter f G L ρ x₀ x₁ k, anmIter f G L ρ x₀ x₁ (k - 1)) ∈ levelPairSet f G L ρ x₁ x₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [zero_add, Nat.sub_self, anmIter_one, anmIter_zero, mem_levelPairSet_iff]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hstep := isAnmStepRegular_iff.mp hreg (m + 1) hm1
    have hpair_m := ih hm1
    have hsucc : anmIter f G L ρ x₀ x₁ (m + 1 + 1) =
        anmStep f G L ρ (anmIter f G L ρ x₀ x₁ (m + 1 - 1))
          (anmIter f G L ρ x₀ x₁ (m + 1)) :=
      anmIter_add_one_of_pos f G L ρ x₀ x₁ hm1
    rw [Nat.add_sub_cancel, hsucc]
    exact (anmStep_mem_levelPairSet_and_lyapunov_le hconv hdf hdg hxStar hG hρ hrel hrange hxi_pos
      hstep hpair_m).1

/-- **Theorem 2 (`\label{als:an:thm:2}`, Equation (58))**: Global linear convergence rate of the
Augmented Newton Method,
$\mathcal{V}_{k+1}(\rho) \le \left(1 - \xi \frac{\mu}{L}\right)^k \mathcal{V}_1(\rho)$ for all
$k \ge 1$. -/
theorem anmIter_lyapunovSeq_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ x₁ : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hG : G.PosDef) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₁ x₀) μ L)
    (hrange : IsGradInHessianRange f) (hxi_pos : 0 < condConst f G L ρ x₁ x₀)
    (hreg : IsAnmStepRegular f G (anmIter f G L ρ x₀ x₁)) {k : ℕ} (hk : 1 ≤ k) :
    lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) (k + 1) ≤
      (1 - anmRateConst f G μ L ρ x₀ x₁) ^ k *
        lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) 1 := by
  have hH_all : ∀ z ∈ levelSet f G L ρ x₁ x₀, (hessianMatrix f z).PosSemidef :=
    fun z _ ↦ posSemidef_hessianMatrix hconv hdf (hdg z)
  obtain ⟨_, hrate_lt1⟩ := anmRateConst_nonneg_and_lt_one hH_all hG hrel.mu_pos hrel.mu_le_L hρ
  have hbase_nn : 0 ≤ 1 - anmRateConst f G μ L ρ x₀ x₁ := sub_nonneg.mpr hrate_lt1.le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [zero_add, pow_one, lyapunovSeq_def, lyapunovSeq_def, Nat.add_sub_cancel,
      anmIter_add_one_of_pos f G L ρ x₀ x₁ le_rfl, Nat.sub_self]
    exact (anmStep_mem_levelPairSet_and_lyapunov_le hconv hdf hdg hxStar hG hρ hrel hrange hxi_pos
      (isAnmStepRegular_iff.mp hreg 1 le_rfl)
      (by rw [anmIter_one, anmIter_zero, mem_levelPairSet_iff])).2
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hm2 : 1 ≤ m + 1 + 1 := by omega
    have hpair := anmIter_mem_levelPairSet hconv hdf hdg hxStar hG hρ hrel hrange hxi_pos hreg hm2
    have hstep := isAnmStepRegular_iff.mp hreg (m + 1 + 1) hm2
    have hdec := (anmStep_mem_levelPairSet_and_lyapunov_le hconv hdf hdg hxStar hG hρ hrel hrange
      hxi_pos hstep hpair).2
    have hsucc : anmIter f G L ρ x₀ x₁ (m + 1 + 1 + 1) =
        anmStep f G L ρ (anmIter f G L ρ x₀ x₁ (m + 1 + 1 - 1))
          (anmIter f G L ρ x₀ x₁ (m + 1 + 1)) :=
      anmIter_add_one_of_pos f G L ρ x₀ x₁ hm2
    have hV_succ : lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) (m + 1 + 1 + 1) ≤
        (1 - anmRateConst f G μ L ρ x₀ x₁) *
          lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) (m + 1 + 1) := by
      rw [lyapunovSeq_def, lyapunovSeq_def, Nat.add_sub_cancel, hsucc]
      exact hdec
    calc lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) (m + 1 + 1 + 1)
        ≤ (1 - anmRateConst f G μ L ρ x₀ x₁) *
            lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) (m + 1 + 1) := hV_succ
      _ ≤ (1 - anmRateConst f G μ L ρ x₀ x₁) *
            ((1 - anmRateConst f G μ L ρ x₀ x₁) ^ (m + 1) *
              lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) 1) :=
          mul_le_mul_of_nonneg_left (ih hm1) hbase_nn
      _ = (1 - anmRateConst f G μ L ρ x₀ x₁) ^ (m + 1 + 1) *
            lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) 1 := by
          rw [pow_succ']; ring

/-- Convergence `lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) k → 0` as `k → ∞` whenever
`0 < condConst f G L ρ x₁ x₀`. -/
theorem tendsto_anmIter_lyapunovSeq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ x₁ : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hG : G.PosDef) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₁ x₀) μ L)
    (hrange : IsGradInHessianRange f) (hxi_pos : 0 < condConst f G L ρ x₁ x₀)
    (hreg : IsAnmStepRegular f G (anmIter f G L ρ x₀ x₁)) :
    Tendsto (lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁)) Filter.atTop (𝓝 0) := by
  have hH_all : ∀ z ∈ levelSet f G L ρ x₁ x₀, (hessianMatrix f z).PosSemidef :=
    fun z _ ↦ posSemidef_hessianMatrix hconv hdf (hdg z)
  obtain ⟨_, hrate_lt1⟩ := anmRateConst_nonneg_and_lt_one hH_all hG hrel.mu_pos hrel.mu_le_L hρ
  have hmu_pos := hrel.mu_pos
  have hL_pos := hrel.L_pos
  have hrate_pos : 0 < anmRateConst f G μ L ρ x₀ x₁ := by
    rw [anmRateConst_def]; positivity
  obtain ⟨xStar, hxMin⟩ := hxStar
  have hbdd := bddBelow_range_of_isMinOn hxMin
  have hgeom : Tendsto (fun k : ℕ ↦
      (1 - anmRateConst f G μ L ρ x₀ x₁) ^ (k + 1) *
        lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) 1) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hrate_lt1.le)
        (sub_lt_self 1 hrate_pos)).comp (tendsto_add_atTop_nat 1)).mul_const _
  have hshift : Tendsto (fun k : ℕ ↦ lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) (k + 2))
      Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun k ↦ lyapunovSeq_nonneg hbdd hG hL_pos.le hρ _ (k + 2))
      (fun k ↦ anmIter_lyapunovSeq_le hconv hdf hdg ⟨xStar, hxMin⟩ hG hρ hrel hrange hxi_pos hreg
        (by omega : 1 ≤ k + 1))
  exact (tendsto_add_atTop_iff_nat 2).mp hshift

/-- Objective value convergence `f (anmIter f G L ρ x₀ x₁ k) → optVal f` as `k → ∞`. -/
theorem tendsto_anmIter_optVal {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ x₁ : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hG : G.PosDef) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₁ x₀) μ L)
    (hrange : IsGradInHessianRange f) (hxi_pos : 0 < condConst f G L ρ x₁ x₀)
    (hreg : IsAnmStepRegular f G (anmIter f G L ρ x₀ x₁)) :
    Tendsto (fun k : ℕ ↦ f (anmIter f G L ρ x₀ x₁ k)) Filter.atTop (𝓝 (optVal f)) := by
  obtain ⟨xStar, hxMin⟩ := hxStar
  have hV := tendsto_anmIter_lyapunovSeq hconv hdf hdg ⟨xStar, hxMin⟩ hG hρ hrel hrange hxi_pos hreg
  have hsub : Tendsto (fun k : ℕ ↦ f (anmIter f G L ρ x₀ x₁ k) - optVal f) Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hV
      (fun k ↦ sub_nonneg.mpr (optVal_le_of_isMinOn hxMin _))
      (fun k ↦ sub_optVal_le_lyapunovSeq hG hrel.L_pos.le hρ _ k)
  simpa only [sub_add_cancel, zero_add] using hsub.add_const (optVal f)

/-- Consecutive iterate difference convergence
`anmIter f G L ρ x₀ x₁ k - anmIter f G L ρ x₀ x₁ (k - 1) → 0` as `k → ∞`. -/
theorem tendsto_anmIter_step_sub {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ x₁ : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hG : G.PosDef) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₁ x₀) μ L)
    (hrange : IsGradInHessianRange f) (hxi_pos : 0 < condConst f G L ρ x₁ x₀)
    (hreg : IsAnmStepRegular f G (anmIter f G L ρ x₀ x₁)) :
    Tendsto (fun k : ℕ ↦ anmIter f G L ρ x₀ x₁ k - anmIter f G L ρ x₀ x₁ (k - 1))
      Filter.atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact tendsto_const_nhds.congr fun k ↦ Subsingleton.elim _ _
  · obtain ⟨xStar, hxMin⟩ := hxStar
    have hbdd := bddBelow_range_of_isMinOn hxMin
    have hV :=
      tendsto_anmIter_lyapunovSeq hconv hdf hdg ⟨xStar, hxMin⟩ hG hρ hrel hrange hxi_pos hreg
    have hL := hrel.L_pos
    have hlam_pos : 0 < minEigenvalue G := minEigenvalue_pos_of_posDef hG hn
    have hden_pos : 0 < (L / (2 * ρ)) * minEigenvalue G := by positivity
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hscaled : Tendsto (fun k : ℕ ↦
        lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) k / ((L / (2 * ρ)) * minEigenvalue G))
        Filter.atTop (𝓝 0) := by
      simpa only [zero_div] using hV.div_const _
    have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt
        (lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) k / ((L / (2 * ρ)) * minEigenvalue G)))
        Filter.atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hscaled.sqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    simp only [sub_zero]
    have h1 := half_mul_div_rho_quadNormSq_le_lyapunovSeq (G := G) (L := L) (ρ := ρ) hbdd
      (anmIter f G L ρ x₀ x₁) k
    have hray := minEigenvalue_mul_norm_sq_le hG.isHermitian
      (anmIter f G L ρ x₀ x₁ k - anmIter f G L ρ x₀ x₁ (k - 1))
    have hmul : (L / (2 * ρ)) * (minEigenvalue G *
        ‖anmIter f G L ρ x₀ x₁ k - anmIter f G L ρ x₀ x₁ (k - 1)‖ ^ 2) ≤
        (L / (2 * ρ)) * quadNormSq G (anmIter f G L ρ x₀ x₁ k - anmIter f G L ρ x₀ x₁ (k - 1)) :=
      mul_le_mul_of_nonneg_left hray (by positivity)
    have hnorm_sq : ‖anmIter f G L ρ x₀ x₁ k - anmIter f G L ρ x₀ x₁ (k - 1)‖ ^ 2 ≤
        lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) k / ((L / (2 * ρ)) * minEigenvalue G) := by
      rw [le_div_iff₀ hden_pos]; linarith
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hnorm_sq)

/-- Strong iterate convergence `Tendsto (anmIter f G L ρ x₀ x₁) atTop (𝓝 xStar)` when
`hessianMatrix f` is continuous and positive definite on `levelSet f G L ρ x₁ x₀`. -/
theorem tendsto_anmIter_of_posDef {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ x₁ xStar : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hHcont : Continuous (hessianMatrix f))
    (hxMin : IsMinOn f Set.univ xStar) (hG : G.PosDef) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₁ x₀) μ L)
    (hrange : IsGradInHessianRange f)
    (hHpos : ∀ x ∈ levelSet f G L ρ x₁ x₀, (hessianMatrix f x).PosDef) :
    Tendsto (anmIter f G L ρ x₀ x₁) Filter.atTop (𝓝 xStar) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact tendsto_const_nhds.congr fun k ↦ Subsingleton.elim _ _
  · have hcomp := isCompact_levelSet hdf ⟨xStar, hxMin⟩ hG hrel.L_pos hρ hrel hHpos
    have hxi_pos := condConst_pos hn hcomp hHcont hHpos hG hρ
    have hpair_N : ∀ N : ℕ, ∀ j, 1 ≤ j → j ≤ N →
        (anmIter f G L ρ x₀ x₁ j, anmIter f G L ρ x₀ x₁ (j - 1)) ∈
          levelPairSet f G L ρ x₁ x₀ := by
      intro N
      induction N with
      | zero => intro j hj1 hj0; omega
      | succ N ihN =>
        intro j hj1 hjN
        rcases Nat.eq_or_lt_of_le hjN with rfl | hlt
        · rcases Nat.eq_or_lt_of_le hj1 with h1 | hgt1
          · rw [← h1, Nat.sub_self, anmIter_one, anmIter_zero, mem_levelPairSet_iff]
          · have hN1 : 1 ≤ N := by omega
            have hpairN := ihN N hN1 le_rfl
            have hHN : (hessianMatrix f (anmIter f G L ρ x₀ x₁ N)).PosDef :=
              hHpos _ (fst_mem_levelSet_of_mem_levelPairSet hpairN)
            have hsucc : anmIter f G L ρ x₀ x₁ (N + 1) =
                anmStep f G L ρ (anmIter f G L ρ x₀ x₁ (N - 1)) (anmIter f G L ρ x₀ x₁ N) :=
              anmIter_add_one_of_pos f G L ρ x₀ x₁ hN1
            rw [Nat.add_sub_cancel, hsucc]
            exact (anmStep_mem_levelPairSet_and_lyapunov_le hconv hdf hdg ⟨xStar, hxMin⟩ hG hρ
              hrel hrange hxi_pos (Or.inl hHN) hpairN).1
        · exact ihN j hj1 (by omega)
    have hreg_ind : IsAnmStepRegular f G (anmIter f G L ρ x₀ x₁) := fun k hk ↦
      Or.inl (hHpos _ (fst_mem_levelSet_of_mem_levelPairSet (hpair_N k k hk le_rfl)))
    have hf_lim := tendsto_anmIter_optVal hconv hdf hdg ⟨xStar, hxMin⟩ hG hρ hrel hrange hxi_pos
      hreg_ind
    have hxStar_mem : xStar ∈ levelSet f G L ρ x₁ x₀ := min_mem_levelSet hxMin
    have hg0 : gradient f xStar = 0 := gradient_eq_zero_of_isMinOn hxMin (hdf xStar)
    have hlam_pos : 0 < minEigenvalue (hessianMatrix f xStar) :=
      minEigenvalue_pos_of_posDef (hHpos xStar hxStar_mem) hn
    have hmu_pos := hrel.mu_pos
    have hden_pos : 0 < (μ / 2) * minEigenvalue (hessianMatrix f xStar) := by positivity
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun k : ℕ ↦
        (f (anmIter f G L ρ x₀ x₁ (k + 1)) - optVal f) /
          ((μ / 2) * minEigenvalue (hessianMatrix f xStar))) Filter.atTop (𝓝 0) := by
      simpa only [sub_self, zero_div] using
        (((tendsto_add_atTop_iff_nat 1).mpr hf_lim).sub_const (optVal f)).div_const _
    have hnorm_lim : Tendsto (fun k : ℕ ↦ Real.sqrt
        ((f (anmIter f G L ρ x₀ x₁ (k + 1)) - optVal f) /
          ((μ / 2) * minEigenvalue (hessianMatrix f xStar)))) Filter.atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hsq_lim.sqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_lim
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    have hxk_mem : anmIter f G L ρ x₀ x₁ (k + 1) ∈ levelSet f G L ρ x₁ x₀ :=
      fst_mem_levelSet_of_mem_levelPairSet
        (anmIter_mem_levelPairSet hconv hdf hdg ⟨xStar, hxMin⟩ hG hρ hrel hrange hxi_pos
          hreg_ind (by omega : 1 ≤ k + 1))
    have hlow := hrel.lower_bound hxk_mem hxStar_mem
    rw [hg0, inner_zero_left, add_zero, ← optVal_eq_of_isMinOn hxMin] at hlow
    have hray := minEigenvalue_mul_norm_sq_le (hHpos xStar hxStar_mem).isHermitian
      (anmIter f G L ρ x₀ x₁ (k + 1) - xStar)
    have hmul_le : (μ / 2) * (minEigenvalue (hessianMatrix f xStar) *
        ‖anmIter f G L ρ x₀ x₁ (k + 1) - xStar‖ ^ 2) ≤
        (μ / 2) * quadNormSq (hessianMatrix f xStar) (anmIter f G L ρ x₀ x₁ (k + 1) - xStar) :=
      mul_le_mul_of_nonneg_left hray (by positivity)
    have hnorm_sq : ‖anmIter f G L ρ x₀ x₁ (k + 1) - xStar‖ ^ 2 ≤
        (f (anmIter f G L ρ x₀ x₁ (k + 1)) - optVal f) /
          ((μ / 2) * minEigenvalue (hessianMatrix f xStar)) := by
      rw [le_div_iff₀ hden_pos]; linarith
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hnorm_sq)

/-! ### 2. GLM, Levenberg specializations, and concrete 2D non-vacuity witness -/

/-- Global linear convergence of the Penalty Newton Method (Theorem 1 + Lemma 3) on an
$L_2$-regularized Generalized Linear Model `glmObjective φ A α`. -/
theorem pnmIter_glmObjective_linear_rate {n m : ℕ} [NeZero m] {φ : Fin m → ℝ → ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {α u ℓ ρ : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hu : 0 ≤ u) (huℓ : u ≤ ℓ)
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (hlo : ∀ i t, u ≤ deriv (deriv (φ i)) t) (hhi : ∀ i t, deriv (deriv (φ i)) t ≤ ℓ)
    (hxMin : IsMinOn (glmObjective φ A α) Set.univ xStar)
    (hG : G.PosDef) (hρ : 0 < ρ) :
    let f := glmObjective φ A α
    let μ := glmConvexConst u ℓ A α
    let L := glmSmoothConst u ℓ A α
    (∀ k : ℕ, f (pnmIter f G L ρ x₀ (k + 1)) - optVal f ≤
      (1 - pnmRateConst f G μ L ρ x₀) ^ (k + 1) * (f x₀ - optVal f)) ∧
      (0 < n → Continuous (hessianMatrix f) →
        0 < pnmRateConst f G μ L ρ x₀ ∧
        pnmRateConst f G μ L ρ x₀ < 1 ∧
        Tendsto (pnmIter f G L ρ x₀) Filter.atTop (𝓝 xStar)) := by
  dsimp only
  let f := glmObjective φ A α
  let μ := glmConvexConst u ℓ A α
  let L := glmSmoothConst u ℓ A α
  have hconv := convexOn_glmObjective (A := A) hα hu hφ₁ hφ₂ hlo
  have hdf := differentiable_glmObjective hφ₁ A α
  have hdg := differentiable_gradient_glmObjective hφ₁ hφ₂ A α
  have hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₀ x₀) μ L :=
    (isRelSmoothConvexOn_glmObjective (A := A) hα hu huℓ hφ₁ hφ₂ hlo hhi).mono
      (Set.subset_univ _)
  have hrange := isGradInHessianRange_glmObjective (A := A) hα hu hφ₁ hφ₂ hlo
  refine ⟨fun k ↦ pnmIter_sub_optVal_le hconv hdf hdg ⟨xStar, hxMin⟩ hG hρ hrel hrange k, ?_⟩
  intro hn hHcont
  have hHpos : ∀ x ∈ levelSet f G L ρ x₀ x₀, (hessianMatrix f x).PosDef := fun x _ ↦
    posDef_hessianMatrix_glmObjective hα hu hφ₁ hφ₂ hlo x
  have hH_all : ∀ z ∈ levelSet f G L ρ x₀ x₀, (hessianMatrix f z).PosSemidef := fun z hz ↦
    (hHpos z hz).posSemidef
  have hcomp := isCompact_levelSet hdf ⟨xStar, hxMin⟩ hG hrel.L_pos hρ hrel hHpos
  have hxi_pos := condConst_pos hn hcomp hHcont hHpos hG hρ
  have hbeta_nn := pnmBetaConst_nonneg hH_all hG hρ
  have hmu_pos := hrel.mu_pos
  have hL_pos := hrel.L_pos
  have hrate_pos : 0 < pnmRateConst f G μ L ρ x₀ := by
    rw [pnmRateConst_def]; positivity
  obtain ⟨_, hrate_lt1⟩ := pnmRateConst_nonneg_and_lt_one hH_all hG hmu_pos hrel.mu_le_L hρ
  exact ⟨hrate_pos, hrate_lt1,
    tendsto_pnmIter_of_posDef hconv hdf hdg hHcont hxMin hG hρ hrel hrange hHpos⟩

/-- Global Lyapunov linear convergence of the Augmented Newton Method (Theorem 2 + Lemma 3) on an
$L_2$-regularized Generalized Linear Model `glmObjective φ A α`. -/
theorem anmIter_glmObjective_linear_rate {n m : ℕ} [NeZero m] {φ : Fin m → ℝ → ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {α u ℓ ρ : ℝ} {x₀ x₁ xStar : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hu : 0 ≤ u) (huℓ : u ≤ ℓ)
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (hlo : ∀ i t, u ≤ deriv (deriv (φ i)) t) (hhi : ∀ i t, deriv (deriv (φ i)) t ≤ ℓ)
    (hxMin : IsMinOn (glmObjective φ A α) Set.univ xStar)
    (hG : G.PosDef) (hρ : 0 < ρ) :
    let f := glmObjective φ A α
    let μ := glmConvexConst u ℓ A α
    let L := glmSmoothConst u ℓ A α
    (0 < condConst f G L ρ x₁ x₀ → ∀ {k : ℕ}, 1 ≤ k →
      lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) (k + 1) ≤
        (1 - anmRateConst f G μ L ρ x₀ x₁) ^ k *
          lyapunovSeq f G L ρ (anmIter f G L ρ x₀ x₁) 1) ∧
      (0 < n → Continuous (hessianMatrix f) →
        0 < anmRateConst f G μ L ρ x₀ x₁ ∧
        anmRateConst f G μ L ρ x₀ x₁ < 1 ∧
        Tendsto (anmIter f G L ρ x₀ x₁) Filter.atTop (𝓝 xStar)) := by
  dsimp only
  let f := glmObjective φ A α
  let μ := glmConvexConst u ℓ A α
  let L := glmSmoothConst u ℓ A α
  have hconv := convexOn_glmObjective (A := A) hα hu hφ₁ hφ₂ hlo
  have hdf := differentiable_glmObjective hφ₁ A α
  have hdg := differentiable_gradient_glmObjective hφ₁ hφ₂ A α
  have hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₁ x₀) μ L :=
    (isRelSmoothConvexOn_glmObjective (A := A) hα hu huℓ hφ₁ hφ₂ hlo hhi).mono
      (Set.subset_univ _)
  have hrange := isGradInHessianRange_glmObjective (A := A) hα hu hφ₁ hφ₂ hlo
  have hreg := isAnmStepRegular_glmObjective (A := A) hα hu hφ₁ hφ₂ hlo G
    (anmIter f G L ρ x₀ x₁)
  refine ⟨fun hxi_pos {k} hk ↦
    anmIter_lyapunovSeq_le hconv hdf hdg ⟨xStar, hxMin⟩ hG hρ hrel hrange hxi_pos hreg hk, ?_⟩
  intro hn hHcont
  have hHpos : ∀ x ∈ levelSet f G L ρ x₁ x₀, (hessianMatrix f x).PosDef := fun x _ ↦
    posDef_hessianMatrix_glmObjective hα hu hφ₁ hφ₂ hlo x
  have hH_all : ∀ z ∈ levelSet f G L ρ x₁ x₀, (hessianMatrix f z).PosSemidef := fun z hz ↦
    (hHpos z hz).posSemidef
  have hcomp := isCompact_levelSet hdf ⟨xStar, hxMin⟩ hG hrel.L_pos hρ hrel hHpos
  have hxi_pos := condConst_pos hn hcomp hHcont hHpos hG hρ
  have hmu_pos := hrel.mu_pos
  have hL_pos := hrel.L_pos
  have hrate_pos : 0 < anmRateConst f G μ L ρ x₀ x₁ := by
    rw [anmRateConst_def]; positivity
  obtain ⟨_, hrate_lt1⟩ := anmRateConst_nonneg_and_lt_one hH_all hG hmu_pos hrel.mu_le_L hρ
  exact ⟨hrate_pos, hrate_lt1,
    tendsto_anmIter_of_posDef hconv hdf hdg hHcont hxMin hG hρ hrel hrange hHpos⟩

/-- **Section 3.3 (line 590) + Theorem 1**: Setting $G = I$ in Theorem 1 yields global linear
convergence of the Levenberg iteration `pnmIter f 1 L ρ x₀`. -/
theorem levenbergIter_linear_rate {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ L ρ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f (1 : Matrix (Fin n) (Fin n) ℝ) L ρ x₀ x₀) μ L)
    (hrange : IsGradInHessianRange f) (k : ℕ) :
    f (pnmIter f (1 : Matrix (Fin n) (Fin n) ℝ) L ρ x₀ (k + 1)) - optVal f ≤
      (1 - pnmRateConst f (1 : Matrix (Fin n) (Fin n) ℝ) μ L ρ x₀) ^ (k + 1) *
        (f x₀ - optVal f) :=
  pnmIter_sub_optVal_le hconv hdf hdg hxStar Matrix.PosDef.one hρ hrel hrange k

/-- **Section 3.3 (line 590) + Theorem 2**: Setting $G = I$ in Theorem 2 yields global Lyapunov
linear convergence of the Augmented Levenberg iteration `anmIter f 1 L ρ x₀ x₁`. -/
theorem augLevenbergIter_linear_rate {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ L ρ : ℝ} {x₀ x₁ : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f (1 : Matrix (Fin n) (Fin n) ℝ) L ρ x₁ x₀) μ L)
    (hrange : IsGradInHessianRange f)
    (hxi_pos : 0 < condConst f (1 : Matrix (Fin n) (Fin n) ℝ) L ρ x₁ x₀)
    (hreg : IsAnmStepRegular f (1 : Matrix (Fin n) (Fin n) ℝ)
      (anmIter f (1 : Matrix (Fin n) (Fin n) ℝ) L ρ x₀ x₁))
    {k : ℕ} (hk : 1 ≤ k) :
    lyapunovSeq f (1 : Matrix (Fin n) (Fin n) ℝ) L ρ
        (anmIter f (1 : Matrix (Fin n) (Fin n) ℝ) L ρ x₀ x₁) (k + 1) ≤
      (1 - anmRateConst f (1 : Matrix (Fin n) (Fin n) ℝ) μ L ρ x₀ x₁) ^ k *
        lyapunovSeq f (1 : Matrix (Fin n) (Fin n) ℝ) L ρ
          (anmIter f (1 : Matrix (Fin n) (Fin n) ℝ) L ρ x₀ x₁) 1 :=
  anmIter_lyapunovSeq_le hconv hdf hdg hxStar Matrix.PosDef.one hρ hrel hrange hxi_pos hreg hk

/-- Concrete non-vacuity instantiation of Theorems 1 and 2 on the two-dimensional smoothed
hyperbolic GLM `smoothedHyperbolicGLM2D` with non-isotropic metric `G = Matrix.diagonal ![2, 1]`,
`ρ = 1`, `x₀ = WithLp.toLp 2 ![1, 1]`, and `x₁ = WithLp.toLp 2 ![1 / 2, -1 / 2]`: all standing
assumptions hold simultaneously on a genuinely non-quadratic objective with `x₀ ≠ 0`,
`gradient f x₀ ≠ 0`, `hessianMatrix f x₀ ≠ hessianMatrix f 0`, strict contraction constants
`0 < pnmRateConst < 1` and `0 < anmRateConst < 1`, global linear convergence rates, and strong
convergence of both `pnmIter` and `anmIter` to the unique global minimizer `0`. -/
theorem smoothedHyperbolicGLM2D_pnm_anm_convergence :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -2]]
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -1 / 2]
    let μ := glmConvexConst 0 1 A 1
    let L := glmSmoothConst 0 1 A 1
    x₀ ≠ 0 ∧
    gradient smoothedHyperbolicGLM2D x₀ ≠ 0 ∧
    hessianMatrix smoothedHyperbolicGLM2D x₀ ≠ hessianMatrix smoothedHyperbolicGLM2D 0 ∧
    0 < pnmRateConst smoothedHyperbolicGLM2D G μ L 1 x₀ ∧
    pnmRateConst smoothedHyperbolicGLM2D G μ L 1 x₀ < 1 ∧
    0 < anmRateConst smoothedHyperbolicGLM2D G μ L 1 x₀ x₁ ∧
    anmRateConst smoothedHyperbolicGLM2D G μ L 1 x₀ x₁ < 1 ∧
    (∀ k : ℕ,
      smoothedHyperbolicGLM2D (pnmIter smoothedHyperbolicGLM2D G L 1 x₀ (k + 1)) -
          optVal smoothedHyperbolicGLM2D ≤
        (1 - pnmRateConst smoothedHyperbolicGLM2D G μ L 1 x₀) ^ (k + 1) *
          (smoothedHyperbolicGLM2D x₀ - optVal smoothedHyperbolicGLM2D)) ∧
    Tendsto (pnmIter smoothedHyperbolicGLM2D G L 1 x₀) Filter.atTop (𝓝 0) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      lyapunovSeq smoothedHyperbolicGLM2D G L 1
          (anmIter smoothedHyperbolicGLM2D G L 1 x₀ x₁) (k + 1) ≤
        (1 - anmRateConst smoothedHyperbolicGLM2D G μ L 1 x₀ x₁) ^ k *
          lyapunovSeq smoothedHyperbolicGLM2D G L 1
            (anmIter smoothedHyperbolicGLM2D G L 1 x₀ x₁) 1) ∧
    Tendsto (anmIter smoothedHyperbolicGLM2D G L 1 x₀ x₁) Filter.atTop (𝓝 0) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -2]]
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -1 / 2]
  let μ := glmConvexConst 0 1 A 1
  let L := glmSmoothConst 0 1 A 1
  have hG : G.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  obtain ⟨hconv, hdf, hdg, _, _, _, hx₀_ne, hg₀_ne, hHpos_all, hH_nc, _, _, _, hrange, hreg⟩ :=
    smoothedHyperbolicGLM2D_assumptions G 1 0
  have hrel0 : IsRelSmoothConvexOn smoothedHyperbolicGLM2D
      (levelSet smoothedHyperbolicGLM2D G L 1 x₀ x₀) μ L :=
    isRelSmoothConvexOn_smoothedHyperbolicGLM2D.mono (Set.subset_univ _)
  have hrel1 : IsRelSmoothConvexOn smoothedHyperbolicGLM2D
      (levelSet smoothedHyperbolicGLM2D G L 1 x₁ x₀) μ L :=
    isRelSmoothConvexOn_smoothedHyperbolicGLM2D.mono (Set.subset_univ _)
  have hHpos0 : ∀ x ∈ levelSet smoothedHyperbolicGLM2D G L 1 x₀ x₀,
      (hessianMatrix smoothedHyperbolicGLM2D x).PosDef := fun x _ ↦ hHpos_all x
  have hHpos1 : ∀ x ∈ levelSet smoothedHyperbolicGLM2D G L 1 x₁ x₀,
      (hessianMatrix smoothedHyperbolicGLM2D x).PosDef := fun x _ ↦ hHpos_all x
  have hH_all0 : ∀ z ∈ levelSet smoothedHyperbolicGLM2D G L 1 x₀ x₀,
      (hessianMatrix smoothedHyperbolicGLM2D z).PosSemidef := fun z hz ↦
    (hHpos0 z hz).posSemidef
  have hH_all1 : ∀ z ∈ levelSet smoothedHyperbolicGLM2D G L 1 x₁ x₀,
      (hessianMatrix smoothedHyperbolicGLM2D z).PosSemidef := fun z hz ↦
    (hHpos1 z hz).posSemidef
  have hHcont : Continuous (hessianMatrix smoothedHyperbolicGLM2D) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hentry :
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ hessianMatrix smoothedHyperbolicGLM2D x i j) =
        fun x ↦ ((1 / 2 : ℝ) • (A * Matrix.diagonal (fun k : Fin 2 ↦
          deriv (deriv smoothedHyperbolicLoss) ⟪WithLp.toLp 2 (A.col k), x⟫_ℝ) * Aᵀ) +
          (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j := by
      ext1 x
      rw [smoothedHyperbolicGLM2D_def, hessianMatrix_glmObjective_eq_mul_diagonal
        (fun _ ↦ differentiable_smoothedHyperbolicLoss)
        (fun _ ↦ differentiable_deriv_smoothedHyperbolicLoss) A 1 x]
      norm_num
    rw [hentry]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    have hk : ∀ k : Fin 2, Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        deriv (deriv smoothedHyperbolicLoss) ⟪WithLp.toLp 2 (A.col k), x⟫_ℝ) := by
      intro k
      have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          deriv (deriv smoothedHyperbolicLoss) ⟪WithLp.toLp 2 (A.col k), x⟫_ℝ) =
          fun x ↦ (1 / Real.sqrt (1 + ⟪WithLp.toLp 2 (A.col k), x⟫_ℝ ^ 2)) ^ 3 := by
        ext1 x
        exact deriv_deriv_smoothedHyperbolicLoss _
      rw [heq]
      refine ((continuous_const.div (Continuous.sqrt ?_)
        (fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne')).pow 3)
      fun_prop
    fun_prop
  have hcomp0 := isCompact_levelSet hdf
    ⟨0, isMinOn_smoothedHyperbolicGLM2D_zero⟩ hG hrel0.L_pos zero_lt_one hrel0 hHpos0
  have hcomp1 := isCompact_levelSet hdf
    ⟨0, isMinOn_smoothedHyperbolicGLM2D_zero⟩ hG hrel1.L_pos zero_lt_one hrel1 hHpos1
  have hxi0 := condConst_pos zero_lt_two hcomp0 hHcont hHpos0 hG zero_lt_one
  have hxi1 := condConst_pos zero_lt_two hcomp1 hHcont hHpos1 hG zero_lt_one
  have hbeta0 := pnmBetaConst_nonneg hH_all0 hG zero_lt_one
  have hmu_pos := hrel0.mu_pos
  have hL_pos := hrel0.L_pos
  have hpnm_pos : 0 < pnmRateConst smoothedHyperbolicGLM2D G μ L 1 x₀ := by
    rw [pnmRateConst_def]; positivity
  obtain ⟨_, hpnm_lt1⟩ :=
    pnmRateConst_nonneg_and_lt_one hH_all0 hG hmu_pos hrel0.mu_le_L zero_lt_one
  have hanm_pos : 0 < anmRateConst smoothedHyperbolicGLM2D G μ L 1 x₀ x₁ := by
    rw [anmRateConst_def]; positivity
  obtain ⟨_, hanm_lt1⟩ :=
    anmRateConst_nonneg_and_lt_one hH_all1 hG hmu_pos hrel1.mu_le_L zero_lt_one
  refine ⟨hx₀_ne, hg₀_ne, hH_nc, hpnm_pos, hpnm_lt1, hanm_pos, hanm_lt1,
    fun k ↦ pnmIter_sub_optVal_le hconv hdf hdg
      ⟨0, isMinOn_smoothedHyperbolicGLM2D_zero⟩ hG zero_lt_one hrel0 hrange k,
    tendsto_pnmIter_of_posDef hconv hdf hdg hHcont isMinOn_smoothedHyperbolicGLM2D_zero
      hG zero_lt_one hrel0 hrange hHpos0,
    fun {k} hk ↦ anmIter_lyapunovSeq_le hconv hdf hdg
      ⟨0, isMinOn_smoothedHyperbolicGLM2D_zero⟩ hG zero_lt_one hrel1 hrange hxi1
      (hreg _) hk,
    tendsto_anmIter_of_posDef hconv hdf hdg hHcont isMinOn_smoothedHyperbolicGLM2D_zero
      hG zero_lt_one hrel1 hrange hHpos1⟩

end Papers.arxiv_2205_11033
