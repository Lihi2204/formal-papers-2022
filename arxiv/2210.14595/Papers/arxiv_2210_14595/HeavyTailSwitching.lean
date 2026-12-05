module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Lu, Yilin Mo, "Safe and Efficient
   Switching Mechanism Design for Uncertified Linear Controller", arXiv:2210.14595 (v1),
   https://arxiv.org/abs/2210.14595. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14595.HeavyTailMoments

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Heavy-Tail Switching Bounds and Polynomial Performance-Gap Decay

This module formalizes the main heavy-tail theorems and polynomial performance-gap decay corollary
of Section 4 (`extension.tex`) using the repaired fourth-moment bounds in
`Papers.«arxiv-2210.14595».HeavyTailMoments`.

## Main declarations

- `Papers.«arxiv-2210.14595».thm_moment_prob_heavytail_repaired`: uniform fourth-moment and
  fallback activation probability bounds (Theorem 5).
- `Papers.«arxiv-2210.14595».thm_gap_heavytail_repaired`: repaired heavy-tail LQ performance-gap
  bound (Theorem 6).
- `Papers.«arxiv-2210.14595».cor_heavy`: $O(t^{1/4}/M)$ decay corollary (Corollary 2).
- `Papers.«arxiv-2210.14595».exists_intended_domain_heavytail_witness`: concrete 2D witness with
  asymmetric non-Gaussian bounded-fourth-moment noise.

## Source correspondence

- `extension.tex` (`\label{thm:moment_prob_heavytail}`,
  `\label{thm:gap_heavytail}`, `\label{eq:gap_bigO_heavytail}`):
  `thm_moment_prob_heavytail_repaired`, `thm_gap_heavytail_repaired`, `cor_heavy`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2210_14595

section LocalHelpers

variable {n m : ℕ}

private lemma blockNoise_one (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    blockNoise A B K₀ w k 1 = w k := by
  rw [blockNoise_succ, blockNoise_zero, map_zero, zero_add, add_zero]

private lemma integrable_posDefVecNorm_pow_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : Matrix (Fin n) (Fin n) ℝ) {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 4 μ) :
    Integrable (fun ω ↦ posDefVecNorm P (X ω) ^ 4) μ := by
  have h4 : MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) (X ω)) 4 μ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp' hX
  simpa only [posDefVecNorm_def, ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    h4.integrable_norm_rpow (by norm_num) (by norm_num)

private lemma muTilde4_nonneg {P₀ W : Matrix (Fin n) (Fin n) ℝ} {ρ₀ μ₄ : ℝ}
    (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hμ₄ : 0 ≤ μ₄) :
    0 ≤ ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
      6 * ρ₀ * (W * P₀).trace ^ 2 / ((1 - ρ₀ ^ 2) * (1 - ρ₀)) := by
  have h1m : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀.2
  have h1m2 : 0 < 1 - ρ₀ ^ 2 := by nlinarith [hρ₀.1, hρ₀.2]
  exact add_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hμ₄) h1m2.le)
    (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hρ₀.1.le) (sq_nonneg _))
      (mul_nonneg h1m2.le h1m.le))

private lemma posDefVecNorm_pow_four_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P₀ P : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef) (hP : P.PosDef)
    {Z : Ω → EuclideanSpace ℝ (Fin n)} (hZ : MemLp Z 4 μ) {B : ℝ}
    (hB : ∫ ω, posDefVecNorm P₀ (Z ω) ^ 4 ∂μ ≤ B) :
    ∫ ω, posDefVecNorm P (Z ω) ^ 4 ∂μ ≤ posDefMatNorm P₀ P ^ 2 * B := by
  calc ∫ ω, posDefVecNorm P (Z ω) ^ 4 ∂μ
      ≤ ∫ ω, posDefMatNorm P₀ P ^ 2 * posDefVecNorm P₀ (Z ω) ^ 4 ∂μ :=
        integral_mono (integrable_posDefVecNorm_pow_four P hZ)
          ((integrable_posDefVecNorm_pow_four P₀ hZ).const_mul _) fun ω ↦
          posDefVecNorm_pow_four_le hP₀ hP.posSemidef (Z ω)
    _ = posDefMatNorm P₀ P ^ 2 * ∫ ω, posDefVecNorm P₀ (Z ω) ^ 4 ∂μ := integral_const_mul _ _
    _ ≤ posDefMatNorm P₀ P ^ 2 * B := mul_le_mul_of_nonneg_left hB (sq_nonneg _)

end LocalHelpers

section MainTheoremsAndCorollary

variable {n m : ℕ}

/-- **Repaired Theorem 5** (`extension.tex`, `\label{thm:moment_prob_heavytail}`):
without assuming distributional symmetry of the disturbances, under `HeavyTailNoiseAssumption`
and `‖K₁ - K₀‖ ≤ K_bound` (`0 < K_bound`, `0 < M`),
1. $\mathbb{E}[\|x_k\|_{P_0}^4]$ is uniformly bounded in $(k, M, t)$;
2. $\mathbb{P}(u_k \neq K_1 x_k) \le t \, \mathcal{P}_{\mathrm{repaired}}(M / \mathcal{K})$
   decays as $O(t / M^4)$. -/
theorem thm_moment_prob_heavytail_repaired
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P₀ P W : Matrix (Fin n) (Fin n) ℝ)
    (M ρ₀ ρ μ₄ K_bound : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP₀ : P₀.PosDef) (hP : P.PosDef) (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hM : 0 < M) (hK_pos : 0 < K_bound) (hK_le : ‖K₁ - K₀‖ ≤ K_bound)
    (hw : HeavyTailNoiseAssumption μ W μ₄ w) :
    let μtilde₄ := ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
      6 * ρ₀ * (W * P₀).trace ^ 2 / ((1 - ρ₀ ^ 2) * (1 - ρ₀))
    let B₄ := 16 * posDefMatNorm P P₀ ^ 2 * (posDefMatNorm P₀ P ^ 2 * μtilde₄) /
        ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) + 8 * μtilde₄
    let P_esc := fun a : ℝ ↦ 2 * ‖P⁻¹‖ ^ 2 * posDefMatNorm P₀ P ^ 2 * μtilde₄ /
      ((1 - ρ ^ (1 / 2 : ℝ)) ^ 7 * a ^ 4)
    (∀ k : ℕ,
      ∫ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 4 ∂μ ≤ B₄) ∧
    (∀ k : ℕ, μ.real {ω | switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k ≠
      Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)} ≤
      (t : ℝ) * P_esc (M / K_bound)) := by
  intro μtilde₄ B₄ P_esc
  rcases (heavyTailNoiseAssumption_iff μ W μ₄ w).mp hw with
    ⟨hw_meas, hw_indep, hw_mem4, hw_mean, hw_cov, hw_fourEq⟩
  have hw_four : ∀ s, ∫ ω, ‖w s ω‖ ^ 4 ∂μ ≤ μ₄ := fun s ↦ (hw_fourEq s).le
  have hμ₄_nn : 0 ≤ μ₄ :=
    (integral_nonneg fun ω ↦ pow_nonneg (norm_nonneg (w 0 ω)) 4).trans (hw_four 0)
  have h1mσ : 0 < 1 - ρ ^ (1 / 2 : ℝ) :=
    sub_pos.mpr (Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num))
  have hμtilde₄_nn : 0 ≤ μtilde₄ := muTilde4_nonneg hρ₀ hμ₄_nn
  have hc₄_nn : 0 ≤ posDefMatNorm P₀ P ^ 2 * μtilde₄ := mul_nonneg (sq_nonneg _) hμtilde₄_nn
  have hbn₀_four : ∀ k r : ℕ,
      ∫ ω, posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) k r) ^ 4 ∂μ ≤ μtilde₄ :=
    blockNoise_fourth_moment_le_repaired A B K₀ P₀ W ρ₀ μ₄ w hP₀ hρ₀ hdec₀ hw_meas hw_indep
      hw_mem4 hw_mean hw_cov hw_four
  have hbn_four : ∀ k r : ℕ,
      ∫ ω, posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k r) ^ 4 ∂μ ≤
        posDefMatNorm P₀ P ^ 2 * μtilde₄ := fun k r ↦
    posDefVecNorm_pow_four_integral_le hP₀ hP (memLp_blockNoise A B K₀ hw_mem4 k r) (hbn₀_four k r)
  have hw_P_four : ∀ k, ∫ ω, posDefVecNorm P (w k ω) ^ 4 ∂μ ≤
      posDefMatNorm P₀ P ^ 2 * μtilde₄ := fun k ↦ by
    simpa [blockNoise_one] using hbn_four k 1
  refine ⟨fun k ↦ switchedState_fourth_moment_bound_of_aux A B K₁ K₀ P₀ P M ρ₀ ρ
      (posDefMatNorm P₀ P ^ 2 * μtilde₄) μtilde₄ ht w hP₀ hP hρ₀ hρ hdec₀ hdec_K₁ hdec_K₀t
      hw_meas hw_indep hw_mem4 hc₄_nn hμtilde₄_nn hw_P_four (fun k ↦ hbn_four k t)
      (fun k τ _ ↦ hbn₀_four k τ) k, fun k ↦ ?_⟩
  refine measureReal_switchedInput_ne_K₁_le A B K₁ K₀ M ht (fun r ↦ ?_) k
  have hMK_pos : 0 < M / K_bound := div_pos hM hK_pos
  by_cases hPinv : ‖P⁻¹‖ = 0
  · have hempty : {ω | (∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r) ∧
        M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀)
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)‖} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _
      have h1 := (K₁ - K₀).l2_opNorm_mulVec (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)
      have h2 := norm_le_sqrt_inv_opNorm_mul_posDefVecNorm hP
        (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)
      simp only [hPinv, Real.sqrt_zero, zero_mul] at h2
      have h3 : ‖switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r‖ = 0 :=
        le_antisymm h2 (norm_nonneg _)
      rw [h3, mul_zero] at h1
      exact hM.trans_le' h1
    rw [hempty, measureReal_empty]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _))
      hμtilde₄_nn) (mul_nonneg (pow_nonneg h1mσ.le 7) (pow_nonneg hMK_pos.le 4))
  · have hPinv_pos : 0 < ‖P⁻¹‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hPinv)
    set a : ℝ := (M / K_bound) / Real.sqrt ‖P⁻¹‖
    have ha_pos : 0 < a := div_pos hMK_pos (Real.sqrt_pos.mpr hPinv_pos)
    have hsub : {ω | (∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r) ∧
          M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀)
            (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)‖} ⊆
        {ω | (∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r) ∧
          a ≤ posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)} := by
      rintro ω ⟨hex, hge⟩
      refine ⟨hex, ?_⟩
      have h1 := (K₁ - K₀).l2_opNorm_mulVec (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)
      have h2 := norm_le_sqrt_inv_opNorm_mul_posDefVecNorm hP
        (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)
      have h3 : M ≤ K_bound * (Real.sqrt ‖P⁻¹‖ *
          posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)) :=
        hge.trans (h1.trans (mul_le_mul hK_le h2 (norm_nonneg _) hK_pos.le))
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hPinv_pos), div_le_iff₀ hK_pos]
      linarith
    have hrn := renewal_state_fourth_moment_le_of_aux A B K₁ K₀ hP.posSemidef hρ hdec_K₁ ht
      hdec_K₀t M hw_meas hw_indep hw_mem4 hc₄_nn hw_P_four (fun k ↦ hbn_four k t) r
    have htail := renewal_in_tail_of_fourth_moment_le A B K₁ K₀ P M t hw_meas hw_mem4
      ha_pos r hrn
    have heq_rhs : (2 * (posDefMatNorm P₀ P ^ 2 * μtilde₄) / (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) /
        a ^ 4 = P_esc (M / K_bound) := by
      have hs4 : Real.sqrt ‖P⁻¹‖ ^ 4 = ‖P⁻¹‖ ^ 2 := by
        calc Real.sqrt ‖P⁻¹‖ ^ 4 = (Real.sqrt ‖P⁻¹‖ ^ 2) ^ 2 := by ring
          _ = ‖P⁻¹‖ ^ 2 := by rw [Real.sq_sqrt (norm_nonneg _)]
      dsimp [P_esc, a]; rw [div_pow, hs4]
      field_simp [hPinv_pos.ne', h1mσ.ne', hMK_pos.ne']
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans (htail.trans_eq heq_rhs)

/-- **Repaired Theorem 6** (`extension.tex`, `\label{thm:gap_heavytail}`):
infinite-horizon LQ performance-gap bound under `HeavyTailNoiseAssumption` without distributional
symmetry, using `thm_moment_prob_heavytail_repaired` and `lq_gap_bound`. -/
theorem thm_gap_heavytail_repaired
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q P₀ P W : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (M ρ₀ ρ μ₄ K_bound : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hQ : Q.PosDef) (hR : R.PosDef) (hP₀ : P₀.PosDef) (hP : P.PosDef)
    (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hM : 0 < M) (hK_pos : 0 < K_bound) (hK_le : ‖K₁ - K₀‖ ≤ K_bound)
    (hw : HeavyTailNoiseAssumption μ W μ₄ w) :
    let Q₁ := Q + K₁ᵀ * R * K₁
    let A₁ := A + B * K₁
    let Δ₁ := B * (K₀ - K₁)
    let Δ₂ := K₀ᵀ * R * K₀ - K₁ᵀ * R * K₁
    let C₁ := Real.sqrt ((W * P).trace * posDefMatNorm P Q₁ / (1 - ρ))
    let C₂ := inducedMatNorm Q₁ Δ₁ * Real.sqrt (posDefMatNorm P₀ Q₁) *
      ∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)
    let C₃ := ‖Δ₂‖ * ‖P₀⁻¹‖
    let μtilde₄ := ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
      6 * ρ₀ * (W * P₀).trace ^ 2 / ((1 - ρ₀ ^ 2) * (1 - ρ₀))
    let B₄ := 16 * posDefMatNorm P P₀ ^ 2 * (posDefMatNorm P₀ P ^ 2 * μtilde₄) /
        ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) + 8 * μtilde₄
    let P_esc := fun a : ℝ ↦ 2 * ‖P⁻¹‖ ^ 2 * posDefMatNorm P₀ P ^ 2 * μtilde₄ /
      ((1 - ρ ^ (1 / 2 : ℝ)) ^ 7 * a ^ 4)
    let G_tilde := (B₄ * ((t : ℝ) * P_esc (M / K_bound))) ^ (1 / 4 : ℝ)
    lqCost μ Q R
        (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
        (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) -
      lqCost μ Q R
        (fun k ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
        (fun k ω ↦ Matrix.toEuclideanLin K₁
          (linearFeedbackState A B K₁ (fun s ↦ w s ω) k)) ≤
      2 * C₁ * C₂ * G_tilde + (C₂ ^ 2 + C₃) * G_tilde ^ 2 := by
  intro Q₁ A₁ Δ₁ Δ₂ C₁ C₂ C₃ μtilde₄ B₄ P_esc G_tilde
  rcases (heavyTailNoiseAssumption_iff μ W μ₄ w).mp hw with
    ⟨hw_meas, hw_indep, hw_mem4, hw_mean, hw_cov, hw_fourEq⟩
  obtain ⟨hx_four, hF_prob⟩ := thm_moment_prob_heavytail_repaired A B K₁ K₀ P₀ P W M ρ₀ ρ μ₄
    K_bound ht w hP₀ hP hρ₀ hρ hdec₀ hdec_K₁ hdec_K₀t hM hK_pos hK_le hw
  have hμ₄_nn : 0 ≤ μ₄ :=
    (integral_nonneg fun ω ↦ pow_nonneg (norm_nonneg (w 0 ω)) 4).trans (hw_fourEq 0).le
  have h1m₀2 : 0 < 1 - ρ₀ ^ 2 := by nlinarith [hρ₀.1, hρ₀.2]
  have h1mσ : 0 < 1 - ρ ^ (1 / 2 : ℝ) :=
    sub_pos.mpr (Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num))
  have hμtilde₄_nn : 0 ≤ μtilde₄ := muTilde4_nonneg hρ₀ hμ₄_nn
  have hB₄_nn : 0 ≤ B₄ := add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hμtilde₄_nn)) (mul_nonneg h1m₀2.le (pow_nonneg
    h1mσ.le 7))) (mul_nonneg (by norm_num) hμtilde₄_nn)
  have hBesc_nn : 0 ≤ (t : ℝ) * P_esc (M / K_bound) := mul_nonneg (Nat.cast_nonneg t)
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _))
      hμtilde₄_nn) (mul_nonneg (pow_nonneg h1mσ.le 7) (pow_nonneg (div_pos hM hK_pos).le 4)))
  exact lq_gap_bound A B K₁ K₀ Q P₀ P W R M ρ B₄ ((t : ℝ) * P_esc (M / K_bound)) t w
    hQ hR hP₀ hP hρ hdec_K₁ hM.le hw_meas hw_indep hw_mem4 hw_mean hw_cov hB₄_nn hBesc_nn
    hx_four hF_prob

private lemma exists_dwell_threshold_posDef_sub (A₀ P₀ P : Matrix (Fin n) (Fin n) ℝ)
    {ρ₀ ρ : ℝ} (hP₀ : P₀.PosDef) (hP : P.PosDef) (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ)
    (hdec₀ : (ρ₀ • P₀ - A₀ᵀ * P₀ * A₀).PosDef) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, (ρ • P - (A₀ ^ t)ᵀ * P * A₀ ^ t).PosDef := by
  have hquad_pow : ∀ (t : ℕ) (v : EuclideanSpace ℝ (Fin n)),
      posDefVecNorm P₀ (Matrix.toEuclideanLin (A₀ ^ t) v) ^ 2 ≤
        ρ₀ ^ t * posDefVecNorm P₀ v ^ 2 := fun t v ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ' A₀ t, toEuclideanLin_mul_apply]
      calc posDefVecNorm P₀ (Matrix.toEuclideanLin A₀ (Matrix.toEuclideanLin (A₀ ^ t) v)) ^ 2
          ≤ ρ₀ * posDefVecNorm P₀ (Matrix.toEuclideanLin (A₀ ^ t) v) ^ 2 :=
            posDefVecNorm_toEuclideanLin_sq_le_of_posDef_sub hP₀.posSemidef hdec₀ _
        _ ≤ ρ₀ * (ρ₀ ^ t * posDefVecNorm P₀ v ^ 2) := mul_le_mul_of_nonneg_left ih hρ₀.1.le
        _ = ρ₀ ^ (t + 1) * posDefVecNorm P₀ v ^ 2 := by rw [pow_succ']; ring
  let C : ℝ := posDefMatNorm P₀ P * posDefMatNorm P P₀
  have htend : Tendsto (fun t : ℕ ↦ C * ρ₀ ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.1.le hρ₀.2).const_mul C
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 (ρ / 2) (half_pos hρ))
  refine ⟨max t₁ 1, le_max_right t₁ 1, fun t ht ↦ ?_⟩
  have hsymm : (ρ • P - (A₀ ^ t)ᵀ * P * A₀ ^ t).IsHermitian := by
    have hPT : Pᵀ = P := by simpa using hP.isHermitian.eq
    simp [Matrix.IsHermitian, hPT, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hquad_v : x ⬝ᵥ (P *ᵥ x) = posDefVecNorm P v ^ 2 :=
    (posDefVecNorm_sq_eq_dotProduct hP.posSemidef v).symm
  have hquad_Av : x ⬝ᵥ (((A₀ ^ t)ᵀ * P * A₀ ^ t) *ᵥ x) =
      posDefVecNorm P (Matrix.toEuclideanLin (A₀ ^ t) v) ^ 2 := by
    rw [posDefVecNorm_sq_eq_dotProduct hP.posSemidef]
    change x ⬝ᵥ (((A₀ ^ t)ᵀ * P * A₀ ^ t) *ᵥ x) = ((A₀ ^ t) *ᵥ x) ⬝ᵥ (P *ᵥ ((A₀ ^ t) *ᵥ x))
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  have hAt_le : posDefVecNorm P (Matrix.toEuclideanLin (A₀ ^ t) v) ^ 2 ≤
      (C * ρ₀ ^ t) * posDefVecNorm P v ^ 2 := by
    calc posDefVecNorm P (Matrix.toEuclideanLin (A₀ ^ t) v) ^ 2
        ≤ posDefMatNorm P₀ P * posDefVecNorm P₀ (Matrix.toEuclideanLin (A₀ ^ t) v) ^ 2 :=
          posDefVecNorm_sq_le_posDefMatNorm_mul hP₀ hP.posSemidef _
      _ ≤ posDefMatNorm P₀ P * (ρ₀ ^ t * posDefVecNorm P₀ v ^ 2) :=
          mul_le_mul_of_nonneg_left (hquad_pow t v) (posDefMatNorm_nonneg P₀ P)
      _ ≤ posDefMatNorm P₀ P * (ρ₀ ^ t * (posDefMatNorm P P₀ * posDefVecNorm P v ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (posDefVecNorm_sq_le_posDefMatNorm_mul hP hP₀.posSemidef v) (pow_nonneg hρ₀.1.le t))
            (posDefMatNorm_nonneg P₀ P)
      _ = (C * ρ₀ ^ t) * posDefVecNorm P v ^ 2 := by dsimp [C]; ring
  have hlt_ρ : (C * ρ₀ ^ t) * posDefVecNorm P v ^ 2 < ρ * posDefVecNorm P v ^ 2 :=
    mul_lt_mul_of_pos_right ((ht₁ t ((le_max_left t₁ 1).trans ht)).trans (half_lt_self hρ))
      (hquad_v ▸ hP.dotProduct_mulVec_pos hx)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  change 0 < ρ * (x ⬝ᵥ (P *ᵥ x)) - x ⬝ᵥ (((A₀ ^ t)ᵀ * P * A₀ ^ t) *ᵥ x)
  rw [hquad_v, hquad_Av]
  linarith

/-- **Repaired Corollary 2** (`extension.tex`, `\label{cor:heavy}`):
both an explicit uniform $O(t^{1/4}/M)$ bound for $t \ge t_0$, $M > 0$, $t^{1/4}/M \le 1$, and
the asymptotic `Asymptotics.IsBigO` sequence statement along any $(M_k, t_k)$ with
$M_k \to \infty$, $t_k \to \infty$, and $t_k^{1/4} / M_k \to 0$. -/
theorem cor_heavy
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q P₀ P W : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (ρ₀ ρ μ₄ : ℝ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hQ : Q.PosDef) (hR : R.PosDef) (hP₀ : P₀.PosDef) (hP : P.PosDef)
    (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hw : HeavyTailNoiseAssumption μ W μ₄ w) :
    (∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M : ℝ) (t : ℕ), 0 < M → t₀ ≤ t → (t : ℝ) ^ (1 / 4 : ℝ) / M ≤ 1 →
        |lqCost μ Q R
            (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
            (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) -
          lqCost μ Q R
            (fun k ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
            (fun k ω ↦ Matrix.toEuclideanLin K₁
              (linearFeedbackState A B K₁ (fun s ↦ w s ω) k))| ≤
          C * ((t : ℝ) ^ (1 / 4 : ℝ) / M)) ∧
    (∀ (M_seq : ℕ → ℝ) (t_seq : ℕ → ℕ),
      Tendsto M_seq atTop atTop → Tendsto t_seq atTop atTop →
      Tendsto (fun k ↦ (t_seq k : ℝ) ^ (1 / 4 : ℝ) / M_seq k) atTop (𝓝 0) →
      (fun k ↦ lqCost μ Q R
          (fun j ω ↦ switchedState A B K₁ K₀ (M_seq k) (t_seq k) (fun s ↦ w s ω) j)
          (fun j ω ↦ switchedInput A B K₁ K₀ (M_seq k) (t_seq k) (fun s ↦ w s ω) j) -
        lqCost μ Q R
          (fun j ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) j)
          (fun j ω ↦ Matrix.toEuclideanLin K₁
            (linearFeedbackState A B K₁ (fun s ↦ w s ω) j))) =O[atTop]
        (fun k ↦ (t_seq k : ℝ) ^ (1 / 4 : ℝ) / M_seq k)) := by
  obtain ⟨t₀, ht₀_ge, ht₀⟩ := exists_dwell_threshold_posDef_sub (A + B * K₀) P₀ P hP₀ hP hρ₀ hρ.1
    hdec₀
  rcases (heavyTailNoiseAssumption_iff μ W μ₄ w).mp hw with
    ⟨hw_meas, hw_indep, hw_mem4, hw_mean, hw_cov, hw_fourEq⟩
  let Q₁ := Q + K₁ᵀ * R * K₁
  let A₁ := A + B * K₁
  let Δ₁ := B * (K₀ - K₁)
  let Δ₂ := K₀ᵀ * R * K₀ - K₁ᵀ * R * K₁
  let C₁ := Real.sqrt ((W * P).trace * posDefMatNorm P Q₁ / (1 - ρ))
  let C₂ := inducedMatNorm Q₁ Δ₁ * Real.sqrt (posDefMatNorm P₀ Q₁) *
    ∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)
  let C₃ := ‖Δ₂‖ * ‖P₀⁻¹‖
  let K_bound : ℝ := ‖K₁ - K₀‖ + 1
  have hK_pos : 0 < K_bound := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hK_le : ‖K₁ - K₀‖ ≤ K_bound := le_add_of_nonneg_right zero_le_one
  let μtilde₄ := ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
    6 * ρ₀ * (W * P₀).trace ^ 2 / ((1 - ρ₀ ^ 2) * (1 - ρ₀))
  let B₄ := 16 * posDefMatNorm P P₀ ^ 2 * (posDefMatNorm P₀ P ^ 2 * μtilde₄) /
      ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) + 8 * μtilde₄
  let C_esc := 2 * ‖P⁻¹‖ ^ 2 * K_bound ^ 4 * posDefMatNorm P₀ P ^ 2 * μtilde₄ /
    (1 - ρ ^ (1 / 2 : ℝ)) ^ 7
  have hμ₄_nn : 0 ≤ μ₄ :=
    (integral_nonneg fun ω ↦ pow_nonneg (norm_nonneg (w 0 ω)) 4).trans (hw_fourEq 0).le
  have h1m₀2 : 0 < 1 - ρ₀ ^ 2 := by nlinarith [hρ₀.1, hρ₀.2]
  have h1mσ : 0 < 1 - ρ ^ (1 / 2 : ℝ) :=
    sub_pos.mpr (Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num))
  have hμtilde₄_nn : 0 ≤ μtilde₄ := muTilde4_nonneg hρ₀ hμ₄_nn
  have hB₄_nn : 0 ≤ B₄ := add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hμtilde₄_nn)) (mul_nonneg h1m₀2.le (pow_nonneg
    h1mσ.le 7))) (mul_nonneg (by norm_num) hμtilde₄_nn)
  have hCesc_nn : 0 ≤ C_esc := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    zero_le_two (sq_nonneg _)) (pow_nonneg hK_pos.le 4)) (sq_nonneg _)) hμtilde₄_nn)
    (pow_nonneg h1mσ.le 7)
  let D : ℝ := (B₄ * C_esc) ^ (1 / 4 : ℝ)
  have hC₁_nn : 0 ≤ C₁ := Real.sqrt_nonneg _
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (mul_nonneg (inducedMatNorm_nonneg _ _) (Real.sqrt_nonneg _))
    (tsum_nonneg fun _ ↦ inducedMatNorm_nonneg _ _)
  have hC₃_nn : 0 ≤ C₃ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let C : ℝ := 2 * C₁ * C₂ * D + (C₂ ^ 2 + C₃) * D ^ 2
  have hC_nn : 0 ≤ C := add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC₁_nn) hC₂_nn)
    (Real.rpow_nonneg (mul_nonneg hB₄_nn hCesc_nn) _))
    (mul_nonneg (add_nonneg (sq_nonneg C₂) hC₃_nn) (sq_nonneg D))
  have hbound : ∀ (M : ℝ) (t : ℕ), 0 < M → t₀ ≤ t → (t : ℝ) ^ (1 / 4 : ℝ) / M ≤ 1 →
      |lqCost μ Q R
          (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
          (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) -
        lqCost μ Q R
          (fun k ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
          (fun k ω ↦ Matrix.toEuclideanLin K₁
            (linearFeedbackState A B K₁ (fun s ↦ w s ω) k))| ≤
        C * ((t : ℝ) ^ (1 / 4 : ℝ) / M) := by
    intro M t hM ht hrat
    obtain ⟨hx_four, hF_prob⟩ := thm_moment_prob_heavytail_repaired A B K₁ K₀ P₀ P W M ρ₀ ρ μ₄
      K_bound (ht₀_ge.trans ht) w hP₀ hP hρ₀ hρ hdec₀ hdec_K₁ (ht₀ t ht) hM hK_pos hK_le hw
    let P_esc := fun a : ℝ ↦ 2 * ‖P⁻¹‖ ^ 2 * posDefMatNorm P₀ P ^ 2 * μtilde₄ /
      ((1 - ρ ^ (1 / 2 : ℝ)) ^ 7 * a ^ 4)
    have hBesc_nn : 0 ≤ (t : ℝ) * P_esc (M / K_bound) := mul_nonneg (Nat.cast_nonneg t)
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _))
        hμtilde₄_nn) (mul_nonneg (pow_nonneg h1mσ.le 7) (pow_nonneg (div_pos hM hK_pos).le 4)))
    have habs := lq_abs_gap_bound A B K₁ K₀ Q P₀ P W R M ρ B₄ ((t : ℝ) * P_esc (M / K_bound)) t w
      hQ hR hP₀ hP hρ hdec_K₁ hM.le hw_meas hw_indep hw_mem4 hw_mean hw_cov hB₄_nn hBesc_nn
      hx_four hF_prob
    set r : ℝ := (t : ℝ) ^ (1 / 4 : ℝ) / M
    have hr_nn : 0 ≤ r := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg t) _) hM.le
    have hBesc_eq : (t : ℝ) * P_esc (M / K_bound) = C_esc * ((t : ℝ) / M ^ 4) := by
      dsimp [P_esc, C_esc]; rw [div_pow]; field_simp [hM.ne', hK_pos.ne', h1mσ.ne']
    have hr4 : ((t : ℝ) / M ^ 4) ^ (1 / 4 : ℝ) = r := by
      dsimp [r]
      rw [Real.div_rpow (Nat.cast_nonneg t) (pow_nonneg hM.le 4),
        ← Real.rpow_natCast M 4, ← Real.rpow_mul hM.le]
      norm_num
    have hG_eq : (B₄ * ((t : ℝ) * P_esc (M / K_bound))) ^ (1 / 4 : ℝ) = D * r := by
      rw [hBesc_eq, ← mul_assoc, Real.mul_rpow (mul_nonneg hB₄_nn hCesc_nn)
        (div_nonneg (Nat.cast_nonneg t) (pow_nonneg hM.le 4)), hr4]
    have hr2' : (D * r) ^ 2 ≤ D ^ 2 * r := by
      have hr2 : r ^ 2 ≤ r := by simpa [sq] using mul_le_mul_of_nonneg_left hrat hr_nn
      calc (D * r) ^ 2 = D ^ 2 * r ^ 2 := by ring
        _ ≤ D ^ 2 * r := mul_le_mul_of_nonneg_left hr2 (sq_nonneg D)
    have hlin_c : 2 * C₁ * C₂ * (D * r) + (C₂ ^ 2 + C₃) * (D * r) ^ 2 ≤
        2 * C₁ * C₂ * (D * r) + (C₂ ^ 2 + C₃) * (D ^ 2 * r) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hr2' (add_nonneg (sq_nonneg C₂) hC₃_nn)) _
    have hEqC : 2 * C₁ * C₂ * (D * r) + (C₂ ^ 2 + C₃) * (D ^ 2 * r) = C * r := by
      dsimp [C]; ring
    linarith [habs, hG_eq ▸ hlin_c, hG_eq ▸ hEqC]
  refine ⟨⟨t₀, ht₀_ge, C, hC_nn, hbound⟩, fun M_seq t_seq hM_lim ht_lim hrat_lim ↦ ?_⟩
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [(tendsto_atTop.mp hM_lim 1).mono fun _ (h : 1 ≤ _) ↦ lt_of_lt_of_le zero_lt_one h,
    tendsto_atTop.mp ht_lim t₀,
    (tendsto_order.mp hrat_lim).2 1 zero_lt_one |>.mono fun _ h ↦ h.le] with k hMk htk hrk
  have hr_nn : 0 ≤ (t_seq k : ℝ) ^ (1 / 4 : ℝ) / M_seq k :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hMk.le
  simpa only [Real.norm_eq_abs, abs_of_nonneg hr_nn] using hbound (M_seq k) (t_seq k) hMk htk hrk

end MainTheoremsAndCorollary

section IntendedDomainWitness

private lemma witness_integral_fin4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : Fin 4 → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞)
    (v : Fin 4 → EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x, f x ∂(c 0 • Measure.dirac (v 0) + c 1 • Measure.dirac (v 1) +
      c 2 • Measure.dirac (v 2) + c 3 • Measure.dirac (v 3)) =
      ∑ i : Fin 4, (c i).toReal • f (v i) := by
  have hi : ∀ i : Fin 4, Integrable f (c i • Measure.dirac (v i)) := fun i ↦
    (MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure (hc i)
  rw [integral_add_measure ((hi 0).add_measure (hi 1) |>.add_measure (hi 2)) (hi 3),
    integral_add_measure ((hi 0).add_measure (hi 1)) (hi 2),
    integral_add_measure (hi 0) (hi 1),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac, Fin.sum_univ_four]

/-- Concrete 2D intended-domain witness with an unstable plant $A$, destabilizing vs. stabilizing
gains $K_0 \neq K_1$, diagonal Lyapunov certificates $P_0, P$, and i.i.d. asymmetric non-Gaussian
noise ($W = I_2$, $\mu_4 = 6$) jointly satisfying `HeavyTailNoiseAssumption` and the repaired
switching gap theorem (`thm_gap_heavytail_repaired`) and corollary (`cor_heavy`). -/
theorem exists_intended_domain_heavytail_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (K₁ K₀ : Matrix (Fin 1) (Fin 2) ℝ)
      (Q P₀ P W : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
      (M ρ₀ ρ μ₄ K_bound : ℝ) (t : ℕ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      ¬ A.IsSchurStable ∧ K₁ ≠ K₀ ∧
      Q.PosDef ∧ R.PosDef ∧ P₀.PosDef ∧ P.PosDef ∧ W.PosDef ∧
      0 < ρ₀ ∧ ρ₀ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧
      (A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀ = 0 ∧
      (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef ∧
      (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef ∧
      1 ≤ t ∧ (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef ∧
      0 < M ∧ 0 < K_bound ∧ ‖K₁ - K₀‖ ≤ K_bound ∧
      HeavyTailNoiseAssumption μ W μ₄ w ∧
      (∀ k, μ.map (-w k) ≠ μ.map (w k)) ∧
      (∀ k, ¬ HasLaw (w k) (multivariateGaussian 0 W) μ) ∧
      (let Q₁ := Q + K₁ᵀ * R * K₁
       let A₁ := A + B * K₁
       let Δ₁ := B * (K₀ - K₁)
       let Δ₂ := K₀ᵀ * R * K₀ - K₁ᵀ * R * K₁
       let C₁ := Real.sqrt ((W * P).trace * posDefMatNorm P Q₁ / (1 - ρ))
       let C₂ := inducedMatNorm Q₁ Δ₁ * Real.sqrt (posDefMatNorm P₀ Q₁) *
         ∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)
       let C₃ := ‖Δ₂‖ * ‖P₀⁻¹‖
       let μtilde₄ := ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
         6 * ρ₀ * (W * P₀).trace ^ 2 / ((1 - ρ₀ ^ 2) * (1 - ρ₀))
       let B₄ := 16 * posDefMatNorm P P₀ ^ 2 * (posDefMatNorm P₀ P ^ 2 * μtilde₄) /
           ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) + 8 * μtilde₄
       let P_esc := fun a : ℝ ↦ 2 * ‖P⁻¹‖ ^ 2 * posDefMatNorm P₀ P ^ 2 * μtilde₄ /
         ((1 - ρ ^ (1 / 2 : ℝ)) ^ 7 * a ^ 4)
       let G_tilde := (B₄ * ((t : ℝ) * P_esc (M / K_bound))) ^ (1 / 4 : ℝ)
       lqCost μ Q R
           (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
           (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) -
         lqCost μ Q R
           (fun k ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
           (fun k ω ↦ Matrix.toEuclideanLin K₁
             (linearFeedbackState A B K₁ (fun s ↦ w s ω) k)) ≤
         2 * C₁ * C₂ * G_tilde + (C₂ ^ 2 + C₃) * G_tilde ^ 2) := by
  let v : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![0, -1]]
  let c : Fin 4 → ℝ≥0∞ :=
    ![ENNReal.ofReal (1 / 6), ENNReal.ofReal (1 / 3), ENNReal.ofReal (1 / 6),
      ENNReal.ofReal (1 / 3)]
  have hc_ne : ∀ i, c i ≠ ∞ := fun i ↦ by fin_cases i <;> exact ENNReal.ofReal_ne_top
  have hc_real : (c 0).toReal = 1 / 6 ∧ (c 1).toReal = 1 / 3 ∧
      (c 2).toReal = 1 / 6 ∧ (c 3).toReal = 1 / 3 := by
    refine ⟨ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)⟩
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
    c 0 • Measure.dirac (v 0) + c 1 • Measure.dirac (v 1) +
      c 2 • Measure.dirac (v 2) + c 3 • Measure.dirac (v 3)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_eq_one]
    norm_num
  let : IsProbabilityMeasure ν := hν_prob
  let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
  let μ : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let w : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ ω k
  have hw_meas : ∀ k, Measurable (w k) := fun k ↦ measurable_pi_apply k
  have hw_indep : iIndepFun w μ := iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hw_map : ∀ k, μ.map (w k) = ν := fun k ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k
  have hv_norm : ∀ i : Fin 4, ‖v i‖ ≤ 2 := fun i ↦ by
    fin_cases i <;> simp [v, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hν_supp : ∀ᵐ x ∂ν, ‖x‖ ≤ 2 := by
    have hz : ∀ i : Fin 4, (c i • Measure.dirac (v i)) {x | ¬ ‖x‖ ≤ 2} = 0 := fun i ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply,
        Set.indicator_of_notMem (by simp [hv_norm i]),
        mul_zero]
    rw [ae_iff]
    simp only [ν, add_apply, hz, add_zero]
  have hw_mem4 : ∀ k, MemLp (w k) 4 μ := fun k ↦ by
    refine MemLp.of_bound (hw_meas k).aestronglyMeasurable 2 ?_
    rw [← ae_map_iff (hw_meas k).aemeasurable (measurableSet_le measurable_norm measurable_const),
      hw_map k]
    exact hν_supp
  have hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0 := fun k ↦ by
    have hmap := integral_map (hw_meas k).aemeasurable (aestronglyMeasurable_id (μ := μ.map (w k)))
    change ∫ x, x ∂(μ.map (w k)) = ∫ ω, w k ω ∂μ at hmap
    rw [← hmap, hw_map k, witness_integral_fin4 c hc_ne v fun x ↦ x]
    ext i
    fin_cases i <;> simp [Fin.sum_univ_four, hc_real, v] <;> norm_num
  have hw_cov : ∀ k, TauCeti.covMatrix (μ.map (w k)) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun k ↦ by
    have hsec := ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer
      ((hw_mem4 k).mono_exponent (by norm_num))
    rw [hw_mean k] at hsec
    have hcov_eq : TauCeti.covMatrix (μ.map (w k)) =
      ProbabilityTheory.secondMomentMatrix μ (w k) := by
      rw [hsec]; ext i j; simp
    rw [hcov_eq]
    ext i j
    rw [ProbabilityTheory.secondMomentMatrix_apply]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
    have hmap := integral_map (μ := μ) (hw_meas k).aemeasurable hcont.aestronglyMeasurable
    change ∫ x, x i * x j ∂(μ.map (w k)) = ∫ ω, w k ω i * w k ω j ∂μ at hmap
    rw [← hmap, hw_map k, witness_integral_fin4 c hc_ne v (fun x ↦ x i * x j)]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, hc_real, v] <;> norm_num
  have hw_four : ∀ k, ∫ ω, ‖w k ω‖ ^ 4 ∂μ = 6 := fun k ↦ by
    have hmap := integral_map (μ := μ) (hw_meas k).aemeasurable
      (continuous_norm.pow 4).aestronglyMeasurable
    change ∫ x, ‖x‖ ^ 4 ∂(μ.map (w k)) = ∫ ω, ‖w k ω‖ ^ 4 ∂μ at hmap
    rw [← hmap, hw_map k, witness_integral_fin4 c hc_ne v (fun x ↦ ‖x‖ ^ 4)]
    have hn : ∀ i : Fin 4, ‖v i‖ ^ 4 = ![16, 1, 16, 1] i := fun i ↦ by
      fin_cases i <;> simp [v, EuclideanSpace.norm_eq, Fin.sum_univ_two] <;> norm_num
    simp [Fin.sum_univ_four, hn, hc_real]
    norm_num
  have hw_assump : HeavyTailNoiseAssumption μ (1 : Matrix (Fin 2) (Fin 2) ℝ) 6 w :=
    (heavyTailNoiseAssumption_iff _ _ _ _).mpr
      ⟨hw_meas, hw_indep, hw_mem4, hw_mean, hw_cov, hw_four⟩
  have hw_asym : ∀ k, μ.map (-w k) ≠ μ.map (w k) := fun k heq ↦ by
    have hmap_neg : μ.map (-w k) = ν.map Neg.neg := by
      have hcomp : (-w k : Ω → EuclideanSpace ℝ (Fin 2)) = Neg.neg ∘ w k := rfl
      rw [hcomp, ← Measure.map_map measurable_neg (hw_meas k), hw_map k]
    have h1 := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) ↦ m {-v 0}) heq
    rw [hmap_neg, hw_map k, Measure.map_apply measurable_neg (measurableSet_singleton _),
      show (Neg.neg ⁻¹' ({-v 0} : Set (EuclideanSpace ℝ (Fin 2)))) =
        {v 0} from by ext x; simp] at h1
    have hne_pts : ∀ i : Fin 4, v i ≠ -v 0 := fun i h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
      fin_cases i <;> simp [v] at h0; norm_num at h0
    have hv01 : v 0 ≠ v 1 := fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [v] at h0; norm_num at h0
    have hv02 : v 0 ≠ v 2 := fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [v] at h0
    have hv03 : v 0 ≠ v 3 := fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [v] at h0
    have h_lhs : ν {v 0} = c 0 := by
      simp [ν, add_apply, smul_apply, hv01.symm, hv02.symm, hv03.symm]
    have h_rhs : ν {-v 0} = 0 := by
      simp [ν, add_apply, smul_apply, hne_pts 0, hne_pts 1, hne_pts 2, hne_pts 3]
    rw [h_lhs, h_rhs] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [hc_real.1, ENNReal.toReal_zero] at h2
    norm_num at h2
  have hw_nong : ∀ k, ¬ HasLaw (w k) (multivariateGaussian 0 1) μ := fun k hlaw ↦ by
    have hmap : μ.map (w k) = stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
      rw [hlaw.map_eq, multivariateGaussian]; simp [CFC.sqrt_one]
    have h_int := integral_map (μ := μ) (hw_meas k).aemeasurable
      (continuous_norm.pow 4).aestronglyMeasurable
    change ∫ x, ‖x‖ ^ 4 ∂(μ.map (w k)) = ∫ ω, ‖w k ω‖ ^ 4 ∂μ at h_int
    rw [hmap, ProbabilityTheory.integral_norm_pow_four_stdGaussian, hw_four k] at h_int
    simp at h_int
    norm_num at h_int
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 2]]
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let K₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, -3 / 2]]
  let K₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, -2]]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 6]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hA_unstab : ¬ A.IsSchurStable := fun hstab ↦ by
    have h11 := ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp
      (Matrix.isSchurStable_iff.mp hstab)) 1)) 1)
    have hpow : ∀ k : ℕ, (A ^ k) 1 0 = 0 ∧ (A ^ k) 1 1 = (2 : ℝ) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        have hA00 : A 0 0 = 0 := rfl
        have hA10 : A 1 0 = 0 := rfl
        have hA01 : A 0 1 = 1 := rfl
        have hA11 : A 1 1 = 2 := rfl
        rw [ih.1, ih.2, hA00, hA10, hA01, hA11]
        exact ⟨by ring, by ring⟩
    have h11' : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop (𝓝 ((0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1)) :=
      h11.congr fun k ↦ (hpow k).2
    have hle := ge_of_tendsto' h11' fun k ↦ (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ k)
    simp at hle; norm_num at hle
  have hK_ne : K₁ ≠ K₀ := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 1) h
    simp [K₁, K₀] at h01; norm_num at h01
  have hP₀ : P₀.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hP : P.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hA0 : A + B * K₀ = Matrix.of ![![0, 1], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K₀]
  have hA0_sq : (A + B * K₀) ^ 2 = 0 := by
    rw [sq, hA0]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hlyap₀ : (A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀ = 0 := by
    rw [hA0]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₀, Q, R, K₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hdec₀ : ((1 / 2 : ℝ) • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef := by
    have heq : (1 / 2 : ℝ) • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀) =
        Matrix.diagonal ![1 / 2, 2] := by
      rw [hA0]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [P₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    exact heq ▸ Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hdec_K₁ : ((3 / 4 : ℝ) • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef := by
    have hA1 : A + B * K₁ = Matrix.of ![![0, 1], ![0, 1 / 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K₁]; norm_num
    have heq : (3 / 4 : ℝ) • P - (A + B * K₁)ᵀ * P * (A + B * K₁) =
        Matrix.diagonal ![3 / 4, 1] := by
      rw [hA1]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    exact heq ▸ Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hdec_K₀2 : ((3 / 4 : ℝ) • P - ((A + B * K₀) ^ 2)ᵀ * P * (A + B * K₀) ^ 2).PosDef := by
    rw [hA0_sq]; simpa using hP.smul (by norm_num : (0 : ℝ) < 3 / 4)
  have hK_le : ‖K₁ - K₀‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have h0 : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (K₁ - K₀) x) 0 =
        x 1 / 2 := by
      simp [Matrix.toEuclideanLin, dotProduct, Fin.sum_univ_two, K₁, K₀]; ring
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, h0]
    have hx1 : |x 1| ≤ ‖x‖ := PiLp.norm_apply_le x 1
    rw [Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _), abs_div, abs_two]
    linarith [norm_nonneg x]
  have hgap := thm_gap_heavytail_repaired A B K₁ K₀ Q P₀ P W R 1 (1 / 2) (3 / 4) 6 1
    (by norm_num : 1 ≤ 2) w Matrix.PosDef.one Matrix.PosDef.one hP₀ hP
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hdec₀ hdec_K₁ hdec_K₀2
    one_pos one_pos hK_le hw_assump
  refine ⟨Ω, inferInstance, μ, inferInstance, A, B, K₁, K₀, Q, P₀, P, W, R, 1, 1 / 2, 3 / 4, 6,
    1, 2, w, hA_unstab, hK_ne, Matrix.PosDef.one, Matrix.PosDef.one, hP₀, hP, Matrix.PosDef.one,
    by norm_num, by norm_num, by norm_num, by norm_num, hlyap₀, hdec₀, hdec_K₁, by norm_num,
    hdec_K₀2, one_pos, one_pos, hK_le, hw_assump, hw_asym, hw_nong, hgap⟩

end IntendedDomainWitness

end Papers.arxiv_2210_14595
