module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sinha, K. G. Bakshi, "On Zero-Sum Two
   Person Perfect Information Semi-Markov Games", arXiv:2201.00179 (v2),
   https://arxiv.org/abs/2201.00179. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_00179.BlackwellInterval

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Laurent Resolvent Expansion and Multichain Gain–Bias Optimality for Finite PISMGs

This module establishes the Laurent expansion of pure discounted value vectors near $\beta = 1$
and constructs multichain gain–bias optimality certificates for finite zero-sum two-person perfect
information semi-Markov games (PISMGs), supporting our unconditional proof of Theorem 1
(`main.tex`, , lines 225–388) and Definition 3
behavioral optimality (lines 178–183 and 222–223) from Sagnik Sinha and Kushal Guha Bakshi,
*On Zero-Sum Two Person Perfect Information Semi-Markov Games* (`arXiv:2201.00179v2`):

1. **Laurent expansion of the discounted resolvent
   (`Papers.arxiv_2201_00179.FiniteSemiMarkovGame.tendsto_pureDiscountedValue_sub_laurent`,
   `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.tendsto_one_sub_smul_pureDiscountedValue`)**:
   using the Cesàro limit matrix $Q^*$ and deviation matrix $B_0$ satisfying $(I - Q) B_0 =
   I - Q^*$ and $Q^* B_0 = 0$, we expand
   $$(I - \beta Q)^{-1} = \frac{1}{1 - \beta} Q^* + B_0 (I + (1 - \beta)(B_0 - I + Q^*))^{-1}$$
   for $0 \le \beta < 1$, proving $V_{\beta}(f_0, g_0) - (1 - \beta)^{-1} g - h \to 0$ and
   $(1 - \beta) V_{\beta}(f_0, g_0) \to g$ as $\beta \uparrow 1$, where $g = Q^* r$ and
   $h = B_0 r$.
2. **Multichain gain–bias optimality certificate
   (`Papers.arxiv_2201_00179.FiniteSemiMarkovGame.exists_multichain_pure_pair`)**:
   combining the Blackwell optimal pure stationary pair $(f_0^*, g_0^*)$ from
   `exists_blackwell_pure_pair` with one-step Bellman deviation inequalities yields the normalized
   Blackwell limit $(1 - \beta) V_{\beta}(s_0) \to g(s_0)$, subharmonic/superharmonic gain
   inequalities for $g$, and differential bias potentials $\Phi = h + K g$ and $\Psi = h + K' g$
   for all states and actions.

## Main declarations

* `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.tendsto_pureDiscountedValue_sub_laurent`.
* `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.tendsto_one_sub_smul_pureDiscountedValue`.
* `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.exists_multichain_pure_pair`.

## Source correspondence

* `main.tex`:
  * Section 3, Theorem 1 (, lines 225–388) and Definition 3 behavioral optimality
    (lines 178–183, 222–223): Laurent resolvent expansion and multichain gain–bias inequalities
    for a Blackwell optimal pure stationary pair $(f_0^*, g_0^*)$ without assuming equation (256).

## Formalization notes

None in this auxiliary module; see `Papers/arxiv_2201_00179/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_00179

open Filter Finset Function Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace FiniteSemiMarkovGame

section LaurentAndGainBias

variable {S : Type*} [Fintype S]

private lemma resolvent_laurent_identity [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    let M := cesaroLimitMatrix Q
    let B₀ := cesaroDeviationMatrix Q
    let D := B₀ - (1 - M)
    IsUnit ((1 : Matrix S S ℝ) + (1 - β) • D).det ∧
    ((1 : Matrix S S ℝ) - β • Q)⁻¹ =
      (1 - β)⁻¹ • M + B₀ * ((1 : Matrix S S ℝ) + (1 - β) • D)⁻¹ := by
  intro M B₀ D
  have hMQ : M * Q = M := cesaroLimitMatrix_mul hQ
  have hQM : Q * M = M := mul_cesaroLimitMatrix hQ
  have hMM : M * M = M := cesaroLimitMatrix_mul_self hQ
  have h1Q_B0 : (1 - Q) * B₀ = 1 - M := one_sub_mul_cesaroDeviationMatrix hQ
  have hM_B0 : M * B₀ = 0 := cesaroLimitMatrix_mul_cesaroDeviationMatrix hQ
  have h1β_ne : (1 - β : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hβ₁)
  have hAunit : IsUnit ((1 : Matrix S S ℝ) - β • Q).det :=
    isUnit_one_sub_smul_stochastic hQ hβ₀ hβ₁
  have h1βQ_M : ((1 : Matrix S S ℝ) - β • Q) * M = (1 - β) • M := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hQM, sub_smul, one_smul]
  have hQ_B0_eq : Q * B₀ = B₀ - (1 - M) := by
    calc
      Q * B₀ = B₀ - (1 - Q) * B₀ := by
        rw [Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]
      _ = B₀ - (1 - M) := by rw [h1Q_B0]
  have h1βQ_B0 : ((1 : Matrix S S ℝ) - β • Q) * B₀ = (1 - M) + (1 - β) • D := by
    have hsplit : ((1 : Matrix S S ℝ) - β • Q) * B₀ =
        (1 - Q) * B₀ + (1 - β) • (Q * B₀) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
        sub_smul, one_smul]
      abel
    rw [hsplit, h1Q_B0, hQ_B0_eq]
  let E : Matrix S S ℝ := (1 - β)⁻¹ • M + B₀
  have hC : ((1 : Matrix S S ℝ) - β • Q) * E = (1 : Matrix S S ℝ) + (1 - β) • D := by
    dsimp only [E]
    rw [Matrix.mul_add, Matrix.mul_smul, h1βQ_M, smul_smul, inv_mul_cancel₀ h1β_ne, one_smul,
      h1βQ_B0]
    change M + ((1 - M) + (1 - β) • D) = 1 + (1 - β) • D
    abel
  have hEunit : IsUnit E.det := by
    rw [← isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro v₁ v₂ hv
    rw [← sub_eq_zero]
    set v := v₁ - v₂
    have hv0 : E *ᵥ v = 0 := by simp only [v, Matrix.mulVec_sub, hv, sub_self]
    have hMv : M *ᵥ v = 0 := by
      have hMw : M *ᵥ (E *ᵥ v) = (1 - β)⁻¹ • (M *ᵥ v) := by
        dsimp only [E]
        rw [Matrix.mulVec_mulVec, Matrix.mul_add, Matrix.mul_smul, hMM, hM_B0, add_zero,
          Matrix.smul_mulVec]
      rw [hv0, Matrix.mulVec_zero] at hMw
      exact smul_eq_zero.mp hMw.symm |>.resolve_left (inv_ne_zero h1β_ne)
    have hBv : B₀ *ᵥ v = 0 := by
      have hsum : (1 - β)⁻¹ • (M *ᵥ v) + B₀ *ᵥ v = E *ᵥ v := by
        dsimp only [E]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [hMv, smul_zero, zero_add, hv0] at hsum
      exact hsum
    have h1Mv : (1 - M) *ᵥ v = 0 := by
      rw [← h1Q_B0, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero]
    have hv_eq : v = M *ᵥ v + (1 - M) *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    rw [hv_eq, hMv, h1Mv, add_zero]
  have hD_unit : IsUnit ((1 : Matrix S S ℝ) + (1 - β) • D).det := by
    rw [← hC, Matrix.det_mul]
    exact hAunit.mul hEunit
  refine ⟨hD_unit, ?_⟩
  have hA_E : ((1 : Matrix S S ℝ) - β • Q) *
      (E * ((1 : Matrix S S ℝ) + (1 - β) • D)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, hC, Matrix.mul_nonsing_inv _ hD_unit]
  have hAinv : ((1 : Matrix S S ℝ) - β • Q)⁻¹ =
      E * ((1 : Matrix S S ℝ) + (1 - β) • D)⁻¹ :=
    Matrix.inv_eq_right_inv hA_E
  have hM1M : M * (1 - M) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hMM, sub_self]
  have hMD : M * D = 0 := by
    dsimp only [D]
    rw [Matrix.mul_sub, hM_B0, hM1M, sub_zero]
  have hM_Dinv : M * ((1 : Matrix S S ℝ) + (1 - β) • D)⁻¹ = M := by
    have hmul : M * ((1 : Matrix S S ℝ) + (1 - β) • D) = M := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hMD, smul_zero, add_zero]
    calc
      M * ((1 : Matrix S S ℝ) + (1 - β) • D)⁻¹
          = (M * ((1 : Matrix S S ℝ) + (1 - β) • D)) *
              ((1 : Matrix S S ℝ) + (1 - β) • D)⁻¹ := by rw [hmul]
      _ = M * (((1 : Matrix S S ℝ) + (1 - β) • D) *
              ((1 : Matrix S S ℝ) + (1 - β) • D)⁻¹) := Matrix.mul_assoc _ _ _
      _ = M := by rw [Matrix.mul_nonsing_inv _ hD_unit, Matrix.mul_one]
  rw [hAinv]
  dsimp only [E]
  rw [Matrix.add_mul, Matrix.smul_mul, hM_Dinv]

private lemma tendsto_perturb_mulVec_nhdsWithin [DecidableEq S] (D : Matrix S S ℝ) (v : S → ℝ) :
    Tendsto (fun β : ℝ ↦ ((1 : Matrix S S ℝ) + (1 - β) • D)⁻¹ *ᵥ v) (𝓝[<] 1) (𝓝 v) := by
  let K : ℝ := ∑ s : S, ∑ s' : S, |D s s'|
  have hK_nn : 0 ≤ K :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun s' _ ↦ abs_nonneg _
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let δ : ℝ := min (1 / (2 * (K + 1))) (ε / (4 * (K + 1) * (‖v‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ_pos, fun {β} _ hβ_dist ↦ ?_⟩
  have ht_abs : |1 - β| < δ := by
    rwa [Real.dist_eq, abs_sub_comm] at hβ_dist
  have htK_le : |1 - β| * K ≤ 1 / 2 := by
    have h1 : |1 - β| ≤ 1 / (2 * (K + 1)) := ht_abs.le.trans (min_le_left _ _)
    calc
      |1 - β| * K ≤ (1 / (2 * (K + 1))) * K := mul_le_mul_of_nonneg_right h1 hK_nn
      _ ≤ (1 / (2 * (K + 1))) * (K + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp
  have hmul_lt : |1 - β| * K * ‖v‖ ≤ ε / 4 := by
    have h2 : |1 - β| ≤ ε / (4 * (K + 1) * (‖v‖ + 1)) := ht_abs.le.trans (min_le_right _ _)
    calc
      |1 - β| * K * ‖v‖
          ≤ (ε / (4 * (K + 1) * (‖v‖ + 1))) * K * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hK_nn) (norm_nonneg v)
      _ ≤ (ε / (4 * (K + 1) * (‖v‖ + 1))) * (K + 1) * (‖v‖ + 1) := by
            refine mul_le_mul ?_ (by linarith) (norm_nonneg v) (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 4 := by field_simp
  have hDv_bound : ∀ w : S → ℝ, ‖D *ᵥ w‖ ≤ K * ‖w‖ := by
    intro w
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg w))]
    intro s
    rw [Real.norm_eq_abs]
    calc
      |(D *ᵥ w) s| = |∑ s' : S, D s s' * w s'| := rfl
      _ ≤ ∑ s' : S, |D s s' * w s'| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s' : S, |D s s'| * |w s'| := Finset.sum_congr rfl fun s' _ ↦ abs_mul _ _
      _ ≤ ∑ s' : S, |D s s'| * ‖w‖ := Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (Real.norm_eq_abs (w s') ▸ norm_le_pi_norm w s')
              (abs_nonneg (D s s'))
      _ = (∑ s' : S, |D s s'|) * ‖w‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ K * ‖w‖ := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun s₁ ↦ ∑ s₂ : S, |D s₁ s₂|)
              (fun s₁ _ ↦ Finset.sum_nonneg fun s₂ _ ↦ abs_nonneg (D s₁ s₂))
              (Finset.mem_univ s))
            (norm_nonneg w)
  have hunit : IsUnit ((1 : Matrix S S ℝ) + (1 - β) • D).det := by
    rw [← isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro x₁ x₂ hx
    rw [← sub_eq_zero]
    set x := x₁ - x₂
    have hx0 : ((1 : Matrix S S ℝ) + (1 - β) • D) *ᵥ x = 0 := by
      simp only [x, Matrix.mulVec_sub, hx, sub_self]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hx0
    have hx_eq : x = -((1 - β) • (D *ᵥ x)) := eq_neg_of_add_eq_zero_left hx0
    have hx_norm_eq : ‖x‖ = ‖-((1 - β) • (D *ᵥ x))‖ := congrArg norm hx_eq
    have hnorm_x : ‖x‖ ≤ (1 / 2) * ‖x‖ := calc
      ‖x‖ = ‖(1 - β) • (D *ᵥ x)‖ := by rw [hx_norm_eq, norm_neg]
      _ = |1 - β| * ‖D *ᵥ x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |1 - β| * (K * ‖x‖) := mul_le_mul_of_nonneg_left (hDv_bound x) (abs_nonneg _)
      _ = (|1 - β| * K) * ‖x‖ := by ring
      _ ≤ (1 / 2) * ‖x‖ := mul_le_mul_of_nonneg_right htK_le (norm_nonneg x)
    by_contra hne
    have : 0 < ‖x‖ := norm_pos_iff.mpr hne
    linarith
  set w := ((1 : Matrix S S ℝ) + (1 - β) • D)⁻¹ *ᵥ v
  have hw_eq : w + (1 - β) • (D *ᵥ w) = v := by
    have h1 : ((1 : Matrix S S ℝ) + (1 - β) • D) *ᵥ w = v := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    rwa [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h1
  have hsub : w - v = -((1 - β) • (D *ᵥ w)) := by
    apply eq_neg_of_add_eq_zero_left
    have : w - v + (1 - β) • (D *ᵥ w) = (w + (1 - β) • (D *ᵥ w)) - v := by abel
    rw [this, hw_eq, sub_self]
  have hw_norm : ‖w‖ ≤ 2 * ‖v‖ := by
    have htri : ‖w‖ ≤ ‖v‖ + ‖(1 - β) • (D *ᵥ w)‖ := calc
      ‖w‖ = ‖v - (1 - β) • (D *ᵥ w)‖ := by
            congr 1
            rw [← hw_eq]
            abel
      _ ≤ ‖v‖ + ‖(1 - β) • (D *ᵥ w)‖ := norm_sub_le _ _
    have hrem : ‖(1 - β) • (D *ᵥ w)‖ ≤ (1 / 2) * ‖w‖ := calc
      ‖(1 - β) • (D *ᵥ w)‖ = |1 - β| * ‖D *ᵥ w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |1 - β| * (K * ‖w‖) := mul_le_mul_of_nonneg_left (hDv_bound w) (abs_nonneg _)
      _ = (|1 - β| * K) * ‖w‖ := by ring
      _ ≤ (1 / 2) * ‖w‖ := mul_le_mul_of_nonneg_right htK_le (norm_nonneg w)
    linarith
  rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_eq_abs]
  have hle : |1 - β| * ‖D *ᵥ w‖ ≤ |1 - β| * (K * (2 * ‖v‖)) :=
    mul_le_mul_of_nonneg_left
      ((hDv_bound w).trans (mul_le_mul_of_nonneg_left hw_norm hK_nn)) (abs_nonneg _)
  have hle2 : |1 - β| * (K * (2 * ‖v‖)) = 2 * (|1 - β| * K * ‖v‖) := by ring
  have hlt_eps : 2 * (|1 - β| * K * ‖v‖) < ε := by linarith
  exact hle.trans_lt (hle2 ▸ hlt_eps)

variable {A B : S → Type*}

/-- **Laurent expansion of pure discounted value**: for any pure stationary pair $(f_0, g_0)$,
as $\beta \uparrow 1$,
$$V_{\beta}(f_0, g_0) - (1 - \beta)^{-1} Q^*(f_0, g_0) r(f_0, g_0) -
  B_0(f_0, g_0) r(f_0, g_0) \to 0.$$ -/
theorem tendsto_pureDiscountedValue_sub_laurent [DecidableEq S]
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (Γ : FiniteSemiMarkovGame S A B)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B) :
    let _ : ∀ s, DecidableEq (A s) := fun s ↦ Classical.decEq (A s)
    let _ : ∀ s, DecidableEq (B s) := fun s ↦ Classical.decEq (B s)
    let Q := Γ.transitionMatrix (PureStationaryStrategyI.toStationary f₀)
      (PureStationaryStrategyII.toStationary g₀)
    let r := Γ.stationaryReward (PureStationaryStrategyI.toStationary f₀)
      (PureStationaryStrategyII.toStationary g₀)
    let g := cesaroLimitMatrix Q *ᵥ r
    let h := cesaroDeviationMatrix Q *ᵥ r
    Tendsto (fun β : ℝ ↦ Γ.pureDiscountedValue β f₀ g₀ - (1 - β)⁻¹ • g - h)
      (𝓝[<] 1) (𝓝 0) := by
  classical
  intro _ _ Q r g h
  let M := cesaroLimitMatrix Q
  let B₀ := cesaroDeviationMatrix Q
  let D := B₀ - (1 - M)
  have hQ := Γ.isStochasticMatrix_transitionMatrix (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  have hlim_D : Tendsto (fun β : ℝ ↦ B₀ *ᵥ (((1 : Matrix S S ℝ) + (1 - β) • D)⁻¹ *ᵥ r))
      (𝓝[<] 1) (𝓝 (B₀ *ᵥ r)) := by
    have hcont : Continuous (fun w : S → ℝ ↦ B₀ *ᵥ w) :=
      continuous_pi fun s ↦ continuous_finsetSum Finset.univ fun s' _ ↦
        continuous_const.mul (continuous_apply s')
    exact hcont.continuousAt.tendsto.comp (tendsto_perturb_mulVec_nhdsWithin D r)
  have hlim_sub : Tendsto
      (fun β : ℝ ↦ B₀ *ᵥ (((1 : Matrix S S ℝ) + (1 - β) • D)⁻¹ *ᵥ r) - B₀ *ᵥ r)
      (𝓝[<] 1) (𝓝 (B₀ *ᵥ r - B₀ *ᵥ r)) :=
    hlim_D.sub_const (B₀ *ᵥ r)
  rw [sub_self] at hlim_sub
  refine hlim_sub.congr' ?_
  have hIco : Set.Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ico_mem_nhdsLT zero_lt_one
  filter_upwards [hIco] with β hβ
  have hlaur := (resolvent_laurent_identity hQ hβ.1 hβ.2).2
  have hV_eq : Γ.pureDiscountedValue β f₀ g₀ =
      (1 - β)⁻¹ • (M *ᵥ r) + B₀ *ᵥ (((1 : Matrix S S ℝ) + (1 - β) • D)⁻¹ *ᵥ r) := by
    have hpd : Γ.pureDiscountedValue β f₀ g₀ = ((1 : Matrix S S ℝ) - β • Q)⁻¹ *ᵥ r := by
      rw [pureDiscountedValue_eq_mulVec]
    rw [hpd, hlaur, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  rw [hV_eq]
  abel

/-- **Abel / Cesàro limit of pure discounted value**: for any pure stationary pair $(f_0, g_0)$,
$(1 - \beta) V_{\beta}(f_0, g_0) \to Q^*(f_0, g_0) r(f_0, g_0)$ as $\beta \uparrow 1$. -/
theorem tendsto_one_sub_smul_pureDiscountedValue [DecidableEq S]
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (Γ : FiniteSemiMarkovGame S A B)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B) :
    let _ : ∀ s, DecidableEq (A s) := fun s ↦ Classical.decEq (A s)
    let _ : ∀ s, DecidableEq (B s) := fun s ↦ Classical.decEq (B s)
    let Q := Γ.transitionMatrix (PureStationaryStrategyI.toStationary f₀)
      (PureStationaryStrategyII.toStationary g₀)
    let r := Γ.stationaryReward (PureStationaryStrategyI.toStationary f₀)
      (PureStationaryStrategyII.toStationary g₀)
    let g := cesaroLimitMatrix Q *ᵥ r
    Tendsto (fun β : ℝ ↦ (1 - β) • Γ.pureDiscountedValue β f₀ g₀) (𝓝[<] 1) (𝓝 g) := by
  classical
  intro _ _ Q r g
  let h := cesaroDeviationMatrix Q *ᵥ r
  have hlaur := Γ.tendsto_pureDiscountedValue_sub_laurent f₀ g₀
  have h1 : Tendsto (fun β : ℝ ↦ (1 - β : ℝ)) (𝓝[<] 1) (𝓝 0) := by
    have ht : Tendsto (fun β : ℝ ↦ (1 - β : ℝ)) (𝓝 (1 : ℝ)) (𝓝 (1 - 1 : ℝ)) :=
      (continuous_const.sub continuous_id).continuousAt.tendsto
    rw [sub_self] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hscale : Tendsto (fun β : ℝ ↦ (1 - β) •
      (Γ.pureDiscountedValue β f₀ g₀ - (1 - β)⁻¹ • g - h)) (𝓝[<] 1) (𝓝 0) := by
    simpa only [zero_smul] using h1.smul hlaur
  have hadd : Tendsto (fun β : ℝ ↦ (1 - β) • h) (𝓝[<] 1) (𝓝 0) := by
    simpa only [zero_smul] using h1.smul (tendsto_const_nhds (x := h))
  have htot := (hscale.add hadd).add_const g
  rw [zero_add, zero_add] at htot
  refine htot.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with β hβ
  have hne : (1 - β : ℝ) ≠ 0 := sub_ne_zero.mpr hβ.2.ne'
  simp only [smul_sub, smul_smul, mul_inv_cancel₀ hne, one_smul]
  abel

private lemma bellmanQValue_discountedValue_le_of_blackwell [DecidableEq S]
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    (Γ : FiniteSemiMarkovGame S A B) {f₀ : PureStationaryStrategyI S A}
    {g₀ : PureStationaryStrategyII S B} {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hV_eq : Γ.pureDiscountedValue β f₀ g₀ = Γ.discountedValue hβ₀ hβ₁)
    (hrow : ∀ (f' : PureStationaryStrategyI S A) (s : S),
      Γ.pureDiscountedValue β f' g₀ s ≤ Γ.discountedValue hβ₀ hβ₁ s)
    (s : S) (i : A s) :
    Γ.bellmanQValue β (Γ.discountedValue hβ₀ hβ₁) s i (g₀ s) ≤
      Γ.discountedValue hβ₀ hβ₁ s := by
  classical
  let _ : ∀ s', DecidableEq (A s') := fun s' ↦ Classical.decEq (A s')
  let _ : ∀ s', DecidableEq (B s') := fun s' ↦ Classical.decEq (B s')
  let V := Γ.discountedValue hβ₀ hβ₁
  let f' : PureStationaryStrategyI S A := Function.update f₀ s i
  let Q₀ := Γ.transitionMatrix (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  let r₀ := Γ.stationaryReward (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  have hQ₀ := Γ.isStochasticMatrix_transitionMatrix (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  have hunit₀ := isUnit_one_sub_smul_stochastic hQ₀ hβ₀ hβ₁
  have hlin₀ : ((1 : Matrix S S ℝ) - β • Q₀) *ᵥ V = r₀ := by
    have hpd : V = ((1 : Matrix S S ℝ) - β • Q₀)⁻¹ *ᵥ r₀ := by
      dsimp only [V]
      rw [← hV_eq]
      dsimp only [Q₀, r₀]
      rw [pureDiscountedValue_eq_mulVec]
    rw [hpd, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit₀, Matrix.one_mulVec]
  let V' : S → ℝ := fun s' ↦
    if s' = s then max (V s) (Γ.bellmanQValue β V s i (g₀ s)) else V s'
  by_contra hlt
  push Not at hlt
  have hV_le_V' : ∀ s', V s' ≤ V' s' := fun s' ↦ by
    dsimp only [V']
    split_ifs with hs'
    · rw [hs']
      exact le_max_left _ _
    · exact le_rfl
  have hV'_s : V' s = Γ.bellmanQValue β V s i (g₀ s) := by
    dsimp only [V']
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), max_eq_right hlt.le]
  have hle_pure : ∀ s', V' s' ≤ Γ.pureBellmanOp β f' g₀ V' s' := by
    intro s'
    by_cases hs' : s' = s
    · subst hs'
      have hupd : f' s' = i := Function.update_self s' i f₀
      rw [pureBellmanOp_apply, hupd, hV'_s, bellmanQValue_def, bellmanQValue_def]
      have hsum : ∑ t : S, Γ.transitionProb s' i (g₀ s') t * V t ≤
          ∑ t : S, Γ.transitionProb s' i (g₀ s') t * V' t :=
        Finset.sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_left (hV_le_V' t) (Γ.transitionProb_nonneg s' i (g₀ s') t)
      linarith [mul_le_mul_of_nonneg_left hsum hβ₀]
    · have hupd : f' s' = f₀ s' := Function.update_of_ne hs' i f₀
      have hs0 := congr_fun hlin₀ s'
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, sub_eq_iff_eq_add] at hs0
      have hr0 : r₀ s' = Γ.reward s' (f₀ s') (g₀ s') := by
        simpa only [r₀] using Γ.stationaryReward_pure f₀ g₀ s'
      have hQ0 : (Q₀ *ᵥ V) s' = ∑ t : S, Γ.transitionProb s' (f₀ s') (g₀ s') t * V t := by
        simp only [Q₀, mulVec, dotProduct, transitionMatrix_pure]
      rw [hr0, hQ0] at hs0
      have hV'eq : V' s' = V s' := ite_eq_right_iff.mpr fun h ↦ absurd h hs'
      rw [pureBellmanOp_apply, hupd, hV'eq, hs0, bellmanQValue_def]
      have hsum : ∑ t : S, Γ.transitionProb s' (f₀ s') (g₀ s') t * V t ≤
          ∑ t : S, Γ.transitionProb s' (f₀ s') (g₀ s') t * V' t :=
        Finset.sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_left (hV_le_V' t) (Γ.transitionProb_nonneg s' (f₀ s') (g₀ s') t)
      linarith [mul_le_mul_of_nonneg_left hsum hβ₀]
  have hres := Γ.resolvent_sub_le_of_pureBellmanOp_le hβ₀ hβ₁ f' g₀ hle_pure s
  have hrow_s := hrow f' s
  linarith [hV'_s]

private lemma le_bellmanQValue_discountedValue_of_blackwell [DecidableEq S]
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    (Γ : FiniteSemiMarkovGame S A B) {f₀ : PureStationaryStrategyI S A}
    {g₀ : PureStationaryStrategyII S B} {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hV_eq : Γ.pureDiscountedValue β f₀ g₀ = Γ.discountedValue hβ₀ hβ₁)
    (hcol : ∀ (g' : PureStationaryStrategyII S B) (s : S),
      Γ.discountedValue hβ₀ hβ₁ s ≤ Γ.pureDiscountedValue β f₀ g' s)
    (s : S) (j : B s) :
    Γ.discountedValue hβ₀ hβ₁ s ≤
      Γ.bellmanQValue β (Γ.discountedValue hβ₀ hβ₁) s (f₀ s) j := by
  classical
  let _ : ∀ s', DecidableEq (A s') := fun s' ↦ Classical.decEq (A s')
  let _ : ∀ s', DecidableEq (B s') := fun s' ↦ Classical.decEq (B s')
  let V := Γ.discountedValue hβ₀ hβ₁
  let g' : PureStationaryStrategyII S B := Function.update g₀ s j
  let Q₀ := Γ.transitionMatrix (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  let r₀ := Γ.stationaryReward (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  have hQ₀ := Γ.isStochasticMatrix_transitionMatrix (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  have hunit₀ := isUnit_one_sub_smul_stochastic hQ₀ hβ₀ hβ₁
  have hlin₀ : ((1 : Matrix S S ℝ) - β • Q₀) *ᵥ V = r₀ := by
    have hpd : V = ((1 : Matrix S S ℝ) - β • Q₀)⁻¹ *ᵥ r₀ := by
      dsimp only [V]
      rw [← hV_eq]
      dsimp only [Q₀, r₀]
      rw [pureDiscountedValue_eq_mulVec]
    rw [hpd, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit₀, Matrix.one_mulVec]
  let V' : S → ℝ := fun s' ↦
    if s' = s then min (V s) (Γ.bellmanQValue β V s (f₀ s) j) else V s'
  by_contra hlt
  push Not at hlt
  have hV'_le_V : ∀ s', V' s' ≤ V s' := fun s' ↦ by
    dsimp only [V']
    split_ifs with hs'
    · rw [hs']
      exact min_le_left _ _
    · exact le_rfl
  have hV'_s : V' s = Γ.bellmanQValue β V s (f₀ s) j := by
    dsimp only [V']
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), min_eq_right hlt.le]
  have hpure_le : ∀ s', Γ.pureBellmanOp β f₀ g' V' s' ≤ V' s' := by
    intro s'
    by_cases hs' : s' = s
    · subst hs'
      have hupd : g' s' = j := Function.update_self s' j g₀
      rw [pureBellmanOp_apply, hupd, hV'_s, bellmanQValue_def, bellmanQValue_def]
      have hsum : ∑ t : S, Γ.transitionProb s' (f₀ s') j t * V' t ≤
          ∑ t : S, Γ.transitionProb s' (f₀ s') j t * V t :=
        Finset.sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_left (hV'_le_V t) (Γ.transitionProb_nonneg s' (f₀ s') j t)
      linarith [mul_le_mul_of_nonneg_left hsum hβ₀]
    · have hupd : g' s' = g₀ s' := Function.update_of_ne hs' j g₀
      have hs0 := congr_fun hlin₀ s'
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, sub_eq_iff_eq_add] at hs0
      have hr0 : r₀ s' = Γ.reward s' (f₀ s') (g₀ s') := by
        simpa only [r₀] using Γ.stationaryReward_pure f₀ g₀ s'
      have hQ0 : (Q₀ *ᵥ V) s' = ∑ t : S, Γ.transitionProb s' (f₀ s') (g₀ s') t * V t := by
        simp only [Q₀, mulVec, dotProduct, transitionMatrix_pure]
      rw [hr0, hQ0] at hs0
      have hV'eq : V' s' = V s' := ite_eq_right_iff.mpr fun h ↦ absurd h hs'
      rw [pureBellmanOp_apply, hupd, hV'eq, hs0, bellmanQValue_def]
      have hsum : ∑ t : S, Γ.transitionProb s' (f₀ s') (g₀ s') t * V' t ≤
          ∑ t : S, Γ.transitionProb s' (f₀ s') (g₀ s') t * V t :=
        Finset.sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_left (hV'_le_V t) (Γ.transitionProb_nonneg s' (f₀ s') (g₀ s') t)
      linarith [mul_le_mul_of_nonneg_left hsum hβ₀]
  have hres := Γ.pureDiscountedValue_le_of_le_pureBellmanOp hβ₀ hβ₁ f₀ g' hpure_le s
  have hcol_s := hcol g' s
  linarith [hV'_s]

/-- **Multichain gain-bias optimality certificate**: for every finite PISMG, there exist a pure
stationary pair $(f_0^*, g_0^*)$ with Cesàro gain $g = Q^*(f_0^*, g_0^*) r(f_0^*, g_0^*)$ equal
to the Blackwell normalized limit $\lim_{\beta \uparrow 1} (1 - \beta) V_{\beta}$ and potentials
$\Phi, \Psi : S \to \mathbb{R}$ satisfying:
1. Subharmonicity/superharmonicity of $g$: $(Q g)(s, i, g_0^*(s)) \le g(s)$ and
   $g(s) \le (Q g)(s, f_0^*(s), j)$ for all $s \in S$, $i \in A(s)$, $j \in B(s)$;
2. Differential bias inequalities:
   * $r(s, i, g_0^*(s)) + \sum_{s'} q(s' \mid s, i, g_0^*(s)) \Phi(s') \le g(s) + \Phi(s)$, and
   * $g(s) + \Psi(s) \le r(s, f_0^*(s), j) + \sum_{s'} q(s' \mid s, f_0^*(s), j) \Psi(s')$. -/
theorem exists_multichain_pure_pair [DecidableEq S]
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    (Γ : FiniteSemiMarkovGame S A B) {S₁ S₂ : Finset S}
    (hPI : Γ.IsPerfectInformation S₁ S₂) :
    ∃ (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B)
      (g Φ Ψ : S → ℝ),
      (∀ s₀ : S,
        Tendsto (fun β : ℝ ↦
          if h : 0 ≤ β ∧ β < 1 then (1 - β) * Γ.discountedValue h.1 h.2 s₀ else 0)
          (𝓝[<] 1) (𝓝 (g s₀))) ∧
      (let _ : ∀ s, DecidableEq (A s) := fun s ↦ Classical.decEq (A s)
       let _ : ∀ s, DecidableEq (B s) := fun s ↦ Classical.decEq (B s)
       g = cesaroLimitMatrix (Γ.transitionMatrix (PureStationaryStrategyI.toStationary f₀)
         (PureStationaryStrategyII.toStationary g₀)) *ᵥ
           Γ.stationaryReward (PureStationaryStrategyI.toStationary f₀)
             (PureStationaryStrategyII.toStationary g₀)) ∧
      (∀ (s : S) (i : A s),
        (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s' ≤ g s) ∧
        (Γ.reward s i (g₀ s) +
          ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * Φ s' ≤ g s + Φ s)) ∧
      (∀ (s : S) (j : B s),
        (g s ≤ ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * g s') ∧
        (g s + Ψ s ≤
          Γ.reward s (f₀ s) j +
          ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * Ψ s')) := by
  classical
  let _ : ∀ s, DecidableEq (A s) := fun s ↦ Classical.decEq (A s)
  let _ : ∀ s, DecidableEq (B s) := fun s ↦ Classical.decEq (B s)
  obtain ⟨f₀, g₀, β₀, hβ₀, hβ₁, hblack⟩ := Γ.exists_blackwell_pure_pair hPI
  let f₀s := f₀.toStationary
  let g₀s := g₀.toStationary
  let Q := Γ.transitionMatrix f₀s g₀s
  let r := Γ.stationaryReward f₀s g₀s
  let g := cesaroLimitMatrix Q *ᵥ r
  let h := cesaroDeviationMatrix Q *ᵥ r
  have hlaur := Γ.tendsto_pureDiscountedValue_sub_laurent f₀ g₀
  have hlim_V : Tendsto (fun β : ℝ ↦ (1 - β) • Γ.pureDiscountedValue β f₀ g₀)
      (𝓝[<] 1) (𝓝 g) := Γ.tendsto_one_sub_smul_pureDiscountedValue f₀ g₀
  have hIco : Set.Ico β₀ 1 ∈ 𝓝[<] (1 : ℝ) := Ico_mem_nhdsLT hβ₁
  have hblack_lim : ∀ s₀ : S,
      Tendsto (fun β : ℝ ↦
        if h : 0 ≤ β ∧ β < 1 then (1 - β) * Γ.discountedValue h.1 h.2 s₀ else 0)
        (𝓝[<] 1) (𝓝 (g s₀)) := by
    intro s₀
    refine ((continuous_apply s₀).continuousAt.tendsto.comp hlim_V).congr' ?_
    filter_upwards [hIco] with β hβ
    have hβ_ge0 : 0 ≤ β := hβ₀.trans hβ.1
    split_ifs with hnot
    · dsimp only [Function.comp_apply]
      rw [Pi.smul_apply, smul_eq_mul, (hblack hnot.1 hnot.2 hβ.1).1]
    · exact absurd ⟨hβ_ge0, hβ.2⟩ hnot
  have h1 : Tendsto (fun β : ℝ ↦ (1 - β : ℝ)) (𝓝[<] 1) (𝓝 0) := by
    have ht : Tendsto (fun β : ℝ ↦ (1 - β : ℝ)) (𝓝 (1 : ℝ)) (𝓝 (1 - 1 : ℝ)) :=
      (continuous_const.sub continuous_id).continuousAt.tendsto
    rw [sub_self] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hβ1 : Tendsto (fun β : ℝ ↦ β) (𝓝[<] 1) (𝓝 (1 : ℝ)) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hbell_row : ∀ (s : S) (i : A s),
      ∀ᶠ β in 𝓝[<] (1 : ℝ),
        Γ.reward s i (g₀ s) +
          β * ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * Γ.pureDiscountedValue β f₀ g₀ s' ≤
        Γ.pureDiscountedValue β f₀ g₀ s := by
    intro s i
    filter_upwards [hIco] with β hβ
    have hβ_ge0 : 0 ≤ β := hβ₀.trans hβ.1
    obtain ⟨hV_eq, hrow, _⟩ := hblack hβ_ge0 hβ.2 hβ.1
    have hle := Γ.bellmanQValue_discountedValue_le_of_blackwell hβ_ge0 hβ.2 hV_eq hrow s i
    rwa [← hV_eq, bellmanQValue_def] at hle
  have hbell_col : ∀ (s : S) (j : B s),
      ∀ᶠ β in 𝓝[<] (1 : ℝ),
        Γ.pureDiscountedValue β f₀ g₀ s ≤
        Γ.reward s (f₀ s) j +
          β * ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * Γ.pureDiscountedValue β f₀ g₀ s' := by
    intro s j
    filter_upwards [hIco] with β hβ
    have hβ_ge0 : 0 ≤ β := hβ₀.trans hβ.1
    obtain ⟨hV_eq, _, hcol⟩ := hblack hβ_ge0 hβ.2 hβ.1
    have hle := Γ.le_bellmanQValue_discountedValue_of_blackwell hβ_ge0 hβ.2 hV_eq hcol s j
    rwa [← hV_eq, bellmanQValue_def] at hle
  have hgain_row : ∀ (s : S) (i : A s),
      ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s' ≤ g s := by
    intro s i
    have hLHS : Tendsto
        (fun β : ℝ ↦ (1 - β) * (Γ.reward s i (g₀ s) +
          β * ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * Γ.pureDiscountedValue β f₀ g₀ s'))
        (𝓝[<] 1) (𝓝 (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s')) := by
      have hr0 : Tendsto (fun β : ℝ ↦ (1 - β) * Γ.reward s i (g₀ s)) (𝓝[<] 1) (𝓝 0) := by
        simpa only [zero_mul] using h1.mul_const (Γ.reward s i (g₀ s))
      have hsum_lim : Tendsto
          (fun β : ℝ ↦ ∑ s' : S, Γ.transitionProb s i (g₀ s) s' *
            ((1 - β) * Γ.pureDiscountedValue β f₀ g₀ s'))
          (𝓝[<] 1) (𝓝 (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s')) :=
        tendsto_finsetSum Finset.univ fun s' _ ↦
          tendsto_const_nhds.mul ((continuous_apply s').continuousAt.tendsto.comp hlim_V)
      have hprod := hr0.add (hβ1.mul hsum_lim)
      rw [zero_add, one_mul] at hprod
      refine hprod.congr fun β ↦ ?_
      calc
        (1 - β) * Γ.reward s i (g₀ s) +
            β * ∑ s' : S, Γ.transitionProb s i (g₀ s) s' *
              ((1 - β) * Γ.pureDiscountedValue β f₀ g₀ s')
          = (1 - β) * Γ.reward s i (g₀ s) +
            (1 - β) * (β * ∑ s' : S,
              Γ.transitionProb s i (g₀ s) s' * Γ.pureDiscountedValue β f₀ g₀ s') := by
              simp_rw [Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun s' _ ↦ by ring
        _ = (1 - β) * (Γ.reward s i (g₀ s) +
            β * ∑ s' : S, Γ.transitionProb s i (g₀ s) s' *
              Γ.pureDiscountedValue β f₀ g₀ s') := by
              rw [← mul_add]
    have hRHS : Tendsto (fun β : ℝ ↦ (1 - β) * Γ.pureDiscountedValue β f₀ g₀ s)
        (𝓝[<] 1) (𝓝 (g s)) :=
      (continuous_apply s).continuousAt.tendsto.comp hlim_V
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [hbell_row s i, Ico_mem_nhdsLT hβ₁] with β hle hβ
    exact mul_le_mul_of_nonneg_left hle (sub_pos.mpr hβ.2).le
  have hgain_col : ∀ (s : S) (j : B s),
      g s ≤ ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * g s' := by
    intro s j
    have hLHS : Tendsto (fun β : ℝ ↦ (1 - β) * Γ.pureDiscountedValue β f₀ g₀ s)
        (𝓝[<] 1) (𝓝 (g s)) :=
      (continuous_apply s).continuousAt.tendsto.comp hlim_V
    have hRHS : Tendsto
        (fun β : ℝ ↦ (1 - β) * (Γ.reward s (f₀ s) j +
          β * ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * Γ.pureDiscountedValue β f₀ g₀ s'))
        (𝓝[<] 1) (𝓝 (∑ s' : S, Γ.transitionProb s (f₀ s) j s' * g s')) := by
      have hr0 : Tendsto (fun β : ℝ ↦ (1 - β) * Γ.reward s (f₀ s) j) (𝓝[<] 1) (𝓝 0) := by
        simpa only [zero_mul] using h1.mul_const (Γ.reward s (f₀ s) j)
      have hsum_lim : Tendsto
          (fun β : ℝ ↦ ∑ s' : S, Γ.transitionProb s (f₀ s) j s' *
            ((1 - β) * Γ.pureDiscountedValue β f₀ g₀ s'))
          (𝓝[<] 1) (𝓝 (∑ s' : S, Γ.transitionProb s (f₀ s) j s' * g s')) :=
        tendsto_finsetSum Finset.univ fun s' _ ↦
          tendsto_const_nhds.mul ((continuous_apply s').continuousAt.tendsto.comp hlim_V)
      have hprod := hr0.add (hβ1.mul hsum_lim)
      rw [zero_add, one_mul] at hprod
      refine hprod.congr fun β ↦ ?_
      calc
        (1 - β) * Γ.reward s (f₀ s) j +
            β * ∑ s' : S, Γ.transitionProb s (f₀ s) j s' *
              ((1 - β) * Γ.pureDiscountedValue β f₀ g₀ s')
          = (1 - β) * Γ.reward s (f₀ s) j +
            (1 - β) * (β * ∑ s' : S,
              Γ.transitionProb s (f₀ s) j s' * Γ.pureDiscountedValue β f₀ g₀ s') := by
              simp_rw [Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun s' _ ↦ by ring
        _ = (1 - β) * (Γ.reward s (f₀ s) j +
            β * ∑ s' : S, Γ.transitionProb s (f₀ s) j s' *
              Γ.pureDiscountedValue β f₀ g₀ s') := by
              rw [← mul_add]
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [hbell_col s j, Ico_mem_nhdsLT hβ₁] with β hle hβ
    exact mul_le_mul_of_nonneg_left hle (sub_pos.mpr hβ.2).le
  let err : S → ℝ → ℝ := fun s' β ↦ Γ.pureDiscountedValue β f₀ g₀ s' - (1 - β)⁻¹ * g s' - h s'
  have herr_tend : ∀ s', Tendsto (err s') (𝓝[<] 1) (𝓝 0) := fun s' ↦ by
    change Tendsto (fun β ↦ (Γ.pureDiscountedValue β f₀ g₀ - (1 - β)⁻¹ • g - h) s')
      (𝓝[<] 1) (𝓝 0)
    exact (continuous_apply s').continuousAt.tendsto.comp hlaur
  let diffRow : ∀ s : S, A s → ℝ := fun s i ↦
    g s - ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s'
  have hdiffRow_nn : ∀ s i, 0 ≤ diffRow s i := fun s i ↦ sub_nonneg.mpr (hgain_row s i)
  let slackRow : ∀ s : S, A s → ℝ := fun s i ↦
    Γ.reward s i (g₀ s) + ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * h s' - (g s + h s)
  have hslackRow_le : ∀ s i, diffRow s i = 0 → slackRow s i ≤ 0 := by
    intro s i hdz
    have hsplit : ∀ β : ℝ, β ∈ Set.Ico β₀ 1 →
        (Γ.reward s i (g₀ s) +
          β * ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * Γ.pureDiscountedValue β f₀ g₀ s') -
          Γ.pureDiscountedValue β f₀ g₀ s =
        slackRow s i + (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s') -
          (1 - β) * (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * h s') +
          β * (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * err s' β) - err s β -
          (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s') := by
      intro β hβ
      have hne : (1 - β : ℝ) ≠ 0 := sub_ne_zero.mpr hβ.2.ne'
      have hV_id : ∀ s', Γ.pureDiscountedValue β f₀ g₀ s' =
          (1 - β)⁻¹ * g s' + h s' + err s' β := fun s' ↦ by
        simp only [err]; ring
      have hgs_eq : g s = ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s' := by
        dsimp only [diffRow] at hdz; linarith
      simp_rw [hV_id]
      have hsum_split :
          ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * ((1 - β)⁻¹ * g s' + h s' + err s' β) =
            (1 - β)⁻¹ * (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s') +
              (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * h s') +
              (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * err s' β) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 2
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s' _ ↦ by ring
      rw [hsum_split, ← hgs_eq]
      dsimp only [slackRow]
      have hβ_cancel : β * (1 - β)⁻¹ * g s - (1 - β)⁻¹ * g s = -g s := calc
        β * (1 - β)⁻¹ * g s - (1 - β)⁻¹ * g s = (-(1 - β) * (1 - β)⁻¹) * g s := by ring
        _ = -1 * g s := by rw [neg_mul, mul_inv_cancel₀ hne]
        _ = -g s := by ring
      linear_combination hβ_cancel
    have hlim_rhs : Tendsto (fun β : ℝ ↦
        slackRow s i + (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s') -
          (1 - β) * (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * h s') +
          β * (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * err s' β) - err s β -
          (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s'))
        (𝓝[<] 1) (𝓝 (slackRow s i)) := by
      have h2 := h1.mul_const (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * h s')
      have h3 := hβ1.mul (tendsto_finsetSum Finset.univ fun s' _ ↦
        (tendsto_const_nhds (x := Γ.transitionProb s i (g₀ s) s')).mul (herr_tend s'))
      have h4 := herr_tend s
      simp only [zero_mul, mul_zero, Finset.sum_const_zero] at h2 h3
      have hcomb := ((((tendsto_const_nhds
        (x := slackRow s i + ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s')).sub h2).add
          h3).sub h4).sub_const (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s')
      simpa only [sub_zero, add_zero, add_sub_cancel_right] using hcomb
    refine le_of_tendsto hlim_rhs ?_
    filter_upwards [hbell_row s i, hIco] with β hle hβ
    rw [← hsplit β hβ]
    exact sub_nonpos.mpr hle
  let badRow := (Finset.univ : Finset (Σ s : S, A s)).filter fun p ↦ 0 < diffRow p.1 p.2
  let K : ℝ := if hne : badRow.Nonempty then
      max 0 (badRow.sup' hne fun p ↦ slackRow p.1 p.2 / diffRow p.1 p.2)
    else 0
  have hrow_Φ : ∀ (s : S) (i : A s),
      Γ.reward s i (g₀ s) + ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * (h s' + K * g s') ≤
        g s + (h s + K * g s) := by
    intro s i
    have hsum_split : ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * (h s' + K * g s') =
        (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * h s') +
          K * ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s' := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hsum_split]
    by_cases hd : diffRow s i = 0
    · have hgs_eq : ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s' = g s := by
        dsimp only [diffRow] at hd; linarith
      have hsl := hslackRow_le s i hd
      dsimp only [slackRow] at hsl
      rw [hgs_eq]
      linarith
    · have hd_pos : 0 < diffRow s i := lt_of_le_of_ne (hdiffRow_nn s i) (Ne.symm hd)
      have hmem : (⟨s, i⟩ : Σ s : S, A s) ∈ badRow :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_pos⟩
      have hne : badRow.Nonempty := ⟨⟨s, i⟩, hmem⟩
      have hK_ge : slackRow s i / diffRow s i ≤ K := by
        dsimp only [K]
        split_ifs
        exact (Finset.le_sup' (fun p : Σ s : S, A s ↦ slackRow p.1 p.2 / diffRow p.1 p.2)
          hmem).trans (le_max_right _ _)
      have hmul := (div_le_iff₀ hd_pos).mp hK_ge
      dsimp only [slackRow, diffRow] at hmul
      rw [mul_sub] at hmul
      linarith
  let diffCol : ∀ s : S, B s → ℝ := fun s j ↦
    (∑ s' : S, Γ.transitionProb s (f₀ s) j s' * g s') - g s
  have hdiffCol_nn : ∀ s j, 0 ≤ diffCol s j := fun s j ↦ sub_nonneg.mpr (hgain_col s j)
  let slackCol : ∀ s : S, B s → ℝ := fun s j ↦
    (g s + h s) - (Γ.reward s (f₀ s) j + ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * h s')
  have hslackCol_le : ∀ s j, diffCol s j = 0 → slackCol s j ≤ 0 := by
    intro s j hdz
    have hsplit : ∀ β : ℝ, β ∈ Set.Ico β₀ 1 →
        Γ.pureDiscountedValue β f₀ g₀ s - (Γ.reward s (f₀ s) j +
          β * ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * Γ.pureDiscountedValue β f₀ g₀ s') =
        slackCol s j + (1 - β) * (∑ s' : S, Γ.transitionProb s (f₀ s) j s' * h s') -
          β * (∑ s' : S, Γ.transitionProb s (f₀ s) j s' * err s' β) + err s β := by
      intro β hβ
      have hne : (1 - β : ℝ) ≠ 0 := sub_ne_zero.mpr hβ.2.ne'
      have hV_id : ∀ s', Γ.pureDiscountedValue β f₀ g₀ s' =
          (1 - β)⁻¹ * g s' + h s' + err s' β := fun s' ↦ by
        simp only [err]; ring
      have hgs_eq : g s = ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * g s' := by
        dsimp only [diffCol] at hdz; linarith
      simp_rw [hV_id]
      have hsum_split :
          ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * ((1 - β)⁻¹ * g s' + h s' + err s' β) =
            (1 - β)⁻¹ * (∑ s' : S, Γ.transitionProb s (f₀ s) j s' * g s') +
              (∑ s' : S, Γ.transitionProb s (f₀ s) j s' * h s') +
              (∑ s' : S, Γ.transitionProb s (f₀ s) j s' * err s' β) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 2
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s' _ ↦ by ring
      rw [hsum_split, ← hgs_eq]
      dsimp only [slackCol]
      have hβ_cancel : (1 - β)⁻¹ * g s - β * (1 - β)⁻¹ * g s = g s := calc
        (1 - β)⁻¹ * g s - β * (1 - β)⁻¹ * g s = ((1 - β) * (1 - β)⁻¹) * g s := by ring
        _ = 1 * g s := by rw [mul_inv_cancel₀ hne]
        _ = g s := by ring
      linear_combination hβ_cancel
    have hlim_rhs : Tendsto (fun β : ℝ ↦
        slackCol s j + (1 - β) * (∑ s' : S, Γ.transitionProb s (f₀ s) j s' * h s') -
          β * (∑ s' : S, Γ.transitionProb s (f₀ s) j s' * err s' β) + err s β)
        (𝓝[<] 1) (𝓝 (slackCol s j)) := by
      have h2 := h1.mul_const (∑ s' : S, Γ.transitionProb s (f₀ s) j s' * h s')
      have h3 := hβ1.mul (tendsto_finsetSum Finset.univ fun s' _ ↦
        (tendsto_const_nhds (x := Γ.transitionProb s (f₀ s) j s')).mul (herr_tend s'))
      have h4 := herr_tend s
      simp only [zero_mul, mul_zero, Finset.sum_const_zero] at h2 h3
      have hcomb := (((tendsto_const_nhds (x := slackCol s j)).add h2).sub h3).add h4
      simpa only [add_zero, sub_zero] using hcomb
    refine le_of_tendsto hlim_rhs ?_
    filter_upwards [hbell_col s j, hIco] with β hle hβ
    rw [← hsplit β hβ]
    exact sub_nonpos.mpr hle
  let badCol := (Finset.univ : Finset (Σ s : S, B s)).filter fun p ↦ 0 < diffCol p.1 p.2
  let K' : ℝ := if hne : badCol.Nonempty then
      max 0 (badCol.sup' hne fun p ↦ slackCol p.1 p.2 / diffCol p.1 p.2)
    else 0
  have hcol_Ψ : ∀ (s : S) (j : B s),
      g s + (h s + K' * g s) ≤
        Γ.reward s (f₀ s) j + ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * (h s' + K' * g s') := by
    intro s j
    have hsum_split : ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * (h s' + K' * g s') =
        (∑ s' : S, Γ.transitionProb s (f₀ s) j s' * h s') +
          K' * ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * g s' := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hsum_split]
    by_cases hd : diffCol s j = 0
    · have hgs_eq : ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * g s' = g s := by
        dsimp only [diffCol] at hd; linarith
      have hsl := hslackCol_le s j hd
      dsimp only [slackCol] at hsl
      rw [hgs_eq]
      linarith
    · have hd_pos : 0 < diffCol s j := lt_of_le_of_ne (hdiffCol_nn s j) (Ne.symm hd)
      have hmem : (⟨s, j⟩ : Σ s : S, B s) ∈ badCol :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_pos⟩
      have hne : badCol.Nonempty := ⟨⟨s, j⟩, hmem⟩
      have hK'_ge : slackCol s j / diffCol s j ≤ K' := by
        dsimp only [K']
        split_ifs
        exact (Finset.le_sup' (fun p : Σ s : S, B s ↦ slackCol p.1 p.2 / diffCol p.1 p.2)
          hmem).trans (le_max_right _ _)
      have hmul := (div_le_iff₀ hd_pos).mp hK'_ge
      dsimp only [slackCol, diffCol] at hmul
      rw [mul_sub] at hmul
      linarith
  exact ⟨f₀, g₀, g, h + K • g, h + K' • g, hblack_lim, rfl,
    fun s i ↦ ⟨hgain_row s i, hrow_Φ s i⟩,
    fun s j ↦ ⟨hgain_col s j, hcol_Ψ s j⟩⟩

end LaurentAndGainBias

end FiniteSemiMarkovGame

end Papers.arxiv_2201_00179
