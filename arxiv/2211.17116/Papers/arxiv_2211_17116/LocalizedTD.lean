module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Zhang, Guannan Qu, Pan Xu, Yiheng
   Lin, Zaiwei Chen, Adam Wierman, "Global Convergence of Localized Policy Iteration in
   Networked Multi-Agent Reinforcement Learning", arXiv:2211.17116 (v1),
   https://arxiv.org/abs/2211.17116. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17116.LocalizedTDWeights

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Beta-Hop Localized TD(0) Finite-Sample Concentration and Policy Evaluation

Proves finite-sample high-probability convergence (`thm:beta-hop-policy-evaluation`) for the
repaired $\beta$-hop Localized TD(0) subroutine (`alg:beta-hop-TD-0`), establishing
$(\sigma, \nu', \mu)$-exactness with $c_{pe} = \frac{2\nu'}{1 - \gamma}$ and sample complexity
`betaHopTDEvalBound` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_17116.NetworkMDP.thm_beta_hop_policy_evaluation_of_mixing`.
* `Papers.arxiv_2211_17116.NetworkMDP.thm_beta_hop_policy_evaluation`.

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`), Section 4.2
(, ,
, `\eqref{eq:T_eval}`).
-/

@[expose] public section

namespace Papers.arxiv_2211_17116

open scoped BigOperators ENNReal NNReal Matrix
open Finset MeasureTheory ProbabilityTheory TauCeti.Probability

private abbrev BHLoc {V : Type*} (G : SimpleGraph V) (S A : V → Type*) (β : ℕ) (i : V) :=
  BetaHopState G S β i × BetaHopAction G A β i

section PolicyEvaluationProof

private noncomputable abbrev tdH (γ ξ : ℝ) : ℝ := 2 / ((1 - γ) * ξ)
private noncomputable abbrev tdα (K₂ γ ξ : ℝ) (T : ℕ) : ℕ → ℝ :=
  betaHopTDStepSizeSeq K₂ (tdH γ ξ) T
private noncomputable abbrev tdGamma (Φ R_eff ν' : ℝ) : ℝ := Φ * R_eff / ν'
private noncomputable abbrev tdC₀ (γ K₂ ξ R_eff Φ ν' : ℝ) : ℝ :=
  20000000 * (tdGamma Φ R_eff ν') ^ 2 * K₂ / ((1 - γ) ^ 4 * ξ ^ 2)

private noncomputable def tdStageRatio (γ : ℝ) : ℝ := Real.exp (7 * (1 - γ) / 20)
private noncomputable def tdStageDecay (γ : ℝ) : ℝ := 1 - 2 * (1 - γ) / 5
private noncomputable def tdStageL (γ Γ : ℝ) : ℕ :=
  Nat.ceil (Real.log Γ / (-Real.log (tdStageDecay γ)))
private noncomputable def tdStageM (T : ℕ) (K₂ : ℝ) : ℕ := Nat.floor (K₂ * Real.log (T : ℝ))
private noncomputable def tdStageA (T : ℕ) (K₂ H γ Γ : ℝ) (s : ℕ) : ℕ :=
  Nat.floor ((((T : ℝ) + betaHopTDThreshold (T : ℝ) K₂ H) /
    (tdStageRatio γ) ^ tdStageL γ Γ) * (tdStageRatio γ) ^ s - betaHopTDThreshold (T : ℝ) K₂ H)
private noncomputable def tdStageB (γ R_eff : ℝ) (s : ℕ) : ℝ :=
  (tdStageDecay γ) ^ s * (R_eff / (1 - γ))

private lemma tdStage_L_bounds {γ Γ R_eff ν' Φ : ℝ} (h1mg_pos : 0 < 1 - γ) (h1mg_le : 1 - γ ≤ 1)
    (hΓ_gt : 1 < Γ) (hB0_pos : 0 < R_eff / (1 - γ)) (hν' : 0 < ν') (hΦ_pos : 0 < Φ)
    (hΓ_eq : Γ = Φ * R_eff / ν') :
    let q := tdStageDecay γ; let r := tdStageRatio γ; let L := tdStageL γ Γ
    let B := tdStageB γ R_eff
    1 ≤ L ∧ B L ≤ ν' / ((1 - γ) * Φ) ∧ (3 / 5) * (ν' / ((1 - γ) * Φ)) ≤ B L ∧
      r ^ L ≤ 2 * Γ ∧ r * q ≤ 1 ∧ r * q ^ 2 ≤ 1 ∧ (L : ℝ) < 5 / (2 * (1 - γ)) * Real.log Γ + 1 := by
  intro q r L B
  have hReff_pos : 0 < R_eff := (div_pos_iff_of_pos_right h1mg_pos).mp hB0_pos
  have hq_lo : 3 / 5 ≤ q := by dsimp only [q, tdStageDecay]; linarith only [h1mg_le]
  have hq_pos : 0 < q := by linarith only [hq_lo]
  have hq_lt : q < 1 := by dsimp only [q, tdStageDecay]; linarith only [h1mg_pos]
  have hq_exp : q ≤ Real.exp (-(2 * (1 - γ) / 5)) := by
    dsimp only [q, tdStageDecay]; linarith only [Real.add_one_le_exp (-(2 * (1 - γ) / 5))]
  have hneg_logq_ge : 2 * (1 - γ) / 5 ≤ -Real.log q := by
    have h := Real.log_le_log hq_pos hq_exp; rw [Real.log_exp] at h; linarith only [h]
  have hneg_logq_pos : 0 < -Real.log q := by linarith only [h1mg_pos, hneg_logq_ge]
  have hlogΓ_pos : 0 < Real.log Γ := Real.log_pos hΓ_gt
  have hL1 : 1 ≤ L := Nat.ceil_pos.mpr (div_pos hlogΓ_pos hneg_logq_pos)
  have hinv_eq : Γ⁻¹ * (R_eff / (1 - γ)) = ν' / ((1 - γ) * Φ) := by
    rw [hΓ_eq]; field_simp [hν'.ne', hΦ_pos.ne', h1mg_pos.ne', hReff_pos.ne']
  have hlogΓ_exp : Γ⁻¹ = Real.exp (-Real.log Γ) := by
    rw [Real.exp_neg, Real.exp_log (by linarith only [hΓ_gt])]
  have hBL_le : B L ≤ ν' / ((1 - γ) * Φ) := by
    have h1 : Real.log Γ ≤ (L : ℝ) * (-Real.log q) :=
      (div_le_iff₀ hneg_logq_pos).mp (Nat.le_ceil (Real.log Γ / (-Real.log q)))
    have hpow : q ^ L ≤ Γ⁻¹ := by
      rw [← Real.rpow_natCast q L, Real.rpow_def_of_pos hq_pos, hlogΓ_exp]
      exact Real.exp_le_exp.mpr (by linarith only [h1])
    exact (mul_le_mul_of_nonneg_right hpow hB0_pos.le).trans_eq hinv_eq
  have hL_lt0 : (L : ℝ) < Real.log Γ / (-Real.log q) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlogΓ_pos.le hneg_logq_pos.le)
  have hBL_ge : (3 / 5) * (ν' / ((1 - γ) * Φ)) ≤ B L := by
    have hLm1 : ((L - 1 : ℕ) : ℝ) < Real.log Γ / (-Real.log q) := by
      rw [Nat.cast_sub hL1, Nat.cast_one]; linarith only [hL_lt0]
    have hpow : Γ⁻¹ < q ^ (L - 1) := by
      rw [← Real.rpow_natCast q (L - 1), Real.rpow_def_of_pos hq_pos, hlogΓ_exp]
      exact Real.exp_lt_exp.mpr (by linarith only [(lt_div_iff₀ hneg_logq_pos).mp hLm1])
    rw [← hinv_eq, ← mul_assoc]; dsimp only [B, tdStageB]
    rw [show L = (L - 1) + 1 by omega, pow_succ']
    exact mul_le_mul_of_nonneg_right (mul_le_mul hq_lo hpow.le (by positivity) hq_pos.le) hB0_pos.le
  have hL_lt : (L : ℝ) < 5 / (2 * (1 - γ)) * Real.log Γ + 1 := by
    have h2 : Real.log Γ / (-Real.log q) ≤ 5 / (2 * (1 - γ)) * Real.log Γ :=
      (div_le_div_of_nonneg_left hlogΓ_pos.le (by positivity : 0 < 2 * (1 - γ) / 5)
        hneg_logq_ge).trans_eq (by rw [div_div_eq_mul_div]; ring)
    linarith only [hL_lt0, h2]
  have hrL_le : r ^ L ≤ 2 * Γ := by
    have h1 := mul_le_mul_of_nonneg_right hL_lt.le (show 0 ≤ 7 * (1 - γ) / 20 by positivity)
    rw [show (5 / (2 * (1 - γ)) * Real.log Γ + 1) * (7 * (1 - γ) / 20) =
      (7 / 8) * Real.log Γ + 7 * (1 - γ) / 20 by field_simp [h1mg_pos.ne']; ring] at h1
    have hexp720 : Real.exp (7 / 20) ≤ 2 := by
      have h2 : (1 / 2 : ℝ) ≤ (Real.exp (7 / 20))⁻¹ := by
        rw [← Real.exp_neg]; linarith only [Real.add_one_le_exp (-(7 / 20 : ℝ))]
      linarith only [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (7 / 20)).le,
        mul_inv_cancel₀ (Real.exp_pos (7 / 20)).ne']
    calc r ^ L = Real.exp ((L : ℝ) * (7 * (1 - γ) / 20)) := by
          dsimp only [r, tdStageRatio]; rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log Γ + 7 / 20) :=
          Real.exp_le_exp.mpr (by linarith only [h1, hlogΓ_pos, h1mg_le])
      _ = Γ * Real.exp (7 / 20) := by rw [Real.exp_add, Real.exp_log (by linarith only [hΓ_gt])]
      _ ≤ 2 * Γ := by nlinarith only [hexp720, hΓ_gt]
  have hrq_le : r * q ≤ 1 :=
    ((mul_le_mul_of_nonneg_left hq_exp (by dsimp only [r, tdStageRatio]; positivity)).trans_eq
      (by dsimp only [r, tdStageRatio]; rw [← Real.exp_add])).trans
      (Real.exp_le_one_iff.mpr (by linarith only [h1mg_pos]))
  exact ⟨hL1, hBL_le, hBL_ge, hrL_le, hrq_le,
    (by nlinarith only [hrq_le, hq_lt, hq_pos] : r * q ^ 2 ≤ 1), hL_lt⟩

private lemma tdStage_setup_bounds {γ K₁ K₂ ξ R_eff Φ ν' δ cardV : ℝ}
    (h1mg_pos : 0 < 1 - γ) (h1mg_le : 1 - γ ≤ 1) (hK₁ : 0 < K₁) (hK₂ : 1 ≤ K₂) (hξ : 0 < ξ)
    (hξ1 : ξ ≤ 1) (hν' : 0 < ν') (hΦ_pos : 0 < Φ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hcardV : 1 ≤ cardV)
    (hε_lt : ν' / ((1 - γ) * Φ) < R_eff / (1 - γ)) {T : ℕ}
    (hT_sum : 4 * tdC₀ γ K₂ ξ R_eff Φ ν' *
        (Real.log (16 * (12 * K₂ * cardV / (ξ * δ)) * tdC₀ γ K₂ ξ R_eff Φ ν')) ^ 2 +
        2000 * tdGamma Φ R_eff ν' * (K₁ + 1) * (K₂ + 1) / ((1 - γ) ^ 2 * ξ ^ 2) ≤ (T : ℝ)) :
    let Γ := tdGamma Φ R_eff ν'; let A₀ := 12 * K₂ * cardV / (ξ * δ)
    let C₀ := tdC₀ γ K₂ ξ R_eff Φ ν'; let H := tdH γ ξ
    let t₀ := betaHopTDThreshold (T : ℝ) K₂ H
    let L := tdStageL γ Γ; let m := tdStageM T K₂; let a := tdStageA T K₂ H γ Γ
    let B := tdStageB γ R_eff
    0 < R_eff / (1 - γ) ∧ 1 < Γ ∧ 12 ≤ A₀ ∧ (4 : ℝ) ≤ (T : ℝ) ∧ 1 ≤ Real.log (T : ℝ) ∧
      C₀ * (Real.log (A₀ * (T : ℝ))) ^ 2 ≤ (T : ℝ) ∧ C₀ * Real.log (T : ℝ) ≤ (T : ℝ) ∧
      4000 * Γ * (K₁ + 1) / ((1 - γ) ^ 2 * ξ ^ 2) ≤ (T : ℝ) ∧
      (m : ℝ) ≤ K₂ * Real.log (T : ℝ) ∧ 2 * (m : ℝ) ≤ t₀ ∧
      (m : ℝ) + 1 ≤ 2 * K₂ * Real.log (T : ℝ) ∧ (m : ℝ) + 1 ≤ 2 * K₂ * (T : ℝ) ∧
      Real.exp (-(m : ℝ) / K₂) ≤ 3 / (T : ℝ) ∧
      1 ≤ L ∧ (L : ℝ) ≤ (T : ℝ) ∧ m + 1 ≤ a 0 ∧ Monotone a ∧ a L = T ∧
      (∀ s, 0 ≤ B s ∧ B s ≤ R_eff / (1 - γ)) ∧ B L ≤ ν' / ((1 - γ) * Φ) ∧
      (3 / 5) * (ν' / ((1 - γ) * Φ)) ≤ B L ∧
      (∀ s, (1 - 2 * (1 - γ) / 5) * B s = B (s + 1)) ∧
      (∀ s < L, ∀ t ∈ Finset.Icc (a (s + 1)) T,
        Real.exp ((1 - γ) / 3) * ((a s : ℝ) + t₀) ≤ (t : ℝ) + t₀) ∧
      (∀ s < L, B L * √((T : ℝ) / (a s : ℝ)) ≤ (11 / 10) * B s) ∧
      (∀ s < L, (27 / 50) * (T : ℝ) * (ν' / ((1 - γ) * Φ)) ≤ (a s : ℝ) * B s) ∧
      (9 / 20) * (T : ℝ) / Γ ≤ (a 0 : ℝ) ∧ (∀ s, (0 : ℝ) < (a s : ℝ)) := by
  intro Γ A₀ C₀ H t₀ L m a B
  set q := tdStageDecay γ; set r := tdStageRatio γ
  have hB0_pos : 0 < R_eff / (1 - γ) := lt_trans (by positivity) hε_lt
  have hΓ_gt : 1 < Γ := (one_lt_div hν').mpr <| by
    have h := mul_lt_mul_of_pos_right hε_lt (mul_pos h1mg_pos hΦ_pos)
    rw [div_mul_cancel₀ _ (mul_pos h1mg_pos hΦ_pos).ne'] at h
    exact h.trans_eq (by field_simp [h1mg_pos.ne'])
  have hA₀_ge : 12 ≤ A₀ := by
    rw [show A₀ = 12 * K₂ * cardV / (ξ * δ) from rfl, le_div_iff₀ (mul_pos hξ hδ0)]
    have hξδ : ξ * δ ≤ 1 := (mul_le_of_le_one_left hδ0.le hξ1).trans hδ1.le
    nlinarith only [hξδ, one_le_mul_of_one_le_of_one_le hK₂ hcardV]
  have h1mg4 : (1 - γ) ^ 4 * ξ ^ 2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg ξ) (pow_le_one₀ h1mg_pos.le h1mg_le)).trans
      (pow_le_one₀ hξ.le hξ1)
  have hC₀_ge : 20000000 ≤ C₀ := by
    rw [show C₀ = 20000000 * Γ ^ 2 * K₂ / ((1 - γ) ^ 4 * ξ ^ 2) from rfl,
      le_div_iff₀ (by positivity)]
    have hΓK : 1 ≤ Γ ^ 2 * K₂ := one_le_mul_of_one_le_of_one_le (by nlinarith only [hΓ_gt]) hK₂
    have hden_nn : 0 ≤ (1 - γ) ^ 4 * ξ ^ 2 := by positivity
    nlinarith only [h1mg4, hΓK, hden_nn]
  have hlogAC_ge : 20 ≤ Real.log (16 * A₀ * C₀) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    calc Real.exp 20 = (Real.exp 1) ^ (20 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 20 := pow_le_pow_left₀ (Real.exp_pos 1).le exp1_lt_three.le 20
      _ ≤ 16 * 12 * 20000000 := by norm_num
      _ ≤ 16 * A₀ * C₀ := by gcongr
  have hT₁_le : 4 * C₀ * (Real.log (16 * A₀ * C₀)) ^ 2 ≤ (T : ℝ) := by
    linarith only [hT_sum, (by dsimp only [Γ]; positivity :
      0 ≤ 2000 * Γ * (K₁ + 1) * (K₂ + 1) / ((1 - γ) ^ 2 * ξ ^ 2))]
  have hT₂_le : 2000 * Γ * (K₁ + 1) * (K₂ + 1) / ((1 - γ) ^ 2 * ξ ^ 2) ≤ (T : ℝ) := by
    linarith only [hT_sum, (by dsimp only [C₀, Γ]; positivity :
      0 ≤ 4 * C₀ * (Real.log (16 * A₀ * C₀)) ^ 2)]
  have hT_ge4 : (4 : ℝ) ≤ (T : ℝ) := by
    nlinarith only [show 400 ≤ (Real.log (16 * A₀ * C₀)) ^ 2 by nlinarith only [hlogAC_ge],
      hC₀_ge, hT₁_le]
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_ge4]
  have hlogT_ge1 : 1 ≤ Real.log (T : ℝ) := by
    rw [Real.le_log_iff_exp_le hT_pos]; linarith only [exp1_lt_three, hT_ge4]
  have hlogT_le_AT := Real.log_le_log hT_pos (by nlinarith only [hA₀_ge, hT_pos] : (T : ℝ) ≤ A₀ * T)
  have hC₀_sq := mul_log_mul_sq_le_of_ge (by linarith only [hC₀_ge]) (by linarith only [hA₀_ge])
    (by nlinarith only [hA₀_ge, hT_ge4]) (by nlinarith only [hA₀_ge, hC₀_ge]) hT₁_le
  have hC₀_log : C₀ * Real.log (T : ℝ) ≤ (T : ℝ) :=
    (mul_le_mul_of_nonneg_left (by nlinarith only [hlogT_ge1, hlogT_le_AT])
      (by linarith only [hC₀_ge])).trans hC₀_sq
  have hT₂_lb : 4000 * Γ * (K₁ + 1) / ((1 - γ) ^ 2 * ξ ^ 2) ≤ (T : ℝ) :=
    (div_le_div_of_nonneg_right (by nlinarith only [show 0 ≤ Γ * (K₁ + 1) by positivity, hK₂] :
      4000 * Γ * (K₁ + 1) ≤ 2000 * Γ * (K₁ + 1) * (K₂ + 1)) (by positivity)).trans hT₂_le
  have hm_le : (m : ℝ) ≤ K₂ * Real.log (T : ℝ) := Nat.floor_le (by positivity)
  have hm1_log : (m : ℝ) + 1 ≤ 2 * K₂ * Real.log (T : ℝ) := by
    linarith only [hm_le, one_le_mul_of_one_le_of_one_le hK₂ hlogT_ge1]
  have hm1_le_T : (m : ℝ) + 1 ≤ 2 * K₂ * (T : ℝ) := by
    nlinarith only [(Real.log_le_sub_one_of_pos hT_pos).trans (by linarith only), hm1_log, hK₂]
  have hexp_m : Real.exp (-(m : ℝ) / K₂) ≤ 3 / (T : ℝ) := by
    have hlt : K₂ * Real.log (T : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiv : -(m : ℝ) / K₂ ≤ -Real.log (T : ℝ) + 1 :=
      (div_le_iff₀ (by linarith only [hK₂] : 0 < K₂)).mpr (by nlinarith only [hlt, hK₂])
    calc _ ≤ Real.exp (-Real.log (T : ℝ) + 1) := Real.exp_le_exp.mpr hdiv
      _ = Real.exp 1 / (T : ℝ) := by rw [Real.exp_add, Real.exp_neg, Real.exp_log hT_pos]; ring
      _ ≤ 3 / (T : ℝ) := div_le_div_of_nonneg_right exp1_lt_three.le hT_pos.le
  have hq_pos : 0 < q := by dsimp only [q, tdStageDecay]; linarith only [h1mg_le]
  have hq_lt : q < 1 := by dsimp only [q, tdStageDecay]; linarith only [h1mg_pos]
  have hr_ge : 1 ≤ r := Real.one_le_exp (by positivity); have hr_pos : 0 < r := by positivity
  obtain ⟨hL1, hBL_le, hBL_ge, hrL_le, hrq_le, hrq2_le, hL_lt⟩ :=
    tdStage_L_bounds h1mg_pos h1mg_le hΓ_gt hB0_pos hν' hΦ_pos rfl
  have hden_1mg : (1 - γ) ^ 2 * ξ ^ 2 ≤ 1 - γ :=
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hξ.le hξ1)).trans
      (by nlinarith only [h1mg_pos, h1mg_le])
  have hL_le_T : (L : ℝ) ≤ (T : ℝ) := by
    have hlog_le : Real.log Γ ≤ Γ :=
      (Real.log_le_sub_one_of_pos (by linarith only [hΓ_gt])).trans (by linarith only [hΓ_gt])
    have hmul_log := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 5 / (2 * (1 - γ)))
    have h1 : (L : ℝ) ≤ (5 / 2 * Γ + (1 - γ)) / (1 - γ) := by
      rw [show (5 / 2 * Γ + (1 - γ)) / (1 - γ) = 5 / (2 * (1 - γ)) * Γ + 1 by
        field_simp [h1mg_pos.ne']]
      linarith only [hL_lt, hmul_log]
    exact h1.trans ((div_le_div₀ (by positivity)
      (by nlinarith only [hΓ_gt, h1mg_le, hK₁] : 5 / 2 * Γ + (1 - γ) ≤ 4000 * Γ * (K₁ + 1))
      (by positivity : 0 < (1 - γ) ^ 2 * ξ ^ 2) hden_1mg).trans hT₂_lb)
  set base : ℝ := ((T : ℝ) + t₀) / r ^ L
  have ht₀_rL : t₀ * r ^ L ≤ (T : ℝ) / 200 := by
    have hsq : (1 - γ) ^ 2 * ξ ^ 2 ≤ (1 - γ) * ξ := by
      have h1 : (1 - γ) * ξ ≤ 1 := (mul_le_of_le_one_left hξ.le h1mg_le).trans hξ1
      nlinarith only [h1, show 0 ≤ (1 - γ) * ξ by positivity]
    have hH_rL : 4 * H * r ^ L ≤ (T : ℝ) / 250 := by
      have h1 : 4 * H * r ^ L ≤ 16 * Γ / ((1 - γ) * ξ) :=
        (mul_le_mul_of_nonneg_left hrL_le (by positivity)).trans_eq (by dsimp only [H, tdH]; ring)
      have h2 : 16 * Γ / ((1 - γ) * ξ) ≤ (4000 * Γ * (K₁ + 1) / ((1 - γ) ^ 2 * ξ ^ 2)) / 250 := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        exact (mul_le_mul (by nlinarith only [hΓ_gt, hK₁] : 4000 * Γ ≤ 4000 * Γ * (K₁ + 1))
          hsq (by positivity) (by positivity)).trans_eq' (by ring)
      exact h1.trans (h2.trans (div_le_div_of_nonneg_right hT₂_lb (by norm_num)))
    have hKlog_rL : 2 * K₂ * Real.log (T : ℝ) * r ^ L ≤ (T : ℝ) / 5000000 := by
      have h2 : 4 * K₂ * Γ * 5000000 ≤ C₀ := by
        dsimp only [C₀, tdC₀]; rw [le_div_iff₀ (by positivity)]
        nlinarith only [h1mg4, (by nlinarith only [hΓ_gt] : Γ ≤ Γ ^ 2), hK₂,
          show 0 ≤ 20000000 * Γ * K₂ by positivity]
      calc _ ≤ 4 * K₂ * Γ * Real.log (T : ℝ) :=
            (mul_le_mul_of_nonneg_left hrL_le (by positivity)).trans_eq (by ring)
        _ = (4 * K₂ * Γ * 5000000) * Real.log (T : ℝ) / 5000000 := by ring
        _ ≤ (C₀ * Real.log (T : ℝ)) / 5000000 := by gcongr
        _ ≤ _ := div_le_div_of_nonneg_right hC₀_log (by norm_num)
    dsimp only [t₀]; rw [betaHopTDThreshold_def, max_mul_of_nonneg _ _ (pow_nonneg hr_pos.le L)]
    exact max_le (hH_rL.trans (div_le_div_of_nonneg_left hT_pos.le (by norm_num) (by norm_num)))
      (hKlog_rL.trans (div_le_div_of_nonneg_left hT_pos.le (by norm_num) (by norm_num)))
  have ht₀_nn : 0 ≤ t₀ := (two_mul_log_le_betaHopTDThreshold (T : ℝ) K₂ H).trans' (by positivity)
  have hbase_lb : 2000 / (1 - γ) ≤ base := by
    have h1 : 2000 / (1 - γ) * (2 * Γ) ≤ 4000 * Γ * (K₁ + 1) / ((1 - γ) ^ 2 * ξ ^ 2) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ h1mg_pos (by positivity)]
      exact (mul_le_mul (by nlinarith only [hΓ_gt, hK₁] : 4000 * Γ ≤ 4000 * Γ * (K₁ + 1))
        hden_1mg (by positivity) (by positivity)).trans_eq' (by ring)
    have h2 : 2000 / (1 - γ) * r ^ L ≤ (T : ℝ) :=
      (mul_le_mul_of_nonneg_left hrL_le (by positivity)).trans (h1.trans hT₂_lb)
    rw [le_div_iff₀ (pow_pos hr_pos L)]; linarith only [h2, ht₀_nn]
  have h2000_base : 2000 ≤ base :=
    ((le_div_iff₀ h1mg_pos).mpr (by nlinarith only [h1mg_pos, h1mg_le])).trans hbase_lb
  have ht₀_base : 200 * t₀ ≤ base := by
    rw [le_div_iff₀ (pow_pos hr_pos L)]; linarith only [ht₀_rL, ht₀_nn]
  have ha_lo : ∀ s, (9 / 10) * base * r ^ s ≤ (a s : ℝ) := fun s ↦ by
    have hbr := le_mul_of_one_le_right (by linarith only [h2000_base])
      (one_le_pow₀ hr_ge : 1 ≤ r ^ s)
    have hfl : base * r ^ s - t₀ < (a s : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h2000_base, ht₀_base, hbr, hfl]
  have ha_hi : ∀ s, (a s : ℝ) + t₀ ≤ base * r ^ s := fun s ↦ by
    have hbr := le_mul_of_one_le_right (by linarith only [h2000_base])
      (one_le_pow₀ hr_ge : 1 ≤ r ^ s)
    have hfl : (a s : ℝ) ≤ base * r ^ s - t₀ :=
      Nat.floor_le (by linarith only [h2000_base, ht₀_base, hbr])
    linarith only [hfl]
  have ha0_ge : m + 1 ≤ a 0 := by
    refine Nat.le_floor ?_; rw [pow_zero, mul_one]; push_cast
    linarith only [ht₀_base, hm1_log.trans (two_mul_log_le_betaHopTDThreshold (T : ℝ) K₂ H)]
  have ha_mono : Monotone a := fun _ _ hs ↦ Nat.floor_mono (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr_ge hs) (by positivity)) _)
  have hT_add_t₀ : base * r ^ L = (T : ℝ) + t₀ := div_mul_cancel₀ _ (pow_ne_zero L hr_pos.ne')
  have haL_eq : a L = T := by
    dsimp only [a, tdStageA]; rw [hT_add_t₀, add_sub_cancel_right, Nat.floor_natCast]
  have hT_le_base : (T : ℝ) ≤ base * r ^ L := by linarith only [hT_add_t₀, ht₀_nn]
  have ha_pos : ∀ s, (0 : ℝ) < (a s : ℝ) := fun s ↦ by
    have hrs : 1 ≤ r ^ s := one_le_pow₀ hr_ge
    linarith only [ha_lo s, show 1800 ≤ (9 / 10) * base * r ^ s by nlinarith only [h2000_base, hrs]]
  have hB_nn : ∀ s, 0 ≤ B s := fun s ↦ mul_nonneg (pow_nonneg hq_pos.le s) hB0_pos.le
  have hexp_step : ∀ s < L, ∀ t ∈ Finset.Icc (a (s + 1)) T,
      Real.exp ((1 - γ) / 3) * ((a s : ℝ) + t₀) ≤ (t : ℝ) + t₀ := fun s _ t ht ↦ by
    have has1_le : (a (s + 1) : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
    have h_diff : (1 - γ) / 60 ≤ r - Real.exp ((1 - γ) / 3) := by
      set u := (1 - γ) / 60
      have hr_eq : r = Real.exp (20 * u) * Real.exp u := by
        dsimp only [r, tdStageRatio]; rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
      have he_eq : Real.exp ((1 - γ) / 3) = Real.exp (20 * u) := by congr 1; dsimp only [u]; ring
      have h2 : u ≤ Real.exp u - 1 := by linarith only [Real.add_one_le_exp u]
      have h4 : u ≤ Real.exp (20 * u) * (Real.exp u - 1) := h2.trans (le_mul_of_one_le_left
        (by linarith only [h2, show 0 ≤ u by positivity]) (Real.one_le_exp (by positivity)))
      linarith only [h4, hr_eq, he_eq]
    have hprod := mul_le_mul h_diff (hbase_lb.trans (le_mul_of_one_le_right
      (by linarith only [h2000_base]) (one_le_pow₀ hr_ge : 1 ≤ r ^ s)))
      (by positivity) (by linarith only [h_diff, h1mg_pos])
    have heq : ((1 - γ) / 60) * (2000 / (1 - γ)) = 100 / 3 := by field_simp [h1mg_pos.ne']; norm_num
    have h1 : Real.exp ((1 - γ) / 3) * (base * r ^ s) ≤ base * r ^ (s + 1) - 1 := by
      rw [pow_succ]; nlinarith only [hprod, heq]
    have hfl : base * r ^ (s + 1) - t₀ < (a (s + 1) : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h1, mul_le_mul_of_nonneg_left (ha_hi s) (Real.exp_pos ((1 - γ) / 3)).le,
      hfl, has1_le]
  have hscale_L : ∀ s < L, B L * √((T : ℝ) / (a s : ℝ)) ≤ (11 / 10) * B s := fun s hs ↦ by
    have hT_div : (T : ℝ) / (a s : ℝ) ≤ (10 / 9) * r ^ (L - s) := by
      have h1 := div_le_div₀ (by positivity) hT_le_base (by positivity) (ha_lo s)
      rw [show L = (L - s) + s by omega, pow_add] at h1
      exact h1.trans_eq (by field_simp [show base ≠ 0 by linarith only [h2000_base], hr_pos.ne'])
    have hsq : (B L * √((T : ℝ) / (a s : ℝ))) ^ 2 ≤ ((11 / 10) * B s) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hBL_sq : (B L) ^ 2 * r ^ (L - s) ≤ (B s) ^ 2 := by
        dsimp only [B, tdStageB]
        calc _ = ((r * q ^ 2) ^ (L - s)) * (q ^ s * (R_eff / (1 - γ))) ^ 2 := by
              rw [show q ^ L = q ^ (L - s) * q ^ s by rw [← pow_add, Nat.sub_add_cancel hs.le]]
              ring
          _ ≤ 1 * (q ^ s * (R_eff / (1 - γ))) ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hrq2_le) (sq_nonneg _)
          _ = _ := one_mul _
      nlinarith only [mul_le_mul_of_nonneg_left hT_div (sq_nonneg (B L)), hBL_sq, sq_nonneg (B s)]
    exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (hB_nn s))
  have has_Bs : ∀ s < L, (27 / 50) * (T : ℝ) * (ν' / ((1 - γ) * Φ)) ≤ (a s : ℝ) * B s :=
    fun s hs ↦ by
      have h1 := mul_le_mul_of_nonneg_right (ha_lo s) (hB_nn s)
      have h2 : (9 / 10) * (base * r ^ L) * B L ≤ (9 / 10) * base * r ^ s * B s := by
        dsimp only [B, tdStageB]
        calc _ = (9 / 10) * base * (r * q) ^ L * (R_eff / (1 - γ)) := by rw [mul_pow]; ring
          _ ≤ (9 / 10) * base * (r * q) ^ s * (R_eff / (1 - γ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (by positivity) hrq_le hs.le) (by positivity)) hB0_pos.le
          _ = _ := by rw [mul_pow]; ring
      linarith only [h1, h2, mul_le_mul hT_le_base hBL_ge (by positivity) (by positivity)]
  have ha0_lb : (9 / 20) * (T : ℝ) / Γ ≤ (a 0 : ℝ) := by
    have h1 : (T : ℝ) / (2 * Γ) ≤ base :=
      (div_le_div_of_nonneg_left hT_pos.le (pow_pos hr_pos L) hrL_le).trans
        (div_le_div_of_nonneg_right (by linarith only [ht₀_nn]) (pow_pos hr_pos L).le)
    have h2 := ha_lo 0; rw [pow_zero, mul_one] at h2
    exact ((mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans_eq'
      (by ring)).trans h2
  exact ⟨hB0_pos, hΓ_gt, hA₀_ge, hT_ge4, hlogT_ge1, hC₀_sq, hC₀_log, hT₂_lb,
    hm_le, (by linarith only [hm_le] : 2 * (m : ℝ) ≤ 2 * K₂ * Real.log (T : ℝ)).trans
      (two_mul_log_le_betaHopTDThreshold (T : ℝ) K₂ H), hm1_log, hm1_le_T, hexp_m,
    hL1, hL_le_T, ha0_ge, ha_mono, haL_eq, fun s ↦ ⟨hB_nn s, (mul_le_mul_of_nonneg_right
      (pow_le_one₀ hq_pos.le hq_lt.le) hB0_pos.le).trans_eq (one_mul _)⟩, hBL_le, hBL_ge,
    fun s ↦ by dsimp only [B, tdStageB, tdStageDecay]; rw [pow_succ']; ring,
    hexp_step, hscale_L, has_Bs, ha0_lb, ha_pos⟩

private lemma tdStage_drift_mix_azuma_bounds {γ K₁ K₂ ξ R_eff Φ ν' A₀ : ℝ}
    (h1mg_pos : 0 < 1 - γ) (h1mg_le : 1 - γ ≤ 1) (hK₁ : 0 < K₁) (hK₂ : 1 ≤ K₂) (hξ : 0 < ξ)
    (hξ1 : ξ ≤ 1) (hν' : 0 < ν') (hΦ_pos : 0 < Φ) (hB0_pos : 0 < R_eff / (1 - γ))
    (hΓ_gt : 1 < tdGamma Φ R_eff ν') (hA₀_ge : 12 ≤ A₀) {T : ℕ} (hT_ge4 : (4 : ℝ) ≤ (T : ℝ))
    (hlogT_ge1 : 1 ≤ Real.log (T : ℝ))
    (hC₀_sq : tdC₀ γ K₂ ξ R_eff Φ ν' * (Real.log (A₀ * (T : ℝ))) ^ 2 ≤ (T : ℝ))
    (hC₀_log : tdC₀ γ K₂ ξ R_eff Φ ν' * Real.log (T : ℝ) ≤ (T : ℝ))
    (hT₂_lb : 4000 * tdGamma Φ R_eff ν' * (K₁ + 1) / ((1 - γ) ^ 2 * ξ ^ 2) ≤ (T : ℝ))
    (L m : ℕ) (a : ℕ → ℕ)
    (hm_le : (m : ℝ) ≤ K₂ * Real.log (T : ℝ)) (hm1_log : (m : ℝ) + 1 ≤ 2 * K₂ * Real.log (T : ℝ))
    (hexp_m : Real.exp (-(m : ℝ) / K₂) ≤ 3 / (T : ℝ))
    (hBL_ge : (3 / 5) * (ν' / ((1 - γ) * Φ)) ≤ tdStageB γ R_eff L)
    (ha_mono : Monotone a) (ha_pos : ∀ s, (0 : ℝ) < (a s : ℝ))
    (has_Bs : ∀ s < L, (27 / 50) * (T : ℝ) * (ν' / ((1 - γ) * Φ)) ≤
      (a s : ℝ) * tdStageB γ R_eff s)
    (ha0_lb : (9 / 20) * (T : ℝ) / tdGamma Φ R_eff ν' ≤ (a 0 : ℝ)) :
    let _Γ := tdGamma Φ R_eff ν'; let H := tdH γ ξ; let B := tdStageB γ R_eff
    (∀ s < L, 3 * (m : ℝ) * (H ^ 2 / (a s : ℝ)) * (R_eff / (1 - γ)) ≤ (1 / 1000) * (1 - γ) * B s) ∧
      (∀ s < L, 8 * K₁ * Real.exp (-(m : ℝ) / K₂) * (1 / ξ) * (R_eff / (1 - γ)) ≤
        (10 / 1000) * (1 - γ) * B s) ∧
      (∀ u ∈ Finset.Icc (a 0) T, 3 * Real.log (A₀ * (T : ℝ)) ≤
        ((1 / 100) * (1 - γ) * B L * √((T : ℝ) / (u : ℝ))) ^ 2 /
          (8 * ((m : ℝ) + 1) * ((H ^ 2 / (u : ℝ)) * (R_eff / (1 - γ)) ^ 2))) ∧
      (∀ s < L, ∀ t ∈ Finset.Icc (a (s + 1)) T, 3 * Real.log (A₀ * (T : ℝ)) ≤
        ((1 / 100) * (1 - γ) * B s) ^ 2 / (8 * ((m : ℝ) + 1) * ((H ^ 2 / (t : ℝ)) * (B s) ^ 2))) ∧
      (∀ s < L, ∀ t ∈ Finset.Icc (a (s + 1)) T, 3 * Real.log (A₀ * (T : ℝ)) ≤
        ((1 / 100) * (1 - γ)) ^ 2 / (8 * ((m : ℝ) + 1) * (H ^ 2 / (t : ℝ)))) := by
  intro _Γ H B
  set Γ := tdGamma Φ R_eff ν'; set q := tdStageDecay γ; set C₀ := tdC₀ γ K₂ ξ R_eff Φ ν'
  have hReff_pos : 0 < R_eff := (div_pos_iff_of_pos_right h1mg_pos).mp hB0_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_ge4]
  have hq_pos : 0 < q := by dsimp only [q, tdStageDecay]; linarith only [h1mg_le]
  have hq_lt : q < 1 := by dsimp only [q, tdStageDecay]; linarith only [h1mg_pos]
  have hlogT_le_AT := Real.log_le_log hT_pos (by nlinarith only [hA₀_ge, hT_pos] : (T : ℝ) ≤ A₀ * T)
  have hReff_eq : R_eff / (1 - γ) = Γ * (ν' / ((1 - γ) * Φ)) := by
    dsimp only [Γ, tdGamma]; field_simp [hν'.ne', hΦ_pos.ne', h1mg_pos.ne', hReff_pos.ne']
  have hdrift_bd : ∀ s < L, 3 * (m : ℝ) * (H ^ 2 / (a s : ℝ)) * (R_eff / (1 - γ)) ≤
      (1 / 1000) * (1 - γ) * B s := fun s hs ↦ by
    have hden3 : (1 - γ) ^ 4 * ξ ^ 2 ≤ (1 - γ) ^ 3 * ξ ^ 2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one h1mg_pos.le h1mg_le (by norm_num : 3 ≤ 4)) (sq_nonneg ξ)
    have hC_step : 12 * K₂ * Real.log (T : ℝ) * Γ / ((1 - γ) ^ 3 * ξ ^ 2) ≤
        (27 / 50000) * (T : ℝ) := by
      have h1 : 12 * K₂ * Real.log (T : ℝ) * Γ / ((1 - γ) ^ 3 * ξ ^ 2) ≤
          (12 / 20000000) * (C₀ * Real.log (T : ℝ)) := by
        rw [show (12 / 20000000) * (C₀ * Real.log (T : ℝ)) =
            12 * K₂ * Real.log (T : ℝ) * Γ ^ 2 / ((1 - γ) ^ 4 * ξ ^ 2) by
          dsimp only [C₀, tdC₀]; ring]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by nlinarith only [hΓ_gt])
          (by positivity)) (by positivity) hden3
      linarith only [h1, hC₀_log, hT_pos]
    have hmul : 3 * (m : ℝ) * H ^ 2 * (R_eff / (1 - γ)) ≤
        (27 / 50000) * (T : ℝ) * ((1 - γ) * (ν' / ((1 - γ) * Φ))) := by
      calc _ ≤ (12 * K₂ * Real.log (T : ℝ) * Γ / ((1 - γ) ^ 3 * ξ ^ 2)) *
              ((1 - γ) * (ν' / ((1 - γ) * Φ))) :=
            (by gcongr : 3 * (m : ℝ) * H ^ 2 * (R_eff / (1 - γ)) ≤
              3 * (K₂ * Real.log (T : ℝ)) * H ^ 2 * (R_eff / (1 - γ))).trans_eq
              (by dsimp only [H, tdH]; rw [hReff_eq]
                  field_simp [h1mg_pos.ne', hξ.ne', hΦ_pos.ne']; ring)
        _ ≤ _ := mul_le_mul_of_nonneg_right hC_step (by positivity)
    rw [show 3 * (m : ℝ) * (H ^ 2 / (a s : ℝ)) * (R_eff / (1 - γ)) =
      (3 * (m : ℝ) * H ^ 2 * (R_eff / (1 - γ))) / (a s : ℝ) by ring, div_le_iff₀ (ha_pos s)]
    nlinarith only [hmul, has_Bs s hs, h1mg_pos]
  have hmix_bd : ∀ s < L, 8 * K₁ * Real.exp (-(m : ℝ) / K₂) * (1 / ξ) * (R_eff / (1 - γ)) ≤
      (10 / 1000) * (1 - γ) * B s := fun s hs ↦ by
    have hBs_ge : (3 / 5) * (ν' / ((1 - γ) * Φ)) ≤ B s := hBL_ge.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq_pos.le hq_lt.le hs.le) hB0_pos.le)
    have hden_prod : (1 - γ) ^ 2 * ξ ^ 2 ≤ ξ * (1 - γ) := by
      have hξ1mg : ξ * (1 - γ) ≤ 1 := (mul_le_of_le_one_left h1mg_pos.le hξ1).trans h1mg_le
      nlinarith only [hξ1mg, show 0 ≤ ξ * (1 - γ) by positivity]
    have h2 : 24 * K₁ * Γ / (ξ * (1 - γ)) ≤ (3 / 500) * (T : ℝ) := by
      have hle : 24 * K₁ * Γ / (ξ * (1 - γ)) ≤
          (3 / 500) * (4000 * Γ * (K₁ + 1) / ((1 - γ) ^ 2 * ξ ^ 2)) := by
        rw [show (3 / 500 : ℝ) * (4000 * Γ * (K₁ + 1) / ((1 - γ) ^ 2 * ξ ^ 2)) =
            (24 * (K₁ + 1) * Γ) / ((1 - γ) ^ 2 * ξ ^ 2) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        exact (mul_le_mul_of_nonneg_left hden_prod (by positivity)).trans
          (by nlinarith only [hΓ_gt, hK₁, show 0 ≤ ξ * (1 - γ) by positivity])
      linarith only [hle, hT₂_lb]
    have h3 : 24 * K₁ * Γ / (ξ * (1 - γ) * (T : ℝ)) ≤ 3 / 500 := by
      rw [div_le_iff₀ (by positivity)]
      calc 24 * K₁ * Γ = (24 * K₁ * Γ / (ξ * (1 - γ))) * (ξ * (1 - γ)) := by
            field_simp [hξ.ne', h1mg_pos.ne']
        _ ≤ _ := (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)
    have h1 : 8 * K₁ * Real.exp (-(m : ℝ) / K₂) * (1 / ξ) * (R_eff / (1 - γ)) ≤
        (3 / 500) * ((1 - γ) * (ν' / ((1 - γ) * Φ))) := by
      calc _ ≤ (24 * K₁ * Γ / (ξ * (1 - γ) * (T : ℝ))) * ((1 - γ) * (ν' / ((1 - γ) * Φ))) :=
            (by gcongr : 8 * K₁ * Real.exp (-(m : ℝ) / K₂) * (1 / ξ) * (R_eff / (1 - γ)) ≤
              8 * K₁ * (3 / (T : ℝ)) * (1 / ξ) * (R_eff / (1 - γ))).trans_eq
              (by rw [hReff_eq]; field_simp [h1mg_pos.ne', hξ.ne', hT_pos.ne']; ring)
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
    nlinarith only [h1, hBs_ge, h1mg_pos]
  have hlog_bd_core : 3 * Real.log (A₀ * (T : ℝ)) ≤
      (9 / 16000000) * (1 - γ) ^ 4 * ξ ^ 2 * (T : ℝ) / (Γ ^ 2 * K₂ * Real.log (T : ℝ)) := by
    have hlogAT_nn : 0 ≤ Real.log (A₀ * (T : ℝ)) := by linarith only [hlogT_ge1, hlogT_le_AT]
    have h1 : C₀ * Real.log (A₀ * (T : ℝ)) ≤ (T : ℝ) / Real.log (T : ℝ) := by
      rw [le_div_iff₀ (by linarith only [hlogT_ge1] : 0 < Real.log (T : ℝ))]
      exact (mul_le_mul_of_nonneg_left hlogT_le_AT
        (mul_nonneg (by dsimp only [C₀, tdC₀]; positivity) hlogAT_nn)).trans_eq
        (by ring) |>.trans hC₀_sq
    rw [show (9 / 16000000) * (1 - γ) ^ 4 * ξ ^ 2 * (T : ℝ) / (Γ ^ 2 * K₂ * Real.log (T : ℝ)) =
      (45 / 4) * ((T : ℝ) / Real.log (T : ℝ) / C₀) by
      dsimp only [C₀, tdC₀, Γ, tdGamma]
      field_simp [h1mg_pos.ne', hξ.ne', hν'.ne', hΦ_pos.ne', hReff_pos.ne',
        (by linarith only [hK₂] : 0 < K₂), (by linarith only [hlogT_ge1] : 0 < Real.log (T : ℝ))]
      ring]
    have h2 : Real.log (A₀ * (T : ℝ)) ≤ (T : ℝ) / Real.log (T : ℝ) / C₀ :=
      (le_div_iff₀ (by dsimp only [C₀, tdC₀]; positivity)).mpr (by linarith only [h1])
    linarith only [h2, hlogAT_nn]
  have hden_mH : 8 * ((m : ℝ) + 1) * H ^ 2 ≤
      64 * K₂ * Real.log (T : ℝ) / ((1 - γ) ^ 2 * ξ ^ 2) := by
    rw [show H ^ 2 = 4 / ((1 - γ) ^ 2 * ξ ^ 2) by
      dsimp only [H, tdH]; rw [div_pow, mul_pow]; norm_num]
    calc _ ≤ 8 * (2 * K₂ * Real.log (T : ℝ)) * (4 / ((1 - γ) ^ 2 * ξ ^ 2)) := by gcongr
      _ = _ := by ring
  have hE1_bd : ∀ u ∈ Finset.Icc (a 0) T, 3 * Real.log (A₀ * (T : ℝ)) ≤
      ((1 / 100) * (1 - γ) * B L * √((T : ℝ) / (u : ℝ))) ^ 2 /
        (8 * ((m : ℝ) + 1) * ((H ^ 2 / (u : ℝ)) * (R_eff / (1 - γ)) ^ 2)) := fun u hu ↦ by
    have hu0 : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le (ha_pos 0)
      (by exact_mod_cast (Finset.mem_Icc.mp hu).1)
    have hBL_ratio : (9 / 25) / Γ ^ 2 ≤ (B L / (R_eff / (1 - γ))) ^ 2 := by
      have h1 : (3 / 5) / Γ ≤ B L / (R_eff / (1 - γ)) := by
        rw [div_le_div_iff₀ (by linarith only [hΓ_gt]) hB0_pos,
          show (3 / 5) * (R_eff / (1 - γ)) = (3 / 5) * (ν' / ((1 - γ) * Φ)) * Γ by
            rw [hReff_eq]; ring]
        exact mul_le_mul_of_nonneg_right hBL_ge (by linarith only [hΓ_gt])
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq' (by rw [div_pow]; norm_num)
    rw [mul_pow, Real.sq_sqrt (by positivity),
      show ((1 / 100) * (1 - γ) * B L) ^ 2 * ((T : ℝ) / (u : ℝ)) /
        (8 * ((m : ℝ) + 1) * ((H ^ 2 / (u : ℝ)) * (R_eff / (1 - γ)) ^ 2)) =
        (1 / 10000) * (1 - γ) ^ 2 * (B L / (R_eff / (1 - γ))) ^ 2 * (T : ℝ) /
          (8 * ((m : ℝ) + 1) * H ^ 2) by
      field_simp [hu0.ne', hB0_pos.ne', (by positivity : 0 < 8 * ((m : ℝ) + 1) * H ^ 2)]; ring]
    calc _ ≤ (9 / 16000000) * (1 - γ) ^ 4 * ξ ^ 2 * (T : ℝ) / (Γ ^ 2 * K₂ * Real.log (T : ℝ)) :=
          hlog_bd_core
      _ = ((9 / 250000) * (1 - γ) ^ 2 * (T : ℝ) / Γ ^ 2) /
            (64 * K₂ * Real.log (T : ℝ) / ((1 - γ) ^ 2 * ξ ^ 2)) := by
          field_simp [h1mg_pos.ne', hξ.ne', hΓ_gt.ne', (by linarith only [hK₂] : 0 < K₂),
            (by linarith only [hlogT_ge1] : 0 < Real.log (T : ℝ))]; ring
      _ ≤ _ := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hden_mH
          calc (9 / 250000 : ℝ) * (1 - γ) ^ 2 * (T : ℝ) / Γ ^ 2
              = ((1 / 10000) * (1 - γ) ^ 2 * (T : ℝ)) * ((9 / 25) / Γ ^ 2) := by ring
            _ ≤ ((1 / 10000) * (1 - γ) ^ 2 * (T : ℝ)) * (B L / (R_eff / (1 - γ))) ^ 2 :=
                mul_le_mul_of_nonneg_left hBL_ratio (by positivity)
            _ = _ := by ring
  have hE3_bd : ∀ s < L, ∀ t ∈ Finset.Icc (a (s + 1)) T, 3 * Real.log (A₀ * (T : ℝ)) ≤
      ((1 / 100) * (1 - γ)) ^ 2 / (8 * ((m : ℝ) + 1) * (H ^ 2 / (t : ℝ))) := fun s _ t ht ↦ by
    have ht_ge_a0 : (a 0 : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (ha_mono (Nat.zero_le (s + 1))).trans (Finset.mem_Icc.mp ht).1
    have ht_pos : 0 < (t : ℝ) := lt_of_lt_of_le (ha_pos 0) ht_ge_a0
    rw [show ((1 / 100) * (1 - γ)) ^ 2 / (8 * ((m : ℝ) + 1) * (H ^ 2 / (t : ℝ))) =
      (1 / 10000) * (1 - γ) ^ 2 * (t : ℝ) / (8 * ((m : ℝ) + 1) * H ^ 2) by
      field_simp [ht_pos.ne', (by positivity : 0 < 8 * ((m : ℝ) + 1) * H ^ 2)]; ring]
    calc _ ≤ (9 / 16000000) * (1 - γ) ^ 4 * ξ ^ 2 * (T : ℝ) / (Γ ^ 2 * K₂ * Real.log (T : ℝ)) :=
          hlog_bd_core
      _ ≤ (9 / 12800000) * (1 - γ) ^ 4 * ξ ^ 2 * (T : ℝ) / (Γ * K₂ * Real.log (T : ℝ)) := by
          gcongr <;> [norm_num; nlinarith only [hΓ_gt]]
      _ = ((1 / 10000) * (1 - γ) ^ 2 * ((9 / 20) * (T : ℝ) / Γ)) /
            (64 * K₂ * Real.log (T : ℝ) / ((1 - γ) ^ 2 * ξ ^ 2)) := by
          field_simp [h1mg_pos.ne', hξ.ne', hΓ_gt.ne', (by linarith only [hK₂] : 0 < K₂),
            (by linarith only [hlogT_ge1] : 0 < Real.log (T : ℝ))]; ring
      _ ≤ _ := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (ha0_lb.trans ht_ge_a0) (by positivity))
          (by positivity) hden_mH
  refine ⟨hdrift_bd, hmix_bd, hE1_bd, fun s hs t ht ↦ ?_, hE3_bd⟩
  have hBs_pos : 0 < B s := mul_pos (pow_pos hq_pos s) hB0_pos
  exact (hE3_bd s hs t ht).trans_eq (by field_simp [hBs_pos.ne'])

section NetworkMDPPolicyEval

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
  {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)] [∀ k, Fintype (A k)]
  [∀ k, Nonempty (A k)] [DecidableEq (JointState S)]

private lemma betaHop_stage_induction_step
    (M : NetworkMDP V G S A) (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ)
    {τ : ℝ} (hτ : 0 ≤ τ) (β : ℕ) {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    {K₁ K₂ ξ : ℝ} (hK₁ : 0 < K₁) (hξ : 0 < ξ)
    (hξ_le : ∀ (i : V) (y : BHLoc G S A β i), ξ ≤ M.betaHopMarginalDist ζ β i y)
    (T m : ℕ) (a : ℕ → ℕ) (B : ℕ → ℝ) (s : ℕ) (hm1 : m + 1 ≤ a 0)
    (hm2 : 2 * (m : ℝ) ≤ betaHopTDThreshold (T : ℝ) K₂ (tdH M.γ ξ)) (ha_mono : Monotone a)
    (hB_nn : ∀ u, 0 ≤ B u) (hB_le : B s ≤ M.tdEffRewardBound τ / (1 - M.γ))
    (hB_step : (1 - 2 * (1 - M.γ) / 5) * B s = B (s + 1))
    (hexp_step : ∀ t ∈ Finset.Icc (a (s + 1)) T, Real.exp ((1 - M.γ) / 3) *
      ((a s : ℝ) + betaHopTDThreshold (T : ℝ) K₂ (tdH M.γ ξ)) ≤
        (t : ℝ) + betaHopTDThreshold (T : ℝ) K₂ (tdH M.γ ξ))
    {BL_val : ℝ} (hBL_nn : 0 ≤ BL_val)
    (hscale : BL_val * √((T : ℝ) / (a s : ℝ)) ≤ (11 / 10) * B s)
    (hdrift : 3 * (m : ℝ) * ((tdH M.γ ξ) ^ 2 / (a s : ℝ)) *
      (M.tdEffRewardBound τ / (1 - M.γ)) ≤ (1 / 1000) * (1 - M.γ) * B s)
    (hmix_bd : 8 * K₁ * Real.exp (-(m : ℝ) / K₂) * (1 / ξ) *
      (M.tdEffRewardBound τ / (1 - M.γ)) ≤ (10 / 1000) * (1 - M.γ) * B s)
    (x : ℕ → JointState S × JointAction A)
    (hIH : ∀ u ∈ Finset.Icc (a s) T, ∀ (i : V) (y : BHLoc G S A β i),
      |M.betaHopTDValueIter β i τ ζ (tdα K₂ M.γ ξ T) x u y -
        M.projFixedU hMC hσ β i τ hζ y| ≤ B s)
    (hE1 : ∀ u ∈ Finset.Icc (a 0) T, ∀ (i : V) (y : BHLoc G S A β i),
      |∑ k ∈ Finset.Icc (m + 1) u, tdStepWeight (tdα K₂ M.γ ξ T)
          (M.betaHopMarginalDist ζ β i y) k u * M.tdNoiseFn hMC hσ β i τ hζ y (x (k - 1), x k)| ≤
        (1 / 100) * (1 - M.γ) * BL_val * √((T : ℝ) / (u : ℝ)) +
          2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ((1 / ξ) * (M.tdEffRewardBound τ / (1 - M.γ))))
    (hE2 : ∀ t ∈ Finset.Icc (a (s + 1)) T, ∀ (i : V) (y : BHLoc G S A β i),
      |∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight (tdα K₂ M.γ ξ T)
          (M.betaHopMarginalDist ζ β i y) k t *
          tdTrunc (B s) (M.betaHopTDValueIter β i τ ζ (tdα K₂ M.γ ξ T) x (k - 1 - m) y -
            M.projFixedU hMC hσ β i τ hζ y) * M.occDiffFn β i ζ y (x (k - 1), x k)| ≤
        (1 / 100) * (1 - M.γ) * B s + 2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ((1 / ξ) * B s))
    (hE3 : ∀ t ∈ Finset.Icc (a (s + 1)) T, ∀ (i : V) (y : BHLoc G S A β i),
      |∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight (tdα K₂ M.γ ξ T)
          (M.betaHopMarginalDist ζ β i y) k t * M.occDiffFn β i ζ y (x (k - 1), x k)| ≤
        (1 / 100) * (1 - M.γ) + 2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * (1 / ξ)) :
    ∀ t ∈ Finset.Icc (a (s + 1)) T, ∀ (i : V) (y : BHLoc G S A β i),
      |M.betaHopTDValueIter β i τ ζ (tdα K₂ M.γ ξ T) x t y -
        M.projFixedU hMC hσ β i τ hζ y| ≤ B (s + 1) := by
  classical
  set H := tdH M.γ ξ; set t₀ := betaHopTDThreshold (T : ℝ) K₂ H; set α := tdα K₂ M.γ ξ T
  set B₀ := M.tdEffRewardBound τ / (1 - M.γ)
  set Δ : ∀ (i : V), ℕ → BHLoc G S A β i → ℝ :=
    fun i u z ↦ M.betaHopTDValueIter β i τ ζ α x u z - M.projFixedU hMC hσ β i τ hζ z
  have h1mg_pos : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  have h1mg_le : 1 - M.γ ≤ 1 := sub_le_self 1 M.γ_nonneg
  have hδ := inv_exp_card_mul_prod_card_pos A σ; have hpi := mem_piDelta_of_isPolicySigmaRegular hζ
  have hξ1 : ξ ≤ 1 := by
    let i₀ := Classical.arbitrary V
    let z₀ := betaHopProj G S A β i₀
      (fun k ↦ Classical.arbitrary (S k), fun k ↦ Classical.arbitrary (A k))
    exact (hξ_le i₀ z₀).trans ((M.betaHopMarginalDist_isProbDist hMC hδ hpi β i₀).le_one z₀)
  have hH_ge2 : 2 ≤ H := (le_div_iff₀ (by positivity)).mpr <| by
    have h := (mul_le_of_le_one_left hξ.le h1mg_le).trans hξ1; nlinarith only [h]
  have ht₀_ge : 4 * H ≤ t₀ := four_mul_le_betaHopTDThreshold (T : ℝ) K₂ H
  have ht₀_pos : 0 < t₀ := by linarith only [hH_ge2, ht₀_ge]
  have hα_bds := @betaHopTDStepSizeSeq_bounds K₂ H (by linarith only [hH_ge2]) T
  have hα_anti := tdStepSize_antitone (by linarith only [hH_ge2] : 0 ≤ H) ht₀_pos
  have hB₀_nn : 0 ≤ B₀ := div_nonneg (M.tdEffRewardBound_nonneg hτ) h1mg_pos.le
  intro t ht i y; set d := M.betaHopMarginalDist ζ β i y; let proj := betaHopProj G S A β i
  have hd_pos : 0 < d := hξ.trans_le (hξ_le i y)
  have hd_le1 : d ≤ 1 := (M.betaHopMarginalDist_isProbDist hMC hδ hpi β i).le_one y
  have hHd_21mg : 2 / (1 - M.γ) ≤ H * d := by
    dsimp only [H, tdH]; rw [div_mul_eq_mul_div, div_le_div_iff₀ h1mg_pos (by positivity)]
    nlinarith only [hξ_le i y, h1mg_pos, hξ]
  have hHd_ge2 : 2 ≤ H * d :=
    ((le_div_iff₀ h1mg_pos).mpr (by nlinarith only [h1mg_pos, h1mg_le])).trans hHd_21mg
  have ha0_le_as : a 0 ≤ a s := ha_mono (Nat.zero_le s)
  have has1_le_t := (Finset.mem_Icc.mp ht).1; have ht_le_T := (Finset.mem_Icc.mp ht).2
  have has_le_t : a s ≤ t := (ha_mono (Nat.le_succ s)).trans has1_le_t
  have has_pos : 0 < (a s : ℝ) := by exact_mod_cast (by omega : 0 < a s)
  have hstep_bds : ∀ j, 0 ≤ α j * d ∧ α j * d ≤ 1 := fun j ↦
    ⟨mul_nonneg (hα_bds j).1 hd_pos.le, (mul_le_of_le_one_left hd_pos.le (hα_bds j).2).trans hd_le1⟩
  have hwnn : ∀ k u, 0 ≤ tdStepWeight α d k u := fun k u ↦
    tdStepWeight_nonneg (hα_bds (k - 1)).1 fun j _ ↦ (hstep_bds j).2
  have hW_bd : ∀ u ∈ Finset.Icc (a 0) T, |M.tdNoiseAcc hMC hσ β i τ hζ α x u y| ≤
      (m : ℝ) * (H / (u : ℝ)) * B₀ + (1 / 100) * (1 - M.γ) * BL_val * √((T : ℝ) / (u : ℝ)) +
        2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ((1 / ξ) * B₀) := fun u hu ↦ by
    have hau : m + 1 ≤ u := hm1.trans (Finset.mem_Icc.mp hu).1
    rw [M.tdNoiseAcc_eq_sum, sum_Icc_split _ (by omega : m ≤ u)]
    have hhead : |∑ k ∈ Finset.Icc 1 m, tdStepWeight α d k u *
        M.tdNoiseFn hMC hσ β i τ hζ y (x (k - 1), x k)| ≤ (m : ℝ) * (H / (u : ℝ)) * B₀ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_card_nsmul _ _
        ((H / (u : ℝ)) * B₀) fun k hk ↦ ?_).trans_eq (by simp [Nat.card_Icc]; ring)
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      rw [abs_mul, abs_of_nonneg (hwnn k u)]
      exact mul_le_mul (tdStepWeight_stepSize_le hd_pos hd_le1 hHd_ge2 ht₀_ge
        hk1 (by omega)).2 (M.abs_tdNoiseFn_le hMC hσ β i hτ hζ y _)
        (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (by linarith only [hhead, hE1 u hu i y])
  have hp0 := tdProdDecay_nonneg α d (a s) t fun j _ ↦ (hstep_bds j).2
  have hp1 := tdProdDecay_le_one α d (a s) t fun j _ ↦ hstep_bds j
  have hW_pair : |M.tdNoiseAcc hMC hσ β i τ hζ α x t y -
        tdProdDecay α d (a s) t * M.tdNoiseAcc hMC hσ β i τ hζ α x (a s) y| ≤
      (m : ℝ) * (H ^ 2 / (a s : ℝ)) * B₀ +
        2 * ((1 / 100) * (1 - M.γ) * BL_val * √((T : ℝ) / (a s : ℝ))) +
        4 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ((1 / ξ) * B₀) := by
    have htri : |M.tdNoiseAcc hMC hσ β i τ hζ α x t y -
          tdProdDecay α d (a s) t * M.tdNoiseAcc hMC hσ β i τ hζ α x (a s) y| ≤
        |M.tdNoiseAcc hMC hσ β i τ hζ α x t y| + |M.tdNoiseAcc hMC hσ β i τ hζ α x (a s) y| :=
      (abs_sub _ _).trans <| by
        rw [abs_mul, abs_of_nonneg hp0]
        exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hp1)
    have hB_sqrt := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
      (Nat.cast_nonneg T) has_pos (Nat.cast_le.mpr has_le_t)))
      (mul_nonneg (mul_nonneg (by norm_num) h1mg_pos.le) hBL_nn :
        0 ≤ (1 / 100 : ℝ) * (1 - M.γ) * BL_val)
    have hm1_t : (m : ℝ) * (H / (t : ℝ)) * B₀ ≤ (m : ℝ) * (H / (a s : ℝ)) * B₀ := by gcongr
    have h1 : 2 * (H / (a s : ℝ)) ≤ H ^ 2 / (a s : ℝ) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith only [hH_ge2]) has_pos.le
    linarith only [htri, hm1_t, hB_sqrt,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)) hB₀_nn,
      hW_bd t (Finset.mem_Icc.mpr ⟨ha0_le_as.trans has_le_t, ht_le_T⟩),
      hW_bd (a s) (Finset.mem_Icc.mpr ⟨ha0_le_as, has_le_t.trans ht_le_T⟩)]
  have hS_occ : |∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α d k t *
        (M.occDiffFn β i ζ y (x (k - 1), x k) * Δ i (k - 1) y)| ≤
      (1 / 100) * (1 - M.γ) * B s + 2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ((1 / ξ) * B s) +
        2 * (m : ℝ) * (H ^ 2 / (a s : ℝ)) * B₀ := by
    rw [show (∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α d k t *
          (M.occDiffFn β i ζ y (x (k - 1), x k) * Δ i (k - 1) y)) =
        (∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α d k t *
          tdTrunc (B s) (Δ i (k - 1 - m) y) * M.occDiffFn β i ζ y (x (k - 1), x k)) +
        ∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α d k t * M.occDiffFn β i ζ y (x (k - 1), x k) *
          (Δ i (k - 1) y - tdTrunc (B s) (Δ i (k - 1 - m) y)) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hlag : |∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α d k t * M.occDiffFn β i ζ y
          (x (k - 1), x k) * (Δ i (k - 1) y - tdTrunc (B s) (Δ i (k - 1 - m) y))| ≤
        2 * (m : ℝ) * (H ^ 2 / (a s : ℝ)) * B₀ := by
      have hsum_bd : |∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α d k t * M.occDiffFn β i ζ y
            (x (k - 1), x k) * (Δ i (k - 1) y - tdTrunc (B s) (Δ i (k - 1 - m) y))| ≤
          ((m : ℝ) * B₀) * ∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α d k t * α (k - 1 - m) := by
        calc _ ≤ ∑ k ∈ Finset.Icc (a s + 1) t, |tdStepWeight α d k t * M.occDiffFn β i ζ y
                (x (k - 1), x k) * (Δ i (k - 1) y - tdTrunc (B s) (Δ i (k - 1 - m) y))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc (a s + 1) t, ((m : ℝ) * B₀) *
                (tdStepWeight α d k t * α (k - 1 - m)) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk
              have hdiff_le : |Δ i (k - 1) y - tdTrunc (B s) (Δ i (k - 1 - m) y)| ≤
                  (m : ℝ) * α (k - 1 - m) * B₀ := by
                dsimp only [Δ]
                rw [← tdTrunc_eq_self (hIH (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) i y)]
                exact (abs_tdTrunc_sub_le (B s) _ _).trans (by
                  simpa only [sub_sub_sub_cancel_right] using
                    M.abs_betaHopTDValueIter_sub_lag_le β i hτ ζ hα_bds hα_anti x (by omega) y)
              rw [abs_mul, abs_mul, abs_of_nonneg (hwnn k t)]
              exact (mul_le_mul (mul_le_mul_of_nonneg_left (M.abs_occDiffFn_le_one hMC β i hζ y _)
                (hwnn k t)) hdiff_le (abs_nonneg _) (mul_nonneg (hwnn k t) zero_le_one)).trans_eq
                (by ring)
          _ = _ := (Finset.mul_sum ..).symm
      exact hsum_bd.trans ((mul_le_mul_of_nonneg_left
        ((sum_tdStepWeight_stepSize_mul_lag_le hd_pos hd_le1 hHd_ge2 ht₀_ge hm2 (a s) t).trans
          (div_le_div_of_nonneg_left (by positivity) has_pos (Nat.cast_le.mpr has_le_t)))
        (mul_nonneg (Nat.cast_nonneg m) hB₀_nn)).trans_eq (by ring))
    exact (abs_add_le _ _).trans (add_le_add (hE2 t ht i y) hlag)
  let ind : ℕ → ℝ := fun k ↦ @ite _ (proj (x (k - 1)) = y) (Classical.propDecidable _) 1 0
  have hS_γ : |∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α d k t * (@ite _ (proj (x (k - 1)) = y)
        (Classical.propDecidable _) (M.γ * Δ i (k - 1) (proj (x k))) 0)| ≤
      M.γ * B s * (1 - tdProdDecay α d (a s) t) +
        B s * ((1 / 100) * (1 - M.γ) + 2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * (1 / ξ)) := by
    have hpt : ∀ k ∈ Finset.Icc (a s + 1) t, |tdStepWeight α d k t * (@ite _ (proj (x (k - 1)) = y)
        (Classical.propDecidable _) (M.γ * Δ i (k - 1) (proj (x k))) 0)| ≤
        M.γ * B s * (tdStepWeight α d k t * ind k) := fun k hk ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk
      by_cases hy : proj (x (k - 1)) = y
      · simp only [ind, hy, ↓reduceIte, mul_one]; rw [abs_mul, abs_mul, abs_of_nonneg (hwnn k t),
          abs_of_nonneg M.γ_nonneg]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hIH (k - 1)
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) i _) M.γ_nonneg) (hwnn k t)).trans_eq (by ring)
      · simp only [ind, hy, ↓reduceIte, mul_zero, abs_zero, le_rfl]
    have hsum_ite : (∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α d k t * ind k) =
        (1 - tdProdDecay α d (a s) t) - ∑ k ∈ Finset.Icc (a s + 1) t,
          tdStepWeight α d k t * M.occDiffFn β i ζ y (x (k - 1), x k) := by
      have hterm : ∀ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α d k t * ind k =
          tdStepWeight α d k t * d - tdStepWeight α d k t * M.occDiffFn β i ζ y (x (k - 1), x k) :=
        fun k _ ↦ by dsimp only [ind, proj]; rw [M.occDiffFn_def]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm _ d]
      linarith only [tdProdDecay_add_sum_stepWeight_mul α d has_le_t]
    have hγB : M.γ * B s ≤ B s := mul_le_of_le_one_left (hB_nn s) M.γ_lt_one.le
    have hocc_mul := mul_le_mul hγB (hE3 t ht i y) (abs_nonneg _) (hB_nn s)
    calc _ ≤ ∑ k ∈ Finset.Icc (a s + 1) t, M.γ * B s * (tdStepWeight α d k t * ind k) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
      _ = M.γ * B s * (1 - tdProdDecay α d (a s) t) - M.γ * B s * ∑ k ∈ Finset.Icc (a s + 1) t,
            tdStepWeight α d k t * M.occDiffFn β i ζ y (x (k - 1), x k) := by
          rw [← Finset.mul_sum, hsum_ite, mul_sub]
      _ ≤ M.γ * B s * (1 - tdProdDecay α d (a s) t) + M.γ * B s * |∑ k ∈ Finset.Icc (a s + 1) t,
            tdStepWeight α d k t * M.occDiffFn β i ζ y (x (k - 1), x k)| := by
          linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (∑ k ∈ Finset.Icc (a s + 1) t,
            tdStepWeight α d k t * M.occDiffFn β i ζ y (x (k - 1), x k)))
            (mul_nonneg M.γ_nonneg (hB_nn s))]
      _ ≤ _ := by linarith only [hocc_mul]
  have hp_917 := tdProdDecay_stepSize_le_nine_div_seventeen (by linarith only [hH_ge2]) hd_pos
    ht₀_pos M.γ_lt_one hHd_21mg has_le_t (fun j _ ↦ (hstep_bds j).2) (hexp_step t ht)
  have hΔ_as : |tdProdDecay α d (a s) t * Δ i (a s) y| ≤ tdProdDecay α d (a s) t * B s := by
    rw [abs_mul, abs_of_nonneg hp0]; exact mul_le_mul_of_nonneg_left
      (hIH (a s) (Finset.mem_Icc.mpr ⟨le_rfl, has_le_t.trans ht_le_T⟩) i y) hp0
  have hmain_bd : |Δ i t y| ≤ tdProdDecay α d (a s) t * B s + M.γ * B s *
      (1 - tdProdDecay α d (a s) t) +
      (2 * ((1 / 100) * (1 - M.γ) * BL_val * √((T : ℝ) / (a s : ℝ))) +
        (1 / 100) * (1 - M.γ) * B s + B s * ((1 / 100) * (1 - M.γ)) +
        3 * (m : ℝ) * (H ^ 2 / (a s : ℝ)) * B₀ +
        (4 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ((1 / ξ) * B₀) +
          2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ((1 / ξ) * B s) +
          B s * (2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * (1 / ξ)))) := by
    have hunroll := M.tdError_epoch_unroll hMC hσ β i τ hζ α x has_le_t y
    dsimp only [Δ] at *
    rw [hunroll, show (∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α d k t *
        (M.occDiffFn β i ζ y (x (k - 1), x k) * Δ i (k - 1) y + @ite _ (proj (x (k - 1)) = y)
          (Classical.propDecidable _) (M.γ * Δ i (k - 1) (proj (x k))) 0)) =
      (∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α d k t *
        (M.occDiffFn β i ζ y (x (k - 1), x k) * Δ i (k - 1) y)) +
      ∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α d k t * (@ite _ (proj (x (k - 1)) = y)
        (Classical.propDecidable _) (M.γ * Δ i (k - 1) (proj (x k))) 0) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _]
    linarith only [(abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hΔ_as hW_pair)) ((abs_add_le _ _).trans (add_le_add hS_occ hS_γ)))]
  have hcontr : tdProdDecay α d (a s) t * B s + M.γ * B s * (1 - tdProdDecay α d (a s) t) ≤
      (1 - 8 / 17 * (1 - M.γ)) * B s := by
    rw [← betaHopTDStepSizeSeq_eq_tdStepSize K₂ H T] at hp_917
    rw [show tdProdDecay α d (a s) t * B s + M.γ * B s * (1 - tdProdDecay α d (a s) t) =
      (M.γ + (1 - M.γ) * tdProdDecay α d (a s) t) * B s by ring]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left hp_917 h1mg_pos.le]) (hB_nn s)
  have hmix_Bs : 4 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ((1 / ξ) * B₀) +
        2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ((1 / ξ) * B s) +
        B s * (2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * (1 / ξ)) ≤
      8 * K₁ * Real.exp (-(m : ℝ) / K₂) * (1 / ξ) * B₀ := by
    set c := K₁ * Real.exp (-(m : ℝ) / K₂) * (1 / ξ)
    have h1 : 4 * c * B₀ + 4 * c * B s ≤ 4 * c * B₀ + 4 * c * B₀ := by gcongr
    linarith only [h1]
  have h1 := mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (1 / 100 : ℝ) * (1 - M.γ))
  have h53 := mul_le_mul_of_nonneg_right (by norm_num : (53 / 1000 : ℝ) ≤ 6 / 85)
    (mul_nonneg h1mg_pos.le (hB_nn s))
  exact (by linarith only [hmain_bd, hcontr, h1, hdrift, hmix_Bs, hmix_bd, h53] :
    |Δ i t y| ≤ (1 - 2 * (1 - M.γ) / 5) * B s).trans_eq hB_step

omit [Nonempty V] in
private lemma betaHop_occDiff_biUnion_meas_le
    [DecidableEq (JointAction A)] [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (hMC : HasExplorativeBasePolicy M) {σ K₁ K₂ ξ : ℝ} (hK₁ : 0 < K₁)
    (hξ : 0 < ξ) (β : ℕ) [∀ i, Fintype (BHLoc G S A β i)] {ζ : Policy V S A}
    (hζ : IsPolicySigmaRegular σ ζ) (hmix : ∀ (z' : JointState S × JointAction A) (t : ℕ),
      tvDistVec (((M.stateActionTransMat ζ) ^ t) z') (M.stateActionStationary ζ) ≤
        K₁ * Real.exp (-(t : ℝ) / K₂))
    (hξ_le : ∀ (i : V) (z_loc : BHLoc G S A β i), ξ ≤ M.betaHopMarginalDist ζ β i z_loc)
    (ν : Measure (JointState S × JointAction A)) [IsProbabilityMeasure ν]
    {H A₀ P δ : ℝ} {T L m : ℕ} {a : ℕ → ℕ} (hAT_pos : 0 < A₀ * (T : ℝ)) (hP_nn : 0 ≤ P)
    (hP_eq : P = 2 * ((m : ℝ) + 1) * ((A₀ * (T : ℝ)) ^ 3)⁻¹)
    (ht₀_ge : 4 * H ≤ betaHopTDThreshold (T : ℝ) K₂ H) (ha0_ge : m + 1 ≤ a 0) (ha_mono : Monotone a)
    (hZcard_le : ∀ i : V, (Fintype.card (BHLoc G S A β i) : ℝ) ≤ 1 / ξ)
    (hd_bds : ∀ (i : V) (y : BHLoc G S A β i), 0 < M.betaHopMarginalDist ζ β i y ∧
      M.betaHopMarginalDist ζ β i y ≤ 1 ∧ 2 ≤ H * M.betaHopMarginalDist ζ β i y)
    (hα_bds : ∀ j, 0 ≤ betaHopTDStepSizeSeq K₂ H T j ∧ betaHopTDStepSizeSeq K₂ H T j ≤ 1)
    (hpref : (L : ℝ) * ((Fintype.card V : ℝ) * ((1 / ξ) * (T : ℝ) * P)) ≤ δ / 3)
    (g : ℕ → (i : V) → BHLoc G S A β i → ℕ → (ℕ → JointState S × JointAction A) → ℝ)
    (Bg : ℕ → ℝ) (hBg : ∀ s < L, 0 < Bg s)
    (hg_meas : ∀ s < L, ∀ (i : V) (y : BHLoc G S A β i), ∀ k ∈ Finset.Icc (a s + 1) T,
      StronglyMeasurable[Filtration.piLE (k - 1 - m)] (fun x ↦ g s i y k x))
    (hg_bdd : ∀ s < L, ∀ (i : V) (y : BHLoc G S A β i), ∀ k ∈ Finset.Icc (a s + 1) T,
      ∀ x, |g s i y k x| ≤ Bg s)
    (hE_bd : ∀ s < L, ∀ t ∈ Finset.Icc (a (s + 1)) T, 3 * Real.log (A₀ * (T : ℝ)) ≤
      ((1 / 100) * (1 - M.γ) * Bg s) ^ 2 /
        (8 * ((m : ℝ) + 1) * ((H ^ 2 / (t : ℝ)) * (Bg s) ^ 2))) :
    (markovChainLaw ν (Matrix.rowStochastic.toKernel (M.stateActionRowStochastic ζ))).real
      (⋃ s ∈ Finset.range L, ⋃ i : V, ⋃ y : BHLoc G S A β i, ⋃ t ∈ Finset.Icc (a (s + 1)) T,
        {x | (1 / 100) * (1 - M.γ) * Bg s + 2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ((1 / ξ) * Bg s) ≤
          |∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight (betaHopTDStepSizeSeq K₂ H T)
              (M.betaHopMarginalDist ζ β i y) k t *
            g s i y k x * M.occDiffFn β i ζ y (x (k - 1), x k)|}) ≤ δ / 3 := by
  classical
  set α := betaHopTDStepSizeSeq K₂ H T
  set μlaw := markovChainLaw ν (Matrix.rowStochastic.toKernel (M.stateActionRowStochastic ζ))
  have h1mg_pos : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  refine ((measureReal_biUnion_finset_le (Finset.range L) _).trans
    (Finset.sum_le_sum fun s hs ↦ ?_)).trans
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; exact hpref)
  have hsL := Finset.mem_range.mp hs; have hBg_pos := hBg s hsL
  refine measureReal_biUnion_V_Zloc_Icc_le (fun i ↦ BHLoc G S A β i)
    (by have := ha0_ge; have := ha_mono (Nat.zero_le (s + 1)); omega) hP_nn hZcard_le μlaw _
    fun i y t ht ↦ ?_
  obtain ⟨hd_pos, hd_le1, hHd⟩ := hd_bds i y; set d := M.betaHopMarginalDist ζ β i y
  have hw_nn : ∀ k, 0 ≤ tdStepWeight α d k t := fun k ↦ tdStepWeight_nonneg
    (hα_bds (k - 1)).1 fun j _ ↦ (mul_le_of_le_one_left hd_pos.le (hα_bds j).2).trans hd_le1
  have has_lt_t : a s ≤ t := (ha_mono (Nat.le_succ s)).trans (Finset.mem_Icc.mp ht).1
  by_cases hast : a s + 1 ≤ t
  · exact M.betaHop_azuma_stepWeight_le hMC hξ β hζ hmix hξ_le ν hK₁ hAT_pos hP_eq ht₀_ge
      (by have := ha0_ge; have := ha_mono (Nat.zero_le s); omega) hast
      hBg_pos.le (by positivity) i y hd_pos hd_le1 hHd hα_bds
      (fun k x p ↦ tdStepWeight α d k t * g s i y k x * M.occDiffFn β i ζ y p)
      (fun k hk _ ↦ (stronglyMeasurable_const.mul (hg_meas s hsL i y k
        (Finset.Icc_subset_Icc le_rfl (Finset.mem_Icc.mp ht).2 hk))).mul stronglyMeasurable_const)
      (fun k hk x p ↦ by
        rw [mul_assoc, abs_mul, abs_of_nonneg (hw_nn k), abs_mul]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul (hg_bdd s hsL i y k
          (Finset.Icc_subset_Icc le_rfl (Finset.mem_Icc.mp ht).2 hk) x)
          (M.abs_occDiffFn_le_one hMC β i hζ y p) (abs_nonneg _) hBg_pos.le).trans_eq (mul_one _))
          (hw_nn k))
      (fun k _ x ↦ by
        change stationaryPairExpect (M.stateActionTransMat ζ) (M.stateActionStationary ζ)
          ((tdStepWeight α d k t * g s i y k x) • M.occDiffFn β i ζ y) = 0
        rw [stationaryPairExpect_smul, M.stationaryPairExpect_occDiff_eq_zero hMC β i hζ y,
          mul_zero])
      (hE_bd s hsL t ht)
  · have hempty : {x : ℕ → JointState S × JointAction A |
        (1 / 100) * (1 - M.γ) * Bg s + 2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ((1 / ξ) * Bg s) ≤
          |∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α d k t *
            g s i y k x * M.occDiffFn β i ζ y (x (k - 1), x k)|} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        Finset.Icc_eq_empty hast, Finset.sum_empty, abs_zero]
      positivity
    rw [hempty, measureReal_empty]; exact hP_nn

end NetworkMDPPolicyEval

namespace NetworkMDP

/-- Finite-sample high-probability policy-evaluation guarantee for $\beta$-hop Localized TD(0)
(`alg:beta-hop-TD-0`) given explicit geometric mixing constants `(K₁, K₂, ξ)` matching
`network-assp:geometric-mixing` (`thm:beta-hop-policy-evaluation`). -/
theorem thm_beta_hop_policy_evaluation_of_mixing
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)] [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (hMC : HasExplorativeBasePolicy M)
    {σ : ℝ} (hσ : 0 ≤ σ) {τ : ℝ} (hτ : 0 ≤ τ)
    {K₁ K₂ ξ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 1 ≤ K₂) (hξ : 0 < ξ) (β : ℕ)
    {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ) (hζ_loc : IsKappaHopPolicy G β ζ)
    (hmix : ∀ (z' : JointState S × JointAction A) (t : ℕ),
      tvDistVec (((M.stateActionTransMat ζ) ^ t) z') (M.stateActionStationary ζ) ≤
        K₁ * Real.exp (-(t : ℝ) / K₂))
    (hξ_le : ∀ (i : V) (z_loc : BetaHopState G S β i × BetaHopAction G A β i),
      ξ ≤ M.betaHopMarginalDist ζ β i z_loc)
    {ν' μ : ℝ} (hν' : 0 < ν') (hQ : IsQDecay G ν' μ (fun r s a ↦ M.localQFn r τ ζ s a))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {T : ℕ} (hT : M.betaHopTDEvalBound K₁ K₂ ξ β τ ν' μ δ ≤ T)
    (ν : Measure (JointState S × JointAction A)) [IsProbabilityMeasure ν] :
    1 - δ ≤
      (markovChainLaw ν (Matrix.rowStochastic.toKernel (M.stateActionRowStochastic ζ))).real
        {x : ℕ → JointState S × JointAction A |
          ∀ (i : V) (s : JointState S) (a : JointAction A),
            |M.localQFn i τ ζ s a -
                M.betaHopTD β i τ ζ
                  (betaHopTDStepSizeSeq K₂ (2 / ((1 - M.γ) * ξ)) T) x T
                  (betaHopProj G S A β i (s, a))| ≤
              (2 * ν' / (1 - M.γ)) / ((β : ℝ) + 1) ^ μ} := by
  classical
  set H : ℝ := 2 / ((1 - M.γ) * ξ); set α := betaHopTDStepSizeSeq K₂ H T
  set μlaw := markovChainLaw ν (Matrix.rowStochastic.toKernel (M.stateActionRowStochastic ζ))
  set ε_tgt : ℝ := ν' / ((1 - M.γ) * ((β : ℝ) + 1) ^ μ)
  set B₀ : ℝ := M.tdEffRewardBound τ / (1 - M.γ)
  have h1mg_pos : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  have h1mg_le : 1 - M.γ ≤ 1 := sub_le_self 1 M.γ_nonneg
  have hδ := inv_exp_card_mul_prod_card_pos A σ; have hpi := mem_piDelta_of_isPolicySigmaRegular hζ
  have hξ1 : ξ ≤ 1 := by
    let i₀ := Classical.arbitrary V
    let z₀ := betaHopProj G S A β i₀
      (fun k ↦ Classical.arbitrary (S k), fun k ↦ Classical.arbitrary (A k))
    exact (hξ_le i₀ z₀).trans ((M.betaHopMarginalDist_isProbDist hMC hδ hpi β i₀).le_one z₀)
  have hH_ge2 : 2 ≤ H := (le_div_iff₀ (by positivity)).mpr <| by
    have h := (mul_le_of_le_one_left hξ.le h1mg_le).trans hξ1; nlinarith only [h]
  have hα_bds := @betaHopTDStepSizeSeq_bounds K₂ H (by linarith only [hH_ge2]) T
  have hB₀_nn : 0 ≤ B₀ := div_nonneg (M.tdEffRewardBound_nonneg hτ) h1mg_pos.le
  have hΦ_pos : 0 < ((β : ℝ) + 1) ^ μ := by positivity
  have htarget_eq : (2 * ν' / (1 - M.γ)) / ((β : ℝ) + 1) ^ μ = 2 * ε_tgt := by
    dsimp only [ε_tgt]; rw [div_div]; ring
  by_cases htriv : B₀ ≤ ε_tgt
  · have huniv : {x : ℕ → JointState S × JointAction A | ∀ (i : V) s a,
        |M.localQFn i τ ζ s a - M.betaHopTD β i τ ζ α x T (betaHopProj G S A β i (s, a))| ≤
          (2 * ν' / (1 - M.γ)) / ((β : ℝ) + 1) ^ μ} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro i s a
      set z := betaHopProj G S A β i (s, a)
      have h2 : |M.projFixedQ hMC hσ β i τ hζ z - M.betaHopTD β i τ ζ α x T z| ≤ B₀ := by
        rw [M.projFixedQ_def, M.betaHopTD_def]
        exact abs_sub_le_iff.mpr ⟨by linarith only [M.projFixedU_le hMC hσ β i hτ hζ z,
            M.betaHopTDValueIter_nonneg hτ ζ hα_bds x T z],
          by linarith only [M.projFixedU_nonneg hMC hσ β i hτ hζ z,
            M.betaHopTDValueIter_le hτ ζ hα_bds x T z]⟩
      calc _ ≤ |M.localQFn i τ ζ s a - M.projFixedQ hMC hσ β i τ hζ z| +
            |M.projFixedQ hMC hσ β i τ hζ z - M.betaHopTD β i τ ζ α x T z| := abs_sub_le _ _ _
        _ ≤ ε_tgt + B₀ :=
            add_le_add (M.abs_localQFn_sub_projFixedQ_le hMC hσ β i τ hζ hζ_loc hQ s a) h2
        _ ≤ _ := by linarith only [htriv, htarget_eq]
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]; linarith only [hδ0]
  push Not at htriv
  set Γ := ((β : ℝ) + 1) ^ μ * M.tdEffRewardBound τ / ν'
  set t₀ := betaHopTDThreshold (T : ℝ) K₂ H; set A₀ := 12 * K₂ * (Fintype.card V : ℝ) / (ξ * δ)
  set L := tdStageL M.γ Γ; set m := tdStageM T K₂; set a := tdStageA T K₂ H M.γ Γ
  set B := tdStageB M.γ (M.tdEffRewardBound τ)
  have hT_real : 4 * tdC₀ M.γ K₂ ξ (M.tdEffRewardBound τ) (((β : ℝ) + 1) ^ μ) ν' *
      (Real.log (16 * A₀ * tdC₀ M.γ K₂ ξ (M.tdEffRewardBound τ) (((β : ℝ) + 1) ^ μ) ν')) ^ 2 +
      2000 * tdGamma (((β : ℝ) + 1) ^ μ) (M.tdEffRewardBound τ) ν' * (K₁ + 1) * (K₂ + 1) /
        ((1 - M.γ) ^ 2 * ξ ^ 2) ≤ (T : ℝ) := by
    have hceil : (M.betaHopTDEvalBound K₁ K₂ ξ β τ ν' μ δ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    refine ((Nat.le_ceil _).trans hceil).trans_eq' ?_
    dsimp only [A₀, tdC₀, tdGamma]; field_simp [hν'.ne', h1mg_pos.ne', hξ.ne', hδ0.ne']
  obtain ⟨hB0_pos, hΓ_gt, hA₀_ge, hT_ge4, hlogT_ge1, hC₀_sq, hC₀_log, hT₂_lb, hm_le, hm2,
      hm1_log, hm1_le_T, hexp_m, hL1, hL_le_T, ha0_ge, ha_mono, haL_eq, hB_bds, hBL_le, hBL_ge,
      hB_step, hexp_step, hscale, has_Bs, ha0_lb, ha_pos⟩ :=
    tdStage_setup_bounds h1mg_pos h1mg_le hK₁ hK₂ hξ hξ1 hν' hΦ_pos hδ0 hδ1
      (Nat.one_le_cast.mpr Fintype.card_pos) htriv hT_real
  obtain ⟨hdrift, hmix_bd, hE1_bd, hE2_bd, hE3_bd⟩ :=
    tdStage_drift_mix_azuma_bounds h1mg_pos h1mg_le hK₁ hK₂ hξ hξ1 hν' hΦ_pos hB0_pos hΓ_gt hA₀_ge
      hT_ge4 hlogT_ge1 hC₀_sq hC₀_log hT₂_lb L m a hm_le hm1_log hexp_m hBL_ge ha_mono ha_pos
      has_Bs ha0_lb
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_ge4]
  have hAT_pos : 0 < A₀ * (T : ℝ) := mul_pos (by linarith only [hA₀_ge]) hT_pos
  have hReff_pos : 0 < M.tdEffRewardBound τ := (div_pos_iff_of_pos_right h1mg_pos).mp hB0_pos
  have hZcard_le : ∀ i : V, (Fintype.card (BHLoc G S A β i) : ℝ) ≤ 1 / ξ := fun i ↦
    (le_div_iff₀ hξ).mpr <|
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] :
        (Fintype.card (BHLoc G S A β i) : ℝ) * ξ = ∑ _y : BHLoc G S A β i, ξ).trans_le
        ((Finset.sum_le_sum fun y _ ↦ hξ_le i y).trans_eq
          (M.betaHopMarginalDist_isProbDist hMC hδ hpi β i).sum_eq_one)
  have hd_bds : ∀ (i : V) (y : BHLoc G S A β i), 0 < M.betaHopMarginalDist ζ β i y ∧
      M.betaHopMarginalDist ζ β i y ≤ 1 ∧ 2 ≤ H * M.betaHopMarginalDist ζ β i y := fun i y ↦ by
    refine ⟨hξ.trans_le (hξ_le i y), (M.betaHopMarginalDist_isProbDist hMC hδ hpi β i).le_one y, ?_⟩
    dsimp only [H]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 := (one_le_div hξ).mpr (hξ_le i y)
    nlinarith only [h1mg_le, h1, hξ, div_mul_cancel₀ (M.betaHopMarginalDist ζ β i y) hξ.ne']
  set P : ℝ := 2 * ((m : ℝ) + 1) * ((A₀ * (T : ℝ)) ^ 3)⁻¹
  have hP_nn : 0 ≤ P := by positivity
  have hE_pt_prefactor : (L : ℝ) * ((Fintype.card V : ℝ) * ((1 / ξ) * (T : ℝ) * P)) ≤ δ / 3 := by
    have hA_cube : 6 * ((m : ℝ) + 1) * (L : ℝ) * (Fintype.card V : ℝ) * (T : ℝ) / (ξ * δ) ≤
        (A₀ * (T : ℝ)) ^ 3 := by
      have h1 : 6 * ((m : ℝ) + 1) * (L : ℝ) * (Fintype.card V : ℝ) * (T : ℝ) / (ξ * δ) ≤
          6 * (2 * K₂ * (T : ℝ)) * (T : ℝ) * (Fintype.card V : ℝ) * (T : ℝ) / (ξ * δ) := by gcongr
      have h2 : 6 * (2 * K₂ * (T : ℝ)) * (T : ℝ) * (Fintype.card V : ℝ) * (T : ℝ) / (ξ * δ) =
          A₀ * (T : ℝ) ^ 3 := by dsimp only [A₀]; ring
      have hA_le_cube : A₀ ≤ A₀ ^ 3 :=
        le_self_pow₀ (by linarith only [hA₀_ge] : 1 ≤ A₀) (by norm_num : 3 ≠ 0)
      rw [mul_pow]
      exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right hA_le_cube (by positivity))
    calc _ = (6 * ((m : ℝ) + 1) * (L : ℝ) * (Fintype.card V : ℝ) * (T : ℝ) / (ξ * δ)) *
            (δ / 3) * ((A₀ * (T : ℝ)) ^ 3)⁻¹ := by
          dsimp only [P]; field_simp [hξ.ne', hδ0.ne']; ring
      _ ≤ (A₀ * (T : ℝ)) ^ 3 * (δ / 3) * ((A₀ * (T : ℝ)) ^ 3)⁻¹ := by gcongr
      _ = δ / 3 := by rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero 3 hAT_pos.ne'), one_mul]
  let E1 := ⋃ i : V, ⋃ y : BHLoc G S A β i, ⋃ u ∈ Finset.Icc (a 0) T,
    {x : ℕ → JointState S × JointAction A | (1 / 100) * (1 - M.γ) * B L * √((T : ℝ) / (u : ℝ)) +
        2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ((1 / ξ) * B₀) ≤
      |∑ k ∈ Finset.Icc (m + 1) u, tdStepWeight α (M.betaHopMarginalDist ζ β i y) k u *
          M.tdNoiseFn hMC hσ β i τ hζ y (x (k - 1), x k)|}
  let E2 := ⋃ s ∈ Finset.range L, ⋃ i : V, ⋃ y : BHLoc G S A β i, ⋃ t ∈ Finset.Icc (a (s + 1)) T,
    {x : ℕ → JointState S × JointAction A | (1 / 100) * (1 - M.γ) * B s +
        2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ((1 / ξ) * B s) ≤
      |∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α (M.betaHopMarginalDist ζ β i y) k t *
        tdTrunc (B s) (M.betaHopTDValueIter β i τ ζ α x (k - 1 - m) y -
          M.projFixedU hMC hσ β i τ hζ y) * M.occDiffFn β i ζ y (x (k - 1), x k)|}
  let E3 := ⋃ s ∈ Finset.range L, ⋃ i : V, ⋃ y : BHLoc G S A β i, ⋃ t ∈ Finset.Icc (a (s + 1)) T,
    {x : ℕ → JointState S × JointAction A | (1 / 100) * (1 - M.γ) +
        2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * (1 / ξ) ≤
      |∑ k ∈ Finset.Icc (a s + 1) t, tdStepWeight α (M.betaHopMarginalDist ζ β i y) k t *
        M.occDiffFn β i ζ y (x (k - 1), x k)|}
  have ht₀_ge : 4 * H ≤ t₀ := four_mul_le_betaHopTDThreshold (T : ℝ) K₂ H
  have hBL_pos : 0 < B L := mul_pos
    (pow_pos (by dsimp only [tdStageDecay]; linarith only [h1mg_le]) L) (div_pos hReff_pos h1mg_pos)
  have hE1_meas : μlaw.real E1 ≤ δ / 3 := by
    refine ((measureReal_biUnion_V_Zloc_Icc_le (fun i ↦ BHLoc G S A β i)
      ((Nat.le_add_left 1 m).trans ha0_ge) hP_nn hZcard_le μlaw _ fun i y u hu ↦ ?_).trans
      (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hL1))).trans hE_pt_prefactor
    obtain ⟨hu_ge, _⟩ := Finset.mem_Icc.mp hu
    have hu_pos : 0 < u := Nat.lt_of_lt_of_le (Nat.succ_pos m) (ha0_ge.trans hu_ge)
    obtain ⟨hd_pos, hd_le1, hHd⟩ := hd_bds i y; set d := M.betaHopMarginalDist ζ β i y
    have hw_nn : ∀ k, 0 ≤ tdStepWeight α d k u := fun k ↦ tdStepWeight_nonneg
      (hα_bds (k - 1)).1 fun j _ ↦ (mul_le_of_le_one_left hd_pos.le (hα_bds j).2).trans hd_le1
    exact M.betaHop_azuma_stepWeight_le hMC hξ β hζ hmix hξ_le ν hK₁ hAT_pos rfl ht₀_ge
      le_rfl (ha0_ge.trans hu_ge) hB₀_nn (by have := Nat.cast_pos (α := ℝ).mpr hu_pos; positivity)
      i y hd_pos hd_le1 hHd hα_bds
      (fun k _ p ↦ tdStepWeight α d k u * M.tdNoiseFn hMC hσ β i τ hζ y p)
      (fun _ _ _ ↦ stronglyMeasurable_const)
      (fun k _ _ p ↦ by rw [abs_mul, abs_of_nonneg (hw_nn k)]
                        exact mul_le_mul_of_nonneg_left
                          (M.abs_tdNoiseFn_le hMC hσ β i hτ hζ y p) (hw_nn k))
      (fun k _ _ ↦ by
        change stationaryPairExpect (M.stateActionTransMat ζ) (M.stateActionStationary ζ)
          (tdStepWeight α d k u • M.tdNoiseFn hMC hσ β i τ hζ y) = 0
        rw [stationaryPairExpect_smul, M.stationaryPairExpect_tdNoise_eq_zero, mul_zero])
      (hE1_bd u hu)
  have hE2_meas : μlaw.real E2 ≤ δ / 3 :=
    betaHop_occDiff_biUnion_meas_le M hMC hK₁ hξ β hζ hmix hξ_le ν hAT_pos hP_nn rfl ht₀_ge
      ha0_ge ha_mono hZcard_le hd_bds hα_bds hE_pt_prefactor
      (fun s i y k x ↦ tdTrunc (B s) (M.betaHopTDValueIter β i τ ζ α x (k - 1 - m) y -
        M.projFixedU hMC hσ β i τ hζ y)) B
      (fun s _ ↦ mul_pos (pow_pos (by dsimp only [tdStageDecay]; linarith only [h1mg_le]) s)
        (div_pos hReff_pos h1mg_pos))
      (fun s _ i y k _ ↦ (continuous_tdTrunc (B s)).comp_stronglyMeasurable
        ((M.stronglyMeasurable_piLE_betaHopTDValueIter β i τ ζ α (k - 1 - m) y).sub
          stronglyMeasurable_const))
      (fun s _ _ _ _ _ _ ↦ abs_tdTrunc_le (hB_bds s).1 _) hE2_bd
  have hE3_meas : μlaw.real E3 ≤ δ / 3 := by
    simpa only [E3, mul_one, one_mul] using
      betaHop_occDiff_biUnion_meas_le M hMC hK₁ hξ β hζ hmix hξ_le ν hAT_pos hP_nn rfl ht₀_ge
        ha0_ge ha_mono hZcard_le hd_bds hα_bds hE_pt_prefactor (fun _ _ _ _ _ ↦ (1 : ℝ))
        (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) (fun _ _ _ _ _ _ ↦ stronglyMeasurable_const)
        (fun _ _ _ _ _ _ ↦ by norm_num)
        (fun s hs t ht ↦ by simpa only [mul_one, one_pow] using hE3_bd s hs t ht)
  let E_good : Set (ℕ → JointState S × JointAction A) :=
    {x | ∀ (i : V) (s : JointState S) (a_act : JointAction A),
      |M.localQFn i τ ζ s a_act - M.betaHopTD β i τ ζ α x T (betaHopProj G S A β i (s, a_act))| ≤
        (2 * ν' / (1 - M.γ)) / ((β : ℝ) + 1) ^ μ}
  have hE_good_meas : MeasurableSet E_good := by
    rw [show E_good = ⋂ i : V, ⋂ s : JointState S, ⋂ a_act : JointAction A,
        {x | |M.localQFn i τ ζ s a_act - M.betaHopTD β i τ ζ α x T
            (betaHopProj G S A β i (s, a_act))| ≤ (2 * ν' / (1 - M.γ)) / ((β : ℝ) + 1) ^ μ} by
      dsimp only [E_good]; ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun s ↦
      MeasurableSet.iInter fun a_act ↦ ?_
    have hm_iter := (M.stronglyMeasurable_piLE_betaHopTDValueIter β i τ ζ α T
      (betaHopProj G S A β i (s, a_act))).measurable.mono (Filtration.le _ T) le_rfl
    have hm_td : Measurable (fun x ↦ M.betaHopTD β i τ ζ α x T
        (betaHopProj G S A β i (s, a_act))) := by
      have heq : (fun x ↦ M.betaHopTD β i τ ζ α x T (betaHopProj G S A β i (s, a_act))) =
          fun x ↦ M.betaHopTDValueIter β i τ ζ α x T (betaHopProj G S A β i (s, a_act)) -
            (Fintype.card V : ℝ) * τ * InformationTheory.pmfShannonEntropyReal
              (betaHopLocPolicy G β i ζ (betaHopProj G S A β i (s, a_act)).1) :=
        funext fun x ↦ M.betaHopTD_def β i τ ζ α x T _
      rw [heq]; exact hm_iter.sub measurable_const
    exact (continuous_abs.measurable.comp (measurable_const.sub hm_td)) measurableSet_Iic
  have hcompl_sub : E_goodᶜ ⊆ E1 ∪ E2 ∪ E3 := by
    intro x hx; by_contra hnot; simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hnot1, hnot2⟩, hnot3⟩
    have hind : ∀ s ≤ L, ∀ u ∈ Finset.Icc (a s) T, ∀ (i : V) (y : BHLoc G S A β i),
        |M.betaHopTDValueIter β i τ ζ α x u y - M.projFixedU hMC hσ β i τ hζ y| ≤ B s := by
      intro s hs; induction s with
      | zero =>
        intro u _ i y
        have hB0_eq : B 0 = B₀ := by dsimp only [B, tdStageB, B₀]; rw [pow_zero, one_mul]
        rw [hB0_eq]
        have hu1 := M.betaHopTDValueIter_le hτ ζ hα_bds x u y
        have hu0 := M.betaHopTDValueIter_nonneg hτ ζ hα_bds x u y
        have hp0 := M.projFixedU_nonneg hMC hσ β i hτ hζ y
        have hp1 := M.projFixedU_le hMC hσ β i hτ hζ y
        exact abs_sub_le_iff.mpr ⟨by linarith only [hu1, hp0], by linarith only [hu0, hp1]⟩
      | succ s ih =>
        exact betaHop_stage_induction_step M hMC hσ hτ β hζ hK₁ hξ hξ_le T m a B s
          ha0_ge hm2 ha_mono (fun u ↦ (hB_bds u).1) (hB_bds s).2 (hB_step s)
          (hexp_step s hs) (hB_bds L).1 (hscale s hs) (hdrift s hs) (hmix_bd s hs) x
          (ih (Nat.le_of_lt hs))
          (fun u hu i y ↦ not_lt.mp fun hgt ↦ hnot1 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
            ⟨y, Set.mem_iUnion₂.mpr ⟨u, hu, hgt.le⟩⟩⟩))
          (fun t ht i y ↦ not_lt.mp fun hgt ↦ hnot2 (Set.mem_iUnion₂.mpr
            ⟨s, Finset.mem_range.mpr hs, Set.mem_iUnion.mpr
              ⟨i, Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion₂.mpr ⟨t, ht, hgt.le⟩⟩⟩⟩))
          (fun t ht i y ↦ not_lt.mp fun hgt ↦ hnot3 (Set.mem_iUnion₂.mpr
            ⟨s, Finset.mem_range.mpr hs, Set.mem_iUnion.mpr
              ⟨i, Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion₂.mpr ⟨t, ht, hgt.le⟩⟩⟩⟩))
    have hΔT := hind L le_rfl T (Finset.mem_Icc.mpr ⟨haL_eq.le, le_rfl⟩)
    apply hx; intro i s a_act; set z := betaHopProj G S A β i (s, a_act)
    have h2 : |M.projFixedQ hMC hσ β i τ hζ z - M.betaHopTD β i τ ζ α x T z| ≤ ε_tgt := by
      rw [M.projFixedQ_def, M.betaHopTD_def, sub_sub_sub_cancel_right, ← neg_sub, abs_neg]
      exact (hΔT i z).trans hBL_le
    calc _ ≤ |M.localQFn i τ ζ s a_act - M.projFixedQ hMC hσ β i τ hζ z| +
          |M.projFixedQ hMC hσ β i τ hζ z - M.betaHopTD β i τ ζ α x T z| := abs_sub_le _ _ _
      _ ≤ ε_tgt + ε_tgt :=
          add_le_add (M.abs_localQFn_sub_projFixedQ_le hMC hσ β i τ hζ hζ_loc hQ s a_act) h2
      _ = _ := by rw [htarget_eq]; ring
  have hbad_le : μlaw.real E_goodᶜ ≤ δ :=
    (measureReal_mono hcompl_sub).trans ((measureReal_union_le (μ := μlaw) (E1 ∪ E2) E3).trans
      (by linarith only [measureReal_union_le (μ := μlaw) E1 E2, hE1_meas, hE2_meas, hE3_meas]))
  have hcompl := measureReal_compl (μ := μlaw) hE_good_meas
  have huniv1 : μlaw.real Set.univ = 1 := by simp [measureReal_def]
  change 1 - δ ≤ μlaw.real E_good
  linarith only [hbad_le, hcompl, huniv1]

/-- Finite-sample high-probability policy-evaluation guarantee for $\beta$-hop Localized TD(0)
(`alg:beta-hop-TD-0`, `thm:beta-hop-policy-evaluation`): under `HasExplorativeBasePolicy M`,
there exists a mixing parameter $K_2 \ge 1$ depending only on $(M, \sigma)$ such that for every
$\beta \in \mathbb{N}$, $\nu' > 0$, $\mu$, and $\delta \in (0, 1)$, there exists $T_{\mathrm{eval}}$
(given explicitly by `M.betaHopTDEvalBound`) such that running `M.betaHopTD` for $T \ge
T_{\mathrm{eval}}$ steps with polynomial step size `betaHopTDStepSizeSeq` achieves error at most
$\frac{2\nu'}{1-\gamma}(\beta + 1)^{-\mu}$ with probability at least $1 - \delta$. -/
theorem thm_beta_hop_policy_evaluation
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)] [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (hMC : HasExplorativeBasePolicy M)
    {σ : ℝ} (hσ : 0 ≤ σ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ K₂ : ℝ, 1 ≤ K₂ ∧
      ∀ (β : ℕ) {ν' μ δ : ℝ}, 0 < ν' → 0 < δ → δ < 1 →
        ∃ T_eval : ℕ,
          ∀ {ζ : Policy V S A}, IsPolicySigmaRegular σ ζ → IsKappaHopPolicy G β ζ →
            IsQDecay G ν' μ (fun r s a ↦ M.localQFn r τ ζ s a) →
            ∀ (T : ℕ), T_eval ≤ T →
              ∀ (ν : Measure (JointState S × JointAction A)) [IsProbabilityMeasure ν],
                1 - δ ≤
                  (markovChainLaw ν
                    (Matrix.rowStochastic.toKernel (M.stateActionRowStochastic ζ))).real
                    {x : ℕ → JointState S × JointAction A |
                      ∀ (i : V) (s : JointState S) (a : JointAction A),
                        |M.localQFn i τ ζ s a -
                            M.betaHopTD β i τ ζ
                              (betaHopTDStepSizeSeq K₂ (2 / ((1 - M.γ) * M.xiMix σ β)) T)
                              x T (betaHopProj G S A β i (s, a))| ≤
                          (2 * ν' / (1 - M.γ)) / ((β : ℝ) + 1) ^ μ} := by
  obtain ⟨K₁, hK₁, K₂, hK₂, hmix_all, hξ_all⟩ := M.stateAction_geometric_mixing hMC hσ
  refine ⟨K₂, hK₂, fun β ν' μ δ hν' hδ0 hδ1 ↦
    ⟨M.betaHopTDEvalBound K₁ K₂ (M.xiMix σ β) β τ ν' μ δ, fun {ζ} hζ hζ_loc hQ T hT ν _ ↦ ?_⟩⟩
  obtain ⟨hξ_pos, hξ_le⟩ := hξ_all β
  exact M.thm_beta_hop_policy_evaluation_of_mixing hMC hσ hτ hK₁ hK₂ hξ_pos β hζ hζ_loc
    (hmix_all ζ hζ).2.2.2.2.2.2.1 (hξ_le ζ hζ) hν' hQ hδ0 hδ1 hT ν

end NetworkMDP

end PolicyEvaluationProof

end Papers.arxiv_2211_17116
