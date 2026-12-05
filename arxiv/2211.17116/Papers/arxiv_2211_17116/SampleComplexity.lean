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

public import Papers.arxiv_2211_17116.Convergence
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Sample Complexity of Localized Policy Iteration with Localized TD(0)

This module derives explicit non-asymptotic upper bounds for the $\beta$-hop Localized TD(0)
policy-evaluation horizon (`NetworkMDP.betaHopTDEvalBound`) matching `\eqref{eq:T_eval}` and
formalizes the end-to-end sample complexity guarantee of Localized Policy Iteration (`alg:SVI`)
paired with $\beta$-hop Localized TD(0) (`cor:convergence_with_localized_td`,
`\eqref{eq:sample_complexity}`) in both general-$\mu$ and explicit `Real.logb 2` (`muLPI`) forms
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_17116.NetworkMDP.xiMix_le_one`,
  `Papers.arxiv_2211_17116.NetworkMDP.tdEffRewardBound_ge_rBar`: auxiliary bounds on the uniform
  $\beta$-hop stationary-visitation infimum and effective reward bound.
* `Papers.arxiv_2211_17116.NetworkMDP.betaHopTDEvalBound_le`,
  `Papers.arxiv_2211_17116.NetworkMDP.betaHopTDEvalBound_polylog_le`: explicit non-asymptotic
  two-term upper bound matching `\eqref{eq:T_eval}` and polylogarithmic total-step upper bound.
* `Papers.arxiv_2211_17116.NetworkMDP.cor_convergence_with_localized_td`,
  `Papers.arxiv_2211_17116.NetworkMDP.cor_convergence_with_localized_td_logb`: high-probability
  $\varepsilon$-optimality and explicit sample complexity upper bound for Localized Policy
  Iteration with $\beta$-hop Localized TD(0) (`cor:convergence_with_localized_td`).

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`):

* Section 4.1 (, `\eqref{eq:sample_complexity}`):
  `NetworkMDP.cor_convergence_with_localized_td`,
  `NetworkMDP.cor_convergence_with_localized_td_logb`.
* Section 4.2 (`\eqref{eq:T_eval}`): `NetworkMDP.betaHopTDEvalBound_le`,
  `NetworkMDP.betaHopTDEvalBound_polylog_le`.

## Formalization Notes

*  inherits the repaired decay constant
  $\nu'_{\mathrm{rep}} = \bar{r}\frac{4 - \gamma}{4 - 5\gamma}$ (`nuPrimeRep`), both row-sum and
  column-sum bounds on `M.transTVMat`, the localization condition $\kappa \le \beta$, and the
  strict temperature threshold $40 \nu'_{\mathrm{rep}} \mathcal{A}_{\max}^2 e < \tau$ in
  `cor_convergence_with_localized_td_logb`.
-/

public section

open scoped BigOperators ENNReal NNReal Matrix
open Finset MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2211_17116

section TDEvalBounds

/-- The uniform $\beta$-hop marginal stationary-distribution infimum `M.xiMix σ β` is at most `1`
under `HasExplorativeBasePolicy M` and `0 ≤ σ`. -/
lemma NetworkMDP.xiMix_le_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] [DecidableEq (JointState S)]
    (M : NetworkMDP V G S A) (hMC : HasExplorativeBasePolicy M)
    {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) :
    M.xiMix σ β ≤ 1 := by
  classical
  let ζ₀ : Policy V S A := uniformPolicy V S A
  have hζ₀ : IsPolicySigmaRegular σ ζ₀ := uniformPolicy_isPolicySigmaRegular S A hσ
  have hδ : 0 < (Real.exp ((Fintype.card V : ℝ) * σ) * ∏ i : V, (Fintype.card (A i) : ℝ))⁻¹ :=
    inv_exp_card_mul_prod_card_pos A σ
  have hpi : ζ₀ ∈ PiDelta S A _ := mem_piDelta_of_isPolicySigmaRegular hζ₀
  let i₀ : V := Classical.arbitrary V
  let z₀ : BetaHopState G S β i₀ × BetaHopAction G A β i₀ :=
    betaHopProj G S A β i₀ (fun k ↦ Classical.arbitrary (S k), fun k ↦ Classical.arbitrary (A k))
  exact (M.xiMix_le_betaHopMarginalDist hζ₀ β i₀ z₀).trans
    ((M.betaHopMarginalDist_isProbDist hMC hδ hpi β i₀).le_one z₀)

/-- The effective TD reward upper bound `M.tdEffRewardBound τ` is at least `M.rBar` for
`0 ≤ τ`. -/
lemma NetworkMDP.tdEffRewardBound_ge_rBar {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] (M : NetworkMDP V G S A)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    M.rBar ≤ M.tdEffRewardBound τ := by
  rw [M.tdEffRewardBound_def]
  have hlog : 0 ≤ Real.log (actionMax A : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (actionMax_pos A))
  have hterm : 0 ≤ (Fintype.card V : ℝ) * τ * Real.log (actionMax A : ℝ) := by positivity
  linarith

/-- Explicit non-asymptotic two-term upper bound on `M.betaHopTDEvalBound`, matching the structure
of `\eqref{eq:T_eval}` (`0-main.tex:696`). -/
theorem NetworkMDP.betaHopTDEvalBound_le {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ k, Nonempty (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (M : NetworkMDP V G S A) {K₁ K₂ ξ τ ν' μ δ : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 1 ≤ K₂) (hξ0 : 0 < ξ) (hν' : 0 < ν') (hτ : 0 ≤ τ) (β : ℕ) :
    let R_eff := M.tdEffRewardBound τ
    let Φ := ((β : ℝ) + 1) ^ μ
    let C₀ := 20000000 * Φ ^ 2 * R_eff ^ 2 * K₂ / (ν' ^ 2 * (1 - M.γ) ^ 4 * ξ ^ 2)
    let A₀ := 12 * K₂ * (Fintype.card V : ℝ) / (ξ * δ)
    (M.betaHopTDEvalBound K₁ K₂ ξ β τ ν' μ δ : ℝ) ≤
      80000000 * Φ ^ 2 * R_eff ^ 2 * K₂ * (Real.log (16 * A₀ * C₀)) ^ 2 /
        (ν' ^ 2 * (1 - M.γ) ^ 4 * ξ ^ 2) +
      2000 * Φ * R_eff * (K₁ + 1) * (K₂ + 1) / (ν' * (1 - M.γ) ^ 2 * ξ ^ 2) + 1 := by
  dsimp only
  rw [M.betaHopTDEvalBound_def]
  dsimp only
  set R_eff : ℝ := M.tdEffRewardBound τ
  set Φ : ℝ := ((β : ℝ) + 1) ^ μ
  set C₀ : ℝ := 20000000 * Φ ^ 2 * R_eff ^ 2 * K₂ / (ν' ^ 2 * (1 - M.γ) ^ 4 * ξ ^ 2)
  set A₀ : ℝ := 12 * K₂ * (Fintype.card V : ℝ) / (ξ * δ)
  have hReff_nn : 0 ≤ R_eff := M.rBar_nonneg.trans (M.tdEffRewardBound_ge_rBar hτ)
  have h1g : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  have hΦ_nn : 0 ≤ Φ := Real.rpow_nonneg (by positivity) μ
  have hK₂_pos : 0 < K₂ := zero_lt_one.trans_le hK₂
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hX_nn : 0 ≤ 4 * C₀ * (Real.log (16 * A₀ * C₀)) ^ 2 +
      2000 * Φ * R_eff * (K₁ + 1) * (K₂ + 1) / (ν' * (1 - M.γ) ^ 2 * ξ ^ 2) := by
    positivity
  have hceil : (Nat.ceil (4 * C₀ * (Real.log (16 * A₀ * C₀)) ^ 2 +
      2000 * Φ * R_eff * (K₁ + 1) * (K₂ + 1) / (ν' * (1 - M.γ) ^ 2 * ξ ^ 2)) : ℝ) ≤
      4 * C₀ * (Real.log (16 * A₀ * C₀)) ^ 2 +
        2000 * Φ * R_eff * (K₁ + 1) * (K₂ + 1) / (ν' * (1 - M.γ) ^ 2 * ξ ^ 2) + 1 :=
    (Nat.ceil_lt_add_one hX_nn).le
  have hterm1 : 4 * C₀ * (Real.log (16 * A₀ * C₀)) ^ 2 =
      80000000 * Φ ^ 2 * R_eff ^ 2 * K₂ * (Real.log (16 * A₀ * C₀)) ^ 2 /
        (ν' ^ 2 * (1 - M.γ) ^ 4 * ξ ^ 2) := by
    dsimp only [C₀]
    ring
  linarith

/-- Polylogarithmic upper bound on total multi-epoch sample complexity
`M_epochs * (betaHopTDEvalBound ... + 1)` for `0 < ε ≤ 1 / 2`, `0 < ξ ≤ 1`,
`((β : ℝ) + 1) ^ μ ≤ C_β * maxNhdSize G κ / ε`, and `1 ≤ M_epochs ≤ C_M * Real.log (1 / ε)`. -/
theorem NetworkMDP.betaHopTDEvalBound_polylog_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Nonempty (S k)] [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] (M : NetworkMDP V G S A) (hrBar : 0 < M.rBar)
    {K₁ K₂ τ ν' μ δ C_β C_M : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 1 ≤ K₂) (hτ : 0 ≤ τ) (hν' : 0 < ν') (hμ : 0 < μ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC_β : 0 < C_β) (hC_M : 0 < C_M) :
    ∃ C_sample : ℝ, 0 < C_sample ∧
      ∀ {ε ξ : ℝ} {κ β M_epochs : ℕ},
        0 < ε → ε ≤ 1 / 2 → 0 < ξ → ξ ≤ 1 →
        1 ≤ M_epochs → (M_epochs : ℝ) ≤ C_M * Real.log (1 / ε) →
        ((β : ℝ) + 1) ^ μ ≤ C_β * (maxNhdSize G κ : ℝ) / ε →
        (M_epochs : ℝ) *
            ((M.betaHopTDEvalBound K₁ K₂ ξ β τ ν' μ (δ / (M_epochs : ℝ)) : ℝ) + 1) ≤
          C_sample *
            (((maxNhdSize G κ : ℝ) ^ 2 * Real.log (1 / ε) *
              (Real.log ((maxNhdSize G κ : ℝ) / (ε * ξ))) ^ 2) /
              (ε ^ 2 * ξ ^ 2)) := by
  set R_eff : ℝ := M.tdEffRewardBound τ
  have hReff_pos : 0 < R_eff := lt_of_lt_of_le hrBar (M.tdEffRewardBound_ge_rBar hτ)
  have h1g_pos : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  have h1g_le : 1 - M.γ ≤ 1 := sub_le_self 1 M.γ_nonneg
  have hK₂_pos : 0 < K₂ := zero_lt_one.trans_le hK₂
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c_lo : ℝ := 16 * 12 * (20000000 * R_eff ^ 2 / ν' ^ 2)
  have hc_lo_pos : 0 < c_lo := by positivity
  set D₀ : ℝ :=
    16 * 12 * 20000000 * K₂ ^ 2 * (Fintype.card V : ℝ) * R_eff ^ 2 /
      (δ * ν' ^ 2 * (1 - M.γ) ^ 4)
  have hD₀_pos : 0 < D₀ := by positivity
  set c_hi : ℝ := max 1 (D₀ * C_M * C_β ^ 2)
  have hc_hi_ge1 : 1 ≤ c_hi := le_max_left _ _
  have hc_hi_pos : 0 < c_hi := zero_lt_one.trans_le hc_hi_ge1
  set L_const : ℝ := max |Real.log c_lo| (Real.log c_hi)
  have hL_nn : 0 ≤ L_const := (abs_nonneg _).trans (le_max_left _ _)
  set C_log : ℝ := L_const / Real.log 2 + 6
  have hC_log_pos : 0 < C_log := by positivity
  set C_T : ℝ :=
    80000000 * C_β ^ 2 * R_eff ^ 2 * K₂ * C_log ^ 2 / (ν' ^ 2 * (1 - M.γ) ^ 4) +
    2000 * C_β * R_eff * (K₁ + 1) * (K₂ + 1) / (ν' * (1 - M.γ) ^ 2 * (Real.log 2) ^ 2) +
    2 / (Real.log 2) ^ 2
  have hC_T_pos : 0 < C_T := by positivity
  refine ⟨C_M * C_T, mul_pos hC_M hC_T_pos,
    fun {ε ξ κ β M_epochs} hε0 hε1 hξ0 hξ1 hM1 hM_le hβ_le ↦ ?_⟩
  set f : ℝ := (maxNhdSize G κ : ℝ)
  have hf_ge1 : (1 : ℝ) ≤ f := Nat.one_le_cast.mpr (maxNhdSize_pos G κ)
  have hf_pos : 0 < f := zero_lt_one.trans_le hf_ge1
  set X : ℝ := f / (ε * ξ)
  have hX_ge2 : 2 ≤ X := by
    rw [le_div_iff₀ (mul_pos hε0 hξ0)]
    have hεξ : ε * ξ ≤ 1 / 2 := (mul_le_of_le_one_right hε0.le hξ1).trans hε1
    linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_ge : Real.log 2 ≤ Real.log X := Real.log_le_log two_pos hX_ge2
  have hlogX_pos : 0 < Real.log X := hlog2_pos.trans_le hlogX_ge
  have hinv_ε_le_X : 1 / ε ≤ X := by
    rw [div_le_div_iff₀ hε0 (mul_pos hε0 hξ0)]
    have h1 : ε * ξ ≤ ε * f := mul_le_mul_of_nonneg_left (hξ1.trans hf_ge1) hε0.le
    linarith
  have hinv_ξ_le_X : 1 / ξ ≤ X := by
    rw [div_le_div_iff₀ hξ0 (mul_pos hε0 hξ0)]
    have h1 : ε * ξ ≤ f * ξ := mul_le_mul_of_nonneg_right (by linarith) hξ0.le
    linarith
  have hfε_le_X : f / ε ≤ X := by
    rw [div_le_div_iff₀ hε0 (mul_pos hε0 hξ0)]
    have h1 : f * (ε * ξ) ≤ f * ε :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε0.le hξ1) hf_pos.le
    linarith
  have hlog_inv_ε_ge : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log two_pos ((le_div_iff₀ hε0).mpr (by linarith))
  have hlog_inv_ε_pos : 0 < Real.log (1 / ε) := hlog2_pos.trans_le hlog_inv_ε_ge
  have hM_ge1 : (1 : ℝ) ≤ (M_epochs : ℝ) := Nat.one_le_cast.mpr hM1
  have hM_pos : (0 : ℝ) < (M_epochs : ℝ) := zero_lt_one.trans_le hM_ge1
  have hM_le_X : (M_epochs : ℝ) ≤ C_M * X := by
    have h1 : Real.log (1 / ε) ≤ Real.log X := Real.log_le_log (by positivity) hinv_ε_le_X
    have h2 : Real.log X ≤ X :=
      (Real.log_le_sub_one_of_pos hX_pos).trans (sub_le_self X zero_le_one)
    exact hM_le.trans (mul_le_mul_of_nonneg_left (h1.trans h2) hC_M.le)
  set Φ : ℝ := ((β : ℝ) + 1) ^ μ
  have hΦ_ge1 : 1 ≤ Φ := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) β]) hμ.le
  have hΦ_pos : 0 < Φ := zero_lt_one.trans_le hΦ_ge1
  have hΦ_le_X : Φ ≤ C_β * X :=
    hβ_le.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hfε_le_X hC_β.le)
  set C₀ : ℝ := 20000000 * Φ ^ 2 * R_eff ^ 2 * K₂ / (ν' ^ 2 * (1 - M.γ) ^ 4 * ξ ^ 2)
  set A₀ : ℝ := 12 * K₂ * (Fintype.card V : ℝ) / (ξ * (δ / (M_epochs : ℝ)))
  have hA₀_eq : A₀ = 12 * K₂ * (Fintype.card V : ℝ) * (M_epochs : ℝ) / (ξ * δ) := by
    dsimp only [A₀]
    field_simp [hξ0.ne', hδ0.ne', hM_pos.ne']
  have hA₀_ge12 : 12 ≤ A₀ := by
    rw [hA₀_eq, le_div_iff₀ (mul_pos hξ0 hδ0)]
    have hξδ : ξ * δ ≤ 1 := (mul_le_of_le_one_left hδ0.le hξ1).trans hδ1.le
    have hprod : (1 : ℝ) ≤ K₂ * (Fintype.card V : ℝ) * (M_epochs : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK₂ hn_ge1) hM_ge1
    nlinarith only [hξδ, hprod]
  have hC₀_ge : 20000000 * R_eff ^ 2 / ν' ^ 2 ≤ C₀ := by
    dsimp only [C₀]
    rw [div_le_div_iff₀ (pow_pos hν' 2) (by positivity)]
    have hden_le : (1 - M.γ) ^ 4 * ξ ^ 2 ≤ 1 :=
      (mul_le_of_le_one_left (sq_nonneg ξ) (pow_le_one₀ h1g_pos.le h1g_le)).trans
        (pow_le_one₀ hξ0.le hξ1)
    have hnum_ge : (1 : ℝ) ≤ Φ ^ 2 * K₂ :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΦ_ge1) hK₂
    have hfac : 0 ≤ 20000000 * R_eff ^ 2 * ν' ^ 2 := by positivity
    calc 20000000 * R_eff ^ 2 * (ν' ^ 2 * (1 - M.γ) ^ 4 * ξ ^ 2)
        = (20000000 * R_eff ^ 2 * ν' ^ 2) * ((1 - M.γ) ^ 4 * ξ ^ 2) := by ring
      _ ≤ (20000000 * R_eff ^ 2 * ν' ^ 2) * 1 := mul_le_mul_of_nonneg_left hden_le hfac
      _ ≤ (20000000 * R_eff ^ 2 * ν' ^ 2) * (Φ ^ 2 * K₂) :=
          mul_le_mul_of_nonneg_left hnum_ge hfac
      _ = 20000000 * Φ ^ 2 * R_eff ^ 2 * K₂ * ν' ^ 2 := by ring
  have hAC_lo : c_lo ≤ 16 * A₀ * C₀ := by
    have hmul := mul_le_mul hA₀_ge12 hC₀_ge (by positivity) (by linarith only [hA₀_ge12])
    dsimp only [c_lo]
    linarith only [hmul]
  have hAC_pos : 0 < 16 * A₀ * C₀ := hc_lo_pos.trans_le hAC_lo
  have hAC_hi : 16 * A₀ * C₀ ≤ c_hi * X ^ 6 := by
    have heq : 16 * A₀ * C₀ = D₀ * (M_epochs : ℝ) * Φ ^ 2 * (1 / ξ) ^ 3 := by
      rw [hA₀_eq]
      dsimp only [C₀, D₀]
      field_simp [hξ0.ne', hδ0.ne', hν'.ne', h1g_pos.ne']
    rw [heq]
    have h1 : Φ ^ 2 ≤ (C_β * X) ^ 2 := sq_le_sq' (by linarith only [hΦ_pos, hΦ_le_X]) hΦ_le_X
    have h2 : (1 / ξ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) hinv_ξ_le_X 3
    have hprod : D₀ * (M_epochs : ℝ) * Φ ^ 2 * (1 / ξ) ^ 3 ≤
        D₀ * (C_M * X) * (C_β * X) ^ 2 * X ^ 3 := by
      gcongr
    calc D₀ * (M_epochs : ℝ) * Φ ^ 2 * (1 / ξ) ^ 3
        ≤ D₀ * (C_M * X) * (C_β * X) ^ 2 * X ^ 3 := hprod
      _ = (D₀ * C_M * C_β ^ 2) * X ^ 6 := by ring
      _ ≤ c_hi * X ^ 6 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hlog_sq_le : (Real.log (16 * A₀ * C₀)) ^ 2 ≤ C_log ^ 2 * (Real.log X) ^ 2 := by
    have hup : Real.log (16 * A₀ * C₀) ≤ L_const + 6 * Real.log X := by
      calc Real.log (16 * A₀ * C₀)
          ≤ Real.log (c_hi * X ^ 6) := Real.log_le_log hAC_pos hAC_hi
        _ = Real.log c_hi + Real.log (X ^ 6) := Real.log_mul hc_hi_pos.ne' (pow_pos hX_pos 6).ne'
        _ = Real.log c_hi + 6 * Real.log X := by rw [Real.log_pow]; norm_num
        _ ≤ L_const + 6 * Real.log X :=
            add_le_add (le_max_right |Real.log c_lo| (Real.log c_hi)) le_rfl
    have hlo : -(L_const + 6 * Real.log X) ≤ Real.log (16 * A₀ * C₀) := by
      have h1 : Real.log c_lo ≤ Real.log (16 * A₀ * C₀) := Real.log_le_log hc_lo_pos hAC_lo
      have h3 : -|Real.log c_lo| ≤ Real.log c_lo := neg_abs_le _
      have h4 : |Real.log c_lo| ≤ L_const := le_max_left _ _
      linarith only [h1, h3, h4, hlogX_pos]
    have habs : |Real.log (16 * A₀ * C₀)| ≤ C_log * Real.log X := by
      have h1 : |Real.log (16 * A₀ * C₀)| ≤ L_const + 6 * Real.log X := abs_le.mpr ⟨hlo, hup⟩
      have h2 : L_const ≤ (L_const / Real.log 2) * Real.log X := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
        exact mul_le_mul_of_nonneg_left hlogX_ge hL_nn
      calc |Real.log (16 * A₀ * C₀)|
          ≤ L_const + 6 * Real.log X := h1
        _ ≤ (L_const / Real.log 2) * Real.log X + 6 * Real.log X := by linarith only [h2]
        _ = C_log * Real.log X := by dsimp only [C_log]; ring
    calc (Real.log (16 * A₀ * C₀)) ^ 2
        = |Real.log (16 * A₀ * C₀)| ^ 2 := (sq_abs _).symm
      _ ≤ (C_log * Real.log X) ^ 2 :=
          sq_le_sq' (by linarith only [abs_nonneg (Real.log (16 * A₀ * C₀)), habs]) habs
      _ = C_log ^ 2 * (Real.log X) ^ 2 := by ring
  set U : ℝ := f ^ 2 * (Real.log X) ^ 2 / (ε ^ 2 * ξ ^ 2)
  have h1_le_log : 1 ≤ (Real.log X) ^ 2 / (Real.log 2) ^ 2 := by
    rw [one_le_div (pow_pos hlog2_pos 2)]
    exact sq_le_sq' (by linarith only [hlog2_pos, hlogX_ge]) hlogX_ge
  have h1_le_fε : 1 ≤ f / ε := (one_le_div hε0).mpr (by linarith only [hf_ge1, hε1])
  have h1_le_fεξ : 1 ≤ f ^ 2 / (ε ^ 2 * ξ ^ 2) := by
    rw [one_le_div (by positivity)]
    have hεξ : ε * ξ ≤ 1 := (mul_le_of_le_one_right hε0.le hξ1).trans (by linarith only [hε1])
    have hsq : ε ^ 2 * ξ ^ 2 ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg hε0.le hξ0.le) hεξ
    have hf2 : 1 ≤ f ^ 2 := one_le_pow₀ hf_ge1
    linarith only [hsq, hf2]
  have hT_le := M.betaHopTDEvalBound_le hK₁ hK₂ hξ0 hν' hτ β (μ := μ) (δ := δ / (M_epochs : ℝ))
  dsimp only at hT_le
  have hterm1 : 80000000 * Φ ^ 2 * R_eff ^ 2 * K₂ * (Real.log (16 * A₀ * C₀)) ^ 2 /
      (ν' ^ 2 * (1 - M.γ) ^ 4 * ξ ^ 2) ≤
      (80000000 * C_β ^ 2 * R_eff ^ 2 * K₂ * C_log ^ 2 / (ν' ^ 2 * (1 - M.γ) ^ 4)) * U := by
    have hΦ2 : Φ ^ 2 ≤ (C_β * f / ε) ^ 2 := sq_le_sq' (by linarith only [hΦ_pos, hβ_le]) hβ_le
    calc 80000000 * Φ ^ 2 * R_eff ^ 2 * K₂ * (Real.log (16 * A₀ * C₀)) ^ 2 /
            (ν' ^ 2 * (1 - M.γ) ^ 4 * ξ ^ 2)
        ≤ 80000000 * (C_β * f / ε) ^ 2 * R_eff ^ 2 * K₂ * (C_log ^ 2 * (Real.log X) ^ 2) /
            (ν' ^ 2 * (1 - M.γ) ^ 4 * ξ ^ 2) := by gcongr
      _ = (80000000 * C_β ^ 2 * R_eff ^ 2 * K₂ * C_log ^ 2 / (ν' ^ 2 * (1 - M.γ) ^ 4)) * U := by
          dsimp only [U]
          field_simp [hν'.ne', h1g_pos.ne', hε0.ne', hξ0.ne']
  have hterm2 : 2000 * Φ * R_eff * (K₁ + 1) * (K₂ + 1) / (ν' * (1 - M.γ) ^ 2 * ξ ^ 2) ≤
      (2000 * C_β * R_eff * (K₁ + 1) * (K₂ + 1) /
        (ν' * (1 - M.γ) ^ 2 * (Real.log 2) ^ 2)) * U := by
    have hΦ_sq : Φ ≤ C_β * (f ^ 2 / ε ^ 2) := by
      have h2 : f / ε ≤ (f / ε) ^ 2 := by nlinarith only [h1_le_fε]
      calc Φ ≤ C_β * f / ε := hβ_le
        _ = C_β * (f / ε) := by ring
        _ ≤ C_β * (f / ε) ^ 2 := mul_le_mul_of_nonneg_left h2 hC_β.le
        _ = C_β * (f ^ 2 / ε ^ 2) := by rw [div_pow]
    have hprod_le : Φ * 1 ≤ C_β * (f ^ 2 / ε ^ 2) * ((Real.log X) ^ 2 / (Real.log 2) ^ 2) :=
      mul_le_mul hΦ_sq h1_le_log zero_le_one (by positivity)
    rw [mul_one] at hprod_le
    calc 2000 * Φ * R_eff * (K₁ + 1) * (K₂ + 1) / (ν' * (1 - M.γ) ^ 2 * ξ ^ 2)
        ≤ 2000 * (C_β * (f ^ 2 / ε ^ 2) * ((Real.log X) ^ 2 / (Real.log 2) ^ 2)) * R_eff *
            (K₁ + 1) * (K₂ + 1) / (ν' * (1 - M.γ) ^ 2 * ξ ^ 2) := by gcongr
      _ = (2000 * C_β * R_eff * (K₁ + 1) * (K₂ + 1) /
            (ν' * (1 - M.γ) ^ 2 * (Real.log 2) ^ 2)) * U := by
          dsimp only [U]
          field_simp [hν'.ne', h1g_pos.ne', hε0.ne', hξ0.ne', hlog2_pos.ne']
  have hterm3 : (2 : ℝ) ≤ (2 / (Real.log 2) ^ 2) * U := by
    have hmul : (1 : ℝ) ≤ (f ^ 2 / (ε ^ 2 * ξ ^ 2)) * ((Real.log X) ^ 2 / (Real.log 2) ^ 2) :=
      one_le_mul_of_one_le_of_one_le h1_le_fεξ h1_le_log
    have hEq : (2 / (Real.log 2) ^ 2) * U =
        2 * ((f ^ 2 / (ε ^ 2 * ξ ^ 2)) * ((Real.log X) ^ 2 / (Real.log 2) ^ 2)) := by
      dsimp only [U]
      field_simp [hε0.ne', hξ0.ne', hlog2_pos.ne']
    linarith only [hmul, hEq]
  have hT_add1 : (M.betaHopTDEvalBound K₁ K₂ ξ β τ ν' μ (δ / (M_epochs : ℝ)) : ℝ) + 1 ≤
      C_T * U := by
    have hsum : C_T * U =
        (80000000 * C_β ^ 2 * R_eff ^ 2 * K₂ * C_log ^ 2 / (ν' ^ 2 * (1 - M.γ) ^ 4)) * U +
        (2000 * C_β * R_eff * (K₁ + 1) * (K₂ + 1) /
          (ν' * (1 - M.γ) ^ 2 * (Real.log 2) ^ 2)) * U +
        (2 / (Real.log 2) ^ 2) * U := by
      dsimp only [C_T]
      ring
    linarith only [hT_le, hterm1, hterm2, hterm3, hsum]
  calc (M_epochs : ℝ) *
        ((M.betaHopTDEvalBound K₁ K₂ ξ β τ ν' μ (δ / (M_epochs : ℝ)) : ℝ) + 1)
      ≤ (C_M * Real.log (1 / ε)) * (C_T * U) :=
        mul_le_mul hM_le hT_add1 (by positivity) (by positivity)
    _ = (C_M * C_T) * ((f ^ 2 * Real.log (1 / ε) * (Real.log X) ^ 2) / (ε ^ 2 * ξ ^ 2)) := by
        dsimp only [U]
        ring

end TDEvalBounds

section SampleComplexityCorollary

private lemma logb_bounds_muLPI {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (M : NetworkMDP V G S A) (hrBar : 0 < M.rBar) (hγ : M.γ < 4 / 5) {cBound τ : ℝ}
    (hc0 : 0 < cBound) (hc1 : cBound < 1 / 2)
    (hCrow : ∀ i : V, ∑ j : V, M.transTVMat i j ≤ cBound)
    (hCcol : ∀ j : V, ∑ i : V, M.transTVMat i j ≤ cBound)
    (hτ_lt : 40 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 < τ) :
    0 < muLPI M.rBar M.γ (actionMax A) τ cBound ∧
      IsDecayMatrix G (1 / 2) (muLPI M.rBar M.γ (actionMax A) τ cBound) M.transTVMat ∧
      40 * (2 : ℝ) ^ muLPI M.rBar M.γ (actionMax A) τ cBound *
        nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ := by
  have hnu' : 0 < nuPrimeRep M.rBar M.γ := by
    rw [nuPrimeRep_def]
    have h4g : 0 < 4 - M.γ := by linarith
    have h5g : 0 < 4 - 5 * M.γ := by linarith
    positivity
  have hA_pos : (0 : ℝ) < (actionMax A : ℝ) ^ 2 := by
    have : (0 : ℝ) < actionMax A := by exact_mod_cast actionMax_pos A
    positivity
  set den : ℝ := 40 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1
  have hden_pos : 0 < den := by positivity
  have hτ_pos : 0 < τ := hden_pos.trans hτ_lt
  have hlog1 : 0 < Real.logb 2 (τ / den) :=
    Real.logb_pos one_lt_two ((one_lt_div hden_pos).mpr hτ_lt)
  have hlog2 : 0 < Real.logb 2 (1 / (2 * cBound)) :=
    Real.logb_pos one_lt_two ((one_lt_div (by positivity)).mpr (by linarith))
  set μ : ℝ := muLPI M.rBar M.γ (actionMax A) τ cBound
  have hμ_eq : μ = min (Real.logb 2 (τ / den)) (Real.logb 2 (1 / (2 * cBound))) :=
    muLPI_def M.rBar M.γ (actionMax A) τ cBound
  have hμ_pos : 0 < μ := by
    rw [hμ_eq]
    exact lt_min hlog1 hlog2
  have hpow_c : (2 : ℝ) ^ μ ≤ 1 / (2 * cBound) := by
    rw [hμ_eq]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (min_le_right _ _)).trans_eq
      (Real.rpow_logb two_pos (by norm_num) (by positivity))
  have h2c : (2 : ℝ) ^ μ * cBound ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hpow_c hc0.le
    have heq : 1 / (2 * cBound) * cBound = 1 / 2 := by field_simp [hc0.ne']
    linarith
  have hC : IsDecayMatrix G (1 / 2) μ M.transTVMat := by
    refine isDecayMatrix_transTVMat_of_sum_le M hμ_pos (fun i ↦ ?_) (fun j ↦ ?_)
    · rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hCrow i) (Real.rpow_nonneg zero_le_two _)).trans h2c
    · rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hCcol j) (Real.rpow_nonneg zero_le_two _)).trans h2c
  have hpow_t : (2 : ℝ) ^ μ ≤ τ / den := by
    rw [hμ_eq]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (min_le_left _ _)).trans_eq
      (Real.rpow_logb two_pos (by norm_num) (div_pos hτ_pos hden_pos))
  have h40 : den * (2 : ℝ) ^ μ ≤ τ :=
    (mul_le_mul_of_nonneg_left hpow_t hden_pos.le).trans_eq (mul_div_cancel₀ τ hden_pos.ne')
  exact ⟨hμ_pos, hC, (by dsimp only [den]; ring : 40 * (2 : ℝ) ^ μ * nuPrimeRep M.rBar M.γ *
    (actionMax A : ℝ) ^ 2 * Real.exp 1 = den * (2 : ℝ) ^ μ).trans_le h40⟩

/-- **Corollary `cor:convergence_with_localized_td`** (general $\mu > 0$): under the assumptions
of `thm:convergence_svi` and `as:MC` (`HasExplorativeBasePolicy M`), there exist mixing parameters
$K_1 > 0, K_2 \ge 1$ and positive constants $C_M, C_\kappa, C_\beta, C_{\mathrm{sample}}$
independent of $\varepsilon$ such that for every $0 < \varepsilon \le 1 / 2$, choosing
hyperparameters $\kappa, \beta, p_{\max}, M, T$ with $M \le C_M \log(1 / \varepsilon)$,
$(\kappa + 1)^\mu \le C_\kappa / \varepsilon$, and
$(\beta + 1)^\mu \le C_\beta f(\kappa) / \varepsilon$, Localized Policy Iteration with
$\beta$-hop Localized TD(0) achieves $\varepsilon$-optimality with probability $\ge 1 - \delta$
and total sample complexity
$$
  M (T + 1) \le C_{\mathrm{sample}}
    \frac{f(\kappa)^2 \log(1 / \varepsilon)
      \bigl(\log\bigl(f(\kappa) / (\varepsilon \, \xi(\tilde{\sigma}, \beta))\bigr)\bigr)^2}
      {\varepsilon^2 \, \xi(\tilde{\sigma}, \beta)^2}.
$$ -/
theorem NetworkMDP.cor_convergence_with_localized_td {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] [DecidableEq (JointState S)]
    [DecidableEq (JointAction A)] [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (hMC : HasExplorativeBasePolicy M)
    (hrBar : 0 < M.rBar) (hγ : M.γ < 4 / 5)
    (ρ : PMF (JointState S)) (s₀ : JointState S) (a₀ : JointAction A)
    {μ τ δ : ℝ} (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat)
    (hτ_ge : 40 * (2 : ℝ) ^ μ * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let ν' := nuPrimeRep M.rBar M.γ
    let σ_tilde := 2 * ν' / ((Fintype.card V : ℝ) * τ)
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 1 ≤ K₂ ∧
      ∃ C_M C_κ C_β C_sample : ℝ,
        0 < C_M ∧ 0 < C_κ ∧ 0 < C_β ∧ 0 < C_sample ∧
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
          ∃ κ β p_max M_epochs T : ℕ,
            1 ≤ κ ∧ κ ≤ β ∧ 1 ≤ M_epochs ∧
            (M_epochs : ℝ) ≤ C_M * Real.log (1 / ε) ∧
            ((κ : ℝ) + 1) ^ μ ≤ C_κ / ε ∧
            ((β : ℝ) + 1) ^ μ ≤ C_β * (maxNhdSize G κ : ℝ) / ε ∧
            T = M.betaHopTDEvalBound K₁ K₂ (M.xiMix σ_tilde β) β τ ν' μ (δ / (M_epochs : ℝ)) ∧
            1 - δ ≤ (M.lpiTracePMF ρ (M.betaHopTDSubroutine K₂ σ_tilde τ)
                β κ s₀ a₀ τ (1 / τ) p_max T M_epochs).toMeasure.real
              {tr : EpochTraces S A T M_epochs |
                let ζ_M := lpiPolicy G (M.betaHopTDSubroutine K₂ σ_tilde τ)
                  β κ s₀ a₀ τ (1 / τ) p_max T M_epochs tr
                IsKappaHopPolicy G κ ζ_M ∧
                  IsPolicySigmaRegular σ_tilde ζ_M ∧
                  IsQDecay G ν' μ (fun j u b ↦ M.localQFn j τ ζ_M u b) ∧
                  ‖M.valueFn τ ζ_M - M.optValue τ‖ ≤ ε ∧
                  ∀ ζ : Policy V S A, M.objective ρ τ ζ - M.objective ρ τ ζ_M ≤ ε} ∧
            (M_epochs : ℝ) * ((T : ℝ) + 1) ≤
              C_sample * (((maxNhdSize G κ : ℝ) ^ 2 * Real.log (1 / ε) *
                (Real.log ((maxNhdSize G κ : ℝ) / (ε * M.xiMix σ_tilde β))) ^ 2) /
                (ε ^ 2 * (M.xiMix σ_tilde β) ^ 2)) := by
  dsimp only
  set ν' : ℝ := nuPrimeRep M.rBar M.γ
  have hμ : 0 < μ := hC.2.1
  have hν' : 0 < ν' := by
    rw [show ν' = M.rBar * (4 - M.γ) / (4 - 5 * M.γ) from nuPrimeRep_def M.rBar M.γ]
    have h4g : 0 < 4 - M.γ := by linarith
    have h5g : 0 < 4 - 5 * M.γ := by linarith
    positivity
  have hA_pos : (0 : ℝ) < (actionMax A : ℝ) ^ 2 := by
    have : (0 : ℝ) < actionMax A := by exact_mod_cast actionMax_pos A
    positivity
  have hτ : 0 < τ := lt_of_lt_of_le (by positivity) hτ_ge
  have h1g : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  have h1g_le : 1 - M.γ ≤ 1 := sub_le_self 1 M.γ_nonneg
  set σ_tilde : ℝ := 2 * ν' / ((Fintype.card V : ℝ) * τ)
  have hσ_nn : 0 ≤ σ_tilde := by positivity
  obtain ⟨K₁, hK₁, K₂, hK₂, hexact⟩ := M.exists_isExactPolicyEval_betaHopTD hMC hσ_nn hτ.le
  have hpe := hexact hν' μ
  set c_pe : ℝ := 2 * ν' / (1 - M.γ)
  have hc_pe_pos : 0 < c_pe := by positivity
  set V₀ : ℝ := ‖M.valueFn τ (uniformPolicy V S A) - M.optValue τ‖
  set V₁ : ℝ := max 1 (2 * V₀)
  have hV₁_ge1 : 1 ≤ V₁ := le_max_left _ _
  have hV₁_pos : 0 < V₁ := zero_lt_one.trans_le hV₁_ge1
  have hlog54_pos : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_M : ℝ := (Real.log V₁ / Real.log 2 + 1) / Real.log (5 / 4 : ℝ) + 1 / Real.log 2
  have hC_M_pos : 0 < C_M := by
    have hlogV₁_nn : 0 ≤ Real.log V₁ := Real.log_nonneg hV₁_ge1
    positivity
  set E_κ : ℝ := (3 * ν' / (1 - M.γ) ^ 2) * (4 + c_pe / ((2 : ℝ) ^ μ * ν'))
  have hE_κ_pos : 0 < E_κ := by positivity
  set E₁ : ℝ := max 1 (2 * E_κ)
  have hE₁_ge1 : 1 ≤ E₁ := le_max_left _ _
  have hE₁_pos : 0 < E₁ := zero_lt_one.trans_le hE₁_ge1
  set C_κ : ℝ := (4 : ℝ) ^ μ * E₁
  have hC_κ_pos : 0 < C_κ := by positivity
  set C_β : ℝ := (3 / 2 : ℝ) ^ μ * (4 / (1 - M.γ)) * C_κ
  have hC_β_pos : 0 < C_β := by positivity
  obtain ⟨C_sample, hC_sample_pos, hpoly⟩ :=
    M.betaHopTDEvalBound_polylog_le hrBar hK₁ hK₂ hτ.le hν' hμ hδ0 hδ1 hC_β_pos hC_M_pos
  refine ⟨K₁, hK₁, K₂, hK₂, C_M, C_κ, C_β, C_sample,
    hC_M_pos, hC_κ_pos, hC_β_pos, hC_sample_pos, fun {ε} hε0 hε1 ↦ ?_⟩
  set M_epochs : ℕ := Nat.ceil (Real.log (V₁ / ε) / Real.log (5 / 4 : ℝ))
  have hV₁ε_ge2 : 2 ≤ V₁ / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hlogV₁ε_pos : 0 < Real.log (V₁ / ε) := Real.log_pos (by linarith)
  have hM1 : 1 ≤ M_epochs := Nat.ceil_pos.mpr (div_pos hlogV₁ε_pos hlog54_pos)
  have hlog_inv_ε_ge : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log two_pos ((le_div_iff₀ hε0).mpr (by linarith))
  have hM_le : (M_epochs : ℝ) ≤ C_M * Real.log (1 / ε) := by
    have hceil : (M_epochs : ℝ) ≤ Real.log (V₁ / ε) / Real.log (5 / 4 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg hlogV₁ε_pos.le hlog54_pos.le)).le
    have hlog_split : Real.log (V₁ / ε) = Real.log V₁ + Real.log (1 / ε) := by
      rw [div_eq_mul_one_div, Real.log_mul hV₁_pos.ne' (one_div_pos.mpr hε0).ne']
    have h1 : 1 ≤ Real.log (1 / ε) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_inv_ε_ge
    have hlogV₁_nn : 0 ≤ Real.log V₁ := Real.log_nonneg hV₁_ge1
    have h2 : Real.log V₁ ≤ (Real.log V₁ / Real.log 2) * Real.log (1 / ε) := by
      calc Real.log V₁ = Real.log V₁ * 1 := (mul_one _).symm
        _ ≤ Real.log V₁ * (Real.log (1 / ε) / Real.log 2) :=
            mul_le_mul_of_nonneg_left h1 hlogV₁_nn
        _ = (Real.log V₁ / Real.log 2) * Real.log (1 / ε) := by ring
    have h3 : Real.log (V₁ / ε) / Real.log (5 / 4 : ℝ) ≤
        ((Real.log V₁ / Real.log 2 + 1) / Real.log (5 / 4 : ℝ)) * Real.log (1 / ε) := by
      rw [hlog_split]
      have hnum : Real.log V₁ + Real.log (1 / ε) ≤
          (Real.log V₁ / Real.log 2 + 1) * Real.log (1 / ε) := by linarith
      exact (div_le_div_of_nonneg_right hnum hlog54_pos.le).trans_eq (by ring)
    have h4 : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (1 / ε) := by
      calc (1 : ℝ) ≤ Real.log (1 / ε) / Real.log 2 := h1
        _ = (1 / Real.log 2) * Real.log (1 / ε) := by ring
    calc (M_epochs : ℝ)
        ≤ Real.log (V₁ / ε) / Real.log (5 / 4 : ℝ) + 1 := hceil
      _ ≤ ((Real.log V₁ / Real.log 2 + 1) / Real.log (5 / 4 : ℝ)) * Real.log (1 / ε) +
            (1 / Real.log 2) * Real.log (1 / ε) := by linarith
      _ = C_M * Real.log (1 / ε) := by dsimp only [C_M]; ring
  have hγM_le : M.γ ^ M_epochs * V₀ ≤ ε / 2 := by
    have hlog_le : Real.log (V₁ / ε) ≤ Real.log ((5 / 4 : ℝ) ^ M_epochs) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog54_pos).mp (Nat.le_ceil _)
    have hpow_ge : V₁ / ε ≤ (5 / 4 : ℝ) ^ M_epochs :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
    have h45_le : (4 / 5 : ℝ) ^ M_epochs ≤ ε / V₁ := by
      have hinv : (4 / 5 : ℝ) ^ M_epochs = ((5 / 4 : ℝ) ^ M_epochs)⁻¹ := by
        rw [← inv_pow]
        norm_num
      rw [hinv, show ε / V₁ = (V₁ / ε)⁻¹ by rw [inv_div]]
      exact inv_anti₀ (by positivity) hpow_ge
    have hγ45 : M.γ ^ M_epochs ≤ (4 / 5 : ℝ) ^ M_epochs :=
      pow_le_pow_left₀ M.γ_nonneg hγ.le M_epochs
    have hV₀_le : V₀ / V₁ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hV₁_pos two_pos]
      linarith [le_max_right (1 : ℝ) (2 * V₀)]
    calc M.γ ^ M_epochs * V₀
        ≤ (4 / 5 : ℝ) ^ M_epochs * V₀ := mul_le_mul_of_nonneg_right hγ45 (norm_nonneg _)
      _ ≤ (ε / V₁) * V₀ := mul_le_mul_of_nonneg_right h45_le (norm_nonneg _)
      _ = ε * (V₀ / V₁) := by ring
      _ ≤ ε * (1 / 2) := mul_le_mul_of_nonneg_left hV₀_le hε0.le
      _ = ε / 2 := by ring
  set Z₁ : ℝ := (E₁ / ε) ^ (1 / μ)
  have hE₁ε_ge2 : 2 ≤ E₁ / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hZ₁_ge1 : 1 ≤ Z₁ := Real.one_le_rpow (by linarith) (by positivity)
  have hZ₁_pos : 0 < Z₁ := zero_lt_one.trans_le hZ₁_ge1
  set κ : ℕ := max 1 (Nat.ceil (2 * Z₁))
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hκ_rpow_le : ((κ : ℝ) + 1) ^ μ ≤ C_κ / ε := by
    have hceil_lt : (Nat.ceil (2 * Z₁) : ℝ) < 2 * Z₁ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hκ_le : (κ : ℝ) ≤ 2 * Z₁ + 1 := by
      dsimp only [κ]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith only [hZ₁_pos]) hceil_lt.le
    have hκ_add1 : (κ : ℝ) + 1 ≤ 4 * Z₁ := by linarith
    calc ((κ : ℝ) + 1) ^ μ
        ≤ (4 * Z₁) ^ μ := Real.rpow_le_rpow (by positivity) hκ_add1 hμ.le
      _ = (4 : ℝ) ^ μ * Z₁ ^ μ := Real.mul_rpow (by norm_num) hZ₁_pos.le
      _ = (4 : ℝ) ^ μ * (E₁ / ε) := by
          dsimp only [Z₁]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hμ.ne', Real.rpow_one]
      _ = C_κ / ε := by dsimp only [C_κ]; ring
  have hEκ_le : E_κ / ((κ : ℝ) / 2 + 1) ^ μ ≤ ε / 2 := by
    have hZ₁_le : Z₁ ≤ (κ : ℝ) / 2 + 1 := by
      have hceil : 2 * Z₁ ≤ (Nat.ceil (2 * Z₁) : ℝ) := Nat.le_ceil _
      have hmax : (Nat.ceil (2 * Z₁) : ℝ) ≤ (κ : ℝ) := by exact_mod_cast le_max_right 1 _
      linarith
    have hpow_ge : E₁ / ε ≤ ((κ : ℝ) / 2 + 1) ^ μ := by
      have hZμ : Z₁ ^ μ = E₁ / ε := by
        dsimp only [Z₁]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hμ.ne', Real.rpow_one]
      rw [← hZμ]
      exact Real.rpow_le_rpow hZ₁_pos.le hZ₁_le hμ.le
    have h2E_le : 2 * E_κ / ε ≤ ((κ : ℝ) / 2 + 1) ^ μ :=
      (div_le_div_of_nonneg_right (le_max_right (1 : ℝ) (2 * E_κ)) hε0.le).trans hpow_ge
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ hε0).mp h2E_le
    linarith
  set β : ℕ := lpiBeta G κ μ c_pe ν'
  have hκβ : κ ≤ β := le_lpiBeta G κ μ c_pe ν'
  have hβ_pow : (((κ : ℝ) + 1) / 2) ^ μ *
      (2 * (maxNhdSize G κ : ℝ) * c_pe / ν') ≤ ((β : ℝ) + 1) ^ μ :=
    lpiBeta_rpow_ge G κ hμ hc_pe_pos.le hν'
  have hY_eq : 2 * (maxNhdSize G κ : ℝ) * c_pe / ν' =
      (4 / (1 - M.γ)) * (maxNhdSize G κ : ℝ) := by
    dsimp only [c_pe]
    field_simp [hν'.ne', h1g.ne']
    ring
  have hY_ge1 : 1 ≤ 2 * (maxNhdSize G κ : ℝ) * c_pe / ν' := by
    rw [hY_eq]
    have hf1 : (1 : ℝ) ≤ (maxNhdSize G κ : ℝ) := Nat.one_le_cast.mpr (maxNhdSize_pos G κ)
    have h4g : (1 : ℝ) ≤ 4 / (1 - M.γ) := (one_le_div h1g).mpr (by linarith)
    exact one_le_mul_of_one_le_of_one_le h4g hf1
  have hβ_rpow_le : ((β : ℝ) + 1) ^ μ ≤ C_β * (maxNhdSize G κ : ℝ) / ε := by
    calc ((β : ℝ) + 1) ^ μ
        ≤ (3 / 2 : ℝ) ^ μ * ((κ : ℝ) + 1) ^ μ * (2 * (maxNhdSize G κ : ℝ) * c_pe / ν') :=
          lpiBeta_add_one_rpow_le G hκ1 hμ hY_ge1
      _ = (3 / 2 : ℝ) ^ μ * (4 / (1 - M.γ)) * ((κ : ℝ) + 1) ^ μ * (maxNhdSize G κ : ℝ) := by
          rw [hY_eq]; ring
      _ ≤ (3 / 2 : ℝ) ^ μ * (4 / (1 - M.γ)) * (C_κ / ε) * (maxNhdSize G κ : ℝ) := by gcongr
      _ = C_β * (maxNhdSize G κ : ℝ) / ε := by dsimp only [C_β]; ring
  set p_max : ℕ := Nat.ceil (-Real.logb 2
    ((4 + c_pe / ((2 : ℝ) ^ μ * ν')) / (3 * ((κ : ℝ) / 2 + 1) ^ μ)))
  have hp_max : -Real.logb 2
      ((4 + c_pe / ((2 : ℝ) ^ μ * ν')) / (3 * ((κ : ℝ) / 2 + 1) ^ μ)) ≤ (p_max : ℝ) + 1 :=
    (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  set T : ℕ := M.betaHopTDEvalBound K₁ K₂ (M.xiMix σ_tilde β) β τ ν' μ (δ / (M_epochs : ℝ))
  have hconv := M.thm_convergence_svi hrBar hγ ρ (M.betaHopTDSubroutine K₂ σ_tilde τ) β κ hκ1 hκβ
    s₀ a₀ hC hτ_ge hM1 hδ0 hδ1 hpe hβ_pow hp_max le_rfl
  dsimp only at hconv
  have herr_le : M.γ ^ M_epochs * V₀ + E_κ / ((κ : ℝ) / 2 + 1) ^ μ ≤ ε := by linarith
  have hprob : 1 - δ ≤ (M.lpiTracePMF ρ (M.betaHopTDSubroutine K₂ σ_tilde τ)
      β κ s₀ a₀ τ (1 / τ) p_max T M_epochs).toMeasure.real
      {tr : EpochTraces S A T M_epochs |
        let ζ_M := lpiPolicy G (M.betaHopTDSubroutine K₂ σ_tilde τ)
          β κ s₀ a₀ τ (1 / τ) p_max T M_epochs tr
        IsKappaHopPolicy G κ ζ_M ∧
          IsPolicySigmaRegular σ_tilde ζ_M ∧
          IsQDecay G ν' μ (fun j u b ↦ M.localQFn j τ ζ_M u b) ∧
          ‖M.valueFn τ ζ_M - M.optValue τ‖ ≤ ε ∧
          ∀ ζ : Policy V S A, M.objective ρ τ ζ - M.objective ρ τ ζ_M ≤ ε} := by
    refine hconv.trans (measureReal_mono fun tr htr ↦ ?_)
    rcases htr with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4.trans herr_le, fun ζ ↦ (h5 ζ).trans herr_le⟩
  have hξ_pos : 0 < M.xiMix σ_tilde β := M.xiMix_pos hMC hσ_nn β
  have hξ_le1 : M.xiMix σ_tilde β ≤ 1 := M.xiMix_le_one hMC hσ_nn β
  have hsample := hpoly hε0 hε1 hξ_pos hξ_le1 hM1 hM_le hβ_rpow_le
  exact ⟨κ, β, p_max, M_epochs, T, hκ1, hκβ, hM1, hM_le, hκ_rpow_le, hβ_rpow_le, rfl,
    hprob, hsample⟩

/-- Explicit `Real.logb 2` (`muLPI`) formulation of **Corollary
`cor:convergence_with_localized_td`** matching `NetworkMDP.thm_convergence_svi_logb`. -/
theorem NetworkMDP.cor_convergence_with_localized_td_logb {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] [DecidableEq (JointState S)]
    [DecidableEq (JointAction A)] [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (hMC : HasExplorativeBasePolicy M)
    (hrBar : 0 < M.rBar) (hγ : M.γ < 4 / 5)
    {cBound τ : ℝ} (hc0 : 0 < cBound) (hc1 : cBound < 1 / 2)
    (hCrow : ∀ i : V, ∑ j : V, M.transTVMat i j ≤ cBound)
    (hCcol : ∀ j : V, ∑ i : V, M.transTVMat i j ≤ cBound)
    (hτ_lt : 40 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 < τ)
    (ρ : PMF (JointState S)) (s₀ : JointState S) (a₀ : JointAction A)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let ν' := nuPrimeRep M.rBar M.γ
    let μ := muLPI M.rBar M.γ (actionMax A) τ cBound
    let σ_tilde := 2 * ν' / ((Fintype.card V : ℝ) * τ)
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 1 ≤ K₂ ∧
      ∃ C_M C_κ C_β C_sample : ℝ,
        0 < C_M ∧ 0 < C_κ ∧ 0 < C_β ∧ 0 < C_sample ∧
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
          ∃ κ β p_max M_epochs T : ℕ,
            1 ≤ κ ∧ κ ≤ β ∧ 1 ≤ M_epochs ∧
            (M_epochs : ℝ) ≤ C_M * Real.log (1 / ε) ∧
            ((κ : ℝ) + 1) ^ μ ≤ C_κ / ε ∧
            ((β : ℝ) + 1) ^ μ ≤ C_β * (maxNhdSize G κ : ℝ) / ε ∧
            T = M.betaHopTDEvalBound K₁ K₂ (M.xiMix σ_tilde β) β τ ν' μ (δ / (M_epochs : ℝ)) ∧
            1 - δ ≤ (M.lpiTracePMF ρ (M.betaHopTDSubroutine K₂ σ_tilde τ)
                β κ s₀ a₀ τ (1 / τ) p_max T M_epochs).toMeasure.real
              {tr : EpochTraces S A T M_epochs |
                let ζ_M := lpiPolicy G (M.betaHopTDSubroutine K₂ σ_tilde τ)
                  β κ s₀ a₀ τ (1 / τ) p_max T M_epochs tr
                IsKappaHopPolicy G κ ζ_M ∧
                  IsPolicySigmaRegular σ_tilde ζ_M ∧
                  IsQDecay G ν' μ (fun j u b ↦ M.localQFn j τ ζ_M u b) ∧
                  ‖M.valueFn τ ζ_M - M.optValue τ‖ ≤ ε ∧
                  ∀ ζ : Policy V S A, M.objective ρ τ ζ - M.objective ρ τ ζ_M ≤ ε} ∧
            (M_epochs : ℝ) * ((T : ℝ) + 1) ≤
              C_sample * (((maxNhdSize G κ : ℝ) ^ 2 * Real.log (1 / ε) *
                (Real.log ((maxNhdSize G κ : ℝ) / (ε * M.xiMix σ_tilde β))) ^ 2) /
                (ε ^ 2 * (M.xiMix σ_tilde β) ^ 2)) := by
  obtain ⟨_, hC, hτ_ge⟩ := logb_bounds_muLPI M hrBar hγ hc0 hc1 hCrow hCcol hτ_lt
  exact M.cor_convergence_with_localized_td hMC hrBar hγ ρ s₀ a₀ hC hτ_ge hδ0 hδ1

end SampleComplexityCorollary

end Papers.arxiv_2211_17116
