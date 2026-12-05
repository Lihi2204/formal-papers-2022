module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren Chunying, Wu Zijun, Xu Dachuan, Yang
   Xiaoguang, "$\frac{\rho}{1-\epsilon}$-approximate pure Nash equilibria algorithms for
   weighted congestion games and their runtimes", arXiv:2208.11309 (v1),
   https://arxiv.org/abs/2208.11309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11309.RefinedDynamics
import Papers.arxiv_2208_11309.PsiPotentials
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Logarithmic Convergence Bounds for the Refined Approximate-Potential Dynamic

This module proves the shared-strategy and heterogeneous-strategy cost-reduction and logarithmic
runtime bounds for the refined $\frac{\rho}{1-\varepsilon}$ best-response dynamic (Section 3.2.2,
Appendices A.3–A.4, and the Section 4 general $\rho$-approximate potential dynamic remark) of Ren,
Wu, Xu, and Yang (`arXiv:2208.11309v1`).

## Source Correspondence

- `IsGeneralRefinedOptimalMove`, `isGeneralRefinedOptimalMove_def`, `IsGeneralRefinedTrajectory`,
  `isGeneralRefinedTrajectory_def`, `generalRefinedStoppingTime`,
  `generalRefinedStoppingTime_symmetric_log_bound`, `generalRefinedStoppingTime_general_log_bound`
  — Section 4 general $\rho$-approximate potential dynamic remark (lines 1074–1077).
- `approxRatio_le_min`, `refined_symmetric_step_bounds`, `refined_symmetric_trajectory_bounds`,
  `refinedStoppingTime_symmetric_log_bound`, `refinedRuntime_symmetric_log_bound` — Lemma 8
  (`\label{le:The relationship between the cost of O/D pairs with appro}`, Appendix A.3) and
  Theorem 5.
- `refined_general_step_bounds`, `refined_general_step_bounds_maxCoeffRatio`,
  `refined_general_trajectory_bounds`, `refined_general_trajectory_bounds_maxCoeffRatio`,
  `refinedStoppingTime_general_log_bound`, `refinedStoppingTime_general_log_bound_maxCoeffRatio`,
  `refinedRuntime_general_log_bound`, `refinedRuntime_general_log_bound_maxCoeffRatio` — Lemma 9
  (`\label{le:The relationship between the cost of multi-O/D with appro}`, Appendix A.4) and
  Theorem 6.

## Axioms & Assumptions

All declarations in this module are defined and proved under standard Lean axioms.

## Formalization Notes

1. Lemma 8 and Lemma 9 hold verbatim for the scaled potential $\tilde{\Phi} = \rho \cdot \Phi$
   (`scaledApproxPotential`) and with a factor $\rho^{-1}$ on $\Phi$ (`approxPotential`),
   contributing $\rho = \mathrm{approxRatio}\,W\,d \le \min(2W, d+1)$ in the explicit logarithmic
   runtime constant.
2. Lemma 9 (`\label{le:The relationship between the cost of multi-O/D with appro}`, line 1012)
   prints $\frac{\varepsilon}{\varpi} \cdot \hat{c}_u(S^{(t)})$ instead of
   $\frac{\varepsilon}{\varpi} \cdot c_u(S^{(t)})$, whereas Appendix A.4 (line 1360) proves and
   Theorem 6 uses $\frac{\varepsilon}{\varpi} \cdot c_u(S^{(t)})$. Dropping $a_{\min}^+$ inside
   $\log(\rho N c_{\max} / a_{\min}^+)$ uses $1 \le a_{\min}^+$. See `Counterexamples.lean` and
   `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_11309

open GameTheory

/-! ### Multiplicative Potential-Decay Helpers -/

private lemma nonempty_resource_of_nonemptyStrategies {ι E : Type*} [Nonempty ι]
    {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) : Nonempty E := by
  obtain ⟨u₀⟩ := ‹Nonempty ι›; obtain ⟨s₀, hs₀⟩ := hS.strategies_nonempty u₀
  obtain ⟨e₀, -⟩ := hS.strategy_nonempty hs₀; exact ⟨e₀⟩

private lemma update_mem_profiles {ι E : Type*} [DecidableEq ι] {G : WeightedCongestionGame ι E}
    {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) {u : ι} {s' : Finset E}
    (hs' : s' ∈ G.strategies u) : Function.update S u s' ∈ Set.pi Set.univ G.strategies := by
  intro v _; by_cases hvu : v = u
  · subst hvu; simpa only [Function.update_self] using hs'
  · simpa only [Function.update_of_ne hvu] using hmem v trivial

private lemma socialCost_le_card_mul_maxPlayerCost {ι E : Type*} [Fintype ι] [Finite E]
    {G : WeightedCongestionGame ι E} {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) :
    G.socialCost S ≤ (Fintype.card ι : ℝ) * maxPlayerCost G := by
  rw [G.socialCost_apply]
  refine (Finset.sum_le_sum fun u _ ↦ le_maxPlayerCost hmem u).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma eps_mul_playerCost_lt_sub_of_approxMove {ι E : Type*} [Fintype ι] [DecidableEq ι]
    {G : WeightedCongestionGame ι E} {ρ ε : ℝ} (hε1 : ε < 1) {u : ι} {S : ι → Finset E}
    {s' : Finset E} (hmove : IsApproxCostMoveOn G.strategies G.playerCost (ρ / (1 - ε)) u S s') :
    ε * G.playerCost u S < G.playerCost u S - ρ * G.playerCost u (Function.update S u s') := by
  have h1 : 0 < 1 - ε := sub_pos.mpr hε1
  have hlt := mul_lt_mul_of_pos_left hmove.lt h1
  have hlhs : (1 - ε) * ((ρ / (1 - ε)) * G.playerCost u (Function.update S u s')) =
      ρ * G.playerCost u (Function.update S u s') := by field_simp [h1.ne']
  linarith

private lemma cost_sub_ge_div_mul_playerCost {ι E : Type*} [Fintype ι] [DecidableEq ι] [Finite E]
    {G : WeightedCongestionGame ι E} {ρ ε C : ℝ} (hρ : 0 ≤ ρ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hC1 : 1 ≤ C) {S : ι → Finset E} {u u_t : ι} {s_star : Finset E} (hc_nn : 0 ≤ G.playerCost u S)
    (hmove_ut : IsApproxCostMoveOn G.strategies G.playerCost (ρ / (1 - ε)) u_t S s_star)
    (hmax : ∀ v s_v, IsCostBestResponseOn G.strategies G.playerCost v S s_v →
      IsApproxCostMoveOn G.strategies G.playerCost (ρ / (1 - ε)) v S s_v →
      G.playerCost v S - ρ * G.playerCost v (Function.update S v s_v) ≤
        G.playerCost u_t S - ρ * G.playerCost u_t (Function.update S u_t s_star))
    (hdev : ∃ s' ∈ G.strategies u, G.playerCost u (Function.update S u s') ≤
      C * G.playerCost u_t (Function.update S u_t s_star)) :
    (ε / C) * G.playerCost u S ≤
      G.playerCost u_t S - ρ * G.playerCost u_t (Function.update S u_t s_star) := by
  cases nonempty_fintype E
  have h1 : 0 < 1 - ε := sub_pos.mpr hε1
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  by_cases hact : ∃ s'', IsApproxCostMoveOn G.strategies G.playerCost (ρ / (1 - ε)) u S s''
  · obtain ⟨s'', hs''⟩ := hact
    obtain ⟨s_u, hbr_u⟩ := exists_isCostBestResponseOn_of_finite G.playerCost S
      (Set.toFinite (G.strategies u)) ⟨s'', hs''.mem⟩
    have hlt_u := (exists_isApproxCostMoveOn_iff_of_isCostBestResponseOn hbr_u
      (div_nonneg hρ h1.le)).mp ⟨s'', hs''⟩
    have hmove_u := isApproxCostMoveOn_iff.mpr ⟨hbr_u.mem, hlt_u⟩
    exact (mul_le_mul_of_nonneg_right (div_le_self hε0.le hC1) hc_nn).trans
      ((eps_mul_playerCost_lt_sub_of_approxMove hε1 hmove_u).le.trans (hmax u s_u hbr_u hmove_u))
  · obtain ⟨s', hs'_mem, hs'_le⟩ := hdev
    have hge : G.playerCost u S ≤ (ρ / (1 - ε)) * G.playerCost u (Function.update S u s') :=
      le_of_not_gt fun hlt ↦ hact ⟨s', isApproxCostMoveOn_iff.mpr ⟨hs'_mem, hlt⟩⟩
    have hge_mul := mul_le_mul_of_nonneg_left hge h1.le
    have hrhs : (1 - ε) * ((ρ / (1 - ε)) * G.playerCost u (Function.update S u s')) =
        ρ * G.playerCost u (Function.update S u s') := by field_simp [h1.ne']
    rw [hrhs] at hge_mul
    have hstep_ut := eps_mul_playerCost_lt_sub_of_approxMove hε1 hmove_ut
    have hchain : (1 - ε) * G.playerCost u S < (1 - ε) * (C * G.playerCost u_t S) := calc
      (1 - ε) * G.playerCost u S ≤ ρ * (C * G.playerCost u_t (Function.update S u_t s_star)) :=
        hge_mul.trans (mul_le_mul_of_nonneg_left hs'_le hρ)
      _ = C * (ρ * G.playerCost u_t (Function.update S u_t s_star)) := by ring
      _ < C * ((1 - ε) * G.playerCost u_t S) := mul_lt_mul_of_pos_left (by linarith) hC_pos
      _ = (1 - ε) * (C * G.playerCost u_t S) := by ring
    have hcu_lt : G.playerCost u S < G.playerCost u_t S * C := by
      linarith [lt_of_mul_lt_mul_left hchain h1.le]
    have hmul_eps := mul_lt_mul_of_pos_left ((div_lt_iff₀ hC_pos).mpr hcu_lt) hε0
    linarith [show ε * (G.playerCost u S / C) = (ε / C) * G.playerCost u S by ring]

private lemma potential_mul_decay_of_playerCost_bound {ι E : Type*} [Fintype ι] [Nonempty ι]
    {G : WeightedCongestionGame ι E} {ρ ε C : ℝ} (hρ : 0 < ρ) (hε0 : 0 < ε) (hC : 0 < C)
    {Φ : (ι → Finset E) → ℝ} {S S' : ι → Finset E} (hΦ_le : Φ S ≤ ρ * G.socialCost S)
    (hbound : ∀ u : ι, (ε / C) * G.playerCost u S ≤ Φ S - Φ S') :
    (ε / ((Fintype.card ι : ℝ) * ρ * C)) * Φ S ≤ Φ S - Φ S' := by
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (ε / C) * G.socialCost S ≤ (Fintype.card ι : ℝ) * (Φ S - Φ S') := by
    rw [G.socialCost_apply, Finset.mul_sum]
    refine (Finset.sum_le_sum fun u _ ↦ hbound u).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : (ε / C) * Φ S ≤ (Φ S - Φ S') * ((Fintype.card ι : ℝ) * ρ) := calc
    (ε / C) * Φ S ≤ ρ * ((ε / C) * G.socialCost S) := by
      linarith [mul_le_mul_of_nonneg_left hΦ_le (div_pos hε0 hC).le]
    _ ≤ (Φ S - Φ S') * ((Fintype.card ι : ℝ) * ρ) := by
      linarith [mul_le_mul_of_nonneg_left hsum hρ.le]
  have hdiv := (div_le_iff₀ (mul_pos hN_pos hρ)).mpr h1
  rwa [show ((ε / C) * Φ S) / ((Fintype.card ι : ℝ) * ρ) =
      (ε / ((Fintype.card ι : ℝ) * ρ * C)) * Φ S by field_simp [hC.ne', hN_pos.ne', hρ.ne']] at hdiv

private lemma stopping_time_le_of_mul_decay {P : ℕ → Prop} {Φ : ℕ → ℝ} {Φ_min M ε : ℝ}
    (hΦmin_pos : 0 < Φ_min) (hmin : ∀ t, Φ_min ≤ Φ t) (hM1 : 1 ≤ M) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hstep : ∀ t, ¬ P t → (ε / M) * Φ t ≤ Φ t - Φ (t + 1)) :
    P (sInf {t : ℕ | P t}) ∧ ((sInf {t : ℕ | P t} : ℕ) : ℝ) ≤ (M / ε) * Real.log (Φ 0 / Φ_min) := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  let r := ε / M
  have h1mr_nn : 0 ≤ 1 - r := (sub_pos.mpr ((div_le_self hε0.le hM1).trans_lt hε1)).le
  have hbound : ∀ T : ℕ, (∀ t < T, ¬ P t) → (T : ℝ) ≤ (M / ε) * Real.log (Φ 0 / Φ_min) := by
    intro T hnot
    have hind : ∀ k ≤ T, Φ k ≤ (1 - r) ^ k * Φ 0 := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk1; have hdec := hstep k (hnot k (Nat.lt_of_succ_le hk1))
        calc Φ (k + 1) ≤ (1 - r) * Φ k := by dsimp [r]; linarith
          _ ≤ (1 - r) * ((1 - r) ^ k * Φ 0) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk1)) h1mr_nn
          _ = (1 - r) ^ (k + 1) * Φ 0 := by rw [pow_succ']; ring
    have hpow : (1 - r) ^ T ≤ Real.exp ((T : ℝ) * (-r)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ h1mr_nn (by linarith [Real.add_one_le_exp (-r)]) T
    have hT_exp := ((hmin T).trans (hind T le_rfl)).trans
      (mul_le_mul_of_nonneg_right hpow (hΦmin_pos.trans_le (hmin 0)).le)
    have hmul_exp := mul_le_mul_of_nonneg_left hT_exp (Real.exp_pos ((T : ℝ) * r)).le
    rw [← mul_assoc, ← Real.exp_add, show (T : ℝ) * r + (T : ℝ) * (-r) = 0 by ring,
      Real.exp_zero, one_mul] at hmul_exp
    have hlog := Real.log_le_log (Real.exp_pos ((T : ℝ) * r)) ((le_div_iff₀ hΦmin_pos).mpr hmul_exp)
    rw [Real.log_exp] at hlog
    have hmul_M := mul_le_mul_of_nonneg_left hlog (div_pos hM_pos hε0).le
    rwa [show (M / ε) * ((T : ℝ) * r) = (T : ℝ) by dsimp [r]; field_simp [hε0.ne', hM_pos.ne']]
      at hmul_M
  have hne : {t : ℕ | P t}.Nonempty := by
    by_contra hempty; let B := (M / ε) * Real.log (Φ 0 / Φ_min)
    have hle := hbound (⌊B⌋₊ + 1) (fun t _ ht ↦ hempty ⟨t, ht⟩)
    have hlt : B < ((⌊B⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one B
    linarith
  exact ⟨Nat.sInf_mem hne, hbound _ fun t ht hp ↦ absurd (Nat.sInf_le hp) (not_le_of_gt ht)⟩

private lemma log_approxPotential_ratio_le {ι E : Type*} [Fintype ι] [Nonempty ι] [Fintype E]
    {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    {S₀ : ι → Finset E} (hS₀ : S₀ ∈ Set.pi Set.univ G.strategies) :
    Real.log (approxPotential G d a S₀ / minApproxPotential G d a) ≤
      Real.log ((approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) / minPosCoeff d a) := by
  have : Nonempty E := nonempty_resource_of_nonemptyStrategies hS
  have hρ_pos : 0 < approxRatio W d := approxRatio_pos (zero_lt_one.trans_le hw.one_le_upper) d
  have hmin_pos : 0 < minPosCoeff d a := minPosCoeff_pos hL
  have hden_lb := div_approxRatio_le_minApproxPotential hS hw hL
  have hlb_pos : 0 < minPosCoeff d a / approxRatio W d := div_pos hmin_pos hρ_pos
  have hΦ0_pos := hlb_pos.trans_le (div_approxRatio_le_approxPotential hS hw hL hS₀)
  have hnum_ub := (approxPotential_le_socialCost hw hL S₀).trans
    (socialCost_le_card_mul_maxPlayerCost hS₀)
  have hratio := div_le_div₀ (hΦ0_pos.le.trans hnum_ub) hnum_ub hlb_pos hden_lb
  exact (show ((Fintype.card ι : ℝ) * maxPlayerCost G) / (minPosCoeff d a / approxRatio W d) =
      (approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) / minPosCoeff d a by
    field_simp [hρ_pos.ne', hmin_pos.ne']) ▸
    Real.log_le_log (div_pos hΦ0_pos (hlb_pos.trans_le hden_lb)) hratio

private lemma log_div_minPosCoeff_le_of_one_le {ι E : Type*} [Fintype ι] [Nonempty ι] [Finite E]
    {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (hnorm : 1 ≤ minPosCoeff d a) :
    Real.log ((approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) / minPosCoeff d a) ≤
      Real.log (approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) := by
  have : Nonempty E := nonempty_resource_of_nonemptyStrategies hS
  obtain ⟨S₀, hS₀⟩ := hS.profiles_nonempty; obtain ⟨u₀⟩ := ‹Nonempty ι›
  have hρ_pos : 0 < approxRatio W d := approxRatio_pos (zero_lt_one.trans_le hw.one_le_upper) d
  have hcmax_pos : 0 < maxPlayerCost G := (minPosCoeff_pos hL).trans_le
    ((minPosCoeff_le_playerCost hS hw hL u₀ hS₀).trans (le_maxPlayerCost hS₀ u₀))
  have hprod_pos : 0 < approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G :=
    mul_pos (mul_pos hρ_pos (Nat.cast_pos.mpr Fintype.card_pos)) hcmax_pos
  exact Real.log_le_log (div_pos hprod_pos (minPosCoeff_pos hL)) (div_le_self hprod_pos.le hnorm)

private lemma maxRefinedRuntime_cast_le_of_forall {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Finite E] {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W : ℝ} {d : ℕ}
    {ε B : ℝ} (hbound : ∀ S₀ ∈ Set.pi Set.univ G.strategies, (refinedRuntime G W d ε S₀ : ℝ) ≤ B) :
    (maxRefinedRuntime G W d ε : ℝ) ≤ B := by
  have hfin := (profiles_finite G).image (refinedRuntime G W d ε)
  have hne := hS.profiles_nonempty.image (refinedRuntime G W d ε)
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image hfin.toFinset id
    (hfin.toFinset_nonempty.mpr hne)
  have hm_set := hfin.mem_toFinset.mp hm_mem
  have heq : maxRefinedRuntime G W d ε = m := by
    rw [maxRefinedRuntime_def]
    exact le_antisymm (csSup_le hne fun x hx ↦ hm_max x (hfin.mem_toFinset.mpr hx))
      (le_csSup hfin.bddAbove hm_set)
  obtain ⟨S₀, hS₀, rfl⟩ := hm_set
  exact heq.symm ▸ hbound S₀ hS₀

private lemma refinedRuntime_bound_of_stoppingTime {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Finite E] {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W : ℝ} (hW : 0 ≤ W)
    {d : ℕ} {ε B : ℝ} (hε1 : ε < 1)
    (htraj_bound : ∀ S₀ (traj : ℕ → ι → Finset E), IsRefinedDynamicTrajectory G W d ε S₀ traj →
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
        (traj (refinedStoppingTime G W d ε traj)) ∧
      (refinedStoppingTime G W d ε traj : ℝ) ≤ B) :
    (∀ S₀ ∈ Set.pi Set.univ G.strategies,
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
        (refinedDynamicSeq G W d ε S₀ (refinedRuntime G W d ε S₀)) ∧
      (refinedRuntime G W d ε S₀ : ℝ) ≤ B) ∧
      (maxRefinedRuntime G W d ε : ℝ) ≤ B := by
  have hall : ∀ S₀ ∈ Set.pi Set.univ G.strategies,
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
        (refinedDynamicSeq G W d ε S₀ (refinedRuntime G W d ε S₀)) ∧
      (refinedRuntime G W d ε S₀ : ℝ) ≤ B := fun S₀ hS₀ ↦ by
    rw [refinedRuntime_def]
    exact htraj_bound S₀ _ (isRefinedDynamicTrajectory_refinedDynamicSeq hS hW d hε1 hS₀)
  exact ⟨hall, maxRefinedRuntime_cast_le_of_forall hS fun S₀ hS₀ ↦ (hall S₀ hS₀).2⟩

/-! ### General $\rho$-Approximate Potential Dynamics -/

section GeneralPotentials

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]

/-- Optimal refined move parameterized by an arbitrary target potential ratio `ρ`. -/
def IsGeneralRefinedOptimalMove (G : WeightedCongestionGame ι E) (ρ ε : ℝ) (S : ι → Finset E)
    (u_t : ι) (s_star : Finset E) : Prop :=
  IsCostBestResponseOn G.strategies G.playerCost u_t S s_star ∧
    IsApproxCostMoveOn G.strategies G.playerCost (ρ / (1 - ε)) u_t S s_star ∧
    ∀ u s', IsCostBestResponseOn G.strategies G.playerCost u S s' →
      IsApproxCostMoveOn G.strategies G.playerCost (ρ / (1 - ε)) u S s' →
      G.playerCost u S - ρ * G.playerCost u (Function.update S u s') ≤
        G.playerCost u_t S - ρ * G.playerCost u_t (Function.update S u_t s_star)

/-- Definitional unfolding of `IsGeneralRefinedOptimalMove`. -/
theorem isGeneralRefinedOptimalMove_def (G : WeightedCongestionGame ι E) (ρ ε : ℝ)
    (S : ι → Finset E) (u_t : ι) (s_star : Finset E) :
    IsGeneralRefinedOptimalMove G ρ ε S u_t s_star =
      (IsCostBestResponseOn G.strategies G.playerCost u_t S s_star ∧
        IsApproxCostMoveOn G.strategies G.playerCost (ρ / (1 - ε)) u_t S s_star ∧
        ∀ u s', IsCostBestResponseOn G.strategies G.playerCost u S s' →
          IsApproxCostMoveOn G.strategies G.playerCost (ρ / (1 - ε)) u S s' →
          G.playerCost u S - ρ * G.playerCost u (Function.update S u s') ≤
            G.playerCost u_t S - ρ * G.playerCost u_t (Function.update S u_t s_star)) := by rfl

/-- Logical characterization of `IsGeneralRefinedOptimalMove`. -/
@[simp, grind =]
theorem isGeneralRefinedOptimalMove_iff {G : WeightedCongestionGame ι E} {ρ ε : ℝ}
    {S : ι → Finset E} {u_t : ι} {s_star : Finset E} :
    IsGeneralRefinedOptimalMove G ρ ε S u_t s_star ↔
      IsCostBestResponseOn G.strategies G.playerCost u_t S s_star ∧
        IsApproxCostMoveOn G.strategies G.playerCost (ρ / (1 - ε)) u_t S s_star ∧
        ∀ u s', IsCostBestResponseOn G.strategies G.playerCost u S s' →
          IsApproxCostMoveOn G.strategies G.playerCost (ρ / (1 - ε)) u S s' →
          G.playerCost u S - ρ * G.playerCost u (Function.update S u s') ≤
            G.playerCost u_t S - ρ * G.playerCost u_t (Function.update S u_t s_star) := by rfl

/-- Valid refined dynamic trajectory for an arbitrary target potential ratio `ρ`. -/
def IsGeneralRefinedTrajectory (G : WeightedCongestionGame ι E) (ρ ε : ℝ) (S₀ : ι → Finset E)
    (traj : ℕ → ι → Finset E) : Prop :=
  S₀ ∈ Set.pi Set.univ G.strategies ∧ traj 0 = S₀ ∧ ∀ t : ℕ,
    (IsApproxCostNashEquilibriumOn G.strategies G.playerCost (ρ / (1 - ε)) (traj t) →
      traj (t + 1) = traj t) ∧
    (¬ IsApproxCostNashEquilibriumOn G.strategies G.playerCost (ρ / (1 - ε)) (traj t) →
      ∃ u_t s_star, IsGeneralRefinedOptimalMove G ρ ε (traj t) u_t s_star ∧
        traj (t + 1) = Function.update (traj t) u_t s_star)

/-- Definitional unfolding of `IsGeneralRefinedTrajectory`. -/
theorem isGeneralRefinedTrajectory_def (G : WeightedCongestionGame ι E) (ρ ε : ℝ)
    (S₀ : ι → Finset E) (traj : ℕ → ι → Finset E) :
    IsGeneralRefinedTrajectory G ρ ε S₀ traj =
      (S₀ ∈ Set.pi Set.univ G.strategies ∧ traj 0 = S₀ ∧ ∀ t : ℕ,
        (IsApproxCostNashEquilibriumOn G.strategies G.playerCost (ρ / (1 - ε)) (traj t) →
          traj (t + 1) = traj t) ∧
        (¬ IsApproxCostNashEquilibriumOn G.strategies G.playerCost (ρ / (1 - ε)) (traj t) →
          ∃ u_t s_star, IsGeneralRefinedOptimalMove G ρ ε (traj t) u_t s_star ∧
            traj (t + 1) = Function.update (traj t) u_t s_star)) := by rfl

/-- Logical characterization of `IsGeneralRefinedTrajectory`. -/
@[simp, grind =]
theorem isGeneralRefinedTrajectory_iff {G : WeightedCongestionGame ι E} {ρ ε : ℝ}
    {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E} :
    IsGeneralRefinedTrajectory G ρ ε S₀ traj ↔
      S₀ ∈ Set.pi Set.univ G.strategies ∧ traj 0 = S₀ ∧ ∀ t : ℕ,
        (IsApproxCostNashEquilibriumOn G.strategies G.playerCost (ρ / (1 - ε)) (traj t) →
          traj (t + 1) = traj t) ∧
        (¬ IsApproxCostNashEquilibriumOn G.strategies G.playerCost (ρ / (1 - ε)) (traj t) →
          ∃ u_t s_star, IsGeneralRefinedOptimalMove G ρ ε (traj t) u_t s_star ∧
            traj (t + 1) = Function.update (traj t) u_t s_star) := by rfl

/-- Stopping time of a general-`ρ` refined trajectory to a `(ρ / (1 - ε))`-approximate pure Nash
equilibrium. -/
noncomputable def generalRefinedStoppingTime (G : WeightedCongestionGame ι E) (ρ ε : ℝ)
    (traj : ℕ → ι → Finset E) : ℕ :=
  sInf {t : ℕ | IsApproxCostNashEquilibriumOn G.strategies G.playerCost (ρ / (1 - ε)) (traj t)}

/-- Definitional unfolding of `generalRefinedStoppingTime`. -/
theorem generalRefinedStoppingTime_def (G : WeightedCongestionGame ι E) (ρ ε : ℝ)
    (traj : ℕ → ι → Finset E) : generalRefinedStoppingTime G ρ ε traj = sInf {t : ℕ |
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost (ρ / (1 - ε)) (traj t)} := by rfl

private lemma isGeneralRefinedTrajectory_mem_profiles {G : WeightedCongestionGame ι E} {ρ ε : ℝ}
    {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E}
    (htraj : IsGeneralRefinedTrajectory G ρ ε S₀ traj) :
    ∀ t : ℕ, traj t ∈ Set.pi Set.univ G.strategies
  | 0 => htraj.2.1 ▸ htraj.1
  | t + 1 => by
    have ih := isGeneralRefinedTrajectory_mem_profiles htraj t
    by_cases heq : IsApproxCostNashEquilibriumOn G.strategies G.playerCost (ρ / (1 - ε)) (traj t)
    · exact (htraj.2.2 t).1 heq ▸ ih
    · obtain ⟨u_t, s_star, hopt, hnext⟩ := (htraj.2.2 t).2 heq
      exact hnext ▸ update_mem_profiles ih hopt.1.mem

/-- Whenever `G` admits a `ρ`-approximate cost potential `Φ` (`1 ≤ ρ`) bounded on feasible profiles
between `Φ_min > 0` and `ρ * G.socialCost`, any shared-strategy general-`ρ` refined trajectory
computes a `(ρ / (1 - ε))`-approximate pure Nash equilibrium within
$((N \cdot \rho \cdot (1 + W)^{d + 1}) / \varepsilon) \log (\Phi(S_0) / \Phi_{\min})$ steps. -/
theorem generalRefinedStoppingTime_symmetric_log_bound [Nonempty ι] [Finite E]
    {G : WeightedCongestionGame ι E} {W A ρ ε Φ_min : ℝ} {d : ℕ} {a : E → ℕ → ℝ}
    {Φ : (ι → Finset E) → ℝ} (hSym : ∀ u v : ι, G.strategies u = G.strategies v)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hρ1 : 1 ≤ ρ)
    (hpot : IsApproxCostPotentialOn G.strategies G.playerCost ρ Φ) (hΦmin_pos : 0 < Φ_min)
    (hΦ_bounds : ∀ S ∈ Set.pi Set.univ G.strategies, Φ_min ≤ Φ S ∧ Φ S ≤ ρ * G.socialCost S)
    (hε0 : 0 < ε) (hε1 : ε < 1) {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E}
    (htraj : IsGeneralRefinedTrajectory G ρ ε S₀ traj) :
    IsApproxCostNashEquilibriumOn G.strategies G.playerCost (ρ / (1 - ε))
        (traj (generalRefinedStoppingTime G ρ ε traj)) ∧
      (generalRefinedStoppingTime G ρ ε traj : ℝ) ≤
        (((Fintype.card ι : ℝ) * ρ * (1 + W) ^ (d + 1)) / ε) * Real.log (Φ S₀ / Φ_min) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ1
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hC1 : 1 ≤ (1 + W) ^ (d + 1) := one_le_pow₀ (by linarith [hw.one_le_upper])
  have hM1 : 1 ≤ (Fintype.card ι : ℝ) * ρ * (1 + W) ^ (d + 1) :=
    (by norm_num : (1 : ℝ) ≤ 1 * 1 * 1).trans (mul_le_mul
      (mul_le_mul hN1 hρ1 zero_le_one (zero_le_one.trans hN1)) hC1 zero_le_one (by positivity))
  have hmem := isGeneralRefinedTrajectory_mem_profiles htraj
  have hdecay := stopping_time_le_of_mul_decay
    (P := fun t ↦ IsApproxCostNashEquilibriumOn G.strategies G.playerCost (ρ / (1 - ε)) (traj t))
    (Φ := fun t ↦ Φ (traj t)) hΦmin_pos (fun t ↦ (hΦ_bounds (traj t) (hmem t)).1) hM1 hε0 hε1
    fun t hnot ↦ by
      obtain ⟨u_t, s_star, hopt, hnext⟩ := (htraj.2.2 t).2 hnot
      have hpot_step := isApproxCostPotentialOn_iff.mp hpot (traj t) (hmem t) u_t s_star hopt.1.mem
      rw [hnext]
      exact potential_mul_decay_of_playerCost_bound hρ_pos hε0 (zero_lt_one.trans_le hC1)
        (hΦ_bounds (traj t) (hmem t)).2 fun u ↦ (cost_sub_ge_div_mul_playerCost hρ_pos.le hε0 hε1
          hC1 (G.playerCost_nonneg hw.weight_nonneg hL.latency_nonneg u (traj t)) hopt.2.1
          hopt.2.2 ⟨s_star, (hSym u u_t).symm ▸ hopt.1.mem,
            playerCost_update_le_one_add_pow_mul hw hL (traj t) u u_t s_star⟩).trans hpot_step
  simpa only [generalRefinedStoppingTime, htraj.2.1] using hdecay

/-- Whenever `G` admits a `ρ`-approximate cost potential `Φ` (`1 ≤ ρ`) bounded on feasible profiles
between `Φ_min > 0` and `ρ * G.socialCost`, any heterogeneous-strategy general-`ρ` refined
trajectory computes a `(ρ / (1 - ε))`-approximate pure Nash equilibrium within
$((N \cdot \rho \cdot \varpi) / \varepsilon) \log (\Phi(S_0) / \Phi_{\min})$ steps. -/
theorem generalRefinedStoppingTime_general_log_bound [Nonempty ι] [Fintype E]
    {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W A ρ ε Φ_min : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} {Φ : (ι → Finset E) → ℝ} (hw : WeightCondition G W)
    (hL : LatencyCondition G d a A) (hρ1 : 1 ≤ ρ)
    (hpot : IsApproxCostPotentialOn G.strategies G.playerCost ρ Φ) (hΦmin_pos : 0 < Φ_min)
    (hΦ_bounds : ∀ S ∈ Set.pi Set.univ G.strategies, Φ_min ≤ Φ S ∧ Φ S ≤ ρ * G.socialCost S)
    (hε0 : 0 < ε) (hε1 : ε < 1) {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E}
    (htraj : IsGeneralRefinedTrajectory G ρ ε S₀ traj) :
    IsApproxCostNashEquilibriumOn G.strategies G.playerCost (ρ / (1 - ε))
        (traj (generalRefinedStoppingTime G ρ ε traj)) ∧
      (generalRefinedStoppingTime G ρ ε traj : ℝ) ≤
        (((Fintype.card ι : ℝ) * ρ * approxVarpi (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log (Φ S₀ / Φ_min) := by
  have : Nonempty E := nonempty_resource_of_nonemptyStrategies hS
  let varpi := approxVarpi (Fintype.card ι) (Fintype.card E) d A W
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ1
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hC1 : 1 ≤ varpi :=
    one_le_approxVarpi Fintype.card_pos Fintype.card_pos d hL.one_le_ratio hw.one_le_upper
  have hM1 : 1 ≤ (Fintype.card ι : ℝ) * ρ * varpi :=
    (by norm_num : (1 : ℝ) ≤ 1 * 1 * 1).trans (mul_le_mul
      (mul_le_mul hN1 hρ1 zero_le_one (zero_le_one.trans hN1)) hC1 zero_le_one (by positivity))
  have hmem := isGeneralRefinedTrajectory_mem_profiles htraj
  have hdecay := stopping_time_le_of_mul_decay
    (P := fun t ↦ IsApproxCostNashEquilibriumOn G.strategies G.playerCost (ρ / (1 - ε)) (traj t))
    (Φ := fun t ↦ Φ (traj t)) hΦmin_pos (fun t ↦ (hΦ_bounds (traj t) (hmem t)).1) hM1 hε0 hε1
    fun t hnot ↦ by
      obtain ⟨u_t, s_star, hopt, hnext⟩ := (htraj.2.2 t).2 hnot
      have hpot_step := isApproxCostPotentialOn_iff.mp hpot (traj t) (hmem t) u_t s_star hopt.1.mem
      rw [hnext]
      refine potential_mul_decay_of_playerCost_bound hρ_pos hε0 (zero_lt_one.trans_le hC1)
        (hΦ_bounds (traj t) (hmem t)).2 fun u ↦ ?_
      obtain ⟨s', hs'⟩ := hS.strategies_nonempty u
      exact (cost_sub_ge_div_mul_playerCost hρ_pos.le hε0 hε1 hC1
        (G.playerCost_nonneg hw.weight_nonneg hL.latency_nonneg u (traj t)) hopt.2.1 hopt.2.2
        ⟨s', hs', playerCost_update_le_approxVarpi_mul hS hw hL (traj t) u u_t s' hopt.1.mem⟩).trans
        hpot_step
  simpa only [generalRefinedStoppingTime, htraj.2.1] using hdecay

end GeneralPotentials

/-! ### Shared-Strategy Cost Comparison and Logarithmic Runtime -/

section SymmetricStrategies

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  {G : WeightedCongestionGame ι E} {W A ε : ℝ} {d : ℕ} {a : E → ℕ → ℝ}

/-- Pointwise upper bound $\rho(W, d) \le \min(2 W, d + 1)$ for $W \ge 0$. -/
theorem approxRatio_le_min (hW : 0 ≤ W) (d : ℕ) :
    approxRatio W d ≤ min (2 * W) ((d : ℝ) + 1) := by
  rw [approxRatio_def, le_min_iff]; have hden : 0 < 2 * W + (d : ℝ) + 1 := by positivity
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  exact ⟨(div_le_iff₀ hden).mpr (by nlinarith), (div_le_iff₀ hden).mpr (by nlinarith)⟩

/-- Step-level shared-strategy cost-reduction and multiplicative potential-decay bounds for
`approxPotential` and `scaledApproxPotential`. -/
theorem refined_symmetric_step_bounds [Fintype E]
    (hSym : ∀ u v : ι, G.strategies u = G.strategies v) (hw : WeightCondition G W)
    (hL : LatencyCondition G d a A) (hε0 : 0 < ε) (hε1 : ε < 1) {S : ι → Finset E}
    (hmem : S ∈ Set.pi Set.univ G.strategies) {u_t : ι} {s_star : Finset E}
    (hopt : IsRefinedOptimalMove G W d ε S u_t s_star) :
    (∀ u : ι, (ε / (1 + W) ^ (d + 1)) * G.playerCost u S ≤
        G.playerCost u_t S - approxRatio W d * G.playerCost u_t (Function.update S u_t s_star) ∧
      G.playerCost u_t S - approxRatio W d * G.playerCost u_t (Function.update S u_t s_star) ≤
        scaledApproxPotential G W d a S -
          scaledApproxPotential G W d a (Function.update S u_t s_star)) ∧
      (ε / ((Fintype.card ι : ℝ) * approxRatio W d * (1 + W) ^ (d + 1))) *
          approxPotential G d a S ≤
        approxPotential G d a S - approxPotential G d a (Function.update S u_t s_star) ∧
      (ε / ((Fintype.card ι : ℝ) * approxRatio W d * (1 + W) ^ (d + 1))) *
          scaledApproxPotential G W d a S ≤
        scaledApproxPotential G W d a S -
          scaledApproxPotential G W d a (Function.update S u_t s_star) := by
  let S' := Function.update S u_t s_star; have hopt' := isRefinedOptimalMove_iff.mp hopt
  have hρ_pos : 0 < approxRatio W d := approxRatio_pos (zero_lt_one.trans_le hw.one_le_upper) d
  have hC1 : 1 ≤ (1 + W) ^ (d + 1) := one_le_pow₀ (by linarith [hw.one_le_upper])
  have hpot_step := isApproxCostPotentialOn_iff.mp
    (isApproxCostPotentialOn_scaledApproxPotential hw hL) S hmem u_t s_star hopt'.1.mem
  have hcost_u : ∀ u : ι, (ε / (1 + W) ^ (d + 1)) * G.playerCost u S ≤
      G.playerCost u_t S - approxRatio W d * G.playerCost u_t S' := fun u ↦
    cost_sub_ge_div_mul_playerCost hρ_pos.le hε0 hε1 hC1
      (G.playerCost_nonneg hw.weight_nonneg hL.latency_nonneg u S) hopt'.2.1 hopt'.2.2
      ⟨s_star, (hSym u u_t).symm ▸ hopt'.1.mem,
        playerCost_update_le_one_add_pow_mul hw hL S u u_t s_star⟩
  have hscaled_dec := potential_mul_decay_of_playerCost_bound hρ_pos hε0 (zero_lt_one.trans_le hC1)
    (by rw [scaledApproxPotential_apply]; exact mul_le_mul_of_nonneg_left
          (approxPotential_le_socialCost hw hL S) hρ_pos.le) fun u ↦ (hcost_u u).trans hpot_step
  refine ⟨fun u ↦ ⟨hcost_u u, hpot_step⟩, le_of_mul_le_mul_left ?_ hρ_pos, hscaled_dec⟩
  rw [scaledApproxPotential_apply, scaledApproxPotential_apply] at hscaled_dec; linarith

omit [Nonempty ι] in
private lemma isGeneralRefinedTrajectory_of_refined {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E}
    (htraj : IsRefinedDynamicTrajectory G W d ε S₀ traj) :
    IsGeneralRefinedTrajectory G (approxRatio W d) ε S₀ traj := by
  obtain ⟨hS₀, h0, hstep⟩ := isRefinedDynamicTrajectory_iff.mp htraj
  exact ⟨hS₀, h0, fun t ↦ ⟨(hstep t).1, fun hnot ↦
    let ⟨u_t, s_star, hopt, hnext⟩ := (hstep t).2 hnot
    ⟨u_t, s_star, isRefinedOptimalMove_iff.mp hopt, hnext⟩⟩⟩

/-- Trajectory-level shared-strategy cost-reduction and potential-decay bounds for every pre-stop
iteration `t < refinedStoppingTime G W d ε traj`. -/
theorem refined_symmetric_trajectory_bounds [Fintype E]
    (hSym : ∀ u v : ι, G.strategies u = G.strategies v) (hw : WeightCondition G W)
    (hL : LatencyCondition G d a A) (hε0 : 0 < ε) (hε1 : ε < 1) {S₀ : ι → Finset E}
    {traj : ℕ → ι → Finset E} (htraj : IsRefinedDynamicTrajectory G W d ε S₀ traj) {t : ℕ}
    (ht : t < refinedStoppingTime G W d ε traj) :
    (∃ u_t : ι, (∀ u : ι, (ε / (1 + W) ^ (d + 1)) * G.playerCost u (traj t) ≤
        G.playerCost u_t (traj t) - approxRatio W d * G.playerCost u_t (traj (t + 1))) ∧
      G.playerCost u_t (traj t) - approxRatio W d * G.playerCost u_t (traj (t + 1)) ≤
        scaledApproxPotential G W d a (traj t) - scaledApproxPotential G W d a (traj (t + 1))) ∧
      (ε / ((Fintype.card ι : ℝ) * approxRatio W d * (1 + W) ^ (d + 1))) *
          approxPotential G d a (traj t) ≤
        approxPotential G d a (traj t) - approxPotential G d a (traj (t + 1)) ∧
      (ε / ((Fintype.card ι : ℝ) * approxRatio W d * (1 + W) ^ (d + 1))) *
          scaledApproxPotential G W d a (traj t) ≤
        scaledApproxPotential G W d a (traj t) - scaledApproxPotential G W d a (traj (t + 1)) := by
  obtain ⟨u_t, s_star, hopt, hnext⟩ := ((isRefinedDynamicTrajectory_iff.mp htraj).2.2 t).2
    fun heq ↦ absurd (refinedStoppingTime_def G W d ε traj ▸ Nat.sInf_le heq) (not_le_of_gt ht)
  have hstep := refined_symmetric_step_bounds hSym hw hL hε0 hε1 (htraj.mem_profiles t) hopt
  rw [hnext]; exact ⟨⟨u_t, fun u ↦ (hstep.1 u).1, (hstep.1 u_t).2⟩, hstep.2.1, hstep.2.2⟩

/-- Logarithmic convergence bounds (both exact and normalized under `1 ≤ minPosCoeff d a`) and
equilibrium attainment for any shared-strategy trajectory of the refined dynamic. -/
theorem refinedStoppingTime_symmetric_log_bound [Fintype E] (hS : NonemptyStrategies G)
    (hSym : ∀ u v : ι, G.strategies u = G.strategies v) (hw : WeightCondition G W)
    (hL : LatencyCondition G d a A) (hε0 : 0 < ε) (hε1 : ε < 1) {S₀ : ι → Finset E}
    {traj : ℕ → ι → Finset E} (htraj : IsRefinedDynamicTrajectory G W d ε S₀ traj) :
    IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
        (traj (refinedStoppingTime G W d ε traj)) ∧
      (refinedStoppingTime G W d ε traj : ℝ) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d * (1 + W) ^ (d + 1)) / ε) *
          Real.log (approxPotential G d a S₀ / minApproxPotential G d a) ∧
      (((Fintype.card ι : ℝ) * approxRatio W d * (1 + W) ^ (d + 1)) / ε) *
          Real.log (approxPotential G d a S₀ / minApproxPotential G d a) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d * (1 + W) ^ (d + 1)) / ε) *
          Real.log ((approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) / minPosCoeff d a) ∧
      (1 ≤ minPosCoeff d a → (refinedStoppingTime G W d ε traj : ℝ) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d * (1 + W) ^ (d + 1)) / ε) *
          Real.log (approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G)) := by
  have : Nonempty E := nonempty_resource_of_nonemptyStrategies hS
  have hρ1 := (approxRatio_bounds hw.one_le_upper hL.one_le_deg).1
  have hρ_pos : 0 < approxRatio W d := zero_lt_one.trans_le hρ1
  have hΦmin_pos : 0 < approxRatio W d * minApproxPotential G d a := mul_pos hρ_pos
    ((div_pos (minPosCoeff_pos hL) hρ_pos).trans_le
      (div_approxRatio_le_minApproxPotential hS hw hL))
  have hgen := generalRefinedStoppingTime_symmetric_log_bound hSym hw hL hρ1
    (isApproxCostPotentialOn_scaledApproxPotential hw hL) hΦmin_pos
    (fun S hmem ↦ ⟨scaledApproxPotential_apply G W d a S ▸
      mul_le_mul_of_nonneg_left (minApproxPotential_le hmem) hρ_pos.le,
      scaledApproxPotential_apply G W d a S ▸
      mul_le_mul_of_nonneg_left (approxPotential_le_socialCost hw hL S) hρ_pos.le⟩)
    hε0 hε1 (isGeneralRefinedTrajectory_of_refined htraj)
  rw [scaledApproxPotential_apply, mul_div_mul_left _ _ hρ_pos.ne', generalRefinedStoppingTime_def,
    ← refinedStoppingTime_def] at hgen
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hW_nn : 0 ≤ W := zero_le_one.trans hw.one_le_upper
  have hcoef_nn : 0 ≤ (((Fintype.card ι : ℝ) * approxRatio W d * (1 + W) ^ (d + 1)) / ε) :=
    by positivity
  have hub := mul_le_mul_of_nonneg_left
    (log_approxPotential_ratio_le hS hw hL (isRefinedDynamicTrajectory_iff.mp htraj).1) hcoef_nn
  exact ⟨hgen.1, hgen.2, hub, fun hnorm ↦ (hgen.2.trans hub).trans
    (mul_le_mul_of_nonneg_left (log_div_minPosCoeff_le_of_one_le hS hw hL hnorm) hcoef_nn)⟩

/-- Per-profile and worst-case shared-strategy logarithmic runtime bounds (exact and normalized)
and equilibrium attainment for `refinedRuntime` and `maxRefinedRuntime`. -/
theorem refinedRuntime_symmetric_log_bound [Finite E] (hS : NonemptyStrategies G)
    (hSym : ∀ u v : ι, G.strategies u = G.strategies v) (hw : WeightCondition G W)
    (hL : LatencyCondition G d a A) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ S₀ ∈ Set.pi Set.univ G.strategies,
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
        (refinedDynamicSeq G W d ε S₀ (refinedRuntime G W d ε S₀)) ∧
      (refinedRuntime G W d ε S₀ : ℝ) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d * (1 + W) ^ (d + 1)) / ε) *
          Real.log ((approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) / minPosCoeff d a)) ∧
      (maxRefinedRuntime G W d ε : ℝ) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d * (1 + W) ^ (d + 1)) / ε) *
          Real.log ((approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) / minPosCoeff d a) ∧
      (1 ≤ minPosCoeff d a → (maxRefinedRuntime G W d ε : ℝ) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d * (1 + W) ^ (d + 1)) / ε) *
          Real.log (approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G)) := by
  cases nonempty_fintype E; have hW_nn : 0 ≤ W := zero_le_one.trans hw.one_le_upper
  have h1 := refinedRuntime_bound_of_stoppingTime hS hW_nn hε1 fun S₀ traj htraj ↦
    let hb := refinedStoppingTime_symmetric_log_bound hS hSym hw hL hε0 hε1 htraj
    ⟨hb.1, hb.2.1.trans hb.2.2.1⟩
  exact ⟨h1.1, h1.2, fun hnorm ↦ (refinedRuntime_bound_of_stoppingTime hS hW_nn hε1
    fun S₀ traj htraj ↦
      let hb := refinedStoppingTime_symmetric_log_bound hS hSym hw hL hε0 hε1 htraj
      ⟨hb.1, hb.2.2.2 hnorm⟩).2⟩

end SymmetricStrategies

/-! ### Heterogeneous-Strategy Cost Comparison and Logarithmic Runtime -/

section HeterogeneousStrategies

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype E]
  {G : WeightedCongestionGame ι E} {W A ε : ℝ} {d : ℕ} {a : E → ℕ → ℝ}

/-- Step-level heterogeneous-strategy cost-reduction and multiplicative potential-decay bounds for
any coefficient-ratio bound `A`. -/
theorem refined_general_step_bounds (hS : NonemptyStrategies G) (hw : WeightCondition G W)
    (hL : LatencyCondition G d a A) (hε0 : 0 < ε) (hε1 : ε < 1) {S : ι → Finset E}
    (hmem : S ∈ Set.pi Set.univ G.strategies) {u_t : ι} {s_star : Finset E}
    (hopt : IsRefinedOptimalMove G W d ε S u_t s_star) :
    (∀ u : ι, (ε / approxVarpi (Fintype.card ι) (Fintype.card E) d A W) * G.playerCost u S ≤
        G.playerCost u_t S - approxRatio W d * G.playerCost u_t (Function.update S u_t s_star) ∧
      G.playerCost u_t S - approxRatio W d * G.playerCost u_t (Function.update S u_t s_star) ≤
        scaledApproxPotential G W d a S -
          scaledApproxPotential G W d a (Function.update S u_t s_star)) ∧
      (ε / ((Fintype.card ι : ℝ) * approxRatio W d *
          approxVarpi (Fintype.card ι) (Fintype.card E) d A W)) * approxPotential G d a S ≤
        approxPotential G d a S - approxPotential G d a (Function.update S u_t s_star) ∧
      (ε / ((Fintype.card ι : ℝ) * approxRatio W d *
          approxVarpi (Fintype.card ι) (Fintype.card E) d A W)) * scaledApproxPotential G W d a S ≤
        scaledApproxPotential G W d a S -
          scaledApproxPotential G W d a (Function.update S u_t s_star) := by
  have : Nonempty E := nonempty_resource_of_nonemptyStrategies hS
  let S' := Function.update S u_t s_star
  let varpi := approxVarpi (Fintype.card ι) (Fintype.card E) d A W
  have hopt' := isRefinedOptimalMove_iff.mp hopt
  have hρ_pos : 0 < approxRatio W d := approxRatio_pos (zero_lt_one.trans_le hw.one_le_upper) d
  have hC1 : 1 ≤ varpi :=
    one_le_approxVarpi Fintype.card_pos Fintype.card_pos d hL.one_le_ratio hw.one_le_upper
  have hpot_step := isApproxCostPotentialOn_iff.mp
    (isApproxCostPotentialOn_scaledApproxPotential hw hL) S hmem u_t s_star hopt'.1.mem
  have hcost_u : ∀ u : ι, (ε / varpi) * G.playerCost u S ≤
      G.playerCost u_t S - approxRatio W d * G.playerCost u_t S' := fun u ↦ by
    obtain ⟨s', hs'⟩ := hS.strategies_nonempty u
    exact cost_sub_ge_div_mul_playerCost hρ_pos.le hε0 hε1 hC1
      (G.playerCost_nonneg hw.weight_nonneg hL.latency_nonneg u S) hopt'.2.1 hopt'.2.2
      ⟨s', hs', playerCost_update_le_approxVarpi_mul hS hw hL S u u_t s' hopt'.1.mem⟩
  have hscaled_dec := potential_mul_decay_of_playerCost_bound hρ_pos hε0 (zero_lt_one.trans_le hC1)
    (by rw [scaledApproxPotential_apply]; exact mul_le_mul_of_nonneg_left
          (approxPotential_le_socialCost hw hL S) hρ_pos.le) fun u ↦ (hcost_u u).trans hpot_step
  refine ⟨fun u ↦ ⟨hcost_u u, hpot_step⟩, le_of_mul_le_mul_left ?_ hρ_pos, hscaled_dec⟩
  rw [scaledApproxPotential_apply, scaledApproxPotential_apply] at hscaled_dec; linarith

/-- Step-level heterogeneous-strategy cost-reduction and potential-decay bounds specialized to
`maxCoeffRatio d a`. -/
theorem refined_general_step_bounds_maxCoeffRatio (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε0 : 0 < ε) (hε1 : ε < 1)
    {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) {u_t : ι} {s_star : Finset E}
    (hopt : IsRefinedOptimalMove G W d ε S u_t s_star) :
    (∀ u : ι, (ε / approxVarpi (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W) *
          G.playerCost u S ≤
        G.playerCost u_t S - approxRatio W d * G.playerCost u_t (Function.update S u_t s_star) ∧
      G.playerCost u_t S - approxRatio W d * G.playerCost u_t (Function.update S u_t s_star) ≤
        scaledApproxPotential G W d a S -
          scaledApproxPotential G W d a (Function.update S u_t s_star)) ∧
      (ε / ((Fintype.card ι : ℝ) * approxRatio W d *
          approxVarpi (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W)) *
          approxPotential G d a S ≤
        approxPotential G d a S - approxPotential G d a (Function.update S u_t s_star) ∧
      (ε / ((Fintype.card ι : ℝ) * approxRatio W d *
          approxVarpi (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W)) *
          scaledApproxPotential G W d a S ≤
        scaledApproxPotential G W d a S -
          scaledApproxPotential G W d a (Function.update S u_t s_star) := by
  have : Nonempty E := nonempty_resource_of_nonemptyStrategies hS
  exact refined_general_step_bounds hS hw hL.with_maxCoeffRatio hε0 hε1 hmem hopt

/-- Trajectory-level heterogeneous-strategy cost-reduction and potential-decay bounds for every
pre-stop iteration `t < refinedStoppingTime G W d ε traj`. -/
theorem refined_general_trajectory_bounds (hS : NonemptyStrategies G) (hw : WeightCondition G W)
    (hL : LatencyCondition G d a A) (hε0 : 0 < ε) (hε1 : ε < 1) {S₀ : ι → Finset E}
    {traj : ℕ → ι → Finset E} (htraj : IsRefinedDynamicTrajectory G W d ε S₀ traj) {t : ℕ}
    (ht : t < refinedStoppingTime G W d ε traj) :
    (∃ u_t : ι, (∀ u : ι, (ε / approxVarpi (Fintype.card ι) (Fintype.card E) d A W) *
          G.playerCost u (traj t) ≤
        G.playerCost u_t (traj t) - approxRatio W d * G.playerCost u_t (traj (t + 1))) ∧
      G.playerCost u_t (traj t) - approxRatio W d * G.playerCost u_t (traj (t + 1)) ≤
        scaledApproxPotential G W d a (traj t) - scaledApproxPotential G W d a (traj (t + 1))) ∧
      (ε / ((Fintype.card ι : ℝ) * approxRatio W d *
          approxVarpi (Fintype.card ι) (Fintype.card E) d A W)) * approxPotential G d a (traj t) ≤
        approxPotential G d a (traj t) - approxPotential G d a (traj (t + 1)) ∧
      (ε / ((Fintype.card ι : ℝ) * approxRatio W d *
          approxVarpi (Fintype.card ι) (Fintype.card E) d A W)) *
          scaledApproxPotential G W d a (traj t) ≤
        scaledApproxPotential G W d a (traj t) - scaledApproxPotential G W d a (traj (t + 1)) := by
  obtain ⟨u_t, s_star, hopt, hnext⟩ := ((isRefinedDynamicTrajectory_iff.mp htraj).2.2 t).2
    fun heq ↦ absurd (refinedStoppingTime_def G W d ε traj ▸ Nat.sInf_le heq) (not_le_of_gt ht)
  have hstep := refined_general_step_bounds hS hw hL hε0 hε1 (htraj.mem_profiles t) hopt
  rw [hnext]; exact ⟨⟨u_t, fun u ↦ (hstep.1 u).1, (hstep.1 u_t).2⟩, hstep.2.1, hstep.2.2⟩

/-- Trajectory-level heterogeneous-strategy cost-reduction and potential-decay bounds specialized
to `maxCoeffRatio d a` for every `t < refinedStoppingTime G W d ε traj`. -/
theorem refined_general_trajectory_bounds_maxCoeffRatio (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε0 : 0 < ε) (hε1 : ε < 1)
    {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E}
    (htraj : IsRefinedDynamicTrajectory G W d ε S₀ traj) {t : ℕ}
    (ht : t < refinedStoppingTime G W d ε traj) :
    (∃ u_t : ι,
      (∀ u : ι, (ε / approxVarpi (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W) *
          G.playerCost u (traj t) ≤
        G.playerCost u_t (traj t) - approxRatio W d * G.playerCost u_t (traj (t + 1))) ∧
      G.playerCost u_t (traj t) - approxRatio W d * G.playerCost u_t (traj (t + 1)) ≤
        scaledApproxPotential G W d a (traj t) - scaledApproxPotential G W d a (traj (t + 1))) ∧
      (ε / ((Fintype.card ι : ℝ) * approxRatio W d *
          approxVarpi (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W)) *
          approxPotential G d a (traj t) ≤
        approxPotential G d a (traj t) - approxPotential G d a (traj (t + 1)) ∧
      (ε / ((Fintype.card ι : ℝ) * approxRatio W d *
          approxVarpi (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W)) *
          scaledApproxPotential G W d a (traj t) ≤
        scaledApproxPotential G W d a (traj t) - scaledApproxPotential G W d a (traj (t + 1)) := by
  have : Nonempty E := nonempty_resource_of_nonemptyStrategies hS
  exact refined_general_trajectory_bounds hS hw hL.with_maxCoeffRatio hε0 hε1 htraj ht

/-- Logarithmic convergence bounds (both exact and normalized under `1 ≤ minPosCoeff d a`) and
equilibrium attainment for any heterogeneous-strategy trajectory of the refined dynamic. -/
theorem refinedStoppingTime_general_log_bound (hS : NonemptyStrategies G) (hw : WeightCondition G W)
    (hL : LatencyCondition G d a A) (hε0 : 0 < ε) (hε1 : ε < 1) {S₀ : ι → Finset E}
    {traj : ℕ → ι → Finset E} (htraj : IsRefinedDynamicTrajectory G W d ε S₀ traj) :
    IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
        (traj (refinedStoppingTime G W d ε traj)) ∧
      (refinedStoppingTime G W d ε traj : ℝ) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d *
            approxVarpi (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log (approxPotential G d a S₀ / minApproxPotential G d a) ∧
      (((Fintype.card ι : ℝ) * approxRatio W d *
            approxVarpi (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log (approxPotential G d a S₀ / minApproxPotential G d a) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d *
            approxVarpi (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log ((approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) / minPosCoeff d a) ∧
      (1 ≤ minPosCoeff d a → (refinedStoppingTime G W d ε traj : ℝ) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d *
            approxVarpi (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log (approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G)) := by
  have : Nonempty E := nonempty_resource_of_nonemptyStrategies hS
  have hρ1 := (approxRatio_bounds hw.one_le_upper hL.one_le_deg).1
  have hρ_pos : 0 < approxRatio W d := zero_lt_one.trans_le hρ1
  have hΦmin_pos : 0 < approxRatio W d * minApproxPotential G d a := mul_pos hρ_pos
    ((div_pos (minPosCoeff_pos hL) hρ_pos).trans_le
      (div_approxRatio_le_minApproxPotential hS hw hL))
  have hgen := generalRefinedStoppingTime_general_log_bound hS hw hL hρ1
    (isApproxCostPotentialOn_scaledApproxPotential hw hL) hΦmin_pos
    (fun S hmem ↦ ⟨scaledApproxPotential_apply G W d a S ▸
      mul_le_mul_of_nonneg_left (minApproxPotential_le hmem) hρ_pos.le,
      scaledApproxPotential_apply G W d a S ▸
      mul_le_mul_of_nonneg_left (approxPotential_le_socialCost hw hL S) hρ_pos.le⟩)
    hε0 hε1 (isGeneralRefinedTrajectory_of_refined htraj)
  rw [scaledApproxPotential_apply, mul_div_mul_left _ _ hρ_pos.ne', generalRefinedStoppingTime_def,
    ← refinedStoppingTime_def] at hgen
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hvarpi_nn : 0 ≤ approxVarpi (Fintype.card ι) (Fintype.card E) d A W := zero_le_one.trans
    (one_le_approxVarpi Fintype.card_pos Fintype.card_pos d hL.one_le_ratio hw.one_le_upper)
  have hcoef_nn : 0 ≤ (((Fintype.card ι : ℝ) * approxRatio W d *
      approxVarpi (Fintype.card ι) (Fintype.card E) d A W) / ε) := by positivity
  have hub := mul_le_mul_of_nonneg_left
    (log_approxPotential_ratio_le hS hw hL (isRefinedDynamicTrajectory_iff.mp htraj).1) hcoef_nn
  exact ⟨hgen.1, hgen.2, hub, fun hnorm ↦ (hgen.2.trans hub).trans
    (mul_le_mul_of_nonneg_left (log_div_minPosCoeff_le_of_one_le hS hw hL hnorm) hcoef_nn)⟩

/-- Trajectory-level heterogeneous-strategy logarithmic convergence bounds specialized to
`maxCoeffRatio d a`. -/
theorem refinedStoppingTime_general_log_bound_maxCoeffRatio (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε0 : 0 < ε) (hε1 : ε < 1)
    {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E}
    (htraj : IsRefinedDynamicTrajectory G W d ε S₀ traj) :
    IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
        (traj (refinedStoppingTime G W d ε traj)) ∧
      (refinedStoppingTime G W d ε traj : ℝ) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d *
            approxVarpi (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W) / ε) *
          Real.log (approxPotential G d a S₀ / minApproxPotential G d a) ∧
      (((Fintype.card ι : ℝ) * approxRatio W d *
            approxVarpi (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W) / ε) *
          Real.log (approxPotential G d a S₀ / minApproxPotential G d a) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d *
            approxVarpi (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W) / ε) *
          Real.log ((approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) / minPosCoeff d a) ∧
      (1 ≤ minPosCoeff d a → (refinedStoppingTime G W d ε traj : ℝ) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d *
            approxVarpi (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W) / ε) *
          Real.log (approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G)) := by
  have : Nonempty E := nonempty_resource_of_nonemptyStrategies hS
  exact refinedStoppingTime_general_log_bound hS hw hL.with_maxCoeffRatio hε0 hε1 htraj

/-- Per-profile and worst-case heterogeneous-strategy logarithmic runtime bounds (exact and
normalized) and equilibrium attainment for `refinedRuntime` and `maxRefinedRuntime`. -/
theorem refinedRuntime_general_log_bound (hS : NonemptyStrategies G) (hw : WeightCondition G W)
    (hL : LatencyCondition G d a A) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ S₀ ∈ Set.pi Set.univ G.strategies,
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
        (refinedDynamicSeq G W d ε S₀ (refinedRuntime G W d ε S₀)) ∧
      (refinedRuntime G W d ε S₀ : ℝ) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d *
            approxVarpi (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log ((approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) / minPosCoeff d a)) ∧
      (maxRefinedRuntime G W d ε : ℝ) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d *
            approxVarpi (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log ((approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) / minPosCoeff d a) ∧
      (1 ≤ minPosCoeff d a → (maxRefinedRuntime G W d ε : ℝ) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d *
            approxVarpi (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log (approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G)) := by
  have hW_nn : 0 ≤ W := zero_le_one.trans hw.one_le_upper
  have h1 := refinedRuntime_bound_of_stoppingTime hS hW_nn hε1 fun S₀ traj htraj ↦
    let hb := refinedStoppingTime_general_log_bound hS hw hL hε0 hε1 htraj
    ⟨hb.1, hb.2.1.trans hb.2.2.1⟩
  exact ⟨h1.1, h1.2, fun hnorm ↦ (refinedRuntime_bound_of_stoppingTime hS hW_nn hε1
    fun S₀ traj htraj ↦
      let hb := refinedStoppingTime_general_log_bound hS hw hL hε0 hε1 htraj
      ⟨hb.1, hb.2.2.2 hnorm⟩).2⟩

/-- Per-profile and worst-case heterogeneous-strategy logarithmic runtime bounds specialized to
`maxCoeffRatio d a`. -/
theorem refinedRuntime_general_log_bound_maxCoeffRatio (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ S₀ ∈ Set.pi Set.univ G.strategies,
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost (approxRatio W d / (1 - ε))
        (refinedDynamicSeq G W d ε S₀ (refinedRuntime G W d ε S₀)) ∧
      (refinedRuntime G W d ε S₀ : ℝ) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d *
            approxVarpi (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W) / ε) *
          Real.log ((approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) / minPosCoeff d a)) ∧
      (maxRefinedRuntime G W d ε : ℝ) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d *
            approxVarpi (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W) / ε) *
          Real.log ((approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G) / minPosCoeff d a) ∧
      (1 ≤ minPosCoeff d a → (maxRefinedRuntime G W d ε : ℝ) ≤
        (((Fintype.card ι : ℝ) * approxRatio W d *
            approxVarpi (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W) / ε) *
          Real.log (approxRatio W d * (Fintype.card ι : ℝ) * maxPlayerCost G)) := by
  have : Nonempty E := nonempty_resource_of_nonemptyStrategies hS
  exact refinedRuntime_general_log_bound hS hw hL.with_maxCoeffRatio hε0 hε1

end HeterogeneousStrategies

end Papers.arxiv_2208_11309

end
