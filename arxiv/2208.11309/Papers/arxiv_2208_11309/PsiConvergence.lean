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

public import Papers.arxiv_2208_11309.PsiDynamics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Logarithmic Convergence Bounds for the $\hat{\Psi}$-Game Best-Response Dynamic

This module proves the symmetric-strategy and general heterogeneous-strategy cost-reduction and
logarithmic runtime bounds for the $\frac{1}{1-\epsilon}$ best-response dynamic on the
$\hat{\Psi}$-game from Section 3.1.2 and Appendices A.1–A.2 of Ren, Wu, Xu, and Yang
(`arXiv:2208.11309v1`).

## Source Correspondence

- `psiPlayerCost_update_le_sym_mul`, `sym_step_cost_and_potential_decrement`,
  `sym_traj_cost_and_potential_decrement`, `psiStoppingTime_le_sym_bound`,
  `psiStoppingTime_le_sym_bound_of_one_le_minPosCoeff`, `psiRuntime_le_sym_bound`,
  `maxPsiRuntime_le_sym_bound`, `maxPsiRuntime_le_sym_bound_of_one_le_minPosCoeff` — Lemma 6
  (`\label{le:The relationship between the cost of O/D pairs}`, Appendix A.1) and Theorem 3.
- `psiResourceCost_update_le_mul`, `psiPlayerCost_update_le_psiMu_mul`,
  `asym_step_cost_and_potential_decrement`, `asym_traj_cost_and_potential_decrement`,
  `asym_traj_cost_decrement_maxCoeffRatio`, `psiStoppingTime_le_asym_bound`,
  `psiStoppingTime_le_asym_bound_of_one_le_minPosCoeff`, `psiRuntime_le_asym_bound`,
  `maxPsiRuntime_le_asym_bound`, `maxPsiRuntime_le_asym_bound_of_one_le_minPosCoeff`,
  `maxPsiRuntime_le_asym_maxCoeffRatio_bound`,
  `maxPsiRuntime_le_asym_maxCoeffRatio_bound_of_one_le_minPosCoeff` — Lemma 7
  (`\label{le:The relationship between the cost of multi-O/D}`,
  Appendix A.2) and Theorem 4.

## Axioms & Assumptions

All declarations in this module are defined and proved under standard Lean axioms.

## Formalization Notes

The logarithmic runtime bounds $\log(N \cdot \hat{c}_{\max})$ in Theorems 3 and 4 substitute the
normalized bound $\hat{\Phi}_{\min} \ge 1$ from Lemma 4 into
$\log(\hat{\Phi}(S^{(0)}) / \hat{\Phi}_{\min})$; both unconditional bounds retaining
$\hat{\Phi}_{\min}$ and $a_{\min}^+$ and normalized bounds under $1 \le a_{\min}^+$ are proved
below. See `PsiPotentials.lean`, `Counterexamples.lean`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_11309

open GameTheory

/-! ### Multiplicative Potential-Decay Helpers -/

section MultiplicativeDecayHelpers

variable {ι E : Type*} {G : WeightedCongestionGame ι E} {W A ε : ℝ} {d : ℕ} {a : E → ℕ → ℝ}

private lemma nonempty_resource_of_nonemptyStrategies [Nonempty ι] (hS : NonemptyStrategies G) :
    Nonempty E := by
  obtain ⟨u₀⟩ := ‹Nonempty ι›; obtain ⟨s₀, hs₀⟩ := hS.strategies_nonempty u₀
  obtain ⟨e₀, _⟩ := hS.strategy_nonempty hs₀; exact ⟨e₀⟩

private lemma psiSocialCost_le_card_mul_maxPsiPlayerCost [Fintype ι] [Finite E] (d : ℕ)
    (a : E → ℕ → ℝ) {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) :
    psiSocialCost G d a S ≤ (Fintype.card ι : ℝ) * maxPsiPlayerCost G d a := by
  rw [psiSocialCost_apply]; exact (Finset.sum_le_sum fun u _ ↦ le_maxPsiPlayerCost hmem u).trans
    (by simp)

private lemma move_cost_reduction_gt [Fintype ι] [DecidableEq ι] (hε : ε < 1) {S : ι → Finset E}
    {u : ι} {s' : Finset E}
    (hm : IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u S s') :
    psiPlayerCost G d a u (Function.update S u s') < (1 - ε) * psiPlayerCost G d a u S ∧
      ε * psiPlayerCost G d a u S <
        psiPlayerCost G d a u S - psiPlayerCost G d a u (Function.update S u s') := by
  have hlt := hm.lt; rw [one_div_mul_eq_div, div_lt_iff₀ (sub_pos.mpr hε), mul_comm] at hlt
  exact ⟨hlt, by linarith⟩

private lemma isPsiOptimalMove_cost_sub_le_of_move [Fintype ι] [DecidableEq ι] [Finite E]
    (hS : NonemptyStrategies G) (hε : ε < 1) {S : ι → Finset E} {u_t : ι} {s_star : Finset E}
    (hopt : IsPsiOptimalMove G d a ε S u_t s_star) {u : ι} {s' : Finset E}
    (hm : IsApproxCostMoveOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε)) u S s') :
    psiPlayerCost G d a u S - psiPlayerCost G d a u (Function.update S u s') ≤
      psiPlayerCost G d a u_t S - psiPlayerCost G d a u_t (Function.update S u_t s_star) := by
  cases nonempty_fintype E
  obtain ⟨su, hbr⟩ := exists_isCostBestResponseOn_of_finite (psiPlayerCost G d a) S
    (Set.toFinite (G.strategies u)) (hS.strategies_nonempty u)
  have hmu := isApproxCostMoveOn_iff.mpr ⟨hbr.mem, (mul_le_mul_of_nonneg_left (hbr.le hm.mem)
    (div_nonneg zero_le_one (sub_pos.mpr hε).le)).trans_lt hm.lt⟩
  linarith [hbr.le hm.mem, (isPsiOptimalMove_iff.mp hopt).2.2 u su hbr hmu]

private lemma maxPsiRuntime_le_of_psiRuntime_le [Fintype ι] [DecidableEq ι] [Finite E]
    (hS : NonemptyStrategies G) {B : ℝ} (hB : ∀ S₀ ∈ Set.pi Set.univ G.strategies,
      IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
        IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
        (psiRuntime G d a ε S₀ : ℝ) ≤ B) :
    (maxPsiRuntime G d a ε : ℝ) ≤ B ∧ ∀ S₀ ∈ Set.pi Set.univ G.strategies,
      psiRuntime G d a ε S₀ ≤ maxPsiRuntime G d a ε ∧
        IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
        IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) := by
  have hfin := (profiles_finite G).image (psiRuntime G d a ε)
  have hne := hS.profiles_nonempty.image (psiRuntime G d a ε)
  obtain ⟨S_max, hS_max, heq_max⟩ := hfin.mem_toFinset.mp
    (Finset.max'_mem hfin.toFinset (hfin.toFinset_nonempty.mpr hne))
  have hmax_eq : maxPsiRuntime G d a ε = psiRuntime G d a ε S_max := by
    rw [maxPsiRuntime_def]; exact (le_antisymm
      (csSup_le hne fun x hx ↦ Finset.le_max' _ x (hfin.mem_toFinset.mpr hx))
      (heq_max ▸ le_csSup hfin.bddAbove ⟨S_max, hS_max, rfl⟩)).trans heq_max.symm
  exact ⟨hmax_eq ▸ (hB S_max hS_max).2.2, fun S₀ hS₀ ↦
    ⟨maxPsiRuntime_def G d a ε ▸ le_csSup hfin.bddAbove ⟨S₀, hS₀, rfl⟩,
      (hB S₀ hS₀).1, (hB S₀ hS₀).2.1⟩⟩

private lemma psiStoppingTime_le_of_mul_potential_step [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype E] (hS : NonemptyStrategies G) (hw : WeightCondition G W)
    (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1) {M : ℝ} (hM : 1 ≤ M)
    {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E} (htraj : IsPsiDynamicTrajectory G d a ε S₀ traj)
    (hstep : ∀ t < psiStoppingTime G d a ε traj, (ε / M) * psiPotential G d a (traj t) ≤
      psiPotential G d a (traj t) - psiPotential G d a (traj (t + 1))) :
    IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
        (traj (psiStoppingTime G d a ε traj)) ∧
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
        (traj (psiStoppingTime G d a ε traj)) ∧
      (psiStoppingTime G d a ε traj : ℝ) ≤
        (M / ε) * Real.log (psiPotential G d a S₀ / minPsiPotential G d a) ∧
      (M / ε) * Real.log (psiPotential G d a S₀ / minPsiPotential G d a) ≤
        (M / ε) * Real.log (((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) / minPosCoeff d a) := by
  have := nonempty_resource_of_nonemptyStrategies hS
  have htraj_iff := isPsiDynamicTrajectory_iff.mp htraj
  obtain ⟨heq_psi, heq_G, -, -⟩ := psiStoppingTime_le_direct_bound hS hw hL hε htraj
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hr_pos : 0 < ε / M := div_pos hε.1 hM_pos
  have h1mr_pos : 0 < 1 - ε / M := sub_pos.mpr ((div_lt_one hM_pos).mpr (hε.2.trans_le hM))
  have hmin_pos : 0 < minPosCoeff d a := minPosCoeff_pos hL
  have hΦmin_ge : minPosCoeff d a ≤ minPsiPotential G d a := minPosCoeff_le_minPsiPotential hS hw hL
  have hΦmin_pos : 0 < minPsiPotential G d a := hmin_pos.trans_le hΦmin_ge
  have hΦ0_ge : minPsiPotential G d a ≤ psiPotential G d a S₀ := minPsiPotential_le htraj_iff.1
  have hΦ0_pos : 0 < psiPotential G d a S₀ := hΦmin_pos.trans_le hΦ0_ge
  have hT_bound : (psiStoppingTime G d a ε traj : ℝ) ≤
      (M / ε) * Real.log (psiPotential G d a S₀ / minPsiPotential G d a) := by
    rcases Nat.eq_zero_or_pos (psiStoppingTime G d a ε traj) with hT0 | hT_pos
    · rw [hT0, Nat.cast_zero]; exact mul_nonneg (div_nonneg hM_pos.le hε.1.le)
        (Real.log_nonneg ((one_le_div hΦmin_pos).mpr hΦ0_ge))
    · let T := psiStoppingTime G d a ε traj
      have hpow : ∀ k ≤ T,
          psiPotential G d a (traj k) ≤ (1 - ε / M) ^ k * psiPotential G d a S₀ := fun k hk ↦ by
        induction k with
        | zero => simp [htraj_iff.2.1]
        | succ k ih =>
          have hk_lt : k < T := Nat.lt_of_succ_le hk
          have hnext : psiPotential G d a (traj (k + 1)) ≤
              (1 - ε / M) * psiPotential G d a (traj k) := by linarith [hstep k hk_lt]
          exact hnext.trans ((mul_le_mul_of_nonneg_left (ih hk_lt.le) h1mr_pos.le).trans_eq
            (by rw [pow_succ']; ring))
      have hexp_lt : 1 - ε / M < Real.exp (-(ε / M)) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_lt_exp (neg_ne_zero.mpr hr_pos.ne')
      have hpow_lt : (1 - ε / M) ^ T < Real.exp ((T : ℝ) * -(ε / M)) :=
        Real.exp_nat_mul (-(ε / M)) T ▸ pow_lt_pow_left₀ hexp_lt h1mr_pos.le hT_pos.ne'
      have hΦT_lt := (minPsiPotential_le (htraj.mem_profiles T)).trans_lt
        ((hpow T le_rfl).trans_lt (mul_lt_mul_of_pos_right hpow_lt hΦ0_pos))
      have hexp_pos : 0 < Real.exp ((T : ℝ) * (ε / M)) := Real.exp_pos _
      have hexp_bound : Real.exp ((T : ℝ) * (ε / M)) <
          psiPotential G d a S₀ / minPsiPotential G d a := by
        rw [lt_div_iff₀ hΦmin_pos]
        have hcancel : Real.exp ((T : ℝ) * (ε / M)) * Real.exp ((T : ℝ) * -(ε / M)) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        exact (mul_lt_mul_of_pos_left hΦT_lt hexp_pos).trans_eq
          (by rw [← mul_assoc, hcancel, one_mul])
      have hdiv := (le_div_iff₀ hr_pos).mpr
        (Real.log_exp ((T : ℝ) * (ε / M)) ▸ (Real.log_lt_log hexp_pos hexp_bound).le)
      rwa [div_div_eq_mul_div, mul_div_assoc, mul_comm] at hdiv
  have hnum_le := (psiPotential_le_psiSocialCost hw hL S₀).trans
    (psiSocialCost_le_card_mul_maxPsiPlayerCost d a htraj_iff.1)
  have hlog_le := Real.log_le_log (div_pos hΦ0_pos hΦmin_pos)
    (div_le_div₀ (hΦ0_pos.le.trans hnum_le) hnum_le hmin_pos hΦmin_ge)
  exact ⟨heq_psi, heq_G, hT_bound,
    mul_le_mul_of_nonneg_left hlog_le (div_nonneg hM_pos.le hε.1.le)⟩

private lemma mul_log_div_minPosCoeff_le [Fintype ι] [Nonempty ι] [Finite E]
    (hS : NonemptyStrategies G) (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (hnorm : 1 ≤ minPosCoeff d a) (hε : ε ∈ Set.Ioo 0 1) {M : ℝ} (hM : 0 ≤ M) :
    (M / ε) * Real.log (((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) / minPosCoeff d a) ≤
      (M / ε) * Real.log ((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) := by
  have := nonempty_resource_of_nonemptyStrategies hS
  obtain ⟨u₀⟩ := ‹Nonempty ι›; obtain ⟨S₀, hS₀⟩ := hS.profiles_nonempty
  have hmin_pos : 0 < minPosCoeff d a := minPosCoeff_pos hL
  have hc_pos := (hmin_pos.trans_le (minPosCoeff_le_psiPlayerCost hS hw hL u₀ hS₀)).trans_le
    (le_maxPsiPlayerCost hS₀ u₀)
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hprod_pos : 0 < (Fintype.card ι : ℝ) * maxPsiPlayerCost G d a := mul_pos hN_pos hc_pos
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos hprod_pos hmin_pos) (div_le_self hprod_pos.le hnorm))
    (div_nonneg hM hε.1.le)

private lemma step_cost_and_potential_decrement_of_mul_bound [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Fintype E] (hS : NonemptyStrategies G) (hw : WeightCondition G W)
    (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1) {K : ℝ} (hK : 1 ≤ K)
    {S : ι → Finset E} {u_t : ι} {s_star : Finset E} (hopt : IsPsiOptimalMove G d a ε S u_t s_star)
    (hmul : ∀ u : ι, ∃ s' ∈ G.strategies u, psiPlayerCost G d a u (Function.update S u s') ≤
      K * psiPlayerCost G d a u_t (Function.update S u_t s_star)) :
    (∀ u : ι, (ε / K) * psiPlayerCost G d a u S ≤
        psiPlayerCost G d a u_t S - psiPlayerCost G d a u_t (Function.update S u_t s_star)) ∧
      (ε / ((Fintype.card ι : ℝ) * K)) * psiPotential G d a S ≤
        psiPotential G d a S - psiPotential G d a (Function.update S u_t s_star) := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hplayer : ∀ u : ι, (ε / K) * psiPlayerCost G d a u S ≤
      psiPlayerCost G d a u_t S - psiPlayerCost G d a u_t (Function.update S u_t s_star) := by
    intro u; by_cases hact : u ∈ psiActivePlayers G d a ε S
    · obtain ⟨s', hm⟩ := mem_psiActivePlayers_iff.mp hact
      linarith [isPsiOptimalMove_cost_sub_le_of_move hS hε.2 hopt hm,
        (move_cost_reduction_gt hε.2 hm).2,
        mul_le_mul_of_nonneg_right (div_le_self hε.1.le hK) (psiPlayerCost_nonneg hw hL u S)]
    · obtain ⟨s', hs', hcmp⟩ := hmul u
      have hnot_lt : psiPlayerCost G d a u S ≤
          (1 / (1 - ε)) * psiPlayerCost G d a u (Function.update S u s') :=
        le_of_not_gt fun hlt ↦ hact (mem_psiActivePlayers_iff.mpr
          ⟨s', isApproxCostMoveOn_iff.mpr ⟨hs', hlt⟩⟩)
      have hsmall : (1 - ε) * psiPlayerCost G d a u S ≤
          psiPlayerCost G d a u (Function.update S u s') := by
        rwa [one_div_mul_eq_div, le_div_iff₀ h1mε, mul_comm] at hnot_lt
      obtain ⟨hbig1, hbig2⟩ := move_cost_reduction_gt hε.2 (isPsiOptimalMove_iff.mp hopt).2.1
      have hcu_lt : psiPlayerCost G d a u S < K * psiPlayerCost G d a u_t S :=
        lt_of_mul_lt_mul_left ((hsmall.trans hcmp).trans_lt
          ((mul_lt_mul_of_pos_left hbig1 hK_pos).trans_eq (by ring))) h1mε.le
      have hdiv_lt : (ε / K) * psiPlayerCost G d a u S < ε * psiPlayerCost G d a u_t S := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hK_pos]; nlinarith [hε.1]
      linarith
  obtain ⟨m, -, hm_soc, hpot_soc⟩ := exists_max_psiPlayerCost_ge_social_and_potential hw hL S
  have h1 : (ε / ((Fintype.card ι : ℝ) * K)) * psiPotential G d a S ≤
      (ε / K) * psiPlayerCost G d a m S :=
    (by ring : (ε / ((Fintype.card ι : ℝ) * K)) * psiPotential G d a S =
      (ε / K) * ((1 / (Fintype.card ι : ℝ)) * psiPotential G d a S)) ▸
      mul_le_mul_of_nonneg_left (hpot_soc.trans hm_soc) (div_nonneg hε.1.le hK_pos.le)
  exact ⟨hplayer, by linarith [h1, hplayer m, isExactPotential_psiPotential G d a S u_t s_star]⟩

end MultiplicativeDecayHelpers

/-! ### Symmetric Strategy Convergence (Appendix A.1) -/

section SymmetricConvergence

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable {G : WeightedCongestionGame ι E} {W A ε : ℝ} {d : ℕ} {a : E → ℕ → ℝ}

private lemma one_le_sym_factor (hW : 1 ≤ W) (d : ℕ) : 1 ≤ W + (d.factorial : ℝ) * W ^ (d + 1) := by
  linarith [mul_nonneg (Nat.cast_nonneg d.factorial) (pow_nonneg (zero_le_one.trans hW) (d + 1))]

/-- Unilateral player cost comparison on a shared strategy `s_star`:
`psiPlayerCost G d a u (Function.update S u s_star) ≤
(W + d! * W ^ (d + 1)) * psiPlayerCost G d a u_t (Function.update S u_t s_star)`. -/
theorem psiPlayerCost_update_le_sym_mul (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (S : ι → Finset E) (u u_t : ι) (s_star : Finset E) :
    psiPlayerCost G d a u (Function.update S u s_star) ≤
      (W + (d.factorial : ℝ) * W ^ (d + 1)) *
        psiPlayerCost G d a u_t (Function.update S u_t s_star) := by
  let S_u := Function.update S u s_star; let S_ut := Function.update S u_t s_star
  have hedge : ∀ e ∈ s_star, psiResourceCost G d a S_u e ≤
      (1 + (d.factorial : ℝ) * W ^ d) * psiResourceCost G d a S_ut e := fun e he ↦ by
    rw [psiResourceCost_apply, psiResourceCost_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hM_nn := G.userWeights_nonneg hw.weight_nonneg S_ut e
    have hcons_nn : ∀ x ∈ G.weight u ::ₘ G.userWeights S_ut e, 0 ≤ x := fun x hx ↦
      (Multiset.mem_cons.mp hx).elim (fun h ↦ h ▸ hw.weight_nonneg u) (hM_nn x)
    have h1_mem : ∃ x ∈ G.userWeights S_ut e, 1 ≤ x := ⟨G.weight u_t,
      G.weight_mem_userWeights_of_mem (by simpa [S_ut] using he), hw.one_le_weight u_t⟩
    have hpsi1 :=
      ((psiFunc_mono_submultiset k (G.userWeights_update_le_cons_update u u_t he) hcons_nn).trans
        (psiFunc_cons_mono_left k (hw.weight_nonneg u) (hw.weight_le u) hM_nn)).trans
        (psiFunc_cons_le_one_add_factorial_mul_pow k hM_nn h1_mem hw.one_le_upper)
    have hfac : (k.factorial : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hkd
    have hfac_pow : 1 + (k.factorial : ℝ) * W ^ k ≤ 1 + (d.factorial : ℝ) * W ^ d := by
      linarith [mul_le_mul hfac (pow_le_pow_right₀ hw.one_le_upper hkd)
        (pow_nonneg (zero_le_one.trans hw.one_le_upper) k) (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left
      (hpsi1.trans (mul_le_mul_of_nonneg_right hfac_pow (psiFunc_nonneg k hM_nn)))
      (hL.coeff_nonneg e hk)).trans_eq (by ring)
  have hsum_nn := Finset.sum_nonneg fun e (_ : e ∈ s_star) ↦ psiResourceCost_nonneg hw hL S_ut e
  have hsum_le := (Finset.sum_le_sum hedge).trans (Finset.mul_sum _ _ _).symm.le
  have hw_ut : ∑ e ∈ s_star, psiResourceCost G d a S_ut e ≤ psiPlayerCost G d a u_t S_ut := by
    rw [psiPlayerCost_apply]; dsimp only [S_ut]; rw [Function.update_self]
    simpa [one_mul] using mul_le_mul_of_nonneg_right (hw.one_le_weight u_t) hsum_nn
  have hW_nn : 0 ≤ W := zero_le_one.trans hw.one_le_upper
  rw [psiPlayerCost_apply]
  change G.weight u * ∑ e ∈ Function.update S u s_star u, psiResourceCost G d a S_u e ≤ _
  rw [Function.update_self]
  exact ((mul_le_mul (hw.weight_le u) hsum_le
    (Finset.sum_nonneg fun e _ ↦ psiResourceCost_nonneg hw hL S_u e) hW_nn).trans_eq
    (by rw [pow_succ]; ring)).trans (mul_le_mul_of_nonneg_left hw_ut (by positivity))

/-- Under symmetric strategy sets, any optimal dynamic move `(u_t, s_star)` reduces `u_t`'s cost by
at least `(ε / (W + d! * W ^ (d + 1))) * psiPlayerCost G d a u S` and `psiPotential` by at least
`(ε / (N * (W + d! * W ^ (d + 1)))) * psiPotential G d a S`. -/
theorem sym_step_cost_and_potential_decrement [Nonempty ι] [Fintype E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1)
    (hSym : ∀ u v : ι, G.strategies u = G.strategies v) {S : ι → Finset E} {u_t : ι}
    {s_star : Finset E} (hopt : IsPsiOptimalMove G d a ε S u_t s_star) :
    (∀ u : ι, (ε / (W + (d.factorial : ℝ) * W ^ (d + 1))) * psiPlayerCost G d a u S ≤
        psiPlayerCost G d a u_t S - psiPlayerCost G d a u_t (Function.update S u_t s_star)) ∧
      (ε / ((Fintype.card ι : ℝ) * (W + (d.factorial : ℝ) * W ^ (d + 1)))) * psiPotential G d a S ≤
        psiPotential G d a S - psiPotential G d a (Function.update S u_t s_star) :=
  step_cost_and_potential_decrement_of_mul_bound hS hw hL hε (one_le_sym_factor hw.one_le_upper d)
    hopt fun u ↦ ⟨s_star, (hSym u u_t).symm ▸ (isPsiOptimalMove_iff.mp hopt).1.mem,
      psiPlayerCost_update_le_sym_mul hw hL S u u_t s_star⟩

/-- Trajectory-level symmetric cost-reduction and multiplicative potential-decrement bounds along
any `IsPsiDynamicTrajectory` at every iteration `t < psiStoppingTime G d a ε traj`. -/
theorem sym_traj_cost_and_potential_decrement [Nonempty ι] [Fintype E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1)
    (hSym : ∀ u v : ι, G.strategies u = G.strategies v) {S₀ : ι → Finset E}
    {traj : ℕ → ι → Finset E} (htraj : IsPsiDynamicTrajectory G d a ε S₀ traj) {t : ℕ}
    (ht : t < psiStoppingTime G d a ε traj) :
    (∃ u_t s_star, IsPsiOptimalMove G d a ε (traj t) u_t s_star ∧
        traj (t + 1) = Function.update (traj t) u_t s_star ∧ ∀ u : ι,
          (ε / (W + (d.factorial : ℝ) * W ^ (d + 1))) * psiPlayerCost G d a u (traj t) ≤
            psiPlayerCost G d a u_t (traj t) - psiPlayerCost G d a u_t (traj (t + 1))) ∧
      (ε / ((Fintype.card ι : ℝ) * (W + (d.factorial : ℝ) * W ^ (d + 1)))) *
          psiPotential G d a (traj t) ≤
        psiPotential G d a (traj t) - psiPotential G d a (traj (t + 1)) := by
  obtain ⟨u_t, s_star, hopt, hupd⟩ :=
    ((isPsiDynamicTrajectory_iff.mp htraj).2.2 t).2 (not_equilibrium_of_lt_psiStoppingTime ht)
  obtain ⟨hcost, hpot⟩ := sym_step_cost_and_potential_decrement hS hw hL hε hSym hopt
  exact ⟨⟨u_t, s_star, hopt, hupd, fun u ↦ hupd ▸ hcost u⟩, hupd ▸ hpot⟩

/-- Symmetric trajectory convergence bound and equilibrium attainment for `psiStoppingTime`. -/
theorem psiStoppingTime_le_sym_bound [Nonempty ι] [Fintype E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1)
    (hSym : ∀ u v : ι, G.strategies u = G.strategies v) {S₀ : ι → Finset E}
    {traj : ℕ → ι → Finset E} (htraj : IsPsiDynamicTrajectory G d a ε S₀ traj) :
    IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
        (traj (psiStoppingTime G d a ε traj)) ∧
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
        (traj (psiStoppingTime G d a ε traj)) ∧
      (psiStoppingTime G d a ε traj : ℝ) ≤
        (((Fintype.card ι : ℝ) * (W + (d.factorial : ℝ) * W ^ (d + 1))) / ε) *
          Real.log (psiPotential G d a S₀ / minPsiPotential G d a) ∧
      (((Fintype.card ι : ℝ) * (W + (d.factorial : ℝ) * W ^ (d + 1))) / ε) *
          Real.log (psiPotential G d a S₀ / minPsiPotential G d a) ≤
        (((Fintype.card ι : ℝ) * (W + (d.factorial : ℝ) * W ^ (d + 1))) / ε) *
          Real.log (((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) / minPosCoeff d a) := by
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hM1 : 1 ≤ (Fintype.card ι : ℝ) * (W + (d.factorial : ℝ) * W ^ (d + 1)) := by
    nlinarith [one_le_sym_factor hw.one_le_upper d]
  exact psiStoppingTime_le_of_mul_potential_step hS hw hL hε hM1 htraj fun t ht ↦
    (sym_traj_cost_and_potential_decrement hS hw hL hε hSym htraj ht).2

/-- Normalized symmetric trajectory runtime bound under `1 ≤ minPosCoeff d a`. -/
theorem psiStoppingTime_le_sym_bound_of_one_le_minPosCoeff [Nonempty ι] [Finite E]
    (hS : NonemptyStrategies G) (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (hnorm : 1 ≤ minPosCoeff d a) (hε : ε ∈ Set.Ioo 0 1)
    (hSym : ∀ u v : ι, G.strategies u = G.strategies v) {S₀ : ι → Finset E}
    {traj : ℕ → ι → Finset E} (htraj : IsPsiDynamicTrajectory G d a ε S₀ traj) :
    IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
        (traj (psiStoppingTime G d a ε traj)) ∧
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
        (traj (psiStoppingTime G d a ε traj)) ∧
      (psiStoppingTime G d a ε traj : ℝ) ≤
        (((Fintype.card ι : ℝ) * (W + (d.factorial : ℝ) * W ^ (d + 1))) / ε) *
          Real.log ((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) := by
  cases nonempty_fintype E
  obtain ⟨heq_psi, heq_G, h1, h2⟩ := psiStoppingTime_le_sym_bound hS hw hL hε hSym htraj
  have hM_nn := mul_nonneg (Nat.cast_nonneg (Fintype.card ι))
    (zero_le_one.trans (one_le_sym_factor hw.one_le_upper d))
  exact ⟨heq_psi, heq_G, (h1.trans h2).trans (mul_log_div_minPosCoeff_le hS hw hL hnorm hε hM_nn)⟩

/-- Symmetric convergence bound and equilibrium attainment for `psiRuntime G d a ε S₀`. -/
theorem psiRuntime_le_sym_bound [Nonempty ι] [Fintype E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1)
    (hSym : ∀ u v : ι, G.strategies u = G.strategies v) {S₀ : ι → Finset E}
    (hS₀ : S₀ ∈ Set.pi Set.univ G.strategies) :
    IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
        (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
        (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
      (psiRuntime G d a ε S₀ : ℝ) ≤
        (((Fintype.card ι : ℝ) * (W + (d.factorial : ℝ) * W ^ (d + 1))) / ε) *
          Real.log (psiPotential G d a S₀ / minPsiPotential G d a) ∧
      (((Fintype.card ι : ℝ) * (W + (d.factorial : ℝ) * W ^ (d + 1))) / ε) *
          Real.log (psiPotential G d a S₀ / minPsiPotential G d a) ≤
        (((Fintype.card ι : ℝ) * (W + (d.factorial : ℝ) * W ^ (d + 1))) / ε) *
          Real.log (((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) / minPosCoeff d a) := by
  rw [psiRuntime_def]
  exact psiStoppingTime_le_sym_bound hS hw hL hε hSym
    (isPsiDynamicTrajectory_psiDynamicSeq hS hε hS₀)

/-- Worst-case symmetric runtime bound and equilibrium attainment across all feasible `S₀`. -/
theorem maxPsiRuntime_le_sym_bound [Nonempty ι] [Finite E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1)
    (hSym : ∀ u v : ι, G.strategies u = G.strategies v) :
    (maxPsiRuntime G d a ε : ℝ) ≤
        (((Fintype.card ι : ℝ) * (W + (d.factorial : ℝ) * W ^ (d + 1))) / ε) *
          Real.log (((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) / minPosCoeff d a) ∧
      ∀ S₀ ∈ Set.pi Set.univ G.strategies, psiRuntime G d a ε S₀ ≤ maxPsiRuntime G d a ε ∧
        IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
        IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) := by
  cases nonempty_fintype E
  refine maxPsiRuntime_le_of_psiRuntime_le hS fun S₀ hS₀ ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := psiRuntime_le_sym_bound hS hw hL hε hSym hS₀
  exact ⟨h1, h2, h3.trans h4⟩

/-- Normalized worst-case symmetric runtime bound under `1 ≤ minPosCoeff d a`. -/
theorem maxPsiRuntime_le_sym_bound_of_one_le_minPosCoeff [Nonempty ι] [Finite E]
    (hS : NonemptyStrategies G) (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (hnorm : 1 ≤ minPosCoeff d a) (hε : ε ∈ Set.Ioo 0 1)
    (hSym : ∀ u v : ι, G.strategies u = G.strategies v) :
    (maxPsiRuntime G d a ε : ℝ) ≤
        (((Fintype.card ι : ℝ) * (W + (d.factorial : ℝ) * W ^ (d + 1))) / ε) *
          Real.log ((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) ∧
      ∀ S₀ ∈ Set.pi Set.univ G.strategies, psiRuntime G d a ε S₀ ≤ maxPsiRuntime G d a ε ∧
        IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
        IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) := by
  obtain ⟨hbound, hall⟩ := maxPsiRuntime_le_sym_bound hS hw hL hε hSym
  have hM_nn := mul_nonneg (Nat.cast_nonneg (Fintype.card ι))
    (zero_le_one.trans (one_le_sym_factor hw.one_le_upper d))
  exact ⟨hbound.trans (mul_log_div_minPosCoeff_le hS hw hL hnorm hε hM_nn), hall⟩

end SymmetricConvergence

/-! ### General Heterogeneous-Strategy Convergence (Appendix A.2) -/

section GeneralConvergence

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
variable {G : WeightedCongestionGame ι E} {W A ε : ℝ} {d : ℕ} {a : E → ℕ → ℝ}

/-- Cross-resource $\hat{\Psi}$-latency bound between any `e` under `Function.update S u s'` and
any selected resource `e' ∈ s_star` under `Function.update S u_t s_star`. -/
theorem psiResourceCost_update_le_mul (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (S : ι → Finset E) (u u_t : ι) (s' s_star : Finset E) (e : E) {e' : E} (he' : e' ∈ s_star) :
    psiResourceCost G d a (Function.update S u s') e ≤
      (Fintype.card ι : ℝ) ^ d * W ^ d * ((1 + d).factorial : ℝ) * A *
        psiResourceCost G d a (Function.update S u_t s_star) e' := by
  let S_u := Function.update S u s'; let S_ut := Function.update S u_t s_star
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hNW1 : 1 ≤ (Fintype.card ι : ℝ) * W := by nlinarith [hw.one_le_upper]
  have hload_le : G.load S_u e ≤ (Fintype.card ι : ℝ) * W :=
    (G.load_le_sum_weight hw.weight_nonneg S_u e).trans
      ((Finset.sum_le_sum fun v _ ↦ hw.weight_le v).trans (by simp))
  have hlhs_le : psiResourceCost G d a S_u e ≤
      (d.factorial : ℝ) * ((Fintype.card ι : ℝ) ^ d * W ^ d) *
        ∑ k ∈ Finset.range (d + 1), a e k := by
    rw [psiResourceCost_apply, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 := G.load_def S_u e ▸
      psiFunc_le_factorial_mul_sum_pow k (G.userWeights_nonneg hw.weight_nonneg S_u e)
    have hfac : (k.factorial : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hkd
    have hpow : G.load S_u e ^ k ≤ (Fintype.card ι : ℝ) ^ d * W ^ d :=
      ((pow_le_pow_left₀ (G.load_nonneg hw.weight_nonneg S_u e) hload_le k).trans
        (pow_le_pow_right₀ hNW1 hkd)).trans_eq (mul_pow _ _ _)
    have hpsi := h1.trans (mul_le_mul hfac hpow
      (pow_nonneg (G.load_nonneg hw.weight_nonneg S_u e) k) (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_left hpsi (hL.coeff_nonneg e hk)).trans_eq (by ring)
  obtain ⟨k₀, hk₀, hpos₀⟩ := hL.exists_pos_coeff e'
  have hpsi_ge_one : 1 ≤ psiFunc k₀ (G.userWeights S_ut e') :=
    one_le_psiFunc_of_exists_ge_one k₀ (G.userWeights_nonneg hw.weight_nonneg S_ut e')
      ⟨G.weight u_t, G.weight_mem_userWeights_of_mem (by simpa [S_ut] using he'),
        hw.one_le_weight u_t⟩
  have ha_le_edge : a e' k₀ ≤ psiResourceCost G d a S_ut e' := by
    rw [psiResourceCost_apply]
    exact (by simpa [mul_one] using mul_le_mul_of_nonneg_left hpsi_ge_one hpos₀.le :
      a e' k₀ ≤ a e' k₀ * psiFunc k₀ (G.userWeights S_ut e')).trans (Finset.single_le_sum
      (fun k hk ↦ mul_nonneg (hL.coeff_nonneg e' hk)
        (psiFunc_nonneg k (G.userWeights_nonneg hw.weight_nonneg S_ut e'))) hk₀)
  have hsum_le_edge : ∑ k ∈ Finset.range (d + 1), a e k ≤
      ((d : ℝ) + 1) * A * psiResourceCost G d a S_ut e' := by
    have h1 : ∑ k ∈ Finset.range (d + 1), a e k ≤ ((d : ℝ) + 1) * A * a e' k₀ :=
      (Finset.sum_le_sum fun k hk ↦ hL.coeff_le_mul_of_pos hk₀ hk hpos₀).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring)
    exact h1.trans
      (mul_le_mul_of_nonneg_left ha_le_edge (mul_nonneg (by positivity) hL.ratio_pos.le))
  have hfac_eq : ((d : ℝ) + 1) * (d.factorial : ℝ) = ((1 + d).factorial : ℝ) := by
    rw [Nat.add_comm 1 d, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hW_nn : 0 ≤ W := zero_le_one.trans hw.one_le_upper
  exact (hlhs_le.trans (mul_le_mul_of_nonneg_left hsum_le_edge (by positivity))).trans_eq
    (by rw [← hfac_eq]; ring)

/-- General two-player unilateral $\hat{\Psi}$-cost comparison across arbitrary `s'` and nonempty
`s_star`: `psiPlayerCost G d a u (Function.update S u s') ≤
psiMu N E d A W * psiPlayerCost G d a u_t (Function.update S u_t s_star)`. -/
theorem psiPlayerCost_update_le_psiMu_mul [Fintype E] (hw : WeightCondition G W)
    (hL : LatencyCondition G d a A) (S : ι → Finset E) (u u_t : ι) (s' : Finset E)
    {s_star : Finset E} (hs_star : s_star.Nonempty) :
    psiPlayerCost G d a u (Function.update S u s') ≤
      psiMu (Fintype.card ι) (Fintype.card E) d A W *
        psiPlayerCost G d a u_t (Function.update S u_t s_star) := by
  obtain ⟨e', he'⟩ := hs_star
  let S_u := Function.update S u s'; let S_ut := Function.update S u_t s_star
  have hedge_le_cost : psiResourceCost G d a S_ut e' ≤ psiPlayerCost G d a u_t S_ut := by
    refine (Finset.single_le_sum (fun e'' _ ↦ psiResourceCost_nonneg hw hL S_ut e'') he').trans ?_
    rw [psiPlayerCost_apply]
    change _ ≤ G.weight u_t * ∑ e'' ∈ Function.update S u_t s_star u_t, psiResourceCost G d a _ _
    rw [Function.update_self]
    simpa [one_mul] using mul_le_mul_of_nonneg_right (hw.one_le_weight u_t)
      (Finset.sum_nonneg fun e'' _ ↦ psiResourceCost_nonneg hw hL S_ut e'')
  let C := (Fintype.card ι : ℝ) ^ d * W ^ d * ((1 + d).factorial : ℝ) * A
  have hW_nn : 0 ≤ W := zero_le_one.trans hw.one_le_upper
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity) hL.ratio_pos.le
  have hcard : ((s'.card : ℕ) : ℝ) ≤ (Fintype.card E : ℝ) := by
    exact_mod_cast Finset.card_le_univ s'
  have hsum_le : ∑ e ∈ s', psiResourceCost G d a S_u e ≤
      (Fintype.card E : ℝ) * (C * psiPlayerCost G d a u_t S_ut) := by
    calc
      ∑ e ∈ s', psiResourceCost G d a S_u e ≤ ∑ _e ∈ s', (C * psiPlayerCost G d a u_t S_ut) :=
        Finset.sum_le_sum fun e _ ↦ (psiResourceCost_update_le_mul hw hL S u u_t s' s_star e
          he').trans (mul_le_mul_of_nonneg_left hedge_le_cost hC_nn)
      _ = ((s'.card : ℕ) : ℝ) * (C * psiPlayerCost G d a u_t S_ut) := by simp
      _ ≤ (Fintype.card E : ℝ) * (C * psiPlayerCost G d a u_t S_ut) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hC_nn (psiPlayerCost_nonneg hw hL u_t S_ut))
  rw [psiPlayerCost_apply, psiMu_def]
  change G.weight u * ∑ e ∈ Function.update S u s' u, psiResourceCost G d a S_u e ≤ _
  rw [Function.update_self]
  exact (mul_le_mul (hw.weight_le u) hsum_le
    (Finset.sum_nonneg fun e _ ↦ psiResourceCost_nonneg hw hL S_u e) hW_nn).trans_eq
    (by dsimp [C]; rw [pow_succ]; ring)

/-- For arbitrary heterogeneous strategy sets, any optimal dynamic move `(u_t, s_star)` reduces
`u_t`'s cost by at least `(ε / psiMu N E d A W) * psiPlayerCost G d a u S` and `psiPotential` by
at least `(ε / (N * psiMu N E d A W)) * psiPotential G d a S`. -/
theorem asym_step_cost_and_potential_decrement [Fintype E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1)
    {S : ι → Finset E} {u_t : ι} {s_star : Finset E}
    (hopt : IsPsiOptimalMove G d a ε S u_t s_star) :
    (∀ u : ι, (ε / psiMu (Fintype.card ι) (Fintype.card E) d A W) * psiPlayerCost G d a u S ≤
        psiPlayerCost G d a u_t S - psiPlayerCost G d a u_t (Function.update S u_t s_star)) ∧
      (ε / ((Fintype.card ι : ℝ) * psiMu (Fintype.card ι) (Fintype.card E) d A W)) *
          psiPotential G d a S ≤
        psiPotential G d a S - psiPotential G d a (Function.update S u_t s_star) := by
  have := nonempty_resource_of_nonemptyStrategies hS
  have hμ1 := one_le_psiMu (Fintype.card_pos (α := ι)) (Fintype.card_pos (α := E)) d
    hL.one_le_ratio hw.one_le_upper
  exact step_cost_and_potential_decrement_of_mul_bound hS hw hL hε hμ1 hopt fun u ↦ by
    obtain ⟨s', hs'⟩ := hS.strategies_nonempty u
    exact ⟨s', hs', psiPlayerCost_update_le_psiMu_mul hw hL S u u_t s'
      (hS.strategy_nonempty (isPsiOptimalMove_iff.mp hopt).1.mem)⟩

/-- Trajectory-level general cost-reduction and multiplicative potential-decrement bounds along
any `IsPsiDynamicTrajectory` at every iteration `t < psiStoppingTime G d a ε traj`. -/
theorem asym_traj_cost_and_potential_decrement [Fintype E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1)
    {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E} (htraj : IsPsiDynamicTrajectory G d a ε S₀ traj)
    {t : ℕ} (ht : t < psiStoppingTime G d a ε traj) :
    (∃ u_t s_star, IsPsiOptimalMove G d a ε (traj t) u_t s_star ∧
        traj (t + 1) = Function.update (traj t) u_t s_star ∧ ∀ u : ι,
          (ε / psiMu (Fintype.card ι) (Fintype.card E) d A W) * psiPlayerCost G d a u (traj t) ≤
            psiPlayerCost G d a u_t (traj t) - psiPlayerCost G d a u_t (traj (t + 1))) ∧
      (ε / ((Fintype.card ι : ℝ) * psiMu (Fintype.card ι) (Fintype.card E) d A W)) *
          psiPotential G d a (traj t) ≤
        psiPotential G d a (traj t) - psiPotential G d a (traj (t + 1)) := by
  obtain ⟨u_t, s_star, hopt, hupd⟩ :=
    ((isPsiDynamicTrajectory_iff.mp htraj).2.2 t).2 (not_equilibrium_of_lt_psiStoppingTime ht)
  obtain ⟨hcost, hpot⟩ := asym_step_cost_and_potential_decrement hS hw hL hε hopt
  exact ⟨⟨u_t, s_star, hopt, hupd, fun u ↦ hupd ▸ hcost u⟩, hupd ▸ hpot⟩

/-- Trajectory-level general cost-reduction and potential-decrement bounds specialized to
`maxCoeffRatio d a`. -/
theorem asym_traj_cost_decrement_maxCoeffRatio [Fintype E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1)
    {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E} (htraj : IsPsiDynamicTrajectory G d a ε S₀ traj)
    {t : ℕ} (ht : t < psiStoppingTime G d a ε traj) :
    (∃ u_t s_star, IsPsiOptimalMove G d a ε (traj t) u_t s_star ∧
        traj (t + 1) = Function.update (traj t) u_t s_star ∧ ∀ u : ι,
          (ε / psiMu (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W) *
              psiPlayerCost G d a u (traj t) ≤
            psiPlayerCost G d a u_t (traj t) - psiPlayerCost G d a u_t (traj (t + 1))) ∧
      (ε / ((Fintype.card ι : ℝ) *
          psiMu (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W)) *
          psiPotential G d a (traj t) ≤
        psiPotential G d a (traj t) - psiPotential G d a (traj (t + 1)) := by
  have := nonempty_resource_of_nonemptyStrategies hS
  exact asym_traj_cost_and_potential_decrement hS hw hL.with_maxCoeffRatio hε htraj ht

/-- General trajectory convergence bound and equilibrium attainment for `psiStoppingTime`. -/
theorem psiStoppingTime_le_asym_bound [Fintype E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1)
    {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E} (htraj : IsPsiDynamicTrajectory G d a ε S₀ traj) :
    IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
        (traj (psiStoppingTime G d a ε traj)) ∧
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
        (traj (psiStoppingTime G d a ε traj)) ∧
      (psiStoppingTime G d a ε traj : ℝ) ≤
        (((Fintype.card ι : ℝ) * psiMu (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log (psiPotential G d a S₀ / minPsiPotential G d a) ∧
      (((Fintype.card ι : ℝ) * psiMu (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log (psiPotential G d a S₀ / minPsiPotential G d a) ≤
        (((Fintype.card ι : ℝ) * psiMu (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log (((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) / minPosCoeff d a) := by
  have := nonempty_resource_of_nonemptyStrategies hS
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hμ1 := one_le_psiMu (Fintype.card_pos (α := ι)) (Fintype.card_pos (α := E)) d
    hL.one_le_ratio hw.one_le_upper
  exact psiStoppingTime_le_of_mul_potential_step hS hw hL hε (by nlinarith) htraj fun t ht ↦
    (asym_traj_cost_and_potential_decrement hS hw hL hε htraj ht).2

/-- Normalized general trajectory runtime bound under `1 ≤ minPosCoeff d a`. -/
theorem psiStoppingTime_le_asym_bound_of_one_le_minPosCoeff [Fintype E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hnorm : 1 ≤ minPosCoeff d a)
    (hε : ε ∈ Set.Ioo 0 1) {S₀ : ι → Finset E} {traj : ℕ → ι → Finset E}
    (htraj : IsPsiDynamicTrajectory G d a ε S₀ traj) :
    IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
        (traj (psiStoppingTime G d a ε traj)) ∧
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
        (traj (psiStoppingTime G d a ε traj)) ∧
      (psiStoppingTime G d a ε traj : ℝ) ≤
        (((Fintype.card ι : ℝ) * psiMu (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log ((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) := by
  have := nonempty_resource_of_nonemptyStrategies hS
  obtain ⟨heq_psi, heq_G, h1, h2⟩ := psiStoppingTime_le_asym_bound hS hw hL hε htraj
  have hμ1 := one_le_psiMu (Fintype.card_pos (α := ι)) (Fintype.card_pos (α := E)) d
    hL.one_le_ratio hw.one_le_upper
  have hM_nn := mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) (zero_le_one.trans hμ1)
  exact ⟨heq_psi, heq_G, (h1.trans h2).trans (mul_log_div_minPosCoeff_le hS hw hL hnorm hε hM_nn)⟩

/-- General convergence bound and equilibrium attainment for `psiRuntime G d a ε S₀`. -/
theorem psiRuntime_le_asym_bound [Fintype E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1)
    {S₀ : ι → Finset E} (hS₀ : S₀ ∈ Set.pi Set.univ G.strategies) :
    IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
        (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
      IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
        (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
      (psiRuntime G d a ε S₀ : ℝ) ≤
        (((Fintype.card ι : ℝ) * psiMu (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log (psiPotential G d a S₀ / minPsiPotential G d a) ∧
      (((Fintype.card ι : ℝ) * psiMu (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log (psiPotential G d a S₀ / minPsiPotential G d a) ≤
        (((Fintype.card ι : ℝ) * psiMu (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log (((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) / minPosCoeff d a) := by
  rw [psiRuntime_def]
  exact psiStoppingTime_le_asym_bound hS hw hL hε (isPsiDynamicTrajectory_psiDynamicSeq hS hε hS₀)

/-- Worst-case general runtime bound and equilibrium attainment across all feasible `S₀`. -/
theorem maxPsiRuntime_le_asym_bound [Fintype E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1) :
    (maxPsiRuntime G d a ε : ℝ) ≤
        (((Fintype.card ι : ℝ) * psiMu (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log (((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) / minPosCoeff d a) ∧
      ∀ S₀ ∈ Set.pi Set.univ G.strategies, psiRuntime G d a ε S₀ ≤ maxPsiRuntime G d a ε ∧
        IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
        IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) := by
  refine maxPsiRuntime_le_of_psiRuntime_le hS fun S₀ hS₀ ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := psiRuntime_le_asym_bound hS hw hL hε hS₀
  exact ⟨h1, h2, h3.trans h4⟩

/-- Normalized worst-case general runtime bound under `1 ≤ minPosCoeff d a`. -/
theorem maxPsiRuntime_le_asym_bound_of_one_le_minPosCoeff [Fintype E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hnorm : 1 ≤ minPosCoeff d a)
    (hε : ε ∈ Set.Ioo 0 1) :
    (maxPsiRuntime G d a ε : ℝ) ≤
        (((Fintype.card ι : ℝ) * psiMu (Fintype.card ι) (Fintype.card E) d A W) / ε) *
          Real.log ((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) ∧
      ∀ S₀ ∈ Set.pi Set.univ G.strategies, psiRuntime G d a ε S₀ ≤ maxPsiRuntime G d a ε ∧
        IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
        IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) := by
  have := nonempty_resource_of_nonemptyStrategies hS
  obtain ⟨hbound, hall⟩ := maxPsiRuntime_le_asym_bound hS hw hL hε
  have hμ1 := one_le_psiMu (Fintype.card_pos (α := ι)) (Fintype.card_pos (α := E)) d
    hL.one_le_ratio hw.one_le_upper
  have hM_nn := mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) (zero_le_one.trans hμ1)
  exact ⟨hbound.trans (mul_log_div_minPosCoeff_le hS hw hL hnorm hε hM_nn), hall⟩

/-- Worst-case general runtime bound specialized to `maxCoeffRatio d a`. -/
theorem maxPsiRuntime_le_asym_maxCoeffRatio_bound [Fintype E] (hS : NonemptyStrategies G)
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (hε : ε ∈ Set.Ioo 0 1) :
    (maxPsiRuntime G d a ε : ℝ) ≤
        (((Fintype.card ι : ℝ) *
            psiMu (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W) / ε) *
          Real.log (((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) / minPosCoeff d a) ∧
      ∀ S₀ ∈ Set.pi Set.univ G.strategies, psiRuntime G d a ε S₀ ≤ maxPsiRuntime G d a ε ∧
        IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
        IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) := by
  have := nonempty_resource_of_nonemptyStrategies hS
  exact maxPsiRuntime_le_asym_bound hS hw hL.with_maxCoeffRatio hε

/-- Normalized worst-case general runtime bound specialized to `maxCoeffRatio d a` under
`1 ≤ minPosCoeff d a`. -/
theorem maxPsiRuntime_le_asym_maxCoeffRatio_bound_of_one_le_minPosCoeff [Fintype E]
    (hS : NonemptyStrategies G) (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (hnorm : 1 ≤ minPosCoeff d a) (hε : ε ∈ Set.Ioo 0 1) :
    (maxPsiRuntime G d a ε : ℝ) ≤
        (((Fintype.card ι : ℝ) *
            psiMu (Fintype.card ι) (Fintype.card E) d (maxCoeffRatio d a) W) / ε) *
          Real.log ((Fintype.card ι : ℝ) * maxPsiPlayerCost G d a) ∧
      ∀ S₀ ∈ Set.pi Set.univ G.strategies, psiRuntime G d a ε S₀ ≤ maxPsiRuntime G d a ε ∧
        IsApproxCostNashEquilibriumOn G.strategies (psiPlayerCost G d a) (1 / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) ∧
        IsApproxCostNashEquilibriumOn G.strategies G.playerCost ((d.factorial : ℝ) / (1 - ε))
          (psiDynamicSeq G d a ε S₀ (psiRuntime G d a ε S₀)) := by
  have := nonempty_resource_of_nonemptyStrategies hS
  exact maxPsiRuntime_le_asym_bound_of_one_le_minPosCoeff hS hw hL.with_maxCoeffRatio hnorm hε

end GeneralConvergence

end Papers.arxiv_2208_11309

end
