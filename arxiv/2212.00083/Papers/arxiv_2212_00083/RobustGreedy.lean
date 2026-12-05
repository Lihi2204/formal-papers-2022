module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miranda Christ, Mihalis Yannakakis, "The
   Smoothed Complexity of Policy Iteration for Markov Decision Processes", arXiv:2212.00083,
   https://arxiv.org/abs/2212.00083. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00083.RobustMDP
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3c: Smoothed Subexponential Lower Bound for Greedy PI (`arXiv:2212.00083`)

Formalizes the headline smoothed lower bounds of Section 3.3 (`greedy.tex:755-790`):
* `robustEffParams`: policy-independent effective `FullParams n` induced by any perturbed `M'`
  within `σ ≤ 1 / (3000 * n^2)` of `robustMDP n hn`.
* `robustEffParams_isRobustRange`: every such `M'` induces effective parameters in `IsRobustRange`
  (hence `FullGoodParams` via `robustRange_good`).
* `robustEffParams_matches`: every trajectory policy on `M'` satisfies `MatchesFullEmbedded` with
  `fullMDP (robustEffParams n hn M') hP` at shift `0`.
* `theorem_robustconstruction` (`thm:robustconstruction`, `greedy.tex:758-760`): for `n ≥ 17` and
  any `M'` within `σ ≤ 1 / (3000 * n^2)` of `robustMDP n hn`, Greedy PI from `robustAllZeroPolicy`
  takes at least `2 ^ n` iterations.
* `theorem_robust_subexp` (`greedy.tex:783-785`) and `corollary_robust_subexp_avgReward`
  (`greedy.tex:787-790`): for `n ≥ 1500` and perturbation radius `σ = 1 / N`
  (`N = Fintype.card (RobustState n)`), Greedy PI takes at least
  `2 ^ n ≥ 2 ^ ((N / 25 : ℝ) ^ (1 / 3 : ℝ))` iterations under both total-reward and
  average-reward criteria.
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control

/-- Effective `FullParams n` induced by any perturbed MDP `M'` close to `robustMDP n hn`. -/
@[expose] noncomputable def robustEffParams (n : ℕ)
    (M' : AbsorbingMDP (RobustState n) (RobustAction n) ℝ) : FullParams n where
  r i :=
    (if h : 0 < i.val then M'.reward (.main (.bPlus ⟨i, h⟩)) () else M'.reward .b0Plus ()) /
      ∏ idx : Fin (7 * i.val + 6), M'.prob (.rNode i idx) () (robustRNext i idx)
  c i :=
    if h : 0 < i.val then
      (-M'.reward (.main (.bMinus ⟨i, h⟩)) ()) /
        ∏ idx : Fin (7 * i.val + 3), M'.prob (.cNode ⟨i, h⟩ idx) () (robustCNext ⟨i, h⟩ idx)
    else 0
  εMax := (2 : ℝ) ^ (-(100 * (n : ℤ)) + 2)
  εc i := (-M'.reward (.epsExit (.c i)) ()) *
    ∏ idx : Fin (100 * n), M'.prob (.epsNode (.c i) idx) () (robustEpsNext (.c i) idx)
  εd i := (-M'.reward (.epsExit (.d i)) ()) *
    ∏ idx : Fin (100 * n), M'.prob (.epsNode (.d i) idx) () (robustEpsNext (.d i) idx)
  εcTop := (-M'.reward (.epsExit .cTop) ()) *
    ∏ idx : Fin (100 * n), M'.prob (.epsNode .cTop idx) () (robustEpsNext .cTop idx)
  εdTop := (-M'.reward (.epsExit .dTop) ()) *
    ∏ idx : Fin (100 * n), M'.prob (.epsNode .dTop idx) () (robustEpsNext .dTop idx)
  δMax := 4 / (n : ℝ)
  δ i j :=
    if h : 0 < j.val then
      if hi : 0 < i.val then M'.reward (.deltaNode ⟨i, hi⟩ ⟨j, h⟩) ()
      else (2 * (j.val : ℝ)) / (4 * (n : ℝ) ^ 2)
    else 0
  p i j :=
    if h : 0 < j.val then
      if hi : 0 < i.val then
        ∏ idx : Fin (4 * j.val + 3),
          M'.prob (.pNode ⟨i, hi⟩ ⟨j, h⟩ idx) () (robustPNext ⟨i, hi⟩ ⟨j, h⟩ idx)
      else ((n : ℝ) ^ (4 * j.val + 3))⁻¹
    else 0
  α i :=
    if hi : 0 < i.val then
      ∏ idx : Fin (1000 * n + 2),
        M'.prob (.alphaNode ⟨i, hi⟩ idx) () (robustAlphaNext ⟨i, hi⟩ idx)
    else ((n : ℝ) ^ (1000 * n))⁻¹

/-- Helper: every `M'` within `σ ≤ 1 / (3000 * n^2)` of `robustMDP n hn` induces effective
parameters satisfying `IsRobustRange`. -/
theorem robustEffParams_isRobustRange {n : ℕ} (hn : 17 ≤ n)
    {M' : AbsorbingMDP (RobustState n) (RobustAction n) ℝ} {σ : ℝ}
    (hpert : WithinPerturbationRadius (robustMDP n hn) M' σ)
    (hσ : σ ≤ 1 / (3000 * (n : ℝ) ^ 2)) :
    IsRobustRange (robustEffParams n M') := by
  have hnr : (17 : ℝ) ≤ n := by exact_mod_cast hn
  have hσ_40 : σ ≤ 1 / (40 * (n : ℝ)) := by
    refine le_trans hσ (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    nlinarith
  have hσ_400 : σ ≤ 1 / (400 * (n : ℝ)) := by
    refine le_trans hσ (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    nlinarith
  have hσ_8 : σ ≤ 1 / (8 * (n : ℝ) ^ 2) :=
    le_trans hσ (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith))
  have hrew_pert : ∀ (s : RobustState n) (a : RobustAction n s),
      (robustMDP n hn).reward s a ≠ 0 → |M'.reward s a - (robustMDP n hn).reward s a| ≤ σ :=
    fun s a hne ↦ hpert.2.2.1 s a hne
  have hprob_pert : ∀ (s : RobustState n) (a : RobustAction n s) (s' : RobustState n),
      |M'.prob s a s' - (robustMDP n hn).prob s a s'| ≤ σ :=
    fun s a s' ↦ hpert.2.2.2.2.2 s a s'
  have hEps_bounds : ∀ e : RobustEpsId n,
      (2 : ℝ) ^ (-(100 * (n : ℤ))) ≤
        (-M'.reward (.epsExit e) ()) *
          ∏ idx : Fin (100 * n), M'.prob (.epsNode e idx) () (robustEpsNext e idx) ∧
      (-M'.reward (.epsExit e) ()) *
          ∏ idx : Fin (100 * n), M'.prob (.epsNode e idx) () (robustEpsNext e idx) ≤
        (2 : ℝ) ^ (-(100 * (n : ℤ)) + 2) := by
    intro e
    have hr_ne : (robustMDP n hn).reward (.epsExit e) () ≠ 0 := by
      rw [robustMDP_reward_epsExit]; have : (0 : ℝ) < 1 / (400 * (n : ℝ)) := by positivity
      linarith
    have hr_abs : |M'.reward (.epsExit e) () - (-(1 + 1 / (4 * ((100 * n : ℕ) : ℝ))))| ≤
        1 / (4 * ((100 * n : ℕ) : ℝ)) := by
      have h1 := le_trans (hrew_pert (.epsExit e) () hr_ne) hσ_400
      rw [robustMDP_reward_epsExit] at h1; push_cast
      simpa [show (4 : ℝ) * (100 * (n : ℝ)) = 400 * (n : ℝ) by ring] using h1
    have hq_abs : ∀ idx : Fin (100 * n),
        |M'.prob (.epsNode e idx) () (robustEpsNext e idx) -
          (1 / 2 + 1 / (4 * ((100 * n : ℕ) : ℝ)))| ≤ 1 / (4 * ((100 * n : ℕ) : ℝ)) := by
      intro idx
      have h1 := le_trans (hprob_pert (.epsNode e idx) () (robustEpsNext e idx)) hσ_400
      rw [robustMDP_prob_epsNode_next, robustQEps_eq] at h1; push_cast
      simpa [show (4 : ℝ) * (100 * (n : ℝ)) = 400 * (n : ℝ) by ring] using h1
    have hg := g3_smallCost_bounds (k := 100 * n) (k' := 100 * n) (by omega) le_rfl hr_abs hq_abs
    rw [neg_mul]; push_cast at hg; exact ⟨by linarith [hg.2], by linarith [hg.1]⟩
  refine ⟨fun i ↦ ?_, fun _ ↦ by simp [robustEffParams], fun i hi ↦ ?_, rfl,
    fun i ↦ hEps_bounds (.c i), fun i ↦ hEps_bounds (.d i), hEps_bounds .cTop, hEps_bounds .dTop,
    rfl, fun _ ↦ by simp [robustEffParams], fun i j hj ↦ ?_, fun i j hj ↦ ?_, fun i ↦ ?_⟩
  · -- `r(i)` via `g2_largeReward_bounds`
    have hq_abs : ∀ idx : Fin (7 * i.val + 6),
        |M'.prob (.rNode i idx) () (robustRNext i idx) -
          (1 / 2 + 1 / (4 * ((10 * n : ℕ) : ℝ)))| ≤ 1 / (4 * ((10 * n : ℕ) : ℝ)) := by
      intro idx
      have h1 := le_trans (hprob_pert (.rNode i idx) () (robustRNext i idx)) hσ_40
      rw [robustMDP_prob_rNode_next, robustQRC_eq] at h1
      push_cast; simpa [show (4 : ℝ) * (10 * (n : ℝ)) = 40 * n by ring] using h1
    by_cases hi0 : 0 < i.val
    · have hr_ne : (robustMDP n hn).reward (.main (.bPlus ⟨i, hi0⟩)) () ≠ 0 := by
        rw [robustMDP_reward_bPlus]
        have : (1 : ℝ) / (2 * (7 * (i.val : ℝ) + 6)) ≤ 1 / 12 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (by linarith [show (0 : ℝ) ≤ i.val by positivity])
        linarith
      have hr_abs : |M'.reward (.main (.bPlus ⟨i, hi0⟩)) () -
          (1 - 1 / (2 * ((7 * i.val + 6 : ℕ) : ℝ)))| ≤ 1 / (4 * ((10 * n : ℕ) : ℝ)) := by
        have h1 := le_trans (hrew_pert (.main (.bPlus ⟨i, hi0⟩)) () hr_ne) hσ_40
        rw [robustMDP_reward_bPlus] at h1; push_cast
        simpa [show (4 : ℝ) * (10 * (n : ℝ)) = 40 * n by ring] using h1
      have hg := g2_largeReward_bounds (k := 7 * i.val + 6) (k' := 10 * n) (by omega)
        (by have := i.isLt; omega) hr_abs hq_abs
      simpa [robustEffParams, hi0, show 7 * i.val + 6 - 2 = 7 * i.val + 4 by omega] using hg
    · have hi_zero : i.val = 0 := by omega
      have hr_ne : (robustMDP n hn).reward .b0Plus () ≠ 0 := by
        rw [robustMDP_reward_b0Plus]; norm_num
      have hr_abs : |M'.reward .b0Plus () -
          (1 - 1 / (2 * ((7 * i.val + 6 : ℕ) : ℝ)))| ≤ 1 / (4 * ((10 * n : ℕ) : ℝ)) := by
        have h1 := le_trans (hrew_pert .b0Plus () hr_ne) hσ_40
        rw [robustMDP_reward_b0Plus] at h1; simp only [hi_zero, Nat.mul_zero, zero_add]; push_cast
        rw [show (2 : ℝ) * 6 = 12 by norm_num, show (4 : ℝ) * (10 * (n : ℝ)) = 40 * n by ring]
        exact h1
      have hg := g2_largeReward_bounds (k := 7 * i.val + 6) (k' := 10 * n) (by omega)
        (by have := i.isLt; omega) hr_abs hq_abs
      simpa [robustEffParams, hi0, show 7 * i.val + 6 - 2 = 7 * i.val + 4 by omega] using hg
  · -- `c(i)` via `g2_largeCost_bounds`
    have hr_ne : (robustMDP n hn).reward (.main (.bMinus ⟨i, hi⟩)) () ≠ 0 := by
      rw [robustMDP_reward_bMinus]
      have : (1 : ℝ) / (2 * (7 * (i.val : ℝ) + 3)) ≤ 1 / 6 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by linarith [show (0 : ℝ) ≤ i.val by positivity])
      linarith
    have hr_abs : |M'.reward (.main (.bMinus ⟨i, hi⟩)) () -
        (-(1 - 1 / (2 * ((7 * i.val + 3 : ℕ) : ℝ))))| ≤ 1 / (4 * ((10 * n : ℕ) : ℝ)) := by
      have h1 := le_trans (hrew_pert (.main (.bMinus ⟨i, hi⟩)) () hr_ne) hσ_40
      rw [robustMDP_reward_bMinus] at h1; push_cast
      simpa [show (4 : ℝ) * (10 * (n : ℝ)) = 40 * n by ring] using h1
    have hq_abs : ∀ idx : Fin (7 * i.val + 3),
        |M'.prob (.cNode ⟨i, hi⟩ idx) () (robustCNext ⟨i, hi⟩ idx) -
          (1 / 2 + 1 / (4 * ((10 * n : ℕ) : ℝ)))| ≤ 1 / (4 * ((10 * n : ℕ) : ℝ)) := by
      intro idx
      have h1 := le_trans (hprob_pert (.cNode ⟨i, hi⟩ idx) () (robustCNext ⟨i, hi⟩ idx)) hσ_40
      rw [robustMDP_prob_cNode_next, robustQRC_eq] at h1
      push_cast; simpa [show (4 : ℝ) * (10 * (n : ℝ)) = 40 * n by ring] using h1
    have hg := g2_largeCost_bounds (k := 7 * i.val + 3) (k' := 10 * n) (by omega)
      (by have := i.isLt; omega) hr_abs hq_abs
    rw [show 7 * i.val + 3 - 2 = 7 * i.val + 1 by omega] at hg
    dsimp only [robustEffParams]; simp only [hi, ↓reduceDIte]
    rw [neg_div]
    exact ⟨by linarith [hg.2], by linarith [hg.1]⟩
  · -- `δ_j`
    dsimp only [robustEffParams]; simp only [hj, ↓reduceDIte]
    split_ifs with hi
    · have hr_ne : (robustMDP n hn).reward (.deltaNode ⟨i, hi⟩ ⟨j, hj⟩) () ≠ 0 := by
        rw [robustMDP_reward_deltaNode]; positivity
      have h1 := le_trans (hrew_pert (.deltaNode ⟨i, hi⟩ ⟨j, hj⟩) () hr_ne) hσ_8
      rw [robustMDP_reward_deltaNode] at h1
      have hlo := (abs_le.mp h1).1; have hhi := (abs_le.mp h1).2
      constructor
      · linarith
      · have hsum : (2 * (j.val : ℝ)) / (4 * (n : ℝ) ^ 2) + 1 / (8 * (n : ℝ) ^ 2) +
            1 / (8 * (n : ℝ) ^ 2) = (2 * (j.val : ℝ) + 1) / (4 * (n : ℝ) ^ 2) := by ring
        linarith
    · refine ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
  · -- `p_j` via `g2_smallProb_bounds`
    dsimp only [robustEffParams]; simp only [hj, ↓reduceDIte]
    split_ifs with hi
    · have hq_abs : ∀ idx : Fin (4 * j.val + 3),
          |M'.prob (.pNode ⟨i, hi⟩ ⟨j, hj⟩ idx) () (robustPNext ⟨i, hi⟩ ⟨j, hj⟩ idx) -
            (1 / (n : ℝ) + 1 / (1000 * (n : ℝ) ^ 2))| ≤ 1 / (3000 * (n : ℝ) ^ 2) := by
        intro idx
        have h1 := le_trans (hprob_pert (.pNode ⟨i, hi⟩ ⟨j, hj⟩ idx) ()
          (robustPNext ⟨i, hi⟩ ⟨j, hj⟩ idx)) hσ
        rw [robustMDP_prob_pNode_next, robustQProb_eq] at h1
        exact h1
      have hj_ub : 4 * j.val + 3 ≤ 1000 * n + 2 := by
        have := j.isLt; have := fullGadgetCount_eq i.val; have := i.isLt; omega
      have hg := g2_smallProb_bounds (n := n) (k := 4 * j.val + 3) (by omega) (by omega)
        hj_ub hq_abs
      simpa [show 4 * j.val + 3 - 2 = 4 * j.val + 1 by omega] using hg
    · refine ⟨le_rfl, ?_⟩
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      exact pow_le_pow_right₀ (by linarith) (by omega)
  · -- `α` via `g2_smallProb_bounds`
    dsimp only [robustEffParams]
    split_ifs with hi
    · have hq_abs : ∀ idx : Fin (1000 * n + 2),
          |M'.prob (.alphaNode ⟨i, hi⟩ idx) () (robustAlphaNext ⟨i, hi⟩ idx) -
            (1 / (n : ℝ) + 1 / (1000 * (n : ℝ) ^ 2))| ≤ 1 / (3000 * (n : ℝ) ^ 2) := by
        intro idx
        have h1 := le_trans (hprob_pert (.alphaNode ⟨i, hi⟩ idx) ()
          (robustAlphaNext ⟨i, hi⟩ idx)) hσ
        rw [robustMDP_prob_alphaNode_next, robustQProb_eq] at h1
        exact h1
      have hg := g2_smallProb_bounds (n := n) (k := 1000 * n + 2) (by omega) (by omega)
        le_rfl hq_abs
      simpa [show 1000 * n + 2 - 2 = 1000 * n by omega] using hg
    · refine ⟨?_, le_rfl⟩
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      exact pow_le_pow_right₀ (by linarith) (by omega)

/-- Helper: appeal identity for `robustEffParams_matches`, factored out to avoid heartbeat
pressure in the main matching theorem. -/
private theorem robustEffParams_appeal_eq {n : ℕ} (hn : 17 ≤ n)
    {M' : AbsorbingMDP (RobustState n) (RobustAction n) ℝ} {σ : ℝ}
    (hpert : WithinPerturbationRadius (robustMDP n hn) M' σ)
    (π' : AbsorbingMDP.Policy (RobustState n) (RobustAction n))
    (hπ' : M'.IsProper π')
    (hP : FullGoodParams (robustEffParams n M'))
    (hdet_zero_val : ∀ (s t : RobustState n) (a : RobustAction n s),
      (robustMDP n hn).reward s a = 0 → (robustMDP n hn).prob s a t = 1 →
      M'.reward s a + ∑ s', M'.prob s a s' * M'.val π' s' = M'.val π' t)
    (hr_eq : ∀ i : Fin n,
      M'.val π' (robustRStart i) =
        M'.val π' (.main (.d i.succ)) + (robustEffParams n M').r i)
    (hc_eq : ∀ i : { i : Fin n // 0 < i.val },
      M'.val π' (.main (.bMinus i)) =
        M'.val π' (.main (.b i.1)) - (robustEffParams n M').c i.1)
    (heps_eq : ∀ e : RobustEpsId n,
      M'.val π' (.epsNode e ⟨0, by omega⟩) =
        M'.val π' (.main (robustEpsTarget e)) +
          M'.reward (.epsExit e) () *
            ∏ idx : Fin (100 * n), M'.prob (.epsNode e idx) () (robustEpsNext e idx))
    (hp_eq : ∀ (i : { i : Fin n // 0 < i.val })
        (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }),
      M'.val π' (.pNode i j ⟨0, by omega⟩) =
        (robustEffParams n M').p i.1 j.1 *
          (M'.val π' (.main (.b ⟨0, by omega⟩)) + (robustEffParams n M').δ i.1 j.1) +
        (1 - (robustEffParams n M').p i.1 j.1) * M'.val π' (.main (.b i.1)))
    (halpha_eq : ∀ i : { i : Fin n // 0 < i.val },
      M'.val π' (.alphaNode i ⟨0, by omega⟩) =
        (robustEffParams n M').α i.1 * M'.val π' (.main (.bPlus i)) +
        (1 - (robustEffParams n M').α i.1) * M'.val π' (.main (.b i.1)))
    (s : FullState n) (a : FullAction n s) :
    M'.appeal π' (.main s) a =
      (fullMDP (robustEffParams n M') hP).reward s a +
        ∑ s', (fullMDP (robustEffParams n M') hP).prob s a s' * M'.val π' (.main s') := by
  let P := robustEffParams n M'
  have hfb := fullMDP_bellman_step hP (fun s' ↦ M'.val π' (.main s'))
  rw [AbsorbingMDP.appeal_eq]
  cases s with
  | sink =>
    have h1 : a = () := rfl; rw [h1, hfb.1]
    have hsin : RobustState.main .sink ∈ M'.sinks := by rw [hpert.1]; simp
    simp [M'.reward_sink _ hsin, M'.prob_sink _ hsin]
  | bMinus i =>
    have h1 : a = () := rfl; rw [h1, hfb.2.2.2.2.1 i]
    have hbell := hπ'.val_eq_bellman (.main (.bMinus i))
    have hpi : π' (.main (.bMinus i)) = () := rfl
    rw [hpi] at hbell; rw [← hbell, hc_eq i]; ring
  | bPlus i =>
    have h1 : a = () := rfl; rw [h1, hfb.2.2.2.2.2.1 i]
    have hbell := hπ'.val_eq_bellman (.main (.bPlus i))
    have hpi : π' (.main (.bPlus i)) = () := rfl
    have hr := hr_eq i.1
    rw [robustRStart_of_pos i.2] at hr
    rw [hpi] at hbell; rw [← hbell, hr]; ring
  | w i =>
    by_cases hi : i.val < n
    · rcases (show ∃ ii : Fin n, i = ii.castSucc from ⟨⟨i.val, hi⟩, Fin.ext rfl⟩) with ⟨ii, rfl⟩
      obtain ⟨x, rfl⟩ := exists_eq_mkFullWAct ii a
      cases x with
      | none =>
        rw [hdet_zero_val _ (.main .sink) _ (robustMDP_reward_main_w ..)
          (robustMDP_prob_w_none ..), hfb.2.2.1 ii]
      | some ℓ =>
        rw [hdet_zero_val _ (.main (fullBitEntry ℓ.1)) _ (robustMDP_reward_main_w ..)
          (robustMDP_prob_w_some ..), hfb.2.1 ii ℓ]
    · rw [hdet_zero_val _ (.main .sink) _ (robustMDP_reward_main_w ..)
        (robustMDP_prob_w_last hn hi a), hfb.2.2.2.1 hi a]
  | c i =>
    by_cases hi : i.val < n
    · rcases (show ∃ ii : Fin n, i = ii.castSucc from ⟨⟨i.val, hi⟩, Fin.ext rfl⟩) with ⟨ii, rfl⟩
      obtain ⟨x, rfl⟩ := exists_eq_mkFullCAct ii a
      cases x with
      | false =>
        rw [hdet_zero_val _ (.main (.w ii.succ)) _ (robustMDP_reward_main_c ..)
          (robustMDP_prob_c_false ..), hfb.2.2.2.2.2.2.2.2.2.2.2.1 ii]
      | true =>
        rw [hdet_zero_val _ (.epsNode (.c ii) ⟨0, by omega⟩) _ (robustMDP_reward_main_c ..)
          (robustMDP_prob_c_true ..), heps_eq (.c ii),
          hfb.2.2.2.2.2.2.2.2.2.2.2.2.1 ii, robustEpsTarget_c]
        dsimp only [P, robustEffParams]; ring
    · rw [hdet_zero_val _ (.epsNode .cTop ⟨0, by omega⟩) _ (robustMDP_reward_main_c ..)
        (robustMDP_prob_c_last hn hi a), heps_eq .cTop,
        hfb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hi a, robustEpsTarget_cTop]
      dsimp only [P, robustEffParams]; ring
  | d i =>
    by_cases hi : i.val < n
    · rcases (show ∃ ii : Fin n, i = ii.castSucc from ⟨⟨i.val, hi⟩, Fin.ext rfl⟩) with ⟨ii, rfl⟩
      obtain ⟨x, rfl⟩ := exists_eq_mkFullDAct ii a
      cases x with
      | false =>
        rw [hdet_zero_val _ (.main (.w ii.succ)) _ (robustMDP_reward_main_d ..)
          (robustMDP_prob_d_false ..), hfb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ii]
      | true =>
        rw [hdet_zero_val _ (.epsNode (.d ii) ⟨0, by omega⟩) _ (robustMDP_reward_main_d ..)
          (robustMDP_prob_d_true ..), heps_eq (.d ii),
          hfb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ii, robustEpsTarget_d]
        dsimp only [P, robustEffParams]; ring
    · rw [hdet_zero_val _ (.epsNode .dTop ⟨0, by omega⟩) _ (robustMDP_reward_main_d ..)
        (robustMDP_prob_d_last hn hi a), heps_eq .dTop,
        hfb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hi a, robustEpsTarget_dTop]
      have hlast : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; have := i.isLt; omega)
      dsimp only [P, robustEffParams]; rw [← hlast]; ring
  | b i =>
    by_cases hi : 0 < i.val
    · obtain ⟨x, rfl⟩ := exists_eq_mkFullBAct i hi a
      cases x with
      | none =>
        rw [hdet_zero_val _ (.alphaNode ⟨i, hi⟩ ⟨0, by omega⟩) _ (robustMDP_reward_main_b ..)
          (robustMDP_prob_b_none ..), halpha_eq ⟨i, hi⟩, hfb.2.2.2.2.2.2.1 i hi]
      | some j =>
        by_cases hj0 : j.val = 0
        · have hjz : j = 0 := Fin.ext hj0; subst hjz
          rw [hdet_zero_val _ (.main (.w 0)) _ (robustMDP_reward_main_b ..)
            (robustMDP_prob_b_zero ..), hfb.2.2.2.2.2.2.2.1 i hi]
        · rw [hdet_zero_val _ (.pNode ⟨i, hi⟩ ⟨j, Nat.pos_of_ne_zero hj0⟩ ⟨0, by omega⟩) _
            (robustMDP_reward_main_b ..) (robustMDP_prob_b_pos hn i hi hj0),
            hp_eq ⟨i, hi⟩ ⟨j, Nat.pos_of_ne_zero hj0⟩,
            hfb.2.2.2.2.2.2.2.2.1 i hi j (Nat.pos_of_ne_zero hj0)]
          ring
    · have hn0 : 0 < n := by omega
      have hi_eq : i = ⟨0, hn0⟩ := Fin.ext (by simp; omega); subst hi_eq
      obtain ⟨x, hx⟩ := exists_eq_mkFullB0Act hn0 a
      rw [hx]
      cases x with
      | false =>
        rw [hdet_zero_val _ (.main (.w ⟨1, by omega⟩)) _ (robustMDP_reward_main_b ..)
          (robustMDP_prob_b0_false hn), hfb.2.2.2.2.2.2.2.2.2.1 hn0]
      | true =>
        rw [hdet_zero_val _ .b0Plus _ (robustMDP_reward_main_b ..) (robustMDP_prob_b0_true hn)]
        have hr0 := hr_eq ⟨0, hn0⟩
        rw [robustRStart_of_zero (lt_irrefl _)] at hr0
        have hs1 : (⟨0, hn0⟩ : Fin n).succ = ⟨1, by omega⟩ := Fin.ext rfl
        rw [hr0, hs1, hfb.2.2.2.2.2.2.2.2.2.2.1 hn0]; ring

/-- Helper: every trajectory policy on a perturbed MDP `M'` within `σ ≤ 1 / (3000 * n^2)` of
`robustMDP n hn` matches `fullMDP (robustEffParams n hn M') hP` at shift `0`. -/
theorem robustEffParams_matches {n : ℕ} (hn : 17 ≤ n)
    {M' : AbsorbingMDP (RobustState n) (RobustAction n) ℝ} {σ : ℝ}
    (hpert : WithinPerturbationRadius (robustMDP n hn) M' σ)
    (hσ : σ ≤ 1 / (3000 * (n : ℝ) ^ 2))
    (π' : AbsorbingMDP.Policy (RobustState n) (RobustAction n))
    (hT : IsFullTrajectoryPolicy (projFullPolicy RobustState.main (fun _ ↦ Equiv.refl _) π')) :
    ∃ (P : FullParams n) (hP : FullGoodParams P),
      MatchesFullEmbedded M' RobustState.main (fun _ ↦ Equiv.refl _) π' P hP 0 := by
  let πF := projFullPolicy RobustState.main (fun _ ↦ Equiv.refl _) π'
  let P := robustEffParams n M'
  have hR : IsRobustRange P := robustEffParams_isRobustRange hn hpert hσ
  have hP : FullGoodParams P := robustRange_good hn hR
  -- Extract DAG bit vector `B'` from `IsFullTrajectoryPolicy`
  have hdag : ∃ B' : Fin n → Bool,
      (∀ i : Fin n, ∀ ℓ, fullWAct πF i = some ℓ → B' ℓ.1 = true) ∧
      (∀ i : Fin n, fullCAct πF i = true → B' i = true) ∧
      (∀ h0 : 0 < n, B' ⟨0, h0⟩ = true → fullB0Act h0 πF = true) ∧
      (∀ (i : Fin n) (hi : 0 < i.val), B' i = true → fullBAct πF i hi = none) := by
    rcases hT with ⟨B, hW⟩ | ⟨B, i, hP2⟩ | ⟨B, i, hP3⟩
    · exact ⟨B, fun k ℓ h ↦ by have := hW.2.1 k; rw [h] at this; exact this.1,
        fun k h ↦ by rw [← h, (hW.1 k).1], fun h0 hB0 ↦ by rw [hW.2.2.1 h0, hB0],
        fun k hk hBk ↦ by have := hW.2.2.2 k hk; simpa [hBk] using this⟩
    · exact ⟨fullAddBit B i, fun k ℓ h ↦ by
          have := hP2.2.2.2.1 k; rw [h] at this; dsimp only at this
          by_cases hℓi : ℓ.1 = i
          · rw [hℓi, fullAddBit_self]
          · rw [fullAddBit_of_ne _ hℓi, this.1],
        fun k h ↦ by
          rw [(hP2.2.2.1 k).1] at h
          by_cases hki : k = i
          · rw [hki, fullAddBit_self]
          · rw [fullAddBit_of_ne _ hki, h],
        fun h0 _ ↦ hP2.2.2.2.2.1 h0,
        fun k hk hBk ↦ by have := hP2.2.2.2.2.2 k hk; simpa [hBk] using this⟩
    · refine ⟨fullAddBit B i, fun k ℓ h ↦ ?_, fun k h ↦ by rw [← h, (hP3.2.2.1 k).1],
        fun h0 _ ↦ hP3.2.2.2.2.1 h0,
        fun k hk hBk ↦ by have := hP3.2.2.2.2.2 k hk; simpa [hBk] using this⟩
      have hs := hP3.2.2.2.1 k
      by_cases hki : k.val ≤ i.val
      · simp only [hki, ↓reduceDIte] at hs; rw [h] at hs
        have hℓi : ℓ.1 = i := congr_arg Subtype.val (Option.some.inj hs)
        rw [hℓi, fullAddBit_self]
      · simp only [hki, ↓reduceDIte] at hs; rw [h] at hs; dsimp only at hs
        by_cases hℓi : ℓ.1 = i
        · rw [hℓi, fullAddBit_self]
        · rw [fullAddBit_of_ne _ hℓi, hs.1]
  obtain ⟨B', hw, hc, hb0, hb⟩ := hdag
  have hnr : (17 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ' : M'.IsProper π' := robustMDP_pert_isProper_of_dag hn hpert hσ π' B' hw hc hb0 hb
  have hπF : (fullMDP P hP).IsProper πF := fullMDP_isProper_of_dag hP πF B' hw hc hb0 hb
  -- Generic deterministic-step and 2-way-step value lemmas for `M'`:
  have hdet_val : ∀ (s t : RobustState n) (a : RobustAction n s),
      (robustMDP n hn).prob s a t = 1 →
      M'.reward s a + ∑ s', M'.prob s a s' * M'.val π' s' = M'.reward s a + M'.val π' t := by
    intro s t a h1
    have hprob : ∀ s', M'.prob s a s' = if s' = t then 1 else 0 := fun s' ↦ by
      by_cases hst : s' = t
      · rw [hst, hpert.2.2.2.2.1 s a t h1]; simp
      · simp only [hst, ↓reduceIte]
        refine hpert.2.2.2.1 s a s' ?_
        have hs_ns : s ∉ (robustMDP n hn).sinks := by
          intro hsin; have := (robustMDP n hn).prob_sink s hsin a t; linarith
        have hsum := (robustMDP n hn).prob_sum s hs_ns a
        have hle : (robustMDP n hn).prob s a s' + (robustMDP n hn).prob s a t ≤ 1 := by
          rw [← hsum]
          have hpair : ({s', t} : Finset (RobustState n)) ⊆ Finset.univ := Finset.subset_univ _
          have := Finset.sum_le_sum_of_subset_of_nonneg hpair
            (fun u _ _ ↦ (robustMDP n hn).prob_nonneg s a u)
          rwa [Finset.sum_pair hst] at this
        have hnn := (robustMDP n hn).prob_nonneg s a s'
        linarith
    simp [hprob]
  have hdet_zero_val : ∀ (s t : RobustState n) (a : RobustAction n s),
      (robustMDP n hn).reward s a = 0 → (robustMDP n hn).prob s a t = 1 →
      M'.reward s a + ∑ s', M'.prob s a s' * M'.val π' s' = M'.val π' t := by
    intro s t a hr h1
    rw [hdet_val s t a h1, hpert.2.1 s a hr, zero_add]
  have htwoway_val : ∀ (s t b : RobustState n) (a : RobustAction n s) (q : ℝ),
      (∀ a' : RobustAction n s, a' = a) →
      t ≠ b → s ∉ (robustMDP n hn).sinks → (robustMDP n hn).reward s a = 0 →
      (∀ s', (robustMDP n hn).prob s a s' = (if s' = t then q else 0) + (if s' =
        b then 1 - q else 0)) →
      M'.val π' s = M'.prob s a t * M'.val π' t + (1 - M'.prob s a t) * M'.val π' b := by
    intro s t b a q huniq htb hns hr hp
    have hpi : π' s = a := huniq (π' s)
    have hzero : ∀ s', s' ≠ t → s' ≠ b → M'.prob s a s' = 0 := fun s' h1 h2 ↦
      hpert.2.2.2.1 s a s' (by simp [hp s', h1, h2])
    have hns' : s ∉ M'.sinks := by rwa [hpert.1]
    have hsum : M'.prob s a t + M'.prob s a b = 1 := by
      have := M'.prob_sum s hns' a
      rw [← this, ← Finset.sum_pair (f := fun s' ↦ M'.prob s a s') htb]
      refine Finset.sum_subset (Finset.subset_univ _) fun s' _ hs' ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
      exact hzero s' hs'.1 hs'.2
    have hbell := hπ'.val_eq_bellman s
    rw [hpi, hpert.2.1 s a hr, zero_add] at hbell
    have hsum_v : ∑ s', M'.prob s a s' * M'.val π' s' =
        M'.prob s a t * M'.val π' t + M'.prob s a b * M'.val π' b := by
      rw [← Finset.sum_pair (f := fun s' ↦ M'.prob s a s' * M'.val π' s') htb]
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun s' _ hs' ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
      rw [hzero s' hs'.1 hs'.2, zero_mul]
    rw [hbell, hsum_v, show M'.prob s a b = 1 - M'.prob s a t by linarith]
  -- Gadget reduction identities on `M'`:
  have hr_eq : ∀ i : Fin n,
      M'.val π' (robustRStart i) = M'.val π' (.main (.d i.succ)) + P.r i := by
    intro i
    let q : Fin (7 * i.val + 6) → ℝ := fun idx ↦ M'.prob (.rNode i idx) () (robustRNext i idx)
    let v : Fin (7 * i.val + 6 + 1) → ℝ := fun idx ↦
      if h : idx.val < 7 * i.val + 6 then M'.val π' (.rNode i ⟨idx.val, h⟩)
      else M'.val π' (.main (.d i.succ))
    have hstep : ∀ idx : Fin (7 * i.val + 6),
        v idx.castSucc = q idx * v idx.succ + (1 - q idx) * M'.val π' (robustRStart i) := by
      intro idx
      simp only [v, Fin.val_castSucc, Fin.val_succ, idx.isLt, ↓reduceDIte]
      have h2 := htwoway_val (.rNode i idx) (robustRNext i idx) (robustRStart i) () (robustQRC n)
        (fun _ ↦ rfl) (robustRNext_ne_start i idx) (by simp) (robustMDP_reward_rNode ..)
        (robustMDP_prob_rNode hn i idx)
      dsimp only [q]; rw [h2, robustRNext_val]; split_ifs <;> rfl
    have hend : v (Fin.last (7 * i.val + 6)) = M'.val π' (.main (.d i.succ)) := by simp [v]
    have hq_ne : ∏ idx, q idx ≠ 0 := (Finset.prod_pos fun idx _ ↦ by
      have habs := hpert.2.2.2.2.2 (.rNode i idx) () (robustRNext i idx)
      rw [robustMDP_prob_rNode_next, robustQRC_eq] at habs
      have hlo := (abs_le.mp habs).1
      have h1 : (1 : ℝ) / (3000 * (n : ℝ) ^ 2) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith [show (0 : ℝ) < 1 / (40 * (n : ℝ)) by positivity]).ne'
    by_cases hi0 : 0 < i.val
    · have hstart : robustRStart i = .main (.bPlus ⟨i, hi0⟩) := robustRStart_of_pos hi0
      have hx : M'.val π' (robustRStart i) = M'.reward (.main (.bPlus ⟨i, hi0⟩)) () + v 0 := by
        rw [hstart]
        have hbell := hπ'.val_eq_bellman (.main (.bPlus ⟨i, hi0⟩))
        have hpi : π' (.main (.bPlus ⟨i, hi0⟩)) = () := rfl
        rw [hpi, hdet_val (.main (.bPlus ⟨i, hi0⟩)) (.rNode i ⟨0, by omega⟩) ()
          (robustMDP_prob_bPlus hn ⟨i, hi0⟩)] at hbell
        simpa [v] using hbell
      have hg := g2_val_eq q v _ _ _ hx hstep hend hq_ne
      simpa [P, robustEffParams, hi0] using hg
    · have hstart : robustRStart i = .b0Plus := robustRStart_of_zero hi0
      have hx : M'.val π' (robustRStart i) = M'.reward .b0Plus () + v 0 := by
        rw [hstart]
        have hbell := hπ'.val_eq_bellman .b0Plus
        have hpi : π' .b0Plus = () := rfl
        have hn0 : 0 < n := by omega
        have hi0' : i = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
        have hdet : (robustMDP n hn).prob .b0Plus () (.rNode i ⟨0, by omega⟩) = 1 := by
          have hnode : RobustState.rNode i ⟨0, by omega⟩ =
              RobustState.rNode ⟨0, hn0⟩ ⟨0, by omega⟩ := by cases hi0'; rfl
          rw [hnode]; exact robustMDP_prob_b0Plus hn
        rw [hpi, hdet_val .b0Plus (.rNode i ⟨0, by omega⟩) () hdet] at hbell
        simpa [v] using hbell
      have hg := g2_val_eq q v _ _ _ hx hstep hend hq_ne
      simpa [P, robustEffParams, hi0] using hg
  have hc_eq : ∀ i : { i : Fin n // 0 < i.val },
      M'.val π' (.main (.bMinus i)) = M'.val π' (.main (.b i.1)) - P.c i.1 := by
    intro i
    let q : Fin (7 * i.1.val + 3) → ℝ := fun idx ↦ M'.prob (.cNode i idx) () (robustCNext i idx)
    let v : Fin (7 * i.1.val + 3 + 1) → ℝ := fun idx ↦
      if h : idx.val < 7 * i.1.val + 3 then M'.val π' (.cNode i ⟨idx.val, h⟩)
      else M'.val π' (.main (.b i.1))
    have hstep : ∀ idx : Fin (7 * i.1.val + 3),
        v idx.castSucc = q idx * v idx.succ + (1 - q idx) * M'.val π' (.main (.bMinus i)) := by
      intro idx
      simp only [v, Fin.val_castSucc, Fin.val_succ, idx.isLt, ↓reduceDIte]
      have h2 := htwoway_val (.cNode i idx) (robustCNext i idx) (.main (.bMinus i)) () (robustQRC n)
        (fun _ ↦ rfl) (robustCNext_ne i idx) (by simp) (robustMDP_reward_cNode ..)
        (robustMDP_prob_cNode hn i idx)
      dsimp only [q]; rw [h2, robustCNext_val]; split_ifs <;> rfl
    have hend : v (Fin.last (7 * i.1.val + 3)) = M'.val π' (.main (.b i.1)) := by simp [v]
    have hx : M'.val π' (.main (.bMinus i)) = M'.reward (.main (.bMinus i)) () + v 0 := by
      have hbell := hπ'.val_eq_bellman (.main (.bMinus i))
      have hpi : π' (.main (.bMinus i)) = () := rfl
      rw [hpi, hdet_val (.main (.bMinus i)) (.cNode i ⟨0, by omega⟩) ()
        (robustMDP_prob_bMinus hn i)] at hbell
      simpa [v] using hbell
    have hq_ne : ∏ idx, q idx ≠ 0 := (Finset.prod_pos fun idx _ ↦ by
      have habs := hpert.2.2.2.2.2 (.cNode i idx) () (robustCNext i idx)
      rw [robustMDP_prob_cNode_next, robustQRC_eq] at habs
      have hlo := (abs_le.mp habs).1
      have h1 : (1 : ℝ) / (3000 * (n : ℝ) ^ 2) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith [show (0 : ℝ) < 1 / (40 * (n : ℝ)) by positivity]).ne'
    have hg := g2_val_eq q v _ _ _ hx hstep hend hq_ne
    dsimp only [P, robustEffParams]; simp only [i.2, ↓reduceDIte]
    rw [neg_div]; linarith
  have heps_eq : ∀ e : RobustEpsId n,
      M'.val π' (.epsNode e ⟨0, by omega⟩) =
        M'.val π' (.main (robustEpsTarget e)) +
          M'.reward (.epsExit e) () *
            ∏ idx : Fin (100 * n), M'.prob (.epsNode e idx) () (robustEpsNext e idx) := by
    intro e
    let q : Fin (100 * n) → ℝ := fun idx ↦ M'.prob (.epsNode e idx) () (robustEpsNext e idx)
    let v : Fin (100 * n + 1) → ℝ := fun idx ↦
      if h : idx.val < 100 * n then M'.val π' (.epsNode e ⟨idx.val, h⟩)
      else M'.val π' (.epsExit e)
    have hstep : ∀ idx : Fin (100 * n),
        v idx.castSucc =
          q idx * v idx.succ + (1 - q idx) * M'.val π' (.main (robustEpsTarget e)) := by
      intro idx
      simp only [v, Fin.val_castSucc, Fin.val_succ, idx.isLt, ↓reduceDIte]
      have h2 := htwoway_val (.epsNode e idx) (robustEpsNext e idx) (.main (robustEpsTarget e)) ()
        (robustQEps n) (fun _ ↦ rfl) (robustEpsNext_ne e idx) (by simp)
        (robustMDP_reward_epsNode ..) (robustMDP_prob_epsNode hn e idx)
      dsimp only [q]; rw [h2, robustEpsNext_val]; split_ifs <;> rfl
    have hend : v (Fin.last (100 * n)) =
        M'.val π' (.main (robustEpsTarget e)) + M'.reward (.epsExit e) () := by
      simp only [v, Fin.val_last, lt_irrefl, ↓reduceDIte]
      have hbell := hπ'.val_eq_bellman (.epsExit e)
      have hpi : π' (.epsExit e) = () := rfl
      rw [hpi, hdet_val (.epsExit e) (.main (robustEpsTarget e)) ()
        (robustMDP_prob_epsExit hn e)] at hbell
      linarith
    have hg := g3_val_eq q v _ _ hstep hend
    have hv0 : v 0 = M'.val π' (.epsNode e ⟨0, by omega⟩) := by simp [v, show 0 < 100 * n by omega]
    rw [← hv0, hg]
  have hp_eq : ∀ (i : { i : Fin n // 0 < i.val })
      (j : { j : Fin (fullGadgetCount i.1.val + 1) // 0 < j.val }),
      M'.val π' (.pNode i j ⟨0, by omega⟩) =
        P.p i.1 j.1 * (M'.val π' (.main (.b ⟨0, by omega⟩)) + P.δ i.1 j.1) +
        (1 - P.p i.1 j.1) * M'.val π' (.main (.b i.1)) := by
    intro i j
    let q : Fin (4 * j.1.val + 3) → ℝ := fun idx ↦ M'.prob (.pNode i j idx) () (robustPNext i j idx)
    let v : Fin (4 * j.1.val + 3 + 1) → ℝ := fun idx ↦
      if h : idx.val < 4 * j.1.val + 3 then M'.val π' (.pNode i j ⟨idx.val, h⟩)
      else M'.val π' (.deltaNode i j)
    have hstep : ∀ idx : Fin (4 * j.1.val + 3),
        v idx.castSucc = q idx * v idx.succ + (1 - q idx) * M'.val π' (.main (.b i.1)) := by
      intro idx
      simp only [v, Fin.val_castSucc, Fin.val_succ, idx.isLt, ↓reduceDIte]
      have h2 := htwoway_val (.pNode i j idx) (robustPNext i j idx) (.main (.b i.1)) ()
        (robustQProb n) (fun _ ↦ rfl) (robustPNext_ne i j idx) (by simp)
        (robustMDP_reward_pNode ..) (robustMDP_prob_pNode hn i j idx)
      dsimp only [q]; rw [h2, robustPNext_val]; split_ifs <;> rfl
    have hend : v (Fin.last (4 * j.1.val + 3)) =
      M'.val π' (.main (.b ⟨0, by omega⟩)) + P.δ i.1 j.1 := by
      simp only [v, Fin.val_last, lt_irrefl, ↓reduceDIte]
      have hbell := hπ'.val_eq_bellman (.deltaNode i j)
      have hpi : π' (.deltaNode i j) = () := rfl
      rw [hpi, hdet_val (.deltaNode i j) (.main (.b ⟨0, by omega⟩)) ()
        (robustMDP_prob_deltaNode hn i j)] at hbell
      dsimp only [P, robustEffParams]; simp only [i.2, j.2, ↓reduceDIte]; linarith
    have hg := chain_loop_eq q v _ _ hstep hend
    have hv0 : v 0 = M'.val π' (.pNode i j ⟨0, by omega⟩) := by simp [v]
    rw [← hv0, hg]; dsimp only [P, robustEffParams, q]; simp only [i.2, j.2, ↓reduceDIte]
  have halpha_eq : ∀ i : { i : Fin n // 0 < i.val },
      M'.val π' (.alphaNode i ⟨0, by omega⟩) =
        P.α i.1 * M'.val π' (.main (.bPlus i)) +
        (1 - P.α i.1) * M'.val π' (.main (.b i.1)) := by
    intro i
    let q : Fin (1000 * n + 2) → ℝ := fun idx ↦
      M'.prob (.alphaNode i idx) () (robustAlphaNext i idx)
    let v : Fin (1000 * n + 2 + 1) → ℝ := fun idx ↦
      if h : idx.val < 1000 * n + 2 then M'.val π' (.alphaNode i ⟨idx.val, h⟩)
      else M'.val π' (.main (.bPlus i))
    have hstep : ∀ idx : Fin (1000 * n + 2),
        v idx.castSucc = q idx * v idx.succ + (1 - q idx) * M'.val π' (.main (.b i.1)) := by
      intro idx
      simp only [v, Fin.val_castSucc, Fin.val_succ, idx.isLt, ↓reduceDIte]
      have h2 := htwoway_val (.alphaNode i idx) (robustAlphaNext i idx) (.main (.b i.1)) ()
        (robustQProb n) (fun _ ↦ rfl) (robustAlphaNext_ne i idx) (by simp)
        (robustMDP_reward_alphaNode ..) (robustMDP_prob_alphaNode hn i idx)
      dsimp only [q]; rw [h2, robustAlphaNext_val]; split_ifs <;> rfl
    have hend : v (Fin.last (1000 * n + 2)) = M'.val π' (.main (.bPlus i)) := by simp [v]
    have hg := chain_loop_eq q v _ _ hstep hend
    have hv0 : v 0 = M'.val π' (.alphaNode i ⟨0, by omega⟩) := by simp [v]
    rw [← hv0, hg]; dsimp only [P, robustEffParams, q]; simp only [i.2, ↓reduceDIte]
  have happ_eq : ∀ (s : FullState n) (a : FullAction n s),
      M'.appeal π' (.main s) a =
        (fullMDP P hP).reward s a + ∑ s', (fullMDP P hP).prob s a s' * M'.val π' (.main s') :=
    robustEffParams_appeal_eq hn hpert π' hπ' hP hdet_zero_val hr_eq hc_eq heps_eq hp_eq halpha_eq
  -- Main-state values match `fullMDP P hP` by Bellman uniqueness:
  have hval_eq : ∀ s : FullState n, M'.val π' (.main s) = (fullMDP P hP).val πF s := fun s ↦
    congr_fun (hπF.val_eq_of_bellman (v := fun s ↦ M'.val π' (.main s)) fun s ↦ by
      have h1 := happ_eq s (πF s)
      have h2 : M'.appeal π' (.main s) (πF s) = M'.val π' (.main s) := hπ'.appeal_self (.main s)
      linarith) s
  refine ⟨P, hP, ?_, ?_, ?_, fun s ↦ by rw [hval_eq s, add_zero], fun s a ↦ ?_⟩
  · intro s hs; rw [hpert.1]; simpa using hs
  · intro s hs
    have hse : s = .sink := by simpa using hs
    subst hse
    rw [AbsorbingMDP.switchable_iff]; rintro ⟨hns, _⟩
    exact hns (by rw [hpert.1]; simp)
  · intro u hu
    rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
    have hpi : π' u = a := by
      cases u with
      | main fs => exact absurd rfl (hu fs)
      | _ => rfl
    rw [← hpi, hπ'.appeal_self] at ha; exact lt_irrefl _ ha
  · dsimp only [Equiv.refl_apply]; rw [happ_eq s a, add_zero]
    rw [AbsorbingMDP.appeal_eq]
    congr 1; refine Finset.sum_congr rfl fun s' _ ↦ by rw [hval_eq s']

/-- **Repaired Lemma (`thm:robustconstruction`, `greedy.tex:758-760`)**:
for any `n ≥ 17` and any MDP `M'` within structured perturbation radius `σ ≤ 1 / (3000 * n ^ 2)`
of `robustMDP n hn` (whose raw rewards lie in `[-2, 2]`), Greedy PI starting from
`robustAllZeroPolicy n` visits all `2 ^ n` binary configurations before reaching local optimality,
taking at least `2 ^ n - 1` switches (`2 ^ n` iterations). -/
theorem theorem_robustconstruction {n : ℕ} (hn : 17 ≤ n)
    {M' : AbsorbingMDP (RobustState n) (RobustAction n) ℝ} {σ : ℝ}
    (hpert : WithinPerturbationRadius (robustMDP n hn) M' σ)
    (hσ : σ ≤ 1 / (3000 * (n : ℝ) ^ 2))
    (πs : ℕ → AbsorbingMDP.Policy (RobustState n) (RobustAction n))
    (h0 : πs 0 = robustAllZeroPolicy n)
    (hstep : ∀ t, M'.IsGreedyStep (πs t) (πs (t + 1))) :
    ∃ (T : ℕ) (ts : Fin (2 ^ n) → ℕ),
      StrictMono ts ∧
      ts ⟨0, by positivity⟩ = 0 ∧
      ts ⟨2 ^ n - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩ = T ∧
      2 ^ n - 1 ≤ T ∧
      (∀ m : Fin (2 ^ n), ∃ B : Fin n → Bool,
        FullStrongInvariant B (projFullPolicy RobustState.main (fun _ ↦ Equiv.refl _) (πs (ts m))) ∧
        bitVal B = m.val) ∧
      (∀ t < T, ∃ u, M'.Switchable (πs t) u) ∧
      M'.IsLocallyOptimal (πs T) :=
  theorem_full_embedded M' RobustState.main (fun _ ↦ Equiv.refl _) 0
    (robustEffParams_matches hn hpert hσ) πs (by funext s; simp [h0]) hstep

/-- **Smoothed Subexponential Lower Bound for Greedy PI (`greedy.tex:783-785`)**:
for `n ≥ 1500`, `N = Fintype.card (RobustState n)` satisfies `N ≤ 25 * n ^ 3` and
`1 / N ≤ 1 / (3000 * n ^ 2)`, so for EVERY MDP `M'` within structured perturbation radius `1 / N`
of `robustMDP n hn`, Greedy PI from `robustAllZeroPolicy n` takes at least
`2 ^ n ≥ 2 ^ ((N / 25) ^ (1 / 3))` iterations under the total-reward criterion. -/
theorem theorem_robust_subexp {n : ℕ} (hn : 1500 ≤ n)
    {M' : AbsorbingMDP (RobustState n) (RobustAction n) ℝ}
    (hpert : WithinPerturbationRadius (robustMDP n (by omega)) M'
      (1 / (Fintype.card (RobustState n) : ℝ)))
    (πs : ℕ → AbsorbingMDP.Policy (RobustState n) (RobustAction n))
    (h0 : πs 0 = robustAllZeroPolicy n)
    (hstep : ∀ t, M'.IsGreedyStep (πs t) (πs (t + 1))) :
    let N : ℕ := Fintype.card (RobustState n)
    N ≤ 25 * n ^ 3 ∧
    (2 : ℝ) ^ (((N : ℝ) / 25) ^ (1 / 3 : ℝ)) ≤ (2 : ℝ) ^ n ∧
    ∃ (T : ℕ) (ts : Fin (2 ^ n) → ℕ),
      StrictMono ts ∧
      2 ^ n - 1 ≤ T ∧
      (∀ t < T, ∃ u, M'.Switchable (πs t) u) ∧
      M'.IsLocallyOptimal (πs T) := by
  dsimp only
  have hN_ge : 3000 * n ^ 2 ≤ Fintype.card (RobustState n) := card_robustState_ge (by omega)
  have hN_le : Fintype.card (RobustState n) ≤ 25 * n ^ 3 := card_robustState_le hn
  have hσ : (1 : ℝ) / (Fintype.card (RobustState n) : ℝ) ≤ 1 / (3000 * (n : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hN_ge)
  obtain ⟨T, ts, hmono, _, _, hge, _, hsw, hopt⟩ :=
    theorem_robustconstruction (by omega) hpert hσ πs h0 hstep
  have hpow_le : (2 : ℝ) ^ (((Fintype.card (RobustState n) : ℝ) / 25) ^ (1 / 3 : ℝ)) ≤
      (2 : ℝ) ^ (n : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h1 : (Fintype.card (RobustState n) : ℝ) / 25 ≤ (n : ℝ) ^ (3 : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have hcast : (Fintype.card (RobustState n) : ℝ) ≤ 25 * (n : ℝ) ^ 3 := by exact_mod_cast hN_le
      rw [Real.rpow_ofNat]; linarith
    calc ((Fintype.card (RobustState n) : ℝ) / 25) ^ (1 / 3 : ℝ)
        ≤ ((n : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = (n : ℝ) ^ ((3 : ℝ) * (1 / 3 : ℝ)) := (Real.rpow_mul (by positivity) 3 (1 / 3)).symm
      _ = (n : ℝ) := by norm_num
  rw [Real.rpow_natCast] at hpow_le
  exact ⟨hN_le, hpow_le, T, ts, hmono, hge, hsw, hopt⟩

/-- **Corollary (`greedy.tex:787-790`)**: average-reward counterpart of `theorem_robust_subexp`.
Every proper policy on `M'` has vanishing average-reward gain (`IsProper.tendsto_avgReward_zero`),
so bias-based average-reward Greedy PI coincides with total-reward Greedy PI and takes at least
`2 ^ n ≥ 2 ^ ((N / 25) ^ (1 / 3))` iterations. -/
theorem corollary_robust_subexp_avgReward {n : ℕ} (hn : 1500 ≤ n)
    {M' : AbsorbingMDP (RobustState n) (RobustAction n) ℝ}
    (hpert : WithinPerturbationRadius (robustMDP n (by omega)) M'
      (1 / (Fintype.card (RobustState n) : ℝ)))
    (πs : ℕ → AbsorbingMDP.Policy (RobustState n) (RobustAction n))
    (h0 : πs 0 = robustAllZeroPolicy n)
    (hstep : ∀ t, M'.IsGreedyStep (πs t) (πs (t + 1))) :
    (∀ (π : AbsorbingMDP.Policy (RobustState n) (RobustAction n)),
      M'.IsProper π → ∀ s : RobustState n,
        Filter.Tendsto
          (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            Matrix.mulVec (M'.transitionMatrix π ^ t) (M'.rewardVec π) s)
          Filter.atTop (nhds 0)) ∧
    ((2 : ℝ) ^ (((Fintype.card (RobustState n) : ℝ) / 25) ^ (1 / 3 : ℝ)) ≤ (2 : ℝ) ^ n ∧
    ∃ (T : ℕ) (ts : Fin (2 ^ n) → ℕ),
      StrictMono ts ∧ 2 ^ n - 1 ≤ T ∧
      (∀ t < T, ∃ u, M'.Switchable (πs t) u) ∧
      M'.IsLocallyOptimal (πs T)) := by
  refine ⟨fun π hπ s ↦ hπ.tendsto_avgReward_zero s, ?_⟩
  obtain ⟨_, hpow, hrest⟩ := theorem_robust_subexp hn hpert πs h0 hstep
  exact ⟨hpow, hrest⟩

end Papers.arxiv_2212_00083
