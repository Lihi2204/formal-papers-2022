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

public import Papers.arxiv_2211_17116.PolicyImprovementError
public import Papers.arxiv_2211_17116.LocalizedTD
public import Papers.arxiv_2211_17116.SampleComplexity

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Three-Agent Path-Graph Networked MARL Instance and Joint Hypothesis Verification

This module constructs a concrete, non-degenerate three-agent networked multi-agent Markov decision
process (`pathGraphMDP`) on the undirected path graph `0 — 1 — 2` (`pathGraph3`) with binary local
states and binary local actions, non-constant state-action stage rewards, genuine cross-agent
transition coupling (`pathGraphMDP.transTVMat 0 1 = 1 / 16 > 0`), proper 1-hop neighborhoods
(`hopNhd pathGraph3 1 0 ≠ Set.univ`), `(1 / 2, 1)`-spatial decay of `transTVMat`, and a primitive
uniform-policy state chain (`HasExplorativeBasePolicy pathGraphMDP`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

We verify jointly on this concrete model all hypotheses and temperature thresholds required by
the prototype policy iteration theorem, the $\kappa$-hop localized policy near-optimality theorem,
the $\beta$-hop localized TD(0) policy evaluation theorem, and the localized policy iteration
convergence and sample-complexity theorems.

## Main declarations

* `Papers.arxiv_2211_17116.pathGraph3`, `Papers.arxiv_2211_17116.pathGraph3_connected`,
  `Papers.arxiv_2211_17116.pathGraph3_dist_02`,
  `Papers.arxiv_2211_17116.pathGraph3_hopNhd_one_zero_ne_univ`: 3-agent path graph, connectivity,
  graph distances, and properness of 1-hop balls.
* `Papers.arxiv_2211_17116.pathGraphTrueProb`, `Papers.arxiv_2211_17116.pathGraphMDP`:
  concrete networked MDP with locally coupled Bernoulli transitions and state-action rewards.
* `Papers.arxiv_2211_17116.pathGraphMDP_transTVMat_01_pos`,
  `Papers.arxiv_2211_17116.pathGraphMDP_transTVMat_row_le`,
  `Papers.arxiv_2211_17116.pathGraphMDP_transTVMat_col_le`,
  `Papers.arxiv_2211_17116.pathGraphMDP_isDecayMatrix_transTVMat`,
  `Papers.arxiv_2211_17116.pathGraphMDP_hasExplorativeBasePolicy`: positive neighbor coupling,
  row/column TV bounds, `(1 / 2, 1)`-decay of `transTVMat`, and `HasExplorativeBasePolicy`.
* `Papers.arxiv_2211_17116.pathGraphMDP_muProto_eq_one`,
  `Papers.arxiv_2211_17116.pathGraphMDP_muLPI_eq_one`,
  `Papers.arxiv_2211_17116.pathGraph3_lpiBeta_eq`,
  `Papers.arxiv_2211_17116.pathGraphMDP_svi_tau_ge`,
  `Papers.arxiv_2211_17116.pathGraphMDP_subopt_dist_policy`,
  `Papers.arxiv_2211_17116.pathGraphMDP_convergence_prototype`,
  `Papers.arxiv_2211_17116.pathGraphMDP_beta_hop_policy_evaluation`,
  `Papers.arxiv_2211_17116.pathGraphMDP_convergence_svi`,
  `Papers.arxiv_2211_17116.pathGraphMDP_cor_convergence_with_localized_td`: concrete parameter
  bounds at temperature `τ = 4000` and joint instantiations of the main theorems on `pathGraphMDP`.

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`):

* Section 2.1, Section 3.1,
  Section 4.1,
  Section 4.2, and
  Section 6.1.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal Matrix
open Finset MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2211_17116

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-! ### Three-Agent Path Graph `0 — 1 — 2` -/

section PathGraph

/-- The 3-agent undirected path graph `0 — 1 — 2` on `Fin 3`. -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidable adjacency relation on `pathGraph3`. -/
instance instDecidableRelPathGraph3Adj : DecidableRel pathGraph3.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))

/-- Adjacency characterization in `pathGraph3`. -/
@[simp, grind =]
lemma pathGraph3_adj_iff (i j : Fin 3) :
    pathGraph3.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  rfl

private lemma pathGraph3_adj_01 : pathGraph3.Adj 0 1 := by decide
private lemma pathGraph3_adj_12 : pathGraph3.Adj 1 2 := by decide

/-- Connectivity of the 3-agent path graph `pathGraph3`. -/
theorem pathGraph3_connected : pathGraph3.Connected where
  preconnected i j := by
    fin_cases i <;> fin_cases j
    · exact SimpleGraph.Reachable.refl 0
    · exact pathGraph3_adj_01.reachable
    · exact pathGraph3_adj_01.reachable.trans pathGraph3_adj_12.reachable
    · exact pathGraph3_adj_01.symm.reachable
    · exact SimpleGraph.Reachable.refl 1
    · exact pathGraph3_adj_12.reachable
    · exact pathGraph3_adj_12.symm.reachable.trans pathGraph3_adj_01.symm.reachable
    · exact pathGraph3_adj_12.symm.reachable
    · exact SimpleGraph.Reachable.refl 2

/-- Graph distance between agents `0` and `1` in `pathGraph3` is `1`. -/
lemma pathGraph3_dist_01 : pathGraph3.dist 0 1 = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr pathGraph3_adj_01

/-- Graph distance between agents `1` and `2` in `pathGraph3` is `1`. -/
lemma pathGraph3_dist_12 : pathGraph3.dist 1 2 = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr pathGraph3_adj_12

/-- Graph distance between endpoints `0` and `2` in `pathGraph3` is `2`. -/
lemma pathGraph3_dist_02 : pathGraph3.dist 0 2 = 2 := by
  have hle : pathGraph3.dist 0 2 ≤ 2 :=
    (pathGraph3_adj_01.reachable.dist_triangle_left 2).trans
      (by rw [pathGraph3_dist_01, pathGraph3_dist_12])
  have hpos : 0 < pathGraph3.dist 0 2 :=
    pathGraph3_connected.pos_dist_of_ne (by decide)
  have hne1 : pathGraph3.dist 0 2 ≠ 1 := by
    rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
    decide
  omega

/-- The 1-hop neighborhood of agent `0` in `pathGraph3` is `{0, 1}`. -/
lemma pathGraph3_hopNhd_one_zero :
    hopNhd pathGraph3 1 0 = ({0, 1} : Set (Fin 3)) := by
  rw [hopNhd_one_eq_closedNhd]
  ext j
  rw [mem_closedNhd]
  fin_cases j <;> decide

/-- The 1-hop neighborhood of agent `0` in `pathGraph3` is a proper subset of `Fin 3`, witnessing
that 1-hop policy and value localization is strictly decentralized. -/
lemma pathGraph3_hopNhd_one_zero_ne_univ :
    hopNhd pathGraph3 1 0 ≠ Set.univ := by
  intro h
  have hmem : (2 : Fin 3) ∈ hopNhd pathGraph3 1 0 := h ▸ Set.mem_univ 2
  rw [pathGraph3_hopNhd_one_zero] at hmem
  simp at hmem

/-- Maximum 1-hop neighborhood cardinality $f(1)$ on `pathGraph3` equals `3` (attained at the
center vertex `1`). -/
lemma pathGraph3_maxNhdSize_one : maxNhdSize pathGraph3 1 = 3 := by
  refine le_antisymm (maxNhdSize_le_card pathGraph3 1) ?_
  classical
  have hsub : (Finset.univ : Finset (Fin 3)) ⊆
      Finset.univ.filter (fun j : Fin 3 ↦ j ∈ hopNhd pathGraph3 1 1) := fun j _ ↦ by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j, ?_⟩
    rw [hopNhd_one_eq_closedNhd, mem_closedNhd]
    fin_cases j <;> decide
  have hcard : 3 ≤ (Finset.univ.filter (fun j : Fin 3 ↦ j ∈ hopNhd pathGraph3 1 1)).card := by
    simpa using Finset.card_le_card hsub
  exact hcard.trans (card_hopNhd_le_maxNhdSize pathGraph3 1 1)

end PathGraph

/-! ### Bernoulli PMFs and Concrete Networked MDP `pathGraphMDP` -/

section ConcreteMDP

private noncomputable def bernDist (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private lemma isProbDist_bernDist {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbDist (bernDist p) :=
  isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> dsimp [bernDist] <;> linarith, by simp [bernDist]⟩

private noncomputable def bernPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  (isProbDist_bernDist hp0 hp1).toPMF

private lemma toReal_bernPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (bernPMF p hp0 hp1 b).toReal = if b then p else 1 - p :=
  IsProbDist.toReal_toPMF_apply (isProbDist_bernDist hp0 hp1) b

private lemma bernPMF_congr {p q : ℝ} (hpq : p = q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernPMF p hp0 hp1 = bernPMF q hq0 hq1 := by
  subst hpq
  rfl

private lemma pmfTvDist_bernPMF {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    pmfTvDist (bernPMF p hp0 hp1) (bernPMF q hq0 hq1) = |p - q| := by
  rw [pmfTvDist_def, tvDistVec_apply, Fintype.sum_bool]
  simp only [toReal_bernPMF_apply, ↓reduceIte, Bool.false_eq_true]
  rw [show (1 - p) - (1 - q) = -(p - q) by ring, abs_neg]
  ring

private lemma filter_adj_zero :
    Finset.univ.filter (fun j : Fin 3 ↦ pathGraph3.Adj 0 j) = {1} := by decide

private lemma filter_adj_one :
    Finset.univ.filter (fun j : Fin 3 ↦ pathGraph3.Adj 1 j) = {0, 2} := by decide

private lemma filter_adj_two :
    Finset.univ.filter (fun j : Fin 3 ↦ pathGraph3.Adj 2 j) = {1} := by decide

/-- Local probability that agent `i` transitions to `true` in `pathGraphMDP`, combining self-state,
local action, and adjacent neighbor states in `pathGraph3`. -/
noncomputable def pathGraphTrueProb (i : Fin 3) (s : JointState (fun _ : Fin 3 ↦ Bool))
    (a_i : Bool) : ℝ :=
  1 / 2 + (if s i then 1 / 16 else 0) + (if a_i then 1 / 16 else 0) +
    ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ pathGraph3.Adj i j),
      if s j then (1 / 16 : ℝ) else 0

/-- Definitional unfolding of `pathGraphTrueProb`. -/
lemma pathGraphTrueProb_def (i : Fin 3) (s : JointState (fun _ : Fin 3 ↦ Bool)) (a_i : Bool) :
    pathGraphTrueProb i s a_i =
      1 / 2 + (if s i then 1 / 16 else 0) + (if a_i then 1 / 16 else 0) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ pathGraph3.Adj i j),
          if s j then (1 / 16 : ℝ) else 0 := by
  rfl

/-- Every local `true`-transition probability in `pathGraphMDP` lies in `[1 / 2, 3 / 4]`. -/
lemma pathGraphTrueProb_bounds (i : Fin 3) (s : JointState (fun _ : Fin 3 ↦ Bool)) (a_i : Bool) :
    1 / 2 ≤ pathGraphTrueProb i s a_i ∧ pathGraphTrueProb i s a_i ≤ 3 / 4 := by
  revert i
  refine forall_fin_three ?_ ?_ ?_
  · rw [pathGraphTrueProb_def, filter_adj_zero, Finset.sum_singleton]
    cases s 0 <;> cases a_i <;> cases s 1 <;> norm_num
  · have hpair : (∑ j ∈ ({0, 2} : Finset (Fin 3)), if s j then (1 / 16 : ℝ) else 0) =
        (if s 0 then 1 / 16 else 0) + (if s 2 then 1 / 16 else 0) :=
      Finset.sum_pair (by decide)
    rw [pathGraphTrueProb_def, filter_adj_one, hpair]
    cases s 1 <;> cases a_i <;> cases s 0 <;> cases s 2 <;> norm_num
  · rw [pathGraphTrueProb_def, filter_adj_two, Finset.sum_singleton]
    cases s 2 <;> cases a_i <;> cases s 1 <;> norm_num

private lemma pathGraphTrueProb_nonneg (i : Fin 3) (s : JointState (fun _ : Fin 3 ↦ Bool))
    (a_i : Bool) : 0 ≤ pathGraphTrueProb i s a_i :=
  by linarith [(pathGraphTrueProb_bounds i s a_i).1]

private lemma pathGraphTrueProb_le_one (i : Fin 3) (s : JointState (fun _ : Fin 3 ↦ Bool))
    (a_i : Bool) : pathGraphTrueProb i s a_i ≤ 1 :=
  by linarith [(pathGraphTrueProb_bounds i s a_i).2]

private lemma pathGraphTrueProb_local (i : Fin 3) (s s' : JointState (fun _ : Fin 3 ↦ Bool))
    (a_i : Bool) (h : ∀ j ∈ closedNhd pathGraph3 i, s j = s' j) :
    pathGraphTrueProb i s a_i = pathGraphTrueProb i s' a_i := by
  rw [pathGraphTrueProb_def, pathGraphTrueProb_def, h i (self_mem_closedNhd pathGraph3 i)]
  exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
    rw [h j (Or.inr (Finset.mem_filter.mp hj).2)])

/-- Concrete 3-agent networked MDP on `pathGraph3` with binary states, binary actions, locally
coupled Bernoulli transitions, conjunctive stage reward `r_i(s_i, a_i) = 1_{s_i ∧ a_i}`, reward
bound `rBar = 1`, and discount factor `γ = 1 / 2`. -/
noncomputable def pathGraphMDP :
    NetworkMDP (Fin 3) pathGraph3 (fun _ ↦ Bool) (fun _ ↦ Bool) where
  trans i s a_i := bernPMF (pathGraphTrueProb i s a_i)
    (pathGraphTrueProb_nonneg i s a_i) (pathGraphTrueProb_le_one i s a_i)
  trans_local i s s' a_i h :=
    bernPMF_congr (pathGraphTrueProb_local i s s' a_i h) _ _ _ _
  reward _ s_i a_i := if s_i && a_i then 1 else 0
  rBar := 1
  reward_nonneg _ s_i a_i := by cases s_i <;> cases a_i <;> norm_num
  reward_le _ s_i a_i := by cases s_i <;> cases a_i <;> norm_num
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num

/-- Reward upper bound `pathGraphMDP.rBar = 1`. -/
@[simp, grind =]
lemma pathGraphMDP_rBar : pathGraphMDP.rBar = 1 := by rfl

/-- Discount factor `pathGraphMDP.γ = 1 / 2`. -/
@[simp, grind =]
lemma pathGraphMDP_γ : pathGraphMDP.γ = 1 / 2 := by rfl

/-- Strict positivity `0 < pathGraphMDP.rBar`. -/
lemma pathGraphMDP_rBar_pos : 0 < pathGraphMDP.rBar := by simp

/-- Discount condition `pathGraphMDP.γ < 4 / 5`. -/
lemma pathGraphMDP_γ_lt_four_fifths : pathGraphMDP.γ < 4 / 5 := by
  rw [pathGraphMDP_γ]
  norm_num

/-- Pointwise evaluation of local rewards in `pathGraphMDP`. -/
@[simp, grind =]
lemma pathGraphMDP_reward_apply (i : Fin 3) (s_i a_i : Bool) :
    pathGraphMDP.reward i s_i a_i = if s_i && a_i then 1 else 0 := by rfl

/-- Stage rewards in `pathGraphMDP` vary non-trivially with both local state and local action. -/
lemma pathGraphMDP_reward_nonconstant :
    pathGraphMDP.reward 0 true true ≠ pathGraphMDP.reward 0 false true ∧
      pathGraphMDP.reward 0 true true ≠ pathGraphMDP.reward 0 true false := by
  simp

/-- Real-valued local transition probabilities in `pathGraphMDP`. -/
@[simp, grind =]
lemma toReal_pathGraphMDP_trans_apply (i : Fin 3) (s : JointState (fun _ : Fin 3 ↦ Bool))
    (a_i b : Bool) :
    (pathGraphMDP.trans i s a_i b).toReal =
      if b then pathGraphTrueProb i s a_i else 1 - pathGraphTrueProb i s a_i := by
  exact toReal_bernPMF_apply (pathGraphTrueProb i s a_i)
    (pathGraphTrueProb_nonneg i s a_i) (pathGraphTrueProb_le_one i s a_i) b

private lemma pmfTvDist_pathGraphMDP_trans (i : Fin 3)
    (s s' : JointState (fun _ : Fin 3 ↦ Bool)) (a a' : Bool) :
    pmfTvDist (pathGraphMDP.trans i s a) (pathGraphMDP.trans i s' a') =
      |pathGraphTrueProb i s a - pathGraphTrueProb i s' a'| := by
  exact pmfTvDist_bernPMF (pathGraphTrueProb_nonneg i s a) (pathGraphTrueProb_le_one i s a)
    (pathGraphTrueProb_nonneg i s' a') (pathGraphTrueProb_le_one i s' a')

end ConcreteMDP

/-! ### Non-Degeneracy, `transTVMat` Decay, and `HasExplorativeBasePolicy` -/

section NonDegeneracyAndDecay

/-- Maximum action-space cardinality `actionMax` for `pathGraphMDP` equals `2`. -/
lemma pathGraphMDP_actionMax : actionMax (V := Fin 3) (fun _ ↦ Bool) = 2 := by
  rw [actionMax_def]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ by simp) ?_
  have h := card_le_actionMax (V := Fin 3) (fun _ ↦ Bool) 0
  rwa [Fintype.card_bool] at h

/-- Repaired $Q$-decay fixed-point constant `nuPrimeRep` for `pathGraphMDP` equals `7 / 3`. -/
lemma pathGraphMDP_nuPrimeRep : nuPrimeRep pathGraphMDP.rBar pathGraphMDP.γ = 7 / 3 := by
  rw [nuPrimeRep_def, pathGraphMDP_rBar, pathGraphMDP_γ]
  norm_num

private lemma pathGraphTrueProb_sub_self (i : Fin 3)
    {s s' : JointState (fun _ : Fin 3 ↦ Bool)} (heq : ∀ k : Fin 3, k ≠ i → s k = s' k)
    (a a' : Bool) :
    pathGraphTrueProb i s a - pathGraphTrueProb i s' a' =
      ((if s i then 1 / 16 else 0) + (if a then 1 / 16 else 0)) -
        ((if s' i then 1 / 16 else 0) + (if a' then 1 / 16 else 0)) := by
  have hsum_eq :
      (∑ m ∈ Finset.univ.filter (fun m : Fin 3 ↦ pathGraph3.Adj i m),
        if s m then (1 / 16 : ℝ) else 0) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin 3 ↦ pathGraph3.Adj i m),
        if s' m then (1 / 16 : ℝ) else 0 :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [heq m (pathGraph3.ne_of_adj (Finset.mem_filter.mp hm).2).symm]
  rw [pathGraphTrueProb_def, pathGraphTrueProb_def, hsum_eq]
  ring

private lemma pathGraphTrueProb_sub_adj {i j : Fin 3} (hadj : pathGraph3.Adj i j)
    {s s' : JointState (fun _ : Fin 3 ↦ Bool)} (heq : ∀ k : Fin 3, k ≠ j → s k = s' k)
    (a : Bool) :
    pathGraphTrueProb i s a - pathGraphTrueProb i s' a =
      (if s j then 1 / 16 else 0) - (if s' j then 1 / 16 else 0) := by
  let N : Finset (Fin 3) := Finset.univ.filter (fun m : Fin 3 ↦ pathGraph3.Adj i m)
  have hjN : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩
  have hsi : s i = s' i := heq i (pathGraph3.ne_of_adj hadj)
  have herase :
      (∑ m ∈ N.erase j, if s m then (1 / 16 : ℝ) else 0) =
        ∑ m ∈ N.erase j, if s' m then (1 / 16 : ℝ) else 0 :=
    Finset.sum_congr rfl fun m hm ↦ by rw [heq m (Finset.ne_of_mem_erase hm)]
  have hsum_s := (Finset.add_sum_erase N (fun m ↦ if s m then (1 / 16 : ℝ) else 0) hjN).symm
  have hsum_s' := (Finset.add_sum_erase N (fun m ↦ if s' m then (1 / 16 : ℝ) else 0) hjN).symm
  rw [pathGraphTrueProb_def, pathGraphTrueProb_def]
  change (1 / 2 + (if s i then 1 / 16 else 0) + (if a then 1 / 16 else 0) +
      ∑ m ∈ N, if s m then (1 / 16 : ℝ) else 0) -
    (1 / 2 + (if s' i then 1 / 16 else 0) + (if a then 1 / 16 else 0) +
      ∑ m ∈ N, if s' m then (1 / 16 : ℝ) else 0) = _
  rw [hsi, hsum_s, hsum_s', herase]
  ring

/-- Diagonal entries of `pathGraphMDP.transTVMat` equal `1 / 8`. -/
lemma pathGraphMDP_transTVMat_diag (i : Fin 3) :
    pathGraphMDP.transTVMat i i = 1 / 8 := by
  apply le_antisymm
  · rw [NetworkMDP.transTVMat_def,
      ite_eq_right (not_not.mpr (self_mem_closedNhd pathGraph3 i)), ite_eq_left rfl]
    refine Real.sSup_le (fun _ ⟨s, s', a, a', heq, hr⟩ ↦ ?_) (by norm_num)
    rw [hr, pmfTvDist_pathGraphMDP_trans, pathGraphTrueProb_sub_self i heq]
    cases s i <;> cases s' i <;> cases a <;> cases a' <;> norm_num
  · let s : JointState (fun _ : Fin 3 ↦ Bool) := fun _ ↦ true
    let s' : JointState (fun _ : Fin 3 ↦ Bool) := fun k ↦ if k = i then false else true
    have heq : ∀ k : Fin 3, k ≠ i → s k = s' k := fun k hk ↦ by simp [s, s', hk]
    have hle := pathGraphMDP.pmfTvDist_trans_le_transTVMat_local i i heq
      (a := true) (a' := false) (fun h ↦ (h rfl).elim)
    rw [pmfTvDist_pathGraphMDP_trans, pathGraphTrueProb_sub_self i heq] at hle
    simp only [s, s', ↓reduceIte, Bool.false_eq_true] at hle
    norm_num at hle
    exact hle

/-- Adjacent off-diagonal entries of `pathGraphMDP.transTVMat` equal `1 / 16`. -/
lemma pathGraphMDP_transTVMat_of_adj {i j : Fin 3} (hadj : pathGraph3.Adj i j) :
    pathGraphMDP.transTVMat i j = 1 / 16 := by
  have hmem : j ∈ closedNhd pathGraph3 i := Or.inr hadj
  have hji : j ≠ i := (pathGraph3.ne_of_adj hadj).symm
  apply le_antisymm
  · rw [NetworkMDP.transTVMat_def, ite_eq_right (not_not.mpr hmem), ite_eq_right hji]
    refine Real.sSup_le (fun _ ⟨s, s', a, heq, hr⟩ ↦ ?_) (by norm_num)
    rw [hr, pmfTvDist_pathGraphMDP_trans, pathGraphTrueProb_sub_adj hadj heq]
    cases s j <;> cases s' j <;> norm_num
  · let s : JointState (fun _ : Fin 3 ↦ Bool) := fun _ ↦ true
    let s' : JointState (fun _ : Fin 3 ↦ Bool) := fun k ↦ if k = j then false else true
    have heq : ∀ k : Fin 3, k ≠ j → s k = s' k := fun k hk ↦ by simp [s, s', hk]
    have hle := pathGraphMDP.pmfTvDist_trans_le_transTVMat_local i j heq
      (a := false) (a' := false) (fun _ ↦ rfl)
    rw [pmfTvDist_pathGraphMDP_trans, pathGraphTrueProb_sub_adj hadj heq] at hle
    simp only [s, s', ↓reduceIte, Bool.false_eq_true] at hle
    norm_num at hle
    exact hle

/-- Cross-agent transition sensitivity `pathGraphMDP.transTVMat 0 1 = 1 / 16`. -/
lemma pathGraphMDP_transTVMat_01 : pathGraphMDP.transTVMat 0 1 = 1 / 16 :=
  pathGraphMDP_transTVMat_of_adj pathGraph3_adj_01

/-- Genuine positive cross-agent transition coupling between agents `0` and `1`. -/
lemma pathGraphMDP_transTVMat_01_pos : 0 < pathGraphMDP.transTVMat 0 1 := by
  rw [pathGraphMDP_transTVMat_01]
  norm_num

private lemma pathGraphMDP_transTVMat_02 : pathGraphMDP.transTVMat 0 2 = 0 :=
  pathGraphMDP.transTVMat_eq_zero_of_notMem (by simp)

private lemma pathGraphMDP_transTVMat_20 : pathGraphMDP.transTVMat 2 0 = 0 :=
  pathGraphMDP.transTVMat_eq_zero_of_notMem (by simp)

/-- Every row sum of `pathGraphMDP.transTVMat` is at most `1 / 4`. -/
lemma pathGraphMDP_transTVMat_row_le :
    ∀ i : Fin 3, ∑ j : Fin 3, pathGraphMDP.transTVMat i j ≤ 1 / 4 := by
  refine forall_fin_three ?_ ?_ ?_
  · rw [Fin.sum_univ_three, pathGraphMDP_transTVMat_diag 0, pathGraphMDP_transTVMat_01,
      pathGraphMDP_transTVMat_02]
    norm_num
  · rw [Fin.sum_univ_three, pathGraphMDP_transTVMat_of_adj pathGraph3_adj_01.symm,
      pathGraphMDP_transTVMat_diag 1, pathGraphMDP_transTVMat_of_adj pathGraph3_adj_12]
    norm_num
  · rw [Fin.sum_univ_three, pathGraphMDP_transTVMat_20,
      pathGraphMDP_transTVMat_of_adj pathGraph3_adj_12.symm, pathGraphMDP_transTVMat_diag 2]
    norm_num

/-- Every column sum of `pathGraphMDP.transTVMat` is at most `1 / 4`. -/
lemma pathGraphMDP_transTVMat_col_le :
    ∀ j : Fin 3, ∑ i : Fin 3, pathGraphMDP.transTVMat i j ≤ 1 / 4 := by
  refine forall_fin_three ?_ ?_ ?_
  · rw [Fin.sum_univ_three, pathGraphMDP_transTVMat_diag 0,
      pathGraphMDP_transTVMat_of_adj pathGraph3_adj_01.symm, pathGraphMDP_transTVMat_20]
    norm_num
  · rw [Fin.sum_univ_three, pathGraphMDP_transTVMat_01, pathGraphMDP_transTVMat_diag 1,
      pathGraphMDP_transTVMat_of_adj pathGraph3_adj_12.symm]
    norm_num
  · rw [Fin.sum_univ_three, pathGraphMDP_transTVMat_02,
      pathGraphMDP_transTVMat_of_adj pathGraph3_adj_12, pathGraphMDP_transTVMat_diag 2]
    norm_num

/-- The transition interaction matrix `pathGraphMDP.transTVMat` is `(1 / 2, 1)`-decay on
`pathGraph3`. -/
theorem pathGraphMDP_isDecayMatrix_transTVMat :
    IsDecayMatrix pathGraph3 (1 / 2) 1 pathGraphMDP.transTVMat := by
  refine isDecayMatrix_transTVMat_of_sum_le pathGraphMDP zero_lt_one (fun i ↦ ?_) (fun j ↦ ?_)
  · rw [Real.rpow_one, ← Finset.mul_sum]
    linarith [pathGraphMDP_transTVMat_row_le i]
  · rw [Real.rpow_one, ← Finset.mul_sum]
    linarith [pathGraphMDP_transTVMat_col_le j]

/-- `pathGraphMDP` satisfies `HasExplorativeBasePolicy` via the uniform product policy, whose
one-step induced state transition matrix is strictly positive in every entry. -/
theorem pathGraphMDP_hasExplorativeBasePolicy : HasExplorativeBasePolicy pathGraphMDP := by
  let ζ₀ : Policy (Fin 3) (fun _ ↦ Bool) (fun _ ↦ Bool) :=
    uniformPolicy (Fin 3) (fun _ ↦ Bool) (fun _ ↦ Bool)
  have hpos : ∀ s s' : JointState (fun _ : Fin 3 ↦ Bool),
      0 < pathGraphMDP.inducedTransMat ζ₀ s s' := by
    intro s s'
    rw [NetworkMDP.inducedTransMat_apply, pathGraphMDP.inducedTrans_eq_prodPMF,
      toReal_prodPMF_apply]
    refine Finset.prod_pos fun i _ ↦ ?_
    rw [pathGraphMDP.inducedLocalTrans_apply]
    have hloc : ∀ a_i : Bool, 1 / 4 ≤ (pathGraphMDP.trans i s a_i (s' i)).toReal := fun a_i ↦ by
      rw [toReal_pathGraphMDP_trans_apply]
      obtain ⟨hlo, hhi⟩ := pathGraphTrueProb_bounds i s a_i
      cases s' i <;> simp <;> linarith
    have hsum : 1 / 4 ≤
        ∑ a_i : Bool, (ζ₀ i s a_i).toReal * (pathGraphMDP.trans i s a_i (s' i)).toReal := by
      calc (1 / 4 : ℝ) = (∑ a_i : Bool, (ζ₀ i s a_i).toReal) * (1 / 4) := by
            rw [PMF.sum_toReal_eq_one, one_mul]
        _ = ∑ a_i : Bool, (ζ₀ i s a_i).toReal * (1 / 4) := Finset.sum_mul _ _ _
        _ ≤ ∑ a_i : Bool, (ζ₀ i s a_i).toReal * (pathGraphMDP.trans i s a_i (s' i)).toReal :=
            Finset.sum_le_sum fun a_i _ ↦ mul_le_mul_of_nonneg_left (hloc a_i) ENNReal.toReal_nonneg
    linarith
  refine ⟨ζ₀, ⟨fun s s' ↦ (hpos s s').le, ⟨1, zero_lt_one, fun s s' ↦ ?_⟩⟩⟩
  simpa only [pow_one] using hpos s s'

end NonDegeneracyAndDecay

/-! ### Temperature Bounds at `τ = 4000` and Joint Theorem Instantiations -/

section JointInstantiations

/-- Concrete entropy-regularization temperature `τ = 4000` satisfying both prototype and localized
policy iteration thresholds on `pathGraphMDP`. -/
abbrev pathGraphTau : ℝ := 4000

/-- Strict SVI temperature inequality at `μ = 1` and `τ = 4000` on `pathGraphMDP`. -/
lemma pathGraphMDP_svi_tau_lt :
    40 * (2 : ℝ) ^ (1 : ℝ) * nuPrimeRep pathGraphMDP.rBar pathGraphMDP.γ *
      (actionMax (V := Fin 3) (fun _ ↦ Bool) : ℝ) ^ 2 * Real.exp 1 < 4000 := by
  rw [Real.rpow_one, pathGraphMDP_nuPrimeRep, pathGraphMDP_actionMax]
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  push_cast
  linarith

/-- Non-strict SVI temperature bound at `μ = 1` and `τ = 4000` on `pathGraphMDP`. -/
lemma pathGraphMDP_svi_tau_ge :
    40 * (2 : ℝ) ^ (1 : ℝ) * nuPrimeRep pathGraphMDP.rBar pathGraphMDP.γ *
      (actionMax (V := Fin 3) (fun _ ↦ Bool) : ℝ) ^ 2 * Real.exp 1 ≤ 4000 :=
  pathGraphMDP_svi_tau_lt.le

/-- Prototype policy-iteration temperature lower bound at `μ = 1` and `τ = 4000` on
`pathGraphMDP`. -/
lemma pathGraphMDP_proto_tau_ge :
    3 * ((2 : ℝ) ^ ((1 : ℝ) + 1) * nuPrimeRep pathGraphMDP.rBar pathGraphMDP.γ) *
      (actionMax (V := Fin 3) (fun _ ↦ Bool) : ℝ) ^ 2 * Real.exp 1 ≤ 4000 := by
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
    pathGraphMDP_nuPrimeRep, pathGraphMDP_actionMax]
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  push_cast
  linarith

/-- At `τ = 4000` and `cBound = 1 / 4`, the prototype spatial-decay exponent `muProto` on
`pathGraphMDP` evaluates to `1`. -/
lemma pathGraphMDP_muProto_eq_one :
    muProto pathGraphMDP.rBar pathGraphMDP.γ 2 4000 (1 / 4) = 1 := by
  rw [muProto_def, pathGraphMDP_nuPrimeRep]
  have hright : Real.logb 2 (1 / (2 * (1 / 4 : ℝ))) = 1 := by
    rw [show (1 : ℝ) / (2 * (1 / 4 : ℝ)) = 2 by norm_num]
    exact Real.logb_self_eq_one one_lt_two
  rw [hright, min_eq_right_iff]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hden_pos : 0 < 6 * (7 / 3 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 * Real.exp 1 := by positivity
  have htwo_le : 2 ≤ 4000 / (6 * (7 / 3 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 * Real.exp 1) := by
    rw [le_div_iff₀ hden_pos]
    push_cast
    linarith
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
    _ ≤ Real.logb 2 (4000 / (6 * (7 / 3 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 * Real.exp 1)) :=
        Real.logb_le_logb_of_le one_lt_two zero_lt_two htwo_le

/-- Lower bound `1 ≤ muProto` at `τ = 4000` and `cBound = 1 / 4` on `pathGraphMDP`. -/
lemma pathGraphMDP_one_le_muProto :
    1 ≤ muProto pathGraphMDP.rBar pathGraphMDP.γ 2 4000 (1 / 4) :=
  pathGraphMDP_muProto_eq_one.ge

/-- `muProto` formulated with `actionMax (V := Fin 3) (fun _ ↦ Bool)` equals `1` on
`pathGraphMDP`. -/
lemma pathGraphMDP_muProto_actionMax_eq_one :
    muProto pathGraphMDP.rBar pathGraphMDP.γ
      (actionMax (V := Fin 3) (fun _ ↦ Bool)) 4000 (1 / 4) = 1 := by
  rw [pathGraphMDP_actionMax]
  exact pathGraphMDP_muProto_eq_one

/-- At `τ = 4000` and `cBound = 1 / 4`, the localized policy iteration spatial-decay exponent
(with factor `40`) also evaluates to `1` on `pathGraphMDP`. -/
lemma pathGraphMDP_muSVI_eq_one :
    min (Real.logb 2 (4000 / (40 * nuPrimeRep pathGraphMDP.rBar pathGraphMDP.γ *
        (actionMax (V := Fin 3) (fun _ ↦ Bool) : ℝ) ^ 2 * Real.exp 1)))
      (Real.logb 2 (1 / (2 * (1 / 4 : ℝ)))) = 1 := by
  have hright : Real.logb 2 (1 / (2 * (1 / 4 : ℝ))) = 1 := by
    rw [show (1 : ℝ) / (2 * (1 / 4 : ℝ)) = 2 by norm_num]
    exact Real.logb_self_eq_one one_lt_two
  rw [hright, min_eq_right_iff, pathGraphMDP_nuPrimeRep, pathGraphMDP_actionMax]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hden_pos : 0 < 40 * (7 / 3 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 * Real.exp 1 := by positivity
  have htwo_le : 2 ≤ 4000 / (40 * (7 / 3 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 * Real.exp 1) := by
    rw [le_div_iff₀ hden_pos]
    push_cast
    linarith
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
    _ ≤ Real.logb 2 (4000 / (40 * (7 / 3 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 * Real.exp 1)) :=
        Real.logb_le_logb_of_le one_lt_two zero_lt_two htwo_le

/-- Concrete instantiation of the $\kappa$-hop localized policy suboptimality theorem on
`pathGraphMDP` at `τ = 4000`: for every $\kappa \in \mathbb{N}$ (in particular $\kappa = 1$, where
`hopNhd pathGraph3 1 0 ≠ Set.univ`), there exists a $\kappa$-hop localized policy achieving
suboptimality at most $\frac{14}{3(\kappa + 1)}$ against every centralized product policy. -/
theorem pathGraphMDP_subopt_dist_policy (κ : ℕ) :
    ∃ ζhat : Policy (Fin 3) (fun _ ↦ Bool) (fun _ ↦ Bool),
      IsKappaHopPolicy pathGraph3 κ ζhat ∧
        ∀ (ρ : PMF (JointState (fun _ : Fin 3 ↦ Bool)))
          (ζ : Policy (Fin 3) (fun _ ↦ Bool) (fun _ ↦ Bool)),
          pathGraphMDP.objective ρ 4000 ζ - pathGraphMDP.objective ρ 4000 ζhat ≤
            (14 / 3 : ℝ) / ((κ : ℝ) + 1) := by
  have hμ : 1 ≤ muProto pathGraphMDP.rBar pathGraphMDP.γ
      (actionMax (V := Fin 3) (fun _ ↦ Bool)) 4000 (1 / 4) :=
    pathGraphMDP_muProto_actionMax_eq_one.ge
  obtain ⟨ζhat, hloc, hgap⟩ := pathGraphMDP.thm_subopt_dist_policy_logb_of_one_le
    pathGraphMDP_rBar_pos pathGraphMDP_γ_lt_four_fifths (by norm_num : (0 : ℝ) < 4000)
    (by norm_num : (0 : ℝ) < 1 / 4) pathGraphMDP_transTVMat_row_le
    pathGraphMDP_transTVMat_col_le hμ κ
  refine ⟨ζhat, hloc, fun ρ ζ ↦ (hgap ρ ζ).trans_eq ?_⟩
  rw [pathGraphMDP_muProto_actionMax_eq_one, Real.rpow_one, pathGraphMDP_rBar, pathGraphMDP_γ]
  norm_num

/-- Concrete instantiation of prototype exact policy iteration convergence and spatial-decay
closure on `pathGraphMDP` at `τ = 4000` starting from `uniformPolicy`. -/
theorem pathGraphMDP_convergence_prototype :
    let ζ₀ : Policy (Fin 3) (fun _ ↦ Bool) (fun _ ↦ Bool) :=
      uniformPolicy (Fin 3) (fun _ ↦ Bool) (fun _ ↦ Bool)
    (∀ m : ℕ, DeltaDecayPolicy pathGraph3 (1 / 2) 1 (7 / 36000)
        (pathGraphMDP.prototypeIter 4000 ζ₀ m)) ∧
      (∀ m : ℕ, IsQDecay pathGraph3 (7 / 3) 1
        (fun r u b ↦ pathGraphMDP.localQFn r 4000 (pathGraphMDP.prototypeIter 4000 ζ₀ m) u b)) ∧
      (∀ m : ℕ, ‖pathGraphMDP.valueFn 4000 (pathGraphMDP.prototypeIter 4000 ζ₀ m) -
          pathGraphMDP.optValue 4000‖ ≤
        (1 / 2 : ℝ) ^ m * ‖pathGraphMDP.valueFn 4000 ζ₀ - pathGraphMDP.optValue 4000‖) := by
  let ζ₀ : Policy (Fin 3) (fun _ ↦ Bool) (fun _ ↦ Bool) :=
    uniformPolicy (Fin 3) (fun _ ↦ Bool) (fun _ ↦ Bool)
  have hμ_eq := pathGraphMDP_muProto_actionMax_eq_one
  have hσ_eq : nuPrimeRep pathGraphMDP.rBar pathGraphMDP.γ /
      ((Fintype.card (Fin 3) : ℝ) * 4000) = 7 / 36000 := by
    rw [pathGraphMDP_nuPrimeRep, Fintype.card_fin]
    norm_num
  have hζ₀ : DeltaDecayPolicy pathGraph3 (1 / 2)
      (muProto pathGraphMDP.rBar pathGraphMDP.γ
        (actionMax (V := Fin 3) (fun _ ↦ Bool)) 4000 (1 / 4))
      (nuPrimeRep pathGraphMDP.rBar pathGraphMDP.γ / ((Fintype.card (Fin 3) : ℝ) * 4000)) ζ₀ := by
    rw [hμ_eq, hσ_eq]
    exact uniformPolicy_mem_deltaDecayPolicy (by norm_num) zero_lt_one (by norm_num)
  obtain ⟨hdec, hQ, hval⟩ := pathGraphMDP.thm_convergence_prototype_logb_of_one_le
    pathGraphMDP_rBar_pos pathGraphMDP_γ_lt_four_fifths (by norm_num : (0 : ℝ) < 4000)
    (by norm_num : (0 : ℝ) < 1 / 4) pathGraphMDP_transTVMat_row_le
    pathGraphMDP_transTVMat_col_le hμ_eq.ge hζ₀
  rw [hμ_eq, hσ_eq] at hdec
  rw [hμ_eq, pathGraphMDP_nuPrimeRep] at hQ
  rw [pathGraphMDP_γ] at hval
  exact ⟨hdec, hQ, hval⟩

/-- Concrete instantiation of the finite-sample $\beta$-hop Localized TD(0) policy-evaluation
guarantee on `pathGraphMDP` at `τ = 4000` for any regularity bound `σ ≥ 0`. -/
theorem pathGraphMDP_beta_hop_policy_evaluation {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ K₂ : ℝ, 1 ≤ K₂ ∧
      ∀ (β : ℕ) {δ : ℝ}, 0 < δ → δ < 1 →
        ∃ T_eval : ℕ,
          ∀ {ζ : Policy (Fin 3) (fun _ ↦ Bool) (fun _ ↦ Bool)},
            IsPolicySigmaRegular σ ζ → IsKappaHopPolicy pathGraph3 β ζ →
            IsQDecay pathGraph3 (7 / 3) 1 (fun r s a ↦ pathGraphMDP.localQFn r 4000 ζ s a) →
            ∀ (T : ℕ), T_eval ≤ T →
              ∀ (ν : Measure (JointState (fun _ : Fin 3 ↦ Bool) ×
                  JointAction (fun _ : Fin 3 ↦ Bool))) [IsProbabilityMeasure ν],
                1 - δ ≤
                  (markovChainLaw ν
                    (Matrix.rowStochastic.toKernel
                      (pathGraphMDP.stateActionRowStochastic ζ))).real
                    {x : ℕ → JointState (fun _ : Fin 3 ↦ Bool) ×
                        JointAction (fun _ : Fin 3 ↦ Bool) |
                      ∀ (i : Fin 3) (s : JointState (fun _ : Fin 3 ↦ Bool))
                        (a : JointAction (fun _ : Fin 3 ↦ Bool)),
                        |pathGraphMDP.localQFn i 4000 ζ s a -
                            pathGraphMDP.betaHopTD β i 4000 ζ
                              (betaHopTDStepSizeSeq K₂ (4 / pathGraphMDP.xiMix σ β) T)
                              x T (betaHopProj pathGraph3 (fun _ ↦ Bool) (fun _ ↦ Bool) β i
                                (s, a))| ≤
                          (28 / 3 : ℝ) / ((β : ℝ) + 1)} := by
  obtain ⟨K₂, hK₂, heval⟩ := pathGraphMDP.thm_beta_hop_policy_evaluation
    pathGraphMDP_hasExplorativeBasePolicy hσ (by norm_num : (0 : ℝ) ≤ 4000)
  refine ⟨K₂, hK₂, fun β {δ} hδ0 hδ1 ↦ ?_⟩
  obtain ⟨T_eval, hT_eval⟩ := heval β (ν' := 7 / 3) (μ := 1) (by norm_num) hδ0 hδ1
  refine ⟨T_eval, fun {ζ} hreg hloc hQ T hT ν _ ↦ ?_⟩
  have hstep : 2 / ((1 - pathGraphMDP.γ) * pathGraphMDP.xiMix σ β) =
      4 / pathGraphMDP.xiMix σ β := by
    rw [pathGraphMDP_γ]
    ring
  have herr : (2 * (7 / 3 : ℝ) / (1 - pathGraphMDP.γ)) / ((β : ℝ) + 1) ^ (1 : ℝ) =
      (28 / 3 : ℝ) / ((β : ℝ) + 1) := by
    rw [pathGraphMDP_γ, Real.rpow_one]
    norm_num
  simpa only [hstep, herr] using hT_eval hreg hloc hQ T hT ν

/-- `muLPI` evaluated on `pathGraphMDP` at `τ = 4000` and `cBound = 1 / 4` equals `1`. -/
lemma pathGraphMDP_muLPI_eq_one :
    muLPI pathGraphMDP.rBar pathGraphMDP.γ
      (actionMax (V := Fin 3) (fun _ ↦ Bool)) 4000 (1 / 4) = 1 := by
  rw [muLPI_def]
  exact pathGraphMDP_muSVI_eq_one

/-- Explicit truncation radius `lpiBeta pathGraph3 1 1 (28 / 3) (7 / 3)` equals `24`. -/
lemma pathGraph3_lpiBeta_eq :
    lpiBeta pathGraph3 1 1 (28 / 3) (7 / 3) = 24 := by
  rw [lpiBeta_def, pathGraph3_maxNhdSize_one]
  have hval : ((((1 : ℕ) : ℝ) + 1) / 2) *
      (2 * ((3 : ℕ) : ℝ) * (28 / 3 : ℝ) / (7 / 3 : ℝ)) ^ (1 / (1 : ℝ)) = (24 : ℕ) := by
    norm_num
  rw [hval, Nat.ceil_natCast]
  decide

private lemma pathGraphMDP_svi_tau_strict :
    40 * nuPrimeRep pathGraphMDP.rBar pathGraphMDP.γ *
      (actionMax (V := Fin 3) (fun _ ↦ Bool) : ℝ) ^ 2 * Real.exp 1 < 4000 := by
  rw [pathGraphMDP_nuPrimeRep, pathGraphMDP_actionMax]
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  push_cast
  linarith

/-- Concrete joint instantiation of `thm_convergence_svi_logb` and
`exists_isExactPolicyEval_betaHopTD` on `pathGraphMDP` at `τ = 4000`, `cBound = 1 / 4`, `κ = 1`,
`β = lpiBeta pathGraph3 1 1 (28 / 3) (7 / 3) = 24`, and `p_max = 0`. -/
theorem pathGraphMDP_convergence_svi
    (ρ : PMF (JointState (fun _ : Fin 3 ↦ Bool)))
    (s₀ : JointState (fun _ : Fin 3 ↦ Bool)) (a₀ : JointAction (fun _ : Fin 3 ↦ Bool)) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 1 ≤ K₂ ∧
      ∀ {M_epochs : ℕ} {δ : ℝ} {T : ℕ},
        1 ≤ M_epochs → 0 < δ → δ < 1 →
        pathGraphMDP.betaHopTDEvalBound K₁ K₂ (pathGraphMDP.xiMix (7 / 18000) 24)
            24 4000 (7 / 3) 1 (δ / (M_epochs : ℝ)) ≤ T →
        let pe := pathGraphMDP.betaHopTDSubroutine K₂ (7 / 18000) 4000
        let err := (1 / 2 : ℝ) ^ M_epochs *
            ‖pathGraphMDP.valueFn 4000 (uniformPolicy (Fin 3) (fun _ ↦ Bool) (fun _ ↦ Bool)) -
              pathGraphMDP.optValue 4000‖ + 112
        1 - δ ≤ (pathGraphMDP.lpiTracePMF ρ pe 24 1 s₀ a₀ 4000 (1 / 4000) 0 T
            M_epochs).toMeasure.real
          {tr : EpochTraces (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 3 ↦ Bool) T M_epochs |
            let ζ_M := lpiPolicy pathGraph3 pe 24 1 s₀ a₀ 4000 (1 / 4000) 0 T M_epochs tr
            IsKappaHopPolicy pathGraph3 1 ζ_M ∧
              IsPolicySigmaRegular (7 / 18000) ζ_M ∧
              IsQDecay pathGraph3 (7 / 3) 1 (fun j u b ↦ pathGraphMDP.localQFn j 4000 ζ_M u b) ∧
              ‖pathGraphMDP.valueFn 4000 ζ_M - pathGraphMDP.optValue 4000‖ ≤ err ∧
              ∀ ζ : Policy (Fin 3) (fun _ ↦ Bool) (fun _ ↦ Bool),
                pathGraphMDP.objective ρ 4000 ζ - pathGraphMDP.objective ρ 4000 ζ_M ≤ err} := by
  have hμ_eq := pathGraphMDP_muLPI_eq_one
  have hν'_eq := pathGraphMDP_nuPrimeRep
  have hσ_eq : 2 * nuPrimeRep pathGraphMDP.rBar pathGraphMDP.γ /
      ((Fintype.card (Fin 3) : ℝ) * 4000) = 7 / 18000 := by
    rw [hν'_eq, Fintype.card_fin]
    norm_num
  obtain ⟨K₁, hK₁, K₂, hK₂, hexact⟩ := pathGraphMDP.exists_isExactPolicyEval_betaHopTD
    pathGraphMDP_hasExplorativeBasePolicy (by norm_num : (0 : ℝ) ≤ 7 / 18000)
    (by norm_num : (0 : ℝ) ≤ 4000)
  have hpe_base := hexact (by norm_num : (0 : ℝ) < 7 / 3) 1
  have hpe : pathGraphMDP.IsExactPolicyEval 4000
      (2 * nuPrimeRep pathGraphMDP.rBar pathGraphMDP.γ / ((Fintype.card (Fin 3) : ℝ) * 4000))
      (nuPrimeRep pathGraphMDP.rBar pathGraphMDP.γ)
      (muLPI pathGraphMDP.rBar pathGraphMDP.γ
        (actionMax (V := Fin 3) (fun _ ↦ Bool)) 4000 (1 / 4))
      (pathGraphMDP.betaHopTDSubroutine K₂ (7 / 18000) 4000)
      (fun _ ↦ 2 * (7 / 3 : ℝ) / (1 - pathGraphMDP.γ))
      (fun δ' β ↦ pathGraphMDP.betaHopTDEvalBound K₁ K₂
        (pathGraphMDP.xiMix (7 / 18000) β) β 4000 (7 / 3) 1 δ') := by
    rwa [hσ_eq, hν'_eq, hμ_eq]
  refine ⟨K₁, hK₁, K₂, hK₂, fun {M_epochs δ T} hM hδ0 hδ1 hT ↦ ?_⟩
  have hβ_pow : ((((1 : ℕ) : ℝ) + 1) / 2) ^
      muLPI pathGraphMDP.rBar pathGraphMDP.γ
        (actionMax (V := Fin 3) (fun _ ↦ Bool)) 4000 (1 / 4) *
      (2 * (maxNhdSize pathGraph3 1 : ℝ) * (2 * (7 / 3 : ℝ) / (1 - pathGraphMDP.γ)) /
        nuPrimeRep pathGraphMDP.rBar pathGraphMDP.γ) ≤
      (((24 : ℕ) : ℝ) + 1) ^
        muLPI pathGraphMDP.rBar pathGraphMDP.γ
          (actionMax (V := Fin 3) (fun _ ↦ Bool)) 4000 (1 / 4) := by
    rw [hμ_eq, hν'_eq, pathGraph3_maxNhdSize_one, pathGraphMDP_γ, Real.rpow_one, Real.rpow_one]
    norm_num
  have hp_max : -Real.logb 2
      ((4 + (2 * (7 / 3 : ℝ) / (1 - pathGraphMDP.γ)) /
        ((2 : ℝ) ^ muLPI pathGraphMDP.rBar pathGraphMDP.γ
            (actionMax (V := Fin 3) (fun _ ↦ Bool)) 4000 (1 / 4) *
          nuPrimeRep pathGraphMDP.rBar pathGraphMDP.γ)) /
        (3 * (((1 : ℕ) : ℝ) / 2 + 1) ^
          muLPI pathGraphMDP.rBar pathGraphMDP.γ
            (actionMax (V := Fin 3) (fun _ ↦ Bool)) 4000 (1 / 4))) ≤
      ((0 : ℕ) : ℝ) + 1 := by
    rw [hμ_eq, hν'_eq, pathGraphMDP_γ, Real.rpow_one, Real.rpow_one]
    have hval : (4 + 2 * (7 / 3 : ℝ) / (1 - 1 / 2) / (2 * (7 / 3))) /
        (3 * (↑(1 : ℕ) / 2 + 1)) = 4 / 3 := by norm_num
    rw [hval]
    have hpos : 0 < Real.logb 2 (4 / 3 : ℝ) := Real.logb_pos one_lt_two (by norm_num)
    push_cast
    linarith
  have hconv := pathGraphMDP.thm_convergence_svi_logb pathGraphMDP_rBar_pos
    pathGraphMDP_γ_lt_four_fifths (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) pathGraphMDP_transTVMat_row_le
    pathGraphMDP_transTVMat_col_le pathGraphMDP_svi_tau_strict ρ
    (pathGraphMDP.betaHopTDSubroutine K₂ (7 / 18000) 4000) 24 1 le_rfl (by norm_num)
    s₀ a₀ hM hδ0 hδ1 hpe hβ_pow hp_max hT
  dsimp only at hconv ⊢
  rw [hσ_eq, hμ_eq, hν'_eq, pathGraphMDP_γ, Real.rpow_one, Real.rpow_one] at hconv
  have herr_eq : (3 * (7 / 3 : ℝ) / (1 - 1 / 2) ^ 2) *
      (4 + 2 * (7 / 3) / (1 - 1 / 2) / (2 * (7 / 3))) / (↑(1 : ℕ) / 2 + 1) = 112 := by
    norm_num
  simpa only [herr_eq] using hconv

/-- Concrete joint instantiation of `cor_convergence_with_localized_td_logb` on `pathGraphMDP` at
`τ = 4000` and `cBound = 1 / 4`. -/
theorem pathGraphMDP_cor_convergence_with_localized_td
    (ρ : PMF (JointState (fun _ : Fin 3 ↦ Bool)))
    (s₀ : JointState (fun _ : Fin 3 ↦ Bool)) (a₀ : JointAction (fun _ : Fin 3 ↦ Bool))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 1 ≤ K₂ ∧
      ∃ C_M C_κ C_β C_sample : ℝ,
        0 < C_M ∧ 0 < C_κ ∧ 0 < C_β ∧ 0 < C_sample ∧
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
          ∃ κ β p_max M_epochs T : ℕ,
            1 ≤ κ ∧ κ ≤ β ∧ 1 ≤ M_epochs ∧
            (M_epochs : ℝ) ≤ C_M * Real.log (1 / ε) ∧
            ((κ : ℝ) + 1) ≤ C_κ / ε ∧
            ((β : ℝ) + 1) ≤ C_β * (maxNhdSize pathGraph3 κ : ℝ) / ε ∧
            T = pathGraphMDP.betaHopTDEvalBound K₁ K₂ (pathGraphMDP.xiMix (7 / 18000) β)
              β 4000 (7 / 3) 1 (δ / (M_epochs : ℝ)) ∧
            1 - δ ≤ (pathGraphMDP.lpiTracePMF ρ
                (pathGraphMDP.betaHopTDSubroutine K₂ (7 / 18000) 4000)
                β κ s₀ a₀ 4000 (1 / 4000) p_max T M_epochs).toMeasure.real
              {tr : EpochTraces (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 3 ↦ Bool) T M_epochs |
                let ζ_M := lpiPolicy pathGraph3
                  (pathGraphMDP.betaHopTDSubroutine K₂ (7 / 18000) 4000)
                  β κ s₀ a₀ 4000 (1 / 4000) p_max T M_epochs tr
                IsKappaHopPolicy pathGraph3 κ ζ_M ∧
                  IsPolicySigmaRegular (7 / 18000) ζ_M ∧
                  IsQDecay pathGraph3 (7 / 3) 1
                    (fun j u b ↦ pathGraphMDP.localQFn j 4000 ζ_M u b) ∧
                  ‖pathGraphMDP.valueFn 4000 ζ_M - pathGraphMDP.optValue 4000‖ ≤ ε ∧
                  ∀ ζ : Policy (Fin 3) (fun _ ↦ Bool) (fun _ ↦ Bool),
                    pathGraphMDP.objective ρ 4000 ζ - pathGraphMDP.objective ρ 4000 ζ_M ≤ ε} ∧
            (M_epochs : ℝ) * ((T : ℝ) + 1) ≤
              C_sample * (((maxNhdSize pathGraph3 κ : ℝ) ^ 2 * Real.log (1 / ε) *
                (Real.log ((maxNhdSize pathGraph3 κ : ℝ) /
                  (ε * pathGraphMDP.xiMix (7 / 18000) β))) ^ 2) /
                (ε ^ 2 * (pathGraphMDP.xiMix (7 / 18000) β) ^ 2)) := by
  have hμ_eq := pathGraphMDP_muLPI_eq_one
  have hν'_eq := pathGraphMDP_nuPrimeRep
  have hσ_eq : 2 * nuPrimeRep pathGraphMDP.rBar pathGraphMDP.γ /
      ((Fintype.card (Fin 3) : ℝ) * 4000) = 7 / 18000 := by
    rw [hν'_eq, Fintype.card_fin]
    norm_num
  have hcor := pathGraphMDP.cor_convergence_with_localized_td_logb
    pathGraphMDP_hasExplorativeBasePolicy pathGraphMDP_rBar_pos pathGraphMDP_γ_lt_four_fifths
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    pathGraphMDP_transTVMat_row_le pathGraphMDP_transTVMat_col_le pathGraphMDP_svi_tau_strict
    ρ s₀ a₀ hδ0 hδ1
  dsimp only at hcor
  rw [hσ_eq, hμ_eq, hν'_eq] at hcor
  simpa only [Real.rpow_one] using hcor

end JointInstantiations

end Papers.arxiv_2211_17116
