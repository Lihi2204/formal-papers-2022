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

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Combinatorics.SimpleGraph.Metric

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Networked Multi-Agent MDP, Value Functions, and Series Representations

This module formalizes the networked multi-agent Markov decision process (MARL) model, product
policies, global and local entropy-regularized value and $Q$-functions, their additive
decompositions, and their infinite-horizon discounted series formulas.

## Main declarations

* `Papers.arxiv_2211_17116.JointState`, `Papers.arxiv_2211_17116.JointAction`,
  `Papers.arxiv_2211_17116.Policy`, `Papers.arxiv_2211_17116.NetworkMDP`:
  networked multi-agent MDP on a graph `G : SimpleGraph V` with locally factored transitions and
  bounded nonnegative local rewards.
* `Papers.arxiv_2211_17116.jointPolicyDist`, `Papers.arxiv_2211_17116.NetworkMDP.globalTrans`,
  `Papers.arxiv_2211_17116.NetworkMDP.globalReward`,
  `Papers.arxiv_2211_17116.NetworkMDP.inducedTrans`: product policy distributions, global
  factored transitions, averaged stage rewards, and policy-induced Markov transitions.
* `Papers.arxiv_2211_17116.NetworkMDP.valueFn`,
  `Papers.arxiv_2211_17116.NetworkMDP.localValueFn`,
  `Papers.arxiv_2211_17116.NetworkMDP.qFn`, `Papers.arxiv_2211_17116.NetworkMDP.localQFn`,
  `Papers.arxiv_2211_17116.NetworkMDP.objective`: global and local entropy-regularized value and
  $Q$-functions together with their additive decomposition and infinite-horizon series formulas.

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`):

* Section 2.1 (, eq. `\eqref{eq:transition_factor}`): `NetworkMDP`,
  `jointPolicyDist`, `NetworkMDP.globalTrans`, `NetworkMDP.inducedTrans`.
* Section 2.2 (, eqs. `\eqref{eq:value_func}`–
  `\eqref{eq:local_q_func}`): `NetworkMDP.valueFn`, `NetworkMDP.localValueFn`,
  `NetworkMDP.qFn`, `NetworkMDP.localQFn`, `NetworkMDP.valueFn_eq_avg_localValueFn`,
  `NetworkMDP.qFn_eq_avg_localQFn`, `NetworkMDP.objective`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Finset ProbabilityTheory InformationTheory

namespace Papers.arxiv_2211_17116

section ProductAliases

/-- Global joint state space $\mathcal{S} = \prod_{i \in V} \mathcal{S}_i$. -/
abbrev JointState {V : Type*} (S : V → Type*) : Type _ :=
  ∀ i : V, S i

/-- Global joint action space $\mathcal{A} = \prod_{i \in V} \mathcal{A}_i$. -/
abbrev JointAction {V : Type*} (A : V → Type*) : Type _ :=
  ∀ i : V, A i

/-- Decentralized product policy space assigning each agent $i$ a distribution over $\mathcal{A}_i$
conditioned on the global state $s \in \mathcal{S}$. -/
abbrev Policy (V : Type*) (S A : V → Type*) : Type _ :=
  ∀ i : V, JointState S → PMF (A i)

/-- Joint product action distribution $\zeta(\cdot \mid s) = \prod_{i \in V} \zeta_i(\cdot \mid s)$
at a state $s$. -/
noncomputable def jointPolicyDist {V : Type*} [Fintype V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (ζ : Policy V S A) (s : JointState S) : PMF (JointAction A) :=
  prodPMF (fun i ↦ ζ i s)

/-- Definitional unfolding of `jointPolicyDist`. -/
lemma jointPolicyDist_def {V : Type*} [Fintype V] {S A : V → Type*} [∀ i, Fintype (A i)]
    (ζ : Policy V S A) (s : JointState S) :
    jointPolicyDist ζ s = prodPMF (fun i ↦ ζ i s) :=
  rfl

/-- Pointwise evaluation of `jointPolicyDist`. -/
@[simp, grind =]
lemma jointPolicyDist_apply {V : Type*} [Fintype V] {S A : V → Type*} [∀ i, Fintype (A i)]
    (ζ : Policy V S A) (s : JointState S) (a : JointAction A) :
    jointPolicyDist ζ s a = ∏ i : V, ζ i s (a i) :=
  prodPMF_apply (fun i ↦ ζ i s) a

/-- Real-valued probability evaluation of `jointPolicyDist`. -/
@[grind =]
lemma toReal_jointPolicyDist_apply {V : Type*} [Fintype V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (ζ : Policy V S A) (s : JointState S) (a : JointAction A) :
    (jointPolicyDist ζ s a).toReal = ∏ i : V, (ζ i s (a i)).toReal := by
  rw [jointPolicyDist_def, toReal_prodPMF_apply]

end ProductAliases

section EntropyHelpers

private lemma negMulLog_prod_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (x : V → ℝ) :
    Real.negMulLog (∏ i : V, x i) =
      ∑ i : V, Real.negMulLog (x i) * ∏ j : {j : V // j ≠ i}, x j.1 := by
  by_cases hx : ∀ i : V, x i ≠ 0
  · have hprod_ne : (∏ i : V, x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i
    have hlog : Real.log (∏ i : V, x i) = ∑ i : V, Real.log (x i) :=
      Real.log_prod (fun i _ ↦ hx i)
    simp only [Real.negMulLog_def]
    rw [show -(∏ i : V, x i) * Real.log (∏ i : V, x i) =
        ∑ i : V, -(∏ j : V, x j) * Real.log (x i) by
      rw [hlog, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [neg_mul]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : ∏ k : V, x k = x i * ∏ j : {j : V // j ≠ i}, x j.1 := by
      rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)]
      congr 1
      exact Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (by simp) x
    rw [hsplit]
    ring
  · push Not at hx
    obtain ⟨k, hk⟩ := hx
    have hprod0 : ∏ i : V, x i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) hk
    rw [hprod0, Real.negMulLog_zero]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne i k with rfl | hik
    · simp [hk]
    · have hother0 : ∏ j : {j : V // j ≠ i}, x j.1 = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨k, hik.symm⟩) hk
      simp [hother0]

/-- Additivity of real-valued Shannon entropy across independent finite product PMFs:
$H(\prod_{i \in V} p_i) = \sum_{i \in V} H(p_i)$. -/
theorem pmfShannonEntropyReal_prodPMF {V : Type*} [Fintype V] [DecidableEq V] {A : V → Type*}
    [∀ i, Fintype (A i)] (p : ∀ i : V, PMF (A i)) :
    pmfShannonEntropyReal (prodPMF p) = ∑ i : V, pmfShannonEntropyReal (p i) := by
  simp only [pmfShannonEntropyReal_def]
  have hterm : ∀ a : ∀ i, A i,
      Real.negMulLog ((prodPMF p a).toReal) =
        ∑ i : V, Real.negMulLog ((p i (a i)).toReal) *
          otherTypeDist (fun j ↦ (p j).toProbDist) i (restrictOther i a) := by
    intro a
    rw [toReal_prodPMF_apply, negMulLog_prod_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_typeProfile_eq_sum_otherTypes i]
  have hinner : ∀ a_i : A i,
      (∑ ao : OtherTypes A i,
        Real.negMulLog ((p i ((extendProfile i a_i ao) i)).toReal) *
          otherTypeDist (fun j ↦ (p j).toProbDist) i
            (restrictOther i (extendProfile i a_i ao))) =
      Real.negMulLog ((p i a_i).toReal) := by
    intro a_i
    simp_rw [extendProfile_self, restrictOther_extendProfile, ← Finset.mul_sum]
    rw [sum_otherTypeDist (fun j ↦ (p j).isProbDist_toProbDist) i, mul_one]
  simp_rw [hinner]

/-- Sum of `-p(x) log p(x)` over a finite type equals `pmfShannonEntropyReal p`. -/
lemma sum_neg_toReal_mul_log_eq_shannon {α : Type*} [Fintype α] (p : PMF α) :
    ∑ x : α, -(p x).toReal * Real.log (p x).toReal = pmfShannonEntropyReal p := by
  rw [pmfShannonEntropyReal_def]
  simp only [Real.negMulLog_def]

/-- Maximum action-space cardinality $\actionmax = \max_{i \in V} |\mathcal{A}_i|$ of a networked
agent family. -/
def actionMax {V : Type*} [Fintype V] [Nonempty V] (A : V → Type*) [∀ i, Fintype (A i)] : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : V ↦ Fintype.card (A i))

/-- Definitional unfolding of `actionMax`. -/
lemma actionMax_def {V : Type*} [Fintype V] [Nonempty V] (A : V → Type*) [∀ i, Fintype (A i)] :
    actionMax A = Finset.univ.sup' Finset.univ_nonempty (fun i : V ↦ Fintype.card (A i)) :=
  rfl

/-- Each agent's action-space cardinality is bounded above by `actionMax A`. -/
lemma card_le_actionMax {V : Type*} [Fintype V] [Nonempty V] (A : V → Type*)
    [∀ i, Fintype (A i)] (i : V) : Fintype.card (A i) ≤ actionMax A :=
  Finset.le_sup' (fun j : V ↦ Fintype.card (A j)) (Finset.mem_univ i)

/-- If every local action space is nonempty, `actionMax A` is strictly positive. -/
lemma actionMax_pos {V : Type*} [Fintype V] [Nonempty V] (A : V → Type*)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] : 0 < actionMax A :=
  lt_of_lt_of_le Fintype.card_pos (card_le_actionMax A (Classical.arbitrary V))

end EntropyHelpers

section ChainPowers

/-- $t$-step state distribution starting from `x` under transition kernel `K : α → PMF α`. -/
noncomputable def pmfStepPow {α : Type*} (K : α → PMF α) : ℕ → α → PMF α
  | 0, x => PMF.pure x
  | t + 1, x => (pmfStepPow K t x).bind K

@[simp]
lemma pmfStepPow_zero {α : Type*} (K : α → PMF α) (x : α) : pmfStepPow K 0 x = PMF.pure x := rfl

lemma pmfStepPow_succ {α : Type*} (K : α → PMF α) (t : ℕ) (x : α) :
    pmfStepPow K (t + 1) x = (pmfStepPow K t x).bind K := rfl

lemma pmfStepPow_succ' {α : Type*} (K : α → PMF α) (t : ℕ) (x : α) :
    pmfStepPow K (t + 1) x = (K x).bind (pmfStepPow K t) := by
  induction t generalizing x with
  | zero =>
    rw [pmfStepPow_succ, pmfStepPow_zero, PMF.pure_bind]
    exact (PMF.bind_pure (K x)).symm
  | succ t ih =>
    rw [pmfStepPow_succ, ih, PMF.bind_bind]
    rfl

lemma sum_pmfStepPow_succ' {α : Type*} [Fintype α] (K : α → PMF α) (t : ℕ) (f : α → ℝ) (x : α) :
    (∑ y : α, (pmfStepPow K (t + 1) x y).toReal * f y) =
      ∑ x' : α, (K x x').toReal * ∑ y : α, (pmfStepPow K t x' y).toReal * f y := by
  rw [pmfStepPow_succ']
  simp_rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x' _ ↦ ENNReal.mul_ne_top ((K x).apply_ne_top _)
      ((pmfStepPow K t x').apply_ne_top _),
    ENNReal.toReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Action-independent single-step transition kernel lifting `K : α → PMF α` to `α → Unit → PMF α`.
-/
def unitStepP {α : Type*} (K : α → PMF α) : α → Unit → PMF α := fun x _ ↦ K x

/-- Definitional unfolding of `unitStepP`. -/
lemma unitStepP_def {α : Type*} (K : α → PMF α) (x : α) (u : Unit) :
    unitStepP K x u = K x :=
  rfl

/-- Action-independent reward lifting `r : α → ℝ` to `α → Unit → ℝ`. -/
def unitStepR {α : Type*} (r : α → ℝ) : α → Unit → ℝ := fun x _ ↦ r x

/-- Definitional unfolding of `unitStepR`. -/
lemma unitStepR_def {α : Type*} (r : α → ℝ) (x : α) (u : Unit) :
    unitStepR r x u = r x :=
  rfl

lemma policyValue_unit_eq_tsum {α : Type*} [Fintype α] (K : α → PMF α) (r : α → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (x : α) :
    policyValue (unitStepP K) (unitStepR r) hγ₀ hγ₁ (fun _ ↦ ()) x =
      ∑' t : ℕ, γ ^ t * ∑ y : α, (pmfStepPow K t x y).toReal * r y := by
  set T := policyBellmanOp (unitStepP K) (unitStepR r) γ (fun _ ↦ ())
  set v := policyValue (unitStepP K) (unitStepR r) hγ₀ hγ₁ (fun _ ↦ ())
  have hiter : ∀ N : ℕ, ∀ x₀ : α,
      (T^[N] 0) x₀ =
        ∑ t ∈ Finset.range N, γ ^ t * ∑ y : α, (pmfStepPow K t x₀ y).toReal * r y := by
    intro N
    induction N with
    | zero => intro x₀; simp
    | succ N ih =>
      intro x₀
      rw [Function.iterate_succ_apply', Finset.sum_range_succ']
      rw [show T (T^[N] 0) x₀ =
          policyBellmanOp (unitStepP K) (unitStepR r) γ (fun _ ↦ ()) (T^[N] 0) x₀ from rfl,
        policyBellmanOp_apply, bellmanActionVal_def, unitStepP_def, unitStepR_def]
      have h0 : γ ^ 0 * ∑ y : α, (pmfStepPow K 0 x₀ y).toReal * r y = r x₀ := by
        classical
        simp [pmfStepPow_zero, PMF.pure_apply, apply_ite ENNReal.toReal]
      rw [h0, add_comm]
      congr 1
      calc γ * ∑ y : α, (K x₀ y).toReal * (T^[N] 0) y
          = γ * ∑ y : α, (K x₀ y).toReal *
              ∑ t ∈ Finset.range N, γ ^ t * ∑ z : α, (pmfStepPow K t y z).toReal * r z := by
            simp_rw [ih]
        _ = ∑ y : α, ∑ t ∈ Finset.range N,
              γ * ((K x₀ y).toReal * (γ ^ t * ∑ z : α, (pmfStepPow K t y z).toReal * r z)) := by
            simp_rw [Finset.mul_sum]
        _ = ∑ t ∈ Finset.range N,
              γ ^ (t + 1) * ∑ z : α, (pmfStepPow K (t + 1) x₀ z).toReal * r z := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [sum_pmfStepPow_succ' K t r x₀, pow_succ', mul_assoc, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y : α, |r y| ≤ M :=
    ⟨∑ y : α, |r y|, fun y ↦ Finset.single_le_sum (fun z _ ↦ abs_nonneg (r z)) (Finset.mem_univ y)⟩
  have hs_bound : ∀ t : ℕ, ‖γ ^ t * ∑ y : α, (pmfStepPow K t x y).toReal * r y‖ ≤
      M * γ ^ t := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
    have hsum_le : |∑ y : α, (pmfStepPow K t x y).toReal * r y| ≤ M := by
      calc |∑ y : α, (pmfStepPow K t x y).toReal * r y|
          ≤ ∑ y : α, |(pmfStepPow K t x y).toReal * r y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : α, (pmfStepPow K t x y).toReal * |r y| :=
            Finset.sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ∑ y : α, (pmfStepPow K t x y).toReal * M :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hM y) ENNReal.toReal_nonneg
        _ = M := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    calc γ ^ t * |∑ y : α, (pmfStepPow K t x y).toReal * r y|
        ≤ γ ^ t * M := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hγ₀ t)
      _ = M * γ ^ t := mul_comm _ _
  have hsumm : Summable (fun t : ℕ ↦ γ ^ t * ∑ y : α, (pmfStepPow K t x y).toReal * r y) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left M) hs_bound
  have htend_iter : Filter.Tendsto (fun N : ℕ ↦ (T^[N] 0) x) Filter.atTop (nhds (v x)) := by
    change Filter.Tendsto
      (fun N : ℕ ↦ ((policyBellmanOp (unitStepP K) (unitStepR r) γ (fun _ ↦ ()))^[N] 0) x)
      Filter.atTop (nhds (policyValue (unitStepP K) (unitStepR r) hγ₀ hγ₁ (fun _ ↦ ()) x))
    rw [policyValue_def]
    exact ((continuous_apply x).tendsto _).comp
      ((contractingWith_policyBellmanOp (unitStepP K) (unitStepR r)
        hγ₀ hγ₁ (fun _ ↦ ())).tendsto_iterate_fixedPoint 0)
  have htend_sum : Filter.Tendsto (fun N : ℕ ↦ (T^[N] 0) x) Filter.atTop
      (nhds (∑' t : ℕ, γ ^ t * ∑ y : α, (pmfStepPow K t x y).toReal * r y)) := by
    simpa only [hiter] using hsumm.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique htend_iter htend_sum

end ChainPowers

/-! ### Networked Multi-Agent Markov Decision Process -/

/-- Closed 1-hop neighborhood $\mathcal{N}_i = \{i\} \cup \{j \in V \mid (i, j) \in E\}$ of node
$i$ in graph `G`. -/
public abbrev closedNhd {V : Type*} (G : SimpleGraph V) (i : V) : Set V :=
  G.closedNeighborSet i

/-- Definitional unfolding of `closedNhd`. -/
lemma closedNhd_def {V : Type*} (G : SimpleGraph V) (i : V) :
    closedNhd G i = {j : V | G.Adj i j ∨ j = i} := by
  ext j
  simp only [SimpleGraph.closedNeighborSet_def, Set.mem_insert_iff, SimpleGraph.mem_neighborSet,
    Set.mem_ofPred_eq, or_comm]

/-- Membership characterization for `closedNhd`. -/
@[grind =]
lemma mem_closedNhd {V : Type*} (G : SimpleGraph V) {i j : V} :
    j ∈ closedNhd G i ↔ G.Adj i j ∨ j = i := by
  simp only [SimpleGraph.closedNeighborSet_def, Set.mem_insert_iff, SimpleGraph.mem_neighborSet,
    or_comm]

/-- Every vertex belongs to its own closed 1-hop neighborhood. -/
lemma self_mem_closedNhd {V : Type*} (G : SimpleGraph V) (i : V) : i ∈ closedNhd G i := by
  simp only [SimpleGraph.closedNeighborSet_def, Set.mem_insert_iff, true_or]

/-- Symmetry of closed 1-hop neighborhoods: `j ∈ closedNhd G i ↔ i ∈ closedNhd G j`. -/
lemma mem_closedNhd_comm {V : Type*} (G : SimpleGraph V) {i j : V} :
    j ∈ closedNhd G i ↔ i ∈ closedNhd G j := by
  simp only [SimpleGraph.closedNeighborSet_def, Set.mem_insert_iff, SimpleGraph.mem_neighborSet,
    G.adj_comm, eq_comm]

/-- A networked multi-agent Markov decision process on an undirected graph `G : SimpleGraph V`
with local state/action spaces `(S i, A i)`, locally factored transitions depending only on
`closedNhd G i`, nonnegative bounded local rewards in `[0, rBar]`, and discount factor
`γ ∈ [0, 1)`. -/
@[ext]
structure NetworkMDP (V : Type*) (G : SimpleGraph V) (S A : V → Type*) where
  /-- Local state transition kernel `P_i(s_i' | s_{N_i}, a_i)`. -/
  trans : ∀ i : V, JointState S → A i → PMF (S i)
  /-- Locality of `trans i`: dependence on global state is restricted to `closedNhd G i`. -/
  trans_local : ∀ i (s s' : JointState S) (a : A i),
    (∀ j ∈ closedNhd G i, s j = s' j) → trans i s a = trans i s' a
  /-- Local stage reward `r_i(s_i, a_i)`. -/
  reward : ∀ i : V, S i → A i → ℝ
  /-- Upper bound `\bar{r}` on all local rewards. -/
  rBar : ℝ
  /-- Nonnegativity of local rewards. -/
  reward_nonneg : ∀ i s a, 0 ≤ reward i s a
  /-- Uniform upper bound `r_i(s_i, a_i) ≤ rBar`. -/
  reward_le : ∀ i s a, reward i s a ≤ rBar
  /-- Discount factor `γ`. -/
  γ : ℝ
  /-- Nonnegativity `0 ≤ γ`. -/
  γ_nonneg : 0 ≤ γ
  /-- Strict contractivity `γ < 1`. -/
  γ_lt_one : γ < 1

namespace NetworkMDP

section BasicOps
variable {V : Type*} {G : SimpleGraph V} {S A : V → Type*} (M : NetworkMDP V G S A)

/-- Nonnegativity of the reward upper bound `M.rBar` when `V` and each `(S i, A i)` are nonempty. -/
lemma rBar_nonneg [Nonempty V] [∀ i, Nonempty (S i)] [∀ i, Nonempty (A i)] : 0 ≤ M.rBar := by
  let i := Classical.arbitrary V
  exact (M.reward_nonneg i (Classical.arbitrary (S i)) (Classical.arbitrary (A i))).trans
    (M.reward_le i _ _)

/-- Factorized global transition probability
$P(s' \mid s, a) = \prod_{i \in V} P_i(s'_i \mid s_{\mathcal{N}_i}, a_i)$. -/
noncomputable def globalTrans [Fintype V] [∀ i, Fintype (S i)]
    (s : JointState S) (a : JointAction A) : PMF (JointState S) :=
  prodPMF (fun i ↦ M.trans i s (a i))

/-- Definitional unfolding of `NetworkMDP.globalTrans`. -/
lemma globalTrans_def [Fintype V] [∀ i, Fintype (S i)]
    (s : JointState S) (a : JointAction A) :
    M.globalTrans s a = prodPMF (fun i ↦ M.trans i s (a i)) :=
  rfl

/-- Pointwise evaluation of `NetworkMDP.globalTrans`. -/
@[simp, grind =]
lemma globalTrans_apply [Fintype V] [∀ i, Fintype (S i)]
    (s : JointState S) (a : JointAction A) (s' : JointState S) :
    M.globalTrans s a s' = ∏ i : V, M.trans i s (a i) (s' i) :=
  prodPMF_apply (fun i ↦ M.trans i s (a i)) s'

/-- Real-valued probability evaluation of `NetworkMDP.globalTrans`. -/
@[grind =]
lemma toReal_globalTrans_apply [Fintype V] [∀ i, Fintype (S i)]
    (s : JointState S) (a : JointAction A) (s' : JointState S) :
    (M.globalTrans s a s').toReal = ∏ i : V, (M.trans i s (a i) (s' i)).toReal :=
  toReal_prodPMF_apply (fun i ↦ M.trans i s (a i)) s'

/-- Network-averaged stage reward $r(s, a) = \frac{1}{n} \sum_{i \in V} r_i(s_i, a_i)$. -/
noncomputable def globalReward [Fintype V] (s : JointState S) (a : JointAction A) : ℝ :=
  (∑ i : V, M.reward i (s i) (a i)) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `NetworkMDP.globalReward`. -/
lemma globalReward_def [Fintype V] (s : JointState S) (a : JointAction A) :
    M.globalReward s a = (∑ i : V, M.reward i (s i) (a i)) / (Fintype.card V : ℝ) :=
  rfl

/-- Nonnegativity of `M.globalReward`. -/
lemma globalReward_nonneg [Fintype V] (s : JointState S) (a : JointAction A) :
    0 ≤ M.globalReward s a :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ M.reward_nonneg i (s i) (a i)) (Nat.cast_nonneg _)

/-- Upper bound `M.globalReward s a ≤ M.rBar` when `V` is nonempty. -/
lemma globalReward_le [Fintype V] [Nonempty V] (s : JointState S) (a : JointAction A) :
    M.globalReward s a ≤ M.rBar := by
  have hnpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [globalReward_def, div_le_iff₀ hnpos]
  calc ∑ i : V, M.reward i (s i) (a i)
      ≤ ∑ _i : V, M.rBar := Finset.sum_le_sum fun i _ ↦ M.reward_le i (s i) (a i)
    _ = M.rBar * (Fintype.card V : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Policy-induced local transition kernel $P_i^\zeta(s'_i \mid s) = \sum_{a_i}
P_i(s'_i \mid s_{\mathcal{N}_i}, a_i)\,\zeta_i(a_i \mid s)$. -/
noncomputable def inducedLocalTrans (ζ : Policy V S A) (i : V) (s : JointState S) : PMF (S i) :=
  (ζ i s).bind (M.trans i s)

/-- Definitional unfolding of `NetworkMDP.inducedLocalTrans`. -/
lemma inducedLocalTrans_def (ζ : Policy V S A) (i : V) (s : JointState S) :
    M.inducedLocalTrans ζ i s = (ζ i s).bind (M.trans i s) :=
  rfl

/-- Pointwise evaluation of `NetworkMDP.inducedLocalTrans`. -/
@[simp, grind =]
lemma inducedLocalTrans_apply [∀ i, Fintype (A i)] (ζ : Policy V S A) (i : V) (s : JointState S)
    (s'_i : S i) :
    (M.inducedLocalTrans ζ i s s'_i).toReal =
      ∑ a_i : A i, (ζ i s a_i).toReal * (M.trans i s a_i s'_i).toReal := by
  rw [inducedLocalTrans_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a_i _ ↦ ENNReal.mul_ne_top ((ζ i s).apply_ne_top _)
      ((M.trans i s a_i).apply_ne_top _)]
  exact Finset.sum_congr rfl fun a_i _ ↦ ENNReal.toReal_mul

/-- Policy-induced global Markov state transition distribution
$P^\zeta(s' \mid s) = \sum_a \zeta(a \mid s) P(s' \mid s, a)$. -/
noncomputable def inducedTrans [Fintype V] [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (ζ : Policy V S A) (s : JointState S) : PMF (JointState S) :=
  (jointPolicyDist ζ s).bind (M.globalTrans s)

/-- Definitional unfolding of `NetworkMDP.inducedTrans`. -/
lemma inducedTrans_def [Fintype V] [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (ζ : Policy V S A) (s : JointState S) :
    M.inducedTrans ζ s = (jointPolicyDist ζ s).bind (M.globalTrans s) :=
  rfl

/-- Factorization of the policy-induced global transition kernel as the product of local
induced transitions: $P^\zeta(\cdot \mid s) = \prod_{i \in V} P_i^\zeta(\cdot \mid s)$. -/
theorem inducedTrans_eq_prodPMF [Fintype V] [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (ζ : Policy V S A) (s : JointState S) :
    M.inducedTrans ζ s = prodPMF (fun i ↦ M.inducedLocalTrans ζ i s) := by
  classical
  ext s'
  rw [← ENNReal.toReal_eq_toReal_iff' ((M.inducedTrans ζ s).apply_ne_top s')
    ((prodPMF fun i ↦ M.inducedLocalTrans ζ i s).apply_ne_top s')]
  rw [toReal_prodPMF_apply, inducedTrans_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top ((jointPolicyDist ζ s).apply_ne_top _)
      ((M.globalTrans s a).apply_ne_top _)]
  simp only [ENNReal.toReal_mul, toReal_jointPolicyDist_apply, toReal_globalTrans_apply,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun i a_i ↦ (ζ i s a_i).toReal * (M.trans i s a_i (s' i)).toReal]
  exact Finset.prod_congr rfl fun i _ ↦ (M.inducedLocalTrans_apply ζ i s (s' i)).symm

end BasicOps

/-! ### Entropy-Regularized Value Functions, Q-Functions, and Series Formula -/

section RegReward
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S A : V → Type*}
  [∀ i, Fintype (A i)] (M : NetworkMDP V G S A)

/-- Local regularized expected stage reward
$\mathbb{E}_{a_i \sim \zeta_i(\cdot \mid s)} [r_i(s_i, a_i) - n\tau \log \zeta_i(a_i \mid s)]$. -/
noncomputable def localRegReward (i : V) (τ : ℝ) (ζ : Policy V S A) (s : JointState S) : ℝ :=
  ∑ a_i : A i, (ζ i s a_i).toReal * M.reward i (s i) a_i +
    (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i s)

/-- Definitional unfolding of `NetworkMDP.localRegReward`. -/
lemma localRegReward_def (i : V) (τ : ℝ) (ζ : Policy V S A) (s : JointState S) :
    M.localRegReward i τ ζ s =
      ∑ a_i : A i, (ζ i s a_i).toReal * M.reward i (s i) a_i +
        (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i s) :=
  rfl

/-- Global regularized expected stage reward $\mathbb{E}_{a \sim \zeta(\cdot \mid s)}
[r(s, a) - \tau \log \zeta(a \mid s)]$. -/
noncomputable def globalRegReward [DecidableEq V] (τ : ℝ) (ζ : Policy V S A)
    (s : JointState S) : ℝ :=
  ∑ a : JointAction A, (jointPolicyDist ζ s a).toReal * M.globalReward s a +
    τ * pmfShannonEntropyReal (jointPolicyDist ζ s)

/-- Definitional unfolding of `NetworkMDP.globalRegReward`. -/
lemma globalRegReward_def [DecidableEq V] (τ : ℝ) (ζ : Policy V S A) (s : JointState S) :
    M.globalRegReward τ ζ s =
      ∑ a : JointAction A, (jointPolicyDist ζ s a).toReal * M.globalReward s a +
        τ * pmfShannonEntropyReal (jointPolicyDist ζ s) :=
  rfl

/-- Averaging the local regularized rewards recovers `M.globalRegReward`. -/
lemma globalRegReward_eq_avg_localRegReward [DecidableEq V] [Nonempty V] (τ : ℝ)
    (ζ : Policy V S A) (s : JointState S) :
    M.globalRegReward τ ζ s = (∑ i : V, M.localRegReward i τ ζ s) / (Fintype.card V : ℝ) := by
  have hnpos : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [globalRegReward_def, jointPolicyDist_def, pmfShannonEntropyReal_prodPMF]
  have hrew : ∑ a : JointAction A, (prodPMF (fun i ↦ ζ i s) a).toReal * M.globalReward s a =
      (∑ i : V, ∑ a_i : A i, (ζ i s a_i).toReal * M.reward i (s i) a_i) /
        (Fintype.card V : ℝ) := by
    simp_rw [globalReward_def, mul_div_assoc', ← Finset.sum_div, toReal_prodPMF_apply,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_typeProfile_eq_sum_otherTypes i]
    refine Finset.sum_congr rfl fun a_i _ ↦ ?_
    have hfac : ∀ ao : OtherTypes A i,
        (∏ j : V, (ζ j s (extendProfile i a_i ao j)).toReal) *
          M.reward i (s i) ((extendProfile i a_i ao) i) =
        ((ζ i s a_i).toReal * M.reward i (s i) a_i) *
          otherTypeDist (fun j ↦ (ζ j s).toProbDist) i ao := fun ao ↦ by
      rw [extendProfile_self]
      simp_rw [← PMF.toProbDist_apply]
      rw [← prodTypeDist_apply, prodTypeDist_extendProfile]
      simp only [PMF.toProbDist_apply]
      ring
    simp_rw [hfac, ← Finset.mul_sum,
      sum_otherTypeDist (fun j ↦ (ζ j s).isProbDist_toProbDist) i, mul_one]
  rw [hrew]
  simp_rw [localRegReward_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp [hnpos]

end RegReward

section ValueFunctions
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S A : V → Type*}
  [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] (M : NetworkMDP V G S A)

/-- Global entropy-regularized value function $V^\zeta$ of policy $\zeta$. -/
noncomputable def valueFn (τ : ℝ) (ζ : Policy V S A) : JointState S → ℝ :=
  policyValue (unitStepP (M.inducedTrans ζ)) (unitStepR (M.globalRegReward τ ζ))
    M.γ_nonneg M.γ_lt_one (fun _ ↦ ())

/-- Definitional unfolding of `NetworkMDP.valueFn`. -/
lemma valueFn_def (τ : ℝ) (ζ : Policy V S A) :
    M.valueFn τ ζ = policyValue (unitStepP (M.inducedTrans ζ))
      (unitStepR (M.globalRegReward τ ζ)) M.γ_nonneg M.γ_lt_one (fun _ ↦ ()) :=
  rfl

/-- Local entropy-regularized value function $V_i^\zeta$ of agent $i$ under policy $\zeta$. -/
noncomputable def localValueFn (i : V) (τ : ℝ) (ζ : Policy V S A) : JointState S → ℝ :=
  policyValue (unitStepP (M.inducedTrans ζ)) (unitStepR (M.localRegReward i τ ζ))
    M.γ_nonneg M.γ_lt_one (fun _ ↦ ())

/-- Definitional unfolding of `NetworkMDP.localValueFn`. -/
lemma localValueFn_def (i : V) (τ : ℝ) (ζ : Policy V S A) :
    M.localValueFn i τ ζ = policyValue (unitStepP (M.inducedTrans ζ))
      (unitStepR (M.localRegReward i τ ζ)) M.γ_nonneg M.γ_lt_one (fun _ ↦ ()) :=
  rfl

/-- Bellman fixed-point identity for `NetworkMDP.valueFn`. -/
@[grind =]
lemma valueFn_bellman (τ : ℝ) (ζ : Policy V S A) (s : JointState S) :
    M.valueFn τ ζ s = M.globalRegReward τ ζ s +
      M.γ * ∑ s' : JointState S, (M.inducedTrans ζ s s').toReal * M.valueFn τ ζ s' := by
  have h := congr_fun (policyBellmanOp_policyValue (unitStepP (M.inducedTrans ζ))
    (unitStepR (M.globalRegReward τ ζ)) M.γ_nonneg M.γ_lt_one (fun _ ↦ ())) s
  simpa [valueFn_def, bellmanActionVal_def, unitStepP_def, unitStepR_def] using h.symm

/-- Bellman fixed-point identity for `NetworkMDP.localValueFn`. -/
@[grind =]
lemma localValueFn_bellman (i : V) (τ : ℝ) (ζ : Policy V S A) (s : JointState S) :
    M.localValueFn i τ ζ s = M.localRegReward i τ ζ s +
      M.γ * ∑ s' : JointState S, (M.inducedTrans ζ s s').toReal * M.localValueFn i τ ζ s' := by
  have h := congr_fun (policyBellmanOp_policyValue (unitStepP (M.inducedTrans ζ))
    (unitStepR (M.localRegReward i τ ζ)) M.γ_nonneg M.γ_lt_one (fun _ ↦ ())) s
  simpa [localValueFn_def, bellmanActionVal_def, unitStepP_def, unitStepR_def] using h.symm

/-- Global entropy-regularized $Q$-function $Q^\zeta(s, a) = r(s, a) + \gamma
\mathbb{E}_{s' \sim P(\cdot \mid s, a)} V^\zeta(s')$. -/
noncomputable def qFn (τ : ℝ) (ζ : Policy V S A) (s : JointState S) (a : JointAction A) : ℝ :=
  M.globalReward s a + M.γ * ∑ s' : JointState S, (M.globalTrans s a s').toReal * M.valueFn τ ζ s'

/-- Definitional unfolding of `NetworkMDP.qFn`. -/
lemma qFn_def (τ : ℝ) (ζ : Policy V S A) (s : JointState S) (a : JointAction A) :
    M.qFn τ ζ s a = M.globalReward s a +
      M.γ * ∑ s' : JointState S, (M.globalTrans s a s').toReal * M.valueFn τ ζ s' :=
  rfl

/-- Local entropy-regularized $Q$-function $Q_i^\zeta(s, a) = r_i(s_i, a_i) + \gamma
\mathbb{E}_{s' \sim P(\cdot \mid s, a)} V_i^\zeta(s')$. -/
noncomputable def localQFn (i : V) (τ : ℝ) (ζ : Policy V S A) (s : JointState S)
    (a : JointAction A) : ℝ :=
  M.reward i (s i) (a i) +
    M.γ * ∑ s' : JointState S, (M.globalTrans s a s').toReal * M.localValueFn i τ ζ s'

/-- Definitional unfolding of `NetworkMDP.localQFn`. -/
lemma localQFn_def (i : V) (τ : ℝ) (ζ : Policy V S A) (s : JointState S) (a : JointAction A) :
    M.localQFn i τ ζ s a = M.reward i (s i) (a i) +
      M.γ * ∑ s' : JointState S, (M.globalTrans s a s').toReal * M.localValueFn i τ ζ s' :=
  rfl

/-- Relating $V^\zeta$ and $Q^\zeta$:
$V^\zeta(s) = \mathbb{E}_{a \sim \zeta(\cdot \mid s)} [Q^\zeta(s, a) - \tau \log \zeta(a \mid s)]$.
-/
theorem valueFn_eq_expect_qFn (τ : ℝ) (ζ : Policy V S A) (s : JointState S) :
    M.valueFn τ ζ s =
      ∑ a : JointAction A, (jointPolicyDist ζ s a).toReal * M.qFn τ ζ s a +
        τ * pmfShannonEntropyReal (jointPolicyDist ζ s) := by
  rw [valueFn_bellman, globalRegReward_def]
  have hbind : (∑ s' : JointState S, (M.inducedTrans ζ s s').toReal * M.valueFn τ ζ s') =
      ∑ a : JointAction A, (jointPolicyDist ζ s a).toReal *
        ∑ s' : JointState S, (M.globalTrans s a s').toReal * M.valueFn τ ζ s' := by
    rw [inducedTrans_def]
    simp_rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top ((jointPolicyDist ζ s).apply_ne_top _)
        ((M.globalTrans s a).apply_ne_top _),
      ENNReal.toReal_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ ↦ by ring
  rw [hbind]
  simp only [qFn_def, mul_add, Finset.sum_add_distrib, mul_left_comm _ M.γ, ← Finset.mul_sum]
  ring

/-- Additive decomposition $V^\zeta(s) = \frac{1}{n} \sum_{i \in V} V_i^\zeta(s)$. -/
theorem valueFn_eq_avg_localValueFn [Nonempty V] (τ : ℝ) (ζ : Policy V S A) (s : JointState S) :
    M.valueFn τ ζ s = (∑ i : V, M.localValueFn i τ ζ s) / (Fintype.card V : ℝ) := by
  have huniq : (fun s' ↦ (∑ i : V, M.localValueFn i τ ζ s') / (Fintype.card V : ℝ)) =
      M.valueFn τ ζ := by
    rw [valueFn_def]
    refine policyValue_unique (unitStepP (M.inducedTrans ζ))
      (unitStepR (M.globalRegReward τ ζ)) M.γ_nonneg M.γ_lt_one (fun _ ↦ ()) ?_
    ext s'
    simp only [policyBellmanOp_apply, bellmanActionVal_def, unitStepP_def, unitStepR_def]
    rw [M.globalRegReward_eq_avg_localRegReward]
    have hlocal : ∀ s'', (∑ i : V, M.localValueFn i τ ζ s'') =
        ∑ i : V, M.localRegReward i τ ζ s'' +
          M.γ * ∑ t : JointState S, (M.inducedTrans ζ s'' t).toReal *
            (∑ i : V, M.localValueFn i τ ζ t) := fun s'' ↦ by
      calc ∑ i : V, M.localValueFn i τ ζ s''
          = ∑ i : V, (M.localRegReward i τ ζ s'' +
              M.γ * ∑ t : JointState S,
                (M.inducedTrans ζ s'' t).toReal * M.localValueFn i τ ζ t) :=
            Finset.sum_congr rfl fun i _ ↦ M.localValueFn_bellman i τ ζ s''
        _ = ∑ i : V, M.localRegReward i τ ζ s'' +
              M.γ * ∑ t : JointState S, (M.inducedTrans ζ s'' t).toReal *
                (∑ i : V, M.localValueFn i τ ζ t) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 2
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.mul_sum]
    have hloc_eq := hlocal s'
    have hdiv : (∑ i : V, M.localValueFn i τ ζ s') / (Fintype.card V : ℝ) =
        (∑ i : V, M.localRegReward i τ ζ s') / (Fintype.card V : ℝ) +
          M.γ * ∑ t : JointState S, (M.inducedTrans ζ s' t).toReal *
            ((∑ i : V, M.localValueFn i τ ζ t) / (Fintype.card V : ℝ)) := by
      simp_rw [mul_div_assoc', ← Finset.sum_div, ← mul_div_assoc _ _ (Fintype.card V : ℝ),
        ← add_div]
      exact congrArg (· / (Fintype.card V : ℝ)) hloc_eq
    exact hdiv.symm
  exact congr_fun huniq.symm s

/-- Additive decomposition $Q^\zeta(s, a) = \frac{1}{n} \sum_{i \in V} Q_i^\zeta(s, a)$. -/
theorem qFn_eq_avg_localQFn [Nonempty V] (τ : ℝ) (ζ : Policy V S A) (s : JointState S)
    (a : JointAction A) :
    M.qFn τ ζ s a = (∑ i : V, M.localQFn i τ ζ s a) / (Fintype.card V : ℝ) := by
  simp only [qFn_def, localQFn_def, globalReward_def, Finset.sum_add_distrib, ← Finset.mul_sum,
    add_div]
  congr 1
  simp_rw [M.valueFn_eq_avg_localValueFn τ ζ, mul_div_assoc', ← Finset.sum_div,
    ← mul_div_assoc _ _ (Fintype.card V : ℝ)]
  congr 1
  rw [Finset.sum_comm]
  refine congrArg (M.γ * ·) (Finset.sum_congr rfl fun s' _ ↦ Finset.mul_sum _ _ _)

/-- Infinite-horizon discounted series formula for $V^\zeta(s)$. -/
theorem valueFn_eq_tsum (τ : ℝ) (ζ : Policy V S A) (s : JointState S) :
    M.valueFn τ ζ s =
      ∑' t : ℕ, M.γ ^ t *
        ∑ s' : JointState S, (pmfStepPow (M.inducedTrans ζ) t s s').toReal *
          M.globalRegReward τ ζ s' :=
  policyValue_unit_eq_tsum (M.inducedTrans ζ) (M.globalRegReward τ ζ) M.γ_nonneg M.γ_lt_one s

/-- Infinite-horizon discounted series formula for $V_i^\zeta(s)$. -/
theorem localValueFn_eq_tsum (i : V) (τ : ℝ) (ζ : Policy V S A) (s : JointState S) :
    M.localValueFn i τ ζ s =
      ∑' t : ℕ, M.γ ^ t *
        ∑ s' : JointState S, (pmfStepPow (M.inducedTrans ζ) t s s').toReal *
          M.localRegReward i τ ζ s' :=
  policyValue_unit_eq_tsum (M.inducedTrans ζ) (M.localRegReward i τ ζ) M.γ_nonneg M.γ_lt_one s

/-- Objective functional $J(\zeta) = \mathbb{E}_{s \sim \rho}[V^\zeta(s)]$. -/
noncomputable def objective (ρ : PMF (JointState S)) (τ : ℝ) (ζ : Policy V S A) : ℝ :=
  ∑ s : JointState S, (ρ s).toReal * M.valueFn τ ζ s

/-- Definitional unfolding of `NetworkMDP.objective`. -/
lemma objective_def (ρ : PMF (JointState S)) (τ : ℝ) (ζ : Policy V S A) :
    M.objective ρ τ ζ = ∑ s : JointState S, (ρ s).toReal * M.valueFn τ ζ s :=
  rfl

/-- Comparison principle: if $V^{\zeta_1} \le V^{\zeta_2}$ pointwise, then
$J(\zeta_1) \le J(\zeta_2)$. -/
lemma objective_le_of_valueFn_le (ρ : PMF (JointState S)) (τ : ℝ) {ζ₁ ζ₂ : Policy V S A}
    (hv : M.valueFn τ ζ₁ ≤ M.valueFn τ ζ₂) :
    M.objective ρ τ ζ₁ ≤ M.objective ρ τ ζ₂ :=
  Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hv s) ENNReal.toReal_nonneg

end ValueFunctions

end NetworkMDP

end Papers.arxiv_2211_17116
