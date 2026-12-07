module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margarita P. Castro, Merve Bodur, Yongjia
   Song, "Markov Chain-based Policies for Multi-stage Stochastic Integer Linear Programming with
   an Application to Disaster Relief Logistics", arXiv:2207.14779 (v2),
   https://arxiv.org/abs/2207.14779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2207_14779.AggregatedMSILP
import Mathlib.Tactic.Ring

/-!
# Markov Chain Scenario Trees (`MarkovScenarioTree`)

This module formalizes the Markov chain scenario tree structure of Section 2.4 of Castro, Bodur,
and Song (`arXiv:2207.14779v2`) under standard Lean axioms:

1. **Markov chain scenario trees** (`MarkovScenarioTree`): scenario trees equipped with an
   $s$-dimensional Markov chain state vector $m_t(n) \in \mathbb{R}^s$ at each node `n`, satisfying
   trajectory injectivity from the root and Markovian child-state / transition-probability
   structure.
2. **Canonical row-stochastic constructor** (`MarkovScenarioTree.ofRowStochastic`): builds a
   verified `MarkovScenarioTree` over positive-probability state trajectories (`TrajNode`) from any
   family of row-stochastic stage transition matrices `stepMat t ∈ Matrix.rowStochastic ℝ State`.
3. **Flattened MC history vectors** (`MarkovScenarioTree.mcHistoryVec`): stacks the ancestor state
   trajectory $m^t(n) = (m_1(\mathsf{r}), \dots, m_t(n)) \in \mathbb{R}^{st}$ for matrix
   aggregation in `MarkovAggregation.lean`.

## Main declarations

* `Papers.arxiv_2207_14779.MarkovScenarioTree`: scenario tree parameterized by MC state vectors.
* `Papers.arxiv_2207_14779.TrajNode`,
  `Papers.arxiv_2207_14779.MarkovScenarioTree.ofRowStochastic`: canonical finite-state Markov
  chain trajectory tree constructed from `Matrix.rowStochastic` transition matrices.
* `Papers.arxiv_2207_14779.MarkovScenarioTree.mcHistoryVec`,
  `Papers.arxiv_2207_14779.MarkovScenarioTree.mcHistoryVec_block`: flattened stage-`t` MC history
  vector and block extraction lemma.

## Source correspondence

* `sec-modeling.tex`, Section 2.4 of `arXiv:2207.14779v2` (Markov chain scenario tree assumptions
  and history vector $m^t(n) \in \mathbb{R}^{st}$).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

/-- A scenario tree equipped with an $s$-dimensional Markov chain state $m_t(n) \in \mathbb{R}^s$
at each node `n`, such that every node is uniquely determined by its stage and MC state trajectory
from the root (`sec-modeling.tex`, Section 2.4) and child transition probabilities follow the
Markov property. -/
structure MarkovScenarioTree (N : Type*) [Fintype N] [DecidableEq N] (s : ℕ) where
  /-- Underlying finite scenario tree $\mathcal{T}$. -/
  tree : ScenarioTree N
  /-- Markov chain state vector $m_t(n) \in \mathbb{R}^s$ associated with node `n`. -/
  mcState : N → Fin s → ℝ
  /-- Each node in stage `t` is uniquely determined by its MC state trajectory
  $m^t(n) = (m_1(\mathsf{r}), \dots, m_t(n))$. -/
  history_inj : ∀ n n' : N, tree.stage n = tree.stage n' →
    (∀ τ ≤ (tree.stage n).val, mcState (tree.ancAt n τ) = mcState (tree.ancAt n' τ)) → n = n'
  /-- Nodes in the same stage with the same MC state have identical sets of child MC states. -/
  markov_children_state : ∀ n₁ n₂ n₁' : N, tree.stage n₁ = tree.stage n₂ →
    mcState n₁ = mcState n₂ → n₁' ∈ tree.children n₁ →
    ∃ n₂' ∈ tree.children n₂, mcState n₂' = mcState n₁'
  /-- Conditional transition probabilities $\bar{p}_{nn'}$ depend only on the stage, current MC
  state, and child MC state. -/
  markov_transProb : ∀ n₁ n₂ n₁' n₂' : N, tree.stage n₁ = tree.stage n₂ →
    mcState n₁ = mcState n₂ → n₁' ∈ tree.children n₁ → n₂' ∈ tree.children n₂ →
    mcState n₁' = mcState n₂' → tree.transProb n₁ n₁' = tree.transProb n₂ n₂'

section RowStochasticTree

/-- Predicate characterizing admissible positive-probability Markov chain trajectories of length
`t + 1` starting from initial state `s₀`. -/
def IsAdmissibleTraj {State : Type*} (horizon : ℕ) (s₀ : State)
    (stepMat : ℕ → Matrix State State ℝ)
    (p : Σ t : Fin horizon, Fin (t.val + 1) → State) : Prop :=
  p.2 ⟨0, Nat.succ_pos _⟩ = s₀ ∧
    ∀ i : Fin p.1.val,
      0 < stepMat i.val (p.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (p.2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Definitional unfolding of `IsAdmissibleTraj`. -/
theorem isAdmissibleTraj_def {State : Type*} (horizon : ℕ) (s₀ : State)
    (stepMat : ℕ → Matrix State State ℝ)
    (p : Σ t : Fin horizon, Fin (t.val + 1) → State) :
    IsAdmissibleTraj horizon s₀ stepMat p ↔
      p.2 ⟨0, Nat.succ_pos _⟩ = s₀ ∧
        ∀ i : Fin p.1.val,
          0 < stepMat i.val (p.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (p.2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := Iff.rfl

/-- Finite set of all admissible positive-probability trajectories up to `horizon`. -/
noncomputable def admissibleTrajFinset {State : Type*} [Fintype State]
    (horizon : ℕ) (s₀ : State) (stepMat : ℕ → Matrix State State ℝ) :
    Finset (Σ t : Fin horizon, Fin (t.val + 1) → State) :=
  let _ : DecidablePred (IsAdmissibleTraj horizon s₀ stepMat) := Classical.decPred _
  Finset.univ.filter (IsAdmissibleTraj horizon s₀ stepMat)

@[simp]
theorem mem_admissibleTrajFinset {State : Type*} [Fintype State]
    {horizon : ℕ} {s₀ : State} {stepMat : ℕ → Matrix State State ℝ}
    {p : Σ t : Fin horizon, Fin (t.val + 1) → State} :
    p ∈ admissibleTrajFinset horizon s₀ stepMat ↔ IsAdmissibleTraj horizon s₀ stepMat p := by
  classical
  change p ∈ @Finset.filter _ (IsAdmissibleTraj horizon s₀ stepMat) (Classical.decPred _)
    Finset.univ ↔ _
  simp

/-- Node type of the scenario tree generated by a finite-state Markov chain. -/
abbrev TrajNode {State : Type*} [Fintype State]
    (horizon : ℕ) (s₀ : State) (stepMat : ℕ → Matrix State State ℝ) : Type _ :=
  ↥(admissibleTrajFinset horizon s₀ stepMat)

/-- Parent trajectory obtained by dropping the final state at positive stages (fixing the root). -/
noncomputable def trajParent {State : Type*} [Fintype State]
    {horizon : ℕ} (hT : 0 < horizon) (s₀ : State) (stepMat : ℕ → Matrix State State ℝ)
    (n : TrajNode horizon s₀ stepMat) : TrajNode horizon s₀ stepMat :=
  if n.1.1.val = 0 then
    ⟨⟨⟨0, hT⟩, fun _ ↦ s₀⟩, mem_admissibleTrajFinset.mpr ⟨rfl, fun i ↦ Fin.elim0 i⟩⟩
  else
    ⟨⟨⟨n.1.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.1.1.isLt⟩,
      fun j ↦ n.1.2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right (Nat.sub_le _ _) 1)⟩⟩,
      mem_admissibleTrajFinset.mpr ⟨(mem_admissibleTrajFinset.mp n.2).1, fun i ↦
        (mem_admissibleTrajFinset.mp n.2).2
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩⟩⟩

/-- Unconditional trajectory probability given by the product of Markov step probabilities. -/
def trajProb {State : Type*} [Fintype State]
    {horizon : ℕ} {s₀ : State} {stepMat : ℕ → Matrix State State ℝ}
    (n : TrajNode horizon s₀ stepMat) : ℝ :=
  ∏ i : Fin n.1.1.val,
    stepMat i.val (n.1.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (n.1.2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- One-step extension of an admissible trajectory `n` by next state `st` with positive transition
probability. -/
noncomputable def extendTraj {State : Type*} [Fintype State]
    {horizon : ℕ} {s₀ : State} {stepMat : ℕ → Matrix State State ℝ}
    (n : TrajNode horizon s₀ stepMat) (hlt : n.1.1.val + 1 < horizon) (st : State)
    (hp : 0 < stepMat n.1.1.val (n.1.2 ⟨n.1.1.val, Nat.lt_succ_self _⟩) st) :
    TrajNode horizon s₀ stepMat :=
  ⟨⟨⟨n.1.1.val + 1, hlt⟩, fun j ↦
      if hj : j.val ≤ n.1.1.val then n.1.2 ⟨j.val, Nat.lt_succ_of_le hj⟩ else st⟩,
    mem_admissibleTrajFinset.mpr ⟨by
        simp only [Nat.zero_le, ↓reduceDIte]
        exact (mem_admissibleTrajFinset.mp n.2).1,
      fun i ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hi | hi
        · have h1 : i.val ≤ n.1.1.val := Nat.le_of_lt hi
          have h2 : i.val + 1 ≤ n.1.1.val := hi
          simpa [h1, h2] using (mem_admissibleTrajFinset.mp n.2).2 ⟨i.val, hi⟩
        · have h1 : i.val ≤ n.1.1.val := Nat.le_of_eq hi
          have h2 : ¬(i.val + 1 ≤ n.1.1.val) := by omega
          simpa [hi, h1, h2] using hp⟩⟩

/-- Canonical `MarkovScenarioTree` generated by a finite-state Markov chain with row-stochastic
stage transition matrices `stepMat t ∈ Matrix.rowStochastic ℝ State`, initial state `s₀`, and
injective state vector encoding `embed : State → Fin s → ℝ`. -/
noncomputable def MarkovScenarioTree.ofRowStochastic {State : Type*} [Fintype State]
    [DecidableEq State] {s : ℕ} (horizon : ℕ) (hT : 0 < horizon) (s₀ : State)
    (embed : State → Fin s → ℝ) (hembed : Function.Injective embed)
    (stepMat : ℕ → Matrix State State ℝ)
    (hStoch : ∀ t, t + 1 < horizon → stepMat t ∈ Matrix.rowStochastic ℝ State) :
    MarkovScenarioTree (TrajNode horizon s₀ stepMat) s :=
  let rootN : TrajNode horizon s₀ stepMat :=
    ⟨⟨⟨0, hT⟩, fun _ ↦ s₀⟩, mem_admissibleTrajFinset.mpr ⟨rfl, fun i ↦ Fin.elim0 i⟩⟩
  let par := trajParent hT s₀ stepMat
  have hroot_iff : ∀ n : TrajNode horizon s₀ stepMat, n.1.1.val = 0 ↔ n = rootN := fun n ↦ by
    refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h]⟩
    apply Subtype.ext
    rcases n with ⟨⟨⟨k, hk⟩, f⟩, hf⟩
    have hf0 := (mem_admissibleTrajFinset.mp hf).1
    dsimp at h0; subst h0
    refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    have hj0 : j = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    rw [hj0, hf0]
  have hchild_iff : ∀ (n n' : TrajNode horizon s₀ stepMat),
      (n' ≠ rootN ∧ par n' = n) ↔
        ∃ hst : n'.1.1.val = n.1.1.val + 1, ∀ j : Fin (n.1.1.val + 1),
          n'.1.2 ⟨j.val, by omega⟩ = n.1.2 j := fun n n' ↦ by
    constructor
    · rintro ⟨hne, rfl⟩
      have h0 : n'.1.1.val ≠ 0 := fun h ↦ hne ((hroot_iff n').mp h)
      have hp : par n' =
          ⟨⟨⟨n'.1.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n'.1.1.isLt⟩,
            fun j ↦ n'.1.2
              ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right (Nat.sub_le _ _) 1)⟩⟩,
            mem_admissibleTrajFinset.mpr ⟨(mem_admissibleTrajFinset.mp n'.2).1, fun i ↦
              (mem_admissibleTrajFinset.mp n'.2).2
                ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩⟩⟩ := by
        simp only [par, trajParent, h0, ↓reduceIte]
      rw [hp]
      exact ⟨by dsimp; omega, fun _ ↦ rfl⟩
    · rintro ⟨hst, hpre⟩
      have h0 : n'.1.1.val ≠ 0 := by omega
      refine ⟨fun hr ↦ h0 ((hroot_iff n').mpr hr), ?_⟩
      apply Subtype.ext
      simp only [par, trajParent, h0, ↓reduceIte]
      rcases n with ⟨⟨⟨k, hk⟩, f⟩, hf⟩
      rcases n' with ⟨⟨⟨k', hk'⟩, f'⟩, hf'⟩
      dsimp at hst hpre ⊢
      have hk_eq : k' - 1 = k := by omega
      subst hk_eq
      refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ hpre j))
  have hprob_step : ∀ (n n' : TrajNode horizon s₀ stepMat),
      n' ≠ rootN → par n' = n →
      trajProb n' = trajProb n *
        stepMat n.1.1.val (n.1.2 ⟨n.1.1.val, Nat.lt_succ_self _⟩)
          (n'.1.2 ⟨n'.1.1.val, Nat.lt_succ_self _⟩) := fun n n' hne hpar ↦ by
    obtain ⟨hst, hpre⟩ := (hchild_iff n n').mp ⟨hne, hpar⟩
    unfold trajProb
    rcases n' with ⟨⟨⟨k', hk'⟩, f'⟩, hf'⟩
    dsimp at hst ⊢
    subst hst
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h1 := hpre ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have h2 := hpre ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      dsimp at h1 h2 ⊢
      rw [h1, h2]
    · have h1 := hpre ⟨n.1.1.val, Nat.lt_succ_self _⟩
      dsimp at h1 ⊢
      rw [h1]
  let T : ScenarioTree (TrajNode horizon s₀ stepMat) :=
    { horizon := horizon
      horizon_pos := hT
      root := rootN
      stage := fun n ↦ n.1.1
      parent := par
      prob := trajProb
      stage_root := rfl
      eq_root_of_stage_zero := fun n hn ↦ (hroot_iff n).mp (congrArg Fin.val hn)
      parent_root := by simp [par, trajParent, rootN]
      stage_parent := fun n hn ↦ by
        have h0 : n.1.1.val ≠ 0 := fun h ↦ hn ((hroot_iff n).mp h)
        simp only [par, trajParent, h0, ↓reduceIte]
        omega
      prob_pos := fun n ↦ Finset.prod_pos fun i _ ↦ (mem_admissibleTrajFinset.mp n.2).2 i
      prob_root := by unfold trajProb; simp [rootN]
      prob_eq_sum_children := fun n hlt ↦ by
        let cur := n.1.2 ⟨n.1.1.val, Nat.lt_succ_self _⟩
        have hrow := Matrix.sum_row_of_mem_rowStochastic (hStoch n.1.1.val hlt) cur
        have hnonneg := fun st ↦
          Matrix.nonneg_of_mem_rowStochastic (hStoch n.1.1.val hlt) (i := cur) (j := st)
        have hsum_pos : ∑ st ∈ Finset.univ.filter (fun st ↦ 0 < stepMat n.1.1.val cur st),
            stepMat n.1.1.val cur st = 1 := by
          rw [← hrow]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun st _ hnot ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          exact le_antisymm (not_lt.mp hnot) (hnonneg st)
        have hbij : ∑ n' ∈ Finset.univ.filter (fun n' ↦ n' ≠ rootN ∧ par n' = n), trajProb n' =
            ∑ st ∈ Finset.univ.filter (fun st ↦ 0 < stepMat n.1.1.val cur st),
              trajProb n * stepMat n.1.1.val cur st := by
          refine Finset.sum_bij
            (fun n' _ ↦ n'.1.2 ⟨n'.1.1.val, Nat.lt_succ_self _⟩)
            (fun n' hn' ↦ ?_) (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_) (fun st hst ↦ ?_) (fun n' hn' ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn' ⊢
            obtain ⟨hst, hpre⟩ := (hchild_iff n n').mp hn'
            have hadm := (mem_admissibleTrajFinset.mp n'.2).2 ⟨n.1.1.val, by omega⟩
            have hcur := hpre ⟨n.1.1.val, Nat.lt_succ_self _⟩
            have hend : n'.1.2 ⟨n.1.1.val + 1, Nat.succ_lt_succ (by omega)⟩ =
                n'.1.2 ⟨n'.1.1.val, Nat.lt_succ_self _⟩ :=
              congrArg n'.1.2 (Fin.ext (by dsimp; omega))
            simpa only [hcur, hend] using hadm
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn₁ hn₂
            obtain ⟨hst₁, hpre₁⟩ := (hchild_iff n n₁).mp hn₁
            obtain ⟨hst₂, hpre₂⟩ := (hchild_iff n n₂).mp hn₂
            apply Subtype.ext
            rcases n₁ with ⟨⟨⟨k₁, hk₁⟩, f₁⟩, hf₁⟩
            rcases n₂ with ⟨⟨⟨k₂, hk₂⟩, f₂⟩, hf₂⟩
            dsimp at hst₁ hst₂ hpre₁ hpre₂ heq ⊢
            have hk_eq : k₁ = k₂ := hst₁.trans hst₂.symm
            subst hk_eq
            refine Sigma.ext rfl (heq_of_eq (funext fun (j : Fin (k₁ + 1)) ↦ ?_))
            rcases Nat.lt_succ_iff_lt_or_eq.mp j.isLt with hj | hj
            · have e1 := hpre₁ ⟨j.val, by omega⟩
              have e2 := hpre₂ ⟨j.val, by omega⟩
              exact e1.trans e2.symm
            · have hj' : j = ⟨k₁, Nat.lt_succ_self _⟩ := Fin.ext hj
              rw [hj']; exact heq
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hst
            refine ⟨extendTraj n hlt st hst, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine (hchild_iff n _).mpr ⟨rfl, fun j ↦ ?_⟩
              simp [extendTraj, Nat.le_of_lt_succ j.isLt]
            · simp [extendTraj]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn'
            exact hprob_step n n' hn'.1 hn'.2
        rw [hbij, ← Finset.mul_sum, hsum_pos, mul_one] }
  have hanc_state : ∀ (n : TrajNode horizon s₀ stepMat) (τ : ℕ) (hτ : τ ≤ n.1.1.val),
      (T.ancAt n τ).1.2 ⟨(T.ancAt n τ).1.1.val, Nat.lt_succ_self _⟩ =
        n.1.2 ⟨τ, Nat.lt_succ_of_le hτ⟩ := by
    let getAt (u : TrajNode horizon s₀ stepMat) (k : ℕ) : State :=
      if hk : k ≤ u.1.1.val then u.1.2 ⟨k, Nat.lt_succ_of_le hk⟩ else s₀
    have hstep_at : ∀ (u : TrajNode horizon s₀ stepMat), u.1.1.val ≠ 0 →
        (par u).1.1.val = u.1.1.val - 1 ∧
          ∀ k ≤ u.1.1.val - 1, getAt (par u) k = getAt u k := fun u hne0 ↦ by
      have hp : par u =
          ⟨⟨⟨u.1.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) u.1.1.isLt⟩,
            fun j ↦ u.1.2
              ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right (Nat.sub_le _ _) 1)⟩⟩,
            mem_admissibleTrajFinset.mpr ⟨(mem_admissibleTrajFinset.mp u.2).1, fun i ↦
              (mem_admissibleTrajFinset.mp u.2).2
                ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩⟩⟩ := by
        simp only [par, trajParent, hne0, ↓reduceIte]
      rw [hp]
      exact ⟨rfl, fun k hk ↦ by simp [getAt, hk, show k ≤ u.1.1.val by omega]⟩
    intro n τ hτ
    have hiter : ∀ d ≤ n.1.1.val,
        (par^[d] n).1.1.val = n.1.1.val - d ∧
          ∀ k ≤ n.1.1.val - d, getAt (par^[d] n) k = getAt n k := by
      intro d
      induction d with
      | zero => exact fun _ ↦ ⟨rfl, fun _ _ ↦ rfl⟩
      | succ d ih =>
        intro hd
        obtain ⟨hstd, ihk⟩ := ih (Nat.le_of_succ_le hd)
        obtain ⟨h1, h2⟩ := hstep_at (par^[d] n) (by omega)
        rw [Function.iterate_succ_apply' par d n]
        exact ⟨by omega, fun k hk ↦ (h2 k (by omega)).trans (ihk k (by omega))⟩
    obtain ⟨hst, hval⟩ := hiter (n.1.1.val - τ) (Nat.sub_le _ _)
    have hanc_eq : T.ancAt n τ = par^[n.1.1.val - τ] n := rfl
    have htau : n.1.1.val - (n.1.1.val - τ) = τ := by omega
    have hstage : (T.ancAt n τ).1.1.val = τ := by rw [hanc_eq, hst, htau]
    have hget := hval τ (by omega)
    rw [← hanc_eq] at hget
    simpa [getAt, hstage, hτ] using hget
  { tree := T
    mcState := fun n ↦ embed (n.1.2 ⟨n.1.1.val, Nat.lt_succ_self _⟩)
    history_inj := fun n n' hst hhist ↦ by
      apply Subtype.ext
      rcases n with ⟨⟨t, f⟩, hf⟩
      rcases n' with ⟨⟨t', f'⟩, hf'⟩
      change t = t' at hst; subst hst
      refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
      have hj : j.val ≤ t.val := Nat.le_of_lt_succ j.isLt
      have hh := hembed (hhist j.val hj)
      rwa [hanc_state _ j.val hj, hanc_state _ j.val hj] at hh
    markov_children_state := fun n₁ n₂ n₁' hst hmc hn₁' ↦ by
      obtain ⟨hne₁, hpar₁⟩ := T.mem_children.mp hn₁'
      obtain ⟨hst₁', hpre₁⟩ := (hchild_iff n₁ n₁').mp ⟨hne₁, hpar₁⟩
      have hcur : n₁.1.2 ⟨n₁.1.1.val, Nat.lt_succ_self _⟩ =
          n₂.1.2 ⟨n₂.1.1.val, Nat.lt_succ_self _⟩ := hembed hmc
      let st' := n₁'.1.2 ⟨n₁'.1.1.val, Nat.lt_succ_self _⟩
      have hlt₂ : n₂.1.1.val + 1 < horizon := by
        have := n₁'.1.1.isLt; have : n₁.1.1.val = n₂.1.1.val := congrArg Fin.val hst; omega
      have hp₂ : 0 < stepMat n₂.1.1.val (n₂.1.2 ⟨n₂.1.1.val, Nat.lt_succ_self _⟩) st' := by
        have hadm := (mem_admissibleTrajFinset.mp n₁'.2).2 ⟨n₁.1.1.val, by omega⟩
        have hst_eq : n₁.1.1.val = n₂.1.1.val := congrArg Fin.val hst
        have hp1 := hpre₁ ⟨n₁.1.1.val, Nat.lt_succ_self _⟩
        convert hadm using 1
        congr 1
        · exact hst_eq.symm
        · exact hcur.symm.trans hp1.symm
        · exact congrArg n₁'.1.2 (Fin.ext (by dsimp; omega))
      let n₂' := extendTraj n₂ hlt₂ st' hp₂
      refine ⟨n₂', T.mem_children.mpr ((hchild_iff n₂ n₂').mpr ⟨rfl, fun j ↦ ?_⟩), ?_⟩
      · simp [n₂', extendTraj, Nat.le_of_lt_succ j.isLt]
      · simp [n₂', extendTraj, st']
    markov_transProb := fun n₁ n₂ n₁' n₂' hst hmc hn₁' hn₂' hmc' ↦ by
      obtain ⟨hne₁, hpar₁⟩ := T.mem_children.mp hn₁'
      obtain ⟨hne₂, hpar₂⟩ := T.mem_children.mp hn₂'
      have hp₁ := hprob_step n₁ n₁' hne₁ hpar₁
      have hp₂ := hprob_step n₂ n₂' hne₂ hpar₂
      have hcur := hembed hmc
      have hnext := hembed hmc'
      have hst_val : n₁.1.1.val = n₂.1.1.val := congrArg Fin.val hst
      simp only [ScenarioTree.transProb_apply]
      change trajProb n₁' / trajProb n₁ = trajProb n₂' / trajProb n₂
      rw [hp₁, hp₂, mul_div_cancel_left₀ _ (T.prob_pos n₁).ne',
        mul_div_cancel_left₀ _ (T.prob_pos n₂).ne', hcur, hnext, hst_val] }

@[simp]
theorem MarkovScenarioTree.ofRowStochastic_horizon {State : Type*} [Fintype State]
    [DecidableEq State] {s : ℕ} (horizon : ℕ) (hT : 0 < horizon) (s₀ : State)
    (embed : State → Fin s → ℝ) (hembed : Function.Injective embed)
    (stepMat : ℕ → Matrix State State ℝ)
    (hStoch : ∀ t, t + 1 < horizon → stepMat t ∈ Matrix.rowStochastic ℝ State) :
    (MarkovScenarioTree.ofRowStochastic horizon hT s₀ embed hembed stepMat hStoch).tree.horizon =
      horizon := rfl

@[simp]
theorem MarkovScenarioTree.ofRowStochastic_root {State : Type*} [Fintype State]
    [DecidableEq State] {s : ℕ} (horizon : ℕ) (hT : 0 < horizon) (s₀ : State)
    (embed : State → Fin s → ℝ) (hembed : Function.Injective embed)
    (stepMat : ℕ → Matrix State State ℝ)
    (hStoch : ∀ t, t + 1 < horizon → stepMat t ∈ Matrix.rowStochastic ℝ State) :
    (MarkovScenarioTree.ofRowStochastic horizon hT s₀ embed hembed stepMat hStoch).tree.root =
      ⟨⟨⟨0, hT⟩, fun _ ↦ s₀⟩, mem_admissibleTrajFinset.mpr ⟨rfl, fun i ↦ Fin.elim0 i⟩⟩ := rfl

@[simp]
theorem MarkovScenarioTree.ofRowStochastic_stage_val {State : Type*} [Fintype State]
    [DecidableEq State] {s : ℕ} (horizon : ℕ) (hT : 0 < horizon) (s₀ : State)
    (embed : State → Fin s → ℝ) (hembed : Function.Injective embed)
    (stepMat : ℕ → Matrix State State ℝ)
    (hStoch : ∀ t, t + 1 < horizon → stepMat t ∈ Matrix.rowStochastic ℝ State)
    (n : TrajNode horizon s₀ stepMat) :
    ((MarkovScenarioTree.ofRowStochastic horizon hT s₀ embed hembed stepMat hStoch).tree.stage
      n).val = n.1.1.val := rfl

@[simp]
theorem MarkovScenarioTree.ofRowStochastic_prob {State : Type*} [Fintype State]
    [DecidableEq State] {s : ℕ} (horizon : ℕ) (hT : 0 < horizon) (s₀ : State)
    (embed : State → Fin s → ℝ) (hembed : Function.Injective embed)
    (stepMat : ℕ → Matrix State State ℝ)
    (hStoch : ∀ t, t + 1 < horizon → stepMat t ∈ Matrix.rowStochastic ℝ State)
    (n : TrajNode horizon s₀ stepMat) :
    (MarkovScenarioTree.ofRowStochastic horizon hT s₀ embed hembed stepMat hStoch).tree.prob n =
      trajProb n := rfl

@[simp]
theorem MarkovScenarioTree.ofRowStochastic_mcState {State : Type*} [Fintype State]
    [DecidableEq State] {s : ℕ} (horizon : ℕ) (hT : 0 < horizon) (s₀ : State)
    (embed : State → Fin s → ℝ) (hembed : Function.Injective embed)
    (stepMat : ℕ → Matrix State State ℝ)
    (hStoch : ∀ t, t + 1 < horizon → stepMat t ∈ Matrix.rowStochastic ℝ State)
    (n : TrajNode horizon s₀ stepMat) :
    (MarkovScenarioTree.ofRowStochastic horizon hT s₀ embed hembed stepMat hStoch).mcState n =
      embed (n.1.2 ⟨n.1.1.val, Nat.lt_succ_self _⟩) := rfl

@[simp]
theorem MarkovScenarioTree.ofRowStochastic_parent {State : Type*} [Fintype State]
    [DecidableEq State] {s : ℕ} (horizon : ℕ) (hT : 0 < horizon) (s₀ : State)
    (embed : State → Fin s → ℝ) (hembed : Function.Injective embed)
    (stepMat : ℕ → Matrix State State ℝ)
    (hStoch : ∀ t, t + 1 < horizon → stepMat t ∈ Matrix.rowStochastic ℝ State)
    (n : TrajNode horizon s₀ stepMat) :
    (MarkovScenarioTree.ofRowStochastic horizon hT s₀ embed hembed stepMat hStoch).tree.parent n =
      trajParent hT s₀ stepMat n := rfl

theorem MarkovScenarioTree.ofRowStochastic_mcState_parent {State : Type*} [Fintype State]
    [DecidableEq State] {s : ℕ} (horizon : ℕ) (hT : 0 < horizon) (s₀ : State)
    (embed : State → Fin s → ℝ) (hembed : Function.Injective embed)
    (stepMat : ℕ → Matrix State State ℝ)
    (hStoch : ∀ t, t + 1 < horizon → stepMat t ∈ Matrix.rowStochastic ℝ State)
    (n : TrajNode horizon s₀ stepMat) :
    (MarkovScenarioTree.ofRowStochastic horizon hT s₀ embed hembed stepMat hStoch).mcState
      ((MarkovScenarioTree.ofRowStochastic horizon hT s₀ embed hembed stepMat hStoch).tree.parent
        n) =
      if n.1.1.val = 0 then embed s₀
      else embed (n.1.2 ⟨n.1.1.val - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩) := by
  rw [MarkovScenarioTree.ofRowStochastic_parent]
  by_cases h0 : n.1.1.val = 0 <;> simp [trajParent, h0]

end RowStochasticTree

namespace MarkovScenarioTree

variable {N : Type*} [Fintype N] [DecidableEq N] {s : ℕ} (M : MarkovScenarioTree N s)

/-- Flattened MC history vector $m^t(n) = (m_1(\mathsf{r}), \dots, m_t(n)) \in \mathbb{R}^{st}$ at
node `n` in $0$-based stage `t = M.tree.stage n` (dimension `(t.val + 1) * s`). -/
def mcHistoryVec (n : N) : Fin (((M.tree.stage n).val + 1) * s) → ℝ := fun idx ↦
  have hs : 0 < s := Nat.pos_of_mul_pos_left ((Nat.zero_le idx.val).trans_lt idx.isLt)
  M.mcState (M.tree.ancAt n (idx.val / s)) ⟨idx.val % s, Nat.mod_lt _ hs⟩

/-- Definitional unfolding of `mcHistoryVec`. -/
theorem mcHistoryVec_def (n : N) (idx : Fin (((M.tree.stage n).val + 1) * s)) :
    M.mcHistoryVec n idx =
      M.mcState (M.tree.ancAt n (idx.val / s))
        ⟨idx.val % s, Nat.mod_lt _
          (Nat.pos_of_mul_pos_left ((Nat.zero_le idx.val).trans_lt idx.isLt))⟩ := rfl

@[simp]
theorem mcHistoryVec_block (n : N) {τ : ℕ} (hτ : τ ≤ (M.tree.stage n).val) (j : Fin s) :
    M.mcHistoryVec n ⟨τ * s + j.val, by
      calc τ * s + j.val < τ * s + s := Nat.add_lt_add_left j.isLt _
        _ = (τ + 1) * s := by ring
        _ ≤ ((M.tree.stage n).val + 1) * s := Nat.mul_le_mul_right s (by omega)⟩ =
      M.mcState (M.tree.ancAt n τ) j := by
  have hs : 0 < s := j.pos
  have hdiv : (τ * s + j.val) / s = τ := by
    rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (τ * s + j.val) % s = j.val := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [mcHistoryVec_def, hdiv]
  congr 1
  exact Fin.ext hmod

end MarkovScenarioTree

end Papers.arxiv_2207_14779
