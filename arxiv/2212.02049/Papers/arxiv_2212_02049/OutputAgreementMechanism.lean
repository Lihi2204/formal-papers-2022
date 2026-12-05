module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Basar Akbay, Cihan
   Tepedelenlioglu, "Distributed Stochastic Gradient Descent with Cost-Sensitive and Strategic
   Agents", arXiv:2212.02049 (v1), https://arxiv.org/abs/2212.02049. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Papers.arxiv_2212_02049.GradientMoments
import TauCeti.Probability.Moments.SampleMean

/-!
# Output-Agreement Reward Mechanism and Reference Gradient Moments

This module formalizes the output-agreement reward mechanism, expected agent rewards and
utilities, game-theoretic solution concepts (`GameTheory.IsBestResponse`,
`GameTheory.IsNashEquilibrium`, `HasCooperativeEquilibrium`, `IsBudgetBalanced`), and the
expected squared distance between an agent's stochastic gradient and the reference gradient of
the other participating agents.

## Main declarations

* `Papers.arxiv_2212_02049.otherParticipatingAgents`,
  `Papers.arxiv_2212_02049.referenceGrad`, `Papers.arxiv_2212_02049.oaReward`:
  the reference gradient averaged over other participating agents and the output-agreement reward
  mechanism.
* `Papers.arxiv_2212_02049.expectedReward`, `Papers.arxiv_2212_02049.expectedUtility`,
  `Papers.arxiv_2212_02049.HasCooperativeEquilibrium`,
  `Papers.arxiv_2212_02049.IsBudgetBalanced`: expected reward, expected utility, cooperative
  equilibrium (via `GameTheory.IsNashEquilibrium`), and budget balance.
* `Papers.arxiv_2212_02049.oaMechanism_dist_sq_expectation`,
  `Papers.arxiv_2212_02049.expectedReward_oaReward_zero`,
  `Papers.arxiv_2212_02049.expectedReward_oaReward_of_pos`: expected squared distance to the
  reference gradient and closed-form expected reward formulas.

## Source correspondence

Formalized from `03_ProblemFormulation.tex`,
`04_Reward_Mech.tex`, and `App01.tex` (`arXiv:2212.02049v1`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace Papers.arxiv_2212_02049

section MechanismDefinition

/-- Finset of participating agents other than agent `k`. -/
def otherParticipatingAgents {K d : ℕ} (X : Fin K → Option (EuclideanSpace ℝ (Fin d)))
    (k : Fin K) : Finset (Fin K) :=
  Finset.univ.filter fun i ↦ i ≠ k ∧ (X i).isSome

/-- Definitional unfolding of `otherParticipatingAgents`. -/
theorem otherParticipatingAgents_def {K d : ℕ} (X : Fin K → Option (EuclideanSpace ℝ (Fin d)))
    (k : Fin K) :
    otherParticipatingAgents X k = Finset.univ.filter fun i ↦ i ≠ k ∧ (X i).isSome :=
  rfl

/-- Membership characterization for `otherParticipatingAgents`. -/
@[simp, grind =]
theorem mem_otherParticipatingAgents_iff {K d : ℕ}
    (X : Fin K → Option (EuclideanSpace ℝ (Fin d))) (k i : Fin K) :
    i ∈ otherParticipatingAgents X k ↔ i ≠ k ∧ (X i).isSome := by
  simp [otherParticipatingAgents_def]

/-- An agent is never a member of its own `otherParticipatingAgents` set. -/
theorem not_mem_otherParticipatingAgents_self {K d : ℕ}
    (X : Fin K → Option (EuclideanSpace ℝ (Fin d))) (k : Fin K) :
    k ∉ otherParticipatingAgents X k := by
  simp [otherParticipatingAgents_def]

/-- For agent minibatch reports determined by `S : Fin K → Fin (n + 1)`, the set of
participating agents other than `k` consists precisely of those `i ≠ k` with `S i ≠ 0`. -/
theorem otherParticipatingAgents_agentGradReport {K n d : ℕ} {Ω 𝒵 : Type*}
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵) (S : Fin K → Fin (n + 1)) (k : Fin K) (ω : Ω) :
    otherParticipatingAgents
        (fun j ↦ agentGradReport loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω) k =
      Finset.univ.filter fun i ↦ i ≠ k ∧ S i ≠ 0 := by
  ext i
  simp [Fin.val_eq_zero_iff]

/-- Reference gradient for agent `k`: the sample mean of the gradient vectors submitted by
participating agents other than `k` (or `0` when no other agent participates). -/
noncomputable def referenceGrad {K d : ℕ} (X : Fin K → Option (EuclideanSpace ℝ (Fin d)))
    (k : Fin K) : EuclideanSpace ℝ (Fin d) :=
  ((otherParticipatingAgents X k).card : ℝ)⁻¹ •
    ∑ i ∈ otherParticipatingAgents X k, (X i).getD 0

/-- Definitional unfolding of `referenceGrad`. -/
theorem referenceGrad_def {K d : ℕ} (X : Fin K → Option (EuclideanSpace ℝ (Fin d))) (k : Fin K) :
    referenceGrad X k =
      ((otherParticipatingAgents X k).card : ℝ)⁻¹ •
        ∑ i ∈ otherParticipatingAgents X k, (X i).getD 0 :=
  rfl

/-- Output-agreement reward paid to agent `k` given target minibatch size `ν`, single-sample
gradient variance `σSq`, cost function `h`, and round gradient reports `X`. Nonparticipating
agents (`none`) and sole participants receive `0`. -/
noncomputable def oaReward (K : ℕ) {d : ℕ} (h : ℝ → ℝ) (ν : ℕ) (σSq : ℝ) (k : Fin K)
    (X : Fin K → Option (EuclideanSpace ℝ (Fin d))) : ℝ :=
  match X k with
  | none => 0
  | some xk =>
    if (otherParticipatingAgents X k).Nonempty then
      h ν + deriv h ν * ((ν : ℝ) * ((K : ℝ) / ((K : ℝ) - 1)) -
        ((ν : ℝ) ^ 2 / σSq) * ‖xk - referenceGrad X k‖ ^ 2)
    else 0

/-- Definitional unfolding of `oaReward`. -/
theorem oaReward_def (K : ℕ) {d : ℕ} (h : ℝ → ℝ) (ν : ℕ) (σSq : ℝ) (k : Fin K)
    (X : Fin K → Option (EuclideanSpace ℝ (Fin d))) :
    oaReward K h ν σSq k X =
      match X k with
      | none => 0
      | some xk =>
        if (otherParticipatingAgents X k).Nonempty then
          h ν + deriv h ν * ((ν : ℝ) * ((K : ℝ) / ((K : ℝ) - 1)) -
            ((ν : ℝ) ^ 2 / σSq) * ‖xk - referenceGrad X k‖ ^ 2)
        else 0 :=
  rfl

/-- A nonparticipating agent (`X k = none`) receives zero output-agreement reward. -/
@[simp, grind =]
theorem oaReward_none (K : ℕ) {d : ℕ} (h : ℝ → ℝ) (ν : ℕ) (σSq : ℝ) (k : Fin K)
    {X : Fin K → Option (EuclideanSpace ℝ (Fin d))} (hk : X k = none) :
    oaReward K h ν σSq k X = 0 := by
  simp [oaReward_def, hk]

/-- When no other agent participates, agent `k` receives zero output-agreement reward. -/
theorem oaReward_of_other_empty (K : ℕ) {d : ℕ} (h : ℝ → ℝ) (ν : ℕ) (σSq : ℝ) (k : Fin K)
    {X : Fin K → Option (EuclideanSpace ℝ (Fin d))}
    (hother : ¬ (otherParticipatingAgents X k).Nonempty) :
    oaReward K h ν σSq k X = 0 := by
  rw [oaReward_def]
  cases X k <;> simp [hother]

/-- Output-agreement reward formula when agent `k` reports `some xk` and at least one other agent
participates. -/
theorem oaReward_some_of_nonempty (K : ℕ) {d : ℕ} (h : ℝ → ℝ) (ν : ℕ) (σSq : ℝ) (k : Fin K)
    {X : Fin K → Option (EuclideanSpace ℝ (Fin d))} {xk : EuclideanSpace ℝ (Fin d)}
    (hk : X k = some xk) (hother : (otherParticipatingAgents X k).Nonempty) :
    oaReward K h ν σSq k X =
      h ν + deriv h ν * ((ν : ℝ) * ((K : ℝ) / ((K : ℝ) - 1)) -
        ((ν : ℝ) ^ 2 / σSq) * ‖xk - referenceGrad X k‖ ^ 2) := by
  simp [oaReward_def, hk, hother]

end MechanismDefinition

section GameTheoryConcepts

/-- Expected reward of agent `k` under reward mechanism `R` and minibatch size profile `S`. -/
noncomputable def expectedReward {K n d : ℕ} {Ω 𝒵 : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵)
    (R : Fin K → (Fin K → Option (EuclideanSpace ℝ (Fin d))) → ℝ)
    (k : Fin K) (S : Fin K → Fin (n + 1)) : ℝ :=
  ∫ ω, R k (fun j ↦
    agentGradReport loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω) ∂ℙ

/-- Definitional unfolding of `expectedReward`. -/
theorem expectedReward_def {K n d : ℕ} {Ω 𝒵 : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵)
    (R : Fin K → (Fin K → Option (EuclideanSpace ℝ (Fin d))) → ℝ)
    (k : Fin K) (S : Fin K → Fin (n + 1)) :
    expectedReward ℙ loss θ Z R k S =
      ∫ ω, R k (fun j ↦
        agentGradReport loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω) ∂ℙ :=
  rfl

/-- Expected utility of agent `k` under reward mechanism `R`, cost function `h`, and minibatch size
profile `S`: expected reward minus minibatch computation cost `h (S k)`. -/
noncomputable def expectedUtility {K n d : ℕ} {Ω 𝒵 : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵)
    (R : Fin K → (Fin K → Option (EuclideanSpace ℝ (Fin d))) → ℝ)
    (h : ℝ → ℝ) (k : Fin K) (S : Fin K → Fin (n + 1)) : ℝ :=
  expectedReward ℙ loss θ Z R k S - h (S k : ℝ)

/-- Definitional unfolding of `expectedUtility`. -/
theorem expectedUtility_def {K n d : ℕ} {Ω 𝒵 : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵)
    (R : Fin K → (Fin K → Option (EuclideanSpace ℝ (Fin d))) → ℝ)
    (h : ℝ → ℝ) (k : Fin K) (S : Fin K → Fin (n + 1)) :
    expectedUtility ℙ loss θ Z R h k S = expectedReward ℙ loss θ Z R k S - h (S k : ℝ) :=
  rfl

/-- A utility profile has a cooperative equilibrium at minibatch size `ν` if the uniform profile
`fun _ ↦ ν` is a Nash equilibrium (`GameTheory.IsNashEquilibrium`). -/
def HasCooperativeEquilibrium {K n : ℕ} (u : Fin K → (Fin K → Fin (n + 1)) → ℝ)
    (ν : Fin (n + 1)) : Prop :=
  GameTheory.IsNashEquilibrium u (fun _ ↦ ν)

/-- Definitional characterization of `HasCooperativeEquilibrium`. -/
theorem hasCooperativeEquilibrium_def {K n : ℕ} (u : Fin K → (Fin K → Fin (n + 1)) → ℝ)
    (ν : Fin (n + 1)) :
    HasCooperativeEquilibrium u ν ↔ GameTheory.IsNashEquilibrium u (fun _ ↦ ν) :=
  Iff.rfl

/-- Equivalence characterization of `HasCooperativeEquilibrium`. -/
@[simp, grind =]
theorem hasCooperativeEquilibrium_iff {K n : ℕ} (u : Fin K → (Fin K → Fin (n + 1)) → ℝ)
    (ν : Fin (n + 1)) :
    HasCooperativeEquilibrium u ν ↔ GameTheory.IsNashEquilibrium u (fun _ ↦ ν) :=
  Iff.rfl

/-- An expected reward profile is budget balanced at cooperative minibatch size `ν` if every agent
receives expected reward equal to its cost `h ν` under the uniform profile `fun _ ↦ ν`. -/
def IsBudgetBalanced {K n : ℕ} (expR : Fin K → (Fin K → Fin (n + 1)) → ℝ)
    (h : ℝ → ℝ) (ν : Fin (n + 1)) : Prop :=
  ∀ k : Fin K, expR k (fun _ ↦ ν) = h (ν : ℝ)

/-- Definitional characterization of `IsBudgetBalanced`. -/
theorem isBudgetBalanced_def {K n : ℕ} (expR : Fin K → (Fin K → Fin (n + 1)) → ℝ)
    (h : ℝ → ℝ) (ν : Fin (n + 1)) :
    IsBudgetBalanced expR h ν ↔ ∀ k : Fin K, expR k (fun _ ↦ ν) = h (ν : ℝ) :=
  Iff.rfl

/-- Equivalence characterization of `IsBudgetBalanced`. -/
@[simp, grind =]
theorem isBudgetBalanced_iff {K n : ℕ} (expR : Fin K → (Fin K → Fin (n + 1)) → ℝ)
    (h : ℝ → ℝ) (ν : Fin (n + 1)) :
    IsBudgetBalanced expR h ν ↔ ∀ k : Fin K, expR k (fun _ ↦ ν) = h (ν : ℝ) :=
  Iff.rfl

end GameTheoryConcepts

section ReferenceGradientMoments

private lemma referenceGrad_agentGradReport_eq {K n d : ℕ} {Ω 𝒵 : Type*}
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵) (S : Fin K → Fin (n + 1)) (k : Fin K) (ω : Ω) :
    referenceGrad
        (fun j ↦ agentGradReport loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω) k =
      ((Finset.univ.filter fun i ↦ i ≠ k ∧ S i ≠ 0).card : ℝ)⁻¹ •
        ∑ i ∈ Finset.univ.filter fun i ↦ i ≠ k ∧ S i ≠ 0,
          agentStochGradVec loss θ Z i (S i) (Nat.lt_succ_iff.mp (S i).isLt) ω := by
  rw [referenceGrad_def, otherParticipatingAgents_agentGradReport]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi0 : (S i : ℕ) ≠ 0 := mt Fin.val_eq_zero_iff.1 (Finset.mem_filter.1 hi).2.2
  rw [agentGradReport_of_ne_zero loss θ Z i (S i) hi0 (Nat.lt_succ_iff.mp (S i).isLt) ω]
  rfl

/-- The difference between agent `k`'s empirical stochastic gradient and the reference gradient of
the other participating agents belongs to `L²(ℙ)`. -/
theorem memLp_agentStochGradVec_sub_referenceGrad {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵)
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hg : MemLp (sampleGrad loss θ) 2 𝒟) (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (k : Fin K) (S : Fin K → Fin (n + 1)) :
    MemLp (fun ω ↦
      agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω -
        referenceGrad
          (fun j ↦ agentGradReport loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω) k) 2 ℙ := by
  simp_rw [referenceGrad_agentGradReport_eq]
  refine (memLp_agentStochGradVec ℙ 𝒟 loss θ hg Z hZ_law k (S k)
    (Nat.lt_succ_iff.mp (S k).isLt)).sub ?_
  exact (memLp_finsetSum (Finset.univ.filter fun i ↦ i ≠ k ∧ S i ≠ 0) fun i _ ↦
    memLp_agentStochGradVec ℙ 𝒟 loss θ hg Z hZ_law i (S i)
      (Nat.lt_succ_iff.mp (S i).isLt)).const_smul
    (((Finset.univ.filter fun i ↦ i ≠ k ∧ S i ≠ 0).card : ℝ)⁻¹)

/-- Expected squared distance between agent `k`'s stochastic gradient and the reference gradient of
the other participating agents when `S k ≠ 0` and at least one other agent participates. -/
theorem oaMechanism_dist_sq_expectation {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟]
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟)
    (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_indep : ProbabilityTheory.iIndepFun (Function.uncurry Z) ℙ)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (k : Fin K) (S : Fin K → Fin (n + 1)) (hk : S k ≠ 0)
    (hother : ∃ i : Fin K, i ≠ k ∧ S i ≠ 0) :
    (∫ ω, ‖agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω -
      referenceGrad
        (fun j ↦ agentGradReport loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω) k‖ ^ 2 ∂ℙ) =
      singleSampleGradVar loss 𝒟 θ / (S k : ℝ) +
        (((Finset.univ.filter fun i ↦ i ≠ k ∧ S i ≠ 0).card : ℝ) ^ 2)⁻¹ *
          ∑ i ∈ Finset.univ.filter (fun i ↦ i ≠ k ∧ S i ≠ 0),
            singleSampleGradVar loss 𝒟 θ / (S i : ℝ) := by
  set m := populationGrad loss 𝒟 θ
  set Q := Finset.univ.filter fun i ↦ i ≠ k ∧ S i ≠ 0
  have hkQ : k ∉ Q := by simp [Q]
  have hQ_ne : Q.Nonempty := by
    rcases hother with ⟨i, hik, hi0⟩
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hik, hi0⟩⟩
  have hQ_card0 : (Q.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hQ_ne.card_pos.ne'
  let V : Fin K → Ω → EuclideanSpace ℝ (Fin d) := fun j ω ↦
    if j = k then
      agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω - m
    else
      (-(Q.card : ℝ)⁻¹) •
        (agentStochGradVec loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω - m)
  have hsum_eq : ∀ ω,
      agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω -
        referenceGrad
          (fun j ↦ agentGradReport loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω) k =
        ∑ j ∈ insert k Q, V j ω := by
    intro ω
    rw [Finset.sum_insert hkQ, referenceGrad_agentGradReport_eq]
    have hVk : V k ω =
        agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω - m := by
      simp [V]
    have hVQ : ∑ i ∈ Q, V i ω =
        -((Q.card : ℝ)⁻¹ • ∑ i ∈ Q,
          agentStochGradVec loss θ Z i (S i) (Nat.lt_succ_iff.mp (S i).isLt) ω) + m := by
      have hcongr : ∑ i ∈ Q, V i ω = ∑ i ∈ Q, (-(Q.card : ℝ)⁻¹) •
          (agentStochGradVec loss θ Z i (S i) (Nat.lt_succ_iff.mp (S i).isLt) ω - m) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≠ k := (Finset.mem_filter.1 hi).2.1
        simp [V, hik]
      rw [hcongr, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℝ Q.card, smul_sub]
      simp only [neg_smul, sub_neg_eq_add, inv_smul_smul₀ hQ_card0, add_comm]
    rw [hVk, hVQ]
    abel
  simp_rw [hsum_eq]
  have hmem : ∀ j ∈ insert k Q, MemLp (V j) 2 ℙ := by
    intro j _
    by_cases hjk : j = k
    · subst hjk
      have hsub : V j = fun ω ↦
          agentStochGradVec loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω - m := by
        ext ω
        simp [V]
      rw [hsub]
      exact (memLp_agentStochGradVec ℙ 𝒟 loss θ hg Z hZ_law j (S j)
        (Nat.lt_succ_iff.mp (S j).isLt)).sub (memLp_const m)
    · have hsub : V j = fun ω ↦ (-(Q.card : ℝ)⁻¹) •
          (agentStochGradVec loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω - m) := by
        ext ω
        simp [V, hjk]
      rw [hsub]
      exact ((memLp_agentStochGradVec ℙ 𝒟 loss θ hg Z hZ_law j (S j)
        (Nat.lt_succ_iff.mp (S j).isLt)).sub (memLp_const m)).const_smul (-(Q.card : ℝ)⁻¹)
  have hmean : ∀ j ∈ insert k Q, ∫ ω, V j ω ∂ℙ = 0 := by
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hjQ
    · have hk_pos : 0 < (S j : ℕ) := Nat.pos_of_ne_zero (mt Fin.val_eq_zero_iff.1 hk)
      simp only [V, ↓reduceIte]
      rw [integral_sub
        ((memLp_agentStochGradVec ℙ 𝒟 loss θ hg Z hZ_law j (S j)
          (Nat.lt_succ_iff.mp (S j).isLt)).integrable one_le_two)
        (integrable_const m),
        integral_agentStochGradVec_eq ℙ 𝒟 loss θ hloss hg Z hZ_law j hk_pos
          (Nat.lt_succ_iff.mp (S j).isLt)]
      simp [m]
    · have hjk : j ≠ k := (Finset.mem_filter.1 hjQ).2.1
      have hj_pos : 0 < (S j : ℕ) :=
        Nat.pos_of_ne_zero (mt Fin.val_eq_zero_iff.1 (Finset.mem_filter.1 hjQ).2.2)
      simp only [V, hjk, ↓reduceIte]
      rw [integral_smul, integral_sub
        ((memLp_agentStochGradVec ℙ 𝒟 loss θ hg Z hZ_law j (S j)
          (Nat.lt_succ_iff.mp (S j).isLt)).integrable one_le_two)
        (integrable_const m),
        integral_agentStochGradVec_eq ℙ 𝒟 loss θ hloss hg Z hZ_law j hj_pos
          (Nat.lt_succ_iff.mp (S j).isLt)]
      simp [m]
  have hindep : Set.Pairwise ↑(insert k Q) fun j₁ j₂ ↦
      ProbabilityTheory.IndepFun (V j₁) (V j₂) ℙ := by
    intro j₁ _ j₂ _ hj
    have hind := indepFun_agentStochGradVec ℙ 𝒟 loss θ hg Z hZ_indep hZ_law hj
      (S j₁) (S j₂) (Nat.lt_succ_iff.mp (S j₁).isLt) (Nat.lt_succ_iff.mp (S j₂).isLt)
    by_cases h1 : j₁ = k <;> by_cases h2 : j₂ = k
    · exact absurd (h1.trans h2.symm) hj
    · have hV₁ : V j₁ = fun ω ↦
          agentStochGradVec loss θ Z j₁ (S j₁) (Nat.lt_succ_iff.mp (S j₁).isLt) ω - m := by
        ext ω
        simp [V, h1]
      have hV₂ : V j₂ = fun ω ↦ (-(Q.card : ℝ)⁻¹) •
          (agentStochGradVec loss θ Z j₂ (S j₂) (Nat.lt_succ_iff.mp (S j₂).isLt) ω - m) := by
        ext ω
        simp [V, h2]
      rw [hV₁, hV₂]
      exact hind.comp (measurable_sub_const m)
        ((measurable_sub_const m).const_smul (-(Q.card : ℝ)⁻¹))
    · have hV₁ : V j₁ = fun ω ↦ (-(Q.card : ℝ)⁻¹) •
          (agentStochGradVec loss θ Z j₁ (S j₁) (Nat.lt_succ_iff.mp (S j₁).isLt) ω - m) := by
        ext ω
        simp [V, h1]
      have hV₂ : V j₂ = fun ω ↦
          agentStochGradVec loss θ Z j₂ (S j₂) (Nat.lt_succ_iff.mp (S j₂).isLt) ω - m := by
        ext ω
        simp [V, h2]
      rw [hV₁, hV₂]
      exact hind.comp ((measurable_sub_const m).const_smul (-(Q.card : ℝ)⁻¹))
        (measurable_sub_const m)
    · have hV₁ : V j₁ = fun ω ↦ (-(Q.card : ℝ)⁻¹) •
          (agentStochGradVec loss θ Z j₁ (S j₁) (Nat.lt_succ_iff.mp (S j₁).isLt) ω - m) := by
        ext ω
        simp [V, h1]
      have hV₂ : V j₂ = fun ω ↦ (-(Q.card : ℝ)⁻¹) •
          (agentStochGradVec loss θ Z j₂ (S j₂) (Nat.lt_succ_iff.mp (S j₂).isLt) ω - m) := by
        ext ω
        simp [V, h2]
      rw [hV₁, hV₂]
      exact hind.comp ((measurable_sub_const m).const_smul (-(Q.card : ℝ)⁻¹))
        ((measurable_sub_const m).const_smul (-(Q.card : ℝ)⁻¹))
  rw [TauCeti.integral_norm_sum_sq_of_pairwise_indepFun hmem hmean hindep, Finset.sum_insert hkQ]
  have hk_pos : 0 < (S k : ℕ) := Nat.pos_of_ne_zero (mt Fin.val_eq_zero_iff.1 hk)
  have hterm_k : ∫ ω, ‖V k ω‖ ^ 2 ∂ℙ = singleSampleGradVar loss 𝒟 θ / (S k : ℝ) := by
    simp only [V, ↓reduceIte]
    exact integral_norm_agentStochGradVec_sub_sq_eq ℙ 𝒟 loss θ hloss hg Z hZ_indep hZ_law
      k hk_pos (Nat.lt_succ_iff.mp (S k).isLt)
  have hterm_Q : ∑ i ∈ Q, ∫ ω, ‖V i ω‖ ^ 2 ∂ℙ =
      ((Q.card : ℝ) ^ 2)⁻¹ * ∑ i ∈ Q, singleSampleGradVar loss 𝒟 θ / (S i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := (Finset.mem_filter.1 hi).2.1
    have hi_pos : 0 < (S i : ℕ) :=
      Nat.pos_of_ne_zero (mt Fin.val_eq_zero_iff.1 (Finset.mem_filter.1 hi).2.2)
    have hnorm : ∀ ω, ‖V i ω‖ ^ 2 = ((Q.card : ℝ) ^ 2)⁻¹ *
        ‖agentStochGradVec loss θ Z i (S i) (Nat.lt_succ_iff.mp (S i).isLt) ω - m‖ ^ 2 := by
      intro ω
      simp [V, hik, norm_smul, mul_pow]
    simp_rw [hnorm]
    rw [integral_const_mul, integral_norm_agentStochGradVec_sub_sq_eq ℙ 𝒟 loss θ hloss hg Z
      hZ_indep hZ_law i hi_pos (Nat.lt_succ_iff.mp (S i).isLt)]
  rw [hterm_k, hterm_Q]

/-- When agent `k` chooses minibatch size `0`, its expected output-agreement reward is `0`. -/
theorem expectedReward_oaReward_zero {K n d : ℕ} {Ω 𝒵 : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵) (h : ℝ → ℝ) (ν : ℕ) (σSq : ℝ)
    (k : Fin K) (S : Fin K → Fin (n + 1)) (hk : S k = 0) :
    expectedReward ℙ loss θ Z (oaReward K h ν σSq) k S = 0 := by
  rw [expectedReward_def]
  have hrep : ∀ ω, oaReward K h ν σSq k
      (fun j ↦ agentGradReport loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω) = 0 := by
    intro ω
    refine oaReward_none K h ν σSq k ?_
    simp [hk]
  simp [hrep]

/-- Formula for an agent's expected output-agreement reward when both the agent and at least one
other agent choose nonzero minibatch sizes. -/
theorem expectedReward_oaReward_of_pos {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟]
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟)
    (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_indep : ProbabilityTheory.iIndepFun (Function.uncurry Z) ℙ)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (h : ℝ → ℝ) (ν : ℕ) (σSq : ℝ) (k : Fin K)
    (S : Fin K → Fin (n + 1)) (hk : S k ≠ 0)
    (hother : ∃ i : Fin K, i ≠ k ∧ S i ≠ 0) :
    expectedReward ℙ loss θ Z (oaReward K h ν σSq) k S =
      h ν + deriv h ν * ((ν : ℝ) * ((K : ℝ) / ((K : ℝ) - 1)) -
        ((ν : ℝ) ^ 2 / σSq) *
          (singleSampleGradVar loss 𝒟 θ / (S k : ℝ) +
            (((Finset.univ.filter fun i ↦ i ≠ k ∧ S i ≠ 0).card : ℝ) ^ 2)⁻¹ *
              ∑ i ∈ Finset.univ.filter (fun i ↦ i ≠ k ∧ S i ≠ 0),
                singleSampleGradVar loss 𝒟 θ / (S i : ℝ))) := by
  rw [expectedReward_def]
  have hk0 : (S k : ℕ) ≠ 0 := mt Fin.val_eq_zero_iff.1 hk
  have hpoint : ∀ ω, oaReward K h ν σSq k
      (fun j ↦ agentGradReport loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω) =
      h ν + deriv h ν * ((ν : ℝ) * ((K : ℝ) / ((K : ℝ) - 1)) -
        ((ν : ℝ) ^ 2 / σSq) *
          ‖agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω -
            referenceGrad
              (fun j ↦ agentGradReport loss θ Z j (S j)
                (Nat.lt_succ_iff.mp (S j).isLt) ω) k‖ ^ 2) := by
    intro ω
    have hrepk : agentGradReport loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω =
        some (agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω) :=
      agentGradReport_of_ne_zero loss θ Z k (S k) hk0 (Nat.lt_succ_iff.mp (S k).isLt) ω
    have hne : (otherParticipatingAgents
        (fun j ↦ agentGradReport loss θ Z j (S j)
          (Nat.lt_succ_iff.mp (S j).isLt) ω) k).Nonempty := by
      rw [otherParticipatingAgents_agentGradReport]
      rcases hother with ⟨i, hik, hi0⟩
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hik, hi0⟩⟩
    exact oaReward_some_of_nonempty K h ν σSq k hrepk hne
  simp_rw [hpoint]
  have hmem : MemLp (fun ω ↦
      agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω -
        referenceGrad
          (fun j ↦ agentGradReport loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω) k) 2 ℙ :=
    memLp_agentStochGradVec_sub_referenceGrad ℙ 𝒟 loss θ hg Z hZ_law k S
  have hint_sq : Integrable (fun ω ↦
      ‖agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω -
        referenceGrad
          (fun j ↦ agentGradReport loss θ Z j (S j)
            (Nat.lt_succ_iff.mp (S j).isLt) ω) k‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have hint_mul : Integrable (fun ω ↦ ((ν : ℝ) ^ 2 / σSq) *
      ‖agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω -
        referenceGrad
          (fun j ↦ agentGradReport loss θ Z j (S j)
            (Nat.lt_succ_iff.mp (S j).isLt) ω) k‖ ^ 2) ℙ :=
    hint_sq.const_mul _
  have hint_sub : Integrable (fun ω ↦ (ν : ℝ) * ((K : ℝ) / ((K : ℝ) - 1)) -
      ((ν : ℝ) ^ 2 / σSq) *
        ‖agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω -
          referenceGrad
            (fun j ↦ agentGradReport loss θ Z j (S j)
              (Nat.lt_succ_iff.mp (S j).isLt) ω) k‖ ^ 2) ℙ :=
    (integrable_const _).sub hint_mul
  rw [integral_add (integrable_const _) (hint_sub.const_mul _), integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul,
    integral_sub (integrable_const _) hint_mul, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul, integral_const_mul,
    oaMechanism_dist_sq_expectation ℙ 𝒟 loss θ hloss hg Z hZ_indep hZ_law k S hk hother]

end ReferenceGradientMoments

end Papers.arxiv_2212_02049
