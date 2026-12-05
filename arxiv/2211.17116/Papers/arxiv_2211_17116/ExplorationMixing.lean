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

public import Papers.arxiv_2211_17116.InteractionMatrices
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.Coupling.PseudoMinorization
public import PaperLib.Probability.MarkovChain.OcinneidePerturbation
public import PaperLib.Analysis.OperatorSpace.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exploration Policies, Matrix Perturbation, and Geometric Mixing

This module formalizes the exploration policy class $\Pi_\delta$, the induced state and
state-action Markov chain transition matrices, Assumption `as:MC` (`HasExplorativeBasePolicy`),
the policy-to-transition and stationary-distribution perturbation lemmas (`le:1`, `le:2`, `le:3`),
Proposition `prop:exploration` (primitivity, uniform stationary lower bound, and uniform geometric
mixing on $\Pi_\delta$), and Lemma `network-assp:geometric-mixing` (geometric mixing of the
state-action chain and positivity of the $\beta$-hop marginal stationary infimum $\xi(\sigma,\beta)$
for all $\sigma$-regular policies) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_17116.PiDelta`,
  `Papers.arxiv_2211_17116.mem_piDelta_of_isPolicySigmaRegular`: uniform action lower-bound
  policy class $\Pi_\delta$ and inclusion of $\sigma$-regular policies.
* `Papers.arxiv_2211_17116.NetworkMDP.inducedTransMat`,
  `Papers.arxiv_2211_17116.NetworkMDP.stateActionTransMat`,
  `Papers.arxiv_2211_17116.HasExplorativeBasePolicy`: induced Markov transition matrices and
  Assumption `as:MC`.
* `Papers.arxiv_2211_17116.NetworkMDP.inducedTransMat_rowL1_le`,
  `Papers.arxiv_2211_17116.l2OpNorm_le_sqrt_card_of_isStochasticMatrix`,
  `Papers.arxiv_2211_17116.stationaryDist_l2_lipschitz`,
  `Papers.arxiv_2211_17116.min_component_lipschitz`: Lemmas `le:1`, `le:2`, and `le:3`.
* `Papers.arxiv_2211_17116.NetworkMDP.isPrimitive_inducedTransMat_of_mem_piDelta`,
  `Papers.arxiv_2211_17116.NetworkMDP.inducedStationaryDist_pos_uniform`,
  `Papers.arxiv_2211_17116.NetworkMDP.muMin_pos`,
  `Papers.arxiv_2211_17116.NetworkMDP.inducedTransMat_geometric_mixing`: Parts (1)-(3) of
  Proposition `prop:exploration`.
* `Papers.arxiv_2211_17116.NetworkMDP.stateActionStationary`,
  `Papers.arxiv_2211_17116.NetworkMDP.betaHopMarginalDist`,
  `Papers.arxiv_2211_17116.NetworkMDP.xiMix`,
  `Papers.arxiv_2211_17116.NetworkMDP.stateAction_geometric_mixing`: Lemma
  `network-assp:geometric-mixing`.

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`):

* Section 4.2:  (`HasExplorativeBasePolicy`),
   (`NetworkMDP.stateAction_geometric_mixing`,
  `NetworkMDP.betaHopMarginalDist`, `NetworkMDP.xiMix`).
* Appendix D: $\Pi_\delta$ (`PiDelta`),
   (Parts 1-3),  (`NetworkMDP.inducedTransMat_rowL1_le`),
   (`stationaryDist_l2_lipschitz`), and  (`min_component_lipschitz`).

## Implementation notes

* In the proof of , the paper bounds $\|P_1^{t-i}\|_2$ and $\|P_2^{i-1}\|_2$ by
  $N_{\max} := \max_{P \in P_{\Pi_\delta}} \|P\|_2$; here we prove the exact statement of
   (`stationaryDist_l2_lipschitz`) directly via the unconditional bound
  $\|P^k\|_2 \le \sqrt{|\mathcal{S}|}$ valid for every stochastic matrix $P$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Matrix Topology
open Finset Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2211_17116

section ExplorationClass

/-- The $\delta$-explorative policy class $\Pi_\delta = \{\zeta \in \Delta_{\mathrm{policy}}
\mid \forall s, a,\, \delta \le \zeta(a \mid s)\}$. -/
def PiDelta {V : Type*} (S A : V → Type*) [Fintype V] [∀ i, Fintype (A i)] (δ : ℝ) :
    Set (Policy V S A) :=
  {ζ : Policy V S A | ∀ s : JointState S, ∀ a : JointAction A,
    δ ≤ (jointPolicyDist ζ s a).toReal}

lemma piDelta_def {V : Type*} (S A : V → Type*) [Fintype V] [∀ i, Fintype (A i)] (δ : ℝ) :
    PiDelta S A δ = {ζ : Policy V S A | ∀ s : JointState S, ∀ a : JointAction A,
      δ ≤ (jointPolicyDist ζ s a).toReal} :=
  rfl

@[simp, grind =]
lemma mem_piDelta_iff {V : Type*} {S A : V → Type*} [Fintype V] [∀ i, Fintype (A i)]
    {δ : ℝ} {ζ : Policy V S A} :
    ζ ∈ PiDelta S A δ ↔ ∀ s : JointState S, ∀ a : JointAction A,
      δ ≤ (jointPolicyDist ζ s a).toReal :=
  Iff.rfl

lemma piDelta_mono {V : Type*} (S A : V → Type*) [Fintype V] [∀ i, Fintype (A i)]
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) : PiDelta S A δ₂ ⊆ PiDelta S A δ₁ :=
  fun _ hζ s a ↦ hδ.trans (hζ s a)

lemma inv_exp_card_mul_prod_card_pos {V : Type*} [Fintype V] (A : V → Type*)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (σ : ℝ) :
    0 < (Real.exp ((Fintype.card V : ℝ) * σ) * ∏ i : V, (Fintype.card (A i) : ℝ))⁻¹ :=
  inv_pos.mpr (mul_pos (Real.exp_pos _)
    (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr Fintype.card_pos))

/-- Every $\sigma$-regular policy belongs to $\Pi_\delta$ with
$\delta = (e^{n\sigma} \prod_{i \in V} |\mathcal{A}_i|)^{-1}$. -/
theorem mem_piDelta_of_isPolicySigmaRegular {V : Type*} {S A : V → Type*}
    [Fintype V] [∀ i, Fintype (A i)] {σ : ℝ} {ζ : Policy V S A}
    (hζ : IsPolicySigmaRegular σ ζ) :
    ζ ∈ PiDelta S A
      ((Real.exp ((Fintype.card V : ℝ) * σ) * ∏ i : V, (Fintype.card (A i) : ℝ))⁻¹) := by
  rw [mem_piDelta_iff]
  intro s a
  rw [toReal_jointPolicyDist_apply]
  have hprod : (∏ i : V, ((Fintype.card (A i) : ℝ) * Real.exp σ)⁻¹) ≤
      ∏ i : V, (ζ i s (a i)).toReal :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ (hζ i s).ge_inv_card_mul_exp (a i)
  have hrew : (∏ i : V, ((Fintype.card (A i) : ℝ) * Real.exp σ)⁻¹) =
      (Real.exp ((Fintype.card V : ℝ) * σ) * ∏ i : V, (Fintype.card (A i) : ℝ))⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← Real.exp_nat_mul, mul_comm]
  exact hrew ▸ hprod

lemma uniformPolicy_isPolicySigmaRegular {V : Type*} (S A : V → Type*)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {σ : ℝ} (hσ : 0 ≤ σ) :
    IsPolicySigmaRegular σ (fun i (_ : JointState S) ↦ PMF.uniformFintype (A i)) :=
  fun _ _ ↦ isSigmaRegular_uniformFintype hσ

end ExplorationClass

section InducedMatrices

variable {V : Type*} {G : SimpleGraph V} {S A : V → Type*} (M : NetworkMDP V G S A)

/-- Policy-induced Markov transition matrix $P_\zeta(s, s') = (P^\zeta(s' \mid s)).\mathrm{toReal}$
on joint states. -/
noncomputable def NetworkMDP.inducedTransMat [Fintype V] [∀ i, Fintype (S i)]
    [∀ i, Fintype (A i)] (ζ : Policy V S A) : Matrix (JointState S) (JointState S) ℝ :=
  Matrix.of fun s s' ↦ (M.inducedTrans ζ s s').toReal

lemma NetworkMDP.inducedTransMat_def [Fintype V] [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (ζ : Policy V S A) :
    M.inducedTransMat ζ = Matrix.of fun s s' ↦ (M.inducedTrans ζ s s').toReal :=
  rfl

@[simp, grind =]
lemma NetworkMDP.inducedTransMat_apply [Fintype V] [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (ζ : Policy V S A) (s s' : JointState S) :
    M.inducedTransMat ζ s s' = (M.inducedTrans ζ s s').toReal :=
  rfl

lemma NetworkMDP.inducedTransMat_apply_eq_sum [Fintype V] [DecidableEq V] [∀ i, Fintype (S i)]
    [∀ i, Fintype (A i)] (ζ : Policy V S A) (s s' : JointState S) :
    M.inducedTransMat ζ s s' =
      ∑ a : JointAction A, (jointPolicyDist ζ s a).toReal * (M.globalTrans s a s').toReal := by
  rw [NetworkMDP.inducedTransMat_apply, NetworkMDP.inducedTrans_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top ((jointPolicyDist ζ s).apply_ne_top _)
      ((M.globalTrans s a).apply_ne_top _)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

lemma NetworkMDP.isStochasticMatrix_inducedTransMat [Fintype V] [DecidableEq V]
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] (ζ : Policy V S A) :
    IsStochasticMatrix (M.inducedTransMat ζ) :=
  ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun s ↦ PMF.sum_toReal_eq_one (M.inducedTrans ζ s)⟩

/-- Row-stochastic $\mathbb{R}_{\ge 0}$-valued matrix associated to `M.inducedTransMat ζ`. -/
noncomputable def NetworkMDP.inducedTransRowStochastic [Fintype V] [DecidableEq V]
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [DecidableEq (JointState S)] (ζ : Policy V S A) :
    Matrix.rowStochastic ℝ≥0 (JointState S) :=
  ⟨Matrix.of fun s s' ↦ (M.inducedTrans ζ s s').toNNReal, by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun s ↦ NNReal.coe_injective ?_⟩
    push_cast
    exact PMF.sum_toReal_eq_one (M.inducedTrans ζ s)⟩

lemma NetworkMDP.inducedTransRowStochastic_val_map [Fintype V] [DecidableEq V]
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [DecidableEq (JointState S)] (ζ : Policy V S A) :
    (M.inducedTransRowStochastic ζ).val.map NNReal.toRealHom = M.inducedTransMat ζ := by
  ext s s'
  rfl

/-- Policy-induced state-action Markov transition matrix on $\mathcal{S} \times \mathcal{A}$:
$P^{\mathrm{sa}}_\zeta((s, a), (s', a')) = P(s' \mid s, a)\,\zeta(a' \mid s')$. -/
noncomputable def NetworkMDP.stateActionTransMat [Fintype V] [∀ i, Fintype (S i)]
    [∀ i, Fintype (A i)] (ζ : Policy V S A) :
    Matrix (JointState S × JointAction A) (JointState S × JointAction A) ℝ :=
  Matrix.of fun z z' ↦ (M.globalTrans z.1 z.2 z'.1).toReal * (jointPolicyDist ζ z'.1 z'.2).toReal

lemma NetworkMDP.stateActionTransMat_def [Fintype V] [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (ζ : Policy V S A) :
    M.stateActionTransMat ζ =
      Matrix.of fun z z' ↦
        (M.globalTrans z.1 z.2 z'.1).toReal * (jointPolicyDist ζ z'.1 z'.2).toReal :=
  rfl

@[simp, grind =]
lemma NetworkMDP.stateActionTransMat_apply [Fintype V] [∀ i, Fintype (S i)]
    [∀ i, Fintype (A i)] (ζ : Policy V S A) (z z' : JointState S × JointAction A) :
    M.stateActionTransMat ζ z z' =
      (M.globalTrans z.1 z.2 z'.1).toReal * (jointPolicyDist ζ z'.1 z'.2).toReal :=
  rfl

lemma NetworkMDP.isStochasticMatrix_stateActionTransMat [Fintype V] [DecidableEq V]
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] (ζ : Policy V S A) :
    IsStochasticMatrix (M.stateActionTransMat ζ) := by
  refine ⟨fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, fun z ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [NetworkMDP.stateActionTransMat_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one,
    mul_one, PMF.sum_toReal_eq_one]

/-- Row-stochastic $\mathbb{R}_{\ge 0}$-valued matrix associated to `M.stateActionTransMat ζ`. -/
noncomputable def NetworkMDP.stateActionRowStochastic [Fintype V] [DecidableEq V]
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [DecidableEq (JointState S × JointAction A)]
    (ζ : Policy V S A) :
    Matrix.rowStochastic ℝ≥0 (JointState S × JointAction A) :=
  ⟨Matrix.of fun z z' ↦
      (M.globalTrans z.1 z.2 z'.1).toNNReal * (jointPolicyDist ζ z'.1 z'.2).toNNReal, by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun z ↦ NNReal.coe_injective ?_⟩
    push_cast
    exact (M.isStochasticMatrix_stateActionTransMat ζ).row_sum z⟩

/-- Explicit $(t + 1)$-step transition formula linking `stateActionTransMat ζ` to powers of
`inducedTransMat ζ`. -/
theorem NetworkMDP.stateActionTransMat_pow_succ [Fintype V] [DecidableEq V]
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [DecidableEq (JointState S)]
    [DecidableEq (JointAction A)] (ζ : Policy V S A) (t : ℕ) (s s' : JointState S)
    (a a' : JointAction A) :
    ((M.stateActionTransMat ζ) ^ (t + 1)) (s, a) (s', a') =
      (∑ s₁ : JointState S, (M.globalTrans s a s₁).toReal *
        ((M.inducedTransMat ζ) ^ t) s₁ s') * (jointPolicyDist ζ s' a').toReal := by
  induction t generalizing s' a' with
  | zero =>
    rw [zero_add, pow_one, pow_zero, NetworkMDP.stateActionTransMat_apply]
    simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    have hsum : ∑ s₂ : JointState S, ∑ a₂ : JointAction A,
          ((M.stateActionTransMat ζ) ^ (t + 1)) (s, a) (s₂, a₂) *
            M.stateActionTransMat ζ (s₂, a₂) (s', a') =
        (∑ s₂ : JointState S,
          (∑ s₁ : JointState S, (M.globalTrans s a s₁).toReal *
            ((M.inducedTransMat ζ) ^ t) s₁ s₂) * M.inducedTransMat ζ s₂ s') *
          (jointPolicyDist ζ s' a').toReal := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      rw [M.inducedTransMat_apply_eq_sum ζ s₂ s', Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [ih s₂ a₂, NetworkMDP.stateActionTransMat_apply]
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, pow_succ, Matrix.mul_apply]

/-- Assumption `as:MC`: there exists a base policy $\zeta_b$ whose induced state Markov chain
transition matrix $P_{\zeta_b}$ is primitive (equivalently, irreducible and aperiodic). -/
def HasExplorativeBasePolicy [Fintype V] [DecidableEq V] [∀ i, Fintype (S i)]
    [∀ i, Fintype (A i)] [DecidableEq (JointState S)] (M : NetworkMDP V G S A) : Prop :=
  ∃ ζb : Policy V S A, (M.inducedTransMat ζb).IsPrimitive

lemma hasExplorativeBasePolicy_def [Fintype V] [DecidableEq V] [∀ i, Fintype (S i)]
    [∀ i, Fintype (A i)] [DecidableEq (JointState S)] (M : NetworkMDP V G S A) :
    HasExplorativeBasePolicy M =
      ∃ ζb : Policy V S A, (M.inducedTransMat ζb).IsPrimitive :=
  rfl

@[simp, grind =]
lemma hasExplorativeBasePolicy_iff [Fintype V] [DecidableEq V] [∀ i, Fintype (S i)]
    [∀ i, Fintype (A i)] [DecidableEq (JointState S)] (M : NetworkMDP V G S A) :
    HasExplorativeBasePolicy M ↔
      ∃ ζb : Policy V S A, (M.inducedTransMat ζb).IsPrimitive :=
  Iff.rfl

lemma hasExplorativeBasePolicy_iff_isIrreducible_and_isAperiodic [Fintype V] [DecidableEq V]
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [DecidableEq (JointState S)]
    (M : NetworkMDP V G S A) :
    HasExplorativeBasePolicy M ↔
      ∃ ζb : Policy V S A,
        (M.inducedTransMat ζb).IsIrreducible ∧ (M.inducedTransMat ζb).IsAperiodic := by
  simp only [hasExplorativeBasePolicy_iff, Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic]

end InducedMatrices

section PerturbationLemmas

/-- **Lemma `le:1`** (row-wise $\ell_1$ contraction): each row of `M.inducedTransMat ζ₁ -
M.inducedTransMat ζ₂` has $\ell_1$ norm bounded by the $\ell_1$ difference of the joint action
distributions at that state. -/
theorem NetworkMDP.inducedTransMat_rowL1_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (M : NetworkMDP V G S A) (ζ₁ ζ₂ : Policy V S A) (s : JointState S) :
    ∑ s' : JointState S, |M.inducedTransMat ζ₁ s s' - M.inducedTransMat ζ₂ s s'| ≤
      ∑ a : JointAction A, |(jointPolicyDist ζ₁ s a).toReal - (jointPolicyDist ζ₂ s a).toReal| := by
  have hrow : ∀ s' : JointState S,
      |M.inducedTransMat ζ₁ s s' - M.inducedTransMat ζ₂ s s'| ≤
        ∑ a : JointAction A, |(jointPolicyDist ζ₁ s a).toReal - (jointPolicyDist ζ₂ s a).toReal| *
          (M.globalTrans s a s').toReal := fun s' ↦ by
    rw [M.inducedTransMat_apply_eq_sum ζ₁ s s', M.inducedTransMat_apply_eq_sum ζ₂ s s',
      ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc ∑ s' : JointState S, |M.inducedTransMat ζ₁ s s' - M.inducedTransMat ζ₂ s s'|
      ≤ ∑ s' : JointState S, ∑ a : JointAction A,
          |(jointPolicyDist ζ₁ s a).toReal - (jointPolicyDist ζ₂ s a).toReal| *
            (M.globalTrans s a s').toReal := Finset.sum_le_sum fun s' _ ↦ hrow s'
    _ = ∑ a : JointAction A,
          |(jointPolicyDist ζ₁ s a).toReal - (jointPolicyDist ζ₂ s a).toReal| *
            ∑ s' : JointState S, (M.globalTrans s a s').toReal := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    _ = ∑ a : JointAction A,
          |(jointPolicyDist ζ₁ s a).toReal - (jointPolicyDist ζ₂ s a).toReal| := by
        simp_rw [PMF.sum_toReal_eq_one, mul_one]

/-- **Lemma `le:1`** ($\ell_\infty$ operator-norm bound): the mapping $\zeta \mapsto P_\zeta$ is
$1$-Lipschitz in the induced $\ell_\infty$ matrix norm. -/
theorem NetworkMDP.inducedTransMat_linf_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (S i)] (M : NetworkMDP V G S A) (ζ₁ ζ₂ : Policy V S A) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun s : JointState S ↦ ∑ s' : JointState S,
          |M.inducedTransMat ζ₁ s s' - M.inducedTransMat ζ₂ s s'|) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun s : JointState S ↦ ∑ a : JointAction A,
          |(jointPolicyDist ζ₁ s a).toReal - (jointPolicyDist ζ₂ s a).toReal|) :=
  Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦
    (M.inducedTransMat_rowL1_le ζ₁ ζ₂ s).trans
      (Finset.le_sup' (fun s₀ : JointState S ↦
        ∑ a : JointAction A, |(jointPolicyDist ζ₁ s₀ a).toReal - (jointPolicyDist ζ₂ s₀ a).toReal|)
        (Finset.mem_univ s))

/-- Any finite row-stochastic matrix $P \in \mathbb{R}^{\alpha \times \alpha}$ satisfies
$\|P\|_2 \le \sqrt{|\alpha|}$. -/
theorem l2OpNorm_le_sqrt_card_of_isStochasticMatrix {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : IsStochasticMatrix P) :
    Matrix.l2OpNorm P ≤ √(Fintype.card α : ℝ) := by
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound (Matrix.toEuclideanRectCLM P)
    (Real.sqrt_nonneg _) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have hrow : ∀ i : α, ‖(Matrix.toEuclideanRectCLM P x).ofLp i‖ ^ 2 ≤
      ∑ j : α, P i j * (x.ofLp j) ^ 2 := fun i ↦ by
    have hi : (Matrix.toEuclideanRectCLM P x).ofLp i = ∑ j : α, P i j * x.ofLp j := rfl
    rw [Real.norm_eq_abs, sq_abs, hi]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
      (fun j ↦ √(P i j)) (fun j ↦ √(P i j) * x.ofLp j)
    have h1 : (∑ j : α, √(P i j) * (√(P i j) * x.ofLp j)) = ∑ j : α, P i j * x.ofLp j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hP.nonneg i j)]
    have h2 : (∑ j : α, (√(P i j)) ^ 2) = 1 :=
      (Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hP.nonneg i j)).trans (hP.row_sum i)
    have h3 : (∑ j : α, (√(P i j) * x.ofLp j) ^ 2) = ∑ j : α, P i j * (x.ofLp j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hP.nonneg i j)]
    rwa [h1, h2, h3, one_mul] at hcs
  calc ∑ i : α, ‖(Matrix.toEuclideanRectCLM P x).ofLp i‖ ^ 2
      ≤ ∑ i : α, ∑ j : α, P i j * (x.ofLp j) ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ∑ j : α, (∑ i : α, P i j) * (x.ofLp j) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
    _ ≤ ∑ j : α, (Fintype.card α : ℝ) * (x.ofLp j) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        calc ∑ i : α, P i j ≤ ∑ _i : α, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              rw [← hP.row_sum i]
              exact Finset.single_le_sum (fun k _ ↦ hP.nonneg i k) (Finset.mem_univ j)
          _ = (Fintype.card α : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    _ = (Fintype.card α : ℝ) * ∑ j : α, ‖x.ofLp j‖ ^ 2 := by
        rw [← Finset.mul_sum]
        exact congrArg ((Fintype.card α : ℝ) * ·)
          (Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs])

/-- Every power $P^k$ of a finite row-stochastic matrix $P \in \mathbb{R}^{\alpha \times \alpha}$
satisfies $\|P^k\|_2 \le \sqrt{|\alpha|}$. -/
theorem l2OpNorm_pow_le_sqrt_card_of_isStochasticMatrix {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : IsStochasticMatrix P) (k : ℕ) :
    Matrix.l2OpNorm (P ^ k) ≤ √(Fintype.card α : ℝ) :=
  l2OpNorm_le_sqrt_card_of_isStochasticMatrix (hP.pow k)

/-- General Frobenius upper bound on the Euclidean operator norm of a real square matrix. -/
lemma l2OpNorm_le_sqrt_sum_sq {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) :
    Matrix.l2OpNorm A ≤ √(∑ i : α, ∑ j : α, (A i j) ^ 2) := by
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound (Matrix.toEuclideanRectCLM A)
    (Real.sqrt_nonneg _) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hsum_nn : 0 ≤ ∑ i : α, ∑ j : α, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [mul_pow, Real.sq_sqrt hsum_nn, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  calc ∑ i : α, ‖(Matrix.toEuclideanRectCLM A x).ofLp i‖ ^ 2
      = ∑ i : α, (∑ j : α, A i j * x.ofLp j) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]; rfl
    _ ≤ ∑ i : α, (∑ j : α, (A i j) ^ 2) * (∑ j : α, (x.ofLp j) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)
    _ = (∑ i : α, ∑ j : α, (A i j) ^ 2) * ∑ j : α, ‖x.ofLp j‖ ^ 2 := by
        rw [← Finset.sum_mul]
        exact congrArg ((∑ i : α, ∑ j : α, (A i j) ^ 2) * ·)
          (Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs])

/-- Comparison between `Matrix.l2OpNorm` and the $\ell_\infty$ maximum row-$\ell_1$ norm. -/
lemma l2OpNorm_le_sqrt_card_mul_maxRowL1 {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (A : Matrix α α ℝ) :
    Matrix.l2OpNorm A ≤
      √(Fintype.card α : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun i : α ↦ ∑ j : α, |A i j|) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i : α ↦ ∑ j : α, |A i j|)
  have hM : 0 ≤ M := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
    (Finset.le_sup' (fun i : α ↦ ∑ j : α, |A i j|) (Finset.mem_univ (Classical.arbitrary α)))
  have hfrob : ∑ i : α, ∑ j : α, (A i j) ^ 2 ≤ (Fintype.card α : ℝ) * M ^ 2 := by
    calc ∑ i : α, ∑ j : α, (A i j) ^ 2
        = ∑ i : α, ∑ j : α, |A i j| ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
      _ ≤ ∑ i : α, (∑ j : α, |A i j|) ^ 2 :=
          Finset.sum_le_sum fun _ _ ↦ sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
      _ ≤ ∑ _i : α, M ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.le_sup' (fun k : α ↦ ∑ j : α, |A k j|) (Finset.mem_univ i)) 2
      _ = (Fintype.card α : ℝ) * M ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc Matrix.l2OpNorm A ≤ √(∑ i : α, ∑ j : α, (A i j) ^ 2) := l2OpNorm_le_sqrt_sum_sq A
    _ ≤ √((Fintype.card α : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hfrob
    _ = √(Fintype.card α : ℝ) * M := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM]

private lemma matrix_pow_sub_pow_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℝ) (t : ℕ) :
    A ^ t - B ^ t = ∑ i ∈ Finset.range t, A ^ (t - 1 - i) * (A - B) * B ^ i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
    have hhead : ∑ i ∈ Finset.range t, A ^ (t - i) * (A - B) * B ^ i =
        A * ∑ i ∈ Finset.range t, A ^ (t - 1 - i) * (A - B) * B ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hit : i < t := Finset.mem_range.mp hi
      have hpow : t - i = t - 1 - i + 1 := by omega
      rw [hpow, pow_succ']
      simp only [Matrix.mul_assoc]
    rw [hhead, ← ih, Matrix.mul_sub, Matrix.sub_mul, ← pow_succ', ← pow_succ']
    abel

/-- Telescoping $\ell_2$ perturbation bound for powers of row-stochastic matrices:
$\|P_1^t - P_2^t\|_2 \le t | \alpha | \|P_1 - P_2\|_2$. -/
theorem l2OpNorm_pow_sub_pow_le {α : Type*} [Fintype α] [DecidableEq α]
    {P₁ P₂ : Matrix α α ℝ} (hP₁ : IsStochasticMatrix P₁) (hP₂ : IsStochasticMatrix P₂)
    (t : ℕ) :
    Matrix.l2OpNorm (P₁ ^ t - P₂ ^ t) ≤
      (t : ℝ) * (Fintype.card α : ℝ) * Matrix.l2OpNorm (P₁ - P₂) := by
  rw [matrix_pow_sub_pow_eq_sum]
  have hsum : Matrix.l2OpNorm
        (∑ i ∈ Finset.range t, P₁ ^ (t - 1 - i) * (P₁ - P₂) * P₂ ^ i) ≤
      ∑ i ∈ Finset.range t, Matrix.l2OpNorm (P₁ ^ (t - 1 - i) * (P₁ - P₂) * P₂ ^ i) := by
    rw [Matrix.l2OpNorm_def]; simp_rw [map_sum]; exact norm_sum_le _ _
  refine hsum.trans ?_
  calc ∑ i ∈ Finset.range t, Matrix.l2OpNorm (P₁ ^ (t - 1 - i) * (P₁ - P₂) * P₂ ^ i)
      ≤ ∑ _i ∈ Finset.range t, (Fintype.card α : ℝ) * Matrix.l2OpNorm (P₁ - P₂) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := l2OpNorm_pow_le_sqrt_card_of_isStochasticMatrix hP₁ (t - 1 - i)
        have h2 := l2OpNorm_pow_le_sqrt_card_of_isStochasticMatrix hP₂ i
        calc Matrix.l2OpNorm (P₁ ^ (t - 1 - i) * (P₁ - P₂) * P₂ ^ i)
            ≤ Matrix.l2OpNorm (P₁ ^ (t - 1 - i) * (P₁ - P₂)) * Matrix.l2OpNorm (P₂ ^ i) :=
              Matrix.l2OpNorm_mul_le _ _
          _ ≤ (Matrix.l2OpNorm (P₁ ^ (t - 1 - i)) * Matrix.l2OpNorm (P₁ - P₂)) *
                Matrix.l2OpNorm (P₂ ^ i) :=
              mul_le_mul_of_nonneg_right (Matrix.l2OpNorm_mul_le _ _) (Matrix.l2OpNorm_nonneg _)
          _ ≤ (√(Fintype.card α : ℝ) * Matrix.l2OpNorm (P₁ - P₂)) * √(Fintype.card α : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 (Matrix.l2OpNorm_nonneg _)) h2
                (Matrix.l2OpNorm_nonneg _)
                (mul_nonneg (Real.sqrt_nonneg _) (Matrix.l2OpNorm_nonneg _))
          _ = (Fintype.card α : ℝ) * Matrix.l2OpNorm (P₁ - P₂) := by
              rw [mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    _ = (t : ℝ) * (Fintype.card α : ℝ) * Matrix.l2OpNorm (P₁ - P₂) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/-- **Lemma `le:2`** (repaired): for any primitive stochastic matrix $P_1$ with stationary
probability distribution $\mu_1$, there exists $L \ge 0$ (explicitly $2 t |\alpha|$ for large $t$
depending only on $P_1$) such that for every stochastic matrix $P_2$ and stationary probability
distribution $\mu_2$ of $P_2$, $\|\mu_1 - \mu_2\|_2 \le L \|P_1 - P_2\|_2$. -/
theorem stationaryDist_l2_lipschitz {α : Type*} [Fintype α] [DecidableEq α]
    {P₁ : Matrix α α ℝ} (hP₁ : IsStochasticMatrix P₁) (hPrim₁ : P₁.IsPrimitive)
    {μ₁ : α → ℝ} (hstat₁ : IsStationaryMeasure P₁ μ₁) (hprob₁ : IsProbDist μ₁) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (P₂ : Matrix α α ℝ) (μ₂ : α → ℝ),
      IsStochasticMatrix P₂ → IsStationaryMeasure P₂ μ₂ → IsProbDist μ₂ →
        l2Dist μ₁ μ₂ ≤ L * Matrix.l2OpNorm (P₁ - P₂) := by
  have : Nonempty α := hprob₁.nonempty
  let M₁ : Matrix α α ℝ := Matrix.of fun _ j ↦ μ₁ j
  have htend : Tendsto (fun t : ℕ ↦ 2 * √(Fintype.card α : ℝ) * P₁.maxTvDist μ₁ t)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (hPrim₁.tendsto_maxTvDist hP₁ hstat₁ hprob₁).const_mul (2 * √(Fintype.card α : ℝ))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / 2 : ℝ) (by norm_num)
  set t : ℕ := max N 1
  have ht_bound : Matrix.l2OpNorm (P₁ ^ t - M₁) ≤ 1 / 2 := by
    have ht_lt : 2 * √(Fintype.card α : ℝ) * P₁.maxTvDist μ₁ t < 1 / 2 := by
      have hdist := hN t (le_max_left N 1)
      have hnn : 0 ≤ 2 * √(Fintype.card α : ℝ) * P₁.maxTvDist μ₁ t :=
        mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (P₁.maxTvDist_nonneg μ₁ t)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
    have hfrob : ∑ i : α, ∑ j : α, ((P₁ ^ t - M₁) i j) ^ 2 ≤
        (Fintype.card α : ℝ) * (2 * P₁.maxTvDist μ₁ t) ^ 2 := by
      have hrow : ∀ i : α, ∑ j : α, ((P₁ ^ t) i j - μ₁ j) ^ 2 ≤
          (2 * P₁.maxTvDist μ₁ t) ^ 2 := fun i ↦ by
        have htv : tvDistVec ((P₁ ^ t) i) μ₁ ≤ P₁.maxTvDist μ₁ t :=
          P₁.maxTvDist_eq_sup' μ₁ t ▸
            Finset.le_sup' (fun x : α ↦ tvDistVec ((P₁ ^ t) x) μ₁) (Finset.mem_univ i)
        have hl2 : l2Dist ((P₁ ^ t) i) μ₁ ≤ 2 * P₁.maxTvDist μ₁ t :=
          (l2Dist_le_two_mul_tvDistVec ((P₁ ^ t) i) μ₁).trans
            (mul_le_mul_of_nonneg_left htv zero_le_two)
        have hl2_sq := (sq_le_sq₀ (l2Dist_nonneg _ _)
          (mul_nonneg zero_le_two (P₁.maxTvDist_nonneg μ₁ t))).mpr hl2
        rwa [l2Dist_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hl2_sq
      calc ∑ i : α, ∑ j : α, ((P₁ ^ t - M₁) i j) ^ 2
          ≤ ∑ _i : α, (2 * P₁.maxTvDist μ₁ t) ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
        _ = (Fintype.card α : ℝ) * (2 * P₁.maxTvDist μ₁ t) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc Matrix.l2OpNorm (P₁ ^ t - M₁)
        ≤ √(∑ i : α, ∑ j : α, ((P₁ ^ t - M₁) i j) ^ 2) := l2OpNorm_le_sqrt_sum_sq _
      _ ≤ √((Fintype.card α : ℝ) * (2 * P₁.maxTvDist μ₁ t) ^ 2) := Real.sqrt_le_sqrt hfrob
      _ = 2 * √(Fintype.card α : ℝ) * P₁.maxTvDist μ₁ t := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _),
            Real.sqrt_sq (mul_nonneg zero_le_two (P₁.maxTvDist_nonneg μ₁ t))]
          ring
      _ ≤ 1 / 2 := ht_lt.le
  refine ⟨2 * (t : ℝ) * (Fintype.card α : ℝ), by positivity, fun P₂ μ₂ hP₂ hstat₂ hprob₂ ↦ ?_⟩
  have hM₁_zero : M₁ᵀ *ᵥ (μ₁ - μ₂) = 0 := by
    ext j
    change ∑ x : α, μ₁ j * (μ₁ x - μ₂ x) = 0
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hprob₁.sum_eq_one, hprob₂.sum_eq_one, sub_self,
      mul_zero]
  have hdecomp : μ₁ - μ₂ = (P₁ ^ t - M₁)ᵀ *ᵥ (μ₁ - μ₂) + (P₁ ^ t - P₂ ^ t)ᵀ *ᵥ μ₂ := by
    have hs1 : (P₁ ^ t)ᵀ *ᵥ μ₁ = μ₁ := by
      rw [Matrix.mulVec_transpose]; exact (isStationaryMeasure_iff (P₁ ^ t) μ₁).mp (hstat₁.pow t)
    have hs2 : (P₂ ^ t)ᵀ *ᵥ μ₂ = μ₂ := by
      rw [Matrix.mulVec_transpose]; exact (isStationaryMeasure_iff (P₂ ^ t) μ₂).mp (hstat₂.pow t)
    ext i
    have h1 := congrFun hs1 i
    have h2 := congrFun hs2 i
    have h0 := congrFun hM₁_zero i
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.sub_mulVec, Matrix.mulVec_sub,
      Matrix.transpose_sub, Pi.zero_apply] at h0 ⊢
    linarith
  let v : EuclideanSpace ℝ α := WithLp.toLp 2 (μ₁ - μ₂)
  let u₂ : EuclideanSpace ℝ α := WithLp.toLp 2 μ₂
  have hu₂ : ‖u₂‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg u₂), EuclideanSpace.norm_sq_eq]
    calc ∑ i : α, ‖u₂.ofLp i‖ ^ 2 = ∑ i : α, (μ₂ i) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i : α, μ₂ i :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [hprob₂.nonneg i, hprob₂.le_one i]
      _ = 1 := hprob₂.sum_eq_one
  have hv_eq : v =
      Matrix.toEuclideanRectCLM (P₁ ^ t - M₁)ᵀ v +
        Matrix.toEuclideanRectCLM (P₁ ^ t - P₂ ^ t)ᵀ u₂ := by
    ext i; exact congrFun hdecomp i
  have hnorm_v : ‖v‖ ≤
      Matrix.l2OpNorm (P₁ ^ t - M₁) * ‖v‖ + Matrix.l2OpNorm (P₁ ^ t - P₂ ^ t) * ‖u₂‖ := by
    calc ‖v‖ = ‖Matrix.toEuclideanRectCLM (P₁ ^ t - M₁)ᵀ v +
            Matrix.toEuclideanRectCLM (P₁ ^ t - P₂ ^ t)ᵀ u₂‖ := congrArg norm hv_eq
      _ ≤ ‖Matrix.toEuclideanRectCLM (P₁ ^ t - M₁)ᵀ v‖ +
            ‖Matrix.toEuclideanRectCLM (P₁ ^ t - P₂ ^ t)ᵀ u₂‖ := norm_add_le _ _
      _ ≤ Matrix.l2OpNorm (P₁ ^ t - M₁)ᵀ * ‖v‖ + Matrix.l2OpNorm (P₁ ^ t - P₂ ^ t)ᵀ * ‖u₂‖ :=
          add_le_add ((Matrix.toEuclideanRectCLM (P₁ ^ t - M₁)ᵀ).le_opNorm v)
            ((Matrix.toEuclideanRectCLM (P₁ ^ t - P₂ ^ t)ᵀ).le_opNorm u₂)
      _ = Matrix.l2OpNorm (P₁ ^ t - M₁) * ‖v‖ + Matrix.l2OpNorm (P₁ ^ t - P₂ ^ t) * ‖u₂‖ := by
          rw [Matrix.l2OpNorm_transpose, Matrix.l2OpNorm_transpose]
  have hv_half : ‖v‖ ≤ 2 * Matrix.l2OpNorm (P₁ ^ t - P₂ ^ t) := by
    have h1 := mul_le_mul_of_nonneg_right ht_bound (norm_nonneg v)
    have h2 := mul_le_of_le_one_right (Matrix.l2OpNorm_nonneg (P₁ ^ t - P₂ ^ t)) hu₂
    linarith
  rw [l2Dist_eq_norm_toLp]
  calc ‖v‖ ≤ 2 * Matrix.l2OpNorm (P₁ ^ t - P₂ ^ t) := hv_half
    _ ≤ 2 * ((t : ℝ) * (Fintype.card α : ℝ) * Matrix.l2OpNorm (P₁ - P₂)) :=
        mul_le_mul_of_nonneg_left (l2OpNorm_pow_sub_pow_le hP₁ hP₂ t) zero_le_two
    _ = 2 * (t : ℝ) * (Fintype.card α : ℝ) * Matrix.l2OpNorm (P₁ - P₂) := by ring

/-- Explicit stationary distribution of a finite matrix via the Markov Chain Tree Theorem. -/
noncomputable def stationaryDistOfMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℝ) (r : α) : ℝ :=
  Matrix.treeWeightSum P r / ∑ s : α, Matrix.treeWeightSum P s

lemma stationaryDistOfMatrix_def {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℝ) (r : α) :
    stationaryDistOfMatrix P r =
      Matrix.treeWeightSum P r / ∑ s : α, Matrix.treeWeightSum P s :=
  rfl

lemma stationaryDistOfMatrix_eq {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} {μ : α → ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hstat : IsStationaryMeasure P μ) (hprob : IsProbDist μ) :
    stationaryDistOfMatrix P = μ :=
  funext fun r ↦ (Matrix.stationary_eq_treeWeightSum_div hP hIrr hstat hprob r).symm

lemma isProbDist_stationaryDistOfMatrix {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {P : Matrix α α ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    IsProbDist (stationaryDistOfMatrix P) := by
  set Z := ∑ s : α, Matrix.treeWeightSum P s
  have hZpos : 0 < Z := Finset.sum_pos
    (fun s _ ↦ Matrix.treeWeightSum_pos_of_isIrreducible hIrr s)
    ⟨Classical.arbitrary α, Finset.mem_univ _⟩
  refine ⟨fun s ↦ div_nonneg (Matrix.treeWeightSum_nonneg hP.nonneg s) hZpos.le, ?_⟩
  simp only [stationaryDistOfMatrix_def, ← Finset.sum_div]
  exact div_self hZpos.ne'

lemma isStationaryMeasure_stationaryDistOfMatrix {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : IsStochasticMatrix P) :
    IsStationaryMeasure P (stationaryDistOfMatrix P) := by
  set Z := ∑ s : α, Matrix.treeWeightSum P s
  have hsmul : stationaryDistOfMatrix P = Z⁻¹ • Matrix.treeWeightSum P :=
    funext fun s ↦ div_eq_inv_mul (Matrix.treeWeightSum P s) Z
  rw [isStationaryMeasure_iff, hsmul, Matrix.smul_vecMul,
    (isStationaryMeasure_iff P (Matrix.treeWeightSum P)).mp
      (Matrix.isStationaryMeasure_treeWeightSum hP)]

/-- Continuity of the stationary distribution map on primitive stochastic matrices (`le:2`). -/
theorem continuousOn_stationaryDist {α : Type*} [Fintype α] [DecidableEq α] :
    ContinuousOn (stationaryDistOfMatrix (α := α))
      {P : Matrix α α ℝ | IsStochasticMatrix P ∧ P.IsPrimitive} := by
  intro P₁ ⟨hP₁, hPrim₁⟩
  rw [continuousWithinAt_pi]
  intro r
  have hNE : Nonempty α := ⟨r⟩
  obtain ⟨L, hL0, hLip⟩ := stationaryDist_l2_lipschitz hP₁ hPrim₁
    (isStationaryMeasure_stationaryDistOfMatrix hP₁)
    (isProbDist_stationaryDistOfMatrix hP₁ hPrim₁.isIrreducible)
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / ((L + 1) * (Fintype.card α + 1))
  have hδ : 0 < δ := by positivity
  have hball : ∀ i j : α, ∀ᶠ P₂ in 𝓝 P₁, |P₁ i j - P₂ i j| < δ := fun i j ↦ by
    have hcont : Continuous fun P : Matrix α α ℝ ↦ P i j :=
      (continuous_apply j).comp (continuous_apply i)
    have ht := Metric.tendsto_nhds.mp (hcont.continuousAt (x := P₁)) δ hδ
    refine ht.mono fun P₂ hP₂ ↦ ?_
    simpa only [Real.dist_eq, abs_sub_comm] using hP₂
  have hall : ∀ᶠ P₂ in 𝓝 P₁, ∀ i j : α, |P₁ i j - P₂ i j| < δ :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hball i j
  filter_upwards [mem_nhdsWithin_of_mem_nhds hall, self_mem_nhdsWithin] with P₂ hP₂ hP₂_mem
  rcases hP₂_mem with ⟨hP₂_st, hPrim₂⟩
  have hcomp : |stationaryDistOfMatrix P₂ r - stationaryDistOfMatrix P₁ r| ≤
      l2Dist (stationaryDistOfMatrix P₁) (stationaryDistOfMatrix P₂) := by
    rw [abs_sub_comm, l2Dist_apply, ← Real.sqrt_sq (abs_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [sq_abs]
    exact Finset.single_le_sum
      (fun x _ ↦ sq_nonneg (stationaryDistOfMatrix P₁ x - stationaryDistOfMatrix P₂ x))
      (Finset.mem_univ r)
  have hfrob : √(∑ i : α, ∑ j : α, (P₁ i j - P₂ i j) ^ 2) ≤ (Fintype.card α : ℝ) * δ := by
    have hsum : ∑ i : α, ∑ j : α, (P₁ i j - P₂ i j) ^ 2 ≤
        ((Fintype.card α : ℝ) * δ) ^ 2 := by
      calc ∑ i : α, ∑ j : α, (P₁ i j - P₂ i j) ^ 2
          = ∑ i : α, ∑ j : α, |P₁ i j - P₂ i j| ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
        _ ≤ ∑ _i : α, ∑ _j : α, δ ^ 2 := Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (abs_nonneg _) (hP₂ i j).le 2
        _ = ((Fintype.card α : ℝ) * δ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))
  have hL_lt : L * ((Fintype.card α : ℝ) * δ) < ε := by
    have hc : (Fintype.card α : ℝ) < (Fintype.card α : ℝ) + 1 := lt_add_one _
    have hL1 : L < L + 1 := lt_add_one L
    have hden : 0 < (L + 1) * ((Fintype.card α : ℝ) + 1) := by positivity
    calc L * ((Fintype.card α : ℝ) * δ)
        = (L * (Fintype.card α : ℝ)) * ε / ((L + 1) * ((Fintype.card α : ℝ) + 1)) := by
          dsimp only [δ]; ring
      _ < ((L + 1) * ((Fintype.card α : ℝ) + 1)) * ε /
            ((L + 1) * ((Fintype.card α : ℝ) + 1)) := by
          have hmul : L * (Fintype.card α : ℝ) < (L + 1) * ((Fintype.card α : ℝ) + 1) :=
            mul_lt_mul' hL1.le hc (Nat.cast_nonneg _) (by positivity)
          gcongr
      _ = ε := mul_div_cancel_left₀ ε hden.ne'
  rw [Real.dist_eq]
  calc |stationaryDistOfMatrix P₂ r - stationaryDistOfMatrix P₁ r|
      ≤ l2Dist (stationaryDistOfMatrix P₁) (stationaryDistOfMatrix P₂) := hcomp
    _ ≤ L * Matrix.l2OpNorm (P₁ - P₂) := hLip P₂ _ hP₂_st
          (isStationaryMeasure_stationaryDistOfMatrix hP₂_st)
          (isProbDist_stationaryDistOfMatrix hP₂_st hPrim₂.isIrreducible)
    _ ≤ L * √(∑ i : α, ∑ j : α, (P₁ i j - P₂ i j) ^ 2) :=
        mul_le_mul_of_nonneg_left (l2OpNorm_le_sqrt_sum_sq (P₁ - P₂)) hL0
    _ ≤ L * ((Fintype.card α : ℝ) * δ) := mul_le_mul_of_nonneg_left hfrob hL0
    _ < ε := hL_lt

/-- **Lemma `le:3`**: taking the minimum component of a vector on a nonempty finite type is
$1$-Lipschitz in the $\ell_\infty$ norm. -/
theorem min_component_lipschitz {α : Type*} [Fintype α] [Nonempty α] (μ₁ μ₂ : α → ℝ) :
    |Finset.univ.inf' Finset.univ_nonempty μ₁ - Finset.univ.inf' Finset.univ_nonempty μ₂| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun x : α ↦ |μ₁ x - μ₂ x|) := by
  have hone : ∀ f g : α → ℝ,
      Finset.univ.inf' Finset.univ_nonempty f - Finset.univ.inf' Finset.univ_nonempty g ≤
        Finset.univ.sup' Finset.univ_nonempty (fun x : α ↦ |f x - g x|) := fun f g ↦ by
    have hle : Finset.univ.inf' Finset.univ_nonempty f -
        Finset.univ.sup' Finset.univ_nonempty (fun x : α ↦ |f x - g x|) ≤
        Finset.univ.inf' Finset.univ_nonempty g := by
      refine Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ ?_
      have hx1 := Finset.inf'_le f (Finset.mem_univ x)
      have hx2 := (le_abs_self (f x - g x)).trans
        (Finset.le_sup' (fun y : α ↦ |f y - g y|) (Finset.mem_univ x))
      linarith
    linarith
  have hsymm : Finset.univ.sup' Finset.univ_nonempty (fun x : α ↦ |μ₂ x - μ₁ x|) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun x : α ↦ |μ₁ x - μ₂ x|) :=
    Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ by
      rw [abs_sub_comm]
      exact Finset.le_sup' (fun y : α ↦ |μ₁ y - μ₂ y|) (Finset.mem_univ x)
  exact abs_sub_le_iff.mpr ⟨hone μ₁ μ₂, (hone μ₂ μ₁).trans hsymm⟩

end PerturbationLemmas

section ExplorationProposition

/-- Single-step entrywise minorization: for any base policy $\zeta_b$ and $\zeta \in \Pi_\delta$
($\delta \ge 0$), $\delta P_{\zeta_b}(s, s') \le P_\zeta(s, s')$. -/
lemma NetworkMDP.mul_inducedTransMat_le_of_mem_piDelta {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (M : NetworkMDP V G S A) {δ : ℝ} (hδ : 0 ≤ δ) (ζb : Policy V S A) {ζ : Policy V S A}
    (hζ : ζ ∈ PiDelta S A δ) (s s' : JointState S) :
    δ * M.inducedTransMat ζb s s' ≤ M.inducedTransMat ζ s s' := by
  classical
  rw [M.inducedTransMat_apply_eq_sum ζb s s', M.inducedTransMat_apply_eq_sum ζ s s',
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hζb_le : (jointPolicyDist ζb s a).toReal ≤ 1 :=
    (jointPolicyDist ζb s).isProbDist_toProbDist.le_one a
  have hδ_le : δ * (jointPolicyDist ζb s a).toReal ≤ (jointPolicyDist ζ s a).toReal :=
    (mul_le_of_le_one_right hδ hζb_le).trans (hζ s a)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hδ_le ENNReal.toReal_nonneg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S A : V → Type*}
  [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] (M : NetworkMDP V G S A)

/-- Multi-step entrywise minorization: $\delta^t P_{\zeta_b}^t(s, s') \le P_\zeta^t(s, s')$ for
all $t \in \mathbb{N}$. -/
lemma NetworkMDP.pow_mul_pow_inducedTransMat_le [DecidableEq (JointState S)] {δ : ℝ} (hδ : 0 ≤ δ)
    (ζb : Policy V S A) {ζ : Policy V S A} (hζ : ζ ∈ PiDelta S A δ) (t : ℕ)
    (s s' : JointState S) :
    δ ^ t * ((M.inducedTransMat ζb) ^ t) s s' ≤ ((M.inducedTransMat ζ) ^ t) s s' := by
  induction t generalizing s s' with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun s₀ _ ↦ ?_
    have h1 := ih s s₀
    have h2 := M.mul_inducedTransMat_le_of_mem_piDelta hδ ζb hζ s₀ s'
    have hnn1 : 0 ≤ δ ^ t * ((M.inducedTransMat ζb) ^ t) s s₀ :=
      mul_nonneg (pow_nonneg hδ t)
        (Matrix.pow_apply_nonneg (M.isStochasticMatrix_inducedTransMat ζb).nonneg t s s₀)
    calc δ ^ t * δ * (((M.inducedTransMat ζb) ^ t) s s₀ * M.inducedTransMat ζb s₀ s')
        = (δ ^ t * ((M.inducedTransMat ζb) ^ t) s s₀) * (δ * M.inducedTransMat ζb s₀ s') := by ring
      _ ≤ ((M.inducedTransMat ζ) ^ t) s s₀ * M.inducedTransMat ζ s₀ s' :=
          mul_le_mul h1 h2 (mul_nonneg hδ ((M.isStochasticMatrix_inducedTransMat ζb).nonneg s₀ s'))
            (hnn1.trans h1)

/-- **Proposition `prop:exploration` Part (1)**: under `HasExplorativeBasePolicy M` and
$\delta > 0$, for every $\zeta \in \Pi_\delta$, the induced state transition matrix $P_\zeta$ is
primitive (hence irreducible and aperiodic). -/
theorem NetworkMDP.isPrimitive_inducedTransMat_of_mem_piDelta [DecidableEq (JointState S)]
    (hMC : HasExplorativeBasePolicy M) {δ : ℝ} (hδ : 0 < δ) {ζ : Policy V S A}
    (hζ : ζ ∈ PiDelta S A δ) :
    (M.inducedTransMat ζ).IsPrimitive := by
  obtain ⟨ζb, hPrim_b⟩ := hMC
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := hPrim_b.exists_pos_pow
  refine ⟨(M.isStochasticMatrix_inducedTransMat ζ).nonneg, m₀, hm₀_pos, fun s s' ↦ ?_⟩
  exact (mul_pos (pow_pos hδ m₀) (hm₀ s s')).trans_le
    (M.pow_mul_pow_inducedTransMat_le hδ.le ζb hζ m₀ s s')

lemma NetworkMDP.isIrreducible_inducedTransMat_of_mem_piDelta [DecidableEq (JointState S)]
    (hMC : HasExplorativeBasePolicy M) {δ : ℝ} (hδ : 0 < δ) {ζ : Policy V S A}
    (hζ : ζ ∈ PiDelta S A δ) :
    (M.inducedTransMat ζ).IsIrreducible :=
  (M.isPrimitive_inducedTransMat_of_mem_piDelta hMC hδ hζ).isIrreducible

lemma NetworkMDP.isAperiodic_inducedTransMat_of_mem_piDelta [DecidableEq (JointState S)]
    (hMC : HasExplorativeBasePolicy M) {δ : ℝ} (hδ : 0 < δ) {ζ : Policy V S A}
    (hζ : ζ ∈ PiDelta S A δ) :
    (M.inducedTransMat ζ).IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (M.isPrimitive_inducedTransMat_of_mem_piDelta hMC hδ hζ)).2

/-- Canonical stationary distribution $\mu^\zeta$ of the induced state chain $P_\zeta$, defined
via the Markov Chain Tree Theorem (`stationaryDistOfMatrix`). -/
noncomputable def NetworkMDP.inducedStationaryDist [DecidableEq (JointState S)]
    (ζ : Policy V S A) : JointState S → ℝ :=
  stationaryDistOfMatrix (M.inducedTransMat ζ)

lemma NetworkMDP.inducedStationaryDist_def [DecidableEq (JointState S)] (ζ : Policy V S A) :
    M.inducedStationaryDist ζ = stationaryDistOfMatrix (M.inducedTransMat ζ) :=
  rfl

lemma NetworkMDP.isProbDist_inducedStationaryDist [DecidableEq (JointState S)]
    [∀ i, Nonempty (S i)] (hMC : HasExplorativeBasePolicy M) {δ : ℝ} (hδ : 0 < δ)
    {ζ : Policy V S A} (hζ : ζ ∈ PiDelta S A δ) :
    IsProbDist (M.inducedStationaryDist ζ) :=
  isProbDist_stationaryDistOfMatrix (M.isStochasticMatrix_inducedTransMat ζ)
    (M.isIrreducible_inducedTransMat_of_mem_piDelta hMC hδ hζ)

lemma NetworkMDP.isStationaryMeasure_inducedStationaryDist [DecidableEq (JointState S)]
    (hMC : HasExplorativeBasePolicy M) {δ : ℝ} (hδ : 0 < δ)
    {ζ : Policy V S A} (hζ : ζ ∈ PiDelta S A δ) :
    IsStationaryMeasure (M.inducedTransMat ζ) (M.inducedStationaryDist ζ) :=
  have _ := M.isIrreducible_inducedTransMat_of_mem_piDelta hMC hδ hζ
  isStationaryMeasure_stationaryDistOfMatrix (M.isStochasticMatrix_inducedTransMat ζ)

lemma NetworkMDP.eq_inducedStationaryDist_of_isStationaryMeasure [DecidableEq (JointState S)]
    [∀ i, Nonempty (S i)] (hMC : HasExplorativeBasePolicy M) {δ : ℝ} (hδ : 0 < δ)
    {ζ : Policy V S A} (hζ : ζ ∈ PiDelta S A δ) {μ : JointState S → ℝ}
    (hstat : IsStationaryMeasure (M.inducedTransMat ζ) μ) (hprob : IsProbDist μ) :
    μ = M.inducedStationaryDist ζ :=
  Matrix.eq_of_isIrreducible_isStationaryMeasure_isProbDist
    (M.isIrreducible_inducedTransMat_of_mem_piDelta hMC hδ hζ) hstat hprob
    (M.isStationaryMeasure_inducedStationaryDist hMC hδ hζ)
    (M.isProbDist_inducedStationaryDist hMC hδ hζ)

/-- Lipschitz bound on $\zeta \mapsto \mu^\zeta$ across $\Pi_\delta$ combining `le:1` and `le:2`.
-/
theorem NetworkMDP.inducedStationaryDist_l2_lipschitz [DecidableEq (JointState S)]
    [∀ i, Nonempty (S i)] (hMC : HasExplorativeBasePolicy M) {δ : ℝ} (hδ : 0 < δ)
    {ζ₁ : Policy V S A} (hζ₁ : ζ₁ ∈ PiDelta S A δ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {ζ₂ : Policy V S A}, ζ₂ ∈ PiDelta S A δ →
      l2Dist (M.inducedStationaryDist ζ₁) (M.inducedStationaryDist ζ₂) ≤
        L * Finset.univ.sup' Finset.univ_nonempty (fun s : JointState S ↦
          ∑ a : JointAction A,
            |(jointPolicyDist ζ₁ s a).toReal - (jointPolicyDist ζ₂ s a).toReal|) := by
  obtain ⟨L₀, hL₀, hLip⟩ := stationaryDist_l2_lipschitz
    (M.isStochasticMatrix_inducedTransMat ζ₁)
    (M.isPrimitive_inducedTransMat_of_mem_piDelta hMC hδ hζ₁)
    (M.isStationaryMeasure_inducedStationaryDist hMC hδ hζ₁)
    (M.isProbDist_inducedStationaryDist hMC hδ hζ₁)
  refine ⟨L₀ * √(Fintype.card (JointState S) : ℝ), mul_nonneg hL₀ (Real.sqrt_nonneg _),
    fun {ζ₂} hζ₂ ↦ ?_⟩
  have hl2 := hLip (M.inducedTransMat ζ₂) (M.inducedStationaryDist ζ₂)
    (M.isStochasticMatrix_inducedTransMat ζ₂)
    (M.isStationaryMeasure_inducedStationaryDist hMC hδ hζ₂)
    (M.isProbDist_inducedStationaryDist hMC hδ hζ₂)
  have hop := l2OpNorm_le_sqrt_card_mul_maxRowL1 (M.inducedTransMat ζ₁ - M.inducedTransMat ζ₂)
  have hrow := M.inducedTransMat_linf_le ζ₁ ζ₂
  calc l2Dist (M.inducedStationaryDist ζ₁) (M.inducedStationaryDist ζ₂)
      ≤ L₀ * Matrix.l2OpNorm (M.inducedTransMat ζ₁ - M.inducedTransMat ζ₂) := hl2
    _ ≤ L₀ * (√(Fintype.card (JointState S) : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty (fun s : JointState S ↦
            ∑ s' : JointState S, |(M.inducedTransMat ζ₁ - M.inducedTransMat ζ₂) s s'|)) :=
        mul_le_mul_of_nonneg_left hop hL₀
    _ ≤ L₀ * (√(Fintype.card (JointState S) : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty (fun s : JointState S ↦
            ∑ a : JointAction A,
              |(jointPolicyDist ζ₁ s a).toReal - (jointPolicyDist ζ₂ s a).toReal|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrow (Real.sqrt_nonneg _)) hL₀
    _ = L₀ * √(Fintype.card (JointState S) : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty (fun s : JointState S ↦
            ∑ a : JointAction A,
              |(jointPolicyDist ζ₁ s a).toReal - (jointPolicyDist ζ₂ s a).toReal|) := by ring

/-- **Proposition `prop:exploration` Part (2)** (uniform explicit lower bound): there exists
$c_{\min} > 0$ independent of $\zeta \in \Pi_\delta$ such that $c_{\min} \le \mu^\zeta(s)$ for all
$\zeta \in \Pi_\delta$ and all $s \in \mathcal{S}$. -/
theorem NetworkMDP.inducedStationaryDist_pos_uniform [DecidableEq (JointState S)]
    [∀ i, Nonempty (S i)] (hMC : HasExplorativeBasePolicy M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c_min : ℝ, 0 < c_min ∧
      ∀ ζ ∈ PiDelta S A δ, ∀ s : JointState S, c_min ≤ M.inducedStationaryDist ζ s := by
  obtain ⟨ζb, hPrim_b⟩ := hMC
  obtain ⟨m₀, _, hm₀⟩ := hPrim_b.exists_pos_pow
  set ε_b := Finset.univ.inf' Finset.univ_nonempty
    (fun p : JointState S × JointState S ↦ ((M.inducedTransMat ζb) ^ m₀) p.1 p.2)
  have hεb : 0 < ε_b := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hm₀ p.1 p.2
  refine ⟨δ ^ m₀ * ε_b, mul_pos (pow_pos hδ m₀) hεb, fun ζ hζ s' ↦ ?_⟩
  have hstat := (M.isStationaryMeasure_inducedStationaryDist ⟨ζb, hPrim_b⟩ hδ hζ).pow m₀
  have hprob := M.isProbDist_inducedStationaryDist ⟨ζb, hPrim_b⟩ hδ hζ
  rw [(congrFun ((isStationaryMeasure_iff _ _).mp hstat) s').symm]
  calc δ ^ m₀ * ε_b
      = (∑ s : JointState S, M.inducedStationaryDist ζ s) * (δ ^ m₀ * ε_b) := by
        rw [hprob.sum_eq_one, one_mul]
    _ = ∑ s : JointState S, M.inducedStationaryDist ζ s * (δ ^ m₀ * ε_b) := Finset.sum_mul ..
    _ ≤ ∑ s : JointState S, M.inducedStationaryDist ζ s * ((M.inducedTransMat ζ) ^ m₀) s s' := by
        refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hprob.nonneg s)
        exact (mul_le_mul_of_nonneg_left
          (Finset.inf'_le (fun p : JointState S × JointState S ↦
            ((M.inducedTransMat ζb) ^ m₀) p.1 p.2) (Finset.mem_univ (s, s')))
          (pow_nonneg hδ.le m₀)).trans (M.pow_mul_pow_inducedTransMat_le hδ.le ζb hζ m₀ s s')

/-- Minimum stationary state probability $\mu_{\min}(\delta) :=
\inf_{\zeta \in \Pi_\delta} \min_{s \in \mathcal{S}} \mu^\zeta(s)$. -/
noncomputable def NetworkMDP.muMin [DecidableEq (JointState S)] (δ : ℝ) : ℝ :=
  ⨅ ζ : {ζ : Policy V S A // ζ ∈ PiDelta S A δ},
    ⨅ s : JointState S, M.inducedStationaryDist ζ.1 s

lemma NetworkMDP.muMin_def [DecidableEq (JointState S)] (δ : ℝ) :
    M.muMin δ =
      ⨅ ζ : {ζ : Policy V S A // ζ ∈ PiDelta S A δ},
        ⨅ s : JointState S, M.inducedStationaryDist ζ.1 s :=
  rfl

lemma NetworkMDP.muMin_pos [DecidableEq (JointState S)] [∀ i, Nonempty (S i)]
    (hMC : HasExplorativeBasePolicy M) {δ : ℝ} (hδ : 0 < δ) (hnon : (PiDelta S A δ).Nonempty) :
    0 < M.muMin δ := by
  obtain ⟨c_min, hc_pos, hbound⟩ := M.inducedStationaryDist_pos_uniform hMC hδ
  have hsub_ne : Nonempty {ζ : Policy V S A // ζ ∈ PiDelta S A δ} := hnon.to_subtype
  exact hc_pos.trans_le (le_ciInf fun ζ ↦ le_ciInf fun s ↦ hbound ζ.1 ζ.2 s)

private lemma toKernel_pow_comp_dirac_eq_toMeasure {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (R : Matrix.rowStochastic ℝ≥0 α)
    (P : Matrix α α ℝ) (hRP : R.val.map NNReal.toRealHom = P) (k : ℕ) (x : α)
    (hp : IsProbDist ((P ^ k) x)) :
    ((Matrix.rowStochastic.toKernel R ^ k) ∘ₘ Measure.dirac x) = hp.toPMF.toMeasure := by
  refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  have hcomp : ((Matrix.rowStochastic.toKernel R ^ k) ∘ₘ Measure.dirac x) {y} =
      (Matrix.rowStochastic.toKernel R ^ k) x {y} := by
    rw [Measure.bind_apply (measurableSet_singleton y)
      (Matrix.rowStochastic.toKernel R ^ k).aemeasurable, lintegral_dirac']
    exact (Matrix.rowStochastic.toKernel R ^ k).measurable_coe (measurableSet_singleton y)
  have hcoe : (((R ^ k).val x y : ℝ≥0) : ℝ) = (P ^ k) x y := by
    have hpow : (R ^ k).val.map NNReal.toRealHom = P ^ k := by
      rw [SubmonoidClass.coe_pow, Matrix.map_pow, hRP]
    exact congrArg (fun M : Matrix α α ℝ ↦ M x y) hpow
  rw [hcomp, ← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), IsProbDist.toPMF_apply,
    ← hcoe, ENNReal.ofReal_coe_nnreal]

/-- **Proposition `prop:exploration` Part (3)**: under `HasExplorativeBasePolicy M` and
$\delta > 0$, there exist $C > 0$ and $\rho \in (0, 1)$ independent of $\zeta \in \Pi_\delta$
such that $d_{\mathrm{TV}}(P_\zeta^t(s, \cdot), \mu^\zeta) \le C \rho^t$ for all
$\zeta \in \Pi_\delta$, $s \in \mathcal{S}$, and $t \in \mathbb{N}$. -/
theorem NetworkMDP.inducedTransMat_geometric_mixing [DecidableEq (JointState S)]
    [∀ i, Nonempty (S i)] (hMC : HasExplorativeBasePolicy M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ ζ ∈ PiDelta S A δ, ∀ (s : JointState S) (t : ℕ),
        tvDistVec (((M.inducedTransMat ζ) ^ t) s) (M.inducedStationaryDist ζ) ≤ C * ρ ^ t := by
  obtain ⟨ζb, hPrim_b⟩ := hMC
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := hPrim_b.exists_pos_pow
  set ε_b := Finset.univ.inf' Finset.univ_nonempty
    (fun p : JointState S × JointState S ↦ ((M.inducedTransMat ζb) ^ m₀) p.1 p.2)
  have hεb : 0 < ε_b := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hm₀ p.1 p.2
  set c_min : ℝ := δ ^ m₀ * ε_b
  set ε₀ : ℝ := min ((Fintype.card (JointState S) : ℝ) * c_min) (1 / 2)
  have hc_pos : 0 < c_min := mul_pos (pow_pos hδ m₀) hεb
  have hε₀_pos : 0 < ε₀ := lt_min (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hc_pos) (by norm_num)
  have hε₀_le_half : ε₀ ≤ 1 / 2 := min_le_right _ _
  have h1m_pos : 0 < 1 - ε₀ := by linarith
  have h1m_lt : 1 - ε₀ < 1 := sub_lt_self 1 hε₀_pos
  set ρ : ℝ := (1 - ε₀) ^ ((m₀ : ℝ)⁻¹)
  have hm₀_real : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀_pos
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos h1m_pos _
  have hρ_lt : ρ < 1 := Real.rpow_lt_one h1m_pos.le h1m_lt (inv_pos.mpr hm₀_real)
  have hρ_pow : ρ ^ m₀ = 1 - ε₀ := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1m_pos.le,
      inv_mul_cancel₀ hm₀_real.ne', Real.rpow_one]
  refine ⟨(1 - ε₀)⁻¹, inv_pos.mpr h1m_pos, ρ, ⟨hρ_pos, hρ_lt⟩, fun ζ hζ s t ↦ ?_⟩
  let _ : MeasurableSpace (JointState S) := ⊤
  have _ : MeasurableSingletonClass (JointState S) := ⟨fun _ ↦ trivial⟩
  set R := M.inducedTransRowStochastic ζ
  set κ := Matrix.rowStochastic.toKernel R
  set P := M.inducedTransMat ζ
  have hRP : R.val.map NNReal.toRealHom = P := M.inducedTransRowStochastic_val_map ζ
  have hPst := M.isStochasticMatrix_inducedTransMat ζ
  have hstat := M.isStationaryMeasure_inducedStationaryDist ⟨ζb, hPrim_b⟩ hδ hζ
  have hprob := M.isProbDist_inducedStationaryDist ⟨ζb, hPrim_b⟩ hδ hζ
  have hcol_le : ε₀ ≤ (R.val.map NNReal.toRealHom ^ m₀).doeblinColSum := by
    rw [hRP, Matrix.doeblinColSum_def]
    calc ε₀ ≤ (Fintype.card (JointState S) : ℝ) * c_min := min_le_left _ _
      _ = ∑ _s' : JointState S, c_min := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ s' : JointState S, (P ^ m₀).colInf s' := Finset.sum_le_sum fun s' _ ↦
          Matrix.le_colInf fun s₀ ↦
            (mul_le_mul_of_nonneg_left
              (Finset.inf'_le (fun p : JointState S × JointState S ↦
                ((M.inducedTransMat ζb) ^ m₀) p.1 p.2) (Finset.mem_univ (s₀, s')))
              (pow_nonneg hδ.le m₀)).trans
              (M.pow_mul_pow_inducedTransMat_le hδ.le ζb hζ m₀ s₀ s')
  have hDoeblin :=
    (Matrix.rowStochastic.isDoeblinMinorized_toKernel_pow_doeblinColSum R m₀
      (hε₀_pos.trans_le hcol_le)).mono_eps hε₀_pos.le hcol_le
  have hinv_κ : κ.Invariant hprob.toPMF.toMeasure := by
    rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
    funext s'
    apply NNReal.coe_injective
    have hpt : ∀ x : JointState S,
        ((hprob.toPMF x).toNNReal : ℝ) = M.inducedStationaryDist ζ x := fun x ↦ by
      have hcoe : (((hprob.toPMF x).toNNReal : ℝ≥0) : ℝ≥0∞) = hprob.toPMF x :=
        ENNReal.coe_toNNReal (hprob.toPMF.apply_ne_top x)
      calc ((hprob.toPMF x).toNNReal : ℝ)
          = (((hprob.toPMF x).toNNReal : ℝ≥0) : ℝ≥0∞).toReal := rfl
        _ = (hprob.toPMF x).toReal := congrArg ENNReal.toReal hcoe
        _ = M.inducedStationaryDist ζ x := by
            rw [IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hprob.nonneg x)]
    have hlhs : (((fun a ↦ (hprob.toPMF a).toNNReal) ᵥ* R.val) s' : ℝ) =
        (M.inducedStationaryDist ζ ᵥ* P) s' := by
      simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul]
      refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
      rw [hpt s₀]
      rfl
    rw [hlhs, hpt s']
    exact congrFun ((isStationaryMeasure_iff P _).mp hstat) s'
  set q : ℕ := t / m₀
  have hmq_le : m₀ * q ≤ t := Nat.mul_div_le t m₀
  have ht_le : t ≤ m₀ * q + m₀ := by
    simpa only [q, mul_add, mul_one] using (Nat.lt_mul_div_succ t hm₀_pos).le
  have hsingle : ∀ k : ℕ, Pi.single s (1 : ℝ) ᵥ* (P ^ k) = (P ^ k) s := fun k ↦ by
    ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have hp_row : IsProbDist ((P ^ (m₀ * q)) s) :=
    hsingle (m₀ * q) ▸ (hPst.pow (m₀ * q)).vecMul_isProbDist (isProbDist_pi_single s)
  have hanti : tvDistVec ((P ^ t) s) (M.inducedStationaryDist ζ) ≤
      tvDistVec ((P ^ (m₀ * q)) s) (M.inducedStationaryDist ζ) := by
    rw [← hsingle t, ← hsingle (m₀ * q)]
    exact hPst.tvDistVec_vecMul_pow_antitone hstat (Pi.single s 1) hmq_le
  have hq_tv : tvDistVec ((P ^ (m₀ * q)) s) (M.inducedStationaryDist ζ) ≤ (1 - ε₀) ^ q := by
    have hmeas_row : (((κ ^ m₀) ^ q) ∘ₘ Measure.dirac s) = hp_row.toPMF.toMeasure := by
      rw [← pow_mul]; exact toKernel_pow_comp_dirac_eq_toMeasure R P hRP (m₀ * q) s hp_row
    have hmeas_dirac : Measure.dirac s = (isProbDist_pi_single s).toPMF.toMeasure := by
      refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), IsProbDist.toPMF_apply]
      by_cases hys : s = y
      · subst hys; simp
      · simp [hys, Ne.symm hys]
    have hinv_pow : (κ ^ m₀).Invariant hprob.toPMF.toMeasure := hinv_κ.pow_comp m₀
    have hmix := hDoeblin.tvDist_pow_comp_invariant_le hinv_pow q (μ := Measure.dirac s)
    rw [hmeas_row, hmeas_dirac, ← two_mul_tvDistVec_eq_tvDist hp_row hprob,
      ← two_mul_tvDistVec_eq_tvDist (isProbDist_pi_single s) hprob] at hmix
    have hle1 := tvDistVec_le_one (isProbDist_pi_single s) hprob
    have hpow_nn := pow_nonneg h1m_pos.le q
    nlinarith
  have hρ_le : (1 - ε₀) ^ q ≤ (1 - ε₀)⁻¹ * ρ ^ t := by
    have hpow_le : ρ ^ (m₀ * q + m₀) ≤ ρ ^ t := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le ht_le
    rw [pow_add, pow_mul, hρ_pow] at hpow_le
    calc (1 - ε₀) ^ q = ((1 - ε₀) ^ q * (1 - ε₀)) * (1 - ε₀)⁻¹ := by
          field_simp [h1m_pos.ne']
      _ ≤ ρ ^ t * (1 - ε₀)⁻¹ := mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr h1m_pos.le)
      _ = (1 - ε₀)⁻¹ * ρ ^ t := mul_comm _ _
  exact hanti.trans (hq_tv.trans hρ_le)

end ExplorationProposition

section StateActionGeometricMixing

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S A : V → Type*}
  [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] (M : NetworkMDP V G S A)

/-- Joint state-action stationary distribution $d^\zeta(s, a) = \mu^\zeta(s)\,\zeta(a \mid s)$. -/
noncomputable def NetworkMDP.stateActionStationary [DecidableEq (JointState S)]
    (ζ : Policy V S A) (z : JointState S × JointAction A) : ℝ :=
  M.inducedStationaryDist ζ z.1 * (jointPolicyDist ζ z.1 z.2).toReal

lemma NetworkMDP.stateActionStationary_def [DecidableEq (JointState S)] (ζ : Policy V S A)
    (z : JointState S × JointAction A) :
    M.stateActionStationary ζ z =
      M.inducedStationaryDist ζ z.1 * (jointPolicyDist ζ z.1 z.2).toReal :=
  rfl

@[simp, grind =]
lemma NetworkMDP.stateActionStationary_apply [DecidableEq (JointState S)] (ζ : Policy V S A)
    (s : JointState S) (a : JointAction A) :
    M.stateActionStationary ζ (s, a) =
      M.inducedStationaryDist ζ s * (jointPolicyDist ζ s a).toReal :=
  rfl

lemma NetworkMDP.stateActionStationary_nonneg [DecidableEq (JointState S)] (ζ : Policy V S A)
    (z : JointState S × JointAction A) :
    0 ≤ M.stateActionStationary ζ z :=
  mul_nonneg
    (div_nonneg (Matrix.treeWeightSum_nonneg (M.isStochasticMatrix_inducedTransMat ζ).nonneg _)
      (Finset.sum_nonneg fun _ _ ↦
        Matrix.treeWeightSum_nonneg (M.isStochasticMatrix_inducedTransMat ζ).nonneg _))
    ENNReal.toReal_nonneg

lemma NetworkMDP.isProbDist_stateActionStationary [DecidableEq (JointState S)]
    [∀ i, Nonempty (S i)] (hMC : HasExplorativeBasePolicy M) {δ : ℝ} (hδ : 0 < δ)
    {ζ : Policy V S A} (hζ : ζ ∈ PiDelta S A δ) :
    IsProbDist (M.stateActionStationary ζ) := by
  have hprob := M.isProbDist_inducedStationaryDist hMC hδ hζ
  refine ⟨M.stateActionStationary_nonneg ζ, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [NetworkMDP.stateActionStationary_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one,
    mul_one, hprob.sum_eq_one]

lemma NetworkMDP.isStationaryMeasure_stateActionStationary [DecidableEq (JointState S)]
    (hMC : HasExplorativeBasePolicy M) {δ : ℝ} (hδ : 0 < δ) {ζ : Policy V S A}
    (hζ : ζ ∈ PiDelta S A δ) :
    IsStationaryMeasure (M.stateActionTransMat ζ) (M.stateActionStationary ζ) := by
  have hstat := M.isStationaryMeasure_inducedStationaryDist hMC hδ hζ
  have hs := congrFun ((isStationaryMeasure_iff _ _).mp hstat)
  simp only [Matrix.vecMul, dotProduct] at hs
  rw [isStationaryMeasure_iff]
  ext ⟨s', a'⟩
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
    NetworkMDP.stateActionStationary_apply, NetworkMDP.stateActionTransMat_apply]
  calc ∑ s : JointState S, ∑ a : JointAction A,
          (M.inducedStationaryDist ζ s * (jointPolicyDist ζ s a).toReal) *
            ((M.globalTrans s a s').toReal * (jointPolicyDist ζ s' a').toReal)
      = (∑ s : JointState S, M.inducedStationaryDist ζ s *
          ∑ a : JointAction A, (jointPolicyDist ζ s a).toReal * (M.globalTrans s a s').toReal) *
          (jointPolicyDist ζ s' a').toReal := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ s : JointState S, M.inducedStationaryDist ζ s * M.inducedTransMat ζ s s') *
          (jointPolicyDist ζ s' a').toReal := by
        simp_rw [← M.inducedTransMat_apply_eq_sum ζ _ s']
    _ = M.inducedStationaryDist ζ s' * (jointPolicyDist ζ s' a').toReal := by
        rw [hs s']

/-- Primitivity of the induced state-action transition matrix for any $\zeta \in \Pi_\delta$. -/
theorem NetworkMDP.isPrimitive_stateActionTransMat_of_mem_piDelta
    [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    (hMC : HasExplorativeBasePolicy M) {δ : ℝ} (hδ : 0 < δ) {ζ : Policy V S A}
    (hζ : ζ ∈ PiDelta S A δ) :
    (M.stateActionTransMat ζ).IsPrimitive := by
  obtain ⟨k, _, hk⟩ := (M.isPrimitive_inducedTransMat_of_mem_piDelta hMC hδ hζ).exists_pos_pow
  refine ⟨(M.isStochasticMatrix_stateActionTransMat ζ).nonneg, k + 1, Nat.succ_pos k,
    fun ⟨s, a⟩ ⟨s', a'⟩ ↦ ?_⟩
  rw [M.stateActionTransMat_pow_succ ζ k s s' a a']
  obtain ⟨s₁, hs₁⟩ := (M.globalTrans s a).isProbDist_toProbDist.exists_pos
  have hsum : 0 < ∑ u : JointState S,
      (M.globalTrans s a u).toReal * ((M.inducedTransMat ζ) ^ k) u s' :=
    Finset.sum_pos'
      (fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Matrix.pow_apply_nonneg (M.isStochasticMatrix_inducedTransMat ζ).nonneg k u s'))
      ⟨s₁, Finset.mem_univ s₁, mul_pos hs₁ (hk s₁ s')⟩
  exact mul_pos hsum (hδ.trans_le (hζ s' a'))

lemma NetworkMDP.eq_stateActionStationary_of_isStationaryMeasure
    [DecidableEq (JointState S)] [∀ i, Nonempty (S i)]
    (hMC : HasExplorativeBasePolicy M) {δ : ℝ} (hδ : 0 < δ) {ζ : Policy V S A}
    (hζ : ζ ∈ PiDelta S A δ) {d : JointState S × JointAction A → ℝ}
    (hstat : IsStationaryMeasure (M.stateActionTransMat ζ) d) (hprob : IsProbDist d) :
    d = M.stateActionStationary ζ := by
  classical
  exact Matrix.eq_of_isIrreducible_isStationaryMeasure_isProbDist
    (M.isPrimitive_stateActionTransMat_of_mem_piDelta hMC hδ hζ).isIrreducible hstat hprob
    (M.isStationaryMeasure_stateActionStationary hMC hδ hζ)
    (M.isProbDist_stateActionStationary hMC hδ hζ)

/-- Local state configuration restricted to the $\beta$-hop neighborhood $\mathcal{N}_i^\beta$. -/
abbrev BetaHopState {V : Type*} (G : SimpleGraph V) (S : V → Type*) (β : ℕ) (i : V) : Type _ :=
  ∀ j : {j : V // j ∈ hopNhd G β i}, S j.1

/-- Local action configuration restricted to the $\beta$-hop neighborhood $\mathcal{N}_i^\beta$. -/
abbrev BetaHopAction {V : Type*} (G : SimpleGraph V) (A : V → Type*) (β : ℕ) (i : V) : Type _ :=
  ∀ j : {j : V // j ∈ hopNhd G β i}, A j.1

/-- Marginal stationary distribution $d^\zeta_{i,\beta}(z') = \sum_{z : z_{\mathcal{N}_i^\beta}
= z'} d^\zeta(z)$ over the $\beta$-hop neighborhood of agent $i$. -/
noncomputable def NetworkMDP.betaHopMarginalDist [DecidableEq (JointState S)]
    (ζ : Policy V S A) (β : ℕ) (i : V) (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    ℝ := by
  classical
  exact ∑ z ∈ Finset.univ.filter (fun z : JointState S × JointAction A ↦
      (fun j : {j : V // j ∈ hopNhd G β i} ↦ z.1 j.1) = z_loc.1 ∧
        (fun j : {j : V // j ∈ hopNhd G β i} ↦ z.2 j.1) = z_loc.2),
    M.stateActionStationary ζ z

lemma NetworkMDP.betaHopMarginalDist_def [DecidableEq (JointState S)]
    (ζ : Policy V S A) (β : ℕ) (i : V) (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    M.betaHopMarginalDist ζ β i z_loc = by
      classical
      exact ∑ z ∈ Finset.univ.filter (fun z : JointState S × JointAction A ↦
          (fun j : {j : V // j ∈ hopNhd G β i} ↦ z.1 j.1) = z_loc.1 ∧
            (fun j : {j : V // j ∈ hopNhd G β i} ↦ z.2 j.1) = z_loc.2),
        M.stateActionStationary ζ z :=
  rfl

lemma NetworkMDP.betaHopMarginalDist_nonneg [DecidableEq (JointState S)]
    (ζ : Policy V S A) (β : ℕ) (i : V) (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    0 ≤ M.betaHopMarginalDist ζ β i z_loc := by
  classical
  rw [M.betaHopMarginalDist_def]
  exact Finset.sum_nonneg fun z _ ↦ M.stateActionStationary_nonneg ζ z

lemma NetworkMDP.betaHopMarginalDist_isProbDist [DecidableEq (JointState S)]
    [∀ i, Nonempty (S i)] (hMC : HasExplorativeBasePolicy M) {δ : ℝ} (hδ : 0 < δ)
    {ζ : Policy V S A} (hζ : ζ ∈ PiDelta S A δ) (β : ℕ) (i : V)
    [DecidablePred (· ∈ hopNhd G β i)] :
    IsProbDist (M.betaHopMarginalDist ζ β i) := by
  classical
  refine ⟨M.betaHopMarginalDist_nonneg ζ β i, ?_⟩
  let proj : JointState S × JointAction A → BetaHopState G S β i × BetaHopAction G A β i :=
    fun z ↦ (fun j ↦ z.1 j.1, fun j ↦ z.2 j.1)
  have hfib : ∀ z_loc, M.betaHopMarginalDist ζ β i z_loc =
      ∑ z ∈ Finset.univ.filter (fun z ↦ proj z = z_loc), M.stateActionStationary ζ z :=
    fun z_loc ↦ by
      rw [M.betaHopMarginalDist_def]
      exact Finset.sum_congr (by ext z; simp [proj, Prod.ext_iff]) fun _ _ ↦ rfl
  simp_rw [hfib]
  rw [Finset.sum_fiberwise_of_maps_to (fun z _ ↦ Finset.mem_univ (proj z))]
  exact (M.isProbDist_stateActionStationary hMC hδ hζ).sum_eq_one

lemma NetworkMDP.betaHopMarginalDist_apply_restrict [DecidableEq (JointState S)]
    (ζ : Policy V S A) (β : ℕ) (i : V) (s : JointState S) (a : JointAction A)
    [DecidablePred (fun z : JointState S × JointAction A ↦
      ∀ j ∈ hopNhd G β i, z.1 j = s j ∧ z.2 j = a j)] :
    M.betaHopMarginalDist ζ β i (fun j ↦ s j.1, fun j ↦ a j.1) =
      ∑ z ∈ Finset.univ.filter (fun z : JointState S × JointAction A ↦
          ∀ j ∈ hopNhd G β i, z.1 j = s j ∧ z.2 j = a j),
        M.stateActionStationary ζ z := by
  classical
  rw [M.betaHopMarginalDist_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Subtype.forall, mem_hopNhd]
  exact ⟨fun ⟨h1, h2⟩ j hj ↦ ⟨h1 j hj, h2 j hj⟩,
    fun h ↦ ⟨fun j hj ↦ (h j hj).1, fun j hj ↦ (h j hj).2⟩⟩

lemma NetworkMDP.stateActionStationary_le_betaHopMarginalDist [DecidableEq (JointState S)]
    [∀ i, Nonempty (S i)] [∀ i, Nonempty (A i)] (ζ : Policy V S A) (β : ℕ) (i : V)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    ∃ z : JointState S × JointAction A,
      M.stateActionStationary ζ z ≤ M.betaHopMarginalDist ζ β i z_loc := by
  classical
  let s : JointState S := fun j ↦
    if hj : j ∈ hopNhd G β i then z_loc.1 ⟨j, hj⟩ else Classical.arbitrary (S j)
  let a : JointAction A := fun j ↦
    if hj : j ∈ hopNhd G β i then z_loc.2 ⟨j, hj⟩ else Classical.arbitrary (A j)
  have hmem : (s, a) ∈ Finset.univ.filter (fun z : JointState S × JointAction A ↦
      (fun j : {j : V // j ∈ hopNhd G β i} ↦ z.1 j.1) = z_loc.1 ∧
        (fun j : {j : V // j ∈ hopNhd G β i} ↦ z.2 j.1) = z_loc.2) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨funext fun j ↦ dite_eq_left j.2, funext fun j ↦ dite_eq_left j.2⟩⟩
  refine ⟨(s, a), ?_⟩
  rw [M.betaHopMarginalDist_def]
  exact Finset.single_le_sum (fun z _ ↦ M.stateActionStationary_nonneg ζ z) hmem

/-- Uniform minimum $\beta$-hop marginal stationary probability
$\xi(\sigma, \beta) = \inf_{\zeta \text{ }\sigma\text{-reg}} \inf_{i \in V}
\inf_{z' \in \mathcal{Z}_{\mathcal{N}_i^\beta}} d^\zeta_{i,\beta}(z')$. -/
noncomputable def NetworkMDP.xiMix [DecidableEq (JointState S)] (σ : ℝ) (β : ℕ) : ℝ :=
  ⨅ ζ : {ζ : Policy V S A // IsPolicySigmaRegular σ ζ},
    ⨅ i : V,
      ⨅ z_loc : BetaHopState G S β i × BetaHopAction G A β i,
        M.betaHopMarginalDist ζ.1 β i z_loc

lemma NetworkMDP.xiMix_def [DecidableEq (JointState S)] (σ : ℝ) (β : ℕ) :
    M.xiMix σ β =
      ⨅ ζ : {ζ : Policy V S A // IsPolicySigmaRegular σ ζ},
        ⨅ i : V,
          ⨅ z_loc : BetaHopState G S β i × BetaHopAction G A β i,
            M.betaHopMarginalDist ζ.1 β i z_loc :=
  rfl

lemma NetworkMDP.xiMix_le_betaHopMarginalDist [DecidableEq (JointState S)]
    {σ : ℝ} {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ) (β : ℕ) (i : V)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    M.xiMix σ β ≤ M.betaHopMarginalDist ζ β i z_loc := by
  have hb1 : BddBelow (Set.range fun ζ' : {ζ' : Policy V S A // IsPolicySigmaRegular σ ζ'} ↦
      ⨅ i' : V, ⨅ z' : BetaHopState G S β i' × BetaHopAction G A β i',
        M.betaHopMarginalDist ζ'.1 β i' z') := by
    refine ⟨0, Set.forall_mem_range.mpr fun ζ' ↦ ?_⟩
    by_cases hV : IsEmpty V
    · simp
    · have : Nonempty V := not_isEmpty_iff.mp hV
      refine le_ciInf fun i' ↦ ?_
      by_cases hne : Nonempty (BetaHopState G S β i' × BetaHopAction G A β i')
      · exact le_ciInf fun z' ↦ M.betaHopMarginalDist_nonneg ζ'.1 β i' z'
      · let _ := not_nonempty_iff.mp hne
        simp
  have hb2 : BddBelow (Set.range fun i' : V ↦
      ⨅ z' : BetaHopState G S β i' × BetaHopAction G A β i',
        M.betaHopMarginalDist ζ β i' z') := (Set.finite_range _).bddBelow
  have hb3 : BddBelow (Set.range fun z' : BetaHopState G S β i × BetaHopAction G A β i ↦
      M.betaHopMarginalDist ζ β i z') := (Set.finite_range _).bddBelow
  calc M.xiMix σ β
      ≤ ⨅ i' : V, ⨅ z' : BetaHopState G S β i' × BetaHopAction G A β i',
          M.betaHopMarginalDist ζ β i' z' := ciInf_le hb1 ⟨ζ, hζ⟩
    _ ≤ ⨅ z' : BetaHopState G S β i × BetaHopAction G A β i,
          M.betaHopMarginalDist ζ β i z' := ciInf_le hb2 i
    _ ≤ M.betaHopMarginalDist ζ β i z_loc := ciInf_le hb3 z_loc

theorem NetworkMDP.xiMix_pos [DecidableEq (JointState S)] [Nonempty V] [∀ i, Nonempty (S i)]
    [∀ i, Nonempty (A i)] (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) :
    0 < M.xiMix σ β := by
  set δ : ℝ := (Real.exp ((Fintype.card V : ℝ) * σ) * ∏ i : V, (Fintype.card (A i) : ℝ))⁻¹
  have hδ : 0 < δ := inv_exp_card_mul_prod_card_pos A σ
  obtain ⟨c_min, hc_pos, hbound⟩ := M.inducedStationaryDist_pos_uniform hMC hδ
  have hζ_ne : Nonempty {ζ : Policy V S A // IsPolicySigmaRegular σ ζ} :=
    ⟨⟨fun i _ ↦ PMF.uniformFintype (A i), uniformPolicy_isPolicySigmaRegular S A hσ⟩⟩
  have hc_le : c_min * δ ≤ M.xiMix σ β := by
    refine le_ciInf fun ⟨ζ, hζ⟩ ↦ le_ciInf fun i ↦ le_ciInf fun z_loc ↦ ?_
    have hpi : ζ ∈ PiDelta S A δ := mem_piDelta_of_isPolicySigmaRegular hζ
    obtain ⟨z, hz⟩ := M.stateActionStationary_le_betaHopMarginalDist ζ β i z_loc
    exact (mul_le_mul (hbound ζ hpi z.1) (hpi z.1 z.2) hδ.le
      (hc_pos.le.trans (hbound ζ hpi z.1))).trans hz
  exact (mul_pos hc_pos hδ).trans_le hc_le

/-- **Lemma `network-assp:geometric-mixing`**: under `HasExplorativeBasePolicy M` and
$\sigma \ge 0$, there exist $K_1 > 0$ and $K_2 \ge 1$ depending only on $(M, \sigma)$ such that
every $\sigma$-regular policy $\zeta$ induces a primitive (irreducible and aperiodic) state-action
Markov chain with strictly positive stationary distribution $d^\zeta$, exponential mixing in both
total variation and event sums, and strictly positive uniform $\beta$-hop marginal infimum
$\xi(\sigma, \beta) > 0$. -/
theorem NetworkMDP.stateAction_geometric_mixing [Nonempty V] [∀ i, Nonempty (S i)]
    [∀ i, Nonempty (A i)] [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 1 ≤ K₂ ∧
      (∀ ζ : Policy V S A, IsPolicySigmaRegular σ ζ →
        (M.stateActionTransMat ζ).IsPrimitive ∧
        (M.stateActionTransMat ζ).IsIrreducible ∧
        (M.stateActionTransMat ζ).IsAperiodic ∧
        IsProbDist (M.stateActionStationary ζ) ∧
        IsStationaryMeasure (M.stateActionTransMat ζ) (M.stateActionStationary ζ) ∧
        (∀ z : JointState S × JointAction A, 0 < M.stateActionStationary ζ z) ∧
        (∀ (z' : JointState S × JointAction A) (t : ℕ),
          tvDistVec (((M.stateActionTransMat ζ) ^ t) z') (M.stateActionStationary ζ) ≤
            K₁ * Real.exp (-(t : ℝ) / K₂)) ∧
        (∀ (z' : JointState S × JointAction A) (t : ℕ)
          (K : Finset (JointState S × JointAction A)),
          |∑ z ∈ K, (M.stateActionStationary ζ z - ((M.stateActionTransMat ζ) ^ t) z' z)| ≤
            K₁ * Real.exp (-(t : ℝ) / K₂))) ∧
      (∀ β : ℕ, 0 < M.xiMix σ β ∧
        ∀ (ζ : Policy V S A), IsPolicySigmaRegular σ ζ → ∀ (i : V)
          (z_loc : BetaHopState G S β i × BetaHopAction G A β i),
          M.xiMix σ β ≤ M.betaHopMarginalDist ζ β i z_loc) := by
  set δ : ℝ := (Real.exp ((Fintype.card V : ℝ) * σ) * ∏ i : V, (Fintype.card (A i) : ℝ))⁻¹
  have hδ : 0 < δ := inv_exp_card_mul_prod_card_pos A σ
  obtain ⟨C, hC, ρ, ⟨hρ_pos, hρ_lt⟩, hmix⟩ := M.inducedTransMat_geometric_mixing hMC hδ
  have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt
  set K₁ : ℝ := max 1 (C / ρ)
  set K₂ : ℝ := max 1 (-(Real.log ρ)⁻¹)
  have hK₁_pos : 0 < K₁ := zero_lt_one.trans_le (le_max_left 1 (C / ρ))
  have hK₂_one : 1 ≤ K₂ := le_max_left 1 (-(Real.log ρ)⁻¹)
  have hK₂_pos : 0 < K₂ := zero_lt_one.trans_le hK₂_one
  have hρ_exp : ρ ≤ Real.exp (-1 / K₂) := by
    have hlog_le : Real.log ρ ≤ -1 / K₂ := by
      have h1 : 1 ≤ K₂ * (-Real.log ρ) := by
        calc (1 : ℝ) = (-(Real.log ρ)⁻¹) * (-Real.log ρ) := by
              rw [neg_mul_neg, inv_mul_cancel₀ hlog_neg.ne]
          _ ≤ K₂ * (-Real.log ρ) :=
              mul_le_mul_of_nonneg_right
                (le_max_right 1 (-(Real.log ρ)⁻¹)) (neg_pos.mpr hlog_neg).le
      rwa [neg_div, le_neg, div_le_iff₀' hK₂_pos]
    exact (Real.exp_log hρ_pos).symm.trans_le (Real.exp_le_exp.mpr hlog_le)
  refine ⟨K₁, hK₁_pos, K₂, hK₂_one, fun ζ hζ ↦ ?_, fun β ↦
    ⟨M.xiMix_pos hMC hσ β, fun ζ hζ i z_loc ↦ M.xiMix_le_betaHopMarginalDist hζ β i z_loc⟩⟩
  have hpi : ζ ∈ PiDelta S A δ := mem_piDelta_of_isPolicySigmaRegular hζ
  have hPrim := M.isPrimitive_stateActionTransMat_of_mem_piDelta hMC hδ hpi
  have hIrr := hPrim.isIrreducible
  have hAp := ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp hPrim).2
  have hprob := M.isProbDist_stateActionStationary hMC hδ hpi
  have hstat := M.isStationaryMeasure_stateActionStationary hMC hδ hpi
  have hpos := Matrix.pos_of_isIrreducible_isStationaryMeasure_isProbDist hIrr hstat hprob
  have htv : ∀ (z' : JointState S × JointAction A) (t : ℕ),
      tvDistVec (((M.stateActionTransMat ζ) ^ t) z') (M.stateActionStationary ζ) ≤
        K₁ * Real.exp (-(t : ℝ) / K₂) := by
    intro ⟨s, a⟩ t
    rcases t with _ | t
    · have hrow0 : IsProbDist (((M.stateActionTransMat ζ) ^ 0) (s, a)) := by
        have heq : Pi.single (s, a) (1 : ℝ) ᵥ* ((M.stateActionTransMat ζ) ^ 0) =
            ((M.stateActionTransMat ζ) ^ 0) (s, a) := by
          ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
        exact heq ▸ ((M.isStochasticMatrix_stateActionTransMat ζ).pow 0).vecMul_isProbDist
          (isProbDist_pi_single (s, a))
      have hle1 := tvDistVec_le_one hrow0 hprob
      simpa only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one] using
        hle1.trans (le_max_left 1 (C / ρ))
    · have hsum_tv :
          tvDistVec (((M.stateActionTransMat ζ) ^ (t + 1)) (s, a))
              (M.stateActionStationary ζ) =
            tvDistVec
              ((fun s₁ : JointState S ↦ (M.globalTrans s a s₁).toReal) ᵥ*
                ((M.inducedTransMat ζ) ^ t))
              (M.inducedStationaryDist ζ) := by
        rw [tvDistVec_apply, tvDistVec_apply]
        congr 1
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        have hpt : ∀ a' : JointAction A,
            |((M.stateActionTransMat ζ) ^ (t + 1)) (s, a) (s', a') -
                M.stateActionStationary ζ (s', a')| =
              |((fun s₁ : JointState S ↦ (M.globalTrans s a s₁).toReal) ᵥ*
                  ((M.inducedTransMat ζ) ^ t)) s' -
                  M.inducedStationaryDist ζ s'| *
                (jointPolicyDist ζ s' a').toReal := fun a' ↦ by
          rw [M.stateActionTransMat_pow_succ ζ t s s' a a',
            NetworkMDP.stateActionStationary_apply, ← sub_mul, abs_mul,
            abs_of_nonneg ENNReal.toReal_nonneg]
          rfl
        simp_rw [hpt, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
      have hbd1 : tvDistVec (((M.stateActionTransMat ζ) ^ (t + 1)) (s, a))
          (M.stateActionStationary ζ) ≤ C * ρ ^ t := by
        rw [hsum_tv]
        calc tvDistVec ((fun s₁ : JointState S ↦ (M.globalTrans s a s₁).toReal) ᵥ*
                ((M.inducedTransMat ζ) ^ t)) (M.inducedStationaryDist ζ)
            ≤ ∑ s₁ : JointState S, (M.globalTrans s a s₁).toReal *
                tvDistVec (((M.inducedTransMat ζ) ^ t) s₁) (M.inducedStationaryDist ζ) :=
              Matrix.tvDistVec_vecMul_le_sum ((M.inducedTransMat ζ) ^ t)
                (M.inducedStationaryDist ζ) (M.globalTrans s a).isProbDist_toProbDist
          _ ≤ ∑ s₁ : JointState S, (M.globalTrans s a s₁).toReal * (C * ρ ^ t) :=
              Finset.sum_le_sum fun s₁ _ ↦
                mul_le_mul_of_nonneg_left (hmix ζ hpi s₁ t) ENNReal.toReal_nonneg
          _ = C * ρ ^ t := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      have hbd2 : C * ρ ^ t ≤ K₁ * Real.exp (-((t + 1 : ℕ) : ℝ) / K₂) := by
        have hrew : C * ρ ^ t = (C / ρ) * ρ ^ (t + 1) := by
          rw [pow_succ']; field_simp [hρ_pos.ne']
        have hpow_exp : ρ ^ (t + 1) ≤ Real.exp (-((t + 1 : ℕ) : ℝ) / K₂) :=
          (pow_le_pow_left₀ hρ_pos.le hρ_exp (t + 1)).trans_eq
            (by rw [← Real.exp_nat_mul]; congr 1; ring)
        rw [hrew]
        exact mul_le_mul (le_max_right 1 (C / ρ)) hpow_exp (pow_nonneg hρ_pos.le (t + 1)) hK₁_pos.le
      exact hbd1.trans hbd2
  refine ⟨hPrim, hIrr, hAp, hprob, hstat, hpos, htv, fun z' t K ↦ ?_⟩
  have hrow_t : IsProbDist (((M.stateActionTransMat ζ) ^ t) z') := by
    have heq : Pi.single z' (1 : ℝ) ᵥ* ((M.stateActionTransMat ζ) ^ t) =
        ((M.stateActionTransMat ζ) ^ t) z' := by
      ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    exact heq ▸ ((M.isStochasticMatrix_stateActionTransMat ζ).pow t).vecMul_isProbDist
      (isProbDist_pi_single z')
  have hsum_eq : ∑ z : JointState S × JointAction A, M.stateActionStationary ζ z =
      ∑ z : JointState S × JointAction A, ((M.stateActionTransMat ζ) ^ t) z' z :=
    hprob.sum_eq_one.trans hrow_t.sum_eq_one.symm
  exact (abs_sum_sub_le_tvDistVec hsum_eq K).trans
    ((tvDistVec_comm _ _).trans_le (htv z' t))

end StateActionGeometricMixing

end Papers.arxiv_2211_17116
