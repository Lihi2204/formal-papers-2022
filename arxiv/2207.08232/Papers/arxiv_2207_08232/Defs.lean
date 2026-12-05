module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Gabriele Oliva,
   Christoforos N. Hadjicostis, Karl H. Johansson, "Distributed Finite Time k-means Clustering
   with Quantized Communucation and Transmission Stopping", arXiv:2207.08232 (v1),
   https://arxiv.org/abs/2207.08232. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.PiLex

/-!
# Core Definitions for Distributed Finite-Time Quantized $k$-Means Clustering

This module defines the shared mathematical structures, operators, and protocol state transitions
for Apostolos I. Rikos, Gabriele Oliva, Christoforos N. Hadjicostis, and Karl H. Johansson,
*"Distributed Finite Time $k$-means Clustering with Quantized Communucation and Transmission
Stopping"* (`arXiv:2207.08232v1`) under standard Lean axioms:

1. **Section II — Round-robin outgoing-arc orderings**: `RoundRobinOrder` and periodic target
   selection `RoundRobinOrder.target`.
2. **Section III — Synchronous $\max$- and $\min$-consensus**: `closedInNeighborFinset`,
   `maxConsensusStep`, `maxConsensusIter`, `minConsensusStep`, `minConsensusIter`,
   `vecMaxConsensusIter`, and `vecMinConsensusIter`.
3. **Section IV — Quantized $k$-means clustering and Problem P1**: `quantizedToEuclidean`,
   `IsAssociationMatrix`, `associationMatrixOfAssign`, `kmeansObjective`, `distanceObjective`,
   `IsNearestAssignment`, `nearestClusterIndex`, `clusterMemberFinset`, `refinementCentroid`, and
   `IsLocallyOptimalKMeansSolution`.
4. **Section V-A — Multidimensional deterministic exact quantized average consensus (Algorithm 1)**:
   `exactAverage`, `exactWeightedAverage`, `AchievesExactQuantizedAverageConsensus`,
   `AchievesExactWeightedQuantizedConsensus`, `vecLexLe`, `eventTriggerPass`,
   `QuantizedConsensusState`, `QuantizedConsensusState.qState`, `alg1WeightedInit`, `alg1Init`,
   `alg1PostReceiveY`, `alg1PostReceiveZ`, `alg1Fires`, `alg1Step`, `alg1Dest`, `alg1WeightedRun`,
   `alg1Run`, `ConvergesWithinSteps`, and `WeightedConvergesWithinSteps`.

## Main declarations

- `Papers.arxiv_2207_08232.RoundRobinOrder`, `Papers.arxiv_2207_08232.RoundRobinOrder.target`
- `Papers.arxiv_2207_08232.maxConsensusStep`, `Papers.arxiv_2207_08232.maxConsensusIter`,
  `Papers.arxiv_2207_08232.minConsensusStep`, `Papers.arxiv_2207_08232.minConsensusIter`,
  `Papers.arxiv_2207_08232.vecMaxConsensusIter`, `Papers.arxiv_2207_08232.vecMinConsensusIter`
- `Papers.arxiv_2207_08232.quantizedToEuclidean`,
  `Papers.arxiv_2207_08232.IsAssociationMatrix`,
  `Papers.arxiv_2207_08232.associationMatrixOfAssign`,
  `Papers.arxiv_2207_08232.kmeansObjective`, `Papers.arxiv_2207_08232.distanceObjective`,
  `Papers.arxiv_2207_08232.IsNearestAssignment`, `Papers.arxiv_2207_08232.nearestClusterIndex`,
  `Papers.arxiv_2207_08232.clusterMemberFinset`, `Papers.arxiv_2207_08232.refinementCentroid`,
  `Papers.arxiv_2207_08232.IsLocallyOptimalKMeansSolution`
- `Papers.arxiv_2207_08232.exactAverage`, `Papers.arxiv_2207_08232.exactWeightedAverage`,
  `Papers.arxiv_2207_08232.AchievesExactQuantizedAverageConsensus`,
  `Papers.arxiv_2207_08232.AchievesExactWeightedQuantizedConsensus`
- `Papers.arxiv_2207_08232.vecLexLe`, `Papers.arxiv_2207_08232.eventTriggerPass`,
  `Papers.arxiv_2207_08232.QuantizedConsensusState`,
  `Papers.arxiv_2207_08232.QuantizedConsensusState.qState`,
  `Papers.arxiv_2207_08232.alg1WeightedInit`, `Papers.arxiv_2207_08232.alg1Init`,
  `Papers.arxiv_2207_08232.alg1PostReceiveY`, `Papers.arxiv_2207_08232.alg1PostReceiveZ`,
  `Papers.arxiv_2207_08232.alg1Fires`, `Papers.arxiv_2207_08232.alg1Step`,
  `Papers.arxiv_2207_08232.alg1Dest`, `Papers.arxiv_2207_08232.alg1WeightedRun`,
  `Papers.arxiv_2207_08232.alg1Run`, `Papers.arxiv_2207_08232.ConvergesWithinSteps`,
  `Papers.arxiv_2207_08232.WeightedConvergesWithinSteps`

## Source correspondence

- `Paper.tex`:
  - Section II: `RoundRobinOrder`, `RoundRobinOrder.target`.
  - Section III (, Eq. (1)): `closedInNeighborFinset`,
    `maxConsensusStep`, `maxConsensusIter`, `minConsensusStep`, `minConsensusIter`,
    `vecMaxConsensusIter`, `vecMinConsensusIter`.
  - Section IV: `quantizedToEuclidean`, `IsAssociationMatrix`,
    `associationMatrixOfAssign`, `kmeansObjective`, `distanceObjective`, `IsNearestAssignment`,
    `nearestClusterIndex`, `clusterMemberFinset`, `refinementCentroid`,
    `IsLocallyOptimalKMeansSolution`.
  - Section V-A: `exactAverage`, `exactWeightedAverage`,
    `AchievesExactQuantizedAverageConsensus`, `AchievesExactWeightedQuantizedConsensus`,
    `vecLexLe`, `eventTriggerPass`, `QuantizedConsensusState`, `QuantizedConsensusState.qState`,
    `alg1WeightedInit`, `alg1Init`, `alg1PostReceiveY`, `alg1PostReceiveZ`, `alg1Fires`,
    `alg1Step`, `alg1Dest`, `alg1WeightedRun`, `alg1Run`, `ConvergesWithinSteps`,
    `WeightedConvergesWithinSteps`.

## Formalization Notes

See `Papers.arxiv_2207_08232.QuantizedConsensus`,
`Papers.arxiv_2207_08232.ExponentialLowerBound`, and
`Papers.arxiv_2207_08232.DistributedKMeans` for discrepancy counterexamples and repairs.
-/

public section

open Finset Function Set

namespace Papers.arxiv_2207_08232

/-! ### Section II: Round-Robin Outgoing-Arc Ordering -/

section RoundRobin
variable {V : Type*}

/-- A predetermined round-robin ordering of outgoing arcs at every node `j : V`, assigning a
bijection between the out-neighborhood `G.outNeighborSet j` and `Fin (G.outDegree j)`. -/
structure RoundRobinOrder [Fintype V] (G : Digraph V) where
  /-- For each node `j : V`, a bijection from its out-neighbors `G.outNeighborSet j` to
  `Fin (G.outDegree j)`. -/
  order (j : V) : G.outNeighborSet j ≃ Fin (G.outDegree j)

/-- The out-neighbor of node `j` selected at transmission counter `tr : ℕ` under the round-robin
ordering `P`, cycling through `Fin (G.outDegree j)` via `tr % G.outDegree j` (and defaulting to `j`
if `G.outDegree j = 0`). -/
noncomputable def RoundRobinOrder.target [Fintype V] {G : Digraph V}
    (P : RoundRobinOrder G) (j : V) (tr : ℕ) : V :=
  if h : 0 < G.outDegree j then
    ((P.order j).symm ⟨tr % G.outDegree j, Nat.mod_lt tr h⟩).1
  else
    j

lemma RoundRobinOrder.target_def [Fintype V] {G : Digraph V}
    (P : RoundRobinOrder G) (j : V) (tr : ℕ) :
    P.target j tr =
      if h : 0 < G.outDegree j then
        ((P.order j).symm ⟨tr % G.outDegree j, Nat.mod_lt tr h⟩).1
      else
        j := by rfl

theorem RoundRobinOrder.target_of_pos [Fintype V] {G : Digraph V}
    (P : RoundRobinOrder G) {j : V} (h : 0 < G.outDegree j) (tr : ℕ) :
    P.target j tr = ((P.order j).symm ⟨tr % G.outDegree j, Nat.mod_lt tr h⟩).1 := by
  simp [RoundRobinOrder.target_def, h]

end RoundRobin

/-! ### Section III: Synchronous Max- and Min-Consensus -/

section ConsensusDefs
variable {V α : Type*} [Fintype V] [LinearOrder α]

/-- The finite closed in-neighborhood `𝒩_j⁻ ∪ {v_j}` of node `j : V` as a `Finset V`. -/
noncomputable def closedInNeighborFinset (G : Digraph V) (j : V) : Finset V :=
  @Set.toFinset V (G.closedInNeighborhood j)
    (@Subtype.fintype V (· ∈ G.closedInNeighborhood j) (Classical.decPred _) ‹Fintype V›)

@[simp, grind =] theorem mem_closedInNeighborFinset_iff (G : Digraph V) (i j : V) :
    i ∈ closedInNeighborFinset G j ↔ i ∈ G.closedInNeighborhood j := by
  let _ : DecidablePred (· ∈ G.closedInNeighborhood j) := Classical.decPred _
  exact Set.mem_toFinset

/-- The closed in-neighborhood `closedInNeighborFinset G j` is nonempty (containing `j`). -/
theorem closedInNeighborFinset_nonempty (G : Digraph V) (j : V) :
    (closedInNeighborFinset G j).Nonempty :=
  ⟨j, (mem_closedInNeighborFinset_iff G j j).mpr (G.self_mem_closedInNeighborhood j)⟩

/-- One synchronous step of distributed `max`-consensus:
`x_j[μ + 1] = max_{v_i ∈ 𝒩_j⁻ ∪ {v_j}} x_i[μ]`. -/
noncomputable def maxConsensusStep (G : Digraph V) (x : V → α) (j : V) : α :=
  (closedInNeighborFinset G j).sup' (closedInNeighborFinset_nonempty G j) x

lemma maxConsensusStep_def (G : Digraph V) (x : V → α) (j : V) :
    maxConsensusStep G x j =
      (closedInNeighborFinset G j).sup' (closedInNeighborFinset_nonempty G j) x := by rfl

/-- State vector after `μ` synchronous steps of distributed `max`-consensus from `x₀`. -/
noncomputable def maxConsensusIter (G : Digraph V) (μ : ℕ) (x₀ : V → α) : V → α :=
  (maxConsensusStep G)^[μ] x₀

lemma maxConsensusIter_def (G : Digraph V) (μ : ℕ) (x₀ : V → α) :
    maxConsensusIter G μ x₀ = (maxConsensusStep G)^[μ] x₀ := by rfl

@[simp, grind =] theorem maxConsensusIter_zero (G : Digraph V) (x₀ : V → α) :
    maxConsensusIter G 0 x₀ = x₀ := by rfl

@[simp] theorem maxConsensusIter_succ (G : Digraph V) (μ : ℕ) (x₀ : V → α) :
    maxConsensusIter G (μ + 1) x₀ = maxConsensusStep G (maxConsensusIter G μ x₀) :=
by
  exact Function.iterate_succ_apply' (maxConsensusStep G) μ x₀

/-- One synchronous step of distributed `min`-consensus:
`x_j[μ + 1] = min_{v_i ∈ 𝒩_j⁻ ∪ {v_j}} x_i[μ]`. -/
noncomputable def minConsensusStep (G : Digraph V) (x : V → α) (j : V) : α :=
  (closedInNeighborFinset G j).inf' (closedInNeighborFinset_nonempty G j) x

lemma minConsensusStep_def (G : Digraph V) (x : V → α) (j : V) :
    minConsensusStep G x j =
      (closedInNeighborFinset G j).inf' (closedInNeighborFinset_nonempty G j) x := by rfl

/-- State vector after `μ` synchronous steps of distributed `min`-consensus from `x₀`. -/
noncomputable def minConsensusIter (G : Digraph V) (μ : ℕ) (x₀ : V → α) : V → α :=
  (minConsensusStep G)^[μ] x₀

lemma minConsensusIter_def (G : Digraph V) (μ : ℕ) (x₀ : V → α) :
    minConsensusIter G μ x₀ = (minConsensusStep G)^[μ] x₀ := by rfl

@[simp, grind =] theorem minConsensusIter_zero (G : Digraph V) (x₀ : V → α) :
    minConsensusIter G 0 x₀ = x₀ := by rfl

@[simp] theorem minConsensusIter_succ (G : Digraph V) (μ : ℕ) (x₀ : V → α) :
    minConsensusIter G (μ + 1) x₀ = minConsensusStep G (minConsensusIter G μ x₀) :=
by
  exact Function.iterate_succ_apply' (minConsensusStep G) μ x₀

/-- Componentwise `μ`-step synchronous `max`-consensus on `d`-dimensional node vectors
`x₀ : V → Fin d → α`. -/
noncomputable def vecMaxConsensusIter {d : ℕ} (G : Digraph V) (μ : ℕ)
    (x₀ : V → Fin d → α) (j : V) (a : Fin d) : α :=
  maxConsensusIter G μ (fun i ↦ x₀ i a) j

lemma vecMaxConsensusIter_def {d : ℕ} (G : Digraph V) (μ : ℕ)
    (x₀ : V → Fin d → α) :
    vecMaxConsensusIter G μ x₀ = fun j a ↦ maxConsensusIter G μ (fun i ↦ x₀ i a) j := by rfl

@[simp, grind =] theorem vecMaxConsensusIter_apply {d : ℕ} (G : Digraph V) (μ : ℕ)
    (x₀ : V → Fin d → α) (j : V) (a : Fin d) :
    vecMaxConsensusIter G μ x₀ j a = maxConsensusIter G μ (fun i ↦ x₀ i a) j := by rfl

/-- Componentwise `μ`-step synchronous `min`-consensus on `d`-dimensional node vectors
`x₀ : V → Fin d → α`. -/
noncomputable def vecMinConsensusIter {d : ℕ} (G : Digraph V) (μ : ℕ)
    (x₀ : V → Fin d → α) (j : V) (a : Fin d) : α :=
  minConsensusIter G μ (fun i ↦ x₀ i a) j

lemma vecMinConsensusIter_def {d : ℕ} (G : Digraph V) (μ : ℕ)
    (x₀ : V → Fin d → α) :
    vecMinConsensusIter G μ x₀ = fun j a ↦ minConsensusIter G μ (fun i ↦ x₀ i a) j := by rfl

@[simp, grind =] theorem vecMinConsensusIter_apply {d : ℕ} (G : Digraph V) (μ : ℕ)
    (x₀ : V → Fin d → α) (j : V) (a : Fin d) :
    vecMinConsensusIter G μ x₀ j a = minConsensusIter G μ (fun i ↦ x₀ i a) j := by rfl

end ConsensusDefs

/-! ### Section IV: Quantized $k$-Means Clustering and Problem P1 -/

section KMeansDefs
variable {V : Type*}

/-- Embedding of an integer-quantized observation vector `v : Fin d → ℤ` into
`EuclideanSpace ℝ (Fin d)`. -/
def quantizedToEuclidean {d : ℕ} (v : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun a ↦ (v a : ℝ))

lemma quantizedToEuclidean_def {d : ℕ} (v : Fin d → ℤ) :
    quantizedToEuclidean v = WithLp.toLp 2 (fun a ↦ (v a : ℝ)) := by rfl

@[simp, grind =] theorem quantizedToEuclidean_apply {d : ℕ} (v : Fin d → ℤ) (a : Fin d) :
    quantizedToEuclidean v a = (v a : ℝ) := by rfl

/-- Binary cluster-association constraints for Problem **P1**: each node `j : V` belongs to
precisely one cluster (`∑ i : Fin k, r i j = 1` and `r i j ∈ {0, 1}`). -/
def IsAssociationMatrix {k : ℕ} (r : Fin k → V → ℤ) : Prop :=
  (∀ j : V, ∑ i : Fin k, r i j = 1) ∧ (∀ i : Fin k, ∀ j : V, r i j = 0 ∨ r i j = 1)

lemma isAssociationMatrix_def {k : ℕ} (r : Fin k → V → ℤ) :
    IsAssociationMatrix r =
      ((∀ j : V, ∑ i : Fin k, r i j = 1) ∧ (∀ i : Fin k, ∀ j : V, r i j = 0 ∨ r i j = 1)) := by rfl

@[simp, grind =] theorem isAssociationMatrix_iff {k : ℕ} (r : Fin k → V → ℤ) :
    IsAssociationMatrix r ↔
      (∀ j : V, ∑ i : Fin k, r i j = 1) ∧ (∀ i : Fin k, ∀ j : V, r i j = 0 ∨ r i j = 1) := by rfl

/-- The binary association matrix `r_{ij} ∈ {0, 1}` induced by a cluster assignment map
`assign : V → Fin k`. -/
def associationMatrixOfAssign {k : ℕ} (assign : V → Fin k) (i : Fin k) (j : V) : ℤ :=
  if assign j = i then 1 else 0

lemma associationMatrixOfAssign_def {k : ℕ} (assign : V → Fin k) (i : Fin k) (j : V) :
    associationMatrixOfAssign assign i j = if assign j = i then 1 else 0 := by rfl

@[simp, grind =] theorem associationMatrixOfAssign_apply {k : ℕ}
    (assign : V → Fin k) (i : Fin k) (j : V) :
    associationMatrixOfAssign assign i j = if assign j = i then 1 else 0 := by rfl

/-- The $k$-means clustering objective `∑_{i=1}^k ∑_{j=1}^n r_{ij} ‖x_j - c_i‖²` of Problem **P1**.
-/
noncomputable def kmeansObjective [Fintype V] {k d : ℕ}
    (r : Fin k → V → ℤ) (x : V → EuclideanSpace ℝ (Fin d))
    (c : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin k, ∑ j : V, (r i j : ℝ) * ‖x j - c i‖ ^ 2

lemma kmeansObjective_def [Fintype V] {k d : ℕ}
    (r : Fin k → V → ℤ) (x : V → EuclideanSpace ℝ (Fin d))
    (c : Fin k → EuclideanSpace ℝ (Fin d)) :
    kmeansObjective r x c = ∑ i : Fin k, ∑ j : V, (r i j : ℝ) * ‖x j - c i‖ ^ 2 := by rfl

/-- The partition distance objective `F(T) = ∑_{i=1}^k ∑_{v_j ∈ C_i(T)} ‖x_j - c_i(T)‖²` expressed
via `ProbabilityTheory.partitionWCSS` and `ProbabilityTheory.voronoiCluster`. -/
noncomputable def distanceObjective [Fintype V] {k d : ℕ}
    (assign : V → Fin k) (x : V → EuclideanSpace ℝ (Fin d))
    (c : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.partitionWCSS Finset.univ
    (ProbabilityTheory.voronoiCluster Finset.univ assign) x c

lemma distanceObjective_def [Fintype V] {k d : ℕ}
    (assign : V → Fin k) (x : V → EuclideanSpace ℝ (Fin d))
    (c : Fin k → EuclideanSpace ℝ (Fin d)) :
    distanceObjective assign x c =
      ProbabilityTheory.partitionWCSS Finset.univ
        (ProbabilityTheory.voronoiCluster Finset.univ assign) x c := by rfl

/-- Predicate asserting that `assign : V → Fin k` assigns every node `j : V` to a cluster whose
centroid minimizes the squared Euclidean distance `‖x j - c i‖ ^ 2`. -/
def IsNearestAssignment {k d : ℕ} (assign : V → Fin k)
    (x : V → EuclideanSpace ℝ (Fin d)) (c : Fin k → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : V, ∀ i : Fin k, ‖x j - c (assign j)‖ ^ 2 ≤ ‖x j - c i‖ ^ 2

lemma isNearestAssignment_def {k d : ℕ} (assign : V → Fin k)
    (x : V → EuclideanSpace ℝ (Fin d)) (c : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsNearestAssignment assign x c =
      (∀ j : V, ∀ i : Fin k, ‖x j - c (assign j)‖ ^ 2 ≤ ‖x j - c i‖ ^ 2) := by rfl

@[simp, grind =] theorem isNearestAssignment_iff {k d : ℕ} (assign : V → Fin k)
    (x : V → EuclideanSpace ℝ (Fin d)) (c : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsNearestAssignment assign x c ↔
      ∀ j : V, ∀ i : Fin k, ‖x j - c (assign j)‖ ^ 2 ≤ ‖x j - c i‖ ^ 2 := by rfl

/-- Canonical nearest-centroid cluster assignment sending each node `j : V` to a cluster index
`i : Fin k` minimizing `‖x j - c i‖ ^ 2`. -/
noncomputable def nearestClusterIndex {k d : ℕ} [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c : Fin k → EuclideanSpace ℝ (Fin d)) (j : V) :
    Fin k :=
  Classical.choose
    (Finset.exists_min_image Finset.univ (fun i : Fin k ↦ ‖x j - c i‖ ^ 2) Finset.univ_nonempty)

lemma nearestClusterIndex_def {k d : ℕ} [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c : Fin k → EuclideanSpace ℝ (Fin d)) (j : V) :
    nearestClusterIndex x c j =
      Classical.choose
        (Finset.exists_min_image Finset.univ (fun i : Fin k ↦ ‖x j - c i‖ ^ 2)
          Finset.univ_nonempty) := by rfl

/-- The finite set of nodes `{j : V | assign j = i}` assigned to cluster `i : Fin k`. -/
def clusterMemberFinset [Fintype V] {k : ℕ} (assign : V → Fin k) (i : Fin k) : Finset V :=
  ProbabilityTheory.voronoiCluster Finset.univ assign i

lemma clusterMemberFinset_def [Fintype V] {k : ℕ} (assign : V → Fin k) (i : Fin k) :
    clusterMemberFinset assign i = ProbabilityTheory.voronoiCluster Finset.univ assign i := by rfl

@[simp, grind =] theorem mem_clusterMemberFinset_iff [Fintype V] {k : ℕ}
    {assign : V → Fin k} {i : Fin k} {j : V} :
    j ∈ clusterMemberFinset assign i ↔ assign j = i := by
  simp [clusterMemberFinset_def, ProbabilityTheory.voronoiCluster_apply]

/-- Refinement-phase centroid update: on each nonempty cluster `clusterMemberFinset assign i`,
updates the centroid to the empirical average `(clusterMemberFinset assign i).centroid ℝ x`, and
retains `cOld i` if cluster `i` is empty. -/
noncomputable def refinementCentroid [Fintype V] {k d : ℕ}
    (assign : V → Fin k) (x : V → EuclideanSpace ℝ (Fin d))
    (cOld : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin k) : EuclideanSpace ℝ (Fin d) :=
  if (clusterMemberFinset assign i).Nonempty then
    (clusterMemberFinset assign i).centroid ℝ x
  else
    cOld i

lemma refinementCentroid_def [Fintype V] {k d : ℕ}
    (assign : V → Fin k) (x : V → EuclideanSpace ℝ (Fin d))
    (cOld : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin k) :
    refinementCentroid assign x cOld i =
      if (clusterMemberFinset assign i).Nonempty then
        (clusterMemberFinset assign i).centroid ℝ x
      else
        cOld i := by rfl

@[simp] theorem refinementCentroid_of_nonempty [Fintype V] {k d : ℕ}
    {assign : V → Fin k} (x : V → EuclideanSpace ℝ (Fin d))
    (cOld : Fin k → EuclideanSpace ℝ (Fin d)) {i : Fin k}
    (h : (clusterMemberFinset assign i).Nonempty) :
    refinementCentroid assign x cOld i = (clusterMemberFinset assign i).centroid ℝ x := by
  simp [refinementCentroid_def, h]

@[simp] theorem refinementCentroid_of_not_nonempty [Fintype V] {k d : ℕ}
    {assign : V → Fin k} (x : V → EuclideanSpace ℝ (Fin d))
    (cOld : Fin k → EuclideanSpace ℝ (Fin d)) {i : Fin k}
    (h : ¬ (clusterMemberFinset assign i).Nonempty) :
    refinementCentroid assign x cOld i = cOld i := by
  simp [refinementCentroid_def, h]

/-- A pair `(r, c)` of an association matrix `r : Fin k → V → ℤ` and centroid tuple
`c : Fin k → EuclideanSpace ℝ (Fin d)` is a locally (block-coordinate) optimal solution to the
$k$-means optimization problem **P1** for observations `x` if `IsAssociationMatrix r` holds, `r`
minimizes `kmeansObjective r' x c` over valid association matrices `r'`, and `c` minimizes
`kmeansObjective r x c'` over centroid tuples `c'`. -/
def IsLocallyOptimalKMeansSolution [Fintype V] {k d : ℕ}
    (r : Fin k → V → ℤ) (x : V → EuclideanSpace ℝ (Fin d))
    (c : Fin k → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsAssociationMatrix r ∧
    (∀ r' : Fin k → V → ℤ, IsAssociationMatrix r' →
      kmeansObjective r x c ≤ kmeansObjective r' x c) ∧
    (∀ c' : Fin k → EuclideanSpace ℝ (Fin d),
      kmeansObjective r x c ≤ kmeansObjective r x c')

lemma isLocallyOptimalKMeansSolution_def [Fintype V] {k d : ℕ}
    (r : Fin k → V → ℤ) (x : V → EuclideanSpace ℝ (Fin d))
    (c : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsLocallyOptimalKMeansSolution r x c =
      (IsAssociationMatrix r ∧
        (∀ r' : Fin k → V → ℤ, IsAssociationMatrix r' →
          kmeansObjective r x c ≤ kmeansObjective r' x c) ∧
        (∀ c' : Fin k → EuclideanSpace ℝ (Fin d),
          kmeansObjective r x c ≤ kmeansObjective r x c')) := by rfl

@[simp, grind =] theorem isLocallyOptimalKMeansSolution_iff [Fintype V] {k d : ℕ}
    (r : Fin k → V → ℤ) (x : V → EuclideanSpace ℝ (Fin d))
    (c : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsLocallyOptimalKMeansSolution r x c ↔
      IsAssociationMatrix r ∧
        (∀ r' : Fin k → V → ℤ, IsAssociationMatrix r' →
          kmeansObjective r x c ≤ kmeansObjective r' x c) ∧
        (∀ c' : Fin k → EuclideanSpace ℝ (Fin d),
          kmeansObjective r x c ≤ kmeansObjective r x c') := by rfl

end KMeansDefs

/-! ### Section V-A: Multidimensional Deterministic Exact Quantized Average Consensus -/

section QuantizedConsensusDefs
variable {V : Type*} {d : ℕ}

/-- Exact real average `q ∈ ℝ^d` of initial quantized vector states `y₀ : V → Fin d → ℤ`, defined
coordinatewise by `(∑ l : V, (y₀ l a : ℝ)) / (Fintype.card V : ℝ)`. -/
noncomputable def exactAverage [Fintype V] (y₀ : V → Fin d → ℤ) (a : Fin d) : ℝ :=
  (∑ l : V, (y₀ l a : ℝ)) / (Fintype.card V : ℝ)

lemma exactAverage_def [Fintype V] (y₀ : V → Fin d → ℤ) :
    exactAverage y₀ = fun a ↦ (∑ l : V, (y₀ l a : ℝ)) / (Fintype.card V : ℝ) := by rfl

@[simp, grind =] theorem exactAverage_apply [Fintype V] (y₀ : V → Fin d → ℤ) (a : Fin d) :
    exactAverage y₀ a = (∑ l : V, (y₀ l a : ℝ)) / (Fintype.card V : ℝ) := by rfl

/-- Weighted exact real average of initial quantized vector states `y₀ : V → Fin d → ℤ` with
integer mass weights `z₀ : V → ℤ`. -/
noncomputable def exactWeightedAverage [Fintype V] (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ)
    (a : Fin d) : ℝ := (∑ l : V, (y₀ l a : ℝ)) / (∑ l : V, (z₀ l : ℝ))

lemma exactWeightedAverage_def [Fintype V] (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) :
    exactWeightedAverage y₀ z₀ = fun a ↦ (∑ l : V, (y₀ l a : ℝ)) / (∑ l : V, (z₀ l : ℝ)) := by rfl

@[simp, grind =] theorem exactWeightedAverage_apply [Fintype V] (y₀ : V → Fin d → ℤ)
    (z₀ : V → ℤ) (a : Fin d) :
    exactWeightedAverage y₀ z₀ a = (∑ l : V, (y₀ l a : ℝ)) / (∑ l : V, (z₀ l : ℝ)) := by rfl

/-- A state-fraction trajectory `qTrajectory : ℕ → V → Fin d → ℝ` achieves exact quantized average
consensus for initial states `y₀ : V → Fin d → ℤ` if there exists `μ₀ : ℕ` after which every node
`j : V` holds `qTrajectory μ j = exactAverage y₀`. -/
def AchievesExactQuantizedAverageConsensus [Fintype V] (qTrajectory : ℕ → V → Fin d → ℝ)
    (y₀ : V → Fin d → ℤ) : Prop :=
  ∃ μ₀ : ℕ, ∀ μ ≥ μ₀, ∀ j : V, qTrajectory μ j = exactAverage y₀

lemma achievesExactQuantizedAverageConsensus_def [Fintype V] (qTrajectory : ℕ → V → Fin d → ℝ)
    (y₀ : V → Fin d → ℤ) : AchievesExactQuantizedAverageConsensus qTrajectory y₀ =
      (∃ μ₀ : ℕ, ∀ μ ≥ μ₀, ∀ j : V, qTrajectory μ j = exactAverage y₀) := by rfl

@[simp, grind =] theorem achievesExactQuantizedAverageConsensus_iff [Fintype V]
    (qTrajectory : ℕ → V → Fin d → ℝ) (y₀ : V → Fin d → ℤ) :
    AchievesExactQuantizedAverageConsensus qTrajectory y₀ ↔
      ∃ μ₀ : ℕ, ∀ μ ≥ μ₀, ∀ j : V, qTrajectory μ j = exactAverage y₀ := by rfl

/-- A weighted state trajectory `(zTrajectory, qTrajectory)` achieves exact weighted quantized
consensus for initial states `y₀ : V → Fin d → ℤ` and weights `z₀ : V → ℤ` if total initial weight
`∑ l : V, z₀ l` is strictly positive and there exists `μ₀ : ℕ` after which every node `j : V`
holds `0 < zTrajectory μ j` and `qTrajectory μ j = exactWeightedAverage y₀ z₀`. -/
def AchievesExactWeightedQuantizedConsensus [Fintype V] (zTrajectory : ℕ → V → ℤ)
    (qTrajectory : ℕ → V → Fin d → ℝ) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) : Prop :=
  0 < ∑ l : V, z₀ l ∧ ∃ μ₀ : ℕ, ∀ μ ≥ μ₀, ∀ j : V,
    0 < zTrajectory μ j ∧ qTrajectory μ j = exactWeightedAverage y₀ z₀

lemma achievesExactWeightedQuantizedConsensus_def [Fintype V] (zTrajectory : ℕ → V → ℤ)
    (qTrajectory : ℕ → V → Fin d → ℝ) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) :
    AchievesExactWeightedQuantizedConsensus zTrajectory qTrajectory y₀ z₀ =
      (0 < ∑ l : V, z₀ l ∧ ∃ μ₀ : ℕ, ∀ μ ≥ μ₀, ∀ j : V,
        0 < zTrajectory μ j ∧ qTrajectory μ j = exactWeightedAverage y₀ z₀) := by rfl

@[simp, grind =] theorem achievesExactWeightedQuantizedConsensus_iff [Fintype V]
    (zTrajectory : ℕ → V → ℤ) (qTrajectory : ℕ → V → Fin d → ℝ)
    (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) :
    AchievesExactWeightedQuantizedConsensus zTrajectory qTrajectory y₀ z₀ ↔
      0 < ∑ l : V, z₀ l ∧ ∃ μ₀ : ℕ, ∀ μ ≥ μ₀, ∀ j : V,
        0 < zTrajectory μ j ∧ qTrajectory μ j = exactWeightedAverage y₀ z₀ := by rfl

/-- Lexicographic comparison `u ≤_{\mathrm{lex}} v` on integer vectors `u v : Fin d → ℤ`. -/
def vecLexLe (u v : Fin d → ℤ) : Prop := toLex u ≤ toLex v

lemma vecLexLe_def (u v : Fin d → ℤ) : vecLexLe u v = (toLex u ≤ toLex v) := by rfl

@[simp, grind =] theorem vecLexLe_iff (u v : Fin d → ℤ) : vecLexLe u v ↔ toLex u ≤ toLex v := by rfl

/-- Explicit coordinate characterization of `toLex u ≤ toLex v` on `Fin d → ℤ`. -/
theorem toLex_le_toLex_iff (u v : Fin d → ℤ) : toLex u ≤ toLex v ↔
      (∃ i : Fin d, (∀ j : Fin d, j < i → u j = v j) ∧ u i < v i) ∨ u = v := le_iff_lt_or_eq

/-- Computable decidability of `vecLexLe`. -/
instance instDecidableVecLexLe (u v : Fin d → ℤ) : Decidable (vecLexLe u v) :=
  let _ : Decidable (toLex u ≤ toLex v) :=
    decidable_of_iff ((∃ i : Fin d, (∀ j : Fin d, j < i → u j = v j) ∧ u i < v i) ∨ u = v)
      (toLex_le_toLex_iff u v).symm
  decidable_of_iff (toLex u ≤ toLex v) (vecLexLe_iff u v).symm

/-- Event-trigger pass condition C1–C5 of Algorithm 1 comparing a newly accumulated mass pair
`(zNew, yNew)` against a node's currently stored state `(zStored, yStored)`: passes if either
`zStored < zNew` (C1) or `zNew = zStored` and `toLex yStored ≤ toLex yNew` (C3–C4). -/
def eventTriggerPass (zNew : ℤ) (yNew : Fin d → ℤ) (zStored : ℤ) (yStored : Fin d → ℤ) : Prop :=
  zStored < zNew ∨ (zNew = zStored ∧ toLex yStored ≤ toLex yNew)

lemma eventTriggerPass_def (zNew : ℤ) (yNew : Fin d → ℤ) (zStored : ℤ) (yStored : Fin d → ℤ) :
    eventTriggerPass zNew yNew zStored yStored =
      (zStored < zNew ∨ (zNew = zStored ∧ toLex yStored ≤ toLex yNew)) := by rfl

@[simp, grind =] theorem eventTriggerPass_iff (zNew : ℤ) (yNew : Fin d → ℤ) (zStored : ℤ)
    (yStored : Fin d → ℤ) : eventTriggerPass zNew yNew zStored yStored ↔
      zStored < zNew ∨ (zNew = zStored ∧ toLex yStored ≤ toLex yNew) := by rfl

/-- Computable decidability of `eventTriggerPass`. -/
instance instDecidableEventTriggerPass (zNew : ℤ) (yNew : Fin d → ℤ) (zStored : ℤ)
    (yStored : Fin d → ℤ) : Decidable (eventTriggerPass zNew yNew zStored yStored) :=
  let _ : Decidable (toLex yStored ≤ toLex yNew) :=
    decidable_of_iff
      ((∃ i : Fin d, (∀ j : Fin d, j < i → yStored j = yNew j) ∧ yStored i < yNew i) ∨
        yStored = yNew)
      (toLex_le_toLex_iff yStored yNew).symm
  decidable_of_iff (zStored < zNew ∨ (zNew = zStored ∧ toLex yStored ≤ toLex yNew))
    (eventTriggerPass_iff zNew yNew zStored yStored).symm

/-- Synchronous network state of Algorithm 1 on vertex set `V` and vector dimension `d`. -/
@[ext]
structure QuantizedConsensusState (V : Type*) (d : ℕ) where
  /-- Stored mass vector buffer `y_j[μ]` at each node `j : V`. -/
  yBuf : V → Fin d → ℤ
  /-- Stored mass count buffer `z_j[μ]` at each node `j : V`. -/
  zBuf : V → ℤ
  /-- Stored state numerator vector `y_j^s[μ]` at each node `j : V`. -/
  yState : V → Fin d → ℤ
  /-- Stored state denominator `z_j^s[μ]` at each node `j : V`. -/
  zState : V → ℤ
  /-- Round-robin outgoing transmission counter `tr^{(j)}[μ]` at each node `j : V`. -/
  tr : V → ℕ
  /-- Mass vector message `yMsg j i` currently in transit from node `i` to node `j`. -/
  yMsg : V → V → Fin d → ℤ
  /-- Mass count message `zMsg j i` currently in transit from node `i` to node `j`. -/
  zMsg : V → V → ℤ

/-- Real state fraction `q_j^s[μ] = y_j^s[μ] / z_j^s[μ] ∈ ℝ^d` of node `j : V` in state `st`. -/
noncomputable def QuantizedConsensusState.qState (st : QuantizedConsensusState V d) (j : V)
    (a : Fin d) : ℝ := (st.yState j a : ℝ) / (st.zState j : ℝ)

lemma QuantizedConsensusState.qState_def (st : QuantizedConsensusState V d) (j : V) :
    st.qState j = fun a ↦ (st.yState j a : ℝ) / (st.zState j : ℝ) := by rfl

@[simp, grind =] theorem QuantizedConsensusState.qState_apply (st : QuantizedConsensusState V d)
    (j : V) (a : Fin d) : st.qState j a = (st.yState j a : ℝ) / (st.zState j : ℝ) := by rfl

/-- Weighted initialization of Algorithm 1: every node `i` with `0 < z₀ i` sets
`(zState i, yState i) = (z₀ i, y₀ i)`, transmits `(z₀ i, y₀ i)` to `rr i 0`, clears its buffer to
`0`, and sets `tr i = 1`; nodes with `z₀ i ≤ 0` hold zero mass and transmit nothing. -/
def alg1WeightedInit [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) :
    QuantizedConsensusState V d where
  yBuf := fun _ _ ↦ 0
  zBuf := fun _ ↦ 0
  yState := fun j ↦ if 0 < z₀ j then y₀ j else 0
  zState := fun j ↦ if 0 < z₀ j then z₀ j else 0
  tr := fun j ↦ if 0 < z₀ j then 1 else 0
  yMsg := fun j i ↦ if 0 < z₀ i ∧ rr i 0 = j then y₀ i else 0
  zMsg := fun j i ↦ if 0 < z₀ i ∧ rr i 0 = j then z₀ i else 0

lemma alg1WeightedInit_def [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) :
    alg1WeightedInit rr y₀ z₀ =
      { yBuf := fun _ _ ↦ 0, zBuf := fun _ ↦ 0,
        yState := fun j ↦ if 0 < z₀ j then y₀ j else 0,
        zState := fun j ↦ if 0 < z₀ j then z₀ j else 0,
        tr := fun j ↦ if 0 < z₀ j then 1 else 0,
        yMsg := fun j i ↦ if 0 < z₀ i ∧ rr i 0 = j then y₀ i else 0,
        zMsg := fun j i ↦ if 0 < z₀ i ∧ rr i 0 = j then z₀ i else 0 } := by rfl

@[simp] theorem alg1WeightedInit_yBuf [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ)
    (z₀ : V → ℤ) (j : V) : (alg1WeightedInit rr y₀ z₀).yBuf j = 0 := by rfl

@[simp] theorem alg1WeightedInit_zBuf [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ)
    (z₀ : V → ℤ) (j : V) : (alg1WeightedInit rr y₀ z₀).zBuf j = 0 := by rfl

@[simp] theorem alg1WeightedInit_yState [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ)
    (z₀ : V → ℤ) (j : V) :
    (alg1WeightedInit rr y₀ z₀).yState j = if 0 < z₀ j then y₀ j else 0 := by rfl

@[simp] theorem alg1WeightedInit_zState [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ)
    (z₀ : V → ℤ) (j : V) :
    (alg1WeightedInit rr y₀ z₀).zState j = if 0 < z₀ j then z₀ j else 0 := by rfl

@[simp] theorem alg1WeightedInit_tr [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ)
    (z₀ : V → ℤ) (j : V) :
    (alg1WeightedInit rr y₀ z₀).tr j = if 0 < z₀ j then 1 else 0 := by rfl

@[simp] theorem alg1WeightedInit_yMsg [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ)
    (z₀ : V → ℤ) (j i : V) :
    (alg1WeightedInit rr y₀ z₀).yMsg j i = if 0 < z₀ i ∧ rr i 0 = j then y₀ i else 0 := by rfl

@[simp] theorem alg1WeightedInit_zMsg [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ)
    (z₀ : V → ℤ) (j i : V) :
    (alg1WeightedInit rr y₀ z₀).zMsg j i = if 0 < z₀ i ∧ rr i 0 = j then z₀ i else 0 := by rfl

/-- Standard unit-weight initialization of Algorithm 1 (`z₀ j = 1` for every node `j : V`). -/
def alg1Init [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) :
    QuantizedConsensusState V d := alg1WeightedInit rr y₀ (fun _ ↦ 1)

lemma alg1Init_def [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) :
    alg1Init rr y₀ = alg1WeightedInit rr y₀ (fun _ ↦ 1) := by rfl

@[simp] theorem alg1Init_yBuf [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) (j : V) :
    (alg1Init rr y₀).yBuf j = 0 := by rfl

@[simp] theorem alg1Init_zBuf [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) (j : V) :
    (alg1Init rr y₀).zBuf j = 0 := by rfl

@[simp] theorem alg1Init_yState [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) (j : V) :
    (alg1Init rr y₀).yState j = y₀ j := by simp [alg1Init]

@[simp] theorem alg1Init_zState [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) (j : V) :
    (alg1Init rr y₀).zState j = 1 := by simp [alg1Init]

@[simp] theorem alg1Init_tr [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) (j : V) :
    (alg1Init rr y₀).tr j = 1 := by simp [alg1Init]

@[simp] theorem alg1Init_yMsg [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) (j i : V) :
    (alg1Init rr y₀).yMsg j i = if rr i 0 = j then y₀ i else 0 := by simp [alg1Init]

@[simp] theorem alg1Init_zMsg [DecidableEq V] (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) (j i : V) :
    (alg1Init rr y₀).zMsg j i = if rr i 0 = j then 1 else 0 := by simp [alg1Init]

/-- Post-reception accumulated mass vector `y_j[μ + 1] = y_j[μ] + ∑_{v_i ∈ N_j^-} w_{ji}[μ] y_i[μ]`
at node `j : V` in Algorithm 1. -/
noncomputable def alg1PostReceiveY [Fintype V] (G : Digraph V) (st : QuantizedConsensusState V d)
    (j : V) : Fin d → ℤ := by
  classical exact st.yBuf j + ∑ i ∈ (G.inNeighborSet j).toFinset, st.yMsg j i

lemma alg1PostReceiveY_def [Fintype V] (G : Digraph V) (st : QuantizedConsensusState V d) (j : V)
    [Fintype (G.inNeighborSet j)] :
    alg1PostReceiveY G st j = st.yBuf j + ∑ i ∈ (G.inNeighborSet j).toFinset, st.yMsg j i := by
  classical
  unfold alg1PostReceiveY; congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i; simp

theorem alg1PostReceiveY_apply [Fintype V] (G : Digraph V) (st : QuantizedConsensusState V d)
    (j : V) [Fintype (G.inNeighborSet j)] (a : Fin d) : alg1PostReceiveY G st j a =
      st.yBuf j a + ∑ i ∈ (G.inNeighborSet j).toFinset, st.yMsg j i a := by
  rw [alg1PostReceiveY_def, Pi.add_apply, Finset.sum_apply]

/-- Post-reception accumulated mass count `z_j[μ + 1] = z_j[μ] + ∑_{v_i ∈ N_j^-} w_{ji}[μ] z_i[μ]`
at node `j : V` in Algorithm 1. -/
noncomputable def alg1PostReceiveZ [Fintype V] (G : Digraph V) (st : QuantizedConsensusState V d)
    (j : V) : ℤ := by
  classical exact st.zBuf j + ∑ i ∈ (G.inNeighborSet j).toFinset, st.zMsg j i

lemma alg1PostReceiveZ_def [Fintype V] (G : Digraph V) (st : QuantizedConsensusState V d) (j : V)
    [Fintype (G.inNeighborSet j)] :
    alg1PostReceiveZ G st j = st.zBuf j + ∑ i ∈ (G.inNeighborSet j).toFinset, st.zMsg j i := by
  classical
  unfold alg1PostReceiveZ; congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i; simp

/-- Event-trigger firing predicate for node `j : V` in state `st`: post-reception mass count is
strictly positive and passes `eventTriggerPass` against `(st.zState j, st.yState j)`. -/
noncomputable def alg1Fires [Fintype V] (G : Digraph V) (st : QuantizedConsensusState V d)
    (j : V) : Prop :=
  0 < alg1PostReceiveZ G st j ∧
    eventTriggerPass (alg1PostReceiveZ G st j) (alg1PostReceiveY G st j)
      (st.zState j) (st.yState j)

lemma alg1Fires_def [Fintype V] (G : Digraph V) (st : QuantizedConsensusState V d) (j : V) :
    alg1Fires G st j =
      (0 < alg1PostReceiveZ G st j ∧
        eventTriggerPass (alg1PostReceiveZ G st j) (alg1PostReceiveY G st j)
          (st.zState j) (st.yState j)) := by rfl

@[simp, grind =] theorem alg1Fires_iff [Fintype V] (G : Digraph V)
    (st : QuantizedConsensusState V d) (j : V) :
    alg1Fires G st j ↔
      0 < alg1PostReceiveZ G st j ∧
        eventTriggerPass (alg1PostReceiveZ G st j) (alg1PostReceiveY G st j)
          (st.zState j) (st.yState j) := by rfl

/-- One synchronous iteration step of Algorithm 1: each node `j : V` accumulates incoming messages
into `(alg1PostReceiveZ G st j, alg1PostReceiveY G st j)`; if `alg1Fires G st j` holds, node `j`
updates `(zState j, yState j)`, transmits to `rr j (st.tr j)`, clears its buffer, and increments
`tr j`; otherwise it retains its state variables and keeps the accumulated mass in its buffer. -/
noncomputable def alg1Step [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (st : QuantizedConsensusState V d) : QuantizedConsensusState V d := by
  classical exact
    { yBuf := fun j ↦ if alg1Fires G st j then 0 else alg1PostReceiveY G st j
      zBuf := fun j ↦ if alg1Fires G st j then 0 else alg1PostReceiveZ G st j
      yState := fun j ↦ if alg1Fires G st j then alg1PostReceiveY G st j else st.yState j
      zState := fun j ↦ if alg1Fires G st j then alg1PostReceiveZ G st j else st.zState j
      tr := fun j ↦ if alg1Fires G st j then st.tr j + 1 else st.tr j
      yMsg := fun j i ↦ if alg1Fires G st i ∧ rr i (st.tr i) = j then alg1PostReceiveY G st i else 0
      zMsg := fun j i ↦
        if alg1Fires G st i ∧ rr i (st.tr i) = j then alg1PostReceiveZ G st i else 0 }

lemma alg1Step_def [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (st : QuantizedConsensusState V d) : alg1Step G rr st = by
  classical exact
    { yBuf := fun j ↦ if alg1Fires G st j then 0 else alg1PostReceiveY G st j
      zBuf := fun j ↦ if alg1Fires G st j then 0 else alg1PostReceiveZ G st j
      yState := fun j ↦ if alg1Fires G st j then alg1PostReceiveY G st j else st.yState j
      zState := fun j ↦ if alg1Fires G st j then alg1PostReceiveZ G st j else st.zState j
      tr := fun j ↦ if alg1Fires G st j then st.tr j + 1 else st.tr j
      yMsg := fun j i ↦ if alg1Fires G st i ∧ rr i (st.tr i) = j then alg1PostReceiveY G st i else 0
      zMsg := fun j i ↦
        if alg1Fires G st i ∧ rr i (st.tr i) = j then alg1PostReceiveZ G st i else 0 } := by rfl

@[simp] theorem alg1Step_yBuf [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (st : QuantizedConsensusState V d) (j : V) :
    (alg1Step G rr st).yBuf j =
      by classical exact if alg1Fires G st j then 0 else alg1PostReceiveY G st j := by
  classical rfl

@[simp] theorem alg1Step_zBuf [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (st : QuantizedConsensusState V d) (j : V) :
    (alg1Step G rr st).zBuf j =
      by classical exact if alg1Fires G st j then 0 else alg1PostReceiveZ G st j := by
  classical rfl

@[simp] theorem alg1Step_yState [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (st : QuantizedConsensusState V d) (j : V) :
    (alg1Step G rr st).yState j =
      by classical exact if alg1Fires G st j then alg1PostReceiveY G st j else st.yState j := by
  classical rfl

@[simp] theorem alg1Step_zState [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (st : QuantizedConsensusState V d) (j : V) :
    (alg1Step G rr st).zState j =
      by classical exact if alg1Fires G st j then alg1PostReceiveZ G st j else st.zState j := by
  classical rfl

@[simp] theorem alg1Step_tr [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (st : QuantizedConsensusState V d) (j : V) :
    (alg1Step G rr st).tr j =
      by classical exact if alg1Fires G st j then st.tr j + 1 else st.tr j := by
  classical rfl

@[simp] theorem alg1Step_yMsg [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (st : QuantizedConsensusState V d) (j i : V) :
    (alg1Step G rr st).yMsg j i = by
      classical exact
        if alg1Fires G st i ∧ rr i (st.tr i) = j then alg1PostReceiveY G st i else 0 := by
  classical rfl

@[simp] theorem alg1Step_zMsg [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (st : QuantizedConsensusState V d) (j i : V) :
    (alg1Step G rr st).zMsg j i = by
      classical exact
        if alg1Fires G st i ∧ rr i (st.tr i) = j then alg1PostReceiveZ G st i else 0 := by
  classical rfl

/-- Packet destination map of one Algorithm 1 step from state `st`: a firing node `j` forwards its
accumulated mass to `rr j (st.tr j)`, while a non-firing node retains it at `j`. -/
noncomputable def alg1Dest [Fintype V] (G : Digraph V) (rr : V → ℕ → V)
    (st : QuantizedConsensusState V d) (j : V) : V := by
  classical exact if alg1Fires G st j then rr j (st.tr j) else j

lemma alg1Dest_def [Fintype V] (G : Digraph V) (rr : V → ℕ → V)
    (st : QuantizedConsensusState V d) (j : V) :
    alg1Dest G rr st j = by classical exact if alg1Fires G st j then rr j (st.tr j) else j := by rfl

theorem alg1Dest_of_fires [Fintype V] (G : Digraph V) (rr : V → ℕ → V)
    {st : QuantizedConsensusState V d} {j : V} (hf : alg1Fires G st j) :
    alg1Dest G rr st j = rr j (st.tr j) := by
  rw [alg1Dest_def]; split_ifs; rfl

theorem alg1Dest_of_not_fires [Fintype V] (G : Digraph V) (rr : V → ℕ → V)
    {st : QuantizedConsensusState V d} {j : V} (hf : ¬ alg1Fires G st j) :
    alg1Dest G rr st j = j := by
  rw [alg1Dest_def]; split_ifs; rfl

/-- Network state of weighted Algorithm 1 after `μ : ℕ` iteration steps from initial vector states
`y₀` and initial mass weights `z₀`. -/
noncomputable def alg1WeightedRun [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) (μ : ℕ) : QuantizedConsensusState V d :=
  (alg1Step G rr)^[μ] (alg1WeightedInit rr y₀ z₀)

lemma alg1WeightedRun_def [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) (μ : ℕ) :
    alg1WeightedRun G rr y₀ z₀ μ = (alg1Step G rr)^[μ] (alg1WeightedInit rr y₀ z₀) := by rfl

@[simp] theorem alg1WeightedRun_zero [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) :
    alg1WeightedRun G rr y₀ z₀ 0 = alg1WeightedInit rr y₀ z₀ := by rfl

@[simp] theorem alg1WeightedRun_succ [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) (μ : ℕ) :
    alg1WeightedRun G rr y₀ z₀ (μ + 1) = alg1Step G rr (alg1WeightedRun G rr y₀ z₀ μ) :=
by
  exact Function.iterate_succ_apply' (alg1Step G rr) μ (alg1WeightedInit rr y₀ z₀)

/-- Network state of Algorithm 1 after `μ : ℕ` iteration steps from initial vector states `y₀` with
unit weights `z₀ = 1`. -/
noncomputable def alg1Run [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) (μ : ℕ) : QuantizedConsensusState V d :=
  alg1WeightedRun G rr y₀ (fun _ ↦ 1) μ

lemma alg1Run_def [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) (μ : ℕ) :
    alg1Run G rr y₀ μ = alg1WeightedRun G rr y₀ (fun _ ↦ 1) μ := by rfl

@[simp] theorem alg1Run_zero [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) : alg1Run G rr y₀ 0 = alg1Init rr y₀ := by rfl

@[simp] theorem alg1Run_succ [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) (μ : ℕ) : alg1Run G rr y₀ (μ + 1) = alg1Step G rr (alg1Run G rr y₀ μ) :=
by
  exact alg1WeightedRun_succ G rr y₀ (fun _ ↦ 1) μ

/-- Finite-time convergence of Algorithm 1 within `bound : ℕ` steps: there exists `S_t ≤ bound`
such that for all `μ ≥ S_t` and `j : V`, `(alg1Run G rr y₀ μ).qState j = exactAverage y₀`.
-/
def ConvergesWithinSteps [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) (bound : ℕ) : Prop :=
  ∃ S_t ≤ bound, ∀ μ ≥ S_t, ∀ j : V, (alg1Run G rr y₀ μ).qState j = exactAverage y₀

lemma convergesWithinSteps_def [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) (bound : ℕ) : ConvergesWithinSteps G rr y₀ bound =
      (∃ S_t ≤ bound, ∀ μ ≥ S_t, ∀ j : V, (alg1Run G rr y₀ μ).qState j = exactAverage y₀) := by rfl

@[simp, grind =] theorem convergesWithinSteps_iff [Fintype V] [DecidableEq V] (G : Digraph V)
    (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) (bound : ℕ) : ConvergesWithinSteps G rr y₀ bound ↔
      ∃ S_t ≤ bound, ∀ μ ≥ S_t, ∀ j : V, (alg1Run G rr y₀ μ).qState j = exactAverage y₀ := by rfl

/-- Finite-time convergence of weighted Algorithm 1 within `bound : ℕ` steps: total initial weight
`∑ l : V, z₀ l` is strictly positive and there exists `S_t ≤ bound` such that for all `μ ≥ S_t`
and every node `j : V`, `0 < (alg1WeightedRun G rr y₀ z₀ μ).zState j` and
`(alg1WeightedRun G rr y₀ z₀ μ).qState j = exactWeightedAverage y₀ z₀`. -/
def WeightedConvergesWithinSteps [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) (bound : ℕ) : Prop :=
  0 < ∑ l : V, z₀ l ∧ ∃ S_t ≤ bound, ∀ μ ≥ S_t, ∀ j : V,
    0 < (alg1WeightedRun G rr y₀ z₀ μ).zState j ∧
      (alg1WeightedRun G rr y₀ z₀ μ).qState j = exactWeightedAverage y₀ z₀

lemma weightedConvergesWithinSteps_def [Fintype V] [DecidableEq V] (G : Digraph V)
    (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) (bound : ℕ) :
    WeightedConvergesWithinSteps G rr y₀ z₀ bound = (0 < ∑ l : V, z₀ l ∧
      ∃ S_t ≤ bound, ∀ μ ≥ S_t, ∀ j : V,
        0 < (alg1WeightedRun G rr y₀ z₀ μ).zState j ∧
          (alg1WeightedRun G rr y₀ z₀ μ).qState j = exactWeightedAverage y₀ z₀) := by rfl

@[simp, grind =] theorem weightedConvergesWithinSteps_iff [Fintype V] [DecidableEq V]
    (G : Digraph V) (rr : V → ℕ → V) (y₀ : V → Fin d → ℤ) (z₀ : V → ℤ) (bound : ℕ) :
    WeightedConvergesWithinSteps G rr y₀ z₀ bound ↔ 0 < ∑ l : V, z₀ l ∧
      ∃ S_t ≤ bound, ∀ μ ≥ S_t, ∀ j : V,
        0 < (alg1WeightedRun G rr y₀ z₀ μ).zState j ∧
          (alg1WeightedRun G rr y₀ z₀ μ).qState j = exactWeightedAverage y₀ z₀ := by rfl

end QuantizedConsensusDefs

end Papers.arxiv_2207_08232
