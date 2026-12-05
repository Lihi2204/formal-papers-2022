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

public import Papers.arxiv_2207_08232.KMeansOptimality
public import Papers.arxiv_2207_08232.ConsensusConvergence

/-!
# Distributed Finite-Time Quantized $k$-Means Clustering and Convergence Analysis

This module formalizes Sections V-B and VI of Apostolos I. Rikos, Gabriele Oliva, Christoforos N.
Hadjicostis, and Karl H. Johansson, *"Distributed Finite Time $k$-means Clustering with Quantized
Communucation and Transmission Stopping"* (`arXiv:2207.08232v1`) under standard Lean axioms:

1. **Section V-B Assumptions 1–2 and Remark 2**: diameter upper bounds (`IsDiameterBound`),
   admissible cluster counts (`IsAdmissibleClusterCount`), and synchronous `max`-consensus leader
   broadcasting of quantized initial centroids in `s ≥ G.diam` steps (`leaderBroadcastInit`,
   `leaderBroadcastState`, `leaderBroadcast_converges_in_diam`).
2. **Algorithm 2 and Algorithm 2.A — Labeled cluster consensus and distributed stopping**: cluster
   mass initialization (`clusterInitialY`, `clusterInitialZ`), exact equality with
   `refinementCentroid` (`exactWeightedAverage_clusterInitial_eq_refinementCentroid`), weighted
   cluster consensus (`alg2aClusterRun`), unconditional finite-time consensus across nonempty
   clusters (`alg2aClusterRun_achievesExactWeightedQuantizedConsensus`,
   `exists_alg2a_allClusters_converge`, `exists_alg2a_finite_time_convergence`), synchronous
   `max`/`min`-consensus stopping over nonempty clusters with positive denominator verification
   (`alg2aDistributedStoppingHolds`, `alg2aDistributedStoppingHolds_iff`,
   `alg2aDistributedStoppingHolds_node_iff`), and guarded local centroid extraction
   (`alg2LocalCentroid`, `alg2LocalCentroid_eq_refinementCentroid`).
3. **Source discrepancy counterexamples**: counterexamples on `Digraph.cycleFinThree` for unit
   denominators (`alg2a_unit_denominator_counterexample`), literal `\min` subscript `m_j^{cl}`
   (`literalMinUpdate`, `alg2a_literal_min_subscript_counterexample`), and premature mid-transient
   stopping (`alg2a_premature_stopping_counterexample`).
4. **Algorithm 2 outer $k$-means iteration and Theorem 2**: outer centroid iteration
   (`alg2StepCentroids`, `alg2IterCentroids`, `alg2IterAssign`), stopping condition and
   distributed node flags (`alg2StoppingCondition`, `alg2NodeFlag`),
   monotone WCSS descent and stabilization (`distanceObjective_alg2Iter_succ_le`,
   `distanceObjective_alg2Iter_antitone`, `alg2StoppingCondition_iff_distanceObjective_eq`),
   finite-time termination (`alg2FirstStopStep`, `exists_alg2StoppingCondition_le_card_pow`),
   canonical per-round consensus step counts (`alg2RoundConsensusSteps`,
   `totalSteps_le_mul_of_round_bound`), and repaired Theorem 2
   (`thm_cluster_convergence_of_diamBound`, `thm_cluster_convergence`).
5. **Section VI intended-domain witness**: end-to-end simulation witness on `Digraph.cycleFinThree`
   (`n = 3 > 2`, `m = 3`, `D = 2`, `d = 2`, `k = 2`) verifying strict WCSS descent, consensus in
   `5 ≤ n m² = 27` steps, synchronous stopping, and Problem **P1** local optimality
   (`intended_domain_kmeans_witness`).

## Main declarations

- `Papers.arxiv_2207_08232.IsDiameterBound`, `Papers.arxiv_2207_08232.IsAdmissibleClusterCount`,
  `Papers.arxiv_2207_08232.leaderBroadcastInit`, `Papers.arxiv_2207_08232.leaderBroadcastState`,
  `Papers.arxiv_2207_08232.leaderBroadcast_converges_in_diam`
- `Papers.arxiv_2207_08232.clusterInitialY`, `Papers.arxiv_2207_08232.clusterInitialZ`,
  `Papers.arxiv_2207_08232.exactWeightedAverage_clusterInitial_eq_refinementCentroid`,
  `Papers.arxiv_2207_08232.alg2aClusterRun`,
  `Papers.arxiv_2207_08232.alg2aClusterRun_achievesExactWeightedQuantizedConsensus`,
  `Papers.arxiv_2207_08232.exists_alg2a_allClusters_converge`,
  `Papers.arxiv_2207_08232.alg2aDistributedStoppingHolds`,
  `Papers.arxiv_2207_08232.alg2a_output_eq_refinementCentroid`,
  `Papers.arxiv_2207_08232.exists_alg2a_finite_time_convergence`,
  `Papers.arxiv_2207_08232.alg2LocalCentroid`,
  `Papers.arxiv_2207_08232.alg2LocalCentroid_eq_refinementCentroid`
- `Papers.arxiv_2207_08232.alg2a_unit_denominator_counterexample`,
  `Papers.arxiv_2207_08232.literalMinUpdate`,
  `Papers.arxiv_2207_08232.alg2a_literal_min_subscript_counterexample`,
  `Papers.arxiv_2207_08232.alg2a_premature_stopping_counterexample`
- `Papers.arxiv_2207_08232.alg2StepCentroids`, `Papers.arxiv_2207_08232.alg2IterCentroids`,
  `Papers.arxiv_2207_08232.alg2IterAssign`, `Papers.arxiv_2207_08232.alg2StoppingCondition`,
  `Papers.arxiv_2207_08232.alg2NodeFlag`, `Papers.arxiv_2207_08232.alg2FirstStopStep`,
  `Papers.arxiv_2207_08232.alg2RoundConsensusSteps`,
  `Papers.arxiv_2207_08232.totalSteps_le_mul_of_round_bound`,
  `Papers.arxiv_2207_08232.thm_cluster_convergence_of_diamBound`,
  `Papers.arxiv_2207_08232.thm_cluster_convergence`,
  `Papers.arxiv_2207_08232.intended_domain_kmeans_witness`

## Source correspondence

- `Paper.tex`:
  - Section V-B: `IsDiameterBound`, `IsAdmissibleClusterCount`,
    `leaderBroadcastInit`, `leaderBroadcastState`, `leaderBroadcast_converges_in_diam`.
  - Algorithm 2 & 2.A:
    `clusterInitialY`, `clusterInitialZ`, `alg2aClusterRun`,
    `alg2aClusterRun_achievesExactWeightedQuantizedConsensus`, `alg2aDistributedStoppingHolds`,
    `alg2LocalCentroid`, `alg2StepCentroids`, `alg2IterCentroids`, `alg2IterAssign`,
    `alg2StoppingCondition`, `alg2NodeFlag`, `alg2FirstStopStep`.
  - Theorem 2 & Section VI:
    `alg2RoundConsensusSteps`, `thm_cluster_convergence_of_diamBound`,
    `thm_cluster_convergence`, `intended_domain_kmeans_witness`.

## Formalization Notes

1. **Cluster denominator `z_j^{cl}[1]`**:
   Algorithm 2.A delegates to Algorithm 1 (`z_j[1] = 1` at all `n` nodes), dividing cluster sums
   by `n` instead of `|C_{cl}|` (`alg2a_unit_denominator_counterexample`). Setting
   `z_j^{cl}[1] = r_{cl, j}` (`clusterInitialZ`) recovers exact centroids.
2. **Stopping initialization and `\min` subscript**:
   Line 967 writes `\min_{v_i \in \mathcal{N}_j^- \cup \{v_j\}} m_j^{cl}` with subscript `j`,
   freezing `m_j^{cl}` (`alg2a_literal_min_subscript_counterexample`). Running
   `vecMaxConsensusIter` and `vecMinConsensusIter` on `q_j^{s, cl}` repairs stopping.
3. **Premature mid-transient stopping**:
   Concurrent `D`-periodic stopping can fire when nodes transiently share an intermediate ratio
   with unmerged buffers (`alg2a_premature_stopping_counterexample`). Sequential consensus
   followed by `D`-step stopping (Figure 2) avoids premature termination.
4. **Polynomial `n m²` bound in Theorem 2**:
   Theorem 2 cites Theorem 1's `n m²` bound for `C_t ≤ T (D + n m²)`, which fails for `n ≥ 13`
   (`Papers.arxiv_2207_08232.ExponentialLowerBound`), while `thm_cluster_convergence` proves
   unconditional finite-time convergence `C_t ≤ T (D + S_{\max})` on all strongly connected graphs.
-/

public section

open Finset Function

namespace Papers.arxiv_2207_08232

/-! ### Section V-B Assumptions 1–2 and Remark 2: Diameter Bound, Cluster Count, Broadcast -/

section AssumptionsAndLeaderBroadcast
variable {V : Type*} {d k : ℕ}

/-- Diameter upper-bound condition (Assumption 1): `G.diam ≤ D'`. -/
def IsDiameterBound (G : Digraph V) (D' : ℕ) : Prop := G.diam ≤ D'
lemma isDiameterBound_def (G : Digraph V) (D' : ℕ) : IsDiameterBound G D' = (G.diam ≤ D') := by rfl
@[simp, grind =] theorem isDiameterBound_iff (G : Digraph V) (D' : ℕ) :
    IsDiameterBound G D' ↔ G.diam ≤ D' := by rfl

/-- Admissibility of the cluster count `k` on vertex set `V` (Assumption 2): `0 < k` and
`k < Fintype.card V`. -/
def IsAdmissibleClusterCount (V : Type*) [Fintype V] (k : ℕ) : Prop := 0 < k ∧ k < Fintype.card V
lemma isAdmissibleClusterCount_def (V : Type*) [Fintype V] (k : ℕ) :
    IsAdmissibleClusterCount V k = (0 < k ∧ k < Fintype.card V) := by rfl
@[simp, grind =] theorem isAdmissibleClusterCount_iff (V : Type*) [Fintype V] (k : ℕ) :
    IsAdmissibleClusterCount V k ↔ 0 < k ∧ k < Fintype.card V := by rfl

/-- Initial node state in `WithBot ℤ` for synchronous leader broadcast of cluster `cl`'s
quantized initial centroid: `leader` holds `(c₀ cl a : WithBot ℤ)` and non-leaders hold `⊥`. -/
def leaderBroadcastInit [DecidableEq V] (leader : V) (c₀ : Fin k → Fin d → ℤ)
    (cl : Fin k) (i : V) (a : Fin d) : WithBot ℤ :=
  if i = leader then (c₀ cl a : WithBot ℤ) else ⊥
lemma leaderBroadcastInit_def [DecidableEq V] (leader : V) (c₀ : Fin k → Fin d → ℤ)
    (cl : Fin k) (i : V) (a : Fin d) :
    leaderBroadcastInit leader c₀ cl i a = if i = leader then (c₀ cl a : WithBot ℤ) else ⊥ := by rfl
@[simp, grind =] theorem leaderBroadcastInit_apply [DecidableEq V] (leader : V)
    (c₀ : Fin k → Fin d → ℤ) (cl : Fin k) (i : V) (a : Fin d) :
    leaderBroadcastInit leader c₀ cl i a = if i = leader then (c₀ cl a : WithBot ℤ) else ⊥ := by rfl

/-- State after `s` synchronous `max`-consensus steps for leader broadcast of cluster `cl`'s
quantized initial centroid across digraph `G`. -/
noncomputable def leaderBroadcastState [Fintype V] [DecidableEq V] (G : Digraph V)
    (leader : V) (c₀ : Fin k → Fin d → ℤ) (s : ℕ) (cl : Fin k) (j : V) : Fin d → WithBot ℤ :=
  vecMaxConsensusIter G s (leaderBroadcastInit leader c₀ cl) j
lemma leaderBroadcastState_def [Fintype V] [DecidableEq V] (G : Digraph V)
    (leader : V) (c₀ : Fin k → Fin d → ℤ) (s : ℕ) (cl : Fin k) (j : V) :
    leaderBroadcastState G leader c₀ s cl j =
      vecMaxConsensusIter G s (leaderBroadcastInit leader c₀ cl) j := by rfl
@[simp, grind =] theorem leaderBroadcastState_apply [Fintype V] [DecidableEq V] (G : Digraph V)
    (leader : V) (c₀ : Fin k → Fin d → ℤ) (s : ℕ) (cl : Fin k) (j : V) (a : Fin d) :
    leaderBroadcastState G leader c₀ s cl j a =
      vecMaxConsensusIter G s (leaderBroadcastInit leader c₀ cl) j a := by rfl

/-- **Leader broadcast convergence in `D` steps**: synchronous `max`-consensus propagation from
`leader` distributes every quantized initial centroid `c₀ cl` to every node `j : V` within
`s ≥ G.diam` steps, recovering `quantizedToEuclidean (c₀ cl)`. -/
theorem leaderBroadcast_converges_in_diam [Fintype V] [DecidableEq V] {G : Digraph V}
    (hSC : G.IsStronglyConnected) (leader : V) (c₀ : Fin k → Fin d → ℤ)
    {s : ℕ} (hs : G.diam ≤ s) (cl : Fin k) (j : V) :
    (∀ a : Fin d, leaderBroadcastState G leader c₀ s cl j a = (c₀ cl a : WithBot ℤ)) ∧
      quantizedToEuclidean (fun a ↦ (leaderBroadcastState G leader c₀ s cl j a).unbotD 0) =
        quantizedToEuclidean (c₀ cl) := by
  have : Nonempty V := ⟨leader⟩
  have hval : ∀ a : Fin d, leaderBroadcastState G leader c₀ s cl j a = (c₀ cl a : WithBot ℤ) := by
    intro a
    rw [leaderBroadcastState_apply, vecMaxConsensusIter_apply,
      maxConsensusIter_eq_sup_of_diam_le hSC hs]
    refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_) ?_
    · rw [leaderBroadcastInit_apply]; split_ifs; exacts [le_rfl, bot_le]
    · have hle := Finset.le_sup' (fun i ↦ leaderBroadcastInit leader c₀ cl i a)
        (Finset.mem_univ leader)
      have hinit : leaderBroadcastInit leader c₀ cl leader a = (c₀ cl a : WithBot ℤ) := by
        simp [leaderBroadcastInit_apply]
      exact hinit ▸ hle
  refine ⟨hval, ?_⟩
  ext a; rw [quantizedToEuclidean_apply, quantizedToEuclidean_apply, hval a]; simp

end AssumptionsAndLeaderBroadcast

/-! ### Algorithm 2 and Algorithm 2.A: Labeled Cluster Consensus and Distributed Stopping -/

section Algorithm2ClusterConsensus
variable {V : Type*} {k d : ℕ}

/-- Labeled initial cluster mass vector at node `j : V` for cluster `cl : Fin k`. -/
def clusterInitialY (assign : V → Fin k) (xℤ : V → Fin d → ℤ) (cl : Fin k) (j : V) : Fin d → ℤ :=
  if assign j = cl then xℤ j else 0
lemma clusterInitialY_def (assign : V → Fin k) (xℤ : V → Fin d → ℤ) (cl : Fin k) (j : V) :
    clusterInitialY assign xℤ cl j = if assign j = cl then xℤ j else 0 := by rfl
@[simp, grind =] theorem clusterInitialY_apply (assign : V → Fin k) (xℤ : V → Fin d → ℤ)
    (cl : Fin k) (j : V) :
    clusterInitialY assign xℤ cl j = if assign j = cl then xℤ j else 0 := by rfl

/-- Repaired cluster-indicator initial mass denominator at node `j : V` for cluster `cl`. -/
def clusterInitialZ (assign : V → Fin k) (cl : Fin k) (j : V) : ℤ :=
  associationMatrixOfAssign assign cl j
lemma clusterInitialZ_def (assign : V → Fin k) (cl : Fin k) (j : V) :
    clusterInitialZ assign cl j = associationMatrixOfAssign assign cl j := by rfl
@[simp, grind =] theorem clusterInitialZ_apply (assign : V → Fin k) (cl : Fin k) (j : V) :
    clusterInitialZ assign cl j = if assign j = cl then 1 else 0 := by
  rw [clusterInitialZ_def, associationMatrixOfAssign_apply]

theorem clusterInitialZ_nonneg (assign : V → Fin k) (cl : Fin k) (j : V) :
    0 ≤ clusterInitialZ assign cl j := by simp only [clusterInitialZ_apply]; split_ifs <;> omega

theorem clusterInitialZ_eq_zero_or_one (assign : V → Fin k) (cl : Fin k) (j : V) :
    clusterInitialZ assign cl j = 0 ∨ clusterInitialZ assign cl j = 1 := by
  simp only [clusterInitialZ_apply]; split_ifs <;> omega

theorem clusterInitialY_eq_zero_of_clusterInitialZ_eq_zero (assign : V → Fin k)
    (xℤ : V → Fin d → ℤ) (cl : Fin k) {j : V} (hz : clusterInitialZ assign cl j = 0) :
    clusterInitialY assign xℤ cl j = 0 := by
  simp only [clusterInitialZ_apply] at hz; simp only [clusterInitialY_apply]
  split_ifs with h; exacts [by simp [h] at hz, rfl]

theorem sum_clusterInitialZ_eq_card [Fintype V] (assign : V → Fin k) (cl : Fin k) :
    ∑ j : V, clusterInitialZ assign cl j = ((clusterMemberFinset assign cl).card : ℤ) := by
  classical
  have hset : clusterMemberFinset assign cl = Finset.univ.filter (fun j : V ↦ assign j = cl) := by
    ext j; simp [mem_clusterMemberFinset_iff]
  rw [hset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [clusterInitialZ_apply]; split_ifs <;> simp

theorem sum_clusterInitialY_eq_sum_members [Fintype V] (assign : V → Fin k)
    (xℤ : V → Fin d → ℤ) (cl : Fin k) (a : Fin d) :
    ∑ j : V, clusterInitialY assign xℤ cl j a = ∑ j ∈ clusterMemberFinset assign cl, xℤ j a := by
  classical
  have hset : clusterMemberFinset assign cl = Finset.univ.filter (fun j : V ↦ assign j = cl) := by
    ext j; simp [mem_clusterMemberFinset_iff]
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [clusterInitialY_apply]; split_ifs <;> simp

/-- **Exact cluster centroid equivalence**: for every nonempty cluster `cl`, the exact weighted
average of `(clusterInitialY assign xℤ cl, clusterInitialZ assign cl)` equals `refinementCentroid`
coordinatewise. -/
theorem exactWeightedAverage_clusterInitial_eq_refinementCentroid [Fintype V]
    (assign : V → Fin k) (xℤ : V → Fin d → ℤ) (cOld : Fin k → EuclideanSpace ℝ (Fin d))
    {cl : Fin k} (h : (clusterMemberFinset assign cl).Nonempty) (a : Fin d) :
    exactWeightedAverage (clusterInitialY assign xℤ cl) (clusterInitialZ assign cl) a =
      refinementCentroid assign (fun j ↦ quantizedToEuclidean (xℤ j)) cOld cl a := by
  rw [exactWeightedAverage_apply, refinementCentroid_quantized_coord_eq_div assign xℤ cOld h a]
  have hnum : (∑ l : V, (clusterInitialY assign xℤ cl l a : ℝ)) =
      (∑ j ∈ clusterMemberFinset assign cl, xℤ j a : ℝ) := by
    exact_mod_cast sum_clusterInitialY_eq_sum_members assign xℤ cl a
  have hden : (∑ l : V, (clusterInitialZ assign cl l : ℝ)) =
      ((clusterMemberFinset assign cl).card : ℝ) := by
    exact_mod_cast sum_clusterInitialZ_eq_card assign cl
  rw [hnum, hden]

/-- Weighted consensus execution for cluster `cl : Fin k` starting from `clusterInitialY` and
`clusterInitialZ`. -/
noncomputable def alg2aClusterRun [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (assign : V → Fin k) (xℤ : V → Fin d → ℤ) (cl : Fin k) (μ' : ℕ) : QuantizedConsensusState V d :=
  alg1WeightedRun G rr (clusterInitialY assign xℤ cl) (clusterInitialZ assign cl) μ'
lemma alg2aClusterRun_def [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (assign : V → Fin k) (xℤ : V → Fin d → ℤ) (cl : Fin k) (μ' : ℕ) :
    alg2aClusterRun G rr assign xℤ cl μ' =
      alg1WeightedRun G rr (clusterInitialY assign xℤ cl) (clusterInitialZ assign cl) μ' := by rfl
@[simp] theorem alg2aClusterRun_zero [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (assign : V → Fin k) (xℤ : V → Fin d → ℤ) (cl : Fin k) :
    alg2aClusterRun G rr assign xℤ cl 0 =
      alg1WeightedInit rr (clusterInitialY assign xℤ cl) (clusterInitialZ assign cl) := by
  rw [alg2aClusterRun_def, alg1WeightedRun_zero]
@[simp] theorem alg2aClusterRun_succ [Fintype V] [DecidableEq V] (G : Digraph V) (rr : V → ℕ → V)
    (assign : V → Fin k) (xℤ : V → Fin d → ℤ) (cl : Fin k) (μ' : ℕ) :
    alg2aClusterRun G rr assign xℤ cl (μ' + 1) =
      alg1Step G rr (alg2aClusterRun G rr assign xℤ cl μ') :=
  alg1WeightedRun_succ G rr _ _ μ'

theorem alg2aClusterRun_zState_pos_of_mem [Fintype V] [DecidableEq V] (G : Digraph V)
    (rr : V → ℕ → V) (assign : V → Fin k) (xℤ : V → Fin d → ℤ) {cl : Fin k} {j : V}
    (hj : j ∈ clusterMemberFinset assign cl) (μ' : ℕ) :
    1 ≤ (alg2aClusterRun G rr assign xℤ cl μ').zState j := by
  have hz : clusterInitialZ assign cl j = 1 := by
    rw [mem_clusterMemberFinset_iff] at hj; simp [clusterInitialZ_apply, hj]
  rw [alg2aClusterRun_def, ← hz]; exact alg1WeightedRun_zState_ge G rr _ _ j (by omega) μ'

/-- **Unconditional exact weighted quantized consensus for every nonempty cluster**: on any finite
nontrivial strongly connected digraph `G` and round-robin schedule `P`, for every nonempty cluster
`cl : Fin k`, `alg2aClusterRun G P.target assign xℤ cl` achieves exact weighted quantized consensus.
-/
theorem alg2aClusterRun_achievesExactWeightedQuantizedConsensus [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : Digraph V} (hSC : G.IsStronglyConnected) (P : RoundRobinOrder G)
    (assign : V → Fin k) (xℤ : V → Fin d → ℤ) {cl : Fin k}
    (hne : (clusterMemberFinset assign cl).Nonempty) :
    AchievesExactWeightedQuantizedConsensus
      (fun μ' j ↦ (alg2aClusterRun G P.target assign xℤ cl μ').zState j)
      (fun μ' j ↦ (alg2aClusterRun G P.target assign xℤ cl μ').qState j)
      (clusterInitialY assign xℤ cl) (clusterInitialZ assign cl) := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀_pos : 0 < clusterInitialZ assign cl i₀ := by
    rw [mem_clusterMemberFinset_iff] at hi₀; simp [clusterInitialZ_apply, hi₀]
  simpa only [alg2aClusterRun_def] using
    alg1WeightedRun_achievesExactWeightedQuantizedConsensus hSC P
      (clusterInitialY assign xℤ cl) (clusterInitialZ assign cl)
      (clusterInitialZ_nonneg assign cl) ⟨i₀, hi₀_pos⟩
      (fun _ ↦ clusterInitialY_eq_zero_of_clusterInitialZ_eq_zero assign xℤ cl)

/-- **Simultaneous finite-time convergence across all nonempty clusters**: there exists `S : ℕ`
after which all nonempty parallel executions of `alg2aClusterRun` hold positive denominators and
exact weighted quantized consensus. -/
theorem exists_alg2a_allClusters_converge [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : Digraph V} (hSC : G.IsStronglyConnected) (P : RoundRobinOrder G)
    (assign : V → Fin k) (xℤ : V → Fin d → ℤ) :
    ∃ S : ℕ, ∀ μ' ≥ S, ∀ (cl : Fin k), (clusterMemberFinset assign cl).Nonempty → ∀ j : V,
      0 < (alg2aClusterRun G P.target assign xℤ cl μ').zState j ∧
        (alg2aClusterRun G P.target assign xℤ cl μ').qState j =
          exactWeightedAverage (clusterInitialY assign xℤ cl) (clusterInitialZ assign cl) := by
  have hex : ∀ cl : Fin k, ∃ μ₀ : ℕ, ∀ μ' ≥ μ₀,
      (clusterMemberFinset assign cl).Nonempty → ∀ j : V,
        0 < (alg2aClusterRun G P.target assign xℤ cl μ').zState j ∧
          (alg2aClusterRun G P.target assign xℤ cl μ').qState j =
            exactWeightedAverage (clusterInitialY assign xℤ cl) (clusterInitialZ assign cl) := by
    intro cl
    by_cases hne : (clusterMemberFinset assign cl).Nonempty
    · obtain ⟨_, μ₀, hμ₀⟩ := (achievesExactWeightedQuantizedConsensus_iff _ _ _ _).mp
        (alg2aClusterRun_achievesExactWeightedQuantizedConsensus hSC P assign xℤ hne)
      exact ⟨μ₀, fun μ' hμ' _ j ↦ hμ₀ μ' hμ' j⟩
    · exact ⟨0, fun _ _ h ↦ absurd h hne⟩
  choose μ_of hμ_of using hex
  exact ⟨Finset.univ.sup μ_of,
    fun μ' hμ' cl hne j ↦ hμ_of cl μ' ((Finset.le_sup (Finset.mem_univ cl)).trans hμ') hne j⟩

/-- Distributed stopping check across all nonempty clusters at node `j : V` after `D'` synchronous
steps of `max`-consensus on `clusterInitialZ` (cluster nonemptiness), `min`-consensus on `zSnap`
(positive denominator verification across every node), and `max`/`min`-consensus on `qSnap`. -/
noncomputable def alg2aDistributedStoppingHolds [Fintype V] (G : Digraph V) (D' : ℕ)
    (assign : V → Fin k) (zSnap : Fin k → V → ℤ) (qSnap : Fin k → V → Fin d → ℝ)
    (j : V) : Prop :=
  ∀ cl : Fin k, 0 < maxConsensusIter G D' (clusterInitialZ assign cl) j →
    0 < minConsensusIter G D' (zSnap cl) j ∧
      vecMaxConsensusIter G D' (qSnap cl) j = vecMinConsensusIter G D' (qSnap cl) j
lemma alg2aDistributedStoppingHolds_def [Fintype V] (G : Digraph V) (D' : ℕ)
    (assign : V → Fin k) (zSnap : Fin k → V → ℤ) (qSnap : Fin k → V → Fin d → ℝ) (j : V) :
    alg2aDistributedStoppingHolds G D' assign zSnap qSnap j =
      (∀ cl : Fin k, 0 < maxConsensusIter G D' (clusterInitialZ assign cl) j →
        0 < minConsensusIter G D' (zSnap cl) j ∧
          vecMaxConsensusIter G D' (qSnap cl) j = vecMinConsensusIter G D' (qSnap cl) j) := by rfl

theorem maxConsensusIter_clusterInitialZ_pos_iff [Fintype V] {G : Digraph V}
    (hSC : G.IsStronglyConnected) {D' : ℕ} (hD : IsDiameterBound G D')
    (assign : V → Fin k) (cl : Fin k) (j : V) :
    0 < maxConsensusIter G D' (clusterInitialZ assign cl) j ↔
      (clusterMemberFinset assign cl).Nonempty := by
  have : Nonempty V := ⟨j⟩
  rw [isDiameterBound_iff] at hD; rw [maxConsensusIter_eq_sup_of_diam_le hSC hD]
  constructor
  · intro hpos; by_contra hne
    have hzero : ∀ i : V, clusterInitialZ assign cl i ≤ 0 := fun i ↦ by
      have hi : i ∉ clusterMemberFinset assign cl := fun hm ↦ hne ⟨i, hm⟩
      rw [mem_clusterMemberFinset_iff] at hi; simp [clusterInitialZ_apply, hi]
    have hle : Finset.univ.sup' Finset.univ_nonempty (clusterInitialZ assign cl) ≤ 0 :=
      (Finset.sup'_le_iff _ _).mpr fun i _ ↦ hzero i
    omega
  · rintro ⟨i₀, hi₀⟩
    have hi₀_one : clusterInitialZ assign cl i₀ = 1 := by
      rw [mem_clusterMemberFinset_iff] at hi₀; simp [clusterInitialZ_apply, hi₀]
    have hle := Finset.le_sup' (clusterInitialZ assign cl) (Finset.mem_univ i₀); omega

/-- **Soundness and completeness of labeled distributed stopping**. -/
theorem alg2aDistributedStoppingHolds_iff [Fintype V] {G : Digraph V}
    (hSC : G.IsStronglyConnected) {D' : ℕ} (hD : IsDiameterBound G D')
    (assign : V → Fin k) (zSnap : Fin k → V → ℤ) (qSnap : Fin k → V → Fin d → ℝ) (j : V) :
    alg2aDistributedStoppingHolds G D' assign zSnap qSnap j ↔
      ∀ cl : Fin k, (clusterMemberFinset assign cl).Nonempty →
        (∀ i : V, 0 < zSnap cl i) ∧ (∀ i₁ i₂ : V, qSnap cl i₁ = qSnap cl i₂) := by
  have : Nonempty V := ⟨j⟩
  rw [alg2aDistributedStoppingHolds_def]
  refine forall_congr' fun cl ↦ ?_
  rw [maxConsensusIter_clusterInitialZ_pos_iff hSC hD assign cl j]
  refine imp_congr_right fun _ ↦ ?_
  rw [isDiameterBound_iff] at hD
  rw [minConsensusIter_eq_inf_of_diam_le hSC hD (zSnap cl) j, Finset.lt_inf'_iff,
    vecMaxConsensusIter_eq_vecMinConsensusIter_iff hSC hD (qSnap cl) j]
  simp only [Finset.mem_univ, true_implies]

theorem alg2aDistributedStoppingHolds_node_iff [Fintype V] {G : Digraph V}
    (hSC : G.IsStronglyConnected) {D' : ℕ} (hD : IsDiameterBound G D')
    (assign : V → Fin k) (zSnap : Fin k → V → ℤ) (qSnap : Fin k → V → Fin d → ℝ)
    (j₁ j₂ : V) :
    alg2aDistributedStoppingHolds G D' assign zSnap qSnap j₁ ↔
      alg2aDistributedStoppingHolds G D' assign zSnap qSnap j₂ := by
  rw [alg2aDistributedStoppingHolds_iff hSC hD, alg2aDistributedStoppingHolds_iff hSC hD]

/-- **Repaired consensus-to-stopping correctness**: once each nonempty cluster holds positive
denominators and reaches exact weighted consensus at step `μ'`, the `D'`-step stopping test passes
at every node and every node recovers `refinementCentroid` for each nonempty cluster. -/
theorem alg2a_output_eq_refinementCentroid [Fintype V] [DecidableEq V] {G : Digraph V}
    (hSC : G.IsStronglyConnected) (rr : V → ℕ → V) (assign : V → Fin k) (xℤ : V → Fin d → ℤ)
    (cOld : Fin k → EuclideanSpace ℝ (Fin d)) {D' μ' : ℕ} (hD : IsDiameterBound G D')
    (hCons : ∀ cl : Fin k, (clusterMemberFinset assign cl).Nonempty → ∀ i : V,
      0 < (alg2aClusterRun G rr assign xℤ cl μ').zState i ∧
        (alg2aClusterRun G rr assign xℤ cl μ').qState i =
          exactWeightedAverage (clusterInitialY assign xℤ cl) (clusterInitialZ assign cl)) :
    (∀ j : V, alg2aDistributedStoppingHolds G D' assign
      (fun cl i ↦ (alg2aClusterRun G rr assign xℤ cl μ').zState i)
      (fun cl i ↦ (alg2aClusterRun G rr assign xℤ cl μ').qState i) j) ∧
    (∀ (cl : Fin k), (clusterMemberFinset assign cl).Nonempty → ∀ j : V,
      WithLp.toLp 2 ((alg2aClusterRun G rr assign xℤ cl μ').qState j) =
        refinementCentroid assign (fun i ↦ quantizedToEuclidean (xℤ i)) cOld cl) := by
  refine ⟨fun j ↦ ?_, fun cl hne j ↦ ?_⟩
  · rw [alg2aDistributedStoppingHolds_iff hSC hD]
    intro cl hne
    exact ⟨fun i ↦ (hCons cl hne i).1,
      fun i₁ i₂ ↦ by rw [(hCons cl hne i₁).2, (hCons cl hne i₂).2]⟩
  · ext a
    change (alg2aClusterRun G rr assign xℤ cl μ').qState j a =
      refinementCentroid assign (fun i ↦ quantizedToEuclidean (xℤ i)) cOld cl a
    rw [(hCons cl hne j).2]
    exact exactWeightedAverage_clusterInitial_eq_refinementCentroid assign xℤ cOld hne a

/-- **Unconditional finite-time centroid recovery and distributed stopping for Algorithm 2.A**. -/
theorem exists_alg2a_finite_time_convergence [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : Digraph V} (hSC : G.IsStronglyConnected) (P : RoundRobinOrder G) (assign : V → Fin k)
    (xℤ : V → Fin d → ℤ) (cOld : Fin k → EuclideanSpace ℝ (Fin d)) {D' : ℕ}
    (hD : IsDiameterBound G D') :
    ∃ S : ℕ, ∀ μ' ≥ S,
      (∀ j : V, alg2aDistributedStoppingHolds G D' assign
        (fun cl i ↦ (alg2aClusterRun G P.target assign xℤ cl μ').zState i)
        (fun cl i ↦ (alg2aClusterRun G P.target assign xℤ cl μ').qState i) j) ∧
      (∀ (cl : Fin k), (clusterMemberFinset assign cl).Nonempty → ∀ j : V,
        0 < (alg2aClusterRun G P.target assign xℤ cl μ').zState j ∧
          WithLp.toLp 2 ((alg2aClusterRun G P.target assign xℤ cl μ').qState j) =
            refinementCentroid assign (fun i ↦ quantizedToEuclidean (xℤ i)) cOld cl) := by
  obtain ⟨S, hS⟩ := exists_alg2a_allClusters_converge hSC P assign xℤ
  refine ⟨S, fun μ' hμ' ↦ ?_⟩
  obtain ⟨hStop, hRec⟩ := alg2a_output_eq_refinementCentroid hSC P.target assign xℤ cOld hD
    fun cl hne i ↦ hS μ' hμ' cl hne i
  exact ⟨hStop, fun cl hne j ↦ ⟨(hS μ' hμ' cl hne j).1, hRec cl hne j⟩⟩

/-- Node `j`'s locally guarded centroid update from cluster consensus snapshot `qSnap` and
`D'`-step `max`-consensus on `clusterInitialZ`, retaining `cOld cl` on empty clusters. -/
noncomputable def alg2LocalCentroid [Fintype V] (G : Digraph V) (D' : ℕ) (assign : V → Fin k)
    (qSnap : Fin k → V → Fin d → ℝ) (cOld : Fin k → EuclideanSpace ℝ (Fin d))
    (j : V) (cl : Fin k) : EuclideanSpace ℝ (Fin d) :=
  if 0 < maxConsensusIter G D' (clusterInitialZ assign cl) j then WithLp.toLp 2 (qSnap cl j)
  else cOld cl
lemma alg2LocalCentroid_def [Fintype V] (G : Digraph V) (D' : ℕ) (assign : V → Fin k)
    (qSnap : Fin k → V → Fin d → ℝ) (cOld : Fin k → EuclideanSpace ℝ (Fin d)) (j : V) :
    alg2LocalCentroid G D' assign qSnap cOld j = fun cl ↦
      if 0 < maxConsensusIter G D' (clusterInitialZ assign cl) j then WithLp.toLp 2 (qSnap cl j)
      else cOld cl := by rfl
@[simp, grind =] theorem alg2LocalCentroid_apply [Fintype V] (G : Digraph V) (D' : ℕ)
    (assign : V → Fin k) (qSnap : Fin k → V → Fin d → ℝ)
    (cOld : Fin k → EuclideanSpace ℝ (Fin d)) (j : V) (cl : Fin k) :
    alg2LocalCentroid G D' assign qSnap cOld j cl =
      if 0 < maxConsensusIter G D' (clusterInitialZ assign cl) j then WithLp.toLp 2 (qSnap cl j)
      else cOld cl := by rfl

theorem alg2LocalCentroid_eq_refinementCentroid [Fintype V] [DecidableEq V] {G : Digraph V}
    (hSC : G.IsStronglyConnected) (rr : V → ℕ → V) (assign : V → Fin k) (xℤ : V → Fin d → ℤ)
    (cOld : Fin k → EuclideanSpace ℝ (Fin d)) {D' μ' : ℕ} (hD : IsDiameterBound G D')
    (hCons : ∀ cl : Fin k, (clusterMemberFinset assign cl).Nonempty → ∀ i : V,
      0 < (alg2aClusterRun G rr assign xℤ cl μ').zState i ∧
        (alg2aClusterRun G rr assign xℤ cl μ').qState i =
          exactWeightedAverage (clusterInitialY assign xℤ cl) (clusterInitialZ assign cl))
    (j : V) :
    alg2LocalCentroid G D' assign
        (fun cl i ↦ (alg2aClusterRun G rr assign xℤ cl μ').qState i) cOld j =
      refinementCentroid assign (fun i ↦ quantizedToEuclidean (xℤ i)) cOld := by
  funext cl; rw [alg2LocalCentroid_apply]
  by_cases hpos : 0 < maxConsensusIter G D' (clusterInitialZ assign cl) j
  · have hne := (maxConsensusIter_clusterInitialZ_pos_iff hSC hD assign cl j).mp hpos
    have hrec := (alg2a_output_eq_refinementCentroid hSC rr assign xℤ cOld hD hCons).2 cl hne j
    simp [hpos, hrec]
  · have hne := mt (maxConsensusIter_clusterInitialZ_pos_iff hSC hD assign cl j).mpr hpos
    simp [hpos, refinementCentroid_of_not_nonempty _ _ hne]

end Algorithm2ClusterConsensus

/-! ### Computable 3-Cycle Mirror & Source Discrepancy Counterexamples -/

section SourceDiscrepancyCounterexamples

private def c3WeightedInitComp {d : ℕ} (y₀ : Fin 3 → Fin d → ℤ) (z₀ : Fin 3 → ℤ) :
    QuantizedConsensusState (Fin 3) d where
  yBuf := fun _ _ ↦ 0
  zBuf := fun _ ↦ 0
  yState := fun j ↦ if 0 < z₀ j then y₀ j else 0
  zState := fun j ↦ if 0 < z₀ j then z₀ j else 0
  tr := fun j ↦ if 0 < z₀ j then 1 else 0
  yMsg := fun j i ↦ if 0 < z₀ i ∧ i + 1 = j then y₀ i else 0
  zMsg := fun j i ↦ if 0 < z₀ i ∧ i + 1 = j then z₀ i else 0

private lemma alg1WeightedInit_eq_c3WeightedInitComp {d : ℕ} (y₀ : Fin 3 → Fin d → ℤ)
    (z₀ : Fin 3 → ℤ) :
    alg1WeightedInit cycleFinThreeTarget y₀ z₀ = c3WeightedInitComp y₀ z₀ := by
  ext <;> simp [c3WeightedInitComp]

private def c3StepComp {d : ℕ} (st : QuantizedConsensusState (Fin 3) d) :
    QuantizedConsensusState (Fin 3) d :=
  let zNew : Fin 3 → ℤ := fun j ↦ st.zBuf j + st.zMsg j (j + 2)
  let yNew : Fin 3 → Fin d → ℤ := fun j ↦ st.yBuf j + st.yMsg j (j + 2)
  let pass : Fin 3 → Prop := fun j ↦
    0 < zNew j ∧ (st.zState j < zNew j ∨ (zNew j = st.zState j ∧
      ((∃ k : Fin d, (∀ l : Fin d, l < k → st.yState j l = yNew j l) ∧
        st.yState j k < yNew j k) ∨ st.yState j = yNew j)))
  { yBuf := fun j ↦ if pass j then 0 else yNew j, zBuf := fun j ↦ if pass j then 0 else zNew j
    yState := fun j ↦ if pass j then yNew j else st.yState j
    zState := fun j ↦ if pass j then zNew j else st.zState j
    tr := fun j ↦ if pass j then st.tr j + 1 else st.tr j
    yMsg := fun j i ↦ if pass i ∧ i + 1 = j then yNew i else 0
    zMsg := fun j i ↦ if pass i ∧ i + 1 = j then zNew i else 0 }

private lemma cycleFinThreeStep_eq_c3StepComp {d : ℕ} (st : QuantizedConsensusState (Fin 3) d) :
    cycleFinThreeStep st = c3StepComp st := by
  ext <;> simp only [cycleFinThreeStep_yBuf, cycleFinThreeStep_zBuf, cycleFinThreeStep_yState,
    cycleFinThreeStep_zState, cycleFinThreeStep_tr, cycleFinThreeStep_yMsg, cycleFinThreeStep_zMsg,
    c3StepComp, eventTriggerPass_iff, toLex_le_toLex_iff]

private lemma alg1WeightedRun_eq_c3Comp {d : ℕ} (y₀ : Fin 3 → Fin d → ℤ) (z₀ : Fin 3 → ℤ)
    (μ : ℕ) : alg1WeightedRun Digraph.cycleFinThree cycleFinThreeTarget y₀ z₀ μ =
      c3StepComp^[μ] (c3WeightedInitComp y₀ z₀) := by
  rw [alg1WeightedRun_cycleFinThree_eq, alg1WeightedInit_eq_c3WeightedInitComp]
  induction μ with
  | zero => rfl
  | succ μ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      cycleFinThreeStep_eq_c3StepComp]

/-- **Counterexample to unlabelled unit denominator `z_j^{cl}[1] = 1`** on `Digraph.cycleFinThree`.
-/
theorem alg2a_unit_denominator_counterexample :
    let xℤ : Fin 3 → Fin 1 → ℤ := ![![2], ![6], ![12]]
    let assign : Fin 3 → Fin 2 := ![0, 0, 1]
    let x : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun j ↦ quantizedToEuclidean (xℤ j)
    let cTrue : Fin 2 → EuclideanSpace ℝ (Fin 1) := refinementCentroid assign x (fun _ ↦ 0)
    let cUnit : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun cl ↦ WithLp.toLp 2 (exactAverage (clusterInitialY assign xℤ cl))
    Digraph.cycleFinThree.IsStronglyConnected ∧ Digraph.cycleFinThree.IsLoopless ∧
      2 < Fintype.card (Fin 3) ∧ IsAdmissibleClusterCount (Fin 3) 2 ∧
      (clusterMemberFinset assign 0).Nonempty ∧ (clusterMemberFinset assign 1).Nonempty ∧
      exactAverage (clusterInitialY assign xℤ 0) 0 ≠ cTrue 0 0 ∧
      exactAverage (clusterInitialY assign xℤ 1) 0 ≠ cTrue 1 0 ∧
      exactWeightedAverage (clusterInitialY assign xℤ 0) (clusterInitialZ assign 0) 0 =
        cTrue 0 0 ∧
      exactWeightedAverage (clusterInitialY assign xℤ 1) (clusterInitialZ assign 1) 0 =
        cTrue 1 0 ∧
      distanceObjective assign x cTrue < distanceObjective assign x cUnit := by
  intro xℤ assign x cTrue cUnit
  have hne0 : (clusterMemberFinset assign 0).Nonempty := ⟨0, (mem_clusterMemberFinset_iff).mpr rfl⟩
  have hne1 : (clusterMemberFinset assign 1).Nonempty := ⟨2, (mem_clusterMemberFinset_iff).mpr rfl⟩
  have hc0 : cTrue 0 0 = 4 := by
    change refinementCentroid assign (fun j ↦ quantizedToEuclidean (xℤ j)) (fun _ ↦ 0) 0 0 = 4
    rw [refinementCentroid_quantized_coord_eq_div assign xℤ _ hne0 0]
    have hset : clusterMemberFinset assign 0 = {0, 1} := by
      ext j; fin_cases j <;> simp [mem_clusterMemberFinset_iff, assign]
    rw [hset]; norm_num [xℤ]
  have hc1 : cTrue 1 0 = 12 := by
    change refinementCentroid assign (fun j ↦ quantizedToEuclidean (xℤ j)) (fun _ ↦ 0) 1 0 = 12
    rw [refinementCentroid_quantized_coord_eq_div assign xℤ _ hne1 0]
    have hset : clusterMemberFinset assign 1 = {2} := by
      ext j; fin_cases j <;> simp [mem_clusterMemberFinset_iff, assign]
    rw [hset]; norm_num [xℤ]
  have hu0 : exactAverage (clusterInitialY assign xℤ 0) 0 = 8 / 3 := by
    simp [exactAverage_apply, Fin.sum_univ_three, clusterInitialY_apply, assign, xℤ]; norm_num
  have hu1 : exactAverage (clusterInitialY assign xℤ 1) 0 = 4 := by
    simp [exactAverage_apply, Fin.sum_univ_three, clusterInitialY_apply, assign, xℤ]; norm_num
  have hw0 : exactWeightedAverage (clusterInitialY assign xℤ 0) (clusterInitialZ assign 0) 0 =
      cTrue 0 0 := exactWeightedAverage_clusterInitial_eq_refinementCentroid assign xℤ _ hne0 0
  have hw1 : exactWeightedAverage (clusterInitialY assign xℤ 1) (clusterInitialZ assign 1) 0 =
      cTrue 1 0 := exactWeightedAverage_clusterInitial_eq_refinementCentroid assign xℤ _ hne1 0
  have hnorm1 : ∀ (u v : EuclideanSpace ℝ (Fin 1)), ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 := by
    intro u v; rw [EuclideanSpace.norm_sq_eq]; simp [Finset.univ_unique, Real.norm_eq_abs]
  have hdist_lt : distanceObjective assign x cTrue < distanceObjective assign x cUnit := by
    rw [distanceObjective_eq_sum_univ, distanceObjective_eq_sum_univ,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hnorm1]
    have hx0 : x 0 0 = 2 := by simp [x, xℤ]
    have hx1 : x 1 0 = 6 := by simp [x, xℤ]
    have hx2 : x 2 0 = 12 := by simp [x, xℤ]
    have hcu0 : cUnit 0 0 = 8 / 3 := by simpa [cUnit] using hu0
    have hcu1 : cUnit 1 0 = 4 := by simpa [cUnit] using hu1
    rw [show assign 0 = 0 from rfl, show assign 1 = 0 from rfl, show assign 2 = 1 from rfl,
      hx0, hx1, hx2, hc0, hc1, hcu0, hcu1]; norm_num
  refine ⟨Digraph.isStronglyConnected_cycleFinThree, isLoopless_cycleFinThree, by decide,
    ⟨by decide, by decide⟩, hne0, hne1, ?_, ?_, hw0, hw1, hdist_lt⟩
  · rw [hu0, hc0]; norm_num
  · rw [hu1, hc1]; norm_num

/-- Literal `min`-consensus step when `\min_{v_i \in \mathcal{N}_j^- \cup \{v_j\}}` references
`m j` (subscript `j`) instead of `m i` (subscript `i`). -/
noncomputable def literalMinUpdate {V α : Type*} [Fintype V] [LinearOrder α]
    (G : Digraph V) (m : V → α) (j : V) : α :=
  (closedInNeighborFinset G j).inf' (closedInNeighborFinset_nonempty G j) (fun _ ↦ m j)
lemma literalMinUpdate_def {V α : Type*} [Fintype V] [LinearOrder α] (G : Digraph V) (m : V → α)
    (j : V) : literalMinUpdate G m j =
      (closedInNeighborFinset G j).inf' (closedInNeighborFinset_nonempty G j) (fun _ ↦ m j) := by
  rfl
@[simp] theorem literalMinUpdate_eq {V α : Type*} [Fintype V] [LinearOrder α] (G : Digraph V)
    (m : V → α) (j : V) : literalMinUpdate G m j = m j :=
  Finset.inf'_const (closedInNeighborFinset_nonempty G j) (m j)
@[simp] theorem literalMinUpdate_iterate {V α : Type*} [Fintype V] [LinearOrder α] (G : Digraph V)
    (μ : ℕ) (m₀ : V → α) : (literalMinUpdate G)^[μ] m₀ = m₀ := by
  induction μ with
  | zero => rfl
  | succ μ ih => rw [Function.iterate_succ_apply', ih]; ext j; exact literalMinUpdate_eq G m₀ j

/-- **Counterexample to literal `min`-consensus subscript `m_j`** on `Digraph.cycleFinThree`. -/
theorem alg2a_literal_min_subscript_counterexample :
    let m₀ : Fin 3 → ℤ := ![0, 1, 2]
    let D := Digraph.cycleFinThree.diam
    Digraph.cycleFinThree.IsStronglyConnected ∧ m₀ 0 ≠ m₀ 2 ∧
      ((literalMinUpdate Digraph.cycleFinThree)^[D] m₀ = m₀) ∧
      maxConsensusIter Digraph.cycleFinThree D m₀ 2 =
        (literalMinUpdate Digraph.cycleFinThree)^[D] m₀ 2 ∧
      minConsensusIter Digraph.cycleFinThree D m₀ 2 ≠
        maxConsensusIter Digraph.cycleFinThree D m₀ 2 := by
  intro m₀ D; have hSC := Digraph.isStronglyConnected_cycleFinThree
  have hmax : maxConsensusIter Digraph.cycleFinThree D m₀ 2 = 2 := by
    rw [maxConsensusIter_eq_sup_of_diam_le hSC le_rfl m₀ 2]
    refine le_antisymm ?_ (Finset.le_sup' m₀ (Finset.mem_univ 2))
    rw [Finset.sup'_le_iff]; intro i _; fin_cases i <;> decide
  have hmin : minConsensusIter Digraph.cycleFinThree D m₀ 2 = 0 := by
    rw [minConsensusIter_eq_inf_of_diam_le hSC le_rfl m₀ 2]
    refine le_antisymm (Finset.inf'_le m₀ (Finset.mem_univ 0)) ?_
    rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> decide
  have hlit := literalMinUpdate_iterate Digraph.cycleFinThree D m₀
  refine ⟨hSC, by decide, hlit, by rw [hlit, hmax]; rfl, by rw [hmin, hmax]; decide⟩

private def prematureStopTestY : Fin 3 → Fin 1 → ℤ := ![![0], ![-10], ![-10]]

private lemma prematureStop_step4_state (j : Fin 3) :
    (alg1Run Digraph.cycleFinThree cycleFinThreeTarget prematureStopTestY 4).zState j = 2 ∧
      (alg1Run Digraph.cycleFinThree cycleFinThreeTarget prematureStopTestY 4).yState j =
        ![-20] := by rw [alg1Run_def, alg1WeightedRun_eq_c3Comp]; revert j; decide

private lemma prematureStop_step4_buf :
    (alg1Run Digraph.cycleFinThree cycleFinThreeTarget prematureStopTestY 4).zBuf 0 = 1 ∧
      (alg1Run Digraph.cycleFinThree cycleFinThreeTarget prematureStopTestY 4).yBuf 0 = ![0] := by
  rw [alg1Run_def, alg1WeightedRun_eq_c3Comp]; decide

private lemma prematureStop_step7_full (j : Fin 3) :
    (alg1Run Digraph.cycleFinThree cycleFinThreeTarget prematureStopTestY 7).zState j =
        Fintype.card (Fin 3) ∧
      (alg1Run Digraph.cycleFinThree cycleFinThreeTarget prematureStopTestY 7).yState j =
        ∑ i : Fin 3, prematureStopTestY i := by
  rw [alg1Run_def, alg1WeightedRun_eq_c3Comp]; revert j; decide

/-- **Counterexample to premature stopping during transient mass accumulation** on
`Digraph.cycleFinThree`. -/
theorem alg2a_premature_stopping_counterexample :
    let y₀ : Fin 3 → Fin 1 → ℤ := ![![0], ![-10], ![-10]]
    let st := alg1Run Digraph.cycleFinThree cycleFinThreeTarget y₀ 4
    let D := Digraph.cycleFinThree.diam
    (∀ j : Fin 3, st.qState j 0 = -10) ∧
      (∀ j : Fin 3, vecMaxConsensusIter Digraph.cycleFinThree D st.qState j =
        vecMinConsensusIter Digraph.cycleFinThree D st.qState j) ∧
      st.zBuf 0 = 1 ∧ st.yBuf 0 = ![0] ∧ exactAverage y₀ 0 = -20 / 3 ∧ exactAverage y₀ 0 ≠ -10 ∧
      (∀ μ ≥ 7, ∀ j : Fin 3,
        (alg1Run Digraph.cycleFinThree cycleFinThreeTarget y₀ μ).qState j = exactAverage y₀) := by
  intro y₀ st D; have hy₀ : y₀ = prematureStopTestY := rfl
  have hSC := Digraph.isStronglyConnected_cycleFinThree
  have hq : ∀ j : Fin 3, st.qState j 0 = -10 := fun j ↦ by
    obtain ⟨hz, hy⟩ := prematureStop_step4_state j
    have hz' : st.zState j = 2 := by simpa [st, hy₀] using hz
    have hy' : st.yState j = ![-20] := by simpa [st, hy₀] using hy
    rw [QuantizedConsensusState.qState_apply, hz', hy']; norm_num
  have hqeq : ∀ i₁ i₂ : Fin 3, st.qState i₁ = st.qState i₂ := fun i₁ i₂ ↦ by
    ext a; have ha : a = 0 := Subsingleton.elim a 0; rw [ha, hq i₁, hq i₂]
  have hstop : ∀ j : Fin 3, vecMaxConsensusIter Digraph.cycleFinThree D st.qState j =
      vecMinConsensusIter Digraph.cycleFinThree D st.qState j :=
    fun j ↦ (vecMaxConsensusIter_eq_vecMinConsensusIter_iff hSC le_rfl st.qState j).mpr hqeq
  have hbuf1 : st.zBuf 0 = 1 := by simpa [st, hy₀] using prematureStop_step4_buf.1
  have hbuf2 : st.yBuf 0 = ![0] := by simpa [st, hy₀] using prematureStop_step4_buf.2
  have hav : exactAverage y₀ 0 = -20 / 3 := by
    simp [exactAverage_apply, y₀, Fin.sum_univ_three]; norm_num
  have hconv : ConvergesWithinSteps Digraph.cycleFinThree cycleFinThreeTarget y₀ 7 := by
    rw [hy₀]; exact convergesWithinSteps_of_full_mass_at Digraph.cycleFinThree cycleFinThreeTarget
      cycleFinThreeTarget_adj prematureStopTestY le_rfl
      (fun j ↦ (prematureStop_step7_full j).1) (fun j ↦ (prematureStop_step7_full j).2)
  rw [convergesWithinSteps_iff] at hconv; obtain ⟨S_t, hS7, hS⟩ := hconv
  exact ⟨hq, hstop, hbuf1, hbuf2, hav, by rw [hav]; norm_num, fun μ hμ j ↦ hS μ (hS7.trans hμ) j⟩

end SourceDiscrepancyCounterexamples

/-! ### Algorithm 2 Outer Loop, Monotone WCSS Descent, Termination, and Main Convergence -/

section Algorithm2OuterLoopAndTheorem2
variable {V : Type*} {k d : ℕ}

/-- One deterministic outer iteration of the distributed $k$-means update on observations `x` and
centroid tuple `c`. -/
noncomputable def alg2StepCentroids [Fintype V] [NeZero k] (x : V → EuclideanSpace ℝ (Fin d))
    (c : Fin k → EuclideanSpace ℝ (Fin d)) : Fin k → EuclideanSpace ℝ (Fin d) :=
  refinementCentroid (nearestClusterIndex x c) x c
lemma alg2StepCentroids_def [Fintype V] [NeZero k] (x : V → EuclideanSpace ℝ (Fin d))
    (c : Fin k → EuclideanSpace ℝ (Fin d)) :
    alg2StepCentroids x c = refinementCentroid (nearestClusterIndex x c) x c := by rfl

/-- The centroid tuple after `T : ℕ` outer iterations starting from `c₀`. -/
noncomputable def alg2IterCentroids [Fintype V] [NeZero k] (x : V → EuclideanSpace ℝ (Fin d))
    (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (T : ℕ) : Fin k → EuclideanSpace ℝ (Fin d) :=
  (alg2StepCentroids x)^[T] c₀
lemma alg2IterCentroids_def [Fintype V] [NeZero k] (x : V → EuclideanSpace ℝ (Fin d))
    (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    alg2IterCentroids x c₀ T = (alg2StepCentroids x)^[T] c₀ := by rfl
@[simp, grind =] theorem alg2IterCentroids_zero [Fintype V] [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) :
    alg2IterCentroids x c₀ 0 = c₀ := by rfl
@[simp] theorem alg2IterCentroids_succ [Fintype V] [NeZero k] (x : V → EuclideanSpace ℝ (Fin d))
    (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    alg2IterCentroids x c₀ (T + 1) = alg2StepCentroids x (alg2IterCentroids x c₀ T) :=
  Function.iterate_succ_apply' (alg2StepCentroids x) T c₀

/-- The nearest-centroid cluster assignment at outer iteration `T : ℕ`. -/
noncomputable def alg2IterAssign [Fintype V] [NeZero k] (x : V → EuclideanSpace ℝ (Fin d))
    (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (T : ℕ) : V → Fin k :=
  nearestClusterIndex x (alg2IterCentroids x c₀ T)
lemma alg2IterAssign_def [Fintype V] [NeZero k] (x : V → EuclideanSpace ℝ (Fin d))
    (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    alg2IterAssign x c₀ T = nearestClusterIndex x (alg2IterCentroids x c₀ T) := by rfl

theorem isNearestAssignment_alg2IterAssign [Fintype V] [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    IsNearestAssignment (alg2IterAssign x c₀ T) x (alg2IterCentroids x c₀ T) :=
  isNearestAssignment_nearestClusterIndex x (alg2IterCentroids x c₀ T)

theorem alg2IterCentroids_succ_eq_refinementCentroid [Fintype V] [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    alg2IterCentroids x c₀ (T + 1) =
      refinementCentroid (alg2IterAssign x c₀ T) x (alg2IterCentroids x c₀ T) := by
  rw [alg2IterCentroids_succ]; rfl

/-- Outer stopping condition:
`alg2IterCentroids x c₀ (T + 1) = alg2IterCentroids x c₀ T`. -/
def alg2StoppingCondition [Fintype V] [NeZero k] (x : V → EuclideanSpace ℝ (Fin d))
    (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (T : ℕ) : Prop :=
  alg2IterCentroids x c₀ (T + 1) = alg2IterCentroids x c₀ T
lemma alg2StoppingCondition_def [Fintype V] [NeZero k] (x : V → EuclideanSpace ℝ (Fin d))
    (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    alg2StoppingCondition x c₀ T = (alg2IterCentroids x c₀ (T + 1) = alg2IterCentroids x c₀ T) := by
  rfl
@[simp, grind =] theorem alg2StoppingCondition_iff [Fintype V] [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    alg2StoppingCondition x c₀ T ↔ alg2IterCentroids x c₀ (T + 1) = alg2IterCentroids x c₀ T := by
  rfl

/-- Distributed local termination flag `flag_j ∈ {0, 1}` evaluated at node `j : V` from
denominator and state-fraction snapshots `(zSnap, qSnap)` at outer round `t`. -/
noncomputable def alg2NodeFlag [Fintype V] [NeZero k] (G : Digraph V) (D' : ℕ)
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (zSnap : Fin k → V → ℤ) (qSnap : Fin k → V → Fin d → ℝ) (j : V) : ℕ := by
  classical
  let assign := alg2IterAssign x c₀ t
  let cNew := alg2LocalCentroid G D' assign qSnap (alg2IterCentroids x c₀ t) j
  exact if alg2aDistributedStoppingHolds G D' assign zSnap qSnap j ∧
      cNew = alg2IterCentroids x c₀ t then 1 else 0
lemma alg2NodeFlag_def [Fintype V] [NeZero k] (G : Digraph V) (D' : ℕ)
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (zSnap : Fin k → V → ℤ) (qSnap : Fin k → V → Fin d → ℝ) (j : V) :
    alg2NodeFlag G D' x c₀ t zSnap qSnap j = by
      classical
      let assign := alg2IterAssign x c₀ t
      let cNew := alg2LocalCentroid G D' assign qSnap (alg2IterCentroids x c₀ t) j
      exact if alg2aDistributedStoppingHolds G D' assign zSnap qSnap j ∧
          cNew = alg2IterCentroids x c₀ t then 1 else 0 := by rfl

@[simp] theorem alg2NodeFlag_eq_one_iff [Fintype V] [NeZero k] (G : Digraph V) (D' : ℕ)
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (zSnap : Fin k → V → ℤ) (qSnap : Fin k → V → Fin d → ℝ) (j : V) :
    alg2NodeFlag G D' x c₀ t zSnap qSnap j = 1 ↔
      alg2aDistributedStoppingHolds G D' (alg2IterAssign x c₀ t) zSnap qSnap j ∧
        alg2LocalCentroid G D' (alg2IterAssign x c₀ t) qSnap
          (alg2IterCentroids x c₀ t) j = alg2IterCentroids x c₀ t := by
  classical
  rw [alg2NodeFlag_def]; dsimp only; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

theorem alg2NodeFlag_eq_zero_of_ne_one [Fintype V] [NeZero k] (G : Digraph V) (D' : ℕ)
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (zSnap : Fin k → V → ℤ) (qSnap : Fin k → V → Fin d → ℝ) (j : V)
    (h : alg2NodeFlag G D' x c₀ t zSnap qSnap j ≠ 1) :
    alg2NodeFlag G D' x c₀ t zSnap qSnap j = 0 := by
  classical
  rw [alg2NodeFlag_def] at h ⊢; dsimp only at h ⊢; split_ifs at h ⊢ with hc
  · exact absurd rfl h
  · rfl

theorem alg2NodeFlag_eq_one_iff_of_consensus [Fintype V] [DecidableEq V] [NeZero k]
    {G : Digraph V} (hSC : G.IsStronglyConnected) (rr : V → ℕ → V)
    (xℤ : V → Fin d → ℤ) (c₀ : Fin k → EuclideanSpace ℝ (Fin d))
    {D' t μ' : ℕ} (hD : IsDiameterBound G D')
    (hCons : ∀ cl : Fin k,
      (clusterMemberFinset
          (alg2IterAssign (fun i ↦ quantizedToEuclidean (xℤ i)) c₀ t) cl).Nonempty →
        ∀ i : V,
          0 < (alg2aClusterRun G rr (alg2IterAssign (fun i ↦ quantizedToEuclidean (xℤ i)) c₀ t)
                xℤ cl μ').zState i ∧
            (alg2aClusterRun G rr (alg2IterAssign (fun i ↦ quantizedToEuclidean (xℤ i)) c₀ t)
                xℤ cl μ').qState i =
              exactWeightedAverage
                (clusterInitialY (alg2IterAssign (fun i ↦ quantizedToEuclidean (xℤ i)) c₀ t)
                  xℤ cl)
                (clusterInitialZ (alg2IterAssign (fun i ↦ quantizedToEuclidean (xℤ i)) c₀ t) cl))
    (j : V) :
    let x := fun i ↦ quantizedToEuclidean (xℤ i)
    let assign := alg2IterAssign x c₀ t
    alg2NodeFlag G D' x c₀ t
        (fun cl i ↦ (alg2aClusterRun G rr assign xℤ cl μ').zState i)
        (fun cl i ↦ (alg2aClusterRun G rr assign xℤ cl μ').qState i) j = 1 ↔
      alg2StoppingCondition x c₀ t := by
  intro x assign
  have hStopDist :=
    (alg2a_output_eq_refinementCentroid hSC rr assign xℤ (alg2IterCentroids x c₀ t) hD hCons).1 j
  have hLoc :=
    alg2LocalCentroid_eq_refinementCentroid hSC rr assign xℤ (alg2IterCentroids x c₀ t) hD hCons j
  rw [alg2NodeFlag_eq_one_iff, hLoc, ← alg2IterCentroids_succ_eq_refinementCentroid,
    alg2StoppingCondition_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hStopDist, h⟩⟩

theorem alg2IterCentroids_eq_of_alg2StoppingCondition [Fintype V] [NeZero k]
    {x : V → EuclideanSpace ℝ (Fin d)} {c₀ : Fin k → EuclideanSpace ℝ (Fin d)}
    {T : ℕ} (hStop : alg2StoppingCondition x c₀ T) {t : ℕ} (ht : T ≤ t) :
    alg2IterCentroids x c₀ t = alg2IterCentroids x c₀ T := by
  induction ht with
  | refl => rfl
  | @step m _ ih => rw [alg2IterCentroids_succ, ih, ← alg2IterCentroids_succ]; exact hStop

theorem distanceObjective_alg2Iter_succ_le [Fintype V] [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    distanceObjective (alg2IterAssign x c₀ (T + 1)) x (alg2IterCentroids x c₀ (T + 1)) ≤
      distanceObjective (alg2IterAssign x c₀ T) x (alg2IterCentroids x c₀ T) := by
  have h1 := distanceObjective_nearestAssignment_le
    (isNearestAssignment_alg2IterAssign x c₀ (T + 1)) (alg2IterAssign x c₀ T)
  have h2 : distanceObjective (alg2IterAssign x c₀ T) x (alg2IterCentroids x c₀ (T + 1)) ≤
      distanceObjective (alg2IterAssign x c₀ T) x (alg2IterCentroids x c₀ T) := by
    rw [alg2IterCentroids_succ_eq_refinementCentroid]
    exact distanceObjective_refinementCentroid_le (alg2IterAssign x c₀ T) x
      (alg2IterCentroids x c₀ T) (alg2IterCentroids x c₀ T)
  exact h1.trans h2

theorem distanceObjective_alg2Iter_antitone [Fintype V] [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) :
    Antitone (fun T ↦ distanceObjective (alg2IterAssign x c₀ T) x (alg2IterCentroids x c₀ T)) :=
  antitone_nat_of_succ_le (distanceObjective_alg2Iter_succ_le x c₀)

theorem alg2StoppingCondition_iff_distanceObjective_eq [Fintype V] [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    alg2StoppingCondition x c₀ T ↔
      distanceObjective (alg2IterAssign x c₀ T) x (alg2IterCentroids x c₀ (T + 1)) =
        distanceObjective (alg2IterAssign x c₀ T) x (alg2IterCentroids x c₀ T) := by
  rw [alg2StoppingCondition_iff, alg2IterCentroids_succ_eq_refinementCentroid,
    ← distanceObjective_eq_refinementCentroid_iff (alg2IterAssign x c₀ T) x
      (alg2IterCentroids x c₀ T), eq_comm]

/-- **Unconditional finite-time termination of the outer loop**: there exists
`T ≤ k ^ Fintype.card V` satisfying `alg2StoppingCondition x c₀ T`. -/
theorem exists_alg2StoppingCondition_le_card_pow [Fintype V] [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) :
    ∃ T ≤ k ^ Fintype.card V, alg2StoppingCondition x c₀ T := by
  classical
  let N := Fintype.card (V → Fin k)
  have hlt : Fintype.card (V → Fin k) < Fintype.card (Fin (N + 1)) := by simp [N]
  obtain ⟨i, j, hij, hEq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (N + 1) ↦ alg2IterAssign x c₀ t.1) hlt
  have hpair : ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ t₂ ≤ N ∧ alg2IterAssign x c₀ t₁ = alg2IterAssign x c₀ t₂ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
    · exact ⟨i.1, j.1, hlt', Nat.lt_succ_iff.mp j.2, hEq⟩
    · exact ⟨j.1, i.1, hgt', Nat.lt_succ_iff.mp i.2, hEq.symm⟩
  obtain ⟨t₁, t₂, ht₁₂, ht₂N, haEq⟩ := hpair
  let a := alg2IterAssign x c₀ t₁; let c₁ := alg2IterCentroids x c₀ t₁
  let c₁' := alg2IterCentroids x c₀ (t₁ + 1); let c₂ := alg2IterCentroids x c₀ t₂
  let c₂' := alg2IterCentroids x c₀ (t₂ + 1)
  have hc₁' : c₁' = refinementCentroid a x c₁ :=
    alg2IterCentroids_succ_eq_refinementCentroid x c₀ t₁
  have hc₂' : c₂' = refinementCentroid a x c₂ := by
    dsimp [c₂', a]; rw [alg2IterCentroids_succ_eq_refinementCentroid, haEq]
  have hle1 : distanceObjective a x c₁' ≤ distanceObjective a x c₂ := by
    rw [hc₁']; exact distanceObjective_refinementCentroid_le a x c₁ c₂
  have hle2 : distanceObjective a x c₂ ≤
      distanceObjective (alg2IterAssign x c₀ (t₁ + 1)) x c₁' := by
    change distanceObjective a x (alg2IterCentroids x c₀ t₂) ≤ _
    rw [show a = alg2IterAssign x c₀ t₂ from haEq]
    exact distanceObjective_alg2Iter_antitone x c₀ (Nat.succ_le_of_lt ht₁₂)
  have hle3 := distanceObjective_nearestAssignment_le
    (isNearestAssignment_alg2IterAssign x c₀ (t₁ + 1)) a
  have hEq12 : distanceObjective a x c₁' = distanceObjective a x c₂ :=
    le_antisymm hle1 (hle2.trans hle3)
  have hle_c₂' : distanceObjective a x c₂' ≤ distanceObjective a x c₂ := by
    rw [hc₂']; exact distanceObjective_refinementCentroid_le a x c₂ c₂
  have hle_c₁' : distanceObjective a x c₁' ≤ distanceObjective a x c₂' := by
    rw [hc₁']; exact distanceObjective_refinementCentroid_le a x c₁ c₂'
  have hEq₂ : distanceObjective a x c₂' = distanceObjective a x c₂ :=
    le_antisymm hle_c₂' (hEq12 ▸ hle_c₁')
  have hStop₂ : alg2StoppingCondition x c₀ t₂ := by
    rw [alg2StoppingCondition_iff_distanceObjective_eq]
    change distanceObjective (alg2IterAssign x c₀ t₂) x c₂' =
      distanceObjective (alg2IterAssign x c₀ t₂) x c₂
    rw [← haEq]; exact hEq₂
  exact ⟨t₂, by simpa [N, Fintype.card_fun, Fintype.card_fin] using ht₂N, hStop₂⟩

theorem exists_alg2StoppingCondition [Fintype V] [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) :
    ∃ T : ℕ, alg2StoppingCondition x c₀ T :=
  let ⟨T, _, hT⟩ := exists_alg2StoppingCondition_le_card_pow x c₀; ⟨T, hT⟩

/-- Canonical minimal outer-loop termination step `T` at which `alg2StoppingCondition x c₀ T`
first holds. -/
noncomputable def alg2FirstStopStep [Fintype V] [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) : ℕ := by
  classical exact Nat.find (exists_alg2StoppingCondition x c₀)
lemma alg2FirstStopStep_def [Fintype V] [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) :
    alg2FirstStopStep x c₀ = by
      classical exact Nat.find (exists_alg2StoppingCondition x c₀) := by rfl

theorem alg2StoppingCondition_alg2FirstStopStep [Fintype V] [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) :
    alg2StoppingCondition x c₀ (alg2FirstStopStep x c₀) := by
  classical rw [alg2FirstStopStep_def]; exact Nat.find_spec (exists_alg2StoppingCondition x c₀)

theorem alg2FirstStopStep_le_of_alg2StoppingCondition [Fintype V] [NeZero k]
    {x : V → EuclideanSpace ℝ (Fin d)} {c₀ : Fin k → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (h : alg2StoppingCondition x c₀ t) : alg2FirstStopStep x c₀ ≤ t := by
  classical rw [alg2FirstStopStep_def]; exact Nat.find_min' (exists_alg2StoppingCondition x c₀) h

theorem alg2FirstStopStep_le_card_pow [Fintype V] [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) :
    alg2FirstStopStep x c₀ ≤ k ^ Fintype.card V := by
  obtain ⟨T, hTle, hT⟩ := exists_alg2StoppingCondition_le_card_pow x c₀
  exact (alg2FirstStopStep_le_of_alg2StoppingCondition hT).trans hTle

theorem not_alg2StoppingCondition_of_lt_alg2FirstStopStep [Fintype V] [NeZero k]
    {x : V → EuclideanSpace ℝ (Fin d)} {c₀ : Fin k → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (ht : t < alg2FirstStopStep x c₀) : ¬ alg2StoppingCondition x c₀ t :=
  fun h ↦ not_le_of_gt ht (alg2FirstStopStep_le_of_alg2StoppingCondition h)

/-- Canonical minimal inner consensus step count `S_t` at outer round `t : ℕ` after which all
nonempty parallel cluster runs hold positive denominators and exact weighted quantized consensus
across all nodes. -/
noncomputable def alg2RoundConsensusSteps [Fintype V] [DecidableEq V] [NeZero k]
    (G : Digraph V) (rr : V → ℕ → V) (xℤ : V → Fin d → ℤ)
    (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℕ := by
  classical
  let assign := alg2IterAssign (fun j ↦ quantizedToEuclidean (xℤ j)) c₀ t
  exact if h : ∃ S : ℕ, ∀ μ' ≥ S, ∀ (cl : Fin k), (clusterMemberFinset assign cl).Nonempty →
      ∀ j : V,
        0 < (alg2aClusterRun G rr assign xℤ cl μ').zState j ∧
          (alg2aClusterRun G rr assign xℤ cl μ').qState j =
            exactWeightedAverage (clusterInitialY assign xℤ cl) (clusterInitialZ assign cl)
    then Nat.find h else 0
lemma alg2RoundConsensusSteps_def [Fintype V] [DecidableEq V] [NeZero k]
    (G : Digraph V) (rr : V → ℕ → V) (xℤ : V → Fin d → ℤ)
    (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    alg2RoundConsensusSteps G rr xℤ c₀ t = by
      classical
      let assign := alg2IterAssign (fun j ↦ quantizedToEuclidean (xℤ j)) c₀ t
      exact if h : ∃ S : ℕ, ∀ μ' ≥ S, ∀ (cl : Fin k), (clusterMemberFinset assign cl).Nonempty →
          ∀ j : V,
            0 < (alg2aClusterRun G rr assign xℤ cl μ').zState j ∧
              (alg2aClusterRun G rr assign xℤ cl μ').qState j =
                exactWeightedAverage (clusterInitialY assign xℤ cl) (clusterInitialZ assign cl)
        then Nat.find h else 0 := by rfl

theorem alg2RoundConsensusSteps_spec [Fintype V] [DecidableEq V] [Nontrivial V] [NeZero k]
    {G : Digraph V} (hSC : G.IsStronglyConnected) (P : RoundRobinOrder G)
    (xℤ : V → Fin d → ℤ) (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    {μ' : ℕ} (hμ' : alg2RoundConsensusSteps G P.target xℤ c₀ t ≤ μ') (cl : Fin k)
    (hne : (clusterMemberFinset
      (alg2IterAssign (fun i ↦ quantizedToEuclidean (xℤ i)) c₀ t) cl).Nonempty)
    (j : V) :
    let assign := alg2IterAssign (fun i ↦ quantizedToEuclidean (xℤ i)) c₀ t
    0 < (alg2aClusterRun G P.target assign xℤ cl μ').zState j ∧
      (alg2aClusterRun G P.target assign xℤ cl μ').qState j =
        exactWeightedAverage (clusterInitialY assign xℤ cl) (clusterInitialZ assign cl) := by
  classical
  intro assign; have hex := exists_alg2a_allClusters_converge hSC P assign xℤ
  have hfind : Nat.find hex ≤ μ' := by simpa [alg2RoundConsensusSteps_def, assign, hex] using hμ'
  exact Nat.find_spec hex μ' hfind cl hne j

theorem alg2RoundConsensusSteps_le [Fintype V] [DecidableEq V] [NeZero k]
    (G : Digraph V) (rr : V → ℕ → V) (xℤ : V → Fin d → ℤ)
    (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) (t S : ℕ)
    (hS : ∀ μ' ≥ S, ∀ (cl : Fin k),
      (clusterMemberFinset
        (alg2IterAssign (fun i ↦ quantizedToEuclidean (xℤ i)) c₀ t) cl).Nonempty →
      ∀ j : V,
        let assign := alg2IterAssign (fun i ↦ quantizedToEuclidean (xℤ i)) c₀ t
        0 < (alg2aClusterRun G rr assign xℤ cl μ').zState j ∧
          (alg2aClusterRun G rr assign xℤ cl μ').qState j =
            exactWeightedAverage (clusterInitialY assign xℤ cl) (clusterInitialZ assign cl)) :
    alg2RoundConsensusSteps G rr xℤ c₀ t ≤ S := by
  classical
  have hex : ∃ S₀ : ℕ, ∀ μ' ≥ S₀, ∀ (cl : Fin k),
      (clusterMemberFinset
        (alg2IterAssign (fun i ↦ quantizedToEuclidean (xℤ i)) c₀ t) cl).Nonempty →
      ∀ j : V,
        let assign := alg2IterAssign (fun i ↦ quantizedToEuclidean (xℤ i)) c₀ t
        0 < (alg2aClusterRun G rr assign xℤ cl μ').zState j ∧
          (alg2aClusterRun G rr assign xℤ cl μ').qState j =
            exactWeightedAverage (clusterInitialY assign xℤ cl) (clusterInitialZ assign cl) :=
    ⟨S, hS⟩
  rw [alg2RoundConsensusSteps_def]; simp only [hex, ↓reduceDIte]; exact Nat.find_min' hex hS

/-- Summing `D + S_t t` across `R` outer rounds where `S_t t ≤ B` for every `t < R` is bounded
above by `R * (D + B)`. -/
theorem totalSteps_le_mul_of_round_bound {D R B : ℕ} {S_t : ℕ → ℕ} (hS : ∀ t < R, S_t t ≤ B) :
    ∑ t ∈ Finset.range R, (D + S_t t) ≤ R * (D + B) := by
  calc
    ∑ t ∈ Finset.range R, (D + S_t t) ≤ ∑ _t ∈ Finset.range R, (D + B) :=
      Finset.sum_le_sum fun t ht ↦ Nat.add_le_add_left (hS t (Finset.mem_range.mp ht)) D
    _ = R * (D + B) := by simp [Finset.sum_const]

/-- **Repaired Theorem 2 under Assumption 1 (`IsDiameterBound G D'`)**: on any finite strongly
connected digraph `G` with predetermined round-robin schedule `P`, diameter upper bound
`D' ≥ G.diam` (`IsDiameterBound G D'`), quantized observations `xℤ : V → Fin d → ℤ`, cluster count
`k < Fintype.card V` (`0 < k`), and initial centroids `c₀`, Algorithm 2 terminates at canonical
outer step `T = alg2FirstStopStep x c₀ ≤ k ^ Fintype.card V`
(`∀ t < T, ¬ alg2StoppingCondition x c₀ t`), with simultaneous `D'`-step distributed stopping,
exact guarded local centroid updates, local flag transition `0 → 1` at step `T`, total
communication step bounds `T * (D' + S_max)` across centroid-updating rounds (and
`(T + 1) * (D' + S_max')` including stopping verification), and a locally optimal solution
`(r, cFinal)` to Problem **P1**. -/
theorem thm_cluster_convergence_of_diamBound [Fintype V] [DecidableEq V] {G : Digraph V}
    (hSC : G.IsStronglyConnected) (P : RoundRobinOrder G) (xℤ : V → Fin d → ℤ) [NeZero k]
    (hk : k < Fintype.card V) (c₀ : Fin k → EuclideanSpace ℝ (Fin d))
    {D' : ℕ} (hD : IsDiameterBound G D') :
    let x := fun j ↦ quantizedToEuclidean (xℤ j)
    let T := alg2FirstStopStep x c₀
    let S_t := alg2RoundConsensusSteps G P.target xℤ c₀
    let assignT := alg2IterAssign x c₀ T
    let r := associationMatrixOfAssign assignT
    let cFinal := alg2IterCentroids x c₀ T
    IsAdmissibleClusterCount V k ∧ 1 ≤ D' ∧ T ≤ k ^ Fintype.card V ∧
      alg2StoppingCondition x c₀ T ∧ (∀ t < T, ¬ alg2StoppingCondition x c₀ t) ∧
      (∑ t ∈ Finset.range T, (D' + S_t t) ≤ T * (D' + (Finset.range T).sup S_t) ∧
        ∑ t ∈ Finset.range (T + 1), (D' + S_t t) ≤
          (T + 1) * (D' + (Finset.range (T + 1)).sup S_t)) ∧
      (∀ (t μ' : ℕ), S_t t ≤ μ' →
        let assign_t := alg2IterAssign x c₀ t
        let zSnap := fun cl i ↦ (alg2aClusterRun G P.target assign_t xℤ cl μ').zState i
        let qSnap := fun cl i ↦ (alg2aClusterRun G P.target assign_t xℤ cl μ').qState i
        (∀ j : V, alg2aDistributedStoppingHolds G D' assign_t zSnap qSnap j) ∧
          (∀ j : V, alg2LocalCentroid G D' assign_t qSnap
            (alg2IterCentroids x c₀ t) j = alg2IterCentroids x c₀ (t + 1)) ∧
          (∀ (cl : Fin k), (clusterMemberFinset assign_t cl).Nonempty → ∀ j : V,
            0 < zSnap cl j ∧ WithLp.toLp 2 (qSnap cl j) = alg2IterCentroids x c₀ (t + 1) cl) ∧
          (t < T → ∀ j : V, alg2NodeFlag G D' x c₀ t zSnap qSnap j = 0) ∧
          (t = T → ∀ j : V, alg2NodeFlag G D' x c₀ t zSnap qSnap j = 1)) ∧
      IsLocallyOptimalKMeansSolution r x cFinal ∧
      (∀ (cl : Fin k), (clusterMemberFinset assignT cl).Nonempty → ∀ a : Fin d,
        cFinal cl a = exactWeightedAverage (clusterInitialY assignT xℤ cl)
          (clusterInitialZ assignT cl) a) := by
  intro x T S_t assignT r cFinal
  have : Nontrivial V :=
    Fintype.one_lt_card_iff_nontrivial.mp (lt_of_le_of_lt (Nat.succ_le_of_lt (NeZero.pos k)) hk)
  have hStop : alg2StoppingCondition x c₀ T := alg2StoppingCondition_alg2FirstStopStep x c₀
  have hNotBefore : ∀ t < T, ¬ alg2StoppingCondition x c₀ t :=
    fun _ ht ↦ not_alg2StoppingCondition_of_lt_alg2FirstStopStep ht
  have hSumT := totalSteps_le_mul_of_round_bound (D := D') (R := T) (S_t := S_t)
    fun t ht ↦ Finset.le_sup (Finset.mem_range.mpr ht)
  have hSumT1 := totalSteps_le_mul_of_round_bound (D := D') (R := T + 1) (S_t := S_t)
    fun t ht ↦ Finset.le_sup (Finset.mem_range.mpr ht)
  have hRound : ∀ (t μ' : ℕ), S_t t ≤ μ' →
      let assign_t := alg2IterAssign x c₀ t
      let zSnap := fun cl i ↦ (alg2aClusterRun G P.target assign_t xℤ cl μ').zState i
      let qSnap := fun cl i ↦ (alg2aClusterRun G P.target assign_t xℤ cl μ').qState i
      (∀ j : V, alg2aDistributedStoppingHolds G D' assign_t zSnap qSnap j) ∧
        (∀ j : V, alg2LocalCentroid G D' assign_t qSnap
          (alg2IterCentroids x c₀ t) j = alg2IterCentroids x c₀ (t + 1)) ∧
        (∀ (cl : Fin k), (clusterMemberFinset assign_t cl).Nonempty → ∀ j : V,
          0 < zSnap cl j ∧ WithLp.toLp 2 (qSnap cl j) = alg2IterCentroids x c₀ (t + 1) cl) ∧
        (t < T → ∀ j : V, alg2NodeFlag G D' x c₀ t zSnap qSnap j = 0) ∧
        (t = T → ∀ j : V, alg2NodeFlag G D' x c₀ t zSnap qSnap j = 1) := by
    intro t μ' hμ' assign_t zSnap qSnap
    have hCons : ∀ cl : Fin k, (clusterMemberFinset assign_t cl).Nonempty → ∀ i : V,
        0 < (alg2aClusterRun G P.target assign_t xℤ cl μ').zState i ∧
          (alg2aClusterRun G P.target assign_t xℤ cl μ').qState i =
            exactWeightedAverage (clusterInitialY assign_t xℤ cl)
              (clusterInitialZ assign_t cl) :=
      fun cl hne i ↦ alg2RoundConsensusSteps_spec hSC P xℤ c₀ t hμ' cl hne i
    obtain ⟨hStopDist, hRec⟩ := alg2a_output_eq_refinementCentroid hSC P.target
      assign_t xℤ (alg2IterCentroids x c₀ t) hD hCons
    have hLoc : ∀ j : V, alg2LocalCentroid G D' assign_t qSnap
        (alg2IterCentroids x c₀ t) j = alg2IterCentroids x c₀ (t + 1) := fun j ↦ by
      rw [alg2IterCentroids_succ_eq_refinementCentroid]
      exact alg2LocalCentroid_eq_refinementCentroid hSC P.target assign_t xℤ
        (alg2IterCentroids x c₀ t) hD hCons j
    have hFlagIff := alg2NodeFlag_eq_one_iff_of_consensus hSC P.target xℤ c₀ hD hCons
    refine ⟨hStopDist, hLoc, fun cl hne j ↦ ?_, fun ht j ↦ ?_,
      fun ht j ↦ (hFlagIff j).mpr (ht ▸ hStop)⟩
    · rw [alg2IterCentroids_succ_eq_refinementCentroid]
      exact ⟨(hCons cl hne j).1, hRec cl hne j⟩
    · exact alg2NodeFlag_eq_zero_of_ne_one G D' x c₀ t zSnap qSnap j
        (mt (hFlagIff j).mp (hNotBefore t ht))
  have hFix : refinementCentroid assignT x cFinal = cFinal := by
    rw [← alg2IterCentroids_succ_eq_refinementCentroid]; exact hStop
  exact ⟨⟨NeZero.pos k, hk⟩, (diam_pos_of_isStronglyConnected hSC).trans hD,
    alg2FirstStopStep_le_card_pow x c₀, hStop, hNotBefore, ⟨hSumT, hSumT1⟩, hRound,
    isLocallyOptimalKMeansSolution_of_fixedPoint (isNearestAssignment_alg2IterAssign x c₀ T) hFix,
    fun cl hne a ↦ by
      rw [← hFix]
      exact (exactWeightedAverage_clusterInitial_eq_refinementCentroid assignT xℤ cFinal hne
        a).symm⟩

/-- **Repaired Theorem 2 — Unconditional finite-time convergence of distributed quantized
$k$-means**: specialization of `thm_cluster_convergence_of_diamBound` to the exact network
diameter `D' = G.diam`. -/
theorem thm_cluster_convergence [Fintype V] [DecidableEq V] {G : Digraph V}
    (hSC : G.IsStronglyConnected) (P : RoundRobinOrder G) (xℤ : V → Fin d → ℤ) [NeZero k]
    (hk : k < Fintype.card V) (c₀ : Fin k → EuclideanSpace ℝ (Fin d)) :
    let x := fun j ↦ quantizedToEuclidean (xℤ j)
    let T := alg2FirstStopStep x c₀
    let S_t := alg2RoundConsensusSteps G P.target xℤ c₀
    let assignT := alg2IterAssign x c₀ T
    let r := associationMatrixOfAssign assignT
    let cFinal := alg2IterCentroids x c₀ T
    IsAdmissibleClusterCount V k ∧ 1 ≤ G.diam ∧ T ≤ k ^ Fintype.card V ∧
      alg2StoppingCondition x c₀ T ∧ (∀ t < T, ¬ alg2StoppingCondition x c₀ t) ∧
      (∑ t ∈ Finset.range T, (G.diam + S_t t) ≤ T * (G.diam + (Finset.range T).sup S_t) ∧
        ∑ t ∈ Finset.range (T + 1), (G.diam + S_t t) ≤
          (T + 1) * (G.diam + (Finset.range (T + 1)).sup S_t)) ∧
      (∀ (t μ' : ℕ), S_t t ≤ μ' →
        let assign_t := alg2IterAssign x c₀ t
        let zSnap := fun cl i ↦ (alg2aClusterRun G P.target assign_t xℤ cl μ').zState i
        let qSnap := fun cl i ↦ (alg2aClusterRun G P.target assign_t xℤ cl μ').qState i
        (∀ j : V, alg2aDistributedStoppingHolds G G.diam assign_t zSnap qSnap j) ∧
          (∀ j : V, alg2LocalCentroid G G.diam assign_t qSnap
            (alg2IterCentroids x c₀ t) j = alg2IterCentroids x c₀ (t + 1)) ∧
          (∀ (cl : Fin k), (clusterMemberFinset assign_t cl).Nonempty → ∀ j : V,
            0 < zSnap cl j ∧ WithLp.toLp 2 (qSnap cl j) = alg2IterCentroids x c₀ (t + 1) cl) ∧
          (t < T → ∀ j : V, alg2NodeFlag G G.diam x c₀ t zSnap qSnap j = 0) ∧
          (t = T → ∀ j : V, alg2NodeFlag G G.diam x c₀ t zSnap qSnap j = 1)) ∧
      IsLocallyOptimalKMeansSolution r x cFinal ∧
      (∀ (cl : Fin k), (clusterMemberFinset assignT cl).Nonempty → ∀ a : Fin d,
        cFinal cl a = exactWeightedAverage (clusterInitialY assignT xℤ cl)
          (clusterInitialZ assignT cl) a) :=
  thm_cluster_convergence_of_diamBound hSC P xℤ hk c₀ (le_rfl : IsDiameterBound G G.diam)

end Algorithm2OuterLoopAndTheorem2

/-! ### Section VI Intended-Domain Joint Non-Vacuity & Simulation Witness -/

section SimulationWitness

private def simXℤ : Fin 3 → Fin 2 → ℤ := ![![0, 0], ![2, 0], ![10, 10]]
private def simAssign₀ : Fin 3 → Fin 2 := ![0, 0, 1]
private def simInitY (cl : Fin 2) (i : Fin 3) : Fin 2 → ℤ :=
  if simAssign₀ i = cl then simXℤ i else 0
private def simInitZ (cl : Fin 2) (i : Fin 3) : ℤ := if simAssign₀ i = cl then 1 else 0

private lemma cycleFinThreeOrder_target_eq : cycleFinThreeOrder.target = cycleFinThreeTarget := by
  ext j tr; simp

private lemma sim_alg2a_step5_comp (cl : Fin 2) (j : Fin 3) :
    (c3StepComp^[5] (c3WeightedInitComp (simInitY cl) (simInitZ cl))).zState j =
        ∑ i : Fin 3, simInitZ cl i ∧
      (c3StepComp^[5] (c3WeightedInitComp (simInitY cl) (simInitZ cl))).yState j =
        ∑ i : Fin 3, if 0 < simInitZ cl i then simInitY cl i else 0 := by
  fin_cases cl <;> revert j <;> decide

private lemma sim_alg2a_step5 (cl : Fin 2) (j : Fin 3) :
    (alg2aClusterRun Digraph.cycleFinThree cycleFinThreeTarget simAssign₀ simXℤ cl 5).zState j =
        ∑ i : Fin 3, clusterInitialZ simAssign₀ cl i ∧
      (alg2aClusterRun Digraph.cycleFinThree cycleFinThreeTarget simAssign₀ simXℤ cl 5).yState j =
        ∑ i : Fin 3, if 0 < clusterInitialZ simAssign₀ cl i
          then clusterInitialY simAssign₀ simXℤ cl i else 0 := by
  have hy : clusterInitialY simAssign₀ simXℤ cl = simInitY cl := by ext i a; simp [simInitY]
  have hz : clusterInitialZ simAssign₀ cl = simInitZ cl := by ext i; simp [simInitZ]
  rw [alg2aClusterRun_def, alg1WeightedRun_eq_c3Comp, hy, hz]; exact sim_alg2a_step5_comp cl j

private lemma ite_pos_clusterInitialZ_clusterInitialY {V : Type*} {k d : ℕ} (assign : V → Fin k)
    (xℤ : V → Fin d → ℤ) (cl : Fin k) (i : V) :
    (if 0 < clusterInitialZ assign cl i then clusterInitialY assign xℤ cl i else 0) =
      clusterInitialY assign xℤ cl i := by
  by_cases h : assign i = cl <;> simp [clusterInitialZ_apply, clusterInitialY_apply, h]

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact .inl rfl; exact .inr rfl]

private lemma fin_three_eq (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j <;> [exact .inl rfl; exact .inr (.inl rfl); exact .inr (.inr rfl)]

private lemma sim_norm_sq_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma sim_nearest_assign_eq (c : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (hc0 : c 0 = WithLp.toLp 2 ![0, 0] ∨ c 0 = WithLp.toLp 2 ![1, 0])
    (hc1 : c 1 = WithLp.toLp 2 ![10, 10]) :
    nearestClusterIndex (fun j ↦ quantizedToEuclidean (simXℤ j)) c = simAssign₀ := by
  let x := fun j ↦ quantizedToEuclidean (simXℤ j)
  have hnear := (isNearestAssignment_iff _ _ _).mp (isNearestAssignment_nearestClusterIndex x c)
  refine funext fun j ↦ ?_
  rcases fin_two_eq_zero_or_one (nearestClusterIndex x c j) with h | h <;>
    rcases fin_three_eq j with rfl | rfl | rfl
  · exact h
  · exact h
  · have hle := hnear 2 1; rw [h, hc1] at hle
    rcases hc0 with h0' | h0' <;>
      · rw [h0'] at hle; simp only [sim_norm_sq_eq, x, simXℤ] at hle; norm_num at hle
  · have hle := hnear 0 0; rw [h, hc1] at hle
    rcases hc0 with h0' | h0' <;>
      · rw [h0'] at hle; simp only [sim_norm_sq_eq, x, simXℤ] at hle; norm_num at hle
  · have hle := hnear 1 0; rw [h, hc1] at hle
    rcases hc0 with h0' | h0' <;>
      · rw [h0'] at hle; simp only [sim_norm_sq_eq, x, simXℤ] at hle; norm_num at hle
  · exact h

private lemma sim_refinement_eq (cOld : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    refinementCentroid simAssign₀ (fun j ↦ quantizedToEuclidean (simXℤ j)) cOld 0 =
        WithLp.toLp 2 ![1, 0] ∧
      refinementCentroid simAssign₀ (fun j ↦ quantizedToEuclidean (simXℤ j)) cOld 1 =
        WithLp.toLp 2 ![10, 10] := by
  have hmem0 : (clusterMemberFinset simAssign₀ 0).Nonempty :=
    ⟨0, (mem_clusterMemberFinset_iff).mpr rfl⟩
  have hmem1 : (clusterMemberFinset simAssign₀ 1).Nonempty :=
    ⟨2, (mem_clusterMemberFinset_iff).mpr rfl⟩
  have hset0 : clusterMemberFinset simAssign₀ 0 = {0, 1} := by
    ext j; fin_cases j <;> simp [mem_clusterMemberFinset_iff, simAssign₀]
  have hset1 : clusterMemberFinset simAssign₀ 1 = {2} := by
    ext j; fin_cases j <;> simp [mem_clusterMemberFinset_iff, simAssign₀]
  refine ⟨?_, ?_⟩
  · ext a; rw [refinementCentroid_quantized_coord_eq_div simAssign₀ simXℤ cOld hmem0 a, hset0]
    fin_cases a <;> norm_num [simXℤ]
  · ext a; rw [refinementCentroid_quantized_coord_eq_div simAssign₀ simXℤ cOld hmem1 a, hset1]
    fin_cases a <;> norm_num [simXℤ]

/-- **Intended-domain simulation witness** on `Digraph.cycleFinThree` (`n = 3 > 2`, `m = 3`,
`D = 2`, `d = 2`, `k = 2`), verifying strict WCSS descent, `alg2FirstStopStep x c₀ = 1`, exact
cluster consensus in `5 ≤ n m² = 27` steps, synchronous stopping, and Problem **P1** optimality. -/
theorem intended_domain_kmeans_witness :
    let G := Digraph.cycleFinThree
    let P := cycleFinThreeOrder
    let xℤ : Fin 3 → Fin 2 → ℤ := ![![0, 0], ![2, 0], ![10, 10]]
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun j ↦ quantizedToEuclidean (xℤ j)
    let c₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ quantizedToEuclidean (![![0, 0], ![10, 10]] i)
    let T := alg2FirstStopStep x c₀
    let S_t := alg2RoundConsensusSteps G P.target xℤ c₀
    let C_t := ∑ t ∈ Finset.range T, (G.diam + S_t t)
    G.IsStronglyConnected ∧ G.IsLoopless ∧ 2 < Fintype.card (Fin 3) ∧
      IsAdmissibleClusterCount (Fin 3) 2 ∧
      (clusterMemberFinset (alg2IterAssign x c₀ 0) 0).Nonempty ∧
      (clusterMemberFinset (alg2IterAssign x c₀ 0) 1).Nonempty ∧
      distanceObjective (alg2IterAssign x c₀ 1) x (alg2IterCentroids x c₀ 1) <
        distanceObjective (alg2IterAssign x c₀ 0) x (alg2IterCentroids x c₀ 0) ∧
      T = 1 ∧ alg2IterCentroids x c₀ T 0 = WithLp.toLp 2 ![1, 0] ∧
      alg2IterCentroids x c₀ T 1 = WithLp.toLp 2 ![10, 10] ∧
      S_t 0 ≤ 5 ∧ S_t 1 ≤ 5 ∧ 5 ≤ Fintype.card (Fin 3) * G.arcCount ^ 2 ∧
      (∀ j : Fin 3, alg2aDistributedStoppingHolds G G.diam (alg2IterAssign x c₀ 0)
        (fun cl i ↦ (alg2aClusterRun G P.target (alg2IterAssign x c₀ 0) xℤ cl 5).zState i)
        (fun cl i ↦ (alg2aClusterRun G P.target (alg2IterAssign x c₀ 0) xℤ cl 5).qState i) j) ∧
      (∀ j : Fin 3, alg2NodeFlag G G.diam x c₀ 0
        (fun cl i ↦ (alg2aClusterRun G P.target (alg2IterAssign x c₀ 0) xℤ cl 5).zState i)
        (fun cl i ↦ (alg2aClusterRun G P.target (alg2IterAssign x c₀ 0) xℤ cl 5).qState i) j = 0) ∧
      (∀ j : Fin 3, alg2NodeFlag G G.diam x c₀ 1
        (fun cl i ↦ (alg2aClusterRun G P.target (alg2IterAssign x c₀ 1) xℤ cl 5).zState i)
        (fun cl i ↦ (alg2aClusterRun G P.target (alg2IterAssign x c₀ 1) xℤ cl 5).qState i) j = 1) ∧
      C_t ≤ 1 * (2 + 27) ∧
      IsLocallyOptimalKMeansSolution (associationMatrixOfAssign (alg2IterAssign x c₀ T)) x
        (alg2IterCentroids x c₀ T) := by
  intro G P xℤ x c₀ T S_t C_t
  have hSC : G.IsStronglyConnected := Digraph.isStronglyConnected_cycleFinThree
  have hL : G.IsLoopless := isLoopless_cycleFinThree
  have hDiam : G.diam = 2 := Digraph.cycleFinThree_metric_witness.2.2.1
  have hArc : G.arcCount = 3 := arcCount_cycleFinThree
  have hxℤ : xℤ = simXℤ := rfl; have hx : x = fun j ↦ quantizedToEuclidean (simXℤ j) := rfl
  have hc₀0 : c₀ 0 = WithLp.toLp 2 ![0, 0] := by ext a; fin_cases a <;> simp [c₀]
  have hc₀1 : c₀ 1 = WithLp.toLp 2 ![10, 10] := by ext a; fin_cases a <;> simp [c₀]
  have hassign0 : alg2IterAssign x c₀ 0 = simAssign₀ := by
    rw [alg2IterAssign_def, alg2IterCentroids_zero, hx]
    exact sim_nearest_assign_eq c₀ (.inl hc₀0) hc₀1
  have hmem0 : (clusterMemberFinset (alg2IterAssign x c₀ 0) 0).Nonempty :=
    ⟨0, (mem_clusterMemberFinset_iff).mpr (by simp [hassign0, simAssign₀])⟩
  have hmem1 : (clusterMemberFinset (alg2IterAssign x c₀ 0) 1).Nonempty :=
    ⟨2, (mem_clusterMemberFinset_iff).mpr (by simp [hassign0, simAssign₀])⟩
  have hc₁ : alg2IterCentroids x c₀ 1 0 = WithLp.toLp 2 ![1, 0] ∧
      alg2IterCentroids x c₀ 1 1 = WithLp.toLp 2 ![10, 10] := by
    rw [alg2IterCentroids_succ_eq_refinementCentroid, hassign0, hx]; exact sim_refinement_eq c₀
  have hassign1 : alg2IterAssign x c₀ 1 = simAssign₀ := by
    rw [alg2IterAssign_def, hx]; exact sim_nearest_assign_eq _ (.inr hc₁.1) hc₁.2
  have hStop1 : alg2StoppingCondition x c₀ 1 := by
    rw [alg2StoppingCondition_iff]; ext cl a
    rw [alg2IterCentroids_succ_eq_refinementCentroid, hassign1]
    change (refinementCentroid simAssign₀ (fun j ↦ quantizedToEuclidean (simXℤ j))
        (alg2IterCentroids x c₀ 1) cl).ofLp a = (alg2IterCentroids x c₀ 1 cl).ofLp a
    rcases fin_two_eq_zero_or_one cl with rfl | rfl
    · rw [(sim_refinement_eq (alg2IterCentroids x c₀ 1)).1, hc₁.1]
    · rw [(sim_refinement_eq (alg2IterCentroids x c₀ 1)).2, hc₁.2]
  have hObjLt : distanceObjective (alg2IterAssign x c₀ 1) x (alg2IterCentroids x c₀ 1) <
      distanceObjective (alg2IterAssign x c₀ 0) x (alg2IterCentroids x c₀ 0) := by
    rw [distanceObjective_eq_sum_univ, distanceObjective_eq_sum_univ,
      Fin.sum_univ_three, Fin.sum_univ_three, hassign0, hassign1, alg2IterCentroids_zero,
      show simAssign₀ 0 = 0 from rfl, show simAssign₀ 1 = 0 from rfl,
      show simAssign₀ 2 = 1 from rfl, hc₁.1, hc₁.2, hc₀0, hc₀1]
    simp only [sim_norm_sq_eq, x, xℤ]; norm_num
  have hNotStop0 : ¬ alg2StoppingCondition x c₀ 0 := fun h0 ↦ by
    have heq : alg2IterCentroids x c₀ 1 0 0 = c₀ 0 0 :=
      congrArg (fun v ↦ v 0) (congrFun (alg2StoppingCondition_iff x c₀ 0 |>.mp h0) 0)
    rw [hc₁.1, hc₀0] at heq; norm_num at heq
  have hT_eq : T = 1 := by
    have hle : T ≤ 1 := alg2FirstStopStep_le_of_alg2StoppingCondition hStop1
    have hne0 : T ≠ 0 := fun h0 ↦ hNotStop0 (h0 ▸ alg2StoppingCondition_alg2FirstStopStep x c₀)
    omega
  have hSimConv5 : ∀ μ' ≥ 5, ∀ (cl : Fin 2), (clusterMemberFinset simAssign₀ cl).Nonempty →
      ∀ j : Fin 3,
        0 < (alg2aClusterRun G P.target simAssign₀ simXℤ cl μ').zState j ∧
          (alg2aClusterRun G P.target simAssign₀ simXℤ cl μ').qState j =
            exactWeightedAverage (clusterInitialY simAssign₀ simXℤ cl)
              (clusterInitialZ simAssign₀ cl) := by
    intro μ' hμ' cl hne j
    change 0 < (alg2aClusterRun Digraph.cycleFinThree cycleFinThreeOrder.target simAssign₀
        simXℤ cl μ').zState j ∧
      (alg2aClusterRun Digraph.cycleFinThree cycleFinThreeOrder.target simAssign₀ simXℤ
        cl μ').qState j = _
    rw [cycleFinThreeOrder_target_eq]
    obtain ⟨hz, hy⟩ := alg1WeightedRun_state_stable_of_eq_total Digraph.cycleFinThree
      cycleFinThreeTarget cycleFinThreeTarget_adj (clusterInitialY simAssign₀ simXℤ cl)
      (clusterInitialZ simAssign₀ cl) (clusterInitialZ_nonneg simAssign₀ cl) j
      (sim_alg2a_step5 cl j).1 (sim_alg2a_step5 cl j).2 hμ'
    have hy' : (alg2aClusterRun Digraph.cycleFinThree cycleFinThreeTarget simAssign₀ simXℤ
          cl μ').yState j = ∑ i : Fin 3, clusterInitialY simAssign₀ simXℤ cl i := by
      rw [alg2aClusterRun_def, hy]
      exact Finset.sum_congr rfl fun i _ ↦
        ite_pos_clusterInitialZ_clusterInitialY simAssign₀ simXℤ cl i
    have hz_pos : 0 < ∑ i : Fin 3, clusterInitialZ simAssign₀ cl i := by
      rw [sum_clusterInitialZ_eq_card]; exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    exact qState_eq_exactWeightedAverage_of_state_eq_total _ _ _ j hz_pos hz hy'
  have hS0_le : S_t 0 ≤ 5 := alg2RoundConsensusSteps_le G P.target xℤ c₀ 0 5
      fun μ' hμ' cl hne j ↦ by
    dsimp only at hne ⊢; rw [hassign0] at hne; rw [hassign0, hxℤ]
    exact hSimConv5 μ' hμ' cl hne j
  have hS1_le : S_t 1 ≤ 5 := alg2RoundConsensusSteps_le G P.target xℤ c₀ 1 5
      fun μ' hμ' cl hne j ↦ by
    dsimp only at hne ⊢; rw [hassign1] at hne; rw [hassign1, hxℤ]
    exact hSimConv5 μ' hμ' cl hne j
  have hStepBound : 5 ≤ Fintype.card (Fin 3) * G.arcCount ^ 2 := by rw [hArc]; decide
  have hThm2 := thm_cluster_convergence hSC P xℤ (k := 2) (by decide) c₀
  have hRound0 := hThm2.2.2.2.2.2.2.1 0 5 hS0_le
  have hRound1 := hThm2.2.2.2.2.2.2.1 1 5 hS1_le
  have hCt29 : C_t ≤ 1 * (2 + 27) := by
    have hle : C_t ≤ T * (G.diam + Fintype.card (Fin 3) * G.arcCount ^ 2) :=
      totalSteps_le_mul_of_round_bound fun t ht ↦ by
        have ht0 : t = 0 := by rw [hT_eq] at ht; omega
        subst ht0; exact hS0_le.trans hStepBound
    rw [hT_eq, hDiam, hArc] at hle; exact hle
  refine ⟨hSC, hL, by decide, hThm2.1, hmem0, hmem1, hObjLt, hT_eq,
    hT_eq.symm ▸ hc₁.1, hT_eq.symm ▸ hc₁.2, hS0_le, hS1_le, hStepBound,
    hRound0.1, hRound0.2.2.2.1 (by change 0 < T; omega),
    hRound1.2.2.2.2 (by change 1 = T; omega), hCt29, hThm2.2.2.2.2.2.2.2.1⟩

end SimulationWitness

end Papers.arxiv_2207_08232
