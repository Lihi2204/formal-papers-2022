module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Jokić, Piet Van Mieghem, "Linear
   Clustering Process on Networks", arXiv:2209.11617 (v1), https://arxiv.org/abs/2209.11617.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.IharaBass
public import Papers.arxiv_2209_11617.DiscreteLCP
public import Papers.arxiv_2209_11617.ModularityAndClustering
public import Mathlib.Basic.Complex.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Known-Cluster LCP, Non-Backtracking Companion, Link Scaling, and Louvain Coarsening

Formalization of Sections 4.3, 4.4, 5, and Appendices A.1 and A.3 of Jokić and Van Mieghem
(`arXiv:2209.11617v1`) under standard Lean axioms.
-/

public section

open Finset Matrix SimpleGraph
namespace Papers.arxiv_2209_11617

section KnownClusterCountLCP

/-- Target recursion depth `⌊log₂ c⌋ + 1` for known-cluster-count partitioning (`LCP_n`). -/
def lcpNDepth (c : ℕ) : ℕ := Nat.log 2 c + 1
theorem lcpNDepth_def : lcpNDepth = fun c : ℕ ↦ Nat.log 2 c + 1 := by rfl
private noncomputable def argmaxFin {M : ℕ} (hM : 0 < M) (score : Fin M → ℝ) : Fin M :=
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  Classical.choose (Finset.exists_max_image Finset.univ score Finset.univ_nonempty)
/-- Fixed-depth variant of `estimateClusters` stopping at `depth = 0` and splitting
unconditionally at the index maximizing `p_r + q_{r+1}`. -/
noncomputable def estimateClustersAtDepth :
    ℕ → {N : ℕ} → Matrix (Fin N) (Fin N) ℝ → (Fin N → ℝ) → ℝ → List ℕ
  | 0, _, _, _, _ => []
  | depth + 1, N, AHat, dHat, L => if hN : N ≤ 1 then [] else
      let p := algPrefixMod AHat dHat L; let q := algSuffixMod AHat dHat L
      let r := argmaxFin (by omega) fun k : Fin (N - 1) ↦ p ⟨k.1, by omega⟩ + q ⟨k.1 + 1, by omega⟩
      let n₁ := (r : ℕ) + 1; let n₂ := N - n₁
      let A₁ := AHat.submatrix (fun i : Fin n₁ ↦ ⟨i.1, by omega⟩) fun j : Fin n₁ ↦ ⟨j.1, by omega⟩
      let A₂ := AHat.submatrix (fun i : Fin n₂ ↦ ⟨n₁ + i.1, by omega⟩)
        fun j : Fin n₂ ↦ ⟨n₁ + j.1, by omega⟩
      estimateClustersAtDepth depth A₁ (fun i ↦ dHat ⟨i.1, by omega⟩) L ++ [(r : ℕ)] ++
        (estimateClustersAtDepth depth A₂ (fun i ↦ dHat ⟨n₁ + i.1, by omega⟩) L).map (· + n₁)
@[simp] theorem estimateClustersAtDepth_zero {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ)
    (dHat : Fin N → ℝ) (L : ℝ) : estimateClustersAtDepth 0 AHat dHat L = [] := by rfl
/-- Every border index returned by `estimateClustersAtDepth` satisfies `b + 1 < N`. -/
theorem estimateClustersAtDepth_mem_lt :
    ∀ (depth : ℕ) {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ) (dHat : Fin N → ℝ) (L : ℝ)
      {b : ℕ}, b ∈ estimateClustersAtDepth depth AHat dHat L → b + 1 < N
  | 0, _, _, _, _, _, hb => by simp at hb
  | depth + 1, N, AHat, dHat, L, b, hb => by
    rw [estimateClustersAtDepth] at hb; split_ifs at hb with hN
    · simp at hb
    · simp only [List.mem_append, List.mem_singleton, List.mem_map] at hb
      rcases hb with (hb1 | rfl) | ⟨_, hb2, rfl⟩
      · have := estimateClustersAtDepth_mem_lt depth _ _ L hb1; omega
      · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (argmaxFin _ _).isLt 1) (by omega)
      · have := estimateClustersAtDepth_mem_lt depth _ _ L hb2; omega
/-- The border list produced by `estimateClustersAtDepth` is strictly increasing. -/
theorem estimateClustersAtDepth_sorted :
    ∀ (depth : ℕ) {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ) (dHat : Fin N → ℝ) (L : ℝ),
      (estimateClustersAtDepth depth AHat dHat L).Pairwise (· < ·)
  | 0, _, _, _, _ => List.Pairwise.nil
  | depth + 1, N, AHat, dHat, L => by
    rw [estimateClustersAtDepth]; split_ifs with hN
    · exact List.Pairwise.nil
    · rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨estimateClustersAtDepth_sorted depth _ _ L, List.pairwise_singleton _ _,
        fun x hx y hy ↦ by rw [List.mem_singleton] at hy; subst hy
                           have := estimateClustersAtDepth_mem_lt depth _ _ L hx; omega⟩,
        List.pairwise_map.mpr ((estimateClustersAtDepth_sorted depth _ _ L).imp fun h ↦ by omega),
        fun x hx y hy ↦ by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; rcases List.mem_append.mp hx with hx1 | hx2
          · have := estimateClustersAtDepth_mem_lt depth _ _ L hx1; omega
          · rw [List.mem_singleton] at hx2; omega⟩
/-- At depth `depth`, `estimateClustersAtDepth` returns at most `2 ^ depth - 1` borders. -/
theorem estimateClustersAtDepth_length_le :
    ∀ (depth : ℕ) {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ) (dHat : Fin N → ℝ) (L : ℝ),
      (estimateClustersAtDepth depth AHat dHat L).length ≤ 2 ^ depth - 1
  | 0, _, _, _, _ => by simp
  | depth + 1, N, AHat, dHat, L => by
    rw [estimateClustersAtDepth]; split_ifs with hN
    · simp
    · simp only [List.length_append, List.length_singleton, List.length_map]
      have h1 : 1 ≤ 2 ^ depth := Nat.one_le_two_pow
      have h2 : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by ring
      calc _ ≤ (2 ^ depth - 1) + 1 + (2 ^ depth - 1) := by
            gcongr <;> exact estimateClustersAtDepth_length_le depth _ _ L
        _ ≤ 2 ^ (depth + 1) - 1 := by omega
/-- At depth `lcpNDepth c` (`c > 0`), the resulting partition has at most `2 * c` clusters. -/
theorem estimateClustersAtDepth_lcpNDepth_clusters_le {N c : ℕ} (hc : 0 < c)
    (AHat : Matrix (Fin N) (Fin N) ℝ) (dHat : Fin N → ℝ) (L : ℝ) :
    (estimateClustersAtDepth (lcpNDepth c) AHat dHat L).length + 1 ≤ 2 * c := by
  have := estimateClustersAtDepth_length_le (lcpNDepth c) AHat dHat L
  have := Nat.one_le_two_pow (n := lcpNDepth c)
  have : 2 ^ lcpNDepth c ≤ 2 * c := by
    rw [lcpNDepth, pow_succ']; linarith [Nat.pow_log_le_self 2 hc.ne']
  omega
section MergeClusterOps
variable {V : Type*} {m : ℕ} (c : V → Fin (m + 1)) (g : Fin m)
/-- Merge adjacent clusters `g.castSucc` and `g.succ`, re-indexing into `Fin m`. -/
def mergeAdjacentClusters : V → Fin m :=
  fun v ↦ Fin.predAbove g (if c v = g.succ then g.castSucc else c v)
theorem mergeAdjacentClusters_def : mergeAdjacentClusters c g =
    fun v ↦ Fin.predAbove g (if c v = g.succ then g.castSucc else c v) := by rfl
@[simp] theorem mergeAdjacentClusters_apply (v : V) : mergeAdjacentClusters c g v =
    Fin.predAbove g (if c v = g.succ then g.castSucc else c v) := by rfl
/-- Co-membership under `mergeAdjacentClusters` matches collapsing `g.succ` into `g.castSucc`. -/
theorem mergeAdjacentClusters_eq_iff (i j : V) :
    mergeAdjacentClusters c g i = mergeAdjacentClusters c g j ↔
      (if c i = g.succ then g.castSucc else c i) =
        (if c j = g.succ then g.castSucc else c j) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [mergeAdjacentClusters_apply, h]⟩
  have hne : ∀ v : V, (if c v = g.succ then g.castSucc else c v) ≠ g.succ := fun v ↦ by
    split_ifs with hv; exacts [Fin.ne_of_lt g.castSucc_lt_succ, hv]
  simpa [mergeAdjacentClusters_apply, Fin.succ_succAbove_predAbove (hne i),
    Fin.succ_succAbove_predAbove (hne j)] using congrArg g.succ.succAbove h
end MergeClusterOps
section AdjacentMergeGain
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- Adjacent cluster merge vector `μ` with entries `μ_g = (M_c)_{g, g + 1}`. -/
noncomputable def adjacentMergeVec {m : ℕ} (c : V → Fin (m + 1)) (g : Fin m) : ℝ :=
  aggregatedModularityMatrix G c g.castSucc g.succ
theorem adjacentMergeVec_def {m : ℕ} (c : V → Fin (m + 1)) :
    adjacentMergeVec G c = fun g ↦ aggregatedModularityMatrix G c g.castSucc g.succ := by rfl
@[simp] theorem adjacentMergeVec_apply {m : ℕ} (c : V → Fin (m + 1)) (g : Fin m) :
    adjacentMergeVec G c g = aggregatedModularityMatrix G c g.castSucc g.succ := by rfl
/-- Modularity change produced by merging adjacent clusters `g.castSucc` and `g.succ`. -/
theorem modularity_mergeAdjacentClusters {m : ℕ} (c : V → Fin (m + 1)) (g : Fin m) :
    modularity G (mergeAdjacentClusters c g) - modularity G c =
      adjacentMergeVec G c g / (G.edgeFinset.card : ℝ) := by
  have hmod : modularity G (mergeAdjacentClusters c g) =
      modularity G (fun v ↦ if c v = g.succ then g.castSucc else c v) := by
    simp only [modularity_def]; simp_rw [mergeAdjacentClusters_eq_iff]
  rw [hmod, adjacentMergeVec_apply]; exact modularity_merge_adjacent G c g
end AdjacentMergeGain
/-- Index `g : Fin m` maximizing the adjacent-merge gain `adjacentMergeVec G c g`. -/
noncomputable def bestAdjacentMerge {V : Type*} [Fintype V] {m : ℕ} (hm : 0 < m)
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin (m + 1)) : Fin m :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin m)) (adjacentMergeVec G c)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩).choose
theorem bestAdjacentMerge_def {V : Type*} [Fintype V] {m : ℕ} (hm : 0 < m)
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin (m + 1)) :
    bestAdjacentMerge hm G c = (Finset.exists_max_image (Finset.univ : Finset (Fin m))
      (adjacentMergeVec G c) ⟨⟨0, hm⟩, Finset.mem_univ _⟩).choose := by rfl
/-- Optimality of `bestAdjacentMerge` over all adjacent cluster merges when `0 < |E|`. -/
theorem bestAdjacentMerge_optimal {V : Type*} [Fintype V] {m : ℕ} (hm : 0 < m)
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin (m + 1))
    (hL : 0 < G.edgeFinset.card) (h : Fin m) :
    modularity G (mergeAdjacentClusters c h) ≤
      modularity G (mergeAdjacentClusters c (bestAdjacentMerge hm G c)) := by
  have hmax : adjacentMergeVec G c h ≤ adjacentMergeVec G c (bestAdjacentMerge hm G c) :=
    (Finset.exists_max_image (Finset.univ : Finset (Fin m)) (adjacentMergeVec G c)
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩).choose_spec.2 h (Finset.mem_univ h)
  linarith [div_le_div_of_nonneg_right hmax (Nat.cast_pos.mpr hL).le,
    modularity_mergeAdjacentClusters G c h,
    modularity_mergeAdjacentClusters G c (bestAdjacentMerge hm G c)]
section IteratedMerge
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- Iteratively merge the optimal pair of adjacent clusters `steps` times down to `target`. -/
noncomputable def iteratedMergeAdjacent (target : ℕ) (ht : 0 < target) :
    (steps : ℕ) → (V → Fin (target + steps)) → V → Fin target
  | 0, c => c
  | steps + 1, c => iteratedMergeAdjacent target ht steps
      (mergeAdjacentClusters c (bestAdjacentMerge (Nat.add_pos_left ht steps) G c))
@[simp] theorem iteratedMergeAdjacent_zero (target : ℕ) (ht : 0 < target) (c : V → Fin target) :
    iteratedMergeAdjacent G target ht 0 c = c := by rfl
theorem iteratedMergeAdjacent_succ (target : ℕ) (ht : 0 < target) (steps : ℕ)
    (c : V → Fin (target + (steps + 1))) :
    iteratedMergeAdjacent G target ht (steps + 1) c = iteratedMergeAdjacent G target ht steps
      (mergeAdjacentClusters c (bestAdjacentMerge (Nat.add_pos_left ht steps) G c)) := by rfl
end IteratedMerge
/-- Cluster assignment induced by a border list `borders : List ℕ` along relabeling `σ`. -/
def clusterPartitionOfBorders {N : ℕ} (σ : Equiv.Perm (Fin N)) (borders : List ℕ)
    (v : Fin N) : Fin (borders.length + 1) :=
  ⟨(borders.filter (fun b ↦ decide (b < (σ.symm v : ℕ)))).length,
    Nat.lt_succ_of_le (List.length_filter_le _ _)⟩
/-- End-to-end `LCP_n` partition pipeline for known cluster count `c > 0`. -/
noncomputable def lcpN {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin N)) (c : ℕ) (hc : 0 < c) : Fin N → Fin c :=
  let R := permMatrixOfRelabel σ
  let borders := estimateClustersAtDepth (lcpNDepth c) (R * G.adjMatrix ℝ * Rᵀ)
    (R *ᵥ (fun i ↦ (G.degree i : ℝ))) (G.edgeFinset.card : ℝ)
  let init := clusterPartitionOfBorders σ borders
  if h : c ≤ borders.length + 1 then iteratedMergeAdjacent G c hc (borders.length + 1 - c)
    (Fin.cast (Nat.add_sub_of_le h).symm ∘ init)
  else Fin.castLE (Nat.le_of_not_ge h) ∘ init
end KnownClusterCountLCP

section NonBacktrackingAndCompanion
private lemma fromBlocks_mulVec_elim {V : Type*} [Fintype V] (A B C D : Matrix V V ℝ)
    (x y : V → ℝ) : Matrix.fromBlocks A B C D *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by rw [Matrix.fromBlocks_mulVec]; rfl
section GraphCompanion
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- State-space block decomposition of `G.bassMatrix ℝ` from Section 4.4. -/
theorem bassMatrix_eq_stateSpace : G.bassMatrix ℝ = Matrix.fromBlocks
    (1 + (G.adjMatrix ℝ - G.degMatrix ℝ) + (G.degMatrix ℝ - 1)) (-(G.degMatrix ℝ - 1)) 1 0 := by
  rw [SimpleGraph.bassMatrix_def]; congr 1 <;> abel
/-- Delay-register identity `xCurr' = xCurr` for the state-space update of `G.bassMatrix ℝ`. -/
theorem bassMatrix_stateSpace_delay {xNext xCurr' xCurr xPrev : V → ℝ}
    (hstep : Sum.elim xNext xCurr' = G.bassMatrix ℝ *ᵥ Sum.elim xCurr xPrev) : xCurr' = xCurr := by
  ext i; simpa [SimpleGraph.bassMatrix_def, fromBlocks_mulVec_elim] using congrFun hstep (Sum.inr i)
/-- Second-order difference equation `\eqref{Eq_nbtm_process}` satisfied by `G.bassMatrix ℝ`. -/
theorem bassMatrix_secondOrder_step {xNext xCurr' xCurr xPrev : V → ℝ}
    (hstep : Sum.elim xNext xCurr' = G.bassMatrix ℝ *ᵥ Sum.elim xCurr xPrev) (i : V) :
    xNext i = xCurr i + ∑ j ∈ G.neighborFinset i, (xCurr j - xCurr i) +
      ((G.degree i : ℝ) - 1) * (xCurr i - xPrev i) := by
  have hi := congrFun hstep (Sum.inl i)
  rw [SimpleGraph.bassMatrix_def, fromBlocks_mulVec_elim] at hi
  simp only [Sum.elim_inl, Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    SimpleGraph.degMatrix, Matrix.mulVec_diagonal] at hi
  have hadj : (G.adjMatrix ℝ *ᵥ xCurr) i = ∑ j ∈ G.neighborFinset i, xCurr j := by
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, ite_mul, one_mul, zero_mul, ← sum_filter]
    exact Finset.sum_congr (by ext j; simp [mem_neighborFinset]) fun _ _ ↦ rfl
  rw [hi, hadj, sum_sub_distrib, sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]; ring
/-- The `2N × 2N` LCP companion matrix `W^*` from `\eqref{Eq_Non_back_tracking_Matix_W}`. -/
noncomputable def lcpCompanionMatrix (α : ℝ) : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  let M := G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2) + G.adjMatrix ℝ
  Matrix.fromBlocks (1 + α • (M - Matrix.diagonal (M *ᵥ 1)) + (G.degMatrix ℝ - 1))
    (-(G.degMatrix ℝ - 1)) 1 0
theorem lcpCompanionMatrix_def (α : ℝ) : lcpCompanionMatrix G α =
    let M := G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2) + G.adjMatrix ℝ
    Matrix.fromBlocks (1 + α • (M - Matrix.diagonal (M *ᵥ 1)) + (G.degMatrix ℝ - 1))
      (-(G.degMatrix ℝ - 1)) 1 0 := by rfl
@[simp] theorem lcpCompanionMatrix_toBlocks₁₁ (α : ℝ) : (lcpCompanionMatrix G α).toBlocks₁₁ =
    1 + α • ((G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2) + G.adjMatrix ℝ) -
      Matrix.diagonal ((G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2) + G.adjMatrix ℝ) *ᵥ 1)) +
      (G.degMatrix ℝ - 1) := by rfl
@[simp] theorem lcpCompanionMatrix_toBlocks₁₂ (α : ℝ) :
    (lcpCompanionMatrix G α).toBlocks₁₂ = -(G.degMatrix ℝ - 1) := by rfl
@[simp] theorem lcpCompanionMatrix_toBlocks₂₁ (α : ℝ) :
    (lcpCompanionMatrix G α).toBlocks₂₁ = 1 := by rfl
@[simp] theorem lcpCompanionMatrix_toBlocks₂₂ (α : ℝ) :
    (lcpCompanionMatrix G α).toBlocks₂₂ = 0 := by rfl
/-- Second-order difference equation satisfied by the LCP companion matrix `W^*`. -/
theorem lcpCompanionMatrix_secondOrder_step (α : ℝ) {xNext xCurr' xCurr xPrev : V → ℝ}
    (hstep : Sum.elim xNext xCurr' = lcpCompanionMatrix G α *ᵥ Sum.elim xCurr xPrev) (i : V) :
    xNext i = xCurr i + ∑ j ∈ G.neighborFinset i,
        α * (((commonNeighborFinset G j i).card : ℝ) + 1) * (xCurr j - xCurr i) +
      ((G.degree i : ℝ) - 1) * (xCurr i - xPrev i) := by
  set M : Matrix V V ℝ := G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2) + G.adjMatrix ℝ
  have hM : ∀ a b : V, M a b =
      if G.Adj a b then ((commonNeighborFinset G b a).card : ℝ) + 1 else 0 := fun a b ↦ by
    simp only [M, Matrix.add_apply, Matrix.hadamard_apply, SimpleGraph.adjMatrix_apply]
    by_cases hab : G.Adj a b
    · rw [← card_commonNeighborFinset_eq_adjMatrix_sq G a b, commonNeighborFinset_comm]; simp [hab]
    · simp [hab]
  have hi := congrFun hstep (Sum.inl i); rw [lcpCompanionMatrix_def, fromBlocks_mulVec_elim,
    show G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2) + G.adjMatrix ℝ = M from rfl] at hi
  simp only [Sum.elim_inl, Pi.add_apply, Pi.sub_apply, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.neg_mulVec,
    Pi.neg_apply, Matrix.mulVec_diagonal, SimpleGraph.degMatrix] at hi
  have hMdiff : (M *ᵥ xCurr) i - (M *ᵥ 1) i * xCurr i = ∑ j ∈ G.neighborFinset i,
      (((commonNeighborFinset G j i).card : ℝ) + 1) * (xCurr j - xCurr i) := by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset i))]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [mem_neighborFinset] at hj; rw [hM i j, ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]; ring
    · exact fun j _ hj ↦ by
        rw [mem_neighborFinset] at hj; rw [hM i j, ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]; ring
  rw [hi, hMdiff, Finset.mul_sum]; simp only [← mul_assoc]; ring
/-- Spectral containment (Angel–Friedman–Hoory): every eigenvalue `μ ≠ ±1` of
`G.nonBacktrackingMatrix ℂ` belongs to `spectrum ℂ (G.bassMatrix ℂ)`. -/
theorem bassMatrix_spectral_containment {μ : ℂ} (h1 : μ ≠ 1) (hneg1 : μ ≠ -1)
    (hμ : μ ∈ spectrum ℂ (G.nonBacktrackingMatrix ℂ)) : μ ∈ spectrum ℂ (G.bassMatrix ℂ) :=
  G.mem_spectrum_bassMatrix_of_mem_spectrum_nonBacktrackingMatrix hμ h1 hneg1
/-- Spectral equivalence for `μ ≠ ±1` between `G.nonBacktrackingMatrix ℂ` and `G.bassMatrix ℂ`. -/
theorem bassMatrix_spectrum_iff {μ : ℂ} (h1 : μ ≠ 1) (hneg1 : μ ≠ -1) :
    μ ∈ spectrum ℂ (G.nonBacktrackingMatrix ℂ) ↔ μ ∈ spectrum ℂ (G.bassMatrix ℂ) :=
  G.mem_spectrum_nonBacktrackingMatrix_iff_mem_spectrum_bassMatrix h1 hneg1
end GraphCompanion

section SpectralCount
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Largest real part among real eigenvalues of `M : Matrix n n ℂ` (or `0` if none exist). -/
noncomputable def maxRealEigenvalue (M : Matrix n n ℂ) : ℝ := by classical
  let rp := (M.charpoly.roots.filter (fun μ : ℂ ↦ μ.im = 0)).map Complex.re
  exact if h : rp.toFinset.Nonempty then rp.toFinset.max' h else 0
theorem maxRealEigenvalue_def (M : Matrix n n ℂ) : maxRealEigenvalue M = (by classical
    let rp := (M.charpoly.roots.filter (fun μ : ℂ ↦ μ.im = 0)).map Complex.re
    exact if h : rp.toFinset.Nonempty then rp.toFinset.max' h else 0) := by rfl
/-- Spectral cluster-count estimator (`NBTM` / `LCP_c`) counting real roots of `M.charpoly`
strictly exceeding `√(maxRealEigenvalue M)`. -/
noncomputable def realEigenvalueThresholdCount (M : Matrix n n ℂ) : ℕ := by classical
  exact M.charpoly.roots.countP (fun μ : ℂ ↦ μ.im = 0 ∧ Real.sqrt (maxRealEigenvalue M) < μ.re)
theorem realEigenvalueThresholdCount_def (M : Matrix n n ℂ) : realEigenvalueThresholdCount M = (by
      classical
      exact M.charpoly.roots.countP
        (fun μ : ℂ ↦ μ.im = 0 ∧ Real.sqrt (maxRealEigenvalue M) < μ.re)) := by rfl
/-- When `1 < maxRealEigenvalue M`, at least one real root exceeds `√(maxRealEigenvalue M)`. -/
theorem realEigenvalueThresholdCount_pos_of_one_lt_maxRealEigenvalue {M : Matrix n n ℂ}
    (h1 : 1 < maxRealEigenvalue M) : 0 < realEigenvalueThresholdCount M := by
  classical
  set rp := (M.charpoly.roots.filter (fun μ : ℂ ↦ μ.im = 0)).map Complex.re
  have h1' : 1 < if h : rp.toFinset.Nonempty then rp.toFinset.max' h else 0 := by
    simpa [maxRealEigenvalue_def, rp] using h1
  split_ifs at h1' with hne
  · have hmax : maxRealEigenvalue M = rp.toFinset.max' hne := by
      simp [maxRealEigenvalue_def, rp, hne]
    obtain ⟨μ, hμ, hre⟩ := Multiset.mem_map.mp
      (Multiset.mem_toFinset.mp (hmax ▸ Finset.max'_mem _ hne))
    rw [Multiset.mem_filter] at hμ; rw [realEigenvalueThresholdCount_def]
    exact Multiset.countP_pos.mpr
      ⟨μ, hμ.1, hμ.2, by rw [hre]; exact Real.sqrt_lt_self_iff.mpr h1⟩
  · linarith
private lemma realEigenvalueThresholdCount_of_charpoly_pow {M : Matrix n n ℂ} {k : ℕ}
    (hk : k = 3 ∨ k = 4) (hc : M.charpoly = (Polynomial.X ^ k - 1) ^ 2) :
    maxRealEigenvalue M = 1 ∧ realEigenvalueThresholdCount M = 0 := by
  classical
  have hne : M.charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have h1 : (1 : ℂ) ∈ M.charpoly.roots :=
    (Polynomial.mem_roots hne).mpr (by simp [Polynomial.IsRoot, hc])
  have hle : ∀ μ ∈ M.charpoly.roots, μ.im = 0 → μ.re ≤ 1 := fun μ hμ him ↦ by
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot, hc] at hμ
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one] at hμ
    have hre : μ.re ^ k = 1 := Complex.ofReal_inj.mp (by
      rw [Complex.ofReal_pow, show (μ.re : ℂ) = μ from Complex.ext (by simp) (by simp [him]),
        sub_eq_zero.mp (eq_zero_of_pow_eq_zero hμ), Complex.ofReal_one])
    by_contra! hgt; have hsq : 1 < μ.re ^ 2 := by nlinarith
    rcases hk with rfl | rfl <;> nlinarith
  set rp := (M.charpoly.roots.filter (fun μ : ℂ ↦ μ.im = 0)).map Complex.re
  have h1_mem : (1 : ℝ) ∈ rp.toFinset := Multiset.mem_toFinset.mpr
    (Multiset.mem_map.mpr ⟨1, Multiset.mem_filter.mpr ⟨h1, by simp⟩, by simp⟩)
  have hmax : maxRealEigenvalue M = 1 := by
    rw [maxRealEigenvalue_def]; dsimp only
    change (if h : rp.toFinset.Nonempty then rp.toFinset.max' h else 0) = 1
    rw [dite_eq_left ⟨1, h1_mem⟩]
    refine le_antisymm (Finset.max'_le _ _ _ fun r hr ↦ ?_) (Finset.le_max' _ _ h1_mem)
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hr)
    exact hle μ (Multiset.mem_filter.mp hμ).1 (Multiset.mem_filter.mp hμ).2
  refine ⟨hmax, ?_⟩
  rw [realEigenvalueThresholdCount_def, hmax, Real.sqrt_one, Multiset.countP_eq_zero]
  intro μ hμ ⟨him, _⟩; linarith [hle μ hμ him]
end SpectralCount

/-- Explicit check on `K₃` for `bassMatrix` and `nonBacktrackingMatrix`. -/
theorem realEigenvalueThresholdCount_completeGraph_fin_three :
    (maxRealEigenvalue ((completeGraph (Fin 3)).bassMatrix ℂ) = 1 ∧
      realEigenvalueThresholdCount ((completeGraph (Fin 3)).bassMatrix ℂ) = 0) ∧
    (maxRealEigenvalue ((completeGraph (Fin 3)).nonBacktrackingMatrix ℂ) = 1 ∧
      realEigenvalueThresholdCount ((completeGraph (Fin 3)).nonBacktrackingMatrix ℂ) = 0) :=
  ⟨realEigenvalueThresholdCount_of_charpoly_pow (Or.inl rfl)
      (SimpleGraph.charpoly_bassMatrix_completeGraph_fin_three ℂ),
    realEigenvalueThresholdCount_of_charpoly_pow (Or.inl rfl)
      (SimpleGraph.charpoly_nonBacktrackingMatrix_completeGraph_fin_three ℂ)⟩
/-- Explicit check on `C₄` for `bassMatrix` and `nonBacktrackingMatrix`. -/
theorem realEigenvalueThresholdCount_cycleGraph_four :
    (maxRealEigenvalue ((cycleGraph 4).bassMatrix ℂ) = 1 ∧
      realEigenvalueThresholdCount ((cycleGraph 4).bassMatrix ℂ) = 0) ∧
    (maxRealEigenvalue ((cycleGraph 4).nonBacktrackingMatrix ℂ) = 1 ∧
      realEigenvalueThresholdCount ((cycleGraph 4).nonBacktrackingMatrix ℂ) = 0) :=
  ⟨realEigenvalueThresholdCount_of_charpoly_pow (Or.inr rfl)
      (SimpleGraph.charpoly_bassMatrix_cycleGraph_four ℂ),
    realEigenvalueThresholdCount_of_charpoly_pow (Or.inr rfl)
      (SimpleGraph.charpoly_nonBacktrackingMatrix_cycleGraph_four ℂ)⟩
end NonBacktrackingAndCompanion

section LinkWeightScaling
section BaseScaling
variable {V : Type*} (r : V → ℕ) (θr : ℕ) (γ : ℝ) (W S : Matrix V V ℝ)
/-- Ranking-distance link-scaling matrix `S` from `\eqref{Ranking_Distance_eq}`. -/
def linkScalingMatrix : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if Int.natAbs ((r j : ℤ) - (r i : ℤ)) < θr then 1 else γ
theorem linkScalingMatrix_def : linkScalingMatrix r θr γ =
    Matrix.of fun i j ↦ if Int.natAbs ((r j : ℤ) - (r i : ℤ)) < θr then 1 else γ := by rfl
@[simp] theorem linkScalingMatrix_apply (i j : V) : linkScalingMatrix r θr γ i j =
    if Int.natAbs ((r j : ℤ) - (r i : ℤ)) < θr then 1 else γ := by rfl
/-- Symmetry of the ranking-distance scaling matrix `S`. -/
theorem isSymm_linkScalingMatrix : (linkScalingMatrix r θr γ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, linkScalingMatrix_apply]
  rw [← Int.natAbs_neg, neg_sub]
/-- Scaled LCP weight matrix `W̃ = S ⊙ W` from Section 5. -/
def scaledLcpWeightMatrix : Matrix V V ℝ := S ⊙ W
theorem scaledLcpWeightMatrix_def : scaledLcpWeightMatrix W S = S ⊙ W := by rfl
@[simp] theorem scaledLcpWeightMatrix_apply (i j : V) :
    scaledLcpWeightMatrix W S i j = S i j * W i j := by rfl
/-- Symmetry of `scaledLcpWeightMatrix` when `W` and `S` are symmetric. -/
theorem isSymm_scaledLcpWeightMatrix {W S : Matrix V V ℝ} (hW : W.IsSymm) (hS : S.IsSymm) :
    (scaledLcpWeightMatrix W S).IsSymm := by
  rw [scaledLcpWeightMatrix_def, Matrix.IsSymm, Matrix.transpose_hadamard, hS.eq, hW.eq]
/-- Entrywise dominance `scaledLcpWeightMatrix W S i j ≤ W i j` for `0 ≤ W` and `S ≤ 1`. -/
theorem scaledLcpWeightMatrix_le {W S : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (hS : ∀ i j, S i j ≤ 1) (i j : V) : scaledLcpWeightMatrix W S i j ≤ W i j := by
  rw [scaledLcpWeightMatrix_apply]; exact mul_le_of_le_one_left (hW i j) (hS i j)
end BaseScaling

/-- One step of the scaled LCP update equation from Section 5. -/
noncomputable def scaledLcpStep {V : Type*} [Fintype V] (W S : Matrix V V ℝ) (x : V → ℝ)
    (i : V) : ℝ := x i + ∑ j : V, scaledLcpWeightMatrix W S i j * (x j - x i)
theorem scaledLcpStep_def {V : Type*} [Fintype V] (W S : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    scaledLcpStep W S x i = x i + ∑ j : V, scaledLcpWeightMatrix W S i j * (x j - x i) := by rfl

section ScaledOperator
variable {V : Type*} [Fintype V] [DecidableEq V] (W S : Matrix V V ℝ)
/-- Scaled LCP operator `I + W̃ - diag(W̃ *ᵥ 1)` from Section 5. -/
noncomputable def scaledLcpOperator : Matrix V V ℝ :=
  1 + (scaledLcpWeightMatrix W S - Matrix.diagonal (scaledLcpWeightMatrix W S *ᵥ 1))
theorem scaledLcpOperator_def : scaledLcpOperator W S =
    1 + (scaledLcpWeightMatrix W S - Matrix.diagonal (scaledLcpWeightMatrix W S *ᵥ 1)) := by rfl
/-- Symmetry of `scaledLcpOperator` when `W` and `S` are symmetric. -/
theorem isSymm_scaledLcpOperator {W S : Matrix V V ℝ} (hW : W.IsSymm) (hS : S.IsSymm) :
    (scaledLcpOperator W S).IsSymm :=
  Matrix.isSymm_one.add ((isSymm_scaledLcpWeightMatrix hW hS).sub (Matrix.isSymm_diagonal _))
@[simp] theorem scaledLcpOperator_apply_of_ne {i j : V} (hij : i ≠ j) :
    scaledLcpOperator W S i j = S i j * W i j := by
  simp [scaledLcpOperator_def, Matrix.one_apply_ne hij, hij]
@[simp] theorem scaledLcpOperator_apply_self (i : V) :
    scaledLcpOperator W S i i = 1 + S i i * W i i - ∑ k : V, S i k * W i k := by
  simp only [scaledLcpOperator_def, Matrix.add_apply, Matrix.one_apply_eq, Matrix.sub_apply,
    Matrix.diagonal_apply_eq, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one,
    scaledLcpWeightMatrix_apply]; ring
/-- The all-ones vector is an eigenvector of `scaledLcpOperator W S` with eigenvalue `1`. -/
@[simp] theorem scaledLcpOperator_mulVec_one : scaledLcpOperator W S *ᵥ 1 = 1 := by
  ext i; simp [scaledLcpOperator_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_diagonal]
/-- Matrix-vector equivalence for the scaled LCP update equation in Section 5. -/
theorem scaledLcpStep_eq_scaledLcpOperator_mulVec (x : V → ℝ) :
    scaledLcpStep W S x = scaledLcpOperator W S *ᵥ x := by
  ext i; simp only [scaledLcpStep_def, scaledLcpOperator_def, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply]
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_mul]
/-- Row-stochasticity of `scaledLcpOperator W S` under `0 ≤ W`, `W *ᵥ 1 ≤ 1`, and `0 ≤ S ≤ 1`. -/
theorem scaledLcpOperator_mem_rowStochastic {W S : Matrix V V ℝ} (hW_nonneg : ∀ i j, 0 ≤ W i j)
    (hW_row : ∀ i, ∑ j : V, W i j ≤ 1) (hS_nonneg : ∀ i j, 0 ≤ S i j) (hS_le : ∀ i j, S i j ≤ 1) :
    scaledLcpOperator W S ∈ Matrix.rowStochastic ℝ V := by
  rw [Matrix.mem_rowStochastic, and_iff_left (scaledLcpOperator_mulVec_one W S)]
  intro i j; by_cases hij : i = j
  · subst hij; rw [scaledLcpOperator_apply_self]
    have := mul_nonneg (hS_nonneg i i) (hW_nonneg i i)
    have : ∑ k : V, S i k * W i k ≤ 1 := (Finset.sum_le_sum fun k _ ↦ by
      simpa using scaledLcpWeightMatrix_le hW_nonneg hS_le i k).trans (hW_row i)
    linarith
  · rw [scaledLcpOperator_apply_of_ne W S hij]; exact mul_nonneg (hS_nonneg i j) (hW_nonneg i j)
/-- Specialization of `scaledLcpOperator_mem_rowStochastic` to `lcpWeightMatrix G α δ` and
`linkScalingMatrix r θr γ` over the repaired Property 1 triangle with `0 ≤ γ ≤ 1`. -/
theorem scaledLcpOperator_lcpWeightMatrix_mem_rowStochastic (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : 0 < G.minDegree) {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (htri₁ : δ * ((G.maxDegree : ℝ) - 1) ≤ α)
    (htri₂ : α + (δ / 2) * (1 - (G.minDegree : ℝ) / (G.maxDegree : ℝ)) ≤ 1)
    (r : V → ℕ) (θr : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    scaledLcpOperator (lcpWeightMatrix G α δ) (linkScalingMatrix r θr γ) ∈
      Matrix.rowStochastic ℝ V :=
  scaledLcpOperator_mem_rowStochastic (lcpWeightMatrix_nonneg_of_triangle G hmin hα hδ htri₁)
    (sum_lcpWeightMatrix_le_one_of_triangle G hmin hα hδ htri₂)
    (fun i j ↦ by simp only [linkScalingMatrix_apply]; split_ifs <;> linarith)
    (fun i j ↦ by simp only [linkScalingMatrix_apply]; split_ifs <;> linarith)
end ScaledOperator
end LinkWeightScaling

section LouvainCoarsening
private lemma sum_filter_double {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (c : V → C) (f : V → V → ℝ) :
    ∑ g : C, ∑ h : C, ∑ i ∈ Finset.univ.filter (fun v ↦ c v = g),
      ∑ j ∈ Finset.univ.filter (fun v ↦ c v = h), f i j = ∑ i : V, ∑ j : V, f i j := by
  have hinner : ∀ g : C, ∑ h : C, ∑ i ∈ Finset.univ.filter (fun v ↦ c v = g),
      ∑ j ∈ Finset.univ.filter (fun v ↦ c v = h), f i j =
      ∑ i ∈ Finset.univ.filter (fun v ↦ c v = g), ∑ j : V, f i j := fun g ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ f i j)
  simp_rw [hinner]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ ∑ j : V, f i j)

section LouvainDefs
variable {V C : Type*} [Fintype V] [DecidableEq C] (M : Matrix V V ℝ) (c : V → C)
/-- Stage 2 Louvain coarsened weighted adjacency matrix for cluster assignment `c : V → C`. -/
def louvainCoarsenMatrix : Matrix C C ℝ := Matrix.of fun g h ↦
  ∑ i ∈ Finset.univ.filter (fun v ↦ c v = g), ∑ j ∈ Finset.univ.filter (fun v ↦ c v = h), M i j
theorem louvainCoarsenMatrix_def : louvainCoarsenMatrix M c = Matrix.of fun g h ↦
    ∑ i ∈ Finset.univ.filter (fun v ↦ c v = g),
      ∑ j ∈ Finset.univ.filter (fun v ↦ c v = h), M i j := by rfl
@[simp] theorem louvainCoarsenMatrix_apply (g h : C) : louvainCoarsenMatrix M c g h =
    ∑ i ∈ Finset.univ.filter (fun v ↦ c v = g),
      ∑ j ∈ Finset.univ.filter (fun v ↦ c v = h), M i j := by rfl
/-- Weighted Newman–Girvan modularity of partition `c : V → C` with respect to `M`. -/
noncomputable def weightedModularity : ℝ :=
  let twoL := ∑ i : V, ∑ j : V, M i j
  twoL⁻¹ * ∑ i : V, ∑ j : V,
    (M i j - (M *ᵥ 1) i * (M *ᵥ 1) j / twoL) * (if c i = c j then 1 else 0)
theorem weightedModularity_def : weightedModularity M c =
    let twoL := ∑ i : V, ∑ j : V, M i j
    twoL⁻¹ * ∑ i : V, ∑ j : V,
      (M i j - (M *ᵥ 1) i * (M *ᵥ 1) j / twoL) * (if c i = c j then 1 else 0) := by rfl
/-- Symmetry of `louvainCoarsenMatrix M c` when `M` is symmetric. -/
theorem isSymm_louvainCoarsenMatrix {M : Matrix V V ℝ} (hM : M.IsSymm) (c : V → C) :
    (louvainCoarsenMatrix M c).IsSymm := by
  ext g h; simp only [Matrix.transpose_apply, louvainCoarsenMatrix_apply]
  rw [Finset.sum_comm (f := fun j i ↦ M j i)]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ congrFun (congrFun hM.eq j) i
/-- Total link weight is preserved by Stage 2 Louvain coarsening. -/
theorem sum_louvainCoarsenMatrix [Fintype C] :
    ∑ g : C, ∑ h : C, louvainCoarsenMatrix M c g h = ∑ i : V, ∑ j : V, M i j := by
  simp only [louvainCoarsenMatrix_apply]; exact sum_filter_double c M
/-- Weighted degree of supernode `g` in `louvainCoarsenMatrix M c`. -/
theorem louvainCoarsenMatrix_mulVec_one [Fintype C] (g : C) :
    (louvainCoarsenMatrix M c *ᵥ 1) g =
      ∑ i ∈ Finset.univ.filter (fun v ↦ c v = g), (M *ᵥ 1) i := by
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, louvainCoarsenMatrix_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ M i j)
/-- Exact modularity invariance under Stage 2 Louvain coarsening. -/
theorem weightedModularity_louvainCoarsen_eq {D : Type*} [Fintype C] [DecidableEq D]
    (c' : C → D) :
    weightedModularity (louvainCoarsenMatrix M c) c' = weightedModularity M (c' ∘ c) := by
  simp only [weightedModularity_def, sum_louvainCoarsenMatrix]; congr 1
  set twoL := ∑ i : V, ∑ j : V, M i j
  let term : V → V → ℝ := fun i j ↦
    (M i j - (M *ᵥ 1) i * (M *ᵥ 1) j / twoL) * (if c' (c i) = c' (c j) then 1 else 0)
  have hterm : ∀ g h : C, (louvainCoarsenMatrix M c g h -
      (louvainCoarsenMatrix M c *ᵥ 1) g * (louvainCoarsenMatrix M c *ᵥ 1) h / twoL) *
      (if c' g = c' h then 1 else 0) =
      ∑ i ∈ Finset.univ.filter (fun v ↦ c v = g),
        ∑ j ∈ Finset.univ.filter (fun v ↦ c v = h), term i j := fun g h ↦ by
    rw [louvainCoarsenMatrix_apply, louvainCoarsenMatrix_mulVec_one,
      louvainCoarsenMatrix_mulVec_one, Finset.sum_mul_sum]
    simp_rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; simp [term, hi, hj]
  simp_rw [hterm]; exact sum_filter_double c term
end LouvainDefs

/-- Weighted modularity of `G.adjMatrix ℝ` agrees with unweighted network `modularity G`. -/
theorem weightedModularity_adjMatrix_eq_modularity {V C : Type*} [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → C) :
    weightedModularity (G.adjMatrix ℝ) c = modularity G c := by
  have hdeg : ∀ i : V, (G.adjMatrix ℝ *ᵥ 1) i = (G.degree i : ℝ) := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using G.adjMatrix_mulVec_const_apply (a := (1 : ℝ)) (v := i)
  have htwoL : ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j = 2 * (G.edgeFinset.card : ℝ) := by
    have hsum : ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j = ∑ i : V, (G.degree i : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by simpa [Matrix.mulVec, dotProduct] using hdeg i
    rw [hsum]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp only [weightedModularity_def, modularity_def, htwoL]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hdeg i, hdeg j]
end LouvainCoarsening

end Papers.arxiv_2209_11617
