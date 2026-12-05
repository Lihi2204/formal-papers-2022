module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Wang, Zuozheng Zhang, Yuanqiu Huang,
   "The generalized 3-connectivity of burnt pancake graphs and godan graphs", arXiv:2211.05619
   (arXiv:2211.05619v1), https://arxiv.org/abs/2211.05619. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Burnt Pancake Graphs: Definition, Basic Parameters, and Cluster Decomposition

This module defines the $n$-dimensional burnt pancake graph $BP_n$ on `SignedPerm n` and
establishes its basic structural properties, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Definition and Cayley realization** (`burntPancakeGraph`, `burntPancakeGraph_eq_mulCayley`):
   `burntPancakeGraph n` has vertex set `SignedPerm n` with adjacency given by signed prefix
   reversals `u.reverseInterval ⟨0, i.pos⟩ i`, coinciding with `SimpleGraph.mulCayley` generated
   by `SignedPerm.signedRevRange ⟨0, i.pos⟩ i` (and `0` when `[NeZero n]`).
2. **Regularity, order, and edge count** (`burntPancakeGraph_isRegularOfDegree`,
   `card_verts_burntPancakeGraph`, `card_edgeFinset_burntPancakeGraph`): `burntPancakeGraph n` is
   $n$-regular with `2 ^ n * n!` vertices and `n * n! * 2 ^ (n - 1)` edges (for `1 ≤ n`).
3. **Cluster decomposition** (`ClusterLabel`, `clusterLabel`, `clusterVerts`, `outNeighbor`,
   `clusterIso`, `crossEdgeFinset`, `card_crossEdgeFinset`, `clusterLabel_outNeighbor_injective`):
   partitioning `burntPancakeGraph (n + 1)` by its rightmost signed entry into `2 * (n + 1)`
   induced clusters isomorphic to `burntPancakeGraph n`, cross-edge counts between distinct
   clusters in `burntPancakeGraph (n + 2)`, and distinctness of the clusters containing the
   out-neighbors of a closed cluster-neighborhood.

## Source correspondence

Corresponds to `arXiv:2211.05619` (`arXiv:2211.05619`,
`the_generalized_3-connectivity_of_burnt_pancake_graphs_and_godan_graphs.tex`):
- `\label{defBPn}`: `burntPancakeGraph`, `burntPancakeGraph_eq_mulCayley`,
  `burntPancakeGraph_eq_mulCayley_of_neZero`.
- `\label{lemBPn1}` parts (1) and (3): `burntPancakeGraph_isRegularOfDegree`,
  `card_verts_burntPancakeGraph`, `card_edgeFinset_burntPancakeGraph`, `card_crossEdgeFinset`.
- Cluster decomposition and `\label{lemBPn3}`: `ClusterLabel`, `negClusterLabel`, `clusterLabel`,
  `clusterVerts`, `outNeighbor`, `clusterIso`, `clusterLabel_outNeighbor_injective`,
  `card_image_clusterLabel_outNeighbor`, `card_image_clusterLabel_outNeighbor_closedNeighborhood`.
-/

public section

namespace Papers.arxiv_2211_05619

open SignedPerm SimpleGraph Finset

section BurntPancakeDef

variable {n : ℕ}

private lemma mkZero_le {n : ℕ} (k : Fin n) : (⟨0, k.pos⟩ : Fin n) ≤ k :=
  Fin.le_def.mpr (Nat.zero_le k.val)

/-- Reversing any nonempty prefix `[0, i]` of `u : SignedPerm n` produces a vertex distinct from
`u`. -/
theorem reverseInterval_mkZero_ne (u : SignedPerm n) (i : Fin n) :
    u.reverseInterval ⟨0, i.pos⟩ i ≠ u :=
  (isReversalStep_reverseInterval u (mkZero_le i)).ne.symm

/-- Reversing any prefix `[0, i]` of `u : SignedPerm n` (with `[NeZero n]`) produces a vertex
distinct from `u`. -/
theorem reverseInterval_zero_ne [NeZero n] (u : SignedPerm n) (i : Fin n) :
    u.reverseInterval 0 i ≠ u :=
  reverseInterval_mkZero_ne u i

/-- The $n$-dimensional burnt pancake graph $BP_n$ on `SignedPerm n`, where `u` and `v` are
adjacent if and only if `v` is obtained from `u` by a signed prefix reversal on `[0, i]`. -/
def burntPancakeGraph (n : ℕ) : SimpleGraph (SignedPerm n) where
  Adj u v := ∃ i : Fin n, v = u.reverseInterval ⟨0, i.pos⟩ i
  symm := ⟨fun _ _ ⟨i, h⟩ ↦ ⟨i, by rw [h, reverseInterval_reverseInterval]⟩⟩
  loopless := ⟨fun u ⟨i, h⟩ ↦ reverseInterval_mkZero_ne u i h.symm⟩

/-- Definitional unfolding of adjacency in `burntPancakeGraph n`. -/
theorem burntPancakeGraph_adj_def (n : ℕ) (u v : SignedPerm n) :
    (burntPancakeGraph n).Adj u v = (∃ i : Fin n, v = u.reverseInterval ⟨0, i.pos⟩ i) := by
  rfl

/-- Characterization of adjacency in `burntPancakeGraph n` for arbitrary `n`. -/
theorem burntPancakeGraph_adj_iff' (n : ℕ) (u v : SignedPerm n) :
    (burntPancakeGraph n).Adj u v ↔ ∃ i : Fin n, v = u.reverseInterval ⟨0, i.pos⟩ i := by
  exact Iff.rfl

/-- Characterization of adjacency in `burntPancakeGraph n` when `[NeZero n]`. -/
@[simp, grind =]
theorem burntPancakeGraph_adj_iff (n : ℕ) [NeZero n] (u v : SignedPerm n) :
    (burntPancakeGraph n).Adj u v ↔ ∃ i : Fin n, v = u.reverseInterval 0 i := by
  exact Iff.rfl

/-- Decidability of adjacency in `burntPancakeGraph n`. -/
instance instDecidableRelBurntPancakeGraphAdj (n : ℕ) :
    DecidableRel (burntPancakeGraph n).Adj :=
  fun u v ↦ decidable_of_iff (∃ i : Fin n, v = u.reverseInterval ⟨0, i.pos⟩ i)
    (burntPancakeGraph_adj_iff' n u v).symm

/-- Realization of `burntPancakeGraph n` as the Cayley graph on `SignedPerm n` generated by the
signed prefix reversals `SignedPerm.signedRevRange ⟨0, i.pos⟩ i`. -/
theorem burntPancakeGraph_eq_mulCayley (n : ℕ) :
    burntPancakeGraph n =
      SimpleGraph.mulCayley
        (Set.range fun i : Fin n ↦ SignedPerm.signedRevRange ⟨0, i.pos⟩ i) := by
  refine SimpleGraph.ext (funext₂ fun u v ↦ propext ?_)
  rw [burntPancakeGraph_adj_iff', SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨(reverseInterval_mkZero_ne u i).symm, Or.inl ⟨i, ?_⟩⟩
    rw [reverseInterval_eq_mul_signedRevRange, inv_mul_cancel_left]
  · rintro ⟨_, ⟨i, hi⟩ | ⟨i, hi⟩⟩
    · dsimp only at hi
      refine ⟨i, ?_⟩
      rw [reverseInterval_eq_mul_signedRevRange, hi, mul_inv_cancel_left]
    · dsimp only at hi
      refine ⟨i, ?_⟩
      have hvu : u = v * signedRevRange ⟨0, i.pos⟩ i := by rw [hi, mul_inv_cancel_left]
      rw [hvu, reverseInterval_eq_mul_signedRevRange, mul_assoc, signedRevRange_mul_self, mul_one]

/-- Cayley-graph realization of `burntPancakeGraph n` with `0 : Fin n` when `[NeZero n]`. -/
theorem burntPancakeGraph_eq_mulCayley_of_neZero (n : ℕ) [NeZero n] :
    burntPancakeGraph n =
      SimpleGraph.mulCayley (Set.range fun i : Fin n ↦ SignedPerm.signedRevRange 0 i) :=
  burntPancakeGraph_eq_mulCayley n

end BurntPancakeDef

section RegularityAndCounts

variable {n : ℕ}

/-- Distinct prefix reversal indices produce distinct neighbors of `u` in
`burntPancakeGraph n`. -/
theorem reverseInterval_mkZero_injective (u : SignedPerm n) :
    Function.Injective (fun i : Fin n ↦ u.reverseInterval ⟨0, i.pos⟩ i) := by
  intro i j hij
  dsimp only at hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hp : (u.reverseInterval ⟨0, i.pos⟩ i).perm j =
        (u.reverseInterval ⟨0, j.pos⟩ j).perm j := by rw [hij]
    have hnot : ¬ ((⟨0, i.pos⟩ : Fin n) ≤ j ∧ j ≤ i) := fun h ↦ not_lt_of_ge h.2 hlt
    simp only [reverseInterval_perm, Equiv.Perm.mul_apply,
      revRangePerm_apply_of_not_mem hnot, revRangePerm_apply_right (mkZero_le j)] at hp
    have hj0 : j = ⟨0, j.pos⟩ := u.perm.injective hp
    have hval : j.val = 0 := congrArg Fin.val hj0
    have hlt' : i.val < j.val := hlt
    omega
  · rfl
  · have hp : (u.reverseInterval ⟨0, i.pos⟩ i).perm i =
        (u.reverseInterval ⟨0, j.pos⟩ j).perm i := by rw [hij]
    have hnot : ¬ ((⟨0, j.pos⟩ : Fin n) ≤ i ∧ i ≤ j) := fun h ↦ not_lt_of_ge h.2 hgt
    simp only [reverseInterval_perm, Equiv.Perm.mul_apply,
      revRangePerm_apply_right (mkZero_le i), revRangePerm_apply_of_not_mem hnot] at hp
    have hi0 : (⟨0, i.pos⟩ : Fin n) = i := u.perm.injective hp
    have hval : 0 = i.val := congrArg Fin.val hi0
    have hgt' : j.val < i.val := hgt
    omega

/-- Injectivity of prefix reversals `i ↦ u.reverseInterval 0 i` when `[NeZero n]`. -/
theorem reverseInterval_zero_injective [NeZero n] (u : SignedPerm n) :
    Function.Injective (fun i : Fin n ↦ u.reverseInterval 0 i) :=
  reverseInterval_mkZero_injective u

/-- Explicit description of the neighbor finset of `u` in `burntPancakeGraph n`. -/
theorem neighborFinset_burntPancakeGraph (u : SignedPerm n) :
    (burntPancakeGraph n).neighborFinset u =
      Finset.univ.image (fun i : Fin n ↦ u.reverseInterval ⟨0, i.pos⟩ i) := by
  ext v
  simp only [mem_neighborFinset, burntPancakeGraph_adj_iff', mem_image, mem_univ, true_and]
  exact exists_congr fun _ ↦ eq_comm

/-- The burnt pancake graph `burntPancakeGraph n` is `n`-regular. -/
theorem burntPancakeGraph_isRegularOfDegree (n : ℕ) :
    (burntPancakeGraph n).IsRegularOfDegree n := by
  intro u
  rw [← card_neighborFinset_eq_degree, neighborFinset_burntPancakeGraph,
    card_image_of_injective _ (reverseInterval_mkZero_injective u), card_fin]

/-- The number of vertices of `burntPancakeGraph n` is `2 ^ n * n!`. -/
theorem card_verts_burntPancakeGraph (n : ℕ) :
    Fintype.card (SignedPerm n) = 2 ^ n * n.factorial :=
  SignedPerm.card_eq n

/-- For `1 ≤ n`, `burntPancakeGraph n` has `n * n! * 2 ^ (n - 1)` edges. -/
theorem card_edgeFinset_burntPancakeGraph (n : ℕ) (hn : 1 ≤ n) :
    #(burntPancakeGraph n).edgeFinset = n * n.factorial * 2 ^ (n - 1) := by
  rcases n with _ | m
  · omega
  have hsum := (burntPancakeGraph (m + 1)).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ u : SignedPerm (m + 1), (burntPancakeGraph (m + 1)).degree u =
      2 ^ (m + 1) * (m + 1).factorial * (m + 1) := by
    rw [Finset.sum_congr rfl fun u _ ↦ (burntPancakeGraph_isRegularOfDegree (m + 1)).degree_eq u,
      Finset.sum_const, Finset.card_univ, card_verts_burntPancakeGraph (m + 1), smul_eq_mul]
  rw [hdeg, pow_succ'] at hsum
  have h2 : 2 * #(burntPancakeGraph (m + 1)).edgeFinset =
      2 * ((m + 1) * (m + 1).factorial * 2 ^ m) := by
    rw [← hsum]
    ring
  simpa using Nat.eq_of_mul_eq_mul_left (by decide) h2

end RegularityAndCounts

section ClusterDecomposition

/-- Label of a cluster of `burntPancakeGraph n`, recording the absolute index in `Fin n` and the
sign bit (`true` for negative) at the rightmost coordinate. -/
abbrev ClusterLabel (n : ℕ) := Fin n × Bool

/-- Negating a cluster label flips its sign bit while preserving its absolute symbol. -/
def negClusterLabel {n : ℕ} (j : ClusterLabel n) : ClusterLabel n := (j.1, !j.2)

/-- Definitional formula for `negClusterLabel`. -/
theorem negClusterLabel_def {n : ℕ} (j : ClusterLabel n) :
    negClusterLabel j = (j.1, !j.2) := by rfl

/-- The first coordinate of `negClusterLabel j` agrees with `j.1`. -/
@[simp, grind =]
theorem negClusterLabel_fst {n : ℕ} (j : ClusterLabel n) :
    (negClusterLabel j).1 = j.1 := by rfl

/-- The second coordinate of `negClusterLabel j` is `!j.2`. -/
@[simp, grind =]
theorem negClusterLabel_snd {n : ℕ} (j : ClusterLabel n) :
    (negClusterLabel j).2 = !j.2 := by rfl

/-- Negating a cluster label twice returns the original label. -/
@[simp, grind =]
theorem negClusterLabel_negClusterLabel {n : ℕ} (j : ClusterLabel n) :
    negClusterLabel (negClusterLabel j) = j := by
  ext <;> simp

/-- `negClusterLabel` is an involution on `ClusterLabel n`. -/
theorem negClusterLabel_involutive (n : ℕ) :
    Function.Involutive (negClusterLabel (n := n)) :=
  negClusterLabel_negClusterLabel

/-- `negClusterLabel` is injective on `ClusterLabel n`. -/
theorem negClusterLabel_injective (n : ℕ) :
    Function.Injective (negClusterLabel (n := n)) :=
  (negClusterLabel_involutive n).injective

/-- Every cluster label differs from its negation. -/
theorem negClusterLabel_ne {n : ℕ} (j : ClusterLabel n) : negClusterLabel j ≠ j := by
  intro h
  have hs := congrArg Prod.snd h
  simp only [negClusterLabel_snd] at hs
  cases hb : j.2 <;> simp [hb] at hs

/-- Equality characterization for `negClusterLabel`. -/
@[simp]
theorem negClusterLabel_eq_iff {n : ℕ} {i j : ClusterLabel n} :
    negClusterLabel i = j ↔ i = negClusterLabel j :=
  ⟨fun h ↦ by rw [← h, negClusterLabel_negClusterLabel],
   fun h ↦ by rw [h, negClusterLabel_negClusterLabel]⟩

/-- The cluster label of `x : SignedPerm (n + 1)`, given by its rightmost entry
`(x.perm (Fin.last n), x.sign (Fin.last n))`. -/
def clusterLabel {n : ℕ} (x : SignedPerm (n + 1)) : ClusterLabel (n + 1) :=
  (x.perm (Fin.last n), x.sign (Fin.last n))

/-- Definitional formula for `clusterLabel`. -/
theorem clusterLabel_def {n : ℕ} (x : SignedPerm (n + 1)) :
    clusterLabel x = (x.perm (Fin.last n), x.sign (Fin.last n)) := by rfl

/-- First coordinate of `clusterLabel x`. -/
@[simp, grind =]
theorem clusterLabel_fst {n : ℕ} (x : SignedPerm (n + 1)) :
    (clusterLabel x).1 = x.perm (Fin.last n) := by rfl

/-- Second coordinate of `clusterLabel x`. -/
@[simp, grind =]
theorem clusterLabel_snd {n : ℕ} (x : SignedPerm (n + 1)) :
    (clusterLabel x).2 = x.sign (Fin.last n) := by rfl

/-- The vertex set of the cluster of `burntPancakeGraph (n + 1)` with label `j`. -/
def clusterVerts (n : ℕ) (j : ClusterLabel (n + 1)) : Set (SignedPerm (n + 1)) :=
  {x | clusterLabel x = j}

/-- Definitional formula for `clusterVerts`. -/
theorem clusterVerts_def (n : ℕ) (j : ClusterLabel (n + 1)) :
    clusterVerts n j = {x | clusterLabel x = j} := by rfl

/-- Membership characterization for `clusterVerts`. -/
@[simp, grind =]
theorem mem_clusterVerts_iff {n : ℕ} {j : ClusterLabel (n + 1)} {x : SignedPerm (n + 1)} :
    x ∈ clusterVerts n j ↔ clusterLabel x = j := by exact Iff.rfl

/-- Decidable membership predicate for `clusterVerts`. -/
instance instDecidablePredMemClusterVerts (n : ℕ) (j : ClusterLabel (n + 1)) :
    DecidablePred (· ∈ clusterVerts n j) :=
  fun x ↦ inferInstanceAs (Decidable (clusterLabel x = j))

/-- Every vertex belongs to the cluster indexed by its own `clusterLabel`. -/
theorem mem_clusterVerts_self {n : ℕ} (x : SignedPerm (n + 1)) :
    x ∈ clusterVerts n (clusterLabel x) := by rfl

/-- Distinct cluster labels give disjoint vertex sets. -/
theorem clusterVerts_disjoint {n : ℕ} {i j : ClusterLabel (n + 1)} (hij : i ≠ j) :
    Disjoint (clusterVerts n i) (clusterVerts n j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact hij ((mem_clusterVerts_iff.mp hxi).symm.trans (mem_clusterVerts_iff.mp hxj))

/-- The out-neighbor of `x : SignedPerm (n + 1)` obtained by reversing the full array
`[0, Fin.last n]`. -/
def outNeighbor {n : ℕ} (x : SignedPerm (n + 1)) : SignedPerm (n + 1) :=
  x.reverseInterval 0 (Fin.last n)

/-- Definitional formula for `outNeighbor`. -/
theorem outNeighbor_def {n : ℕ} (x : SignedPerm (n + 1)) :
    outNeighbor x = x.reverseInterval 0 (Fin.last n) := by rfl

/-- Applying `outNeighbor` twice returns the original vertex. -/
@[simp, grind =]
theorem outNeighbor_outNeighbor {n : ℕ} (x : SignedPerm (n + 1)) :
    outNeighbor (outNeighbor x) = x :=
  x.reverseInterval_reverseInterval 0 (Fin.last n)

/-- `outNeighbor` is an involution on `SignedPerm (n + 1)`. -/
theorem outNeighbor_involutive (n : ℕ) : Function.Involutive (outNeighbor (n := n)) :=
  outNeighbor_outNeighbor

/-- `outNeighbor` is injective on `SignedPerm (n + 1)`. -/
theorem outNeighbor_injective (n : ℕ) : Function.Injective (outNeighbor (n := n)) :=
  (outNeighbor_involutive n).injective

/-- Every vertex `x` is adjacent to `outNeighbor x` in `burntPancakeGraph (n + 1)`. -/
theorem outNeighbor_adj {n : ℕ} (x : SignedPerm (n + 1)) :
    (burntPancakeGraph (n + 1)).Adj x (outNeighbor x) :=
  ⟨Fin.last n, by rfl⟩

/-- `outNeighbor x` is distinct from `x`. -/
theorem outNeighbor_ne {n : ℕ} (x : SignedPerm (n + 1)) : outNeighbor x ≠ x :=
  reverseInterval_zero_ne x (Fin.last n)

/-- Cluster label of `outNeighbor x`: its rightmost entry comes from the negated first entry of
`x`. -/
@[simp, grind =]
theorem clusterLabel_outNeighbor {n : ℕ} (x : SignedPerm (n + 1)) :
    clusterLabel (outNeighbor x) = (x.perm 0, !(x.sign 0)) := by
  simp [clusterLabel_def, outNeighbor_def, revRangePerm_apply_right (Fin.zero_le (Fin.last n))]

/-- `outNeighbor x` never lies in the same cluster as `x`. -/
theorem outNeighbor_ne_cluster {n : ℕ} (x : SignedPerm (n + 1)) :
    clusterLabel (outNeighbor x) ≠ clusterLabel x := by
  intro h
  rw [clusterLabel_outNeighbor, clusterLabel_def, Prod.mk.injEq] at h
  rcases h with ⟨hp, hs⟩
  have h0 : (0 : Fin (n + 1)) = Fin.last n := x.perm.injective hp
  rw [← h0] at hs
  cases hb : x.sign 0 <;> simp [hb] at hs

/-- `outNeighbor x` does not belong to `clusterVerts n j` when `x ∈ clusterVerts n j`. -/
theorem outNeighbor_notMem_clusterVerts {n : ℕ} {j : ClusterLabel (n + 1)}
    {x : SignedPerm (n + 1)} (hx : x ∈ clusterVerts n j) :
    outNeighbor x ∉ clusterVerts n j := by
  intro hmem
  exact outNeighbor_ne_cluster x
    ((mem_clusterVerts_iff.mp hmem).trans (mem_clusterVerts_iff.mp hx).symm)

/-- A prefix reversal strictly shorter than `n + 1` fixes the cluster label. -/
@[simp, grind =]
theorem clusterLabel_reverseInterval_castSucc {n : ℕ} (x : SignedPerm (n + 1)) (i : Fin n) :
    clusterLabel (x.reverseInterval 0 i.castSucc) = clusterLabel x := by
  have hnot : ¬ ((0 : Fin (n + 1)) ≤ Fin.last n ∧ Fin.last n ≤ i.castSucc) :=
    fun h ↦ not_lt_of_ge h.2 (Fin.castSucc_lt_last i)
  simp [clusterLabel_def, revRangePerm_apply_of_not_mem hnot]

/-- A prefix reversal `x.reverseInterval 0 i.castSucc` remains in the same cluster as `x`. -/
theorem reverseInterval_castSucc_mem_clusterVerts {n : ℕ} {j : ClusterLabel (n + 1)}
    {x : SignedPerm (n + 1)} (hx : x ∈ clusterVerts n j) (i : Fin n) :
    x.reverseInterval 0 i.castSucc ∈ clusterVerts n j := by
  rwa [mem_clusterVerts_iff, clusterLabel_reverseInterval_castSucc, ← mem_clusterVerts_iff]

/-- Two vertices in the same cluster `clusterVerts n j` are adjacent iff one is obtained from
the other by a prefix reversal of length `≤ n` (`i.castSucc` for `i : Fin n`). -/
theorem adj_clusterVerts_iff {n : ℕ} {j : ClusterLabel (n + 1)}
    {x y : SignedPerm (n + 1)} (hx : x ∈ clusterVerts n j) (hy : y ∈ clusterVerts n j) :
    (burntPancakeGraph (n + 1)).Adj x y ↔ ∃ i : Fin n, y = x.reverseInterval 0 i.castSucc := by
  rw [burntPancakeGraph_adj_iff]
  constructor
  · rintro ⟨k, rfl⟩
    revert hy
    refine Fin.lastCases ?_ (fun i _ ↦ ⟨i, rfl⟩) k
    intro hy
    exact absurd hy (outNeighbor_notMem_clusterVerts hx)
  · rintro ⟨i, rfl⟩
    exact ⟨i.castSucc, rfl⟩

/-- `outNeighbor x` is the unique neighbor of `x` outside `clusterVerts n (clusterLabel x)`. -/
theorem adj_and_clusterLabel_ne_iff {n : ℕ} {x y : SignedPerm (n + 1)} :
    ((burntPancakeGraph (n + 1)).Adj x y ∧ clusterLabel x ≠ clusterLabel y) ↔
      y = outNeighbor x := by
  rw [burntPancakeGraph_adj_iff]
  constructor
  · rintro ⟨⟨k, rfl⟩, hne⟩
    revert hne
    refine Fin.lastCases (fun _ ↦ rfl) (fun i hne ↦ ?_) k
    exfalso
    apply hne
    rw [clusterLabel_reverseInterval_castSucc]
  · rintro rfl
    exact ⟨(burntPancakeGraph_adj_iff (n + 1) x (outNeighbor x)).mp (outNeighbor_adj x),
      (outNeighbor_ne_cluster x).symm⟩

end ClusterDecomposition

section ClusterIsomorphism

private def liftPerm {n : ℕ} (p : Fin (n + 1)) (q : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquivLast.trans (Equiv.optionCongr q)).trans (finSuccEquiv' p).symm

private lemma liftPerm_last {n : ℕ} (p : Fin (n + 1)) (q : Equiv.Perm (Fin n)) :
    liftPerm p q (Fin.last n) = p := by
  simp [liftPerm]

private lemma liftPerm_castSucc {n : ℕ} (p : Fin (n + 1)) (q : Equiv.Perm (Fin n)) (k : Fin n) :
    liftPerm p q k.castSucc = p.succAbove (q k) := by
  simp [liftPerm]

private def restrictPermSub {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    (hπ : π (Fin.last n) = p) :
    {u : Fin (n + 1) // u ≠ Fin.last n} ≃ {v : Fin (n + 1) // v ≠ p} where
  toFun u := ⟨π u.1, fun h ↦ u.2 (π.injective (h.trans hπ.symm))⟩
  invFun v := ⟨π.symm v.1, fun h ↦ v.2 (by
    calc v.1 = π (π.symm v.1) := (π.apply_symm_apply v.1).symm
      _ = π (Fin.last n) := congrArg π h
      _ = p := hπ)⟩
  left_inv u := Subtype.ext (π.symm_apply_apply u.1)
  right_inv v := Subtype.ext (π.apply_symm_apply v.1)

private def dropLastPerm {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    (hπ : π (Fin.last n) = p) : Equiv.Perm (Fin n) :=
  ((finSuccAboveEquiv (Fin.last n)).trans (restrictPermSub p π hπ)).trans
    (finSuccAboveEquiv p).symm

private lemma dropLastPerm_liftPerm {n : ℕ} (p : Fin (n + 1)) (q : Equiv.Perm (Fin n)) :
    dropLastPerm p (liftPerm p q) (liftPerm_last p q) = q := by
  refine Equiv.Perm.ext fun k ↦ ?_
  have h1 : (finSuccAboveEquiv (Fin.last n)) k = ⟨k.castSucc, Fin.castSucc_ne_last k⟩ :=
    Subtype.ext (by simp [finSuccAboveEquiv_apply, Fin.succAbove_last])
  simp only [dropLastPerm, Equiv.trans_apply, h1, restrictPermSub, Equiv.coe_fn_mk]
  exact (finSuccAboveEquiv p).symm_apply_eq.mpr
    (Subtype.ext (by simpa [finSuccAboveEquiv_apply] using liftPerm_castSucc p q k))

private lemma liftPerm_dropLastPerm {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    (hπ : π (Fin.last n) = p) :
    liftPerm p (dropLastPerm p π hπ) = π := by
  refine Equiv.Perm.ext fun u ↦ ?_
  refine Fin.lastCases ?_ (fun k ↦ ?_) u
  · rw [liftPerm_last, hπ]
  · rw [liftPerm_castSucc]
    have hsucc : p.succAbove (dropLastPerm p π hπ k) =
        ((finSuccAboveEquiv p) (dropLastPerm p π hπ k)).1 := rfl
    rw [hsucc]
    simp only [dropLastPerm, Equiv.trans_apply, (finSuccAboveEquiv p).apply_symm_apply,
      restrictPermSub, Equiv.coe_fn_mk, finSuccAboveEquiv_apply, Fin.succAbove_last]

private lemma revRangePerm_castSucc_castSucc {n : ℕ} [NeZero n] (i k : Fin n) :
    revRangePerm 0 i.castSucc k.castSucc = (revRangePerm 0 i k).castSucc := by
  by_cases hk : k ≤ i
  · have hk' : (0 : Fin (n + 1)) ≤ k.castSucc ∧ k.castSucc ≤ i.castSucc :=
      ⟨Fin.zero_le _, Fin.castSucc_le_castSucc_iff.mpr hk⟩
    ext
    simp [val_revRangePerm, hk, hk']
  · have hnot1 : ¬ ((0 : Fin n) ≤ k ∧ k ≤ i) := fun h ↦ hk h.2
    have hnot2 : ¬ ((0 : Fin (n + 1)) ≤ k.castSucc ∧ k.castSucc ≤ i.castSucc) :=
      fun h ↦ hk (Fin.castSucc_le_castSucc_iff.mp h.2)
    rw [revRangePerm_apply_of_not_mem hnot1, revRangePerm_apply_of_not_mem hnot2]

private lemma revRangePerm_castSucc_last {n : ℕ} (i : Fin n) :
    revRangePerm 0 i.castSucc (Fin.last n) = Fin.last n :=
  revRangePerm_apply_of_not_mem (fun h ↦ not_lt_of_ge h.2 (Fin.castSucc_lt_last i))

private lemma liftPerm_mul_revRangePerm {n : ℕ} [NeZero n] (p : Fin (n + 1))
    (q : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPerm p (q * revRangePerm 0 i) = liftPerm p q * revRangePerm 0 i.castSucc := by
  refine Equiv.Perm.ext fun u ↦ ?_
  refine Fin.lastCases ?_ (fun k ↦ ?_) u
  · simp [Equiv.Perm.mul_apply, revRangePerm_castSucc_last, liftPerm_last]
  · simp [Equiv.Perm.mul_apply, revRangePerm_castSucc_castSucc, liftPerm_castSucc]

private def liftSignedPerm {n : ℕ} (j : ClusterLabel (n + 1)) (y : SignedPerm n) :
    SignedPerm (n + 1) :=
  ⟨liftPerm j.1 y.perm, Fin.lastCases j.2 y.sign⟩

private lemma liftSignedPerm_mem {n : ℕ} (j : ClusterLabel (n + 1)) (y : SignedPerm n) :
    liftSignedPerm j y ∈ clusterVerts n j := by
  rw [mem_clusterVerts_iff, clusterLabel_def]
  exact Prod.ext (liftPerm_last j.1 y.perm) (by simp [liftSignedPerm])

private lemma liftSignedPerm_reverseInterval {n : ℕ} [NeZero n] (j : ClusterLabel (n + 1))
    (y : SignedPerm n) (i : Fin n) :
    liftSignedPerm j (y.reverseInterval 0 i) =
      (liftSignedPerm j y).reverseInterval 0 i.castSucc := by
  refine SignedPerm.ext ?_ (funext fun u ↦ ?_)
  · exact liftPerm_mul_revRangePerm j.1 y.perm i
  · refine Fin.lastCases ?_ (fun k ↦ ?_) u
    · have hnot : ¬ ((0 : Fin (n + 1)) ≤ Fin.last n ∧ Fin.last n ≤ i.castSucc) :=
        fun h ↦ not_lt_of_ge h.2 (Fin.castSucc_lt_last i)
      simp only [liftSignedPerm, reverseInterval_sign, Fin.lastCases_last,
        revRangePerm_castSucc_last]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    · simp only [liftSignedPerm, reverseInterval_sign, Fin.lastCases_castSucc,
        revRangePerm_castSucc_castSucc, Fin.zero_le, true_and, Fin.castSucc_le_castSucc_iff]

private def clusterEquiv {n : ℕ} (j : ClusterLabel (n + 1)) :
    SignedPerm n ≃ clusterVerts n j where
  toFun y := ⟨liftSignedPerm j y, liftSignedPerm_mem j y⟩
  invFun x := ⟨dropLastPerm j.1 x.1.perm (congrArg Prod.fst (mem_clusterVerts_iff.mp x.2)),
    fun k ↦ x.1.sign k.castSucc⟩
  left_inv y := by
    refine SignedPerm.ext (dropLastPerm_liftPerm j.1 y.perm) (funext fun k ↦ ?_)
    simp [liftSignedPerm]
  right_inv x := by
    refine Subtype.ext (SignedPerm.ext ?_ (funext fun u ↦ ?_))
    · exact liftPerm_dropLastPerm j.1 x.1.perm (congrArg Prod.fst (mem_clusterVerts_iff.mp x.2))
    · refine Fin.lastCases ?_ (fun k ↦ ?_) u
      · simpa [liftSignedPerm] using (congrArg Prod.snd (mem_clusterVerts_iff.mp x.2)).symm
      · simp [liftSignedPerm]

/-- Each cluster of `burntPancakeGraph (n + 1)` induced on `clusterVerts n j` is isomorphic to
`burntPancakeGraph n`. -/
def clusterIso (n : ℕ) (j : ClusterLabel (n + 1)) :
    (burntPancakeGraph (n + 1)).induce (clusterVerts n j) ≃g burntPancakeGraph n :=
  RelIso.symm
    { toEquiv := clusterEquiv j
      map_rel_iff' := by
        intro y₁ y₂
        change (burntPancakeGraph (n + 1)).Adj (liftSignedPerm j y₁) (liftSignedPerm j y₂) ↔
          (burntPancakeGraph n).Adj y₁ y₂
        rw [adj_clusterVerts_iff (liftSignedPerm_mem j y₁) (liftSignedPerm_mem j y₂),
          burntPancakeGraph_adj_iff']
        refine exists_congr fun i ↦ ?_
        have : NeZero n := ⟨Nat.ne_of_gt i.pos⟩
        have hzero : (⟨0, i.pos⟩ : Fin n) = 0 := rfl
        rw [hzero, ← liftSignedPerm_reverseInterval]
        exact
          ⟨fun h ↦ (clusterEquiv j).injective (Subtype.ext h),
           fun h ↦ congrArg (fun z ↦ (clusterEquiv j z).1) h⟩ }

/-- The number of cluster labels for `burntPancakeGraph n` is `2 * n`. -/
theorem card_clusterLabel (n : ℕ) : Fintype.card (ClusterLabel n) = 2 * n := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Every cluster vertex set `clusterVerts n j` is nonempty. -/
theorem clusterVerts_nonempty (n : ℕ) (j : ClusterLabel (n + 1)) :
    (clusterVerts n j).Nonempty :=
  ⟨((clusterIso n j).symm 1).1, ((clusterIso n j).symm 1).2⟩

/-- Every cluster of `burntPancakeGraph (n + 1)` has `2 ^ n * n!` vertices. -/
theorem card_clusterVerts (n : ℕ) (j : ClusterLabel (n + 1)) :
    Fintype.card (clusterVerts n j) = 2 ^ n * n.factorial :=
  (Fintype.card_congr (clusterIso n j).toEquiv).trans (card_verts_burntPancakeGraph n)

private lemma clusterIso_symm_perm_zero {n : ℕ} (j : ClusterLabel (n + 2))
    (w : SignedPerm (n + 1)) :
    ((clusterIso (n + 1) j).symm w).1.perm 0 = j.1.succAbove (w.perm 0) := by
  change liftPerm j.1 w.perm (0 : Fin (n + 2)) = j.1.succAbove (w.perm 0)
  have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  rw [h0, liftPerm_castSucc]

private lemma clusterIso_symm_sign_zero {n : ℕ} (j : ClusterLabel (n + 2))
    (w : SignedPerm (n + 1)) :
    ((clusterIso (n + 1) j).symm w).1.sign 0 = w.sign 0 := by
  change Fin.lastCases j.2 w.sign (0 : Fin (n + 2)) = w.sign 0
  have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  rw [h0, Fin.lastCases_castSucc]

end ClusterIsomorphism

section CrossEdgesAndNeighborhood

/-- The finset of cross edges between clusters `i` and `j` in `burntPancakeGraph (n + 2)`. -/
def crossEdgeFinset (n : ℕ) (i j : ClusterLabel (n + 2)) :
    Finset (Sym2 (SignedPerm (n + 2))) :=
  (burntPancakeGraph (n + 2)).edgeFinset.filter fun e ↦
    ∃ u ∈ clusterVerts (n + 1) i, ∃ v ∈ clusterVerts (n + 1) j, e = s(u, v)

/-- Definitional formula for `crossEdgeFinset`. -/
theorem crossEdgeFinset_def (n : ℕ) (i j : ClusterLabel (n + 2)) :
    crossEdgeFinset n i j = (burntPancakeGraph (n + 2)).edgeFinset.filter fun e ↦
      ∃ u ∈ clusterVerts (n + 1) i, ∃ v ∈ clusterVerts (n + 1) j, e = s(u, v) := by
  rfl

/-- Membership characterization for `crossEdgeFinset`. -/
@[simp, grind =]
theorem mem_crossEdgeFinset_iff {n : ℕ} {i j : ClusterLabel (n + 2)}
    {e : Sym2 (SignedPerm (n + 2))} :
    e ∈ crossEdgeFinset n i j ↔ e ∈ (burntPancakeGraph (n + 2)).edgeFinset ∧
      ∃ u ∈ clusterVerts (n + 1) i, ∃ v ∈ clusterVerts (n + 1) j, e = s(u, v) :=
  Finset.mem_filter

/-- Bijection between cross edges from `i` to `j` (`i ≠ j`) and vertices in cluster `i` whose
out-neighbor lies in cluster `j`. -/
theorem card_crossEdgeFinset_eq_card_filter {n : ℕ} {i j : ClusterLabel (n + 2)}
    (hij : i ≠ j) :
    #(crossEdgeFinset n i j) =
      #((Finset.univ : Finset (SignedPerm (n + 2))).filter fun u ↦
        clusterLabel u = i ∧ clusterLabel (outNeighbor u) = j) := by
  symm
  refine Finset.card_bij (fun u _ ↦ s(u, outNeighbor u)) ?_ ?_ ?_
  · intro u hu
    rw [mem_filter] at hu
    rw [mem_crossEdgeFinset_iff, mem_edgeFinset, mem_edgeSet]
    exact ⟨outNeighbor_adj u, u, hu.2.1, outNeighbor u, hu.2.2, rfl⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [mem_filter] at hu₁ hu₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rfl
    · exfalso
      exact hij (hu₁.2.1.symm.trans hu₂.2.2)
  · intro e he
    rw [mem_crossEdgeFinset_iff] at he
    rcases he with ⟨hedge, u, hu, v, hv, rfl⟩
    rw [mem_edgeFinset, mem_edgeSet] at hedge
    have huv : v = outNeighbor u :=
      adj_and_clusterLabel_ne_iff.mp ⟨hedge, fun h ↦ hij (hu.symm.trans (h.trans hv))⟩
    subst huv
    exact ⟨u, mem_filter.mpr ⟨mem_univ u, hu, hv⟩, rfl⟩

/-- Number of vertices in cluster `i` of `burntPancakeGraph (n + 2)` whose out-neighbor lies in
a distinct cluster `j`: `0` if `i = negClusterLabel j`, and `n! * 2 ^ n` otherwise. -/
theorem card_filter_clusterLabel_outNeighbor {n : ℕ} {i j : ClusterLabel (n + 2)}
    (hij : i ≠ j) :
    #((Finset.univ : Finset (SignedPerm (n + 2))).filter fun u ↦
      clusterLabel u = i ∧ clusterLabel (outNeighbor u) = j) =
      if i = negClusterLabel j then 0 else n.factorial * 2 ^ n := by
  split_ifs with hineg
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ h
    have hp : u.perm (Fin.last (n + 1)) = u.perm 0 := by
      have h1 : (clusterLabel u).1 = i.1 := congrArg Prod.fst h.1
      have h2 : (clusterLabel (outNeighbor u)).1 = j.1 := congrArg Prod.fst h.2
      rw [clusterLabel_fst] at h1
      rw [clusterLabel_outNeighbor] at h2
      rw [h1, hineg, negClusterLabel_fst, ← h2]
    have hlast0 : Fin.last (n + 1) = (0 : Fin (n + 2)) := u.perm.injective hp
    have hval := congrArg Fin.val hlast0
    simp at hval
  · have h1 : j.1 ≠ i.1 := by
      intro hfst
      rcases Bool.eq_or_eq_not i.2 j.2 with hsnd | hsnd
      · exact hij (Prod.ext hfst.symm hsnd)
      · exact hineg (Prod.ext hfst.symm hsnd)
    obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq h1
    let lbl : ClusterLabel (n + 1) := (j₀, j.2)
    let S : Set (SignedPerm (n + 2)) :=
      {u | clusterLabel u = i ∧ clusterLabel (outNeighbor u) = j}
    have hcard_filter :
        #((Finset.univ : Finset (SignedPerm (n + 2))).filter fun u ↦
          clusterLabel u = i ∧ clusterLabel (outNeighbor u) = j) = Fintype.card S := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨u, hu⟩ ↦ ⟨u, (mem_filter.mp hu).2⟩
          invFun := fun ⟨u, hu⟩ ↦ ⟨u, mem_filter.mpr ⟨mem_univ u, hu⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hequiv : S ≃ clusterVerts n lbl :=
      { toFun := fun ⟨u, hu⟩ ↦
          ⟨outNeighbor ((clusterIso (n + 1) i ⟨u, hu.1⟩)), by
            rw [mem_clusterVerts_iff, clusterLabel_outNeighbor]
            let w : SignedPerm (n + 1) := clusterIso (n + 1) i ⟨u, hu.1⟩
            have hu_eq : ((clusterIso (n + 1) i).symm w).1 = u :=
              congrArg Subtype.val ((clusterIso (n + 1) i).symm_apply_apply ⟨u, hu.1⟩)
            have hu2 : (u.perm 0, !(u.sign 0)) = j := by
              simpa [clusterLabel_outNeighbor] using hu.2
            have hperm0 : i.1.succAbove (w.perm 0) = j.1 := by
              rw [← clusterIso_symm_perm_zero i w, hu_eq]
              exact congrArg Prod.fst hu2
            have hsign0 : (!w.sign 0) = j.2 := by
              rw [← clusterIso_symm_sign_zero i w, hu_eq]
              exact congrArg Prod.snd hu2
            exact Prod.ext (i.1.succAbove_right_injective (hperm0.trans hj₀.symm)) hsign0⟩
        invFun := fun ⟨v, hv⟩ ↦
          ⟨((clusterIso (n + 1) i).symm (outNeighbor v)).1, by
            refine ⟨((clusterIso (n + 1) i).symm (outNeighbor v)).2, ?_⟩
            rw [clusterLabel_outNeighbor, clusterIso_symm_perm_zero,
              clusterIso_symm_sign_zero i (outNeighbor v)]
            have hv' : clusterLabel v = lbl := mem_clusterVerts_iff.mp hv
            have hv_out : clusterLabel (outNeighbor (outNeighbor v)) = lbl := by
              rwa [outNeighbor_outNeighbor]
            rw [clusterLabel_outNeighbor] at hv_out
            have hvp : (outNeighbor v).perm 0 = j₀ := congrArg Prod.fst hv_out
            have hvs : (!(outNeighbor v).sign 0) = j.2 := congrArg Prod.snd hv_out
            exact Prod.ext (by rw [hvp, hj₀]) hvs⟩
        left_inv := fun ⟨u, hu⟩ ↦ by
          ext : 1
          change ((clusterIso (n + 1) i).symm
            (outNeighbor (outNeighbor (clusterIso (n + 1) i ⟨u, hu.1⟩)))).1 = u
          rw [outNeighbor_outNeighbor, RelIso.symm_apply_apply]
        right_inv := fun ⟨v, hv⟩ ↦ by
          ext : 1
          change outNeighbor (clusterIso (n + 1) i
            ((clusterIso (n + 1) i).symm (outNeighbor v))) = v
          rw [RelIso.apply_symm_apply, outNeighbor_outNeighbor] }
    have hcard_cluster : Fintype.card (clusterVerts n lbl) = Fintype.card (SignedPerm n) :=
      Fintype.card_congr (clusterIso n lbl).toEquiv
    rw [hcard_filter, Fintype.card_congr hequiv, hcard_cluster, card_verts_burntPancakeGraph,
      mul_comm]

/-- Exact count of cross edges between distinct clusters `i ≠ j` in `burntPancakeGraph (n + 2)`:
`0` if `i = negClusterLabel j`, and `n! * 2 ^ n` otherwise. -/
theorem card_crossEdgeFinset {n : ℕ} {i j : ClusterLabel (n + 2)} (hij : i ≠ j) :
    #(crossEdgeFinset n i j) = if i = negClusterLabel j then 0 else n.factorial * 2 ^ n := by
  rw [card_crossEdgeFinset_eq_card_filter hij, card_filter_clusterLabel_outNeighbor hij]

/-- Closed-neighborhood out-neighbor cluster-label map on `Option (Fin n)` for `x`. -/
theorem clusterLabel_outNeighbor_injective {n : ℕ} (x : SignedPerm (n + 1)) :
    Function.Injective (fun o : Option (Fin n) ↦
      o.elim (clusterLabel (outNeighbor x))
        fun i ↦ clusterLabel (outNeighbor (x.reverseInterval 0 i.castSucc))) := by
  have hval : ∀ i : Fin n,
      clusterLabel (outNeighbor (x.reverseInterval 0 i.castSucc)) =
        (x.perm i.castSucc, x.sign i.castSucc) := by
    intro i
    have hle : (0 : Fin (n + 1)) ≤ i.castSucc := Fin.zero_le _
    simp [clusterLabel_outNeighbor, revRangePerm_apply_left hle]
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      exfalso
      simp only [Option.elim_none, Option.elim_some, clusterLabel_outNeighbor, hval,
        Prod.mk.injEq] at hab
      have hj0 : (0 : Fin (n + 1)) = j.castSucc := x.perm.injective hab.1
      rw [← hj0] at hab
      cases hb : x.sign 0 <;> simp [hb] at hab
  | some i =>
    cases b with
    | none =>
      exfalso
      simp only [Option.elim_none, Option.elim_some, clusterLabel_outNeighbor, hval,
        Prod.mk.injEq] at hab
      have hi0 : i.castSucc = (0 : Fin (n + 1)) := x.perm.injective hab.1
      rw [hi0] at hab
      cases hb : x.sign 0 <;> simp [hb] at hab
    | some j =>
      simp only [Option.elim_some, hval, Prod.mk.injEq] at hab
      congr 1
      exact Fin.castSucc_injective n (x.perm.injective hab.1)

/-- The out-neighbors of the closed cluster-neighborhood of `x` belong to `n + 1` distinct
clusters of `burntPancakeGraph (n + 1)`. -/
theorem card_image_clusterLabel_outNeighbor {n : ℕ} (x : SignedPerm (n + 1)) :
    #((insert (outNeighbor x)
      (Finset.univ.image fun i : Fin n ↦ outNeighbor (x.reverseInterval 0 i.castSucc))).image
      clusterLabel) = n + 1 := by
  let f : Option (Fin n) → ClusterLabel (n + 1) := fun o ↦
    o.elim (clusterLabel (outNeighbor x))
      fun i ↦ clusterLabel (outNeighbor (x.reverseInterval 0 i.castSucc))
  have himg : (insert (outNeighbor x)
      (Finset.univ.image fun i : Fin n ↦ outNeighbor (x.reverseInterval 0 i.castSucc))).image
      clusterLabel = Finset.univ.image f := by
    ext c
    simp only [mem_image, mem_insert, mem_univ, true_and, f]
    constructor
    · rintro ⟨y, rfl | ⟨i, rfl⟩, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
    · rintro ⟨o, rfl⟩
      cases o with
      | none => exact ⟨outNeighbor x, Or.inl rfl, rfl⟩
      | some i => exact ⟨outNeighbor (x.reverseInterval 0 i.castSucc), Or.inr ⟨i, rfl⟩, rfl⟩
  rw [himg, card_image_of_injective _ (clusterLabel_outNeighbor_injective x), card_univ,
    Fintype.card_option, Fintype.card_fin]

/-- Graph-theoretic closed-neighborhood form of `\label{lemBPn3}`: for any vertex `x` in
cluster `j` of `burntPancakeGraph (n + 1)`, the out-neighbors of the closed neighborhood of `x`
in the induced cluster subgraph `(burntPancakeGraph (n + 1)).induce (clusterVerts n j)` belong to
`n + 1` distinct clusters of `burntPancakeGraph (n + 1)`. -/
theorem card_image_clusterLabel_outNeighbor_closedNeighborhood {n : ℕ}
    {j : ClusterLabel (n + 1)} {x : SignedPerm (n + 1)} (hx : x ∈ clusterVerts n j) :
    #((insert (⟨x, hx⟩ : clusterVerts n j)
      (((burntPancakeGraph (n + 1)).induce (clusterVerts n j)).neighborFinset ⟨x, hx⟩)).image
      fun u ↦ clusterLabel (outNeighbor u.1)) = n + 1 := by
  let Nclosed : Finset (clusterVerts n j) := insert ⟨x, hx⟩
    (((burntPancakeGraph (n + 1)).induce (clusterVerts n j)).neighborFinset ⟨x, hx⟩)
  have hcomp : (Nclosed.image fun u ↦ clusterLabel (outNeighbor u.1)) =
      (Nclosed.image fun u ↦ outNeighbor u.1).image clusterLabel := by
    rw [Finset.image_image]; rfl
  have heq : (Nclosed.image fun u ↦ outNeighbor u.1) = insert (outNeighbor x)
      (Finset.univ.image fun i : Fin n ↦ outNeighbor (x.reverseInterval 0 i.castSucc)) := by
    ext w
    simp only [Nclosed, mem_image, mem_insert, mem_neighborFinset, SimpleGraph.induce_adj,
      mem_univ, true_and]
    constructor
    · rintro ⟨⟨y, hy⟩, hmem | hadj, rfl⟩
      · exact Or.inl (congrArg outNeighbor (congrArg Subtype.val hmem))
      · obtain ⟨i, rfl⟩ := (adj_clusterVerts_iff hx hy).mp hadj
        exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨x, hx⟩, Or.inl rfl, rfl⟩
      · refine ⟨⟨x.reverseInterval 0 i.castSucc, reverseInterval_castSucc_mem_clusterVerts hx i⟩,
          Or.inr ((adj_clusterVerts_iff hx
            (reverseInterval_castSucc_mem_clusterVerts hx i)).mpr ⟨i, rfl⟩), rfl⟩
  rw [hcomp, heq, card_image_clusterLabel_outNeighbor]

end CrossEdgesAndNeighborhood

end Papers.arxiv_2211_05619
