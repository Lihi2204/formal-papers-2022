module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Carbonero, Dylan Obata, "The
   Integer-Magic Spectra of Trees", arXiv:2202.09477, https://arxiv.org/abs/2202.09477. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SimpleGraph.TreeCenterLayer
public import Mathlib.Data.Finset.Lattice.Fold

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Tactic.FinCases

/-!
# Distance Layers and Tree Branches for Finite Trees

This module formalizes the tree-structure notation and branch-layer counting decomposition from
Carbonero and Obata, *The Integer-Magic Spectra of Trees* (`arXiv:2202.09477`), on finite simple
trees (`SimpleGraph.IsTree`) with `[Fintype V]`:

1. **Distance to the tree center (`centerDist`) and distance layers (`centerLayer`)**: defines
   `centerDist T v` as the infimum of `T.dist v c` over `c ∈ T.center` (unifying `d(v, c)` for
   even diameter and `δ(v) = min {d(v, c₁), d(v, c₂)}` for odd diameter), establishes exact
   singleton/pair evaluations, `0 ≤ centerDist T v ≤ T.diam / 2`, bridge-branch distance collapse,
   adjacency step changes away from a bicenter edge, and the layer nonemptiness bound
   `2 ≤ (centerLayer T i).ncard` for `1 ≤ i ≤ T.diam / 2`.
2. **Tree branches (`branchVerts` and `branch`)**: formalizes the vertex set `branchVerts hT u`
   and induced subgraph `branch hT u := T.induce (branchVerts hT u)`, proving equivalence with
   rooted sectors `hT.sector c u` (for even diameter) and bridge reachability sets / sectors (for
   odd diameter), nestedness `v ∈ branchVerts hT u → branchVerts hT v ⊆ branchVerts hT u`, and
   strict distance monotonicity for proper descendants.
3. **Branch layers (`branchLayer`)**: formalizes `branchLayer hT u m := centerLayer T m ∩
   branchVerts hT u`, establishing singleton behavior at `m`, emptiness below `m` or above
   `T.diam / 2`, the neighbor characterization of `branchLayer hT u (m + 1)`, and emptiness at
   higher layers for pendant vertices (`T.IsPendant u`).
4. **Branch-layer counting decomposition**: proves pairwise disjointness of `branchVerts hT w`
   for `w ∈ branchLayer hT u p` (`m < p`), the union partition
   `(⋃ w ∈ branchLayer hT u p, branchLayer hT w d) = branchLayer hT u d` (`m < p < d`), and the
   corresponding cardinality summation identities (including the `p = m + 1` specialization).

## Main declarations

- `Papers.arxiv_2202_09477.centerDist`, `Papers.arxiv_2202_09477.centerDist_def`,
  `Papers.arxiv_2202_09477.centerDist_eq_dist_of_center_eq_singleton`,
  `Papers.arxiv_2202_09477.centerDist_eq_min_dist_of_center_eq_pair`,
  `Papers.arxiv_2202_09477.centerDist_eq_zero_of_mem_center`,
  `Papers.arxiv_2202_09477.centerDist_eq_zero_iff`,
  `Papers.arxiv_2202_09477.centerDist_le_half_diam`,
  `Papers.arxiv_2202_09477.centerDist_eq_of_mem_bridgeReachSet`,
  `Papers.arxiv_2202_09477.centerDist_adj_of_not_both_mem_center`,
  `Papers.arxiv_2202_09477.centerDist_ne_of_adj_of_not_both_mem_center`
- `Papers.arxiv_2202_09477.centerLayer`, `Papers.arxiv_2202_09477.centerLayer_def`,
  `Papers.arxiv_2202_09477.mem_centerLayer_iff`,
  `Papers.arxiv_2202_09477.centerLayer_zero_of_even`,
  `Papers.arxiv_2202_09477.centerLayer_zero_of_odd`,
  `Papers.arxiv_2202_09477.centerLayer_eq_empty_of_lt`,
  `Papers.arxiv_2202_09477.two_le_ncard_centerLayer`
- `Papers.arxiv_2202_09477.branchVerts`, `Papers.arxiv_2202_09477.branchVerts_def`,
  `Papers.arxiv_2202_09477.mem_branchVerts_iff`, `Papers.arxiv_2202_09477.branch`,
  `Papers.arxiv_2202_09477.branch_def`, `Papers.arxiv_2202_09477.self_mem_branchVerts`,
  `Papers.arxiv_2202_09477.branchVerts_even_center`,
  `Papers.arxiv_2202_09477.branchVerts_even_eq_sector`,
  `Papers.arxiv_2202_09477.branchVerts_even_ne_eq`,
  `Papers.arxiv_2202_09477.branchVerts_odd_center`,
  `Papers.arxiv_2202_09477.branchVerts_odd_eq_sector`,
  `Papers.arxiv_2202_09477.branchVerts_subset_of_mem`,
  `Papers.arxiv_2202_09477.centerDist_le_of_mem_branchVerts`,
  `Papers.arxiv_2202_09477.centerDist_lt_of_mem_branchVerts_ne`,
  `Papers.arxiv_2202_09477.adj_branchVerts_subset`
- `Papers.arxiv_2202_09477.branchLayer`, `Papers.arxiv_2202_09477.branchLayer_def`,
  `Papers.arxiv_2202_09477.mem_branchLayer_iff`,
  `Papers.arxiv_2202_09477.branchLayer_self`,
  `Papers.arxiv_2202_09477.ncard_branchLayer_self`,
  `Papers.arxiv_2202_09477.branchLayer_eq_empty_of_lt`,
  `Papers.arxiv_2202_09477.branchLayer_eq_empty_of_half_diam_lt`,
  `Papers.arxiv_2202_09477.branchLayer_succ_eq_adj`,
  `Papers.arxiv_2202_09477.branchLayer_succ_eq_empty_of_isPendant`,
  `Papers.arxiv_2202_09477.branchLayer_eq_empty_of_isPendant`,
  `Papers.arxiv_2202_09477.ncard_branchLayer_eq_zero_of_isPendant`
- `Papers.arxiv_2202_09477.pairwise_disjoint_branchVerts_of_mem_branchLayer`,
  `Papers.arxiv_2202_09477.biUnion_branchLayer_eq`,
  `Papers.arxiv_2202_09477.sum_ncard_branchLayer_eq`,
  `Papers.arxiv_2202_09477.sum_ncard_branchLayer_toFinset_eq`,
  `Papers.arxiv_2202_09477.sum_ncard_branchLayer_succ_eq`

## Source correspondence

Corresponds to Section 2 (`\section{Notation for Trees}`) of
`main.tex` (`arXiv:2202.09477`):
- Definitions 2.1 and 2.2 (`D_i` and `\delta`): `centerDist`, `centerLayer`,
  `centerLayer_zero_of_even`, `centerLayer_zero_of_odd`, `centerLayer_eq_empty_of_lt`,
  `two_le_ncard_centerLayer`, `centerDist_adj_of_not_both_mem_center`.
- Definitions 2.3 and 2.4 (`B^u`): `branchVerts`, `branch`, `branchVerts_even_center`,
  `branchVerts_even_ne_eq`, `branchVerts_even_eq_sector`, `branchVerts_odd_center`,
  `branchVerts_odd_eq_sector`, `branchVerts_subset_of_mem`, `adj_branchVerts_subset`.
- Definition 2.5 (`D^u_m`): `branchLayer`, `branchLayer_self`, `branchLayer_succ_eq_adj`,
  `branchLayer_succ_eq_empty_of_isPendant`, `branchLayer_eq_empty_of_isPendant`.
- Equation : `pairwise_disjoint_branchVerts_of_mem_branchLayer`,
  `biUnion_branchLayer_eq`, `sum_ncard_branchLayer_eq`, `sum_ncard_branchLayer_toFinset_eq`.
- Corollary : `sum_ncard_branchLayer_succ_eq` (stated unconditionally for all
  `u ∈ centerLayer T m` and `m + 1 < d`, in particular yielding the non-pendant case).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_09477

open SimpleGraph

/-! ### 1. Distance to the Tree Center and Distance Layers -/

section CenterDistAndLayer

/-- Distance from a vertex `v` to the center `T.center` of a finite simple graph `T`, defined as
the infimum of `T.dist v c` over `c ∈ T.center` (with fallback `0` when `T.center` is empty). -/
noncomputable def centerDist {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V) : ℕ :=
  let _ : DecidablePred (· ∈ T.center) := Classical.decPred _
  if h : (Finset.univ.filter (· ∈ T.center)).Nonempty then
    (Finset.univ.filter (· ∈ T.center)).inf' h (fun c ↦ T.dist v c)
  else 0

/-- Definitional unfolding of `centerDist`. -/
theorem centerDist_def {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V) :
    centerDist T v =
      (let _ : DecidablePred (· ∈ T.center) := Classical.decPred _
       if h : (Finset.univ.filter (· ∈ T.center)).Nonempty then
         (Finset.univ.filter (· ∈ T.center)).inf' h (fun c ↦ T.dist v c)
       else 0) :=
  rfl

/-- When the center of `T` is a singleton `{c}`, `centerDist T v` equals `T.dist v c`. -/
theorem centerDist_eq_dist_of_center_eq_singleton {V : Type*} [Fintype V]
    {T : SimpleGraph V} {c : V} (hc : T.center = {c}) (v : V) :
    centerDist T v = T.dist v c := by
  classical
  rw [centerDist_def]
  dsimp only
  split_ifs with hne
  · have hfilt : (@Finset.univ V _).filter (fun x ↦ x ∈ T.center) = {c} := by
      ext x
      simp [hc]
    simp_rw [hfilt, Finset.inf'_singleton]
  · exfalso
    exact hne ⟨c, by simp [hc]⟩

/-- When the center of `T` is a pair `{c₁, c₂}`, `centerDist T v` equals
`min (T.dist v c₁) (T.dist v c₂)`. -/
theorem centerDist_eq_min_dist_of_center_eq_pair {V : Type*} [Fintype V]
    {T : SimpleGraph V} {c₁ c₂ : V} (hc : T.center = {c₁, c₂}) (v : V) :
    centerDist T v = min (T.dist v c₁) (T.dist v c₂) := by
  classical
  rw [centerDist_def]
  dsimp only
  split_ifs with hne
  · have hfilt : (@Finset.univ V _).filter (fun x ↦ x ∈ T.center) = {c₁, c₂} := by
      ext x
      simp [hc]
    simp_rw [hfilt]
    rw [Finset.inf'_insert (H := Finset.singleton_nonempty c₂), Finset.inf'_singleton]
  · exfalso
    exact hne ⟨c₁, by simp [hc]⟩

/-- Every center vertex has center distance `0`. -/
theorem centerDist_eq_zero_of_mem_center {V : Type*} [Fintype V]
    {T : SimpleGraph V} {c : V} (hc : c ∈ T.center) :
    centerDist T c = 0 := by
  let _ : DecidablePred (· ∈ T.center) := Classical.decPred _
  rw [centerDist_def]
  dsimp only
  split_ifs with hne
  · exact Nat.le_zero.mp
      ((Finset.inf'_le (fun x ↦ T.dist c x)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)).trans_eq dist_self)
  · rfl

/-- In a finite tree, a vertex has center distance `0` if and only if it belongs to `T.center`. -/
theorem centerDist_eq_zero_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {v : V} :
    centerDist T v = 0 ↔ v ∈ T.center := by
  refine ⟨fun h0 ↦ ?_, centerDist_eq_zero_of_mem_center⟩
  rcases hT.center_eq_singleton_or_pair_adj with ⟨c, hc⟩ | ⟨c₁, c₂, -, hc⟩
  · rw [centerDist_eq_dist_of_center_eq_singleton hc, hT.connected.dist_eq_zero_iff] at h0
    simp [hc, h0]
  · rw [centerDist_eq_min_dist_of_center_eq_pair hc] at h0
    rcases le_total (T.dist v c₁) (T.dist v c₂) with hle | hle
    · rw [min_eq_left hle, hT.connected.dist_eq_zero_iff] at h0
      simp [hc, h0]
    · rw [min_eq_right hle, hT.connected.dist_eq_zero_iff] at h0
      simp [hc, h0]

/-- In a finite tree, every vertex lies at center distance at most `T.diam / 2`. -/
theorem centerDist_le_half_diam {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) :
    centerDist T v ≤ T.diam / 2 := by
  rcases Nat.even_or_odd T.diam with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hdiam : T.diam = 2 * k := by omega
    obtain ⟨c, hc, -⟩ := hT.existsUnique_mem_center_of_diam_eq_two_mul hdiam
    have hcenter := hT.center_eq_singleton_of_diam_eq_two_mul hdiam hc
    rw [centerDist_eq_dist_of_center_eq_singleton hcenter, SimpleGraph.dist_comm]
    have hle := hT.dist_le_of_mem_center_of_diam_eq_two_mul hdiam hc v
    omega
  · obtain ⟨c₁, c₂, hadj, hcenter⟩ :=
      hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one hk
    have hc₁ : c₁ ∈ T.center := by simp [hcenter]
    have hc₂ : c₂ ∈ T.center := by simp [hcenter]
    rw [centerDist_eq_min_dist_of_center_eq_pair hcenter]
    have hle := hT.min_dist_le_of_diam_eq_two_mul_add_one hk hc₁ hc₂ hadj.ne v
    omega

/-- In a finite tree of odd diameter with distinct center vertices `c₁, c₂`, every vertex in
`T.bridgeReachSet c₁ c₂` has center distance equal to its distance to `c₁`. -/
theorem centerDist_eq_of_mem_bridgeReachSet {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hodd : Odd T.diam) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center)
    (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) {v : V} (hv : v ∈ T.bridgeReachSet c₁ c₂) :
    centerDist T v = T.dist v c₁ := by
  obtain ⟨k, hk⟩ := hodd
  have hadj := hT.adj_of_mem_center_ne_of_diam_eq_two_mul_add_one hk hc₁ hc₂ hne
  have hcenter := hT.center_eq_pair_of_mem_center_ne_of_diam_eq_two_mul_add_one hk hc₁ hc₂ hne
  rw [centerDist_eq_min_dist_of_center_eq_pair hcenter]
  exact min_eq_left ((hT.dist_lt_iff_mem_bridgeReachSet hadj).mpr hv).le

private lemma centerDist_adj_of_eq_dist {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {c u v : V} (hadj : T.Adj u v)
    (hu : centerDist T u = T.dist u c) (hv : centerDist T v = T.dist v c) :
    centerDist T u + 1 = centerDist T v ∨ centerDist T v + 1 = centerDist T u := by
  rw [hu, hv, SimpleGraph.dist_comm (u := u) (v := c), SimpleGraph.dist_comm (u := v) (v := c)]
  rcases (hT.adj_iff_isChild_or_isChild (o := c)).mp hadj with h | h
  · exact Or.inl (hT.isChild_iff_adj_and_dist_eq.mp h).2.symm
  · exact Or.inr (hT.isChild_iff_adj_and_dist_eq.mp h).2.symm

/-- In a finite tree, if `u` and `v` are adjacent and not both in `T.center`, then their center
distances differ by `1`. -/
theorem centerDist_adj_of_not_both_mem_center {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    (hnot : ¬(u ∈ T.center ∧ v ∈ T.center)) :
    centerDist T u + 1 = centerDist T v ∨ centerDist T v + 1 = centerDist T u := by
  rcases Nat.even_or_odd T.diam with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hdiam : T.diam = 2 * k := by omega
    obtain ⟨c, hc, -⟩ := hT.existsUnique_mem_center_of_diam_eq_two_mul hdiam
    have hcenter := hT.center_eq_singleton_of_diam_eq_two_mul hdiam hc
    exact centerDist_adj_of_eq_dist hT hadj
      (centerDist_eq_dist_of_center_eq_singleton hcenter u)
      (centerDist_eq_dist_of_center_eq_singleton hcenter v)
  · obtain ⟨c₁, c₂, hadj_c, hcenter⟩ :=
      hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one hk
    have hc₁ : c₁ ∈ T.center := by simp [hcenter]
    have hc₂ : c₂ ∈ T.center := by simp [hcenter]
    have hsne : s(u, v) ≠ s(c₁, c₂) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot ⟨hc₁, hc₂⟩
      · exact hnot ⟨hc₂, hc₁⟩
    have hbr := hT.isBridge_of_adj hadj_c
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap c₁ c₂ u with hu₁ | hu₂
    · have hv₁ : v ∈ T.bridgeReachSet c₁ c₂ := (hadj.mem_bridgeReachSet_iff hsne).mp hu₁
      exact centerDist_adj_of_eq_dist hT hadj
        (centerDist_eq_of_mem_bridgeReachSet hT ⟨k, hk⟩ hc₁ hc₂ hadj_c.ne hu₁)
        (centerDist_eq_of_mem_bridgeReachSet hT ⟨k, hk⟩ hc₁ hc₂ hadj_c.ne hv₁)
    · have hu₁' : u ∉ T.bridgeReachSet c₁ c₂ :=
        (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr u).mp hu₂
      have hv₁' : v ∉ T.bridgeReachSet c₁ c₂ :=
        fun hv₁ ↦ hu₁' ((hadj.mem_bridgeReachSet_iff hsne).mpr hv₁)
      have hv₂ : v ∈ T.bridgeReachSet c₂ c₁ :=
        (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr v).mpr hv₁'
      exact centerDist_adj_of_eq_dist hT hadj
        (centerDist_eq_of_mem_bridgeReachSet hT ⟨k, hk⟩ hc₂ hc₁ hadj_c.symm.ne hu₂)
        (centerDist_eq_of_mem_bridgeReachSet hT ⟨k, hk⟩ hc₂ hc₁ hadj_c.symm.ne hv₂)

/-- In a finite tree, adjacent vertices not both in `T.center` have distinct center distances. -/
theorem centerDist_ne_of_adj_of_not_both_mem_center {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    (hnot : ¬(u ∈ T.center ∧ v ∈ T.center)) :
    centerDist T u ≠ centerDist T v := by
  rcases centerDist_adj_of_not_both_mem_center hT hadj hnot with h | h <;> omega

/-- The `i`-th distance layer from the center of a finite simple graph `T`. -/
def centerLayer {V : Type*} [Fintype V] (T : SimpleGraph V) (i : ℕ) : Set V :=
  {v : V | centerDist T v = i}

/-- Definitional unfolding of `centerLayer`. -/
theorem centerLayer_def {V : Type*} [Fintype V] (T : SimpleGraph V) (i : ℕ) :
    centerLayer T i = {v : V | centerDist T v = i} :=
  rfl

/-- Membership characterization for `centerLayer`. -/
@[simp, grind =]
theorem mem_centerLayer_iff {V : Type*} [Fintype V] {T : SimpleGraph V} {i : ℕ} {v : V} :
    v ∈ centerLayer T i ↔ centerDist T v = i :=
  Iff.rfl

/-- In a finite tree, the `0`-th distance layer coincides with `T.center`. -/
theorem centerLayer_zero_eq_center {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    centerLayer T 0 = T.center := by
  ext v
  simp [centerDist_eq_zero_iff hT]

/-- In a finite tree of even diameter with center `c`, the `0`-th distance layer is `{c}`. -/
theorem centerLayer_zero_of_even {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (heven : Even T.diam) {c : V} (hc : c ∈ T.center) :
    centerLayer T 0 = {c} := by
  obtain ⟨k, hk⟩ := heven
  rw [centerLayer_zero_eq_center hT]
  exact hT.center_eq_singleton_of_diam_eq_two_mul (k := k) (by omega) hc

/-- In a finite tree of odd diameter with distinct center vertices `c₁, c₂`, the `0`-th distance
layer is `{c₁, c₂}`. -/
theorem centerLayer_zero_of_odd {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hodd : Odd T.diam) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center)
    (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) :
    centerLayer T 0 = {c₁, c₂} := by
  obtain ⟨k, hk⟩ := hodd
  rw [centerLayer_zero_eq_center hT]
  exact hT.center_eq_pair_of_mem_center_ne_of_diam_eq_two_mul_add_one hk hc₁ hc₂ hne

/-- In a finite tree, every distance layer strictly beyond `T.diam / 2` is empty. -/
theorem centerLayer_eq_empty_of_lt {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {i : ℕ} (hi : T.diam / 2 < i) :
    centerLayer T i = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro v hv
  have hle := centerDist_le_half_diam hT v
  rw [mem_centerLayer_iff] at hv
  omega

/-- In a finite tree, every positive distance layer up to `T.diam / 2` contains at least `2`
vertices. -/
theorem two_le_ncard_centerLayer {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T.diam / 2) :
    2 ≤ (centerLayer T i).ncard := by
  rcases Nat.even_or_odd T.diam with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hdiam : T.diam = 2 * k := by omega
    obtain ⟨c, hc, -⟩ := hT.existsUnique_mem_center_of_diam_eq_two_mul hdiam
    have hcenter := hT.center_eq_singleton_of_diam_eq_two_mul hdiam hc
    have hset : centerLayer T i = {v : V | T.dist c v = i} := by
      ext v
      rw [mem_centerLayer_iff, Set.mem_ofPred_eq,
        centerDist_eq_dist_of_center_eq_singleton hcenter, SimpleGraph.dist_comm]
    rw [hset]
    exact hT.two_le_ncard_dist_eq_of_diam_eq_two_mul hi1 (by omega) hdiam hc
  · obtain ⟨c₁, c₂, hadj, hcenter⟩ :=
      hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one hk
    have hc₁ : c₁ ∈ T.center := by simp [hcenter]
    have hc₂ : c₂ ∈ T.center := by simp [hcenter]
    have hset : centerLayer T i = {v : V | min (T.dist v c₁) (T.dist v c₂) = i} := by
      ext v
      rw [mem_centerLayer_iff, Set.mem_ofPred_eq, centerDist_eq_min_dist_of_center_eq_pair hcenter]
    rw [hset]
    exact hT.two_le_ncard_min_dist_eq_of_diam_eq_two_mul_add_one (by omega) hk hc₁ hc₂ hadj.ne

end CenterDistAndLayer

/-! ### 2. Tree Branches -/

section TreeBranches

/-- The vertex set of the branch rooted at `u` in a finite tree `T`. When `u ∈ T.center`, it
consists of vertices with `centerDist T u ≤ centerDist T v` whose path to `u` avoids all other
center vertices; otherwise, it consists of vertices `v` such that every vertex on the unique path
from `u` to `v` has center distance at least `centerDist T u`. -/
noncomputable def branchVerts {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) : Set V :=
  let _ : Decidable (u ∈ T.center) := Classical.propDecidable _
  if u ∈ T.center then
    {v : V | centerDist T u ≤ centerDist T v ∧
      ∀ z ∈ T.center, z ≠ u → z ∉ (hT.uniquePath v u).support}
  else
    {v : V | centerDist T u ≤ centerDist T v ∧
      ∀ w ∈ (hT.uniquePath u v).support, centerDist T u ≤ centerDist T w}

/-- Definitional unfolding of `branchVerts`. -/
theorem branchVerts_def {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) :
    branchVerts hT u =
      (let _ : Decidable (u ∈ T.center) := Classical.propDecidable _
       if u ∈ T.center then
         {v : V | centerDist T u ≤ centerDist T v ∧
           ∀ z ∈ T.center, z ≠ u → z ∉ (hT.uniquePath v u).support}
       else
         {v : V | centerDist T u ≤ centerDist T v ∧
           ∀ w ∈ (hT.uniquePath u v).support, centerDist T u ≤ centerDist T w}) :=
  rfl

/-- Membership characterization for `branchVerts`. -/
@[simp, grind =]
theorem mem_branchVerts_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} :
    v ∈ branchVerts hT u ↔
      centerDist T u ≤ centerDist T v ∧
        (u ∈ T.center → ∀ z ∈ T.center, z ≠ u → z ∉ (hT.uniquePath v u).support) ∧
        (u ∉ T.center → ∀ w ∈ (hT.uniquePath u v).support, centerDist T u ≤ centerDist T w) := by
  rw [branchVerts_def]
  dsimp only
  split_ifs with hu <;> simp [hu]

/-- The branch of `u` in a finite tree `T`, as an induced subgraph on `branchVerts hT u`. -/
noncomputable def branch {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) : SimpleGraph (branchVerts hT u) :=
  T.induce (branchVerts hT u)

/-- Definitional unfolding of `branch`. -/
theorem branch_def {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) :
    branch hT u = T.induce (branchVerts hT u) :=
  rfl

/-- Every vertex belongs to its own branch vertex set. -/
theorem self_mem_branchVerts {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) :
    u ∈ branchVerts hT u := by
  rw [mem_branchVerts_iff]
  refine ⟨le_rfl, fun _ z _ hzu hmem ↦ ?_, fun _ w hw ↦ ?_⟩
  · rw [hT.uniquePath_self, Walk.support_nil, List.mem_singleton] at hmem
    exact hzu hmem
  · rw [hT.uniquePath_self, Walk.support_nil, List.mem_singleton] at hw
    rw [hw]

/-- In a finite tree of even diameter, the branch of the unique center vertex `c` is the whole
vertex set. -/
theorem branchVerts_even_center {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (heven : Even T.diam) {c : V} (hc : c ∈ T.center) :
    branchVerts hT c = Set.univ := by
  obtain ⟨k, hk⟩ := heven
  have hcenter := hT.center_eq_singleton_of_diam_eq_two_mul (k := k) (by omega) hc
  ext v
  simp only [mem_branchVerts_iff, Set.mem_univ, iff_true]
  refine ⟨?_, fun _ z hz hzc _ ↦ hzc (by simpa [hcenter] using hz), fun hnc ↦ (hnc hc).elim⟩
  rw [centerDist_eq_zero_of_mem_center hc]
  exact Nat.zero_le _

/-- In a finite tree of even diameter with center `c`, the branch of any non-center vertex `u ≠ c`
equals `{v : V | T.dist c u ≤ T.dist c v ∧
∀ w ∈ (hT.uniquePath u v).support, T.dist c u ≤ T.dist c w}`. -/
theorem branchVerts_even_ne_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (heven : Even T.diam) {c u : V} (hc : c ∈ T.center) (hne : u ≠ c) :
    branchVerts hT u =
      {v : V | T.dist c u ≤ T.dist c v ∧
        ∀ w ∈ (hT.uniquePath u v).support, T.dist c u ≤ T.dist c w} := by
  obtain ⟨k, hk⟩ := heven
  have hcenter := hT.center_eq_singleton_of_diam_eq_two_mul (k := k) (by omega) hc
  have hunc : u ∉ T.center := by simpa [hcenter] using hne
  have hdist : ∀ x : V, centerDist T x = T.dist c x := fun x ↦ by
    rw [centerDist_eq_dist_of_center_eq_singleton hcenter, SimpleGraph.dist_comm]
  ext v
  simp [hunc, hdist]

private lemma mem_branchVerts_iff_mem_sector_of_convex {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {c u v : V} {S : Set V}
    (huS : u ∈ S)
    (hconv : ∀ ⦃x y z : V⦄, x ∈ S → y ∈ S → z ∈ (hT.uniquePath x y).support → z ∈ S)
    (hdist : ∀ x ∈ S, centerDist T x = T.dist c x)
    (hunc : u ∉ T.center)
    (hv_of_br : v ∈ branchVerts hT u → v ∈ S)
    (hv_of_sec : v ∈ hT.sector c u → v ∈ S) :
    v ∈ branchVerts hT u ↔ v ∈ hT.sector c u := by
  constructor
  · intro hv
    have hvS : v ∈ S := hv_of_br hv
    by_cases hvu : v = u
    · subst hvu
      exact hT.self_mem_sector c v
    · have huv : u ≠ v := Ne.symm hvu
      cases hp : hT.uniquePath u v with
      | nil => exact (huv rfl).elim
      | @cons _ w _ hadj q =>
        have hw_supp : w ∈ (hT.uniquePath u v).support := by
          rw [hp, Walk.support_cons]
          exact List.mem_cons_of_mem u q.start_mem_support
        have hwS : w ∈ S := hconv huS hvS hw_supp
        have hle_cd : centerDist T u ≤ centerDist T w :=
          ((mem_branchVerts_iff hT).mp hv).2.2 hunc w hw_supp
        rw [hdist u huS, hdist w hwS] at hle_cd
        have hchild : hT.IsChild c u w := by
          rcases (hT.adj_iff_isChild_or_isChild (o := c)).mp hadj with h | h
          · exact h
          · have hstep := (hT.isChild_iff_adj_and_dist_eq.mp h).2
            omega
        have hlt_cw : T.dist c u < T.dist c w := by
          have hstep := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
          omega
        have hc_br : c ∈ T.bridgeReachSet u w :=
          (hT.dist_lt_iff_mem_bridgeReachSet hadj).mp hlt_cw
        have hp_nodup : (Walk.cons hadj q).edges.Nodup :=
          (hp ▸ (hT.uniquePath_isPath u v).isTrail).edges_nodup
        have hnot_edge : s(w, u) ∉ q.edges := by
          rw [Sym2.eq_swap]
          exact (List.nodup_cons.mp hp_nodup).1
        have hv_br : v ∈ T.bridgeReachSet w u :=
          mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr ⟨q, hnot_edge⟩)
        have hdist_cv : T.dist c v = T.dist c u + 1 + T.dist w v :=
          (hT.isBridge_of_adj hadj).dist_eq_add_one_add_of_adj hadj hc_br hv_br
        have hdist_uv : T.dist u w + T.dist w v = T.dist u v :=
          hT.dist_add_dist_eq_of_mem_uniquePath_support hw_supp
        have huw : T.dist u w = 1 := dist_eq_one_iff_adj.mpr hadj
        rw [IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq]
        omega
  · intro hv
    have hvS : v ∈ S := hv_of_sec hv
    have hanc : T.dist c u + T.dist u v = T.dist c v :=
      hT.isAncestor_iff_dist_add_dist_eq.mp hv
    rw [mem_branchVerts_iff]
    refine ⟨?_, fun hc' ↦ (hunc hc').elim, fun _ w hw ↦ ?_⟩
    · rw [hdist u huS, hdist v hvS]
      omega
    · have hwS : w ∈ S := hconv huS hvS hw
      have hdist_uv : T.dist u w + T.dist w v = T.dist u v :=
        hT.dist_add_dist_eq_of_mem_uniquePath_support hw
      have htri : T.dist c v ≤ T.dist c w + T.dist w v := hT.connected.dist_triangle
      rw [hdist u huS, hdist w hwS]
      omega

/-- In a finite tree of even diameter with center `c`, the branch vertex set `branchVerts hT u`
coincides with the rooted sector `hT.sector c u`. -/
theorem branchVerts_even_eq_sector {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (heven : Even T.diam) {c : V} (hc : c ∈ T.center) (u : V) :
    branchVerts hT u = hT.sector c u := by
  by_cases huc : u = c
  · subst huc
    rw [branchVerts_even_center hT heven hc, hT.sector_root]
  · obtain ⟨k, hk⟩ := heven
    have hcenter := hT.center_eq_singleton_of_diam_eq_two_mul (k := k) (by omega) hc
    have hunc : u ∉ T.center := by simpa [hcenter] using huc
    ext v
    exact mem_branchVerts_iff_mem_sector_of_convex hT (S := Set.univ) (Set.mem_univ u)
      (fun _ _ _ _ _ _ ↦ Set.mem_univ _)
      (fun x _ ↦ by
        rw [centerDist_eq_dist_of_center_eq_singleton hcenter, SimpleGraph.dist_comm])
      hunc (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)

/-- In a finite tree of odd diameter with distinct center vertices `c₁, c₂`, the branch vertex set
of `c₁` is `T.bridgeReachSet c₁ c₂`. -/
theorem branchVerts_odd_center {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hodd : Odd T.diam) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center)
    (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) :
    branchVerts hT c₁ = T.bridgeReachSet c₁ c₂ := by
  obtain ⟨k, hk⟩ := hodd
  have hadj := hT.adj_of_mem_center_ne_of_diam_eq_two_mul_add_one hk hc₁ hc₂ hne
  have hcenter := hT.center_eq_pair_of_mem_center_ne_of_diam_eq_two_mul_add_one hk hc₁ hc₂ hne
  have hbr := hT.isBridge_of_adj hadj
  ext v
  rw [mem_branchVerts_iff]
  constructor
  · rintro ⟨-, hmem, -⟩
    by_contra hv
    have hv' : v ∈ T.bridgeReachSet c₂ c₁ :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr v).mpr hv
    rw [hT.bridgeReachSet_eq_sector hadj, IsTree.mem_sector_iff, IsTree.isAncestor_def] at hv'
    have hc₂_rev : c₂ ∈ (hT.uniquePath v c₁).support := by
      rw [← hT.uniquePath_reverse c₁ v, Walk.support_reverse, List.mem_reverse]
      exact hv'
    exact hmem hc₁ c₂ hc₂ hne.symm hc₂_rev
  · intro hv
    refine ⟨?_, fun _ z hz hzc hmem ↦ ?_, fun hnc ↦ (hnc hc₁).elim⟩
    · rw [centerDist_eq_zero_of_mem_center hc₁]
      exact Nat.zero_le _
    · have hzc₂ : z = c₂ := by
        have hz' : z = c₁ ∨ z = c₂ := by simpa [hcenter] using hz
        exact hz'.resolve_left hzc
      rw [hzc₂] at hmem
      exact hbr.notMem_bridgeReachSet
        (hbr.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath v c₁)
          hv (T.self_mem_bridgeReachSet c₁ c₂) hmem)

private lemma mem_bridgeReachSet_of_mem_sector_odd {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c₁ c₂ u v : V} (hadj : T.Adj c₁ c₂)
    (hu : u ∈ T.bridgeReachSet c₁ c₂) (huc : u ≠ c₁) (hv : v ∈ hT.sector c₁ u) :
    v ∈ T.bridgeReachSet c₁ c₂ := by
  by_contra hv_not
  have hbr := hT.isBridge_of_adj hadj
  have hv₂ : v ∈ T.bridgeReachSet c₂ c₁ :=
    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr v).mpr hv_not
  have hdist_uv : T.dist u v = T.dist u c₁ + 1 + T.dist c₂ v :=
    hbr.dist_eq_add_one_add_of_adj hadj hu hv₂
  have hdist_cv : T.dist v c₁ = T.dist v c₂ + 1 :=
    hT.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet hadj.symm hv₂
  have hanc : T.dist c₁ u + T.dist u v = T.dist c₁ v :=
    hT.isAncestor_iff_dist_add_dist_eq.mp hv
  have hpos : 0 < T.dist c₁ u := hT.connected.pos_dist_of_ne huc.symm
  have h1 : T.dist u c₁ = T.dist c₁ u := SimpleGraph.dist_comm
  have h2 : T.dist v c₁ = T.dist c₁ v := SimpleGraph.dist_comm
  have h3 : T.dist v c₂ = T.dist c₂ v := SimpleGraph.dist_comm
  omega

private lemma mem_bridgeReachSet_of_mem_branchVerts_odd {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hodd : Odd T.diam) {c₁ c₂ u v : V}
    (hc₁ : c₁ ∈ T.center) (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂)
    (hu : u ∈ T.bridgeReachSet c₁ c₂) (huc : u ≠ c₁) (hv : v ∈ branchVerts hT u) :
    v ∈ T.bridgeReachSet c₁ c₂ := by
  obtain ⟨k, hk⟩ := hodd
  have hadj := hT.adj_of_mem_center_ne_of_diam_eq_two_mul_add_one hk hc₁ hc₂ hne
  have hcenter := hT.center_eq_pair_of_mem_center_ne_of_diam_eq_two_mul_add_one hk hc₁ hc₂ hne
  have hbr := hT.isBridge_of_adj hadj
  have hunc : u ∉ T.center := by
    intro hmem
    have hcases : u = c₁ ∨ u = c₂ := by simpa [hcenter] using hmem
    rcases hcases with rfl | rfl
    · exact huc rfl
    · exact hbr.notMem_bridgeReachSet hu
  by_contra hv_not
  have hv₂ : v ∈ T.bridgeReachSet c₂ c₁ :=
    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr v).mpr hv_not
  have hdist_uv : T.dist u v = T.dist u c₁ + 1 + T.dist c₂ v :=
    hbr.dist_eq_add_one_add_of_adj hadj hu hv₂
  have hdist_cv : T.dist v c₁ = T.dist v c₂ + 1 :=
    hT.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet hadj.symm hv₂
  have hc₁_supp : c₁ ∈ (hT.uniquePath u v).support := by
    rw [← IsTree.isAncestor_def, hT.isAncestor_iff_dist_add_dist_eq]
    have h1 : T.dist v c₁ = T.dist c₁ v := SimpleGraph.dist_comm
    have h2 : T.dist v c₂ = T.dist c₂ v := SimpleGraph.dist_comm
    omega
  have hle := ((mem_branchVerts_iff hT).mp hv).2.2 hunc c₁ hc₁_supp
  rw [centerDist_eq_zero_of_mem_center hc₁,
    centerDist_eq_of_mem_bridgeReachSet hT ⟨k, hk⟩ hc₁ hc₂ hne hu] at hle
  have hpos : 0 < T.dist u c₁ := hT.connected.pos_dist_of_ne huc
  omega

/-- In a finite tree of odd diameter with distinct center vertices `c₁, c₂`, for any vertex
`u ∈ T.bridgeReachSet c₁ c₂` distinct from `c₁`, `branchVerts hT u` equals `hT.sector c₁ u`. -/
theorem branchVerts_odd_eq_sector {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hodd : Odd T.diam) {c₁ c₂ u : V} (hc₁ : c₁ ∈ T.center)
    (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) (hu : u ∈ T.bridgeReachSet c₁ c₂)
    (huc : u ≠ c₁) :
    branchVerts hT u = hT.sector c₁ u := by
  obtain ⟨k, hk⟩ := hodd
  have hadj := hT.adj_of_mem_center_ne_of_diam_eq_two_mul_add_one hk hc₁ hc₂ hne
  have hcenter := hT.center_eq_pair_of_mem_center_ne_of_diam_eq_two_mul_add_one hk hc₁ hc₂ hne
  have hbr := hT.isBridge_of_adj hadj
  have hunc : u ∉ T.center := by
    intro hmem
    have hcases : u = c₁ ∨ u = c₂ := by simpa [hcenter] using hmem
    rcases hcases with rfl | rfl
    · exact huc rfl
    · exact hbr.notMem_bridgeReachSet hu
  ext v
  exact mem_branchVerts_iff_mem_sector_of_convex hT (S := T.bridgeReachSet c₁ c₂) hu
    (fun _ _ _ hx hy hz ↦ hbr.mem_bridgeReachSet_of_mem_support_of_isPath
      (hT.uniquePath_isPath _ _) hx hy hz)
    (fun x hx ↦ by
      rw [centerDist_eq_of_mem_bridgeReachSet hT ⟨k, hk⟩ hc₁ hc₂ hne hx,
        SimpleGraph.dist_comm])
    hunc
    (mem_bridgeReachSet_of_mem_branchVerts_odd hT ⟨k, hk⟩ hc₁ hc₂ hne hu huc)
    (mem_bridgeReachSet_of_mem_sector_odd hT hadj hu huc)

private lemma exists_center_convex_spec_odd_side {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hodd : Odd T.diam) {c₁ c₂ u : V} (hc₁ : c₁ ∈ T.center)
    (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) (hu : u ∈ T.bridgeReachSet c₁ c₂) :
    ∃ (c : V) (S : Set V),
      c ∈ T.center ∧ c ∈ S ∧ u ∈ S ∧
      (∀ x ∈ S, centerDist T x = T.dist c x) ∧
      (∀ ⦃x y z : V⦄, x ∈ S → y ∈ S → z ∈ (hT.uniquePath x y).support → z ∈ S) ∧
      (∀ w ∈ S, branchVerts hT w = S ∩ hT.sector c w) := by
  obtain ⟨k, hk⟩ := hodd
  have hadj := hT.adj_of_mem_center_ne_of_diam_eq_two_mul_add_one hk hc₁ hc₂ hne
  have hbr := hT.isBridge_of_adj hadj
  refine ⟨c₁, T.bridgeReachSet c₁ c₂, hc₁, T.self_mem_bridgeReachSet c₁ c₂, hu, ?_, ?_, ?_⟩
  · intro x hx
    rw [centerDist_eq_of_mem_bridgeReachSet hT ⟨k, hk⟩ hc₁ hc₂ hne hx, SimpleGraph.dist_comm]
  · intro x y z hx hy hz
    exact hbr.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath x y) hx hy hz
  · intro w hw
    by_cases hwc : w = c₁
    · subst hwc
      rw [branchVerts_odd_center hT ⟨k, hk⟩ hc₁ hc₂ hne, hT.sector_root, Set.inter_univ]
    · rw [branchVerts_odd_eq_sector hT ⟨k, hk⟩ hc₁ hc₂ hne hw hwc]
      exact (Set.inter_eq_right.mpr
        (fun x hx ↦ mem_bridgeReachSet_of_mem_sector_odd hT hadj hw hwc hx)).symm

private lemma exists_center_convex_spec {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) :
    ∃ (c : V) (S : Set V),
      c ∈ T.center ∧ c ∈ S ∧ u ∈ S ∧
      (∀ x ∈ S, centerDist T x = T.dist c x) ∧
      (∀ ⦃x y z : V⦄, x ∈ S → y ∈ S → z ∈ (hT.uniquePath x y).support → z ∈ S) ∧
      (∀ w ∈ S, branchVerts hT w = S ∩ hT.sector c w) := by
  rcases Nat.even_or_odd T.diam with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hdiam : T.diam = 2 * k := by omega
    obtain ⟨c, hc, -⟩ := hT.existsUnique_mem_center_of_diam_eq_two_mul hdiam
    have hcenter := hT.center_eq_singleton_of_diam_eq_two_mul hdiam hc
    refine ⟨c, Set.univ, hc, Set.mem_univ _, Set.mem_univ _, ?_,
      fun _ _ _ _ _ _ ↦ Set.mem_univ _, ?_⟩
    · intro x _
      rw [centerDist_eq_dist_of_center_eq_singleton hcenter, SimpleGraph.dist_comm]
    · intro w _
      rw [Set.univ_inter, branchVerts_even_eq_sector hT ⟨k, hk⟩ hc w]
  · obtain ⟨c₁, c₂, hadj_c, hcenter⟩ :=
      hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one hk
    have hc₁ : c₁ ∈ T.center := by simp [hcenter]
    have hc₂ : c₂ ∈ T.center := by simp [hcenter]
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap c₁ c₂ u with hu₁ | hu₂
    · exact exists_center_convex_spec_odd_side hT ⟨k, hk⟩ hc₁ hc₂ hadj_c.ne hu₁
    · exact exists_center_convex_spec_odd_side hT ⟨k, hk⟩ hc₂ hc₁ hadj_c.symm.ne hu₂

/-- If `v` belongs to `branchVerts hT u`, then `branchVerts hT v ⊆ branchVerts hT u`. -/
theorem branchVerts_subset_of_mem {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (hv : v ∈ branchVerts hT u) :
    branchVerts hT v ⊆ branchVerts hT u := by
  obtain ⟨c, S, -, -, huS, -, -, hbr_eq⟩ := exists_center_convex_spec hT u
  rw [hbr_eq u huS] at hv ⊢
  rw [hbr_eq v hv.1]
  exact fun w hw ↦ ⟨hw.1, hT.isAncestor_trans hv.2 hw.2⟩

/-- Every vertex in `branchVerts hT u` has center distance at least `centerDist T u`. -/
theorem centerDist_le_of_mem_branchVerts {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (hv : v ∈ branchVerts hT u) :
    centerDist T u ≤ centerDist T v :=
  ((mem_branchVerts_iff hT).mp hv).1

/-- Every vertex in `branchVerts hT u` distinct from `u` has strictly greater center distance
than `u`. -/
theorem centerDist_lt_of_mem_branchVerts_ne {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (hv : v ∈ branchVerts hT u) (hne : v ≠ u) :
    centerDist T u < centerDist T v := by
  obtain ⟨c, S, -, -, huS, hdist, -, hbr_eq⟩ := exists_center_convex_spec hT u
  rw [hbr_eq u huS] at hv
  have hlt := hT.vertexLength_lt_of_isAncestor_ne hv.2 hne.symm
  rw [vertexLength_def, vertexLength_def, ← hdist u huS, ← hdist v hv.1] at hlt
  exact hlt

/-- If `u` and `v` are adjacent with `centerDist T u < centerDist T v`, then `v` lies in
`branchVerts hT u`. -/
theorem mem_branchVerts_of_adj {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    (hlt : centerDist T u < centerDist T v) :
    v ∈ branchVerts hT u := by
  have hvnc : v ∉ T.center := by
    intro hv
    rw [centerDist_eq_zero_of_mem_center hv] at hlt
    omega
  rw [mem_branchVerts_iff]
  refine ⟨hlt.le, fun _ z hz hzu hmem ↦ ?_, fun _ w hw ↦ ?_⟩
  · have hpath : (hT.uniquePath v u).support = [v, u] := by
      have hp : hadj.symm.toWalk.IsPath := Walk.IsPath.of_adj hadj.symm
      rw [← hT.uniquePath_eq_of_isPath hp]
      simp [Adj.toWalk]
    rw [hpath] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hvnc hz
    · rw [List.mem_singleton] at hmem'
      exact hzu hmem'
  · have hpath : (hT.uniquePath u v).support = [u, v] := by
      have hp : hadj.toWalk.IsPath := Walk.IsPath.of_adj hadj
      rw [← hT.uniquePath_eq_of_isPath hp]
      simp [Adj.toWalk]
    rw [hpath] at hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact le_rfl
    · rw [List.mem_singleton] at hw'
      exact hw' ▸ hlt.le

/-- If `u` and `v` are adjacent with `centerDist T u < centerDist T v`, then
`branchVerts hT v ⊆ branchVerts hT u`. -/
theorem adj_branchVerts_subset {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    (hlt : centerDist T u < centerDist T v) :
    branchVerts hT v ⊆ branchVerts hT u :=
  branchVerts_subset_of_mem hT (mem_branchVerts_of_adj hT hadj hlt)

end TreeBranches

/-! ### 3. Branch Layers -/

section BranchLayers

/-- The `m`-th branch layer of `u` in a finite tree `T`: the intersection `D_m ∩ V(B^u)`. -/
noncomputable def branchLayer {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) (m : ℕ) : Set V :=
  centerLayer T m ∩ branchVerts hT u

/-- Definitional unfolding of `branchLayer`. -/
theorem branchLayer_def {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) (m : ℕ) :
    branchLayer hT u m = centerLayer T m ∩ branchVerts hT u :=
  rfl

/-- Membership characterization for `branchLayer`. -/
@[simp, grind =]
theorem mem_branchLayer_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} {m : ℕ} :
    v ∈ branchLayer hT u m ↔ v ∈ centerLayer T m ∧ v ∈ branchVerts hT u :=
  Iff.rfl

/-- For `u ∈ centerLayer T m`, the `m`-th branch layer of `u` is `{u}`. -/
theorem branchLayer_self {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} {m : ℕ} (hu : u ∈ centerLayer T m) :
    branchLayer hT u m = {u} := by
  ext v
  rw [mem_branchLayer_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv_layer, hv_br⟩
    by_contra hne
    have hlt := centerDist_lt_of_mem_branchVerts_ne hT hv_br hne
    rw [mem_centerLayer_iff] at hu hv_layer
    omega
  · intro hv
    rw [hv]
    exact ⟨hu, self_mem_branchVerts hT u⟩

/-- For `u ∈ centerLayer T m`, the `m`-th branch layer of `u` has cardinality `1`. -/
theorem ncard_branchLayer_self {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} {m : ℕ} (hu : u ∈ centerLayer T m) :
    (branchLayer hT u m).ncard = 1 := by
  rw [branchLayer_self hT hu, Set.ncard_singleton]

/-- For `u ∈ centerLayer T m` and `d < m`, the `d`-th branch layer of `u` is empty. -/
theorem branchLayer_eq_empty_of_lt {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} {m d : ℕ} (hu : u ∈ centerLayer T m) (hdm : d < m) :
    branchLayer hT u d = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro v ⟨hv_layer, hv_br⟩
  have hle := centerDist_le_of_mem_branchVerts hT hv_br
  rw [mem_centerLayer_iff] at hu hv_layer
  omega

/-- Every branch layer strictly beyond `T.diam / 2` is empty. -/
theorem branchLayer_eq_empty_of_half_diam_lt {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) {d : ℕ} (hd : T.diam / 2 < d) :
    branchLayer hT u d = ∅ := by
  rw [branchLayer_def, centerLayer_eq_empty_of_lt hT hd, Set.empty_inter]

/-- For `u ∈ centerLayer T m`, the `(m + 1)`-th branch layer of `u` consists precisely of the
neighbors of `u` lying in `centerLayer T (m + 1)`. -/
theorem branchLayer_succ_eq_adj {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} {m : ℕ} (hu : u ∈ centerLayer T m) :
    branchLayer hT u (m + 1) = {w : V | T.Adj u w ∧ w ∈ centerLayer T (m + 1)} := by
  ext w
  rw [mem_branchLayer_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hw_layer, hw_br⟩
    refine ⟨?_, hw_layer⟩
    obtain ⟨c, S, -, -, huS, hdist, -, hbr_eq⟩ := exists_center_convex_spec hT u
    rw [hbr_eq u huS] at hw_br
    have hanc := hT.isAncestor_iff_dist_add_dist_eq.mp hw_br.2
    rw [← hdist u huS, ← hdist w hw_br.1] at hanc
    have hu_d : centerDist T u = m := hu
    have hw_d : centerDist T w = m + 1 := hw_layer
    rw [← dist_eq_one_iff_adj]
    omega
  · rintro ⟨hadj, hw_layer⟩
    refine ⟨hw_layer, mem_branchVerts_of_adj hT hadj ?_⟩
    rw [mem_centerLayer_iff] at hu hw_layer
    omega

private lemma exists_adj_centerDist_lt_of_pos {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} (hpos : 0 < centerDist T u) :
    ∃ v : V, T.Adj u v ∧ centerDist T v + 1 = centerDist T u := by
  obtain ⟨c, S, hc, hcS, huS, hdist, hconv, -⟩ := exists_center_convex_spec hT u
  have huc : u ≠ c := by
    rintro rfl
    rw [centerDist_eq_zero_of_mem_center hc] at hpos
    omega
  let v := hT.treeParent c u
  have hvS : v ∈ S := hconv hcS huS (hT.treeParent_isAncestor huc)
  refine ⟨v, (hT.adj_treeParent huc).symm, ?_⟩
  have hlen := hT.vertexLength_treeParent_add_one huc
  rw [vertexLength_def, vertexLength_def, ← hdist u huS, ← hdist v hvS] at hlen
  exact hlen

/-- If `u ∈ centerLayer T m` is a pendant vertex, then `branchLayer hT u (m + 1) = ∅`. -/
theorem branchLayer_succ_eq_empty_of_isPendant {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u : V} {m : ℕ} (hu : u ∈ centerLayer T m)
    (hp : T.IsPendant u) :
    branchLayer hT u (m + 1) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro w hw
  rw [branchLayer_succ_eq_adj hT hu, Set.mem_ofPred_eq] at hw
  obtain ⟨hadj_uw, hw_layer⟩ := hw
  obtain ⟨z, hz_adj, hz_uniq⟩ := hp.existsUnique_adj
  have hwu : w = z := hz_uniq w hadj_uw
  by_cases hm : m = 0
  · subst hm
    have hu_c : u ∈ T.center := (centerDist_eq_zero_iff hT).mp hu
    rcases Nat.even_or_odd T.diam with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hhalf : 1 ≤ T.diam / 2 := by
        have hle := centerDist_le_half_diam hT w
        rw [mem_centerLayer_iff] at hw_layer
        omega
      have h2 := two_le_ncard_centerLayer hT le_rfl hhalf
      have hbr_univ : branchVerts hT u = Set.univ := branchVerts_even_center hT ⟨k, hk⟩ hu_c
      have hsub : centerLayer T 1 ⊆ T.neighborSet u := by
        intro x hx
        have hx_br : x ∈ branchLayer hT u 1 := ⟨hx, hbr_univ ▸ Set.mem_univ x⟩
        rw [branchLayer_succ_eq_adj hT hu, Set.mem_ofPred_eq] at hx_br
        exact hx_br.1
      have hcard_le : (centerLayer T 1).ncard ≤ (T.neighborSet u).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      have hcoe : ((T.neighborFinset u : Finset V) : Set V) = T.neighborSet u := by
        ext x
        simp
      have hdeg1 : (T.neighborSet u).ncard = 1 := by
        rw [← hcoe, Set.ncard_coe_finset, T.card_neighborFinset_eq_degree]
        exact hp
      omega
    · obtain ⟨c₁, c₂, hadj_c, hcenter⟩ :=
        hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one hk
      have hu_cases : u = c₁ ∨ u = c₂ := by simpa [hcenter] using hu_c
      rcases hu_cases with rfl | rfl
      · have hwc₂ : w = c₂ := hwu.trans (hz_uniq c₂ hadj_c).symm
        have hc₂_c : c₂ ∈ T.center := by simp [hcenter]
        have h0 := centerDist_eq_zero_of_mem_center hc₂_c
        rw [← hwc₂] at h0
        have hw1 : centerDist T w = 1 := hw_layer
        omega
      · have hwc₁ : w = c₁ := hwu.trans (hz_uniq c₁ hadj_c.symm).symm
        have hc₁_c : c₁ ∈ T.center := by simp [hcenter]
        have h0 := centerDist_eq_zero_of_mem_center hc₁_c
        rw [← hwc₁] at h0
        have hw1 : centerDist T w = 1 := hw_layer
        omega
  · have hpos : 0 < centerDist T u := by
      rw [mem_centerLayer_iff] at hu
      omega
    obtain ⟨v, hadj_uv, hstep⟩ := exists_adj_centerDist_lt_of_pos hT hpos
    have hwv : w = v := hwu.trans (hz_uniq v hadj_uv).symm
    rw [← hwv] at hstep
    have hu_d : centerDist T u = m := hu
    have hw_d : centerDist T w = m + 1 := hw_layer
    omega

/-- If `u ∈ centerLayer T m` is a pendant vertex, then `branchLayer hT u d = ∅` for all `d > m`.
-/
theorem branchLayer_eq_empty_of_isPendant {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u : V} {m d : ℕ} (hu : u ∈ centerLayer T m)
    (hp : T.IsPendant u) (hmd : m < d) :
    branchLayer hT u d = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro v ⟨hv_layer, hv_br⟩
  have hne : u ≠ v := by
    rintro rfl
    rw [mem_centerLayer_iff] at hu hv_layer
    omega
  obtain ⟨c, S, -, -, huS, hdist, hconv, hbr_eq⟩ := exists_center_convex_spec hT u
  rw [hbr_eq u huS] at hv_br
  cases hpath : hT.uniquePath u v with
  | nil => exact (hne rfl).elim
  | @cons _ w _ hadj q =>
    have hw_supp : w ∈ (hT.uniquePath u v).support := by
      rw [hpath, Walk.support_cons]
      exact List.mem_cons_of_mem u q.start_mem_support
    have hwS : w ∈ S := hconv huS hv_br.1 hw_supp
    have hanc : T.dist c u + T.dist u v = T.dist c v :=
      hT.isAncestor_iff_dist_add_dist_eq.mp hv_br.2
    have hdist_uv : T.dist u w + T.dist w v = T.dist u v :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hw_supp
    have htri₁ : T.dist c v ≤ T.dist c w + T.dist w v := hT.connected.dist_triangle
    have htri₂ : T.dist c w ≤ T.dist c u + T.dist u w := hT.connected.dist_triangle
    have huw : T.dist u w = 1 := dist_eq_one_iff_adj.mpr hadj
    have hw_d : centerDist T w = m + 1 := by
      rw [hdist w hwS]
      have hu_d : centerDist T u = m := hu
      rw [hdist u huS] at hu_d
      omega
    have hw_in : w ∈ branchLayer hT u (m + 1) := by
      rw [branchLayer_succ_eq_adj hT hu, Set.mem_ofPred_eq]
      exact ⟨hadj, hw_d⟩
    rw [branchLayer_succ_eq_empty_of_isPendant hT hu hp] at hw_in
    exact hw_in

/-- If `u ∈ centerLayer T m` is a pendant vertex, then `(branchLayer hT u d).ncard = 0` for all
`d > m`. -/
theorem ncard_branchLayer_eq_zero_of_isPendant {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u : V} {m d : ℕ} (hu : u ∈ centerLayer T m)
    (hp : T.IsPendant u) (hmd : m < d) :
    (branchLayer hT u d).ncard = 0 := by
  rw [branchLayer_eq_empty_of_isPendant hT hu hp hmd, Set.ncard_empty]

end BranchLayers

/-! ### 4. Branch-Layer Counting Decomposition -/

section CountingDecomposition

private lemma dist_getVert_le_sub {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (p : T.Walk u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    T.dist (p.getVert a) (p.getVert b) ≤ b - a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    by_cases hba : a = b + 1
    · subst hba
      simp
    · have hab' : a ≤ b := by omega
      have h1 := ih hab' (by omega)
      have h2 : T.dist (p.getVert b) (p.getVert (b + 1)) = 1 :=
        dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))
      have htri : T.dist (p.getVert a) (p.getVert (b + 1)) ≤
          T.dist (p.getVert a) (p.getVert b) + T.dist (p.getVert b) (p.getVert (b + 1)) :=
        hT.connected.dist_triangle
      omega

private lemma dist_uniquePath_getVert_left {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {i : ℕ} (hi : i ≤ T.dist u v) :
    T.dist u ((hT.uniquePath u v).getVert i) = i := by
  let p := hT.uniquePath u v
  have hlen : p.length = T.dist u v := hT.uniquePath_length_eq_dist u v
  have h1 : T.dist u (p.getVert i) ≤ i := by
    simpa using dist_getVert_le_sub hT p (Nat.zero_le i) (hlen ▸ hi)
  have h2 : T.dist (p.getVert i) v ≤ p.length - i := by
    simpa [Walk.getVert_length] using dist_getVert_le_sub hT p (hlen ▸ hi) le_rfl
  have htri : T.dist u v ≤ T.dist u (p.getVert i) + T.dist (p.getVert i) v :=
    hT.connected.dist_triangle
  change T.dist u (p.getVert i) = i
  omega

private lemma isAncestor_of_mem_support_of_dist_le {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c u w v : V}
    (hu : u ∈ (hT.uniquePath c v).support) (hw : w ∈ (hT.uniquePath c v).support)
    (hle : T.dist c u ≤ T.dist c w) :
    hT.IsAncestor c u w := by
  have happ := hT.uniquePath_append_of_mem_support hw
  have hu' : u ∈ ((hT.uniquePath c w).append (hT.uniquePath w v)).support := by
    rwa [happ]
  rcases (Walk.mem_support_append_iff _ _).mp hu' with hleft | hright
  · exact hleft
  · have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hu
    have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
    have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hright
    have hwu : T.dist w u = 0 := by omega
    have heq : w = u := hT.connected.dist_eq_zero_iff.mp hwu
    subst heq
    exact hT.isAncestor_refl c w

/-- Vertices in the same branch layer `branchLayer hT u p` (`m < p`) have pairwise disjoint
branches. -/
theorem pairwise_disjoint_branchVerts_of_mem_branchLayer {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {u : V} {m p : ℕ}
    (hu : u ∈ centerLayer T m) (hmp : m < p) :
    Set.Pairwise (branchLayer hT u p)
      (fun w₁ w₂ ↦ Disjoint (branchVerts hT w₁) (branchVerts hT w₂)) := by
  intro w₁ hw₁ w₂ hw₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨c, S, -, -, huS, hdist, -, hbr_eq⟩ := exists_center_convex_spec hT u
  have hu_br : branchVerts hT u = S ∩ hT.sector c u := hbr_eq u huS
  have hw₁_S : w₁ ∈ S := (hu_br ▸ hw₁.2).1
  have hw₂_S : w₂ ∈ S := (hu_br ▸ hw₂.2).1
  rw [hbr_eq w₁ hw₁_S] at hx₁
  rw [hbr_eq w₂ hw₂_S] at hx₂
  have hlt1 : centerDist T u < centerDist T w₁ := by
    have hu_m : centerDist T u = m := hu
    have hw₁_p : centerDist T w₁ = p := hw₁.1
    omega
  have hd1 : T.dist c w₁ = p := by
    rw [← hdist w₁ hw₁_S]
    exact hw₁.1
  have hd2 : T.dist c w₂ = p := by
    rw [← hdist w₂ hw₂_S]
    exact hw₂.1
  have ha12 := isAncestor_of_mem_support_of_dist_le hT hx₁.2 hx₂.2 (by omega)
  have ha21 := isAncestor_of_mem_support_of_dist_le hT hx₂.2 hx₁.2 (by omega)
  exact hne (hT.isAncestor_antisymm ha12 ha21)

/-- For `u ∈ centerLayer T m` and `m < p < d`, the `d`-th branch layer `branchLayer hT u d` is the
union of `branchLayer hT w d` over `w ∈ branchLayer hT u p`. -/
theorem biUnion_branchLayer_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} {m p d : ℕ} (hu : u ∈ centerLayer T m)
    (hmp : m < p) (hpd : p < d) :
    (⋃ w ∈ branchLayer hT u p, branchLayer hT w d) = branchLayer hT u d := by
  ext v
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨w, ⟨_, hw_u⟩, hv_layer, hv_w⟩
    exact ⟨hv_layer, branchVerts_subset_of_mem hT hw_u hv_w⟩
  · intro hv
    obtain ⟨c, S, -, hcS, huS, hdist, hconv, hbr_eq⟩ := exists_center_convex_spec hT u
    have hv_br := hv.2
    rw [hbr_eq u huS] at hv_br
    have hdv : T.dist c v = d := by
      rw [← hdist v hv_br.1]
      exact hv.1
    have hdu : T.dist c u = m := by
      rw [← hdist u huS]
      exact hu
    let w := (hT.uniquePath c v).getVert p
    have hw_supp : w ∈ (hT.uniquePath c v).support := (hT.uniquePath c v).getVert_mem_support p
    have hwS : w ∈ S := hconv hcS hv_br.1 hw_supp
    have hdw : T.dist c w = p := dist_uniquePath_getVert_left hT (by omega)
    have hw_layer : w ∈ centerLayer T p := by
      rw [mem_centerLayer_iff, hdist w hwS]
      exact hdw
    have hw_u : w ∈ branchVerts hT u := by
      rw [hbr_eq u huS]
      exact ⟨hwS, isAncestor_of_mem_support_of_dist_le hT hv_br.2 hw_supp (by omega)⟩
    have hv_w : v ∈ branchVerts hT w := by
      rw [hbr_eq w hwS]
      exact ⟨hv_br.1, hw_supp⟩
    exact ⟨w, ⟨hw_layer, hw_u⟩, ⟨hv.1, hv_w⟩⟩

/-- For `u ∈ centerLayer T m`, `m < p < d`, and any finset `s` representing `branchLayer hT u p`,
the sum of `(branchLayer hT w d).ncard` over `w ∈ s` equals `(branchLayer hT u d).ncard`. -/
theorem sum_ncard_branchLayer_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} {m p d : ℕ} (hu : u ∈ centerLayer T m)
    (hmp : m < p) (hpd : p < d) {s : Finset V} (hs : (s : Set V) = branchLayer hT u p) :
    ∑ w ∈ s, (branchLayer hT w d).ncard = (branchLayer hT u d).ncard := by
  classical
  let f : V → Finset V := fun w ↦ (branchLayer hT w d).toFinset
  have hdisj : Set.PairwiseDisjoint (s : Set V) f := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [Function.onFun, ← Finset.disjoint_coe]
    have hpair := pairwise_disjoint_branchVerts_of_mem_branchLayer hT hu hmp
      (hs ▸ hw₁) (hs ▸ hw₂) hne
    have hdisj_layer : Disjoint (branchLayer hT w₁ d) (branchLayer hT w₂ d) :=
      Set.disjoint_of_subset Set.inter_subset_right Set.inter_subset_right hpair
    simpa [f] using hdisj_layer
  have hbiUnion : ((s.biUnion f : Finset V) : Set V) = branchLayer hT u d := by
    rw [Finset.coe_biUnion, hs]
    simpa [f] using biUnion_branchLayer_eq hT hu hmp hpd
  have hsum : ∑ w ∈ s, (branchLayer hT w d).ncard = (s.biUnion f).card := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [f, Set.ncard_eq_toFinset_card']
  rw [hsum, ← Set.ncard_coe_finset, hbiUnion]

/-- Finset form of `sum_ncard_branchLayer_eq` over `(branchLayer hT u p).toFinset`. -/
theorem sum_ncard_branchLayer_toFinset_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} {m p d : ℕ} (hu : u ∈ centerLayer T m)
    (hmp : m < p) (hpd : p < d) [Fintype (branchLayer hT u p)] :
    ∑ w ∈ (branchLayer hT u p).toFinset, (branchLayer hT w d).ncard =
      (branchLayer hT u d).ncard :=
  sum_ncard_branchLayer_eq hT hu hmp hpd (Set.coe_toFinset _)

/-- Specialization of the branch-layer summation identity to the immediate next layer `p = m + 1`
for any `u ∈ centerLayer T m` and `m + 1 < d`. -/
theorem sum_ncard_branchLayer_succ_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} {m d : ℕ} (hu : u ∈ centerLayer T m)
    (hmd : m + 1 < d) {s : Finset V} (hs : (s : Set V) = branchLayer hT u (m + 1)) :
    ∑ w ∈ s, (branchLayer hT w d).ncard = (branchLayer hT u d).ncard :=
  sum_ncard_branchLayer_eq hT hu (Nat.lt_succ_self m) hmd hs

/-- Finset form of `sum_ncard_branchLayer_succ_eq` over `(branchLayer hT u (m + 1)).toFinset`. -/
theorem sum_ncard_branchLayer_succ_toFinset_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} {m d : ℕ} (hu : u ∈ centerLayer T m)
    (hmd : m + 1 < d) [Fintype (branchLayer hT u (m + 1))] :
    ∑ w ∈ (branchLayer hT u (m + 1)).toFinset, (branchLayer hT w d).ncard =
      (branchLayer hT u d).ncard :=
  sum_ncard_branchLayer_toFinset_eq hT hu (Nat.lt_succ_self m) hmd

end CountingDecomposition

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete even-diameter witness on `pathGraph 5` (`diam = 4`, unique center `2`): checks
`centerDist`, `centerLayer`, `branchVerts`, and `branchLayer` summation. -/
theorem pathGraph_five_branchLayer_witness :
    let T := pathGraph 5
    let hT : T.IsTree := isTree_pathGraph.mpr (by decide)
    centerLayer T 0 = ({2} : Set (Fin 5)) ∧
      centerLayer T 1 = ({1, 3} : Set (Fin 5)) ∧
      branchVerts hT (1 : Fin 5) = ({0, 1} : Set (Fin 5)) ∧
      branchLayer hT (2 : Fin 5) 2 = ({0, 4} : Set (Fin 5)) ∧
      ∑ w ∈ ({1, 3} : Finset (Fin 5)), (branchLayer hT w 2).ncard =
        (branchLayer hT (2 : Fin 5) 2).ncard := by
  intro T hT
  have hdiam : T.diam = 4 := by simp [T, diam_pathGraph]
  have hrad : T.radius = 2 := hT.radius_eq_of_diam_eq_two_mul (k := 2) hdiam
  have hc2 : (2 : Fin 5) ∈ T.center := by
    rw [mem_center_iff, hrad, eccent_pathGraph]
    simp
  have hcenter : T.center = ({2} : Set (Fin 5)) :=
    hT.center_eq_singleton_of_diam_eq_two_mul (k := 2) hdiam hc2
  have hl0 : centerLayer T 0 = ({2} : Set (Fin 5)) :=
    centerLayer_zero_of_even hT ⟨2, by omega⟩ hc2
  have hl1 : centerLayer T 1 = ({1, 3} : Set (Fin 5)) := by
    ext v
    rw [mem_centerLayer_iff, centerDist_eq_dist_of_center_eq_singleton hcenter]
    fin_cases v <;> simp [T, dist_pathGraph_eq_natDist, Nat.dist]
  have hbr1 : branchVerts hT (1 : Fin 5) = ({0, 1} : Set (Fin 5)) := by
    rw [branchVerts_even_eq_sector hT ⟨2, by omega⟩ hc2 1]
    ext v
    rw [IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq]
    fin_cases v <;> simp [T, dist_pathGraph_eq_natDist, Nat.dist]
  have hbl2 : branchLayer hT (2 : Fin 5) 2 = ({0, 4} : Set (Fin 5)) := by
    rw [branchLayer_def, branchVerts_even_center hT ⟨2, by omega⟩ hc2, Set.inter_univ]
    ext v
    rw [mem_centerLayer_iff, centerDist_eq_dist_of_center_eq_singleton hcenter]
    fin_cases v <;> simp [T, dist_pathGraph_eq_natDist, Nat.dist]
  have hcoe : (({1, 3} : Finset (Fin 5)) : Set (Fin 5)) = branchLayer hT (2 : Fin 5) 1 := by
    rw [branchLayer_def, branchVerts_even_center hT ⟨2, by omega⟩ hc2, Set.inter_univ, hl1]
    simp
  have h20 : (2 : Fin 5) ∈ centerLayer T 0 := by simp [hl0]
  have hsum := sum_ncard_branchLayer_succ_eq (d := 2) hT h20 (by omega) hcoe
  exact ⟨hl0, hl1, hbr1, hbl2, hsum⟩

/-- Concrete odd-diameter witness on `pathGraph 4` (`diam = 3`, adjacent bicenter `{1, 2}`):
checks `centerLayer 0`, `branchVerts` of `1`, and `branchLayer` of `1` at layer `1`. -/
theorem pathGraph_four_branch_witness :
    let T := pathGraph 4
    let hT : T.IsTree := isTree_pathGraph.mpr (by decide)
    centerLayer T 0 = ({1, 2} : Set (Fin 4)) ∧
      branchVerts hT (1 : Fin 4) = ({0, 1} : Set (Fin 4)) ∧
      branchLayer hT (1 : Fin 4) 1 = ({0} : Set (Fin 4)) := by
  intro T hT
  obtain ⟨hdiam, -, hcenter, -⟩ := pathGraph_four_diam_radius_center
  have hc1 : (1 : Fin 4) ∈ T.center := by simp [T, hcenter]
  have hc2 : (2 : Fin 4) ∈ T.center := by simp [T, hcenter]
  have hl0 : centerLayer T 0 = ({1, 2} : Set (Fin 4)) :=
    centerLayer_zero_of_odd hT ⟨1, by omega⟩ hc1 hc2 (by decide)
  have hbr1 : branchVerts hT (1 : Fin 4) = ({0, 1} : Set (Fin 4)) := by
    rw [branchVerts_odd_center hT ⟨1, by omega⟩ hc1 hc2 (by decide)]
    exact pathGraph_four_bridge_and_pendant_witness.1
  have hbl1 : branchLayer hT (1 : Fin 4) 1 = ({0} : Set (Fin 4)) := by
    rw [branchLayer_def, hbr1]
    ext v
    rw [Set.mem_inter_iff, mem_centerLayer_iff,
      centerDist_eq_min_dist_of_center_eq_pair hcenter]
    fin_cases v <;> simp [dist_pathGraph_eq_natDist, Nat.dist]
  exact ⟨hl0, hbr1, hbl1⟩

end Witnesses

end Papers.arxiv_2202_09477
