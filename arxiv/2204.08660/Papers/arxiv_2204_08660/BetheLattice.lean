module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhriti Ranjan Dolai, M. krishna,
   "Smoothness of integrated density of states of the Anderson model on Bethe lattice in high
   disorder", arXiv:2204.08660, https://arxiv.org/abs/2204.08660. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.TreeRegeneration.RegularTree
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Algebra.Order.Chebyshev

/-!
# Bethe Lattice Geometry, Canonical Regular Tree, and Graph Laplacian

Formalization of the Bethe lattice $\mathbb{B}$ of coordination number $K + 1$, finite metric
balls $\Lambda_L$, shells $\Lambda_{L+1} \setminus \Lambda_L$, boundary edges $\partial\Lambda_L$,
the Hilbert space $\ell^2(\mathbb{B})$, projections $\chi_L$ and $P_n$, and the off-diagonal
graph Laplacian $\Delta$ and its finite-volume restrictions $\Delta_L$ for `arXiv:2204.08660`.

## Main declarations

* `Papers.arxiv_2204_08660.IsBetheLattice`, `Papers.arxiv_2204_08660.one_le_of_isBetheLattice`,
  `Papers.arxiv_2204_08660.countable_of_connected_locallyFinite`.
* `Papers.arxiv_2204_08660.ballVertices`, `Papers.arxiv_2204_08660.ballShell`,
  `Papers.arxiv_2204_08660.ballBoundary`, `Papers.arxiv_2204_08660.card_ballVertices_le`,
  `Papers.arxiv_2204_08660.card_ballShell_le`, `Papers.arxiv_2204_08660.card_ballBoundary_le`.
* `Papers.arxiv_2204_08660.isBetheLattice_regularTree`: `IsBetheLattice` instance on
  `SimpleGraph.regularTree (K + 1)` with root `SimpleGraph.reducedTreeRoot (K + 1)`.
* `Papers.arxiv_2204_08660.L2`, `Papers.arxiv_2204_08660.L2Ball`,
  `Papers.arxiv_2204_08660.delta`, `Papers.arxiv_2204_08660.deltaBall`,
  `Papers.arxiv_2204_08660.ballInclusion`, `Papers.arxiv_2204_08660.ballRestriction`,
  `Papers.arxiv_2204_08660.ballProj`, `Papers.arxiv_2204_08660.siteProj`.
* `Papers.arxiv_2204_08660.graphLaplacian`, `Papers.arxiv_2204_08660.finiteLaplacian`,
  `Papers.arxiv_2204_08660.norm_ballRestriction_graphLaplacian_sub_le`,
  `Papers.arxiv_2204_08660.tendsto_norm_sub_ballProj`.

## Source correspondence

* Section 1 of `main.tex` ($\mathbb{B}$, $\Lambda_L$,
  $\partial\Lambda_L$, $\ell^2(\mathbb{B})$, $\chi_L$, $P_n$, $\Delta$, $\Delta_L$) and Section 2
  volume estimates in .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08660

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace

/-! ### Bethe Lattice Predicate and Basic Consequences -/

section BetheLattice

/-- A Bethe lattice is an infinite locally finite tree that is regular of degree `K + 1`, with
a distinguished origin vertex. -/
@[mk_iff]
structure IsBetheLattice {B : Type*} (G : SimpleGraph B) [G.LocallyFinite] (K : ℕ)
    (origin : B) : Prop where
  /-- The vertex set is infinite. -/
  infinite : Infinite B
  /-- The underlying graph is a tree. -/
  isTree : G.IsTree
  /-- Every vertex has coordination number `K + 1`. -/
  isRegular : G.IsRegularOfDegree (K + 1)

/-- Any Bethe lattice has connectivity `K ≥ 1`, because a connected `1`-regular graph has at most
two vertices. -/
theorem one_le_of_isBetheLattice {B : Type*} {G : SimpleGraph B} [G.LocallyFinite]
    {K : ℕ} {origin : B} (hB : IsBetheLattice G K origin) : 1 ≤ K := by
  by_contra hlt
  have hK0 : K = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt)
  have hreg1 : G.IsRegularOfDegree 1 := by simpa [hK0] using hB.isRegular
  obtain ⟨u, hu_adj, hu_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp (hreg1 origin)
  obtain ⟨v0, _, hv0_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp (hreg1 u)
  have hu_orig : v0 = origin := (hv0_uniq origin hu_adj.symm).symm
  rw [hu_orig] at hv0_uniq
  have hwalk : ∀ {x y : B}, G.Walk x y → x = origin ∨ x = u → y = origin ∨ y = u := by
    intro x y p hx
    induction p with
    | nil => exact hx
    | @cons x z y hxz q ih =>
      apply ih
      rcases hx with rfl | rfl
      · exact Or.inr (hu_uniq z hxz)
      · exact Or.inl (hv0_uniq z hxz)
  have hsub : (Set.univ : Set B) ⊆ {origin, u} := fun v _ ↦ by
    obtain ⟨p⟩ := hB.isTree.connected origin v
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hwalk p (Or.inl rfl)
  exact hB.infinite.not_finite
    (Set.finite_univ_iff.mp (((Set.finite_singleton u).insert origin).subset hsub))

end BetheLattice

/-! ### Finite Metric Balls, Shells, Boundary, and Volume Bounds -/

section BallsAndBoundary

variable {B : Type*}

/-- The finite metric ball $\Lambda_L = \{n \in \mathbb{B} : d(0, n) \le L\}$, constructed
inductively by expanding neighborhoods from `origin`. -/
def ballVertices (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite] (origin : B) :
    ℕ → Finset B
  | 0 => {origin}
  | L + 1 =>
    let prev := ballVertices G origin L
    prev ∪ prev.biUnion fun u ↦ G.neighborFinset u

@[simp]
theorem ballVertices_zero (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite] (origin : B) :
    ballVertices G origin 0 = {origin} := by
  rfl

theorem ballVertices_succ (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite] (origin : B)
    (L : ℕ) :
    ballVertices G origin (L + 1) =
      ballVertices G origin L ∪ (ballVertices G origin L).biUnion fun u ↦ G.neighborFinset u := by
  rfl

/-- The origin lies in every ball `ballVertices G origin L`. -/
theorem self_mem_ballVertices (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite] (origin : B)
    (L : ℕ) : origin ∈ ballVertices G origin L := by
  induction L with
  | zero => simp
  | succ L ih => exact Finset.mem_union_left _ ih

/-- Monotonicity of finite metric balls in the radius `L`. -/
theorem ballVertices_mono (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite] (origin : B)
    {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) : ballVertices G origin L₁ ⊆ ballVertices G origin L₂ := by
  induction L₂, h using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ k _ ih => exact ih.trans Finset.subset_union_left

/-- Every neighbor of a vertex in `ballVertices G origin L` belongs to
`ballVertices G origin (L + 1)`. -/
theorem adj_mem_ballVertices_succ (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) {L : ℕ} {u v : B} (hu : u ∈ ballVertices G origin L) (huv : G.Adj u v) :
    v ∈ ballVertices G origin (L + 1) := by
  rw [ballVertices_succ]
  exact Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨u, hu, (G.mem_neighborFinset u v).mpr huv⟩)

private lemma walk_mem_ballVertices {G : SimpleGraph B} [DecidableEq B] [G.LocallyFinite]
    (origin : B) {x y : B} (p : G.Walk x y) (L : ℕ) (hx : x ∈ ballVertices G origin L) :
    y ∈ ballVertices G origin (L + p.length) := by
  induction p generalizing L with
  | nil => simpa using hx
  | @cons x z y hxz q ih =>
    have hz : z ∈ ballVertices G origin (L + 1) := adj_mem_ballVertices_succ G origin hx hxz
    simpa [SimpleGraph.Walk.length_cons, Nat.add_assoc, Nat.add_comm 1 q.length] using
      ih (L + 1) hz

/-- Membership in `ballVertices G origin L` coincides with `G.dist origin n ≤ L` for any connected
locally finite graph. -/
theorem mem_ballVertices_iff {G : SimpleGraph B} [DecidableEq B] [G.LocallyFinite]
    (hconn : G.Connected) {origin : B} {L : ℕ} {n : B} :
    n ∈ ballVertices G origin L ↔ G.dist origin n ≤ L := by
  constructor
  · intro hn
    induction L generalizing n with
    | zero =>
      rw [ballVertices_zero, Finset.mem_singleton] at hn
      simp [hn]
    | succ L ih =>
      rw [ballVertices_succ, Finset.mem_union, Finset.mem_biUnion] at hn
      rcases hn with h | ⟨u, hu, hun⟩
      · exact (ih h).trans (Nat.le_succ L)
      · have hadj : G.Adj u n := (G.mem_neighborFinset u n).mp hun
        have htri : G.dist origin n ≤ G.dist origin u + G.dist u n :=
          hadj.reachable.dist_triangle_right origin
        have h1 : G.dist u n = 1 := G.dist_eq_one_iff_adj.mpr hadj
        have hle := ih hu
        omega
  · intro hdist
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist origin n
    have hn : n ∈ ballVertices G origin (0 + p.length) :=
      walk_mem_ballVertices origin p 0 (self_mem_ballVertices G origin 0)
    rw [zero_add, hp] at hn
    exact ballVertices_mono G origin hdist hn

/-- The balls `ballVertices G origin L` exhaust `Finset B` cofinally as `L → ∞`. -/
theorem tendsto_ballVertices_atTop {G : SimpleGraph B} [DecidableEq B] [G.LocallyFinite]
    (hconn : G.Connected) (origin : B) : Tendsto (ballVertices G origin) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup (G.dist origin), fun L hL n hn ↦ ?_⟩
  rw [mem_ballVertices_iff hconn]
  exact (Finset.le_sup hn).trans hL

/-- Any connected locally finite simple graph has a countable vertex set. -/
theorem countable_of_connected_locallyFinite (G : SimpleGraph B) [G.LocallyFinite]
    (hconn : G.Connected) : Countable B := by
  classical
  obtain ⟨origin⟩ := hconn.nonempty
  have huniv : (Set.univ : Set B) ⊆ ⋃ L : ℕ, (ballVertices G origin L : Set B) := fun n _ ↦ by
    refine Set.mem_iUnion.mpr ⟨G.dist origin n, Finset.mem_coe.mpr ?_⟩
    exact (mem_ballVertices_iff hconn).mpr le_rfl
  exact Set.countable_univ_iff.mp
    ((Set.countable_iUnion fun L ↦ (ballVertices G origin L).countable_toSet).mono huniv)

/-- The outer shell $\Lambda_{L+1} \setminus \Lambda_L$. -/
@[expose]
def ballShell (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite] (origin : B) (L : ℕ) :
    Finset B :=
  ballVertices G origin (L + 1) \ ballVertices G origin L

@[simp]
theorem mem_ballShell_iff (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite] (origin : B)
    (L : ℕ) (n : B) :
    n ∈ ballShell G origin L ↔
      n ∈ ballVertices G origin (L + 1) ∧ n ∉ ballVertices G origin L :=
  Finset.mem_sdiff

theorem ballShell_subset_ballVertices_succ (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) :
    ballShell G origin L ⊆ ballVertices G origin (L + 1) :=
  Finset.sdiff_subset

/-- In a connected locally finite graph, the shell `ballShell G origin L` consists of all
vertices at distance `L + 1` from `origin`. -/
theorem mem_ballShell_iff_dist {G : SimpleGraph B} [DecidableEq B] [G.LocallyFinite]
    (hconn : G.Connected) {origin : B} {L : ℕ} {n : B} :
    n ∈ ballShell G origin L ↔ G.dist origin n = L + 1 := by
  rw [mem_ballShell_iff, mem_ballVertices_iff hconn, mem_ballVertices_iff hconn]
  omega

/-- The boundary edge set $\partial \Lambda_L = \{(m, k) \in \Lambda_L \times
(\mathbb{B} \setminus \Lambda_L) : d(m, k) = 1\}$. Note that any neighbor of `m ∈ Λ_L` outside
`Λ_L` automatically lies in the shell $\Lambda_{L+1} \setminus \Lambda_L$. -/
def ballBoundary (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite] (origin : B) (L : ℕ) :
    Finset (B × B) :=
  (ballVertices G origin L).biUnion fun m ↦
    (G.neighborFinset m ∩ ballShell G origin L).image fun k ↦ (m, k)

@[simp]
theorem mem_ballBoundary_iff (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite] (origin : B)
    (L : ℕ) (p : B × B) :
    p ∈ ballBoundary G origin L ↔
      p.1 ∈ ballVertices G origin L ∧ p.2 ∈ ballShell G origin L ∧ G.Adj p.1 p.2 := by
  simp only [ballBoundary, Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨m, hm, k, ⟨hadj, hk⟩, rfl⟩
    exact ⟨hm, hk, hadj⟩
  · rintro ⟨hm, hk, hadj⟩
    exact ⟨p.1, hm, p.2, ⟨hadj, hk⟩, by ext <;> rfl⟩

/-- If `m ∈ ballVertices G origin L`, `k ∉ ballVertices G origin L`, and `G.Adj m k`, then in a
connected graph `G.dist origin m = L` and `G.dist origin k = L + 1`. -/
theorem dist_eq_of_boundary {G : SimpleGraph B} [DecidableEq B] [G.LocallyFinite]
    (hconn : G.Connected) {origin : B} {L : ℕ} {m k : B}
    (hm : m ∈ ballVertices G origin L) (hk : k ∉ ballVertices G origin L) (hadj : G.Adj m k) :
    G.dist origin m = L ∧ G.dist origin k = L + 1 := by
  have hk1 : k ∈ ballVertices G origin (L + 1) := adj_mem_ballVertices_succ G origin hm hadj
  have hm_le : G.dist origin m ≤ L := (mem_ballVertices_iff hconn).mp hm
  have hk_le : G.dist origin k ≤ L + 1 := (mem_ballVertices_iff hconn).mp hk1
  have hk_gt : L < G.dist origin k := by
    by_contra hnot
    exact hk ((mem_ballVertices_iff hconn).mpr (Nat.le_of_not_lt hnot))
  have hk_eq : G.dist origin k = L + 1 := by omega
  have htri : G.dist origin k ≤ G.dist origin m + G.dist m k :=
    hadj.reachable.dist_triangle_right origin
  have hmk1 : G.dist m k = 1 := G.dist_eq_one_iff_adj.mpr hadj
  have hm_eq : G.dist origin m = L := by omega
  exact ⟨hm_eq, hk_eq⟩

/-- Distance characterization for pairs `(m, k) ∈ ballBoundary G origin L`. -/
theorem dist_eq_of_mem_ballBoundary {G : SimpleGraph B} [DecidableEq B] [G.LocallyFinite]
    (hconn : G.Connected) {origin : B} {L : ℕ} {m k : B}
    (hmk : (m, k) ∈ ballBoundary G origin L) :
    G.dist origin m = L ∧ G.dist origin k = L + 1 := by
  rw [mem_ballBoundary_iff] at hmk
  exact dist_eq_of_boundary hconn hmk.1 (Finset.mem_sdiff.mp hmk.2.1).2 hmk.2.2

/-- Exact shell cardinality bound `(ballShell G origin L).card ≤ (K + 1) * K ^ L` when all
vertices have degree at most `K + 1`. -/
theorem card_ballShell_le_mul_pow {G : SimpleGraph B} [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : ∀ v : B, G.degree v ≤ K + 1) (origin : B) (L : ℕ) :
    (ballShell G origin L).card ≤ (K + 1) * K ^ L := by
  induction L with
  | zero =>
    have hsub : ballShell G origin 0 ⊆ G.neighborFinset origin := by
      intro v hv
      rw [mem_ballShell_iff, ballVertices_succ, ballVertices_zero] at hv
      simpa using (Finset.mem_union.mp hv.1).resolve_left hv.2
    calc (ballShell G origin 0).card ≤ (G.neighborFinset origin).card := Finset.card_le_card hsub
      _ = G.degree origin := G.card_neighborFinset_eq_degree origin
      _ ≤ K + 1 := hd origin
      _ = (K + 1) * K ^ 0 := by simp
  | succ L ih =>
    have hsub : ballShell G origin (L + 1) ⊆
        (ballShell G origin L).biUnion fun u ↦ G.neighborFinset u ∩ ballShell G origin (L + 1) := by
      intro v hv
      rw [mem_ballShell_iff] at hv
      have hv_succ : v ∈ ballVertices G origin (L + 2) := hv.1
      rw [ballVertices_succ] at hv_succ
      obtain ⟨u, hu1, huv⟩ := Finset.mem_biUnion.mp
        ((Finset.mem_union.mp hv_succ).resolve_left hv.2)
      have hu_not : u ∉ ballVertices G origin L := fun hu0 ↦
        hv.2 (adj_mem_ballVertices_succ G origin hu0 ((G.mem_neighborFinset u v).mp huv))
      exact Finset.mem_biUnion.mpr
        ⟨u, Finset.mem_sdiff.mpr ⟨hu1, hu_not⟩, Finset.mem_inter.mpr ⟨huv, Finset.mem_sdiff.mpr hv⟩⟩
    have hstep : ∀ u ∈ ballShell G origin L,
        (G.neighborFinset u ∩ ballShell G origin (L + 1)).card ≤ K := by
      intro u hu
      have hu_sdiff := Finset.mem_sdiff.mp hu
      have hu_succ := hu_sdiff.1
      rw [ballVertices_succ] at hu_succ
      obtain ⟨w, hw0, hwu⟩ := Finset.mem_biUnion.mp
        ((Finset.mem_union.mp hu_succ).resolve_left hu_sdiff.2)
      have hadj : G.Adj u w := ((G.mem_neighborFinset w u).mp hwu).symm
      have hw_not : w ∉ ballShell G origin (L + 1) := fun hw_sh ↦
        (Finset.mem_sdiff.mp hw_sh).2 (ballVertices_mono G origin (Nat.le_succ L) hw0)
      have hsub_u : G.neighborFinset u ∩ ballShell G origin (L + 1) ⊆
          (G.neighborFinset u).erase w := fun z hz ↦ by
        rw [Finset.mem_inter] at hz
        exact Finset.mem_erase.mpr ⟨fun hzw ↦ hw_not (hzw ▸ hz.2), hz.1⟩
      calc (G.neighborFinset u ∩ ballShell G origin (L + 1)).card
          ≤ ((G.neighborFinset u).erase w).card := Finset.card_le_card hsub_u
        _ = (G.neighborFinset u).card - 1 :=
            Finset.card_erase_of_mem ((G.mem_neighborFinset u w).mpr hadj)
        _ = G.degree u - 1 := by rw [G.card_neighborFinset_eq_degree u]
        _ ≤ (K + 1) - 1 := Nat.sub_le_sub_right (hd u) 1
        _ = K := Nat.add_sub_cancel K 1
    calc (ballShell G origin (L + 1)).card
        ≤ ((ballShell G origin L).biUnion
            fun u ↦ G.neighborFinset u ∩ ballShell G origin (L + 1)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ ballShell G origin L,
            (G.neighborFinset u ∩ ballShell G origin (L + 1)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ ballShell G origin L, K := Finset.sum_le_sum hstep
      _ = (ballShell G origin L).card * K := by simp
      _ ≤ ((K + 1) * K ^ L) * K := Nat.mul_le_mul_right K ih
      _ = (K + 1) * K ^ (L + 1) := by rw [Nat.mul_assoc, ← Nat.pow_succ]

/-- Volume bound on `ballVertices G origin L` for `K ≥ 1`:
`|(ballVertices G origin L)| ≤ (K + 1) ^ (L + 1)`. -/
theorem card_ballVertices_le {G : SimpleGraph B} [DecidableEq B] [G.LocallyFinite] {K : ℕ}
    (hd : G.IsRegularOfDegree (K + 1)) (hK : 1 ≤ K) (origin : B) (L : ℕ) :
    (ballVertices G origin L).card ≤ (K + 1) ^ (L + 1) := by
  induction L with
  | zero => rw [ballVertices_zero, Finset.card_singleton, pow_one]; omega
  | succ L ih =>
    have hsplit :
        ballVertices G origin (L + 1) = ballVertices G origin L ∪ ballShell G origin L := by
      rw [ballShell, Finset.union_sdiff_of_subset (ballVertices_mono G origin (Nat.le_succ L))]
    have hpow : K ^ L ≤ K * (K + 1) ^ L := by
      calc K ^ L ≤ (K + 1) ^ L := Nat.pow_le_pow_left (Nat.le_succ K) L
        _ = 1 * (K + 1) ^ L := (one_mul _).symm
        _ ≤ K * (K + 1) ^ L := Nat.mul_le_mul_right _ hK
    have hsh2 : (ballShell G origin L).card ≤ K * (K + 1) ^ (L + 1) := by
      calc (ballShell G origin L).card ≤ (K + 1) * K ^ L :=
            card_ballShell_le_mul_pow (fun v ↦ (hd v).le) origin L
        _ ≤ (K + 1) * (K * (K + 1) ^ L) := Nat.mul_le_mul_left _ hpow
        _ = K * (K + 1) ^ (L + 1) := by rw [pow_succ']; ring
    calc (ballVertices G origin (L + 1)).card
        ≤ (ballVertices G origin L).card + (ballShell G origin L).card := by
          rw [hsplit]; exact Finset.card_union_le _ _
      _ ≤ (K + 1) ^ (L + 1) + K * (K + 1) ^ (L + 1) := Nat.add_le_add ih hsh2
      _ = (K + 1) ^ (L + 2) := by rw [pow_succ']; ring

/-- Volume bound on the shell `ballShell G origin L`:
`(ballShell G origin L).card ≤ (K + 1) ^ (L + 2)`. -/
theorem card_ballShell_le {G : SimpleGraph B} [DecidableEq B] [G.LocallyFinite] {K : ℕ}
    (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (L : ℕ) :
    (ballShell G origin L).card ≤ (K + 1) ^ (L + 2) := by
  calc (ballShell G origin L).card ≤ (K + 1) * K ^ L :=
        card_ballShell_le_mul_pow (fun v ↦ (hd v).le) origin L
    _ ≤ (K + 1) * (K + 1) ^ L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ K) L)
    _ = (K + 1) ^ (L + 1) := (pow_succ' _ _).symm
    _ ≤ (K + 1) ^ (L + 2) := Nat.pow_le_pow_right (Nat.succ_pos K) (Nat.le_succ _)

/-- Volume bound on the boundary `ballBoundary G origin L`:
`(ballBoundary G origin L).card ≤ (K + 1) ^ (2 * L + 3)`. -/
theorem card_ballBoundary_le {G : SimpleGraph B} [DecidableEq B] [G.LocallyFinite] {K : ℕ}
    (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (L : ℕ) :
    (ballBoundary G origin L).card ≤ (K + 1) ^ (2 * L + 3) := by
  have hsub : ballBoundary G origin L ⊆
      (ballShell G origin L).biUnion fun k ↦ (G.neighborFinset k).image fun m ↦ (m, k) := by
    rintro ⟨m, k⟩ hmk
    rw [mem_ballBoundary_iff] at hmk
    exact Finset.mem_biUnion.mpr ⟨k, hmk.2.1,
      Finset.mem_image.mpr ⟨m, (G.mem_neighborFinset k m).mpr hmk.2.2.symm, rfl⟩⟩
  have hbi : (ballBoundary G origin L).card ≤ (ballShell G origin L).card * (K + 1) := by
    calc (ballBoundary G origin L).card
        ≤ ((ballShell G origin L).biUnion
            fun k ↦ (G.neighborFinset k).image fun m ↦ (m, k)).card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ ballShell G origin L,
            ((G.neighborFinset k).image fun m ↦ (m, k)).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ ballShell G origin L, (G.neighborFinset k).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = ∑ _k ∈ ballShell G origin L, (K + 1) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [G.card_neighborFinset_eq_degree k, hd k]
      _ = (ballShell G origin L).card * (K + 1) := by simp
  calc (ballBoundary G origin L).card ≤ (ballShell G origin L).card * (K + 1) := hbi
    _ ≤ (K + 1) ^ (L + 2) * (K + 1) := Nat.mul_le_mul_right _ (card_ballShell_le hd origin L)
    _ = (K + 1) ^ (L + 3) := (pow_succ _ _).symm
    _ ≤ (K + 1) ^ (2 * L + 3) := Nat.pow_le_pow_right (Nat.succ_pos K) (by omega)

/-- Bethe-lattice ball volume bound `(ballVertices G origin L).card ≤ (K + 1) ^ (L + 1)`. -/
theorem IsBetheLattice.card_ballVertices_le {G : SimpleGraph B} [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} {origin : B} (hB : IsBetheLattice G K origin) (L : ℕ) :
    (ballVertices G origin L).card ≤ (K + 1) ^ (L + 1) :=
  Papers.arxiv_2204_08660.card_ballVertices_le hB.isRegular (one_le_of_isBetheLattice hB)
    origin L

/-- Bethe-lattice shell volume bound `(ballShell G origin L).card ≤ (K + 1) ^ (L + 2)`. -/
theorem IsBetheLattice.card_ballShell_le {G : SimpleGraph B} [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} {origin : B} (hB : IsBetheLattice G K origin) (L : ℕ) :
    (ballShell G origin L).card ≤ (K + 1) ^ (L + 2) :=
  Papers.arxiv_2204_08660.card_ballShell_le hB.isRegular origin L

/-- Bethe-lattice boundary volume bound `(ballBoundary G origin L).card ≤ (K + 1) ^ (2 * L + 3)`. -/
theorem IsBetheLattice.card_ballBoundary_le {G : SimpleGraph B} [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} {origin : B} (hB : IsBetheLattice G K origin) (L : ℕ) :
    (ballBoundary G origin L).card ≤ (K + 1) ^ (2 * L + 3) :=
  Papers.arxiv_2204_08660.card_ballBoundary_le hB.isRegular origin L

end BallsAndBoundary

/-! ### Canonical Regular Tree Witness (Non-Vacuity) -/

section RegularTreeWitness

private def altWord (K : ℕ) (hK : 1 ≤ K) : ℕ → List (Fin (K + 1))
  | 0 => []
  | n + 1 => (if n % 2 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩) :: altWord K hK n

private lemma altWord_length (K : ℕ) (hK : 1 ≤ K) (n : ℕ) : (altWord K hK n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [altWord, ih]

private lemma altWord_isChain (K : ℕ) (hK : 1 ≤ K) (n : ℕ) :
    (altWord K hK n).IsChain (· ≠ ·) := by
  induction n with
  | zero => exact List.isChain_nil
  | succ n ih =>
    cases n with
    | zero => exact List.isChain_singleton _
    | succ m =>
      refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
      split_ifs with h1 h2
      · omega
      · exact Fin.ne_of_val_ne (by simp)
      · exact Fin.ne_of_val_ne (by simp)
      · omega

/-- For every `K ≥ 1`, the canonical `(K + 1)`-regular tree `SimpleGraph.regularTree (K + 1)` is
a Bethe lattice with origin `SimpleGraph.reducedTreeRoot (K + 1)`. -/
theorem isBetheLattice_regularTree {K : ℕ} (hK : 1 ≤ K) :
    IsBetheLattice (SimpleGraph.regularTree (K + 1)) K (SimpleGraph.reducedTreeRoot (K + 1)) where
  infinite := Infinite.of_injective
    (fun n ↦ (⟨altWord K hK n, altWord_isChain K hK n⟩ : SimpleGraph.ReducedTreeWord (K + 1)))
    fun m n h ↦ by
      simpa [altWord_length] using
        congrArg (List.length ∘ SimpleGraph.ReducedTreeWord.word) h
  isTree := SimpleGraph.isTree_regularTree (K + 1)
  isRegular := SimpleGraph.isRegularOfDegree_regularTree (K + 1)

end RegularTreeWitness

/-! ### Hilbert Space $\ell^2(\mathbb{B})$, Projections, and Graph Laplacian -/

section HilbertAndLaplacian

/-- The complex Hilbert space $\ell^2(B)$ of square-summable functions `B → ℂ`. -/
abbrev L2 (B : Type*) : Type _ := lp (fun _ : B ↦ ℂ) 2

/-- The finite-dimensional Hilbert space $\ell^2(\Lambda_L)$ on the ball of radius `L`. -/
abbrev L2Ball {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) : Type _ :=
  lp (fun _ : ↥(ballVertices G origin L) ↦ ℂ) 2

/-- Standard basis vector $\delta_n \in \ell^2(B)$ supported at vertex `n`. -/
noncomputable def delta (B : Type*) [DecidableEq B] (n : B) : L2 B := lp.single 2 n (1 : ℂ)

@[simp]
theorem delta_apply (B : Type*) [DecidableEq B] (n m : B) :
    delta B n m = if m = n then 1 else 0 := by simp [delta, lp.single_apply, Pi.single_apply]

@[simp]
theorem norm_delta (B : Type*) [DecidableEq B] (n : B) : ‖delta B n‖ = 1 := by
  simp [delta, lp.norm_single]

@[simp]
theorem inner_delta_left (B : Type*) [DecidableEq B] (n : B) (u : L2 B) :
    ⟪delta B n, u⟫_ℂ = u n := by simp [delta, lp.inner_single_left, RCLike.inner_apply]

@[simp]
theorem inner_delta_right (B : Type*) [DecidableEq B] (n : B) (u : L2 B) :
    ⟪u, delta B n⟫_ℂ = starRingEnd ℂ (u n) := by
  simp [delta, lp.inner_single_right, RCLike.inner_apply]

/-- Standard basis vector on `L2Ball G origin L` supported at `n : ↥(ballVertices G origin L)`. -/
noncomputable def deltaBall {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) (n : ↥(ballVertices G origin L)) : L2Ball G origin L :=
  lp.single 2 n (1 : ℂ)

@[simp]
theorem deltaBall_apply {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) (n m : ↥(ballVertices G origin L)) :
    deltaBall G origin L n m = if m = n then 1 else 0 := by
  simp [deltaBall, lp.single_apply, Pi.single_apply]

@[simp]
theorem inner_deltaBall_left {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) (n : ↥(ballVertices G origin L)) (v : L2Ball G origin L) :
    ⟪deltaBall G origin L n, v⟫_ℂ = v n := by
  simp [deltaBall, lp.inner_single_left, RCLike.inner_apply]

@[simp]
theorem inner_deltaBall_right {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) (n : ↥(ballVertices G origin L)) (v : L2Ball G origin L) :
    ⟪v, deltaBall G origin L n⟫_ℂ = starRingEnd ℂ (v n) := by
  simp [deltaBall, lp.inner_single_right, RCLike.inner_apply]

/-- Summability certificate for zero extension of a vector in `L2Ball G origin L` to `L2 B`. -/
theorem ballInclusion_hasSum {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) (v : L2Ball G origin L) :
    HasSum (fun n : B ↦ ‖if h : n ∈ ballVertices G origin L then v ⟨n, h⟩ else 0‖ ^
      (2 : ℝ≥0∞).toReal) (‖v‖ ^ (2 : ℝ≥0∞).toReal) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hhs : HasSum (fun n : B ↦
      ‖if h : n ∈ ballVertices G origin L then v ⟨n, h⟩ else 0‖ ^ (2 : ℝ≥0∞).toReal)
      (∑ n ∈ ballVertices G origin L,
        ‖if h : n ∈ ballVertices G origin L then v ⟨n, h⟩ else 0‖ ^ (2 : ℝ≥0∞).toReal) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [hn]
  have hsum : ∑ n ∈ ballVertices G origin L,
      ‖if h : n ∈ ballVertices G origin L then v ⟨n, h⟩ else 0‖ ^ (2 : ℝ≥0∞).toReal =
      ‖v‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum hp v, tsum_fintype, ← Finset.sum_attach (ballVertices G origin L)
      fun n ↦ ‖if h : n ∈ ballVertices G origin L then v ⟨n, h⟩ else 0‖ ^ (2 : ℝ≥0∞).toReal,
      ← Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [n.2]
  rwa [hsum] at hhs

/-- Isometric inclusion of $\ell^2(\Lambda_L)$ into $\ell^2(\mathbb{B})$ by zero extension
outside $\Lambda_L$. -/
noncomputable def ballInclusion {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) : L2Ball G origin L →ₗᵢ[ℂ] L2 B where
  toFun v :=
    ⟨fun n ↦ if h : n ∈ ballVertices G origin L then v ⟨n, h⟩ else 0,
      memℓp_gen (ballInclusion_hasSum G origin L v).summable⟩
  map_add' v₁ v₂ := by
    ext n
    change (if h : n ∈ ballVertices G origin L then v₁ ⟨n, h⟩ + v₂ ⟨n, h⟩ else 0) =
      (if h : n ∈ ballVertices G origin L then v₁ ⟨n, h⟩ else 0) +
        (if h : n ∈ ballVertices G origin L then v₂ ⟨n, h⟩ else 0)
    split_ifs <;> simp
  map_smul' c v := by
    ext n
    change (if h : n ∈ ballVertices G origin L then c * v ⟨n, h⟩ else 0) =
      c * (if h : n ∈ ballVertices G origin L then v ⟨n, h⟩ else 0)
    split_ifs <;> simp
  norm_map' v := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have heq := (lp.hasSum_norm hp ⟨fun n ↦ if h : n ∈ ballVertices G origin L then v ⟨n, h⟩ else 0,
      memℓp_gen (ballInclusion_hasSum G origin L v).summable⟩).unique
      (ballInclusion_hasSum G origin L v)
    exact Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) heq

@[simp]
theorem ballInclusion_apply {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) (v : L2Ball G origin L) (n : B) :
    ballInclusion G origin L v n = if h : n ∈ ballVertices G origin L then v ⟨n, h⟩ else 0 := by
  simp [ballInclusion]

theorem opNorm_ballInclusion_le {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) : ‖(ballInclusion G origin L).toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp

@[simp]
theorem ballInclusion_deltaBall {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) (n : ↥(ballVertices G origin L)) :
    ballInclusion G origin L (deltaBall G origin L n) = delta B n.1 := by
  ext m
  by_cases hm : m = n.1
  · subst hm; simp [n.2]
  · simp only [ballInclusion_apply, deltaBall_apply, delta_apply, hm, ↓reduceIte]
    split_ifs with h1 h2 <;> [exact absurd (congrArg Subtype.val h2) hm; rfl; rfl]

/-- Orthogonal restriction $\ell^2(\mathbb{B}) \to \ell^2(\Lambda_L)$, defined as the Hilbert-space
adjoint of `ballInclusion`. -/
noncomputable def ballRestriction {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) : L2 B →L[ℂ] L2Ball G origin L :=
  (ballInclusion G origin L).toContinuousLinearMap†

@[simp]
theorem ballRestriction_apply {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) (u : L2 B) (n : ↥(ballVertices G origin L)) :
    ballRestriction G origin L u n = u n.1 := by
  calc ballRestriction G origin L u n
      = ⟪deltaBall G origin L n, ballRestriction G origin L u⟫_ℂ :=
        (inner_deltaBall_left G origin L n _).symm
    _ = ⟪(ballInclusion G origin L).toContinuousLinearMap (deltaBall G origin L n), u⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = ⟪delta B n.1, u⟫_ℂ := by simp
    _ = u n.1 := inner_delta_left B n.1 u

theorem norm_ballRestriction_apply_le {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) (u : L2 B) :
    ‖ballRestriction G origin L u‖ ≤ ‖u‖ := by
  have hnorm : ‖ballRestriction G origin L‖ ≤ 1 := by
    rw [ballRestriction, LinearIsometryEquiv.norm_map]
    exact opNorm_ballInclusion_le G origin L
  simpa using (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u))

@[simp]
theorem ballRestriction_comp_ballInclusion {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) :
    ballRestriction G origin L ∘L (ballInclusion G origin L).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (L2Ball G origin L) := by ext v n; simp

@[simp]
theorem ballRestriction_ballInclusion {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) (v : L2Ball G origin L) :
    ballRestriction G origin L (ballInclusion G origin L v) = v := by ext n; simp

/-- Orthogonal projection $\chi_L$ onto the subspace $\ell^2(\Lambda_L) \subseteq \ell^2(B)$. -/
noncomputable def ballProj {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) : L2 B →L[ℂ] L2 B :=
  (ballInclusion G origin L).toContinuousLinearMap ∘L ballRestriction G origin L

@[simp]
theorem ballProj_apply {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) (u : L2 B) (n : B) :
    ballProj G origin L u n = if n ∈ ballVertices G origin L then u n else 0 := by simp [ballProj]

theorem isSelfAdjoint_ballProj {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) : IsSelfAdjoint (ballProj G origin L) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ballProj, ballRestriction,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

@[simp]
theorem ballProj_idem {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) :
    ballProj G origin L ∘L ballProj G origin L = ballProj G origin L := by
  ext u n; simp only [ContinuousLinearMap.comp_apply, ballProj_apply]; split_ifs <;> rfl

@[simp]
theorem ballProj_apply_idem {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) (u : L2 B) :
    ballProj G origin L (ballProj G origin L u) = ballProj G origin L u :=
  DFunLike.congr_fun (ballProj_idem G origin L) u

theorem ballProj_eq_sum_single {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (origin : B) (L : ℕ) (u : L2 B) :
    ballProj G origin L u = ∑ n ∈ ballVertices G origin L, lp.single 2 n (u n) := by
  ext m; rw [ballProj_apply, lp.coeFn_sum, Finset.sum_apply]
  simp [lp.single_apply, Finset.sum_pi_single]

/-- Rank-one orthogonal projection $P_n = |\delta_n\rangle\langle \delta_n|$ onto the site `n`. -/
noncomputable def siteProj {B : Type*} [DecidableEq B] (n : B) : L2 B →L[ℂ] L2 B :=
  (innerSL ℂ (delta B n)).smulRight (delta B n)

@[simp]
theorem siteProj_apply {B : Type*} [DecidableEq B] (n m : B) (u : L2 B) :
    siteProj n u m = if m = n then u n else 0 := by
  simp only [siteProj, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_delta_left, lp.coeFn_smul, Pi.smul_apply, delta_apply, smul_eq_mul]
  split_ifs <;> simp

theorem siteProj_eq_smul_delta {B : Type*} [DecidableEq B] (n : B) (u : L2 B) :
    siteProj n u = (u n) • delta B n := by simp [siteProj]

theorem isSelfAdjoint_siteProj {B : Type*} [DecidableEq B] (n : B) :
    IsSelfAdjoint (siteProj n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [siteProj_eq_smul_delta, inner_smul_left, inner_smul_right, inner_delta_left,
    inner_delta_right]
  ring

@[simp]
theorem siteProj_idem {B : Type*} [DecidableEq B] (n : B) :
    siteProj n ∘L siteProj n = siteProj n := by
  ext u m; simp only [ContinuousLinearMap.comp_apply, siteProj_apply]; split_ifs <;> simp_all

theorem ballProj_eq_sum_siteProj {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) :
    ballProj G origin L = ∑ n ∈ ballVertices G origin L, siteProj n := by
  ext u m
  rw [ballProj_apply, sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [siteProj_apply]
  rw [Finset.sum_ite_eq]

theorem ballProj_succ_eq_add_sum_ballShell {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L : ℕ) :
    ballProj G origin (L + 1) = ballProj G origin L + ∑ n ∈ ballShell G origin L, siteProj n := by
  rw [ballProj_eq_sum_siteProj, ballProj_eq_sum_siteProj, ballShell,
    ← Finset.sum_sdiff (ballVertices_mono G origin (Nat.le_succ L)), add_comm]

/-- Finite partial-sum $\ell^2$ estimate for the graph Laplacian on a `(K + 1)`-regular graph. -/
theorem graphLaplacian_sum_sq_le {B : Type*} (G : SimpleGraph B) [G.LocallyFinite] {K : ℕ}
    (hd : G.IsRegularOfDegree (K + 1)) (u : L2 B) (s : Finset B) :
    ∑ n ∈ s, ‖∑ k ∈ G.neighborFinset n, u k‖ ^ (2 : ℝ≥0∞).toReal ≤
      (((K : ℝ) + 1) * ‖u‖) ^ (2 : ℝ≥0∞).toReal := by
  classical
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  have hpoint : ∀ n : B, ‖∑ k ∈ G.neighborFinset n, u k‖ ^ (2 : ℝ) ≤
      ((K : ℝ) + 1) * ∑ k ∈ G.neighborFinset n, ‖u k‖ ^ (2 : ℝ) := fun n ↦ by
    have hnorm : ‖∑ k ∈ G.neighborFinset n, u k‖ ^ (2 : ℝ) ≤
        (∑ k ∈ G.neighborFinset n, ‖u k‖) ^ 2 := by
      rw [Real.rpow_two]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := G.neighborFinset n) (f := fun k ↦ ‖u k‖)
    have hcard : ((G.neighborFinset n).card : ℝ) = (K : ℝ) + 1 := by
      rw [G.card_neighborFinset_eq_degree n, hd n]; push_cast; rfl
    calc ‖∑ k ∈ G.neighborFinset n, u k‖ ^ (2 : ℝ) ≤ (∑ k ∈ G.neighborFinset n, ‖u k‖) ^ 2 := hnorm
      _ ≤ ((G.neighborFinset n).card : ℝ) * ∑ k ∈ G.neighborFinset n, ‖u k‖ ^ 2 := hcs
      _ = ((K : ℝ) + 1) * ∑ k ∈ G.neighborFinset n, ‖u k‖ ^ (2 : ℝ) := by
          simp_rw [hcard, Real.rpow_two]
  let t : Finset B := s.biUnion fun n ↦ G.neighborFinset n
  have hswap : ∑ n ∈ s, ∑ k ∈ G.neighborFinset n, ‖u k‖ ^ (2 : ℝ) ≤
      ∑ k ∈ t, ∑ n ∈ G.neighborFinset k, ‖u k‖ ^ (2 : ℝ) := by
    have h1 : ∑ n ∈ s, ∑ k ∈ G.neighborFinset n, ‖u k‖ ^ (2 : ℝ) =
        ∑ n ∈ s, ∑ k ∈ t, (if G.Adj n k then ‖u k‖ ^ (2 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter, t, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h ↦ ⟨⟨n, hn, h⟩, h⟩, fun h ↦ h.2⟩
    have h2' : ∑ k ∈ t, ∑ n ∈ s, (if G.Adj k n then ‖u k‖ ^ (2 : ℝ) else 0) ≤
        ∑ k ∈ t, ∑ n ∈ G.neighborFinset k, ‖u k‖ ^ (2 : ℝ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
      intro n hn; rw [Finset.mem_filter] at hn; exact (G.mem_neighborFinset k n).mpr hn.2
    rw [h1, Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n _ ↦ ?_) h2'
    simp [G.adj_comm]
  have hsum_t : ∑ k ∈ t, ∑ n ∈ G.neighborFinset k, ‖u k‖ ^ (2 : ℝ) ≤
      ((K : ℝ) + 1) * ‖u‖ ^ (2 : ℝ) := by
    have hdeg : ∑ k ∈ t, ∑ _n ∈ G.neighborFinset k, ‖u k‖ ^ (2 : ℝ) =
        ((K : ℝ) + 1) * ∑ k ∈ t, ‖u k‖ ^ (2 : ℝ) := by
      simp only [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hd k]; push_cast; rfl
    rw [hdeg]
    have hle := lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u t
    rw [h2] at hle; exact mul_le_mul_of_nonneg_left hle (by positivity)
  calc ∑ n ∈ s, ‖∑ k ∈ G.neighborFinset n, u k‖ ^ (2 : ℝ)
      ≤ ∑ n ∈ s, ((K : ℝ) + 1) * ∑ k ∈ G.neighborFinset n, ‖u k‖ ^ (2 : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ hpoint n
    _ = ((K : ℝ) + 1) * ∑ n ∈ s, ∑ k ∈ G.neighborFinset n, ‖u k‖ ^ (2 : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((K : ℝ) + 1) * ∑ k ∈ t, ∑ n ∈ G.neighborFinset k, ‖u k‖ ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_left hswap (by positivity)
    _ ≤ ((K : ℝ) + 1) * (((K : ℝ) + 1) * ‖u‖ ^ (2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_t (by positivity)
    _ = (((K : ℝ) + 1) * ‖u‖) ^ (2 : ℝ) := by rw [Real.rpow_two, Real.rpow_two]; ring

/-- The off-diagonal graph Laplacian $(\Delta u)(n) = \sum_{k \sim n} u(k)$ on $\ell^2(B)$,
bounded on any `(K + 1)`-regular locally finite graph. -/
noncomputable def graphLaplacian {B : Type*} (G : SimpleGraph B) [G.LocallyFinite] {K : ℕ}
    (hd : G.IsRegularOfDegree (K + 1)) : L2 B →L[ℂ] L2 B :=
  LinearMap.mkContinuous
    { toFun u :=
        ⟨fun n ↦ ∑ k ∈ G.neighborFinset n, u k, memℓp_gen' (graphLaplacian_sum_sq_le G hd u)⟩
      map_add' u v := by
        ext n
        change ∑ k ∈ G.neighborFinset n, (u k + v k) =
          (∑ k ∈ G.neighborFinset n, u k) + ∑ k ∈ G.neighborFinset n, v k
        exact Finset.sum_add_distrib
      map_smul' c u := by
        ext n
        change ∑ k ∈ G.neighborFinset n, c * u k = c * ∑ k ∈ G.neighborFinset n, u k
        exact (Finset.mul_sum _ _ _).symm }
    ((K : ℝ) + 1)
    fun u ↦ lp.norm_le_of_forall_sum_le (by norm_num) (by positivity)
      (graphLaplacian_sum_sq_le G hd u)

@[simp]
theorem graphLaplacian_apply {B : Type*} (G : SimpleGraph B) [G.LocallyFinite] {K : ℕ}
    (hd : G.IsRegularOfDegree (K + 1)) (u : L2 B) (n : B) :
    graphLaplacian G hd u n = ∑ k ∈ G.neighborFinset n, u k := by simp [graphLaplacian]

theorem norm_graphLaplacian_le {B : Type*} (G : SimpleGraph B) [G.LocallyFinite] {K : ℕ}
    (hd : G.IsRegularOfDegree (K + 1)) : ‖graphLaplacian G hd‖ ≤ (K : ℝ) + 1 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem norm_graphLaplacian_apply_le {B : Type*} (G : SimpleGraph B) [G.LocallyFinite] {K : ℕ}
    (hd : G.IsRegularOfDegree (K + 1)) (u : L2 B) :
    ‖graphLaplacian G hd u‖ ≤ ((K : ℝ) + 1) * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (norm_graphLaplacian_le G hd) (norm_nonneg u))

theorem isSelfAdjoint_graphLaplacian {B : Type*} (G : SimpleGraph B) [G.LocallyFinite] {K : ℕ}
    (hd : G.IsRegularOfDegree (K + 1)) : IsSelfAdjoint (graphLaplacian G hd) := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun m ↦ ?_
  refine ContinuousLinearMap.ext fun c ↦ lp.ext (funext fun n ↦ ?_)
  have hs : lp.single (E := fun _ : B ↦ ℂ) 2 m c = c • delta B m := by
    ext j; simp [lp.single_apply, delta_apply, Pi.single_apply]
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, hs, map_smul,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  have h1 : (ContinuousLinearMap.adjoint (graphLaplacian G hd) (delta B m)) n =
      starRingEnd ℂ (graphLaplacian G hd (delta B n) m) := by
    calc (ContinuousLinearMap.adjoint (graphLaplacian G hd) (delta B m)) n
        = ⟪delta B n, ContinuousLinearMap.adjoint (graphLaplacian G hd) (delta B m)⟫_ℂ :=
          (inner_delta_left B n _).symm
      _ = ⟪graphLaplacian G hd (delta B n), delta B m⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = starRingEnd ℂ (graphLaplacian G hd (delta B n) m) := inner_delta_right B m _
  rw [h1, graphLaplacian_apply, graphLaplacian_apply]
  have hL : (∑ k ∈ G.neighborFinset m, delta B n k) =
      if n ∈ G.neighborFinset m then (1 : ℂ) else 0 := by simp [delta_apply, Finset.sum_ite_eq']
  have hR : (∑ k ∈ G.neighborFinset n, delta B m k) =
      if m ∈ G.neighborFinset n then (1 : ℂ) else 0 := by simp [delta_apply, Finset.sum_ite_eq']
  have hiff : n ∈ G.neighborFinset m ↔ m ∈ G.neighborFinset n := by
    simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
  rw [hL, hR]; simp [hiff]

/-- The finite-volume Laplacian $\Delta_L = \chi_L \Delta \chi_L$ acting on $\ell^2(\Lambda_L)$. -/
noncomputable def finiteLaplacian {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (L : ℕ) :
    L2Ball G origin L →L[ℂ] L2Ball G origin L :=
  ballRestriction G origin L ∘L graphLaplacian G hd ∘L
    (ballInclusion G origin L).toContinuousLinearMap

theorem isSelfAdjoint_finiteLaplacian {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (L : ℕ) :
    IsSelfAdjoint (finiteLaplacian G hd origin L) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', finiteLaplacian, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ballRestriction, ContinuousLinearMap.adjoint_adjoint,
    (ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_graphLaplacian G hd)),
    ← ContinuousLinearMap.comp_assoc]

@[simp]
theorem finiteLaplacian_apply {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (L : ℕ) (v : L2Ball G origin L)
    (m : ↥(ballVertices G origin L)) :
    finiteLaplacian G hd origin L v m =
      ∑ k ∈ G.neighborFinset m.1, if h : k ∈ ballVertices G origin L then v ⟨k, h⟩ else 0 := by
  simp [finiteLaplacian]

/-- Boundary cutoff bound on
`ballRestriction G origin L (graphLaplacian G hd (u - ballProj G origin L u))`. -/
theorem norm_ballRestriction_graphLaplacian_sub_le {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (L : ℕ)
    (u : L2 B) :
    ‖ballRestriction G origin L (graphLaplacian G hd (u - ballProj G origin L u))‖ ≤
      ((K : ℝ) + 1) * ‖u - ballProj G origin L u‖ :=
  (norm_ballRestriction_apply_le G origin L _).trans (norm_graphLaplacian_apply_le G hd _)

/-- Strong convergence `ballProj G origin L u → u` as `L → ∞` in `L2 B`. -/
theorem tendsto_norm_sub_ballProj {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    (hconn : G.Connected) (origin : B) (u : L2 B) :
    Tendsto (fun L ↦ ‖u - ballProj G origin L u‖) atTop (𝓝 0) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have htend_sum := (lp.hasSum_norm hp u).comp (tendsto_ballVertices_atTop hconn origin)
  have hsq : Tendsto (fun L ↦ ‖u - ballProj G origin L u‖ ^ 2) atTop (𝓝 0) := by
    have hsub : Tendsto (fun L ↦ ‖u‖ ^ (2 : ℝ) - ∑ n ∈ ballVertices G origin L, ‖u n‖ ^ (2 : ℝ))
        atTop (𝓝 (‖u‖ ^ (2 : ℝ) - ‖u‖ ^ (2 : ℝ))) :=
      tendsto_const_nhds.sub (by simpa [Function.comp_def] using htend_sum)
    rw [sub_self] at hsub
    refine hsub.congr fun L ↦ ?_
    rw [ballProj_eq_sum_single G origin L u, ← Real.rpow_two]
    exact (lp.norm_compl_sum_single hp u (ballVertices G origin L)).symm
  have hsqrt : Tendsto (fun L ↦ Real.sqrt (‖u - ballProj G origin L u‖ ^ 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq
  exact hsqrt.congr fun L ↦ Real.sqrt_sq (norm_nonneg _)

/-- The boundary cutoff term `ballRestriction (graphLaplacian (u - ballProj u))` tends to zero
in norm as `L → ∞`. -/
theorem tendsto_ballRestriction_graphLaplacian_sub {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected)
    (origin : B) (u : L2 B) :
    Tendsto
      (fun L ↦ ‖ballRestriction G origin L (graphLaplacian G hd (u - ballProj G origin L u))‖)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun L ↦ norm_ballRestriction_graphLaplacian_sub_le G hd origin L u) ?_
  simpa using (tendsto_const_nhds (x := (K : ℝ) + 1)).mul
    (tendsto_norm_sub_ballProj G hconn origin u)

end HilbertAndLaplacian

end Papers.arxiv_2204_08660
