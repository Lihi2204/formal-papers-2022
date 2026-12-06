module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ademir Hujdurović, Đorđe Mitrović, "Some
   conditions implying stability of graphs", arXiv:2210.15249v1, https://arxiv.org/abs/2210.15249,
   DOI: https://doi.org/10.1002/jgt.23018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.PairStability.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

import Mathlib.Data.Set.Card

/-!
# A Stability Condition for Triangle-Free Graphs

This module formalizes Section 4 of Ademir Hujdurović and Đorđe Mitrović, *Some conditions
implying stability of graphs* (`arXiv:2210.15249v1`), under standard Lean axioms.

We formalize the paper's convention for strongly regular graphs of diameter `2` (establishing
positivity of `μ`, `μ ≤ k`, and the twin-free criterion `k > μ`), prove that every finite
connected, non-bipartite, twin-free, triangle-free graph of diameter `2` is stable (equivalently,
there are no non-trivially unstable finite triangle-free graphs of diameter `2`), deduce stability
of `(n, k, 0, μ)`-strongly regular graphs with `k > μ`, and instantiate all hypotheses on the
Petersen graph `SimpleGraph.kneserGraph (Fin 5) 2` as a `(10, 3, 0, 1)`-strongly regular witness.

## Main declarations

* `Papers.arxiv_2210_15249.IsStronglyRegularGraph`: connected diameter-`2` strongly regular
  graphs with parameters `(n, k, λ, μ)`.
* `Papers.arxiv_2210_15249.IsStronglyRegularGraph.mu_pos`,
  `Papers.arxiv_2210_15249.IsStronglyRegularGraph.mu_le_k`,
  `Papers.arxiv_2210_15249.IsStronglyRegularGraph.isTwinFree_iff`,
  `Papers.arxiv_2210_15249.isStronglyRegularGraph_of_isSRGWith`: basic parameter bounds,
  twin-free characterization `X.IsTwinFree ↔ μ < k`, and construction from `SimpleGraph.IsSRGWith`
  when `0 < μ` and `k + 1 < n`.
* `Papers.arxiv_2210_15249.isStable_of_cliqueFree_three_of_diam_eq_two`: every finite connected,
  non-bipartite, twin-free, triangle-free graph of diameter `2` is stable.
* `Papers.arxiv_2210_15249.not_isGraphNontriviallyUnstable_of_cliqueFree_three_of_diam_eq_two`:
  no finite triangle-free graph of diameter `2` is non-trivially unstable.
* `Papers.arxiv_2210_15249.isStable_of_isStronglyRegularGraph_zero`,
  `Papers.arxiv_2210_15249.isStable_of_isSRGWith_zero`: every `(n, k, 0, μ)`-strongly regular
  graph with `0 < μ < k` is stable.
* `Papers.arxiv_2210_15249.isStronglyRegularGraph_kneserGraph_fin_five_two`,
  `Papers.arxiv_2210_15249.isStable_kneserGraph_fin_five_two`: concrete verification that the
  Petersen graph `SimpleGraph.kneserGraph (Fin 5) 2` is a `(10, 3, 0, 1)`-strongly regular graph
  satisfying every hypothesis of the stability theorems and is therefore stable.

## Source correspondence

* Section 2, line 244 (strongly regular graph conventions): `IsStronglyRegularGraph`,
  `IsStronglyRegularGraph.mu_pos`, `IsStronglyRegularGraph.isTwinFree_iff`.
* Section 4:
  * Theorem 4.1: `isStable_of_cliqueFree_three_of_diam_eq_two`,
    `not_isGraphNontriviallyUnstable_of_cliqueFree_three_of_diam_eq_two`.
  * Corollary 4.2: `isStable_of_isStronglyRegularGraph_zero`,
    `isStable_of_isSRGWith_zero`.
  * Concrete `(10, 3, 0, 1)` witness: `isStronglyRegularGraph_kneserGraph_fin_five_two`,
    `isStable_kneserGraph_fin_five_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_15249

/-! ### 1. Connected Diameter-2 Strongly Regular Graphs -/

section StronglyRegular

variable {V : Type*} [Fintype V]

/-- An `(n, k, lam, mu)`-strongly regular graph is a connected `k`-regular graph of diameter `2` on
`n` vertices in which every adjacent pair has `lam` common neighbors and every distinct
non-adjacent pair has `mu` common neighbors. -/
@[expose] def IsStronglyRegularGraph (X : SimpleGraph V) [DecidableRel X.Adj]
    (n k lam mu : ℕ) : Prop :=
  X.Connected ∧ X.diam = 2 ∧ X.IsSRGWith n k lam mu

/-- Definitional unfolding of `IsStronglyRegularGraph`. -/
lemma isStronglyRegularGraph_def (X : SimpleGraph V) [DecidableRel X.Adj] (n k lam mu : ℕ) :
    IsStronglyRegularGraph X n k lam mu =
      (X.Connected ∧ X.diam = 2 ∧ X.IsSRGWith n k lam mu) := rfl

variable {X : SimpleGraph V} [DecidableRel X.Adj] {n k lam mu : ℕ}

/-- Characterization of `IsStronglyRegularGraph`. -/
@[simp, grind =]
theorem isStronglyRegularGraph_iff :
    IsStronglyRegularGraph X n k lam mu ↔
      X.Connected ∧ X.diam = 2 ∧ X.IsSRGWith n k lam mu := Iff.rfl

/-- Every `IsStronglyRegularGraph` is connected. -/
theorem IsStronglyRegularGraph.connected (h : IsStronglyRegularGraph X n k lam mu) :
    X.Connected := h.1

/-- Every `IsStronglyRegularGraph` has diameter `2`. -/
theorem IsStronglyRegularGraph.diam_eq_two (h : IsStronglyRegularGraph X n k lam mu) :
    X.diam = 2 := h.2.1

/-- Every `IsStronglyRegularGraph` satisfies `SimpleGraph.IsSRGWith`. -/
theorem IsStronglyRegularGraph.isSRGWith (h : IsStronglyRegularGraph X n k lam mu) :
    X.IsSRGWith n k lam mu := h.2.2

private lemma exists_dist_two_of_isStronglyRegularGraph
    (h : IsStronglyRegularGraph X n k lam mu) :
    ∃ u v : V, u ≠ v ∧ ¬ X.Adj u v ∧ (X.commonNeighbors u v).Nonempty := by
  have : Nonempty V := h.connected.nonempty
  obtain ⟨u, v, huv⟩ := X.exists_dist_eq_diam
  rw [h.diam_eq_two] at huv
  have hed : X.edist u v = 2 := by
    rw [← (h.connected u v).coe_dist_eq_edist, huv]
    rfl
  exact ⟨u, v, X.edist_eq_two_iff.mp hed⟩

/-- In any `(n, k, lam, mu)`-strongly regular graph (connected of diameter `2`), `0 < mu`. -/
theorem IsStronglyRegularGraph.mu_pos (h : IsStronglyRegularGraph X n k lam mu) :
    0 < mu := by
  obtain ⟨u, v, hne, hnadj, hcn⟩ := exists_dist_two_of_isStronglyRegularGraph h
  rw [← h.isSRGWith.of_not_adj hne hnadj]
  have : Nonempty (X.commonNeighbors u v) := hcn.to_subtype
  exact Fintype.card_pos

/-- In any `(n, k, lam, mu)`-strongly regular graph, `mu ≤ k`. -/
theorem IsStronglyRegularGraph.mu_le_k (h : IsStronglyRegularGraph X n k lam mu) :
    mu ≤ k := by
  classical
  obtain ⟨u, v, hne, hnadj, _⟩ := exists_dist_two_of_isStronglyRegularGraph h
  rw [← h.isSRGWith.of_not_adj hne hnadj, ← h.isSRGWith.regular u]
  exact X.card_commonNeighbors_le_degree_left u v

private lemma card_inter_neighborFinset_eq_card_commonNeighbors [DecidableEq V] (u v : V) :
    (X.neighborFinset u ∩ X.neighborFinset v).card = Fintype.card (X.commonNeighbors u v) := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr <| Equiv.subtypeEquivRight fun w ↦ by
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      SimpleGraph.mem_commonNeighbors]

/-- An `(n, k, lam, mu)`-strongly regular graph is twin-free if and only if `mu < k`. -/
theorem IsStronglyRegularGraph.isTwinFree_iff (h : IsStronglyRegularGraph X n k lam mu) :
    X.IsTwinFree ↔ mu < k := by
  classical
  constructor
  · intro htf
    refine lt_of_le_of_ne h.mu_le_k fun hmu_eq ↦ ?_
    obtain ⟨u, v, hne, hnadj, _⟩ := exists_dist_two_of_isStronglyRegularGraph h
    have hcard_inter : (X.neighborFinset u ∩ X.neighborFinset v).card = k := by
      rw [card_inter_neighborFinset_eq_card_commonNeighbors, h.isSRGWith.of_not_adj hne hnadj,
        hmu_eq]
    have hu : X.neighborFinset u ∩ X.neighborFinset v = X.neighborFinset u :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [hcard_inter, X.card_neighborFinset_eq_degree, h.isSRGWith.regular u])
    have hv : X.neighborFinset u ∩ X.neighborFinset v = X.neighborFinset v :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [hcard_inter, X.card_neighborFinset_eq_degree, h.isSRGWith.regular v])
    have hset : X.neighborSet u = X.neighborSet v := by
      ext w
      simpa [SimpleGraph.mem_neighborFinset] using Finset.ext_iff.mp (hu.symm.trans hv) w
    exact hne (htf hset)
  · intro hk u v hset
    by_contra hne
    have hnadj : ¬ X.Adj u v := SimpleGraph.not_adj_of_neighborSet_eq hset
    have hfinset : X.neighborFinset u = X.neighborFinset v := by
      ext w
      simpa [SimpleGraph.mem_neighborFinset] using Set.ext_iff.mp hset w
    have hmu_eq : mu = k := by
      rw [← h.isSRGWith.of_not_adj hne hnadj,
        ← card_inter_neighborFinset_eq_card_commonNeighbors, ← hfinset, Finset.inter_self,
        X.card_neighborFinset_eq_degree, h.isSRGWith.regular u]
    omega

/-- Any `SimpleGraph.IsSRGWith X n k lam mu` satisfying `0 < mu` and `k + 1 < n` is connected of
diameter `2` and therefore satisfies `IsStronglyRegularGraph X n k lam mu`. -/
theorem isStronglyRegularGraph_of_isSRGWith (h : X.IsSRGWith n k lam mu)
    (hmu : 0 < mu) (hk : k + 1 < n) : IsStronglyRegularGraph X n k lam mu := by
  classical
  have h1 : 1 < Fintype.card V := by rw [h.card]; omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h1
  have ht : X ≠ ⊤ := by
    intro htop
    obtain ⟨v⟩ := ‹Nontrivial V›.to_nonempty
    have hreg := h.regular v
    have hdeg_eq : X.degree v = (⊤ : SimpleGraph V).degree v := by
      rw [← X.card_neighborFinset_eq_degree, ← (⊤ : SimpleGraph V).card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp [htop, ne_comm]
    have hdeg_top : (⊤ : SimpleGraph V).degree v = n - 1 :=
      (SimpleGraph.IsRegularOfDegree.top v).trans (by rw [h.card])
    omega
  have hediam : X.ediam = 2 := h.ediam_eq_two ht (Nat.pos_iff_ne_zero.mp hmu)
  refine ⟨X.connected_of_ediam_ne_top (by rw [hediam]; exact ENat.natCast_ne_top 2), ?_, h⟩
  rw [SimpleGraph.diam, hediam]
  rfl

/-- An `(n, k, 0, mu)`-strongly regular graph is triangle-free (`X.CliqueFree 3`). -/
theorem IsStronglyRegularGraph.cliqueFree_three_of_zero
    (h : IsStronglyRegularGraph X n k 0 mu) : X.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := X.is3Clique_iff.mp hs
  have hmem : c ∈ X.commonNeighbors a b := X.mem_commonNeighbors.mpr ⟨hac, hbc⟩
  have : Nonempty (X.commonNeighbors a b) := ⟨⟨c, hmem⟩⟩
  have hpos : 0 < Fintype.card (X.commonNeighbors a b) := Fintype.card_pos
  rw [h.isSRGWith.of_adj a b hab] at hpos
  omega

end StronglyRegular

/-! ### 2. Stability Criterion for Triangle-Free Graphs of Diameter 2 -/

section TriangleFreeStability

private lemma not_adj_of_cliqueFree_three {V : Type*} {X : SimpleGraph V}
    (htri : X.CliqueFree 3) {a b c : V} (hab : X.Adj a b) (hac : X.Adj a c) :
    ¬ X.Adj b c := by
  classical
  intro hbc
  exact htri {a, b, c} (X.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private lemma dist_trichotomy_of_diam_eq_two {V : Type*} {X : SimpleGraph V}
    (hconn : X.Connected) (hdiam : X.diam = 2) (x u : V) :
    u = x ∨ X.Adj x u ∨ X.dist x u = 2 := by
  have hediam : X.ediam ≠ ⊤ := X.ediam_ne_top_of_diam_ne_zero (by omega)
  have hle : X.dist x u ≤ 2 := by simpa [hdiam] using X.dist_le_diam hediam (u := x) (v := u)
  rcases (show X.dist x u = 0 ∨ X.dist x u = 1 ∨ X.dist x u = 2 by omega) with h0 | h1 | h2
  · exact Or.inl ((hconn.dist_eq_zero_iff.mp h0).symm)
  · exact Or.inr (Or.inl (X.dist_eq_one_iff_adj.mp h1))
  · exact Or.inr (Or.inr h2)

private lemma exists_common_neighbor_of_dist_eq_two {V : Type*} {X : SimpleGraph V}
    (hconn : X.Connected) {x z : V} (hxz : X.dist x z = 2) :
    ∃ y : V, X.Adj x y ∧ X.Adj y z := by
  have hed : X.edist x z = 2 := by
    rw [← (hconn x z).coe_dist_eq_edist, hxz]
    rfl
  obtain ⟨y, hy⟩ := (X.edist_eq_two_iff.mp hed).2.2
  obtain ⟨hxy, hzy⟩ := X.mem_commonNeighbors.mp hy
  exact ⟨y, hxy, hzy.symm⟩

private def distTwoAdjSet {V : Type*} (X : SimpleGraph V) (x : V) : Set V :=
  {z : V | X.dist x z = 2 ∧ ∃ w : V, X.Adj z w ∧ X.dist x w = 2}

private lemma nonempty_distTwoAdjSet {V : Type*} {X : SimpleGraph V}
    (hconn : X.Connected) (hnb : ¬ X.IsBipartite) (htri : X.CliqueFree 3)
    (hdiam : X.diam = 2) (x : V) : (distTwoAdjSet X x).Nonempty := by
  classical
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  let A : Set V := {u : V | X.Adj x u}
  let B : Set V := {u : V | ¬ X.Adj x u}
  have hbip : X.IsBipartiteWith A B :=
    { disjoint := Set.disjoint_left.mpr fun _ ha hb ↦ hb ha
      mem_of_adj := fun u v huv ↦ by
        by_cases hu : X.Adj x u <;> by_cases hv : X.Adj x v
        · exact absurd huv (not_adj_of_cliqueFree_three htri hu hv)
        · exact Or.inl ⟨hu, hv⟩
        · exact Or.inr ⟨hu, hv⟩
        · exfalso
          rcases dist_trichotomy_of_diam_eq_two hconn hdiam x u with rfl | hxu | hu2
          · exact hv huv
          · exact hu hxu
          · rcases dist_trichotomy_of_diam_eq_two hconn hdiam x v with rfl | hxv | hv2
            · exact hu huv.symm
            · exact hv hxv
            · have hmem : u ∈ distTwoAdjSet X x := ⟨hu2, v, huv, hv2⟩
              rw [hemp] at hmem
              exact hmem }
  exact hnb hbip.isBipartite

private def doubleCoverProj {V : Type*} (X : SimpleGraph V) : X.bipartiteDoubleCover →g X where
  toFun := Sum.elim id id
  map_rel' := by
    rintro (u | u) (v | v) h
    · simp at h
    · exact h
    · exact h
    · simp at h

private lemma dc_adj_inl_inr {V : Type*} {X : SimpleGraph V} {u v : V} (h : X.Adj u v) :
    X.bipartiteDoubleCover.Adj (.inl u) (.inr v) := h

private lemma dc_adj_inr_inl {V : Type*} {X : SimpleGraph V} {u v : V} (h : X.Adj u v) :
    X.bipartiteDoubleCover.Adj (.inr u) (.inl v) := h

private lemma walk_bipartiteDoubleCover_parity {V : Type*} {X : SimpleGraph V} {a b : V ⊕ V}
    (p : X.bipartiteDoubleCover.Walk a b) :
    a.isLeft = b.isLeft ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    have hstep : u.isLeft ≠ v.isLeft := by rcases u with x | x <;> rcases v with y | y <;> simp_all
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
    cases hu : u.isLeft <;> cases hv : v.isLeft <;> cases hw : w.isLeft <;> simp_all

private lemma five_le_walk_length_inl_inr_self {V : Type*} {X : SimpleGraph V}
    (htri : X.CliqueFree 3) (x : V) (p : X.bipartiteDoubleCover.Walk (.inl x) (.inr x)) :
    5 ≤ p.length := by
  have hodd : Odd p.length := by
    rw [← Nat.not_even_iff_odd, ← walk_bipartiteDoubleCover_parity p]
    simp
  obtain ⟨q, hqlen⟩ : ∃ q : X.Walk x x, q.length = p.length :=
    ⟨p.map (doubleCoverProj X), SimpleGraph.Walk.length_map _ _⟩
  have hne1 : p.length ≠ 1 := fun h1 ↦
    X.loopless.irrefl x (q.adj_of_length_eq_one (hqlen.trans h1))
  have hne3 : p.length ≠ 3 := fun h3 ↦ by
    have hq3 : q.length = 3 := hqlen.trans h3
    rcases q with _ | ⟨hab, _ | ⟨hbc, _ | ⟨hca, _ | _⟩⟩⟩
    · simp at hq3
    · simp at hq3
    · simp at hq3
    · exact not_adj_of_cliqueFree_three htri hab hca.symm hbc
    · simp [SimpleGraph.Walk.length_cons] at hq3
  obtain ⟨m, hm⟩ := hodd
  omega

private lemma dist_bipartiteDoubleCover_inl_inr_self {V : Type*} {X : SimpleGraph V}
    (hconn : X.Connected) (hnb : ¬ X.IsBipartite) (htri : X.CliqueFree 3)
    (hdiam : X.diam = 2) (x : V) :
    X.bipartiteDoubleCover.dist (.inl x) (.inr x) = 5 := by
  obtain ⟨z, hz2, w, hzw, hw2⟩ := nonempty_distTwoAdjSet hconn hnb htri hdiam x
  obtain ⟨y, hxy, hyz⟩ := exists_common_neighbor_of_dist_eq_two hconn hz2
  obtain ⟨v, hxv, hvw⟩ := exists_common_neighbor_of_dist_eq_two hconn hw2
  let p₅ : X.bipartiteDoubleCover.Walk (.inl x) (.inr x) :=
    .cons (dc_adj_inl_inr hxy) (.cons (dc_adj_inr_inl hyz)
      (.cons (dc_adj_inl_inr hzw) (.cons (dc_adj_inr_inl hvw.symm)
        (.cons (dc_adj_inl_inr hxv.symm) .nil))))
  have hle : X.bipartiteDoubleCover.dist (.inl x) (.inr x) ≤ 5 :=
    X.bipartiteDoubleCover.dist_le p₅
  obtain ⟨q, hq⟩ := p₅.reachable.exists_walk_length_eq_dist
  exact le_antisymm hle (hq ▸ five_le_walk_length_inl_inr_self htri x q)

private lemma dist_two_and_notMem_of_dist_five {V : Type*} {X : SimpleGraph V}
    (hconn : X.Connected) (hdiam : X.diam = 2) {x w : V}
    (h5 : X.bipartiteDoubleCover.dist (.inl x) (.inr w) = 5) (hne : w ≠ x) :
    X.dist x w = 2 ∧ w ∉ distTwoAdjSet X x := by
  have hxw2 : X.dist x w = 2 := by
    rcases dist_trichotomy_of_diam_eq_two hconn hdiam x w with rfl | hxw | h2
    · exact absurd rfl hne
    · have h1 : X.bipartiteDoubleCover.dist (.inl x) (.inr w) ≤ 1 :=
        X.bipartiteDoubleCover.dist_le (.cons (dc_adj_inl_inr hxw) .nil)
      omega
    · exact h2
  refine ⟨hxw2, fun ⟨_, z, hwz, hxz2⟩ ↦ ?_⟩
  obtain ⟨y, hxy, hyz⟩ := exists_common_neighbor_of_dist_eq_two hconn hxz2
  let p₃ : X.bipartiteDoubleCover.Walk (.inl x) (.inr w) :=
    .cons (dc_adj_inl_inr hxy) (.cons (dc_adj_inr_inl hyz) (.cons (dc_adj_inl_inr hwz.symm) .nil))
  have hle3 : X.bipartiteDoubleCover.dist (.inl x) (.inr w) ≤ 3 :=
    X.bipartiteDoubleCover.dist_le p₃
  omega

private lemma ncard_neighborSet_lt_of_notMem_distTwoAdjSet {V : Type*} [Finite V]
    {X : SimpleGraph V} (hconn : X.Connected) (htf : X.IsTwinFree) (hdiam : X.diam = 2)
    {x w : V} (hxw2 : X.dist x w = 2) (hnmem : w ∉ distTwoAdjSet X x) :
    (X.neighborSet w).ncard < (X.neighborSet x).ncard := by
  have hne : w ≠ x := fun hwx ↦ by
    rw [hwx, SimpleGraph.dist_self] at hxw2
    omega
  have hsub : X.neighborSet w ⊆ X.neighborSet x := fun u hwu ↦ by
    rcases dist_trichotomy_of_diam_eq_two hconn hdiam x u with hux | hxu | hxu2
    · have h1 : X.dist x w = 1 := X.dist_eq_one_iff_adj.mpr (hux ▸ hwu).symm
      omega
    · exact hxu
    · exact (hnmem ⟨hxw2, u, hwu, hxu2⟩).elim
  have hne_set : X.neighborSet w ≠ X.neighborSet x := fun heq ↦ hne (htf heq)
  exact Set.ncard_lt_ncard (hsub.ssubset_of_ne hne_set) (Set.toFinite _)

/-- Every finite connected, non-bipartite, twin-free, triangle-free graph of diameter `2` is
stable. -/
theorem isStable_of_cliqueFree_three_of_diam_eq_two {V : Type*} [Finite V] {X : SimpleGraph V}
    (hconn : X.Connected) (hnb : ¬ X.IsBipartite) (htf : X.IsTwinFree)
    (htri : X.CliqueFree 3) (hdiam : X.diam = 2) : X.IsStable := by
  by_contra hns
  obtain ⟨g₁, g₂, hne, hpair⟩ := (X.not_isStable_iff_exists_pairAut hconn hnb).mp hns
  refine hne (Equiv.ext fun x ↦ ?_)
  by_contra hgx
  let φ := X.doubleCoverPairAut hpair
  have hdist : X.bipartiteDoubleCover.dist (.inl (g₁ x)) (.inr (g₂ x)) = 5 := by
    calc X.bipartiteDoubleCover.dist (.inl (g₁ x)) (.inr (g₂ x))
      _ = X.bipartiteDoubleCover.dist (φ (.inl x)) (φ (.inr x)) := rfl
      _ = X.bipartiteDoubleCover.dist (.inl x) (.inr x) := φ.dist_eq (.inl x) (.inr x)
      _ = 5 := dist_bipartiteDoubleCover_inl_inr_self hconn hnb htri hdiam x
  obtain ⟨hd2, hnmem⟩ := dist_two_and_notMem_of_dist_five hconn hdiam hdist (Ne.symm hgx)
  have hlt := ncard_neighborSet_lt_of_notMem_distTwoAdjSet hconn htf hdiam hd2 hnmem
  have hcard1 : (X.neighborSet (g₁ x)).ncard = (X.neighborSet x).ncard := by
    rw [hpair.neighborSet_apply_left x, Set.ncard_image_of_injective _ g₂.injective]
  have hcard2 : (X.neighborSet (g₂ x)).ncard = (X.neighborSet x).ncard := by
    rw [hpair.neighborSet_apply_right x, Set.ncard_image_of_injective _ g₁.injective]
  omega

/-- No finite triangle-free graph of diameter `2` is non-trivially unstable. -/
theorem not_isGraphNontriviallyUnstable_of_cliqueFree_three_of_diam_eq_two
    {V : Type*} [Finite V] {X : SimpleGraph V}
    (htri : X.CliqueFree 3) (hdiam : X.diam = 2) :
    ¬ X.IsGraphNontriviallyUnstable :=
  fun ⟨hns, hconn, htf, hnb⟩ ↦
    hns (isStable_of_cliqueFree_three_of_diam_eq_two hconn hnb htf htri hdiam)

end TriangleFreeStability

/-! ### 3. Stability of Triangle-Free Strongly Regular Graphs -/

section TriangleFreeSRG

private lemma not_isBipartite_of_isStronglyRegularGraph_zero {V : Type*} [Fintype V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {n k mu : ℕ}
    (hSRG : IsStronglyRegularGraph X n k 0 mu) (hk : mu < k) :
    ¬ X.IsBipartite := by
  classical
  have hmu_pos : 0 < mu := hSRG.mu_pos
  have htri : X.CliqueFree 3 := hSRG.cliqueFree_three_of_zero
  obtain ⟨x⟩ := hSRG.connected.nonempty
  have hx_deg : (X.neighborFinset x).card = k := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hSRG.isSRGWith.regular x]
  obtain ⟨y, hy_mem⟩ : (X.neighborFinset x).Nonempty :=
    Finset.card_pos.mp (by rw [hx_deg]; omega)
  have hxy : X.Adj x y := (X.mem_neighborFinset x y).mp hy_mem
  have hu_nonempty : (X.neighborFinset x \ {y}).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hy_mem), hx_deg,
      Finset.card_singleton]
    omega
  obtain ⟨u, hu_sdiff⟩ := hu_nonempty
  obtain ⟨hu_nx, huy_ne⟩ := Finset.mem_sdiff.mp hu_sdiff
  rw [Finset.mem_singleton] at huy_ne
  have hxu : X.Adj x u := (X.mem_neighborFinset x u).mp hu_nx
  have hn_uy : ¬ X.Adj u y := not_adj_of_cliqueFree_three htri hxu hxy
  have hcard_inter : (X.neighborFinset u ∩ X.neighborFinset y).card = mu := by
    rw [card_inter_neighborFinset_eq_card_commonNeighbors, hSRG.isSRGWith.of_not_adj huy_ne hn_uy]
  have hy_deg : (X.neighborFinset y).card = k := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hSRG.isSRGWith.regular y]
  have hv_nonempty :
      (X.neighborFinset y \ (X.neighborFinset u ∩ X.neighborFinset y)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hy_deg, hcard_inter]
    omega
  obtain ⟨v, hv_sdiff⟩ := hv_nonempty
  obtain ⟨hv_ny, hv_ninter⟩ := Finset.mem_sdiff.mp hv_sdiff
  have hyv : X.Adj y v := (X.mem_neighborFinset y v).mp hv_ny
  have hn_uv : ¬ X.Adj u v := fun huv ↦
    hv_ninter (Finset.mem_inter.mpr ⟨(X.mem_neighborFinset u v).mpr huv, hv_ny⟩)
  have huv_ne : u ≠ v := fun huv ↦ hn_uy (huv ▸ hyv).symm
  have hw_pos : 0 < Fintype.card (X.commonNeighbors u v) := by
    rw [hSRG.isSRGWith.of_not_adj huv_ne hn_uv]
    exact hmu_pos
  obtain ⟨⟨w, hw⟩⟩ := Fintype.card_pos_iff.mp hw_pos
  obtain ⟨huw, hvw⟩ := X.mem_commonNeighbors.mp hw
  let c₅ : X.Walk x x :=
    .cons hxy (.cons hyv (.cons hvw (.cons huw.symm (.cons hxu.symm .nil))))
  intro ⟨col⟩
  have hodd : Odd c₅.length := ⟨2, rfl⟩
  simpa using ((X.recolorOfEquiv finTwoEquiv col).odd_length_iff_not_congr c₅).mp hodd

/-- Every `(n, k, 0, mu)`-strongly regular graph with `mu < k` is stable. -/
theorem isStable_of_isStronglyRegularGraph_zero {V : Type*} [Fintype V] {X : SimpleGraph V}
    [DecidableRel X.Adj] {n k mu : ℕ} (hSRG : IsStronglyRegularGraph X n k 0 mu)
    (hk : mu < k) : X.IsStable :=
  isStable_of_cliqueFree_three_of_diam_eq_two hSRG.connected
    (not_isBipartite_of_isStronglyRegularGraph_zero hSRG hk)
    (hSRG.isTwinFree_iff.mpr hk) hSRG.cliqueFree_three_of_zero hSRG.diam_eq_two

/-- Every `SimpleGraph.IsSRGWith X n k 0 mu` satisfying `0 < mu` and `mu < k` is stable. -/
theorem isStable_of_isSRGWith_zero {V : Type*} [Fintype V] {X : SimpleGraph V}
    [DecidableRel X.Adj] {n k mu : ℕ} (h : X.IsSRGWith n k 0 mu)
    (hmu : 0 < mu) (hk : mu < k) : X.IsStable := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    have hsub0 : X.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := fun x hx ↦
      Finset.mem_erase.mpr ⟨(X.ne_of_adj ((X.mem_neighborFinset v₀ x).mp hx)).symm,
        Finset.mem_univ x⟩
    have hle_n : k ≤ n - 1 := by
      have hcard_le := Finset.card_le_card hsub0
      rw [X.card_neighborFinset_eq_degree, h.regular v₀,
        Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, h.card] at hcard_le
      exact hcard_le
    have hn_pos : 0 < n := by
      rw [← h.card]
      exact Fintype.card_pos_iff.mpr ⟨v₀⟩
    have hk_lt_n : k < n := by omega
    rcases Nat.lt_or_eq_of_le hk_lt_n with hk_lt | hk_eq
    · exact isStable_of_isStronglyRegularGraph_zero
        (isStronglyRegularGraph_of_isSRGWith h hmu hk_lt) hk
    · exfalso
      have hcard_n0 : 1 < (X.neighborFinset v₀).card := by
        rw [X.card_neighborFinset_eq_degree, h.regular v₀]
        omega
      obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hcard_n0
      have hvu : X.Adj v₀ u := (X.mem_neighborFinset v₀ u).mp hu
      have hvw : X.Adj v₀ w := (X.mem_neighborFinset v₀ w).mp hw
      have hnu : X.neighborFinset u = Finset.univ.erase u := by
        refine Finset.eq_of_subset_of_card_le
          (fun x hx ↦ Finset.mem_erase.mpr ⟨(X.ne_of_adj ((X.mem_neighborFinset u x).mp hx)).symm,
            Finset.mem_univ x⟩) ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, h.card,
          X.card_neighborFinset_eq_degree, h.regular u]
        omega
      have huw_adj : X.Adj u w := (X.mem_neighborFinset u w).mp
        (hnu ▸ Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩)
      have hpos : 0 < Fintype.card (X.commonNeighbors v₀ u) :=
        Fintype.card_pos_iff.mpr ⟨⟨w, X.mem_commonNeighbors.mpr ⟨hvw, huw_adj⟩⟩⟩
      rw [h.of_adj v₀ u hvu] at hpos
      omega
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [SimpleGraph.isStable_iff_isPairStable_completeGraph_fin_two, SimpleGraph.isPairStable_iff]
    intro σ
    exact ⟨1, 1, RelIso.ext fun x ↦ IsEmpty.elim this x.1⟩

end TriangleFreeSRG

/-! ### 4. Concrete Intended-Domain Witness: The Petersen Graph `KG(5, 2)` -/

section PetersenWitness

private lemma card_commonNeighbors_kneserGraph_two_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 5) {s t : {s : Finset V // s.card = 2}}
    (hadj : (SimpleGraph.kneserGraph V 2).Adj s t) :
    Fintype.card ((SimpleGraph.kneserGraph V 2).commonNeighbors s t) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_⟩
  obtain ⟨hsu, htu⟩ := (SimpleGraph.kneserGraph V 2).mem_commonNeighbors.mp hu
  have hdisj_st : Disjoint s.1 t.1 := hadj.2
  have hsub : u.1 ⊆ (s.1 ∪ t.1)ᶜ := fun x hx ↦
    Finset.mem_compl.mpr fun hx_union ↦
      (Finset.mem_union.mp hx_union).elim
        (fun hxs ↦ Finset.disjoint_left.mp hsu.2 hxs hx)
        (fun hxt ↦ Finset.disjoint_left.mp htu.2 hxt hx)
  have hcard_union : (s.1 ∪ t.1).card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj_st, s.2, t.2]
  have hcard_compl : ((s.1 ∪ t.1)ᶜ).card = 1 := by
    rw [Finset.card_compl, hcard, hcard_union]
  have hle : u.1.card ≤ ((s.1 ∪ t.1)ᶜ).card := Finset.card_le_card hsub
  rw [u.2, hcard_compl] at hle
  omega

private lemma card_commonNeighbors_kneserGraph_two_of_not_adj {V : Type*} [Fintype V]
    [DecidableEq V] (hcard : Fintype.card V = 5) {s t : {s : Finset V // s.card = 2}}
    (hne : s ≠ t) (hnadj : ¬ (SimpleGraph.kneserGraph V 2).Adj s t) :
    Fintype.card ((SimpleGraph.kneserGraph V 2).commonNeighbors s t) = 1 := by
  have hndisj : ¬ Disjoint s.1 t.1 := fun hd ↦ hnadj ⟨hne, hd⟩
  obtain ⟨x, hxs, hxt⟩ := Finset.not_disjoint_iff.mp hndisj
  have hinter_pos : 0 < (s.1 ∩ t.1).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxs, hxt⟩⟩
  have hinter_lt : (s.1 ∩ t.1).card < 2 := by
    by_contra hge
    have h2 : (s.1 ∩ t.1).card = 2 := le_antisymm
      ((Finset.card_le_card Finset.inter_subset_left).trans_eq s.2) (by omega)
    have hs : s.1 ∩ t.1 = s.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h2, s.2])
    have ht : s.1 ∩ t.1 = t.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h2, t.2])
    exact hne (Subtype.ext (hs.symm.trans ht))
  have hinter_eq : (s.1 ∩ t.1).card = 1 := by omega
  have hunion_eq : (s.1 ∪ t.1).card = 3 := by
    have := Finset.card_union_add_card_inter s.1 t.1
    rw [s.2, t.2, hinter_eq] at this
    omega
  let c : Finset V := (s.1 ∪ t.1)ᶜ
  have hc_card : c.card = 2 := by
    dsimp only [c]
    rw [Finset.card_compl, hcard, hunion_eq]
  let u₀ : {s : Finset V // s.card = 2} := ⟨c, hc_card⟩
  have hu₀_mem : u₀ ∈ (SimpleGraph.kneserGraph V 2).commonNeighbors s t := by
    rw [SimpleGraph.mem_commonNeighbors,
      SimpleGraph.kneserGraph_adj_iff_disjoint (by omega),
      SimpleGraph.kneserGraph_adj_iff_disjoint (by omega)]
    refine ⟨Finset.disjoint_left.mpr fun a has hac ↦ ?_,
      Finset.disjoint_left.mpr fun a hat hac ↦ ?_⟩
    · exact (Finset.mem_compl.mp hac) (Finset.mem_union_left _ has)
    · exact (Finset.mem_compl.mp hac) (Finset.mem_union_right _ hat)
  have : Unique ((SimpleGraph.kneserGraph V 2).commonNeighbors s t) :=
    { default := ⟨u₀, hu₀_mem⟩
      uniq := fun ⟨u, hu⟩ ↦ by
        obtain ⟨hsu, htu⟩ := (SimpleGraph.kneserGraph V 2).mem_commonNeighbors.mp hu
        have hsub : u.1 ⊆ c := fun a hau ↦
          Finset.mem_compl.mpr fun ha_un ↦
            (Finset.mem_union.mp ha_un).elim
              (fun has ↦ Finset.disjoint_left.mp hsu.2 has hau)
              (fun hat ↦ Finset.disjoint_left.mp htu.2 hat hau)
        have heq : u.1 = c := Finset.eq_of_subset_of_card_le hsub (by rw [hc_card, u.2])
        exact Subtype.ext (Subtype.ext heq) }
  exact Fintype.card_unique

/-- The Petersen graph `SimpleGraph.kneserGraph (Fin 5) 2` satisfies
`IsSRGWith 10 3 0 1`. -/
theorem isSRGWith_kneserGraph_fin_five_two :
    (SimpleGraph.kneserGraph (Fin 5) 2).IsSRGWith 10 3 0 1 where
  card := by rw [SimpleGraph.card_finset_card_eq, Fintype.card_fin]; decide
  regular s := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (SimpleGraph.kneserGraph (Fin 5) 2).neighborFinset s ≃
        s.1ᶜ.powersetCard 2 :=
      { toFun := fun t ↦ ⟨t.1.1, Finset.mem_powersetCard.mpr ⟨fun x hx ↦
          Finset.mem_compl.mpr fun hxs ↦
            Finset.disjoint_left.mp
              ((SimpleGraph.mem_neighborFinset _ _ _).mp t.2).2 hxs hx, t.1.2⟩⟩
        invFun := fun t ↦ ⟨⟨t.1, (Finset.mem_powersetCard.mp t.2).2⟩, by
          rw [SimpleGraph.mem_neighborFinset,
            SimpleGraph.kneserGraph_adj_iff_disjoint (by omega)]
          exact Finset.disjoint_left.mpr fun x hxs hxt ↦
            (Finset.mem_compl.mp ((Finset.mem_powersetCard.mp t.2).1 hxt)) hxs⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hc : (s.1ᶜ).card = 3 := by rw [Finset.card_compl, Fintype.card_fin, s.2]
    have hcard := Fintype.card_congr hbij
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard, hc] at hcard
    exact hcard
  of_adj _ _ hadj := card_commonNeighbors_kneserGraph_two_of_adj (Fintype.card_fin 5) hadj
  of_not_adj _ _ hne hnadj :=
    card_commonNeighbors_kneserGraph_two_of_not_adj (Fintype.card_fin 5) hne hnadj

/-- The Petersen graph `SimpleGraph.kneserGraph (Fin 5) 2` is a `(10, 3, 0, 1)`-strongly regular
graph (connected of diameter `2`). -/
theorem isStronglyRegularGraph_kneserGraph_fin_five_two :
    IsStronglyRegularGraph (SimpleGraph.kneserGraph (Fin 5) 2) 10 3 0 1 :=
  isStronglyRegularGraph_of_isSRGWith isSRGWith_kneserGraph_fin_five_two (by omega) (by omega)

/-- The Petersen graph `SimpleGraph.kneserGraph (Fin 5) 2` jointly satisfies all five hypotheses
of `isStable_of_cliqueFree_three_of_diam_eq_two`: it is connected, non-bipartite, twin-free,
triangle-free, and of diameter `2`. -/
theorem kneserGraph_fin_five_two_hypotheses :
    (SimpleGraph.kneserGraph (Fin 5) 2).Connected ∧
      ¬ (SimpleGraph.kneserGraph (Fin 5) 2).IsBipartite ∧
      (SimpleGraph.kneserGraph (Fin 5) 2).IsTwinFree ∧
      (SimpleGraph.kneserGraph (Fin 5) 2).CliqueFree 3 ∧
      (SimpleGraph.kneserGraph (Fin 5) 2).diam = 2 :=
  let h := isStronglyRegularGraph_kneserGraph_fin_five_two
  ⟨h.connected, not_isBipartite_of_isStronglyRegularGraph_zero h (by omega),
    h.isTwinFree_iff.mpr (by omega), h.cliqueFree_three_of_zero, h.diam_eq_two⟩

/-- The Petersen graph `SimpleGraph.kneserGraph (Fin 5) 2` is stable. -/
theorem isStable_kneserGraph_fin_five_two :
    (SimpleGraph.kneserGraph (Fin 5) 2).IsStable :=
  isStable_of_isStronglyRegularGraph_zero isStronglyRegularGraph_kneserGraph_fin_five_two (by omega)

end PetersenWitness

end Papers.arxiv_2210_15249
