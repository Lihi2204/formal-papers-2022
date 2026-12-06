module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Carvalho, "QUBO formulations for
   NP-Hard spanning tree problems", arXiv:2209.05024 (v1), https://arxiv.org/abs/2209.05024.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2209_05024.TreePenalties

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph-Theoretic Correspondence for Permutation Tree Encodings

Formalizes the correspondence between valid permutation-plus-parent-position encodings
(`RootedTreeOrdering V k`) and `k`-vertex tree subgraphs (including spanning trees when
`k = Fintype.card V`), together with the degree formula, last-vertex leaf property, and
nonnegative-weight leaf-pruning reduction (`arXiv:2209.05024v1`, Sections 4–5).

## Main declarations

- `dirEdgeIndicator`, `nonEdgePenalty`, `dirEdgeIndicator_witness`,
  `orderingTree_adj_iff_dirEdgeIndicator`, `nonEdgePenalty_nonneg`,
  `nonEdgePenalty_witness_eq_zero_iff`, `one_le_nonEdgePenalty_of_not_le`.
- `orderingTree`, `orderingVertexSet`, `IsKTreeSubgraph`, `edgeWeightSum`,
  `edgeWeightSum_orderingTree`.
- `isTree_induce_orderingTree`, `isKTreeSubgraph_orderingTree`, `isTree_orderingTree_of_card`.
- `degree_orderingTree_pos`, `isLeaf_orderingTree_last`.
- `exists_validTreeWitness_of_isKTreeSubgraph`, `exists_kTreeSubgraph_le_of_connected`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2209.05024v1`):

- Section 4 (`paper.tex:184`): directed edge expression `\sum_{i=1}^{|V|-1} x_{u, i} y_{v, i}`.
- Section 5.1 (`paper.tex:194-210`): `k`-MST reduction to `k`-vertex trees and non-edge penalty.
- Section 5.2 (`paper.tex:278-282`) and Section 5.3 (`paper.tex:325, 348-352`): degree identity
  at position `i` and leaf status of position `|V|`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_05024

open scoped BigOperators

section GraphCorrespondence

/-- Directed tree-edge indicator `\sum_{j=1}^{k-1} x_{u, j} y_{v, j}` (`paper.tex:184`). -/
@[expose]
def dirEdgeIndicator {V : Type*} {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) (u v : V) : ℝ :=
  ∑ j : Fin (k - 1), x u ⟨j.1, by omega⟩ * y v j

/-- Penalty sum `\sum_{(u, v) \notin E} \sum_{j=1}^{k-1} x_{u, j} y_{v, j}`
(`paper.tex:209, 263, 334`). -/
@[expose]
def nonEdgePenalty {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, if ¬G.Adj u v then dirEdgeIndicator x y u v else 0

lemma dirEdgeIndicator_def {V : Type*} {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) (u v : V) :
    dirEdgeIndicator x y u v = ∑ j : Fin (k - 1), x u ⟨j.1, by omega⟩ * y v j :=
  rfl

lemma nonEdgePenalty_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    nonEdgePenalty G x y =
      ∑ u : V, ∑ v : V, if ¬G.Adj u v then dirEdgeIndicator x y u v else 0 :=
  rfl

/-- Undirected simple graph induced on `V` by a `RootedTreeOrdering V k`. -/
@[expose]
def orderingTree {V : Type*} {k : ℕ} (w : RootedTreeOrdering V k) : SimpleGraph V where
  Adj u v :=
    ∃ (i : Fin k) (hi : 1 ≤ i.1),
      (w.ord ⟨(w.par i hi).1, by omega⟩ = u ∧ w.ord i = v) ∨
        (w.ord ⟨(w.par i hi).1, by omega⟩ = v ∧ w.ord i = u)
  symm := ⟨by
    rintro u v ⟨i, hi, h1 | h2⟩
    · exact ⟨i, hi, Or.inr h1⟩
    · exact ⟨i, hi, Or.inl h2⟩⟩
  loopless := ⟨by
    rintro u ⟨i, hi, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · have heq := w.ord.injective (hu.trans hv.symm)
      have hlt := w.par_lt i hi
      have hval : (w.par i hi).1 = i.1 := congrArg Fin.val heq
      omega
    · have heq := w.ord.injective (hu.trans hv.symm)
      have hlt := w.par_lt i hi
      have hval : (w.par i hi).1 = i.1 := congrArg Fin.val heq
      omega⟩

@[simp]
theorem orderingTree_adj_iff {V : Type*} {k : ℕ} (w : RootedTreeOrdering V k) (u v : V) :
    (orderingTree w).Adj u v ↔
      ∃ (i : Fin k) (hi : 1 ≤ i.1),
        (w.ord ⟨(w.par i hi).1, by omega⟩ = u ∧ w.ord i = v) ∨
          (w.ord ⟨(w.par i hi).1, by omega⟩ = v ∧ w.ord i = u) :=
  by rfl

/-- The `k`-element vertex subset spanned by `w : RootedTreeOrdering V k`. -/
@[expose]
def orderingVertexSet {V : Type*} {k : ℕ} (w : RootedTreeOrdering V k) : Finset V :=
  Finset.univ.map w.ord

lemma card_orderingVertexSet {V : Type*} {k : ℕ} (w : RootedTreeOrdering V k) :
    (orderingVertexSet w).card = k := by
  simp [orderingVertexSet]

/-- Predicate characterizing a `k`-vertex tree subgraph `T ≤ G` supported on `S`. -/
@[expose]
def IsKTreeSubgraph {V : Type*} (G : SimpleGraph V) (k : ℕ) (S : Finset V)
    (T : SimpleGraph V) : Prop :=
  T ≤ G ∧ S.card = k ∧ (∀ u v, T.Adj u v → u ∈ S ∧ v ∈ S) ∧ (T.induce (S : Set V)).IsTree

private lemma binary_sum_eq_card_filter' {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, f a = 0 ∨ f a = 1) :
    (∑ a ∈ s, f a) = ((s.filter fun a ↦ f a = 1).card : ℝ) := by
  classical
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rcases hf a ha with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Directed edge indicator on a valid witness equals `1` iff `u` is the parent of `v`, and `0`
otherwise. -/
theorem dirEdgeIndicator_witness {V : Type*} [DecidableEq V] {k : ℕ}
    (w : RootedTreeOrdering V k) (u v : V) :
    dirEdgeIndicator (ordPosX w) (ordParY w) u v =
      if ∃ (i : Fin k) (hi : 1 ≤ i.1),
        w.ord ⟨(w.par i hi).1, by omega⟩ = u ∧ w.ord i = v then 1 else 0 := by
  rw [dirEdgeIndicator]
  split_ifs with hex
  · rcases hex with ⟨i, hi, rfl, rfl⟩
    rw [Finset.sum_eq_single (w.par i hi)]
    · simp only [ordPosX_apply, ordParY_apply, ↓reduceIte, one_mul, ite_eq_left_iff, not_exists,
        not_and]
      intro hall
      exact absurd rfl (hall _ hi rfl)
    · intro j _ hne
      have hx0 : ordPosX w (w.ord ⟨(w.par i hi).1, by omega⟩) ⟨j.1, by omega⟩ = 0 := by
        simp only [ordPosX_apply, ite_eq_right_iff]
        intro h
        have heq := w.ord.injective h
        have hval : j.1 = (w.par i hi).1 := by simpa using congrArg Fin.val heq
        exact absurd (Fin.ext hval) hne
      simp [hx0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hu : w.ord ⟨j.1, by omega⟩ = u
    · have hy0 : ordParY w v j = 0 := by
        simp only [ordParY_apply, ite_eq_right_iff]
        rintro ⟨i, hi, rfl, rfl⟩
        exact absurd ⟨i, hi, hu, rfl⟩ hex
      simp [hy0]
    · simp [ordPosX_apply, hu]

/-- On a valid witness `w`, `(orderingTree w).Adj u v` iff the two opposite directed indicators
sum to `1`. -/
theorem orderingTree_adj_iff_dirEdgeIndicator {V : Type*} [DecidableEq V] {k : ℕ}
    (w : RootedTreeOrdering V k) (u v : V) :
    (orderingTree w).Adj u v ↔
      dirEdgeIndicator (ordPosX w) (ordParY w) u v +
        dirEdgeIndicator (ordPosX w) (ordParY w) v u = 1 := by
  rw [dirEdgeIndicator_witness, dirEdgeIndicator_witness, orderingTree_adj_iff]
  split_ifs with h1 h2 h2
  · rcases h1 with ⟨i₁, hi₁, hu₁, hv₁⟩
    rcases h2 with ⟨i₂, hi₂, hv₂, hu₂⟩
    have hi12 := w.ord.injective (hu₁.trans hu₂.symm)
    have hi21 := w.ord.injective (hv₁.trans hv₂.symm)
    have hlt1 := w.par_lt i₁ hi₁
    have hlt2 := w.par_lt i₂ hi₂
    have hv1' : (w.par i₁ hi₁).1 = i₂.1 := congrArg Fin.val hi12
    have hv2' : (w.par i₂ hi₂).1 = i₁.1 := (congrArg Fin.val hi21).symm
    omega
  · constructor
    · intro _; norm_num
    · intro _; rcases h1 with ⟨i, hi, h⟩; exact ⟨i, hi, Or.inl h⟩
  · constructor
    · intro _; norm_num
    · intro _; rcases h2 with ⟨i, hi, h⟩; exact ⟨i, hi, Or.inr h⟩
  · constructor
    · rintro ⟨i, hi, h | h⟩
      · exact absurd ⟨i, hi, h⟩ h1
      · exact absurd ⟨i, hi, h⟩ h2
    · intro h0; norm_num at h0

/-- Non-edge penalty is nonnegative on binary matrices. -/
theorem nonEdgePenalty_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {x : V → Fin k → ℝ} {y : V → Fin (k - 1) → ℝ}
    (hx : IsBinaryMatrix x) (hy : IsBinaryMatrix y) :
    0 ≤ nonEdgePenalty G x y := by
  rw [nonEdgePenalty]
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun j _ ↦ hx.mul_nonneg hy u ⟨j.1, by omega⟩ v j

/-- On a valid witness `w`, `nonEdgePenalty G (ordPosX w) (ordParY w) = 0` iff
`orderingTree w ≤ G`. -/
theorem nonEdgePenalty_witness_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (w : RootedTreeOrdering V k) :
    nonEdgePenalty G (ordPosX w) (ordParY w) = 0 ↔ orderingTree w ≤ G := by
  rw [nonEdgePenalty]
  have hnonneg : ∀ u v : V, 0 ≤ if ¬G.Adj u v then
      dirEdgeIndicator (ordPosX w) (ordParY w) u v else 0 := fun u v ↦ by
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun j _ ↦
        (isBinaryMatrix_ordPosX w).mul_nonneg (isBinaryMatrix_ordParY w) u ⟨j.1, by omega⟩ v j
  constructor
  · intro hzero u v hadj
    by_contra hnot
    have hu :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hnonneg u v).mp
        hzero u (Finset.mem_univ u)
    have hv :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hnonneg u v).mp hu v (Finset.mem_univ v)
    rw [ite_eq_left hnot] at hv
    have hnot' : ¬G.Adj v u := fun h ↦ hnot h.symm
    have hu' :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hnonneg u v).mp
        hzero v (Finset.mem_univ v)
    have hv' :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hnonneg v u).mp hu' u (Finset.mem_univ u)
    rw [ite_eq_left hnot'] at hv'
    have hsum := (orderingTree_adj_iff_dirEdgeIndicator w u v).mp hadj
    linarith
  · intro hle
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hG
    · rfl
    · rw [dirEdgeIndicator_witness]
      split_ifs with hex
      · rcases hex with ⟨i, hi, h⟩
        exact absurd (hle ((orderingTree_adj_iff w _ _).mpr ⟨i, hi, Or.inl h⟩)) hG
      · rfl

/-- If `w : RootedTreeOrdering V k` uses any edge not in `G`, then
`1 ≤ nonEdgePenalty G (ordPosX w) (ordParY w)`. -/
theorem one_le_nonEdgePenalty_of_not_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (w : RootedTreeOrdering V k) (hnot : ¬(orderingTree w ≤ G)) :
    1 ≤ nonEdgePenalty G (ordPosX w) (ordParY w) := by
  have hne : nonEdgePenalty G (ordPosX w) (ordParY w) ≠ 0 :=
    fun hz ↦ hnot ((nonEdgePenalty_witness_eq_zero_iff G w).mp hz)
  have hint : ∃ n : ℤ, nonEdgePenalty G (ordPosX w) (ordParY w) = n := by
    rw [nonEdgePenalty]
    have : ∀ u v : V, ∃ n : ℤ, (if ¬G.Adj u v then
        dirEdgeIndicator (ordPosX w) (ordParY w) u v else 0) = n := by
      intro u v
      split_ifs
      · exact ⟨0, by simp⟩
      · rw [dirEdgeIndicator_witness]
        split_ifs
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
    choose f hf using this
    exact ⟨∑ u : V, ∑ v : V, f u v, by simp [hf]⟩
  have hnonneg := nonEdgePenalty_nonneg G (isBinaryMatrix_ordPosX w) (isBinaryMatrix_ordParY w)
  rcases hint with ⟨n, hn⟩
  rw [hn] at hnonneg hne ⊢
  have hpos : (0 : ℤ) < n :=
    lt_of_le_of_ne (by exact_mod_cast hnonneg) (by exact_mod_cast hne.symm)
  exact_mod_cast hpos

/-- Symmetric edge-weight sum `\sum_{\{u, v\} \in E_T} W_{u, v}`. -/
@[expose]
noncomputable def edgeWeightSum {V : Type*} [Fintype V] (W : V → V → ℝ)
    (T : SimpleGraph V) [DecidableRel T.Adj] : ℝ :=
  (∑ u : V, ∑ v : V, if T.Adj u v then W u v else 0) / 2

/-- For symmetric weights `W`, `edgeWeightSum W (orderingTree w)` equals the directed edge sum
`\sum_{u, v} W_{u, v} \sum_j x_{u, j} y_{v, j}`. -/
theorem edgeWeightSum_orderingTree {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (w : RootedTreeOrdering V k) [DecidableRel (orderingTree w).Adj]
    {W : V → V → ℝ} (hW : ∀ u v, W u v = W v u) :
    edgeWeightSum W (orderingTree w) =
      ∑ u : V, ∑ v : V, W u v * dirEdgeIndicator (ordPosX w) (ordParY w) u v := by
  rw [edgeWeightSum]
  have hterm :
      ∀ u v : V, (if (orderingTree w).Adj u v then W u v else 0) =
        W u v * (dirEdgeIndicator (ordPosX w) (ordParY w) u v +
          dirEdgeIndicator (ordPosX w) (ordParY w) v u) := by
    intro u v
    split_ifs with hadj
    · rw [(orderingTree_adj_iff_dirEdgeIndicator w u v).mp hadj, mul_one]
    · have h0 : dirEdgeIndicator (ordPosX w) (ordParY w) u v +
          dirEdgeIndicator (ordPosX w) (ordParY w) v u = 0 := by
        rw [dirEdgeIndicator_witness, dirEdgeIndicator_witness]
        split_ifs with h1 h2 h2
        · exfalso
          exact hadj ((orderingTree_adj_iff w _ _).mpr
            ⟨h1.choose, h1.choose_spec.1, Or.inl h1.choose_spec.2⟩)
        · exfalso
          exact hadj ((orderingTree_adj_iff w _ _).mpr
            ⟨h1.choose, h1.choose_spec.1, Or.inl h1.choose_spec.2⟩)
        · exfalso
          exact hadj ((orderingTree_adj_iff w _ _).mpr
            ⟨h2.choose, h2.choose_spec.1, Or.inr h2.choose_spec.2⟩)
        · norm_num
      rw [h0, mul_zero]
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  have hswap :
      (∑ u : V, ∑ v : V, W u v * dirEdgeIndicator (ordPosX w) (ordParY w) v u) =
        ∑ u : V, ∑ v : V, W u v * dirEdgeIndicator (ordPosX w) (ordParY w) u v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hW v u]
  rw [hswap]
  ring

/-- For `1 ≤ k` and `w : RootedTreeOrdering V k`, the induced graph of `orderingTree w` on
`orderingVertexSet w` is a tree (`SimpleGraph.IsTree`). -/
theorem isTree_induce_orderingTree {V : Type*} {k : ℕ} (hk : 1 ≤ k) (w : RootedTreeOrdering V k) :
    ((orderingTree w).induce (orderingVertexSet w : Set V)).IsTree := by
  classical
  let H := (orderingTree w).induce (orderingVertexSet w : Set V)
  have hmem_w : ∀ i : Fin k, w.ord i ∈ (orderingVertexSet w : Set V) := fun i ↦
    Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_univ _))
  have hne_vert : Nonempty (orderingVertexSet w : Set V) := ⟨⟨w.ord ⟨0, hk⟩, hmem_w ⟨0, hk⟩⟩⟩
  have hconn : H.Connected :=
    { preconnected := fun a b ↦ by
        have hreach_root : ∀ (m : ℕ) (hm : m < k),
            H.Reachable ⟨w.ord ⟨m, hm⟩, hmem_w ⟨m, hm⟩⟩ ⟨w.ord ⟨0, hk⟩, hmem_w ⟨0, hk⟩⟩ := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            intro hm
            rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · exact SimpleGraph.Reachable.refl _
            · let i : Fin k := ⟨m, hm⟩
              let p := w.par i hmpos
              have hp_lt : p.1 < m := w.par_lt i hmpos
              have hadj : H.Adj ⟨w.ord i, hmem_w i⟩
                  ⟨w.ord ⟨p.1, by omega⟩, hmem_w ⟨p.1, by omega⟩⟩ :=
                (orderingTree_adj_iff w _ _).mpr ⟨i, hmpos, Or.inr ⟨rfl, rfl⟩⟩
              exact hadj.reachable.trans (ih p.1 hp_lt (by omega))
        rcases Finset.mem_map.mp (Finset.mem_coe.mp a.2) with ⟨ia, _, hia⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp b.2) with ⟨ib, _, hib⟩
        have ha : a = ⟨w.ord ia, hmem_w ia⟩ := Subtype.ext hia.symm
        have hb : b = ⟨w.ord ib, hmem_w ib⟩ := Subtype.ext hib.symm
        rw [ha, hb]
        exact (hreach_root ia.1 ia.2).trans (hreach_root ib.1 ib.2).symm
      nonempty := hne_vert }
  have hcardV : Nat.card (orderingVertexSet w : Set V) = k := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, card_orderingVertexSet]
  have hedge_ex : ∀ e : H.edgeSet, ∃ (i : Fin k) (hi : 1 ≤ i.1),
      e.1 = s(⟨w.ord ⟨(w.par i hi).1, by omega⟩, hmem_w _⟩, ⟨w.ord i, hmem_w i⟩) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      dsimp only
      have he' : (orderingTree w).Adj a.1 b.1 := he
      rw [orderingTree_adj_iff] at he'
      rcases he' with ⟨i, hi, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · refine ⟨i, hi, ?_⟩
        have ha : a = ⟨w.ord ⟨(w.par i hi).1, by omega⟩, hmem_w _⟩ := Subtype.ext hu.symm
        have hb : b = ⟨w.ord i, hmem_w i⟩ := Subtype.ext hv.symm
        rw [ha, hb]
      · refine ⟨i, hi, ?_⟩
        have ha : a = ⟨w.ord i, hmem_w i⟩ := Subtype.ext hv.symm
        have hb : b = ⟨w.ord ⟨(w.par i hi).1, by omega⟩, hmem_w _⟩ := Subtype.ext hu.symm
        rw [ha, hb, Sym2.eq_swap]
  have hadj_pair : ∀ i : {i : Fin k // 1 ≤ i.1},
      H.Adj ⟨w.ord ⟨(w.par i.1 i.2).1, by omega⟩, hmem_w _⟩ ⟨w.ord i.1, hmem_w i.1⟩ :=
    fun i ↦ (orderingTree_adj_iff w _ _).mpr ⟨i.1, i.2, Or.inl ⟨rfl, rfl⟩⟩
  have hedge_equiv : H.edgeSet ≃ {i : Fin k // 1 ≤ i.1} :=
    { toFun := fun e ↦ ⟨(hedge_ex e).choose, (hedge_ex e).choose_spec.1⟩
      invFun := fun i ↦
        ⟨s(⟨w.ord ⟨(w.par i.1 i.2).1, by omega⟩, hmem_w _⟩, ⟨w.ord i.1, hmem_w i.1⟩), hadj_pair i⟩
      left_inv := fun e ↦ Subtype.ext (hedge_ex e).choose_spec.2.symm
      right_inv := fun i ↦ by
        ext
        dsimp only
        let e₀ : H.edgeSet :=
          ⟨s(⟨w.ord ⟨(w.par i.1 i.2).1, by omega⟩, hmem_w _⟩, ⟨w.ord i.1, hmem_w i.1⟩),
            hadj_pair i⟩
        have heq := (hedge_ex e₀).choose_spec.2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hb⟩ | ⟨ha, hb⟩
        · exact (congrArg Fin.val (w.ord.injective (congrArg Subtype.val hb))).symm
        · exfalso
          have h1 := w.ord.injective (congrArg Subtype.val ha)
          have h2 := w.ord.injective (congrArg Subtype.val hb)
          have hlt1 := w.par_lt i.1 i.2
          have hlt2 := w.par_lt (hedge_ex e₀).choose (hedge_ex e₀).choose_spec.1
          have hv1 : (w.par i.1 i.2).1 = (hedge_ex e₀).choose.1 := congrArg Fin.val h1
          have hv2 : i.1.1 = (w.par (hedge_ex e₀).choose (hedge_ex e₀).choose_spec.1).1 :=
            congrArg Fin.val h2
          omega }
  have hcardE : Nat.card H.edgeSet = k - 1 := by
    rw [Nat.card_congr hedge_equiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcompl : (Finset.univ.filter fun i : Fin k ↦ 1 ≤ i.1) =
        Finset.univ.erase ⟨0, hk⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff]
      constructor
      · intro h1; exact ⟨Nat.one_le_iff_ne_zero.mp h1, trivial⟩
      · rintro ⟨h0, _⟩; exact Nat.one_le_iff_ne_zero.mpr h0
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rw [SimpleGraph.isTree_iff_connected_and_card, hcardE, hcardV]
  exact ⟨hconn, by omega⟩

/-- Every valid witness `w : RootedTreeOrdering V k` with `orderingTree w ≤ G` defines a
`k`-tree subgraph of `G`. -/
theorem isKTreeSubgraph_orderingTree {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (w : RootedTreeOrdering V k) (hle : orderingTree w ≤ G) :
    IsKTreeSubgraph G k (orderingVertexSet w) (orderingTree w) := by
  refine ⟨hle, card_orderingVertexSet w, ?_, isTree_induce_orderingTree hk w⟩
  intro u v hadj
  rw [orderingTree_adj_iff] at hadj
  rcases hadj with ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    exact ⟨Finset.mem_map_of_mem _ (Finset.mem_univ _),
      Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩

/-- When `k = Fintype.card V` (`1 ≤ k`), `orderingTree w` is a spanning tree of `V`. -/
theorem isTree_orderingTree_of_card {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (hcard : k = Fintype.card V) (w : RootedTreeOrdering V k) :
    (orderingTree w).IsTree := by
  have htree := isTree_induce_orderingTree hk w
  have huniv : orderingVertexSet w = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [card_orderingVertexSet, hcard])
  have hiso : (orderingTree w).induce (orderingVertexSet w : Set V) ≃g orderingTree w :=
    { toFun := fun x ↦ x.1
      invFun := fun v ↦ ⟨v, by rw [huniv]; simp⟩
      left_inv := fun x ↦ Subtype.ext rfl
      right_inv := fun v ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact hiso.isTree_iff.mp htree

/-- Degree identity at position `i : Fin k` in `orderingTree w`:
`\deg(v_i) = \mathbf{1}_{i \ge 1} + \sum_{v \in V} y_{v, i}` (`paper.tex:278-282, 348-352`). -/
theorem degree_orderingTree_pos {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (w : RootedTreeOrdering V k) [DecidableRel (orderingTree w).Adj] (i : Fin k) :
    ((orderingTree w).degree (w.ord i) : ℝ) =
      (if 0 < i.1 then 1 else 0) +
        ∑ v : V, if h : i.1 < k - 1 then ordParY w v ⟨i.1, h⟩ else 0 := by
  let parentSet : Finset V :=
    if hi : 1 ≤ i.1 then {w.ord ⟨(w.par i hi).1, by omega⟩} else ∅
  let childSet : Finset V :=
    if hi : i.1 < k - 1 then Finset.univ.filter fun v : V ↦ ordParY w v ⟨i.1, hi⟩ = 1 else ∅
  have hneigh_eq : (orderingTree w).neighborFinset (w.ord i) = parentSet ∪ childSet := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, parentSet, childSet]
    constructor
    · intro hadj
      rw [orderingTree_adj_iff] at hadj
      rcases hadj with ⟨i', hi', ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · right
        have hi_eq := w.ord.injective hu
        have hival : (w.par i' hi').1 = i.1 := congrArg Fin.val hi_eq
        have hi_lt : i.1 < k - 1 := by
          have := (w.par i' hi').2
          omega
        simp only [hi_lt, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [ordParY_apply, ite_eq_left_iff, not_exists, not_and]
        intro hall
        exact absurd (Fin.ext hival) (hall _ hi' hv)
      · left
        have hi_eq := w.ord.injective hv
        subst hi_eq
        simp [hi', hu]
    · rintro (hp | hc)
      · split_ifs at hp with hi
        · rw [Finset.mem_singleton] at hp
          exact (orderingTree_adj_iff w _ _).mpr ⟨i, hi, Or.inr ⟨hp.symm, rfl⟩⟩
        · simp at hp
      · split_ifs at hc with hi
        · rw [Finset.mem_filter] at hc
          simp only [ordParY_apply, ite_eq_left_iff, not_exists, not_and] at hc
          by_contra hnot
          have h01 : (0 : ℝ) = 1 := by
            refine hc.2 fun i' hi' hv hpar ↦ hnot ?_
            refine (orderingTree_adj_iff w _ _).mpr ⟨i', hi', Or.inl ⟨?_, hv⟩⟩
            have hval : (w.par i' hi').1 = i.1 := congrArg Fin.val hpar
            congr 1
            exact Fin.ext hval
          norm_num at h01
        · simp at hc
  have hdisj : Disjoint parentSet childSet := by
    rw [Finset.disjoint_left]
    intro v hp hc
    simp only [parentSet, childSet] at hp hc
    split_ifs at hp with hi1
    · rw [Finset.mem_singleton] at hp
      subst hp
      split_ifs at hc with hi2
      · rw [Finset.mem_filter] at hc
        simp only [ordParY_apply, ite_eq_left_iff, not_exists, not_and] at hc
        have h01 : (0 : ℝ) = 1 := by
          refine hc.2 fun i' hi' hord hpar ↦ ?_
          have hi_eq := w.ord.injective hord
          have hlt := w.par_lt i hi1
          have hlt' := w.par_lt i' hi'
          have hval : i'.1 = (w.par i hi1).1 := congrArg Fin.val hi_eq
          have hval2 : (w.par i' hi').1 = i.1 := congrArg Fin.val hpar
          omega
        norm_num at h01
      · simp at hc
    · simp at hp
  have hcard :
      ((orderingTree w).degree (w.ord i) : ℝ) =
        (parentSet.card : ℝ) + (childSet.card : ℝ) := by
    have h1 : (orderingTree w).degree (w.ord i) =
        ((orderingTree w).neighborFinset (w.ord i)).card := rfl
    rw [h1, hneigh_eq, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have hp_card : (parentSet.card : ℝ) = if 0 < i.1 then 1 else 0 := by
    simp only [parentSet]
    split_ifs with h1 h2 h2
    · simp
    · omega
    · omega
    · simp
  have hc_card :
      (childSet.card : ℝ) = ∑ v : V, if h : i.1 < k - 1 then ordParY w v ⟨i.1, h⟩ else 0 := by
    simp only [childSet]
    split_ifs with hi
    · rw [← binary_sum_eq_card_filter' _ _ fun v _ ↦ isBinaryMatrix_ordParY w v ⟨i, hi⟩]
    · simp
  rw [hcard, hp_card, hc_card]

/-- For `2 ≤ k`, the last vertex `w.ord ⟨k - 1, _⟩` in `orderingTree w` is always a leaf
(`paper.tex:325`). -/
theorem isLeaf_orderingTree_last {V : Type*} {k : ℕ} (hk : 2 ≤ k)
    (w : RootedTreeOrdering V k) :
    (orderingTree w).IsLeaf (w.ord ⟨k - 1, by omega⟩) := by
  let last : Fin k := ⟨k - 1, by omega⟩
  have hlast_ge : 1 ≤ last.1 := by change 1 ≤ k - 1; omega
  have hp_lt : (w.par last hlast_ge).1 < k := by
    have := (w.par last hlast_ge).2
    omega
  let p : V := w.ord ⟨(w.par last hlast_ge).1, hp_lt⟩
  refine ⟨p, (orderingTree_adj_iff w _ _).mpr ⟨last, hlast_ge, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
  intro y hy
  rw [orderingTree_adj_iff] at hy
  rcases hy with ⟨i', hi', ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
  · exfalso
    have hi_eq := w.ord.injective hu
    have hval : (w.par i' hi').1 = k - 1 := congrArg Fin.val hi_eq
    have := (w.par i' hi').2
    omega
  · have hi_eq : i' = last := w.ord.injective hv
    subst hi_eq
    exact hu.symm

/-- Backward existence (`paper.tex:160-185`): every `k`-vertex tree subgraph `T ≤ G` supported
on `S` (`1 ≤ k`) admits a `RootedTreeOrdering V k` spanning `S` with `orderingTree w = T`. -/
theorem exists_validTreeWitness_of_isKTreeSubgraph {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) {S : Finset V} {T : SimpleGraph V} (hKT : IsKTreeSubgraph G k S T) :
    ∃ w : RootedTreeOrdering V k, orderingVertexSet w = S ∧ orderingTree w = T := by
  classical
  rcases hKT with ⟨_, hScard, hsupp, htree⟩
  let TS := T.induce (S : Set V)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let o : S := ⟨hS_ne.choose, Finset.mem_coe.mpr hS_ne.choose_spec⟩
  let key : S → ℕ ×ₗ Fin (Fintype.card S) := fun a ↦
    toLex (TS.vertexLength o a, Fintype.equivFin S a)
  have hkey_inj : Function.Injective key := by
    intro a b hab
    have h2 : Fintype.equivFin S a = Fintype.equivFin S b := congrArg (fun p ↦ (ofLex p).2) hab
    exact (Fintype.equivFin S).injective h2
  let linOrdS : LinearOrder S := LinearOrder.lift' key hkey_inj
  have hcardS_eq : @Fintype.card S _ = k := by rw [Fintype.card_coe, hScard]
  let e : Fin k ≃o S := @Fintype.orderIsoFinOfCardEq S linOrdS _ k hcardS_eq
  have ho_eq : e ⟨0, hk⟩ = o := by
    by_contra hne
    have hpos : 0 < TS.vertexLength o (e ⟨0, hk⟩) := htree.vertexLength_pos_of_ne hne
    have hlt_key : key o < key (e ⟨0, hk⟩) := by
      rw [Prod.Lex.lt_iff]
      left
      simpa [key, SimpleGraph.vertexLength_self] using hpos
    have hlt_e : e.symm o < (⟨0, hk⟩ : Fin k) := by
      rw [← e.symm_apply_apply ⟨0, hk⟩]
      exact e.symm.strictMono hlt_key
    exact Nat.not_lt_zero _ hlt_e
  let ordEmb : Fin k ↪ V :=
    ⟨fun i ↦ (e i).1, fun i j h ↦ e.injective (Subtype.ext h)⟩
  have hpar_lt_aux : ∀ (i : Fin k) (hi : 1 ≤ i.1),
      (e.symm (htree.treeParent o (e i))).1 < i.1 := by
    intro i hi
    have hne_o : e i ≠ o := by
      intro heq
      have h0 : i = ⟨0, hk⟩ := e.injective (heq.trans ho_eq.symm)
      have hval : i.1 = (0 : ℕ) := congrArg Fin.val h0
      omega
    have hpar_lt_len : TS.vertexLength o (htree.treeParent o (e i)) <
        TS.vertexLength o (e i) := by
      have h1 := htree.vertexLength_treeParent_add_one (o := o) hne_o
      rw [← h1]
      exact Nat.lt_succ_self _
    have hpar_lt_key : key (htree.treeParent o (e i)) < key (e i) := by
      rw [Prod.Lex.lt_iff]
      exact Or.inl hpar_lt_len
    have hlt := e.symm.strictMono hpar_lt_key
    rw [e.symm_apply_apply] at hlt
    exact hlt
  let parFun : ∀ i : Fin k, 1 ≤ i.1 → Fin (k - 1) := fun i hi ↦
    have hlt := hpar_lt_aux i hi
    ⟨(e.symm (htree.treeParent o (e i))).1, by omega⟩
  let w : RootedTreeOrdering V k := ⟨ordEmb, parFun, hpar_lt_aux⟩
  have hord : ∀ i : Fin k, w.ord i = (e i).1 := fun _ ↦ rfl
  refine ⟨w, ?_, ?_⟩
  · ext v
    simp only [orderingVertexSet, Finset.mem_map, Finset.mem_univ, true_and, hord]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_coe.mp (e i).2
    · intro hv
      refine ⟨e.symm ⟨v, Finset.mem_coe.mpr hv⟩, ?_⟩
      rw [e.apply_symm_apply]
  · ext u v
    constructor
    · intro hadj
      rw [orderingTree_adj_iff] at hadj
      simp only [hord] at hadj
      rcases hadj with ⟨i, hi, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · have hne_o : e i ≠ o := by
          intro heq
          have h0 : i = ⟨0, hk⟩ := e.injective (heq.trans ho_eq.symm)
          have hval : i.1 = (0 : ℕ) := congrArg Fin.val h0
          omega
        have hadj_ts : TS.Adj (htree.treeParent o (e i)) (e i) :=
          htree.adj_treeParent hne_o
        have hidx_eq : (⟨(parFun i hi).1, by omega⟩ : Fin k) =
            e.symm (htree.treeParent o (e i)) := Fin.ext rfl
        rw [hidx_eq, e.apply_symm_apply] at hu
        rw [← hu, ← hv]
        exact hadj_ts
      · have hne_o : e i ≠ o := by
          intro heq
          have h0 : i = ⟨0, hk⟩ := e.injective (heq.trans ho_eq.symm)
          have hval : i.1 = (0 : ℕ) := congrArg Fin.val h0
          omega
        have hadj_ts : TS.Adj (htree.treeParent o (e i)) (e i) :=
          htree.adj_treeParent hne_o
        have hidx_eq : (⟨(parFun i hi).1, by omega⟩ : Fin k) =
            e.symm (htree.treeParent o (e i)) := Fin.ext rfl
        rw [hidx_eq, e.apply_symm_apply] at hu
        rw [← hu, ← hv]
        exact hadj_ts.symm
    · intro hadj
      rcases hsupp u v hadj with ⟨huS, hvS⟩
      let au : S := ⟨u, Finset.mem_coe.mpr huS⟩
      let av : S := ⟨v, Finset.mem_coe.mpr hvS⟩
      have hadj_ts : TS.Adj au av := hadj
      rcases htree.adj_iff_isChild_or_isChild.mp hadj_ts with hc1 | hc2
      · have hne_o : av ≠ o := hc1.ne_root
        have hi_pos : 1 ≤ (e.symm av).1 := by
          by_contra h0
          have heq0 : e.symm av = ⟨0, hk⟩ := by ext; simp; omega
          have hav_o : av = o := by
            calc
              av = e (e.symm av) := (e.apply_symm_apply av).symm
              _ = e ⟨0, hk⟩ := by rw [heq0]
              _ = o := ho_eq
          exact hne_o hav_o
        have hpar_eq : htree.treeParent o (e (e.symm av)) = au := by
          rw [e.apply_symm_apply]
          exact htree.isAncestor_treeParent_of_isChild hc1
        rw [orderingTree_adj_iff]
        refine ⟨e.symm av, hi_pos, Or.inl ⟨?_, ?_⟩⟩
        · have hidx_eq : (⟨(parFun (e.symm av) hi_pos).1, by omega⟩ : Fin k) =
              e.symm (htree.treeParent o (e (e.symm av))) := Fin.ext rfl
          rw [hord, hidx_eq, hpar_eq, e.apply_symm_apply]
        · rw [hord, e.apply_symm_apply]
      · have hne_o : au ≠ o := hc2.ne_root
        have hi_pos : 1 ≤ (e.symm au).1 := by
          by_contra h0
          have heq0 : e.symm au = ⟨0, hk⟩ := by ext; simp; omega
          have hau_o : au = o := by
            calc
              au = e (e.symm au) := (e.apply_symm_apply au).symm
              _ = e ⟨0, hk⟩ := by rw [heq0]
              _ = o := ho_eq
          exact hne_o hau_o
        have hpar_eq : htree.treeParent o (e (e.symm au)) = av := by
          rw [e.apply_symm_apply]
          exact htree.isAncestor_treeParent_of_isChild hc2
        rw [orderingTree_adj_iff]
        refine ⟨e.symm au, hi_pos, Or.inr ⟨?_, ?_⟩⟩
        · have hidx_eq : (⟨(parFun (e.symm au) hi_pos).1, by omega⟩ : Fin k) =
              e.symm (htree.treeParent o (e (e.symm au))) := Fin.ext rfl
          rw [hord, hidx_eq, hpar_eq, e.apply_symm_apply]
        · rw [hord, e.apply_symm_apply]

/-- Pruning monotonicity for `k`-MST (`paper.tex:194-198`): under nonnegative edge weights,
any connected subgraph `H ≤ G` on at least `k` vertices contains a `k`-vertex tree subgraph `T ≤ G`
of total weight at most `edgeWeightSum W H`. -/
theorem exists_kTreeSubgraph_le_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) {S : Finset V} {H : SimpleGraph V} [DecidableRel H.Adj]
    (hHG : H ≤ G) (hScard : k ≤ S.card) (hconn : (H.induce (S : Set V)).Connected)
    {W : V → V → ℝ} (hWnonneg : ∀ u v, G.Adj u v → 0 ≤ W u v) :
    ∃ (S' : Finset V) (T : SimpleGraph V) (inst : DecidableRel T.Adj),
      IsKTreeSubgraph G k S' T ∧ @edgeWeightSum V _ W T inst ≤ edgeWeightSum W H := by
  classical
  rcases hconn.exists_isTree_le with ⟨T₀_ind, hT₀_le, hT₀_tree⟩
  let T₀ : SimpleGraph V :=
    { Adj := fun u v ↦
        ∃ (hu : u ∈ (S : Set V)) (hv : v ∈ (S : Set V)), T₀_ind.Adj ⟨u, hu⟩ ⟨v, hv⟩
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ ↦ T₀_ind.ne_of_adj h rfl⟩ }
  have hT₀_le_H : T₀ ≤ H := fun u v ⟨_, _, h⟩ ↦ hT₀_le h
  have hiso0 : T₀.induce (S : Set V) ≃g T₀_ind :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro a b
        constructor
        · intro h; exact ⟨a.2, b.2, h⟩
        · rintro ⟨_, _, h⟩; exact h }
  have hKT0 : IsKTreeSubgraph G S.card S T₀ :=
    ⟨le_trans hT₀_le_H hHG, rfl, fun u v ⟨hu, hv, _⟩ ↦
      ⟨Finset.mem_coe.mp hu, Finset.mem_coe.mp hv⟩, hiso0.isTree_iff.mpr hT₀_tree⟩
  rcases exists_validTreeWitness_of_isKTreeSubgraph (by omega : 1 ≤ S.card) hKT0 with
    ⟨w₀, _, hw₀_eq⟩
  let w : RootedTreeOrdering V k :=
    { ord := (Fin.castLEEmb hScard).trans w₀.ord
      par := fun i hi ↦
        have hlt := w₀.par_lt (Fin.castLE hScard i) hi
        have hcast_eq : (Fin.castLE hScard i).1 = i.1 := rfl
        have hi_lt : i.1 < k := i.2
        ⟨(w₀.par (Fin.castLE hScard i) hi).1, by omega⟩
      par_lt := fun i hi ↦ w₀.par_lt (Fin.castLE hScard i) hi }
  have hw_le_w₀ : orderingTree w ≤ orderingTree w₀ := by
    intro u v h
    rw [orderingTree_adj_iff] at h ⊢
    rcases h with ⟨i, hi, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact ⟨Fin.castLE hScard i, hi, Or.inl ⟨hu, hv⟩⟩
    · exact ⟨Fin.castLE hScard i, hi, Or.inr ⟨hu, hv⟩⟩
  have hw_le_H : orderingTree w ≤ H := by
    rw [← hw₀_eq] at hT₀_le_H
    exact le_trans hw_le_w₀ hT₀_le_H
  refine ⟨orderingVertexSet w, orderingTree w, inferInstance,
    isKTreeSubgraph_orderingTree G hk w (le_trans hw_le_H hHG), ?_⟩
  rw [edgeWeightSum, edgeWeightSum]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (hw_le_H h1) h2
  · exact hWnonneg u v (hHG h2)
  · exact le_rfl

end GraphCorrespondence

end Papers.arxiv_2209_05024
