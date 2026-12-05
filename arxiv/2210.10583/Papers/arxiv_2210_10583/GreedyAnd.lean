module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iiro Kumpulainen, Nikolaj Tatti, "Dense
   subgraphs induced by edge labels", arXiv:2210.10583, https://arxiv.org/abs/2210.10583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10583.Defs
public import CslibFrontier.DataStructure.AVLTree.Basic
public import CslibFrontier.DataStructure.AVLTree.Erase
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conjunctive Greedy Algorithms Using Balanced Search Trees (`arXiv:2210.10583`)

This module provides shared graph-enumeration and AVL-tree helpers and implements and verifies the
conjunctive greedy algorithms of Kumpulainen and Tatti (2022) on `Cslib.DataStructure.AVLTree`
(`CslibFrontier`):

* **Algorithm 1 (`GreedyAnd`, `main.tex:341-366`)** and **Theorem 2 (`thr:contime`,
  `main.tex:370-393`)**: executable conjunctive greedy search (`greedyAnd`) achieving exact
  per-step greedy optimality and running in `O((p + |L|) log(|L| + 1) + |V| + |E|)` time
  (`greedyAnd_spec`), and in `O(p log(|L| + 1) + |V| + |E|)` time whenever every label appears
  on at least one edge (`greedyAnd_time_of_activeLabels`).
* **Algorithm 3a (`GreedyAnd-α`, `main.tex:611`)** and **Theorem 7a (`thr:alphatime`,
  `main.tex:658-666`)**: executable conjunctive `α`-density greedy search (`greedyAndAlpha`)
  achieving exact per-step greedy optimality and running in `O(p log(|L| + 1) + |V| + |E|)` time
  (`greedyAndAlpha_time_of_activeLabels`).
-/

public section

namespace Papers.arxiv_2210_10583

open Cslib.DataStructure

/-! ### Descending-Score Search-Tree Key -/

/-- Priority-queue key storing a rational score (ordered descending so `AVLTree.minimum` extracts
a maximum-score label) and a tie-breaking label identifier (ordered ascending). -/
@[ext]
structure ScoreKey (L : Type*) where
  /-- Rational objective score (`m_ℓ / n_ℓ` or `m_ℓ - α * n_ℓ`). -/
  score : ℚ
  /-- Label identifier breaking score ties. -/
  label : L
  deriving DecidableEq, Repr

namespace ScoreKey

variable {L : Type*} [LinearOrder L]

/-- Order on `ScoreKey`: higher `score` is strictly smaller; equal scores break ties by `label`. -/
@[expose] def le (a b : ScoreKey L) : Prop :=
  b.score < a.score ∨ (a.score = b.score ∧ a.label ≤ b.label)

/-- Strict order on `ScoreKey`: higher `score` is strictly smaller, ties broken by `label`. -/
@[expose] def lt (a b : ScoreKey L) : Prop :=
  b.score < a.score ∨ (a.score = b.score ∧ a.label < b.label)

/-- Computable `LinearOrder` instance on `ScoreKey L` making `AVLTree.minimum` a max-score query. -/
instance instLinearOrder : LinearOrder (ScoreKey L) where
  le := ScoreKey.le
  lt := ScoreKey.lt
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with h1 | ⟨he1, hl1⟩ <;> rcases hbc with h2 | ⟨he2, hl2⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, le_trans hl1 hl2⟩
  le_antisymm a b hab hba := by
    rcases hab with h1 | ⟨he1, hl1⟩
    · rcases hba with h2 | ⟨he2, _⟩
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · exact absurd (he2 ▸ h1) (lt_irrefl _)
    · rcases hba with h2 | ⟨_, hl2⟩
      · exact absurd (he1 ▸ h2) (lt_irrefl _)
      · exact ScoreKey.ext he1 (le_antisymm hl1 hl2)
  le_total a b := by
    rcases lt_trichotomy b.score a.score with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a.label b.label with hl | hl
      · exact Or.inl (Or.inr ⟨heq.symm, hl⟩)
      · exact Or.inr (Or.inr ⟨heq, hl⟩)
    · exact Or.inr (Or.inl hgt)
  lt_iff_le_not_ge a b := by
    constructor
    · rintro (h | ⟨he, hl⟩)
      · refine ⟨Or.inl h, ?_⟩
        rintro (h' | ⟨he', _⟩)
        · exact lt_asymm h h'
        · exact ne_of_lt h he'
      · refine ⟨Or.inr ⟨he, le_of_lt hl⟩, ?_⟩
        rintro (h' | ⟨_, hl'⟩)
        · exact lt_irrefl _ (he ▸ h')
        · exact not_le_of_gt hl hl'
    · rintro ⟨h1 | ⟨he, hl⟩, hnot⟩
      · exact Or.inl h1
      · refine Or.inr ⟨he, lt_of_le_of_ne hl fun heq ↦ hnot (Or.inr ⟨he.symm, le_of_eq heq.symm⟩)⟩
  toDecidableLE a b :=
    inferInstanceAs (Decidable (b.score < a.score ∨ (a.score = b.score ∧ a.label ≤ b.label)))
  toDecidableLT a b :=
    inferInstanceAs (Decidable (b.score < a.score ∨ (a.score = b.score ∧ a.label < b.label)))
  toDecidableEq := inferInstance

/-- If `a ≤ b` in `ScoreKey L`, then `b.score ≤ a.score`. -/
theorem score_ge_of_le {a b : ScoreKey L} (h : a ≤ b) : b.score ≤ a.score := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq.symm

end ScoreKey

/-! ### Computable Edge Enumeration and Incident-Label Accounting -/

section GraphHelpers

variable {V L : Type*} [Fintype V] [LinearOrder V]

/-- Deterministic sorted list of undirected edges `(u, v)` with `u < v` and `G.graph.Adj u v`. -/
@[expose] def EdgeLabeledGraph.sortedEdges (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] :
    List (V × V) :=
  let vs := (Finset.univ : Finset V).sort (· ≤ ·)
  vs.flatMap fun u ↦ (vs.filter fun v ↦ u < v ∧ G.graph.Adj u v).map fun v ↦ (u, v)

/-- Membership characterization of `EdgeLabeledGraph.sortedEdges`. -/
theorem EdgeLabeledGraph.mem_sortedEdges_iff (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    {p : V × V} :
    p ∈ G.sortedEdges ↔ p.1 < p.2 ∧ G.graph.Adj p.1 p.2 := by
  unfold sortedEdges
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_sort, Finset.mem_univ,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨u, v, ⟨huv, hadj⟩, hEq⟩
    cases hEq
    exact ⟨huv, hadj⟩
  · rintro ⟨huv, hadj⟩
    exact ⟨p.1, p.2, ⟨huv, hadj⟩, rfl⟩

/-- `sortedEdges` maps injectively onto `Sym2 V` without duplicates. -/
theorem EdgeLabeledGraph.nodup_map_mk_sortedEdges (G : EdgeLabeledGraph V L)
    [DecidableRel G.graph.Adj] :
    (G.sortedEdges.map fun p ↦ s(p.1, p.2)).Nodup := by
  unfold sortedEdges
  have hvs : ((Finset.univ : Finset V).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  rw [List.map_flatMap, List.nodup_flatMap]
  constructor
  · intro u _
    rw [List.map_map]
    refine List.Nodup.map (fun v₁ v₂ h ↦ ?_) (hvs.filter _)
    simp only [Function.comp_apply, Sym2.eq_iff] at h
    rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · refine List.Pairwise.imp_of_mem (fun {u₁ u₂} _ _ hne ↦ ?_) hvs
    intro e he₁ he₂
    dsimp only at he₁ he₂
    rw [List.map_map] at he₁ he₂
    obtain ⟨v₁, hv₁, rfl⟩ := List.mem_map.mp he₁
    obtain ⟨v₂, hv₂, hEq⟩ := List.mem_map.mp he₂
    simp only [List.mem_filter, decide_eq_true_eq] at hv₁ hv₂
    simp only [Function.comp_apply, Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hne h1.symm
    · exact lt_asymm hv₁.2.1 (h1 ▸ h2 ▸ hv₂.2.1)

/-- `sortedEdges` itself has no duplicates. -/
theorem EdgeLabeledGraph.nodup_sortedEdges (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] :
    G.sortedEdges.Nodup :=
  List.Nodup.of_map (fun p : V × V ↦ s(p.1, p.2)) G.nodup_map_mk_sortedEdges

/-- Image of `sortedEdges` under `Sym2.mk` equals `G.graph.edgeFinset`. -/
theorem EdgeLabeledGraph.toFinset_map_mk_sortedEdges (G : EdgeLabeledGraph V L)
    [DecidableRel G.graph.Adj] :
    (G.sortedEdges.map fun p ↦ s(p.1, p.2)).toFinset = G.graph.edgeFinset := by
  ext e
  simp only [List.mem_toFinset, List.mem_map, SimpleGraph.mem_edgeFinset]
  induction e using Sym2.ind with
  | _ u v =>
    constructor
    · rintro ⟨⟨a, b⟩, hab, hEq⟩
      obtain ⟨_, hadj⟩ := G.mem_sortedEdges_iff.mp hab
      rw [← hEq]
      exact hadj
    · intro hadj
      have hne : u ≠ v := G.graph.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(u, v), G.mem_sortedEdges_iff.mpr ⟨hlt, hadj⟩, rfl⟩
      · exact ⟨(v, u), G.mem_sortedEdges_iff.mpr ⟨hgt, hadj.symm⟩, Sym2.eq_swap⟩

/-- `G.sortedEdges.length = G.graph.edgeFinset.card`. -/
theorem EdgeLabeledGraph.length_sortedEdges (G : EdgeLabeledGraph V L)
    [DecidableRel G.graph.Adj] :
    G.sortedEdges.length = G.graph.edgeFinset.card := by
  have h := List.toFinset_card_of_nodup G.nodup_map_mk_sortedEdges
  rw [G.toFinset_map_mk_sortedEdges, List.length_map] at h
  exact h.symm

/-- Incident label set `S_v = {ℓ ∈ L | ∃ e ∈ E(ℓ), v ∈ e}` (`main.tex:422, 622`). -/
@[expose] def EdgeLabeledGraph.incidentLabels (G : EdgeLabeledGraph V L)
    [DecidableRel G.graph.Adj] [DecidableEq L] (v : V) : Finset L :=
  (G.graph.edgeFinset.filter fun e ↦ v ∈ e).biUnion G.lab

/-- Membership characterization of `incidentLabels`. -/
theorem EdgeLabeledGraph.mem_incidentLabels_iff (G : EdgeLabeledGraph V L)
    [DecidableRel G.graph.Adj] [DecidableEq L] {v : V} {ℓ : L} :
    ℓ ∈ G.incidentLabels v ↔ v ∈ G.verticesOfLabel ℓ := by
  rw [mem_verticesOfLabel]
  simp only [incidentLabels, Finset.mem_biUnion, Finset.mem_filter, mem_edgesOfLabel]
  constructor
  · rintro ⟨e, ⟨he, hve⟩, hℓ⟩
    exact ⟨e, ⟨he, hℓ⟩, hve⟩
  · rintro ⟨e, ⟨he, hℓ⟩, hve⟩
    exact ⟨e, ⟨he, hve⟩, hℓ⟩

/-- **Double-counting bound (`main.tex:570`)**: `∑ v, |S_v| ≤ 2 * p`. -/
theorem EdgeLabeledGraph.sum_card_incidentLabels_le (G : EdgeLabeledGraph V L)
    [DecidableRel G.graph.Adj] [DecidableEq L] :
    ∑ v : V, (G.incidentLabels v).card ≤ 2 * G.edgeLabelPairs := by
  calc ∑ v : V, (G.incidentLabels v).card
      ≤ ∑ v : V, ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ v ∈ e), (G.lab e).card :=
        Finset.sum_le_sum fun v _ ↦ Finset.card_biUnion_le
    _ = ∑ v : V, ∑ e ∈ G.graph.edgeFinset, if v ∈ e then (G.lab e).card else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_filter]
    _ = ∑ e ∈ G.graph.edgeFinset, ∑ v : V, if v ∈ e then (G.lab e).card else 0 :=
        Finset.sum_comm
    _ = ∑ e ∈ G.graph.edgeFinset, 2 * (G.lab e).card := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        induction e using Sym2.ind with
        | _ u w =>
          have hne : u ≠ w := G.graph.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
          have hset : (Finset.univ.filter fun v : V ↦ v ∈ s(u, w)) = {u, w} := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
              Finset.mem_insert, Finset.mem_singleton]
          rw [hset, Finset.card_pair hne]
    _ = 2 * G.edgeLabelPairs := by
        rw [← Finset.mul_sum]; rfl

omit [LinearOrder V] in
/-- Any active-label graph (every label occurs on at least one edge) satisfies `|L| ≤ p`. -/
theorem EdgeLabeledGraph.card_labels_le_edgeLabelPairs (G : EdgeLabeledGraph V L)
    [DecidableRel G.graph.Adj] [Fintype L] [DecidableEq L]
    (hactive : ∀ ℓ : L, (G.edgesOfLabel ℓ).Nonempty) :
    Fintype.card L ≤ G.edgeLabelPairs := by
  have hsum : G.edgeLabelPairs = ∑ ℓ : L, (G.edgesOfLabel ℓ).card := by
    unfold edgeLabelPairs edgesOfLabel
    calc ∑ e ∈ G.graph.edgeFinset, (G.lab e).card
        = ∑ e ∈ G.graph.edgeFinset, ∑ ℓ : L, if ℓ ∈ G.lab e then 1 else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext ℓ; simp
      _ = ∑ ℓ : L, ∑ e ∈ G.graph.edgeFinset, if ℓ ∈ G.lab e then 1 else 0 := Finset.sum_comm
      _ = ∑ ℓ : L, (G.graph.edgeFinset.filter fun e ↦ ℓ ∈ G.lab e).card := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum]
  calc Fintype.card L = ∑ _ℓ : L, 1 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_one]
    _ ≤ ∑ ℓ : L, (G.edgesOfLabel ℓ).card :=
        Finset.sum_le_sum fun ℓ _ ↦ Finset.card_pos.mpr (hactive ℓ)

/-- Set of undirected edges represented by a `List (V × V)`. -/
@[expose] def edgeListSet {V : Type*} [DecidableEq V] (es : List (V × V)) : Finset (Sym2 V) :=
  (es.map fun p ↦ s(p.1, p.2)).toFinset

/-- `toFinset` representation of `edgeListSet`. -/
theorem edgeListSet_eq_toFinset {V : Type*} [DecidableEq V] (es : List (V × V)) :
    edgeListSet es = (es.map fun p ↦ s(p.1, p.2)).toFinset := rfl

/-- Membership characterization of `edgeListSet`. -/
theorem mem_edgeListSet {V : Type*} [DecidableEq V] {es : List (V × V)} {e : Sym2 V} :
    e ∈ edgeListSet es ↔ ∃ p ∈ es, s(p.1, p.2) = e := by
  simp only [edgeListSet, List.mem_toFinset, List.mem_map]

/-- `edgeListSet` of the empty list is `∅`. -/
@[simp] theorem edgeListSet_nil {V : Type*} [DecidableEq V] :
    edgeListSet ([] : List (V × V)) = ∅ := rfl

/-- `edgeListSet` of a cons list inserts the head edge. -/
@[simp] theorem edgeListSet_cons {V : Type*} [DecidableEq V] (p : V × V) (es : List (V × V)) :
    edgeListSet (p :: es) = insert s(p.1, p.2) (edgeListSet es) := by
  simp only [edgeListSet, List.map_cons, List.toFinset_cons]

end GraphHelpers

/-! ### Shared AVL-Tree Update Helper -/

section AVLHelpers

variable {L : Type*} [Fintype L] [LinearOrder L]

/-- Replace key `oldKey` with `newKey` in `t`, returning the updated tree and total AVL visits. -/
@[expose] def avlReplace (oldKey newKey : ScoreKey L) (t : AVLTree (ScoreKey L)) :
    AVLTree (ScoreKey L) × ℕ :=
  let t1 := AVLTree.erase oldKey t
  let v1 := AVLTree.eraseVisits oldKey t
  let t2 := AVLTree.insert newKey t1
  let v2 := AVLTree.searchVisits newKey t1
  (t2, v1 + v2 + 1)

/-- Contract of `avlReplace`: preserves `Valid`, replaces `oldKey` by `newKey`, and pays at most
`4 * Nat.log 2 (Fintype.card L + 1) + 1` visits whenever `(elements t).card ≤ Fintype.card L`. -/
theorem avlReplace_spec {oldKey newKey : ScoreKey L} {t : AVLTree (ScoreKey L)}
    (ht : t.Valid) (hcard : (AVLTree.elements t).card ≤ Fintype.card L) :
    let res := avlReplace oldKey newKey t
    res.1.Valid ∧
      AVLTree.elements res.1 = Insert.insert newKey ((AVLTree.elements t).erase oldKey) ∧
      res.2 ≤ 4 * Nat.log 2 (Fintype.card L + 1) + 1 := by
  dsimp only [avlReplace]
  have ht1 : (AVLTree.erase oldKey t).Valid := AVLTree.valid_erase ht oldKey
  have ht2 : (AVLTree.insert newKey (AVLTree.erase oldKey t)).Valid :=
    AVLTree.valid_insert ht1 newKey
  have hel1 : AVLTree.elements (AVLTree.erase oldKey t) = (AVLTree.elements t).erase oldKey :=
    AVLTree.elements_erase ht.ordered oldKey
  have hel2 : AVLTree.elements (AVLTree.insert newKey (AVLTree.erase oldKey t)) =
      Insert.insert newKey ((AVLTree.elements t).erase oldKey) := by
    rw [AVLTree.elements_insert, hel1]
  have hv1 : AVLTree.eraseVisits oldKey t ≤ 2 * Nat.log 2 (Fintype.card L + 1) := by
    calc AVLTree.eraseVisits oldKey t
        ≤ t.cachedHeight := AVLTree.eraseVisits_le_cachedHeight ht.heightConsistent oldKey
      _ ≤ 2 * Nat.log 2 ((AVLTree.elements t).card + 1) := ht.cachedHeight_le_two_mul_log
      _ ≤ 2 * Nat.log 2 (Fintype.card L + 1) :=
          Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hcard 1))
  have hv2 : AVLTree.searchVisits newKey (AVLTree.erase oldKey t) ≤
      2 * Nat.log 2 (Fintype.card L + 1) := by
    have hcard1 : (AVLTree.elements (AVLTree.erase oldKey t)).card ≤ Fintype.card L := by
      rw [hel1]; exact (Finset.card_erase_le).trans hcard
    calc AVLTree.searchVisits newKey (AVLTree.erase oldKey t)
        ≤ (AVLTree.erase oldKey t).cachedHeight :=
          AVLTree.searchVisits_le_cachedHeight ht1.heightConsistent newKey
      _ ≤ 2 * Nat.log 2 ((AVLTree.elements (AVLTree.erase oldKey t)).card + 1) :=
          ht1.cachedHeight_le_two_mul_log
      _ ≤ 2 * Nat.log 2 (Fintype.card L + 1) :=
          Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hcard1 1))
  exact ⟨ht2, hel2, by omega⟩

/-- Build an initial AVL tree by inserting keys for a list of distinct labels. -/
@[expose] def buildScoreTree (f : L → ℚ) : List L → AVLTree (ScoreKey L) × ℕ
  | [] => (.nil, 0)
  | ℓ :: ls =>
      let res := buildScoreTree f ls
      let k : ScoreKey L := ⟨f ℓ, ℓ⟩
      (AVLTree.insert k res.1, res.2 + AVLTree.searchVisits k res.1 + 1)

/-- Contract of `buildScoreTree`. -/
theorem buildScoreTree_spec (f : L → ℚ) (ls : List L) :
    let res := buildScoreTree f ls
    res.1.Valid ∧
      AVLTree.elements res.1 = ls.toFinset.image (fun ℓ ↦ (⟨f ℓ, ℓ⟩ : ScoreKey L)) ∧
      res.2 ≤ ls.length * (2 * Nat.log 2 (Fintype.card L + 1) + 1) := by
  induction ls with
  | nil => exact ⟨AVLTree.valid_nil, by simp [buildScoreTree], by simp [buildScoreTree]⟩
  | cons ℓ ls ih =>
    obtain ⟨hV, hEl, hVis⟩ := ih
    dsimp only [buildScoreTree]
    have hV' := AVLTree.valid_insert hV ⟨f ℓ, ℓ⟩
    have hEl' : AVLTree.elements (AVLTree.insert ⟨f ℓ, ℓ⟩ (buildScoreTree f ls).1) =
        (ℓ :: ls).toFinset.image (fun x ↦ (⟨f x, x⟩ : ScoreKey L)) := by
      rw [AVLTree.elements_insert, hEl, List.toFinset_cons, Finset.image_insert]
    have hcard : (AVLTree.elements (buildScoreTree f ls).1).card ≤ Fintype.card L := by
      rw [hEl]
      exact (Finset.card_image_le).trans (Finset.card_le_univ _)
    have hv : AVLTree.searchVisits ⟨f ℓ, ℓ⟩ (buildScoreTree f ls).1 ≤
        2 * Nat.log 2 (Fintype.card L + 1) := by
      calc AVLTree.searchVisits ⟨f ℓ, ℓ⟩ (buildScoreTree f ls).1
          ≤ (buildScoreTree f ls).1.cachedHeight :=
            AVLTree.searchVisits_le_cachedHeight hV.heightConsistent _
        _ ≤ 2 * Nat.log 2 ((AVLTree.elements (buildScoreTree f ls).1).card + 1) :=
            hV.cachedHeight_le_two_mul_log
        _ ≤ 2 * Nat.log 2 (Fintype.card L + 1) :=
            Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hcard 1))
    refine ⟨hV', hEl', ?_⟩
    simp only [List.length_cons]
    have hmul : (ls.length + 1) * (2 * Nat.log 2 (Fintype.card L + 1) + 1) =
        ls.length * (2 * Nat.log 2 (Fintype.card L + 1) + 1) +
          (2 * Nat.log 2 (Fintype.card L + 1) + 1) := Nat.succ_mul _ _
    omega

/-- `AVLTree.elements` image update when one label's score changes. -/
theorem image_scoreKey_update {L : Type*} [DecidableEq L] (remL : Finset L) (f g : L → ℚ) (ℓ : L)
    (hℓ : ℓ ∈ remL) (hother : ∀ k ∈ remL, k ≠ ℓ → g k = f k) :
    Insert.insert (⟨g ℓ, ℓ⟩ : ScoreKey L)
        ((remL.image fun k ↦ (⟨f k, k⟩ : ScoreKey L)).erase ⟨f ℓ, ℓ⟩) =
      remL.image fun k ↦ (⟨g k, k⟩ : ScoreKey L) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨hne, k, hk, rfl⟩)
    · exact ⟨ℓ, hℓ, rfl⟩
    · have hk_ne : k ≠ ℓ := fun heq ↦ hne (by subst heq; rfl)
      exact ⟨k, hk, by rw [hother k hk hk_ne]⟩
  · rintro ⟨k, hk, rfl⟩
    by_cases hkl : k = ℓ
    · subst hkl; exact Or.inl rfl
    · right
      refine ⟨fun heq ↦ hkl (congrArg ScoreKey.label heq), k, hk, ?_⟩
      rw [hother k hk hkl]

end AVLHelpers

/-! ### Rational Density Helpers -/

section RatHelpers

/-- Rational edge density `m / n` (0 when `n = 0`), matching `edgeDensity` on `ℝ`. -/
@[expose] def ratDensity (m n : ℕ) : ℚ :=
  if n = 0 then 0 else (m : ℚ) / (n : ℚ)

/-- Formula for `ratDensity m n`. -/
theorem ratDensity_eq_ite (m n : ℕ) :
    ratDensity m n = if n = 0 then 0 else (m : ℚ) / (n : ℚ) := rfl

/-- Rational `α`-density `m - α * n`, matching `edgeAlphaDensity` on `ℝ`. -/
@[expose] def ratAlphaDensity (α : ℚ) (m n : ℕ) : ℚ :=
  (m : ℚ) - α * (n : ℚ)

/-- Formula for `ratAlphaDensity α m n`. -/
theorem ratAlphaDensity_eq_sub (α : ℚ) (m n : ℕ) :
    ratAlphaDensity α m n = (m : ℚ) - α * (n : ℚ) := rfl

/-- `ratDensity` casts to `edgeDensity`. -/
theorem ratDensity_cast {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) :
    (ratDensity E.card (incidentVertices E).card : ℝ) = edgeDensity E := by
  rw [ratDensity_eq_ite, edgeDensity_eq_div]
  by_cases hE : E = ∅
  · subst hE; simp [incidentVertices_empty]
  · have hpos : 0 < (incidentVertices E).card :=
      card_incidentVertices_pos (Finset.nonempty_iff_ne_empty.mpr hE)
    simp [Nat.ne_of_gt hpos]

/-- `ratAlphaDensity` casts to `edgeAlphaDensity`. -/
theorem ratAlphaDensity_cast {V : Type*} [DecidableEq V] (α : ℚ) (E : Finset (Sym2 V)) :
    (ratAlphaDensity α E.card (incidentVertices E).card : ℝ) = edgeAlphaDensity E (α : ℝ) := by
  simp [ratAlphaDensity_eq_sub, edgeAlphaDensity_eq_sub]

end RatHelpers

/-! ### Conjunctive Greedy Engine (`GreedyAnd` and `GreedyAnd-α`) -/

section ConjunctiveGreedy

variable {V L : Type*} [Fintype V] [LinearOrder V] [Fintype L] [LinearOrder L]

/-- Execution state of the conjunctive greedy algorithms (`GreedyAnd`, `GreedyAnd-α`). -/
structure ConjState (V L : Type*) where
  /-- Current label prefix `A_i`. -/
  A : Finset L
  /-- Remaining candidate labels `L \ A_i`. -/
  remLabels : Finset L
  /-- Active edges still satisfying `A_i ⊆ lab(e)`. -/
  remEdges : List (V × V)
  /-- Number of remaining edges carrying label `ℓ`: `m_ℓ = |E_rem ∩ E(ℓ)|`. -/
  mCnt : L → ℕ
  /-- Number of vertices incident to `E_rem ∩ E(ℓ)`: `n_ℓ = |V(E_rem ∩ E(ℓ))|`. -/
  nCnt : L → ℕ
  /-- Incident-edge degree `r_{v,ℓ} = |{e ∈ E_rem ∩ E(ℓ) | v ∈ e}|`. -/
  rCnt : V → L → ℕ
  /-- Balanced AVL tree storing `ScoreKey`s for all `ℓ ∈ remLabels`. -/
  tree : AVLTree (ScoreKey L)
  /-- Best prefix seen among `A_0, ..., A_i`. -/
  bestA : Finset L
  /-- Objective value of `bestA`. -/
  bestScore : ℚ
  /-- Accumulated elementary work counter (initialization + counter updates + AVL visits). -/
  work : ℕ

/-- Inner-loop update of `ConjState` for a single `(edge, label)` deletion `(u, v, ℓ)`
(`main.tex:353-359, 362`). -/
@[expose] def conjDecrementLabel (scoreFn : ℕ → ℕ → ℚ) (u v : V)
    (st : ConjState V L) (ℓ : L) : ConjState V L :=
  let oldScore := scoreFn (st.mCnt ℓ) (st.nCnt ℓ)
  let m' := st.mCnt ℓ - 1
  let ru' := st.rCnt u ℓ - 1
  let rv' := st.rCnt v ℓ - 1
  let dn := (if st.rCnt u ℓ = 1 then 1 else 0) + (if st.rCnt v ℓ = 1 then 1 else 0)
  let n' := st.nCnt ℓ - dn
  let newScore := scoreFn m' n'
  let mCnt' := Function.update st.mCnt ℓ m'
  let nCnt' := Function.update st.nCnt ℓ n'
  let rCnt' := fun w k ↦
    if k = ℓ then (if w = u then ru' else if w = v then rv' else st.rCnt w k)
    else st.rCnt w k
  if ℓ ∈ st.remLabels then
    let upd := avlReplace ⟨oldScore, ℓ⟩ ⟨newScore, ℓ⟩ st.tree
    { st with mCnt := mCnt', nCnt := nCnt', rCnt := rCnt', tree := upd.1,
              work := st.work + upd.2 + 1 }
  else
    { st with mCnt := mCnt', nCnt := nCnt', rCnt := rCnt', work := st.work + 1 }

/-- Process all labels of one deleted edge `(u, v)` (`main.tex:353-360`). -/
@[expose] def conjDeleteEdge (G : EdgeLabeledGraph V L) (scoreFn : ℕ → ℕ → ℚ)
    (st : ConjState V L) (e : V × V) : ConjState V L :=
  let ls := (G.lab s(e.1, e.2)).sort (· ≤ ·)
  let st' := ls.foldl (conjDecrementLabel scoreFn e.1 e.2) st
  { st' with work := st'.work + 1 }

/-- One iteration of the conjunctive greedy loop (`main.tex:349-364`). -/
@[expose] def conjStep (G : EdgeLabeledGraph V L) (scoreFn : ℕ → ℕ → ℚ)
    (st : ConjState V L) : ConjState V L :=
  let minVis := AVLTree.minimumVisits st.tree
  match AVLTree.minimum st.tree with
  | none => { st with work := st.work + minVis + 1 }
  | some bestKey =>
      let k := bestKey.label
      let eraseVis := AVLTree.eraseVisits bestKey st.tree
      let t1 := AVLTree.erase bestKey st.tree
      let A' := insert k st.A
      let remL' := st.remLabels.erase k
      let surv := st.remEdges.filter fun e ↦ decide (k ∈ G.lab s(e.1, e.2))
      let del := st.remEdges.filter fun e ↦ decide (k ∉ G.lab s(e.1, e.2))
      let st0 : ConjState V L :=
        { st with
            A := A', remLabels := remL', remEdges := surv, tree := t1,
            bestA := if st.bestScore < bestKey.score then A' else st.bestA,
            bestScore := max st.bestScore bestKey.score,
            work := st.work + minVis + eraseVis + surv.length + 1 }
      del.foldl (conjDeleteEdge G scoreFn) st0

/-- Initial state of `GreedyAnd` / `GreedyAnd-α` (`main.tex:344-348`). -/
@[expose] def conjInit (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (scoreFn : ℕ → ℕ → ℚ) : ConjState V L :=
  let edges := G.sortedEdges
  let mCnt : L → ℕ := fun ℓ ↦ (G.edgesOfLabel ℓ).card
  let nCnt : L → ℕ := fun ℓ ↦ (G.verticesOfLabel ℓ).card
  let rCnt : V → L → ℕ := fun v ℓ ↦ ((G.edgesOfLabel ℓ).filter fun e ↦ v ∈ e).card
  let allL := (Finset.univ : Finset L).sort (· ≤ ·)
  let initTree := buildScoreTree (fun ℓ ↦ scoreFn (mCnt ℓ) (nCnt ℓ)) allL
  let s0 := scoreFn G.graph.edgeFinset.card (incidentVertices G.graph.edgeFinset).card
  { A := ∅, remLabels := Finset.univ, remEdges := edges,
    mCnt := mCnt, nCnt := nCnt, rCnt := rCnt, tree := initTree.1,
    bestA := ∅, bestScore := s0,
    work := Fintype.card V + edges.length + Fintype.card L + initTree.2 }

/-- Run `steps` iterations of `conjStep`. -/
@[expose] def conjLoop (G : EdgeLabeledGraph V L) (scoreFn : ℕ → ℕ → ℚ) :
    ℕ → ConjState V L → ConjState V L
  | 0, st => st
  | n + 1, st => conjLoop G scoreFn n (conjStep G scoreFn st)

/-- Complete execution of the conjunctive greedy engine for `|L|` steps. -/
@[expose] def conjRun (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (scoreFn : ℕ → ℕ → ℚ) : ConjState V L :=
  conjLoop G scoreFn (Fintype.card L) (conjInit G scoreFn)

/-- **Algorithm 1 (`GreedyAnd`, `main.tex:341-366`)**: executable conjunctive greedy search for
`LD` returning the best prefix label set `A_i` and its total work count. -/
@[expose] def greedyAnd (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] :
    Finset L × ℕ :=
  let st := conjRun G ratDensity
  (st.bestA, st.work)

/-- **Algorithm 3a (`GreedyAnd-α`, `main.tex:611`)**: executable conjunctive greedy search for
`LD-α` returning the best prefix label set `A_i` and its total work count. -/
@[expose] def greedyAndAlpha (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (α : ℚ) : Finset L × ℕ :=
  let st := conjRun G (ratAlphaDensity α)
  (st.bestA, st.work)

/-! ### Invariants and Verification of `GreedyAnd` and `GreedyAnd-α` -/

/-- Micro-step invariant for `ConjState` during edge deletion: counters match the active edge set
`E_act` (which shrinks one edge at a time from `E_old` to `E_new`). -/
private def ConjMicroInv (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (scoreFn : ℕ → ℕ → ℚ) (E_act : Finset (Sym2 V)) (st : ConjState V L) : Prop :=
  E_act ⊆ G.graph.edgeFinset ∧
  (∀ ℓ, st.mCnt ℓ = (E_act.filter fun e ↦ ℓ ∈ G.lab e).card) ∧
  (∀ v ℓ, st.rCnt v ℓ = (E_act.filter fun e ↦ ℓ ∈ G.lab e ∧ v ∈ e).card) ∧
  (∀ ℓ, st.nCnt ℓ = (incidentVertices (E_act.filter fun e ↦ ℓ ∈ G.lab e)).card) ∧
  st.tree.Valid ∧
  AVLTree.elements st.tree =
    st.remLabels.image (fun ℓ ↦ (⟨scoreFn (st.mCnt ℓ) (st.nCnt ℓ), ℓ⟩ : ScoreKey L))

/-- Outer-loop invariant for `ConjState`: `remEdges` equals `E_AND(A)`, counters & AVL tree match
`E_AND(A)`, `bestScore` equals the score of `bestA` and dominates `A` and `∅`, and `work` obeys
the exact accounting bound. -/
private def ConjInv (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (scoreFn : ℕ → ℕ → ℚ) (st : ConjState V L) : Prop :=
  let logL := Nat.log 2 (Fintype.card L + 1)
  st.remLabels = Finset.univ \ st.A ∧
  (∀ p ∈ st.remEdges, p.1 < p.2 ∧ G.graph.Adj p.1 p.2) ∧
  (st.remEdges.map fun p ↦ s(p.1, p.2)).Nodup ∧
  edgeListSet st.remEdges = G.inducedEdges indAnd st.A ∧
  ConjMicroInv G scoreFn (G.inducedEdges indAnd st.A) st ∧
  st.bestScore = scoreFn (G.inducedEdges indAnd st.bestA).card
    (G.inducedVertices indAnd st.bestA).card ∧
  scoreFn (G.inducedEdges indAnd ∅).card (G.inducedVertices indAnd ∅).card ≤ st.bestScore ∧
  scoreFn (G.inducedEdges indAnd st.A).card (G.inducedVertices indAnd st.A).card ≤ st.bestScore ∧
  st.work ≤ Fintype.card V + G.graph.edgeFinset.card +
    Fintype.card L * (2 * logL + 2) +
    (4 * logL + 3) * st.A.card +
    (∑ k ∈ st.A, (G.edgesOfLabel k).card) +
    (G.graph.edgeFinset \ G.inducedEdges indAnd st.A).card +
    (4 * logL + 2) * (∑ e ∈ (G.graph.edgeFinset \ G.inducedEdges indAnd st.A), (G.lab e).card)

/-- Deleting one edge `e = (u, v)` from `E_act` updates `ConjMicroInv` cleanly via
`conjDeleteEdge` and charges at most `(4 * logL + 2) * |(G.lab s(u, v))| + 1` work. -/
private lemma conjDeleteEdge_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (scoreFn : ℕ → ℕ → ℚ) {E_act : Finset (Sym2 V)} {st : ConjState V L}
    (hinv : ConjMicroInv G scoreFn E_act st) {p : V × V}
    (hp_lt : p.1 < p.2) (hp_mem : s(p.1, p.2) ∈ E_act) :
    let st' := conjDeleteEdge G scoreFn st p
    st'.A = st.A ∧ st'.remLabels = st.remLabels ∧ st'.remEdges = st.remEdges ∧
      st'.bestA = st.bestA ∧ st'.bestScore = st.bestScore ∧
      ConjMicroInv G scoreFn (E_act.erase s(p.1, p.2)) st' ∧
      st'.work ≤ st.work +
        (4 * Nat.log 2 (Fintype.card L + 1) + 2) * (G.lab s(p.1, p.2)).card + 1 := by
  set u := p.1
  set v := p.2
  have huv : u ≠ v := ne_of_lt hp_lt
  set E' := E_act.erase s(u, v)
  have hfold : ∀ (ls : List L) (done : Finset L) (cur : ConjState V L),
      ls.Nodup →
      (∀ ℓ ∈ ls, ℓ ∈ G.lab s(u, v)) →
      (∀ ℓ ∈ ls, ℓ ∉ done) →
      cur.A = st.A → cur.remLabels = st.remLabels → cur.remEdges = st.remEdges →
      cur.bestA = st.bestA → cur.bestScore = st.bestScore →
      (∀ ℓ, cur.mCnt ℓ = ((if ℓ ∈ done then E' else E_act).filter fun e ↦ ℓ ∈ G.lab e).card) →
      (∀ w ℓ, cur.rCnt w ℓ =
        ((if ℓ ∈ done then E' else E_act).filter fun e ↦ ℓ ∈ G.lab e ∧ w ∈ e).card) →
      (∀ ℓ, cur.nCnt ℓ =
        (incidentVertices ((if ℓ ∈ done then E' else E_act).filter fun e ↦ ℓ ∈ G.lab e)).card) →
      cur.tree.Valid →
      AVLTree.elements cur.tree =
        cur.remLabels.image (fun ℓ ↦ (⟨scoreFn (cur.mCnt ℓ) (cur.nCnt ℓ), ℓ⟩ : ScoreKey L)) →
      let res := ls.foldl (conjDecrementLabel scoreFn u v) cur
      res.A = st.A ∧ res.remLabels = st.remLabels ∧ res.remEdges = st.remEdges ∧
        res.bestA = st.bestA ∧ res.bestScore = st.bestScore ∧
        (∀ ℓ, res.mCnt ℓ =
          ((if ℓ ∈ done ∪ ls.toFinset then E' else E_act).filter fun e ↦ ℓ ∈ G.lab e).card) ∧
        (∀ w ℓ, res.rCnt w ℓ =
          ((if ℓ ∈ done ∪ ls.toFinset then E' else E_act).filter
            fun e ↦ ℓ ∈ G.lab e ∧ w ∈ e).card) ∧
        (∀ ℓ, res.nCnt ℓ =
          (incidentVertices ((if ℓ ∈ done ∪ ls.toFinset then E' else E_act).filter
            fun e ↦ ℓ ∈ G.lab e)).card) ∧
        res.tree.Valid ∧
        AVLTree.elements res.tree =
          res.remLabels.image (fun ℓ ↦ (⟨scoreFn (res.mCnt ℓ) (res.nCnt ℓ), ℓ⟩ : ScoreKey L)) ∧
        res.work ≤ cur.work + (4 * Nat.log 2 (Fintype.card L + 1) + 2) * ls.length := by
    intro ls
    induction ls with
    | nil =>
      intro done cur _ _ _ hA hR hE hBA hBS hm hr hn hV hEl
      dsimp only [List.foldl_nil]
      refine ⟨hA, hR, hE, hBA, hBS, ?_, ?_, ?_, hV, hEl, by simp⟩
      · intro ℓ; simpa using hm ℓ
      · intro w ℓ; simpa using hr w ℓ
      · intro ℓ; simpa using hn ℓ
    | cons ℓ rest ih =>
      intro done cur hnd hlab hnot hA hR hE hBA hBS hm hr hn hV hEl
      obtain ⟨hℓ_not_rest, hnd_rest⟩ := List.nodup_cons.mp hnd
      have hℓ_lab : ℓ ∈ G.lab s(u, v) := hlab ℓ (List.mem_cons_self ..)
      have hℓ_not_done : ℓ ∉ done := hnot ℓ (List.mem_cons_self ..)
      have hm_ℓ_eq : cur.mCnt ℓ - 1 = (E'.filter fun e ↦ ℓ ∈ G.lab e).card := by
        have hmℓ := hm ℓ
        simp only [hℓ_not_done, ↓reduceIte] at hmℓ
        have hfilt : E'.filter (fun e ↦ ℓ ∈ G.lab e) =
            (E_act.filter fun e ↦ ℓ ∈ G.lab e).erase s(u, v) := by
          ext e; simp [E', Finset.mem_erase, Finset.mem_filter]; tauto
        rw [hmℓ, hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp_mem, hℓ_lab⟩)]
      have hr_w_eq : ∀ w : V,
          (if w = u then cur.rCnt u ℓ - 1 else if w = v then cur.rCnt v ℓ - 1 else cur.rCnt w ℓ) =
            (E'.filter fun e ↦ ℓ ∈ G.lab e ∧ w ∈ e).card := by
        intro w
        have hfilt : E'.filter (fun e ↦ ℓ ∈ G.lab e ∧ w ∈ e) =
            (E_act.filter fun e ↦ ℓ ∈ G.lab e ∧ w ∈ e).erase s(u, v) := by
          ext e; simp [E', Finset.mem_erase, Finset.mem_filter]; tauto
        rw [hfilt]
        by_cases hwu : w = u
        · subst hwu
          have hru := hr u ℓ; simp only [hℓ_not_done, ↓reduceIte] at hru
          simp only [↓reduceIte]
          rw [hru, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp_mem, hℓ_lab, by simp⟩)]
        · by_cases hwv : w = v
          · subst hwv
            have hrv := hr v ℓ; simp only [hℓ_not_done, ↓reduceIte] at hrv
            simp only [hwu, ↓reduceIte]
            rw [hrv, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp_mem, hℓ_lab, by simp⟩)]
          · have hrw := hr w ℓ; simp only [hℓ_not_done, ↓reduceIte] at hrw
            simp only [hwu, hwv, ↓reduceIte]
            rw [hrw, Finset.erase_eq_of_notMem
              (by simp [Finset.mem_filter, Sym2.mem_iff, hwu, hwv])]
      have hn_ℓ_eq : cur.nCnt ℓ -
          ((if cur.rCnt u ℓ = 1 then 1 else 0) + (if cur.rCnt v ℓ = 1 then 1 else 0)) =
            (incidentVertices (E'.filter fun e ↦ ℓ ∈ G.lab e)).card := by
        set V_old := incidentVertices (E_act.filter fun e ↦ ℓ ∈ G.lab e)
        set V_new := incidentVertices (E'.filter fun e ↦ ℓ ∈ G.lab e)
        have hV_sub : V_new ⊆ V_old :=
          incidentVertices_mono (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
        have hV_mem_old : ∀ w, w ∈ V_old ↔ 0 < cur.rCnt w ℓ := fun w ↦ by
          have hrw := hr w ℓ; simp only [hℓ_not_done, ↓reduceIte] at hrw
          rw [hrw, Finset.card_pos]
          simp only [V_old, mem_incidentVertices, Finset.Nonempty, Finset.mem_filter]
          exact ⟨fun ⟨e, ⟨he, hℓe⟩, hwe⟩ ↦ ⟨e, he, hℓe, hwe⟩,
            fun ⟨e, he, hℓe, hwe⟩ ↦ ⟨e, ⟨he, hℓe⟩, hwe⟩⟩
        have hV_mem_new : ∀ w, w ∈ V_new ↔
            0 < (if w = u then cur.rCnt u ℓ - 1
                 else if w = v then cur.rCnt v ℓ - 1 else cur.rCnt w ℓ) := fun w ↦ by
          rw [hr_w_eq w, Finset.card_pos]
          simp only [V_new, mem_incidentVertices, Finset.Nonempty, Finset.mem_filter]
          exact ⟨fun ⟨e, ⟨he, hℓe⟩, hwe⟩ ↦ ⟨e, he, hℓe, hwe⟩,
            fun ⟨e, he, hℓe, hwe⟩ ↦ ⟨e, ⟨he, hℓe⟩, hwe⟩⟩
        have hu_old : u ∈ V_old := by
          rw [hV_mem_old]
          have hru := hr u ℓ; simp only [hℓ_not_done, ↓reduceIte] at hru; rw [hru]
          exact Finset.card_pos.mpr ⟨s(u, v), Finset.mem_filter.mpr ⟨hp_mem, hℓ_lab, by simp⟩⟩
        have hv_old : v ∈ V_old := by
          rw [hV_mem_old]
          have hrv := hr v ℓ; simp only [hℓ_not_done, ↓reduceIte] at hrv; rw [hrv]
          exact Finset.card_pos.mpr ⟨s(u, v), Finset.mem_filter.mpr ⟨hp_mem, hℓ_lab, by simp⟩⟩
        have hu_pos : 0 < cur.rCnt u ℓ := (hV_mem_old u).mp hu_old
        have hv_pos : 0 < cur.rCnt v ℓ := (hV_mem_old v).mp hv_old
        have hdiff_card : (V_old \ V_new).card =
            (if cur.rCnt u ℓ = 1 then 1 else 0) + (if cur.rCnt v ℓ = 1 then 1 else 0) := by
          have hsub_pair : V_old \ V_new =
              ({u, v} : Finset V).filter (fun w ↦ cur.rCnt w ℓ = 1) := by
            ext w
            simp only [Finset.mem_sdiff, hV_mem_old, hV_mem_new, Finset.mem_filter,
              Finset.mem_insert, Finset.mem_singleton]
            by_cases hwu : w = u
            · subst hwu; simp only [↓reduceIte, true_or, true_and]; omega
            · by_cases hwv : w = v
              · subst hwv; simp only [hwu, ↓reduceIte, or_true, true_and]; omega
              · simp only [hwu, hwv, ↓reduceIte, or_self, false_and]; tauto
          rw [hsub_pair, Finset.filter_insert, Finset.filter_singleton]
          split_ifs with h1 h2
          · rw [Finset.card_pair huv]
          · simp
          · simp
          · simp
        have hcard_eq : (V_old \ V_new).card + V_new.card = V_old.card :=
          Finset.card_sdiff_add_card_eq_card hV_sub
        have hnℓ := hn ℓ; simp only [hℓ_not_done, ↓reduceIte] at hnℓ
        change cur.nCnt ℓ - _ = V_new.card
        change cur.nCnt ℓ = V_old.card at hnℓ
        omega
      let cur1 := conjDecrementLabel scoreFn u v cur ℓ
      have hcur1_A : cur1.A = st.A := by
        by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, conjDecrementLabel, hmem, ↓reduceIte] <;> exact hA
      have hcur1_R : cur1.remLabels = st.remLabels := by
        by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, conjDecrementLabel, hmem, ↓reduceIte] <;> exact hR
      have hcur1_E : cur1.remEdges = st.remEdges := by
        by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, conjDecrementLabel, hmem, ↓reduceIte] <;> exact hE
      have hcur1_BA : cur1.bestA = st.bestA := by
        by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, conjDecrementLabel, hmem, ↓reduceIte] <;> exact hBA
      have hcur1_BS : cur1.bestScore = st.bestScore := by
        by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, conjDecrementLabel, hmem, ↓reduceIte] <;> exact hBS
      have hcur1_m : ∀ k, cur1.mCnt k =
          ((if k ∈ insert ℓ done then E' else E_act).filter fun e ↦ k ∈ G.lab e).card := by
        intro k
        have hupd : cur1.mCnt k = Function.update cur.mCnt ℓ (cur.mCnt ℓ - 1) k := by
          by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, conjDecrementLabel, hmem, ↓reduceIte]
        rw [hupd]
        by_cases hkℓ : k = ℓ
        · subst hkℓ; simp [hm_ℓ_eq]
        · have hmem_k : (k ∈ insert ℓ done) ↔ (k ∈ done) := by simp [hkℓ]
          simp only [Function.update_of_ne hkℓ, hmem_k]
          exact hm k
      have hcur1_r : ∀ w k, cur1.rCnt w k =
          ((if k ∈ insert ℓ done then E' else E_act).filter
            fun e ↦ k ∈ G.lab e ∧ w ∈ e).card := by
        intro w k
        have hupd : cur1.rCnt w k =
            (if k = ℓ then (if w = u then cur.rCnt u ℓ - 1
              else if w = v then cur.rCnt v ℓ - 1 else cur.rCnt w ℓ)
            else cur.rCnt w k) := by
          by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, conjDecrementLabel, hmem, ↓reduceIte] <;>
            by_cases hk : k = ℓ <;> simp [hk]
        rw [hupd]
        by_cases hkℓ : k = ℓ
        · subst hkℓ; simp [hr_w_eq w]
        · have hmem_k : (k ∈ insert ℓ done) ↔ (k ∈ done) := by simp [hkℓ]
          simp only [hkℓ, ↓reduceIte, hmem_k]
          exact hr w k
      have hcur1_n : ∀ k, cur1.nCnt k =
          (incidentVertices ((if k ∈ insert ℓ done then E' else E_act).filter
            fun e ↦ k ∈ G.lab e)).card := by
        intro k
        have hupd : cur1.nCnt k = Function.update cur.nCnt ℓ
            (cur.nCnt ℓ - ((if cur.rCnt u ℓ = 1 then 1 else 0) +
              (if cur.rCnt v ℓ = 1 then 1 else 0))) k := by
          by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, conjDecrementLabel, hmem, ↓reduceIte]
        rw [hupd]
        by_cases hkℓ : k = ℓ
        · subst hkℓ; simp [hn_ℓ_eq]
        · have hmem_k : (k ∈ insert ℓ done) ↔ (k ∈ done) := by simp [hkℓ]
          simp only [Function.update_of_ne hkℓ, hmem_k]
          exact hn k
      have hcur1_tree : cur1.tree.Valid ∧
          AVLTree.elements cur1.tree =
            cur1.remLabels.image (fun k ↦ (⟨scoreFn (cur1.mCnt k) (cur1.nCnt k), k⟩ : ScoreKey L)) ∧
          cur1.work ≤ cur.work + (4 * Nat.log 2 (Fintype.card L + 1) + 2) := by
        by_cases hmem : ℓ ∈ cur.remLabels
        · simp only [cur1, conjDecrementLabel, hmem, ↓reduceIte]
          have hcard : (AVLTree.elements cur.tree).card ≤ Fintype.card L := by
            rw [hEl]; exact (Finset.card_image_le).trans (Finset.card_le_univ _)
          obtain ⟨hV', hEl', hVis'⟩ := avlReplace_spec hV hcard
          refine ⟨hV', ?_, by omega⟩
          rw [hEl', hEl]
          have hupd_eq := image_scoreKey_update cur.remLabels
            (fun k ↦ scoreFn (cur.mCnt k) (cur.nCnt k))
            (fun k ↦ scoreFn (Function.update cur.mCnt ℓ (cur.mCnt ℓ - 1) k)
              (Function.update cur.nCnt ℓ (cur.nCnt ℓ -
                ((if cur.rCnt u ℓ = 1 then 1 else 0) +
                 (if cur.rCnt v ℓ = 1 then 1 else 0))) k))
            ℓ hmem (fun k _ hne ↦ by simp [Function.update_of_ne hne])
          simpa only [Function.update_self] using hupd_eq
        · simp only [cur1, conjDecrementLabel, hmem, ↓reduceIte]
          refine ⟨hV, ?_, by omega⟩
          rw [hEl]
          refine Finset.image_congr fun k hk ↦ ?_
          have hne : k ≠ ℓ := fun heq ↦ hmem (heq ▸ hk)
          simp [Function.update_of_ne hne]
      have hrec := ih (insert ℓ done) cur1 hnd_rest
        (fun x hx ↦ hlab x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ by
          rw [Finset.mem_insert, not_or]
          exact ⟨fun heq ↦ hℓ_not_rest (heq ▸ hx), hnot x (List.mem_cons_of_mem _ hx)⟩)
        hcur1_A hcur1_R hcur1_E hcur1_BA hcur1_BS hcur1_m hcur1_r hcur1_n
        hcur1_tree.1 hcur1_tree.2.1
      have hunion : insert ℓ done ∪ rest.toFinset = done ∪ (ℓ :: rest).toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
      rw [hunion] at hrec
      obtain ⟨r1, r2, r3, r4, r5, rm, rr, rn, rV, rEl, rW⟩ := hrec
      refine ⟨r1, r2, r3, r4, r5, rm, rr, rn, rV, rEl, ?_⟩
      simp only [List.foldl_cons, List.length_cons]
      have hmul : (4 * Nat.log 2 (Fintype.card L + 1) + 2) * (rest.length + 1) =
          (4 * Nat.log 2 (Fintype.card L + 1) + 2) * rest.length +
            (4 * Nat.log 2 (Fintype.card L + 1) + 2) := Nat.mul_succ _ _
      have := hcur1_tree.2.2
      change (rest.foldl (conjDecrementLabel scoreFn u v) cur1).work ≤ _
      omega
  have hmain := hfold ((G.lab s(u, v)).sort (· ≤ ·)) ∅ st
    (Finset.sort_nodup _ _)
    (fun ℓ hℓ ↦ (Finset.mem_sort _).mp hℓ)
    (fun _ _ ↦ Finset.notMem_empty _)
    rfl rfl rfl rfl rfl
    (fun ℓ ↦ by simpa using hinv.2.1 ℓ)
    (fun w ℓ ↦ by simpa using hinv.2.2.1 w ℓ)
    (fun ℓ ↦ by simpa using hinv.2.2.2.1 ℓ)
    hinv.2.2.2.2.1 hinv.2.2.2.2.2
  obtain ⟨rA, rR, rE, rBA, rBS, rm, rr, rn, rV, rEl, rW⟩ := hmain
  have htoFin : ∅ ∪ ((G.lab s(u, v)).sort (· ≤ ·)).toFinset = G.lab s(u, v) := by
    rw [Finset.empty_union, Finset.sort_toFinset]
  rw [htoFin] at rm rr rn
  have hlen : ((G.lab s(u, v)).sort (· ≤ ·)).length = (G.lab s(u, v)).card := Finset.length_sort _
  rw [hlen] at rW
  dsimp only [conjDeleteEdge]
  refine ⟨rA, rR, rE, rBA, rBS, ⟨(Finset.erase_subset _ _).trans hinv.1, ?_, ?_, ?_, rV, rEl⟩, ?_⟩
  · intro ℓ
    rw [rm ℓ]
    split_ifs with hℓ
    · rfl
    · congr 1; ext e; simp only [E', Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨he, hℓe⟩ ↦ ⟨⟨fun hEq ↦ hℓ (hEq ▸ hℓe), he⟩, hℓe⟩, fun ⟨⟨_, he⟩, hℓe⟩ ↦ ⟨he, hℓe⟩⟩
  · intro w ℓ
    rw [rr w ℓ]
    split_ifs with hℓ
    · rfl
    · congr 1; ext e; simp only [E', Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨he, hℓe, hwe⟩ ↦ ⟨⟨fun hEq ↦ hℓ (hEq ▸ hℓe), he⟩, hℓe, hwe⟩,
        fun ⟨⟨_, he⟩, hℓe, hwe⟩ ↦ ⟨he, hℓe, hwe⟩⟩
  · intro ℓ
    rw [rn ℓ]
    split_ifs with hℓ
    · rfl
    · congr 2; ext e; simp only [E', Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨he, hℓe⟩ ↦ ⟨⟨fun hEq ↦ hℓ (hEq ▸ hℓe), he⟩, hℓe⟩, fun ⟨⟨_, he⟩, hℓe⟩ ↦ ⟨he, hℓe⟩⟩
  · change (((G.lab s(u, v)).sort (· ≤ ·)).foldl (conjDecrementLabel scoreFn u v) st).work + 1 ≤ _
    omega

/-- Initial state `conjInit` satisfies `ConjInv`. -/
private lemma conjInit_inv (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (scoreFn : ℕ → ℕ → ℚ) :
    ConjInv G scoreFn (conjInit G scoreFn) := by
  unfold ConjInv conjInit
  dsimp only
  obtain ⟨hV, hEl, hVis⟩ := buildScoreTree_spec
    (fun ℓ ↦ scoreFn (G.edgesOfLabel ℓ).card (G.verticesOfLabel ℓ).card)
    ((Finset.univ : Finset L).sort (· ≤ ·))
  have hLlen : ((Finset.univ : Finset L).sort (· ≤ ·)).length = Fintype.card L := by
    rw [Finset.length_sort, Finset.card_univ]
  rw [hLlen] at hVis
  have hEeq : edgeListSet G.sortedEdges = G.inducedEdges indAnd ∅ := by
    unfold edgeListSet
    rw [G.toFinset_map_mk_sortedEdges, EdgeLabeledGraph.inducedEdges_indAnd_empty]
  refine ⟨by simp, fun p hp ↦ G.mem_sortedEdges_iff.mp hp, G.nodup_map_mk_sortedEdges, hEeq,
    ⟨G.inducedEdges_subset _ _,
     fun ℓ ↦ by simp [EdgeLabeledGraph.edgesOfLabel_eq_filter],
     fun v ℓ ↦ by simp [EdgeLabeledGraph.edgesOfLabel_eq_filter, Finset.filter_filter],
     fun ℓ ↦ by simp [EdgeLabeledGraph.verticesOfLabel_eq_incidentVertices,
       EdgeLabeledGraph.edgesOfLabel_eq_filter],
     hV, by simpa [Finset.sort_toFinset] using hEl⟩,
    by simp [EdgeLabeledGraph.inducedVertices_eq_incidentVertices,
      EdgeLabeledGraph.inducedEdges_indAnd_empty],
    by simp [EdgeLabeledGraph.inducedVertices_eq_incidentVertices,
      EdgeLabeledGraph.inducedEdges_indAnd_empty],
    by simp [EdgeLabeledGraph.inducedVertices_eq_incidentVertices,
      EdgeLabeledGraph.inducedEdges_indAnd_empty], ?_⟩
  rw [G.length_sortedEdges]
  simp only [Finset.card_empty, mul_zero, Finset.sum_empty,
    EdgeLabeledGraph.inducedEdges_indAnd_empty, Finset.sdiff_self, add_zero]
  have hmul : Fintype.card L * (2 * Nat.log 2 (Fintype.card L + 1) + 2) =
      Fintype.card L + Fintype.card L * (2 * Nat.log 2 (Fintype.card L + 1) + 1) := by ring
  omega

/-- Each step `conjStep` preserves `ConjInv`, strictly shrinks `remLabels` (when nonempty), and
selects a label `k ∈ st.remLabels` maximizing `scoreFn |E_AND(insert k A)| |V_AND(insert k A)|`! -/
private lemma conjStep_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (scoreFn : ℕ → ℕ → ℚ) {st : ConjState V L} (hinv : ConjInv G scoreFn st)
    (hne : st.remLabels.Nonempty) :
    let st' := conjStep G scoreFn st
    ConjInv G scoreFn st' ∧
      st'.remLabels.card + 1 = st.remLabels.card ∧
      ∃ k ∈ st.remLabels,
        st'.A = insert k st.A ∧
        ∀ ℓ ∈ st.remLabels,
          scoreFn (G.inducedEdges indAnd (insert ℓ st.A)).card
            (G.inducedVertices indAnd (insert ℓ st.A)).card ≤
          scoreFn (G.inducedEdges indAnd (insert k st.A)).card
            (G.inducedVertices indAnd (insert k st.A)).card := by
  obtain ⟨hremL, hEdgesAdj, hEdgesNd, hEdgesEq, hMicro, hBestEq, hBest0, hBestA, hWork⟩ := hinv
  have hmin := AVLTree.minimum_spec hMicro.2.2.2.2.1.ordered
  cases hmin_eq : AVLTree.minimum st.tree with
  | none =>
    rw [hmin_eq] at hmin
    exfalso
    obtain ⟨ℓ₀, hℓ₀⟩ := hne
    have : (⟨scoreFn (st.mCnt ℓ₀) (st.nCnt ℓ₀), ℓ₀⟩ : ScoreKey L) ∈ AVLTree.elements st.tree := by
      rw [hMicro.2.2.2.2.2]; exact Finset.mem_image_of_mem _ hℓ₀
    rw [hmin] at this; exact Finset.notMem_empty _ this
  | some bestKey =>
    rw [hmin_eq] at hmin
    obtain ⟨hmem_t, hle_t⟩ := hmin
    rw [hMicro.2.2.2.2.2] at hmem_t
    obtain ⟨k, hk_rem, hk_key⟩ := Finset.mem_image.mp hmem_t
    have hk_label : bestKey.label = k := by rw [← hk_key]
    have hk_score : bestKey.score = scoreFn (st.mCnt k) (st.nCnt k) := by rw [← hk_key]
    have hk_notA : k ∉ st.A := by
      rw [hremL] at hk_rem; exact (Finset.mem_sdiff.mp hk_rem).2
    -- Helper relating `E_AND(A).filter (ℓ ∈ lab ·)` to `E_AND(insert ℓ A)`:
    have hfilt_and : ∀ ℓ : L,
        (G.inducedEdges indAnd st.A).filter (fun e ↦ ℓ ∈ G.lab e) =
          G.inducedEdges indAnd (insert ℓ st.A) := fun ℓ ↦ by
      ext e
      simp only [EdgeLabeledGraph.mem_inducedEdges, Finset.mem_filter, indAnd_eq_true_iff,
        Finset.insert_subset_iff]
      tauto
    have hcnt_and : ∀ ℓ : L,
        st.mCnt ℓ = (G.inducedEdges indAnd (insert ℓ st.A)).card ∧
        st.nCnt ℓ = (G.inducedVertices indAnd (insert ℓ st.A)).card := fun ℓ ↦
      ⟨by rw [hMicro.2.1 ℓ, hfilt_and ℓ],
       by rw [hMicro.2.2.2.1 ℓ, hfilt_and ℓ]; rfl⟩
    -- Greedy optimality of `k`:
    have hgreedy : ∀ ℓ ∈ st.remLabels,
        scoreFn (G.inducedEdges indAnd (insert ℓ st.A)).card
          (G.inducedVertices indAnd (insert ℓ st.A)).card ≤
        scoreFn (G.inducedEdges indAnd (insert k st.A)).card
          (G.inducedVertices indAnd (insert k st.A)).card := by
      intro ℓ hℓ
      have hℓ_in :
          (⟨scoreFn (st.mCnt ℓ) (st.nCnt ℓ), ℓ⟩ : ScoreKey L) ∈ AVLTree.elements st.tree := by
        rw [hMicro.2.2.2.2.2]; exact Finset.mem_image_of_mem _ hℓ
      have hle := ScoreKey.score_ge_of_le (hle_t _ hℓ_in)
      rw [hk_score] at hle
      rwa [(hcnt_and ℓ).1, (hcnt_and ℓ).2, (hcnt_and k).1, (hcnt_and k).2] at hle
    -- Partition `st.remEdges` into `surv` and `del`:
    set surv := st.remEdges.filter fun e ↦ decide (k ∈ G.lab s(e.1, e.2))
    set del := st.remEdges.filter fun e ↦ decide (k ∉ G.lab s(e.1, e.2))
    have hsurv_nd : (surv.map fun p ↦ s(p.1, p.2)).Nodup :=
      hEdgesNd.sublist (List.Sublist.map _ (List.filter_sublist))
    have hdel_nd : (del.map fun p ↦ s(p.1, p.2)).Nodup :=
      hEdgesNd.sublist (List.Sublist.map _ (List.filter_sublist))
    have hsurv_set : edgeListSet surv = G.inducedEdges indAnd (insert k st.A) := by
      ext e
      simp only [edgeListSet, List.mem_toFinset, List.mem_map, surv, List.mem_filter,
        decide_eq_true_eq]
      rw [← hfilt_and k, Finset.mem_filter, ← hEdgesEq]
      simp only [edgeListSet, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨p, ⟨hp, hkp⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hkp⟩
      · rintro ⟨⟨p, hp, rfl⟩, hkp⟩; exact ⟨p, ⟨hp, hkp⟩, rfl⟩
    have hdel_set : edgeListSet del =
        G.inducedEdges indAnd st.A \ G.inducedEdges indAnd (insert k st.A) := by
      ext e
      simp only [edgeListSet, List.mem_toFinset, List.mem_map, del, List.mem_filter,
        decide_eq_true_eq, Finset.mem_sdiff]
      rw [← hfilt_and k, Finset.mem_filter, ← hEdgesEq]
      simp only [edgeListSet, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨p, ⟨hp, hkp⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, fun ⟨_, hk'⟩ ↦ hkp hk'⟩
      · rintro ⟨⟨p, hp, rfl⟩, hnot⟩
        exact ⟨p, ⟨hp, fun hk' ↦ hnot ⟨⟨p, hp, rfl⟩, hk'⟩⟩, rfl⟩
    have hsurv_len : surv.length ≤ (G.edgesOfLabel k).card := by
      have hsub : edgeListSet surv ⊆ G.edgesOfLabel k := by
        rw [hsurv_set, ← hfilt_and k]
        exact Finset.filter_subset_filter _ (G.inducedEdges_subset _ _)
      have hcard := Finset.card_le_card hsub
      unfold edgeListSet at hcard
      rw [List.toFinset_card_of_nodup hsurv_nd, List.length_map] at hcard
      exact hcard
    -- Verify `st0` satisfies `ConjMicroInv G scoreFn (G.inducedEdges indAnd st.A)`!
    let t1 := AVLTree.erase bestKey st.tree
    have htree_card : (AVLTree.elements st.tree).card ≤ Fintype.card L := by
      rw [hMicro.2.2.2.2.2]; exact (Finset.card_image_le).trans (Finset.card_le_univ _)
    have ht1_V : t1.Valid := AVLTree.valid_erase hMicro.2.2.2.2.1 bestKey
    have ht1_El : AVLTree.elements t1 =
        (st.remLabels.erase k).image
          (fun ℓ ↦ (⟨scoreFn (st.mCnt ℓ) (st.nCnt ℓ), ℓ⟩ : ScoreKey L)) := by
      rw [AVLTree.elements_erase hMicro.2.2.2.2.1.ordered bestKey, hMicro.2.2.2.2.2]
      ext x
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, ℓ, hℓ, rfl⟩
        exact ⟨ℓ, ⟨fun hEq ↦ hne (by rw [← hk_key, hEq]), hℓ⟩, rfl⟩
      · rintro ⟨ℓ, ⟨hne, hℓ⟩, rfl⟩
        exact ⟨fun hEq ↦ hne (hk_label ▸ congrArg ScoreKey.label hEq), ℓ, hℓ, rfl⟩
    have hminVis : AVLTree.minimumVisits st.tree ≤ 2 * Nat.log 2 (Fintype.card L + 1) :=
      (AVLTree.minimumVisits_le_cachedHeight hMicro.2.2.2.2.1.heightConsistent).trans
        (hMicro.2.2.2.2.1.cachedHeight_le_two_mul_log.trans
          (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right htree_card 1))))
    have heraseVis : AVLTree.eraseVisits bestKey st.tree ≤ 2 * Nat.log 2 (Fintype.card L + 1) :=
      (AVLTree.eraseVisits_le_cachedHeight hMicro.2.2.2.2.1.heightConsistent bestKey).trans
        (hMicro.2.2.2.2.1.cachedHeight_le_two_mul_log.trans
          (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right htree_card 1))))
    let st0 : ConjState V L :=
      { st with
          A := insert k st.A, remLabels := st.remLabels.erase k, remEdges := surv, tree := t1,
          bestA := if st.bestScore < bestKey.score then insert k st.A else st.bestA,
          bestScore := max st.bestScore bestKey.score,
          work := st.work + AVLTree.minimumVisits st.tree + AVLTree.eraseVisits bestKey st.tree +
            surv.length + 1 }
    have hst0_micro : ConjMicroInv G scoreFn (G.inducedEdges indAnd st.A) st0 :=
      ⟨hMicro.1, hMicro.2.1, hMicro.2.2.1, hMicro.2.2.2.1, ht1_V, ht1_El⟩
    -- Fold `conjDeleteEdge` over `del`:
    have hfold_del : ∀ (ds : List (V × V)) (E_cur : Finset (Sym2 V)) (cur : ConjState V L),
        (ds.map fun p ↦ s(p.1, p.2)).Nodup →
        (∀ p ∈ ds, p.1 < p.2) →
        edgeListSet ds ⊆ E_cur →
        ConjMicroInv G scoreFn E_cur cur →
        let res := ds.foldl (conjDeleteEdge G scoreFn) cur
        res.A = cur.A ∧ res.remLabels = cur.remLabels ∧ res.remEdges = cur.remEdges ∧
          res.bestA = cur.bestA ∧ res.bestScore = cur.bestScore ∧
          ConjMicroInv G scoreFn (E_cur \ edgeListSet ds) res ∧
          res.work ≤ cur.work + ds.length +
            (4 * Nat.log 2 (Fintype.card L + 1) + 2) *
              (∑ e ∈ edgeListSet ds, (G.lab e).card) := by
      intro ds
      induction ds with
      | nil =>
        intro E_cur cur _ _ _ hM
        simp [edgeListSet, hM]
      | cons d rest ih =>
        intro E_cur cur hnd hlt hsub hM
        obtain ⟨hd_not, hnd_rest⟩ := List.nodup_cons.mp hnd
        have hd_mem : s(d.1, d.2) ∈ E_cur := hsub (by simp [edgeListSet])
        have h1 := conjDeleteEdge_spec G scoreFn hM (hlt d (List.mem_cons_self ..)) hd_mem
        obtain ⟨h1A, h1R, h1E, h1BA, h1BS, h1M, h1W⟩ := h1
        have hsub_rest : edgeListSet rest ⊆ E_cur.erase s(d.1, d.2) := by
          intro e he
          refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, hsub (by
            simp only [edgeListSet, List.map_cons, List.toFinset_cons, Finset.mem_insert]
            exact Or.inr he)⟩
          rw [hEq] at he
          exact hd_not (List.mem_toFinset.mp he)
        have hrec := ih (E_cur.erase s(d.1, d.2)) (conjDeleteEdge G scoreFn cur d)
          hnd_rest (fun p hp ↦ hlt p (List.mem_cons_of_mem _ hp)) hsub_rest h1M
        obtain ⟨rA, rR, rE, rBA, rBS, rM, rW⟩ := hrec
        have hset_eq : E_cur.erase s(d.1, d.2) \ edgeListSet rest =
            E_cur \ edgeListSet (d :: rest) := by
          ext e
          simp only [Finset.mem_sdiff, Finset.mem_erase, edgeListSet, List.map_cons,
            List.toFinset_cons, Finset.mem_insert]
          tauto
        have hsum_eq : ∑ e ∈ edgeListSet (d :: rest), (G.lab e).card =
            (G.lab s(d.1, d.2)).card + ∑ e ∈ edgeListSet rest, (G.lab e).card := by
          have hnot_fin : s(d.1, d.2) ∉ edgeListSet rest := fun h ↦ hd_not (List.mem_toFinset.mp h)
          have hcons : edgeListSet (d :: rest) = insert s(d.1, d.2) (edgeListSet rest) := by
            simp [edgeListSet]
          rw [hcons, Finset.sum_insert hnot_fin]
        rw [hset_eq] at rM
        refine ⟨rA.trans h1A, rR.trans h1R, rE.trans h1E, rBA.trans h1BA, rBS.trans h1BS, rM, ?_⟩
        rw [List.foldl_cons, hsum_eq, List.length_cons, Nat.mul_add]
        omega
    have hsub_del : edgeListSet del ⊆ G.inducedEdges indAnd st.A := by
      rw [hdel_set]; exact Finset.sdiff_subset
    have hfd := hfold_del del (G.inducedEdges indAnd st.A) st0 hdel_nd
      (fun p hp ↦ (hEdgesAdj p (List.mem_filter.mp hp).1).1) hsub_del hst0_micro
    obtain ⟨fA, fR, fE, fBA, fBS, fM, fW⟩ := hfd
    have hE_diff : G.inducedEdges indAnd st.A \ edgeListSet del =
        G.inducedEdges indAnd (insert k st.A) := by
      rw [hdel_set]
      ext e
      simp only [Finset.mem_sdiff]
      have hsub : G.inducedEdges indAnd (insert k st.A) ⊆ G.inducedEdges indAnd st.A := by
        rw [← hfilt_and k]; exact Finset.filter_subset _ _
      by_cases h1 : e ∈ G.inducedEdges indAnd (insert k st.A)
      · exact ⟨fun _ ↦ h1, fun _ ↦ ⟨hsub h1, fun h ↦ h.2 h1⟩⟩
      · exact ⟨fun ⟨ha, hnot⟩ ↦ absurd ⟨ha, h1⟩ hnot, fun h ↦ absurd h h1⟩
    rw [hE_diff] at fM
    -- Verify step output equals `del.foldl ... st0`:
    have hstep_eq : conjStep G scoreFn st = del.foldl (conjDeleteEdge G scoreFn) st0 := by
      unfold conjStep
      rw [hmin_eq]
      simp only [hk_label]
      rfl
    rw [hstep_eq]
    have hA_card : (insert k st.A).card = st.A.card + 1 := Finset.card_insert_of_notMem hk_notA
    have hrem_card : (st.remLabels.erase k).card + 1 = st.remLabels.card :=
      Finset.card_erase_add_one hk_rem
    have hdisj_del :
        Disjoint (G.graph.edgeFinset \ G.inducedEdges indAnd st.A) (edgeListSet del) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_sdiff.mp he1).2 (hsub_del he2)
    have hunion_del : (G.graph.edgeFinset \ G.inducedEdges indAnd st.A) ∪ edgeListSet del =
        G.graph.edgeFinset \ G.inducedEdges indAnd (insert k st.A) := by
      rw [hdel_set]
      have hsub1 : G.inducedEdges indAnd (insert k st.A) ⊆ G.inducedEdges indAnd st.A := by
        rw [← hfilt_and k]; exact Finset.filter_subset _ _
      have hsub2 : G.inducedEdges indAnd st.A ⊆ G.graph.edgeFinset := G.inducedEdges_subset _ _
      ext e
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨he, hnot⟩ | ⟨ha, hnot⟩)
        · exact ⟨he, fun h2 ↦ hnot (hsub1 h2)⟩
        · exact ⟨hsub2 ha, hnot⟩
      · rintro ⟨he, hnot⟩
        by_cases h1 : e ∈ G.inducedEdges indAnd st.A
        · exact Or.inr ⟨h1, hnot⟩
        · exact Or.inl ⟨he, h1⟩
    have hdel_len : del.length = (edgeListSet del).card := by
      unfold edgeListSet
      rw [List.toFinset_card_of_nodup hdel_nd, List.length_map]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [fR]; exact hrem_card,
      k, hk_rem, fA, hgreedy⟩
    · rw [fR, fA]; dsimp only [st0]; rw [hremL]
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
    · rw [fE]; exact fun p hp ↦ hEdgesAdj p (List.mem_filter.mp hp).1
    · rw [fE]; exact hsurv_nd
    · rw [fE, fA]; exact hsurv_set
    · rw [fA]; exact fM
    · rw [fBA, fBS]
      dsimp only [st0]
      split_ifs with hlt
      · rw [max_eq_right (le_of_lt hlt), hk_score, (hcnt_and k).1, (hcnt_and k).2]
      · rw [max_eq_left (le_of_not_gt hlt)]; exact hBestEq
    · rw [fBS]; exact le_trans hBest0 (le_max_left _ _)
    · rw [fBS, fA]; dsimp only [st0]
      rw [← (hcnt_and k).1, ← (hcnt_and k).2, ← hk_score]
      exact le_max_right _ _
    · rw [fA]
      have hcard_union : (G.graph.edgeFinset \ G.inducedEdges indAnd (insert k st.A)).card =
          (G.graph.edgeFinset \ G.inducedEdges indAnd st.A).card + (edgeListSet del).card := by
        rw [← hunion_del, Finset.card_union_of_disjoint hdisj_del]
      have hsum_union :
          ∑ e ∈ (G.graph.edgeFinset \ G.inducedEdges indAnd (insert k st.A)), (G.lab e).card =
            (∑ e ∈ (G.graph.edgeFinset \ G.inducedEdges indAnd st.A), (G.lab e).card) +
            (∑ e ∈ edgeListSet del, (G.lab e).card) := by
        rw [← hunion_del, Finset.sum_union hdisj_del]
      have hsurv_sum : ∑ x ∈ insert k st.A, (G.edgesOfLabel x).card =
          (G.edgesOfLabel k).card + ∑ x ∈ st.A, (G.edgesOfLabel x).card :=
        Finset.sum_insert hk_notA
      rw [hA_card, hcard_union, hsum_union, hsurv_sum]
      have hmul1 : (4 * Nat.log 2 (Fintype.card L + 1) + 3) * (st.A.card + 1) =
          (4 * Nat.log 2 (Fintype.card L + 1) + 3) * st.A.card +
            (4 * Nat.log 2 (Fintype.card L + 1) + 3) := Nat.mul_succ _ _
      have hmul2 : (4 * Nat.log 2 (Fintype.card L + 1) + 2) *
          ((∑ e ∈ G.graph.edgeFinset \ G.inducedEdges indAnd st.A, (G.lab e).card) +
           ∑ e ∈ edgeListSet del, (G.lab e).card) =
          (4 * Nat.log 2 (Fintype.card L + 1) + 2) *
            (∑ e ∈ G.graph.edgeFinset \ G.inducedEdges indAnd st.A, (G.lab e).card) +
          (4 * Nat.log 2 (Fintype.card L + 1) + 2) *
            (∑ e ∈ edgeListSet del, (G.lab e).card) := Nat.mul_add _ _ _
      have hst0W : st0.work = st.work + AVLTree.minimumVisits st.tree +
          AVLTree.eraseVisits bestKey st.tree + surv.length + 1 := rfl
      omega

/-- Master specification of `conjRun`: returns a valid label subset `bestA` whose score is at
least the empty-set score and every singleton score, in
`O((p + |L|) * log(|L| + 1) + |V| + |E|)` elementary operations. -/
theorem conjRun_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (scoreFn : ℕ → ℕ → ℚ) :
    let st := conjRun G scoreFn
    let logL := Nat.log 2 (Fintype.card L + 1)
    st.A = Finset.univ ∧
      st.bestScore = scoreFn (G.inducedEdges indAnd st.bestA).card
        (G.inducedVertices indAnd st.bestA).card ∧
      scoreFn (G.inducedEdges indAnd ∅).card (G.inducedVertices indAnd ∅).card ≤ st.bestScore ∧
      (∀ ℓ : L, scoreFn (G.inducedEdges indAnd {ℓ}).card
        (G.inducedVertices indAnd {ℓ}).card ≤ st.bestScore) ∧
      st.work ≤ Fintype.card V + 2 * G.graph.edgeFinset.card +
        (6 * logL + 5) * Fintype.card L + (4 * logL + 3) * G.edgeLabelPairs := by
  -- Induction on `n`: `conjLoop` preserves `ConjInv` and finishes at `st.remLabels.card`.
  have hloop : ∀ (n : ℕ) (st : ConjState V L),
      ConjInv G scoreFn st → st.remLabels.card = n →
      let fin := conjLoop G scoreFn n st
      ConjInv G scoreFn fin ∧ fin.remLabels = ∅ ∧ st.bestScore ≤ fin.bestScore := by
    intro n
    induction n with
    | zero =>
      intro st hinv hcard
      exact ⟨hinv, Finset.card_eq_zero.mp hcard, le_rfl⟩
    | succ m ih =>
      intro st hinv hcard
      have hne : st.remLabels.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨hinv1, hcard1, _, _, _⟩ := conjStep_spec G scoreFn hinv hne
      have hbest_le : st.bestScore ≤ (conjStep G scoreFn st).bestScore := by
        unfold conjStep
        cases AVLTree.minimum st.tree with
        | none => exact le_rfl
        | some bestKey =>
          have hfold_bs : ∀ (ds : List (V × V)) (cur : ConjState V L),
              (ds.foldl (conjDeleteEdge G scoreFn) cur).bestScore = cur.bestScore := fun ds ↦ by
            induction ds with
            | nil => intro cur; rfl
            | cons d rest ihd =>
              intro cur
              rw [List.foldl_cons, ihd]
              unfold conjDeleteEdge
              have hdec_bs : ∀ (ls : List L) (c : ConjState V L),
                  (ls.foldl (conjDecrementLabel scoreFn d.1 d.2) c).bestScore = c.bestScore :=
                fun ls ↦ by
                  induction ls with
                  | nil => intro c; rfl
                  | cons ℓ rs ihr =>
                    intro c; rw [List.foldl_cons, ihr]
                    unfold conjDecrementLabel; split_ifs <;> rfl
              exact hdec_bs _ _
          rw [hfold_bs]
          exact le_max_left _ _
      obtain ⟨hfin, hemp, hle⟩ := ih (conjStep G scoreFn st) hinv1 (by omega)
      exact ⟨hfin, hemp, le_trans hbest_le hle⟩
  have hinit := conjInit_inv G scoreFn
  have hinit_card : (conjInit G scoreFn).remLabels.card = Fintype.card L := by
    simp [conjInit]
  obtain ⟨hfin, hemp, _⟩ := hloop (Fintype.card L) (conjInit G scoreFn) hinit hinit_card
  -- Also extract singleton bound from the first step (when `|L| > 0`):
  have hsing : ∀ ℓ : L,
      scoreFn (G.inducedEdges indAnd {ℓ}).card (G.inducedVertices indAnd {ℓ}).card ≤
        (conjRun G scoreFn).bestScore := by
    intro ℓ
    have hLpos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨ℓ⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hLpos)
    have hrun_eq : conjRun G scoreFn =
        conjLoop G scoreFn m (conjStep G scoreFn (conjInit G scoreFn)) := by
      unfold conjRun; rw [hm]; rfl
    have hne : (conjInit G scoreFn).remLabels.Nonempty := ⟨ℓ, by simp [conjInit]⟩
    obtain ⟨hinv1, hcard1, k, _, hkA, hgreedy⟩ := conjStep_spec G scoreFn hinit hne
    obtain ⟨_, _, hle_fin⟩ := hloop m (conjStep G scoreFn (conjInit G scoreFn)) hinv1 (by omega)
    rw [hrun_eq]
    have h1 := hgreedy ℓ (by simp [conjInit])
    have h2 : scoreFn (G.inducedEdges indAnd (insert k ∅)).card
        (G.inducedVertices indAnd (insert k ∅)).card ≤
        (conjStep G scoreFn (conjInit G scoreFn)).bestScore := by
      have := hinv1.2.2.2.2.2.2.2.1
      rwa [hkA] at this
    exact (h1.trans h2).trans hle_fin
  obtain ⟨hremL, _, _, _, _, hBestEq, hBest0, _, hWork⟩ := hfin
  have hA_univ : (conjRun G scoreFn).A = Finset.univ := by
    rw [hemp] at hremL
    exact Finset.sdiff_eq_empty_iff_subset.mp hremL.symm |> fun h ↦
      Finset.eq_univ_of_forall fun x ↦ h (Finset.mem_univ x)
  -- Bound the accounting terms at `A = Finset.univ`:
  have hsum_all : ∑ k : L, (G.edgesOfLabel k).card = G.edgeLabelPairs := by
    rw [EdgeLabeledGraph.edgeLabelPairs_eq_sum]; simp only [EdgeLabeledGraph.edgesOfLabel_eq_filter]
    calc ∑ k : L, (G.graph.edgeFinset.filter fun e ↦ k ∈ G.lab e).card
        = ∑ k : L, ∑ e ∈ G.graph.edgeFinset, if k ∈ G.lab e then 1 else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ e ∈ G.graph.edgeFinset, ∑ k : L, if k ∈ G.lab e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ G.graph.edgeFinset, (G.lab e).card := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext k; simp
  have hdiff_le_E : (G.graph.edgeFinset \ G.inducedEdges indAnd (conjRun G scoreFn).A).card ≤
      G.graph.edgeFinset.card := Finset.card_le_card Finset.sdiff_subset
  have hdiff_le_p :
      ∑ e ∈ (G.graph.edgeFinset \ G.inducedEdges indAnd (conjRun G scoreFn).A), (G.lab e).card ≤
        G.edgeLabelPairs :=
    Finset.sum_le_sum_of_subset Finset.sdiff_subset
  have hrun_def : conjLoop G scoreFn (Fintype.card L) (conjInit G scoreFn) = conjRun G scoreFn :=
    rfl
  rw [hrun_def, hA_univ, Finset.card_univ, hsum_all] at hWork
  refine ⟨hA_univ, hBestEq, hBest0, hsing, ?_⟩
  set logL := Nat.log 2 (Fintype.card L + 1)
  have hmul_p : (4 * logL + 2) *
      (∑ e ∈ (G.graph.edgeFinset \ G.inducedEdges indAnd Finset.univ), (G.lab e).card) ≤
      (4 * logL + 2) * G.edgeLabelPairs :=
    Nat.mul_le_mul_left _ (hA_univ ▸ hdiff_le_p)
  have hmul_L : Fintype.card L * (2 * logL + 2) + (4 * logL + 3) * Fintype.card L =
      (6 * logL + 5) * Fintype.card L := by ring
  have hmul_p2 : G.edgeLabelPairs + (4 * logL + 2) * G.edgeLabelPairs =
      (4 * logL + 3) * G.edgeLabelPairs := by ring
  rw [hA_univ] at hdiff_le_E
  omega

/-- **Theorem 2 (`thr:contime`, `main.tex:370-393`, unconditional form)**: `GreedyAnd` returns
a label subset at least as dense as `∅` and every singleton `{ℓ}` in
`O((p + |L|) log(|L| + 1) + |V| + |E|)` time. -/
theorem greedyAnd_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] :
    let res := greedyAnd G
    let logL := Nat.log 2 (Fintype.card L + 1)
    G.inducedDensity indAnd ∅ ≤ G.inducedDensity indAnd res.1 ∧
      (∀ ℓ : L, G.inducedDensity indAnd {ℓ} ≤ G.inducedDensity indAnd res.1) ∧
      res.2 ≤ Fintype.card V + 2 * G.graph.edgeFinset.card +
        (6 * logL + 5) * Fintype.card L + (4 * logL + 3) * G.edgeLabelPairs := by
  obtain ⟨_, hBestEq, hBest0, hSing, hWork⟩ := conjRun_spec G ratDensity
  refine ⟨?_, fun ℓ ↦ ?_, hWork⟩
  · have h : (ratDensity (G.inducedEdges indAnd ∅).card
        (G.inducedVertices indAnd ∅).card : ℝ) ≤
        (ratDensity (G.inducedEdges indAnd (conjRun G ratDensity).bestA).card
          (G.inducedVertices indAnd (conjRun G ratDensity).bestA).card : ℝ) := by
      exact_mod_cast (hBestEq ▸ hBest0)
    simpa only [greedyAnd, EdgeLabeledGraph.inducedDensity_eq_edgeDensity,
      EdgeLabeledGraph.inducedVertices_eq_incidentVertices,
      ratDensity_cast] using h
  · have h : (ratDensity (G.inducedEdges indAnd {ℓ}).card
        (G.inducedVertices indAnd {ℓ}).card : ℝ) ≤
        (ratDensity (G.inducedEdges indAnd (conjRun G ratDensity).bestA).card
          (G.inducedVertices indAnd (conjRun G ratDensity).bestA).card : ℝ) := by
      exact_mod_cast (hBestEq ▸ hSing ℓ)
    simpa only [greedyAnd, EdgeLabeledGraph.inducedDensity_eq_edgeDensity,
      EdgeLabeledGraph.inducedVertices_eq_incidentVertices,
      ratDensity_cast] using h

/-- **Theorem 2 (`thr:contime`, `main.tex:370-393`)**: when every label appears on at least one
edge (`|L| ≤ p`), `GreedyAnd` runs in `O(p log(|L| + 1) + |V| + |E|)` time. -/
theorem greedyAnd_time_of_activeLabels (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (hactive : ∀ ℓ : L, (G.edgesOfLabel ℓ).Nonempty) :
    (greedyAnd G).2 ≤
      10 * (G.edgeLabelPairs * (Nat.log 2 (Fintype.card L + 1) + 1) +
        Fintype.card V + G.graph.edgeFinset.card) := by
  have hwork := (greedyAnd_spec G).2.2
  have hLp := G.card_labels_le_edgeLabelPairs hactive
  set logL := Nat.log 2 (Fintype.card L + 1)
  have h1 : (6 * logL + 5) * Fintype.card L ≤ (6 * logL + 5) * G.edgeLabelPairs :=
    Nat.mul_le_mul_left _ hLp
  have h2 : (6 * logL + 5) * G.edgeLabelPairs + (4 * logL + 3) * G.edgeLabelPairs =
      (10 * logL + 8) * G.edgeLabelPairs := by ring
  have h3 : (10 * logL + 8) * G.edgeLabelPairs ≤ 10 * (G.edgeLabelPairs * (logL + 1)) := by
    have : 10 * (G.edgeLabelPairs * (logL + 1)) = (10 * logL + 10) * G.edgeLabelPairs := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Theorem 7a (`thr:alphatime`, `main.tex:658-666`, unconditional form)**: `GreedyAnd-α` returns
a label subset with `α`-density at least that of `∅` and every singleton `{ℓ}` in
`O((p + |L|) log(|L| + 1) + |V| + |E|)` time. -/
theorem greedyAndAlpha_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] (α : ℚ) :
    let res := greedyAndAlpha G α
    let logL := Nat.log 2 (Fintype.card L + 1)
    G.inducedAlphaDensity indAnd ∅ (α : ℝ) ≤ G.inducedAlphaDensity indAnd res.1 (α : ℝ) ∧
      (∀ ℓ : L, G.inducedAlphaDensity indAnd {ℓ} (α : ℝ) ≤
        G.inducedAlphaDensity indAnd res.1 (α : ℝ)) ∧
      res.2 ≤ Fintype.card V + 2 * G.graph.edgeFinset.card +
        (6 * logL + 5) * Fintype.card L + (4 * logL + 3) * G.edgeLabelPairs := by
  obtain ⟨_, hBestEq, hBest0, hSing, hWork⟩ := conjRun_spec G (ratAlphaDensity α)
  refine ⟨?_, fun ℓ ↦ ?_, hWork⟩
  · have h : (ratAlphaDensity α (G.inducedEdges indAnd ∅).card
        (G.inducedVertices indAnd ∅).card : ℝ) ≤
        (ratAlphaDensity α (G.inducedEdges indAnd (conjRun G (ratAlphaDensity α)).bestA).card
          (G.inducedVertices indAnd (conjRun G (ratAlphaDensity α)).bestA).card : ℝ) := by
      exact_mod_cast (hBestEq ▸ hBest0)
    simpa only [greedyAndAlpha, EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity,
      EdgeLabeledGraph.inducedVertices_eq_incidentVertices, ratAlphaDensity_cast] using h
  · have h : (ratAlphaDensity α (G.inducedEdges indAnd {ℓ}).card
        (G.inducedVertices indAnd {ℓ}).card : ℝ) ≤
        (ratAlphaDensity α (G.inducedEdges indAnd (conjRun G (ratAlphaDensity α)).bestA).card
          (G.inducedVertices indAnd (conjRun G (ratAlphaDensity α)).bestA).card : ℝ) := by
      exact_mod_cast (hBestEq ▸ hSing ℓ)
    simpa only [greedyAndAlpha, EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity,
      EdgeLabeledGraph.inducedVertices_eq_incidentVertices, ratAlphaDensity_cast] using h

/-- **Theorem 7a (`thr:alphatime`, `main.tex:658-666`)**: when every label appears on at least one
edge (`|L| ≤ p`), `GreedyAnd-α` runs in `O(p log(|L| + 1) + |V| + |E|)` time. -/
theorem greedyAndAlpha_time_of_activeLabels (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (α : ℚ) (hactive : ∀ ℓ : L, (G.edgesOfLabel ℓ).Nonempty) :
    (greedyAndAlpha G α).2 ≤
      10 * (G.edgeLabelPairs * (Nat.log 2 (Fintype.card L + 1) + 1) +
        Fintype.card V + G.graph.edgeFinset.card) := by
  have hwork := (greedyAndAlpha_spec G α).2.2
  have hLp := G.card_labels_le_edgeLabelPairs hactive
  set logL := Nat.log 2 (Fintype.card L + 1)
  have h1 : (6 * logL + 5) * Fintype.card L ≤ (6 * logL + 5) * G.edgeLabelPairs :=
    Nat.mul_le_mul_left _ hLp
  have h2 : (6 * logL + 5) * G.edgeLabelPairs + (4 * logL + 3) * G.edgeLabelPairs =
      (10 * logL + 8) * G.edgeLabelPairs := by ring
  have h3 : (10 * logL + 8) * G.edgeLabelPairs ≤ 10 * (G.edgeLabelPairs * (logL + 1)) := by
    have : 10 * (G.edgeLabelPairs * (logL + 1)) = (10 * logL + 10) * G.edgeLabelPairs := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (by omega)
  omega

end ConjunctiveGreedy

end Papers.arxiv_2210_10583
