module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13057.EMExtractRange
public import Papers.arxiv_2210_13057.EMReverse
public import Papers.arxiv_2210_13057.EMSort
public import Papers.arxiv_2210_13057.GraphClassesSplit

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# External-Memory Adjacency Row Representation and Graph Primitives

This module formalizes the adjacency row representation of Section 2 (`Preliminaries`,
`AdjRowRep`) together with reusable first-order external-memory graph subroutines built from
`emScanFold`, `emScanMap`, `emGenerate`, `emTwoStream`, `emExtractRange`, and `emSort`:

- Preliminaries (i) & (ii): `emExtractConsecAdj_run` (`O(scan(m'))` I/Os) and
  `emExtractConsecDegs_run` (`O(scan(k))` I/Os).
- `emMaterializeDirEdges_run`: materializes directed edge records `(v, u)` in `O(scan(n + m))` I/Os.
- `emComputeDegrees_run` & `emDegOrder_run`: computes non-decreasing or non-increasing degree
  orderings `σ : Fin n ≃ Fin n` and inverse rank tables in `O(sort(n))` I/Os.
- `emRelabelDirEdges_run` & `emBuildAdjFromDir_run`: relabels a graph by any bijection `σ` into a
  full `AdjRowRep` of `G.comap σ` in `O(sort(n + m))` I/Os.
- Sorted-stream set primitives: `emSortedFindDiff_run`, `emSortedInter_run`, `emSortedUnion_run`,
  and `emScanMem_run` in `O(scan)` I/Os.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Standard comparators on `EMElem W` -/

/-- Ascending comparator on the `f0` field of `EMElem W`. -/
@[expose]
def leF0 {W : ℕ} (a b : EMElem W) : Bool :=
  decide (a.f0.val ≤ b.f0.val)

/-- Descending comparator on the `f0` field of `EMElem W`. -/
@[expose]
def leF0Desc {W : ℕ} (a b : EMElem W) : Bool :=
  decide (b.f0.val ≤ a.f0.val)

/-- Lexicographic ascending comparator on `(f0, f1)` of `EMElem W`. -/
@[expose]
def leF0F1 {W : ℕ} (a b : EMElem W) : Bool :=
  decide (a.f0.val < b.f0.val ∨ (a.f0.val = b.f0.val ∧ a.f1.val ≤ b.f1.val))

/-- Lexicographic comparator descending on `f0` and ascending on `f1` of `EMElem W`. -/
@[expose]
def leF0F1Desc {W : ℕ} (a b : EMElem W) : Bool :=
  decide (b.f0.val < a.f0.val ∨ (a.f0.val = b.f0.val ∧ a.f1.val ≤ b.f1.val))

/-- Lexicographic ascending comparator on `(f1, f0)` of `EMElem W`. -/
@[expose]
def leF1F0 {W : ℕ} (a b : EMElem W) : Bool :=
  decide (a.f1.val < b.f1.val ∨ (a.f1.val = b.f1.val ∧ a.f0.val ≤ b.f0.val))

theorem leF0_eq_true {W : ℕ} {a b : EMElem W} :
    leF0 a b = true ↔ a.f0.val ≤ b.f0.val := by
  simp [leF0]

theorem leF0Desc_eq_true {W : ℕ} {a b : EMElem W} :
    leF0Desc a b = true ↔ b.f0.val ≤ a.f0.val := by
  simp [leF0Desc]

theorem leF0F1_eq_true {W : ℕ} {a b : EMElem W} :
    leF0F1 a b = true ↔
      a.f0.val < b.f0.val ∨ (a.f0.val = b.f0.val ∧ a.f1.val ≤ b.f1.val) := by
  simp [leF0F1]

theorem leF1F0_eq_true {W : ℕ} {a b : EMElem W} :
    leF1F0 a b = true ↔
      a.f1.val < b.f1.val ∨ (a.f1.val = b.f1.val ∧ a.f0.val ≤ b.f0.val) := by
  simp [leF1F0]

theorem leF0_trans {W : ℕ} (a b c : EMElem W)
    (h1 : leF0 a b = true) (h2 : leF0 b c = true) : leF0 a c = true := by
  simp only [leF0, decide_eq_true_eq] at h1 h2 ⊢; omega

theorem leF0_total {W : ℕ} (a b : EMElem W) : leF0 a b = true ∨ leF0 b a = true := by
  simp only [leF0, decide_eq_true_eq]; omega

theorem leF0Desc_trans {W : ℕ} (a b c : EMElem W)
    (h1 : leF0Desc a b = true) (h2 : leF0Desc b c = true) : leF0Desc a c = true := by
  simp only [leF0Desc, decide_eq_true_eq] at h1 h2 ⊢; omega

theorem leF0Desc_total {W : ℕ} (a b : EMElem W) : leF0Desc a b = true ∨ leF0Desc b a = true := by
  simp only [leF0Desc, decide_eq_true_eq]; omega

theorem leF0F1_trans {W : ℕ} (a b c : EMElem W)
    (h1 : leF0F1 a b = true) (h2 : leF0F1 b c = true) : leF0F1 a c = true := by
  simp only [leF0F1, decide_eq_true_eq] at h1 h2 ⊢; omega

theorem leF0F1_total {W : ℕ} (a b : EMElem W) : leF0F1 a b = true ∨ leF0F1 b a = true := by
  simp only [leF0F1, decide_eq_true_eq]; omega

theorem leF0F1Desc_trans {W : ℕ} (a b c : EMElem W)
    (h1 : leF0F1Desc a b = true) (h2 : leF0F1Desc b c = true) : leF0F1Desc a c = true := by
  simp only [leF0F1Desc, decide_eq_true_eq] at h1 h2 ⊢; omega

theorem leF0F1Desc_total {W : ℕ} (a b : EMElem W) :
    leF0F1Desc a b = true ∨ leF0F1Desc b a = true := by
  simp only [leF0F1Desc, decide_eq_true_eq]; omega

theorem leF1F0_trans {W : ℕ} (a b c : EMElem W)
    (h1 : leF1F0 a b = true) (h2 : leF1F0 b c = true) : leF1F0 a c = true := by
  simp only [leF1F0, decide_eq_true_eq] at h1 h2 ⊢; omega

theorem leF1F0_total {W : ℕ} (a b : EMElem W) : leF1F0 a b = true ∨ leF1F0 b a = true := by
  simp only [leF1F0, decide_eq_true_eq]; omega

/-- Two permutations that are both `Pairwise R` under an antisymmetric relation on their elements
are identical. -/
theorem eq_of_perm_pairwise {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (hperm : l₁.Perm l₂) (hp1 : l₁.Pairwise R) (hp2 : l₂.Pairwise R)
    (hanti : ∀ a ∈ l₁, ∀ b ∈ l₁, R a b → R b a → a = b) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hperm.nil_eq
  | cons a as ih =>
      cases l₂ with
      | nil => exact absurd hperm.symm.nil_eq.symm (List.cons_ne_nil a as)
      | cons b bs =>
          rw [List.pairwise_cons] at hp1 hp2
          have hab : a = b := by
            by_contra hne
            have hb_mem : b ∈ a :: as := hperm.symm.subset (List.mem_cons_self)
            have ha_mem : a ∈ b :: bs := hperm.subset (List.mem_cons_self)
            simp only [List.mem_cons] at hb_mem ha_mem
            have hb_as : b ∈ as := hb_mem.resolve_left (Ne.symm hne)
            have ha_bs : a ∈ bs := ha_mem.resolve_left hne
            exact hne (hanti a List.mem_cons_self b (List.mem_cons_of_mem a hb_as)
              (hp1.1 b hb_as) (hp2.1 a ha_bs))
          subst hab
          have hperm' : as.Perm bs := (List.perm_cons a).mp hperm
          congr 1
          exact ih hperm' hp1.2 hp2.2 fun x hx y hy =>
            hanti x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)

/-- Unfolding `stepBlock` on a `cons` list. -/
theorem stepBlock_cons {W : ℕ} {S : Type} (g : S → EMElem W → S × Option (EMElem W))
    (s : S) (x : EMElem W) (xs : List (EMElem W)) :
    stepBlock g s (x :: xs) =
      match g s x with
      | (s₁, none) => stepBlock g s₁ xs
      | (s₁, some y) =>
          let r := stepBlock g s₁ xs
          (r.1, y :: r.2) := by
  have h := stepBlock_append g s [x] xs
  simp only [List.singleton_append] at h
  rw [h]
  rw [stepBlock_singleton]
  cases g s x with
  | mk s₁ opt => cases opt <;> simp

/-! ### Adjacency Row Representation (`AdjRowRep`, Section 2 Preliminaries) -/

/-- Sorted list of neighbors of `v` in `G : SimpleGraph (Fin n)`. -/
@[expose]
def adjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun u => decide (G.Adj v u)

theorem adjList_eq_filter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    adjList G v = (List.finRange n).filter fun u => decide (G.Adj v u) := rfl

theorem mem_adjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {v u : Fin n} :
    u ∈ adjList G v ↔ G.Adj v u := by
  simp [adjList]

theorem adjList_nodup {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (adjList G v).Nodup :=
  (List.nodup_finRange n).filter _

theorem adjList_pairwise_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (adjList G v).Pairwise (· < ·) := by
  unfold adjList
  apply List.Pairwise.filter
  exact List.pairwise_lt_finRange n

theorem adjList_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (adjList G v).length = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h1 : (adjList G v).toFinset = G.neighborFinset v := by
    ext u
    simp [mem_adjList, SimpleGraph.mem_neighborFinset]
  rw [← h1, List.toFinset_card_of_nodup (adjList_nodup G v)]

/-- Prefix sum of vertex degrees `P[k] = ∑_{i < k} deg(i)`. -/
@[expose]
def adjOffset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (((List.finRange n).take k).map fun v => G.degree v).sum

theorem adjOffset_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    adjOffset G k = (((List.finRange n).take k).map fun v => G.degree v).sum := rfl

theorem adjOffset_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    adjOffset G 0 = 0 := by
  simp [adjOffset]

theorem adjOffset_succ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k : ℕ} (hk : k < n) :
    adjOffset G (k + 1) = adjOffset G k + G.degree ⟨k, hk⟩ := by
  unfold adjOffset
  have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
    rw [List.take_succ_eq_append_getElem (by simpa using hk)]
    simp
  rw [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

theorem adjOffset_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {a b : ℕ} (hab : a ≤ b) : adjOffset G a ≤ adjOffset G b := by
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact le_rfl
  | succ m ih =>
      by_cases ha : a ≤ m
      · have hle := ih ha
        by_cases hm : m < n
        · rw [adjOffset_succ G hm]; omega
        · unfold adjOffset at hle ⊢
          have h1 : (List.finRange n).take (m + 1) = (List.finRange n).take m := by
            rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
          rw [h1]; exact hle
      · have ham : a = m + 1 := by omega
        subst ham; exact le_rfl

theorem adjOffset_n {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    adjOffset G n = 2 * G.edgeFinset.card := by
  unfold adjOffset
  rw [List.take_of_length_le (by simp), ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [Fin.sum_univ_def]

theorem adjOffset_le_twice_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k : ℕ} (hk : k ≤ n) : adjOffset G k ≤ 2 * G.edgeFinset.card := by
  rw [← adjOffset_n G]; exact adjOffset_mono G hk

/-- Pointer array `P = [P_0, ..., P_n]` of length `n + 1` in the adjacency row representation. -/
@[expose]
def ptrArray (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (EMElem W) :=
  (List.range (n + 1)).map fun i => mkElem W (adjOffset G i) 0 0 0

theorem ptrArray_length (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (ptrArray W G).length = n + 1 := by
  simp [ptrArray]

theorem ptrArray_eq_map (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ptrArray W G = (List.range (n + 1)).map fun i => mkElem W (adjOffset G i) 0 0 0 := rfl

/-- Neighbor array `E` of length `2m` storing sorted neighbor IDs for each vertex contiguously. -/
@[expose]
def edgeArray (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (EMElem W) :=
  (List.finRange n).flatMap fun v => (adjList G v).map fun u => mkElem W u.val 0 0 0

theorem edgeArray_eq_flatMap (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    edgeArray W G =
      (List.finRange n).flatMap fun v => (adjList G v).map fun u => mkElem W u.val 0 0 0 := rfl

theorem edgeArray_length (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (edgeArray W G).length = 2 * G.edgeFinset.card := by
  unfold edgeArray
  rw [List.length_flatMap]
  have heq : ((List.finRange n).map fun v => ((adjList G v).map fun u =>
      mkElem W u.val 0 0 0).length) = (List.finRange n).map fun v => G.degree v := by
    apply List.map_congr_left; intro v _; simp [adjList_length]
  rw [heq, ← SimpleGraph.sum_degrees_eq_twice_card_edges, Fin.sum_univ_def]

/-- Materialized sorted directed edge array `[(v, u)]` of length `2m`. -/
@[expose]
def dirEdgeArray (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (EMElem W) :=
  (List.finRange n).flatMap fun v => (adjList G v).map fun u => mkElem W v.val u.val 0 0

theorem dirEdgeArray_eq_flatMap (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    dirEdgeArray W G =
      (List.finRange n).flatMap fun v => (adjList G v).map fun u => mkElem W v.val u.val 0 0 := rfl

theorem dirEdgeArray_length (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (dirEdgeArray W G).length = 2 * G.edgeFinset.card := by
  unfold dirEdgeArray
  rw [List.length_flatMap]
  have heq : ((List.finRange n).map fun v => ((adjList G v).map fun u =>
      mkElem W v.val u.val 0 0).length) = (List.finRange n).map fun v => G.degree v := by
    apply List.map_congr_left; intro v _; simp [adjList_length]
  rw [heq, ← SimpleGraph.sum_degrees_eq_twice_card_edges, Fin.sum_univ_def]

theorem mem_dirEdgeArray_iff {W : ℕ} [NeZero W] {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {e : EMElem W} :
    e ∈ dirEdgeArray W G ↔
      ∃ v u : Fin n, G.Adj v u ∧ e = mkElem W v.val u.val 0 0 := by
  unfold dirEdgeArray
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, mem_adjList]
  constructor
  · rintro ⟨v, u, huv, rfl⟩; exact ⟨v, u, huv, rfl⟩
  · rintro ⟨v, u, huv, rfl⟩; exact ⟨v, u, huv, rfl⟩

theorem dirEdgeArray_pairwise_leF0F1 {W : ℕ} [NeZero W] {n : ℕ} (hnW : n < W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (dirEdgeArray W G).Pairwise (fun a b => leF0F1 a b = true) := by
  unfold dirEdgeArray
  rw [List.pairwise_flatMap]
  refine ⟨fun v _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (adjList_pairwise_lt G v).imp fun {u₁ u₂} hlt => ?_
    simp only [leF0F1, decide_eq_true_eq, mkElem_eq_mk,
      finOfNat_val (by omega : v.val < W),
      finOfNat_val (by omega : u₁.val < W), finOfNat_val (by omega : u₂.val < W)]
    right; exact ⟨trivial, Nat.le_of_lt hlt⟩
  · refine (List.pairwise_lt_finRange n).imp fun {v₁ v₂} hvlt a ha b hb => ?_
    simp only [List.mem_map] at ha hb
    obtain ⟨u₁, _, rfl⟩ := ha
    obtain ⟨u₂, _, rfl⟩ := hb
    simp only [leF0F1, decide_eq_true_eq, mkElem_eq_mk,
      finOfNat_val (by omega : v₁.val < W),
      finOfNat_val (by omega : v₂.val < W)]
    left; exact hvlt

/-- External-memory **Adjacency Row Representation** (`main.tex`, Section 2, lines 112–116):
pointer array `P` stored at `ptrBase` and neighbor array `E` stored at `edgeBase`. -/
@[expose]
def AdjRowRep (W B : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (disk : ℕ → List (EMElem W)) (ptrBase edgeBase : ℕ) : Prop :=
  DiskSlice disk B ptrBase (ptrArray W G) ∧ DiskSlice disk B edgeBase (edgeArray W G)

private theorem flatMap_finRange_take_len {α : Type*} {n : ℕ} (f : Fin n → List α)
    (d : Fin n → ℕ) (hdeg : ∀ v : Fin n, (f v).length = d v) (k : ℕ) :
    (((List.finRange n).take k).flatMap f).length =
      (((List.finRange n).take k).map d).sum := by
  rw [List.length_flatMap]
  congr 1; apply List.map_congr_left; intro v _; exact hdeg v

/-- Exact slice lemma: dropping `adjOffset G lo` and taking `adjOffset G (lo + k) - adjOffset G lo`
from `edgeArray W G` returns the exact concatenation of the `k` consecutive adjacency lists
starting at vertex `lo`. -/
theorem edgeArray_drop_take_consec {W : ℕ} [NeZero W] {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (lo k : ℕ) :
    ((edgeArray W G).drop (adjOffset G lo)).take (adjOffset G (lo + k) - adjOffset G lo) =
      (((List.finRange n).drop lo).take k).flatMap
        (fun v => (adjList G v).map fun u => mkElem W u.val 0 0 0) := by
  unfold edgeArray
  let f : Fin n → List (EMElem W) := fun v => (adjList G v).map fun u => mkElem W u.val 0 0 0
  have hf_len : ∀ v : Fin n, (f v).length = G.degree v := fun v => by
    simp [f, adjList_length]
  have hsplit : List.finRange n =
      (List.finRange n).take lo ++ ((List.finRange n).drop lo).take k ++
        (List.finRange n).drop (lo + k) := by
    have h1 := (List.take_append_drop lo (List.finRange n)).symm
    have h2 := (List.take_append_drop k ((List.finRange n).drop lo)).symm
    rw [List.drop_drop] at h2
    rw [List.append_assoc, ← h2, ← h1]
  have hlen1 : (((List.finRange n).take lo).flatMap f).length = adjOffset G lo := by
    unfold adjOffset; exact flatMap_finRange_take_len f (fun v => G.degree v) hf_len lo
  have hlen12 : (((List.finRange n).take lo ++ ((List.finRange n).drop lo).take k).flatMap
      f).length = adjOffset G (lo + k) := by
    have ht : (List.finRange n).take lo ++ ((List.finRange n).drop lo).take k =
        (List.finRange n).take (lo + k) := by
      have hys := List.take_append_drop lo ((List.finRange n).take (lo + k))
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take,
        Nat.add_sub_cancel_left] at hys
      exact hys
    rw [ht]; unfold adjOffset
    exact flatMap_finRange_take_len f (fun v => G.degree v) hf_len (lo + k)
  have hlen2 : ((((List.finRange n).drop lo).take k).flatMap f).length =
      adjOffset G (lo + k) - adjOffset G lo := by
    rw [List.flatMap_append, List.length_append, hlen1] at hlen12
    omega
  change (((List.finRange n).flatMap f).drop (adjOffset G lo)).take
      (adjOffset G (lo + k) - adjOffset G lo) = (((List.finRange n).drop lo).take k).flatMap f
  conv_lhs => rw [hsplit]
  rw [List.flatMap_append, List.flatMap_append, List.append_assoc,
    ← hlen1, List.drop_left, hlen1, ← hlen2, List.take_left]

/-- Exact single-vertex neighborhood slice from `edgeArray W G`. -/
theorem edgeArray_drop_take_vertex {W : ℕ} [NeZero W] {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    ((edgeArray W G).drop (adjOffset G v.val)).take (G.degree v) =
      (adjList G v).map fun u => mkElem W u.val 0 0 0 := by
  have h := edgeArray_drop_take_consec (W := W) G v.val 1
  have hsub : adjOffset G (v.val + 1) - adjOffset G v.val = G.degree v := by
    rw [adjOffset_succ G v.isLt]; simp only [Fin.eta]; omega
  have hdt : ((List.finRange n).drop v.val).take 1 = [v] := by
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  rw [hsub, hdt, List.flatMap_singleton] at h
  exact h

/-- **Preliminaries (i) Operational Theorem (`emExtractConsecAdj_run`)**: computing `k` consecutive
adjacency lists consisting of `m' = adjOffset G (lo + k) - adjOffset G lo` edges requires at most
`3 * scanIO B m'` I/Os (`O(scan(m'))`), independent of `n` and `m`. -/
theorem emExtractConsecAdj_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 3 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmW : 2 * G.edgeFinset.card < W)
    {ptrBase edgeBase outBase : Fin W} {lo k : ℕ} (hlok : lo + k ≤ n)
    (hdisj : outBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ edgeBase.val ∨
      edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ outBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrBase.val edgeBase.val) :
    let m' := adjOffset G (lo + k) - adjOffset G lo
    let out := (((List.finRange n).drop lo).take k).flatMap
      (fun v => (adjList G v).map fun u => mkElem W u.val 0 0 0)
    ∃ cfg' io,
      (emExtractRange (W := W) (M := M) (B := B) hF).Run
        (edgeBase,
          ⟨adjOffset G lo, by have := adjOffset_le_twice_edges G (by omega : lo ≤ n); omega⟩,
          ⟨m', by have := adjOffset_le_twice_edges G hlok; omega⟩, outBase)
        cfg () cfg' io ∧
      io ≤ 3 * scanIO B m' ∧
      DiskSlice cfg'.disk B outBase.val out ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B out.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  dsimp only
  have hlen : (edgeArray W G).length = 2 * G.edgeFinset.card := edgeArray_length W G
  have hle_m : adjOffset G lo + (adjOffset G (lo + k) - adjOffset G lo) ≤ (edgeArray W G).length :=
    by
    rw [hlen]
    have h1 := adjOffset_mono G (Nat.le_add_right lo k)
    have h2 := adjOffset_le_twice_edges G hlok
    omega
  obtain ⟨cfg', io, hrun, hio, hds, hout⟩ := emExtractRange_run hB hF
    (inBase := edgeBase)
    (lo := ⟨adjOffset G lo, by have := adjOffset_le_twice_edges G (by omega : lo ≤ n); omega⟩)
    (len := ⟨adjOffset G (lo + k) - adjOffset G lo, by
      have := adjOffset_le_twice_edges G hlok; omega⟩)
    (outBase := outBase) (xs := edgeArray W G)
    (by rw [hlen]; exact hmW) hle_m (by rw [hlen]; exact hdisj) hwf hrep.2
  rw [edgeArray_drop_take_consec (W := W) G lo k] at hds hout
  exact ⟨cfg', io, hrun, hio, hds, hout⟩

/-! ### Computing degrees (`emComputeDegrees` & Preliminaries (ii)) -/

/-- Step function turning consecutive pointers `[P[lo], ..., P[lo + k]]` into degrees
`[P[lo+1] - P[lo], ..., P[lo+k] - P[lo+k-1]]` tagged with vertex index `lo + i`. -/
@[expose]
def ptrDiffStep {W : ℕ} [NeZero W] :
    (Bool × Fin W × Fin W) → EMElem W → (Bool × Fin W × Fin W) × Option (EMElem W)
  | (false, _, idx), e => ((true, e.f0, idx), none)
  | (true, prev, idx), e =>
      ((true, e.f0, finOfNat W (idx.val + 1)),
        some (mkElem W (e.f0.val - prev.val) idx.val 0 0))

private theorem stepBlock_ptrDiffStep {W : ℕ} [NeZero W] {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnW : n < W) (hmW : 2 * G.edgeFinset.card < W)
    (lo k : ℕ) (hlok : lo + k ≤ n) :
    (stepBlock (ptrDiffStep (W := W)) (false, ⟨0, NeZero.pos W⟩, ⟨lo, by omega⟩)
        (((ptrArray W G).drop lo).take (k + 1))).2 =
      (((List.finRange n).drop lo).take k).map fun v => mkElem W (G.degree v) v.val 0 0 := by
  have haux : ∀ (j : ℕ) (hj : lo + j ≤ n),
      (stepBlock (ptrDiffStep (W := W))
        (true, ⟨adjOffset G (lo + j), by
          have := adjOffset_le_twice_edges G hj; omega⟩, ⟨lo + j, by omega⟩)
        (((List.range (n + 1)).drop (lo + j + 1)).take (k - j) |>.map
          fun i => mkElem W (adjOffset G i) 0 0 0)).2 =
        (((List.finRange n).drop (lo + j)).take (k - j)).map
          fun v => mkElem W (G.degree v) v.val 0 0 := by
    intro j hj
    generalize hd : k - j = d
    induction d generalizing j with
    | zero => simp [stepBlock_nil]
    | succ d' ih =>
        have hlt : lo + j < n := by omega
        have hdrop1' : ((List.range (n + 1)).drop (lo + j + 1)).take (d' + 1) =
            (lo + j + 1) :: ((List.range (n + 1)).drop (lo + j + 1 + 1)).take d' := by
          rw [List.drop_eq_getElem_cons (by simp; omega)]
          simp [Nat.add_assoc]
        have hdrop2 : ((List.finRange n).drop (lo + j)).take (d' + 1) =
            ⟨lo + j, hlt⟩ :: ((List.finRange n).drop (lo + j + 1)).take d' := by
          rw [List.drop_eq_getElem_cons (by simp; omega)]
          simp [Nat.add_assoc]
        rw [hdrop1', hdrop2, List.map_cons, List.map_cons, stepBlock_cons]
        have hcurW : adjOffset G (lo + j + 1) < W := by
          have := adjOffset_le_twice_edges G (by omega : lo + j + 1 ≤ n); omega
        have hstep : ptrDiffStep (true, ⟨adjOffset G (lo + j), by
              have := adjOffset_le_twice_edges G hj; omega⟩, ⟨lo + j, by omega⟩)
            (mkElem W (adjOffset G (lo + j + 1)) 0 0 0) =
            ((true, ⟨adjOffset G (lo + j + 1), hcurW⟩, ⟨lo + j + 1, by omega⟩),
              some (mkElem W (G.degree ⟨lo + j, hlt⟩) (lo + j) 0 0)) := by
          unfold ptrDiffStep
          dsimp only
          have h1 : finOfNat W (lo + j + 1) = ⟨lo + j + 1, by omega⟩ := by
            ext; exact finOfNat_val (by omega)
          have h2 : finOfNat W (adjOffset G (lo + j + 1)) = ⟨adjOffset G (lo + j + 1), hcurW⟩ := by
            ext; exact finOfNat_val hcurW
          have h3 : (mkElem W (adjOffset G (lo + j + 1)) 0 0 0).f0 =
              ⟨adjOffset G (lo + j + 1), hcurW⟩ := by
            simp only [mkElem_eq_mk, h2]
          rw [h3, h1]
          simp only [adjOffset_succ G hlt, Nat.add_sub_cancel_left]
        rw [hstep]
        dsimp only
        congr 1
        have hrec := ih (j + 1) (by omega) (by omega)
        simpa only [Nat.add_assoc, show k - (j + 1) = d' by omega] using hrec
  unfold ptrArray
  rw [← List.map_drop, ← List.map_take]
  have hhead : ((List.range (n + 1)).drop lo).take (k + 1) =
      lo :: ((List.range (n + 1)).drop (lo + 1)).take k := by
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp
  rw [hhead, List.map_cons, stepBlock_cons]
  have h0W : adjOffset G lo < W := by
    have := adjOffset_le_twice_edges G (by omega : lo ≤ n); omega
  have hstep0 : ptrDiffStep (false, ⟨0, NeZero.pos W⟩, ⟨lo, by omega⟩)
      (mkElem W (adjOffset G lo) 0 0 0) =
      ((true, ⟨adjOffset G lo, h0W⟩, ⟨lo, by omega⟩), none) := by
    unfold ptrDiffStep
    have h1 : finOfNat W (adjOffset G lo) = ⟨adjOffset G lo, h0W⟩ := by
      ext; exact finOfNat_val h0W
    simp [h1]
  rw [hstep0]
  have hrec := haux 0 (by omega)
  simpa only [Nat.add_zero, Nat.sub_zero] using hrec

/-- First-order EM program extracting degrees of `k` consecutive vertices `[lo, lo + k)` from
`ptrBase` using scratch `tmpBase` and writing `[(deg v, v)]` to `outBase`. -/
@[expose]
def emExtractConsecDegs {W M B : ℕ} [NeZero W] (hF : 3 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W) Unit :=
  let prep : EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W)
      ((Fin W × Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W)) :=
    EMProg.pure fun (ptrBase, lo, k, tmpBase, outBase) =>
      ((tmpBase, finOfNat W (numBlocks B (k.val + 1)), outBase, lo),
        (ptrBase, lo, finOfNat W (k.val + 1), tmpBase))
  let scanStep : EMProg W M B (Fin W × Fin W × Fin W × Fin W) Unit :=
    (EMProg.pure fun (tmpBase, blks, outBase, lo) =>
        (tmpBase, blks, outBase, (false, (⟨0, NeZero.pos W⟩ : Fin W), lo))).comp
      ((emScanMap (W := W) (M := M) (B := B) hF (ptrDiffStep (W := W))).comp
        (EMProg.pure fun _ => ()))
  prep.comp
    (((emExtractRange (W := W) (M := M) (B := B) hF).first _).comp
      ((EMProg.pure fun (st, ()) => st).comp scanStep))

/-- **Preliminaries (ii) Operational Theorem (`emExtractConsecDegs_run`)**: computing the degrees of
`k` consecutive vertices `[lo, lo + k)` from `AdjRowRep G` requires at most `5 * scanIO B (k + 1)`
I/Os (`O(scan(k))`), independent of `n` and `m`. -/
theorem emExtractConsecDegs_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 3 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnW : n + 1 < W) (hmW : 2 * G.edgeFinset.card < W)
    {ptrBase edgeBase tmpBase outBase : Fin W} {lo k : ℕ} (hlok : lo + k ≤ n)
    (hdisj_pt : tmpBase.val + numBlocks B (n + 1) ≤ ptrBase.val ∨
      ptrBase.val + numBlocks B (n + 1) ≤ tmpBase.val)
    (hdisj_to : outBase.val + numBlocks B (k + 1) ≤ tmpBase.val ∨
      tmpBase.val + numBlocks B (k + 1) ≤ outBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrBase.val edgeBase.val) :
    let out := (((List.finRange n).drop lo).take k).map fun v => mkElem W (G.degree v) v.val 0 0
    ∃ cfg' io,
      (emExtractConsecDegs (W := W) (M := M) (B := B) hF).Run
        (ptrBase, ⟨lo, by omega⟩, ⟨k, by omega⟩, tmpBase, outBase) cfg () cfg' io ∧
      io ≤ 5 * scanIO B (k + 1) ∧
      DiskSlice cfg'.disk B outBase.val out ∧
      (∀ a, (a < tmpBase.val ∨ tmpBase.val + numBlocks B (k + 1) ≤ a) →
          (a < outBase.val ∨ outBase.val + numBlocks B out.length ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only
  have hplen : (ptrArray W G).length = n + 1 := ptrArray_length W G
  have hlo1 : lo + (k + 1) ≤ (ptrArray W G).length := by omega
  have hk1W : k + 1 < W := by omega
  have hsliceLen : (((ptrArray W G).drop lo).take (k + 1)).length = k + 1 := by
    rw [List.length_take, List.length_drop, hplen]; omega
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hds₁, hout₁⟩ := emExtractRange_run hB hF
    (inBase := ptrBase) (lo := ⟨lo, by omega⟩) (len := ⟨k + 1, hk1W⟩) (outBase := tmpBase)
    (xs := ptrArray W G) (by omega) hlo1 (by rw [hplen]; exact hdisj_pt) hwf hrep.1
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  obtain ⟨cfg₂, hrun₂, hds₂, hout₂⟩ := emScanMap_run hB hF (ptrDiffStep (W := W))
    (inBase := tmpBase) (outBase := outBase) (xs := ((ptrArray W G).drop lo).take (k + 1))
    (by omega) (by rw [hsliceLen]; exact hdisj_to) (false, ⟨0, NeZero.pos W⟩, ⟨lo, by omega⟩)
    cfg₁ hwf₁ hds₁
  have hstep_eq := stepBlock_ptrDiffStep G (by omega) hmW lo k hlok
  rw [hstep_eq] at hds₂ hout₂
  have hnb1W : numBlocks B (k + 1) < W := by
    have := numBlocks_le_self (B := B) (N := k + 1) hB; omega
  have hfn1 : finOfNat W (k + 1) = ⟨k + 1, hk1W⟩ := by ext; exact finOfNat_val hk1W
  have hfn2 : finOfNat W (numBlocks B (k + 1)) = ⟨numBlocks B (k + 1), hnb1W⟩ := by
    ext; exact finOfNat_val hnb1W
  have hrun₂' := hrun₂
  simp only [hsliceLen] at hrun₂'
  have hio_tot : io₁ + (numBlocks B (k + 1) + numBlocks B (stepBlock (ptrDiffStep (W := W))
      (false, ⟨0, NeZero.pos W⟩, ⟨lo, by omega⟩)
      (((ptrArray W G).drop lo).take (k + 1))).2.length) ≤ 5 * scanIO B (k + 1) := by
    dsimp only at hio₁
    have h1 : numBlocks B (k + 1) ≤ scanIO B (k + 1) := numBlocks_le_scanIO B (k + 1)
    have h2 : (stepBlock (ptrDiffStep (W := W))
        (false, ⟨0, NeZero.pos W⟩, ⟨lo, by omega⟩)
        (((ptrArray W G).drop lo).take (k + 1))).2.length ≤ k + 1 := by
      rw [hstep_eq, List.length_map, List.length_take, List.length_drop, List.length_finRange]
      omega
    have h3 : numBlocks B (stepBlock (ptrDiffStep (W := W))
        (false, ⟨0, NeZero.pos W⟩, ⟨lo, by omega⟩)
        (((ptrArray W G).drop lo).take (k + 1))).2.length ≤ scanIO B (k + 1) :=
      (numBlocks_mono h2).trans (numBlocks_le_scanIO B (k + 1))
    omega
  refine ⟨cfg₂, _, ?_, hio_tot, hds₂, fun a ha1 ha2 => ?_⟩
  · dsimp only [emExtractConsecDegs]
    set io₂ := numBlocks B (k + 1) + numBlocks B (stepBlock (ptrDiffStep (W := W))
      (false, ⟨0, NeZero.pos W⟩, ⟨lo, by omega⟩)
      (((ptrArray W G).drop lo).take (k + 1))).2.length
    rw [← Nat.zero_add (io₁ + io₂)]
    refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
    simp only [hfn1, hfn2]
    refine EMProg.run_comp hwf (EMProg.run_first _ hrun₁) ?_
    rw [← Nat.zero_add io₂]
    refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
    rw [← Nat.zero_add io₂]
    refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
    rw [← Nat.add_zero io₂]
    exact EMProg.run_comp hwf₁ hrun₂' (EMProg.run_pure _ _ cfg₂)
  · rw [hout₂ a ha2, hout₁ a (by rwa [hsliceLen])]

/-- Direct full-graph degree array `[(deg v, v, 0, 0)]` of length `n`. -/
@[expose]
def degArray (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (EMElem W) :=
  (List.finRange n).map fun v => mkElem W (G.degree v) v.val 0 0

theorem degArray_length (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (degArray W G).length = n := by
  simp [degArray]

/-- Computing all `n` vertex degrees directly from `ptrBase` in `≤ 2 * scanIO B (n + 1)` I/Os. -/
theorem emComputeDegrees_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 3 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnW : n + 1 < W) (hmW : 2 * G.edgeFinset.card < W)
    {ptrBase outBase : Fin W}
    (hdisj : outBase.val + numBlocks B (n + 1) ≤ ptrBase.val ∨
      ptrBase.val + numBlocks B (n + 1) ≤ outBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hptr : DiskSlice cfg.disk B ptrBase.val (ptrArray W G)) :
    ∃ cfg' io,
      (emScanMap (W := W) (M := M) (B := B) hF (ptrDiffStep (W := W))).Run
        (ptrBase, ⟨numBlocks B (n + 1), by
            have := numBlocks_le_self (B := B) (N := n + 1) hB; omega⟩,
          outBase, (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)) cfg
        ((stepBlock (ptrDiffStep (W := W)) (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
          (ptrArray W G)).1, ⟨n, by omega⟩) cfg' io ∧
      io ≤ 2 * scanIO B (n + 1) ∧
      DiskSlice cfg'.disk B outBase.val (degArray W G) ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B n ≤ a → cfg'.disk a = cfg.disk a) := by
  have hplen : (ptrArray W G).length = n + 1 := ptrArray_length W G
  obtain ⟨cfg', hrun, hds, hout⟩ := emScanMap_run hB hF (ptrDiffStep (W := W))
    (inBase := ptrBase) (outBase := outBase) (xs := ptrArray W G)
    (by omega) (by rw [hplen]; exact hdisj) (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
    cfg hwf hptr
  have heq : (stepBlock (ptrDiffStep (W := W)) (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
      (ptrArray W G)).2 = degArray W G := by
    have h := stepBlock_ptrDiffStep (W := W) G (by omega) hmW 0 n (by omega)
    rw [List.drop_zero, List.take_of_length_le (by rw [ptrArray_length]),
      List.drop_zero, List.take_of_length_le (by simp)] at h
    exact h
  have hlen_out : (stepBlock (ptrDiffStep (W := W)) (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
      (ptrArray W G)).2.length = n := by rw [heq, degArray_length]
  have hio : numBlocks B (ptrArray W G).length + numBlocks B (stepBlock (ptrDiffStep (W := W))
      (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) (ptrArray W G)).2.length ≤
      2 * scanIO B (n + 1) := by
    rw [hplen, hlen_out]
    have h1 := numBlocks_le_scanIO B (n + 1)
    have h2 := (numBlocks_mono (B := B) (by omega : n ≤ n + 1)).trans
      (numBlocks_le_scanIO B (n + 1))
    omega
  refine ⟨cfg', _, ?_, hio, by rwa [heq] at hds, by rwa [heq, degArray_length] at hout⟩
  simpa only [hplen, hlen_out] using hrun

/-! ### Materializing directed edges from `AdjRowRep` (`emMaterializeDirEdges`) -/

/-- Two-stream step function combining `ptrArray W G` (left) and `edgeArray W G` (right) into
`dirEdgeArray W G` (`(v, u, 0, 0)`). State: `(started, curV, curPos)`. -/
@[expose]
def matDirStep {W : ℕ} [NeZero W] :
    (Bool × Fin W × Fin W) → Option (EMElem W) → Option (EMElem W) →
      (Bool × Fin W × Fin W) × Bool × Bool × Option (EMElem W)
  | (false, v, pos), some _, _ => ((true, v, pos), true, false, none)
  | (false, v, pos), none, _ => ((false, v, pos), false, true, none)
  | (true, v, pos), some pNext, some u =>
      if pos.val < pNext.f0.val then
        ((true, v, finOfNat W (pos.val + 1)), false, true, some (mkElem W v.val u.f0.val 0 0))
      else
        ((true, finOfNat W (v.val + 1), pos), true, false, none)
  | (true, v, pos), some _, none => ((true, finOfNat W (v.val + 1), pos), true, false, none)
  | (true, v, pos), none, some _ => ((true, v, pos), false, true, none)
  | (true, v, pos), none, none => ((true, v, pos), false, false, none)

private theorem runTwoStream_matDirStep {W : ℕ} [NeZero W] {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnW : n + 1 < W) (hmW : 2 * G.edgeFinset.card < W) :
    (runTwoStream (matDirStep (W := W)) (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
      (ptrArray W G) (edgeArray W G)).2 = dirEdgeArray W G := by
  have hloop : ∀ (v : ℕ) (hv : v ≤ n) (rest : List (Fin n))
      (hrest : (∀ hvlt : v < n, rest.length ≤ G.degree ⟨v, hvlt⟩) ∧ (v = n → rest = [])),
      let remPtrs := ((List.range (n + 1)).drop (v + 1)).map fun i =>
        mkElem W (adjOffset G i) 0 0 0
      let remEdges := rest.map (fun u => mkElem W u.val 0 0 0) ++
        ((List.finRange n).drop (v + 1)).flatMap
          (fun w => (adjList G w).map fun u => mkElem W u.val 0 0 0)
      let pos := if _ : v < n then adjOffset G (v + 1) - rest.length else adjOffset G n
      (runTwoStream (matDirStep (W := W))
        (true, ⟨v, by omega⟩, ⟨pos, by
          dsimp only [pos]; split_ifs with hlt
          · have := adjOffset_le_twice_edges G (by omega : v + 1 ≤ n); omega
          · rw [adjOffset_n]; exact hmW⟩) remPtrs remEdges).2 =
        rest.map (fun u => mkElem W v u.val 0 0) ++
        ((List.finRange n).drop (v + 1)).flatMap
          (fun w => (adjList G w).map fun u => mkElem W w.val u.val 0 0) := by
    intro v
    generalize hd : n - v = d
    induction d generalizing v with
    | zero =>
        intro hv rest hrest
        have hvn : v = n := by omega
        subst v
        rcases hrest with ⟨_, hnil⟩
        have hr : rest = [] := hnil rfl
        subst hr
        simp [runTwoStream_nil_nil,
          List.drop_eq_nil_of_le (show (List.range (n + 1)).length ≤ n + 1 by simp),
          List.drop_eq_nil_of_le (show (List.finRange n).length ≤ n + 1 by simp)]
    | succ d' ih =>
        intro hv rest hrest
        have hvlt : v < n := by omega
        induction rest with
        | nil =>
            dsimp only
            simp only [hvlt, ↓reduceDIte, List.length_nil, Nat.sub_zero, List.map_nil,
              List.nil_append]
            have hptr_cons : ((List.range (n + 1)).drop (v + 1)).map
                (fun i => mkElem W (adjOffset G i) 0 0 0) =
                mkElem W (adjOffset G (v + 1)) 0 0 0 ::
                  ((List.range (n + 1)).drop (v + 2)).map
                    (fun i => mkElem W (adjOffset G i) 0 0 0) := by
              rw [List.drop_eq_getElem_cons (by simp; omega)]
              simp [Nat.add_assoc]
            have hpW : adjOffset G (v + 1) < W := by
              have := adjOffset_le_twice_edges G (by omega : v + 1 ≤ n); omega
            have hp_f0 : (mkElem W (adjOffset G (v + 1)) 0 0 0).f0.val = adjOffset G (v + 1) := by
              simp [finOfNat_val hpW]
            have hv1W : v + 1 < W := by omega
            have hfn_v : finOfNat W (v + 1) = ⟨v + 1, hv1W⟩ := by ext; exact finOfNat_val hv1W
            by_cases hv1 : v + 1 < n
            · have hrec := ih (v + 1) (by omega) (by omega) (adjList G ⟨v + 1, hv1⟩)
                ⟨fun _ => by rw [adjList_length], fun h => by omega⟩
              have hdrop_fin : (List.finRange n).drop (v + 1) =
                  ⟨v + 1, hv1⟩ :: (List.finRange n).drop (v + 2) := by
                rw [List.drop_eq_getElem_cons (by simp; omega)]
                simp [Nat.add_assoc]
              have hpos_eq : adjOffset G (v + 1 + 1) - (adjList G ⟨v + 1, hv1⟩).length =
                  adjOffset G (v + 1) := by
                rw [adjList_length, adjOffset_succ G hv1]; omega
              rw [hptr_cons, hdrop_fin, List.flatMap_cons, List.flatMap_cons]
              cases hrem : ((adjList G ⟨v + 1, hv1⟩).map (fun u => mkElem W u.val 0 0 0) ++
                  ((List.finRange n).drop (v + 2)).flatMap
                    (fun w => (adjList G w).map fun u => mkElem W u.val 0 0 0)) with
              | nil =>
                  rw [runTwoStream_cons_nil]
                  simp only [matDirStep, hfn_v]
                  simpa only [hv1, ↓reduceDIte, hpos_eq, hrem] using hrec
              | cons e et =>
                  rw [runTwoStream_cons_cons]
                  simp only [matDirStep, hp_f0, lt_irrefl, ↓reduceIte, Bool.true_or,
                    Bool.false_eq_true, hfn_v]
                  simpa only [hv1, ↓reduceDIte, hpos_eq, hrem] using hrec
            · have hvn : v + 1 = n := by omega
              have hrec := ih (v + 1) (by omega) (by omega) [] ⟨fun h => by omega, fun _ => rfl⟩
              rw [hptr_cons]
              have hdrop_nil : (List.finRange n).drop (v + 1) = [] :=
                List.drop_eq_nil_of_le (by simp; omega)
              rw [hdrop_nil, List.flatMap_nil, List.flatMap_nil, runTwoStream_cons_nil]
              simp only [matDirStep, hfn_v]
              have hdrop_r : (List.range (n + 1)).drop (v + 2) = [] :=
                List.drop_eq_nil_of_le (by simp; omega)
              have hdrop_r' : (List.range (n + 1)).drop (n + 1) = [] :=
                List.drop_eq_nil_of_le (by simp)
              have hdrop_f' : (List.finRange n).drop (n + 1) = [] :=
                List.drop_eq_nil_of_le (by simp)
              simpa only [hvn, lt_irrefl, ↓reduceDIte, hdrop_r, hdrop_r', hdrop_f', List.map_nil,
                List.flatMap_nil, List.nil_append] using hrec
        | cons u ut ihu =>
            dsimp only
            simp only [hvlt, ↓reduceDIte, List.length_cons, List.map_cons, List.cons_append]
            have hptr_cons : ((List.range (n + 1)).drop (v + 1)).map
                (fun i => mkElem W (adjOffset G i) 0 0 0) =
                mkElem W (adjOffset G (v + 1)) 0 0 0 ::
                  ((List.range (n + 1)).drop (v + 2)).map
                    (fun i => mkElem W (adjOffset G i) 0 0 0) := by
              rw [List.drop_eq_getElem_cons (by simp; omega)]
              simp [Nat.add_assoc]
            have hpW : adjOffset G (v + 1) < W := by
              have := adjOffset_le_twice_edges G (by omega : v + 1 ≤ n); omega
            have hp_f0 : (mkElem W (adjOffset G (v + 1)) 0 0 0).f0.val = adjOffset G (v + 1) := by
              simp [finOfNat_val hpW]
            have hdeg_le : ut.length + 1 ≤ G.degree ⟨v, hvlt⟩ := by
              simpa [List.length_cons] using hrest.1 hvlt
            have hlt_pos : adjOffset G (v + 1) - (ut.length + 1) < adjOffset G (v + 1) := by
              rw [adjOffset_succ G hvlt]; omega
            have hsucc_pos : adjOffset G (v + 1) - (ut.length + 1) + 1 =
                adjOffset G (v + 1) - ut.length := by
              rw [adjOffset_succ G hvlt]; omega
            have hfn_pos : finOfNat W (adjOffset G (v + 1) - (ut.length + 1) + 1) =
                ⟨adjOffset G (v + 1) - ut.length, by omega⟩ := by
              ext; rw [finOfNat_val (by omega), hsucc_pos]
            have huW : u.val < W := by omega
            have hu_eq : (mkElem W u.val 0 0 0).f0.val = u.val := by
              simp [finOfNat_val huW]
            rw [hptr_cons, runTwoStream_cons_cons]
            simp only [matDirStep, hp_f0, hlt_pos, ↓reduceIte, Bool.or_false, Bool.not_true,
              Bool.false_eq_true, hfn_pos, hu_eq]
            congr 1
            have hrec := ihu ⟨fun _ => by omega, fun h => by omega⟩
            simpa only [hvlt, ↓reduceDIte, hptr_cons] using hrec
  unfold ptrArray edgeArray dirEdgeArray
  have hptr0 : ((List.range (n + 1)).map fun i => mkElem W (adjOffset G i) 0 0 0) =
      mkElem W (adjOffset G 0) 0 0 0 ::
        ((List.range (n + 1)).drop 1).map fun i => mkElem W (adjOffset G i) 0 0 0 := by
    have hr : List.range (n + 1) = 0 :: (List.range (n + 1)).drop 1 := by
      rw [List.range_succ_eq_map]; simp
    conv_lhs => rw [hr]
    rfl
  rw [hptr0]
  by_cases hn0 : n = 0
  · subst hn0
    simp [runTwoStream_cons_nil, runTwoStream_nil_nil, matDirStep]
  · have h0lt : 0 < n := Nat.pos_of_ne_zero hn0
    have hfin0 : List.finRange n = ⟨0, h0lt⟩ :: (List.finRange n).drop 1 := by
      conv_lhs =>
        rw [← List.drop_zero (l := List.finRange n), List.drop_eq_getElem_cons (by simp; omega)]
      simp
    have hrec := hloop 0 (by omega) (adjList G ⟨0, h0lt⟩)
      ⟨fun _ => by rw [adjList_length], fun h => by omega⟩
    have hpos0 : adjOffset G 1 - (adjList G ⟨0, h0lt⟩).length = 0 := by
      rw [adjList_length, adjOffset_succ G h0lt, adjOffset_zero]; omega
    rw [hfin0, List.flatMap_cons, List.flatMap_cons]
    cases hedge : ((adjList G ⟨0, h0lt⟩).map (fun u => mkElem W u.val 0 0 0) ++
        ((List.finRange n).drop 1).flatMap
          (fun w => (adjList G w).map fun u => mkElem W u.val 0 0 0)) with
    | nil =>
        rw [runTwoStream_cons_nil]
        simp only [matDirStep]
        simpa only [h0lt, ↓reduceDIte, hpos0, hedge] using hrec
    | cons e et =>
        rw [runTwoStream_cons_cons]
        simp only [matDirStep, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
        simpa only [h0lt, ↓reduceDIte, hpos0, hedge] using hrec

/-- **Materializing directed edges (`emMaterializeDirEdges_run`)**: from `AdjRowRep G` at
`(ptrBase, edgeBase)`, writes `dirEdgeArray W G` to `outBase` in at most
`3 * scanIO B (n + 2 * m + 1)` I/Os. -/
theorem emMaterializeDirEdges_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 4 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnmW : n + 1 + 2 * G.edgeFinset.card < W)
    {ptrBase edgeBase outBase : Fin W}
    (hdisjP : outBase.val + numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ ptrBase.val ∨
      ptrBase.val + numBlocks B (n + 1) ≤ outBase.val)
    (hdisjE : outBase.val + numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ edgeBase.val ∨
      edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ outBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrBase.val edgeBase.val) :
    ∃ cfg' io,
      (emTwoStream (W := W) (M := M) (B := B) hF (matDirStep (W := W))).Run
        (ptrBase, ⟨numBlocks B (n + 1), by
            have := numBlocks_le_self (B := B) (N := n + 1) hB; omega⟩,
          edgeBase, ⟨numBlocks B (2 * G.edgeFinset.card), by
            have := numBlocks_le_self (B := B) (N := 2 * G.edgeFinset.card) hB; omega⟩,
          outBase, (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))
        cfg
        ((runTwoStream (matDirStep (W := W)) (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
          (ptrArray W G) (edgeArray W G)).1, ⟨2 * G.edgeFinset.card, by omega⟩) cfg' io ∧
      io ≤ 3 * scanIO B (n + 2 * G.edgeFinset.card + 1) ∧
      DiskSlice cfg'.disk B outBase.val (dirEdgeArray W G) ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ a →
        cfg'.disk a = cfg.disk a) := by
  have hplen := ptrArray_length W G
  have helen := edgeArray_length W G
  obtain ⟨cfg', hrun, hds, hout⟩ := emTwoStream_run hB hF (matDirStep (W := W))
    (baseL := ptrBase) (baseR := edgeBase) (outBase := outBase)
    (xs := ptrArray W G) (ys := edgeArray W G)
    (by rw [hplen, helen]; exact hnmW) (by rw [hplen, helen]; exact hdisjP)
    (by rw [hplen, helen]; exact hdisjE) (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
    cfg hwf hrep.1 hrep.2
  have heq := runTwoStream_matDirStep (W := W) G (by omega) (by omega)
  have houtLen : (runTwoStream (matDirStep (W := W)) (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
      (ptrArray W G) (edgeArray W G)).2.length = 2 * G.edgeFinset.card := by
    rw [heq, dirEdgeArray_length]
  have hio : numBlocks B (ptrArray W G).length + numBlocks B (edgeArray W G).length +
      numBlocks B (runTwoStream (matDirStep (W := W)) (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
        (ptrArray W G) (edgeArray W G)).2.length ≤
      3 * scanIO B (n + 2 * G.edgeFinset.card + 1) := by
    rw [hplen, helen, houtLen]
    have h1 := (numBlocks_mono (B := B) (by omega : n + 1 ≤ n + 2 * G.edgeFinset.card + 1)).trans
      (numBlocks_le_scanIO B _)
    have h2 := (numBlocks_mono (B := B) (by omega : 2 * G.edgeFinset.card ≤
      n + 2 * G.edgeFinset.card + 1)).trans (numBlocks_le_scanIO B _)
    omega
  refine ⟨cfg', _, ?_, hio, by rwa [heq] at hds, by rwa [heq, dirEdgeArray_length] at hout⟩
  simpa only [hplen, helen, houtLen] using hrun

/-! ### Degree ordering (`emDegOrder`) and inverse rank table -/

/-- Canonical rank table `[(v, σ⁻¹(v), 0, 0)]` of length `n` for a bijection `σ : Fin n ≃ Fin n`. -/
@[expose]
def rankArray (W : ℕ) [NeZero W] {n : ℕ} (σ : Fin n ≃ Fin n) : List (EMElem W) :=
  (List.finRange n).map fun v => mkElem W v.val (σ.symm v).val 0 0

theorem rankArray_length (W : ℕ) [NeZero W] {n : ℕ} (σ : Fin n ≃ Fin n) :
    (rankArray W σ).length = n := by
  simp [rankArray]

theorem rankArray_eq_map (W : ℕ) [NeZero W] {n : ℕ} (σ : Fin n ≃ Fin n) :
    rankArray W σ = (List.finRange n).map fun v => mkElem W v.val (σ.symm v).val 0 0 := rfl

/-- Attach sequential rank `r = 0, 1, ..., n - 1` to sorted degree records `(deg, v)` producing
`(v, r, 0, 0)`. -/
@[expose]
def attachRankStep {W : ℕ} [NeZero W] :
    Fin W → EMElem W → Fin W × Option (EMElem W) :=
  fun r e => (finOfNat W (r.val + 1), some (mkElem W e.f1.val r.val 0 0))

theorem attachRankStep_eval {W : ℕ} [NeZero W] (r : Fin W) (e : EMElem W) :
    attachRankStep r e = (finOfNat W (r.val + 1), some (mkElem W e.f1.val r.val 0 0)) := rfl

private theorem stepBlock_attachRank {W : ℕ} [NeZero W] (xs : List (EMElem W)) (r0 : ℕ)
    (hrW : r0 + xs.length < W) :
    (stepBlock (attachRankStep (W := W)) ⟨r0, by omega⟩ xs).2 =
      (List.finRange xs.length).map fun i =>
        mkElem W (xs[i.val]).f1.val (r0 + i.val) 0 0 := by
  induction xs generalizing r0 with
  | nil => simp [stepBlock_nil]
  | cons x xt ih =>
      simp only [List.length_cons] at hrW
      rw [stepBlock_cons]
      have hfn : finOfNat W (r0 + 1) = ⟨r0 + 1, by omega⟩ := by ext; exact finOfNat_val (by omega)
      simp only [attachRankStep, hfn, List.length_cons, List.finRange_succ, List.map_cons,
        List.map_map, Fin.val_zero, Nat.add_zero, List.getElem_cons_zero]
      congr 1
      rw [ih (r0 + 1) (by omega)]
      apply List.map_congr_left
      intro i _
      simp [Nat.add_assoc, Nat.add_comm 1 i.val]

/-- Extract a bijection `σ : Fin n ≃ Fin n` from any permutation `ys` of `degArray W G`. -/
private theorem equiv_of_perm_degArray {W : ℕ} [NeZero W] {n : ℕ} (hnW : n < W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {ys : List (EMElem W)}
    (hperm : ys.Perm (degArray W G)) :
    ∃ σ : Fin n ≃ Fin n,
      ∀ i : Fin n, ys[i.val]'(by rw [hperm.length_eq, degArray_length]; exact i.isLt) =
        mkElem W (G.degree (σ i)) (σ i).val 0 0 := by
  have hlen : ys.length = n := by rw [hperm.length_eq, degArray_length]
  have hmem : ∀ i : Fin n, ∃ v : Fin n, ys[i.val]'(by omega) = mkElem W (G.degree v) v.val 0 0 := by
    intro i
    have hm := hperm.subset (List.getElem_mem (by omega : i.val < ys.length))
    unfold degArray at hm
    simp only [List.mem_map, List.mem_finRange, true_and] at hm
    obtain ⟨v, hv⟩ := hm
    exact ⟨v, hv.symm⟩
  let f : Fin n → Fin n := fun i =>
    ⟨(ys[i.val]'(by omega)).f1.val, by
      obtain ⟨v, hv⟩ := hmem i
      rw [hv]; simp [finOfNat_val (by omega : v.val < W)]⟩
  have hf_spec : ∀ i : Fin n, ys[i.val]'(by omega) = mkElem W (G.degree (f i)) (f i).val 0 0 := by
    intro i
    obtain ⟨v, hv⟩ := hmem i
    have hfv : f i = v := by
      ext; dsimp only [f]; rw [hv]; simp [finOfNat_val (by omega : v.val < W)]
    rw [hfv]; exact hv
  have hnodup : ys.Nodup := by
    rw [hperm.nodup_iff]
    unfold degArray
    refine (List.nodup_finRange n).map fun a b hab => ?_
    have h1 := congrArg (fun e : EMElem W => e.f1.val) hab
    simp only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
      finOfNat_val (by omega : b.val < W)] at h1
    exact Fin.ext h1
  have hinj : Function.Injective f := by
    intro i j hij
    have heq : ys[i.val]'(by omega) = ys[j.val]'(by omega) := by
      rw [hf_spec i, hf_spec j, hij]
    have hval := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) heq
    exact Fin.ext (by simpa using congrArg Fin.val hval)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf_spec⟩

/-- First-order EM program computing a degree ordering (`asc = true` non-decreasing, `asc = false`
non-increasing) and its inverse rank table `rankArray W σ` from `ptrBase`.
Input: `(ptrBase, n, bufDeg, bufOrd, bufTmp, bufScr, bufRank)`. -/
@[expose]
def emDegOrder {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) (asc : Bool) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) Unit :=
  let leOrd : EMElem W → EMElem W → Bool := if asc then leF0F1 else leF0F1Desc
  let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  let s1 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (ptrBase, n, bufDeg, _, _, _, _) := inp
        (inp, (ptrBase, finOfNat W (numBlocks B (n.val + 1)), bufDeg,
          (false, (⟨0, NeZero.pos W⟩ : Fin W), (⟨0, NeZero.pos W⟩ : Fin W))))).comp
      (((emScanMap (W := W) (M := M) (B := B) (by omega) (ptrDiffStep (W := W))).first In).comp
        (EMProg.pure fun (inp, _) => inp))
  let s2 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (_, n, bufDeg, bufOrd, _, bufScr, _) := inp
        (inp, (bufDeg, finOfNat W (numBlocks B n.val), bufScr, bufOrd))).comp
      (((emSort (W := W) (M := M) (B := B) leOrd).first In).comp
        (EMProg.pure fun (inp, _) => inp))
  let s3 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (_, n, _, bufOrd, bufTmp, _, _) := inp
        (inp, (bufOrd, finOfNat W (numBlocks B n.val), bufTmp, (⟨0, NeZero.pos W⟩ : Fin W)))).comp
      (((emScanMap (W := W) (M := M) (B := B) (by omega) (attachRankStep (W := W))).first In).comp
        (EMProg.pure fun (inp, _) => inp))
  let s4 : EMProg W M B In Unit :=
    (EMProg.pure fun inp =>
        let (_, n, _, _, bufTmp, bufScr, bufRank) := inp
        (bufTmp, finOfNat W (numBlocks B n.val), bufScr, bufRank)).comp
      (emSort (W := W) (M := M) (B := B) (leF0 (W := W)))
  s1.comp (s2.comp (s3.comp s4))

/-- **Operational Degree Ordering Theorem (`emDegOrder_run`)**: given `ptrArray W G` at `ptrBase`
and five pairwise disjoint `numBlocks B (n + 1)`-block buffers (`bufDeg`, `bufOrd`, `bufTmp`,
`bufScr`, `bufRank`, with `bufDeg` disjoint from `ptrBase`), computes a degree ordering
`σ : Fin n ≃ Fin n` (`IsNonDecreasingDeg G σ` when `asc = true`, `IsNonIncreasingDeg G σ` when
`asc = false`), writing the sorted degree list to `bufOrd` and `rankArray W σ` to `bufRank` in at
most `16 * sortIO M B (n + 1)` I/Os. -/
theorem emDegOrder_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B) (asc : Bool)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnW : n + 1 < W) (hmW : 2 * G.edgeFinset.card < W)
    {ptrBase bufDeg bufOrd bufTmp bufScr bufRank : Fin W}
    (hdisj_pd : bufDeg.val + numBlocks B (n + 1) ≤ ptrBase.val ∨
      ptrBase.val + numBlocks B (n + 1) ≤ bufDeg.val)
    (hdisj_do : bufOrd.val + numBlocks B n ≤ bufDeg.val ∨
      bufDeg.val + numBlocks B n ≤ bufOrd.val)
    (hdisj_ds : bufScr.val + numBlocks B n ≤ bufDeg.val ∨
      bufDeg.val + numBlocks B n ≤ bufScr.val)
    (hdisj_so : bufOrd.val + numBlocks B n ≤ bufScr.val ∨
      bufScr.val + numBlocks B n ≤ bufOrd.val)
    (hdisj_ot : bufTmp.val + numBlocks B n ≤ bufOrd.val ∨
      bufOrd.val + numBlocks B n ≤ bufTmp.val)
    (hdisj_tr : bufRank.val + numBlocks B n ≤ bufTmp.val ∨
      bufTmp.val + numBlocks B n ≤ bufRank.val)
    (hdisj_ts : bufScr.val + numBlocks B n ≤ bufTmp.val ∨
      bufTmp.val + numBlocks B n ≤ bufScr.val)
    (hdisj_sr : bufRank.val + numBlocks B n ≤ bufScr.val ∨
      bufScr.val + numBlocks B n ≤ bufRank.val)
    (hdisj_or : bufRank.val + numBlocks B n ≤ bufOrd.val ∨
      bufOrd.val + numBlocks B n ≤ bufRank.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hptr : DiskSlice cfg.disk B ptrBase.val (ptrArray W G)) :
    ∃ (σ : Fin n ≃ Fin n) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emDegOrder (W := W) (M := M) (B := B) hF asc).Run
        (ptrBase, ⟨n, by omega⟩, bufDeg, bufOrd, bufTmp, bufScr, bufRank) cfg () cfg' io ∧
      io ≤ 16 * sortIO M B (n + 1) ∧
      (if asc then IsNonDecreasingDeg G σ else IsNonIncreasingDeg G σ) ∧
      DiskSlice cfg'.disk B bufOrd.val
        ((List.finRange n).map fun i => mkElem W (G.degree (σ i)) (σ i).val 0 0) ∧
      DiskSlice cfg'.disk B bufRank.val (rankArray W σ) ∧
      (∀ a,
        (a < bufDeg.val ∨ bufDeg.val + numBlocks B n ≤ a) →
        (a < bufOrd.val ∨ bufOrd.val + numBlocks B n ≤ a) →
        (a < bufTmp.val ∨ bufTmp.val + numBlocks B n ≤ a) →
        (a < bufScr.val ∨ bufScr.val + numBlocks B n ≤ a) →
        (a < bufRank.val ∨ bufRank.val + numBlocks B n ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  have hnb1W : numBlocks B (n + 1) < W := by
    have := numBlocks_le_self (B := B) (N := n + 1) hB; omega
  have hnbW : numBlocks B n < W := by
    have := numBlocks_le_self (B := B) (N := n) hB; omega
  have hfn1 : finOfNat W (numBlocks B (n + 1)) = ⟨numBlocks B (n + 1), hnb1W⟩ := by
    ext; exact finOfNat_val hnb1W
  have hfn0 : finOfNat W (numBlocks B n) = ⟨numBlocks B n, hnbW⟩ := by
    ext; exact finOfNat_val hnbW
  -- Step 1: compute degrees into bufDeg
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hds₁, hout₁⟩ :=
    emComputeDegrees_run hB (by omega) G hnW hmW hdisj_pd hwf hptr
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  -- Step 2: sort degrees into bufOrd
  let leOrd : EMElem W → EMElem W → Bool := if asc then leF0F1 else leF0F1Desc
  have htrans_ord : ∀ a b c, leOrd a b = true → leOrd b c = true → leOrd a c = true := by
    dsimp only [leOrd]; cases asc <;> [exact leF0F1Desc_trans; exact leF0F1_trans]
  have htotal_ord : ∀ a b, leOrd a b = true ∨ leOrd b a = true := by
    dsimp only [leOrd]; cases asc <;> [exact leF0F1Desc_total; exact leF0F1_total]
  have hdl := degArray_length W G
  obtain ⟨ysOrd, cfg₂, io₂, hrun₂, hio₂, hpermOrd, hpwOrd, hds₂, hout₂⟩ :=
    emSort_run hB hF leOrd htrans_ord htotal_ord (by rw [hdl]; omega)
      (by rw [hdl]; exact hdisj_do) (by rw [hdl]; exact hdisj_ds)
      (by rw [hdl]; exact hdisj_so) hwf₁ hds₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hysOrd_len : ysOrd.length = n := by rw [hpermOrd.length_eq, hdl]
  obtain ⟨σ, hσ⟩ := equiv_of_perm_degArray (by omega) G hpermOrd
  have hysOrd_eq : ysOrd = (List.finRange n).map fun i =>
      mkElem W (G.degree (σ i)) (σ i).val 0 0 := by
    apply List.ext_getElem
    · simp [hysOrd_len]
    · intro i hi1 hi2
      have hin : i < n := by omega
      rw [List.getElem_map]
      have hfr : (List.finRange n)[i]'(by simp [hin]) = ⟨i, hin⟩ := by simp
      rw [hfr]
      exact hσ ⟨i, hin⟩
  have hdegOrd : if asc then IsNonDecreasingDeg G σ else IsNonIncreasingDeg G σ := by
    have hp := hpwOrd
    rw [hysOrd_eq, List.pairwise_map] at hp
    have hrel : ∀ i j : Fin n, i < j →
        leOrd (mkElem W (G.degree (σ i)) (σ i).val 0 0)
          (mkElem W (G.degree (σ j)) (σ j).val 0 0) = true := by
      intro i j hij
      have h := List.pairwise_iff_getElem.mp hp i.val j.val (by simp) (by simp) hij
      have hfi : (List.finRange n)[i.val]'(by simp) = i := by simp
      have hfj : (List.finRange n)[j.val]'(by simp) = j := by simp
      rwa [hfi, hfj] at h
    have hdegW : ∀ v : Fin n, G.degree v < W := fun v => by
      have := G.degree_lt_card_verts v
      simp only [Fintype.card_fin] at this; omega
    cases asc with
    | true =>
        intro i j hij
        by_cases heq : i = j
        · subst heq; exact le_rfl
        · have h := hrel i j (lt_of_le_of_ne hij heq)
          simp only [leOrd, ↓reduceIte, leF0F1, decide_eq_true_eq, mkElem_eq_mk,
            finOfNat_val (hdegW (σ i)), finOfNat_val (hdegW (σ j))] at h
          dsimp only; omega
    | false =>
        intro i j hij
        by_cases heq : i = j
        · subst heq; exact le_rfl
        · have h := hrel i j (lt_of_le_of_ne hij heq)
          simp only [leOrd, Bool.false_eq_true, ↓reduceIte, leF0F1Desc, decide_eq_true_eq,
            mkElem_eq_mk,
            finOfNat_val (hdegW (σ i)), finOfNat_val (hdegW (σ j))] at h
          dsimp only; omega
  -- Step 3: attach rank r = 0..n-1 into bufTmp
  obtain ⟨cfg₃, hrun₃, hds₃, hout₃⟩ :=
    emScanMap_run hB (by omega) (attachRankStep (W := W))
      (inBase := bufOrd) (outBase := bufTmp) (xs := ysOrd) (by omega)
      (by rw [hysOrd_len]; exact hdisj_ot) ⟨0, NeZero.pos W⟩ cfg₂ hwf₂ hds₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  set tmpList := (stepBlock (attachRankStep (W := W)) ⟨0, NeZero.pos W⟩ ysOrd).2
  have htmp_eq : tmpList = (List.finRange n).map fun r => mkElem W (σ r).val r.val 0 0 := by
    dsimp only [tmpList]
    rw [stepBlock_attachRank ysOrd 0 (by omega)]
    apply List.ext_getElem
    · simp [hysOrd_len]
    · intro i hi1 hi2
      have hin : i < n := by
        simp only [List.length_map, List.length_finRange, hysOrd_len] at hi1; exact hi1
      have hsi := hσ ⟨i, hin⟩
      dsimp only at hsi
      have hvW : (σ ⟨i, hin⟩).val < W := by omega
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Nat.zero_add]
      rw [hsi]
      simp [finOfNat_val hvW]
  have htmp_len : tmpList.length = n := by rw [htmp_eq]; simp
  -- Step 4: sort tmpList by f0 into bufRank to obtain rankArray W σ
  obtain ⟨ysRank, cfg₄, io₄, hrun₄, hio₄, hpermRank, hpwRank, hds₄, hout₄⟩ :=
    emSort_run hB hF (leF0 (W := W)) leF0_trans leF0_total (by omega)
      (by rw [htmp_len]; exact hdisj_tr) (by rw [htmp_len]; exact hdisj_ts)
      (by rw [htmp_len]; exact hdisj_sr) hwf₃ hds₃
  have hperm_rank : ysRank.Perm (rankArray W σ) := by
    refine hpermRank.trans ?_
    rw [htmp_eq]
    unfold rankArray
    have hperm_fin : ((List.finRange n).map σ).Perm (List.finRange n) := by
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective)
        (List.nodup_finRange n)]
      intro v
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨σ.symm v, σ.apply_symm_apply v⟩
    have h1 := hperm_fin.map (fun v : Fin n => mkElem W v.val (σ.symm v).val 0 0)
    rw [List.map_map] at h1
    have h2 : ((List.finRange n).map fun r => mkElem W (σ r).val r.val 0 0) =
        (List.finRange n).map ((fun v : Fin n => mkElem W v.val (σ.symm v).val 0 0) ∘ σ) := by
      apply List.map_congr_left; intro r _; simp
    rw [h2]; exact h1
  have hpw_target : (rankArray W σ).Pairwise (fun a b => leF0 a b = true) := by
    unfold rankArray
    rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange n).imp fun {a b} hab => ?_
    simp only [leF0, decide_eq_true_eq, mkElem_eq_mk,
      finOfNat_val (by omega : a.val < W),
      finOfNat_val (by omega : b.val < W)]
    exact Nat.le_of_lt hab
  have hysRank_eq : ysRank = rankArray W σ := by
    apply eq_of_perm_pairwise hperm_rank hpwRank hpw_target
    intro a ha b hb h1 h2
    have ha' := hperm_rank.subset ha
    have hb' := hperm_rank.subset hb
    unfold rankArray at ha' hb'
    simp only [List.mem_map, List.mem_finRange, true_and] at ha' hb'
    obtain ⟨va, rfl⟩ := ha'
    obtain ⟨vb, rfl⟩ := hb'
    simp only [leF0, decide_eq_true_eq, mkElem_eq_mk,
      finOfNat_val (by omega : va.val < W),
      finOfNat_val (by omega : vb.val < W)] at h1 h2
    have hv : va = vb := Fin.ext (by omega)
    subst hv; rfl
  have hds_ord_final : DiskSlice cfg₄.disk B bufOrd.val
      ((List.finRange n).map fun i => mkElem W (G.degree (σ i)) (σ i).val 0 0) := by
    rw [← hysOrd_eq]
    refine hds₂.frame_unchanged fun j hj => ?_
    rw [hysOrd_len] at hj
    rw [hout₄ _ (by rw [htmp_len]; rcases hdisj_or with h | h <;> [right; left] <;> omega)
        (by rw [htmp_len]; rcases hdisj_so with h | h <;> [left; right] <;> omega),
      hout₃ _ (by rw [htmp_len]; rcases hdisj_ot with h | h <;> [right; left] <;> omega)]
  have hds_rank_final : DiskSlice cfg₄.disk B bufRank.val (rankArray W σ) := by
    rwa [← hysRank_eq]
  have hrun₂' : (emSort (W := W) (M := M) (B := B) leOrd).Run
      (bufDeg, ⟨numBlocks B n, hnbW⟩, bufScr, bufOrd) cfg₁ () cfg₂ io₂ := by
    simpa only [hdl] using hrun₂
  have hrun₃' := hrun₃
  have hstep_len : (stepBlock (attachRankStep (W := W)) ⟨0, NeZero.pos W⟩ ysOrd).2.length = n :=
    htmp_len
  simp only [hysOrd_len, hstep_len] at hrun₃'
  have hrun₄' : (emSort (W := W) (M := M) (B := B) (leF0 (W := W))).Run
      (bufTmp, ⟨numBlocks B n, hnbW⟩, bufScr, bufRank) cfg₃ () cfg₄ io₄ := by
    simpa only [htmp_len] using hrun₄
  have hio_tot : io₁ + (io₂ + ((numBlocks B n + numBlocks B n) + io₄)) ≤
      16 * sortIO M B (n + 1) := by
    have hs_n : sortIO M B n ≤ sortIO M B (n + 1) := sortIO_mono (Nat.le_succ n)
    have hsc_n : scanIO B (n + 1) ≤ sortIO M B (n + 1) := scanIO_le_sortIO M B (n + 1)
    have hnb_le : numBlocks B n ≤ scanIO B (n + 1) :=
      (numBlocks_mono (Nat.le_succ n)).trans (numBlocks_le_scanIO B (n + 1))
    rw [hdl] at hio₂
    rw [htmp_len] at hio₄
    omega
  refine ⟨σ, cfg₄, io₁ + (io₂ + ((numBlocks B n + numBlocks B n) + io₄)), ?_, hio_tot,
    hdegOrd, hds_ord_final, hds_rank_final, fun a hd ho ht hs hr => ?_⟩
  · dsimp only [emDegOrder]
    let inp0 := (ptrBase, (⟨n, by omega⟩ : Fin W), bufDeg, bufOrd, bufTmp, bufScr, bufRank)
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := inp0) ?_ ?_
    · rw [← Nat.zero_add io₁]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simp only [inp0, hfn1]
      rw [← Nat.add_zero io₁]
      exact EMProg.run_comp hwf (EMProg.run_first _ hrun₁) (EMProg.run_pure _ _ cfg₁)
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := inp0) ?_ ?_
      · rw [← Nat.zero_add io₂]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simp only [inp0, hfn0]
        rw [← Nat.add_zero io₂]
        exact EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂') (EMProg.run_pure _ _ cfg₂)
      · refine EMProg.run_comp hwf₂ (cfg₁ := cfg₃) (c := inp0) ?_ ?_
        · rw [← Nat.zero_add (numBlocks B n + numBlocks B n)]
          refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
          simp only [inp0, hfn0]
          rw [← Nat.add_zero (numBlocks B n + numBlocks B n)]
          exact EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃') (EMProg.run_pure _ _ cfg₃)
        · rw [← Nat.zero_add io₄]
          refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
          simp only [inp0, hfn0]
          exact hrun₄'
  · rw [hout₄ a (by rwa [htmp_len]) (by rwa [htmp_len]),
      hout₃ a (by rwa [htmp_len]),
      hout₂ a (by rwa [hdl]) (by rwa [hdl]),
      hout₁ a hd]

end Papers.arxiv_2210_13057
