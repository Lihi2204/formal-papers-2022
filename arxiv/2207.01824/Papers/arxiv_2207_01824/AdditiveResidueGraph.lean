module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan McDowell, "Large $p$-core
   $p'$-partitions and walks on the additive residue graph", arXiv:2207.01824,
   https://arxiv.org/abs/2207.01824. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01824.AbacusSequence
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Additive Residue Graph, Walk Bijections, and Lemmas 4.3–4.4

This module formalizes Section 4.1 (Definition 4.1, Figures 4.1–4.2, and the walk–partition
bijection) and the first part of Section 4.2 (Definition 4.2, Lemma 4.3, and Lemma 4.4) of
Eoghan McDowell, *Large $p$-core $p'$-partitions and walks on the additive residue graph*
(`arXiv:2207.01824v2`).

## Main declarations

- `Papers.«arxiv-2207.01824».AdditiveResidueEdge`: directed $i$-edges $r \xrightarrow{i} r + i$ in
  $\mathcal{G}_p$ (Definition 4.1).
- `Papers.«arxiv-2207.01824».IsValidRowMult`, `Papers.«arxiv-2207.01824».AdditiveResidueWalk`,
  `Papers.«arxiv-2207.01824».walkOfRowMult`,
  `Papers.«arxiv-2207.01824».additiveResidueWalkEquivRowMult`,
  `Papers.«arxiv-2207.01824».additiveResidueWalkEquivRightmostPartition`: walks on $\mathcal{G}_p$
  and bijections with valid row multiplicities and rightmost $p$-core $p'$-partitions.
- `Papers.«arxiv-2207.01824».fig_Gcal_five_edge_reversal`: concrete verification of Figure 4.1
  edge-reversal symmetry on $\mathcal{G}_5$.
- `Papers.«arxiv-2207.01824».fig_walk_on_Gcal_five`: concrete verification of Figure 4.2 at
  $p = 5$.
- `Papers.«arxiv-2207.01824».IsPSubOneRecurrent`: $(p - 1)$-recurrent walk property
  (Definition 4.2).
- `Papers.«arxiv-2207.01824».rowMult_pos_of_isLargest`,
  `Papers.«arxiv-2207.01824».walk_uses_all_labels_of_isLongest`: Lemma 4.3(a)–(b).
- `Papers.«arxiv-2207.01824».not_reachable_succ_final_endpoint`: Lemma 4.4.

## Source correspondence

Source file: `p-core_pprime-partitions_arxiv2.tex`
(`arXiv:2207.01824v2`):

- Section 4.1: `AdditiveResidueEdge`, `IsValidRowMult`, `AdditiveResidueWalk`,
  `walkOfRowMult`, `additiveResidueWalkEquivRowMult`,
  `additiveResidueWalkEquivRightmostPartition`.
- Section 4.1, Figure 4.1 (`\label{fig:Gcal_5}`): `fig_Gcal_five_edge_reversal`.
- Section 4.1, Figure 4.2 (`\label{fig:walk_on_Gcal_5}`): `fig_walk_on_Gcal_five`.
- Section 4.2, `\label{def:p-1-revisiting}`: `IsPSubOneRecurrent`.
- Section 4.2, `\label{lemma:walk_uses_all_labels}`: `rowMult_pos_of_isLargest`,
  `walk_uses_all_labels_of_isLongest`.
- Section 4.2, `\label{lemma:walk_uses_s+1_if_possible}`: `not_reachable_succ_final_endpoint`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2207_01824

/-! ### Section 4.1: Additive residue graph $\mathcal{G}_p$ and walks -/

/-- **Definition 4.1**: Directed edge labelled `i` from `u` to `v` in the additive residue graph
$\mathcal{G}_p$ on `ZMod p`, meaning `1 ≤ i < p` and `v = u + i` in `ZMod p`. -/
def AdditiveResidueEdge (p : ℕ) (u v : ZMod p) (i : ℕ) : Prop :=
  i ∈ Finset.Ico 1 p ∧ v = u + (i : ZMod p)

/-- Characterization of `AdditiveResidueEdge`. -/
@[simp]
theorem additiveResidueEdge_iff {p : ℕ} {u v : ZMod p} {i : ℕ} :
    AdditiveResidueEdge p u v i ↔ i ∈ Finset.Ico 1 p ∧ v = u + (i : ZMod p) :=
  Iff.rfl

/-- Row-multiplicity sequences `m : ℕ → ℕ` supported on `1 ≤ i < p` whose abacus residue sequence
avoids `0 : ZMod p`. -/
def IsValidRowMult (p : ℕ) (m : ℕ → ℕ) : Prop :=
  (∀ i, i ∉ Finset.Ico 1 p → m i = 0) ∧ (0 : ZMod p) ∉ abacusResidueSeqOfRowMult p m

/-- Characterization of `IsValidRowMult`. -/
@[simp]
theorem isValidRowMult_iff {p : ℕ} {m : ℕ → ℕ} :
    IsValidRowMult p m ↔
      (∀ i, i ∉ Finset.Ico 1 p → m i = 0) ∧ (0 : ZMod p) ∉ abacusResidueSeqOfRowMult p m :=
  Iff.rfl

/-- A valid walk on $\mathcal{G}_p$ starting at `0 : ZMod p` with weakly increasing edge labels in
`1..p-1` visiting no `0 : ZMod p` after the start (Section 4.1). -/
@[ext]
structure AdditiveResidueWalk (p : ℕ) where
  /-- The weakly increasing list of edge labels traversed by the walk. -/
  edges : List ℕ
  /-- Every edge label lies in `1 ≤ i < p`. -/
  edges_mem : ∀ i ∈ edges, i ∈ Finset.Ico 1 p
  /-- Edge labels appear in weakly increasing order. -/
  edges_sorted : edges.Pairwise (· ≤ ·)
  /-- The walk does not revisit `0 : ZMod p` after its start. -/
  avoids_zero : (0 : ZMod p) ∉ (edges.scanl (fun acc x ↦ acc + (x : ZMod p)) 0).tail

/-- The number of steps in a walk `w` on $\mathcal{G}_p$. -/
def AdditiveResidueWalk.length {p : ℕ} (w : AdditiveResidueWalk p) : ℕ :=
  w.edges.length

/-- The sequence of vertices after step `0` visited by `w`. -/
def AdditiveResidueWalk.vertices {p : ℕ} (w : AdditiveResidueWalk p) : List (ZMod p) :=
  (w.edges.scanl (fun acc x ↦ acc + (x : ZMod p)) 0).tail

/-- The row-multiplicity function counting `i`-edges in `w`. -/
def AdditiveResidueWalk.rowMult {p : ℕ} (w : AdditiveResidueWalk p) (i : ℕ) : ℕ :=
  w.edges.count i

/-- The vertex in `ZMod p` reached after traversing all edges of labels `1, ..., i - 1`. -/
def walkVertexBefore (p : ℕ) (m : ℕ → ℕ) (i : ℕ) : ZMod p :=
  ∑ j ∈ Finset.Ico 1 i, (m j : ZMod p) * (j : ZMod p)

/-- At `i = 1`, `walkVertexBefore p m 1 = 0`. -/
@[simp]
theorem walkVertexBefore_one (p : ℕ) (m : ℕ → ℕ) : walkVertexBefore p m 1 = 0 := by
  simp [walkVertexBefore]

/-- Step recurrence for `walkVertexBefore`:
`walkVertexBefore p m (i + 1) = walkVertexBefore p m i + (m i : ZMod p) * (i : ZMod p)`. -/
theorem walkVertexBefore_succ {p i : ℕ} (hi1 : 1 ≤ i) (m : ℕ → ℕ) :
    walkVertexBefore p m (i + 1) = walkVertexBefore p m i + (m i : ZMod p) * (i : ZMod p) := by
  simp [walkVertexBefore, Finset.sum_Ico_succ_top hi1]

/-- Congruence for `walkVertexBefore` when two row-multiplicity sequences agree below `i`. -/
theorem walkVertexBefore_congr {p : ℕ} {m m' : ℕ → ℕ} {i : ℕ}
    (h : ∀ j < i, m' j = m j) : walkVertexBefore p m' i = walkVertexBefore p m i :=
  Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_Ico.mp hj).2]

/-- Splitting `walkVertexBefore p m j` at an intermediate index `k` (`1 ≤ k ≤ j`). -/
theorem walkVertexBefore_split {p k j : ℕ} (hk1 : 1 ≤ k) (hkj : k ≤ j) (m : ℕ → ℕ) :
    walkVertexBefore p m j =
      walkVertexBefore p m k + ∑ x ∈ Finset.Ico k j, (m x : ZMod p) * (x : ZMod p) :=
  (Finset.sum_Ico_consecutive (fun x ↦ (m x : ZMod p) * (x : ZMod p)) hk1 hkj).symm

private def scanTail {p : ℕ} (z₀ : ZMod p) : List ℕ → List (ZMod p)
  | [] => []
  | x :: xs => (z₀ + (x : ZMod p)) :: scanTail (z₀ + (x : ZMod p)) xs

private theorem scanl_add_nat_eq_cons_scanTail {p : ℕ} (z₀ : ZMod p) (l : List ℕ) :
    l.scanl (fun acc (x : ℕ) ↦ acc + (x : ZMod p)) z₀ = z₀ :: scanTail z₀ l := by
  induction l generalizing z₀ with
  | nil => simp [scanTail]
  | cons x xs ih => simp [List.scanl_cons, scanTail, ih]

private theorem scanl_add_nat_tail_eq_scanTail {p : ℕ} (z₀ : ZMod p) (l : List ℕ) :
    (l.scanl (fun acc (x : ℕ) ↦ acc + (x : ZMod p)) z₀).tail = scanTail z₀ l := by
  rw [scanl_add_nat_eq_cons_scanTail]; rfl

private theorem scanTail_append {p : ℕ} (z₀ : ZMod p) (l₁ l₂ : List ℕ) :
    scanTail z₀ (l₁ ++ l₂) = scanTail z₀ l₁ ++ scanTail (z₀ + (l₁.sum : ZMod p)) l₂ := by
  induction l₁ generalizing z₀ with
  | nil => simp [scanTail]
  | cons x xs ih =>
    simp only [List.cons_append, scanTail, List.sum_cons, Nat.cast_add, ih, add_assoc]

private theorem mem_scanTail_replicate_iff {p k i : ℕ} (z₀ z : ZMod p) :
    z ∈ scanTail z₀ (List.replicate k i) ↔
      ∃ t < k, z₀ + ((t + 1 : ℕ) : ZMod p) * (i : ZMod p) = z := by
  induction k generalizing z₀ with
  | zero => simp [scanTail]
  | succ k ih =>
    rw [List.replicate_succ, scanTail, List.mem_cons, ih]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨t, htk, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ k, by simp⟩
      · exact ⟨t + 1, Nat.succ_lt_succ htk, by push_cast; ring⟩
    · rintro ⟨_ | t', htk, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨t', Nat.lt_of_succ_lt_succ htk, by push_cast; ring⟩

private theorem mem_scanTail_flatMap_range'_iff {p a n : ℕ} (m : ℕ → ℕ) (z₀ z : ZMod p) :
    z ∈ scanTail z₀ ((List.range' a n).flatMap fun i ↦ List.replicate (m i) i) ↔
      ∃ i ∈ Finset.Ico a (a + n), ∃ t < m i,
        z₀ + (∑ j ∈ Finset.Ico a i, (m j : ZMod p) * (j : ZMod p)) +
          ((t + 1 : ℕ) : ZMod p) * (i : ZMod p) = z := by
  induction n generalizing a z₀ with
  | zero => simp [scanTail]
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, scanTail_append, List.mem_append,
      mem_scanTail_replicate_iff, List.sum_replicate, smul_eq_mul,
      Nat.cast_mul, ih (a := a + 1) (z₀ := z₀ + (m a : ZMod p) * (a : ZMod p))]
    have hico : ∀ i, a < i → Finset.Ico a i = insert a (Finset.Ico (a + 1) i) := fun i _ ↦ by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    constructor
    · rintro (⟨t, htm, rfl⟩ | ⟨i, hi, t, htm, rfl⟩)
      · exact ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, t, htm, by simp⟩
      · obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi
        refine ⟨i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, t, htm, ?_⟩
        rw [hico i (by omega), Finset.sum_insert (by simp)]; ring
    · rintro ⟨i, hi, t, htm, rfl⟩
      obtain ⟨hia, hip⟩ := Finset.mem_Ico.mp hi
      rcases eq_or_lt_of_le hia with rfl | hgt
      · left; exact ⟨t, htm, by simp⟩
      · right
        refine ⟨i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, t, htm, ?_⟩
        rw [hico i hgt, Finset.sum_insert (by simp)]; ring

/-- Characterization of vertices visited in `abacusResidueSeqOfRowMult p m`. -/
theorem mem_abacusResidueSeqOfRowMult_iff {p : ℕ} (m : ℕ → ℕ) (z : ZMod p) :
    z ∈ abacusResidueSeqOfRowMult p m ↔
      ∃ i ∈ Finset.Ico 1 p, ∃ t < m i,
        walkVertexBefore p m i + ((t + 1 : ℕ) : ZMod p) * (i : ZMod p) = z := by
  rw [abacusResidueSeqOfRowMult_def, scanl_add_nat_tail_eq_scanTail, gapSeqOfRowMult_def,
    mem_scanTail_flatMap_range'_iff]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [show 1 + (p - 1) = p by omega]; simp [walkVertexBefore]

private theorem sorted_split_head (a : ℕ) (l : List ℕ) (hge : ∀ x ∈ l, a ≤ x)
    (hsort : l.Pairwise (· ≤ ·)) :
    l = List.replicate (l.count a) a ++ l.filter (fun x ↦ decide (x ≠ a)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hax : a ≤ x := hge x List.mem_cons_self
    rw [List.pairwise_cons] at hsort
    by_cases hxa : x = a
    · subst hxa
      simp only [List.count_cons_self, List.replicate_succ, List.filter_cons, ne_eq,
        not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact congrArg (x :: ·) (ih (fun y hy ↦ hge y (List.mem_cons_of_mem _ hy)) hsort.2)
    · have hcnt : (x :: xs).count a = 0 := List.count_eq_zero.mpr fun hm ↦ by
        rcases List.mem_cons.mp hm with rfl | hxs
        · exact hxa rfl
        · have := hsort.1 a hxs; omega
      have hfilt : (x :: xs).filter (fun y ↦ decide (y ≠ a)) = x :: xs :=
        List.filter_eq_self.mpr fun y hy ↦ decide_eq_true_eq.mpr fun hya ↦ by
          rcases List.mem_cons.mp hy with rfl | hxs
          · exact hxa hya
          · have := hsort.1 y hxs; omega
      rw [hcnt, hfilt]; simp

private theorem sorted_Ico_eq_flatMap_replicate :
    ∀ (n a : ℕ) (l : List ℕ),
      (∀ x ∈ l, x ∈ Finset.Ico a (a + n)) → l.Pairwise (· ≤ ·) →
      l = (List.range' a n).flatMap fun i ↦ List.replicate (l.count i) i
  | 0, _, l, hmem, _ => by
    cases l with
    | nil => simp
    | cons x _ => have := Finset.mem_Ico.mp (hmem x List.mem_cons_self); omega
  | n + 1, a, l, hmem, hsort => by
    have hsplit := sorted_split_head a l (fun x hx ↦ (Finset.mem_Ico.mp (hmem x hx)).1) hsort
    let l' := l.filter (fun x ↦ decide (x ≠ a))
    have hmem' : ∀ x ∈ l', x ∈ Finset.Ico (a + 1) (a + 1 + n) := fun x hx ↦ by
      rw [List.mem_filter, decide_eq_true_eq] at hx
      have := Finset.mem_Ico.mp (hmem x hx.1); exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hih := sorted_Ico_eq_flatMap_replicate n (a + 1) l' hmem'
      (hsort.sublist List.filter_sublist)
    have hflat : (List.range' (a + 1) n).flatMap (fun i ↦ List.replicate (l'.count i) i) =
        (List.range' (a + 1) n).flatMap (fun i ↦ List.replicate (l.count i) i) := by
      refine List.flatMap_congr fun i hi ↦ ?_
      obtain ⟨k, _, rfl⟩ := List.mem_range'.mp hi
      dsimp only [l']
      rw [List.count_filter]
      simp [show a + 1 + k ≠ a by omega]
    rw [List.range'_succ, List.flatMap_cons, ← hflat, ← hih]
    exact hsplit

/-- Any valid walk `w : AdditiveResidueWalk p` has `w.edges = gapSeqOfRowMult p w.rowMult`. -/
theorem AdditiveResidueWalk.edges_eq_gapSeqOfRowMult {p : ℕ} (w : AdditiveResidueWalk p) :
    w.edges = gapSeqOfRowMult p w.rowMult := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · cases h : w.edges with
    | nil => simp [gapSeqOfRowMult_def]
    | cons x _ => have := Finset.mem_Ico.mp (w.edges_mem x (h ▸ List.mem_cons_self)); omega
  · rw [gapSeqOfRowMult_def]
    exact sorted_Ico_eq_flatMap_replicate (p - 1) 1 w.edges (fun x hx ↦ by
      have := Finset.mem_Ico.mp (w.edges_mem x hx); exact Finset.mem_Ico.mpr ⟨this.1, by omega⟩)
      w.edges_sorted

private theorem scanl_add_bind_pure {p : ℕ} (z : ZMod p) (l : List ℕ) :
    List.scanl (fun acc x ↦ acc + x) z (do let a ← l; pure (a : ZMod p)) =
      List.scanl (fun acc (x : ℕ) ↦ acc + (x : ZMod p)) z l := by
  induction l generalizing z with
  | nil => simp
  | cons a t ih =>
    have h1 := ih (z + (a : ZMod p))
    simp only [List.bind_eq_flatMap, List.flatMap_cons, List.pure_def, List.singleton_append,
      List.scanl_cons] at h1 ⊢
    exact congrArg (z :: ·) h1

/-- The vertices visited by `w` equal `abacusResidueSeqOfRowMult p w.rowMult`. -/
theorem AdditiveResidueWalk.vertices_eq_abacusResidueSeqOfRowMult {p : ℕ}
    (w : AdditiveResidueWalk p) :
    w.vertices = abacusResidueSeqOfRowMult p w.rowMult := by
  rw [AdditiveResidueWalk.vertices, abacusResidueSeqOfRowMult_def, w.edges_eq_gapSeqOfRowMult,
    scanl_add_bind_pure]

/-- The length of `w` equals `beadMultOfRowMult w.rowMult (p - 1)`. -/
theorem AdditiveResidueWalk.length_eq_beadMultOfRowMult {p : ℕ} (w : AdditiveResidueWalk p) :
    w.length = beadMultOfRowMult w.rowMult (p - 1) := by
  rw [AdditiveResidueWalk.length, w.edges_eq_gapSeqOfRowMult, length_gapSeqOfRowMult]

/-- The row multiplicity function `w.rowMult` of a valid walk satisfies `IsValidRowMult p`. -/
theorem AdditiveResidueWalk.isValidRowMult_rowMult {p : ℕ} (w : AdditiveResidueWalk p) :
    IsValidRowMult p w.rowMult :=
  ⟨fun i hi ↦ List.count_eq_zero.mpr fun hm ↦ hi (w.edges_mem i hm),
    by rw [← w.vertices_eq_abacusResidueSeqOfRowMult]; exact w.avoids_zero⟩

private theorem count_flatMap_replicate_range' (m : ℕ → ℕ) (a n i : ℕ) :
    ((List.range' a n).flatMap fun j ↦ List.replicate (m j) j).count i =
      if i ∈ Finset.Ico a (a + n) then m i else 0 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, List.count_append, ih (a + 1)]
    by_cases hia : i = a
    · subst hia; simp [Finset.mem_Ico]
    · have hz : (List.replicate (m a) a).count i = 0 :=
        List.count_eq_zero.mpr fun hm ↦ hia (List.mem_replicate.mp hm).2
      rw [hz, zero_add]
      have hiff : i ∈ Finset.Ico (a + 1) (a + 1 + n) ↔ i ∈ Finset.Ico a (a + (n + 1)) := by
        simp only [Finset.mem_Ico]; omega
      by_cases hm : i ∈ Finset.Ico (a + 1) (a + 1 + n)
      · simp [hm, hiff.mp hm]
      · simp [hm, mt hiff.mpr hm]

/-- Construct an `AdditiveResidueWalk p` from a valid row-multiplicity sequence `m`. -/
def walkOfRowMult (p : ℕ) (m : ℕ → ℕ) (hm : IsValidRowMult p m) : AdditiveResidueWalk p where
  edges := gapSeqOfRowMult p m
  edges_mem i hi := by
    rw [gapSeqOfRowMult_def, List.mem_flatMap] at hi; obtain ⟨j, hj, hrep⟩ := hi
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hrep; obtain ⟨k, _, rfl⟩ := List.mem_range'.mp hj
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  edges_sorted := by
    rw [gapSeqOfRowMult_def]
    have hp : ∀ a n,
        ((List.range' a n).flatMap fun i ↦ List.replicate (m i) i).Pairwise (· ≤ ·) := by
      intro a n; induction n generalizing a with
      | zero => simp
      | succ n ih =>
        rw [List.range'_succ, List.flatMap_cons, List.pairwise_append]
        refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih (a + 1), fun x hx y hy ↦ ?_⟩
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
        obtain ⟨j, hj, hyj⟩ := List.mem_flatMap.mp hy
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hyj
        obtain ⟨k, _, rfl⟩ := List.mem_range'.mp hj
        omega
    exact hp 1 (p - 1)
  avoids_zero := by
    have h2 := hm.2
    rw [abacusResidueSeqOfRowMult_def] at h2
    rwa [scanl_add_bind_pure]

/-- The edge list of `walkOfRowMult p m hm` is `gapSeqOfRowMult p m`. -/
@[simp]
theorem walkOfRowMult_edges (p : ℕ) (m : ℕ → ℕ) (hm : IsValidRowMult p m) :
    (walkOfRowMult p m hm).edges = gapSeqOfRowMult p m :=
  rfl

/-- Extracting `rowMult` from `walkOfRowMult p m hm` recovers `m`. -/
@[simp]
theorem rowMult_walkOfRowMult (p : ℕ) (m : ℕ → ℕ) (hm : IsValidRowMult p m) :
    (walkOfRowMult p m hm).rowMult = m := by
  ext i
  rw [AdditiveResidueWalk.rowMult, walkOfRowMult_edges, gapSeqOfRowMult_def,
    count_flatMap_replicate_range']
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [hm.1 i]
  · rw [show 1 + (p - 1) = p by omega]
    split_ifs with hi
    · rfl
    · exact (hm.1 i hi).symm

/-- Reconstructing `walkOfRowMult` from `w.rowMult` recovers `w`. -/
@[simp]
theorem walkOfRowMult_rowMult {p : ℕ} (w : AdditiveResidueWalk p) :
    walkOfRowMult p w.rowMult w.isValidRowMult_rowMult = w := by
  ext1; rw [walkOfRowMult_edges]; exact w.edges_eq_gapSeqOfRowMult.symm

/-- Explicit bijection between valid walks on $\mathcal{G}_p$ and valid row-multiplicity
sequences (Section 4.1). -/
def additiveResidueWalkEquivRowMult (p : ℕ) :
    AdditiveResidueWalk p ≃ {m : ℕ → ℕ // IsValidRowMult p m} where
  toFun w := ⟨w.rowMult, w.isValidRowMult_rowMult⟩
  invFun m := walkOfRowMult p m.1 m.2
  left_inv w := walkOfRowMult_rowMult w
  right_inv m := Subtype.ext (rowMult_walkOfRowMult p m.1 m.2)

/-- The row-multiplicity sequence of a rightmost $p$-core $p'$-partition is valid. -/
theorem isValidRowMult_rowMult {p n : ℕ} (hp : 2 ≤ p) {μ : Nat.Partition n}
    (hcore : μ.IsCore p) (hpprime : IsPPrimePartition p μ) (hrm : IsRightmostAbacus p μ) :
    IsValidRowMult p (rowMult p μ) := by
  refine ⟨fun i hi ↦ ?_,
    (isPPrimePartition_iff_zero_notMem_abacusResidueSeq hp hcore hrm).mp hpprime⟩
  simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hi
  rcases hi with hi0 | hip
  · have hi_zero : i = 0 := by omega
    subst hi_zero
    simp [rowMult_def]
  · have hb0 : beadMult p μ i = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
      fun h _ hmod ↦ by have := Nat.mod_lt h (by omega : 0 < p); omega)
    simp [rowMult_def, hb0]

/-- Explicit bijection between valid walks on $\mathcal{G}_p$ and rightmost $p$-core
$p'$-partitions (Section 4.1). -/
def additiveResidueWalkEquivRightmostPartition {p : ℕ} (hp : 2 ≤ p) :
    AdditiveResidueWalk p ≃
      {μ : Σ n : ℕ, Nat.Partition n // IsPCorePPrime p μ.2 ∧ IsRightmostAbacus p μ.2} where
  toFun w :=
    have hav : (0 : ZMod p) ∉ abacusResidueSeqOfRowMult p w.rowMult :=
      w.isValidRowMult_rowMult.2
    ⟨ofRowMult p w.rowMult,
      ⟨⟨isCore_ofRowMult (by omega) w.rowMult,
        (isPPrimePartition_ofRowMult_iff hp w.rowMult).mpr hav⟩,
        isRightmost_ofRowMult p w.rowMult⟩⟩
  invFun μ := walkOfRowMult p (rowMult p μ.1.2)
    (isValidRowMult_rowMult hp μ.2.1.1 μ.2.1.2 μ.2.2)
  left_inv w := by
    have hav : (0 : ZMod p) ∉ abacusResidueSeqOfRowMult p w.rowMult :=
      w.isValidRowMult_rowMult.2
    have hrow : rowMult p (ofRowMult p w.rowMult).2 = w.rowMult := by
      ext i; by_cases hi : i ∈ Finset.Ico 1 p
      · exact rowMult_ofRowMult (by omega) hi w.rowMult
      · have h1 := (isValidRowMult_rowMult hp (isCore_ofRowMult (by omega) w.rowMult)
          ((isPPrimePartition_ofRowMult_iff hp w.rowMult).mpr hav)
          (isRightmost_ofRowMult p w.rowMult)).1 i hi
        have h2 := w.isValidRowMult_rowMult.1 i hi; omega
    ext1
    rw [walkOfRowMult_edges, hrow, w.edges_eq_gapSeqOfRowMult]
  right_inv μ := Subtype.ext (by
    dsimp only; rw [rowMult_walkOfRowMult]; exact ofRowMult_rowMult (by omega) μ.2.1.1 μ.2.2)

/-- Evaluation of `additiveResidueWalkEquivRightmostPartition` on a walk `w`. -/
theorem additiveResidueWalkEquivRightmostPartition_apply {p : ℕ} (hp : 2 ≤ p)
    (w : AdditiveResidueWalk p) :
    (additiveResidueWalkEquivRightmostPartition hp w).1 = ofRowMult p w.rowMult :=
  rfl

/-- **Figure 4.1 verification**: In $\mathcal{G}_5$, reversing the $1$-edges yields the $4$-edges,
and reversing the $2$-edges yields the $3$-edges. -/
theorem fig_Gcal_five_edge_reversal (u v : ZMod 5) :
    (AdditiveResidueEdge 5 u v 4 ↔ AdditiveResidueEdge 5 v u 1) ∧
      (AdditiveResidueEdge 5 u v 3 ↔ AdditiveResidueEdge 5 v u 2) := by
  have h41 : ((4 : ℕ) : ZMod 5) + ((1 : ℕ) : ZMod 5) = 0 := by decide
  have h14 : ((1 : ℕ) : ZMod 5) + ((4 : ℕ) : ZMod 5) = 0 := by decide
  have h32 : ((3 : ℕ) : ZMod 5) + ((2 : ℕ) : ZMod 5) = 0 := by decide
  have h23 : ((2 : ℕ) : ZMod 5) + ((3 : ℕ) : ZMod 5) = 0 := by decide
  simp only [additiveResidueEdge_iff, Finset.mem_Ico]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨_, hv⟩
    refine ⟨by omega, ?_⟩
    rw [← add_zero u, ← h41, ← add_assoc, ← hv]
  · rintro ⟨_, hu⟩
    refine ⟨by omega, ?_⟩
    rw [← add_zero v, ← h14, ← add_assoc, ← hu]
  · rintro ⟨_, hv⟩
    refine ⟨by omega, ?_⟩
    rw [← add_zero u, ← h32, ← add_assoc, ← hv]
  · rintro ⟨_, hu⟩
    refine ⟨by omega, ?_⟩
    rw [← add_zero v, ← h23, ← add_assoc, ← hu]

/-- **Figure 4.2 verification**: At $p = 5$, the row multiplicities $(4, 2, 0, 1)$ determine a valid
walk on $\mathcal{G}_5$ visiting $[1, 2, 3, 4, 1, 3, 2]$ and a $5$-core $5'$-partition of size
$94$. -/
theorem fig_walk_on_Gcal_five :
    let m : ℕ → ℕ := fun i ↦ if i = 1 then 4 else if i = 2 then 2 else if i = 4 then 1 else 0
    ∃ hm : IsValidRowMult 5 m,
      (walkOfRowMult 5 m hm).vertices = [1, 2, 3, 4, 1, 3, 2] ∧
        IsPCorePPrime 5 (ofRowMult 5 m).2 ∧
        (ofRowMult 5 m).1 = 94 := by
  intro m
  have hgap : gapSeqOfRowMult 5 m = [1, 1, 1, 1, 2, 2, 4] := by
    simp only [gapSeqOfRowMult_def, List.range'_succ, List.range'_zero, List.flatMap_cons,
      List.flatMap_nil]
    decide
  have habacus : abacusResidueSeqOfRowMult 5 m = [1, 2, 3, 4, 1, 3, 2] := by
    rw [abacusResidueSeqOfRowMult_def, hgap]
    simp only [List.scanl_cons, List.scanl_nil, List.tail_cons]
    decide
  have hvalid : IsValidRowMult 5 m := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hi
      simp only [m]
      split_ifs <;> omega
    · rw [habacus]
      decide
  have hvert : (walkOfRowMult 5 m hvalid).vertices = [1, 2, 3, 4, 1, 3, 2] := by
    rw [AdditiveResidueWalk.vertices_eq_abacusResidueSeqOfRowMult, rowMult_walkOfRowMult, habacus]
  have hpcore : IsPCorePPrime 5 (ofRowMult 5 m).2 :=
    ⟨isCore_ofRowMult (by omega) m,
      (isPPrimePartition_ofRowMult_iff (by omega) m).mpr hvalid.2⟩
  have hcard : (ofRowMult 5 m).1 = 94 := by
    have h2 := two_mul_card_ofBeadMult_int (by omega : 1 ≤ 5) (beadMultOfRowMult m)
    have hs1 : ∑ i ∈ Finset.Ico (1 : ℕ) 5, ((beadMultOfRowMult m i : ℕ) : ℤ) = 23 := by decide
    have hs2 : ∑ i ∈ Finset.Ico (1 : ℕ) 5, ((beadMultOfRowMult m i : ℕ) : ℤ) ^ 2 = 137 := by
      decide
    have hs3 : ∑ i ∈ Finset.Ico (1 : ℕ) 5, (i : ℤ) * ((beadMultOfRowMult m i : ℕ) : ℤ) = 62 := by
      decide
    rw [hs1, hs2, hs3] at h2
    push_cast at h2
    change (ofBeadMult 5 (beadMultOfRowMult m)).1 = 94
    omega
  exact ⟨hvalid, hvert, hpcore, hcard⟩

/-! ### Section 4.2: $(p - 1)$-recurrent walks, Lemma 4.3, and Lemma 4.4 -/

/-- **Definition 4.2**: A walk determined by `m : ℕ → ℕ` on $\mathcal{G}_p$ is
**$(p - 1)$-recurrent** if for every `i ∈ Finset.Ico 1 p`, some `i`-edge is incident to `-1`. -/
def IsPSubOneRecurrent (p : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ i ∈ Finset.Ico 1 p, ∃ t < m i,
    walkVertexBefore p m i + (t : ZMod p) * (i : ZMod p) = -1 ∨
      walkVertexBefore p m i + ((t + 1 : ℕ) : ZMod p) * (i : ZMod p) = -1

/-- Characterization of `IsPSubOneRecurrent`. -/
@[simp]
theorem isPSubOneRecurrent_iff {p : ℕ} {m : ℕ → ℕ} :
    IsPSubOneRecurrent p m ↔
      ∀ i ∈ Finset.Ico 1 p, ∃ t < m i,
        walkVertexBefore p m i + (t : ZMod p) * (i : ZMod p) = -1 ∨
          walkVertexBefore p m i + ((t + 1 : ℕ) : ZMod p) * (i : ZMod p) = -1 :=
  Iff.rfl

/-- Modular arithmetic helper: for `1 ≤ a < p`, `(a : ZMod p) ≠ 0`. -/
theorem zmod_natCast_ne_zero {p a : ℕ} (ha1 : 1 ≤ a) (hap : a < p) : (a : ZMod p) ≠ 0 :=
  fun h ↦ Nat.not_dvd_of_pos_of_lt ha1 hap ((ZMod.natCast_eq_zero_iff a p).mp h)

/-- Modular arithmetic helper: for `1 ≤ p`, `((p - 1 : ℕ) : ZMod p) = -1`. -/
theorem zmod_natCast_sub_one {p : ℕ} (hp : 1 ≤ p) : ((p - 1 : ℕ) : ZMod p) = -1 := by
  have h : ((p - 1 + 1 : ℕ) : ZMod p) = 0 := by
    rw [show p - 1 + 1 = p by omega, ZMod.natCast_self]
  push_cast at h; linear_combination h

/-- Modular arithmetic helper: for prime `p` and `1 ≤ a < p`, `(a : ZMod p)` is a unit. -/
theorem exists_unit_zmod_natCast {p a : ℕ} (hp : Nat.Prime p) (ha1 : 1 ≤ a)
    (hap : a < p) : ∃ u : (ZMod p)ˣ, (u : ZMod p) = (a : ZMod p) := by
  have hc : Nat.Coprime a p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha1 hap)).symm
  exact ⟨ZMod.unitOfCoprime a hc, ZMod.coe_unitOfCoprime a hc⟩

/-- Modular arithmetic helper: for `1 ≤ a < p` and a unit `u : (ZMod p)ˣ`,
`(a : ZMod p) * (u : ZMod p) ≠ 0`. -/
theorem zmod_natCast_mul_unit_ne_zero {p a : ℕ} (u : (ZMod p)ˣ)
    (ha1 : 1 ≤ a) (hap : a < p) (hz : (a : ZMod p) * (u : ZMod p) = 0) : False := by
  apply zmod_natCast_ne_zero ha1 hap
  calc (a : ZMod p) = ((a : ZMod p) * (u : ZMod p)) * ↑(u⁻¹) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
    _ = 0 := by rw [hz, zero_mul]

/-- Local interval modification preserves `IsValidRowMult`. -/
theorem isValidRowMult_of_interval {p a c : ℕ} (ha1 : 1 ≤ a) (hac : a ≤ c)
    {m m' : ℕ → ℕ} (hm : IsValidRowMult p m)
    (hsupp : ∀ j ∉ Finset.Ico 1 p, m' j = 0)
    (heq : ∀ j, j ∉ Finset.Ico a c → m' j = m j)
    (hvb : walkVertexBefore p m' c = walkVertexBefore p m c)
    (hmid : ∀ j ∈ Finset.Ico a c, ∀ t < m' j,
      walkVertexBefore p m' j + ((t + 1 : ℕ) : ZMod p) * (j : ZMod p) ≠ 0) :
    IsValidRowMult p m' := by
  refine ⟨hsupp, ?_⟩
  rw [mem_abacusResidueSeqOfRowMult_iff]; rintro ⟨j, hj, t, ht, hz⟩
  by_cases hja : j < a
  · have hnot : j ∉ Finset.Ico a c := by simp [Finset.mem_Ico]; omega
    rw [walkVertexBefore_congr fun x hx ↦ heq x (by simp [Finset.mem_Ico]; omega)] at hz
    exact hm.2 ((mem_abacusResidueSeqOfRowMult_iff m 0).mpr ⟨j, hj, t, heq j hnot ▸ ht, hz⟩)
  · by_cases hjc : j < c
    · exact hmid j (Finset.mem_Ico.mpr ⟨by omega, hjc⟩) t ht hz
    · have hnot : j ∉ Finset.Ico a c := by simp [Finset.mem_Ico]; omega
      have h1c : 1 ≤ c := ha1.trans hac
      have hcj : c ≤ j := not_lt.mp hjc
      have hvbj : walkVertexBefore p m' j = walkVertexBefore p m j := by
        rw [walkVertexBefore_split h1c hcj, walkVertexBefore_split h1c hcj, hvb]
        exact congrArg (walkVertexBefore p m c + ·) (Finset.sum_congr rfl fun x hx ↦ by
          have := (Finset.mem_Ico.mp hx).1; rw [heq x (by simp [Finset.mem_Ico]; omega)])
      rw [hvbj] at hz
      exact hm.2 ((mem_abacusResidueSeqOfRowMult_iff m 0).mpr ⟨j, hj, t, heq j hnot ▸ ht, hz⟩)

/-- The length of `walkOfRowMult p f hf` equals `∑ j ∈ Finset.Ico 1 p, f j`. -/
theorem walkLength_eq_sum_rowMult {p : ℕ} (f : ℕ → ℕ) (hf : IsValidRowMult p f) :
    (walkOfRowMult p f hf).length = ∑ j ∈ Finset.Ico 1 p, f j := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [AdditiveResidueWalk.length_eq_beadMultOfRowMult, beadMultOfRowMult_def]
  · simp only [AdditiveResidueWalk.length_eq_beadMultOfRowMult, rowMult_walkOfRowMult,
      beadMultOfRowMult_def]
    congr 1

/-- Strict walk-length comparison when `m ≤ m'` off `c` and `m c < m' c`. -/
theorem walkLength_lt_of_erase_le {p c : ℕ} (hc : c ∈ Finset.Ico 1 p)
    {m m' : ℕ → ℕ} (hm : IsValidRowMult p m) (hm' : IsValidRowMult p m')
    (her : ∀ x ∈ (Finset.Ico 1 p).erase c, m x ≤ m' x) (hlt : m c < m' c) :
    (walkOfRowMult p m hm).length < (walkOfRowMult p m' hm').length := by
  rw [walkLength_eq_sum_rowMult, walkLength_eq_sum_rowMult, ← Finset.add_sum_erase _ _ hc]
  conv_rhs => rw [← Finset.add_sum_erase _ _ hc]
  have := Finset.sum_le_sum her; omega

/-- After a nonempty block of `i`-edges in a valid walk, the vertex reached is nonzero. -/
theorem mem_abacus_endpoint_ne_zero {p i : ℕ} {m : ℕ → ℕ} (hm : IsValidRowMult p m)
    (hi : i ∈ Finset.Ico 1 p) (hmi : 0 < m i) : walkVertexBefore p m (i + 1) ≠ 0 := by
  intro hz; apply hm.2; rw [mem_abacusResidueSeqOfRowMult_iff]
  refine ⟨i, hi, m i - 1, by omega, ?_⟩
  rw [show m i - 1 + 1 = m i by omega, ← walkVertexBefore_succ (Finset.mem_Ico.mp hi).1]; exact hz

/-- For prime `p`, every valid row multiplicity `m i` (`1 ≤ i < p`) satisfies `m i ≤ p - 1`. -/
theorem rowMult_le_pred_of_isValidRowMult {p i : ℕ} (hp : Nat.Prime p)
    {m : ℕ → ℕ} (hm : IsValidRowMult p m) (hi : i ∈ Finset.Ico 1 p) :
    m i ≤ p - 1 := by
  by_contra hgt
  have hp_le : p ≤ m i := by omega
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi
  obtain ⟨u, hu⟩ := exists_unit_zmod_natCast hp hi1 hip
  set r := (-walkVertexBefore p m i * ↑(u⁻¹)).val
  have hr_lt : r < p := ZMod.val_lt _
  have hr_eq : walkVertexBefore p m i + (r : ZMod p) * (i : ZMod p) = 0 := by
    rw [ZMod.natCast_zmod_val, ← hu]
    calc walkVertexBefore p m i + -walkVertexBefore p m i * ↑(u⁻¹) * (u : ZMod p)
      _ = walkVertexBefore p m i - walkVertexBefore p m i * (↑(u⁻¹) * (u : ZMod p)) := by
            ring
      _ = 0 := by rw [Units.inv_mul, mul_one, sub_self]
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hvb0 : walkVertexBefore p m i = 0 := by simpa [hr0] using hr_eq
    apply hm.2
    rw [mem_abacusResidueSeqOfRowMult_iff]
    refine ⟨i, hi, p - 1, by omega, ?_⟩
    rw [hvb0, zero_add, show p - 1 + 1 = p by omega, ZMod.natCast_self, zero_mul]
  · apply hm.2
    rw [mem_abacusResidueSeqOfRowMult_iff]
    refine ⟨i, hi, r - 1, by omega, ?_⟩
    rwa [show r - 1 + 1 = r by omega]

private theorem card_ofRowMult_lt_shift_first_nonzero {p k : ℕ} (hp : 3 ≤ p) (hk2 : 2 ≤ k)
    (hkp : k < p) (m : ℕ → ℕ) (hzero : ∀ j, 1 ≤ j → j < k → m j = 0) (hmk : 1 ≤ m k) :
    let m' := fun j ↦ if j = 1 then k else if j = k then m k - 1 else m j
    (ofRowMult p m).1 < (ofRowMult p m').1 := by
  intro m'; let m₀ : ℕ → ℕ := fun j ↦ if j = k then m k - 1 else m j
  have hm_eq : m = fun j ↦ if j = k then m₀ j + 1 else m₀ j := by
    ext j; simp only [m₀]; split_ifs with hjk
    · subst hjk; omega
    · rfl
  have hb₀_low : ∀ j < k, beadMultOfRowMult m₀ j = 0 := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; rw [beadMultOfRowMult_succ, ih (by omega)]
      simp [m₀, show j + 1 ≠ k by omega, hzero (j + 1) (by omega) hj]
  set S : ℤ := ∑ j ∈ Finset.Ico k p, (beadMultOfRowMult m₀ j : ℤ)
  have hd_k : 2 * ((ofRowMult p m).1 : ℤ) - 2 * ((ofRowMult p m₀).1 : ℤ) =
      2 * (k : ℤ) * S + 2 * (k : ℤ) * ((p : ℤ) - (k : ℤ)) := by
    conv_lhs => rw [hm_eq]; rw [delta_rowMult_two_mul_card (by omega) (by omega) hkp m₀]
    have hsum0 : ∑ j ∈ Finset.Ico 1 k, (beadMultOfRowMult m₀ j : ℤ) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hb₀_low j (Finset.mem_Ico.mp hj).2]
    rw [hsum0]; simp only [S]; ring
  let ms : ℕ → ℕ → ℕ := fun r j ↦ if j = 1 then r else m₀ j
  have hms0 : ms 0 = m₀ := by
    ext j; simp only [ms]; split_ifs with hj1
    · subst hj1; simp [m₀, show (1 : ℕ) ≠ k by omega, hzero 1 le_rfl hk2]
    · rfl
  have hmsk : ms k = m' := by ext j; simp only [ms, m', m₀]
  have hms_step : ∀ r, 2 * ((ofRowMult p (ms r)).1 : ℤ) - 2 * ((ofRowMult p m₀).1 : ℤ) =
      2 * (r : ℤ) * S + (r : ℤ) * ((r : ℤ) + 1) * ((p : ℤ) - 1) := by
    intro r; induction r with
    | zero => rw [hms0]; simp
    | succ r ih =>
      have hstep_fn : ms (r + 1) = fun j ↦ if j = 1 then ms r j + 1 else ms r j := by
        ext j; simp only [ms]; split_ifs <;> rfl
      have hb_ms : ∀ j ∈ Finset.Ico 1 p,
          (beadMultOfRowMult (ms r) j : ℤ) = (beadMultOfRowMult m₀ j : ℤ) + (r : ℤ) := by
        intro j hj; obtain ⟨hj1, hjp⟩ := Finset.mem_Ico.mp hj
        induction j, hj1 using Nat.le_induction with
        | base =>
          rw [show (1 : ℕ) = 0 + 1 by rfl, beadMultOfRowMult_succ, beadMultOfRowMult_succ,
            beadMultOfRowMult_zero, beadMultOfRowMult_zero]
          simp [ms, m₀, show (1 : ℕ) ≠ k by omega, hzero 1 le_rfl hk2]
        | succ j hj1 ihj =>
          rw [beadMultOfRowMult_succ, beadMultOfRowMult_succ]
          have hne1 : j + 1 ≠ 1 := by omega
          have hm_step : ms r (j + 1) = m₀ (j + 1) := by simp only [ms, hne1, ↓reduceIte]
          rw [hm_step]; push_cast
          have hprev := ihj (Finset.mem_Ico.mpr ⟨hj1, by omega⟩) (by omega)
          linarith
      have hsum_ms : ∑ j ∈ Finset.Ico 1 p, (beadMultOfRowMult (ms r) j : ℤ) =
          S + (r : ℤ) * ((p : ℤ) - 1) := by
        rw [Finset.sum_congr rfl hb_ms, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
          nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ p),
          ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ k) hkp.le,
          Finset.sum_eq_zero fun j hj ↦ by simp [hb₀_low j (Finset.mem_Ico.mp hj).2], zero_add]
        simp only [S, Nat.cast_one]; ring
      have hd1 := delta_rowMult_two_mul_card (by omega : 2 ≤ p) le_rfl (by omega : 1 < p) (ms r)
      dsimp only at hd1; rw [← hstep_fn, hsum_ms, show Finset.Ico 1 1 = ∅ by simp,
        Finset.sum_empty] at hd1; push_cast at hd1 ⊢; linarith
  have hfin := hms_step k; rw [hmsk] at hfin
  have hk_z : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk2
  have hp_z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have h1 : (0 : ℤ) < (k : ℤ) * ((k : ℤ) - 1) := by nlinarith
  have hpos : (0 : ℤ) < (k : ℤ) * ((k : ℤ) - 1) * ((p : ℤ) + 1) := by nlinarith
  linarith

private theorem exists_zmod_chain {p d : ℕ} (hp : Nat.Prime p) (hd1 : 1 ≤ d) (hdp : d < p)
    {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) (h0 : y + (d : ZMod p) = 0 ∨ x = (d : ZMod p)) :
    ∃ k ≤ p - 2, x + (k : ZMod p) * (d : ZMod p) = y ∧
      ∀ t ∈ Finset.Icc 1 k, x + (t : ZMod p) * (d : ZMod p) ≠ 0 := by
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u, hu⟩ := exists_unit_zmod_natCast hp hd1 hdp
  set k := ((y - x) * ↑(u⁻¹)).val; have hk_lt : k < p := ZMod.val_lt _
  have hk_eq : x + (k : ZMod p) * (d : ZMod p) = y := by
    rw [ZMod.natCast_zmod_val, ← hu]
    calc x + (y - x) * ↑(u⁻¹) * (u : ZMod p)
      _ = x + (y - x) * (↑(u⁻¹) * (u : ZMod p)) := by ring
      _ = y := by rw [Units.inv_mul, mul_one]; ring
  have hk_le : k ≤ p - 2 := by
    by_contra hgt
    have hk_eq_pred : k = p - 1 := by omega
    rw [hk_eq_pred, zmod_natCast_sub_one (by omega)] at hk_eq
    rcases h0 with h1 | rfl
    · apply hx; linear_combination hk_eq + h1
    · apply hy; linear_combination -hk_eq
  refine ⟨k, hk_le, hk_eq, fun t ht hz ↦ ?_⟩; obtain ⟨ht1, htk⟩ := Finset.mem_Icc.mp ht
  rcases h0 with h1 | rfl
  · have hd : ((k + 1 - t : ℕ) : ZMod p) * (u : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), hu]; push_cast; linear_combination hk_eq + h1 - hz
    exact zmod_natCast_mul_unit_ne_zero u (by omega) (by omega) hd
  · have hd : ((t + 1 : ℕ) : ZMod p) * (u : ZMod p) = 0 := by
      rw [hu]; push_cast; linear_combination hz
    exact zmod_natCast_mul_unit_ne_zero u (by omega) (by omega) hd

private theorem exists_gt_rowMult_of_zero {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    {m : ℕ → ℕ} (hm : IsValidRowMult p m) (hex : ∃ i ∈ Finset.Ico 1 p, m i = 0) :
    ∃ (m' : ℕ → ℕ) (hm' : IsValidRowMult p m'),
      (walkOfRowMult p m hm).length < (walkOfRowMult p m' hm').length ∧
      (ofRowMult p m).1 < (ofRowMult p m').1 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set S0 := {i ∈ Finset.Ico 1 p | m i = 0}
  have hS0 : S0.Nonempty := by
    obtain ⟨i, hi, hmi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hmi⟩⟩
  obtain ⟨i, hi_ico, hmi0, hmin0⟩ :
      ∃ i ∈ Finset.Ico 1 p, m i = 0 ∧ ∀ j ∈ Finset.Ico 1 p, m j = 0 → i ≤ j :=
    ⟨S0.min' hS0, (Finset.mem_filter.mp (Finset.min'_mem S0 hS0)).1,
      (Finset.mem_filter.mp (Finset.min'_mem S0 hS0)).2,
      fun j hj hmj ↦ Finset.min'_le S0 j (Finset.mem_filter.mpr ⟨hj, hmj⟩)⟩
  obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi_ico
  have hprev : ∀ j, 1 ≤ j → j < i → 0 < m j := fun j hj1 hji ↦ by
    by_contra h0; have := hmin0 j (Finset.mem_Ico.mpr ⟨hj1, by omega⟩) (by omega); omega
  rcases eq_or_lt_of_le hi1 with hi_eq1 | hi2
  · by_cases hall0 : ∀ j ∈ Finset.Ico 1 p, m j = 0
    · let m' : ℕ → ℕ := fun j ↦ if j = 1 then 1 else 0
      have hm' : IsValidRowMult p m' :=
        ⟨fun j hj ↦ by
            simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
            simp [m', show j ≠ 1 by omega],
         by rw [mem_abacusResidueSeqOfRowMult_iff]; rintro ⟨j, hj, t, ht, hz⟩
            by_cases hj1 : j = 1
            · subst hj1; simp only [m', ↓reduceIte] at ht
              have ht0 : t = 0 := by omega
              subst ht0
              simp only [walkVertexBefore_one, zero_add, Nat.cast_one, mul_one] at hz
              exact zmod_natCast_ne_zero (p := p) (a := 1) le_rfl (by omega)
                (by push_cast; exact hz)
            · simp [m', hj1] at ht⟩
      have hm1_zero : m 1 = 0 := hall0 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      exact ⟨m', hm',
        walkLength_lt_of_erase_le (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) hm hm'
          (fun x hx ↦ by rw [hall0 x (Finset.mem_erase.mp hx).2]; exact Nat.zero_le _)
          (by simp [m', hm1_zero]),
        card_ofRowMult_lt_of_le_of_lt (by omega) m m'
          (fun j hj ↦ by rw [hall0 j hj]; exact Nat.zero_le _)
          (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) (by simp [m', hm1_zero])⟩
    · push Not at hall0; set S1 := {j ∈ Finset.Ico 1 p | 0 < m j}
      have hS1 : S1.Nonempty := by
        obtain ⟨j, hj, hmj⟩ := hall0; exact ⟨j, Finset.mem_filter.mpr ⟨hj, by omega⟩⟩
      obtain ⟨k, hk_ico, hmk, hmin1⟩ :
          ∃ k ∈ Finset.Ico 1 p, 0 < m k ∧ ∀ j ∈ Finset.Ico 1 p, 0 < m j → k ≤ j :=
        ⟨S1.min' hS1, (Finset.mem_filter.mp (Finset.min'_mem S1 hS1)).1,
          (Finset.mem_filter.mp (Finset.min'_mem S1 hS1)).2,
          fun j hj hmj ↦ Finset.min'_le S1 j (Finset.mem_filter.mpr ⟨hj, hmj⟩)⟩
      obtain ⟨hk1, hkp⟩ := Finset.mem_Ico.mp hk_ico
      have hzero_lt : ∀ j, 1 ≤ j → j < k → m j = 0 := fun j hj1 hjk ↦ by
        by_contra hne; have := hmin1 j (Finset.mem_Ico.mpr ⟨hj1, by omega⟩) (by omega); omega
      have hm1_zero : m 1 = 0 := hi_eq1 ▸ hmi0
      have hk2 : 2 ≤ k := by
        rcases eq_or_lt_of_le hk1 with h1 | hgt
        · rw [← h1] at hmk; omega
        · exact hgt
      let m' : ℕ → ℕ := fun j ↦ if j = 1 then k else if j = k then m k - 1 else m j
      have hvb_k : walkVertexBefore p m k = 0 := Finset.sum_eq_zero fun j hj ↦ by
        obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.mp hj; simp [hzero_lt j hj1 hjk]
      have hvb'_k : walkVertexBefore p m' k = (k : ZMod p) := by
        rw [walkVertexBefore, ← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨le_rfl, hk2⟩),
          Finset.sum_eq_zero fun j hj ↦ by
            have hj' := Finset.mem_erase.mp hj; obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.mp hj'.2
            simp [m', hj'.1, show j ≠ k by omega, hzero_lt j hj1 hjk]]; simp [m']
      have hm' : IsValidRowMult p m' := isValidRowMult_of_interval (a := 1) (c := k + 1)
        le_rfl (by omega) hm
        (fun j hj ↦ by
          have hm0 := hm.1 j hj
          simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
          simp [m', show j ≠ 1 by omega, show j ≠ k by omega, hm0])
        (fun j hj ↦ by
          simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
          simp [m', show j ≠ 1 by omega, show j ≠ k by omega])
        (by rw [walkVertexBefore_succ (by omega : 1 ≤ k),
              walkVertexBefore_succ (by omega : 1 ≤ k), hvb'_k, hvb_k, zero_add]
            simp only [m', show k ≠ 1 by omega, ↓reduceIte, Nat.cast_sub hmk, Nat.cast_one]; ring)
        (fun j hj t ht hz ↦ by
          obtain ⟨hj1, hjk1⟩ := Finset.mem_Ico.mp hj
          rcases eq_or_lt_of_le hj1 with hj_eq1 | _
          · subst hj_eq1
            simp only [m', ↓reduceIte, walkVertexBefore_one, zero_add, Nat.cast_one, mul_one]
              at ht hz
            exact zmod_natCast_ne_zero (by omega) (by omega) hz
          · rcases eq_or_lt_of_le (show j ≤ k by omega) with hj_eq | hjk
            · subst hj_eq
              simp only [m', show j ≠ 1 by omega, ↓reduceIte] at ht
              apply hm.2; rw [mem_abacusResidueSeqOfRowMult_iff]
              refine ⟨j, hk_ico, t + 1, by omega, ?_⟩
              rw [hvb_k, zero_add, ← hz, hvb'_k]; push_cast; ring
            · simp [m', show j ≠ 1 by omega, show j ≠ k by omega, hzero_lt j hj1 hjk] at ht)
      have hlen_lt : (walkOfRowMult p m hm).length < (walkOfRowMult p m' hm').length := by
        have h1_mem : 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        have hk_erase : k ∈ (Finset.Ico 1 p).erase 1 :=
          Finset.mem_erase.mpr ⟨by omega, hk_ico⟩
        rw [walkLength_eq_sum_rowMult, walkLength_eq_sum_rowMult,
          ← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ hk_erase]
        conv_rhs =>
          rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ hk_erase]
        have hrem : ∑ x ∈ ((Finset.Ico 1 p).erase 1).erase k, m x =
            ∑ x ∈ ((Finset.Ico 1 p).erase 1).erase k, m' x :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hxk := (Finset.mem_erase.mp hx).1
            have hx1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [m', hx1, hxk]
        have hm'1 : m' 1 = k := by simp [m']
        have hm'k : m' k = m k - 1 := by simp [m', show k ≠ 1 by omega]
        omega
      exact ⟨m', hm', hlen_lt, card_ofRowMult_lt_shift_first_nonzero hp3 hk2 hkp m hzero_lt hmk⟩
  · rcases eq_or_lt_of_le (show i ≤ p - 1 by omega) with hip1 | hip2
    · set r := walkVertexBefore p m (p - 1); let c := if r = 1 then p - 2 else p - 1
      have hc_ico : c ∈ Finset.Ico 1 p := by
        simp only [c]; split_ifs <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hp2 : ((p - 2 : ℕ) : ZMod p) = -2 := by
        have h : ((p - 2 + 2 : ℕ) : ZMod p) = 0 := by
          rw [show p - 2 + 2 = p by omega, ZMod.natCast_self]
        push_cast at h; linear_combination h
      have hr_eq :
          walkVertexBefore p m (p - 2) + (m (p - 2) : ZMod p) * ((p - 2 : ℕ) : ZMod p) = r := by
        rw [← walkVertexBefore_succ (by omega), show p - 2 + 1 = p - 1 by omega]
      let m' : ℕ → ℕ := fun j ↦ if j = c then m c + 1 else m j
      have hc_ge : 1 ≤ c := (Finset.mem_Ico.mp hc_ico).1
      have hc_lt : c < p := (Finset.mem_Ico.mp hc_ico).2
      have hm_pred0 : m (p - 1) = 0 := hip1 ▸ hmi0
      have hm' : IsValidRowMult p m' := by
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · have hm0 := hm.1 j hj
          simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
          simp [m', show j ≠ c by omega, hm0]
        · rw [mem_abacusResidueSeqOfRowMult_iff]
          rintro ⟨j, hj, t, ht, hz⟩
          by_cases hjc : j = c
          · subst hjc
            simp only [m', ↓reduceIte] at ht
            rw [walkVertexBefore_congr (m := m) (m' := m')
              fun x hx ↦ by simp [m', show x ≠ c by omega]] at hz
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | ht_old
            · by_cases hr1 : r = 1
              · have hce : c = p - 2 := by simp [c, hr1]
                have hz' : walkVertexBefore p m (p - 2) +
                    ((m (p - 2) + 1 : ℕ) : ZMod p) * ((p - 2 : ℕ) : ZMod p) = 0 := by
                  simpa only [hce] using hz
                push_cast at hz'
                exact zmod_natCast_ne_zero (p := p) (a := 1) le_rfl (by omega)
                  (by push_cast; linear_combination -hz' + hr_eq + hr1 + hp2)
              · have hce : c = p - 1 := by simp [c, hr1]
                have hz' : walkVertexBefore p m (p - 1) +
                    ((m (p - 1) + 1 : ℕ) : ZMod p) * ((p - 1 : ℕ) : ZMod p) = 0 := by
                  simpa only [hce] using hz
                rw [hm_pred0, zmod_natCast_sub_one (by omega)] at hz'
                push_cast at hz'
                apply hr1; linear_combination hz'
            · exact hm.2 ((mem_abacusResidueSeqOfRowMult_iff m 0).mpr ⟨c, hc_ico, t, ht_old, hz⟩)
          · simp only [m', hjc, ↓reduceIte] at ht
            have hj_lt_pred : j < p - 1 := by
              by_contra hge
              have hj_eq : j = p - 1 := by have := (Finset.mem_Ico.mp hj).2; omega
              subst hj_eq; omega
            rw [walkVertexBefore_congr (m := m) (m' := m')
              fun x hx ↦ by
                have hxc : x ≠ c := by simp only [c]; split_ifs <;> omega
                simp [m', hxc]] at hz
            exact hm.2 ((mem_abacusResidueSeqOfRowMult_iff m 0).mpr ⟨j, hj, t, ht, hz⟩)
      exact ⟨m', hm',
        walkLength_lt_of_erase_le hc_ico hm hm'
          (fun _ _ ↦ by simp only [m']; split_ifs <;> subst_vars <;> omega)
          (by simp [m']),
        card_ofRowMult_lt_of_le_of_lt (by omega) m m'
          (fun _ _ ↦ by simp only [m']; split_ifs <;> subst_vars <;> omega) hc_ico (by simp [m'])⟩
    · set r := walkVertexBefore p m i
      have hr_ne : r ≠ 0 := by
        rw [show r = walkVertexBefore p m (i - 1 + 1) by rw [show i - 1 + 1 = i by omega]]
        exact mem_abacus_endpoint_ne_zero hm (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (hprev (i - 1) (by omega) (by omega))
      obtain ⟨a, ha_le, ha_eq, ha_av⟩ := exists_zmod_chain hp (show 1 ≤ i - 1 by omega)
        (by omega) hr_ne (fun h ↦ zmod_natCast_ne_zero (by omega) (by omega) (neg_eq_zero.mp h))
        (Or.inl (neg_add_cancel _))
      obtain ⟨b, hb_le, hb_eq, hb_av⟩ := exists_zmod_chain hp (show 1 ≤ i + 1 by omega)
        (by omega) (zmod_natCast_ne_zero (by omega) (by omega)) hr_ne (Or.inr rfl)
      let m' : ℕ → ℕ := fun j ↦
        if j = i - 1 then m (i - 1) + a else if j = i then 2 else if j = i + 1 then m (i + 1) + b
        else m j
      have hvb_low : walkVertexBefore p m' (i - 1) = walkVertexBefore p m (i - 1) :=
        walkVertexBefore_congr fun x hx ↦ by
          simp [m', show x ≠ i - 1 by omega, show x ≠ i by omega, show x ≠ i + 1 by omega]
      have hrd : walkVertexBefore p m (i - 1) + (m (i - 1) : ZMod p) * ((i - 1 : ℕ) : ZMod p) = r :=
        by rw [← walkVertexBefore_succ (by omega), show i - 1 + 1 = i by omega]
      have hvb_i : walkVertexBefore p m' i = -((i - 1 : ℕ) : ZMod p) := by
        rw [show i = i - 1 + 1 by omega, walkVertexBefore_succ (by omega), hvb_low]
        simp only [m', ↓reduceIte, Nat.cast_add]; push_cast; linear_combination hrd + ha_eq
      have hvb_i1 : walkVertexBefore p m' (i + 1) = ((i + 1 : ℕ) : ZMod p) := by
        rw [walkVertexBefore_succ hi1, hvb_i]
        simp only [m', show i ≠ i - 1 by omega, ↓reduceIte]
        rw [Nat.cast_sub hi1]; push_cast; ring
      have hm' : IsValidRowMult p m' := isValidRowMult_of_interval (a := i - 1) (c := i + 2)
        (by omega) (by omega) hm
        (fun j hj ↦ by
          have hm0 := hm.1 j hj
          simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
          simp [m', show j ≠ i - 1 by omega, show j ≠ i by omega, show j ≠ i + 1 by omega, hm0])
        (fun j hj ↦ by
          simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
          simp [m', show j ≠ i - 1 by omega, show j ≠ i by omega, show j ≠ i + 1 by omega])
        (by rw [walkVertexBefore_succ (by omega : 1 ≤ i + 1), hvb_i1,
              walkVertexBefore_succ (by omega : 1 ≤ i + 1), walkVertexBefore_succ hi1, hmi0]
            simp only [m', show i + 1 ≠ i - 1 by omega, show i + 1 ≠ i by omega, ↓reduceIte,
              Nat.cast_add, Nat.cast_zero, zero_mul, add_zero]
            push_cast at hb_eq ⊢
            linear_combination hb_eq)
        (fun j hj t ht hz ↦ by
          obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
          rcases eq_or_lt_of_le hj1 with hj_eq | hgt1
          · subst hj_eq
            simp only [m', ↓reduceIte] at ht; rw [hvb_low] at hz
            by_cases hto : t < m (i - 1)
            · exact hm.2 ((mem_abacusResidueSeqOfRowMult_iff m 0).mpr
                ⟨i - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, t, hto, hz⟩)
            · have heq :
                  walkVertexBefore p m (i - 1) + ((t + 1 : ℕ) : ZMod p) * ((i - 1 : ℕ) : ZMod p) =
                    r + ((t + 1 - m (i - 1) : ℕ) : ZMod p) * ((i - 1 : ℕ) : ZMod p) := by
                rw [Nat.cast_sub (show m (i - 1) ≤ t + 1 by omega)]
                push_cast at hrd ⊢; linear_combination hrd
              rw [heq] at hz
              exact ha_av (t + 1 - m (i - 1)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hz
          · rcases eq_or_lt_of_le (show i ≤ j by omega) with hji_eq | hgt2
            · subst hji_eq
              simp only [m', show i ≠ i - 1 by omega, ↓reduceIte] at ht
              rw [hvb_i, Nat.cast_sub hi1] at hz; push_cast at hz
              rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with ht1 | ht0
              · subst ht1
                simp only [Nat.cast_one] at hz
                exact zmod_natCast_ne_zero (p := p) (a := i + 1) (by omega) (by omega)
                  (by rw [Nat.cast_add, Nat.cast_one]; linear_combination hz)
              · have ht_eq0 : t = 0 := by omega
                subst ht_eq0
                exact zmod_natCast_ne_zero (p := p) (a := 1) le_rfl (by omega)
                  (by push_cast; linear_combination hz)
            · have hj_eq : j = i + 1 := by omega
              subst hj_eq
              simp only [m', show i + 1 ≠ i - 1 by omega, show i + 1 ≠ i by omega, ↓reduceIte]
                at ht
              rw [hvb_i1] at hz
              by_cases htb : t < b
              · exact hb_av (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hz
              · apply hm.2; rw [mem_abacusResidueSeqOfRowMult_iff]
                refine ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, t - b, by omega, ?_⟩
                rw [walkVertexBefore_succ hi1, hmi0]; simp only [Nat.cast_zero, zero_mul, add_zero]
                dsimp only [r] at hb_eq
                push_cast at hz hb_eq ⊢
                rw [Nat.cast_sub (show b ≤ t by omega)]
                linear_combination hz - hb_eq)
      exact ⟨m', hm',
        walkLength_lt_of_erase_le (c := i) hi_ico hm hm'
          (fun _ _ ↦ by simp only [m']; split_ifs <;> subst_vars <;> omega)
          (by simp [m', show i ≠ i - 1 by omega, hmi0]),
        card_ofRowMult_lt_of_le_of_lt (by omega) m m'
          (fun _ _ ↦ by simp only [m']; split_ifs <;> subst_vars <;> omega) hi_ico
          (by simp [m', show i ≠ i - 1 by omega, hmi0])⟩

/-- **Lemma 4.3(a)**: For an odd prime `p`, every row multiplicity `rowMult p μ i` (`1 ≤ i < p`) of
a largest rightmost $p$-core $p'$-partition `μ` is strictly positive. -/
theorem rowMult_pos_of_isLargest {p n i : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hi : i ∈ Finset.Ico 1 p) {μ : Nat.Partition n} (hcore : μ.IsCore p)
    (hpprime : IsPPrimePartition p μ) (hrm : IsRightmostAbacus p μ)
    (hlargest : ∀ (n' : ℕ) (μ' : Nat.Partition n'), IsPCorePPrime p μ' → n' ≤ n) :
    0 < rowMult p μ i := by
  by_contra h0
  obtain ⟨m', hm', _, hlt⟩ := exists_gt_rowMult_of_zero hp hp_odd
    (isValidRowMult_rowMult hp.two_le hcore hpprime hrm) ⟨i, hi, by omega⟩
  have hrec : (ofRowMult p (rowMult p μ)).1 = n :=
    congrArg Sigma.fst (ofRowMult_rowMult hp.pos hcore hrm)
  have hlt' : n < (ofRowMult p m').1 := hrec ▸ hlt
  have hle := hlargest (ofRowMult p m').1 (ofRowMult p m').2
    ⟨isCore_ofRowMult hp.pos m', (isPPrimePartition_ofRowMult_iff hp.two_le m').mpr hm'.2⟩
  exact Nat.not_lt.mpr hle hlt'

/-- **Lemma 4.3(b)**: For an odd prime `p`, a longest walk `w` on $\mathcal{G}_p$ traverses at
least one `i`-edge for every `i ∈ Finset.Ico 1 p`. -/
theorem walk_uses_all_labels_of_isLongest {p i : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hi : i ∈ Finset.Ico 1 p) {w : AdditiveResidueWalk p}
    (hlongest : ∀ w' : AdditiveResidueWalk p, w'.length ≤ w.length) :
    0 < w.rowMult i := by
  by_contra h0
  obtain ⟨m', hm', hlt, _⟩ :=
    exists_gt_rowMult_of_zero hp hp_odd w.isValidRowMult_rowMult ⟨i, hi, by omega⟩
  rw [walkOfRowMult_rowMult] at hlt
  have hle := hlongest (walkOfRowMult p m' hm')
  exact Nat.not_lt.mpr hle hlt

/-- **Lemma 4.4**: For an odd prime `p` and `i ∈ Finset.Ico 1 p`, if `s` is the endpoint of the
final `i`-edge in a longest walk `w` on $\mathcal{G}_p$, then `s + 1` cannot be reached from `s`
by a nonempty sequence of `i`-edges avoiding `0`. -/
theorem not_reachable_succ_final_endpoint {p i : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hi : i ∈ Finset.Ico 1 p) {w : AdditiveResidueWalk p}
    (hlongest : ∀ w' : AdditiveResidueWalk p, w'.length ≤ w.length) :
    let s := walkVertexBefore p w.rowMult (i + 1)
    ¬ ∃ k : ℕ, 1 ≤ k ∧
      s + (k : ZMod p) * (i : ZMod p) = s + 1 ∧
      ∀ t ∈ Finset.Icc 1 k, s + (t : ZMod p) * (i : ZMod p) ≠ 0 := by
  intro s ⟨k, hk1, hreach, havoid⟩
  obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi
  set m := w.rowMult; have hm := w.isValidRowMult_rowMult
  have hk_mul : (k : ZMod p) * (i : ZMod p) = 1 := by linear_combination hreach
  rcases eq_or_lt_of_le (show i ≤ p - 1 by omega) with hip1 | hip2
  · let m' : ℕ → ℕ := fun j ↦ if j = p - 1 then m (p - 1) + k else m j
    have hvb_low : walkVertexBefore p m' (p - 1) = walkVertexBefore p m (p - 1) :=
      walkVertexBefore_congr fun x hx ↦ by simp [m', show x ≠ p - 1 by omega]
    have hm' : IsValidRowMult p m' := by
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
        simp only [m, m', show j ≠ p - 1 by omega, ↓reduceIte]
        exact hm.1 j (by simp [Finset.mem_Ico]; omega)
      · rw [mem_abacusResidueSeqOfRowMult_iff]; rintro ⟨j, hj, t, ht, hz⟩
        obtain ⟨hj1, hjp⟩ := Finset.mem_Ico.mp hj
        rcases eq_or_lt_of_le (show j ≤ p - 1 by omega) with hj_eq | hlt_pred
        · subst hj_eq
          simp only [m', ↓reduceIte] at ht; rw [hvb_low] at hz
          by_cases hto : t < m (p - 1)
          · exact hm.2 ((mem_abacusResidueSeqOfRowMult_iff m 0).mpr ⟨p - 1, hj, t, hto, hz⟩)
          · have hmi_eq : m (p - 1) = m i := congrArg m hip1.symm
            rw [hmi_eq] at hto
            have hs_def :
                walkVertexBefore p m i + (m i : ZMod p) * (i : ZMod p) = s :=
              (walkVertexBefore_succ hi1 m).symm
            have heq :
                walkVertexBefore p m (p - 1) + ((t + 1 : ℕ) : ZMod p) * ((p - 1 : ℕ) : ZMod p) =
                  s + ((t + 1 - m i : ℕ) : ZMod p) * (i : ZMod p) := by
              rw [← hip1] at hz ⊢
              rw [Nat.cast_sub (by omega)]; push_cast; linear_combination hs_def
            rw [heq] at hz
            exact havoid (t + 1 - m i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hz
        · simp only [m', show j ≠ p - 1 by omega, ↓reduceIte] at ht
          have hvb_j : walkVertexBefore p m' j = walkVertexBefore p m j :=
            walkVertexBefore_congr fun x hx ↦ by simp [m', show x ≠ p - 1 by omega]
          rw [hvb_j] at hz
          exact hm.2 ((mem_abacusResidueSeqOfRowMult_iff m 0).mpr ⟨j, hj, t, ht, hz⟩)
    have hlen := walkLength_lt_of_erase_le (c := p - 1)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hm hm'
      (fun x _ ↦ by
        change m x ≤ m' x
        dsimp only [m']; split_ifs <;> subst_vars <;> omega)
      (by change m (p - 1) < m' (p - 1); simp [m']; omega)
    rw [walkOfRowMult_rowMult] at hlen; have := hlongest (walkOfRowMult p m' hm'); omega
  · have hmi1 : 0 < m (i + 1) :=
      walk_uses_all_labels_of_isLongest hp hp_odd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hlongest
    let m' : ℕ → ℕ := fun j ↦
      if j = i then m i + k + 1 else if j = i + 1 then m (i + 1) - 1 else m j
    have hvb_low : walkVertexBefore p m' i = walkVertexBefore p m i :=
      walkVertexBefore_congr fun x hx ↦ by simp [m', show x ≠ i by omega, show x ≠ i + 1 by omega]
    have hsd : walkVertexBefore p m i + (m i : ZMod p) * (i : ZMod p) = s :=
      (walkVertexBefore_succ hi1 m).symm
    have hvb_i1 : walkVertexBefore p m' (i + 1) = s + ((i + 1 : ℕ) : ZMod p) := by
      rw [walkVertexBefore_succ hi1, hvb_low]
      simp only [m', ↓reduceIte, Nat.cast_add]; push_cast; linear_combination hsd + hk_mul
    have hm' : IsValidRowMult p m' := isValidRowMult_of_interval (a := i) (c := i + 2)
      hi1 (by omega) hm
      (fun j hj ↦ by
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
        simp only [m', show j ≠ i by omega, show j ≠ i + 1 by omega, ↓reduceIte]
        exact hm.1 j (by simp [Finset.mem_Ico]; omega))
      (fun j hj ↦ by
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
        simp only [m', show j ≠ i by omega, show j ≠ i + 1 by omega, ↓reduceIte]
        rfl)
      (by rw [walkVertexBefore_succ (by omega : 1 ≤ i + 1), hvb_i1,
            walkVertexBefore_succ (by omega : 1 ≤ i + 1)]
          simp only [m', show i + 1 ≠ i by omega, ↓reduceIte, Nat.cast_sub hmi1, Nat.cast_one]
          push_cast; ring)
      (fun j hj t ht hz ↦ by
        obtain ⟨hij, hj2⟩ := Finset.mem_Ico.mp hj
        rcases eq_or_lt_of_le hij with hij_eq | hgt
        · subst hij_eq
          simp only [m', ↓reduceIte] at ht; rw [hvb_low] at hz
          by_cases hto : t < m i
          · exact hm.2 ((mem_abacusResidueSeqOfRowMult_iff m 0).mpr ⟨i, hi, t, hto, hz⟩)
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | ht_k
            · apply hm.2; rw [mem_abacusResidueSeqOfRowMult_iff]
              refine ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, 0, hmi1, ?_⟩
              have heq : walkVertexBefore p m i + ((m i + k + 1 : ℕ) : ZMod p) * (i : ZMod p) =
                  s + ((0 + 1 : ℕ) : ZMod p) * ((i + 1 : ℕ) : ZMod p) := by
                push_cast; linear_combination hsd + hk_mul
              rwa [heq] at hz
            · have heq : walkVertexBefore p m i + ((t + 1 : ℕ) : ZMod p) * (i : ZMod p) =
                  s + ((t + 1 - m i : ℕ) : ZMod p) * (i : ZMod p) := by
                rw [Nat.cast_sub (by omega)]; push_cast; linear_combination hsd
              rw [heq] at hz
              exact havoid (t + 1 - m i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hz
        · have hj_eq : j = i + 1 := by omega
          subst hj_eq
          simp only [m', show i + 1 ≠ i by omega, ↓reduceIte] at ht; rw [hvb_i1] at hz
          have ht' : t < w.rowMult (i + 1) - 1 := ht
          dsimp only [m] at hmi1
          apply hm.2; rw [mem_abacusResidueSeqOfRowMult_iff]
          refine ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, t + 1,
            Nat.lt_sub_iff_add_lt.mp ht', ?_⟩
          rw [← hz]; push_cast; ring)
    have hlen : (walkOfRowMult p m hm).length < (walkOfRowMult p m' hm').length := by
      rw [walkLength_eq_sum_rowMult, walkLength_eq_sum_rowMult]
      have hi1_mem : i + 1 ∈ (Finset.Ico 1 p).erase i :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi1_mem]
      conv_rhs => rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi1_mem]
      have hrest : ∑ x ∈ ((Finset.Ico 1 p).erase i).erase (i + 1), m x ≤
          ∑ x ∈ ((Finset.Ico 1 p).erase i).erase (i + 1), m' x := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hx1 : x ≠ i + 1 := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        change m x ≤ m' x
        simp only [m', hx0, hx1, ↓reduceIte]; exact le_rfl
      have hmi_eq : m' i = m i + k + 1 := by simp [m']
      have hmi1_eq : m' (i + 1) = m (i + 1) - 1 := by simp [m']
      dsimp only [m] at hmi1
      omega
    rw [walkOfRowMult_rowMult] at hlen; have := hlongest (walkOfRowMult p m' hm'); omega

end Papers.arxiv_2207_01824
