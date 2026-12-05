module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Gudmundsson, Zijin Huang, Sampson
   Wong, "Approximating the lambda-low-density value", arXiv:2211.07039,
   https://arxiv.org/abs/2211.07039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07039.Preprocess
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal Compressed Quadtree Construction (`arXiv:2211.07039`)

Formalizes Har-Peled Lemma 2.11 (`clemma:quadtree_from_squares`, `main.tex:463-466`) and
`O(n log n)` segment-to-node association for the static compressed quadtree of Section 3.3.

## Main definitions

- `Papers.arxiv_2211_07039.CompressedQuadtree` and
  `Papers.arxiv_2211_07039.buildCompressedQuadtree`: `O(m log m)` minimal compressed quadtree
  builder using `Z`-order sorting, adjacent-LCA closure, and a linear-time monotone stack.
- `Papers.arxiv_2211_07039.buildAssocNodes`: `O(n log n)` two-pointer index matching mapping each
  segment to its `≤ 121` associated node indices in the compressed quadtree.

## Main results

- `Papers.arxiv_2211_07039.clemma_quadtree_from_squares`: Lemma `clemma:quadtree_from_squares`
  (Har-Peled Lemma 2.11, `main.tex:463-466`).
- `Papers.arxiv_2211_07039.buildAssocNodes_spec` and
  `Papers.arxiv_2211_07039.buildAssocNodes_time`: correctness and `O(n log n)` time bound for
  segment-to-node pointer assignment.
-/

public section

namespace Papers.arxiv_2211_07039

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-! ### Section 3.3a: Minimal Compressed Quadtree (`clemma:quadtree_from_squares`) -/

/-- Collects adjacent LCAs `L[k].lca L[k + 1]` of a `Z`-sorted list (`1` tick per step). -/
def adjacentLCAs : List CanonicalSquare → TimeM ℕ (List CanonicalSquare)
  | [] => return []
  | [_] => return []
  | a :: b :: rest => do
    TimeM.tick 1
    let tail ← adjacentLCAs (b :: rest)
    return a.lca b :: tail

private lemma adjacentLCAs_time (L : List CanonicalSquare) :
    (adjacentLCAs L).time ≤ L.length := by
  induction L with
  | nil => simp [adjacentLCAs]
  | cons a xs ih =>
    cases xs with
    | nil => simp [adjacentLCAs]
    | cons b rest =>
      simp only [adjacentLCAs, time_bind, time_tick, time_pure, List.length_cons] at ih ⊢
      omega

private lemma adjacentLCAs_length_le (L : List CanonicalSquare) :
    ⟪adjacentLCAs L⟫.length ≤ L.length := by
  induction L with
  | nil => simp [adjacentLCAs]
  | cons a xs ih =>
    cases xs with
    | nil => simp [adjacentLCAs]
    | cons b rest =>
      simp only [adjacentLCAs, ret_bind, ret_pure, List.length_cons] at ih ⊢
      omega

private lemma mem_adjacentLCAs_iff (L : List CanonicalSquare) (w : CanonicalSquare) :
    w ∈ ⟪adjacentLCAs L⟫ ↔
      ∃ (k : ℕ) (h1 : k < L.length) (h2 : k + 1 < L.length), w = (L[k]'h1).lca (L[k + 1]'h2) := by
  induction L with
  | nil => simp [adjacentLCAs]
  | cons a xs ih =>
    cases xs with
    | nil =>
      simp only [adjacentLCAs, ret_pure, List.not_mem_nil, false_iff, not_exists]
      intro k h1 h2; simp at h2
    | cons b rest =>
      simp only [adjacentLCAs, ret_bind, ret_pure, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨k, h1, h2, heq⟩)
        · exact ⟨0, by simp, by simp, rfl⟩
        · exact ⟨k + 1, by simpa using Nat.succ_lt_succ h1, by simpa using Nat.succ_lt_succ h2, heq⟩
      · rintro ⟨k, h1, h2, heq⟩
        cases k with
        | zero => exact Or.inl heq
        | succ k' =>
          exact Or.inr ⟨k', by simpa using Nat.lt_of_succ_lt_succ h1,
            by simpa using Nat.lt_of_succ_lt_succ h2, heq⟩

/-- Computes the `Z`-sorted, duplicate-free, LCA-closed vertex set `V` containing
`CanonicalSquare.root` and all squares of `C` (`≤ 2 |C| + 1` squares in `O(|C| log |C|)` time). -/
def lcaClosure (C : List CanonicalSquare) : TimeM ℕ (List CanonicalSquare) := do
  let s1 ← mergeSort (CanonicalSquare.root :: C)
  let u1 ← dedupSorted s1
  let lcas ← adjacentLCAs u1
  let s2 ← mergeSort (u1 ++ lcas)
  dedupSorted s2

private lemma lca_of_le_triple {a b c : CanonicalSquare} (hab : a ≤ b) (hbc : b ≤ c) :
    a.lca (b.lca c) = a.lca c := by
  apply CanonicalSquare.toPath_injective
  have hb : (a.lca c).toPath <+: b.toPath :=
    CanonicalSquare.isPrefix_of_le_of_le hab hbc
      (CanonicalSquare.lca_isPrefix_left a c) (CanonicalSquare.lca_isPrefix_right a c)
  have h1 : (a.lca c).toPath <+: (a.lca (b.lca c)).toPath :=
    CanonicalSquare.isPrefix_lca_iff.mpr
      ⟨CanonicalSquare.lca_isPrefix_left a c,
       CanonicalSquare.isPrefix_lca_iff.mpr ⟨hb, CanonicalSquare.lca_isPrefix_right a c⟩⟩
  have h2 : (a.lca (b.lca c)).toPath <+: (a.lca c).toPath :=
    CanonicalSquare.isPrefix_lca_iff.mpr
      ⟨CanonicalSquare.lca_isPrefix_left a _,
       (CanonicalSquare.lca_isPrefix_right a _).trans (CanonicalSquare.lca_isPrefix_right b c)⟩
  exact (List.IsPrefix.eq_of_length h1 (le_antisymm h1.length_le h2.length_le)).symm

private lemma lca_pair_eq_min_max (a b c d : CanonicalSquare) :
    (a.lca b).lca (c.lca d) = (min (min a b) (min c d)).lca (max (max a b) (max c d)) := by
  -- Both sides equal the unique deepest common prefix of `{a, b, c, d}`.
  let m := min (min a b) (min c d)
  let M := max (max a b) (max c d)
  have hma : m ≤ a := le_trans (min_le_left _ _) (min_le_left _ _)
  have hmb : m ≤ b := le_trans (min_le_left _ _) (min_le_right _ _)
  have hmc : m ≤ c := le_trans (min_le_right _ _) (min_le_left _ _)
  have hmd : m ≤ d := le_trans (min_le_right _ _) (min_le_right _ _)
  have haM : a ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hbM : b ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcM : c ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hdM : d ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hmM_mem : ∀ x, m ≤ x → x ≤ M → (m.lca M).toPath <+: x.toPath := fun x h1 h2 ↦
    CanonicalSquare.isPrefix_of_le_of_le h1 h2
      (CanonicalSquare.lca_isPrefix_left m M) (CanonicalSquare.lca_isPrefix_right m M)
  have h1 : (m.lca M).toPath <+: ((a.lca b).lca (c.lca d)).toPath :=
    CanonicalSquare.isPrefix_lca_iff.mpr
      ⟨CanonicalSquare.isPrefix_lca_iff.mpr ⟨hmM_mem a hma haM, hmM_mem b hmb hbM⟩,
       CanonicalSquare.isPrefix_lca_iff.mpr ⟨hmM_mem c hmc hcM, hmM_mem d hmd hdM⟩⟩
  have hpre_all : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) →
      ((a.lca b).lca (c.lca d)).toPath <+: x.toPath := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (CanonicalSquare.lca_isPrefix_left _ _).trans (CanonicalSquare.lca_isPrefix_left _ _)
    · exact (CanonicalSquare.lca_isPrefix_left _ _).trans (CanonicalSquare.lca_isPrefix_right _ _)
    · exact (CanonicalSquare.lca_isPrefix_right _ _).trans (CanonicalSquare.lca_isPrefix_left _ _)
    · exact (CanonicalSquare.lca_isPrefix_right _ _).trans (CanonicalSquare.lca_isPrefix_right _ _)
  have hm_in : m = a ∨ m = b ∨ m = c ∨ m = d := by
    rcases min_choice (min a b) (min c d) with h | h
    · rw [show m = min a b from h]
      rcases min_choice a b with h' | h' <;> simp [h']
    · rw [show m = min c d from h]
      rcases min_choice c d with h' | h' <;> simp [h']
  have hM_in : M = a ∨ M = b ∨ M = c ∨ M = d := by
    rcases max_choice (max a b) (max c d) with h | h
    · rw [show M = max a b from h]
      rcases max_choice a b with h' | h' <;> simp [h']
    · rw [show M = max c d from h]
      rcases max_choice c d with h' | h' <;> simp [h']
  have h2 : ((a.lca b).lca (c.lca d)).toPath <+: (m.lca M).toPath :=
    CanonicalSquare.isPrefix_lca_iff.mpr ⟨hpre_all m hm_in, hpre_all M hM_in⟩
  exact CanonicalSquare.toPath_injective
    (List.IsPrefix.eq_of_length h2 (le_antisymm h2.length_le h1.length_le))

private lemma lcaClosure_spec (C : List CanonicalSquare) :
    let V := ⟪lcaClosure C⟫
    V.Pairwise (· < ·) ∧
      V.length ≤ 2 * C.length + 1 ∧
      CanonicalSquare.root ∈ V ∧
      (∀ c ∈ C, c ∈ V) ∧
      (∀ x ∈ V, ∀ y ∈ V, x.lca y ∈ V) ∧
      (lcaClosure C).time ≤
        (2 * C.length + 1) * Nat.clog 2 (2 * C.length + 1) +
        (C.length + 1) * Nat.clog 2 (C.length + 1) + 4 * C.length + 3 := by
  dsimp only
  let s1 := ⟪mergeSort (CanonicalSquare.root :: C)⟫
  let u1 := ⟪dedupSorted s1⟫
  let lcas := ⟪adjacentLCAs u1⟫
  let s2 := ⟪mergeSort (u1 ++ lcas)⟫
  let V := ⟪dedupSorted s2⟫
  have hs1_sort : s1.Pairwise (· ≤ ·) := mergeSort_sorted _
  have hs1_perm : List.Perm s1 (CanonicalSquare.root :: C) := mergeSort_perm _
  have hs1_len : s1.length = C.length + 1 := mergeSort_same_length _
  have hu1_strict : u1.Pairwise (· < ·) := dedupSorted_strictSorted hs1_sort
  have hu1_sort : u1.Pairwise (· ≤ ·) := hu1_strict.imp fun h ↦ h.le
  have hu1_len : u1.length ≤ C.length + 1 := (dedupSorted_length_le s1).trans (by omega)
  have hu1_mem : ∀ c, c ∈ u1 ↔ c = CanonicalSquare.root ∨ c ∈ C := fun c ↦ by
    simp [u1, mem_dedupSorted_iff, hs1_perm.mem_iff]
  have hlcas_len : lcas.length ≤ u1.length - 1 := by
    cases hu : u1 with
    | nil => simp [lcas, hu, adjacentLCAs]
    | cons a as =>
      have : ∀ (x : CanonicalSquare) (xs : List CanonicalSquare),
          ⟪adjacentLCAs (x :: xs)⟫.length = xs.length := by
        intro x xs
        induction xs generalizing x with
        | nil => simp [adjacentLCAs]
        | cons y ys ih => simp [adjacentLCAs, ih]
      simp [lcas, hu, this]
  have hcomb_len : (u1 ++ lcas).length ≤ 2 * C.length + 1 := by
    rw [List.length_append]
    omega
  have hs2_sort : s2.Pairwise (· ≤ ·) := mergeSort_sorted _
  have hs2_perm : List.Perm s2 (u1 ++ lcas) := mergeSort_perm _
  have hs2_len : s2.length = (u1 ++ lcas).length := mergeSort_same_length _
  have hV_eq : ⟪lcaClosure C⟫ = V := by simp [lcaClosure, V, s2, lcas, u1, s1]
  rw [hV_eq]
  have hV_mem : ∀ w, w ∈ V ↔ w ∈ u1 ∨ w ∈ lcas := fun w ↦ by
    simp [V, mem_dedupSorted_iff, hs2_perm.mem_iff, List.mem_append]
  have hu1_lca_in_V : ∀ a ∈ u1, ∀ b ∈ u1, a.lca b ∈ V := by
    intro a ha b hb
    rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases CanonicalSquare.exists_adjacent_lca hu1_sort hij hj with ⟨k, hk1, hk2, _, _, heq⟩
      rw [hV_mem, heq]
      exact Or.inr ((mem_adjacentLCAs_iff u1 _).mpr ⟨k, hk1, hk2, rfl⟩)
    · rw [CanonicalSquare.lca_self, hV_mem]
      exact Or.inl ha
    · rw [CanonicalSquare.lca_comm]
      rcases CanonicalSquare.exists_adjacent_lca hu1_sort hji hi with ⟨k, hk1, hk2, _, _, heq⟩
      rw [hV_mem, heq]
      exact Or.inr ((mem_adjacentLCAs_iff u1 _).mpr ⟨k, hk1, hk2, rfl⟩)
  refine ⟨dedupSorted_strictSorted hs2_sort, (dedupSorted_length_le s2).trans (by omega),
    (hV_mem _).mpr (Or.inl ((hu1_mem _).mpr (Or.inl rfl))),
    fun c hc ↦ (hV_mem _).mpr (Or.inl ((hu1_mem _).mpr (Or.inr hc))), ?_, ?_⟩
  · intro x hx y hy
    have hx_pair : ∃ a ∈ u1, ∃ b ∈ u1, x = a.lca b := by
      rcases (hV_mem x).mp hx with h | h
      · exact ⟨x, h, x, h, (CanonicalSquare.lca_self x).symm⟩
      · rcases (mem_adjacentLCAs_iff u1 x).mp h with ⟨k, hk1, hk2, rfl⟩
        exact ⟨u1[k]'hk1, List.getElem_mem hk1, u1[k + 1]'hk2, List.getElem_mem hk2, rfl⟩
    have hy_pair : ∃ c ∈ u1, ∃ d ∈ u1, y = c.lca d := by
      rcases (hV_mem y).mp hy with h | h
      · exact ⟨y, h, y, h, (CanonicalSquare.lca_self y).symm⟩
      · rcases (mem_adjacentLCAs_iff u1 y).mp h with ⟨k, hk1, hk2, rfl⟩
        exact ⟨u1[k]'hk1, List.getElem_mem hk1, u1[k + 1]'hk2, List.getElem_mem hk2, rfl⟩
    rcases hx_pair with ⟨a, ha, b, hb, rfl⟩
    rcases hy_pair with ⟨c, hc, d, hd, rfl⟩
    rw [lca_pair_eq_min_max]
    have hmin_mem : min (min a b) (min c d) ∈ u1 := by
      rcases min_choice (min a b) (min c d) with h | h <;> rw [h]
      · rcases min_choice a b with h' | h' <;> rw [h'] <;> assumption
      · rcases min_choice c d with h' | h' <;> rw [h'] <;> assumption
    have hmax_mem : max (max a b) (max c d) ∈ u1 := by
      rcases max_choice (max a b) (max c d) with h | h <;> rw [h]
      · rcases max_choice a b with h' | h' <;> rw [h'] <;> assumption
      · rcases max_choice c d with h' | h' <;> rw [h'] <;> assumption
    exact hu1_lca_in_V _ hmin_mem _ hmax_mem
  · simp only [lcaClosure, time_bind]
    have ht1 : (mergeSort (CanonicalSquare.root :: C)).time ≤
        (C.length + 1) * Nat.clog 2 (C.length + 1) := mergeSort_time _
    have ht2 : (dedupSorted s1).time = s1.length := dedupSorted_time s1
    have ht3 : (adjacentLCAs u1).time ≤ u1.length := adjacentLCAs_time u1
    have ht4 : (mergeSort (u1 ++ lcas)).time ≤
        (u1 ++ lcas).length * Nat.clog 2 (u1 ++ lcas).length := mergeSort_time _
    have ht4' : (u1 ++ lcas).length * Nat.clog 2 (u1 ++ lcas).length ≤
        (2 * C.length + 1) * Nat.clog 2 (2 * C.length + 1) :=
      Nat.mul_le_mul hcomb_len (Nat.clog_mono_right 2 hcomb_len)
    have ht5 : (dedupSorted s2).time = s2.length := dedupSorted_time s2
    change (mergeSort (CanonicalSquare.root :: C)).time +
      ((dedupSorted s1).time + ((adjacentLCAs u1).time +
        ((mergeSort (u1 ++ lcas)).time + (dedupSorted s2).time))) ≤ _
    omega

/-- Constant-time prefix test `a.toPath <+: b.toPath` (equivalent to `b.toSet ⊆ a.toSet`). -/
def isPrefixBool (a b : CanonicalSquare) : Bool :=
  decide (a.level ≤ b.level ∧
    b.ix / 2 ^ (b.level - a.level) = a.ix ∧
    b.iy / 2 ^ (b.level - a.level) = a.iy)

lemma isPrefixBool_eq_true (a b : CanonicalSquare) :
    isPrefixBool a b = true ↔ a.toPath <+: b.toPath := by
  unfold isPrefixBool
  rw [decide_eq_true_eq, ← CanonicalSquare.isPrefix_toPath_iff_div]

/-- Indexed minimal compressed quadtree structure (`main.tex:463-466`). Nodes are indexed in
strictly increasing `Z`-order (`0` is `CanonicalSquare.root`), so every child has strictly larger
index than its parent. -/
structure CompressedQuadtree where
  /-- Number of nodes (`≥ 1`). -/
  numNodes : ℕ
  /-- The canonical square `□_v` of each node `v`. -/
  sq : Fin numNodes → CanonicalSquare
  /-- Parent pointer (`none` for root `0`, `some p` with `p < v` for non-root nodes). -/
  parent : Fin numNodes → Option (Fin numNodes)
  /-- Children list of each node (`≤ 4` children, all with strictly larger index). -/
  children : Fin numNodes → List (Fin numNodes)

/-- Well-formedness invariants of a minimal compressed quadtree. -/
structure CompressedQuadtree.Valid (T : CompressedQuadtree) : Prop where
  /-- At least one node (the root `[0, 1)²`). -/
  pos : 0 < T.numNodes
  /-- Node `0` is `CanonicalSquare.root`. -/
  root_eq : T.sq ⟨0, pos⟩ = CanonicalSquare.root
  /-- Node squares are strictly increasing in `Z`-order. -/
  strictMono : StrictMono T.sq
  /-- The set of node squares is LCA-closed. -/
  lca_closed : ∀ u v : Fin T.numNodes, ∃ w : Fin T.numNodes, T.sq w = (T.sq u).lca (T.sq v)
  /-- Root has no parent. -/
  parent_root : T.parent ⟨0, pos⟩ = none
  /-- Every non-root node `v` has a parent `p < v` which is its deepest proper ancestor in `T`. -/
  parent_spec : ∀ v : Fin T.numNodes, v.val ≠ 0 →
    ∃ p : Fin T.numNodes, T.parent v = some p ∧ p.val < v.val ∧
      (T.sq p).toPath <+: (T.sq v).toPath ∧
      ∀ w : Fin T.numNodes, w ≠ v → (T.sq w).toPath <+: (T.sq v).toPath →
        (T.sq w).toPath <+: (T.sq p).toPath
  /-- Children lists are duplicate-free and match `parent` pointers exactly. -/
  children_nodup : ∀ p : Fin T.numNodes, (T.children p).Nodup
  children_iff : ∀ p c : Fin T.numNodes, c ∈ T.children p ↔ T.parent c = some p
  /-- Every node has at most `4` children (at most one per quadrant `Fin 4`). -/
  children_length_le : ∀ p : Fin T.numNodes, (T.children p).length ≤ 4

private def popNonAncestors {m : ℕ} (sq : Fin m → CanonicalSquare) (cur : Fin m) :
    List (Fin m) → TimeM ℕ (List (Fin m))
  | [] => return []
  | p :: ps => do
    TimeM.tick 1
    if isPrefixBool (sq p) (sq cur) then
      return p :: ps
    else
      popNonAncestors sq cur ps

private lemma popNonAncestors_potential {m : ℕ} (sq : Fin m → CanonicalSquare) (cur : Fin m)
    (stk : List (Fin m)) :
    (popNonAncestors sq cur stk).time + ⟪popNonAncestors sq cur stk⟫.length ≤ stk.length + 1 := by
  induction stk with
  | nil => simp [popNonAncestors]
  | cons p ps ih =>
    simp only [popNonAncestors, time_bind, time_tick, ret_bind, List.length_cons]
    split_ifs
    · simp only [time_pure, ret_pure, List.length_cons]; omega
    · omega

private lemma popNonAncestors_spec {m : ℕ} (sq : Fin m → CanonicalSquare) (cur : Fin m)
    (stk : List (Fin m))
    (hstk_dec : stk.Pairwise (fun a b ↦ b.val < a.val))
    (hstk_chain : stk.Pairwise (fun a b ↦ (sq b).toPath <+: (sq a).toPath)) :
    (∀ x, x ∈ ⟪popNonAncestors sq cur stk⟫ ↔ x ∈ stk ∧ (sq x).toPath <+: (sq cur).toPath) ∧
      ⟪popNonAncestors sq cur stk⟫.Pairwise (fun a b ↦ b.val < a.val) ∧
      ⟪popNonAncestors sq cur stk⟫.Pairwise (fun a b ↦ (sq b).toPath <+: (sq a).toPath) := by
  induction stk with
  | nil => simp [popNonAncestors]
  | cons p ps ih =>
    rw [List.pairwise_cons] at hstk_dec hstk_chain
    simp only [popNonAncestors, ret_bind]
    split_ifs with hp
    · simp only [ret_pure]
      have hppre : (sq p).toPath <+: (sq cur).toPath := (isPrefixBool_eq_true _ _).mp hp
      refine ⟨?_, List.pairwise_cons.mpr hstk_dec, List.pairwise_cons.mpr hstk_chain⟩
      intro x
      simp only [List.mem_cons]
      constructor
      · rintro (rfl | hx)
        · exact ⟨Or.inl rfl, hppre⟩
        · exact ⟨Or.inr hx, (hstk_chain.1 x hx).trans hppre⟩
      · rintro ⟨hmem, _⟩
        exact hmem
    · have hnot : ¬ (sq p).toPath <+: (sq cur).toPath := fun h ↦
        hp ((isPrefixBool_eq_true _ _).mpr h)
      obtain ⟨hmem, hdec, hch⟩ := ih hstk_dec.2 hstk_chain.2
      refine ⟨?_, hdec, hch⟩
      intro x
      rw [hmem]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨hx, hpre⟩; exact ⟨Or.inr hx, hpre⟩
      · rintro ⟨rfl | hx, hpre⟩
        · exact (hnot hpre).elim
        · exact ⟨hx, hpre⟩

private structure StackBuildState (m : ℕ) where
  stk : List (Fin m)
  parent : Fin m → Option (Fin m)
  children : Fin m → List (Fin m)

private def stackBuildStep {m : ℕ} (sq : Fin m → CanonicalSquare) (cur : Fin m)
    (st : StackBuildState m) : TimeM ℕ (StackBuildState m) := do
  let stk' ← popNonAncestors sq cur st.stk
  TimeM.tick 1
  match stk' with
  | p :: ps =>
    return {
      stk := cur :: p :: ps
      parent := Function.update st.parent cur (some p)
      children := Function.update st.children p (cur :: st.children p)
    }
  | [] =>
    return { st with stk := [cur] }

private def stackBuildLoop {m : ℕ} (sq : Fin m → CanonicalSquare) (k : ℕ) (hk : k ≤ m)
    (st : StackBuildState m) : TimeM ℕ (StackBuildState m) :=
  match k with
  | 0 => return st
  | k' + 1 => do
    let st' ← stackBuildLoop sq k' (by omega) st
    if h0 : k' = 0 then
      return st'
    else
      stackBuildStep sq ⟨k', by omega⟩ st'

private lemma stackBuildStep_potential {m : ℕ} (sq : Fin m → CanonicalSquare) (cur : Fin m)
    (st : StackBuildState m) :
    (stackBuildStep sq cur st).time + ⟪stackBuildStep sq cur st⟫.stk.length ≤
      st.stk.length + 3 := by
  have hp := popNonAncestors_potential sq cur st.stk
  simp only [stackBuildStep, time_bind, time_tick, ret_bind]
  cases h : ⟪popNonAncestors sq cur st.stk⟫ with
  | nil =>
    rw [h] at hp
    simp only [List.length_nil, add_zero] at hp
    simp only [time_pure, ret_pure, List.length_singleton]
    omega
  | cons p ps =>
    rw [h] at hp
    simp only [time_pure, ret_pure, List.length_cons] at hp ⊢
    omega

private lemma stackBuildLoop_potential {m : ℕ} (sq : Fin m → CanonicalSquare) (k : ℕ)
    (hk : k ≤ m) (st : StackBuildState m) :
    (stackBuildLoop sq k hk st).time + ⟪stackBuildLoop sq k hk st⟫.stk.length ≤
      st.stk.length + 3 * k := by
  induction k with
  | zero => simp [stackBuildLoop]
  | succ k' ih =>
    simp only [stackBuildLoop, time_bind, ret_bind]
    have hih := ih (by omega)
    split_ifs with h0
    · simp only [time_pure, ret_pure, add_zero]
      omega
    · have hs := stackBuildStep_potential sq ⟨k', by omega⟩ ⟪stackBuildLoop sq k' (by omega) st⟫
      omega

private lemma children_length_le_four_of_lca_closed {m : ℕ} (sq : Fin m → CanonicalSquare)
    (hmono : StrictMono sq)
    (hlca : ∀ u v : Fin m, ∃ w : Fin m, sq w = (sq u).lca (sq v))
    (parent : Fin m → Option (Fin m))
    (hpar : ∀ v : Fin m, ∀ p : Fin m, parent v = some p →
      p.val < v.val ∧ (sq p).toPath <+: (sq v).toPath ∧
      ∀ w : Fin m, w ≠ v → (sq w).toPath <+: (sq v).toPath →
        (sq w).toPath <+: (sq p).toPath)
    {p : Fin m} {cs : List (Fin m)} (hnd : cs.Nodup)
    (hcs : ∀ c ∈ cs, parent c = some p) :
    cs.length ≤ 4 := by
  -- Map each child `c` to its next quadrant `(sq c).toPath[(sq p).level] : Fin 4` injectively.
  have hlt_len : ∀ c ∈ cs, (sq p).level < (sq c).toPath.length := by
    intro c hc
    obtain ⟨hlt, hpre, _⟩ := hpar c p (hcs c hc)
    have hne : sq p ≠ sq c := (hmono (Fin.mk_lt_mk.mpr hlt)).ne
    have hlen_le : (sq p).toPath.length ≤ (sq c).toPath.length := hpre.length_le
    simp only [CanonicalSquare.toPath_length] at hlen_le ⊢
    by_contra hge
    have heq_len : (sq p).toPath.length = (sq c).toPath.length := by
      simp only [CanonicalSquare.toPath_length]; omega
    exact hne (CanonicalSquare.toPath_injective (List.IsPrefix.eq_of_length hpre heq_len))
  let f : {c : Fin m // c ∈ cs} → Fin 4 := fun ⟨c, hc⟩ ↦ (sq c).toPath[(sq p).level]'(hlt_len c hc)
  have hfinj : Function.Injective f := by
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hfeq
    by_contra hne
    have hne' : c₁ ≠ c₂ := fun h ↦ hne (Subtype.ext h)
    obtain ⟨hlt₁, hpre₁, hmax₁⟩ := hpar c₁ p (hcs c₁ hc₁)
    obtain ⟨hlt₂, hpre₂, hmax₂⟩ := hpar c₂ p (hcs c₂ hc₂)
    obtain ⟨w, hw⟩ := hlca c₁ c₂
    have hpre_q : ((sq p).child (f ⟨c₁, hc₁⟩)).toPath <+: (sq c₁).toPath ∧
        ((sq p).child (f ⟨c₁, hc₁⟩)).toPath <+: (sq c₂).toPath := by
      have hmk : ∀ (c : Fin m) (hc : c ∈ cs),
          (sq p).toPath <+: (sq c).toPath →
          (sq p).toPath ++ [(sq c).toPath[(sq p).level]'(hlt_len c hc)] <+: (sq c).toPath := by
        intro c hc hpre
        rcases hpre with ⟨t, ht⟩
        cases t with
        | nil =>
          have := congrArg List.length ht
          rw [List.append_nil, CanonicalSquare.toPath_length] at this
          have := hlt_len c hc
          omega
        | cons q qs =>
          refine ⟨qs, ?_⟩
          have hq : (sq c).toPath[(sq p).level]'(hlt_len c hc) = q := by
            have hplen : (sq p).toPath.length = (sq p).level := CanonicalSquare.toPath_length _
            have h1 : (sq c).toPath[(sq p).level]'(hlt_len c hc) =
                ((sq p).toPath ++ q :: qs)[(sq p).level]'(by rw [ht]; exact hlt_len c hc) := by
              congr 1; exact ht.symm
            rw [h1, List.getElem_append_right (le_of_eq hplen)]
            simp [hplen]
          rw [hq, List.append_assoc, List.singleton_append, ht]
      rw [CanonicalSquare.toPath_child]
      refine ⟨hmk c₁ hc₁ hpre₁, ?_⟩
      rw [hfeq]
      exact hmk c₂ hc₂ hpre₂
    have hpw : ((sq p).child (f ⟨c₁, hc₁⟩)).toPath <+: (sq w).toPath := by
      rw [hw]
      exact CanonicalSquare.isPrefix_lca_iff.mpr hpre_q
    have hwc1 : (sq w).toPath <+: (sq c₁).toPath := by
      rw [hw]; exact CanonicalSquare.lca_isPrefix_left _ _
    have hwc2 : (sq w).toPath <+: (sq c₂).toPath := by
      rw [hw]; exact CanonicalSquare.lca_isPrefix_right _ _
    have hlen_gt : (sq p).toPath.length < (sq w).toPath.length := by
      have := hpw.length_le
      rw [CanonicalSquare.toPath_child] at this
      simp at this
      omega
    by_cases h1 : w = c₁
    · subst h1
      have hlen1 := (hmax₂ w hne' hwc2).length_le
      omega
    · have hlen2 := (hmax₁ w h1 hwc1).length_le
      omega
  have hcard : Fintype.card {c : Fin m // c ∈ cs} ≤ Fintype.card (Fin 4) :=
    Fintype.card_le_of_injective f hfinj
  have hcs_card : Fintype.card {c : Fin m // c ∈ cs} = cs.length := by
    rw [Fintype.card_of_subtype cs.toFinset (fun _ ↦ List.mem_toFinset),
      List.toFinset_card_of_nodup hnd]
  simpa [hcs_card] using hcard

private def buildFromClosure : List CanonicalSquare → TimeM ℕ CompressedQuadtree
  | [] =>
    return {
      numNodes := 1
      sq := fun _ ↦ CanonicalSquare.root
      parent := fun _ ↦ none
      children := fun _ ↦ []
    }
  | v0 :: vs => do
    let m := (v0 :: vs).length
    let sq : Fin m → CanonicalSquare := fun i ↦ (v0 :: vs)[i.val]
    let init : StackBuildState m := {
      stk := [⟨0, Nat.succ_pos _⟩]
      parent := fun _ ↦ none
      children := fun _ ↦ []
    }
    let finalSt ← stackBuildLoop sq m le_rfl init
    return {
      numNodes := m
      sq := sq
      parent := finalSt.parent
      children := finalSt.children
    }

/-- Constructs a minimal compressed quadtree `CompressedQuadtree` from an arbitrary list `C` of
canonical squares in `O(|C| log |C|)` time (`main.tex:463-466`). -/
def buildCompressedQuadtree (C : List CanonicalSquare) : TimeM ℕ CompressedQuadtree := do
  let V ← lcaClosure C
  buildFromClosure V

/-- Lemma `clemma:quadtree_from_squares` (Har-Peled Lemma 2.11, `main.tex:463-466`): given a list
`C` of `m` canonical squares inside `[0, 1)²`, `buildCompressedQuadtree C` constructs a valid
minimal compressed quadtree with at most `2 m + 1` nodes containing every `c ∈ C` in `O(m log m)`
time. -/
theorem clemma_quadtree_from_squares (C : List CanonicalSquare) :
    let T := ⟪buildCompressedQuadtree C⟫
    T.Valid ∧
      T.numNodes ≤ 2 * C.length + 1 ∧
      (∀ c ∈ C, ∃ v : Fin T.numNodes, T.sq v = c) ∧
      (buildCompressedQuadtree C).time ≤
        (2 * C.length + 1) * Nat.clog 2 (2 * C.length + 1) +
        (C.length + 1) * Nat.clog 2 (C.length + 1) + 10 * C.length + 7 := by
  dsimp only
  obtain ⟨hV_strict, hV_len, hV_root, hV_mem, hV_lca, hV_time⟩ := lcaClosure_spec C
  have hV_ne : ⟪lcaClosure C⟫ ≠ [] := List.ne_nil_of_mem hV_root
  cases hV : ⟪lcaClosure C⟫ with
  | nil => exact (hV_ne hV).elim
  | cons v0 vs =>
    rw [hV] at hV_strict hV_len hV_root hV_mem hV_lca
    let m := (v0 :: vs).length
    let sq : Fin m → CanonicalSquare := fun i ↦ (v0 :: vs)[i.val]
    have hmono : StrictMono sq := fun a b hab ↦
      List.pairwise_iff_getElem.mp hV_strict a.val b.val a.isLt b.isLt hab
    have hv0_root : v0 = CanonicalSquare.root := by
      rcases List.mem_cons.mp hV_root with heq | hmem
      · exact heq.symm
      · have hlt := (List.pairwise_cons.mp hV_strict).1 CanonicalSquare.root hmem
        exact (not_lt_of_ge (CanonicalSquare.root_le v0) hlt).elim
    have hsq0 : sq ⟨0, Nat.succ_pos _⟩ = CanonicalSquare.root := hv0_root
    let init : StackBuildState m := {
      stk := [⟨0, Nat.succ_pos _⟩]
      parent := fun _ ↦ none
      children := fun _ ↦ []
    }
    -- Inductively prove the monotone-stack invariant up to prefix length `k` (`1 ≤ k ≤ m`).
    have hloop_inv : ∀ (k : ℕ) (hk : k ≤ m) (hk1 : 1 ≤ k),
        let st := ⟪stackBuildLoop sq k hk init⟫
        st.stk.Pairwise (fun a b ↦ b.val < a.val) ∧
        st.stk.Pairwise (fun a b ↦ (sq b).toPath <+: (sq a).toPath) ∧
        (∀ x : Fin m, x ∈ st.stk ↔
          x.val < k ∧ (sq x).toPath <+: (sq ⟨k - 1, by omega⟩).toPath) ∧
        st.parent ⟨0, Nat.succ_pos _⟩ = none ∧
        (∀ v : Fin m, k ≤ v.val → st.parent v = none) ∧
        (∀ v : Fin m, 0 < v.val → v.val < k →
          ∃ p : Fin m, st.parent v = some p ∧ p.val < v.val ∧
            (sq p).toPath <+: (sq v).toPath ∧
            ∀ w : Fin m, w ≠ v → (sq w).toPath <+: (sq v).toPath →
              (sq w).toPath <+: (sq p).toPath) ∧
        (∀ p : Fin m, (st.children p).Nodup) ∧
        (∀ p c : Fin m, c ∈ st.children p ↔ st.parent c = some p) := by
      intro k hk hk1
      induction k with
      | zero => omega
      | succ k' ih =>
        by_cases hk'0 : k' = 0
        · subst hk'0
          simp only [stackBuildLoop, ret_bind, ↓reduceDIte, ret_pure, init]
          refine ⟨by simp, by simp, ?_, by simp, fun v _ ↦ by simp, fun v h1 h2 ↦ by omega,
            fun _ ↦ by simp, fun p c ↦ by simp⟩
          intro x
          simp only [List.mem_singleton, Nat.sub_self]
          constructor
          · rintro rfl; exact ⟨Nat.zero_lt_one, List.prefix_refl _⟩
          · rintro ⟨hx, _⟩; exact Fin.ext (show x.val = 0 by omega)
        · have hk'1 : 1 ≤ k' := by omega
          obtain ⟨hdec, hch, hmem, hpr0, hge_none, hpar, hch_nd, hch_iff⟩ :=
            ih (by omega) hk'1
          let st' := ⟪stackBuildLoop sq k' (by omega) init⟫
          let cur : Fin m := ⟨k', by omega⟩
          have hpop := popNonAncestors_spec sq cur st'.stk hdec hch
          have h0_mem : (⟨0, Nat.succ_pos _⟩ : Fin m) ∈ ⟪popNonAncestors sq cur st'.stk⟫ := by
            rw [hpop.1]
            refine ⟨(hmem _).mpr ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hk'1,
              by rw [hsq0]; simp⟩, by rw [hsq0]; simp⟩
          cases hstk'_eq : ⟪popNonAncestors sq cur st'.stk⟫ with
          | nil =>
            rw [hstk'_eq] at h0_mem
            cases h0_mem
          | cons p ps =>
            rw [hstk'_eq] at hpop
            have hp_mem := (hpop.1 p).mp List.mem_cons_self
            have hp_lt_cur : p.val < k' := ((hmem p).mp hp_mem.1).1
            have hp_pre_cur : (sq p).toPath <+: (sq cur).toPath := hp_mem.2
            have hall_anc_in_stk' : ∀ w : Fin m, w ≠ cur →
                (sq w).toPath <+: (sq cur).toPath → w ∈ p :: ps := by
              intro w hne hwpre
              have hw_lt_cur : w.val < k' := by
                have hlt : sq w < sq cur := CanonicalSquare.lt_of_strict_prefix hwpre
                  (fun h ↦ hne (hmono.injective h))
                exact hmono.lt_iff_lt.mp hlt
              have hw_le_prev : sq w ≤ sq ⟨k' - 1, by omega⟩ :=
                hmono.monotone (show w.val ≤ k' - 1 by omega)
              have hprev_le_cur : sq ⟨k' - 1, by omega⟩ ≤ sq cur :=
                hmono.monotone (show k' - 1 ≤ k' by omega)
              have hw_pre_prev : (sq w).toPath <+: (sq ⟨k' - 1, by omega⟩).toPath :=
                CanonicalSquare.isPrefix_of_le_of_le hw_le_prev hprev_le_cur
                  (List.prefix_refl _) hwpre
              exact (hpop.1 w).mpr ⟨(hmem w).mpr ⟨hw_lt_cur, hw_pre_prev⟩, hwpre⟩
            have hp_max : ∀ w : Fin m, w ≠ cur → (sq w).toPath <+: (sq cur).toPath →
                (sq w).toPath <+: (sq p).toPath := by
              intro w hne hwpre
              have hw_in : w ∈ p :: ps := hall_anc_in_stk' w hne hwpre
              rcases List.mem_cons.mp hw_in with rfl | hw_ps
              · exact List.prefix_refl _
              · exact (List.pairwise_cons.mp hpop.2.2).1 w hw_ps
            have hcur_not_ch : cur ∉ st'.children p := by
              intro hc
              have := (hch_iff p cur).mp hc
              rw [hge_none cur le_rfl] at this
              cases this
            have hstep_eq : ⟪stackBuildLoop sq (k' + 1) hk init⟫ =
                { stk := cur :: p :: ps
                  parent := Function.update st'.parent cur (some p)
                  children := Function.update st'.children p (cur :: st'.children p) } := by
              simp only [stackBuildLoop, ret_bind, hk'0, ↓reduceDIte, stackBuildStep]
              change ⟪match ⟪popNonAncestors sq cur st'.stk⟫ with
                | p :: ps => return _
                | [] => return _⟫ = _
              rw [hstk'_eq]
              rfl
            rw [hstep_eq]
            dsimp only
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [List.pairwise_cons]
              refine ⟨?_, hpop.2.1⟩
              intro x hx
              have hx' := (hpop.1 x).mp hx
              exact ((hmem x).mp hx'.1).1
            · rw [List.pairwise_cons]
              refine ⟨?_, hpop.2.2⟩
              intro x hx
              exact ((hpop.1 x).mp hx).2
            · intro x
              rw [List.mem_cons]
              simp only [Nat.add_sub_cancel]
              constructor
              · rintro (rfl | hx)
                · exact ⟨Nat.lt_succ_self _, List.prefix_refl _⟩
                · have hx' := (hpop.1 x).mp hx
                  exact ⟨Nat.lt_succ_of_lt ((hmem x).mp hx'.1).1, hx'.2⟩
              · rintro ⟨hxlt, hxpre⟩
                by_cases hxeq : x = cur
                · exact Or.inl hxeq
                · exact Or.inr (hall_anc_in_stk' x hxeq hxpre)
            · rw [Function.update_of_ne
                (by intro h; have := congrArg Fin.val h; simp [cur] at this; omega)]
              exact hpr0
            · intro v hv
              rw [Function.update_of_ne
                (by intro h; have := congrArg Fin.val h; simp [cur] at this; omega)]
              exact hge_none v (by omega)
            · intro v hv0 hvk
              by_cases hveq : v = cur
              · subst hveq
                exact ⟨p, Function.update_self .., hp_lt_cur, hp_pre_cur, hp_max⟩
              · rw [Function.update_of_ne hveq]
                exact hpar v hv0 (by have : v.val ≠ k' := fun h ↦ hveq (Fin.ext h); omega)
            · intro q
              by_cases hqp : q = p
              · subst hqp
                rw [Function.update_self]
                exact List.nodup_cons.mpr ⟨hcur_not_ch, hch_nd q⟩
              · rw [Function.update_of_ne hqp]
                exact hch_nd q
            · intro q c
              by_cases hqp : q = p
              · subst hqp
                rw [Function.update_self, List.mem_cons]
                by_cases hceq : c = cur
                · subst hceq; simp
                · rw [Function.update_of_ne hceq, hch_iff]
                  simp only [hceq, false_or]
                  rfl
              · rw [Function.update_of_ne hqp]
                by_cases hceq : c = cur
                · subst hceq
                  rw [Function.update_self]
                  constructor
                  · intro hc
                    have := (hch_iff q cur).mp hc
                    rw [hge_none cur le_rfl] at this
                    cases this
                  · intro h
                    injection h with heq
                    exact (hqp heq.symm).elim
                · rw [Function.update_of_ne hceq, hch_iff]
    obtain ⟨_, _, _, hpr0, _, hpar, hch_nd, hch_iff⟩ := hloop_inv m le_rfl (Nat.succ_pos _)
    have hret_eq : ⟪buildCompressedQuadtree C⟫ =
        { numNodes := m
          sq := sq
          parent := ⟪stackBuildLoop sq m le_rfl init⟫.parent
          children := ⟪stackBuildLoop sq m le_rfl init⟫.children } := by
      simp [buildCompressedQuadtree, hV, buildFromClosure, m, sq, init]
    have hpar' : ∀ v : Fin m, v.val ≠ 0 →
        ∃ p : Fin m, ⟪stackBuildLoop sq m le_rfl init⟫.parent v = some p ∧ p.val < v.val ∧
          (sq p).toPath <+: (sq v).toPath ∧
          ∀ w : Fin m, w ≠ v → (sq w).toPath <+: (sq v).toPath →
            (sq w).toPath <+: (sq p).toPath :=
      fun v hv ↦ hpar v (Nat.pos_of_ne_zero hv) v.isLt
    have hlca' : ∀ u v : Fin m, ∃ w : Fin m, sq w = (sq u).lca (sq v) := by
      intro u v
      have hmem' := hV_lca (sq u) (List.getElem_mem u.isLt) (sq v) (List.getElem_mem v.isLt)
      rcases List.getElem_of_mem hmem' with ⟨k, hk, heq⟩
      exact ⟨⟨k, hk⟩, heq⟩
    have hch_le : ∀ p : Fin m, (⟪stackBuildLoop sq m le_rfl init⟫.children p).length ≤ 4 := by
      intro p
      refine children_length_le_four_of_lca_closed sq hmono hlca'
        ⟪stackBuildLoop sq m le_rfl init⟫.parent ?_ (hch_nd p) (fun c hc ↦ (hch_iff p c).mp hc)
      intro v q hqv
      have hv0 : v.val ≠ 0 := by
        intro h0
        have hvz : v = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
        rw [hvz, hpr0] at hqv
        cases hqv
      obtain ⟨p', hp', h1, h2, h3⟩ := hpar' v hv0
      rw [hp'] at hqv
      injection hqv with hpq
      subst hpq
      exact ⟨h1, h2, h3⟩
    rw [hret_eq]
    refine ⟨⟨Nat.succ_pos _, hsq0, hmono, hlca', hpr0, hpar', hch_nd, hch_iff, hch_le⟩,
      hV_len, ?_, ?_⟩
    · intro c hc
      rcases List.getElem_of_mem (hV_mem c hc) with ⟨k, hk, heq⟩
      exact ⟨⟨k, hk⟩, heq⟩
    · have hst_pot := stackBuildLoop_potential sq m le_rfl init
      have hbuild_time : (buildCompressedQuadtree C).time =
          (lcaClosure C).time + (stackBuildLoop sq m le_rfl init).time := by
        simp [buildCompressedQuadtree, hV, buildFromClosure, m, sq, init]
      rw [hbuild_time]
      have hm_le : m ≤ 2 * C.length + 1 := hV_len
      have hinit_len : init.stk.length = 1 := rfl
      rw [hinit_len] at hst_pot
      omega

/-! ### Segment-to-Node Pointer Assignment (`O(n log n)` Two-Pointer Merge) -/

/-- Wrapper indexing `PreNode`s so they can be sorted in `Z`-order via `mergeSort`. -/
@[ext]
private structure PreNodeKey {n : ℕ} (nodes : List (PreNode n)) where
  idx : Fin nodes.length

private def preNodeKeyToLex {n : ℕ} {nodes : List (PreNode n)} (k : PreNodeKey nodes) :
    CanonicalSquare ×ₗ ℕ :=
  toLex (nodes[k.idx.val].sq, k.idx.val)

private lemma preNodeKeyToLex_injective {n : ℕ} {nodes : List (PreNode n)} :
    Function.Injective (preNodeKeyToLex (nodes := nodes)) := by
  intro a b h
  have h1 := toLex.injective h
  exact PreNodeKey.ext (Fin.ext (Prod.mk.inj h1).2)

private instance instLinearOrderPreNodeKey {n : ℕ} (nodes : List (PreNode n)) :
    LinearOrder (PreNodeKey nodes) :=
  LinearOrder.lift' (preNodeKeyToLex (nodes := nodes)) preNodeKeyToLex_injective

private def addNodeToSegs {n m : ℕ} (v : Fin m) :
    List (Fin n) → (Fin n → List (Fin m)) → TimeM ℕ (Fin n → List (Fin m))
  | [], acc => return acc
  | i :: is, acc => do
    TimeM.tick 1
    addNodeToSegs v is (Function.update acc i (v :: acc i))

private lemma addNodeToSegs_time {n m : ℕ} (v : Fin m) (segs : List (Fin n))
    (acc : Fin n → List (Fin m)) :
    (addNodeToSegs v segs acc).time = segs.length := by
  induction segs generalizing acc with
  | nil => rfl
  | cons i is ih =>
    simp only [addNodeToSegs, time_bind, time_tick, List.length_cons, ih]
    omega

private lemma addNodeToSegs_ret {n m : ℕ} (v : Fin m) (segs : List (Fin n))
    (acc : Fin n → List (Fin m)) (hnd : segs.Nodup)
    (hfresh : ∀ i ∈ segs, v ∉ acc i) :
    (∀ i, (∀ w, w ∈ ⟪addNodeToSegs v segs acc⟫ i ↔ (w = v ∧ i ∈ segs) ∨ w ∈ acc i)) ∧
      (∀ i, (acc i).Nodup → (⟪addNodeToSegs v segs acc⟫ i).Nodup) := by
  induction segs generalizing acc with
  | nil =>
    refine ⟨fun i w ↦ by simp [addNodeToSegs], fun i h ↦ by simpa [addNodeToSegs] using h⟩
  | cons j js ih =>
    rw [List.nodup_cons] at hnd
    have hfresh' : ∀ i ∈ js, v ∉ Function.update acc j (v :: acc j) i := by
      intro i hi
      rw [Function.update_of_ne (fun (heq : i = j) ↦ hnd.1 (heq ▸ hi))]
      exact hfresh i (List.mem_cons_of_mem _ hi)
    obtain ⟨hmem, hnd'⟩ := ih (Function.update acc j (v :: acc j)) hnd.2 hfresh'
    simp only [addNodeToSegs, ret_bind]
    refine ⟨?_, ?_⟩
    · intro i w
      rw [hmem i w]
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, List.mem_cons]
        tauto
      · rw [Function.update_of_ne hij]
        simp only [List.mem_cons, hij, false_or]
    · intro i hacci
      apply hnd' i
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        exact List.nodup_cons.mpr ⟨hfresh i List.mem_cons_self, hacci⟩
      · rw [Function.update_of_ne hij]
        exact hacci

private def mergeAssocScan {n : ℕ} (nodes : List (PreNode n)) (T : CompressedQuadtree) :
    List (PreNodeKey nodes) → List (Fin T.numNodes) → (Fin n → List (Fin T.numNodes)) →
      TimeM ℕ (Fin n → List (Fin T.numNodes))
  | [], _, acc => return acc
  | _, [], acc => return acc
  | k :: ks, v :: vs, acc => do
    TimeM.tick 1
    if nodes[k.idx.val].sq = T.sq v then
      let acc' ← addNodeToSegs v nodes[k.idx.val].assoc acc
      mergeAssocScan nodes T ks vs acc'
    else
      mergeAssocScan nodes T (k :: ks) vs acc

private lemma mergeAssocScan_time {n : ℕ} (nodes : List (PreNode n)) (T : CompressedQuadtree)
    (ks : List (PreNodeKey nodes)) (vs : List (Fin T.numNodes))
    (acc : Fin n → List (Fin T.numNodes)) :
    (mergeAssocScan nodes T ks vs acc).time ≤
      vs.length + (ks.map fun k ↦ nodes[k.idx.val].assoc.length).sum := by
  induction vs generalizing ks acc with
  | nil => cases ks <;> simp [mergeAssocScan]
  | cons v vs ih =>
    cases ks with
    | nil => simp [mergeAssocScan]
    | cons k ks =>
      simp only [mergeAssocScan, time_bind, time_tick, List.length_cons, List.map_cons,
        List.sum_cons]
      split_ifs
      · simp only [time_bind, addNodeToSegs_time]
        have := ih ks ⟪addNodeToSegs v nodes[k.idx.val].assoc acc⟫
        omega
      · have := ih (k :: ks) acc
        simp only [List.map_cons, List.sum_cons] at this
        omega

private lemma mergeAssocScan_spec {n : ℕ} (nodes : List (PreNode n)) (T : CompressedQuadtree)
    (ks : List (PreNodeKey nodes)) (vs : List (Fin T.numNodes))
    (acc : Fin n → List (Fin T.numNodes))
    (hks_strict : ks.Pairwise (fun a b ↦ nodes[a.idx.val].sq < nodes[b.idx.val].sq))
    (hvs_strict : vs.Pairwise (fun a b ↦ T.sq a < T.sq b))
    (hsub : ∀ k ∈ ks, ∃ v ∈ vs, T.sq v = nodes[k.idx.val].sq)
    (hnd_assoc : ∀ k ∈ ks, nodes[k.idx.val].assoc.Nodup)
    (hfresh : ∀ v ∈ vs, ∀ i, v ∉ acc i)
    (hacc_nd : ∀ i, (acc i).Nodup) :
    (∀ i v, v ∈ ⟪mergeAssocScan nodes T ks vs acc⟫ i ↔
      (∃ k ∈ ks, T.sq v = nodes[k.idx.val].sq ∧ v ∈ vs ∧ i ∈ nodes[k.idx.val].assoc) ∨
        v ∈ acc i) ∧
      (∀ i, (⟪mergeAssocScan nodes T ks vs acc⟫ i).Nodup) := by
  induction vs generalizing ks acc with
  | nil =>
    cases ks with
    | nil =>
      refine ⟨fun i v ↦ by simp [mergeAssocScan], fun i ↦ by simpa [mergeAssocScan] using hacc_nd i⟩
    | cons k ks =>
      rcases hsub k List.mem_cons_self with ⟨v, hv, _⟩
      cases hv
  | cons v vs ih =>
    cases ks with
    | nil =>
      refine ⟨fun i w ↦ by simp [mergeAssocScan], fun i ↦ by simpa [mergeAssocScan] using hacc_nd i⟩
    | cons k ks =>
      rw [List.pairwise_cons] at hks_strict hvs_strict
      simp only [mergeAssocScan, ret_bind]
      split_ifs with heq
      · have hadd := addNodeToSegs_ret v nodes[k.idx.val].assoc acc
          (hnd_assoc k List.mem_cons_self)
          (fun i _ ↦ hfresh v List.mem_cons_self i)
        have hsub' : ∀ k' ∈ ks, ∃ v' ∈ vs, T.sq v' = nodes[k'.idx.val].sq := by
          intro k' hk'
          rcases hsub k' (List.mem_cons_of_mem _ hk') with ⟨v', hv', hv'eq⟩
          rcases List.mem_cons.mp hv' with rfl | hv's
          · have hlt := hks_strict.1 k' hk'
            rw [heq, hv'eq] at hlt
            exact (lt_irrefl _ hlt).elim
          · exact ⟨v', hv's, hv'eq⟩
        have hfresh' : ∀ v' ∈ vs, ∀ i, v' ∉ ⟪addNodeToSegs v nodes[k.idx.val].assoc acc⟫ i := by
          intro v' hv' i hmem
          rcases (hadd.1 i v').mp hmem with ⟨rfl, _⟩ | hacc
          · exact (lt_irrefl _ (hvs_strict.1 v' hv')).elim
          · exact hfresh v' (List.mem_cons_of_mem _ hv') i hacc
        obtain ⟨hrec_mem, hrec_nd⟩ := ih ks _ hks_strict.2 hvs_strict.2 hsub'
          (fun k' hk' ↦ hnd_assoc k' (List.mem_cons_of_mem _ hk')) hfresh'
          (fun i ↦ hadd.2 i (hacc_nd i))
        refine ⟨?_, hrec_nd⟩
        intro i w
        simp only [ret_bind]
        rw [hrec_mem i w, hadd.1 i w]
        constructor
        · rintro (⟨k', hk', hsq', hvs', hi'⟩ | ⟨rfl, hi'⟩ | hacc)
          · exact Or.inl ⟨k', List.mem_cons_of_mem _ hk', hsq', List.mem_cons_of_mem _ hvs', hi'⟩
          · exact Or.inl ⟨k, List.mem_cons_self, heq.symm, List.mem_cons_self, hi'⟩
          · exact Or.inr hacc
        · rintro (⟨k', hk', hsq', hvs', hi'⟩ | hacc)
          · rcases List.mem_cons.mp hk' with rfl | hk's
            · rcases List.mem_cons.mp hvs' with rfl | hvs''
              · exact Or.inr (Or.inl ⟨rfl, hi'⟩)
              · have hlt := hvs_strict.1 w hvs''
                rw [hsq', ← heq] at hlt
                exact (lt_irrefl _ hlt).elim
            · rcases List.mem_cons.mp hvs' with rfl | hvs''
              · have hlt := hks_strict.1 k' hk's
                rw [← hsq', ← heq] at hlt
                exact (lt_irrefl _ hlt).elim
              · exact Or.inl ⟨k', hk's, hsq', hvs'', hi'⟩
          · exact Or.inr (Or.inr hacc)
      · have hsub' : ∀ k' ∈ k :: ks, ∃ v' ∈ vs, T.sq v' = nodes[k'.idx.val].sq := by
          intro k' hk'
          rcases hsub k' hk' with ⟨v', hv', hv'eq⟩
          rcases List.mem_cons.mp hv' with rfl | hv's
          · rcases List.mem_cons.mp hk' with rfl | hk's
            · exact (heq hv'eq.symm).elim
            · rcases hsub k List.mem_cons_self with ⟨vk, hvk, hvkeq⟩
              rcases List.mem_cons.mp hvk with rfl | hvks
              · exact (heq hvkeq.symm).elim
              · have h1 := hvs_strict.1 vk hvks
                have h2 := hks_strict.1 k' hk's
                rw [hvkeq, hv'eq] at h1
                exact (lt_asymm h1 h2).elim
          · exact ⟨v', hv's, hv'eq⟩
        obtain ⟨hrec_mem, hrec_nd⟩ := ih (k :: ks) acc (List.pairwise_cons.mpr hks_strict)
          hvs_strict.2 hsub' hnd_assoc (fun v' hv' ↦ hfresh v' (List.mem_cons_of_mem _ hv')) hacc_nd
        refine ⟨?_, hrec_nd⟩
        intro i w
        rw [hrec_mem i w]
        constructor
        · rintro (⟨k', hk', hsq', hvs', hi'⟩ | hacc)
          · exact Or.inl ⟨k', hk', hsq', List.mem_cons_of_mem _ hvs', hi'⟩
          · exact Or.inr hacc
        · rintro (⟨k', hk', hsq', hvs', hi'⟩ | hacc)
          · rcases List.mem_cons.mp hvs' with rfl | hvs''
            · rcases List.mem_cons.mp hk' with rfl | hk's
              · exact (heq hsq'.symm).elim
              · rcases hsub' k List.mem_cons_self with ⟨vk, hvks, hvkeq⟩
                have h1 := hvs_strict.1 vk hvks
                have h2 := hks_strict.1 k' hk's
                rw [hvkeq, hsq'] at h1
                exact (lt_asymm h1 h2).elim
            · exact Or.inl ⟨k', hk', hsq', hvs'', hi'⟩
          · exact Or.inr hacc

/-- Assigns each segment `i : Fin n` its list of associated node indices in `T` via `Z`-sorting
`nodes` and running a two-pointer scan against `T` (`O(n log n)` time). -/
def buildAssocNodes {n : ℕ} (nodes : List (PreNode n)) (T : CompressedQuadtree) :
    TimeM ℕ (Fin n → List (Fin T.numNodes)) := do
  let keys : List (PreNodeKey nodes) := (List.finRange nodes.length).map PreNodeKey.mk
  let sorted ← mergeSort keys
  mergeAssocScan nodes T sorted (List.finRange T.numNodes) (fun _ ↦ [])

/-- Correctness of `buildAssocNodes`. -/
theorem buildAssocNodes_spec {n : ℕ} {nodes : List (PreNode n)} {T : CompressedQuadtree}
    (hT : T.Valid) (hnd_sq : (nodes.map PreNode.sq).Nodup)
    (hsub : ∀ nd ∈ nodes, ∃ v : Fin T.numNodes, T.sq v = nd.sq)
    (hnd_assoc : ∀ nd ∈ nodes, nd.assoc.Nodup) :
    let assoc := ⟪buildAssocNodes nodes T⟫
    (∀ i, (assoc i).Nodup) ∧
      (∀ i v, v ∈ assoc i ↔ ∃ nd ∈ nodes, nd.sq = T.sq v ∧ i ∈ nd.assoc) := by
  dsimp only
  let keys : List (PreNodeKey nodes) := (List.finRange nodes.length).map PreNodeKey.mk
  let sorted := ⟪mergeSort keys⟫
  have hperm : List.Perm sorted keys := mergeSort_perm keys
  have hsort : sorted.Pairwise (· ≤ ·) := mergeSort_sorted keys
  have hkeys_nd : keys.Nodup := (List.nodup_finRange _).map (fun _ _ h ↦ congrArg PreNodeKey.idx h)
  have hsorted_nd : sorted.Nodup := hperm.nodup_iff.mpr hkeys_nd
  have hks_strict : sorted.Pairwise (fun a b ↦ nodes[a.idx.val].sq < nodes[b.idx.val].sq) := by
    have hpair := List.Pairwise.and hsort hsorted_nd
    refine hpair.imp fun {a b} ⟨hle, hne⟩ ↦ ?_
    have hle_lex : preNodeKeyToLex a ≤ preNodeKeyToLex b := hle
    simp only [preNodeKeyToLex, Prod.Lex.toLex_le_toLex'] at hle_lex
    have hsq_ne : nodes[a.idx.val].sq ≠ nodes[b.idx.val].sq := by
      intro heq
      have hind := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd_sq)
        (a₁ := ⟨a.idx.val, by simp⟩) (a₂ := ⟨b.idx.val, by simp⟩) (by simpa using heq))
      exact hne (PreNodeKey.ext (Fin.ext hind))
    exact lt_of_le_of_ne hle_lex.1 hsq_ne
  have hvs_strict : (List.finRange T.numNodes).Pairwise (fun a b ↦ T.sq a < T.sq b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact hT.strictMono (Fin.mk_lt_mk.mpr hij)
  have hsub' : ∀ k ∈ sorted, ∃ v ∈ List.finRange T.numNodes, T.sq v = nodes[k.idx.val].sq := by
    intro k _
    rcases hsub nodes[k.idx.val] (List.getElem_mem k.idx.isLt) with ⟨v, hv⟩
    exact ⟨v, List.mem_finRange v, hv⟩
  obtain ⟨hmem, hnd⟩ := mergeAssocScan_spec nodes T sorted (List.finRange T.numNodes) (fun _ ↦ [])
    hks_strict hvs_strict hsub'
    (fun k _ ↦ hnd_assoc nodes[k.idx.val] (List.getElem_mem k.idx.isLt))
    (fun _ _ _ ↦ List.not_mem_nil) (fun _ ↦ List.nodup_nil)
  have hret_eq : ⟪buildAssocNodes nodes T⟫ =
      ⟪mergeAssocScan nodes T sorted (List.finRange T.numNodes) (fun _ ↦ [])⟫ := by
    simp [buildAssocNodes, sorted, keys]
  rw [hret_eq]
  refine ⟨hnd, ?_⟩
  intro i v
  rw [hmem i v]
  simp only [List.not_mem_nil, or_false, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, _, hsq, hi⟩
    exact ⟨nodes[k.idx.val], List.getElem_mem k.idx.isLt, hsq.symm, hi⟩
  · rintro ⟨nd, hnd_mem, hsq, hi⟩
    rcases List.getElem_of_mem hnd_mem with ⟨idx, hidx, rfl⟩
    have hk_in : (⟨⟨idx, hidx⟩⟩ : PreNodeKey nodes) ∈ sorted :=
      hperm.mem_iff.mpr (List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩)
    exact ⟨⟨⟨idx, hidx⟩⟩, hk_in, hsq.symm, hi⟩

/-- Time complexity of `buildAssocNodes` (`O(m log m + |T| + ∑ |assoc|)`). -/
theorem buildAssocNodes_time {n : ℕ} (nodes : List (PreNode n)) (T : CompressedQuadtree) :
    (buildAssocNodes nodes T).time ≤
      nodes.length * Nat.clog 2 nodes.length + T.numNodes +
        (nodes.map fun nd ↦ nd.assoc.length).sum := by
  let keys : List (PreNodeKey nodes) := (List.finRange nodes.length).map PreNodeKey.mk
  let sorted := ⟪mergeSort keys⟫
  have hperm : List.Perm sorted keys := mergeSort_perm keys
  have hkeys_len : keys.length = nodes.length := by simp [keys]
  have ht1 : (mergeSort keys).time ≤ nodes.length * Nat.clog 2 nodes.length := by
    have := mergeSort_time keys
    rwa [hkeys_len] at this
  have ht2 := mergeAssocScan_time nodes T sorted (List.finRange T.numNodes) (fun _ ↦ [])
  have hsum_eq : (sorted.map fun k ↦ nodes[k.idx.val].assoc.length).sum =
      (nodes.map fun nd ↦ nd.assoc.length).sum := by
    have h1 : (sorted.map fun k ↦ nodes[k.idx.val].assoc.length).sum =
        (keys.map fun k ↦ nodes[k.idx.val].assoc.length).sum := (hperm.map _).sum_eq
    rw [h1]
    simp only [keys, List.map_map, Function.comp_def]
    have h2 : (List.finRange nodes.length).map (fun i ↦ nodes[i.val]) = nodes :=
      List.ext_getElem (by simp) (fun i h1 h2 ↦ by simp)
    conv_rhs => rw [← h2]
    rw [List.map_map]
    rfl
  simp only [buildAssocNodes, time_bind, List.length_finRange] at ht2 ⊢
  change (mergeSort keys).time +
    (mergeAssocScan nodes T sorted (List.finRange T.numNodes) (fun _ ↦ [])).time ≤ _
  omega

end Papers.arxiv_2211_07039
