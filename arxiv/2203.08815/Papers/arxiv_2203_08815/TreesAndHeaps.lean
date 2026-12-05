module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bauckhage, Thore Gerlach, Nico
   Piatkowski, "QUBOs for Sorting Lists and Building Trees", arXiv:2203.08815,
   https://arxiv.org/abs/2203.08815. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.SearchTree.Basic
public import Papers.arxiv_2203_08815.Defs
public import Papers.arxiv_2203_08815.SortingQubo

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# QUBOs for Building Binary Search Trees and `b`-ary Maximum Heaps

Formalizes Section 3 (`main.tex:248–295`):

* **Structure-preserving BFS serialization (`main.tex:265`)**: `bfsPath`, `subtreeAt`, and
  `subtreeAt_bfsToTree` prove that the 0-indexed array `v_0, v_1, …` recovers the binary tree
  with left/right children at `2 i + 1` and `2 i + 2`, preserving all stored elements
  (`elements_bfsToTree`).
* **Binary search tree QUBOs (`main.tex:261–273`, Eq. 20)**: General `n`-element inorder-rank
  BST program `bstProgram n` satisfies `Cslib.DataStructure.SearchTree.Ordered` and matches
  `treeProgram7 = [4, 2, 6, 1, 3, 5, 7]ᵀ` for `n = 7`. Every QUBO minimizer yields a valid BST
  (`Cslib.DataStructure.SearchTree.Ordered` for distinct inputs, `IsWeakBST` for general inputs)
  with exact membership queries via `Cslib.DataStructure.SearchTree.contains_eq_true`.
* **Maximum heap QUBOs (`main.tex:273–291`, Eq. 21)**: General `b`-ary maximum heap QUBO
  correctness for every strict `b`-ary max-heap program (including `reverseWeights n` for all
  `b ≥ 1`, and the paper's `n = 7` program `heapProgram7 = [7, 3, 6, 1, 2, 4, 5]ᵀ`).
-/

public section

namespace Papers.arxiv_2203_08815

open Matrix
open Cslib.DataStructure.SearchTree

/-! ### Breadth-First Descendants and Structure-Preserving Tree Reconstruction -/

/-- Every BFS descendant index is at least its ancestor index. -/
theorem isBfsDescendant_le {r i : ℕ} (h : IsBfsDescendant r i) : r ≤ i := by
  induction h with
  | refl => exact le_rfl
  | left _ ih => omega
  | right _ ih => omega

/-- Transitivity of `IsBfsDescendant`. -/
theorem isBfsDescendant_trans {a b c : ℕ} (hab : IsBfsDescendant a b)
    (hbc : IsBfsDescendant b c) : IsBfsDescendant a c := by
  induction hab with
  | refl => exact hbc
  | left _ ih => exact .left (ih hbc)
  | right _ ih => exact .right (ih hbc)

/-- Every natural number is a descendant of the root `0` in the 0-indexed binary tree. -/
theorem isBfsDescendant_zero (i : ℕ) : IsBfsDescendant 0 i := by
  induction i using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact .refl 0
    | succ m =>
      have hp : m / 2 < m + 1 := by omega
      have hroot : IsBfsDescendant 0 (m / 2) := ih (m / 2) hp
      by_cases hpar : m % 2 = 0
      · have heq : 2 * (m / 2) + 1 = m + 1 := by omega
        exact isBfsDescendant_trans hroot (.left (heq ▸ .refl (m + 1)))
      · have heq : 2 * (m / 2) + 2 = m + 1 := by omega
        exact isBfsDescendant_trans hroot (.right (heq ▸ .refl (m + 1)))

private theorem subtreeAt_append {α : Type*} (t : BinaryTree α) (p q : List Bool) :
    subtreeAt t (p ++ q) = subtreeAt (subtreeAt t p) q := by
  induction p generalizing t with
  | nil => simp
  | cons b ps ih =>
    cases t with
    | nil =>
      cases b <;> simp
    | node a l r =>
      cases b <;> simp [ih]

/-- **Structure-preserving BFS serialization (`main.tex:265`)**:
Navigating `bfsToTree y` along the binary address `bfsPath idx` lands on `bfsSubtree y idx`,
so vertex `idx` stores `y idx` with left child `2 * idx + 1` and right child `2 * idx + 2`. -/
theorem subtreeAt_bfsToTree {α : Type*} {n : ℕ} (y : Fin n → α) (idx : ℕ) :
    subtreeAt (bfsToTree y) (bfsPath idx) = bfsSubtree y idx := by
  induction idx using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [bfsPath_zero, bfsToTree_eq, subtreeAt_empty]
    | succ m =>
      rw [bfsPath_succ, subtreeAt_append, ih (m / 2) (by omega)]
      by_cases hp : m / 2 < n
      · rw [bfsSubtree_of_lt y hp]
        by_cases hpar : m % 2 = 1
        · have heq : 2 * (m / 2) + 2 = m + 1 := by omega
          simp [hpar, heq]
        · have heq : 2 * (m / 2) + 1 = m + 1 := by omega
          simp [hpar, heq]
      · have hge : n ≤ m / 2 := Nat.not_lt.mp hp
        have hge' : n ≤ m + 1 := by omega
        rw [bfsSubtree_of_ge y hge, bfsSubtree_of_ge y hge', subtreeAt_nil]

/-- Membership in `elements (bfsSubtree y root)` characterizes exactly the descendant values. -/
theorem mem_elements_bfsSubtree_iff {α : Type*} [LinearOrder α] {n : ℕ}
    (y : Fin n → α) (root : ℕ) (a : α) :
    a ∈ elements (bfsSubtree y root) ↔ ∃ i : Fin n, IsBfsDescendant root i.val ∧ y i = a := by
  induction hfuel : n - root using Nat.strong_induction_on generalizing root with
  | ind k ih =>
    by_cases hr : root < n
    · rw [bfsSubtree_of_lt y hr, mem_elements_node]
      have ihL := ih (n - (2 * root + 1)) (by omega) (2 * root + 1) rfl
      have ihR := ih (n - (2 * root + 2)) (by omega) (2 * root + 2) rfl
      rw [ihL, ihR]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact ⟨⟨root, hr⟩, .refl root, rfl⟩
        · exact ⟨i, .left hi, rfl⟩
        · exact ⟨i, .right hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases hi with
        | refl =>
          left
          congr 1
        | left hL => exact Or.inr (Or.inl ⟨i, hL, rfl⟩)
        | right hR => exact Or.inr (Or.inr ⟨i, hR, rfl⟩)
    · have hge : n ≤ root := Nat.not_lt.mp hr
      rw [bfsSubtree_of_ge y hge]
      simp only [elements, Finset.notMem_empty, false_iff]
      rintro ⟨i, hi, _⟩
      have := isBfsDescendant_le hi
      omega

/-- The elements stored in `bfsToTree y` are precisely the entries of `y`. -/
theorem elements_bfsToTree {α : Type*} [LinearOrder α] {n : ℕ} (y : Fin n → α) :
    elements (bfsToTree y) = Finset.univ.image y := by
  ext a
  rw [bfsToTree_eq, mem_elements_bfsSubtree_iff, Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, isBfsDescendant_zero i.val, rfl⟩

/-! ### Order-Preserving Transfer to Strict and Weak Binary Search Trees -/

private theorem ordered_bfsSubtree_of_strict {n : ℕ} {nvec y : Fin n → ℝ}
    (hstrict : ∀ i j : Fin n, nvec i < nvec j → y i < y j) (root : ℕ)
    (hord : Ordered (bfsSubtree nvec root)) :
    Ordered (bfsSubtree y root) := by
  induction hfuel : n - root using Nat.strong_induction_on generalizing root with
  | ind k ih =>
    by_cases hr : root < n
    · rw [bfsSubtree_of_lt nvec hr] at hord
      rw [bfsSubtree_of_lt y hr]
      obtain ⟨hL, hR, hltL, hgtR⟩ := hord
      refine ⟨ih (n - (2 * root + 1)) (by omega) (2 * root + 1) hL rfl,
        ih (n - (2 * root + 2)) (by omega) (2 * root + 2) hR rfl, ?_, ?_⟩
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := (mem_elements_bfsSubtree_iff y (2 * root + 1) a).mp ha
        have hmem : nvec i ∈ elements (bfsSubtree nvec (2 * root + 1)) :=
          (mem_elements_bfsSubtree_iff nvec (2 * root + 1) (nvec i)).mpr ⟨i, hi, rfl⟩
        exact hstrict i ⟨root, hr⟩ (hltL (nvec i) hmem)
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := (mem_elements_bfsSubtree_iff y (2 * root + 2) a).mp ha
        have hmem : nvec i ∈ elements (bfsSubtree nvec (2 * root + 2)) :=
          (mem_elements_bfsSubtree_iff nvec (2 * root + 2) (nvec i)).mpr ⟨i, hi, rfl⟩
        exact hstrict ⟨root, hr⟩ i (hgtR (nvec i) hmem)
    · rw [bfsSubtree_of_ge y (Nat.not_lt.mp hr)]
      trivial

private theorem weakBST_bfsSubtree_of_monovary {n : ℕ} {nvec y : Fin n → ℝ}
    (hmono : Monovary y nvec) (root : ℕ)
    (hord : Ordered (bfsSubtree nvec root)) :
    IsWeakBST (bfsSubtree y root) := by
  induction hfuel : n - root using Nat.strong_induction_on generalizing root with
  | ind k ih =>
    by_cases hr : root < n
    · rw [bfsSubtree_of_lt nvec hr] at hord
      rw [bfsSubtree_of_lt y hr, isWeakBST_node_iff]
      obtain ⟨hL, hR, hltL, hgtR⟩ := hord
      refine ⟨ih (n - (2 * root + 1)) (by omega) (2 * root + 1) hL rfl,
        ih (n - (2 * root + 2)) (by omega) (2 * root + 2) hR rfl, ?_, ?_⟩
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := (mem_elements_bfsSubtree_iff y (2 * root + 1) a).mp ha
        have hmem : nvec i ∈ elements (bfsSubtree nvec (2 * root + 1)) :=
          (mem_elements_bfsSubtree_iff nvec (2 * root + 1) (nvec i)).mpr ⟨i, hi, rfl⟩
        exact hmono (hltL (nvec i) hmem)
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := (mem_elements_bfsSubtree_iff y (2 * root + 2) a).mp ha
        have hmem : nvec i ∈ elements (bfsSubtree nvec (2 * root + 2)) :=
          (mem_elements_bfsSubtree_iff nvec (2 * root + 2) (nvec i)).mpr ⟨i, hi, rfl⟩
        exact hmono (hgtR (nvec i) hmem)
    · rw [bfsSubtree_of_ge y (Nat.not_lt.mp hr)]
      exact isWeakBST_nil

/-- If `nvec` encodes an ordered BST and `P` is a permutation matrix making `P x` monovary with
`nvec` on an injective input `x`, then `bfsToTree (P *ᵥ x)` is a valid strict BST
(`Cslib.DataStructure.SearchTree.Ordered`) containing the exact elements of `x`. -/
theorem ordered_bfsToTree_of_monovary {n : ℕ} {x nvec : Fin n → ℝ}
    (hx_inj : Function.Injective x) (hn_ord : Ordered (bfsToTree nvec))
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : Matrix.IsPermutationMatrix P)
    (hmono : Monovary (P *ᵥ x) nvec) :
    Ordered (bfsToTree (P *ᵥ x)) ∧
      elements (bfsToTree (P *ᵥ x)) = Finset.univ.image x := by
  obtain ⟨σ, rfl⟩ := hP
  rw [permMatrix_mulVec] at hmono ⊢
  rw [bfsToTree_eq] at hn_ord
  have hinj : Function.Injective (x ∘ σ) := hx_inj.comp σ.injective
  have hstrict : ∀ i j : Fin n, nvec i < nvec j → (x ∘ σ) i < (x ∘ σ) j := by
    intro i j hij
    have hle : (x ∘ σ) i ≤ (x ∘ σ) j := hmono hij
    have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
    exact lt_of_le_of_ne hle fun heq ↦ hne (hinj heq)
  refine ⟨by rw [bfsToTree_eq]; exact ordered_bfsSubtree_of_strict hstrict 0 hn_ord, ?_⟩
  rw [elements_bfsToTree]
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨σ.symm j, by simp⟩

/-- Weak BST transfer for arbitrary (possibly non-distinct) real inputs `x`. -/
theorem weakBST_bfsToTree_of_monovary {n : ℕ} {x nvec : Fin n → ℝ}
    (hn_ord : Ordered (bfsToTree nvec))
    {P : Matrix (Fin n) (Fin n) ℝ} (hmono : Monovary (P *ᵥ x) nvec) :
    IsWeakBST (bfsToTree (P *ᵥ x)) := by
  rw [bfsToTree_eq] at hn_ord ⊢
  exact weakBST_bfsSubtree_of_monovary hmono 0 hn_ord

/-! ### General `n`-Element BST Program `bstProgram n` and `treeProgram7` (Eq. 20) -/

private theorem bstInorderRank_range (n root : ℕ) :
    ∀ i : Fin n, IsBfsDescendant root i.val →
      bstSubtreeLo n root ≤ bstInorderRank n i.val ∧
        bstInorderRank n i.val < bstSubtreeLo n root + bfsSubtreeSize n root := by
  induction hfuel : n - root using Nat.strong_induction_on generalizing root with
  | ind k ih =>
    intro i hi
    have hri := isBfsDescendant_le hi
    have hr : root < n := lt_of_le_of_lt hri i.isLt
    have hsize := bfsSubtreeSize_of_lt hr
    cases hi with
    | refl =>
      rw [bstInorderRank_eq]
      omega
    | left hL =>
      have hsub := ih (n - (2 * root + 1)) (by omega) (2 * root + 1) rfl i hL
      rw [bstSubtreeLo_left] at hsub
      omega
    | right hR =>
      have hsub := ih (n - (2 * root + 2)) (by omega) (2 * root + 2) rfl i hR
      rw [bstSubtreeLo_right] at hsub
      omega

private theorem ordered_bfsSubtree_bstProgram (n root : ℕ) :
    Ordered (bfsSubtree (bstProgram n) root) := by
  induction hfuel : n - root using Nat.strong_induction_on generalizing root with
  | ind k ih =>
    by_cases hr : root < n
    · rw [bfsSubtree_of_lt (bstProgram n) hr]
      refine ⟨ih (n - (2 * root + 1)) (by omega) (2 * root + 1) rfl,
        ih (n - (2 * root + 2)) (by omega) (2 * root + 2) rfl, ?_, ?_⟩
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := (mem_elements_bfsSubtree_iff (bstProgram n) (2 * root + 1) a).mp ha
        have hrange := bstInorderRank_range n (2 * root + 1) i hi
        rw [bstSubtreeLo_left] at hrange
        rw [bstProgram_apply, bstProgram_apply, show (⟨root, hr⟩ : Fin n).val = root from rfl,
          bstInorderRank_eq n root]
        have hlt : bstInorderRank n i.val < bstSubtreeLo n root + bfsSubtreeSize n (2 * root + 1) :=
          hrange.2
        have hcast : (bstInorderRank n i.val : ℝ) <
            ((bstSubtreeLo n root + bfsSubtreeSize n (2 * root + 1) : ℕ) : ℝ) :=
          Nat.cast_lt.mpr hlt
        linarith
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := (mem_elements_bfsSubtree_iff (bstProgram n) (2 * root + 2) a).mp ha
        have hrange := bstInorderRank_range n (2 * root + 2) i hi
        rw [bstSubtreeLo_right] at hrange
        rw [bstProgram_apply, bstProgram_apply, show (⟨root, hr⟩ : Fin n).val = root from rfl,
          bstInorderRank_eq n root]
        have hlt : bstSubtreeLo n root + bfsSubtreeSize n (2 * root + 1) < bstInorderRank n i.val :=
          by omega
        have hcast : ((bstSubtreeLo n root + bfsSubtreeSize n (2 * root + 1) : ℕ) : ℝ) <
            (bstInorderRank n i.val : ℝ) :=
          Nat.cast_lt.mpr hlt
        linarith
    · rw [bfsSubtree_of_ge (bstProgram n) (Nat.not_lt.mp hr)]
      trivial

/-- The general `n`-element BST program `bstProgram n` always produces a strictly ordered
binary search tree (`Cslib.DataStructure.SearchTree.Ordered`) (`main.tex:273`). -/
theorem ordered_bfsToTree_bstProgram (n : ℕ) : Ordered (bfsToTree (bstProgram n)) := by
  rw [bfsToTree_eq]
  exact ordered_bfsSubtree_bstProgram n 0

private theorem numNodes_bfsSubtree {α : Type*} {n : ℕ} (y : Fin n → α) (root : ℕ) :
    (bfsSubtree y root).numNodes = bfsSubtreeSize n root := by
  induction hfuel : n - root using Nat.strong_induction_on generalizing root with
  | ind k ih =>
    by_cases hr : root < n
    · rw [bfsSubtree_of_lt y hr, bfsSubtreeSize_of_lt hr, BinaryTree.numNodes]
      rw [ih (n - (2 * root + 1)) (by omega) (2 * root + 1) rfl,
        ih (n - (2 * root + 2)) (by omega) (2 * root + 2) rfl]
      omega
    · have hge := Nat.not_lt.mp hr
      rw [bfsSubtree_of_ge y hge, bfsSubtreeSize_of_ge hge, BinaryTree.numNodes]

/-- Every entry of `bstProgram n` lies in `[0, n]` (in fact `[1, n]`), so `λ_r = λ_c = n` is
exact for every `n ≥ 1`. -/
theorem bstProgram_bounds (n : ℕ) (i : Fin n) :
    0 ≤ bstProgram n i ∧ bstProgram n i ≤ (n : ℝ) := by
  have hord := ordered_bfsToTree_bstProgram n
  have hcard : bfsSubtreeSize n 0 ≤ n := by
    calc
      bfsSubtreeSize n 0 = (bfsSubtree (bstProgram n) 0).numNodes :=
        (numNodes_bfsSubtree (bstProgram n) 0).symm
      _ = (bfsToTree (bstProgram n)).numNodes := by rw [bfsToTree_eq]
      _ = (elements (bfsToTree (bstProgram n))).card := (card_elements hord).symm
      _ = (Finset.univ.image (bstProgram n)).card := by rw [elements_bfsToTree]
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Fintype.card_fin n
  have hrange := bstInorderRank_range n 0 i (isBfsDescendant_zero i.val)
  rw [bstSubtreeLo_zero, zero_add] at hrange
  rw [bstProgram_apply]
  constructor
  · positivity
  · have hle : bstInorderRank n i.val + 1 ≤ n := by omega
    exact_mod_cast hle

/-- For `n = 7`, the general inorder-rank BST program `bstProgram 7` evaluates identically to
the paper's `treeProgram7 = [4, 2, 6, 1, 3, 5, 7]ᵀ` (`main.tex:269`, Eq. 20). -/
theorem bstProgram_seven_eq_treeProgram7 : bstProgram 7 = treeProgram7 := by
  have hs3 : bfsSubtreeSize 7 3 = 1 := by
    rw [bfsSubtreeSize_of_lt (by omega), bfsSubtreeSize_of_ge (by omega),
      bfsSubtreeSize_of_ge (by omega)]
  have hs4 : bfsSubtreeSize 7 4 = 1 := by
    rw [bfsSubtreeSize_of_lt (by omega), bfsSubtreeSize_of_ge (by omega),
      bfsSubtreeSize_of_ge (by omega)]
  have hs5 : bfsSubtreeSize 7 5 = 1 := by
    rw [bfsSubtreeSize_of_lt (by omega), bfsSubtreeSize_of_ge (by omega),
      bfsSubtreeSize_of_ge (by omega)]
  have hs6 : bfsSubtreeSize 7 6 = 1 := by
    rw [bfsSubtreeSize_of_lt (by omega), bfsSubtreeSize_of_ge (by omega),
      bfsSubtreeSize_of_ge (by omega)]
  have hs1 : bfsSubtreeSize 7 1 = 3 := by
    rw [bfsSubtreeSize_of_lt (by omega), hs3, hs4]
  have hs2 : bfsSubtreeSize 7 2 = 3 := by
    rw [bfsSubtreeSize_of_lt (by omega), hs5, hs6]
  have hlo1 : bstSubtreeLo 7 1 = 0 := by
    simpa [bstSubtreeLo_zero] using bstSubtreeLo_left 7 0
  have hlo2 : bstSubtreeLo 7 2 = 4 := by
    have h := bstSubtreeLo_right 7 0
    rw [bstSubtreeLo_zero, zero_add, show 2 * 0 + 1 = 1 from rfl, hs1] at h
    exact h
  have hlo3 : bstSubtreeLo 7 3 = 0 := by
    have h := bstSubtreeLo_left 7 1
    rw [show 2 * 1 + 1 = 3 from rfl, hlo1] at h
    exact h
  have hlo4 : bstSubtreeLo 7 4 = 2 := by
    have h := bstSubtreeLo_right 7 1
    rw [show 2 * 1 + 2 = 4 from rfl, show 2 * 1 + 1 = 3 from rfl, hlo1, hs3] at h
    exact h
  have hlo5 : bstSubtreeLo 7 5 = 4 := by
    have h := bstSubtreeLo_left 7 2
    rw [show 2 * 2 + 1 = 5 from rfl, hlo2] at h
    exact h
  have hlo6 : bstSubtreeLo 7 6 = 6 := by
    have h := bstSubtreeLo_right 7 2
    rw [show 2 * 2 + 2 = 6 from rfl, show 2 * 2 + 1 = 5 from rfl, hlo2, hs5] at h
    exact h
  have hr0 : bstInorderRank 7 0 = 3 := by
    rw [bstInorderRank_eq, bstSubtreeLo_zero, zero_add, show 2 * 0 + 1 = 1 from rfl, hs1]
  have hr1 : bstInorderRank 7 1 = 1 := by
    rw [bstInorderRank_eq, hlo1, zero_add, show 2 * 1 + 1 = 3 from rfl, hs3]
  have hr2 : bstInorderRank 7 2 = 5 := by
    rw [bstInorderRank_eq, hlo2, show 2 * 2 + 1 = 5 from rfl, hs5]
  have hr3 : bstInorderRank 7 3 = 0 := by
    rw [bstInorderRank_eq, hlo3, bfsSubtreeSize_of_ge (by omega)]
  have hr4 : bstInorderRank 7 4 = 2 := by
    rw [bstInorderRank_eq, hlo4, bfsSubtreeSize_of_ge (by omega)]
  have hr5 : bstInorderRank 7 5 = 4 := by
    rw [bstInorderRank_eq, hlo5, bfsSubtreeSize_of_ge (by omega)]
  have hr6 : bstInorderRank 7 6 = 6 := by
    rw [bstInorderRank_eq, hlo6, bfsSubtreeSize_of_ge (by omega)]
  ext i
  rw [bstProgram_apply, treeProgram7_eq]
  fin_cases i
  · simp [hr0]; norm_num
  · simp [hr1]; norm_num
  · simp [hr2]; norm_num
  · simp [hr3]
  · simp [hr4]; norm_num
  · simp [hr5]; norm_num
  · simp [hr6]; norm_num

/-- The paper's 7-element BST program `treeProgram7 = [4, 2, 6, 1, 3, 5, 7]ᵀ` forms an ordered
binary search tree (`main.tex:251–271`, Fig. 1). -/
theorem ordered_bfsToTree_treeProgram7 : Ordered (bfsToTree treeProgram7) := by
  rw [← bstProgram_seven_eq_treeProgram7]
  exact ordered_bfsToTree_bstProgram 7

/-- **General BST QUBO Theorem (`main.tex:267–273`)**:
For any `n ≥ 1` and any nonzero injective input `x ∈ ℝ^n`, every global minimizer `z` of the
normalized QUBO with program `bstProgram n` and `λ_r = λ_c = n` encodes a permutation matrix
`P = mat(z)` such that `bfsToTree (P *ᵥ x)` is a valid strict binary search tree
(`Cslib.DataStructure.SearchTree.Ordered`) supporting exact search via
`Cslib.DataStructure.SearchTree.contains`. -/
theorem bst_qubo_minimizer_ordered {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ≠ 0) (hx_inj : Function.Injective x) {z : Fin (n * n) → ℝ}
    (hz : IsQuboMinimizer (quboMatR n n n) (quboVecR (l1Normalize x) (bstProgram n) n n) z) :
    Matrix.IsPermutationMatrix (matVec z) ∧
      Ordered (bfsToTree (matVec z *ᵥ x)) ∧
      (∀ a : ℝ, contains a (bfsToTree (matVec z *ᵥ x)) = true ↔ ∃ i : Fin n, x i = a) := by
  obtain ⟨hP, hmono⟩ :=
    (normalized_qubo_exact hn hx (bstProgram n) (bstProgram_bounds n) z).mp hz
  obtain ⟨hord, helts⟩ :=
    ordered_bfsToTree_of_monovary hx_inj (ordered_bfsToTree_bstProgram n) hP hmono
  refine ⟨hP, hord, fun a ↦ ?_⟩
  rw [contains_eq_true hord a, helts, Finset.mem_image]
  simp

/-- **General BST QUBO Theorem (weak BST, arbitrary non-distinct `x`)**:
For any `n ≥ 1` and any nonzero `x ∈ ℝ^n`, every minimizer of the normalized BST QUBO yields
a weak binary search tree (`IsWeakBST`). -/
theorem bst_qubo_minimizer_weakBST {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ≠ 0) {z : Fin (n * n) → ℝ}
    (hz : IsQuboMinimizer (quboMatR n n n) (quboVecR (l1Normalize x) (bstProgram n) n n) z) :
    Matrix.IsPermutationMatrix (matVec z) ∧ IsWeakBST (bfsToTree (matVec z *ᵥ x)) := by
  obtain ⟨hP, hmono⟩ :=
    (normalized_qubo_exact hn hx (bstProgram n) (bstProgram_bounds n) z).mp hz
  exact ⟨hP, weakBST_bfsToTree_of_monovary (ordered_bfsToTree_bstProgram n) hmono⟩

/-- **Paper `n = 7` BST QUBO Theorem (`main.tex:267–271`, Eq. 20)**:
For any nonzero injective `x ∈ ℝ^7`, every global minimizer `z` of the normalized QUBO with
`n_T = [4, 2, 6, 1, 3, 5, 7]ᵀ` and `λ_r = λ_c = 7` arranges `x` into a strictly ordered binary
search tree via `P = mat(z)`. -/
theorem bst_qubo_seven_ordered {x : Fin 7 → ℝ}
    (hx : x ≠ 0) (hx_inj : Function.Injective x) {z : Fin (7 * 7) → ℝ}
    (hz : IsQuboMinimizer (quboMatR 7 7 7) (quboVecR (l1Normalize x) treeProgram7 7 7) z) :
    Matrix.IsPermutationMatrix (matVec z) ∧
      Ordered (bfsToTree (matVec z *ᵥ x)) ∧
      (∀ a : ℝ, contains a (bfsToTree (matVec z *ᵥ x)) = true ↔ ∃ i : Fin 7, x i = a) := by
  rw [← bstProgram_seven_eq_treeProgram7] at hz
  have hz' : IsQuboMinimizer (quboMatR 7 (7 : ℕ) (7 : ℕ))
      (quboVecR (l1Normalize x) (bstProgram 7) (7 : ℕ) (7 : ℕ)) z := by
    simpa using hz
  exact bst_qubo_minimizer_ordered (by omega : 0 < 7) hx hx_inj hz'

/-! ### `b`-ary Maximum Heap QUBOs (`main.tex:273–291`, Eq. 21) -/

/-- Any vector `y` that is similarly ordered (`Monovary`) with a strict `b`-ary max-heap
program `nvec` is a valid `b`-ary max-heap (for arbitrary, possibly non-distinct inputs). -/
theorem isMaxHeap_of_monovary {n b : ℕ} {y nvec : Fin n → ℝ}
    (hn : IsStrictMaxHeap b nvec) (hmono : Monovary y nvec) :
    IsMaxHeap b y := by
  rw [isMaxHeap_iff]
  intro i c hc1 hcb hlt
  exact hmono ((isStrictMaxHeap_iff b nvec).mp hn i c hc1 hcb hlt)

/-- For every branching factor `b ≥ 1`, the descending program `reverseWeights n` is a strict
`b`-ary max-heap with values in `[0, n]` (`main.tex:273`). -/
theorem isStrictMaxHeap_reverseWeights (n : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    IsStrictMaxHeap b (reverseWeights n) := by
  rw [isStrictMaxHeap_iff]
  intro i c hc1 _ hlt
  rw [reverseWeights_apply, reverseWeights_apply]
  have hgt : i.val < b * i.val + c := by nlinarith
  have hcast : (i.val : ℝ) < ((b * i.val + c : ℕ) : ℝ) := Nat.cast_lt.mpr hgt
  linarith

/-- Every entry of `reverseWeights n` lies in `[0, n]`. -/
theorem reverseWeights_bounds (n : ℕ) (i : Fin n) :
    0 ≤ reverseWeights n i ∧ reverseWeights n i ≤ (n : ℝ) := by
  rw [reverseWeights_apply]
  have hi : (i.val : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_lt i.isLt)
  have h0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
  constructor <;> linarith

/-- The paper's 7-element heap program `heapProgram7 = [7, 3, 6, 1, 2, 4, 5]ᵀ` is a strict
binary max-heap (`main.tex:285–291`, Fig. 2, Eq. 21). -/
theorem isStrictMaxHeap_heapProgram7 : IsStrictMaxHeap 2 heapProgram7 := by
  rw [isStrictMaxHeap_iff, heapProgram7_eq]
  intro i c hc1 hc2 hlt
  fin_cases i
  · interval_cases c <;> (dsimp; norm_num)
  · interval_cases c <;> (dsimp; norm_num)
  · interval_cases c <;> (dsimp; norm_num)
  · dsimp at hlt; omega
  · dsimp at hlt; omega
  · dsimp at hlt; omega
  · dsimp at hlt; omega

/-- Every entry of `heapProgram7` lies in `[0, 7]`. -/
theorem heapProgram7_bounds (i : Fin 7) :
    0 ≤ heapProgram7 i ∧ heapProgram7 i ≤ (7 : ℝ) := by
  rw [heapProgram7_eq]
  fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; norm_num)

/-- **General `b`-ary Maximum Heap QUBO Theorem (`main.tex:273–291`)**:
For any `n ≥ 1`, any nonzero `x ∈ ℝ^n`, and any strict `b`-ary max-heap program `nvec` with
entries in `[0, n]`, every global minimizer `z` of the normalized QUBO with `λ_r = λ_c = n`
encodes a permutation matrix `P = mat(z)` such that `P x` is a valid `b`-ary maximum heap. -/
theorem maxHeap_qubo_minimizer_of_program {n b : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : x ≠ 0)
    (nvec : Fin n → ℝ) (hbounds : ∀ i, 0 ≤ nvec i ∧ nvec i ≤ (n : ℝ))
    (hheap : IsStrictMaxHeap b nvec) {z : Fin (n * n) → ℝ}
    (hz : IsQuboMinimizer (quboMatR n n n) (quboVecR (l1Normalize x) nvec n n) z) :
    Matrix.IsPermutationMatrix (matVec z) ∧ IsMaxHeap b (matVec z *ᵥ x) := by
  obtain ⟨hP, hmono⟩ := (normalized_qubo_exact hn hx nvec hbounds z).mp hz
  exact ⟨hP, isMaxHeap_of_monovary hheap hmono⟩

/-- General `b`-ary max-heap QUBO correctness for arbitrary `n ≥ 1` and `b ≥ 1` using
`reverseWeights n`. -/
theorem maxHeap_qubo_minimizer_reverseWeights {n b : ℕ} (hn : 0 < n) (hb : 1 ≤ b)
    {x : Fin n → ℝ} (hx : x ≠ 0) {z : Fin (n * n) → ℝ}
    (hz : IsQuboMinimizer (quboMatR n n n) (quboVecR (l1Normalize x) (reverseWeights n) n n) z) :
    Matrix.IsPermutationMatrix (matVec z) ∧ IsMaxHeap b (matVec z *ᵥ x) :=
  maxHeap_qubo_minimizer_of_program hn hx (reverseWeights n) (reverseWeights_bounds n)
    (isStrictMaxHeap_reverseWeights n hb) hz

/-- **Paper `n = 7` Binary Maximum Heap QUBO Theorem (`main.tex:287–291`, Eq. 21)**:
For any nonzero `x ∈ ℝ^7`, every global minimizer `z` of the normalized QUBO with
`n_H = [7, 3, 6, 1, 2, 4, 5]ᵀ` and `λ_r = λ_c = 7` arranges `x` into a binary maximum heap
via `P = mat(z)`. -/
theorem maxHeap_qubo_seven {x : Fin 7 → ℝ} (hx : x ≠ 0) {z : Fin (7 * 7) → ℝ}
    (hz : IsQuboMinimizer (quboMatR 7 7 7) (quboVecR (l1Normalize x) heapProgram7 7 7) z) :
    Matrix.IsPermutationMatrix (matVec z) ∧ IsMaxHeap 2 (matVec z *ᵥ x) := by
  have hz' : IsQuboMinimizer (quboMatR 7 (7 : ℕ) (7 : ℕ))
      (quboVecR (l1Normalize x) heapProgram7 (7 : ℕ) (7 : ℕ)) z := by
    simpa using hz
  exact maxHeap_qubo_minimizer_of_program (by omega : 0 < 7) hx heapProgram7
    (by simpa using heapProgram7_bounds) isStrictMaxHeap_heapProgram7 hz'

end Papers.arxiv_2203_08815
