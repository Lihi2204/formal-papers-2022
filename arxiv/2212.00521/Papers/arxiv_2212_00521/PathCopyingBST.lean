module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kokorin, Alexander Fedorov, Trevor
   Brown, Vitaly Aksenov, "Unexpected Scaling in Path Copying Trees", arXiv:2212.00521,
   https://arxiv.org/abs/2212.00521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Dedup

/-!
# Path-Copying Binary Search Trees, Persistent External Trees, and Cache Reuse

Formalization of the Section 3 concrete path-copying BST caching analysis (`main.tex:313-381`,
Fig. `tree-new`) and the Appendix A persistent external binary tree path-copying cache-miss
mechanism (`main.tex:529-594`, Fig. `modified-levels-pic`) of Kokorin, Fedorov, Brown, and
Aksenov, *Unexpected Scaling in Path Copying Trees* (`arXiv:2212.00521`).

## Main definitions

* `Papers.arxiv_2212_00521.AddrBST`: address-tagged persistent binary search tree with pure
  search path `AddrBST.searchPath`, BST invariant `AddrBST.IsBST`, and path-copying insertion
  `AddrBST.pathCopyInsert` that allocates fresh addresses along the modified path while physically
  sharing off-path subtrees.
* `Papers.arxiv_2212_00521.uncachedLoads`, `Papers.arxiv_2212_00521.cacheAfter`: per-process
  private cache miss count and cache update along a traversal path.
* `Papers.arxiv_2212_00521.exampleInitialBST`: the 7-node BST `{40, 30, 20, 10, 50, 60, 70}`
  from Section 3 (`main.tex:318-377`).
* `Papers.arxiv_2212_00521.LeafPath`, `Papers.arxiv_2212_00521.ExtTree`,
  `Papers.arxiv_2212_00521.ExtTree.pathCopy`, `Papers.arxiv_2212_00521.commonPrefixLen`:
  height-`h` address-tagged persistent external perfect binary tree (`2^h` leaves) with
  path-copying updates and root-to-leaf address traversals.

## Main results

* `Papers.arxiv_2212_00521.AddrBST.pathCopyInsert_keys`,
  `Papers.arxiv_2212_00521.AddrBST.pathCopyInsert_isBST`: path-copying insertion preserves the
  BST invariant and inserts the key.
* `Papers.arxiv_2212_00521.example_sequential_uncached_loads`: inserting `5` then `75`
  sequentially into `exampleInitialBST` performs `4 + 3 = 7` uncached loads (`main.tex:329-344`).
* `Papers.arxiv_2212_00521.example_concurrent_uncached_loads`: concurrent `P: insert(5)` and
  `Q: insert(75)` with `P` winning `CAS` and `Q` retrying on the path-copied version incurs
  `4 + 1 = 5` serialized uncached loads (`main.tex:346-377`).
* `Papers.arxiv_2212_00521.ExtTree.uncachedLoads_pathCopy_full`,
  `Papers.arxiv_2212_00521.ExtTree.uncachedLoads_pathCopy_internal`: exact cache-miss counts
  (`commonPrefixLen x y + 1` on all `h + 1` path nodes, `min (commonPrefixLen x y + 1) h` on the
  `h` internal routing nodes) after one concurrent path-copying update along `y`
  (`main.tex:572-594`).
-/

public section

namespace Papers.arxiv_2212_00521

universe u

/-! ### Per-process cache model -/

/-- Number of node addresses on traversal `path` that are absent from `cache` (uncached RAM
loads, `main.tex:336, 371, 594`). -/
@[expose]
def uncachedLoads (cache : Finset ℕ) (path : List ℕ) : ℕ :=
  (path.filter fun a => decide (a ∉ cache)).length

/-- Cache contents after loading every node address on `path` into `cache`. -/
@[expose]
def cacheAfter (cache : Finset ℕ) (path : List ℕ) : Finset ℕ :=
  cache ∪ path.toFinset

@[simp]
theorem uncachedLoads_nil (cache : Finset ℕ) : uncachedLoads cache [] = 0 :=
  rfl

theorem uncachedLoads_cons (cache : Finset ℕ) (a : ℕ) (rest : List ℕ) :
    uncachedLoads cache (a :: rest) =
      (if a ∉ cache then 1 else 0) + uncachedLoads cache rest := by
  unfold uncachedLoads
  by_cases ha : a ∈ cache
  · simp [ha]
  · simp [ha, Nat.add_comm]

theorem uncachedLoads_eq_zero_of_subset {cache : Finset ℕ} {path : List ℕ}
    (hsub : ∀ a ∈ path, a ∈ cache) : uncachedLoads cache path = 0 := by
  induction path with
  | nil => rfl
  | cons a rest ih =>
    rw [uncachedLoads_cons]
    have ha : a ∈ cache := hsub a List.mem_cons_self
    simp only [ha, not_true_eq_false, ↓reduceIte, Nat.zero_add]
    exact ih fun b hb => hsub b (List.mem_cons_of_mem a hb)

/-! ### Address-tagged persistent binary search tree (`main.tex:318-377`) -/

/-- Address-tagged binary search tree where every allocated node carries a unique memory address
`addr : ℕ` so structural sharing under path copying is directly observable (`main.tex:318-377`). -/
inductive AddrBST (K : Type u) where
  /-- Empty leaf. -/
  | leaf
  /-- Internal/keyed node with memory address `addr`, key `key`, and children `left`, `right`. -/
  | node (addr : ℕ) (key : K) (left right : AddrBST K)
  deriving @[expose] DecidableEq

namespace AddrBST

/-- Set of keys stored in an `AddrBST`. -/
@[expose]
def keys {K : Type u} [DecidableEq K] : AddrBST K → Finset K
  | .leaf => ∅
  | .node _ k l r => insert k (l.keys ∪ r.keys)

/-- Set of memory addresses appearing in an `AddrBST`. -/
@[expose]
def addrs {K : Type u} : AddrBST K → Finset ℕ
  | .leaf => ∅
  | .node a _ l r => insert a (l.addrs ∪ r.addrs)

/-- Strict binary search tree ordering invariant on `AddrBST`. -/
@[expose]
def IsBST {K : Type u} [LinearOrder K] : AddrBST K → Prop
  | .leaf => True
  | .node _ k l r =>
    (∀ x ∈ l.keys, x < k) ∧ (∀ x ∈ r.keys, k < x) ∧ l.IsBST ∧ r.IsBST

/-- Sequence of memory addresses visited while searching for key `k` from the root. -/
@[expose]
def searchPath {K : Type u} [LinearOrder K] (k : K) : AddrBST K → List ℕ
  | .leaf => []
  | .node a x l r =>
    if k < x then a :: l.searchPath k
    else if x < k then a :: r.searchPath k
    else [a]

/-- Path-copying insertion of key `k` starting with fresh-address watermark `nextAddr`, returning
`(newTree, updatedNextAddr)`. Only nodes along the search path (plus the new leaf) receive fresh
addresses; every off-path subtree is physically shared (`main.tex:228, 270, 358`). -/
@[expose]
def pathCopyInsert {K : Type u} [LinearOrder K] (nextAddr : ℕ) (k : K) :
    AddrBST K → AddrBST K × ℕ
  | .leaf => (.node nextAddr k .leaf .leaf, nextAddr + 1)
  | .node a x l r =>
    if k < x then
      let res := l.pathCopyInsert nextAddr k
      (.node res.2 x res.1 r, res.2 + 1)
    else if x < k then
      let res := r.pathCopyInsert nextAddr k
      (.node res.2 x l res.1, res.2 + 1)
    else
      (.node a x l r, nextAddr)

theorem pathCopyInsert_nextAddr_le {K : Type u} [LinearOrder K] (nextAddr : ℕ) (k : K)
    (t : AddrBST K) : nextAddr ≤ (t.pathCopyInsert nextAddr k).2 := by
  induction t generalizing nextAddr with
  | leaf =>
    simp only [pathCopyInsert]
    omega
  | node a x l r ihl ihr =>
    simp only [pathCopyInsert]
    split_ifs with h1 h2
    · have := ihl nextAddr; omega
    · have := ihr nextAddr; omega
    · exact Nat.le_refl _

theorem pathCopyInsert_keys {K : Type u} [LinearOrder K] (nextAddr : ℕ) (k : K)
    (t : AddrBST K) : (t.pathCopyInsert nextAddr k).1.keys = insert k t.keys := by
  induction t generalizing nextAddr with
  | leaf =>
    simp [pathCopyInsert, keys]
  | node a x l r ihl ihr =>
    simp only [pathCopyInsert]
    split_ifs with h1 h2
    · simp only [keys, ihl nextAddr]
      ext y
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto
    · simp only [keys, ihr nextAddr]
      ext y
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto
    · have hkx : k = x := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst hkx
      simp only [keys]
      ext y
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto

theorem pathCopyInsert_isBST {K : Type u} [LinearOrder K] {nextAddr : ℕ} {k : K}
    {t : AddrBST K} (ht : t.IsBST) : (t.pathCopyInsert nextAddr k).1.IsBST := by
  induction t generalizing nextAddr with
  | leaf =>
    simp [pathCopyInsert, IsBST, keys]
  | node a x l r ihl ihr =>
    obtain ⟨hl_lt, hr_gt, hl_bst, hr_bst⟩ := ht
    simp only [pathCopyInsert]
    split_ifs with h1 h2
    · refine ⟨?_, hr_gt, ihl hl_bst, hr_bst⟩
      intro y hy
      rw [pathCopyInsert_keys] at hy
      rcases Finset.mem_insert.mp hy with rfl | hyl
      · exact h1
      · exact hl_lt y hyl
    · refine ⟨hl_lt, ?_, hl_bst, ihr hr_bst⟩
      intro y hy
      rw [pathCopyInsert_keys] at hy
      rcases Finset.mem_insert.mp hy with rfl | hyr
      · exact h2
      · exact hr_gt y hyr
    · exact ⟨hl_lt, hr_gt, hl_bst, hr_bst⟩

/-- Structural sharing: when `k < x`, path-copying insertion leaves the entire right subtree `r`
physically unchanged (`main.tex:358, 370`). -/
theorem pathCopyInsert_shares_right {K : Type u} [LinearOrder K] (nextAddr : ℕ) {k x : K}
    (hkx : k < x) (a : ℕ) (l r : AddrBST K) :
    ∃ a' l', ((AddrBST.node a x l r).pathCopyInsert nextAddr k).1 = .node a' x l' r := by
  simp only [pathCopyInsert, hkx, ↓reduceIte]
  exact ⟨_, _, rfl⟩

/-- Structural sharing: when `x < k`, path-copying insertion leaves the entire left subtree `l`
physically unchanged (`main.tex:358`). -/
theorem pathCopyInsert_shares_left {K : Type u} [LinearOrder K] (nextAddr : ℕ) {k x : K}
    (hxk : x < k) (a : ℕ) (l r : AddrBST K) :
    ∃ a' r', ((AddrBST.node a x l r).pathCopyInsert nextAddr k).1 = .node a' x l r' := by
  have hnot : ¬ k < x := not_lt.mpr (le_of_lt hxk)
  simp only [pathCopyInsert, hnot, hxk, ↓reduceIte]
  exact ⟨_, _, rfl⟩

end AddrBST

/-! ### Concrete Section 3 BST example (`main.tex:318-377`, Fig. `tree-new`) -/

/-- Initial 7-node BST from Section 3 (`main.tex:318-377`) with root `40`, left path
`30 → 20 → 10`, and right path `50 → 60 → 70` at memory addresses `0..6`. -/
@[expose]
def exampleInitialBST : AddrBST ℤ :=
  .node 0 40
    (.node 1 30 (.node 2 20 (.node 3 10 .leaf .leaf) .leaf) .leaf)
    (.node 4 50 .leaf (.node 5 60 .leaf (.node 6 70 .leaf .leaf)))

theorem exampleInitialBST_isBST : exampleInitialBST.IsBST := by
  simp [exampleInitialBST, AddrBST.IsBST, AddrBST.keys]

theorem exampleInitialBST_keys :
    exampleInitialBST.keys = {10, 20, 30, 40, 50, 60, 70} := by
  decide

/-- **Sequential uncached load count** (`main.tex:329-344`): inserting `5` into
`exampleInitialBST` visits `{40, 30, 20, 10}` (4 uncached loads) and caches those nodes along with
the newly written root `40'`; subsequently inserting `75` hits the cached root `40'` and incurs 3
uncached loads for `{50, 60, 70}`, giving `4 + 3 = 7` total uncached loads. -/
theorem example_sequential_uncached_loads :
    let path1 := exampleInitialBST.searchPath 5
    let loads1 := uncachedLoads ∅ path1
    let res1 := exampleInitialBST.pathCopyInsert 7 5
    let cache1 := cacheAfter ∅ path1 ∪ {11}
    let path2 := res1.1.searchPath 75
    let loads2 := uncachedLoads cache1 path2
    loads1 = 4 ∧ loads2 = 3 ∧ loads1 + loads2 = 7 := by
  decide

/-- **Concurrent serialized uncached load count** (`main.tex:346-377`): processes `P` (`insert 5`)
and `Q` (`insert 75`) traverse `exampleInitialBST` concurrently in Round 1 (4 uncached loads each,
4 serialized); `P` wins `CAS` and installs the path-copied tree sharing `{50, 60, 70}`; `Q` fails
`CAS` and retries on `P`'s new version with its private cache from Round 1, incurring only `1`
uncached load (the newly copied root `40'`), for `4 + 1 = 5` serialized uncached loads. -/
theorem example_concurrent_uncached_loads :
    let pathP1 := exampleInitialBST.searchPath 5
    let pathQ1 := exampleInitialBST.searchPath 75
    let round1Loads := max (uncachedLoads ∅ pathP1) (uncachedLoads ∅ pathQ1)
    let newVersion := (exampleInitialBST.pathCopyInsert 7 5).1
    let cacheQ := cacheAfter ∅ pathQ1
    let retryLoadsQ := uncachedLoads cacheQ (newVersion.searchPath 75)
    round1Loads = 4 ∧ retryLoadsQ = 1 ∧ round1Loads + retryLoadsQ = 5 := by
  decide

/-! ### Persistent external perfect binary tree & exact path-copy cache-miss theorem -/

/-- Root-to-leaf path in a perfect binary tree of height `h` (`false` = left, `true` = right). -/
abbrev LeafPath (h : ℕ) : Type := Fin h → Bool

/-- Drop the root step of a path of length `h + 1`. -/
@[expose]
def tailPath {h : ℕ} (p : LeafPath (h + 1)) : LeafPath h :=
  fun i => p i.succ

/-- Length of the longest common prefix of two root-to-leaf paths `x, y : LeafPath h`. -/
@[expose]
def commonPrefixLen : ∀ {h : ℕ}, LeafPath h → LeafPath h → ℕ
  | 0, _, _ => 0
  | _ + 1, x, y =>
    if x 0 = y 0 then commonPrefixLen (tailPath x) (tailPath y) + 1 else 0

/-- Zero-height common prefix length is `0`. -/
@[simp]
theorem commonPrefixLen_zero (x y : LeafPath 0) : commonPrefixLen x y = 0 :=
  rfl

/-- Step recurrence for `commonPrefixLen` on height `h + 1` paths. -/
theorem commonPrefixLen_succ {h : ℕ} (x y : LeafPath (h + 1)) :
    commonPrefixLen x y =
      if x 0 = y 0 then commonPrefixLen (tailPath x) (tailPath y) + 1 else 0 :=
  rfl

/-- When root bits agree, `commonPrefixLen` increments the tail common prefix length by `1`. -/
theorem commonPrefixLen_succ_of_eq {h : ℕ} {x y : LeafPath (h + 1)} (h0 : x 0 = y 0) :
    commonPrefixLen x y = commonPrefixLen (tailPath x) (tailPath y) + 1 := by
  simp only [commonPrefixLen_succ, h0, ↓reduceIte]

/-- When root bits differ, `commonPrefixLen` is `0`. -/
theorem commonPrefixLen_succ_of_ne {h : ℕ} {x y : LeafPath (h + 1)} (h0 : x 0 ≠ y 0) :
    commonPrefixLen x y = 0 := by
  simp only [commonPrefixLen_succ, h0, ↓reduceIte]

theorem commonPrefixLen_le {h : ℕ} (x y : LeafPath h) : commonPrefixLen x y ≤ h := by
  induction h with
  | zero => exact Nat.le_refl 0
  | succ h ih =>
    simp only [commonPrefixLen]
    split_ifs
    · exact Nat.succ_le_succ (ih (tailPath x) (tailPath y))
    · exact Nat.zero_le _

theorem commonPrefixLen_self {h : ℕ} (x : LeafPath h) : commonPrefixLen x x = h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [commonPrefixLen, ↓reduceIte, ih (tailPath x)]

theorem commonPrefixLen_comm {h : ℕ} (x y : LeafPath h) :
    commonPrefixLen x y = commonPrefixLen y x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [commonPrefixLen]
    by_cases h0 : x 0 = y 0
    · simp only [h0, ↓reduceIte, ih (tailPath x) (tailPath y)]
    · have h0' : y 0 ≠ x 0 := Ne.symm h0
      simp only [h0, h0', ↓reduceIte]

/-- Address-tagged persistent external perfect binary tree of height `h` (`2^h` leaves;
`main.tex:531, 572-594`): leaves hold data values, internal nodes maintain routing structure, and
every node carries a memory address `addr : ℕ`. -/
inductive ExtTree (α : Type u) : ℕ → Type u where
  /-- External leaf node at depth `h` holding address `addr` and value `val`. -/
  | leaf (addr : ℕ) (val : α) : ExtTree α 0
  /-- Internal routing node with address `addr` and two height-`h` subtrees. -/
  | branch {h : ℕ} (addr : ℕ) (left right : ExtTree α h) : ExtTree α (h + 1)

namespace ExtTree

/-- All node addresses in the tree are strictly below `bound`. -/
@[expose]
def AllAddrsLt {α : Type u} (bound : ℕ) : ∀ {h : ℕ}, ExtTree α h → Prop
  | 0, .leaf a _ => a < bound
  | _ + 1, .branch a l r => a < bound ∧ l.AllAddrsLt bound ∧ r.AllAddrsLt bound

/-- Sequence of all `h + 1` node addresses (root through leaf) visited along path `x`. -/
@[expose]
def fullPathAddrs {α : Type u} : ∀ {h : ℕ}, ExtTree α h → LeafPath h → List ℕ
  | 0, .leaf a _, _ => [a]
  | _ + 1, .branch a l r, x =>
    a :: (if x 0 then r.fullPathAddrs (tailPath x) else l.fullPathAddrs (tailPath x))

/-- Sequence of the `h` internal routing node addresses (depths `0, ..., h - 1`) visited along
path `x` (`main.tex:390, 570`). -/
@[expose]
def internalPathAddrs {α : Type u} : ∀ {h : ℕ}, ExtTree α h → LeafPath h → List ℕ
  | 0, .leaf _ _, _ => []
  | _ + 1, .branch a l r, x =>
    a :: (if x 0 then r.internalPathAddrs (tailPath x) else l.internalPathAddrs (tailPath x))

/-- Path-copying update along leaf path `y` setting the leaf value to `newVal`, allocating fresh
addresses `≥ nextAddr` strictly along `y`'s path and physically sharing every off-path sibling
subtree (`main.tex:228, 358, 572-594`). -/
@[expose]
def pathCopy {α : Type u} : ∀ {h : ℕ}, ℕ → LeafPath h → α → ExtTree α h → ExtTree α h × ℕ
  | 0, nextAddr, _, v, .leaf _ _ => (.leaf nextAddr v, nextAddr + 1)
  | _ + 1, nextAddr, y, v, .branch _ l r =>
    if y 0 then
      let res := r.pathCopy nextAddr (tailPath y) v
      (.branch res.2 l res.1, res.2 + 1)
    else
      let res := l.pathCopy nextAddr (tailPath y) v
      (.branch res.2 res.1 r, res.2 + 1)

theorem length_fullPathAddrs {α : Type u} : ∀ {h : ℕ} (t : ExtTree α h) (x : LeafPath h),
    (t.fullPathAddrs x).length = h + 1
  | 0, .leaf _ _, _ => rfl
  | _ + 1, .branch _ l r, x => by
    simp only [fullPathAddrs, List.length_cons]
    split_ifs
    · rw [length_fullPathAddrs r]
    · rw [length_fullPathAddrs l]

theorem length_internalPathAddrs {α : Type u} : ∀ {h : ℕ} (t : ExtTree α h) (x : LeafPath h),
    (t.internalPathAddrs x).length = h
  | 0, .leaf _ _, _ => rfl
  | _ + 1, .branch _ l r, x => by
    simp only [internalPathAddrs, List.length_cons]
    split_ifs
    · rw [length_internalPathAddrs r]
    · rw [length_internalPathAddrs l]

theorem pathCopy_nextAddr_le {α : Type u} :
    ∀ {h : ℕ} (nextAddr : ℕ) (y : LeafPath h) (v : α) (t : ExtTree α h),
      nextAddr ≤ (t.pathCopy nextAddr y v).2
  | 0, nextAddr, _, _, .leaf _ _ => Nat.le_succ nextAddr
  | _ + 1, nextAddr, y, v, .branch _ l r => by
    simp only [pathCopy]
    split_ifs
    · exact Nat.le_trans (pathCopy_nextAddr_le nextAddr (tailPath y) v r) (Nat.le_succ _)
    · exact Nat.le_trans (pathCopy_nextAddr_le nextAddr (tailPath y) v l) (Nat.le_succ _)

/-- **Exact full-path cache-miss theorem** (`main.tex:572-594`): if a process has already cached
every node on path `x` of version `t` (with all addresses `< nextAddr`), and another process
applies one path-copying update along path `y` allocating fresh addresses `≥ nextAddr`, then the
number of cache misses on the retry along `x` (counting all `h + 1` nodes root-to-leaf) equals
`commonPrefixLen x y + 1`. -/
theorem uncachedLoads_pathCopy_full {α : Type u} :
    ∀ {h : ℕ} {nextAddr : ℕ} {t : ExtTree α h} {cache : Finset ℕ}
      (x y : LeafPath h) (v : α),
      (∀ a ∈ t.fullPathAddrs x, a ∈ cache) →
      (∀ a ∈ cache, a < nextAddr) →
      uncachedLoads cache ((t.pathCopy nextAddr y v).1.fullPathAddrs x) =
        commonPrefixLen x y + 1
  | 0, nextAddr, .leaf _ _, cache, x, y, v, _, hfresh => by
    have hnot : nextAddr ∉ cache := fun hm => Nat.lt_irrefl _ (hfresh nextAddr hm)
    simp [pathCopy, fullPathAddrs, uncachedLoads_cons, hnot, commonPrefixLen]
  | h + 1, nextAddr, .branch a l r, cache, x, y, v, hcached, hfresh => by
    have hsub_cached :
        ∀ b ∈ (if x 0 then r.fullPathAddrs (tailPath x) else l.fullPathAddrs (tailPath x)),
          b ∈ cache :=
      fun b hb => hcached b (List.mem_cons_of_mem a hb)
    simp only [pathCopy, commonPrefixLen]
    cases hy0 : y 0 <;> cases hx0 : x 0
    · -- Both go left (`false`).
      simp only [hx0, Bool.false_eq_true, ↓reduceIte, fullPathAddrs, uncachedLoads_cons]
      have hroot_ge : nextAddr ≤ (l.pathCopy nextAddr (tailPath y) v).2 :=
        pathCopy_nextAddr_le nextAddr (tailPath y) v l
      have hroot_not : (l.pathCopy nextAddr (tailPath y) v).2 ∉ cache :=
        fun hm => by have := hfresh _ hm; omega
      simp only [hroot_not, not_false_eq_true, ↓reduceIte]
      have hsub : ∀ b ∈ l.fullPathAddrs (tailPath x), b ∈ cache := by
        simpa [hx0] using hsub_cached
      rw [uncachedLoads_pathCopy_full (tailPath x) (tailPath y) v hsub hfresh]
      omega
    · -- `y` goes left (`false`), `x` goes right (`true`): `r` is physically shared!
      simp only [hx0, Bool.false_eq_true, ↓reduceIte, fullPathAddrs, uncachedLoads_cons,
        reduceCtorEq]
      have hroot_ge : nextAddr ≤ (l.pathCopy nextAddr (tailPath y) v).2 :=
        pathCopy_nextAddr_le nextAddr (tailPath y) v l
      have hroot_not : (l.pathCopy nextAddr (tailPath y) v).2 ∉ cache :=
        fun hm => by have := hfresh _ hm; omega
      have hsub : ∀ b ∈ r.fullPathAddrs (tailPath x), b ∈ cache := by
        simpa [hx0] using hsub_cached
      simp [hroot_not, uncachedLoads_eq_zero_of_subset hsub]
    · -- `y` goes right (`true`), `x` goes left (`false`): `l` is physically shared!
      simp only [hx0, Bool.false_eq_true, ↓reduceIte, fullPathAddrs, uncachedLoads_cons]
      have hroot_ge : nextAddr ≤ (r.pathCopy nextAddr (tailPath y) v).2 :=
        pathCopy_nextAddr_le nextAddr (tailPath y) v r
      have hroot_not : (r.pathCopy nextAddr (tailPath y) v).2 ∉ cache :=
        fun hm => by have := hfresh _ hm; omega
      have hsub : ∀ b ∈ l.fullPathAddrs (tailPath x), b ∈ cache := by
        simpa [hx0] using hsub_cached
      simp [hroot_not, uncachedLoads_eq_zero_of_subset hsub]
    · -- Both go right (`true`).
      simp only [hx0, ↓reduceIte, fullPathAddrs, uncachedLoads_cons]
      have hroot_ge : nextAddr ≤ (r.pathCopy nextAddr (tailPath y) v).2 :=
        pathCopy_nextAddr_le nextAddr (tailPath y) v r
      have hroot_not : (r.pathCopy nextAddr (tailPath y) v).2 ∉ cache :=
        fun hm => by have := hfresh _ hm; omega
      simp only [hroot_not, not_false_eq_true, ↓reduceIte]
      have hsub : ∀ b ∈ r.fullPathAddrs (tailPath x), b ∈ cache := by
        simpa [hx0] using hsub_cached
      rw [uncachedLoads_pathCopy_full (tailPath x) (tailPath y) v hsub hfresh]
      omega

/-- **Exact internal-path cache-miss theorem** (`main.tex:390, 572-594`): under the same caching
conditions on the `h = log₂ N` internal routing nodes of `t`, the exact number of cache misses on
a retry along `x` after one concurrent path-copying update along `y` equals
`min (commonPrefixLen x y + 1) h`. -/
theorem uncachedLoads_pathCopy_internal {α : Type u} :
    ∀ {h : ℕ} {nextAddr : ℕ} {t : ExtTree α h} {cache : Finset ℕ}
      (x y : LeafPath h) (v : α),
      (∀ a ∈ t.internalPathAddrs x, a ∈ cache) →
      (∀ a ∈ cache, a < nextAddr) →
      uncachedLoads cache ((t.pathCopy nextAddr y v).1.internalPathAddrs x) =
        min (commonPrefixLen x y + 1) h
  | 0, _, .leaf _ _, _, _, _, _, _, _ => by
    simp [pathCopy, internalPathAddrs, commonPrefixLen]
  | h + 1, nextAddr, .branch a l r, cache, x, y, v, hcached, hfresh => by
    have hsub_cached :
        ∀ b ∈ (if x 0 then r.internalPathAddrs (tailPath x) else l.internalPathAddrs (tailPath x)),
          b ∈ cache :=
      fun b hb => hcached b (List.mem_cons_of_mem a hb)
    simp only [pathCopy, commonPrefixLen]
    cases hy0 : y 0 <;> cases hx0 : x 0
    · simp only [hx0, Bool.false_eq_true, ↓reduceIte, internalPathAddrs, uncachedLoads_cons]
      have hroot_ge : nextAddr ≤ (l.pathCopy nextAddr (tailPath y) v).2 :=
        pathCopy_nextAddr_le nextAddr (tailPath y) v l
      have hroot_not : (l.pathCopy nextAddr (tailPath y) v).2 ∉ cache :=
        fun hm => by have := hfresh _ hm; omega
      simp only [hroot_not, not_false_eq_true, ↓reduceIte]
      have hsub : ∀ b ∈ l.internalPathAddrs (tailPath x), b ∈ cache := by
        simpa [hx0] using hsub_cached
      rw [uncachedLoads_pathCopy_internal (tailPath x) (tailPath y) v hsub hfresh]
      omega
    · simp only [hx0, Bool.false_eq_true, ↓reduceIte, internalPathAddrs, uncachedLoads_cons,
        reduceCtorEq]
      have hroot_ge : nextAddr ≤ (l.pathCopy nextAddr (tailPath y) v).2 :=
        pathCopy_nextAddr_le nextAddr (tailPath y) v l
      have hroot_not : (l.pathCopy nextAddr (tailPath y) v).2 ∉ cache :=
        fun hm => by have := hfresh _ hm; omega
      have hsub : ∀ b ∈ r.internalPathAddrs (tailPath x), b ∈ cache := by
        simpa [hx0] using hsub_cached
      simp [hroot_not, uncachedLoads_eq_zero_of_subset hsub]
    · simp only [hx0, Bool.false_eq_true, ↓reduceIte, internalPathAddrs, uncachedLoads_cons]
      have hroot_ge : nextAddr ≤ (r.pathCopy nextAddr (tailPath y) v).2 :=
        pathCopy_nextAddr_le nextAddr (tailPath y) v r
      have hroot_not : (r.pathCopy nextAddr (tailPath y) v).2 ∉ cache :=
        fun hm => by have := hfresh _ hm; omega
      have hsub : ∀ b ∈ l.internalPathAddrs (tailPath x), b ∈ cache := by
        simpa [hx0] using hsub_cached
      simp [hroot_not, uncachedLoads_eq_zero_of_subset hsub]
    · simp only [hx0, ↓reduceIte, internalPathAddrs, uncachedLoads_cons]
      have hroot_ge : nextAddr ≤ (r.pathCopy nextAddr (tailPath y) v).2 :=
        pathCopy_nextAddr_le nextAddr (tailPath y) v r
      have hroot_not : (r.pathCopy nextAddr (tailPath y) v).2 ∉ cache :=
        fun hm => by have := hfresh _ hm; omega
      simp only [hroot_not, not_false_eq_true, ↓reduceIte]
      have hsub : ∀ b ∈ r.internalPathAddrs (tailPath x), b ∈ cache := by
        simpa [hx0] using hsub_cached
      rw [uncachedLoads_pathCopy_internal (tailPath x) (tailPath y) v hsub hfresh]
      omega

end ExtTree

end Papers.arxiv_2212_00521
