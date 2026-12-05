module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Flatt, Samuel Coward, Max Willsey,
   Zachary Tatlock, Pavel Panchekha, "Small Proofs from Congruence Closure", arXiv:2209.03398,
   https://arxiv.org/abs/2209.03398. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03398.ReducedForest
public import CslibFrontier.DataStructure.DisjointSet.Tarjan

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimating Congruence Proof Tree Sizes via Weighted Union-Find (Figure 6)

This module formalizes Section 5.2 (Figure 6, `main.tex:1406-1511`) of Flatt et al.,
*Small Proofs from Congruence Closure* (`arXiv:2209.03398`).

## Main definitions

* `Papers.arxiv_2209_03398.literalPathCompressStep` and `repairedPathCompressStep`: literal vs.
  repaired Figure 6 `path_compress` update order (`main.tex:1410-1414`).
* `Papers.arxiv_2209_03398.UFState` and `RootedForest.UFInv`: weighted union-find state and
  exact tree-size invariant for repaired Figure 6.
* `Papers.arxiv_2209_03398.RootedForest.ufFind`, `ufLink`, `traverseToAncestorAux`, `traverseAt`,
  `traverse`, and `estimateAll`: repaired Figure 6 weighted union-find estimation algorithm.

## Main results

* `Papers.arxiv_2209_03398.literalPathCompress_wrong`, `literalWhileLoop_stuck`, and
  `literalLinkBeforeTraverse_corrupts_size`: compiling counterexamples witnessing the three literal
  Figure 6 pseudocode discrepancies (`main.tex:1413-1423`).
* `Papers.arxiv_2209_03398.RootedForest.traverse_correct` and `estimateAll_correct`: exact
  correctness (`treeSize (c₁, c₂) = some (rf.treeSize c₁ c₂)`) and exact operation-count bounds
  (`unionCount ≤ F.edges.card` and `opCount ≤ 8 * pairs.length + 10 * F.edges.card`).
* `Papers.arxiv_2209_03398.unionFind_nlogn_bound` and `unionFind_tarjan_alpha_bound`: verified
  bridges to `Cslib.DataStructure.DisjointSet.UnionFind.run_correct` (`O(n log n)`,
  `main.tex:1498-1508`) and `Tarjan.tarjan_run_correct` (`O(m α(n))`).
* `Papers.arxiv_2209_03398.greedy_with_forestEstimates_sound`: end-to-end soundness of Figure 5
  `greedy` instantiated with Figure 6 forest estimates.
-/

public section

namespace Papers.arxiv_2209_03398

universe u v

/-! ### Verified Discrepancies in Literal Figure 6 Pseudocode (`main.tex:1410-1423`) -/

/-- Literal Figure 6 `path_compress` update order (`main.tex:1413-1414`): updates `parent[v]`
to `parent[parent[v]]` *before* adding `size[parent[v]]` to `size[v]`. -/
def literalPathCompressStep {V : Type u} [DecidableEq V]
    (parent : V → V) (size : V → ℕ) (v : V) : (V → V) × (V → ℕ) :=
  let parent' := Function.update parent v (parent (parent v))
  let size' := Function.update size v (size v + size (parent' v))
  (parent', size')

/-- Repaired `path_compress` update order: reads `size[parent[v]]` *before* overwriting
`parent[v]`. -/
def repairedPathCompressStep {V : Type u} [DecidableEq V]
    (parent : V → V) (size : V → ℕ) (v : V) : (V → V) × (V → ℕ) :=
  let oldParent := parent v
  let size' := Function.update size v (size v + size oldParent)
  let parent' := Function.update parent v (parent oldParent)
  (parent', size')

/-- **Figure 6 discrepancy #1 (`main.tex:1413-1414`)**: on the 3-vertex unit chain `0 → 1 → 2`
(root `2`, `parent = ![1, 2, 2]`, `size = ![1, 1, 0]`), the literal update order overwrites
`parent[0] = 2` before adding `size[parent[0]]`, yielding `size'[0] = 1 + 0 = 1 ≠ 2`, whereas the
repaired order yields the exact distance `2`. -/
theorem literalPathCompress_wrong :
    let parent : Fin 3 → Fin 3 := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 2
    let size : Fin 3 → ℕ := fun i ↦ match i with | 0 => 1 | 1 => 1 | 2 => 0
    (literalPathCompressStep parent size 0).2 0 = 1 ∧
    (repairedPathCompressStep parent size 0).2 0 = 2 := by
  decide

/-- **Figure 6 discrepancy #2 (`main.tex:1417-1422`)**: in the literal `while parent[vertex] !=
ancestor` loop on a 2-edge chain `0 → 1 → 2` without compressing `vertex` inside the loop, linking
`parent[parent[0]] := 2` leaves `parent[0] = 1 ≠ 2` unchanged forever. -/
theorem literalWhileLoop_stuck :
    let treeParent : Fin 3 → Fin 3 := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 2
    let parent₁ : Fin 3 → Fin 3 := Function.update id 0 1
    let step (p : Fin 3 → Fin 3) : Fin 3 → Fin 3 :=
      Function.update p (p 0) (treeParent (p 0))
    ∀ k : ℕ, (step^[k] parent₁) 0 = 1 ∧ (step^[k] parent₁) 0 ≠ (2 : Fin 3) := by
  intro treeParent parent₁ step k
  have hstep_fix : ∀ p : Fin 3 → Fin 3, p 0 = 1 → (step p) 0 = 1 := by
    intro p hp
    simp [step, hp]
  have h0 : (step^[k] parent₁) 0 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep_fix _ ih
  exact ⟨h0, by rw [h0]; decide⟩

/-- **Figure 6 discrepancy #3 (`main.tex:1419-1422`)**: linking `parent[u] = p` (with
uninitialized `size[u] = 0`) *before* recursively calling `traverse(c₁, c₂)` on a 5-vertex valid
reduced forest `0 ← 1 ← 2 ← {3, 4}` (where edge `2 → 1` is a congruence edge justified by
`(3, 4)`) causes `path_compress(3)` inside `traverse(3, 4)` to compress vertex `3` past `2` to `1`
with stale `size[3] = 1 + 0 = 1` instead of the true forest distance `1 + 2 = 3`. -/
theorem literalLinkBeforeTraverse_corrupts_size :
    let parent₀ : Fin 5 → Fin 5 := id
    let size₀ : Fin 5 → ℕ := fun _ ↦ 0
    -- Literal line 1419: link `parent[2] = 1` before calling `traverse(3, 4)` (`size[2] = 0`).
    let parent₁ := Function.update parent₀ 2 1
    -- Inside `traverse(3, 4)`: link `3 → 2` (weight `1`), then compress `3` past `2` to `1`.
    let parent₂ := Function.update parent₁ 3 2
    let size₂ := Function.update size₀ 3 1
    let (parent₃, size₃) := repairedPathCompressStep parent₂ size₂ 3
    -- Later line 1422 sets `size[2] = 2`, leaving `parent[3] = 1` with stale `size[3] = 1 ≠ 3`.
    let size₄ := Function.update size₃ 2 2
    parent₃ 3 = 1 ∧ size₄ 3 = 1 ∧ size₄ 3 ≠ 1 + size₄ 2 := by
  decide

/-! ### Repaired Weighted Union-Find State and Invariant -/

/-- State of the repaired Figure 6 weighted union-find estimator (`main.tex:1406-1471`). -/
@[ext]
structure UFState (V : Type u) where
  /-- Union-find parent pointer (initialized to `id`). -/
  parent : V → V
  /-- Exact forest tree size from `v` to `parent v` (initialized to `0`). -/
  size : V → ℕ
  /-- Set of non-root vertices whose upward tree edge has been linked into the union-find. -/
  linked : Finset V
  /-- Cached exact tree sizes for traversed vertex pairs. -/
  treeSize : V × V → Option ℕ
  /-- Total number of union-find operations (`find` + `union`) executed. -/
  opCount : ℕ
  /-- Total number of union-find `union` (link) operations executed. -/
  unionCount : ℕ

/-- Initial union-find state (`main.tex:1449-1451`): `parent = id`, `size = 0`, no linked edges. -/
def initUFState (V : Type u) : UFState V where
  parent := id
  size := fun _ ↦ 0
  linked := ∅
  treeSize := fun _ ↦ none
  opCount := 0
  unionCount := 0

namespace RootedForest

variable {V : Type u} {E : Type v} [DecidableEq E] {F : CGraph V E}

/-- `rf.UnlinkedAnc L r v` asserts that `r` is the unique lowest unlinked ancestor of `v` with
respect to linked vertex set `L`: `r` is an ancestor of `v`, `r ∉ L`, and every vertex strictly
between `v` and `r` lies in `L`. -/
def UnlinkedAnc (rf : RootedForest F) (L : Finset V) (r v : V) : Prop :=
  rf.IsAncestor r v ∧ r ∉ L ∧ ∀ z, rf.IsAncestor r z → rf.IsAncestor z v → z ≠ r → z ∈ L

/-- Uniqueness of the lowest unlinked ancestor `UnlinkedAnc L r v`. -/
theorem UnlinkedAnc.unique (rf : RootedForest F) {L : Finset V} {r₁ r₂ v : V}
    (h₁ : rf.UnlinkedAnc L r₁ v) (h₂ : rf.UnlinkedAnc L r₂ v) : r₁ = r₂ := by
  by_contra hne
  rcases le_total (rf.depth r₁) (rf.depth r₂) with hle | hle
  · have hanc := rf.isAncestor_of_isAncestor_of_depth_le h₁.1 h₂.1 hle
    exact h₂.2.1 (h₁.2.2 r₂ hanc h₂.1 (Ne.symm hne))
  · have hanc := rf.isAncestor_of_isAncestor_of_depth_le h₂.1 h₁.1 hle
    exact h₁.2.1 (h₂.2.2 r₁ hanc h₁.1 hne)

/-- If every vertex strictly between `v` and an ancestor `a` is linked, then `v` and `a` share
the exact same lowest unlinked ancestor. -/
theorem UnlinkedAnc.of_all_linked (rf : RootedForest F) {L : Finset V} {r a v : V}
    (hr : rf.UnlinkedAnc L r a) (hav : rf.IsAncestor a v)
    (hlink : ∀ z, rf.IsAncestor a z → rf.IsAncestor z v → z ≠ a → z ∈ L) :
    rf.UnlinkedAnc L r v := by
  refine ⟨rf.isAncestor_trans hr.1 hav, hr.2.1, fun z hrz hzv hzr ↦ ?_⟩
  by_cases hda : rf.depth a ≤ rf.depth z
  · have haz := rf.isAncestor_of_isAncestor_of_depth_le hav hzv hda
    by_cases hza : z = a
    · subst hza
      exact hr.2.2 z hrz (rf.isAncestor_refl z) hzr
    · exact hlink z haz hzv hza
  · have hza := rf.isAncestor_of_isAncestor_of_depth_le hzv hav (by omega)
    exact hr.2.2 z hrz hza hzr

/-- Core invariant of the repaired Figure 6 weighted union-find state `st`. -/
structure UFInv (rf : RootedForest F) [DecidableEq V] (st : UFState V) : Prop where
  /-- Every linked vertex is non-root. -/
  linked_nonroot : ∀ v ∈ st.linked, rf.parent v ≠ v
  /-- Every UF parent is a forest ancestor. -/
  parent_anc : ∀ v, rf.IsAncestor (st.parent v) v
  /-- Unlinked vertices are UF roots (`parent v = v`). -/
  unlinked_self : ∀ v, v ∉ st.linked → st.parent v = v
  /-- Linked vertices have strictly shallower UF parents (`depth (parent v) < depth v`). -/
  linked_depth_lt : ∀ v ∈ st.linked, rf.depth (st.parent v) < rf.depth v
  /-- Every vertex strictly between `v` and `st.parent v` is already linked. -/
  between_linked : ∀ v z, rf.IsAncestor (st.parent v) z → rf.IsAncestor z v →
    z ≠ st.parent v → z ∈ st.linked
  /-- Exact weighted distance invariant: `st.size v = rf.upTreeSize v (st.parent v)`. -/
  size_eq : ∀ v, st.size v = rf.upTreeSize v (st.parent v)
  /-- Every cached entry in `st.treeSize` equals exact `rf.treeSize`. -/
  cache_eq : ∀ a b n, st.treeSize (a, b) = some n → rf.root a = rf.root b ∧ n = rf.treeSize a b
  /-- Exact `unionCount` conservation: `unionCount = linked.card`. -/
  unionCount_eq : st.unionCount = st.linked.card

/-- `initUFState` satisfies `UFInv`. -/
theorem ufInv_init (rf : RootedForest F) [DecidableEq V] : rf.UFInv (initUFState V) where
  linked_nonroot _ h := by cases h
  parent_anc v := rf.isAncestor_refl v
  unlinked_self _ _ := rfl
  linked_depth_lt _ h := by cases h
  between_linked v z h1 h2 hne := absurd (rf.isAncestor_antisymm h1 h2).symm hne
  size_eq v := by simp [initUFState]
  cache_eq _ _ _ h := by simp [initUFState] at h
  unionCount_eq := rfl

/-! ### Repaired `path_compress` (`ufFind`) and `ufLink` -/

/-- Repaired path compression (`main.tex:1410-1414`), updating `size` before overwriting `parent`.
-/
def ufFindAux (rf : RootedForest F) [DecidableEq V] : ℕ → UFState V → V → UFState V × V
  | 0, st, v => ({ st with opCount := st.opCount + 1 }, v)
  | fuel + 1, st, v =>
    let p := st.parent v
    if p = v then
      ({ st with opCount := st.opCount + 1 }, v)
    else
      let (st₁, r) := rf.ufFindAux fuel st p
      let st₂ : UFState V :=
        { st₁ with
          parent := Function.update st₁.parent v r
          size := Function.update st₁.size v (st₁.size v + st₁.size p) }
      (st₂, r)

/-- Find with repaired weighted path compression starting with fuel `rf.depth v`. -/
def ufFind (rf : RootedForest F) [DecidableEq V] (st : UFState V) (v : V) : UFState V × V :=
  rf.ufFindAux (rf.depth v) st v

private theorem ufFindAux_spec (rf : RootedForest F) [DecidableEq V] :
    ∀ (fuel : ℕ) (st : UFState V) (v : V),
      rf.UFInv st → rf.depth v ≤ fuel →
      let (st', r) := rf.ufFindAux fuel st v
      rf.UFInv st' ∧
      rf.UnlinkedAnc st.linked r v ∧
      st'.parent v = r ∧
      st'.parent r = r ∧
      st'.linked = st.linked ∧
      st'.treeSize = st.treeSize ∧
      st'.opCount = st.opCount + 1 ∧
      st'.unionCount = st.unionCount ∧
      (∀ x, rf.depth v < rf.depth x → st'.parent x = st.parent x ∧ st'.size x = st.size x) ∧
      (∀ x u, st.parent x = u → u ∉ st.linked → st'.parent x = u) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st v hinv hfuel
    have hd0 : rf.depth v = 0 := Nat.eq_zero_of_le_zero hfuel
    have hnotlink : v ∉ st.linked := fun hmem ↦ by
      have := hinv.linked_depth_lt v hmem; omega
    have hpv : st.parent v = v := hinv.unlinked_self v hnotlink
    dsimp only [ufFindAux]
    refine ⟨?_, ?_, hpv, hpv, rfl, rfl, rfl, rfl, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ h _ ↦ h⟩
    · exact ⟨hinv.linked_nonroot, hinv.parent_anc, hinv.unlinked_self, hinv.linked_depth_lt,
        hinv.between_linked, hinv.size_eq, hinv.cache_eq, hinv.unionCount_eq⟩
    · exact ⟨rf.isAncestor_refl v, hnotlink,
        fun z h1 h2 hne ↦ absurd (rf.isAncestor_antisymm h1 h2).symm hne⟩
  | succ fuel ih =>
    intro st v hinv hfuel
    dsimp only [ufFindAux]
    split_ifs with hpv
    · have hnotlink : v ∉ st.linked := fun hmem ↦ by
        have := hinv.linked_depth_lt v hmem
        rw [hpv] at this
        exact Nat.lt_irrefl _ this
      refine ⟨?_, ?_, hpv, hpv, rfl, rfl, rfl, rfl, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ h _ ↦ h⟩
      · exact ⟨hinv.linked_nonroot, hinv.parent_anc, hinv.unlinked_self, hinv.linked_depth_lt,
          hinv.between_linked, hinv.size_eq, hinv.cache_eq, hinv.unionCount_eq⟩
      · exact ⟨rf.isAncestor_refl v, hnotlink,
          fun z h1 h2 hne ↦ absurd (rf.isAncestor_antisymm h1 h2).symm hne⟩
    · have hv_link : v ∈ st.linked := by
        by_contra hnl
        exact hpv (hinv.unlinked_self v hnl)
      let p := st.parent v
      have hdp : rf.depth p < rf.depth v := hinv.linked_depth_lt v hv_link
      have hrec := ih st p hinv (by omega)
      rcases hfind : rf.ufFindAux fuel st p with ⟨st₁, r⟩
      rw [hfind] at hrec
      obtain ⟨hinv₁, hanc_p, hp₁_p, hp₁_r, hlink₁, hcache₁, hop₁, hunion₁, hpres₁, hroot₁⟩ := hrec
      have hv_pres := hpres₁ v hdp
      have hrv : rf.IsAncestor r v := rf.isAncestor_trans hanc_p.1 (hinv.parent_anc v)
      have hr_anc : rf.UnlinkedAnc st.linked r v :=
        UnlinkedAnc.of_all_linked rf hanc_p (hinv.parent_anc v) (hinv.between_linked v)
      have hdr_lt : rf.depth r < rf.depth v := lt_of_le_of_lt hanc_p.1.depth_le hdp
      have hrv_ne : r ≠ v := fun h ↦ by subst h; exact Nat.lt_irrefl _ hdr_lt
      let st₂ : UFState V :=
        { st₁ with
          parent := Function.update st₁.parent v r
          size := Function.update st₁.size v (st₁.size v + st₁.size p) }
      have hinv₂ : rf.UFInv st₂ := by
        refine ⟨hinv₁.linked_nonroot, ?_, ?_, ?_, ?_, ?_, hinv₁.cache_eq, hinv₁.unionCount_eq⟩
        · intro x
          by_cases hxv : x = v
          · rw [hxv]; simpa [st₂] using hrv
          · simpa [st₂, hxv] using hinv₁.parent_anc x
        · intro x hx
          have hxv : x ≠ v := fun h ↦ hx (hlink₁.symm ▸ h ▸ hv_link)
          simpa [st₂, hxv] using hinv₁.unlinked_self x hx
        · intro x hx
          by_cases hxv : x = v
          · rw [hxv]; simpa [st₂] using hdr_lt
          · simpa [st₂, hxv] using hinv₁.linked_depth_lt x hx
        · intro x z h1 h2 hne
          by_cases hxv : x = v
          · rw [hxv] at h1 h2 hne
            simp only [st₂, Function.update_self] at h1 hne
            exact hlink₁.symm ▸ hr_anc.2.2 z h1 h2 hne
          · simp only [st₂, Function.update_of_ne hxv] at h1 hne
            exact hinv₁.between_linked x z h1 h2 hne
        · intro x
          by_cases hxv : x = v
          · rw [hxv]
            simp only [st₂, Function.update_self]
            rw [hv_pres.2, hinv.size_eq v, hinv₁.size_eq p, hp₁_p]
            exact (rf.upTreeSize_add hanc_p.1 (hinv.parent_anc v)).symm
          · simpa [st₂, hxv] using hinv₁.size_eq x
      refine ⟨hinv₂, hr_anc, by simp, by simp [hrv_ne, hp₁_r], hlink₁, hcache₁, hop₁,
        hunion₁, ?_, ?_⟩
      · intro x hdx
        have hxv : x ≠ v := fun h ↦ by rw [h] at hdx; exact Nat.lt_irrefl _ hdx
        have hxp := hpres₁ x (lt_trans hdp hdx)
        simp [hxv, hxp]
      · intro x u hxu hu_nl
        by_cases hxv : x = v
        · rw [hxv] at hxu ⊢
          have hru : r = u := by
            have hanc_u : rf.UnlinkedAnc st.linked u v :=
              ⟨hxu ▸ hinv.parent_anc v, hu_nl, fun z h1 h2 hne ↦
                hinv.between_linked v z (hxu ▸ h1) h2 (hxu ▸ hne)⟩
            exact UnlinkedAnc.unique rf hr_anc hanc_u
          simp [hru]
        · simpa [hxv] using hroot₁ x u hxu hu_nl

/-- Full specification of `ufFind`: preserves `UFInv`, compresses `v` directly to its unique lowest
unlinked ancestor `r`, leaves `linked`/`treeSize`/`unionCount` untouched, and increments `opCount`
by `1`. -/
theorem ufFind_spec (rf : RootedForest F) [DecidableEq V] (st : UFState V) (v : V)
    (hinv : rf.UFInv st) :
    let (st', r) := rf.ufFind st v
    rf.UFInv st' ∧
    rf.UnlinkedAnc st.linked r v ∧
    st'.parent v = r ∧
    st'.parent r = r ∧
    st'.linked = st.linked ∧
    st'.treeSize = st.treeSize ∧
    st'.opCount = st.opCount + 1 ∧
    st'.unionCount = st.unionCount ∧
    (∀ x u, st.parent x = u → u ∉ st.linked → st'.parent x = u) := by
  have h := rf.ufFindAux_spec (rf.depth v) st v hinv le_rfl
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- Link an unlinked non-root vertex `u` to its forest parent `rf.parent u` with edge weight `w`. -/
def ufLink (rf : RootedForest F) [DecidableEq V] (st : UFState V) (u : V) (w : ℕ) : UFState V :=
  { st with
    parent := Function.update st.parent u (rf.parent u)
    size := Function.update st.size u w
    linked := insert u st.linked
    opCount := st.opCount + 1
    unionCount := st.unionCount + 1 }

/-- Specification of `ufLink` when `u ∉ st.linked`, `rf.parent u ≠ u`, and
`w = rf.edgeSize (rf.parentEdge u hu)`. -/
theorem ufLink_spec (rf : RootedForest F) [DecidableEq V] (st : UFState V) (u : V)
    (hinv : rf.UFInv st) (hnl : u ∉ st.linked) (hu : rf.parent u ≠ u)
    {w : ℕ} (hw : w = rf.edgeSize (rf.parentEdge u hu)) :
    let st' := rf.ufLink st u w
    rf.UFInv st' ∧
    st'.linked = insert u st.linked ∧
    st'.linked.card = st.linked.card + 1 ∧
    st'.treeSize = st.treeSize ∧
    st'.opCount = st.opCount + 1 ∧
    st'.unionCount = st.unionCount + 1 := by
  let st' := rf.ufLink st u w
  have hcard : st'.linked.card = st.linked.card + 1 := Finset.card_insert_of_notMem hnl
  have hinv' : rf.UFInv st' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hinv.cache_eq, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxu | hx'
      · rw [hxu]; exact hu
      · exact hinv.linked_nonroot x hx'
    · intro x
      by_cases hxu : x = u
      · rw [hxu]; simpa [st', ufLink] using rf.isAncestor_parent u
      · simpa [st', ufLink, hxu] using hinv.parent_anc x
    · intro x hx
      have hxu : x ≠ u := fun h ↦ hx (Finset.mem_insert.mpr (Or.inl h))
      have hnlx : x ∉ st.linked := fun h ↦ hx (Finset.mem_insert_of_mem h)
      simpa [st', ufLink, hxu] using hinv.unlinked_self x hnlx
    · intro x hx
      by_cases hxu : x = u
      · rw [hxu]
        simp only [st', ufLink, Function.update_self]
        have := rf.depth_parent u hu; omega
      · have hx' : x ∈ st.linked := by
          rcases Finset.mem_insert.mp hx with h | h
          · exact absurd h hxu
          · exact h
        simpa [st', ufLink, hxu] using hinv.linked_depth_lt x hx'
    · intro x z h1 h2 hne
      by_cases hxu : x = u
      · rw [hxu] at h1 h2 hne
        simp only [st', ufLink, Function.update_self] at h1 hne
        have hd_p := rf.depth_parent u hu
        have hzu : z = u := by
          have hd_le : rf.depth z ≤ rf.depth u := h2.depth_le
          have hd_gt : rf.depth (rf.parent u) < rf.depth z := by
            refine lt_of_le_of_ne h1.depth_le ?_
            intro heq
            have h1' := h1.iterate_eq
            rw [heq, Nat.sub_self, Function.iterate_zero_apply] at h1'
            exact hne h1'
          have hdeq : rf.depth z = rf.depth u := by omega
          have h2' := h2.iterate_eq
          rw [hdeq, Nat.sub_self, Function.iterate_zero_apply] at h2'
          exact h2'.symm
        rw [hzu]
        exact Finset.mem_insert_self u st.linked
      · simp only [st', ufLink, Function.update_of_ne hxu] at h1 hne
        exact Finset.mem_insert_of_mem (hinv.between_linked x z h1 h2 hne)
    · intro x
      by_cases hxu : x = u
      · rw [hxu]
        simp only [st', ufLink, Function.update_self]
        rw [hw, rf.upTreeSize_parent hu]
      · simpa [st', ufLink, hxu] using hinv.size_eq x
    · change st.unionCount + 1 = (insert u st.linked).card
      rw [hinv.unionCount_eq, Finset.card_insert_of_notMem hnl]
  exact ⟨hinv', rfl, hcard, rfl, rfl, rfl⟩

/-! ### Repaired `traverse_to_ancestor` and `traverse` (Figure 6, `main.tex:1416-1455`) -/

/-- Shallowest (`argmin` by `distance_to_root`) of three vertices (`main.tex:1428-1430`). -/
def minDepth3 (rf : RootedForest F) (x y z : V) : V :=
  let xy := if rf.depth x ≤ rf.depth y then x else y
  if rf.depth xy ≤ rf.depth z then xy else z

/-- Repaired `traverse_to_ancestor` (`main.tex:1416-1423`): walks upward from `v` until reaching
depth `≤ depth anc`, using `ufFind` to skip already-linked edges, calling `recTraverse c₁ c₂`
*before* linking any congruence edge, and advancing to `rf.parent cur`. -/
def traverseToAncestorAux (rf : RootedForest F) [DecidableEq V]
    (recTraverse : V → V → UFState V → UFState V) :
    ℕ → V → V → UFState V → UFState V
  | 0, _, _, st => st
  | fuel + 1, v, anc, st =>
    let (st₁, cur) := rf.ufFind st v
    if hle : rf.depth cur ≤ rf.depth anc then
      st₁
    else
      have hcur : rf.parent cur ≠ cur := fun h ↦ by
        have := (rf.depth_zero_iff cur).mpr h; omega
      let e := rf.parentEdge cur hcur
      let (st₂, w) : UFState V × ℕ :=
        match F.just e with
        | .eq => (st₁, 1)
        | .cong c₁ c₂ =>
          let stRec := recTraverse c₁ c₂ st₁
          (stRec, (stRec.treeSize (c₁, c₂)).getD 0)
      let st₃ := if cur ∈ st₂.linked then st₂ else rf.ufLink st₂ cur w
      rf.traverseToAncestorAux recTraverse fuel (rf.parent cur) anc st₃

/-- Single level of repaired Figure 6 `traverse` (`main.tex:1425-1448`), parameterized by the
recursive handler `recTraverse` used on lower-rank congruence edges. -/
def traverseBody (rf : RootedForest F) [DecidableEq V]
    (recTraverse : V → V → UFState V → UFState V) (a b : V) (st : UFState V) : UFState V :=
  let (st₁, ra) := rf.ufFind st a
  let (st₂, rb) := rf.ufFind st₁ b
  let l := rf.lca a b
  let anc := rf.minDepth3 l ra rb
  let (st₃, ranc) := rf.ufFind st₂ anc
  let st₄ := rf.traverseToAncestorAux recTraverse (rf.depth a + 1) a ranc st₃
  let st₅ := rf.traverseToAncestorAux recTraverse (rf.depth b + 1) b ranc st₄
  let (st₆, _) := rf.ufFind st₅ a
  let (st₇, _) := rf.ufFind st₆ b
  let (st₈, _) := rf.ufFind st₇ l
  let est := st₈.size a + st₈.size b - 2 * st₈.size l
  { st₈ with treeSize := Function.update st₈.treeSize (a, b) (some est) }

/-- Repaired Figure 6 `traverse` stratified by congruence dependency rank `rank`. -/
def traverseAt (rf : RootedForest F) [DecidableEq V] :
    ℕ → V → V → UFState V → UFState V
  | 0, a, b, st => rf.traverseBody (fun _ _ s ↦ s) a b st
  | rank + 1, a, b, st => rf.traverseBody (rf.traverseAt rank) a b st

/-- Top-level repaired Figure 6 `traverse(a, b)` using the exact acyclic rank `rf.pairRank a b`. -/
noncomputable def traverse (rf : RootedForest F) [DecidableEq V]
    (a b : V) (st : UFState V) : UFState V :=
  rf.traverseAt (rf.pairRank a b) a b st

/-- Run repaired Figure 6 `traverse` over a list of vertex pairs (`main.tex:1453-1454`). -/
noncomputable def estimatePairs (rf : RootedForest F) [DecidableEq V] :
    List (V × V) → UFState V → UFState V
  | [], st => st
  | (a, b) :: rest, st => rf.estimatePairs rest (rf.traverse a b st)

/-- Estimate tree sizes for all congruence edges using the rooted spanning forest `rf`
(`main.tex:1449-1454`). -/
noncomputable def estimateAll (rf : RootedForest F) [DecidableEq V]
    (pairs : List (V × V)) : UFState V :=
  rf.estimatePairs pairs (initUFState V)

/-! ### Exact Correctness and Operation-Count Conservation of Repaired Figure 6 -/

/-- Specification of `traverseToAncestorAux` given a valid recursive `recTraverse` handler on
strictly lower congruence rank edges. -/
private theorem traverseToAncestorAux_spec (rf : RootedForest F) [DecidableEq V]
    (recTraverse : V → V → UFState V → UFState V)
    (bound : ℕ)
    (hrec_spec : ∀ c₁ c₂ (st : UFState V),
      rf.root c₁ = rf.root c₂ → rf.pairRank c₁ c₂ < bound → rf.UFInv st →
      let st' := recTraverse c₁ c₂ st
      rf.UFInv st' ∧
      st.linked ⊆ st'.linked ∧
      (∀ x ∈ st'.linked, x ∉ st.linked →
        ∃ hx : rf.parent x ≠ x, rf.edgeRank (rf.parentEdge x hx) ≤ rf.pairRank c₁ c₂) ∧
      (∀ p n, st.treeSize p = some n → st'.treeSize p = some n) ∧
      st'.treeSize (c₁, c₂) = some (rf.treeSize c₁ c₂) ∧
      st'.opCount ≤ st.opCount + 8 + 10 * (st'.linked.card - st.linked.card)) :
    ∀ (fuel : ℕ) (v l anc : V) (st : UFState V),
      rf.UFInv st →
      rf.depth v < fuel →
      rf.IsAncestor l v →
      rf.IsAncestor anc l →
      (∀ x, rf.IsAncestor anc x → rf.IsAncestor x l → x ≠ anc → x ∈ st.linked) →
      (∀ e ∈ rf.upEdges v l, rf.edgeRank e ≤ bound) →
      let st' := rf.traverseToAncestorAux recTraverse fuel v anc st
      rf.UFInv st' ∧
      st.linked ⊆ st'.linked ∧
      (∀ x ∈ st'.linked, x ∉ st.linked →
        ∃ hx : rf.parent x ≠ x, rf.edgeRank (rf.parentEdge x hx) ≤ bound) ∧
      (∀ p n, st.treeSize p = some n → st'.treeSize p = some n) ∧
      (∀ z, rf.IsAncestor l z → rf.IsAncestor z v → z ≠ l → z ∈ st'.linked) ∧
      st'.opCount ≤ st.opCount + 1 + 10 * (st'.linked.card - st.linked.card) := by
  intro fuel
  induction fuel with
  | zero => intro v _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro v l anc st hinv hlt hlv hancl hbet_al hrank
    dsimp only [traverseToAncestorAux]
    have hf := rf.ufFind_spec st v hinv
    rcases hfind : rf.ufFind st v with ⟨st₁, cur⟩
    rw [hfind] at hf
    obtain ⟨hinv₁, hanc_cur, _, _, hlink₁, hcache₁, hop₁, _, _⟩ := hf
    by_cases hle : rf.depth cur ≤ rf.depth anc
    · simp only [hle, ↓reduceDIte]
      have hcur_anc : rf.IsAncestor cur anc :=
        rf.isAncestor_of_isAncestor_of_depth_le hanc_cur.1 (rf.isAncestor_trans hancl hlv) hle
      refine ⟨hinv₁, hlink₁.symm.subset, fun x hx hnl ↦ absurd (hlink₁ ▸ hx) hnl,
        fun p n hp ↦ hcache₁.symm ▸ hp, fun z hlz hzv hzl ↦ ?_, by rw [hop₁, hlink₁]; omega⟩
      have hcur_l : rf.IsAncestor cur l := rf.isAncestor_trans hcur_anc hancl
      have hcur_z : rf.IsAncestor cur z := rf.isAncestor_trans hcur_l hlz
      have hz_ne_cur : z ≠ cur := fun h ↦ by
        rw [h] at hlz
        exact hzl (h.trans (rf.isAncestor_antisymm hcur_l hlz))
      exact hlink₁.symm ▸ hanc_cur.2.2 z hcur_z hzv hz_ne_cur
    · simp only [hle, ↓reduceDIte]
      have hcur_ne : rf.parent cur ≠ cur := fun h ↦ by
        have := (rf.depth_zero_iff cur).mpr h; omega
      have hcur_l : rf.IsAncestor l cur := by
        have hlt_anc : rf.depth anc < rf.depth cur := by omega
        by_contra hnot
        have hdl : rf.depth cur < rf.depth l := by
          by_contra hge
          exact hnot (rf.isAncestor_of_isAncestor_of_depth_le hlv hanc_cur.1 (by omega))
        have hanc_cur' : rf.IsAncestor anc cur :=
          rf.isAncestor_of_isAncestor_of_depth_le (rf.isAncestor_trans hancl hlv) hanc_cur.1
            (by omega)
        have hcur_l' : rf.IsAncestor cur l :=
          rf.isAncestor_of_isAncestor_of_depth_le hanc_cur.1 hlv (by omega)
        have hne_anc : cur ≠ anc := fun h ↦ by rw [h] at hlt_anc; omega
        exact hanc_cur.2.1 (hbet_al cur hanc_cur' hcur_l' hne_anc)
      have hcur_ne_l : cur ≠ l := by
        intro heq
        rw [heq] at hle hanc_cur
        have hne_anc : l ≠ anc := fun h ↦ by rw [h] at hle; omega
        exact hanc_cur.2.1 (hbet_al l hancl (rf.isAncestor_refl l) hne_anc)
      let e := rf.parentEdge cur hcur_ne
      have he_up : e ∈ rf.upEdges v l :=
        (rf.mem_upEdges_iff hlv).mpr ⟨cur, hcur_ne, hcur_l, hanc_cur.1, hcur_ne_l, rfl⟩
      have he_rank : rf.edgeRank e ≤ bound := hrank e he_up
      have hstep : ∃ (st₂ : UFState V) (w : ℕ),
          (match F.just e with
            | .eq => (st₁, 1)
            | .cong c₁ c₂ =>
              let stRec := recTraverse c₁ c₂ st₁
              (stRec, (stRec.treeSize (c₁, c₂)).getD 0)) = (st₂, w) ∧
          rf.UFInv st₂ ∧
          st₁.linked ⊆ st₂.linked ∧
          cur ∉ st₂.linked ∧
          w = rf.edgeSize e ∧
          (∀ x ∈ st₂.linked, x ∉ st₁.linked →
            ∃ hx : rf.parent x ≠ x, rf.edgeRank (rf.parentEdge x hx) ≤ bound) ∧
          (∀ p n, st₁.treeSize p = some n → st₂.treeSize p = some n) ∧
          st₂.opCount ≤ st₁.opCount + 8 + 10 * (st₂.linked.card - st₁.linked.card) := by
        cases hj : F.just e with
        | eq =>
          refine ⟨st₁, 1, rfl, hinv₁, Finset.Subset.rfl, hlink₁.symm ▸ hanc_cur.2.1,
            (rf.edgeSize_eq (rf.parentEdge_links cur hcur_ne).edge_mem hj).symm,
            fun _ hx hnl ↦ absurd hx hnl, fun _ _ hp ↦ hp, by omega⟩
        | cong c₁ c₂ =>
          have hmemF : e ∈ F.edges := (rf.parentEdge_links cur hcur_ne).edge_mem
          have hcong := rf.edgeSize_cong hmemF hj
          have hlt_pr : rf.pairRank c₁ c₂ < rf.edgeRank e := by
            have he_path : e ∈ rf.pathEdges cur (rf.parent cur) := by
              rw [rf.pathEdges_eq, List.mem_append]
              left
              have hlca_p : rf.lca cur (rf.parent cur) = rf.parent cur :=
                rf.isAncestor_antisymm
                  (rf.lca_isAncestor_right (rf.root_parent cur).symm)
                  (rf.isAncestor_lca (rf.isAncestor_parent cur) (rf.isAncestor_refl _))
              rw [hlca_p, rf.upEdges_parent hcur_ne]
              exact List.mem_singleton_self _
            rw [← rf.pairRank_parent hcur_ne]
            exact rf.pairRank_lt_of_mem_pathEdges he_path hj
          have hrec := hrec_spec c₁ c₂ st₁ hcong.1 (lt_of_lt_of_le hlt_pr he_rank) hinv₁
          obtain ⟨hinv₂, hsub₂, hnew₂, hcache₂, hts₂, hop₂⟩ := hrec
          have hcur_not2 : cur ∉ (recTraverse c₁ c₂ st₁).linked := by
            intro hmem2
            have hnot1 : cur ∉ st₁.linked := hlink₁.symm ▸ hanc_cur.2.1
            obtain ⟨hcur', hrank'⟩ := hnew₂ cur hmem2 hnot1
            have : rf.edgeRank (rf.parentEdge cur hcur') = rf.edgeRank e := rfl
            omega
          refine ⟨recTraverse c₁ c₂ st₁, ((recTraverse c₁ c₂ st₁).treeSize (c₁, c₂)).getD 0,
            rfl, hinv₂, hsub₂, hcur_not2, ?_, ?_, hcache₂, hop₂⟩
          · rw [hts₂, Option.getD_some, hcong.2]
          · intro x hx hnl
            obtain ⟨hx', hrx⟩ := hnew₂ x hx hnl
            exact ⟨hx', le_trans hrx (le_trans (le_of_lt hlt_pr) he_rank)⟩
      obtain ⟨st₂, w, hmatch, hinv₂, hsub₁₂, hcur_not2, hw_eq, hnew₁₂, hcache₁₂, hop₁₂⟩ := hstep
      have hmatch' :
          (match F.just (rf.parentEdge cur hcur_ne) with
            | .eq => (st₁, 1)
            | .cong c₁ c₂ =>
              let stRec := recTraverse c₁ c₂ st₁
              (stRec, (stRec.treeSize (c₁, c₂)).getD 0)) = (st₂, w) := hmatch
      rw [hmatch']
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcur_not2]
      have hlink_spec := rf.ufLink_spec st₂ cur hinv₂ hcur_not2 hcur_ne hw_eq
      obtain ⟨hinv₃, hlink₃, hcard₃, hcache₃, hop₃, _⟩ := hlink_spec
      let st₃ := rf.ufLink st₂ cur w
      have hl_pcur : rf.IsAncestor l (rf.parent cur) :=
        rf.isAncestor_parent_of_ne hcur_l hcur_ne_l.symm
      have hdp_cur : rf.depth (rf.parent cur) < fuel := by
        have h1 := rf.depth_parent cur hcur_ne
        have h2 := hanc_cur.1.depth_le
        omega
      have hsub_st_st3 : st.linked ⊆ st₃.linked := by
        rw [← hlink₁]; exact hsub₁₂.trans (hlink₃.symm ▸ Finset.subset_insert cur st₂.linked)
      have hbet_al3 : ∀ x, rf.IsAncestor anc x → rf.IsAncestor x l → x ≠ anc → x ∈ st₃.linked :=
        fun x h1 h2 h3 ↦ hsub_st_st3 (hbet_al x h1 h2 h3)
      have hrank_pcur : ∀ e' ∈ rf.upEdges (rf.parent cur) l, rf.edgeRank e' ≤ bound := by
        intro e' he'
        have hpcur_v : rf.IsAncestor (rf.parent cur) v :=
          rf.isAncestor_trans (rf.isAncestor_parent cur) hanc_cur.1
        have hmem_v : e' ∈ rf.upEdges v l := by
          rw [rf.upEdges_append hl_pcur hpcur_v, List.mem_append]
          exact Or.inr he'
        exact hrank e' hmem_v
      have hih := ih (rf.parent cur) l anc st₃ hinv₃ hdp_cur hl_pcur hancl hbet_al3 hrank_pcur
      obtain ⟨hinv₄, hsub₃₄, hnew₃₄, hcache₃₄, hbet₄, hop₄⟩ := hih
      refine ⟨hinv₄, hsub_st_st3.trans hsub₃₄, ?_, ?_, ?_, ?_⟩
      · intro x hx hnl
        by_cases hx3 : x ∈ st₃.linked
        · rw [hlink₃] at hx3
          rcases Finset.mem_insert.mp hx3 with hxc | hx2
          · rw [hxc]; exact ⟨hcur_ne, he_rank⟩
          · exact hnew₁₂ x hx2 (hlink₁.symm ▸ hnl)
        · exact hnew₃₄ x hx hx3
      · intro p n hp
        exact hcache₃₄ p n (hcache₃.symm ▸ hcache₁₂ p n (hcache₁.symm ▸ hp))
      · intro z hlz hzv hzl
        by_cases hdz : rf.depth z ≤ rf.depth (rf.parent cur)
        · have hz_pcur : rf.IsAncestor z (rf.parent cur) :=
            rf.isAncestor_of_isAncestor_of_depth_le hzv
              (rf.isAncestor_trans (rf.isAncestor_parent cur) hanc_cur.1) hdz
          exact hbet₄ z hlz hz_pcur hzl
        · have hd_cur := rf.depth_parent cur hcur_ne
          by_cases hzc : z = cur
          · rw [hzc]
            exact hsub₃₄ (hlink₃.symm ▸ Finset.mem_insert_self _ _)
          · have hcur_z : rf.IsAncestor cur z :=
              rf.isAncestor_of_isAncestor_of_depth_le hanc_cur.1 hzv (by omega)
            exact hsub₃₄ (hsub_st_st3 (hanc_cur.2.2 z hcur_z hzv hzc))
      · let st₄ := rf.traverseToAncestorAux recTraverse fuel (rf.parent cur) anc st₃
        change st₄.opCount ≤ st.opCount + 1 + 10 * (st₄.linked.card - st.linked.card)
        have hcard₁₂ : st.linked.card ≤ st₂.linked.card := by
          rw [← hlink₁]; exact Finset.card_le_card hsub₁₂
        have hcard₃₄ : st₃.linked.card ≤ st₄.linked.card := Finset.card_le_card hsub₃₄
        change st₃.opCount = st₂.opCount + 1 at hop₃
        change st₃.linked.card = st₂.linked.card + 1 at hcard₃
        change st₄.opCount ≤ st₃.opCount + 1 + 10 * (st₄.linked.card - st₃.linked.card) at hop₄
        rw [hlink₁] at hop₁₂
        omega

/-- Factored single-level correctness proof for `traverseBody`. -/
private theorem traverseBody_spec (rf : RootedForest F) [DecidableEq V]
    (recTraverse : V → V → UFState V → UFState V) (a b : V) (st : UFState V)
    (hroot : rf.root a = rf.root b) (hinv : rf.UFInv st)
    (hrec_spec : ∀ c₁ c₂ (s : UFState V),
      rf.root c₁ = rf.root c₂ → rf.pairRank c₁ c₂ < rf.pairRank a b → rf.UFInv s →
      let s' := recTraverse c₁ c₂ s
      rf.UFInv s' ∧
      s.linked ⊆ s'.linked ∧
      (∀ x ∈ s'.linked, x ∉ s.linked →
        ∃ hx : rf.parent x ≠ x, rf.edgeRank (rf.parentEdge x hx) ≤ rf.pairRank c₁ c₂) ∧
      (∀ p n, s.treeSize p = some n → s'.treeSize p = some n) ∧
      s'.treeSize (c₁, c₂) = some (rf.treeSize c₁ c₂) ∧
      s'.opCount ≤ s.opCount + 8 + 10 * (s'.linked.card - s.linked.card)) :
    let st' := rf.traverseBody recTraverse a b st
    rf.UFInv st' ∧
    st.linked ⊆ st'.linked ∧
    (∀ x ∈ st'.linked, x ∉ st.linked →
      ∃ hx : rf.parent x ≠ x, rf.edgeRank (rf.parentEdge x hx) ≤ rf.pairRank a b) ∧
    (∀ p n, st.treeSize p = some n → st'.treeSize p = some n) ∧
    st'.treeSize (a, b) = some (rf.treeSize a b) ∧
    st'.opCount ≤ st.opCount + 8 + 10 * (st'.linked.card - st.linked.card) := by
  dsimp only [traverseBody]
  have hf₁ := rf.ufFind_spec st a hinv
  rcases h1 : rf.ufFind st a with ⟨st₁, ra⟩; rw [h1] at hf₁
  obtain ⟨hinv₁, hanc_a, _, _, hlink₁, hcache₁, hop₁, _, _⟩ := hf₁
  have hf₂ := rf.ufFind_spec st₁ b hinv₁
  rcases h2 : rf.ufFind st₁ b with ⟨st₂, rb⟩; rw [h2] at hf₂
  obtain ⟨hinv₂, hanc_b, _, _, hlink₂, hcache₂, hop₂, _, _⟩ := hf₂
  let l := rf.lca a b
  let anc := rf.minDepth3 l ra rb
  have hf₃ := rf.ufFind_spec st₂ anc hinv₂
  rcases h3 : rf.ufFind st₂ anc with ⟨st₃, ranc⟩; rw [h3] at hf₃
  obtain ⟨hinv₃, hanc_anc, _, _, hlink₃, hcache₃, hop₃, _, _⟩ := hf₃
  have hla := rf.lca_isAncestor_left hroot
  have hlb := rf.lca_isAncestor_right hroot
  have hanc_l : rf.IsAncestor anc l ∧
      ∀ x, rf.IsAncestor anc x → rf.IsAncestor x l → x ≠ anc → x ∈ st.linked := by
    simp only [anc, minDepth3]
    split_ifs with h12 h23
    · exact ⟨rf.isAncestor_refl l, fun x h1 h2 hne ↦ absurd (rf.isAncestor_antisymm h1 h2).symm hne⟩
    · have hle : rf.depth rb ≤ rf.depth l := by omega
      have hrbl := rf.isAncestor_of_isAncestor_of_depth_le hanc_b.1 hlb hle
      exact ⟨hrbl, fun x h1 h2 hne ↦ hlink₁ ▸ hanc_b.2.2 x h1 (rf.isAncestor_trans h2 hlb) hne⟩
    · have hle : rf.depth ra ≤ rf.depth l := by omega
      have hral := rf.isAncestor_of_isAncestor_of_depth_le hanc_a.1 hla hle
      exact ⟨hral, fun x h1 h2 hne ↦ hanc_a.2.2 x h1 (rf.isAncestor_trans h2 hla) hne⟩
    · have hle : rf.depth rb ≤ rf.depth l := by omega
      have hrbl := rf.isAncestor_of_isAncestor_of_depth_le hanc_b.1 hlb hle
      exact ⟨hrbl, fun x h1 h2 hne ↦ hlink₁ ▸ hanc_b.2.2 x h1 (rf.isAncestor_trans h2 hlb) hne⟩
  have hranc_l : rf.IsAncestor ranc l := rf.isAncestor_trans hanc_anc.1 hanc_l.1
  have hbet_ranc_l : ∀ x, rf.IsAncestor ranc x → rf.IsAncestor x l → x ≠ ranc → x ∈ st₃.linked := by
    intro x hx1 hx2 hne
    rw [hlink₃, hlink₂, hlink₁]
    by_cases hd : rf.depth anc ≤ rf.depth x
    · have hax := rf.isAncestor_of_isAncestor_of_depth_le hanc_l.1 hx2 hd
      by_cases hxa : x = anc
      · rw [hxa] at hx1 hne ⊢
        exact hlink₁ ▸ hlink₂ ▸ hanc_anc.2.2 anc hx1 (rf.isAncestor_refl anc) hne
      · exact hanc_l.2 x hax hx2 hxa
    · have hxa := rf.isAncestor_of_isAncestor_of_depth_le hx2 hanc_l.1 (by omega)
      exact hlink₁ ▸ hlink₂ ▸ hanc_anc.2.2 x hx1 hxa hne
  have hrank_a : ∀ e ∈ rf.upEdges a l, rf.edgeRank e ≤ rf.pairRank a b := fun e he ↦
    rf.edgeRank_le_pairRank (by rw [rf.pathEdges_eq, List.mem_append]; exact Or.inl he)
  have hrank_b : ∀ e ∈ rf.upEdges b l, rf.edgeRank e ≤ rf.pairRank a b := fun e he ↦
    rf.edgeRank_le_pairRank (by rw [rf.pathEdges_eq, List.mem_append]; exact Or.inr he)
  have ht₄ := rf.traverseToAncestorAux_spec recTraverse (rf.pairRank a b) hrec_spec
    (rf.depth a + 1) a l ranc st₃ hinv₃ (Nat.lt_succ_self _) hla hranc_l hbet_ranc_l hrank_a
  let st₄ := rf.traverseToAncestorAux recTraverse (rf.depth a + 1) a ranc st₃
  obtain ⟨hinv₄, hsub₃₄, hnew₃₄, hcache₃₄, hbet_a, hop₄⟩ := ht₄
  have ht₅ := rf.traverseToAncestorAux_spec recTraverse (rf.pairRank a b) hrec_spec
    (rf.depth b + 1) b l ranc st₄ hinv₄ (Nat.lt_succ_self _) hlb hranc_l
    (fun x h1 h2 h3 ↦ hsub₃₄ (hbet_ranc_l x h1 h2 h3)) hrank_b
  let st₅ := rf.traverseToAncestorAux recTraverse (rf.depth b + 1) b ranc st₄
  obtain ⟨hinv₅, hsub₄₅, hnew₄₅, hcache₄₅, hbet_b, hop₅⟩ := ht₅
  have hf₆ := rf.ufFind_spec st₅ a hinv₅
  rcases h6 : rf.ufFind st₅ a with ⟨st₆, r₆⟩; rw [h6] at hf₆
  obtain ⟨hinv₆, hanc₆, hp₆_a, _, hlink₆, hcache₆, hop₆, _, _⟩ := hf₆
  have hf₇ := rf.ufFind_spec st₆ b hinv₆
  rcases h7 : rf.ufFind st₆ b with ⟨st₇, r₇⟩; rw [h7] at hf₇
  obtain ⟨hinv₇, hanc₇, hp₇_b, _, hlink₇, hcache₇, hop₇, _, hroot₇⟩ := hf₇
  have hf₈ := rf.ufFind_spec st₇ l hinv₇
  rcases h8 : rf.ufFind st₇ l with ⟨st₈, r₈⟩; rw [h8] at hf₈
  obtain ⟨hinv₈, hanc₈, hp₈_l, _, hlink₈, hcache₈, hop₈, _, hroot₈⟩ := hf₈
  have hanc₈' : rf.UnlinkedAnc st₅.linked r₈ l := by rwa [hlink₇, hlink₆] at hanc₈
  have hanc_a_st5 : rf.UnlinkedAnc st₅.linked r₈ a :=
    UnlinkedAnc.of_all_linked rf hanc₈' hla (fun z h1 h2 h3 ↦ hsub₄₅ (hbet_a z h1 h2 h3))
  have hanc_b_st5 : rf.UnlinkedAnc st₅.linked r₈ b :=
    UnlinkedAnc.of_all_linked rf hanc₈' hlb hbet_b
  have hr₆_eq : r₆ = r₈ := UnlinkedAnc.unique rf hanc₆ hanc_a_st5
  have hr₇_eq : r₇ = r₈ := UnlinkedAnc.unique rf (hlink₆ ▸ hanc₇) hanc_b_st5
  have hp₆_a' : st₆.parent a = r₈ := hp₆_a.trans hr₆_eq
  have hp₇_b' : st₇.parent b = r₈ := hp₇_b.trans hr₇_eq
  have hr₈_nl6 : r₈ ∉ st₆.linked := hlink₆.symm ▸ (hr₆_eq ▸ hanc₆.2.1)
  have hr₈_nl7 : r₈ ∉ st₇.linked := hlink₇.symm ▸ hr₈_nl6
  have hp₇_a : st₇.parent a = r₈ := hroot₇ a r₈ hp₆_a' hr₈_nl6
  have hp₈_a : st₈.parent a = r₈ := hroot₈ a r₈ hp₇_a hr₈_nl7
  have hp₈_b : st₈.parent b = r₈ := hroot₈ b r₈ hp₇_b' hr₈_nl7
  have hest_eq : st₈.size a + st₈.size b - 2 * st₈.size l = rf.treeSize a b := by
    rw [hinv₈.size_eq a, hinv₈.size_eq b, hinv₈.size_eq l, hp₈_a, hp₈_b, hp₈_l]
    rw [rf.upTreeSize_add hanc₈.1 hla, rf.upTreeSize_add hanc₈.1 hlb, rf.treeSize_eq]
    change rf.upTreeSize a l + rf.upTreeSize l r₈ + (rf.upTreeSize b l + rf.upTreeSize l r₈) -
      2 * rf.upTreeSize l r₈ = rf.upTreeSize a l + rf.upTreeSize b l
    omega
  have hlink_st3 : st₃.linked = st.linked := by rw [hlink₃, hlink₂, hlink₁]
  have hlink_st8 : st₈.linked = st₅.linked := by rw [hlink₈, hlink₇, hlink₆]
  have hsub_all : st.linked ⊆ st₈.linked := by
    rw [hlink_st8, ← hlink_st3]
    exact hsub₃₄.trans hsub₄₅
  have hcache_all : ∀ p n, st.treeSize p = some n → st₈.treeSize p = some n := fun p n hp ↦
    hcache₈.symm ▸ hcache₇.symm ▸ hcache₆.symm ▸
      hcache₄₅ p n (hcache₃₄ p n (hcache₃.symm ▸ hcache₂.symm ▸ hcache₁.symm ▸ hp))
  refine ⟨?_, hsub_all, ?_, ?_, ?_, ?_⟩
  · refine ⟨hinv₈.linked_nonroot, hinv₈.parent_anc, hinv₈.unlinked_self, hinv₈.linked_depth_lt,
      hinv₈.between_linked, hinv₈.size_eq, ?_, hinv₈.unionCount_eq⟩
    intro x y n hxy
    by_cases hpair : (x, y) = (a, b)
    · injection hpair with hx hy; subst hx; subst hy
      simp only [Function.update_self, Option.some.injEq] at hxy
      exact ⟨hroot, hxy.symm.trans hest_eq⟩
    · simp only [Function.update_of_ne hpair] at hxy
      exact hinv₈.cache_eq x y n hxy
  · intro x hx hnl
    rw [hlink_st8] at hx
    by_cases hx4 : x ∈ st₄.linked
    · exact hnew₃₄ x hx4 (hlink_st3.symm ▸ hnl)
    · exact hnew₄₅ x hx hx4
  · intro p n hp
    by_cases hpair : p = (a, b)
    · subst hpair
      have hprev := hinv.cache_eq a b n hp
      simp only [Function.update_self, Option.some.injEq]
      exact hest_eq.trans hprev.2.symm
    · simp [Function.update_of_ne hpair, hcache_all p n hp]
  · simp only [Function.update_self, Option.some.injEq]
    exact hest_eq
  · change st₈.opCount ≤ st.opCount + 8 + 10 * (st₈.linked.card - st.linked.card)
    have hc34 : st₃.linked.card ≤ st₄.linked.card := Finset.card_le_card hsub₃₄
    have hc45 : st₄.linked.card ≤ st₅.linked.card := Finset.card_le_card hsub₄₅
    change st₄.opCount ≤ st₃.opCount + 1 + 10 * (st₄.linked.card - st₃.linked.card) at hop₄
    change st₅.opCount ≤ st₄.opCount + 1 + 10 * (st₅.linked.card - st₄.linked.card) at hop₅
    rw [hlink_st8, ← hlink_st3]
    omega

/-- Inductive specification of `traverseAt rank`. -/
private theorem traverseAt_spec (rf : RootedForest F) [DecidableEq V] :
    ∀ (rank : ℕ) (a b : V) (st : UFState V),
      rf.root a = rf.root b → rf.pairRank a b ≤ rank → rf.UFInv st →
      let st' := rf.traverseAt rank a b st
      rf.UFInv st' ∧
      st.linked ⊆ st'.linked ∧
      (∀ x ∈ st'.linked, x ∉ st.linked →
        ∃ hx : rf.parent x ≠ x, rf.edgeRank (rf.parentEdge x hx) ≤ rf.pairRank a b) ∧
      (∀ p n, st.treeSize p = some n → st'.treeSize p = some n) ∧
      st'.treeSize (a, b) = some (rf.treeSize a b) ∧
      st'.opCount ≤ st.opCount + 8 + 10 * (st'.linked.card - st.linked.card) := by
  intro rank
  induction rank with
  | zero =>
    intro a b st hroot hpr hinv
    exact rf.traverseBody_spec (fun _ _ s ↦ s) a b st hroot hinv
      (fun _ _ _ _ hlt _ ↦ by omega)
  | succ rank ih =>
    intro a b st hroot hpr hinv
    exact rf.traverseBody_spec (rf.traverseAt rank) a b st hroot hinv
      (fun c₁ c₂ s hr hlt hs ↦ ih c₁ c₂ s hr (by omega) hs)

/-- **Correctness of repaired Figure 6 `traverse`** (`main.tex:1425-1455`): given any state
satisfying `UFInv` and any same-tree pair `(a, b)`, `rf.traverse a b st` preserves `UFInv`, caches
the exact forest proof tree size `rf.treeSize a b`, never drops prior cache entries, and executes at
most `8 + 10 * Δlinked` union-find operations. -/
theorem traverse_correct (rf : RootedForest F) [DecidableEq V] (a b : V) (st : UFState V)
    (hroot : rf.root a = rf.root b) (hinv : rf.UFInv st) :
    let st' := rf.traverse a b st
    rf.UFInv st' ∧
    st.linked ⊆ st'.linked ∧
    (∀ p n, st.treeSize p = some n → st'.treeSize p = some n) ∧
    st'.treeSize (a, b) = some (rf.treeSize a b) ∧
    st'.opCount ≤ st.opCount + 8 + 10 * (st'.linked.card - st.linked.card) := by
  have h := rf.traverseAt_spec (rf.pairRank a b) a b st hroot le_rfl hinv
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Every linked vertex in a valid `UFInv` state corresponds injectively to a distinct edge of `F`,
so `st.linked.card ≤ F.edges.card`. -/
theorem linked_card_le_edges_card (rf : RootedForest F) [DecidableEq V] {st : UFState V}
    (hinv : rf.UFInv st) : st.linked.card ≤ F.edges.card := by
  have hcard : st.linked.attach.card ≤ F.edges.card := by
    refine Finset.card_le_card_of_injOn
      (fun x : { v // v ∈ st.linked } ↦ rf.parentEdge x.1 (hinv.linked_nonroot x.1 x.2))
      (fun x _ ↦ (rf.parentEdge_links x.1 (hinv.linked_nonroot x.1 x.2)).edge_mem) ?_
    intro x _ y _ hxy
    exact Subtype.ext (rf.parentEdge_injective x.1 y.1 _ _ hxy)
  simpa [Finset.card_attach] using hcard

/-- **Correctness and operation-count bound of repaired Figure 6 `estimateAll`**
(`main.tex:1449-1455, 1490-1497`): running `traverse` on all same-tree pairs `pairs` computes exact
`rf.treeSize a b` (`= F.minTreeSize a b`) for every `(a, b) ∈ pairs`, links every forest edge at
most once (`unionCount ≤ F.edges.card`), and performs at most `8 * pairs.length + 10 * F.edges.card`
union-find operations total. -/
theorem estimateAll_correct (rf : RootedForest F) [DecidableEq V] (pairs : List (V × V))
    (hroots : ∀ ab ∈ pairs, rf.root ab.1 = rf.root ab.2) :
    let stFinal := rf.estimateAll pairs
    rf.UFInv stFinal ∧
    (∀ ab ∈ pairs, stFinal.treeSize ab = some (rf.treeSize ab.1 ab.2) ∧
      (rf.treeSize ab.1 ab.2 : ℕ∞) = F.minTreeSize ab.1 ab.2) ∧
    stFinal.unionCount ≤ F.edges.card ∧
    stFinal.opCount ≤ 8 * pairs.length + 10 * F.edges.card := by
  have hgen : ∀ (L : List (V × V)) (st : UFState V),
      rf.UFInv st →
      (∀ ab ∈ L, rf.root ab.1 = rf.root ab.2) →
      let st' := rf.estimatePairs L st
      rf.UFInv st' ∧
      st.linked ⊆ st'.linked ∧
      (∀ p n, st.treeSize p = some n → st'.treeSize p = some n) ∧
      (∀ ab ∈ L, st'.treeSize ab = some (rf.treeSize ab.1 ab.2)) ∧
      st'.opCount ≤ st.opCount + 8 * L.length + 10 * (st'.linked.card - st.linked.card) := by
    intro L
    induction L with
    | nil =>
      intro st hinv _
      refine ⟨hinv, Finset.Subset.rfl, fun _ _ h ↦ h, ?_, by simp [estimatePairs]⟩
      intro _ h; cases h
    | cons ab rest ih =>
      intro st hinv hL
      have hab : rf.root ab.1 = rf.root ab.2 := hL ab (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, rf.root x.1 = rf.root x.2 :=
        fun x hx ↦ hL x (List.mem_cons_of_mem ab hx)
      have ht := rf.traverse_correct ab.1 ab.2 st hab hinv
      obtain ⟨hinv₁, hsub₁, hcache₁, hts₁, hop₁⟩ := ht
      have hih := ih (rf.traverse ab.1 ab.2 st) hinv₁ hrest
      obtain ⟨hinv₂, hsub₂, hcache₂, hts₂, hop₂⟩ := hih
      refine ⟨hinv₂, hsub₁.trans hsub₂, fun p n hp ↦ hcache₂ p n (hcache₁ p n hp), ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with hx_eq | hxr
        · rw [hx_eq]
          exact hcache₂ ab (rf.treeSize ab.1 ab.2) hts₁
        · exact hts₂ x hxr
      · have hc1 : st.linked.card ≤ (rf.traverse ab.1 ab.2 st).linked.card :=
          Finset.card_le_card hsub₁
        have hc2 : (rf.traverse ab.1 ab.2 st).linked.card ≤
            (rf.estimatePairs rest (rf.traverse ab.1 ab.2 st)).linked.card :=
          Finset.card_le_card hsub₂
        simp only [estimatePairs, List.length_cons]
        omega
  have hfinal := hgen pairs (initUFState V) rf.ufInv_init hroots
  obtain ⟨hinvF, _, _, htsF, hopF⟩ := hfinal
  have hcardF : (rf.estimateAll pairs).linked.card ≤ F.edges.card :=
    rf.linked_card_le_edges_card hinvF
  refine ⟨hinvF, fun ab hab ↦ ⟨htsF ab hab, rf.treeSize_eq_minTreeSize (hroots ab hab)⟩, ?_, ?_⟩
  · unfold estimateAll
    rw [hinvF.unionCount_eq]
    exact hcardF
  · change (rf.estimateAll pairs).opCount ≤
      0 + 8 * pairs.length + 10 * ((rf.estimateAll pairs).linked.card - 0) at hopF
    omega

end RootedForest

/-! ### Verified `O(n log n)` and `O(m α(n))` Bridges via `CslibFrontier` Union-Find -/

/-- **Asymptotic `O(n log n)` bound for Figure 6 estimation** (`main.tex:1498-1508`): executing any
`m`-operation union-find client on `n` vertices via `Cslib.DataStructure.DisjointSet.UnionFind`
completes in at most `m * (2 * Nat.log 2 n + 3)` steps; when `m ≤ 8 * |C| + 10 * n` and
`|C| ≤ K * n` (e.g. `K = 10` in `main.tex:1509-1511`), total work is at most
`(8 * K + 10) * n * (2 * Nat.log 2 n + 3) = O(n log n)`. -/
theorem unionFind_nlogn_bound {n c K : ℕ} {β : Type}
    (client : (Cslib.DataStructure.DisjointSet.spec n).Client β)
    (hm : ((Cslib.DataStructure.DisjointSet.spec n).clientHistory
      (Cslib.DataStructure.DisjointSet.Partition.discrete n) client).length ≤ 8 * c + 10 * n)
    (hc : c ≤ K * n) :
    Cslib.DataStructure.total id
      (Cslib.DataStructure.DisjointSet.UnionFind.run
        (Cslib.DataStructure.DisjointSet.UnionFind.init n) client).traces ≤
      (8 * K + 10) * n * (2 * Nat.log 2 n + 3) := by
  have hcorr := Cslib.DataStructure.DisjointSet.UnionFind.run_correct client
    (Cslib.DataStructure.DisjointSet.UnionFind.rep_init n)
  have h1 := hcorr.2.2.2
  have h2 : ((Cslib.DataStructure.DisjointSet.spec n).clientHistory
      (Cslib.DataStructure.DisjointSet.Partition.discrete n) client).length ≤ (8 * K + 10) * n := by
    have : 8 * c ≤ 8 * (K * n) := Nat.mul_le_mul_left 8 hc
    nlinarith
  exact h1.trans (Nat.mul_le_mul_right _ h2)

/-- **Sharper inverse-Ackermann `O(m α(n))` bound** via
`Cslib.DataStructure.DisjointSet.UnionFind.tarjan_run_correct`: any `m`-operation union-find
client on `n` vertices completes in at most `m * (5 * Nat.inverseAckermann n + 2)` steps. -/
theorem unionFind_tarjan_alpha_bound {n c K : ℕ} {β : Type}
    (client : (Cslib.DataStructure.DisjointSet.spec n).Client β)
    (hm : ((Cslib.DataStructure.DisjointSet.spec n).clientHistory
      (Cslib.DataStructure.DisjointSet.Partition.discrete n) client).length ≤ 8 * c + 10 * n)
    (hc : c ≤ K * n) :
    Cslib.DataStructure.total id
      (Cslib.DataStructure.DisjointSet.UnionFind.run
        (Cslib.DataStructure.DisjointSet.UnionFind.init n) client).traces ≤
      (8 * K + 10) * n * (5 * Nat.inverseAckermann n + 2) := by
  have hcorr := Cslib.DataStructure.DisjointSet.UnionFind.tarjan_run_correct client
  have h1 := hcorr.2.2.2
  have h2 : ((Cslib.DataStructure.DisjointSet.spec n).clientHistory
      (Cslib.DataStructure.DisjointSet.Partition.discrete n) client).length ≤ (8 * K + 10) * n := by
    have : 8 * c ≤ 8 * (K * n) := Nat.mul_le_mul_left 8 hc
    nlinarith
  exact h1.trans (Nat.mul_le_mul_right _ h2)

/-! ### End-to-End Integration: Figure 6 Forest Estimates Feeding Figure 5 Greedy -/

/-- **End-to-end soundness of Greedy + Figure 6 Forest Estimation** (Section 5,
`main.tex:1267-1511`): given a valid c-graph `G`, a rooted spanning forest `rf` of a sub-c-graph
`F` preserving connectivity, and the exact estimates computed by `rf.estimateAll`, running Figure 5
`greedy` with shortest paths under the estimated weights (and fallback proofs from `F`) produces a
valid acyclic `ProofTree G s t` and valid sub-c-graph of `G` in at most `fuel + 1` shortest-path
queries. -/
theorem greedy_with_forestEstimates_sound {V : Type u} {E : Type v}
    [DecidableEq V] [DecidableEq E] {G F : CGraph V E}
    (hvalid : G.IsValidCGraph) (hsub : F.IsSubCGraph G) (rf : RootedForest F)
    (hconn : ∀ a b, G.EConnected a b → F.EConnected a b)
    (pairs : List (V × V))
    (hpairs : ∀ e ∈ G.congEdges, ∀ c₁ c₂, G.just e = .cong c₁ c₂ → (c₁, c₂) ∈ pairs)
    (hpairs_ec : ∀ ab ∈ pairs, G.EConnected ab.1 ab.2)
    (sp : (a b : V) → Option (CWalk G a b))
    (hsp : ∀ a b, G.EConnected a b → ∃ w, sp a b = some w)
    (unopt : (a b : V) → Option (ProofTree G a b))
    (hunopt : ∀ a b, G.EConnected a b → ∃ p, unopt a b = some p)
    {s t : V} (hst : G.EConnected s t) (fuel : ℕ) :
    let stEst := rf.estimateAll pairs
    let res := greedy G sp unopt s t fuel
    (∀ e ∈ G.congEdges, ∀ c₁ c₂, G.just e = .cong c₁ c₂ →
      stEst.treeSize (c₁, c₂) = some (rf.treeSize c₁ c₂) ∧
      G.minTreeSize c₁ c₂ ≤ (rf.treeSize c₁ c₂ : ℕ∞)) ∧
    res.steps ≤ fuel + 1 ∧
    ∃ p : ProofTree G s t, p.IsAcyclic ∧
      p.usedEdges ⊆ res.usedEdges ∧
      (G.withEdges res.usedEdges).EConnected s t ∧
      (G.withEdges p.usedEdges).IsSubCGraph G := by
  intro stEst res
  have hroots : ∀ ab ∈ pairs, rf.root ab.1 = rf.root ab.2 := fun ab hab ↦
    (rf.eConnected_iff_root_eq ab.1 ab.2).mp (hconn ab.1 ab.2 (hpairs_ec ab hab))
  have hest := rf.estimateAll_correct pairs hroots
  have hsound := greedy_sound hvalid sp hsp unopt hunopt hst fuel
  refine ⟨fun e he c₁ c₂ hj ↦ ?_, greedy_steps_le G sp unopt s t fuel, ?_⟩
  · have hmem := hpairs e he c₁ c₂ hj
    obtain ⟨hcache, hminF⟩ := hest.2.1 (c₁, c₂) hmem
    refine ⟨hcache, ?_⟩
    rw [hminF, CGraph.le_minTreeSize_iff]
    intro q
    simpa [ProofTree.treeSize_map] using G.minTreeSize_le (q.map hsub.edgeSubset)
  · obtain ⟨p, ha, hsub_p, hec_res, hsub_G, _⟩ := hsound
    exact ⟨p, ha, hsub_p, hec_res, hsub_G⟩

end Papers.arxiv_2209_03398
