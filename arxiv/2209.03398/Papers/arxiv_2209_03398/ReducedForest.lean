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

public import Papers.arxiv_2209_03398.Greedy
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import CslibFrontier.DataStructure.DisjointSet.UnionFind

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Reduced Spanning Forests, Lowest Common Ancestors, and Exact Forest Tree Size

This module formalizes the combinatorial foundations of Section 5.2 (`main.tex:1358-1405,
1473-1489`) of Flatt et al., *Small Proofs from Congruence Closure* (`arXiv:2209.03398`).

## Main definitions

* `Papers.arxiv_2209_03398.RootedForest`: a rooted valid reduced c-graph `(G_t, j)` with one
  tree per connected component (`main.tex:1363-1365, 1394`).
* `Papers.arxiv_2209_03398.RootedForest.root`, `IsAncestor`, and `lca`: tree root, ancestor
  relation, and lowest common ancestor (`main.tex:1395-1402`).
* `Papers.arxiv_2209_03398.RootedForest.upEdges`, `pathEdges`, `edgeSize`, `upTreeSize`,
  `rootSize`, and `treeSize`: exact unique forest proof paths and tree sizes (`main.tex:1371-1402`).
* `Papers.arxiv_2209_03398.RootedForest.edgeRank` and `pairRank`: well-founded congruence
  dependency rank certifying termination of recursive LCA tree-size estimation
  (`main.tex:1487-1488`).

## Main results

* `Papers.arxiv_2209_03398.RootedForest.isAcyclic`: the underlying simple graph of every
  `RootedForest` is acyclic (`Mathlib.Combinatorics.SimpleGraph.IsAcyclic`).
* `Papers.arxiv_2209_03398.RootedForest.treeSize_eq_minTreeSize`: exact uniqueness of forest
  proof tree size (`main.tex:1371-1373`).
* `Papers.arxiv_2209_03398.RootedForest.treeSize_eq_rootSize_sub`: the exact LCA subtraction
  formula `size[a] + size[b] - 2 * size[lca(a, b)]` (`main.tex:1395-1402`).
* `Papers.arxiv_2209_03398.RootedForest.pairRank_lt_of_mem_pathEdges`: every congruence edge on
  the unique path between `a` and `b` has strictly smaller `pairRank` for its justification pair
  (`main.tex:1487-1488`).
* `Papers.arxiv_2209_03398.spanningForest_reduces_cgraph`: bridge to
  `Cslib.DataStructure.DisjointSet.spanningForestEdges` and `UnionFind.run_correct` formalizing
  reduced forest construction by omitting redundant unions (`main.tex:1366-1368`).
-/

public section

namespace Papers.arxiv_2209_03398

universe u v

/-! ### Rooted Reduced Spanning Forest (`main.tex:1363-1365, 1394`) -/

/-- A rooted valid reduced c-graph `(G_t, j)` (`main.tex:1363-1365, 1394`): a valid c-graph whose
edges are in bijection with non-root vertex-to-parent pointers of an arbitrarily rooted forest
(one tree per connected component). -/
@[ext]
structure RootedForest {V : Type u} {E : Type v} [DecidableEq E] (F : CGraph V E) where
  /-- Every congruence edge in `F` is valid (e-connected after deleting itself). -/
  valid : F.IsValidCGraph
  /-- Parent pointer in the rooted forest (`parent r = r` at component roots). -/
  parent : V → V
  /-- Distance (number of edges) from each vertex to the root of its tree (`main.tex:1465-1466`).
  -/
  depth : V → ℕ
  /-- A vertex has depth `0` iff it is a tree root. -/
  depth_zero_iff : ∀ v, depth v = 0 ↔ parent v = v
  /-- Every non-root vertex has depth `depth (parent v) + 1`. -/
  depth_parent : ∀ v, parent v ≠ v → depth v = depth (parent v) + 1
  /-- The unique tree edge connecting a non-root vertex `v` to `parent v`. -/
  parentEdge : (v : V) → parent v ≠ v → E
  /-- `parentEdge v hv` links `v` and `parent v` in `F`. -/
  parentEdge_links : ∀ v (hv : parent v ≠ v), F.Links (parentEdge v hv) v (parent v)
  /-- Every edge in `F` is the parent edge of some non-root vertex (no cycles or parallel edges). -/
  edges_eq_parentEdges : ∀ e ∈ F.edges, ∃ (v : V) (hv : parent v ≠ v), e = parentEdge v hv
  /-- Distinct non-root vertices have distinct parent edges. -/
  parentEdge_injective : ∀ u v (hu : parent u ≠ u) (hv : parent v ≠ v),
    parentEdge u hu = parentEdge v hv → u = v

namespace RootedForest

variable {V : Type u} {E : Type v} [DecidableEq E] {F : CGraph V E}

omit [DecidableEq E] in
private theorem links_eq_pair {e : E} {x y a b : V}
    (h₁ : F.Links e x y) (h₂ : F.Links e a b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rcases h₁.endpoints with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases h₂.endpoints with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩
  · exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩

/-- Iterating `parent` for `k ≤ depth v` steps reduces depth by exactly `k`. -/
theorem depth_iterate_parent (rf : RootedForest F) (v : V) : ∀ {k : ℕ}, k ≤ rf.depth v →
    rf.depth (rf.parent^[k] v) + k = rf.depth v := by
  intro k
  induction k generalizing v with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hv : rf.parent v ≠ v := fun h ↦ by have := (rf.depth_zero_iff v).mpr h; omega
    have hd : rf.depth v = rf.depth (rf.parent v) + 1 := rf.depth_parent v hv
    rw [Function.iterate_succ_apply]
    have h1 := ih (rf.parent v) (by omega)
    omega

/-- Iterating `parent` at a root leaves it fixed. -/
theorem iterate_parent_of_root (rf : RootedForest F) {r : V} (hr : rf.parent r = r) (k : ℕ) :
    rf.parent^[k] r = r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hr]

/-- The root of the tree containing vertex `v`. -/
def root (rf : RootedForest F) (v : V) : V :=
  rf.parent^[rf.depth v] v

/-- `rf.root v` has depth `0`. -/
@[simp]
theorem depth_root (rf : RootedForest F) (v : V) : rf.depth (rf.root v) = 0 := by
  unfold root
  have h := rf.depth_iterate_parent v le_rfl
  omega

/-- `rf.root v` is a fixed point of `rf.parent`. -/
@[simp]
theorem parent_root (rf : RootedForest F) (v : V) : rf.parent (rf.root v) = rf.root v :=
  (rf.depth_zero_iff _).mp (rf.depth_root v)

/-- `rf.root (rf.parent v) = rf.root v`. -/
@[simp]
theorem root_parent (rf : RootedForest F) (v : V) : rf.root (rf.parent v) = rf.root v := by
  by_cases hv : rf.parent v = v
  · rw [hv]
  · have hd := rf.depth_parent v hv
    simp only [root, hd, Function.iterate_succ_apply]

/-- Iterating `parent` preserves `root`. -/
@[simp]
theorem root_iterate_parent (rf : RootedForest F) (k : ℕ) (v : V) :
    rf.root (rf.parent^[k] v) = rf.root v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, rf.root_parent]

/-- Iterating `parent` beyond `depth v` stays at `root v`. -/
theorem iterate_parent_eq_root_of_le (rf : RootedForest F) (v : V) {k : ℕ}
    (hk : rf.depth v ≤ k) : rf.parent^[k] v = rf.root v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact rf.iterate_parent_of_root (rf.parent_root v) m

/-- Ancestor relation in `rf`: `a` is an ancestor of `v` iff `depth a ≤ depth v` and walking
`depth v - depth a` parent steps from `v` reaches `a`. -/
def IsAncestor (rf : RootedForest F) (a v : V) : Prop :=
  rf.depth a ≤ rf.depth v ∧ rf.parent^[rf.depth v - rf.depth a] v = a

/-- If `a` is an ancestor of `v`, then `rf.depth a ≤ rf.depth v`. -/
theorem IsAncestor.depth_le {rf : RootedForest F} {a v : V} (h : rf.IsAncestor a v) :
    rf.depth a ≤ rf.depth v := h.1

/-- If `a` is an ancestor of `v`, iterating `parent` `depth v - depth a` times from `v` reaches
`a`. -/
theorem IsAncestor.iterate_eq {rf : RootedForest F} {a v : V} (h : rf.IsAncestor a v) :
    rf.parent^[rf.depth v - rf.depth a] v = a := h.2

/-- Characterization of `IsAncestor` via existential iteration count. -/
theorem isAncestor_iff_exists (rf : RootedForest F) (a v : V) :
    rf.IsAncestor a v ↔ ∃ k : ℕ, rf.parent^[k] v = a := by
  constructor
  · rintro ⟨_, h⟩
    exact ⟨rf.depth v - rf.depth a, h⟩
  · rintro ⟨k, rfl⟩
    by_cases hk : k ≤ rf.depth v
    · have hd := rf.depth_iterate_parent v hk
      refine ⟨by omega, ?_⟩
      have hsub : rf.depth v - rf.depth (rf.parent^[k] v) = k := by omega
      rw [hsub]
    · have hge : rf.depth v ≤ k := by omega
      rw [rf.iterate_parent_eq_root_of_le v hge]
      refine ⟨by rw [rf.depth_root]; exact Nat.zero_le _, ?_⟩
      rw [rf.depth_root, Nat.sub_zero]
      rfl

/-- `IsAncestor` is reflexive. -/
theorem isAncestor_refl (rf : RootedForest F) (v : V) : rf.IsAncestor v v :=
  ⟨le_rfl, by simp⟩

/-- `rf.parent v` is an ancestor of `v`. -/
theorem isAncestor_parent (rf : RootedForest F) (v : V) : rf.IsAncestor (rf.parent v) v :=
  (rf.isAncestor_iff_exists _ _).mpr ⟨1, by simp⟩

/-- `rf.root v` is an ancestor of `v`. -/
theorem isAncestor_root (rf : RootedForest F) (v : V) : rf.IsAncestor (rf.root v) v :=
  (rf.isAncestor_iff_exists _ _).mpr ⟨rf.depth v, rfl⟩

/-- `IsAncestor` is transitive. -/
theorem isAncestor_trans (rf : RootedForest F) {a b c : V}
    (hab : rf.IsAncestor a b) (hbc : rf.IsAncestor b c) : rf.IsAncestor a c := by
  obtain ⟨k₁, rfl⟩ := (rf.isAncestor_iff_exists a b).mp hab
  obtain ⟨k₂, rfl⟩ := (rf.isAncestor_iff_exists b c).mp hbc
  exact (rf.isAncestor_iff_exists _ _).mpr ⟨k₁ + k₂, by rw [Function.iterate_add_apply]⟩

/-- `IsAncestor` is antisymmetric. -/
theorem isAncestor_antisymm (rf : RootedForest F) {a b : V}
    (hab : rf.IsAncestor a b) (hba : rf.IsAncestor b a) : a = b := by
  have hd : rf.depth a = rf.depth b := le_antisymm hab.1 hba.1
  have h := hab.2
  rw [hd, Nat.sub_self, Function.iterate_zero_apply] at h
  exact h.symm

/-- Ancestors of the same vertex are linearly ordered by depth. -/
theorem isAncestor_of_isAncestor_of_depth_le (rf : RootedForest F) {a b v : V}
    (hav : rf.IsAncestor a v) (hbv : rf.IsAncestor b v) (hd : rf.depth a ≤ rf.depth b) :
    rf.IsAncestor a b := by
  refine ⟨hd, ?_⟩
  have h1 := hav.2
  have h2 := hbv.2
  have hadd : rf.depth v - rf.depth a = (rf.depth b - rf.depth a) + (rf.depth v - rf.depth b) := by
    have := hav.1
    have := hbv.1
    omega
  rw [hadd, Function.iterate_add_apply, h2] at h1
  exact h1

/-- If `a` is an ancestor of `v`, they have the same root. -/
theorem root_eq_of_isAncestor (rf : RootedForest F) {a v : V} (h : rf.IsAncestor a v) :
    rf.root a = rf.root v := by
  obtain ⟨k, rfl⟩ := (rf.isAncestor_iff_exists a v).mp h
  exact rf.root_iterate_parent k v

/-- A non-root vertex is not an ancestor of its own parent. -/
theorem not_isAncestor_parent (rf : RootedForest F) {v : V} (hv : rf.parent v ≠ v) :
    ¬ rf.IsAncestor v (rf.parent v) := by
  intro h
  have hd := rf.depth_parent v hv
  have := h.1
  omega

/-- If `a` is a proper ancestor of `v` (`a ≠ v`), then `a` is an ancestor of `rf.parent v`. -/
theorem isAncestor_parent_of_ne (rf : RootedForest F) {a v : V}
    (h : rf.IsAncestor a v) (hne : a ≠ v) : rf.IsAncestor a (rf.parent v) := by
  have hd_lt : rf.depth a < rf.depth v := by
    refine lt_of_le_of_ne h.1 ?_
    intro heq
    have h2 := h.2
    rw [heq, Nat.sub_self, Function.iterate_zero_apply] at h2
    exact hne h2.symm
  have hv : rf.parent v ≠ v := fun hp ↦ by have := (rf.depth_zero_iff v).mpr hp; omega
  have hd_p := rf.depth_parent v hv
  refine ⟨by omega, ?_⟩
  have hsub : rf.depth v - rf.depth a = (rf.depth (rf.parent v) - rf.depth a) + 1 := by omega
  have h2 := h.2
  rw [hsub, Function.iterate_succ_apply] at h2
  exact h2

/-! ### Cut Lemma and `SimpleGraph.IsAcyclic` Bridge -/

/-- **Fundamental Cut Lemma**: for any non-root vertex `w`, every edge `e' ∈ F.edges` distinct from
`rf.parentEdge w hw` connects endpoints on the same side of the subtree cut `rf.IsAncestor w`. -/
theorem cut_of_ne_parentEdge (rf : RootedForest F) {w : V} (hw : rf.parent w ≠ w)
    {e' : E} {x y : V} (hl : F.Links e' x y) (hne : e' ≠ rf.parentEdge w hw) :
    rf.IsAncestor w x ↔ rf.IsAncestor w y := by
  obtain ⟨u, hu, rfl⟩ := rf.edges_eq_parentEdges e' hl.edge_mem
  have huw : u ≠ w := fun h ↦ hne (by subst h; rfl)
  have hpair := links_eq_pair hl (rf.parentEdge_links u hu)
  have hiff : rf.IsAncestor w u ↔ rf.IsAncestor w (rf.parent u) := by
    constructor
    · intro hwu; exact rf.isAncestor_parent_of_ne hwu huw.symm
    · intro hwp; exact rf.isAncestor_trans hwp (rf.isAncestor_parent u)
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hiff
  · exact hiff.symm

/-- **Walk Cut Lemma**: if `a` and `b` lie on opposite sides of the subtree cut of `w`, then every
c-graph walk `q : CWalk F a b` must traverse `rf.parentEdge w hw`. -/
theorem mem_edgeList_of_cut (rf : RootedForest F) {w : V} (hw : rf.parent w ≠ w) {a b : V}
    (hsep : ¬ (rf.IsAncestor w a ↔ rf.IsAncestor w b)) (q : CWalk F a b) :
    rf.parentEdge w hw ∈ q.edgeList := by
  induction q with
  | nil u => exact absurd Iff.rfl hsep
  | cons e hl rest ih =>
    by_cases he : e = rf.parentEdge w hw
    · subst he; simp
    · simp only [CWalk.edgeList_cons, List.mem_cons]
      right
      have hsame := rf.cut_of_ne_parentEdge hw hl he
      exact ih (fun h ↦ hsep (hsame.trans h))

/-- Every edge in `F` connects endpoints with the same tree root. -/
theorem root_eq_of_links (rf : RootedForest F) {e : E} {x y : V} (hl : F.Links e x y) :
    rf.root x = rf.root y := by
  obtain ⟨u, hu, rfl⟩ := rf.edges_eq_parentEdges e hl.edge_mem
  rcases links_eq_pair hl (rf.parentEdge_links u hu) with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hx, hy, rf.root_parent]
  · rw [hx, hy, rf.root_parent]

/-- Two vertices are e-connected in `F` iff they share the same tree root. -/
theorem eConnected_iff_root_eq (rf : RootedForest F) (a b : V) :
    F.EConnected a b ↔ rf.root a = rf.root b := by
  constructor
  · intro hec
    obtain ⟨p⟩ := (CGraph.eConnected_iff_nonempty_proofTree F a b).mp hec
    clear hec
    induction p with
    | refl _ => rfl
    | eqEdge _ hl _ => exact rf.root_eq_of_links hl
    | congEdge _ hl _ _ _ => exact rf.root_eq_of_links hl
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  · intro hroot
    have hup : ∀ v : V, F.EConnected v (rf.root v) := by
      intro v
      suffices ∀ k : ℕ, k ≤ rf.depth v → F.EConnected v (rf.parent^[k] v) from
        this (rf.depth v) le_rfl
      intro k
      induction k generalizing v with
      | zero => intro _; exact F.eConnected_refl v
      | succ k ih =>
        intro hk
        have hv : rf.parent v ≠ v := fun h ↦ by have := (rf.depth_zero_iff v).mpr h; omega
        have hd := rf.depth_parent v hv
        have hstep : F.EConnected v (rf.parent v) := by
          have hl := rf.parentEdge_links v hv
          have hve := (F.isValidCGraph_iff.mp rf.valid) _ hl.edge_mem
          exact CGraph.eConnected_of_validEdge hl hve
        rw [Function.iterate_succ_apply]
        exact hstep.trans (ih (rf.parent v) (by omega))
    exact (hup a).trans (hroot.symm ▸ (hup b).symm)

/-- **Acyclicity of a reduced forest**: the underlying simple graph `F.toSimpleGraph` is acyclic
(`Mathlib.Combinatorics.SimpleGraph.IsAcyclic`). -/
theorem isAcyclic (rf : RootedForest F) : F.toSimpleGraph.IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ hadj rest =>
    obtain ⟨_, e, hl⟩ := (F.toSimpleGraph_adj).mp hadj
    obtain ⟨u, hu, rfl⟩ := rf.edges_eq_parentEdges e hl.edge_mem
    have hlu := rf.parentEdge_links u hu
    have hpair := links_eq_pair hl hlu
    have hnotmem : s(v, w) ∉ rest.edges := by
      have hnd := hc.edges_nodup
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hpres : ∀ {x y : V} (q : F.toSimpleGraph.Walk x y),
        s(v, w) ∉ q.edges → (rf.IsAncestor u x ↔ rf.IsAncestor u y) := by
      intro x y q hq
      induction q with
      | nil => exact Iff.rfl
      | @cons a b d hab r ihr =>
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hq
        obtain ⟨_, e', hl'⟩ := (F.toSimpleGraph_adj).mp hab
        have hne' : e' ≠ rf.parentEdge u hu := by
          intro heq
          subst heq
          apply hq.1
          have hpair' := links_eq_pair hl' hlu
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hpair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
          · exact Sym2.eq_swap
          · rfl
        exact (rf.cut_of_ne_parentEdge hu hl' hne').trans (ihr hq.2)
    have hsame := hpres rest hnotmem
    rcases hpair with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · rw [hv, hw] at hsame
      exact rf.not_isAncestor_parent hu (hsame.mpr (rf.isAncestor_refl u))
    · rw [hv, hw] at hsame
      exact rf.not_isAncestor_parent hu (hsame.mp (rf.isAncestor_refl u))

/-! ### Lowest Common Ancestor (`lca`, `main.tex:1395-1404`) -/

/-- Auxiliary equal-depth lockstep ancestor search for `lca`. -/
def lcaEqualDepth (rf : RootedForest F) [DecidableEq V] : ℕ → V → V → V
  | 0, a, _ => a
  | k + 1, a, b => if a = b then a else rf.lcaEqualDepth k (rf.parent a) (rf.parent b)

/-- Lowest common ancestor `lca(a, b)` of two vertices in the same tree of `rf`
(`main.tex:1401-1402`). -/
def lca (rf : RootedForest F) [DecidableEq V] (a b : V) : V :=
  let d := min (rf.depth a) (rf.depth b)
  rf.lcaEqualDepth d (rf.parent^[rf.depth a - d] a) (rf.parent^[rf.depth b - d] b)

private theorem lcaEqualDepth_spec (rf : RootedForest F) [DecidableEq V] :
    ∀ (k : ℕ) (a b : V), rf.depth a = k → rf.depth b = k → rf.root a = rf.root b →
      rf.IsAncestor (rf.lcaEqualDepth k a b) a ∧
      rf.IsAncestor (rf.lcaEqualDepth k a b) b ∧
      ∀ c, rf.IsAncestor c a → rf.IsAncestor c b → rf.IsAncestor c (rf.lcaEqualDepth k a b) := by
  intro k
  induction k with
  | zero =>
    intro a b ha hb hroot
    have hab : a = b := by
      have hra : rf.root a = a := by simp [root, ha]
      have hrb : rf.root b = b := by simp [root, hb]
      rw [← hra, ← hrb, hroot]
    subst hab
    exact ⟨rf.isAncestor_refl a, rf.isAncestor_refl a, fun _ hc _ ↦ hc⟩
  | succ k ih =>
    intro a b ha hb hroot
    simp only [lcaEqualDepth]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      exact ⟨rf.isAncestor_refl a, rf.isAncestor_refl a, fun _ hc _ ↦ hc⟩
    · simp only [hab, ↓reduceIte]
      have hpa : rf.parent a ≠ a := fun h ↦ by have := (rf.depth_zero_iff a).mpr h; omega
      have hpb : rf.parent b ≠ b := fun h ↦ by have := (rf.depth_zero_iff b).mpr h; omega
      have hda : rf.depth (rf.parent a) = k := by have := rf.depth_parent a hpa; omega
      have hdb : rf.depth (rf.parent b) = k := by have := rf.depth_parent b hpb; omega
      have hrp : rf.root (rf.parent a) = rf.root (rf.parent b) := by
        simpa [rf.root_parent] using hroot
      obtain ⟨h1, h2, h3⟩ := ih (rf.parent a) (rf.parent b) hda hdb hrp
      refine ⟨rf.isAncestor_trans h1 (rf.isAncestor_parent a),
        rf.isAncestor_trans h2 (rf.isAncestor_parent b), fun c hca hcb ↦ ?_⟩
      have hca_ne : c ≠ a := fun h ↦ by
        subst h
        have h2' := hcb.2
        rw [ha, hb, Nat.sub_self, Function.iterate_zero_apply] at h2'
        exact hab h2'.symm
      have hcb_ne : c ≠ b := fun h ↦ by
        subst h
        have h2' := hca.2
        rw [ha, hb, Nat.sub_self, Function.iterate_zero_apply] at h2'
        exact hab h2'
      exact h3 c (rf.isAncestor_parent_of_ne hca hca_ne) (rf.isAncestor_parent_of_ne hcb hcb_ne)

private theorem lca_spec (rf : RootedForest F) [DecidableEq V] {a b : V}
    (hroot : rf.root a = rf.root b) :
    rf.IsAncestor (rf.lca a b) a ∧ rf.IsAncestor (rf.lca a b) b ∧
      ∀ c, rf.IsAncestor c a → rf.IsAncestor c b → rf.IsAncestor c (rf.lca a b) := by
  let d := min (rf.depth a) (rf.depth b)
  let a' := rf.parent^[rf.depth a - d] a
  let b' := rf.parent^[rf.depth b - d] b
  have hda : rf.depth a' = d := by
    have h1 : rf.depth a' + (rf.depth a - d) = rf.depth a :=
      rf.depth_iterate_parent a (Nat.sub_le (rf.depth a) d)
    have hle : d ≤ rf.depth a := min_le_left _ _
    omega
  have hdb : rf.depth b' = d := by
    have h1 : rf.depth b' + (rf.depth b - d) = rf.depth b :=
      rf.depth_iterate_parent b (Nat.sub_le (rf.depth b) d)
    have hle : d ≤ rf.depth b := min_le_right _ _
    omega
  have hr : rf.root a' = rf.root b' := by simpa [a', b'] using hroot
  have hspec := rf.lcaEqualDepth_spec d a' b' hda hdb hr
  have ha'a : rf.IsAncestor a' a := (rf.isAncestor_iff_exists _ _).mpr ⟨_, rfl⟩
  have hb'b : rf.IsAncestor b' b := (rf.isAncestor_iff_exists _ _).mpr ⟨_, rfl⟩
  refine ⟨rf.isAncestor_trans hspec.1 ha'a, rf.isAncestor_trans hspec.2.1 hb'b, fun c hca hcb ↦ ?_⟩
  have hcd : rf.depth c ≤ d := le_min hca.1 hcb.1
  have hca' : rf.IsAncestor c a' := rf.isAncestor_of_isAncestor_of_depth_le hca ha'a (by omega)
  have hcb' : rf.IsAncestor c b' := rf.isAncestor_of_isAncestor_of_depth_le hcb hb'b (by omega)
  exact hspec.2.2 c hca' hcb'

/-- `rf.lca a b` is an ancestor of `a` whenever `rf.root a = rf.root b`. -/
theorem lca_isAncestor_left (rf : RootedForest F) [DecidableEq V] {a b : V}
    (hroot : rf.root a = rf.root b) : rf.IsAncestor (rf.lca a b) a :=
  (rf.lca_spec hroot).1

/-- `rf.lca a b` is an ancestor of `b` whenever `rf.root a = rf.root b`. -/
theorem lca_isAncestor_right (rf : RootedForest F) [DecidableEq V] {a b : V}
    (hroot : rf.root a = rf.root b) : rf.IsAncestor (rf.lca a b) b :=
  (rf.lca_spec hroot).2.1

/-- Universal property of `lca`: every common ancestor of `a` and `b` is an ancestor of
`rf.lca a b`. -/
theorem isAncestor_lca (rf : RootedForest F) [DecidableEq V] {a b c : V}
    (hca : rf.IsAncestor c a) (hcb : rf.IsAncestor c b) :
    rf.IsAncestor c (rf.lca a b) :=
  (rf.lca_spec ((rf.root_eq_of_isAncestor hca).symm.trans (rf.root_eq_of_isAncestor hcb))).2.2
    c hca hcb

/-- `lca` is symmetric on vertices in the same tree. -/
theorem lca_comm (rf : RootedForest F) [DecidableEq V] {a b : V}
    (hroot : rf.root a = rf.root b) : rf.lca a b = rf.lca b a :=
  rf.isAncestor_antisymm
    (rf.isAncestor_lca (rf.lca_isAncestor_right hroot) (rf.lca_isAncestor_left hroot))
    (rf.isAncestor_lca (rf.lca_isAncestor_right hroot.symm) (rf.lca_isAncestor_left hroot.symm))

/-- `lca a a = a`. -/
@[simp]
theorem lca_self (rf : RootedForest F) [DecidableEq V] (a : V) : rf.lca a a = a :=
  rf.isAncestor_antisymm (rf.lca_isAncestor_left rfl)
    (rf.isAncestor_lca (rf.isAncestor_refl a) (rf.isAncestor_refl a))

/-! ### Unique Forest Paths, Edge Sizes, and Exact LCA Subtraction Formula -/

/-- Exact list of up to `k` upward tree edges starting from `v` (stopping if a root is hit). -/
def upEdgesAux (rf : RootedForest F) : ℕ → V → List E
  | 0, _ => []
  | k + 1, v =>
    if hd : rf.depth v = 0 then []
    else
      have hv : rf.parent v ≠ v := fun h ↦ hd ((rf.depth_zero_iff v).mpr h)
      rf.parentEdge v hv :: rf.upEdgesAux k (rf.parent v)

/-- Additivity of `upEdgesAux` along consecutive upward segments when `j + k ≤ depth v`. -/
theorem upEdgesAux_add (rf : RootedForest F) (j k : ℕ) (v : V) (hjk : j + k ≤ rf.depth v) :
    rf.upEdgesAux (j + k) v = rf.upEdgesAux j v ++ rf.upEdgesAux k (rf.parent^[j] v) := by
  induction j generalizing v with
  | zero => simp [upEdgesAux]
  | succ j ih =>
    have hne0 : rf.depth v ≠ 0 := by omega
    have hv : rf.parent v ≠ v := fun h ↦ hne0 ((rf.depth_zero_iff v).mpr h)
    have hd := rf.depth_parent v hv
    have hadd : j + 1 + k = (j + k) + 1 := by omega
    rw [hadd]
    simp only [upEdgesAux, hne0, ↓reduceDIte, List.cons_append, Function.iterate_succ_apply]
    congr 1
    exact ih (rf.parent v) (by omega)

/-- Upward edges from `v` to `a` (empty if `¬ depth a ≤ depth v`). -/
def upEdges (rf : RootedForest F) (v a : V) : List E :=
  if rf.depth a ≤ rf.depth v then rf.upEdgesAux (rf.depth v - rf.depth a) v else []

/-- Upward edges from `v` to the root of its tree. -/
def upToRoot (rf : RootedForest F) (v : V) : List E :=
  rf.upEdgesAux (rf.depth v) v

/-- `upEdges v (root v) = upToRoot v`. -/
theorem upEdges_root (rf : RootedForest F) (v : V) : rf.upEdges v (rf.root v) = rf.upToRoot v := by
  simp [upEdges, upToRoot]

/-- `upEdges v v = []`. -/
@[simp]
theorem upEdges_self (rf : RootedForest F) (v : V) : rf.upEdges v v = [] := by
  simp [upEdges, upEdgesAux]

/-- `upEdges v (parent v) = [parentEdge v hv]` for non-root `v`. -/
theorem upEdges_parent (rf : RootedForest F) {v : V} (hv : rf.parent v ≠ v) :
    rf.upEdges v (rf.parent v) = [rf.parentEdge v hv] := by
  have hd := rf.depth_parent v hv
  have hle : rf.depth (rf.parent v) ≤ rf.depth v := by omega
  have hne0 : rf.depth v ≠ 0 := by omega
  have hsub : rf.depth v - rf.depth (rf.parent v) = 1 := by omega
  simp only [upEdges, hle, ↓reduceIte, hsub, upEdgesAux, hne0, ↓reduceDIte]

/-- Additivity of `upEdges` along an ancestor chain `c ≤ b ≤ a`. -/
theorem upEdges_append (rf : RootedForest F) {a b c : V}
    (hcb : rf.IsAncestor c b) (hba : rf.IsAncestor b a) :
    rf.upEdges a c = rf.upEdges a b ++ rf.upEdges b c := by
  have hca := rf.isAncestor_trans hcb hba
  simp only [upEdges, hca.1, hba.1, hcb.1, ↓reduceIte]
  have hadd : rf.depth a - rf.depth c = (rf.depth a - rf.depth b) + (rf.depth b - rf.depth c) := by
    have := hcb.1; have := hba.1; omega
  rw [hadd, rf.upEdgesAux_add _ _ a (by omega), hba.2]

/-- Characterization of edges in `upEdgesAux` when `k ≤ depth v`: `e ∈ upEdgesAux k v` iff
`e = parentEdge (parent^[i] v) hw` for some `i < k`. -/
theorem mem_upEdgesAux_iff (rf : RootedForest F) {k : ℕ} {v : V} (hk : k ≤ rf.depth v) {e : E} :
    e ∈ rf.upEdgesAux k v ↔
      ∃ (i : ℕ) (_ : i < k) (hw : rf.parent (rf.parent^[i] v) ≠ rf.parent^[i] v),
        e = rf.parentEdge (rf.parent^[i] v) hw := by
  induction k generalizing v with
  | zero => simp [upEdgesAux]
  | succ k ih =>
    have hne0 : rf.depth v ≠ 0 := by omega
    have hv : rf.parent v ≠ v := fun h ↦ hne0 ((rf.depth_zero_iff v).mpr h)
    have hd := rf.depth_parent v hv
    simp only [upEdgesAux, hne0, ↓reduceDIte, List.mem_cons]
    rw [ih (by omega)]
    constructor
    · rintro (rfl | ⟨i, hi, hw, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ k, hv, rfl⟩
      · exact ⟨i + 1, Nat.succ_lt_succ hi, by simpa [Function.iterate_succ_apply] using hw, by
          simp [Function.iterate_succ_apply]⟩
    · rintro ⟨i, hi, hw, rfl⟩
      cases i with
      | zero => left; rfl
      | succ j =>
        right
        exact ⟨j, Nat.lt_of_succ_lt_succ hi, by simpa [Function.iterate_succ_apply] using hw, by
          simp [Function.iterate_succ_apply]⟩

/-- Every `upEdgesAux k v` (with `k ≤ depth v`) has no duplicate edges. -/
theorem nodup_upEdgesAux (rf : RootedForest F) : ∀ {k : ℕ} {v : V}, k ≤ rf.depth v →
    (rf.upEdgesAux k v).Nodup := by
  intro k
  induction k with
  | zero => intro _ _; simp [upEdgesAux]
  | succ k ih =>
    intro v hk
    have hne0 : rf.depth v ≠ 0 := by omega
    have hv : rf.parent v ≠ v := fun h ↦ hne0 ((rf.depth_zero_iff v).mpr h)
    have hd := rf.depth_parent v hv
    simp only [upEdgesAux, hne0, ↓reduceDIte, List.nodup_cons]
    refine ⟨?_, ih (by omega)⟩
    intro hmem
    obtain ⟨i, hi, hw, heq⟩ := (rf.mem_upEdgesAux_iff (by omega)).mp hmem
    have hveq : v = rf.parent^[i] (rf.parent v) := rf.parentEdge_injective _ _ hv hw heq
    have hdi := rf.depth_iterate_parent (rf.parent v) (by omega : i ≤ rf.depth (rf.parent v))
    have : rf.depth v = rf.depth (rf.parent^[i] (rf.parent v)) := congrArg rf.depth hveq
    omega

/-- Edges on `upEdges v a` are precisely `parentEdge w hw` for vertices `w` with
`rf.IsAncestor a w`, `rf.IsAncestor w v`, and `w ≠ a`. -/
theorem mem_upEdges_iff (rf : RootedForest F) {a v : V} (hav : rf.IsAncestor a v) {e : E} :
    e ∈ rf.upEdges v a ↔
      ∃ (w : V) (hw : rf.parent w ≠ w),
        rf.IsAncestor a w ∧ rf.IsAncestor w v ∧ w ≠ a ∧ e = rf.parentEdge w hw := by
  simp only [upEdges, hav.1, ↓reduceIte]
  rw [rf.mem_upEdgesAux_iff (Nat.sub_le _ _)]
  constructor
  · rintro ⟨i, hi, hw, rfl⟩
    let w := rf.parent^[i] v
    have hdi := rf.depth_iterate_parent v (by omega : i ≤ rf.depth v)
    have hdw : rf.depth w + i = rf.depth v := hdi
    have hwv : rf.IsAncestor w v := (rf.isAncestor_iff_exists _ _).mpr ⟨i, rfl⟩
    have haw : rf.IsAncestor a w := rf.isAncestor_of_isAncestor_of_depth_le hav hwv (by omega)
    have hne : w ≠ a := fun h ↦ by
      have : rf.depth w = rf.depth a := congrArg rf.depth h
      omega
    exact ⟨w, hw, haw, hwv, hne, rfl⟩
  · rintro ⟨w, hw, haw, hwv, hne, rfl⟩
    have hlt : rf.depth a < rf.depth w := by
      refine lt_of_le_of_ne haw.1 ?_
      intro heq
      have h2 := haw.2
      rw [heq, Nat.sub_self, Function.iterate_zero_apply] at h2
      exact hne h2
    refine ⟨rf.depth v - rf.depth w, by have := hwv.1; omega, ?_, ?_⟩
    · simpa [hwv.2] using hw
    · congr 1
      exact hwv.2.symm

/-- Unique tree-path edge list between `a` and `b` in `rf` (`upEdges a (lca a b) ++ upEdges b
(lca a b)`). -/
def pathEdges (rf : RootedForest F) [DecidableEq V] (a b : V) : List E :=
  rf.upEdges a (rf.lca a b) ++ rf.upEdges b (rf.lca a b)

/-- Definitional expansion of `pathEdges`. -/
theorem pathEdges_eq (rf : RootedForest F) [DecidableEq V] (a b : V) :
    rf.pathEdges a b = rf.upEdges a (rf.lca a b) ++ rf.upEdges b (rf.lca a b) := by rfl

/-- `pathEdges a b` has no duplicate edges when `rf.root a = rf.root b`. -/
theorem nodup_pathEdges (rf : RootedForest F) [DecidableEq V] {a b : V}
    (hroot : rf.root a = rf.root b) : (rf.pathEdges a b).Nodup := by
  rw [pathEdges, List.nodup_append]
  have hla := rf.lca_isAncestor_left hroot
  have hlb := rf.lca_isAncestor_right hroot
  refine ⟨?_, ?_, ?_⟩
  · simp only [upEdges, hla.1, ↓reduceIte]; exact rf.nodup_upEdgesAux (Nat.sub_le _ _)
  · simp only [upEdges, hlb.1, ↓reduceIte]; exact rf.nodup_upEdgesAux (Nat.sub_le _ _)
  · intro e₁ he1 e₂ he2 hEq
    subst hEq
    obtain ⟨w₁, hw₁, hl1, h1a, hne1, rfl⟩ := (rf.mem_upEdges_iff hla).mp he1
    obtain ⟨w₂, hw₂, _, h2b, _, heq⟩ := (rf.mem_upEdges_iff hlb).mp he2
    have hw_eq : w₁ = w₂ := rf.parentEdge_injective _ _ hw₁ hw₂ heq
    subst hw_eq
    have hcomm : rf.IsAncestor w₁ (rf.lca a b) := rf.isAncestor_lca h1a h2b
    exact hne1 (rf.isAncestor_antisymm hcomm hl1)

/-- Every edge `e ∈ rf.pathEdges a b` separates `a` and `b` across its subtree cut, hence must
appear in EVERY c-graph walk `q : CWalk F a b`. -/
theorem mem_walk_of_mem_pathEdges (rf : RootedForest F) [DecidableEq V] {a b : V}
    (hroot : rf.root a = rf.root b) {e : E} (he : e ∈ rf.pathEdges a b) (q : CWalk F a b) :
    e ∈ q.edgeList := by
  have hla := rf.lca_isAncestor_left hroot
  have hlb := rf.lca_isAncestor_right hroot
  rw [pathEdges, List.mem_append] at he
  rcases he with he1 | he2
  · obtain ⟨w, hw, hlw, hwa, hne, rfl⟩ := (rf.mem_upEdges_iff hla).mp he1
    refine rf.mem_edgeList_of_cut hw (fun hiff ↦ ?_) q
    have hwb : rf.IsAncestor w b := hiff.mp hwa
    exact hne (rf.isAncestor_antisymm (rf.isAncestor_lca hwa hwb) hlw)
  · obtain ⟨w, hw, hlw, hwb, hne, rfl⟩ := (rf.mem_upEdges_iff hlb).mp he2
    refine rf.mem_edgeList_of_cut hw (fun hiff ↦ ?_) q
    have hwa : rf.IsAncestor w a := hiff.mpr hwb
    exact hne (rf.isAncestor_antisymm (rf.isAncestor_lca hwa hwb) hlw)

/-- Construct the concrete c-graph walk along `upEdgesAux k v`. -/
def upWalkAux (rf : RootedForest F) : (k : ℕ) → (v : V) → CWalk F v (rf.parent^[k] v)
  | 0, v => .nil v
  | k + 1, v =>
    if hd : rf.depth v = 0 then
      have hroot : rf.parent^[k + 1] v = v :=
        rf.iterate_parent_of_root ((rf.depth_zero_iff v).mp hd) (k + 1)
      hroot.symm ▸ .nil v
    else
      have hv : rf.parent v ≠ v := fun h ↦ hd ((rf.depth_zero_iff v).mpr h)
      .cons (rf.parentEdge v hv) (rf.parentEdge_links v hv)
        (by simpa [Function.iterate_succ_apply] using rf.upWalkAux k (rf.parent v))

/-- `edgeList` of `upWalkAux` matches `upEdgesAux`. -/
theorem edgeList_upWalkAux (rf : RootedForest F) : ∀ (k : ℕ) (v : V),
    (rf.upWalkAux k v).edgeList = rf.upEdgesAux k v := by
  intro k
  induction k with
  | zero => intro _; simp [upWalkAux, upEdgesAux]
  | succ k ih =>
    intro v
    have hcast : ∀ {u x y : V} (heq : x = y) (q : CWalk F u x),
        (heq ▸ q : CWalk F u y).edgeList = q.edgeList := by
      intro u x y heq q; subst heq; rfl
    by_cases hd : rf.depth v = 0
    · simp only [upWalkAux, upEdgesAux, hd, ↓reduceDIte, hcast, CWalk.edgeList_nil]
    · simp only [upWalkAux, upEdgesAux, hd, ↓reduceDIte, CWalk.edgeList_cons]
      congr 1
      have h1 : (by simpa [Function.iterate_succ_apply] using rf.upWalkAux k (rf.parent v) :
          CWalk F (rf.parent v) (rf.parent^[k + 1] v)).edgeList =
          (rf.upWalkAux k (rf.parent v)).edgeList := by
        have hstep : rf.parent^[k] (rf.parent v) = rf.parent^[k + 1] v :=
          (Function.iterate_succ_apply rf.parent k v).symm
        exact hcast hstep (rf.upWalkAux k (rf.parent v))
      rw [h1, ih]

/-- Exact finite tree size of a single edge `e` in the valid forest `rf`: `1` on axioms and
`treeSize c₁ c₂` on congruence edges. -/
noncomputable def edgeSize (_rf : RootedForest F) (e : E) : ℕ :=
  (F.treeOptWeights F.congEdges.card e).toNat

/-- Every edge `e ∈ F.edges` has finite optimal weight in `F`. -/
theorem treeOptWeights_lt_top (rf : RootedForest F) {e : E} (he : e ∈ F.edges) :
    F.treeOptWeights F.congEdges.card e < ⊤ := by
  cases hj : F.just e with
  | eq => simp [CGraph.treeOptWeights_eq _ he hj]
  | cong c₁ c₂ =>
    rw [F.treeOptWeights_card_cong he hj, CGraph.minTreeSize_lt_top_iff]
    have hve := (F.isValidCGraph_iff.mp rf.valid) e he
    exact ((F.validEdge_cong_iff hj).mp hve).2.mono
      (F.withEdges_edgeSubset (Finset.erase_subset e F.edges))

/-- Exact cast back from `rf.edgeSize e` to `F.treeOptWeights F.congEdges.card e`. -/
theorem coe_edgeSize (rf : RootedForest F) {e : E} (he : e ∈ F.edges) :
    (rf.edgeSize e : ℕ∞) = F.treeOptWeights F.congEdges.card e := by
  have hlt := rf.treeOptWeights_lt_top he
  rw [edgeSize, ENat.natCast_toNat hlt.ne]

/-- Every non-congruence (axiom) edge has `edgeSize = 1`. -/
theorem edgeSize_eq (rf : RootedForest F) {e : E} (he : e ∈ F.edges) (hj : F.just e = .eq) :
    rf.edgeSize e = 1 := by
  simp [edgeSize, CGraph.treeOptWeights_eq _ he hj]

/-- Sum of `rf.edgeSize` along the upward path from `v` to `a` (`0` if `¬ depth a ≤ depth v`). -/
noncomputable def upTreeSize (rf : RootedForest F) (v a : V) : ℕ :=
  ((rf.upEdges v a).map rf.edgeSize).sum

/-- `size[v]` (`main.tex:1395-1397`): exact tree size of the proof between `v` and the root of its
tree. -/
noncomputable def rootSize (rf : RootedForest F) (v : V) : ℕ :=
  rf.upTreeSize v (rf.root v)

/-- Exact tree size of the unique forest proof between `a` and `b` (`main.tex:1371-1373`). -/
noncomputable def treeSize (rf : RootedForest F) [DecidableEq V] (a b : V) : ℕ :=
  rf.upTreeSize a (rf.lca a b) + rf.upTreeSize b (rf.lca a b)

/-- Definitional expansion of `treeSize`. -/
theorem treeSize_eq (rf : RootedForest F) [DecidableEq V] (a b : V) :
    rf.treeSize a b = rf.upTreeSize a (rf.lca a b) + rf.upTreeSize b (rf.lca a b) := by rfl

@[simp]
theorem upTreeSize_self (rf : RootedForest F) (v : V) : rf.upTreeSize v v = 0 := by
  simp [upTreeSize]

theorem upTreeSize_parent (rf : RootedForest F) {v : V} (hv : rf.parent v ≠ v) :
    rf.upTreeSize v (rf.parent v) = rf.edgeSize (rf.parentEdge v hv) := by
  simp [upTreeSize, rf.upEdges_parent hv]

/-- Additivity of `upTreeSize` along an ancestor chain `c ≤ b ≤ a`. -/
theorem upTreeSize_add (rf : RootedForest F) {a b c : V}
    (hcb : rf.IsAncestor c b) (hba : rf.IsAncestor b a) :
    rf.upTreeSize a c = rf.upTreeSize a b + rf.upTreeSize b c := by
  simp [upTreeSize, rf.upEdges_append hcb hba, List.map_append, List.sum_append]

/-- `treeSize` is symmetric on vertices in the same tree. -/
theorem treeSize_comm (rf : RootedForest F) [DecidableEq V] {a b : V}
    (hroot : rf.root a = rf.root b) : rf.treeSize a b = rf.treeSize b a := by
  simp only [treeSize, rf.lca_comm hroot, Nat.add_comm]

/-- `treeSize a a = 0`. -/
@[simp]
theorem treeSize_self (rf : RootedForest F) [DecidableEq V] (a : V) : rf.treeSize a a = 0 := by
  simp [treeSize]

/-- **Exact LCA Subtraction Formula** (`main.tex:1395-1402`):
`treeSize a b = rootSize a + rootSize b - 2 * rootSize (lca a b)`. -/
theorem treeSize_eq_rootSize_sub (rf : RootedForest F) [DecidableEq V] {a b : V}
    (hroot : rf.root a = rf.root b) :
    2 * rf.rootSize (rf.lca a b) ≤ rf.rootSize a + rf.rootSize b ∧
      rf.treeSize a b = rf.rootSize a + rf.rootSize b - 2 * rf.rootSize (rf.lca a b) := by
  have hla := rf.lca_isAncestor_left hroot
  have hlb := rf.lca_isAncestor_right hroot
  have hrl_a : rf.root (rf.lca a b) = rf.root a := rf.root_eq_of_isAncestor hla
  have hrl_b : rf.root (rf.lca a b) = rf.root b := rf.root_eq_of_isAncestor hlb
  have ha : rf.rootSize a = rf.upTreeSize a (rf.lca a b) + rf.rootSize (rf.lca a b) := by
    simpa [rootSize, hrl_a] using rf.upTreeSize_add (rf.isAncestor_root (rf.lca a b)) hla
  have hb : rf.rootSize b = rf.upTreeSize b (rf.lca a b) + rf.rootSize (rf.lca a b) := by
    simpa [rootSize, hrl_b] using rf.upTreeSize_add (rf.isAncestor_root (rf.lca a b)) hlb
  rw [treeSize]
  omega

/-- Every edge in `upEdgesAux` belongs to `F.edges`. -/
theorem mem_edges_of_mem_upEdgesAux (rf : RootedForest F) : ∀ {k : ℕ} {v : V} {e : E},
    e ∈ rf.upEdgesAux k v → e ∈ F.edges := by
  intro k
  induction k with
  | zero => intro _ _ he; simp [upEdgesAux] at he
  | succ k ih =>
    intro v e he
    simp only [upEdgesAux] at he
    split_ifs at he with hd
    · cases he
    · rcases List.mem_cons.mp he with rfl | hrest
      · exact (rf.parentEdge_links v _).edge_mem
      · exact ih hrest

/-- Every edge in `pathEdges a b` belongs to `F.edges`. -/
theorem mem_edges_of_mem_pathEdges (rf : RootedForest F) [DecidableEq V] {a b : V} {e : E}
    (he : e ∈ rf.pathEdges a b) : e ∈ F.edges := by
  rw [pathEdges, List.mem_append] at he
  rcases he with h1 | h2
  · simp only [upEdges] at h1
    split_ifs at h1
    · exact rf.mem_edges_of_mem_upEdgesAux h1
    · cases h1
  · simp only [upEdges] at h2
    split_ifs at h2
    · exact rf.mem_edges_of_mem_upEdgesAux h2
    · cases h2

omit [DecidableEq E] in
/-- Walk weight equals the sum of edge weights over `edgeList`. -/
private theorem walk_weight_eq_sum_map {G : CGraph V E} (w : E → ℕ∞) {a b : V} (q : CWalk G a b) :
    q.weight w = (q.edgeList.map w).sum := by
  induction q with
  | nil _ => simp
  | cons e _ rest ih => simp [ih]

/-- **Uniqueness of forest proof tree size** (`main.tex:1371-1373`): in a valid rooted forest `rf`,
`rf.treeSize a b` equals the exact minimum proof tree size `F.minTreeSize a b`. -/
theorem treeSize_eq_minTreeSize (rf : RootedForest F) [DecidableEq V] {a b : V}
    (hroot : rf.root a = rf.root b) :
    (rf.treeSize a b : ℕ∞) = F.minTreeSize a b := by
  have hla := rf.lca_isAncestor_left hroot
  have hlb := rf.lca_isAncestor_right hroot
  let w := F.treeOptWeights F.congEdges.card
  have hcast : (rf.treeSize a b : ℕ∞) = ((rf.pathEdges a b).map w).sum := by
    have hmap : ∀ (L : List E), (∀ e ∈ L, e ∈ F.edges) →
        (((L.map rf.edgeSize).sum : ℕ) : ℕ∞) = (L.map w).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        rw [rf.coe_edgeSize (hL e (List.mem_cons_self ..)),
          ih (fun x hx ↦ hL x (List.mem_cons_of_mem e hx))]
    have hsum : rf.treeSize a b = ((rf.pathEdges a b).map rf.edgeSize).sum := by
      simp [treeSize, upTreeSize, pathEdges, List.map_append, List.sum_append]
    rw [hsum]
    exact hmap (rf.pathEdges a b) (fun e he ↦ rf.mem_edges_of_mem_pathEdges he)
  rw [← F.weightedDist_treeOptWeights_card_eq_minTreeSize]
  refine le_antisymm ?_ ?_
  · rw [CGraph.le_weightedDist_iff]
    intro q
    rw [hcast, walk_weight_eq_sum_map]
    have hnd := rf.nodup_pathEdges hroot
    have hsub : ∀ e ∈ rf.pathEdges a b, e ∈ q.edgeList := fun e he ↦
      rf.mem_walk_of_mem_pathEdges hroot he q
    have hlist_le : ∀ (L₁ L₂ : List E), L₁.Nodup → (∀ e ∈ L₁, e ∈ L₂) →
        (L₁.map w).sum ≤ (L₂.map w).sum := by
      intro L₁ L₂ hnd₁ hsub₁
      have h1 : (L₁.map w).sum = ∑ e ∈ L₁.toFinset, w e := by
        rw [← List.sum_toFinset _ hnd₁]
      have h2 : ∑ e ∈ L₂.toFinset, w e ≤ (L₂.map w).sum := by
        clear L₁ hnd₁ hsub₁ h1
        induction L₂ with
        | nil => simp
        | cons x xs ih =>
          simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
          by_cases hx : x ∈ xs.toFinset
          · rw [Finset.insert_eq_of_mem hx]
            exact ih.trans le_add_self
          · rw [Finset.sum_insert hx]
            exact add_le_add le_rfl ih
      have h3 : ∑ e ∈ L₁.toFinset, w e ≤ ∑ e ∈ L₂.toFinset, w e :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx ↦ List.mem_toFinset.mpr (hsub₁ x (List.mem_toFinset.mp hx)))
          (fun _ _ _ ↦ zero_le)
      exact (h1.le.trans h3).trans h2
    exact hlist_le (rf.pathEdges a b) q.edgeList hnd hsub
  · let q₁ : CWalk F a (rf.lca a b) := hla.2 ▸ rf.upWalkAux (rf.depth a - rf.depth (rf.lca a b)) a
    let q₂ : CWalk F b (rf.lca a b) := hlb.2 ▸ rf.upWalkAux (rf.depth b - rf.depth (rf.lca a b)) b
    let q : CWalk F a b := q₁.append q₂.reverse
    have hcast_el : ∀ {u x y : V} (heq : x = y) (r : CWalk F u x),
        (heq ▸ r : CWalk F u y).edgeList = r.edgeList := by
      intro u x y heq r; subst heq; rfl
    have hq₁_el : q₁.edgeList = rf.upEdges a (rf.lca a b) := by
      simp only [q₁, hcast_el, rf.edgeList_upWalkAux, upEdges, hla.1, ↓reduceIte]
    have hq₂_el : q₂.edgeList = rf.upEdges b (rf.lca a b) := by
      simp only [q₂, hcast_el, rf.edgeList_upWalkAux, upEdges, hlb.1, ↓reduceIte]
    have hq_wt : q.weight w = (rf.treeSize a b : ℕ∞) := by
      rw [hcast, walk_weight_eq_sum_map, CWalk.edgeList_append, CWalk.edgeList_reverse, hq₁_el,
        hq₂_el, pathEdges, List.map_append, List.sum_append, List.map_append, List.sum_append,
        List.map_reverse, List.sum_reverse]
    exact (F.weightedDist_le w q).trans_eq hq_wt

/-- For every congruence edge `e ∈ F.edges` justified by `(c₁, c₂)`, `c₁` and `c₂` lie in the same
tree of `rf` and `rf.edgeSize e = rf.treeSize c₁ c₂`. -/
theorem edgeSize_cong (rf : RootedForest F) [DecidableEq V] {e : E} (he : e ∈ F.edges)
    {c₁ c₂ : V} (hj : F.just e = .cong c₁ c₂) :
    rf.root c₁ = rf.root c₂ ∧ rf.edgeSize e = rf.treeSize c₁ c₂ := by
  have hve := (F.isValidCGraph_iff.mp rf.valid) e he
  have hec : F.EConnected c₁ c₂ :=
    ((F.validEdge_cong_iff hj).mp hve).2.mono
      (F.withEdges_edgeSubset (Finset.erase_subset e F.edges))
  have hroot : rf.root c₁ = rf.root c₂ := (rf.eConnected_iff_root_eq c₁ c₂).mp hec
  refine ⟨hroot, ?_⟩
  have h1 : (rf.edgeSize e : ℕ∞) = (rf.treeSize c₁ c₂ : ℕ∞) := by
    rw [rf.coe_edgeSize he, F.treeOptWeights_card_cong he hj, rf.treeSize_eq_minTreeSize hroot]
  exact ENat.natCast_inj.mp h1

/-! ### Acyclic Congruence Dependency Rank (`main.tex:1487-1488`) -/

/-- Minimum congruence nesting depth among all proofs of `a = b` in `F` (`0` if unconnected). -/
noncomputable def minProofDepth (_rf : RootedForest F) (a b : V) : ℕ :=
  @dite _ (∃ n : ℕ, ∃ p : ProofTree F a b, p.depth = n) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h) (fun _ ↦ 0)

/-- Congruence dependency rank of an edge `e`: `0` for axioms, `1 + minProofDepth c₁ c₂` for a
congruence edge justified by `(c₁, c₂)`. -/
noncomputable def edgeRank (rf : RootedForest F) (e : E) : ℕ :=
  match F.just e with
  | .eq => 0
  | .cong c₁ c₂ => rf.minProofDepth c₁ c₂ + 1

/-- Congruence dependency rank of a vertex pair `(a, b)`: maximum `edgeRank` across the unique
tree path `rf.pathEdges a b`. -/
noncomputable def pairRank (rf : RootedForest F) [DecidableEq V] (a b : V) : ℕ :=
  (rf.pathEdges a b).foldr (fun e acc ↦ max (rf.edgeRank e) acc) 0

/-- Every edge on `rf.pathEdges a b` has `edgeRank ≤ pairRank a b`. -/
theorem edgeRank_le_pairRank (rf : RootedForest F) [DecidableEq V] {a b : V} {e : E}
    (he : e ∈ rf.pathEdges a b) : rf.edgeRank e ≤ rf.pairRank a b := by
  have hfold : ∀ (L : List E), e ∈ L →
      rf.edgeRank e ≤ L.foldr (fun x acc ↦ max (rf.edgeRank x) acc) 0 := by
    intro L hL
    induction L with
    | nil => cases hL
    | cons x xs ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hL with rfl | hxs
      · exact le_max_left _ _
      · exact (ih hxs).trans (le_max_right _ _)
  exact hfold (rf.pathEdges a b) he

/-- For a non-root vertex `v`, `rf.pairRank v (rf.parent v)` equals `rf.edgeRank (rf.parentEdge v
hv)`. -/
theorem pairRank_parent (rf : RootedForest F) [DecidableEq V] {v : V} (hv : rf.parent v ≠ v) :
    rf.pairRank v (rf.parent v) = rf.edgeRank (rf.parentEdge v hv) := by
  have hlca : rf.lca v (rf.parent v) = rf.parent v :=
    rf.isAncestor_antisymm (rf.lca_isAncestor_right (rf.root_parent v).symm)
      (rf.isAncestor_lca (rf.isAncestor_parent v) (rf.isAncestor_refl _))
  simp [pairRank, pathEdges, hlca, rf.upEdges_parent hv]

private theorem pairRank_lt_of_forall_lt (rf : RootedForest F) [DecidableEq V] {a b : V} {m : ℕ}
    (hm : 0 < m) (h : ∀ e ∈ rf.pathEdges a b, rf.edgeRank e < m) : rf.pairRank a b < m := by
  have hfold : ∀ (L : List E), (∀ e ∈ L, rf.edgeRank e < m) →
      L.foldr (fun x acc ↦ max (rf.edgeRank x) acc) 0 < m := by
    intro L hL
    induction L with
    | nil => simpa using hm
    | cons x xs ih =>
      simp only [List.foldr_cons]
      exact max_lt (hL x (List.mem_cons_self ..))
        (ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy))
  exact hfold (rf.pathEdges a b) h

omit [DecidableEq E] in
/-- Every congruence edge on `p.topWalk` yields a sub-proof of strictly smaller depth. -/
private theorem exists_sub_depth_lt_of_mem_topWalk {u v : V} (p : ProofTree F u v)
    {e : E} (he : e ∈ p.topWalk.edgeList) {l r : V} (hj : F.just e = .cong l r) :
    ∃ sub : ProofTree F l r, sub.depth < p.depth := by
  induction p with
  | refl _ => simp at he
  | eqEdge e' _ hj' =>
    simp only [ProofTree.topWalk_eqEdge, CWalk.edgeList_single, List.mem_singleton] at he
    subst he; rw [hj'] at hj; cases hj
  | congEdge e' _ hj' sub _ =>
    simp only [ProofTree.topWalk_congEdge, CWalk.edgeList_single, List.mem_singleton] at he
    subst he
    rw [hj'] at hj
    injection hj with h1 h2
    subst h1; subst h2
    exact ⟨sub, by simp⟩
  | trans q₁ q₂ ih1 ih2 =>
    simp only [ProofTree.topWalk_trans, CWalk.edgeList_append, List.mem_append] at he
    rcases he with h1 | h2
    · obtain ⟨sub, hlt⟩ := ih1 h1
      exact ⟨sub, by rw [ProofTree.depth_trans]; exact lt_of_lt_of_le hlt (le_max_left _ _)⟩
    · obtain ⟨sub, hlt⟩ := ih2 h2
      exact ⟨sub, by rw [ProofTree.depth_trans]; exact lt_of_lt_of_le hlt (le_max_right _ _)⟩

/-- **Acyclicity of recursive LCA traversal** (`main.tex:1487-1488`): for every congruence edge
`e ∈ rf.pathEdges a b` justified by `(c₁, c₂)`, the justification pair `(c₁, c₂)` has strictly
smaller `pairRank` than `(a, b)`, certifying termination of Figure 6 `traverse` without divergence.
-/
theorem pairRank_lt_of_mem_pathEdges (rf : RootedForest F) [DecidableEq V] {a b : V}
    {e : E} (he : e ∈ rf.pathEdges a b) {c₁ c₂ : V} (hj : F.just e = .cong c₁ c₂) :
    rf.pairRank c₁ c₂ < rf.pairRank a b := by
  classical
  have hmemF : e ∈ F.edges := rf.mem_edges_of_mem_pathEdges he
  have hroot_c : rf.root c₁ = rf.root c₂ := (rf.edgeSize_cong hmemF hj).1
  have hec_c : F.EConnected c₁ c₂ := (rf.eConnected_iff_root_eq c₁ c₂).mpr hroot_c
  obtain ⟨p₀⟩ := (CGraph.eConnected_iff_nonempty_proofTree F c₁ c₂).mp hec_c
  have hex : ∃ n : ℕ, ∃ p : ProofTree F c₁ c₂, p.depth = n := ⟨p₀.depth, p₀, rfl⟩
  obtain ⟨p, hp_depth⟩ := Nat.find_spec hex
  have hmd_eq : rf.minProofDepth c₁ c₂ = p.depth := by
    simp only [minProofDepth, hex, ↓reduceDIte]
    exact hp_depth.symm
  have her : rf.edgeRank e = p.depth + 1 := by simp [edgeRank, hj, hmd_eq]
  have hlt : rf.pairRank c₁ c₂ < rf.edgeRank e := by
    rw [her]
    refine rf.pairRank_lt_of_forall_lt (Nat.succ_pos _) fun e' he' ↦ ?_
    cases hj' : F.just e' with
    | eq => simp [edgeRank, hj']
    | cong l' r' =>
      have hwalk : e' ∈ p.topWalk.edgeList := rf.mem_walk_of_mem_pathEdges hroot_c he' p.topWalk
      obtain ⟨sub, hsub_lt⟩ := exists_sub_depth_lt_of_mem_topWalk p hwalk hj'
      have hex' : ∃ n : ℕ, ∃ q : ProofTree F l' r', q.depth = n := ⟨sub.depth, sub, rfl⟩
      have hmin_le : rf.minProofDepth l' r' ≤ sub.depth := by
        simp only [minProofDepth, hex', ↓reduceDIte]
        exact Nat.find_min' hex' ⟨sub, rfl⟩
      simp only [edgeRank, hj']
      omega
  exact lt_of_lt_of_le hlt (rf.edgeRank_le_pairRank he)

end RootedForest

/-! ### Spanning-Forest Reduction via `CslibFrontier.DataStructure.DisjointSet` -/

/-- **Reduced spanning-forest construction** (`main.tex:1366-1368`): running
`Cslib.DataStructure.DisjointSet.spanningForestEdges` on a finite c-graph `G : CGraph (Fin n) E`
via the verified `UnionFind` implementation omits redundant unions while preserving exact
connectivity, retaining at most `n` edges in at most `es.length * (2 * Nat.log 2 n + 3)` steps. -/
theorem spanningForest_reduces_cgraph {n : ℕ} {E : Type} (G : CGraph (Fin n) E) (es : List E) :
    let endpts : E → Fin n × Fin n := fun e ↦ (G.fst e, G.snd e)
    let client := Cslib.DataStructure.DisjointSet.spanningForestEdges endpts es
    let runRes := Cslib.DataStructure.DisjointSet.UnionFind.run
      (Cslib.DataStructure.DisjointSet.UnionFind.init n) client
    let evalRes := Cslib.DataStructure.eval
      (Cslib.DataStructure.DisjointSet.spec n) client
      (Cslib.DataStructure.DisjointSet.Partition.discrete n)
    runRes.value = evalRes.1 ∧
    runRes.value.Sublist es ∧
    runRes.value.length ≤ n ∧
    (∀ a b : Fin n, evalRes.2.rel a b = true ↔
      Relation.EqvGen (fun u v ↦ u = v ∨ ∃ e ∈ es, u = G.fst e ∧ v = G.snd e) a b) ∧
    Cslib.DataStructure.total id runRes.traces ≤
      es.length * (2 * Nat.log 2 n + 3) := by
  intro endpts client runRes evalRes
  have hcorr := Cslib.DataStructure.DisjointSet.UnionFind.run_correct client
    (Cslib.DataStructure.DisjointSet.UnionFind.rep_init n)
  have hlen_hist := Cslib.DataStructure.DisjointSet.runClient_spanningForestEdges_length
    endpts es (Cslib.DataStructure.DisjointSet.Partition.discrete n)
  have hsub := Cslib.DataStructure.DisjointSet.spanningForestEdges_sublist
    endpts es (Cslib.DataStructure.DisjointSet.Partition.discrete n)
  have hcomp := Cslib.DataStructure.DisjointSet.spanningForestEdges_numComponents_add_length
    endpts es (Cslib.DataStructure.DisjointSet.Partition.discrete n)
  rw [Cslib.DataStructure.DisjointSet.Partition.numComponents_discrete] at hcomp
  have hrel := Cslib.DataStructure.DisjointSet.spanningForestEdges_rel_iff_eqvGen
    endpts es (Cslib.DataStructure.DisjointSet.Partition.discrete n)
  have hval : runRes.value = evalRes.1 := hcorr.1
  have hlen_le : runRes.value.length ≤ n := by
    rw [hval]
    change (Cslib.DataStructure.eval (Cslib.DataStructure.DisjointSet.spec n)
      (Cslib.DataStructure.DisjointSet.spanningForestEdges endpts es)
      (Cslib.DataStructure.DisjointSet.Partition.discrete n)).1.length ≤ n
    omega
  refine ⟨hval, hval ▸ hsub, hlen_le, fun a b ↦ ?_, ?_⟩
  · rw [hrel a b]
    have hiff : ∀ u v : Fin n,
        ((Cslib.DataStructure.DisjointSet.Partition.discrete n).rel u v = true ∨
          ∃ e ∈ es, u = (endpts e).1 ∧ v = (endpts e).2) ↔
        (u = v ∨ ∃ e ∈ es, u = G.fst e ∧ v = G.snd e) := fun u v ↦ by
      simp [endpts]
    exact ⟨fun h ↦ h.mono fun u v huv ↦ (hiff u v).mp huv,
      fun h ↦ h.mono fun u v huv ↦ (hiff u v).mpr huv⟩
  · have hbound := hcorr.2.2.2
    rw [← hlen_hist]
    exact hbound

end Papers.arxiv_2209_03398
