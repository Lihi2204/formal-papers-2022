module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04185.SwapPrimitives

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Rooted Spanning Trees, Centroids, and Appendix A Token Clustering (`alg:tokencluster`)

Formalizes rooted spanning trees, the tree centroid decomposition, and Appendix A Algorithm 2
(`alg:tokencluster`) of *Quantum Routing with Teleportation* (`arXiv:2204.04185`).

## Main definitions

* `Papers.arxiv_2204_04185.RootedTree`, `RootedTree.ofConnected`, `RootedTree.rerootStep`,
  `RootedTree.restrictUpperClosed`, `RootedTree.restrictSubtree`: BFS rooted spanning trees of
  height `≤ diam(G)`, single-edge re-rooting, and induced subtree restrictions.
* `Papers.arxiv_2204_04185.tokenClusterFull`: Appendix A Algorithm 2 (`alg:tokencluster`),
  gathering any subset of marked data tokens into a connected upper-closed subtree containing the
  root in full gate depth `≤ 5 * maxDepth` (inter-vertex swap depth `≤ 2 * maxDepth`).

## Main results

* `Papers.arxiv_2204_04185.RootedTree.exists_centroid`: every finite rooted tree can be
  re-rooted at a centroid whose every child subtree has size `≤ |V| / 2`.
* `Papers.arxiv_2204_04185.tokenClusterFull`: exact depth and upper-closure specification for
  Algorithm 2 (`alg:tokencluster`).
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph

/-! ### 1. Rooted spanning trees and centroid decomposition -/

section RootedTrees

/-- A rooted spanning tree of a graph `G`, represented by a root, parent pointers, and strictly
increasing depth. -/
structure RootedTree {V : Type*} (G : SimpleGraph V) where
  /-- The root vertex. -/
  root : V
  /-- Parent map (`parent root = root`). -/
  parent : V → V
  /-- Depth from the root (`depth root = 0`). -/
  depth : V → ℕ
  /-- The root is its own parent. -/
  parent_root : parent root = root
  /-- The root has depth 0. -/
  depth_root : depth root = 0
  /-- Every non-root vertex is adjacent in `G` to its parent. -/
  adj_parent : ∀ v : V, v ≠ root → G.Adj v (parent v)
  /-- Every non-root vertex has depth `depth (parent v) + 1`. -/
  depth_parent : ∀ v : V, v ≠ root → depth (parent v) + 1 = depth v

namespace RootedTree

variable {V : Type*} {G : SimpleGraph V}

theorem depth_eq_zero_iff (T : RootedTree G) (v : V) : T.depth v = 0 ↔ v = T.root := by
  constructor
  · intro h
    by_contra hne
    have := T.depth_parent v hne
    omega
  · rintro rfl; exact T.depth_root

theorem depth_parent_lt (T : RootedTree G) {v : V} (hv : v ≠ T.root) :
    T.depth (T.parent v) < T.depth v := by
  have := T.depth_parent v hv
  omega

/-- Construct a BFS rooted spanning tree of height `≤ G.diam` from any connected graph `G` and
root `r`. -/
noncomputable def ofConnected (hconn : G.Connected) (r : V) : RootedTree G := by
  classical
  have hex : ∀ v : V, v ≠ r → ∃ p : V, G.Adj v p ∧ G.dist r p + 1 = G.dist r v := by
    intro v hne
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist r v
    have hpos : 0 < w.reverse.length := by
      rw [Walk.length_reverse, hw]
      exact hconn.pos_dist_of_ne hne.symm
    cases hwr : w.reverse with
    | nil => rw [hwr] at hpos; simp at hpos
    | @cons _ p _ hadj rest =>
      have hlen : rest.length + 1 = G.dist r v := by
        have h1 := congrArg Walk.length hwr
        rw [Walk.length_reverse, Walk.length_cons, hw] at h1
        exact h1.symm
      have hdp_le : G.dist r p ≤ rest.length := by
        have h2 := G.dist_le rest.reverse
        rwa [Walk.length_reverse] at h2
      have hdv_le : G.dist r v ≤ G.dist r p + 1 := by
        obtain ⟨w', hw'⟩ := hconn.exists_walk_length_eq_dist r p
        have h3 := G.dist_le (w'.append (Walk.cons hadj.symm Walk.nil))
        rw [Walk.length_append, Walk.length_cons, Walk.length_nil, hw'] at h3
        exact h3
      exact ⟨p, hadj, by omega⟩
  exact
    { root := r
      parent := fun v ↦ if h : v = r then r else (hex v h).choose
      depth := fun v ↦ G.dist r v
      parent_root := by simp
      depth_root := by simp
      adj_parent := fun v hv ↦ by simp only [hv, ↓reduceDIte]; exact (hex v hv).choose_spec.1
      depth_parent := fun v hv ↦ by simp only [hv, ↓reduceDIte]; exact (hex v hv).choose_spec.2 }

theorem depth_ofConnected_le_diam [Finite V] (hconn : G.Connected) (r v : V) :
    (RootedTree.ofConnected hconn r).depth v ≤ G.diam := by
  have : Fintype V := Fintype.ofFinite V
  change G.dist r v ≤ G.diam
  have hed : G.ediam ≠ ⊤ := by
    let D : ℕ := Finset.univ.sup fun p : V × V ↦ G.dist p.1 p.2
    have hle : G.ediam ≤ (D : ℕ∞) := by
      rw [SimpleGraph.ediam]
      refine iSup_le fun u ↦ iSup_le fun w ↦ ?_
      rw [← (hconn u w).coe_dist_eq_edist]
      exact Nat.cast_le.mpr (Finset.le_sup (f := fun p : V × V ↦ G.dist p.1 p.2)
        (Finset.mem_univ (u, w)))
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top D) hle
  exact G.dist_le_diam hed

/-- Path of ancestors from `v` up to `T.root` (inclusive of both endpoints). -/
def ancestors (T : RootedTree G) [DecidableEq V] (v : V) : List V :=
  if _h : v = T.root then [T.root]
  else v :: T.ancestors (T.parent v)
termination_by T.depth v
decreasing_by exact T.depth_parent_lt _h

theorem ancestors_root (T : RootedTree G) [DecidableEq V] : T.ancestors T.root = [T.root] := by
  rw [ancestors]; simp

theorem ancestors_of_ne (T : RootedTree G) [DecidableEq V] {v : V} (hv : v ≠ T.root) :
    T.ancestors v = v :: T.ancestors (T.parent v) := by
  rw [ancestors]; simp [hv]

theorem mem_ancestors_self (T : RootedTree G) [DecidableEq V] (v : V) : v ∈ T.ancestors v := by
  by_cases hv : v = T.root
  · subst hv; simp [ancestors_root]
  · rw [ancestors_of_ne T hv]; exact List.mem_cons_self

theorem root_mem_ancestors (T : RootedTree G) [DecidableEq V] (v : V) :
    T.root ∈ T.ancestors v := by
  induction hd : T.depth v generalizing v with
  | zero =>
    have hvr := (T.depth_eq_zero_iff v).mp hd
    subst hvr; simp [ancestors_root]
  | succ d ih =>
    have hne : v ≠ T.root := fun h ↦ by rw [h, T.depth_root] at hd; omega
    rw [ancestors_of_ne T hne]
    exact List.mem_cons_of_mem _ (ih (T.parent v) (by have := T.depth_parent v hne; omega))

theorem depth_le_of_mem_ancestors (T : RootedTree G) [DecidableEq V] {u v : V}
    (hu : u ∈ T.ancestors v) : T.depth u ≤ T.depth v := by
  induction hd : T.depth v generalizing v with
  | zero =>
    have hvr := (T.depth_eq_zero_iff v).mp hd
    subst hvr
    rw [ancestors_root, List.mem_singleton] at hu
    subst hu; omega
  | succ d ih =>
    have hne : v ≠ T.root := fun h ↦ by rw [h, T.depth_root] at hd; omega
    rw [ancestors_of_ne T hne, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · omega
    · have hp := T.depth_parent v hne
      have := ih hu' (by omega)
      omega

theorem eq_of_mem_ancestors_of_depth_eq (T : RootedTree G) [DecidableEq V] {u v : V}
    (hu : u ∈ T.ancestors v) (hd : T.depth u = T.depth v) : u = v := by
  by_cases hne : v = T.root
  · subst hne; rw [ancestors_root, List.mem_singleton] at hu; exact hu
  · rw [ancestors_of_ne T hne, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · rfl
    · exfalso
      have h1 := T.depth_le_of_mem_ancestors hu'
      have h2 := T.depth_parent v hne
      omega

theorem ancestors_nodup (T : RootedTree G) [DecidableEq V] (v : V) : (T.ancestors v).Nodup := by
  induction hd : T.depth v generalizing v with
  | zero =>
    have hvr := (T.depth_eq_zero_iff v).mp hd
    subst hvr; simp [ancestors_root]
  | succ d ih =>
    have hne : v ≠ T.root := fun h ↦ by rw [h, T.depth_root] at hd; omega
    rw [ancestors_of_ne T hne, List.nodup_cons]
    refine ⟨fun hm ↦ ?_, ih (T.parent v) (by have := T.depth_parent v hne; omega)⟩
    have h1 := T.depth_le_of_mem_ancestors hm
    have h2 := T.depth_parent v hne
    omega

theorem ancestors_length (T : RootedTree G) [DecidableEq V] (v : V) :
    (T.ancestors v).length = T.depth v + 1 := by
  induction hd : T.depth v generalizing v with
  | zero =>
    have hvr := (T.depth_eq_zero_iff v).mp hd
    subst hvr; simp [ancestors_root]
  | succ d ih =>
    have hne : v ≠ T.root := fun h ↦ by rw [h, T.depth_root] at hd; omega
    rw [ancestors_of_ne T hne, List.length_cons,
      ih (T.parent v) (by have := T.depth_parent v hne; omega)]

theorem ancestors_adj (T : RootedTree G) [DecidableEq V] (v : V) (i : ℕ)
    (hi : i + 1 < (T.ancestors v).length) :
    G.Adj ((T.ancestors v)[i]'(by omega)) (T.ancestors v)[i + 1] := by
  induction hd : T.depth v generalizing v i with
  | zero =>
    have hvr := (T.depth_eq_zero_iff v).mp hd
    subst hvr; rw [ancestors_root] at hi; simp at hi
  | succ d ih =>
    have hne : v ≠ T.root := fun h ↦ by rw [h, T.depth_root] at hd; omega
    have hlen : (T.ancestors (T.parent v)).length = d + 1 := by
      rw [ancestors_length]; have := T.depth_parent v hne; omega
    cases i with
    | zero =>
      simp only [ancestors_of_ne T hne, List.getElem_cons_zero, List.getElem_cons_succ]
      have hhead : (T.ancestors (T.parent v))[0]'(by omega) = T.parent v := by
        by_cases hpr : T.parent v = T.root
        · simp [hpr, ancestors_root]
        · simp [ancestors_of_ne T hpr]
      rw [hhead]
      exact T.adj_parent v hne
    | succ i =>
      simp only [ancestors_of_ne T hne, List.getElem_cons_succ]
      exact ih (T.parent v) i (by rw [ancestors_of_ne T hne, List.length_cons] at hi; omega)
        (by have := T.depth_parent v hne; omega)

theorem mem_ancestors_trans (T : RootedTree G) [DecidableEq V] {u v w : V}
    (h1 : u ∈ T.ancestors v) (h2 : v ∈ T.ancestors w) : u ∈ T.ancestors w := by
  induction hd : T.depth w generalizing w with
  | zero =>
    have hwr := (T.depth_eq_zero_iff w).mp hd
    subst hwr
    rw [ancestors_root, List.mem_singleton] at h2
    subst h2; exact h1
  | succ d ih =>
    have hne : w ≠ T.root := fun h ↦ by rw [h, T.depth_root] at hd; omega
    rw [ancestors_of_ne T hne, List.mem_cons] at h2 ⊢
    rcases h2 with rfl | h2'
    · rw [ancestors_of_ne T hne, List.mem_cons] at h1; exact h1
    · exact Or.inr (ih h2' (by have := T.depth_parent w hne; omega))

/-- Children of `v` in `T`. -/
def children [Fintype V] [DecidableEq V] (T : RootedTree G) (v : V) : Finset V :=
  Finset.univ.filter fun w ↦ w ≠ T.root ∧ T.parent w = v

/-- Subtree of descendants of `v` in `T` (including `v`). -/
def descendants [Fintype V] [DecidableEq V] (T : RootedTree G) (v : V) : Finset V :=
  Finset.univ.filter fun w ↦ v ∈ T.ancestors w

theorem mem_descendants_iff [Fintype V] [DecidableEq V] (T : RootedTree G) (v w : V) :
    w ∈ T.descendants v ↔ v ∈ T.ancestors w := by
  simp [descendants]

theorem mem_children_iff [Fintype V] [DecidableEq V] (T : RootedTree G) (v c : V) :
    c ∈ T.children v ↔ c ≠ T.root ∧ T.parent c = v := by
  simp [children]

theorem descendants_root [Fintype V] [DecidableEq V] (T : RootedTree G) :
    T.descendants T.root = Finset.univ := by
  ext w; simp [descendants, root_mem_ancestors]

theorem descendants_disjoint_children [Fintype V] [DecidableEq V] (T : RootedTree G)
    {v c₁ c₂ : V} (hc₁ : c₁ ∈ T.children v) (hc₂ : c₂ ∈ T.children v) (hne : c₁ ≠ c₂) :
    Disjoint (T.descendants c₁) (T.descendants c₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_descendants_iff] at hw₁ hw₂
  rw [mem_children_iff] at hc₁ hc₂
  have hd_eq : T.depth c₁ = T.depth c₂ := by
    have h1 := T.depth_parent c₁ hc₁.1
    have h2 := T.depth_parent c₂ hc₂.1
    rw [hc₁.2] at h1; rw [hc₂.2] at h2; omega
  have hcm : ∀ (u₁ u₂ x : V), u₁ ∈ T.ancestors x → u₂ ∈ T.ancestors x →
      T.depth u₁ = T.depth u₂ → u₁ = u₂ := by
    intro u₁ u₂ x h1 h2 hdeq
    induction hdx : T.depth x generalizing x with
    | zero =>
      have hxr := (T.depth_eq_zero_iff x).mp hdx
      subst hxr
      rw [ancestors_root, List.mem_singleton] at h1 h2
      rw [h1, h2]
    | succ d ih =>
      have hxne : x ≠ T.root := fun h ↦ by rw [h, T.depth_root] at hdx; omega
      rw [ancestors_of_ne T hxne, List.mem_cons] at h1 h2
      rcases h1 with h1eq | h1' <;> rcases h2 with h2eq | h2'
      · exact h1eq.trans h2eq.symm
      · exfalso
        have := T.depth_le_of_mem_ancestors h2'
        have := T.depth_parent x hxne
        rw [h1eq] at hdeq
        omega
      · exfalso
        have := T.depth_le_of_mem_ancestors h1'
        have := T.depth_parent x hxne
        rw [h2eq] at hdeq
        omega
      · exact ih (T.parent x) h1' h2' (by have := T.depth_parent x hxne; omega)
  exact hne (hcm c₁ c₂ w hw₁ hw₂ hd_eq)

theorem descendants_eq_insert_biUnion [Fintype V] [DecidableEq V] (T : RootedTree G) (v : V) :
    T.descendants v = insert v ((T.children v).biUnion T.descendants) := by
  ext w
  simp only [mem_descendants_iff, Finset.mem_insert, Finset.mem_biUnion, mem_children_iff]
  constructor
  · intro hw
    by_cases hvw : w = v
    · exact Or.inl hvw
    · right
      induction hdw : T.depth w generalizing w with
      | zero =>
        have hwr := (T.depth_eq_zero_iff w).mp hdw
        subst hwr
        rw [ancestors_root, List.mem_singleton] at hw
        exact (hvw hw.symm).elim
      | succ d ih =>
        have hwne : w ≠ T.root := fun h ↦ by rw [h, T.depth_root] at hdw; omega
        rw [ancestors_of_ne T hwne, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact (hvw rfl).elim
        · by_cases hpw : T.parent w = v
          · exact ⟨w, ⟨hwne, hpw⟩, T.mem_ancestors_self w⟩
          · obtain ⟨c, hc, hcw⟩ := ih (T.parent w) hw' hpw
              (by have := T.depth_parent w hwne; omega)
            exact ⟨c, hc, by rw [ancestors_of_ne T hwne]; exact List.mem_cons_of_mem _ hcw⟩
  · rintro (rfl | ⟨c, ⟨hcne, hpc⟩, hcw⟩)
    · exact T.mem_ancestors_self w
    · have hvc : v ∈ T.ancestors c := by
        rw [ancestors_of_ne T hcne, hpc]
        exact List.mem_cons_of_mem _ (T.mem_ancestors_self v)
      exact T.mem_ancestors_trans hvc hcw

theorem root_not_mem_descendants_child [Fintype V] [DecidableEq V] (T : RootedTree G)
    {v c : V} (hc : c ∈ T.children v) : v ∉ T.descendants c := by
  intro hm
  rw [mem_descendants_iff] at hm
  rw [mem_children_iff] at hc
  have h1 := T.depth_le_of_mem_ancestors hm
  have h2 := T.depth_parent c hc.1
  rw [hc.2] at h2
  omega

/-- Re-root `T` from `T.root` to an immediate child `c` of `T.root` (flipping the single edge
`(c, T.root)`). -/
def rerootStep [DecidableEq V] (T : RootedTree G) {c : V}
    (hc : c ≠ T.root) (hpc : T.parent c = T.root) : RootedTree G where
  root := c
  parent v := if v = c then c else if v = T.root then c else T.parent v
  depth v := if c ∈ T.ancestors v then T.depth v - 1 else T.depth v + 1
  parent_root := by simp
  depth_root := by
    have hdc : T.depth c = 1 := by
      have := T.depth_parent c hc
      rw [hpc, T.depth_root] at this
      omega
    simp [T.mem_ancestors_self c, hdc]
  adj_parent v hv := by
    simp only [hv, ↓reduceIte]
    split_ifs with hvr
    · subst hvr
      have hadj := T.adj_parent c hc
      rw [hpc] at hadj
      exact hadj.symm
    · exact T.adj_parent v hvr
  depth_parent v hv := by
    have hdc : T.depth c = 1 := by
      have := T.depth_parent c hc
      rw [hpc, T.depth_root] at this
      omega
    simp only [hv, ↓reduceIte]
    by_cases hvr : v = T.root
    · subst hvr
      have hcr : c ∉ T.ancestors T.root := by
        rw [ancestors_root, List.mem_singleton]
        exact hc
      simp [hcr, T.mem_ancestors_self c, T.depth_root, hdc]
    · simp only [hvr, ↓reduceIte]
      have hiff : c ∈ T.ancestors (T.parent v) ↔ c ∈ T.ancestors v := by
        rw [ancestors_of_ne T hvr, List.mem_cons]
        exact ⟨Or.inr, fun h ↦ h.resolve_left (Ne.symm hv)⟩
      have hp := T.depth_parent v hvr
      by_cases hcv : c ∈ T.ancestors v
      · have hcp : c ∈ T.ancestors (T.parent v) := hiff.mpr hcv
        have hdp_ge : 1 ≤ T.depth (T.parent v) := by
          have := T.depth_le_of_mem_ancestors hcp
          omega
        simp only [hcp, hcv, ↓reduceIte]
        omega
      · have hcp : c ∉ T.ancestors (T.parent v) := fun h ↦ hcv (hiff.mp h)
        simp only [hcp, hcv, ↓reduceIte]
        omega

/-- **Tree Centroid Lemma**: every rooted tree on a finite vertex set can be re-rooted at a
centroid `r*` whose every child subtree has size `≤ |V| / 2`. -/
theorem exists_centroid [Fintype V] [DecidableEq V] (T : RootedTree G) :
    ∃ T' : RootedTree G,
      ∀ c ∈ T'.children T'.root, 2 * (T'.descendants c).card ≤ Fintype.card V := by
  suffices h : ∀ (k : ℕ) (T : RootedTree G), (∑ v : V, T.depth v) = k →
      ∃ T' : RootedTree G,
        ∀ c ∈ T'.children T'.root, 2 * (T'.descendants c).card ≤ Fintype.card V by
    exact h _ T rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro T hk
    by_cases hall : ∀ c ∈ T.children T.root, 2 * (T.descendants c).card ≤ Fintype.card V
    · exact ⟨T, hall⟩
    · push Not at hall
      rcases hall with ⟨c, hc_mem, hbig⟩
      have hc := (T.mem_children_iff T.root c).mp hc_mem
      let T' := T.rerootStep hc.1 hc.2
      have hsum_lt : (∑ v : V, T'.depth v) < ∑ v : V, T.depth v := by
        have hpos : ∀ v ∈ T.descendants c, 1 ≤ T.depth v := by
          intro v hv
          rw [mem_descendants_iff] at hv
          have hdc : T.depth c = 1 := by
            have := T.depth_parent c hc.1; rw [hc.2, T.depth_root] at this; omega
          have := T.depth_le_of_mem_ancestors hv
          omega
        have hsplit : ∑ v : V, T'.depth v =
            (∑ v ∈ T.descendants c, (T.depth v - 1)) +
            (∑ v ∈ (T.descendants c)ᶜ, (T.depth v + 1)) := by
          rw [← Finset.sum_add_sum_compl (T.descendants c)]
          congr 1
          · refine Finset.sum_congr rfl fun v hv ↦ ?_
            simp [T', rerootStep, (T.mem_descendants_iff c v).mp hv]
          · refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hnot : c ∉ T.ancestors v := by
              rw [← T.mem_descendants_iff]; exact Finset.mem_compl.mp hv
            simp [T', rerootStep, hnot]
        have hsplit0 : ∑ v : V, T.depth v =
            (∑ v ∈ T.descendants c, T.depth v) + (∑ v ∈ (T.descendants c)ᶜ, T.depth v) :=
          (Finset.sum_add_sum_compl (T.descendants c) T.depth).symm
        have hsub1 : (∑ v ∈ T.descendants c, (T.depth v - 1)) + (T.descendants c).card =
            ∑ v ∈ T.descendants c, T.depth v := by
          have hcard : (T.descendants c).card = ∑ _v ∈ T.descendants c, (1 : ℕ) := by simp
          rw [hcard, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v hv ↦ Nat.sub_add_cancel (hpos v hv)
        have hadd1 : ∑ v ∈ (T.descendants c)ᶜ, (T.depth v + 1) =
            (∑ v ∈ (T.descendants c)ᶜ, T.depth v) + (T.descendants c)ᶜ.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        have hcompl : (T.descendants c).card + (T.descendants c)ᶜ.card = Fintype.card V :=
          Finset.card_add_card_compl _
        omega
      rw [hk] at hsum_lt
      exact ih _ hsum_lt T' rfl

/-- Restrict a `RootedTree G` to any nonempty upper-closed subset `S ⊆ V` (containing `T.root` and
closed under `T.parent`). -/
def restrictUpperClosed [DecidableEq V] (T : RootedTree G) (S : Set V)
    (hroot : T.root ∈ S) (hclosed : ∀ v ∈ S, v ≠ T.root → T.parent v ∈ S) :
    RootedTree (G.induce S) where
  root := ⟨T.root, hroot⟩
  parent v := if h : v.1 = T.root then ⟨T.root, hroot⟩ else ⟨T.parent v.1, hclosed v.1 v.2 h⟩
  depth v := T.depth v.1
  parent_root := by simp
  depth_root := T.depth_root
  adj_parent v hv := by
    have hv' : v.1 ≠ T.root := fun h ↦ hv (Subtype.ext h)
    simp only [hv', ↓reduceDIte]
    exact T.adj_parent v.1 hv'
  depth_parent v hv := by
    have hv' : v.1 ≠ T.root := fun h ↦ hv (Subtype.ext h)
    simp only [hv', ↓reduceDIte]
    exact T.depth_parent v.1 hv'

/-- Restrict a `RootedTree G` to the descendant subtree rooted at any vertex `c : V`. -/
def restrictSubtree [Fintype V] [DecidableEq V] (T : RootedTree G) (c : V) :
    RootedTree (G.induce (T.descendants c : Set V)) where
  root := ⟨c, by simp [mem_descendants_iff, T.mem_ancestors_self c]⟩
  parent v :=
    if h : v.1 = c then ⟨c, by simp [mem_descendants_iff, T.mem_ancestors_self c]⟩
    else ⟨T.parent v.1, by
      have hv_anc : c ∈ T.ancestors v.1 := (T.mem_descendants_iff c v.1).mp v.2
      have hne_r : v.1 ≠ T.root := by
        intro hr
        rw [hr, ancestors_root, List.mem_singleton] at hv_anc
        exact h (hr.trans hv_anc.symm)
      rw [ancestors_of_ne T hne_r, List.mem_cons] at hv_anc
      exact (T.mem_descendants_iff c (T.parent v.1)).mpr (hv_anc.resolve_left (Ne.symm h))⟩
  depth v := T.depth v.1 - T.depth c
  parent_root := by simp
  depth_root := Nat.sub_self _
  adj_parent v hv := by
    have hvc : v.1 ≠ c := fun h ↦ hv (Subtype.ext h)
    have hv_anc : c ∈ T.ancestors v.1 := (T.mem_descendants_iff c v.1).mp v.2
    have hne_r : v.1 ≠ T.root := by
      intro hr
      rw [hr, ancestors_root, List.mem_singleton] at hv_anc
      exact hvc (hr.trans hv_anc.symm)
    simp only [hvc, ↓reduceDIte]
    exact T.adj_parent v.1 hne_r
  depth_parent v hv := by
    have hvc : v.1 ≠ c := fun h ↦ hv (Subtype.ext h)
    have hv_anc : c ∈ T.ancestors v.1 := (T.mem_descendants_iff c v.1).mp v.2
    have hne_r : v.1 ≠ T.root := by
      intro hr
      rw [hr, ancestors_root, List.mem_singleton] at hv_anc
      exact hvc (hr.trans hv_anc.symm)
    simp only [hvc, ↓reduceDIte]
    rw [ancestors_of_ne T hne_r, List.mem_cons] at hv_anc
    have hcp : c ∈ T.ancestors (T.parent v.1) := hv_anc.resolve_left (Ne.symm hvc)
    have hle := T.depth_le_of_mem_ancestors hcp
    have hp := T.depth_parent v.1 hne_r
    omega

theorem restrictSubtree_root_val [Fintype V] [DecidableEq V] (T : RootedTree G) (c : V) :
    ((T.restrictSubtree c).root : V) = c := by
  rfl

theorem restrictSubtree_parent_val [Fintype V] [DecidableEq V] (T : RootedTree G) (c : V)
    (v : (T.descendants c : Set V)) (hv : v.1 ≠ c) :
    ((T.restrictSubtree c).parent v : V) = T.parent v.1 := by
  simp [restrictSubtree, hv]

theorem restrictSubtree_depth [Fintype V] [DecidableEq V] (T : RootedTree G) (c : V)
    (v : (T.descendants c : Set V)) :
    (T.restrictSubtree c).depth v = T.depth v.1 - T.depth c := by
  rfl

theorem ancestors_head? [DecidableEq V] (T : RootedTree G) (v : V) :
    (T.ancestors v).head? = some v := by
  by_cases hv : v = T.root
  · subst hv; rw [T.ancestors_root]; rfl
  · rw [T.ancestors_of_ne hv]; rfl

theorem ancestors_ne_nil [DecidableEq V] (T : RootedTree G) (v : V) :
    T.ancestors v ≠ [] := by
  intro h
  have := T.ancestors_head? v
  rw [h] at this
  simp at this

theorem ancestors_getLast? [DecidableEq V] (T : RootedTree G) (v : V) :
    (T.ancestors v).getLast? = some T.root := by
  induction hd : T.depth v generalizing v with
  | zero =>
    have hvr := (T.depth_eq_zero_iff v).mp hd
    subst hvr; rw [T.ancestors_root]; rfl
  | succ d ih =>
    have hne : v ≠ T.root := fun h ↦ by rw [h, T.depth_root] at hd; omega
    rw [T.ancestors_of_ne hne, List.getLast?_cons_of_ne_nil (T.ancestors_ne_nil _)]
    exact ih (T.parent v) (by have := T.depth_parent v hne; omega)

theorem depth_lt_card [Fintype V] (T : RootedTree G) (v : V) :
    T.depth v < Fintype.card V := by
  classical
  have h1 : (T.ancestors v).toFinset.card = (T.ancestors v).length :=
    List.toFinset_card_of_nodup (T.ancestors_nodup v)
  have h2 := Finset.card_le_univ (T.ancestors v).toFinset
  rw [h1, T.ancestors_length] at h2
  omega

theorem ancestors_subset_upperClosed [DecidableEq V] (T : RootedTree G)
    {S : Finset V} (hclosed : ∀ u ∈ S, u ≠ T.root → T.parent u ∈ S)
    {v : V} (hv : v ∈ S) : ∀ u ∈ T.ancestors v, u ∈ S := by
  induction hd : T.depth v generalizing v with
  | zero =>
    have hvr := (T.depth_eq_zero_iff v).mp hd
    subst hvr
    intro u hu
    rw [T.ancestors_root, List.mem_singleton] at hu
    rwa [hu]
  | succ d ih =>
    have hne : v ≠ T.root := fun h ↦ by rw [h, T.depth_root] at hd; omega
    intro u hu
    rw [T.ancestors_of_ne hne, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact hv
    · exact ih (hclosed v hv hne) (by have := T.depth_parent v hne; omega) u hu'

theorem root_mem_of_upperClosed (T : RootedTree G) {S : Finset V} (hne : S.Nonempty)
    (hclosed : ∀ u ∈ S, u ≠ T.root → T.parent u ∈ S) : T.root ∈ S := by
  classical
  rcases hne with ⟨v, hv⟩
  exact T.ancestors_subset_upperClosed hclosed hv T.root (T.root_mem_ancestors v)

end RootedTree

end RootedTrees

/-! ### 2. Appendix A Algorithm 2 (`alg:tokencluster`): Token Clustering -/

section TokenCluster

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a : ℕ}

private def compTop (T : RootedTree G) (M : Finset V) (v : V) : V :=
  if _h : v ≠ T.root ∧ T.parent v ∈ M then compTop T M (T.parent v) else v
termination_by T.depth v
decreasing_by exact T.depth_parent_lt _h.1

private theorem compTop_mem (T : RootedTree G) (M : Finset V) {v : V} (hv : v ∈ M) :
    compTop T M v ∈ M := by
  induction hd : T.depth v generalizing v with
  | zero =>
    have hvr := (T.depth_eq_zero_iff v).mp hd
    subst hvr; rw [compTop]; simp [hv]
  | succ d ih =>
    rw [compTop]
    split_ifs with h
    · exact ih h.2 (by have := T.depth_parent v h.1; omega)
    · exact hv

private theorem compTop_depth_le (T : RootedTree G) (M : Finset V) (v : V) :
    T.depth (compTop T M v) ≤ T.depth v := by
  induction hd : T.depth v generalizing v with
  | zero =>
    have hvr := (T.depth_eq_zero_iff v).mp hd
    subst hvr; rw [compTop]; simp [T.depth_root]
  | succ d ih =>
    rw [compTop]
    split_ifs with h
    · have hp := T.depth_parent v h.1
      have := ih (T.parent v) (by omega)
      omega
    · omega

private theorem compTop_parent_not_mem (T : RootedTree G) (M : Finset V) (v : V)
    (hne : compTop T M v ≠ T.root) : T.parent (compTop T M v) ∉ M := by
  induction hd : T.depth v generalizing v with
  | zero =>
    have hvr := (T.depth_eq_zero_iff v).mp hd
    subst hvr; rw [compTop] at hne; simp at hne
  | succ d ih =>
    rw [compTop] at hne ⊢
    split_ifs at hne ⊢ with h
    · exact ih (T.parent v) hne (by have := T.depth_parent v h.1; omega)
    · intro hp; exact h ⟨hne, hp⟩

private theorem compTop_eq_self_of_parent_not_mem (T : RootedTree G) (M : Finset V) {v : V}
    (hp : T.parent v ∉ M) : compTop T M v = v := by
  rw [compTop]
  split_ifs with h
  · exact (hp h.2).elim
  · rfl

private def compPath (T : RootedTree G) (M : Finset V) (v : V) : List V :=
  if _h : v ≠ T.root ∧ T.parent v ∈ M then v :: compPath T M (T.parent v) else [v]
termination_by T.depth v
decreasing_by exact T.depth_parent_lt _h.1

private theorem compPath_mem_M (T : RootedTree G) (M : Finset V) {v : V} (hv : v ∈ M) :
    ∀ u ∈ compPath T M v,
      u ∈ M ∧ compTop T M u = compTop T M v ∧ T.depth u ≤ T.depth v ∧ u ∈ T.ancestors v := by
  induction hd : T.depth v generalizing v with
  | zero =>
    have hvr := (T.depth_eq_zero_iff v).mp hd
    subst hvr
    intro u hu
    rw [compPath] at hu
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceDIte, List.mem_singleton] at hu
    subst hu
    exact ⟨hv, rfl, by omega, T.mem_ancestors_self _⟩
  | succ d ih =>
    intro u hu
    rw [compPath] at hu
    split_ifs at hu with h
    · rw [List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact ⟨hv, rfl, by omega, T.mem_ancestors_self _⟩
      · have hp := T.depth_parent v h.1
        obtain ⟨h1, h2, h3, h4⟩ := ih h.2 (by omega) u hu'
        have htop : compTop T M v = compTop T M (T.parent v) := by
          rw [compTop]; simp [h.1, h.2]
        exact ⟨h1, h2.trans htop.symm, by omega,
          by rw [T.ancestors_of_ne h.1]; exact List.mem_cons_of_mem _ h4⟩
    · rw [List.mem_singleton] at hu
      subst hu
      exact ⟨hv, rfl, by omega, T.mem_ancestors_self _⟩

private theorem compPath_head_last_nodup_adj (T : RootedTree G) (M : Finset V) (v : V) :
    (compPath T M v).Nodup ∧
    (compPath T M v) ≠ [] ∧
    (compPath T M v).head? = some v ∧
    (compPath T M v).getLast? = some (compTop T M v) ∧
    ∀ (i : ℕ) (hi : i + 1 < (compPath T M v).length),
      G.Adj ((compPath T M v)[i]'(by omega)) (compPath T M v)[i + 1] := by
  induction hd : T.depth v generalizing v with
  | zero =>
    have hvr := (T.depth_eq_zero_iff v).mp hd
    subst hvr
    have hp : compPath T M T.root = [T.root] := by rw [compPath]; simp
    have ht : compTop T M T.root = T.root := by rw [compTop]; simp
    refine ⟨by rw [hp]; exact List.nodup_singleton _, by rw [hp]; exact List.cons_ne_nil _ _,
      by rw [hp]; rfl, by rw [hp, ht]; rfl, fun i hi ↦ ?_⟩
    simp only [hp, List.length_singleton] at hi
    omega
  | succ d ih =>
    have hp_eq : compPath T M v =
        if h : v ≠ T.root ∧ T.parent v ∈ M then v :: compPath T M (T.parent v) else [v] := by
      rw [compPath]
    have ht_eq : compTop T M v =
        if h : v ≠ T.root ∧ T.parent v ∈ M then compTop T M (T.parent v) else v := by
      rw [compTop]
    split_ifs at hp_eq ht_eq with h
    · have hdp := T.depth_parent v h.1
      obtain ⟨hnd, hne, hhead, hlast, hadj⟩ := ih (T.parent v) (by omega)
      have hv_not : v ∉ compPath T M (T.parent v) := by
        intro hm
        have h3 := (compPath_mem_M T M h.2 v hm).2.2.1
        omega
      refine ⟨by rw [hp_eq]; exact List.nodup_cons.mpr ⟨hv_not, hnd⟩,
        by rw [hp_eq]; exact List.cons_ne_nil _ _,
        by rw [hp_eq]; rfl,
        by rw [hp_eq, ht_eq, List.getLast?_cons_of_ne_nil hne]; exact hlast, ?_⟩
      intro i hi
      simp only [hp_eq] at hi ⊢
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have h0 : (compPath T M (T.parent v))[0]'(by simp at hi; omega) = T.parent v := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp at hi; omega),
            Option.some.injEq] at hhead
          exact hhead
        rw [h0]
        exact T.adj_parent v h.1
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact hadj i (by simp only [List.length_cons] at hi; omega)
    · refine ⟨by rw [hp_eq]; exact List.nodup_singleton _,
        by rw [hp_eq]; exact List.cons_ne_nil _ _,
        by rw [hp_eq]; rfl, by rw [hp_eq, ht_eq]; rfl, fun i hi ↦ ?_⟩
      simp only [hp_eq, List.length_singleton] at hi
      omega

private theorem compPath_subset_of_upper (T : RootedTree G) (M M' : Finset V) {v : V}
    (hv : v ∈ M) (hkeep : ∀ u ∈ compPath T M v, u ∈ M')
    (hnext : compTop T M v ≠ T.root → T.parent (compTop T M v) ∈ M') :
    T.depth (compTop T M' v) ≤ T.depth (compTop T M v) - 1 ∨ compTop T M v = T.root := by
  by_cases hr : compTop T M v = T.root
  · exact Or.inr hr
  · left
    have hreach : ∀ u, u ∈ M → (∀ x ∈ compPath T M u, x ∈ M') →
        compTop T M' u = compTop T M' (compTop T M u) := by
      intro u hu
      induction hdu : T.depth u generalizing u with
      | zero =>
        have hur := (T.depth_eq_zero_iff u).mp hdu
        subst hur
        intro _
        have : compTop T M T.root = T.root := by rw [compTop]; simp
        rw [this]
      | succ d ih =>
        intro hk
        have hp_eq : compPath T M u =
            if h : u ≠ T.root ∧ T.parent u ∈ M then u :: compPath T M (T.parent u) else [u] := by
          rw [compPath]
        have ht_eq : compTop T M u =
            if h : u ≠ T.root ∧ T.parent u ∈ M then compTop T M (T.parent u) else u := by
          rw [compTop]
        split_ifs at hp_eq ht_eq with h
        · have hp_mem' : T.parent u ∈ M' := by
            apply hk
            rw [hp_eq]
            apply List.mem_cons_of_mem
            exact List.mem_of_head? (compPath_head_last_nodup_adj T M (T.parent u)).2.2.1
          have htop' : compTop T M' u = compTop T M' (T.parent u) := by
            rw [compTop]; simp [h.1, hp_mem']
          rw [htop', ht_eq]
          exact ih (T.parent u) h.2 (by have := T.depth_parent u h.1; omega)
            (fun x hx ↦ hk x (by rw [hp_eq]; exact List.mem_cons_of_mem _ hx))
        · rw [ht_eq]
    rw [hreach v hv hkeep]
    have hstep : compTop T M' (compTop T M v) = compTop T M' (T.parent (compTop T M v)) := by
      rw [compTop]; simp [hr, hnext hr]
    rw [hstep]
    have hle := compTop_depth_le T M' (T.parent (compTop T M v))
    have hdp := T.depth_parent (compTop T M v) hr
    omega

/-- One parallel step of **Appendix A Algorithm 2 (`alg:tokencluster`)**. -/
private noncomputable def tokenClusterStep [Fintype V] (T : RootedTree G) (s : Fin a)
    (M : Finset V) :
    { full : FullSwapProtocol G a //
      full.length = 5 ∧ full.interDepth = 2 ∧
      (∀ v, ∀ k : Fin (a + 1), k ≠ 0 → k ≠ s.succ → full.eval (v, k) = (v, k)) ∧
      (∀ v ∈ M, (full.eval (v, 0)).2 = 0) ∧
      let M' := M.image (fun v ↦ (full.eval (v, 0)).1)
      ∀ u ∈ M', T.depth (compTop T M' u) ≤ M.sup (fun v ↦ T.depth (compTop T M v)) - 1 } := by
  classical
  let activeParents : Finset V := Finset.univ.filter fun p ↦
    p ∉ M ∧ ∃ c ∈ M, c ≠ T.root ∧ T.parent c = p
  have hchild : ∀ p ∈ activeParents, ∃ c ∈ M, c ≠ T.root ∧ T.parent c = p :=
    fun p hp ↦ (Finset.mem_filter.mp hp).2.2
  let chosenChild (p : V) : V :=
    if hp : p ∈ activeParents then (hchild p hp).choose else T.root
  have hchosen_spec : ∀ {p : V} (hp : p ∈ activeParents),
      chosenChild p ∈ M ∧ chosenChild p ≠ T.root ∧ T.parent (chosenChild p) = p := by
    intro p hp
    simp only [chosenChild, hp, ↓reduceDIte]
    exact (hchild p hp).choose_spec
  have hchosen_top : ∀ {p : V} (hp : p ∈ activeParents),
      compTop T M (chosenChild p) = chosenChild p := by
    intro p hp
    have hsp := hchosen_spec hp
    exact compTop_eq_self_of_parent_not_mem T M
      (by rw [hsp.2.2]; exact (Finset.mem_filter.mp hp).2.1)
  let compOf (p : V) : Finset V := M.filter fun v ↦ compTop T M v = chosenChild p
  have hcomp_ne : ∀ {p : V} (hp : p ∈ activeParents), (compOf p).Nonempty := fun {p} hp ↦
    ⟨chosenChild p, Finset.mem_filter.mpr ⟨(hchosen_spec hp).1, hchosen_top hp⟩⟩
  let chosenLeaf (p : V) : V :=
    if hp : p ∈ activeParents then
      ((compOf p).exists_max_image T.depth (hcomp_ne hp)).choose
    else T.root
  have hleaf_spec : ∀ {p : V} (hp : p ∈ activeParents),
      chosenLeaf p ∈ M ∧ compTop T M (chosenLeaf p) = chosenChild p ∧
      ∀ v ∈ M, compTop T M v = chosenChild p → T.depth v ≤ T.depth (chosenLeaf p) := by
    intro p hp
    simp only [chosenLeaf, hp, ↓reduceDIte]
    have hsp := ((compOf p).exists_max_image T.depth (hcomp_ne hp)).choose_spec
    have hmem := Finset.mem_filter.mp hsp.1
    exact ⟨hmem.1, hmem.2, fun v hv htv ↦ hsp.2 v (Finset.mem_filter.mpr ⟨hv, htv⟩)⟩
  let mkPath (p : V) : List V := compPath T M (chosenLeaf p) ++ [p]
  let ps : List (List V) := activeParents.toList.map mkPath
  have hpath_nodup : ∀ {p : V} (hp : p ∈ activeParents), (mkPath p).Nodup := by
    intro p hp
    have hsp := compPath_head_last_nodup_adj T M (chosenLeaf p)
    rw [List.nodup_append]
    refine ⟨hsp.1, List.nodup_singleton p, fun u hu q hq heq ↦ ?_⟩
    rw [List.mem_singleton] at hq
    subst hq; subst heq
    exact (Finset.mem_filter.mp hp).2.1 (compPath_mem_M T M (hleaf_spec hp).1 u hu).1
  have hps_nodup : ps.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      rw [List.mem_map] at hl
      rcases hl with ⟨p, hp, rfl⟩
      exact hpath_nodup (Finset.mem_toList.mp hp)
    · rw [List.pairwise_map]
      refine (Finset.nodup_toList activeParents).pairwise_of_forall_ne ?_
      intro p₁ hp₁ p₂ hp₂ hne u hu₁ hu₂
      have hp₁' := Finset.mem_toList.mp hp₁
      have hp₂' := Finset.mem_toList.mp hp₂
      rw [List.mem_append, List.mem_singleton] at hu₁ hu₂
      rcases hu₁ with hu₁ | rfl <;> rcases hu₂ with hu₂ | h2
      · have ht1 := (compPath_mem_M T M (hleaf_spec hp₁').1 u hu₁).2.1
        have ht2 := (compPath_mem_M T M (hleaf_spec hp₂').1 u hu₂).2.1
        rw [(hleaf_spec hp₁').2.1] at ht1
        rw [(hleaf_spec hp₂').2.1] at ht2
        have hce : chosenChild p₁ = chosenChild p₂ := ht1.symm.trans ht2
        apply hne
        rw [← (hchosen_spec hp₁').2.2, ← (hchosen_spec hp₂').2.2, hce]
      · subst h2
        exact (Finset.mem_filter.mp hp₂').2.1 (compPath_mem_M T M (hleaf_spec hp₁').1 _ hu₁).1
      · exact (Finset.mem_filter.mp hp₁').2.1 (compPath_mem_M T M (hleaf_spec hp₂').1 _ hu₂).1
      · exact hne h2
  have hps_adj : ∀ l ∈ ps, ∀ (i : ℕ) (hi : i + 1 < l.length),
      G.Adj (l[i]'(by omega)) l[i + 1] := by
    intro l hl i hi
    rw [List.mem_map] at hl
    rcases hl with ⟨p, hp, rfl⟩
    have hp' := Finset.mem_toList.mp hp
    have hsp := compPath_head_last_nodup_adj T M (chosenLeaf p)
    have hlen_pos : 0 < (compPath T M (chosenLeaf p)).length := List.length_pos_of_ne_nil hsp.2.1
    dsimp only [mkPath] at hi ⊢
    by_cases hlt : i + 1 < (compPath T M (chosenLeaf p)).length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact hsp.2.2.2.2 i hlt
    · have hi_eq : i = (compPath T M (chosenLeaf p)).length - 1 := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hlast : (compPath T M (chosenLeaf p))[i]'(by omega) = chosenChild p := by
        have hl' := hsp.2.2.2.1
        rw [List.getLast?_eq_getElem?] at hl'
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hl'
        simpa [hi_eq, (hleaf_spec hp').2.1] using hl'
      have hidx0 : i + 1 - (compPath T M (chosenLeaf p)).length = 0 := by omega
      simp only [hlast, hidx0, List.getElem_cons_zero]
      have hcs := hchosen_spec hp'
      have ha := T.adj_parent (chosenChild p) hcs.2.1
      rwa [hcs.2.2] at ha
  let full := trainAdvanceFull G s ps hps_nodup hps_adj
  refine ⟨full, trainAdvanceFull_length G s ps hps_nodup hps_adj,
    trainAdvanceFull_interDepth G s ps hps_nodup hps_adj,
    fun v k hk0 hks ↦ trainAdvanceFull_eval_other_slot G s ps hps_nodup hps_adj v hk0 hks, ?_, ?_⟩
  · intro v hv
    by_cases hmem : v ∈ ps.flatten
    · rw [List.mem_flatten] at hmem
      rcases hmem with ⟨l, hl, hvl⟩
      rw [List.mem_map] at hl
      rcases hl with ⟨p, hp, rfl⟩
      have hp' := Finset.mem_toList.mp hp
      rw [List.mem_append, List.mem_singleton] at hvl
      rcases hvl with hvc | rfl
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvc
        have hlt : i + 1 < (mkPath p).length := by simp [mkPath]; omega
        have hev := trainAdvanceFull_eval_data G s ps hps_nodup hps_adj
          (List.mem_map.mpr ⟨p, hp, rfl⟩) hlt
        rw [List.getElem_append_left hi] at hev
        rw [hev]
      · exact ((Finset.mem_filter.mp hp').2.1 hv).elim
    · rw [trainAdvanceFull_eval_outside G s ps hps_nodup hps_adj hmem 0]
  · intro M' u hu
    have hM'_has_p : ∀ p ∈ activeParents, p ∈ M' := by
      intro p hp
      have hsp := compPath_head_last_nodup_adj T M (chosenLeaf p)
      have hlen_pos : 0 < (compPath T M (chosenLeaf p)).length := List.length_pos_of_ne_nil hsp.2.1
      have hlt : ((compPath T M (chosenLeaf p)).length - 1) + 1 < (mkPath p).length := by
        simp [mkPath]; omega
      have hev := trainAdvanceFull_eval_data G s ps hps_nodup hps_adj
        (List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩) hlt
      have hv_mem : (compPath T M (chosenLeaf p))[(compPath T M (chosenLeaf p)).length - 1]'(by
          omega) ∈ M :=
        (compPath_mem_M T M (hleaf_spec hp).1 _ (List.getElem_mem _)).1
      dsimp only [mkPath] at hev
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at hev
      have h0 : (compPath T M (chosenLeaf p)).length - 1 + 1 -
          (compPath T M (chosenLeaf p)).length = 0 := by omega
      simp only [h0, List.getElem_cons_zero] at hev
      exact Finset.mem_image.mpr ⟨_, hv_mem, congrArg Prod.fst hev⟩
    have hM'_keep : ∀ w ∈ M, (∀ p ∈ activeParents, w ≠ chosenLeaf p) → w ∈ M' := by
      intro w hw hnotleaf
      by_cases hmem : w ∈ ps.flatten
      · rw [List.mem_flatten] at hmem
        rcases hmem with ⟨l, hl, hwl⟩
        rw [List.mem_map] at hl
        rcases hl with ⟨p, hp, rfl⟩
        have hp' := Finset.mem_toList.mp hp
        rw [List.mem_append, List.mem_singleton] at hwl
        rcases hwl with hwc | rfl
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwc
          have hi_pos : 0 < i := by
            by_contra h0
            have hi0 : i = 0 := by omega
            subst hi0
            have hhead := (compPath_head_last_nodup_adj T M (chosenLeaf p)).2.2.1
            have h0eq : (compPath T M (chosenLeaf p))[0]'hi = chosenLeaf p := by
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, Option.some.injEq] at hhead
              exact hhead
            exact hnotleaf p hp' h0eq
          have hlt : (i - 1) + 1 < (mkPath p).length := by simp [mkPath]; omega
          have hev := trainAdvanceFull_eval_data G s ps hps_nodup hps_adj
            (List.mem_map.mpr ⟨p, hp, rfl⟩) hlt
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hev
          have hsub : i - 1 + 1 = i := by omega
          simp only [hsub] at hev
          have hprev_mem : (compPath T M (chosenLeaf p))[i - 1]'(by omega) ∈ M :=
            (compPath_mem_M T M (hleaf_spec hp').1 _ (List.getElem_mem _)).1
          exact Finset.mem_image.mpr ⟨_, hprev_mem, congrArg Prod.fst hev⟩
        · exact ((Finset.mem_filter.mp hp').2.1 hw).elim
      · have hev := trainAdvanceFull_eval_outside G s ps hps_nodup hps_adj hmem 0
        exact Finset.mem_image.mpr ⟨w, hw, congrArg Prod.fst hev⟩
    have hu_cases : u ∈ activeParents ∨ (u ∈ M ∧ ∀ p ∈ activeParents, u ≠ chosenLeaf p) := by
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      by_cases hmem : v ∈ ps.flatten
      · rw [List.mem_flatten] at hmem
        rcases hmem with ⟨l, hl, hvl⟩
        rw [List.mem_map] at hl
        rcases hl with ⟨p, hp, rfl⟩
        have hp' := Finset.mem_toList.mp hp
        rw [List.mem_append, List.mem_singleton] at hvl
        rcases hvl with hvc | rfl
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvc
          have hlt : i + 1 < (mkPath p).length := by simp [mkPath]; omega
          have hev := trainAdvanceFull_eval_data G s ps hps_nodup hps_adj
            (List.mem_map.mpr ⟨p, hp, rfl⟩) hlt
          rw [List.getElem_append_left hi] at hev
          rw [congrArg Prod.fst hev]
          by_cases hlt' : i + 1 < (compPath T M (chosenLeaf p)).length
          · rw [List.getElem_append_left hlt']
            right
            have htd := compPath_mem_M T M (hleaf_spec hp').1 _ (List.getElem_mem hlt')
            refine ⟨htd.1, fun q hq heq ↦ ?_⟩
            have hcp := compPath_head_last_nodup_adj T M (chosenLeaf p)
            have h0eq : (compPath T M (chosenLeaf p))[0]'(by omega) = chosenLeaf p := by
              have hh := hcp.2.2.1
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega),
                Option.some.injEq] at hh
              exact hh
            have hne0 : (compPath T M (chosenLeaf p))[i + 1]'hlt' ≠ chosenLeaf p := by
              intro heq0
              have := (List.Nodup.getElem_inj_iff hcp.1).mp (heq0.trans h0eq.symm)
              omega
            have hdp_lt : T.depth ((compPath T M (chosenLeaf p))[i + 1]'hlt') <
                T.depth (chosenLeaf p) := by
              have hle := htd.2.2.1
              by_cases heqd : T.depth ((compPath T M (chosenLeaf p))[i + 1]'hlt') =
                  T.depth (chosenLeaf p)
              · exact (hne0 (T.eq_of_mem_ancestors_of_depth_eq htd.2.2.2 heqd)).elim
              · omega
            dsimp only at heq
            have htop_eq : chosenChild q = chosenChild p := by
              rw [← (hleaf_spec hq).2.1, ← heq, htd.2.1, (hleaf_spec hp').2.1]
            have hle_max := (hleaf_spec hq).2.2 (chosenLeaf p) (hleaf_spec hp').1
              ((hleaf_spec hp').2.1.trans htop_eq.symm)
            rw [← heq] at hle_max
            omega
          · left
            rw [List.getElem_append_right (by omega)]
            have h0 : i + 1 - (compPath T M (chosenLeaf p)).length = 0 := by omega
            simpa [h0] using hp'
        · exact ((Finset.mem_filter.mp hp').2.1 hv).elim
      · right
        rw [trainAdvanceFull_eval_outside G s ps hps_nodup hps_adj hmem 0]
        refine ⟨hv, fun q hq heq ↦ hmem ?_⟩
        dsimp only at heq
        rw [List.mem_flatten]
        refine ⟨mkPath q, List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩, ?_⟩
        rw [List.mem_append]
        left
        rw [heq]
        exact List.mem_of_head? (compPath_head_last_nodup_adj T M (chosenLeaf q)).2.2.1
    rcases hu_cases with hu_act | ⟨hu_M, hu_notleaf⟩
    · have hcs := hchosen_spec hu_act
      have hsup : T.depth (chosenChild u) ≤ M.sup (fun v ↦ T.depth (compTop T M v)) := by
        rw [← hchosen_top hu_act]
        exact Finset.le_sup (f := fun v ↦ T.depth (compTop T M v)) hcs.1
      have hdp := T.depth_parent (chosenChild u) hcs.2.1
      rw [hcs.2.2] at hdp
      have hle := compTop_depth_le T M' u
      omega
    · have hkeep : ∀ w ∈ compPath T M u, w ∈ M' := by
        intro w hw
        have hwm := compPath_mem_M T M hu_M w hw
        apply hM'_keep w hwm.1
        intro q hq heq
        by_cases hwu : w = u
        · exact hu_notleaf q hq (hwu.symm.trans heq)
        · have hle_max := (hleaf_spec hq).2.2 u hu_M
            (hwm.2.1.symm.trans (by rw [heq]; exact (hleaf_spec hq).2.1))
          rw [← heq] at hle_max
          have heq_d : T.depth w = T.depth u := le_antisymm hwm.2.2.1 hle_max
          exact hwu (T.eq_of_mem_ancestors_of_depth_eq hwm.2.2.2 heq_d)
      have hnext : compTop T M u ≠ T.root → T.parent (compTop T M u) ∈ M' := by
        intro hne
        apply hM'_has_p
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, compTop_parent_not_mem T M u hne,
          ⟨compTop T M u, compTop_mem T M hu_M, hne, rfl⟩⟩
      rcases compPath_subset_of_upper T M M' hu_M hkeep hnext with hle | hroot
      · have hsup : T.depth (compTop T M u) ≤ M.sup (fun v ↦ T.depth (compTop T M v)) :=
          Finset.le_sup (f := fun v ↦ T.depth (compTop T M v)) hu_M
        omega
      · have htop' : compTop T M' u = T.root := by
          have hreach : ∀ x, x ∈ M → (∀ y ∈ compPath T M x, y ∈ M') →
              compTop T M x = T.root → compTop T M' x = T.root := by
            intro x hx
            induction hdx : T.depth x generalizing x with
            | zero =>
              have hxr := (T.depth_eq_zero_iff x).mp hdx
              subst hxr; intro _ _; rw [compTop]; simp
            | succ d ihx =>
              intro hkx htx
              have hp_eq : compPath T M x =
                  if h : x ≠ T.root ∧ T.parent x ∈ M then x :: compPath T M (T.parent x)
                  else [x] := by rw [compPath]
              have ht_eq : compTop T M x =
                  if h : x ≠ T.root ∧ T.parent x ∈ M then compTop T M (T.parent x) else x := by
                rw [compTop]
              split_ifs at hp_eq ht_eq with h
              · have hpm' : T.parent x ∈ M' := hkx _ (by
                  rw [hp_eq]
                  exact List.mem_cons_of_mem _
                    (List.mem_of_head? (compPath_head_last_nodup_adj T M (T.parent x)).2.2.1))
                rw [compTop, dite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨h.1, hpm'⟩).elim]
                exact ihx (T.parent x) h.2 (by have := T.depth_parent x h.1; omega)
                  (fun y hy ↦ hkx y (by rw [hp_eq]; exact List.mem_cons_of_mem _ hy))
                  (ht_eq.symm.trans htx)
              · exfalso
                have hne : x ≠ T.root := fun hxr ↦ by rw [hxr, T.depth_root] at hdx; omega
                exact hne (ht_eq.symm.trans htx)
          exact hreach u hu_M hkeep hroot
        rw [htop', T.depth_root]
        exact Nat.zero_le _

/-- **Appendix A, Algorithm 2 (`alg:tokencluster`)**: gathers any subset `M` of marked data tokens
into an upper-closed connected subtree containing `T.root` in full gate depth `≤ 5 * maxDepth`
(inter-vertex swap depth `≤ 2 * maxDepth`), leaving every ancilla slot `k ∉ {0, s.succ}` untouched.
-/
noncomputable def tokenClusterFull [Fintype V] (T : RootedTree G) (s : Fin a) (M : Finset V) :
    { full : FullSwapProtocol G a //
      full.length ≤ 5 * Finset.univ.sup T.depth ∧
      full.interDepth ≤ 2 * Finset.univ.sup T.depth ∧
      (∀ v, ∀ k : Fin (a + 1), k ≠ 0 → k ≠ s.succ → full.eval (v, k) = (v, k)) ∧
      (∀ v ∈ M, (full.eval (v, 0)).2 = 0) ∧
      let M' := M.image (fun v ↦ (full.eval (v, 0)).1)
      (∀ u ∈ M', u ≠ T.root → T.parent u ∈ M') } := by
  classical
  have hrec : ∀ (d : ℕ) (M : Finset V),
      M.sup (fun v ↦ T.depth (compTop T M v)) ≤ d →
      { full : FullSwapProtocol G a //
        full.length ≤ 5 * d ∧ full.interDepth ≤ 2 * d ∧
        (∀ v, ∀ k : Fin (a + 1), k ≠ 0 → k ≠ s.succ → full.eval (v, k) = (v, k)) ∧
        (∀ v ∈ M, (full.eval (v, 0)).2 = 0) ∧
        let M' := M.image (fun v ↦ (full.eval (v, 0)).1)
        (∀ u ∈ M', u ≠ T.root → T.parent u ∈ M') } := by
    intro d
    induction d with
    | zero =>
      intro M hM
      refine ⟨[], by simp, by simp, fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp, ?_⟩
      dsimp only
      intro u hu hne
      have huM : u ∈ M := by simpa using hu
      have h0 : T.depth (compTop T M u) = 0 :=
        Nat.le_zero.mp ((Finset.le_sup (f := fun v ↦ T.depth (compTop T M v)) huM).trans hM)
      have htop_r : compTop T M u = T.root := (T.depth_eq_zero_iff _).mp h0
      have hpu : T.parent u ∈ M := by
        by_contra hnot
        exact hne ((compTop_eq_self_of_parent_not_mem T M hnot).symm.trans htop_r)
      simpa using hpu
    | succ d ih =>
      intro M hM
      let step := tokenClusterStep T s M
      let M₁ := M.image (fun v ↦ (step.1.eval (v, 0)).1)
      have hM₁_sup : M₁.sup (fun v ↦ T.depth (compTop T M₁ v)) ≤ d := by
        apply Finset.sup_le
        intro u hu
        have hstep : T.depth (compTop T M₁ u) ≤ M.sup (fun v ↦ T.depth (compTop T M v)) - 1 :=
          step.2.2.2.2.2 u hu
        omega
      let rest := ih M₁ hM₁_sup
      refine ⟨step.1 ++ rest.1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append]; have := step.2.1; have := rest.2.1; omega
      · rw [FullSwapProtocol.interDepth_append]; have := step.2.2.1; have := rest.2.2.1; omega
      · intro v k hk0 hks
        rw [FullSwapProtocol.eval_append, Equiv.trans_apply,
          step.2.2.2.1 v k hk0 hks, rest.2.2.2.1 v k hk0 hks]
      · intro v hv
        rw [FullSwapProtocol.eval_append, Equiv.trans_apply]
        have h1 := step.2.2.2.2.1 v hv
        have hpair : step.1.eval (v, 0) = ((step.1.eval (v, 0)).1, 0) := Prod.ext rfl h1
        rw [hpair]
        exact rest.2.2.2.2.1 _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
      · have hM'_eq : M.image (fun v ↦ ((step.1 ++ rest.1).eval (v, 0)).1) =
            M₁.image (fun w ↦ (rest.1.eval (w, 0)).1) := by
          ext u
          simp only [Finset.mem_image, M₁, FullSwapProtocol.eval_append, Equiv.trans_apply]
          constructor
          · rintro ⟨v, hv, rfl⟩
            have h1 := step.2.2.2.2.1 v hv
            have hpair : step.1.eval (v, 0) = ((step.1.eval (v, 0)).1, 0) := Prod.ext rfl h1
            exact ⟨(step.1.eval (v, 0)).1, ⟨v, hv, rfl⟩, by rw [← hpair]⟩
          · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
            have h1 := step.2.2.2.2.1 v hv
            have hpair : step.1.eval (v, 0) = ((step.1.eval (v, 0)).1, 0) := Prod.ext rfl h1
            exact ⟨v, hv, by rw [hpair]⟩
        rw [hM'_eq]
        exact rest.2.2.2.2.2
  refine hrec (Finset.univ.sup T.depth) M ?_
  apply Finset.sup_le
  intro v _
  exact (compTop_depth_le T M v).trans (Finset.le_sup (f := T.depth) (Finset.mem_univ v))

end TokenCluster

end Papers.arxiv_2204_04185
