module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianrong Zhou, Kun He, Jiongzhi Zheng,
   Chu-Min Li, Yanli Liu, "A Strengthened Branch and Bound Algorithm for the Maximum Common
   (Connected) Subgraph Problem", arXiv:2201.06252, https://arxiv.org/abs/2201.06252. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2201_06252.BnB

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Leaf Vertex Union Match (LUM), Theorem 1, and McSplit+LL

This module formalizes Section 4.3 (undirected graphs) and the full `McSplit+LL` algorithm from
Jianrong Zhou, Kun He, Jiongzhi Zheng, Chu-Min Li, and Yanli Liu,
*A Strengthened Branch and Bound Algorithm for the Maximum Common (Connected) Subgraph Problem*
(`arXiv:2201.06252`, `main.tex`):

* **Leaf vertices (`main.tex:434`)**: `IsLeaf`, `isLeaf_iff_degree_eq_one`, `IsLeafOf`,
  `leavesOf`, and independence of leaves sharing a parent.
* **Label-class and bidomain properties from the proof of Theorem 1 (`main.tex:441-443`)**:
  `leaf_leftLabel_eq`, `leaf_rightLabel_eq`, `leaf_leftLabel_eq_rightLabel`,
  `leaves_same_bidomain`, `canExtend_of_isLeafOf`, and `divideBidomains_leaf_eq_erasePair`
  (matching a leaf pair never splits any bidomain).
* **Theorem 1 (`main.tex:437-439`)**: single-step and simultaneous maximal leaf-union matching
  optimality preservation for both MCS (`theorem1_lum_optimality_mcs`,
  `theorem1_lum_bnb_optimality`) and MCCS (`theorem1_lum_optimality_mccs`).
* **Full `McSplit+LL` algorithm (`main.tex:137`, `384`, `588`)**: `lumMatchLeaves`,
  `mcsBnBLUM`, `mcsSolveLUM`, `mcSplitLLSolve`, and exact MCS optimality
  `mcsSolveLUM_isMCS` / `mcSplitLLSolve_isMCS`.
-/

public section

namespace Papers.arxiv_2201_06252

/-! ### Undirected Leaf Vertices (Section 4.3) -/

section Leaves

variable {V V₀ V₁ : Type*} {G : SimpleGraph V} {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}

/-- A vertex `v` in an undirected simple graph `G` is a leaf if it is adjacent to exactly one
vertex in `G` (`main.tex:434`). -/
def IsLeaf (G : SimpleGraph V) (v : V) : Prop :=
  ∃! u : V, G.Adj v u

lemma isLeaf_iff (G : SimpleGraph V) (v : V) : IsLeaf G v ↔ ∃! u : V, G.Adj v u := by rfl

/-- On a finite simple graph, a vertex is a leaf if and only if its degree equals `1`. -/
theorem isLeaf_iff_degree_eq_one [Fintype V] [DecidableRel G.Adj] (v : V) :
    IsLeaf G v ↔ G.degree v = 1 := by
  rw [isLeaf_iff, SimpleGraph.degree, Finset.card_eq_one]
  constructor
  · rintro ⟨u, huv, huniq⟩
    refine ⟨u, ?_⟩
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ huv⟩
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_, fun w hw ↦ ?_⟩
    · have : u ∈ G.neighborFinset v := by rw [hu]; exact Finset.mem_singleton_self u
      exact (SimpleGraph.mem_neighborFinset G v u).mp this
    · have : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w).mpr hw
      rw [hu] at this
      exact Finset.mem_singleton.mp this

/-- `v` is a leaf of vertex `u` in `G` if `v` is a leaf adjacent to `u` (`main.tex:434`). -/
structure IsLeafOf (G : SimpleGraph V) (u v : V) : Prop where
  /-- `u` and `v` are adjacent in `G`. -/
  adj : G.Adj u v
  /-- `v` is a leaf of `G`. -/
  isLeaf : IsLeaf G v

lemma IsLeafOf.ne {u v : V} (h : IsLeafOf G u v) : v ≠ u :=
  h.adj.ne.symm

/-- A leaf `v` of `u` is adjacent to `w` if and only if `w = u`. -/
theorem IsLeafOf.adj_iff {u v : V} (h : IsLeafOf G u v) (w : V) : G.Adj v w ↔ w = u := by
  obtain ⟨u', hvu', huniq⟩ := (isLeaf_iff G v).mp h.isLeaf
  have hu' : u = u' := huniq u h.adj.symm
  subst hu'
  exact ⟨fun hvw ↦ huniq w hvw, fun hwu ↦ hwu ▸ hvu'⟩

lemma IsLeafOf.not_adj_of_ne {u v w : V} (h : IsLeafOf G u v) (hw : w ≠ u) : ¬ G.Adj v w := by
  rw [h.adj_iff]
  exact hw

/-- Two leaves of the same vertex `u` are never adjacent. -/
theorem IsLeafOf.not_adj_of_isLeafOf {u v₁ v₂ : V} (h₁ : IsLeafOf G u v₁) (h₂ : IsLeafOf G u v₂) :
    ¬ G.Adj v₁ v₂ :=
  h₁.not_adj_of_ne h₂.ne

/-- The finite set of all leaves adjacent to `u` in a finite simple graph `G`. -/
def leavesOf [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  Finset.univ.filter (fun v ↦ G.Adj u v ∧ G.degree v = 1)

lemma mem_leavesOf_iff [Fintype V] [DecidableRel G.Adj] {u v : V} :
    v ∈ leavesOf G u ↔ IsLeafOf G u v := by
  unfold leavesOf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← isLeaf_iff_degree_eq_one]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun h ↦ ⟨h.adj, h.isLeaf⟩⟩

/-! ### Label-Class and Bidomain Properties of Leaves (Proof of Theorem 1, `main.tex:441-443`) -/

/-- If `(p, q)` is the `i`-th matched pair in a nodup sequence `matched` of matched pairs, then
every leaf `x` of `p` has label `"0...010...0"` with a single `true` at position `i`
(`main.tex:442`). -/
theorem leaf_leftLabel_getElem [DecidableRel G₀.Adj] {matched : List (V₀ × V₁)}
    (hnodup : (matched.map Prod.fst).Nodup) {i : ℕ} (hi : i < matched.length)
    {p : V₀} (hp : matched[i].1 = p) {x : V₀} (hx : IsLeafOf G₀ p x)
    (j : ℕ) (hj : j < matched.length) :
    (leftLabel G₀ matched x)[j]'(by simpa using hj) = decide (j = i) := by
  rw [leftLabel_getElem G₀ matched x j hj, decide_eq_decide, hx.adj_iff]
  constructor
  · intro hjp
    have hmap_eq : (matched.map Prod.fst)[j]'(by simpa using hj) =
        (matched.map Prod.fst)[i]'(by simpa using hi) := by
      simp [hjp, hp]
    exact (List.Nodup.getElem_inj_iff hnodup).mp hmap_eq
  · rintro rfl
    exact hp

/-- Symmetric `"0...010...0"` label characterization for any leaf `y` of `q` (`main.tex:442`). -/
theorem leaf_rightLabel_getElem [DecidableRel G₁.Adj] {matched : List (V₀ × V₁)}
    (hnodup : (matched.map Prod.snd).Nodup) {i : ℕ} (hi : i < matched.length)
    {q : V₁} (hq : matched[i].2 = q) {y : V₁} (hy : IsLeafOf G₁ q y)
    (j : ℕ) (hj : j < matched.length) :
    (rightLabel G₁ matched y)[j]'(by simpa using hj) = decide (j = i) := by
  rw [rightLabel_getElem G₁ matched y j hj, decide_eq_decide, hy.adj_iff]
  constructor
  · intro hjq
    have hmap_eq : (matched.map Prod.snd)[j]'(by simpa using hj) =
        (matched.map Prod.snd)[i]'(by simpa using hi) := by
      simp [hjq, hq]
    exact (List.Nodup.getElem_inj_iff hnodup).mp hmap_eq
  · rintro rfl
    exact hq

/-- Every leaf `x` of `p` and every leaf `y` of `q` receive the exact same label class string
whenever `(p, q)` appears at the same position `i` of `matched` (`main.tex:442`). -/
theorem leaf_leftLabel_eq_rightLabel [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    {matched : List (V₀ × V₁)} (hl : (matched.map Prod.fst).Nodup)
    (hr : (matched.map Prod.snd).Nodup) {i : ℕ} (hi : i < matched.length)
    {p : V₀} {q : V₁} (hpq : matched[i] = (p, q))
    {x : V₀} {y : V₁} (hx : IsLeafOf G₀ p x) (hy : IsLeafOf G₁ q y) :
    leftLabel G₀ matched x = rightLabel G₁ matched y := by
  refine List.ext_getElem (by simp) (fun j h₁ h₂ ↦ ?_)
  have hj : j < matched.length := by simpa using h₁
  rw [leaf_leftLabel_getElem hl hi (congrArg Prod.fst hpq) hx j hj,
    leaf_rightLabel_getElem hr hi (congrArg Prod.snd hpq) hy j hj]

/-- Unmatched candidate leaves of matched vertices `(p, q)` are always partitioned into the exact
same bidomain (`main.tex:442`). -/
theorem leaves_same_bidomain [DecidableEq V₀] [DecidableEq V₁]
    {S : CommonSubgraph G₀ G₁} {D : List (Bidomain V₀ V₁)}
    (hD : IsBidomainPartition G₀ G₁ S D) {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    {x : V₀} {y : V₁} (hx : IsLeafOf G₀ p x) (hy : IsLeafOf G₁ q y)
    (hxD : x ∈ leftUnion D) (hyD : y ∈ rightUnion D) :
    ∃ d ∈ D, x ∈ d.left ∧ y ∈ d.right := by
  refine exists_mem_same_bidomain_of_adj_iff hD hxD hyD (fun a b hab ↦ ?_)
  rw [hx.adj_iff, hy.adj_iff]
  exact ⟨fun hap ↦ S.left_unique (hap ▸ hab) hpq, fun hbq ↦ S.right_unique (hbq ▸ hab) hpq⟩

/-- Any unmatched leaf `x` of `p` and unmatched leaf `y` of `q` are always legal to match whenever
`(p, q) ∈ S.pairs` (`main.tex:442`). -/
theorem canExtend_of_isLeafOf [DecidableEq V₀] [DecidableEq V₁]
    {S : CommonSubgraph G₀ G₁} {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    {x : V₀} {y : V₁} (hx : IsLeafOf G₀ p x) (hy : IsLeafOf G₁ q y)
    (hxS : x ∉ S.dom) (hyS : y ∉ S.ran) : S.CanExtend x y := by
  rw [CommonSubgraph.canExtend_iff]
  refine ⟨hxS, hyS, fun a b hab ↦ ?_⟩
  rw [hx.adj_iff, hy.adj_iff]
  exact ⟨fun hap ↦ S.left_unique (hap ▸ hab) hpq, fun hbq ↦ S.right_unique (hbq ▸ hab) hpq⟩

/-- No remaining unmatched candidate vertex in `D` is adjacent to a leaf of an already-matched
vertex (`main.tex:442`). -/
theorem not_adj_of_mem_leftUnion_of_isLeafOf [DecidableEq V₀] [DecidableEq V₁]
    {S : CommonSubgraph G₀ G₁} {D : List (Bidomain V₀ V₁)}
    (hD : IsBidomainPartition G₀ G₁ S D) {p : V₀} (hp : p ∈ S.dom)
    {x : V₀} (hx : IsLeafOf G₀ p x) {u : V₀} (hu : u ∈ leftUnion D) :
    ¬ G₀.Adj u x := by
  obtain ⟨d, hd, hud⟩ := mem_leftUnion_iff.mp hu
  have hup : u ≠ p := fun h ↦ Finset.disjoint_left.mp (hD.disjoint_dom d hd) hud (h ▸ hp)
  rw [SimpleGraph.adj_comm, hx.adj_iff]
  exact hup

/-- Symmetric non-adjacency property for right candidate vertices and leaves of `q`
(`main.tex:442`). -/
theorem not_adj_of_mem_rightUnion_of_isLeafOf [DecidableEq V₀] [DecidableEq V₁]
    {S : CommonSubgraph G₀ G₁} {D : List (Bidomain V₀ V₁)}
    (hD : IsBidomainPartition G₀ G₁ S D) {q : V₁} (hq : q ∈ S.ran)
    {y : V₁} (hy : IsLeafOf G₁ q y) {v : V₁} (hv : v ∈ rightUnion D) :
    ¬ G₁.Adj v y := by
  obtain ⟨d, hd, hvd⟩ := mem_rightUnion_iff.mp hv
  have hvq : v ≠ q := fun h ↦ Finset.disjoint_left.mp (hD.disjoint_ran d hd) hvd (h ▸ hq)
  rw [SimpleGraph.adj_comm, hy.adj_iff]
  exact hvq

/-- **No bidomain splitting (`main.tex:442`)**: dividing a valid bidomain partition `D` by any leaf
pair `(x, y)` of matched vertices `(p, q)` produces zero new bidomains and coincides identically
with `erasePairFromBidomains D x y`. -/
theorem divideBidomains_leaf_eq_erasePair [DecidableEq V₀] [DecidableEq V₁]
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    {S : CommonSubgraph G₀ G₁} {D : List (Bidomain V₀ V₁)}
    (hD : IsBidomainPartition G₀ G₁ S D) {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    {x : V₀} {y : V₁} (hx : IsLeafOf G₀ p x) (hy : IsLeafOf G₁ q y) :
    divideBidomains G₀ G₁ D x y = erasePairFromBidomains D x y := by
  have hnoL : ∀ d ∈ D, ∀ u ∈ d.left.erase x, ¬ G₀.Adj u x := by
    intro d hd u hu
    exact not_adj_of_mem_leftUnion_of_isLeafOf hD (CommonSubgraph.fst_mem_dom hpq) hx
      (mem_leftUnion_iff.mpr ⟨d, hd, Finset.erase_subset _ _ hu⟩)
  have hnoR : ∀ d ∈ D, ∀ v ∈ d.right.erase y, ¬ G₁.Adj v y := by
    intro d hd v hv
    exact not_adj_of_mem_rightUnion_of_isLeafOf hD (CommonSubgraph.snd_mem_ran hpq) hy
      (mem_rightUnion_iff.mpr ⟨d, hd, Finset.erase_subset _ _ hv⟩)
  clear hD
  induction D with
  | nil => simp
  | cons d ds ih =>
    rw [divideBidomains_cons, erasePairFromBidomains_cons,
      divideBidomain_eq_of_no_adj (hnoL d (List.mem_cons_self ..)) (hnoR d (List.mem_cons_self ..)),
      ih (fun d' hd' ↦ hnoL d' (List.mem_cons_of_mem _ hd'))
        (fun d' hd' ↦ hnoR d' (List.mem_cons_of_mem _ hd'))]

/-- Matching a leaf pair never increases the number of bidomains in `D` (`main.tex:442`). -/
theorem length_divideBidomains_leaf_le [DecidableEq V₀] [DecidableEq V₁]
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    {S : CommonSubgraph G₀ G₁} {D : List (Bidomain V₀ V₁)}
    (hD : IsBidomainPartition G₀ G₁ S D) {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    {x : V₀} {y : V₁} (hx : IsLeafOf G₀ p x) (hy : IsLeafOf G₁ q y) :
    (divideBidomains G₀ G₁ D x y).length ≤ D.length := by
  rw [divideBidomains_leaf_eq_erasePair hD hpq hx hy]
  clear hD
  induction D with
  | nil => simp
  | cons d ds ih =>
    rw [erasePairFromBidomains_cons, List.length_append, List.length_cons]
    split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega

/-- `erasePairFromBidomains` preserves `IsBidomainPartition` for `S.insertPair x y` when `(x, y)`
are unmatched leaves of a matched pair `(p, q) ∈ S.pairs` (even if `x` or `y` is not in `D`). -/
theorem isBidomainPartition_erasePair_of_leaf [DecidableEq V₀] [DecidableEq V₁]
    {S : CommonSubgraph G₀ G₁} {D : List (Bidomain V₀ V₁)}
    (hD : IsBidomainPartition G₀ G₁ S D) {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    {x : V₀} {y : V₁} (hx : IsLeafOf G₀ p x) (hy : IsLeafOf G₁ q y)
    (hxS : x ∉ S.dom) (hyS : y ∉ S.ran) :
    IsBidomainPartition G₀ G₁
      (S.insertPair x y (canExtend_of_isLeafOf hpq hx hy hxS hyS))
      (erasePairFromBidomains D x y) := by
  classical
  have hnoL : ∀ d ∈ D, ∀ u ∈ d.left.erase x, ¬ G₀.Adj u x := by
    intro d hd u hu
    exact not_adj_of_mem_leftUnion_of_isLeafOf hD (CommonSubgraph.fst_mem_dom hpq) hx
      (mem_leftUnion_iff.mpr ⟨d, hd, Finset.erase_subset _ _ hu⟩)
  have hnoR : ∀ d ∈ D, ∀ v ∈ d.right.erase y, ¬ G₁.Adj v y := by
    intro d hd v hv
    exact not_adj_of_mem_rightUnion_of_isLeafOf hD (CommonSubgraph.snd_mem_ran hpq) hy
      (mem_rightUnion_iff.mpr ⟨d, hd, Finset.erase_subset _ _ hv⟩)
  have heq : divideBidomains G₀ G₁ D x y = erasePairFromBidomains D x y :=
    divideBidomains_leaf_eq_erasePair hD hpq hx hy
  have hdisjL : (erasePairFromBidomains D x y).Pairwise
      (fun d₁ d₂ ↦ Disjoint d₁.left d₂.left) := by
    have hp := hD.pairwise_left
    clear hD hnoL hnoR heq
    induction D with
    | nil => simp
    | cons d ds ih =>
      rw [List.pairwise_cons] at hp
      rw [erasePairFromBidomains_cons]
      split_ifs with hv
      · rw [List.singleton_append, List.pairwise_cons]
        refine ⟨fun d' hd' ↦ ?_, ih hp.2⟩
        obtain ⟨d₂, hd₂, rfl, _⟩ := mem_erasePairFromBidomains_iff.mp hd'
        exact (hp.1 d₂ hd₂).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      · simp only [List.nil_append]
        exact ih hp.2
  have hdisjR : (erasePairFromBidomains D x y).Pairwise
      (fun d₁ d₂ ↦ Disjoint d₁.right d₂.right) := by
    have hp := hD.pairwise_right
    clear hD hnoL hnoR heq hdisjL
    induction D with
    | nil => simp
    | cons d ds ih =>
      rw [List.pairwise_cons] at hp
      rw [erasePairFromBidomains_cons]
      split_ifs with hv
      · rw [List.singleton_append, List.pairwise_cons]
        refine ⟨fun d' hd' ↦ ?_, ih hp.2⟩
        obtain ⟨d₂, hd₂, rfl, _⟩ := mem_erasePairFromBidomains_iff.mp hd'
        exact (hp.1 d₂ hd₂).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      · simp only [List.nil_append]
        exact ih hp.2
  refine ⟨?_, ?_, ?_, hdisjL, hdisjR, ?_, ?_⟩
  · intro d' hd'
    obtain ⟨_, _, _, hv⟩ := mem_erasePairFromBidomains_iff.mp hd'
    exact hv
  · intro d' hd'
    obtain ⟨d, hd, rfl, _⟩ := mem_erasePairFromBidomains_iff.mp hd'
    rw [CommonSubgraph.insertPair_dom, Finset.disjoint_right]
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huS
    · exact Finset.notMem_erase _ _
    · intro hmem
      exact Finset.disjoint_left.mp (hD.disjoint_dom d hd) (Finset.erase_subset _ _ hmem) huS
  · intro d' hd'
    obtain ⟨d, hd, rfl, _⟩ := mem_erasePairFromBidomains_iff.mp hd'
    rw [CommonSubgraph.insertPair_ran, Finset.disjoint_right]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvS
    · exact Finset.notMem_erase _ _
    · intro hmem
      exact Finset.disjoint_left.mp (hD.disjoint_ran d hd) (Finset.erase_subset _ _ hmem) hvS
  · intro d' hd' u hu v hv a b hab
    obtain ⟨d, hd, rfl, _⟩ := mem_erasePairFromBidomains_iff.mp hd'
    rw [CommonSubgraph.insertPair_pairs, Finset.mem_insert, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | hab
    · simp [hnoL d hd u hu, hnoR d hd v hv]
    · exact hD.compat d hd u (Finset.erase_subset _ _ hu) v (Finset.erase_subset _ _ hv) hab
  · intro i j hij u hu v hv
    have hi_mem : (erasePairFromBidomains D x y)[i] ∈ erasePairFromBidomains D x y :=
      List.getElem_mem i.2
    have hj_mem : (erasePairFromBidomains D x y)[j] ∈ erasePairFromBidomains D x y :=
      List.getElem_mem j.2
    obtain ⟨d₁, hd₁, h₁, _⟩ := mem_erasePairFromBidomains_iff.mp hi_mem
    obtain ⟨d₂, hd₂, h₂, _⟩ := mem_erasePairFromBidomains_iff.mp hj_mem
    obtain ⟨idx₁, hidx₁, rfl⟩ := List.getElem_of_mem hd₁
    obtain ⟨idx₂, hidx₂, rfl⟩ := List.getElem_of_mem hd₂
    have hu₁ : u ∈ D[idx₁].left := by
      rw [h₁] at hu
      exact Finset.erase_subset _ _ hu
    have hv₂ : v ∈ D[idx₂].right := by
      rw [h₂] at hv
      exact Finset.erase_subset _ _ hv
    have hidx : (⟨idx₁, hidx₁⟩ : Fin D.length) ≠ ⟨idx₂, hidx₂⟩ := by
      intro heq_idx
      have hidx_eq : idx₁ = idx₂ := congrArg Fin.val heq_idx
      subst hidx_eq
      have hdisj_ij : Disjoint (erasePairFromBidomains D x y)[i].left
          (erasePairFromBidomains D x y)[j].left := by
        rw [List.pairwise_iff_getElem] at hdisjL
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact hdisjL i.1 j.1 i.2 j.2 hlt
        · exact (hdisjL j.1 i.1 j.2 i.2 hgt).symm
      rw [h₁, h₂] at hdisj_ij
      rw [h₁] at hu
      exact Finset.disjoint_left.mp hdisj_ij hu hu
    obtain ⟨a, b, hab, hne⟩ := hD.complete hidx u hu₁ v hv₂
    exact ⟨a, b, by rw [CommonSubgraph.insertPair_pairs]; exact Finset.mem_insert_of_mem hab, hne⟩

/-! ### Theorem 1: Single-Step and Simultaneous Leaf Union Match Optimality (`main.tex:437-439`) -/

/-- **Single-step leaf exchange lemma** (core engine of Theorem 1 for both MCS and MCCS):
given any common induced subgraph `T` extending `S` with `(p, q) ∈ S.pairs` and unmatched leaves
`x` of `p` and `y` of `q`, there exists a common induced subgraph `T'` extending `S ∪ {(x, y)}`
such that:
1. `|T| ≤ |T'|`,
2. every newly matched pair `(u', v') ∈ T' \ (S ∪ {(x, y)})` satisfies `u' ∈ T.dom \ S.dom` and
   `v' ∈ T.ran \ S.ran`, and
3. if `T` is connected, then `T'` is connected. -/
theorem lum_single_step_exchange [DecidableEq V₀] [DecidableEq V₁]
    {S T : CommonSubgraph G₀ G₁} (hST : S.Extends T)
    {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    {x : V₀} {y : V₁} (hx : IsLeafOf G₀ p x) (hy : IsLeafOf G₁ q y)
    (hxS : x ∉ S.dom) (hyS : y ∉ S.ran) :
    ∃ T' : CommonSubgraph G₀ G₁,
      (S.insertPair x y (canExtend_of_isLeafOf hpq hx hy hxS hyS)).Extends T' ∧
      T.size ≤ T'.size ∧
      (∀ ⦃u' : V₀⦄ ⦃v' : V₁⦄, (u', v') ∈ T'.pairs →
        (u', v') ∉ (S.insertPair x y (canExtend_of_isLeafOf hpq hx hy hxS hyS)).pairs →
        u' ∈ T.dom \ S.dom ∧ v' ∈ T.ran \ S.ran) ∧
      (T.IsConnected → T'.IsConnected) := by
  have hsubST : S.pairs ⊆ T.pairs := (CommonSubgraph.extends_iff S T).mp hST
  have hpqT : (p, q) ∈ T.pairs := hsubST hpq
  have hmem_sdiff : ∀ ⦃a : V₀⦄ ⦃b : V₁⦄, (a, b) ∈ T.pairs → (a, b) ∉ S.pairs →
      a ∈ T.dom \ S.dom ∧ b ∈ T.ran \ S.ran := by
    intro a b habT habS
    refine ⟨Finset.mem_sdiff.mpr ⟨CommonSubgraph.fst_mem_dom habT, fun haS ↦ ?_⟩,
      Finset.mem_sdiff.mpr ⟨CommonSubgraph.snd_mem_ran habT, fun hbS ↦ ?_⟩⟩
    · obtain ⟨b', hab'⟩ := CommonSubgraph.mem_dom_iff.mp haS
      have hbb' : b = b' := T.left_unique habT (hsubST hab')
      exact habS (hbb' ▸ hab')
    · obtain ⟨a', ha'b⟩ := CommonSubgraph.mem_ran_iff.mp hbS
      have haa' : a = a' := T.right_unique habT (hsubST ha'b)
      exact habS (haa' ▸ ha'b)
  by_cases hxT : x ∈ T.dom
  · obtain ⟨w, hxwT⟩ := CommonSubgraph.mem_dom_iff.mp hxT
    by_cases hyT : y ∈ T.ran
    · obtain ⟨u, huyT⟩ := CommonSubgraph.mem_ran_iff.mp hyT
      by_cases hux : u = x
      · -- Case 4a: `(x, y)` is already matched in `T`
        subst hux
        refine ⟨T, ?_, le_rfl, ?_, id⟩
        · rw [CommonSubgraph.extends_iff]
          intro pair hp
          rw [CommonSubgraph.insertPair_pairs, Finset.mem_insert] at hp
          rcases hp with rfl | hpS
          · exact huyT
          · exact hsubST hpS
        · intro u' v' huvT huvS'
          rw [CommonSubgraph.insertPair_pairs] at huvS'
          exact hmem_sdiff huvT (fun h ↦ huvS' (Finset.mem_insert_of_mem h))
      · -- Case 4b: swap `(x, w)` and `(u, y)` into `(x, y)` and `(u, w)`
        have hwy : w ≠ y := fun h ↦ hux (T.right_unique huyT (h ▸ hxwT))
        have huS : u ∉ S.dom := fun h ↦ by
          obtain ⟨v', huv'⟩ := CommonSubgraph.mem_dom_iff.mp h
          have hv'y : v' = y := T.left_unique (hsubST huv') huyT
          exact hyS (hv'y ▸ CommonSubgraph.snd_mem_ran huv')
        have hwS : w ∉ S.ran := fun h ↦ by
          obtain ⟨u', hu'w⟩ := CommonSubgraph.mem_ran_iff.mp h
          have hu'x : u' = x := T.right_unique (hsubST hu'w) hxwT
          exact hxS (hu'x ▸ CommonSubgraph.fst_mem_dom hu'w)
        have hup : u ≠ p := fun h ↦ huS (h ▸ CommonSubgraph.fst_mem_dom hpq)
        have hwq : w ≠ q := fun h ↦ hwS (h ▸ CommonSubgraph.snd_mem_ran hpq)
        set T₁ := (T.erasePair x w).erasePair u y
        have hne_pairs : (x, w) ≠ (u, y) := fun h ↦ hux (congrArg Prod.fst h).symm
        have hxy_ext : T₁.CanExtend x y := by
          rw [CommonSubgraph.canExtend_iff]
          refine ⟨?_, ?_, ?_⟩
          · intro hx1
            obtain ⟨v, hxv⟩ := CommonSubgraph.mem_dom_iff.mp hx1
            simp only [T₁, CommonSubgraph.erasePair_pairs, Finset.mem_erase] at hxv
            exact hxv.2.1 (Prod.ext rfl (T.left_unique hxv.2.2 hxwT))
          · intro hy1
            obtain ⟨a, hay⟩ := CommonSubgraph.mem_ran_iff.mp hy1
            simp only [T₁, CommonSubgraph.erasePair_pairs, Finset.mem_erase] at hay
            exact hay.1 (Prod.ext (T.right_unique hay.2.2 huyT) rfl)
          · intro a b hab
            simp only [T₁, CommonSubgraph.erasePair_pairs, Finset.mem_erase] at hab
            rw [hx.adj_iff, hy.adj_iff]
            exact ⟨fun hap ↦ T.left_unique (hap ▸ hab.2.2) hpqT,
              fun hbq ↦ T.right_unique (hbq ▸ hab.2.2) hpqT⟩
        set T₂ := T₁.insertPair x y hxy_ext
        have huw_ext : T₂.CanExtend u w := by
          rw [CommonSubgraph.canExtend_iff]
          refine ⟨?_, ?_, ?_⟩
          · intro hu2
            obtain ⟨v, huv⟩ := CommonSubgraph.mem_dom_iff.mp hu2
            simp only [T₂, T₁, CommonSubgraph.insertPair_pairs, CommonSubgraph.erasePair_pairs,
              Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq] at huv
            rcases huv with ⟨hux', _⟩ | ⟨hne1, _, huvT⟩
            · exact hux hux'
            · exact hne1 (Prod.ext rfl (T.left_unique huvT huyT))
          · intro hw2
            obtain ⟨a, haw⟩ := CommonSubgraph.mem_ran_iff.mp hw2
            simp only [T₂, T₁, CommonSubgraph.insertPair_pairs, CommonSubgraph.erasePair_pairs,
              Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq] at haw
            rcases haw with ⟨_, hwy'⟩ | ⟨_, hne2, hawT⟩
            · exact hwy hwy'
            · exact hne2 (Prod.ext (T.right_unique hawT hxwT) rfl)
          · intro a b hab
            simp only [T₂, T₁, CommonSubgraph.insertPair_pairs, CommonSubgraph.erasePair_pairs,
              Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq] at hab
            rcases hab with ⟨rfl, rfl⟩ | ⟨_, _, habT⟩
            · rw [SimpleGraph.adj_comm, hx.adj_iff, SimpleGraph.adj_comm, hy.adj_iff]
              simp [hup, hwq]
            · have ha_u : G₀.Adj u a ↔ G₁.Adj y b := T.adj_iff huyT habT
              have hb_w : G₀.Adj x a ↔ G₁.Adj w b := T.adj_iff hxwT habT
              rw [ha_u, ← hb_w, hy.adj_iff, hx.adj_iff]
              exact ⟨fun hbq ↦ T.right_unique (hbq ▸ habT) hpqT,
                fun hap ↦ T.left_unique (hap ▸ habT) hpqT⟩
        set T' := T₂.insertPair u w huw_ext
        have hT'_dom : T'.dom = T.dom := by
          ext a
          simp only [T', T₂, T₁, CommonSubgraph.mem_dom_iff, CommonSubgraph.insertPair_pairs,
            CommonSubgraph.erasePair_pairs, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
          constructor
          · rintro ⟨b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, habT⟩⟩
            · exact ⟨y, huyT⟩
            · exact ⟨w, hxwT⟩
            · exact ⟨b, habT⟩
          · rintro ⟨b, habT⟩
            by_cases hau : a = u
            · subst hau; exact ⟨w, Or.inl ⟨rfl, rfl⟩⟩
            · by_cases hax : a = x
              · subst hax; exact ⟨y, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
              · exact ⟨b, Or.inr (Or.inr ⟨fun h ↦ hau (congrArg Prod.fst h),
                  fun h ↦ hax (congrArg Prod.fst h), habT⟩)⟩
        refine ⟨T', ?_, ?_, ?_, ?_⟩
        · rw [CommonSubgraph.extends_iff]
          intro pair hp
          rw [CommonSubgraph.insertPair_pairs, Finset.mem_insert] at hp
          simp only [T', T₂, T₁, CommonSubgraph.insertPair_pairs, CommonSubgraph.erasePair_pairs,
            Finset.mem_insert, Finset.mem_erase]
          rcases hp with rfl | hpS
          · exact Or.inr (Or.inl rfl)
          · refine Or.inr (Or.inr ⟨?_, ?_, hsubST hpS⟩)
            · rintro rfl; exact huS (CommonSubgraph.fst_mem_dom hpS)
            · rintro rfl; exact hxS (CommonSubgraph.fst_mem_dom hpS)
        · rw [← T'.card_dom, ← T.card_dom, hT'_dom]
        · intro u' v' huvT' huvS'
          rw [CommonSubgraph.insertPair_pairs, Finset.mem_insert] at huvS'
          simp only [T', T₂, T₁, CommonSubgraph.insertPair_pairs, CommonSubgraph.erasePair_pairs,
            Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq] at huvT'
          rcases huvT' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, huvT⟩
          · exact ⟨Finset.mem_sdiff.mpr ⟨CommonSubgraph.fst_mem_dom huyT, huS⟩,
              Finset.mem_sdiff.mpr ⟨CommonSubgraph.snd_mem_ran hxwT, hwS⟩⟩
          · exact (huvS' (Or.inl rfl)).elim
          · exact hmem_sdiff huvT (fun h ↦ huvS' (Or.inr h))
        · intro hconn
          rw [CommonSubgraph.isConnected_iff, hT'_dom, ← CommonSubgraph.isConnected_iff]
          exact hconn
    · -- Case 2: `x ∈ T.dom` (`(x, w) ∈ T.pairs`) and `y ∉ T.ran`; replace `(x, w)` with `(x, y)`
      set T₁ := T.erasePair x w
      have hxy_ext : T₁.CanExtend x y := by
        rw [CommonSubgraph.canExtend_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro hx1
          obtain ⟨v, hxv⟩ := CommonSubgraph.mem_dom_iff.mp hx1
          simp only [T₁, CommonSubgraph.erasePair_pairs, Finset.mem_erase] at hxv
          exact hxv.1 (Prod.ext rfl (T.left_unique hxv.2 hxwT))
        · intro hy1
          obtain ⟨a, hay⟩ := CommonSubgraph.mem_ran_iff.mp hy1
          simp only [T₁, CommonSubgraph.erasePair_pairs, Finset.mem_erase] at hay
          exact hyT (CommonSubgraph.snd_mem_ran hay.2)
        · intro a b hab
          simp only [T₁, CommonSubgraph.erasePair_pairs, Finset.mem_erase] at hab
          rw [hx.adj_iff, hy.adj_iff]
          exact ⟨fun hap ↦ T.left_unique (hap ▸ hab.2) hpqT,
            fun hbq ↦ T.right_unique (hbq ▸ hab.2) hpqT⟩
      set T' := T₁.insertPair x y hxy_ext
      have hT'_dom : T'.dom = T.dom := by
        ext a
        simp only [T', T₁, CommonSubgraph.mem_dom_iff, CommonSubgraph.insertPair_pairs,
          CommonSubgraph.erasePair_pairs, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
        constructor
        · rintro ⟨b, ⟨rfl, rfl⟩ | ⟨_, habT⟩⟩
          · exact ⟨w, hxwT⟩
          · exact ⟨b, habT⟩
        · rintro ⟨b, habT⟩
          by_cases hax : a = x
          · subst hax; exact ⟨y, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨b, Or.inr ⟨fun h ↦ hax (congrArg Prod.fst h), habT⟩⟩
      refine ⟨T', ?_, ?_, ?_, ?_⟩
      · rw [CommonSubgraph.extends_iff]
        intro pair hp
        rw [CommonSubgraph.insertPair_pairs, Finset.mem_insert] at hp
        simp only [T', T₁, CommonSubgraph.insertPair_pairs, CommonSubgraph.erasePair_pairs,
          Finset.mem_insert, Finset.mem_erase]
        rcases hp with rfl | hpS
        · exact Or.inl rfl
        · refine Or.inr ⟨?_, hsubST hpS⟩
          rintro rfl; exact hxS (CommonSubgraph.fst_mem_dom hpS)
      · rw [← T'.card_dom, ← T.card_dom, hT'_dom]
      · intro u' v' huvT' huvS'
        rw [CommonSubgraph.insertPair_pairs, Finset.mem_insert] at huvS'
        simp only [T', T₁, CommonSubgraph.insertPair_pairs, CommonSubgraph.erasePair_pairs,
          Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq] at huvT'
        rcases huvT' with ⟨rfl, rfl⟩ | ⟨_, huvT⟩
        · exact (huvS' (Or.inl rfl)).elim
        · exact hmem_sdiff huvT (fun h ↦ huvS' (Or.inr h))
      · intro hconn
        rw [CommonSubgraph.isConnected_iff, hT'_dom, ← CommonSubgraph.isConnected_iff]
        exact hconn
  · by_cases hyT : y ∈ T.ran
    · -- Case 3: `x ∉ T.dom` and `y ∈ T.ran` (`(u, y) ∈ T.pairs`); replace `(u, y)` with `(x, y)`
      obtain ⟨u, huyT⟩ := CommonSubgraph.mem_ran_iff.mp hyT
      set T₁ := T.erasePair u y
      have hxy_ext : T₁.CanExtend x y := by
        rw [CommonSubgraph.canExtend_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro hx1
          obtain ⟨v, hxv⟩ := CommonSubgraph.mem_dom_iff.mp hx1
          simp only [T₁, CommonSubgraph.erasePair_pairs, Finset.mem_erase] at hxv
          exact hxT (CommonSubgraph.fst_mem_dom hxv.2)
        · intro hy1
          obtain ⟨a, hay⟩ := CommonSubgraph.mem_ran_iff.mp hy1
          simp only [T₁, CommonSubgraph.erasePair_pairs, Finset.mem_erase] at hay
          exact hay.1 (Prod.ext (T.right_unique hay.2 huyT) rfl)
        · intro a b hab
          simp only [T₁, CommonSubgraph.erasePair_pairs, Finset.mem_erase] at hab
          rw [hx.adj_iff, hy.adj_iff]
          exact ⟨fun hap ↦ T.left_unique (hap ▸ hab.2) hpqT,
            fun hbq ↦ T.right_unique (hbq ▸ hab.2) hpqT⟩
      set T' := T₁.insertPair x y hxy_ext
      have hT'_ran : T'.ran = T.ran := by
        ext b
        simp only [T', T₁, CommonSubgraph.mem_ran_iff, CommonSubgraph.insertPair_pairs,
          CommonSubgraph.erasePair_pairs, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
        constructor
        · rintro ⟨a, ⟨rfl, rfl⟩ | ⟨_, habT⟩⟩
          · exact ⟨u, huyT⟩
          · exact ⟨a, habT⟩
        · rintro ⟨a, habT⟩
          by_cases hby : b = y
          · subst hby; exact ⟨x, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨a, Or.inr ⟨fun h ↦ hby (congrArg Prod.snd h), habT⟩⟩
      refine ⟨T', ?_, ?_, ?_, ?_⟩
      · rw [CommonSubgraph.extends_iff]
        intro pair hp
        rw [CommonSubgraph.insertPair_pairs, Finset.mem_insert] at hp
        simp only [T', T₁, CommonSubgraph.insertPair_pairs, CommonSubgraph.erasePair_pairs,
          Finset.mem_insert, Finset.mem_erase]
        rcases hp with rfl | hpS
        · exact Or.inl rfl
        · refine Or.inr ⟨?_, hsubST hpS⟩
          rintro rfl; exact hyS (CommonSubgraph.snd_mem_ran hpS)
      · rw [← T'.card_ran, ← T.card_ran, hT'_ran]
      · intro u' v' huvT' huvS'
        rw [CommonSubgraph.insertPair_pairs, Finset.mem_insert] at huvS'
        simp only [T', T₁, CommonSubgraph.insertPair_pairs, CommonSubgraph.erasePair_pairs,
          Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq] at huvT'
        rcases huvT' with ⟨rfl, rfl⟩ | ⟨_, huvT⟩
        · exact (huvS' (Or.inl rfl)).elim
        · exact hmem_sdiff huvT (fun h ↦ huvS' (Or.inr h))
      · intro hconn
        rw [CommonSubgraph.isConnected_iff_ran, hT'_ran, ← CommonSubgraph.isConnected_iff_ran]
        exact hconn
    · -- Case 1: neither `x` nor `y` is matched in `T`; insert `(x, y)` directly (strictly larger)
      have hxy_ext : T.CanExtend x y := canExtend_of_isLeafOf hpqT hx hy hxT hyT
      set T' := T.insertPair x y hxy_ext
      refine ⟨T', ?_, ?_, ?_, ?_⟩
      · rw [CommonSubgraph.extends_iff]
        intro pair hp
        rw [CommonSubgraph.insertPair_pairs, Finset.mem_insert] at hp
        rw [CommonSubgraph.insertPair_pairs, Finset.mem_insert]
        rcases hp with rfl | hpS
        · exact Or.inl rfl
        · exact Or.inr (hsubST hpS)
      · rw [CommonSubgraph.insertPair_size]
        exact Nat.le_succ _
      · intro u' v' huvT' huvS'
        rw [CommonSubgraph.insertPair_pairs, Finset.mem_insert] at huvT' huvS'
        rcases huvT' with h | huvT
        · exact (huvS' (Or.inl h)).elim
        · exact hmem_sdiff huvT (fun h ↦ huvS' (Or.inr h))
      · intro hconn
        exact CommonSubgraph.isConnected_insertPair_of_adj hconn hxy_ext
          (CommonSubgraph.fst_mem_dom hpqT) hx.adj.symm

/-- Single-step candidate-extension preservation inside a bidomain partition `D`. -/
theorem lum_single_step_bnb [DecidableEq V₀] [DecidableEq V₁]
    {S T : CommonSubgraph G₀ G₁} {D : List (Bidomain V₀ V₁)}
    (hD : IsBidomainPartition G₀ G₁ S D) (hT : IsCandidateExtension S D T)
    {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    {x : V₀} {y : V₁} (hx : IsLeafOf G₀ p x) (hy : IsLeafOf G₁ q y)
    (hxS : x ∉ S.dom) (hyS : y ∉ S.ran) :
    ∃ T' : CommonSubgraph G₀ G₁,
      IsCandidateExtension (S.insertPair x y (canExtend_of_isLeafOf hpq hx hy hxS hyS))
        (erasePairFromBidomains D x y) T' ∧
      T.size ≤ T'.size ∧ (T.IsConnected → T'.IsConnected) := by
  obtain ⟨T', hS'T', hle, hnew, hconn⟩ :=
    lum_single_step_exchange hT.extends_base hpq hx hy hxS hyS
  refine ⟨T', ⟨hS'T', fun u' v' huvT' huvS' ↦ ?_⟩, hle, hconn⟩
  obtain ⟨hu'_sdiff, hv'_sdiff⟩ := hnew huvT' huvS'
  obtain ⟨hu'T, hu'S⟩ := Finset.mem_sdiff.mp hu'_sdiff
  obtain ⟨hv'T, hv'S⟩ := Finset.mem_sdiff.mp hv'_sdiff
  obtain ⟨b₀, hu'b₀⟩ := CommonSubgraph.mem_dom_iff.mp hu'T
  obtain ⟨a₀, ha₀v'⟩ := CommonSubgraph.mem_ran_iff.mp hv'T
  have hu'D : u' ∈ leftUnion D :=
    (hT.mem_candidates hu'b₀ (fun h ↦ hu'S (CommonSubgraph.fst_mem_dom h))).1
  have hv'D : v' ∈ rightUnion D :=
    (hT.mem_candidates ha₀v' (fun h ↦ hv'S (CommonSubgraph.snd_mem_ran h))).2
  have hsubS'T' : (S.insertPair x y (canExtend_of_isLeafOf hpq hx hy hxS hyS)).pairs ⊆ T'.pairs :=
    (CommonSubgraph.extends_iff _ _).mp hS'T'
  have hxyT' : (x, y) ∈ T'.pairs :=
    hsubS'T' (by rw [CommonSubgraph.insertPair_pairs]; exact Finset.mem_insert_self _ _)
  have hux : u' ≠ x := by
    intro h
    have hvy : v' = y := T'.left_unique (h ▸ huvT') hxyT'
    exact huvS' (by rw [CommonSubgraph.insertPair_pairs, h, hvy]; exact Finset.mem_insert_self _ _)
  have hvy : v' ≠ y := by
    intro h
    have hux' : u' = x := T'.right_unique (h ▸ huvT') hxyT'
    exact huvS' (by rw [CommonSubgraph.insertPair_pairs, hux', h]; exact Finset.mem_insert_self _ _)
  have hadjS : ∀ ⦃a : V₀⦄ ⦃b : V₁⦄, (a, b) ∈ S.pairs → (G₀.Adj u' a ↔ G₁.Adj v' b) := by
    intro a b hab
    exact T'.adj_iff huvT'
      (hsubS'T' (by rw [CommonSubgraph.insertPair_pairs]; exact Finset.mem_insert_of_mem hab))
  obtain ⟨d, hd, hu'd, hv'd⟩ := exists_mem_same_bidomain_of_adj_iff hD hu'D hv'D hadjS
  let d' : Bidomain V₀ V₁ := ⟨d.left.erase x, d.right.erase y⟩
  have hu'' : u' ∈ d'.left := Finset.mem_erase.mpr ⟨hux, hu'd⟩
  have hv'' : v' ∈ d'.right := Finset.mem_erase.mpr ⟨hvy, hv'd⟩
  have hd'_mem : d' ∈ erasePairFromBidomains D x y :=
    mem_erasePairFromBidomains_iff.mpr ⟨d, hd, rfl, ⟨⟨u', hu''⟩, ⟨v', hv''⟩⟩⟩
  exact ⟨mem_leftUnion_iff.mpr ⟨d', hd'_mem, hu''⟩, mem_rightUnion_iff.mpr ⟨d', hd'_mem, hv''⟩⟩

/-- Predicate stating that a list `M` of vertex pairs forms a valid pairing of distinct unmatched
leaves of `p` in `G₀` and `q` in `G₁`. -/
structure IsValidLeafPairing [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) (S : CommonSubgraph G₀ G₁)
    (p : V₀) (q : V₁) (M : List (V₀ × V₁)) : Prop where
  /-- Left vertices in `M` are pairwise distinct. -/
  nodup_left : (M.map Prod.fst).Nodup
  /-- Right vertices in `M` are pairwise distinct. -/
  nodup_right : (M.map Prod.snd).Nodup
  /-- Every pair `(x, y) ∈ M` consists of unmatched leaves of `p` and `q`. -/
  mem_leaves : ∀ ⦃x : V₀⦄ ⦃y : V₁⦄, (x, y) ∈ M →
    IsLeafOf G₀ p x ∧ IsLeafOf G₁ q y ∧ x ∉ S.dom ∧ y ∉ S.ran

/-- Simultaneously insert a valid list `M` of unmatched leaf pairs of `(p, q)` into `S`. -/
def insertLeafPairs [DecidableEq V₀] [DecidableEq V₁]
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    (S : CommonSubgraph G₀ G₁) {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs) :
    (M : List (V₀ × V₁)) → IsValidLeafPairing G₀ G₁ S p q M → CommonSubgraph G₀ G₁
  | [], _ => S
  | (x, y) :: rest, hM =>
    have hxy := hM.mem_leaves (List.mem_cons_self ..)
    let hExt := canExtend_of_isLeafOf hpq hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2
    let S' := S.insertPair x y hExt
    have hpq' : (p, q) ∈ S'.pairs := by
      rw [CommonSubgraph.insertPair_pairs]
      exact Finset.mem_insert_of_mem hpq
    have hrest : IsValidLeafPairing G₀ G₁ S' p q rest := by
      have hnl := (List.nodup_cons.mp hM.nodup_left)
      have hnr := (List.nodup_cons.mp hM.nodup_right)
      refine ⟨hnl.2, hnr.2, fun x' y' hmem ↦ ?_⟩
      have h' := hM.mem_leaves (List.mem_cons_of_mem _ hmem)
      refine ⟨h'.1, h'.2.1, ?_, ?_⟩
      · rw [CommonSubgraph.insertPair_dom, Finset.mem_insert, not_or]
        exact ⟨fun h ↦ hnl.1 (h ▸ List.mem_map.mpr ⟨(x', y'), hmem, rfl⟩), h'.2.2.1⟩
      · rw [CommonSubgraph.insertPair_ran, Finset.mem_insert, not_or]
        exact ⟨fun h ↦ hnr.1 (h ▸ List.mem_map.mpr ⟨(x', y'), hmem, rfl⟩), h'.2.2.2⟩
    insertLeafPairs S' hpq' rest hrest

/-- Iteratively erase every pair in `M` from the bidomain list `D` without splitting any
bidomain. -/
def erasePairsFromBidomains [DecidableEq V₀] [DecidableEq V₁]
    (D : List (Bidomain V₀ V₁)) : List (V₀ × V₁) → List (Bidomain V₀ V₁)
  | [] => D
  | (x, y) :: rest => erasePairsFromBidomains (erasePairFromBidomains D x y) rest

lemma insertLeafPairs_size [DecidableEq V₀] [DecidableEq V₁]
    {S : CommonSubgraph G₀ G₁} {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    (M : List (V₀ × V₁)) (hM : IsValidLeafPairing G₀ G₁ S p q M) :
    (insertLeafPairs S hpq M hM).size = S.size + M.length := by
  induction M generalizing S with
  | nil => simp [insertLeafPairs]
  | cons xy rest ih =>
    rcases xy with ⟨x, y⟩
    unfold insertLeafPairs
    dsimp only
    rw [ih, CommonSubgraph.insertPair_size, List.length_cons]
    omega

lemma insertLeafPairs_extends [DecidableEq V₀] [DecidableEq V₁]
    {S : CommonSubgraph G₀ G₁} {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    (M : List (V₀ × V₁)) (hM : IsValidLeafPairing G₀ G₁ S p q M) :
    S.Extends (insertLeafPairs S hpq M hM) := by
  induction M generalizing S with
  | nil => exact S.extends_refl
  | cons xy rest ih =>
    rcases xy with ⟨x, y⟩
    unfold insertLeafPairs
    dsimp only
    exact CommonSubgraph.extends_trans (CommonSubgraph.extends_insertPair _) (ih _ _)

/-- **Theorem 1 (Global MCS & MCCS Optimality of Leaf Vertex Union Match, `main.tex:437-439`)**:
when `(p, q)` is matched in `S`, matching any valid pairing `M` of unmatched leaves of `p` and `q`
(in particular a maximal pairing of size `min(|L₀|, |L₁|)`) preserves the optimality of both MCS
and MCCS extensions of `S`. -/
theorem theorem1_lum_optimality [DecidableEq V₀] [DecidableEq V₁]
    {S T : CommonSubgraph G₀ G₁} (hST : S.Extends T)
    {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    (M : List (V₀ × V₁)) (hM : IsValidLeafPairing G₀ G₁ S p q M) :
    ∃ T' : CommonSubgraph G₀ G₁,
      (insertLeafPairs S hpq M hM).Extends T' ∧
      T.size ≤ T'.size ∧
      (T.IsConnected → T'.IsConnected) := by
  induction M generalizing S T with
  | nil =>
    exact ⟨T, hST, le_rfl, id⟩
  | cons xy rest ih =>
    rcases xy with ⟨x, y⟩
    have hxy := hM.mem_leaves (List.mem_cons_self ..)
    obtain ⟨T₁, hS₁T₁, hle₁, _, hconn₁⟩ :=
      lum_single_step_exchange hST hpq hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2
    obtain ⟨T₂, hS₂T₂, hle₂, hconn₂⟩ := ih hS₁T₁ _ _
    exact ⟨T₂, hS₂T₂, hle₁.trans hle₂, fun hc ↦ hconn₂ (hconn₁ hc)⟩

/-- **Theorem 1 (BnB Framework Candidate-Extension Optimality, `main.tex:437-443`)**:
in a valid bidomain partition `(S, D)` with `(p, q) ∈ S.pairs`, matching any valid leaf pairing `M`
preserves `IsBidomainPartition` without splitting any bidomain and preserves optimality across all
candidate extensions of `(S, D)`. -/
theorem theorem1_lum_bnb_optimality [DecidableEq V₀] [DecidableEq V₁]
    {S : CommonSubgraph G₀ G₁} {D : List (Bidomain V₀ V₁)}
    (hD : IsBidomainPartition G₀ G₁ S D)
    {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    (M : List (V₀ × V₁)) (hM : IsValidLeafPairing G₀ G₁ S p q M) :
    IsBidomainPartition G₀ G₁ (insertLeafPairs S hpq M hM) (erasePairsFromBidomains D M) ∧
      ∀ T : CommonSubgraph G₀ G₁, IsCandidateExtension S D T →
        ∃ T' : CommonSubgraph G₀ G₁,
          IsCandidateExtension (insertLeafPairs S hpq M hM) (erasePairsFromBidomains D M) T' ∧
          T.size ≤ T'.size ∧ (T.IsConnected → T'.IsConnected) := by
  induction M generalizing S D with
  | nil =>
    exact ⟨hD, fun T hT ↦ ⟨T, hT, le_rfl, id⟩⟩
  | cons xy rest ih =>
    rcases xy with ⟨x, y⟩
    unfold insertLeafPairs erasePairsFromBidomains
    dsimp only
    have hxy := hM.mem_leaves (List.mem_cons_self ..)
    have hD₁ := isBidomainPartition_erasePair_of_leaf hD hpq hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2
    have hpq₁ : (p, q) ∈
        (S.insertPair x y (canExtend_of_isLeafOf hpq hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2)).pairs := by
      rw [CommonSubgraph.insertPair_pairs]
      exact Finset.mem_insert_of_mem hpq
    have hrest : IsValidLeafPairing G₀ G₁
        (S.insertPair x y (canExtend_of_isLeafOf hpq hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2))
        p q rest := by
      have hnl := List.nodup_cons.mp hM.nodup_left
      have hnr := List.nodup_cons.mp hM.nodup_right
      refine ⟨hnl.2, hnr.2, fun x' y' hmem ↦ ?_⟩
      have h' := hM.mem_leaves (List.mem_cons_of_mem _ hmem)
      refine ⟨h'.1, h'.2.1, ?_, ?_⟩
      · rw [CommonSubgraph.insertPair_dom, Finset.mem_insert, not_or]
        exact ⟨fun h ↦ hnl.1 (h ▸ List.mem_map.mpr ⟨(x', y'), hmem, rfl⟩), h'.2.2.1⟩
      · rw [CommonSubgraph.insertPair_ran, Finset.mem_insert, not_or]
        exact ⟨fun h ↦ hnr.1 (h ▸ List.mem_map.mpr ⟨(x', y'), hmem, rfl⟩), h'.2.2.2⟩
    have hrec := ih hD₁ hpq₁ hrest
    refine ⟨hrec.1, fun T hT ↦ ?_⟩
    obtain ⟨T₁, hT₁, hle₁, hconn₁⟩ :=
      lum_single_step_bnb hD hT hpq hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2
    obtain ⟨T₂, hT₂, hle₂, hconn₂⟩ := hrec.2 T₁ hT₁
    exact ⟨T₂, hT₂, hle₁.trans hle₂, fun hc ↦ hconn₂ (hconn₁ hc)⟩

/-- Existence of a maximal leaf pairing of exact cardinality `min(|L₀|, |L₁|)` for any sets `L₀`
and `L₁` of unmatched leaves of `p` and `q` (`main.tex:438`). -/
theorem exists_maximal_leaf_pairing [DecidableEq V₀] [DecidableEq V₁]
    {S : CommonSubgraph G₀ G₁} {p : V₀} {q : V₁}
    (L₀ : Finset V₀) (L₁ : Finset V₁)
    (hL₀ : ∀ x ∈ L₀, IsLeafOf G₀ p x ∧ x ∉ S.dom)
    (hL₁ : ∀ y ∈ L₁, IsLeafOf G₁ q y ∧ y ∉ S.ran) :
    ∃ M : List (V₀ × V₁),
      IsValidLeafPairing G₀ G₁ S p q M ∧ M.length = min L₀.card L₁.card := by
  let l₀ := L₀.toList
  let l₁ := L₁.toList
  let M := l₀.zip l₁
  have hlen : M.length = min L₀.card L₁.card := by
    simp [M, l₀, l₁]
  have hsub_l : ∀ x ∈ M.map Prod.fst, x ∈ l₀ := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨⟨a, b⟩, hab, rfl⟩
    exact (List.of_mem_zip hab).1
  have hsub_r : ∀ y ∈ M.map Prod.snd, y ∈ l₁ := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨⟨a, b⟩, hab, rfl⟩
    exact (List.of_mem_zip hab).2
  have hnodup_l : (M.map Prod.fst).Nodup := by
    have htake : M.map Prod.fst = l₀.take (min l₀.length l₁.length) := by
      refine List.ext_getElem (by simp [M]) (fun i h₁ h₂ ↦ ?_)
      simp [M]
    rw [htake]
    exact (Finset.nodup_toList L₀).take
  have hnodup_r : (M.map Prod.snd).Nodup := by
    have htake : M.map Prod.snd = l₁.take (min l₀.length l₁.length) := by
      refine List.ext_getElem (by simp [M]) (fun i h₁ h₂ ↦ ?_)
      simp [M]
    rw [htake]
    exact (Finset.nodup_toList L₁).take
  refine ⟨M, ⟨hnodup_l, hnodup_r, fun x y hxy ↦ ?_⟩, hlen⟩
  have hx0 : x ∈ L₀ := Finset.mem_toList.mp (List.of_mem_zip hxy).1
  have hy1 : y ∈ L₁ := Finset.mem_toList.mp (List.of_mem_zip hxy).2
  exact ⟨(hL₀ x hx0).1, (hL₁ y hy1).1, (hL₀ x hx0).2, (hL₁ y hy1).2⟩

/-! ### Full `McSplit+LL` Algorithm (Algorithm 1 + LSM + LUM) -/

section McSplitLL

variable {σ : Type*}

private lemma totalLeftCard_erasePairFromBidomains_le [DecidableEq V₀] [DecidableEq V₁]
    (D : List (Bidomain V₀ V₁)) (x : V₀) (y : V₁) :
    totalLeftCard (erasePairFromBidomains D x y) ≤ totalLeftCard D := by
  induction D with
  | nil => simp
  | cons d ds ih =>
    rw [erasePairFromBidomains_cons, totalLeftCard_append, totalLeftCard_cons]
    have h1 : (d.left.erase x).card ≤ d.left.card := Finset.card_erase_le
    split_ifs <;> simp only [totalLeftCard_nil, totalLeftCard_cons, Nat.add_zero] <;> omega

/-- Result bundle of applying Leaf Vertex Union Match (`lumMatchLeaves`) to `(S, D)` after matching
`(p, q)`: the extended common subgraph `S'`, the updated bidomain list `D'`, and the certified
invariants needed for recursive BnB execution. -/
structure LUMResult [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁)
    (S : CommonSubgraph G₀ G₁) (D : List (Bidomain V₀ V₁)) where
  /-- Common induced subgraph after matching all possible leaf pairs. -/
  sub : CommonSubgraph G₀ G₁
  /-- Bidomain list after removing matched leaf vertices (without splitting any bidomain). -/
  doms : List (Bidomain V₀ V₁)
  /-- `sub` extends `S`. -/
  extends_base : S.Extends sub
  /-- `doms` remains a valid bidomain partition for `sub`. -/
  partition : IsBidomainPartition G₀ G₁ sub doms
  /-- Total left cardinality does not increase. -/
  totalLeftCard_le : totalLeftCard doms ≤ totalLeftCard D
  /-- Every candidate extension of `(S, D)` admits an equal-or-larger candidate extension of
  `(sub, doms)`. -/
  preserves_opt : ∀ T : CommonSubgraph G₀ G₁, IsCandidateExtension S D T →
    ∃ T' : CommonSubgraph G₀ G₁, IsCandidateExtension sub doms T' ∧ T.size ≤ T'.size

/-- Executable greedy Leaf Vertex Union Match loop: given unmatched leaf sets `L₀` of `p` and `L₁`
of `q`, simultaneously matches `min(|L₀|, |L₁|)` leaf pairs using `H.selectLeft` and
`H.selectRight`, updating `(S, D)` in place without splitting any bidomain (`main.tex:437-443`). -/
def lumMatchLeaves [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁)
    (H : StatefulHeuristics V₀ V₁ σ) (st : σ)
    (S : CommonSubgraph G₀ G₁) (D : List (Bidomain V₀ V₁))
    (hD : IsBidomainPartition G₀ G₁ S D) {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    (L₀ : Finset V₀) (L₁ : Finset V₁)
    (hL₀ : ∀ x ∈ L₀, IsLeafOf G₀ p x ∧ x ∉ S.dom)
    (hL₁ : ∀ y ∈ L₁, IsLeafOf G₁ q y ∧ y ∉ S.ran) :
    LUMResult G₀ G₁ S D :=
  if h0 : L₀.Nonempty then
    if h1 : L₁.Nonempty then
      let x := H.selectLeft st L₀ h0
      have hx_mem : x ∈ L₀ := H.selectLeft_mem st L₀ h0
      let y := H.selectRight st x L₁ h1
      have hy_mem : y ∈ L₁ := H.selectRight_mem st x L₁ h1
      have hx := hL₀ x hx_mem
      have hy := hL₁ y hy_mem
      let hExt := canExtend_of_isLeafOf hpq hx.1 hy.1 hx.2 hy.2
      let S₁ := S.insertPair x y hExt
      let D₁ := erasePairFromBidomains D x y
      have hD₁ : IsBidomainPartition G₀ G₁ S₁ D₁ :=
        isBidomainPartition_erasePair_of_leaf hD hpq hx.1 hy.1 hx.2 hy.2
      have hpq₁ : (p, q) ∈ S₁.pairs := by
        rw [CommonSubgraph.insertPair_pairs]
        exact Finset.mem_insert_of_mem hpq
      have hL₀' : ∀ x' ∈ L₀.erase x, IsLeafOf G₀ p x' ∧ x' ∉ S₁.dom := by
        intro x' hx'
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx'
        refine ⟨(hL₀ x' hmem).1, ?_⟩
        rw [CommonSubgraph.insertPair_dom, Finset.mem_insert, not_or]
        exact ⟨hne, (hL₀ x' hmem).2⟩
      have hL₁' : ∀ y' ∈ L₁.erase y, IsLeafOf G₁ q y' ∧ y' ∉ S₁.ran := by
        intro y' hy'
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hy'
        refine ⟨(hL₁ y' hmem).1, ?_⟩
        rw [CommonSubgraph.insertPair_ran, Finset.mem_insert, not_or]
        exact ⟨hne, (hL₁ y' hmem).2⟩
      let res := lumMatchLeaves G₀ G₁ H st S₁ D₁ hD₁ hpq₁ (L₀.erase x) (L₁.erase y) hL₀' hL₁'
      { sub := res.sub
        doms := res.doms
        extends_base := CommonSubgraph.extends_trans (CommonSubgraph.extends_insertPair _)
          res.extends_base
        partition := res.partition
        totalLeftCard_le := res.totalLeftCard_le.trans
          (totalLeftCard_erasePairFromBidomains_le D x y)
        preserves_opt := fun T hT ↦ by
          obtain ⟨T₁, hT₁, hle₁, _⟩ :=
            lum_single_step_bnb hD hT hpq hx.1 hy.1 hx.2 hy.2
          obtain ⟨T₂, hT₂, hle₂⟩ := res.preserves_opt T₁ hT₁
          exact ⟨T₂, hT₂, hle₁.trans hle₂⟩ }
    else
      { sub := S
        doms := D
        extends_base := S.extends_refl
        partition := hD
        totalLeftCard_le := le_rfl
        preserves_opt := fun T hT ↦ ⟨T, hT, le_rfl⟩ }
  else
    { sub := S
      doms := D
      extends_base := S.extends_refl
      partition := hD
      totalLeftCard_le := le_rfl
      preserves_opt := fun T hT ↦ ⟨T, hT, le_rfl⟩ }
termination_by L₀.card
decreasing_by exact Finset.card_erase_lt_of_mem hx_mem

/-- `lumMatchLeaves` matches exactly `min(|L₀|, |L₁|)` leaf pairs (`main.tex:438`). -/
theorem lumMatchLeaves_size [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁)
    (H : StatefulHeuristics V₀ V₁ σ) (st : σ)
    (S : CommonSubgraph G₀ G₁) (D : List (Bidomain V₀ V₁))
    (hD : IsBidomainPartition G₀ G₁ S D) {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    (L₀ : Finset V₀) (L₁ : Finset V₁)
    (hL₀ : ∀ x ∈ L₀, IsLeafOf G₀ p x ∧ x ∉ S.dom)
    (hL₁ : ∀ y ∈ L₁, IsLeafOf G₁ q y ∧ y ∉ S.ran) :
    (lumMatchLeaves G₀ G₁ H st S D hD hpq L₀ L₁ hL₀ hL₁).sub.size =
      S.size + min L₀.card L₁.card := by
  induction hn : L₀.card using Nat.strong_induction_on generalizing S D L₀ L₁ with
  | ind n ih =>
    unfold lumMatchLeaves
    split_ifs with h0 h1
    · dsimp only
      set x := H.selectLeft st L₀ h0
      have hx_mem : x ∈ L₀ := H.selectLeft_mem st L₀ h0
      set y := H.selectRight st x L₁ h1
      have hy_mem : y ∈ L₁ := H.selectRight_mem st x L₁ h1
      have hlt : (L₀.erase x).card < n := hn ▸ Finset.card_erase_lt_of_mem hx_mem
      rw [ih (L₀.erase x).card hlt _ _ _ _ (L₀.erase x) (L₁.erase y) _ _ rfl,
        CommonSubgraph.insertPair_size]
      have hx_card : (L₀.erase x).card + 1 = L₀.card := Finset.card_erase_add_one hx_mem
      have hy_card : (L₁.erase y).card + 1 = L₁.card := Finset.card_erase_add_one hy_mem
      omega
    · have h1c : L₁.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h1)
      simp [h1c]
    · have h0c : L₀.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h0)
      rw [h0c] at hn
      subst hn
      simp

/-- Apply LUM immediately after matching `(p, q)` on `(S', D')`, matching as many candidate leaf
pairs of `p` and `q` in `D'` as possible. -/
def applyLUM [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ) (st : σ)
    (S : CommonSubgraph G₀ G₁) (D : List (Bidomain V₀ V₁))
    (hD : IsBidomainPartition G₀ G₁ S D) (p : V₀) (q : V₁) (hpq : (p, q) ∈ S.pairs) :
    LUMResult G₀ G₁ S D :=
  let L₀ := (leftUnion D).filter (fun x ↦ G₀.Adj p x ∧ G₀.degree x = 1)
  let L₁ := (rightUnion D).filter (fun y ↦ G₁.Adj q y ∧ G₁.degree y = 1)
  have hL₀ : ∀ x ∈ L₀, IsLeafOf G₀ p x ∧ x ∉ S.dom := by
    intro x hx
    obtain ⟨hxD, hadj, hdeg⟩ := Finset.mem_filter.mp hx
    obtain ⟨d, hd, hxd⟩ := mem_leftUnion_iff.mp hxD
    exact ⟨⟨hadj, (isLeaf_iff_degree_eq_one x).mpr hdeg⟩,
      Finset.disjoint_left.mp (hD.disjoint_dom d hd) hxd⟩
  have hL₁ : ∀ y ∈ L₁, IsLeafOf G₁ q y ∧ y ∉ S.ran := by
    intro y hy
    obtain ⟨hyD, hadj, hdeg⟩ := Finset.mem_filter.mp hy
    obtain ⟨d, hd, hyd⟩ := mem_rightUnion_iff.mp hyD
    exact ⟨⟨hadj, (isLeaf_iff_degree_eq_one y).mpr hdeg⟩,
      Finset.disjoint_left.mp (hD.disjoint_ran d hd) hyd⟩
  lumMatchLeaves G₀ G₁ H st S D hD hpq L₀ L₁ hL₀ hL₁

/-- Inner loop of LUM-strengthened Branch-and-Bound (`main.tex:247-256`, `437-443`). -/
def mcsBnBLUMLoop [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ)
    (D : List (Bidomain V₀ V₁)) (S_cur : CommonSubgraph G₀ G₁)
    (hD : IsBidomainPartition G₀ G₁ S_cur D) {d : Bidomain V₀ V₁} (hd : d ∈ D)
    {p : V₀} (hp : p ∈ d.left)
    (recurse : (q : V₁) → q ∈ d.right → σ → CommonSubgraph G₀ G₁ → CommonSubgraph G₀ G₁ × σ)
    (rem : Finset V₁) (hsub : rem ⊆ d.right)
    (S_best : CommonSubgraph G₀ G₁) (st : σ) : CommonSubgraph G₀ G₁ × σ :=
  if hrem : rem.Nonempty then
    let q := H.selectRight st p rem hrem
    have hq_rem : q ∈ rem := H.selectRight_mem st p rem hrem
    have hq_dr : q ∈ d.right := hsub hq_rem
    let S₁ := S_cur.insertPair p q (canExtend_of_mem_bidomain hD hd hp hq_dr)
    let D₁ := divideBidomains G₀ G₁ D p q
    let r := overEstimate D - overEstimate D₁
    let st1 := H.onMatch st p q r
    let hD₁ := isBidomainPartition_divideBidomains hD hd hp hq_dr
    let lum := applyLUM G₀ G₁ H st1 S₁ D₁ hD₁ p q
      (by rw [CommonSubgraph.insertPair_pairs]; exact Finset.mem_insert_self _ _)
    let S_best1 := if S_best.size < lum.sub.size then lum.sub else S_best
    let res1 := recurse q hq_dr st1 S_best1
    mcsBnBLUMLoop G₀ G₁ H D S_cur hD hd hp recurse (rem.erase q)
      ((Finset.erase_subset q rem).trans hsub) res1.1 res1.2
  else
    (S_best, st)
termination_by rem.card
decreasing_by exact Finset.card_erase_lt_of_mem hq_rem

/-- **LUM-strengthened Branch-and-Bound algorithm (`main.tex:233-261`, `431-443`)**:
Algorithm 1 strengthened with Leaf Vertex Union Match on every matched pair `(p, q)`. -/
def mcsBnBLUM [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ)
    (D : List (Bidomain V₀ V₁)) (S_cur : CommonSubgraph G₀ G₁)
    (hD : IsBidomainPartition G₀ G₁ S_cur D)
    (S_best : CommonSubgraph G₀ G₁) (st : σ) : CommonSubgraph G₀ G₁ × σ :=
  if hne : D = [] then
    (S_best, st)
  else if overEstimate D + S_cur.size ≤ S_best.size then
    (S_best, st)
  else
    let d := H.selectBidomain st D hne
    have hd : d ∈ D := H.selectBidomain_mem st D hne
    have hd_valid : d.IsValid := hD.valid d hd
    let p := H.selectLeft st d.left hd_valid.left_nonempty
    have hp : p ∈ d.left := H.selectLeft_mem st d.left hd_valid.left_nonempty
    let res_loop := mcsBnBLUMLoop G₀ G₁ H D S_cur hD hd hp
      (fun q hq st_next S_b ↦
        let S₁ := S_cur.insertPair p q (canExtend_of_mem_bidomain hD hd hp hq)
        let D₁ := divideBidomains G₀ G₁ D p q
        let hD₁ := isBidomainPartition_divideBidomains hD hd hp hq
        let lum := applyLUM G₀ G₁ H st_next S₁ D₁ hD₁ p q
          (by rw [CommonSubgraph.insertPair_pairs]; exact Finset.mem_insert_self _ _)
        mcsBnBLUM G₀ G₁ H lum.doms lum.sub lum.partition S_b st_next)
      d.right Finset.Subset.rfl S_best st
    mcsBnBLUM G₀ G₁ H (removeLeftVertex D p) S_cur
      (isBidomainPartition_removeLeftVertex hD p) res_loop.1 res_loop.2
termination_by totalLeftCard D
decreasing_by
  · exact Nat.lt_of_le_of_lt lum.totalLeftCard_le
      (totalLeftCard_divideBidomains_lt (G₀ := G₀) (G₁ := G₁) hd hp q)
  · exact totalLeftCard_removeLeftVertex_lt hd hp

/-- Top-level LUM-strengthened MCS solver (`main.tex:307`, `437-439`). -/
def mcsSolveLUM [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ) (st₀ : σ) : CommonSubgraph G₀ G₁ :=
  (mcsBnBLUM G₀ G₁ H (initBidomains V₀ V₁) (CommonSubgraph.empty G₀ G₁)
    (isBidomainPartition_initBidomains G₀ G₁) (CommonSubgraph.empty G₀ G₁) st₀).1

private lemma mcsBnBLUMLoop_mono [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ)
    (D : List (Bidomain V₀ V₁)) (S_cur : CommonSubgraph G₀ G₁)
    (hD : IsBidomainPartition G₀ G₁ S_cur D) {d : Bidomain V₀ V₁} (hd : d ∈ D)
    {p : V₀} (hp : p ∈ d.left)
    (recurse : (q : V₁) → q ∈ d.right → σ → CommonSubgraph G₀ G₁ → CommonSubgraph G₀ G₁ × σ)
    (hrec_mono : ∀ q hq st_next S_b, S_b.size ≤ (recurse q hq st_next S_b).1.size)
    (rem : Finset V₁) (hsub : rem ⊆ d.right)
    (S_best : CommonSubgraph G₀ G₁) (st : σ) :
    S_best.size ≤ (mcsBnBLUMLoop G₀ G₁ H D S_cur hD hd hp recurse rem hsub S_best st).1.size := by
  induction hn : rem.card using Nat.strong_induction_on generalizing rem S_best st with
  | ind n ih =>
    unfold mcsBnBLUMLoop
    split_ifs with hrem
    · dsimp only
      set q₀ := H.selectRight st p rem hrem
      have hq₀_rem : q₀ ∈ rem := H.selectRight_mem st p rem hrem
      have hq₀_dr : q₀ ∈ d.right := hsub hq₀_rem
      set S₁ := S_cur.insertPair p q₀ (canExtend_of_mem_bidomain hD hd hp hq₀_dr)
      set D₁ := divideBidomains G₀ G₁ D p q₀
      set st1 := H.onMatch st p q₀ (overEstimate D - overEstimate D₁)
      set hD₁ := isBidomainPartition_divideBidomains hD hd hp hq₀_dr
      set lum := applyLUM G₀ G₁ H st1 S₁ D₁ hD₁ p q₀
        (by rw [CommonSubgraph.insertPair_pairs]; exact Finset.mem_insert_self _ _)
      set S_best1 := if S_best.size < lum.sub.size then lum.sub else S_best
      set res1 := recurse q₀ hq₀_dr st1 S_best1
      have hbest_le1 : S_best.size ≤ S_best1.size := by
        dsimp only [S_best1]; split_ifs <;> omega
      have h1_le_res1 : S_best1.size ≤ res1.1.size := hrec_mono q₀ hq₀_dr st1 S_best1
      have hcard_lt : (rem.erase q₀).card < n := hn ▸ Finset.card_erase_lt_of_mem hq₀_rem
      exact hbest_le1.trans (h1_le_res1.trans (ih _ hcard_lt _ _ res1.1 res1.2 rfl))
    · exact le_rfl

/-- Unconditional monotonicity of `S_best` across `mcsBnBLUM`. -/
theorem mcsBnBLUM_mono [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ)
    (D : List (Bidomain V₀ V₁)) (S_cur : CommonSubgraph G₀ G₁)
    (hD : IsBidomainPartition G₀ G₁ S_cur D)
    (S_best : CommonSubgraph G₀ G₁) (st : σ) :
    S_best.size ≤ (mcsBnBLUM G₀ G₁ H D S_cur hD S_best st).1.size := by
  induction hn : totalLeftCard D using Nat.strong_induction_on generalizing D S_cur S_best st with
  | ind n ih =>
    unfold mcsBnBLUM
    split_ifs with hne hprune
    · exact le_rfl
    · exact le_rfl
    · dsimp only
      set d := H.selectBidomain st D hne
      have hd : d ∈ D := H.selectBidomain_mem st D hne
      have hd_valid : d.IsValid := hD.valid d hd
      set p := H.selectLeft st d.left hd_valid.left_nonempty
      have hp : p ∈ d.left := H.selectLeft_mem st d.left hd_valid.left_nonempty
      set res_loop := mcsBnBLUMLoop G₀ G₁ H D S_cur hD hd hp
          (fun q hq st_next S_b ↦
            let S₁ := S_cur.insertPair p q (canExtend_of_mem_bidomain hD hd hp hq)
            let D₁ := divideBidomains G₀ G₁ D p q
            let hD₁ := isBidomainPartition_divideBidomains hD hd hp hq
            let lum := applyLUM G₀ G₁ H st_next S₁ D₁ hD₁ p q
              (by rw [CommonSubgraph.insertPair_pairs]; exact Finset.mem_insert_self _ _)
            mcsBnBLUM G₀ G₁ H lum.doms lum.sub lum.partition S_b st_next)
          d.right Finset.Subset.rfl S_best st
      have hloop : S_best.size ≤ res_loop.1.size :=
        mcsBnBLUMLoop_mono H D S_cur hD hd hp _
          (fun q hq st_next S_b ↦ by
            let S₁ := S_cur.insertPair p q (canExtend_of_mem_bidomain hD hd hp hq)
            let D₁ := divideBidomains G₀ G₁ D p q
            let hD₁ := isBidomainPartition_divideBidomains hD hd hp hq
            let lum := applyLUM G₀ G₁ H st_next S₁ D₁ hD₁ p q
              (by rw [CommonSubgraph.insertPair_pairs]; exact Finset.mem_insert_self _ _)
            have hlt : totalLeftCard lum.doms < n :=
              hn ▸ Nat.lt_of_le_of_lt lum.totalLeftCard_le
                (totalLeftCard_divideBidomains_lt (G₀ := G₀) (G₁ := G₁) hd hp q)
            exact ih _ hlt lum.doms lum.sub lum.partition S_b st_next rfl)
          d.right Finset.Subset.rfl S_best st
      have hrem : res_loop.1.size ≤
          (mcsBnBLUM G₀ G₁ H (removeLeftVertex D p) S_cur
            (isBidomainPartition_removeLeftVertex hD p) res_loop.1 res_loop.2).1.size :=
        ih _ (hn ▸ totalLeftCard_removeLeftVertex_lt hd hp)
          (removeLeftVertex D p) S_cur (isBidomainPartition_removeLeftVertex hD p)
          res_loop.1 res_loop.2 rfl
      exact hloop.trans hrem

private lemma mcsBnBLUMLoop_spec [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ)
    (D : List (Bidomain V₀ V₁)) (S_cur : CommonSubgraph G₀ G₁)
    (hD : IsBidomainPartition G₀ G₁ S_cur D) {d : Bidomain V₀ V₁} (hd : d ∈ D)
    {p : V₀} (hp : p ∈ d.left)
    (recurse : (q : V₁) → q ∈ d.right → σ → CommonSubgraph G₀ G₁ → CommonSubgraph G₀ G₁ × σ)
    (hrec_mono : ∀ q hq st_next S_b, S_b.size ≤ (recurse q hq st_next S_b).1.size)
    (hrec_opt : ∀ q hq st_next S_b,
      let S₁ := S_cur.insertPair p q (canExtend_of_mem_bidomain hD hd hp hq)
      let D₁ := divideBidomains G₀ G₁ D p q
      let hD₁ := isBidomainPartition_divideBidomains hD hd hp hq
      let lum := applyLUM G₀ G₁ H st_next S₁ D₁ hD₁ p q
        (by rw [CommonSubgraph.insertPair_pairs]; exact Finset.mem_insert_self _ _)
      lum.sub.size ≤ S_b.size →
      ∀ T : CommonSubgraph G₀ G₁, IsCandidateExtension lum.sub lum.doms T →
        T.size ≤ (recurse q hq st_next S_b).1.size)
    (rem : Finset V₁) (hsub : rem ⊆ d.right)
    (S_best : CommonSubgraph G₀ G₁) (st : σ) :
    S_best.size ≤ (mcsBnBLUMLoop G₀ G₁ H D S_cur hD hd hp recurse rem hsub S_best st).1.size ∧
      ∀ q ∈ rem, ∀ T : CommonSubgraph G₀ G₁,
        IsCandidateExtension S_cur D T → (p, q) ∈ T.pairs →
        T.size ≤ (mcsBnBLUMLoop G₀ G₁ H D S_cur hD hd hp recurse rem hsub S_best st).1.size := by
  induction hn : rem.card using Nat.strong_induction_on generalizing rem S_best st with
  | ind n ih =>
    unfold mcsBnBLUMLoop
    split_ifs with hrem
    · dsimp only
      set q₀ := H.selectRight st p rem hrem
      have hq₀_rem : q₀ ∈ rem := H.selectRight_mem st p rem hrem
      have hq₀_dr : q₀ ∈ d.right := hsub hq₀_rem
      set S₁ := S_cur.insertPair p q₀ (canExtend_of_mem_bidomain hD hd hp hq₀_dr)
      set D₁ := divideBidomains G₀ G₁ D p q₀
      set st1 := H.onMatch st p q₀ (overEstimate D - overEstimate D₁)
      set hD₁ := isBidomainPartition_divideBidomains hD hd hp hq₀_dr
      set lum := applyLUM G₀ G₁ H st1 S₁ D₁ hD₁ p q₀
        (by rw [CommonSubgraph.insertPair_pairs]; exact Finset.mem_insert_self _ _)
      set S_best1 := if S_best.size < lum.sub.size then lum.sub else S_best
      set res1 := recurse q₀ hq₀_dr st1 S_best1
      have hbest_le1 : S_best.size ≤ S_best1.size := by
        dsimp only [S_best1]; split_ifs <;> omega
      have hlum_le1 : lum.sub.size ≤ S_best1.size := by
        dsimp only [S_best1]; split_ifs <;> omega
      have h1_le_res1 : S_best1.size ≤ res1.1.size := hrec_mono q₀ hq₀_dr st1 S_best1
      have hcard_lt : (rem.erase q₀).card < n := hn ▸ Finset.card_erase_lt_of_mem hq₀_rem
      have htail := ih (rem.erase q₀).card hcard_lt (rem.erase q₀)
        ((Finset.erase_subset q₀ rem).trans hsub) res1.1 res1.2 rfl
      refine ⟨hbest_le1.trans (h1_le_res1.trans htail.1), fun q hq T hT hpqT ↦ ?_⟩
      by_cases hqq₀ : q = q₀
      · subst hqq₀
        have hT₁ := isCandidateExtension_divideBidomains hD hd hp hq₀_dr hT hpqT
        obtain ⟨T', hT', hle'⟩ := lum.preserves_opt T hT₁
        exact hle'.trans ((hrec_opt q₀ hq₀_dr st1 S_best1 hlum_le1 T' hT').trans htail.1)
      · exact htail.2 q (Finset.mem_erase.mpr ⟨hqq₀, hq⟩) T hT hpqT
    · exact ⟨le_rfl, fun q hq ↦ (hrem ⟨q, hq⟩).elim⟩

/-- Exactness invariant for LUM-strengthened Branch-and-Bound (`main.tex:437-443`). -/
theorem mcsBnBLUM_spec [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ)
    (D : List (Bidomain V₀ V₁)) (S_cur : CommonSubgraph G₀ G₁)
    (hD : IsBidomainPartition G₀ G₁ S_cur D)
    (S_best : CommonSubgraph G₀ G₁) (st : σ) (hcur : S_cur.size ≤ S_best.size) :
    ∀ T : CommonSubgraph G₀ G₁, IsCandidateExtension S_cur D T →
      T.size ≤ (mcsBnBLUM G₀ G₁ H D S_cur hD S_best st).1.size := by
  induction hn : totalLeftCard D using Nat.strong_induction_on generalizing D S_cur S_best st with
  | ind n ih =>
    unfold mcsBnBLUM
    split_ifs with hne hprune
    · intro T hT
      have hbound := size_le_add_overEstimate hD hT
      rw [hne, overEstimate_nil, Nat.add_zero] at hbound
      exact hbound.trans hcur
    · intro T hT
      have hbound := size_le_add_overEstimate hD hT
      dsimp only
      omega
    · dsimp only
      set d := H.selectBidomain st D hne
      have hd : d ∈ D := H.selectBidomain_mem st D hne
      have hd_valid : d.IsValid := hD.valid d hd
      set p := H.selectLeft st d.left hd_valid.left_nonempty
      have hp : p ∈ d.left := H.selectLeft_mem st d.left hd_valid.left_nonempty
      let recFn : (q : V₁) → q ∈ d.right → σ → CommonSubgraph G₀ G₁ → CommonSubgraph G₀ G₁ × σ :=
        fun q hq st_next S_b ↦
          let S₁ := S_cur.insertPair p q (canExtend_of_mem_bidomain hD hd hp hq)
          let D₁ := divideBidomains G₀ G₁ D p q
          let hD₁ := isBidomainPartition_divideBidomains hD hd hp hq
          let lum := applyLUM G₀ G₁ H st_next S₁ D₁ hD₁ p q
            (by rw [CommonSubgraph.insertPair_pairs]; exact Finset.mem_insert_self _ _)
          mcsBnBLUM G₀ G₁ H lum.doms lum.sub lum.partition S_b st_next
      have hloop := mcsBnBLUMLoop_spec H D S_cur hD hd hp recFn
        (fun q hq st_next S_b ↦ mcsBnBLUM_mono G₀ G₁ H _ _ _ S_b st_next)
        (fun q hq st_next S_b hcb T hT ↦ by
          let S₁ := S_cur.insertPair p q (canExtend_of_mem_bidomain hD hd hp hq)
          let D₁ := divideBidomains G₀ G₁ D p q
          let hD₁ := isBidomainPartition_divideBidomains hD hd hp hq
          let lum := applyLUM G₀ G₁ H st_next S₁ D₁ hD₁ p q
            (by rw [CommonSubgraph.insertPair_pairs]; exact Finset.mem_insert_self _ _)
          have hlt : totalLeftCard lum.doms < n :=
            hn ▸ Nat.lt_of_le_of_lt lum.totalLeftCard_le
              (totalLeftCard_divideBidomains_lt (G₀ := G₀) (G₁ := G₁) hd hp q)
          exact ih _ hlt lum.doms lum.sub lum.partition S_b st_next hcb rfl T hT)
        d.right Finset.Subset.rfl S_best st
      set res_loop := mcsBnBLUMLoop G₀ G₁ H D S_cur hD hd hp recFn
        d.right Finset.Subset.rfl S_best st
      have hrem_mono : res_loop.1.size ≤
          (mcsBnBLUM G₀ G₁ H (removeLeftVertex D p) S_cur
            (isBidomainPartition_removeLeftVertex hD p) res_loop.1 res_loop.2).1.size :=
        mcsBnBLUM_mono G₀ G₁ H _ _ _ res_loop.1 res_loop.2
      have hrem_opt := ih _ (hn ▸ totalLeftCard_removeLeftVertex_lt hd hp)
        (removeLeftVertex D p) S_cur (isBidomainPartition_removeLeftVertex hD p)
        res_loop.1 res_loop.2 (hcur.trans hloop.1) rfl
      intro T hT
      by_cases hpT : p ∈ T.dom
      · obtain ⟨q, hpqT⟩ := CommonSubgraph.mem_dom_iff.mp hpT
        have hpS : p ∉ S_cur.dom := Finset.disjoint_left.mp (hD.disjoint_dom d hd) hp
        have hpqS : (p, q) ∉ S_cur.pairs := fun h ↦ hpS (CommonSubgraph.fst_mem_dom h)
        obtain ⟨hpU, hqU⟩ := hT.mem_candidates hpqT hpqS
        have hsubST : S_cur.pairs ⊆ T.pairs :=
          (CommonSubgraph.extends_iff S_cur T).mp hT.extends_base
        obtain ⟨d', hd', hpd', hqd'⟩ := exists_mem_same_bidomain_of_adj_iff hD hpU hqU
          (fun a b hab ↦ T.adj_iff hpqT (hsubST hab))
        have hd_eq : d' = d := by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd'
          obtain ⟨j, hj, hDj⟩ := List.getElem_of_mem hd
          by_contra hne_d
          have hij : (⟨i, hi⟩ : Fin D.length) ≠ ⟨j, hj⟩ := by
            intro h
            have hval : i = j := congrArg Fin.val h
            subst hval
            exact hne_d hDj
          have hdisj : Disjoint D[i].left D[j].left := by
            have hpw := hD.pairwise_left
            rw [List.pairwise_iff_getElem] at hpw
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
            · exact hpw i j hi hj hlt
            · exact (hpw j i hj hi hgt).symm
          exact Finset.disjoint_left.mp hdisj hpd' (hDj.symm ▸ hp)
        subst hd_eq
        exact (hloop.2 q hqd' T hT hpqT).trans hrem_mono
      · exact hrem_opt T (isCandidateExtension_removeLeftVertex hD hT hpT)

/-- **Exactness of LUM-strengthened Branch-and-Bound (`main.tex:437-439`)**: for any valid
branching heuristic `H`, incorporating Leaf Vertex Union Match preserves exact MCS optimality. -/
theorem mcsSolveLUM_isMCS [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (H : StatefulHeuristics V₀ V₁ σ) (st₀ : σ) :
    CommonSubgraph.IsMCS G₀ G₁ (mcsSolveLUM G₀ G₁ H st₀) := by
  rw [CommonSubgraph.isMCS_iff]
  intro T
  exact mcsBnBLUM_spec G₀ G₁ H (initBidomains V₀ V₁) (CommonSubgraph.empty G₀ G₁)
    (isBidomainPartition_initBidomains G₀ G₁) (CommonSubgraph.empty G₀ G₁) st₀ le_rfl
    T (isCandidateExtension_initBidomains T)

/-- **The proposed `McSplit+LL` algorithm (`main.tex:137`, `384`, `588`)**: McSplit Branch-and-Bound
equipped with both Long-Short Memory (LSM) branching heuristics and Leaf Vertex Union Match
(LUM). -/
noncomputable def mcSplitLLSolve [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (params : LSMParams) : CommonSubgraph G₀ G₁ :=
  mcsSolveLUM G₀ G₁ (lsmHeuristics G₀ params) (LSMState.init V₀ V₁)

/-- **`McSplit+LL` exact optimality (`main.tex:137`, `384`, `437-439`, `588`)**: `McSplit+LL`
terminates and returns an exact Maximum Common induced Subgraph of `G₀` and `G₁`. -/
theorem mcSplitLLSolve_isMCS [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (params : LSMParams) :
    CommonSubgraph.IsMCS G₀ G₁ (mcSplitLLSolve G₀ G₁ params) :=
  mcsSolveLUM_isMCS G₀ G₁ (lsmHeuristics G₀ params) (LSMState.init V₀ V₁)

end McSplitLL

end Leaves

end Papers.arxiv_2201_06252
