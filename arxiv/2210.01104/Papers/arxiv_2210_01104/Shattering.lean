module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ghaffari, "Local Computation of
   Maximal Independent Set", arXiv:2210.01104, https://arxiv.org/abs/2210.01104. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01104.LocalAnalysis
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shattering Analysis of Uncovered Connected Components (Lemma 2.14)

Formalizes Lemma 2.14 (`lem:shattering`, `main.tex:555-564`) using the metric ball bound
`SimpleGraph.card_edist_le_le` from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric`
together with the disjoint multi-vertex bound `lemma_2_13_local_analysis_disjoint`:

* Induced reachability `ReachableIn G H u w` and connected component `inducedComp G H v`, proven
  equivalent to `(G.induce (H : Set V)).Reachable`.
* Metric separation: `5 ≤ G.edist u v → Disjoint (ball2 G u) (ball2 G v)`.
* Greedy distance-5 tree extraction and Euler-tour encoding (`validTreeSets G Δ k v`), bounding
  the number of rooted size-`k` distance-5 trees by `(4 * (Δ + 1) ^ 5) ^ (k - 1)`.
* Generic shattering transfer (`shattering_tail_of_disjoint_bound`), valid for **any** random tape
  distribution `μ` (reused in `CompleteLCA.lean` for `k`-wise independent hash functions).
* **Lemma 2.14 (`lemma_2_14_shattering`)**:
  - exponential tail `Pr[|C_H(v)| > (k - 1) (Δ + 1)⁴] ≤ 2⁻ᵏ`,
  - per-vertex `ε`-bound `Pr[|C_H(v)| ≤ ⌈log₂(1/ε)⌉ (Δ + 1)⁴] ≥ 1 - ε`,
  - all-vertices w.h.p. bound `Pr[∀ v, |C_H(v)| ≤ (c + 1) ⌈log₂ n⌉ (Δ + 1)⁴] ≥ 1 - n⁻ᶜ`,
  - expected component size `𝔼[|C_H(v)|] ≤ (Δ + 1)⁴`.
-/

public section

namespace Papers.arxiv_2210_01104

open Finset

/-! ### 1. Induced Reachability, Connected Components, and 2-Hop Metric Separation -/

section ReachableInBasics

variable {V : Type*} (G : SimpleGraph V)

/-- `u` and `w` are connected by a walk in `G` whose vertices all lie in `H`. -/
def ReachableIn (H : Finset V) (u w : V) : Prop :=
  ∃ p : G.Walk u w, ∀ x ∈ p.support, x ∈ H

theorem reachableIn_iff (H : Finset V) (u w : V) :
    ReachableIn G H u w ↔ ∃ p : G.Walk u w, ∀ x ∈ p.support, x ∈ H := by
  rfl

theorem reachableIn_self {H : Finset V} {v : V} (hv : v ∈ H) : ReachableIn G H v v :=
  ⟨SimpleGraph.Walk.nil, fun x hx => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ hv⟩

theorem reachableIn_mem_left {H : Finset V} {u w : V} (h : ReachableIn G H u w) : u ∈ H := by
  obtain ⟨p, hp⟩ := h
  exact hp u p.start_mem_support

theorem reachableIn_mem_right {H : Finset V} {u w : V} (h : ReachableIn G H u w) : w ∈ H := by
  obtain ⟨p, hp⟩ := h
  exact hp w p.end_mem_support

theorem reachableIn_symm {H : Finset V} {u w : V} (h : ReachableIn G H u w) :
    ReachableIn G H w u := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.reverse, fun x hx => hp x ?_⟩
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
  exact hx

theorem reachableIn_trans {H : Finset V} {u w z : V}
    (h1 : ReachableIn G H u w) (h2 : ReachableIn G H w z) : ReachableIn G H u z := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  refine ⟨p.append q, fun x hx => ?_⟩
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
  rcases hx with hx1 | hx2
  · exact hp x hx1
  · exact hq x (List.mem_of_mem_tail hx2)

theorem reachableIn_step {H : Finset V} {u w z : V}
    (h : ReachableIn G H u w) (hadj : G.Adj w z) (hz : z ∈ H) : ReachableIn G H u z :=
  reachableIn_trans G h ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, fun x hx => by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact reachableIn_mem_right G h
    · exact hz⟩

/-- Equivalence between `ReachableIn G H` and Mathlib's `(G.induce (H : Set V)).Reachable`. -/
theorem reachableIn_iff_induce_reachable {H : Finset V} {u w : V} (hu : u ∈ H) (hw : w ∈ H) :
    ReachableIn G H u w ↔ (G.induce (H : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  constructor
  · rintro ⟨p, hp⟩
    have hlift : ∀ {a b : V} (q : G.Walk a b) (hq : ∀ x ∈ q.support, x ∈ H),
        (G.induce (H : Set V)).Reachable ⟨a, hq a q.start_mem_support⟩
          ⟨b, hq b q.end_mem_support⟩ := by
      intro a b q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj q ih =>
        intro hq
        have hq' : ∀ x ∈ q.support, x ∈ H := fun x hx =>
          hq x (List.mem_cons_of_mem a hx)
        have hstep : (G.induce (H : Set V)).Adj
            ⟨a, hq a (List.mem_cons_self)⟩ ⟨b, hq' b q.start_mem_support⟩ := hadj
        exact (SimpleGraph.Adj.reachable hstep).trans (ih hq')
    exact hlift p hp
  · rintro ⟨q⟩
    have hmap : ∀ {a b : ↑(H : Set V)} (p : (G.induce (H : Set V)).Walk a b),
        ∀ x ∈ (p.map (SimpleGraph.Embedding.induce (H : Set V)).toHom).support, x ∈ H := by
      intro a b p
      induction p with
      | @nil a =>
        intro x hx
        simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        subst hx
        exact a.2
      | @cons a b c hadj p ih =>
        intro x hx
        simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact a.2
        · exact ih x hx'
    exact ⟨q.map (SimpleGraph.Embedding.induce (H : Set V)).toHom, hmap q⟩

end ReachableInBasics

section InducedCompBasics

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Connected component of `v` in the induced subgraph `G[H]` (empty if `v ∉ H`). -/
noncomputable def inducedComp (H : Finset V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => ReachableIn G H v u

theorem mem_inducedComp {H : Finset V} {v u : V} :
    u ∈ inducedComp G H v ↔ ReachableIn G H v u := by
  unfold inducedComp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem inducedComp_subset (H : Finset V) (v : V) : inducedComp G H v ⊆ H := fun _ hu =>
  reachableIn_mem_right G ((mem_inducedComp G).mp hu)

theorem self_mem_inducedComp {H : Finset V} {v : V} (hv : v ∈ H) : v ∈ inducedComp G H v :=
  (mem_inducedComp G).mpr (reachableIn_self G hv)

theorem inducedComp_eq_empty_of_notMem {H : Finset V} {v : V} (hv : v ∉ H) :
    inducedComp G H v = ∅ := by
  ext u
  simp only [mem_inducedComp, Finset.notMem_empty, iff_false]
  intro h
  exact hv (reachableIn_mem_left G h)

theorem inducedComp_eq_of_mem {H : Finset V} {v u : V} (hu : u ∈ inducedComp G H v) :
    inducedComp G H u = inducedComp G H v := by
  ext w
  rw [mem_inducedComp, mem_inducedComp]
  have hvu := (mem_inducedComp G).mp hu
  exact ⟨fun huw => reachableIn_trans G hvu huw,
    fun hvw => reachableIn_trans G (reachableIn_symm G hvu) hvw⟩

/-- Cut property of a connected component: if `v ∈ A ⊆ inducedComp G H v` and
`A ≠ inducedComp G H v`, there is an edge `(x, y)` in `G` with `x ∈ A` and
`y ∈ inducedComp G H v \ A`. -/
theorem exists_cut_edge_of_ssubset_inducedComp [DecidableEq V] {H : Finset V} {v : V} {A : Finset V}
    (hvA : v ∈ A) (hAC : A ⊆ inducedComp G H v) (hne : A ≠ inducedComp G H v) :
    ∃ x ∈ A, ∃ y ∈ inducedComp G H v \ A, G.Adj x y := by
  have hne_sdiff : (inducedComp G H v \ A).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hne (Finset.Subset.antisymm hAC hsub)
  obtain ⟨z, hz⟩ := hne_sdiff
  rw [Finset.mem_sdiff, mem_inducedComp] at hz
  obtain ⟨⟨p, hp⟩, hzA⟩ := hz
  have hwalk : ∀ {a b : V} (q : G.Walk a b),
      (∀ w ∈ q.support, w ∈ H) → a ∈ A → b ∉ A →
      ∃ x ∈ A, ∃ y ∈ inducedComp G H v \ A, G.Adj x y := by
    intro a b q
    induction q with
    | nil => intro _ ha hb; exact absurd ha hb
    | @cons a b c hadj q ih =>
      intro hq ha hc
      have hq' : ∀ w ∈ q.support, w ∈ H := fun w hw => hq w (List.mem_cons_of_mem a hw)
      by_cases hbA : b ∈ A
      · exact ih hq' hbA hc
      · refine ⟨a, ha, b, Finset.mem_sdiff.mpr ⟨?_, hbA⟩, hadj⟩
        rw [mem_inducedComp]
        exact reachableIn_step G ((mem_inducedComp G).mp (hAC ha)) hadj
          (hq' b q.start_mem_support)
  exact hwalk p hp hvA hzA

end InducedCompBasics

section MetricBall2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every vertex in `ball2 G v` has extended graph distance at most `2` from `v`. -/
theorem edist_le_two_of_mem_ball2 {v u : V} (hu : u ∈ ball2 G v) : G.edist v u ≤ 2 := by
  obtain ⟨w, hw, huw⟩ := (mem_ball2 G).mp hu
  have h1 : G.edist v w ≤ 1 := by
    rcases (mem_ball1 G).mp hw with rfl | hadj
    · simp
    · calc G.edist v w ≤ G.edist w w + 1 := hadj.edist_le_edist_add_one w
        _ = 1 := by simp
  have h2 : G.edist w u ≤ 1 := by
    rcases (mem_ball1 G).mp huw with rfl | hadj
    · simp
    · calc G.edist w u ≤ G.edist u u + 1 := hadj.edist_le_edist_add_one u
        _ = 1 := by simp
  calc G.edist v u ≤ G.edist v w + G.edist w u := G.edist_triangle
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

/-- Vertices at extended distance `≥ 5` have disjoint 2-hop neighborhoods `ball2 G`. -/
theorem disjoint_ball2_of_five_le_edist {u v : V} (h : 5 ≤ G.edist u v) :
    Disjoint (ball2 G u) (ball2 G v) := by
  rw [Finset.disjoint_left]
  intro z hzu hzv
  have h1 := edist_le_two_of_mem_ball2 G hzu
  have h2 := edist_le_two_of_mem_ball2 G hzv
  rw [G.edist_comm] at h2
  have hle : G.edist u v ≤ 4 := calc
    G.edist u v ≤ G.edist u z + G.edist z v := G.edist_triangle
    _ ≤ 2 + 2 := add_le_add h1 h2
    _ = 4 := by norm_num
  have h54 : (5 : ENat) ≤ 4 := h.trans hle
  norm_num at h54

end MetricBall2

/-! ### 2. Distance-5 Trees, Euler-Tour Encoding, and Counting -/

/-- Rooted ordered tree of vertices used to witness large connected components in `G[H]`. -/
inductive Dist5Tree (V : Type*) where
  | node (root : V) (children : List (Dist5Tree V))

namespace Dist5Tree

mutual
  /-- Number of nodes in a `Dist5Tree`. -/
  def size {V : Type*} : Dist5Tree V → ℕ
    | .node _ cs => 1 + sizeList cs

  /-- Total number of nodes across a list of `Dist5Tree`s. -/
  def sizeList {V : Type*} : List (Dist5Tree V) → ℕ
    | [] => 0
    | t :: ts => size t + sizeList ts
end

mutual
  /-- Set of vertices appearing in a `Dist5Tree`. -/
  def verts {V : Type*} [DecidableEq V] : Dist5Tree V → Finset V
    | .node r cs => insert r (vertsList cs)

  /-- Union of vertices appearing in a list of `Dist5Tree`s. -/
  def vertsList {V : Type*} [DecidableEq V] : List (Dist5Tree V) → Finset V
    | [] => ∅
    | t :: ts => verts t ∪ vertsList ts
end

/-- Root vertex of a `Dist5Tree`. -/
def root {V : Type*} : Dist5Tree V → V
  | .node r _ => r

mutual
  /-- Every parent-child edge in the tree has extended graph distance at most `5`. -/
  def Valid {V : Type*} (G : SimpleGraph V) : Dist5Tree V → Prop
    | .node r cs => ValidList G r cs

  /-- Every child in `cs` has extended distance `≤ 5` from `r` and is recursively valid. -/
  def ValidList {V : Type*} (G : SimpleGraph V) (r : V) : List (Dist5Tree V) → Prop
    | [] => True
    | t :: ts => G.edist r t.root ≤ 5 ∧ Valid G t ∧ ValidList G r ts
end

mutual
  /-- Insert a new leaf `newLeaf` as the first child of the first occurrence of `parent`. -/
  def insertChild {V : Type*} [DecidableEq V] (parent newLeaf : V) : Dist5Tree V → Dist5Tree V
    | .node r cs =>
        if r = parent then .node r (.node newLeaf [] :: cs)
        else .node r (insertChildList parent newLeaf cs)

  /-- Insert `newLeaf` under the first subtree in `cs` containing `parent`. -/
  def insertChildList {V : Type*} [DecidableEq V] (parent newLeaf : V) :
      List (Dist5Tree V) → List (Dist5Tree V)
    | [] => []
    | t :: ts =>
        if parent ∈ verts t then insertChild parent newLeaf t :: ts
        else t :: insertChildList parent newLeaf ts
end

theorem root_mem_verts {V : Type*} [DecidableEq V] (t : Dist5Tree V) : t.root ∈ t.verts := by
  cases t with
  | node r cs => exact Finset.mem_insert_self r _

theorem root_insertChild {V : Type*} [DecidableEq V] (parent newLeaf : V) (t : Dist5Tree V) :
    (t.insertChild parent newLeaf).root = t.root := by
  cases t with
  | node r cs =>
    dsimp only [insertChild, root]
    split_ifs <;> rfl

theorem size_pos {V : Type*} (t : Dist5Tree V) : 1 ≤ t.size := by
  cases t with
  | node _ cs => simp only [size]; omega

mutual
  theorem insertChild_spec {V : Type*} [DecidableEq V] (G : SimpleGraph V)
      (parent newLeaf : V) (hdist : G.edist parent newLeaf ≤ 5) :
      ∀ t : Dist5Tree V, parent ∈ t.verts → t.Valid G →
        (t.insertChild parent newLeaf).verts = insert newLeaf t.verts ∧
        (t.insertChild parent newLeaf).size = t.size + 1 ∧
        (t.insertChild parent newLeaf).Valid G
    | .node r cs => by
      intro hmem hval
      dsimp only [insertChild]
      split_ifs with hrp
      · subst hrp
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [verts, vertsList]
          ext x
          simp only [Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false]
          tauto
        · dsimp only [size, sizeList]; omega
        · rw [Valid] at hval
          simp only [Valid, ValidList, root]
          exact ⟨hdist, trivial, hval⟩
      · have hcs : parent ∈ vertsList cs := by
          dsimp only [verts] at hmem
          rcases Finset.mem_insert.mp hmem with rfl | h
          · exact absurd rfl hrp
          · exact h
        rw [Valid] at hval
        obtain ⟨hv, hs, hvc⟩ := insertChildList_spec G parent newLeaf hdist r cs hcs hval
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [verts]; rw [hv, Finset.insert_comm]
        · dsimp only [size]; omega
        · rw [Valid]; exact hvc

  theorem insertChildList_spec {V : Type*} [DecidableEq V] (G : SimpleGraph V)
      (parent newLeaf : V) (hdist : G.edist parent newLeaf ≤ 5) (r : V) :
      ∀ cs : List (Dist5Tree V), parent ∈ vertsList cs → ValidList G r cs →
        vertsList (insertChildList parent newLeaf cs) = insert newLeaf (vertsList cs) ∧
        sizeList (insertChildList parent newLeaf cs) = sizeList cs + 1 ∧
        ValidList G r (insertChildList parent newLeaf cs)
    | [] => by intro hmem; simp [vertsList] at hmem
    | t :: ts => by
      intro hmem hval
      dsimp only [vertsList] at hmem
      rw [ValidList] at hval
      dsimp only [insertChildList]
      split_ifs with hp
      · obtain ⟨hv, hs, hvt⟩ := insertChild_spec G parent newLeaf hdist t hp hval.2.1
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [vertsList]; rw [hv, Finset.insert_union]
        · dsimp only [sizeList]; omega
        · rw [ValidList, root_insertChild]
          exact ⟨hval.1, hvt, hval.2.2⟩
      · have hts : parent ∈ vertsList ts := by
          rcases Finset.mem_union.mp hmem with ht | hts
          · exact absurd ht hp
          · exact hts
        obtain ⟨hv, hs, hvt⟩ := insertChildList_spec G parent newLeaf hdist r ts hts hval.2.2
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [vertsList]; rw [hv, Finset.union_insert]
        · dsimp only [sizeList]; omega
        · rw [ValidList]
          exact ⟨hval.1, hval.2.1, hvt⟩
end

end Dist5Tree

section Ball5List

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Canonical list of vertices within extended distance `≤ 5` of `u`. -/
noncomputable def ball5List (u : V) : List V := by
  classical
  exact (Finset.univ.filter fun w => G.edist u w ≤ 5).toList

theorem mem_ball5List {u w : V} : w ∈ ball5List G u ↔ G.edist u w ≤ 5 := by
  unfold ball5List
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]

theorem length_ball5List_le [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (u : V) :
    (ball5List G u).length ≤ (Δ + 1) ^ 5 := by
  unfold ball5List
  rw [Finset.length_toList]
  exact SimpleGraph.card_edist_le_le hΔ u 5

end Ball5List

section ShatteringCore

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Deterministic stack machine decoding an Euler-tour bitstring and child-index list into a
`Finset V` of visited vertices. -/
noncomputable def runEuler (cur : V) (anc : List V) :
    List Bool → List ℕ → Finset V → Finset V
  | [], _, vis => vis
  | true :: bs, c :: cs, vis =>
      let next := (ball5List G cur).getD c cur
      runEuler next (cur :: anc) bs cs (insert next vis)
  | true :: _, [], vis => vis
  | false :: bs, cs, vis =>
      match anc with
      | [] => vis
      | p :: ps => runEuler p ps bs cs vis

/-- Encoding space for rooted size-`k` distance-5 trees: `2(k - 1)` Euler-tour bits and `k - 1`
indices into `ball5List` (each `< (Δ + 1) ^ 5`). -/
abbrev TreeCode (Δ k : ℕ) : Type :=
  (Fin (2 * (k - 1)) → Bool) × (Fin (k - 1) → Fin ((Δ + 1) ^ 5))

/-- Decode a `TreeCode Δ k` starting at root `v` into a set of vertices. -/
noncomputable def decodeTreeCode (Δ k : ℕ) (v : V) (code : TreeCode Δ k) : Finset V :=
  runEuler G v [] (List.ofFn code.1) (List.ofFn fun i => (code.2 i).val) {v}

/-- Finite family of all valid size-`k` distance-5 separated tree vertex sets rooted at `v`. -/
noncomputable def validTreeSets (Δ k : ℕ) (v : V) : Finset (Finset V) := by
  classical
  exact ((Finset.univ : Finset (TreeCode Δ k)).image (decodeTreeCode G Δ k v)).filter fun U =>
    U.card = k ∧ (U : Set V).PairwiseDisjoint (ball2 G)

theorem card_validTreeSets_le (Δ k : ℕ) (v : V) :
    (validTreeSets G Δ k v).card ≤ (4 * (Δ + 1) ^ 5) ^ (k - 1) := by
  classical
  unfold validTreeSets
  calc (Finset.filter _
          ((Finset.univ : Finset (TreeCode Δ k)).image (decodeTreeCode G Δ k v))).card
      ≤ ((Finset.univ : Finset (TreeCode Δ k)).image (decodeTreeCode G Δ k v)).card :=
        Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (TreeCode Δ k)).card := Finset.card_image_le
    _ = (4 * (Δ + 1) ^ 5) ^ (k - 1) := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
        simp only [Fintype.card_bool, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
        rw [mul_pow, ← pow_mul]
        have h4 : (2 : ℕ) ^ (2 * (k - 1)) = 4 ^ (k - 1) := by
          rw [pow_mul]; norm_num
        rw [h4]

theorem mem_validTreeSets_spec {Δ k : ℕ} {v : V} {U : Finset V}
    (hU : U ∈ validTreeSets G Δ k v) :
    U.card = k ∧ (U : Set V).PairwiseDisjoint (ball2 G) := by
  classical
  unfold validTreeSets at hU
  exact (Finset.mem_filter.mp hU).2

mutual
  /-- Surjectivity of `runEuler`: every valid `Dist5Tree V` can be encoded into Euler-tour lists
  `(bs, cs)` of lengths `(2 * (t.size - 1), t.size - 1)` with all indices `< (Δ + 1) ^ 5` that
  reconstruct `t.verts`. -/
  theorem exists_euler_encoding {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) :
      ∀ (t : Dist5Tree V), t.Valid G →
        ∃ (bs : List Bool) (cs : List ℕ),
          bs.length = 2 * (t.size - 1) ∧
          cs.length = t.size - 1 ∧
          (∀ c ∈ cs, c < (Δ + 1) ^ 5) ∧
          ∀ (anc : List V) (rbs : List Bool) (rcs : List ℕ) (vis : Finset V),
            runEuler G t.root anc (bs ++ rbs) (cs ++ rcs) (insert t.root vis) =
              runEuler G t.root anc rbs rcs (t.verts ∪ vis)
    | .node r cs => by
      intro hval
      rw [Dist5Tree.Valid] at hval
      obtain ⟨bs, idx, hbs, hidx, hlt, hrun⟩ := exists_euler_encoding_list hΔ r cs hval
      refine ⟨bs, idx, ?_, ?_, hlt, fun anc rbs rcs vis => ?_⟩
      · dsimp only [Dist5Tree.size]; omega
      · dsimp only [Dist5Tree.size]; omega
      · dsimp only [Dist5Tree.root, Dist5Tree.verts]
        rw [hrun anc rbs rcs (insert r vis), Finset.union_insert, Finset.insert_union]

  /-- List counterpart of `exists_euler_encoding` for children of root `r`. -/
  theorem exists_euler_encoding_list {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (r : V) :
      ∀ (ls : List (Dist5Tree V)), Dist5Tree.ValidList G r ls →
        ∃ (bs : List Bool) (cs : List ℕ),
          bs.length = 2 * Dist5Tree.sizeList ls ∧
          cs.length = Dist5Tree.sizeList ls ∧
          (∀ c ∈ cs, c < (Δ + 1) ^ 5) ∧
          ∀ (anc : List V) (rbs : List Bool) (rcs : List ℕ) (vis : Finset V),
            runEuler G r anc (bs ++ rbs) (cs ++ rcs) vis =
              runEuler G r anc rbs rcs (Dist5Tree.vertsList ls ∪ vis)
    | [] => fun _ =>
      ⟨[], [], rfl, rfl, fun _ h => by simp at h, fun _ _ _ _ => by
        simp [Dist5Tree.vertsList]⟩
    | x :: xs => by
      intro hval_cons
      rw [Dist5Tree.ValidList] at hval_cons
      obtain ⟨hdist, hvalx, hvalxs⟩ := hval_cons
      obtain ⟨bs1, cs1, hbs1, hcs1, hlt1, hrun1⟩ := exists_euler_encoding hΔ x hvalx
      obtain ⟨bs2, cs2, hbs2, hcs2, hlt2, hrun2⟩ := exists_euler_encoding_list hΔ r xs hvalxs
      have hmem : x.root ∈ ball5List G r := (mem_ball5List G).mpr hdist
      obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem hmem
      have hidx_bound : idx < (Δ + 1) ^ 5 := lt_of_lt_of_le hidx_lt (length_ball5List_le G hΔ r)
      have hgetD : (ball5List G r).getD idx r = x.root := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some, hget]
      refine ⟨true :: (bs1 ++ [false] ++ bs2), idx :: (cs1 ++ cs2), ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_append, List.length_nil, hbs1, hbs2]
        have hxpos := Dist5Tree.size_pos x
        rw [Dist5Tree.sizeList]
        omega
      · simp only [List.length_cons, List.length_append, hcs1, hcs2]
        have hxpos := Dist5Tree.size_pos x
        rw [Dist5Tree.sizeList]
        omega
      · intro c hc
        simp only [List.mem_cons, List.mem_append] at hc
        rcases hc with rfl | h1 | h2
        · exact hidx_bound
        · exact hlt1 c h1
        · exact hlt2 c h2
      · intro anc rbs rcs vis
        simp only [List.cons_append, List.append_assoc, List.nil_append]
        rw [runEuler, hgetD, hrun1 (r :: anc) (false :: (bs2 ++ rbs)) (cs2 ++ rcs) vis]
        rw [runEuler, hrun2 anc rbs rcs (x.verts ∪ vis)]
        rw [Dist5Tree.vertsList, Finset.union_assoc, Finset.union_left_comm]
end

/-- Greedy extraction: if `|inducedComp G H v| > (k - 1) * (Δ + 1) ^ 4` (`k ≥ 1`), then there
exists `U ∈ validTreeSets G Δ k v` with `U ⊆ H`. -/
theorem exists_validTreeSet_of_card_inducedComp_gt {Δ : ℕ} (hΔ : ∀ u, G.degree u ≤ Δ)
    (H : Finset V) (v : V) {k : ℕ} (hk : 1 ≤ k)
    (hbig : (k - 1) * (Δ + 1) ^ 4 < (inducedComp G H v).card) :
    ∃ U ∈ validTreeSets G Δ k v, U ⊆ H := by
  have hvH : v ∈ H := by
    by_contra hnot
    rw [inducedComp_eq_empty_of_notMem G hnot, Finset.card_empty] at hbig
    omega
  -- Build a distance-5 tree of size `m` inductively for `1 ≤ m ≤ k`
  have hbuild : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      ∃ t : Dist5Tree V, t.root = v ∧ t.verts ⊆ inducedComp G H v ∧
        t.verts.card = m ∧ t.size = m ∧ t.Valid G ∧
        ∀ u ∈ t.verts, ∀ w ∈ t.verts, u ≠ w → 5 ≤ G.edist u w := by
    intro m hm1
    induction m with
    | zero => omega
    | succ m ih =>
      intro hmk
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨.node v [], rfl, ?_, by simp [Dist5Tree.verts, Dist5Tree.vertsList], rfl,
          by simp [Dist5Tree.Valid, Dist5Tree.ValidList], ?_⟩
        · intro u hu
          simp only [Dist5Tree.verts, Dist5Tree.vertsList, Finset.mem_insert,
            Finset.notMem_empty, or_false] at hu
          subst hu
          exact self_mem_inducedComp G hvH
        · intro u hu w hw hne
          simp only [Dist5Tree.verts, Dist5Tree.vertsList, Finset.mem_insert,
            Finset.notMem_empty, or_false] at hu hw
          exact absurd (hu.trans hw.symm) hne
      · obtain ⟨t, hroot, hsub, hcard, hsize, hval, hsep⟩ := ih (by omega) (by omega)
        classical
        let A := (inducedComp G H v).filter fun z => ∃ u ∈ t.verts, G.edist u z ≤ 4
        have hvA : v ∈ A := Finset.mem_filter.mpr
          ⟨self_mem_inducedComp G hvH, v, hroot ▸ t.root_mem_verts, by simp⟩
        have hAC : A ⊆ inducedComp G H v := Finset.filter_subset _ _
        have hA_card : A.card < (inducedComp G H v).card := by
          have hcov : A ⊆ t.verts.biUnion fun u => Finset.univ.filter fun z => G.edist u z ≤ 4 := by
            intro z hz
            obtain ⟨_, u, hu, hd⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hd⟩⟩
          have hle1 : A.card ≤ ∑ u ∈ t.verts, (Finset.univ.filter fun z => G.edist u z ≤ 4).card :=
            (Finset.card_le_card hcov).trans Finset.card_biUnion_le
          have hle2 : ∑ u ∈ t.verts, (Finset.univ.filter fun z => G.edist u z ≤ 4).card ≤
              m * (Δ + 1) ^ 4 := by
            calc ∑ u ∈ t.verts, (Finset.univ.filter fun z => G.edist u z ≤ 4).card
                ≤ ∑ _u ∈ t.verts, (Δ + 1) ^ 4 :=
                  Finset.sum_le_sum fun u _ => SimpleGraph.card_edist_le_le hΔ u 4
              _ = m * (Δ + 1) ^ 4 := by rw [Finset.sum_const, hcard, smul_eq_mul]
          have hle3 : m * (Δ + 1) ^ 4 ≤ (k - 1) * (Δ + 1) ^ 4 :=
            Nat.mul_le_mul_right _ (by omega)
          exact lt_of_le_of_lt (hle1.trans (hle2.trans hle3)) hbig
        have hne : A ≠ inducedComp G H v := fun heq => by
          rw [heq] at hA_card
          exact lt_irrefl _ hA_card
        obtain ⟨x, hxA, y, hy, hadj⟩ := exists_cut_edge_of_ssubset_inducedComp G hvA hAC hne
        rw [Finset.mem_sdiff] at hy
        obtain ⟨hyC, hyNotA⟩ := hy
        obtain ⟨_, p, hp, hpx⟩ := Finset.mem_filter.mp hxA
        have hpy : G.edist p y ≤ 5 := by
          calc G.edist p y = G.edist y p := G.edist_comm
            _ ≤ G.edist x p + 1 := hadj.symm.edist_le_edist_add_one p
            _ = G.edist p x + 1 := by rw [G.edist_comm]
            _ ≤ 4 + 1 := add_le_add hpx le_rfl
            _ = 5 := by norm_num
        have hy_sep : ∀ u ∈ t.verts, 5 ≤ G.edist u y := by
          intro u hu
          have hnot4 : ¬ G.edist u y ≤ 4 := fun h4 =>
            hyNotA (Finset.mem_filter.mpr ⟨hyC, u, hu, h4⟩)
          have hgt : (4 : ENat) < G.edist u y := lt_of_not_ge hnot4
          cases hed : G.edist u y with
          | top => exact le_top
          | coe d =>
            rw [hed] at hgt
            have hd : 4 < d := by exact_mod_cast hgt
            exact_mod_cast (show 5 ≤ d by omega)
        have hyNotIn : y ∉ t.verts := fun hyIn => by
          have h5 := hy_sep y hyIn
          rw [G.edist_self] at h5
          norm_num at h5
        obtain ⟨hverts, hsize', hval'⟩ := Dist5Tree.insertChild_spec G p y hpy t hp hval
        refine ⟨t.insertChild p y, by rw [Dist5Tree.root_insertChild, hroot], ?_, ?_, ?_, hval', ?_⟩
        · rw [hverts]; exact Finset.insert_subset hyC hsub
        · rw [hverts, Finset.card_insert_of_notMem hyNotIn, hcard]
        · rw [hsize', hsize]
        · intro u hu w hw hne_uw
          rw [hverts, Finset.mem_insert] at hu hw
          rcases hu with rfl | hu' <;> rcases hw with rfl | hw'
          · exact absurd rfl hne_uw
          · rw [G.edist_comm]; exact hy_sep w hw'
          · exact hy_sep u hu'
          · exact hsep u hu' w hw' hne_uw
  obtain ⟨t, hroot, hsub, hcard, hsize, hval, hsep⟩ := hbuild k hk le_rfl
  obtain ⟨bs, cs, hbs, hcs, hlt, hrun⟩ := exists_euler_encoding G hΔ t hval
  let f1 : Fin (2 * (k - 1)) → Bool := fun i => bs[i.val]'(by omega)
  let f2 : Fin (k - 1) → Fin ((Δ + 1) ^ 5) := fun i =>
    ⟨cs[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩
  let code : TreeCode Δ k := (f1, f2)
  have hcode_eq : decodeTreeCode G Δ k v code = t.verts := by
    unfold decodeTreeCode
    have hf1 : List.ofFn code.1 = bs := by
      refine List.ext_getElem (by simp [hbs, hsize]) fun i hi1 hi2 => ?_
      simp [code, f1]
    have hf2 : (List.ofFn fun i => (code.2 i).val) = cs := by
      refine List.ext_getElem (by simp [hcs, hsize]) fun i hi1 hi2 => ?_
      simp [code, f2]
    rw [hf1, hf2, ← hroot]
    have hrun0 := hrun [] [] [] ∅
    simp only [List.append_nil, Finset.union_empty] at hrun0
    change runEuler G t.root [] bs cs (insert t.root ∅) = t.verts
    rw [hrun0, runEuler]
  refine ⟨t.verts, ?_, hsub.trans (inducedComp_subset G H v)⟩
  classical
  unfold validTreeSets
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨code, Finset.mem_univ _, hcode_eq⟩,
    hcard, ?_⟩
  intro u hu w hw hne
  exact disjoint_ball2_of_five_le_edist G (hsep u hu w hw hne)

/-! ### 3. Generic Shattering Transfer and Lemma 2.14 (`lem:shattering`) -/

/-- Generic shattering tail transfer: for **any** random tape distribution `μ` satisfying the
disjoint-`ball2` probability bound `≤ ((Δ + 2)⁻²⁰) ^ k` on `validTreeSets G Δ k v`,
`Pr_μ[|C_H(v)| > (k - 1) * (Δ + 1) ^ 4] ≤ 2 ^ (-k)`. -/
theorem shattering_tail_of_disjoint_bound {cfg : LocalConfig}
    (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg) (μ : PMF (RandTape V cfg)) (v : V) {k : ℕ} (hk : 1 ≤ k)
    (hjoint : ∀ U ∈ validTreeSets G cfg.maxDeg k v,
      prob μ {ρ | U ⊆ uncoveredSet G cfg ρ} ≤
        ((((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20)⁻¹) ^ k) :
    prob μ {ρ | (k - 1) * (cfg.maxDeg + 1) ^ 4 <
        (inducedComp G (uncoveredSet G cfg ρ) v).card} ≤
      ((2 : ℝ)⁻¹) ^ k := by
  have hcov :
      {ρ : RandTape V cfg | (k - 1) * (cfg.maxDeg + 1) ^ 4 <
          (inducedComp G (uncoveredSet G cfg ρ) v).card} ⊆
      ⋃ U ∈ validTreeSets G cfg.maxDeg k v, {ρ | U ⊆ uncoveredSet G cfg ρ} := by
    intro ρ hbig
    obtain ⟨U, hU, hsub⟩ := exists_validTreeSet_of_card_inducedComp_gt G hΔ
      (uncoveredSet G cfg ρ) v hk hbig
    exact Set.mem_iUnion₂.mpr ⟨U, hU, hsub⟩
  refine (prob_mono μ hcov).trans ((prob_biUnion_finset_le μ _ _).trans ?_)
  have hbase : (4 * ((cfg.maxDeg + 1 : ℕ) : ℝ) ^ 5) * ((((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20)⁻¹) ≤
      (2 : ℝ)⁻¹ := by
    have hpos : (0 : ℝ) < ((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20 := by positivity
    rw [mul_inv_le_iff₀ hpos]
    have h1 : ((cfg.maxDeg + 1 : ℕ) : ℝ) ^ 5 ≤ ((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 5
    have h2 : (8 : ℝ) ≤ ((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 15 := by
      calc (8 : ℝ) ≤ (2 : ℝ) ^ 15 := by norm_num
        _ ≤ ((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 15 :=
            pow_le_pow_left₀ (by norm_num) (by push_cast; linarith [Nat.zero_le cfg.maxDeg]) 15
    have h20 : ((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20 =
        ((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 15 * ((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 5 := by
      rw [← pow_add]
    have hprod : 8 * ((cfg.maxDeg + 1 : ℕ) : ℝ) ^ 5 ≤ ((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20 := by
      rw [h20]
      exact mul_le_mul h2 h1 (by positivity) (by positivity)
    linarith
  have hcard_le : ((validTreeSets G cfg.maxDeg k v).card : ℝ) ≤
      (4 * ((cfg.maxDeg + 1 : ℕ) : ℝ) ^ 5) ^ k := by
    have h1 : ((validTreeSets G cfg.maxDeg k v).card : ℝ) ≤
        (4 * ((cfg.maxDeg + 1 : ℕ) : ℝ) ^ 5) ^ (k - 1) := by
      exact_mod_cast card_validTreeSets_le G cfg.maxDeg k v
    have hge1 : (1 : ℝ) ≤ 4 * ((cfg.maxDeg + 1 : ℕ) : ℝ) ^ 5 := by
      have : (1 : ℝ) ≤ ((cfg.maxDeg + 1 : ℕ) : ℝ) ^ 5 :=
        one_le_pow₀ (by push_cast; linarith [Nat.zero_le cfg.maxDeg])
      linarith
    exact h1.trans (pow_le_pow_right₀ hge1 (by omega))
  calc ∑ U ∈ validTreeSets G cfg.maxDeg k v, prob μ {ρ | U ⊆ uncoveredSet G cfg ρ}
      ≤ ∑ _U ∈ validTreeSets G cfg.maxDeg k v, ((((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20)⁻¹) ^ k :=
        Finset.sum_le_sum hjoint
    _ = ((validTreeSets G cfg.maxDeg k v).card : ℝ) *
          ((((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20)⁻¹) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * ((cfg.maxDeg + 1 : ℕ) : ℝ) ^ 5) ^ k *
          ((((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20)⁻¹) ^ k :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (4 * ((cfg.maxDeg + 1 : ℕ) : ℝ) ^ 5 * ((((cfg.maxDeg + 2 : ℕ) : ℝ) ^ 20)⁻¹)) ^ k := by
        rw [← mul_pow]
    _ ≤ ((2 : ℝ)⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hbase k

/-- **Lemma 2.14 (`lem:shattering`, exponential tail)**: for every vertex `v` and `k ≥ 1`,
`Pr[|C_H(v)| > (k - 1) (Δ + 1)⁴] ≤ 2⁻ᵏ`. -/
theorem lemma_2_14_tail (cfg : LocalConfig)
    (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg) (hK : threshKConst ≤ cfg.threshK)
    (hT : localRoundsConst * (Nat.clog 2 (cfg.maxDeg + 2) + 1) ≤ cfg.rounds)
    (v : V) {k : ℕ} (hk : 1 ≤ k) :
    prob (tapePMF V cfg) {ρ | (k - 1) * (cfg.maxDeg + 1) ^ 4 <
        (inducedComp G (uncoveredSet G cfg ρ) v).card} ≤
      ((2 : ℝ)⁻¹) ^ k := by
  refine shattering_tail_of_disjoint_bound G hΔ (tapePMF V cfg) v hk fun U hU => ?_
  obtain ⟨hcard, hdisj⟩ := mem_validTreeSets_spec G hU
  have heq : {ρ : RandTape V cfg | U ⊆ uncoveredSet G cfg ρ} =
      {ρ | ∀ u ∈ U, u ∈ uncoveredSet G cfg ρ} := rfl
  rw [heq, ← hcard]
  exact lemma_2_13_local_analysis_disjoint G cfg hΔ hK hT U hdisj

/-- **Lemma 2.14 (`lem:shattering`, `main.tex:555-564`)**:
After `T ≥ localRoundsConst * (Nat.clog 2 (Δ + 2) + 1)` rounds, letting `H = uncoveredSet G cfg ρ`:
1. **Per-vertex `ε`-bound**: for every `v` and `ε ∈ (0, 1]`,
   `Pr[|C_H(v)| ≤ Nat.clog 2 (Nat.ceil ε⁻¹) * (Δ + 1)⁴] ≥ 1 - ε`.
2. **All-vertices w.h.p. bound**: for every `c : ℕ` with `2 ≤ Fintype.card V`,
   `Pr[∀ v, |C_H(v)| ≤ (c + 1) * Nat.clog 2 n * (Δ + 1)⁴] ≥ 1 - n⁻ᶜ`.
3. **Expected component size**: for every `v`,
   `𝔼[|C_H(v)|] ≤ (Δ + 1)⁴`. -/
theorem lemma_2_14_shattering (cfg : LocalConfig)
    (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg) (hK : threshKConst ≤ cfg.threshK)
    (hT : localRoundsConst * (Nat.clog 2 (cfg.maxDeg + 2) + 1) ≤ cfg.rounds) :
    (∀ (v : V) {ε : ℝ}, 0 < ε →
      1 - ε ≤ prob (tapePMF V cfg)
        {ρ | (inducedComp G (uncoveredSet G cfg ρ) v).card ≤
          Nat.clog 2 (Nat.ceil ε⁻¹) * (cfg.maxDeg + 1) ^ 4}) ∧
    (∀ (c : ℕ), 2 ≤ Fintype.card V →
      1 - ((Fintype.card V : ℝ) ^ c)⁻¹ ≤ prob (tapePMF V cfg)
        {ρ | ∀ v : V, (inducedComp G (uncoveredSet G cfg ρ) v).card ≤
          ((c + 1) * Nat.clog 2 (Fintype.card V)) * (cfg.maxDeg + 1) ^ 4}) ∧
    (∀ v : V,
      expect (tapePMF V cfg)
        (fun ρ => ((inducedComp G (uncoveredSet G cfg ρ) v).card : ℝ)) ≤
        ((cfg.maxDeg + 1 : ℕ) : ℝ) ^ 4) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Per-vertex `ε`-bound
    intro v ε hε
    let m := Nat.clog 2 (Nat.ceil ε⁻¹)
    have hcomp :
        {ρ : RandTape V cfg | (inducedComp G (uncoveredSet G cfg ρ) v).card ≤
          m * (cfg.maxDeg + 1) ^ 4} =
        ({ρ : RandTape V cfg | m * (cfg.maxDeg + 1) ^ 4 <
          (inducedComp G (uncoveredSet G cfg ρ) v).card})ᶜ := by
      ext ρ; simp [not_lt]
    rw [hcomp, prob_compl]
    have htail := lemma_2_14_tail G cfg hΔ hK hT v (k := m + 1) (by omega)
    rw [Nat.add_sub_cancel] at htail
    have hpow : ((2 : ℝ)⁻¹) ^ (m + 1) ≤ ε := by
      have h1 : (Nat.ceil ε⁻¹ : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil ε⁻¹)
      have h2 : ε⁻¹ ≤ (2 : ℝ) ^ m := (Nat.le_ceil ε⁻¹).trans h1
      have h3 : ((2 : ℝ) ^ m)⁻¹ ≤ ε := by
        calc ((2 : ℝ) ^ m)⁻¹ ≤ (ε⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hε) h2
          _ = ε := inv_inv ε
      calc ((2 : ℝ)⁻¹) ^ (m + 1) ≤ ((2 : ℝ)⁻¹) ^ m :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = ((2 : ℝ) ^ m)⁻¹ := inv_pow 2 m
        _ ≤ ε := h3
    linarith
  · -- Part 2: All-vertices w.h.p. bound
    intro c hn2
    set n := Fintype.card V
    let m := (c + 1) * Nat.clog 2 n
    have hcomp :
        {ρ : RandTape V cfg | ∀ v : V,
          (inducedComp G (uncoveredSet G cfg ρ) v).card ≤ m * (cfg.maxDeg + 1) ^ 4} =
        ({ρ : RandTape V cfg | ∃ v : V,
          m * (cfg.maxDeg + 1) ^ 4 < (inducedComp G (uncoveredSet G cfg ρ) v).card})ᶜ := by
      ext ρ; simp
    rw [hcomp, prob_compl]
    have hcov :
        {ρ : RandTape V cfg | ∃ v : V,
          m * (cfg.maxDeg + 1) ^ 4 < (inducedComp G (uncoveredSet G cfg ρ) v).card} ⊆
        ⋃ v ∈ (Finset.univ : Finset V),
          {ρ | m * (cfg.maxDeg + 1) ^ 4 < (inducedComp G (uncoveredSet G cfg ρ) v).card} := by
      intro ρ ⟨v, hv⟩; exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_univ v, hv⟩
    have hunion := (prob_mono (tapePMF V cfg) hcov).trans
      (prob_biUnion_finset_le (tapePMF V cfg) _ _)
    have hsum :
        ∑ v ∈ (Finset.univ : Finset V),
          prob (tapePMF V cfg)
            {ρ | m * (cfg.maxDeg + 1) ^ 4 < (inducedComp G (uncoveredSet G cfg ρ) v).card} ≤
        ((n : ℝ) ^ c)⁻¹ := by
      have hterm : ∀ v : V,
          prob (tapePMF V cfg)
            {ρ | m * (cfg.maxDeg + 1) ^ 4 < (inducedComp G (uncoveredSet G cfg ρ) v).card} ≤
          ((2 : ℝ)⁻¹) ^ (m + 1) := fun v => by
        simpa only [Nat.add_sub_cancel] using
          lemma_2_14_tail G cfg hΔ hK hT v (k := m + 1) (by omega)
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
      have hpow_le : (n : ℝ) ^ (c + 1) ≤ (2 : ℝ) ^ m := by
        calc (n : ℝ) ^ (c + 1) ≤ ((2 : ℝ) ^ (Nat.clog 2 n)) ^ (c + 1) :=
              pow_le_pow_left₀ (by positivity) hn_le (c + 1)
          _ = (2 : ℝ) ^ m := by rw [← pow_mul]; congr 1; dsimp only [m]; ring
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      calc ∑ v ∈ (Finset.univ : Finset V),
            prob (tapePMF V cfg)
              {ρ | m * (cfg.maxDeg + 1) ^ 4 < (inducedComp G (uncoveredSet G cfg ρ) v).card}
          ≤ ∑ _v ∈ (Finset.univ : Finset V), ((2 : ℝ)⁻¹) ^ (m + 1) :=
            Finset.sum_le_sum fun v _ => hterm v
        _ = (n : ℝ) * ((2 : ℝ)⁻¹) ^ (m + 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (n : ℝ) * ((2 : ℝ)⁻¹) ^ m :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hn_pos.le
        _ = (n : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by rw [inv_pow]
        _ ≤ (n : ℝ) * ((n : ℝ) ^ (c + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hn_pos (c + 1)) hpow_le) hn_pos.le
        _ = ((n : ℝ) ^ c)⁻¹ := by
            rw [pow_succ, mul_inv, ← mul_assoc, mul_comm (n : ℝ) ((n : ℝ) ^ c)⁻¹, mul_assoc,
              mul_inv_cancel₀ hn_pos.ne', mul_one]
    linarith
  · -- Part 3: Expected component size `≤ (Δ + 1)^4` via finite layer-cake sum
    intro v
    set B := (cfg.maxDeg + 1) ^ 4
    have hBpos : 0 < B := Nat.pow_pos (Nat.succ_pos _)
    set N := Fintype.card V
    have hpt : ∀ ρ : RandTape V cfg,
        ((inducedComp G (uncoveredSet G cfg ρ) v).card : ℝ) ≤
          (B : ℝ) * ∑ k ∈ Finset.Icc 1 (N + 1),
            if ρ ∈ {ρ | (k - 1) * B < (inducedComp G (uncoveredSet G cfg ρ) v).card} then
              (1 : ℝ)
            else 0 := by
      intro ρ
      set c := (inducedComp G (uncoveredSet G cfg ρ) v).card
      have hcN : c ≤ N := Finset.card_le_univ _
      let q := (c + B - 1) / B
      have hcq : c ≤ q * B := by
        have hdiv := Nat.div_add_mod (c + B - 1) B
        have hmod : (c + B - 1) % B < B := Nat.mod_lt _ hBpos
        have hmul_comm : B * q = q * B := mul_comm B q
        dsimp only [q] at hmul_comm ⊢
        omega
      have hqN : q ≤ N + 1 := by
        have h1 : c + B - 1 ≤ (N + 1) * B - 1 := by
          have : c ≤ N * B := le_trans hcN (Nat.le_mul_of_pos_right N hBpos)
          have : (N + 1) * B = N * B + B := Nat.succ_mul N B
          omega
        dsimp only [q]
        exact (Nat.div_le_div_right h1).trans (by
          have : ((N + 1) * B - 1) / B ≤ ((N + 1) * B) / B := Nat.div_le_div_right (Nat.sub_le _ _)
          rwa [Nat.mul_div_cancel _ hBpos] at this)
      have hsub : Finset.Icc 1 q ⊆
          (Finset.Icc 1 (N + 1)).filter fun k => (k - 1) * B < c := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.1, hk.2.trans hqN⟩, ?_⟩
        have hkm : k - 1 ≤ q - 1 := by omega
        have hlt : (q - 1) * B < c := by
          have hq1 : 1 ≤ q := by omega
          have hmul : q * B ≤ c + B - 1 := by
            dsimp only [q]; exact Nat.div_mul_le_self _ _
          have hsubB : (q - 1) * B + B = q * B := by
            rw [← Nat.succ_mul]; congr 1; omega
          omega
        exact lt_of_le_of_lt (Nat.mul_le_mul_right B hkm) hlt
      have hsum_ge : (q : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (N + 1),
          if ρ ∈ {ρ | (k - 1) * B < c} then (1 : ℝ) else 0 := by
        have hsum_eq : ∑ k ∈ Finset.Icc 1 (N + 1),
            (if ρ ∈ {ρ | (k - 1) * B < c} then (1 : ℝ) else 0) =
            (((Finset.Icc 1 (N + 1)).filter fun k => (k - 1) * B < c).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
            mul_one]
          rfl
        rw [hsum_eq]
        have hcard := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hcard
        exact_mod_cast (show q ≤ _ by omega)
      calc (c : ℝ) ≤ (q : ℝ) * (B : ℝ) := by exact_mod_cast hcq
        _ = (B : ℝ) * (q : ℝ) := mul_comm _ _
        _ ≤ (B : ℝ) * ∑ k ∈ Finset.Icc 1 (N + 1),
              if ρ ∈ {ρ | (k - 1) * B < c} then (1 : ℝ) else 0 :=
            mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg B)
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, ((2 : ℝ)⁻¹) ^ k ≤ 1 := by
      intro m
      have h1 : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ((2 : ℝ)⁻¹) ^ k ≤ 1 - ((2 : ℝ)⁻¹) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hpow : ((2 : ℝ)⁻¹) ^ (n + 1) + ((2 : ℝ)⁻¹) ^ (n + 1) = ((2 : ℝ)⁻¹) ^ n := by
            rw [pow_succ]; ring
          linarith
      linarith [h1 m, show (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ m by positivity]
    calc expect (tapePMF V cfg)
          (fun ρ => ((inducedComp G (uncoveredSet G cfg ρ) v).card : ℝ))
        ≤ expect (tapePMF V cfg) (fun ρ => (B : ℝ) * ∑ k ∈ Finset.Icc 1 (N + 1),
            if ρ ∈ {ρ | (k - 1) * B < (inducedComp G (uncoveredSet G cfg ρ) v).card} then
              (1 : ℝ)
            else 0) := expect_mono _ hpt
      _ = (B : ℝ) * ∑ k ∈ Finset.Icc 1 (N + 1),
            prob (tapePMF V cfg)
              {ρ | (k - 1) * B < (inducedComp G (uncoveredSet G cfg ρ) v).card} := by
          rw [expect_const_mul, expect_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => (prob_eq_expect_ite _ _).symm
      _ ≤ (B : ℝ) * ∑ k ∈ Finset.Icc 1 (N + 1), ((2 : ℝ)⁻¹) ^ k :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k hk =>
              lemma_2_14_tail G cfg hΔ hK hT v (Finset.mem_Icc.mp hk).1)
            (Nat.cast_nonneg B)
      _ ≤ (B : ℝ) * 1 := mul_le_mul_of_nonneg_left (hgeom (N + 1)) (Nat.cast_nonneg B)
      _ = ((cfg.maxDeg + 1 : ℕ) : ℝ) ^ 4 := by dsimp only [B]; push_cast; ring

attribute [nolint defsWithUnderscore]
  ReachableIn inducedComp Dist5Tree.size Dist5Tree.sizeList Dist5Tree.verts Dist5Tree.vertsList
  Dist5Tree.root Dist5Tree.Valid Dist5Tree.ValidList Dist5Tree.insertChild
  Dist5Tree.insertChildList ball5List runEuler TreeCode decodeTreeCode validTreeSets

end ShatteringCore

end Papers.arxiv_2210_01104
