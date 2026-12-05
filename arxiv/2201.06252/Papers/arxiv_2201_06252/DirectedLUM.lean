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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic
public import TauCeti.Combinatorics.Digraph.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup

/-!
# Leaf Vertex Union Match for Directed and Labelled Graphs (Section 4.3)

This module formalizes the extension of Leaf Vertex Union Match (LUM) to directed graphs with
vertex and arc labels from Section 4.3 and Figure 2 of
Jianrong Zhou, Kun He, Jiongzhi Zheng, Chu-Min Li, and Yanli Liu,
*A Strengthened Branch and Bound Algorithm for the Maximum Common (Connected) Subgraph Problem*
(`arXiv:2201.06252`, `main.tex`, `main.tex:445-458`):

* `LabelledDigraph`: simple (loopless) directed graphs built on Mathlib's `Digraph V` with vertex
  labels in `Lᵥ` and arc labels in `Lₑ`.
* `CommonLabelledDigraph`: common induced subgraphs of two `LabelledDigraph`s preserving both
  directed adjacency and vertex/arc labels, together with the canonical induced-digraph equivalence
  on TauCeti's `Digraph.induce`.
* `ArcDir`, `LeafAttr`, `IsDirectedLeafOf`: directed leaf vertices and their leaf attribute
  `(aᵢ, ± bⱼ)` (`+` = leaf is head, `-` = leaf is tail; `main.tex:450`, `457`).
* `directed_leaf_no_other_arcs`, `directed_lum_single_step_exchange`, `directed_lum_optimality`,
  and `exists_maximal_attributed_leaf_pairing`: proving that partitioning unmatched directed leaves
  of matched vertices `(p, q)` by leaf attribute and matching as many leaf pairs as possible in
  every group preserves exact MCS optimality independently of bidomain dividing.
-/

public section

namespace Papers.arxiv_2201_06252

/-! ### Directed Vertex- and Arc-Labelled Graphs -/

section LabelledDigraph

variable {V V₀ V₁ Lᵥ Lₑ : Type*}

/-- A simple (loopless) directed graph with vertex labels in `Lᵥ` and arc labels in `Lₑ`, built on
Mathlib's `Digraph` (`main.tex:201`, `457`). -/
@[ext]
structure LabelledDigraph (V Lᵥ Lₑ : Type*) where
  /-- Underlying directed adjacency relation. -/
  toDigraph : Digraph V
  /-- The digraph has no self-loops. -/
  loopless : ∀ v : V, ¬ toDigraph.Adj v v
  /-- Vertex labelling function `V → Lᵥ`. -/
  vLabel : V → Lᵥ
  /-- Arc labelling function `V → V → Lₑ` (evaluated on arcs `toDigraph.Adj u v`). -/
  eLabel : V → V → Lₑ

/-- A common induced subgraph of two directed labelled graphs `G₀` and `G₁`, represented as a
finite partial bijection preserving vertex labels, directed adjacency, and arc labels
(`main.tex:207-211`, `457`). -/
@[ext]
structure CommonLabelledDigraph
    (G₀ : LabelledDigraph V₀ Lᵥ Lₑ) (G₁ : LabelledDigraph V₁ Lᵥ Lₑ) where
  /-- Finite set of matched vertex pairs. -/
  pairs : Finset (V₀ × V₁)
  /-- Each left vertex is matched to at most one right vertex. -/
  left_unique : ∀ ⦃u : V₀⦄ ⦃v₁ v₂ : V₁⦄, (u, v₁) ∈ pairs → (u, v₂) ∈ pairs → v₁ = v₂
  /-- Each right vertex is matched to at most one left vertex. -/
  right_unique : ∀ ⦃u₁ u₂ : V₀⦄ ⦃v : V₁⦄, (u₁, v) ∈ pairs → (u₂, v) ∈ pairs → u₁ = u₂
  /-- Matched vertices carry identical vertex labels. -/
  vLabel_eq : ∀ ⦃u : V₀⦄ ⦃v : V₁⦄, (u, v) ∈ pairs → G₀.vLabel u = G₁.vLabel v
  /-- Directed adjacency is preserved in both directions. -/
  adj_iff : ∀ ⦃u₁ u₂ : V₀⦄ ⦃v₁ v₂ : V₁⦄, (u₁, v₁) ∈ pairs → (u₂, v₂) ∈ pairs →
    (G₀.toDigraph.Adj u₁ u₂ ↔ G₁.toDigraph.Adj v₁ v₂)
  /-- Labels on matching arcs agree. -/
  eLabel_eq : ∀ ⦃u₁ u₂ : V₀⦄ ⦃v₁ v₂ : V₁⦄, (u₁, v₁) ∈ pairs → (u₂, v₂) ∈ pairs →
    G₀.toDigraph.Adj u₁ u₂ → G₀.eLabel u₁ u₂ = G₁.eLabel v₁ v₂

namespace CommonLabelledDigraph

variable {G₀ : LabelledDigraph V₀ Lᵥ Lₑ} {G₁ : LabelledDigraph V₁ Lᵥ Lₑ}

/-- Number of matched vertex pairs. -/
def size (S : CommonLabelledDigraph G₀ G₁) : ℕ := S.pairs.card

/-- Left matched vertex set. -/
def dom [DecidableEq V₀] (S : CommonLabelledDigraph G₀ G₁) : Finset V₀ :=
  S.pairs.image Prod.fst

/-- Right matched vertex set. -/
def ran [DecidableEq V₁] (S : CommonLabelledDigraph G₀ G₁) : Finset V₁ :=
  S.pairs.image Prod.snd

/-- Extension relation between common induced subgraphs of directed labelled graphs. -/
def Extends (S T : CommonLabelledDigraph G₀ G₁) : Prop :=
  S.pairs ⊆ T.pairs

lemma size_eq_card (S : CommonLabelledDigraph G₀ G₁) : S.size = S.pairs.card := by rfl

lemma extends_iff (S T : CommonLabelledDigraph G₀ G₁) : S.Extends T ↔ S.pairs ⊆ T.pairs := by rfl

lemma extends_refl (S : CommonLabelledDigraph G₀ G₁) : S.Extends S := Finset.Subset.rfl

lemma extends_trans {S T U : CommonLabelledDigraph G₀ G₁}
    (h₁ : S.Extends T) (h₂ : T.Extends U) : S.Extends U :=
  Finset.Subset.trans h₁ h₂

lemma mem_dom_iff [DecidableEq V₀] {S : CommonLabelledDigraph G₀ G₁} {u : V₀} :
    u ∈ S.dom ↔ ∃ v : V₁, (u, v) ∈ S.pairs := by
  simp [dom]

lemma mem_ran_iff [DecidableEq V₁] {S : CommonLabelledDigraph G₀ G₁} {v : V₁} :
    v ∈ S.ran ↔ ∃ u : V₀, (u, v) ∈ S.pairs := by
  simp [ran]

lemma fst_mem_dom [DecidableEq V₀] {S : CommonLabelledDigraph G₀ G₁} {u : V₀} {v : V₁}
    (h : (u, v) ∈ S.pairs) : u ∈ S.dom :=
  mem_dom_iff.mpr ⟨v, h⟩

lemma snd_mem_ran [DecidableEq V₁] {S : CommonLabelledDigraph G₀ G₁} {u : V₀} {v : V₁}
    (h : (u, v) ∈ S.pairs) : v ∈ S.ran :=
  mem_ran_iff.mpr ⟨u, h⟩

lemma card_dom [DecidableEq V₀] (S : CommonLabelledDigraph G₀ G₁) : S.dom.card = S.size := by
  unfold dom size
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  exact Prod.ext hxy (S.left_unique hx (hxy ▸ hy))

lemma card_ran [DecidableEq V₁] (S : CommonLabelledDigraph G₀ G₁) : S.ran.card = S.size := by
  unfold ran size
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  exact Prod.ext (S.right_unique hx (hxy ▸ hy)) hxy

/-- Every `CommonLabelledDigraph G₀ G₁` induces a bijection `φ : S.dom ≃ S.ran` preserving
`Digraph.induce` adjacency (TauCeti) and vertex/arc labels. -/
noncomputable def toInducedEquiv [DecidableEq V₀] [DecidableEq V₁]
    (S : CommonLabelledDigraph G₀ G₁) :
    (S.dom : Set V₀) ≃ (S.ran : Set V₁) where
  toFun u :=
    let hv : ∃ v : V₁, (u.1, v) ∈ S.pairs := mem_dom_iff.mp u.2
    ⟨hv.choose, snd_mem_ran hv.choose_spec⟩
  invFun v :=
    let hu : ∃ u : V₀, (u, v.1) ∈ S.pairs := mem_ran_iff.mp v.2
    ⟨hu.choose, fst_mem_dom hu.choose_spec⟩
  left_inv u := by
    ext
    have hv : (u.1, (mem_dom_iff.mp u.2).choose) ∈ S.pairs := (mem_dom_iff.mp u.2).choose_spec
    have hu : ((mem_ran_iff.mp (snd_mem_ran hv)).choose, (mem_dom_iff.mp u.2).choose) ∈ S.pairs :=
      (mem_ran_iff.mp (snd_mem_ran hv)).choose_spec
    exact S.right_unique hu hv
  right_inv v := by
    ext
    have hu : ((mem_ran_iff.mp v.2).choose, v.1) ∈ S.pairs := (mem_ran_iff.mp v.2).choose_spec
    have hv : ((mem_ran_iff.mp v.2).choose, (mem_dom_iff.mp (fst_mem_dom hu)).choose) ∈ S.pairs :=
      (mem_dom_iff.mp (fst_mem_dom hu)).choose_spec
    exact S.left_unique hv hu

/-- `toInducedEquiv` is an isomorphism of the induced digraphs `Digraph.induce` preserving all
vertex and arc labels. -/
theorem toInducedEquiv_preserves [DecidableEq V₀] [DecidableEq V₁]
    (S : CommonLabelledDigraph G₀ G₁) :
    (∀ u : (S.dom : Set V₀), G₀.vLabel u.1 = G₁.vLabel (S.toInducedEquiv u).1) ∧
    (∀ u₁ u₂ : (S.dom : Set V₀),
      (G₀.toDigraph.induce (S.dom : Set V₀)).Adj u₁ u₂ ↔
        (G₁.toDigraph.induce (S.ran : Set V₁)).Adj (S.toInducedEquiv u₁) (S.toInducedEquiv u₂)) ∧
    (∀ u₁ u₂ : (S.dom : Set V₀),
      (G₀.toDigraph.induce (S.dom : Set V₀)).Adj u₁ u₂ →
        G₀.eLabel u₁.1 u₂.1 = G₁.eLabel (S.toInducedEquiv u₁).1 (S.toInducedEquiv u₂).1) := by
  have hmem : ∀ u : (S.dom : Set V₀), (u.1, (S.toInducedEquiv u).1) ∈ S.pairs :=
    fun u ↦ (mem_dom_iff.mp u.2).choose_spec
  refine ⟨fun u ↦ S.vLabel_eq (hmem u), fun u₁ u₂ ↦ ?_, fun u₁ u₂ hadj ↦ ?_⟩
  · rw [Digraph.induce_adj, Digraph.induce_adj]
    exact S.adj_iff (hmem u₁) (hmem u₂)
  · rw [Digraph.induce_adj] at hadj
    exact S.eLabel_eq (hmem u₁) (hmem u₂) hadj

/-- Legality predicate for extending `S` by a directed vertex pair `(p, q)`. -/
def CanExtend (S : CommonLabelledDigraph G₀ G₁) (p : V₀) (q : V₁) : Prop :=
  (∀ v, (p, v) ∉ S.pairs) ∧
  (∀ u, (u, q) ∉ S.pairs) ∧
  G₀.vLabel p = G₁.vLabel q ∧
  (∀ ⦃u : V₀⦄ ⦃v : V₁⦄, (u, v) ∈ S.pairs →
    (G₀.toDigraph.Adj p u ↔ G₁.toDigraph.Adj q v) ∧
    (G₀.toDigraph.Adj u p ↔ G₁.toDigraph.Adj v q) ∧
    (G₀.toDigraph.Adj p u → G₀.eLabel p u = G₁.eLabel q v) ∧
    (G₀.toDigraph.Adj u p → G₀.eLabel u p = G₁.eLabel v q))

lemma canExtend_iff [DecidableEq V₀] [DecidableEq V₁]
    {S : CommonLabelledDigraph G₀ G₁} {p : V₀} {q : V₁} :
    S.CanExtend p q ↔
      p ∉ S.dom ∧ q ∉ S.ran ∧ G₀.vLabel p = G₁.vLabel q ∧
      (∀ ⦃u : V₀⦄ ⦃v : V₁⦄, (u, v) ∈ S.pairs →
        (G₀.toDigraph.Adj p u ↔ G₁.toDigraph.Adj q v) ∧
        (G₀.toDigraph.Adj u p ↔ G₁.toDigraph.Adj v q) ∧
        (G₀.toDigraph.Adj p u → G₀.eLabel p u = G₁.eLabel q v) ∧
        (G₀.toDigraph.Adj u p → G₀.eLabel u p = G₁.eLabel v q)) := by
  simp [CanExtend, mem_dom_iff, mem_ran_iff]

/-- Insert a legal vertex pair `(p, q)` into a directed labelled common induced subgraph. -/
def insertPair [DecidableEq V₀] [DecidableEq V₁] (S : CommonLabelledDigraph G₀ G₁)
    (p : V₀) (q : V₁) (h : S.CanExtend p q) : CommonLabelledDigraph G₀ G₁ where
  pairs := insert (p, q) S.pairs
  left_unique := by
    intro u v₁ v₂ h₁ h₂
    simp only [Finset.mem_insert, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | h₁
    · rcases h₂ with ⟨_, rfl⟩ | h₂
      · rfl
      · exact (h.1 v₂ h₂).elim
    · rcases h₂ with ⟨rfl, rfl⟩ | h₂
      · exact (h.1 v₁ h₁).elim
      · exact S.left_unique h₁ h₂
  right_unique := by
    intro u₁ u₂ v h₁ h₂
    simp only [Finset.mem_insert, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | h₁
    · rcases h₂ with ⟨rfl, _⟩ | h₂
      · rfl
      · exact (h.2.1 u₂ h₂).elim
    · rcases h₂ with ⟨rfl, rfl⟩ | h₂
      · exact (h.2.1 u₁ h₁).elim
      · exact S.right_unique h₁ h₂
  vLabel_eq := by
    intro u v huv
    simp only [Finset.mem_insert, Prod.mk.injEq] at huv
    rcases huv with ⟨rfl, rfl⟩ | huv
    · exact h.2.2.1
    · exact S.vLabel_eq huv
  adj_iff := by
    intro u₁ u₂ v₁ v₂ h₁ h₂
    simp only [Finset.mem_insert, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases h₂ with ⟨rfl, rfl⟩ | h₂
    · simp [G₀.loopless, G₁.loopless]
    · exact (h.2.2.2 h₂).1
    · exact (h.2.2.2 h₁).2.1
    · exact S.adj_iff h₁ h₂
  eLabel_eq := by
    intro u₁ u₂ v₁ v₂ h₁ h₂ hadj
    simp only [Finset.mem_insert, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases h₂ with ⟨rfl, rfl⟩ | h₂
    · exact (G₀.loopless _ hadj).elim
    · exact (h.2.2.2 h₂).2.2.1 hadj
    · exact (h.2.2.2 h₁).2.2.2 hadj
    · exact S.eLabel_eq h₁ h₂ hadj

@[simp]
lemma insertPair_pairs [DecidableEq V₀] [DecidableEq V₁] {S : CommonLabelledDigraph G₀ G₁}
    {p : V₀} {q : V₁} (h : S.CanExtend p q) :
    (S.insertPair p q h).pairs = insert (p, q) S.pairs := by rfl

lemma insertPair_size [DecidableEq V₀] [DecidableEq V₁] {S : CommonLabelledDigraph G₀ G₁}
    {p : V₀} {q : V₁} (h : S.CanExtend p q) :
    (S.insertPair p q h).size = S.size + 1 := by
  unfold size
  rw [insertPair_pairs, Finset.card_insert_of_notMem (h.1 q)]

lemma insertPair_dom [DecidableEq V₀] [DecidableEq V₁] {S : CommonLabelledDigraph G₀ G₁}
    {p : V₀} {q : V₁} (h : S.CanExtend p q) :
    (S.insertPair p q h).dom = insert p S.dom := by
  simp [dom]

lemma insertPair_ran [DecidableEq V₀] [DecidableEq V₁] {S : CommonLabelledDigraph G₀ G₁}
    {p : V₀} {q : V₁} (h : S.CanExtend p q) :
    (S.insertPair p q h).ran = insert q S.ran := by
  simp [ran]

lemma extends_insertPair [DecidableEq V₀] [DecidableEq V₁] {S : CommonLabelledDigraph G₀ G₁}
    {p : V₀} {q : V₁} (h : S.CanExtend p q) : S.Extends (S.insertPair p q h) :=
  Finset.subset_insert _ _

/-- Erase a matched pair `(u, v)` from a directed labelled common induced subgraph. -/
def erasePair [DecidableEq V₀] [DecidableEq V₁] (S : CommonLabelledDigraph G₀ G₁)
    (u : V₀) (v : V₁) : CommonLabelledDigraph G₀ G₁ where
  pairs := S.pairs.erase (u, v)
  left_unique _ _ _ h₁ h₂ := S.left_unique (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂)
  right_unique _ _ _ h₁ h₂ :=
    S.right_unique (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂)
  vLabel_eq _ _ h := S.vLabel_eq (Finset.mem_of_mem_erase h)
  adj_iff _ _ _ _ h₁ h₂ := S.adj_iff (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂)
  eLabel_eq _ _ _ _ h₁ h₂ := S.eLabel_eq (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂)

@[simp]
lemma erasePair_pairs [DecidableEq V₀] [DecidableEq V₁] (S : CommonLabelledDigraph G₀ G₁)
    (u : V₀) (v : V₁) : (S.erasePair u v).pairs = S.pairs.erase (u, v) := by rfl

/-- `S` is a Maximum Common induced Subgraph (MCS) of two directed labelled graphs `G₀` and `G₁`.
-/
def IsMCS (G₀ : LabelledDigraph V₀ Lᵥ Lₑ) (G₁ : LabelledDigraph V₁ Lᵥ Lₑ)
    (S : CommonLabelledDigraph G₀ G₁) : Prop :=
  ∀ T : CommonLabelledDigraph G₀ G₁, T.size ≤ S.size

end CommonLabelledDigraph

/-! ### Directed Leaf Attributes `(aᵢ, ± bⱼ)` and LUM Optimality (`main.tex:445-458`) -/

/-- Direction sign of the single arc incident to a directed leaf (`main.tex:450`, `457`):
* `head` (`+`): the leaf is the head of the arc (`u → leaf`).
* `tail` (`-`): the leaf is the tail of the arc (`leaf → u`). -/
inductive ArcDir : Type
  | head
  | tail
  deriving DecidableEq

/-- Directed leaf attribute `(aᵢ, ± bⱼ)` consisting of the leaf's vertex label, arc direction
sign (`+`/`-`), and incident arc label (`main.tex:457`, Fig. 2). -/
@[ext]
structure LeafAttr (Lᵥ Lₑ : Type*) where
  /-- Vertex label `aᵢ ∈ L_v`. -/
  vLabel : Lᵥ
  /-- Arc direction sign (`+` = head, `-` = tail). -/
  dir : ArcDir
  /-- Arc label `bⱼ ∈ L_e`. -/
  eLabel : Lₑ
  deriving DecidableEq

/-- `v` is a directed leaf of `u` with attribute `attr = (aᵢ, ± bⱼ)` in `G` (`main.tex:457`):
`v` carries vertex label `attr.vLabel` and has exactly one incident arc in `G`, connecting `u` and
`v` with direction `attr.dir` and arc label `attr.eLabel`. -/
def IsDirectedLeafOf (G : LabelledDigraph V Lᵥ Lₑ) (u v : V) (attr : LeafAttr Lᵥ Lₑ) : Prop :=
  G.vLabel v = attr.vLabel ∧
    match attr.dir with
    | .head =>
      (∀ w, G.toDigraph.Adj w v ↔ w = u) ∧ (∀ w, ¬ G.toDigraph.Adj v w) ∧
        G.eLabel u v = attr.eLabel
    | .tail =>
      (∀ w, G.toDigraph.Adj v w ↔ w = u) ∧ (∀ w, ¬ G.toDigraph.Adj w v) ∧
        G.eLabel v u = attr.eLabel

lemma isDirectedLeafOf_head_iff {G : LabelledDigraph V Lᵥ Lₑ} {u v : V} {vl : Lᵥ} {el : Lₑ} :
    IsDirectedLeafOf G u v ⟨vl, .head, el⟩ ↔
      G.vLabel v = vl ∧ (∀ w, G.toDigraph.Adj w v ↔ w = u) ∧ (∀ w, ¬ G.toDigraph.Adj v w) ∧
        G.eLabel u v = el := by rfl

lemma isDirectedLeafOf_tail_iff {G : LabelledDigraph V Lᵥ Lₑ} {u v : V} {vl : Lᵥ} {el : Lₑ} :
    IsDirectedLeafOf G u v ⟨vl, .tail, el⟩ ↔
      G.vLabel v = vl ∧ (∀ w, G.toDigraph.Adj v w ↔ w = u) ∧ (∀ w, ¬ G.toDigraph.Adj w v) ∧
        G.eLabel v u = el := by rfl

lemma IsDirectedLeafOf.vLabel_eq {G : LabelledDigraph V Lᵥ Lₑ} {u v : V} {attr : LeafAttr Lᵥ Lₑ}
    (h : IsDirectedLeafOf G u v attr) : G.vLabel v = attr.vLabel := h.1

lemma IsDirectedLeafOf.ne {G : LabelledDigraph V Lᵥ Lₑ} {u v : V} {attr : LeafAttr Lᵥ Lₑ}
    (h : IsDirectedLeafOf G u v attr) : v ≠ u := by
  intro hvu
  subst hvu
  cases hdir : attr.dir with
  | head =>
    have hspec := h.2
    rw [hdir] at hspec
    exact G.loopless v (hspec.1 v |>.mpr rfl)
  | tail =>
    have hspec := h.2
    rw [hdir] at hspec
    exact G.loopless v (hspec.1 v |>.mpr rfl)

/-- **Independence from bidomain dividing (`main.tex:457`)**: a directed leaf `v` of `u` has no
incoming or outgoing arcs to any vertex `w ≠ u`. -/
theorem IsDirectedLeafOf.no_other_arcs {G : LabelledDigraph V Lᵥ Lₑ} {u v w : V}
    {attr : LeafAttr Lᵥ Lₑ} (h : IsDirectedLeafOf G u v attr) (hw : w ≠ u) :
    ¬ G.toDigraph.Adj v w ∧ ¬ G.toDigraph.Adj w v := by
  cases hdir : attr.dir with
  | head =>
    have hspec := h.2
    rw [hdir] at hspec
    exact ⟨hspec.2.1 w, by rw [hspec.1]; exact hw⟩
  | tail =>
    have hspec := h.2
    rw [hdir] at hspec
    exact ⟨by rw [hspec.1]; exact hw, hspec.2.1 w⟩

/-- Two directed leaves of `u` (even with distinct attributes) have no arcs between them. -/
theorem IsDirectedLeafOf.not_adj_of_isDirectedLeafOf {G : LabelledDigraph V Lᵥ Lₑ}
    {u v₁ v₂ : V} {a₁ a₂ : LeafAttr Lᵥ Lₑ}
    (h₁ : IsDirectedLeafOf G u v₁ a₁) (h₂ : IsDirectedLeafOf G u v₂ a₂) :
    ¬ G.toDigraph.Adj v₁ v₂ ∧ ¬ G.toDigraph.Adj v₂ v₁ :=
  h₁.no_other_arcs h₂.ne

/-- Every directed leaf of `u` has a unique leaf attribute (hence attribute groups partition the
leaves of `u`, `main.tex:457`). -/
theorem IsDirectedLeafOf.attr_unique {G : LabelledDigraph V Lᵥ Lₑ} {u v : V}
    {a₁ a₂ : LeafAttr Lᵥ Lₑ} (h₁ : IsDirectedLeafOf G u v a₁) (h₂ : IsDirectedLeafOf G u v a₂) :
    a₁ = a₂ := by
  rcases a₁ with ⟨vl₁, dir₁, el₁⟩
  rcases a₂ with ⟨vl₂, dir₂, el₂⟩
  have hvl : vl₁ = vl₂ := h₁.1.symm.trans h₂.1
  cases dir₁ <;> cases dir₂
  · have hel : el₁ = el₂ := h₁.2.2.2.symm.trans h₂.2.2.2
    simp [hvl, hel]
  · exfalso
    exact h₂.2.2.1 u ((h₁.2.1 u).mpr rfl)
  · exfalso
    exact h₁.2.2.1 u ((h₂.2.1 u).mpr rfl)
  · have hel : el₁ = el₂ := h₁.2.2.2.symm.trans h₂.2.2.2
    simp [hvl, hel]

/-- Any two unmatched directed leaves of matched vertices `(p, q)` sharing the same leaf attribute
`(aᵢ, ± bⱼ)` are legal to match (`main.tex:457`). -/
theorem directed_canExtend_of_isDirectedLeafOf [DecidableEq V₀] [DecidableEq V₁]
    {G₀ : LabelledDigraph V₀ Lᵥ Lₑ} {G₁ : LabelledDigraph V₁ Lᵥ Lₑ}
    {S : CommonLabelledDigraph G₀ G₁} {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    {attr : LeafAttr Lᵥ Lₑ} {x : V₀} {y : V₁}
    (hx : IsDirectedLeafOf G₀ p x attr) (hy : IsDirectedLeafOf G₁ q y attr)
    (hxS : x ∉ S.dom) (hyS : y ∉ S.ran) : S.CanExtend x y := by
  rw [CommonLabelledDigraph.canExtend_iff]
  refine ⟨hxS, hyS, hx.1.trans hy.1.symm, fun a b hab ↦ ?_⟩
  cases hdir : attr.dir with
  | head =>
    have hx' := hx.2; rw [hdir] at hx'
    have hy' := hy.2; rw [hdir] at hy'
    refine ⟨by simp [hx'.2.1, hy'.2.1], ?_, fun h ↦ (hx'.2.1 a h).elim, fun hadj ↦ ?_⟩
    · rw [hx'.1, hy'.1]
      exact ⟨fun hap ↦ S.left_unique (hap ▸ hab) hpq, fun hbq ↦ S.right_unique (hbq ▸ hab) hpq⟩
    · have hap : a = p := (hx'.1 a).mp hadj
      have hbq : b = q := S.left_unique (hap ▸ hab) hpq
      rw [hap, hbq, hx'.2.2, hy'.2.2]
  | tail =>
    have hx' := hx.2; rw [hdir] at hx'
    have hy' := hy.2; rw [hdir] at hy'
    refine ⟨?_, by simp [hx'.2.1, hy'.2.1], fun hadj ↦ ?_, fun h ↦ (hx'.2.1 a h).elim⟩
    · rw [hx'.1, hy'.1]
      exact ⟨fun hap ↦ S.left_unique (hap ▸ hab) hpq, fun hbq ↦ S.right_unique (hbq ▸ hab) hpq⟩
    · have hap : a = p := (hx'.1 a).mp hadj
      have hbq : b = q := S.left_unique (hap ▸ hab) hpq
      rw [hap, hbq, hx'.2.2, hy'.2.2]

/-- Single-step directed labelled LUM exchange lemma (`main.tex:457`): matching an unmatched
same-attribute directed leaf pair `(x, y)` of `(p, q)` preserves optimal extension size. -/
theorem directed_lum_single_step_exchange [DecidableEq V₀] [DecidableEq V₁]
    {G₀ : LabelledDigraph V₀ Lᵥ Lₑ} {G₁ : LabelledDigraph V₁ Lᵥ Lₑ}
    {S T : CommonLabelledDigraph G₀ G₁} (hST : S.Extends T)
    {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    {attr : LeafAttr Lᵥ Lₑ} {x : V₀} {y : V₁}
    (hx : IsDirectedLeafOf G₀ p x attr) (hy : IsDirectedLeafOf G₁ q y attr)
    (hxS : x ∉ S.dom) (hyS : y ∉ S.ran) :
    ∃ T' : CommonLabelledDigraph G₀ G₁,
      (S.insertPair x y (directed_canExtend_of_isDirectedLeafOf hpq hx hy hxS hyS)).Extends T' ∧
      T.size ≤ T'.size := by
  have hsubST : S.pairs ⊆ T.pairs := (CommonLabelledDigraph.extends_iff S T).mp hST
  have hpqT : (p, q) ∈ T.pairs := hsubST hpq
  by_cases hxT : x ∈ T.dom
  · obtain ⟨w, hxwT⟩ := CommonLabelledDigraph.mem_dom_iff.mp hxT
    by_cases hyT : y ∈ T.ran
    · obtain ⟨u, huyT⟩ := CommonLabelledDigraph.mem_ran_iff.mp hyT
      by_cases hux : u = x
      · subst hux
        refine ⟨T, ?_, le_rfl⟩
        rw [CommonLabelledDigraph.extends_iff]
        intro pair hp
        rw [CommonLabelledDigraph.insertPair_pairs, Finset.mem_insert] at hp
        rcases hp with rfl | hpS
        · exact huyT
        · exact hsubST hpS
      · have hwy : w ≠ y := fun h ↦ hux (T.right_unique huyT (h ▸ hxwT))
        have huS : u ∉ S.dom := fun h ↦ by
          obtain ⟨v', huv'⟩ := CommonLabelledDigraph.mem_dom_iff.mp h
          have hv'y : v' = y := T.left_unique (hsubST huv') huyT
          exact hyS (hv'y ▸ CommonLabelledDigraph.snd_mem_ran huv')
        have hup : u ≠ p := fun h ↦ huS (h ▸ CommonLabelledDigraph.fst_mem_dom hpq)
        have hwS : w ∉ S.ran := fun h ↦ by
          obtain ⟨u', hu'w⟩ := CommonLabelledDigraph.mem_ran_iff.mp h
          have hu'x : u' = x := T.right_unique (hsubST hu'w) hxwT
          exact hxS (hu'x ▸ CommonLabelledDigraph.fst_mem_dom hu'w)
        have hwq : w ≠ q := fun h ↦ hwS (h ▸ CommonLabelledDigraph.snd_mem_ran hpq)
        set T₁ := (T.erasePair x w).erasePair u y
        have hxy_ext : T₁.CanExtend x y := by
          rw [CommonLabelledDigraph.canExtend_iff]
          refine ⟨?_, ?_, hx.1.trans hy.1.symm, fun a b hab ↦ ?_⟩
          · intro hx1
            obtain ⟨v, hxv⟩ := CommonLabelledDigraph.mem_dom_iff.mp hx1
            simp only [T₁, CommonLabelledDigraph.erasePair_pairs, Finset.mem_erase] at hxv
            exact hxv.2.1 (Prod.ext rfl (T.left_unique hxv.2.2 hxwT))
          · intro hy1
            obtain ⟨a, hay⟩ := CommonLabelledDigraph.mem_ran_iff.mp hy1
            simp only [T₁, CommonLabelledDigraph.erasePair_pairs, Finset.mem_erase] at hay
            exact hay.1 (Prod.ext (T.right_unique hay.2.2 huyT) rfl)
          · simp only [T₁, CommonLabelledDigraph.erasePair_pairs, Finset.mem_erase] at hab
            cases hdir : attr.dir with
            | head =>
              have hx' := hx.2; rw [hdir] at hx'
              have hy' := hy.2; rw [hdir] at hy'
              refine ⟨by simp [hx'.2.1, hy'.2.1], ?_, fun h ↦ (hx'.2.1 a h).elim, fun hadj ↦ ?_⟩
              · rw [hx'.1, hy'.1]
                exact ⟨fun hap ↦ T.left_unique (hap ▸ hab.2.2) hpqT,
                  fun hbq ↦ T.right_unique (hbq ▸ hab.2.2) hpqT⟩
              · have hap : a = p := (hx'.1 a).mp hadj
                have hbq : b = q := T.left_unique (hap ▸ hab.2.2) hpqT
                rw [hap, hbq, hx'.2.2, hy'.2.2]
            | tail =>
              have hx' := hx.2; rw [hdir] at hx'
              have hy' := hy.2; rw [hdir] at hy'
              refine ⟨?_, by simp [hx'.2.1, hy'.2.1], fun hadj ↦ ?_, fun h ↦ (hx'.2.1 a h).elim⟩
              · rw [hx'.1, hy'.1]
                exact ⟨fun hap ↦ T.left_unique (hap ▸ hab.2.2) hpqT,
                  fun hbq ↦ T.right_unique (hbq ▸ hab.2.2) hpqT⟩
              · have hap : a = p := (hx'.1 a).mp hadj
                have hbq : b = q := T.left_unique (hap ▸ hab.2.2) hpqT
                rw [hap, hbq, hx'.2.2, hy'.2.2]
        set T₂ := T₁.insertPair x y hxy_ext
        have huw_ext : T₂.CanExtend u w := by
          rw [CommonLabelledDigraph.canExtend_iff]
          have huv_lbl : G₀.vLabel u = G₁.vLabel w :=
            (T.vLabel_eq huyT).trans (hy.1.trans (hx.1.symm.trans (T.vLabel_eq hxwT)))
          refine ⟨?_, ?_, huv_lbl, fun a b hab ↦ ?_⟩
          · intro hu2
            obtain ⟨v, huv⟩ := CommonLabelledDigraph.mem_dom_iff.mp hu2
            simp only [T₂, T₁, CommonLabelledDigraph.insertPair_pairs,
              CommonLabelledDigraph.erasePair_pairs, Finset.mem_insert, Finset.mem_erase,
              Prod.mk.injEq] at huv
            rcases huv with ⟨hux', _⟩ | ⟨hne1, _, huvT⟩
            · exact hux hux'
            · exact hne1 (Prod.ext rfl (T.left_unique huvT huyT))
          · intro hw2
            obtain ⟨a, haw⟩ := CommonLabelledDigraph.mem_ran_iff.mp hw2
            simp only [T₂, T₁, CommonLabelledDigraph.insertPair_pairs,
              CommonLabelledDigraph.erasePair_pairs, Finset.mem_insert, Finset.mem_erase,
              Prod.mk.injEq] at haw
            rcases haw with ⟨_, hwy'⟩ | ⟨_, hne2, hawT⟩
            · exact hwy hwy'
            · exact hne2 (Prod.ext (T.right_unique hawT hxwT) rfl)
          · simp only [T₂, T₁, CommonLabelledDigraph.insertPair_pairs,
              CommonLabelledDigraph.erasePair_pairs, Finset.mem_insert, Finset.mem_erase,
              Prod.mk.injEq] at hab
            rcases hab with ⟨rfl, rfl⟩ | ⟨_, _, habT⟩
            · have hno_x := hx.no_other_arcs hup
              have hno_y := hy.no_other_arcs hwq
              exact ⟨by simp [hno_x.2, hno_y.2], by simp [hno_x.1, hno_y.1],
                fun h ↦ (hno_x.2 h).elim, fun h ↦ (hno_x.1 h).elim⟩
            · cases hdir : attr.dir with
              | head =>
                have hx' := hx.2; rw [hdir] at hx'
                have hy' := hy.2; rw [hdir] at hy'
                have h_ua : ¬ G₀.toDigraph.Adj u a :=
                  fun h ↦ hy'.2.1 b ((T.adj_iff huyT habT).mp h)
                have h_wb : ¬ G₁.toDigraph.Adj w b :=
                  fun h ↦ hx'.2.1 a ((T.adj_iff hxwT habT).mpr h)
                have h_au : G₀.toDigraph.Adj a u ↔ G₁.toDigraph.Adj b w := by
                  rw [T.adj_iff habT huyT, ← T.adj_iff habT hxwT, hy'.1, hx'.1]
                  exact ⟨fun hbq ↦ T.right_unique (hbq ▸ habT) hpqT,
                    fun hap ↦ T.left_unique (hap ▸ habT) hpqT⟩
                refine ⟨by simp [h_ua, h_wb], h_au, fun h ↦ (h_ua h).elim, fun hadj ↦ ?_⟩
                have hby : G₁.toDigraph.Adj b y := (T.adj_iff habT huyT).mp hadj
                have hbq : b = q := (hy'.1 b).mp hby
                have hap : a = p := T.right_unique (hbq ▸ habT) hpqT
                have hpx : G₀.toDigraph.Adj p x := (hx'.1 p).mpr rfl
                have h_el1 := T.eLabel_eq habT huyT hadj
                have h_el2 := T.eLabel_eq hpqT hxwT hpx
                rw [hap, hbq] at h_el1 ⊢
                rw [h_el1, hy'.2.2, ← hx'.2.2, h_el2]
              | tail =>
                have hx' := hx.2; rw [hdir] at hx'
                have hy' := hy.2; rw [hdir] at hy'
                have h_au : ¬ G₀.toDigraph.Adj a u :=
                  fun h ↦ hy'.2.1 b ((T.adj_iff habT huyT).mp h)
                have h_bw : ¬ G₁.toDigraph.Adj b w :=
                  fun h ↦ hx'.2.1 a ((T.adj_iff habT hxwT).mpr h)
                have h_ua : G₀.toDigraph.Adj u a ↔ G₁.toDigraph.Adj w b := by
                  rw [T.adj_iff huyT habT, ← T.adj_iff hxwT habT, hy'.1, hx'.1]
                  exact ⟨fun hbq ↦ T.right_unique (hbq ▸ habT) hpqT,
                    fun hap ↦ T.left_unique (hap ▸ habT) hpqT⟩
                refine ⟨h_ua, by simp [h_au, h_bw], fun hadj ↦ ?_, fun h ↦ (h_au h).elim⟩
                have hyb : G₁.toDigraph.Adj y b := (T.adj_iff huyT habT).mp hadj
                have hbq : b = q := (hy'.1 b).mp hyb
                have hap : a = p := T.right_unique (hbq ▸ habT) hpqT
                have hxp : G₀.toDigraph.Adj x p := (hx'.1 p).mpr rfl
                have h_el1 := T.eLabel_eq huyT habT hadj
                have h_el2 := T.eLabel_eq hxwT hpqT hxp
                rw [hap, hbq] at h_el1 ⊢
                rw [h_el1, hy'.2.2, ← hx'.2.2, h_el2]
        set T' := T₂.insertPair u w huw_ext
        have hT'_dom : T'.dom = T.dom := by
          ext a
          simp only [T', T₂, T₁, CommonLabelledDigraph.mem_dom_iff,
            CommonLabelledDigraph.insertPair_pairs, CommonLabelledDigraph.erasePair_pairs,
            Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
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
        refine ⟨T', ?_, ?_⟩
        · rw [CommonLabelledDigraph.extends_iff]
          intro pair hp
          rw [CommonLabelledDigraph.insertPair_pairs, Finset.mem_insert] at hp
          simp only [T', T₂, T₁, CommonLabelledDigraph.insertPair_pairs,
            CommonLabelledDigraph.erasePair_pairs, Finset.mem_insert, Finset.mem_erase]
          rcases hp with rfl | hpS
          · exact Or.inr (Or.inl rfl)
          · refine Or.inr (Or.inr ⟨?_, ?_, hsubST hpS⟩)
            · rintro rfl; exact huS (CommonLabelledDigraph.fst_mem_dom hpS)
            · rintro rfl; exact hxS (CommonLabelledDigraph.fst_mem_dom hpS)
        · rw [← T'.card_dom, ← T.card_dom, hT'_dom]
    · -- Case 2: `x ∈ T.dom`, `y ∉ T.ran`
      set T₁ := T.erasePair x w
      have hxy_ext : T₁.CanExtend x y := by
        rw [CommonLabelledDigraph.canExtend_iff]
        refine ⟨?_, ?_, hx.1.trans hy.1.symm, fun a b hab ↦ ?_⟩
        · intro hx1
          obtain ⟨v, hxv⟩ := CommonLabelledDigraph.mem_dom_iff.mp hx1
          simp only [T₁, CommonLabelledDigraph.erasePair_pairs, Finset.mem_erase] at hxv
          exact hxv.1 (Prod.ext rfl (T.left_unique hxv.2 hxwT))
        · intro hy1
          obtain ⟨a, hay⟩ := CommonLabelledDigraph.mem_ran_iff.mp hy1
          simp only [T₁, CommonLabelledDigraph.erasePair_pairs, Finset.mem_erase] at hay
          exact hyT (CommonLabelledDigraph.snd_mem_ran hay.2)
        · simp only [T₁, CommonLabelledDigraph.erasePair_pairs, Finset.mem_erase] at hab
          cases hdir : attr.dir with
          | head =>
            have hx' := hx.2; rw [hdir] at hx'
            have hy' := hy.2; rw [hdir] at hy'
            refine ⟨by simp [hx'.2.1, hy'.2.1], ?_, fun h ↦ (hx'.2.1 a h).elim, fun hadj ↦ ?_⟩
            · rw [hx'.1, hy'.1]
              exact ⟨fun hap ↦ T.left_unique (hap ▸ hab.2) hpqT,
                fun hbq ↦ T.right_unique (hbq ▸ hab.2) hpqT⟩
            · have hap : a = p := (hx'.1 a).mp hadj
              have hbq : b = q := T.left_unique (hap ▸ hab.2) hpqT
              rw [hap, hbq, hx'.2.2, hy'.2.2]
          | tail =>
            have hx' := hx.2; rw [hdir] at hx'
            have hy' := hy.2; rw [hdir] at hy'
            refine ⟨?_, by simp [hx'.2.1, hy'.2.1], fun hadj ↦ ?_, fun h ↦ (hx'.2.1 a h).elim⟩
            · rw [hx'.1, hy'.1]
              exact ⟨fun hap ↦ T.left_unique (hap ▸ hab.2) hpqT,
                fun hbq ↦ T.right_unique (hbq ▸ hab.2) hpqT⟩
            · have hap : a = p := (hx'.1 a).mp hadj
              have hbq : b = q := T.left_unique (hap ▸ hab.2) hpqT
              rw [hap, hbq, hx'.2.2, hy'.2.2]
      set T' := T₁.insertPair x y hxy_ext
      have hT'_dom : T'.dom = T.dom := by
        ext a
        simp only [T', T₁, CommonLabelledDigraph.mem_dom_iff,
          CommonLabelledDigraph.insertPair_pairs, CommonLabelledDigraph.erasePair_pairs,
          Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
        constructor
        · rintro ⟨b, ⟨rfl, rfl⟩ | ⟨_, habT⟩⟩
          · exact ⟨w, hxwT⟩
          · exact ⟨b, habT⟩
        · rintro ⟨b, habT⟩
          by_cases hax : a = x
          · subst hax; exact ⟨y, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨b, Or.inr ⟨fun h ↦ hax (congrArg Prod.fst h), habT⟩⟩
      refine ⟨T', ?_, ?_⟩
      · rw [CommonLabelledDigraph.extends_iff]
        intro pair hp
        rw [CommonLabelledDigraph.insertPair_pairs, Finset.mem_insert] at hp
        simp only [T', T₁, CommonLabelledDigraph.insertPair_pairs,
          CommonLabelledDigraph.erasePair_pairs, Finset.mem_insert, Finset.mem_erase]
        rcases hp with rfl | hpS
        · exact Or.inl rfl
        · refine Or.inr ⟨?_, hsubST hpS⟩
          rintro rfl; exact hxS (CommonLabelledDigraph.fst_mem_dom hpS)
      · rw [← T'.card_dom, ← T.card_dom, hT'_dom]
  · by_cases hyT : y ∈ T.ran
    · -- Case 3: `x ∉ T.dom`, `y ∈ T.ran`
      obtain ⟨u, huyT⟩ := CommonLabelledDigraph.mem_ran_iff.mp hyT
      set T₁ := T.erasePair u y
      have hxy_ext : T₁.CanExtend x y := by
        rw [CommonLabelledDigraph.canExtend_iff]
        refine ⟨?_, ?_, hx.1.trans hy.1.symm, fun a b hab ↦ ?_⟩
        · intro hx1
          obtain ⟨v, hxv⟩ := CommonLabelledDigraph.mem_dom_iff.mp hx1
          simp only [T₁, CommonLabelledDigraph.erasePair_pairs, Finset.mem_erase] at hxv
          exact hxT (CommonLabelledDigraph.fst_mem_dom hxv.2)
        · intro hy1
          obtain ⟨a, hay⟩ := CommonLabelledDigraph.mem_ran_iff.mp hy1
          simp only [T₁, CommonLabelledDigraph.erasePair_pairs, Finset.mem_erase] at hay
          exact hay.1 (Prod.ext (T.right_unique hay.2 huyT) rfl)
        · simp only [T₁, CommonLabelledDigraph.erasePair_pairs, Finset.mem_erase] at hab
          cases hdir : attr.dir with
          | head =>
            have hx' := hx.2; rw [hdir] at hx'
            have hy' := hy.2; rw [hdir] at hy'
            refine ⟨by simp [hx'.2.1, hy'.2.1], ?_, fun h ↦ (hx'.2.1 a h).elim, fun hadj ↦ ?_⟩
            · rw [hx'.1, hy'.1]
              exact ⟨fun hap ↦ T.left_unique (hap ▸ hab.2) hpqT,
                fun hbq ↦ T.right_unique (hbq ▸ hab.2) hpqT⟩
            · have hap : a = p := (hx'.1 a).mp hadj
              have hbq : b = q := T.left_unique (hap ▸ hab.2) hpqT
              rw [hap, hbq, hx'.2.2, hy'.2.2]
          | tail =>
            have hx' := hx.2; rw [hdir] at hx'
            have hy' := hy.2; rw [hdir] at hy'
            refine ⟨?_, by simp [hx'.2.1, hy'.2.1], fun hadj ↦ ?_, fun h ↦ (hx'.2.1 a h).elim⟩
            · rw [hx'.1, hy'.1]
              exact ⟨fun hap ↦ T.left_unique (hap ▸ hab.2) hpqT,
                fun hbq ↦ T.right_unique (hbq ▸ hab.2) hpqT⟩
            · have hap : a = p := (hx'.1 a).mp hadj
              have hbq : b = q := T.left_unique (hap ▸ hab.2) hpqT
              rw [hap, hbq, hx'.2.2, hy'.2.2]
      set T' := T₁.insertPair x y hxy_ext
      have hT'_ran : T'.ran = T.ran := by
        ext b
        simp only [T', T₁, CommonLabelledDigraph.mem_ran_iff,
          CommonLabelledDigraph.insertPair_pairs, CommonLabelledDigraph.erasePair_pairs,
          Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
        constructor
        · rintro ⟨a, ⟨rfl, rfl⟩ | ⟨_, habT⟩⟩
          · exact ⟨u, huyT⟩
          · exact ⟨a, habT⟩
        · rintro ⟨a, habT⟩
          by_cases hby : b = y
          · subst hby; exact ⟨x, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨a, Or.inr ⟨fun h ↦ hby (congrArg Prod.snd h), habT⟩⟩
      refine ⟨T', ?_, ?_⟩
      · rw [CommonLabelledDigraph.extends_iff]
        intro pair hp
        rw [CommonLabelledDigraph.insertPair_pairs, Finset.mem_insert] at hp
        simp only [T', T₁, CommonLabelledDigraph.insertPair_pairs,
          CommonLabelledDigraph.erasePair_pairs, Finset.mem_insert, Finset.mem_erase]
        rcases hp with rfl | hpS
        · exact Or.inl rfl
        · refine Or.inr ⟨?_, hsubST hpS⟩
          rintro rfl; exact hyS (CommonLabelledDigraph.snd_mem_ran hpS)
      · rw [← T'.card_ran, ← T.card_ran, hT'_ran]
    · -- Case 1: neither `x` nor `y` is matched in `T`
      have hxy_ext : T.CanExtend x y :=
        directed_canExtend_of_isDirectedLeafOf hpqT hx hy hxT hyT
      refine ⟨T.insertPair x y hxy_ext, ?_, ?_⟩
      · rw [CommonLabelledDigraph.extends_iff]
        intro pair hp
        rw [CommonLabelledDigraph.insertPair_pairs, Finset.mem_insert] at hp ⊢
        rcases hp with rfl | hpS
        · exact Or.inl rfl
        · exact Or.inr (hsubST hpS)
      · rw [CommonLabelledDigraph.insertPair_size]
        exact Nat.le_succ _

/-- Validity predicate for a list of same-attribute directed leaf pairs across arbitrary leaf
attribute groups (`main.tex:457`). -/
structure IsValidDirectedLeafPairing [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : LabelledDigraph V₀ Lᵥ Lₑ) (G₁ : LabelledDigraph V₁ Lᵥ Lₑ)
    (S : CommonLabelledDigraph G₀ G₁) (p : V₀) (q : V₁)
    (M : List (V₀ × V₁)) : Prop where
  /-- Left leaves are pairwise distinct. -/
  nodup_left : (M.map Prod.fst).Nodup
  /-- Right leaves are pairwise distinct. -/
  nodup_right : (M.map Prod.snd).Nodup
  /-- Every pair `(x, y) ∈ M` consists of unmatched directed leaves of `p` and `q` sharing a common
  attribute `(aᵢ, ± bⱼ)`. -/
  mem_leaves : ∀ ⦃x : V₀⦄ ⦃y : V₁⦄, (x, y) ∈ M →
    ∃ attr : LeafAttr Lᵥ Lₑ,
      IsDirectedLeafOf G₀ p x attr ∧ IsDirectedLeafOf G₁ q y attr ∧ x ∉ S.dom ∧ y ∉ S.ran

/-- Simultaneously insert a valid list `M` of attributed directed leaf pairs into `S`. -/
noncomputable def insertDirectedLeafPairs [DecidableEq V₀] [DecidableEq V₁]
    {G₀ : LabelledDigraph V₀ Lᵥ Lₑ} {G₁ : LabelledDigraph V₁ Lᵥ Lₑ}
    (S : CommonLabelledDigraph G₀ G₁) {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs) :
    (M : List (V₀ × V₁)) → IsValidDirectedLeafPairing G₀ G₁ S p q M →
      CommonLabelledDigraph G₀ G₁
  | [], _ => S
  | (x, y) :: rest, hM =>
    let hex := hM.mem_leaves (List.mem_cons_self ..)
    let hExt := directed_canExtend_of_isDirectedLeafOf hpq
      hex.choose_spec.1 hex.choose_spec.2.1 hex.choose_spec.2.2.1 hex.choose_spec.2.2.2
    let S' := S.insertPair x y hExt
    have hpq' : (p, q) ∈ S'.pairs := by
      rw [CommonLabelledDigraph.insertPair_pairs]
      exact Finset.mem_insert_of_mem hpq
    have hrest : IsValidDirectedLeafPairing G₀ G₁ S' p q rest := by
      have hnl := List.nodup_cons.mp hM.nodup_left
      have hnr := List.nodup_cons.mp hM.nodup_right
      refine ⟨hnl.2, hnr.2, fun x' y' hmem ↦ ?_⟩
      obtain ⟨attr', hx', hy', hx'S, hy'S⟩ := hM.mem_leaves (List.mem_cons_of_mem _ hmem)
      refine ⟨attr', hx', hy', ?_, ?_⟩
      · rw [CommonLabelledDigraph.insertPair_dom, Finset.mem_insert, not_or]
        exact ⟨fun h ↦ hnl.1 (h ▸ List.mem_map.mpr ⟨(x', y'), hmem, rfl⟩), hx'S⟩
      · rw [CommonLabelledDigraph.insertPair_ran, Finset.mem_insert, not_or]
        exact ⟨fun h ↦ hnr.1 (h ▸ List.mem_map.mpr ⟨(x', y'), hmem, rfl⟩), hy'S⟩
    insertDirectedLeafPairs S' hpq' rest hrest

lemma insertDirectedLeafPairs_size [DecidableEq V₀] [DecidableEq V₁]
    {G₀ : LabelledDigraph V₀ Lᵥ Lₑ} {G₁ : LabelledDigraph V₁ Lᵥ Lₑ}
    {S : CommonLabelledDigraph G₀ G₁} {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    (M : List (V₀ × V₁)) (hM : IsValidDirectedLeafPairing G₀ G₁ S p q M) :
    (insertDirectedLeafPairs S hpq M hM).size = S.size + M.length := by
  induction M generalizing S with
  | nil => simp [insertDirectedLeafPairs]
  | cons xy rest ih =>
    rcases xy with ⟨x, y⟩
    unfold insertDirectedLeafPairs
    dsimp only
    rw [ih, CommonLabelledDigraph.insertPair_size, List.length_cons]
    omega

/-- **Directed and Labelled LUM Optimality (`main.tex:457`)**:
when `(p, q)` is matched in `S`, partitioning unmatched directed leaves of `p` and `q` by leaf
attribute `(aᵢ, ± bⱼ)` and matching as many pairs as possible across all attribute groups preserves
exact MCS optimality. -/
theorem directed_lum_optimality [DecidableEq V₀] [DecidableEq V₁]
    {G₀ : LabelledDigraph V₀ Lᵥ Lₑ} {G₁ : LabelledDigraph V₁ Lᵥ Lₑ}
    {S T : CommonLabelledDigraph G₀ G₁} (hST : S.Extends T)
    {p : V₀} {q : V₁} (hpq : (p, q) ∈ S.pairs)
    (M : List (V₀ × V₁)) (hM : IsValidDirectedLeafPairing G₀ G₁ S p q M) :
    ∃ T' : CommonLabelledDigraph G₀ G₁,
      (insertDirectedLeafPairs S hpq M hM).Extends T' ∧ T.size ≤ T'.size := by
  induction M generalizing S T with
  | nil => exact ⟨T, hST, le_rfl⟩
  | cons xy rest ih =>
    rcases xy with ⟨x, y⟩
    unfold insertDirectedLeafPairs
    dsimp only
    have hex := hM.mem_leaves (List.mem_cons_self ..)
    obtain ⟨T₁, hS₁T₁, hle₁⟩ := directed_lum_single_step_exchange hST hpq
      hex.choose_spec.1 hex.choose_spec.2.1 hex.choose_spec.2.2.1 hex.choose_spec.2.2.2
    obtain ⟨T₂, hS₂T₂, hle₂⟩ := ih hS₁T₁ _ _
    exact ⟨T₂, hS₂T₂, hle₁.trans hle₂⟩

/-- For any finite collection of distinct leaf attribute groups `attrs`, matching as many unmatched
directed leaf pairs as possible in every group yields a valid pairing of exact size
`∑ attr ∈ attrs, min(|L₀(attr)|, |L₁(attr)|)` (`main.tex:457`, Fig. 2). -/
theorem exists_maximal_attributed_leaf_pairing [DecidableEq V₀] [DecidableEq V₁]
    {G₀ : LabelledDigraph V₀ Lᵥ Lₑ} {G₁ : LabelledDigraph V₁ Lᵥ Lₑ}
    {S : CommonLabelledDigraph G₀ G₁} {p : V₀} {q : V₁}
    (attrs : List (LeafAttr Lᵥ Lₑ)) (hattrs : attrs.Nodup)
    (L₀ : LeafAttr Lᵥ Lₑ → Finset V₀) (L₁ : LeafAttr Lᵥ Lₑ → Finset V₁)
    (hL₀ : ∀ a ∈ attrs, ∀ x ∈ L₀ a, IsDirectedLeafOf G₀ p x a ∧ x ∉ S.dom)
    (hL₁ : ∀ a ∈ attrs, ∀ y ∈ L₁ a, IsDirectedLeafOf G₁ q y a ∧ y ∉ S.ran) :
    ∃ M : List (V₀ × V₁),
      IsValidDirectedLeafPairing G₀ G₁ S p q M ∧
      M.length = (attrs.map (fun a ↦ min (L₀ a).card (L₁ a).card)).sum := by
  suffices hstrong : ∃ M : List (V₀ × V₁),
      (M.map Prod.fst).Nodup ∧
      (M.map Prod.snd).Nodup ∧
      (∀ ⦃x : V₀⦄ ⦃y : V₁⦄, (x, y) ∈ M →
        ∃ a ∈ attrs, IsDirectedLeafOf G₀ p x a ∧ IsDirectedLeafOf G₁ q y a ∧
          x ∉ S.dom ∧ y ∉ S.ran) ∧
      M.length = (attrs.map (fun a ↦ min (L₀ a).card (L₁ a).card)).sum by
    obtain ⟨M, hl, hr, hmem, hlen⟩ := hstrong
    exact ⟨M, ⟨hl, hr, fun x y hxy ↦
      let ⟨a, _, hx, hy, hxS, hyS⟩ := hmem hxy
      ⟨a, hx, hy, hxS, hyS⟩⟩, hlen⟩
  induction attrs with
  | nil =>
    exact ⟨[], List.nodup_nil, List.nodup_nil, by simp, rfl⟩
  | cons a rest ih =>
    rw [List.nodup_cons] at hattrs
    obtain ⟨M_rest, hnl_rest, hnr_rest, hmem_rest, hlen_rest⟩ := ih hattrs.2
      (fun a' ha' ↦ hL₀ a' (List.mem_cons_of_mem _ ha'))
      (fun a' ha' ↦ hL₁ a' (List.mem_cons_of_mem _ ha'))
    let l₀ := (L₀ a).toList
    let l₁ := (L₁ a).toList
    let M_a := l₀.zip l₁
    have hnodup_la : (M_a.map Prod.fst).Nodup := by
      have htake : M_a.map Prod.fst = l₀.take (min l₀.length l₁.length) := by
        refine List.ext_getElem (by simp [M_a]) (fun i h₁ h₂ ↦ ?_)
        simp [M_a]
      rw [htake]
      exact (Finset.nodup_toList (L₀ a)).take
    have hnodup_ra : (M_a.map Prod.snd).Nodup := by
      have htake : M_a.map Prod.snd = l₁.take (min l₀.length l₁.length) := by
        refine List.ext_getElem (by simp [M_a]) (fun i h₁ h₂ ↦ ?_)
        simp [M_a]
      rw [htake]
      exact (Finset.nodup_toList (L₁ a)).take
    have hdisj_l : ∀ x ∈ M_a.map Prod.fst, x ∉ M_rest.map Prod.fst := by
      intro x hx hx_rest
      rw [List.mem_map] at hx hx_rest
      rcases hx with ⟨⟨x₁, y₁⟩, hxy₁, rfl⟩
      rcases hx_rest with ⟨⟨x₂, y₂⟩, hxy₂, hx_eq⟩
      dsimp only at hx_eq
      subst hx_eq
      have hxa : IsDirectedLeafOf G₀ p x₂ a :=
        (hL₀ a (List.mem_cons_self ..) x₂ (Finset.mem_toList.mp (List.of_mem_zip hxy₁).1)).1
      obtain ⟨a', ha'rest, hx₂a', _, _, _⟩ := hmem_rest hxy₂
      exact hattrs.1 (hxa.attr_unique hx₂a' ▸ ha'rest)
    have hdisj_r : ∀ y ∈ M_a.map Prod.snd, y ∉ M_rest.map Prod.snd := by
      intro y hy hy_rest
      rw [List.mem_map] at hy hy_rest
      rcases hy with ⟨⟨x₁, y₁⟩, hxy₁, rfl⟩
      rcases hy_rest with ⟨⟨x₂, y₂⟩, hxy₂, hy_eq⟩
      dsimp only at hy_eq
      subst hy_eq
      have hya : IsDirectedLeafOf G₁ q y₂ a :=
        (hL₁ a (List.mem_cons_self ..) y₂ (Finset.mem_toList.mp (List.of_mem_zip hxy₁).2)).1
      obtain ⟨a', ha'rest, _, hy₂a', _, _⟩ := hmem_rest hxy₂
      exact hattrs.1 (hya.attr_unique hy₂a' ▸ ha'rest)
    refine ⟨M_a ++ M_rest, ?_, ?_, ?_, ?_⟩
    · rw [List.map_append, List.nodup_append]
      exact ⟨hnodup_la, hnl_rest, fun x hx _ hx' heq ↦ hdisj_l x hx (heq ▸ hx')⟩
    · rw [List.map_append, List.nodup_append]
      exact ⟨hnodup_ra, hnr_rest, fun y hy _ hy' heq ↦ hdisj_r y hy (heq ▸ hy')⟩
    · intro x y hxy
      rcases List.mem_append.mp hxy with hxy_a | hxy_r
      · have hx0 : x ∈ L₀ a := Finset.mem_toList.mp (List.of_mem_zip hxy_a).1
        have hy1 : y ∈ L₁ a := Finset.mem_toList.mp (List.of_mem_zip hxy_a).2
        have hl0 := hL₀ a (List.mem_cons_self ..) x hx0
        have hl1 := hL₁ a (List.mem_cons_self ..) y hy1
        exact ⟨a, List.mem_cons_self .., hl0.1, hl1.1, hl0.2, hl1.2⟩
      · obtain ⟨a', ha', hx, hy, hxS, hyS⟩ := hmem_rest hxy_r
        exact ⟨a', List.mem_cons_of_mem _ ha', hx, hy, hxS, hyS⟩
    · rw [List.length_append, hlen_rest]
      simp [M_a, l₀, l₁]

end LabelledDigraph

end Papers.arxiv_2201_06252
