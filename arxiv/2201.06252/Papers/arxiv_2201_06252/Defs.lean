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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Max

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-!
# Core Definitions for Maximum Common (Connected) Induced Subgraph and Bidomains

This module defines the fundamental mathematical objects from Sections 2 and 3.1 of
Jianrong Zhou, Kun He, Jiongzhi Zheng, Chu-Min Li, and Yanli Liu,
*A Strengthened Branch and Bound Algorithm for the Maximum Common (Connected) Subgraph Problem*
(`arXiv:2201.06252`, `main.tex`):

* `CommonSubgraph`: common induced subgraphs of two simple graphs `G₀` and `G₁` represented as a
  finite set of matched vertex pairs, together with the canonical equivalence to induced subgraph
  isomorphisms `G₀.induce S.dom ≃g G₁.induce S.ran` (`main.tex:207-211`).
* `IsMCS`, `mcsSize`, `IsMCCS`, `mccsSize`: optimality predicates and exact maximum sizes for the
  Maximum Common induced Subgraph (MCS) and Maximum Common Connected induced Subgraph (MCCS)
  problems (`main.tex:213-215`).
* `Bidomain`, `overEstimate`, `leftLabel`, `rightLabel`, `IsBidomainPartition`, `initBidomains`,
  `divideBidomains`, `removeLeftVertex`, `erasePairFromBidomains`: the McSplit bidomain and label
  class framework from Section 3.1 (`main.tex:279-309`, Eq. (1)).
-/

public section

namespace Papers.arxiv_2201_06252

/-! ### Common Induced Subgraphs (Section 2) -/

section CommonSubgraph

variable {V₀ V₁ : Type*} {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}

/-- A common induced subgraph of two simple graphs `G₀` and `G₁`, represented as a finite set of
matched vertex pairs `⟨v, φ(v)⟩` whose left and right projections are in bijection and preserve
adjacency in both directions (`main.tex:207-211`). -/
@[ext]
structure CommonSubgraph (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) where
  /-- The finite set of matched vertex pairs. -/
  pairs : Finset (V₀ × V₁)
  /-- Each left vertex is matched to at most one right vertex. -/
  left_unique : ∀ ⦃u : V₀⦄ ⦃v₁ v₂ : V₁⦄, (u, v₁) ∈ pairs → (u, v₂) ∈ pairs → v₁ = v₂
  /-- Each right vertex is matched to at most one left vertex. -/
  right_unique : ∀ ⦃u₁ u₂ : V₀⦄ ⦃v : V₁⦄, (u₁, v) ∈ pairs → (u₂, v) ∈ pairs → u₁ = u₂
  /-- Adjacency in `G₀` between matched left vertices matches adjacency in `G₁` between their
  partners. -/
  adj_iff : ∀ ⦃u₁ u₂ : V₀⦄ ⦃v₁ v₂ : V₁⦄,
    (u₁, v₁) ∈ pairs → (u₂, v₂) ∈ pairs → (G₀.Adj u₁ u₂ ↔ G₁.Adj v₁ v₂)

namespace CommonSubgraph

/-- The empty common induced subgraph. -/
def empty (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) : CommonSubgraph G₀ G₁ where
  pairs := ∅
  left_unique := by simp
  right_unique := by simp
  adj_iff := by simp

instance : Inhabited (CommonSubgraph G₀ G₁) := ⟨empty G₀ G₁⟩

/-- The number of matched vertex pairs (vertices of the common induced subgraph). -/
def size (S : CommonSubgraph G₀ G₁) : ℕ := S.pairs.card

/-- The set of matched vertices in `G₀`. -/
def dom [DecidableEq V₀] (S : CommonSubgraph G₀ G₁) : Finset V₀ :=
  S.pairs.image Prod.fst

/-- The set of matched vertices in `G₁`. -/
def ran [DecidableEq V₁] (S : CommonSubgraph G₀ G₁) : Finset V₁ :=
  S.pairs.image Prod.snd

/-- One common induced subgraph extends another if every matched pair of the first belongs to the
second. -/
def Extends (S T : CommonSubgraph G₀ G₁) : Prop :=
  S.pairs ⊆ T.pairs

lemma size_eq_card (S : CommonSubgraph G₀ G₁) : S.size = S.pairs.card := by rfl

lemma extends_iff (S T : CommonSubgraph G₀ G₁) : S.Extends T ↔ S.pairs ⊆ T.pairs := by rfl

@[simp]
lemma empty_pairs : (empty G₀ G₁).pairs = ∅ := by rfl

@[simp]
lemma empty_size : (empty G₀ G₁).size = 0 := by rfl

@[simp]
lemma empty_dom [DecidableEq V₀] : (empty G₀ G₁).dom = ∅ := by rfl

@[simp]
lemma empty_ran [DecidableEq V₁] : (empty G₀ G₁).ran = ∅ := by rfl

@[simp]
lemma empty_extends (S : CommonSubgraph G₀ G₁) : (empty G₀ G₁).Extends S :=
  Finset.empty_subset _

lemma extends_refl (S : CommonSubgraph G₀ G₁) : S.Extends S := Finset.Subset.rfl

lemma extends_trans {S T U : CommonSubgraph G₀ G₁} (h₁ : S.Extends T) (h₂ : T.Extends U) :
    S.Extends U := Finset.Subset.trans h₁ h₂

lemma size_le_of_extends {S T : CommonSubgraph G₀ G₁} (h : S.Extends T) : S.size ≤ T.size :=
  Finset.card_le_card h

lemma mem_dom_iff [DecidableEq V₀] {S : CommonSubgraph G₀ G₁} {u : V₀} :
    u ∈ S.dom ↔ ∃ v : V₁, (u, v) ∈ S.pairs := by
  simp [dom]

lemma mem_ran_iff [DecidableEq V₁] {S : CommonSubgraph G₀ G₁} {v : V₁} :
    v ∈ S.ran ↔ ∃ u : V₀, (u, v) ∈ S.pairs := by
  simp [ran]

lemma fst_mem_dom [DecidableEq V₀] {S : CommonSubgraph G₀ G₁} {u : V₀} {v : V₁}
    (h : (u, v) ∈ S.pairs) : u ∈ S.dom :=
  mem_dom_iff.mpr ⟨v, h⟩

lemma snd_mem_ran [DecidableEq V₁] {S : CommonSubgraph G₀ G₁} {u : V₀} {v : V₁}
    (h : (u, v) ∈ S.pairs) : v ∈ S.ran :=
  mem_ran_iff.mpr ⟨u, h⟩

lemma card_dom [DecidableEq V₀] (S : CommonSubgraph G₀ G₁) : S.dom.card = S.size := by
  unfold dom size
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  exact Prod.ext hxy (S.left_unique hx (hxy ▸ hy))

lemma card_ran [DecidableEq V₁] (S : CommonSubgraph G₀ G₁) : S.ran.card = S.size := by
  unfold ran size
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  exact Prod.ext (S.right_unique hx (hxy ▸ hy)) hxy

lemma size_le_card_left [Fintype V₀] (S : CommonSubgraph G₀ G₁) :
    S.size ≤ Fintype.card V₀ := by
  classical
  rw [← S.card_dom]
  exact Finset.card_le_univ S.dom

lemma size_le_card_right [Fintype V₁] (S : CommonSubgraph G₀ G₁) :
    S.size ≤ Fintype.card V₁ := by
  classical
  rw [← S.card_ran]
  exact Finset.card_le_univ S.ran

/-- A pair `(p, q)` can legally extend `S` when `p` and `q` are unmatched and have identical
adjacency to every already-matched pair in `S`. -/
def CanExtend (S : CommonSubgraph G₀ G₁) (p : V₀) (q : V₁) : Prop :=
  (∀ v, (p, v) ∉ S.pairs) ∧ (∀ u, (u, q) ∉ S.pairs) ∧
    ∀ ⦃u : V₀⦄ ⦃v : V₁⦄, (u, v) ∈ S.pairs → (G₀.Adj p u ↔ G₁.Adj q v)

lemma canExtend_iff [DecidableEq V₀] [DecidableEq V₁] {S : CommonSubgraph G₀ G₁} {p : V₀} {q : V₁} :
    S.CanExtend p q ↔ p ∉ S.dom ∧ q ∉ S.ran ∧
      ∀ ⦃u : V₀⦄ ⦃v : V₁⦄, (u, v) ∈ S.pairs → (G₀.Adj p u ↔ G₁.Adj q v) := by
  simp [CanExtend, mem_dom_iff, mem_ran_iff]

/-- Insert a legal vertex pair `(p, q)` into a common induced subgraph `S`. -/
def insertPair [DecidableEq V₀] [DecidableEq V₁] (S : CommonSubgraph G₀ G₁) (p : V₀) (q : V₁)
    (h : S.CanExtend p q) : CommonSubgraph G₀ G₁ where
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
  adj_iff := by
    intro u₁ u₂ v₁ v₂ h₁ h₂
    simp only [Finset.mem_insert, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases h₂ with ⟨rfl, rfl⟩ | h₂
    · simp
    · exact h.2.2 h₂
    · simpa only [SimpleGraph.adj_comm] using h.2.2 h₁
    · exact S.adj_iff h₁ h₂

@[simp]
lemma insertPair_pairs [DecidableEq V₀] [DecidableEq V₁] {S : CommonSubgraph G₀ G₁} {p : V₀}
    {q : V₁} (h : S.CanExtend p q) : (S.insertPair p q h).pairs = insert (p, q) S.pairs := by rfl

lemma insertPair_size [DecidableEq V₀] [DecidableEq V₁] {S : CommonSubgraph G₀ G₁} {p : V₀}
    {q : V₁} (h : S.CanExtend p q) : (S.insertPair p q h).size = S.size + 1 := by
  unfold size
  rw [insertPair_pairs, Finset.card_insert_of_notMem (h.1 q)]

lemma insertPair_dom [DecidableEq V₀] [DecidableEq V₁] {S : CommonSubgraph G₀ G₁} {p : V₀}
    {q : V₁} (h : S.CanExtend p q) : (S.insertPair p q h).dom = insert p S.dom := by
  simp [dom]

lemma insertPair_ran [DecidableEq V₀] [DecidableEq V₁] {S : CommonSubgraph G₀ G₁} {p : V₀}
    {q : V₁} (h : S.CanExtend p q) : (S.insertPair p q h).ran = insert q S.ran := by
  simp [ran]

lemma extends_insertPair [DecidableEq V₀] [DecidableEq V₁] {S : CommonSubgraph G₀ G₁} {p : V₀}
    {q : V₁} (h : S.CanExtend p q) : S.Extends (S.insertPair p q h) :=
  Finset.subset_insert _ _

/-- Restrict a common induced subgraph to a subset of its matched pairs. -/
def filterPairs (S : CommonSubgraph G₀ G₁) (P : V₀ × V₁ → Prop) [DecidablePred P] :
    CommonSubgraph G₀ G₁ where
  pairs := S.pairs.filter P
  left_unique _ _ _ h₁ h₂ := S.left_unique (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
  right_unique _ _ _ h₁ h₂ :=
    S.right_unique (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
  adj_iff _ _ _ _ h₁ h₂ := S.adj_iff (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1

@[simp]
lemma filterPairs_pairs (S : CommonSubgraph G₀ G₁) (P : V₀ × V₁ → Prop) [DecidablePred P] :
    (S.filterPairs P).pairs = S.pairs.filter P := by rfl

/-- Erase a specific pair `(u, v)` from a common induced subgraph. -/
def erasePair [DecidableEq V₀] [DecidableEq V₁] (S : CommonSubgraph G₀ G₁) (u : V₀) (v : V₁) :
    CommonSubgraph G₀ G₁ where
  pairs := S.pairs.erase (u, v)
  left_unique _ _ _ h₁ h₂ := S.left_unique (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂)
  right_unique _ _ _ h₁ h₂ :=
    S.right_unique (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂)
  adj_iff _ _ _ _ h₁ h₂ := S.adj_iff (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂)

@[simp]
lemma erasePair_pairs [DecidableEq V₀] [DecidableEq V₁] (S : CommonSubgraph G₀ G₁)
    (u : V₀) (v : V₁) : (S.erasePair u v).pairs = S.pairs.erase (u, v) := by rfl

lemma erasePair_size [DecidableEq V₀] [DecidableEq V₁] {S : CommonSubgraph G₀ G₁} {u : V₀}
    {v : V₁} (h : (u, v) ∈ S.pairs) : (S.erasePair u v).size + 1 = S.size := by
  unfold size
  rw [erasePair_pairs, Finset.card_erase_add_one h]

/-- Build a single-pair common induced subgraph from any vertex of `G₀` and any vertex of `G₁`. -/
def singleton (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) (p : V₀) (q : V₁) :
    CommonSubgraph G₀ G₁ where
  pairs := {(p, q)}
  left_unique := by
    intro u v₁ v₂ h₁ h₂
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
    exact h₁.2.trans h₂.2.symm
  right_unique := by
    intro u₁ u₂ v h₁ h₂
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
    exact h₁.1.trans h₂.1.symm
  adj_iff := by
    intro u₁ u₂ v₁ v₂ h₁ h₂
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩
    rcases h₂ with ⟨rfl, rfl⟩
    simp

@[simp]
lemma singleton_pairs (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) (p : V₀) (q : V₁) :
    (singleton G₀ G₁ p q).pairs = {(p, q)} := by rfl

@[simp]
lemma singleton_size (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) (p : V₀) (q : V₁) :
    (singleton G₀ G₁ p q).size = 1 := by
  simp [size]

@[simp]
lemma singleton_dom [DecidableEq V₀] (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) (p : V₀) (q : V₁) :
    (singleton G₀ G₁ p q).dom = {p} := by
  simp [dom]

@[simp]
lemma singleton_ran [DecidableEq V₁] (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) (p : V₀) (q : V₁) :
    (singleton G₀ G₁ p q).ran = {q} := by
  simp [ran]

/-- The induced subgraph isomorphism `G₀[S.dom] ≃g G₁[S.ran]` associated with a
`CommonSubgraph G₀ G₁` (`main.tex:209-211`). -/
noncomputable def toIso [DecidableEq V₀] [DecidableEq V₁] (S : CommonSubgraph G₀ G₁) :
    G₀.induce (S.dom : Set V₀) ≃g G₁.induce (S.ran : Set V₁) where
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
  map_rel_iff' := by
    intro u₁ u₂
    have h₁ : (u₁.1, (mem_dom_iff.mp u₁.2).choose) ∈ S.pairs := (mem_dom_iff.mp u₁.2).choose_spec
    have h₂ : (u₂.1, (mem_dom_iff.mp u₂.2).choose) ∈ S.pairs := (mem_dom_iff.mp u₂.2).choose_spec
    exact (S.adj_iff h₁ h₂).symm

/-- Construct a `CommonSubgraph G₀ G₁` from an isomorphism between finite induced subgraphs of
`G₀` and `G₁` (`main.tex:209-211`). -/
def ofIso [DecidableEq V₀] [DecidableEq V₁] {A : Finset V₀} {B : Finset V₁}
    (φ : G₀.induce (A : Set V₀) ≃g G₁.induce (B : Set V₁)) : CommonSubgraph G₀ G₁ where
  pairs := A.attach.image (fun u ↦ (u.1, (φ ⟨u.1, u.2⟩).1))
  left_unique := by
    intro u v₁ v₂ h₁ h₂
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨a₁, ha₁, rfl, rfl⟩
    rcases h₂ with ⟨a₂, ha₂, h_eq, rfl⟩
    subst h_eq
    rfl
  right_unique := by
    intro u₁ u₂ v h₁ h₂
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨a₁, ha₁, rfl, hv₁⟩
    rcases h₂ with ⟨a₂, ha₂, rfl, hv₂⟩
    have hφ : φ ⟨a₁, ha₁⟩ = φ ⟨a₂, ha₂⟩ := Subtype.ext (hv₁.trans hv₂.symm)
    exact congrArg Subtype.val (φ.injective hφ)
  adj_iff := by
    intro u₁ u₂ v₁ v₂ h₁ h₂
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨a₁, ha₁, rfl, rfl⟩
    rcases h₂ with ⟨a₂, ha₂, rfl, rfl⟩
    exact (φ.map_rel_iff (a := ⟨a₁, ha₁⟩) (b := ⟨a₂, ha₂⟩)).symm

lemma ofIso_dom [DecidableEq V₀] [DecidableEq V₁] {A : Finset V₀} {B : Finset V₁}
    (φ : G₀.induce (A : Set V₀) ≃g G₁.induce (B : Set V₁)) : (ofIso φ).dom = A := by
  ext u
  simp only [dom, ofIso, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨a, ha, rfl, _⟩, rfl⟩
    exact ha
  · intro hu
    exact ⟨u, (φ ⟨u, hu⟩).1, ⟨u, hu, rfl, rfl⟩, rfl⟩

lemma ofIso_ran [DecidableEq V₀] [DecidableEq V₁] {A : Finset V₀} {B : Finset V₁}
    (φ : G₀.induce (A : Set V₀) ≃g G₁.induce (B : Set V₁)) : (ofIso φ).ran = B := by
  ext v
  simp only [ran, ofIso, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨a, ha, rfl, rfl⟩, rfl⟩
    exact (φ ⟨a, ha⟩).2
  · intro hv
    let u := φ.symm ⟨v, hv⟩
    refine ⟨u.1, v, ⟨u.1, u.2, rfl, ?_⟩, rfl⟩
    exact congrArg Subtype.val (φ.apply_symm_apply ⟨v, hv⟩)

lemma ofIso_size [DecidableEq V₀] [DecidableEq V₁] {A : Finset V₀} {B : Finset V₁}
    (φ : G₀.induce (A : Set V₀) ≃g G₁.induce (B : Set V₁)) : (ofIso φ).size = A.card := by
  rw [← (ofIso φ).card_dom, ofIso_dom]

/-- Exact equivalence between the vertex-pair representation and induced subgraph isomorphisms
(`main.tex:209-211`). -/
theorem exists_commonSubgraph_of_size_iff_exists_iso_induce
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) (k : ℕ) :
    (∃ S : CommonSubgraph G₀ G₁, S.size = k) ↔
      ∃ (A : Finset V₀) (B : Finset V₁), A.card = k ∧
        Nonempty (G₀.induce (A : Set V₀) ≃g G₁.induce (B : Set V₁)) := by
  classical
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨S.dom, S.ran, S.card_dom, ⟨S.toIso⟩⟩
  · rintro ⟨A, B, hA, ⟨φ⟩⟩
    exact ⟨ofIso φ, by rw [ofIso_size, hA]⟩

/-- A common induced subgraph is connected if the induced subgraph on its left vertices is
connected (`main.tex:215`). -/
def IsConnected [DecidableEq V₀] (S : CommonSubgraph G₀ G₁) : Prop :=
  (G₀.induce (S.dom : Set V₀)).Connected

lemma isConnected_iff [DecidableEq V₀] (S : CommonSubgraph G₀ G₁) :
    S.IsConnected ↔ (G₀.induce (S.dom : Set V₀)).Connected := by rfl

/-- Connectedness of a common induced subgraph is symmetric between `G₀` and `G₁`. -/
theorem isConnected_iff_ran [DecidableEq V₀] [DecidableEq V₁] (S : CommonSubgraph G₀ G₁) :
    S.IsConnected ↔ (G₁.induce (S.ran : Set V₁)).Connected :=
  SimpleGraph.Iso.connected_iff S.toIso

/-- Every singleton common induced subgraph is connected. -/
theorem isConnected_singleton [DecidableEq V₀] (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁)
    (p : V₀) (q : V₁) : (singleton G₀ G₁ p q).IsConnected := by
  unfold IsConnected
  rw [singleton_dom]
  have hne : Nonempty (({p} : Finset V₀) : Set V₀) := ⟨⟨p, by simp⟩⟩
  refine SimpleGraph.Connected.mk (nonempty := hne) (preconnected := fun u v ↦ ?_)
  have hu : u = ⟨p, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp u.2)
  have hv : v = ⟨p, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp v.2)
  rw [hu, hv]

/-- Adding a new vertex pair `(p, q)` adjacent to an already-matched vertex preserves
connectedness. -/
theorem isConnected_insertPair_of_adj [DecidableEq V₀] [DecidableEq V₁]
    {S : CommonSubgraph G₀ G₁} {p : V₀} {q : V₁} (hS : S.IsConnected) (hext : S.CanExtend p q)
    {u : V₀} (hu : u ∈ S.dom) (hadj : G₀.Adj p u) : (S.insertPair p q hext).IsConnected := by
  unfold IsConnected at hS ⊢
  rw [insertPair_dom]
  have hsub : (S.dom : Set V₀) ⊆ ((insert p S.dom : Finset V₀) : Set V₀) := by
    intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))
  have hreach_old : ∀ a b : S.dom,
      (G₀.induce ((insert p S.dom : Finset V₀) : Set V₀)).Reachable
        ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩ := by
    intro a b
    exact (hS.preconnected a b).map (G₀.induceHomOfLE hsub).toHom
  have hp_mem : p ∈ ((insert p S.dom : Finset V₀) : Set V₀) :=
    Finset.mem_coe.mpr (Finset.mem_insert_self p S.dom)
  have hu_mem : u ∈ ((insert p S.dom : Finset V₀) : Set V₀) := hsub (Finset.mem_coe.mpr hu)
  have hp_u : (G₀.induce ((insert p S.dom : Finset V₀) : Set V₀)).Reachable
      ⟨p, hp_mem⟩ ⟨u, hu_mem⟩ :=
    SimpleGraph.Adj.reachable hadj
  have hne : Nonempty ((insert p S.dom : Finset V₀) : Set V₀) := ⟨⟨p, hp_mem⟩⟩
  refine SimpleGraph.Connected.mk (nonempty := hne) (preconnected := fun x y ↦ ?_)
  have h_to_u : ∀ z : ((insert p S.dom : Finset V₀) : Set V₀),
      (G₀.induce ((insert p S.dom : Finset V₀) : Set V₀)).Reachable z ⟨u, hu_mem⟩ := by
    intro z
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp z.2) with hzp | hzS
    · have : z = ⟨p, hp_mem⟩ := Subtype.ext hzp
      rw [this]
      exact hp_u
    · exact hreach_old ⟨z.1, Finset.mem_coe.mpr hzS⟩ ⟨u, Finset.mem_coe.mpr hu⟩
  exact (h_to_u x).trans (h_to_u y).symm

/-- `S` is a Maximum Common induced Subgraph (MCS) of `G₀` and `G₁` (`main.tex:213-214`). -/
def IsMCS (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) (S : CommonSubgraph G₀ G₁) : Prop :=
  ∀ T : CommonSubgraph G₀ G₁, T.size ≤ S.size

/-- `S` is a Maximum Common Connected induced Subgraph (MCCS) of `G₀` and `G₁`
(`main.tex:215`). -/
def IsMCCS [DecidableEq V₀] (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁)
    (S : CommonSubgraph G₀ G₁) : Prop :=
  S.IsConnected ∧ ∀ T : CommonSubgraph G₀ G₁, T.IsConnected → T.size ≤ S.size

lemma isMCS_iff (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) (S : CommonSubgraph G₀ G₁) :
    IsMCS G₀ G₁ S ↔ ∀ T : CommonSubgraph G₀ G₁, T.size ≤ S.size := by rfl

lemma isMCCS_iff [DecidableEq V₀] (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁)
    (S : CommonSubgraph G₀ G₁) :
    IsMCCS G₀ G₁ S ↔ S.IsConnected ∧ ∀ T : CommonSubgraph G₀ G₁, T.IsConnected → T.size ≤ S.size :=
  by rfl

/-- Existence of a Maximum Common induced Subgraph whenever `G₀` has finitely many vertices. -/
theorem exists_isMCS [Finite V₀] (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) :
    ∃ S : CommonSubgraph G₀ G₁, IsMCS G₀ G₁ S := by
  classical
  have := Fintype.ofFinite V₀
  let sizes : Finset ℕ := (Finset.range (Fintype.card V₀ + 1)).filter
    (fun k ↦ ∃ S : CommonSubgraph G₀ G₁, S.size = k)
  have h0 : 0 ∈ sizes := by
    simp only [sizes, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos _, empty G₀ G₁, rfl⟩
  let m := sizes.max' ⟨0, h0⟩
  have hm : m ∈ sizes := Finset.max'_mem sizes ⟨0, h0⟩
  obtain ⟨S, hS⟩ := (Finset.mem_filter.mp hm).2
  refine ⟨S, fun T ↦ ?_⟩
  have hT : T.size ∈ sizes := by
    simp only [sizes, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le T.size_le_card_left, T, rfl⟩
  rw [hS]
  exact Finset.le_max' sizes T.size hT

/-- The exact vertex cardinality of a Maximum Common induced Subgraph when `G₀` is finite. -/
noncomputable def mcsSize [Finite V₀]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) : ℕ :=
  (exists_isMCS G₀ G₁).choose.size

theorem size_le_mcsSize [Finite V₀] (S : CommonSubgraph G₀ G₁) :
    S.size ≤ mcsSize G₀ G₁ :=
  (exists_isMCS G₀ G₁).choose_spec S

theorem isMCS_iff_size_eq_mcsSize [Finite V₀] (S : CommonSubgraph G₀ G₁) :
    IsMCS G₀ G₁ S ↔ S.size = mcsSize G₀ G₁ := by
  constructor
  · intro h
    exact le_antisymm (size_le_mcsSize S) (h (exists_isMCS G₀ G₁).choose)
  · intro h T
    rw [h]
    exact size_le_mcsSize T

/-- Existence of a Maximum Common Connected induced Subgraph for nonempty graphs with `V₀`
finite. -/
theorem exists_isMCCS [Finite V₀] [DecidableEq V₀] [Nonempty V₀] [Nonempty V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) :
    ∃ S : CommonSubgraph G₀ G₁, IsMCCS G₀ G₁ S := by
  classical
  have := Fintype.ofFinite V₀
  let p₀ : V₀ := Classical.arbitrary V₀
  let q₀ : V₁ := Classical.arbitrary V₁
  let sizes : Finset ℕ := (Finset.range (Fintype.card V₀ + 1)).filter
    (fun k ↦ ∃ S : CommonSubgraph G₀ G₁, S.IsConnected ∧ S.size = k)
  have h1 : 1 ∈ sizes := by
    simp only [sizes, Finset.mem_filter, Finset.mem_range]
    have hpos : 0 < Fintype.card V₀ := Fintype.card_pos
    exact ⟨Nat.succ_le_succ hpos, singleton G₀ G₁ p₀ q₀, isConnected_singleton G₀ G₁ p₀ q₀, rfl⟩
  let m := sizes.max' ⟨1, h1⟩
  have hm : m ∈ sizes := Finset.max'_mem sizes ⟨1, h1⟩
  obtain ⟨S, hSc, hS⟩ := (Finset.mem_filter.mp hm).2
  refine ⟨S, hSc, fun T hTc ↦ ?_⟩
  have hT : T.size ∈ sizes := by
    simp only [sizes, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le T.size_le_card_left, T, hTc, rfl⟩
  rw [hS]
  exact Finset.le_max' sizes T.size hT

/-- The exact vertex cardinality of a Maximum Common Connected induced Subgraph for nonempty graphs
with `V₀` finite. -/
noncomputable def mccsSize [Finite V₀] [DecidableEq V₀] [Nonempty V₀] [Nonempty V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) : ℕ :=
  (exists_isMCCS G₀ G₁).choose.size

theorem size_le_mccsSize [Finite V₀] [DecidableEq V₀] [Nonempty V₀] [Nonempty V₁]
    {S : CommonSubgraph G₀ G₁} (hS : S.IsConnected) : S.size ≤ mccsSize G₀ G₁ :=
  (exists_isMCCS G₀ G₁).choose_spec.2 S hS

theorem isMCCS_iff_size_eq_mccsSize [Finite V₀] [DecidableEq V₀] [Nonempty V₀]
    [Nonempty V₁] {S : CommonSubgraph G₀ G₁} (hS : S.IsConnected) :
    IsMCCS G₀ G₁ S ↔ S.size = mccsSize G₀ G₁ := by
  constructor
  · intro h
    exact le_antisymm (size_le_mccsSize hS)
      (h.2 (exists_isMCCS G₀ G₁).choose (exists_isMCCS G₀ G₁).choose_spec.1)
  · intro h
    refine ⟨hS, fun T hT ↦ ?_⟩
    rw [h]
    exact size_le_mccsSize hT

end CommonSubgraph

end CommonSubgraph

/-! ### Bidomains, Label Classes, and Upper Bound (Section 3.1) -/

section Bidomains

variable {V₀ V₁ : Type*}

/-- A bidomain `⟨V_l, V_r⟩` consists of candidate vertex subsets `V_l ⊆ V(G₀)` and `V_r ⊆ V(G₁)`
sharing the same adjacency class label to the current partial matching (`main.tex:283-286`). -/
@[ext]
structure Bidomain (V₀ V₁ : Type*) where
  /-- Candidate vertices in `G₀`. -/
  left : Finset V₀
  /-- Candidate vertices in `G₁`. -/
  right : Finset V₁
  deriving DecidableEq

namespace Bidomain

/-- A bidomain is valid if both vertex sets are nonempty (`main.tex:270`). -/
structure IsValid (d : Bidomain V₀ V₁) : Prop where
  /-- The left candidate set is nonempty. -/
  left_nonempty : d.left.Nonempty
  /-- The right candidate set is nonempty. -/
  right_nonempty : d.right.Nonempty

lemma isValid_iff (d : Bidomain V₀ V₁) : d.IsValid ↔ d.left.Nonempty ∧ d.right.Nonempty :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

instance (d : Bidomain V₀ V₁) : Decidable d.IsValid :=
  decidable_of_iff (d.left.Nonempty ∧ d.right.Nonempty) (isValid_iff d).symm

/-- Maximum number of matched vertex pairs a single bidomain can contribute (`main.tex:302`). -/
@[expose]
def bound (d : Bidomain V₀ V₁) : ℕ :=
  min d.left.card d.right.card

lemma bound_eq_min (d : Bidomain V₀ V₁) : d.bound = min d.left.card d.right.card := by rfl

/-- The McSplit size measure `max(|V_l|, |V_r|)` of a bidomain (`main.tex:320`). -/
def maxSize (d : Bidomain V₀ V₁) : ℕ :=
  max d.left.card d.right.card

lemma maxSize_eq_max (d : Bidomain V₀ V₁) : d.maxSize = max d.left.card d.right.card := by rfl

lemma bound_pos_iff (d : Bidomain V₀ V₁) : 0 < d.bound ↔ d.IsValid := by
  simp [bound, isValid_iff, Finset.card_pos]

end Bidomain

/-- The McSplit upper-bound estimator `overEstimate(D) = ∑_{⟨V_l, V_r⟩ ∈ D} min(|V_l|, |V_r|)`
from Equation (1) (`main.tex:303-305`). -/
@[expose]
def overEstimate (D : List (Bidomain V₀ V₁)) : ℕ :=
  (D.map Bidomain.bound).sum

@[simp]
lemma overEstimate_nil : overEstimate ([] : List (Bidomain V₀ V₁)) = 0 := by rfl

@[simp]
lemma overEstimate_cons (d : Bidomain V₀ V₁) (D : List (Bidomain V₀ V₁)) :
    overEstimate (d :: D) = d.bound + overEstimate D := by rfl

lemma overEstimate_append (D₁ D₂ : List (Bidomain V₀ V₁)) :
    overEstimate (D₁ ++ D₂) = overEstimate D₁ + overEstimate D₂ := by
  simp [overEstimate]

lemma overEstimate_flatMap {α : Type*} (L : List α) (f : α → List (Bidomain V₀ V₁)) :
    overEstimate (L.flatMap f) = (L.map (fun a ↦ overEstimate (f a))).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp [overEstimate_append, ih]

/-- Sum of left-side cardinalities across a bidomain list, used as the termination measure for
Algorithm 1. -/
def totalLeftCard (D : List (Bidomain V₀ V₁)) : ℕ :=
  (D.map (fun d ↦ d.left.card)).sum

@[simp]
lemma totalLeftCard_nil : totalLeftCard ([] : List (Bidomain V₀ V₁)) = 0 := by rfl

@[simp]
lemma totalLeftCard_cons (d : Bidomain V₀ V₁) (D : List (Bidomain V₀ V₁)) :
    totalLeftCard (d :: D) = d.left.card + totalLeftCard D := by rfl

lemma totalLeftCard_append (D₁ D₂ : List (Bidomain V₀ V₁)) :
    totalLeftCard (D₁ ++ D₂) = totalLeftCard D₁ + totalLeftCard D₂ := by
  simp [totalLeftCard]

lemma totalLeftCard_flatMap {α : Type*} (L : List α) (f : α → List (Bidomain V₀ V₁)) :
    totalLeftCard (L.flatMap f) = (L.map (fun a ↦ totalLeftCard (f a))).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp [totalLeftCard_append, ih]

/-- Union of all left candidate vertex sets in a bidomain list. -/
def leftUnion [DecidableEq V₀] (D : List (Bidomain V₀ V₁)) : Finset V₀ :=
  D.foldr (fun d acc ↦ d.left ∪ acc) ∅

/-- Union of all right candidate vertex sets in a bidomain list. -/
def rightUnion [DecidableEq V₁] (D : List (Bidomain V₀ V₁)) : Finset V₁ :=
  D.foldr (fun d acc ↦ d.right ∪ acc) ∅

@[simp]
lemma leftUnion_nil [DecidableEq V₀] : leftUnion ([] : List (Bidomain V₀ V₁)) = ∅ := by rfl

@[simp]
lemma leftUnion_cons [DecidableEq V₀] (d : Bidomain V₀ V₁) (D : List (Bidomain V₀ V₁)) :
    leftUnion (d :: D) = d.left ∪ leftUnion D := by rfl

@[simp]
lemma rightUnion_nil [DecidableEq V₁] : rightUnion ([] : List (Bidomain V₀ V₁)) = ∅ := by rfl

@[simp]
lemma rightUnion_cons [DecidableEq V₁] (d : Bidomain V₀ V₁) (D : List (Bidomain V₀ V₁)) :
    rightUnion (d :: D) = d.right ∪ rightUnion D := by rfl

lemma mem_leftUnion_iff [DecidableEq V₀] {D : List (Bidomain V₀ V₁)} {u : V₀} :
    u ∈ leftUnion D ↔ ∃ d ∈ D, u ∈ d.left := by
  induction D with
  | nil => simp
  | cons d ds ih =>
    simp only [leftUnion_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

lemma mem_rightUnion_iff [DecidableEq V₁] {D : List (Bidomain V₀ V₁)} {v : V₁} :
    v ∈ rightUnion D ↔ ∃ d ∈ D, v ∈ d.right := by
  induction D with
  | nil => simp
  | cons d ds ih =>
    simp only [rightUnion_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- The "01"-string connectivity label of a left vertex `u ∈ V(G₀)` relative to an ordered list of
matched pairs (`main.tex:285`, Fig. 1). -/
@[expose]
def leftLabel (G₀ : SimpleGraph V₀) [DecidableRel G₀.Adj] (matched : List (V₀ × V₁)) (u : V₀) :
    List Bool :=
  matched.map (fun pq ↦ decide (G₀.Adj u pq.1))

/-- The "01"-string connectivity label of a right vertex `v ∈ V(G₁)` relative to an ordered list of
matched pairs (`main.tex:285`, Fig. 1). -/
@[expose]
def rightLabel (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (matched : List (V₀ × V₁)) (v : V₁) :
    List Bool :=
  matched.map (fun pq ↦ decide (G₁.Adj v pq.2))

@[simp]
lemma leftLabel_length (G₀ : SimpleGraph V₀) [DecidableRel G₀.Adj] (matched : List (V₀ × V₁))
    (u : V₀) : (leftLabel G₀ matched u).length = matched.length := by
  simp [leftLabel]

@[simp]
lemma rightLabel_length (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (matched : List (V₀ × V₁))
    (v : V₁) : (rightLabel G₁ matched v).length = matched.length := by
  simp [rightLabel]

lemma leftLabel_getElem (G₀ : SimpleGraph V₀) [DecidableRel G₀.Adj] (matched : List (V₀ × V₁))
    (u : V₀) (i : ℕ) (hi : i < matched.length) :
    (leftLabel G₀ matched u)[i]'(by simpa using hi) = decide (G₀.Adj u matched[i].1) := by
  simp [leftLabel]

lemma rightLabel_getElem (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (matched : List (V₀ × V₁))
    (v : V₁) (i : ℕ) (hi : i < matched.length) :
    (rightLabel G₁ matched v)[i]'(by simpa using hi) = decide (G₁.Adj v matched[i].2) := by
  simp [rightLabel]

lemma leftLabel_eq_rightLabel_iff {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] {matched : List (V₀ × V₁)} {u : V₀} {v : V₁} :
    leftLabel G₀ matched u = rightLabel G₁ matched v ↔
      ∀ pq ∈ matched, (G₀.Adj u pq.1 ↔ G₁.Adj v pq.2) := by
  induction matched with
  | nil => simp [leftLabel, rightLabel]
  | cons pq rest ih =>
    simp only [leftLabel, rightLabel, List.map_cons, List.cons.injEq, decide_eq_decide,
      List.mem_cons, forall_eq_or_imp]
    exact and_congr Iff.rfl ih

/-- Initial bidomain list `{⟨V(G₀), V(G₁)⟩}`, dropping the bidomain if either graph is empty
(`main.tex:307`). -/
def initBidomains (V₀ V₁ : Type*) [Fintype V₀] [Fintype V₁] : List (Bidomain V₀ V₁) :=
  let d : Bidomain V₀ V₁ := ⟨Finset.univ, Finset.univ⟩
  if d.IsValid then [d] else []

lemma initBidomains_eq_of_nonempty (V₀ V₁ : Type*) [Fintype V₀] [Fintype V₁]
    [Nonempty V₀] [Nonempty V₁] :
    initBidomains V₀ V₁ = [⟨Finset.univ, Finset.univ⟩] := by
  unfold initBidomains
  simp [Bidomain.isValid_iff, Finset.univ_nonempty]

lemma initBidomains_eq_nil_of_isEmpty_left (V₀ V₁ : Type*) [Fintype V₀] [Fintype V₁]
    [IsEmpty V₀] : initBidomains V₀ V₁ = [] := by
  unfold initBidomains
  simp [Bidomain.isValid_iff]

lemma initBidomains_eq_nil_of_isEmpty_right (V₀ V₁ : Type*) [Fintype V₀] [Fintype V₁]
    [IsEmpty V₁] : initBidomains V₀ V₁ = [] := by
  unfold initBidomains
  simp [Bidomain.isValid_iff]

/-- Divide a single bidomain `⟨V_l, V_r⟩` with respect to a newly matched pair `⟨p, q⟩`, splitting
remaining vertices into non-adjacent (`0`) and adjacent (`1`) sub-bidomains and keeping only valid
ones (`main.tex:289`, Fig. 1). -/
def divideBidomain (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableEq V₀] [DecidableEq V₁]
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (p : V₀) (q : V₁) (d : Bidomain V₀ V₁) :
    List (Bidomain V₀ V₁) :=
  let vl := d.left.erase p
  let vr := d.right.erase q
  let d0 : Bidomain V₀ V₁ := ⟨vl.filter (fun u ↦ ¬ G₀.Adj u p), vr.filter (fun v ↦ ¬ G₁.Adj v q)⟩
  let d1 : Bidomain V₀ V₁ := ⟨vl.filter (fun u ↦ G₀.Adj u p), vr.filter (fun v ↦ G₁.Adj v q)⟩
  (if d0.IsValid then [d0] else []) ++ (if d1.IsValid then [d1] else [])

/-- Semantic evaluation of `divideBidomain` given its non-adjacent and adjacent vertex splits. -/
lemma divideBidomain_eq_of_splits {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    [DecidableEq V₀] [DecidableEq V₁] [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    {p : V₀} {q : V₁} {d : Bidomain V₀ V₁}
    {l₀ l₁ : Finset V₀} {r₀ r₁ : Finset V₁}
    (hl₀ : (d.left.erase p).filter (fun u ↦ ¬ G₀.Adj u p) = l₀)
    (hr₀ : (d.right.erase q).filter (fun v ↦ ¬ G₁.Adj v q) = r₀)
    (hl₁ : (d.left.erase p).filter (fun u ↦ G₀.Adj u p) = l₁)
    (hr₁ : (d.right.erase q).filter (fun v ↦ G₁.Adj v q) = r₁) :
    divideBidomain G₀ G₁ p q d =
      (if (⟨l₀, r₀⟩ : Bidomain V₀ V₁).IsValid then [⟨l₀, r₀⟩] else []) ++
      (if (⟨l₁, r₁⟩ : Bidomain V₀ V₁).IsValid then [⟨l₁, r₁⟩] else []) := by
  unfold divideBidomain
  dsimp only
  rw [hl₀, hr₀, hl₁, hr₁]

/-- Divide a bidomain list `D` with respect to a newly matched pair `⟨p, q⟩` (`main.tex:254`,
`289`). -/
def divideBidomains (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableEq V₀] [DecidableEq V₁]
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (D : List (Bidomain V₀ V₁)) (p : V₀) (q : V₁) :
    List (Bidomain V₀ V₁) :=
  D.flatMap (divideBidomain G₀ G₁ p q)

@[simp]
lemma divideBidomains_nil (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableEq V₀]
    [DecidableEq V₁] [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (p : V₀) (q : V₁) :
    divideBidomains G₀ G₁ [] p q = [] := by rfl

@[simp]
lemma divideBidomains_cons (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableEq V₀]
    [DecidableEq V₁] [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (d : Bidomain V₀ V₁)
    (D : List (Bidomain V₀ V₁)) (p : V₀) (q : V₁) :
    divideBidomains G₀ G₁ (d :: D) p q =
      divideBidomain G₀ G₁ p q d ++ divideBidomains G₀ G₁ D p q := by rfl

lemma divideBidomains_eq_flatMap (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) [DecidableEq V₀]
    [DecidableEq V₁] [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (D : List (Bidomain V₀ V₁))
    (p : V₀) (q : V₁) : divideBidomains G₀ G₁ D p q = D.flatMap (divideBidomain G₀ G₁ p q) := by rfl

/-- Remove a left vertex `p` from a bidomain list `D`, discarding any bidomain whose left set
becomes empty (`main.tex:257`). -/
def removeLeftVertex [DecidableEq V₀] (D : List (Bidomain V₀ V₁)) (p : V₀) :
    List (Bidomain V₀ V₁) :=
  D.filterMap (fun d ↦
    let d' : Bidomain V₀ V₁ := ⟨d.left.erase p, d.right⟩
    if d'.IsValid then some d' else none)

@[simp]
lemma removeLeftVertex_nil [DecidableEq V₀] (p : V₀) :
    removeLeftVertex ([] : List (Bidomain V₀ V₁)) p = [] := by rfl

lemma removeLeftVertex_cons [DecidableEq V₀] (d : Bidomain V₀ V₁) (D : List (Bidomain V₀ V₁))
    (p : V₀) :
    removeLeftVertex (d :: D) p =
      (if (⟨d.left.erase p, d.right⟩ : Bidomain V₀ V₁).IsValid then
        [⟨d.left.erase p, d.right⟩] else []) ++ removeLeftVertex D p := by
  unfold removeLeftVertex
  by_cases h : (⟨d.left.erase p, d.right⟩ : Bidomain V₀ V₁).IsValid <;>
    simp [h]

/-- Erase a pair `(x, y)` from every bidomain in `D` without splitting any bidomain, dropping any
bidomain that becomes empty on either side. -/
def erasePairFromBidomains [DecidableEq V₀] [DecidableEq V₁] (D : List (Bidomain V₀ V₁))
    (x : V₀) (y : V₁) : List (Bidomain V₀ V₁) :=
  D.filterMap (fun d ↦
    let d' : Bidomain V₀ V₁ := ⟨d.left.erase x, d.right.erase y⟩
    if d'.IsValid then some d' else none)

@[simp]
lemma erasePairFromBidomains_nil [DecidableEq V₀] [DecidableEq V₁] (x : V₀) (y : V₁) :
    erasePairFromBidomains ([] : List (Bidomain V₀ V₁)) x y = [] := by rfl

lemma erasePairFromBidomains_cons [DecidableEq V₀] [DecidableEq V₁] (d : Bidomain V₀ V₁)
    (D : List (Bidomain V₀ V₁)) (x : V₀) (y : V₁) :
    erasePairFromBidomains (d :: D) x y =
      (if (⟨d.left.erase x, d.right.erase y⟩ : Bidomain V₀ V₁).IsValid then
        [⟨d.left.erase x, d.right.erase y⟩] else []) ++ erasePairFromBidomains D x y := by
  unfold erasePairFromBidomains
  by_cases h : (⟨d.left.erase x, d.right.erase y⟩ : Bidomain V₀ V₁).IsValid <;>
    simp [h]

/-- Characterization of membership in `divideBidomain`. -/
lemma mem_divideBidomain_iff {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    [DecidableEq V₀] [DecidableEq V₁] [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    {p : V₀} {q : V₁} {d d' : Bidomain V₀ V₁} :
    d' ∈ divideBidomain G₀ G₁ p q d ↔
      d'.IsValid ∧
        (d' = ⟨(d.left.erase p).filter (fun u ↦ ¬ G₀.Adj u p),
               (d.right.erase q).filter (fun v ↦ ¬ G₁.Adj v q)⟩ ∨
         d' = ⟨(d.left.erase p).filter (fun u ↦ G₀.Adj u p),
               (d.right.erase q).filter (fun v ↦ G₁.Adj v q)⟩) := by
  unfold divideBidomain
  dsimp only
  by_cases h0 : (⟨(d.left.erase p).filter (fun u ↦ ¬ G₀.Adj u p),
      (d.right.erase q).filter (fun v ↦ ¬ G₁.Adj v q)⟩ : Bidomain V₀ V₁).IsValid <;>
  by_cases h1 : (⟨(d.left.erase p).filter (fun u ↦ G₀.Adj u p),
      (d.right.erase q).filter (fun v ↦ G₁.Adj v q)⟩ : Bidomain V₀ V₁).IsValid
  · simp only [h0, h1, ↓reduceIte, List.mem_append, List.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨h0, Or.inl rfl⟩
      · exact ⟨h1, Or.inr rfl⟩
    · rintro ⟨_, h⟩
      exact h
  · simp only [h0, h1, ↓reduceIte, List.append_nil, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨h0, Or.inl rfl⟩
    · rintro ⟨hvalid, rfl | rfl⟩
      · rfl
      · exact (h1 hvalid).elim
  · simp only [h0, h1, ↓reduceIte, List.nil_append, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨h1, Or.inr rfl⟩
    · rintro ⟨hvalid, rfl | rfl⟩
      · exact (h0 hvalid).elim
      · rfl
  · simp only [h0, h1, ↓reduceIte, List.append_nil, List.not_mem_nil, false_iff, not_and]
    intro hvalid h
    rcases h with rfl | rfl
    · exact h0 hvalid
    · exact h1 hvalid

/-- Characterization of membership in `removeLeftVertex`. -/
lemma mem_removeLeftVertex_iff [DecidableEq V₀] {D : List (Bidomain V₀ V₁)} {p : V₀}
    {d' : Bidomain V₀ V₁} :
    d' ∈ removeLeftVertex D p ↔
      ∃ d ∈ D, d' = ⟨d.left.erase p, d.right⟩ ∧ d'.IsValid := by
  unfold removeLeftVertex
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, h⟩
    by_cases hv : (⟨d.left.erase p, d.right⟩ : Bidomain V₀ V₁).IsValid
    · simp only [hv, ↓reduceIte, Option.some.injEq] at h
      exact ⟨d, hd, h.symm, h ▸ hv⟩
    · simp [hv] at h
  · rintro ⟨d, hd, rfl, hv⟩
    exact ⟨d, hd, by simp [hv]⟩

/-- Characterization of membership in `erasePairFromBidomains`. -/
lemma mem_erasePairFromBidomains_iff [DecidableEq V₀] [DecidableEq V₁]
    {D : List (Bidomain V₀ V₁)} {x : V₀} {y : V₁} {d' : Bidomain V₀ V₁} :
    d' ∈ erasePairFromBidomains D x y ↔
      ∃ d ∈ D, d' = ⟨d.left.erase x, d.right.erase y⟩ ∧ d'.IsValid := by
  unfold erasePairFromBidomains
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, h⟩
    by_cases hv : (⟨d.left.erase x, d.right.erase y⟩ : Bidomain V₀ V₁).IsValid
    · simp only [hv, ↓reduceIte, Option.some.injEq] at h
      exact ⟨d, hd, h.symm, h ▸ hv⟩
    · simp [hv] at h
  · rintro ⟨d, hd, rfl, hv⟩
    exact ⟨d, hd, by simp [hv]⟩

/-- The two sub-bidomains produced by `divideBidomain` have pairwise disjoint left sets. -/
lemma divideBidomain_pairwise_left {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    [DecidableEq V₀] [DecidableEq V₁] [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (p : V₀) (q : V₁) (d : Bidomain V₀ V₁) :
    (divideBidomain G₀ G₁ p q d).Pairwise (fun d₁ d₂ ↦ Disjoint d₁.left d₂.left) := by
  unfold divideBidomain
  dsimp only
  split_ifs
  · simp only [List.singleton_append, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_self, and_true]
    rw [Finset.disjoint_left]
    intro u hu0 hu1
    exact (Finset.mem_filter.mp hu0).2 (Finset.mem_filter.mp hu1).2
  · simp
  · simp
  · simp

/-- The two sub-bidomains produced by `divideBidomain` have pairwise disjoint right sets. -/
lemma divideBidomain_pairwise_right {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    [DecidableEq V₀] [DecidableEq V₁] [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (p : V₀) (q : V₁) (d : Bidomain V₀ V₁) :
    (divideBidomain G₀ G₁ p q d).Pairwise (fun d₁ d₂ ↦ Disjoint d₁.right d₂.right) := by
  unfold divideBidomain
  dsimp only
  split_ifs
  · simp only [List.singleton_append, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_self, and_true]
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    exact (Finset.mem_filter.mp hv0).2 (Finset.mem_filter.mp hv1).2
  · simp
  · simp
  · simp

/-- Dividing a single bidomain by `(p, q)` does not exceed `min(|V_l \ {p}|, |V_r \ {q}|)`. -/
lemma overEstimate_divideBidomain_le {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    [DecidableEq V₀] [DecidableEq V₁] [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (p : V₀) (q : V₁) (d : Bidomain V₀ V₁) :
    overEstimate (divideBidomain G₀ G₁ p q d) ≤
      min (d.left.erase p).card (d.right.erase q).card := by
  unfold divideBidomain
  dsimp only
  set vl := d.left.erase p
  set vr := d.right.erase q
  have hl_sum : (vl.filter (fun u ↦ ¬ G₀.Adj u p)).card +
      (vl.filter (fun u ↦ G₀.Adj u p)).card = vl.card := by
    have := Finset.card_filter_add_card_filter_not (s := vl) (p := fun u ↦ G₀.Adj u p)
    omega
  have hr_sum : (vr.filter (fun v ↦ ¬ G₁.Adj v q)).card +
      (vr.filter (fun v ↦ G₁.Adj v q)).card = vr.card := by
    have := Finset.card_filter_add_card_filter_not (s := vr) (p := fun v ↦ G₁.Adj v q)
    omega
  split_ifs <;> simp only [List.append_nil, List.nil_append, overEstimate_nil, overEstimate_cons,
    overEstimate_append, Nat.add_zero, Bidomain.bound_eq_min] <;> omega

/-- Dividing a single bidomain by `(p, q)` bounds the total left cardinality by `|V_l \ {p}|`. -/
lemma totalLeftCard_divideBidomain_le {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    [DecidableEq V₀] [DecidableEq V₁] [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (p : V₀) (q : V₁) (d : Bidomain V₀ V₁) :
    totalLeftCard (divideBidomain G₀ G₁ p q d) ≤ (d.left.erase p).card := by
  unfold divideBidomain
  dsimp only
  set vl := d.left.erase p
  have hsum : (vl.filter (fun u ↦ ¬ G₀.Adj u p)).card +
      (vl.filter (fun u ↦ G₀.Adj u p)).card = vl.card := by
    have := Finset.card_filter_add_card_filter_not (s := vl) (p := fun u ↦ G₀.Adj u p)
    omega
  split_ifs <;> simp only [List.append_nil, List.nil_append, totalLeftCard_nil,
    totalLeftCard_cons, totalLeftCard_append, Nat.add_zero] <;> omega

/-- If no vertex in `d.left \ {x}` is adjacent to `x` and no vertex in `d.right \ {y}` is
adjacent to `y`, then `divideBidomain` does not split `d` and simply erases `(x, y)`. -/
lemma divideBidomain_eq_of_no_adj {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    [DecidableEq V₀] [DecidableEq V₁] [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    {x : V₀} {y : V₁} {d : Bidomain V₀ V₁}
    (hx : ∀ u ∈ d.left.erase x, ¬ G₀.Adj u x)
    (hy : ∀ v ∈ d.right.erase y, ¬ G₁.Adj v y) :
    divideBidomain G₀ G₁ x y d =
      if (⟨d.left.erase x, d.right.erase y⟩ : Bidomain V₀ V₁).IsValid then
        [⟨d.left.erase x, d.right.erase y⟩]
      else [] := by
  unfold divideBidomain
  dsimp only
  have hl0 : (d.left.erase x).filter (fun u ↦ ¬ G₀.Adj u x) = d.left.erase x :=
    Finset.filter_true_of_mem hx
  have hr0 : (d.right.erase y).filter (fun v ↦ ¬ G₁.Adj v y) = d.right.erase y :=
    Finset.filter_true_of_mem hy
  have hl1 : (d.left.erase x).filter (fun u ↦ G₀.Adj u x) = ∅ :=
    Finset.filter_false_of_mem hx
  have hnot1 : ¬ (⟨(d.left.erase x).filter (fun u ↦ G₀.Adj u x),
      (d.right.erase y).filter (fun v ↦ G₁.Adj v y)⟩ : Bidomain V₀ V₁).IsValid := by
    rw [hl1, Bidomain.isValid_iff]
    simp
  rw [hl0, hr0]
  simp [hnot1]

lemma removeLeftVertex_pairwise_left [DecidableEq V₀] {D : List (Bidomain V₀ V₁)}
    (hD : D.Pairwise (fun d₁ d₂ ↦ Disjoint d₁.left d₂.left)) (p : V₀) :
    (removeLeftVertex D p).Pairwise (fun d₁ d₂ ↦ Disjoint d₁.left d₂.left) := by
  induction D with
  | nil => simp
  | cons d ds ih =>
    rw [List.pairwise_cons] at hD
    rw [removeLeftVertex_cons]
    split_ifs with hv
    · rw [List.singleton_append, List.pairwise_cons]
      refine ⟨fun d' hd' ↦ ?_, ih hD.2⟩
      obtain ⟨d₂, hd₂, rfl, _⟩ := mem_removeLeftVertex_iff.mp hd'
      exact (hD.1 d₂ hd₂).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    · simp only [List.nil_append]
      exact ih hD.2

lemma removeLeftVertex_pairwise_right [DecidableEq V₀] {D : List (Bidomain V₀ V₁)}
    (hD : D.Pairwise (fun d₁ d₂ ↦ Disjoint d₁.right d₂.right)) (p : V₀) :
    (removeLeftVertex D p).Pairwise (fun d₁ d₂ ↦ Disjoint d₁.right d₂.right) := by
  induction D with
  | nil => simp
  | cons d ds ih =>
    rw [List.pairwise_cons] at hD
    rw [removeLeftVertex_cons]
    split_ifs with hv
    · rw [List.singleton_append, List.pairwise_cons]
      refine ⟨fun d' hd' ↦ ?_, ih hD.2⟩
      obtain ⟨d₂, hd₂, rfl, _⟩ := mem_removeLeftVertex_iff.mp hd'
      exact hD.1 d₂ hd₂
    · simp only [List.nil_append]
      exact ih hD.2

/-- A bidomain list `D` is a valid label-class partition for the current partial matching `S`
(`main.tex:283-289`):
1. Every bidomain in `D` is valid (both sides nonempty).
2. All bidomain vertices are disjoint from `S.dom` and `S.ran`.
3. Left sets of distinct entries in `D` are pairwise disjoint, as are right sets.
4. Every pair `(u, v)` within the same bidomain has identical connectivity to all pairs in `S`.
5. Distinct entries in `D` correspond to distinct label classes: any pair `(u, v)` from
   `leftUnion D × rightUnion D` with identical connectivity to `S` lies in the same bidomain. -/
structure IsBidomainPartition [DecidableEq V₀] [DecidableEq V₁]
    (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁) (S : CommonSubgraph G₀ G₁)
    (D : List (Bidomain V₀ V₁)) : Prop where
  /-- Every bidomain in `D` has nonempty left and right sets. -/
  valid : ∀ d ∈ D, d.IsValid
  /-- No left candidate is already matched in `S`. -/
  disjoint_dom : ∀ d ∈ D, Disjoint d.left S.dom
  /-- No right candidate is already matched in `S`. -/
  disjoint_ran : ∀ d ∈ D, Disjoint d.right S.ran
  /-- Left sets of distinct bidomain entries are pairwise disjoint. -/
  pairwise_left : D.Pairwise (fun d₁ d₂ ↦ Disjoint d₁.left d₂.left)
  /-- Right sets of distinct bidomain entries are pairwise disjoint. -/
  pairwise_right : D.Pairwise (fun d₁ d₂ ↦ Disjoint d₁.right d₂.right)
  /-- Vertices in the same bidomain share identical connectivity to every matched pair of `S`. -/
  compat : ∀ d ∈ D, ∀ u ∈ d.left, ∀ v ∈ d.right,
    ∀ ⦃a : V₀⦄ ⦃b : V₁⦄, (a, b) ∈ S.pairs → (G₀.Adj u a ↔ G₁.Adj v b)
  /-- Distinct bidomains represent distinct connectivity label classes with respect to `S`. -/
  complete : ∀ ⦃i j : Fin D.length⦄, i ≠ j →
    ∀ u ∈ D[i].left, ∀ v ∈ D[j].right,
      ∃ a b, (a, b) ∈ S.pairs ∧ ¬ (G₀.Adj u a ↔ G₁.Adj v b)

/-- A common induced subgraph `T` is a candidate extension of `(S, D)` if `T` extends `S` and every
newly matched pair of `T \ S` uses candidate vertices from `leftUnion D × rightUnion D`. -/
structure IsCandidateExtension [DecidableEq V₀] [DecidableEq V₁]
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    (S : CommonSubgraph G₀ G₁) (D : List (Bidomain V₀ V₁))
    (T : CommonSubgraph G₀ G₁) : Prop where
  /-- `T` extends `S`. -/
  extends_base : S.Extends T
  /-- Every newly matched pair uses candidate vertices from `leftUnion D` and `rightUnion D`. -/
  mem_candidates : ∀ ⦃u : V₀⦄ ⦃v : V₁⦄, (u, v) ∈ T.pairs → (u, v) ∉ S.pairs →
    u ∈ leftUnion D ∧ v ∈ rightUnion D

lemma isCandidateExtension_self [DecidableEq V₀] [DecidableEq V₁]
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    (S : CommonSubgraph G₀ G₁) (D : List (Bidomain V₀ V₁)) :
    IsCandidateExtension S D S :=
  ⟨S.extends_refl, fun _ _ h hnot ↦ (hnot h).elim⟩

/-- Any pair `(p, q)` from a bidomain in a valid partition can legally extend `S`
(`main.tex:286`). -/
theorem canExtend_of_mem_bidomain [DecidableEq V₀] [DecidableEq V₁]
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁} {S : CommonSubgraph G₀ G₁}
    {D : List (Bidomain V₀ V₁)} (hD : IsBidomainPartition G₀ G₁ S D)
    {d : Bidomain V₀ V₁} (hd : d ∈ D) {p : V₀} {q : V₁} (hp : p ∈ d.left) (hq : q ∈ d.right) :
    S.CanExtend p q := by
  rw [CommonSubgraph.canExtend_iff]
  refine ⟨Finset.disjoint_left.mp (hD.disjoint_dom d hd) hp,
    Finset.disjoint_left.mp (hD.disjoint_ran d hd) hq,
    fun a b hab ↦ hD.compat d hd p hp q hq hab⟩

end Bidomains

end Papers.arxiv_2201_06252
