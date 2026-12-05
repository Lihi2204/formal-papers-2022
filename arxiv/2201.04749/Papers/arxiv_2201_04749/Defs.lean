module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avah Banerjee, "An adjacency labeling
   scheme based on a tree-decomposition", arXiv:2201.04749, https://arxiv.org/abs/2201.04749.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Nat.Log
public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut
public import PaperLib.Combinatorics.StructuralDecomposition.CliqueWidth

/-!
# Core Definitions for "An adjacency labeling scheme based on a tree-decomposition"

This module defines the mathematical objects of Avah Banerjee, *"An adjacency labeling scheme
based on a tree-decomposition"* (`arXiv:2201.04749`, `main.tex`),
reusing canonical `Mathlib`, `Cslib`, and `PaperLib` carriers (`SimpleGraph`, `Cslib.BitString`,
`SimpleGraph.CwExpr`, `SimpleGraph.HasCliqueWidth`, `SimpleGraph.cliqueWidth`, and
`SimpleGraph.IsTree` rooted-tree API):

## Main definitions

- **Adjacency labeling & universal graphs (§1.1)**: `AdjacencyLabelingScheme` (`def: labeling`,
  `main.tex:137-141`), `HasAdjacencyLabeling`, `IsHereditary` (`main.tex:157-159`),
  `IsInducedUniversal` (`main.tex:160-162`), `HasEfficientAdjacencyLabeling` (`main.tex:164`).
- **Clique-width, union trees & `ℱ`-width (§1.1)**: `CwExpr`, `HasCliqueWidth`, `cliqueWidth`
  (`def: clique-width`, `main.tex:169-177`), `DecoratorOp`, `UnionTree`, `UnionTree.IsProper`
  (`main.tex:178-197`), `IsProbeGraph`, `fWidth` (`def: f width`, `main.tex:210-215`).
- **Caterpillar decomposition classes (§2)**: `NoUnaryNonRoot`, `leafSet`, `numLeaves`,
  `InLeafClass` (`main.tex:295`), `IsCaterpillar` (`main.tex:302-304`), and
  `InCaterpillarClass` (`main.tex:311-319`).
-/

public section

namespace Papers.arxiv_2201_04749

open SimpleGraph

/-! ### 1. Adjacency Labeling Schemes, Hereditary Properties, and Induced Universal Graphs -/

section LabelingAndUniversal

/-- An `L`-bit adjacency labeling scheme for a family `ℱ` of simple graphs on vertex type `V`
(`def: labeling`, `main.tex:137-141`): an encoder mapping each graph `G ∈ ℱ` to a vertex
labeling `V → Cslib.BitString L`, and a local decoder `dec` recovering `G.Adj u v` solely from
the two `L`-bit labels of `u` and `v`. -/
@[ext]
structure AdjacencyLabelingScheme {V : Type*} (ℱ : Set (SimpleGraph V)) (L : ℕ) where
  /-- Vertex-label encoder assigning an `L`-bit label to each vertex of each graph in `ℱ`. -/
  enc : ↥ℱ → V → Cslib.BitString L
  /-- Local decoder determining adjacency solely from two `L`-bit vertex labels. -/
  dec : Cslib.BitString L → Cslib.BitString L → Bool
  /-- Soundness and completeness of decoding on every graph `G ∈ ℱ` and vertex pair `(u, v)`. -/
  dec_enc_iff : ∀ (G : ↥ℱ) (u v : V), dec (enc G u) (enc G v) = true ↔ G.1.Adj u v

/-- A graph family `ℱ` on `V` admits an `L`-bit adjacency labeling scheme (`main.tex:139`). -/
def HasAdjacencyLabeling {V : Type*} (ℱ : Set (SimpleGraph V)) (L : ℕ) : Prop :=
  Nonempty (AdjacencyLabelingScheme ℱ L)

/-- Characterization of `HasAdjacencyLabeling` via existence of a scheme. -/
theorem hasAdjacencyLabeling_iff {V : Type*} {ℱ : Set (SimpleGraph V)} {L : ℕ} :
    HasAdjacencyLabeling ℱ L ↔ Nonempty (AdjacencyLabelingScheme ℱ L) := by
  rfl

/-- The encoder of any adjacency labeling scheme is injective on the graph family `ℱ`. -/
theorem AdjacencyLabelingScheme.enc_injective {V : Type*} {ℱ : Set (SimpleGraph V)} {L : ℕ}
    (S : AdjacencyLabelingScheme ℱ L) : Function.Injective S.enc := by
  intro G₁ G₂ h
  apply Subtype.ext
  ext u v
  rw [← S.dec_enc_iff G₁ u v, ← S.dec_enc_iff G₂ u v, h]

/-- Padding labels with `false` bits increases the bit budget of an adjacency labeling scheme. -/
def AdjacencyLabelingScheme.pad {V : Type*} {ℱ : Set (SimpleGraph V)} {L₁ L₂ : ℕ}
    (hL : L₁ ≤ L₂) (S : AdjacencyLabelingScheme ℱ L₁) : AdjacencyLabelingScheme ℱ L₂ where
  enc G u i := if hi : i.1 < L₁ then S.enc G u ⟨i.1, hi⟩ else false
  dec a b := S.dec (fun i ↦ a ⟨i.1, Nat.lt_of_lt_of_le i.2 hL⟩)
    (fun i ↦ b ⟨i.1, Nat.lt_of_lt_of_le i.2 hL⟩)
  dec_enc_iff G u v := by
    have hfun : ∀ x : V,
        (fun i : Fin L₁ ↦
          if hi : i.1 < L₁ then S.enc G x ⟨i.1, hi⟩ else false) = S.enc G x := by
      intro x
      ext i
      simp [i.2]
    simpa only [hfun] using S.dec_enc_iff G u v

/-- Monotonicity of `HasAdjacencyLabeling` in the bit length `L`. -/
theorem HasAdjacencyLabeling.mono {V : Type*} {ℱ : Set (SimpleGraph V)} {L₁ L₂ : ℕ}
    (hL : L₁ ≤ L₂) (h : HasAdjacencyLabeling ℱ L₁) : HasAdjacencyLabeling ℱ L₂ :=
  h.map (AdjacencyLabelingScheme.pad hL)

/-- Restriction of an adjacency labeling scheme to a subfamily `ℱ' ⊆ ℱ`. -/
theorem HasAdjacencyLabeling.subset {V : Type*} {ℱ' ℱ : Set (SimpleGraph V)} {L : ℕ}
    (hsub : ℱ' ⊆ ℱ) (h : HasAdjacencyLabeling ℱ L) : HasAdjacencyLabeling ℱ' L := by
  obtain ⟨S⟩ := h
  exact ⟨{
    enc := fun G ↦ S.enc ⟨G.1, hsub G.2⟩
    dec := S.dec
    dec_enc_iff := fun G u v ↦ S.dec_enc_iff ⟨G.1, hsub G.2⟩ u v
  }⟩

/-- Transporting an adjacency labeling scheme along a vertex bijection `e : V ≃ W`. -/
theorem HasAdjacencyLabeling.of_equiv {V W : Type*} {ℱV : Set (SimpleGraph V)}
    {ℱW : Set (SimpleGraph W)} {L : ℕ} (e : V ≃ W)
    (hmap : ∀ G ∈ ℱV, G.map e.toEmbedding ∈ ℱW)
    (h : HasAdjacencyLabeling ℱW L) : HasAdjacencyLabeling ℱV L := by
  obtain ⟨S⟩ := h
  refine ⟨{
    enc := fun G u ↦ S.enc ⟨G.1.map e.toEmbedding, hmap G.1 G.2⟩ (e u)
    dec := S.dec
    dec_enc_iff := fun G u v ↦ ?_
  }⟩
  rw [S.dec_enc_iff]
  simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply, e.injective.eq_iff,
    exists_eq_right_right]
  exact ⟨fun ⟨a, hab, ha⟩ ↦ ha ▸ hab, fun huv ↦ ⟨u, huv, rfl⟩⟩

/-- A graph property `P` is **hereditary** if it is closed under taking induced subgraphs
(equivalently, under graph embeddings `H ↪g G`; `main.tex:157-159`). -/
def IsHereditary.{u} (P : ∀ {V : Type u}, SimpleGraph V → Prop) : Prop :=
  ∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, P G → Nonempty (H ↪g G) → P H

/-- Logical characterization of `IsHereditary`. -/
theorem isHereditary_iff.{u} {P : ∀ {V : Type u}, SimpleGraph V → Prop} :
    IsHereditary P ↔
      ∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W},
        P G → Nonempty (H ↪g G) → P H := by
  rfl

/-- A hereditary graph property is closed under induced subgraphs `G.induce S`. -/
theorem IsHereditary.induce.{u} {P : ∀ {V : Type u}, SimpleGraph V → Prop}
    (hP : IsHereditary P) {V : Type u} {G : SimpleGraph V} (hG : P G) (S : Set V) :
    P (G.induce S) :=
  hP hG ⟨Embedding.induce S⟩

/-- A graph `U` is induced-universal for a graph property `P` at size `n` if every graph
`G` with `P G` on at most `n` vertices embeds as an induced subgraph of `U`
(`main.tex:160-162`). -/
def IsInducedUniversal.{u} {W : Type u} (P : ∀ {V : Type u}, SimpleGraph V → Prop)
    (n : ℕ) (U : SimpleGraph W) : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
    Nat.card V ≤ n → P G → Nonempty (G ↪g U)

/-- Logical characterization of `IsInducedUniversal`. -/
theorem isInducedUniversal_iff.{u} {W : Type u} {P : ∀ {V : Type u}, SimpleGraph V → Prop}
    {n : ℕ} {U : SimpleGraph W} :
    IsInducedUniversal P n U ↔
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        Nat.card V ≤ n → P G → Nonempty (G ↪g U) := by
  rfl

/-- A graph property `P` admits an efficient (`O(log n)`-bit) adjacency labeling scheme
(`main.tex:164`) if there exist constants `c d : ℕ` such that for every finite vertex type `V`,
the family `{G : SimpleGraph V | P G}` has a `(c * Nat.log 2 (Fintype.card V) + d)`-bit
adjacency labeling scheme. -/
def HasEfficientAdjacencyLabeling.{u} (P : ∀ {V : Type u}, SimpleGraph V → Prop) : Prop :=
  ∃ c d : ℕ, ∀ (V : Type u) [Fintype V],
    HasAdjacencyLabeling {G : SimpleGraph V | P G} (c * Nat.log 2 (Fintype.card V) + d)

/-- Logical characterization of `HasEfficientAdjacencyLabeling`. -/
theorem hasEfficientAdjacencyLabeling_iff.{u} {P : ∀ {V : Type u}, SimpleGraph V → Prop} :
    HasEfficientAdjacencyLabeling P ↔
      ∃ c d : ℕ, ∀ (V : Type u) [Fintype V],
        HasAdjacencyLabeling {G : SimpleGraph V | P G} (c * Nat.log 2 (Fintype.card V) + d) := by
  rfl

end LabelingAndUniversal

/-! ### 2. Clique-Width, Union Trees, Proper Union Trees, and `ℱ`-Width -/

section CliqueWidthAndUnionTree

/-- Clique-width `k`-expressions (`def: clique-width`, `main.tex:169-177`), reusing
`PaperLib`'s `SimpleGraph.CwExpr`. -/
abbrev CwExpr (k : ℕ) : Type := SimpleGraph.CwExpr k

/-- Predicate asserting that `G` has clique-width at most `k` (`def: clique-width`,
`main.tex:169-177`), reusing `PaperLib`'s `SimpleGraph.HasCliqueWidth`. -/
abbrev HasCliqueWidth {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  SimpleGraph.HasCliqueWidth G k

/-- The clique-width `cw(G)` of a finite simple graph (`def: clique-width`, `main.tex:169-177`),
reusing `PaperLib`'s `SimpleGraph.cliqueWidth`. -/
noncomputable abbrev cliqueWidth {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  SimpleGraph.cliqueWidth G

/-- The family `𝒞_{k, V}` of all simple graphs on `V` with clique-width at most `k`
(`main.tex:215, 235`). -/
def cliqueWidthFamily (V : Type*) (k : ℕ) : Set (SimpleGraph V) :=
  {G : SimpleGraph V | G.HasCliqueWidth k}

@[simp] theorem mem_cliqueWidthFamily_iff {V : Type*} {k : ℕ} {G : SimpleGraph V} :
    G ∈ cliqueWidthFamily V k ↔ G.HasCliqueWidth k := by
  rfl

/-- An elementary join or relabel operation in an internal-node decorator `d_z` of a union tree
(`main.tex:174-182`). -/
inductive DecoratorOp (k : ℕ) : Type
  /-- Join operation `η_{src, dst}` (`src ≠ dst`) adding all edges between labels `src` and
  `dst`. -/
  | join (src dst : Fin k) (hne : src ≠ dst) : DecoratorOp k
  /-- Relabel operation `ρ_{src → dst}` changing every occurrence of label `src` to `dst`. -/
  | relabel (src dst : Fin k) : DecoratorOp k
deriving DecidableEq

/-- Effect of a single decorator operation on a vertex label in `Fin k`. -/
def DecoratorOp.applyColor {k : ℕ} : DecoratorOp k → Fin k → Fin k
  | .join _ _ _, c => c
  | .relabel src dst, c => if c = src then dst else c

@[simp] theorem DecoratorOp.applyColor_join {k : ℕ} (src dst : Fin k) (hne : src ≠ dst)
    (c : Fin k) : (DecoratorOp.join src dst hne).applyColor c = c := by
  rfl

@[simp] theorem DecoratorOp.applyColor_relabel {k : ℕ} (src dst c : Fin k) :
    (DecoratorOp.relabel src dst).applyColor c = if c = src then dst else c := by
  rfl

/-- Cumulative relabeling effect of a decorator list `ops` (applied left-to-right). -/
def applyOpsColor {k : ℕ} (ops : List (DecoratorOp k)) (c : Fin k) : Fin k :=
  ops.foldl (fun cur op ↦ op.applyColor cur) c

@[simp] theorem applyOpsColor_nil {k : ℕ} (c : Fin k) :
    applyOpsColor ([] : List (DecoratorOp k)) c = c := by
  rfl

@[simp] theorem applyOpsColor_cons {k : ℕ} (op : DecoratorOp k) (ops : List (DecoratorOp k))
    (c : Fin k) : applyOpsColor (op :: ops) c = applyOpsColor ops (op.applyColor c) := by
  rfl

theorem applyOpsColor_append {k : ℕ} (ops₁ ops₂ : List (DecoratorOp k)) (c : Fin k) :
    applyOpsColor (ops₁ ++ ops₂) c = applyOpsColor ops₂ (applyOpsColor ops₁ c) :=
  List.foldl_append

/-- Whether applying `ops` (left-to-right) executes a join between two vertices whose labels
just before `ops` are `c₁` and `c₂`. -/
def opsJoins {k : ℕ} : List (DecoratorOp k) → Fin k → Fin k → Bool
  | [], _, _ => false
  | .join s d _ :: rest, c₁, c₂ =>
      ((c₁ == s && c₂ == d) || (c₁ == d && c₂ == s)) || opsJoins rest c₁ c₂
  | .relabel s d :: rest, c₁, c₂ =>
      opsJoins rest (if c₁ == s then d else c₁) (if c₂ == s then d else c₂)

@[simp] theorem opsJoins_nil {k : ℕ} (c₁ c₂ : Fin k) :
    opsJoins ([] : List (DecoratorOp k)) c₁ c₂ = false := by
  rfl

@[simp] theorem opsJoins_cons_join {k : ℕ} (s d : Fin k) (hne : s ≠ d)
    (rest : List (DecoratorOp k)) (c₁ c₂ : Fin k) :
    opsJoins (.join s d hne :: rest) c₁ c₂ =
      (((c₁ == s && c₂ == d) || (c₁ == d && c₂ == s)) || opsJoins rest c₁ c₂) := by
  rfl

@[simp] theorem opsJoins_cons_relabel {k : ℕ} (s d : Fin k) (rest : List (DecoratorOp k))
    (c₁ c₂ : Fin k) :
    opsJoins (.relabel s d :: rest) c₁ c₂ =
      opsJoins rest (if c₁ = s then d else c₁) (if c₂ = s then d else c₂) := by
  simp [opsJoins]

/-- `opsJoins` is symmetric in the two pre-decorator labels. -/
theorem opsJoins_comm {k : ℕ} (ops : List (DecoratorOp k)) (c₁ c₂ : Fin k) :
    opsJoins ops c₁ c₂ = opsJoins ops c₂ c₁ := by
  induction ops generalizing c₁ c₂ with
  | nil => rfl
  | cons op rest ih =>
      cases op with
      | join s d hne =>
          simp only [opsJoins_cons_join, ih c₁ c₂]
          cases (c₁ == s) <;> cases (c₂ == d) <;> cases (c₁ == d) <;> cases (c₂ == s) <;> rfl
      | relabel s d =>
          simpa only [opsJoins_cons_relabel] using ih _ _

/-- No decorator can join two vertices having the same pre-decorator label. -/
@[simp] theorem opsJoins_self {k : ℕ} (ops : List (DecoratorOp k)) (c : Fin k) :
    opsJoins ops c c = false := by
  induction ops generalizing c with
  | nil => rfl
  | cons op rest ih =>
      cases op with
      | join s d hne =>
          simp only [opsJoins_cons_join, ih c, Bool.or_false, Bool.or_eq_false_iff,
            Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          refine ⟨?_, ?_⟩
          · by_cases h : c = s
            · exact Or.inr (h ▸ hne)
            · exact Or.inl h
          · by_cases h : c = d
            · exact Or.inr (h ▸ hne.symm)
            · exact Or.inl h
      | relabel s d =>
          simpa only [opsJoins_cons_relabel] using ih _

/-- Concatenation law for `opsJoins`. -/
theorem opsJoins_append {k : ℕ} (ops₁ ops₂ : List (DecoratorOp k)) (c₁ c₂ : Fin k) :
    opsJoins (ops₁ ++ ops₂) c₁ c₂ =
      (opsJoins ops₁ c₁ c₂ || opsJoins ops₂ (applyOpsColor ops₁ c₁) (applyOpsColor ops₁ c₂)) := by
  induction ops₁ generalizing c₁ c₂ with
  | nil => simp
  | cons op rest ih =>
      cases op with
      | join s d hne =>
          simp only [List.cons_append, opsJoins_cons_join, applyOpsColor_cons,
            DecoratorOp.applyColor_join, ih, Bool.or_assoc]
      | relabel s d =>
          simpa only [List.cons_append, opsJoins_cons_relabel, applyOpsColor_cons,
            DecoratorOp.applyColor_relabel] using ih _ _

/-- A rooted binary union tree of width `k` (`main.tex:179-182`). Leaves correspond to labeled
vertices `(v, c₀)` and internal nodes correspond to disjoint unions decorated with a list of
join and relabel operations `d_z`. -/
inductive UnionTree (k : ℕ) : Type
  /-- A leaf representing a single vertex with initial label `initLabel : Fin k`. -/
  | leaf (initLabel : Fin k) : UnionTree k
  /-- An internal union node combining `left` and `right` and then applying `ops`. -/
  | node (left right : UnionTree k) (ops : List (DecoratorOp k)) : UnionTree k

namespace UnionTree

/-- Type of leaves of a union tree `T` (corresponding 1-to-1 with vertices of the graph). -/
@[expose, reducible] def Leaf {k : ℕ} : UnionTree k → Type
  | .leaf _ => Unit
  | .node l r _ => Leaf l ⊕ Leaf r

instance instFintypeLeaf {k : ℕ} : (T : UnionTree k) → Fintype T.Leaf
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .node l r _ => @instFintypeSum _ _ (instFintypeLeaf l) (instFintypeLeaf r)

instance instDecidableEqLeaf {k : ℕ} : (T : UnionTree k) → DecidableEq T.Leaf
  | .leaf _ => inferInstanceAs (DecidableEq Unit)
  | .node l r _ => @instDecidableEqSum _ _ (instDecidableEqLeaf l) (instDecidableEqLeaf r)

instance instNonemptyLeaf {k : ℕ} : (T : UnionTree k) → Nonempty T.Leaf
  | .leaf _ => ⟨()⟩
  | .node l _ _ => ⟨Sum.inl (Classical.choice (instNonemptyLeaf l))⟩

/-- Number of leaves of a union tree `T`. -/
def numLeaves {k : ℕ} : UnionTree k → ℕ
  | .leaf _ => 1
  | .node l r _ => l.numLeaves + r.numLeaves

@[simp] theorem numLeaves_leaf {k : ℕ} (c : Fin k) : (UnionTree.leaf c).numLeaves = 1 := by
  rfl

@[simp] theorem numLeaves_node {k : ℕ} (l r : UnionTree k) (ops : List (DecoratorOp k)) :
    (UnionTree.node l r ops).numLeaves = l.numLeaves + r.numLeaves := by
  rfl

/-- Every union tree has at least one leaf. -/
theorem numLeaves_pos {k : ℕ} (T : UnionTree k) : 0 < T.numLeaves := by
  induction T with
  | leaf _ => exact Nat.zero_lt_one
  | node _ _ _ ihl _ => exact Nat.lt_of_lt_of_le ihl (Nat.le_add_right _ _)

/-- The cardinality of `T.Leaf` equals `T.numLeaves`. -/
theorem card_leaf {k : ℕ} (T : UnionTree k) : Fintype.card T.Leaf = T.numLeaves := by
  induction T with
  | leaf _ => rfl
  | node l r _ ihl ihr =>
      change Fintype.card (l.Leaf ⊕ r.Leaf) = l.numLeaves + r.numLeaves
      rw [Fintype.card_sum, ihl, ihr]

/-- Initial leaf label `c₀(u)` of a leaf `u` of `T` (`main.tex:409`). -/
def initLabel {k : ℕ} : (T : UnionTree k) → T.Leaf → Fin k
  | .leaf c, _ => c
  | .node l _ _, .inl u => l.initLabel u
  | .node _ r _, .inr v => r.initLabel v

@[simp] theorem initLabel_leaf {k : ℕ} (c : Fin k) (u : (UnionTree.leaf c).Leaf) :
    (UnionTree.leaf c).initLabel u = c := by
  rfl

@[simp] theorem initLabel_node_inl {k : ℕ} (l r : UnionTree k) (ops : List (DecoratorOp k))
    (u : l.Leaf) : (UnionTree.node l r ops).initLabel (.inl u) = l.initLabel u := by
  rfl

@[simp] theorem initLabel_node_inr {k : ℕ} (l r : UnionTree k) (ops : List (DecoratorOp k))
    (v : r.Leaf) : (UnionTree.node l r ops).initLabel (.inr v) = r.initLabel v := by
  rfl

/-- Final label in `Fin k` of a leaf `u` after evaluating the entire union tree `T`
(including the root decorator). -/
def color {k : ℕ} : (T : UnionTree k) → T.Leaf → Fin k
  | .leaf c, _ => c
  | .node l _ ops, .inl u => applyOpsColor ops (l.color u)
  | .node _ r ops, .inr v => applyOpsColor ops (r.color v)

@[simp] theorem color_leaf {k : ℕ} (c : Fin k) (u : (UnionTree.leaf c).Leaf) :
    (UnionTree.leaf c).color u = c := by
  rfl

@[simp] theorem color_node_inl {k : ℕ} (l r : UnionTree k) (ops : List (DecoratorOp k))
    (u : l.Leaf) :
    (UnionTree.node l r ops).color (.inl u) = applyOpsColor ops (l.color u) := by
  rfl

@[simp] theorem color_node_inr {k : ℕ} (l r : UnionTree k) (ops : List (DecoratorOp k))
    (v : r.Leaf) :
    (UnionTree.node l r ops).color (.inr v) = applyOpsColor ops (r.color v) := by
  rfl

/-- Boolean adjacency relation of the graph evaluated from `T`. -/
def adjBool {k : ℕ} : (T : UnionTree k) → T.Leaf → T.Leaf → Bool
  | .leaf _, _, _ => false
  | .node l _ ops, .inl u, .inl v => l.adjBool u v || opsJoins ops (l.color u) (l.color v)
  | .node _ r ops, .inr u, .inr v => r.adjBool u v || opsJoins ops (r.color u) (r.color v)
  | .node l r ops, .inl u, .inr v => opsJoins ops (l.color u) (r.color v)
  | .node l r ops, .inr u, .inl v => opsJoins ops (r.color u) (l.color v)

theorem adjBool_leaf {k : ℕ} (c : Fin k) (u v : (UnionTree.leaf c).Leaf) :
    (UnionTree.leaf c).adjBool u v = false := by
  rfl

@[simp] theorem adjBool_node_inl_inl {k : ℕ} (l r : UnionTree k) (ops : List (DecoratorOp k))
    (u v : l.Leaf) :
    (UnionTree.node l r ops).adjBool (.inl u) (.inl v) =
      (l.adjBool u v || opsJoins ops (l.color u) (l.color v)) := by
  rfl

@[simp] theorem adjBool_node_inr_inr {k : ℕ} (l r : UnionTree k) (ops : List (DecoratorOp k))
    (u v : r.Leaf) :
    (UnionTree.node l r ops).adjBool (.inr u) (.inr v) =
      (r.adjBool u v || opsJoins ops (r.color u) (r.color v)) := by
  rfl

@[simp] theorem adjBool_node_inl_inr {k : ℕ} (l r : UnionTree k) (ops : List (DecoratorOp k))
    (u : l.Leaf) (v : r.Leaf) :
    (UnionTree.node l r ops).adjBool (.inl u) (.inr v) =
      opsJoins ops (l.color u) (r.color v) := by
  rfl

@[simp] theorem adjBool_node_inr_inl {k : ℕ} (l r : UnionTree k) (ops : List (DecoratorOp k))
    (u : r.Leaf) (v : l.Leaf) :
    (UnionTree.node l r ops).adjBool (.inr u) (.inl v) =
      opsJoins ops (r.color u) (l.color v) := by
  rfl

theorem adjBool_comm {k : ℕ} : (T : UnionTree k) → (u v : T.Leaf) →
    T.adjBool u v = T.adjBool v u
  | .leaf _, _, _ => rfl
  | .node l _ ops, .inl u, .inl v => by
      simp only [adjBool_node_inl_inl, adjBool_comm l u v, opsJoins_comm]
  | .node _ r ops, .inr u, .inr v => by
      simp only [adjBool_node_inr_inr, adjBool_comm r u v, opsJoins_comm]
  | .node _ _ ops, .inl u, .inr v => opsJoins_comm ops _ _
  | .node _ _ ops, .inr u, .inl v => opsJoins_comm ops _ _

@[simp] theorem adjBool_self {k : ℕ} : (T : UnionTree k) → (u : T.Leaf) →
    T.adjBool u u = false
  | .leaf _, _ => rfl
  | .node l _ ops, .inl u => by simp [adjBool_self l u]
  | .node _ r ops, .inr u => by simp [adjBool_self r u]

/-- The simple graph evaluated from a union tree `T` (`main.tex:179-182`). -/
def graph {k : ℕ} (T : UnionTree k) : SimpleGraph T.Leaf where
  Adj u v := T.adjBool u v = true
  symm := ⟨fun u v h ↦ by rwa [adjBool_comm]⟩
  loopless := ⟨fun u h ↦ by simp at h⟩

@[simp] theorem graph_adj_iff {k : ℕ} (T : UnionTree k) (u v : T.Leaf) :
    T.graph.Adj u v ↔ T.adjBool u v = true := by
  rfl

/-- Type of all nodes (root, internal nodes, and leaves) of a union tree `T`. -/
inductive Node {k : ℕ} : UnionTree k → Type
  /-- The root of the current subtree. -/
  | here {T : UnionTree k} : Node T
  /-- Descend into the left child of an internal union node. -/
  | goLeft {l r : UnionTree k} {ops : List (DecoratorOp k)} : Node l → Node (.node l r ops)
  /-- Descend into the right child of an internal union node. -/
  | goRight {l r : UnionTree k} {ops : List (DecoratorOp k)} : Node r → Node (.node l r ops)
deriving DecidableEq

/-- Subtree `T_x` rooted at a node `x` of `T` (`main.tex:194`). -/
@[expose] def subtree {k : ℕ} : {T : UnionTree k} → T.Node → UnionTree k
  | T, .here => T
  | .node _ _ _, .goLeft x => subtree x
  | .node _ _ _, .goRight x => subtree x

/-- Canonical inclusion of leaves of `T.subtree x` into `T.Leaf`. -/
def embedLeaf {k : ℕ} : {T : UnionTree k} → (x : T.Node) → (T.subtree x).Leaf → T.Leaf
  | _, .here, u => u
  | .node _ _ _, .goLeft x, u => .inl (embedLeaf x u)
  | .node _ _ _, .goRight x, u => .inr (embedLeaf x u)

@[simp] theorem subtree_here {k : ℕ} (T : UnionTree k) : T.subtree .here = T := rfl

@[simp] theorem subtree_goLeft {k : ℕ} {l r : UnionTree k} {ops : List (DecoratorOp k)}
    (x : l.Node) : (UnionTree.node l r ops).subtree (.goLeft x) = l.subtree x := rfl

@[simp] theorem subtree_goRight {k : ℕ} {l r : UnionTree k} {ops : List (DecoratorOp k)}
    (x : r.Node) : (UnionTree.node l r ops).subtree (.goRight x) = r.subtree x := rfl

@[simp] theorem embedLeaf_here {k : ℕ} (T : UnionTree k) (u : T.Leaf) :
    T.embedLeaf .here u = u := by
  rfl

@[simp] theorem embedLeaf_goLeft {k : ℕ} {l r : UnionTree k} {ops : List (DecoratorOp k)}
    (x : l.Node) (u : (l.subtree x).Leaf) :
    (UnionTree.node l r ops).embedLeaf (.goLeft x) u = .inl (l.embedLeaf x u) := by
  rfl

@[simp] theorem embedLeaf_goRight {k : ℕ} {l r : UnionTree k} {ops : List (DecoratorOp k)}
    (x : r.Node) (u : (r.subtree x).Leaf) :
    (UnionTree.node l r ops).embedLeaf (.goRight x) u = .inr (r.embedLeaf x u) := by
  rfl

/-- `T.embedLeaf x` is injective. -/
theorem embedLeaf_injective {k : ℕ} : {T : UnionTree k} → (x : T.Node) →
    Function.Injective (T.embedLeaf x)
  | _, .here, _, _, h => h
  | .node _ _ _, .goLeft x, _, _, h => embedLeaf_injective x (Sum.inl.inj h)
  | .node _ _ _, .goRight x, _, _, h => embedLeaf_injective x (Sum.inr.inj h)

/-- A union tree `T` is **proper** (`main.tex:195`) if for every node `x` of `T`, the graph
`H_x` evaluated by the subtree `T_x` coincides with the induced subgraph `G_x` of `T.graph` on
the leaves of `T_x`. -/
def IsProper {k : ℕ} (T : UnionTree k) : Prop :=
  ∀ (x : T.Node) (u v : (T.subtree x).Leaf),
    (T.subtree x).graph.Adj u v ↔ T.graph.Adj (T.embedLeaf x u) (T.embedLeaf x v)

/-- Every single-leaf union tree is proper. -/
theorem isProper_leaf {k : ℕ} (c : Fin k) : (UnionTree.leaf c).IsProper := by
  intro x u v
  cases x
  rfl

/-- Structural characterization of properness at an internal union node: both children are proper
and the root decorator `ops` adds no new edges strictly inside either child subtree. -/
theorem isProper_node_iff {k : ℕ} {l r : UnionTree k} {ops : List (DecoratorOp k)} :
    (UnionTree.node l r ops).IsProper ↔
      l.IsProper ∧ r.IsProper ∧
      (∀ u v : l.Leaf, opsJoins ops (l.color u) (l.color v) = true → l.adjBool u v = true) ∧
      (∀ u v : r.Leaf, opsJoins ops (r.color u) (r.color v) = true → r.adjBool u v = true) := by
  constructor
  · intro h
    have hl_top : ∀ u v : l.Leaf,
        l.adjBool u v = true ↔ (UnionTree.node l r ops).adjBool (.inl u) (.inl v) = true :=
      fun u v ↦ h (.goLeft .here) u v
    have hr_top : ∀ u v : r.Leaf,
        r.adjBool u v = true ↔ (UnionTree.node l r ops).adjBool (.inr u) (.inr v) = true :=
      fun u v ↦ h (.goRight .here) u v
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x u v
      have hx := h (.goLeft x) u v
      change (l.subtree x).adjBool u v = true ↔
        (UnionTree.node l r ops).adjBool (.inl (l.embedLeaf x u)) (.inl (l.embedLeaf x v)) = true
        at hx
      exact hx.trans (hl_top _ _).symm
    · intro x u v
      have hx := h (.goRight x) u v
      change (r.subtree x).adjBool u v = true ↔
        (UnionTree.node l r ops).adjBool (.inr (r.embedLeaf x u)) (.inr (r.embedLeaf x v)) = true
        at hx
      exact hx.trans (hr_top _ _).symm
    · intro u v hjoin
      exact (hl_top u v).mpr (by simp [hjoin])
    · intro u v hjoin
      exact (hr_top u v).mpr (by simp [hjoin])
  · rintro ⟨hl, hr, hnoL, hnoR⟩ x u v
    cases x with
    | here => rfl
    | goLeft x' =>
        have hx : (l.subtree x').adjBool u v = true ↔
            l.adjBool (l.embedLeaf x' u) (l.embedLeaf x' v) = true := hl x' u v
        change (l.subtree x').adjBool u v = true ↔
          (l.adjBool (l.embedLeaf x' u) (l.embedLeaf x' v) ||
            opsJoins ops (l.color (l.embedLeaf x' u)) (l.color (l.embedLeaf x' v))) = true
        rw [hx, Bool.or_eq_true]
        exact ⟨Or.inl, fun h ↦ h.elim id (hnoL _ _)⟩
    | goRight x' =>
        have hx : (r.subtree x').adjBool u v = true ↔
            r.adjBool (r.embedLeaf x' u) (r.embedLeaf x' v) = true := hr x' u v
        change (r.subtree x').adjBool u v = true ↔
          (r.adjBool (r.embedLeaf x' u) (r.embedLeaf x' v) ||
            opsJoins ops (r.color (r.embedLeaf x' u)) (r.color (r.embedLeaf x' v))) = true
        rw [hx, Bool.or_eq_true]
        exact ⟨Or.inl, fun h ↦ h.elim id (hnoR _ _)⟩

end UnionTree

/-- `G` is a `w`-probe `ℱ`-graph (`def: f width`, `main.tex:210-215`): there exist `H ∈ ℱ` on
`V` and `w` independent sets `N : Fin w → Set V` in `G` such that `G ≤ H` and every edge in
`E(H) \ E(G)` has both endpoints in some `N i`. -/
def IsProbeGraph {V : Type*} (ℱ : Set (SimpleGraph V)) (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ (H : SimpleGraph V) (N : Fin w → Set V),
    H ∈ ℱ ∧ G ≤ H ∧ (∀ i, G.IsIndepSet (N i)) ∧
    ∀ u v, H.Adj u v → ¬ G.Adj u v → ∃ i, u ∈ N i ∧ v ∈ N i

/-- Logical characterization of `IsProbeGraph`. -/
theorem isProbeGraph_iff {V : Type*} {ℱ : Set (SimpleGraph V)} {G : SimpleGraph V} {w : ℕ} :
    IsProbeGraph ℱ G w ↔
      ∃ (H : SimpleGraph V) (N : Fin w → Set V),
        H ∈ ℱ ∧ G ≤ H ∧ (∀ i, G.IsIndepSet (N i)) ∧
        ∀ u v, H.Adj u v → ¬ G.Adj u v → ∃ i, u ∈ N i ∧ v ∈ N i := by
  rfl

/-- Monotonicity of `IsProbeGraph` in the probe width `w`. -/
theorem IsProbeGraph.mono {V : Type*} {ℱ : Set (SimpleGraph V)} {G : SimpleGraph V}
    {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) (h : IsProbeGraph ℱ G w₁) : IsProbeGraph ℱ G w₂ := by
  obtain ⟨H, N, hH, hle, hind, hcov⟩ := h
  refine ⟨H, fun i ↦ if hi : i.1 < w₁ then N ⟨i.1, hi⟩ else ∅, hH, hle, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · exact hind ⟨i.1, hi⟩
    · simp [SimpleGraph.IsIndepSet]
  · intro u v huv hnuv
    obtain ⟨i, hu, hv⟩ := hcov u v huv hnuv
    refine ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hw⟩, ?_, ?_⟩ <;> simp [i.2, hu, hv]

/-- The `ℱ`-width of a graph `G` (`def: f width`, `main.tex:210-212`), valued in `ℕ∞` to avoid
junk `0` values when no supergraph of `G` belongs to `ℱ`. -/
noncomputable def fWidth {V : Type*} (ℱ : Set (SimpleGraph V)) (G : SimpleGraph V) : ℕ∞ :=
  sInf {w : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = w ∧ IsProbeGraph ℱ G n}

/-- `fWidth ℱ G ≤ w` holds iff `G` is a `w`-probe `ℱ`-graph. -/
theorem fWidth_le_coe_iff {V : Type*} {ℱ : Set (SimpleGraph V)} {G : SimpleGraph V} {w : ℕ} :
    fWidth ℱ G ≤ (w : ℕ∞) ↔ IsProbeGraph ℱ G w := by
  constructor
  · intro hle
    have hne : {n : ℕ | IsProbeGraph ℱ G n}.Nonempty := by
      by_contra hemp
      have hset : {x : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = x ∧ IsProbeGraph ℱ G n} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro n _ hn
        exact hemp ⟨n, hn⟩
      rw [fWidth, hset, sInf_empty] at hle
      exact (WithTop.coe_lt_top w).not_ge hle
    let m := sInf {n : ℕ | IsProbeGraph ℱ G n}
    have hm : IsProbeGraph ℱ G m := Nat.sInf_mem hne
    have hm_le : (m : ℕ∞) ≤ fWidth ℱ G := by
      refine le_sInf ?_
      rintro x ⟨n, rfl, hn⟩
      exact Nat.cast_le.mpr (Nat.sInf_le hn)
    exact hm.mono (Nat.cast_le.mp (hm_le.trans hle))
  · intro h
    exact sInf_le ⟨w, rfl, h⟩

/-- The family of all `w`-probe `𝒞_k`-graphs on vertex type `V` (`main.tex:215, 242`). -/
def probeCliqueWidthFamily (V : Type*) (k w : ℕ) : Set (SimpleGraph V) :=
  {G : SimpleGraph V | IsProbeGraph (cliqueWidthFamily V k) G w}

@[simp] theorem mem_probeCliqueWidthFamily_iff {V : Type*} {k w : ℕ} {G : SimpleGraph V} :
    G ∈ probeCliqueWidthFamily V k w ↔ IsProbeGraph (cliqueWidthFamily V k) G w := by
  rfl

end CliqueWidthAndUnionTree

/-! ### 3. Section 2: Rooted Trees, Caterpillars, and the Hierarchy `𝒞_p` -/

section CaterpillarDefs

/-- Standing assumption of Section 2 (`main.tex:295`): every non-root vertex has either no
children (is a leaf) or at least two children. -/
def NoUnaryNonRoot {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V) : Prop :=
  ∀ v : V, v ≠ r → hT.IsLeaf r v ∨ (hT.children r v).Nontrivial

/-- Logical characterization of `NoUnaryNonRoot`. -/
theorem noUnaryNonRoot_iff {V : Type*} {T : SimpleGraph V} {hT : T.IsTree} {r : V} :
    NoUnaryNonRoot hT r ↔ ∀ v : V, v ≠ r → hT.IsLeaf r v ∨ (hT.children r v).Nontrivial := by
  rfl

/-- The set of rooted leaves of `(T, r)`. -/
def leafSet {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V) : Set V :=
  {v : V | hT.IsLeaf r v}

@[simp] theorem mem_leafSet_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r v : V} :
    v ∈ leafSet hT r ↔ hT.IsLeaf r v := by
  rfl

/-- Number of rooted leaves of a finite rooted tree `(T, r)`. -/
noncomputable def numLeaves {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V) : ℕ :=
  Nat.card (leafSet hT r)

/-- Equation relating `numLeaves` to `Nat.card (leafSet hT r)`. -/
theorem numLeaves_eq_card {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    numLeaves hT r = Nat.card (leafSet hT r) := by
  rfl

/-- The class `ℒ_n` of rooted trees satisfying `NoUnaryNonRoot` with at most `n` leaves
(`main.tex:295`). -/
def InLeafClass {V : Type*} {T : SimpleGraph V} (n : ℕ) (hT : T.IsTree) (r : V) : Prop :=
  NoUnaryNonRoot hT r ∧ numLeaves hT r ≤ n

/-- Logical characterization of `InLeafClass`. -/
theorem inLeafClass_iff {V : Type*} {T : SimpleGraph V} {n : ℕ} {hT : T.IsTree} {r : V} :
    InLeafClass n hT r ↔ NoUnaryNonRoot hT r ∧ numLeaves hT r ≤ n := by
  rfl

/-- A rooted tree `(T, r)` is a **caterpillar** (`main.tex:302-304`) if there exists a root-leaf
path `P` such that every vertex outside `P` is a leaf. -/
def IsCaterpillar {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V) : Prop :=
  ∃ w : V, hT.IsLeaf r w ∧ ∀ v : V, v ∉ (hT.uniquePath r w).support → hT.IsLeaf r v

/-- Logical characterization of `IsCaterpillar`. -/
theorem isCaterpillar_iff {V : Type*} {T : SimpleGraph V} {hT : T.IsTree} {r : V} :
    IsCaterpillar hT r ↔
      ∃ w : V, hT.IsLeaf r w ∧ ∀ v : V, v ∉ (hT.uniquePath r w).support → hT.IsLeaf r v := by
  rfl

/-- Every ancestor-closed subset `S₀` containing the root `r` of a tree `T` induces a tree. -/
theorem isTree_induce_ancestorClosed {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (S₀ : Set V) (hr : r ∈ S₀)
    (hanc : ∀ x ∈ S₀, ∀ y, hT.IsAncestor r y x → y ∈ S₀) :
    (T.induce S₀).IsTree := by
  classical
  have hmem_path : ∀ x y : S₀, ∀ w ∈ (hT.uniquePath x.1 y.1).support, w ∈ S₀ := by
    intro x y w hw
    let q : T.Walk x.1 y.1 := (hT.uniquePath x.1 r).append (hT.uniquePath r y.1)
    have hbp := q.support_bypass_subset_support
      ((hT.uniquePath_eq_of_isPath q.bypass_isPath) ▸ hw)
    rcases (Walk.mem_support_append_iff _ _).mp hbp with hwx | hwy
    · rw [← hT.uniquePath_reverse r x.1, Walk.support_reverse, List.mem_reverse] at hwx
      exact hanc x.1 x.2 w hwx
    · exact hanc y.1 y.2 w hwy
  have : Nonempty S₀ := ⟨⟨r, hr⟩⟩
  refine ⟨⟨fun x y ↦ ⟨(hT.uniquePath x.1 y.1).induce S₀ (hmem_path x y)⟩⟩,
    hT.isAcyclic.comap (Embedding.induce S₀).toHom Subtype.val_injective⟩

/-- Inductive definition of the caterpillar hierarchy `𝒞_p` (`main.tex:311-319`):
- `𝒞_0` is the class of all caterpillars.
- `𝒞_{p+1}` consists of rooted trees obtained from a caterpillar base `T_0 = T[S_0] ∈ 𝒞_0` by
  attaching trees from `𝒞_p` at distinct leaves of `T_0` (identifying each attached tree's root
  with a distinct leaf of `T_0`). -/
inductive InCaterpillarClass.{u} :
    ℕ → ∀ {V : Type u} {T : SimpleGraph V}, T.IsTree → V → Prop
  | zero {V : Type u} {T : SimpleGraph V} {hT : T.IsTree} {r : V} :
      IsCaterpillar hT r → InCaterpillarClass 0 hT r
  | succ {p : ℕ} {V : Type u} {T : SimpleGraph V} {hT : T.IsTree} {r : V}
      (S₀ : Set V) (hr : r ∈ S₀)
      (hanc : ∀ x ∈ S₀, ∀ y, hT.IsAncestor r y x → y ∈ S₀)
      (hcat : IsCaterpillar (isTree_induce_ancestorClosed hT r S₀ hr hanc) ⟨r, hr⟩)
      (hleaf : ∀ x (hx : x ∈ S₀) (y : V), hT.IsChild r x y → y ∉ S₀ →
        (isTree_induce_ancestorClosed hT r S₀ hr hanc).IsLeaf ⟨r, hr⟩ ⟨x, hx⟩)
      (hsub : ∀ z (hz : z ∈ S₀),
        (isTree_induce_ancestorClosed hT r S₀ hr hanc).IsLeaf ⟨r, hr⟩ ⟨z, hz⟩ →
        ¬ hT.IsLeaf r z →
        InCaterpillarClass p (hT.isTree_sectorGraph r z) (hT.sectorRoot r z)) :
      InCaterpillarClass (p + 1) hT r

end CaterpillarDefs

end Papers.arxiv_2201_04749
