module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.HierarchicalTucker.DimensionTree
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# 4D Hierarchical Tucker Format Definitions and Dimension-Tree Bridge

4D coordinate tensor carrier (`Tensor4D`), binary dimension trees (`DimTree`), bridge to
`HierarchicalTucker.DimensionTree`, nestedness (`HTNestedness`), and `HTTensor4D`
(`algorithm.tex`, Section 4.1).
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

section HTFormat

/-- Mode-dimension profile `![N1, N2, N3, N4]` via pattern matching so `Fin (shape4D ... k)` is
definitionally `Fin N1`, `Fin N2`, `Fin N3`, `Fin N4` at `k = 0, 1, 2, 3`. -/
abbrev shape4D (N1 N2 N3 N4 : ℕ) : Fin 4 → ℕ
  | 0 => N1 | 1 => N2 | 2 => N3 | 3 => N4

/-- Canonical 4D real coordinate tensor type on `shape4D N1 N2 N3 N4`. -/
abbrev Tensor4D (N1 N2 N3 N4 : ℕ) : Type :=
  ((k : Fin 4) → Fin (shape4D N1 N2 N3 N4 k)) → ℝ

/-- Assemble a 4D multi-index `(i1, i2, j1, j2)` for `shape4D N1 N2 N3 N4`. -/
def idx4D {N1 N2 N3 N4 : ℕ} (i1 : Fin N1) (i2 : Fin N2) (j1 : Fin N3) (j2 : Fin N4) :
    (k : Fin 4) → Fin (shape4D N1 N2 N3 N4 k)
  | 0 => i1 | 1 => i2 | 2 => j1 | 3 => j2
@[simp, grind =] theorem idx4D_zero {N1 N2 N3 N4 : ℕ} (i1 : Fin N1) (i2 : Fin N2)
    (j1 : Fin N3) (j2 : Fin N4) : idx4D i1 i2 j1 j2 0 = i1 := rfl
@[simp, grind =] theorem idx4D_one {N1 N2 N3 N4 : ℕ} (i1 : Fin N1) (i2 : Fin N2)
    (j1 : Fin N3) (j2 : Fin N4) : idx4D i1 i2 j1 j2 1 = i2 := rfl
@[simp, grind =] theorem idx4D_two {N1 N2 N3 N4 : ℕ} (i1 : Fin N1) (i2 : Fin N2)
    (j1 : Fin N3) (j2 : Fin N4) : idx4D i1 i2 j1 j2 2 = j1 := rfl
@[simp, grind =] theorem idx4D_three {N1 N2 N3 N4 : ℕ} (i1 : Fin N1) (i2 : Fin N2)
    (j1 : Fin N3) (j2 : Fin N4) : idx4D i1 i2 j1 j2 3 = j2 := rfl

/-- Velocity slice `f(i1, i2, :, :) : Fin N3 → Fin N4 → ℝ` of a 4D tensor. -/
def velSlice4D {N1 N2 N3 N4 : ℕ} (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : Fin N3 → Fin N4 → ℝ :=
  fun j1 j2 ↦ f (idx4D i1 i2 j1 j2)
theorem velSlice4D_def {N1 N2 N3 N4 : ℕ} (f : Tensor4D N1 N2 N3 N4) (i1 : Fin N1)
    (i2 : Fin N2) : velSlice4D f i1 i2 = fun j1 j2 ↦ f (idx4D i1 i2 j1 j2) := rfl
@[simp, grind =] theorem velSlice4D_apply {N1 N2 N3 N4 : ℕ} (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) (j1 : Fin N3) (j2 : Fin N4) :
    velSlice4D f i1 i2 j1 j2 = f (idx4D i1 i2 j1 j2) := rfl

/-- Binary dimension tree over dimension index type `D`. -/
inductive DimTree (D : Type*) where
  | leaf (d : D) : DimTree D
  | node (left right : DimTree D) : DimTree D
deriving DecidableEq

/-- Dimension index subset `α ⊆ D` supported at the root of a `DimTree`. -/
def DimTree.support {D : Type*} [DecidableEq D] : DimTree D → Finset D
  | .leaf d => {d}
  | .node l r => l.support ∪ r.support
@[simp, grind =] theorem DimTree.support_leaf {D : Type*} [DecidableEq D] (d : D) :
    (DimTree.leaf d).support = {d} := rfl
@[simp, grind =] theorem DimTree.support_node {D : Type*} [DecidableEq D] (l r : DimTree D) :
    (DimTree.node l r).support = l.support ∪ r.support := rfl

/-- Recursive disjointness and nonemptiness predicate at every internal node of a `DimTree`. -/
def DimTree.IsPartitionSubtree {D : Type*} [DecidableEq D] : DimTree D → Prop
  | .leaf _ => True
  | .node l r => l.IsPartitionSubtree ∧ r.IsPartitionSubtree ∧
      l.support.Nonempty ∧ r.support.Nonempty ∧ Disjoint l.support r.support

/-- A `DimTree` is a valid partition tree over `Fintype D` if every internal node splits into
disjoint nonempty child supports and the root support equals `Finset.univ`. -/
def DimTree.IsPartitionTree {D : Type*} [Fintype D] [DecidableEq D] (t : DimTree D) : Prop :=
  t.IsPartitionSubtree ∧ t.support = Finset.univ
theorem DimTree.isPartitionTree_def {D : Type*} [Fintype D] [DecidableEq D] (t : DimTree D) :
    t.IsPartitionTree ↔ t.IsPartitionSubtree ∧ t.support = Finset.univ := Iff.rfl

/-- Collect all node support subsets of a binary `DimTree`. -/
def DimTree.nodes {D : Type*} [DecidableEq D] : DimTree D → Finset (Finset D)
  | .leaf d => {{d}}
  | .node l r => insert (l.support ∪ r.support) (l.nodes ∪ r.nodes)

theorem support_mem_nodes {D : Type*} [DecidableEq D] (t : DimTree D) :
    t.support ∈ t.nodes := by
  cases t <;> simp [DimTree.nodes, DimTree.support]

theorem subset_support_of_mem_nodes {D : Type*} [DecidableEq D] :
    ∀ {t : DimTree D} {s : Finset D}, s ∈ t.nodes → s ⊆ t.support
  | .leaf d, s, hs => by simp_all [DimTree.nodes, DimTree.support]
  | .node l r, s, hs => by
    simp only [DimTree.nodes, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | hs | hs
    · exact Finset.Subset.rfl
    · exact (subset_support_of_mem_nodes hs).trans Finset.subset_union_left
    · exact (subset_support_of_mem_nodes hs).trans Finset.subset_union_right

theorem singleton_mem_nodes {D : Type*} [DecidableEq D] :
    ∀ {t : DimTree D} {d : D}, d ∈ t.support → {d} ∈ t.nodes
  | .leaf x, d, hd => by simp_all [DimTree.nodes, DimTree.support]
  | .node l r, d, hd => by
    simp only [DimTree.support, Finset.mem_union] at hd
    simp only [DimTree.nodes, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (hd.imp singleton_mem_nodes singleton_mem_nodes)

theorem nonempty_of_mem_nodes {D : Type*} [DecidableEq D] :
    ∀ {t : DimTree D} {s : Finset D}, s ∈ t.nodes → s.Nonempty
  | .leaf d, s, hs => by
    simp only [DimTree.nodes, Finset.mem_singleton] at hs; subst hs; exact ⟨d, by simp⟩
  | .node l r, s, hs => by
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact (nonempty_of_mem_nodes (support_mem_nodes l)).mono Finset.subset_union_left
    · rcases Finset.mem_union.mp hs with hs | hs
      · exact nonempty_of_mem_nodes hs
      · exact nonempty_of_mem_nodes hs

theorem laminar_of_isPartitionSubtree {D : Type*} [DecidableEq D] :
    ∀ {t : DimTree D}, t.IsPartitionSubtree → ∀ {s u : Finset D},
      s ∈ t.nodes → u ∈ t.nodes → s ⊆ u ∨ u ⊆ s ∨ Disjoint s u
  | .leaf d, _, s, u, hs, hu => by
    simp only [DimTree.nodes, Finset.mem_singleton] at hs hu; subst hs; subst hu
    exact Or.inl Finset.Subset.rfl
  | .node l r, ⟨hl, hr, _, _, hdisj⟩, s, u, hs, hu => by
    simp only [DimTree.nodes, Finset.mem_insert, Finset.mem_union] at hs hu
    rcases hs with rfl | hs | hs <;> rcases hu with rfl | hu | hu
    · exact Or.inl Finset.Subset.rfl
    · exact Or.inr (Or.inl ((subset_support_of_mem_nodes hu).trans Finset.subset_union_left))
    · exact Or.inr (Or.inl ((subset_support_of_mem_nodes hu).trans Finset.subset_union_right))
    · exact Or.inl ((subset_support_of_mem_nodes hs).trans Finset.subset_union_left)
    · exact laminar_of_isPartitionSubtree hl hs hu
    · exact Or.inr (Or.inr (hdisj.mono (subset_support_of_mem_nodes hs)
        (subset_support_of_mem_nodes hu)))
    · exact Or.inl ((subset_support_of_mem_nodes hs).trans Finset.subset_union_right)
    · exact Or.inr (Or.inr (hdisj.symm.mono (subset_support_of_mem_nodes hs)
        (subset_support_of_mem_nodes hu)))
    · exact laminar_of_isPartitionSubtree hr hs hu

/-- Convert a valid binary partition tree `DimTree D` to `HierarchicalTucker.DimensionTree D`. -/
def DimTree.toDimensionTree {D : Type*} [Fintype D] [DecidableEq D]
    (t : DimTree D) (ht : t.IsPartitionTree) : HierarchicalTucker.DimensionTree D where
  nodes := t.nodes
  root_mem := by rw [← ht.2]; exact support_mem_nodes t
  leaf_mem i := singleton_mem_nodes (by rw [ht.2]; exact Finset.mem_univ i)
  nonempty_of_mem _ hs := nonempty_of_mem_nodes hs
  laminar _ hs _ hu := laminar_of_isPartitionSubtree ht.1 hs hu

/-- Balanced 4D dimension tree `{{0, 1}, {2, 3}}` corresponding to Figure `fig:dimtree`. -/
def htDimTree4D : DimTree (Fin 4) := .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))

theorem isPartitionTree_htDimTree4D : htDimTree4D.IsPartitionTree :=
  ⟨⟨⟨trivial, trivial, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩,
    ⟨trivial, trivial, ⟨2, by decide⟩, ⟨3, by decide⟩, by decide⟩,
    ⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩, by decide⟩

/-- The canonical `HierarchicalTucker.DimensionTree (Fin 4)` induced by `htDimTree4D` has
`2 * 4 - 1 = 7` nodes. -/
theorem card_htDimTree4D_nodes :
    (htDimTree4D.toDimensionTree isPartitionTree_htDimTree4D).nodes.card = 7 := by decide

/-- HT nestedness property (`\label{eq:htd_nested}`): parent frame vectors `UA lA` factor through
child frames `UL` and `UR` via transfer tensor `B : Fin rL → Fin rR → Fin rA → ℝ`
(with second sum over `Fin rR`). -/
def HTNestedness {αL αR : Type*} {rL rR rA : ℕ} (B : Fin rL → Fin rR → Fin rA → ℝ)
    (UL : Fin rL → αL → ℝ) (UR : Fin rR → αR → ℝ) (UA : Fin rA → αL → αR → ℝ) : Prop :=
  ∀ lA : Fin rA, ∀ x : αL, ∀ y : αR,
    UA lA x y = ∑ lL : Fin rL, ∑ lR : Fin rR, B lL lR lA * (UL lL x * UR lR y)
@[simp, grind =] theorem htNestedness_iff {αL αR : Type*} {rL rR rA : ℕ}
    (B : Fin rL → Fin rR → Fin rA → ℝ) (UL : Fin rL → αL → ℝ)
    (UR : Fin rR → αR → ℝ) (UA : Fin rA → αL → αR → ℝ) :
    HTNestedness B UL UR UA ↔ ∀ lA x y,
      UA lA x y = ∑ lL : Fin rL, ∑ lR : Fin rR, B lL lR lA * (UL lL x * UR lR y) := Iff.rfl

/-- 4D Hierarchical Tucker tensor over `htDimTree4D` (`{{1,2},{3,4}}`), storing leaf frames
`U1, U2, U3, U4` and transfer tensors `B12, B34, B1234`. -/
@[ext]
structure HTTensor4D (N1 N2 N3 N4 r1 r2 r3 r4 r12 r34 : ℕ) where
  /-- Leaf frame matrix at node `1` (`x₁` direction). -/
  U1 : Matrix (Fin N1) (Fin r1) ℝ
  /-- Leaf frame matrix at node `2` (`x₂` direction). -/
  U2 : Matrix (Fin N2) (Fin r2) ℝ
  /-- Leaf frame matrix at node `3` (`v₁` direction). -/
  U3 : Matrix (Fin N3) (Fin r3) ℝ
  /-- Leaf frame matrix at node `4` (`v₂` direction). -/
  U4 : Matrix (Fin N4) (Fin r4) ℝ
  /-- Third-order transfer tensor at node `(1, 2)`. -/
  B12 : Fin r1 → Fin r2 → Fin r12 → ℝ
  /-- Third-order transfer tensor at node `(3, 4)`. -/
  B34 : Fin r3 → Fin r4 → Fin r34 → ℝ
  /-- Root transfer matrix at node `(1, 2, 3, 4)`. -/
  B1234 : Matrix (Fin r12) (Fin r34) ℝ

variable {N1 N2 N3 N4 r1 r2 r3 r4 r12 r34 : ℕ}

/-- Frame tensor `U^{(1,2)}_{l12}` at node `(1, 2)` (`\label{eq: U12_htd}`). -/
def HTTensor4D.node12Frame (H : HTTensor4D N1 N2 N3 N4 r1 r2 r3 r4 r12 r34)
    (l12 : Fin r12) (i1 : Fin N1) (i2 : Fin N2) : ℝ :=
  ∑ l1 : Fin r1, ∑ l2 : Fin r2, H.B12 l1 l2 l12 * (H.U1 i1 l1 * H.U2 i2 l2)
@[simp, grind =] theorem HTTensor4D.node12Frame_apply
    (H : HTTensor4D N1 N2 N3 N4 r1 r2 r3 r4 r12 r34) (l12 : Fin r12) (i1 : Fin N1)
    (i2 : Fin N2) : H.node12Frame l12 i1 i2 =
      ∑ l1 : Fin r1, ∑ l2 : Fin r2, H.B12 l1 l2 l12 * (H.U1 i1 l1 * H.U2 i2 l2) := rfl

/-- Frame tensor `U^{(3,4)}_{l34}` at node `(3, 4)` (`\label{eq: U34_htd}`). -/
def HTTensor4D.node34Frame (H : HTTensor4D N1 N2 N3 N4 r1 r2 r3 r4 r12 r34)
    (l34 : Fin r34) (j1 : Fin N3) (j2 : Fin N4) : ℝ :=
  ∑ l3 : Fin r3, ∑ l4 : Fin r4, H.B34 l3 l4 l34 * (H.U3 j1 l3 * H.U4 j2 l4)
@[simp, grind =] theorem HTTensor4D.node34Frame_apply
    (H : HTTensor4D N1 N2 N3 N4 r1 r2 r3 r4 r12 r34) (l34 : Fin r34) (j1 : Fin N3)
    (j2 : Fin N4) : H.node34Frame l34 j1 j2 =
      ∑ l3 : Fin r3, ∑ l4 : Fin r4, H.B34 l3 l4 l34 * (H.U3 j1 l3 * H.U4 j2 l4) := rfl

theorem htNestedness_node12Frame (H : HTTensor4D N1 N2 N3 N4 r1 r2 r3 r4 r12 r34) :
    HTNestedness H.B12 (fun l1 i1 ↦ H.U1 i1 l1) (fun l2 i2 ↦ H.U2 i2 l2) H.node12Frame :=
  fun _ _ _ ↦ rfl
theorem htNestedness_node34Frame (H : HTTensor4D N1 N2 N3 N4 r1 r2 r3 r4 r12 r34) :
    HTNestedness H.B34 (fun l3 j1 ↦ H.U3 j1 l3) (fun l4 j2 ↦ H.U4 j2 l4) H.node34Frame :=
  fun _ _ _ ↦ rfl

/-- Full 4D tensor evaluation of an `HTTensor4D` (`\label{eq:htd_f_nested_0}`). -/
def HTTensor4D.eval (H : HTTensor4D N1 N2 N3 N4 r1 r2 r3 r4 r12 r34) : Tensor4D N1 N2 N3 N4 :=
  fun x ↦ ∑ l12 : Fin r12, ∑ l34 : Fin r34,
    H.B1234 l12 l34 * (H.node12Frame l12 (x 0) (x 1) * H.node34Frame l34 (x 2) (x 3))
theorem HTTensor4D.eval_def (H : HTTensor4D N1 N2 N3 N4 r1 r2 r3 r4 r12 r34) :
    H.eval = fun x ↦ ∑ l12 : Fin r12, ∑ l34 : Fin r34,
      H.B1234 l12 l34 * (H.node12Frame l12 (x 0) (x 1) * H.node34Frame l34 (x 2) (x 3)) := rfl
@[simp, grind =] theorem HTTensor4D.eval_apply
    (H : HTTensor4D N1 N2 N3 N4 r1 r2 r3 r4 r12 r34)
    (x : (k : Fin 4) → Fin (shape4D N1 N2 N3 N4 k)) : H.eval x = ∑ l12 : Fin r12, ∑ l34 : Fin r34,
      H.B1234 l12 l34 * (H.node12Frame l12 (x 0) (x 1) * H.node34Frame l34 (x 2) (x 3)) := rfl

end HTFormat

end Papers.arxiv_2201_10397
