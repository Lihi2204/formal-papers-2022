module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Joshua Cooper, Erin Hanna, and Hays Whitlatch, "Positive-Definite Matrices over Finite Fields",
arXiv:2202.04012 (v1), https://arxiv.org/abs/2202.04012. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Bicolored Graph Pressing and $\mathbb{F}_2$ Adjacency Matrices

This module formalizes bicolored graphs, the vertex-pressing operation, pressing sequences,
successful pressing sequences, the binary adjacency matrix over `ZMod 2` recording vertex colors
on the diagonal, and the 5-vertex worked example with its `Uᵀ * U` factorization over `ZMod 2`.

## Main declarations

- `SimpleGraph.VertexColor`, `SimpleGraph.VertexColor.flip`: two-color palette and flip.
- `SimpleGraph.BicoloredGraph`: simple graph equipped with a vertex coloring `V → VertexColor`.
- `SimpleGraph.BicoloredGraph.press`, `press_color_self`, `press_color_of_adj`,
  `press_not_adj_self`, `press_adj_of_adj`, `press_color_of_not_adj_of_ne`,
  `press_not_adj_of_not_adj`: pressing a vertex on `N_G(v) ∪ {v}` and its basic properties.
- `SimpleGraph.BicoloredGraph.IsPressingSeq`, `pressSeq`,
  `IsPressingSeq.not_mem_and_white_and_not_adj`, `IsPressingSeq.nodup`,
  `IsPressingSeq.length_le_card`, `IsEmptyWhite`, `IsSuccessfulPressingSeq`: pressing sequences,
  their non-repetition and finiteness properties, and successful pressing sequences.
- `SimpleGraph.BicoloredGraph.adjMatrixZMod2`, `adjMatrixZMod2_isSymm`, `adjMatrixZMod2_press`:
  the symmetric `ZMod 2` adjacency matrix and its rank-one elimination law under pressing.
- `SimpleGraph.pressingExampleGraph`, `pressingExampleGraph_isSuccessfulPressingSeq`,
  `pressingExampleAdjMatrix`, `pressingExampleUpper`, `pressingExampleUpper_isUpperTriangular`,
  `pressingExampleUpper_eq_one_iff_color_ne`, `pressingExampleUpper_row_four_eq_zero`,
  `pressingExampleGraph_adjMatrixZMod2_eq`,
  `pressingExampleGraph_adjMatrixZMod2_eq_transpose_mul`: the 5-vertex worked example, its
  successful pressing sequence `[0, 1, 2, 3]`, and its upper-triangular state-change factorization
  `Uᵀ * U` over `ZMod 2`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2202.04012v1`, Section 1, L87–188):
- Definition 1 (L87–94): `VertexColor`, `BicoloredGraph`, `BicoloredGraph.press`,
  `press_color_self`, `press_color_of_adj`, `press_not_adj_self`, `press_adj_of_adj`.
- Pressing sequences, non-repetition, & binary adjacency matrix (L96, L167–188):
  `IsPressingSeq`, `pressSeq`, `press_color_of_not_adj_of_ne`, `press_not_adj_of_not_adj`,
  `IsPressingSeq.not_mem_and_white_and_not_adj`, `IsPressingSeq.nodup`,
  `IsPressingSeq.length_le_card`, `IsEmptyWhite`, `IsSuccessfulPressingSeq`, `adjMatrixZMod2`,
  `adjMatrixZMod2_isSymm`, `adjMatrixZMod2_press`.
- Example 1 (Section 1, L98–188): `pressingExampleGraph`,
  `pressingExampleGraph_isSuccessfulPressingSeq`, `pressingExampleAdjMatrix`,
  `pressingExampleUpper`, `pressingExampleUpper_isUpperTriangular`,
  `pressingExampleUpper_eq_one_iff_color_ne`, `pressingExampleUpper_row_four_eq_zero`,
  `pressingExampleGraph_adjMatrixZMod2_eq`,
  `pressingExampleGraph_adjMatrixZMod2_eq_transpose_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2202_04012

namespace SimpleGraph

/-- Vertex colors for a bicolored graph: `blue` (active/pressable) or `white` (inactive). -/
inductive VertexColor : Type
  | blue
  | white
  deriving DecidableEq, Repr

namespace VertexColor

/-- Complementation on `VertexColor`, exchanging `blue` and `white`. -/
def flip : VertexColor → VertexColor
  | .blue => .white
  | .white => .blue

@[simp] theorem flip_blue : VertexColor.blue.flip = .white := rfl
@[simp] theorem flip_white : VertexColor.white.flip = .blue := rfl
@[simp] theorem flip_flip (c : VertexColor) : c.flip.flip = c := by cases c <;> rfl

/-- Converting a vertex color to `ZMod 2` (`1` for `blue`, `0` for `white`). -/
def toZMod2 : VertexColor → ZMod 2
  | .blue => 1
  | .white => 0

@[simp] theorem toZMod2_blue : VertexColor.blue.toZMod2 = 1 := rfl
@[simp] theorem toZMod2_white : VertexColor.white.toZMod2 = 0 := rfl
@[simp] theorem toZMod2_flip (c : VertexColor) : c.flip.toZMod2 = c.toZMod2 - 1 := by
  cases c <;> decide

end VertexColor

/-- A bicolored graph consists of a simple graph together with a two-coloring of its vertices. -/
@[ext]
structure BicoloredGraph (V : Type*) where
  /-- The underlying simple graph. -/
  graph : _root_.SimpleGraph V
  /-- The vertex coloring assigning `blue` or `white` to each vertex. -/
  color : V → VertexColor

namespace BicoloredGraph

section General

variable {V : Type*}

/-- Pressing a vertex `v` in a bicolored graph `G` complements all edges and vertex colors on
the closed neighborhood `N_G(v) ∪ {v}`. -/
noncomputable def press (G : BicoloredGraph V) (v : V) : BicoloredGraph V where
  graph :=
    { Adj := fun x y ↦
        x ≠ y ∧ (G.graph.Adj x y ↔ ¬ ((G.graph.Adj v x ∨ x = v) ∧ (G.graph.Adj v y ∨ y = v)))
      symm := ⟨fun x y ⟨hne, hiff⟩ ↦ ⟨hne.symm, by rw [G.graph.adj_comm, hiff, and_comm]⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  color := fun w ↦
    let _ := Classical.propDecidable (G.graph.Adj v w ∨ w = v)
    if G.graph.Adj v w ∨ w = v then (G.color w).flip else G.color w

theorem press_adj_iff (G : BicoloredGraph V) (v x y : V) :
    (G.press v).graph.Adj x y ↔
      x ≠ y ∧ (G.graph.Adj x y ↔ ¬ ((G.graph.Adj v x ∨ x = v) ∧ (G.graph.Adj v y ∨ y = v))) :=
  Iff.rfl

theorem press_color_of_mem_closedNbhd (G : BicoloredGraph V) {v w : V}
    (hw : G.graph.Adj v w ∨ w = v) :
    (G.press v).color w = (G.color w).flip := by
  change (let _ := Classical.propDecidable (G.graph.Adj v w ∨ w = v)
    if G.graph.Adj v w ∨ w = v then (G.color w).flip else G.color w) = _
  simp [hw]

theorem press_color_of_not_mem_closedNbhd (G : BicoloredGraph V) {v w : V}
    (hw : ¬ (G.graph.Adj v w ∨ w = v)) :
    (G.press v).color w = G.color w := by
  change (let _ := Classical.propDecidable (G.graph.Adj v w ∨ w = v)
    if G.graph.Adj v w ∨ w = v then (G.color w).flip else G.color w) = _
  simp [hw]

/-- Pressing a vertex flips its own color. -/
@[simp]
theorem press_color_self_eq_flip (G : BicoloredGraph V) (v : V) :
    (G.press v).color v = (G.color v).flip :=
  G.press_color_of_mem_closedNbhd (Or.inr rfl)

/-- Pressing a blue vertex turns it white. -/
theorem press_color_self (G : BicoloredGraph V) {v : V} (hv : G.color v = .blue) :
    (G.press v).color v = .white := by
  rw [press_color_self_eq_flip, hv, VertexColor.flip_blue]

/-- Pressing a vertex flips the color of each of its neighbors. -/
theorem press_color_of_adj (G : BicoloredGraph V) {v w : V} (hadj : G.graph.Adj v w) :
    (G.press v).color w = (G.color w).flip :=
  G.press_color_of_mem_closedNbhd (Or.inl hadj)

/-- Pressing a vertex isolates it: it has no incident edges after the press. -/
@[simp]
theorem press_not_adj_self (G : BicoloredGraph V) (v w : V) :
    ¬ (G.press v).graph.Adj v w := by
  rw [press_adj_iff]
  rintro ⟨hne, hiff⟩
  by_cases hvw : G.graph.Adj v w
  · exact (hiff.mp hvw) ⟨Or.inr rfl, Or.inl hvw⟩
  · refine hvw (hiff.mpr ?_)
    rintro ⟨_, h | h⟩
    · exact hvw h
    · exact hne h.symm

/-- Pressing `v` complements adjacency between any two distinct neighbors of `v`. -/
theorem press_adj_of_adj (G : BicoloredGraph V) {v x y : V}
    (hx : G.graph.Adj v x) (hy : G.graph.Adj v y) (hne : x ≠ y) :
    (G.press v).graph.Adj x y ↔ ¬ G.graph.Adj x y := by
  rw [press_adj_iff]
  have hclosed : (G.graph.Adj v x ∨ x = v) ∧ (G.graph.Adj v y ∨ y = v) := ⟨Or.inl hx, Or.inl hy⟩
  simp [hne, hclosed]

/-- Pressing a vertex `u ≠ v` does not change the color of an isolated vertex `v`. -/
theorem press_color_of_not_adj_of_ne (G : BicoloredGraph V) {u v : V} (hne : u ≠ v)
    (hiso : ∀ w, ¬ G.graph.Adj v w) :
    (G.press u).color v = G.color v := by
  refine G.press_color_of_not_mem_closedNbhd ?_
  rintro (hadj | rfl)
  · exact hiso u hadj.symm
  · exact hne rfl

/-- An isolated vertex remains isolated after pressing any vertex `u`. -/
theorem press_not_adj_of_not_adj (G : BicoloredGraph V) {v : V} (hiso : ∀ w, ¬ G.graph.Adj v w)
    (u w : V) :
    ¬ (G.press u).graph.Adj v w := by
  rw [press_adj_iff]
  rintro ⟨hne, hiff⟩
  refine hiso w (hiff.mpr ?_)
  rintro ⟨hvu | hvu, hwu | hwu⟩
  · exact hiso u hvu.symm
  · exact hiso u hvu.symm
  · exact hiso w (hvu ▸ hwu)
  · exact hne (hvu.trans hwu.symm)

/-- A list of vertices is a valid pressing sequence for `G` if each vertex is `blue` at the step
it is pressed. -/
def IsPressingSeq : BicoloredGraph V → List V → Prop
  | _, [] => True
  | G, v :: vs => G.color v = .blue ∧ (G.press v).IsPressingSeq vs

@[simp] theorem isPressingSeq_nil (G : BicoloredGraph V) : G.IsPressingSeq [] := trivial

@[simp] theorem isPressingSeq_cons (G : BicoloredGraph V) (v : V) (vs : List V) :
    G.IsPressingSeq (v :: vs) ↔ G.color v = .blue ∧ (G.press v).IsPressingSeq vs :=
  Iff.rfl

/-- Applying a sequence of vertex presses from left to right. -/
noncomputable def pressSeq : BicoloredGraph V → List V → BicoloredGraph V
  | G, [] => G
  | G, v :: vs => (G.press v).pressSeq vs

@[simp] theorem pressSeq_nil (G : BicoloredGraph V) : G.pressSeq [] = G := rfl

@[simp] theorem pressSeq_cons (G : BicoloredGraph V) (v : V) (vs : List V) :
    G.pressSeq (v :: vs) = (G.press v).pressSeq vs := rfl

/-- An isolated `white` vertex cannot appear in any valid pressing sequence, and it remains `white`
and isolated after the sequence is applied. -/
theorem IsPressingSeq.not_mem_and_white_and_not_adj :
    ∀ {G : BicoloredGraph V} {vs : List V} {v : V},
      G.IsPressingSeq vs → G.color v = .white → (∀ w, ¬ G.graph.Adj v w) →
      v ∉ vs ∧ (G.pressSeq vs).color v = .white ∧ ∀ w, ¬ (G.pressSeq vs).graph.Adj v w
  | _, [], _, _, hcol, hiso => ⟨List.not_mem_nil, hcol, hiso⟩
  | G, u :: us, v, hseq, hcol, hiso => by
    rw [isPressingSeq_cons] at hseq
    have hne : u ≠ v := by
      rintro rfl
      rw [hcol] at hseq
      exact VertexColor.noConfusion hseq.1
    have hcol' : (G.press u).color v = .white :=
      (G.press_color_of_not_adj_of_ne hne hiso).trans hcol
    have hiso' : ∀ w, ¬ (G.press u).graph.Adj v w :=
      G.press_not_adj_of_not_adj hiso u
    obtain ⟨hmem, hcol'', hiso''⟩ :=
      IsPressingSeq.not_mem_and_white_and_not_adj hseq.2 hcol' hiso'
    refine ⟨?_, hcol'', hiso''⟩
    rw [List.mem_cons]
    exact not_or.mpr ⟨hne.symm, hmem⟩

/-- Every valid pressing sequence has no repeated vertices, because pressing a vertex turns it
`white` and isolates it so it can never be pressed again. -/
theorem IsPressingSeq.nodup :
    ∀ {G : BicoloredGraph V} {vs : List V}, G.IsPressingSeq vs → vs.Nodup
  | _, [], _ => List.nodup_nil
  | G, v :: vs, h => by
    rw [isPressingSeq_cons] at h
    have hv_not_mem : v ∉ vs :=
      (IsPressingSeq.not_mem_and_white_and_not_adj h.2
        (G.press_color_self h.1) (G.press_not_adj_self v)).1
    exact List.nodup_cons.mpr ⟨hv_not_mem, IsPressingSeq.nodup h.2⟩

/-- Over a finite vertex type, every valid pressing sequence has length at most `Nat.card V`
(and hence every pressing sequence is finite in length). -/
theorem IsPressingSeq.length_le_card [Finite V] {G : BicoloredGraph V} {vs : List V}
    (h : G.IsPressingSeq vs) : vs.length ≤ Nat.card V := by
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact h.nodup.length_le_card

/-- A bicolored graph is empty and colorless if it has no edges and every vertex is `white`. -/
def IsEmptyWhite (G : BicoloredGraph V) : Prop :=
  G.graph = ⊥ ∧ ∀ v, G.color v = .white

theorem isEmptyWhite_iff (G : BicoloredGraph V) :
    G.IsEmptyWhite ↔ G.graph = ⊥ ∧ ∀ v, G.color v = .white := Iff.rfl

/-- A pressing sequence is successful if it is valid and yields the edgeless all-white graph. -/
def IsSuccessfulPressingSeq (G : BicoloredGraph V) (vs : List V) : Prop :=
  G.IsPressingSeq vs ∧ (G.pressSeq vs).IsEmptyWhite

theorem isSuccessfulPressingSeq_iff (G : BicoloredGraph V) (vs : List V) :
    G.IsSuccessfulPressingSeq vs ↔ G.IsPressingSeq vs ∧ (G.pressSeq vs).IsEmptyWhite := Iff.rfl

/-- The adjacency matrix of a bicolored graph over `ZMod 2`, with `1` on diagonal entry `(v, v)`
when `v` is `blue` (and `0` when `white`), and `1` on off-diagonal entry `(u, v)` when `u` and `v`
are adjacent (and `0` otherwise). -/
noncomputable def adjMatrixZMod2 (G : BicoloredGraph V) : Matrix V V (ZMod 2) :=
  Matrix.of fun i j ↦
    let _ := Classical.decEq V
    let _ := Classical.propDecidable (G.graph.Adj i j)
    if i = j then (G.color i).toZMod2 else if G.graph.Adj i j then 1 else 0

@[simp] theorem adjMatrixZMod2_diag (G : BicoloredGraph V) (i : V) :
    G.adjMatrixZMod2 i i = (G.color i).toZMod2 := by
  change (let _ := Classical.decEq V
    let _ := Classical.propDecidable (G.graph.Adj i i)
    if i = i then (G.color i).toZMod2 else if G.graph.Adj i i then 1 else 0) = _
  simp

theorem adjMatrixZMod2_of_ne (G : BicoloredGraph V) {i j : V} (hne : i ≠ j) :
    G.adjMatrixZMod2 i j =
      let _ := Classical.propDecidable (G.graph.Adj i j)
      if G.graph.Adj i j then 1 else 0 := by
  change (let _ := Classical.decEq V
    let _ := Classical.propDecidable (G.graph.Adj i j)
    if i = j then (G.color i).toZMod2 else if G.graph.Adj i j then 1 else 0) = _
  simp [hne]

theorem adjMatrixZMod2_of_adj (G : BicoloredGraph V) {i j : V} (hadj : G.graph.Adj i j) :
    G.adjMatrixZMod2 i j = 1 := by
  rw [G.adjMatrixZMod2_of_ne hadj.ne]; simp [hadj]

theorem adjMatrixZMod2_of_ne_not_adj (G : BicoloredGraph V) {i j : V}
    (hne : i ≠ j) (hnadj : ¬ G.graph.Adj i j) :
    G.adjMatrixZMod2 i j = 0 := by
  rw [G.adjMatrixZMod2_of_ne hne]; simp [hnadj]

/-- The binary adjacency matrix of any bicolored graph is symmetric. -/
theorem adjMatrixZMod2_isSymm (G : BicoloredGraph V) : G.adjMatrixZMod2.IsSymm := by
  ext i j
  change G.adjMatrixZMod2 j i = G.adjMatrixZMod2 i j
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hadj : G.graph.Adj i j
    · rw [G.adjMatrixZMod2_of_adj hadj, G.adjMatrixZMod2_of_adj hadj.symm]
    · have hadj' : ¬ G.graph.Adj j i := fun h ↦ hadj h.symm
      rw [G.adjMatrixZMod2_of_ne_not_adj hij hadj,
        G.adjMatrixZMod2_of_ne_not_adj (Ne.symm hij) hadj']

private lemma adjMatrixZMod2_eq_one_iff_mem_closedNbhd (G : BicoloredGraph V) {v x : V}
    (hv : G.color v = .blue) :
    G.adjMatrixZMod2 x v = 1 ↔ G.graph.Adj v x ∨ x = v := by
  by_cases hxv : x = v
  · subst hxv; simp [hv]
  · by_cases hadj : G.graph.Adj v x
    · simp [G.adjMatrixZMod2_of_adj hadj.symm, hadj]
    · have hnot : ¬ G.graph.Adj x v := fun h ↦ hadj h.symm
      simp [G.adjMatrixZMod2_of_ne_not_adj hxv hnot, hadj, hxv]

private lemma press_color_ne_iff_adjMatrixZMod2_eq_one (G : BicoloredGraph V) {v j : V}
    (hv : G.color v = .blue) :
    (G.press v).color j ≠ G.color j ↔ G.adjMatrixZMod2 v j = 1 := by
  have hsymm : G.adjMatrixZMod2 v j = G.adjMatrixZMod2 j v :=
    G.adjMatrixZMod2_isSymm.apply j v
  rw [hsymm, G.adjMatrixZMod2_eq_one_iff_mem_closedNbhd hv]
  by_cases hmem : G.graph.Adj v j ∨ j = v
  · rw [G.press_color_of_mem_closedNbhd hmem]
    simp only [hmem, iff_true]
    cases G.color j <;> decide
  · rw [G.press_color_of_not_mem_closedNbhd hmem]
    simp [hmem]

private lemma adjMatrixZMod2_eq_zero_iff_not_mem_closedNbhd (G : BicoloredGraph V) {v x : V}
    (hv : G.color v = .blue) :
    G.adjMatrixZMod2 x v = 0 ↔ ¬ (G.graph.Adj v x ∨ x = v) := by
  by_cases hxv : x = v
  · subst hxv; simp [hv]
  · by_cases hadj : G.graph.Adj v x
    · simp [G.adjMatrixZMod2_of_adj hadj.symm, hadj]
    · have hnot : ¬ G.graph.Adj x v := fun h ↦ hadj h.symm
      simp [G.adjMatrixZMod2_of_ne_not_adj hxv hnot, hadj, hxv]

/-- Pressing a blue vertex `v` acts on the binary adjacency matrix over `ZMod 2` by subtracting the
rank-one outer product of column `v` with itself. -/
theorem adjMatrixZMod2_press (G : BicoloredGraph V) {v : V} (hv : G.color v = .blue) (i j : V) :
    (G.press v).adjMatrixZMod2 i j =
      G.adjMatrixZMod2 i j - G.adjMatrixZMod2 i v * G.adjMatrixZMod2 j v := by
  have hi_iff := G.adjMatrixZMod2_eq_one_iff_mem_closedNbhd (x := i) hv
  have hj_iff := G.adjMatrixZMod2_eq_one_iff_mem_closedNbhd (x := j) hv
  have hi0_iff := G.adjMatrixZMod2_eq_zero_iff_not_mem_closedNbhd (x := i) hv
  have hj0_iff := G.adjMatrixZMod2_eq_zero_iff_not_mem_closedNbhd (x := j) hv
  by_cases hij : i = j
  · subst hij
    rw [adjMatrixZMod2_diag, adjMatrixZMod2_diag]
    by_cases hmem : G.graph.Adj v i ∨ i = v
    · rw [G.press_color_of_mem_closedNbhd hmem, VertexColor.toZMod2_flip, hi_iff.mpr hmem, mul_one]
    · rw [G.press_color_of_not_mem_closedNbhd hmem, hi0_iff.mpr hmem, mul_zero, sub_zero]
  · by_cases hmem : (G.graph.Adj v i ∨ i = v) ∧ (G.graph.Adj v j ∨ j = v)
    · rw [hi_iff.mpr hmem.1, hj_iff.mpr hmem.2, mul_one]
      by_cases hadj : G.graph.Adj i j
      · have hnot : ¬ (G.press v).graph.Adj i j := fun h ↦ h.2.mp hadj hmem
        rw [(G.press v).adjMatrixZMod2_of_ne_not_adj hij hnot, G.adjMatrixZMod2_of_adj hadj,
          sub_self]
      · have hadj' : (G.press v).graph.Adj i j :=
          ⟨hij, ⟨fun h ↦ absurd h hadj, fun h ↦ absurd hmem h⟩⟩
        rw [(G.press v).adjMatrixZMod2_of_adj hadj', G.adjMatrixZMod2_of_ne_not_adj hij hadj]
        decide
    · have hprod : G.adjMatrixZMod2 i v * G.adjMatrixZMod2 j v = 0 := by
        by_cases hi : G.graph.Adj v i ∨ i = v
        · rw [hj0_iff.mpr (fun h ↦ hmem ⟨hi, h⟩), mul_zero]
        · rw [hi0_iff.mpr hi, zero_mul]
      rw [hprod, sub_zero]
      by_cases hadj : G.graph.Adj i j
      · have hadj' : (G.press v).graph.Adj i j := ⟨hij, ⟨fun _ ↦ hmem, fun _ ↦ hadj⟩⟩
        rw [(G.press v).adjMatrixZMod2_of_adj hadj', G.adjMatrixZMod2_of_adj hadj]
      · have hnot : ¬ (G.press v).graph.Adj i j := fun h ↦ hadj (h.2.mpr hmem)
        rw [(G.press v).adjMatrixZMod2_of_ne_not_adj hij hnot,
          G.adjMatrixZMod2_of_ne_not_adj hij hadj]

end General

end BicoloredGraph

section PressingExample

open scoped Matrix

/-- The underlying 5-vertex simple graph of the worked pressing example, with edges
`{0, 1}`, `{0, 2}`, `{0, 4}`, `{1, 3}`, `{2, 4}`, and `{3, 4}` (corresponding to vertex labels
`1, 2, 3, 4, 5`). -/
def pressingExampleSimpleGraph : _root_.SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

/-- The 5-vertex bicolored graph from the worked pressing example: vertices `0, 2, 3` are `blue`,
vertices `1, 4` are `white`, and the edges are `{0, 1}`, `{0, 2}`, `{0, 4}`, `{1, 3}`, `{2, 4}`,
and `{3, 4}`. -/
def pressingExampleGraph : BicoloredGraph (Fin 5) where
  graph := pressingExampleSimpleGraph
  color
    | 0 => .blue
    | 1 => .white
    | 2 => .blue
    | 3 => .blue
    | 4 => .white

/-- The `5 × 5` binary adjacency matrix over `ZMod 2` of `pressingExampleGraph`. -/
def pressingExampleAdjMatrix : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 0 | 0, 4 => 1
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 0
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 1
    | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 1
    | 4, 0 => 1 | 4, 1 => 0 | 4, 2 => 1 | 4, 3 => 1 | 4, 4 => 0

/-- The `5 × 5` upper-triangular factor `U` over `ZMod 2` recording which vertices change state at
each press of the sequence `[0, 1, 2, 3]` in `pressingExampleGraph`. -/
def pressingExampleUpper : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 0 | 0, 4 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1 | 2, 4 => 1
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 1
    | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 0 | 4, 3 => 0 | 4, 4 => 0

private lemma adjMatrixZMod2_press_eq_of_blue {V : Type*} (G : BicoloredGraph V) {v : V}
    (hv : G.color v = .blue) :
    (G.press v).adjMatrixZMod2 =
      Matrix.of fun i j ↦ G.adjMatrixZMod2 i j - G.adjMatrixZMod2 i v * G.adjMatrixZMod2 j v := by
  ext i j
  exact G.adjMatrixZMod2_press hv i j

/-- The binary adjacency matrix of `pressingExampleGraph` equals `pressingExampleAdjMatrix`. -/
theorem pressingExampleGraph_adjMatrixZMod2_eq :
    pressingExampleGraph.adjMatrixZMod2 = pressingExampleAdjMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pressingExampleGraph, pressingExampleSimpleGraph, pressingExampleAdjMatrix,
      BicoloredGraph.adjMatrixZMod2]

private lemma pressingExample_color_from_matrix (G : BicoloredGraph (Fin 5)) (v : Fin 5) :
    (G.color v = .blue ↔ G.adjMatrixZMod2 v v = 1) ∧
    (G.color v = .white ↔ G.adjMatrixZMod2 v v = 0) := by
  rw [BicoloredGraph.adjMatrixZMod2_diag]
  cases G.color v <;> decide

private lemma pressingExample_isEmptyWhite_of_adjMatrixZMod2_eq_zero (G : BicoloredGraph (Fin 5))
    (h : G.adjMatrixZMod2 = 0) :
    G.IsEmptyWhite := by
  constructor
  · ext u v
    simp only [_root_.SimpleGraph.bot_adj, iff_false]
    intro hadj
    have h1 : G.adjMatrixZMod2 u v = 1 := G.adjMatrixZMod2_of_adj hadj
    have h0 : G.adjMatrixZMod2 u v = 0 := by rw [h]; rfl
    exact zero_ne_one (h0.symm.trans h1)
  · intro v
    have h0 : G.adjMatrixZMod2 v v = 0 := by rw [h]; rfl
    exact (pressingExample_color_from_matrix G v).2.mpr h0

/-- The sequence `[0, 1, 2, 3]` (vertices `1, 2, 3, 4` in 1-based numbering) is a successful
pressing sequence for `pressingExampleGraph`. -/
theorem pressingExampleGraph_isSuccessfulPressingSeq :
    pressingExampleGraph.IsSuccessfulPressingSeq [0, 1, 2, 3] := by
  set G0 := pressingExampleGraph
  have hM0 : G0.adjMatrixZMod2 = pressingExampleAdjMatrix :=
    pressingExampleGraph_adjMatrixZMod2_eq
  have hc0 : G0.color 0 = .blue := rfl
  set G1 := G0.press 0
  have hM1 : G1.adjMatrixZMod2 =
      Matrix.of fun i j ↦
        pressingExampleAdjMatrix i j -
          pressingExampleAdjMatrix i 0 * pressingExampleAdjMatrix j 0 := by
    rw [adjMatrixZMod2_press_eq_of_blue G0 hc0, hM0]
  have hc1 : G1.color 1 = .blue := by
    rw [(pressingExample_color_from_matrix G1 1).1, hM1]; decide
  set G2 := G1.press 1
  have hM2 : G2.adjMatrixZMod2 =
      Matrix.of fun i j ↦
        G1.adjMatrixZMod2 i j - G1.adjMatrixZMod2 i 1 * G1.adjMatrixZMod2 j 1 :=
    adjMatrixZMod2_press_eq_of_blue G1 hc1
  have hc2 : G2.color 2 = .blue := by
    rw [(pressingExample_color_from_matrix G2 2).1, hM2, hM1]; decide
  set G3 := G2.press 2
  have hM3 : G3.adjMatrixZMod2 =
      Matrix.of fun i j ↦
        G2.adjMatrixZMod2 i j - G2.adjMatrixZMod2 i 2 * G2.adjMatrixZMod2 j 2 :=
    adjMatrixZMod2_press_eq_of_blue G2 hc2
  have hc3 : G3.color 3 = .blue := by
    rw [(pressingExample_color_from_matrix G3 3).1, hM3, hM2, hM1]; decide
  set G4 := G3.press 3
  have hM4 : G4.adjMatrixZMod2 = 0 := by
    rw [adjMatrixZMod2_press_eq_of_blue G3 hc3, hM3, hM2, hM1]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  exact ⟨⟨hc0, hc1, hc2, hc3, trivial⟩,
    pressingExample_isEmptyWhite_of_adjMatrixZMod2_eq_zero G4 hM4⟩

/-- The binary adjacency matrix of `pressingExampleGraph` admits the Cholesky-type factorization
`Uᵀ * U` over `ZMod 2` with upper-triangular factor `U = pressingExampleUpper`. -/
theorem pressingExampleGraph_adjMatrixZMod2_eq_transpose_mul :
    pressingExampleGraph.adjMatrixZMod2 =
      pressingExampleUpperᵀ * pressingExampleUpper := by
  rw [pressingExampleGraph_adjMatrixZMod2_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The matrix `pressingExampleUpper` is upper triangular. -/
theorem pressingExampleUpper_isUpperTriangular : pressingExampleUpper.IsUpperTriangular := by
  decide

/-- For each of the four pressed vertices `i` (`i.val < 4`) along the pressing sequence
`[0, 1, 2, 3]` of `pressingExampleGraph` and every vertex `j`, the `(i, j)` entry of
`pressingExampleUpper` equals `1` if and only if pressing `i` changes the color of `j`. -/
theorem pressingExampleUpper_eq_one_iff_color_ne {i : Fin 5} (hi : i.val < 4) (j : Fin 5) :
    pressingExampleUpper i j = 1 ↔
      ((pressingExampleGraph.pressSeq ([(0 : Fin 5), 1, 2, 3].take i.val)).press i).color j ≠
        (pressingExampleGraph.pressSeq ([(0 : Fin 5), 1, 2, 3].take i.val)).color j := by
  obtain ⟨hc0, hc1, hc2, hc3, -⟩ := pressingExampleGraph_isSuccessfulPressingSeq.1
  match i, hi with
  | 0, _ =>
    refine Iff.trans ?_ (pressingExampleGraph.press_color_ne_iff_adjMatrixZMod2_eq_one hc0).symm
    simp only [pressingExampleGraph_adjMatrixZMod2_eq]
    fin_cases j <;> decide
  | 1, _ =>
    refine Iff.trans ?_
      ((pressingExampleGraph.press 0).press_color_ne_iff_adjMatrixZMod2_eq_one hc1).symm
    simp only [pressingExampleGraph.adjMatrixZMod2_press hc0,
      pressingExampleGraph_adjMatrixZMod2_eq]
    fin_cases j <;> decide
  | 2, _ =>
    refine Iff.trans ?_
      (((pressingExampleGraph.press 0).press 1).press_color_ne_iff_adjMatrixZMod2_eq_one hc2).symm
    simp only [(pressingExampleGraph.press 0).adjMatrixZMod2_press hc1,
      pressingExampleGraph.adjMatrixZMod2_press hc0, pressingExampleGraph_adjMatrixZMod2_eq]
    fin_cases j <;> decide
  | 3, _ =>
    refine Iff.trans ?_
      ((((pressingExampleGraph.press 0).press 1).press 2).press_color_ne_iff_adjMatrixZMod2_eq_one
        hc3).symm
    simp only [((pressingExampleGraph.press 0).press 1).adjMatrixZMod2_press hc2,
      (pressingExampleGraph.press 0).adjMatrixZMod2_press hc1,
      pressingExampleGraph.adjMatrixZMod2_press hc0, pressingExampleGraph_adjMatrixZMod2_eq]
    fin_cases j <;> decide
  | 4, hi => simp at hi

/-- Every entry in the fifth row (`i = 4`, corresponding to the unpressed fifth vertex) of
`pressingExampleUpper` is `0`. -/
theorem pressingExampleUpper_row_four_eq_zero (j : Fin 5) :
    pressingExampleUpper 4 j = 0 := by
  fin_cases j <;> rfl

end PressingExample

end SimpleGraph

end Papers.arxiv_2202_04012
