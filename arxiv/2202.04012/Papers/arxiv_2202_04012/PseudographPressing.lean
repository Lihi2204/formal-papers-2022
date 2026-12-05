module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Joshua Cooper, Erin Hanna, and Hays Whitlatch, "Positive-Definite Matrices over Finite Fields",
arXiv:2202.04012 (v1), https://arxiv.org/abs/2202.04012. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2202_04012.BicoloredPressing
public import Papers.arxiv_2202_04012.CholeskyPosDef

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Pseudograph Pressing Sequences and Positive-Definite Adjacency Matrices

This module formalizes $F$-pseudographs over a field $F$, their symmetric weighted adjacency
matrices, the Schur-complement vertex-pressing operation, pressing sequences and successful pressing
sequences, compatibility with bicolored graph pressing over $\mathbb{F}_2$, the equivalence between
successful pressing in the standard vertex order and positive-definiteness of the weighted adjacency
matrix over definite fields (via positive unit-triangular $L D L^T$ elimination over arbitrary
fields), and the 3-vertex $\mathbb{F}_3$-pseudograph that has positive vertex weights yet admits no
successful pressing sequence in any vertex order.

## Main declarations

- `SimpleGraph.Pseudograph`, `SimpleGraph.Pseudograph.adjMatrix`,
  `SimpleGraph.Pseudograph.equivSymmMatrix`, `SimpleGraph.Pseudograph.orderedAdjMatrix`,
  `SimpleGraph.Pseudograph.comap`: $F$-pseudographs, their equivalence with symmetric matrices,
  ordered $n \times n$ adjacency matrices, and pullback along vertex maps.
- `SimpleGraph.Pseudograph.press`, `SimpleGraph.Pseudograph.press_weight_self`,
  `SimpleGraph.Pseudograph.press_weight_left`, `SimpleGraph.Pseudograph.press_weight_right`,
  `SimpleGraph.Pseudograph.press_weight_of_zero`: vertex pressing in an $F$-pseudograph and its
  vertex-elimination properties.
- `SimpleGraph.figureOnePseudograph`, `SimpleGraph.figureOnePseudograph_adjMatrix`,
  `SimpleGraph.figureOnePseudograph_press_zero_adjMatrix`: the general 3-vertex $F$-pseudograph
  pressing example and its explicit $3 \times 3$ Schur-complement adjacency matrix.
- `SimpleGraph.BicoloredGraph.toPseudograph`, `SimpleGraph.BicoloredGraph.toPseudograph_press`,
  `SimpleGraph.BicoloredGraph.isPressingSeq_iff_toPseudograph`,
  `SimpleGraph.BicoloredGraph.isSuccessfulPressingSeq_iff_toPseudograph`: embedding bicolored graphs
  into $\mathbb{F}_2$-pseudographs compatibly with vertex pressing and successful pressing
  sequences.
- `SimpleGraph.Pseudograph.IsPressingSeq`, `SimpleGraph.Pseudograph.pressSeq`,
  `SimpleGraph.Pseudograph.IsPressingSeq.nodup`,
  `SimpleGraph.Pseudograph.IsPressingSeq.length_le_card`,
  `SimpleGraph.Pseudograph.IsZeroWeight`, `SimpleGraph.Pseudograph.IsSuccessfulPressingSeq`:
  pressing sequences, non-repetition and finiteness, and successful pressing sequences.
- `SimpleGraph.Pseudograph.isSuccessfulPressingSeq_finRange_iff_exists_ldu`,
  `SimpleGraph.Pseudograph.isSuccessfulPressingSeq_finRange_iff_isFieldPosDef`,
  `SimpleGraph.Pseudograph.isSuccessfulPressingSeq_ofFn_iff_isFieldPosDef`: characterization of
  successful pressing in the standard vertex order via unit-triangular $L D L^T$ factorization over
  any field and via positive-definiteness (`Matrix.IsFieldPosDef`) over any definite field.
- `SimpleGraph.threeVertexZMod3Pseudograph`,
  `SimpleGraph.threeVertexZMod3Pseudograph_diag_isPositive`,
  `SimpleGraph.not_isSuccessfulPressingSeq_threeVertexZMod3Pseudograph`: the 3-vertex
  $\mathbb{F}_3$-pseudograph with vertex weights $1$ and edge weights $2$, which is not successfully
  pressable in any vertex order.

## Source correspondence

Anchored to `main.tex` (`arXiv:2202.04012v1`, Section 5 "Pressing Sequences",
L631–694, and Section 6, L698):
- Definitions 9 & 10 (L634–644): `SimpleGraph.Pseudograph`,
  `SimpleGraph.Pseudograph.adjMatrix`, `SimpleGraph.Pseudograph.equivSymmMatrix`,
  `SimpleGraph.Pseudograph.orderedAdjMatrix`.
- Definition 11 & Figure 1 (L646–678) and Section 1 bridge:
  `SimpleGraph.Pseudograph.press`, `SimpleGraph.Pseudograph.press_weight_self`,
  `SimpleGraph.Pseudograph.press_weight_left`, `SimpleGraph.Pseudograph.press_weight_right`,
  `SimpleGraph.Pseudograph.press_weight_of_zero`, `SimpleGraph.figureOnePseudograph`,
  `SimpleGraph.figureOnePseudograph_adjMatrix`,
  `SimpleGraph.figureOnePseudograph_press_zero_adjMatrix`,
  `SimpleGraph.BicoloredGraph.toPseudograph`, `SimpleGraph.BicoloredGraph.toPseudograph_press`.
- Pressing sequences & Theorem 10 (L680–693):
  `SimpleGraph.Pseudograph.IsPressingSeq`, `SimpleGraph.Pseudograph.pressSeq`,
  `SimpleGraph.Pseudograph.IsPressingSeq.nodup`,
  `SimpleGraph.Pseudograph.IsPressingSeq.length_le_card`,
  `SimpleGraph.Pseudograph.IsZeroWeight`, `SimpleGraph.Pseudograph.IsSuccessfulPressingSeq`,
  `SimpleGraph.BicoloredGraph.isSuccessfulPressingSeq_iff_toPseudograph`,
  `SimpleGraph.Pseudograph.isSuccessfulPressingSeq_finRange_iff_exists_ldu`,
  `SimpleGraph.Pseudograph.isSuccessfulPressingSeq_finRange_iff_isFieldPosDef`,
  `SimpleGraph.Pseudograph.isSuccessfulPressingSeq_ofFn_iff_isFieldPosDef`.
- Section 6, Future Work example (L698):
  `SimpleGraph.threeVertexZMod3Pseudograph`,
  `SimpleGraph.threeVertexZMod3Pseudograph_diag_isPositive`,
  `SimpleGraph.not_isSuccessfulPressingSeq_threeVertexZMod3Pseudograph`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2202_04012

namespace SimpleGraph

/-! ### 1. $F$-pseudographs and weighted adjacency matrices -/

/-- An `F`-pseudograph on vertex type `V` assigns a symmetric weight in `F` to every pair of
vertices, with `weight x x` recording the weight of vertex `x` and `weight x y` recording the weight
of the edge between `x` and `y`. -/
@[ext]
structure Pseudograph (V F : Type*) where
  /-- The symmetric weight function on pairs of vertices. -/
  weight : V → V → F
  /-- Symmetry of edge weights: `weight x y = weight y x` for all `x, y`. -/
  symm : ∀ x y, weight x y = weight y x

namespace Pseudograph

section Basic

variable {V W F : Type*}

/-- Symmetry of the edge-weight function of a pseudograph. -/
theorem weight_comm (G : Pseudograph V F) (x y : V) : G.weight x y = G.weight y x :=
  G.symm x y

/-- The weighted adjacency matrix `Matrix.of G.weight` of a pseudograph `G`. -/
def adjMatrix (G : Pseudograph V F) : Matrix V V F :=
  Matrix.of G.weight

theorem adjMatrix_def (G : Pseudograph V F) : G.adjMatrix = Matrix.of G.weight :=
  rfl

@[simp, grind =]
theorem adjMatrix_apply (G : Pseudograph V F) (x y : V) :
    G.adjMatrix x y = G.weight x y :=
  rfl

/-- The weighted adjacency matrix of any pseudograph is symmetric. -/
theorem adjMatrix_isSymm (G : Pseudograph V F) : G.adjMatrix.IsSymm := by
  ext x y
  exact G.symm y x

/-- Equivalence between `F`-pseudographs on `V` and symmetric `V × V` matrices over `F`. -/
def equivSymmMatrix (V F : Type*) : Pseudograph V F ≃ {A : Matrix V V F // A.IsSymm} where
  toFun G := ⟨G.adjMatrix, G.adjMatrix_isSymm⟩
  invFun A := ⟨fun x y ↦ A.1 x y, fun x y ↦ A.2.apply y x⟩
  left_inv G := by
    ext x y
    rfl
  right_inv A := by
    ext x y
    rfl

@[simp, grind =]
theorem equivSymmMatrix_apply (G : Pseudograph V F) :
    equivSymmMatrix V F G = ⟨G.adjMatrix, G.adjMatrix_isSymm⟩ :=
  rfl

@[simp, grind =]
theorem equivSymmMatrix_symm_apply (A : {A : Matrix V V F // A.IsSymm}) (x y : V) :
    ((equivSymmMatrix V F).symm A).weight x y = A.1 x y :=
  rfl

/-- Pullback of a pseudograph `G` along a vertex map `f : W → V`. -/
def comap (G : Pseudograph V F) (f : W → V) : Pseudograph W F where
  weight x y := G.weight (f x) (f y)
  symm x y := G.symm (f x) (f y)

theorem comap_def (G : Pseudograph V F) (f : W → V) :
    G.comap f = ⟨fun x y ↦ G.weight (f x) (f y), fun x y ↦ G.symm (f x) (f y)⟩ :=
  rfl

@[simp, grind =]
theorem comap_weight (G : Pseudograph V F) (f : W → V) (x y : W) :
    (G.comap f).weight x y = G.weight (f x) (f y) :=
  rfl

/-- The `n × n` weighted adjacency matrix of `G` with respect to an indexed vertex list
`v : Fin n → V`. -/
def orderedAdjMatrix {n : ℕ} (G : Pseudograph V F) (v : Fin n → V) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦ G.weight (v i) (v j)

theorem orderedAdjMatrix_def {n : ℕ} (G : Pseudograph V F) (v : Fin n → V) :
    G.orderedAdjMatrix v = Matrix.of fun i j ↦ G.weight (v i) (v j) :=
  rfl

@[simp, grind =]
theorem orderedAdjMatrix_apply {n : ℕ} (G : Pseudograph V F) (v : Fin n → V) (i j : Fin n) :
    G.orderedAdjMatrix v i j = G.weight (v i) (v j) :=
  rfl

/-- The ordered weighted adjacency matrix of a pseudograph for any vertex indexing is symmetric. -/
theorem orderedAdjMatrix_isSymm {n : ℕ} (G : Pseudograph V F) (v : Fin n → V) :
    (G.orderedAdjMatrix v).IsSymm := by
  ext i j
  exact G.symm (v j) (v i)

/-- For a pseudograph on `Fin n`, the ordered adjacency matrix in the identity order is
`G.adjMatrix`. -/
@[simp]
theorem orderedAdjMatrix_id {n : ℕ} (G : Pseudograph (Fin n) F) :
    G.orderedAdjMatrix id = G.adjMatrix := by
  ext i j
  rfl

/-- The weighted adjacency matrix of the pullback `G.comap v` along `v : Fin n → V` equals the
ordered adjacency matrix `G.orderedAdjMatrix v`. -/
theorem comap_adjMatrix {n : ℕ} (G : Pseudograph V F) (v : Fin n → V) :
    (G.comap v).adjMatrix = G.orderedAdjMatrix v :=
  rfl

end Basic

/-! ### 2. Pressing in an $F$-pseudograph -/

section Press

variable {V W F : Type*} [Field F]

/-- Pressing a vertex `v` in an `F`-pseudograph `G` subtracts
`G.weight x v * G.weight y v / G.weight v v` from every weight `G.weight x y`. -/
def press (G : Pseudograph V F) (v : V) : Pseudograph V F where
  weight x y := G.weight x y - G.weight x v * G.weight y v / G.weight v v
  symm x y := by rw [G.weight_comm x y, mul_comm (G.weight x v) (G.weight y v)]

theorem press_def (G : Pseudograph V F) (v : V) :
    G.press v =
      ⟨fun x y ↦ G.weight x y - G.weight x v * G.weight y v / G.weight v v,
        fun x y ↦ by rw [G.weight_comm x y, mul_comm (G.weight x v) (G.weight y v)]⟩ :=
  rfl

@[simp, grind =]
theorem press_weight_apply (G : Pseudograph V F) (v x y : V) :
    (G.press v).weight x y = G.weight x y - G.weight x v * G.weight y v / G.weight v v :=
  rfl

/-- Pressing a vertex `v` of nonzero self-weight sets its own vertex weight to `0`. -/
theorem press_weight_self {G : Pseudograph V F} {v : V} (hv : G.weight v v ≠ 0) :
    (G.press v).weight v v = 0 := by
  rw [press_weight_apply, mul_div_cancel_right₀ _ hv, sub_self]

/-- Pressing a vertex `v` of nonzero self-weight zeroes every weight `(v, y)` incident to `v`. -/
theorem press_weight_left {G : Pseudograph V F} {v : V} (hv : G.weight v v ≠ 0) (y : V) :
    (G.press v).weight v y = 0 := by
  rw [press_weight_apply, mul_comm (G.weight v v), mul_div_cancel_right₀ _ hv, G.weight_comm v y,
    sub_self]

/-- Pressing a vertex `v` of nonzero self-weight zeroes every weight `(x, v)` incident to `v`. -/
theorem press_weight_right {G : Pseudograph V F} {v : V} (hv : G.weight v v ≠ 0) (x : V) :
    (G.press v).weight x v = 0 := by
  rw [press_weight_apply, mul_div_cancel_right₀ _ hv, sub_self]

/-- Any vertex `v` whose incident weights all vanish retains zero incident weights after pressing
any vertex `u`. -/
theorem press_weight_of_zero {G : Pseudograph V F} {u v : V}
    (hiso : ∀ w, G.weight v w = 0) (w : V) :
    (G.press u).weight v w = 0 := by
  rw [press_weight_apply, hiso w, hiso u, zero_mul, zero_div, sub_zero]

/-- Pressing commutes with pullback along any vertex map `f : W → V`. -/
theorem comap_press (G : Pseudograph V F) (f : W → V) (w : W) :
    (G.comap f).press w = (G.press (f w)).comap f := by
  ext x y
  rfl

end Press

end Pseudograph

/-! ### 3. Three-vertex Schur-complement pressing illustration and `BicoloredGraph` bridge -/

section FigureOneAndBridge

/-- The 3-vertex pseudograph with vertex weights `a, b, c` at `0, 1, 2` and edge weights `x` on
`{0, 1}`, `y` on `{0, 2}`, and `z` on `{1, 2}`. -/
def figureOnePseudograph {F : Type*} (a b c x y z : F) : Pseudograph (Fin 3) F where
  weight i j :=
    match i, j with
    | 0, 0 => a | 0, 1 => x | 0, 2 => y
    | 1, 0 => x | 1, 1 => b | 1, 2 => z
    | 2, 0 => y | 2, 1 => z | 2, 2 => c
  symm i j := by fin_cases i <;> fin_cases j <;> rfl

/-- The weighted adjacency matrix of `figureOnePseudograph a b c x y z` is
`[[a, x, y], [x, b, z], [y, z, c]]`. -/
theorem figureOnePseudograph_adjMatrix {F : Type*} (a b c x y z : F) :
    (figureOnePseudograph a b c x y z).adjMatrix =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => a | 0, 1 => x | 0, 2 => y
        | 1, 0 => x | 1, 1 => b | 1, 2 => z
        | 2, 0 => y | 2, 1 => z | 2, 2 => c := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Pressing vertex `0` of positive weight `a` in `figureOnePseudograph a b c x y z` yields the
`3 × 3` Schur-complement weighted adjacency matrix
`[[0, 0, 0], [0, b - x ^ 2 / a, z - x * y / a], [0, z - x * y / a, c - y ^ 2 / a]]`. -/
theorem figureOnePseudograph_press_zero_adjMatrix {F : Type*} [Field F] {a : F}
    (ha : Field.IsPositive a) (b c x y z : F) :
    ((figureOnePseudograph a b c x y z).press 0).adjMatrix =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0
        | 1, 0 => 0 | 1, 1 => b - x ^ 2 / a | 1, 2 => z - x * y / a
        | 2, 0 => 0 | 2, 1 => z - x * y / a | 2, 2 => c - y ^ 2 / a := by
  have ha0 : a ≠ 0 := ha.ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Pseudograph.adjMatrix_apply, Pseudograph.press_weight_apply, Matrix.of_apply,
      figureOnePseudograph] <;>
    field_simp [ha0] <;>
    ring

namespace BicoloredGraph

/-- Viewing a bicolored graph `G` as a `(ZMod 2)`-pseudograph whose weights are given by its binary
adjacency matrix `G.adjMatrixZMod2`. -/
noncomputable def toPseudograph {V : Type*} (G : BicoloredGraph V) : Pseudograph V (ZMod 2) where
  weight := G.adjMatrixZMod2
  symm x y := G.adjMatrixZMod2_isSymm.apply y x

theorem toPseudograph_def {V : Type*} (G : BicoloredGraph V) :
    G.toPseudograph = ⟨G.adjMatrixZMod2, fun x y ↦ G.adjMatrixZMod2_isSymm.apply y x⟩ :=
  rfl

@[simp, grind =]
theorem toPseudograph_weight {V : Type*} (G : BicoloredGraph V) (x y : V) :
    G.toPseudograph.weight x y = G.adjMatrixZMod2 x y :=
  rfl

@[simp]
theorem toPseudograph_adjMatrix {V : Type*} (G : BicoloredGraph V) :
    G.toPseudograph.adjMatrix = G.adjMatrixZMod2 :=
  rfl

/-- Pressing a blue vertex `v` in a bicolored graph `G` commutes with embedding into
`(ZMod 2)`-pseudographs. -/
theorem toPseudograph_press {V : Type*} (G : BicoloredGraph V) {v : V} (hv : G.color v = .blue) :
    (G.press v).toPseudograph = G.toPseudograph.press v := by
  ext x y
  have hv1 : G.adjMatrixZMod2 v v = 1 := by
    rw [G.adjMatrixZMod2_diag, hv, VertexColor.toZMod2_blue]
  simp only [toPseudograph_weight, Pseudograph.press_weight_apply, hv1, div_one,
    G.adjMatrixZMod2_press hv x y]

end BicoloredGraph

end FigureOneAndBridge

/-! ### 4. Pressing sequences, non-repetition, and main positive-definiteness equivalence -/

namespace Pseudograph

section PressingSeq

variable {V W F : Type*} [Field F]

/-- A list of vertices is a valid pressing sequence for an `F`-pseudograph `G` if each vertex has
positive self-weight in `F` at the step when it is pressed. -/
def IsPressingSeq : Pseudograph V F → List V → Prop
  | _, [] => True
  | G, v :: vs => Field.IsPositive (G.weight v v) ∧ (G.press v).IsPressingSeq vs

@[simp]
theorem isPressingSeq_nil (G : Pseudograph V F) : G.IsPressingSeq [] :=
  trivial

@[simp, grind =]
theorem isPressingSeq_cons (G : Pseudograph V F) (v : V) (vs : List V) :
    G.IsPressingSeq (v :: vs) ↔ Field.IsPositive (G.weight v v) ∧ (G.press v).IsPressingSeq vs :=
  Iff.rfl

/-- Applying a sequence of vertex presses to an `F`-pseudograph from left to right. -/
def pressSeq : Pseudograph V F → List V → Pseudograph V F
  | G, [] => G
  | G, v :: vs => (G.press v).pressSeq vs

@[simp, grind =]
theorem pressSeq_nil (G : Pseudograph V F) : G.pressSeq [] = G :=
  rfl

@[simp, grind =]
theorem pressSeq_cons (G : Pseudograph V F) (v : V) (vs : List V) :
    G.pressSeq (v :: vs) = (G.press v).pressSeq vs :=
  rfl

@[simp]
theorem pressSeq_append (G : Pseudograph V F) (us vs : List V) :
    G.pressSeq (us ++ vs) = (G.pressSeq us).pressSeq vs := by
  induction us generalizing G with
  | nil => rfl
  | cons u us ih => exact ih (G.press u)

/-- Any vertex whose incident weights are all `0` retains zero incident weights throughout any
sequence of presses and cannot appear in any valid pressing sequence. -/
theorem IsPressingSeq.not_mem_and_weight_eq_zero :
    ∀ {G : Pseudograph V F} {vs : List V} {v : V},
      G.IsPressingSeq vs → (∀ w, G.weight v w = 0) →
      v ∉ vs ∧ ∀ w, (G.pressSeq vs).weight v w = 0
  | _, [], _, _, hiso => ⟨List.not_mem_nil, hiso⟩
  | G, u :: us, v, hseq, hiso => by
    rw [isPressingSeq_cons] at hseq
    have hne : u ≠ v := by
      rintro rfl
      rw [hiso u] at hseq
      exact Field.not_isPositive_zero hseq.1
    have hiso' : ∀ w, (G.press u).weight v w = 0 := press_weight_of_zero hiso
    obtain ⟨hmem, hiso''⟩ := IsPressingSeq.not_mem_and_weight_eq_zero hseq.2 hiso'
    exact ⟨List.not_mem_cons_of_ne_of_not_mem hne.symm hmem, hiso''⟩

/-- Every valid pressing sequence of an `F`-pseudograph is duplicate-free, because pressing a
positively weighted vertex sets all of its incident weights (including its self-weight) to `0`,
which persists under all subsequent presses. -/
theorem IsPressingSeq.nodup :
    ∀ {G : Pseudograph V F} {vs : List V}, G.IsPressingSeq vs → vs.Nodup
  | _, [], _ => List.nodup_nil
  | G, v :: vs, h => by
    rw [isPressingSeq_cons] at h
    have hv_not_mem : v ∉ vs :=
      (IsPressingSeq.not_mem_and_weight_eq_zero h.2 (press_weight_left h.1.ne_zero)).1
    exact List.nodup_cons.mpr ⟨hv_not_mem, IsPressingSeq.nodup h.2⟩

/-- Over a finite vertex type `V`, every valid pressing sequence has length at most `Nat.card V`. -/
theorem IsPressingSeq.length_le_card [Finite V] {G : Pseudograph V F} {vs : List V}
    (h : G.IsPressingSeq vs) : vs.length ≤ Nat.card V := by
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact h.nodup.length_le_card

/-- Pulling back along `f : W → V` preserves validity of pressing sequences. -/
theorem comap_isPressingSeq_iff (G : Pseudograph V F) (f : W → V) :
    ∀ ws : List W, (G.comap f).IsPressingSeq ws ↔ G.IsPressingSeq (ws.map f)
  | [] => Iff.rfl
  | w :: ws => by
    simp only [List.map_cons, isPressingSeq_cons, comap_weight, comap_press]
    exact and_congr_right fun _ ↦ comap_isPressingSeq_iff (G.press (f w)) f ws

/-- Pulling back along `f : W → V` commutes with applying any sequence of presses. -/
theorem comap_pressSeq (G : Pseudograph V F) (f : W → V) :
    ∀ ws : List W, (G.comap f).pressSeq ws = (G.pressSeq (ws.map f)).comap f
  | [] => rfl
  | w :: ws => by
    simp only [List.map_cons, pressSeq_cons, comap_press]
    exact comap_pressSeq (G.press (f w)) f ws

end PressingSeq

section SuccessfulPressingSeq

/-- A pseudograph has zero weight if all of its vertex and edge weights equal `0`. -/
def IsZeroWeight {V F : Type*} [Zero F] (G : Pseudograph V F) : Prop :=
  ∀ x y, G.weight x y = 0

theorem isZeroWeight_def {V F : Type*} [Zero F] (G : Pseudograph V F) :
    G.IsZeroWeight = ∀ x y, G.weight x y = 0 :=
  rfl

@[simp, grind =]
theorem isZeroWeight_iff {V F : Type*} [Zero F] (G : Pseudograph V F) :
    G.IsZeroWeight ↔ ∀ x y, G.weight x y = 0 :=
  Iff.rfl

/-- A pseudograph has zero weight if and only if its weighted adjacency matrix is `0`. -/
theorem isZeroWeight_iff_adjMatrix_eq_zero {V F : Type*} [Zero F] (G : Pseudograph V F) :
    G.IsZeroWeight ↔ G.adjMatrix = 0 := by
  rw [isZeroWeight_iff, ← _root_.Matrix.ext_iff]
  rfl

/-- For a surjective vertex map `f : W → V`, `G.comap f` has zero weight if and only if `G` has
zero weight. -/
theorem comap_isZeroWeight_iff_of_surjective {V W F : Type*} [Zero F] (G : Pseudograph V F)
    {f : W → V} (hf : Function.Surjective f) :
    (G.comap f).IsZeroWeight ↔ G.IsZeroWeight := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ h (f x) (f y)⟩
  obtain ⟨x', rfl⟩ := hf x
  obtain ⟨y', rfl⟩ := hf y
  exact h x' y'

/-- A pressing sequence `vs` for an `F`-pseudograph `G` is *successful* if `vs` is a valid pressing
sequence and pressing `vs` leaves all vertex and edge weights equal to `0`. -/
def IsSuccessfulPressingSeq {V F : Type*} [Field F] (G : Pseudograph V F) (vs : List V) : Prop :=
  G.IsPressingSeq vs ∧ (G.pressSeq vs).IsZeroWeight

theorem isSuccessfulPressingSeq_def {V F : Type*} [Field F] (G : Pseudograph V F) (vs : List V) :
    G.IsSuccessfulPressingSeq vs = (G.IsPressingSeq vs ∧ (G.pressSeq vs).IsZeroWeight) :=
  rfl

@[grind =]
theorem isSuccessfulPressingSeq_iff {V F : Type*} [Field F] (G : Pseudograph V F) (vs : List V) :
    G.IsSuccessfulPressingSeq vs ↔ G.IsPressingSeq vs ∧ (G.pressSeq vs).IsZeroWeight :=
  Iff.rfl

end SuccessfulPressingSeq

end Pseudograph

namespace BicoloredGraph

private lemma color_eq_blue_iff_isPositive_toPseudograph_weight {V : Type*} (G : BicoloredGraph V)
    (v : V) :
    G.color v = .blue ↔ Field.IsPositive (G.toPseudograph.weight v v) := by
  rw [toPseudograph_weight, G.adjMatrixZMod2_diag, Field.isPositive_iff_ne_zero_of_charTwo]
  cases G.color v <;> simp

/-- A bicolored graph is edgeless and all-white if and only if its associated `(ZMod 2)`-pseudograph
has zero weight everywhere. -/
theorem isEmptyWhite_iff_toPseudograph_isZeroWeight {V : Type*} (G : BicoloredGraph V) :
    G.IsEmptyWhite ↔ G.toPseudograph.IsZeroWeight := by
  rw [G.isEmptyWhite_iff, Pseudograph.isZeroWeight_iff]
  constructor
  · rintro ⟨hbot, hwhite⟩ x y
    rw [toPseudograph_weight]
    by_cases hxy : x = y
    · subst hxy
      rw [G.adjMatrixZMod2_diag, hwhite x, VertexColor.toZMod2_white]
    · refine G.adjMatrixZMod2_of_ne_not_adj hxy ?_
      rw [hbot]
      exact (_root_.SimpleGraph.bot_adj x y).mp
  · intro hzero
    refine ⟨?_, fun v ↦ ?_⟩
    · ext x y
      simp only [_root_.SimpleGraph.bot_adj, iff_false]
      intro hadj
      have h1 : G.adjMatrixZMod2 x y = 1 := G.adjMatrixZMod2_of_adj hadj
      have h0 : G.adjMatrixZMod2 x y = 0 := hzero x y
      exact zero_ne_one (h0.symm.trans h1)
    · have h0 : (G.color v).toZMod2 = 0 := by
        rw [← G.adjMatrixZMod2_diag]
        exact hzero v v
      cases hc : G.color v
      · rw [hc, VertexColor.toZMod2_blue] at h0
        exact absurd h0 one_ne_zero
      · rfl

/-- A list of vertices is a valid pressing sequence for a bicolored graph `G` if and only if it is
a valid pressing sequence for `G.toPseudograph` over `ZMod 2`. -/
theorem isPressingSeq_iff_toPseudograph {V : Type*} (G : BicoloredGraph V) :
    ∀ vs : List V, G.IsPressingSeq vs ↔ G.toPseudograph.IsPressingSeq vs
  | [] => Iff.rfl
  | v :: vs => by
    rw [isPressingSeq_cons, Pseudograph.isPressingSeq_cons,
      color_eq_blue_iff_isPositive_toPseudograph_weight]
    refine and_congr_right fun hv_pos ↦ ?_
    have hv_blue : G.color v = .blue :=
      (color_eq_blue_iff_isPositive_toPseudograph_weight G v).mpr hv_pos
    rw [(G.press v).isPressingSeq_iff_toPseudograph vs, G.toPseudograph_press hv_blue]

/-- Applying any valid pressing sequence to a bicolored graph commutes with embedding into
`(ZMod 2)`-pseudographs. -/
theorem toPseudograph_pressSeq {V : Type*} :
    ∀ {G : BicoloredGraph V} {vs : List V},
      G.IsPressingSeq vs → (G.pressSeq vs).toPseudograph = G.toPseudograph.pressSeq vs
  | _, [], _ => rfl
  | G, v :: vs, h => by
    rw [isPressingSeq_cons] at h
    rw [pressSeq_cons, Pseudograph.pressSeq_cons, toPseudograph_pressSeq h.2,
      G.toPseudograph_press h.1]

/-- A list of vertices is a successful pressing sequence for a bicolored graph `G` if and only if it
is a successful pressing sequence for `G.toPseudograph` over `ZMod 2`. -/
theorem isSuccessfulPressingSeq_iff_toPseudograph {V : Type*} (G : BicoloredGraph V) (vs : List V) :
    G.IsSuccessfulPressingSeq vs ↔ G.toPseudograph.IsSuccessfulPressingSeq vs := by
  rw [G.isSuccessfulPressingSeq_iff, Pseudograph.isSuccessfulPressingSeq_iff,
    G.isPressingSeq_iff_toPseudograph vs]
  refine and_congr_right fun hseq ↦ ?_
  have hseq' : G.IsPressingSeq vs := (G.isPressingSeq_iff_toPseudograph vs).mpr hseq
  rw [(G.pressSeq vs).isEmptyWhite_iff_toPseudograph_isZeroWeight, toPseudograph_pressSeq hseq']

end BicoloredGraph

namespace Pseudograph

section MainTheorem

private lemma mul_diagonal_mul_transpose_apply {m : ℕ} {F : Type*} [CommSemiring F]
    (L : Matrix (Fin m) (Fin m) F) (d : Fin m → F) (p q : Fin m) :
    (L * _root_.Matrix.diagonal d * Lᵀ) p q = ∑ k : Fin m, L p k * d k * L q k := by
  rw [_root_.Matrix.mul_apply]
  simp only [_root_.Matrix.mul_diagonal, _root_.Matrix.transpose_apply]

private lemma isZeroWeight_succ_iff {n : ℕ} {F : Type*} [Zero F]
    {Q : Pseudograph (Fin (n + 1)) F} (hQ0 : ∀ j : Fin (n + 1), Q.weight 0 j = 0) :
    Q.IsZeroWeight ↔ (Q.comap Fin.succ).IsZeroWeight := by
  refine ⟨fun h i j ↦ h i.succ j.succ, fun h p q ↦ ?_⟩
  refine Fin.cases ?_ (fun i ↦ ?_) p
  · exact hQ0 q
  · refine Fin.cases ?_ (fun j ↦ h i j) q
    rw [Q.weight_comm, hQ0 i.succ]

private lemma isSuccessfulPressingSeq_finRange_succ_iff {n : ℕ} {F : Type*} [Field F]
    (G : Pseudograph (Fin (n + 1)) F) :
    G.IsSuccessfulPressingSeq (List.finRange (n + 1)) ↔
      Field.IsPositive (G.weight 0 0) ∧
        ((G.press 0).comap Fin.succ).IsSuccessfulPressingSeq (List.finRange n) := by
  rw [List.finRange_succ, isSuccessfulPressingSeq_iff, isPressingSeq_cons, pressSeq_cons,
    isSuccessfulPressingSeq_iff, ← comap_isPressingSeq_iff (G.press 0) Fin.succ, ← and_assoc]
  refine and_congr_right fun ⟨h0, hseq⟩ ↦ ?_
  have hseq_map : (G.press 0).IsPressingSeq ((List.finRange n).map Fin.succ) :=
    (comap_isPressingSeq_iff (G.press 0) Fin.succ (List.finRange n)).mp hseq
  have hzero_row :
      ∀ j, ((G.press 0).pressSeq ((List.finRange n).map Fin.succ)).weight 0 j = 0 :=
    (IsPressingSeq.not_mem_and_weight_eq_zero hseq_map (press_weight_left h0.ne_zero)).2
  rw [isZeroWeight_succ_iff hzero_row, ← comap_pressSeq (G.press 0) Fin.succ (List.finRange n)]

private lemma exists_ldu_succ_iff {n : ℕ} {F : Type*} [Field F]
    (G : Pseudograph (Fin (n + 1)) F) :
    (∃ (L : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (d : Fin (n + 1) → F),
      L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ (∀ i, Field.IsPositive (d i)) ∧
        G.adjMatrix = L * _root_.Matrix.diagonal d * Lᵀ) ↔
      Field.IsPositive (G.weight 0 0) ∧
        ∃ (L' : Matrix (Fin n) (Fin n) F) (d' : Fin n → F),
          L'.IsLowerTriangular ∧ (∀ i, L' i i = 1) ∧ (∀ i, Field.IsPositive (d' i)) ∧
            ((G.press 0).comap Fin.succ).adjMatrix = L' * _root_.Matrix.diagonal d' * L'ᵀ := by
  constructor
  · rintro ⟨L, d, hL, hLdiag, hd, hG⟩
    have hL0 : ∀ k : Fin n, L 0 k.succ = 0 := fun k ↦
      hL (OrderDual.toDual_lt_toDual.mpr (Fin.succ_pos k))
    have entry := fun p q ↦
      (congrFun (congrFun hG p) q).trans (mul_diagonal_mul_transpose_apply L d p q)
    have h00 : G.weight 0 0 = d 0 := by
      have e := entry 0 0
      rw [adjMatrix_apply, Fin.sum_univ_succ, hLdiag 0, one_mul, mul_one] at e
      simpa [hL0] using e
    have hi0 : ∀ i : Fin n, G.weight i.succ 0 = L i.succ 0 * d 0 := by
      intro i
      have e := entry i.succ 0
      rw [adjMatrix_apply, Fin.sum_univ_succ, hLdiag 0, mul_one] at e
      simpa [hL0] using e
    have hij : ∀ i j : Fin n,
        G.weight i.succ j.succ =
          L i.succ 0 * d 0 * L j.succ 0 +
            ∑ k : Fin n, L i.succ k.succ * d k.succ * L j.succ k.succ := by
      intro i j
      simpa [adjMatrix_apply, Fin.sum_univ_succ] using entry i.succ j.succ
    have hpos0 : Field.IsPositive (G.weight 0 0) := h00 ▸ hd 0
    have hd0_ne : d 0 ≠ 0 := (hd 0).ne_zero
    let L' : Matrix (Fin n) (Fin n) F := L.submatrix Fin.succ Fin.succ
    let d' : Fin n → F := fun k ↦ d k.succ
    refine ⟨hpos0, L', d', Matrix.IsLowerTriangular.submatrix_of_strictMono hL Fin.strictMono_succ,
      fun i ↦ hLdiag i.succ, fun i ↦ hd i.succ, ?_⟩
    ext i j
    rw [adjMatrix_apply, comap_weight, press_weight_apply,
      mul_diagonal_mul_transpose_apply L' d' i j, hij i j, hi0 i, hi0 j, h00]
    have hcancel : L i.succ 0 * d 0 * (L j.succ 0 * d 0) / d 0 = L i.succ 0 * d 0 * L j.succ 0 := by
      field_simp [hd0_ne]
    rw [hcancel, add_sub_cancel_left]
    rfl
  · rintro ⟨h0, L', d', hL', hL'diag, hd', hH⟩
    have h0_ne : G.weight 0 0 ≠ 0 := h0.ne_zero
    let d : Fin (n + 1) → F := Fin.cases (G.weight 0 0) d'
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
      _root_.Matrix.of (Fin.cases (Fin.cases 1 fun _ ↦ 0) fun i ↦
        Fin.cases (G.weight i.succ 0 / G.weight 0 0) fun j ↦ L' i j)
    have hL_tri : L.IsLowerTriangular := by
      intro p q hpq
      have hlt : p < q := OrderDual.toDual_lt_toDual.mp hpq
      revert hlt
      refine Fin.cases ?_ (fun i ↦ ?_) p <;> refine Fin.cases ?_ (fun j ↦ ?_) q
      · exact fun h ↦ absurd h (lt_irrefl 0)
      · exact fun _ ↦ rfl
      · exact fun h ↦ absurd h (Fin.not_lt_zero i.succ)
      · intro hij
        exact hL' (OrderDual.toDual_lt_toDual.mpr (Fin.succ_lt_succ_iff.mp hij))
    have hL_diag : ∀ p, L p p = 1 := Fin.cases rfl fun i ↦ hL'diag i
    have hd_pos : ∀ p, Field.IsPositive (d p) := Fin.cases h0 fun i ↦ hd' i
    refine ⟨L, d, hL_tri, hL_diag, hd_pos, ?_⟩
    ext p q
    rw [adjMatrix_apply, mul_diagonal_mul_transpose_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i ↦ ?_) p <;> refine Fin.cases ?_ (fun j ↦ ?_) q
    · simp [L, d]
    · simp only [L, d, _root_.Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul,
        Finset.sum_const_zero, add_zero, one_mul]
      rw [mul_div_cancel₀ _ h0_ne, G.weight_comm]
    · simp only [L, d, _root_.Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero,
        Finset.sum_const_zero, add_zero, mul_one]
      exact (div_mul_cancel₀ _ h0_ne).symm
    · simp only [L, d, _root_.Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
      have hH_ij :
          ∑ k : Fin n, L' i k * d' k * L' j k =
            G.weight i.succ j.succ - G.weight i.succ 0 * G.weight j.succ 0 / G.weight 0 0 := by
        have e := (congrFun (congrFun hH i) j).symm
        rwa [adjMatrix_apply, comap_weight, press_weight_apply,
          mul_diagonal_mul_transpose_apply] at e
      rw [hH_ij, div_mul_cancel₀ _ h0_ne, mul_div_assoc, add_sub_cancel]

/-- Over any field `F`, the vertices `0, 1, …, n - 1` of an `F`-pseudograph `G` on `Fin n` in the
standard order `List.finRange n` form a successful pressing sequence if and only if `G.adjMatrix`
admits a unit lower-triangular `L D Lᵀ` factorization with positive diagonal entries. -/
theorem isSuccessfulPressingSeq_finRange_iff_exists_ldu {n : ℕ} {F : Type*} [Field F]
    (G : Pseudograph (Fin n) F) :
    G.IsSuccessfulPressingSeq (List.finRange n) ↔
      ∃ (L : Matrix (Fin n) (Fin n) F) (d : Fin n → F),
        L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ (∀ i, Field.IsPositive (d i)) ∧
          G.adjMatrix = L * _root_.Matrix.diagonal d * Lᵀ := by
  induction n with
  | zero =>
    simp only [List.finRange_zero, isSuccessfulPressingSeq_iff, isPressingSeq_nil, pressSeq_nil,
      isZeroWeight_iff, true_and]
    exact ⟨fun _ ↦ ⟨1, Fin.elim0, _root_.Matrix.blockTriangular_one, fun i ↦ i.elim0,
      fun i ↦ i.elim0, _root_.Matrix.ext fun i ↦ i.elim0⟩, fun _ i ↦ i.elim0⟩
  | succ n ih =>
    rw [isSuccessfulPressingSeq_finRange_succ_iff, exists_ldu_succ_iff,
      ih ((G.press 0).comap Fin.succ)]

/-- Over a definite field `F`, the vertices of an `F`-pseudograph `G` on `Fin n` in the standard
order `List.finRange n` form a successful pressing sequence if and only if `G.adjMatrix` is
positive definite (`Matrix.IsFieldPosDef`). -/
theorem isSuccessfulPressingSeq_finRange_iff_isFieldPosDef {n : ℕ} {F : Type*} [Field F]
    [Field.IsDefinite F] (G : Pseudograph (Fin n) F) :
    G.IsSuccessfulPressingSeq (List.finRange n) ↔ Matrix.IsFieldPosDef G.adjMatrix := by
  rw [isSuccessfulPressingSeq_finRange_iff_exists_ldu]
  constructor
  · rintro ⟨L, d, hL, hLdiag, hd, hG⟩
    exact Matrix.isFieldPosDef_of_ldu G.adjMatrix_isSymm hL hLdiag hL.transpose hLdiag hd hG
  · intro hPD
    obtain ⟨C, hC⟩ := Matrix.hasCholesky_iff _ |>.mp hPD.hasCholesky
    have hC_tri : C.IsLowerTriangular := hC.isLowerTriangular
    have hC_pos : ∀ i, Field.IsPositive (C i i) := hC.diag_isPositive
    have hC_ne : ∀ i, C i i ≠ 0 := fun i ↦ (hC_pos i).ne_zero
    let sInv : Fin n → F := fun i ↦ (C i i)⁻¹
    let L : Matrix (Fin n) (Fin n) F := C * _root_.Matrix.diagonal sInv
    let d : Fin n → F := fun i ↦ C i i ^ 2
    have hL_tri : L.IsLowerTriangular := hC_tri.mul (_root_.Matrix.blockTriangular_diagonal sInv)
    have hL_diag : ∀ i, L i i = 1 := fun i ↦ by
      change (C * _root_.Matrix.diagonal sInv) i i = 1
      rw [_root_.Matrix.mul_apply_diag_of_isLowerTriangular hC_tri
        (_root_.Matrix.blockTriangular_diagonal sInv) i, _root_.Matrix.diagonal_apply_eq]
      exact mul_inv_cancel₀ (hC_ne i)
    have hd_pos : ∀ i, Field.IsPositive (d i) := fun i ↦ Field.isPositive_sq_of_ne_zero (hC_ne i)
    have hmid :
        _root_.Matrix.diagonal sInv * _root_.Matrix.diagonal d *
          (_root_.Matrix.diagonal sInv)ᵀ = 1 := by
      rw [_root_.Matrix.diagonal_transpose, _root_.Matrix.diagonal_mul_diagonal,
        _root_.Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [_root_.Matrix.diagonal_apply_eq, _root_.Matrix.one_apply_eq, sInv, d]
        have hne := hC_ne i
        field_simp [hne]
      · simp [_root_.Matrix.diagonal_apply_ne _ hij, _root_.Matrix.one_apply_ne hij]
    refine ⟨L, d, hL_tri, hL_diag, hd_pos, ?_⟩
    calc
      G.adjMatrix = C * Cᵀ := hC.eq_mul_transpose
      _ = C * 1 * Cᵀ := by rw [_root_.Matrix.mul_one]
      _ = C * (_root_.Matrix.diagonal sInv * _root_.Matrix.diagonal d *
            (_root_.Matrix.diagonal sInv)ᵀ) * Cᵀ := by
        rw [hmid]
      _ = L * _root_.Matrix.diagonal d * Lᵀ := by
        simp only [L, _root_.Matrix.transpose_mul, _root_.Matrix.mul_assoc]

/-- For an `F`-pseudograph `G` over a definite field `F` equipped with a finite vertex enumeration
`e : Fin n ≃ V`, the enumerated vertex list `List.ofFn e` is a successful pressing sequence for `G`
if and only if the ordered adjacency matrix `G.orderedAdjMatrix e` is positive definite. -/
theorem isSuccessfulPressingSeq_ofFn_iff_isFieldPosDef {n : ℕ} {V F : Type*} [Field F]
    [Field.IsDefinite F] (G : Pseudograph V F) (e : Fin n ≃ V) :
    G.IsSuccessfulPressingSeq (List.ofFn e) ↔ Matrix.IsFieldPosDef (G.orderedAdjMatrix e) := by
  rw [List.ofFn_eq_map, ← comap_adjMatrix, ← isSuccessfulPressingSeq_finRange_iff_isFieldPosDef,
    isSuccessfulPressingSeq_iff, isSuccessfulPressingSeq_iff,
    comap_isPressingSeq_iff G e (List.finRange n), comap_pressSeq G e (List.finRange n),
    comap_isZeroWeight_iff_of_surjective _ e.surjective]

end MainTheorem

end Pseudograph

/-! ### 5. Unpressable 3-vertex $\mathbb{F}_3$-pseudograph with positive vertex weights -/

section ZMod3Counterexample

/-- The 3-vertex `(ZMod 3)`-pseudograph with weight `1` at every vertex (diagonal entry) and weight
`2` on every edge between distinct vertices (off-diagonal entry). -/
def threeVertexZMod3Pseudograph : Pseudograph (Fin 3) (ZMod 3) where
  weight i j := if i = j then 1 else 2
  symm i j := by
    by_cases hij : i = j
    · simp [hij]
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]

@[simp, grind =]
theorem threeVertexZMod3Pseudograph_weight_self (v : Fin 3) :
    threeVertexZMod3Pseudograph.weight v v = 1 := by
  simp [threeVertexZMod3Pseudograph]

/-- Every edge between distinct vertices of `threeVertexZMod3Pseudograph` has weight `2` in
`ZMod 3`. -/
theorem threeVertexZMod3Pseudograph_weight_of_ne {u v : Fin 3} (h : u ≠ v) :
    threeVertexZMod3Pseudograph.weight u v = 2 := by
  simp [threeVertexZMod3Pseudograph, h]

/-- Every vertex of `threeVertexZMod3Pseudograph` has positive weight `1` in `ZMod 3`. -/
theorem threeVertexZMod3Pseudograph_diag_isPositive :
    ∀ v : Fin 3, Field.IsPositive (threeVertexZMod3Pseudograph.weight v v) := by
  intro v
  rw [threeVertexZMod3Pseudograph_weight_self]
  exact Field.isPositive_one

private lemma threeVertexZMod3Pseudograph_press_diag_eq_zero (u v : Fin 3) :
    (threeVertexZMod3Pseudograph.press u).weight v v = 0 := by
  by_cases huv : v = u
  · subst huv
    exact Pseudograph.press_weight_self (by simp)
  · simp only [Pseudograph.press_weight_apply, threeVertexZMod3Pseudograph_weight_self,
      threeVertexZMod3Pseudograph_weight_of_ne huv, div_one]
    decide

private lemma threeVertexZMod3Pseudograph_press_edge_eq_one (u : Fin 3) :
    (threeVertexZMod3Pseudograph.press u).weight (u + 1) (u + 2) = 1 := by
  have h12 : u + 1 ≠ u + 2 := by fin_cases u <;> decide
  have h10 : u + 1 ≠ u := by fin_cases u <;> decide
  have h20 : u + 2 ≠ u := by fin_cases u <;> decide
  rw [Pseudograph.press_weight_apply, threeVertexZMod3Pseudograph_weight_self,
    threeVertexZMod3Pseudograph_weight_of_ne h12,
    threeVertexZMod3Pseudograph_weight_of_ne h10,
    threeVertexZMod3Pseudograph_weight_of_ne h20, div_one]
  decide

/-- Although `threeVertexZMod3Pseudograph` is connected and every vertex has positive weight `1` in
`ZMod 3`, it admits no successful pressing sequence in any vertex order: pressing any first vertex
sets all three vertex weights to `0` while leaving weight `1` on the edge between the other two
vertices. -/
theorem not_isSuccessfulPressingSeq_threeVertexZMod3Pseudograph :
    ∀ vs : List (Fin 3), ¬threeVertexZMod3Pseudograph.IsSuccessfulPressingSeq vs
  | [] => fun h ↦ by
    have h0 : threeVertexZMod3Pseudograph.weight 0 0 = 0 := h.2 0 0
    rw [threeVertexZMod3Pseudograph_weight_self] at h0
    exact one_ne_zero h0
  | [u] => fun h ↦ by
    have h0 : (threeVertexZMod3Pseudograph.press u).weight (u + 1) (u + 2) = 0 :=
      h.2 (u + 1) (u + 2)
    rw [threeVertexZMod3Pseudograph_press_edge_eq_one u] at h0
    exact one_ne_zero h0
  | u :: v :: ws => fun h ↦ by
    have hv_pos : Field.IsPositive ((threeVertexZMod3Pseudograph.press u).weight v v) :=
      h.1.2.1
    rw [threeVertexZMod3Pseudograph_press_diag_eq_zero u v] at hv_pos
    exact Field.not_isPositive_zero hv_pos

end ZMod3Counterexample

end SimpleGraph

end Papers.arxiv_2202_04012
