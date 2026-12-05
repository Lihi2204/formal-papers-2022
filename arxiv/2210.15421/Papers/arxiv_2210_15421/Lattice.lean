module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Ulisse Pizzagalli, Rolf Krause,
   "AnyDijkstra, an algorithm to compute shortest paths on images with anytime properties",
   arXiv:2210.15421, https://arxiv.org/abs/2210.15421. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith

/-!
# Four-Connected Lattice, Walk Turns, Lemma 1, and Corollary 1

Core graph-theoretic definitions and structural shortest-path results for
*AnyDijkstra, an algorithm to compute shortest paths on images with anytime properties*
(`arXiv:2210.15421`), built on Mathlib's `SimpleGraph.pathGraph`, `SimpleGraph.boxProd`, and
`CslibFrontier`'s `SimpleGraph.walkLength` / `SimpleGraph.vertexDist`.

## Main definitions

- `Papers.arxiv_2210_15421.latticeGraph`: the 4-connected `H × W` rectangular lattice
  `L₄ = pathGraph H □ pathGraph W` on `Fin H × Fin W`.
- `Papers.arxiv_2210_15421.EdgeDir`, `Papers.arxiv_2210_15421.edgeDir`: orientation
  (vertical vs. horizontal) of an edge in `latticeGraph H W`.
- `Papers.arxiv_2210_15421.IsVerticalWalk`, `Papers.arxiv_2210_15421.IsHorizontalWalk`,
  `Papers.arxiv_2210_15421.IsStraightWalk`: purely vertical, horizontal, and straight walks.
- `Papers.arxiv_2210_15421.colSegmentWalk`, `Papers.arxiv_2210_15421.rowSegmentWalk`,
  `Papers.arxiv_2210_15421.colDist`, `Papers.arxiv_2210_15421.rowDist`: straight column/row
  segment walks and their additive edge-weight sums.
- `Papers.arxiv_2210_15421.walkTurns`: number of orthogonal direction changes (turns) along a
  walk in `latticeGraph H W`.
- `Papers.arxiv_2210_15421.IsShortestWalk`: optimality predicate
  `SimpleGraph.walkLength w p = SimpleGraph.vertexDist G w s t`.
- `Papers.arxiv_2210_15421.imageEdgeWeight`, `Papers.arxiv_2210_15421.twoMatrixWeight`,
  `Papers.arxiv_2210_15421.transposeCoord`, `Papers.arxiv_2210_15421.colMajorEquiv`:
  image brightness-difference weights, two-matrix `(H-1) × W` and `H × (W-1)` storage,
  lattice transposition, and column-major linear indexing.

## Main results

- `Papers.arxiv_2210_15421.lemma_1_subpath_of_shortest` (Lemma 1, `paper.md:107`): every
  sub-walk of a shortest walk on a nonnegative-weighted graph is a shortest walk.
- `Papers.arxiv_2210_15421.corollary_1_straight_subpath_of_shortest` (Corollary 1,
  `paper.md:111`): every purely vertical or purely horizontal sub-walk of a shortest walk on `L₄`
  is a shortest walk whose weight equals `colDist` or `rowDist`.
- `Papers.arxiv_2210_15421.corollary_1_shortest_path_decomposition` (Corollary 1,
  `paper.md:112`): every walk on `L₄` decomposes into alternating maximal straight segments, and
  for a shortest walk each segment is itself a shortest walk on `L₄`.
-/

public section

namespace Papers.arxiv_2210_15421

open SimpleGraph

/-! ### 1. The 4-connected lattice `L₄` and edge orientations -/

/-- The 4-connected rectangular lattice `L₄` of height `H` and width `W`, defined canonically
as the Cartesian (box) product `pathGraph H □ pathGraph W` on `Fin H × Fin W`. -/
@[expose] def latticeGraph (H W : ℕ) : SimpleGraph (Fin H × Fin W) :=
  SimpleGraph.pathGraph H □ SimpleGraph.pathGraph W

/-- Decidable adjacency on `latticeGraph H W`. -/
instance instDecidableRelLatticeGraphAdj (H W : ℕ) :
    DecidableRel (latticeGraph H W).Adj := by
  intro x y
  unfold latticeGraph
  rw [SimpleGraph.boxProd_adj]
  infer_instance

/-- Characterization of adjacency in `latticeGraph H W`: either adjacent rows in the same
column (vertical edge) or adjacent columns in the same row (horizontal edge). -/
theorem latticeGraph_adj_iff {H W : ℕ} {u v : Fin H × Fin W} :
    (latticeGraph H W).Adj u v ↔
      ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
      ((u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) ∧ u.1 = v.1) := by
  simp only [latticeGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]

/-- A nonempty rectangular lattice `L₄` (`H ≠ 0` and `W ≠ 0`) is connected. -/
theorem latticeGraph_connected {H W : ℕ} (hH : H ≠ 0) (hW : W ≠ 0) :
    (latticeGraph H W).Connected :=
  SimpleGraph.Connected.boxProd
    (SimpleGraph.connected_pathGraph.mpr hH)
    (SimpleGraph.connected_pathGraph.mpr hW)

/-- Every two vertices in `latticeGraph H W` are reachable from one another. -/
theorem latticeGraph_reachable {H W : ℕ} (u v : Fin H × Fin W) :
    (latticeGraph H W).Reachable u v :=
  (latticeGraph_connected (Fin.pos u.1).ne' (Fin.pos u.2).ne') u v

/-- Two adjacent lattice vertices share either their column or their row, and never both. -/
theorem latticeGraph_adj_not_both {H W : ℕ} {u v : Fin H × Fin W}
    (h : (latticeGraph H W).Adj u v) :
    ¬ (u.1 = v.1 ∧ u.2 = v.2) := by
  intro ⟨h1, h2⟩
  exact h.ne (Prod.ext h1 h2)

/-- Coordinate transposition `(i, j) ↦ (j, i)` between `H × W` and `W × H` lattices. -/
@[expose] def transposeCoord (H W : ℕ) : Fin H × Fin W ≃ Fin W × Fin H :=
  Equiv.prodComm (Fin H) (Fin W)

theorem transposeCoord_apply {H W : ℕ} (u : Fin H × Fin W) :
    transposeCoord H W u = (u.2, u.1) := rfl

/-- Lattice transposition is a graph isomorphism `L₄(H, W) ≃g L₄(W, H)`. -/
@[expose] def transposeLatticeIso (H W : ℕ) :
    latticeGraph H W ≃g latticeGraph W H :=
  SimpleGraph.boxProdComm (SimpleGraph.pathGraph H) (SimpleGraph.pathGraph W)

@[simp]
theorem transposeLatticeIso_apply {H W : ℕ} (u : Fin H × Fin W) :
    transposeLatticeIso H W u = (u.2, u.1) := rfl

/-- Column-major linear vertex index `S = j * H + i` (0-indexed form of `paper.md:43`). -/
@[expose] def colMajorEquiv (H W : ℕ) : Fin H × Fin W ≃ Fin (H * W) :=
  ((Equiv.prodComm (Fin H) (Fin W)).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm W H))

theorem colMajorEquiv_val {H W : ℕ} (u : Fin H × Fin W) :
    (colMajorEquiv H W u).val = u.2.val * H + u.1.val := by
  simp [colMajorEquiv, Nat.add_comm, Nat.mul_comm]

/-- Orientation of an edge in the 4-connected lattice `L₄`. -/
inductive EdgeDir : Type
  /-- Vertical edge connecting adjacent rows within a single column. -/
  | vertical
  /-- Horizontal edge connecting adjacent columns within a single row. -/
  | horizontal
  deriving DecidableEq, Repr

/-- The opposite edge orientation. -/
@[expose] def EdgeDir.flip : EdgeDir → EdgeDir
  | .vertical => .horizontal
  | .horizontal => .vertical

@[simp]
theorem EdgeDir.flip_vertical : EdgeDir.flip .vertical = .horizontal := rfl

@[simp]
theorem EdgeDir.flip_horizontal : EdgeDir.flip .horizontal = .vertical := rfl

@[simp]
theorem EdgeDir.flip_flip (d : EdgeDir) : d.flip.flip = d := by
  cases d <;> rfl

/-- Orientation of an adjacent pair `(u, v)` in `latticeGraph H W`. -/
@[expose] def edgeDir {H W : ℕ} {u v : Fin H × Fin W} (_h : (latticeGraph H W).Adj u v) :
    EdgeDir :=
  if u.2 = v.2 then .vertical else .horizontal

theorem edgeDir_eq_vertical_iff {H W : ℕ} {u v : Fin H × Fin W}
    (h : (latticeGraph H W).Adj u v) :
    edgeDir h = .vertical ↔ u.2 = v.2 := by
  unfold edgeDir
  split_ifs with hc <;> simp [hc]

theorem edgeDir_eq_horizontal_iff {H W : ℕ} {u v : Fin H × Fin W}
    (h : (latticeGraph H W).Adj u v) :
    edgeDir h = .horizontal ↔ u.1 = v.1 := by
  unfold edgeDir
  split_ifs with hc
  · constructor
    · intro hcontr; cases hcontr
    · intro hr; exact absurd ⟨hr, hc⟩ (latticeGraph_adj_not_both h)
  · constructor
    · intro _
      rcases latticeGraph_adj_iff.mp h with ⟨_, hcol⟩ | ⟨_, hrow⟩
      · exact absurd hcol hc
      · exact hrow
    · intro _; rfl

theorem edgeDir_symm {H W : ℕ} {u v : Fin H × Fin W} (h : (latticeGraph H W).Adj u v) :
    edgeDir h.symm = edgeDir h := by
  unfold edgeDir
  by_cases hc : u.2 = v.2
  · simp only [hc, ↓reduceIte]
  · have hc' : v.2 ≠ u.2 := Ne.symm hc
    simp only [hc, hc', ↓reduceIte]

/-! ### 2. Edge weight representations (generic, image-gradient, two-matrix, transposed) -/

/-- Nonnegativity of edge weights on all edges of a simple graph `G`. -/
@[expose] def IsNonnegWeight {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) : Prop :=
  ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)

/-- Transposed edge weight function on `latticeGraph W H`. -/
@[expose] def transposeWeight {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ) :
    Sym2 (Fin W × Fin H) → ℝ :=
  fun e ↦ w (Sym2.map (transposeCoord W H) e)

@[simp]
theorem transposeWeight_apply {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (u v : Fin W × Fin H) :
    transposeWeight w s(u, v) = w s((u.2, u.1), (v.2, v.1)) := rfl

theorem isNonnegWeight_transpose {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) :
    IsNonnegWeight (latticeGraph W H) (transposeWeight w) := by
  intro a b hab
  have h' : (latticeGraph H W).Adj (a.2, a.1) (b.2, b.1) := by
    rw [latticeGraph_adj_iff] at hab ⊢
    exact hab.symm
  exact hw h'

/-- Image brightness-difference edge weight `w(a, b) = |I(a) - I(b)|` for an image
`I : Fin H × Fin W → ℝ` (`paper.md:67-68`). -/
@[expose] def imageEdgeWeight {H W : ℕ} (I : Fin H × Fin W → ℝ) :
    Sym2 (Fin H × Fin W) → ℝ :=
  Sym2.lift ⟨fun u v ↦ |I u - I v|, fun u v ↦ abs_sub_comm (I u) (I v)⟩

@[simp]
theorem imageEdgeWeight_apply {H W : ℕ} (I : Fin H × Fin W → ℝ)
    (u v : Fin H × Fin W) :
    imageEdgeWeight I s(u, v) = |I u - I v| := rfl

theorem isNonnegWeight_imageEdgeWeight {H W : ℕ} (I : Fin H × Fin W → ℝ) :
    IsNonnegWeight (latticeGraph H W) (imageEdgeWeight I) :=
  fun a b _ ↦ abs_nonneg (I a - I b)

/-- Edge weights on `L₄(H, W)` stored as two matrices: vertical edge costs `vW` of size
`(H - 1) × W` and horizontal edge costs `hW` of size `H × (W - 1)` (`paper.md:33`). -/
def twoMatrixWeight {H W : ℕ}
    (vW : Fin (H - 1) → Fin W → ℝ) (hW : Fin H → Fin (W - 1) → ℝ) :
    Sym2 (Fin H × Fin W) → ℝ :=
  Sym2.lift ⟨fun u v ↦
    if _ : u.2 = v.2 then
      if hv : min u.1.val v.1.val < H - 1 then vW ⟨min u.1.val v.1.val, hv⟩ u.2 else 0
    else if _ : u.1 = v.1 then
      if hh : min u.2.val v.2.val < W - 1 then hW u.1 ⟨min u.2.val v.2.val, hh⟩ else 0
    else 0, by
    intro u v
    dsimp only
    by_cases hcol : u.2 = v.2
    · simp only [hcol, ↓reduceDIte, min_comm]
    · have hcol' : v.2 ≠ u.2 := Ne.symm hcol
      simp only [hcol, hcol', ↓reduceDIte]
      by_cases hrow : u.1 = v.1
      · simp only [hrow, ↓reduceDIte, min_comm]
      · have hrow' : v.1 ≠ u.1 := Ne.symm hrow
        simp only [hrow, hrow', ↓reduceDIte]⟩

theorem twoMatrixWeight_vertical {H W : ℕ}
    (vW : Fin (H - 1) → Fin W → ℝ) (hW : Fin H → Fin (W - 1) → ℝ)
    (i : Fin (H - 1)) (j : Fin W) :
    twoMatrixWeight vW hW
      s((⟨i.val, by omega⟩, j), (⟨i.val + 1, by omega⟩, j)) = vW i j := by
  have hmin : min i.val (i.val + 1) = i.val := Nat.min_eq_left (Nat.le_succ _)
  unfold twoMatrixWeight
  simp only [Sym2.lift_mk, ↓reduceDIte, hmin, Fin.is_lt, Fin.eta]

theorem twoMatrixWeight_horizontal {H W : ℕ}
    (vW : Fin (H - 1) → Fin W → ℝ) (hW : Fin H → Fin (W - 1) → ℝ)
    (i : Fin H) (j : Fin (W - 1)) :
    twoMatrixWeight vW hW
      s((i, ⟨j.val, by omega⟩), (i, ⟨j.val + 1, by omega⟩)) = hW i j := by
  have hne : (⟨j.val, by omega⟩ : Fin W) ≠ ⟨j.val + 1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  have hmin : min j.val (j.val + 1) = j.val := Nat.min_eq_left (Nat.le_succ _)
  unfold twoMatrixWeight
  simp only [Sym2.lift_mk, hne, ↓reduceDIte, hmin, Fin.is_lt, Fin.eta]

theorem isNonnegWeight_twoMatrixWeight {H W : ℕ}
    {vW : Fin (H - 1) → Fin W → ℝ} {hW : Fin H → Fin (W - 1) → ℝ}
    (hv : ∀ i j, 0 ≤ vW i j) (hh : ∀ i j, 0 ≤ hW i j) :
    IsNonnegWeight (latticeGraph H W) (twoMatrixWeight vW hW) := by
  intro a b _
  unfold twoMatrixWeight
  simp only [Sym2.lift_mk]
  split_ifs
  · exact hv _ _
  · exact le_rfl
  · exact hh _ _
  · exact le_rfl
  · exact le_rfl

/-! ### 3. Straight walks, column/row segments, and additive segment distances -/

/-- A walk in `latticeGraph H W` is purely vertical if every edge is vertical (constant column). -/
@[expose] def IsVerticalWalk {H W : ℕ} : {u v : Fin H × Fin W} → (latticeGraph H W).Walk u v → Prop
  | _, _, .nil => True
  | _, _, .cons h p => edgeDir h = .vertical ∧ IsVerticalWalk p

/-- A walk in `latticeGraph H W` is purely horizontal if every edge is horizontal (constant row). -/
@[expose] def IsHorizontalWalk {H W : ℕ} :
    {u v : Fin H × Fin W} → (latticeGraph H W).Walk u v → Prop
  | _, _, .nil => True
  | _, _, .cons h p => edgeDir h = .horizontal ∧ IsHorizontalWalk p

/-- A walk in `latticeGraph H W` is straight if it is purely vertical or purely horizontal. -/
@[expose] def IsStraightWalk {H W : ℕ} {u v : Fin H × Fin W}
    (p : (latticeGraph H W).Walk u v) : Prop :=
  IsVerticalWalk p ∨ IsHorizontalWalk p

theorem IsVerticalWalk.col_eq {H W : ℕ} {u v : Fin H × Fin W}
    {p : (latticeGraph H W).Walk u v} (hp : IsVerticalWalk p) : u.2 = v.2 := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    exact ((edgeDir_eq_vertical_iff h).mp hp.1).trans (ih hp.2)

theorem IsHorizontalWalk.row_eq {H W : ℕ} {u v : Fin H × Fin W}
    {p : (latticeGraph H W).Walk u v} (hp : IsHorizontalWalk p) : u.1 = v.1 := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    exact ((edgeDir_eq_horizontal_iff h).mp hp.1).trans (ih hp.2)

theorem IsVerticalWalk.append {H W : ℕ} {u v x : Fin H × Fin W}
    {p : (latticeGraph H W).Walk u v} {q : (latticeGraph H W).Walk v x}
    (hp : IsVerticalWalk p) (hq : IsVerticalWalk q) : IsVerticalWalk (p.append q) := by
  induction p with
  | nil => exact hq
  | cons h r ih => exact ⟨hp.1, ih hp.2 hq⟩

theorem IsHorizontalWalk.append {H W : ℕ} {u v x : Fin H × Fin W}
    {p : (latticeGraph H W).Walk u v} {q : (latticeGraph H W).Walk v x}
    (hp : IsHorizontalWalk p) (hq : IsHorizontalWalk q) : IsHorizontalWalk (p.append q) := by
  induction p with
  | nil => exact hq
  | cons h r ih => exact ⟨hp.1, ih hp.2 hq⟩

/-- Helper constructing the downward monotone vertical walk in column `j` from row `a` to
row `a + k`. -/
private def colDownWalkAux {H W : ℕ} (j : Fin W) :
    (a k : ℕ) → (hak : a + k < H) →
      (latticeGraph H W).Walk (⟨a, by omega⟩, j) (⟨a + k, hak⟩, j)
  | _, 0, _ => .nil
  | a, k + 1, hak =>
    have hadj : (latticeGraph H W).Adj (⟨a, by omega⟩, j) (⟨a + 1, by omega⟩, j) := by
      rw [latticeGraph_adj_iff]
      exact Or.inl ⟨Or.inl rfl, rfl⟩
    .cons hadj ((colDownWalkAux (H := H) j (a + 1) k (by omega)).copy rfl
      (Prod.ext (Fin.ext (by dsimp only; omega)) rfl))

private theorem isVerticalWalk_colDownWalkAux {H W : ℕ} (j : Fin W) :
    ∀ (a k : ℕ) (hak : a + k < H), IsVerticalWalk (colDownWalkAux (H := H) j a k hak)
  | _, 0, _ => trivial
  | a, k + 1, hak => by
    unfold colDownWalkAux
    refine ⟨?_, ?_⟩
    · rw [edgeDir_eq_vertical_iff]
    · have ih := isVerticalWalk_colDownWalkAux (H := H) j (a + 1) k (by omega)
      have heq : ∀ {u v u' v' : Fin H × Fin W} (p : (latticeGraph H W).Walk u v)
          (hu : u = u') (hv : v = v'), IsVerticalWalk p → IsVerticalWalk (p.copy hu hv) := by
        intro u v u' v' p hu hv hp; subst hu; subst hv; exact hp
      exact heq _ _ _ ih

private theorem isVerticalWalk_reverse {H W : ℕ} {u v : Fin H × Fin W}
    {p : (latticeGraph H W).Walk u v} (hp : IsVerticalWalk p) :
    IsVerticalWalk p.reverse := by
  induction p with
  | nil => trivial
  | cons h q ih =>
    rw [Walk.reverse_cons]
    refine IsVerticalWalk.append (ih hp.2) ?_
    exact ⟨by rw [edgeDir_symm]; exact hp.1, trivial⟩

private theorem isHorizontalWalk_reverse {H W : ℕ} {u v : Fin H × Fin W}
    {p : (latticeGraph H W).Walk u v} (hp : IsHorizontalWalk p) :
    IsHorizontalWalk p.reverse := by
  induction p with
  | nil => trivial
  | cons h q ih =>
    rw [Walk.reverse_cons]
    refine IsHorizontalWalk.append (ih hp.2) ?_
    exact ⟨by rw [edgeDir_symm]; exact hp.1, trivial⟩

/-- The canonical simple straight vertical walk in column `j` from row `i₁` to row `i₂`. -/
def colSegmentWalk {H W : ℕ} (j : Fin W) (i₁ i₂ : Fin H) :
    (latticeGraph H W).Walk (i₁, j) (i₂, j) :=
  if h : i₁.val ≤ i₂.val then
    (colDownWalkAux (H := H) j i₁.val (i₂.val - i₁.val) (by omega)).copy
      (Prod.ext (Fin.ext rfl) rfl)
      (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
  else
    ((colDownWalkAux (H := H) j i₂.val (i₁.val - i₂.val) (by omega)).copy
      (u' := (i₂, j)) (v' := (i₁, j))
      (Prod.ext (Fin.ext rfl) rfl)
      (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)).reverse

theorem isVerticalWalk_colSegmentWalk {H W : ℕ} (j : Fin W) (i₁ i₂ : Fin H) :
    IsVerticalWalk (colSegmentWalk j i₁ i₂) := by
  unfold colSegmentWalk
  have hcopy : ∀ {u v u' v' : Fin H × Fin W} (p : (latticeGraph H W).Walk u v)
      (hu : u = u') (hv : v = v'), IsVerticalWalk p → IsVerticalWalk (p.copy hu hv) := by
    intro u v u' v' p hu hv hp; subst hu; subst hv; exact hp
  by_cases h : i₁.val ≤ i₂.val
  · simp only [h, ↓reduceDIte]
    exact hcopy _ _ _ (isVerticalWalk_colDownWalkAux j _ _ _)
  · simp only [h, ↓reduceDIte]
    exact isVerticalWalk_reverse (hcopy _ _ _ (isVerticalWalk_colDownWalkAux j _ _ _))

/-- Helper constructing the rightward monotone horizontal walk in row `i` from column `a` to
column `a + k`. -/
private def rowRightWalkAux {H W : ℕ} (i : Fin H) :
    (a k : ℕ) → (hak : a + k < W) →
      (latticeGraph H W).Walk (i, ⟨a, by omega⟩) (i, ⟨a + k, hak⟩)
  | _, 0, _ => .nil
  | a, k + 1, hak =>
    have hadj : (latticeGraph H W).Adj (i, ⟨a, by omega⟩) (i, ⟨a + 1, by omega⟩) := by
      rw [latticeGraph_adj_iff]
      exact Or.inr ⟨Or.inl rfl, rfl⟩
    .cons hadj ((rowRightWalkAux (W := W) i (a + 1) k (by omega)).copy rfl
      (Prod.ext rfl (Fin.ext (by dsimp only; omega))))

private theorem isHorizontalWalk_rowRightWalkAux {H W : ℕ} (i : Fin H) :
    ∀ (a k : ℕ) (hak : a + k < W), IsHorizontalWalk (rowRightWalkAux (W := W) i a k hak)
  | _, 0, _ => trivial
  | a, k + 1, hak => by
    unfold rowRightWalkAux
    refine ⟨?_, ?_⟩
    · rw [edgeDir_eq_horizontal_iff]
    · have ih := isHorizontalWalk_rowRightWalkAux (W := W) i (a + 1) k (by omega)
      have heq : ∀ {u v u' v' : Fin H × Fin W} (p : (latticeGraph H W).Walk u v)
          (hu : u = u') (hv : v = v'), IsHorizontalWalk p → IsHorizontalWalk (p.copy hu hv) := by
        intro u v u' v' p hu hv hp; subst hu; subst hv; exact hp
      exact heq _ _ _ ih

/-- The canonical simple straight horizontal walk in row `i` from column `j₁` to column `j₂`. -/
def rowSegmentWalk {H W : ℕ} (i : Fin H) (j₁ j₂ : Fin W) :
    (latticeGraph H W).Walk (i, j₁) (i, j₂) :=
  if h : j₁.val ≤ j₂.val then
    (rowRightWalkAux (W := W) i j₁.val (j₂.val - j₁.val) (by omega)).copy
      (Prod.ext rfl (Fin.ext rfl))
      (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
  else
    ((rowRightWalkAux (W := W) i j₂.val (j₁.val - j₂.val) (by omega)).copy
      (u' := (i, j₂)) (v' := (i, j₁))
      (Prod.ext rfl (Fin.ext rfl))
      (Prod.ext rfl (Fin.ext (by dsimp only; omega)))).reverse

theorem isHorizontalWalk_rowSegmentWalk {H W : ℕ} (i : Fin H) (j₁ j₂ : Fin W) :
    IsHorizontalWalk (rowSegmentWalk i j₁ j₂) := by
  unfold rowSegmentWalk
  have hcopy : ∀ {u v u' v' : Fin H × Fin W} (p : (latticeGraph H W).Walk u v)
      (hu : u = u') (hv : v = v'), IsHorizontalWalk p → IsHorizontalWalk (p.copy hu hv) := by
    intro u v u' v' p hu hv hp; subst hu; subst hv; exact hp
  by_cases h : j₁.val ≤ j₂.val
  · simp only [h, ↓reduceDIte]
    exact hcopy _ _ _ (isHorizontalWalk_rowRightWalkAux i _ _ _)
  · simp only [h, ↓reduceDIte]
    exact isHorizontalWalk_reverse (hcopy _ _ _ (isHorizontalWalk_rowRightWalkAux i _ _ _))

/-- Additive cost along the vertical segment in column `j` from row `i₁` to row `i₂`
(`w_{uv} + ... + w_{wx}` in `paper.md:54`). -/
def colDist {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ) (j : Fin W) (i₁ i₂ : Fin H) : ℝ :=
  SimpleGraph.walkLength w (colSegmentWalk j i₁ i₂)

/-- Additive cost along the horizontal segment in row `i` from column `j₁` to column `j₂`. -/
def rowDist {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ) (i : Fin H) (j₁ j₂ : Fin W) : ℝ :=
  SimpleGraph.walkLength w (rowSegmentWalk i j₁ j₂)

private theorem walkLength_copy {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    SimpleGraph.walkLength w (p.copy hu hv) = SimpleGraph.walkLength w p := by
  subst hu; subst hv; rfl

private theorem walkLength_colDownWalkAux_eq_sum {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (j : Fin W) :
    ∀ (a k : ℕ) (hak : a + k < H),
      SimpleGraph.walkLength w (colDownWalkAux j a k hak) =
        ∑ r : Fin k,
          w s((⟨a + r.val, by omega⟩, j), (⟨a + r.val + 1, by omega⟩, j))
  | _, 0, _ => by simp [colDownWalkAux]
  | a, k + 1, hak => by
    unfold colDownWalkAux
    rw [SimpleGraph.walkLength_cons, walkLength_copy,
      walkLength_colDownWalkAux_eq_sum w j (a + 1) k (by omega), Fin.sum_univ_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    have h1 : a + 1 + r.val = a + r.succ.val := by simp [Fin.val_succ]; omega
    simp only [h1]

private theorem walkLength_rowRightWalkAux_eq_sum {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (i : Fin H) :
    ∀ (a k : ℕ) (hak : a + k < W),
      SimpleGraph.walkLength w (rowRightWalkAux i a k hak) =
        ∑ r : Fin k,
          w s((i, ⟨a + r.val, by omega⟩), (i, ⟨a + r.val + 1, by omega⟩))
  | _, 0, _ => by simp [rowRightWalkAux]
  | a, k + 1, hak => by
    unfold rowRightWalkAux
    rw [SimpleGraph.walkLength_cons, walkLength_copy,
      walkLength_rowRightWalkAux_eq_sum w i (a + 1) k (by omega), Fin.sum_univ_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    have h1 : a + 1 + r.val = a + r.succ.val := by simp [Fin.val_succ]; omega
    simp only [h1]

/-- Closed-form sum formula for `colDist` when `i₁ ≤ i₂`. -/
theorem colDist_eq_sum_of_le {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (j : Fin W) {i₁ i₂ : Fin H} (h : i₁.val ≤ i₂.val) :
    colDist w j i₁ i₂ =
      ∑ r : Fin (i₂.val - i₁.val),
        w s((⟨i₁.val + r.val, by omega⟩, j), (⟨i₁.val + r.val + 1, by omega⟩, j)) := by
  unfold colDist colSegmentWalk
  simp only [h, ↓reduceDIte]
  rw [walkLength_copy, walkLength_colDownWalkAux_eq_sum]

/-- Closed-form sum formula for `rowDist` when `j₁ ≤ j₂`. -/
theorem rowDist_eq_sum_of_le {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (i : Fin H) {j₁ j₂ : Fin W} (h : j₁.val ≤ j₂.val) :
    rowDist w i j₁ j₂ =
      ∑ r : Fin (j₂.val - j₁.val),
        w s((i, ⟨j₁.val + r.val, by omega⟩), (i, ⟨j₁.val + r.val + 1, by omega⟩)) := by
  unfold rowDist rowSegmentWalk
  simp only [h, ↓reduceDIte]
  rw [walkLength_copy, walkLength_rowRightWalkAux_eq_sum]

@[simp]
theorem colDist_self {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ) (j : Fin W) (i : Fin H) :
    colDist w j i i = 0 := by
  rw [colDist_eq_sum_of_le w j le_rfl]
  simp

@[simp]
theorem rowDist_self {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ) (i : Fin H) (j : Fin W) :
    rowDist w i j j = 0 := by
  rw [rowDist_eq_sum_of_le w i le_rfl]
  simp

theorem colDist_comm {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ) (j : Fin W) (i₁ i₂ : Fin H) :
    colDist w j i₁ i₂ = colDist w j i₂ i₁ := by
  by_cases h12 : i₁.val ≤ i₂.val
  · by_cases h21 : i₂.val ≤ i₁.val
    · have : i₁ = i₂ := Fin.ext (le_antisymm h12 h21)
      subst this; rfl
    · unfold colDist colSegmentWalk
      simp only [h12, h21, ↓reduceDIte, SimpleGraph.walkLength_reverse]
  · have h21 : i₂.val ≤ i₁.val := by omega
    unfold colDist colSegmentWalk
    simp only [h12, h21, ↓reduceDIte, SimpleGraph.walkLength_reverse]

theorem rowDist_comm {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ) (i : Fin H) (j₁ j₂ : Fin W) :
    rowDist w i j₁ j₂ = rowDist w i j₂ j₁ := by
  by_cases h12 : j₁.val ≤ j₂.val
  · by_cases h21 : j₂.val ≤ j₁.val
    · have : j₁ = j₂ := Fin.ext (le_antisymm h12 h21)
      subst this; rfl
    · unfold rowDist rowSegmentWalk
      simp only [h12, h21, ↓reduceDIte, SimpleGraph.walkLength_reverse]
  · have h21 : j₂.val ≤ j₁.val := by omega
    unfold rowDist rowSegmentWalk
    simp only [h12, h21, ↓reduceDIte, SimpleGraph.walkLength_reverse]

theorem colDist_nonneg {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (j : Fin W) (i₁ i₂ : Fin H) :
    0 ≤ colDist w j i₁ i₂ :=
  SimpleGraph.walkLength_nonneg w hw (colSegmentWalk j i₁ i₂)

theorem rowDist_nonneg {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (i : Fin H) (j₁ j₂ : Fin W) :
    0 ≤ rowDist w i j₁ j₂ :=
  SimpleGraph.walkLength_nonneg w hw (rowSegmentWalk i j₁ j₂)

theorem vertexDist_le_colDist {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (j : Fin W) (i₁ i₂ : Fin H) :
    SimpleGraph.vertexDist (latticeGraph H W) w (i₁, j) (i₂, j) ≤ colDist w j i₁ i₂ :=
  SimpleGraph.vertexDist_le hw (colSegmentWalk j i₁ i₂)

theorem vertexDist_le_rowDist {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (i : Fin H) (j₁ j₂ : Fin W) :
    SimpleGraph.vertexDist (latticeGraph H W) w (i, j₁) (i, j₂) ≤ rowDist w i j₁ j₂ :=
  SimpleGraph.vertexDist_le hw (rowSegmentWalk i j₁ j₂)

/-- Transpose duality between `rowDist` on `L₄(H, W)` and `colDist` on `L₄(W, H)`. -/
theorem rowDist_eq_colDist_transpose {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (i : Fin H) (j₁ j₂ : Fin W) :
    rowDist w i j₁ j₂ = colDist (transposeWeight w) i j₁ j₂ := by
  by_cases h : j₁.val ≤ j₂.val
  · rw [rowDist_eq_sum_of_le w i h, colDist_eq_sum_of_le (transposeWeight w) i h]
    rfl
  · rw [rowDist_comm, colDist_comm]
    have h' : j₂.val ≤ j₁.val := by omega
    rw [rowDist_eq_sum_of_le w i h', colDist_eq_sum_of_le (transposeWeight w) i h']
    rfl

/-- Additivity of `colDist` for ordered rows `i₁ ≤ i₂ ≤ i₃`. -/
theorem colDist_add_of_le_of_le {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (j : Fin W) {i₁ i₂ i₃ : Fin H} (h12 : i₁.val ≤ i₂.val) (h23 : i₂.val ≤ i₃.val) :
    colDist w j i₁ i₂ + colDist w j i₂ i₃ = colDist w j i₁ i₃ := by
  rw [colDist_eq_sum_of_le w j h12, colDist_eq_sum_of_le w j h23,
    colDist_eq_sum_of_le w j (h12.trans h23)]
  have hlen : (i₂.val - i₁.val) + (i₃.val - i₂.val) = i₃.val - i₁.val := by omega
  let e : Fin ((i₂.val - i₁.val) + (i₃.val - i₂.val)) ≃ Fin (i₃.val - i₁.val) :=
    finCongr hlen
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  have h1 : i₁.val + (i₂.val - i₁.val + r.val) = i₂.val + r.val := by omega
  simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd, h1]

/-- Additivity of `rowDist` for ordered columns `j₁ ≤ j₂ ≤ j₃`. -/
theorem rowDist_add_of_le_of_le {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (i : Fin H) {j₁ j₂ j₃ : Fin W} (h12 : j₁.val ≤ j₂.val) (h23 : j₂.val ≤ j₃.val) :
    rowDist w i j₁ j₂ + rowDist w i j₂ j₃ = rowDist w i j₁ j₃ := by
  simp only [rowDist_eq_colDist_transpose]
  exact colDist_add_of_le_of_le (transposeWeight w) i h12 h23

/-- Triangle inequality for `colDist` under nonnegative edge weights. -/
theorem colDist_triangle {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (j : Fin W) (i₁ i₂ i₃ : Fin H) :
    colDist w j i₁ i₃ ≤ colDist w j i₁ i₂ + colDist w j i₂ i₃ := by
  rcases le_total i₁.val i₂.val with h12 | h21
  · rcases le_total i₂.val i₃.val with h23 | h32
    · exact (colDist_add_of_le_of_le w j h12 h23).ge
    · rcases le_total i₁.val i₃.val with h13 | h31
      · have h := colDist_add_of_le_of_le w j h13 h32
        have hnn := colDist_nonneg hw j i₃ i₂
        rw [colDist_comm w j i₂ i₃]
        linarith
      · have h := colDist_add_of_le_of_le w j h31 h12
        have hnn := colDist_nonneg hw j i₁ i₂
        rw [colDist_comm w j i₁ i₃, colDist_comm w j i₂ i₃]
        linarith
  · rcases le_total i₂.val i₃.val with h23 | h32
    · rcases le_total i₁.val i₃.val with h13 | h31
      · have h := colDist_add_of_le_of_le w j h21 h13
        have hnn := colDist_nonneg hw j i₂ i₁
        rw [colDist_comm w j i₁ i₂]
        linarith
      · have h := colDist_add_of_le_of_le w j h23 h31
        have hnn := colDist_nonneg hw j i₂ i₃
        rw [colDist_comm w j i₁ i₃, colDist_comm w j i₁ i₂]
        linarith
    · have h := colDist_add_of_le_of_le w j h32 h21
      rw [colDist_comm w j i₁ i₃, colDist_comm w j i₁ i₂, colDist_comm w j i₂ i₃]
      linarith

/-- Triangle inequality for `rowDist` under nonnegative edge weights. -/
theorem rowDist_triangle {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (i : Fin H) (j₁ j₂ j₃ : Fin W) :
    rowDist w i j₁ j₃ ≤ rowDist w i j₁ j₂ + rowDist w i j₂ j₃ := by
  simp only [rowDist_eq_colDist_transpose]
  exact colDist_triangle (isNonnegWeight_transpose hw) i j₁ j₂ j₃

/-- On a single vertical edge, `colDist` equals the edge weight `w`. -/
theorem colDist_of_adj {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    {i₁ i₂ : Fin H} {j : Fin W} (h : (latticeGraph H W).Adj (i₁, j) (i₂, j)) :
    colDist w j i₁ i₂ = w s((i₁, j), (i₂, j)) := by
  rcases latticeGraph_adj_iff.mp h with ⟨hstep, _⟩ | ⟨hstep, _⟩
  · rcases hstep with h1 | h2
    · dsimp only at h1
      have hle : i₁.val ≤ i₂.val := by omega
      have hdiff : i₂.val - i₁.val = 1 := by omega
      rw [colDist_eq_sum_of_le w j hle]
      let e : Fin 1 ≃ Fin (i₂.val - i₁.val) := finCongr hdiff.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_one]
      have hi1 : (⟨i₁.val + (e 0).val, by omega⟩ : Fin H) = i₁ := by
        apply Fin.ext; simp [e]
      have hi2 : (⟨i₁.val + (e 0).val + 1, by omega⟩ : Fin H) = i₂ := by
        apply Fin.ext; simp [e, h1]
      rw [hi1, hi2]
    · dsimp only at h2
      rw [colDist_comm]
      have hle : i₂.val ≤ i₁.val := by omega
      have hdiff : i₁.val - i₂.val = 1 := by omega
      rw [colDist_eq_sum_of_le w j hle]
      let e : Fin 1 ≃ Fin (i₁.val - i₂.val) := finCongr hdiff.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_one]
      have hi2 : (⟨i₂.val + (e 0).val, by omega⟩ : Fin H) = i₂ := by
        apply Fin.ext; simp [e]
      have hi1 : (⟨i₂.val + (e 0).val + 1, by omega⟩ : Fin H) = i₁ := by
        apply Fin.ext; simp [e, h2]
      rw [hi2, hi1, Sym2.eq_swap]
  · dsimp only at hstep
    omega

/-- On a single horizontal edge, `rowDist` equals the edge weight `w`. -/
theorem rowDist_of_adj {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    {i : Fin H} {j₁ j₂ : Fin W} (h : (latticeGraph H W).Adj (i, j₁) (i, j₂)) :
    rowDist w i j₁ j₂ = w s((i, j₁), (i, j₂)) := by
  rw [rowDist_eq_colDist_transpose]
  have h' : (latticeGraph W H).Adj (j₁, i) (j₂, i) := by
    rw [latticeGraph_adj_iff] at h ⊢
    exact h.symm
  exact colDist_of_adj (transposeWeight w) h'

/-- Any purely vertical walk in column `j` has weight at least `colDist`. -/
theorem colDist_le_walkLength_of_isVertical {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) {u v : Fin H × Fin W}
    {p : (latticeGraph H W).Walk u v} (hp : IsVerticalWalk p) :
    colDist w u.2 u.1 v.1 ≤ SimpleGraph.walkLength w p := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hcol : a.2 = b.2 := (edgeDir_eq_vertical_iff hadj).mp hp.1
    rw [SimpleGraph.walkLength_cons]
    have htri := colDist_triangle hw a.2 a.1 b.1 c.1
    have hadj' : (latticeGraph H W).Adj (a.1, a.2) (b.1, a.2) := by
      cases a; cases b; simp only at hcol ⊢; subst hcol; exact hadj
    have hstep : colDist w a.2 a.1 b.1 = w s(a, b) := by
      rw [colDist_of_adj w hadj']
      cases a; cases b; simp only at hcol ⊢; subst hcol; rfl
    have hih := ih hp.2
    rw [← hcol] at hih
    linarith

/-- Any purely horizontal walk in row `i` has weight at least `rowDist`. -/
theorem rowDist_le_walkLength_of_isHorizontal {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) {u v : Fin H × Fin W}
    {p : (latticeGraph H W).Walk u v} (hp : IsHorizontalWalk p) :
    rowDist w u.1 u.2 v.2 ≤ SimpleGraph.walkLength w p := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hrow : a.1 = b.1 := (edgeDir_eq_horizontal_iff hadj).mp hp.1
    rw [SimpleGraph.walkLength_cons]
    have htri := rowDist_triangle hw a.1 a.2 b.2 c.2
    have hadj' : (latticeGraph H W).Adj (a.1, a.2) (a.1, b.2) := by
      cases a; cases b; simp only at hrow ⊢; subst hrow; exact hadj
    have hstep : rowDist w a.1 a.2 b.2 = w s(a, b) := by
      rw [rowDist_of_adj w hadj']
      cases a; cases b; simp only at hrow ⊢; subst hrow; rfl
    have hih := ih hp.2
    rw [← hrow] at hih
    linarith

/-! ### 4. Walk orientations, turns, and alternating straight-segment decomposition -/

/-- The list of edge orientations along a walk in `latticeGraph H W`. -/
@[expose] def walkEdgeDirs {H W : ℕ} :
    {u v : Fin H × Fin W} → (latticeGraph H W).Walk u v → List EdgeDir
  | _, _, .nil => []
  | _, _, .cons h p => edgeDir h :: walkEdgeDirs p

@[simp]
theorem walkEdgeDirs_nil {H W : ℕ} {u : Fin H × Fin W} :
    walkEdgeDirs (Walk.nil : (latticeGraph H W).Walk u u) = [] := rfl

@[simp]
theorem walkEdgeDirs_cons {H W : ℕ} {u v x : Fin H × Fin W}
    (h : (latticeGraph H W).Adj u v) (p : (latticeGraph H W).Walk v x) :
    walkEdgeDirs (Walk.cons h p) = edgeDir h :: walkEdgeDirs p := rfl

theorem walkEdgeDirs_append {H W : ℕ} {u v x : Fin H × Fin W}
    (p : (latticeGraph H W).Walk u v) (q : (latticeGraph H W).Walk v x) :
    walkEdgeDirs (p.append q) = walkEdgeDirs p ++ walkEdgeDirs q := by
  induction p with
  | nil => rfl
  | cons h r ih => simp [walkEdgeDirs, ih]

theorem walkEdgeDirs_length {H W : ℕ} {u v : Fin H × Fin W}
    (p : (latticeGraph H W).Walk u v) :
    (walkEdgeDirs p).length = p.length := by
  induction p with
  | nil => rfl
  | cons h r ih => simp [walkEdgeDirs, ih]

/-- Number of adjacent direction changes in a list of edge orientations. -/
@[expose] def dirListTurns : List EdgeDir → ℕ
  | [] => 0
  | [_] => 0
  | d₁ :: d₂ :: ds => (if d₁ = d₂ then 0 else 1) + dirListTurns (d₂ :: ds)

@[simp]
theorem dirListTurns_singleton (d : EdgeDir) : dirListTurns [d] = 0 := rfl

theorem dirListTurns_cons_cons (d₁ d₂ : EdgeDir) (ds : List EdgeDir) :
    dirListTurns (d₁ :: d₂ :: ds) = (if d₁ = d₂ then 0 else 1) + dirListTurns (d₂ :: ds) := rfl

/-- Number of orthogonal turns along a walk in `latticeGraph H W`. -/
@[expose] def walkTurns {H W : ℕ} {u v : Fin H × Fin W}
    (p : (latticeGraph H W).Walk u v) : ℕ :=
  dirListTurns (walkEdgeDirs p)

theorem walkTurns_cons {H W : ℕ} {u v x : Fin H × Fin W}
    (h : (latticeGraph H W).Adj u v) (q : (latticeGraph H W).Walk v x) :
    walkTurns (Walk.cons h q) = dirListTurns (edgeDir h :: walkEdgeDirs q) := rfl

@[simp]
theorem walkTurns_nil {H W : ℕ} {u : Fin H × Fin W} :
    walkTurns (Walk.nil : (latticeGraph H W).Walk u u) = 0 := rfl

@[simp]
theorem walkTurns_toWalk {H W : ℕ} {u v : Fin H × Fin W}
    (h : (latticeGraph H W).Adj u v) :
    walkTurns h.toWalk = 0 := rfl

theorem dirListTurns_le_length_sub_one : ∀ l : List EdgeDir, dirListTurns l ≤ l.length - 1
  | [] => by simp [dirListTurns]
  | [_] => by simp [dirListTurns]
  | d₁ :: d₂ :: ds => by
    have ih := dirListTurns_le_length_sub_one (d₂ :: ds)
    simp only [dirListTurns, List.length_cons] at ih ⊢
    split_ifs <;> omega

/-- A walk of length `L` has at most `L - 1` turns. -/
theorem walkTurns_le_length_sub_one {H W : ℕ} {u v : Fin H × Fin W}
    (p : (latticeGraph H W).Walk u v) :
    walkTurns p ≤ p.length - 1 := by
  simpa only [walkTurns, walkEdgeDirs_length] using dirListTurns_le_length_sub_one (walkEdgeDirs p)

/-- On `L₄(H, W)`, any simple path has strictly fewer than `H * W` edges, hence at most
`H * W - 2` turns (or `0` when `H * W ≤ 1`). -/
theorem walkTurns_le_of_isPath {H W : ℕ} {u v : Fin H × Fin W}
    {p : (latticeGraph H W).Walk u v} (hp : p.IsPath) :
    walkTurns p ≤ H * W - 2 := by
  have hlt : p.length < Fintype.card (Fin H × Fin W) := hp.length_lt
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hlt
  have h1 := walkTurns_le_length_sub_one p
  omega

/-- A walk has `0` turns if and only if it is straight (purely vertical or purely horizontal). -/
theorem walkTurns_eq_zero_iff_isStraight {H W : ℕ} {u v : Fin H × Fin W}
    (p : (latticeGraph H W).Walk u v) :
    walkTurns p = 0 ↔ IsStraightWalk p := by
  have hall : ∀ (d : EdgeDir) {a b : Fin H × Fin W} (q : (latticeGraph H W).Walk a b),
      (∀ e ∈ walkEdgeDirs q, e = d) ↔
        match d with
        | .vertical => IsVerticalWalk q
        | .horizontal => IsHorizontalWalk q := by
    intro d a b q
    induction q with
    | nil => cases d <;> simp [IsVerticalWalk, IsHorizontalWalk]
    | cons h r ih =>
      cases d <;> simp [walkEdgeDirs, IsVerticalWalk, IsHorizontalWalk, ih]
  have hlist : ∀ l : List EdgeDir,
      dirListTurns l = 0 ↔ (∀ e ∈ l, e = .vertical) ∨ (∀ e ∈ l, e = .horizontal) := by
    intro l
    induction l with
    | nil => simp [dirListTurns]
    | cons d₁ tl ih =>
      cases tl with
      | nil =>
        cases d₁ <;> simp [dirListTurns]
      | cons d₂ ds =>
        simp only [dirListTurns, Nat.add_eq_zero_iff]
        constructor
        · rintro ⟨h1, h2⟩
          have hd : d₁ = d₂ := by
            by_contra hne
            simp [hne] at h1
          rcases ih.mp h2 with hv | hh
          · left
            intro e he
            rcases List.mem_cons.mp he with rfl | he'
            · exact hd.trans (hv d₂ List.mem_cons_self)
            · exact hv e he'
          · right
            intro e he
            rcases List.mem_cons.mp he with rfl | he'
            · exact hd.trans (hh d₂ List.mem_cons_self)
            · exact hh e he'
        · rintro (hv | hh)
          · have h1 : d₁ = .vertical := hv d₁ List.mem_cons_self
            have h2 : d₂ = .vertical := hv d₂ (List.mem_cons_of_mem _ List.mem_cons_self)
            refine ⟨by simp [h1, h2], ih.mpr (Or.inl fun e he ↦ hv e (List.mem_cons_of_mem _ he))⟩
          · have h1 : d₁ = .horizontal := hh d₁ List.mem_cons_self
            have h2 : d₂ = .horizontal := hh d₂ (List.mem_cons_of_mem _ List.mem_cons_self)
            refine ⟨by simp [h1, h2], ih.mpr (Or.inr fun e he ↦ hh e (List.mem_cons_of_mem _ he))⟩
  rw [walkTurns, hlist (walkEdgeDirs p), hall .vertical p, hall .horizontal p]
  rfl

/-- Whether every edge of `p` has orientation `d`. -/
@[expose] def WalkHasDir {H W : ℕ} (d : EdgeDir) {u v : Fin H × Fin W}
    (p : (latticeGraph H W).Walk u v) : Prop :=
  match d with
  | .vertical => IsVerticalWalk p
  | .horizontal => IsHorizontalWalk p

private theorem walkEdgeDirs_eq_of_walkHasDir {H W : ℕ} {d : EdgeDir} {u v : Fin H × Fin W}
    {p : (latticeGraph H W).Walk u v} (hp : WalkHasDir d p) :
    ∀ e ∈ walkEdgeDirs p, e = d := by
  induction p with
  | nil => simp
  | cons h r ih =>
    cases d
    · simp only [WalkHasDir, IsVerticalWalk] at hp
      simp only [walkEdgeDirs_cons, List.mem_cons]
      rintro e (rfl | he)
      · exact hp.1
      · exact ih hp.2 e he
    · simp only [WalkHasDir, IsHorizontalWalk] at hp
      simp only [walkEdgeDirs_cons, List.mem_cons]
      rintro e (rfl | he)
      · exact hp.1
      · exact ih hp.2 e he

/-- The orientation of the first edge of a walk, if it is nonempty. -/
@[expose] def walkFirstDir {H W : ℕ} :
    {u v : Fin H × Fin W} → (latticeGraph H W).Walk u v → Option EdgeDir
  | _, _, .nil => none
  | _, _, .cons h _ => some (edgeDir h)

@[simp]
theorem walkFirstDir_nil {H W : ℕ} {u : Fin H × Fin W} :
    walkFirstDir (Walk.nil : (latticeGraph H W).Walk u u) = none := rfl

@[simp]
theorem walkFirstDir_cons {H W : ℕ} {u v x : Fin H × Fin W}
    (h : (latticeGraph H W).Adj u v) (q : (latticeGraph H W).Walk v x) :
    walkFirstDir (Walk.cons h q) = some (edgeDir h) := rfl

/-- Helper: splitting a walk at its first direction change. -/
theorem exists_first_segment_split {H W : ℕ} {u v : Fin H × Fin W}
    (p : (latticeGraph H W).Walk u v) (hp : ¬ p.Nil) :
    ∃ (d : EdgeDir) (m : Fin H × Fin W)
      (p₁ : (latticeGraph H W).Walk u m) (p₂ : (latticeGraph H W).Walk m v),
      p = p₁.append p₂ ∧ ¬ p₁.Nil ∧ WalkHasDir d p₁ ∧
      walkFirstDir p = some d ∧
      ((p₂.Nil ∧ walkTurns p = 0) ∨
        (walkFirstDir p₂ = some d.flip ∧ walkTurns p = 1 + walkTurns p₂)) := by
  induction p with
  | nil => exact absurd Walk.nil_nil hp
  | @cons a b c hadj q ih =>
    cases q with
    | nil =>
      refine ⟨edgeDir hadj, b, Walk.cons hadj .nil, .nil, rfl, Walk.not_nil_cons, ?_, rfl,
        Or.inl ⟨Walk.nil_nil, rfl⟩⟩
      cases hd : edgeDir hadj <;> simp [WalkHasDir, IsVerticalWalk, IsHorizontalWalk, hd]
    | @cons _ b' _ hadj' r =>
      obtain ⟨d, m, q₁, q₂, hqeq, hq₁nil, hq₁dir, hqfirst, hrest⟩ := ih Walk.not_nil_cons
      simp only [walkFirstDir, Option.some.injEq] at hqfirst
      by_cases hsame : edgeDir hadj = edgeDir hadj'
      · refine ⟨edgeDir hadj, m, Walk.cons hadj q₁, q₂, ?_, Walk.not_nil_cons, ?_, rfl, ?_⟩
        · rw [Walk.cons_append, ← hqeq]
        · rw [← hqfirst, ← hsame] at hq₁dir
          cases hd : edgeDir hadj
          · simp only [WalkHasDir, IsVerticalWalk, hd] at hq₁dir ⊢
            exact ⟨trivial, hq₁dir⟩
          · simp only [WalkHasDir, IsHorizontalWalk, hd] at hq₁dir ⊢
            exact ⟨trivial, hq₁dir⟩
        · have hturns : walkTurns (Walk.cons hadj (Walk.cons hadj' r)) =
              walkTurns (Walk.cons hadj' r) := by
            simp [walkTurns, walkEdgeDirs, dirListTurns, hsame]
          rw [hturns]
          rw [← hqfirst, ← hsame] at hrest
          exact hrest
      · refine ⟨edgeDir hadj, b, Walk.cons hadj .nil, Walk.cons hadj' r, rfl,
          Walk.not_nil_cons, ?_, rfl, Or.inr ⟨?_, ?_⟩⟩
        · cases hd : edgeDir hadj <;> simp [WalkHasDir, IsVerticalWalk, IsHorizontalWalk, hd]
        · simp only [walkFirstDir, Option.some.injEq]
          cases hd1 : edgeDir hadj <;> cases hd2 : edgeDir hadj' <;> simp_all [EdgeDir.flip]
        · simp [walkTurns, walkEdgeDirs, dirListTurns, hsame]

/-- Every walk splits at its last maximal straight segment: either `p` is straight (0 turns), or
`p = p₁.append p₂` where `p₂` is nonempty straight of some orientation `d`, `walkTurns p =
walkTurns p₁ + 1`, and `p₁` starts with the same first orientation as `p`. -/
theorem exists_last_segment_split {H W : ℕ} {u v : Fin H × Fin W}
    (p : (latticeGraph H W).Walk u v) (hp : ¬ p.Nil) :
    (∃ d : EdgeDir, WalkHasDir d p ∧ walkFirstDir p = some d ∧ walkTurns p = 0) ∨
    (∃ (d : EdgeDir) (m : Fin H × Fin W)
      (p₁ : (latticeGraph H W).Walk u m) (p₂ : (latticeGraph H W).Walk m v),
      p = p₁.append p₂ ∧ ¬ p₁.Nil ∧ ¬ p₂.Nil ∧ WalkHasDir d p₂ ∧
      walkFirstDir p₁ = walkFirstDir p ∧
      walkTurns p = walkTurns p₁ + 1) := by
  suffices ∀ (n : ℕ) {a b : Fin H × Fin W} (q : (latticeGraph H W).Walk a b),
      q.length ≤ n → ¬ q.Nil →
      (∃ d : EdgeDir, WalkHasDir d q ∧ walkFirstDir q = some d ∧ walkTurns q = 0) ∨
      (∃ (d : EdgeDir) (m : Fin H × Fin W)
        (q₁ : (latticeGraph H W).Walk a m) (q₂ : (latticeGraph H W).Walk m b),
        q = q₁.append q₂ ∧ ¬ q₁.Nil ∧ ¬ q₂.Nil ∧ WalkHasDir d q₂ ∧
        walkFirstDir q₁ = walkFirstDir q ∧
        walkTurns q = walkTurns q₁ + 1) by
    exact this p.length p le_rfl hp
  intro n
  induction n with
  | zero =>
    intro a b q hlen hnil
    exact absurd (Walk.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)) hnil
  | succ n ih =>
    intro a b q hlen hnil
    obtain ⟨d, m, q₁, q₂, hqeq, hq₁nil, hq₁dir, hqfirst, hrest⟩ :=
      exists_first_segment_split q hnil
    rcases hrest with ⟨hq₂nil, hturns0⟩ | ⟨hq₂first, hturns1⟩
    · left
      have hm : m = b := hq₂nil.eq
      subst hm
      have hq₂eq : q₂ = Walk.nil := Walk.eq_nil_iff_nil.mpr hq₂nil
      subst hq₂eq
      rw [Walk.append_nil] at hqeq
      subst hqeq
      exact ⟨d, hq₁dir, hqfirst, hturns0⟩
    · right
      have hq₂nil : ¬ q₂.Nil := by
        intro hnil2
        cases q₂ with
        | nil => simp [walkFirstDir] at hq₂first
        | cons _ _ => exact Walk.not_nil_cons hnil2
      have hq₁pos : 0 < q₁.length := Walk.not_nil_iff_lt_length.mp hq₁nil
      have hq₂len : q₂.length ≤ n := by
        have := congrArg Walk.length hqeq
        rw [Walk.length_append] at this
        omega
      rcases ih q₂ hq₂len hq₂nil with ⟨d₂, hq₂dir, _, hq₂t0⟩ |
          ⟨d₂, m', r₁, r₂, hq₂eq, hr₁nil, hr₂nil, hr₂dir, hr₁first, hrturns⟩
      · refine ⟨d₂, m, q₁, q₂, hqeq, hq₁nil, hq₂nil, hq₂dir, ?_, ?_⟩
        · cases q₁ with
          | nil => exact absurd Walk.nil_nil hq₁nil
          | cons h _ =>
            rw [hqeq, Walk.cons_append]
            rfl
        · have hq₁t0 : walkTurns q₁ = 0 := by
            rw [walkTurns_eq_zero_iff_isStraight]
            cases d
            · exact Or.inl hq₁dir
            · exact Or.inr hq₁dir
          omega
      · refine ⟨d₂, m', q₁.append r₁, r₂, ?_, ?_, hr₂nil, hr₂dir, ?_, ?_⟩
        · rw [hqeq, hq₂eq, Walk.append_assoc]
        · intro hnil'
          cases q₁ with
          | nil => exact absurd Walk.nil_nil hq₁nil
          | cons _ _ => exact Walk.not_nil_cons hnil'
        · cases q₁ with
          | nil => exact absurd Walk.nil_nil hq₁nil
          | cons h _ =>
            rw [hqeq, Walk.cons_append]
            rfl
        · have hturns_app : walkTurns (q₁.append r₁) = 1 + walkTurns r₁ := by
            have hq₁_all := walkEdgeDirs_eq_of_walkHasDir hq₁dir
            have hq₁_ne : walkEdgeDirs q₁ ≠ [] := by
              cases q₁ with
              | nil => exact absurd Walk.nil_nil hq₁nil
              | cons _ _ => simp [walkEdgeDirs]
            have hr₁_head : ∃ tl, walkEdgeDirs r₁ = d.flip :: tl := by
              cases r₁ with
              | nil => exact absurd Walk.nil_nil hr₁nil
              | cons h tl =>
                rw [hq₂first] at hr₁first
                simp only [walkFirstDir, Option.some.injEq] at hr₁first
                exact ⟨walkEdgeDirs tl, by simp [walkEdgeDirs, hr₁first]⟩
            obtain ⟨tl, htl⟩ := hr₁_head
            have hdir_append : ∀ l : List EdgeDir, l ≠ [] → (∀ e ∈ l, e = d) →
                dirListTurns (l ++ d.flip :: tl) = 1 + dirListTurns (d.flip :: tl) := by
              intro l hl hall
              induction l with
              | nil => exact absurd rfl hl
              | cons x xs ihx =>
                have hx : x = d := hall x List.mem_cons_self
                cases xs with
                | nil =>
                  have hne : d ≠ d.flip := by cases d <;> decide
                  simp [dirListTurns, hx, hne]
                | cons y ys =>
                  have hy : y = d := hall y (List.mem_cons_of_mem _ List.mem_cons_self)
                  have hrec := ihx (List.cons_ne_nil y ys)
                    (fun e he ↦ hall e (List.mem_cons_of_mem _ he))
                  simpa [dirListTurns, hx, hy] using hrec
            rw [walkTurns, walkEdgeDirs_append, walkTurns, htl]
            exact hdir_append (walkEdgeDirs q₁) hq₁_ne hq₁_all
          omega

/-! ### 5. Lemma 1 and Corollary 1 (`paper.md:107-112`) -/

/-- A walk `p` from `s` to `t` is a shortest walk under edge weights `w` if its total weight
equals `SimpleGraph.vertexDist G w s t`. -/
@[expose] def IsShortestWalk {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {s t : V} (p : G.Walk s t) : Prop :=
  SimpleGraph.walkLength w p = SimpleGraph.vertexDist G w s t

theorem IsShortestWalk.walkLength_eq {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {s t : V} {p : G.Walk s t} (h : IsShortestWalk G w p) :
    SimpleGraph.walkLength w p = SimpleGraph.vertexDist G w s t := h

theorem isShortestWalk_of_walkLength_eq {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {s t : V} {p : G.Walk s t} (h : SimpleGraph.walkLength w p = SimpleGraph.vertexDist G w s t) :
    IsShortestWalk G w p := h

/-- **Lemma 1** (`paper.md:107`): Every sub-walk of a shortest walk on a nonnegative-weighted
graph is a shortest walk. -/
theorem lemma_1_subpath_of_shortest {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : IsNonnegWeight G w) {s a b t : V}
    {p₁ : G.Walk s a} {q : G.Walk a b} {p₂ : G.Walk b t}
    (hopt : IsShortestWalk G w (p₁.append (q.append p₂))) :
    IsShortestWalk G w q := by
  unfold IsShortestWalk at hopt ⊢
  refine le_antisymm ?_ (SimpleGraph.vertexDist_le hw q)
  have htri1 := SimpleGraph.vertexDist_triangle hw ⟨p₁⟩ ⟨q.append p₂⟩
  have htri2 := SimpleGraph.vertexDist_triangle hw ⟨q⟩ ⟨p₂⟩
  have hle1 := SimpleGraph.vertexDist_le hw p₁
  have hle2 := SimpleGraph.vertexDist_le hw p₂
  rw [SimpleGraph.walkLength_append, SimpleGraph.walkLength_append] at hopt
  linarith

/-- Sub-walk form of **Lemma 1** (`paper.md:107`) using `Walk.takeUntil` and `Walk.dropUntil`
for any vertex `a` visited by a shortest walk `p`. -/
theorem lemma_1_takeUntil_dropUntil_of_shortest {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : IsNonnegWeight G w) {s t a : V} {p : G.Walk s t}
    (hopt : IsShortestWalk G w p) (ha : a ∈ p.support) :
    IsShortestWalk G w (p.takeUntil a ha) ∧ IsShortestWalk G w (p.dropUntil a ha) := by
  have hdecomp : (p.takeUntil a ha).append (p.dropUntil a ha) = p := Walk.take_spec p ha
  constructor
  · have hopt' : IsShortestWalk G w
        ((Walk.nil : G.Walk s s).append ((p.takeUntil a ha).append (p.dropUntil a ha))) := by
      simpa [hdecomp] using hopt
    exact lemma_1_subpath_of_shortest hw hopt'
  · have hopt' : IsShortestWalk G w
        ((p.takeUntil a ha).append ((p.dropUntil a ha).append (Walk.nil : G.Walk t t))) := by
      simpa [Walk.append_nil, hdecomp] using hopt
    exact lemma_1_subpath_of_shortest hw hopt'

/-- **Corollary 1 (Part 1)** (`paper.md:111`): Every purely vertical or purely horizontal
sub-walk of a shortest walk on `L₄` is a shortest walk on `L₄`, and its weight equals `colDist`
(respectively `rowDist`). -/
theorem corollary_1_straight_subpath_of_shortest {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) {s a b t : Fin H × Fin W}
    {p₁ : (latticeGraph H W).Walk s a} {q : (latticeGraph H W).Walk a b}
    {p₂ : (latticeGraph H W).Walk b t}
    (hopt : IsShortestWalk (latticeGraph H W) w (p₁.append (q.append p₂)))
    (hstr : IsStraightWalk q) :
    IsShortestWalk (latticeGraph H W) w q ∧
      ((IsVerticalWalk q ∧ SimpleGraph.walkLength w q = colDist w a.2 a.1 b.1) ∨
       (IsHorizontalWalk q ∧ SimpleGraph.walkLength w q = rowDist w a.1 a.2 b.2)) := by
  have hqopt := lemma_1_subpath_of_shortest hw hopt
  refine ⟨hqopt, ?_⟩
  rcases hstr with hv | hh
  · left
    refine ⟨hv, le_antisymm ?_ (colDist_le_walkLength_of_isVertical hw hv)⟩
    have hcol : a.2 = b.2 := hv.col_eq
    have hv_eq : (b.1, a.2) = b := Prod.ext rfl hcol
    let hwalk : (latticeGraph H W).Walk a b :=
      (colSegmentWalk a.2 a.1 b.1).copy rfl hv_eq
    have hseg : SimpleGraph.vertexDist (latticeGraph H W) w a b ≤ colDist w a.2 a.1 b.1 := by
      have hlen : SimpleGraph.walkLength w hwalk = colDist w a.2 a.1 b.1 :=
        walkLength_copy w (colSegmentWalk a.2 a.1 b.1) rfl hv_eq
      exact (SimpleGraph.vertexDist_le hw hwalk).trans_eq hlen
    exact hqopt.trans_le hseg
  · right
    refine ⟨hh, le_antisymm ?_ (rowDist_le_walkLength_of_isHorizontal hw hh)⟩
    have hrow : a.1 = b.1 := hh.row_eq
    have hv_eq : (a.1, b.2) = b := Prod.ext hrow rfl
    let hwalk : (latticeGraph H W).Walk a b :=
      (rowSegmentWalk a.1 a.2 b.2).copy rfl hv_eq
    have hseg : SimpleGraph.vertexDist (latticeGraph H W) w a b ≤ rowDist w a.1 a.2 b.2 := by
      have hlen : SimpleGraph.walkLength w hwalk = rowDist w a.1 a.2 b.2 :=
        walkLength_copy w (rowSegmentWalk a.1 a.2 b.2) rfl hv_eq
      exact (SimpleGraph.vertexDist_le hw hwalk).trans_eq hlen
    exact hqopt.trans_le hseg

/-- An alternating decomposition of a walk on `L₄` into straight (vertical or horizontal)
shortest-path segments (`paper.md:112`). -/
inductive StraightDecomp {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ) :
    {u v : Fin H × Fin W} → (latticeGraph H W).Walk u v → Prop
  /-- Empty walk has the empty decomposition. -/
  | nil {u : Fin H × Fin W} : StraightDecomp w (Walk.nil : (latticeGraph H W).Walk u u)
  /-- Prepending a nonempty straight shortest sub-walk to a decomposition of the remainder. -/
  | cons {u m v : Fin H × Fin W}
      (seg : (latticeGraph H W).Walk u m) (rest : (latticeGraph H W).Walk m v) :
      ¬ seg.Nil → IsStraightWalk seg → IsShortestWalk (latticeGraph H W) w seg →
      StraightDecomp w rest → StraightDecomp w (seg.append rest)

/-- **Corollary 1 (Part 2)** (`paper.md:112`): Every shortest walk on `L₄` decomposes into
straight (vertical and horizontal) sub-walks, each of which is itself a shortest walk on `L₄`. -/
theorem corollary_1_shortest_path_decomposition {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) {s t : Fin H × Fin W}
    (p : (latticeGraph H W).Walk s t) (hopt : IsShortestWalk (latticeGraph H W) w p) :
    StraightDecomp w p := by
  suffices ∀ (n : ℕ) {a b : Fin H × Fin W} (q : (latticeGraph H W).Walk a b),
      q.length ≤ n → IsShortestWalk (latticeGraph H W) w q → StraightDecomp w q from
    this p.length p le_rfl hopt
  intro n
  induction n with
  | zero =>
    intro a b q hlen _
    have hnil : q.Nil := Walk.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    cases q with
    | nil => exact .nil
    | cons _ _ => exact absurd hnil Walk.not_nil_cons
  | succ n ih =>
    intro a b q hlen hqopt
    by_cases hnil : q.Nil
    · cases q with
      | nil => exact .nil
      | cons _ _ => exact absurd hnil Walk.not_nil_cons
    · obtain ⟨d, m, q₁, q₂, hqeq, hq₁nil, hq₁dir, _, _⟩ := exists_first_segment_split q hnil
      subst hqeq
      have hq₁str : IsStraightWalk q₁ := by
        cases d
        · exact Or.inl hq₁dir
        · exact Or.inr hq₁dir
      have hq₁opt : IsShortestWalk (latticeGraph H W) w q₁ := by
        have h' : IsShortestWalk (latticeGraph H W) w
            ((Walk.nil : (latticeGraph H W).Walk a a).append (q₁.append q₂)) := by
          simpa using hqopt
        exact lemma_1_subpath_of_shortest hw h'
      have hq₂opt : IsShortestWalk (latticeGraph H W) w q₂ := by
        have h' : IsShortestWalk (latticeGraph H W) w
            (q₁.append (q₂.append (Walk.nil : (latticeGraph H W).Walk b b))) := by
          simpa [Walk.append_nil] using hqopt
        exact lemma_1_subpath_of_shortest hw h'
      have hq₁pos : 0 < q₁.length := Walk.not_nil_iff_lt_length.mp hq₁nil
      have hq₂len : q₂.length ≤ n := by
        rw [Walk.length_append] at hlen
        omega
      exact .cons q₁ q₂ hq₁nil hq₁str hq₁opt (ih q₂ hq₂len hq₂opt)

end Papers.arxiv_2210_15421
