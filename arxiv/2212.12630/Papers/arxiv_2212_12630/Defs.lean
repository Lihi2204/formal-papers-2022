module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lachlan Ge, Yasiru Jayasooriya, Alex Qiu, Michael Sun, Victor Yuan, "Study of Exoo's lower bound
for Ramsey number R(5,5)", arXiv:2212.12630 (2022), https://arxiv.org/abs/2212.12630. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Data.ZMod.CyclicMetric
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.Basic

/-!
# Core Definitions for Exoo's $R(5,5) \ge 43$ Lower-Bound Graph

Thin shared definitions and adjacency characterizations for $\mathrm{Cyclic}(43)$,
$\mathrm{Exoo}(43)$, $\mathrm{Exoo}(42)$, edge symmetry, common blue neighbourhoods of consecutive
vertices, and standard 5-cliques on `ZMod 43` using `ZMod.cyclicDist`.
-/

public section

namespace Papers.arxiv_2212_12630

private lemma cyclicDist_sub_zero (a b : ZMod 43) :
    ZMod.cyclicDist (a - b) 0 = ZMod.cyclicDist a b := by
  simpa using (ZMod.cyclicDist_add_right (a - b) 0 b).symm

/-- The 11 minor-arc edge lengths coloured red in $\mathrm{Cyclic}(43)$. -/
@[expose] def redLengths : Finset ℕ :=
  {1, 2, 7, 10, 12, 13, 14, 16, 18, 20, 21}

lemma redLengths_def : redLengths = {1, 2, 7, 10, 12, 13, 14, 16, 18, 20, 21} := rfl

/-- The 10 minor-arc edge lengths coloured blue in $\mathrm{Cyclic}(43)$. -/
@[expose] def blueLengths : Finset ℕ :=
  {3, 4, 5, 6, 8, 9, 11, 15, 17, 19}

lemma blueLengths_def : blueLengths = {3, 4, 5, 6, 8, 9, 11, 15, 17, 19} := rfl

/-- The set of nonzero jumps in `ZMod 43` whose cyclic distance from `0` is a red-length. -/
@[expose] def redJumps : Finset (ZMod 43) :=
  Finset.univ.filter fun x ↦ ZMod.cyclicDist x 0 ∈ redLengths

lemma redJumps_def :
    redJumps = Finset.univ.filter fun x ↦ ZMod.cyclicDist x 0 ∈ redLengths := rfl

/-- The set of nonzero jumps in `ZMod 43` whose cyclic distance from `0` is a blue-length. -/
@[expose] def blueJumps : Finset (ZMod 43) :=
  Finset.univ.filter fun x ↦ ZMod.cyclicDist x 0 ∈ blueLengths

lemma blueJumps_def :
    blueJumps = Finset.univ.filter fun x ↦ ZMod.cyclicDist x 0 ∈ blueLengths := rfl

lemma mem_redJumps_iff (x : ZMod 43) : x ∈ redJumps ↔ ZMod.cyclicDist x 0 ∈ redLengths := by
  simp [redJumps]

lemma mem_blueJumps_iff (x : ZMod 43) : x ∈ blueJumps ↔ ZMod.cyclicDist x 0 ∈ blueLengths := by
  simp [blueJumps]

/-- The red graph of $\mathrm{Cyclic}(43)$ on `ZMod 43`. -/
@[expose] def cyclic43Red : SimpleGraph (ZMod 43) :=
  SimpleGraph.circulantGraph (redJumps : Set (ZMod 43))

lemma cyclic43Red_def :
    cyclic43Red = SimpleGraph.circulantGraph (redJumps : Set (ZMod 43)) := rfl

/-- The blue graph of $\mathrm{Cyclic}(43)$ on `ZMod 43`. -/
@[expose] def cyclic43Blue : SimpleGraph (ZMod 43) :=
  SimpleGraph.circulantGraph (blueJumps : Set (ZMod 43))

lemma cyclic43Blue_def :
    cyclic43Blue = SimpleGraph.circulantGraph (blueJumps : Set (ZMod 43)) := rfl

/-- Two vertices are adjacent in `cyclic43Red` iff their cyclic distance is in `redLengths`. -/
theorem cyclic43Red_adj_iff (a b : ZMod 43) :
    cyclic43Red.Adj a b ↔ ZMod.cyclicDist a b ∈ redLengths := by
  rw [cyclic43Red_def, SimpleGraph.circulantGraph_adj, Finset.mem_coe, Finset.mem_coe,
    mem_redJumps_iff, mem_redJumps_iff, cyclicDist_sub_zero, cyclicDist_sub_zero,
    ZMod.cyclicDist_comm b a, or_self]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  intro hab
  subst hab
  rw [ZMod.cyclicDist_self] at h
  exact absurd h (by decide)

/-- Two vertices are adjacent in `cyclic43Blue` iff their cyclic distance is in `blueLengths`. -/
theorem cyclic43Blue_adj_iff (a b : ZMod 43) :
    cyclic43Blue.Adj a b ↔ ZMod.cyclicDist a b ∈ blueLengths := by
  rw [cyclic43Blue_def, SimpleGraph.circulantGraph_adj, Finset.mem_coe, Finset.mem_coe,
    mem_blueJumps_iff, mem_blueJumps_iff, cyclicDist_sub_zero, cyclicDist_sub_zero,
    ZMod.cyclicDist_comm b a, or_self]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  intro hab
  subst hab
  rw [ZMod.cyclicDist_self] at h
  exact absurd h (by decide)

instance instDecidableRelCyclic43RedAdj : DecidableRel cyclic43Red.Adj :=
  fun a b ↦ decidable_of_iff (ZMod.cyclicDist a b ∈ redLengths) (cyclic43Red_adj_iff a b).symm

instance instDecidableRelCyclic43BlueAdj : DecidableRel cyclic43Blue.Adj :=
  fun a b ↦ decidable_of_iff (ZMod.cyclicDist a b ∈ blueLengths) (cyclic43Blue_adj_iff a b).symm

/-- The `i`-th canonical 5-vertex subset `{i, i + 1, i + 2, i + 22, i + 23}` of `ZMod 43`. -/
@[expose] def cyclicRedK5 (i : ZMod 43) : Finset (ZMod 43) :=
  {i, i + 1, i + 2, i + 22, i + 23}

lemma cyclicRedK5_def (i : ZMod 43) : cyclicRedK5 i = {i, i + 1, i + 2, i + 22, i + 23} := rfl

/-- The 15 starting vertices `a` of the consecutive recoloured edges `s(a, a + 1)`. -/
@[expose] def consecFlipStarts : Finset (ZMod 43) :=
  {4, 5, 6, 7, 13, 14, 15, 16, 23, 24, 30, 33, 39, 40, 41}

lemma consecFlipStarts_def :
    consecFlipStarts = {4, 5, 6, 7, 13, 14, 15, 16, 23, 24, 30, 33, 39, 40, 41} := rfl

/-- The 16 edges recoloured from red to blue in Exoo's construction. -/
@[expose] def colorChangeEdges : Finset (Sym2 (ZMod 43)) :=
  insert s(11, 32) (consecFlipStarts.image fun a ↦ s(a, a + 1))

lemma colorChangeEdges_def :
    colorChangeEdges = insert s(11, 32) (consecFlipStarts.image fun a ↦ s(a, a + 1)) := rfl

/-- The red graph of `Exoo(43)` on `ZMod 43`. -/
@[expose] def exoo43Red : SimpleGraph (ZMod 43) :=
  cyclic43Red.deleteEdges (colorChangeEdges : Set (Sym2 (ZMod 43)))

lemma exoo43Red_def :
    exoo43Red = cyclic43Red.deleteEdges (colorChangeEdges : Set (Sym2 (ZMod 43))) := rfl

/-- The blue graph of `Exoo(43)` on `ZMod 43`. -/
@[expose] def exoo43Blue : SimpleGraph (ZMod 43) :=
  cyclic43Blue ⊔ SimpleGraph.fromEdgeSet (colorChangeEdges : Set (Sym2 (ZMod 43)))

lemma exoo43Blue_def :
    exoo43Blue =
      cyclic43Blue ⊔ SimpleGraph.fromEdgeSet (colorChangeEdges : Set (Sym2 (ZMod 43))) := rfl

theorem exoo43Red_adj_iff (a b : ZMod 43) :
    exoo43Red.Adj a b ↔ cyclic43Red.Adj a b ∧ s(a, b) ∉ colorChangeEdges := by
  rw [exoo43Red_def, SimpleGraph.deleteEdges_adj, Finset.mem_coe]

theorem exoo43Blue_adj_iff (a b : ZMod 43) :
    exoo43Blue.Adj a b ↔ cyclic43Blue.Adj a b ∨ s(a, b) ∈ colorChangeEdges := by
  rw [exoo43Blue_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  refine or_congr_right ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  rw [colorChangeEdges_def, Finset.mem_insert, Finset.mem_image] at h
  rcases h with h11 | ⟨c, _, hceq⟩
  · rw [Sym2.eq_iff] at h11
    rcases h11 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rw [Sym2.eq_iff] at hceq
    rcases hceq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro heq
      have h01 : c + 0 = c + 1 := by simpa using heq
      exact absurd (add_left_cancel h01) (by decide)
    · intro heq
      have h10 : c + 1 = c + 0 := by simpa using heq
      exact absurd (add_left_cancel h10) (by decide)

instance instDecidableRelExoo43RedAdj : DecidableRel exoo43Red.Adj :=
  fun a b ↦
    decidable_of_iff (cyclic43Red.Adj a b ∧ s(a, b) ∉ colorChangeEdges)
      (exoo43Red_adj_iff a b).symm

instance instDecidableRelExoo43BlueAdj : DecidableRel exoo43Blue.Adj :=
  fun a b ↦
    decidable_of_iff (cyclic43Blue.Adj a b ∨ s(a, b) ∈ colorChangeEdges)
      (exoo43Blue_adj_iff a b).symm

/-- The red graph of Exoo's 42-vertex graph $\mathrm{Exoo}(42)$. -/
@[expose] def exoo42Red : SimpleGraph { v : ZMod 43 // v ≠ 0 } :=
  exoo43Red.induce { v : ZMod 43 | v ≠ 0 }

lemma exoo42Red_def : exoo42Red = exoo43Red.induce { v : ZMod 43 | v ≠ 0 } := rfl

/-- The blue graph of Exoo's 42-vertex graph $\mathrm{Exoo}(42)$. -/
@[expose] def exoo42Blue : SimpleGraph { v : ZMod 43 // v ≠ 0 } :=
  exoo43Blue.induce { v : ZMod 43 | v ≠ 0 }

lemma exoo42Blue_def : exoo42Blue = exoo43Blue.induce { v : ZMod 43 | v ≠ 0 } := rfl

theorem exoo42Red_adj_iff (a b : { v : ZMod 43 // v ≠ 0 }) :
    exoo42Red.Adj a b ↔ exoo43Red.Adj a.1 b.1 := Iff.rfl

theorem exoo42Blue_adj_iff (a b : { v : ZMod 43 // v ≠ 0 }) :
    exoo42Blue.Adj a b ↔ exoo43Blue.Adj a.1 b.1 := Iff.rfl

instance instDecidableRelExoo42RedAdj : DecidableRel exoo42Red.Adj :=
  fun a b ↦ decidable_of_iff (exoo43Red.Adj a.1 b.1) (exoo42Red_adj_iff a b).symm

instance instDecidableRelExoo42BlueAdj : DecidableRel exoo42Blue.Adj :=
  fun a b ↦ decidable_of_iff (exoo43Blue.Adj a.1 b.1) (exoo42Blue_adj_iff a b).symm

/-- The 20 natural-number differences `|a - b|` for blue edges in $\mathrm{Cyclic}(43)$. -/
@[expose] def blueDiffs : Finset ℕ :=
  {3, 4, 5, 6, 8, 9, 11, 15, 17, 19, 24, 26, 28, 32, 34, 35, 37, 38, 39, 40}

lemma blueDiffs_def :
    blueDiffs =
      {3, 4, 5, 6, 8, 9, 11, 15, 17, 19, 24, 26, 28, 32, 34, 35, 37, 38, 39, 40} := rfl

/-- Reflection of vertex `u` across the edge `(a, b)` in `ZMod 43`. -/
@[expose] def edgeSymm (a b u : ZMod 43) : ZMod 43 := a + b - u

lemma edgeSymm_def (a b u : ZMod 43) : edgeSymm a b u = a + b - u := rfl

/-- Vertices `u` and `v` are symmetric with respect to the edge `(a, b)` in `ZMod 43`. -/
@[expose] def AreSymmetricAbout (a b u v : ZMod 43) : Prop := a - u = v - b

lemma areSymmetricAbout_def (a b u v : ZMod 43) :
    AreSymmetricAbout a b u v ↔ a - u = v - b := Iff.rfl

/-- Two finite vertex sets `U` and `V` are symmetric about the edge `(a, b)`. -/
@[expose] def AreSetsSymmetricAbout (a b : ZMod 43) (U V : Finset (ZMod 43)) : Prop :=
  U.image (edgeSymm a b) = V

lemma areSetsSymmetricAbout_def (a b : ZMod 43) (U V : Finset (ZMod 43)) :
    AreSetsSymmetricAbout a b U V ↔ U.image (edgeSymm a b) = V := Iff.rfl

/-- The eight vertices forming blue edges with both `a` and `a + 1` in $\mathrm{Cyclic}(43)$. -/
@[expose] def commonBlueNeighborsConsec (a : ZMod 43) : Finset (ZMod 43) :=
  {a + 4, a + 5, a + 6, a + 9, a - 8, a - 5, a - 4, a - 3}

lemma commonBlueNeighborsConsec_def (a : ZMod 43) :
    commonBlueNeighborsConsec a =
      {a + 4, a + 5, a + 6, a + 9, a - 8, a - 5, a - 4, a - 3} := rfl

/-- A 5-clique `s` in a graph `G` on `ZMod 43` is *standard* if it contains vertex `1` and some
vertex `a ∈ s` clockwise of `1` with `1 ≤ (a - 1).val ≤ 8` that achieves the minimum cyclic
distance among all distinct pairs of vertices in `s`. -/
@[expose] def IsStandardClique (G : SimpleGraph (ZMod 43)) (s : Finset (ZMod 43)) : Prop :=
  G.IsNClique 5 s ∧ (1 : ZMod 43) ∈ s ∧
    ∃ a ∈ s, 1 ≤ (a - 1).val ∧ (a - 1).val ≤ 8 ∧
      ∀ u ∈ s, ∀ v ∈ s, u ≠ v → (a - 1).val ≤ ZMod.cyclicDist u v

lemma isStandardClique_def (G : SimpleGraph (ZMod 43)) (s : Finset (ZMod 43)) :
    IsStandardClique G s ↔
      G.IsNClique 5 s ∧ (1 : ZMod 43) ∈ s ∧
        ∃ a ∈ s, 1 ≤ (a - 1).val ∧ (a - 1).val ≤ 8 ∧
          ∀ u ∈ s, ∀ v ∈ s, u ≠ v → (a - 1).val ≤ ZMod.cyclicDist u v := Iff.rfl

end Papers.arxiv_2212_12630
