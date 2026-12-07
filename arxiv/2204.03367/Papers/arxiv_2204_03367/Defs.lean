module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A matrix for counting paths in
   acyclic colored digraphs", arXiv:2204.03367 (v2), https://arxiv.org/abs/2204.03367, DOI:
   https://doi.org/10.1007/s00373-024-02785-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths

import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

/-!
# Core Definitions for `arXiv:2204.03367`

Shared carriers, matrices, linear-subdigraph predicates, and word-algebra definitions for Sudip
Bera, *A matrix for counting paths in acyclic colored digraphs* (`arXiv:2204.03367`), placed
strictly inside `Papers.arxiv_2204_03367`.
-/

namespace Papers.arxiv_2204_03367

@[expose] public section

open Finset Relation

/-! ### Colored digraphs, walks, and matrices -/

/-- A `C`-colored digraph on vertex type `V`, where between any ordered pair of vertices `(u, v)`
there is at most one directed arc of each color `c : C`. -/
@[ext]
structure ColoredDigraph (V C : Type*) where
  /-- The uncolored digraph of arcs of color `c`. -/
  ofColor : C → Digraph V

namespace ColoredDigraph

section Core

variable {V C : Type*}

/-- The underlying uncolored digraph of `G`, having an arc `u → v` iff some color has an arc
`u → v` in `G`. -/
def toDigraph (G : ColoredDigraph V C) : Digraph V where
  Adj u v := ∃ c : C, (G.ofColor c).Adj u v

@[simp, grind =]
theorem toDigraph_adj (G : ColoredDigraph V C) (u v : V) :
    G.toDigraph.Adj u v ↔ ∃ c : C, (G.ofColor c).Adj u v := .rfl

/-- A colored digraph `G` is acyclic if its underlying uncolored digraph `G.toDigraph` is acyclic.
-/
def IsAcyclic (G : ColoredDigraph V C) : Prop := G.toDigraph.IsAcyclic

@[simp, grind =]
theorem isAcyclic_iff {G : ColoredDigraph V C} : G.IsAcyclic ↔ G.toDigraph.IsAcyclic := .rfl

/-- A colored digraph `G` on an ordered vertex type `[LT V]` is topologically ordered if every
colored arc `u → v` satisfies `u < v`. -/
def IsTopologicallyOrdered [LT V] (G : ColoredDigraph V C) : Prop :=
  ∀ ⦃c : C⦄ ⦃u v : V⦄, (G.ofColor c).Adj u v → u < v

@[grind =]
theorem isTopologicallyOrdered_iff [LT V] {G : ColoredDigraph V C} :
    G.IsTopologicallyOrdered ↔ ∀ ⦃c : C⦄ ⦃u v : V⦄, (G.ofColor c).Adj u v → u < v := .rfl

/-- The arrow family of colored arcs from `u` to `v` in `G`, recording both the color `c : C` and
the lifted adjacency witness `(G.ofColor c).Adj u v`. -/
abbrev AdjHom (G : ColoredDigraph V C) (u v : V) : Type _ :=
  Σ c : C, PLift ((G.ofColor c).Adj u v)

/-- The type of all colored walks in `G`, corresponding to nonempty colored paths
`i₁ → ... → i_t` with `t ≥ 1` vertices (including zero-edge walks at a single vertex). -/
abbrev ColoredPath (G : ColoredDigraph V C) :=
  Σ u v : V, TauCeti.ArrowWalk G.AdjHom u v

/-- The prefix weight `x_{i₁}^{(r₁)} ⋯ x_{i_{t-1}}^{(r_{t-1})}` of a colored walk `p`. -/
def pathPrefixWeight {R : Type*} [CommMonoid R] {G : ColoredDigraph V C} (x : V → C → R)
    {u v : V} (p : TauCeti.ArrowWalk G.AdjHom u v) : R :=
  (p.arrows.map fun a ↦ x a.1 a.2.2.1).prod

/-- The total weight of a colored path `p` from `u` to `v`. -/
def pathWeight {R : Type*} [Fintype C] [CommSemiring R] {G : ColoredDigraph V C}
    (x : V → C → R) (p : G.ColoredPath) : R :=
  pathPrefixWeight x p.2.2 * ∑ c : C, x p.2.1 c

/-- The colored path matrix $A_{\Gamma_{k, R}}$ associated to `G`. -/
noncomputable def coloredPathMatrix {R : Type*} [Fintype C] [LinearOrder V] [CommSemiring R]
    (G : ColoredDigraph V C) (x : V → C → R) : Matrix V V R :=
  Matrix.of fun i j ↦
    if i = j then 1 + ∑ c : C, x i c
    else if i < j then
      ∑ c ∈ @Finset.filter C (fun c ↦ ¬ (G.ofColor c).Adj i j) (Classical.decPred _)
        Finset.univ, x i c
    else ∑ c : C, x i c

/-- The total weight `∑ c : C, x v c` of all color variables at vertex `v`. -/
def rowWeightSum {R : Type*} [Fintype C] [CommSemiring R] (x : V → C → R) (v : V) : R :=
  ∑ c : C, x v c

/-- The strictly upper-triangular weighted adjacency matrix of `G`. -/
noncomputable def adjWeightMatrix {R : Type*} [Fintype C] [LinearOrder V] [CommSemiring R]
    (G : ColoredDigraph V C) (x : V → C → R) : Matrix V V R :=
  Matrix.of fun i j ↦
    if i < j then
      ∑ c ∈ @Finset.filter C (fun c ↦ (G.ofColor c).Adj i j) (Classical.decPred _)
        Finset.univ, x i c
    else 0

/-- View an uncolored digraph `D : Digraph V` as a `1`-colored digraph over `Fin 1`. -/
def ofDigraph (D : Digraph V) : ColoredDigraph V (Fin 1) where
  ofColor _ := D

@[simp]
theorem ofDigraph_ofColor (D : Digraph V) (c : Fin 1) : (ofDigraph D).ofColor c = D := rfl

/-- Stanley's path-counting matrix associated to an uncolored digraph `D`. -/
noncomputable def stanleyMatrix {R : Type*} [LinearOrder V] [CommSemiring R] (D : Digraph V)
    (x : V → R) : Matrix V V R :=
  Matrix.of fun i j ↦
    if i = j then 1 + x i
    else if i < j then @ite R (D.Adj i j) (Classical.dec _) 0 (x i)
    else x i

/-- Relabel the vertices of a colored digraph `G` along a bijection `σ : V ≃ W`. -/
def reindex {W : Type*} (G : ColoredDigraph V C) (σ : V ≃ W) : ColoredDigraph W C where
  ofColor c := ⟨fun i j ↦ (G.ofColor c).Adj (σ.symm i) (σ.symm j)⟩

@[simp]
theorem reindex_ofColor_adj {W : Type*} (G : ColoredDigraph V C) (σ : V ≃ W) (c : C)
    (i j : W) :
    ((G.reindex σ).ofColor c).Adj i j ↔ (G.ofColor c).Adj (σ.symm i) (σ.symm j) := .rfl

@[simp]
theorem reindex_def {W : Type*} (G : ColoredDigraph V C) (σ : V ≃ W) :
    G.reindex σ = ⟨fun c ↦ ⟨fun i j ↦ (G.ofColor c).Adj (σ.symm i) (σ.symm j)⟩⟩ := rfl

end Core

end ColoredDigraph

/-! ### Linear subdigraphs and singularity predicates -/

namespace LinearSubdigraph

section Core

variable {V R : Type*}

/-- The weight of a linear subdigraph represented by a permutation `σ` in matrix `A`. -/
def permWeight [Fintype V] [CommMonoid R] (A : Matrix V V R) (σ : Equiv.Perm V) : R :=
  ∏ v : V, A v (σ v)

/-- The finite set of all vertices lying in the same cycle of `σ` as `v`. -/
noncomputable def sameCycleFinset [Fintype V] (σ : Equiv.Perm V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (σ.SameCycle v)

@[simp]
theorem mem_sameCycleFinset [Fintype V] {σ : Equiv.Perm V} {v w : V} :
    w ∈ sameCycleFinset σ v ↔ σ.SameCycle v w := by
  classical
  simp [sameCycleFinset]

/-- The minimum vertex in the cycle of `v` under `σ`. -/
noncomputable def cycleMin [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) (v : V) : V :=
  (sameCycleFinset σ v).min' ⟨v, mem_sameCycleFinset.mpr (Equiv.Perm.SameCycle.refl σ v)⟩

/-- The maximum vertex in the cycle of `v` under `σ`. -/
noncomputable def cycleMax [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) (v : V) : V :=
  (sameCycleFinset σ v).max' ⟨v, mem_sameCycleFinset.mpr (Equiv.Perm.SameCycle.refl σ v)⟩

/-- The list of distinct vertices in the cycle of `v` under `σ`, ordered from `cycleMin σ v`. -/
noncomputable def permCycleVertices [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) (v : V) :
    List V :=
  List.ofFn fun k : Fin (sameCycleFinset σ v).card ↦ (σ ^ (k : ℕ)) (cycleMin σ v)

/-- The standard representation of the cycle of `v` under `σ`. -/
noncomputable def permCycleStd [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) (v : V) : List V :=
  permCycleVertices σ v ++ [cycleMin σ v]

/-- A list `l` is a vertex-increasing path (`2 ≤ l.length` and strictly increasing). -/
def IsIncreasingPath [LT V] (l : List V) : Prop :=
  2 ≤ l.length ∧ l.IsChain (· < ·)

@[grind =]
theorem isIncreasingPath_iff [LT V] {l : List V} :
    IsIncreasingPath l ↔ 2 ≤ l.length ∧ l.IsChain (· < ·) := Iff.rfl

/-- A list `l` is a vertex-decreasing path (`2 ≤ l.length` and strictly decreasing). -/
def IsDecreasingPath [LT V] (l : List V) : Prop :=
  2 ≤ l.length ∧ l.IsChain (· > ·)

@[grind =]
theorem isDecreasingPath_iff [LT V] {l : List V} :
    IsDecreasingPath l ↔ 2 ≤ l.length ∧ l.IsChain (· > ·) := Iff.rfl

/-- A vertex `w` is a corner point of an IDI path `v_i I j D w I v_l` in `permCycleStd σ w`. -/
def IsIDICorner [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) (w : V) : Prop :=
  ∃ (p1 : List V) (j : V) (p2 p3 : List V),
    IsIncreasingPath (p1 ++ [j]) ∧
    IsDecreasingPath (j :: p2 ++ [w]) ∧
    IsIncreasingPath (w :: p3) ∧
    (p1 ++ j :: p2 ++ w :: p3) <:+: permCycleStd σ w

/-- A vertex `w` is enclosed by the cycle of `v` in `σ`. -/
def IsEnclosedBy [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) (v w : V) : Prop :=
  ¬ σ.SameCycle v w ∧ σ w ≠ w ∧ cycleMin σ v < w ∧ w < cycleMax σ v

/-- A vertex `w` is a point of singularity of the cycle of `v` in `σ`. -/
def IsPointOfSingularity [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) (v w : V) : Prop :=
  IsEnclosedBy σ v w ∨ (σ.SameCycle v w ∧ IsIDICorner σ w)

/-- The cycle of `v` in `σ` is singular if it admits at least one point of singularity. -/
def IsSingularCycle [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) (v : V) : Prop :=
  ∃ w : V, IsPointOfSingularity σ v w

/-- A linear subdigraph `σ` is complex if it has an enclosed vertex or an IDI corner. -/
def IsComplex [Fintype V] [LinearOrder V] (σ : Equiv.Perm V) : Prop :=
  (∃ v w : V, IsEnclosedBy σ v w) ∨ (∃ w : V, IsIDICorner σ w)

end Core

end LinearSubdigraph

/-! ### Word algebra definitions -/

namespace ColoredDigraph

section WordCore

variable {V C : Type*}

/-- A word `w` in the free monoid over `V × C` is *nice* if its vertex indices strictly increase.
-/
def IsNiceWord [LT V] (w : FreeMonoid (V × C)) : Prop :=
  (w.toList.map Prod.fst).IsChain (· < ·)

@[grind =]
theorem isNiceWord_iff [LT V] {w : FreeMonoid (V × C)} :
    IsNiceWord w ↔ (w.toList.map Prod.fst).IsChain (· < ·) := .rfl

/-- An ordered pair `(a, b)` of letters in `V × C` is a *bad pair* for `G`. -/
def IsBadPair [LT V] (G : ColoredDigraph V C) (a b : V × C) : Prop :=
  a.1 < b.1 ∧ ¬ (G.ofColor a.2).Adj a.1 b.1

@[simp, grind =]
theorem isBadPair_iff [LT V] {G : ColoredDigraph V C} {a b : V × C} :
    IsBadPair G a b ↔ a.1 < b.1 ∧ ¬ (G.ofColor a.2).Adj a.1 b.1 := .rfl

/-- A word `w` is *best* for `G` if it is nice and contains no consecutive bad pair of `G`. -/
def IsBestWord [LT V] (G : ColoredDigraph V C) (w : FreeMonoid (V × C)) : Prop :=
  IsNiceWord w ∧ w.toList.IsChain (fun a b ↦ ¬ IsBadPair G a b)

@[grind =]
theorem isBestWord_iff [LT V] {G : ColoredDigraph V C} {w : FreeMonoid (V × C)} :
    IsBestWord G w ↔ IsNiceWord w ∧ w.toList.IsChain (fun a b ↦ ¬ IsBadPair G a b) := .rfl

/-- Ring homomorphism evaluating elements of `ℤ[FreeMonoid (V × C)]` in `R`. -/
noncomputable def wordEvalHom {R : Type*} [CommRing R] (x : V → C → R) :
    MonoidAlgebra ℤ (FreeMonoid (V × C)) →+* R :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom R)
    (FreeMonoid.lift fun p : V × C ↦ x p.1 p.2) (fun _ _ ↦ Commute.all _ _)

/-- The finite set of positions `i < w.toList.length - 1` where `(w.toList[i], w.toList[i + 1])`
is a bad pair of `G`. -/
noncomputable def badPositions [LT V] (G : ColoredDigraph V C) (w : FreeMonoid (V × C)) :
    Finset ℕ := by
  classical
  exact (Finset.range (w.toList.length - 1)).filter fun i ↦
    ∃ h : i + 1 < w.toList.length, IsBadPair G w.toList[i] w.toList[i + 1]

@[simp, grind =]
theorem mem_badPositions [LT V] {G : ColoredDigraph V C} {w : FreeMonoid (V × C)} {i : ℕ} :
    i ∈ badPositions G w ↔
      ∃ h : i + 1 < w.toList.length, IsBadPair G w.toList[i] w.toList[i + 1] := by
  classical
  simp only [badPositions, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨h, hbad⟩ ↦ ⟨Nat.lt_pred_iff.mpr h, h, hbad⟩⟩

end WordCore

end ColoredDigraph

end

end Papers.arxiv_2204_03367
