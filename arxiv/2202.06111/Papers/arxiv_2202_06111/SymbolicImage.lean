module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Benjamin Decardi-Nelson and Jinfeng Liu, "An efficient implementation of graph-based invariant
set algorithm for constrained nonlinear dynamical systems", arXiv:2202.06111 (v1),
https://arxiv.org/abs/2202.06111. Original paper copyright (c) 2022 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2202_06111.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Symbolic Image Digraph, Admissible Paths, Epsilon-Orbits, and Non-Leaving Cells

Formalization of Section 2.2, Section 2.3, and Section 2.4 of Benjamin Decardi-Nelson and
Jinfeng Liu, *An efficient implementation of graph-based invariant set algorithm for constrained
nonlinear dynamical systems* (`arXiv:2202.06111v1`):

1. **Difference inclusion and symbolic image (`symbolicImage`)**:
   one-step feasible set `stepImage f U x = {f x u | u ∈ U}`, cell image
   `cellImage f U B = {f x u | x ∈ B, u ∈ U}`, and directed graph `symbolicImage f U C` on
   the cells of a finite covering `C` with arc `B₁ → B₂` iff `B₂ ∩ F(B₁) ≠ ∅`.
2. **Admissible paths, out-degree, and `ε`-orbits**:
   infinite admissible paths `IsAdmissiblePath`, finite maximal admissible paths
   `IsFiniteAdmissiblePath` ending at zero out-degree (`Digraph.outDegree`), `IsEpsOrbit`, the
   path-to-`ε`-orbit correspondence (`|f(x_k, u_k) - x_{k+1}| ≤ diam(z_{k+1}) < ε`), and the
   converse embedding of exact controlled trajectories into admissible paths.
3. **Zero out-degree exit and non-leaving cells (`nonLeavingCells`)**:
   exit of trajectories from zero out-degree cells (`F(B) ∩ R_X = ∅`), nontrivial strongly
   connected components (`IsNontrivialSCC`), forward non-leaving cells
   `nonLeavingCells f U C`, characterization via paths to nontrivial SCCs and infinite admissible
   paths, closed neighborhood outer-approximation `R_X ⊆ I⁺(G)` (both in the subspace topology
   of `X` and in ambient `ℝⁿ` when `R_X ⊆ interior (coveringUnion C)`), specialization to the
   unique-SCC formula `nonLeavingCellsOfSCC`, and explicit `C^∞` counterexamples to literal
   single-largest-SCC and loop-free readings.
4. **Asymptotic complexity bounds**:
   operation-count models for cell subdivision (`O(n_c)`), R*-tree graph construction
   (`O(n_c log n_c + |E|)`), and graph analysis (`O(|V| + |E|)`).

## Main declarations

- **Symbolic image & paths**: `stepImage`, `cellImage`, `symbolicImage`, `IsAdmissiblePath`,
  `IsFiniteAdmissiblePath`, `isFiniteAdmissiblePath_iff_outDegree_zero`,
  `outDegree_pos_of_isAdmissiblePath`, `IsEpsOrbit`, `exists_epsOrbit_of_isAdmissiblePath`,
  `exists_isAdmissiblePath_of_trajectory`.
- **Graph analysis & outer approximation**: `exit_of_outDegree_zero`, `IsNontrivialSCC`,
  `nonLeavingCells`, `mem_nonLeavingCells_iff_exists_isNontrivial`,
  `nonLeavingCells_of_isNontrivial`, `nonLeavingCells_of_reflTransGen`,
  `subset_coveringUnion_nonLeavingCells`, `coveringUnion_nonLeavingCells_mem_nhdsSet_within`,
  `coveringUnion_nonLeavingCells_mem_nhdsSet_of_subset_interior`, `nonLeavingCellsOfSCC`,
  `nonLeavingCells_eq_nonLeavingCellsOfSCC_of_unique`.
- **Source discrepancy witnesses & complexity**: `counterexample_literal_nonLeaving_smooth`,
  `counterexample_literal_largestSCC_no_infinite_path`, `subdivideWork_isBigO`,
  `graphConstructionCost_isBigO`, `graphAnalysisCost_isBigO`.

## Source correspondence

- `main.tex` (`arXiv:2202.06111v1`):
  - Section 2.2 (, ,
    Definition 1, Definition 2 , Definition 3, Definition 4,
    lines 138–178).
  - Section 2.3 (Definition 5 , Definition 6 ,
    Proposition 1 , lines 198–230).
  - Section 2.4 (, lines 262–295).

## Formalization Notes

- Definition 6 and Proposition 1 (,
  parts (i) and (iii)) restrict `I⁺(G)` to vertices reaching a *single largest* strongly connected
  component subgraph `G_s`:
  1. When `G` has no cycles (every SCC is a loop-free singleton, e.g. `f(x, u) = x + 2` on
     `[0, 1]`), no vertex of `G_s` has an infinite admissible path
     (`counterexample_literal_largestSCC_no_infinite_path`).
  2. When `G` has multiple nontrivial SCCs (e.g. a size-2 SCC and a disjoint size-1 fixed-point SCC
     for a degree-4 polynomial map on `[0, 4]`), the unique largest SCC misses the second invariant
     component, so literal `I⁺(G)` omits vertices with infinite admissible paths and fails to cover
     `R_X` (`counterexample_literal_nonLeaving_smooth`).
  Defining `nonLeavingCells f U C` via all nontrivial SCCs (SCCs containing at least one directed
  edge) restores Proposition 1(i)–(iii) in full generality and agrees with the single-SCC formula
  whenever `G` has a unique nontrivial SCC (`nonLeavingCells_eq_nonLeavingCellsOfSCC_of_unique`).
- Proposition 1(iii) also refers to `R_X` as the "largest forward invariant set" in `X` instead of
  the largest control invariant set `R_X`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Relation Set
open scoped Topology

namespace Papers.arxiv_2202_06111

/-! ### 1. Difference Inclusion, Symbolic Image, Admissible Paths, and Epsilon-Orbits -/

section SymbolicImage

variable {n m : ℕ}
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
variable (U : Set (EuclideanSpace ℝ (Fin m)))

/-- One-step feasible image `F(x) = {f(x, u) | u ∈ U}` of the controlled difference inclusion. -/
def stepImage (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ u ∈ U, f x u = y}

/-- Definitional characterization of `stepImage`. -/
theorem stepImage_def (x : EuclideanSpace ℝ (Fin n)) :
    stepImage f U x = {y | ∃ u ∈ U, f x u = y} :=
  rfl

/-- Membership characterization for `stepImage`. -/
@[simp, grind =]
theorem mem_stepImage_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {x y : EuclideanSpace ℝ (Fin n)} :
    y ∈ stepImage f U x ↔ ∃ u ∈ U, f x u = y :=
  Iff.rfl

/-- One-step feasible image `F(B) = {f(x, u) | x ∈ B, u ∈ U}` of a closed cell `B`. -/
def cellImage (B : BoxIntegral.Box (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ x ∈ closedBoxSet B, y ∈ stepImage f U x}

/-- Definitional characterization of `cellImage`. -/
theorem cellImage_def (B : BoxIntegral.Box (Fin n)) :
    cellImage f U B = {y | ∃ x ∈ closedBoxSet B, y ∈ stepImage f U x} :=
  rfl

/-- Membership characterization for `cellImage`. -/
@[simp, grind =]
theorem mem_cellImage_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {B : BoxIntegral.Box (Fin n)} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ cellImage f U B ↔ ∃ x ∈ closedBoxSet B, ∃ u ∈ U, f x u = y :=
  Iff.rfl

/-- The symbolic image `G = (V, E)` of `x⁺ = f(x, u)` with respect to a finite covering `C`,
having vertices `{B // B ∈ C}` and a directed arc `B₁ → B₂` iff `B₂ ∩ F(B₁) ≠ ∅`. -/
def symbolicImage (C : Finset (BoxIntegral.Box (Fin n))) : Digraph C where
  Adj B₁ B₂ := (closedBoxSet B₂.1 ∩ cellImage f U B₁.1).Nonempty

/-- Definitional characterization of adjacency in `symbolicImage`. -/
theorem symbolicImage_adj_def (C : Finset (BoxIntegral.Box (Fin n))) (B₁ B₂ : C) :
    (symbolicImage f U C).Adj B₁ B₂ = (closedBoxSet B₂.1 ∩ cellImage f U B₁.1).Nonempty :=
  rfl

/-- Adjacency characterization for `symbolicImage`. -/
@[simp, grind =]
theorem symbolicImage_adj_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {C : Finset (BoxIntegral.Box (Fin n))} {B₁ B₂ : C} :
    (symbolicImage f U C).Adj B₁ B₂ ↔
      ∃ x ∈ closedBoxSet B₁.1, ∃ u ∈ U, f x u ∈ closedBoxSet B₂.1 := by
  rw [symbolicImage_adj_def]
  constructor
  · rintro ⟨y, hy₂, x, hx, u, hu, rfl⟩
    exact ⟨x, hx, u, hu, hy₂⟩
  · rintro ⟨x, hx, u, hu, hy₂⟩
    exact ⟨f x u, hy₂, x, hx, u, hu, rfl⟩

end SymbolicImage

section PathsAndOrbits

/-- An infinite admissible path `{z_k}_{k ∈ ℕ}` in a directed graph `D`. -/
def IsAdmissiblePath {V : Type*} (D : Digraph V) (z : ℕ → V) : Prop :=
  ∀ k : ℕ, D.Adj (z k) (z (k + 1))

/-- Definitional characterization of `IsAdmissiblePath`. -/
theorem isAdmissiblePath_def {V : Type*} (D : Digraph V) (z : ℕ → V) :
    IsAdmissiblePath D z = ∀ k : ℕ, D.Adj (z k) (z (k + 1)) :=
  rfl

/-- Step characterization of `IsAdmissiblePath`. -/
@[simp, grind =]
theorem isAdmissiblePath_iff {V : Type*} {D : Digraph V} {z : ℕ → V} :
    IsAdmissiblePath D z ↔ ∀ k : ℕ, D.Adj (z k) (z (k + 1)) :=
  Iff.rfl

/-- Shifting an infinite admissible path forward yields an infinite admissible path. -/
theorem IsAdmissiblePath.shift {V : Type*} {D : Digraph V} {z : ℕ → V}
    (hz : IsAdmissiblePath D z) (m : ℕ) :
    IsAdmissiblePath D (fun k ↦ z (m + k)) := fun k ↦ by
  simpa [Nat.add_assoc] using hz (m + k)

/-- A finite maximal admissible path `(z_0, ..., z_m)` in a directed graph `D`, terminating at a
sink vertex `z_m` with no outgoing arcs. -/
def IsFiniteAdmissiblePath {V : Type*} (D : Digraph V) (m : ℕ) (z : Fin (m + 1) → V) : Prop :=
  (∀ k : Fin m, D.Adj (z k.castSucc) (z k.succ)) ∧ ∀ w : V, ¬ D.Adj (z (Fin.last m)) w

/-- Definitional characterization of `IsFiniteAdmissiblePath`. -/
theorem isFiniteAdmissiblePath_def {V : Type*} (D : Digraph V) (m : ℕ) (z : Fin (m + 1) → V) :
    IsFiniteAdmissiblePath D m z =
      ((∀ k : Fin m, D.Adj (z k.castSucc) (z k.succ)) ∧
        ∀ w : V, ¬ D.Adj (z (Fin.last m)) w) :=
  rfl

/-- Characterization of `IsFiniteAdmissiblePath` on a finite vertex type via `Digraph.outDegree`. -/
theorem isFiniteAdmissiblePath_iff_outDegree_zero {V : Type*} [Fintype V]
    (D : Digraph V) (m : ℕ) (z : Fin (m + 1) → V) :
    IsFiniteAdmissiblePath D m z ↔
      (∀ k : Fin m, D.Adj (z k.castSucc) (z k.succ)) ∧ D.outDegree (z (Fin.last m)) = 0 := by
  rw [isFiniteAdmissiblePath_def, Digraph.outDegree_eq_zero_iff]

/-- Every vertex on an infinite admissible path has strictly positive out-degree. -/
theorem outDegree_pos_of_isAdmissiblePath {V : Type*} [Fintype V] {D : Digraph V}
    {z : ℕ → V} (hz : IsAdmissiblePath D z) (k : ℕ) :
    0 < D.outDegree (z k) :=
  Digraph.outDegree_pos_iff.mpr ⟨z (k + 1), hz k⟩

/-- For `ε > 0`, an `ε`-orbit of `x⁺ = f(x, u)` in `X` under controls `U` is a sequence
`{x_k}_{k ∈ ℕ}` in `X` admitting `u_k ∈ U` with `dist (f (x k) u_k) (x (k + 1)) < ε` for all `k`. -/
def IsEpsOrbit {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (ε : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ, x k ∈ X ∧ ∃ u ∈ U, dist (f (x k) u) (x (k + 1)) < ε

/-- Definitional characterization of `IsEpsOrbit`. -/
theorem isEpsOrbit_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (ε : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsEpsOrbit f X U ε x =
      ∀ k : ℕ, x k ∈ X ∧ ∃ u ∈ U, dist (f (x k) u) (x (k + 1)) < ε :=
  rfl

/-- Every infinite admissible path `{z_k}` on `symbolicImage f U C` yields sequences `x_k ∈ z_k`
and `u_k ∈ U` satisfying `dist (f (x k) (u k)) (x (k + 1)) ≤ diam(z_{k+1})`, hence an
`ε`-orbit in `X` whenever `coveringUnion C ⊆ X` and `coveringDiam C < ε`. -/
theorem exists_sequence_dist_le_diam_of_isAdmissiblePath {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    {C : Finset (BoxIntegral.Box (Fin n))}
    {z : ℕ → C} (hz : IsAdmissiblePath (symbolicImage f U C) z) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)),
      ∀ k : ℕ, x k ∈ closedBoxSet (z k).1 ∧ u k ∈ U ∧
        dist (f (x k) (u k)) (x (k + 1)) ≤ Metric.diam (closedBoxSet (z (k + 1)).1) := by
  classical
  have hstep : ∀ k : ℕ,
      ∃ xk ∈ closedBoxSet (z k).1, ∃ uk ∈ U, f xk uk ∈ closedBoxSet (z (k + 1)).1 :=
    fun k ↦ symbolicImage_adj_iff.mp (hz k)
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ Classical.choose (hstep k)
  let u : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦
    Classical.choose (Classical.choose_spec (hstep k)).2
  refine ⟨x, u, fun k ↦ ?_⟩
  have hk := Classical.choose_spec (hstep k)
  have huk := Classical.choose_spec hk.2
  have hk1 := Classical.choose_spec (hstep (k + 1))
  refine ⟨hk.1, huk.1, ?_⟩
  exact Metric.dist_le_diam_of_mem (isBounded_closedBoxSet (z (k + 1)).1) huk.2 hk1.1

/-- Path-to-`ε`-orbit correspondence: an infinite admissible path on `symbolicImage f U C`
with `coveringUnion C ⊆ X` and `coveringDiam C < ε` induces an `ε`-orbit of `x⁺ = f(x, u)` in `X`
with `dist (f (x k) u_k) (x (k + 1)) ≤ diam(z_{k+1}) < ε`. -/
theorem exists_epsOrbit_of_isAdmissiblePath {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {C : Finset (BoxIntegral.Box (Fin n))} (hCX : coveringUnion C ⊆ X)
    {ε : ℝ} (hε : coveringDiam C < ε)
    {z : ℕ → C} (hz : IsAdmissiblePath (symbolicImage f U C) z) :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k : ℕ, x k ∈ closedBoxSet (z k).1) ∧ IsEpsOrbit f X U ε x := by
  obtain ⟨x, u, hseq⟩ := exists_sequence_dist_le_diam_of_isAdmissiblePath f U hz
  refine ⟨x, fun k ↦ (hseq k).1, fun k ↦ ?_⟩
  have hx_mem : x k ∈ X := hCX (mem_coveringUnion_iff.mpr ⟨(z k).1, (z k).2, (hseq k).1⟩)
  have hdist_lt : dist (f (x k) (u k)) (x (k + 1)) < ε :=
    (hseq k).2.2.trans_lt ((diam_le_coveringDiam (z (k + 1)).2).trans_lt hε)
  exact ⟨hx_mem, u k, (hseq k).2.1, hdist_lt⟩

/-- Trajectory-to-path correspondence: every infinite controlled trajectory `{x_k}` in `X`
covered by `C` (`X ⊆ coveringUnion C`) induces an infinite admissible path `{z_k}` on
`symbolicImage f U C` with `x_k ∈ z_k`. -/
theorem exists_isAdmissiblePath_of_trajectory {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {C : Finset (BoxIntegral.Box (Fin n))} (hXC : X ⊆ coveringUnion C)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (htraj : ∀ k : ℕ, x k ∈ X ∧ u k ∈ U ∧ x (k + 1) = f (x k) (u k)) :
    ∃ z : ℕ → C,
      (∀ k : ℕ, x k ∈ closedBoxSet (z k).1) ∧ IsAdmissiblePath (symbolicImage f U C) z := by
  classical
  have hcov : ∀ k : ℕ, ∃ B : C, x k ∈ closedBoxSet B.1 := by
    intro k
    obtain ⟨B, hBC, hxB⟩ := mem_coveringUnion_iff.mp (hXC (htraj k).1)
    exact ⟨⟨B, hBC⟩, hxB⟩
  let z : ℕ → C := fun k ↦ Classical.choose (hcov k)
  have hz_mem : ∀ k : ℕ, x k ∈ closedBoxSet (z k).1 := fun k ↦ Classical.choose_spec (hcov k)
  refine ⟨z, hz_mem, fun k ↦ ?_⟩
  rw [symbolicImage_adj_iff]
  exact ⟨x k, hz_mem k, u k, (htraj k).2.1, (htraj k).2.2 ▸ hz_mem (k + 1)⟩

end PathsAndOrbits

/-! ### 2. Zero Out-Degree Exit, Strongly Connected Components, and Non-Leaving Cells -/

section NonLeavingCells

/-- Zero out-degree exit property: if a cell `B` of `symbolicImage f U C` has out-degree `0`, then
`F(B)` is disjoint from `coveringUnion C`. Whenever `C` covers `R_X`, `F(B) ∩ R_X = ∅` and no
point of `B` lies in `R_X`; if moreover `C` covers `X`, every trajectory from `B` exits `X` in
one step. -/
theorem exit_of_outDegree_zero {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (C : Finset (BoxIntegral.Box (Fin n)))
    (B : C) (hdeg : (symbolicImage f U C).outDegree B = 0) :
    Disjoint (cellImage f U B.1) (coveringUnion C) ∧
      (largestControlInvariantSet f X U ⊆ coveringUnion C →
        Disjoint (cellImage f U B.1) (largestControlInvariantSet f X U) ∧
        Disjoint (closedBoxSet B.1) (largestControlInvariantSet f X U)) ∧
      (X ⊆ coveringUnion C →
        ∀ x ∈ closedBoxSet B.1, ∀ u ∈ U, f x u ∉ X) := by
  have hnoadj : ∀ B' : C, ¬ (symbolicImage f U C).Adj B B' :=
    Digraph.outDegree_eq_zero_iff.mp hdeg
  have hdisjC : Disjoint (cellImage f U B.1) (coveringUnion C) := by
    rw [Set.disjoint_left]
    rintro y ⟨x, hx, u, hu, rfl⟩ hyC
    rcases mem_coveringUnion_iff.mp hyC with ⟨B', hB'C, hyB'⟩
    exact hnoadj ⟨B', hB'C⟩ (symbolicImage_adj_iff.mpr ⟨x, hx, u, hu, hyB'⟩)
  refine ⟨hdisjC, fun hRC ↦ ?_, fun hXC x hx u hu hfx ↦ ?_⟩
  · have hdisjR : Disjoint (cellImage f U B.1) (largestControlInvariantSet f X U) :=
      hdisjC.mono_right hRC
    refine ⟨hdisjR, Set.disjoint_left.mpr fun x hxB hxR ↦ ?_⟩
    obtain ⟨u, hu, hfu⟩ := exists_step_mem_largestControlInvariantSet f X U hxR
    exact Set.disjoint_left.mp hdisjR ⟨x, hxB, u, hu, rfl⟩ hfu
  · exact Set.disjoint_left.mp hdisjC ⟨x, hx, u, hu, rfl⟩ (hXC hfx)

/-- A strongly connected component `K` of a directed graph `D` is nontrivial if it contains at
least one directed arc `(u, w)` with `u, w ∈ K.carrier` (equivalently, either `|K| ≥ 2` or its
unique vertex carries a self-loop). -/
def IsNontrivialSCC {V : Type*} {D : Digraph V} (K : D.SCC) : Prop :=
  ∃ u ∈ K.carrier, ∃ w ∈ K.carrier, D.Adj u w

/-- Definitional characterization of `IsNontrivialSCC`. -/
theorem isNontrivialSCC_def {V : Type*} {D : Digraph V} (K : D.SCC) :
    IsNontrivialSCC K = ∃ u ∈ K.carrier, ∃ w ∈ K.carrier, D.Adj u w :=
  rfl

/-- Membership characterization for `IsNontrivialSCC`. -/
@[simp, grind =]
theorem isNontrivialSCC_iff {V : Type*} {D : Digraph V} {K : D.SCC} :
    IsNontrivialSCC K ↔ ∃ u ∈ K.carrier, ∃ w ∈ K.carrier, D.Adj u w :=
  Iff.rfl

/-- An SCC containing two distinct vertices is automatically nontrivial. -/
theorem isNontrivialSCC_of_ne {V : Type*} {D : Digraph V} {K : D.SCC}
    {u v : V} (hu : u ∈ K.carrier) (hv : v ∈ K.carrier) (hne : u ≠ v) :
    IsNontrivialSCC K := by
  have huv : ReflTransGen D.Adj u v := Digraph.SCC.reflTransGen_of_mem_carrier hu hv
  cases huv with
  | refl => exact (hne rfl).elim
  | @tail y _ huy hyv =>
    have hy : y ∈ K.carrier :=
      Digraph.SCC.mem_carrier_of_reflTransGen_between hu hv huy (.single hyv)
    exact ⟨y, hy, v, hv, hyv⟩

/-- An SCC containing a vertex with a self-loop is nontrivial. -/
theorem isNontrivialSCC_of_adj_self {V : Type*} {D : Digraph V} {K : D.SCC}
    {u : V} (hu : u ∈ K.carrier) (hself : D.Adj u u) :
    IsNontrivialSCC K :=
  ⟨u, hu, u, hu, hself⟩

/-- On a finite vertex type, every nontrivial SCC has cardinality at least `2` if it is loopless. -/
theorem two_le_card_finset_of_isNontrivialSCC_of_loopless {V : Type*} [Fintype V]
    {D : Digraph V} {K : D.SCC} (hK : IsNontrivialSCC K) (hloop : ∀ v ∈ K.carrier, ¬ D.Adj v v) :
    2 ≤ K.finset.card := by
  rcases hK with ⟨u, hu, w, hw, huw⟩
  have hne : u ≠ w := fun heq ↦ hloop u hu (heq ▸ huw)
  exact Finset.one_lt_card.mpr
    ⟨u, Digraph.SCC.mem_finset.mpr hu, w, Digraph.SCC.mem_finset.mpr hw, hne⟩

/-- On a finite vertex type, every SCC of cardinality at least `2` is nontrivial. -/
theorem isNontrivialSCC_of_two_le_card_finset {V : Type*} [Fintype V]
    {D : Digraph V} {K : D.SCC} (hcard : 2 ≤ K.finset.card) :
    IsNontrivialSCC K := by
  obtain ⟨u, hu, w, hw, hne⟩ := Finset.one_lt_card.mp hcard
  exact isNontrivialSCC_of_ne
    (Digraph.SCC.mem_finset.mp hu) (Digraph.SCC.mem_finset.mp hw) hne

/-- The set of non-leaving cells `I⁺(G)` of a symbolic image `G`: cells admitting an infinite
forward admissible path in `G` (proved below to coincide on finite graphs with the union of
all nontrivial SCCs of `G` and all vertices with a directed path to a nontrivial SCC). -/
def nonLeavingCells {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (C : Finset (BoxIntegral.Box (Fin n))) : Finset (BoxIntegral.Box (Fin n)) := by
  classical
  exact (C.attach.filter fun B ↦
    ∃ z : ℕ → C, z 0 = B ∧ IsAdmissiblePath (symbolicImage f U C) z).map
      ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional characterization of `nonLeavingCells`. -/
theorem nonLeavingCells_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (C : Finset (BoxIntegral.Box (Fin n))) :
    nonLeavingCells f U C = by
      classical
      exact (C.attach.filter fun B ↦
        ∃ z : ℕ → C, z 0 = B ∧ IsAdmissiblePath (symbolicImage f U C) z).map
          ⟨Subtype.val, Subtype.val_injective⟩ :=
  rfl

/-- Membership characterization for `nonLeavingCells`. -/
@[simp, grind =]
theorem mem_nonLeavingCells_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {C : Finset (BoxIntegral.Box (Fin n))} {B : BoxIntegral.Box (Fin n)} :
    B ∈ nonLeavingCells f U C ↔
      ∃ (hB : B ∈ C) (z : ℕ → C), z 0 = ⟨B, hB⟩ ∧ IsAdmissiblePath (symbolicImage f U C) z := by
  classical
  simp only [nonLeavingCells, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists]
  constructor
  · rintro ⟨B', hB', ⟨z, hz0, hz⟩, rfl⟩
    exact ⟨hB', z, hz0, hz⟩
  · rintro ⟨hB, z, hz0, hz⟩
    exact ⟨B, hB, ⟨z, hz0, hz⟩, rfl⟩

/-- Every cell in `nonLeavingCells f U C` belongs to `C`. -/
theorem nonLeavingCells_subset {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (C : Finset (BoxIntegral.Box (Fin n))) :
    nonLeavingCells f U C ⊆ C := fun _ hB ↦ (mem_nonLeavingCells_iff.mp hB).1

private lemma exists_fin_walk_of_reflTransGen {V : Type*} {D : Digraph V} {v w : V}
    (h : ReflTransGen D.Adj v w) :
    ∃ (n : ℕ) (f : Fin (n + 1) → V),
      f 0 = v ∧ f (Fin.last n) = w ∧ ∀ i : Fin n, D.Adj (f i.castSucc) (f i.succ) := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ v, rfl, rfl, fun i ↦ i.elim0⟩
  | @tail a b _ hab ih =>
    obtain ⟨n, f, rfl, rfl, hadj⟩ := ih
    refine ⟨n + 1, fun i ↦ if h : i.val < n + 1 then f ⟨i.val, h⟩ else b, rfl, ?_, fun i ↦ ?_⟩
    · simp
    · dsimp only
      by_cases hi : i.val < n
      · rw [dite_eq_left (by simp; omega), dite_eq_left (by simp; omega)]
        exact hadj ⟨i.val, hi⟩
      · have hin : i.val = n := by omega
        have hcast : (⟨(i.castSucc : Fin (n + 2)).val, by simp; omega⟩ : Fin (n + 1)) =
            Fin.last n := by
          ext; simp [hin]
        rw [dite_eq_left (by simp; omega),
          dite_eq_right (fun h ↦ by simp at h; omega), hcast]
        exact hab

private lemma exists_positive_walk_in_nontrivial_scc {V : Type*} {D : Digraph V}
    {K : D.SCC} (hK : IsNontrivialSCC K) (v : V) (hv : v ∈ K.carrier) :
    ∃ (L : ℕ) (w : Fin (L + 2) → V),
      w 0 = v ∧ w (Fin.last (L + 1)) = v ∧
      ∀ i : Fin (L + 1), D.Adj (w i.castSucc) (w i.succ) := by
  rcases hK with ⟨a, ha, b, hb, hab⟩
  obtain ⟨m₁, f₁, hf₁0, hf₁last, hadj₁⟩ :=
    exists_fin_walk_of_reflTransGen (Digraph.SCC.reflTransGen_of_mem_carrier hv ha)
  obtain ⟨m₂, f₂, hf₂0, hf₂last, hadj₂⟩ :=
    exists_fin_walk_of_reflTransGen (Digraph.SCC.reflTransGen_of_mem_carrier hb hv)
  refine ⟨m₁ + m₂, fun i ↦ if h : i.val ≤ m₁ then f₁ ⟨i.val, by omega⟩
    else f₂ ⟨i.val - (m₁ + 1), by omega⟩, ?_, ?_, fun i ↦ ?_⟩
  · simpa using hf₁0
  · dsimp only
    rw [dite_eq_right (fun h ↦ by simp at h)]
    have hidx : (⟨(Fin.last (m₁ + m₂ + 1)).val - (m₁ + 1), by simp⟩ : Fin (m₂ + 1)) =
        Fin.last m₂ := by
      ext; simp
    rw [hidx, hf₂last]
  · dsimp only
    by_cases hi₁ : i.val < m₁
    · rw [dite_eq_left (by simp; omega), dite_eq_left (by simp; omega)]
      exact hadj₁ ⟨i.val, hi₁⟩
    · by_cases hi_eq : i.val = m₁
      · have h0 : (⟨(i.castSucc : Fin (m₁ + m₂ + 2)).val, by simp; omega⟩ : Fin (m₁ + 1)) =
            Fin.last m₁ := by
          ext; simp [hi_eq]
        have h1 : (⟨(i.succ : Fin (m₁ + m₂ + 2)).val - (m₁ + 1), by simp; omega⟩ : Fin (m₂ + 1)) =
            0 := by
          ext; simp [hi_eq]
        rw [dite_eq_left (by simp; omega),
          dite_eq_right (fun h ↦ by simp at h; omega), h0, h1, hf₁last, hf₂0]
        exact hab
      · have h1 : (⟨(i.succ : Fin (m₁ + m₂ + 2)).val - (m₁ + 1), by simp; omega⟩ : Fin (m₂ + 1)) =
            (⟨i.val - (m₁ + 1), by omega⟩ : Fin m₂).succ := by
          ext; simp; omega
        rw [dite_eq_right (fun h ↦ by simp at h; omega),
          dite_eq_right (fun h ↦ by simp at h; omega), h1]
        exact hadj₂ ⟨i.val - (m₁ + 1), by omega⟩

private lemma exists_infinite_path_from_walk_to_nontrivial {V : Type*} {D : Digraph V}
    {K : D.SCC} (hK : IsNontrivialSCC K) {v w : V} (hw : w ∈ K.carrier)
    (hvw : ReflTransGen D.Adj v w) :
    ∃ z : ℕ → V, z 0 = v ∧ IsAdmissiblePath D z := by
  obtain ⟨M, pref, hpref0, hpreflast, hprefadj⟩ := exists_fin_walk_of_reflTransGen hvw
  obtain ⟨L, cyc, hcyc0, hcyclast, hcycadj⟩ := exists_positive_walk_in_nontrivial_scc hK w hw
  let per : ℕ → V := fun t ↦ cyc ⟨t % (L + 1), Nat.lt_succ_of_lt (Nat.mod_lt t (Nat.succ_pos L))⟩
  have hper_adj : ∀ t : ℕ, D.Adj (per t) (per (t + 1)) := by
    intro t
    set r : ℕ := t % (L + 1)
    have hr : r < L + 1 := Nat.mod_lt t (Nat.succ_pos L)
    have hstep := hcycadj ⟨r, hr⟩
    have hleft : (⟨r, hr⟩ : Fin (L + 1)).castSucc =
        ⟨t % (L + 1), Nat.lt_succ_of_lt (Nat.mod_lt t (Nat.succ_pos L))⟩ := rfl
    have hright : cyc (⟨r, hr⟩ : Fin (L + 1)).succ = per (t + 1) := by
      by_cases hr1 : r + 1 < L + 1
      · have hmod1 : (t + 1) % (L + 1) = r + 1 := by
          rw [Nat.add_mod, show t % (L + 1) = r from rfl,
            Nat.mod_eq_of_lt (by omega : 1 < L + 1), Nat.mod_eq_of_lt hr1]
        congr 1
        ext
        exact hmod1.symm
      · have hr_eq : r + 1 = L + 1 := by omega
        have hmod1 : (t + 1) % (L + 1) = 0 := by
          rcases Nat.eq_zero_or_pos L with rfl | hL
          · omega
          · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L + 1),
              show t % (L + 1) = r from rfl, hr_eq, Nat.mod_self]
        have hlast_eq : (⟨r, hr⟩ : Fin (L + 1)).succ = Fin.last (L + 1) := by
          ext; exact hr_eq
        have hzero_eq : (⟨(t + 1) % (L + 1),
            Nat.lt_succ_of_lt (Nat.mod_lt (t + 1) (Nat.succ_pos L))⟩ : Fin (L + 2)) = 0 := by
          ext; exact hmod1
        rw [hlast_eq, hcyclast, ← hcyc0]
        simp only [per, hzero_eq]
    rw [hleft] at hstep
    rw [hright] at hstep
    exact hstep
  have hper0 : per 0 = w := by simpa [per] using hcyc0
  let z : ℕ → V := fun k ↦ if h : k ≤ M then pref ⟨k, by omega⟩ else per (k - M)
  refine ⟨z, by simp [z, hpref0], fun k ↦ ?_⟩
  dsimp only [z]
  by_cases hk : k < M
  · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    exact hprefadj ⟨k, hk⟩
  · by_cases heq : k = M
    · have h0 : (⟨k, by omega⟩ : Fin (M + 1)) = Fin.last M := by ext; exact heq
      have h1 : k + 1 - M = 1 := by omega
      rw [dite_eq_left (by omega), dite_eq_right (fun h ↦ by omega),
        h0, hpreflast, h1, ← hper0]
      exact hper_adj 0
    · have h1 : k + 1 - M = k - M + 1 := by omega
      rw [dite_eq_right (fun h ↦ by omega), dite_eq_right (fun h ↦ by omega), h1]
      exact hper_adj (k - M)

/-- Graph-theoretic characterization of `nonLeavingCells`: on the symbolic image `G`, a cell `B`
belongs to `nonLeavingCells f U C` if and only if `B` has a directed path in `G` to at least one
vertex of a nontrivial strongly connected component of `G`. -/
theorem mem_nonLeavingCells_iff_exists_isNontrivial {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {C : Finset (BoxIntegral.Box (Fin n))} {B : BoxIntegral.Box (Fin n)} :
    B ∈ nonLeavingCells f U C ↔
      ∃ (hB : B ∈ C) (K : (symbolicImage f U C).SCC), IsNontrivialSCC K ∧
        ∃ w ∈ K.carrier, ReflTransGen (symbolicImage f U C).Adj ⟨B, hB⟩ w := by
  rw [mem_nonLeavingCells_iff]
  constructor
  · rintro ⟨hB, z, hz0, hz⟩
    obtain ⟨a₀, b₀, hab₀, hzeq₀⟩ := Finite.exists_ne_map_eq_of_infinite z
    have hex : ∃ a b : ℕ, a < b ∧ z a = z b := by
      rcases lt_or_gt_of_ne hab₀ with hlt | hgt
      · exact ⟨a₀, b₀, hlt, hzeq₀⟩
      · exact ⟨b₀, a₀, hgt, hzeq₀.symm⟩
    obtain ⟨a, b, hab, hz_eq⟩ := hex
    have haz : ReflTransGen (symbolicImage f U C).Adj (z a) (z (a + 1)) := .single (hz a)
    have hza_eq : z (a + 1) = z a ∨ ReflTransGen (symbolicImage f U C).Adj (z (a + 1)) (z b) := by
      have hwalk : ∀ d : ℕ, ReflTransGen (symbolicImage f U C).Adj (z (a + 1)) (z (a + 1 + d)) := by
        intro d
        induction d with
        | zero => exact .refl
        | succ d ih =>
          rw [show a + 1 + (d + 1) = (a + 1 + d) + 1 by ring]
          exact ih.tail (hz (a + 1 + d))
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      have hbd : b = a + 1 + d := by omega
      right
      rw [hbd]
      exact hwalk d
    have hback : ReflTransGen (symbolicImage f U C).Adj (z (a + 1)) (z a) := by
      rcases hza_eq with hsame | hreach
      · rw [hsame]
      · exact hz_eq ▸ hreach
    have hsame_scc : (symbolicImage f U C).toSCC (z (a + 1)) = (symbolicImage f U C).toSCC (z a) :=
      Digraph.toSCC_eq_iff.mpr ⟨hback, haz⟩
    have hK : IsNontrivialSCC ((symbolicImage f U C).toSCC (z a)) :=
      ⟨z a, rfl, z (a + 1), hsame_scc, hz a⟩
    have hreach0 : ReflTransGen (symbolicImage f U C).Adj ⟨B, hB⟩ (z a) := by
      have hwalk0 : ∀ t : ℕ, ReflTransGen (symbolicImage f U C).Adj (z 0) (z t) := by
        intro t
        induction t with
        | zero => exact .refl
        | succ t ih => exact ih.tail (hz t)
      simpa [hz0] using hwalk0 a
    exact ⟨hB, (symbolicImage f U C).toSCC (z a), hK, z a, rfl, hreach0⟩
  · rintro ⟨hB, K, hK, w, hw, hreach⟩
    obtain ⟨z, hz0, hz⟩ := exists_infinite_path_from_walk_to_nontrivial hK hw hreach
    exact ⟨hB, z, hz0, hz⟩

/-- Every cell belonging to a nontrivial strongly connected component of `symbolicImage f U C`
lies in `nonLeavingCells f U C`. -/
theorem nonLeavingCells_of_isNontrivial {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {C : Finset (BoxIntegral.Box (Fin n))}
    {K : (symbolicImage f U C).SCC} (hK : IsNontrivialSCC K)
    {B : C} (hBK : B ∈ K.carrier) :
    B.1 ∈ nonLeavingCells f U C :=
  mem_nonLeavingCells_iff_exists_isNontrivial.mpr ⟨B.2, K, hK, B, hBK, .refl⟩

/-- Every cell having a directed path to a vertex in a nontrivial strongly connected component
of `symbolicImage f U C` lies in `nonLeavingCells f U C`. -/
theorem nonLeavingCells_of_reflTransGen {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {C : Finset (BoxIntegral.Box (Fin n))}
    {K : (symbolicImage f U C).SCC} (hK : IsNontrivialSCC K)
    {B w : C} (hw : w ∈ K.carrier)
    (hreach : ReflTransGen (symbolicImage f U C).Adj B w) :
    B.1 ∈ nonLeavingCells f U C :=
  mem_nonLeavingCells_iff_exists_isNontrivial.mpr ⟨B.2, K, hK, w, hw, hreach⟩

/-- Outer approximation inclusion: if `X ⊆ coveringUnion C`, then every point `x ∈ R_X`
belongs only to cells in `nonLeavingCells f U C`, and in particular
`R_X ⊆ coveringUnion (nonLeavingCells f U C)`. -/
theorem mem_nonLeavingCells_of_mem_largestControlInvariantSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {C : Finset (BoxIntegral.Box (Fin n))} (hXC : X ⊆ coveringUnion C)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ largestControlInvariantSet f X U)
    {B : BoxIntegral.Box (Fin n)} (hBC : B ∈ C) (hxB : x ∈ closedBoxSet B) :
    B ∈ nonLeavingCells f U C := by
  classical
  obtain ⟨xSeq, uSeq, hx0, htraj⟩ :=
    (mem_largestControlInvariantSet_iff_exists_trajectory f X U).mp hx
  have hcov : ∀ k : ℕ, ∃ B' : C, xSeq k ∈ closedBoxSet B'.1 := by
    intro k
    rcases k with _ | k
    · exact ⟨⟨B, hBC⟩, hx0 ▸ hxB⟩
    · obtain ⟨B', hB'C, hxB'⟩ := mem_coveringUnion_iff.mp (hXC (htraj (k + 1)).1)
      exact ⟨⟨B', hB'C⟩, hxB'⟩
  let z : ℕ → C := fun k ↦ Classical.choose (hcov k)
  have hz_mem : ∀ k : ℕ, xSeq k ∈ closedBoxSet (z k).1 := fun k ↦ Classical.choose_spec (hcov k)
  let z' : ℕ → C := fun k ↦ if k = 0 then ⟨B, hBC⟩ else z k
  have hz'_mem : ∀ k : ℕ, xSeq k ∈ closedBoxSet (z' k).1 := by
    intro k
    cases k with
    | zero => simpa [z', hx0] using hxB
    | succ k => simpa [z'] using hz_mem (k + 1)
  refine mem_nonLeavingCells_iff.mpr ⟨hBC, z', rfl, fun k ↦ ?_⟩
  rw [symbolicImage_adj_iff]
  exact ⟨xSeq k, hz'_mem k, uSeq k, (htraj k).2.1, (htraj k).2.2 ▸ hz'_mem (k + 1)⟩

/-- Outer approximation inclusion: whenever `C` covers `X`, `R_X ⊆ coveringUnion (I⁺(G))`. -/
theorem subset_coveringUnion_nonLeavingCells {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {C : Finset (BoxIntegral.Box (Fin n))} (hXC : X ⊆ coveringUnion C) :
    largestControlInvariantSet f X U ⊆ coveringUnion (nonLeavingCells f U C) := by
  intro x hx
  have hxX : x ∈ X := largestControlInvariantSet_subset f X U hx
  obtain ⟨B, hBC, hxB⟩ := mem_coveringUnion_iff.mp (hXC hxX)
  exact mem_coveringUnion_iff.mpr
    ⟨B, mem_nonLeavingCells_of_mem_largestControlInvariantSet f X U hXC hx hBC hxB, hxB⟩

/-- Subspace closed-neighborhood property in `X`: whenever `C` covers `X`,
`coveringUnion (nonLeavingCells f U C)` is closed in `ℝⁿ`, contains `R_X`, and contains `W ∩ X`
for an open set `W ⊆ ℝⁿ` containing `R_X` (specifically, the complement of the remaining cells). -/
theorem coveringUnion_nonLeavingCells_mem_nhdsSet_within {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {C : Finset (BoxIntegral.Box (Fin n))} (hXC : X ⊆ coveringUnion C) :
    IsClosed (coveringUnion (nonLeavingCells f U C)) ∧
      ∃ W : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen W ∧ largestControlInvariantSet f X U ⊆ W ∧
          W ∩ X ⊆ coveringUnion (nonLeavingCells f U C) := by
  classical
  refine ⟨isClosed_coveringUnion _, (coveringUnion (C \ nonLeavingCells f U C))ᶜ,
    (isClosed_coveringUnion _).isOpen_compl, ?_, ?_⟩
  · intro x hxR hxout
    rw [mem_coveringUnion_iff] at hxout
    obtain ⟨B, hBout, hxB⟩ := hxout
    rw [Finset.mem_sdiff] at hBout
    exact hBout.2
      (mem_nonLeavingCells_of_mem_largestControlInvariantSet f X U hXC hxR hBout.1 hxB)
  · rintro x ⟨hxW, hxX⟩
    obtain ⟨B, hBC, hxB⟩ := mem_coveringUnion_iff.mp (hXC hxX)
    by_cases hBin : B ∈ nonLeavingCells f U C
    · exact mem_coveringUnion_iff.mpr ⟨B, hBin, hxB⟩
    · exact False.elim (hxW (mem_coveringUnion_iff.mpr ⟨B, Finset.mem_sdiff.mpr ⟨hBC, hBin⟩, hxB⟩))

/-- Ambient Euclidean closed-neighborhood property: if `X ⊆ coveringUnion C` and
`R_X ⊆ interior (coveringUnion C)` (for example, when `R_X ⊆ interior X`), then
`coveringUnion (nonLeavingCells f U C)` is a closed neighborhood of `R_X` in `ℝⁿ`. -/
theorem coveringUnion_nonLeavingCells_mem_nhdsSet_of_subset_interior {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {C : Finset (BoxIntegral.Box (Fin n))} (hXC : X ⊆ coveringUnion C)
    (hint : largestControlInvariantSet f X U ⊆ interior (coveringUnion C)) :
    IsClosed (coveringUnion (nonLeavingCells f U C)) ∧
      coveringUnion (nonLeavingCells f U C) ∈ 𝓝ˢ (largestControlInvariantSet f X U) := by
  classical
  refine ⟨isClosed_coveringUnion _, mem_nhdsSet_iff_exists.mpr ?_⟩
  refine ⟨interior (coveringUnion C) ∩ (coveringUnion (C \ nonLeavingCells f U C))ᶜ,
    isOpen_interior.inter (isClosed_coveringUnion _).isOpen_compl, ?_, ?_⟩
  · intro x hxR
    refine ⟨hint hxR, fun hxout ↦ ?_⟩
    rw [mem_coveringUnion_iff] at hxout
    obtain ⟨B, hBout, hxB⟩ := hxout
    rw [Finset.mem_sdiff] at hBout
    exact hBout.2
      (mem_nonLeavingCells_of_mem_largestControlInvariantSet f X U hXC hxR hBout.1 hxB)
  · rintro x ⟨hxint, hxW⟩
    obtain ⟨B, hBC, hxB⟩ := mem_coveringUnion_iff.mp (interior_subset hxint)
    by_cases hBin : B ∈ nonLeavingCells f U C
    · exact mem_coveringUnion_iff.mpr ⟨B, hBin, hxB⟩
    · exact False.elim (hxW (mem_coveringUnion_iff.mpr ⟨B, Finset.mem_sdiff.mpr ⟨hBC, hBin⟩, hxB⟩))

/-- Single-SCC non-leaving cell formula (the paper's literal single-SCC formula parameterized by a
chosen SCC `K_s`): the union of `K_s` and all vertices having a path to a vertex of `K_s`. -/
def nonLeavingCellsOfSCC {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (C : Finset (BoxIntegral.Box (Fin n)))
    (K_s : (symbolicImage f U C).SCC) : Finset (BoxIntegral.Box (Fin n)) := by
  classical
  exact (C.attach.filter fun B ↦
    ∃ w ∈ K_s.carrier, ReflTransGen (symbolicImage f U C).Adj B w).map
      ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional characterization of `nonLeavingCellsOfSCC`. -/
theorem nonLeavingCellsOfSCC_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (C : Finset (BoxIntegral.Box (Fin n)))
    (K_s : (symbolicImage f U C).SCC) :
    nonLeavingCellsOfSCC f U C K_s = by
      classical
      exact (C.attach.filter fun B ↦
        ∃ w ∈ K_s.carrier, ReflTransGen (symbolicImage f U C).Adj B w).map
          ⟨Subtype.val, Subtype.val_injective⟩ :=
  rfl

/-- Membership characterization for `nonLeavingCellsOfSCC`. -/
@[simp, grind =]
theorem mem_nonLeavingCellsOfSCC_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {C : Finset (BoxIntegral.Box (Fin n))}
    {K_s : (symbolicImage f U C).SCC} {B : BoxIntegral.Box (Fin n)} :
    B ∈ nonLeavingCellsOfSCC f U C K_s ↔
      ∃ (hB : B ∈ C) (w : C),
        w ∈ K_s.carrier ∧ ReflTransGen (symbolicImage f U C).Adj ⟨B, hB⟩ w := by
  classical
  simp only [nonLeavingCellsOfSCC, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists]
  constructor
  · rintro ⟨B', hB', ⟨w, hw, hreach⟩, rfl⟩
    exact ⟨hB', w, hw, hreach⟩
  · rintro ⟨hB, w, hw, hreach⟩
    exact ⟨B, hB, ⟨w, hw, hreach⟩, rfl⟩

/-- When `symbolicImage f U C` has a unique nontrivial SCC `K_s`, `nonLeavingCells f U C`
coincides with the single-SCC formula `nonLeavingCellsOfSCC f U C K_s`. -/
theorem nonLeavingCells_eq_nonLeavingCellsOfSCC_of_unique {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {C : Finset (BoxIntegral.Box (Fin n))}
    {K_s : (symbolicImage f U C).SCC} (hKs : IsNontrivialSCC K_s)
    (huniq : ∀ K : (symbolicImage f U C).SCC, IsNontrivialSCC K → K = K_s) :
    nonLeavingCells f U C = nonLeavingCellsOfSCC f U C K_s := by
  ext B
  rw [mem_nonLeavingCells_iff_exists_isNontrivial, mem_nonLeavingCellsOfSCC_iff]
  constructor
  · rintro ⟨hB, K, hK, w, hw, hreach⟩
    rcases huniq K hK with rfl
    exact ⟨hB, w, hw, hreach⟩
  · rintro ⟨hB, w, hw, hreach⟩
    exact ⟨hB, K_s, hKs, w, hw, hreach⟩

end NonLeavingCells

/-! ### 3. Compiling Counterexamples for Single-Largest-SCC Non-Leaving Cells -/

section Counterexamples

private def unitCell1D (k : ℕ) : BoxIntegral.Box (Fin 1) where
  lower := fun _ ↦ (k : ℝ)
  upper := fun _ ↦ (k + 1 : ℝ)
  lower_lt_upper _ := by norm_num

private lemma unitCell1D_inj : Function.Injective unitCell1D := by
  intro a b h
  have h0 : (unitCell1D a).lower 0 = (unitCell1D b).lower 0 :=
    congrFun (congrArg BoxIntegral.Box.lower h) 0
  simp only [unitCell1D] at h0
  exact Nat.cast_injective h0

private lemma mem_closedBoxSet_unitCell1D_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ closedBoxSet (unitCell1D k) ↔ (k : ℝ) ≤ x 0 ∧ x 0 ≤ (k : ℝ) + 1 := by
  rw [mem_closedBoxSet_iff]
  constructor
  · intro h
    simpa [unitCell1D] using h 0
  · intro h i
    fin_cases i
    simpa [unitCell1D] using h

private def quarticTwoSCCPoly (t : ℝ) : ℝ :=
  1 + (5 / 2 : ℝ) * ((2 / 5 : ℝ) * (t - 1)) ^ 2 * (2 - ((2 / 5 : ℝ) * (t - 1)) ^ 2)

private lemma quarticTwoSCCPoly_eq_square (t : ℝ) :
    quarticTwoSCCPoly t = 7 / 2 - (5 / 2 : ℝ) * (((2 / 5 : ℝ) * (t - 1)) ^ 2 - 1) ^ 2 := by
  unfold quarticTwoSCCPoly
  ring

private lemma quarticTwoSCCPoly_at_one : quarticTwoSCCPoly 1 = 1 := by
  norm_num [quarticTwoSCCPoly]

private lemma quarticTwoSCCPoly_at_seven_halves : quarticTwoSCCPoly (7 / 2) = 7 / 2 := by
  norm_num [quarticTwoSCCPoly]

private lemma quarticTwoSCCPoly_le_seven_halves (t : ℝ) :
    quarticTwoSCCPoly t ≤ 7 / 2 := by
  rw [quarticTwoSCCPoly_eq_square]
  have hsq : 0 ≤ (((2 / 5 : ℝ) * (t - 1)) ^ 2 - 1) ^ 2 := sq_nonneg _
  linarith

private lemma quarticTwoSCCPoly_range_on_zero_two {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    1 ≤ quarticTwoSCCPoly t ∧ quarticTwoSCCPoly t ≤ 9 / 5 := by
  set s : ℝ := (2 / 5 : ℝ) * (t - 1)
  have hs_abs : s ^ 2 ≤ 4 / 25 := by
    have hs_lo : -2 / 5 ≤ s := by dsimp [s]; linarith
    have hs_hi : s ≤ 2 / 5 := by dsimp [s]; linarith
    nlinarith
  have hs_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
  have hs_fourth : 0 ≤ (s ^ 2) ^ 2 := sq_nonneg (s ^ 2)
  change 1 ≤ 1 + (5 / 2 : ℝ) * s ^ 2 * (2 - s ^ 2) ∧
    1 + (5 / 2 : ℝ) * s ^ 2 * (2 - s ^ 2) ≤ 9 / 5
  constructor <;> nlinarith

private lemma quarticTwoSCCPoly_ge_on_three_four {t : ℝ} (ht3 : 3 ≤ t) (ht4 : t ≤ 4) :
    754 / 250 ≤ quarticTwoSCCPoly t := by
  rw [quarticTwoSCCPoly_eq_square]
  set s : ℝ := (2 / 5 : ℝ) * (t - 1)
  have hm_lo : -1 / 5 ≤ s - 1 := by dsimp [s]; linarith
  have hm_hi : s - 1 ≤ 1 / 5 := by dsimp [s]; linarith
  have hm_sq : (s - 1) ^ 2 ≤ 1 / 25 := by nlinarith
  have hp_lo : 9 / 5 ≤ s + 1 := by dsimp [s]; linarith
  have hp_hi : s + 1 ≤ 11 / 5 := by dsimp [s]; linarith
  have hp_sq : (s + 1) ^ 2 ≤ 121 / 25 := by nlinarith
  have hprod : (s ^ 2 - 1) ^ 2 ≤ 121 / 625 := by
    have hid : (s ^ 2 - 1) ^ 2 = (s - 1) ^ 2 * (s + 1) ^ 2 := by ring
    rw [hid]
    nlinarith [sq_nonneg (s - 1), sq_nonneg (s + 1)]
  linarith

private def quarticTwoSCCMap (x : EuclideanSpace ℝ (Fin 1)) (_u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ quarticTwoSCCPoly (x 0)

private lemma contDiff_quarticTwoSCCMap :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      quarticTwoSCCMap p.1 p.2) := by
  let P := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  let coord0 : P →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (ContinuousLinearMap.fst ℝ _ _)
  let embed : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  have hc : ContDiff ℝ ⊤ coord0 := coord0.contDiff
  have hs : ContDiff ℝ ⊤ (fun p : P ↦ (2 / 5 : ℝ) * (coord0 p - 1)) :=
    ContDiff.mul contDiff_const (ContDiff.sub hc contDiff_const)
  have hpoly : ContDiff ℝ ⊤ (fun p : P ↦ quarticTwoSCCPoly (coord0 p)) := by
    unfold quarticTwoSCCPoly
    exact ContDiff.add contDiff_const
      (ContDiff.mul (ContDiff.mul contDiff_const (ContDiff.pow hs 2))
        (ContDiff.sub contDiff_const (ContDiff.pow hs 2)))
  have heq : (fun p : P ↦ quarticTwoSCCMap p.1 p.2) =
      fun p : P ↦ embed (quarticTwoSCCPoly (coord0 p)) := by
    ext p i
    fin_cases i
    rfl
  rw [heq]
  exact ContDiff.comp (embed.contDiff (𝕜 := ℝ) (n := ⊤)) hpoly

/-- Explicit `C^∞` counterexample to the single-largest-SCC definition of non-leaving cells and
the single-SCC outer-approximation inclusion `R_X ⊆ I⁺(G)`: on `X = [0, 4]` with compact input
set `U = [0, 1]` and 4-cell covering `{[0, 1], [1, 2], [2, 3], [3, 4]}`, the smooth polynomial
system `quarticTwoSCCMap` produces a unique maximum-size SCC `K_s = {[0, 1], [1, 2]}` of size `2`
alongside a disjoint fixed-point SCC `{[3, 4]}` of size `1`. Consequently, `[3, 4]` admits an
infinite admissible path and contains the fixed point `7/2 ∈ R_X` yet lies outside
`nonLeavingCellsOfSCC f U C K_s`. -/
theorem counterexample_literal_nonLeaving_smooth :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (X U : Set (EuclideanSpace ℝ (Fin 1)))
      (C : Finset (BoxIntegral.Box (Fin 1)))
      (K_s : (symbolicImage f U C).SCC),
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ f p.1 p.2) ∧
      IsCompact X ∧ IsCompact U ∧ X ⊆ coveringUnion C ∧
      (∀ K : (symbolicImage f U C).SCC, K ≠ K_s → K.finset.card < K_s.finset.card) ∧
      (∃ (B : BoxIntegral.Box (Fin 1)) (hB : B ∈ C), B ∉ nonLeavingCellsOfSCC f U C K_s ∧
        ∃ z : ℕ → C, z 0 = ⟨B, hB⟩ ∧ IsAdmissiblePath (symbolicImage f U C) z) ∧
      ¬ (largestControlInvariantSet f X U ⊆ coveringUnion (nonLeavingCellsOfSCC f U C K_s)) := by
  classical
  let B₀ := unitCell1D 0
  let B₁ := unitCell1D 1
  let B₂ := unitCell1D 2
  let B₃ := unitCell1D 3
  let C : Finset (BoxIntegral.Box (Fin 1)) := {B₀, B₁, B₂, B₃}
  have hB₀C : B₀ ∈ C := by simp [C]
  have hB₁C : B₁ ∈ C := by simp [C]
  have hB₂C : B₂ ∈ C := by simp [C]
  have hB₃C : B₃ ∈ C := by simp [C]
  let v₀ : C := ⟨B₀, hB₀C⟩
  let v₁ : C := ⟨B₁, hB₁C⟩
  let v₂ : C := ⟨B₂, hB₂C⟩
  let v₃ : C := ⟨B₃, hB₃C⟩
  let Xbox : BoxIntegral.Box (Fin 1) :=
    { lower := fun _ ↦ 0, upper := fun _ ↦ 4, lower_lt_upper := fun _ ↦ by norm_num }
  let Ubox : BoxIntegral.Box (Fin 1) :=
    { lower := fun _ ↦ 0, upper := fun _ ↦ 1, lower_lt_upper := fun _ ↦ by norm_num }
  let X := closedBoxSet Xbox
  let U := closedBoxSet Ubox
  let G := symbolicImage quarticTwoSCCMap U C
  let K_s : G.SCC := G.toSCC v₀
  have hXcov : X ⊆ coveringUnion C := by
    intro x hx
    rw [mem_closedBoxSet_iff] at hx
    have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 4 := by simpa [Xbox] using hx 0
    rw [mem_coveringUnion_iff]
    by_cases h1 : x 0 ≤ 1
    · exact ⟨B₀, hB₀C, mem_closedBoxSet_unitCell1D_iff.mpr ⟨by simp [hx0.1], by simp [h1]⟩⟩
    · by_cases h2 : x 0 ≤ 2
      · exact ⟨B₁, hB₁C,
          mem_closedBoxSet_unitCell1D_iff.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
      · by_cases h3 : x 0 ≤ 3
        · exact ⟨B₂, hB₂C,
            mem_closedBoxSet_unitCell1D_iff.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
        · exact ⟨B₃, hB₃C,
            mem_closedBoxSet_unitCell1D_iff.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
  let pOne : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let uZero : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 0
  have huZero : uZero ∈ U := by
    rw [mem_closedBoxSet_iff]
    intro i
    fin_cases i
    simp [uZero, Ubox]
  have hpOne₀ : pOne ∈ closedBoxSet B₀ :=
    mem_closedBoxSet_unitCell1D_iff.mpr ⟨by simp [pOne], by simp [pOne]⟩
  have hpOne₁ : pOne ∈ closedBoxSet B₁ :=
    mem_closedBoxSet_unitCell1D_iff.mpr ⟨by simp [pOne], by simp [pOne]⟩
  have hf_pOne : quarticTwoSCCMap pOne uZero = pOne := by
    ext i
    fin_cases i
    simp [quarticTwoSCCMap, pOne, quarticTwoSCCPoly_at_one]
  have hadj01 : G.Adj v₀ v₁ :=
    symbolicImage_adj_iff.mpr ⟨pOne, hpOne₀, uZero, huZero, hf_pOne.symm ▸ hpOne₁⟩
  have hadj10 : G.Adj v₁ v₀ :=
    symbolicImage_adj_iff.mpr ⟨pOne, hpOne₁, uZero, huZero, hf_pOne.symm ▸ hpOne₀⟩
  have hv₀₁_ne : v₀ ≠ v₁ := fun h ↦ by
    have : (0 : ℕ) = 1 := unitCell1D_inj (congrArg Subtype.val h)
    omega
  have hno_leave01 :
      ∀ v ∈ ({v₀, v₁} : Set C), ∀ w : C, G.Adj v w → w ∈ ({v₀, v₁} : Set C) := by
    rintro v (rfl | rfl) w hadj <;>
      rcases symbolicImage_adj_iff.mp hadj with ⟨x, hx, u, _, hfx⟩
    · have hx' : 0 ≤ x 0 ∧ x 0 ≤ 1 := by
        simpa using mem_closedBoxSet_unitCell1D_iff.mp hx
      have hpoly : 1 ≤ quarticTwoSCCPoly (x 0) ∧ quarticTwoSCCPoly (x 0) ≤ 9 / 5 :=
        quarticTwoSCCPoly_range_on_zero_two hx'.1 (by linarith)
      rcases w with ⟨B, hBC⟩
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hBC
      rcases hBC with rfl | rfl | rfl | rfl
      · left; rfl
      · right; rfl
      · exfalso
        have hw' : (2 : ℝ) ≤ quarticTwoSCCPoly (x 0) := by
          have h := (mem_closedBoxSet_unitCell1D_iff.mp hfx).1
          norm_num at h
          exact h
        linarith
      · exfalso
        have hw' : (3 : ℝ) ≤ quarticTwoSCCPoly (x 0) := by
          have h := (mem_closedBoxSet_unitCell1D_iff.mp hfx).1
          norm_num at h
          exact h
        linarith
    · have hx1 : 1 ≤ x 0 := by simpa using (mem_closedBoxSet_unitCell1D_iff.mp hx).1
      have hx2 : x 0 ≤ 2 := by
        have h := (mem_closedBoxSet_unitCell1D_iff.mp hx).2
        norm_num at h
        exact h
      have hpoly : 1 ≤ quarticTwoSCCPoly (x 0) ∧ quarticTwoSCCPoly (x 0) ≤ 9 / 5 :=
        quarticTwoSCCPoly_range_on_zero_two (by linarith) hx2
      rcases w with ⟨B, hBC⟩
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hBC
      rcases hBC with rfl | rfl | rfl | rfl
      · left; rfl
      · right; rfl
      · exfalso
        have hw' : (2 : ℝ) ≤ quarticTwoSCCPoly (x 0) := by
          have h := (mem_closedBoxSet_unitCell1D_iff.mp hfx).1
          norm_num at h
          exact h
        linarith
      · exfalso
        have hw' : (3 : ℝ) ≤ quarticTwoSCCPoly (x 0) := by
          have h := (mem_closedBoxSet_unitCell1D_iff.mp hfx).1
          norm_num at h
          exact h
        linarith
  have hstrong01 : ∀ u ∈ ({v₀, v₁} : Set C), ∀ w ∈ ({v₀, v₁} : Set C),
      ReflTransGen G.Adj u w := by
    rintro u (rfl | rfl) w (rfl | rfl)
    · exact .refl
    · exact .single hadj01
    · exact .single hadj10
    · exact .refl
  have hKs_car : K_s.carrier = ({v₀, v₁} : Set C) :=
    (Digraph.isSink_of_closed_adj hstrong01 hno_leave01 (by simp : v₀ ∈ ({v₀, v₁} : Set C))).1
  have hKs_card : K_s.finset.card = 2 := by
    have hfinset : K_s.finset = {v₀, v₁} := by
      ext v
      rw [Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier, hKs_car]
      simp
    rw [hfinset, Finset.card_pair hv₀₁_ne]
  let pFixed : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 7 / 2
  have hpFixed₃ : pFixed ∈ closedBoxSet B₃ :=
    mem_closedBoxSet_unitCell1D_iff.mpr ⟨by simp [pFixed]; norm_num, by simp [pFixed]; norm_num⟩
  have hf_pFixed : quarticTwoSCCMap pFixed uZero = pFixed := by
    ext i
    fin_cases i
    simp [quarticTwoSCCMap, pFixed, quarticTwoSCCPoly_at_seven_halves]
  have hadj33 : G.Adj v₃ v₃ :=
    symbolicImage_adj_iff.mpr ⟨pFixed, hpFixed₃, uZero, huZero, hf_pFixed.symm ▸ hpFixed₃⟩
  have hv₃_only : ∀ w : C, G.Adj v₃ w → w = v₃ := by
    rintro w hadj
    rcases symbolicImage_adj_iff.mp hadj with ⟨x, hx, u, _, hfx⟩
    have hx1 : 3 ≤ x 0 := by simpa using (mem_closedBoxSet_unitCell1D_iff.mp hx).1
    have hx2 : x 0 ≤ 4 := by
      have h := (mem_closedBoxSet_unitCell1D_iff.mp hx).2
      norm_num at h
      exact h
    have hlo : 754 / 250 ≤ quarticTwoSCCPoly (x 0) :=
      quarticTwoSCCPoly_ge_on_three_four hx1 hx2
    have hhi : quarticTwoSCCPoly (x 0) ≤ 7 / 2 :=
      quarticTwoSCCPoly_le_seven_halves (x 0)
    rcases w with ⟨B, hBC⟩
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hBC
    rcases hBC with rfl | rfl | rfl | rfl
    · exfalso
      have hw' : quarticTwoSCCPoly (x 0) ≤ 1 := by
        simpa [quarticTwoSCCMap] using (mem_closedBoxSet_unitCell1D_iff.mp hfx).2
      linarith
    · exfalso
      have hw' : quarticTwoSCCPoly (x 0) ≤ 2 := by
        have h := (mem_closedBoxSet_unitCell1D_iff.mp hfx).2
        norm_num at h
        exact h
      linarith
    · exfalso
      have hw' : quarticTwoSCCPoly (x 0) ≤ 3 := by
        have h := (mem_closedBoxSet_unitCell1D_iff.mp hfx).2
        norm_num at h
        exact h
      linarith
    · rfl
  have hv₃_reach : ∀ w : C, ReflTransGen G.Adj v₃ w → w = v₃ := by
    intro w hreach
    induction hreach with
    | refl => rfl
    | tail _ hxy ih => exact hv₃_only _ (ih ▸ hxy)
  have hmax_scc : ∀ K : G.SCC, K ≠ K_s → K.finset.card < K_s.finset.card := by
    intro K hne
    rw [hKs_card]
    obtain ⟨v, hv⟩ := K.carrier_nonempty
    have hv_not : v ∉ K_s.carrier := fun hmem ↦ hne (hv.symm.trans hmem)
    rw [hKs_car] at hv_not
    have hK_sub : K.finset ⊆ {v} := by
      intro u hu
      rw [Digraph.SCC.mem_finset] at hu
      have huv_reach : ReflTransGen G.Adj v u :=
        Digraph.SCC.reflTransGen_of_mem_carrier hv hu
      have hvu_reach : ReflTransGen G.Adj u v :=
        Digraph.SCC.reflTransGen_of_mem_carrier hu hv
      rcases v with ⟨B, hBC⟩
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hBC
      rcases hBC with rfl | rfl | rfl | rfl
      · exact False.elim (hv_not (by simp [v₀]))
      · exact False.elim (hv_not (by simp [v₁]))
      · rcases u with ⟨Bu, hBuC⟩
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hBuC
        rcases hBuC with rfl | rfl | rfl | rfl
        · have hin : (⟨B₀, hBuC⟩ : C) ∈ K_s.carrier := by rw [hKs_car]; simp [v₀]
          have hvin : (⟨B₂, hBC⟩ : C) ∈ K_s.carrier :=
            Digraph.SCC.mem_carrier_of_reflTransGen_between hin hin
              ((Digraph.SCC.reflTransGen_of_mem_carrier hin hin).trans hvu_reach) huv_reach
          exact False.elim (hv_not (hKs_car ▸ hvin))
        · have hin : (⟨B₁, hBuC⟩ : C) ∈ K_s.carrier := by rw [hKs_car]; simp [v₁]
          have hvin : (⟨B₂, hBC⟩ : C) ∈ K_s.carrier :=
            Digraph.SCC.mem_carrier_of_reflTransGen_between hin hin
              ((Digraph.SCC.reflTransGen_of_mem_carrier hin hin).trans hvu_reach) huv_reach
          exact False.elim (hv_not (hKs_car ▸ hvin))
        · simp
        · exact False.elim (hv_not (by
            have hv3_eq : (⟨B₂, hBC⟩ : C) = v₃ := hv₃_reach _ hvu_reach
            have h01 : (2 : ℕ) = 3 := unitCell1D_inj (congrArg Subtype.val hv3_eq)
            omega))
      · rw [Finset.mem_singleton]
        exact hv₃_reach u huv_reach
    exact (Finset.card_le_card hK_sub).trans_lt (by simp)
  have hB₃_not_lit : B₃ ∉ nonLeavingCellsOfSCC quarticTwoSCCMap U C K_s := by
    rw [mem_nonLeavingCellsOfSCC_iff]
    rintro ⟨hB₃', w, hwKs, hreach⟩
    have hw_eq : w = v₃ := hv₃_reach w hreach
    rw [hw_eq, hKs_car] at hwKs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwKs
    rcases hwKs with h30 | h31
    · have : (3 : ℕ) = 0 := unitCell1D_inj (congrArg Subtype.val h30)
      omega
    · have : (3 : ℕ) = 1 := unitCell1D_inj (congrArg Subtype.val h31)
      omega
  have hpFixed_mem_R : pFixed ∈ largestControlInvariantSet quarticTwoSCCMap X U := by
    rw [mem_largestControlInvariantSet_iff]
    refine ⟨{pFixed}, ⟨?_, ?_⟩, rfl⟩
    · rintro _ rfl
      rw [mem_closedBoxSet_iff]
      intro i
      fin_cases i
      simp [pFixed, Xbox]
      norm_num
    · rintro _ rfl
      exact ⟨uZero, huZero, hf_pFixed⟩
  have hpFixed_not_cov :
      pFixed ∉ coveringUnion (nonLeavingCellsOfSCC quarticTwoSCCMap U C K_s) := by
    rw [mem_coveringUnion_iff]
    rintro ⟨B, hBlit, hpB⟩
    rw [mem_nonLeavingCellsOfSCC_iff] at hBlit
    rcases hBlit with ⟨hBC, w, hwKs, hreach⟩
    have hnot_v₃ : B ≠ B₃ := by
      intro heq
      subst heq
      exact hB₃_not_lit (mem_nonLeavingCellsOfSCC_iff.mpr ⟨hBC, w, hwKs, hreach⟩)
    have hpv : pFixed 0 = 7 / 2 := rfl
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hBC
    rcases hBC with rfl | rfl | rfl | rfl
    · have h := (mem_closedBoxSet_unitCell1D_iff.mp hpB).2
      rw [hpv] at h
      norm_num at h
    · have h := (mem_closedBoxSet_unitCell1D_iff.mp hpB).2
      rw [hpv] at h
      norm_num at h
    · have h := (mem_closedBoxSet_unitCell1D_iff.mp hpB).2
      rw [hpv] at h
      norm_num at h
    · exact hnot_v₃ rfl
  refine ⟨quarticTwoSCCMap, X, U, C, K_s, contDiff_quarticTwoSCCMap,
    isCompact_closedBoxSet Xbox, isCompact_closedBoxSet Ubox, hXcov, hmax_scc, ?_, ?_⟩
  · exact ⟨B₃, hB₃C, hB₃_not_lit, fun _ ↦ v₃, rfl, fun _ ↦ hadj33⟩
  · exact fun hsub ↦ hpFixed_not_cov (hsub hpFixed_mem_R)

/-- Counterexample showing that if `symbolicImage f U C` has no directed cycles, its unique
(hence largest) SCC is a loop-free singleton whose vertex has no infinite admissible path. -/
theorem counterexample_literal_largestSCC_no_infinite_path :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (U : Set (EuclideanSpace ℝ (Fin 1)))
      (C : Finset (BoxIntegral.Box (Fin 1)))
      (K_s : (symbolicImage f U C).SCC),
      (∀ K : (symbolicImage f U C).SCC, K = K_s) ∧
      ∃ (B : BoxIntegral.Box (Fin 1)) (hB : B ∈ C), (⟨B, hB⟩ : C) ∈ K_s.carrier ∧
        ¬ ∃ z : ℕ → C, z 0 = ⟨B, hB⟩ ∧ IsAdmissiblePath (symbolicImage f U C) z := by
  let B₀ := unitCell1D 0
  let C : Finset (BoxIntegral.Box (Fin 1)) := {B₀}
  let U : Set (EuclideanSpace ℝ (Fin 1)) := closedBoxSet B₀
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x _ ↦ WithLp.toLp 2 fun _ ↦ x 0 + 2
  let G := symbolicImage f U C
  have hB₀ : B₀ ∈ C := Finset.mem_singleton_self B₀
  let v₀ : C := ⟨B₀, hB₀⟩
  let K_s : G.SCC := G.toSCC v₀
  have huniq : ∀ K : G.SCC, K = K_s := by
    intro K
    obtain ⟨⟨B, hBC⟩, rfl⟩ := G.toSCC_surjective K
    rcases Finset.mem_singleton.mp hBC with rfl
    rfl
  refine ⟨f, U, C, K_s, huniq, B₀, hB₀, rfl, ?_⟩
  rintro ⟨z, hz0, hz⟩
  have hadj := hz 0
  rw [hz0] at hadj
  rcases symbolicImage_adj_iff.mp hadj with ⟨x, hx, u, _, hfx⟩
  have h0 : (0 : ℝ) ≤ x.ofLp 0 := by
    have h := (mem_closedBoxSet_unitCell1D_iff.mp hx).1
    norm_num at h
    exact h
  rcases h1z : z 1 with ⟨B₁, hB₁⟩
  simp only [C, Finset.mem_singleton] at hB₁
  subst hB₁
  have hfx' : f x u ∈ closedBoxSet B₀ := by simpa [h1z] using hfx
  have h4 : f x u 0 ≤ 1 := by
    have h := (mem_closedBoxSet_unitCell1D_iff.mp hfx').2
    norm_num at h
    exact h
  have h3 : f x u 0 = x.ofLp 0 + 2 := rfl
  rw [h3] at h4
  have h2le : (2 : ℝ) ≤ 1 := by
    calc
      (2 : ℝ) = 2 + 0 := by norm_num
      _ ≤ 2 + x.ofLp 0 := add_le_add_right h0 2
      _ = x.ofLp 0 + 2 := add_comm _ _
      _ ≤ 1 := h4
  exact absurd h2le (by norm_num)

end Counterexamples

/-! ### 4. Time Complexity Bounds for the Standard GIS Algorithm -/

section Complexity

/-- Work performed in one uniform cell subdivision step on `n_c` cells (bisecting each cell into
two subcells). -/
def subdivideWork (n_c : ℕ) : ℝ :=
  2 * (n_c : ℝ)

/-- Definitional characterization of `subdivideWork`. -/
theorem subdivideWork_def (n_c : ℕ) : subdivideWork n_c = 2 * (n_c : ℝ) :=
  rfl

/-- Uniform cell subdivision has linear time complexity `O(n_c)`. -/
theorem subdivideWork_isBigO :
    subdivideWork =O[atTop] (fun n_c : ℕ ↦ (n_c : ℝ)) :=
  Asymptotics.isBigO_const_mul_self (2 : ℝ) (fun n_c : ℕ ↦ (n_c : ℝ)) atTop

/-- Operation count for graph construction on `n_c` cells with `|E|` edges and per-cell R*-tree
query cost `queryCost n_c`: `n_c` one-step forward cell mappings, `n_c` R*-tree queries, and `|E|`
edge insertions. -/
def graphConstructionCost (n_c : ℕ) (queryCost : ℕ → ℝ) (numEdges : ℕ) : ℝ :=
  (n_c : ℝ) + (n_c : ℝ) * queryCost n_c + (numEdges : ℝ)

/-- Definitional characterization of `graphConstructionCost`. -/
theorem graphConstructionCost_def (n_c : ℕ) (queryCost : ℕ → ℝ) (numEdges : ℕ) :
    graphConstructionCost n_c queryCost numEdges =
      (n_c : ℝ) + (n_c : ℝ) * queryCost n_c + (numEdges : ℝ) :=
  rfl

/-- Graph construction has time complexity `O(n_c log n_c + |E|)` whenever each R*-tree query
runs in `O(log n_c)` time. -/
theorem graphConstructionCost_isBigO {queryCost : ℕ → ℝ}
    (hq_nonneg : ∀ n_c : ℕ, 0 ≤ queryCost n_c)
    (hq_log : queryCost =O[atTop] (fun n_c : ℕ ↦ Real.log n_c)) :
    (fun p : ℕ × ℕ ↦ graphConstructionCost p.1 queryCost p.2) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * Real.log p.1 + (p.2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff] at hq_log ⊢
  obtain ⟨C, hC⟩ := hq_log
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  refine ⟨max C 0 + 2, ?_⟩
  have hp : ∀ᶠ n_c : ℕ in atTop, max N₀ 3 ≤ n_c :=
    Filter.eventually_atTop.mpr ⟨max N₀ 3, fun _ h ↦ h⟩
  have hq : ∀ᶠ _numEdges : ℕ in atTop, True := Filter.univ_mem
  refine (hp.prod_mk hq).mono ?_
  rintro ⟨n_c, numEdges⟩ ⟨hn, _⟩
  have hn₀ : N₀ ≤ n_c := (le_max_left _ _).trans hn
  have hn₃ : 3 ≤ n_c := (le_max_right _ _).trans hn
  have hn_real : (3 : ℝ) ≤ (n_c : ℝ) := by exact_mod_cast hn₃
  have hlog_ge_one : 1 ≤ Real.log (n_c : ℝ) := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n_c : ℝ) :=
        Real.log_le_log (Real.exp_pos 1) ((le_of_lt Real.exp_one_lt_d9).trans (by linarith))
  have hlog_nonneg : 0 ≤ Real.log (n_c : ℝ) := by linarith
  have hq_bound : queryCost n_c ≤ max C 0 * Real.log (n_c : ℝ) := by
    have hCn := hN₀ n_c hn₀
    rw [Real.norm_of_nonneg (hq_nonneg n_c), Real.norm_of_nonneg hlog_nonneg] at hCn
    exact hCn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hlog_nonneg)
  have hcost_nonneg : 0 ≤ graphConstructionCost n_c queryCost numEdges := by
    rw [graphConstructionCost_def]
    positivity [hq_nonneg n_c]
  have hrhs_nonneg : 0 ≤ (n_c : ℝ) * Real.log (n_c : ℝ) + (numEdges : ℝ) := by
    positivity
  rw [Real.norm_of_nonneg hcost_nonneg, Real.norm_of_nonneg hrhs_nonneg, graphConstructionCost_def]
  have hn_le_nlog : (n_c : ℝ) ≤ (n_c : ℝ) * Real.log (n_c : ℝ) := by
    calc
      (n_c : ℝ) = (n_c : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n_c : ℝ) * Real.log (n_c : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_ge_one (by positivity)
  have hnq_le : (n_c : ℝ) * queryCost n_c ≤ max C 0 * ((n_c : ℝ) * Real.log (n_c : ℝ)) := by
    calc
      (n_c : ℝ) * queryCost n_c
        ≤ (n_c : ℝ) * (max C 0 * Real.log (n_c : ℝ)) :=
          mul_le_mul_of_nonneg_left hq_bound (by positivity)
      _ = max C 0 * ((n_c : ℝ) * Real.log (n_c : ℝ)) := by ring
  have hnumEdges_le : (numEdges : ℝ) ≤ (max C 0 + 2) * (numEdges : ℝ) := by
    have hcoeff : (1 : ℝ) ≤ max C 0 + 2 := by linarith [le_max_right C 0]
    calc
      (numEdges : ℝ) = 1 * (numEdges : ℝ) := (one_mul _).symm
      _ ≤ (max C 0 + 2) * (numEdges : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
  linarith

/-- Total directed arc count `(symbolicImage f U C).arcCount` equals the sum of vertex
out-degrees and is bounded above by `C.card ^ 2`. -/
theorem arcCount_symbolicImage_eq_sum_outDegree {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (C : Finset (BoxIntegral.Box (Fin n))) :
    (symbolicImage f U C).arcCount = ∑ B : C, (symbolicImage f U C).outDegree B ∧
      (symbolicImage f U C).arcCount ≤ C.card ^ 2 := by
  refine ⟨(symbolicImage f U C).sum_outDegree_eq_arcCount.symm, ?_⟩
  have harc : (symbolicImage f U C).arcCount ≤ (⊤ : Digraph C).arcCount :=
    Digraph.arcCount_mono le_top
  simpa [Digraph.arcCount_top, Fintype.card_coe, sq] using harc

/-- Graph analysis (Tarjan strongly connected component decomposition and backward reachability)
takes `O(|V| + |E|)` time on a digraph with `|V|` vertices and `|E|` edges. -/
theorem graphAnalysisCost_isBigO (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    (fun p : ℕ × ℕ ↦ c₁ * (p.1 : ℝ) + c₂ * (p.2 : ℝ)) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) + (p.2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨max c₁ c₂, Filter.Eventually.of_forall fun p ↦ ?_⟩
  have h1 : 0 ≤ c₁ * (p.1 : ℝ) + c₂ * (p.2 : ℝ) := by positivity
  have h2 : 0 ≤ (p.1 : ℝ) + (p.2 : ℝ) := by positivity
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  have hm₁ : c₁ * (p.1 : ℝ) ≤ max c₁ c₂ * (p.1 : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) (by positivity)
  have hm₂ : c₂ * (p.2 : ℝ) ≤ max c₁ c₂ * (p.2 : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (by positivity)
  linarith

end Complexity

end Papers.arxiv_2202_06111
