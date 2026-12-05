module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Counting edges according
   to edge-type in $t$-ary trees", arXiv:2205.13374 (v1), https://arxiv.org/abs/2205.13374.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.TAryTree
public import PaperLib.Combinatorics.Enumerative.Lukasiewicz

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Shared Definitions for Edge-Type Enumeration in $t$-Ary Trees (`arXiv:2205.13374v1`)

Core structures and definitions shared across Sections 1–3 and Figure 1 of Helmut Prodinger,
*"Counting edges according to edge-type in $t$-ary trees"* (`arXiv:2205.13374v1`).
-/

public section

open Finset Combinatorics Combinatorics.TAryTree PowerSeries
open scoped PowerSeries

namespace Papers.arxiv_2205_13374

/-! ### Section 1: Ternary child slots and edge counts -/

/-- The left child slot (`0 : Fin 3`) of a ternary tree. -/
@[expose] def leftSlot : Fin 3 := 0
/-- The middle child slot (`1 : Fin 3`) of a ternary tree. -/
@[expose] def middleSlot : Fin 3 := 1
/-- The right child slot (`2 : Fin 3`) of a ternary tree. -/
@[expose] def rightSlot : Fin 3 := 2

/-- Number of internal left edges $a_1(T)$ of a ternary tree `tr : TAryTree 3`. -/
@[expose] def leftEdges (tr : TAryTree 3) : ℕ := tr.edgeCount leftSlot
/-- Number of internal middle edges $a_2(T)$ of a ternary tree `tr : TAryTree 3`. -/
@[expose] def middleEdges (tr : TAryTree 3) : ℕ := tr.edgeCount middleSlot
/-- Number of internal right edges $a_3(T)$ of a ternary tree `tr : TAryTree 3`. -/
@[expose] def rightEdges (tr : TAryTree 3) : ℕ := tr.edgeCount rightSlot

@[simp] theorem leftEdges_def (tr : TAryTree 3) : leftEdges tr = tr.edgeCount 0 := rfl
@[simp] theorem middleEdges_def (tr : TAryTree 3) : middleEdges tr = tr.edgeCount 1 := rfl
@[simp] theorem rightEdges_def (tr : TAryTree 3) : rightEdges tr = tr.edgeCount 2 := rfl

/-! ### Section 2 & Figure 1: Ternary lattice paths, red steps, and residue classes -/

/-- A **ternary (3-Dyck) lattice path** of length `ℓ` from `(0, 0)` to `(ℓ, 0)` with steps
`s_i ≥ -2` staying at or above the horizontal axis. -/
@[ext]
structure TernaryLatticePath (ℓ : ℕ) where
  /-- The sequence of `ℓ` integer vertical step increments of the lattice path. -/
  steps : Fin ℓ → ℤ
  step_ge : ∀ i : Fin ℓ, -2 ≤ steps i
  prefix_nonneg : ∀ k ≤ ℓ, 0 ≤ ∑ i : Fin ℓ, if (i : ℕ) < k then steps i else 0
  final_zero : ∑ i : Fin ℓ, steps i = 0

namespace TernaryLatticePath

variable {ℓ ℓ₁ ℓ₂ : ℕ}

/-- The **prefix height** of `p` after `k` steps (`0` for `k ≥ ℓ`). -/
@[expose] def prefixHeight (p : TernaryLatticePath ℓ) (k : ℕ) : ℕ :=
  (∑ i : Fin ℓ, if (i : ℕ) < k then p.steps i else 0).toNat

theorem prefixHeight_def (p : TernaryLatticePath ℓ) (k : ℕ) :
    p.prefixHeight k = (∑ i : Fin ℓ, if (i : ℕ) < k then p.steps i else 0).toNat := rfl

/-- Transport a `TernaryLatticePath` along a length equality `ℓ₁ = ℓ₂`. -/
@[expose] def cast (h : ℓ₁ = ℓ₂) (p : TernaryLatticePath ℓ₁) : TernaryLatticePath ℓ₂ where
  steps i := p.steps (i.cast h.symm)
  step_ge i := p.step_ge (i.cast h.symm)
  prefix_nonneg k hk := by subst h; exact p.prefix_nonneg k hk
  final_zero := by subst h; exact p.final_zero

@[simp]
theorem cast_steps (h : ℓ₁ = ℓ₂) (p : TernaryLatticePath ℓ₁) (i : Fin ℓ₂) :
    (p.cast h).steps i = p.steps (i.cast h.symm) := rfl

end TernaryLatticePath

/-- The first red step `(0, 0) → (1, 1)` entering the left subtree box (`main.tex` line 99). -/
@[expose] def redStepLeft : ℤ := 1
/-- The second red step `(7, 1) → (8, 2)` entering the middle subtree box (`main.tex` line 102). -/
@[expose] def redStepMiddle : ℤ := 1
/-- The third red step `(14, 2) → (15, 0)` entering the right subtree box (`main.tex` line 105). -/
@[expose] def redStepRight : ℤ := -2

theorem redStepLeft_def : redStepLeft = 1 := rfl
theorem redStepMiddle_def : redStepMiddle = 1 := rfl
theorem redStepRight_def : redStepRight = -2 := rfl

/-- Step sequence of length `3 * tr.numNodes` representing a ternary tree `tr` as a Figure 1
lattice path. -/
@[expose] def ternaryPathSteps : (tr : TAryTree 3) → Fin (3 * tr.numNodes) → ℤ
  | .nil => Fin.elim0
  | .node cs =>
    let l0 := 3 * (cs 0).numNodes
    let l1 := 3 * (cs 1).numNodes
    fun i ↦
      if h0 : (i : ℕ) = 0 then redStepLeft
      else if h1 : (i : ℕ) < 1 + l0 then
        ternaryPathSteps (cs 0) ⟨i.1 - 1, by omega⟩
      else if h2 : (i : ℕ) = 1 + l0 then redStepMiddle
      else if h3 : (i : ℕ) < 2 + l0 + l1 then
        ternaryPathSteps (cs 1) ⟨i.1 - (2 + l0), by omega⟩
      else if h4 : (i : ℕ) = 2 + l0 + l1 then redStepRight
      else
        ternaryPathSteps (cs 2) ⟨i.1 - (3 + l0 + l1), by
          have hi : i.1 < 3 * (1 + ((cs 0).numNodes + ((cs 1).numNodes + (cs 2).numNodes))) := by
            simpa [numNodes_node, Fin.sum_univ_three, add_assoc] using i.isLt
          omega⟩

theorem ternaryPathSteps_nil (i : Fin (3 * (TAryTree.nil : TAryTree 3).numNodes)) :
    ternaryPathSteps .nil i = Fin.elim0 i := rfl

theorem ternaryPathSteps_node (cs : Fin 3 → TAryTree 3)
    (i : Fin (3 * (TAryTree.node cs).numNodes)) :
    ternaryPathSteps (.node cs) i =
      let l0 := 3 * (cs 0).numNodes
      let l1 := 3 * (cs 1).numNodes
      if h0 : (i : ℕ) = 0 then redStepLeft
      else if h1 : (i : ℕ) < 1 + l0 then
        ternaryPathSteps (cs 0) ⟨i.1 - 1, by omega⟩
      else if h2 : (i : ℕ) = 1 + l0 then redStepMiddle
      else if h3 : (i : ℕ) < 2 + l0 + l1 then
        ternaryPathSteps (cs 1) ⟨i.1 - (2 + l0), by omega⟩
      else if h4 : (i : ℕ) = 2 + l0 + l1 then redStepRight
      else
        ternaryPathSteps (cs 2) ⟨i.1 - (3 + l0 + l1), by
          have hi : i.1 < 3 * (1 + ((cs 0).numNodes + ((cs 1).numNodes + (cs 2).numNodes))) := by
            simpa [numNodes_node, Fin.sum_univ_three, add_assoc] using i.isLt
          omega⟩ := rfl

/-- Number of `-2` down-steps in `ternaryPathSteps tr` whose step index `i` satisfies
`i ≡ r (mod 3)`. -/
@[expose] def downStepResCount (tr : TAryTree 3) (r : Fin 3) : ℕ :=
  (Finset.univ.filter fun i : Fin (3 * tr.numNodes) ↦
    ternaryPathSteps tr i = -2 ∧ i.1 % 3 = r.1).card

theorem downStepResCount_def (tr : TAryTree 3) (r : Fin 3) :
    downStepResCount tr r = (Finset.univ.filter fun i : Fin (3 * tr.numNodes) ↦
      ternaryPathSteps tr i = -2 ∧ i.1 % 3 = r.1).card := rfl

/-- Cyclic shift permutation `r ↦ (r + 1) mod 3` on `Fin 3`. -/
@[expose] def shiftPerm1 : Equiv.Perm (Fin 3) where
  toFun r := ⟨(r.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
  invFun r := ⟨(r.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
  left_inv r := by fin_cases r <;> rfl
  right_inv r := by fin_cases r <;> rfl

@[simp] theorem shiftPerm1_zero : shiftPerm1 0 = 1 := rfl
@[simp] theorem shiftPerm1_one : shiftPerm1 1 = 2 := rfl
@[simp] theorem shiftPerm1_two : shiftPerm1 2 = 0 := rfl
@[simp] theorem shiftPerm1_symm_zero : shiftPerm1.symm 0 = 2 := rfl
@[simp] theorem shiftPerm1_symm_one : shiftPerm1.symm 1 = 0 := rfl
@[simp] theorem shiftPerm1_symm_two : shiftPerm1.symm 2 = 1 := rfl

/-- Single-step level-shift permutation induced by entering child `0`, `1`, or `2` in Figure 1. -/
@[expose] def figure1StepPerm : Fin 3 → Equiv.Perm (Fin 3)
  | ⟨0, _⟩ => shiftPerm1.symm
  | ⟨1, _⟩ => shiftPerm1
  | ⟨2, _⟩ => Equiv.refl (Fin 3)

/-- Cumulative node-dependent permutation `figure1PathPerm p ∈ S_3` along an internal-node path
`p : List (Fin 3)`, tracking the Figure 1 subtree level shift at `p`. -/
@[expose] def figure1PathPerm (p : List (Fin 3)) : Equiv.Perm (Fin 3) :=
  p.foldl (fun acc s ↦ acc.trans (figure1StepPerm s)) (Equiv.refl (Fin 3))

theorem figure1PathPerm_def (p : List (Fin 3)) :
    figure1PathPerm p =
      p.foldl (fun acc s ↦ acc.trans (figure1StepPerm s)) (Equiv.refl (Fin 3)) := rfl

@[simp] theorem figure1PathPerm_nil : figure1PathPerm [] = Equiv.refl (Fin 3) := rfl

theorem figure1PathPerm_append_singleton (p : List (Fin 3)) (j : Fin 3) :
    figure1PathPerm (p ++ [j]) = (figure1PathPerm p).trans (figure1StepPerm j) := by
  simp [figure1PathPerm]

@[simp] theorem figure1PathPerm_append_zero (p : List (Fin 3)) (r : Fin 3) :
    figure1PathPerm (p ++ [0]) r = shiftPerm1.symm (figure1PathPerm p r) := by
  rw [figure1PathPerm_append_singleton]; rfl

@[simp] theorem figure1PathPerm_append_one (p : List (Fin 3)) (r : Fin 3) :
    figure1PathPerm (p ++ [1]) r = shiftPerm1 (figure1PathPerm p r) := by
  rw [figure1PathPerm_append_singleton]; rfl

@[simp] theorem figure1PathPerm_append_two (p : List (Fin 3)) (r : Fin 3) :
    figure1PathPerm (p ++ [2]) r = figure1PathPerm p r := by
  rw [figure1PathPerm_append_singleton]; rfl

/-- Ternary tree with `2` internal nodes and `1` left edge. -/
@[expose] def ternaryTwoLeft : TAryTree 3 := .node ![corolla 3, .nil, .nil]
/-- Ternary tree with `2` internal nodes and `1` middle edge. -/
@[expose] def ternaryTwoMiddle : TAryTree 3 := .node ![.nil, corolla 3, .nil]
/-- Ternary tree with `2` internal nodes and `1` right edge. -/
@[expose] def ternaryTwoRight : TAryTree 3 := .node ![.nil, .nil, corolla 3]
/-- Ternary tree with `3` internal nodes and `0` middle edges (two left edges). -/
@[expose] def ternaryThreeLeftLeft : TAryTree 3 := .node ![ternaryTwoLeft, .nil, .nil]
/-- Ternary tree with `3` internal nodes and `2` middle edges. -/
@[expose] def ternaryThreeMiddleMiddle : TAryTree 3 := .node ![.nil, ternaryTwoMiddle, .nil]

theorem ternaryTwoLeft_def : ternaryTwoLeft = .node ![corolla 3, .nil, .nil] := rfl
theorem ternaryTwoMiddle_def : ternaryTwoMiddle = .node ![.nil, corolla 3, .nil] := rfl
theorem ternaryTwoRight_def : ternaryTwoRight = .node ![.nil, .nil, corolla 3] := rfl
theorem ternaryThreeLeftLeft_def :
    ternaryThreeLeftLeft = .node ![ternaryTwoLeft, .nil, .nil] := rfl
theorem ternaryThreeMiddleMiddle_def :
    ternaryThreeMiddleMiddle = .node ![.nil, ternaryTwoMiddle, .nil] := rfl

/-! ### Section 3: Giant-root ordered sequences of $m$ nonempty $t$-ary trees (`1 ≤ m < t`) -/

/-- An ordered sequence of `m` nonempty $t$-ary trees attached to an uncounted giant root whose
`m` root-to-tree edges carry labels $y_0, \dots, y_{m-1}$ (`1 ≤ m < t`; `main.tex` 127–128). -/
@[ext]
structure GiantRootSequence (t m : ℕ) where
  /-- The ordered `m`-tuple of nonempty $t$-ary trees attached to the giant root. -/
  trees : Fin m → TAryTree t
  nonempty : ∀ r : Fin m, trees r ≠ .nil

namespace GiantRootSequence

variable {t m : ℕ}

/-- Total number of regular internal nodes in a giant-root sequence. -/
@[expose] def numNodes (s : GiantRootSequence t m) : ℕ :=
  ∑ r : Fin m, (s.trees r).numNodes

theorem numNodes_def (s : GiantRootSequence t m) :
    s.numNodes = ∑ r : Fin m, (s.trees r).numNodes := rfl

/-- Total number of edges of type `i : Fin t` in a giant-root sequence. -/
@[expose] def edgeCount (s : GiantRootSequence t m) (i : Fin t) : ℕ :=
  (if (i : ℕ) < m then 1 else 0) + ∑ r : Fin m, (s.trees r).edgeCount i

theorem edgeCount_def (s : GiantRootSequence t m) (i : Fin t) :
    s.edgeCount i = (if (i : ℕ) < m then 1 else 0) + ∑ r : Fin m, (s.trees r).edgeCount i := rfl

/-- Full edge-type multiplicity vector of a giant-root sequence. -/
@[expose] def edgeCounts (s : GiantRootSequence t m) : Fin t → ℕ := fun i ↦ s.edgeCount i

@[simp] theorem edgeCounts_apply (s : GiantRootSequence t m) (i : Fin t) :
    s.edgeCounts i = s.edgeCount i := rfl

instance instFiniteNumNodesEq (t m n : ℕ) :
    Finite { s : GiantRootSequence t m // s.numNodes = n } :=
  Finite.of_injective
    (fun s : { s : GiantRootSequence t m // s.numNodes = n } ↦
      (⟨s.1.trees, s.1.nonempty, s.2⟩ :
        { fs : Fin m → TAryTree t //
          (∀ r : Fin m, fs r ≠ .nil) ∧ (∑ r : Fin m, (fs r).numNodes) = n }))
    (fun x y hxy ↦ by ext r; exact congrFun (congrArg Subtype.val hxy) r)

noncomputable instance instFintypeNumNodesEq (t m n : ℕ) :
    Fintype { s : GiantRootSequence t m // s.numNodes = n } :=
  Fintype.ofFinite _

end GiantRootSequence

/-- The multivariate generating series of giant-root sequences of `m` nonempty $t$-ary trees:
$\sum_{n \ge 1} X^n \sum_{|S| = n} \prod_{i=0}^{t-1} y_i^{a_i(S)}$. -/
noncomputable def giantRootSequenceSeries (t m : ℕ) (R : Type*) [CommRing R] :
    (MvPolynomial (Fin t) R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else
      ∑ s : { s : GiantRootSequence t m // s.numNodes = n },
        ∏ i : Fin t, (MvPolynomial.X i : MvPolynomial (Fin t) R) ^ (s.1.edgeCount i)

theorem giantRootSequenceSeries_def (t m : ℕ) (R : Type*) [CommRing R] :
    giantRootSequenceSeries t m R =
      PowerSeries.mk fun n ↦
        if n = 0 then 0 else
          ∑ s : { s : GiantRootSequence t m // s.numNodes = n },
            ∏ i : Fin t, (MvPolynomial.X i : MvPolynomial (Fin t) R) ^ (s.1.edgeCount i) := by
  unfold giantRootSequenceSeries
  rfl

end Papers.arxiv_2205_13374
