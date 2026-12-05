module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Lindberg and Jose Israel Rodriguez, "Invariants of SDP exactness in quadratic programming",
arXiv:2211.05645 (v1), https://arxiv.org/abs/2211.05645. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05645.PolyhedralCones
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Cone-Search Descent, Bipartite Hypercube Digraph, and Termination

This module formalizes the greedy coordinate-flip cone-search procedure (`\label{alg:Px}`), the
undirected bipartite hypercube graph and directed descent graph $G$ on $\{-1, +1\}^n$, the
two-variable directed-graph example, the alternating-sign move inequality (`\label{lem:ineq}`), and
directed acyclicity and termination via cycle-sum cancellation from Section 4.2 of Julia Lindberg
and Jose Israel Rodriguez, "Invariants of SDP exactness in quadratic programming"
(`arXiv:2211.05645v1`), under standard Lean axioms:

1. **Greedy coordinate-flip cone search (`\label{alg:Px}`)**:
   - First negative linear-form selector `bqpFirstNegIndex`, single-step transition `bqpAlgStep`,
     and stationary trajectory `bqpAlgIter` on $\{-1, +1\}^n$.
   - Characterizations `bqpFirstNegIndex_eq_some_iff`,
     `bqpFirstNegIndex_eq_some_iff_of_isBqpGeneric`, and `bqpFirstNegIndex_eq_none_iff`.
2. **Bipartite hypercube graph and directed descent graph $G$**:
   - Even/odd Hamming-parity vertex classes `bqpEvenSet` ($V_E$) and `bqpOddSet` ($V_O$), undirected
     hypercube graph `bqpHypercubeGraph` pulled back from `SimpleGraph.hypercubeGraph` via
     `bqpHypercubeGraphIso`, with bipartition `isBipartiteWith_bqpHypercubeGraph`, degree
     `degree_bqpHypercubeGraph`, and edge count `card_edgeFinset_bqpHypercubeGraph`
     ($n \cdot 2^{n-1}$).
   - Directed graph `bqpDigraph`, equivalence with the $V_E$/$V_O$ left/right orientation rule
     (`bqpDigraph_adj_of_flipCoord_iff`, `bqpDigraph_adj_symm_of_flipCoord_iff`,
     `bqpDigraph_adj_iff_even_odd`), strict objective descent along arcs and algorithm steps, and
     for generic `(C, c)`: `isOrientationOf_bqpDigraph`, `arcCount_bqpDigraph`, and
     `isSink_bqpDigraph_iff`.
3. **Two-variable directed-graph example (`n = 2`)**:
   - General $n = 2$ edge linear forms on $(1, 1)$ and $(-1, -1)$, concrete objective
     `(ex45C, ex45c)` with edge weights $-8, -2, 2, -4$, the four directed arcs, unique sink at
     $(-1, 1)$, and deduction via `\label{prop:Px_global}` that $(-1, 1)$ is the unique global
     minimizer.
4. **Move-sequence inequality (`\label{lem:ineq}`) and acyclicity/termination**:
   - Flip-sequence state `flipSeqState`, coordinate count `flipCount`, induced expression
     `bqpMoveExpr`, and move inequality `bqpLinearForm_flipSeqState_ones_neg_iff`.
   - Alternating-sign cycle-sum cancellation `sum_neg_bqpLinearForm_cycle_eq_zero` and
     `sum_bqpMoveExpr_cycle_eq_zero`, universal acyclicity `isAcyclic_bqpDigraph`, topological
     numbering `exists_topologicalSort_bqpDigraph`, sink existence `exists_isSink_bqpDigraph`,
     generic cone existence `exists_mem_bqpCone_of_isBqpGeneric`, distinctness of visited vertices,
     termination in at most $2^n - 1$ steps (`bqpAlgIter_terminates_le_two_pow_sub_one`,
     `bqpAlgOutput`, `bqpAlgSteps`), and non-generic boundary sharpness `not_mem_bqpCone_zero`.

## Main declarations

- `Papers.«arxiv-2211.05645».bqpFirstNegIndex`,
  `Papers.«arxiv-2211.05645».bqpFirstNegIndex_eq_none_iff`,
  `Papers.«arxiv-2211.05645».bqpFirstNegIndex_eq_some_iff`,
  `Papers.«arxiv-2211.05645».bqpFirstNegIndex_eq_some_iff_of_isBqpGeneric`,
  `Papers.«arxiv-2211.05645».bqpAlgStep`, `Papers.«arxiv-2211.05645».bqpAlgIter`,
  `Papers.«arxiv-2211.05645».bqpAlgIter_mem_realVariety`.
- `Papers.«arxiv-2211.05645».bqpEvenSet`, `Papers.«arxiv-2211.05645».bqpOddSet`,
  `Papers.«arxiv-2211.05645».bqpHypercubeGraph`,
  `Papers.«arxiv-2211.05645».bqpHypercubeGraphIso`,
  `Papers.«arxiv-2211.05645».isBipartiteWith_bqpHypercubeGraph`,
  `Papers.«arxiv-2211.05645».degree_bqpHypercubeGraph`,
  `Papers.«arxiv-2211.05645».card_edgeFinset_bqpHypercubeGraph`,
  `Papers.«arxiv-2211.05645».bqpDigraph`,
  `Papers.«arxiv-2211.05645».bqpDigraph_adj_iff_even_odd`,
  `Papers.«arxiv-2211.05645».isOrientationOf_bqpDigraph`,
  `Papers.«arxiv-2211.05645».arcCount_bqpDigraph`,
  `Papers.«arxiv-2211.05645».isSink_bqpDigraph_iff`,
  `Papers.«arxiv-2211.05645».bqpAlgStep_adj_and_qcqpObj_lt`.
- `Papers.«arxiv-2211.05645».ex45C`, `Papers.«arxiv-2211.05645».ex45c`,
  `Papers.«arxiv-2211.05645».ex45_unique_isSink`,
  `Papers.«arxiv-2211.05645».ex45_unique_globalMin`.
- `Papers.«arxiv-2211.05645».flipSeqState`, `Papers.«arxiv-2211.05645».flipCount`,
  `Papers.«arxiv-2211.05645».flipSeqState_ones_apply`,
  `Papers.«arxiv-2211.05645».bqpMoveExpr`,
  `Papers.«arxiv-2211.05645».bqpLinearForm_flipSeqState_ones_neg_iff`,
  `Papers.«arxiv-2211.05645».sum_neg_bqpLinearForm_cycle_eq_zero`,
  `Papers.«arxiv-2211.05645».sum_bqpMoveExpr_cycle_eq_zero`,
  `Papers.«arxiv-2211.05645».isAcyclic_bqpDigraph`,
  `Papers.«arxiv-2211.05645».exists_topologicalSort_bqpDigraph`,
  `Papers.«arxiv-2211.05645».exists_isSink_bqpDigraph`,
  `Papers.«arxiv-2211.05645».exists_mem_bqpCone_of_isBqpGeneric`,
  `Papers.«arxiv-2211.05645».bqpAlgIter_terminates_le_two_pow_sub_one`,
  `Papers.«arxiv-2211.05645».bqpAlgOutput`, `Papers.«arxiv-2211.05645».bqpAlgSteps`,
  `Papers.«arxiv-2211.05645».mem_bqpCone_bqpAlgOutput`,
  `Papers.«arxiv-2211.05645».bqpAlgSteps_le_two_pow_sub_one`,
  `Papers.«arxiv-2211.05645».not_mem_bqpCone_zero`.

## Source correspondence

Compiled source: `arXiv:2211.05645v1` (`revision1-arxiv.tex`):
- `\label{alg:Px}`, `\label{alg:stepP}`, `\label{alg:step2}` (Section 4.2, lines 783–804):
  `bqpFirstNegIndex`, `bqpFirstNegIndex_eq_none_iff`, `bqpFirstNegIndex_eq_some_iff`,
  `bqpFirstNegIndex_eq_some_iff_of_isBqpGeneric`, `bqpAlgStep`, `bqpAlgIter`,
  `bqpAlgIter_mem_realVariety`.
- Bipartite hypercube graph and directed graph $G$ (Section 4.2, lines 810–816): `bqpEvenSet`,
  `bqpOddSet`, `bqpHypercubeGraph`, `bqpHypercubeGraphIso`, `isBipartiteWith_bqpHypercubeGraph`,
  `degree_bqpHypercubeGraph`, `card_edgeFinset_bqpHypercubeGraph`, `bqpDigraph`,
  `bqpDigraph_adj_of_flipCoord_iff`, `bqpDigraph_adj_symm_of_flipCoord_iff`,
  `bqpDigraph_adj_iff_even_odd`, `isOrientationOf_bqpDigraph`, `arcCount_bqpDigraph`,
  `isSink_bqpDigraph_iff`, `bqpAlgStep_adj_and_qcqpObj_lt`.
- Two-variable directed-graph example (Section 4.2, lines 818–855):
  `bqpLinearForm_finTwo_one_one_zero`, `bqpLinearForm_finTwo_one_one_one`,
  `bqpLinearForm_finTwo_negOne_negOne_zero`, `bqpLinearForm_finTwo_negOne_negOne_one`, `ex45C`,
  `ex45c`, `ex45_edge_values`, `ex45_arcs`, `ex45_unique_isSink`, `ex45_unique_globalMin`.
- `\label{lem:ineq}`, `\label{alg:inequality}` (Section 4.2, lines 860–868): `flipSeqState`,
  `flipCount`, `flipSeqState_ones_apply`, `bqpMoveExpr`,
  `bqpLinearForm_flipSeqState_ones_neg_iff`.
- Acyclicity and termination theorem (Section 4.2, lines 870–883):
  `sum_neg_bqpLinearForm_cycle_eq_zero`, `sum_bqpMoveExpr_cycle_eq_zero`, `isAcyclic_bqpDigraph`,
  `exists_topologicalSort_bqpDigraph`, `exists_isSink_bqpDigraph`,
  `exists_mem_bqpCone_of_isBqpGeneric`, `bqpAlgIter_injective_before_termination`,
  `bqpAlgIter_terminates_le_two_pow_sub_one`, `bqpAlgOutput`, `bqpAlgSteps`,
  `mem_bqpCone_bqpAlgOutput`, `bqpAlgSteps_le_two_pow_sub_one`, `not_mem_bqpCone_zero`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_05645

/-! ### 1. Greedy coordinate-flip cone-search procedure -/

section ConeSearchAlgorithm

/-- Flipping the same coordinate `k` twice returns the original vector `x`. -/
@[simp] lemma flipCoord_flipCoord_same {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    flipCoord (flipCoord x k) k = x := by
  ext i; by_cases hik : i = k <;> simp [hik]

/-- On `realVariety (bqpSystem n)`, `flipCoord x` is injective in the coordinate index. -/
lemma flipCoord_injective_of_mem_realVariety {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ realVariety (bqpSystem n)) : Function.Injective (flipCoord x) := by
  intro i j hij; by_contra hne
  have hval := congrFun hij i
  rw [flipCoord_apply_same, flipCoord_apply_ne _ hne] at hval
  exact realVariety_bqpSystem_ne_zero hx i (by linarith)

/-- Negating coordinate `k` negates the `k`-th linear form `bqpLinearForm C c x k`. -/
theorem bqpLinearForm_flipCoord_same {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) (x : Fin n → ℝ) (k : Fin n) :
    bqpLinearForm C c (flipCoord x k) k = -bqpLinearForm C c x k := by
  rw [bqpLinearForm_apply, bqpLinearForm_apply, flipCoord_apply_same, div_neg]
  have hsum : (∑ i ∈ Finset.univ.filter (· ≠ k), C.toMatrix i k * flipCoord x k i) =
      ∑ i ∈ Finset.univ.filter (· ≠ k), C.toMatrix i k * x i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [flipCoord_apply_ne x (Finset.mem_filter.mp hi).2]
  rw [hsum]; ring

/-- First coordinate index `i : Fin n` at which `bqpLinearForm C c x i < 0`, or `none` if all
coordinates have nonnegative linear forms. -/
noncomputable def bqpFirstNegIndex {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) : Option (Fin n) := by
  classical exact Fin.find? fun i : Fin n ↦ decide (bqpLinearForm C c x i < 0)

/-- Definitional formula for `bqpFirstNegIndex`. -/
lemma bqpFirstNegIndex_def {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) :
    bqpFirstNegIndex C c x =
      @Fin.find? n fun i ↦ @decide (bqpLinearForm C c x i < 0) (Classical.propDecidable _) := by
  classical rfl

/-- `bqpFirstNegIndex C c x = some i` if and only if `bqpLinearForm C c x i < 0` and no earlier
coordinate `j < i` has a negative linear form. -/
theorem bqpFirstNegIndex_eq_some_iff {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {x : Fin n → ℝ} {i : Fin n} :
    bqpFirstNegIndex C c x = some i ↔
      bqpLinearForm C c x i < 0 ∧ ∀ j < i, ¬ bqpLinearForm C c x j < 0 := by
  classical rw [bqpFirstNegIndex_def, ← Option.mem_def, Fin.mem_find?_iff]; simp

/-- For generic `(C, c)` and `x ∈ realVariety (bqpSystem n)`, `bqpFirstNegIndex C c x = some i`
holds if and only if `bqpLinearForm C c x i < 0` and `0 < bqpLinearForm C c x j` for all `j < i`.
-/
theorem bqpFirstNegIndex_eq_some_iff_of_isBqpGeneric {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {c : Fin n → ℝ} (hg : IsBqpGeneric C c) {x : Fin n → ℝ}
    (hx : x ∈ realVariety (bqpSystem n)) {i : Fin n} :
    bqpFirstNegIndex C c x = some i ↔
      bqpLinearForm C c x i < 0 ∧ ∀ j < i, 0 < bqpLinearForm C c x j := by
  rw [bqpFirstNegIndex_eq_some_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
  rw [not_lt, le_iff_lt_or_eq]
  exact ⟨fun h ↦ h.resolve_right (hg.bqpLinearForm_ne_zero hx j).symm, Or.inl⟩

/-- `bqpFirstNegIndex C c x = none` if and only if every coordinate has `0 ≤ bqpLinearForm C c x i`.
-/
theorem bqpFirstNegIndex_eq_none_iff_nonneg {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {c : Fin n → ℝ} {x : Fin n → ℝ} :
    bqpFirstNegIndex C c x = none ↔ ∀ i : Fin n, 0 ≤ bqpLinearForm C c x i := by
  rw [Option.eq_none_iff_forall_not_mem]
  refine ⟨fun h i ↦ ?_, fun h i hi ↦ not_lt_of_ge (h i)
    (bqpFirstNegIndex_eq_some_iff.mp (Option.mem_def.mp hi)).1⟩
  by_contra hlt; rw [not_le] at hlt
  have hne : (Finset.univ.filter fun j : Fin n ↦ bqpLinearForm C c x j < 0).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩
  let i₀ := (Finset.univ.filter fun j : Fin n ↦ bqpLinearForm C c x j < 0).min' hne
  have hi₀_mem := (Finset.univ.filter fun j : Fin n ↦ bqpLinearForm C c x j < 0).min'_mem hne
  have hi₀_some : bqpFirstNegIndex C c x = some i₀ := bqpFirstNegIndex_eq_some_iff.mpr
    ⟨(Finset.mem_filter.mp hi₀_mem).2, fun j hj hneg ↦
      not_le_of_gt hj (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneg⟩))⟩
  exact h i₀ (Option.mem_def.mpr hi₀_some)

/-- For generic `(C, c)` and `x ∈ realVariety (bqpSystem n)`, `bqpFirstNegIndex C c x = none` if
and only if `(C, c) ∈ bqpCone n x`. -/
theorem bqpFirstNegIndex_eq_none_iff {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    (hg : IsBqpGeneric C c) {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n)) :
    bqpFirstNegIndex C c x = none ↔ (C, c) ∈ bqpCone n x := by
  rw [bqpFirstNegIndex_eq_none_iff_nonneg, mem_bqpCone_iff]
  refine forall_congr' fun i ↦ ?_
  rw [le_iff_lt_or_eq]
  exact ⟨fun h ↦ h.resolve_right (hg.bqpLinearForm_ne_zero hx i).symm, Or.inl⟩

/-- Single step of the greedy cone-search procedure: negates the first coordinate with negative
`bqpLinearForm`, or returns `none` when no negative coordinate exists. -/
noncomputable def bqpAlgStep {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) : Option (Fin n → ℝ) :=
  (bqpFirstNegIndex C c x).map (flipCoord x)

/-- Definitional formula for `bqpAlgStep`. -/
lemma bqpAlgStep_def {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) (x : Fin n → ℝ) :
    bqpAlgStep C c x = (bqpFirstNegIndex C c x).map (flipCoord x) := by rfl

/-- `bqpAlgStep C c x = none` if and only if `bqpFirstNegIndex C c x = none`. -/
@[simp] lemma bqpAlgStep_eq_none_iff {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {x : Fin n → ℝ} : bqpAlgStep C c x = none ↔ bqpFirstNegIndex C c x = none :=
  Option.map_eq_none_iff

/-- `bqpAlgStep C c x = some y` if and only if some index `i` is selected by `bqpFirstNegIndex` and
`y = flipCoord x i`. -/
lemma bqpAlgStep_eq_some_iff {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {x y : Fin n → ℝ} :
    bqpAlgStep C c x = some y ↔ ∃ i : Fin n, bqpFirstNegIndex C c x = some i ∧ flipCoord x i = y :=
  Option.map_eq_some_iff

/-- Any step output `y` of `bqpAlgStep` from `x ∈ realVariety (bqpSystem n)` remains in
`realVariety (bqpSystem n)`. -/
lemma bqpAlgStep_mem_realVariety {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {x y : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n)) (hstep : bqpAlgStep C c x = some y) :
    y ∈ realVariety (bqpSystem n) := by
  obtain ⟨i, _, rfl⟩ := bqpAlgStep_eq_some_iff.mp hstep
  exact flipCoord_mem_realVariety_bqpSystem hx i

/-- Iterated trajectory of the greedy cone-search procedure starting from `x`, remaining stationary
once `bqpAlgStep` returns `none`. -/
noncomputable def bqpAlgIter {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x
  | k + 1 => (bqpAlgStep C c (bqpAlgIter C c x k)).getD (bqpAlgIter C c x k)

/-- Initial state of `bqpAlgIter`. -/
@[simp] lemma bqpAlgIter_zero {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) : bqpAlgIter C c x 0 = x := by rfl

/-- One-step recurrence for `bqpAlgIter`. -/
lemma bqpAlgIter_succ {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) (x : Fin n → ℝ)
    (k : ℕ) :
    bqpAlgIter C c x (k + 1) =
      (bqpAlgStep C c (bqpAlgIter C c x k)).getD (bqpAlgIter C c x k) := by rfl

/-- If `bqpFirstNegIndex C c (bqpAlgIter C c x k) = some i`, then step `k + 1` flips coordinate
`i`. -/
lemma bqpAlgIter_succ_of_eq_some {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {x : Fin n → ℝ} {k : ℕ} {i : Fin n}
    (hsome : bqpFirstNegIndex C c (bqpAlgIter C c x k) = some i) :
    bqpAlgIter C c x (k + 1) = flipCoord (bqpAlgIter C c x k) i := by
  rw [bqpAlgIter_succ, bqpAlgStep_def, hsome]; rfl

/-- If `bqpFirstNegIndex C c (bqpAlgIter C c x k) = none`, then `bqpAlgIter` stays fixed at all
subsequent indices `m ≥ k`. -/
lemma bqpAlgIter_eq_of_eq_none {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {x : Fin n → ℝ} {k m : ℕ} (hnone : bqpFirstNegIndex C c (bqpAlgIter C c x k) = none)
    (hkm : k ≤ m) : bqpAlgIter C c x m = bqpAlgIter C c x k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ t _ ih => rw [bqpAlgIter_succ, ih, bqpAlgStep_def, hnone]; rfl

/-- Starting from `x ∈ realVariety (bqpSystem n)`, every iterate `bqpAlgIter C c x k` lies in
`realVariety (bqpSystem n)`. -/
theorem bqpAlgIter_mem_realVariety {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n)) (k : ℕ) :
    bqpAlgIter C c x k ∈ realVariety (bqpSystem n) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [bqpAlgIter_succ]
    cases hstep : bqpAlgStep C c (bqpAlgIter C c x k) with
    | none => exact ih
    | some y => exact bqpAlgStep_mem_realVariety ih hstep

end ConeSearchAlgorithm

/-! ### 2. Bipartite hypercube graph and directed descent graph -/

section BipartiteDigraph

/-- Canonical vertex `(1, ..., 1)` in `realVariety (bqpSystem n)`. -/
def bqpOnesVertex (n : ℕ) : realVariety (bqpSystem n) :=
  ⟨fun _ ↦ 1, mem_realVariety_bqpSystem_iff.mpr fun _ ↦ Or.inl rfl⟩

/-- The underlying vector of `bqpOnesVertex n` is `fun _ ↦ 1`. -/
@[simp] lemma bqpOnesVertex_val (n : ℕ) : (bqpOnesVertex n).1 = fun _ ↦ 1 := by rfl

/-- Set $V_E$ of binary vertices in $\{-1, +1\}^n$ differing from $(1, \dots, 1)$ in an even number
of coordinates. -/
def bqpEvenSet (n : ℕ) : Set (realVariety (bqpSystem n)) :=
  { u | Even (Finset.univ.filter fun i : Fin n ↦ u.1 i ≠ 1).card }

/-- Set $V_O$ of binary vertices in $\{-1, +1\}^n$ differing from $(1, \dots, 1)$ in an odd number
of coordinates. -/
def bqpOddSet (n : ℕ) : Set (realVariety (bqpSystem n)) :=
  { u | Odd (Finset.univ.filter fun i : Fin n ↦ u.1 i ≠ 1).card }

/-- Membership characterization for `bqpEvenSet`. -/
@[simp] lemma mem_bqpEvenSet_iff {n : ℕ} {u : realVariety (bqpSystem n)} :
    u ∈ bqpEvenSet n ↔ Even (Finset.univ.filter fun i : Fin n ↦ u.1 i ≠ 1).card := Iff.rfl

/-- Membership characterization for `bqpOddSet`. -/
@[simp] lemma mem_bqpOddSet_iff {n : ℕ} {u : realVariety (bqpSystem n)} :
    u ∈ bqpOddSet n ↔ Odd (Finset.univ.filter fun i : Fin n ↦ u.1 i ≠ 1).card := Iff.rfl

/-- `bqpEvenSet n` and `bqpOddSet n` are disjoint. -/
theorem disjoint_bqpEvenSet_bqpOddSet (n : ℕ) : Disjoint (bqpEvenSet n) (bqpOddSet n) :=
  Set.disjoint_left.mpr fun _ hu ho ↦ Nat.not_even_iff_odd.mpr ho hu

/-- `bqpEvenSet n` and `bqpOddSet n` cover `realVariety (bqpSystem n)`. -/
theorem bqpEvenSet_union_bqpOddSet (n : ℕ) : bqpEvenSet n ∪ bqpOddSet n = Set.univ := by
  ext u; simp [Nat.even_or_odd]

private lemma flipCoord_diff_ones_parity {n : ℕ} {u w : realVariety (bqpSystem n)} {i : Fin n}
    (hw : w.1 = flipCoord u.1 i) :
    (Even (Finset.univ.filter fun j : Fin n ↦ w.1 j ≠ 1).card ↔
      Odd (Finset.univ.filter fun j : Fin n ↦ u.1 j ≠ 1).card) ∧
    (Odd (Finset.univ.filter fun j : Fin n ↦ w.1 j ≠ 1).card ↔
      Even (Finset.univ.filter fun j : Fin n ↦ u.1 j ≠ 1).card) := by
  let Su := Finset.univ.filter fun j : Fin n ↦ u.1 j ≠ 1
  let Sw := Finset.univ.filter fun j : Fin n ↦ w.1 j ≠ 1
  suffices hcard : Sw.card = Su.card + 1 ∨ Su.card = Sw.card + 1 by
    rcases hcard with h | h <;> rw [h]
    · exact ⟨Nat.even_add_one.trans Nat.not_even_iff_odd,
        Nat.odd_add_one.trans Nat.not_odd_iff_even⟩
    · exact ⟨(Nat.odd_add_one.trans Nat.not_odd_iff_even).symm,
        (Nat.even_add_one.trans Nat.not_even_iff_odd).symm⟩
  rcases mem_realVariety_bqpSystem_iff.mp u.2 i with hui | hui
  · left
    have hnot : i ∉ Su := by simp [Su, hui]
    have hSw : Sw = insert i Su := by
      ext j
      simp only [Sw, Su, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; rw [hw, flipCoord_apply_same, hui]; norm_num
      · rw [hw, flipCoord_apply_ne _ hji]; simp [hji]
    rw [hSw, Finset.card_insert_of_notMem hnot]
  · right
    have hmem : i ∈ Su := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hui]; norm_num⟩
    have hSw : Sw = Su.erase i := by
      ext j
      simp only [Sw, Su, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; rw [hw, flipCoord_apply_same, hui]; norm_num
      · rw [hw, flipCoord_apply_ne _ hji]; simp [hji]
    rw [hSw]; have herase := Finset.card_erase_add_one hmem; omega

/-- `realVarietyBqpSystemEquiv n` intertwines `flipCoord · i` on `realVariety (bqpSystem n)` with
single-coordinate Boolean negation `Function.update · i (! · i)`. -/
theorem realVarietyBqpSystemEquiv_flipCoord {n : ℕ} (u : realVariety (bqpSystem n)) (i : Fin n) :
    realVarietyBqpSystemEquiv n ⟨flipCoord u.1 i, flipCoord_mem_realVariety_bqpSystem u.2 i⟩ =
      Function.update (realVarietyBqpSystemEquiv n u) i (!(realVarietyBqpSystemEquiv n u i)) := by
  ext j
  by_cases hji : j = i
  · subst hji
    rcases mem_realVariety_bqpSystem_iff.mp u.2 j with hu | hu <;>
      simp [hu] <;> norm_num
  · simp [hji]

/-- Undirected hypercube graph on `realVariety (bqpSystem n)`, defined as the pullback of the
canonical $n$-cube `SimpleGraph.hypercubeGraph n` along `realVarietyBqpSystemEquiv n`. -/
noncomputable def bqpHypercubeGraph (n : ℕ) : SimpleGraph (realVariety (bqpSystem n)) :=
  (SimpleGraph.hypercubeGraph n).comap (realVarietyBqpSystemEquiv n)

/-- Definitional expansion of `bqpHypercubeGraph`. -/
lemma bqpHypercubeGraph_def (n : ℕ) :
    bqpHypercubeGraph n = (SimpleGraph.hypercubeGraph n).comap (realVarietyBqpSystemEquiv n) :=
  (rfl)

/-- Canonical graph isomorphism between `bqpHypercubeGraph n` and `SimpleGraph.hypercubeGraph n`
induced by `realVarietyBqpSystemEquiv n`. -/
noncomputable def bqpHypercubeGraphIso (n : ℕ) :
    bqpHypercubeGraph n ≃g SimpleGraph.hypercubeGraph n :=
  SimpleGraph.Iso.comap (realVarietyBqpSystemEquiv n) (SimpleGraph.hypercubeGraph n)

/-- Underlying vertex evaluation of `bqpHypercubeGraphIso`. -/
@[simp] lemma bqpHypercubeGraphIso_apply {n : ℕ} (u : realVariety (bqpSystem n)) :
    bqpHypercubeGraphIso n u = realVarietyBqpSystemEquiv n u := (rfl)

/-- Adjacency formula for `bqpHypercubeGraph` via single-coordinate sign flips. -/
@[simp] lemma bqpHypercubeGraph_adj {n : ℕ} {u w : realVariety (bqpSystem n)} :
    (bqpHypercubeGraph n).Adj u w ↔ ∃ i : Fin n, w.1 = flipCoord u.1 i := by
  change (SimpleGraph.hypercubeGraph n).Adj
    (realVarietyBqpSystemEquiv n u) (realVarietyBqpSystemEquiv n w) ↔ _
  rw [SimpleGraph.hypercubeGraph_adj_iff_exists_update_not]
  refine exists_congr fun i ↦ ?_
  rw [← realVarietyBqpSystemEquiv_flipCoord u i, (realVarietyBqpSystemEquiv n).apply_eq_iff_eq,
    Subtype.ext_iff]

/-- Two binary vertices are adjacent in `bqpHypercubeGraph n` if and only if they differ in
precisely one coordinate. -/
theorem bqpHypercubeGraph_adj_iff_card_filter_eq_one {n : ℕ} {u w : realVariety (bqpSystem n)} :
    (bqpHypercubeGraph n).Adj u w ↔
      (Finset.univ.filter fun i : Fin n ↦ u.1 i ≠ w.1 i).card = 1 := by
  change (SimpleGraph.hypercubeGraph n).Adj
    (realVarietyBqpSystemEquiv n u) (realVarietyBqpSystemEquiv n w) ↔ _
  rw [SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one, hammingDist]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦
      realVarietyBqpSystemEquiv n u i ≠ realVarietyBqpSystemEquiv n w i) =
      Finset.univ.filter fun i : Fin n ↦ u.1 i ≠ w.1 i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, realVarietyBqpSystemEquiv_apply]
    rcases mem_realVariety_bqpSystem_iff.mp u.2 i with hu | hu <;>
      rcases mem_realVariety_bqpSystem_iff.mp w.2 i with hw | hw <;> norm_num [hu, hw]
  rw [hfilt]

/-- `bqpHypercubeGraph n` is bipartite with vertex parts `bqpEvenSet n` and `bqpOddSet n`. -/
theorem isBipartiteWith_bqpHypercubeGraph (n : ℕ) :
    (bqpHypercubeGraph n).IsBipartiteWith (bqpEvenSet n) (bqpOddSet n) where
  disjoint := disjoint_bqpEvenSet_bqpOddSet n
  mem_of_adj u w hadj := by
    obtain ⟨i, hw⟩ := bqpHypercubeGraph_adj.mp hadj
    have hp := flipCoord_diff_ones_parity hw
    rcases Nat.even_or_odd (Finset.univ.filter fun j : Fin n ↦ u.1 j ≠ 1).card with he | ho
    · exact Or.inl ⟨he, hp.2.mpr he⟩
    · exact Or.inr ⟨ho, hp.1.mpr ho⟩

/-- Decidability instance for adjacency in `bqpHypercubeGraph n`, transported from
`SimpleGraph.hypercubeGraph n`. -/
noncomputable instance instDecidableRelBqpHypercubeGraphAdj (n : ℕ) :
    DecidableRel (bqpHypercubeGraph n).Adj := fun u w ↦
  inferInstanceAs <| Decidable <| (SimpleGraph.hypercubeGraph n).Adj
    (realVarietyBqpSystemEquiv n u) (realVarietyBqpSystemEquiv n w)

/-- Canonical `Fintype` instance on the edge set of `bqpHypercubeGraph n`, transported along
`bqpHypercubeGraphIso n`. -/
noncomputable instance instFintypeBqpHypercubeGraphEdgeSet (n : ℕ) :
    Fintype (bqpHypercubeGraph n).edgeSet :=
  Fintype.ofEquiv _ (bqpHypercubeGraphIso n).mapEdgeSet.symm

/-- Every vertex of `bqpHypercubeGraph n` has degree `n`. -/
@[simp] theorem degree_bqpHypercubeGraph {n : ℕ} (u : realVariety (bqpSystem n)) :
    (bqpHypercubeGraph n).degree u = n := by
  rw [← (bqpHypercubeGraphIso n).degree_eq u, SimpleGraph.degree_hypercubeGraph]

/-- `bqpHypercubeGraph n` has `n * 2 ^ (n - 1)` undirected edges for all `n : ℕ`. -/
@[simp] theorem card_edgeFinset_bqpHypercubeGraph (n : ℕ)
    [Fintype (bqpHypercubeGraph n).edgeSet] :
    (bqpHypercubeGraph n).edgeFinset.card = n * 2 ^ (n - 1) := by
  rw [(bqpHypercubeGraphIso n).card_edgeFinset_eq, SimpleGraph.card_edgeFinset_hypercubeGraph]

/-- Directed descent graph $G$ on `realVariety (bqpSystem n)` associated to `(C, c)`, with a
directed arc `u → w` whenever `w` flips a coordinate `i` of `u` satisfying
`bqpLinearForm C c u.1 i < 0`. -/
def bqpDigraph {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    Digraph (realVariety (bqpSystem n)) where
  Adj u w := ∃ i : Fin n, w.1 = flipCoord u.1 i ∧ bqpLinearForm C c u.1 i < 0

/-- Adjacency characterization for `bqpDigraph`. -/
@[simp] lemma bqpDigraph_adj {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {u w : realVariety (bqpSystem n)} :
    (bqpDigraph C c).Adj u w ↔
      ∃ i : Fin n, w.1 = flipCoord u.1 i ∧ bqpLinearForm C c u.1 i < 0 := Iff.rfl

/-- Along a single-coordinate flip `w.1 = flipCoord u.1 i`, `(bqpDigraph C c).Adj u w` holds if and
only if `bqpLinearForm C c u.1 i < 0`. -/
theorem bqpDigraph_adj_of_flipCoord_iff {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {u w : realVariety (bqpSystem n)} {i : Fin n} (hw : w.1 = flipCoord u.1 i) :
    (bqpDigraph C c).Adj u w ↔ bqpLinearForm C c u.1 i < 0 := by
  rw [bqpDigraph_adj]
  refine ⟨fun ⟨j, hj, hneg⟩ ↦ ?_, fun hneg ↦ ⟨i, hw, hneg⟩⟩
  have hji : j = i := flipCoord_injective_of_mem_realVariety u.2 (hj.symm.trans hw)
  rwa [hji] at hneg

/-- Along a single-coordinate flip `y.1 = flipCoord x.1 i`, the reverse arc
`(bqpDigraph C c).Adj y x` holds if and only if `0 < bqpLinearForm C c x.1 i`. -/
theorem bqpDigraph_adj_symm_of_flipCoord_iff {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {c : Fin n → ℝ} {x y : realVariety (bqpSystem n)} {i : Fin n} (hi : y.1 = flipCoord x.1 i) :
    (bqpDigraph C c).Adj y x ↔ 0 < bqpLinearForm C c x.1 i := by
  have hx' : x.1 = flipCoord y.1 i := by rw [hi, flipCoord_flipCoord_same]
  rw [bqpDigraph_adj_of_flipCoord_iff hx', hi, bqpLinearForm_flipCoord_same, neg_lt_zero]

/-- Complete equivalence of `bqpDigraph C c` with the bipartite $V_E$/$V_O$ orientation rule. -/
theorem bqpDigraph_adj_iff_even_odd {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {u w : realVariety (bqpSystem n)} :
    (bqpDigraph C c).Adj u w ↔
      (u ∈ bqpEvenSet n ∧ w ∈ bqpOddSet n ∧
        ∃ i : Fin n, w.1 = flipCoord u.1 i ∧ bqpLinearForm C c u.1 i < 0) ∨
      (w ∈ bqpEvenSet n ∧ u ∈ bqpOddSet n ∧
        ∃ i : Fin n, u.1 = flipCoord w.1 i ∧ 0 < bqpLinearForm C c w.1 i) := by
  constructor
  · rintro ⟨i, hw, hneg⟩
    rcases (isBipartiteWith_bqpHypercubeGraph n).mem_of_adj
        (bqpHypercubeGraph_adj.mpr ⟨i, hw⟩) with ⟨huE, hwO⟩ | ⟨huO, hwE⟩
    · exact Or.inl ⟨huE, hwO, i, hw, hneg⟩
    · refine Or.inr ⟨hwE, huO, i, by rw [hw, flipCoord_flipCoord_same], ?_⟩
      rw [hw, bqpLinearForm_flipCoord_same]; exact neg_pos.mpr hneg
  · rintro (⟨_, _, i, hw, hneg⟩ | ⟨_, _, i, hu, hpos⟩)
    · exact ⟨i, hw, hneg⟩
    · exact (bqpDigraph_adj_symm_of_flipCoord_iff hu).mpr hpos

/-- `bqpDigraph C c` is asymmetric (`Digraph.IsOriented`) for every `(C, c)`. -/
theorem isOriented_bqpDigraph {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    (bqpDigraph C c).IsOriented := by
  intro u w ⟨i, hw, hneg⟩ hwu
  have hneg' := (bqpDigraph_adj_of_flipCoord_iff (by rw [hw, flipCoord_flipCoord_same])).mp hwu
  rw [hw, bqpLinearForm_flipCoord_same] at hneg'; linarith

/-- Every directed arc `u → w` of `bqpDigraph C c` strictly decreases `qcqpObj C c`. -/
theorem qcqpObj_lt_of_bqpDigraph_adj {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {u w : realVariety (bqpSystem n)} (hadj : (bqpDigraph C c).Adj u w) :
    qcqpObj C c w.1 < qcqpObj C c u.1 := by
  obtain ⟨i, hw, hneg⟩ := hadj
  have hsub := qcqpObj_flipCoord_sub C c u.2 i; rw [← hw] at hsub; linarith

/-- Every step `bqpAlgStep C c x.1 = some y` traverses a directed arc of `bqpDigraph C c` and
strictly decreases `qcqpObj C c`. -/
theorem bqpAlgStep_adj_and_qcqpObj_lt {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {x : realVariety (bqpSystem n)} {y : Fin n → ℝ} (hstep : bqpAlgStep C c x.1 = some y) :
    ∃ hy : y ∈ realVariety (bqpSystem n),
      (bqpDigraph C c).Adj x ⟨y, hy⟩ ∧ qcqpObj C c y < qcqpObj C c x.1 := by
  obtain ⟨i, hsome, rfl⟩ := bqpAlgStep_eq_some_iff.mp hstep
  have hy := flipCoord_mem_realVariety_bqpSystem x.2 i
  have hadj : (bqpDigraph C c).Adj x ⟨flipCoord x.1 i, hy⟩ :=
    ⟨i, rfl, (bqpFirstNegIndex_eq_some_iff.mp hsome).1⟩
  exact ⟨hy, hadj, qcqpObj_lt_of_bqpDigraph_adj hadj⟩

/-- For generic `(C, c)`, `bqpDigraph C c` is an orientation of `bqpHypercubeGraph n`. -/
theorem isOrientationOf_bqpDigraph {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    (hg : IsBqpGeneric C c) :
    (bqpDigraph C c).IsOrientationOf (bqpHypercubeGraph n) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨Digraph.isOriented_iff_inf_reverse_eq_bot.mp (isOriented_bqpDigraph C c), ?_⟩
  ext u w
  simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj, bqpHypercubeGraph_adj]
  refine ⟨fun h ↦ ?_, fun ⟨i, hw⟩ ↦ ?_⟩
  · rcases h with ⟨i, hw, _⟩ | ⟨i, hu, _⟩
    · exact ⟨i, hw⟩
    · exact ⟨i, by rw [hu, flipCoord_flipCoord_same]⟩
  · rcases lt_trichotomy (bqpLinearForm C c u.1 i) 0 with hneg | h0 | hpos
    · exact Or.inl ⟨i, hw, hneg⟩
    · exact (hg.bqpLinearForm_ne_zero u.2 i h0).elim
    · refine Or.inr ⟨i, by rw [hw, flipCoord_flipCoord_same], ?_⟩
      rw [hw, bqpLinearForm_flipCoord_same]; linarith

/-- For generic `(C, c)`, `bqpDigraph C c` has `n * 2 ^ (n - 1)` directed arcs. -/
theorem arcCount_bqpDigraph {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    (hg : IsBqpGeneric C c) :
    (bqpDigraph C c).arcCount = n * 2 ^ (n - 1) := by
  rw [(isOrientationOf_bqpDigraph hg).arcCount_eq_card_edgeFinset,
    card_edgeFinset_bqpHypercubeGraph]

/-- Unconditional sink characterization: `x` is a sink of `bqpDigraph C c` if and only if
`0 ≤ bqpLinearForm C c x.1 i` for all `i : Fin n`. -/
theorem isSink_bqpDigraph_iff_nonneg {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {x : realVariety (bqpSystem n)} :
    (bqpDigraph C c).IsSink x ↔ ∀ i : Fin n, 0 ≤ bqpLinearForm C c x.1 i := by
  rw [Digraph.isSink_iff]
  refine ⟨fun h i ↦ ?_, fun h w ⟨i, _, hneg⟩ ↦ not_lt_of_ge (h i) hneg⟩
  by_contra hlt; rw [not_le] at hlt
  exact h ⟨flipCoord x.1 i, flipCoord_mem_realVariety_bqpSystem x.2 i⟩ ⟨i, rfl, hlt⟩

/-- For generic `(C, c)`, `x` is a sink of `bqpDigraph C c` if and only if `(C, c) ∈ bqpCone n x.1`.
-/
theorem isSink_bqpDigraph_iff {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    (hg : IsBqpGeneric C c) {x : realVariety (bqpSystem n)} :
    (bqpDigraph C c).IsSink x ↔ (C, c) ∈ bqpCone n x.1 := by
  rw [isSink_bqpDigraph_iff_nonneg, ← bqpFirstNegIndex_eq_none_iff_nonneg,
    bqpFirstNegIndex_eq_none_iff hg x.2]

end BipartiteDigraph

/-! ### 3. Two-variable directed-graph example (`n = 2`) -/

section FinTwoExample

private lemma filter_ne_zero_finTwo : (Finset.univ.filter (· ≠ (0 : Fin 2))) = {1} := by decide
private lemma filter_ne_one_finTwo : (Finset.univ.filter (· ≠ (1 : Fin 2))) = {0} := by decide

/-- General `n = 2` edge linear expression at `(1, 1)` in coordinate `0`:
`bqpLinearForm C c ![1, 1] 0 = -c 0 - C.toMatrix 0 1`. -/
theorem bqpLinearForm_finTwo_one_one_zero (C : Matrix.SymmFrobenius (Fin 2)) (c : Fin 2 → ℝ) :
    bqpLinearForm C c ![1, 1] 0 = -c 0 - C.toMatrix 0 1 := by
  rw [bqpLinearForm_apply, filter_ne_zero_finTwo, Finset.sum_singleton, C.toMatrix_apply_comm 1 0]
  norm_num; ring

/-- General `n = 2` edge linear expression at `(1, 1)` in coordinate `1`:
`bqpLinearForm C c ![1, 1] 1 = -c 1 - C.toMatrix 0 1`. -/
theorem bqpLinearForm_finTwo_one_one_one (C : Matrix.SymmFrobenius (Fin 2)) (c : Fin 2 → ℝ) :
    bqpLinearForm C c ![1, 1] 1 = -c 1 - C.toMatrix 0 1 := by
  rw [bqpLinearForm_apply, filter_ne_one_finTwo, Finset.sum_singleton]; norm_num; ring

/-- General `n = 2` edge linear expression at `(-1, -1)` in coordinate `0`:
`bqpLinearForm C c ![-1, -1] 0 = c 0 - C.toMatrix 0 1`. -/
theorem bqpLinearForm_finTwo_negOne_negOne_zero (C : Matrix.SymmFrobenius (Fin 2))
    (c : Fin 2 → ℝ) : bqpLinearForm C c ![-1, -1] 0 = c 0 - C.toMatrix 0 1 := by
  rw [bqpLinearForm_apply, filter_ne_zero_finTwo, Finset.sum_singleton, C.toMatrix_apply_comm 1 0]
  norm_num; ring

/-- General `n = 2` edge linear expression at `(-1, -1)` in coordinate `1`:
`bqpLinearForm C c ![-1, -1] 1 = c 1 - C.toMatrix 0 1`. -/
theorem bqpLinearForm_finTwo_negOne_negOne_one (C : Matrix.SymmFrobenius (Fin 2)) (c : Fin 2 → ℝ) :
    bqpLinearForm C c ![-1, -1] 1 = c 1 - C.toMatrix 0 1 := by
  rw [bqpLinearForm_apply, filter_ne_one_finTwo, Finset.sum_singleton]; norm_num; ring

private def ex45CMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 3

private lemma isSymm_ex45CMat : ex45CMat.IsSymm := by ext i j; simp [ex45CMat, eq_comm]

/-- Symmetric $2 \times 2$ objective matrix with zero diagonal and off-diagonal entry $c_{12} = 3$.
-/
noncomputable def ex45C : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm ex45CMat isSymm_ex45CMat

/-- Linear objective vector $(5, -1) \in \mathbb{R}^2$. -/
def ex45c : Fin 2 → ℝ := ![5, -1]

/-- Entry evaluation of `ex45C.toMatrix`. -/
@[simp] lemma ex45C_apply (i j : Fin 2) : ex45C.toMatrix i j = if i = j then 0 else 3 := by
  simp [ex45C, ex45CMat]

/-- Vertex `(1, 1)` of `realVariety (bqpSystem 2)`. -/
def ex45v11 : realVariety (bqpSystem 2) :=
  ⟨![1, 1], mem_realVariety_bqpSystem_iff.mpr fun i ↦ by fin_cases i <;> simp⟩

/-- Vertex `(-1, 1)` of `realVariety (bqpSystem 2)`. -/
def ex45vm11 : realVariety (bqpSystem 2) :=
  ⟨![-1, 1], mem_realVariety_bqpSystem_iff.mpr fun i ↦ by fin_cases i <;> simp⟩

/-- Vertex `(1, -1)` of `realVariety (bqpSystem 2)`. -/
def ex45v1m1 : realVariety (bqpSystem 2) :=
  ⟨![1, -1], mem_realVariety_bqpSystem_iff.mpr fun i ↦ by fin_cases i <;> simp⟩

/-- Vertex `(-1, -1)` of `realVariety (bqpSystem 2)`. -/
def ex45vm1m1 : realVariety (bqpSystem 2) :=
  ⟨![-1, -1], mem_realVariety_bqpSystem_iff.mpr fun i ↦ by fin_cases i <;> simp⟩

/-- Numerical edge linear-form values `-8, -2, 2, -4` for `(ex45C, ex45c)`. -/
theorem ex45_edge_values :
    bqpLinearForm ex45C ex45c ![1, 1] 0 = -8 ∧ bqpLinearForm ex45C ex45c ![1, 1] 1 = -2 ∧
      bqpLinearForm ex45C ex45c ![-1, -1] 0 = 2 ∧ bqpLinearForm ex45C ex45c ![-1, -1] 1 = -4 := by
  rw [bqpLinearForm_finTwo_one_one_zero, bqpLinearForm_finTwo_one_one_one,
    bqpLinearForm_finTwo_negOne_negOne_zero, bqpLinearForm_finTwo_negOne_negOne_one]
  norm_num [ex45c]

/-- The concrete two-variable objective `(ex45C, ex45c)` is generic (`IsBqpGeneric`). -/
theorem isBqpGeneric_ex45 : IsBqpGeneric ex45C ex45c := by
  have hval : ∀ z : Fin 2 → ℝ,
      qcqpObj ex45C ex45c z = 6 * z 0 * z 1 + 10 * z 0 - 2 * z 1 := fun z ↦ by
    rw [qcqpObj_def]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ex45C_apply, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, ex45c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  rw [isBqpGeneric_def]; intro x hx y hy hxy heq; rw [hval x, hval y] at heq
  rcases mem_realVariety_bqpSystem_iff.mp hx 0 with hx0 | hx0 <;>
    rcases mem_realVariety_bqpSystem_iff.mp hx 1 with hx1 | hx1 <;>
    rcases mem_realVariety_bqpSystem_iff.mp hy 0 with hy0 | hy0 <;>
    rcases mem_realVariety_bqpSystem_iff.mp hy 1 with hy1 | hy1
  all_goals solve
    | (apply hxy; ext i; fin_cases i <;> simp [hx0, hx1, hy0, hy1])
    | (rw [hx0, hx1, hy0, hy1] at heq; norm_num at heq)

/-- The four directed arcs of `bqpDigraph ex45C ex45c`: `(1,1) → (-1,1)`, `(1,1) → (1,-1)`,
`(1,-1) → (-1,-1)`, and `(-1,-1) → (-1,1)`. -/
theorem ex45_arcs :
    (bqpDigraph ex45C ex45c).Adj ex45v11 ex45vm11 ∧
      (bqpDigraph ex45C ex45c).Adj ex45v11 ex45v1m1 ∧
      (bqpDigraph ex45C ex45c).Adj ex45v1m1 ex45vm1m1 ∧
      (bqpDigraph ex45C ex45c).Adj ex45vm1m1 ex45vm11 := by
  obtain ⟨h1, h2, h3, h4⟩ := ex45_edge_values
  have hf1 : ex45vm11.1 = flipCoord ex45v11.1 0 := by
    ext i; fin_cases i <;> simp [ex45vm11, ex45v11]
  have hf2 : ex45v1m1.1 = flipCoord ex45v11.1 1 := by
    ext i; fin_cases i <;> simp [ex45v1m1, ex45v11]
  have hf3 : ex45v1m1.1 = flipCoord ex45vm1m1.1 0 := by
    ext i; fin_cases i <;> simp [ex45v1m1, ex45vm1m1]
  have hf4 : ex45vm11.1 = flipCoord ex45vm1m1.1 1 := by
    ext i; fin_cases i <;> simp [ex45vm11, ex45vm1m1]
  refine ⟨⟨0, hf1, ?_⟩, ⟨1, hf2, ?_⟩, ?_, ⟨1, hf4, ?_⟩⟩
  · change bqpLinearForm ex45C ex45c ![1, 1] 0 < 0; linarith
  · change bqpLinearForm ex45C ex45c ![1, 1] 1 < 0; linarith
  · refine ⟨0, by rw [hf3, flipCoord_flipCoord_same], ?_⟩
    rw [hf3, bqpLinearForm_flipCoord_same]
    change -bqpLinearForm ex45C ex45c ![-1, -1] 0 < 0; linarith
  · change bqpLinearForm ex45C ex45c ![-1, -1] 1 < 0; linarith

/-- `ex45vm11` (`![-1, 1]`) is the unique sink of `bqpDigraph ex45C ex45c`. -/
theorem ex45_unique_isSink :
    ∀ v : realVariety (bqpSystem 2), (bqpDigraph ex45C ex45c).IsSink v ↔ v = ex45vm11 := by
  obtain ⟨ha1, _, ha3, ha4⟩ := ex45_arcs
  have hcone : (ex45C, ex45c) ∈ bqpCone 2 ex45vm11.1 := by
    rw [mem_bqpCone_iff]; intro j; fin_cases j
    · change 0 < bqpLinearForm ex45C ex45c ![-1, 1] 0
      rw [bqpLinearForm_apply, filter_ne_zero_finTwo, Finset.sum_singleton]
      norm_num [ex45c]
    · change 0 < bqpLinearForm ex45C ex45c ![-1, 1] 1
      rw [bqpLinearForm_apply, filter_ne_one_finTwo, Finset.sum_singleton]
      norm_num [ex45c]
  intro v
  refine ⟨fun hs ↦ ?_, fun hv ↦ hv ▸ (isSink_bqpDigraph_iff isBqpGeneric_ex45).mpr hcone⟩
  rcases mem_realVariety_bqpSystem_iff.mp v.2 0 with hv0 | hv0 <;>
    rcases mem_realVariety_bqpSystem_iff.mp v.2 1 with hv1 | hv1
  · have hv_eq : v = ex45v11 := Subtype.ext <| by ext i; fin_cases i <;> simp [hv0, hv1, ex45v11]
    exact (hs ex45vm11 (hv_eq ▸ ha1)).elim
  · have hv_eq : v = ex45v1m1 := Subtype.ext <| by ext i; fin_cases i <;> simp [hv0, hv1, ex45v1m1]
    exact (hs ex45vm1m1 (hv_eq ▸ ha3)).elim
  · exact Subtype.ext <| by ext i; fin_cases i <;> simp [hv0, hv1, ex45vm11]
  · have hv_eq : v = ex45vm1m1 :=
      Subtype.ext <| by ext i; fin_cases i <;> simp [hv0, hv1, ex45vm1m1]
    exact (hs ex45vm11 (hv_eq ▸ ha4)).elim

/-- Deduction that `![-1, 1]` is the unique global minimizer of `qcqpObj ex45C ex45c` on
`realVariety (bqpSystem 2)` from unique sinkhood and `mem_bqpCone_of_isUniqueGlobalMin`. -/
theorem ex45_unique_globalMin :
    (![-1, 1] : Fin 2 → ℝ) ∈ realVariety (bqpSystem 2) ∧
      ∀ y ∈ realVariety (bqpSystem 2), y ≠ ![-1, 1] →
        qcqpObj ex45C ex45c ![-1, 1] < qcqpObj ex45C ex45c y := by
  obtain ⟨xStar, ⟨hxStar, hmin⟩, _⟩ := existsUnique_globalMin_of_isBqpGeneric isBqpGeneric_ex45
  have hsink : (bqpDigraph ex45C ex45c).IsSink ⟨xStar, hxStar⟩ :=
    (isSink_bqpDigraph_iff isBqpGeneric_ex45).mpr (mem_bqpCone_of_isUniqueGlobalMin hxStar hmin)
  have hx_eq : xStar = ![-1, 1] := congrArg Subtype.val ((ex45_unique_isSink _).mp hsink)
  subst hx_eq; exact ⟨hxStar, hmin⟩

end FinTwoExample

/-! ### 4. Move-sequence inequality and alternating cycle-sum cancellation -/

section MoveSequenceAndTermination

/-- Binary vector obtained from `x₀` by sequentially flipping the coordinates in `seq`. -/
def flipSeqState {n : ℕ} (x₀ : Fin n → ℝ) (seq : List (Fin n)) : Fin n → ℝ :=
  seq.foldl flipCoord x₀

/-- Number of times coordinate `i` appears in the move sequence `seq`. -/
def flipCount {n : ℕ} (seq : List (Fin n)) (i : Fin n) : ℕ :=
  seq.count i

/-- Empty move sequence leaves `x₀` unchanged. -/
@[simp] lemma flipSeqState_nil {n : ℕ} (x₀ : Fin n → ℝ) : flipSeqState x₀ [] = x₀ := by rfl

/-- Prepending a coordinate flip `j :: seq` applies `flipCoord x₀ j` first. -/
@[simp] lemma flipSeqState_cons {n : ℕ} (x₀ : Fin n → ℝ) (j : Fin n) (seq : List (Fin n)) :
    flipSeqState x₀ (j :: seq) = flipSeqState (flipCoord x₀ j) seq := by rfl

/-- Move concatenation composes `flipSeqState`. -/
lemma flipSeqState_append {n : ℕ} (x₀ : Fin n → ℝ) (s₁ s₂ : List (Fin n)) :
    flipSeqState x₀ (s₁ ++ s₂) = flipSeqState (flipSeqState x₀ s₁) s₂ := List.foldl_append

/-- Appending a single move `[j]` flips coordinate `j` of `flipSeqState x₀ seq`. -/
@[simp] lemma flipSeqState_concat {n : ℕ} (x₀ : Fin n → ℝ) (seq : List (Fin n)) (j : Fin n) :
    flipSeqState x₀ (seq ++ [j]) = flipCoord (flipSeqState x₀ seq) j := by
  rw [flipSeqState_append]; rfl

/-- Starting from `x₀ ∈ realVariety (bqpSystem n)`, `flipSeqState x₀ seq` remains in
`realVariety (bqpSystem n)` for any move list `seq`. -/
lemma flipSeqState_mem_realVariety {n : ℕ} {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ realVariety (bqpSystem n)) (seq : List (Fin n)) :
    flipSeqState x₀ seq ∈ realVariety (bqpSystem n) := by
  induction seq generalizing x₀ with
  | nil => exact hx₀
  | cons j rest ih => exact ih (flipCoord_mem_realVariety_bqpSystem hx₀ j)

/-- Explicit coordinate formula for `flipSeqState x₀ seq`: entry `i` equals
`(-1) ^ flipCount seq i * x₀ i`. -/
theorem flipSeqState_apply {n : ℕ} (x₀ : Fin n → ℝ) (seq : List (Fin n)) (i : Fin n) :
    flipSeqState x₀ seq i = (-1 : ℝ) ^ flipCount seq i * x₀ i := by
  induction seq generalizing x₀ with
  | nil => simp [flipCount]
  | cons j rest ih =>
    rw [flipSeqState_cons, ih]
    by_cases hij : i = j
    · subst hij; rw [flipCoord_apply_same, show flipCount (i :: rest) i = flipCount rest i + 1 by
        simp [flipCount], pow_succ]; ring
    · rw [flipCoord_apply_ne _ hij, show flipCount (j :: rest) i = flipCount rest i by
        simp [flipCount, Ne.symm hij]]

/-- Starting from `(1, ..., 1)`, entry `i` of `flipSeqState (fun _ ↦ 1) seq` equals
`(-1) ^ flipCount seq i`. -/
theorem flipSeqState_ones_apply {n : ℕ} (seq : List (Fin n)) (i : Fin n) :
    flipSeqState (fun _ ↦ 1) seq i = (-1 : ℝ) ^ flipCount seq i := by
  rw [flipSeqState_apply, mul_one]

/-- Linear inequality expression $(-1)^{s_j} c_j + \sum_{i \ne j} (-1)^{s_i + s_j} C_{ij}$ induced
on `(C, c)` when coordinate `j` is flipped after move sequence `seq` starting from `(1, ..., 1)`.
-/
noncomputable def bqpMoveExpr {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (seq : List (Fin n)) (j : Fin n) : ℝ :=
  (-1 : ℝ) ^ flipCount seq j * c j +
    ∑ i ∈ Finset.univ.filter (· ≠ j),
      (-1 : ℝ) ^ (flipCount seq i + flipCount seq j) * C.toMatrix i j

/-- Definitional formula for `bqpMoveExpr`. -/
lemma bqpMoveExpr_def {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (seq : List (Fin n)) (j : Fin n) :
    bqpMoveExpr C c seq j =
      (-1 : ℝ) ^ flipCount seq j * c j +
        ∑ i ∈ Finset.univ.filter (· ≠ j),
          (-1 : ℝ) ^ (flipCount seq i + flipCount seq j) * C.toMatrix i j := by rfl

/-- `bqpMoveExpr C c seq j` equals `-bqpLinearForm C c (flipSeqState (fun _ ↦ 1) seq) j`. -/
theorem bqpMoveExpr_eq_neg_bqpLinearForm {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (seq : List (Fin n)) (j : Fin n) :
    bqpMoveExpr C c seq j = -bqpLinearForm C c (flipSeqState (fun _ ↦ 1) seq) j := by
  have hmem : flipSeqState (fun _ ↦ 1) seq ∈ realVariety (bqpSystem n) :=
    flipSeqState_mem_realVariety (bqpOnesVertex_val n ▸ (bqpOnesVertex n).2) seq
  rw [bqpLinearForm_apply, realVariety_bqpSystem_one_div hmem j, neg_mul, neg_neg,
    flipSeqState_ones_apply, mul_add, Finset.mul_sum, bqpMoveExpr_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [flipSeqState_ones_apply, pow_add]; ring

/-- Move-sequence inequality starting from `(1, ..., 1)`: flipping coordinate `j` next
(`bqpLinearForm C c (flipSeqState (fun _ ↦ 1) seq) j < 0`) holds if and only if
`0 < (-1) ^ s_j * c j + ∑_{i ≠ j} (-1) ^ (s_i + s_j) * C_{ij}`. -/
theorem bqpLinearForm_flipSeqState_ones_neg_iff {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) (seq : List (Fin n)) (j : Fin n) :
    bqpLinearForm C c (flipSeqState (fun _ ↦ 1) seq) j < 0 ↔
      0 < (-1 : ℝ) ^ flipCount seq j * c j +
        ∑ i ∈ Finset.univ.filter (· ≠ j),
          (-1 : ℝ) ^ (flipCount seq i + flipCount seq j) * C.toMatrix i j := by
  rw [← bqpMoveExpr_def, bqpMoveExpr_eq_neg_bqpLinearForm, neg_pos]

/-- If `flipSeqState x₀ moves = x₀` for `x₀ ∈ realVariety (bqpSystem n)`, then every coordinate
appears an even number of times in `moves`. -/
theorem even_flipCount_of_flipSeqState_eq {n : ℕ} {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ realVariety (bqpSystem n)) {moves : List (Fin n)}
    (hcycle : flipSeqState x₀ moves = x₀) (i : Fin n) : Even (flipCount moves i) := by
  have hi := congrFun hcycle i; rw [flipSeqState_apply] at hi
  have hpow : (-1 : ℝ) ^ flipCount moves i = 1 :=
    mul_right_cancel₀ (realVariety_bqpSystem_ne_zero hx₀ i) (hi.trans (one_mul (x₀ i)).symm)
  by_contra hnot; rw [Nat.not_even_iff_odd] at hnot
  rw [Odd.neg_one_pow hnot] at hpow; norm_num at hpow

private lemma alternating_countP_sum {α : Type*} (p : α → Bool) (moves : List α) :
    (∑ t : Fin moves.length,
      if p moves[t] then (-1 : ℝ) ^ (moves.take (t : ℕ)).countP p else 0) =
      if Even (moves.countP p) then 0 else 1 := by
  induction moves using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    have hlen : (l ++ [a]).length = l.length + 1 := by simp
    have hcongr :
        (∑ t : Fin (l ++ [a]).length,
          if p (l ++ [a])[t] then (-1 : ℝ) ^ ((l ++ [a]).take (t : ℕ)).countP p else 0) =
        ∑ t : Fin (l.length + 1),
          if p (l ++ [a])[t.cast hlen.symm] then
            (-1 : ℝ) ^ ((l ++ [a]).take (t : ℕ)).countP p else 0 :=
      Fintype.sum_equiv (finCongr hlen) _ _ fun _ ↦ rfl
    rw [hcongr, Fin.sum_univ_castSucc]
    have hinit :
        (∑ s : Fin l.length,
          if p (l ++ [a])[(Fin.castSucc s).cast hlen.symm] then
            (-1 : ℝ) ^ ((l ++ [a]).take ((Fin.castSucc s : Fin (l.length + 1)) : ℕ)).countP p
          else 0) =
        ∑ s : Fin l.length, if p l[s] then (-1 : ℝ) ^ (l.take (s : ℕ)).countP p else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hget : (l ++ [a])[(Fin.castSucc s).cast hlen.symm] = l[s] :=
        List.getElem_append_left s.isLt
      have htake : (l ++ [a]).take (s : ℕ) = l.take (s : ℕ) :=
        List.take_append_of_le_length s.isLt.le
      simp [Fin.val_castSucc, hget, htake]
    have hlast_get : (l ++ [a])[(Fin.last l.length).cast hlen.symm] = a := by
      change (l ++ [a])[l.length] = a; simp
    have hlast_take : (l ++ [a]).take l.length = l := List.take_left
    rw [hinit, ih]
    simp only [Fin.val_last, hlast_get, hlast_take, List.countP_append, List.countP_cons,
      List.countP_nil]
    cases hpa : p a
    · simp
    · simp only [↓reduceIte]
      rcases Nat.even_or_odd (l.countP p) with he | ho
      · have hnot : ¬ Even (l.countP p + 1) := by rw [Nat.even_add_one]; exact fun h ↦ h he
        simp [he, hnot, Even.neg_one_pow he]
      · have hev : Even (l.countP p + 1) := by
          rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr ho
        have hnot : ¬ Even (l.countP p) := Nat.not_even_iff_odd.mpr ho
        simp [hnot, hev, Odd.neg_one_pow ho]

private lemma countP_eq_count {α : Type*} [DecidableEq α] (j : α) (l : List α) :
    l.countP (fun m ↦ decide (m = j)) = l.count j := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.countP_cons, List.count_cons, ih]
    by_cases haj : a = j <;> simp [haj]

private lemma countP_eq_or_of_ne {α : Type*} [DecidableEq α] {i j : α} (hij : i ≠ j)
    (l : List α) : l.countP (fun m ↦ decide (m = i ∨ m = j)) = l.count i + l.count j := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.countP_cons, List.count_cons, ih]
    by_cases hai : a = i
    · subst hai; simp [hij]; omega
    · by_cases haj : a = j
      · subst haj; simp [Ne.symm hij]; omega
      · simp [hai, haj]

/-- **Alternating-sign cycle-sum cancellation**: for any starting vertex
`x₀ ∈ realVariety (bqpSystem n)` and any closed move sequence `moves` returning to `x₀`
(`flipSeqState x₀ moves = x₀`), the sum of `-bqpLinearForm` along the steps of `moves` is `0`. -/
theorem sum_neg_bqpLinearForm_cycle_eq_zero {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ realVariety (bqpSystem n))
    {moves : List (Fin n)} (hcycle : flipSeqState x₀ moves = x₀) :
    (∑ t : Fin moves.length,
      -bqpLinearForm C c (flipSeqState x₀ (moves.take (t : ℕ))) moves[t]) = 0 := by
  have heven : ∀ i : Fin n, Even (moves.count i) := even_flipCount_of_flipSeqState_eq hx₀ hcycle
  have hstep : ∀ t : Fin moves.length,
      -bqpLinearForm C c (flipSeqState x₀ (moves.take (t : ℕ))) moves[t] =
        (∑ j : Fin n,
          if moves[t] = j then (x₀ j * c j) * (-1 : ℝ) ^ (moves.take (t : ℕ)).count j else 0) +
        (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ moves[t] = j then
            (x₀ i * x₀ j * C.toMatrix i j) *
              (-1 : ℝ) ^ ((moves.take (t : ℕ)).count i + (moves.take (t : ℕ)).count j)
          else 0) := fun t ↦ by
    let pref := moves.take (t : ℕ); let m := moves[t]
    have hmem := flipSeqState_mem_realVariety hx₀ pref
    rw [bqpLinearForm_apply, realVariety_bqpSystem_one_div hmem m, neg_mul, neg_neg,
      flipSeqState_apply, mul_add, Finset.mul_sum]
    have hlin : ((-1 : ℝ) ^ flipCount pref m * x₀ m) * c m =
        ∑ j : Fin n, if m = j then (x₀ j * c j) * (-1 : ℝ) ^ pref.count j else 0 := by
      rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte, flipCount]; ring
      · intro j _ hjm; simp [Ne.symm hjm]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    have hquad :
        (∑ i ∈ Finset.univ.filter (· ≠ m),
          ((-1 : ℝ) ^ flipCount pref m * x₀ m) * (C.toMatrix i m * flipSeqState x₀ pref i)) =
        ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ m = j then
            (x₀ i * x₀ j * C.toMatrix i j) * (-1 : ℝ) ^ (pref.count i + pref.count j)
          else 0 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single m]
      · simp only [and_true]; split_ifs with him
        · rw [flipSeqState_apply, pow_add]; dsimp [flipCount]; ring
        · rfl
      · intro j _ hjm; simp [Ne.symm hjm]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    exact congrArg₂ (· + ·) hlin hquad
  simp_rw [hstep]; rw [Finset.sum_add_distrib]
  have hlin_zero :
      (∑ t : Fin moves.length, ∑ j : Fin n,
        if moves[t] = j then
          (x₀ j * c j) * (-1 : ℝ) ^ (moves.take (t : ℕ)).count j
        else 0) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    let pj : Fin n → Bool := fun m ↦ decide (m = j)
    have hpull :
        (∑ t : Fin moves.length,
          if moves[t] = j then (x₀ j * c j) * (-1 : ℝ) ^ (moves.take (t : ℕ)).count j else 0) =
        (x₀ j * c j) * ∑ t : Fin moves.length,
          if pj moves[t] then (-1 : ℝ) ^ (moves.take (t : ℕ)).countP pj else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [pj, countP_eq_count, decide_eq_true_eq]; split_ifs <;> ring
    rw [hpull, alternating_countP_sum pj moves, countP_eq_count j moves, ite_eq_left (heven j),
      mul_zero]
  have hquad_zero :
      (∑ t : Fin moves.length, ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ moves[t] = j then
          (x₀ i * x₀ j * C.toMatrix i j) *
            (-1 : ℝ) ^ ((moves.take (t : ℕ)).count i + (moves.take (t : ℕ)).count j)
        else 0) = 0 := by
    let Q := ∑ t : Fin moves.length, ∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j ∧ moves[t] = j then
        (x₀ i * x₀ j * C.toMatrix i j) *
          (-1 : ℝ) ^ ((moves.take (t : ℕ)).count i + (moves.take (t : ℕ)).count j)
      else 0
    suffices h2Q : 2 * Q = 0 by linarith
    let pij : Fin n → Fin n → Fin n → Bool := fun i j m ↦ decide (m = i ∨ m = j)
    have hinner : ∀ t : Fin moves.length,
        2 * (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ moves[t] = j then
            (x₀ i * x₀ j * C.toMatrix i j) *
              (-1 : ℝ) ^ ((moves.take (t : ℕ)).count i + (moves.take (t : ℕ)).count j)
          else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then
            (x₀ i * x₀ j * C.toMatrix i j) *
              if pij i j moves[t] then (-1 : ℝ) ^ (moves.take (t : ℕ)).countP (pij i j) else 0
          else 0 := fun t ↦ by
      let m := moves[t]
      let g : Fin n → Fin n → ℝ := fun i j ↦
        if i ≠ j ∧ m = j then
          (x₀ i * x₀ j * C.toMatrix i j) *
            (-1 : ℝ) ^ ((moves.take (t : ℕ)).count i + (moves.take (t : ℕ)).count j)
        else 0
      have hswap : (∑ i : Fin n, ∑ j : Fin n, g i j) = ∑ i : Fin n, ∑ j : Fin n, g j i :=
        Finset.sum_comm
      calc 2 * ∑ i : Fin n, ∑ j : Fin n, g i j
        _ = (∑ i : Fin n, ∑ j : Fin n, g i j) + ∑ i : Fin n, ∑ j : Fin n, g j i := by
            rw [← hswap]; ring
        _ = ∑ i : Fin n, ∑ j : Fin n, (g i j + g j i) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib.symm
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hij : i = j
            · subst hij; simp [g]
            · have hji : j ≠ i := Ne.symm hij
              have hCij : C.toMatrix j i = C.toMatrix i j := C.toMatrix_apply_comm j i
              have hcp := countP_eq_or_of_ne hij (moves.take (t : ℕ))
              dsimp only [g, pij]
              rw [hCij, hcp, ite_eq_left hij]
              by_cases hmi : m = i
              · have hmj : m ≠ j := by rw [hmi]; exact hij
                rw [ite_eq_right (fun h ↦ hmj h.2), ite_eq_left ⟨hji, hmi⟩,
                  ite_eq_left (decide_eq_true (Or.inl hmi)),
                  add_comm ((moves.take (t : ℕ)).count j)]
                ring
              · by_cases hmj : m = j
                · rw [ite_eq_left ⟨hij, hmj⟩, ite_eq_right (fun h ↦ hmi h.2),
                    ite_eq_left (decide_eq_true (Or.inr hmj))]
                  ring
                · have hnot : decide (m = i ∨ m = j) ≠ true := by simp [hmi, hmj]
                  rw [ite_eq_right (fun h ↦ hmj h.2), ite_eq_right (fun h ↦ hmi h.2),
                    ite_eq_right hnot]
                  ring
    have hsym : 2 * Q =
        ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then
            (x₀ i * x₀ j * C.toMatrix i j) *
              ∑ t : Fin moves.length,
                if pij i j moves[t] then (-1 : ℝ) ^ (moves.take (t : ℕ)).countP (pij i j) else 0
          else 0 := by
      calc 2 * Q
        _ = ∑ t : Fin moves.length,
              2 * ∑ i : Fin n, ∑ j : Fin n,
                if i ≠ j ∧ moves[t] = j then
                  (x₀ i * x₀ j * C.toMatrix i j) *
                    (-1 : ℝ) ^ ((moves.take (t : ℕ)).count i + (moves.take (t : ℕ)).count j)
                else 0 := Finset.mul_sum _ _ _
        _ = ∑ t : Fin moves.length, ∑ i : Fin n, ∑ j : Fin n,
              if i ≠ j then
                (x₀ i * x₀ j * C.toMatrix i j) *
                  if pij i j moves[t] then (-1 : ℝ) ^ (moves.take (t : ℕ)).countP (pij i j) else 0
              else 0 := Finset.sum_congr rfl fun t _ ↦ hinner t
        _ = ∑ i : Fin n, ∑ t : Fin moves.length, ∑ j : Fin n,
              if i ≠ j then
                (x₀ i * x₀ j * C.toMatrix i j) *
                  if pij i j moves[t] then (-1 : ℝ) ^ (moves.take (t : ℕ)).countP (pij i j) else 0
              else 0 := Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin moves.length,
              if i ≠ j then
                (x₀ i * x₀ j * C.toMatrix i j) *
                  if pij i j moves[t] then (-1 : ℝ) ^ (moves.take (t : ℕ)).countP (pij i j) else 0
              else 0 := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hij : i = j
              · subst hij; simp
              · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mul_sum]
    rw [hsym]; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij
    · rw [alternating_countP_sum (pij i j) moves, countP_eq_or_of_ne hij moves,
        ite_eq_left ((heven i).add (heven j)), mul_zero]
    · rfl
  rw [hlin_zero, hquad_zero, add_zero]

/-- Cycle-sum cancellation in `bqpMoveExpr` form starting from `(1, ..., 1)`. -/
theorem sum_bqpMoveExpr_cycle_eq_zero {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    {moves : List (Fin n)} (hcycle : flipSeqState (fun _ ↦ 1) moves = fun _ ↦ 1) :
    (∑ t : Fin moves.length, bqpMoveExpr C c (moves.take (t : ℕ)) moves[t]) = 0 := by
  simp_rw [bqpMoveExpr_eq_neg_bqpLinearForm]
  exact sum_neg_bqpLinearForm_cycle_eq_zero C c (bqpOnesVertex_val n ▸ (bqpOnesVertex n).2) hcycle

private lemma exists_moves_of_transGen_bqpDigraph {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {c : Fin n → ℝ} {u w : realVariety (bqpSystem n)}
    (htr : Relation.TransGen (bqpDigraph C c).Adj u w) :
    ∃ moves : List (Fin n), 0 < moves.length ∧ flipSeqState u.1 moves = w.1 ∧
      ∀ t : Fin moves.length,
        bqpLinearForm C c (flipSeqState u.1 (moves.take (t : ℕ))) moves[t] < 0 := by
  induction htr with
  | @single x hadj =>
    obtain ⟨i, hx, hneg⟩ := hadj
    refine ⟨[i], by simp, hx.symm, fun t ↦ ?_⟩; fin_cases t; simpa using hneg
  | @tail x y _ hadj ih =>
    obtain ⟨moves₁, _, hstate₁, hneg₁⟩ := ih; obtain ⟨j, hy, hneg_j⟩ := hadj
    refine ⟨moves₁ ++ [j], by simp, by rw [flipSeqState_concat, hstate₁, hy], fun t ↦ ?_⟩
    have hlt_or_eq : (t : ℕ) < moves₁.length ∨ (t : ℕ) = moves₁.length := by
      have ht := t.isLt; simp at ht; omega
    rcases hlt_or_eq with hlt | heq
    · rw [List.take_append_of_le_length hlt.le,
        show (moves₁ ++ [j])[t] = moves₁[t.1] from List.getElem_append_left hlt]
      exact hneg₁ ⟨t.1, hlt⟩
    · have htake : (moves₁ ++ [j]).take (t : ℕ) = moves₁ := by rw [heq]; exact List.take_left
      have hget : (moves₁ ++ [j])[t] = j := by change (moves₁ ++ [j])[t.1] = j; simp [heq]
      rw [htake, hget, hstate₁]; exact hneg_j

/-- **Universal acyclicity of `bqpDigraph`**: for every `(C, c)` (without genericness assumptions),
the directed descent graph `bqpDigraph C c` is acyclic (`Digraph.IsAcyclic`). -/
theorem isAcyclic_bqpDigraph {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    (bqpDigraph C c).IsAcyclic := by
  intro v hvv
  obtain ⟨moves, hpos, hcycle, hneg⟩ := exists_moves_of_transGen_bqpDigraph hvv
  have hsum_zero := sum_neg_bqpLinearForm_cycle_eq_zero C c v.2 hcycle
  have hsum_pos : 0 < ∑ t : Fin moves.length,
      -bqpLinearForm C c (flipSeqState v.1 (moves.take (t : ℕ))) moves[t] :=
    Finset.sum_pos (fun t _ ↦ neg_pos.mpr (hneg t)) ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  exact lt_irrefl (0 : ℝ) (hsum_pos.trans_eq hsum_zero)

/-- Every `bqpDigraph C c` admits a topological numbering `realVariety (bqpSystem n) ≃ Fin (2 ^ n)`
along which every directed arc strictly increases. -/
theorem exists_topologicalSort_bqpDigraph {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) :
    ∃ σ : realVariety (bqpSystem n) ≃ Fin (2 ^ n),
      ∀ ⦃u w : realVariety (bqpSystem n)⦄, (bqpDigraph C c).Adj u w → σ u < σ w := by
  obtain ⟨σ₀, hσ₀⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp (isAcyclic_bqpDigraph C c)
  let e : Fin (Fintype.card (realVariety (bqpSystem n))) ≃o Fin (2 ^ n) :=
    Fin.castOrderIso (card_realVariety_bqpSystem n)
  exact ⟨σ₀.trans e.toEquiv, fun _ _ hadj ↦ e.strictMono (hσ₀ hadj)⟩

/-- Every `bqpDigraph C c` possesses at least one sink vertex in `realVariety (bqpSystem n)`. -/
theorem exists_isSink_bqpDigraph {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    ∃ v : realVariety (bqpSystem n), (bqpDigraph C c).IsSink v := by
  have : Nonempty (realVariety (bqpSystem n)) := ⟨bqpOnesVertex n⟩
  exact (isAcyclic_bqpDigraph C c).exists_isSink

/-- For every generic objective `(C, c)`, there exists `x ∈ realVariety (bqpSystem n)` such that
`(C, c) ∈ bqpCone n x`. -/
theorem exists_mem_bqpCone_of_isBqpGeneric {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {c : Fin n → ℝ} (hg : IsBqpGeneric C c) :
    ∃ x ∈ realVariety (bqpSystem n), (C, c) ∈ bqpCone n x := by
  obtain ⟨v, hv⟩ := exists_isSink_bqpDigraph C c
  exact ⟨v.1, v.2, (isSink_bqpDigraph_iff hg).mp hv⟩

/-- Along any prefix of steps `0, ..., m` before `bqpFirstNegIndex` returns `none`, each consecutive
pair of iterates forms an arc in `bqpDigraph C c`. -/
lemma bqpDigraph_adj_bqpAlgIter_succ {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ realVariety (bqpSystem n)) {k : ℕ}
    (hsome : (bqpFirstNegIndex C c (bqpAlgIter C c x₀ k)).isSome) :
    (bqpDigraph C c).Adj
      ⟨bqpAlgIter C c x₀ k, bqpAlgIter_mem_realVariety hx₀ k⟩
      ⟨bqpAlgIter C c x₀ (k + 1), bqpAlgIter_mem_realVariety hx₀ (k + 1)⟩ := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨i, bqpAlgIter_succ_of_eq_some hi, (bqpFirstNegIndex_eq_some_iff.mp hi).1⟩

/-- Before termination (`∀ k < m, (bqpFirstNegIndex C c (bqpAlgIter C c x₀ k)).isSome`), the
visited vertices `bqpAlgIter C c x₀ 0, ..., bqpAlgIter C c x₀ m` are pairwise distinct, and
`m ≤ 2 ^ n - 1`. -/
theorem bqpAlgIter_injective_before_termination {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {c : Fin n → ℝ} {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ realVariety (bqpSystem n)) {m : ℕ}
    (hact : ∀ k < m, (bqpFirstNegIndex C c (bqpAlgIter C c x₀ k)).isSome) :
    m ≤ 2 ^ n - 1 ∧
      ∀ ⦃i j : ℕ⦄, i ≤ m → j ≤ m → bqpAlgIter C c x₀ i = bqpAlgIter C c x₀ j → i = j := by
  obtain ⟨σ, hσ⟩ := exists_topologicalSort_bqpDigraph C c
  let v : ℕ → realVariety (bqpSystem n) := fun k ↦
    ⟨bqpAlgIter C c x₀ k, bqpAlgIter_mem_realVariety hx₀ k⟩
  have hmono : ∀ ⦃a b : ℕ⦄, a < b → b ≤ m → σ (v a) < σ (v b) := by
    intro a b hab hbm
    induction b, hab using Nat.le_induction with
    | base => exact hσ (bqpDigraph_adj_bqpAlgIter_succ hx₀ (hact a (Nat.lt_of_succ_le hbm)))
    | succ t _ ih =>
      exact (ih (Nat.le_of_succ_le hbm)).trans
        (hσ (bqpDigraph_adj_bqpAlgIter_succ hx₀ (hact t (Nat.lt_of_succ_le hbm))))
  have hbound : ∀ k ≤ m, k ≤ (σ (v k) : ℕ) := by
    intro k hkm
    induction k with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hlt : (σ (v t) : ℕ) < (σ (v (t + 1)) : ℕ) := hmono (Nat.lt_succ_self t) hkm
      have hprev := ih (Nat.le_of_succ_le hkm); omega
  have hm_lt : m < 2 ^ n := Nat.lt_of_le_of_lt (hbound m (le_refl m)) (σ (v m)).isLt
  refine ⟨by omega, fun i j hi hj heq ↦ ?_⟩
  have hv_eq : v i = v j := Subtype.ext heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd (hv_eq ▸ hmono hij hj) (lt_irrefl _)
  · rfl
  · exact absurd (hv_eq ▸ hmono hji hi) (lt_irrefl _)

/-- Unconditional stationary termination in at most `2 ^ n - 1` steps from any
`x₀ ∈ realVariety (bqpSystem n)`. -/
theorem exists_le_two_pow_sub_one_bqpFirstNegIndex_eq_none {n : ℕ}
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ realVariety (bqpSystem n)) :
    ∃ k ≤ 2 ^ n - 1, bqpFirstNegIndex C c (bqpAlgIter C c x₀ k) = none := by
  by_contra hnot; push Not at hnot
  have hact : ∀ k < 2 ^ n, (bqpFirstNegIndex C c (bqpAlgIter C c x₀ k)).isSome := fun k hk ↦
    Option.ne_none_iff_isSome.mp (hnot k (by omega))
  have hbd := (bqpAlgIter_injective_before_termination hx₀ hact).1
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  omega

/-- For generic `(C, c)` and any initial `x₀ ∈ realVariety (bqpSystem n)`, the cone-search
procedure terminates in at most `2 ^ n - 1` steps at a vertex in `bqpCone n`. -/
theorem bqpAlgIter_terminates_le_two_pow_sub_one {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {c : Fin n → ℝ} (hg : IsBqpGeneric C c) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ realVariety (bqpSystem n)) :
    ∃ k ≤ 2 ^ n - 1,
      bqpFirstNegIndex C c (bqpAlgIter C c x₀ k) = none ∧
        (C, c) ∈ bqpCone n (bqpAlgIter C c x₀ k) := by
  obtain ⟨k, hk, hnone⟩ := exists_le_two_pow_sub_one_bqpFirstNegIndex_eq_none C c hx₀
  exact ⟨k, hk, hnone,
    (bqpFirstNegIndex_eq_none_iff hg (bqpAlgIter_mem_realVariety hx₀ k)).mp hnone⟩

/-- Terminal binary vector returned by the cone-search procedure from `x₀`. -/
noncomputable def bqpAlgOutput {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x₀ : Fin n → ℝ) : Fin n → ℝ :=
  bqpAlgIter C c x₀ (2 ^ n - 1)

/-- Definitional formula for `bqpAlgOutput`. -/
lemma bqpAlgOutput_def {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x₀ : Fin n → ℝ) :
    bqpAlgOutput C c x₀ = bqpAlgIter C c x₀ (2 ^ n - 1) := by rfl

/-- Number of coordinate-flip iterations executed by the cone-search procedure from `x₀` before
reaching a stationary vertex. -/
noncomputable def bqpAlgSteps {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x₀ : Fin n → ℝ) : ℕ := by
  classical
  exact ((Finset.range (2 ^ n)).filter fun k ↦
    (bqpFirstNegIndex C c (bqpAlgIter C c x₀ k)).isSome).card

/-- `bqpAlgOutput C c x₀` belongs to `realVariety (bqpSystem n)` whenever `x₀` does. -/
theorem bqpAlgOutput_mem_realVariety {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ realVariety (bqpSystem n)) :
    bqpAlgOutput C c x₀ ∈ realVariety (bqpSystem n) :=
  bqpAlgIter_mem_realVariety hx₀ (2 ^ n - 1)

/-- Exact characterization of `bqpAlgSteps C c x₀`: it is the unique step index `k` at which all
preceding steps `j < k` have `isSome` and step `k` has `bqpFirstNegIndex = none`. -/
theorem bqpAlgSteps_eq_iff {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ realVariety (bqpSystem n)) {k : ℕ} :
    bqpAlgSteps C c x₀ = k ↔
      (∀ j < k, (bqpFirstNegIndex C c (bqpAlgIter C c x₀ j)).isSome) ∧
        bqpFirstNegIndex C c (bqpAlgIter C c x₀ k) = none := by
  classical
  have hex : ∃ m, bqpFirstNegIndex C c (bqpAlgIter C c x₀ m) = none := by
    obtain ⟨m, _, hm⟩ := exists_le_two_pow_sub_one_bqpFirstNegIndex_eq_none C c hx₀; exact ⟨m, hm⟩
  let m₀ := Nat.find hex
  have hm₀_none : bqpFirstNegIndex C c (bqpAlgIter C c x₀ m₀) = none := Nat.find_spec hex
  have hm₀_min : ∀ j < m₀, (bqpFirstNegIndex C c (bqpAlgIter C c x₀ j)).isSome := fun j hj ↦
    Option.ne_none_iff_isSome.mp (Nat.find_min hex hj)
  have hm₀_le : m₀ ≤ 2 ^ n - 1 := (bqpAlgIter_injective_before_termination hx₀ hm₀_min).1
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hfilter : ((Finset.range (2 ^ n)).filter fun j ↦
      (bqpFirstNegIndex C c (bqpAlgIter C c x₀ j)).isSome) = Finset.range m₀ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, hsome⟩ ↦ ?_, fun hj ↦ ⟨by omega, hm₀_min j hj⟩⟩
    by_contra hge; rw [not_lt] at hge
    rw [bqpAlgIter_eq_of_eq_none hm₀_none hge, hm₀_none] at hsome; simp at hsome
  have hsteps_eq : bqpAlgSteps C c x₀ = m₀ := by
    dsimp [bqpAlgSteps]; rw [hfilter, Finset.card_range]
  rw [hsteps_eq]
  refine ⟨fun hk ↦ hk ▸ ⟨hm₀_min, hm₀_none⟩, fun ⟨hk_min, hk_none⟩ ↦ ?_⟩
  rcases lt_trichotomy m₀ k with hlt | rfl | hgt
  · have hs := hk_min m₀ hlt; rw [hm₀_none] at hs; simp at hs
  · rfl
  · have hs := hm₀_min k hgt; rw [hk_none] at hs; simp at hs

/-- Specification of `bqpAlgSteps`: all steps `j < bqpAlgSteps C c x₀` are active, and step
`bqpAlgSteps C c x₀` is stationary (`= none`). -/
theorem bqpAlgSteps_spec {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ realVariety (bqpSystem n)) :
    (∀ j < bqpAlgSteps C c x₀, (bqpFirstNegIndex C c (bqpAlgIter C c x₀ j)).isSome) ∧
      bqpFirstNegIndex C c (bqpAlgIter C c x₀ (bqpAlgSteps C c x₀)) = none :=
  (bqpAlgSteps_eq_iff hx₀).mp rfl

/-- For any `x₀ ∈ realVariety (bqpSystem n)`, `bqpAlgSteps C c x₀ ≤ 2 ^ n - 1`. -/
theorem bqpAlgSteps_le_two_pow_sub_one {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ realVariety (bqpSystem n)) :
    bqpAlgSteps C c x₀ ≤ 2 ^ n - 1 :=
  (bqpAlgIter_injective_before_termination hx₀ (bqpAlgSteps_spec hx₀).1).1

/-- `bqpAlgOutput C c x₀` coincides with the iterate at step `bqpAlgSteps C c x₀`. -/
theorem bqpAlgOutput_eq_bqpAlgIter_steps {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ realVariety (bqpSystem n)) :
    bqpAlgOutput C c x₀ = bqpAlgIter C c x₀ (bqpAlgSteps C c x₀) :=
  bqpAlgIter_eq_of_eq_none (bqpAlgSteps_spec hx₀).2 (bqpAlgSteps_le_two_pow_sub_one C c hx₀)

/-- For generic `(C, c)` and `x₀ ∈ realVariety (bqpSystem n)`, `(C, c)` lies in the polyhedral cone
`bqpCone n (bqpAlgOutput C c x₀)`. -/
theorem mem_bqpCone_bqpAlgOutput {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    (hg : IsBqpGeneric C c) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ realVariety (bqpSystem n)) :
    (C, c) ∈ bqpCone n (bqpAlgOutput C c x₀) := by
  rw [bqpAlgOutput_eq_bqpAlgIter_steps C c hx₀]
  exact (bqpFirstNegIndex_eq_none_iff hg (bqpAlgIter_mem_realVariety hx₀ _)).mp
    (bqpAlgSteps_spec hx₀).2

/-- Boundary sharpness of genericness: for `1 ≤ n`, the non-generic zero objective `(0, 0)` belongs
to no open polyhedral cone `bqpCone n x` for any `x : Fin n → ℝ`. -/
theorem not_mem_bqpCone_zero {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ((0 : Matrix.SymmFrobenius (Fin n)), (0 : Fin n → ℝ)) ∉ bqpCone n x := by
  intro hmem
  have hpos := mem_bqpCone_iff.mp hmem ⟨0, hn⟩
  rw [bqpLinearForm_apply] at hpos
  simp at hpos

end MoveSequenceAndTermination

end Papers.arxiv_2211_05645
