module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sinha, K. G. Bakshi, "On Zero-Sum Two
   Person Perfect Information Semi-Markov Games", arXiv:2201.00179 (v1),
   https://arxiv.org/abs/2201.00179. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum

/-!
# Shapley's $2 \times 2$ Saddle-Point Criterion and Separable Ratio Payoff Matrices

This module formalizes the matrix saddle-point foundations of Section 3 of Sagnik Sinha and
Kushal Guha Bakshi, *On Zero-Sum Two Person Perfect Information Semi-Markov Games*
(`arXiv:2201.00179v1`, `main.tex`, lines 229–388):

1. **Pure matrix saddle points (`Papers.arxiv_2201_00179.IsPureMatrixSaddlePoint`)**:
   row-maximizer / column-minimizer pure saddle points $(i_0, j_0) \in I \times J$ satisfying
   $A(i, j_0) \le A(i_0, j_0) \le A(i_0, j)$ for all $(i, j) \in I \times J$, bridged to
   Mathlib's `IsSaddlePointOn`, `Finset.sup'`/`Finset.inf'` pure maximin and minimax values, and
   `GameTheory.maximinValue`/`GameTheory.minimaxValue`.
2. **$2 \times 2$ submatrix saddle points and strict cycle cases
   (`Papers.arxiv_2201_00179.HasTwoByTwoSaddlePoint`,
   `Papers.arxiv_2201_00179.IsStrictCycleCaseOne`,
   `Papers.arxiv_2201_00179.IsStrictCycleCaseTwo`)**: exact equivalence showing that a
   $2 \times 2$ submatrix on $\{i_1, i_2\} \times \{j_1, j_2\}$ has a pure saddle point if and only
   if neither Case 1 (equations 3.1–3.4, line 259) nor Case 2 (equations 3.11–3.14, line 329)
   occurs.
3. **Shapley's $2 \times 2$ saddle-point theorem**
   (`Papers.arxiv_2201_00179.exists_isPureMatrixSaddlePoint_of_forall_hasTwoByTwoSaddlePoint`):
   Theorem 2.1 of L. S. Shapley (*Advances in Game Theory*, Annals of Mathematics Studies 52,
   1964, p. 6), cited on lines 237 and 386, proving that if every $2 \times 2$ submatrix of a
   finite matrix $A : I \to J \to \mathbb{R}$ ($I, J$ nonempty finite) has a pure saddle point,
   then $A$ itself has a pure saddle point.
4. **Separable ratio payoff matrices (`Papers.arxiv_2201_00179.separableRatioMatrix`,
   `Papers.arxiv_2201_00179.cesaroSeparableRatioMatrix`)**: for any payoff matrix of the
   separable ratio form $\Phi(i, j) = \frac{R_1(i) + R_2(j)}{T_1(i) + T_2(j)}$ with positive
   denominators $T_1(i) + T_2(j) > 0$ (and in particular the Cesàro decomposition formula on
   line 256), neither Case 1 nor Case 2 can occur on any $2 \times 2$ submatrix
   (`Papers.arxiv_2201_00179.not_isStrictCycleCaseOne_separableRatioMatrix`,
   `Papers.arxiv_2201_00179.not_isStrictCycleCaseTwo_separableRatioMatrix`), every $2 \times 2$
   submatrix has a pure saddle point
   (`Papers.arxiv_2201_00179.hasTwoByTwoSaddlePoint_separableRatioMatrix`), and by Shapley's
   theorem the full matrix has a pure saddle point
   (`Papers.arxiv_2201_00179.exists_isPureMatrixSaddlePoint_separableRatioMatrix`,
   `Papers.arxiv_2201_00179.exists_isPureMatrixSaddlePoint_cesaroSeparableRatioMatrix`).

## Main declarations

* `Papers.arxiv_2201_00179.IsPureMatrixSaddlePoint`,
  `Papers.arxiv_2201_00179.isPureMatrixSaddlePoint_def`,
  `Papers.arxiv_2201_00179.isPureMatrixSaddlePoint_iff`,
  `Papers.arxiv_2201_00179.isPureMatrixSaddlePoint_iff_isSaddlePointOn_swap`,
  `Papers.arxiv_2201_00179.IsPureMatrixSaddlePoint.value_eq`,
  `Papers.arxiv_2201_00179.IsPureMatrixSaddlePoint.sup'_inf'_eq`,
  `Papers.arxiv_2201_00179.IsPureMatrixSaddlePoint.inf'_sup'_eq`,
  `Papers.arxiv_2201_00179.IsPureMatrixSaddlePoint.maximinValue_swap_eq`,
  `Papers.arxiv_2201_00179.IsPureMatrixSaddlePoint.minimaxValue_swap_eq`,
  `Papers.arxiv_2201_00179.exists_isPureMatrixSaddlePoint_iff_sup'_inf'_eq_inf'_sup'`.
* `Papers.arxiv_2201_00179.HasTwoByTwoSaddlePoint`,
  `Papers.arxiv_2201_00179.IsStrictCycleCaseOne`,
  `Papers.arxiv_2201_00179.IsStrictCycleCaseTwo`,
  `Papers.arxiv_2201_00179.hasTwoByTwoSaddlePoint_iff_not_caseOne_and_not_caseTwo`.
* `Papers.arxiv_2201_00179.exists_isPureMatrixSaddlePoint_of_forall_hasTwoByTwoSaddlePoint`.
* `Papers.arxiv_2201_00179.separableRatioMatrix`,
  `Papers.arxiv_2201_00179.not_isStrictCycleCaseOne_separableRatioMatrix`,
  `Papers.arxiv_2201_00179.not_isStrictCycleCaseTwo_separableRatioMatrix`,
  `Papers.arxiv_2201_00179.hasTwoByTwoSaddlePoint_separableRatioMatrix`,
  `Papers.arxiv_2201_00179.exists_isPureMatrixSaddlePoint_separableRatioMatrix`,
  `Papers.arxiv_2201_00179.cesaroSeparableRatioMatrix`,
  `Papers.arxiv_2201_00179.exists_isPureMatrixSaddlePoint_cesaroSeparableRatioMatrix`,
  `Papers.arxiv_2201_00179.exists_pos_weights_weighted_sum_pos_unweighted_sum_neg`.

## Source correspondence

* `main.tex`:
  * Definition 3 (lines 222–223) and payoff matrix $A_{D_1 \times D_2}$ (lines 229–237):
    `Papers.arxiv_2201_00179.IsPureMatrixSaddlePoint`,
    `Papers.arxiv_2201_00179.exists_isPureMatrixSaddlePoint_iff_sup'_inf'_eq_inf'_sup'`.
  * Shapley's Theorem 2.1 citation (lines 237, 386):
    `Papers.arxiv_2201_00179.exists_isPureMatrixSaddlePoint_of_forall_hasTwoByTwoSaddlePoint`.
  * $2 \times 2$ submatrix analysis, Case 1 (lines 259–327, equations 3.1–3.10), and Case 2
    (lines 329–386, equations 3.11–3.20):
    `Papers.arxiv_2201_00179.HasTwoByTwoSaddlePoint`,
    `Papers.arxiv_2201_00179.IsStrictCycleCaseOne`,
    `Papers.arxiv_2201_00179.IsStrictCycleCaseTwo`,
    `Papers.arxiv_2201_00179.hasTwoByTwoSaddlePoint_iff_not_caseOne_and_not_caseTwo`,
    `Papers.arxiv_2201_00179.separableRatioMatrix`,
    `Papers.arxiv_2201_00179.cesaroSeparableRatioMatrix`,
    `Papers.arxiv_2201_00179.not_isStrictCycleCaseOne_separableRatioMatrix`,
    `Papers.arxiv_2201_00179.not_isStrictCycleCaseTwo_separableRatioMatrix`,
    `Papers.arxiv_2201_00179.hasTwoByTwoSaddlePoint_separableRatioMatrix`,
    `Papers.arxiv_2201_00179.exists_isPureMatrixSaddlePoint_separableRatioMatrix`,
    `Papers.arxiv_2201_00179.exists_isPureMatrixSaddlePoint_cesaroSeparableRatioMatrix`.

## Formalization notes

In the proof of Theorem 1 (`main.tex`, lines 308 and 368,
`arXiv:2201.00179v1`), the deduction from equations (3.5)–(3.8) to (3.9)–(3.10) and from
(3.15)–(3.18) to (3.19)–(3.20) drops the positive weights
$q^*(t \mid s, \cdot)\,q^*(v \mid s, \cdot) \in (0, 1)$ from a weighted inequality
$\sum c_{t, v} x_{t, v} > 0$ to conclude $\sum x_{t, v} > 0$. While dropping unequal positive
weights is invalid in general
(`Papers.arxiv_2201_00179.exists_pos_weights_weighted_sum_pos_unweighted_sum_neg`),
the impossibility of Case 1 and Case 2 for any separable ratio matrix holds unconditionally without
requiring $0 < q^* < 1$
(`Papers.arxiv_2201_00179.not_isStrictCycleCaseOne_separableRatioMatrix`,
`Papers.arxiv_2201_00179.not_isStrictCycleCaseTwo_separableRatioMatrix`).
See `Papers/arxiv_2201_00179/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_00179

open Finset GameTheory

/-! ### 1. Pure Matrix Saddle Points and Finite Maximin / Minimax Duality -/

section PureMatrixSaddlePoint

variable {I J : Type*}

/-- A pair $(i_0, j_0) \in I \times J$ is a **pure matrix saddle point** of a payoff matrix
$A : I \to J \to \mathbb{R}$ (with the row player maximizing and the column player minimizing) if
$A(i, j_0) \le A(i_0, j_0) \le A(i_0, j)$ for all $i \in I$ and $j \in J$. -/
def IsPureMatrixSaddlePoint (A : I → J → ℝ) (i₀ : I) (j₀ : J) : Prop :=
  (∀ i, A i j₀ ≤ A i₀ j₀) ∧ ∀ j, A i₀ j₀ ≤ A i₀ j

theorem isPureMatrixSaddlePoint_def (A : I → J → ℝ) (i₀ : I) (j₀ : J) :
    IsPureMatrixSaddlePoint A i₀ j₀ =
      ((∀ i, A i j₀ ≤ A i₀ j₀) ∧ ∀ j, A i₀ j₀ ≤ A i₀ j) := by
  rfl

@[simp, grind =]
theorem isPureMatrixSaddlePoint_iff {A : I → J → ℝ} {i₀ : I} {j₀ : J} :
    IsPureMatrixSaddlePoint A i₀ j₀ ↔
      (∀ i, A i j₀ ≤ A i₀ j₀) ∧ ∀ j, A i₀ j₀ ≤ A i₀ j :=
  Iff.rfl

/-- Row optimality at a pure matrix saddle point: $A(i, j_0) \le A(i_0, j_0)$. -/
theorem IsPureMatrixSaddlePoint.row_le {A : I → J → ℝ} {i₀ : I} {j₀ : J}
    (h : IsPureMatrixSaddlePoint A i₀ j₀) (i : I) :
    A i j₀ ≤ A i₀ j₀ :=
  h.1 i

/-- Column optimality at a pure matrix saddle point: $A(i_0, j_0) \le A(i_0, j)$. -/
theorem IsPureMatrixSaddlePoint.le_col {A : I → J → ℝ} {i₀ : I} {j₀ : J}
    (h : IsPureMatrixSaddlePoint A i₀ j₀) (j : J) :
    A i₀ j₀ ≤ A i₀ j :=
  h.2 j

/-- Chain inequality $A(i, j_0) \le A(i_0, j)$ at a pure matrix saddle point $(i_0, j_0)$. -/
theorem IsPureMatrixSaddlePoint.row_le_col {A : I → J → ℝ} {i₀ : I} {j₀ : J}
    (h : IsPureMatrixSaddlePoint A i₀ j₀) (i : I) (j : J) :
    A i j₀ ≤ A i₀ j :=
  (h.row_le i).trans (h.le_col j)

/-- Equivalence between `IsPureMatrixSaddlePoint A i₀ j₀` (row-maximizer, column-minimizer) and
Mathlib's `IsSaddlePointOn Set.univ Set.univ (Function.swap A) j₀ i₀`. -/
theorem isPureMatrixSaddlePoint_iff_isSaddlePointOn_swap {A : I → J → ℝ} {i₀ : I} {j₀ : J} :
    IsPureMatrixSaddlePoint A i₀ j₀ ↔
      IsSaddlePointOn Set.univ Set.univ (Function.swap A) j₀ i₀ := by
  rw [isPureMatrixSaddlePoint_iff, IsSaddlePointOn]
  refine ⟨fun ⟨hrow, hcol⟩ j _ i _ ↦ (hrow i).trans (hcol j), fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · exact h j₀ (Set.mem_univ j₀) i (Set.mem_univ i)
  · exact h j (Set.mem_univ j) i₀ (Set.mem_univ i₀)

/-- Any two pure matrix saddle points $(i_1, j_1)$ and $(i_2, j_2)$ of $A$ have the same value
$A(i_1, j_1) = A(i_2, j_2)$. -/
theorem IsPureMatrixSaddlePoint.value_eq {A : I → J → ℝ} {i₁ i₂ : I} {j₁ j₂ : J}
    (h₁ : IsPureMatrixSaddlePoint A i₁ j₁) (h₂ : IsPureMatrixSaddlePoint A i₂ j₂) :
    A i₁ j₁ = A i₂ j₂ :=
  le_antisymm ((h₁.le_col j₂).trans (h₂.row_le i₁)) ((h₂.le_col j₁).trans (h₁.row_le i₂))

/-- At a pure matrix saddle point $(i_0, j_0)$ on nonempty finite action sets $I, J$, the pure
maximin value $\max_{i \in I} \min_{j \in J} A(i, j)$ equals $A(i_0, j_0)$. -/
theorem IsPureMatrixSaddlePoint.sup'_inf'_eq [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : I → J → ℝ} {i₀ : I} {j₀ : J} (h : IsPureMatrixSaddlePoint A i₀ j₀) :
    univ.sup' univ_nonempty (fun i ↦ univ.inf' univ_nonempty (fun j ↦ A i j)) = A i₀ j₀ := by
  refine le_antisymm ?_ ?_
  · rw [sup'_le_iff]
    intro i _
    exact (inf'_le _ (mem_univ j₀)).trans (h.row_le i)
  · refine le_trans ?_ (le_sup' (fun i ↦ univ.inf' univ_nonempty (fun j ↦ A i j)) (mem_univ i₀))
    rw [le_inf'_iff]
    intro j _
    exact h.le_col j

/-- At a pure matrix saddle point $(i_0, j_0)$ on nonempty finite action sets $I, J$, the pure
minimax value $\min_{j \in J} \max_{i \in I} A(i, j)$ equals $A(i_0, j_0)$. -/
theorem IsPureMatrixSaddlePoint.inf'_sup'_eq [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : I → J → ℝ} {i₀ : I} {j₀ : J} (h : IsPureMatrixSaddlePoint A i₀ j₀) :
    univ.inf' univ_nonempty (fun j ↦ univ.sup' univ_nonempty (fun i ↦ A i j)) = A i₀ j₀ := by
  refine le_antisymm ?_ ?_
  · refine le_trans (inf'_le (fun j ↦ univ.sup' univ_nonempty (fun i ↦ A i j)) (mem_univ j₀)) ?_
    rw [sup'_le_iff]
    intro i _
    exact h.row_le i
  · rw [le_inf'_iff]
    intro j _
    exact (h.le_col j).trans (le_sup' (fun i ↦ A i j) (mem_univ i₀))

/-- A finite matrix $A : I \to J \to \mathbb{R}$ over nonempty finite sets $I, J$ admits a pure
matrix saddle point if and only if its pure maximin and pure minimax values coincide. -/
theorem exists_isPureMatrixSaddlePoint_iff_sup'_inf'_eq_inf'_sup'
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] (A : I → J → ℝ) :
    (∃ i₀ j₀, IsPureMatrixSaddlePoint A i₀ j₀) ↔
      univ.sup' univ_nonempty (fun i ↦ univ.inf' univ_nonempty (fun j ↦ A i j)) =
        univ.inf' univ_nonempty (fun j ↦ univ.sup' univ_nonempty (fun i ↦ A i j)) := by
  refine ⟨fun ⟨i₀, j₀, h⟩ ↦ h.sup'_inf'_eq.trans h.inf'_sup'_eq.symm, fun hEq ↦ ?_⟩
  obtain ⟨i₀, _, hi₀⟩ :=
    exists_mem_eq_sup' univ_nonempty (fun i ↦ univ.inf' univ_nonempty (fun j ↦ A i j))
  obtain ⟨j₀, _, hj₀⟩ :=
    exists_mem_eq_inf' univ_nonempty (fun j ↦ univ.sup' univ_nonempty (fun i ↦ A i j))
  have hval : A i₀ j₀ =
      univ.sup' univ_nonempty (fun i ↦ univ.inf' univ_nonempty (fun j ↦ A i j)) := by
    refine le_antisymm ?_ ?_
    · rw [hEq, hj₀]
      exact le_sup' (fun i ↦ A i j₀) (mem_univ i₀)
    · rw [hi₀]
      exact inf'_le (fun j ↦ A i₀ j) (mem_univ j₀)
  refine ⟨i₀, j₀, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [hval, hEq, hj₀]
    exact le_sup' (fun i' ↦ A i' j₀) (mem_univ i)
  · rw [hval, hi₀]
    exact inf'_le (fun j' ↦ A i₀ j') (mem_univ j)

/-- At a pure matrix saddle point $(i_0, j_0)$ with finite column action set $J$,
`GameTheory.maximinValue` of `Function.swap A` on `Set.univ × Set.univ` equals $A(i_0, j_0)$. -/
theorem IsPureMatrixSaddlePoint.maximinValue_swap_eq [Finite J]
    {A : I → J → ℝ} {i₀ : I} {j₀ : J} (h : IsPureMatrixSaddlePoint A i₀ j₀) :
    maximinValue Set.univ Set.univ (Function.swap A) = A i₀ j₀ :=
  maximinValue_eq_of_isSaddlePointOn (Set.mem_univ j₀) (Set.mem_univ i₀)
    (isPureMatrixSaddlePoint_iff_isSaddlePointOn_swap.mp h)
    fun _ _ ↦ (Set.finite_univ.image _).bddBelow

/-- At a pure matrix saddle point $(i_0, j_0)$ with finite row action set $I$,
`GameTheory.minimaxValue` of `Function.swap A` on `Set.univ × Set.univ` equals $A(i_0, j_0)$. -/
theorem IsPureMatrixSaddlePoint.minimaxValue_swap_eq [Finite I]
    {A : I → J → ℝ} {i₀ : I} {j₀ : J} (h : IsPureMatrixSaddlePoint A i₀ j₀) :
    minimaxValue Set.univ Set.univ (Function.swap A) = A i₀ j₀ :=
  minimaxValue_eq_of_isSaddlePointOn (Set.mem_univ j₀) (Set.mem_univ i₀)
    (isPureMatrixSaddlePoint_iff_isSaddlePointOn_swap.mp h)
    fun _ _ ↦ (Set.finite_univ.image _).bddAbove

end PureMatrixSaddlePoint

/-! ### 2. $2 \times 2$ Submatrix Saddle Points, Case 1, Case 2, and Shapley's Theorem 2.1 -/

section TwoByTwoAndShapley

variable {I J : Type*}

/-- The $2 \times 2$ submatrix of $A : I \to J \to \mathbb{R}$ on rows $\{i_1, i_2\}$ and columns
$\{j_1, j_2\}$ has a pure saddle point if at least one of its four entries is simultaneously a
column maximum among $\{i_1, i_2\}$ and a row minimum among $\{j_1, j_2\}$. -/
def HasTwoByTwoSaddlePoint (A : I → J → ℝ) (i₁ i₂ : I) (j₁ j₂ : J) : Prop :=
  (A i₂ j₁ ≤ A i₁ j₁ ∧ A i₁ j₁ ≤ A i₁ j₂) ∨
    (A i₂ j₂ ≤ A i₁ j₂ ∧ A i₁ j₂ ≤ A i₁ j₁) ∨
    (A i₁ j₁ ≤ A i₂ j₁ ∧ A i₂ j₁ ≤ A i₂ j₂) ∨
    (A i₁ j₂ ≤ A i₂ j₂ ∧ A i₂ j₂ ≤ A i₂ j₁)

theorem hasTwoByTwoSaddlePoint_def (A : I → J → ℝ) (i₁ i₂ : I) (j₁ j₂ : J) :
    HasTwoByTwoSaddlePoint A i₁ i₂ j₁ j₂ =
      ((A i₂ j₁ ≤ A i₁ j₁ ∧ A i₁ j₁ ≤ A i₁ j₂) ∨
        (A i₂ j₂ ≤ A i₁ j₂ ∧ A i₁ j₂ ≤ A i₁ j₁) ∨
        (A i₁ j₁ ≤ A i₂ j₁ ∧ A i₂ j₁ ≤ A i₂ j₂) ∨
        (A i₁ j₂ ≤ A i₂ j₂ ∧ A i₂ j₂ ≤ A i₂ j₁)) := by
  rfl

@[simp, grind =]
theorem hasTwoByTwoSaddlePoint_iff {A : I → J → ℝ} {i₁ i₂ : I} {j₁ j₂ : J} :
    HasTwoByTwoSaddlePoint A i₁ i₂ j₁ j₂ ↔
      (A i₂ j₁ ≤ A i₁ j₁ ∧ A i₁ j₁ ≤ A i₁ j₂) ∨
        (A i₂ j₂ ≤ A i₁ j₂ ∧ A i₁ j₂ ≤ A i₁ j₁) ∨
        (A i₁ j₁ ≤ A i₂ j₁ ∧ A i₂ j₁ ≤ A i₂ j₂) ∨
        (A i₁ j₂ ≤ A i₂ j₂ ∧ A i₂ j₂ ≤ A i₂ j₁) :=
  Iff.rfl

/-- **Case 1** of Section 3 (`main.tex`, line 259, equations
3.1–3.4): in the $2 \times 2$ submatrix on $(i_1, i_2) \times (j_1, j_2)$, the diagonal entries
$A(i_1, j_1)$ and $A(i_2, j_2)$ are both strict row minimums and strict column minimums, while the
anti-diagonal entries $A(i_1, j_2)$ and $A(i_2, j_1)$ are both strict row maximums and strict
column maximums. -/
def IsStrictCycleCaseOne (A : I → J → ℝ) (i₁ i₂ : I) (j₁ j₂ : J) : Prop :=
  A i₁ j₁ < A i₁ j₂ ∧ A i₁ j₁ < A i₂ j₁ ∧ A i₂ j₂ < A i₂ j₁ ∧ A i₂ j₂ < A i₁ j₂

theorem isStrictCycleCaseOne_def (A : I → J → ℝ) (i₁ i₂ : I) (j₁ j₂ : J) :
    IsStrictCycleCaseOne A i₁ i₂ j₁ j₂ =
      (A i₁ j₁ < A i₁ j₂ ∧ A i₁ j₁ < A i₂ j₁ ∧ A i₂ j₂ < A i₂ j₁ ∧ A i₂ j₂ < A i₁ j₂) := by
  rfl

@[simp, grind =]
theorem isStrictCycleCaseOne_iff {A : I → J → ℝ} {i₁ i₂ : I} {j₁ j₂ : J} :
    IsStrictCycleCaseOne A i₁ i₂ j₁ j₂ ↔
      A i₁ j₁ < A i₁ j₂ ∧ A i₁ j₁ < A i₂ j₁ ∧ A i₂ j₂ < A i₂ j₁ ∧ A i₂ j₂ < A i₁ j₂ :=
  Iff.rfl

/-- **Case 2** of Section 3 (`main.tex`, line 329, equations
3.11–3.14): in the $2 \times 2$ submatrix on $(i_1, i_2) \times (j_1, j_2)$, the diagonal entries
$A(i_1, j_1)$ and $A(i_2, j_2)$ are both strict row maximums and strict column maximums, while the
anti-diagonal entries $A(i_1, j_2)$ and $A(i_2, j_1)$ are both strict row minimums and strict
column minimums. -/
def IsStrictCycleCaseTwo (A : I → J → ℝ) (i₁ i₂ : I) (j₁ j₂ : J) : Prop :=
  A i₁ j₂ < A i₁ j₁ ∧ A i₂ j₁ < A i₁ j₁ ∧ A i₂ j₁ < A i₂ j₂ ∧ A i₁ j₂ < A i₂ j₂

theorem isStrictCycleCaseTwo_def (A : I → J → ℝ) (i₁ i₂ : I) (j₁ j₂ : J) :
    IsStrictCycleCaseTwo A i₁ i₂ j₁ j₂ =
      (A i₁ j₂ < A i₁ j₁ ∧ A i₂ j₁ < A i₁ j₁ ∧ A i₂ j₁ < A i₂ j₂ ∧ A i₁ j₂ < A i₂ j₂) := by
  rfl

@[simp, grind =]
theorem isStrictCycleCaseTwo_iff {A : I → J → ℝ} {i₁ i₂ : I} {j₁ j₂ : J} :
    IsStrictCycleCaseTwo A i₁ i₂ j₁ j₂ ↔
      A i₁ j₂ < A i₁ j₁ ∧ A i₂ j₁ < A i₁ j₁ ∧ A i₂ j₁ < A i₂ j₂ ∧ A i₁ j₂ < A i₂ j₂ :=
  Iff.rfl

/-- Exact dichotomy for $2 \times 2$ submatrices (Section 3, lines 258–259 and 329): a $2 \times 2$
submatrix has a pure saddle point if and only if neither Case 1 nor Case 2 holds. -/
theorem hasTwoByTwoSaddlePoint_iff_not_caseOne_and_not_caseTwo
    (A : I → J → ℝ) (i₁ i₂ : I) (j₁ j₂ : J) :
    HasTwoByTwoSaddlePoint A i₁ i₂ j₁ j₂ ↔
      ¬ IsStrictCycleCaseOne A i₁ i₂ j₁ j₂ ∧ ¬ IsStrictCycleCaseTwo A i₁ i₂ j₁ j₂ := by
  rw [hasTwoByTwoSaddlePoint_iff, isStrictCycleCaseOne_iff, isStrictCycleCaseTwo_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · constructor <;> intro ⟨_, _, _, _⟩ <;> linarith
    · constructor <;> intro ⟨_, _, _, _⟩ <;> linarith
    · constructor <;> intro ⟨_, _, _, _⟩ <;> linarith
    · constructor <;> intro ⟨_, _, _, _⟩ <;> linarith
  · rintro ⟨h1, h2⟩
    by_contra hns
    push Not at hns
    rcases hns with ⟨h11, h12, h21, h22⟩
    by_cases ha : A i₂ j₁ ≤ A i₁ j₁
    · have hlt1 : A i₁ j₂ < A i₁ j₁ := h11 ha
      have hlt2 : A i₁ j₂ < A i₂ j₂ := by
        by_contra hle
        push Not at hle
        exact not_lt_of_ge (le_of_lt hlt1) (h12 hle)
      have hlt3 : A i₂ j₁ < A i₂ j₂ := h22 (le_of_lt hlt2)
      have hlt4 : A i₂ j₁ < A i₁ j₁ := by
        by_contra hle
        push Not at hle
        exact not_lt_of_ge (le_of_lt hlt3) (h21 hle)
      exact h2 ⟨hlt1, hlt4, hlt3, hlt2⟩
    · push Not at ha
      have hlt1 : A i₂ j₂ < A i₂ j₁ := h21 (le_of_lt ha)
      have hlt2 : A i₂ j₂ < A i₁ j₂ := by
        by_contra hle
        push Not at hle
        exact not_lt_of_ge (le_of_lt hlt1) (h22 hle)
      have hlt3 : A i₁ j₁ < A i₁ j₂ := h12 (le_of_lt hlt2)
      exact h1 ⟨hlt3, ha, hlt1, hlt2⟩

/-- **Shapley's $2 \times 2$ Saddle-Point Theorem** (L. S. Shapley, "Some topics in two-person
games", *Advances in Game Theory*, Annals of Mathematics Studies 52, Princeton University Press,
1964, Theorem 2.1, p. 6; cited in `main.tex`, lines 237 and 386):
if every $2 \times 2$ submatrix of a finite payoff matrix $A : I \to J \to \mathbb{R}$ over
nonempty finite action sets $I, J$ has a pure saddle point, then $A$ itself has a pure saddle
point $(i_0, j_0) \in I \times J$. -/
theorem exists_isPureMatrixSaddlePoint_of_forall_hasTwoByTwoSaddlePoint
    [Finite I] [Nonempty I] [Finite J] [Nonempty J] {A : I → J → ℝ}
    (h2 : ∀ i₁ i₂ j₁ j₂, HasTwoByTwoSaddlePoint A i₁ i₂ j₁ j₂) :
    ∃ i₀ j₀, IsPureMatrixSaddlePoint A i₀ j₀ := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype J := Fintype.ofFinite J
  rw [exists_isPureMatrixSaddlePoint_iff_sup'_inf'_eq_inf'_sup']
  set u := univ.sup' univ_nonempty (fun i ↦ univ.inf' univ_nonempty (fun j ↦ A i j))
  set v := univ.inf' univ_nonempty (fun j ↦ univ.sup' univ_nonempty (fun i ↦ A i j))
  have huv : u ≤ v := by
    rw [sup'_le_iff]
    intro i _
    rw [le_inf'_iff]
    intro j _
    exact (inf'_le (fun j' ↦ A i j') (mem_univ j)).trans (le_sup' (fun i' ↦ A i' j) (mem_univ i))
  refine le_antisymm huv ?_
  let S : I → Finset J := fun i ↦ univ.filter (fun j ↦ v ≤ A i j)
  have hS_comparable : ∀ i₁ i₂ : I, S i₁ ⊆ S i₂ ∨ S i₂ ⊆ S i₁ := by
    intro i₁ i₂
    by_contra hnc
    push Not at hnc
    rw [Finset.not_subset, Finset.not_subset] at hnc
    rcases hnc with ⟨⟨j₁, hj₁_in, hj₁_out⟩, ⟨j₂, hj₂_in, hj₂_out⟩⟩
    simp only [S, mem_filter, mem_univ, true_and, not_le] at hj₁_in hj₁_out hj₂_in hj₂_out
    have hcase2 : IsStrictCycleCaseTwo A i₁ i₂ j₁ j₂ :=
      ⟨hj₂_out.trans_le hj₁_in, hj₁_out.trans_le hj₁_in,
        hj₁_out.trans_le hj₂_in, hj₂_out.trans_le hj₂_in⟩
    exact ((hasTwoByTwoSaddlePoint_iff_not_caseOne_and_not_caseTwo A i₁ i₂ j₁ j₂).mp
      (h2 i₁ i₂ j₁ j₂)).2 hcase2
  obtain ⟨i₀, _, hi₀_max⟩ := exists_max_image univ (fun i ↦ (S i).card) univ_nonempty
  have hS_sub : ∀ i : I, S i ⊆ S i₀ := by
    intro i
    rcases hS_comparable i i₀ with hsub | hsup
    · exact hsub
    · exact (Finset.eq_of_subset_of_card_le hsup (hi₀_max i (mem_univ i))).symm.subset
  have hS_all : ∀ j : J, j ∈ S i₀ := by
    intro j
    have hv_le : v ≤ univ.sup' univ_nonempty (fun i ↦ A i j) :=
      inf'_le (fun j' ↦ univ.sup' univ_nonempty (fun i ↦ A i j')) (mem_univ j)
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i' ↦ A i' j)
    rw [hi] at hv_le
    exact hS_sub i (mem_filter.mpr ⟨mem_univ j, hv_le⟩)
  have hv_le_inf : v ≤ univ.inf' univ_nonempty (fun j ↦ A i₀ j) := by
    rw [le_inf'_iff]
    intro j _
    exact (mem_filter.mp (hS_all j)).2
  exact hv_le_inf.trans (le_sup' (fun i ↦ univ.inf' univ_nonempty (fun j ↦ A i j)) (mem_univ i₀))

end TwoByTwoAndShapley

/-! ### 3. Separable Ratio Payoff Matrices and Section 3 Saddle-Point Existence -/

section SeparableRatioMatrix

variable {I J : Type*}

/-- **Separable ratio payoff matrix**
$\Phi(i, j) = \frac{R_1(i) + R_2(j)}{T_1(i) + T_2(j)}$, modeling the Section 3 ratio expansion
(`main.tex`, line 256). -/
noncomputable def separableRatioMatrix (R₁ T₁ : I → ℝ) (R₂ T₂ : J → ℝ) (i : I) (j : J) : ℝ :=
  (R₁ i + R₂ j) / (T₁ i + T₂ j)

theorem separableRatioMatrix_def (R₁ T₁ : I → ℝ) (R₂ T₂ : J → ℝ) :
    separableRatioMatrix R₁ T₁ R₂ T₂ = fun i j ↦ (R₁ i + R₂ j) / (T₁ i + T₂ j) := by
  rfl

@[simp, grind =]
theorem separableRatioMatrix_apply (R₁ T₁ : I → ℝ) (R₂ T₂ : J → ℝ) (i : I) (j : J) :
    separableRatioMatrix R₁ T₁ R₂ T₂ i j = (R₁ i + R₂ j) / (T₁ i + T₂ j) := by
  rfl

/-- **Impossibility of Case 1 for separable ratio payoff matrices** (repairing lines 259–327,
equations 3.1–3.10 of `main.tex` without assuming $0 < q^* < 1$):
for any $R_1, T_1 : I \to \mathbb{R}$ and $R_2, T_2 : J \to \mathbb{R}$ with positive denominators
$T_1(i) + T_2(j) > 0$ on $\{i_1, i_2\} \times \{j_1, j_2\}$, Case 1 cannot hold. -/
theorem not_isStrictCycleCaseOne_separableRatioMatrix {R₁ T₁ : I → ℝ} {R₂ T₂ : J → ℝ}
    {i₁ i₂ : I} {j₁ j₂ : J}
    (h₁₁ : 0 < T₁ i₁ + T₂ j₁) (h₁₂ : 0 < T₁ i₁ + T₂ j₂)
    (h₂₁ : 0 < T₁ i₂ + T₂ j₁) (h₂₂ : 0 < T₁ i₂ + T₂ j₂) :
    ¬ IsStrictCycleCaseOne (separableRatioMatrix R₁ T₁ R₂ T₂) i₁ i₂ j₁ j₂ := by
  intro ⟨hc1, hc2, hc3, _⟩
  let lam := max (separableRatioMatrix R₁ T₁ R₂ T₂ i₁ j₁)
    (separableRatioMatrix R₁ T₁ R₂ T₂ i₂ j₂)
  have hle11 : separableRatioMatrix R₁ T₁ R₂ T₂ i₁ j₁ ≤ lam := le_max_left _ _
  have hle22 : separableRatioMatrix R₁ T₁ R₂ T₂ i₂ j₂ ≤ lam := le_max_right _ _
  have hlt12 : lam < separableRatioMatrix R₁ T₁ R₂ T₂ i₁ j₂ := max_lt hc1 ‹_›
  have hlt21 : lam < separableRatioMatrix R₁ T₁ R₂ T₂ i₂ j₁ := max_lt hc2 hc3
  simp only [separableRatioMatrix_apply] at hle11 hle22 hlt12 hlt21
  rw [div_le_iff₀ h₁₁] at hle11
  rw [div_le_iff₀ h₂₂] at hle22
  rw [lt_div_iff₀ h₁₂] at hlt12
  rw [lt_div_iff₀ h₂₁] at hlt21
  linarith

/-- **Impossibility of Case 2 for separable ratio payoff matrices** (repairing lines 329–386,
equations 3.11–3.20 of `main.tex` without assuming $0 < q^* < 1$):
for any $R_1, T_1 : I \to \mathbb{R}$ and $R_2, T_2 : J \to \mathbb{R}$ with positive denominators
$T_1(i) + T_2(j) > 0$ on $\{i_1, i_2\} \times \{j_1, j_2\}$, Case 2 cannot hold. -/
theorem not_isStrictCycleCaseTwo_separableRatioMatrix {R₁ T₁ : I → ℝ} {R₂ T₂ : J → ℝ}
    {i₁ i₂ : I} {j₁ j₂ : J}
    (h₁₁ : 0 < T₁ i₁ + T₂ j₁) (h₁₂ : 0 < T₁ i₁ + T₂ j₂)
    (h₂₁ : 0 < T₁ i₂ + T₂ j₁) (h₂₂ : 0 < T₁ i₂ + T₂ j₂) :
    ¬ IsStrictCycleCaseTwo (separableRatioMatrix R₁ T₁ R₂ T₂) i₁ i₂ j₁ j₂ := by
  intro ⟨hc1, hc2, hc3, _⟩
  let lam := min (separableRatioMatrix R₁ T₁ R₂ T₂ i₁ j₁)
    (separableRatioMatrix R₁ T₁ R₂ T₂ i₂ j₂)
  have hge11 : lam ≤ separableRatioMatrix R₁ T₁ R₂ T₂ i₁ j₁ := min_le_left _ _
  have hge22 : lam ≤ separableRatioMatrix R₁ T₁ R₂ T₂ i₂ j₂ := min_le_right _ _
  have hlt12 : separableRatioMatrix R₁ T₁ R₂ T₂ i₁ j₂ < lam := lt_min hc1 ‹_›
  have hlt21 : separableRatioMatrix R₁ T₁ R₂ T₂ i₂ j₁ < lam := lt_min hc2 hc3
  simp only [separableRatioMatrix_apply] at hge11 hge22 hlt12 hlt21
  rw [le_div_iff₀ h₁₁] at hge11
  rw [le_div_iff₀ h₂₂] at hge22
  rw [div_lt_iff₀ h₁₂] at hlt12
  rw [div_lt_iff₀ h₂₁] at hlt21
  linarith

/-- Every $2 \times 2$ submatrix of a separable ratio payoff matrix with positive denominators
$T_1(i) + T_2(j) > 0$ has a pure saddle point. -/
theorem hasTwoByTwoSaddlePoint_separableRatioMatrix {R₁ T₁ : I → ℝ} {R₂ T₂ : J → ℝ}
    (hT : ∀ i j, 0 < T₁ i + T₂ j) (i₁ i₂ : I) (j₁ j₂ : J) :
    HasTwoByTwoSaddlePoint (separableRatioMatrix R₁ T₁ R₂ T₂) i₁ i₂ j₁ j₂ :=
  (hasTwoByTwoSaddlePoint_iff_not_caseOne_and_not_caseTwo _ _ _ _ _).mpr
    ⟨not_isStrictCycleCaseOne_separableRatioMatrix (hT i₁ j₁) (hT i₁ j₂) (hT i₂ j₁) (hT i₂ j₂),
      not_isStrictCycleCaseTwo_separableRatioMatrix (hT i₁ j₁) (hT i₁ j₂) (hT i₂ j₁) (hT i₂ j₂)⟩

/-- By Shapley's Theorem 2.1, every finite separable ratio payoff matrix
$\Phi(i, j) = \frac{R_1(i) + R_2(j)}{T_1(i) + T_2(j)}$ over nonempty finite sets $I, J$ with
positive denominators $T_1(i) + T_2(j) > 0$ has a pure matrix saddle point $(i_0, j_0)$. -/
theorem exists_isPureMatrixSaddlePoint_separableRatioMatrix
    [Finite I] [Nonempty I] [Finite J] [Nonempty J] {R₁ T₁ : I → ℝ} {R₂ T₂ : J → ℝ}
    (hT : ∀ i j, 0 < T₁ i + T₂ j) :
    ∃ i₀ j₀, IsPureMatrixSaddlePoint (separableRatioMatrix R₁ T₁ R₂ T₂) i₀ j₀ :=
  exists_isPureMatrixSaddlePoint_of_forall_hasTwoByTwoSaddlePoint
    (hasTwoByTwoSaddlePoint_separableRatioMatrix hT)

/-- **Cesàro separable ratio payoff matrix** (`main.tex`, line 256):
$$\Phi(i, j) = \frac{\sum_{t \in S_1} q^*_1(t, i)\,r_1(t, i) +
  \sum_{v \in S_2} q^*_2(v, j)\,r_2(v, j)}{\sum_{t \in S_1} q^*_1(t, i)\,\tau_1(t, i) +
  \sum_{v \in S_2} q^*_2(v, j)\,\tau_2(v, j)}.$$ -/
noncomputable def cesaroSeparableRatioMatrix {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (q₁ r₁ τ₁ : S₁ → I → ℝ) (q₂ r₂ τ₂ : S₂ → J → ℝ) (i : I) (j : J) : ℝ :=
  separableRatioMatrix
    (fun i' ↦ ∑ t : S₁, q₁ t i' * r₁ t i')
    (fun i' ↦ ∑ t : S₁, q₁ t i' * τ₁ t i')
    (fun j' ↦ ∑ v : S₂, q₂ v j' * r₂ v j')
    (fun j' ↦ ∑ v : S₂, q₂ v j' * τ₂ v j')
    i j

theorem cesaroSeparableRatioMatrix_def {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (q₁ r₁ τ₁ : S₁ → I → ℝ) (q₂ r₂ τ₂ : S₂ → J → ℝ) :
    cesaroSeparableRatioMatrix q₁ r₁ τ₁ q₂ r₂ τ₂ =
      separableRatioMatrix
        (fun i' ↦ ∑ t : S₁, q₁ t i' * r₁ t i')
        (fun i' ↦ ∑ t : S₁, q₁ t i' * τ₁ t i')
        (fun j' ↦ ∑ v : S₂, q₂ v j' * r₂ v j')
        (fun j' ↦ ∑ v : S₂, q₂ v j' * τ₂ v j') := by
  rfl

@[simp, grind =]
theorem cesaroSeparableRatioMatrix_apply {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (q₁ r₁ τ₁ : S₁ → I → ℝ) (q₂ r₂ τ₂ : S₂ → J → ℝ) (i : I) (j : J) :
    cesaroSeparableRatioMatrix q₁ r₁ τ₁ q₂ r₂ τ₂ i j =
      ((∑ t : S₁, q₁ t i * r₁ t i) + ∑ v : S₂, q₂ v j * r₂ v j) /
        ((∑ t : S₁, q₁ t i * τ₁ t i) + ∑ v : S₂, q₂ v j * τ₂ v j) := by
  rfl

/-- Every finite `cesaroSeparableRatioMatrix` over nonempty finite strategy sets $I, J$ with
positive expected total sojourn time $\sum_{t \in S_1} q^*_1(t, i)\,\tau_1(t, i) +
\sum_{v \in S_2} q^*_2(v, j)\,\tau_2(v, j) > 0$ admits a pure matrix saddle point. -/
theorem exists_isPureMatrixSaddlePoint_cesaroSeparableRatioMatrix
    {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂] [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    (q₁ r₁ τ₁ : S₁ → I → ℝ) (q₂ r₂ τ₂ : S₂ → J → ℝ)
    (hτ : ∀ i j, 0 < (∑ t : S₁, q₁ t i * τ₁ t i) + ∑ v : S₂, q₂ v j * τ₂ v j) :
    ∃ i₀ j₀, IsPureMatrixSaddlePoint (cesaroSeparableRatioMatrix q₁ r₁ τ₁ q₂ r₂ τ₂) i₀ j₀ :=
  exists_isPureMatrixSaddlePoint_separableRatioMatrix hτ

/-- Counterexample to the proof step on lines 308 and 368 of
`main.tex` (`arXiv:2201.00179v1`): dropping positive weights
$q_1, q_2 \in (0, 1)$ from a weighted inequality $q_1 x_1 + q_2 x_2 > 0$ does not preserve
positivity of the unweighted sum $x_1 + x_2$. -/
theorem exists_pos_weights_weighted_sum_pos_unweighted_sum_neg :
    ∃ q₁ q₂ x₁ x₂ : ℝ,
      0 < q₁ ∧ q₁ < 1 ∧ 0 < q₂ ∧ q₂ < 1 ∧ 0 < q₁ * x₁ + q₂ * x₂ ∧ x₁ + x₂ < 0 :=
  ⟨3 / 4, 1 / 4, 1, -2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

end SeparableRatioMatrix

end Papers.arxiv_2201_00179
