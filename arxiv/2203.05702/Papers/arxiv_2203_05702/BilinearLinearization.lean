module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Yu, Mengyuan Wang, Mehran Mesbahi, Ufuk
   Topcu, "Vertiport Selection in Hybrid Air-Ground Transportation Networks via Mathematical
   Programs with Equilibrium Constraints", arXiv:2203.05702 (v1),
   https://arxiv.org/abs/2203.05702. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Compactness.Compact
public import PaperLib.Optimization.IntegerProgramming.BilinearDiscretization.BinaryExpansion
public import PaperLib.Optimization.LinearProgramming.RobustDuality

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Vertiport Capacity Selection, Logical Constraints, and Big-$M$ Bilinear Linearization

This module formalizes under standard Lean axioms the mixed-integer design-variable model,
budget and logical linear constraints, and Big-$M$ McCormick bilinear product linearization from
Section IV, Section V-A, and Appendix C of `arXiv:2203.05702v1`:

1. **Discrete capacity grids and binary selection matrices**: strictly positive matrices
   `IsPositiveMatrix`, row-ordered candidate capacity grids `IsNonnegOrderedCapacityGrid` and
   `IsOrderedCapacityGrid`, discrete capacity vectors `IsDiscreteCapacityVec`, binary matrices
   `IsBinaryMatrix` (with finiteness and compactness of `{0, 1}^{m × n}`), Hadamard capacity
   readout `selectedCapacity G B = (G ⊙ B) *ᵥ 1`, selection matrices `IsSelectionMatrix`, rowwise
   at-most-one-one decomposition, exact characterization of discrete capacity vectors via selection
   matrices, and uniqueness under strictly positive strictly increasing capacity grids.
2. **Budget constraints, row-major vectorization, and logical constraints**: scalar entry sum
   `matrixSum`, selection cost `selectionCost K B` and budget feasibility `IsBudgetFeasible`,
   row-major vectorization `vecMat : Matrix (Fin n_v) (Fin n_c) ℝ → (Fin (n_v * n_c) → ℝ)` and its
   linear equivalence `vecMatLinearEquiv`, linear logical constraints `IsLogicalFeasible`, the
   two-vertiport single-selection encoding `example2A` / `example2b`, and the general two-location
   logical rules (`BothSelected`, `AtLeastOneSelected`, `ExactlyOneSelected`) encoded as half-space
   inequalities `A *ᵥ vecMat B ≤ b`.
3. **Big-$M$ bilinear product linearization**: bilinear product constraint `IsBilinearProductEq` and
   linearized auxiliary-matrix constraint `IsLinearizedProductEq` (bridged both to outer-product
   Hadamard notation `G ⊙ (q 1_cᵀ)` and to `Optimization.IsMcCormickBinaryProduct`), unconditional
   reverse soundness `(∃ Y, IsLinearizedProductEq ...) → (∃ g, IsBilinearProductEq ...)`, exact
   fixed-`μ` equivalence requiring `∀ i j, G i j * q i ≤ μ`, pointwise `∃ μ > 0` equivalence, and
   uniform `μ > 0` equivalence (including the empirical choice `μ = qBar * max_i G_{i, n_c - 1}`)
   over bounded delay boxes `0 ≤ q_i ≤ qBar`.

## Main declarations

- **Capacity grids & selection matrices**: `IsPositiveMatrix`, `IsNonnegOrderedCapacityGrid`,
  `IsOrderedCapacityGrid`, `IsOrderedCapacityGrid.to_isPositiveMatrix`, `IsDiscreteCapacityVec`,
  `IsBinaryMatrix`, `finite_setOf_isBinaryMatrix`, `isCompact_setOf_isBinaryMatrix`,
  `selectedCapacity`, `IsSelectionMatrix`, `finite_setOf_isSelectionMatrix`,
  `isCompact_setOf_isSelectionMatrix`,
  `IsSelectionMatrix.row_forall_eq_zero_or_existsUnique_eq_one`,
  `isDiscreteCapacityVec_iff_exists_isSelectionMatrix`, `eq_one_iff_selectedCapacity_eq`,
  `existsUnique_isSelectionMatrix_of_isDiscreteCapacityVec`.
- **Budget, vectorization & logical constraints**: `matrixSum`, `selectionCost`,
  `IsBudgetFeasible`, `vecMat`, `unvecMat`, `vecMatLinearEquiv`, `vecMat_finProdFinEquiv`,
  `vecMat_square_index_eq`, `vec_stride_typo_collision_and_oob`, `IsLogicalFeasible`, `example2A`,
  `example2b`, `isLogicalFeasible_example2_iff`, `isLogicalFeasible_example2_selection_iff`,
  `BothSelected`, `AtLeastOneSelected`, `ExactlyOneSelected`, `isLogicalFeasible_bothSelected_iff`,
  `isLogicalFeasible_atLeastOneSelected_iff`, `isLogicalFeasible_exactlyOneSelected_iff`.
- **Big-$M$ bilinear linearization**: `IsBilinearProductEq`, `IsLinearizedProductEq`,
  `isLinearizedProductEq_vecMulVec_iff`, `isLinearizedProductEq_iff_isMcCormickBinaryProduct`,
  `bilinearAuxMatrix`, `not_exists_uniform_mu_unbounded_q`, `exists_bilinear_of_linearized`,
  `exists_linearized_iff_bilinear_and_bound`, `existsUnique_linearized_of_bilinear_and_bound`,
  `exists_bilinear_iff_exists_pos_mu_linearized`, `exists_pos_mu_uniform_on_bounded_delay`,
  `bilinear_iff_linearized_of_last_col_le_mu`, `empiricalBigM`,
  `empiricalBigM_bilinear_iff_linearized`.

## Source correspondence

Corresponds to `arXiv:2203.05702v1`:

- Section IV-A.1, Assumption 2 and Eq. (14):
  `IsNonnegOrderedCapacityGrid`, `IsOrderedCapacityGrid`, `IsDiscreteCapacityVec`,
  `selectedCapacity`, `IsSelectionMatrix`, `isDiscreteCapacityVec_iff_exists_isSelectionMatrix`,
  `eq_one_iff_selectedCapacity_eq`, `existsUnique_isSelectionMatrix_of_isDiscreteCapacityVec`.
- Section IV-A.3, Eq. (16), Eq. (17), Example 2,
  and Eqs. (18)--(19): `selectionCost`, `IsBudgetFeasible`, `vecMat`, `vecMatLinearEquiv`,
  `IsLogicalFeasible`, `example2A`, `example2b`, `isLogicalFeasible_example2_iff`,
  `isLogicalFeasible_example2_selection_iff`.
- Section V-A, Table I: `IsVertiportSelected`, `BothSelected`,
  `AtLeastOneSelected`, `ExactlyOneSelected`, `bothSelectedA`, `bothSelectedb`,
  `atLeastOneSelectedA`, `atLeastOneSelectedb`, `exactlyOneSelectedA`, `exactlyOneSelectedb`,
  `isLogicalFeasible_bothSelected_iff`, `isLogicalFeasible_atLeastOneSelected_iff`,
  `isLogicalFeasible_exactlyOneSelected_iff`, `exactlyOneSelectedA_fin_two_eq_example2A`.
- Section IV-B, Proposition 2, Eqs. (21)–(22), empirical Big-$M$ formula, and
  Appendix C (, Eq. (31) ): `IsBilinearProductEq`,
  `IsLinearizedProductEq`, `bilinearAuxMatrix`, `bilinearAuxMatrix_eq_selectedCapacity_mul`,
  `exists_bilinear_of_linearized`, `exists_linearized_iff_bilinear_and_bound`,
  `exists_bilinear_iff_exists_pos_mu_linearized`, `exists_pos_mu_uniform_on_bounded_delay`,
  `bilinear_iff_linearized_of_last_col_le_mu`, `empiricalBigM`,
  `empiricalBigM_bilinear_iff_linearized`.

## Formalization Notes

Two minor statement discrepancies in `arXiv:2203.05702v1` are recorded and resolved here:

1. **Row-major vectorization stride typo (`mixed/mpec.tex`, line 67)**: the text defines
   $\mathrm{vec} : \mathbb{R}^{n_v \times n_c} \to \mathbb{R}^{n_v n_c}$ via the 1-indexed stride
   $[\mathrm{vec}(B)]_{(i-1) n_v + j} = B_{ij}$ (with $n_v$ instead of $n_c$). When $n_v = n_c$
   (as in Example 2 where $n_v = n_c = 2$), $(i - 1) n_v + j = (i - 1) n_c + j$
   (`vecMat_square_index_eq`), whereas for rectangular dimensions it collides at
   $(n_v, n_c) = (2, 3)$ and exceeds $n_v n_c$ at $(n_v, n_c) = (3, 2)$
   (`vec_stride_typo_collision_and_oob`). `vecMat` uses the row-major stride $(i - 1) n_c + j$
   (`i.val * n_c + j.val` in 0-based indexing).
2. **Quantifier order for Big-$M$ scalar $\mu$ in Proposition 2 (`mixed/mixed.tex`, lines 8–25)**:
   fixing a single $\mu > 0$ ahead of an unconstrained nonnegative dual vector $q \ge 0$ cannot make
   Eq. (21) and Eq. (22) equivalent at every $(\delta, q, B)$ whenever $n_v, n_c \ge 1$
   (`not_exists_uniform_mu_unbounded_q`, witnessed at $B = 0$, $\delta = 0$, and
   $q_i = (\mu + 1) / G_{0,0}$). Consistent with the proof in Appendix C
   ($\mu = \max_{i,j} q_i G_{ij}$) and the bounded-delay discussion on line 68
   ($\mu = \overline{q} \max_i G_{i, n_c}$), the implication holds for every $\mu \in \mathbb{R}$
   from Eq. (22) to Eq. (21) (`exists_bilinear_of_linearized`), holds at fixed $\mu$ iff
   $\forall i, j,\; G_{ij} q_i \le \mu$ (`exists_linearized_iff_bilinear_and_bound`), holds with
   $\mu > 0$ chosen pointwise in $(q, G)$ (`exists_bilinear_iff_exists_pos_mu_linearized`), and
   holds with a single uniform $\mu > 0$ over any bounded delay box $0 \le q_i \le \overline{q}$
   (`exists_pos_mu_uniform_on_bounded_delay`, `empiricalBigM_bilinear_iff_linearized`).
-/

public section

namespace Papers.arxiv_2203_05702

open scoped Matrix
open PaperLib

/-! ### 1. Discrete capacity grids and binary selection matrices -/

section CapacityAndSelection

/-- Entrywise strict positivity $G \in \mathbb{R}_{++}^{m \times n}$ of a real matrix `G`. -/
def IsPositiveMatrix {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : Prop := ∀ i j, 0 < G i j
lemma isPositiveMatrix_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    IsPositiveMatrix G = ∀ i j, 0 < G i j := by rfl
@[grind =] lemma isPositiveMatrix_iff {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} :
    IsPositiveMatrix G ↔ ∀ i j, 0 < G i j := Iff.rfl

/-- Every entry of a positive matrix is strictly positive. -/
theorem IsPositiveMatrix.pos {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
    (hG : IsPositiveMatrix G) (i : Fin m) (j : Fin n) : 0 < G i j := hG i j

/-- Every entry of a positive matrix is nonnegative. -/
theorem IsPositiveMatrix.nonneg {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
    (hG : IsPositiveMatrix G) (i : Fin m) (j : Fin n) : 0 ≤ G i j := (hG i j).le

/-- Every entry of a positive matrix is nonzero. -/
theorem IsPositiveMatrix.ne_zero {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
    (hG : IsPositiveMatrix G) (i : Fin m) (j : Fin n) : G i j ≠ 0 := (hG i j).ne'

/-- Nonnegative row-strictly-increasing candidate capacity grid: every entry of `G` is nonnegative
and each row `G i` is strictly increasing across capacity options. -/
def IsNonnegOrderedCapacityGrid {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ) : Prop :=
  (∀ i j, 0 ≤ G i j) ∧ ∀ i, StrictMono (G i)
lemma isNonnegOrderedCapacityGrid_def {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ) :
    IsNonnegOrderedCapacityGrid G = ((∀ i j, 0 ≤ G i j) ∧ ∀ i, StrictMono (G i)) := by rfl
@[grind =] lemma isNonnegOrderedCapacityGrid_iff {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} :
    IsNonnegOrderedCapacityGrid G ↔ (∀ i j, 0 ≤ G i j) ∧ ∀ i, StrictMono (G i) := Iff.rfl

/-- Strictly positive row-strictly-increasing candidate capacity grid
$0 < G_{i,0} < G_{i,1} < \dots < G_{i, n_c - 1}$ for every candidate vertiport `i`. -/
def IsOrderedCapacityGrid {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ) : Prop :=
  (∀ i j, 0 < G i j) ∧ ∀ i, StrictMono (G i)
lemma isOrderedCapacityGrid_def {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ) :
    IsOrderedCapacityGrid G = ((∀ i j, 0 < G i j) ∧ ∀ i, StrictMono (G i)) := by rfl
@[grind =] lemma isOrderedCapacityGrid_iff {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} :
    IsOrderedCapacityGrid G ↔ (∀ i j, 0 < G i j) ∧ ∀ i, StrictMono (G i) := Iff.rfl

/-- Every ordered capacity grid is an entrywise strictly positive matrix. -/
theorem IsOrderedCapacityGrid.to_isPositiveMatrix {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} (hG : IsOrderedCapacityGrid G) : IsPositiveMatrix G := hG.1

/-- Every ordered capacity grid is a nonnegative ordered capacity grid. -/
theorem IsOrderedCapacityGrid.to_isNonnegOrderedCapacityGrid {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} (hG : IsOrderedCapacityGrid G) :
    IsNonnegOrderedCapacityGrid G := ⟨fun i j ↦ (hG.1 i j).le, hG.2⟩

/-- Row strict monotonicity of an ordered capacity grid. -/
theorem IsOrderedCapacityGrid.strictMono {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} (hG : IsOrderedCapacityGrid G) (i : Fin n_v) :
    StrictMono (G i) := hG.2 i

/-- Row injectivity of an ordered capacity grid. -/
theorem IsOrderedCapacityGrid.injective {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} (hG : IsOrderedCapacityGrid G) (i : Fin n_v) :
    Function.Injective (G i) := (hG.2 i).injective

/-- In an ordered capacity grid with `0 < n_c`, every entry in row `i` is bounded above by the
largest option `G i ⟨n_c - 1, _⟩`. -/
theorem IsOrderedCapacityGrid.le_last {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} (hG : IsOrderedCapacityGrid G) (hn_c : 0 < n_c)
    (i : Fin n_v) (j : Fin n_c) :
    G i j ≤ G i ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩ := by
  apply (hG.strictMono i).monotone
  change j.val ≤ n_c - 1
  omega

/-- Discrete capacity-option constraint: for each candidate vertiport `i`, `g i` is either `0`
(discarded) or equal to `G i j` for some capacity option `j : Fin n_c`. -/
def IsDiscreteCapacityVec {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ)
    (g : Fin n_v → ℝ) : Prop := ∀ i, g i = 0 ∨ ∃ j : Fin n_c, g i = G i j
lemma isDiscreteCapacityVec_def {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ)
    (g : Fin n_v → ℝ) :
    IsDiscreteCapacityVec G g = ∀ i, g i = 0 ∨ ∃ j : Fin n_c, g i = G i j := by rfl
@[grind =] lemma isDiscreteCapacityVec_iff {n_v n_c : ℕ} {G : Matrix (Fin n_v) (Fin n_c) ℝ}
    {g : Fin n_v → ℝ} :
    IsDiscreteCapacityVec G g ↔ ∀ i, g i = 0 ∨ ∃ j : Fin n_c, g i = G i j := Iff.rfl

/-- The zero capacity vector satisfies `IsDiscreteCapacityVec G 0` for any grid `G`. -/
theorem isDiscreteCapacityVec_zero {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ) :
    IsDiscreteCapacityVec G 0 := fun _ ↦ Or.inl rfl

/-- If `G` has nonnegative entries, every discrete capacity vector `g` is nonnegative. -/
theorem IsDiscreteCapacityVec.nonneg_of_nonneg {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} {g : Fin n_v → ℝ}
    (hG : ∀ i j, 0 ≤ G i j) (hg : IsDiscreteCapacityVec G g) : 0 ≤ g := by
  intro i
  rcases hg i with hi0 | ⟨j, hij⟩
  · exact hi0.ge
  · exact hij ▸ hG i j

/-- Binary matrix predicate $B \in \{0, 1\}^{m \times n}$: every entry of `B` is `0` or `1`. -/
def IsBinaryMatrix {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : Prop := ∀ i j, B i j = 0 ∨ B i j = 1
lemma isBinaryMatrix_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    IsBinaryMatrix B = ∀ i j, B i j = 0 ∨ B i j = 1 := by rfl
@[grind =] lemma isBinaryMatrix_iff {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ} :
    IsBinaryMatrix B ↔ ∀ i j, B i j = 0 ∨ B i j = 1 := Iff.rfl

/-- `IsBinaryMatrix B` holds iff every entry `B i j` satisfies `Optimization.IsBinary`. -/
theorem isBinaryMatrix_iff_forall_isBinary {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ} :
    IsBinaryMatrix B ↔ ∀ i j, Optimization.IsBinary (B i j) := Iff.rfl

/-- Every entry of a binary matrix satisfies `Optimization.IsBinary`. -/
theorem IsBinaryMatrix.isBinary {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : IsBinaryMatrix B) (i : Fin m) (j : Fin n) : Optimization.IsBinary (B i j) := hB i j

/-- Every row of a binary matrix satisfies `Optimization.IsBinaryVec`. -/
theorem IsBinaryMatrix.isBinaryVec_row {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : IsBinaryMatrix B) (i : Fin m) : Optimization.IsBinaryVec (B i) := fun j ↦ hB i j

/-- The zero matrix is binary. -/
theorem isBinaryMatrix_zero (m n : ℕ) : IsBinaryMatrix (0 : Matrix (Fin m) (Fin n) ℝ) :=
  fun _ _ ↦ Or.inl rfl

/-- Every entry of a binary matrix is nonnegative. -/
theorem IsBinaryMatrix.nonneg {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : IsBinaryMatrix B) (i : Fin m) (j : Fin n) : 0 ≤ B i j := (hB.isBinary i j).nonneg

/-- Every entry of a binary matrix is at most `1`. -/
theorem IsBinaryMatrix.le_one {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : IsBinaryMatrix B) (i : Fin m) (j : Fin n) : B i j ≤ 1 := (hB.isBinary i j).le_one

private def boolToBinaryMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ if M i j then 1 else 0

private lemma setOf_isBinaryMatrix_eq_range (m n : ℕ) :
    {B : Matrix (Fin m) (Fin n) ℝ | IsBinaryMatrix B} =
      Set.range (boolToBinaryMatrix (m := m) (n := n)) := by
  classical
  ext B
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro hB
    refine ⟨Matrix.of fun i j ↦ decide (B i j = 1), ?_⟩
    ext i j
    rcases hB i j with h0 | h1 <;> simp [boolToBinaryMatrix, *]
  · rintro ⟨M, rfl⟩ i j
    by_cases hM : M i j <;> simp [boolToBinaryMatrix, hM]

/-- The set of `m × n` binary matrices `{B | IsBinaryMatrix B}` is finite. -/
theorem finite_setOf_isBinaryMatrix (m n : ℕ) :
    {B : Matrix (Fin m) (Fin n) ℝ | IsBinaryMatrix B}.Finite := by
  rw [setOf_isBinaryMatrix_eq_range]
  exact Set.finite_range _

/-- The set of `m × n` binary matrices `{B | IsBinaryMatrix B}` is compact. -/
theorem isCompact_setOf_isBinaryMatrix (m n : ℕ) :
    IsCompact {B : Matrix (Fin m) (Fin n) ℝ | IsBinaryMatrix B} :=
  (finite_setOf_isBinaryMatrix m n).isCompact

/-- Canonical `Fintype` instance on `{B : Matrix (Fin m) (Fin n) ℝ // IsBinaryMatrix B}`. -/
noncomputable instance instFintypeSubtypeIsBinaryMatrix (m n : ℕ) :
    Fintype {B : Matrix (Fin m) (Fin n) ℝ // IsBinaryMatrix B} :=
  (finite_setOf_isBinaryMatrix m n).fintype

/-- Capacity vector `(G ⊙ B) *ᵥ 1` selected from candidate capacity grid `G` by matrix `B`. -/
def selectedCapacity {n_v n_c : ℕ} (G B : Matrix (Fin n_v) (Fin n_c) ℝ) : Fin n_v → ℝ :=
  (G ⊙ B) *ᵥ 1
lemma selectedCapacity_def {n_v n_c : ℕ} (G B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    selectedCapacity G B = (G ⊙ B) *ᵥ 1 := by rfl
@[simp, grind =] lemma selectedCapacity_apply {n_v n_c : ℕ}
    (G B : Matrix (Fin n_v) (Fin n_c) ℝ) (i : Fin n_v) :
    selectedCapacity G B i = ∑ j : Fin n_c, G i j * B i j := by
  simp [selectedCapacity, Matrix.mulVec, dotProduct]

/-- Hadamard commutativity identity `(B ⊙ G) *ᵥ 1 = selectedCapacity G B`. -/
theorem hadamard_comm_selectedCapacity {n_v n_c : ℕ} (G B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    (B ⊙ G) *ᵥ (1 : Fin n_c → ℝ) = selectedCapacity G B := by
  rw [Matrix.hadamard_comm]
  rfl

/-- Selecting no vertiports (`B = 0`) yields the zero capacity vector. -/
theorem selectedCapacity_zero_right {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ) :
    selectedCapacity G 0 = 0 := by
  ext i
  simp

/-- If every entry in row `i` of `B` vanishes, `selectedCapacity G B i = 0`. -/
theorem selectedCapacity_eq_zero_of_row_eq_zero {n_v n_c : ℕ}
    (G : Matrix (Fin n_v) (Fin n_c) ℝ) {B : Matrix (Fin n_v) (Fin n_c) ℝ} {i : Fin n_v}
    (hz : ∀ j : Fin n_c, B i j = 0) :
    selectedCapacity G B i = 0 := by
  rw [selectedCapacity_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hz j, mul_zero]

/-- Binary selection matrix predicate: `B ∈ {0, 1}^{n_v × n_c}` and `B *ᵥ 1 ≤ 1` (at most one
capacity option is chosen per candidate vertiport). -/
def IsSelectionMatrix {n_v n_c : ℕ} (B : Matrix (Fin n_v) (Fin n_c) ℝ) : Prop :=
  IsBinaryMatrix B ∧ B *ᵥ (1 : Fin n_c → ℝ) ≤ 1
lemma isSelectionMatrix_def {n_v n_c : ℕ} (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    IsSelectionMatrix B = (IsBinaryMatrix B ∧ B *ᵥ (1 : Fin n_c → ℝ) ≤ 1) := by rfl
@[grind =] lemma isSelectionMatrix_iff {n_v n_c : ℕ} {B : Matrix (Fin n_v) (Fin n_c) ℝ} :
    IsSelectionMatrix B ↔ IsBinaryMatrix B ∧ B *ᵥ (1 : Fin n_c → ℝ) ≤ 1 := Iff.rfl

/-- Extract `IsBinaryMatrix B` from `IsSelectionMatrix B`. -/
theorem IsSelectionMatrix.isBinaryMatrix {n_v n_c : ℕ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    (hB : IsSelectionMatrix B) : IsBinaryMatrix B := hB.1

/-- Extract `B *ᵥ 1 ≤ 1` from `IsSelectionMatrix B`. -/
theorem IsSelectionMatrix.mulVec_one_le {n_v n_c : ℕ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    (hB : IsSelectionMatrix B) : B *ᵥ (1 : Fin n_c → ℝ) ≤ 1 := hB.2

/-- The zero matrix is a selection matrix. -/
theorem isSelectionMatrix_zero (n_v n_c : ℕ) :
    IsSelectionMatrix (0 : Matrix (Fin n_v) (Fin n_c) ℝ) :=
  ⟨isBinaryMatrix_zero n_v n_c, fun _ ↦ by simp⟩

/-- The set of `n_v × n_c` selection matrices `{B | IsSelectionMatrix B}` is finite. -/
theorem finite_setOf_isSelectionMatrix (n_v n_c : ℕ) :
    {B : Matrix (Fin n_v) (Fin n_c) ℝ | IsSelectionMatrix B}.Finite :=
  (finite_setOf_isBinaryMatrix n_v n_c).subset fun _ hB ↦ hB.1

/-- The set of `n_v × n_c` selection matrices `{B | IsSelectionMatrix B}` is compact. -/
theorem isCompact_setOf_isSelectionMatrix (n_v n_c : ℕ) :
    IsCompact {B : Matrix (Fin n_v) (Fin n_c) ℝ | IsSelectionMatrix B} :=
  (finite_setOf_isSelectionMatrix n_v n_c).isCompact

/-- Canonical `Fintype` instance on `{B : Matrix (Fin n_v) (Fin n_c) ℝ // IsSelectionMatrix B}`. -/
noncomputable instance instFintypeSubtypeIsSelectionMatrix (n_v n_c : ℕ) :
    Fintype {B : Matrix (Fin n_v) (Fin n_c) ℝ // IsSelectionMatrix B} :=
  (finite_setOf_isSelectionMatrix n_v n_c).fintype

/-- Each row sum `∑ j, B i j` of a selection matrix is at most `1`. -/
theorem IsSelectionMatrix.row_sum_le_one {n_v n_c : ℕ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    (hB : IsSelectionMatrix B) (i : Fin n_v) :
    ∑ j : Fin n_c, B i j ≤ 1 := by
  simpa [Matrix.mulVec, dotProduct] using hB.2 i

/-- Each row sum `∑ j, B i j` of a selection matrix is nonnegative. -/
theorem IsSelectionMatrix.row_sum_nonneg {n_v n_c : ℕ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    (hB : IsSelectionMatrix B) (i : Fin n_v) :
    0 ≤ ∑ j : Fin n_c, B i j :=
  Finset.sum_nonneg fun j _ ↦ hB.isBinaryMatrix.nonneg i j

/-- If `IsSelectionMatrix B` and `B i j = 1`, every other entry `B i j'` (`j' ≠ j`) in row `i`
equals `0`. -/
theorem IsSelectionMatrix.eq_zero_of_eq_one {n_v n_c : ℕ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    (hB : IsSelectionMatrix B) {i : Fin n_v} {j j' : Fin n_c} (hj : B i j = 1) (hne : j' ≠ j) :
    B i j' = 0 := by
  have hsplit : ∑ k : Fin n_c, B i k = B i j + ∑ k ∈ Finset.univ.erase j, B i k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hj'_le : B i j' ≤ ∑ k ∈ Finset.univ.erase j, B i k :=
    Finset.single_le_sum (fun k _ ↦ hB.isBinaryMatrix.nonneg i k)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j'⟩)
  linarith [hB.row_sum_le_one i, hB.isBinaryMatrix.nonneg i j']

/-- If `IsSelectionMatrix B` and `B i j = 1`, then `selectedCapacity G B i = G i j`. -/
theorem IsSelectionMatrix.selectedCapacity_eq_of_eq_one {n_v n_c : ℕ}
    (G : Matrix (Fin n_v) (Fin n_c) ℝ) {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    (hB : IsSelectionMatrix B) {i : Fin n_v} {j : Fin n_c} (hj : B i j = 1) :
    selectedCapacity G B i = G i j := by
  rw [selectedCapacity_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj, mul_one]
  have hrest : ∑ k ∈ Finset.univ.erase j, G i k * B i k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [hB.eq_zero_of_eq_one hj (Finset.mem_erase.mp hk).1, mul_zero]
  linarith

/-- Rowwise dichotomy for a selection matrix `B`: in every row `i`, either all entries vanish or
there is a unique column `j` with `B i j = 1`. -/
theorem IsSelectionMatrix.row_forall_eq_zero_or_existsUnique_eq_one {n_v n_c : ℕ}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} (hB : IsSelectionMatrix B) (i : Fin n_v) :
    (∀ j : Fin n_c, B i j = 0) ∨ ∃! j : Fin n_c, B i j = 1 := by
  by_cases hex : ∃ j : Fin n_c, B i j ≠ 0
  · obtain ⟨j, hj_ne⟩ := hex
    have hj1 : B i j = 1 := (hB.isBinaryMatrix.isBinary i j).eq_one_of_ne_zero hj_ne
    refine Or.inr ⟨j, hj1, fun j' hj'1 ↦ ?_⟩
    by_contra hne
    linarith [hB.eq_zero_of_eq_one hj1 hne]
  · push Not at hex
    exact Or.inl hex

/-- Each row sum `∑ j, B i j` of a selection matrix `B` is either `0` or `1`. -/
theorem IsSelectionMatrix.row_sum_eq_zero_or_one {n_v n_c : ℕ}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} (hB : IsSelectionMatrix B) (i : Fin n_v) :
    (∑ j : Fin n_c, B i j = 0) ∨ (∑ j : Fin n_c, B i j = 1) := by
  rcases hB.row_forall_eq_zero_or_existsUnique_eq_one i with hz | ⟨j, hj1, _⟩
  · exact Or.inl (Finset.sum_eq_zero fun k _ ↦ hz k)
  · right
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj1]
    have hrest : ∑ k ∈ Finset.univ.erase j, B i k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hB.eq_zero_of_eq_one hj1 (Finset.mem_erase.mp hk).1
    linarith

/-- For `IsSelectionMatrix B`, row `i` sums to `0` iff all entries in row `i` vanish. -/
theorem IsSelectionMatrix.row_sum_eq_zero_iff {n_v n_c : ℕ}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} (hB : IsSelectionMatrix B) (i : Fin n_v) :
    ∑ j : Fin n_c, B i j = 0 ↔ ∀ j : Fin n_c, B i j = 0 := by
  refine ⟨fun hsum j ↦ ?_, fun hz ↦ Finset.sum_eq_zero fun j _ ↦ hz j⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hB.isBinaryMatrix.nonneg i k).mp
    hsum j (Finset.mem_univ j)

/-- For `IsSelectionMatrix B`, row `i` sums to `1` iff some entry in row `i` equals `1`. -/
theorem IsSelectionMatrix.row_sum_eq_one_iff {n_v n_c : ℕ}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} (hB : IsSelectionMatrix B) (i : Fin n_v) :
    ∑ j : Fin n_c, B i j = 1 ↔ ∃ j : Fin n_c, B i j = 1 := by
  constructor
  · intro hsum
    rcases hB.row_forall_eq_zero_or_existsUnique_eq_one i with hz | ⟨j, hj1, _⟩
    · linarith [show ∑ j : Fin n_c, B i j = 0 from Finset.sum_eq_zero fun k _ ↦ hz k]
    · exact ⟨j, hj1⟩
  · rintro ⟨j, hj1⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj1]
    have hrest : ∑ k ∈ Finset.univ.erase j, B i k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hB.eq_zero_of_eq_one hj1 (Finset.mem_erase.mp hk).1
    linarith

/-- Every selection matrix `B` induces a discrete capacity vector `selectedCapacity G B`. -/
theorem IsSelectionMatrix.isDiscreteCapacityVec {n_v n_c : ℕ}
    (G : Matrix (Fin n_v) (Fin n_c) ℝ) {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    (hB : IsSelectionMatrix B) :
    IsDiscreteCapacityVec G (selectedCapacity G B) := by
  intro i
  rcases hB.row_forall_eq_zero_or_existsUnique_eq_one i with hz | ⟨j, hj1, _⟩
  · exact Or.inl (selectedCapacity_eq_zero_of_row_eq_zero G hz)
  · exact Or.inr ⟨j, hB.selectedCapacity_eq_of_eq_one G hj1⟩

/-- Exact selection-matrix characterization of discrete capacity vectors: for any capacity grid `G`
and vector `g`, `IsDiscreteCapacityVec G g` holds if and only if `g = selectedCapacity G B` for
some selection matrix `B`. -/
theorem isDiscreteCapacityVec_iff_exists_isSelectionMatrix {n_v n_c : ℕ}
    (G : Matrix (Fin n_v) (Fin n_c) ℝ) (g : Fin n_v → ℝ) :
    IsDiscreteCapacityVec G g ↔
      ∃ B : Matrix (Fin n_v) (Fin n_c) ℝ, IsSelectionMatrix B ∧ g = selectedCapacity G B := by
  constructor
  · intro hg
    classical
    let rowChoice (i : Fin n_v) : Fin n_c → ℝ :=
      if h0 : g i = 0 then 0
      else
        let j₀ := ((hg i).resolve_left h0).choose
        fun j ↦ if j = j₀ then 1 else 0
    let B : Matrix (Fin n_v) (Fin n_c) ℝ := Matrix.of rowChoice
    have hB_sel : IsSelectionMatrix B := by
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · change rowChoice i j = 0 ∨ rowChoice i j = 1
        dsimp only [rowChoice]
        by_cases h0 : g i = 0
        · simp [h0]
        · by_cases hj : j = ((hg i).resolve_left h0).choose <;> simp [h0, hj]
      · change (B *ᵥ 1) i ≤ 1
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, B, Matrix.of_apply, rowChoice]
        split_ifs with h0 <;> simp
    refine ⟨B, hB_sel, ?_⟩
    ext i
    dsimp only [B]
    by_cases h0 : g i = 0
    · have hz : ∀ j : Fin n_c, Matrix.of rowChoice i j = 0 := fun j ↦ by simp [rowChoice, h0]
      rw [h0, selectedCapacity_eq_zero_of_row_eq_zero G hz]
    · set j₀ : Fin n_c := ((hg i).resolve_left h0).choose
      have hj₀_eq : g i = G i j₀ := ((hg i).resolve_left h0).choose_spec
      have hj₀_one : Matrix.of rowChoice i j₀ = 1 := by simp [rowChoice, h0, j₀]
      rw [hj₀_eq, hB_sel.selectedCapacity_eq_of_eq_one G hj₀_one]
  · rintro ⟨B, hB, rfl⟩
    exact hB.isDiscreteCapacityVec G

/-- Under `IsPositiveMatrix G` and `IsSelectionMatrix B`, row `i` of `B` vanishes identically if
and only if `selectedCapacity G B i = 0`. -/
theorem forall_eq_zero_iff_selectedCapacity_eq_zero {n_v n_c : ℕ}
    {G B : Matrix (Fin n_v) (Fin n_c) ℝ} (hG : IsPositiveMatrix G) (hB : IsSelectionMatrix B)
    (i : Fin n_v) :
    (∀ j : Fin n_c, B i j = 0) ↔ selectedCapacity G B i = 0 := by
  refine ⟨selectedCapacity_eq_zero_of_row_eq_zero G, fun hcap ↦ ?_⟩
  rcases hB.row_forall_eq_zero_or_existsUnique_eq_one i with hz | ⟨j, hj1, _⟩
  · exact hz
  · linarith [hB.selectedCapacity_eq_of_eq_one G hj1, hG.pos i j]

/-- Under `IsOrderedCapacityGrid G` and `IsSelectionMatrix B`, `B i j = 1` holds if and only if
`selectedCapacity G B i = G i j`. -/
theorem eq_one_iff_selectedCapacity_eq {n_v n_c : ℕ}
    {G B : Matrix (Fin n_v) (Fin n_c) ℝ} (hG : IsOrderedCapacityGrid G) (hB : IsSelectionMatrix B)
    (i : Fin n_v) (j : Fin n_c) :
    B i j = 1 ↔ selectedCapacity G B i = G i j := by
  refine ⟨hB.selectedCapacity_eq_of_eq_one G, fun hcap ↦ ?_⟩
  rcases hB.row_forall_eq_zero_or_existsUnique_eq_one i with hz | ⟨k, hk1, _⟩
  · rw [selectedCapacity_eq_zero_of_row_eq_zero G hz] at hcap
    linarith [hG.to_isPositiveMatrix.pos i j]
  · obtain rfl : k = j := hG.injective i ((hB.selectedCapacity_eq_of_eq_one G hk1).symm.trans hcap)
    exact hk1

/-- Unique selection-matrix representation under `IsOrderedCapacityGrid G`: every discrete capacity
vector `g` satisfying `IsDiscreteCapacityVec G g` is realized by a unique selection matrix `B`. -/
theorem existsUnique_isSelectionMatrix_of_isDiscreteCapacityVec {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} (hG : IsOrderedCapacityGrid G)
    {g : Fin n_v → ℝ} (hg : IsDiscreteCapacityVec G g) :
    ∃! B : Matrix (Fin n_v) (Fin n_c) ℝ, IsSelectionMatrix B ∧ g = selectedCapacity G B := by
  obtain ⟨B, hB, hBg⟩ := (isDiscreteCapacityVec_iff_exists_isSelectionMatrix G g).mp hg
  refine ⟨B, ⟨hB, hBg⟩, fun B' ⟨hB', hB'g⟩ ↦ ?_⟩
  ext i j
  have hiff : B' i j = 1 ↔ B i j = 1 := by
    rw [eq_one_iff_selectedCapacity_eq hG hB', ← hB'g, hBg,
      ← eq_one_iff_selectedCapacity_eq hG hB]
  rcases hB'.isBinaryMatrix i j with h0' | h1' <;> rcases hB.isBinaryMatrix i j with h0 | h1
  · rw [h0', h0]
  · exfalso; exact zero_ne_one (h0' ▸ hiff.mpr h1)
  · exfalso; exact zero_ne_one (h0 ▸ hiff.mp h1')
  · rw [h1', h1]

end CapacityAndSelection

/-! ### 2. Budget constraints, row-major vectorization, and logical constraints -/

section BudgetVectorizationAndLogical

/-- Total entry sum $\mathbf{1}_m^\top Y \mathbf{1}_n$ of an `m × n` real matrix `Y`. -/
def matrixSum {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (1 : Fin m → ℝ) ⬝ᵥ (Y *ᵥ (1 : Fin n → ℝ))
lemma matrixSum_def {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) :
    matrixSum Y = (1 : Fin m → ℝ) ⬝ᵥ (Y *ᵥ (1 : Fin n → ℝ)) := by rfl
/-- `matrixSum Y` equals the double sum `∑ i, ∑ j, Y i j`. -/
@[simp, grind =] theorem matrixSum_eq_sum {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) :
    matrixSum Y = ∑ i : Fin m, ∑ j : Fin n, Y i j := by
  simp [matrixSum, Matrix.mulVec, dotProduct]

/-- Total vertiport construction and maintenance cost $\mathbf{1}_v^\top (K \odot B) \mathbf{1}_c$
associated with cost matrix `K` and selection matrix `B`. -/
def selectionCost {n_v n_c : ℕ} (K B : Matrix (Fin n_v) (Fin n_c) ℝ) : ℝ :=
  (1 : Fin n_v → ℝ) ⬝ᵥ ((K ⊙ B) *ᵥ (1 : Fin n_c → ℝ))
lemma selectionCost_def {n_v n_c : ℕ} (K B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    selectionCost K B = (1 : Fin n_v → ℝ) ⬝ᵥ ((K ⊙ B) *ᵥ (1 : Fin n_c → ℝ)) := by rfl

/-- `selectionCost K B` agrees with `matrixSum (K ⊙ B)`. -/
theorem selectionCost_eq_matrixSum {n_v n_c : ℕ} (K B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    selectionCost K B = matrixSum (K ⊙ B) := by rfl

/-- `selectionCost K B` equals the double sum `∑ i, ∑ j, K i j * B i j`. -/
@[simp, grind =] theorem selectionCost_eq_sum {n_v n_c : ℕ} (K B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    selectionCost K B = ∑ i : Fin n_v, ∑ j : Fin n_c, K i j * B i j := by
  simp [selectionCost, Matrix.mulVec, dotProduct]

/-- If `K` and `B` are entrywise nonnegative, then `0 ≤ selectionCost K B`. -/
theorem selectionCost_nonneg {n_v n_c : ℕ} {K B : Matrix (Fin n_v) (Fin n_c) ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hB : ∀ i j, 0 ≤ B i j) :
    0 ≤ selectionCost K B := by
  rw [selectionCost_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK i j) (hB i j)

/-- When `IsSelectionMatrix B` and `B i j = 1`, row `i` contributes cost `K i j`. -/
theorem IsSelectionMatrix.selectionCost_row_eq_of_eq_one {n_v n_c : ℕ}
    (K : Matrix (Fin n_v) (Fin n_c) ℝ) {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    (hB : IsSelectionMatrix B) {i : Fin n_v} {j : Fin n_c} (hj : B i j = 1) :
    ∑ j' : Fin n_c, K i j' * B i j' = K i j := by
  simpa using hB.selectedCapacity_eq_of_eq_one K hj

/-- Budget feasibility predicate $\mathbf{1}_v^\top (K \odot B) \mathbf{1}_c \le \gamma$. -/
def IsBudgetFeasible {n_v n_c : ℕ} (K : Matrix (Fin n_v) (Fin n_c) ℝ) (γ : ℝ)
    (B : Matrix (Fin n_v) (Fin n_c) ℝ) : Prop := selectionCost K B ≤ γ
lemma isBudgetFeasible_def {n_v n_c : ℕ} (K : Matrix (Fin n_v) (Fin n_c) ℝ) (γ : ℝ)
    (B : Matrix (Fin n_v) (Fin n_c) ℝ) : IsBudgetFeasible K γ B = (selectionCost K B ≤ γ) := by rfl
@[grind =] lemma isBudgetFeasible_iff {n_v n_c : ℕ} {K : Matrix (Fin n_v) (Fin n_c) ℝ} {γ : ℝ}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} : IsBudgetFeasible K γ B ↔ selectionCost K B ≤ γ := Iff.rfl

/-- Selecting zero vertiports (`B = 0`) is budget-feasible if and only if `0 ≤ γ`. -/
theorem isBudgetFeasible_zero_iff {n_v n_c : ℕ} (K : Matrix (Fin n_v) (Fin n_c) ℝ) (γ : ℝ) :
    IsBudgetFeasible K γ 0 ↔ 0 ≤ γ := by simp [isBudgetFeasible_iff]

/-- Row-major vectorization $\mathrm{vec} : \mathbb{R}^{n_v \times n_c} \to \mathbb{R}^{n_v n_c}$
defined by composing `Matrix.vecRow B` with `finProdFinEquiv.symm`, placing entry `B i j` at flat
0-based index `i.val * n_c + j.val` (1-based index `(i - 1) * n_c + j`). -/
def vecMat {n_v n_c : ℕ} (B : Matrix (Fin n_v) (Fin n_c) ℝ) : Fin (n_v * n_c) → ℝ :=
  Matrix.vecRow B ∘ finProdFinEquiv.symm
lemma vecMat_def {n_v n_c : ℕ} (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    vecMat B = Matrix.vecRow B ∘ finProdFinEquiv.symm := by rfl
lemma vecMat_apply {n_v n_c : ℕ} (B : Matrix (Fin n_v) (Fin n_c) ℝ) (k : Fin (n_v * n_c)) :
    vecMat B k = B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Evaluating `vecMat B` at `finProdFinEquiv (i, j)` recovers `B i j`. -/
@[simp, grind =] theorem vecMat_finProdFinEquiv {n_v n_c : ℕ} (B : Matrix (Fin n_v) (Fin n_c) ℝ)
    (i : Fin n_v) (j : Fin n_c) : vecMat B (finProdFinEquiv (i, j)) = B i j := by simp [vecMat]

@[simp, grind =] lemma vecMat_zero (n_v n_c : ℕ) :
    vecMat (0 : Matrix (Fin n_v) (Fin n_c) ℝ) = 0 := by rfl
@[simp, grind =] lemma vecMat_add {n_v n_c : ℕ} (B₁ B₂ : Matrix (Fin n_v) (Fin n_c) ℝ) :
    vecMat (B₁ + B₂) = vecMat B₁ + vecMat B₂ := by rfl
@[simp, grind =] lemma vecMat_smul {n_v n_c : ℕ} (c : ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    vecMat (c • B) = c • vecMat B := by rfl

/-- Inverse of `vecMat`, reshaping a flat vector `v : Fin (n_v * n_c) → ℝ` into a row-major
`n_v × n_c` matrix. -/
def unvecMat {n_v n_c : ℕ} (v : Fin (n_v * n_c) → ℝ) : Matrix (Fin n_v) (Fin n_c) ℝ :=
  Matrix.unvecRow (v ∘ finProdFinEquiv)
lemma unvecMat_def {n_v n_c : ℕ} (v : Fin (n_v * n_c) → ℝ) :
    unvecMat v = Matrix.unvecRow (v ∘ finProdFinEquiv) := by rfl
@[simp, grind =] lemma unvecMat_apply {n_v n_c : ℕ} (v : Fin (n_v * n_c) → ℝ)
    (i : Fin n_v) (j : Fin n_c) : unvecMat v i j = v (finProdFinEquiv (i, j)) := by rfl

@[simp, grind =] lemma unvecMat_vecMat {n_v n_c : ℕ} (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    unvecMat (vecMat B) = B := by ext i j; simp

@[simp, grind =] lemma vecMat_unvecMat {n_v n_c : ℕ} (v : Fin (n_v * n_c) → ℝ) :
    vecMat (unvecMat v) = v := by
  ext k
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp

/-- Row-major vectorization bundled as an `ℝ`-linear equivalence
`Matrix (Fin n_v) (Fin n_c) ℝ ≃ₗ[ℝ] (Fin (n_v * n_c) → ℝ)`. -/
def vecMatLinearEquiv (n_v n_c : ℕ) :
    Matrix (Fin n_v) (Fin n_c) ℝ ≃ₗ[ℝ] (Fin (n_v * n_c) → ℝ) where
  toFun := vecMat
  invFun := unvecMat
  map_add' := vecMat_add
  map_smul' := vecMat_smul
  left_inv := unvecMat_vecMat
  right_inv := vecMat_unvecMat
lemma vecMatLinearEquiv_def (n_v n_c : ℕ) :
    vecMatLinearEquiv n_v n_c =
      { toFun := vecMat, invFun := unvecMat,
        map_add' := vecMat_add, map_smul' := vecMat_smul,
        left_inv := unvecMat_vecMat, right_inv := vecMat_unvecMat } := by rfl
@[simp, grind =] lemma vecMatLinearEquiv_apply {n_v n_c : ℕ} (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    vecMatLinearEquiv n_v n_c B = vecMat B := by rfl
@[simp, grind =] lemma vecMatLinearEquiv_symm_apply {n_v n_c : ℕ} (v : Fin (n_v * n_c) → ℝ) :
    (vecMatLinearEquiv n_v n_c).symm v = unvecMat v := by rfl

/-- `vecMat B` is a binary vector if and only if `B` is a binary matrix. -/
theorem isBinaryVec_vecMat_iff {n_v n_c : ℕ} {B : Matrix (Fin n_v) (Fin n_c) ℝ} :
    Optimization.IsBinaryVec (vecMat B) ↔ IsBinaryMatrix B := by
  constructor
  · intro h i j
    simpa using h (finProdFinEquiv (i, j))
  · intro h k
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    simpa using h i j

/-- Explicit 0-indexed row-major stride of `vecMat`: `finProdFinEquiv (i, j)` has value
`i.val * n_c + j.val`, where `vecMat B` stores `B i j`. -/
theorem vecMat_index_val {n_v n_c : ℕ} (B : Matrix (Fin n_v) (Fin n_c) ℝ)
    (i : Fin n_v) (j : Fin n_c) :
    (finProdFinEquiv (i, j)).val = i.val * n_c + j.val ∧
      vecMat B (finProdFinEquiv (i, j)) = B i j :=
  ⟨by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm], vecMat_finProdFinEquiv B i j⟩

/-- On square dimensions `n_v = n_c`, the stride `i * n_v + j` and the row-major stride
`i * n_c + j` coincide and both equal `(finProdFinEquiv (i, j)).val`. -/
theorem vecMat_square_index_eq {n_v n_c : ℕ} (h : n_v = n_c) (i : Fin n_v) (j : Fin n_c) :
    i.val * n_v + j.val = (finProdFinEquiv (i, j)).val := by
  subst h
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- Witness that the stride formula `(i - 1) * n_v + j` (using `n_v` in place of `n_c`) both
collides on rectangular `(n_v, n_c) = (2, 3)` — preventing any flat vector `v : Fin (2 * 3) → ℝ`
from realizing all entries of a genuine selection matrix `B` — and overflows `n_v * n_c` on
`(n_v, n_c) = (3, 2)`. -/
theorem vec_stride_typo_collision_and_oob :
    (∃ B : Matrix (Fin 2) (Fin 3) ℝ, IsSelectionMatrix B ∧
      ¬ ∃ v : Fin (2 * 3) → ℝ, ∀ (i : Fin 2) (j : Fin 3)
        (h : i.val * 2 + j.val < 2 * 3), v ⟨i.val * 2 + j.val, h⟩ = B i j) ∧
    (∃ (i : Fin 3) (j : Fin 2), 3 * 2 < ((i.val + 1) - 1) * 3 + (j.val + 1)) := by
  refine ⟨?_, ⟨(2 : Fin 3), (1 : Fin 2), by omega⟩⟩
  let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 else 0
  have hB : IsSelectionMatrix B := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [B, Matrix.of_apply]
      split_ifs <;> simp
    · fin_cases i <;> simp [B, Matrix.mulVec, dotProduct]
  refine ⟨B, hB, fun ⟨v, hv⟩ ↦ ?_⟩
  have h02 := hv (0 : Fin 2) (2 : Fin 3) (by omega)
  have h10 := hv (1 : Fin 2) (0 : Fin 3) (by omega)
  have hidx : (⟨(0 : Fin 2).val * 2 + (2 : Fin 3).val, by omega⟩ : Fin 6) =
      ⟨(1 : Fin 2).val * 2 + (0 : Fin 3).val, by omega⟩ := by ext; simp
  rw [hidx] at h02
  have hB02 : B 0 2 = 1 := by simp [B]
  have hB10 : B 1 0 = 0 := by simp [B]
  linarith

/-- Linear logical constraint predicate $A\,\mathrm{vec}(B) \le b$ on a matrix `B`. -/
def IsLogicalFeasible {n_b n_v n_c : ℕ} (A : Matrix (Fin n_b) (Fin (n_v * n_c)) ℝ)
    (b : Fin n_b → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ) : Prop := A *ᵥ vecMat B ≤ b
lemma isLogicalFeasible_def {n_b n_v n_c : ℕ} (A : Matrix (Fin n_b) (Fin (n_v * n_c)) ℝ)
    (b : Fin n_b → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    IsLogicalFeasible A b B = (A *ᵥ vecMat B ≤ b) := by rfl
@[grind =] lemma isLogicalFeasible_iff {n_b n_v n_c : ℕ}
    {A : Matrix (Fin n_b) (Fin (n_v * n_c)) ℝ} {b : Fin n_b → ℝ}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} : IsLogicalFeasible A b B ↔ A *ᵥ vecMat B ≤ b := Iff.rfl

/-- `IsLogicalFeasible A b B` is equivalent to membership of `vecMat B` in
`Matrix.matrixPolyhedron A b`. -/
theorem isLogicalFeasible_iff_mem_matrixPolyhedron {n_b n_v n_c : ℕ}
    {A : Matrix (Fin n_b) (Fin (n_v * n_c)) ℝ} {b : Fin n_b → ℝ}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} :
    IsLogicalFeasible A b B ↔ vecMat B ∈ Matrix.matrixPolyhedron A b := Iff.rfl

/-- Constraint matrix with rows `(1, 1, 1, 1)` and `(-1, -1, -1, -1)` enforcing exact selection of
one vertiport among two candidates with two capacity options (`n_v = n_c = 2`). -/
def example2A : Matrix (Fin 2) (Fin (2 * 2)) ℝ :=
  Matrix.of ![![1, 1, 1, 1], ![-1, -1, -1, -1]]
lemma example2A_def : example2A = Matrix.of ![![1, 1, 1, 1], ![-1, -1, -1, -1]] := by rfl

/-- Right-hand side vector `![1, -1]` paired with `example2A`. -/
def example2b : Fin 2 → ℝ := ![1, -1]
lemma example2b_def : example2b = ![1, -1] := by rfl

/-- For any `2 × 2` real matrix `B`, `IsLogicalFeasible example2A example2b B` holds if and only
if `B 0 0 + B 0 1 + B 1 0 + B 1 1 = 1`. -/
theorem isLogicalFeasible_example2_iff (B : Matrix (Fin 2) (Fin 2) ℝ) :
    IsLogicalFeasible example2A example2b B ↔ B 0 0 + B 0 1 + B 1 0 + B 1 1 = 1 := by
  rw [isLogicalFeasible_iff, Pi.le_def, Fin.forall_fin_two]
  change (∑ k : Fin (2 * 2), example2A 0 k * vecMat B k ≤ 1 ∧
    ∑ k : Fin (2 * 2), example2A 1 k * vecMat B k ≤ -1) ↔ _
  rw [← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, vecMat_finProdFinEquiv]
  have ha00 : example2A 0 (finProdFinEquiv (0, 0)) = 1 := by simp [example2A, finProdFinEquiv]
  have ha01 : example2A 0 (finProdFinEquiv (0, 1)) = 1 := by simp [example2A, finProdFinEquiv]
  have ha02 : example2A 0 (finProdFinEquiv (1, 0)) = 1 := by simp [example2A, finProdFinEquiv]
  have ha03 : example2A 0 (finProdFinEquiv (1, 1)) = 1 := by simp [example2A, finProdFinEquiv]
  have ha10 : example2A 1 (finProdFinEquiv (0, 0)) = -1 := by simp [example2A, finProdFinEquiv]
  have ha11 : example2A 1 (finProdFinEquiv (0, 1)) = -1 := by simp [example2A, finProdFinEquiv]
  have ha12 : example2A 1 (finProdFinEquiv (1, 0)) = -1 := by simp [example2A, finProdFinEquiv]
  have ha13 : example2A 1 (finProdFinEquiv (1, 1)) = -1 := by simp [example2A, finProdFinEquiv]
  rw [ha00, ha01, ha02, ha03, ha10, ha11, ha12, ha13]
  refine ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- For a `2 × 2` selection matrix `B`, `IsLogicalFeasible example2A example2b B` holds if and only
if one and only one of the two candidate vertiports is selected. -/
theorem isLogicalFeasible_example2_selection_iff {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsSelectionMatrix B) :
    IsLogicalFeasible example2A example2b B ↔
      (∑ j : Fin 2, B 0 j = 1 ∧ ∑ j : Fin 2, B 1 j = 0) ∨
        (∑ j : Fin 2, B 0 j = 0 ∧ ∑ j : Fin 2, B 1 j = 1) := by
  rw [isLogicalFeasible_example2_iff, add_assoc (B 0 0 + B 0 1)]
  have hr0 := hB.row_sum_eq_zero_or_one 0
  have hr1 := hB.row_sum_eq_zero_or_one 1
  simp only [Fin.sum_univ_two] at hr0 hr1 ⊢
  rcases hr0 with h0 | h0 <;> rcases hr1 with h1 | h1 <;> norm_num [h0, h1]

/-- Predicate asserting that candidate vertiport `i` is selected (some capacity option `j` has
`B i j = 1`). -/
def IsVertiportSelected {n_v n_c : ℕ} (B : Matrix (Fin n_v) (Fin n_c) ℝ) (i : Fin n_v) : Prop :=
  ∃ j : Fin n_c, B i j = 1
lemma isVertiportSelected_def {n_v n_c : ℕ} (B : Matrix (Fin n_v) (Fin n_c) ℝ) (i : Fin n_v) :
    IsVertiportSelected B i = ∃ j : Fin n_c, B i j = 1 := by rfl
@[grind =] lemma isVertiportSelected_iff {n_v n_c : ℕ} {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    {i : Fin n_v} : IsVertiportSelected B i ↔ ∃ j : Fin n_c, B i j = 1 := Iff.rfl

/-- For `IsSelectionMatrix B`, `IsVertiportSelected B i` holds iff `∑ j, B i j = 1`. -/
theorem IsSelectionMatrix.isVertiportSelected_iff_row_sum_eq_one {n_v n_c : ℕ}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} (hB : IsSelectionMatrix B) (i : Fin n_v) :
    IsVertiportSelected B i ↔ ∑ j : Fin n_c, B i j = 1 :=
  (hB.row_sum_eq_one_iff i).symm

/-- Flat row-indicator vector in `Fin (n_v * n_c) → ℝ` taking value `1` on coordinates of row `i₀`
and `0` elsewhere. -/
def vertiportRowIndicator {n_v n_c : ℕ} (i₀ : Fin n_v) : Fin (n_v * n_c) → ℝ :=
  fun k ↦ if (finProdFinEquiv.symm k).1 = i₀ then 1 else 0
lemma vertiportRowIndicator_def {n_v n_c : ℕ} (i₀ : Fin n_v) :
    vertiportRowIndicator (n_c := n_c) i₀ =
      fun k ↦ if (finProdFinEquiv.symm k).1 = i₀ then 1 else 0 := by rfl
@[grind =] lemma vertiportRowIndicator_apply {n_v n_c : ℕ} (i₀ : Fin n_v)
    (k : Fin (n_v * n_c)) :
    vertiportRowIndicator (n_c := n_c) i₀ k =
      if (finProdFinEquiv.symm k).1 = i₀ then 1 else 0 := by rfl

/-- Dot product of `vertiportRowIndicator i₀` with `vecMat B` equals the row sum `∑ j, B i₀ j`. -/
theorem vertiportRowIndicator_dotProduct_vecMat {n_v n_c : ℕ} (i₀ : Fin n_v)
    (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    vertiportRowIndicator i₀ ⬝ᵥ vecMat B = ∑ j : Fin n_c, B i₀ j := by
  change ∑ k : Fin (n_v * n_c), vertiportRowIndicator i₀ k * vecMat B k = ∑ j : Fin n_c, B i₀ j
  rw [← finProdFinEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, vertiportRowIndicator_apply, Equiv.symm_apply_apply,
    vecMat_finProdFinEquiv, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i₀))

/-- Two-location logical rule requiring that both candidate vertiports `i₁` and `i₂` are
selected. -/
def BothSelected {n_v n_c : ℕ} (i₁ i₂ : Fin n_v) (B : Matrix (Fin n_v) (Fin n_c) ℝ) : Prop :=
  IsVertiportSelected B i₁ ∧ IsVertiportSelected B i₂
lemma bothSelected_def {n_v n_c : ℕ} (i₁ i₂ : Fin n_v) (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    BothSelected i₁ i₂ B = (IsVertiportSelected B i₁ ∧ IsVertiportSelected B i₂) := by rfl
@[grind =] lemma bothSelected_iff {n_v n_c : ℕ} {i₁ i₂ : Fin n_v}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} :
    BothSelected i₁ i₂ B ↔ IsVertiportSelected B i₁ ∧ IsVertiportSelected B i₂ := Iff.rfl

/-- Two-location logical rule requiring that at least one of candidate vertiports `i₁` and `i₂` is
selected. -/
def AtLeastOneSelected {n_v n_c : ℕ} (i₁ i₂ : Fin n_v) (B : Matrix (Fin n_v) (Fin n_c) ℝ) : Prop :=
  IsVertiportSelected B i₁ ∨ IsVertiportSelected B i₂
lemma atLeastOneSelected_def {n_v n_c : ℕ} (i₁ i₂ : Fin n_v) (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    AtLeastOneSelected i₁ i₂ B = (IsVertiportSelected B i₁ ∨ IsVertiportSelected B i₂) := by rfl
@[grind =] lemma atLeastOneSelected_iff {n_v n_c : ℕ} {i₁ i₂ : Fin n_v}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} :
    AtLeastOneSelected i₁ i₂ B ↔ IsVertiportSelected B i₁ ∨ IsVertiportSelected B i₂ := Iff.rfl

/-- Two-location logical rule requiring that one and only one of candidate vertiports `i₁` and
`i₂` is selected. -/
def ExactlyOneSelected {n_v n_c : ℕ} (i₁ i₂ : Fin n_v) (B : Matrix (Fin n_v) (Fin n_c) ℝ) : Prop :=
  (IsVertiportSelected B i₁ ∧ ¬ IsVertiportSelected B i₂) ∨
    (¬ IsVertiportSelected B i₁ ∧ IsVertiportSelected B i₂)
lemma exactlyOneSelected_def {n_v n_c : ℕ} (i₁ i₂ : Fin n_v) (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    ExactlyOneSelected i₁ i₂ B =
      ((IsVertiportSelected B i₁ ∧ ¬ IsVertiportSelected B i₂) ∨
        (¬ IsVertiportSelected B i₁ ∧ IsVertiportSelected B i₂)) := by rfl
@[grind =] lemma exactlyOneSelected_iff {n_v n_c : ℕ} {i₁ i₂ : Fin n_v}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} :
    ExactlyOneSelected i₁ i₂ B ↔
      (IsVertiportSelected B i₁ ∧ ¬ IsVertiportSelected B i₂) ∨
        (¬ IsVertiportSelected B i₁ ∧ IsVertiportSelected B i₂) := Iff.rfl

/-- Single-row linear constraint matrix encoding `BothSelected i₁ i₂ B` via
`-(∑_j B_{i₁, j} + ∑_j B_{i₂, j}) ≤ -2`. -/
def bothSelectedA {n_v n_c : ℕ} (i₁ i₂ : Fin n_v) : Matrix (Fin 1) (Fin (n_v * n_c)) ℝ :=
  Matrix.of fun _ ↦ -(vertiportRowIndicator i₁ + vertiportRowIndicator i₂)
lemma bothSelectedA_def {n_v n_c : ℕ} (i₁ i₂ : Fin n_v) :
    bothSelectedA (n_c := n_c) i₁ i₂ =
      Matrix.of fun _ ↦ -(vertiportRowIndicator i₁ + vertiportRowIndicator i₂) := by rfl

/-- Right-hand side `![-2]` paired with `bothSelectedA`. -/
def bothSelectedb : Fin 1 → ℝ := ![-2]
lemma bothSelectedb_def : bothSelectedb = ![-2] := by rfl

/-- Single-row linear constraint matrix encoding `AtLeastOneSelected i₁ i₂ B` via
`-(∑_j B_{i₁, j} + ∑_j B_{i₂, j}) ≤ -1`. -/
def atLeastOneSelectedA {n_v n_c : ℕ} (i₁ i₂ : Fin n_v) : Matrix (Fin 1) (Fin (n_v * n_c)) ℝ :=
  Matrix.of fun _ ↦ -(vertiportRowIndicator i₁ + vertiportRowIndicator i₂)
lemma atLeastOneSelectedA_def {n_v n_c : ℕ} (i₁ i₂ : Fin n_v) :
    atLeastOneSelectedA (n_c := n_c) i₁ i₂ =
      Matrix.of fun _ ↦ -(vertiportRowIndicator i₁ + vertiportRowIndicator i₂) := by rfl

/-- Right-hand side `![-1]` paired with `atLeastOneSelectedA`. -/
def atLeastOneSelectedb : Fin 1 → ℝ := ![-1]
lemma atLeastOneSelectedb_def : atLeastOneSelectedb = ![-1] := by rfl

/-- Two-row linear constraint matrix encoding `ExactlyOneSelected i₁ i₂ B` via
`∑_j B_{i₁, j} + ∑_j B_{i₂, j} ≤ 1` and `-(∑_j B_{i₁, j} + ∑_j B_{i₂, j}) ≤ -1`. -/
def exactlyOneSelectedA {n_v n_c : ℕ} (i₁ i₂ : Fin n_v) : Matrix (Fin 2) (Fin (n_v * n_c)) ℝ :=
  Matrix.of ![vertiportRowIndicator i₁ + vertiportRowIndicator i₂,
    -(vertiportRowIndicator i₁ + vertiportRowIndicator i₂)]
lemma exactlyOneSelectedA_def {n_v n_c : ℕ} (i₁ i₂ : Fin n_v) :
    exactlyOneSelectedA (n_c := n_c) i₁ i₂ =
      Matrix.of ![vertiportRowIndicator i₁ + vertiportRowIndicator i₂,
        -(vertiportRowIndicator i₁ + vertiportRowIndicator i₂)] := by rfl

/-- Right-hand side `![1, -1]` paired with `exactlyOneSelectedA`. -/
def exactlyOneSelectedb : Fin 2 → ℝ := ![1, -1]
lemma exactlyOneSelectedb_def : exactlyOneSelectedb = ![1, -1] := by rfl

/-- On `(n_v, n_c) = (2, 2)` at locations `0` and `1`, `exactlyOneSelectedA 0 1` coincides with
`example2A`. -/
theorem exactlyOneSelectedA_fin_two_eq_example2A :
    exactlyOneSelectedA (n_c := 2) (0 : Fin 2) (1 : Fin 2) = example2A := by
  ext r k
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [exactlyOneSelectedA, example2A, vertiportRowIndicator, finProdFinEquiv, Fin.divNat]

/-- Exact linear characterization of `BothSelected`: for any selection matrix `B`,
`IsLogicalFeasible (bothSelectedA i₁ i₂) bothSelectedb B` holds iff `BothSelected i₁ i₂ B`. -/
theorem isLogicalFeasible_bothSelected_iff {n_v n_c : ℕ} (i₁ i₂ : Fin n_v)
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} (hB : IsSelectionMatrix B) :
    IsLogicalFeasible (bothSelectedA i₁ i₂) bothSelectedb B ↔ BothSelected i₁ i₂ B := by
  rw [isLogicalFeasible_iff, bothSelected_iff,
    hB.isVertiportSelected_iff_row_sum_eq_one i₁,
    hB.isVertiportSelected_iff_row_sum_eq_one i₂, Pi.le_def, Fin.forall_fin_one]
  change (-(vertiportRowIndicator i₁ + vertiportRowIndicator i₂)) ⬝ᵥ vecMat B ≤ -2 ↔ _
  rw [neg_dotProduct, add_dotProduct, vertiportRowIndicator_dotProduct_vecMat,
    vertiportRowIndicator_dotProduct_vecMat]
  rcases hB.row_sum_eq_zero_or_one i₁ with h1 | h1 <;>
    rcases hB.row_sum_eq_zero_or_one i₂ with h2 | h2 <;> norm_num [h1, h2]

/-- Exact linear characterization of `AtLeastOneSelected`: for any selection matrix `B`,
`IsLogicalFeasible (atLeastOneSelectedA i₁ i₂) atLeastOneSelectedb B` holds iff
`AtLeastOneSelected i₁ i₂ B`. -/
theorem isLogicalFeasible_atLeastOneSelected_iff {n_v n_c : ℕ} (i₁ i₂ : Fin n_v)
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} (hB : IsSelectionMatrix B) :
    IsLogicalFeasible (atLeastOneSelectedA i₁ i₂) atLeastOneSelectedb B ↔
      AtLeastOneSelected i₁ i₂ B := by
  rw [isLogicalFeasible_iff, atLeastOneSelected_iff,
    hB.isVertiportSelected_iff_row_sum_eq_one i₁,
    hB.isVertiportSelected_iff_row_sum_eq_one i₂, Pi.le_def, Fin.forall_fin_one]
  change (-(vertiportRowIndicator i₁ + vertiportRowIndicator i₂)) ⬝ᵥ vecMat B ≤ -1 ↔ _
  rw [neg_dotProduct, add_dotProduct, vertiportRowIndicator_dotProduct_vecMat,
    vertiportRowIndicator_dotProduct_vecMat]
  rcases hB.row_sum_eq_zero_or_one i₁ with h1 | h1 <;>
    rcases hB.row_sum_eq_zero_or_one i₂ with h2 | h2 <;> norm_num [h1, h2]

/-- Exact linear characterization of `ExactlyOneSelected`: for any selection matrix `B`,
`IsLogicalFeasible (exactlyOneSelectedA i₁ i₂) exactlyOneSelectedb B` holds iff
`ExactlyOneSelected i₁ i₂ B`. -/
theorem isLogicalFeasible_exactlyOneSelected_iff {n_v n_c : ℕ} (i₁ i₂ : Fin n_v)
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} (hB : IsSelectionMatrix B) :
    IsLogicalFeasible (exactlyOneSelectedA i₁ i₂) exactlyOneSelectedb B ↔
      ExactlyOneSelected i₁ i₂ B := by
  rw [isLogicalFeasible_iff, exactlyOneSelected_iff,
    hB.isVertiportSelected_iff_row_sum_eq_one i₁,
    hB.isVertiportSelected_iff_row_sum_eq_one i₂, Pi.le_def, Fin.forall_fin_two]
  change (vertiportRowIndicator i₁ + vertiportRowIndicator i₂) ⬝ᵥ vecMat B ≤ 1 ∧
      (-(vertiportRowIndicator i₁ + vertiportRowIndicator i₂)) ⬝ᵥ vecMat B ≤ -1 ↔ _
  rw [neg_dotProduct, add_dotProduct, vertiportRowIndicator_dotProduct_vecMat,
    vertiportRowIndicator_dotProduct_vecMat]
  rcases hB.row_sum_eq_zero_or_one i₁ with h1 | h1 <;>
    rcases hB.row_sum_eq_zero_or_one i₂ with h2 | h2 <;> norm_num [h1, h2]

end BudgetVectorizationAndLogical

/-! ### 3. Big-$M$ bilinear product linearization -/

section BigMBilinearLinearization

/-- Bilinear capacity-delay product conditions on `(δ, q, B, g)` for candidate capacity grid `G`:
`δ = g ⬝ᵥ q`, `g = selectedCapacity G B`, `IsSelectionMatrix B`, and `0 ≤ q`. -/
def IsBilinearProductEq {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ)
    (δ : ℝ) (q : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ) (g : Fin n_v → ℝ) : Prop :=
  δ = g ⬝ᵥ q ∧ g = selectedCapacity G B ∧ IsSelectionMatrix B ∧ 0 ≤ q
lemma isBilinearProductEq_def {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ)
    (δ : ℝ) (q : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ) (g : Fin n_v → ℝ) :
    IsBilinearProductEq G δ q B g =
      (δ = g ⬝ᵥ q ∧ g = selectedCapacity G B ∧ IsSelectionMatrix B ∧ 0 ≤ q) := by rfl
@[grind =] lemma isBilinearProductEq_iff {n_v n_c : ℕ} {G : Matrix (Fin n_v) (Fin n_c) ℝ}
    {δ : ℝ} {q : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ} {g : Fin n_v → ℝ} :
    IsBilinearProductEq G δ q B g ↔
      δ = g ⬝ᵥ q ∧ g = selectedCapacity G B ∧ IsSelectionMatrix B ∧ 0 ≤ q := Iff.rfl

/-- Expanded equivalence unfolding `selectedCapacity` and `IsSelectionMatrix` inside
`IsBilinearProductEq`. -/
theorem isBilinearProductEq_expanded_iff {n_v n_c : ℕ} {G : Matrix (Fin n_v) (Fin n_c) ℝ}
    {δ : ℝ} {q : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ} {g : Fin n_v → ℝ} :
    IsBilinearProductEq G δ q B g ↔
      δ = g ⬝ᵥ q ∧ g = (G ⊙ B) *ᵥ (1 : Fin n_c → ℝ) ∧
        IsBinaryMatrix B ∧ B *ᵥ (1 : Fin n_c → ℝ) ≤ 1 ∧ 0 ≤ q := by
  simp [IsBilinearProductEq, selectedCapacity, IsSelectionMatrix, and_assoc]

/-- Eliminating `g` from `∃ g, IsBilinearProductEq G δ q B g` yields
`δ = selectedCapacity G B ⬝ᵥ q ∧ IsSelectionMatrix B ∧ 0 ≤ q`. -/
theorem exists_isBilinearProductEq_iff {n_v n_c : ℕ} {G : Matrix (Fin n_v) (Fin n_c) ℝ}
    {δ : ℝ} {q : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ} :
    (∃ g : Fin n_v → ℝ, IsBilinearProductEq G δ q B g) ↔
      δ = selectedCapacity G B ⬝ᵥ q ∧ IsSelectionMatrix B ∧ 0 ≤ q := by
  constructor
  · rintro ⟨g, rfl, rfl, hB, hq⟩
    exact ⟨rfl, hB, hq⟩
  · rintro ⟨hδ, hB, hq⟩
    exact ⟨selectedCapacity G B, hδ, rfl, hB, hq⟩

/-- Big-$M$ linearized product conditions on `(δ, q, B, Y)` with parameter `μ : ℝ`:
`δ = matrixSum Y`, `0 ≤ Y ≤ μ B` entrywise, `IsSelectionMatrix B`,
`0 ≤ G_{ij} q_i - Y_{ij} ≤ μ (1 - B_{ij})` entrywise, and `0 ≤ q`. -/
def IsLinearizedProductEq {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ) (μ : ℝ)
    (δ : ℝ) (q : Fin n_v → ℝ) (B Y : Matrix (Fin n_v) (Fin n_c) ℝ) : Prop :=
  δ = matrixSum Y ∧
    (∀ i j, 0 ≤ Y i j) ∧ (∀ i j, Y i j ≤ μ * B i j) ∧
    IsSelectionMatrix B ∧
    (∀ i j, 0 ≤ G i j * q i - Y i j) ∧ (∀ i j, G i j * q i - Y i j ≤ μ * (1 - B i j)) ∧
    0 ≤ q
lemma isLinearizedProductEq_def {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ) (μ : ℝ)
    (δ : ℝ) (q : Fin n_v → ℝ) (B Y : Matrix (Fin n_v) (Fin n_c) ℝ) :
    IsLinearizedProductEq G μ δ q B Y =
      (δ = matrixSum Y ∧ (∀ i j, 0 ≤ Y i j) ∧ (∀ i j, Y i j ≤ μ * B i j) ∧ IsSelectionMatrix B ∧
        (∀ i j, 0 ≤ G i j * q i - Y i j) ∧
        (∀ i j, G i j * q i - Y i j ≤ μ * (1 - B i j)) ∧ 0 ≤ q) := by rfl
@[grind =] lemma isLinearizedProductEq_iff {n_v n_c : ℕ} {G : Matrix (Fin n_v) (Fin n_c) ℝ}
    {μ δ : ℝ} {q : Fin n_v → ℝ} {B Y : Matrix (Fin n_v) (Fin n_c) ℝ} :
    IsLinearizedProductEq G μ δ q B Y ↔
      δ = matrixSum Y ∧ (∀ i j, 0 ≤ Y i j) ∧ (∀ i j, Y i j ≤ μ * B i j) ∧ IsSelectionMatrix B ∧
        (∀ i j, 0 ≤ G i j * q i - Y i j) ∧
        (∀ i j, G i j * q i - Y i j ≤ μ * (1 - B i j)) ∧ 0 ≤ q := Iff.rfl

/-- Outer-product formulation of `IsLinearizedProductEq` matching
`0 ≤ G ⊙ (q 1_cᵀ) - Y ≤ μ • (1_v 1_cᵀ - B)` entrywise. -/
theorem isLinearizedProductEq_vecMulVec_iff {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} {μ δ : ℝ} {q : Fin n_v → ℝ}
    {B Y : Matrix (Fin n_v) (Fin n_c) ℝ} :
    IsLinearizedProductEq G μ δ q B Y ↔
      δ = (1 : Fin n_v → ℝ) ⬝ᵥ (Y *ᵥ (1 : Fin n_c → ℝ)) ∧
        (∀ i j, 0 ≤ Y i j) ∧ (∀ i j, Y i j ≤ μ * B i j) ∧
        IsBinaryMatrix B ∧ B *ᵥ (1 : Fin n_c → ℝ) ≤ 1 ∧
        (∀ i j, 0 ≤ (G ⊙ Matrix.vecMulVec q (1 : Fin n_c → ℝ) - Y) i j) ∧
        (∀ i j, (G ⊙ Matrix.vecMulVec q (1 : Fin n_c → ℝ) - Y) i j ≤
          (μ • (Matrix.vecMulVec (1 : Fin n_v → ℝ) (1 : Fin n_c → ℝ) - B)) i j) ∧
        0 ≤ q := by
  simp only [isLinearizedProductEq_iff, matrixSum_def, isSelectionMatrix_iff,
    Matrix.sub_apply, Matrix.hadamard_apply, Matrix.vecMulVec_apply, Pi.one_apply, mul_one,
    Matrix.smul_apply, smul_eq_mul, and_assoc]

/-- Entrywise McCormick equivalence: `IsLinearizedProductEq G μ δ q B Y` holds if and only if
`δ = matrixSum Y`, `IsSelectionMatrix B`, `0 ≤ q`, and every entry `(i, j)` satisfies
`Optimization.IsMcCormickBinaryProduct μ (G i j * q i) (B i j) (Y i j)`. -/
theorem isLinearizedProductEq_iff_isMcCormickBinaryProduct {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} {μ δ : ℝ} {q : Fin n_v → ℝ}
    {B Y : Matrix (Fin n_v) (Fin n_c) ℝ} :
    IsLinearizedProductEq G μ δ q B Y ↔
      δ = matrixSum Y ∧ IsSelectionMatrix B ∧ 0 ≤ q ∧
        ∀ i j, Optimization.IsMcCormickBinaryProduct μ (G i j * q i) (B i j) (Y i j) := by
  rw [isLinearizedProductEq_iff]
  constructor
  · rintro ⟨hδ, hY0, hYμ, hB, hGY0, hGYμ, hq⟩
    refine ⟨hδ, hB, hq, fun i j ↦ ?_⟩
    rw [Optimization.isMcCormickBinaryProduct_iff]
    exact ⟨hY0 i j, hYμ i j, by linarith [hGY0 i j], by linarith [hGYμ i j]⟩
  · rintro ⟨hδ, hB, hq, hmcc⟩
    refine ⟨hδ, fun i j ↦ (hmcc i j).nonneg, fun i j ↦ (hmcc i j).le_mul, hB,
      fun i j ↦ by linarith [(hmcc i j).le_left],
      fun i j ↦ by linarith [(hmcc i j).lower_bound], hq⟩

/-- Canonical auxiliary matrix `Y` with entries `Y_{ij} = G_{ij} q_i B_{ij}` realizing the
entrywise product of capacity, delay, and binary selection. -/
def bilinearAuxMatrix {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ)
    (q : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ) : Matrix (Fin n_v) (Fin n_c) ℝ :=
  Matrix.of fun i j ↦ G i j * q i * B i j
lemma bilinearAuxMatrix_def {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ)
    (q : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    bilinearAuxMatrix G q B = Matrix.of fun i j ↦ G i j * q i * B i j := by rfl
@[grind =] lemma bilinearAuxMatrix_apply {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ)
    (q : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ) (i : Fin n_v) (j : Fin n_c) :
    bilinearAuxMatrix G q B i j = G i j * q i * B i j := by rfl

/-- For any selection matrix `B`, `bilinearAuxMatrix G q B i j` equals
`selectedCapacity G B i * q i * B i j`. -/
theorem bilinearAuxMatrix_eq_selectedCapacity_mul {n_v n_c : ℕ}
    (G : Matrix (Fin n_v) (Fin n_c) ℝ) (q : Fin n_v → ℝ)
    {B : Matrix (Fin n_v) (Fin n_c) ℝ} (hB : IsSelectionMatrix B) (i : Fin n_v) (j : Fin n_c) :
    bilinearAuxMatrix G q B i j = selectedCapacity G B i * q i * B i j := by
  rcases hB.isBinaryMatrix i j with h0 | h1
  · simp [bilinearAuxMatrix_apply, h0]
  · rw [bilinearAuxMatrix_apply, hB.selectedCapacity_eq_of_eq_one G h1]

/-- Summing all entries of `bilinearAuxMatrix G q B` recovers `selectedCapacity G B ⬝ᵥ q`. -/
theorem matrixSum_bilinearAuxMatrix {n_v n_c : ℕ} (G : Matrix (Fin n_v) (Fin n_c) ℝ)
    (q : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    matrixSum (bilinearAuxMatrix G q B) = selectedCapacity G B ⬝ᵥ q := by
  rw [matrixSum_eq_sum]
  simp only [bilinearAuxMatrix_apply, dotProduct, selectedCapacity_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Any matrix `Y` satisfying `IsLinearizedProductEq G μ δ q B Y` equals
`bilinearAuxMatrix G q B` (regardless of `μ` or the sign of `G`). -/
theorem IsLinearizedProductEq.eq_bilinearAuxMatrix {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} {μ δ : ℝ} {q : Fin n_v → ℝ}
    {B Y : Matrix (Fin n_v) (Fin n_c) ℝ} (h : IsLinearizedProductEq G μ δ q B Y) :
    Y = bilinearAuxMatrix G q B := by
  obtain ⟨_, hB, _, hmcc⟩ := isLinearizedProductEq_iff_isMcCormickBinaryProduct.mp h
  ext i j
  exact (hmcc i j).eq_mul (hB.isBinaryMatrix.isBinary i j)

/-- Any tuple satisfying `IsLinearizedProductEq G μ δ q B Y` forces the elementwise Big-$M$ bound
`G i j * q i ≤ μ` for all `i, j`. -/
theorem IsLinearizedProductEq.mul_le_mu {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} {μ δ : ℝ} {q : Fin n_v → ℝ}
    {B Y : Matrix (Fin n_v) (Fin n_c) ℝ} (h : IsLinearizedProductEq G μ δ q B Y)
    (i : Fin n_v) (j : Fin n_c) :
    G i j * q i ≤ μ := by
  have hY := congrFun (congrFun h.eq_bilinearAuxMatrix i) j
  simp only [bilinearAuxMatrix_apply] at hY
  rcases h.2.2.2.1.isBinaryMatrix i j with h0 | h1
  · have hhi := h.2.2.2.2.2.1 i j
    rw [hY, h0, mul_zero, sub_zero, sub_zero, mul_one] at hhi
    exact hhi
  · have hhi := h.2.2.1 i j
    rw [hY, h1, mul_one, mul_one] at hhi
    exact hhi

/-- Unconditional reverse implication: if `IsLinearizedProductEq G μ δ q B Y` holds, then
`g := selectedCapacity G B` satisfies `IsBilinearProductEq G δ q B g`. -/
theorem IsLinearizedProductEq.to_isBilinearProductEq {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} {μ δ : ℝ} {q : Fin n_v → ℝ}
    {B Y : Matrix (Fin n_v) (Fin n_c) ℝ} (h : IsLinearizedProductEq G μ δ q B Y) :
    IsBilinearProductEq G δ q B (selectedCapacity G B) := by
  refine ⟨?_, rfl, h.2.2.2.1, h.2.2.2.2.2.2⟩
  rw [h.1, h.eq_bilinearAuxMatrix, matrixSum_bilinearAuxMatrix]

/-- Unconditional existential reverse direction: for any `G`, `μ`, `δ`, `q`, and `B`, existence of
`Y` satisfying `IsLinearizedProductEq G μ δ q B Y` implies existence of `g` satisfying
`IsBilinearProductEq G δ q B g`. -/
theorem exists_bilinear_of_linearized {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} {μ δ : ℝ} {q : Fin n_v → ℝ}
    {B : Matrix (Fin n_v) (Fin n_c) ℝ}
    (h : ∃ Y : Matrix (Fin n_v) (Fin n_c) ℝ, IsLinearizedProductEq G μ δ q B Y) :
    ∃ g : Fin n_v → ℝ, IsBilinearProductEq G δ q B g :=
  let ⟨_, hY⟩ := h
  ⟨selectedCapacity G B, hY.to_isBilinearProductEq⟩

/-- Exact fixed-`μ` characterization: under `IsPositiveMatrix G`, there exists `Y` satisfying
`IsLinearizedProductEq G μ δ q B Y` if and only if there exists `g` satisfying
`IsBilinearProductEq G δ q B g` and `∀ i j, G i j * q i ≤ μ`. -/
theorem exists_linearized_iff_bilinear_and_bound {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} (hG : IsPositiveMatrix G) (μ δ : ℝ)
    (q : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    (∃ Y : Matrix (Fin n_v) (Fin n_c) ℝ, IsLinearizedProductEq G μ δ q B Y) ↔
      (∃ g : Fin n_v → ℝ, IsBilinearProductEq G δ q B g) ∧ ∀ i j, G i j * q i ≤ μ := by
  constructor
  · rintro ⟨Y, hY⟩
    exact ⟨⟨selectedCapacity G B, hY.to_isBilinearProductEq⟩, hY.mul_le_mu⟩
  · rintro ⟨⟨g, rfl, rfl, hB, hq⟩, hbound⟩
    refine ⟨bilinearAuxMatrix G q B, ?_⟩
    rw [isLinearizedProductEq_iff_isMcCormickBinaryProduct]
    refine ⟨(matrixSum_bilinearAuxMatrix G q B).symm, hB, hq, fun i j ↦ ?_⟩
    exact Optimization.isMcCormickBinaryProduct_mul_self
      (mul_nonneg (hG.nonneg i j) (hq i)) (hbound i j)
      (hB.isBinaryMatrix.nonneg i j) (hB.isBinaryMatrix.le_one i j)

/-- Unique auxiliary matrix `Y` at fixed `μ`: under `IsPositiveMatrix G`, whenever
`IsBilinearProductEq G δ q B g` and `∀ i j, G i j * q i ≤ μ`, `bilinearAuxMatrix G q B` is the
unique matrix satisfying `IsLinearizedProductEq G μ δ q B Y`. -/
theorem existsUnique_linearized_of_bilinear_and_bound {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} (hG : IsPositiveMatrix G) {μ δ : ℝ}
    {q : Fin n_v → ℝ} {B : Matrix (Fin n_v) (Fin n_c) ℝ} {g : Fin n_v → ℝ}
    (hbil : IsBilinearProductEq G δ q B g) (hbound : ∀ i j, G i j * q i ≤ μ) :
    ∃! Y : Matrix (Fin n_v) (Fin n_c) ℝ, IsLinearizedProductEq G μ δ q B Y := by
  obtain ⟨Y, hY⟩ :=
    (exists_linearized_iff_bilinear_and_bound hG μ δ q B).mpr ⟨⟨g, hbil⟩, hbound⟩
  exact ⟨Y, hY, fun Y' hY' ↦ hY'.eq_bilinearAuxMatrix.trans hY.eq_bilinearAuxMatrix.symm⟩

/-- No single uniform `μ > 0` makes `∃ g, IsBilinearProductEq G δ q B g` and
`∃ Y, IsLinearizedProductEq G μ δ q B Y` equivalent across all unconstrained `q ≥ 0` whenever
`0 < n_v`, `0 < n_c`, and `IsPositiveMatrix G` (witnessed at `B = 0`, `δ = 0`, and
`q = fun _ ↦ (μ + 1) / G ⟨0, hn_v⟩ ⟨0, hn_c⟩`). -/
theorem not_exists_uniform_mu_unbounded_q {n_v n_c : ℕ} (hn_v : 0 < n_v) (hn_c : 0 < n_c)
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} (hG : IsPositiveMatrix G) :
    ¬ ∃ μ : ℝ, 0 < μ ∧ ∀ (δ : ℝ) (q : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ),
      (∃ g : Fin n_v → ℝ, IsBilinearProductEq G δ q B g) ↔
        (∃ Y : Matrix (Fin n_v) (Fin n_c) ℝ, IsLinearizedProductEq G μ δ q B Y) := by
  rintro ⟨μ, hμ, hiff⟩
  let i₀ : Fin n_v := ⟨0, hn_v⟩
  let j₀ : Fin n_c := ⟨0, hn_c⟩
  have hG0 : 0 < G i₀ j₀ := hG.pos i₀ j₀
  let q : Fin n_v → ℝ := fun _ ↦ (μ + 1) / G i₀ j₀
  have hq0 : 0 ≤ q := fun _ ↦ div_nonneg (by linarith) hG0.le
  have hbil : ∃ g : Fin n_v → ℝ, IsBilinearProductEq G 0 q 0 g :=
    ⟨0, by simp, (selectedCapacity_zero_right G).symm, isSelectionMatrix_zero n_v n_c, hq0⟩
  obtain ⟨Y, hY⟩ := (hiff 0 q 0).mp hbil
  have hle : G i₀ j₀ * q i₀ ≤ μ := hY.mul_le_mu i₀ j₀
  have heq : G i₀ j₀ * q i₀ = μ + 1 := mul_div_cancel₀ (μ + 1) hG0.ne'
  linarith

/-- Specialization of `not_exists_uniform_mu_unbounded_q` to `IsOrderedCapacityGrid G`. -/
theorem not_exists_uniform_mu_unbounded_q_of_orderedGrid {n_v n_c : ℕ}
    (hn_v : 0 < n_v) (hn_c : 0 < n_c) {G : Matrix (Fin n_v) (Fin n_c) ℝ}
    (hG : IsOrderedCapacityGrid G) :
    ¬ ∃ μ : ℝ, 0 < μ ∧ ∀ (δ : ℝ) (q : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ),
      (∃ g : Fin n_v → ℝ, IsBilinearProductEq G δ q B g) ↔
        (∃ Y : Matrix (Fin n_v) (Fin n_c) ℝ, IsLinearizedProductEq G μ δ q B Y) :=
  not_exists_uniform_mu_unbounded_q hn_v hn_c hG.to_isPositiveMatrix

/-- Pointwise `∃ μ > 0` equivalence: under `IsPositiveMatrix G`, `(δ, q, B)` admits `g` satisfying
`IsBilinearProductEq G δ q B g` if and only if there exist `μ > 0` and `Y` satisfying
`IsLinearizedProductEq G μ δ q B Y`. -/
theorem exists_bilinear_iff_exists_pos_mu_linearized {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} (hG : IsPositiveMatrix G)
    (δ : ℝ) (q : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    (∃ g : Fin n_v → ℝ, IsBilinearProductEq G δ q B g) ↔
      ∃ μ : ℝ, 0 < μ ∧
        ∃ Y : Matrix (Fin n_v) (Fin n_c) ℝ, IsLinearizedProductEq G μ δ q B Y := by
  constructor
  · intro hbil
    obtain ⟨_, _, _, hq⟩ := hbil.choose_spec
    let μ : ℝ := 1 + ∑ i : Fin n_v, ∑ j : Fin n_c, G i j * q i
    have hsum_nn : 0 ≤ ∑ i : Fin n_v, ∑ j : Fin n_c, G i j * q i :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hG.nonneg i j) (hq i)
    have hbound : ∀ i j, G i j * q i ≤ μ := fun i j ↦ by
      have hij_le_row : G i j * q i ≤ ∑ j' : Fin n_c, G i j' * q i :=
        Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hG.nonneg i j') (hq i)) (Finset.mem_univ j)
      have hrow_le_all : ∑ j' : Fin n_c, G i j' * q i ≤
          ∑ i' : Fin n_v, ∑ j' : Fin n_c, G i' j' * q i' :=
        Finset.single_le_sum
          (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ mul_nonneg (hG.nonneg i' j') (hq i'))
          (Finset.mem_univ i)
      linarith
    exact ⟨μ, by linarith,
      (exists_linearized_iff_bilinear_and_bound hG μ δ q B).mpr ⟨hbil, hbound⟩⟩
  · rintro ⟨_, _, hY⟩
    exact exists_bilinear_of_linearized hY

/-- Uniform `μ > 0` equivalence on bounded delay boxes `{q | ∀ i, q i ≤ qBar}`: given
`IsPositiveMatrix G` and `0 ≤ qBar`, there exists a single `μ > 0` such that for all `δ`, `B`, and
`q` with `∀ i, q i ≤ qBar`, `(∃ g, IsBilinearProductEq G δ q B g)` is equivalent to
`(∃ Y, IsLinearizedProductEq G μ δ q B Y)`. -/
theorem exists_pos_mu_uniform_on_bounded_delay {n_v n_c : ℕ}
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} (hG : IsPositiveMatrix G) {qBar : ℝ} (hqBar : 0 ≤ qBar) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (δ : ℝ) (q : Fin n_v → ℝ) (B : Matrix (Fin n_v) (Fin n_c) ℝ),
      (∀ i, q i ≤ qBar) →
        ((∃ g : Fin n_v → ℝ, IsBilinearProductEq G δ q B g) ↔
          (∃ Y : Matrix (Fin n_v) (Fin n_c) ℝ, IsLinearizedProductEq G μ δ q B Y)) := by
  let μ : ℝ := 1 + qBar * matrixSum G
  have hsumG_nn : 0 ≤ matrixSum G := by
    rw [matrixSum_eq_sum]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hG.nonneg i j
  refine ⟨μ, by linarith [mul_nonneg hqBar hsumG_nn], fun δ q B hq_ub ↦ ?_⟩
  refine ⟨fun hbil ↦ (exists_linearized_iff_bilinear_and_bound hG μ δ q B).mpr ⟨hbil, fun i j ↦ ?_⟩,
    exists_bilinear_of_linearized⟩
  have hGi_le : G i j ≤ matrixSum G := by
    rw [matrixSum_eq_sum]
    calc G i j ≤ ∑ j' : Fin n_c, G i j' :=
          Finset.single_le_sum (fun j' _ ↦ hG.nonneg i j') (Finset.mem_univ j)
      _ ≤ ∑ i' : Fin n_v, ∑ j' : Fin n_c, G i' j' :=
          Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hG.nonneg i' j')
            (Finset.mem_univ i)
  have hmul1 : G i j * q i ≤ G i j * qBar := mul_le_mul_of_nonneg_left (hq_ub i) (hG.nonneg i j)
  have hmul2 : G i j * qBar ≤ matrixSum G * qBar := mul_le_mul_of_nonneg_right hGi_le hqBar
  linarith

/-- Empirical Big-$M$ parameter `qBar * max_i G_{i, n_c - 1}` for nonempty ordered capacity grids
(`0 < n_v`, `0 < n_c`) and delay upper bound `qBar`. -/
def empiricalBigM {n_v n_c : ℕ} (hn_v : 0 < n_v) (hn_c : 0 < n_c)
    (G : Matrix (Fin n_v) (Fin n_c) ℝ) (qBar : ℝ) : ℝ :=
  qBar * Finset.univ.sup' ⟨⟨0, hn_v⟩, Finset.mem_univ _⟩
    (fun i : Fin n_v ↦ G i ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩)
lemma empiricalBigM_def {n_v n_c : ℕ} (hn_v : 0 < n_v) (hn_c : 0 < n_c)
    (G : Matrix (Fin n_v) (Fin n_c) ℝ) (qBar : ℝ) :
    empiricalBigM hn_v hn_c G qBar =
      qBar * Finset.univ.sup' ⟨⟨0, hn_v⟩, Finset.mem_univ _⟩
        (fun i : Fin n_v ↦ G i ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩) := by rfl

/-- For `IsPositiveMatrix G` and `0 < qBar`, `empiricalBigM hn_v hn_c G qBar` is strictly
positive. -/
theorem empiricalBigM_pos {n_v n_c : ℕ} (hn_v : 0 < n_v) (hn_c : 0 < n_c)
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} (hG : IsPositiveMatrix G) {qBar : ℝ} (hqBar : 0 < qBar) :
    0 < empiricalBigM hn_v hn_c G qBar := by
  rw [empiricalBigM_def]
  exact mul_pos hqBar (lt_of_lt_of_le (hG.pos ⟨0, hn_v⟩ ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩)
    (Finset.le_sup' (fun i : Fin n_v ↦ G i ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩)
      (Finset.mem_univ ⟨0, hn_v⟩)))

/-- Under `IsOrderedCapacityGrid G` (`0 < n_c`), `0 ≤ qBar`, `∀ i, q i ≤ qBar`, and
`∀ i, qBar * G i ⟨n_c - 1, _⟩ ≤ μ`, `(∃ g, IsBilinearProductEq G δ q B g)` holds if and only if
`(∃ Y, IsLinearizedProductEq G μ δ q B Y)`. -/
theorem bilinear_iff_linearized_of_last_col_le_mu {n_v n_c : ℕ} (hn_c : 0 < n_c)
    {G : Matrix (Fin n_v) (Fin n_c) ℝ} (hG : IsOrderedCapacityGrid G) {qBar μ : ℝ}
    (hqBar : 0 ≤ qBar) (hμ : ∀ i : Fin n_v, qBar * G i ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩ ≤ μ)
    (δ : ℝ) {q : Fin n_v → ℝ} (hq_ub : ∀ i, q i ≤ qBar) (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    (∃ g : Fin n_v → ℝ, IsBilinearProductEq G δ q B g) ↔
      (∃ Y : Matrix (Fin n_v) (Fin n_c) ℝ, IsLinearizedProductEq G μ δ q B Y) := by
  refine ⟨fun hbil ↦ (exists_linearized_iff_bilinear_and_bound hG.to_isPositiveMatrix μ δ q B).mpr
    ⟨hbil, fun i j ↦ ?_⟩, exists_bilinear_of_linearized⟩
  calc G i j * q i
      ≤ G i j * qBar := mul_le_mul_of_nonneg_left (hq_ub i) (hG.to_isPositiveMatrix.nonneg i j)
    _ ≤ G i ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩ * qBar :=
        mul_le_mul_of_nonneg_right (hG.le_last hn_c i j) hqBar
    _ = qBar * G i ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩ := mul_comm _ _
    _ ≤ μ := hμ i

/-- Exactness of `empiricalBigM` under `IsOrderedCapacityGrid G`: for `0 ≤ qBar` and any `q`
satisfying `∀ i, q i ≤ qBar`, `(∃ g, IsBilinearProductEq G δ q B g)` holds if and only if
`(∃ Y, IsLinearizedProductEq G (empiricalBigM hn_v hn_c G qBar) δ q B Y)`. -/
theorem empiricalBigM_bilinear_iff_linearized {n_v n_c : ℕ}
    (hn_v : 0 < n_v) (hn_c : 0 < n_c) {G : Matrix (Fin n_v) (Fin n_c) ℝ}
    (hG : IsOrderedCapacityGrid G) {qBar : ℝ} (hqBar : 0 ≤ qBar)
    (δ : ℝ) {q : Fin n_v → ℝ} (hq_ub : ∀ i, q i ≤ qBar) (B : Matrix (Fin n_v) (Fin n_c) ℝ) :
    (∃ g : Fin n_v → ℝ, IsBilinearProductEq G δ q B g) ↔
      (∃ Y : Matrix (Fin n_v) (Fin n_c) ℝ,
        IsLinearizedProductEq G (empiricalBigM hn_v hn_c G qBar) δ q B Y) :=
  bilinear_iff_linearized_of_last_col_le_mu hn_c hG hqBar (fun i ↦ by
    rw [empiricalBigM_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun i' : Fin n_v ↦ G i' ⟨n_c - 1, Nat.sub_lt hn_c zero_lt_one⟩)
        (Finset.mem_univ i)) hqBar) δ hq_ub B

end BigMBilinearLinearization

end Papers.arxiv_2203_05702
