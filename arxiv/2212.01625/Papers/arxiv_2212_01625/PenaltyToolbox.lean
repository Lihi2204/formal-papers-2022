module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Colucci, Stan van der Linde, Frank
   Phillipson, "Power network optimization: a quantum approach", arXiv:2212.01625 (v1),
   https://arxiv.org/abs/2212.01625. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# QUBO Penalty Toolbox and Inequality-Penalty Derivation

This module formalizes the Quadratic Unconstrained Binary Optimization (QUBO) mathematical toolbox
from Section 2 and the derivation of the approximate linear-inequality penalty function from
Appendix A.1 of Colucci, van der Linde, and Phillipson (`arXiv:2212.01625v1`,
`main_v1.tex`), built on canonical shared carriers
`Optimization.IsBinary`, `UnitCommitment.IsBinaryVec`, `Optimization.Qubo.quboObj`,
`Optimization.Qubo.IsQUBOMinSol`, `Optimization.Qubo.binaryAncillaVal`, `dotProduct`, and
`Matrix.IsUpperTriangular`.

## Main declarations

* `Papers.arxiv_2212_01625.quboObjective`, `Papers.arxiv_2212_01625.toUpperTriangularQubo`,
  `Papers.arxiv_2212_01625.inhomogeneousToUpperTriangularQubo`,
  `Papers.arxiv_2212_01625.isUpperTriangular_toUpperTriangularQubo`,
  `Papers.arxiv_2212_01625.quboObjective_toUpperTriangularQubo`,
  `Papers.arxiv_2212_01625.quboObj_eq_quboObjective_add_const`:
  homogeneous QUBO objective $\bm{x}^\intercal Q \bm{x}$, upper-triangular matrix folding, and
  diagonal folding of inhomogeneous quadratic objectives on binary vectors.
* `Papers.arxiv_2212_01625.eqPenalty`, `Papers.arxiv_2212_01625.eqPenalty_nonneg`,
  `Papers.arxiv_2212_01625.eqPenalty_eq_zero_iff`:
  linear equality constraint penalty $P(\bm{x}) = (\bm{a}^\intercal \bm{x} - b)^2$.
* `Papers.arxiv_2212_01625.feasibleSet`, `Papers.arxiv_2212_01625.tightLowerBound`,
  `Papers.arxiv_2212_01625.halfAbsLowerBound`, `Papers.arxiv_2212_01625.minBinaryVec`,
  `Papers.arxiv_2212_01625.csInf_dotProduct_isBinaryVec_eq_tightLowerBound`,
  `Papers.arxiv_2212_01625.csInf_dotProduct_feasibleSet_eq_tightLowerBound`,
  `Papers.arxiv_2212_01625.ineqScale`:
  binary feasible set $F = \{\bm{x} \in \{0, 1\}^n \mid \bm{a}^\intercal \bm{x} \le b\}$, tight
  lower bound $c = \sum_{a_i < 0} a_i = \frac{1}{2} \sum_i (a_i - |a_i|)$, attainment over
  $\{0, 1\}^n$ and $F$, and rescaling constant $\alpha_K = \frac{2^K - 1/2}{b - c}$.
* `Papers.arxiv_2212_01625.intSlackPenalty`,
  `Papers.arxiv_2212_01625.quarter_le_intSlackPenalty_of_half_int`,
  `Papers.arxiv_2212_01625.exists_intSlackPenalty_eq_quarter_of_eq_add_half`,
  `Papers.arxiv_2212_01625.ineqPenalty`:
  unscaled integer-slack penalty $P_{\mathrm{int}}(\bm{x}, \bm{z})$, its half-integer failure on
  feasible and infeasible inputs, and the rescaled approximate inequality penalty
  $P(\bm{x}, \bm{z})$.
* `Papers.arxiv_2212_01625.degReductionPenalty`,
  `Papers.arxiv_2212_01625.degReductionPenalty_nonneg`,
  `Papers.arxiv_2212_01625.degReductionPenalty_eq_zero_iff`,
  `Papers.arxiv_2212_01625.cubic_degReduction_eq`,
  `Papers.arxiv_2212_01625.csInf_cubic_degReduction_eq`:
  pairwise degree-reduction penalty $M(x_1, x_2, z) = x_1 x_2 - 2 z (x_1 + x_2) + 3 z$ and cubic
  monomial degree reduction.

## Source correspondence

* Section 2, Eq. (1):
  `Papers.arxiv_2212_01625.quboObjective`,
  `Papers.arxiv_2212_01625.toUpperTriangularQubo`,
  `Papers.arxiv_2212_01625.isUpperTriangular_toUpperTriangularQubo`,
  `Papers.arxiv_2212_01625.quboObjective_toUpperTriangularQubo`,
  `Papers.arxiv_2212_01625.quboObj_eq_quboObjective_add_const`,
  `Papers.arxiv_2212_01625.isQUBOMinSol_toUpperTriangularQubo_iff`.
* Section 2.1, Eq. (2) and Eq. (3):
  `Papers.arxiv_2212_01625.eqPenalty`, `Papers.arxiv_2212_01625.eqPenalty_nonneg`,
  `Papers.arxiv_2212_01625.eqPenalty_eq_zero_iff`,
  `Papers.arxiv_2212_01625.eqPenalty_pos_iff`.
* Section 2.2, Eqs. (4)–(6):
  `Papers.arxiv_2212_01625.feasibleSet`, `Papers.arxiv_2212_01625.tightLowerBound`,
  `Papers.arxiv_2212_01625.ineqScale`, `Papers.arxiv_2212_01625.ineqPenalty`.
* Section 2.3, Eq. (7) and line 167:
  `Papers.arxiv_2212_01625.degReductionPenalty`,
  `Papers.arxiv_2212_01625.degReductionPenalty_nonneg`,
  `Papers.arxiv_2212_01625.degReductionPenalty_eq_zero_iff`,
  `Papers.arxiv_2212_01625.one_le_degReductionPenalty_of_ne`,
  `Papers.arxiv_2212_01625.cubic_degReduction_eq`,
  `Papers.arxiv_2212_01625.csInf_cubic_degReduction_eq`.
* Appendix A.1, Eqs. (33)–(39):
  `Papers.arxiv_2212_01625.tightLowerBound_le_dotProduct`,
  `Papers.arxiv_2212_01625.dotProduct_minBinaryVec`,
  `Papers.arxiv_2212_01625.csInf_dotProduct_isBinaryVec_eq_tightLowerBound`,
  `Papers.arxiv_2212_01625.shifted_dotProduct_bounds_iff`,
  `Papers.arxiv_2212_01625.intSlackPenalty`,
  `Papers.arxiv_2212_01625.quarter_le_intSlackPenalty_of_half_int`,
  `Papers.arxiv_2212_01625.exists_intSlackPenalty_eq_quarter_of_eq_add_half`,
  `Papers.arxiv_2212_01625.rescaled_dotProduct_bounds_iff`.

## Formalization Notes

* In Appendix A.1, line 612 contains a typographical numerator $\frac{2^K - 1}{b - c}$ in prose
  immediately preceding Eq. (37), which uses $\frac{2^K - 1/2}{b - c}$.
-/

public noncomputable section

namespace Papers.arxiv_2212_01625

open Optimization Optimization.Qubo PaperLib.UnitCommitment
open scoped Matrix

/-! ### 1. Homogeneous QUBO objective and upper-triangular matrix folding -/

/-- The homogeneous QUBO quadratic objective $\bm{x}^\intercal Q \bm{x}$ on $\mathbb{R}^n$. -/
def quboObjective {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ Q *ᵥ x

theorem quboObjective_def {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x : n → ℝ) :
    quboObjective Q x = x ⬝ᵥ Q *ᵥ x := by rfl

/-- `quboObjective Q x` coincides with `Optimization.Qubo.quboObj Q 0 0 x` (zero linear and
constant offsets). -/
theorem quboObjective_eq_quboObj {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x : n → ℝ) :
    quboObjective Q x = quboObj Q 0 0 x := by
  simp [quboObjective_def]

/-- Coordinate double-sum expansion $\bm{x}^\intercal Q \bm{x} = \sum_i \sum_j x_i Q_{i,j} x_j$. -/
theorem quboObjective_eq_sum {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x : n → ℝ) :
    quboObjective Q x = ∑ i : n, ∑ j : n, x i * Q i j * x j := by
  rw [quboObjective_eq_quboObj, quboObj_eq_sum]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
theorem quboObjective_zero_right {n : Type*} [Fintype n] (Q : Matrix n n ℝ) :
    quboObjective Q (0 : n → ℝ) = 0 := by
  simp [quboObjective_def]

@[simp]
theorem quboObjective_zero_left {n : Type*} [Fintype n] (x : n → ℝ) :
    quboObjective (0 : Matrix n n ℝ) x = 0 := by
  simp [quboObjective_def]

/-- Fold a square matrix $Q$ into an upper-triangular QUBO matrix $\tilde{Q}$ with
$\tilde{Q}_{i,j} = Q_{i,j} + Q_{j,i}$ for $i < j$, $\tilde{Q}_{i,i} = Q_{i,i}$, and
$\tilde{Q}_{i,j} = 0$ for $i > j$. -/
def toUpperTriangularQubo {n : Type*} [LinearOrder n] (Q : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if i < j then Q i j + Q j i else if i = j then Q i i else 0

theorem toUpperTriangularQubo_def {n : Type*} [LinearOrder n] (Q : Matrix n n ℝ) :
    toUpperTriangularQubo Q =
      Matrix.of fun i j ↦ if i < j then Q i j + Q j i else if i = j then Q i i else 0 := by rfl

@[simp]
theorem toUpperTriangularQubo_apply {n : Type*} [LinearOrder n]
    (Q : Matrix n n ℝ) (i j : n) :
    toUpperTriangularQubo Q i j =
      if i < j then Q i j + Q j i else if i = j then Q i i else 0 := by rfl

/-- The folded matrix `toUpperTriangularQubo Q` vanishes strictly below the main diagonal. -/
theorem toUpperTriangularQubo_apply_of_gt {n : Type*} [LinearOrder n]
    (Q : Matrix n n ℝ) {i j : n} (h : j < i) :
    toUpperTriangularQubo Q i j = 0 := by
  simp [not_lt_of_gt h, ne_of_gt h]

/-- The folded QUBO matrix `toUpperTriangularQubo Q` satisfies `Matrix.IsUpperTriangular`. -/
theorem isUpperTriangular_toUpperTriangularQubo {n : Type*} [LinearOrder n]
    (Q : Matrix n n ℝ) : (toUpperTriangularQubo Q).IsUpperTriangular :=
  fun _ _ h ↦ toUpperTriangularQubo_apply_of_gt Q h

/-- Folding a square matrix $Q$ into an upper-triangular matrix preserves
$\bm{x}^\intercal Q \bm{x}$ for every vector $\bm{x} \in \mathbb{R}^n$. -/
theorem quboObjective_toUpperTriangularQubo {n : Type*} [Fintype n] [LinearOrder n]
    (Q : Matrix n n ℝ) (x : n → ℝ) :
    quboObjective (toUpperTriangularQubo Q) x = quboObjective Q x := by
  rw [quboObjective_eq_sum, quboObjective_eq_sum]
  have hsplit : ∀ i j : n,
      x i * toUpperTriangularQubo Q i j * x j =
        (if i < j then x i * Q i j * x j else if i = j then x i * Q i j * x j else 0) +
          (if i < j then x j * Q j i * x i else 0) := by
    intro i j
    simp only [toUpperTriangularQubo_apply]
    split_ifs with hlt heq
    · ring
    · subst heq; ring
    · ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ if i < j then x j * Q j i * x i else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [hlt, not_lt_of_gt hlt]
  · simp
  · simp [hgt, not_lt_of_gt hgt, ne_of_gt hgt, mul_comm, mul_left_comm]

/-- Fold an inhomogeneous quadratic form $\bm{x}^\intercal A \bm{x} + \bm{b}^\intercal \bm{x}$ on
binary variables into a single upper-triangular matrix by absorbing $\bm{b}$ onto the diagonal
(using $x_i^2 = x_i$ for $x_i \in \{0, 1\}$) and folding off-diagonal entries above the diagonal. -/
def inhomogeneousToUpperTriangularQubo {n : Type*} [LinearOrder n]
    (A : Matrix n n ℝ) (b : n → ℝ) : Matrix n n ℝ :=
  toUpperTriangularQubo (A + Matrix.diagonal b)

theorem inhomogeneousToUpperTriangularQubo_def {n : Type*} [LinearOrder n]
    (A : Matrix n n ℝ) (b : n → ℝ) :
    inhomogeneousToUpperTriangularQubo A b = toUpperTriangularQubo (A + Matrix.diagonal b) := by
  rfl

/-- `inhomogeneousToUpperTriangularQubo A b` is upper triangular. -/
theorem isUpperTriangular_inhomogeneousToUpperTriangularQubo {n : Type*} [LinearOrder n]
    (A : Matrix n n ℝ) (b : n → ℝ) :
    (inhomogeneousToUpperTriangularQubo A b).IsUpperTriangular :=
  isUpperTriangular_toUpperTriangularQubo _

/-- On binary vectors $\bm{x} \in \{0, 1\}^n$, any inhomogeneous QUBO objective
$\bm{x}^\intercal A \bm{x} + \bm{b}^\intercal \bm{x} + c$ equals
$\bm{x}^\intercal \tilde{Q} \bm{x} + c$ for the upper-triangular matrix
$\tilde{Q} = \mathrm{inhomogeneousToUpperTriangularQubo}(A, \bm{b})$. -/
theorem quboObj_eq_quboObjective_add_const {n : Type*} [Fintype n] [LinearOrder n]
    (A : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) {x : n → ℝ} (hx : IsBinaryVec x) :
    quboObj A b c x = quboObjective (inhomogeneousToUpperTriangularQubo A b) x + c := by
  rw [inhomogeneousToUpperTriangularQubo_def, quboObjective_toUpperTriangularQubo,
    quboObjective_eq_sum, quboObj_eq_sum]
  congr 1
  have hdiag : ∀ i : n,
      (∑ j : n, x i * (A + Matrix.diagonal b) i j * x j) =
        (∑ j : n, A i j * x i * x j) + b i * x i := by
    intro i
    have hsplit : ∀ j : n,
        x i * (A + Matrix.diagonal b) i j * x j =
          A i j * x i * x j + if i = j then b i * (x i) ^ 2 else 0 := by
      intro j
      simp only [Matrix.add_apply, Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij; ring
      · ring
    simp_rw [hsplit]
    simp [Finset.sum_add_distrib, hx.sq_eq i]
  simp_rw [hdiag]
  rw [Finset.sum_add_distrib]

/-- Upper-triangular QUBO matrix folding preserves global binary minimizers `IsQUBOMinSol`. -/
theorem isQUBOMinSol_toUpperTriangularQubo_iff {n : Type*} [Fintype n] [LinearOrder n]
    (Q : Matrix n n ℝ) (x : n → ℝ) :
    IsQUBOMinSol (toUpperTriangularQubo Q) 0 0 x ↔ IsQUBOMinSol Q 0 0 x := by
  simp only [isQUBOMinSol_def, ← quboObjective_eq_quboObj, quboObjective_toUpperTriangularQubo]

/-- Absorbing the linear term $\bm{b}$ onto the diagonal and folding into an upper-triangular
matrix preserves global binary minimizers `IsQUBOMinSol`. -/
theorem isQUBOMinSol_inhomogeneousToUpperTriangularQubo_iff {n : Type*} [Fintype n] [LinearOrder n]
    (A : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) (x : n → ℝ) :
    IsQUBOMinSol (inhomogeneousToUpperTriangularQubo A b) 0 c x ↔ IsQUBOMinSol A b c x := by
  simp only [isQUBOMinSol_def]
  refine and_congr_right fun hx ↦ forall_congr' fun x' ↦ imp_congr_right fun hx' ↦ ?_
  rw [quboObj_eq_quboObjective_add_const A b c hx, quboObj_eq_quboObjective_add_const A b c hx']
  simp [quboObjective_def]

/-! ### 2. Linear equality constraint penalty -/

/-- The quadratic equality constraint penalty $P(\bm{x}) = (\bm{a}^\intercal \bm{x} - b)^2$
associated with the linear equality constraint $\bm{a}^\intercal \bm{x} = b$. -/
def eqPenalty {n : Type*} [Fintype n] (a : n → ℝ) (b : ℝ) (x : n → ℝ) : ℝ :=
  (a ⬝ᵥ x - b) ^ 2

theorem eqPenalty_def {n : Type*} [Fintype n] (a : n → ℝ) (b : ℝ) (x : n → ℝ) :
    eqPenalty a b x = (a ⬝ᵥ x - b) ^ 2 := by rfl

/-- The equality constraint penalty $P(\bm{x}) = (\bm{a}^\intercal \bm{x} - b)^2$ is always
nonnegative. -/
theorem eqPenalty_nonneg {n : Type*} [Fintype n] (a : n → ℝ) (b : ℝ) (x : n → ℝ) :
    0 ≤ eqPenalty a b x :=
  sq_nonneg (a ⬝ᵥ x - b)

/-- The equality constraint penalty $P(\bm{x}) = (\bm{a}^\intercal \bm{x} - b)^2$ vanishes if and
only if $\bm{a}^\intercal \bm{x} = b$. -/
@[simp]
theorem eqPenalty_eq_zero_iff {n : Type*} [Fintype n] (a : n → ℝ) (b : ℝ) (x : n → ℝ) :
    eqPenalty a b x = 0 ↔ a ⬝ᵥ x = b := by
  rw [eqPenalty_def, sq_eq_zero_iff, sub_eq_zero]

/-- The equality constraint penalty $P(\bm{x}) = (\bm{a}^\intercal \bm{x} - b)^2$ is strictly
positive if and only if $\bm{a}^\intercal \bm{x} \ne b$. -/
theorem eqPenalty_pos_iff {n : Type*} [Fintype n] (a : n → ℝ) (b : ℝ) (x : n → ℝ) :
    0 < eqPenalty a b x ↔ a ⬝ᵥ x ≠ b := by
  rw [eqPenalty_def, sq_pos_iff, sub_ne_zero]

/-! ### 3. Linear inequality feasible set, tight lower bound, and rescaling -/

/-- The binary feasible set $F = \{\bm{x} \in \{0, 1\}^n \mid \bm{a}^\intercal \bm{x} \le b\}$ for
a linear inequality constraint $\bm{a}^\intercal \bm{x} \le b$. -/
def feasibleSet {n : Type*} [Fintype n] (a : n → ℝ) (b : ℝ) : Set (n → ℝ) :=
  {x | IsBinaryVec x ∧ a ⬝ᵥ x ≤ b}

theorem feasibleSet_def {n : Type*} [Fintype n] (a : n → ℝ) (b : ℝ) :
    feasibleSet a b = {x | IsBinaryVec x ∧ a ⬝ᵥ x ≤ b} := by rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {n : Type*} [Fintype n] (a : n → ℝ) (b : ℝ) (x : n → ℝ) :
    x ∈ feasibleSet a b ↔ IsBinaryVec x ∧ a ⬝ᵥ x ≤ b := by rfl

/-- The tight lower bound $c = \sum_{i : a_i < 0} a_i$ of $\bm{a}^\intercal \bm{x}$ over all
binary vectors $\bm{x} \in \{0, 1\}^n$. -/
def tightLowerBound {n : Type*} [Fintype n] (a : n → ℝ) : ℝ :=
  ∑ i : n, if a i < 0 then a i else 0

theorem tightLowerBound_def {n : Type*} [Fintype n] (a : n → ℝ) :
    tightLowerBound a = ∑ i : n, if a i < 0 then a i else 0 := by rfl

/-- The closed-form representation $c = \frac{1}{2} \sum_i (a_i - |a_i|)$ of the tight lower bound
of $\bm{a}^\intercal \bm{x}$ on $\{0, 1\}^n$. -/
def halfAbsLowerBound {n : Type*} [Fintype n] (a : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : n, (a i - |a i|)

theorem halfAbsLowerBound_def {n : Type*} [Fintype n] (a : n → ℝ) :
    halfAbsLowerBound a = (1 / 2 : ℝ) * ∑ i : n, (a i - |a i|) := by rfl

/-- The sum of negative entries $\sum_{a_i < 0} a_i$ coincides with
$\frac{1}{2} \sum_i (a_i - |a_i|)$. -/
theorem tightLowerBound_eq_halfAbsLowerBound {n : Type*} [Fintype n] (a : n → ℝ) :
    tightLowerBound a = halfAbsLowerBound a := by
  rw [tightLowerBound_def, halfAbsLowerBound_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : a i < 0
  · simp only [h, ↓reduceIte, abs_of_neg h]; ring
  · simp only [h, ↓reduceIte, abs_of_nonneg (not_lt.mp h)]; ring

/-- The tight lower bound $c = \sum_{a_i < 0} a_i$ is always nonpositive. -/
theorem tightLowerBound_le_zero {n : Type*} [Fintype n] (a : n → ℝ) : tightLowerBound a ≤ 0 := by
  rw [tightLowerBound_def]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  split_ifs with h
  · exact le_of_lt h
  · exact le_rfl

/-- If all entries of $\bm{a}$ are nonnegative, the tight lower bound $c$ equals $0$. -/
theorem tightLowerBound_eq_zero_of_nonneg {n : Type*} [Fintype n] {a : n → ℝ}
    (ha : ∀ i : n, 0 ≤ a i) : tightLowerBound a = 0 := by
  rw [tightLowerBound_def]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [not_lt_of_ge (ha i)]

/-- If $\bm{a}$ has at least one strictly negative entry, the tight lower bound $c$ is strictly
negative. -/
theorem tightLowerBound_lt_zero_of_exists_neg {n : Type*} [Fintype n] {a : n → ℝ}
    (ha : ∃ i : n, a i < 0) : tightLowerBound a < 0 := by
  rcases ha with ⟨i₀, hi₀⟩
  rw [tightLowerBound_def]
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have h0 : (if a i₀ < 0 then a i₀ else 0) < 0 := by simp [hi₀]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, (if a i < 0 then a i else 0) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    split_ifs with h
    · exact le_of_lt h
    · exact le_rfl
  linarith

/-- For every binary vector $\bm{x} \in \{0, 1\}^n$, the tight lower bound
$c = \sum_{a_i < 0} a_i$ satisfies $c \le \bm{a}^\intercal \bm{x}$. -/
theorem tightLowerBound_le_dotProduct {n : Type*} [Fintype n] (a : n → ℝ) {x : n → ℝ}
    (hx : IsBinaryVec x) : tightLowerBound a ≤ a ⬝ᵥ x := by
  rw [tightLowerBound_def, dotProduct]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases (isBinaryVec_iff x).mp hx i with h0 | h1
  · rw [h0, mul_zero]
    split_ifs with h
    · exact le_of_lt h
    · exact le_rfl
  · rw [h1, mul_one]
    split_ifs with h
    · exact le_rfl
    · exact not_lt.mp h

/-- The minimizing binary vector $\bm{x}^* \in \{0, 1\}^n$ defined by $x^*_i = 1$ when $a_i < 0$
and $x^*_i = 0$ when $a_i \ge 0$. -/
def minBinaryVec {n : Type*} (a : n → ℝ) : n → ℝ :=
  fun i ↦ if a i < 0 then 1 else 0

theorem minBinaryVec_def {n : Type*} (a : n → ℝ) :
    minBinaryVec a = fun i ↦ if a i < 0 then 1 else 0 := by rfl

@[simp]
theorem minBinaryVec_apply {n : Type*} (a : n → ℝ) (i : n) :
    minBinaryVec a i = if a i < 0 then 1 else 0 := by rfl

/-- `minBinaryVec a` is a binary vector in $\{0, 1\}^n$. -/
theorem isBinaryVec_minBinaryVec {n : Type*} (a : n → ℝ) : IsBinaryVec (minBinaryVec a) :=
  (isBinaryVec_iff _).mpr fun i ↦ by
    simp only [minBinaryVec_apply]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- The linear form $\bm{a}^\intercal \bm{x}$ attains `tightLowerBound a` at `minBinaryVec a`. -/
@[simp]
theorem dotProduct_minBinaryVec {n : Type*} [Fintype n] (a : n → ℝ) :
    a ⬝ᵥ minBinaryVec a = tightLowerBound a := by
  rw [dotProduct, tightLowerBound_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [minBinaryVec_apply]
  split_ifs <;> ring

/-- `tightLowerBound a` is the exact minimum of $\bm{a}^\intercal \bm{x}$ over all binary vectors
$\bm{x} \in \{0, 1\}^n$. -/
theorem csInf_dotProduct_isBinaryVec_eq_tightLowerBound {n : Type*} [Fintype n] (a : n → ℝ) :
    sInf ((fun x : n → ℝ ↦ a ⬝ᵥ x) '' {x | IsBinaryVec x}) = tightLowerBound a :=
  IsLeast.csInf_eq ⟨⟨minBinaryVec a, isBinaryVec_minBinaryVec a, dotProduct_minBinaryVec a⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact tightLowerBound_le_dotProduct a hx⟩

/-- The binary feasible set $F = \{\bm{x} \in \{0, 1\}^n \mid \bm{a}^\intercal \bm{x} \le b\}$ is
nonempty if and only if `tightLowerBound a ≤ b`. -/
theorem feasibleSet_nonempty_iff {n : Type*} [Fintype n] (a : n → ℝ) (b : ℝ) :
    (feasibleSet a b).Nonempty ↔ tightLowerBound a ≤ b := by
  constructor
  · rintro ⟨x, hx, hle⟩
    exact le_trans (tightLowerBound_le_dotProduct a hx) hle
  · intro hb
    exact ⟨minBinaryVec a, isBinaryVec_minBinaryVec a, by rwa [dotProduct_minBinaryVec]⟩

/-- Whenever $F \ne \emptyset$ (equivalently `tightLowerBound a ≤ b`), the minimum of
$\bm{a}^\intercal \bm{x}$ over $\bm{x} \in F$ equals `tightLowerBound a`. -/
theorem csInf_dotProduct_feasibleSet_eq_tightLowerBound {n : Type*} [Fintype n]
    (a : n → ℝ) {b : ℝ} (hb : tightLowerBound a ≤ b) :
    sInf ((fun x : n → ℝ ↦ a ⬝ᵥ x) '' feasibleSet a b) = tightLowerBound a :=
  IsLeast.csInf_eq
    ⟨⟨minBinaryVec a, ⟨isBinaryVec_minBinaryVec a, by rwa [dotProduct_minBinaryVec]⟩,
        dotProduct_minBinaryVec a⟩,
      by rintro _ ⟨x, ⟨hx, _⟩, rfl⟩; exact tightLowerBound_le_dotProduct a hx⟩

/-- For any binary vector $\bm{x} \in \{0, 1\}^n$, the linear inequality
$\bm{a}^\intercal \bm{x} \le b$ is equivalent to the shifted two-sided bound
$0 \le \bm{a}^\intercal \bm{x} - c \le b - c$ with $c = \mathrm{tightLowerBound}(\bm{a})$. -/
theorem shifted_dotProduct_bounds_iff {n : Type*} [Fintype n] (a : n → ℝ) (b : ℝ) {x : n → ℝ}
    (hx : IsBinaryVec x) :
    a ⬝ᵥ x ≤ b ↔
      0 ≤ a ⬝ᵥ x - tightLowerBound a ∧ a ⬝ᵥ x - tightLowerBound a ≤ b - tightLowerBound a :=
  ⟨fun h ↦ ⟨sub_nonneg.mpr (tightLowerBound_le_dotProduct a hx), sub_le_sub_right h _⟩,
    fun ⟨_, h⟩ ↦ by linarith⟩

/-- The scaling factor $\alpha_K = \frac{2^K - 1/2}{b - c}$ mapping the interval $[0, b - c]$ onto
$[0, 2^K - 1/2]$. -/
def ineqScale (b c : ℝ) (K : ℕ) : ℝ :=
  ((2 : ℝ) ^ K - 1 / 2) / (b - c)

theorem ineqScale_def (b c : ℝ) (K : ℕ) :
    ineqScale b c K = ((2 : ℝ) ^ K - 1 / 2) / (b - c) := by rfl

/-- For every natural number $K$, $\frac{1}{2} < 2^K$. -/
theorem half_lt_two_pow (K : ℕ) : (1 / 2 : ℝ) < (2 : ℝ) ^ K := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  linarith

/-- When $c < b$, the scaling factor $\alpha_K = \frac{2^K - 1/2}{b - c}$ is strictly positive. -/
theorem ineqScale_pos {b c : ℝ} (hcb : c < b) (K : ℕ) : 0 < ineqScale b c K :=
  div_pos (by linarith [half_lt_two_pow K]) (sub_pos.mpr hcb)

/-- When $c < b$, multiplying the scaling factor $\alpha_K$ by $b - c$ yields $2^K - 1/2$. -/
theorem ineqScale_mul_sub {b c : ℝ} (hcb : c < b) (K : ℕ) :
    ineqScale b c K * (b - c) = (2 : ℝ) ^ K - 1 / 2 :=
  div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hcb))

/-- For $c < b$ and $c \le \bm{a}^\intercal \bm{x}$, the inequality $\bm{a}^\intercal \bm{x} \le b$
is equivalent to the rescaled bound
$0 \le \frac{2^K - 1/2}{b - c}(\bm{a}^\intercal \bm{x} - c) \le 2^K - \frac{1}{2}$. -/
theorem rescaled_dotProduct_bounds_iff {n : Type*} [Fintype n] (a : n → ℝ) {b c : ℝ}
    (hcb : c < b) (K : ℕ) {x : n → ℝ} (hcx : c ≤ a ⬝ᵥ x) :
    a ⬝ᵥ x ≤ b ↔
      0 ≤ ineqScale b c K * (a ⬝ᵥ x - c) ∧
        ineqScale b c K * (a ⬝ᵥ x - c) ≤ (2 : ℝ) ^ K - 1 / 2 := by
  have hα : 0 < ineqScale b c K := ineqScale_pos hcb K
  have hmul : ineqScale b c K * (b - c) = (2 : ℝ) ^ K - 1 / 2 := ineqScale_mul_sub hcb K
  constructor
  · intro hxb
    refine ⟨mul_nonneg (le_of_lt hα) (sub_nonneg.mpr hcx), ?_⟩
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hxb c) (le_of_lt hα)
  · rintro ⟨_, hub⟩
    rw [← hmul] at hub
    linarith [le_of_mul_le_mul_left hub hα]

/-! ### 4. Integer-slack penalty and half-integer failure -/

/-- The unscaled integer-slack penalty function
$P_{\mathrm{int}}(\bm{x}, \bm{z}) = \left(\bm{a}^\intercal \bm{x} - c -
\sum_{i=0}^{I-2} 2^i z_i - z_{I-1}(2^I - 1 - b + c)\right)^2$. -/
def intSlackPenalty {n : Type*} [Fintype n] (a : n → ℝ) (b c : ℝ) (I : ℕ)
    (x : n → ℝ) (z : Fin (I - 1) → ℝ) (z_last : ℝ) : ℝ :=
  (a ⬝ᵥ x - c - binaryAncillaVal z - z_last * ((2 : ℝ) ^ I - 1 - b + c)) ^ 2

theorem intSlackPenalty_def {n : Type*} [Fintype n] (a : n → ℝ) (b c : ℝ) (I : ℕ)
    (x : n → ℝ) (z : Fin (I - 1) → ℝ) (z_last : ℝ) :
    intSlackPenalty a b c I x z z_last =
      (a ⬝ᵥ x - c - binaryAncillaVal z - z_last * ((2 : ℝ) ^ I - 1 - b + c)) ^ 2 := by rfl

private lemma exists_int_of_isBinary {x : ℝ} (hx : IsBinary x) : ∃ k : ℤ, x = (k : ℝ) := by
  rcases hx with rfl | rfl
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩

private lemma exists_nat_binaryAncillaVal :
    ∀ {M : ℕ} {z : Fin M → ℝ}, IsBinaryVec z → ∃ k₁ : ℕ, binaryAncillaVal z = (k₁ : ℝ)
  | 0, z, _ => ⟨0, by simp⟩
  | M + 1, z, hz => by
      have hsplit : binaryAncillaVal z =
          binaryAncillaVal (fun i : Fin M ↦ z i.castSucc) + 2 ^ M * z (Fin.last M) := by
        simp [Fin.sum_univ_castSucc]
      rcases exists_nat_binaryAncillaVal
        ((isBinaryVec_iff _).mpr fun i ↦ (isBinaryVec_iff z).mp hz i.castSucc) with ⟨k₀, hk₀⟩
      rcases (isBinaryVec_iff z).mp hz (Fin.last M) with h0 | h1
      · exact ⟨k₀, by rw [hsplit, hk₀, h0]; ring⟩
      · exact ⟨k₀ + 2 ^ M, by rw [hsplit, hk₀, h1]; push_cast; ring⟩

private lemma quarter_le_sq_int_sub_half (m N : ℤ) :
    (1 / 4 : ℝ) ≤ ((m : ℝ) - 1 / 2 - (N : ℝ)) ^ 2 := by
  have hodd : (2 * (m - N) - 1 : ℤ) ≠ 0 := by omega
  have h1 : (1 : ℤ) ≤ (2 * (m - N) - 1 : ℤ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |2 * (m - N) - 1| := Int.one_le_abs hodd
    nlinarith [sq_abs (2 * (m - N) - 1)]
  have h1R : (1 : ℝ) ≤ ((2 * (m - N) - 1 : ℤ) : ℝ) ^ 2 := by exact_mod_cast h1
  have hid : ((m : ℝ) - 1 / 2 - (N : ℝ)) ^ 2 = ((2 * (m - N) - 1 : ℤ) : ℝ) ^ 2 / 4 := by
    push_cast; ring
  linarith

/-- When $b$ and $c$ are integers and $\bm{a}^\intercal \bm{x} = m - \frac{1}{2}$ is a
half-integer ($m \in \mathbb{Z}$; in particular, when $m \le b$, $\bm{a}^\intercal \bm{x} < b$),
the integer-slack penalty $P_{\mathrm{int}}(\bm{x}, \bm{z})$ is at least $\frac{1}{4}$ for every
binary assignment of the slack variables. -/
theorem quarter_le_intSlackPenalty_of_half_int {n : Type*} [Fintype n]
    (a : n → ℝ) (b c : ℝ) (I : ℕ)
    {mb mc m : ℤ} (hb : b = (mb : ℝ)) (hc : c = (mc : ℝ))
    {x : n → ℝ} (hx : a ⬝ᵥ x = (m : ℝ) - 1 / 2)
    {z : Fin (I - 1) → ℝ} (hz : IsBinaryVec z) {z_last : ℝ} (hz_last : IsBinary z_last) :
    1 / 4 ≤ intSlackPenalty a b c I x z z_last := by
  rcases exists_nat_binaryAncillaVal hz with ⟨k₁, hk₁⟩
  rcases exists_int_of_isBinary hz_last with ⟨k₂, hk₂⟩
  rw [intSlackPenalty_def, hx, hb, hc, hk₁, hk₂]
  set N : ℤ := mc + (k₁ : ℤ) + k₂ * ((2 : ℤ) ^ I - 1 - mb + mc)
  have hrew :
      (m : ℝ) - 1 / 2 - (mc : ℝ) - (k₁ : ℝ) -
          (k₂ : ℝ) * ((2 : ℝ) ^ I - 1 - (mb : ℝ) + (mc : ℝ)) =
        (m : ℝ) - 1 / 2 - (N : ℝ) := by
    dsimp [N]; push_cast; ring
  rw [hrew]
  exact quarter_le_sq_int_sub_half m N

/-- When $\bm{a}^\intercal \bm{x} = b + \frac{1}{2}$ (which strictly violates
$\bm{a}^\intercal \bm{x} \le b$) and $b - c = d$ is a natural number with $d < 2^{I-1}$, there
exists a binary assignment of the slack variables for which
$P_{\mathrm{int}}(\bm{x}, \bm{z}) = \frac{1}{4}$. -/
theorem exists_intSlackPenalty_eq_quarter_of_eq_add_half {n : Type*} [Fintype n]
    (a : n → ℝ) (b c : ℝ) (I : ℕ) {d : ℕ} (hd : d < 2 ^ (I - 1)) (hbc : b - c = (d : ℝ))
    {x : n → ℝ} (hx : a ⬝ᵥ x = b + 1 / 2) :
    x ∉ feasibleSet a b ∧
      ∃ z : Fin (I - 1) → ℝ, ∃ z_last : ℝ,
        IsBinaryVec z ∧ IsBinary z_last ∧ intSlackPenalty a b c I x z z_last = 1 / 4 := by
  refine ⟨fun hmem ↦ by linarith [hmem.2], binaryAncillaOfNat (I - 1) d, 0,
    isBinaryVec_binaryAncillaOfNat (I - 1) d, isBinary_zero, ?_⟩
  rw [intSlackPenalty_def, binaryAncillaVal_binaryAncillaOfNat hd, hx, ← hbc]
  ring

/-! ### 5. Approximate linear-inequality penalty definition -/

/-- The rescaled approximate linear-inequality penalty function
$P(\bm{x}, \bm{z}) = \left(\frac{2^K - 1/2}{b - c}(\bm{a}^\intercal \bm{x} - c) -
\sum_{i=0}^{K-1} 2^i z_i\right)^2$. -/
def ineqPenalty {n : Type*} [Fintype n] {K : ℕ} (a : n → ℝ) (b c : ℝ)
    (x : n → ℝ) (z : Fin K → ℝ) : ℝ :=
  (ineqScale b c K * (a ⬝ᵥ x - c) - binaryAncillaVal z) ^ 2

theorem ineqPenalty_def {n : Type*} [Fintype n] {K : ℕ} (a : n → ℝ) (b c : ℝ)
    (x : n → ℝ) (z : Fin K → ℝ) :
    ineqPenalty a b c x z = (ineqScale b c K * (a ⬝ᵥ x - c) - binaryAncillaVal z) ^ 2 := by rfl

/-- The approximate inequality penalty $P(\bm{x}, \bm{z})$ is always nonnegative. -/
theorem ineqPenalty_nonneg {n : Type*} [Fintype n] {K : ℕ} (a : n → ℝ) (b c : ℝ)
    (x : n → ℝ) (z : Fin K → ℝ) :
    0 ≤ ineqPenalty a b c x z :=
  sq_nonneg _

/-! ### 6. Pairwise and cubic degree reduction -/

/-- The Rosenberg pairwise degree-reduction penalty
$M(x_1, x_2, z) = x_1 x_2 - 2 z (x_1 + x_2) + 3 z$ enforcing the product constraint $z = x_1 x_2$
on binary variables $x_1, x_2, z \in \{0, 1\}$. -/
def degReductionPenalty (x₁ x₂ z : ℝ) : ℝ :=
  x₁ * x₂ - 2 * z * (x₁ + x₂) + 3 * z

theorem degReductionPenalty_def (x₁ x₂ z : ℝ) :
    degReductionPenalty x₁ x₂ z = x₁ * x₂ - 2 * z * (x₁ + x₂) + 3 * z := by rfl

/-- On binary variables $x_1, x_2, z \in \{0, 1\}$, the degree-reduction penalty
$M(x_1, x_2, z)$ is always nonnegative. -/
theorem degReductionPenalty_nonneg {x₁ x₂ z : ℝ}
    (hx₁ : IsBinary x₁) (hx₂ : IsBinary x₂) (hz : IsBinary z) :
    0 ≤ degReductionPenalty x₁ x₂ z := by
  rw [degReductionPenalty_def]
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num

/-- On binary variables $x_1, x_2, z \in \{0, 1\}$, the degree-reduction penalty
$M(x_1, x_2, z)$ vanishes if and only if $x_1 x_2 = z$. -/
theorem degReductionPenalty_eq_zero_iff {x₁ x₂ z : ℝ}
    (hx₁ : IsBinary x₁) (hx₂ : IsBinary x₂) (hz : IsBinary z) :
    degReductionPenalty x₁ x₂ z = 0 ↔ x₁ * x₂ = z := by
  rw [degReductionPenalty_def]
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num

/-- Whenever $x_1 x_2 \ne z$ for binary variables $x_1, x_2, z \in \{0, 1\}$, the
degree-reduction penalty satisfies $1 \le M(x_1, x_2, z)$. -/
theorem one_le_degReductionPenalty_of_ne {x₁ x₂ z : ℝ}
    (hx₁ : IsBinary x₁) (hx₂ : IsBinary x₂) (hz : IsBinary z) (hne : x₁ * x₂ ≠ z) :
    1 ≤ degReductionPenalty x₁ x₂ z := by
  rw [degReductionPenalty_def]
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | (norm_num; done) | (exfalso; exact hne (by norm_num))

/-- Substituting $z = x_2 x_3$ enforced by $M(x_2, x_3, z) = 0$ reduces the cubic monomial
$x_1 x_2 x_3$ to the quadratic expression $x_1 z + \lambda M(x_2, x_3, z)$. -/
theorem cubic_degReduction_eq {x₁ x₂ x₃ z lam : ℝ}
    (hx₂ : IsBinary x₂) (hx₃ : IsBinary x₃) (hz : IsBinary z)
    (hM : degReductionPenalty x₂ x₃ z = 0) :
    x₁ * z + lam * degReductionPenalty x₂ x₃ z = x₁ * x₂ * x₃ := by
  have hprod : x₂ * x₃ = z := (degReductionPenalty_eq_zero_iff hx₂ hx₃ hz).mp hM
  rw [hM, ← hprod]; ring

/-- Whenever $|x_1| \le \lambda$ (in particular, $\lambda \ge 1$ when $x_1 \in \{0, 1\}$),
minimizing the quadratic penalty expression $x_1 z + \lambda M(x_2, x_3, z)$ over binary
$z \in \{0, 1\}$ recovers the exact cubic product $x_1 x_2 x_3$. -/
theorem csInf_cubic_degReduction_eq {x₁ x₂ x₃ lam : ℝ}
    (hx₂ : IsBinary x₂) (hx₃ : IsBinary x₃) (hlam : |x₁| ≤ lam) :
    sInf ((fun z : ℝ ↦ x₁ * z + lam * degReductionPenalty x₂ x₃ z) '' {z | IsBinary z}) =
      x₁ * x₂ * x₃ := by
  refine IsLeast.csInf_eq ⟨⟨x₂ * x₃, hx₂.mul hx₃, ?_⟩, ?_⟩
  · dsimp only
    have hM : degReductionPenalty x₂ x₃ (x₂ * x₃) = 0 :=
      (degReductionPenalty_eq_zero_iff hx₂ hx₃ (hx₂.mul hx₃)).mpr rfl
    rw [hM]; ring
  · rintro _ ⟨z, hz, rfl⟩
    dsimp only
    by_cases hne : x₂ * x₃ = z
    · have hM : degReductionPenalty x₂ x₃ z = 0 :=
        (degReductionPenalty_eq_zero_iff hx₂ hx₃ hz).mpr hne
      rw [hM, ← hne]; linarith
    · have h1 : 1 ≤ degReductionPenalty x₂ x₃ z :=
        one_le_degReductionPenalty_of_ne hx₂ hx₃ hz hne
      have hlam0 : 0 ≤ lam := le_trans (abs_nonneg x₁) hlam
      have hdiff : |z - x₂ * x₃| ≤ 1 := by
        rcases hz with rfl | rfl <;> rcases (hx₂.mul hx₃) with hprod | hprod <;>
          rw [hprod] <;> norm_num
      have hx₁_diff : -lam ≤ x₁ * (z - x₂ * x₃) := by
        have habs : |x₁ * (z - x₂ * x₃)| ≤ lam * 1 := by
          rw [abs_mul]
          exact mul_le_mul hlam hdiff (abs_nonneg _) hlam0
        linarith [neg_abs_le (x₁ * (z - x₂ * x₃))]
      nlinarith

end Papers.arxiv_2212_01625

end
