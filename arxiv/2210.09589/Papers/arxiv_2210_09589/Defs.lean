module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Kanzow, Alexandra Schwarz, Felix Weiß, "The Sparse(st) Optimization Problem:
Reformulations, Optimality, Stationarity, and Numerical Results", arXiv:2210.09589 (v1,
preprint dated October 6, 2022; arXiv submission 2022-10-18), https://arxiv.org/abs/2210.09589.
Original paper copyright (c) 2022 Christian Kanzow, Alexandra Schwarz, Felix Weiß, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import PaperLib.Optimization.SparseSphere.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Problem Formulations, Lagrangians, and KKT Conditions for Sparse Optimization

Core definitions, smooth reformulations, Lagrangians, and `Optimization.NonlinearProgram`
identifications for the sparse optimization problem `(SPO)` from `arXiv:2210.09589v1`
(Sections 1–2 and 4):

1. **Vector operations and active index sets**: all-ones vector `allOnes`, Hadamard product
   `hadamard`, diagonal matrix `diagMatrix`, zero-component index set `zeroIndexSet` ($I_0(x)$),
   active inequality index set `activeIneqSet` ($I_g(x)$), and constrained feasible set
   `constrainedSet`.
2. **Sparse problem formulations**: objective and feasible sets for `(SPO)` (`spoObj`), `(MIP)`
   (`mipFeasible`), `(SPOlin)` (`spoLinObj`, `spoLinFeasible`, `spoLinFeasibleSet`), and
   `(SPOsq)` (`spoSqObj`, `spoSqFeasible`, `spoSqFeasibleSet`), plus the canonical indicator
   vector `optY`.
3. **Nonlinear-program bridges**: `spoLinNLP`, `spoSqNLP`, and `tightenedNLP`, with exact
   feasibility equivalences.
4. **Lagrangians and KKT systems**: `lagrangianSP` ($L^{SP}$), `lagrangianLin` ($L^{lin}$),
   `lagrangianSq` ($L^{sq}$), gradient calculus rules, explicit KKT predicates `IsKKTSPOLin` and
   `IsKKTSPOSq`, and bidirectional equivalences with `Optimization.NonlinearProgram.IsKKTPoint`.

## Main declarations

- `allOnes`, `hadamard`, `diagMatrix`,
  `zeroIndexSet`, `activeIneqSet`,
  `constrainedSet`.
- `spoObj`, `mipFeasible`, `spoLinObj`,
  `spoLinFeasible`, `spoLinFeasibleSet`,
  `spoSqObj`, `spoSqFeasible`,
  `spoSqFeasibleSet`, `optY`.
- `spoLinNLP`, `spoSqNLP`,
  `tightenedNLP`.
- `lagrangianSP`, `lagrangianLin`,
  `lagrangianSq`, `IsKKTSPOLin`,
  `IsKKTSPOSq`, `isKKTSPOLin_iff_nonlinearProgram`,
  `isKKTSPOSq_iff_nonlinearProgram`.

## Source correspondence

Corresponds to `PaperUmformulierung.tex`:
- Section 1 (`\ref{SparseOpt}`): `spoObj`, `constrainedSet`, `zeroIndexSet`,
  `activeIneqSet`, `diagMatrix`, `hadamard`, `allOnes`.
- Section 2: `mipFeasible`, `spoLinObj`,
  `spoLinFeasible`, `spoSqObj`, `spoSqFeasible`, `spoLinNLP`, `spoSqNLP`.
- Section 4 (lines 727–778, `\eqref{KKTs}`–`\eqref{eqn:NCP}`,
  `\eqref{KKTstart}`–`\eqref{Ortho2}`, `\eqref{Eq:TNLP}`): `lagrangianSP`, `lagrangianLin`,
  `lagrangianSq`, `IsKKTSPOLin`, `IsKKTSPOSq`, `tightenedNLP`.
-/

public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2210_09589

/-! ### 1. Euclidean Vector Operations and Active Index Sets -/

section VectorOps

/-- The all-ones vector $e = (1, \ldots, 1)^T$ in `EuclideanSpace ℝ (Fin n)`. -/
def allOnes (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)

/-- Coordinate evaluation of `allOnes`. -/
@[simp, grind =] theorem allOnes_apply (n : ℕ) (i : Fin n) : allOnes n i = 1 := by rfl

/-- Inner product with `allOnes n` equals the coordinate sum. -/
@[simp, grind =] theorem inner_allOnes_eq_sum {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ⟪allOnes n, y⟫_ℝ = ∑ i : Fin n, y i := by
  simp [PiLp.inner_apply, mul_comm]

/-- Right inner product with `allOnes n` equals the coordinate sum. -/
@[simp, grind =] theorem inner_allOnes_right_eq_sum {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ⟪y, allOnes n⟫_ℝ = ∑ i : Fin n, y i := by
  rw [real_inner_comm, inner_allOnes_eq_sum]

/-- Componentwise Hadamard product $x \circ y$ on `EuclideanSpace ℝ (Fin n)`. -/
def hadamard {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ x i * y i

/-- Coordinate evaluation of `hadamard`. -/
@[simp, grind =] theorem hadamard_apply {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hadamard x y i = x i * y i := by rfl

/-- Commutativity of the Hadamard product. -/
theorem hadamard_comm {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    hadamard x y = hadamard y x := by ext i; simp [mul_comm]

/-- Associativity of the Hadamard product. -/
theorem hadamard_assoc {n : ℕ} (x y z : EuclideanSpace ℝ (Fin n)) :
    hadamard (hadamard x y) z = hadamard x (hadamard y z) := by ext i; simp [mul_assoc]

/-- Left zero absorption for the Hadamard product. -/
@[simp, grind =] theorem hadamard_zero_left {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    hadamard 0 y = 0 := by ext i; simp

/-- Right zero absorption for the Hadamard product. -/
@[simp, grind =] theorem hadamard_zero_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    hadamard x 0 = 0 := by ext i; simp

/-- Left identity law for `allOnes` under the Hadamard product. -/
@[simp, grind =] theorem hadamard_allOnes_left {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    hadamard (allOnes n) y = y := by ext i; simp

/-- Right identity law for `allOnes` under the Hadamard product. -/
@[simp, grind =] theorem hadamard_allOnes_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    hadamard x (allOnes n) = x := by ext i; simp

/-- Left distributivity of the Hadamard product over vector addition. -/
theorem hadamard_add_left {n : ℕ} (x₁ x₂ y : EuclideanSpace ℝ (Fin n)) :
    hadamard (x₁ + x₂) y = hadamard x₁ y + hadamard x₂ y := by ext i; simp [add_mul]

/-- Right distributivity of the Hadamard product over vector addition. -/
theorem hadamard_add_right {n : ℕ} (x y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    hadamard x (y₁ + y₂) = hadamard x y₁ + hadamard x y₂ := by ext i; simp [mul_add]

/-- Left distributivity of the Hadamard product over subtraction. -/
theorem hadamard_sub_left {n : ℕ} (x₁ x₂ y : EuclideanSpace ℝ (Fin n)) :
    hadamard (x₁ - x₂) y = hadamard x₁ y - hadamard x₂ y := by ext i; simp [sub_mul]

/-- Right distributivity of the Hadamard product over subtraction. -/
theorem hadamard_sub_right {n : ℕ} (x y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    hadamard x (y₁ - y₂) = hadamard x y₁ - hadamard x y₂ := by ext i; simp [mul_sub]

/-- Left scalar compatibility of the Hadamard product. -/
theorem hadamard_smul_left {n : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    hadamard (c • x) y = c • hadamard x y := by ext i; simp [mul_assoc]

/-- Right scalar compatibility of the Hadamard product. -/
theorem hadamard_smul_right {n : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    hadamard x (c • y) = c • hadamard x y := by ext i; simp [mul_left_comm]

/-- Componentwise vanishing characterization of `hadamard x y = 0`. -/
@[grind =] theorem hadamard_eq_zero_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} :
    hadamard x y = 0 ↔ ∀ i : Fin n, x i * y i = 0 := by
  rw [WithLp.ext_iff]; exact funext_iff.trans (forall_congr' fun _ ↦ Iff.rfl)

/-- Coordinate sum expansion of `⟪a, hadamard x y⟫_ℝ`. -/
theorem inner_hadamard_eq_sum {n : ℕ} (a x y : EuclideanSpace ℝ (Fin n)) :
    ⟪a, hadamard x y⟫_ℝ = ∑ i : Fin n, a i * (x i * y i) := by
  simp [PiLp.inner_apply, mul_comm]

/-- Self-adjointness of the Hadamard product with respect to the inner product. -/
theorem inner_hadamard_comm {n : ℕ} (a x y : EuclideanSpace ℝ (Fin n)) :
    ⟪a, hadamard x y⟫_ℝ = ⟪hadamard a x, y⟫_ℝ := by
  simp [PiLp.inner_apply, mul_assoc, mul_comm]

/-- Diagonal matrix `diag(x)` associated to `x : EuclideanSpace ℝ (Fin n)`. -/
def diagMatrix {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal x.ofLp

/-- Entrywise evaluation of `diagMatrix`. -/
@[simp, grind =] theorem diagMatrix_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    diagMatrix x i j = if i = j then x i else 0 := by
  simp [diagMatrix, Matrix.diagonal_apply]

/-- Matrix-vector product with `diagMatrix x` equals the Hadamard product. -/
theorem diagMatrix_mulVec {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    diagMatrix x *ᵥ y.ofLp = (hadamard x y).ofLp := by
  ext i; simp [diagMatrix, Matrix.mulVec_diagonal]

/-- Index set $I_0(x) = \{i \mid x_i = 0\}$ of zero components of `x`. -/
def zeroIndexSet {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Set (Fin n) := {i | x i = 0}

/-- Membership characterization for `zeroIndexSet`. -/
@[simp, grind =] theorem mem_zeroIndexSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ zeroIndexSet x ↔ x i = 0 := Iff.rfl

/-- Active inequality index set $I_g(x) = \{j \mid g_j(x) = 0\}$ for constraints `g(x) ≤ 0`. -/
def activeIneqSet {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Set (Fin m) := {j | g x j = 0}

/-- Membership characterization for `activeIneqSet`. -/
@[simp, grind =] theorem mem_activeIneqSet_iff {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {j : Fin m} :
    j ∈ activeIneqSet g x ↔ g x j = 0 := Iff.rfl

/-- Nonlinear constraint feasible set $X = \{ x \in \mathbb{R}^n \mid g(x) \le 0,\; h(x) = 0 \}$. -/
def constrainedSet {n m p : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ j : Fin m, g x j ≤ 0) ∧ (∀ k : Fin p, h x k = 0)}

/-- Membership characterization for `constrainedSet`. -/
@[grind =] theorem mem_constrainedSet_iff {n m p : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ constrainedSet g h ↔ (∀ j : Fin m, g x j ≤ 0) ∧ (∀ k : Fin p, h x k = 0) := Iff.rfl

end VectorOps

/-! ### 2. Problem Formulations `(SPO)`, `(MIP)`, `(SPOlin)`, and `(SPOsq)` -/

section ProblemFormulations

/-- Objective function $f(x) + \rho \|x\|_0$ of the sparse optimization problem `(SPO)`. -/
noncomputable def spoObj {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + ρ * (EuclideanSpace.l0Norm x : ℝ)

/-- Evaluation formula for `spoObj`. -/
@[grind =] theorem spoObj_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    spoObj f ρ x = f x + ρ * (EuclideanSpace.l0Norm x : ℝ) := by rfl

/-- Feasibility for the mixed-integer reformulation `(MIP)`:
$x \in X$, $x \circ y = 0$, and $y \in \{0, 1\}^n$. -/
def mipFeasible {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ X ∧ hadamard x y = 0 ∧ ∀ i : Fin n, y i = 0 ∨ y i = 1

/-- Componentwise characterization of `mipFeasible`. -/
@[grind =] theorem mipFeasible_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} :
    mipFeasible X x y ↔ x ∈ X ∧ hadamard x y = 0 ∧ ∀ i : Fin n, y i = 0 ∨ y i = 1 := Iff.rfl

/-- Objective $f(x) + \rho (n - e^T y)$ of `(MIP)` and `(SPOlin)`. -/
noncomputable def spoLinObj {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + ρ * ((n : ℝ) - ⟪allOnes n, y⟫_ℝ)

/-- Evaluation formula for `spoLinObj`. -/
@[grind =] theorem spoLinObj_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    spoLinObj f ρ x y = f x + ρ * ((n : ℝ) - ⟪allOnes n, y⟫_ℝ) := by rfl

/-- Feasibility for the linear continuous reformulation `(SPOlin)`:
$x \in X$, $x \circ y = 0$, and $y \le e$. -/
def spoLinFeasible {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ X ∧ hadamard x y = 0 ∧ ∀ i : Fin n, y i ≤ 1

/-- Componentwise characterization of `spoLinFeasible`. -/
@[grind =] theorem spoLinFeasible_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} :
    spoLinFeasible X x y ↔ x ∈ X ∧ hadamard x y = 0 ∧ ∀ i : Fin n, y i ≤ 1 := Iff.rfl

/-- Feasible set of `(SPOlin)` in the product space `(x, y)`. -/
def spoLinFeasibleSet {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | spoLinFeasible X p.1 p.2}

/-- Membership characterization for `spoLinFeasibleSet`. -/
@[simp, grind =] theorem mem_spoLinFeasibleSet_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    p ∈ spoLinFeasibleSet X ↔ spoLinFeasible X p.1 p.2 := Iff.rfl

/-- Objective $f(x) + \frac{\rho}{2} \sum_{i=1}^n y_i (y_i - 2)$ of `(SPOsq)`. -/
noncomputable def spoSqObj {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + (ρ / 2) * ∑ i : Fin n, y i * (y i - 2)

/-- Evaluation formula for `spoSqObj`. -/
@[grind =] theorem spoSqObj_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    spoSqObj f ρ x y = f x + (ρ / 2) * ∑ i : Fin n, y i * (y i - 2) := by rfl

/-- Feasibility for the quadratic continuous reformulation `(SPOsq)`:
$x \in X$ and $x \circ y = 0$. -/
def spoSqFeasible {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ X ∧ hadamard x y = 0

/-- Componentwise characterization of `spoSqFeasible`. -/
@[grind =] theorem spoSqFeasible_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} :
    spoSqFeasible X x y ↔ x ∈ X ∧ hadamard x y = 0 := Iff.rfl

/-- Feasible set of `(SPOsq)` in the product space `(x, y)`. -/
def spoSqFeasibleSet {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | spoSqFeasible X p.1 p.2}

/-- Membership characterization for `spoSqFeasibleSet`. -/
@[simp, grind =] theorem mem_spoSqFeasibleSet_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    p ∈ spoSqFeasibleSet X ↔ spoSqFeasible X p.1 p.2 := Iff.rfl

/-- Every `(SPOlin)`-feasible pair is also `(SPOsq)`-feasible. -/
theorem spoLinFeasible.spoSqFeasible {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (h : spoLinFeasible X x y) : spoSqFeasible X x y :=
  ⟨h.1, h.2.1⟩

/-- Canonical binary indicator vector $y^*_i = 1$ for $i \in I_0(x)$ and $y^*_i = 0$ otherwise. -/
noncomputable def optY {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical exact WithLp.toLp 2 fun i ↦ if x i = 0 then (1 : ℝ) else 0

/-- Coordinate evaluation of `optY`. -/
@[simp, grind =] theorem optY_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    optY x i = by classical exact if x i = 0 then 1 else 0 := by rfl

/-- Orthogonality `hadamard x (optY x) = 0` for the canonical indicator `optY x`. -/
theorem hadamard_optY {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    hadamard x (optY x) = 0 := by
  classical
  rw [hadamard_eq_zero_iff]; intro i
  by_cases hi : x i = 0 <;> simp [hi]

/-- Feasibility of `(x, optY x)` for `(MIP)` whenever `x ∈ X`. -/
theorem optY_mem_mipFeasible {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) : mipFeasible X x (optY x) := by
  classical
  refine ⟨hx, hadamard_optY x, fun i ↦ ?_⟩
  by_cases hi : x i = 0 <;> simp [hi]

/-- Feasibility of `(x, optY x)` for `(SPOlin)` whenever `x ∈ X`. -/
theorem optY_mem_spoLinFeasible {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) : spoLinFeasible X x (optY x) := by
  classical
  refine ⟨hx, hadamard_optY x, fun i ↦ ?_⟩
  by_cases hi : x i = 0 <;> simp [hi]

/-- Feasibility of `(x, optY x)` for `(SPOsq)` whenever `x ∈ X`. -/
theorem optY_mem_spoSqFeasible {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) : spoSqFeasible X x (optY x) :=
  ⟨hx, hadamard_optY x⟩

private lemma card_sub_sum_optY_eq_l0Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (n : ℝ) - ∑ i : Fin n, optY x i = (EuclideanSpace.l0Norm x : ℝ) := by
  classical
  have hl0 : (EuclideanSpace.l0Norm x : ℝ) = ∑ i : Fin n, if x i = 0 then (0 : ℝ) else 1 := by
    rw [EuclideanSpace.l0Norm_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i = 0 <;> simp [hi]
  have hy : ∑ i : Fin n, optY x i = ∑ i : Fin n, if x i = 0 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i = 0 <;> simp [hi]
  have hsum : (EuclideanSpace.l0Norm x : ℝ) + ∑ i : Fin n, optY x i = (n : ℝ) := by
    rw [hl0, hy, ← Finset.sum_add_distrib]
    have hconst : ∑ i : Fin n, ((if x i = 0 then (0 : ℝ) else 1) +
        (if x i = 0 then (1 : ℝ) else 0)) = ∑ _ : Fin n, (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases hi : x i = 0 <;> simp [hi]
    rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith

/-- Objective equality between `spoLinObj` at `(x, optY x)` and `spoObj`. -/
theorem spoLinObj_optY {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    spoLinObj f ρ x (optY x) = spoObj f ρ x := by
  rw [spoLinObj_apply, spoObj_apply, inner_allOnes_eq_sum, card_sub_sum_optY_eq_l0Norm]

/-- Objective value of `spoSqObj` at `(x, optY x)` via `l0Norm x`. -/
theorem spoSqObj_optY {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    spoSqObj f ρ x (optY x) = f x + (ρ / 2) * ((EuclideanSpace.l0Norm x : ℝ) - n) := by
  classical
  rw [spoSqObj_apply]
  have hsum : ∑ i : Fin n, optY x i * (optY x i - 2) = (EuclideanSpace.l0Norm x : ℝ) - n := by
    have h1 : ∑ i : Fin n, optY x i * (optY x i - 2) = -∑ i : Fin n, optY x i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : x i = 0
      · simp [hi]; norm_num
      · simp [hi]
    rw [h1, ← card_sub_sum_optY_eq_l0Norm x]; ring
  rw [hsum]

end ProblemFormulations

/-! ### 3. Bridges to `Optimization.NonlinearProgram` -/

section NonlinearProgramBridge

/-- `Optimization.NonlinearProgram` realization of `(SPOlin)` on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def spoLinNLP {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (Fin p ⊕ Fin n) (Fin m ⊕ Fin n) where
  obj z := spoLinObj f ρ z.1 z.2
  eqCon := Sum.elim (fun k z ↦ h z.1 k) (fun i z ↦ z.1 i * z.2 i)
  ineqCon := Sum.elim (fun j z ↦ -g z.1 j) (fun i z ↦ 1 - z.2 i)

/-- `Optimization.NonlinearProgram` realization of `(SPOsq)` on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def spoSqNLP {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (Fin p ⊕ Fin n) (Fin m) where
  obj z := spoSqObj f ρ z.1 z.2
  eqCon := Sum.elim (fun k z ↦ h z.1 k) (fun i z ↦ z.1 i * z.2 i)
  ineqCon j z := -g z.1 j

/-- Tightened nonlinear program enforcing `x_i = 0` on `zeroIndexSet xStar`. -/
def tightenedNLP {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n))
      (Fin p ⊕ {i : Fin n // xStar i = 0}) (Fin m) where
  obj := f
  eqCon := Sum.elim (fun k x ↦ h x k) (fun i x ↦ x i.1)
  ineqCon j x := -g x j

/-- Objective field of `spoLinNLP`. -/
@[simp, grind =] theorem spoLinNLP_obj {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ) :
    (spoLinNLP f g h ρ).obj = fun z ↦ spoLinObj f ρ z.1 z.2 := by rfl

/-- Equality constraint field of `spoLinNLP` on `Sum.inl`. -/
@[simp, grind =] theorem spoLinNLP_eqCon_inl {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ) (k : Fin p) :
    (spoLinNLP f g h ρ).eqCon (Sum.inl k) = fun z ↦ h z.1 k := by rfl

/-- Complementarity equality constraint of `spoLinNLP` on `Sum.inr`. -/
@[simp, grind =] theorem spoLinNLP_eqCon_inr {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ) (i : Fin n) :
    (spoLinNLP f g h ρ).eqCon (Sum.inr i) = fun z ↦ z.1 i * z.2 i := by rfl

/-- Inequality constraint field of `spoLinNLP` on `Sum.inl`. -/
@[simp, grind =] theorem spoLinNLP_ineqCon_inl {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ) (j : Fin m) :
    (spoLinNLP f g h ρ).ineqCon (Sum.inl j) = fun z ↦ -g z.1 j := by rfl

/-- Upper-bound inequality constraint of `spoLinNLP` on `Sum.inr`. -/
@[simp, grind =] theorem spoLinNLP_ineqCon_inr {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ) (i : Fin n) :
    (spoLinNLP f g h ρ).ineqCon (Sum.inr i) = fun z ↦ 1 - z.2 i := by rfl

/-- Objective field of `spoSqNLP`. -/
@[simp, grind =] theorem spoSqNLP_obj {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ) :
    (spoSqNLP f g h ρ).obj = fun z ↦ spoSqObj f ρ z.1 z.2 := by rfl

/-- Equality constraint field of `spoSqNLP` on `Sum.inl`. -/
@[simp, grind =] theorem spoSqNLP_eqCon_inl {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ) (k : Fin p) :
    (spoSqNLP f g h ρ).eqCon (Sum.inl k) = fun z ↦ h z.1 k := by rfl

/-- Complementarity equality constraint of `spoSqNLP` on `Sum.inr`. -/
@[simp, grind =] theorem spoSqNLP_eqCon_inr {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ) (i : Fin n) :
    (spoSqNLP f g h ρ).eqCon (Sum.inr i) = fun z ↦ z.1 i * z.2 i := by rfl

/-- Inequality constraint field of `spoSqNLP`. -/
@[simp, grind =] theorem spoSqNLP_ineqCon {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ) (j : Fin m) :
    (spoSqNLP f g h ρ).ineqCon j = fun z ↦ -g z.1 j := by rfl

/-- Objective field of `tightenedNLP`. -/
@[simp, grind =] theorem tightenedNLP_obj {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    (tightenedNLP f g h xStar).obj = f := by rfl

/-- Equality constraint field of `tightenedNLP` on `Sum.inl`. -/
@[simp, grind =] theorem tightenedNLP_eqCon_inl {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (k : Fin p) :
    (tightenedNLP f g h xStar).eqCon (Sum.inl k) = fun x ↦ h x k := by rfl

/-- Zero-coordinate equality constraint of `tightenedNLP` on `Sum.inr`. -/
@[simp, grind =] theorem tightenedNLP_eqCon_inr {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (i : {i : Fin n // xStar i = 0}) :
    (tightenedNLP f g h xStar).eqCon (Sum.inr i) = fun x ↦ x i.1 := by rfl

/-- Inequality constraint field of `tightenedNLP`. -/
@[simp, grind =] theorem tightenedNLP_ineqCon {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    (tightenedNLP f g h xStar).ineqCon j = fun x ↦ -g x j := by rfl

/-- Feasibility equivalence between `spoLinNLP` and `spoLinFeasible`. -/
theorem spoLinNLP_isFeasible_iff {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    (spoLinNLP f g h ρ).IsFeasible z ↔ spoLinFeasible (constrainedSet g h) z.1 z.2 := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, spoLinNLP, spoLinFeasible_iff,
    mem_constrainedSet_iff, hadamard_eq_zero_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    exact ⟨⟨fun j ↦ neg_nonneg.1 (hineq (Sum.inl j)), fun k ↦ heq (Sum.inl k)⟩,
      fun i ↦ heq (Sum.inr i), fun i ↦ sub_nonneg.1 (hineq (Sum.inr i))⟩
  · rintro ⟨⟨hg, hh⟩, hxy, hy⟩
    refine ⟨?_, ?_⟩
    · rintro (k | i) <;> [exact hh k; exact hxy i]
    · rintro (j | i) <;> [exact neg_nonneg.2 (hg j); exact sub_nonneg.2 (hy i)]

/-- Feasible set equality between `spoLinNLP` and `spoLinFeasibleSet`. -/
theorem spoLinNLP_feasibleSet_eq {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ) :
    (spoLinNLP f g h ρ).feasibleSet = spoLinFeasibleSet (constrainedSet g h) := by
  ext z
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, spoLinNLP_isFeasible_iff,
    mem_spoLinFeasibleSet_iff]

/-- Feasibility equivalence between `spoSqNLP` and `spoSqFeasible`. -/
theorem spoSqNLP_isFeasible_iff {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    (spoSqNLP f g h ρ).IsFeasible z ↔ spoSqFeasible (constrainedSet g h) z.1 z.2 := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, spoSqNLP, spoSqFeasible_iff,
    mem_constrainedSet_iff, hadamard_eq_zero_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    exact ⟨⟨fun j ↦ neg_nonneg.1 (hineq j), fun k ↦ heq (Sum.inl k)⟩, fun i ↦ heq (Sum.inr i)⟩
  · rintro ⟨⟨hg, hh⟩, hxy⟩
    exact ⟨fun r ↦ match r with | Sum.inl k => hh k | Sum.inr i => hxy i,
      fun j ↦ neg_nonneg.2 (hg j)⟩

/-- Feasible set equality between `spoSqNLP` and `spoSqFeasibleSet`. -/
theorem spoSqNLP_feasibleSet_eq {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ) :
    (spoSqNLP f g h ρ).feasibleSet = spoSqFeasibleSet (constrainedSet g h) := by
  ext z
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, spoSqNLP_isFeasible_iff,
    mem_spoSqFeasibleSet_iff]

end NonlinearProgramBridge

/-! ### 4. Lagrangians, Gradient Rules, and Smooth Reformulation KKT Systems -/

section LagrangiansAndKKT

/-- Partial Lagrangian $L^{SP}(x, \lambda, \mu) = f(x) + \lambda^T g(x) + \mu^T h(x)$ of `(SPO)`
(without the $\ell_0$-penalty term). -/
noncomputable def lagrangianSP {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) : ℝ :=
  f x + ⟪lam, g x⟫_ℝ + ⟪mu, h x⟫_ℝ

/-- Coordinate sum expansion of `lagrangianSP`. -/
@[grind =] theorem lagrangianSP_apply {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) :
    lagrangianSP f g h x lam mu =
      f x + (∑ j : Fin m, lam j * g x j) + (∑ k : Fin p, mu k * h x k) := by
  simp [lagrangianSP, PiLp.inner_apply, mul_comm]

/-- Standard Lagrangian $L^{lin}$ of `(SPOlin)`. -/
noncomputable def lagrangianLin {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam sig : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lagrangianSP f g h x lam mu + ρ * ((n : ℝ) - ⟪allOnes n, y⟫_ℝ) +
    ⟪gam, hadamard x y⟫_ℝ + ⟪sig, y - allOnes n⟫_ℝ

/-- Standard Lagrangian $L^{sq}$ of `(SPOsq)`. -/
noncomputable def lagrangianSq {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lagrangianSP f g h x lam mu + (ρ / 2) * ∑ i : Fin n, y i * (y i - 2) +
    ⟪gam, hadamard x y⟫_ℝ

/-- Identification of `(spoLinNLP f g h ρ).lagrangian` with `lagrangianLin`. -/
theorem lagrangianLin_eq_nonlinearProgram {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam sig : EuclideanSpace ℝ (Fin n)) :
    (spoLinNLP f g h ρ).lagrangian (x, y) (Sum.elim (-mu.ofLp) (-gam.ofLp))
        (Sum.elim lam.ofLp sig.ofLp) =
      lagrangianLin f g h ρ x y lam mu gam sig := by
  simp only [Optimization.NonlinearProgram.lagrangian_apply, spoLinNLP, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg,
    lagrangianLin, lagrangianSP_apply, spoLinObj_apply, hadamard_apply, PiLp.inner_apply,
    PiLp.sub_apply, allOnes_apply, RCLike.inner_apply, conj_trivial]
  have hsig : ∑ i : Fin n, sig i * (1 - y i) = -∑ i : Fin n, (y i - 1) * sig i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hxy : ∑ i : Fin n, gam i * (x i * y i) = ∑ i : Fin n, x i * y i * gam i :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsig, hxy]; ring

/-- Identification of `(spoSqNLP f g h ρ).lagrangian` with `lagrangianSq`. -/
theorem lagrangianSq_eq_nonlinearProgram {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam : EuclideanSpace ℝ (Fin n)) :
    (spoSqNLP f g h ρ).lagrangian (x, y) (Sum.elim (-mu.ofLp) (-gam.ofLp)) lam.ofLp =
      lagrangianSq f g h ρ x y lam mu gam := by
  simp only [Optimization.NonlinearProgram.lagrangian_apply, spoSqNLP, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg,
    lagrangianSq, lagrangianSP_apply, spoSqObj_apply, inner_hadamard_eq_sum]
  ring

/-- Coordinatewise characterization of `DifferentiableAt` into `EuclideanSpace`. -/
theorem differentiableAt_euclidean_iff {n k : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin n)} :
    DifferentiableAt ℝ φ x ↔ ∀ i : Fin k, DifferentiableAt ℝ (fun z ↦ φ z i) x := by
  let e := WithLp.equiv 2 (Fin k → ℝ)
  have hcomp : φ = e.symm ∘ (fun z i ↦ φ z i) := by ext z i; rfl
  refine ⟨fun h i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x h, fun h ↦ ?_⟩
  rw [hcomp]
  exact (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearMap.differentiableAt.comp
    x (differentiableAt_pi.2 h)

/-- Coordinatewise characterization of `ContDiffAt` into `EuclideanSpace`. -/
theorem contDiffAt_euclidean_iff {n k : ℕ} {r : WithTop ℕ∞}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin n)} :
    ContDiffAt ℝ r φ x ↔ ∀ i : Fin k, ContDiffAt ℝ r (fun z ↦ φ z i) x := by
  let e := WithLp.equiv 2 (Fin k → ℝ)
  have hcomp : φ = e.symm ∘ (fun z i ↦ φ z i) := by ext z i; rfl
  refine ⟨fun h i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x h, fun h ↦ ?_⟩
  rw [hcomp]
  exact (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearMap.contDiff.contDiffAt.comp
    x (contDiffAt_pi.2 h)

/-- Regularity transfer for `lagrangianSP` from `f`, `g`, and `h`. -/
theorem contDiffAt_lagrangianSP {n m p : ℕ} {r : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (hf : ContDiffAt ℝ r f x)
    (hg : ContDiffAt ℝ r g x) (hh : ContDiffAt ℝ r h x) :
    ContDiffAt ℝ r (fun z ↦ lagrangianSP f g h z lam mu) x := by
  have heq : (fun z ↦ lagrangianSP f g h z lam mu) =
      fun z ↦ f z + (∑ j : Fin m, lam j * g z j) + (∑ k : Fin p, mu k * h z k) := by
    ext z; exact lagrangianSP_apply f g h z lam mu
  rw [heq]
  have hg' := contDiffAt_euclidean_iff.1 hg
  have hh' := contDiffAt_euclidean_iff.1 hh
  exact (hf.add (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hg' j))).add
    (ContDiffAt.sum fun k _ ↦ contDiffAt_const.mul (hh' k))

/-- Fréchet derivative formula for `lagrangianSP`. -/
theorem fderiv_lagrangianSP {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    fderiv ℝ (fun z ↦ lagrangianSP f g h z lam mu) x =
      fderiv ℝ f x + (∑ j : Fin m, lam j • fderiv ℝ (fun z ↦ g z j) x) +
        (∑ k : Fin p, mu k • fderiv ℝ (fun z ↦ h z k) x) := by
  have heq : (fun z ↦ lagrangianSP f g h z lam mu) =
      fun z ↦ f z + (∑ j : Fin m, lam j * g z j) + (∑ k : Fin p, mu k * h z k) := by
    ext z; exact lagrangianSP_apply f g h z lam mu
  rw [heq]
  have hg' := differentiableAt_euclidean_iff.1 hg
  have hh' := differentiableAt_euclidean_iff.1 hh
  exact ((hf.hasFDerivAt.fun_add (HasFDerivAt.fun_sum fun j _ ↦
    (hg' j).hasFDerivAt.const_mul (lam j))).fun_add (HasFDerivAt.fun_sum fun k _ ↦
      (hh' k).hasFDerivAt.const_mul (mu k))).fderiv

/-- Gradient expansion for `lagrangianSP`. -/
theorem gradient_lagrangianSP {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    ∇ (fun z ↦ lagrangianSP f g h z lam mu) x =
      ∇ f x + (∑ j : Fin m, lam j • ∇ (fun z ↦ g z j) x) +
        (∑ k : Fin p, mu k • ∇ (fun z ↦ h z k) x) := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  simp only [map_add, map_sum, map_smul, gradient, LinearIsometryEquiv.apply_symm_apply]
  exact fderiv_lagrangianSP lam mu hf hg hh

/-- Karush–Kuhn–Tucker conditions of the linear continuous reformulation `(SPOlin)`. -/
def IsKKTSPOLin {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam sig : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∇ (fun z ↦ lagrangianSP f g h z lam mu) x + hadamard gam y = 0 ∧
  -(ρ • allOnes n) + hadamard gam x + sig = 0 ∧
  (∀ j : Fin m, 0 ≤ lam j) ∧ (∀ j : Fin m, g x j ≤ 0) ∧
  hadamard lam (g x) = 0 ∧
  h x = 0 ∧
  hadamard x y = 0 ∧
  (∀ i : Fin n, 0 ≤ sig i) ∧ (∀ i : Fin n, y i ≤ 1) ∧
  hadamard sig (y - allOnes n) = 0

/-- Expanded characterization of `IsKKTSPOLin`. -/
@[grind =] theorem isKKTSPOLin_iff {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam sig : EuclideanSpace ℝ (Fin n)) :
    IsKKTSPOLin f g h ρ x y lam mu gam sig ↔
      ∇ (fun z ↦ lagrangianSP f g h z lam mu) x + hadamard gam y = 0 ∧
      -(ρ • allOnes n) + hadamard gam x + sig = 0 ∧
      (∀ j : Fin m, 0 ≤ lam j) ∧ (∀ j : Fin m, g x j ≤ 0) ∧
      hadamard lam (g x) = 0 ∧ h x = 0 ∧ hadamard x y = 0 ∧
      (∀ i : Fin n, 0 ≤ sig i) ∧ (∀ i : Fin n, y i ≤ 1) ∧
      hadamard sig (y - allOnes n) = 0 := Iff.rfl

/-- Karush–Kuhn–Tucker conditions of the quadratic continuous reformulation `(SPOsq)`. -/
def IsKKTSPOSq {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∇ (fun z ↦ lagrangianSP f g h z lam mu) x + hadamard gam y = 0 ∧
  ρ • (y - allOnes n) + hadamard gam x = 0 ∧
  (∀ j : Fin m, 0 ≤ lam j) ∧ (∀ j : Fin m, g x j ≤ 0) ∧
  hadamard lam (g x) = 0 ∧
  h x = 0 ∧
  hadamard x y = 0

/-- Expanded characterization of `IsKKTSPOSq`. -/
@[grind =] theorem isKKTSPOSq_iff {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam : EuclideanSpace ℝ (Fin n)) :
    IsKKTSPOSq f g h ρ x y lam mu gam ↔
      ∇ (fun z ↦ lagrangianSP f g h z lam mu) x + hadamard gam y = 0 ∧
      ρ • (y - allOnes n) + hadamard gam x = 0 ∧
      (∀ j : Fin m, 0 ≤ lam j) ∧ (∀ j : Fin m, g x j ≤ 0) ∧
      hadamard lam (g x) = 0 ∧ h x = 0 ∧ hadamard x y = 0 := Iff.rfl

private lemma fderiv_prod_fst_snd_zero_iff
    {n : ℕ} {L₁ L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} :
    L₁.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) +
      L₂.comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) = 0 ↔
      L₁ = 0 ∧ L₂ = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext v; simpa using congr_arg (fun L ↦ L (v, 0)) h
    · ext w; simpa using congr_arg (fun L ↦ L (0, w)) h
  · rintro ⟨rfl, rfl⟩; simp

/-- Fréchet derivative of the `(SPOlin)` Lagrangian with respect to `(x, y)`. -/
theorem fderiv_lagrangianLin_eq {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam sig : EuclideanSpace ℝ (Fin n))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    fderiv ℝ (fun z ↦ (spoLinNLP f g h ρ).lagrangian z (Sum.elim (-mu.ofLp) (-gam.ofLp))
        (Sum.elim lam.ofLp sig.ofLp)) (x, y) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (∇ (fun u ↦ lagrangianSP f g h u lam mu) x + hadamard gam y)).comp
        (ContinuousLinearMap.fst ℝ _ _) +
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (-(ρ • allOnes n) + hadamard gam x + sig)).comp
        (ContinuousLinearMap.snd ℝ _ _) := by
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have hsp_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      lagrangianSP f g h z.1 lam mu)
      ((fderiv ℝ (fun u ↦ lagrangianSP f g h u lam mu) x).comp fstL) (x, y) := by
    let Lf : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun z ↦ f z + (∑ j : Fin m, lam j * g z j) + (∑ k : Fin p, mu k * h z k)
    have hLf : DifferentiableAt ℝ Lf x :=
      (hf.fun_add (DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_euclidean_iff.1 hg j).const_mul (lam j))).fun_add
        (DifferentiableAt.fun_sum fun k _ ↦
          (differentiableAt_euclidean_iff.1 hh k).const_mul (mu k))
    have hlsp : DifferentiableAt ℝ (fun u ↦ lagrangianSP f g h u lam mu) x :=
      hLf.congr_of_eventuallyEq (.of_forall fun u ↦ lagrangianSP_apply f g h u lam mu)
    exact hlsp.hasFDerivAt.comp (x, y) fstL.hasFDerivAt
  have hlin_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ρ * ((n : ℝ) - ⟪allOnes n, z.2⟫_ℝ))
      ((-ρ) • (InnerProductSpace.toDual ℝ _ (allOnes n)).comp sndL) (x, y) := by
    have h1 := ((hasFDerivAt_const (n : ℝ) (x, y)).fun_sub
      ((InnerProductSpace.toDual ℝ _ (allOnes n)).hasFDerivAt.comp (x, y)
        sndL.hasFDerivAt)).const_mul ρ
    have hderiv : ρ • (0 - (InnerProductSpace.toDual ℝ _ (allOnes n)).comp sndL) =
        (-ρ) • (InnerProductSpace.toDual ℝ _ (allOnes n)).comp sndL := by
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_; simp
    exact hderiv ▸ h1
  have hgam_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪gam, hadamard z.1 z.2⟫_ℝ)
      ((InnerProductSpace.toDual ℝ _ (hadamard gam y)).comp fstL +
        (InnerProductSpace.toDual ℝ _ (hadamard gam x)).comp sndL) (x, y) := by
    have hfd := HasFDerivAt.fun_sum (u := Finset.univ) fun i : Fin n ↦ fun _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (x, y) fstL.hasFDerivAt).fun_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (x, y)
          sndL.hasFDerivAt)).const_mul (gam i)
    have hderiv : (∑ i : Fin n, gam i • (
          (EuclideanSpace.proj (𝕜 := ℝ) i ∘L fstL) (x, y) •
            (EuclideanSpace.proj (𝕜 := ℝ) i ∘L sndL) +
          (EuclideanSpace.proj (𝕜 := ℝ) i ∘L sndL) (x, y) •
            (EuclideanSpace.proj (𝕜 := ℝ) i ∘L fstL))) =
        (InnerProductSpace.toDual ℝ _ (hadamard gam y)).comp fstL +
          (InnerProductSpace.toDual ℝ _ (hadamard gam x)).comp sndL := by
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
      have h1 : (∑ i : Fin n, gam i • (
            (EuclideanSpace.proj (𝕜 := ℝ) i ∘L fstL) (x, y) •
              (EuclideanSpace.proj (𝕜 := ℝ) i ∘L sndL) +
            (EuclideanSpace.proj (𝕜 := ℝ) i ∘L sndL) (x, y) •
              (EuclideanSpace.proj (𝕜 := ℝ) i ∘L fstL))) (u, v) =
          ∑ i : Fin n, (gam i * (x i * v i) + gam i * (y i * u i)) := by
        simp only [sum_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply, fstL, sndL,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.proj_apply,
          smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ((InnerProductSpace.toDual ℝ _ (hadamard gam y)).comp fstL +
            (InnerProductSpace.toDual ℝ _ (hadamard gam x)).comp sndL) (u, v) =
          ∑ i : Fin n, (gam i * (x i * v i) + gam i * (y i * u i)) := by
        simp only [add_apply, ContinuousLinearMap.comp_apply, fstL, sndL,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, hadamard_apply,
          RCLike.inner_apply, conj_trivial]
        rw [Finset.sum_add_distrib, add_comm]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
      exact h1.trans h2.symm
    exact (hderiv ▸ hfd).congr_of_eventuallyEq
      (.of_forall fun z ↦ inner_hadamard_eq_sum gam z.1 z.2)
  have hsig_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪sig, z.2 - allOnes n⟫_ℝ)
      ((InnerProductSpace.toDual ℝ _ sig).comp sndL) (x, y) := by
    simpa [Function.comp_def, sndL] using (InnerProductSpace.toDual ℝ _ sig).hasFDerivAt.comp
      (x, y) (sndL.hasFDerivAt.sub_const (allOnes n))
  have htot : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (spoLinNLP f g h ρ).lagrangian z (Sum.elim (-mu.ofLp) (-gam.ofLp))
        (Sum.elim lam.ofLp sig.ofLp))
      ((fderiv ℝ (fun u ↦ lagrangianSP f g h u lam mu) x).comp fstL +
        (-ρ) • (InnerProductSpace.toDual ℝ _ (allOnes n)).comp sndL +
        ((InnerProductSpace.toDual ℝ _ (hadamard gam y)).comp fstL +
          (InnerProductSpace.toDual ℝ _ (hadamard gam x)).comp sndL) +
        (InnerProductSpace.toDual ℝ _ sig).comp sndL) (x, y) :=
    (((hsp_fd.fun_add hlin_fd).fun_add hgam_fd).fun_add hsig_fd).congr_of_eventuallyEq
      (.of_forall fun z ↦ lagrangianLin_eq_nonlinearProgram f g h ρ z.1 z.2 lam mu gam sig)
  rw [htot.fderiv]
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_add_left, inner_neg_left, inner_smul_left,
    conj_trivial, fstL, sndL, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hsp_eq : fderiv ℝ (fun u ↦ lagrangianSP f g h u lam mu) x u =
      ⟪∇ (fun u ↦ lagrangianSP f g h u lam mu) x, u⟫_ℝ := by
    change _ = (InnerProductSpace.toDual ℝ _ (∇ (fun u ↦ lagrangianSP f g h u lam mu) x)) u
    simp [gradient]
  rw [hsp_eq]
  ring

/-- Fréchet derivative of the `(SPOsq)` Lagrangian with respect to `(x, y)`. -/
theorem fderiv_lagrangianSq_eq {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam : EuclideanSpace ℝ (Fin n))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    fderiv ℝ (fun z ↦ (spoSqNLP f g h ρ).lagrangian z (Sum.elim (-mu.ofLp) (-gam.ofLp))
        lam.ofLp) (x, y) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (∇ (fun u ↦ lagrangianSP f g h u lam mu) x + hadamard gam y)).comp
        (ContinuousLinearMap.fst ℝ _ _) +
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (ρ • (y - allOnes n) + hadamard gam x)).comp
        (ContinuousLinearMap.snd ℝ _ _) := by
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have hsp_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      lagrangianSP f g h z.1 lam mu)
      ((fderiv ℝ (fun u ↦ lagrangianSP f g h u lam mu) x).comp fstL) (x, y) := by
    let Lf : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun z ↦ f z + (∑ j : Fin m, lam j * g z j) + (∑ k : Fin p, mu k * h z k)
    have hLf : DifferentiableAt ℝ Lf x :=
      (hf.fun_add (DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_euclidean_iff.1 hg j).const_mul (lam j))).fun_add
        (DifferentiableAt.fun_sum fun k _ ↦
          (differentiableAt_euclidean_iff.1 hh k).const_mul (mu k))
    have hlsp : DifferentiableAt ℝ (fun u ↦ lagrangianSP f g h u lam mu) x :=
      hLf.congr_of_eventuallyEq (.of_forall fun u ↦ lagrangianSP_apply f g h u lam mu)
    exact hlsp.hasFDerivAt.comp (x, y) fstL.hasFDerivAt
  have hquad_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (ρ / 2) * ∑ i : Fin n, z.2 i * (z.2 i - 2))
      ((InnerProductSpace.toDual ℝ _ (ρ • (y - allOnes n))).comp sndL) (x, y) := by
    have hterm (i : Fin n) : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.2 i * (z.2 i - 2))
        ((2 * (y i - 1)) • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp sndL)) (x, y) := by
      have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (x, y) sndL.hasFDerivAt
      have h1 := hp.fun_mul (hp.sub_const 2)
      have hderiv : ((EuclideanSpace.proj (𝕜 := ℝ) i ∘ sndL) (x, y) •
            (EuclideanSpace.proj (𝕜 := ℝ) i ∘L sndL) +
          ((EuclideanSpace.proj (𝕜 := ℝ) i ∘ sndL) (x, y) - 2) •
            (EuclideanSpace.proj (𝕜 := ℝ) i ∘L sndL)) =
          (2 * (y i - 1)) • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp sndL) := by
        refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_; simp [sndL]; ring
      exact hderiv ▸ h1
    have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul (ρ / 2)
    have hderiv : (ρ / 2) • ∑ i : Fin n,
          (2 * (y i - 1)) • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp sndL) =
        (InnerProductSpace.toDual ℝ _ (ρ • (y - allOnes n))).comp sndL := by
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
      have h1 : ((ρ / 2) • ∑ i : Fin n,
            (2 * (y i - 1)) • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp sndL)) (u, v) =
          ∑ i : Fin n, ρ * (y i - 1) * v i := by
        simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, sndL,
          ContinuousLinearMap.coe_snd', PiLp.proj_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ((InnerProductSpace.toDual ℝ _ (ρ • (y - allOnes n))).comp sndL) (u, v) =
          ∑ i : Fin n, ρ * (y i - 1) * v i := by
        simp only [ContinuousLinearMap.comp_apply, sndL, ContinuousLinearMap.coe_snd',
          InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, PiLp.smul_apply, PiLp.sub_apply,
          allOnes_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      exact h1.trans h2.symm
    exact hderiv ▸ hsum
  have hgam_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪gam, hadamard z.1 z.2⟫_ℝ)
      ((InnerProductSpace.toDual ℝ _ (hadamard gam y)).comp fstL +
        (InnerProductSpace.toDual ℝ _ (hadamard gam x)).comp sndL) (x, y) := by
    have hfd := HasFDerivAt.fun_sum (u := Finset.univ) fun i : Fin n ↦ fun _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (x, y) fstL.hasFDerivAt).fun_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (x, y)
          sndL.hasFDerivAt)).const_mul (gam i)
    have hderiv : (∑ i : Fin n, gam i • (
          (EuclideanSpace.proj (𝕜 := ℝ) i ∘L fstL) (x, y) •
            (EuclideanSpace.proj (𝕜 := ℝ) i ∘L sndL) +
          (EuclideanSpace.proj (𝕜 := ℝ) i ∘L sndL) (x, y) •
            (EuclideanSpace.proj (𝕜 := ℝ) i ∘L fstL))) =
        (InnerProductSpace.toDual ℝ _ (hadamard gam y)).comp fstL +
          (InnerProductSpace.toDual ℝ _ (hadamard gam x)).comp sndL := by
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
      have h1 : (∑ i : Fin n, gam i • (
            (EuclideanSpace.proj (𝕜 := ℝ) i ∘L fstL) (x, y) •
              (EuclideanSpace.proj (𝕜 := ℝ) i ∘L sndL) +
            (EuclideanSpace.proj (𝕜 := ℝ) i ∘L sndL) (x, y) •
              (EuclideanSpace.proj (𝕜 := ℝ) i ∘L fstL))) (u, v) =
          ∑ i : Fin n, (gam i * (x i * v i) + gam i * (y i * u i)) := by
        simp only [sum_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply, fstL, sndL,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.proj_apply,
          smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ((InnerProductSpace.toDual ℝ _ (hadamard gam y)).comp fstL +
            (InnerProductSpace.toDual ℝ _ (hadamard gam x)).comp sndL) (u, v) =
          ∑ i : Fin n, (gam i * (x i * v i) + gam i * (y i * u i)) := by
        simp only [add_apply, ContinuousLinearMap.comp_apply, fstL, sndL,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, hadamard_apply,
          RCLike.inner_apply, conj_trivial]
        rw [Finset.sum_add_distrib, add_comm]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
      exact h1.trans h2.symm
    exact (hderiv ▸ hfd).congr_of_eventuallyEq
      (.of_forall fun z ↦ inner_hadamard_eq_sum gam z.1 z.2)
  have htot : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (spoSqNLP f g h ρ).lagrangian z (Sum.elim (-mu.ofLp) (-gam.ofLp)) lam.ofLp)
      ((fderiv ℝ (fun u ↦ lagrangianSP f g h u lam mu) x).comp fstL +
        (InnerProductSpace.toDual ℝ _ (ρ • (y - allOnes n))).comp sndL +
        ((InnerProductSpace.toDual ℝ _ (hadamard gam y)).comp fstL +
          (InnerProductSpace.toDual ℝ _ (hadamard gam x)).comp sndL)) (x, y) :=
    ((hsp_fd.fun_add hquad_fd).fun_add hgam_fd).congr_of_eventuallyEq
      (.of_forall fun z ↦ lagrangianSq_eq_nonlinearProgram f g h ρ z.1 z.2 lam mu gam)
  rw [htot.fderiv]
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left, conj_trivial,
    fstL, sndL, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hsp_eq : fderiv ℝ (fun u ↦ lagrangianSP f g h u lam mu) x u =
      ⟪∇ (fun u ↦ lagrangianSP f g h u lam mu) x, u⟫_ℝ := by
    change _ = (InnerProductSpace.toDual ℝ _ (∇ (fun u ↦ lagrangianSP f g h u lam mu) x)) u
    simp [gradient]
  rw [hsp_eq]
  ring

private lemma spoLinNLP_components_differentiableAt {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    DifferentiableAt ℝ (spoLinNLP f g h ρ).obj (x, y) ∧
    (∀ k, DifferentiableAt ℝ ((spoLinNLP f g h ρ).eqCon k) (x, y)) ∧
    (∀ j, DifferentiableAt ℝ ((spoLinNLP f g h ρ).ineqCon j) (x, y)) := by
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  refine ⟨?_, ?_, ?_⟩
  · change DifferentiableAt ℝ (fun z ↦ f (fstL z) + ρ * ((n : ℝ) - ⟪allOnes n, sndL z⟫_ℝ)) (x, y)
    exact (hf.comp (x, y) fstL.differentiableAt).fun_add
      (((differentiableAt_const (n : ℝ)).fun_sub
        ((InnerProductSpace.toDual ℝ _ (allOnes n)).differentiableAt.comp (x, y)
          sndL.differentiableAt)).const_mul ρ)
  · rintro (k | i)
    · change DifferentiableAt ℝ (fun z ↦ (fun u ↦ h u k) (fstL z)) (x, y)
      exact (differentiableAt_euclidean_iff.1 hh k).comp (x, y) fstL.differentiableAt
    · change DifferentiableAt ℝ (fun z ↦
          EuclideanSpace.proj (𝕜 := ℝ) i (fstL z) * EuclideanSpace.proj (𝕜 := ℝ) i (sndL z))
        (x, y)
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, y)
          fstL.differentiableAt).fun_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, y) sndL.differentiableAt)
  · rintro (j | i)
    · change DifferentiableAt ℝ (fun z ↦ -(fun u ↦ g u j) (fstL z)) (x, y)
      exact ((differentiableAt_euclidean_iff.1 hg j).comp (x, y) fstL.differentiableAt).fun_neg
    · change DifferentiableAt ℝ (fun z ↦ 1 - EuclideanSpace.proj (𝕜 := ℝ) i (sndL z)) (x, y)
      exact (differentiableAt_const (1 : ℝ)).fun_sub
        ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, y) sndL.differentiableAt)

private lemma spoSqNLP_components_differentiableAt {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    DifferentiableAt ℝ (spoSqNLP f g h ρ).obj (x, y) ∧
    (∀ k, DifferentiableAt ℝ ((spoSqNLP f g h ρ).eqCon k) (x, y)) ∧
    (∀ j, DifferentiableAt ℝ ((spoSqNLP f g h ρ).ineqCon j) (x, y)) := by
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  refine ⟨?_, ?_, ?_⟩
  · change DifferentiableAt ℝ
        (fun z ↦ f (fstL z) + (ρ / 2) * ∑ i : Fin n, z.2 i * (z.2 i - 2)) (x, y)
    exact (hf.comp (x, y) fstL.differentiableAt).fun_add
      ((DifferentiableAt.fun_sum fun i _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, y)
            sndL.differentiableAt).fun_mul
          (((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, y)
            sndL.differentiableAt).sub_const 2)).const_mul (ρ / 2))
  · rintro (k | i)
    · change DifferentiableAt ℝ (fun z ↦ (fun u ↦ h u k) (fstL z)) (x, y)
      exact (differentiableAt_euclidean_iff.1 hh k).comp (x, y) fstL.differentiableAt
    · change DifferentiableAt ℝ (fun z ↦
          EuclideanSpace.proj (𝕜 := ℝ) i (fstL z) * EuclideanSpace.proj (𝕜 := ℝ) i (sndL z))
        (x, y)
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, y)
          fstL.differentiableAt).fun_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, y) sndL.differentiableAt)
  · intro j
    change DifferentiableAt ℝ (fun z ↦ -(fun u ↦ g u j) (fstL z)) (x, y)
    exact ((differentiableAt_euclidean_iff.1 hg j).comp (x, y) fstL.differentiableAt).fun_neg

/-- Bidirectional identification between `IsKKTSPOLin` and `(spoLinNLP f g h ρ).IsKKTPoint`. -/
theorem isKKTSPOLin_iff_nonlinearProgram {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam sig : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    IsKKTSPOLin f g h ρ x y lam mu gam sig ↔
      (spoLinNLP f g h ρ).IsKKTPoint (x, y) (Sum.elim (-mu.ofLp) (-gam.ofLp))
        (Sum.elim lam.ofLp sig.ofLp) := by
  obtain ⟨ho, heq, hineq⟩ := spoLinNLP_components_differentiableAt ρ hf hg hh
  rw [(spoLinNLP f g h ρ).isKKTPoint_iff_fderiv_lagrangian _ _ ho heq hineq,
    fderiv_lagrangianLin_eq lam mu gam sig hf hg hh, fderiv_prod_fst_snd_zero_iff]
  simp only [map_eq_zero_iff _ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective,
    spoLinNLP_isFeasible_iff, spoLinFeasible_iff, mem_constrainedSet_iff, isKKTSPOLin_iff]
  constructor
  · rintro ⟨hx, hy, hlam, hg, hlimg, hh0, hxy, hsig, hy1, hsy⟩
    rw [hadamard_eq_zero_iff] at hlimg hsy
    refine ⟨⟨⟨hg, fun k ↦ by rw [hh0]; rfl⟩, hxy, hy1⟩,
      fun r ↦ match r with | Sum.inl j => hlam j | Sum.inr i => hsig i,
      fun r ↦ match r with
        | Sum.inl j => by simp only [spoLinNLP, Sum.elim_inl, mul_neg, neg_eq_zero]; exact hlimg j
        | Sum.inr i => by
          have hi : sig i * (y i - 1) = 0 := hsy i
          simp only [spoLinNLP, Sum.elim_inr]; linarith,
      ⟨hx, hy⟩⟩
  · rintro ⟨⟨⟨hg, hh0⟩, hxy, hy1⟩, hdual, hcomp, ⟨hx, hy⟩⟩
    refine ⟨hx, hy, fun j ↦ hdual (Sum.inl j), hg,
      hadamard_eq_zero_iff.2 fun j ↦ by simpa [spoLinNLP] using hcomp (Sum.inl j),
      by ext k; exact hh0 k, hxy, fun i ↦ hdual (Sum.inr i), hy1,
      hadamard_eq_zero_iff.2 fun i ↦ ?_⟩
    have hi := hcomp (Sum.inr i)
    simp only [spoLinNLP, Sum.elim_inr, PiLp.sub_apply, allOnes_apply] at *
    linarith

/-- Bidirectional identification between `IsKKTSPOSq` and `(spoSqNLP f g h ρ).IsKKTPoint`. -/
theorem isKKTSPOSq_iff_nonlinearProgram {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    IsKKTSPOSq f g h ρ x y lam mu gam ↔
      (spoSqNLP f g h ρ).IsKKTPoint (x, y) (Sum.elim (-mu.ofLp) (-gam.ofLp)) lam.ofLp := by
  obtain ⟨ho, heq, hineq⟩ := spoSqNLP_components_differentiableAt ρ hf hg hh
  rw [(spoSqNLP f g h ρ).isKKTPoint_iff_fderiv_lagrangian _ _ ho heq hineq,
    fderiv_lagrangianSq_eq lam mu gam hf hg hh, fderiv_prod_fst_snd_zero_iff]
  simp only [map_eq_zero_iff _ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective,
    spoSqNLP_isFeasible_iff, spoSqFeasible_iff, mem_constrainedSet_iff, isKKTSPOSq_iff]
  constructor
  · rintro ⟨hx, hy, hlam, hg, hlimg, hh0, hxy⟩
    rw [hadamard_eq_zero_iff] at hlimg
    exact ⟨⟨⟨hg, fun k ↦ by rw [hh0]; rfl⟩, hxy⟩, hlam,
      fun j ↦ by simp only [spoSqNLP, mul_neg, neg_eq_zero]; exact hlimg j, ⟨hx, hy⟩⟩
  · rintro ⟨⟨⟨hg, hh0⟩, hxy⟩, hlam, hcomp, ⟨hx, hy⟩⟩
    exact ⟨hx, hy, hlam, hg,
      hadamard_eq_zero_iff.2 fun j ↦ by simpa [spoSqNLP] using hcomp j,
      by ext k; exact hh0 k, hxy⟩

end LagrangiansAndKKT

end Papers.arxiv_2210_09589
