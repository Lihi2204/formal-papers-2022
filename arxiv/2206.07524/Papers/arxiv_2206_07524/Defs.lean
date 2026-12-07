module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, "Solving Fuzzy Quadratic
   Programming Problems with a Proposed Algorithm", arXiv:2206.07524 (v2),
   https://arxiv.org/abs/2206.07524. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Calculus.FuzzyNumber.Arithmetic
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

/-!
# Definitions for Fuzzy Quadratic Programming with Triangular Fuzzy Numbers

This module formalizes the foundational definitions of fuzzy sets, triangular fuzzy numbers,
convex fuzzy mappings, fuzzy optimization problems, and fuzzy quadratic programming (FQP) problems
with triangular fuzzy number coefficients, bridging directly to `FuzzySet`, `FuzzyNumber`, and
`Optimization.qpObj` / `Optimization.IsQPFeasible`.

## Main declarations

- `Papers.arxiv_2206_07524.TriangularFuzzyNum`: triangular fuzzy number `(a₁, a₂, a₃)` with
  `a₁ ≤ a₂ ≤ a₃`, coercion `toFuzzyNumber : TriangularFuzzyNum → FuzzyNumber`, and parametric
  $\alpha$-cut bounds `alphaLower` and `alphaUpper`.
- `Papers.arxiv_2206_07524.FuzzyNumberLe`, `Papers.arxiv_2206_07524.FuzzyNumberLt`: $\alpha$-cut
  interval orderings on `FuzzyNumber`.
- `Papers.arxiv_2206_07524.IsFuzzyConvexOn`, `Papers.arxiv_2206_07524.IsStrictFuzzyConvexOn`:
  convex and strictly convex fuzzy mappings `X → FuzzyNumber` on a convex set.
- `Papers.arxiv_2206_07524.FuzzyOptProblem`, `Papers.arxiv_2206_07524.IsFuzzyGlobalOpt`,
  `Papers.arxiv_2206_07524.IsFuzzyLocalOpt`: fuzzy minimization problem and local/global fuzzy
  optimality.
- `Papers.arxiv_2206_07524.IsNonnegQPFeasible`, `Papers.arxiv_2206_07524.nonnegQPFeasibleSet`:
  nonnegative crisp quadratic program feasibility `A *ᵥ x ≤ b ∧ 0 ≤ x`.
- `Papers.arxiv_2206_07524.FuzzyQP`: fuzzy quadratic programming problem with triangular fuzzy
  coefficients `(c, Q, A, b)`, induced $\alpha$-cut crisp parameters (`lowerCost`, `upperCost`,
  `lowerQuad`, `upperQuad`, `lowerMat`, `upperMat`, `lowerRhs`, `upperRhs`), fuzzy objective `obj`,
  lower/upper objectives `lowerObj` / `upperObj`, feasible sets `lowerFeasibleSet`,
  `upperFeasibleSet`, and `alphaFeasibleSet`, and induced problem `toFuzzyOptProblem`.

## Source correspondence

All anchors refer to `SajalFQP.tex` (`arXiv:2206.07524v2`):

- Section 1 (Equation (1)): `IsNonnegQPFeasible`, `nonnegQPFeasibleSet`, and
  `Optimization.qpObj`.
- Section 2, Definitions 2.1–2.5: bridged to `FuzzySet.IsUnitIntervalValued`,
  `FuzzySet.fuzzySupport`, `FuzzySet.alphaCut`, `FuzzySet.IsConvexFuzzySet`, and `FuzzyNumber`.
- Section 2, Definition 2.6: `TriangularFuzzyNum`, `TriangularFuzzyNum.toFuzzyNumber`,
  `TriangularFuzzyNum.alphaLower`, `TriangularFuzzyNum.alphaUpper`.
- Section 2, Definition 2.7: `FuzzyNumberLe`, `FuzzyNumberLt`, `IsFuzzyConvexOn`,
  `IsStrictFuzzyConvexOn`.
- Section 2, Definition 2.8 & Section 3 (`SajalFQP.tex:129–137, 175–176`): `FuzzyOptProblem`,
  `IsFuzzyGlobalOpt`, `IsFuzzyLocalOpt`.
- Section 3 (Equations (3) and (4)) & Section 4 (Equations (5), (6), and (7)): `FuzzyQP`,
  `FuzzyQP.toFuzzyOptProblem`, and its $\alpha$-cut objectives and feasible sets.
-/

public section

namespace Papers.arxiv_2206_07524

open PaperLib
open scoped Matrix

/-! ### Section 1–2: Nonnegative Crisp QP Feasibility and Triangular Fuzzy Numbers -/

section NonnegQP

variable {ι κ : Type*} [Fintype ι]

/-- Primal feasibility for a crisp quadratic program with nonnegativity constraints:
`A *ᵥ x ≤ b` and `0 ≤ x` componentwise. -/
@[expose] def IsNonnegQPFeasible (A : Matrix κ ι ℝ) (b : κ → ℝ) (x : ι → ℝ) : Prop :=
  Optimization.IsQPFeasible A b x ∧ ∀ j, 0 ≤ x j

lemma isNonnegQPFeasible_def (A : Matrix κ ι ℝ) (b : κ → ℝ) (x : ι → ℝ) :
    IsNonnegQPFeasible A b x = (Optimization.IsQPFeasible A b x ∧ ∀ j, 0 ≤ x j) := rfl

@[simp, grind =]
lemma isNonnegQPFeasible_iff {A : Matrix κ ι ℝ} {b : κ → ℝ} {x : ι → ℝ} :
    IsNonnegQPFeasible A b x ↔ (∀ i, (A *ᵥ x) i ≤ b i) ∧ (∀ j, 0 ≤ x j) := Iff.rfl

/-- The feasible set `{x : ι → ℝ | A *ᵥ x ≤ b ∧ 0 ≤ x}` of a nonnegative crisp QP. -/
@[expose] def nonnegQPFeasibleSet (A : Matrix κ ι ℝ) (b : κ → ℝ) : Set (ι → ℝ) :=
  {x | IsNonnegQPFeasible A b x}

lemma nonnegQPFeasibleSet_def (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    nonnegQPFeasibleSet A b = {x | IsNonnegQPFeasible A b x} := rfl

@[simp, grind =]
lemma mem_nonnegQPFeasibleSet_iff {A : Matrix κ ι ℝ} {b : κ → ℝ} {x : ι → ℝ} :
    x ∈ nonnegQPFeasibleSet A b ↔ IsNonnegQPFeasible A b x := Iff.rfl

/-- The nonnegative orthant `{x : ι → ℝ | ∀ j, 0 ≤ x j}`. -/
@[expose] def nonnegOrthant (ι : Type*) : Set (ι → ℝ) := {x | ∀ j, 0 ≤ x j}

lemma nonnegOrthant_def (ι : Type*) : nonnegOrthant ι = {x : ι → ℝ | ∀ j, 0 ≤ x j} := rfl

@[simp, grind =]
lemma mem_nonnegOrthant_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ nonnegOrthant ι ↔ ∀ j, 0 ≤ x j := Iff.rfl

end NonnegQP

/-- A triangular fuzzy number `Ã = (a₁, a₂, a₃)` parameterized by vertices `a₁ ≤ a₂ ≤ a₃`. -/
@[ext]
structure TriangularFuzzyNum where
  /-- Lower endpoint `a₁` of the support. -/
  lowerVertex : ℝ
  /-- Modal value `a₂` where membership equals `1`. -/
  modalVertex : ℝ
  /-- Upper endpoint `a₃` of the support. -/
  upperVertex : ℝ
  /-- Ordering `a₁ ≤ a₂`. -/
  lower_le_modal : lowerVertex ≤ modalVertex
  /-- Ordering `a₂ ≤ a₃`. -/
  modal_le_upper : modalVertex ≤ upperVertex

namespace TriangularFuzzyNum

/-- Embedding of a `TriangularFuzzyNum` as a canonical `FuzzyNumber`. -/
@[expose] noncomputable def toFuzzyNumber (t : TriangularFuzzyNum) : FuzzyNumber :=
  FuzzyNumber.triangular t.lowerVertex t.modalVertex t.upperVertex t.lower_le_modal t.modal_le_upper

lemma toFuzzyNumber_def (t : TriangularFuzzyNum) :
    t.toFuzzyNumber =
      FuzzyNumber.triangular t.lowerVertex t.modalVertex t.upperVertex
        t.lower_le_modal t.modal_le_upper := rfl

/-- The lower endpoint `A_α^L = a₁ + α (a₂ - a₁)` of the `α`-cut of `t`. -/
@[expose] def alphaLower (t : TriangularFuzzyNum) (α : ℝ) : ℝ :=
  t.lowerVertex + α * (t.modalVertex - t.lowerVertex)

lemma alphaLower_def (t : TriangularFuzzyNum) (α : ℝ) :
    t.alphaLower α = t.lowerVertex + α * (t.modalVertex - t.lowerVertex) := rfl

/-- The upper endpoint `A_α^U = a₃ - α (a₃ - a₂)` of the `α`-cut of `t`. -/
@[expose] def alphaUpper (t : TriangularFuzzyNum) (α : ℝ) : ℝ :=
  t.upperVertex - α * (t.upperVertex - t.modalVertex)

lemma alphaUpper_def (t : TriangularFuzzyNum) (α : ℝ) :
    t.alphaUpper α = t.upperVertex - α * (t.upperVertex - t.modalVertex) := rfl

@[simp, grind =]
lemma alphaLower_zero (t : TriangularFuzzyNum) : t.alphaLower 0 = t.lowerVertex := by
  simp [t.alphaLower_def]

@[simp, grind =]
lemma alphaUpper_zero (t : TriangularFuzzyNum) : t.alphaUpper 0 = t.upperVertex := by
  simp [t.alphaUpper_def]

@[simp, grind =]
lemma alphaLower_one (t : TriangularFuzzyNum) : t.alphaLower 1 = t.modalVertex := by
  simp [t.alphaLower_def]

@[simp, grind =]
lemma alphaUpper_one (t : TriangularFuzzyNum) : t.alphaUpper 1 = t.modalVertex := by
  simp [t.alphaUpper_def]

@[simp]
lemma lower_toFuzzyNumber (t : TriangularFuzzyNum) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    t.toFuzzyNumber.lower α = t.alphaLower α :=
  FuzzyNumber.lower_triangular t.lowerVertex t.modalVertex t.upperVertex
    t.lower_le_modal t.modal_le_upper hα

@[simp]
lemma upper_toFuzzyNumber (t : TriangularFuzzyNum) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    t.toFuzzyNumber.upper α = t.alphaUpper α :=
  FuzzyNumber.upper_triangular t.lowerVertex t.modalVertex t.upperVertex
    t.lower_le_modal t.modal_le_upper hα

@[simp]
lemma levelSet_toFuzzyNumber (t : TriangularFuzzyNum) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    t.toFuzzyNumber.levelSet α = Set.Icc (t.alphaLower α) (t.alphaUpper α) :=
  FuzzyNumber.levelSet_triangular t.lowerVertex t.modalVertex t.upperVertex
    t.lower_le_modal t.modal_le_upper hα

end TriangularFuzzyNum

/-! ### Section 2: Fuzzy Ordering, Convex Fuzzy Mappings, and Fuzzy Optimization -/

/-- Partial order `X ≤ Y` on `FuzzyNumber` defined via `α`-cut endpoint inequalities
`X.lower α ≤ Y.lower α` and `X.upper α ≤ Y.upper α` for all `α ∈ [0, 1]`. -/
@[expose] def FuzzyNumberLe (X Y : FuzzyNumber) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, X.lower α ≤ Y.lower α ∧ X.upper α ≤ Y.upper α

lemma fuzzyNumberLe_def (X Y : FuzzyNumber) :
    FuzzyNumberLe X Y =
      ∀ α ∈ Set.Icc (0 : ℝ) 1, X.lower α ≤ Y.lower α ∧ X.upper α ≤ Y.upper α := rfl

@[simp, grind =]
lemma fuzzyNumberLe_iff {X Y : FuzzyNumber} :
    FuzzyNumberLe X Y ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, X.lower α ≤ Y.lower α ∧ X.upper α ≤ Y.upper α := Iff.rfl

/-- Strict order `X < Y` on `FuzzyNumber` defined via strict `α`-cut endpoint inequalities
`X.lower α < Y.lower α` and `X.upper α < Y.upper α` for all `α ∈ [0, 1]`. -/
@[expose] def FuzzyNumberLt (X Y : FuzzyNumber) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, X.lower α < Y.lower α ∧ X.upper α < Y.upper α

lemma fuzzyNumberLt_def (X Y : FuzzyNumber) :
    FuzzyNumberLt X Y =
      ∀ α ∈ Set.Icc (0 : ℝ) 1, X.lower α < Y.lower α ∧ X.upper α < Y.upper α := rfl

@[simp, grind =]
lemma fuzzyNumberLt_iff {X Y : FuzzyNumber} :
    FuzzyNumberLt X Y ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, X.lower α < Y.lower α ∧ X.upper α < Y.upper α := Iff.rfl

section FuzzyMapping

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A fuzzy mapping `f : E → FuzzyNumber` is convex on `Ω : Set E` if `Ω` is convex and
`f (a • x + (1 - a) • y) ≤ a • f x + (1 - a) • f y` for all `x, y ∈ Ω` and `a ∈ [0, 1]`. -/
@[expose] def IsFuzzyConvexOn (Ω : Set E) (f : E → FuzzyNumber) : Prop :=
  Convex ℝ Ω ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ a ∈ Set.Icc (0 : ℝ) 1,
    FuzzyNumberLe (f (a • x + (1 - a) • y)) (a • f x + (1 - a) • f y)

lemma isFuzzyConvexOn_def (Ω : Set E) (f : E → FuzzyNumber) :
    IsFuzzyConvexOn Ω f = (Convex ℝ Ω ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ a ∈ Set.Icc (0 : ℝ) 1,
      FuzzyNumberLe (f (a • x + (1 - a) • y)) (a • f x + (1 - a) • f y)) := rfl

@[simp, grind =]
lemma isFuzzyConvexOn_iff {Ω : Set E} {f : E → FuzzyNumber} :
    IsFuzzyConvexOn Ω f ↔ Convex ℝ Ω ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ a ∈ Set.Icc (0 : ℝ) 1,
      FuzzyNumberLe (f (a • x + (1 - a) • y)) (a • f x + (1 - a) • f y) := Iff.rfl

/-- A fuzzy mapping `f : E → FuzzyNumber` is strictly convex on `Ω : Set E` if `Ω` is convex and
`f (a • x + (1 - a) • y) < a • f x + (1 - a) • f y` for all `x ≠ y` in `Ω` and `a ∈ (0, 1)`. -/
@[expose] def IsStrictFuzzyConvexOn (Ω : Set E) (f : E → FuzzyNumber) : Prop :=
  Convex ℝ Ω ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ∀ a ∈ Set.Ioo (0 : ℝ) 1,
    FuzzyNumberLt (f (a • x + (1 - a) • y)) (a • f x + (1 - a) • f y)

lemma isStrictFuzzyConvexOn_def (Ω : Set E) (f : E → FuzzyNumber) :
    IsStrictFuzzyConvexOn Ω f = (Convex ℝ Ω ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      FuzzyNumberLt (f (a • x + (1 - a) • y)) (a • f x + (1 - a) • f y)) := rfl

@[simp, grind =]
lemma isStrictFuzzyConvexOn_iff {Ω : Set E} {f : E → FuzzyNumber} :
    IsStrictFuzzyConvexOn Ω f ↔ Convex ℝ Ω ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      FuzzyNumberLt (f (a • x + (1 - a) • y)) (a • f x + (1 - a) • f y) := Iff.rfl

end FuzzyMapping

/-- A fuzzy optimization problem minimizing `obj : E → FuzzyNumber` over a feasible set `Ω`. -/
structure FuzzyOptProblem (E : Type*) where
  /-- Fuzzy-valued objective function. -/
  obj : E → FuzzyNumber
  /-- Crisp feasible set `Ω`. -/
  feasibleSet : Set E

section FuzzyOptimality

open scoped Topology

/-- A point `x : E` is a global optimal solution of a fuzzy optimization problem `prob` if
`x ∈ prob.feasibleSet` and `prob.obj x ≤ prob.obj y` (in `FuzzyNumberLe`) for all
`y ∈ prob.feasibleSet`. -/
@[expose] def IsFuzzyGlobalOpt {E : Type*} (prob : FuzzyOptProblem E) (x : E) : Prop :=
  x ∈ prob.feasibleSet ∧ ∀ y ∈ prob.feasibleSet, FuzzyNumberLe (prob.obj x) (prob.obj y)

lemma isFuzzyGlobalOpt_def {E : Type*} (prob : FuzzyOptProblem E) (x : E) :
    IsFuzzyGlobalOpt prob x =
      (x ∈ prob.feasibleSet ∧ ∀ y ∈ prob.feasibleSet, FuzzyNumberLe (prob.obj x) (prob.obj y)) :=
  rfl

@[simp, grind =]
lemma isFuzzyGlobalOpt_iff {E : Type*} {prob : FuzzyOptProblem E} {x : E} :
    IsFuzzyGlobalOpt prob x ↔
      x ∈ prob.feasibleSet ∧ ∀ y ∈ prob.feasibleSet, FuzzyNumberLe (prob.obj x) (prob.obj y) :=
  Iff.rfl

/-- A point `x : E` is a local optimal solution of a fuzzy optimization problem `prob` on a
topological space `E` if `x ∈ prob.feasibleSet` and `prob.obj x ≤ prob.obj y` (in
`FuzzyNumberLe`) for all `y` in a neighborhood of `x` within `prob.feasibleSet`. -/
@[expose] def IsFuzzyLocalOpt {E : Type*} [TopologicalSpace E] (prob : FuzzyOptProblem E) (x : E) :
    Prop :=
  x ∈ prob.feasibleSet ∧
    ∀ᶠ y in 𝓝[prob.feasibleSet] x, FuzzyNumberLe (prob.obj x) (prob.obj y)

lemma isFuzzyLocalOpt_def {E : Type*} [TopologicalSpace E] (prob : FuzzyOptProblem E) (x : E) :
    IsFuzzyLocalOpt prob x =
      (x ∈ prob.feasibleSet ∧
        ∀ᶠ y in 𝓝[prob.feasibleSet] x, FuzzyNumberLe (prob.obj x) (prob.obj y)) :=
  rfl

@[simp, grind =]
lemma isFuzzyLocalOpt_iff {E : Type*} [TopologicalSpace E] {prob : FuzzyOptProblem E} {x : E} :
    IsFuzzyLocalOpt prob x ↔
      x ∈ prob.feasibleSet ∧
        ∀ᶠ y in 𝓝[prob.feasibleSet] x, FuzzyNumberLe (prob.obj x) (prob.obj y) :=
  Iff.rfl

end FuzzyOptimality

/-! ### Section 3–4: Fuzzy Quadratic Programming Problem and Parametric $\alpha$-Cut QPs -/

/-- A Fuzzy Quadratic Programming (FQP) problem with triangular fuzzy number coefficients:
minimize `cᵀ x + (1 / 2) xᵀ Q x` subject to `A x ≤ b` and `x ≥ 0`. -/
structure FuzzyQP (ι κ : Type*) where
  /-- Triangular fuzzy linear cost vector `c̃`. -/
  cost : ι → TriangularFuzzyNum
  /-- Triangular fuzzy quadratic matrix `Q̃`. -/
  quad : Matrix ι ι TriangularFuzzyNum
  /-- Triangular fuzzy constraint matrix `Ã`. -/
  mat : Matrix κ ι TriangularFuzzyNum
  /-- Triangular fuzzy right-hand side vector `b̃`. -/
  rhs : κ → TriangularFuzzyNum

namespace FuzzyQP

section ParametricCuts

variable {ι κ : Type*} (P : FuzzyQP ι κ)

/-- Lower `α`-cut linear cost vector `c_α^L`. -/
def lowerCost (α : ℝ) (j : ι) : ℝ := (P.cost j).alphaLower α

lemma lowerCost_def (α : ℝ) (j : ι) : P.lowerCost α j = (P.cost j).alphaLower α := by
  unfold lowerCost; rfl

@[simp, grind =]
lemma lowerCost_apply (α : ℝ) (j : ι) :
    P.lowerCost α j =
      (P.cost j).lowerVertex + α * ((P.cost j).modalVertex - (P.cost j).lowerVertex) := by
  unfold lowerCost TriangularFuzzyNum.alphaLower; rfl

/-- Upper `α`-cut linear cost vector `c_α^U`. -/
def upperCost (α : ℝ) (j : ι) : ℝ := (P.cost j).alphaUpper α

lemma upperCost_def (α : ℝ) (j : ι) : P.upperCost α j = (P.cost j).alphaUpper α := by
  unfold upperCost; rfl

@[simp, grind =]
lemma upperCost_apply (α : ℝ) (j : ι) :
    P.upperCost α j =
      (P.cost j).upperVertex - α * ((P.cost j).upperVertex - (P.cost j).modalVertex) := by
  unfold upperCost TriangularFuzzyNum.alphaUpper; rfl

/-- Lower `α`-cut quadratic matrix `Q_α^L`. -/
def lowerQuad (α : ℝ) : Matrix ι ι ℝ := Matrix.of fun i j ↦ (P.quad i j).alphaLower α

lemma lowerQuad_def (α : ℝ) :
    P.lowerQuad α = Matrix.of fun i j ↦ (P.quad i j).alphaLower α := by
  unfold lowerQuad; rfl

@[simp, grind =]
lemma lowerQuad_apply (α : ℝ) (i j : ι) : P.lowerQuad α i j = (P.quad i j).alphaLower α := by
  unfold lowerQuad; rfl

/-- Upper `α`-cut quadratic matrix `Q_α^U`. -/
def upperQuad (α : ℝ) : Matrix ι ι ℝ := Matrix.of fun i j ↦ (P.quad i j).alphaUpper α

lemma upperQuad_def (α : ℝ) :
    P.upperQuad α = Matrix.of fun i j ↦ (P.quad i j).alphaUpper α := by
  unfold upperQuad; rfl

@[simp, grind =]
lemma upperQuad_apply (α : ℝ) (i j : ι) : P.upperQuad α i j = (P.quad i j).alphaUpper α := by
  unfold upperQuad; rfl

/-- Lower `α`-cut constraint matrix `A_α^L`. -/
def lowerMat (α : ℝ) : Matrix κ ι ℝ := Matrix.of fun i j ↦ (P.mat i j).alphaLower α

lemma lowerMat_def (α : ℝ) :
    P.lowerMat α = Matrix.of fun i j ↦ (P.mat i j).alphaLower α := by
  unfold lowerMat; rfl

@[simp, grind =]
lemma lowerMat_apply (α : ℝ) (i : κ) (j : ι) : P.lowerMat α i j = (P.mat i j).alphaLower α := by
  unfold lowerMat; rfl

/-- Upper `α`-cut constraint matrix `A_α^U`. -/
def upperMat (α : ℝ) : Matrix κ ι ℝ := Matrix.of fun i j ↦ (P.mat i j).alphaUpper α

lemma upperMat_def (α : ℝ) :
    P.upperMat α = Matrix.of fun i j ↦ (P.mat i j).alphaUpper α := by
  unfold upperMat; rfl

@[simp, grind =]
lemma upperMat_apply (α : ℝ) (i : κ) (j : ι) : P.upperMat α i j = (P.mat i j).alphaUpper α := by
  unfold upperMat; rfl

/-- Lower `α`-cut right-hand side vector `b_α^L`. -/
def lowerRhs (α : ℝ) (i : κ) : ℝ := (P.rhs i).alphaLower α

lemma lowerRhs_def (α : ℝ) (i : κ) : P.lowerRhs α i = (P.rhs i).alphaLower α := by
  unfold lowerRhs; rfl

@[simp, grind =]
lemma lowerRhs_apply (α : ℝ) (i : κ) :
    P.lowerRhs α i =
      (P.rhs i).lowerVertex + α * ((P.rhs i).modalVertex - (P.rhs i).lowerVertex) := by
  unfold lowerRhs TriangularFuzzyNum.alphaLower; rfl

/-- Upper `α`-cut right-hand side vector `b_α^U`. -/
def upperRhs (α : ℝ) (i : κ) : ℝ := (P.rhs i).alphaUpper α

lemma upperRhs_def (α : ℝ) (i : κ) : P.upperRhs α i = (P.rhs i).alphaUpper α := by
  unfold upperRhs; rfl

@[simp, grind =]
lemma upperRhs_apply (α : ℝ) (i : κ) :
    P.upperRhs α i =
      (P.rhs i).upperVertex - α * ((P.rhs i).upperVertex - (P.rhs i).modalVertex) := by
  unfold upperRhs TriangularFuzzyNum.alphaUpper; rfl

end ParametricCuts

section ObjectivesAndFeasibleSets

variable {ι κ : Type*} [Fintype ι] (P : FuzzyQP ι κ)

/-- Fuzzy objective function `z̃(x) = ∑ j, x j • c̃ j + (1/2) • ∑ i, ∑ j, (x i * x j) • Q̃ i j`. -/
noncomputable def obj (x : ι → ℝ) : FuzzyNumber :=
  (∑ j : ι, x j • (P.cost j).toFuzzyNumber) +
    ((1 / 2 : ℝ) • ∑ i : ι, ∑ j : ι, (x i * x j) • (P.quad i j).toFuzzyNumber)

lemma obj_def (x : ι → ℝ) :
    P.obj x = (∑ j : ι, x j • (P.cost j).toFuzzyNumber) +
      ((1 / 2 : ℝ) • ∑ i : ι, ∑ j : ι, (x i * x j) • (P.quad i j).toFuzzyNumber) := by
  unfold obj; rfl

/-- Lower `α`-cut crisp quadratic objective
`z_α^L(x) = Optimization.qpObj (P.lowerQuad α) (P.lowerCost α) x`. -/
@[expose] noncomputable def lowerObj (α : ℝ) (x : ι → ℝ) : ℝ :=
  Optimization.qpObj (P.lowerQuad α) (P.lowerCost α) x

lemma lowerObj_def (α : ℝ) (x : ι → ℝ) :
    P.lowerObj α x = Optimization.qpObj (P.lowerQuad α) (P.lowerCost α) x := by
  unfold lowerObj; rfl

/-- Upper `α`-cut crisp quadratic objective
`z_α^U(x) = Optimization.qpObj (P.upperQuad α) (P.upperCost α) x`. -/
@[expose] noncomputable def upperObj (α : ℝ) (x : ι → ℝ) : ℝ :=
  Optimization.qpObj (P.upperQuad α) (P.upperCost α) x

lemma upperObj_def (α : ℝ) (x : ι → ℝ) :
    P.upperObj α x = Optimization.qpObj (P.upperQuad α) (P.upperCost α) x := by
  unfold upperObj; rfl

/-- Feasible set `S_L(α) = {x | A_α^L x ≤ b_α^L ∧ 0 ≤ x}` of the lower-bound QP (Eq. (6)). -/
@[expose] def lowerFeasibleSet (α : ℝ) : Set (ι → ℝ) :=
  nonnegQPFeasibleSet (P.lowerMat α) (P.lowerRhs α)

lemma lowerFeasibleSet_def (α : ℝ) :
    P.lowerFeasibleSet α = nonnegQPFeasibleSet (P.lowerMat α) (P.lowerRhs α) := rfl

@[simp, grind =]
lemma mem_lowerFeasibleSet_iff {α : ℝ} {x : ι → ℝ} :
    x ∈ P.lowerFeasibleSet α ↔ IsNonnegQPFeasible (P.lowerMat α) (P.lowerRhs α) x := Iff.rfl

/-- Feasible set `S_U(α) = {x | A_α^U x ≤ b_α^U ∧ 0 ≤ x}` of the upper-bound QP (Eq. (7)). -/
@[expose] def upperFeasibleSet (α : ℝ) : Set (ι → ℝ) :=
  nonnegQPFeasibleSet (P.upperMat α) (P.upperRhs α)

lemma upperFeasibleSet_def (α : ℝ) :
    P.upperFeasibleSet α = nonnegQPFeasibleSet (P.upperMat α) (P.upperRhs α) := rfl

@[simp, grind =]
lemma mem_upperFeasibleSet_iff {α : ℝ} {x : ι → ℝ} :
    x ∈ P.upperFeasibleSet α ↔ IsNonnegQPFeasible (P.upperMat α) (P.upperRhs α) x := Iff.rfl

/-- Combined `α`-cut feasible set `S_L(α) ∩ S_U(α)` of the interval system (Eq. (5)). -/
@[expose] def alphaFeasibleSet (α : ℝ) : Set (ι → ℝ) :=
  P.lowerFeasibleSet α ∩ P.upperFeasibleSet α

lemma alphaFeasibleSet_def (α : ℝ) :
    P.alphaFeasibleSet α = P.lowerFeasibleSet α ∩ P.upperFeasibleSet α := rfl

@[simp, grind =]
lemma mem_alphaFeasibleSet_iff {α : ℝ} {x : ι → ℝ} :
    x ∈ P.alphaFeasibleSet α ↔ x ∈ P.lowerFeasibleSet α ∧ x ∈ P.upperFeasibleSet α := Iff.rfl

/-- The fuzzy optimization problem associated to a `FuzzyQP` at level `α : ℝ`. -/
@[expose] noncomputable def toFuzzyOptProblem (α : ℝ) : FuzzyOptProblem (ι → ℝ) where
  obj := P.obj
  feasibleSet := P.alphaFeasibleSet α

lemma toFuzzyOptProblem_obj (α : ℝ) : (P.toFuzzyOptProblem α).obj = P.obj := rfl

lemma toFuzzyOptProblem_feasibleSet (α : ℝ) :
    (P.toFuzzyOptProblem α).feasibleSet = P.alphaFeasibleSet α := rfl

end ObjectivesAndFeasibleSets

end FuzzyQP

end Papers.arxiv_2206_07524
